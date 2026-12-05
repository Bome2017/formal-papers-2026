module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rongxin Lu, Jiwei Jia, Young Ju Lee,
   "Beyond binary scission: a generalized three-species cascade breakage model for wormlike
   micellar solutions", arXiv:2606.31059 (v1), https://arxiv.org/abs/2606.31059v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2606_31059.Equilibrium

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Steady Homogeneous Shear Flow, Normal Stress Difference, and Constitutive Instability

This module formalizes Section 3.2 (`Steady state shear flow`) of Rongxin Lu, Jiwei Jia, and
Young Ju Lee, *Beyond binary scission: a generalized three-species cascade breakage model for
wormlike micellar solutions* (`arXiv:2606.31059v1`, lines 386–454).

## Main declarations

- `IsSteadyHomogeneousShear`: steady spatially uniform simple shear constitutive equations
  (Eqs. (4)–(6) with `∂_t = 0`, `∇ = 0`, `∇v = simpleShearGrad gdot`).
- `steady_shear_normal_components`: exact evaluation of radial and vorticity normal conformation
  components `A_{rr} = n_A`, `B_{rr} = n_B / q`, `C_{rr} = n_C / (p q)` (and `zz` entries).
- `steady_shear_offdiag_symm`, `steady_shear_shear_components_pos`: symmetry `M_{01} = M_{10}`
  and strict sign alignment `0 < gdot * M_{01}` for all `gdot ≠ 0`.
- `firstNormalStressDiff`, `steady_shear_first_normal_stress_pos`: proof from the constitutive
  equations that `N_1 = σ_{θθ} - σ_{rr} > 0` for every nonzero shear rate `gdot ≠ 0`.
- `steady_shear_total_viscometric_stress_01`, `steady_shear_stressA_decay_bound`,
  `steady_shear_stressB_decay_bound`, `steady_shear_gel_depletion_bound`: exact viscometric stress
  `Σ_{rθ} = σ_{rθ} + β_s γ̇` and `O(1 / γ̇)` high-shear thinning decay of species `A` and `B`.
- `viscometric_constitutive_instability`: negative slope criterion `∂Σ_{rθ}/∂γ̇ < 0` when
  `0 ≤ β_s < -∂σ_{rθ}/∂γ̇`.
- `steadyShearWitness_nonvacuous`: explicit rational non-vacuity witness at `γ̇ = 1` with
  `ξ_1, ξ_4 > 0`.

## Source correspondence

- `PR-manuscript.tex` (Section 3.2, lines 386–454)
-/

namespace Papers.arxiv_2606_31059

open Matrix

public section

/-- Steady spatially uniform simple shear constitutive state (`∂_t = 0`, `∇ = 0`,
`∇v = simpleShearGrad gdot`) in Eqs. (4)–(6) (`PR-manuscript.tex`, Section 3.2, lines 386–416). -/
def IsSteadyHomogeneousShear (P : CascadeCoefficients) (gdot nA nB nC : ℝ)
    (A B C : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  let gTensor := rateOfStrain (simpleShearGrad gdot)
  let c1 := P.scissionRateB gTensor nB B
  let c4 := P.scissionRateA gTensor nA A
  0 < nA ∧ 0 < nB ∧ 0 < nC ∧ 0 < c1 ∧ 0 < c4 ∧
  P.c2Eq * nB ^ P.q / (Nat.factorial P.q : ℝ) - c4 * nA = 0 ∧
  -c1 * nB - P.c2Eq * nB ^ P.q / (Nat.factorial (P.q - 1) : ℝ) +
    P.c3Eq * nC ^ P.p / (Nat.factorial P.p : ℝ) + P.α * c4 * nA = 0 ∧
  (P.p : ℝ) * c1 * nB - P.c3Eq * nC ^ P.p / (Nat.factorial (P.p - 1) : ℝ) +
    P.β * c4 * nA = 0 ∧
  P.muA • upperConvected 0 (simpleShearGrad gdot) A + A - nA • (1 : Matrix (Fin 3) (Fin 3) ℝ) =
    (P.c2Eq * nB ^ (P.q - 1) / (Nat.factorial (P.q - 1) : ℝ)) • B - c4 • A ∧
  (P.epsB * P.muA) • upperConvected 0 (simpleShearGrad gdot) B + B -
      (nB / (P.q : ℝ)) • (1 : Matrix (Fin 3) (Fin 3) ℝ) =
    (-(P.q : ℝ) * P.epsB * c1) • B -
    ((P.q : ℝ) * P.epsB * P.c2Eq * nB ^ (P.q - 1) / (Nat.factorial (P.q - 1) : ℝ)) • B +
    ((P.q : ℝ) * P.epsB * P.c3Eq * nC ^ (P.p - 1) / (Nat.factorial (P.p - 1) : ℝ)) • C +
    (P.α * P.epsB * c4) • A ∧
  (P.epsC * P.muA) • upperConvected 0 (simpleShearGrad gdot) C + C -
      (nC / ((P.p : ℝ) * (P.q : ℝ))) • (1 : Matrix (Fin 3) (Fin 3) ℝ) =
    ((P.p : ℝ) * (P.q : ℝ) * P.epsC * c1) • B -
    ((P.p : ℝ) * (P.q : ℝ) * P.epsC * P.c3Eq * nC ^ (P.p - 1) / (Nat.factorial (P.p - 1) : ℝ)) • C +
    (P.β * P.epsC * c4) • A

lemma upperConvected_zero_simpleShear_00 (gdot : ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ) :
    upperConvected 0 (simpleShearGrad gdot) M 0 0 = 0 := by
  simp [upperConvected_apply]

lemma upperConvected_zero_simpleShear_22 (gdot : ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ) :
    upperConvected 0 (simpleShearGrad gdot) M 2 2 = 0 := by
  simp [upperConvected_apply]

lemma upperConvected_zero_simpleShear_01 (gdot : ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ) :
    upperConvected 0 (simpleShearGrad gdot) M 0 1 = -gdot * M 0 0 := by
  simp [upperConvected_apply]
  ring

lemma upperConvected_zero_simpleShear_10 (gdot : ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ) :
    upperConvected 0 (simpleShearGrad gdot) M 1 0 = -gdot * M 0 0 := by
  simp [upperConvected_apply]

lemma upperConvected_zero_simpleShear_11 (gdot : ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ) :
    upperConvected 0 (simpleShearGrad gdot) M 1 1 = -gdot * (M 0 1 + M 1 0) := by
  simp [upperConvected_apply]
  ring

private lemma steady_mmatrix_solve {q p nA nB nC rA rB rC epsB epsC α β a b c fA fB fC : ℝ}
    (hq : 0 < q) (hp : 0 < p) (hnA : 0 < nA) (hnB : 0 < nB) (hnC : 0 < nC)
    (hrA : 0 < rA) (hrB : 0 < rB) (hrC : 0 < rC)
    (hepsB : 0 < epsB) (hepsC : 0 < epsC) (hα : 0 < α) (hβ : 0 < β)
    (hmass : p * α + β = p * q)
    (hrC_def : rC * nC = p * (q * rA * nA + rB * nB - α * rA * nA))
    (ha_rel : (1 + rA) * a = (q * rA * nA / nB) * b + fA)
    (hc_rel : (1 + p * q * epsC * rC) * c = (p * q * epsC * rB) * b + (β * epsC * rA) * a + fC)
    (hb_rel : (1 + q * epsB * rB + q * epsB * (q * rA * nA / nB)) * b =
      (q * epsB * rC) * c + (α * epsB * rA) * a + fB) :
    (fA = 0 → fB = 0 → fC = 0 → a = 0 ∧ b = 0 ∧ c = 0) ∧
    (0 < fA → 0 < fB → 0 < fC → 0 < a ∧ 0 < b ∧ 0 < c) := by
  have h1rA_pos : 0 < 1 + rA := by linarith
  have h1rC_pos : 0 < 1 + p * q * epsC * rC := by positivity
  set kAB := q * rA * nA / nB
  set kA := kAB / (1 + rA)
  set denomC := 1 + p * q * epsC * rC
  set kC := (p * q * epsC * rB + (β * epsC * rA) * kA) / denomC
  set sC := ((β * epsC * rA) * (fA / (1 + rA)) + fC) / denomC
  have ha_eq : a = kA * b + fA / (1 + rA) := by
    have h1rA_ne : 1 + rA ≠ 0 := ne_of_gt h1rA_pos
    calc a = ((1 + rA) * a) / (1 + rA) := by field_simp
      _ = (kAB * b + fA) / (1 + rA) := by rw [ha_rel]
      _ = kA * b + fA / (1 + rA) := by dsimp [kA]; ring
  have hc_eq : c = kC * b + sC := by
    have hden_ne : denomC ≠ 0 := ne_of_gt h1rC_pos
    calc c = (denomC * c) / denomC := by field_simp
      _ = ((p * q * epsC * rB) * b + (β * epsC * rA) * (kA * b + fA / (1 + rA)) + fC) /
            denomC := by rw [hc_rel, ha_eq]
      _ = kC * b + sC := by dsimp [kC, sC]; ring
  have hkA_lt : kA < q * nA / nB := by
    rw [show kA = kAB / (1 + rA) by rfl, div_lt_div_iff₀ h1rA_pos hnB]
    have hmul : kAB * nB = q * rA * nA := div_mul_cancel₀ _ (ne_of_gt hnB)
    rw [hmul]
    nlinarith [mul_pos hq hnA]
  have hkC_lt : kC < nC / (p * nB) := by
    rw [show kC = (p * q * epsC * rB + (β * epsC * rA) * kA) / denomC by rfl,
      div_lt_div_iff₀ h1rC_pos (by positivity)]
    have hβ_pos : 0 < β * epsC * rA := by positivity
    have hnum_lt :
        p * q * epsC * rB + (β * epsC * rA) * kA <
          p * q * epsC * rB + (β * epsC * rA) * (q * nA / nB) :=
      add_lt_add_right (mul_lt_mul_of_pos_left hkA_lt hβ_pos) _
    have hnum_eq :
        (p * q * epsC * rB + (β * epsC * rA) * (q * nA / nB)) * (p * nB) =
          (p * q * epsC * rC) * nC := by
      have hnB_ne : nB ≠ 0 := ne_of_gt hnB
      calc (p * q * epsC * rB + (β * epsC * rA) * (q * nA / nB)) * (p * nB)
          = p ^ 2 * q * epsC * rB * nB + p * q * epsC * β * rA * nA := by
              field_simp
        _ = p * q * epsC * (p * (q * rA * nA + rB * nB - α * rA * nA)) +
              p * q * epsC * rA * nA * (p * α + β - p * q) := by ring
        _ = p * q * epsC * (rC * nC) + p * q * epsC * rA * nA * 0 := by
              rw [← hrC_def, hmass, sub_self]
        _ = (p * q * epsC * rC) * nC := by ring
    have hden_pos : 0 < p * nB := by positivity
    have hstep1 :
        (p * q * epsC * rB + (β * epsC * rA) * kA) * (p * nB) < (p * q * epsC * rC) * nC := by
      nlinarith
    have hstep2 : (p * q * epsC * rC) * nC < nC * denomC := by
      dsimp [denomC]; nlinarith
    exact lt_trans hstep1 hstep2
  set D := (1 + q * epsB * rB + q * epsB * kAB) - ((q * epsB * rC) * kC + (α * epsB * rA) * kA)
  have hD_gt_one : 1 < D := by
    have h1 : (q * epsB * rC) * kC + (α * epsB * rA) * kA <
        (q * epsB * rC) * (nC / (p * nB)) + (α * epsB * rA) * (q * nA / nB) :=
      add_lt_add (mul_lt_mul_of_pos_left hkC_lt (by positivity))
        (mul_lt_mul_of_pos_left hkA_lt (by positivity))
    have h2 : (q * epsB * rC) * (nC / (p * nB)) + (α * epsB * rA) * (q * nA / nB) =
        q * epsB * rB + q * epsB * kAB := by
      have hp_ne : p ≠ 0 := ne_of_gt hp
      have hnB_ne : nB ≠ 0 := ne_of_gt hnB
      dsimp [kAB]
      field_simp
      rw [hrC_def]
      ring
    dsimp [D]
    linarith
  have hD_pos : 0 < D := by linarith
  have hDb_eq : D * b = (q * epsB * rC) * sC + (α * epsB * rA) * (fA / (1 + rA)) + fB := by
    rw [ha_eq, hc_eq] at hb_rel
    dsimp [D]
    linarith
  have hkA_pos : 0 < kA := by
    dsimp [kA, kAB]; positivity
  have hkC_pos : 0 < kC := by
    dsimp [kC]; positivity
  constructor
  · intro hfA hfB hfC
    have hsC0 : sC = 0 := by dsimp [sC]; rw [hfA, hfC]; ring
    have hb0 : b = 0 := by
      have hmul : D * b = 0 := by rw [hDb_eq, hsC0, hfA, hfB]; ring
      exact (mul_eq_zero.mp hmul).resolve_left (ne_of_gt hD_pos)
    refine ⟨?_, hb0, ?_⟩
    · rw [ha_eq, hb0, hfA]; ring
    · rw [hc_eq, hb0, hsC0]; ring
  · intro hfA hfB hfC
    have hsC_pos : 0 < sC := by dsimp [sC]; positivity
    have hDb_pos : 0 < D * b := by rw [hDb_eq]; positivity
    have hb_pos : 0 < b := (mul_pos_iff_of_pos_left hD_pos).mp hDb_pos
    have ha_pos : 0 < a := by rw [ha_eq]; positivity
    have hc_pos : 0 < c := by rw [hc_eq]; positivity
    exact ⟨ha_pos, hb_pos, hc_pos⟩

private lemma steady_shear_aux_system (P : CascadeCoefficients) {gdot nA nB nC : ℝ}
    {A B C : Matrix (Fin 3) (Fin 3) ℝ}
    (hshear : IsSteadyHomogeneousShear P gdot nA nB nC A B C) :
    let gTensor := rateOfStrain (simpleShearGrad gdot)
    let c1 := P.scissionRateB gTensor nB B
    let c4 := P.scissionRateA gTensor nA A
    let rC := P.c3Eq * nC ^ (P.p - 1) / (Nat.factorial (P.p - 1) : ℝ)
    0 < nA ∧ 0 < nB ∧ 0 < nC ∧ 0 < c1 ∧ 0 < c4 ∧ 0 < rC ∧
    rC * nC = (P.p : ℝ) * ((P.q : ℝ) * c4 * nA + c1 * nB - P.α * c4 * nA) ∧
    P.c2Eq * nB ^ (P.q - 1) / (Nat.factorial (P.q - 1) : ℝ) = (P.q : ℝ) * c4 * nA / nB := by
  dsimp only [IsSteadyHomogeneousShear] at hshear
  set gTensor := rateOfStrain (simpleShearGrad gdot)
  set c1 := P.scissionRateB gTensor nB B
  set c4 := P.scissionRateA gTensor nA A
  rcases hshear with ⟨hnA, hnB, hnC, hc1, hc4, h1, h2, _, _, _, _⟩
  have hq0 : P.q ≠ 0 := by have := P.hq; omega
  have hp0 : P.p ≠ 0 := by have := P.hp; omega
  have hq_fac : (Nat.factorial P.q : ℝ) = (P.q : ℝ) * (Nat.factorial (P.q - 1) : ℝ) := by
    exact_mod_cast (Nat.mul_factorial_pred hq0).symm
  have hp_fac : (Nat.factorial P.p : ℝ) = (P.p : ℝ) * (Nat.factorial (P.p - 1) : ℝ) := by
    exact_mod_cast (Nat.mul_factorial_pred hp0).symm
  have hq_fac_pos : (0 : ℝ) < (Nat.factorial P.q : ℝ) := by exact_mod_cast Nat.factorial_pos P.q
  have hp_fac_pos : (0 : ℝ) < (Nat.factorial P.p : ℝ) := by exact_mod_cast Nat.factorial_pos P.p
  have hq_ne : (P.q : ℝ) ≠ 0 := by exact_mod_cast hq0
  have hp_ne : (P.p : ℝ) ≠ 0 := by exact_mod_cast hp0
  have hnB_ne : nB ≠ 0 := ne_of_gt hnB
  have hnC_ne : nC ≠ 0 := ne_of_gt hnC
  have hq_pred : P.q - 1 + 1 = P.q := Nat.sub_add_cancel P.hq
  have hp_pred : P.p - 1 + 1 = P.p := Nat.sub_add_cancel P.hp
  have hnB_pow : P.c2Eq * nB ^ P.q = (Nat.factorial P.q : ℝ) * (c4 * nA) := by
    have h1' : P.c2Eq * nB ^ P.q / (Nat.factorial P.q : ℝ) = c4 * nA := by linarith
    rw [div_eq_iff (ne_of_gt hq_fac_pos)] at h1'
    linarith
  have hnC_pow : P.c3Eq * nC ^ P.p =
      (Nat.factorial P.p : ℝ) * (c1 * nB + (P.q : ℝ) * (c4 * nA) - P.α * (c4 * nA)) := by
    have hsub1 : P.c2Eq * nB ^ P.q / (Nat.factorial (P.q - 1) : ℝ) = (P.q : ℝ) * (c4 * nA) := by
      rw [hnB_pow, hq_fac]; field_simp
    rw [hsub1] at h2
    have h2' : P.c3Eq * nC ^ P.p / (Nat.factorial P.p : ℝ) =
        c1 * nB + (P.q : ℝ) * (c4 * nA) - P.α * (c4 * nA) := by linarith
    rw [div_eq_iff (ne_of_gt hp_fac_pos)] at h2'
    linarith
  have hcoeffA : P.c2Eq * nB ^ (P.q - 1) / (Nat.factorial (P.q - 1) : ℝ) =
      (P.q : ℝ) * c4 * nA / nB := by
    rw [eq_div_iff hnB_ne]
    calc P.c2Eq * nB ^ (P.q - 1) / (Nat.factorial (P.q - 1) : ℝ) * nB
        = P.c2Eq * (nB ^ (P.q - 1) * nB) / (Nat.factorial (P.q - 1) : ℝ) := by ring
      _ = P.c2Eq * nB ^ P.q / (Nat.factorial (P.q - 1) : ℝ) := by rw [← pow_succ, hq_pred]
      _ = (P.q : ℝ) * c4 * nA := by rw [hnB_pow, hq_fac]; field_simp
  set rC := P.c3Eq * nC ^ (P.p - 1) / (Nat.factorial (P.p - 1) : ℝ)
  have hrC_pos : 0 < rC := by
    have := P.hc3_pos
    have : (0 : ℝ) < (Nat.factorial (P.p - 1) : ℝ) := by exact_mod_cast Nat.factorial_pos (P.p - 1)
    positivity
  have hrC_def : rC * nC = (P.p : ℝ) * ((P.q : ℝ) * c4 * nA + c1 * nB - P.α * c4 * nA) := by
    calc rC * nC
        = P.c3Eq * (nC ^ (P.p - 1) * nC) / (Nat.factorial (P.p - 1) : ℝ) := by dsimp [rC]; ring
      _ = P.c3Eq * nC ^ P.p / (Nat.factorial (P.p - 1) : ℝ) := by rw [← pow_succ, hp_pred]
      _ = (P.p : ℝ) * ((P.q : ℝ) * c4 * nA + c1 * nB - P.α * c4 * nA) := by
            rw [hnC_pow, hp_fac]; field_simp; ring
  exact ⟨hnA, hnB, hnC, hc1, hc4, hrC_pos, hrC_def, hcoeffA⟩

private lemma steady_shear_entry_equations (P : CascadeCoefficients) {gdot nA nB nC : ℝ}
    {A B C : Matrix (Fin 3) (Fin 3) ℝ}
    (hshear : IsSteadyHomogeneousShear P gdot nA nB nC A B C)
    (i j : Fin 3) :
    let gTensor := rateOfStrain (simpleShearGrad gdot)
    let c1 := P.scissionRateB gTensor nB B
    let c4 := P.scissionRateA gTensor nA A
    let rC := P.c3Eq * nC ^ (P.p - 1) / (Nat.factorial (P.p - 1) : ℝ)
    let δij : ℝ := if i = j then 1 else 0
    (1 + c4) * (A i j - nA * δij) = ((P.q : ℝ) * c4 * nA / nB) * (B i j - nB / (P.q : ℝ) * δij) -
      P.muA * upperConvected 0 (simpleShearGrad gdot) A i j ∧
    (1 + (P.q : ℝ) * P.epsB * c1 + (P.q : ℝ) * P.epsB * ((P.q : ℝ) * c4 * nA / nB)) *
        (B i j - nB / (P.q : ℝ) * δij) =
      ((P.q : ℝ) * P.epsB * rC) * (C i j - nC / ((P.p : ℝ) * (P.q : ℝ)) * δij) +
        (P.α * P.epsB * c4) * (A i j - nA * δij) -
        (P.epsB * P.muA) * upperConvected 0 (simpleShearGrad gdot) B i j ∧
    (1 + (P.p : ℝ) * (P.q : ℝ) * P.epsC * rC) * (C i j - nC / ((P.p : ℝ) * (P.q : ℝ)) * δij) =
      ((P.p : ℝ) * (P.q : ℝ) * P.epsC * c1) * (B i j - nB / (P.q : ℝ) * δij) +
        (P.β * P.epsC * c4) * (A i j - nA * δij) -
        (P.epsC * P.muA) * upperConvected 0 (simpleShearGrad gdot) C i j := by
  dsimp only
  set gTensor := rateOfStrain (simpleShearGrad gdot)
  set c1 := P.scissionRateB gTensor nB B
  set c4 := P.scissionRateA gTensor nA A
  obtain ⟨hnA, hnB, hnC, hc1, hc4, hrC_pos, hrC_def, hcoeffA⟩ :=
    steady_shear_aux_system P hshear
  dsimp only [IsSteadyHomogeneousShear] at hshear
  rcases hshear with ⟨_, _, _, _, _, _, _, _, hA, hB, hC⟩
  have hAij := congr_fun (congr_fun hA i) j
  have hBij := congr_fun (congr_fun hB i) j
  have hCij := congr_fun (congr_fun hC i) j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul] at hAij hBij hCij
  have hq_ne : (P.q : ℝ) ≠ 0 := by exact_mod_cast (by have := P.hq; omega : P.q ≠ 0)
  have hp_ne : (P.p : ℝ) ≠ 0 := by exact_mod_cast (by have := P.hp; omega : P.p ≠ 0)
  have hnB_ne : nB ≠ 0 := ne_of_gt hnB
  set rC := P.c3Eq * nC ^ (P.p - 1) / (Nat.factorial (P.p - 1) : ℝ)
  set δij : ℝ := if i = j then 1 else 0
  have hBk_coeff :
      (P.q : ℝ) * P.epsB * P.c2Eq * nB ^ (P.q - 1) / (Nat.factorial (P.q - 1) : ℝ) =
      (P.q : ℝ) * P.epsB * ((P.q : ℝ) * c4 * nA / nB) := by
    calc (P.q : ℝ) * P.epsB * P.c2Eq * nB ^ (P.q - 1) / (Nat.factorial (P.q - 1) : ℝ)
        = (P.q : ℝ) * P.epsB * (P.c2Eq * nB ^ (P.q - 1) / (Nat.factorial (P.q - 1) : ℝ)) := by
            ring
      _ = (P.q : ℝ) * P.epsB * ((P.q : ℝ) * c4 * nA / nB) := by rw [hcoeffA]
  have hBk_coeffC :
      (P.q : ℝ) * P.epsB * P.c3Eq * nC ^ (P.p - 1) / (Nat.factorial (P.p - 1) : ℝ) =
      (P.q : ℝ) * P.epsB * rC := by dsimp [rC]; ring
  have hCk_coeff :
      (P.p : ℝ) * (P.q : ℝ) * P.epsC * P.c3Eq * nC ^ (P.p - 1) / (Nat.factorial (P.p - 1) : ℝ) =
      (P.p : ℝ) * (P.q : ℝ) * P.epsC * rC := by dsimp [rC]; ring
  rw [hcoeffA] at hAij
  rw [hBk_coeff, hBk_coeffC] at hBij
  rw [hCk_coeff] at hCij
  refine ⟨?_, ?_, ?_⟩
  · have hid : ((P.q : ℝ) * c4 * nA / nB) * (nB / (P.q : ℝ) * δij) = c4 * (nA * δij) := by
      field_simp
    linarith
  · have hid :
        ((P.q : ℝ) * P.epsB * c1 + (P.q : ℝ) * P.epsB * ((P.q : ℝ) * c4 * nA / nB)) *
          (nB / (P.q : ℝ) * δij) =
        ((P.q : ℝ) * P.epsB * rC) * (nC / ((P.p : ℝ) * (P.q : ℝ)) * δij) +
          (P.α * P.epsB * c4) * (nA * δij) := by
      have h1 : ((P.q : ℝ) * P.epsB * c1 + (P.q : ℝ) * P.epsB * ((P.q : ℝ) * c4 * nA / nB)) *
          (nB / (P.q : ℝ) * δij) =
          P.epsB * δij * (c1 * nB + (P.q : ℝ) * c4 * nA) := by field_simp
      have h2 : ((P.q : ℝ) * P.epsB * rC) * (nC / ((P.p : ℝ) * (P.q : ℝ)) * δij) =
          (P.epsB * δij / (P.p : ℝ)) * (rC * nC) := by field_simp
      rw [h1, h2, hrC_def]
      field_simp
      ring
    linarith
  · have hid :
        ((P.p : ℝ) * (P.q : ℝ) * P.epsC * rC) * (nC / ((P.p : ℝ) * (P.q : ℝ)) * δij) =
        ((P.p : ℝ) * (P.q : ℝ) * P.epsC * c1) * (nB / (P.q : ℝ) * δij) +
          (P.β * P.epsC * c4) * (nA * δij) := by
      have hmass := P.hmass
      have h1 : ((P.p : ℝ) * (P.q : ℝ) * P.epsC * rC) * (nC / ((P.p : ℝ) * (P.q : ℝ)) * δij) =
          P.epsC * δij * (rC * nC) := by field_simp
      have h2 : ((P.p : ℝ) * (P.q : ℝ) * P.epsC * c1) * (nB / (P.q : ℝ) * δij) +
          (P.β * P.epsC * c4) * (nA * δij) =
          P.epsC * δij * ((P.p : ℝ) * (c1 * nB) + P.β * c4 * nA) := by field_simp
      rw [h1, h2, hrC_def]
      linear_combination P.epsC * c4 * nA * δij * (-hmass)
    linarith

/-- **Normal conformation components under steady homogeneous simple shear**
(`PR-manuscript.tex`, Section 3.2, line 416): because `(M_{(1)})_{rr} = (M_{(1)})_{zz} = 0`
under simple shear, the radial and vorticity normal components satisfy
`A_{rr} = n_A`, `B_{rr} = n_B / q`, `C_{rr} = n_C / (p q)` (and likewise for the `zz` entries). -/
theorem steady_shear_normal_components (P : CascadeCoefficients) {gdot nA nB nC : ℝ}
    {A B C : Matrix (Fin 3) (Fin 3) ℝ}
    (hshear : IsSteadyHomogeneousShear P gdot nA nB nC A B C) :
    A 0 0 = nA ∧ B 0 0 = nB / (P.q : ℝ) ∧ C 0 0 = nC / ((P.p : ℝ) * (P.q : ℝ)) ∧
    A 2 2 = nA ∧ B 2 2 = nB / (P.q : ℝ) ∧ C 2 2 = nC / ((P.p : ℝ) * (P.q : ℝ)) := by
  obtain ⟨hnA, hnB, hnC, hc1, hc4, hrC_pos, hrC_def, _⟩ := steady_shear_aux_system P hshear
  have hq_pos : (0 : ℝ) < (P.q : ℝ) := by exact_mod_cast (by have := P.hq; omega : 0 < P.q)
  have hp_pos : (0 : ℝ) < (P.p : ℝ) := by exact_mod_cast (by have := P.hp; omega : 0 < P.p)
  have hdiag : ∀ k : Fin 3, k = 0 ∨ k = 2 →
      A k k = nA ∧ B k k = nB / (P.q : ℝ) ∧ C k k = nC / ((P.p : ℝ) * (P.q : ℝ)) := by
    intro k hk
    obtain ⟨ha_rel, hb_rel, hc_rel⟩ := steady_shear_entry_equations P hshear k k
    have hucA : upperConvected 0 (simpleShearGrad gdot) A k k = 0 := by
      rcases hk with rfl | rfl <;> simp
    have hucB : upperConvected 0 (simpleShearGrad gdot) B k k = 0 := by
      rcases hk with rfl | rfl <;> simp
    have hucC : upperConvected 0 (simpleShearGrad gdot) C k k = 0 := by
      rcases hk with rfl | rfl <;> simp
    simp only [↓reduceIte, mul_one, hucA, hucB, hucC, mul_zero, sub_zero] at ha_rel hb_rel hc_rel
    have hsolve := (steady_mmatrix_solve hq_pos hp_pos hnA hnB hnC hc4 hc1 hrC_pos
      P.epsB_pos P.epsC_pos P.hα P.hβ P.hmass hrC_def
      (by simpa using ha_rel) (by simpa using hc_rel) (by simpa using hb_rel)).1
      rfl rfl rfl
    exact ⟨sub_eq_zero.mp hsolve.1, sub_eq_zero.mp hsolve.2.1, sub_eq_zero.mp hsolve.2.2⟩
  rcases hdiag 0 (Or.inl rfl) with ⟨hA0, hB0, hC0⟩
  rcases hdiag 2 (Or.inr rfl) with ⟨hA2, hB2, hC2⟩
  exact ⟨hA0, hB0, hC0, hA2, hB2, hC2⟩

/-- **Symmetry of shear conformation components** (`PR-manuscript.tex`, Section 3.2):
every steady homogeneous simple shear state automatically satisfies `A_{01} = A_{10}`,
`B_{01} = B_{10}`, and `C_{01} = C_{10}`. -/
theorem steady_shear_offdiag_symm (P : CascadeCoefficients) {gdot nA nB nC : ℝ}
    {A B C : Matrix (Fin 3) (Fin 3) ℝ}
    (hshear : IsSteadyHomogeneousShear P gdot nA nB nC A B C) :
    A 0 1 = A 1 0 ∧ B 0 1 = B 1 0 ∧ C 0 1 = C 1 0 := by
  obtain ⟨hnA, hnB, hnC, hc1, hc4, hrC_pos, hrC_def, _⟩ := steady_shear_aux_system P hshear
  have hq_pos : (0 : ℝ) < (P.q : ℝ) := by exact_mod_cast (by have := P.hq; omega : 0 < P.q)
  have hp_pos : (0 : ℝ) < (P.p : ℝ) := by exact_mod_cast (by have := P.hp; omega : 0 < P.p)
  obtain ⟨hA01, hB01, hC01⟩ := steady_shear_entry_equations P hshear 0 1
  obtain ⟨hA10, hB10, hC10⟩ := steady_shear_entry_equations P hshear 1 0
  have h01_ne : (0 : Fin 3) ≠ 1 := by decide
  have h10_ne : (1 : Fin 3) ≠ 0 := by decide
  simp only [h01_ne, ↓reduceIte, mul_zero, sub_zero,
    upperConvected_zero_simpleShear_01] at hA01 hB01 hC01
  simp only [h10_ne, ↓reduceIte, mul_zero, sub_zero,
    upperConvected_zero_simpleShear_10] at hA10 hB10 hC10
  have ha_rel :
      (1 + P.scissionRateA (rateOfStrain (simpleShearGrad gdot)) nA A) * (A 0 1 - A 1 0) =
      ((P.q : ℝ) * P.scissionRateA (rateOfStrain (simpleShearGrad gdot)) nA A * nA / nB) *
        (B 0 1 - B 1 0) + 0 := by linarith
  have hb_rel :
      (1 + (P.q : ℝ) * P.epsB * P.scissionRateB (rateOfStrain (simpleShearGrad gdot)) nB B +
        (P.q : ℝ) * P.epsB *
          ((P.q : ℝ) * P.scissionRateA (rateOfStrain (simpleShearGrad gdot)) nA A * nA / nB)) *
        (B 0 1 - B 1 0) =
      ((P.q : ℝ) * P.epsB * (P.c3Eq * nC ^ (P.p - 1) / (Nat.factorial (P.p - 1) : ℝ))) *
        (C 0 1 - C 1 0) +
      (P.α * P.epsB * P.scissionRateA (rateOfStrain (simpleShearGrad gdot)) nA A) *
        (A 0 1 - A 1 0) + 0 := by linarith
  have hc_rel :
      (1 + (P.p : ℝ) * (P.q : ℝ) * P.epsC *
        (P.c3Eq * nC ^ (P.p - 1) / (Nat.factorial (P.p - 1) : ℝ))) * (C 0 1 - C 1 0) =
      ((P.p : ℝ) * (P.q : ℝ) * P.epsC *
        P.scissionRateB (rateOfStrain (simpleShearGrad gdot)) nB B) * (B 0 1 - B 1 0) +
      (P.β * P.epsC * P.scissionRateA (rateOfStrain (simpleShearGrad gdot)) nA A) *
        (A 0 1 - A 1 0) + 0 := by linarith
  have hsolve := (steady_mmatrix_solve hq_pos hp_pos hnA hnB hnC hc4 hc1 hrC_pos
    P.epsB_pos P.epsC_pos P.hα P.hβ P.hmass hrC_def ha_rel hc_rel hb_rel).1 rfl rfl rfl
  exact ⟨sub_eq_zero.mp hsolve.1, sub_eq_zero.mp hsolve.2.1, sub_eq_zero.mp hsolve.2.2⟩

/-- **Sign alignment of steady shear stress components** (`PR-manuscript.tex`, Section 3.2):
under steady simple shear with `gdot > 0`, all three shear components `A_{01}, B_{01}, C_{01}`
are strictly positive (and `0 < gdot * M_{01}` holds for every `gdot ≠ 0`). -/
theorem steady_shear_shear_components_pos (P : CascadeCoefficients) {gdot nA nB nC : ℝ}
    {A B C : Matrix (Fin 3) (Fin 3) ℝ}
    (hshear : IsSteadyHomogeneousShear P gdot nA nB nC A B C) :
    (0 < gdot → 0 < A 0 1 ∧ 0 < B 0 1 ∧ 0 < C 0 1) ∧
    (gdot ≠ 0 → 0 < gdot * A 0 1 ∧ 0 < gdot * B 0 1 ∧ 0 < gdot * C 0 1) := by
  obtain ⟨hnA, hnB, hnC, hc1, hc4, hrC_pos, hrC_def, _⟩ := steady_shear_aux_system P hshear
  obtain ⟨hA00, hB00, hC00, _, _, _⟩ := steady_shear_normal_components P hshear
  obtain ⟨hA01, hB01, hC01⟩ := steady_shear_entry_equations P hshear 0 1
  have h01_ne : (0 : Fin 3) ≠ 1 := by decide
  simp only [h01_ne, ↓reduceIte, mul_zero, sub_zero,
    upperConvected_zero_simpleShear_01, hA00, hB00, hC00] at hA01 hB01 hC01
  have hq_pos : (0 : ℝ) < (P.q : ℝ) := by exact_mod_cast (by have := P.hq; omega : 0 < P.q)
  have hp_pos : (0 : ℝ) < (P.p : ℝ) := by exact_mod_cast (by have := P.hp; omega : 0 < P.p)
  have hpos_of_pos : ∀ h : 0 < gdot, 0 < A 0 1 ∧ 0 < B 0 1 ∧ 0 < C 0 1 := by
    intro hg
    have hfA : 0 < P.muA * (gdot * nA) := mul_pos P.muA_pos (mul_pos hg hnA)
    have hfB : 0 < P.epsB * P.muA * (gdot * (nB / (P.q : ℝ))) :=
      mul_pos (mul_pos P.epsB_pos P.muA_pos) (mul_pos hg (div_pos hnB hq_pos))
    have hfC : 0 < P.epsC * P.muA * (gdot * (nC / ((P.p : ℝ) * (P.q : ℝ)))) :=
      mul_pos (mul_pos P.epsC_pos P.muA_pos) (mul_pos hg (div_pos hnC (mul_pos hp_pos hq_pos)))
    exact (steady_mmatrix_solve hq_pos hp_pos hnA hnB hnC hc4 hc1 hrC_pos
      P.epsB_pos P.epsC_pos P.hα P.hβ P.hmass hrC_def
      (by linarith) (by linarith) (by linarith)).2 hfA hfB hfC
  refine ⟨hpos_of_pos, fun hne ↦ ?_⟩
  rcases lt_trichotomy gdot 0 with hlt | rfl | hgt
  · have hg : 0 < -gdot := neg_pos.mpr hlt
    have hfA : 0 < P.muA * ((-gdot) * nA) := mul_pos P.muA_pos (mul_pos hg hnA)
    have hfB : 0 < P.epsB * P.muA * ((-gdot) * (nB / (P.q : ℝ))) :=
      mul_pos (mul_pos P.epsB_pos P.muA_pos) (mul_pos hg (div_pos hnB hq_pos))
    have hfC : 0 < P.epsC * P.muA * ((-gdot) * (nC / ((P.p : ℝ) * (P.q : ℝ)))) :=
      mul_pos (mul_pos P.epsC_pos P.muA_pos) (mul_pos hg (div_pos hnC (mul_pos hp_pos hq_pos)))
    have hneg := (steady_mmatrix_solve hq_pos hp_pos hnA hnB hnC hc4 hc1 hrC_pos
      P.epsB_pos P.epsC_pos P.hα P.hβ P.hmass hrC_def
      (a := -A 0 1) (b := -B 0 1) (c := -C 0 1)
      (by linarith) (by linarith) (by linarith)).2 hfA hfB hfC
    refine ⟨?_, ?_, ?_⟩
    · nlinarith [hneg.1]
    · nlinarith [hneg.2.1]
    · nlinarith [hneg.2.2]
  · exact absurd rfl hne
  · rcases hpos_of_pos hgt with ⟨hA, hB, hC⟩
    exact ⟨mul_pos hgt hA, mul_pos hgt hB, mul_pos hgt hC⟩

/-- Dimensionless first normal stress difference `N_1 = σ_{θθ} - σ_{rr}` (`PR-manuscript.tex`,
line 417). -/
def firstNormalStressDiff (P : CascadeCoefficients) (A B C : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  P.micellarStress A B C 1 1 - P.micellarStress A B C 0 0

lemma firstNormalStressDiff_def (P : CascadeCoefficients) (A B C : Matrix (Fin 3) (Fin 3) ℝ) :
    firstNormalStressDiff P A B C =
      P.micellarStress A B C 1 1 - P.micellarStress A B C 0 0 := by
  unfold firstNormalStressDiff; rfl

/-- **Positivity of normal stretching and the first normal stress difference in steady shear**
(`PR-manuscript.tex`, Section 3.2, line 417, Fig. 4b): for every nonzero steady simple shear
rate `gdot ≠ 0`, convective stretching forces `A_{θθ} > n_A`, `B_{θθ} > n_B / q`,
`C_{θθ} > n_C / (p q)`, and strictly positive first normal stress difference
`N_1 = σ_{θθ} - σ_{rr} > 0`. -/
theorem steady_shear_first_normal_stress_pos (P : CascadeCoefficients) {gdot nA nB nC : ℝ}
    {A B C : Matrix (Fin 3) (Fin 3) ℝ}
    (hshear : IsSteadyHomogeneousShear P gdot nA nB nC A B C) (hgdot : gdot ≠ 0) :
    nA < A 1 1 ∧ nB / (P.q : ℝ) < B 1 1 ∧ nC / ((P.p : ℝ) * (P.q : ℝ)) < C 1 1 ∧
    0 < firstNormalStressDiff P A B C := by
  obtain ⟨hnA, hnB, hnC, hc1, hc4, hrC_pos, hrC_def, _⟩ := steady_shear_aux_system P hshear
  obtain ⟨hA00, hB00, hC00, _, _, _⟩ := steady_shear_normal_components P hshear
  obtain ⟨hAsym, hBsym, hCsym⟩ := steady_shear_offdiag_symm P hshear
  obtain ⟨hAg, hBg, hCg⟩ := (steady_shear_shear_components_pos P hshear).2 hgdot
  obtain ⟨hA11, hB11, hC11⟩ := steady_shear_entry_equations P hshear 1 1
  simp only [↓reduceIte, mul_one, upperConvected_zero_simpleShear_11, ← hAsym, ← hBsym,
    ← hCsym] at hA11 hB11 hC11
  have hq_pos : (0 : ℝ) < (P.q : ℝ) := by exact_mod_cast (by have := P.hq; omega : 0 < P.q)
  have hp_pos : (0 : ℝ) < (P.p : ℝ) := by exact_mod_cast (by have := P.hp; omega : 0 < P.p)
  have hfA : 0 < P.muA * (2 * (gdot * A 0 1)) := by have := P.muA_pos; positivity
  have hfB : 0 < P.epsB * P.muA * (2 * (gdot * B 0 1)) := by
    have := P.epsB_pos; have := P.muA_pos; positivity
  have hfC : 0 < P.epsC * P.muA * (2 * (gdot * C 0 1)) := by
    have := P.epsC_pos; have := P.muA_pos; positivity
  have hpos := (steady_mmatrix_solve hq_pos hp_pos hnA hnB hnC hc4 hc1 hrC_pos
    P.epsB_pos P.epsC_pos P.hα P.hβ P.hmass hrC_def
    (a := A 1 1 - nA) (b := B 1 1 - nB / (P.q : ℝ)) (c := C 1 1 - nC / ((P.p : ℝ) * (P.q : ℝ)))
    (by linarith) (by linarith) (by linarith)).2 hfA hfB hfC
  have hA_gt : nA < A 1 1 := sub_pos.mp hpos.1
  have hB_gt : nB / (P.q : ℝ) < B 1 1 := sub_pos.mp hpos.2.1
  have hC_gt : nC / ((P.p : ℝ) * (P.q : ℝ)) < C 1 1 := sub_pos.mp hpos.2.2
  refine ⟨hA_gt, hB_gt, hC_gt, ?_⟩
  rw [firstNormalStressDiff_def]
  simp only [CascadeCoefficients.micellarStress_apply, hA00, hB00, hC00]
  have hB_term : 0 < (P.q : ℝ) * (B 1 1 - nB / (P.q : ℝ)) :=
    mul_pos hq_pos (sub_pos.mpr hB_gt)
  have hC_term : 0 < (P.p : ℝ) * (P.q : ℝ) * (C 1 1 - nC / ((P.p : ℝ) * (P.q : ℝ))) :=
    mul_pos (mul_pos hp_pos hq_pos) (sub_pos.mpr hC_gt)
  linarith

/-- Exact `(r, θ)` component of the total viscometric shear stress
`Σ_{rθ} = σ_{rθ} + β_s γ̇` (`PR-manuscript.tex`, lines 410–415). -/
theorem steady_shear_total_viscometric_stress_01 (P : CascadeCoefficients)
    (gdot nA nB nC : ℝ) (A B C : Matrix (Fin 3) (Fin 3) ℝ) :
    P.viscometricStress nA nB nC A B C (rateOfStrain (simpleShearGrad gdot)) 0 1 =
      P.micellarStress A B C 0 1 + P.betaS * gdot := by
  simp [CascadeCoefficients.viscometricStress_def, CascadeCoefficients.extraStress_def]

/-- **High-shear thinning decay of gel-network stress `A_{rθ}`**
(`PR-manuscript.tex`, Section 3.2, lines 416–417, Fig. 4a): under steady simple shear with
conserved mass bound `p q n_A + p n_B + n_C ≤ M_0`, `ξ_4 > 0`, and `γ̇ > 0`, the gel shear
stress obeys the `O(1 / γ̇)` upper bound
`A_{rθ} < (3 c_{2,eq} (M_0 / p)^q / q!) / (2 ξ_4 μ_A γ̇)`. -/
theorem steady_shear_stressA_decay_bound (P : CascadeCoefficients) {gdot nA nB nC M0 : ℝ}
    {A B C : Matrix (Fin 3) (Fin 3) ℝ}
    (hshear : IsSteadyHomogeneousShear P gdot nA nB nC A B C)
    (hgdot : 0 < gdot) (hxi4 : 0 < P.xi4)
    (hmass_bd : (P.p : ℝ) * (P.q : ℝ) * nA + (P.p : ℝ) * nB + nC ≤ M0) :
    A 0 1 < (3 * P.c2Eq * (M0 / (P.p : ℝ)) ^ P.q / (Nat.factorial P.q : ℝ)) /
      (2 * P.xi4 * P.muA * gdot) := by
  obtain ⟨hAsym, _, _⟩ := steady_shear_offdiag_symm P hshear
  dsimp only [IsSteadyHomogeneousShear] at hshear
  rcases hshear with ⟨hnA, hnB, hnC, _, _, h1, _, _, _, _, _⟩
  have hp_pos : (0 : ℝ) < (P.p : ℝ) := by exact_mod_cast (by have := P.hp; omega : 0 < P.p)
  have hq_pos : (0 : ℝ) < (P.q : ℝ) := by exact_mod_cast (by have := P.hq; omega : 0 < P.q)
  have hnB_le : nB ≤ M0 / (P.p : ℝ) := by
    rw [le_div_iff₀ hp_pos]
    nlinarith [mul_pos (mul_pos hp_pos hq_pos) hnA]
  have hnB_pow_le : nB ^ P.q ≤ (M0 / (P.p : ℝ)) ^ P.q :=
    pow_le_pow_left₀ (le_of_lt hnB) hnB_le P.q
  have hc4_mul : P.scissionRateA (rateOfStrain (simpleShearGrad gdot)) nA A * nA =
      P.c4Eq * nA + (2 / 3 : ℝ) * P.xi4 * P.muA * gdot * A 0 1 := by
    rw [CascadeCoefficients.scissionRateA_def, frobInner_rateOfStrain_simpleShear, ← hAsym]
    have hnA_ne : nA ≠ 0 := ne_of_gt hnA
    field_simp
    ring
  have hfac_pos : (0 : ℝ) < (Nat.factorial P.q : ℝ) := by exact_mod_cast Nat.factorial_pos P.q
  have hc4_eq : P.scissionRateA (rateOfStrain (simpleShearGrad gdot)) nA A * nA =
      P.c2Eq * nB ^ P.q / (Nat.factorial P.q : ℝ) := by linarith
  have hstep : (2 / 3 : ℝ) * P.xi4 * P.muA * gdot * A 0 1 <
      P.c2Eq * (M0 / (P.p : ℝ)) ^ P.q / (Nat.factorial P.q : ℝ) := by
    have hc4_pos_nA : 0 < P.c4Eq * nA := mul_pos P.hc4_pos hnA
    have hbd : P.c2Eq * nB ^ P.q / (Nat.factorial P.q : ℝ) ≤
        P.c2Eq * (M0 / (P.p : ℝ)) ^ P.q / (Nat.factorial P.q : ℝ) := by
      have := P.hc2_pos
      gcongr
    linarith
  have hden : 0 < 2 * P.xi4 * P.muA * gdot := by have := P.muA_pos; positivity
  rw [lt_div_iff₀ hden]
  have hstep3 : (2 * P.xi4 * P.muA * gdot) * A 0 1 <
      3 * (P.c2Eq * (M0 / (P.p : ℝ)) ^ P.q / (Nat.factorial P.q : ℝ)) := by linarith
  have hmul3 : 3 * (P.c2Eq * (M0 / (P.p : ℝ)) ^ P.q / (Nat.factorial P.q : ℝ)) =
      3 * P.c2Eq * (M0 / (P.p : ℝ)) ^ P.q / (Nat.factorial P.q : ℝ) := by ring
  linarith

/-- **High-shear thinning decay of intermediate-chain stress `B_{rθ}`**
(`PR-manuscript.tex`, Section 3.2, Fig. 4a): under steady simple shear with conserved mass bound
`p q n_A + p n_B + n_C ≤ M_0`, `ξ_1 > 0`, and `γ̇ > 0`, the long-chain shear stress obeys the
`O(1 / γ̇)` upper bound `B_{rθ} < (3 c_{3,eq} M_0^p / (p - 1)!) / (2 p ξ_1 μ_B γ̇)`. -/
theorem steady_shear_stressB_decay_bound (P : CascadeCoefficients) {gdot nA nB nC M0 : ℝ}
    {A B C : Matrix (Fin 3) (Fin 3) ℝ}
    (hshear : IsSteadyHomogeneousShear P gdot nA nB nC A B C)
    (hgdot : 0 < gdot) (hxi1 : 0 < P.xi1)
    (hmass_bd : (P.p : ℝ) * (P.q : ℝ) * nA + (P.p : ℝ) * nB + nC ≤ M0) :
    B 0 1 < (3 * P.c3Eq * M0 ^ P.p / (Nat.factorial (P.p - 1) : ℝ)) /
      (2 * (P.p : ℝ) * P.xi1 * P.muB * gdot) := by
  obtain ⟨_, hBsym, _⟩ := steady_shear_offdiag_symm P hshear
  dsimp only [IsSteadyHomogeneousShear] at hshear
  rcases hshear with ⟨hnA, hnB, hnC, _, hc4, _, _, h3, _, _, _⟩
  have hp_pos : (0 : ℝ) < (P.p : ℝ) := by exact_mod_cast (by have := P.hp; omega : 0 < P.p)
  have hq_pos : (0 : ℝ) < (P.q : ℝ) := by exact_mod_cast (by have := P.hq; omega : 0 < P.q)
  have hnC_le : nC ≤ M0 := by nlinarith [mul_pos (mul_pos hp_pos hq_pos) hnA, mul_pos hp_pos hnB]
  have hnC_pow_le : nC ^ P.p ≤ M0 ^ P.p := pow_le_pow_left₀ (le_of_lt hnC) hnC_le P.p
  have hc1_mul : (P.p : ℝ) * (P.scissionRateB (rateOfStrain (simpleShearGrad gdot)) nB B * nB) =
      (P.p : ℝ) * P.c1Eq * nB + (2 / 3 : ℝ) * (P.p : ℝ) * P.xi1 * P.muB * gdot * B 0 1 := by
    rw [CascadeCoefficients.scissionRateB_def, frobInner_rateOfStrain_simpleShear, ← hBsym]
    have hnB_ne : nB ≠ 0 := ne_of_gt hnB
    field_simp
    ring
  have hfac_pos : (0 : ℝ) < (Nat.factorial (P.p - 1) : ℝ) := by
    exact_mod_cast Nat.factorial_pos (P.p - 1)
  have hc1_eq : (P.p : ℝ) * (P.scissionRateB (rateOfStrain (simpleShearGrad gdot)) nB B * nB) +
      P.β * P.scissionRateA (rateOfStrain (simpleShearGrad gdot)) nA A * nA =
      P.c3Eq * nC ^ P.p / (Nat.factorial (P.p - 1) : ℝ) := by linarith
  have hstep : (2 / 3 : ℝ) * (P.p : ℝ) * P.xi1 * P.muB * gdot * B 0 1 <
      P.c3Eq * M0 ^ P.p / (Nat.factorial (P.p - 1) : ℝ) := by
    have h1 : 0 < (P.p : ℝ) * P.c1Eq * nB := mul_pos (mul_pos hp_pos P.hc1_pos) hnB
    have h2 : 0 < P.β * P.scissionRateA (rateOfStrain (simpleShearGrad gdot)) nA A * nA :=
      mul_pos (mul_pos P.hβ hc4) hnA
    have hbd : P.c3Eq * nC ^ P.p / (Nat.factorial (P.p - 1) : ℝ) ≤
        P.c3Eq * M0 ^ P.p / (Nat.factorial (P.p - 1) : ℝ) := by
      have := P.hc3_pos
      gcongr
    linarith
  have hden : 0 < 2 * (P.p : ℝ) * P.xi1 * P.muB * gdot := by have := P.muB_pos; positivity
  rw [lt_div_iff₀ hden]
  have hstep3 : (2 * (P.p : ℝ) * P.xi1 * P.muB * gdot) * B 0 1 <
      3 * (P.c3Eq * M0 ^ P.p / (Nat.factorial (P.p - 1) : ℝ)) := by linarith
  have hmul3 : 3 * (P.c3Eq * M0 ^ P.p / (Nat.factorial (P.p - 1) : ℝ)) =
      3 * P.c3Eq * M0 ^ P.p / (Nat.factorial (P.p - 1) : ℝ) := by ring
  linarith

/-- **High-shear flow-induced scission growth and gel-network depletion**
(`PR-manuscript.tex`, Section 3.2, lines 389–390, 416): under steady simple shear with
`γ̇ ≠ 0`, `c_4 (1 + c_4) > (2/3) ξ_4 μ_A^2 γ̇^2`, forcing `c_4` to grow at least linearly in `|γ̇|`
and consequently depleting `n_A = O(1 / |γ̇|)`. -/
theorem steady_shear_gel_depletion_bound (P : CascadeCoefficients) {gdot nA nB nC : ℝ}
    {A B C : Matrix (Fin 3) (Fin 3) ℝ}
    (hshear : IsSteadyHomogeneousShear P gdot nA nB nC A B C) (hgdot : gdot ≠ 0) :
    let c4 := P.scissionRateA (rateOfStrain (simpleShearGrad gdot)) nA A
    (2 / 3 : ℝ) * P.xi4 * P.muA ^ 2 * gdot ^ 2 ≤ c4 * (1 + c4) := by
  obtain ⟨hnA, hnB, hnC, hc1, hc4, _, _, hcoeffA⟩ := steady_shear_aux_system P hshear
  obtain ⟨hA00, _, _, _, _, _⟩ := steady_shear_normal_components P hshear
  obtain ⟨hAsym, _, _⟩ := steady_shear_offdiag_symm P hshear
  obtain ⟨_, hBg, _⟩ := (steady_shear_shear_components_pos P hshear).2 hgdot
  obtain ⟨hA01, _, _⟩ := steady_shear_entry_equations P hshear 0 1
  simp only [show (0 : Fin 3) ≠ 1 by decide, ↓reduceIte, mul_zero, sub_zero,
    upperConvected_zero_simpleShear_01, hA00] at hA01
  set c4 := P.scissionRateA (rateOfStrain (simpleShearGrad gdot)) nA A
  have hkB_nonneg : 0 ≤ ((P.q : ℝ) * c4 * nA / nB) * (gdot * B 0 1) := by
    have hq_pos : (0 : ℝ) < (P.q : ℝ) := by exact_mod_cast (by have := P.hq; omega : 0 < P.q)
    exact mul_nonneg (by positivity) (le_of_lt hBg)
  have hprod : P.muA * (gdot ^ 2 * nA) < (1 + c4) * (gdot * A 0 1) := by
    have hmul : (1 + c4) * (gdot * A 0 1) =
        ((P.q : ℝ) * c4 * nA / nB) * (gdot * B 0 1) + P.muA * (gdot ^ 2 * nA) := by
      calc (1 + c4) * (gdot * A 0 1) = gdot * ((1 + c4) * A 0 1) := by ring
        _ = gdot * (((P.q : ℝ) * c4 * nA / nB) * B 0 1 + P.muA * (gdot * nA)) := by
            rw [hA01]; ring
        _ = ((P.q : ℝ) * c4 * nA / nB) * (gdot * B 0 1) + P.muA * (gdot ^ 2 * nA) := by ring
    have hg2 : 0 < gdot ^ 2 * nA := mul_pos (sq_pos_of_ne_zero hgdot) hnA
    have hB_pos : 0 < ((P.q : ℝ) * c4 * nA / nB) * (gdot * B 0 1) := by
      have hq_pos : (0 : ℝ) < (P.q : ℝ) := by exact_mod_cast (by have := P.hq; omega : 0 < P.q)
      exact mul_pos (by positivity) hBg
    linarith
  have h1c4_pos : 0 < 1 + c4 := by linarith
  have hratio : P.muA * gdot ^ 2 / (1 + c4) < gdot * A 0 1 / nA := by
    rw [div_lt_div_iff₀ h1c4_pos hnA]
    nlinarith
  have hc4_eq : c4 = P.c4Eq + (2 / 3 : ℝ) * P.xi4 * P.muA * (gdot * A 0 1 / nA) := by
    dsimp [c4]
    rw [CascadeCoefficients.scissionRateA_def, frobInner_rateOfStrain_simpleShear, ← hAsym]
    ring
  have hxi4_nn := P.hxi4_nonneg
  have hmuA_pos := P.muA_pos
  have hc4_lb : (2 / 3 : ℝ) * P.xi4 * P.muA * (P.muA * gdot ^ 2 / (1 + c4)) ≤ c4 := by
    have hmul : (2 / 3 : ℝ) * P.xi4 * P.muA * (P.muA * gdot ^ 2 / (1 + c4)) ≤
        (2 / 3 : ℝ) * P.xi4 * P.muA * (gdot * A 0 1 / nA) := by
      gcongr
    linarith [P.hc4_pos]
  have hmul := mul_le_mul_of_nonneg_right hc4_lb (le_of_lt h1c4_pos)
  have hcancel : (2 / 3 : ℝ) * P.xi4 * P.muA * (P.muA * gdot ^ 2 / (1 + c4)) * (1 + c4) =
      (2 / 3 : ℝ) * P.xi4 * P.muA ^ 2 * gdot ^ 2 := by
    have hne : 1 + c4 ≠ 0 := ne_of_gt h1c4_pos
    field_simp
  linarith

/-- **Viscometric constitutive instability criterion** (`PR-manuscript.tex`, Section 3.2,
lines 416–454, Fig. 5): when a differentiable polymer shear stress curve `σ_{rθ}(γ̇)` exhibits
shear-thinning slope `∂σ_{rθ}/∂γ̇ < 0` stronger than the solvent viscosity (`β_s < -∂σ_{rθ}/∂γ̇`),
the total viscometric shear stress `Σ_{rθ}(γ̇) = σ_{rθ}(γ̇) + β_s γ̇` has strictly negative
derivative `∂Σ_{rθ}/∂γ̇ < 0`. -/
theorem viscometric_constitutive_instability (P : CascadeCoefficients)
    {σrθ : ℝ → ℝ} {dσrθ gdot : ℝ}
    (hσ : HasDerivAt σrθ dσrθ gdot) (hcrit : P.betaS < -dσrθ) :
    HasDerivAt (fun x ↦ σrθ x + P.betaS * x) (dσrθ + P.betaS) gdot ∧
    dσrθ + P.betaS < 0 := by
  refine ⟨hσ.add (by simpa using (hasDerivAt_id gdot).const_mul P.betaS), ?_⟩
  linarith

/-- Joint non-vacuity witness for `IsSteadyHomogeneousShear` at `γ̇ = 1` with strictly positive
flow-enhanced scission sensitivities `ξ_1, ξ_4 > 0`. -/
noncomputable def steadyShearWitness : CascadeCoefficients where
  p := 2
  q := 3
  α := 2
  β := 2
  epsB := 1 / 100
  epsC := 1 / 1000
  c1Eq := 1
  c2Eq := 6
  c3Eq := 2
  c4Eq := 1
  xi1 := 2183850 / 259
  xi4 := 4853 / 4544
  betaS := 1 / 100000
  hp := by decide
  hq := by decide
  hα := by norm_num
  hβ := by norm_num
  hmass := by norm_num
  hepsC_pos := by norm_num
  heps_lt := by norm_num
  hepsB_lt := by norm_num
  hc1_pos := by norm_num
  hc2_pos := by norm_num
  hc3_pos := by norm_num
  hc4_pos := by norm_num
  hxi1_nonneg := by norm_num
  hxi4_nonneg := by norm_num
  hbetaS_nonneg := by norm_num

/-- Explicit rational solution witnessing that `IsSteadyHomogeneousShear` is jointly inhabited
at nonzero shear rate `γ̇ = 1` with `ξ_1, ξ_4 > 0` and strictly positive `N_1 > 0`. -/
theorem steadyShearWitness_nonvacuous :
    let A01 : ℝ := 5112 / 14559
    let B01 : ℝ := 259 / 14559
    let C01 : ℝ := 34 / 14559
    let A11 : ℝ := 1 / 2 + 102897644 / 14559 ^ 2
    let B11 : ℝ := 1 / 3 + 3663500 / 14559 ^ 2
    let C11 : ℝ := 1 / 3 + 468275 / 14559 ^ 2
    let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 1 / 2 | 0, 1 => A01 | 1, 0 => A01 | 1, 1 => A11 | 2, 2 => 1 / 2 | _, _ => 0
    let B : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 1 / 3 | 0, 1 => B01 | 1, 0 => B01 | 1, 1 => B11 | 2, 2 => 1 / 3 | _, _ => 0
    let C : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 1 / 3 | 0, 1 => C01 | 1, 0 => C01 | 1, 1 => C11 | 2, 2 => 1 / 3 | _, _ => 0
    IsSteadyHomogeneousShear steadyShearWitness 1 (1 / 2) 1 2 A B C ∧
    0 < firstNormalStressDiff steadyShearWitness A B C := by
  dsimp only [IsSteadyHomogeneousShear]
  have hc1_eq : steadyShearWitness.scissionRateB (rateOfStrain (simpleShearGrad 1)) 1
      (Matrix.of fun i j ↦ match i, j with
        | 0, 0 => 1 / 3 | 0, 1 => 259 / 14559 | 1, 0 => 259 / 14559
        | 1, 1 => 1 / 3 + 3663500 / 14559 ^ 2 | 2, 2 => 1 / 3 | _, _ => 0) = 3 := by
    rw [CascadeCoefficients.scissionRateB_def, frobInner_rateOfStrain_simpleShear]
    simp only [steadyShearWitness, CascadeCoefficients.muB_def, CascadeCoefficients.muA_def,
      Matrix.of_apply]
    norm_num
  have hc4_eq : steadyShearWitness.scissionRateA (rateOfStrain (simpleShearGrad 1)) (1 / 2)
      (Matrix.of fun i j ↦ match i, j with
        | 0, 0 => 1 / 2 | 0, 1 => 5112 / 14559 | 1, 0 => 5112 / 14559
        | 1, 1 => 1 / 2 + 102897644 / 14559 ^ 2 | 2, 2 => 1 / 2 | _, _ => 0) = 2 := by
    rw [CascadeCoefficients.scissionRateA_def, frobInner_rateOfStrain_simpleShear]
    simp only [steadyShearWitness, CascadeCoefficients.muA_def, Matrix.of_apply]
    norm_num
  rw [hc1_eq, hc4_eq]
  refine ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ?_⟩
  · simp [steadyShearWitness]; norm_num
  · simp [steadyShearWitness]; norm_num
  · simp [steadyShearWitness]; norm_num
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [steadyShearWitness, CascadeCoefficients.muA_def, upperConvected_apply,
        simpleShearGrad_apply] <;> norm_num
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [steadyShearWitness, CascadeCoefficients.muA_def, upperConvected_apply,
        simpleShearGrad_apply] <;> norm_num
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [steadyShearWitness, CascadeCoefficients.muA_def, upperConvected_apply,
        simpleShearGrad_apply] <;> norm_num
  · simp [firstNormalStressDiff_def, steadyShearWitness]
    norm_num

end

end Papers.arxiv_2606_31059
