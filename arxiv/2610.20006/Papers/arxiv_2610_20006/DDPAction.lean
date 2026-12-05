module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alireza Behtash, Syo Kamata,
   "Multi-Instantons and Exact-WKB Stokes Jumps in Multi-Well Quantum Mechanics",
   arXiv:2610.20006 (v1), https://arxiv.org/abs/2610.20006v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import Mathlib.RingTheory.MvPowerSeries.Order
public import Papers.arxiv_2610_20006.Quantization

import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-!
# The DDP Stokes Automorphism, Barrier-Adapted Characters, and Bion-Grade Triangularity

This module formalizes the Delabaere--Dillinger--Pham (DDP) Stokes automorphism
$\mathfrak{S}_0^{\mathrm{DDP}}$ acting on formal power series in the barrier weights
$B_1, \dots, B_{N-1}$, proves the exact quantization identity
$\mathfrak{S}_0^{\mathrm{DDP}}[Q_N^+] = Q_N^-$ for every $N \ge 1$, derives the
barrier-adapted character transformations $\mathfrak{S}_0^{\mathrm{DDP}}[Y_0] = Y_0$ and
$\mathfrak{S}_0^{\mathrm{DDP}}[Y_j] = Y_j(1 + B_j)$, and establishes bion-grade triangularity
$(\mathfrak{S}_0^{\mathrm{DDP}} - 1)\mathfrak{m}_B^K \subseteq \mathfrak{m}_B^{K+1}$ on the
localized perturbative ring $\mathbb{Q}[A_v, (1 + A_v)^{-1}][[B_1, \dots, B_{N-1}]]$.

## Main declarations

* `Papers.arxiv_2610_20006.ddpUnitFactor`, `Papers.arxiv_2610_20006.ddpActionA`:
  the DDP dressing unit $[(1 + B_{v-1})(1 + B_v)]^{(-1)^v}$ and image
  $\mathfrak{S}_0^{\mathrm{DDP}}[A_v]$ in `MvPowerSeries`.
* `Papers.arxiv_2610_20006.ddp_QPlus_eq_QMinus`: exact algebraic proof of
  $\mathfrak{S}_0^{\mathrm{DDP}}[Q_N^+] = Q_N^-$ for all $N \ge 1$.
* `Papers.arxiv_2610_20006.ddp_edgeCharZero` and `Papers.arxiv_2610_20006.ddp_edgeChar`:
  the barrier-adapted character identities for $Y_0$ and $Y_j$.
* `Papers.arxiv_2610_20006.PertCoeffRing`, `Papers.arxiv_2610_20006.ddpSeriesHom`, and
  `Papers.arxiv_2610_20006.ddp_bionTriangularity`: bion-grade triangularity on formal series
  with coefficients in $\mathbb{Q}[A_v, (1 + A_v)^{-1}]$.

## Source correspondence

Corresponds to `arXiv:2610.20006v1`, `ddp_qmi_matching_final_v1.tex`:
- Section 3.1 (`subsec:lateralQC`), Eqs. `eq:DDPaction`, `eq:generalBionTriangularity`;
- Section 7.5 (`subsec:nonlinearDDP`), Eqs. `eq:edgeCharactersPhysics`,
  `eq:edgeCharacterDDPPhysics`, `eq:QStokesPhysics`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_20006

open Finset

section DDPAutomorphism

variable {R : Type*} [CommRing R]

/-- The formal unit $1 + B_e$ in `MvPowerSeries (Fin (N - 1)) R`. -/
noncomputable def oneAddBarrierUnit {N : ℕ} (e : Fin (N - 1)) :
    (MvPowerSeries (Fin (N - 1)) R)ˣ :=
  (MvPowerSeries.isUnit_iff_constantCoeff.mpr (by simp : IsUnit (MvPowerSeries.constantCoeff
    (1 + MvPowerSeries.X e : MvPowerSeries (Fin (N - 1)) R)))).unit

@[simp]
theorem oneAddBarrierUnit_val {N : ℕ} (e : Fin (N - 1)) :
    (oneAddBarrierUnit (R := R) e).val = 1 + MvPowerSeries.X e :=
  IsUnit.unit_spec _

/-- Left barrier factor $1 + B_{v-1}$ as a formal unit (equals $1$ at $v = 0$). -/
noncomputable def leftBarrierUnit {N : ℕ} (v : Fin N) :
    (MvPowerSeries (Fin (N - 1)) R)ˣ :=
  if h : 0 < v.val then oneAddBarrierUnit ⟨v.val - 1, by omega⟩ else 1

theorem leftBarrierUnit_def {N : ℕ} (v : Fin N) :
    leftBarrierUnit (R := R) v =
      if h : 0 < v.val then oneAddBarrierUnit ⟨v.val - 1, by omega⟩ else 1 := rfl

/-- Right barrier factor $1 + B_v$ as a formal unit (equals $1$ at $v = N - 1$). -/
noncomputable def rightBarrierUnit {N : ℕ} (v : Fin N) :
    (MvPowerSeries (Fin (N - 1)) R)ˣ :=
  if h : v.val < N - 1 then oneAddBarrierUnit ⟨v.val, h⟩ else 1

theorem rightBarrierUnit_def {N : ℕ} (v : Fin N) :
    rightBarrierUnit (R := R) v =
      if h : v.val < N - 1 then oneAddBarrierUnit ⟨v.val, h⟩ else 1 := rfl

/-- The DDP dressing unit $[(1 + B_{v-1})(1 + B_v)]^{(-1)^v}$ acting on $A_v$ (`eq:DDPaction`). -/
noncomputable def ddpUnitFactor {N : ℕ} (v : Fin N) :
    (MvPowerSeries (Fin (N - 1)) R)ˣ :=
  (leftBarrierUnit v * rightBarrierUnit v) ^ (wellParitySign v)

theorem ddpUnitFactor_def {N : ℕ} (v : Fin N) :
    ddpUnitFactor (R := R) v = (leftBarrierUnit v * rightBarrierUnit v) ^ (wellParitySign v) := rfl

/-- The DDP image $\mathfrak{S}_0^{\mathrm{DDP}}[A_v] = A_v [(1 + B_{v-1})(1 + B_v)]^{(-1)^v}$
inside `MvPowerSeries (Fin (N - 1)) R` (`eq:DDPaction`). -/
noncomputable def ddpActionA {N : ℕ} (A : Fin N → R) (v : Fin N) :
    MvPowerSeries (Fin (N - 1)) R :=
  MvPowerSeries.C (A v) * (ddpUnitFactor (R := R) v).val

theorem ddpActionA_def {N : ℕ} (A : Fin N → R) (v : Fin N) :
    ddpActionA A v = MvPowerSeries.C (A v) * (ddpUnitFactor (R := R) v).val := rfl

theorem constantCoeff_oneAddBarrierUnit {N : ℕ} (e : Fin (N - 1)) :
    MvPowerSeries.constantCoeff (oneAddBarrierUnit (R := R) e).val = 1 := by
  simp

@[simp]
theorem constantCoeff_oneAddBarrierUnit_inv {N : ℕ} (e : Fin (N - 1)) :
    MvPowerSeries.constantCoeff ((oneAddBarrierUnit (R := R) e)⁻¹).val = 1 := by
  have h := congrArg MvPowerSeries.constantCoeff (oneAddBarrierUnit (R := R) e).val_inv
  simp only [map_mul, map_one, constantCoeff_oneAddBarrierUnit, one_mul] at h
  exact h

@[simp]
theorem constantCoeff_ddpUnitFactor {N : ℕ} (v : Fin N) :
    MvPowerSeries.constantCoeff (ddpUnitFactor (R := R) v).val = 1 := by
  have hL : MvPowerSeries.constantCoeff (leftBarrierUnit (R := R) v).val = 1 := by
    unfold leftBarrierUnit; split_ifs <;> simp
  have hR : MvPowerSeries.constantCoeff (rightBarrierUnit (R := R) v).val = 1 := by
    unfold rightBarrierUnit; split_ifs <;> simp
  have hLR : MvPowerSeries.constantCoeff
      (leftBarrierUnit (R := R) v * rightBarrierUnit v).val = 1 := by
    simp [hL, hR]
  unfold ddpUnitFactor
  by_cases hv : Odd (v.val + 1)
  · rw [wellParitySign_of_odd hv, zpow_neg_one]
    have h := congrArg MvPowerSeries.constantCoeff
      (leftBarrierUnit (R := R) v * rightBarrierUnit v).val_inv
    simp only [map_mul, map_one, hLR, one_mul] at h
    exact h
  · rw [wellParitySign_of_even (Nat.not_odd_iff_even.mp hv), zpow_one]
    exact hLR

@[simp]
theorem constantCoeff_ddpActionA {N : ℕ} (A : Fin N → R) (v : Fin N) :
    MvPowerSeries.constantCoeff (ddpActionA A v) = A v := by
  simp [ddpActionA_def]

/-- Inductive gauge invariant relating the two-vector recurrences of $Q_k^+$ under DDP and $Q_k^-$.
For odd $k + 1$, both entries carry the right-edge factor $(1 + B_k)^{-1}$; for even $k + 1$,
they carry $1$. -/
private theorem chainRecPair_ddp_invariant {N : ℕ} (A : Fin N → R) (k : ℕ) (hk : k < N) :
    let pPlus := chainRecPair (lateralWellFactor .plus (ddpActionA A))
      (fun v ↦ 1 + ddpActionA A v) MvPowerSeries.X k hk
    let pMinus := chainRecPair (lateralWellFactor .minus (fun v ↦ MvPowerSeries.C (A v)))
      (fun v ↦ 1 + MvPowerSeries.C (A v)) MvPowerSeries.X k hk
    let uR : MvPowerSeries (Fin (N - 1)) R := (rightBarrierUnit (R := R) ⟨k, hk⟩).val
    let bk : MvPowerSeries (Fin (N - 1)) R := barrierRight MvPowerSeries.X ⟨k, hk⟩
    if Odd (k + 1) then
      uR * pPlus.1 = pMinus.1 + bk * pMinus.2 ∧
      uR * pPlus.2 = pMinus.1 - pMinus.2
    else
      pPlus.1 = pMinus.1 + bk * pMinus.2 ∧
      pPlus.2 = pMinus.1 - pMinus.2 := by
  have huR_eq : ∀ (j : ℕ) (hj : j < N),
      (rightBarrierUnit (R := R) ⟨j, hj⟩).val = 1 + barrierRight MvPowerSeries.X ⟨j, hj⟩ := by
    intro j hj
    rw [barrierRight_def]
    unfold rightBarrierUnit
    split_ifs with h <;> simp
  have hddp_odd : ∀ (j : ℕ) (hj : j < N), Odd (j + 1) →
      (leftBarrierUnit (R := R) ⟨j, hj⟩).val * (rightBarrierUnit (R := R) ⟨j, hj⟩).val *
        ddpActionA A ⟨j, hj⟩ = MvPowerSeries.C (A ⟨j, hj⟩) := by
    intro j hj hodd
    rw [ddpActionA_def, ddpUnitFactor, wellParitySign_of_odd hodd, zpow_neg_one]
    have hinv : ((leftBarrierUnit (R := R) ⟨j, hj⟩).val *
          (rightBarrierUnit (R := R) ⟨j, hj⟩).val) *
        ((leftBarrierUnit (R := R) ⟨j, hj⟩ * rightBarrierUnit ⟨j, hj⟩)⁻¹).val = 1 := by
      rw [← Units.val_mul]
      exact (leftBarrierUnit (R := R) ⟨j, hj⟩ * rightBarrierUnit ⟨j, hj⟩).val_inv
    rw [mul_left_comm _ (MvPowerSeries.C _), hinv, mul_one]
  have hddp_even : ∀ (j : ℕ) (hj : j < N), Even (j + 1) →
      ddpActionA A ⟨j, hj⟩ = MvPowerSeries.C (A ⟨j, hj⟩) *
        (leftBarrierUnit (R := R) ⟨j, hj⟩).val * (rightBarrierUnit (R := R) ⟨j, hj⟩).val := by
    intro j hj hev
    rw [ddpActionA_def, ddpUnitFactor, wellParitySign_of_even hev, zpow_one, Units.val_mul,
      mul_assoc]
  induction k with
  | zero =>
    have hodd0 : Odd (0 + 1) := ⟨0, rfl⟩
    have hnot0 : ¬ Even (0 + 1) := Nat.not_even_iff_odd.mpr hodd0
    have hL0 : (leftBarrierUnit (R := R) ⟨0, hk⟩).val = 1 := by simp [leftBarrierUnit]
    have hA0 := hddp_odd 0 hk hodd0
    rw [hL0, one_mul] at hA0
    simp only [hodd0, ↓reduceIte, chainRecPair_zero, lateralWellFactor_def,
      lateralParityMatch_plus, lateralParityMatch_minus, hnot0]
    rw [mul_add, mul_one, hA0, huR_eq 0 hk]
    constructor <;> ring
  | succ k ih =>
    have hk' : k < N := by omega
    have hprev := ih hk'
    have hLsucc : (leftBarrierUnit (R := R) ⟨k + 1, hk⟩).val =
        1 + MvPowerSeries.X ⟨k, by omega⟩ := by
      have hpos : 0 < k + 1 := Nat.succ_pos k
      simp [leftBarrierUnit, hpos]
    have hRprev : (rightBarrierUnit (R := R) ⟨k, hk'⟩).val =
        1 + MvPowerSeries.X ⟨k, by omega⟩ := by
      have hlt : k < N - 1 := by omega
      simp [rightBarrierUnit, hlt]
    have hbprev : barrierRight (R := MvPowerSeries (Fin (N - 1)) R) MvPowerSeries.X ⟨k, hk'⟩ =
        MvPowerSeries.X ⟨k, by omega⟩ := by
      have hlt : k < N - 1 := by omega
      simp [barrierRight_def, hlt]
    set pP := chainRecPair (lateralWellFactor .plus (ddpActionA A))
      (fun v ↦ 1 + ddpActionA A v) MvPowerSeries.X k hk'
    set pM := chainRecPair (lateralWellFactor .minus (fun v ↦ MvPowerSeries.C (A v)))
      (fun v ↦ 1 + MvPowerSeries.C (A v)) MvPowerSeries.X k hk'
    set Xk : MvPowerSeries (Fin (N - 1)) R := MvPowerSeries.X ⟨k, by omega⟩
    set uRk : (MvPowerSeries (Fin (N - 1)) R)ˣ := rightBarrierUnit ⟨k, hk'⟩
    set uRk1 : (MvPowerSeries (Fin (N - 1)) R)ˣ := rightBarrierUnit ⟨k + 1, hk⟩
    set bk1 : MvPowerSeries (Fin (N - 1)) R := barrierRight MvPowerSeries.X ⟨k + 1, hk⟩
    set Ak1 : MvPowerSeries (Fin (N - 1)) R := MvPowerSeries.C (A ⟨k + 1, hk⟩)
    by_cases hodd : Odd (k + 1 + 1)
    · have hev : Even (k + 1) := by rcases hodd with ⟨m, hm⟩; exact ⟨m, by omega⟩
      have hnot_odd_prev : ¬ Odd (k + 1) := Nat.not_odd_iff_even.mpr hev
      have hnot_even_curr : ¬ Even (k + 1 + 1) := Nat.not_even_iff_odd.mpr hodd
      simp only [hnot_odd_prev, ↓reduceIte] at hprev
      obtain ⟨h1, h2⟩ := hprev
      have h1' : pP.1 = pM.1 + Xk * pM.2 := by simpa [pP, pM, hbprev, Xk] using h1
      have h2' : pP.2 = pM.1 - pM.2 := by simpa [pP, pM] using h2
      have hsumP : pP.1 + Xk * pP.2 = (1 + Xk) * pM.1 := by rw [h1', h2']; ring
      have hA := hddp_odd (k + 1) hk hodd
      rw [hLsucc] at hA
      have hA_mul : uRk1.val * (ddpActionA A ⟨k + 1, hk⟩ * ((1 + Xk) * pM.1)) =
          Ak1 * pM.1 := by
        calc
          uRk1.val * (ddpActionA A ⟨k + 1, hk⟩ * ((1 + Xk) * pM.1))
            = ((1 + Xk) * uRk1.val * ddpActionA A ⟨k + 1, hk⟩) * pM.1 := by ring
          _ = Ak1 * pM.1 := by rw [hA]
      simp only [hodd, ↓reduceIte, chainRecPair_succ, lateralWellFactor_def,
        lateralParityMatch_plus, lateralParityMatch_minus, hnot_even_curr]
      change uRk1.val * ((1 + ddpActionA A ⟨k + 1, hk⟩) * pP.1 +
          Xk * ddpActionA A ⟨k + 1, hk⟩ * pP.2) =
          ((1 + Ak1) * pM.1 + Xk * 1 * pM.2) + bk1 * (1 * (pM.1 + Xk * pM.2)) ∧
        uRk1.val * (ddpActionA A ⟨k + 1, hk⟩ * (pP.1 + Xk * pP.2)) =
          ((1 + Ak1) * pM.1 + Xk * 1 * pM.2) - 1 * (pM.1 + Xk * pM.2)
      have huR1 : uRk1.val = 1 + bk1 := huR_eq (k + 1) hk
      constructor
      · calc
          uRk1.val * ((1 + ddpActionA A ⟨k + 1, hk⟩) * pP.1 +
              Xk * ddpActionA A ⟨k + 1, hk⟩ * pP.2)
            = uRk1.val * pP.1 +
                uRk1.val * (ddpActionA A ⟨k + 1, hk⟩ * (pP.1 + Xk * pP.2)) := by ring
          _ = (1 + bk1) * (pM.1 + Xk * pM.2) + Ak1 * pM.1 := by
                rw [hsumP, hA_mul, huR1, h1']
          _ = ((1 + Ak1) * pM.1 + Xk * 1 * pM.2) + bk1 * (1 * (pM.1 + Xk * pM.2)) := by ring
      · rw [hsumP, hA_mul]; ring
    · have hev : Even (k + 1 + 1) := Nat.not_odd_iff_even.mp hodd
      have hodd_prev : Odd (k + 1) := by rcases hev with ⟨m, hm⟩; exact ⟨m - 1, by omega⟩
      simp only [hodd_prev, ↓reduceIte] at hprev
      obtain ⟨h1, h2⟩ := hprev
      have h1' : (1 + Xk) * pP.1 = pM.1 + Xk * pM.2 := by
        simpa [pP, pM, hRprev, hbprev, Xk] using h1
      have h2' : (1 + Xk) * pP.2 = pM.1 - pM.2 := by
        simpa [pP, pM, hRprev, Xk] using h2
      have hunit : IsUnit (1 + Xk) := by rw [← hRprev]; exact uRk.isUnit
      have hsumP : pP.1 + Xk * pP.2 = pM.1 := by
        apply hunit.mul_left_cancel
        calc
          (1 + Xk) * (pP.1 + Xk * pP.2)
            = (1 + Xk) * pP.1 + Xk * ((1 + Xk) * pP.2) := by ring
          _ = (pM.1 + Xk * pM.2) + Xk * (pM.1 - pM.2) := by rw [h1', h2']
          _ = (1 + Xk) * pM.1 := by ring
      have hA := hddp_even (k + 1) hk hev
      rw [hLsucc, huR_eq (k + 1) hk] at hA
      simp only [hodd, ↓reduceIte, chainRecPair_succ, lateralWellFactor_def,
        lateralParityMatch_plus, lateralParityMatch_minus, hev]
      change (1 + ddpActionA A ⟨k + 1, hk⟩) * pP.1 + Xk * 1 * pP.2 =
          ((1 + Ak1) * pM.1 + Xk * Ak1 * pM.2) + bk1 * (Ak1 * (pM.1 + Xk * pM.2)) ∧
        1 * (pP.1 + Xk * pP.2) =
          ((1 + Ak1) * pM.1 + Xk * Ak1 * pM.2) - Ak1 * (pM.1 + Xk * pM.2)
      constructor
      · calc
          (1 + ddpActionA A ⟨k + 1, hk⟩) * pP.1 + Xk * 1 * pP.2
            = (pP.1 + Xk * pP.2) + Ak1 * (1 + bk1) * ((1 + Xk) * pP.1) := by rw [hA]; ring
          _ = pM.1 + Ak1 * (1 + bk1) * (pM.1 + Xk * pM.2) := by rw [hsumP, h1']
          _ = ((1 + Ak1) * pM.1 + Xk * Ak1 * pM.2) + bk1 * (Ak1 * (pM.1 + Xk * pM.2)) := by ring
      · rw [one_mul, hsumP]; ring

/-- **Exact DDP Quantization Identity (`eq:QStokesPhysics`)**: For every $N \ge 1$ and every
commutative ring $R$, the DDP Stokes automorphism maps the upper lateral quantization function
$Q_N^+$ identically to the lower lateral quantization function $Q_N^-$ in
`MvPowerSeries (Fin (N - 1)) R`. -/
theorem ddp_QPlus_eq_QMinus {N : ℕ} (hN : 0 < N) (A : Fin N → R) :
    lateralQuantFunc .plus (ddpActionA A) MvPowerSeries.X =
      lateralQuantFunc .minus (fun v ↦ MvPowerSeries.C (A v)) MvPowerSeries.X := by
  rw [← chainRecPair_fst_eq_lateralQuantFunc hN .plus (ddpActionA A) MvPowerSeries.X,
      ← chainRecPair_fst_eq_lateralQuantFunc hN .minus
        (fun v ↦ MvPowerSeries.C (A v)) MvPowerSeries.X]
  have hinv := chainRecPair_ddp_invariant A (N - 1) (by omega)
  have hlast_b : barrierRight (R := MvPowerSeries (Fin (N - 1)) R) MvPowerSeries.X
      (⟨N - 1, by omega⟩ : Fin N) = 0 :=
    barrierRight_last MvPowerSeries.X (⟨N - 1, by omega⟩ : Fin N) (by dsimp only; omega)
  have hlast_u : (rightBarrierUnit (R := R) (⟨N - 1, by omega⟩ : Fin N)).val = 1 := by
    simp [rightBarrierUnit]
  dsimp only at hinv
  rw [hlast_b, hlast_u, one_mul, zero_mul, add_zero] at hinv
  split_ifs at hinv
  · exact hinv.1
  · exact hinv.1

/-! ### Barrier-adapted characters $Y_0, Y_j$ (`eq:edgeCharactersPhysics`,
`eq:edgeCharacterDDPPhysics`) -/

/-- Exact DDP transformation of the partial product $\prod_{i \le j} [(1+B_{i-1})(1+B_i)]^{(-1)^i}
= (1 + B_j)^{(-1)^j}$. -/
theorem prod_ddpUnitFactor_prefix {N : ℕ} (j : Fin (N - 1)) :
    (∏ v : Fin N with v.val ≤ j.val, ddpUnitFactor (R := R) v) =
      (oneAddBarrierUnit j) ^ ((-1 : ℤ) ^ (j.val + 1)) := by
  have hprefix : ∀ k : ℕ, (hk : k < N - 1) →
      (∏ v : Fin N with v.val ≤ k, ddpUnitFactor (R := R) v) =
        (oneAddBarrierUnit ⟨k, hk⟩) ^ ((-1 : ℤ) ^ (k + 1)) := by
    intro k hk
    induction k with
    | zero =>
      have hfilt : (Finset.univ.filter fun v : Fin N ↦ v.val ≤ 0) = {⟨0, by omega⟩} := by
        ext v; simp [Fin.ext_iff]
      rw [hfilt, Finset.prod_singleton, ddpUnitFactor, wellParitySign_def]
      have hL0 : leftBarrierUnit (R := R) (⟨0, by omega⟩ : Fin N) = 1 := by
        simp [leftBarrierUnit]
      have hR0 : rightBarrierUnit (R := R) (⟨0, by omega⟩ : Fin N) =
          oneAddBarrierUnit ⟨0, hk⟩ := by
        simp [rightBarrierUnit, hk]
      rw [hL0, hR0, one_mul]
    | succ k ih =>
      have hsplit : (Finset.univ.filter fun v : Fin N ↦ v.val ≤ k + 1) =
          insert ⟨k + 1, by omega⟩ (Finset.univ.filter fun v : Fin N ↦ v.val ≤ k) := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      have hnotMem : (⟨k + 1, by omega⟩ : Fin N) ∉
          Finset.univ.filter (fun v : Fin N ↦ v.val ≤ k) := by simp
      rw [hsplit, Finset.prod_insert hnotMem, ih (by omega)]
      have hL : leftBarrierUnit (R := R) (⟨k + 1, by omega⟩ : Fin N) =
          oneAddBarrierUnit (⟨k, by omega⟩ : Fin (N - 1)) := by
        simp [leftBarrierUnit]
      have hR : rightBarrierUnit (R := R) (⟨k + 1, by omega⟩ : Fin N) =
          oneAddBarrierUnit ⟨k + 1, hk⟩ := by
        simp [rightBarrierUnit, hk]
      rw [ddpUnitFactor, wellParitySign_def, hL, hR, mul_zpow]
      have hcancel : (oneAddBarrierUnit (R := R) (⟨k, by omega⟩ : Fin (N - 1))) ^
            ((-1 : ℤ) ^ (k + 1 + 1)) *
          (oneAddBarrierUnit (R := R) (⟨k, by omega⟩ : Fin (N - 1))) ^
            ((-1 : ℤ) ^ (k + 1)) = 1 := by
        rw [← zpow_add]
        have hsum : (-1 : ℤ) ^ (k + 1 + 1) + (-1 : ℤ) ^ (k + 1) = 0 := by rw [pow_succ]; ring
        rw [hsum, zpow_zero]
      dsimp only
      rw [mul_comm (oneAddBarrierUnit (R := R) (⟨k, by omega⟩ : Fin (N - 1)) ^ _), mul_assoc,
        hcancel, mul_one]
  exact hprefix j.val j.isLt

/-- The total product of DDP dressing units cancels identically:
$\prod_{v=1}^N [(1 + B_{v-1})(1 + B_v)]^{(-1)^v} = 1$. -/
theorem prod_ddpUnitFactor_eq_one (N : ℕ) :
    (∏ v : Fin N, ddpUnitFactor (R := R) v) = 1 := by
  cases N with
  | zero => simp
  | succ m =>
    cases m with
    | zero =>
      rw [Fin.prod_univ_one, ddpUnitFactor]
      have hL : leftBarrierUnit (R := R) (0 : Fin 1) = 1 := by simp [leftBarrierUnit]
      have hR : rightBarrierUnit (R := R) (0 : Fin 1) = 1 := by simp [rightBarrierUnit]
      rw [hL, hR, one_mul, one_zpow]
    | succ m =>
      have hsplit : (Finset.univ : Finset (Fin (m + 2))) =
          insert ⟨m + 1, by omega⟩ (Finset.univ.filter fun v : Fin (m + 2) ↦ v.val ≤ m) := by
        ext v
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, Fin.ext_iff,
          true_iff]
        omega
      have hnotMem : (⟨m + 1, by omega⟩ : Fin (m + 2)) ∉
          Finset.univ.filter (fun v : Fin (m + 2) ↦ v.val ≤ m) := by simp
      rw [hsplit, Finset.prod_insert hnotMem]
      have hpref := prod_ddpUnitFactor_prefix (R := R) (N := m + 2) ⟨m, by omega⟩
      rw [hpref]
      have hL : leftBarrierUnit (R := R) (⟨m + 1, by omega⟩ : Fin (m + 2)) =
          oneAddBarrierUnit ⟨m, by omega⟩ := by
        simp [leftBarrierUnit]
      have hR : rightBarrierUnit (R := R) (⟨m + 1, by omega⟩ : Fin (m + 2)) = 1 := by
        simp [rightBarrierUnit]
      rw [ddpUnitFactor, wellParitySign_def, hL, hR, mul_one, ← zpow_add]
      have hsum : (-1 : ℤ) ^ (m + 1 + 1) + (-1 : ℤ) ^ (m + 1) = 0 := by rw [pow_succ]; ring
      rw [hsum, zpow_zero]

/-- Exact DDP invariance of $Y_0 = \prod_{i=1}^N A_i$ (`eq:edgeCharacterDDPPhysics`). -/
theorem ddp_edgeCharZero {N : ℕ} (A : Fin N → R) :
    (∏ v : Fin N, ddpActionA A v) = MvPowerSeries.C (∏ v : Fin N, A v) := by
  simp only [ddpActionA_def, Finset.prod_mul_distrib, map_prod]
  have h1 : (∏ v : Fin N, (ddpUnitFactor (R := R) v).val) = 1 := by
    have hmap := map_prod (Units.coeHom (MvPowerSeries (Fin (N - 1)) R))
      (fun v : Fin N ↦ ddpUnitFactor (R := R) v) Finset.univ
    simpa [prod_ddpUnitFactor_eq_one] using hmap.symm
  rw [h1, mul_one]

/-- Exact DDP action on the barrier-adapted character $Y_j = (\prod_{i \le j} A_i)^{(-1)^j}$
for units $A_v \in R^\times$ (`eq:edgeCharactersPhysics`, `eq:edgeCharacterDDPPhysics`). -/
theorem ddp_edgeChar {N : ℕ} (A : Fin N → Rˣ) (j : Fin (N - 1)) :
    let ddpU : Fin N → (MvPowerSeries (Fin (N - 1)) R)ˣ :=
      fun v ↦ Units.map (MvPowerSeries.C.toMonoidHom) (A v) * ddpUnitFactor v
    let Yj : (MvPowerSeries (Fin (N - 1)) R)ˣ :=
      (∏ v : Fin N with v.val ≤ j.val,
        Units.map (MvPowerSeries.C.toMonoidHom) (A v)) ^ ((-1 : ℤ) ^ (j.val + 1))
    (∏ v : Fin N with v.val ≤ j.val, ddpU v) ^ ((-1 : ℤ) ^ (j.val + 1)) =
      Yj * oneAddBarrierUnit j := by
  intro ddpU Yj
  dsimp only [ddpU, Yj]
  rw [Finset.prod_mul_distrib, mul_zpow, prod_ddpUnitFactor_prefix, ← zpow_mul]
  have hsq : (-1 : ℤ) ^ (j.val + 1) * (-1 : ℤ) ^ (j.val + 1) = 1 := by
    rw [← mul_pow]; norm_num
  rw [hsq, zpow_one]

end DDPAutomorphism

/-! ### Localized perturbative ring and bion-grade triangularity
(`eq:generalBionTriangularity`) -/

section BionTriangularity

/-- The total perturbative denominator $\prod_{v=1}^N (1 + A_v)$ in
$\mathbb{Q}[A_1, \dots, A_N]$. -/
noncomputable def pertPolyProd (N : ℕ) : MvPolynomial (Fin N) ℚ :=
  ∏ v : Fin N, (1 + MvPolynomial.X v)

/-- The coefficient ring $\mathbb{Q}[A_1, \dots, A_N, (1 + A_1)^{-1}, \dots, (1 + A_N)^{-1}]$
in which fixed-grade exact-WKB series live. -/
abbrev PertCoeffRing (N : ℕ) : Type :=
  Localization.Away (pertPolyProd N)

/-- The canonical generator $A_v$ inside `PertCoeffRing N`. -/
noncomputable def pertA {N : ℕ} (v : Fin N) : PertCoeffRing N :=
  algebraMap (MvPolynomial (Fin N) ℚ) (PertCoeffRing N) (MvPolynomial.X v)

/-- Each $1 + A_v$ is a unit in `PertCoeffRing N`. -/
theorem isUnit_one_add_pertA {N : ℕ} (v : Fin N) :
    IsUnit (1 + pertA v : PertCoeffRing N) := by
  have hprod : IsUnit (algebraMap (MvPolynomial (Fin N) ℚ) (PertCoeffRing N) (pertPolyProd N)) :=
    IsLocalization.Away.algebraMap_isUnit (pertPolyProd N)
  dsimp only [pertPolyProd] at hprod
  rw [map_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v)] at hprod
  have h := isUnit_of_mul_isUnit_left hprod
  simpa [pertA, map_add, map_one] using h

/-- The DDP ring homomorphism on the localized coefficient ring, mapping
$A_v \mapsto \mathfrak{S}_0^{\mathrm{DDP}}[A_v]$ into
`MvPowerSeries (Fin (N - 1)) (PertCoeffRing N)`. -/
noncomputable def ddpCoeffHom (N : ℕ) :
    PertCoeffRing N →+* MvPowerSeries (Fin (N - 1)) (PertCoeffRing N) :=
  IsLocalization.Away.lift (pertPolyProd N) (g := MvPolynomial.eval₂Hom
    (MvPowerSeries.C.comp (algebraMap ℚ (PertCoeffRing N))) (ddpActionA (pertA (N := N)))) <| by
    dsimp only [pertPolyProd]
    rw [map_prod]
    refine Finset.prod_induction _ IsUnit (fun _ _ ha hb ↦ ha.mul hb) isUnit_one fun v _ ↦ ?_
    rw [MvPowerSeries.isUnit_iff_constantCoeff]
    simp only [map_add, map_one, MvPolynomial.eval₂Hom_X', constantCoeff_ddpActionA]
    exact isUnit_one_add_pertA v

/-- `constantCoeff ∘ ddpCoeffHom = id` on `PertCoeffRing N`. -/
theorem constantCoeff_ddpCoeffHom (N : ℕ) (r : PertCoeffRing N) :
    MvPowerSeries.constantCoeff (ddpCoeffHom N r) = r := by
  have hcomp : (MvPowerSeries.constantCoeff (σ := Fin (N - 1)) (R := PertCoeffRing N)).comp
      (ddpCoeffHom N) = RingHom.id (PertCoeffRing N) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (pertPolyProd N))
    apply MvPolynomial.ringHom_ext
    · intro q
      simp only [RingHom.comp_apply, RingHom.id_apply, ddpCoeffHom, IsLocalization.Away.lift_eq,
        MvPolynomial.eval₂Hom_C, MvPowerSeries.constantCoeff_C]
      rfl
    · intro v
      simp only [RingHom.comp_apply, RingHom.id_apply, ddpCoeffHom, IsLocalization.Away.lift_eq,
        MvPolynomial.eval₂Hom_X', constantCoeff_ddpActionA, pertA]
  exact RingHom.congr_fun hcomp r

/-- Underlying function of the DDP ring endomorphism `ddpSeriesHom`. -/
noncomputable def ddpSeriesFun (N : ℕ)
    (f : MvPowerSeries (Fin (N - 1)) (PertCoeffRing N)) :
    MvPowerSeries (Fin (N - 1)) (PertCoeffRing N) :=
  fun d ↦ ∑ e ∈ Finset.antidiagonal d,
    MvPowerSeries.coeff e.2 (ddpCoeffHom N (MvPowerSeries.coeff e.1 f))

private theorem coeff_ddpSeriesFun (N : ℕ)
    (f : MvPowerSeries (Fin (N - 1)) (PertCoeffRing N)) (d : Fin (N - 1) →₀ ℕ) :
    MvPowerSeries.coeff d (ddpSeriesFun N f) =
      ∑ e ∈ Finset.antidiagonal d,
        MvPowerSeries.coeff e.2 (ddpCoeffHom N (MvPowerSeries.coeff e.1 f)) := rfl

/-- The DDP ring endomorphism on formal $B$-series `MvPowerSeries (Fin (N - 1)) (PertCoeffRing N)`,
fixing each barrier variable $B_e$ and acting on coefficients via `ddpCoeffHom`. -/
noncomputable def ddpSeriesHom (N : ℕ) :
    MvPowerSeries (Fin (N - 1)) (PertCoeffRing N) →+*
      MvPowerSeries (Fin (N - 1)) (PertCoeffRing N) where
  toFun := ddpSeriesFun N
  map_one' := by
    apply MvPowerSeries.ext
    intro d
    rw [coeff_ddpSeriesFun, MvPowerSeries.coeff_one]
    by_cases hd : d = 0
    · subst hd; simp [map_one]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hd]
      refine Finset.sum_eq_zero fun e he ↦ ?_
      rw [Finset.mem_antidiagonal] at he
      by_cases he1 : e.1 = 0
      · have he2 : e.2 ≠ 0 := by intro h; exact hd (by simpa [he1, h] using he.symm)
        simp [he1, map_one, MvPowerSeries.coeff_one, he2]
      · simp [MvPowerSeries.coeff_one, he1, map_zero]
  map_zero' := by
    apply MvPowerSeries.ext
    intro d
    rw [coeff_ddpSeriesFun]
    simp [map_zero]
  map_add' f g := by
    apply MvPowerSeries.ext
    intro d
    simp only [map_add, coeff_ddpSeriesFun, Finset.sum_add_distrib]
  map_mul' f g := by
    apply MvPowerSeries.ext
    intro d
    rw [coeff_ddpSeriesFun, MvPowerSeries.coeff_mul]
    simp_rw [MvPowerSeries.coeff_mul, coeff_ddpSeriesFun]
    calc
      ∑ e ∈ Finset.antidiagonal d,
          MvPowerSeries.coeff e.2 (ddpCoeffHom N (∑ p ∈ Finset.antidiagonal e.1,
            MvPowerSeries.coeff p.1 f * MvPowerSeries.coeff p.2 g))
        = ∑ e ∈ Finset.antidiagonal d, ∑ p ∈ Finset.antidiagonal e.1,
            ∑ q ∈ Finset.antidiagonal e.2,
              MvPowerSeries.coeff q.1 (ddpCoeffHom N (MvPowerSeries.coeff p.1 f)) *
              MvPowerSeries.coeff q.2 (ddpCoeffHom N (MvPowerSeries.coeff p.2 g)) := by
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          rw [map_sum, map_sum]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [map_mul, MvPowerSeries.coeff_mul]
      _ = ∑ e ∈ Finset.antidiagonal d,
            (∑ a ∈ Finset.antidiagonal e.1,
              MvPowerSeries.coeff a.2 (ddpCoeffHom N (MvPowerSeries.coeff a.1 f))) *
            (∑ b ∈ Finset.antidiagonal e.2,
              MvPowerSeries.coeff b.2 (ddpCoeffHom N (MvPowerSeries.coeff b.1 g))) := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          let S := (Finset.antidiagonal d).sigma fun e ↦
            (Finset.antidiagonal e.1).sigma fun _ ↦ Finset.antidiagonal e.2
          have hL : (∑ e ∈ Finset.antidiagonal d, ∑ p ∈ Finset.antidiagonal e.1,
              ∑ q ∈ Finset.antidiagonal e.2,
                MvPowerSeries.coeff q.1 (ddpCoeffHom N (MvPowerSeries.coeff p.1 f)) *
                MvPowerSeries.coeff q.2 (ddpCoeffHom N (MvPowerSeries.coeff p.2 g))) =
              ∑ x ∈ S,
                MvPowerSeries.coeff x.2.2.1 (ddpCoeffHom N (MvPowerSeries.coeff x.2.1.1 f)) *
                MvPowerSeries.coeff x.2.2.2 (ddpCoeffHom N (MvPowerSeries.coeff x.2.1.2 g)) := by
            simp [S, Finset.sum_sigma']
          have hR : (∑ e ∈ Finset.antidiagonal d, ∑ a ∈ Finset.antidiagonal e.1,
              ∑ b ∈ Finset.antidiagonal e.2,
                MvPowerSeries.coeff a.2 (ddpCoeffHom N (MvPowerSeries.coeff a.1 f)) *
                MvPowerSeries.coeff b.2 (ddpCoeffHom N (MvPowerSeries.coeff b.1 g))) =
              ∑ x ∈ S,
                MvPowerSeries.coeff x.2.1.2 (ddpCoeffHom N (MvPowerSeries.coeff x.2.1.1 f)) *
                MvPowerSeries.coeff x.2.2.2 (ddpCoeffHom N (MvPowerSeries.coeff x.2.2.1 g)) := by
            simp [S, Finset.sum_sigma']
          rw [hL, hR]
          refine Finset.sum_bij
            (fun x _ ↦ ⟨(x.2.1.1 + x.2.2.1, x.2.1.2 + x.2.2.2),
              ⟨(x.2.1.1, x.2.2.1), (x.2.1.2, x.2.2.2)⟩⟩) ?_ ?_ ?_ (fun _ _ ↦ rfl)
          · intro x hx
            simp only [S, Finset.mem_sigma, Finset.mem_antidiagonal] at hx ⊢
            refine ⟨?_, trivial, trivial⟩
            calc
              (x.2.1.1 + x.2.2.1) + (x.2.1.2 + x.2.2.2)
                = (x.2.1.1 + x.2.1.2) + (x.2.2.1 + x.2.2.2) := by abel
              _ = x.1.1 + x.1.2 := by rw [hx.2.1, hx.2.2]
              _ = d := hx.1
          · intro x₁ hx₁ x₂ hx₂ h
            simp only [S, Finset.mem_sigma, Finset.mem_antidiagonal] at hx₁ hx₂
            rcases x₁ with ⟨⟨a1, b1⟩, ⟨⟨c1, d1⟩, ⟨e1, f1⟩⟩⟩
            rcases x₂ with ⟨⟨a2, b2⟩, ⟨⟨c2, d2⟩, ⟨e2, f2⟩⟩⟩
            dsimp at h hx₁ hx₂
            have hc : c1 = c2 := congrArg (fun y ↦ y.2.1.1) h
            have he : e1 = e2 := congrArg (fun y ↦ y.2.1.2) h
            have hd' : d1 = d2 := congrArg (fun y ↦ y.2.2.1) h
            have hf' : f1 = f2 := congrArg (fun y ↦ y.2.2.2) h
            subst hc he hd' hf'
            have ha : a1 = a2 := hx₁.2.1.symm.trans hx₂.2.1
            have hb : b1 = b2 := hx₁.2.2.symm.trans hx₂.2.2
            subst ha hb; rfl
          · intro y hy
            simp only [S, Finset.mem_sigma, Finset.mem_antidiagonal] at hy ⊢
            rcases y with ⟨⟨a, b⟩, ⟨⟨c, e⟩, ⟨g', h'⟩⟩⟩
            dsimp at hy
            refine ⟨⟨(c + g', e + h'), ⟨(c, g'), (e, h')⟩⟩, ⟨?_, rfl, rfl⟩, ?_⟩
            · calc
                (c + g') + (e + h') = (c + e) + (g' + h') := by abel
                _ = a + b := by rw [hy.2.1, hy.2.2]
                _ = d := hy.1
            · rw [hy.2.1, hy.2.2]

theorem coeff_ddpSeriesHom (N : ℕ) (f : MvPowerSeries (Fin (N - 1)) (PertCoeffRing N))
    (d : Fin (N - 1) →₀ ℕ) :
    MvPowerSeries.coeff d (ddpSeriesHom N f) =
      ∑ e ∈ Finset.antidiagonal d,
        MvPowerSeries.coeff e.2 (ddpCoeffHom N (MvPowerSeries.coeff e.1 f)) := rfl

@[simp]
theorem ddpSeriesHom_C (N : ℕ) (r : PertCoeffRing N) :
    ddpSeriesHom N (MvPowerSeries.C r) = ddpCoeffHom N r := by
  ext d
  rw [coeff_ddpSeriesHom, Finset.sum_eq_single (0, d)]
  · simp
  · intro e he hne
    rw [Finset.mem_antidiagonal] at he
    have he1 : e.1 ≠ 0 := by
      intro h0
      apply hne
      exact Prod.ext h0 (by simpa [h0] using he)
    simp [MvPowerSeries.coeff_C, he1, map_zero]
  · intro h
    exact absurd (by simp : (0, d) ∈ Finset.antidiagonal d) h

@[simp]
theorem ddpSeriesHom_X {N : ℕ} (e : Fin (N - 1)) :
    ddpSeriesHom N (MvPowerSeries.X e) = MvPowerSeries.X e := by
  ext d
  rw [coeff_ddpSeriesHom, MvPowerSeries.coeff_X]
  by_cases hd : d = Finsupp.single e 1
  · subst hd
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, Finset.sum_eq_single (Finsupp.single e 1, 0)]
    · simp [map_one]
    · intro p hp hne
      rw [Finset.mem_antidiagonal] at hp
      by_cases hp1 : p.1 = Finsupp.single e 1
      · exfalso; apply hne
        have hp2 : p.2 = 0 := by simpa [hp1] using hp
        exact Prod.ext hp1 hp2
      · simp [MvPowerSeries.coeff_X, hp1, map_zero]
    · intro h
      exact absurd (by simp : (Finsupp.single e 1, 0) ∈ Finset.antidiagonal (Finsupp.single e 1)) h
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hd]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    rw [Finset.mem_antidiagonal] at hp
    by_cases hp1 : p.1 = Finsupp.single e 1
    · have hp2 : p.2 ≠ 0 := by
        intro h0; exact hd (by simpa [hp1, h0] using hp.symm)
      simp [MvPowerSeries.coeff_X, hp1, map_one, MvPowerSeries.coeff_one, hp2]
    · simp [MvPowerSeries.coeff_X, hp1, map_zero]

/-- **Bion-Grade Triangularity (`eq:generalBionTriangularity`)**:
$(\mathfrak{S}_0^{\mathrm{DDP}} - 1)\mathfrak{m}_B^K \subseteq \mathfrak{m}_B^{K+1}$.
For every formal series $f \in \mathbb{Q}[A_v, (1 + A_v)^{-1}][[B_1, \dots, B_{N-1}]]$ of total
$B$-order at least $K$, the DDP variation `ddpSeriesHom N f - f` has total $B$-order at least
$K + 1$. -/
theorem ddp_bionTriangularity (N K : ℕ)
    (f : MvPowerSeries (Fin (N - 1)) (PertCoeffRing N))
    (hf : (K : ENat) ≤ f.order) :
    ((K + 1 : ℕ) : ENat) ≤ (ddpSeriesHom N f - f).order := by
  apply MvPowerSeries.nat_le_order
  intro d hd
  rw [map_sub, coeff_ddpSeriesHom]
  have hzero : ∀ p ∈ Finset.antidiagonal d, p ≠ (d, 0) →
      MvPowerSeries.coeff p.2 (ddpCoeffHom N (MvPowerSeries.coeff p.1 f)) = 0 := by
    intro p hp hne
    rw [Finset.mem_antidiagonal] at hp
    have hp2_ne : p.2 ≠ 0 := by
      intro h0
      apply hne
      exact Prod.ext (by simpa [h0] using hp) h0
    have hdeg_add : p.1.degree + p.2.degree = d.degree := by
      rw [← map_add, hp]
    have hdeg_pos : 0 < p.2.degree := by
      rw [Finsupp.degree_eq_sum]
      obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hp2_ne
      exact Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _)
        ⟨i, Finset.mem_univ i, Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)⟩
    have hp1_lt : (p.1.degree : ENat) < f.order := by
      have h1 : p.1.degree < K := by omega
      exact lt_of_lt_of_le (Nat.cast_lt.mpr h1) hf
    rw [MvPowerSeries.coeff_of_lt_order hp1_lt, map_zero, map_zero]
  rw [Finset.sum_eq_single (d, 0) hzero
    (fun h ↦ absurd (by simp : (d, 0) ∈ Finset.antidiagonal d) h)]
  have hc0 : MvPowerSeries.coeff 0 (ddpCoeffHom N (MvPowerSeries.coeff d f)) =
      MvPowerSeries.coeff d f := by
    rw [MvPowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_ddpCoeffHom]
  rw [hc0, sub_self]

end BionTriangularity

end Papers.arxiv_2610_20006
