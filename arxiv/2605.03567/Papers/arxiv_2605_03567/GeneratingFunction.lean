module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Bernini, Stefano Bilotta, Elisa
   Pergola, "An Identity for Catalan Numbers via Restricted Dyck Paths", arXiv:2605.03567,
   https://arxiv.org/abs/2605.03567. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Papers.arxiv_2605_03567.SuccessionRules
public import Papers.arxiv_2605_03567.PolynomialSystem

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multivariate and Univariate Generating Functions of `𝒟^{(h,k)}`

This module formalizes Section 4 (`\label{enum}`, `main.tex:226–470`) of `arXiv:2605.03567`:
- the `k`-variate generating function `f(x, y, y_0, ..., y_{k-3})` and its label-stratified
  components `F_1, ..., F_h` and `T_0, ..., T_{k-3}` in
  `(MvPolynomial (Option (Fin (k - 2))) ℤ)⟦X⟧`, together with Eq. and all
  multivariate functional equations (`main.tex:281–367`);
- specialization at `y = y_0 = ... = y_{k-3} = 1` yielding `F_r(x)`, `T_s(x)`, and `D^{(h,k)}(x)`
  in `ℤ⟦X⟧` and `ℚ⟦X⟧`;
- the linear systems (`\label{F_hk}`, `main.tex:392–402`) and (`\label{F2_hk}` / `A F = b`,
  `main.tex:404–432`);
- the closed-form solution Eq. (`\label{candidate}`, `main.tex:445–450`) in both cleared-denominator
  `ℤ⟦X⟧` form and rational `ℚ⟦X⟧` form.

## Main definitions

- `Papers.arxiv_2605_03567.mvFSeries`, `Papers.arxiv_2605_03567.mvTSeries`,
  `Papers.arxiv_2605_03567.mvTotalSeries`: `k`-variate generating functions.
- `Papers.arxiv_2605_03567.fSeries`, `Papers.arxiv_2605_03567.tSeries`,
  `Papers.arxiv_2605_03567.dyckSeries`: univariate generating functions in `ℤ⟦X⟧`.

## Main results

- `Papers.arxiv_2605_03567.mvTotalSeries_eq_sum`: Eq..
- `Papers.arxiv_2605_03567.mvFSeries_zero`, `Papers.arxiv_2605_03567.mvFSeries_succ_eq`,
  `Papers.arxiv_2605_03567.mvTSeries_zero_eq`, `Papers.arxiv_2605_03567.mvTSeries_succ_eq`:
  multivariate functional equations (`main.tex:281–367`).
- `Papers.arxiv_2605_03567.tSeries_eq_X_pow_mul_fSeries_last`: `T_s(x) = x^{s+1} F_h(x)`.
- `Papers.arxiv_2605_03567.ecoMatrix_mulVec_fSeries`: `A F = b` (`main.tex:419`).
- `Papers.arxiv_2605_03567.sPoly_mul_fSeries_eq_candidateNum` and
  `Papers.arxiv_2605_03567.fSeries_rat_eq_candidate`: Eq..
-/

public section

namespace Papers.arxiv_2605_03567

open Finset

/-! ### `k`-variate generating functions (Section 4, `main.tex:233–370`) -/

/-- The variable `y` in `MvPolynomial (Option (Fin (k - 2))) ℤ`. -/
noncomputable def mvVarY (k : ℕ) : MvPolynomial (Option (Fin (k - 2))) ℤ :=
  MvPolynomial.X none

/-- The variable `y_s` (`0 ≤ s ≤ k - 3`) in `MvPolynomial (Option (Fin (k - 2))) ℤ`. -/
noncomputable def mvVarYs {k : ℕ} (s : Fin (k - 2)) : MvPolynomial (Option (Fin (k - 2))) ℤ :=
  MvPolynomial.X (some s)

/-- The `k`-variate generating function `F_{r+1}(x, y, y_0, ..., y_{k-3})` for paths with label
`(r + 1)` (`main.tex:265`). -/
noncomputable def mvFSeries {h k : ℕ} (hh : 2 ≤ h) (r : Fin h) :
    PowerSeries (MvPolynomial (Option (Fin (k - 2))) ℤ) :=
  PowerSeries.mk fun n ↦
    (labelCount (k := k) hh n (.num r) : MvPolynomial _ ℤ) * mvVarY k ^ (r.val + 1)

/-- The `k`-variate generating function `T_s(x, y, y_0, ..., y_{k-3})` for paths with label `(h_s)`
(`main.tex:269–270`). -/
noncomputable def mvTSeries {h k : ℕ} (hh : 2 ≤ h) (s : Fin (k - 2)) :
    PowerSeries (MvPolynomial (Option (Fin (k - 2))) ℤ) :=
  PowerSeries.mk fun n ↦
    (labelCount (k := k) hh n (.high s) : MvPolynomial _ ℤ) * mvVarYs s ^ h

/-- The total `k`-variate generating function `f(x, y, y_0, ..., y_{k-3})` (`main.tex:235–239`),
defined directly as the sum over all paths `P ∈ 𝒟^{(h,k)}` weighted by `x^{|P|} y^{F(P)}` or
`x^{|P|} y_s^h`. -/
noncomputable def mvTotalSeries {h k : ℕ} (hh : 2 ≤ h) :
    PowerSeries (MvPolynomial (Option (Fin (k - 2))) ℤ) :=
  PowerSeries.mk fun n ↦
    ∑ p : RestrictedDyck h k n,
      match ecoLabel (k := k) hh p.val with
      | .num i => mvVarY k ^ (i.val + 1)
      | .high s => mvVarYs s ^ h

/-- **Eq. (`\label{genFunk-var}`, `main.tex:275`)**:
`f(x, y, y_0, ..., y_{k-3}) = ∑_{i=1}^h F_i + ∑_{s=0}^{k-3} T_s`. -/
theorem mvTotalSeries_eq_sum {h k : ℕ} (hh : 2 ≤ h) :
    mvTotalSeries (k := k) hh =
      (∑ r : Fin h, mvFSeries (k := k) hh r) + ∑ s : Fin (k - 2), mvTSeries (k := k) hh s := by
  apply PowerSeries.ext
  intro n
  rw [map_add, map_sum, map_sum]
  simp only [mvTotalSeries, mvFSeries, mvTSeries, PowerSeries.coeff_mk]
  let w : EcoLabel h k → MvPolynomial (Option (Fin (k - 2))) ℤ
    | .num i => mvVarY k ^ (i.val + 1)
    | .high s => mvVarYs s ^ h
  change ∑ p : RestrictedDyck h k n, w (ecoLabel (k := k) hh p.val) = _
  rw [Fintype.sum_equiv (Equiv.sigmaFiberEquiv (fun p : RestrictedDyck h k n ↦
      ecoLabel (k := k) hh p.val)).symm
    (fun p ↦ w (ecoLabel (k := k) hh p.val))
    (fun x ↦ w x.1)
    (fun _ ↦ rfl)]
  rw [Fintype.sum_sigma]
  rw [Fintype.sum_equiv (ecoLabelEquivSum h k)
    (fun L ↦ ∑ _ : { p : RestrictedDyck h k n // ecoLabel (k := k) hh p.val = L }, w L)
    (fun x ↦
      ∑ _ : { p : RestrictedDyck h k n //
          ecoLabel (k := k) hh p.val = (ecoLabelEquivSum h k).symm x },
        w ((ecoLabelEquivSum h k).symm x))
    (fun _ ↦ by simp)]
  rw [Fintype.sum_sum_type]
  simp only [ecoLabelEquivSum_symm_inl, ecoLabelEquivSum_symm_inr]
  congr 1
  · refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, labelCount_eq_card]
    congr 2
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ by rw [ecoLabelEquivSum_symm_inl])
  · refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, labelCount_eq_card]
    congr 2
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ by rw [ecoLabelEquivSum_symm_inr])

/-- Coefficient-ring evaluation setting `y = 1` and leaving `y_0, ..., y_{k-3}` unchanged. -/
noncomputable def evalYOneHom (k : ℕ) :
    MvPolynomial (Option (Fin (k - 2))) ℤ →+* MvPolynomial (Option (Fin (k - 2))) ℤ :=
  (MvPolynomial.aeval fun v : Option (Fin (k - 2)) ↦
    match v with
    | none => (1 : MvPolynomial (Option (Fin (k - 2))) ℤ)
    | some s => MvPolynomial.X (some s)).toRingHom

/-- Coefficient-ring evaluation setting `y_s = 1` and leaving all other variables unchanged. -/
noncomputable def evalYsOneHom {k : ℕ} (s : Fin (k - 2)) :
    MvPolynomial (Option (Fin (k - 2))) ℤ →+* MvPolynomial (Option (Fin (k - 2))) ℤ :=
  (MvPolynomial.aeval fun v : Option (Fin (k - 2)) ↦
    if v = some s then (1 : MvPolynomial (Option (Fin (k - 2))) ℤ)
    else MvPolynomial.X v).toRingHom

/-- Coefficient-ring evaluation setting all auxiliary variables `y = y_0 = ... = y_{k-3} = 1`. -/
noncomputable def evalAllOneHom (k : ℕ) :
    MvPolynomial (Option (Fin (k - 2))) ℤ →+* ℤ :=
  MvPolynomial.eval₂Hom (RingHom.id ℤ) (fun _ ↦ (1 : ℤ))

private theorem evalYOneHom_mvVarY (k : ℕ) : evalYOneHom k (mvVarY k) = 1 := by
  simp [evalYOneHom, mvVarY]

private theorem evalYsOneHom_mvVarYs {k : ℕ} (s : Fin (k - 2)) :
    evalYsOneHom s (mvVarYs s) = 1 := by
  simp [evalYsOneHom, mvVarYs]

private theorem evalAllOneHom_mvVarY (k : ℕ) : evalAllOneHom k (mvVarY k) = 1 := by
  simp [evalAllOneHom, mvVarY]

private theorem evalAllOneHom_mvVarYs {k : ℕ} (s : Fin (k - 2)) :
    evalAllOneHom k (mvVarYs s) = 1 := by
  simp [evalAllOneHom, mvVarYs]

/-- **Section 4 (`main.tex:281`)**: `F_1(x, y, y_0, ..., y_{k-3}) = y`. -/
theorem mvFSeries_zero {h k : ℕ} (hh : 4 ≤ h) (hk : 3 ≤ k) :
    mvFSeries (k := k) (by omega : 2 ≤ h) ⟨0, by omega⟩ = PowerSeries.C (mvVarY k) := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero =>
    simp [mvFSeries, labelCount_zero (by omega : 2 ≤ h) (by omega : 2 ≤ k)]
  | succ n =>
    simp [mvFSeries, labelCount_num_zero_succ hh hk n]

/-- **Section 4 (`main.tex:283–357`)**: Multivariate functional equations for
`F_2, ..., F_h` (including the factor `2` on `T_{k-3}` for `F_{h-1}`). -/
theorem mvFSeries_eq_of_pos {h k : ℕ} (hh : 4 ≤ h) (hk : 3 ≤ k) {r : Fin h} (hr : 1 ≤ r.val) :
    mvFSeries (k := k) (by omega : 2 ≤ h) r =
      PowerSeries.X * PowerSeries.C (mvVarY k ^ (r.val + 1)) *
        ((∑ t ∈ Finset.univ.filter (fun t : Fin h ↦ r.val - 1 ≤ t.val),
            PowerSeries.map (evalYOneHom k) (mvFSeries (k := k) (by omega : 2 ≤ h) t)) +
         (∑ s : Fin (k - 2),
            PowerSeries.map (evalYsOneHom s) (mvTSeries (k := k) (by omega : 2 ≤ h) s)) +
         if r.val = h - 2 then
           PowerSeries.map (evalYsOneHom ⟨k - 3, by omega⟩)
             (mvTSeries (k := k) (by omega : 2 ≤ h) ⟨k - 3, by omega⟩)
         else 0) := by
  have hh2 : 2 ≤ h := by omega
  apply PowerSeries.ext
  intro n
  cases n with
  | zero =>
    have hne : (EcoLabel.num r : EcoLabel h k) ≠ .num ⟨0, by omega⟩ := by
      intro heq
      have hv : r.val = 0 := congrArg (fun x : EcoLabel h k ↦
        match x with | .num u => u.val | .high _ => 1) heq
      omega
    simp [mvFSeries, labelCount_zero hh2 (by omega : 2 ≤ k), hne]
  | succ n =>
    rw [mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul]
    simp only [mvFSeries, mvTSeries, PowerSeries.coeff_mk, map_add, map_sum,
      PowerSeries.coeff_map, map_mul, map_pow, map_natCast, evalYOneHom_mvVarY,
      evalYsOneHom_mvVarYs, one_pow, mul_one]
    rw [labelCount_num_succ hh hk n hr]
    push_cast
    split_ifs <;> simp [evalYsOneHom_mvVarYs, mul_comm, mul_add, add_assoc]

/-- **Section 4 (`main.tex:358`)**: `T_0(x, y, y_0, ..., y_{k-3}) = x y_0^h F_h(x, 1, y_0, ...)`. -/
theorem mvTSeries_zero_eq {h k : ℕ} (hh : 4 ≤ h) (hk : 3 ≤ k) :
    mvTSeries (k := k) (by omega : 2 ≤ h) ⟨0, by omega⟩ =
      PowerSeries.X * PowerSeries.C (mvVarYs ⟨0, by omega⟩ ^ h) *
        PowerSeries.map (evalYOneHom k)
          (mvFSeries (k := k) (by omega : 2 ≤ h) ⟨h - 1, by omega⟩) := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero =>
    simp [mvTSeries, labelCount_zero (by omega : 2 ≤ h) (by omega : 2 ≤ k)]
  | succ n =>
    rw [mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul]
    simp only [mvTSeries, mvFSeries, PowerSeries.coeff_mk, PowerSeries.coeff_map, map_mul,
      map_pow, map_natCast, evalYOneHom_mvVarY, one_pow, mul_one]
    rw [labelCount_high_succ hh hk n ⟨0, by omega⟩]
    simp [mul_comm]

/-- **Section 4 (`main.tex:360–366`)**:
`T_s(x, y, y_0, ..., y_{k-3}) = x y_s^h T_{s-1}(x, y, ..., 1, ...)` for `1 ≤ s ≤ k - 3`. -/
theorem mvTSeries_succ_eq {h k : ℕ} (hh : 4 ≤ h) (hk : 3 ≤ k) {s : Fin (k - 2)} (hs : 1 ≤ s.val) :
    mvTSeries (k := k) (by omega : 2 ≤ h) s =
      PowerSeries.X * PowerSeries.C (mvVarYs s ^ h) *
        PowerSeries.map (evalYsOneHom ⟨s.val - 1, by omega⟩)
          (mvTSeries (k := k) (by omega : 2 ≤ h) ⟨s.val - 1, by omega⟩) := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero =>
    simp [mvTSeries, labelCount_zero (by omega : 2 ≤ h) (by omega : 2 ≤ k)]
  | succ n =>
    rw [mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul]
    simp only [mvTSeries, PowerSeries.coeff_mk, PowerSeries.coeff_map, map_mul, map_pow,
      map_natCast, evalYsOneHom_mvVarYs, one_pow, mul_one]
    rw [labelCount_high_succ hh hk n s, ite_eq_right (by omega)]
    simp [mul_comm]

/-! ### Univariate generating functions in `ℤ⟦X⟧` (Section 4, `main.tex:371–450`) -/

/-- Univariate generating function `F_{r+1}(x) = F_{r+1}(x, 1, ..., 1)` in `ℤ⟦X⟧`. -/
noncomputable def fSeries {h k : ℕ} (hh : 2 ≤ h) (r : Fin h) : PowerSeries ℤ :=
  PowerSeries.mk fun n ↦ (labelCount (k := k) hh n (.num r) : ℤ)

/-- Univariate generating function `T_s(x) = T_s(x, 1, ..., 1)` in `ℤ⟦X⟧`. -/
noncomputable def tSeries {h k : ℕ} (hh : 2 ≤ h) (s : Fin (k - 2)) : PowerSeries ℤ :=
  PowerSeries.mk fun n ↦ (labelCount (k := k) hh n (.high s) : ℤ)

/-- Univariate generating function `D^{(h,k)}(x) = ∑_{n ≥ 0} D_n^{(h,k)} x^n` in `ℤ⟦X⟧`. -/
noncomputable def dyckSeries (h k : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun n ↦ (restrictedDyckCount h k n : ℤ)

@[simp]
theorem coeff_dyckSeries (h k n : ℕ) :
    PowerSeries.coeff n (dyckSeries h k) = (restrictedDyckCount h k n : ℤ) := by
  simp [dyckSeries]

theorem evalAllOne_mvFSeries {h k : ℕ} (hh : 2 ≤ h) (r : Fin h) :
    PowerSeries.map (evalAllOneHom k) (mvFSeries (k := k) hh r) = fSeries (k := k) hh r := by
  ext n
  simp [mvFSeries, fSeries, evalAllOneHom_mvVarY]

theorem evalAllOne_mvTSeries {h k : ℕ} (hh : 2 ≤ h) (s : Fin (k - 2)) :
    PowerSeries.map (evalAllOneHom k) (mvTSeries (k := k) hh s) = tSeries (k := k) hh s := by
  ext n
  simp [mvTSeries, tSeries, evalAllOneHom_mvVarYs]

theorem evalAllOne_mvTotalSeries {h k : ℕ} (hh : 2 ≤ h) :
    PowerSeries.map (evalAllOneHom k) (mvTotalSeries (k := k) hh) = dyckSeries h k := by
  rw [mvTotalSeries_eq_sum, map_add, map_sum, map_sum]
  simp_rw [evalAllOne_mvFSeries, evalAllOne_mvTSeries]
  ext n
  rw [map_add, map_sum, map_sum]
  simp only [fSeries, tSeries, dyckSeries, PowerSeries.coeff_mk]
  rw [restrictedDyckCount_eq_sum_labelCount hh n]
  push_cast
  rfl

/-- `D^{(h,k)}(x) = ∑_{i=1}^h F_i(x) + ∑_{s=0}^{k-3} T_s(x)` (`main.tex:373`). -/
theorem dyckSeries_eq_sum {h k : ℕ} (hh : 2 ≤ h) :
    dyckSeries h k =
      (∑ r : Fin h, fSeries (k := k) hh r) + ∑ s : Fin (k - 2), tSeries (k := k) hh s := by
  rw [← evalAllOne_mvTotalSeries (k := k) hh, mvTotalSeries_eq_sum, map_add, map_sum, map_sum]
  simp_rw [evalAllOne_mvFSeries, evalAllOne_mvTSeries]

/-- **Section 4 (`main.tex:385,400`)**: `T_s(x) = x^{s+1} F_h(x)` for `0 ≤ s ≤ k - 3`. -/
theorem tSeries_eq_X_pow_mul_fSeries_last {h k : ℕ} (hh : 4 ≤ h) (hk : 3 ≤ k) (s : Fin (k - 2)) :
    tSeries (k := k) (by omega : 2 ≤ h) s =
      PowerSeries.X ^ (s.val + 1) * fSeries (k := k) (by omega : 2 ≤ h) ⟨h - 1, by omega⟩ := by
  have hh2 : 2 ≤ h := by omega
  rcases s with ⟨m, hm⟩
  induction m with
  | zero =>
    have h0 := congrArg (PowerSeries.map (evalAllOneHom k)) (mvTSeries_zero_eq hh hk)
    rw [evalAllOne_mvTSeries, map_mul, map_mul, PowerSeries.map_X, PowerSeries.map_C, map_pow,
      evalAllOneHom_mvVarYs, one_pow, map_one, mul_one] at h0
    have hcomp :
        PowerSeries.map (evalAllOneHom k)
          (PowerSeries.map (evalYOneHom k) (mvFSeries (k := k) hh2 ⟨h - 1, by omega⟩)) =
        fSeries (k := k) hh2 ⟨h - 1, by omega⟩ := by
      ext n
      simp [mvFSeries, fSeries, evalYOneHom_mvVarY]
    simpa [hcomp] using h0
  | succ m ih =>
    have h1 := congrArg (PowerSeries.map (evalAllOneHom k))
      (mvTSeries_succ_eq hh hk (s := ⟨m + 1, hm⟩) (by dsimp; omega))
    rw [evalAllOne_mvTSeries, map_mul, map_mul, PowerSeries.map_X, PowerSeries.map_C, map_pow,
      evalAllOneHom_mvVarYs, one_pow, map_one, mul_one] at h1
    have hcomp :
        PowerSeries.map (evalAllOneHom k)
          (PowerSeries.map (evalYsOneHom ⟨m, by omega⟩) (mvTSeries (k := k) hh2 ⟨m, by omega⟩)) =
        tSeries (k := k) hh2 ⟨m, by omega⟩ := by
      ext n
      simp [mvTSeries, tSeries, evalYsOneHom_mvVarYs]
    dsimp only at h1
    simp only [Nat.add_sub_cancel] at h1
    rw [hcomp, ih (by omega)] at h1
    simpa [pow_succ', mul_assoc] using h1

/-- Sum of `T_s(x)` expressed via `geomPoly k`: `∑_s T_s(x) = x · geomPoly(k) · F_h(x)`. -/
theorem sum_tSeries_eq {h k : ℕ} (hh : 4 ≤ h) (hk : 3 ≤ k) :
    ∑ s : Fin (k - 2), tSeries (k := k) (by omega : 2 ≤ h) s =
      PowerSeries.X * (geomPoly k : PowerSeries ℤ) *
        fSeries (k := k) (by omega : 2 ≤ h) ⟨h - 1, by omega⟩ := by
  simp_rw [tSeries_eq_X_pow_mul_fSeries_last hh hk]
  rw [← Finset.sum_mul]
  congr 1
  rw [geomPoly_eq_sum, toPowerSeries_sum, Finset.mul_sum]
  rw [Fin.sum_univ_eq_sum_range (fun m ↦ (PowerSeries.X : PowerSeries ℤ) ^ (m + 1)) (k - 2)]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Polynomial.coe_pow, Polynomial.coe_X, pow_succ']

/-- **Section 4 (`main.tex:439–441`)**:
`D^{(h,k)}(x) = ∑_{i=1}^h F_i(x) + x · geomPoly(k) · F_h(x)`. -/
theorem dyckSeries_eq_sum_fSeries {h k : ℕ} (hh : 4 ≤ h) (hk : 3 ≤ k) :
    dyckSeries h k =
      (∑ r : Fin h, fSeries (k := k) (by omega : 2 ≤ h) r) +
        PowerSeries.X * (geomPoly k : PowerSeries ℤ) *
          fSeries (k := k) (by omega : 2 ≤ h) ⟨h - 1, by omega⟩ := by
  rw [dyckSeries_eq_sum (by omega : 2 ≤ h), sum_tSeries_eq hh hk]

/-- **Eq. (`\label{F_hk}`, `main.tex:392–402`)**: First equation `F_1(x) = 1`. -/
theorem fSeries_zero {h k : ℕ} (hh : 4 ≤ h) (hk : 3 ≤ k) :
    fSeries (k := k) (by omega : 2 ≤ h) ⟨0, by omega⟩ = 1 := by
  have h0 := congrArg (PowerSeries.map (evalAllOneHom k)) (mvFSeries_zero hh hk)
  rw [evalAllOne_mvFSeries, PowerSeries.map_C, evalAllOneHom_mvVarY, map_one] at h0
  exact h0

/-- **Eq. (`\label{F_hk}`, `main.tex:395–399`)**: Univariate equations for `F_2, ..., F_h`. -/
theorem fSeries_eq_of_pos {h k : ℕ} (hh : 4 ≤ h) (hk : 3 ≤ k) {r : Fin h} (hr : 1 ≤ r.val) :
    fSeries (k := k) (by omega : 2 ≤ h) r =
      PowerSeries.X *
        ((∑ t ∈ Finset.univ.filter (fun t : Fin h ↦ r.val - 1 ≤ t.val),
            fSeries (k := k) (by omega : 2 ≤ h) t) +
         PowerSeries.X * (geomPoly k : PowerSeries ℤ) *
            fSeries (k := k) (by omega : 2 ≤ h) ⟨h - 1, by omega⟩ +
         if r.val = h - 2 then
           PowerSeries.X ^ (k - 2) * fSeries (k := k) (by omega : 2 ≤ h) ⟨h - 1, by omega⟩
         else 0) := by
  have hh2 : 2 ≤ h := by omega
  have hmv := congrArg (PowerSeries.map (evalAllOneHom k)) (mvFSeries_eq_of_pos hh hk hr)
  rw [evalAllOne_mvFSeries] at hmv
  rw [map_mul, map_mul, PowerSeries.map_X, PowerSeries.map_C, map_pow, evalAllOneHom_mvVarY,
    one_pow, map_one, mul_one, map_add, map_add, map_sum, map_sum] at hmv
  have hF : ∀ t : Fin h,
      PowerSeries.map (evalAllOneHom k)
          (PowerSeries.map (evalYOneHom k) (mvFSeries (k := k) hh2 t)) =
        fSeries (k := k) hh2 t := fun t ↦ by
    ext n; simp [mvFSeries, fSeries, evalYOneHom_mvVarY]
  have hT : ∀ s : Fin (k - 2),
      PowerSeries.map (evalAllOneHom k)
          (PowerSeries.map (evalYsOneHom s) (mvTSeries (k := k) hh2 s)) =
        tSeries (k := k) hh2 s := fun s ↦ by
    ext n; simp [mvTSeries, tSeries, evalYsOneHom_mvVarYs]
  simp_rw [hF, hT] at hmv
  rw [sum_tSeries_eq hh hk] at hmv
  by_cases hcond : r.val = h - 2
  · rw [ite_eq_left hcond] at hmv ⊢
    rw [hT ⟨k - 3, by omega⟩, tSeries_eq_X_pow_mul_fSeries_last hh hk ⟨k - 3, by omega⟩] at hmv
    simpa [show k - 3 + 1 = k - 2 by omega] using hmv
  · rw [ite_eq_right hcond] at hmv ⊢
    simpa using hmv

/-- Direct identity `F_2(x) = x · D^{(h,k)}(x)` following immediately from Eq. at
`i = 2`. -/
theorem fSeries_one_eq_X_mul_dyckSeries {h k : ℕ} (hh : 4 ≤ h) (hk : 3 ≤ k) :
    fSeries (k := k) (by omega : 2 ≤ h) ⟨1, by omega⟩ = PowerSeries.X * dyckSeries h k := by
  rw [fSeries_eq_of_pos hh hk (r := ⟨1, by omega⟩) le_rfl, dyckSeries_eq_sum_fSeries hh hk]
  have hne : (1 : ℕ) ≠ h - 2 := by omega
  simp [hne]

/-! ### Reduction to `A F = b` and closed-form solution -/

private theorem sum_filter_ge_sub {h : ℕ} (f : Fin h → PowerSeries ℤ) {a : ℕ} (ha : a + 1 < h) :
    (∑ t ∈ Finset.univ.filter (fun t : Fin h ↦ a ≤ t.val), f t) -
      (∑ t ∈ Finset.univ.filter (fun t : Fin h ↦ a + 1 ≤ t.val), f t) =
    f ⟨a, by omega⟩ := by
  have hsplit : Finset.univ.filter (fun t : Fin h ↦ a ≤ t.val) =
      insert ⟨a, by omega⟩ (Finset.univ.filter (fun t : Fin h ↦ a + 1 ≤ t.val)) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hnot : (⟨a, by omega⟩ : Fin h) ∉ Finset.univ.filter (fun t : Fin h ↦ a + 1 ≤ t.val) := by
    simp
  rw [hsplit, Finset.sum_insert hnot]
  ring

/-- **Eq. (`\label{F2_hk}`, `main.tex:404–432`)**: The univariate generating-function vector
`F = (F_1(x), ..., F_h(x))ᵀ` satisfies the matrix equation `A F = b` in `ℤ⟦X⟧`. -/
theorem ecoMatrix_mulVec_fSeries {h k : ℕ} (hh : 4 ≤ h) (hk : 3 ≤ k) :
    Matrix.mulVec (ecoMatrix h k) (fSeries (k := k) (by omega : 2 ≤ h)) = ecoRhs h := by
  have hh2 : 2 ≤ h := by omega
  funext i
  rw [ecoMatrix_mulVec_apply hh, ecoRhs_apply]
  split_ifs with h0 h1 h2 h3
  · exact fSeries_zero hh hk
  · have heq := fSeries_eq_of_pos hh hk (r := ⟨h - 1, by omega⟩) (by dsimp; omega)
    have hne : (h - 1 : ℕ) ≠ h - 2 := by omega
    rw [ite_eq_right hne, add_zero] at heq
    have hfilt : Finset.univ.filter (fun t : Fin h ↦ h - 1 - 1 ≤ t.val) =
        {⟨h - 2, by omega⟩, ⟨h - 1, by omega⟩} := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Fin.ext_iff]
      omega
    rw [hfilt, Finset.sum_pair (by intro e; have := congrArg Fin.val e; dsimp at this; omega)]
      at heq
    set F1 := fSeries (k := k) hh2 ⟨h - 2, by omega⟩
    set F2 := fSeries (k := k) hh2 ⟨h - 1, by omega⟩
    set G := (geomPoly k : PowerSeries ℤ)
    have hEq : F2 = PowerSeries.X * (F1 + F2 + PowerSeries.X * G * F2) := heq
    linear_combination -hEq
  · have heq1 := fSeries_eq_of_pos hh hk (r := ⟨h - 2, by omega⟩) (by dsimp; omega)
    have heq2 := fSeries_eq_of_pos hh hk (r := ⟨h - 1, by omega⟩) (by dsimp; omega)
    dsimp only at heq1 heq2
    rw [ite_eq_left rfl] at heq1
    rw [ite_eq_right (by omega : h - 1 ≠ h - 2), add_zero] at heq2
    have h1 : (h - 2 : ℕ) - 1 = h - 3 := by omega
    have h2 : (h - 1 : ℕ) - 1 = h - 3 + 1 := by omega
    simp only [h1] at heq1
    simp only [h2] at heq2
    have hdiff := sum_filter_ge_sub (fSeries (k := k) hh2) (a := h - 3) (by omega)
    have hp : (PowerSeries.X : PowerSeries ℤ) * PowerSeries.X ^ (k - 2) =
        PowerSeries.X ^ (k - 1) := by
      rw [← pow_succ', show k - 2 + 1 = k - 1 by omega]
    set S1 := ∑ t ∈ Finset.univ.filter (fun t : Fin h ↦ h - 3 ≤ t.val), fSeries (k := k) hh2 t
    set S2 := ∑ t ∈ Finset.univ.filter (fun t : Fin h ↦ h - 3 + 1 ≤ t.val), fSeries (k := k) hh2 t
    set F3 := fSeries (k := k) hh2 ⟨h - 3, by omega⟩
    set F2 := fSeries (k := k) hh2 ⟨h - 2, by omega⟩
    set F1 := fSeries (k := k) hh2 ⟨h - 1, by omega⟩
    set G := PowerSeries.X * (geomPoly k : PowerSeries ℤ) * F1
    linear_combination -heq1 + heq2 - PowerSeries.X * hdiff - F1 * hp
  · have heq1 := fSeries_eq_of_pos hh hk (r := ⟨h - 3, by omega⟩) (by dsimp; omega)
    have heq2 := fSeries_eq_of_pos hh hk (r := ⟨h - 2, by omega⟩) (by dsimp; omega)
    dsimp only at heq1 heq2
    rw [ite_eq_right (by omega : h - 3 ≠ h - 2), add_zero] at heq1
    rw [ite_eq_left rfl] at heq2
    have h1 : (h - 3 : ℕ) - 1 = h - 4 := by omega
    have h2 : (h - 2 : ℕ) - 1 = h - 4 + 1 := by omega
    simp only [h1] at heq1
    simp only [h2] at heq2
    have hdiff := sum_filter_ge_sub (fSeries (k := k) hh2) (a := h - 4) (by omega)
    have hp : (PowerSeries.X : PowerSeries ℤ) * PowerSeries.X ^ (k - 2) =
        PowerSeries.X ^ (k - 1) := by
      rw [← pow_succ', show k - 2 + 1 = k - 1 by omega]
    set S1 := ∑ t ∈ Finset.univ.filter (fun t : Fin h ↦ h - 4 ≤ t.val), fSeries (k := k) hh2 t
    set S2 := ∑ t ∈ Finset.univ.filter (fun t : Fin h ↦ h - 4 + 1 ≤ t.val), fSeries (k := k) hh2 t
    set F4 := fSeries (k := k) hh2 ⟨h - 4, by omega⟩
    set F3 := fSeries (k := k) hh2 ⟨h - 3, by omega⟩
    set F2 := fSeries (k := k) hh2 ⟨h - 2, by omega⟩
    set F1 := fSeries (k := k) hh2 ⟨h - 1, by omega⟩
    set G := PowerSeries.X * (geomPoly k : PowerSeries ℤ) * F1
    linear_combination -heq1 + heq2 - PowerSeries.X * hdiff + F1 * hp
  · have heq1 := fSeries_eq_of_pos hh hk (r := i) (by omega)
    have heq2 := fSeries_eq_of_pos hh hk (r := ⟨i.val + 1, by omega⟩) (by dsimp; omega)
    dsimp only at heq2
    rw [ite_eq_right (by omega : i.val ≠ h - 2), add_zero] at heq1
    rw [ite_eq_right (by omega : i.val + 1 ≠ h - 2), add_zero] at heq2
    have h2 : i.val + 1 - 1 = i.val - 1 + 1 := by omega
    simp only [h2] at heq2
    have hdiff := sum_filter_ge_sub (fSeries (k := k) hh2) (a := i.val - 1) (by omega)
    set S1 := ∑ t ∈ Finset.univ.filter (fun t : Fin h ↦ i.val - 1 ≤ t.val), fSeries (k := k) hh2 t
    set S2 := ∑ t ∈ Finset.univ.filter (fun t : Fin h ↦ i.val - 1 + 1 ≤ t.val),
      fSeries (k := k) hh2 t
    set Fm := fSeries (k := k) hh2 ⟨i.val - 1, by omega⟩
    set Fi := fSeries (k := k) hh2 i
    set Fp := fSeries (k := k) hh2 ⟨i.val + 1, by omega⟩
    set G := PowerSeries.X * (geomPoly k : PowerSeries ℤ) * fSeries (k := k) hh2 ⟨h - 1, by omega⟩
    linear_combination -heq1 + heq2 - PowerSeries.X * hdiff

/-- **Eq. (`\label{candidate}`, `main.tex:445–450`) in `ℤ⟦X⟧`**:
`S^{(h,k)}(x) F_i(x) = (-1)^{C(h % 2 + i + 3, 2)} x^{i - 1} S^{(h + 1 - i, k)}(x)`
for all `h ≥ 4`, `k ≥ 3`, and `1 ≤ i ≤ h` (represented by 0-indexed `i : Fin h`). -/
theorem sPoly_mul_fSeries_eq_candidateNum {h k : ℕ} (hh : 4 ≤ h) (hk : 3 ≤ k) (i : Fin h) :
    (sPoly h k : PowerSeries ℤ) * fSeries (k := k) (by omega : 2 ≤ h) i =
      (candidateNum h k i : PowerSeries ℤ) := by
  have hmul :
      Matrix.mulVec (ecoMatrix h k)
        (fun j ↦ (sPoly h k : PowerSeries ℤ) * fSeries (k := k) (by omega : 2 ≤ h) j) =
      Matrix.mulVec (ecoMatrix h k)
        (fun j ↦ (candidateNum h k j : PowerSeries ℤ)) := by
    rw [ecoMatrix_mulVec_candidateNum hh hk]
    have hsmul :
        (fun j ↦ (sPoly h k : PowerSeries ℤ) * fSeries (k := k) (by omega : 2 ≤ h) j) =
        (sPoly h k : PowerSeries ℤ) • fSeries (k := k) (by omega : 2 ≤ h) := rfl
    rw [hsmul, Matrix.mulVec_smul, ecoMatrix_mulVec_fSeries hh hk]
    rfl
  exact congrFun (ecoMatrix_mulVec_injective hh hk hmul) i

/-- **Eq. (`\label{candidate}`, `main.tex:445–450`) in rational power-series form over `ℚ⟦X⟧`**:
`F_i(x) = (-1)^{C(h % 2 + i + 3, 2)} x^{i - 1} S^{(h + 1 - i, k)}(x) / S^{(h,k)}(x)`. -/
theorem fSeries_rat_eq_candidate {h k : ℕ} (hh : 4 ≤ h) (hk : 3 ≤ k) (i : Fin h) :
    PowerSeries.map (Int.castRingHom ℚ) (fSeries (k := k) (by omega : 2 ≤ h) i) =
      PowerSeries.map (Int.castRingHom ℚ) (candidateNum h k i : PowerSeries ℤ) *
        (PowerSeries.map (Int.castRingHom ℚ) (sPoly h k : PowerSeries ℤ))⁻¹ := by
  have hne : PowerSeries.constantCoeff
      (PowerSeries.map (Int.castRingHom ℚ) (sPoly h k : PowerSeries ℤ)) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      Polynomial.coeff_coe, coeff_zero_sPoly (by omega) (by omega)]
    simp
  rw [PowerSeries.eq_mul_inv_iff_mul_eq hne, mul_comm]
  have h := congrArg (PowerSeries.map (Int.castRingHom ℚ))
    (sPoly_mul_fSeries_eq_candidateNum hh hk i)
  rwa [map_mul] at h

end Papers.arxiv_2605_03567
