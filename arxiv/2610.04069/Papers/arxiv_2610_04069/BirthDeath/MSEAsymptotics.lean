module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Romain Azaïs, Benoît Henry, Henri Péchoux,
"Mean squared error reduction of (plug-in) look-ahead estimators for Markov chains",
arXiv:2610.04069 (v1), https://arxiv.org/abs/2610.04069. Original paper copyright (c) 2026
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See Papers/arxiv-2610.04069/README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2610_04069.BirthDeath.ModelAndVariance
public import Papers.arxiv_2610_04069.KnownKernel.CLTAndSummability

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Birth-and-Death Process: Asymptotic MSEs and Sensitivity Limit

Formalizes Propositions 4.2 and 4.3 (`prop:birth-death-MSE-pi0`, `prop:birth-death-MSE-pi1`,
`sec-application-birth-death.tex:73-99`, `appendix3.tex:169-505`), the `L → ∞` sensitivity norm
computation `∑ x, ξ_x^2` (`appendix3.tex:580-610`), and the `ε → 0` boundary limits
(`appendix3.tex:570-575`) for the lazy birth-and-death chain on `Fin (L + 1)` in
`arXiv:2610.04069v1`:

* `prop_4_2_birth_death_mse_pi0`: `L → ∞` limit of the empirical total asymptotic variance
  `∑ x, asymptoticVarPt (bdKernel L θ ε) (bdPi L θ) 0 x`.
* `prop_4_3_birth_death_mse_pi1`: `L → ∞` limit of the 1-step look-ahead total asymptotic
  variance `∑ x, asymptoticVarPt (bdKernel L θ ε) (bdPi L θ) 1 x`.
* `deriv_bind_bdPi_bdKernel_eq`, `tendsto_sum_deriv_bind_bdPi_bdKernel_sq`, and
  `tendsto_sum_deriv_bind_bdPi_bdKernel_sq_zero`: exact sensitivity formulas and `L → ∞` limit.
* `tendsto_bd_mse_pi0_limit_eps` and `tendsto_bd_mse_pi1_limit_eps`: `ε → 0` limits used in
  asymptotic MSE comparison.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ENNReal Topology

namespace Papers.arxiv_2610_04069

/-! ### 1. Generic Geometric Helpers and Stationary Identities -/

section StationaryIdentities

private def toNatFun {L : ℕ} (f : Fin (L + 1) → ℝ) (i : ℕ) : ℝ :=
  if hi : i < L + 1 then f ⟨i, hi⟩ else 0

private lemma toNatFun_of_lt {L : ℕ} (f : Fin (L + 1) → ℝ) {i : ℕ} (hi : i < L + 1) :
    toNatFun f i = f ⟨i, hi⟩ := dite_eq_left hi

theorem sum_probReal_singleton {α : Type*} [MeasurableSpace α] [Fintype α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsProbabilityMeasure μ] :
    ∑ x : α, μ.real {x} = 1 := by
  calc ∑ x : α, μ.real {x}
      = ∑ x : α, μ.real {x} * 1 := by simp
    _ = ∫ _ : α, (1 : ℝ) ∂μ := (integral_fintype (μ := μ) .of_finite).symm
    _ = 1 := by simp [probReal_univ]

private lemma geom_sum_real {r : ℝ} (hr : 1 - r ≠ 0) (n : ℕ) :
    ∑ k ∈ Finset.range n, r ^ k = (1 - r ^ n) / (1 - r) := by
  have h := geom_sum_mul_neg r n; rw [← h]; field_simp [hr]

private lemma sum_fin_geom {r : ℝ} (hr : 1 - r ≠ 0) (L : ℕ) :
    ∑ j : Fin L, r ^ j.val = (1 - r ^ L) / (1 - r) := by
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ r ^ j) L]; exact geom_sum_real hr L

private lemma sum_fin_geom_reflect {r : ℝ} (hr : 1 - r ≠ 0) (L : ℕ) :
    ∑ j : Fin L, r ^ (L - 1 - j.val) = (1 - r ^ L) / (1 - r) := by
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ r ^ (L - 1 - j)) L,
    Finset.sum_range_reflect (fun k ↦ r ^ k) L]
  exact geom_sum_real hr L

private lemma sum_range_succ_of_pos {m : ℕ} (hm : 1 ≤ m) (g : ℕ → ℝ) :
    ∑ i ∈ Finset.range m, g i = (∑ k ∈ Finset.range (m - 1), g k) + g (m - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  simp [Finset.sum_range_succ]

private lemma sum_range_succ'_of_pos {m : ℕ} (hm : 1 ≤ m) (g : ℕ → ℝ) :
    ∑ i ∈ Finset.range m, g i = g 0 + ∑ k ∈ Finset.range (m - 1), g (k + 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  simp [Finset.sum_range_succ', add_comm]

private lemma sum_fin_split {L : ℕ} (hL : 2 ≤ L) (f : Fin (L + 1) → ℝ) :
    ∑ x : Fin (L + 1), f x =
      f 0 + (∑ k ∈ Finset.range (L - 1), toNatFun f (k + 1)) + f ⟨L, Nat.lt_succ_self L⟩ := by
  have h0 : ∑ x : Fin (L + 1), f x = ∑ i ∈ Finset.range (L + 1), toNatFun f i :=
    (Finset.sum_congr rfl fun x _ ↦ (toNatFun_of_lt f x.isLt).symm).trans
      (Fin.sum_univ_eq_sum_range (toNatFun f) (L + 1))
  rw [h0, Finset.sum_range_succ, toNatFun_of_lt f (Nat.lt_succ_self L),
    sum_range_succ'_of_pos (by omega : 1 ≤ L) (toNatFun f), toNatFun_of_lt f (Nat.succ_pos L)]
  rfl

private lemma sum_Iic_eq_sum_range {L : ℕ} (f : Fin (L + 1) → ℝ) (j : Fin L) :
    ∑ i ∈ Finset.Iic j.castSucc, f i =
      f 0 + ∑ k ∈ Finset.range j.val, toNatFun f (k + 1) := by
  have h1 : ∑ i ∈ Finset.Iic j.castSucc, f i =
      ∑ i ∈ Finset.range (j.val + 1), toNatFun f i :=
    Finset.sum_bij (fun i _ ↦ i.val)
      (fun i hi ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Fin.le_def.mp (Finset.mem_Iic.mp hi))))
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun k hk ↦ ⟨⟨k, by have := Finset.mem_range.mp hk; have := j.isLt; omega⟩,
        Finset.mem_Iic.mpr (Fin.le_def.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))), rfl⟩)
      (fun i _ ↦ (toNatFun_of_lt f i.isLt).symm)
  rw [h1, Finset.sum_range_succ', toNatFun_of_lt f (Nat.succ_pos L), add_comm]; rfl

private lemma tendsto_two_mul_nat : Tendsto (fun L : ℕ ↦ 2 * L) atTop atTop :=
  tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun _ hn ↦ by omega⟩

private lemma tendsto_bdRho_pow {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1 / 2) :
    Tendsto (fun n : ℕ ↦ bdRho θ ^ n) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (bdRho_nonneg hθ0.le (by linarith)) (bdRho_lt_one hθ1)

private lemma tendsto_bdRho_pow_sub {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1 / 2) (c : ℕ) :
    Tendsto (fun L : ℕ ↦ bdRho θ ^ (L - c)) atTop (𝓝 0) :=
  (tendsto_bdRho_pow hθ0 hθ1).comp (tendsto_sub_atTop_nat c)

private lemma tendsto_bdRho_pow_two_sub {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1 / 2) (c : ℕ) :
    Tendsto (fun L : ℕ ↦ bdRho θ ^ (2 * L - c)) atTop (𝓝 0) :=
  ((tendsto_bdRho_pow hθ0 hθ1).comp (tendsto_sub_atTop_nat c)).comp tendsto_two_mul_nat

private lemma tendsto_nat_mul_bdRho_pow {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1 / 2) :
    Tendsto (fun L : ℕ ↦ (L : ℝ) * bdRho θ ^ L) atTop (𝓝 0) := by
  have hρ0 : 0 < bdRho θ := bdRho_pos hθ0 (by linarith)
  simpa only [pow_one] using tendsto_pow_const_mul_const_pow_of_abs_lt_one 1
    ((abs_of_pos hρ0).symm ▸ bdRho_lt_one hθ1)

private lemma tendsto_bdPi_zero {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1 / 2) :
    Tendsto (fun L : ℕ ↦ (bdPi L θ).real {0}) atTop (𝓝 ((1 - bdRho θ) / 2)) := by
  have hlim := ((tendsto_const_nhds (x := 1 - bdRho θ)).div
    (((tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_bdRho_pow hθ0 hθ1)).const_mul 2)
    (by norm_num)).congr fun _ ↦ rfl
  rw [sub_zero, mul_one] at hlim
  exact hlim.congr' (eventually_atTop.mpr ⟨2, fun L hL ↦
    (bdPi_real_apply_zero (by omega) hθ0.le hθ1).symm⟩)

private lemma tendsto_bdPi_last {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1 / 2) :
    Tendsto (fun L : ℕ ↦ (bdPi L θ).real {Fin.last L}) atTop (𝓝 0) := by
  have hlim : Tendsto (fun L : ℕ ↦ (bdPi L θ).real {0} * bdRho θ ^ (L - 1)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_bdPi_zero hθ0 hθ1).mul (tendsto_bdRho_pow_sub hθ0 hθ1 1)
  exact hlim.congr' (eventually_atTop.mpr ⟨2, fun L hL ↦
    (bdPi_real_apply_last (by omega) hθ0.le hθ1).symm⟩)

private lemma bdRho_theta_identities {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1 / 2) :
    0 < bdRho θ ∧ bdRho θ < 1 ∧ (1 + bdRho θ) * θ = bdRho θ ∧
      θ = bdRho θ / (1 + bdRho θ) ∧ 1 - θ = 1 / (1 + bdRho θ) := by
  have hρ0 : 0 < bdRho θ := bdRho_pos hθ0 (by linarith)
  have h1θ : 1 - θ ≠ 0 := by linarith
  have h1ρ : 1 + bdRho θ ≠ 0 := by linarith
  refine ⟨hρ0, bdRho_lt_one hθ1, ?_, ?_, ?_⟩ <;> · rw [bdRho_def]; field_simp [h1θ]; ring

private lemma bdPi_real_mul_bdKernel0_real {L : ℕ} (hL : 2 ≤ L) {θ : ℝ} (hθ0 : 0 < θ)
    (hθ1 : θ < 1 / 2) (j : Fin L) :
    (bdPi L θ).real {j.castSucc} * (if j.val = 0 then (1 : ℝ) else θ) =
      (bdPi L θ).real {0} * bdRho θ ^ j.val := by
  have hids := bdRho_theta_identities hθ0 hθ1
  by_cases hj0 : j.val = 0
  · rw [ite_eq_left hj0, mul_one, show j.castSucc = 0 from Fin.ext hj0, hj0, pow_zero, mul_one]
  · rw [ite_eq_right hj0, bdPi_real_apply_interior hθ0.le hθ1 (by simp; omega)
        (by simp; omega), Fin.val_castSucc]
    calc (bdPi L θ).real {0} * (1 + bdRho θ) * bdRho θ ^ (j.val - 1) * θ
        = (bdPi L θ).real {0} * ((1 + bdRho θ) * θ) * bdRho θ ^ (j.val - 1) := by ring
      _ = (bdPi L θ).real {0} * (bdRho θ ^ (j.val - 1) * bdRho θ) := by rw [hids.2.2.1]; ring
      _ = (bdPi L θ).real {0} * bdRho θ ^ j.val := by
          rw [← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero hj0)]

private lemma toNatFun_bdPi_interior {L : ℕ} {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1 / 2)
    (m : ℕ) (hm1 : 1 ≤ m) (hmL : m ≤ L - 1) :
    toNatFun (fun x ↦ (bdPi L θ).real {x}) m =
      (bdPi L θ).real {0} * (1 + bdRho θ) * bdRho θ ^ (m - 1) := by
  rw [toNatFun_of_lt _ (by omega)]
  exact bdPi_real_apply_interior hθ0 hθ1 (x := ⟨m, by omega⟩) hm1 (by dsimp; omega)

private lemma sum_range_bdPi_sq_interior {L : ℕ} (hL : 2 ≤ L) {θ : ℝ} (hθ0 : 0 < θ)
    (hθ1 : θ < 1 / 2) {n : ℕ} (hn : n ≤ L - 1) :
    ∑ k ∈ Finset.range n, toNatFun (fun x ↦ (bdPi L θ).real {x} ^ 2) (k + 1) =
      (bdPi L θ).real {0} ^ 2 * (1 + bdRho θ) ^ 2 *
        ((1 - bdRho θ ^ (2 * n)) / (1 - bdRho θ ^ 2)) := by
  have h1ρ2 : 1 - bdRho θ ^ 2 ≠ 0 :=
    (sub_pos.mpr (pow_lt_one₀ (bdRho_nonneg hθ0.le (by linarith)) (bdRho_lt_one hθ1)
      two_ne_zero)).ne'
  rw [pow_mul, ← geom_sum_real h1ρ2 n, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk' := Finset.mem_range.mp hk
  rw [toNatFun_of_lt _ (by omega),
    bdPi_real_apply_interior hθ0.le hθ1 (x := ⟨k + 1, by omega⟩) (by dsimp; omega)
      (by dsimp; omega)]
  dsimp only; rw [Nat.add_sub_cancel, ← pow_mul, mul_comm 2 k, pow_mul]; ring

private lemma bdPi_cdf_eq {L : ℕ} (hL : 2 ≤ L) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1 / 2)
    (j : Fin L) :
    ∑ i ∈ Finset.Iic j.castSucc, (bdPi L θ).real {i} =
      (2 - (1 + bdRho θ) * bdRho θ ^ j.val) / (2 * (1 - bdRho θ ^ L)) := by
  have h1ρ : 1 - bdRho θ ≠ 0 := (sub_pos.mpr (bdRho_lt_one hθ1)).ne'
  have h1ρL : 1 - bdRho θ ^ L ≠ 0 :=
    (sub_pos.mpr (pow_lt_one₀ (bdRho_nonneg hθ0.le (by linarith)) (bdRho_lt_one hθ1)
      (by omega))).ne'
  rw [sum_Iic_eq_sum_range (fun i ↦ (bdPi L θ).real {i}) j]
  have hint : ∑ k ∈ Finset.range j.val, toNatFun (fun i ↦ (bdPi L θ).real {i}) (k + 1) =
      (bdPi L θ).real {0} * (1 + bdRho θ) * ((1 - bdRho θ ^ j.val) / (1 - bdRho θ)) := by
    rw [← geom_sum_real h1ρ j.val, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' := Finset.mem_range.mp hk; have hj := j.isLt
    rw [toNatFun_bdPi_interior hθ0.le hθ1 (k + 1) (by omega) (by omega), Nat.add_sub_cancel]
  rw [hint, bdPi_real_apply_zero (by omega : 1 ≤ L) hθ0.le hθ1]
  field_simp [h1ρ, h1ρL]; ring

private lemma one_sub_bdPi_cdf_eq {L : ℕ} (hL : 2 ≤ L) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1 / 2)
    (j : Fin L) :
    1 - ∑ i ∈ Finset.Iic j.castSucc, (bdPi L θ).real {i} =
      ((1 + bdRho θ) / 2 * bdRho θ ^ j.val - bdRho θ ^ L) / (1 - bdRho θ ^ L) := by
  have h1ρL : 1 - bdRho θ ^ L ≠ 0 :=
    (sub_pos.mpr (pow_lt_one₀ (bdRho_nonneg hθ0.le (by linarith)) (bdRho_lt_one hθ1)
      (by omega))).ne'
  rw [bdPi_cdf_eq hL hθ0 hθ1 j]; field_simp [h1ρL]; ring

private lemma one_sub_two_mul_bdPi_cdf_eq {L : ℕ} (hL : 2 ≤ L) {θ : ℝ} (hθ0 : 0 < θ)
    (hθ1 : θ < 1 / 2) (j : Fin L) :
    1 - 2 * ∑ i ∈ Finset.Iic j.castSucc, (bdPi L θ).real {i} =
      ((1 + bdRho θ) * bdRho θ ^ j.val - (1 + bdRho θ ^ L)) / (1 - bdRho θ ^ L) := by
  have h1ρL : 1 - bdRho θ ^ L ≠ 0 :=
    (sub_pos.mpr (pow_lt_one₀ (bdRho_nonneg hθ0.le (by linarith)) (bdRho_lt_one hθ1)
      (by omega))).ne'
  rw [bdPi_cdf_eq hL hθ0 hθ1 j]; field_simp [h1ρL]; ring

private lemma sum_bdPi_sq_eq {L : ℕ} (hL : 2 ≤ L) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1 / 2) :
    ∑ x : Fin (L + 1), (bdPi L θ).real {x} ^ 2 =
      (1 - bdRho θ) * (1 - bdRho θ ^ (2 * L - 1)) / (2 * (1 - bdRho θ ^ L) ^ 2) := by
  have hρ0 : 0 < bdRho θ := bdRho_pos hθ0 (by linarith); have hρ1 := bdRho_lt_one hθ1
  have h1ρ : 1 - bdRho θ ≠ 0 := (sub_pos.mpr hρ1).ne'
  have h1ρpos : 1 + bdRho θ ≠ 0 := by linarith
  have h1ρ2 : 1 - bdRho θ ^ 2 ≠ 0 := (sub_pos.mpr (pow_lt_one₀ hρ0.le hρ1 two_ne_zero)).ne'
  have h1ρL : 1 - bdRho θ ^ L ≠ 0 := (sub_pos.mpr (pow_lt_one₀ hρ0.le hρ1 (by omega))).ne'
  rw [sum_fin_split hL (fun x ↦ (bdPi L θ).real {x} ^ 2),
    sum_range_bdPi_sq_interior hL hθ0 hθ1 le_rfl,
    bdPi_real_apply_last (by omega : 1 ≤ L) hθ0.le hθ1,
    bdPi_real_apply_zero (by omega : 1 ≤ L) hθ0.le hθ1]
  have hpow : bdRho θ ^ (2 * L - 1) = bdRho θ * bdRho θ ^ (2 * (L - 1)) := by
    rw [← pow_succ', show 2 * (L - 1) + 1 = 2 * L - 1 by omega]
  rw [mul_pow, ← pow_mul, mul_comm (L - 1) 2, hpow]
  field_simp [h1ρ2, h1ρ, h1ρpos, h1ρL]; ring

private lemma sum_bdPi_sq_tail_eq {L : ℕ} (hL : 2 ≤ L) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1 / 2)
    (j : Fin L) :
    (∑ x : Fin (L + 1), (bdPi L θ).real {x} ^ 2) -
        (∑ x ∈ Finset.Iic j.castSucc, (bdPi L θ).real {x} ^ 2) =
      ((1 - bdRho θ ^ 2) * bdRho θ ^ (2 * j.val) - 2 * (1 - bdRho θ) * bdRho θ ^ (2 * L - 1)) /
        (4 * (1 - bdRho θ ^ L) ^ 2) := by
  have hρ0 : 0 < bdRho θ := bdRho_pos hθ0 (by linarith); have hρ1 := bdRho_lt_one hθ1
  have h1ρ : 1 - bdRho θ ≠ 0 := (sub_pos.mpr hρ1).ne'
  have h1ρpos : 1 + bdRho θ ≠ 0 := by linarith
  have h1ρ2 : 1 - bdRho θ ^ 2 ≠ 0 := (sub_pos.mpr (pow_lt_one₀ hρ0.le hρ1 two_ne_zero)).ne'
  have h1ρL : 1 - bdRho θ ^ L ≠ 0 := (sub_pos.mpr (pow_lt_one₀ hρ0.le hρ1 (by omega))).ne'
  have hiic : ∑ x ∈ Finset.Iic j.castSucc, (bdPi L θ).real {x} ^ 2 =
      (1 - bdRho θ) * (2 - (1 + bdRho θ) * bdRho θ ^ (2 * j.val)) /
        (4 * (1 - bdRho θ ^ L) ^ 2) := by
    rw [sum_Iic_eq_sum_range (fun x ↦ (bdPi L θ).real {x} ^ 2) j,
      sum_range_bdPi_sq_interior hL hθ0 hθ1 (by have := j.isLt; omega),
      bdPi_real_apply_zero (by omega : 1 ≤ L) hθ0.le hθ1]
    field_simp [h1ρ2, h1ρ, h1ρpos, h1ρL]; ring
  rw [sum_bdPi_sq_eq hL hθ0 hθ1, hiic]; field_simp [h1ρL]; ring

end StationaryIdentities

/-! ### 2. Proposition 4.2 (`prop:birth-death-MSE-pi0`) -/

section Proposition4_2

private lemma asymptoticVarPt_bdKernel_eq {L : ℕ} (hL : 2 ≤ L) {θ ε : ℝ} (hθ0 : 0 < θ)
    (hθ1 : θ < 1 / 2) (hε0 : 0 < ε) (hε1 : ε < 1) (k : ℕ) (x : Fin (L + 1)) :
    asymptoticVarPt (bdKernel L θ ε) (bdPi L θ) k x =
      (bdKernel L θ ε).asymptoticVariance (bdPi L θ)
        ((bdKernel L θ ε ^ k).integralOp (({x} : Set (Fin (L + 1))).indicator 1)) := by
  have := isMarkovKernel_bdKernel (L := L) hθ0.le (by linarith) hε0.le hε1.le
  have := isProbabilityMeasure_bdPi hL hθ0.le hθ1
  have hpi_eq := bdPiGeneral_eq_bdPi hL hθ0.le (by linarith) hθ1.ne
  have hinv : (bdKernel L θ ε).Invariant (bdPi L θ) := by
    rw [← hpi_eq]; exact invariant_bdKernel_bdPiGeneral hL hθ0.le (by linarith) hε0.le hε1.le
  have hue : IsUniformlyErgodic (bdKernel L θ ε) (bdPi L θ) := by
    rw [← hpi_eq]; exact isUniformlyErgodic_bdKernel hL hθ0 (by linarith) hε0 hε1
  rw [asymptoticVarPt_eq_asymptoticVarFun_indicator hinv k x]
  exact asymptoticVarFun_eq_asymptoticVariance hue hinv (M := 1)
    (fun y ↦ by by_cases hy : y = x <;> simp [hy]) k

private lemma asymptoticVarPt_bdKernel_zero {L : ℕ} (hL : 2 ≤ L) {θ ε : ℝ} (hθ0 : 0 < θ)
    (hθ1 : θ < 1 / 2) (hε0 : 0 < ε) (hε1 : ε < 1) (x : Fin (L + 1)) :
    asymptoticVarPt (bdKernel L θ ε) (bdPi L θ) 0 x =
      (2 / (1 - ε)) * ∑ j : Fin L, ((bdPi L θ).real {0} * bdRho θ ^ j.val)⁻¹ *
          (if j.castSucc < x then
              -(bdPi L θ).real {x} * ∑ i ∈ Finset.Iic j.castSucc, (bdPi L θ).real {i}
            else (bdPi L θ).real {x} *
              (1 - ∑ i ∈ Finset.Iic j.castSucc, (bdPi L θ).real {i})) ^ 2 -
        ((bdPi L θ).real {x} - (bdPi L θ).real {x} ^ 2) := by
  rw [asymptoticVarPt_bdKernel_eq hL hθ0 hθ1 hε0 hε1 0 x, pow_zero]
  have hop : (1 : Kernel (Fin (L + 1)) (Fin (L + 1))).integralOp
      (({x} : Set (Fin (L + 1))).indicator 1) = ({x} : Set (Fin (L + 1))).indicator 1 := by
    ext y; rw [Kernel.integralOp_apply, Kernel.one_def, Kernel.id_apply,
      integral_indicator_one (measurableSet_singleton x)]
    by_cases hy : y = x <;> simp [hy]
  rw [hop, asymptoticVariance_bdKernel_indicator hL hθ0 hθ1 hε0 hε1 x]
  refine congrArg (fun s ↦ 2 / (1 - ε) * s - _) (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [bdPi_real_mul_bdKernel0_real hL hθ0 hθ1 j]

theorem sum_asymptoticVarPt_zero_eq {L : ℕ} (hL : 2 ≤ L) {θ ε : ℝ} (hθ0 : 0 < θ)
    (hθ1 : θ < 1 / 2) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∑ x : Fin (L + 1), asymptoticVarPt (bdKernel L θ ε) (bdPi L θ) 0 x =
      (2 / (1 - ε)) *
        ((∑ x : Fin (L + 1), (bdPi L θ).real {x} ^ 2) *
          (∑ j : Fin L, (1 - ∑ i ∈ Finset.Iic j.castSucc, (bdPi L θ).real {i}) ^ 2 /
            ((bdPi L θ).real {0} * bdRho θ ^ j.val)) -
          ∑ j : Fin L, (1 - 2 * ∑ i ∈ Finset.Iic j.castSucc, (bdPi L θ).real {i}) *
            ((∑ x : Fin (L + 1), (bdPi L θ).real {x} ^ 2) -
              ∑ x ∈ Finset.Iic j.castSucc, (bdPi L θ).real {x} ^ 2) /
            ((bdPi L θ).real {0} * bdRho θ ^ j.val)) -
        1 + ∑ x : Fin (L + 1), (bdPi L θ).real {x} ^ 2 := by
  have := isProbabilityMeasure_bdPi hL hθ0.le hθ1
  set cdf : Fin L → ℝ := fun j ↦ ∑ i ∈ Finset.Iic j.castSucc, (bdPi L θ).real {i}
  set pi2L : ℝ := ∑ x : Fin (L + 1), (bdPi L θ).real {x} ^ 2
  set pi2 : Fin L → ℝ := fun j ↦ ∑ x ∈ Finset.Iic j.castSucc, (bdPi L θ).real {x} ^ 2
  have hinner (j : Fin L) :
      ∑ x : Fin (L + 1), (if j.castSucc < x then -(bdPi L θ).real {x} * cdf j
          else (bdPi L θ).real {x} * (1 - cdf j)) ^ 2 =
        (1 - cdf j) ^ 2 * pi2L - (1 - 2 * cdf j) * (pi2L - pi2 j) := by
    have hsplit : pi2L - pi2 j = ∑ x ∈ (Finset.univ : Finset (Fin (L + 1))) \
        Finset.Iic j.castSucc, (bdPi L θ).real {x} ^ 2 :=
      (Finset.sum_sdiff_eq_sub (Finset.subset_univ (Finset.Iic j.castSucc))).symm
    have hle : ∑ x ∈ Finset.Iic j.castSucc, (if j.castSucc < x then -(bdPi L θ).real {x} * cdf j
          else (bdPi L θ).real {x} * (1 - cdf j)) ^ 2 = (1 - cdf j) ^ 2 * pi2 j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [ite_eq_right (not_lt.mpr (Finset.mem_Iic.mp hx))]; ring
    have hgt : ∑ x ∈ (Finset.univ : Finset (Fin (L + 1))) \ Finset.Iic j.castSucc,
        (if j.castSucc < x then -(bdPi L θ).real {x} * cdf j
          else (bdPi L θ).real {x} * (1 - cdf j)) ^ 2 = cdf j ^ 2 * (pi2L - pi2 j) := by
      rw [hsplit, Finset.mul_sum]; refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hx' : ¬ x ≤ j.castSucc := by simpa using (Finset.mem_sdiff.mp hx).2
      rw [ite_eq_left (not_le.mp hx')]; ring
    rw [← Finset.sum_sdiff (Finset.subset_univ (Finset.Iic j.castSucc)), add_comm, hle, hgt]; ring
  have hinner' (j : Fin L) :
      ((bdPi L θ).real {0} * bdRho θ ^ j.val)⁻¹ *
        ∑ x : Fin (L + 1), (if j.castSucc < x then
            -(bdPi L θ).real {x} * ∑ i ∈ Finset.Iic j.castSucc, (bdPi L θ).real {i}
          else (bdPi L θ).real {x} *
            (1 - ∑ i ∈ Finset.Iic j.castSucc, (bdPi L θ).real {i})) ^ 2 =
        pi2L * ((1 - cdf j) ^ 2 / ((bdPi L θ).real {0} * bdRho θ ^ j.val)) -
          (1 - 2 * cdf j) * (pi2L - pi2 j) / ((bdPi L θ).real {0} * bdRho θ ^ j.val) := by
    change ((bdPi L θ).real {0} * bdRho θ ^ j.val)⁻¹ *
        ∑ x : Fin (L + 1), (if j.castSucc < x then -(bdPi L θ).real {x} * cdf j
          else (bdPi L θ).real {x} * (1 - cdf j)) ^ 2 = _
    rw [hinner j, inv_mul_eq_div]; ring
  simp_rw [asymptoticVarPt_bdKernel_zero hL hθ0 hθ1 hε0 hε1, Finset.sum_sub_distrib,
    ← Finset.mul_sum, sum_probReal_singleton (bdPi L θ)]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, hinner', Finset.sum_sub_distrib, ← Finset.mul_sum]
  dsimp only [cdf, pi2L, pi2]; ring

private lemma tendsto_sum_one_sub_cdf_sq_div {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1 / 2) :
    Tendsto (fun L : ℕ ↦
      ∑ j : Fin L, (1 - ∑ i ∈ Finset.Iic j.castSucc, (bdPi L θ).real {i}) ^ 2 /
        ((bdPi L θ).real {0} * bdRho θ ^ j.val))
      atTop (𝓝 ((1 + bdRho θ) ^ 2 / (2 * (1 - bdRho θ) ^ 2))) := by
  have hρ0 : 0 < bdRho θ := bdRho_pos hθ0 (by linarith); have hρ1 := bdRho_lt_one hθ1
  have h1ρ : 1 - bdRho θ ≠ 0 := (sub_pos.mpr hρ1).ne'
  have hexact : (fun L : ℕ ↦
      ∑ j : Fin L, (1 - ∑ i ∈ Finset.Iic j.castSucc, (bdPi L θ).real {i}) ^ 2 /
        ((bdPi L θ).real {0} * bdRho θ ^ j.val)) =ᶠ[atTop]
      fun L : ℕ ↦ (1 + bdRho θ) ^ 2 / (2 * (1 - bdRho θ) ^ 2) +
        (-(L : ℝ) * (1 + bdRho θ) * bdRho θ ^ L +
          bdRho θ ^ (L + 1) * ((1 - bdRho θ ^ L) / (1 - bdRho θ))) /
          ((1 - bdRho θ) * (1 - bdRho θ ^ L) / 2) := by
    filter_upwards [eventually_ge_atTop 2] with L hL
    have h1ρL : 1 - bdRho θ ^ L ≠ 0 := (sub_pos.mpr (pow_lt_one₀ hρ0.le hρ1 (by omega))).ne'
    have hπ0 := bdPi_real_apply_zero (by omega : 1 ≤ L) hθ0.le hθ1
    have hterm (j : Fin L) :
        (1 - ∑ i ∈ Finset.Iic j.castSucc, (bdPi L θ).real {i}) ^ 2 /
          ((bdPi L θ).real {0} * bdRho θ ^ j.val) =
        ((1 + bdRho θ) ^ 2 / 4 * bdRho θ ^ j.val - (1 + bdRho θ) * bdRho θ ^ L +
          bdRho θ ^ (L + 1) * bdRho θ ^ (L - 1 - j.val)) /
          ((1 - bdRho θ) * (1 - bdRho θ ^ L) / 2) := by
      rw [one_sub_bdPi_cdf_eq hL hθ0 hθ1 j, hπ0]
      have hpow : bdRho θ ^ (L + 1) * bdRho θ ^ (L - 1 - j.val) * bdRho θ ^ j.val =
          bdRho θ ^ (2 * L) := by rw [← pow_add, ← pow_add]; congr 1; omega
      have hsq : bdRho θ ^ (2 * L) = (bdRho θ ^ L) ^ 2 := by rw [← pow_mul, mul_comm]
      have hρj : bdRho θ ^ j.val ≠ 0 := pow_ne_zero j.val hρ0.ne'
      rw [div_pow, div_div, div_eq_div_iff (by positivity) (by positivity)]
      calc ((1 + bdRho θ) / 2 * bdRho θ ^ j.val - bdRho θ ^ L) ^ 2 *
              ((1 - bdRho θ) * (1 - bdRho θ ^ L) / 2)
          = ((1 + bdRho θ) ^ 2 / 4 * (bdRho θ ^ j.val) ^ 2 -
              (1 + bdRho θ) * bdRho θ ^ j.val * bdRho θ ^ L + bdRho θ ^ (2 * L)) *
              ((1 - bdRho θ) * (1 - bdRho θ ^ L) / 2) := by rw [hsq]; ring
        _ = ((1 + bdRho θ) ^ 2 / 4 * bdRho θ ^ j.val - (1 + bdRho θ) * bdRho θ ^ L +
              bdRho θ ^ (L + 1) * bdRho θ ^ (L - 1 - j.val)) *
              ((1 - bdRho θ ^ L) ^ 2 *
                ((1 - bdRho θ) / (2 * (1 - bdRho θ ^ L)) * bdRho θ ^ j.val)) := by
            rw [← hpow]; field_simp [h1ρL]
    simp_rw [hterm, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, sum_fin_geom h1ρ L,
      sum_fin_geom_reflect h1ρ L]
    field_simp [h1ρ, h1ρL]; ring
  have hρL := tendsto_bdRho_pow hθ0 hθ1
  have hnum : Tendsto (fun L : ℕ ↦ -(L : ℝ) * (1 + bdRho θ) * bdRho θ ^ L +
      bdRho θ ^ (L + 1) * ((1 - bdRho θ ^ L) / (1 - bdRho θ))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun L : ℕ ↦ -(L : ℝ) * (1 + bdRho θ) * bdRho θ ^ L) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        ((tendsto_nat_mul_bdRho_pow hθ0 hθ1).const_mul (-(1 + bdRho θ))).congr fun L ↦ by ring
    have h2 : Tendsto (fun L : ℕ ↦ bdRho θ ^ (L + 1) * ((1 - bdRho θ ^ L) / (1 - bdRho θ)))
        atTop (𝓝 0) := by
      simpa only [Function.comp_def, zero_mul] using
        (hρL.comp (tendsto_add_atTop_nat 1)).mul
          (((tendsto_const_nhds (x := (1 : ℝ))).sub hρL).div_const (1 - bdRho θ))
    simpa only [add_zero] using h1.add h2
  have hden : Tendsto (fun L : ℕ ↦ (1 - bdRho θ) * (1 - bdRho θ ^ L) / 2)
      atTop (𝓝 ((1 - bdRho θ) / 2)) := by
    simpa only [sub_zero, mul_one] using
      (((tendsto_const_nhds (x := (1 : ℝ))).sub hρL).const_mul (1 - bdRho θ)).div_const 2
  have herr := ((hnum.div hden (by positivity)).congr fun _ ↦ rfl).const_add
    ((1 + bdRho θ) ^ 2 / (2 * (1 - bdRho θ) ^ 2))
  rw [zero_div, add_zero] at herr; exact herr.congr' hexact.symm

private lemma tendsto_sum_one_sub_two_cdf_mul_tail {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1 / 2) :
    Tendsto (fun L : ℕ ↦
      ∑ j : Fin L, (1 - 2 * ∑ i ∈ Finset.Iic j.castSucc, (bdPi L θ).real {i}) *
        ((∑ x : Fin (L + 1), (bdPi L θ).real {x} ^ 2) -
          ∑ x ∈ Finset.Iic j.castSucc, (bdPi L θ).real {x} ^ 2) /
        ((bdPi L θ).real {0} * bdRho θ ^ j.val))
      atTop (𝓝 0) := by
  have hρ0 : 0 < bdRho θ := bdRho_pos hθ0 (by linarith); have hρ1 := bdRho_lt_one hθ1
  have h1ρ : 1 - bdRho θ ≠ 0 := (sub_pos.mpr hρ1).ne'
  have h1ρ2 : 1 - bdRho θ ^ 2 ≠ 0 := (sub_pos.mpr (pow_lt_one₀ hρ0.le hρ1 two_ne_zero)).ne'
  have hexact : (fun L : ℕ ↦
      ∑ j : Fin L, (1 - 2 * ∑ i ∈ Finset.Iic j.castSucc, (bdPi L θ).real {i}) *
        ((∑ x : Fin (L + 1), (bdPi L θ).real {x} ^ 2) -
          ∑ x ∈ Finset.Iic j.castSucc, (bdPi L θ).real {x} ^ 2) /
        ((bdPi L θ).real {0} * bdRho θ ^ j.val)) =ᶠ[atTop]
      fun L : ℕ ↦ (2 * bdRho θ ^ L * (1 - bdRho θ ^ (2 * L)) -
          2 * (L : ℝ) * (1 - bdRho θ ^ 2) * bdRho θ ^ (2 * L - 1)) /
        (2 * (1 - bdRho θ) * (1 - bdRho θ ^ L) ^ 2) := by
    filter_upwards [eventually_ge_atTop 2] with L hL
    have h1ρL : 1 - bdRho θ ^ L ≠ 0 := (sub_pos.mpr (pow_lt_one₀ hρ0.le hρ1 (by omega))).ne'
    have hπ0 := bdPi_real_apply_zero (by omega : 1 ≤ L) hθ0.le hθ1
    have hterm (j : Fin L) :
        (1 - 2 * ∑ i ∈ Finset.Iic j.castSucc, (bdPi L θ).real {i}) *
          ((∑ x : Fin (L + 1), (bdPi L θ).real {x} ^ 2) -
            ∑ x ∈ Finset.Iic j.castSucc, (bdPi L θ).real {x} ^ 2) /
          ((bdPi L θ).real {0} * bdRho θ ^ j.val) =
        ((1 + bdRho θ) * (1 - bdRho θ ^ 2) * (bdRho θ ^ 2) ^ j.val -
          2 * (1 - bdRho θ ^ 2) * bdRho θ ^ (2 * L - 1) -
          (1 + bdRho θ ^ L) * (1 - bdRho θ ^ 2) * bdRho θ ^ j.val +
          2 * (1 + bdRho θ ^ L) * (1 - bdRho θ) * bdRho θ ^ L * bdRho θ ^ (L - 1 - j.val)) /
          (2 * (1 - bdRho θ) * (1 - bdRho θ ^ L) ^ 2) := by
      rw [one_sub_two_mul_bdPi_cdf_eq hL hθ0 hθ1 j, sum_bdPi_sq_tail_eq hL hθ0 hθ1 j, hπ0]
      have hpow1 : bdRho θ ^ L * bdRho θ ^ (L - 1 - j.val) * bdRho θ ^ j.val =
          bdRho θ ^ (2 * L - 1) := by rw [← pow_add, ← pow_add]; congr 1; omega
      have hpow2 : bdRho θ ^ (2 * j.val) = bdRho θ ^ j.val * bdRho θ ^ j.val := by
        rw [← pow_add]; congr 1; omega
      rw [div_mul_div_comm, div_div, div_eq_div_iff (by positivity) (by positivity), ← pow_mul]
      have hid : ((1 + bdRho θ) * bdRho θ ^ j.val - (1 + bdRho θ ^ L)) *
          ((1 - bdRho θ ^ 2) * bdRho θ ^ (2 * j.val) -
            2 * (1 - bdRho θ) * bdRho θ ^ (2 * L - 1)) =
          ((1 + bdRho θ) * (1 - bdRho θ ^ 2) * bdRho θ ^ (2 * j.val) -
            2 * (1 - bdRho θ ^ 2) * bdRho θ ^ (2 * L - 1) -
            (1 + bdRho θ ^ L) * (1 - bdRho θ ^ 2) * bdRho θ ^ j.val +
            2 * (1 + bdRho θ ^ L) * (1 - bdRho θ) * bdRho θ ^ L *
              bdRho θ ^ (L - 1 - j.val)) * bdRho θ ^ j.val := by
        conv_rhs =>
          rw [add_mul, show (2 * (1 + bdRho θ ^ L) * (1 - bdRho θ) * bdRho θ ^ L *
              bdRho θ ^ (L - 1 - j.val)) * bdRho θ ^ j.val =
            2 * (1 + bdRho θ ^ L) * (1 - bdRho θ) *
              (bdRho θ ^ L * bdRho θ ^ (L - 1 - j.val) * bdRho θ ^ j.val) by ring, hpow1]
        rw [hpow2]; ring
      rw [show (((1 + bdRho θ) * bdRho θ ^ j.val - (1 + bdRho θ ^ L)) *
            ((1 - bdRho θ ^ 2) * bdRho θ ^ (2 * j.val) -
              2 * (1 - bdRho θ) * bdRho θ ^ (2 * L - 1))) *
            (2 * (1 - bdRho θ) * (1 - bdRho θ ^ L) ^ 2) =
          (((1 + bdRho θ) * (1 - bdRho θ ^ 2) * bdRho θ ^ (2 * j.val) -
              2 * (1 - bdRho θ ^ 2) * bdRho θ ^ (2 * L - 1) -
              (1 + bdRho θ ^ L) * (1 - bdRho θ ^ 2) * bdRho θ ^ j.val +
              2 * (1 + bdRho θ ^ L) * (1 - bdRho θ) * bdRho θ ^ L *
                bdRho θ ^ (L - 1 - j.val)) * bdRho θ ^ j.val) *
            (2 * (1 - bdRho θ) * (1 - bdRho θ ^ L) ^ 2) by rw [← hid]]
      field_simp [h1ρL]; ring
    simp_rw [hterm, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, sum_fin_geom h1ρ L,
      sum_fin_geom h1ρ2 L, sum_fin_geom_reflect h1ρ L, ← pow_mul]
    have hsq : bdRho θ ^ (2 * L) = (bdRho θ ^ L) ^ 2 := by rw [← pow_mul, mul_comm]
    field_simp [h1ρ, h1ρ2]; rw [hsq]; ring
  have hρL := tendsto_bdRho_pow hθ0 hθ1
  have hLρ2L1 : Tendsto (fun L : ℕ ↦ (L : ℝ) * bdRho θ ^ (2 * L - 1)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun L : ℕ ↦ ((L : ℝ) * bdRho θ ^ L) * bdRho θ ^ (L - 1)) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_nat_mul_bdRho_pow hθ0 hθ1).mul (tendsto_bdRho_pow_sub hθ0 hθ1 1)
    refine h0.congr' (eventually_atTop.mpr ⟨1, fun L hL1 ↦ ?_⟩)
    dsimp only; rw [mul_assoc, ← pow_add, show L + (L - 1) = 2 * L - 1 by omega]
  have hnum : Tendsto (fun L : ℕ ↦ 2 * bdRho θ ^ L * (1 - bdRho θ ^ (2 * L)) -
      2 * (L : ℝ) * (1 - bdRho θ ^ 2) * bdRho θ ^ (2 * L - 1)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun L : ℕ ↦ 2 * bdRho θ ^ L * (1 - bdRho θ ^ (2 * L))) atTop (𝓝 0) := by
      have h2L : Tendsto (fun L : ℕ ↦ bdRho θ ^ (2 * L)) atTop (𝓝 0) := by
        simpa only [Nat.sub_zero] using tendsto_bdRho_pow_two_sub hθ0 hθ1 0
      simpa only [mul_zero, sub_zero, mul_one] using
        (hρL.const_mul 2).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub h2L)
    have h2 : Tendsto (fun L : ℕ ↦ 2 * (L : ℝ) * (1 - bdRho θ ^ 2) * bdRho θ ^ (2 * L - 1))
        atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (hLρ2L1.const_mul (2 * (1 - bdRho θ ^ 2))).congr fun L ↦ by ring
    simpa only [sub_zero] using h1.sub h2
  have hden : Tendsto (fun L : ℕ ↦ 2 * (1 - bdRho θ) * (1 - bdRho θ ^ L) ^ 2)
      atTop (𝓝 (2 * (1 - bdRho θ))) := by
    simpa only [sub_zero, one_pow, mul_one] using
      (((tendsto_const_nhds (x := (1 : ℝ))).sub hρL).pow 2).const_mul (2 * (1 - bdRho θ))
  have hlim := (hnum.div hden (by positivity)).congr fun _ ↦ rfl
  rw [zero_div] at hlim; exact hlim.congr' hexact.symm

/-- **Proposition 4.2 (`prop:birth-death-MSE-pi0`)**: for `0 < θ < 1 / 2` and `0 < ε < 1`, the
total asymptotic variance of the empirical estimator (`k = 0`) satisfies
`∑ x, σ_0^2(x) → (2 / (1 - ε)) * ((1 + ρ)^2 / (4(1 - ρ))) - (1 + ρ) / 2` as `L → ∞`. -/
theorem prop_4_2_birth_death_mse_pi0 {θ ε : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1 / 2)
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    Tendsto (fun L : ℕ ↦ ∑ x : Fin (L + 1), asymptoticVarPt (bdKernel L θ ε) (bdPi L θ) 0 x)
      atTop (𝓝 (2 / (1 - ε) * ((1 + bdRho θ) ^ 2 / (4 * (1 - bdRho θ))) -
        (1 + bdRho θ) / 2)) := by
  have h1ρ : 1 - bdRho θ ≠ 0 := (sub_pos.mpr (bdRho_lt_one hθ1)).ne'
  have hpi2L_lim : Tendsto (fun L : ℕ ↦ ∑ x : Fin (L + 1), (bdPi L θ).real {x} ^ 2)
      atTop (𝓝 ((1 - bdRho θ) / 2)) := by
    have hlim : Tendsto (fun L : ℕ ↦
        (1 - bdRho θ) * (1 - bdRho θ ^ (2 * L - 1)) / (2 * (1 - bdRho θ ^ L) ^ 2))
        atTop (𝓝 (((1 - bdRho θ) * (1 - 0)) / (2 * (1 - 0) ^ 2))) :=
      (((tendsto_const_nhds (x := (1 : ℝ))).sub
          (tendsto_bdRho_pow_two_sub hθ0 hθ1 1)).const_mul (1 - bdRho θ)).div
        ((((tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_bdRho_pow hθ0 hθ1)).pow 2).const_mul
          2) (by norm_num)
    rw [sub_zero, mul_one, one_pow, mul_one] at hlim
    exact hlim.congr' (eventually_atTop.mpr ⟨2, fun L hL ↦ (sum_bdPi_sq_eq hL hθ0 hθ1).symm⟩)
  have hcomb := ((((hpi2L_lim.mul (tendsto_sum_one_sub_cdf_sq_div hθ0 hθ1)).sub
    (tendsto_sum_one_sub_two_cdf_mul_tail hθ0 hθ1)).const_mul (2 / (1 - ε))).sub_const 1).add
    hpi2L_lim
  have hval : 2 / (1 - ε) * ((1 - bdRho θ) / 2 * ((1 + bdRho θ) ^ 2 / (2 * (1 - bdRho θ) ^ 2)) -
      0) - 1 + (1 - bdRho θ) / 2 =
      2 / (1 - ε) * ((1 + bdRho θ) ^ 2 / (4 * (1 - bdRho θ))) - (1 + bdRho θ) / 2 := by
    field_simp [h1ρ]; ring
  rw [hval] at hcomb
  exact hcomb.congr' (eventually_atTop.mpr ⟨2, fun L hL ↦
    (sum_asymptoticVarPt_zero_eq hL hθ0 hθ1 hε0 hε1).symm⟩)

end Proposition4_2

/-! ### 3. Proposition 4.3 (`prop:birth-death-MSE-pi1`) -/

section Proposition4_3

private lemma bd_flux_one_step_shift {L : ℕ} (hL : 2 ≤ L) {θ ε : ℝ} (hθ0 : 0 < θ)
    (hθ1 : θ < 1 / 2) (hε0 : 0 < ε) (hε1 : ε < 1) (x : Fin (L + 1)) (j : Fin L) :
    let π := bdPi L θ
    let cdf := ∑ i ∈ Finset.Iic j.castSucc, π.real {i}
    ∑ i ∈ Finset.Iic j.castSucc, π.real {i} * (((bdKernel L θ ε) i).real {x} - π.real {x}) =
      (if j.castSucc < x then -π.real {x} * cdf else π.real {x} * (1 - cdf)) +
        π.real {j.castSucc} * ((bdKernel L θ ε) j.castSucc).real {j.succ} *
          ((if x = j.succ then (1 : ℝ) else 0) - (if x = j.castSucc then 1 else 0)) := by
  intro π cdf
  have := isMarkovKernel_bdKernel (L := L) hθ0.le (by linarith) hε0.le hε1.le
  have := isProbabilityMeasure_bdPi hL hθ0.le hθ1
  have hpi_eq := bdPiGeneral_eq_bdPi hL hθ0.le (by linarith) hθ1.ne
  have hinv : (bdKernel L θ ε).Invariant π := by
    change (bdKernel L θ ε).Invariant (bdPi L θ); rw [← hpi_eq]
    exact invariant_bdKernel_bdPiGeneral hL hθ0.le (by linarith) hε0.le hε1.le
  have hstat : ∑ i : Fin (L + 1), π.real {i} * ((bdKernel L θ ε) i).real {x} = π.real {x} := by
    have h1 := integral_lookAheadContrib_eq hinv 1 x
    rw [integral_countable Integrable.of_finite, tsum_fintype] at h1
    simpa only [smul_eq_mul, lookAheadContrib_def, pow_one] using h1
  have hS_rew : (if j.castSucc < x then -π.real {x} * cdf else π.real {x} * (1 - cdf)) =
      (if x ≤ j.castSucc then π.real {x} else 0) - π.real {x} * cdf := by
    by_cases hlt : j.castSucc < x
    · rw [ite_eq_left hlt, ite_eq_right (not_le.mpr hlt)]; ring
    · rw [ite_eq_right hlt, ite_eq_left (not_lt.mp hlt)]; ring
  have hL_rew : ∑ i ∈ Finset.Iic j.castSucc,
        π.real {i} * (((bdKernel L θ ε) i).real {x} - π.real {x}) =
      (∑ i ∈ Finset.Iic j.castSucc, π.real {i} * ((bdKernel L θ ε) i).real {x}) -
        π.real {x} * cdf := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, cdf, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hL_rew, hS_rew]
  suffices hcore : ∑ i ∈ Finset.Iic j.castSucc, π.real {i} * ((bdKernel L θ ε) i).real {x} =
      (if x ≤ j.castSucc then π.real {x} else 0) +
        π.real {j.castSucc} * ((bdKernel L θ ε) j.castSucc).real {j.succ} *
          ((if x = j.succ then (1 : ℝ) else 0) - (if x = j.castSucc then 1 else 0)) by
    linarith
  have hsplit := (Finset.sum_sdiff (Finset.subset_univ (Finset.Iic j.castSucc))
    (f := fun i : Fin (L + 1) ↦ π.real {i} * ((bdKernel L θ ε) i).real {x})).trans hstat
  rcases lt_trichotomy x.val j.val with hlt | heq | hgt
  · have hle : x ≤ j.castSucc := Fin.le_def.mpr hlt.le
    have hne1 : x ≠ j.succ := fun h ↦ by have := congrArg Fin.val h; simp at this; omega
    have hne2 : x ≠ j.castSucc := fun h ↦ by have := congrArg Fin.val h; simp at this; omega
    have hzero : ∑ i ∈ (Finset.univ : Finset (Fin (L + 1))) \ Finset.Iic j.castSucc,
        π.real {i} * ((bdKernel L θ ε) i).real {x} = 0 := Finset.sum_eq_zero fun i hi ↦ by
      have hi' : ¬ i ≤ j.castSucc := by simpa using (Finset.mem_sdiff.mp hi).2
      have hlt_i : j.val < i.val := Fin.lt_def.mp (not_le.mp hi')
      rw [bdKernel_real_apply_eq_zero_of_dist hL θ ε (Or.inr (by omega)), mul_zero]
    rw [ite_eq_left hle, ite_eq_right hne1, ite_eq_right hne2, sub_self, mul_zero, add_zero]
    rw [hzero, zero_add] at hsplit; exact hsplit
  · have hx_eq : x = j.castSucc := Fin.ext heq
    have hne1 : x ≠ j.succ := fun h ↦ by have := congrArg Fin.val h; simp at this; omega
    have htail : ∑ i ∈ (Finset.univ : Finset (Fin (L + 1))) \ Finset.Iic j.castSucc,
        π.real {i} * ((bdKernel L θ ε) i).real {x} =
        π.real {j.succ} * ((bdKernel L θ ε) j.succ).real {j.castSucc} := by
      rw [Finset.sum_eq_single j.succ]
      · rw [hx_eq]
      · intro i hi hne
        have hi' : ¬ i ≤ j.castSucc := by simpa using (Finset.mem_sdiff.mp hi).2
        have hlt_i : j.val < i.val := Fin.lt_def.mp (not_le.mp hi')
        have hin : i.val ≠ j.val + 1 := fun hv ↦ hne (Fin.ext (by simp [hv]))
        rw [bdKernel_real_apply_eq_zero_of_dist hL θ ε (Or.inr (by omega)), mul_zero]
      · intro h; exfalso; apply h
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [Fin.le_def]⟩
    have hrev : π.real {j.succ} * ((bdKernel L θ ε) j.succ).real {j.castSucc} =
        π.real {j.castSucc} * ((bdKernel L θ ε) j.castSucc).real {j.succ} := by
      dsimp only [π]; rw [← hpi_eq]
      exact bdPiGeneral_real_mul_bdKernel_real_symm hL hθ0.le (by linarith) hε1.le
        j.succ j.castSucc
    rw [ite_eq_left hx_eq.le, ite_eq_right hne1, ite_eq_left hx_eq, zero_sub, mul_neg, mul_one]
    rw [htail, hrev] at hsplit; linarith
  · by_cases hsucc : x.val = j.val + 1
    · have hx_eq : x = j.succ := Fin.ext hsucc
      have hnle : ¬ x ≤ j.castSucc := not_le.mpr (Fin.lt_def.mpr (by simp [hsucc]))
      have hne2 : x ≠ j.castSucc := fun h ↦ by have := congrArg Fin.val h; simp at this; omega
      rw [ite_eq_right hnle, ite_eq_left hx_eq, ite_eq_right hne2, sub_zero, mul_one, zero_add,
        Finset.sum_eq_single j.castSucc]
      · rw [hx_eq]
      · intro i hi hne
        have hle_i : i.val ≤ j.val := Fin.le_def.mp (Finset.mem_Iic.mp hi)
        have hin : i.val ≠ j.val := fun hv ↦ hne (Fin.ext (by simp [hv]))
        rw [bdKernel_real_apply_eq_zero_of_dist hL θ ε (Or.inl (by omega)), mul_zero]
      · intro h; exact absurd (Finset.mem_Iic.mpr le_rfl) h
    · have hnle : ¬ x ≤ j.castSucc := not_le.mpr (Fin.lt_def.mpr (by simp; omega))
      have hne1 : x ≠ j.succ := fun h ↦ hsucc (by simpa using congrArg Fin.val h)
      have hne2 : x ≠ j.castSucc := fun h ↦ by have := congrArg Fin.val h; simp at this; omega
      rw [ite_eq_right hnle, ite_eq_right hne1, ite_eq_right hne2, sub_self, mul_zero, add_zero]
      exact Finset.sum_eq_zero fun i hi ↦ by
        have hle_i : i.val ≤ j.val := Fin.le_def.mp (Finset.mem_Iic.mp hi)
        rw [bdKernel_real_apply_eq_zero_of_dist hL θ ε (Or.inl (by omega)), mul_zero]

theorem sum_asymptoticVarPt_one_sub_zero_eq {L : ℕ} (hL : 2 ≤ L) {θ ε : ℝ} (hθ0 : 0 < θ)
    (hθ1 : θ < 1 / 2) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∑ x : Fin (L + 1), asymptoticVarPt (bdKernel L θ ε) (bdPi L θ) 1 x =
      (∑ x : Fin (L + 1), asymptoticVarPt (bdKernel L θ ε) (bdPi L θ) 0 x) + 1 -
        (∑ y : Fin (L + 1), (bdPi L θ).real {y} *
          ∑ x : Fin (L + 1), (((bdKernel L θ ε) y).real {x}) ^ 2) +
        4 * (1 - ε) * (∑ j : Fin L, (bdPi L θ).real {0} * bdRho θ ^ j.val) +
        4 * ∑ j : Fin L,
          (-(bdPi L θ).real {j.succ} * ∑ i ∈ Finset.Iic j.castSucc, (bdPi L θ).real {i} -
            (bdPi L θ).real {j.castSucc} *
              (1 - ∑ i ∈ Finset.Iic j.castSucc, (bdPi L θ).real {i})) := by
  have := isMarkovKernel_bdKernel (L := L) hθ0.le (by linarith) hε0.le hε1.le
  have := isProbabilityMeasure_bdPi hL hθ0.le hθ1
  have hpi_eq := bdPiGeneral_eq_bdPi hL hθ0.le (by linarith) hθ1.ne
  have hinv : (bdKernel L θ ε).Invariant (bdPi L θ) := by
    rw [← hpi_eq]; exact invariant_bdKernel_bdPiGeneral hL hθ0.le (by linarith) hε0.le hε1.le
  have hε_ne : 1 - ε ≠ 0 := (sub_pos.mpr hε1).ne'
  set cdf : Fin L → ℝ := fun j ↦ ∑ i ∈ Finset.Iic j.castSucc, (bdPi L θ).real {i}
  set S : Fin (L + 1) → Fin L → ℝ := fun x j ↦
    if j.castSucc < x then -(bdPi L θ).real {x} * cdf j else (bdPi L θ).real {x} * (1 - cdf j)
  have hj_prod (j : Fin L) :
      (bdPi L θ).real {j.castSucc} * ((bdKernel L θ ε) j.castSucc).real {j.succ} =
        (1 - ε) * ((bdPi L θ).real {0} * bdRho θ ^ j.val) := by
    rw [bdKernel_real_apply_castSucc_succ hL hθ0.le hε1.le j, mul_left_comm,
      bdPi_real_mul_bdKernel0_real hL hθ0 hθ1 j]
  have hpt1 (x : Fin (L + 1)) :
      asymptoticVarPt (bdKernel L θ ε) (bdPi L θ) 1 x =
        (2 / (1 - ε)) * ∑ j : Fin L,
            ((bdPi L θ).real {0} * bdRho θ ^ j.val)⁻¹ *
              (S x j + (bdPi L θ).real {j.castSucc} * ((bdKernel L θ ε) j.castSucc).real {j.succ} *
                ((if x = j.succ then (1 : ℝ) else 0) - (if x = j.castSucc then 1 else 0))) ^ 2 -
          ((∑ y : Fin (L + 1), (bdPi L θ).real {y} * (((bdKernel L θ ε) y).real {x}) ^ 2) -
            (bdPi L θ).real {x} ^ 2) := by
    rw [asymptoticVarPt_bdKernel_eq hL hθ0 hθ1 hε0 hε1 1 x, pow_one]
    have hop_eq : (bdKernel L θ ε).integralOp (({x} : Set (Fin (L + 1))).indicator 1) =
        fun y ↦ ((bdKernel L θ ε) y).real {x} := by
      ext y; rw [Kernel.integralOp_apply, integral_indicator_one (measurableSet_singleton x)]
    rw [hop_eq, lem_4_1_birth_death_variance hL hθ0 hθ1 hε0 hε1]
    have hint_f : ∫ y, ((bdKernel L θ ε) y).real {x} ∂(bdPi L θ) = (bdPi L θ).real {x} := by
      simpa only [lookAheadContrib_def, pow_one] using integral_lookAheadContrib_eq hinv 1 x
    have hsq_f : ∫ y, (((bdKernel L θ ε) y).real {x} - (bdPi L θ).real {x}) ^ 2 ∂(bdPi L θ) =
        (∑ y : Fin (L + 1), (bdPi L θ).real {y} * (((bdKernel L θ ε) y).real {x}) ^ 2) -
          (bdPi L θ).real {x} ^ 2 := by
      rw [integral_fintype .of_finite]
      simp_rw [smul_eq_mul, show ∀ y : Fin (L + 1),
          (bdPi L θ).real {y} * (((bdKernel L θ ε) y).real {x} - (bdPi L θ).real {x}) ^ 2 =
          (bdPi L θ).real {y} * (((bdKernel L θ ε) y).real {x}) ^ 2 -
            2 * (bdPi L θ).real {x} * ((bdPi L θ).real {y} * ((bdKernel L θ ε) y).real {x}) +
            (bdPi L θ).real {x} ^ 2 * (bdPi L θ).real {y} from fun _ ↦ by ring,
        Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have h1 : ∑ y : Fin (L + 1), (bdPi L θ).real {y} * ((bdKernel L θ ε) y).real {x} =
          (bdPi L θ).real {x} := by
        rw [← hint_f, integral_fintype .of_finite]; simp [smul_eq_mul]
      rw [h1, sum_probReal_singleton (bdPi L θ)]; ring
    rw [hint_f, hsq_f, div_eq_mul_inv, mul_assoc]
    refine congrArg₂ (· - ·) (congrArg (2 * ·) ?_) rfl
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hflux := bd_flux_one_step_shift hL hθ0 hθ1 hε0 hε1 x j
    dsimp only [cdf, S] at hflux ⊢
    rw [← hflux, hj_prod j]
    have hπ0_ne : (bdPi L θ).real {0} ≠ 0 := (bdPi_real_pos hL hθ0 hθ1 0).ne'
    have hρ_ne : bdRho θ ≠ 0 := (bdRho_pos hθ0 (by linarith)).ne'
    field_simp [hε_ne, hπ0_ne, hρ_ne]
  have hS_sq (j : Fin L) :
      ∑ x : Fin (L + 1),
        (S x j + (bdPi L θ).real {j.castSucc} * ((bdKernel L θ ε) j.castSucc).real {j.succ} *
          ((if x = j.succ then (1 : ℝ) else 0) - (if x = j.castSucc then 1 else 0))) ^ 2 =
        (∑ x : Fin (L + 1), S x j ^ 2) +
          (2 * ((bdPi L θ).real {j.castSucc} * ((bdKernel L θ ε) j.castSucc).real {j.succ}) *
              (S j.succ j - S j.castSucc j) +
            2 * ((bdPi L θ).real {j.castSucc} *
              ((bdKernel L θ ε) j.castSucc).real {j.succ}) ^ 2) := by
    set c := (bdPi L θ).real {j.castSucc} * ((bdKernel L θ ε) j.castSucc).real {j.succ}
    have hne : j.succ ≠ j.castSucc := Fin.ne_of_gt Fin.castSucc_lt_succ
    have h1 : ∑ x : Fin (L + 1), 2 * c * (S x j *
        ((if x = j.succ then (1 : ℝ) else 0) - (if x = j.castSucc then 1 else 0))) =
        2 * c * (S j.succ j - S j.castSucc j) := by
      rw [← Finset.mul_sum]; congr 1; simp_rw [mul_sub, Finset.sum_sub_distrib]
      rw [Finset.sum_eq_single j.succ (fun _ _ hx ↦ by rw [ite_eq_right hx, mul_zero])
            (fun h ↦ absurd (Finset.mem_univ _) h),
        Finset.sum_eq_single j.castSucc (fun _ _ hx ↦ by rw [ite_eq_right hx, mul_zero])
          (fun h ↦ absurd (Finset.mem_univ _) h)]
      rw [ite_eq_left rfl, ite_eq_left rfl]; ring
    have h2 : ∑ x : Fin (L + 1), c ^ 2 *
        ((if x = j.succ then (1 : ℝ) else 0) - (if x = j.castSucc then 1 else 0)) ^ 2 =
        2 * c ^ 2 := by
      rw [← Finset.mul_sum, mul_comm (c ^ 2)]; congr 1
      have hterm (x : Fin (L + 1)) :
          ((if x = j.succ then (1 : ℝ) else 0) - (if x = j.castSucc then 1 else 0)) ^ 2 =
            (if x = j.succ then 1 else 0) + (if x = j.castSucc then 1 else 0) := by
        by_cases ha : x = j.succ
        · rw [ite_eq_left ha, ite_eq_right (ha ▸ hne)]; norm_num
        · by_cases hb : x = j.castSucc
          · rw [ite_eq_right ha, ite_eq_left hb]; norm_num
          · rw [ite_eq_right ha, ite_eq_right hb]; norm_num
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq',
        ite_eq_left (Finset.mem_univ _), ite_eq_left (Finset.mem_univ _)]
      norm_num
    simp_rw [show ∀ x : Fin (L + 1),
        (S x j + c * ((if x = j.succ then (1 : ℝ) else 0) -
          (if x = j.castSucc then 1 else 0))) ^ 2 =
        S x j ^ 2 + 2 * c * (S x j * ((if x = j.succ then (1 : ℝ) else 0) -
            (if x = j.castSucc then 1 else 0))) +
          c ^ 2 * ((if x = j.succ then (1 : ℝ) else 0) -
            (if x = j.castSucc then 1 else 0)) ^ 2 from fun _ ↦ by ring,
      Finset.sum_add_distrib, h1, h2]
    rw [add_assoc]
  have hS_diff (j : Fin L) :
      S j.succ j - S j.castSucc j =
        -(bdPi L θ).real {j.succ} * cdf j - (bdPi L θ).real {j.castSucc} * (1 - cdf j) := by
    dsimp only [S]; rw [ite_eq_left Fin.castSucc_lt_succ, ite_eq_right (lt_irrefl j.castSucc)]
  have hj_cancel (j : Fin L) :
      ((bdPi L θ).real {0} * bdRho θ ^ j.val)⁻¹ *
        (2 * ((bdPi L θ).real {j.castSucc} * ((bdKernel L θ ε) j.castSucc).real {j.succ}) *
            (S j.succ j - S j.castSucc j) +
          2 * ((bdPi L θ).real {j.castSucc} *
            ((bdKernel L θ ε) j.castSucc).real {j.succ}) ^ 2) =
      (1 - ε) * (2 * (S j.succ j - S j.castSucc j) +
        2 * (1 - ε) * ((bdPi L θ).real {0} * bdRho θ ^ j.val)) := by
    rw [hj_prod j]
    have hπ0_ne : (bdPi L θ).real {0} ≠ 0 := (bdPi_real_pos hL hθ0 hθ1 0).ne'
    have hρ_ne : bdRho θ ≠ 0 := (bdRho_pos hθ0 (by linarith)).ne'
    field_simp [hπ0_ne, hρ_ne]
  have hS_sq_div (j : Fin L) :
      ((bdPi L θ).real {0} * bdRho θ ^ j.val)⁻¹ *
        ∑ x : Fin (L + 1),
          (S x j + (bdPi L θ).real {j.castSucc} * ((bdKernel L θ ε) j.castSucc).real {j.succ} *
            ((if x = j.succ then (1 : ℝ) else 0) - (if x = j.castSucc then 1 else 0))) ^ 2 =
        ((bdPi L θ).real {0} * bdRho θ ^ j.val)⁻¹ * (∑ x : Fin (L + 1), S x j ^ 2) +
          (2 * (1 - ε) * (S j.succ j - S j.castSucc j) +
            2 * (1 - ε) ^ 2 * ((bdPi L θ).real {0} * bdRho θ ^ j.val)) := by
    rw [hS_sq j, mul_add, hj_cancel j]; ring
  set T : ℝ := ∑ j : Fin L, ((bdPi L θ).real {0} * bdRho θ ^ j.val)⁻¹ *
    (∑ x : Fin (L + 1), S x j ^ 2)
  set D : ℝ := ∑ j : Fin L, (-(bdPi L θ).real {j.succ} * cdf j -
    (bdPi L θ).real {j.castSucc} * (1 - cdf j))
  set G : ℝ := ∑ j : Fin L, (bdPi L θ).real {0} * bdRho θ ^ j.val
  set P2 : ℝ := ∑ y : Fin (L + 1), (bdPi L θ).real {y} *
    ∑ x : Fin (L + 1), (((bdKernel L θ ε) y).real {x}) ^ 2
  set Pi2 : ℝ := ∑ x : Fin (L + 1), (bdPi L θ).real {x} ^ 2
  have hsum1 : ∑ x : Fin (L + 1), asymptoticVarPt (bdKernel L θ ε) (bdPi L θ) 1 x =
      (2 / (1 - ε)) * (T + (2 * (1 - ε) * D + 2 * (1 - ε) ^ 2 * G)) - (P2 - Pi2) := by
    simp_rw [hpt1, Finset.sum_sub_distrib]
    congr 1
    · rw [← Finset.mul_sum]; congr 1
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
      simp_rw [← Finset.mul_sum, hS_sq_div]
      rw [Finset.sum_add_distrib]; congr 1
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      simp_rw [hS_diff]; rfl
    · rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
        (f := fun x y ↦ (bdPi L θ).real {y} * (((bdKernel L θ ε) y).real {x}) ^ 2)]
      simp_rw [← Finset.mul_sum]; rfl
  have hsum0 : ∑ x : Fin (L + 1), asymptoticVarPt (bdKernel L θ ε) (bdPi L θ) 0 x =
      (2 / (1 - ε)) * T - (1 - Pi2) := by
    simp_rw [asymptoticVarPt_bdKernel_zero hL hθ0 hθ1 hε0 hε1, Finset.sum_sub_distrib,
      ← Finset.mul_sum, sum_probReal_singleton (bdPi L θ)]
    congr 1; rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    simp_rw [← Finset.mul_sum]; rfl
  rw [hsum1, hsum0]; field_simp [hε_ne]; ring

private lemma tendsto_sum_bdPi_step_diff {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1 / 2) :
    Tendsto (fun L : ℕ ↦
      ∑ j : Fin L,
        (-(bdPi L θ).real {j.succ} * (∑ i ∈ Finset.Iic j.castSucc, (bdPi L θ).real {i}) -
          (bdPi L θ).real {j.castSucc} *
            (1 - ∑ i ∈ Finset.Iic j.castSucc, (bdPi L θ).real {i})))
      atTop (𝓝 (-(1 + bdRho θ) / 2)) := by
  have hρ0 : 0 < bdRho θ := bdRho_pos hθ0 (by linarith); have hρ1 := bdRho_lt_one hθ1
  have h1ρ2 : 1 - bdRho θ ^ 2 ≠ 0 := (sub_pos.mpr (pow_lt_one₀ hρ0.le hρ1 two_ne_zero)).ne'
  have hrew : (fun L : ℕ ↦
      ∑ j : Fin L,
        (-(bdPi L θ).real {j.succ} * (∑ i ∈ Finset.Iic j.castSucc, (bdPi L θ).real {i}) -
          (bdPi L θ).real {j.castSucc} *
            (1 - ∑ i ∈ Finset.Iic j.castSucc, (bdPi L θ).real {i}))) =ᶠ[atTop]
      fun L : ℕ ↦ -(bdRho θ ^ L / (1 - bdRho θ ^ L)) *
        ((bdPi L θ).real {Fin.last L} - (bdPi L θ).real {0}) - (1 - (bdPi L θ).real {0}) := by
    filter_upwards [eventually_ge_atTop 2] with L hL
    have := isProbabilityMeasure_bdPi hL hθ0.le hθ1
    have hsplit (j : Fin L) :
        -(bdPi L θ).real {j.succ} * (∑ i ∈ Finset.Iic j.castSucc, (bdPi L θ).real {i}) -
          (bdPi L θ).real {j.castSucc} *
            (1 - ∑ i ∈ Finset.Iic j.castSucc, (bdPi L θ).real {i}) =
        (1 - ∑ i ∈ Finset.Iic j.castSucc, (bdPi L θ).real {i}) *
            ((bdPi L θ).real {j.succ} - (bdPi L θ).real {j.castSucc}) -
          (bdPi L θ).real {j.succ} := by ring
    simp_rw [hsplit, Finset.sum_sub_distrib]
    have hsum_succ : ∑ j : Fin L, (bdPi L θ).real {j.succ} = 1 - (bdPi L θ).real {0} := by
      have htot := sum_probReal_singleton (bdPi L θ); rw [Fin.sum_univ_succ] at htot; linarith
    have htele : ∑ j : Fin L, ((bdPi L θ).real {j.succ} - (bdPi L θ).real {j.castSucc}) =
        (bdPi L θ).real {Fin.last L} - (bdPi L θ).real {0} := by
      have h := Fin.sum_univ_castSucc (fun x : Fin (L + 1) ↦ (bdPi L θ).real {x})
      have h' := Fin.sum_univ_succ (fun x : Fin (L + 1) ↦ (bdPi L θ).real {x})
      rw [Finset.sum_sub_distrib]; linarith
    have hsum_rho :
        ∑ j : Fin L, bdRho θ ^ j.val * ((bdPi L θ).real {j.succ} - (bdPi L θ).real {j.castSucc}) =
          0 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      have hs1 : ∑ j : Fin L, bdRho θ ^ j.val * (bdPi L θ).real {j.succ} =
          (∑ k ∈ Finset.range (L - 1),
              bdRho θ ^ k * toNatFun (fun x ↦ (bdPi L θ).real {x}) (k + 1)) +
            bdRho θ ^ (L - 1) * (bdPi L θ).real {Fin.last L} := by
        have h1 : ∑ j : Fin L, bdRho θ ^ j.val * (bdPi L θ).real {j.succ} =
            ∑ k ∈ Finset.range L,
              bdRho θ ^ k * toNatFun (fun x ↦ (bdPi L θ).real {x}) (k + 1) :=
          (Finset.sum_congr rfl fun j _ ↦ congrArg (bdRho θ ^ j.val * ·)
              ((toNatFun_of_lt (fun x ↦ (bdPi L θ).real {x}) j.succ.isLt).symm)).trans
            (Fin.sum_univ_eq_sum_range
              (fun j ↦ bdRho θ ^ j * toNatFun (fun x ↦ (bdPi L θ).real {x}) (j + 1)) L)
        rw [h1, sum_range_succ_of_pos (by omega : 1 ≤ L),
          show L - 1 + 1 = L by omega,
          toNatFun_of_lt (fun x ↦ (bdPi L θ).real {x}) (Nat.lt_succ_self L)]
        rfl
      have hs2 : ∑ j : Fin L, bdRho θ ^ j.val * (bdPi L θ).real {j.castSucc} =
          (bdPi L θ).real {0} + ∑ k ∈ Finset.range (L - 1),
            bdRho θ ^ (k + 1) * toNatFun (fun x ↦ (bdPi L θ).real {x}) (k + 1) := by
        have h1 : ∑ j : Fin L, bdRho θ ^ j.val * (bdPi L θ).real {j.castSucc} =
            ∑ k ∈ Finset.range L,
              bdRho θ ^ k * toNatFun (fun x ↦ (bdPi L θ).real {x}) k :=
          (Finset.sum_congr rfl fun j _ ↦ congrArg (bdRho θ ^ j.val * ·)
              ((toNatFun_of_lt (fun x ↦ (bdPi L θ).real {x}) j.castSucc.isLt).symm)).trans
            (Fin.sum_univ_eq_sum_range
              (fun j ↦ bdRho θ ^ j * toNatFun (fun x ↦ (bdPi L θ).real {x}) j) L)
        rw [h1, sum_range_succ'_of_pos (by omega : 1 ≤ L),
          toNatFun_of_lt (fun x ↦ (bdPi L θ).real {x}) (Nat.succ_pos L), pow_zero, one_mul]
        rfl
      have hgeo : ∑ k ∈ Finset.range (L - 1),
          bdRho θ ^ k * toNatFun (fun x ↦ (bdPi L θ).real {x}) (k + 1) =
          (bdPi L θ).real {0} * (1 + bdRho θ) *
            ((1 - bdRho θ ^ (2 * (L - 1))) / (1 - bdRho θ ^ 2)) := by
        rw [pow_mul, ← geom_sum_real h1ρ2 (L - 1), Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk' := Finset.mem_range.mp hk
        rw [toNatFun_bdPi_interior hθ0.le hθ1 (k + 1) (by omega) (by omega), Nat.add_sub_cancel,
          ← pow_mul, mul_comm 2 k, pow_mul, show (bdRho θ ^ k) ^ 2 = bdRho θ ^ k * bdRho θ ^ k by
            ring]; ring
      have hdiff_sum : (∑ k ∈ Finset.range (L - 1),
            bdRho θ ^ k * toNatFun (fun x ↦ (bdPi L θ).real {x}) (k + 1)) -
          (∑ k ∈ Finset.range (L - 1),
            bdRho θ ^ (k + 1) * toNatFun (fun x ↦ (bdPi L θ).real {x}) (k + 1)) =
          (1 - bdRho θ) * ∑ k ∈ Finset.range (L - 1),
            bdRho θ ^ k * toNatFun (fun x ↦ (bdPi L θ).real {x}) (k + 1) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ by rw [pow_succ]; ring
      set sA : ℝ := ∑ k ∈ Finset.range (L - 1),
          bdRho θ ^ k * toNatFun (fun x ↦ (bdPi L θ).real {x}) (k + 1)
      set sB : ℝ := ∑ k ∈ Finset.range (L - 1),
          bdRho θ ^ (k + 1) * toNatFun (fun x ↦ (bdPi L θ).real {x}) (k + 1)
      change sA = _ at hgeo; change sA - sB = (1 - bdRho θ) * sA at hdiff_sum
      rw [hs1, hs2]
      calc (sA + bdRho θ ^ (L - 1) * (bdPi L θ).real {Fin.last L}) -
            ((bdPi L θ).real {0} + sB)
          = (sA - sB) + bdRho θ ^ (L - 1) * (bdPi L θ).real {Fin.last L} -
              (bdPi L θ).real {0} := by ring
        _ = 0 := by
            rw [hdiff_sum, hgeo, show Fin.last L = ⟨L, Nat.lt_succ_self L⟩ from rfl,
              bdPi_real_apply_last (by omega : 1 ≤ L) hθ0.le hθ1,
              show bdRho θ ^ (L - 1) * ((bdPi L θ).real {0} * bdRho θ ^ (L - 1)) =
                (bdPi L θ).real {0} * bdRho θ ^ (2 * (L - 1)) by
                rw [← mul_assoc, mul_comm (bdRho θ ^ (L - 1)), mul_assoc, ← pow_add, two_mul]]
            field_simp [h1ρ2]; ring
    have h1ρL : 1 - bdRho θ ^ L ≠ 0 :=
      (sub_pos.mpr (pow_lt_one₀ hρ0.le hρ1 (by omega))).ne'
    have hcdf_split :
        ∑ j : Fin L, (1 - ∑ i ∈ Finset.Iic j.castSucc, (bdPi L θ).real {i}) *
            ((bdPi L θ).real {j.succ} - (bdPi L θ).real {j.castSucc}) =
        ((1 + bdRho θ) / (2 * (1 - bdRho θ ^ L))) * 0 -
          (bdRho θ ^ L / (1 - bdRho θ ^ L)) *
            ((bdPi L θ).real {Fin.last L} - (bdPi L θ).real {0}) := by
      have hterm : ∀ j : Fin L,
          (1 - ∑ i ∈ Finset.Iic j.castSucc, (bdPi L θ).real {i}) *
              ((bdPi L θ).real {j.succ} - (bdPi L θ).real {j.castSucc}) =
            ((1 + bdRho θ) / (2 * (1 - bdRho θ ^ L))) *
                (bdRho θ ^ j.val * ((bdPi L θ).real {j.succ} - (bdPi L θ).real {j.castSucc})) -
              (bdRho θ ^ L / (1 - bdRho θ ^ L)) *
                ((bdPi L θ).real {j.succ} - (bdPi L θ).real {j.castSucc}) := fun j ↦ by
        rw [one_sub_bdPi_cdf_eq hL hθ0 hθ1 j]; field_simp [h1ρL]
      rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum, hsum_rho, htele]
    rw [hcdf_split, hsum_succ]; ring
  have hρL := tendsto_bdRho_pow hθ0 hθ1
  have hπ0_lim := tendsto_bdPi_zero hθ0 hθ1
  have hlast_lim := tendsto_bdPi_last hθ0 hθ1
  have hterm2 := ((hρL.div ((tendsto_const_nhds (x := (1 : ℝ))).sub hρL)
    (by norm_num)).neg.congr fun _ ↦ rfl).mul (hlast_lim.sub hπ0_lim)
  have hterm3 : Tendsto (fun L : ℕ ↦ 1 - (bdPi L θ).real {0})
      atTop (𝓝 ((1 + bdRho θ) / 2)) := by
    have hlim := (tendsto_const_nhds (x := (1 : ℝ))).sub hπ0_lim
    rwa [show (1 : ℝ) - (1 - bdRho θ) / 2 = (1 + bdRho θ) / 2 by ring] at hlim
  have hlim_all := (hterm2.sub hterm3).congr' hrew.symm
  rwa [show -((0 : ℝ) / (1 - 0)) * (0 - (1 - bdRho θ) / 2) - (1 + bdRho θ) / 2 =
      -(1 + bdRho θ) / 2 by ring] at hlim_all

theorem sum_bdPi_kernel_sq_eq {L : ℕ} (hL : 2 ≤ L) {θ ε : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1 / 2)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    ∑ y : Fin (L + 1), (bdPi L θ).real {y} *
        ∑ x : Fin (L + 1), ((bdKernel L θ ε y).real {x}) ^ 2 =
      ((bdPi L θ).real {0} + (bdPi L θ).real {Fin.last L}) * (ε ^ 2 + (1 - ε) ^ 2) +
        (1 - (bdPi L θ).real {0} - (bdPi L θ).real {Fin.last L}) *
          (ε ^ 2 + (1 - ε) ^ 2 * ((1 + bdRho θ ^ 2) / (1 + bdRho θ) ^ 2)) := by
  have h1ρ : 1 + bdRho θ ≠ 0 := by linarith [bdRho_pos hθ0 (by linarith)]
  have := isProbabilityMeasure_bdPi hL hθ0.le hθ1
  let j0 : Fin L := ⟨0, by omega⟩; let jL : Fin L := ⟨L - 1, by omega⟩
  have hrow0 : ∑ x : Fin (L + 1), ((bdKernel L θ ε 0).real {x}) ^ 2 = ε ^ 2 + (1 - ε) ^ 2 := by
    have h01 : (0 : Fin (L + 1)) ≠ j0.succ := Fin.ne_of_lt (Fin.lt_def.mpr (by simp [j0]))
    rw [← Finset.sum_sdiff (Finset.subset_univ ({0, j0.succ} : Finset (Fin (L + 1)))),
      Finset.sum_eq_zero (fun x hx ↦ by
        have hm := (Finset.mem_sdiff.mp hx).2
        simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Fin.val_zero,
          Fin.val_succ, not_or, j0] at hm
        rw [bdKernel_real_apply_eq_zero_of_dist hL θ ε (Or.inl (by simp; omega)),
          zero_pow two_ne_zero]),
      zero_add, Finset.sum_insert (by simp [h01]), Finset.sum_singleton,
      bdKernel_real_apply_self (by omega : 1 ≤ L) θ hε0 0,
      show (0 : Fin (L + 1)) = j0.castSucc from rfl,
      bdKernel_real_apply_castSucc_succ hL hθ0.le hε1 j0]
    simp [j0]
  have hrowL : ∑ x : Fin (L + 1), ((bdKernel L θ ε (Fin.last L)).real {x}) ^ 2 =
      ε ^ 2 + (1 - ε) ^ 2 := by
    have hL1 : Fin.last L ≠ jL.castSucc :=
      Fin.ne_of_gt (Fin.lt_def.mpr (by dsimp [Fin.last, jL]; omega))
    rw [← Finset.sum_sdiff (Finset.subset_univ ({Fin.last L, jL.castSucc} :
          Finset (Fin (L + 1)))),
      Finset.sum_eq_zero (fun x hx ↦ by
        have hm := (Finset.mem_sdiff.mp hx).2
        simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Fin.val_last,
          Fin.val_castSucc, not_or, jL] at hm
        rw [bdKernel_real_apply_eq_zero_of_dist hL θ ε (Or.inr (by dsimp; omega)),
          zero_pow two_ne_zero]),
      zero_add, Finset.sum_insert (by simp [hL1]), Finset.sum_singleton,
      bdKernel_real_apply_self (by omega : 1 ≤ L) θ hε0 (Fin.last L),
      show Fin.last L = jL.succ from Fin.ext (by simp [jL]; omega),
      bdKernel_real_apply_succ_castSucc hL (by linarith) hε1 jL]
    simp [jL, show L - 1 + 1 = L by omega]
  have hrow_int (y : Fin (L + 1)) (hy0 : 1 ≤ y.val) (hyL : y.val ≤ L - 1) :
      ∑ x : Fin (L + 1), ((bdKernel L θ ε y).real {x}) ^ 2 =
        ε ^ 2 + (1 - ε) ^ 2 * ((1 + bdRho θ ^ 2) / (1 + bdRho θ) ^ 2) := by
    let jdn : Fin L := ⟨y.val - 1, by omega⟩; let jup : Fin L := ⟨y.val, by omega⟩
    have hne1 : jdn.castSucc ≠ y := Fin.ne_of_lt (Fin.lt_def.mpr (by dsimp [jdn]; omega))
    have hne2 : y ≠ jup.succ := Fin.ne_of_lt (Fin.lt_def.mpr (by dsimp [jup]; omega))
    have hne3 : jdn.castSucc ≠ jup.succ :=
      Fin.ne_of_lt (Fin.lt_def.mpr (by dsimp [jdn, jup]; omega))
    rw [← Finset.sum_sdiff (Finset.subset_univ ({jdn.castSucc, y, jup.succ} :
          Finset (Fin (L + 1)))),
      Finset.sum_eq_zero (fun x hx ↦ by
        have hm := (Finset.mem_sdiff.mp hx).2
        simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Fin.val_castSucc,
          Fin.val_succ, not_or, jdn, jup] at hm
        rw [bdKernel_real_apply_eq_zero_of_dist hL θ ε (by omega), zero_pow two_ne_zero]),
      zero_add, Finset.sum_insert (by simp [hne1, hne3]), Finset.sum_insert (by simp [hne2]),
      Finset.sum_singleton, bdKernel_real_apply_self (by omega : 1 ≤ L) θ hε0 y,
      show y = jdn.succ from Fin.ext (by simp [jdn]; omega),
      bdKernel_real_apply_succ_castSucc hL (by linarith) hε1 jdn,
      show jdn.succ = jup.castSucc from Fin.ext (by simp [jdn, jup]; omega),
      bdKernel_real_apply_castSucc_succ hL hθ0.le hε1 jup]
    dsimp only [jdn, jup]
    have h1ρ' : 1 + θ / (1 - θ) ≠ 0 := by rw [← bdRho_def]; exact h1ρ
    rw [ite_eq_right (show y.val - 1 + 1 ≠ L by omega), ite_eq_right (show y.val ≠ 0 by omega),
      bdRho_def]
    field_simp [h1ρ', (by linarith : 1 - θ ≠ 0)]; ring
  have h0L : (0 : Fin (L + 1)) ≠ Fin.last L := Fin.ne_of_lt (Fin.lt_def.mpr (by simp; omega))
  let B : Finset (Fin (L + 1)) := {0, Fin.last L}
  have htot := sum_probReal_singleton (bdPi L θ)
  have hsumBc : ∑ y ∈ (Finset.univ : Finset (Fin (L + 1))) \ B, (bdPi L θ).real {y} =
      1 - (bdPi L θ).real {0} - (bdPi L θ).real {Fin.last L} := by
    have hs := Finset.sum_sdiff (Finset.subset_univ B) (f := fun y ↦ (bdPi L θ).real {y})
    rw [htot, Finset.sum_insert (by simp [h0L]), Finset.sum_singleton] at hs; linarith
  rw [← Finset.sum_sdiff (Finset.subset_univ B),
    Finset.sum_congr rfl (fun y hy ↦ by
      have hm := (Finset.mem_sdiff.mp hy).2
      simp only [B, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Fin.val_zero,
        Fin.val_last, not_or] at hm
      rw [hrow_int y (by omega) (by omega)]),
    ← Finset.sum_mul, hsumBc, Finset.sum_insert (by simp [h0L]), Finset.sum_singleton,
    hrow0, hrowL]
  ring

private lemma tendsto_sum_bdPi_kernel_sq {θ ε : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1 / 2)
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    Tendsto (fun L : ℕ ↦
      ∑ y : Fin (L + 1), (bdPi L θ).real {y} *
        ∑ x : Fin (L + 1), ((bdKernel L θ ε y).real {x}) ^ 2)
      atTop (𝓝 (ε ^ 2 + (1 - ε) ^ 2 / (1 + bdRho θ))) := by
  have h1ρ : 1 + bdRho θ ≠ 0 := by linarith [bdRho_pos hθ0 (by linarith)]
  have hexact : (fun L : ℕ ↦
      ∑ y : Fin (L + 1), (bdPi L θ).real {y} *
        ∑ x : Fin (L + 1), ((bdKernel L θ ε y).real {x}) ^ 2) =ᶠ[atTop]
      fun L : ℕ ↦ ((bdPi L θ).real {0} + (bdPi L θ).real {Fin.last L}) *
          (ε ^ 2 + (1 - ε) ^ 2) +
        (1 - (bdPi L θ).real {0} - (bdPi L θ).real {Fin.last L}) *
          (ε ^ 2 + (1 - ε) ^ 2 * ((1 + bdRho θ ^ 2) / (1 + bdRho θ) ^ 2)) :=
    eventually_atTop.mpr ⟨2, fun _ hL ↦ sum_bdPi_kernel_sq_eq hL hθ0 hθ1 hε0.le hε1.le⟩
  have hπ0_lim := tendsto_bdPi_zero hθ0 hθ1; have hlast_lim := tendsto_bdPi_last hθ0 hθ1
  have hlim := ((hπ0_lim.add hlast_lim).mul_const (ε ^ 2 + (1 - ε) ^ 2)).add
    (((tendsto_const_nhds (x := (1 : ℝ))).sub hπ0_lim |>.sub hlast_lim).mul_const
      (ε ^ 2 + (1 - ε) ^ 2 * ((1 + bdRho θ ^ 2) / (1 + bdRho θ) ^ 2)))
  have hval : ((1 - bdRho θ) / 2 + 0) * (ε ^ 2 + (1 - ε) ^ 2) +
      (1 - (1 - bdRho θ) / 2 - 0) *
        (ε ^ 2 + (1 - ε) ^ 2 * ((1 + bdRho θ ^ 2) / (1 + bdRho θ) ^ 2)) =
      ε ^ 2 + (1 - ε) ^ 2 / (1 + bdRho θ) := by field_simp [h1ρ]; ring
  rw [hval] at hlim; exact hlim.congr' hexact.symm

/-- **Proposition 4.3 (`prop:birth-death-MSE-pi1`)**: for `0 < θ < 1 / 2` and `0 < ε < 1`, the
total asymptotic variance of the 1-step look-ahead estimator (`k = 1`) satisfies
`∑ x, σ_1^2(x) → 2/(1-ε) * ((1+ρ)^2/(4(1-ρ))) - (1+ρ)/2 + 1 - ε^2 - (1-ε)^2/(1+ρ) - 2(ε+ρ)`
as `L → ∞`. -/
theorem prop_4_3_birth_death_mse_pi1 {θ ε : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1 / 2)
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    Tendsto (fun L : ℕ ↦ ∑ x : Fin (L + 1), asymptoticVarPt (bdKernel L θ ε) (bdPi L θ) 1 x)
      atTop (𝓝 (2 / (1 - ε) * ((1 + bdRho θ) ^ 2 / (4 * (1 - bdRho θ))) -
        (1 + bdRho θ) / 2 + 1 - ε ^ 2 - (1 - ε) ^ 2 / (1 + bdRho θ) -
        2 * (ε + bdRho θ))) := by
  have hflux : Tendsto (fun L : ℕ ↦ 4 * (1 - ε) * ∑ j : Fin L, (bdPi L θ).real {0} *
      bdRho θ ^ j.val) atTop (𝓝 (2 * (1 - ε))) := by
    have h1 : Tendsto (fun _ : ℕ ↦ 2 * (1 - ε)) atTop (𝓝 (2 * (1 - ε))) := tendsto_const_nhds
    exact h1.congr' (eventually_atTop.mpr ⟨2, fun L hL ↦ by
      have h1ρ : 1 - bdRho θ ≠ 0 := (sub_pos.mpr (bdRho_lt_one hθ1)).ne'
      have h1ρL : 1 - bdRho θ ^ L ≠ 0 :=
        (sub_pos.mpr (pow_lt_one₀ (bdRho_nonneg hθ0.le (by linarith)) (bdRho_lt_one hθ1)
          (by omega))).ne'
      dsimp only; rw [← Finset.mul_sum, sum_fin_geom h1ρ L,
        bdPi_real_apply_zero (by omega : 1 ≤ L) hθ0.le hθ1]
      field_simp [h1ρ, h1ρL]; ring⟩)
  have hcomb := ((((prop_4_2_birth_death_mse_pi0 hθ0 hθ1 hε0 hε1).add_const 1).sub
    (tendsto_sum_bdPi_kernel_sq hθ0 hθ1 hε0 hε1)).add hflux).add
    ((tendsto_sum_bdPi_step_diff hθ0 hθ1).const_mul 4)
  have hval : (2 / (1 - ε) * ((1 + bdRho θ) ^ 2 / (4 * (1 - bdRho θ))) - (1 + bdRho θ) / 2) + 1 -
      (ε ^ 2 + (1 - ε) ^ 2 / (1 + bdRho θ)) + 2 * (1 - ε) + 4 * (-(1 + bdRho θ) / 2) =
      2 / (1 - ε) * ((1 + bdRho θ) ^ 2 / (4 * (1 - bdRho θ))) - (1 + bdRho θ) / 2 + 1 - ε ^ 2 -
        (1 - ε) ^ 2 / (1 + bdRho θ) - 2 * (ε + bdRho θ) := by ring
  rw [hval] at hcomb
  exact hcomb.congr' (eventually_atTop.mpr ⟨2, fun L hL ↦
    (sum_asymptoticVarPt_one_sub_zero_eq hL hθ0 hθ1 hε0 hε1).symm⟩)

end Proposition4_3

/-! ### 4. Sensitivity Norm and `ε → 0` Boundary Limits -/

section SensitivityAndEpsLimits

private lemma hasDerivAt_bdKernel_real_apply {L : ℕ} (hL : 2 ≤ L) {θ ε : ℝ} (hθ0 : 0 < θ)
    (hθ1 : θ < 1) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (y x : Fin (L + 1)) :
    HasDerivAt (fun ϑ ↦ ((bdKernel L ϑ ε) y).real {x})
      (if 1 ≤ y.val ∧ y.val ≤ L - 1 then
        if x.val = y.val + 1 then 1 - ε else if x.val = y.val - 1 then -(1 - ε) else 0
      else 0) θ := by
  let r : ℝ := min θ (1 - θ); have hr : 0 < r := lt_min hθ0 (sub_pos.mpr hθ1)
  by_cases hy0 : y.val = 0
  · rw [ite_eq_right (by omega : ¬ (1 ≤ y.val ∧ y.val ≤ L - 1))]
    refine (hasDerivAt_const θ
        (if x.val = 0 then ε else if x.val = 1 then 1 - ε else 0)).congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds θ hr] with ϑ hϑ
    have hϑ_abs := abs_lt.mp (Real.dist_eq ϑ θ ▸ Metric.mem_ball.mp hϑ)
    rw [bdKernel_real_apply hL (by linarith [min_le_left θ (1 - θ)])
        (by linarith [min_le_right θ (1 - θ)]) hε0 hε1 y x, ite_eq_left hy0]
  · by_cases hyL : y.val = L
    · rw [ite_eq_right (by omega : ¬ (1 ≤ y.val ∧ y.val ≤ L - 1))]
      refine (hasDerivAt_const θ
          (if x.val = L then ε else if x.val = L - 1 then 1 - ε else 0)).congr_of_eventuallyEq ?_
      filter_upwards [Metric.ball_mem_nhds θ hr] with ϑ hϑ
      have hϑ_abs := abs_lt.mp (Real.dist_eq ϑ θ ▸ Metric.mem_ball.mp hϑ)
      rw [bdKernel_real_apply hL (by linarith [min_le_left θ (1 - θ)])
          (by linarith [min_le_right θ (1 - θ)]) hε0 hε1 y x, ite_eq_right hy0, ite_eq_left hyL]
    · have hy_int : 1 ≤ y.val ∧ y.val ≤ L - 1 := by omega
      rw [ite_eq_left hy_int]
      have hcongr : (fun ϑ ↦ ((bdKernel L ϑ ε) y).real {x}) =ᶠ[𝓝 θ]
          fun ϑ ↦ if x.val = y.val - 1 then (1 - ε) * (1 - ϑ)
            else if x.val = y.val then ε else if x.val = y.val + 1 then (1 - ε) * ϑ else 0 := by
        filter_upwards [Metric.ball_mem_nhds θ hr] with ϑ hϑ
        have hϑ_abs := abs_lt.mp (Real.dist_eq ϑ θ ▸ Metric.mem_ball.mp hϑ)
        rw [bdKernel_real_apply hL (by linarith [min_le_left θ (1 - θ)])
            (by linarith [min_le_right θ (1 - θ)]) hε0 hε1 y x,
          ite_eq_right hy0, ite_eq_right hyL]
      by_cases hx_dn : x.val = y.val - 1
      · rw [ite_eq_right (by omega : x.val ≠ y.val + 1), ite_eq_left hx_dn]
        have hd : HasDerivAt (fun ϑ ↦ (1 - ε) * (1 - ϑ)) (-(1 - ε)) θ := by
          simpa using ((hasDerivAt_const θ (1 : ℝ)).sub (hasDerivAt_id θ)).const_mul (1 - ε)
        exact hd.congr_of_eventuallyEq (hcongr.mono fun ϑ hϑ ↦ by
          dsimp only at hϑ ⊢; rw [hϑ, ite_eq_left hx_dn])
      · by_cases hx_self : x.val = y.val
        · rw [ite_eq_right (by omega : x.val ≠ y.val + 1), ite_eq_right hx_dn]
          exact (hasDerivAt_const θ ε).congr_of_eventuallyEq (hcongr.mono fun ϑ hϑ ↦ by
            dsimp only at hϑ ⊢; rw [hϑ, ite_eq_right hx_dn, ite_eq_left hx_self])
        · by_cases hx_up : x.val = y.val + 1
          · rw [ite_eq_left hx_up]
            have hd : HasDerivAt (fun ϑ ↦ (1 - ε) * ϑ) (1 - ε) θ := by
              simpa using (hasDerivAt_id θ).const_mul (1 - ε)
            exact hd.congr_of_eventuallyEq (hcongr.mono fun ϑ hϑ ↦ by
              dsimp only at hϑ ⊢
              rw [hϑ, ite_eq_right hx_dn, ite_eq_right hx_self, ite_eq_left hx_up])
          · rw [ite_eq_right hx_up, ite_eq_right hx_dn]
            exact (hasDerivAt_const θ (0 : ℝ)).congr_of_eventuallyEq (hcongr.mono fun ϑ hϑ ↦ by
              dsimp only at hϑ ⊢
              rw [hϑ, ite_eq_right hx_dn, ite_eq_right hx_self, ite_eq_right hx_up])

/-- Exact derivative `∂_θ ((bdKernel L θ ε) ∘ₘ bdPi L θ)(x)` (`appendix3.tex:587-597`) for
`4 ≤ L`, `0 < θ < 1 / 2`, and `0 ≤ ε ≤ 1`. -/
theorem deriv_bind_bdPi_bdKernel_eq {L : ℕ} (hL : 4 ≤ L) {θ ε : ℝ} (hθ0 : 0 < θ)
    (hθ1 : θ < 1 / 2) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (x : Fin (L + 1)) :
    deriv (fun ϑ ↦ ((bdKernel L ϑ ε) ∘ₘ bdPi L θ).real {x}) θ =
      (1 - ε) *
        (if hx1 : x.val ≤ 1 then -(bdPi L θ).real {⟨x.val + 1, by omega⟩}
         else if hx2 : x.val ≤ L - 2 then
           (bdPi L θ).real {⟨x.val - 1, by omega⟩} - (bdPi L θ).real {⟨x.val + 1, by omega⟩}
         else (bdPi L θ).real {⟨x.val - 1, by omega⟩}) := by
  have := isProbabilityMeasure_bdPi (by omega : 2 ≤ L) hθ0.le hθ1
  let r : ℝ := min θ (1 - θ); have hr : 0 < r := lt_min hθ0 (sub_pos.mpr (by linarith))
  have hcongr : (fun ϑ ↦ ((bdKernel L ϑ ε) ∘ₘ bdPi L θ).real {x}) =ᶠ[𝓝 θ]
      fun ϑ ↦ ∑ y : Fin (L + 1), (bdPi L θ).real {y} * ((bdKernel L ϑ ε) y).real {x} := by
    filter_upwards [Metric.ball_mem_nhds θ hr] with ϑ hϑ
    have hϑ_abs := abs_lt.mp (Real.dist_eq ϑ θ ▸ Metric.mem_ball.mp hϑ)
    have := isMarkovKernel_bdKernel (L := L) (by linarith [min_le_left θ (1 - θ)])
      (by linarith [min_le_right θ (1 - θ)]) hε0 hε1
    rw [Measure.real, Measure.bind_apply (measurableSet_singleton x)
        (bdKernel L ϑ ε).aemeasurable, lintegral_fintype,
      ENNReal.toReal_sum (fun y _ ↦ ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))]
    exact Finset.sum_congr rfl fun y _ ↦ by rw [ENNReal.toReal_mul, mul_comm]; rfl
  have hsum_deriv : HasDerivAt
      (fun ϑ ↦ ∑ y : Fin (L + 1), (bdPi L θ).real {y} * ((bdKernel L ϑ ε) y).real {x})
      (∑ y : Fin (L + 1), (bdPi L θ).real {y} *
        (if 1 ≤ y.val ∧ y.val ≤ L - 1 then
          if x.val = y.val + 1 then 1 - ε else if x.val = y.val - 1 then -(1 - ε) else 0
        else 0)) θ :=
    HasDerivAt.fun_sum fun y _ ↦
      (hasDerivAt_bdKernel_real_apply (by omega : 2 ≤ L) hθ0 (by linarith) hε0 hε1 y x).const_mul _
  rw [(hsum_deriv.congr_of_eventuallyEq hcongr).deriv]
  have hsplit_term (y : Fin (L + 1)) :
      (bdPi L θ).real {y} *
        (if 1 ≤ y.val ∧ y.val ≤ L - 1 then
          if x.val = y.val + 1 then 1 - ε else if x.val = y.val - 1 then -(1 - ε) else 0
        else 0) =
      (1 - ε) * ((if 1 ≤ y.val ∧ y.val ≤ L - 1 ∧ x.val = y.val + 1 then (bdPi L θ).real {y}
          else 0) -
        (if 1 ≤ y.val ∧ y.val ≤ L - 1 ∧ x.val = y.val - 1 then (bdPi L θ).real {y} else 0)) := by
    by_cases hy : 1 ≤ y.val ∧ y.val ≤ L - 1
    · rw [ite_eq_left hy]
      by_cases hup : x.val = y.val + 1
      · have hdn : x.val ≠ y.val - 1 := by omega
        rw [ite_eq_left hup, ite_eq_left ⟨hy.1, hy.2, hup⟩,
          ite_eq_right (fun h ↦ hdn h.2.2)]; ring
      · by_cases hdn : x.val = y.val - 1
        · rw [ite_eq_right hup, ite_eq_left hdn, ite_eq_right (fun h ↦ hup h.2.2),
            ite_eq_left ⟨hy.1, hy.2, hdn⟩]; ring
        · rw [ite_eq_right hup, ite_eq_right hdn, ite_eq_right (fun h ↦ hup h.2.2),
            ite_eq_right (fun h ↦ hdn h.2.2)]; ring
    · rw [ite_eq_right hy, ite_eq_right (fun h ↦ hy ⟨h.1, h.2.1⟩),
        ite_eq_right (fun h ↦ hy ⟨h.1, h.2.1⟩)]; ring
  simp_rw [hsplit_term, ← Finset.mul_sum, Finset.sum_sub_distrib]; congr 1
  have hx := x.isLt
  have hsum_dn : ∑ y : Fin (L + 1),
      (if 1 ≤ y.val ∧ y.val ≤ L - 1 ∧ x.val = y.val + 1 then (bdPi L θ).real {y} else 0) =
      if hx2 : 2 ≤ x.val then (bdPi L θ).real {⟨x.val - 1, by omega⟩} else 0 := by
    by_cases hx2 : 2 ≤ x.val
    · rw [dite_eq_left hx2, Finset.sum_eq_single ⟨x.val - 1, by omega⟩
        (fun y _ hy ↦ ite_eq_right (fun h ↦ hy (Fin.ext (by dsimp; omega))))
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      exact ite_eq_left (by dsimp; omega)
    · rw [dite_eq_right hx2]; exact Finset.sum_eq_zero fun y _ ↦ ite_eq_right (by omega)
  have hsum_up : ∑ y : Fin (L + 1),
      (if 1 ≤ y.val ∧ y.val ≤ L - 1 ∧ x.val = y.val - 1 then (bdPi L θ).real {y} else 0) =
      if hxL2 : x.val ≤ L - 2 then (bdPi L θ).real {⟨x.val + 1, by omega⟩} else 0 := by
    by_cases hxL2 : x.val ≤ L - 2
    · rw [dite_eq_left hxL2, Finset.sum_eq_single ⟨x.val + 1, by omega⟩
        (fun y _ hy ↦ ite_eq_right (fun h ↦ hy (Fin.ext (by dsimp; omega))))
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      exact ite_eq_left (by dsimp; omega)
    · rw [dite_eq_right hxL2]; exact Finset.sum_eq_zero fun y _ ↦ ite_eq_right (by omega)
  rw [hsum_dn, hsum_up]
  by_cases hx1 : x.val ≤ 1
  · rw [dite_eq_left hx1, dite_eq_right (by omega), dite_eq_left (by omega), zero_sub]
  · rw [dite_eq_right hx1, dite_eq_left (by omega)]
    by_cases hxL2 : x.val ≤ L - 2
    · rw [dite_eq_left hxL2, dite_eq_left hxL2]
    · rw [dite_eq_right hxL2, dite_eq_right hxL2, sub_zero]

/-- `L → ∞` limit of the squared sensitivity norm
`∑ x, (∂_θ (bdPi L θ ∘ₘ bdKernel L θ ε)(x))^2` for any `0 < θ < 1 / 2` and `0 ≤ ε ≤ 1`
(`appendix3.tex:580-610`). -/
theorem tendsto_sum_deriv_bind_bdPi_bdKernel_sq {θ ε : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1 / 2)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    Tendsto (fun L : ℕ ↦
      ∑ x : Fin (L + 1), deriv (fun ϑ ↦ ((bdKernel L ϑ ε) ∘ₘ bdPi L θ).real {x}) θ ^ 2)
      atTop (𝓝 ((1 - ε) ^ 2 * (1 - bdRho θ ^ 2) ^ 2 / 2)) := by
  have hρ0 : 0 < bdRho θ := bdRho_pos hθ0 (by linarith); have hρ1 := bdRho_lt_one hθ1
  have h1ρ2 : 1 - bdRho θ ^ 2 ≠ 0 := (sub_pos.mpr (pow_lt_one₀ hρ0.le hρ1 two_ne_zero)).ne'
  have hexact : (fun L : ℕ ↦
      ∑ x : Fin (L + 1), deriv (fun ϑ ↦ ((bdKernel L ϑ ε) ∘ₘ bdPi L θ).real {x}) θ ^ 2) =ᶠ[atTop]
      fun L : ℕ ↦ (1 - ε) ^ 2 * (bdPi L θ).real {0} ^ 2 * (1 + bdRho θ) ^ 2 *
        ((1 + bdRho θ ^ 2) + (1 - bdRho θ ^ 2) * (1 - bdRho θ ^ (2 * (L - 3))) +
          bdRho θ ^ (2 * (L - 3)) + bdRho θ ^ (2 * (L - 2))) := by
    filter_upwards [eventually_ge_atTop 4] with L hL
    have hderiv_sq (x : Fin (L + 1)) :=
      congrArg (· ^ 2) (deriv_bind_bdPi_bdKernel_eq hL hθ0 hθ1 hε0 hε1 x)
    simp_rw [hderiv_sq, mul_pow, ← Finset.mul_sum]
    set piAt : ℕ → ℝ := toNatFun (fun x ↦ (bdPi L θ).real {x})
    let h (i : ℕ) : ℝ :=
      if i ≤ 1 then piAt (i + 1) ^ 2
      else if i ≤ L - 2 then (piAt (i - 1) - piAt (i + 1)) ^ 2
      else piAt (i - 1) ^ 2
    have hfin : ∑ x : Fin (L + 1),
        (if hx1 : x.val ≤ 1 then -(bdPi L θ).real {⟨x.val + 1, by omega⟩}
         else if hx2 : x.val ≤ L - 2 then
           (bdPi L θ).real {⟨x.val - 1, by omega⟩} - (bdPi L θ).real {⟨x.val + 1, by omega⟩}
         else (bdPi L θ).real {⟨x.val - 1, by omega⟩}) ^ 2 =
        h 0 + h 1 + (∑ k ∈ Finset.range (L - 3), h (k + 2)) + h (L - 1) + h L := by
      have h1 : ∑ x : Fin (L + 1),
          (if hx1 : x.val ≤ 1 then -(bdPi L θ).real {⟨x.val + 1, by omega⟩}
           else if hx2 : x.val ≤ L - 2 then
             (bdPi L θ).real {⟨x.val - 1, by omega⟩} - (bdPi L θ).real {⟨x.val + 1, by omega⟩}
           else (bdPi L θ).real {⟨x.val - 1, by omega⟩}) ^ 2 =
          ∑ i ∈ Finset.range (L + 1), h i := by
        rw [← Fin.sum_univ_eq_sum_range h (L + 1)]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        have hx := x.isLt; dsimp only [h, piAt]
        by_cases hx1 : x.val ≤ 1
        · rw [dite_eq_left hx1, ite_eq_left hx1, toNatFun_of_lt _ (by omega), neg_sq]
        · by_cases hx2 : x.val ≤ L - 2
          · rw [dite_eq_right hx1, ite_eq_right hx1, dite_eq_left hx2, ite_eq_left hx2,
              toNatFun_of_lt _ (by omega), toNatFun_of_lt _ (by omega)]
          · rw [dite_eq_right hx1, ite_eq_right hx1, dite_eq_right hx2, ite_eq_right hx2,
              toNatFun_of_lt _ (by omega)]
      rw [h1]
      conv_lhs =>
        rw [Finset.sum_range_succ, show L = (L - 1) + 1 by omega, Finset.sum_range_succ,
          show L - 1 = 2 + (L - 3) by omega, Finset.sum_range_add, Finset.sum_range_succ,
          Finset.sum_range_one]
      rw [show 2 + (L - 3) = L - 1 by omega, show L - 1 + 1 = L by omega,
        show ∑ x ∈ Finset.range (L - 3), h (2 + x) = ∑ k ∈ Finset.range (L - 3), h (k + 2) from
          Finset.sum_congr rfl fun k _ ↦ by rw [add_comm 2 k]]
    have hh0 : h 0 = piAt 1 ^ 2 := by dsimp [h]
    have hh1 : h 1 = piAt 2 ^ 2 := by dsimp [h]
    have hhL1 : h (L - 1) = piAt (L - 2) ^ 2 := by
      dsimp only [h]; rw [ite_eq_right (by omega), ite_eq_right (by omega),
        show L - 1 - 1 = L - 2 by omega]
    have hhL : h L = piAt (L - 1) ^ 2 := by
      dsimp only [h]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    have hhint : ∑ k ∈ Finset.range (L - 3), h (k + 2) =
        (bdPi L θ).real {0} ^ 2 * (1 + bdRho θ) ^ 2 * (1 - bdRho θ ^ 2) *
          (1 - bdRho θ ^ (2 * (L - 3))) := by
      have hterm (k : ℕ) (hk : k ∈ Finset.range (L - 3)) :
          h (k + 2) = (bdPi L θ).real {0} ^ 2 * (1 + bdRho θ) ^ 2 *
            (1 - bdRho θ ^ 2) ^ 2 * (bdRho θ ^ 2) ^ k := by
        have hk' := Finset.mem_range.mp hk; dsimp only [h, piAt]
        rw [ite_eq_right (by omega), ite_eq_left (by omega), show k + 2 - 1 = k + 1 by omega,
          show k + 2 + 1 = k + 3 by omega,
          toNatFun_bdPi_interior hθ0.le hθ1 (k + 1) (by omega) (by omega),
          toNatFun_bdPi_interior hθ0.le hθ1 (k + 3) (by omega) (by omega),
          show k + 1 - 1 = k by omega, show k + 3 - 1 = k + 2 by omega,
          ← pow_mul, mul_comm 2 k, pow_add]
        ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, geom_sum_real h1ρ2 (L - 3), ← pow_mul]
      field_simp [h1ρ2]
    rw [hfin, hh0, hh1, hhint, hhL1, hhL]; dsimp only [piAt]
    rw [toNatFun_bdPi_interior hθ0.le hθ1 1 (by omega) (by omega),
      toNatFun_bdPi_interior hθ0.le hθ1 2 (by omega) (by omega),
      toNatFun_bdPi_interior hθ0.le hθ1 (L - 2) (by omega) (by omega),
      toNatFun_bdPi_interior hθ0.le hθ1 (L - 1) (by omega) (by omega),
      show 1 - 1 = 0 by omega, show 2 - 1 = 1 by omega, pow_zero, pow_one, mul_one,
      mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul,
      mul_comm (L - 2 - 1) 2, mul_comm (L - 1 - 1) 2,
      show 2 * (L - 2 - 1) = 2 * (L - 3) by omega, show 2 * (L - 1 - 1) = 2 * (L - 2) by omega]
    ring
  have hπ0_lim := tendsto_bdPi_zero hθ0 hθ1
  have hρ2L3 : Tendsto (fun L : ℕ ↦ bdRho θ ^ (2 * (L - 3))) atTop (𝓝 0) :=
    (tendsto_bdRho_pow_two_sub hθ0 hθ1 6).congr'
      (eventually_atTop.mpr ⟨3, fun L hL ↦ by dsimp only; congr 1; omega⟩)
  have hρ2L2 : Tendsto (fun L : ℕ ↦ bdRho θ ^ (2 * (L - 2))) atTop (𝓝 0) :=
    (tendsto_bdRho_pow_two_sub hθ0 hθ1 4).congr'
      (eventually_atTop.mpr ⟨2, fun L hL ↦ by dsimp only; congr 1; omega⟩)
  have hlim := (((((hπ0_lim.pow 2).const_mul ((1 - ε) ^ 2)).mul_const ((1 + bdRho θ) ^ 2)).mul
    (((((tendsto_const_nhds (x := (1 : ℝ))).sub hρ2L3).const_mul
      (1 - bdRho θ ^ 2)).const_add (1 + bdRho θ ^ 2)).add hρ2L3 |>.add hρ2L2))).congr'
    hexact.symm
  have hval : (1 - ε) ^ 2 * ((1 - bdRho θ) / 2) ^ 2 * (1 + bdRho θ) ^ 2 *
      (1 + bdRho θ ^ 2 + (1 - bdRho θ ^ 2) * (1 - 0) + 0 + 0) =
      (1 - ε) ^ 2 * (1 - bdRho θ ^ 2) ^ 2 / 2 := by ring
  rwa [hval] at hlim

/-- At `ε = 0`, the `L → ∞` squared sensitivity norm converges to `(1 - bdRho θ ^ 2) ^ 2 / 2`
(`appendix3.tex:608`). -/
theorem tendsto_sum_deriv_bind_bdPi_bdKernel_sq_zero {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1 / 2) :
    Tendsto (fun L : ℕ ↦
      ∑ x : Fin (L + 1), deriv (fun ϑ ↦ ((bdKernel L ϑ 0) ∘ₘ bdPi L θ).real {x}) θ ^ 2)
      atTop (𝓝 ((1 - bdRho θ ^ 2) ^ 2 / 2)) := by
  simpa only [sub_zero, one_pow, one_mul] using
    tendsto_sum_deriv_bind_bdPi_bdKernel_sq hθ0 hθ1 le_rfl zero_le_one

/-- `ε → 0` boundary limit of the `L → ∞` empirical MSE expression (`appendix3.tex:570-572`). -/
theorem tendsto_bd_mse_pi0_limit_eps {θ : ℝ} (hθ1 : θ < 1 / 2) :
    Tendsto (fun ε : ℝ ↦
      2 / (1 - ε) * ((1 + bdRho θ) ^ 2 / (4 * (1 - bdRho θ))) - (1 + bdRho θ) / 2)
      (𝓝 0) (𝓝 (bdRho θ * (1 + bdRho θ) / (1 - bdRho θ))) := by
  have h1ρ : 1 - bdRho θ ≠ 0 := (sub_pos.mpr (bdRho_lt_one hθ1)).ne'
  have hlim : Tendsto (fun ε : ℝ ↦
      2 / (1 - ε) * ((1 + bdRho θ) ^ 2 / (4 * (1 - bdRho θ))) - (1 + bdRho θ) / 2) (𝓝 0)
      (𝓝 (2 / (1 - (0 : ℝ)) * ((1 + bdRho θ) ^ 2 / (4 * (1 - bdRho θ))) -
        (1 + bdRho θ) / 2)) :=
    ((((tendsto_const_nhds (x := (2 : ℝ))).div
      ((tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_id) (by norm_num)).congr
      fun _ ↦ rfl).mul_const ((1 + bdRho θ) ^ 2 / (4 * (1 - bdRho θ)))).sub_const
      ((1 + bdRho θ) / 2)
  rwa [show 2 / (1 - (0 : ℝ)) * ((1 + bdRho θ) ^ 2 / (4 * (1 - bdRho θ))) - (1 + bdRho θ) / 2 =
      bdRho θ * (1 + bdRho θ) / (1 - bdRho θ) by field_simp [h1ρ]; ring] at hlim

/-- `ε → 0` boundary limit of the `L → ∞` 1-step look-ahead MSE expression
(`appendix3.tex:573-575`). -/
theorem tendsto_bd_mse_pi1_limit_eps {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1 / 2) :
    Tendsto (fun ε : ℝ ↦
      2 / (1 - ε) * ((1 + bdRho θ) ^ 2 / (4 * (1 - bdRho θ))) - (1 + bdRho θ) / 2 + 1 -
        ε ^ 2 - (1 - ε) ^ 2 / (1 + bdRho θ) - 2 * (ε + bdRho θ))
      (𝓝 0) (𝓝 (bdRho θ ^ 2 * (1 + 3 * bdRho θ) / ((1 + bdRho θ) * (1 - bdRho θ)))) := by
  have h1ρ : 1 - bdRho θ ≠ 0 := (sub_pos.mpr (bdRho_lt_one hθ1)).ne'
  have h1ρpos : 1 + bdRho θ ≠ 0 := by linarith [bdRho_pos hθ0 (by linarith)]
  have hlim : Tendsto (fun ε : ℝ ↦
      2 / (1 - ε) * ((1 + bdRho θ) ^ 2 / (4 * (1 - bdRho θ))) - (1 + bdRho θ) / 2 + 1 -
        ε ^ 2 - (1 - ε) ^ 2 / (1 + bdRho θ) - 2 * (ε + bdRho θ)) (𝓝 0)
      (𝓝 (2 / (1 - (0 : ℝ)) * ((1 + bdRho θ) ^ 2 / (4 * (1 - bdRho θ))) - (1 + bdRho θ) / 2 +
        1 - (0 : ℝ) ^ 2 - (1 - 0) ^ 2 / (1 + bdRho θ) - 2 * (0 + bdRho θ))) :=
    ((((((((tendsto_const_nhds (x := (2 : ℝ))).div
      ((tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_id) (by norm_num)).congr
      fun _ ↦ rfl).mul_const ((1 + bdRho θ) ^ 2 / (4 * (1 - bdRho θ)))).sub_const
      ((1 + bdRho θ) / 2)).add_const 1).sub (tendsto_id.pow 2)).sub
      ((((tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_id).pow 2).div_const
        (1 + bdRho θ))).sub ((tendsto_id.add_const (bdRho θ)).const_mul 2)
  rwa [show 2 / (1 - (0 : ℝ)) * ((1 + bdRho θ) ^ 2 / (4 * (1 - bdRho θ))) - (1 + bdRho θ) / 2 +
      1 - (0 : ℝ) ^ 2 - (1 - 0) ^ 2 / (1 + bdRho θ) - 2 * (0 + bdRho θ) =
      bdRho θ ^ 2 * (1 + 3 * bdRho θ) / ((1 + bdRho θ) * (1 - bdRho θ)) by
    field_simp [h1ρ, h1ρpos]; ring] at hlim

end SensitivityAndEpsLimits

end Papers.arxiv_2610_04069

end
end
