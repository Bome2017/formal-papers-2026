module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jack J. Mayo, "Minimax-Optimal Small-Loss
   Bounds for Online Linear Optimisation on $\ell_p$ Balls", arXiv:2610.36097 (v1),
   https://arxiv.org/abs/2610.36097. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_36097.QuadReduction

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Sharp Quadratic Stability Upper Bound (`thm:quadratic-log`)

Formalization of `lem:weighted-scalar`, `lem:diagonal-comparison`, the sharp stability constant
`1 ≤ barKappa p < p`, `(2, barKappa p)`-shifted-loss stability of `regF2 p`, and the upper
asymptotic `barKappa p ~ p / (2 * log p)` from `arXiv:2610.36097v1`
(`olo_paper_quadratic_proof.tex:144-364`), under standard Lean axioms only.
-/

public section

noncomputable section

open Filter Finset Matrix Set Topology
open scoped BigOperators ENNReal NNReal InnerProductSpace Gradient

namespace Papers.arxiv_2610_36097

/-! ### 1. Weighted Scalar Bregman Cost (`lem:weighted-scalar`) -/

section WeightedScalar

/-- Scalar weight `ς_r(t) = D_φ(1, t) / (1 - t)^2` for `t < 1`, extended by `(r - 1)/2` for
`t ≥ 1`. -/
def varsigma (r t : ℝ) : ℝ :=
  if t < 1 then Convex.lpPowerBregman r 1 t / (1 - t) ^ 2 else (r - 1) / 2

/-- Pointwise unfolding of `varsigma`. -/
theorem varsigma_apply (r t : ℝ) :
    varsigma r t = if t < 1 then Convex.lpPowerBregman r 1 t / (1 - t) ^ 2 else (r - 1) / 2 := by
  rfl

/-- Endpoint value `varsigma r 1 = (r - 1) / 2`. -/
@[simp] theorem varsigma_one (r : ℝ) : varsigma r 1 = (r - 1) / 2 := by
  simp [varsigma_apply]

/-- At `r = 2`, `varsigma 2 t = 1 / 2` identically. -/
theorem varsigma_two (t : ℝ) : varsigma 2 t = 1 / 2 := by
  rw [varsigma_apply]
  split_ifs with ht
  · have hbr : Convex.lpPowerBregman 2 1 t = (1 - t) ^ 2 / 2 := by
      rw [Convex.lpPowerBregman_apply, Convex.lpPower_apply, Convex.lpPower_apply,
        Convex.lpPowerDeriv_eq_sign_mul]
      simp only [abs_one, Real.rpow_two, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, sq_abs]
      rcases lt_trichotomy t 0 with hlt | rfl | hgt
      · rw [Real.sign_of_neg hlt, abs_of_neg hlt]; ring
      · norm_num
      · rw [Real.sign_of_pos hgt, abs_of_pos hgt]; ring
    rw [hbr]
    have hne : (1 - t) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.2 ht.ne')
    field_simp [hne]
  · norm_num

private def regPsi (r eps x : ℝ) : ℝ := (x ^ 2 + eps) ^ (r / 2) / r

private def regPsi' (r eps x : ℝ) : ℝ := x * (x ^ 2 + eps) ^ (r / 2 - 1)

private def regPsi'' (r eps x : ℝ) : ℝ :=
  (r - 1) * (x ^ 2 + eps) ^ (r / 2 - 1) + (2 - r) * eps * (x ^ 2 + eps) ^ (r / 2 - 2)

private def regBreg (r eps w v : ℝ) : ℝ :=
  regPsi r eps w - regPsi r eps v - regPsi' r eps v * (w - v)

private lemma continuous_regPsi'' {r eps : ℝ} (heps : 0 < eps) : Continuous (regPsi'' r eps) := by
  have hpos : ∀ t : ℝ, t ^ 2 + eps ≠ 0 := fun t ↦ by positivity
  refine Continuous.add ?_ ?_
  · exact continuous_const.mul
      (((continuous_pow 2).add continuous_const).rpow_const fun t ↦ Or.inl (hpos t))
  · exact continuous_const.mul
      (((continuous_pow 2).add continuous_const).rpow_const fun t ↦ Or.inl (hpos t))

private lemma hasDerivAt_regPsi {r eps x : ℝ} (hr0 : r ≠ 0) (heps : 0 < eps) :
    HasDerivAt (regPsi r eps) (regPsi' r eps x) x := by
  have hpos : 0 < x ^ 2 + eps := by positivity
  have h1 := ((hasDerivAt_pow 2 x).add_const eps).rpow_const (p := r / 2) (Or.inl hpos.ne')
  refine (h1.div_const r).congr_deriv ?_
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, regPsi']
  field_simp [hr0]

private lemma hasDerivAt_regPsi' {r eps x : ℝ} (heps : 0 < eps) :
    HasDerivAt (regPsi' r eps) (regPsi'' r eps x) x := by
  have hpos : 0 < x ^ 2 + eps := by positivity
  have h1 := ((hasDerivAt_pow 2 x).add_const eps).rpow_const (p := r / 2 - 1) (Or.inl hpos.ne')
  have hm := (hasDerivAt_id' x).mul h1
  refine hm.congr_deriv ?_
  simp only [one_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one, regPsi'']
  have hrp : (x ^ 2 + eps) ^ (r / 2 - 1) = (x ^ 2 + eps) * (x ^ 2 + eps) ^ (r / 2 - 2) := by
    calc (x ^ 2 + eps) ^ (r / 2 - 1) = (x ^ 2 + eps) ^ (1 + (r / 2 - 2)) := by congr 1; ring
      _ = (x ^ 2 + eps) ^ (1 : ℝ) * (x ^ 2 + eps) ^ (r / 2 - 2) :=
          Real.rpow_add hpos 1 (r / 2 - 2)
      _ = (x ^ 2 + eps) * (x ^ 2 + eps) ^ (r / 2 - 2) := by rw [Real.rpow_one]
  rw [show r / 2 - 1 - 1 = r / 2 - 2 by ring, hrp]
  ring

private lemma regBreg_eq_integral {r eps w v : ℝ} (hr0 : r ≠ 0) (heps : 0 < eps) :
    regBreg r eps w v =
      (w - v) ^ 2 * ∫ τ in (0 : ℝ)..1, (1 - τ) * regPsi'' r eps (v + τ * (w - v)) := by
  let u : ℝ → ℝ := fun τ ↦ v + τ * (w - v)
  let G : ℝ → ℝ := fun τ ↦ regPsi r eps (u τ) + (1 - τ) * (w - v) * regPsi' r eps (u τ)
  have hu_d : ∀ τ : ℝ, HasDerivAt u (w - v) τ := fun τ ↦
    (((hasDerivAt_id' τ).mul_const (w - v)).const_add v).congr_deriv (one_mul _)
  have hG_d : ∀ τ ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt G ((1 - τ) * (w - v) ^ 2 * regPsi'' r eps (u τ)) τ := fun τ _ ↦ by
    have hp1 := (hasDerivAt_regPsi hr0 heps (x := u τ)).comp τ (hu_d τ)
    have hp2 := (hasDerivAt_regPsi' heps (r := r) (x := u τ)).comp τ (hu_d τ)
    have hl : HasDerivAt (fun s : ℝ ↦ (1 - s) * (w - v)) (-(w - v)) τ := by
      convert ((hasDerivAt_const τ (1 : ℝ)).sub (hasDerivAt_id' τ)).mul_const (w - v) using 1
      ring
    refine (hp1.add (hl.mul hp2)).congr_deriv ?_
    dsimp [G]; ring
  have hcont_u : Continuous u := continuous_const.add (continuous_id.mul continuous_const)
  have hcont_int : Continuous (fun τ : ℝ ↦ (1 - τ) * (w - v) ^ 2 * regPsi'' r eps (u τ)) :=
    ((continuous_const.sub continuous_id).mul continuous_const).mul
      ((continuous_regPsi'' heps).comp hcont_u)
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hG_d
    (hcont_int.intervalIntegrable 0 1)
  have hG0 : G 0 = regPsi r eps v + (w - v) * regPsi' r eps v := by simp [G, u]
  have hG1 : G 1 = regPsi r eps w := by simp [G, u]
  rw [hG1, hG0] at hint
  have hB : regBreg r eps w v =
      ∫ τ in (0 : ℝ)..1, (w - v) ^ 2 * ((1 - τ) * regPsi'' r eps (u τ)) := by
    rw [show (fun τ : ℝ ↦ (w - v) ^ 2 * ((1 - τ) * regPsi'' r eps (u τ))) =
        fun τ : ℝ ↦ (1 - τ) * (w - v) ^ 2 * regPsi'' r eps (u τ) from funext fun _ ↦ by ring,
      hint, regBreg]
    ring
  rw [hB, intervalIntegral.integral_const_mul]

private lemma regPsi''_antitone_abs {r eps x y : ℝ} (hr1 : 1 < r) (hr2 : r ≤ 2)
    (heps : 0 < eps) (hxy : |x| ≤ |y|) :
    regPsi'' r eps y ≤ regPsi'' r eps x := by
  have hx_le : x ^ 2 + eps ≤ y ^ 2 + eps := by
    have hsq : |x| ^ 2 ≤ |y| ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hxy 2
    simpa [sq_abs] using hsq
  have hpx : 0 < x ^ 2 + eps := by positivity
  have h1 : (y ^ 2 + eps) ^ (r / 2 - 1) ≤ (x ^ 2 + eps) ^ (r / 2 - 1) :=
    Real.rpow_le_rpow_of_nonpos hpx hx_le (by linarith)
  have h2 : (y ^ 2 + eps) ^ (r / 2 - 2) ≤ (x ^ 2 + eps) ^ (r / 2 - 2) :=
    Real.rpow_le_rpow_of_nonpos hpx hx_le (by linarith)
  have hc1 : 0 ≤ r - 1 := by linarith
  have hc2 : 0 ≤ (2 - r) * eps := mul_nonneg (by linarith) heps.le
  rw [regPsi'', regPsi'']
  exact add_le_add (mul_le_mul_of_nonneg_left h1 hc1) (mul_le_mul_of_nonneg_left h2 hc2)

private lemma regPsi''_ge_endpoint {r eps x : ℝ} (hr1 : 1 < r) (hr2 : r ≤ 2)
    (heps : 0 < eps) (hx : |x| ≤ 1) :
    (r - 1) * (1 + eps) ^ (r / 2 - 1) ≤ regPsi'' r eps x := by
  have h1 : (r - 1) * (1 + eps) ^ (r / 2 - 1) ≤ (r - 1) * (x ^ 2 + eps) ^ (r / 2 - 1) := by
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by linarith)
    have hsq : |x| * |x| ≤ 1 * 1 := mul_self_le_mul_self (abs_nonneg x) hx
    nlinarith [sq_abs x]
  have h2 : 0 ≤ (2 - r) * eps * (x ^ 2 + eps) ^ (r / 2 - 2) :=
    mul_nonneg (mul_nonneg (by linarith) heps.le) (Real.rpow_nonneg (by positivity) _)
  rw [regPsi'']; linarith

private lemma intervalIntegrable_one_sub_regPsi'' {r eps a b : ℝ} (heps : 0 < eps) :
    IntervalIntegrable (fun τ : ℝ ↦ (1 - τ) * regPsi'' r eps (a + τ * b))
      MeasureTheory.volume 0 1 := by
  refine ((continuous_const.sub continuous_id).mul
    ((continuous_regPsi'' heps).comp
      (continuous_const.add (continuous_id.mul continuous_const)))).intervalIntegrable 0 1

private lemma integral_one_sub_eq_half : ∫ τ in (0 : ℝ)..1, (1 - τ) = (1 : ℝ) / 2 := by
  have hd : ∀ τ ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ ↦ s - s ^ 2 / 2) (1 - τ) τ :=
    fun τ _ ↦ by
      have := (hasDerivAt_id' τ).sub ((hasDerivAt_pow 2 τ).div_const 2)
      exact this.congr_deriv (by simp)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((continuous_const.sub continuous_id).intervalIntegrable _ _)]
  norm_num

private lemma tendsto_regBreg {r w v : ℝ} (hr1 : 1 < r) :
    Tendsto (fun eps : ℝ ↦ regBreg r eps w v) (𝓝[>] 0) (𝓝 (Convex.lpPowerBregman r w v)) := by
  have hr0 : 0 < r := zero_lt_one.trans hr1
  have hPsi : ∀ x : ℝ, Tendsto (fun eps : ℝ ↦ regPsi r eps x) (𝓝[>] 0)
      (𝓝 (Convex.lpPower r x)) := fun x ↦ by
    have hcont : Continuous (fun eps : ℝ ↦ x ^ 2 + eps) := continuous_const.add continuous_id
    have ht := (hcont.continuousAt (x := (0 : ℝ))).rpow_const (p := r / 2) (Or.inr (by positivity))
    have hval : (x ^ 2) ^ (r / 2) / r = Convex.lpPower r x := by
      rw [← sq_abs x, ← Real.rpow_natCast |x| 2, Nat.cast_ofNat,
        ← Real.rpow_mul (abs_nonneg x), show (2 : ℝ) * (r / 2) = r by ring,
        Convex.lpPower_apply]
    simpa [regPsi, hval] using (ht.div_const r).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have hPsi' : Tendsto (fun eps : ℝ ↦ regPsi' r eps v) (𝓝[>] 0)
      (𝓝 (Convex.lpPowerDeriv r v)) := by
    by_cases hv : v = 0
    · subst hv; simp only [regPsi', zero_mul, Convex.lpPowerDeriv_zero]; exact tendsto_const_nhds
    · have hcont : Continuous (fun eps : ℝ ↦ v ^ 2 + eps) := continuous_const.add continuous_id
      have ht := (hcont.continuousAt (x := (0 : ℝ))).rpow_const
        (p := r / 2 - 1) (Or.inl (by positivity : v ^ 2 + 0 ≠ 0))
      have hval : v * (v ^ 2) ^ (r / 2 - 1) = Convex.lpPowerDeriv r v := by
        rw [← sq_abs v, ← Real.rpow_natCast |v| 2, Nat.cast_ofNat,
          ← Real.rpow_mul (abs_nonneg v), show (2 : ℝ) * (r / 2 - 1) = r - 2 by ring,
          Convex.lpPowerDeriv_eq_sign_mul]
        have hsign : v = Real.sign v * |v| := by
          rcases lt_or_gt_of_ne hv with h | h <;>
            [simp [Real.sign_of_neg h, abs_of_neg h]; simp [Real.sign_of_pos h, abs_of_pos h]]
        calc v * |v| ^ (r - 2)
            = (Real.sign v * |v|) * |v| ^ (r - 2) := congrArg (· * |v| ^ (r - 2)) hsign
          _ = Real.sign v * (|v| * |v| ^ (r - 2)) := mul_assoc _ _ _
          _ = Real.sign v * (|v| ^ (1 : ℝ) * |v| ^ (r - 2)) := by rw [Real.rpow_one]
          _ = Real.sign v * |v| ^ (1 + (r - 2)) := by rw [← Real.rpow_add (abs_pos.2 hv)]
          _ = Real.sign v * |v| ^ (r - 1) := by congr 2; ring
      simpa [regPsi', hval] using
        (tendsto_const_nhds (x := v)).mul (ht.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
  rw [Convex.lpPowerBregman_apply]
  exact ((hPsi w).sub (hPsi v)).sub (hPsi'.mul tendsto_const_nhds)

private lemma tendsto_one_add_eps_rpow {r : ℝ} :
    Tendsto (fun eps : ℝ ↦ (1 + eps) ^ (r / 2 - 1)) (𝓝[>] 0) (𝓝 1) := by
  have hcont : Continuous (fun eps : ℝ ↦ (1 : ℝ) + eps) := continuous_const.add continuous_id
  have ht := (hcont.continuousAt (x := (0 : ℝ))).rpow_const
    (p := r / 2 - 1) (Or.inl (by norm_num : (1 : ℝ) + 0 ≠ 0))
  simpa using ht.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))

/-- Lemma `lem:weighted-scalar` (part 1): `varsigma r` is antitone on `[0, 1]` for `1 < r ≤ 2`. -/
theorem antitoneOn_varsigma {r : ℝ} (hr1 : 1 < r) (hr2 : r ≤ 2) :
    AntitoneOn (varsigma r) (Set.Icc 0 1) := by
  have hr0 : 0 < r := zero_lt_one.trans hr1
  intro t₁ ht₁ t₂ ht₂ h12
  rcases eq_or_lt_of_le ht₂.2 with rfl | ht2_lt
  · rcases eq_or_lt_of_le h12 with rfl | ht1_lt
    · exact le_rfl
    · have hvt1 : varsigma r t₁ = Convex.lpPowerBregman r 1 t₁ / (1 - t₁) ^ 2 := by
        simp [varsigma_apply, ht1_lt]
      rw [varsigma_one, hvt1, le_div_iff₀ (pow_pos (sub_pos.2 ht1_lt) 2)]
      have hlim_l : Tendsto (fun eps : ℝ ↦ (r - 1) / 2 * (1 + eps) ^ (r / 2 - 1) * (1 - t₁) ^ 2)
          (𝓝[>] 0) (𝓝 (((r - 1) / 2) * (1 - t₁) ^ 2)) := by
        simpa using (tendsto_const_nhds.mul tendsto_one_add_eps_rpow).mul tendsto_const_nhds
      refine le_of_tendsto_of_tendsto hlim_l (tendsto_regBreg hr1) ?_
      filter_upwards [self_mem_nhdsWithin] with eps heps
      rw [Set.mem_Ioi] at heps
      rw [regBreg_eq_integral hr0.ne' heps, mul_comm ((1 - t₁) ^ 2)]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have hint_eq : (r - 1) / 2 * (1 + eps) ^ (r / 2 - 1) =
          ∫ τ in (0 : ℝ)..1, (1 - τ) * ((r - 1) * (1 + eps) ^ (r / 2 - 1)) := by
        rw [intervalIntegral.integral_mul_const, integral_one_sub_eq_half]; ring
      rw [hint_eq]
      refine intervalIntegral.integral_mono_on zero_le_one
        (((continuous_const.sub continuous_id).mul continuous_const).intervalIntegrable 0 1)
        (intervalIntegrable_one_sub_regPsi'' heps) fun τ hτ ↦ ?_
      refine mul_le_mul_of_nonneg_left (regPsi''_ge_endpoint hr1 hr2 heps ?_) (sub_nonneg.2 hτ.2)
      rw [abs_of_nonneg (by nlinarith [ht₁.1, ht₁.2, hτ.1, hτ.2])]
      nlinarith [ht₁.2, hτ.1, hτ.2]
  · have ht1_lt : t₁ < 1 := h12.trans_lt ht2_lt
    have hvt1 : varsigma r t₁ = Convex.lpPowerBregman r 1 t₁ / (1 - t₁) ^ 2 := by
      simp [varsigma_apply, ht1_lt]
    have hvt2 : varsigma r t₂ = Convex.lpPowerBregman r 1 t₂ / (1 - t₂) ^ 2 := by
      simp [varsigma_apply, ht2_lt]
    rw [hvt1, hvt2, div_le_div_iff₀ (pow_pos (sub_pos.2 ht2_lt) 2) (pow_pos (sub_pos.2 ht1_lt) 2)]
    refine le_of_tendsto_of_tendsto
      ((tendsto_regBreg hr1).mul (tendsto_const_nhds (x := (1 - t₁) ^ 2)))
      ((tendsto_regBreg hr1).mul (tendsto_const_nhds (x := (1 - t₂) ^ 2))) ?_
    filter_upwards [self_mem_nhdsWithin] with eps heps
    rw [Set.mem_Ioi] at heps
    have hI_le : ∫ τ in (0 : ℝ)..1, (1 - τ) * regPsi'' r eps (t₂ + τ * (1 - t₂)) ≤
        ∫ τ in (0 : ℝ)..1, (1 - τ) * regPsi'' r eps (t₁ + τ * (1 - t₁)) := by
      refine intervalIntegral.integral_mono_on zero_le_one
        (intervalIntegrable_one_sub_regPsi'' heps) (intervalIntegrable_one_sub_regPsi'' heps)
        fun τ hτ ↦ mul_le_mul_of_nonneg_left (regPsi''_antitone_abs hr1 hr2 heps ?_)
          (sub_nonneg.2 hτ.2)
      have hnn1 : 0 ≤ t₁ + τ * (1 - t₁) := by nlinarith [ht₁.1, ht₁.2, hτ.1, hτ.2]
      have hnn2 : 0 ≤ t₂ + τ * (1 - t₂) := by nlinarith [ht₂.1, ht₂.2, hτ.1, hτ.2]
      rw [abs_of_nonneg hnn1, abs_of_nonneg hnn2]
      nlinarith [h12, hτ.1, hτ.2]
    rw [regBreg_eq_integral hr0.ne' heps, regBreg_eq_integral hr0.ne' heps]
    calc (1 - t₂) ^ 2 * (∫ τ in (0 : ℝ)..1, (1 - τ) * regPsi'' r eps (t₂ + τ * (1 - t₂))) *
            (1 - t₁) ^ 2
        = ((1 - t₁) ^ 2 * (1 - t₂) ^ 2) *
            ∫ τ in (0 : ℝ)..1, (1 - τ) * regPsi'' r eps (t₂ + τ * (1 - t₂)) := by ring
      _ ≤ ((1 - t₁) ^ 2 * (1 - t₂) ^ 2) *
            ∫ τ in (0 : ℝ)..1, (1 - τ) * regPsi'' r eps (t₁ + τ * (1 - t₁)) :=
          mul_le_mul_of_nonneg_left hI_le (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      _ = (1 - t₁) ^ 2 * (∫ τ in (0 : ℝ)..1, (1 - τ) * regPsi'' r eps (t₁ + τ * (1 - t₁))) *
            (1 - t₂) ^ 2 := by ring

/-- Lower bound `varsigma r t ≥ (r - 1) / 2` for `t ∈ [0, 1]` and `1 < r ≤ 2`. -/
theorem varsigma_ge_half_nu {r t : ℝ} (hr1 : 1 < r) (hr2 : r ≤ 2) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (r - 1) / 2 ≤ varsigma r t := by
  simpa [varsigma_one] using antitoneOn_varsigma hr1 hr2 ⟨ht0, ht1⟩ ⟨zero_le_one, le_rfl⟩ ht1

/-- Lemma `lem:weighted-scalar` (part 2): `D_φ(w, v) ≥ ς_r(|v|) (w - v)^2 ≥ ((r-1)/2)(w-v)^2`
for `v, w ∈ [-1, 1]` and `1 < r ≤ 2`. -/
theorem lpPowerBregman_ge_varsigma_mul_sq {r v w : ℝ} (hr1 : 1 < r) (hr2 : r ≤ 2)
    (hv : |v| ≤ 1) (hw : |w| ≤ 1) :
    varsigma r |v| * (w - v) ^ 2 ≤ Convex.lpPowerBregman r w v ∧
      ((r - 1) / 2) * (w - v) ^ 2 ≤ varsigma r |v| * (w - v) ^ 2 := by
  have hr0 : 0 < r := zero_lt_one.trans hr1
  have hsec : ((r - 1) / 2) * (w - v) ^ 2 ≤ varsigma r |v| * (w - v) ^ 2 :=
    mul_le_mul_of_nonneg_right (varsigma_ge_half_nu hr1 hr2 (abs_nonneg v) hv) (sq_nonneg _)
  refine ⟨?_, hsec⟩
  rcases eq_or_lt_of_le hv with hv1 | hv_lt
  · rw [hv1, varsigma_one]
    have hlim : Tendsto (fun eps : ℝ ↦ ((r - 1) / 2 * (1 + eps) ^ (r / 2 - 1)) * (w - v) ^ 2)
        (𝓝[>] 0) (𝓝 (((r - 1) / 2) * (w - v) ^ 2)) := by
      simpa using (tendsto_const_nhds.mul tendsto_one_add_eps_rpow).mul tendsto_const_nhds
    refine le_of_tendsto_of_tendsto hlim (tendsto_regBreg hr1) ?_
    filter_upwards [self_mem_nhdsWithin] with eps heps
    rw [Set.mem_Ioi] at heps
    rw [regBreg_eq_integral hr0.ne' heps, mul_comm ((w - v) ^ 2)]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have hint_eq : (r - 1) / 2 * (1 + eps) ^ (r / 2 - 1) =
        ∫ τ in (0 : ℝ)..1, (1 - τ) * ((r - 1) * (1 + eps) ^ (r / 2 - 1)) := by
      rw [intervalIntegral.integral_mul_const, integral_one_sub_eq_half]; ring
    rw [hint_eq]
    refine intervalIntegral.integral_mono_on zero_le_one
      (((continuous_const.sub continuous_id).mul continuous_const).intervalIntegrable 0 1)
      (intervalIntegrable_one_sub_regPsi'' heps) fun τ hτ ↦
      mul_le_mul_of_nonneg_left (regPsi''_ge_endpoint hr1 hr2 heps ?_) (sub_nonneg.2 hτ.2)
    have heq : v + τ * (w - v) = (1 - τ) * v + τ * w := by ring
    rw [heq]
    calc |(1 - τ) * v + τ * w|
        ≤ |(1 - τ) * v| + |τ * w| := abs_add_le _ _
      _ = (1 - τ) * |v| + τ * |w| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.2 hτ.2), abs_of_nonneg hτ.1]
      _ ≤ (1 - τ) * 1 + τ * 1 := by nlinarith [hτ.1, hτ.2, hv, hw]
      _ = 1 := by ring
  · have hpos_den : 0 < (1 - |v|) ^ 2 := pow_pos (sub_pos.2 hv_lt) 2
    have hvs_v : varsigma r |v| = Convex.lpPowerBregman r 1 |v| / (1 - |v|) ^ 2 := by
      simp [varsigma_apply, hv_lt]
    rw [hvs_v, div_mul_eq_mul_div, div_le_iff₀ hpos_den]
    refine le_of_tendsto_of_tendsto
      ((tendsto_regBreg hr1).mul (tendsto_const_nhds (x := (w - v) ^ 2)))
      ((tendsto_regBreg hr1).mul (tendsto_const_nhds (x := (1 - |v|) ^ 2))) ?_
    filter_upwards [self_mem_nhdsWithin] with eps heps
    rw [Set.mem_Ioi] at heps
    have hI_le : ∫ τ in (0 : ℝ)..1, (1 - τ) * regPsi'' r eps (|v| + τ * (1 - |v|)) ≤
        ∫ τ in (0 : ℝ)..1, (1 - τ) * regPsi'' r eps (v + τ * (w - v)) := by
      refine intervalIntegral.integral_mono_on zero_le_one
        (intervalIntegrable_one_sub_regPsi'' heps) (intervalIntegrable_one_sub_regPsi'' heps)
        fun τ hτ ↦ mul_le_mul_of_nonneg_left (regPsi''_antitone_abs hr1 hr2 heps ?_)
          (sub_nonneg.2 hτ.2)
      have hnn : 0 ≤ |v| + τ * (1 - |v|) := by nlinarith [abs_nonneg v, hv, hτ.1, hτ.2]
      rw [abs_of_nonneg hnn]
      calc |v + τ * (w - v)| = |(1 - τ) * v + τ * w| := by congr 1; ring
        _ ≤ |(1 - τ) * v| + |τ * w| := abs_add_le _ _
        _ = (1 - τ) * |v| + τ * |w| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.2 hτ.2), abs_of_nonneg hτ.1]
        _ ≤ (1 - τ) * |v| + τ * 1 := by nlinarith [hτ.1, hw]
        _ = |v| + τ * (1 - |v|) := by ring
    rw [regBreg_eq_integral hr0.ne' heps, regBreg_eq_integral hr0.ne' heps]
    calc (1 - |v|) ^ 2 * (∫ τ in (0 : ℝ)..1, (1 - τ) * regPsi'' r eps (|v| + τ * (1 - |v|))) *
            (w - v) ^ 2
        = ((1 - |v|) ^ 2 * (w - v) ^ 2) *
            ∫ τ in (0 : ℝ)..1, (1 - τ) * regPsi'' r eps (|v| + τ * (1 - |v|)) := by ring
      _ ≤ ((1 - |v|) ^ 2 * (w - v) ^ 2) *
            ∫ τ in (0 : ℝ)..1, (1 - τ) * regPsi'' r eps (v + τ * (w - v)) :=
          mul_le_mul_of_nonneg_left hI_le (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      _ = (w - v) ^ 2 * (∫ τ in (0 : ℝ)..1, (1 - τ) * regPsi'' r eps (v + τ * (w - v))) *
            (1 - |v|) ^ 2 := by ring

/-- Lemma `lem:weighted-scalar` (`eq:scalar-weighted`): for `1 < r ≤ 2`, `v, w ∈ [-1, 1]`,
`0 ≤ b`, and `0 < t < 1`,
`(w - v)^2 / (1 + b |v|^{2-r}) ≤ max (ς_r(t)⁻¹) (2 / ((r - 1)(1 + b t^{2-r}))) D_φ(w, v)`. -/
theorem weighted_scalar {r v w b t : ℝ} (hr1 : 1 < r) (hr2 : r ≤ 2) (hv : |v| ≤ 1)
    (hw : |w| ≤ 1) (hb : 0 ≤ b) (ht0 : 0 < t) (ht1 : t < 1) :
    (w - v) ^ 2 / (1 + b * |v| ^ (2 - r)) ≤
      max (varsigma r t)⁻¹ (2 / ((r - 1) * (1 + b * t ^ (2 - r)))) *
        Convex.lpPowerBregman r w v := by
  obtain ⟨hD1, hD2⟩ := lpPowerBregman_ge_varsigma_mul_sq hr1 hr2 hv hw
  have hς_t : (r - 1) / 2 ≤ varsigma r t := varsigma_ge_half_nu hr1 hr2 ht0.le ht1.le
  have hς_pos : 0 < varsigma r t := lt_of_lt_of_le (div_pos (sub_pos.2 hr1) zero_lt_two) hς_t
  have hD_nn : 0 ≤ Convex.lpPowerBregman r w v := le_trans (mul_nonneg (by linarith) (sq_nonneg _))
    (hD2.trans hD1)
  rcases le_or_gt |v| t with hvt | htv
  · have hanti : varsigma r t ≤ varsigma r |v| :=
      antitoneOn_varsigma hr1 hr2 ⟨abs_nonneg v, hv⟩ ⟨ht0.le, ht1.le⟩ hvt
    have hden : 1 ≤ 1 + b * |v| ^ (2 - r) := by
      linarith [mul_nonneg hb (Real.rpow_nonneg (abs_nonneg v) (2 - r))]
    have h1 : (w - v) ^ 2 / (1 + b * |v| ^ (2 - r)) ≤ (w - v) ^ 2 :=
      div_le_self (sq_nonneg _) hden
    have h2 : (w - v) ^ 2 ≤ (varsigma r t)⁻¹ * Convex.lpPowerBregman r w v := by
      have hmul : varsigma r t * (w - v) ^ 2 ≤ Convex.lpPowerBregman r w v :=
        (mul_le_mul_of_nonneg_right hanti (sq_nonneg _)).trans hD1
      exact (le_inv_mul_iff₀ hς_pos).2 hmul
    exact (h1.trans h2).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hD_nn)
  · have hden_le : 1 + b * t ^ (2 - r) ≤ 1 + b * |v| ^ (2 - r) := by
      gcongr
    have hden_pos : 0 < 1 + b * t ^ (2 - r) := by
      have : 0 ≤ b * t ^ (2 - r) := mul_nonneg hb (Real.rpow_nonneg ht0.le _)
      linarith
    have h1 : (w - v) ^ 2 / (1 + b * |v| ^ (2 - r)) ≤ (w - v) ^ 2 / (1 + b * t ^ (2 - r)) :=
      div_le_div_of_nonneg_left (sq_nonneg _) hden_pos hden_le
    have h2 : (w - v) ^ 2 / (1 + b * t ^ (2 - r)) ≤
        (2 / ((r - 1) * (1 + b * t ^ (2 - r)))) * Convex.lpPowerBregman r w v := by
      have hnu : 0 < r - 1 := sub_pos.2 hr1
      have hbr : ((r - 1) / 2) * (w - v) ^ 2 ≤ Convex.lpPowerBregman r w v := hD2.trans hD1
      rw [div_mul_eq_mul_div, div_le_div_iff₀ hden_pos (mul_pos hnu hden_pos)]
      nlinarith [hden_pos]
    exact (h1.trans h2).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hD_nn)

end WeightedScalar

/-! ### 2. Diagonal Majorant Comparison (`lem:diagonal-comparison`) -/

section DiagonalComparison

/-- Diagonal matrix representation of `quadBarJ p x`. -/
theorem quadBarJ_eq_diagonal {d : ℕ} (p : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    quadBarJ p x = Matrix.diagonal (fun i ↦ 1 + hessianWeightB p x * hessianDiagPi p x i) := by
  ext i j
  rw [quadBarJ_def]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

/-- Explicit inverse of `quadBarJ p x` as a diagonal matrix. -/
theorem quadBarJ_inv_eq_diagonal {d : ℕ} {p : ℝ} (hp : 2 ≤ p)
    {x : EuclideanSpace ℝ (Fin d)} (hx0 : x ≠ 0) (hx : x ∈ interior (lpBall d p)) :
    (quadBarJ p x)⁻¹ =
      Matrix.diagonal (fun i ↦ (1 + hessianWeightB p x * hessianDiagPi p x i)⁻¹) := by
  have hb_nn : 0 ≤ hessianWeightB p x := hessianWeightB_nonneg (by linarith) hx0 hx
  have hdiag_pos : ∀ i : Fin d, 0 < 1 + hessianWeightB p x * hessianDiagPi p x i := fun i ↦ by
    have hpi : 0 ≤ hessianDiagPi p x i := by
      rw [hessianDiagPi_apply]; exact Real.rpow_nonneg (abs_nonneg _) _
    linarith [mul_nonneg hb_nn hpi]
  refine Matrix.inv_eq_left_inv ?_
  rw [quadBarJ_eq_diagonal, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one
  exact inv_mul_cancel₀ (hdiag_pos _).ne'

/-- Diagonal quadratic form formula `ζ ⬝ᵥ (quadBarJ p x)⁻¹ *ᵥ ζ`. -/
theorem quadBarJ_inv_quadForm {d : ℕ} {p : ℝ} (hp : 2 ≤ p)
    {x : EuclideanSpace ℝ (Fin d)} (hx0 : x ≠ 0) (hx : x ∈ interior (lpBall d p))
    (ζ : EuclideanSpace ℝ (Fin d)) :
    ζ.ofLp ⬝ᵥ ((quadBarJ p x)⁻¹ *ᵥ ζ.ofLp) =
      ∑ i : Fin d, ζ.ofLp i ^ 2 / (1 + hessianWeightB p x * hessianDiagPi p x i) := by
  rw [quadBarJ_inv_eq_diagonal hp hx0 hx, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mulVec_diagonal, div_eq_mul_inv]; ring

/-- Lemma `lem:diagonal-comparison`: for `2 ≤ p`, `x ≠ 0`, `x ∈ interior (lpBall d p)`, and
every `ζ`, `ζᵀ J(x)⁻¹ ζ ≤ ζᵀ J̄(x)⁻¹ ζ + (1 - ‖x‖_p) * h(ζ)^2`. -/
theorem diagonal_comparison {d : ℕ} {p : ℝ} (hp : 2 ≤ p)
    {x : EuclideanSpace ℝ (Fin d)} (hx0 : x ≠ 0) (hx : x ∈ interior (lpBall d p))
    (ζ : EuclideanSpace ℝ (Fin d)) :
    ζ.ofLp ⬝ᵥ ((quadHessianF2 p x)⁻¹ *ᵥ ζ.ofLp) ≤
      ζ.ofLp ⬝ᵥ ((quadBarJ p x)⁻¹ *ᵥ ζ.ofLp) +
        (1 - primalNorm p x) * supportFun p ζ ^ 2 := by
  have hp1 : 1 < p := by linarith
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hρ_pos : 0 < primalNorm p x := by
    rw [primalNorm_apply]
    exact (Convex.lpVecNorm_pos_iff hp0 x.ofLp).2 fun h ↦ hx0 (WithLp.ofLp_injective 2 h)
  have hρ_lt1 : primalNorm p x < 1 := (mem_interior_lpBall_iff hp0).1 hx
  have hη_pos : 0 < 1 - primalNorm p x := sub_pos.2 hρ_lt1
  have hb_nn : 0 ≤ hessianWeightB p x := hessianWeightB_nonneg hp1.le hx0 hx
  set b := hessianWeightB p x
  set η := 1 - primalNorm p x
  set v := (primalNormGrad p x).ofLp
  have hdiag_pos : ∀ i : Fin d, 0 < 1 + b * hessianDiagPi p x i := fun i ↦ by
    have : 0 ≤ hessianDiagPi p x i := by
      rw [hessianDiagPi_apply]; exact Real.rpow_nonneg (abs_nonneg _) _
    linarith [mul_nonneg hb_nn this]
  by_cases hcmp : b ≤ η⁻¹
  · set ξ := (quadHessianF2 p x)⁻¹ *ᵥ ζ.ofLp
    have hJξ : quadHessianF2 p x *ᵥ ξ = ζ.ofLp :=
      quadHessianF2_mul_inv_mulVec hp hx0 hx ζ.ofLp
    have hloew : ξ ⬝ᵥ (quadBarJ p x *ᵥ ξ) ≤ ξ ⬝ᵥ (quadHessianF2 p x *ᵥ ξ) := by
      have hexp : ξ ⬝ᵥ (quadHessianF2 p x *ᵥ ξ) =
          ξ ⬝ᵥ (quadBarJ p x *ᵥ ξ) + (η⁻¹ - b) * (v ⬝ᵥ ξ) ^ 2 := by
        rw [quadHessianF2_def, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add,
          dotProduct_smul]
        have hvv : ξ ⬝ᵥ (Matrix.vecMulVec v v *ᵥ ξ) = (v ⬝ᵥ ξ) ^ 2 := by
          simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply]
          calc ∑ i : Fin d, ξ i * ∑ j : Fin d, v i * v j * ξ j
              = ∑ i : Fin d, (ξ i * v i) * ∑ j : Fin d, v j * ξ j := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [Finset.mul_sum, Finset.mul_sum]
                exact Finset.sum_congr rfl fun j _ ↦ by ring
            _ = (∑ i : Fin d, ξ i * v i) * ∑ j : Fin d, v j * ξ j := (Finset.sum_mul _ _ _).symm
            _ = (∑ i : Fin d, v i * ξ i) ^ 2 := by
                rw [sq]; congr 1; exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
        rw [hvv]; simp only [smul_eq_mul]; ring
      linarith [mul_nonneg (sub_nonneg.2 hcmp) (sq_nonneg (v ⬝ᵥ ξ))]
    have hcs : (ζ.ofLp ⬝ᵥ ξ) ^ 2 ≤
        (ζ.ofLp ⬝ᵥ ((quadBarJ p x)⁻¹ *ᵥ ζ.ofLp)) * (ξ ⬝ᵥ (quadBarJ p x *ᵥ ξ)) := by
      have hdot_eq : ζ.ofLp ⬝ᵥ ξ =
          ∑ i : Fin d, (ζ.ofLp i / Real.sqrt (1 + b * hessianDiagPi p x i)) *
            (Real.sqrt (1 + b * hessianDiagPi p x i) * ξ i) := by
        rw [dotProduct]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hsq : Real.sqrt (1 + b * hessianDiagPi p x i) ≠ 0 :=
          (Real.sqrt_pos.2 (hdiag_pos i)).ne'
        field_simp [hsq]
      have h1 : ∑ i : Fin d, (ζ.ofLp i / Real.sqrt (1 + b * hessianDiagPi p x i)) ^ 2 =
          ζ.ofLp ⬝ᵥ ((quadBarJ p x)⁻¹ *ᵥ ζ.ofLp) := by
        rw [quadBarJ_inv_quadForm hp hx0 hx ζ]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [div_pow, Real.sq_sqrt (hdiag_pos i).le]
      have h2 : ∑ i : Fin d, (Real.sqrt (1 + b * hessianDiagPi p x i) * ξ i) ^ 2 =
          ξ ⬝ᵥ (quadBarJ p x *ᵥ ξ) := by
        rw [quadBarJ_eq_diagonal, dotProduct]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Matrix.mulVec_diagonal, mul_pow, Real.sq_sqrt (hdiag_pos i).le]; ring
      rw [hdot_eq, ← h1, ← h2]
      exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
    have hnn_lhs : 0 ≤ ζ.ofLp ⬝ᵥ ξ := (quadHessianF2_inv_bounds hp hx0 hx ζ).1
    have hle_jbar : ζ.ofLp ⬝ᵥ ξ ≤ ζ.ofLp ⬝ᵥ ((quadBarJ p x)⁻¹ *ᵥ ζ.ofLp) := by
      rcases eq_or_lt_of_le hnn_lhs with h0 | hpos_l
      · rw [← h0, quadBarJ_inv_quadForm hp hx0 hx ζ]
        exact Finset.sum_nonneg fun i _ ↦ div_nonneg (sq_nonneg _) (hdiag_pos i).le
      · have hle_prod : (ζ.ofLp ⬝ᵥ ξ) ^ 2 ≤
            (ζ.ofLp ⬝ᵥ ((quadBarJ p x)⁻¹ *ᵥ ζ.ofLp)) * (ζ.ofLp ⬝ᵥ ξ) :=
          hcs.trans (mul_le_mul_of_nonneg_left (hloew.trans_eq (by rw [hJξ, dotProduct_comm]))
            (by rw [quadBarJ_inv_quadForm hp hx0 hx ζ]
                exact Finset.sum_nonneg fun i _ ↦ div_nonneg (sq_nonneg _) (hdiag_pos i).le))
        rw [sq] at hle_prod
        exact le_of_mul_le_mul_right hle_prod hpos_l
    nlinarith [mul_nonneg hη_pos.le (sq_nonneg (supportFun p ζ))]
  · push Not at hcmp
    have hb_pos : 0 < b := lt_trans (inv_pos.2 hη_pos) hcmp
    set c := b - η⁻¹
    have hc_pos : 0 < c := sub_pos.2 hcmp
    have hc_le : c ≤ b := by linarith [inv_pos.2 hη_pos]
    set w_vec := (quadBarJ p x)⁻¹ *ᵥ ζ.ofLp
    set v_bar := (quadBarJ p x)⁻¹ *ᵥ v
    have hvv_le : v ⬝ᵥ v_bar ≤ 1 / b := by
      have hv_sum : v ⬝ᵥ v_bar = ∑ i : Fin d, v i ^ 2 / (1 + b * hessianDiagPi p x i) := by
        rw [dotProduct]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp [v_bar]
        rw [quadBarJ_inv_eq_diagonal hp hx0 hx, Matrix.mulVec_diagonal, div_eq_mul_inv]; ring
      have hcoord : ∀ i : Fin d,
          v i ^ 2 / (1 + b * hessianDiagPi p x i) ≤ |x.ofLp i / primalNorm p x| ^ p / b := by
        intro i
        rcases eq_or_ne (x.ofLp i) 0 with hi0 | hinz
        · have hv0 : v i = 0 := by
            simp [v, primalNormGrad_apply, Convex.lpVecNormGrad_apply, hi0]
          rw [hv0, sq, mul_zero, zero_div]
          exact div_nonneg (Real.rpow_nonneg (abs_nonneg _) _) hb_pos.le
        · have hupi : 0 < |x.ofLp i / primalNorm p x| := abs_pos.2 (div_ne_zero hinz hρ_pos.ne')
          have hvi_sq : v i ^ 2 = |x.ofLp i / primalNorm p x| ^ p * hessianDiagPi p x i := by
            have hvi_abs : |v i| = |x.ofLp i / primalNorm p x| ^ (p - 1) := by
              rw [show v i = (primalNormGrad p x).ofLp i from rfl, primalNormGrad_apply,
                WithLp.ofLp_toLp, Convex.lpVecNormGrad_apply, Convex.lpPowerDeriv_eq_sign_mul,
                ← primalNorm_apply, abs_div, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hρ_pos _)]
              have hsr : |Real.sign (x.ofLp i)| = 1 := by
                rcases lt_or_gt_of_ne hinz with h | h <;>
                  simp [Real.sign_of_neg, Real.sign_of_pos, h]
              rw [hsr, one_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), abs_div,
                abs_of_pos hρ_pos, Real.div_rpow (abs_nonneg _) hρ_pos.le]
            rw [← sq_abs (v i), hvi_abs, ← Real.rpow_natCast _ 2, Nat.cast_ofNat,
              ← Real.rpow_mul (abs_nonneg _), hessianDiagPi_apply, ← Real.rpow_add hupi]
            congr 1; ring
          have hpi_pos : 0 < hessianDiagPi p x i := by
            rw [hessianDiagPi_apply]; exact Real.rpow_pos_of_pos hupi _
          rw [hvi_sq]
          calc |x.ofLp i / primalNorm p x| ^ p * hessianDiagPi p x i /
                  (1 + b * hessianDiagPi p x i)
              ≤ |x.ofLp i / primalNorm p x| ^ p * hessianDiagPi p x i /
                  (b * hessianDiagPi p x i) := by
                gcongr; linarith
            _ = |x.ofLp i / primalNorm p x| ^ p / b := by
                field_simp [hb_pos.ne', hpi_pos.ne']
      have hsum_u : ∑ i : Fin d, |x.ofLp i / primalNorm p x| ^ p = 1 := by
        have h1 : ∀ i : Fin d, |x.ofLp i / primalNorm p x| ^ p =
            |x.ofLp i| ^ p / primalNorm p x ^ p := fun i ↦ by
          rw [abs_div, abs_of_pos hρ_pos, Real.div_rpow (abs_nonneg _) hρ_pos.le]
        simp_rw [h1, ← Finset.sum_div]
        rw [← Convex.lpVecNorm_rpow hp0.ne' x.ofLp, ← primalNorm_apply,
          div_self (Real.rpow_pos_of_pos hρ_pos p).ne']
      calc v ⬝ᵥ v_bar = ∑ i : Fin d, v i ^ 2 / (1 + b * hessianDiagPi p x i) := hv_sum
        _ ≤ ∑ i : Fin d, |x.ofLp i / primalNorm p x| ^ p / b :=
            Finset.sum_le_sum fun i _ ↦ hcoord i
        _ = 1 / b := by rw [← Finset.sum_div, hsum_u]
    set den := 1 - c * (v ⬝ᵥ v_bar)
    have hden_ge : η⁻¹ / b ≤ den := by
      have hc_eq : 1 - c * (1 / b) = η⁻¹ / b := by
        dsimp [c]; field_simp [hb_pos.ne', hη_pos.ne']; ring
      nlinarith [mul_le_mul_of_nonneg_left hvv_le hc_pos.le]
    have hden_pos : 0 < den := lt_of_lt_of_le (div_pos (inv_pos.2 hη_pos) hb_pos) hden_ge
    set α := (c * (v ⬝ᵥ w_vec)) / den
    set ξ := w_vec + α • v_bar
    have hJξ : quadHessianF2 p x *ᵥ ξ = ζ.ofLp := by
      have hJ_sub : quadHessianF2 p x = quadBarJ p x - c • Matrix.vecMulVec v v := by
        rw [quadHessianF2_def]; dsimp [c, b, η, v]; ext i j; simp; ring
      have hJbar_w : quadBarJ p x *ᵥ w_vec = ζ.ofLp := by
        dsimp [w_vec]
        rw [quadBarJ_inv_eq_diagonal hp hx0 hx, quadBarJ_eq_diagonal, Matrix.mulVec_mulVec,
          Matrix.diagonal_mul_diagonal]
        ext i; simp only [Matrix.mulVec_diagonal]; rw [mul_inv_cancel₀ (hdiag_pos i).ne', one_mul]
      have hJbar_v : quadBarJ p x *ᵥ v_bar = v := by
        dsimp [v_bar]
        rw [quadBarJ_inv_eq_diagonal hp hx0 hx, quadBarJ_eq_diagonal, Matrix.mulVec_mulVec,
          Matrix.diagonal_mul_diagonal]
        ext i; simp only [Matrix.mulVec_diagonal]; rw [mul_inv_cancel₀ (hdiag_pos i).ne', one_mul]
      have hvv_mul : ∀ z : Fin d → ℝ, Matrix.vecMulVec v v *ᵥ z = (v ⬝ᵥ z) • v := fun z ↦ by
        ext i; simp [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Finset.mul_sum, mul_comm,
          mul_left_comm]
      have hdot_ξ : v ⬝ᵥ ξ = v ⬝ᵥ w_vec + α * (v ⬝ᵥ v_bar) := by
        dsimp [ξ]; rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
      rw [hJ_sub, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.mulVec_add, Matrix.mulVec_smul,
        hJbar_w, hJbar_v, hvv_mul, hdot_ξ, smul_smul]
      have hcancel : α - c * (v ⬝ᵥ w_vec + α * (v ⬝ᵥ v_bar)) = 0 := by
        have h1 : α * den = c * (v ⬝ᵥ w_vec) := div_mul_cancel₀ _ hden_pos.ne'
        dsimp [den] at h1
        linarith
      ext i
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination (v i) * hcancel
    have hξ_eq : (quadHessianF2 p x)⁻¹ *ᵥ ζ.ofLp = ξ := by
      rw [← hJξ, quadHessianF2_inv_mul_mulVec hp hx0 hx ξ]
    have hsym_dot : ζ.ofLp ⬝ᵥ v_bar = v ⬝ᵥ w_vec := by
      simp only [v_bar, w_vec, quadBarJ_inv_eq_diagonal hp hx0 hx, dotProduct,
        Matrix.mulVec_diagonal]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    have hsplit : ζ.ofLp ⬝ᵥ ((quadHessianF2 p x)⁻¹ *ᵥ ζ.ofLp) =
        ζ.ofLp ⬝ᵥ w_vec + c * (v ⬝ᵥ w_vec) ^ 2 / den := by
      rw [hξ_eq, show ξ = w_vec + α • v_bar from rfl, dotProduct_add, dotProduct_smul,
        smul_eq_mul, hsym_dot]
      dsimp [α]; ring
    have hrem_le : c * (v ⬝ᵥ w_vec) ^ 2 / den ≤ η * (b * (v ⬝ᵥ w_vec)) ^ 2 := by
      have h1 : c * (v ⬝ᵥ w_vec) ^ 2 / den ≤ b * (v ⬝ᵥ w_vec) ^ 2 / den :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc_le (sq_nonneg _)) hden_pos.le
      have h2 : b * (v ⬝ᵥ w_vec) ^ 2 / den ≤ b * (v ⬝ᵥ w_vec) ^ 2 / (η⁻¹ / b) :=
        div_le_div_of_nonneg_left (mul_nonneg hb_pos.le (sq_nonneg _))
          (div_pos (inv_pos.2 hη_pos) hb_pos) hden_ge
      refine (h1.trans h2).trans_eq ?_
      field_simp [hb_pos.ne', hη_pos.ne']
    have hhold : |b * (v ⬝ᵥ w_vec)| ≤ supportFun p ζ := by
      have htri : |b * (v ⬝ᵥ w_vec)| ≤
          ∑ i : Fin d, |x.ofLp i / primalNorm p x| * |ζ.ofLp i| := by
        rw [abs_mul, abs_of_pos hb_pos, dotProduct]
        refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hb_pos.le).trans ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [abs_mul]
        have hwi : w_vec i = ζ.ofLp i / (1 + b * hessianDiagPi p x i) := by
          dsimp [w_vec]
          rw [quadBarJ_inv_eq_diagonal hp hx0 hx, Matrix.mulVec_diagonal, div_eq_mul_inv, mul_comm]
        rw [hwi, abs_div, abs_of_pos (hdiag_pos i)]
        have hcoeff : b * |v i| / (1 + b * hessianDiagPi p x i) ≤ |x.ofLp i / primalNorm p x| := by
          rcases eq_or_ne (x.ofLp i) 0 with hi0 | hinz
          · have hv0 : v i = 0 := by
              simp [v, primalNormGrad_apply, Convex.lpVecNormGrad_apply, hi0]
            rw [hv0, abs_zero, mul_zero, zero_div]; exact abs_nonneg _
          · have hupi : 0 < |x.ofLp i / primalNorm p x| := abs_pos.2 (div_ne_zero hinz hρ_pos.ne')
            have hvi_abs : |v i| = |x.ofLp i / primalNorm p x| * hessianDiagPi p x i := by
              have h1 : |v i| = |x.ofLp i / primalNorm p x| ^ (p - 1) := by
                rw [show v i = (primalNormGrad p x).ofLp i from rfl, primalNormGrad_apply,
                  WithLp.ofLp_toLp, Convex.lpVecNormGrad_apply, Convex.lpPowerDeriv_eq_sign_mul,
                  ← primalNorm_apply, abs_div, abs_mul,
                  abs_of_pos (Real.rpow_pos_of_pos hρ_pos _)]
                have hsr : |Real.sign (x.ofLp i)| = 1 := by
                  rcases lt_or_gt_of_ne hinz with h | h <;>
                    simp [Real.sign_of_neg, Real.sign_of_pos, h]
                rw [hsr, one_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), abs_div,
                  abs_of_pos hρ_pos, Real.div_rpow (abs_nonneg _) hρ_pos.le]
              calc |v i| = |x.ofLp i / primalNorm p x| ^ (p - 1) := h1
                _ = |x.ofLp i / primalNorm p x| ^ (1 + (p - 2)) := by congr 1; ring
                _ = |x.ofLp i / primalNorm p x| ^ (1 : ℝ) *
                      |x.ofLp i / primalNorm p x| ^ (p - 2) := Real.rpow_add hupi 1 (p - 2)
                _ = |x.ofLp i / primalNorm p x| * hessianDiagPi p x i := by
                    rw [Real.rpow_one, hessianDiagPi_apply]
            rw [hvi_abs]
            have hpi_nn : 0 ≤ hessianDiagPi p x i := by
              rw [hessianDiagPi_apply]; exact Real.rpow_nonneg (abs_nonneg _) _
            calc b * (|x.ofLp i / primalNorm p x| * hessianDiagPi p x i) /
                    (1 + b * hessianDiagPi p x i)
                = |x.ofLp i / primalNorm p x| *
                    (b * hessianDiagPi p x i / (1 + b * hessianDiagPi p x i)) := by ring
              _ ≤ |x.ofLp i / primalNorm p x| * 1 := by
                  gcongr; rw [div_le_one (hdiag_pos i)]; linarith
              _ = |x.ofLp i / primalNorm p x| := mul_one _
        calc b * (|v i| * (|ζ.ofLp i| / (1 + b * hessianDiagPi p x i)))
            = (b * |v i| / (1 + b * hessianDiagPi p x i)) * |ζ.ofLp i| := by ring
          _ ≤ |x.ofLp i / primalNorm p x| * |ζ.ofLp i| :=
              mul_le_mul_of_nonneg_right hcoeff (abs_nonneg _)
      refine htri.trans ?_
      have hhold_vec := Convex.sum_mul_le_lpVecNorm_mul_lpVecNorm (dualExp_holderConjugate hp1).symm
        (fun i ↦ |x.ofLp i / primalNorm p x|) (fun i ↦ |ζ.ofLp i|)
      have hleft : Convex.lpVecNorm p (fun i ↦ |x.ofLp i / primalNorm p x|) = 1 := by
        rw [Convex.lpVecNorm_apply]
        have hsum_u : ∑ i : Fin d, |x.ofLp i / primalNorm p x| ^ p = 1 := by
          have h1 : ∀ i : Fin d, |x.ofLp i / primalNorm p x| ^ p =
              |x.ofLp i| ^ p / primalNorm p x ^ p := fun i ↦ by
            rw [abs_div, abs_of_pos hρ_pos, Real.div_rpow (abs_nonneg _) hρ_pos.le]
          simp_rw [h1, ← Finset.sum_div]
          rw [← Convex.lpVecNorm_rpow hp0.ne' x.ofLp, ← primalNorm_apply,
            div_self (Real.rpow_pos_of_pos hρ_pos p).ne']
        simp only [abs_abs]
        rw [hsum_u, Real.one_rpow]
      have hright : Convex.lpVecNorm (dualExp p) (fun i ↦ |ζ.ofLp i|) = supportFun p ζ := by
        rw [supportFun_apply, Convex.lpVecNorm_apply, Convex.lpVecNorm_apply]
        congr 1; refine Finset.sum_congr rfl fun i _ ↦ by simp
      rw [hleft, hright, one_mul] at hhold_vec
      exact hhold_vec
    have hsq_le : (b * (v ⬝ᵥ w_vec)) ^ 2 ≤ supportFun p ζ ^ 2 := by
      rw [← sq_abs (b * (v ⬝ᵥ w_vec))]
      exact pow_le_pow_left₀ (abs_nonneg _) hhold 2
    have hrem2 := mul_le_mul_of_nonneg_left hsq_le hη_pos.le
    linarith

end DiagonalComparison

/-! ### 3. Sharp Stability Constant `barKappa p`, Theorem `thm:quadratic-log`, and Asymptotics -/

section SharpQuadraticStability

/-- Boundary cutoff inequality: `0 < etaBar p < 1 / 2` for `2 ≤ p`. -/
theorem etaBar_bounds {p : ℝ} (hp : 2 ≤ p) : 0 < etaBar p ∧ etaBar p < 1 / 2 := by
  have hp_pos : 0 < p := by linarith
  have hlog_pos : 0 < Real.log p := Real.log_pos (by linarith)
  refine ⟨by rw [etaBar_apply]; exact div_pos hlog_pos hp_pos, ?_⟩
  have hle : Real.log (p / Real.exp 1) ≤ p / Real.exp 1 - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hp_pos (Real.exp_pos 1))
  rw [Real.log_div hp_pos.ne' (Real.exp_pos 1).ne', Real.log_exp] at hle
  have h1 : etaBar p ≤ (Real.exp 1)⁻¹ := by
    rw [etaBar_apply, div_le_iff₀ hp_pos, inv_mul_eq_div]
    linarith
  have hexp2 : (2 : ℝ) < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  exact lt_of_le_of_lt h1 ((inv_lt_iff_one_lt_mul₀ (Real.exp_pos 1)).2 (by linarith))

/-- Positivity of `Mp p` for `2 ≤ p`. -/
theorem Mp_pos {p : ℝ} (hp : 2 ≤ p) : 0 < Mp p := by
  obtain ⟨hr1, hr2⟩ := one_lt_dualExp_le_two hp
  have htp_pos : 0 < tThresh p := by
    rw [tThresh_apply]; exact lt_min (by norm_num) (div_pos zero_lt_two (by linarith))
  have htp_le : tThresh p ≤ 1 / 2 := by rw [tThresh_apply]; exact min_le_left _ _
  have htp_lt : tThresh p < 1 := lt_of_le_of_lt htp_le (by norm_num)
  have hbr_ge : ((dualExp p - 1) / 2) * (1 - tThresh p) ^ 2 ≤
      Convex.lpPowerBregman (dualExp p) 1 (tThresh p) := by
    have h := lpPowerBregman_ge_varsigma_mul_sq hr1 hr2 (v := tThresh p) (w := 1)
      (by rw [abs_of_pos htp_pos]; exact htp_lt.le) (by norm_num)
    exact h.2.trans h.1
  have hbr_pos : 0 < Convex.lpPowerBregman (dualExp p) 1 (tThresh p) :=
    lt_of_lt_of_le (mul_pos (div_pos (sub_pos.2 hr1) zero_lt_two)
      (pow_pos (sub_pos.2 htp_lt) 2)) hbr_ge
  have h1_pos : 0 < (1 - tThresh p) ^ 2 / Convex.lpPowerBregman (dualExp p) 1 (tThresh p) :=
    div_pos (pow_pos (sub_pos.2 htp_lt) 2) hbr_pos
  rw [Mp_def]
  exact lt_of_lt_of_le h1_pos (le_max_left _ _)

/-- Sharp constant bounds: `1 ≤ barKappa p` and `barKappa p < p` for `2 ≤ p`. -/
theorem one_le_barKappa_lt {p : ℝ} (hp : 2 ≤ p) : 1 ≤ barKappa p ∧ barKappa p < p := by
  obtain ⟨hη0, hη1⟩ := etaBar_bounds hp
  have hMp := Mp_pos hp
  have hbd_ge : (1 : ℝ) ≤ (1 / 2) * max (etaBar p)⁻¹ (9 + Mp p / (1 - etaBar p)) := by
    have h9 : (9 : ℝ) ≤ max (etaBar p)⁻¹ (9 + Mp p / (1 - etaBar p)) :=
      le_trans (le_add_of_nonneg_right (div_nonneg hMp.le (by linarith))) (le_max_right _ _)
    linarith
  have htk := tildeKappa_bounds hp
  refine ⟨?_, ?_⟩
  · rw [barKappa_def]; exact le_min htk.1 hbd_ge
  · rw [barKappa_def]; exact lt_of_le_of_lt (min_le_left _ _) htk.2.1

/-- Sharp interior curvature bound: for `2 ≤ p`, nonzero `x ∈ interior (lpBall d p)`, and
`supportFun p w = 1`, `wᵀ J(x)⁻¹ w ≤ 2 * barKappa p * (η + ρ * ω)`. -/
theorem quadHessianF2_inv_bar_le {d : ℕ} {p : ℝ} (hp : 2 ≤ p)
    {x w : EuclideanSpace ℝ (Fin d)} (hx0 : x ≠ 0) (hx : x ∈ interior (lpBall d p))
    (hw : supportFun p w = 1) :
    w.ofLp ⬝ᵥ ((quadHessianF2 p x)⁻¹ *ᵥ w.ofLp) ≤
      2 * barKappa p * ((1 - primalNorm p x) +
        primalNorm p x * (1 - ⟪(primalNorm p x)⁻¹ • x, w⟫_ℝ)) := by
  have hp1 : 1 < p := by linarith
  have hp0 : 0 < p := zero_lt_one.trans hp1
  obtain ⟨hr1, hr2⟩ := one_lt_dualExp_le_two hp
  set ρ := primalNorm p x
  set η := 1 - ρ
  set u := ρ⁻¹ • x
  set v := primalNormGrad p x
  set ω := 1 - ⟪u, w⟫_ℝ
  have hρ_pos : 0 < ρ := by
    dsimp [ρ]; rw [primalNorm_apply]
    exact (Convex.lpVecNorm_pos_iff hp0 x.ofLp).2 fun h ↦ hx0 (WithLp.ofLp_injective 2 h)
  have hρ_lt1 : ρ < 1 := (mem_interior_lpBall_iff hp0).1 hx
  have hη_pos : 0 < η := sub_pos.2 hρ_lt1
  have hv1 : supportFun p v = 1 := supportFun_primalNormGrad_eq_one hp1 hx0
  have hfu : ftlSelect p v = u := ftlSelect_primalNormGrad hp1 hx0
  have hω_eq : supportBregman p w v = ω := by rw [supportBregman_apply, hw, hfu]
  have hω_nn : 0 ≤ ω := by rw [← hω_eq]; exact supportBregman_nonneg hp1 w v
  have hη_plus_nn : 0 ≤ η + ρ * ω := by positivity
  have hunif := quadHessianF2_inv_uniform_le hp hx0 hx hw
  have hbd_regime :
      w.ofLp ⬝ᵥ ((quadHessianF2 p x)⁻¹ *ᵥ w.ofLp) ≤
        max (etaBar p)⁻¹ (9 + Mp p / (1 - etaBar p)) * (η + ρ * ω) := by
    by_cases hη_cmp : etaBar p ≤ η
    · have hw_sq : w.ofLp ⬝ᵥ ((quadHessianF2 p x)⁻¹ *ᵥ w.ofLp) ≤ 1 := by
        calc w.ofLp ⬝ᵥ ((quadHessianF2 p x)⁻¹ *ᵥ w.ofLp)
            ≤ ‖w‖ ^ 2 := (quadHessianF2_inv_bounds hp hx0 hx w).2.1
          _ ≤ supportFun p w ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_le_supportFun hp w) 2
          _ = 1 := by rw [hw, one_pow]
      have h1_le : (1 : ℝ) ≤ (etaBar p)⁻¹ * (η + ρ * ω) := by
        have hηb_pos := (etaBar_bounds hp).1
        rw [inv_mul_eq_div, one_le_div hηb_pos]
        linarith [mul_nonneg hρ_pos.le hω_nn]
      exact (hw_sq.trans h1_le).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hη_plus_nn)
    · push Not at hη_cmp
      have hη_lt := hη_cmp.le
      have hρ_ge : 1 - etaBar p ≤ ρ := by dsimp [η] at hη_lt; linarith
      have hρ_min_pos : 0 < 1 - etaBar p := by linarith [(etaBar_bounds hp).2]
      have hb_nn : 0 ≤ hessianWeightB p x := hessianWeightB_nonneg hp1.le hx0 hx
      have hb_ge : (p - 1) * Real.log (1 / etaBar p) ≤ hessianWeightB p x := by
        rw [hessianWeightB_apply]
        have hlog_ge : Real.log (1 / etaBar p) ≤ Real.log (1 / η) :=
          Real.log_le_log (div_pos one_pos (etaBar_bounds hp).1)
            (div_le_div_of_nonneg_left zero_le_one hη_pos hη_lt)
        have hlog_nn : 0 ≤ Real.log (1 / etaBar p) := by
          rw [one_div, Real.log_inv, neg_nonneg]
          exact Real.log_nonpos (etaBar_bounds hp).1.le (by linarith [(etaBar_bounds hp).2])
        calc (p - 1) * Real.log (1 / etaBar p)
            ≤ (p - 1) * Real.log (1 / η) / 1 := by
              rw [div_one]; exact mul_le_mul_of_nonneg_left hlog_ge (by linarith)
          _ ≤ (p - 1) * Real.log (1 / η) / ρ :=
              div_le_div_of_nonneg_left (mul_nonneg (by linarith) (hlog_nn.trans hlog_ge))
                hρ_pos hρ_lt1.le
      have hJbar_diag : (w - v).ofLp ⬝ᵥ ((quadBarJ p x)⁻¹ *ᵥ (w - v).ofLp) ≤ Mp p * ω := by
        rw [quadBarJ_inv_quadForm hp hx0 hx (w - v)]
        have htp_pos : 0 < tThresh p := by
          rw [tThresh_apply]; exact lt_min (by norm_num) (div_pos zero_lt_two (by linarith))
        have htp_lt : tThresh p < 1 := by
          have : tThresh p ≤ 1 / 2 := by rw [tThresh_apply]; exact min_le_left _ _
          linarith
        have hPi_eq : ∀ i : Fin d, hessianDiagPi p x i = |v.ofLp i| ^ (2 - dualExp p) := by
          intro i
          have hr_exp : (p - 2) = (p - 1) * (2 - dualExp p) := by
            rw [dualExp_apply]; field_simp [show p - 1 ≠ 0 by linarith]; ring
          have hvi_abs : |v.ofLp i| = |x.ofLp i / ρ| ^ (p - 1) := by
            rw [show v = primalNormGrad p x from rfl, primalNormGrad_apply, WithLp.ofLp_toLp,
              Convex.lpVecNormGrad_apply, Convex.lpPowerDeriv_eq_sign_mul, ← primalNorm_apply,
              abs_div, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hρ_pos _)]
            rcases eq_or_ne (x.ofLp i) 0 with hi0 | hinz
            · simp [hi0, show p - 1 ≠ 0 by linarith]
            · have hsr : |Real.sign (x.ofLp i)| = 1 := by
                rcases lt_or_gt_of_ne hinz with h | h <;>
                  simp [Real.sign_of_neg, Real.sign_of_pos, h]
              rw [hsr, one_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), abs_div,
                abs_of_pos hρ_pos, Real.div_rpow (abs_nonneg _) hρ_pos.le]
          rw [hessianDiagPi_apply, hvi_abs, ← Real.rpow_mul (abs_nonneg _), ← hr_exp]
        have hω_sum : ω = ∑ i : Fin d, Convex.lpPowerBregman (dualExp p) (w.ofLp i) (v.ofLp i) := by
          rw [← hω_eq, supportBregman_apply, hw]
          have hr_pos : 0 < dualExp p := (zero_lt_one.trans hr1)
          have hs1 : ∑ i : Fin d, Convex.lpPower (dualExp p) (w.ofLp i) = (dualExp p)⁻¹ := by
            have hpow : ∑ i : Fin d, |w.ofLp i| ^ dualExp p = 1 := by
              have h1 := Convex.lpVecNorm_rpow hr_pos.ne' w.ofLp
              rw [← supportFun_apply, hw, Real.one_rpow] at h1
              exact h1.symm
            calc ∑ i : Fin d, Convex.lpPower (dualExp p) (w.ofLp i)
                = (∑ i : Fin d, |w.ofLp i| ^ dualExp p) / dualExp p := by
                  rw [Finset.sum_div]
                  refine Finset.sum_congr rfl fun i _ ↦ ?_
                  rw [Convex.lpPower_apply]
              _ = (dualExp p)⁻¹ := by rw [hpow, one_div]
          have hs2 : ∑ i : Fin d, Convex.lpPower (dualExp p) (v.ofLp i) = (dualExp p)⁻¹ := by
            have hpow : ∑ i : Fin d, |v.ofLp i| ^ dualExp p = 1 := by
              have h1 := Convex.lpVecNorm_rpow hr_pos.ne' v.ofLp
              rw [← supportFun_apply, hv1, Real.one_rpow] at h1
              exact h1.symm
            calc ∑ i : Fin d, Convex.lpPower (dualExp p) (v.ofLp i)
                = (∑ i : Fin d, |v.ofLp i| ^ dualExp p) / dualExp p := by
                  rw [Finset.sum_div]
                  refine Finset.sum_congr rfl fun i _ ↦ ?_
                  rw [Convex.lpPower_apply]
              _ = (dualExp p)⁻¹ := by rw [hpow, one_div]
          have hv_norm_eq : Convex.lpVecNorm (dualExp p) v.ofLp = 1 := by
            rw [← supportFun_apply, hv1]
          have hinner_v : ⟪ftlSelect p v, w⟫_ℝ =
              ∑ i : Fin d, Convex.lpPowerDeriv (dualExp p) (v.ofLp i) * w.ofLp i := by
            rw [PiLp.inner_apply]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [RCLike.inner_apply, conj_trivial, ftlSelect_apply]
            change w.ofLp i * Convex.lpVecNormGrad (dualExp p) v.ofLp i = _
            rw [Convex.lpVecNormGrad_apply, hv_norm_eq, Real.one_rpow, div_one, mul_comm]
          have hinner_self_v : ∑ i : Fin d,
              Convex.lpPowerDeriv (dualExp p) (v.ofLp i) * v.ofLp i = 1 := by
            have := Convex.inner_lpVecNormGrad_self hr_pos v.ofLp
            rw [hv_norm_eq] at this
            simpa [Convex.lpVecNormGrad_apply, hv_norm_eq, mul_comm] using this
          have hcomb : ∀ i : Fin d,
              Convex.lpPowerBregman (dualExp p) (w.ofLp i) (v.ofLp i) =
                Convex.lpPower (dualExp p) (w.ofLp i) - Convex.lpPower (dualExp p) (v.ofLp i) -
                  Convex.lpPowerDeriv (dualExp p) (v.ofLp i) * w.ofLp i +
                  Convex.lpPowerDeriv (dualExp p) (v.ofLp i) * v.ofLp i := fun i ↦ by
            rw [Convex.lpPowerBregman_apply]; ring
          simp_rw [hcomb, Finset.sum_add_distrib, Finset.sum_sub_distrib, hinner_self_v]
          rw [hs1, hs2, sub_self, zero_sub, ← hinner_v]
          ring
        have hw_abs : ∀ i : Fin d, |w.ofLp i| ≤ 1 := fun i ↦ by
          have := Convex.abs_le_lpVecNorm (zero_lt_one.trans hr1) w.ofLp i
          rwa [← supportFun_apply, hw] at this
        have hv_abs : ∀ i : Fin d, |v.ofLp i| ≤ 1 := fun i ↦ by
          have := Convex.abs_le_lpVecNorm (zero_lt_one.trans hr1) v.ofLp i
          rwa [← supportFun_apply, hv1] at this
        have hterm : ∀ i : Fin d,
            (w - v).ofLp i ^ 2 / (1 + hessianWeightB p x * hessianDiagPi p x i) ≤
              Mp p * Convex.lpPowerBregman (dualExp p) (w.ofLp i) (v.ofLp i) := fun i ↦ by
          rw [hPi_eq i, PiLp.sub_apply]
          have hws := weighted_scalar hr1 hr2 (hv_abs i) (hw_abs i) hb_nn htp_pos htp_lt
          have hMp_ge : max (varsigma (dualExp p) (tThresh p))⁻¹
              (2 / ((dualExp p - 1) * (1 + hessianWeightB p x * tThresh p ^ (2 - dualExp p)))) ≤
              Mp p := by
            rw [Mp_def]
            refine max_le (le_max_of_le_left ?_) (le_max_of_le_right ?_)
            · simp only [varsigma_apply, htp_lt, ↓reduceIte, inv_div, le_rfl]
            · have hnu : dualExp p - 1 = 1 / (p - 1) := by
                rw [dualExp_apply]; field_simp [show p - 1 ≠ 0 by linarith]; ring
              rw [hnu]
              refine div_le_div_of_nonneg_left zero_le_two ?_ ?_
              · refine mul_pos (div_pos one_pos (by linarith)) ?_
                have : 0 ≤ (p - 1) * Real.log (1 / etaBar p) * tThresh p ^ (2 - dualExp p) := by
                  refine mul_nonneg (mul_nonneg (by linarith) ?_) (Real.rpow_nonneg htp_pos.le _)
                  rw [one_div, Real.log_inv, neg_nonneg]
                  exact Real.log_nonpos (etaBar_bounds hp).1.le
                    (by linarith [(etaBar_bounds hp).2])
                linarith
              · exact mul_le_mul_of_nonneg_left
                  (add_le_add le_rfl (mul_le_mul_of_nonneg_right hb_ge
                    (Real.rpow_nonneg htp_pos.le _))) (div_nonneg one_pos.le (by linarith))
          have hbr_nn : 0 ≤ Convex.lpPowerBregman (dualExp p) (w.ofLp i) (v.ofLp i) := by
            have := lpPowerBregman_ge_varsigma_mul_sq hr1 hr2 (hv_abs i) (hw_abs i)
            exact (mul_nonneg (div_nonneg (sub_nonneg.2 hr1.le) zero_le_two) (sq_nonneg _)).trans
              (this.2.trans this.1)
          exact hws.trans (mul_le_mul_of_nonneg_right hMp_ge hbr_nn)
        calc ∑ i : Fin d, (w - v).ofLp i ^ 2 / (1 + hessianWeightB p x * hessianDiagPi p x i)
            ≤ ∑ i : Fin d, Mp p * Convex.lpPowerBregman (dualExp p) (w.ofLp i) (v.ofLp i) :=
              Finset.sum_le_sum fun i _ ↦ hterm i
          _ = Mp p * ω := by rw [← Finset.mul_sum, ← hω_sum]
      have hJ_wv := diagonal_comparison hp hx0 hx (w - v)
      have hhwv : supportFun p (w - v) ≤ 2 := by
        calc supportFun p (w - v)
            ≤ supportFun p w + supportFun p (-v) := by
              simpa [sub_eq_add_neg] using supportFun_add_le hp1 w (-v)
          _ = 2 := by rw [supportFun_neg, hw, hv1]; norm_num
      have hJ_v := (quadHessianF2_inv_bounds hp hx0 hx v).2.2
      have hJ_w_nn := (quadHessianF2_inv_bounds hp hx0 hx w).1
      set M := (quadHessianF2 p x)⁻¹
      have hsym := quadHessianF2_inv_isSymm hp hx0 hx
      have hJ_wv_nn := (quadHessianF2_inv_bounds hp hx0 hx (w - v)).1
      have hJ_v_nn := (quadHessianF2_inv_bounds hp hx0 hx v).1
      have hMp_nn : 0 ≤ Mp p := (Mp_pos hp).le
      have htri_bd : w.ofLp ⬝ᵥ (M *ᵥ w.ofLp) ≤
          (Real.sqrt (Mp p * ω + 4 * η) + Real.sqrt η) ^ 2 := by
        have hcs_wv_v : ((w - v).ofLp ⬝ᵥ (M *ᵥ v.ofLp)) ^ 2 ≤
            ((w - v).ofLp ⬝ᵥ (M *ᵥ (w - v).ofLp)) * (v.ofLp ⬝ᵥ (M *ᵥ v.ofLp)) := by
          have hmin : ∀ t : ℝ, 0 ≤ (w - v).ofLp ⬝ᵥ (M *ᵥ (w - v).ofLp) +
              2 * t * ((w - v).ofLp ⬝ᵥ (M *ᵥ v.ofLp)) + t ^ 2 * (v.ofLp ⬝ᵥ (M *ᵥ v.ofLp)) := by
            intro t
            have hnn := (quadHessianF2_inv_bounds hp hx0 hx ((w - v) + t • v)).1
            have hsym_eq : v.ofLp ⬝ᵥ (M *ᵥ (w - v).ofLp) = (w - v).ofLp ⬝ᵥ (M *ᵥ v.ofLp) := by
              rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsym.eq]
            have hexp : ((w - v) + t • v).ofLp ⬝ᵥ (M *ᵥ ((w - v) + t • v).ofLp) =
                (w - v).ofLp ⬝ᵥ (M *ᵥ (w - v).ofLp) +
                  2 * t * ((w - v).ofLp ⬝ᵥ (M *ᵥ v.ofLp)) +
                  t ^ 2 * (v.ofLp ⬝ᵥ (M *ᵥ v.ofLp)) := by
              simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Matrix.mulVec_add, Matrix.mulVec_smul,
                dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul]
              rw [hsym_eq]; ring
            linarith
          by_cases hA : v.ofLp ⬝ᵥ (M *ᵥ v.ofLp) = 0
          · have hB0 : (w - v).ofLp ⬝ᵥ (M *ᵥ v.ofLp) = 0 := by
              by_contra hB
              have hmt := hmin (-((w - v).ofLp ⬝ᵥ (M *ᵥ (w - v).ofLp) + 1) /
                (2 * ((w - v).ofLp ⬝ᵥ (M *ᵥ v.ofLp))))
              rw [hA, mul_zero, add_zero] at hmt
              have halg : 2 * (-((w - v).ofLp ⬝ᵥ (M *ᵥ (w - v).ofLp) + 1) /
                  (2 * ((w - v).ofLp ⬝ᵥ (M *ᵥ v.ofLp)))) *
                  ((w - v).ofLp ⬝ᵥ (M *ᵥ v.ofLp)) =
                  -((w - v).ofLp ⬝ᵥ (M *ᵥ (w - v).ofLp) + 1) := by field_simp [hB]
              linarith
            rw [hA, hB0]; simp
          · have hA_pos : 0 < v.ofLp ⬝ᵥ (M *ᵥ v.ofLp) := lt_of_le_of_ne hJ_v_nn (Ne.symm hA)
            have hval := hmin (-((w - v).ofLp ⬝ᵥ (M *ᵥ v.ofLp)) / (v.ofLp ⬝ᵥ (M *ᵥ v.ofLp)))
            have hmul := mul_le_mul_of_nonneg_right hval hA_pos.le
            have halg : (((w - v).ofLp ⬝ᵥ (M *ᵥ (w - v).ofLp)) +
                2 * (-((w - v).ofLp ⬝ᵥ (M *ᵥ v.ofLp)) / (v.ofLp ⬝ᵥ (M *ᵥ v.ofLp))) *
                  ((w - v).ofLp ⬝ᵥ (M *ᵥ v.ofLp)) +
                (-((w - v).ofLp ⬝ᵥ (M *ᵥ v.ofLp)) / (v.ofLp ⬝ᵥ (M *ᵥ v.ofLp))) ^ 2 *
                  (v.ofLp ⬝ᵥ (M *ᵥ v.ofLp))) * (v.ofLp ⬝ᵥ (M *ᵥ v.ofLp)) =
                ((w - v).ofLp ⬝ᵥ (M *ᵥ (w - v).ofLp)) * (v.ofLp ⬝ᵥ (M *ᵥ v.ofLp)) -
                  ((w - v).ofLp ⬝ᵥ (M *ᵥ v.ofLp)) ^ 2 := by
              field_simp [hA_pos.ne']; ring
            linarith
        have hsplit_w : w.ofLp ⬝ᵥ (M *ᵥ w.ofLp) =
            (w - v).ofLp ⬝ᵥ (M *ᵥ (w - v).ofLp) + 2 * ((w - v).ofLp ⬝ᵥ (M *ᵥ v.ofLp)) +
              v.ofLp ⬝ᵥ (M *ᵥ v.ofLp) := by
          have hsym_eq : v.ofLp ⬝ᵥ (M *ᵥ (w - v).ofLp) = (w - v).ofLp ⬝ᵥ (M *ᵥ v.ofLp) := by
            rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsym.eq]
          have hw_eq : w.ofLp = (w - v).ofLp + v.ofLp := by ext i; simp
          rw [hw_eq, Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct]
          linarith
        have hcs_rt : (w - v).ofLp ⬝ᵥ (M *ᵥ v.ofLp) ≤
            Real.sqrt ((w - v).ofLp ⬝ᵥ (M *ᵥ (w - v).ofLp)) *
              Real.sqrt (v.ofLp ⬝ᵥ (M *ᵥ v.ofLp)) :=
          (le_abs_self _).trans (by
            rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul hJ_wv_nn]
            exact Real.sqrt_le_sqrt hcs_wv_v)
        have h1_le : (w - v).ofLp ⬝ᵥ (M *ᵥ (w - v).ofLp) ≤ Mp p * ω + 4 * η := by
          have hsq4 : supportFun p (w - v) ^ 2 ≤ 4 := by
            nlinarith [supportFun_nonneg p (w - v), hhwv]
          nlinarith [hJ_wv, hJbar_diag, mul_le_mul_of_nonneg_left hsq4 hη_pos.le]
        have hsum_sq : w.ofLp ⬝ᵥ (M *ᵥ w.ofLp) ≤
            (Real.sqrt (Mp p * ω + 4 * η) + Real.sqrt η) ^ 2 := by
          have hrt1 : Real.sqrt ((w - v).ofLp ⬝ᵥ (M *ᵥ (w - v).ofLp)) ≤
              Real.sqrt (Mp p * ω + 4 * η) := Real.sqrt_le_sqrt h1_le
          have hrt2 : Real.sqrt (v.ofLp ⬝ᵥ (M *ᵥ v.ofLp)) ≤ Real.sqrt η :=
            Real.sqrt_le_sqrt hJ_v
          rw [add_sq, Real.sq_sqrt (add_nonneg (mul_nonneg hMp_nn hω_nn) (by positivity)),
            Real.sq_sqrt hη_pos.le]
          nlinarith [mul_le_mul hrt1 hrt2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)]
        exact hsum_sq
      have hrt_bd : Real.sqrt (w.ofLp ⬝ᵥ (M *ᵥ w.ofLp)) ≤
          Real.sqrt (Mp p * ω) + 3 * Real.sqrt η := by
        have hsub_add : Real.sqrt (Mp p * ω + 4 * η) ≤ Real.sqrt (Mp p * ω) + 2 * Real.sqrt η := by
          rw [Real.sqrt_le_iff]
          refine ⟨by positivity, ?_⟩
          rw [add_sq, Real.sq_sqrt (mul_nonneg hMp_nn hω_nn),
            show (2 * Real.sqrt η) ^ 2 = 4 * η by rw [mul_pow, Real.sq_sqrt hη_pos.le]; ring]
          linarith [mul_nonneg (by positivity : 0 ≤ 2 * Real.sqrt (Mp p * ω))
            (by positivity : 0 ≤ 2 * Real.sqrt η)]
        calc Real.sqrt (w.ofLp ⬝ᵥ (M *ᵥ w.ofLp))
            ≤ Real.sqrt (Mp p * ω + 4 * η) + Real.sqrt η :=
              (Real.sqrt_le_sqrt htri_bd).trans_eq (Real.sqrt_sq (by positivity))
          _ ≤ (Real.sqrt (Mp p * ω) + 2 * Real.sqrt η) + Real.sqrt η :=
              add_le_add hsub_add le_rfl
          _ = Real.sqrt (Mp p * ω) + 3 * Real.sqrt η := by ring
      have hsq2 : w.ofLp ⬝ᵥ (M *ᵥ w.ofLp) ≤ (9 + Mp p / ρ) * (η + ρ * ω) := by
        have hcs_bd : (Real.sqrt (Mp p * ω) + 3 * Real.sqrt η) ^ 2 ≤
            (9 + Mp p / ρ) * (η + ρ * ω) := by
          have h2l : 2 * Real.sqrt (Mp p * ω) * (3 * Real.sqrt η) =
              6 * Real.sqrt (Mp p * ω * η) := by
            have := (Real.sqrt_mul (mul_nonneg hMp_nn hω_nn) η).symm
            calc 2 * Real.sqrt (Mp p * ω) * (3 * Real.sqrt η)
                = 6 * (Real.sqrt (Mp p * ω) * Real.sqrt η) := by ring
              _ = 6 * Real.sqrt (Mp p * ω * η) := by rw [this]
          have h2r : 6 * Real.sqrt (Mp p / ρ * η) * Real.sqrt (ρ * ω) =
              6 * Real.sqrt (Mp p * ω * η) := by
            rw [mul_assoc, ← Real.sqrt_mul (by positivity)]
            congr 2; field_simp [hρ_pos.ne']
          have hsq_eq : (9 + Mp p / ρ) * (η + ρ * ω) -
              (Real.sqrt (Mp p * ω) + 3 * Real.sqrt η) ^ 2 =
              (3 * Real.sqrt (ρ * ω) - Real.sqrt (Mp p / ρ * η)) ^ 2 := by
            rw [add_sq, sub_sq, Real.sq_sqrt (mul_nonneg hMp_nn hω_nn),
              show (3 * Real.sqrt η) ^ 2 = 9 * η by rw [mul_pow, Real.sq_sqrt hη_pos.le]; ring,
              show (3 * Real.sqrt (ρ * ω)) ^ 2 = 9 * (ρ * ω) by
                rw [mul_pow, Real.sq_sqrt (mul_nonneg hρ_pos.le hω_nn)]; ring,
              Real.sq_sqrt (by positivity), h2l,
              show 2 * (3 * Real.sqrt (ρ * ω)) * Real.sqrt (Mp p / ρ * η) =
                  6 * Real.sqrt (Mp p / ρ * η) * Real.sqrt (ρ * ω) by ring, h2r]
            have hr1 : (9 + Mp p / ρ) * (η + ρ * ω) =
                9 * η + Mp p * ω + (Mp p / ρ) * η + 9 * (ρ * ω) := by
              field_simp [hρ_pos.ne']; ring
            linarith
          linarith [sq_nonneg (3 * Real.sqrt (ρ * ω) - Real.sqrt (Mp p / ρ * η))]
        calc w.ofLp ⬝ᵥ (M *ᵥ w.ofLp)
            = Real.sqrt (w.ofLp ⬝ᵥ (M *ᵥ w.ofLp)) ^ 2 := (Real.sq_sqrt hJ_w_nn).symm
          _ ≤ (Real.sqrt (Mp p * ω) + 3 * Real.sqrt η) ^ 2 :=
              pow_le_pow_left₀ (Real.sqrt_nonneg _) hrt_bd 2
          _ ≤ (9 + Mp p / ρ) * (η + ρ * ω) := hcs_bd
      have h9_le : 9 + Mp p / ρ ≤ 9 + Mp p / (1 - etaBar p) := by
        gcongr
      calc w.ofLp ⬝ᵥ ((quadHessianF2 p x)⁻¹ *ᵥ w.ofLp)
          ≤ (9 + Mp p / ρ) * (η + ρ * ω) := hsq2
        _ ≤ (9 + Mp p / (1 - etaBar p)) * (η + ρ * ω) :=
            mul_le_mul_of_nonneg_right h9_le hη_plus_nn
        _ ≤ max (etaBar p)⁻¹ (9 + Mp p / (1 - etaBar p)) * (η + ρ * ω) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) hη_plus_nn
  have hmin : min (2 * tildeKappa p) (max (etaBar p)⁻¹ (9 + Mp p / (1 - etaBar p))) =
      2 * barKappa p := by
    rw [barKappa_def, mul_min_of_nonneg _ _ zero_le_two]
    congr 1; ring
  rw [← hmin, min_mul_of_nonneg _ _ hη_plus_nn]
  exact le_min hunif hbd_regime

/-- Theorem `thm:quadratic-log` (upper stability): for `2 ≤ p`, `regF2 p` is a bounded
regulariser on `lpBall d p` with cap `capF2 d p` and `(2, barKappa p)`-shifted-loss stable. -/
theorem isShiftedLossStable_regF2 {d : ℕ} {p : ℝ} (hp : 2 ≤ p) :
    IsShiftedLossStable (d := d) p 2 (barKappa p) (regF2 p) :=
  quad_reduction hp (by linarith [(one_le_barKappa_lt hp).1])
    (fun hx0 hx hw ↦ quadHessianF2_inv_bar_le hp hx0 hx hw)

private lemma tendsto_log_div_sqrt_atTop :
    Tendsto (fun x : ℝ ↦ Real.log x / Real.sqrt x) atTop (𝓝 0) := by
  have hle : ∀ x : ℝ, 1 ≤ x → 0 ≤ Real.log x / Real.sqrt x ∧
      Real.log x / Real.sqrt x ≤ 4 * (x ^ (1 / 4 : ℝ))⁻¹ := fun x hx ↦ by
    have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
    have hlog_pos : 0 ≤ Real.log x := Real.log_nonneg hx
    refine ⟨div_nonneg hlog_pos (Real.sqrt_nonneg x), ?_⟩
    have hq := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos (1 / 4 : ℝ))
    rw [Real.log_rpow hx_pos] at hq
    have hlog_bd : Real.log x ≤ 4 * x ^ (1 / 4 : ℝ) := by linarith
    have hsqrt_eq : Real.sqrt x = x ^ (1 / 4 : ℝ) * x ^ (1 / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx_pos]; norm_num
    have hxp : 0 < x ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hx_pos _
    rw [hsqrt_eq, div_le_iff₀ (mul_pos hxp hxp)]
    calc Real.log x ≤ 4 * x ^ (1 / 4 : ℝ) := hlog_bd
      _ = 4 * (x ^ (1 / 4 : ℝ))⁻¹ * (x ^ (1 / 4 : ℝ) * x ^ (1 / 4 : ℝ)) := by
          field_simp [hxp.ne']
  have hup : Tendsto (fun x : ℝ ↦ 4 * (x ^ (1 / 4 : ℝ))⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul
      ((tendsto_rpow_atTop (by positivity : (0 : ℝ) < 1 / 4)).inv_tendsto_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_ <;>
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  · exact (hle x hx).1
  · exact (hle x hx).2

private lemma tendsto_log_div_sub_one_atTop :
    Tendsto (fun p : ℝ ↦ Real.log p / (p - 1)) atTop (𝓝 0) := by
  have h_eq : ∀ᶠ p : ℝ in atTop,
      Real.log p / (p - 1) = (Real.log p / Real.sqrt p) * (Real.sqrt p / (p - 1)) := by
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with p hp
    have hsp : Real.sqrt p ≠ 0 := (Real.sqrt_pos.2 (by linarith)).ne'
    field_simp [hsp]
  have h_half : Tendsto (fun p : ℝ ↦ Real.sqrt p / (p - 1)) atTop (𝓝 0) := by
    have hup : Tendsto (fun p : ℝ ↦ 2 * (Real.sqrt p)⁻¹) atTop (𝓝 0) := by
      have hs : Tendsto Real.sqrt atTop atTop := Real.tendsto_sqrt_atTop
      simpa using tendsto_const_nhds.mul hs.inv_tendsto_atTop
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_ <;>
      filter_upwards [eventually_ge_atTop (2 : ℝ)] with p hp
    · exact div_nonneg (Real.sqrt_nonneg p) (by linarith)
    · have hsp : 0 < Real.sqrt p := Real.sqrt_pos.2 (by linarith)
      rw [div_le_iff₀ (by linarith : 0 < p - 1)]
      have hsq : Real.sqrt p * Real.sqrt p = p := Real.mul_self_sqrt (by linarith)
      nlinarith [inv_mul_cancel₀ hsp.ne']
  rw [tendsto_congr' h_eq]
  simpa using tendsto_log_div_sqrt_atTop.mul h_half

/-- Asymptotic upper limit of Theorem `thm:quadratic-log`: `barKappa p / (p / (2 * log p)) → 1`
as `p → ∞`. -/
theorem barKappa_asymptotic :
    Tendsto (fun p : ℝ ↦ barKappa p / (p / (2 * Real.log p))) atTop (𝓝 1) := by
  have hlog_atTop : Tendsto Real.log atTop atTop := Real.tendsto_log_atTop
  have hlog_inv : Tendsto (fun p : ℝ ↦ (Real.log p)⁻¹) atTop (𝓝 0) :=
    hlog_atTop.inv_tendsto_atTop
  have hp_inv : Tendsto (fun p : ℝ ↦ p⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hlog2_div : Tendsto (fun p : ℝ ↦ Real.log (p / 2) / Real.log p) atTop (𝓝 1) := by
    have heq : ∀ᶠ p : ℝ in atTop,
        Real.log (p / 2) / Real.log p = 1 - Real.log 2 / Real.log p := by
      filter_upwards [eventually_ge_atTop (2 : ℝ)] with p hp
      have hlp : Real.log p ≠ 0 := (Real.log_pos (by linarith)).ne'
      rw [Real.log_div (by linarith) two_ne_zero]; field_simp [hlp]
    rw [tendsto_congr' heq]
    simpa [div_eq_mul_inv] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_const_nhds.mul hlog_inv)
  have hu_tend : Tendsto (fun p : ℝ ↦ (p - 1)⁻¹ * Real.log (p / 2)) atTop (𝓝 0) := by
    have heq : ∀ᶠ p : ℝ in atTop,
        (p - 1)⁻¹ * Real.log (p / 2) =
          (Real.log p / (p - 1)) * (Real.log (p / 2) / Real.log p) := by
      filter_upwards [eventually_ge_atTop (2 : ℝ)] with p hp
      have hlp : Real.log p ≠ 0 := (Real.log_pos (by linarith)).ne'
      field_simp [hlp]
    rw [tendsto_congr' heq]
    simpa using tendsto_log_div_sub_one_atTop.mul hlog2_div
  have hexp_u_tend : Tendsto (fun p : ℝ ↦ Real.exp (-((p - 1)⁻¹ * Real.log (p / 2))))
      atTop (𝓝 1) := by
    have hneg : Tendsto (fun p : ℝ ↦ -((p - 1)⁻¹ * Real.log (p / 2))) atTop (𝓝 0) := by
      simpa [neg_zero] using hu_tend.neg
    have hexp := (Real.continuous_exp.tendsto (0 : ℝ)).comp hneg
    rw [Real.exp_zero] at hexp
    exact hexp
  have hsub_u_div : Tendsto
      (fun p : ℝ ↦ (1 - Real.exp (-((p - 1)⁻¹ * Real.log (p / 2)))) /
        ((p - 1)⁻¹ * Real.log (p / 2)))
      atTop (𝓝 1) := by
    have hlow : ∀ᶠ p : ℝ in atTop,
        (1 + (p - 1)⁻¹ * Real.log (p / 2))⁻¹ ≤
          (1 - Real.exp (-((p - 1)⁻¹ * Real.log (p / 2)))) /
            ((p - 1)⁻¹ * Real.log (p / 2)) := by
      filter_upwards [eventually_ge_atTop (3 : ℝ)] with p hp
      set u := (p - 1)⁻¹ * Real.log (p / 2)
      have hu_pos : 0 < u := mul_pos (inv_pos.2 (by linarith)) (Real.log_pos (by linarith))
      have hexp : Real.exp (-u) ≤ (1 + u)⁻¹ := by
        rw [Real.exp_neg]; exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp u])
      rw [le_div_iff₀ hu_pos]
      have h1 : (1 + u)⁻¹ * u = 1 - (1 + u)⁻¹ := by field_simp [(by linarith : 1 + u ≠ 0)]; ring
      linarith
    have hupp : ∀ᶠ p : ℝ in atTop,
        (1 - Real.exp (-((p - 1)⁻¹ * Real.log (p / 2)))) /
          ((p - 1)⁻¹ * Real.log (p / 2)) ≤ 1 := by
      filter_upwards [eventually_ge_atTop (3 : ℝ)] with p hp
      set u := (p - 1)⁻¹ * Real.log (p / 2)
      have hu_pos : 0 < u := mul_pos (inv_pos.2 (by linarith)) (Real.log_pos (by linarith))
      rw [div_le_one hu_pos]
      linarith [Real.add_one_le_exp (-u)]
    have hlim_low : Tendsto (fun p : ℝ ↦ (1 + (p - 1)⁻¹ * Real.log (p / 2))⁻¹) atTop (𝓝 1) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add hu_tend).inv₀ (by norm_num)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_low tendsto_const_nhds hlow hupp
  have hpm1_div_p : Tendsto (fun p : ℝ ↦ (p - 1) / p) atTop (𝓝 1) := by
    have heq : ∀ᶠ p : ℝ in atTop, (p - 1) / p = 1 - p⁻¹ := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with p hp
      field_simp [(by linarith : p ≠ 0)]
    rw [tendsto_congr' heq]; simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hp_inv
  have hterm1 : Tendsto (fun p : ℝ ↦
      ((1 - tThresh p) ^ 2 / Convex.lpPowerBregman (dualExp p) 1 (tThresh p)) /
        (p / Real.log p)) atTop (𝓝 1) := by
    have hD_ratio : Tendsto (fun p : ℝ ↦
        Convex.lpPowerBregman (dualExp p) 1 (tThresh p) / ((p - 1)⁻¹ * Real.log p))
        atTop (𝓝 1) := by
      have heq : ∀ᶠ p : ℝ in atTop,
          Convex.lpPowerBregman (dualExp p) 1 (tThresh p) / ((p - 1)⁻¹ * Real.log p) =
            ((1 - Real.exp (-((p - 1)⁻¹ * Real.log (p / 2)))) / ((p - 1)⁻¹ * Real.log (p / 2)) *
                (Real.log (p / 2) / Real.log p) -
              Real.exp (-((p - 1)⁻¹ * Real.log (p / 2))) * (1 - 2 / p) / Real.log p) /
              (1 + (p - 1)⁻¹) := by
        filter_upwards [eventually_ge_atTop (4 : ℝ)] with p hp
        have htp : tThresh p = 2 / p := by
          rw [tThresh_apply, min_eq_right]; rw [div_le_div_iff₀] <;> linarith
        have hr_eq : dualExp p = 1 + (p - 1)⁻¹ := by
          rw [dualExp_apply]; field_simp [(by linarith : p - 1 ≠ 0)]; ring
        have htp_pos : 0 < 2 / p := div_pos zero_lt_two (by linarith)
        have htp_rpow : (2 / p) ^ (p - 1)⁻¹ = Real.exp (-((p - 1)⁻¹ * Real.log (p / 2))) := by
          rw [Real.rpow_def_of_pos htp_pos, show (2 / p) = (p / 2)⁻¹ by ring,
            Real.log_inv]; ring_nf
        have hbr : Convex.lpPowerBregman (dualExp p) 1 (tThresh p) =
            (1 - Real.exp (-((p - 1)⁻¹ * Real.log (p / 2))) -
              (p - 1)⁻¹ * Real.exp (-((p - 1)⁻¹ * Real.log (p / 2))) * (1 - 2 / p)) /
              (1 + (p - 1)⁻¹) := by
          rw [htp, Convex.lpPowerBregman_apply, Convex.lpPower_apply, Convex.lpPower_apply,
            Convex.lpPowerDeriv_of_pos htp_pos, hr_eq, abs_one, Real.one_rpow,
            abs_of_pos htp_pos, show 1 + (p - 1)⁻¹ - 1 = (p - 1)⁻¹ by ring]
          have hpow1 : (2 / p) ^ (1 + (p - 1)⁻¹) = (2 / p) * (2 / p) ^ (p - 1)⁻¹ := by
            rw [Real.rpow_add htp_pos, Real.rpow_one]
          rw [hpow1, htp_rpow]
          have h1p_pos : 0 < 1 + (p - 1)⁻¹ := by
            have : 0 < p - 1 := by linarith
            positivity
          field_simp [h1p_pos.ne', (by linarith : p ≠ 0), (by linarith : p - 1 ≠ 0)]
          ring
        rw [hbr]
        have hlp : Real.log p ≠ 0 := (Real.log_pos (by linarith)).ne'
        have hpm1 : p - 1 ≠ 0 := by linarith
        have hl2 : Real.log (p / 2) ≠ 0 := (Real.log_pos (by linarith)).ne'
        field_simp [hlp, hpm1, hl2]
      rw [tendsto_congr' heq]
      have h1pν : Tendsto (fun p : ℝ ↦ 1 + (p - 1)⁻¹) atTop (𝓝 1) := by
        have hsub1 : Tendsto (fun p : ℝ ↦ p - 1) atTop atTop :=
          tendsto_atTop_atTop.2 fun b ↦ ⟨b + 1, fun _ hx ↦ by linarith⟩
        have hpm1_inv : Tendsto (fun p : ℝ ↦ (p - 1)⁻¹) atTop (𝓝 0) := hsub1.inv_tendsto_atTop
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hpm1_inv
      have hrem : Tendsto (fun p : ℝ ↦
          Real.exp (-((p - 1)⁻¹ * Real.log (p / 2))) * (1 - 2 / p) / Real.log p) atTop (𝓝 0) := by
        have h12p : Tendsto (fun p : ℝ ↦ 1 - 2 / p) atTop (𝓝 1) := by
          simpa [div_eq_mul_inv] using
            (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_const_nhds.mul hp_inv)
        simpa [div_eq_mul_inv] using (hexp_u_tend.mul h12p).mul hlog_inv
      simpa [Pi.div_def] using ((hsub_u_div.mul hlog2_div).sub hrem).div h1pν one_ne_zero
    have heq2 : ∀ᶠ p : ℝ in atTop,
        ((1 - tThresh p) ^ 2 / Convex.lpPowerBregman (dualExp p) 1 (tThresh p)) /
          (p / Real.log p) =
          (1 - 2 / p) ^ 2 * ((p - 1) / p) /
            (Convex.lpPowerBregman (dualExp p) 1 (tThresh p) / ((p - 1)⁻¹ * Real.log p)) := by
      filter_upwards [eventually_ge_atTop (4 : ℝ)] with p hp
      have htp : tThresh p = 2 / p := by
        rw [tThresh_apply, min_eq_right]; rw [div_le_div_iff₀] <;> linarith
      have hlp : Real.log p ≠ 0 := (Real.log_pos (by linarith)).ne'
      have hpm1 : p - 1 ≠ 0 := by linarith
      have hp0 : p ≠ 0 := by linarith
      rw [htp]
      field_simp [hlp, hpm1, hp0]
    rw [tendsto_congr' heq2]
    have h12p_sq : Tendsto (fun p : ℝ ↦ (1 - 2 / p) ^ 2) atTop (𝓝 1) := by
      simpa [div_eq_mul_inv] using
        ((tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_const_nhds.mul hp_inv)).pow 2
    simpa [Pi.div_def, Pi.mul_def] using (h12p_sq.mul hpm1_div_p).div hD_ratio one_ne_zero
  have hterm2 : Tendsto (fun p : ℝ ↦
      (2 / ((1 / (p - 1)) *
        (1 + (p - 1) * Real.log (1 / etaBar p) * tThresh p ^ (2 - dualExp p)))) /
        (p / Real.log p)) atTop (𝓝 1) := by
    have hlog_ratio : Tendsto (fun p : ℝ ↦ Real.log (1 / etaBar p) / Real.log p) atTop (𝓝 1) := by
      have hll_div : Tendsto (fun p : ℝ ↦ Real.log (Real.log p) / Real.log p) atTop (𝓝 0) := by
        have hsqrt_div : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
          have heq : ∀ᶠ x : ℝ in atTop,
              Real.log x / x = (Real.log x / Real.sqrt x) * (Real.sqrt x)⁻¹ := by
            filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
            have hsp : Real.sqrt x ≠ 0 := (Real.sqrt_pos.2 (by linarith)).ne'
            have hx2 : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt (by linarith)
            calc Real.log x / x = Real.log x / (Real.sqrt x * Real.sqrt x) := by rw [hx2]
              _ = (Real.log x / Real.sqrt x) * (Real.sqrt x)⁻¹ := by ring
          rw [tendsto_congr' heq]
          have hs : Tendsto Real.sqrt atTop atTop := Real.tendsto_sqrt_atTop
          simpa using tendsto_log_div_sqrt_atTop.mul hs.inv_tendsto_atTop
        exact hsqrt_div.comp hlog_atTop
      have heq : ∀ᶠ p : ℝ in atTop,
          Real.log (1 / etaBar p) / Real.log p = 1 - Real.log (Real.log p) / Real.log p := by
        filter_upwards [eventually_ge_atTop (3 : ℝ)] with p hp
        have hlp : Real.log p ≠ 0 := (Real.log_pos (by linarith)).ne'
        rw [one_div, Real.log_inv, etaBar_apply, Real.log_div hlp (by linarith)]
        field_simp [hlp]; ring
      rw [tendsto_congr' heq]
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hll_div
    have hmid : Tendsto (fun p : ℝ ↦ (p - 1) * tThresh p ^ (2 - dualExp p)) atTop (𝓝 2) := by
      have heq : ∀ᶠ p : ℝ in atTop,
          (p - 1) * tThresh p ^ (2 - dualExp p) =
            2 * ((p - 1) / p) * (Real.exp (-((p - 1)⁻¹ * Real.log (p / 2))))⁻¹ := by
        filter_upwards [eventually_ge_atTop (4 : ℝ)] with p hp
        have htp : tThresh p = 2 / p := by
          rw [tThresh_apply, min_eq_right]; rw [div_le_div_iff₀] <;> linarith
        have htp_pos : 0 < 2 / p := div_pos zero_lt_two (by linarith)
        have hexp_eq : 2 - dualExp p = 1 - (p - 1)⁻¹ := by
          rw [dualExp_apply]; field_simp [(by linarith : p - 1 ≠ 0)]; ring
        have hrp_sub : (2 / p) ^ (1 - (p - 1)⁻¹) = (2 / p) / (2 / p) ^ (p - 1)⁻¹ := by
          rw [Real.rpow_sub htp_pos, Real.rpow_one]
        have htp_rpow : (2 / p) ^ (p - 1)⁻¹ = Real.exp (-((p - 1)⁻¹ * Real.log (p / 2))) := by
          rw [Real.rpow_def_of_pos htp_pos, show (2 / p) = (p / 2)⁻¹ by ring,
            Real.log_inv]; ring_nf
        rw [htp, hexp_eq, hrp_sub, htp_rpow]
        ring
      rw [tendsto_congr' heq]
      simpa using ((tendsto_const_nhds (x := (2 : ℝ))).mul hpm1_div_p).mul
        (hexp_u_tend.inv₀ one_ne_zero)
    have heq : ∀ᶠ p : ℝ in atTop,
        (2 / ((1 / (p - 1)) *
          (1 + (p - 1) * Real.log (1 / etaBar p) * tThresh p ^ (2 - dualExp p)))) /
          (p / Real.log p) =
          (2 * ((p - 1) / p)) / ((Real.log p)⁻¹ +
            ((p - 1) * tThresh p ^ (2 - dualExp p)) * (Real.log (1 / etaBar p) / Real.log p)) := by
      filter_upwards [eventually_ge_atTop (4 : ℝ)] with p hp
      have hlp : Real.log p ≠ 0 := (Real.log_pos (by linarith)).ne'
      have hpm1 : p - 1 ≠ 0 := by linarith
      have hp0 : p ≠ 0 := by linarith
      field_simp [hlp, hpm1, hp0]
    rw [tendsto_congr' heq]
    have hden_lim : Tendsto (fun p : ℝ ↦ (Real.log p)⁻¹ +
        ((p - 1) * tThresh p ^ (2 - dualExp p)) * (Real.log (1 / etaBar p) / Real.log p))
        atTop (𝓝 2) := by
      simpa using hlog_inv.add (hmid.mul hlog_ratio)
    simpa [Pi.div_def] using
      ((tendsto_const_nhds (x := (2 : ℝ))).mul hpm1_div_p).div hden_lim two_ne_zero
  have hMp_ratio : Tendsto (fun p : ℝ ↦ Mp p / (p / Real.log p)) atTop (𝓝 1) := by
    have heq : ∀ᶠ p : ℝ in atTop,
        Mp p / (p / Real.log p) = max
          (((1 - tThresh p) ^ 2 / Convex.lpPowerBregman (dualExp p) 1 (tThresh p)) /
            (p / Real.log p))
          ((2 / ((1 / (p - 1)) *
            (1 + (p - 1) * Real.log (1 / etaBar p) * tThresh p ^ (2 - dualExp p)))) /
            (p / Real.log p)) := by
      filter_upwards [eventually_ge_atTop (3 : ℝ)] with p hp
      have hpos : 0 < p / Real.log p := div_pos (by linarith) (Real.log_pos (by linarith))
      have hdiv_max : ∀ a b : ℝ, max a b / (p / Real.log p) =
          max (a / (p / Real.log p)) (b / (p / Real.log p)) := fun a b ↦ by
        rw [div_eq_mul_inv a, div_eq_mul_inv b, div_eq_mul_inv (max a b),
          max_mul_of_nonneg _ _ (inv_nonneg.2 hpos.le)]
      rw [Mp_def, hdiv_max]
    rw [tendsto_congr' heq]
    simpa using hterm1.max hterm2
  have hη_lim : Tendsto etaBar atTop (𝓝 0) := by
    have heq : ∀ᶠ p : ℝ in atTop, etaBar p = Real.log p / p :=
      Eventually.of_forall fun p ↦ etaBar_apply p
    have hlog_p : Tendsto (fun p : ℝ ↦ Real.log p / p) atTop (𝓝 0) := by
      have heq2 : ∀ᶠ p : ℝ in atTop, Real.log p / p = (Real.log p / (p - 1)) * ((p - 1) / p) := by
        filter_upwards [eventually_ge_atTop (2 : ℝ)] with p hp
        field_simp [(by linarith : p - 1 ≠ 0), (by linarith : p ≠ 0)]
      rw [tendsto_congr' heq2]
      simpa using tendsto_log_div_sub_one_atTop.mul hpm1_div_p
    exact (tendsto_congr' heq).mpr hlog_p
  have hbd_ratio : Tendsto (fun p : ℝ ↦
      ((1 / 2) * max (etaBar p)⁻¹ (9 + Mp p / (1 - etaBar p))) / (p / (2 * Real.log p)))
      atTop (𝓝 1) := by
    have heq : ∀ᶠ p : ℝ in atTop,
        ((1 / 2) * max (etaBar p)⁻¹ (9 + Mp p / (1 - etaBar p))) / (p / (2 * Real.log p)) =
          max 1 (9 * (Real.log p / p) + (Mp p / (p / Real.log p)) / (1 - etaBar p)) := by
      filter_upwards [eventually_ge_atTop (3 : ℝ)] with p hp
      have hpos : 0 < p / Real.log p := div_pos (by linarith) (Real.log_pos (by linarith))
      have hlp : Real.log p ≠ 0 := (Real.log_pos (by linarith)).ne'
      have hp0 : p ≠ 0 := by linarith
      have hdiv_max : ∀ a b : ℝ, max a b / (p / Real.log p) =
          max (a / (p / Real.log p)) (b / (p / Real.log p)) := fun a b ↦ by
        rw [div_eq_mul_inv a, div_eq_mul_inv b, div_eq_mul_inv (max a b),
          max_mul_of_nonneg _ _ (inv_nonneg.2 hpos.le)]
      calc ((1 / 2) * max (etaBar p)⁻¹ (9 + Mp p / (1 - etaBar p))) / (p / (2 * Real.log p))
          = max (etaBar p)⁻¹ (9 + Mp p / (1 - etaBar p)) / (p / Real.log p) := by
            field_simp [hlp, hp0]
        _ = max ((etaBar p)⁻¹ / (p / Real.log p))
              ((9 + Mp p / (1 - etaBar p)) / (p / Real.log p)) := hdiv_max _ _
        _ = max 1 (9 * (Real.log p / p) + (Mp p / (p / Real.log p)) / (1 - etaBar p)) := by
            congr 1
            · rw [etaBar_apply]; field_simp [hlp, hp0]
            · field_simp [hlp, hp0]
    rw [tendsto_congr' heq]
    have hright : Tendsto (fun p : ℝ ↦
        9 * (Real.log p / p) + (Mp p / (p / Real.log p)) / (1 - etaBar p)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun p : ℝ ↦ 9 * etaBar p) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := (9 : ℝ))).mul hη_lim
      have h2 : Tendsto (fun p : ℝ ↦ 1 - etaBar p) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hη_lim
      simpa [etaBar_apply, Pi.div_def] using h1.add (hMp_ratio.div h2 one_ne_zero)
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).max hright
  have hev_eq : ∀ᶠ p : ℝ in atTop,
      barKappa p / (p / (2 * Real.log p)) =
        ((1 / 2) * max (etaBar p)⁻¹ (9 + Mp p / (1 - etaBar p))) / (p / (2 * Real.log p)) := by
    have hlt2 := hbd_ratio.eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2))
    filter_upwards [eventually_ge_atTop (17 : ℝ), hlt2] with p hp hbd2
    have hlog_ge2 : 2 ≤ Real.log p := by
      have hle : Real.exp (1 / 2 : ℝ) ≤ 2 := by
        have h1 := Real.add_one_le_exp (-(1 / 2 : ℝ))
        rw [Real.exp_neg] at h1
        have hmul : Real.exp (1 / 2 : ℝ) * (1 / 2) ≤ 1 := by
          have := mul_le_mul_of_nonneg_left (by linarith : (1 / 2 : ℝ) ≤ (Real.exp (1 / 2 : ℝ))⁻¹)
            (Real.exp_pos (1 / 2 : ℝ)).le
          rwa [mul_inv_cancel₀ (Real.exp_pos _).ne'] at this
        linarith
      have hexp2 : Real.exp 2 ≤ 16 := by
        have h2eq : (Real.exp (1 / 2 : ℝ)) ^ 4 = Real.exp 2 := by
          rw [← Real.exp_nat_mul]; norm_num
        calc Real.exp 2 = (Real.exp (1 / 2 : ℝ)) ^ 4 := h2eq.symm
          _ ≤ 2 ^ 4 := pow_le_pow_left₀ (Real.exp_pos _).le hle 4
          _ = 16 := by norm_num
      exact (Real.log_lt_log (Real.exp_pos 2) (by linarith : Real.exp 2 < p)).le.trans'
        (by rw [Real.log_exp])
    have hpos_half : 0 < p / (2 * Real.log p) :=
      div_pos (by linarith) (mul_pos two_pos (by linarith))
    have hle_p2 : (1 / 2) * max (etaBar p)⁻¹ (9 + Mp p / (1 - etaBar p)) ≤ p / 2 := by
      have h1 : (1 / 2) * max (etaBar p)⁻¹ (9 + Mp p / (1 - etaBar p)) <
          2 * (p / (2 * Real.log p)) := (div_lt_iff₀ hpos_half).1 hbd2
      have h2 : 2 * (p / (2 * Real.log p)) ≤ p / 2 := by
        rw [show 2 * (p / (2 * Real.log p)) = p / Real.log p by ring]
        exact div_le_div_of_nonneg_left (by linarith) zero_lt_two hlog_ge2
      exact (h1.trans_le h2).le
    have htk_ge : p / 2 ≤ tildeKappa p := by
      rw [tildeKappa_apply]
      linarith [Real.sqrt_nonneg (p ^ 2 - 1)]
    rw [barKappa_def, min_eq_right (hle_p2.trans htk_ge)]
  exact hbd_ratio.congr' (hev_eq.mono fun _ h ↦ h.symm)

end SharpQuadraticStability

end Papers.arxiv_2610_36097
