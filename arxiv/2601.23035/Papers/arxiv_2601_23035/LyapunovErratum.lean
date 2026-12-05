module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samir Adly, Vinh Thanh Ho, Huu Nhan Nguyen,
   "Accelerated Inertial Gradient Algorithms with Vanishing Tikhonov Regularization",
   arXiv:2601.23035, https://arxiv.org/abs/2601.23035. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2601_23035.Lyapunov

/-!
# Fixed-`k₀` Counterexample for the Discrete Lyapunov Theorem

Formalization of the explicit `1`-dimensional counterexample showing that the fixed-`k₀`
integrated Lyapunov energy bound of  and the energy denominator
estimates of  can fail at `k = k₀` unless the
threshold condition `δ * √(s * ε_k) < 1` invoked in the proof is enforced, from
Samir Adly, Vinh Thanh Ho, and Huu Nhan Nguyen,
*Accelerated Inertial Gradient Algorithms with Vanishing Tikhonov Regularization*
(`AHN_12-01-2026.tex`, `arXiv:2601.23035`).

## Main declarations

* `Papers.arxiv_2601_23035.errataSchedule`, `Papers.arxiv_2601_23035.errataSchedule_def`:
  piecewise nonincreasing vanishing positive Tikhonov schedule failing `δ * √(s * ε 2) < 1`.
* `Papers.arxiv_2601_23035.errata_theorem_grad_algo_fixed_k0_false`: counterexample on `ℝ`
  refuting the unthresholded fixed-`k₀` statement at `k₀ = 2`.

## Source correspondence

Anchored to `AHN_12-01-2026.tex` (`arXiv:2601.23035`):
*  (lines 482–535) and
  (lines 412–455): `errata_theorem_grad_algo_fixed_k0_false`.

## Formalization Notes

Without restricting to `k₀ ≥ N` where `1 - s ε_k > 0` and `1 - δ √(s ε_k) > 0` (as done inside the
proof at lines 532–535), `trigaAlpha`, `trigaBeta`, and `1 + trigaMu` can become negative at
`k = k₀`. See `README.md#formalization-notes` for full discussion.
-/

public section

namespace Papers.arxiv_2601_23035

noncomputable section

open Filter Finset Set Topology
open scoped BigOperators InnerProductSpace

section Erratum1

/-! ### Fixed-`k₀` denominator-sign counterexample on `ℝ` -/

/-- Counterexample Tikhonov schedule failing `δ * √(s * ε 2) < 1`: `ε 0 = 20`, `ε 1 = 19`,
`ε 2 = 10201 / 720`, and `ε k = (125 / 144) * (1000 / (k + 997)) ^ 2` for `k ≥ 3`. -/
def errataSchedule : ℕ → ℝ
  | 0 => 20
  | 1 => 19
  | 2 => 10201 / 720
  | k => 125 / 144 * (1000 / ((k : ℝ) + 997)) ^ 2

/-- Definitional formula for `errataSchedule` at `k ≥ 3` and explicit initial values. -/
theorem errataSchedule_def :
    errataSchedule 0 = 20 ∧ errataSchedule 1 = 19 ∧ errataSchedule 2 = 10201 / 720 ∧
      ∀ k ≥ 3, errataSchedule k = 125 / 144 * (1000 / ((k : ℝ) + 997)) ^ 2 := by
  refine ⟨rfl, rfl, rfl, fun k hk ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  cases m with
  | zero => norm_num [errataSchedule]
  | succ m => simp [errataSchedule]

private lemma errataSchedule_ge_three {k : ℕ} (hk : 3 ≤ k) :
    errataSchedule k = 125 / 144 * (1000 / ((k : ℝ) + 997)) ^ 2 :=
  errataSchedule_def.2.2.2 k hk

private lemma errataSchedule_isTikhonovSchedule : IsTikhonovSchedule errataSchedule := by
  have hpos : ∀ k ≥ 1, 0 < errataSchedule k := fun k hk ↦ by
    rcases (show k = 1 ∨ k = 2 ∨ 3 ≤ k by omega) with rfl | rfl | hk3
    · norm_num [errataSchedule]
    · norm_num [errataSchedule]
    · rw [errataSchedule_ge_three hk3]; positivity
  have hstep : ∀ k ≥ 1, errataSchedule (k + 1) ≤ errataSchedule k := fun k hk ↦ by
    rcases (show k = 1 ∨ k = 2 ∨ 3 ≤ k by omega) with rfl | rfl | hk3
    · norm_num [errataSchedule]
    · rw [errataSchedule_ge_three (by omega)]; norm_num [errataSchedule]
    · rw [errataSchedule_ge_three hk3, errataSchedule_ge_three (by omega)]
      have hden1 : (0 : ℝ) < (k : ℝ) + 997 := by positivity
      have hle : 1000 / (((k + 1 : ℕ) : ℝ) + 997) ≤ 1000 / ((k : ℝ) + 997) :=
        div_le_div_of_nonneg_left (by positivity) hden1 (by push_cast; linarith)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hle 2) (by positivity)
  have hanti : AntitoneOn errataSchedule (Set.Ici 1) := by
    intro i hi j hj hij
    have hi1 : 1 ≤ i := Set.mem_Ici.mp hi
    clear hj
    induction j, hij using Nat.le_induction with
    | base => rfl
    | succ m hm ih => exact (hstep m (hi1.trans hm)).trans ih
  have hlim : Tendsto errataSchedule atTop (𝓝 0) := by
    have hsub : Tendsto (fun k : ℕ ↦ 125 / 144 * (1000 / ((k : ℝ) + 997)) ^ 2) atTop (𝓝 0) := by
      have hinv : Tendsto (fun k : ℕ ↦ (1000 : ℝ) / ((k : ℝ) + 997)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using ((hinv.pow 2).const_mul (125 / 144 : ℝ))
    refine hsub.congr' ?_
    filter_upwards [eventually_ge_atTop 3] with k hk
    exact (errataSchedule_ge_three hk).symm
  exact isTikhonovSchedule_iff.mpr ⟨hpos, hanti, hlim⟩

private lemma errataSqrt_two :
    Real.sqrt ((1 / 20 : ℝ) * errataSchedule 2) = 101 / 120 := by
  have h : (1 / 20 : ℝ) * errataSchedule 2 = (101 / 120) ^ 2 := by norm_num [errataSchedule]
  rw [h, Real.sqrt_sq (by norm_num)]

private lemma errataSqrt_ge_three {k : ℕ} (hk : 3 ≤ k) :
    Real.sqrt ((1 / 20 : ℝ) * errataSchedule k) = 625 / (3 * ((k : ℝ) + 997)) := by
  rw [errataSchedule_ge_three hk]
  have hden : (k : ℝ) + 997 ≠ 0 := by positivity
  have h : (1 / 20 : ℝ) * (125 / 144 * (1000 / ((k : ℝ) + 997)) ^ 2) =
      (625 / (3 * ((k : ℝ) + 997))) ^ 2 := by
    field_simp [hden]; ring
  rw [h, Real.sqrt_sq (by positivity)]

private lemma errataSchedule_trigaK0 :
    TrigaK0 (6 / 5) (1 / 20) 1 errataSchedule 2 2 100 1 (11 / 10) := by
  refine trigaK0_iff.mpr ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, ?_⟩
  intro k hk
  rcases (show k = 2 ∨ 3 ≤ k by omega) with rfl | hk3
  · have hs3 : Real.sqrt ((1 / 20 : ℝ) * errataSchedule 3) = 5 / 24 := by
      rw [errataSqrt_ge_three (by omega)]; norm_num
    have hratio : Real.sqrt (errataSchedule 3 / errataSchedule 2) = 25 / 101 := by
      rw [errataSchedule_ge_three (by omega)]
      have h : 125 / 144 * (1000 / (((3 : ℕ) : ℝ) + 997)) ^ 2 / errataSchedule 2 =
          (25 / 101) ^ 2 := by
        norm_num [errataSchedule]
      rw [h, Real.sqrt_sq (by norm_num)]
    rw [errataSqrt_two, hs3, hratio]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num [errataSchedule]⟩
  · have hsk := errataSqrt_ge_three hk3
    have hsk1 : Real.sqrt ((1 / 20 : ℝ) * errataSchedule (k + 1)) =
        625 / (3 * ((k : ℝ) + 998)) := by
      rw [errataSqrt_ge_three (by omega)]; push_cast; ring
    have hk_r : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
    have hdenk : (1000 : ℝ) ≤ (k : ℝ) + 997 := by linarith
    have hden_pos : 0 < 1 - (6 / 5 : ℝ) * (625 / (3 * ((k : ℝ) + 997))) := by
      have hid : 1 - (6 / 5 : ℝ) * (625 / (3 * ((k : ℝ) + 997))) =
          ((k : ℝ) + 747) / ((k : ℝ) + 997) := by
        field_simp [show (k : ℝ) + 997 ≠ 0 by linarith]; ring
      rw [hid]; positivity
    have hinv_diff :
        1 / (625 / (3 * ((k : ℝ) + 998))) - 1 / (625 / (3 * ((k : ℝ) + 997))) = 3 / 625 := by
      field_simp; ring
    have hfrac_le :
        (6 / 5 : ℝ) / (1 - (6 / 5 : ℝ) * (625 / (3 * ((k : ℝ) + 997)))) ≤ 8 / 5 := by
      rw [div_le_iff₀ hden_pos]
      have h1 : 250 / ((k : ℝ) + 997) ≤ 250 / 1000 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hdenk
      have hmul : (6 / 5 : ℝ) * (625 / (3 * ((k : ℝ) + 997))) = 250 / ((k : ℝ) + 997) := by
        field_simp; ring
      linarith
    have hratio : Real.sqrt (errataSchedule (k + 1) / errataSchedule k) =
        ((k : ℝ) + 997) / ((k : ℝ) + 998) := by
      rw [errataSchedule_ge_three hk3, errataSchedule_ge_three (by omega)]
      have hdiv :
          125 / 144 * (1000 / (((k + 1 : ℕ) : ℝ) + 997)) ^ 2 /
              (125 / 144 * (1000 / ((k : ℝ) + 997)) ^ 2) =
            (((k : ℝ) + 997) / ((k : ℝ) + 998)) ^ 2 := by
        push_cast
        have h1 : (k : ℝ) + 997 ≠ 0 := by linarith
        have h2 : (k : ℝ) + 998 ≠ 0 := by linarith
        field_simp [h1, h2]; ring
      rw [hdiv, Real.sqrt_sq (by positivity)]
    have hratio_ge : (1000 / 1001 : ℝ) ≤ ((k : ℝ) + 997) / ((k : ℝ) + 998) := by
      rw [div_le_div_iff₀ (by positivity) (by linarith)]; linarith
    have hsk1_le : 625 / (3 * ((k : ℝ) + 998)) ≤ 625 / (3 * 1001) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    have hεk_le : errataSchedule k ≤ 125 / 144 := by
      rw [errataSchedule_ge_three hk3]
      have h1 : 1000 / ((k : ℝ) + 997) ≤ 1 := (div_le_one (by linarith)).mpr hdenk
      have h2 := pow_le_pow_left₀ (by positivity) h1 2
      nlinarith
    rw [hsk, hsk1, hratio]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hinv_diff]; linarith
    · have hm := mul_le_mul_of_nonneg_right hfrac_le (by norm_num : (0 : ℝ) ≤ 11 / 10)
      have hdl : (6 / 5 : ℝ) * (11 / 10) / (1 - (6 / 5 : ℝ) * (625 / (3 * ((k : ℝ) + 997)))) =
          (6 / 5 / (1 - (6 / 5 : ℝ) * (625 / (3 * ((k : ℝ) + 997))))) * (11 / 10) := by ring
      linarith
    · rw [hinv_diff]
      have hm2 := mul_le_mul hfrac_le hsk1_le (by positivity) (by positivity)
      have hm3 := mul_le_mul_of_nonneg_left hm2 (by norm_num : (0 : ℝ) ≤ 6 / 5)
      have hid : (1 : ℝ) * (6 / 5) ^ 2 * (625 / (3 * ((k : ℝ) + 998))) /
          (1 - (6 / 5 : ℝ) * (625 / (3 * ((k : ℝ) + 997)))) =
          (6 / 5) * ((6 / 5 / (1 - (6 / 5 : ℝ) * (625 / (3 * ((k : ℝ) + 997))))) *
            (625 / (3 * ((k : ℝ) + 998)))) := by ring
      linarith
    · nlinarith

/-- Counterexample on `(ℝ, f x = x ^ 2 / 2)` (`L = 1`, `x* = 0`) with `s = 1 / 20`, `δ = 6 / 5`,
`q = 1`, `a = 2`, `b = 100`, `lam = 11 / 10`, `k₀ = 2`, `x₀ = 0`, `x₁ = 1`, and `errataSchedule`:
the standing Tikhonov and parameter-system hypotheses hold at `k₀ = 2`, yet `1 - δ * √(s * ε 2)` is
negative, `trigaGamma ... 2 3 / trigaGamma ... 2 2 < 0`, and the fixed-`k₀` energy and Lyapunov
bounds fail at `k = 2`. -/
theorem errata_theorem_grad_algo_fixed_k0_false :
    let f : ℝ → ℝ := fun x ↦ x ^ 2 / 2
    let g : ℝ → ℝ := id
    let ε := errataSchedule
    let s : ℝ := 1 / 20
    let δ : ℝ := 6 / 5
    let q : ℝ := 1
    let a : ℝ := 2
    let b : ℝ := 100
    let lam : ℝ := 11 / 10
    let x := trigaIter g ε δ s 0 1
    let y := trigaAuxIter g ε δ s 0 1
    ConvexOn ℝ Set.univ f ∧
      TauCeti.HasLipschitzGrad 1 f g ∧
      (minimizerSet f).Nonempty ∧
      IsTikhonovSchedule ε ∧
      0 < s ∧
      IsTrigaSeq g ε δ s x y ∧
      TrigaK0 δ s 1 ε 2 a b q lam ∧
      trigaGamma s δ lam ε 2 3 / trigaGamma s δ lam ε 2 2 < 0 ∧
      ¬ (trigaStdEnergy f ε s q δ lam x 3 ≤
        trigaGamma s δ lam ε 2 2 / trigaGamma s δ lam ε 2 3 *
            trigaStdEnergy f ε s q δ lam x 2 +
          1 / (2 * trigaGamma s δ lam ε 2 3) *
            (∑ j ∈ Finset.Icc 2 2, trigaGamma s δ lam ε 2 j * trigaTheta s a b q δ lam ε j) *
            ‖minNormMinimizer f‖ ^ 2) ∧
      ¬ (f (x 2) - f (minNormMinimizer f) ≤
        trigaStdEnergy f ε s q δ lam x 2 / trigaAlpha s q δ ε 2 +
          ε 2 / 2 * ‖minNormMinimizer f‖ ^ 2) ∧
      ¬ (‖x 2 - viscosityPoint f (ε 2)‖ ^ 2 ≤
        2 * trigaStdEnergy f ε s q δ lam x 2 / (trigaAlpha s q δ ε 2 * ε 2)) ∧
      ¬ (‖x 2 - x 1‖ ^ 2 ≤
        2 * trigaStdEnergy f ε s q δ lam x 2 / trigaBeta s q δ ε 2) := by
  intro f g ε s δ q a b lam x y
  have hf_conv : ConvexOn ℝ Set.univ f := by
    refine ⟨convex_univ, fun u _ v _ α β hα hβ hαβ ↦ ?_⟩
    simp only [f, smul_eq_mul]
    have hdiff : α * (u ^ 2 / 2) + β * (v ^ 2 / 2) - (α * u + β * v) ^ 2 / 2 =
        α * β / 2 * (u - v) ^ 2 := by
      have : α = 1 - β := by linarith
      subst this
      ring
    have hnn : 0 ≤ α * β / 2 * (u - v) ^ 2 := by positivity
    linarith
  have hf_lip : TauCeti.HasLipschitzGrad 1 f g := by
    have hf_eq : f = fun t : ℝ ↦ ‖t‖ ^ 2 / 2 := by
      ext t
      simp [f]
    rw [hf_eq]
    exact TauCeti.hasLipschitzGrad_half_norm_sq
  have hne : (minimizerSet f).Nonempty :=
    ⟨0, mem_minimizerSet_iff.mpr fun t _ ↦ by
      change (0 : ℝ) ^ 2 / 2 ≤ f t; rw [zero_pow two_ne_zero, zero_div]; positivity⟩
  have hε := errataSchedule_isTikhonovSchedule
  have htriga := isTrigaSeq_trigaIter g ε δ s (0 : ℝ) (1 : ℝ)
  have hK0 := errataSchedule_trigaK0
  have hx0_star : minNormMinimizer f = 0 :=
    (eq_minNormMinimizer_of_mem_of_norm_le hf_conv hf_lip.continuous hne
      (mem_minimizerSet_iff.mpr fun t _ ↦ by
        change (0 : ℝ) ^ 2 / 2 ≤ f t; rw [zero_pow two_ne_zero, zero_div]; positivity)
      fun z _ ↦ by simp).symm
  have hvisc : ∀ r : ℝ, 0 < r → viscosityPoint f r = 0 := fun r hr ↦
    (viscosityPoint_unique hf_conv hf_lip.continuous hr fun t _ ↦ by
      have h0 : tikhonovObj f r 0 = 0 := by simp [f]
      change tikhonovObj f r 0 ≤ tikhonovObj f r t
      rw [h0, tikhonovObj_apply]
      dsimp only [f]
      positivity).symm
  have hx0 : x 0 = 0 := trigaIter_zero g ε δ s 0 1
  have hx1 : x 1 = 1 := trigaIter_one g ε δ s 0 1
  have hx2 : x 2 = 0 := by
    have hstep := htriga.x_succ_eq (k := 1) le_rfl
    have hy1 := htriga.y_eq (k := 1) le_rfl
    have he1 : ε 1 = 19 := errataSchedule_def.2.1
    change y 1 = x 1 + (1 - δ * Real.sqrt (s * ε 1)) * (x 1 - x (1 - 1)) at hy1
    rw [Nat.sub_self, hx0, hx1, sub_zero, mul_one] at hy1
    change x 2 = y 1 - s * tikhonovGrad g (ε 1) (y 1) at hstep
    rw [hy1] at hstep
    simp only [tikhonovGrad_apply, id_eq, g, s, he1, smul_eq_mul] at hstep
    linarith
  have hE2 : trigaStdEnergy f ε s q δ lam x 2 = 99 / 200 := by
    have hsq2 : Real.sqrt (s * ε 2) = 101 / 120 := errataSqrt_two
    rw [trigaStdEnergy_def, trigaEnergy_def, trigaEnergyPot_def, trigaEnergyMix_def,
      trigaEnergyKin_def, trigaBeta_def, trigaTau_def, show (2 - 1 : ℕ) = 1 from rfl, hx2, hx1,
      hvisc (ε 1) (hε.pos (by norm_num)), hvisc (ε 2) (hε.pos (by norm_num)), hsq2]
    simp [f]
    norm_num [δ, q]
  have hE3 : 0 ≤ trigaStdEnergy f ε s q δ lam x 3 := by
    have hs3 : s * ε 3 < 1 := by
      rw [show ε 3 = errataSchedule 3 from rfl, errataSchedule_ge_three le_rfl]; norm_num [s]
    have hδ3 : δ * Real.sqrt (s * ε 3) < 1 := by
      have : Real.sqrt (s * ε 3) = 5 / 24 := by
        rw [show ε 3 = errataSchedule 3 from rfl, errataSqrt_ge_three le_rfl]; norm_num [s]
      rw [this]; norm_num [δ]
    rw [trigaStdEnergy_def]
    exact trigaEnergy_nonneg hf_conv hf_lip.continuous (trigaAlpha_pos (by norm_num) (by norm_num)
      hs3 hδ3).le (trigaBeta_pos (by norm_num) hδ3).le (hε.pos (by norm_num))
  have hμ3 : 1 + trigaMu s δ lam ε 3 = 101 / 25 - (1211 / 10) * (101 / 120) := by
    rw [one_add_trigaMu_succ s δ lam (hε.pos (by norm_num)).le (hε.pos (by norm_num))]
    have hdiv : Real.sqrt (ε 2 / ε 3) = 101 / 25 := by
      have h : ε 2 / ε 3 = (101 / 25) ^ 2 := by
        rw [show ε 2 = errataSchedule 2 from rfl, show ε 3 = errataSchedule 3 from rfl,
          errataSchedule_ge_three le_rfl]; norm_num [errataSchedule]
      rw [h, Real.sqrt_sq (by norm_num)]
    rw [errataSqrt_two, hdiv]; norm_num [δ, lam]
  have hμ2 : 1 + trigaMu s δ lam ε 2 < 0 := by
    rw [one_add_trigaMu_succ s δ lam (hε.pos (by norm_num)).le (hε.pos (by norm_num))]
    have hs1_gt : (9 / 10 : ℝ) < Real.sqrt (s * ε 1) := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num [s, ε, errataSchedule]
    have hs1_lt : Real.sqrt (s * ε 1) < 1 := by
      rw [Real.sqrt_lt' one_pos]; norm_num [s, ε, errataSchedule]
    have hden1_neg : 1 - δ * Real.sqrt (s * ε 1) < 0 := by dsimp only [δ]; linarith
    have hden1_ge : -(1 / 5 : ℝ) ≤ 1 - δ * Real.sqrt (s * ε 1) := by dsimp only [δ]; linarith
    have hdiv_lt : δ / (1 - δ * Real.sqrt (s * ε 1)) ≤ -6 := by
      rw [div_le_iff_of_neg hden1_neg]
      dsimp only [δ]
      linarith
    have hterm_lt : (δ / (1 - δ * Real.sqrt (s * ε 1)) - lam) * Real.sqrt (s * ε 1) < -6 := by
      have h1 : δ / (1 - δ * Real.sqrt (s * ε 1)) - lam ≤ -71 / 10 := by
        dsimp only [lam]; linarith
      nlinarith
    have hratio_lt : Real.sqrt (ε 1 / ε 2) < 2 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num [ε, errataSchedule]
    linarith
  have hγ2_eq : trigaGamma s δ lam ε 2 2 = 1 + trigaMu s δ lam ε 2 := trigaGamma_self s δ lam ε 2
  have hγ3_eq : trigaGamma s δ lam ε 2 3 =
      trigaGamma s δ lam ε 2 2 * (1 + trigaMu s δ lam ε 3) :=
    trigaGamma_succ s δ lam ε (by omega)
  have hγ_ratio : trigaGamma s δ lam ε 2 3 / trigaGamma s δ lam ε 2 2 < 0 := by
    rw [hγ3_eq, mul_div_cancel_left₀ _ (by rw [hγ2_eq]; exact hμ2.ne), hμ3]; norm_num
  have hγ_inv : trigaGamma s δ lam ε 2 2 / trigaGamma s δ lam ε 2 3 < 0 := by
    rw [hγ3_eq, div_mul_cancel_left₀ (by rw [hγ2_eq]; exact hμ2.ne), hμ3]; norm_num
  have hα2_neg : trigaAlpha s q δ ε 2 < 0 := by
    rw [trigaAlpha_def, show ε 2 = errataSchedule 2 from rfl, errataSqrt_two]
    norm_num [s, q, δ, errataSchedule]
  have hβ2_neg : trigaBeta s q δ ε 2 < 0 := by
    rw [trigaBeta_def, show ε 2 = errataSchedule 2 from rfl, errataSqrt_two]; norm_num [q, δ]
  refine ⟨hf_conv, hf_lip, hne, hε, by norm_num, htriga, hK0, hγ_ratio, ?_, ?_, ?_, ?_⟩
  · rw [hx0_star, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero]
    have hrhs : trigaGamma s δ lam ε 2 2 / trigaGamma s δ lam ε 2 3 *
        trigaStdEnergy f ε s q δ lam x 2 < 0 := by
      rw [hE2]; exact mul_neg_of_neg_of_pos hγ_inv (by norm_num)
    linarith
  · rw [hx2, hx0_star, hE2]
    have hdiv : (99 / 200 : ℝ) / trigaAlpha s q δ ε 2 < 0 :=
      div_neg_of_pos_of_neg (by norm_num) hα2_neg
    simp only [f]
    norm_num
    linarith
  · rw [hx2, hvisc (ε 2) (hε.pos (by norm_num)), sub_self, norm_zero, zero_pow two_ne_zero, hE2]
    have hdiv : 2 * (99 / 200 : ℝ) / (trigaAlpha s q δ ε 2 * ε 2) < 0 :=
      div_neg_of_pos_of_neg (by norm_num) (mul_neg_of_neg_of_pos hα2_neg (hε.pos (by norm_num)))
    linarith
  · rw [hx2, hx1, zero_sub, norm_neg, norm_one, one_pow, hE2]
    have hdiv : 2 * (99 / 200 : ℝ) / trigaBeta s q δ ε 2 < 0 :=
      div_neg_of_pos_of_neg (by norm_num) hβ2_neg
    linarith

end Erratum1

end

end Papers.arxiv_2601_23035
