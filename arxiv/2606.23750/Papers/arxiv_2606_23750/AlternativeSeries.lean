module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. R. Mane, "Power series for roots of a
   trinomial and Kummer-like identities for higher order hypergeometric series",
   arXiv:2606.23750v2, https://arxiv.org/abs/2606.23750. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_23750.TrinomialDefs
public import Papers.arxiv_2606_23750.DiscriminantSeriesCore
public import Papers.arxiv_2606_23750.DiscriminantSeriesOne
public import Papers.arxiv_2606_23750.FussCatalanRoots
public import Papers.arxiv_2606_23750.HypergeometricIdentities
import Mathlib.RingTheory.PowerSeries.Derivative

/-!
# Alternative discriminant series and Kummer-like transformations (Section 7)

This module formalizes Section 7 (`\section{Alternative series}`, `CC26_4.tex:963-1039`) of
S. R. Mane's trinomial-root paper (`arXiv:2606.23750v2`):

1. **Alternative root expression (`eq:r_express`)**: `trinomial_root_eq_neg_inv_mul`,
   `shiftedAlphaSeries`, `seriesG1_eq_one_add_alpha1_mul_X_mul_shiftedAlpha`,
   `seriesG1_root_pow_eq_shiftedAlpha` (repaired `CC26_4.tex:980`), and the concrete counterexample
   `section7_r_pow_missing_eta_witness` at `(n, p, q) = (3, 6, 2)`.
2. **Alternative series `G̃₁` and recurrence `α̃_k`**: `alphaTildeCoeff`, `seriesG1Tilde`,
   `(G̃₁)^n = shiftedAlphaSeries`, `(1 - X) * (G̃₁)^n = G₁^n`, and the exact binomial factorization
   `G̃₁ = (1 - X)^(-1/n) * G₁` via `negInvNBinomSeries` and its formal derivative ODE.
3. **Analytic convergence, root representation, and `G₁` vs. `G̃₁` witness**: `signedNthRoot`,
   open-disc evaluation `G̃₁(η) = (1 - η)^(-1/n) * G₁(η)`, root representations for odd and
   arbitrary `n ≥ 2`, and `section7_G1_vs_G1Tilde_witness` refuting the `CC26_4.tex:1005` typo.
4. **Kummer–Pfaff argument and prefactor matching (`eq:pref`)**: `section7_arg_match`,
   `section7_prefactor_pow_eq`, sign-exact odd/even prefactors, the general Kummer-like
   transformation `section7_fcHypergeometric_eq_kummer_seriesG1Tilde` for all `n ≥ 3`, the exact
   `n = 3` match `G̃₁(η) = ₂F₁(1/3, 5/6; 3/2; η)`, and numerical confirmation at `(p, q) = (6, 2)`.

All proofs use standard Lean axioms.
-/

public section

namespace Papers.arxiv_2606_23750

open scoped BigOperators Nat PowerSeries

/-! ### 1. Alternative Root Expression and Shifted Series -/

section ShiftedSeries

/-- Alternative root expression (`eq:r_express`, `CC26_4.tex:969`): for `p ≠ 0`, `r` is a root of
`x^n + p x + q = 0` if and only if `r = -(1 / p) * (q + r^n)`. -/
theorem trinomial_root_eq_neg_inv_mul {K : Type*} [Field K] {n : ℕ} {p q r : K} (hp : p ≠ 0) :
    (trinomialPoly n p q).eval r = 0 ↔ r = -(1 / p) * (q + r ^ n) := by
  rw [trinomialPoly_eval]
  constructor
  · intro h
    have hpr : p * r = -(q + r ^ n) := by linear_combination h
    calc
      r = (1 / p) * (p * r) := by field_simp [hp]
      _ = -(1 / p) * (q + r ^ n) := by rw [hpr]; ring
  · intro h
    have hpr : p * r = -(q + r ^ n) := by
      calc
        p * r = p * (-(1 / p) * (q + r ^ n)) := congrArg (p * ·) h
        _ = -(q + r ^ n) := by field_simp [hp]
    linear_combination hpr

/-- Shifted series `∑_{k=0}^∞ (α_{k+1} / α₁) X^k` factoring `G₁(X) - 1 = α₁ X S(X)`
(`CC26_4.tex:976,980`). -/
noncomputable def shiftedAlphaSeries (K : Type*) [Field K] (n : ℕ) : K⟦X⟧ :=
  PowerSeries.mk fun k ↦ alphaCoeff (K := K) n (k + 1) / alphaCoeff (K := K) n 1

/-- Coefficient of `X^k` in `shiftedAlphaSeries K n`. -/
@[simp] theorem coeff_shiftedAlphaSeries {K : Type*} [Field K] (n k : ℕ) :
    PowerSeries.coeff k (shiftedAlphaSeries K n) =
      alphaCoeff (K := K) n (k + 1) / alphaCoeff (K := K) n 1 := by
  simp [shiftedAlphaSeries]

/-- Constant term of `shiftedAlphaSeries K n` is `1` for `2 ≤ n` in characteristic zero. -/
@[simp] theorem constantCoeff_shiftedAlphaSeries {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (hn : 2 ≤ n) :
    PowerSeries.constantCoeff (shiftedAlphaSeries K n) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_shiftedAlphaSeries]
  exact div_self (by rw [alphaCoeff_one, neg_ne_zero]; exact discCoeff_ne_zero hn)

/-- Formal factorization `G₁ = 1 + α₁ X · shiftedAlphaSeries` (`CC26_4.tex:975-976`). -/
theorem seriesG1_eq_one_add_alpha1_mul_X_mul_shiftedAlpha (K : Type*) [Field K] [CharZero K]
    {n : ℕ} (hn : 2 ≤ n) :
    seriesG1 K n =
      1 + PowerSeries.C (alphaCoeff (K := K) n 1) * PowerSeries.X * shiftedAlphaSeries K n := by
  have hne : alphaCoeff (K := K) n 1 ≠ 0 := by
    rw [alphaCoeff_one, neg_ne_zero]
    exact discCoeff_ne_zero hn
  ext k
  cases k with
  | zero => simp [mul_assoc]
  | succ m =>
    rw [coeff_seriesG1, map_add, PowerSeries.coeff_one,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero m)), zero_add, mul_assoc,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, coeff_shiftedAlphaSeries,
      mul_div_cancel₀ _ hne]

private lemma ofReal_alphaCoeff (n k : ℕ) :
    ((alphaCoeff (K := ℝ) n k : ℝ) : ℂ) = alphaCoeff (K := ℂ) n k := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    rcases k with _ | _ | m
    · simp
    · rw [alphaCoeff_one, alphaCoeff_one, discCoeff_def, discCoeff_def]; push_cast; rfl
    · rw [alphaCoeff_add_two, alphaCoeff_add_two]
      have hd : ((discCoeff (K := ℝ) n : ℝ) : ℂ) = discCoeff (K := ℂ) n := by
        rw [discCoeff_def, discCoeff_def]; push_cast; rfl
      have hcongr :
          ((tailPowerCoeff (alphaCoeff (K := ℝ) n) n (m + 1) : ℝ) : ℂ) =
            tailPowerCoeff (alphaCoeff (K := ℂ) n) n (m + 1) := by
        rcases eq_or_ne m 0 with rfl | hm
        · simp
        · have h2 : 2 ≤ m + 1 := by omega
          rw [tailPowerCoeff_of_two_le _ _ h2, tailPowerCoeff_of_two_le _ _ h2]
          change Complex.ofRealHom _ = _
          rw [← Polynomial.coeff_map, Polynomial.map_pow]
          congr 3
          rw [truncPoly_def, truncPoly_def]
          change Polynomial.mapRingHom Complex.ofRealHom _ = _
          rw [map_sum]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [Finset.mem_range] at hi
          simp only [Polynomial.coe_mapRingHom, Polynomial.map_mul, Polynomial.map_C,
            Polynomial.map_pow, Polynomial.map_X, Complex.ofRealHom_eq_coe, ih i (by omega)]
      push_cast
      rw [hd, ih (m + 1) (by omega), hcongr]

private lemma map_ofReal_seriesG1 (n : ℕ) :
    PowerSeries.map Complex.ofRealHom (seriesG1 ℝ n) = seriesG1 ℂ n := by
  ext k; simpa using ofReal_alphaCoeff n k

private lemma map_ofReal_shiftedAlphaSeries (n : ℕ) :
    PowerSeries.map Complex.ofRealHom (shiftedAlphaSeries ℝ n) = shiftedAlphaSeries ℂ n := by
  ext k
  simp only [PowerSeries.coeff_map, coeff_shiftedAlphaSeries, map_div₀, Complex.ofRealHom_eq_coe,
    ofReal_alphaCoeff]

/-- Open-disc analyticity of `shiftedAlphaSeries ℝ n` and its complexification inherited from
`(seriesG1 ℝ n).OnOpenDisc R`. -/
theorem shiftedAlphaSeries_onOpenDisc {n : ℕ} {R : ℝ} (hG1 : (seriesG1 ℝ n).OnOpenDisc R) :
    (shiftedAlphaSeries ℝ n).OnOpenDisc R ∧
      (PowerSeries.map Complex.ofRealHom (shiftedAlphaSeries ℝ n)).OnOpenDisc R := by
  have hR : (shiftedAlphaSeries ℝ n).OnOpenDisc R := by
    rw [PowerSeries.onOpenDisc_iff] at hG1 ⊢
    intro r hr hrR
    have hrest := hG1 r hr hrR
    rw [PowerSeries.isRestricted_iff'] at hrest ⊢
    have hscaled :
        Filter.Tendsto
          (fun k ↦ (‖alphaCoeff (K := ℝ) n 1‖⁻¹ * r⁻¹) *
            (‖PowerSeries.coeff (k + 1) (seriesG1 ℝ n)‖ * r ^ (k + 1)))
          Filter.atTop (nhds 0) := by
      simpa using (hrest.comp (Filter.tendsto_add_atTop_nat 1)).const_mul
        (‖alphaCoeff (K := ℝ) n 1‖⁻¹ * r⁻¹)
    refine hscaled.congr fun k ↦ ?_
    rw [coeff_shiftedAlphaSeries, coeff_seriesG1, norm_div, pow_succ]
    field_simp [hr.ne']
  exact ⟨hR, hR.map Complex.ofRealHom (C := 1) (fun x ↦ by simp)⟩

/-- Analytic evaluation form of `CC26_4.tex:975-976`:
`-(q / p) * G₁(η) = -(1 / p) * (q + q * α₁ * η * shiftedAlphaSeries(η))`. -/
theorem seriesG1_evalAt_eq_one_add_shiftedAlpha {n : ℕ} (hn : 2 ≤ n) {R : ℝ}
    (hG1 : (seriesG1 ℝ n).OnOpenDisc R) (p q η : ℝ) (hη : |η| < R) :
    -(q / p) * (seriesG1 ℝ n).evalAt η =
      -(1 / p) * (q + q * alphaCoeff (K := ℝ) n 1 * η * (shiftedAlphaSeries ℝ n).evalAt η) := by
  have hS := (shiftedAlphaSeries_onOpenDisc hG1).1
  have hη' : ‖η‖ < R := by simpa [Real.norm_eq_abs] using hη
  have hCX : (PowerSeries.C (alphaCoeff (K := ℝ) n 1) * PowerSeries.X).OnOpenDisc R :=
    (PowerSeries.onOpenDisc_C _).mul PowerSeries.onOpenDisc_X
  have hev : (seriesG1 ℝ n).evalAt η =
      1 + alphaCoeff (K := ℝ) n 1 * η * (shiftedAlphaSeries ℝ n).evalAt η := by
    rw [seriesG1_eq_one_add_alpha1_mul_X_mul_shiftedAlpha ℝ hn,
      PowerSeries.OnOpenDisc.evalAt_add PowerSeries.onOpenDisc_one (hCX.mul hS) hη',
      PowerSeries.evalAt_one, PowerSeries.OnOpenDisc.evalAt_mul hCX hS hη',
      PowerSeries.OnOpenDisc.evalAt_mul (PowerSeries.onOpenDisc_C _) PowerSeries.onOpenDisc_X hη',
      PowerSeries.evalAt_C, PowerSeries.evalAt_X]
    simp
  rw [hev]
  ring

private lemma seriesG1_evalAt_complex_eq_one_add_shiftedAlpha {n : ℕ} (hn : 2 ≤ n) {R : ℝ}
    (hG1 : (seriesG1 ℝ n).OnOpenDisc R) (p q η : ℂ) (hη : ‖η‖ < R) :
    -(q / p) * (PowerSeries.map Complex.ofRealHom (seriesG1 ℝ n)).evalAt η =
      -(1 / p) * (q + q * alphaCoeff (K := ℂ) n 1 * η *
        (PowerSeries.map Complex.ofRealHom (shiftedAlphaSeries ℝ n)).evalAt η) := by
  have hS := (shiftedAlphaSeries_onOpenDisc hG1).2
  rw [map_ofReal_shiftedAlphaSeries] at hS
  rw [map_ofReal_seriesG1, map_ofReal_shiftedAlphaSeries]
  have hCX : (PowerSeries.C (alphaCoeff (K := ℂ) n 1) * PowerSeries.X).OnOpenDisc R :=
    (PowerSeries.onOpenDisc_C _).mul PowerSeries.onOpenDisc_X
  have hev : (seriesG1 ℂ n).evalAt η =
      1 + alphaCoeff (K := ℂ) n 1 * η * (shiftedAlphaSeries ℂ n).evalAt η := by
    rw [seriesG1_eq_one_add_alpha1_mul_X_mul_shiftedAlpha ℂ hn,
      PowerSeries.OnOpenDisc.evalAt_add PowerSeries.onOpenDisc_one (hCX.mul hS) hη,
      PowerSeries.evalAt_one, PowerSeries.OnOpenDisc.evalAt_mul hCX hS hη,
      PowerSeries.OnOpenDisc.evalAt_mul (PowerSeries.onOpenDisc_C _) PowerSeries.onOpenDisc_X hη,
      PowerSeries.evalAt_C, PowerSeries.evalAt_X]
    simp
  rw [hev]
  ring

private lemma root_pow_eq_shiftedAlpha_of_eval_zero_real {n : ℕ} (hn : 2 ≤ n) {R : ℝ}
    (hG1 : (seriesG1 ℝ n).OnOpenDisc R) {p q η : ℝ} (hp : p ≠ 0) (hη : |η| < R)
    (hroot : (trinomialPoly n p q).eval (-(q / p) * (seriesG1 ℝ n).evalAt η) = 0) :
    (-(q / p) * (seriesG1 ℝ n).evalAt η) ^ n =
      q * alphaCoeff (K := ℝ) n 1 * η * (shiftedAlphaSeries ℝ n).evalAt η := by
  have heq := ((trinomial_root_eq_neg_inv_mul hp).mp hroot).symm.trans
    (seriesG1_evalAt_eq_one_add_shiftedAlpha hn hG1 p q η hη)
  exact add_left_cancel (mul_left_cancel₀ (neg_ne_zero.mpr (one_div_ne_zero hp)) heq)

private lemma seriesG1_eval_trinomial_of_res {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (hn : 2 ≤ n) {p q y : K} (hp : p ≠ 0) (hD : trinomialDiscriminant n p q ≠ 0)
    (h1m : 1 - etaParam n p q ≠ 0)
    (hres : -discCoeff n * etaParam n p q * y ^ n - (1 - etaParam n p q) * (y - 1) = 0) :
    (trinomialPoly n p q).eval (-(q / p) * y) = 0 := by
  set η : K := etaParam n p q
  have hqpow := signed_q_pow_div_p_pow_eq_etaParam (by omega : 1 ≤ n)
    (Nat.cast_ne_zero.mpr (by omega)) hD h1m
  have hmul : (-(q / p) * y) ^ n = (-1 : K) ^ n * q ^ n / p ^ n * y ^ n := by
    rw [mul_pow, neg_eq_neg_one_mul (q / p), mul_pow, div_pow]; ring
  rw [trinomialPoly_eval, hmul, hqpow]
  have hcancel :
      (-q * discCoeff n * (η / (1 - η))) * y ^ n + p * (-(q / p) * y) + q =
        (q / (1 - η)) * (-discCoeff n * η * y ^ n - (1 - η) * (y - 1)) := by
    field_simp [hp, h1m]; ring
  rw [hcancel, hres, mul_zero]

/-- Repaired `n`-th power identity (`CC26_4.tex:980`, restoring the missing factor `η`) over both
`ℝ` and `ℂ`: on an open disc `R > 0`, `r^n = q * α₁ * η * shiftedAlphaSeries(η)` for the
trinomial root `r = -(q / p) * G₁(η)`. -/
theorem seriesG1_root_pow_eq_shiftedAlpha {n : ℕ} (hn : 2 ≤ n) :
    ∃ R : ℝ, 0 < R ∧ (seriesG1 ℝ n).OnOpenDisc R ∧ (shiftedAlphaSeries ℝ n).OnOpenDisc R ∧
      (PowerSeries.map Complex.ofRealHom (seriesG1 ℝ n)).OnOpenDisc R ∧
      (PowerSeries.map Complex.ofRealHom (shiftedAlphaSeries ℝ n)).OnOpenDisc R ∧
      (∀ {p q : ℝ}, p ≠ 0 → trinomialDiscriminant n p q ≠ 0 → |etaParam n p q| < R →
        (-(q / p) * (seriesG1 ℝ n).evalAt (etaParam n p q)) ^ n =
          q * alphaCoeff (K := ℝ) n 1 * etaParam n p q *
            (shiftedAlphaSeries ℝ n).evalAt (etaParam n p q)) ∧
      (∀ {p q : ℂ}, p ≠ 0 → trinomialDiscriminant n p q ≠ 0 → ‖etaParam n p q‖ < R →
        (-(q / p) *
            (PowerSeries.map Complex.ofRealHom (seriesG1 ℝ n)).evalAt (etaParam n p q)) ^ n =
          q * alphaCoeff (K := ℂ) n 1 * etaParam n p q *
            (PowerSeries.map Complex.ofRealHom (shiftedAlphaSeries ℝ n)).evalAt
              (etaParam n p q)) := by
  obtain ⟨R, hR, hG1R, hG1C, hresR, hresC⟩ := seriesG1_onOpenDisc_and_residual n
  obtain ⟨hSR, hSC⟩ := shiftedAlphaSeries_onOpenDisc hG1R
  refine ⟨R, hR, hG1R, hSR, hG1C, hSC, ?_, ?_⟩
  · intro p q hp hD hη
    have h1m : 1 - etaParam n p q ≠ 0 := by
      rw [one_sub_etaParam_eq_etaHatParam hD, etaHatParam_def]
      exact div_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num))
        (pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega)))) (pow_ne_zero _ hp)) hD
    exact root_pow_eq_shiftedAlpha_of_eval_zero_real hn hG1R hp hη
      (seriesG1_eval_trinomial_of_res hn hp hD h1m (hresR _ hη))
  · intro p q hp hD hη
    have h1m : 1 - etaParam n p q ≠ 0 := by
      rw [one_sub_etaParam_eq_etaHatParam hD, etaHatParam_def]
      exact div_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num))
        (pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega)))) (pow_ne_zero _ hp)) hD
    have hroot := seriesG1_eval_trinomial_of_res hn hp hD h1m (hresC _ hη)
    have heq := ((trinomial_root_eq_neg_inv_mul hp).mp hroot).symm.trans
      (seriesG1_evalAt_complex_eq_one_add_shiftedAlpha hn hG1R p q (etaParam n p q) hη)
    exact add_left_cancel (mul_left_cancel₀ (neg_ne_zero.mpr (one_div_ne_zero hp)) heq)

/-- Concrete witness refuting the missing `η` factor in `CC26_4.tex:980` at `(n, p, q) = (3, 6, 2)`:
the repaired identity `r^3 = q * α₁ * η * shiftedAlphaSeries(η)` holds, whereas the printed
formula without `η` fails. -/
theorem section7_r_pow_missing_eta_witness :
    let p : ℝ := 6
    let q : ℝ := 2
    let η : ℝ := etaParam 3 p q
    let r : ℝ := -(q / p) * (seriesG1 ℝ 3).evalAt η
    |η| < 1 / 8 ∧ (seriesG1 ℝ 3).OnOpenDisc (1 / 8) ∧
      (shiftedAlphaSeries ℝ 3).OnOpenDisc (1 / 8) ∧
      r ^ 3 = q * alphaCoeff (K := ℝ) 3 1 * η * (shiftedAlphaSeries ℝ 3).evalAt η ∧
      r ^ 3 ≠ q * alphaCoeff (K := ℝ) 3 1 * (shiftedAlphaSeries ℝ 3).evalAt η := by
  intro p q η r
  rcases fc_example_six_two with ⟨_, _, _, _, _, _, _, _, _, _, _, _,
    hG1, hη, _, _, _, _, heq_r, _, _, hroot, _, _, happrox, _, _⟩
  rw [← heq_r] at hroot happrox
  have hS := (shiftedAlphaSeries_onOpenDisc hG1).1
  have hpow := root_pow_eq_shiftedAlpha_of_eval_zero_real (by norm_num) hG1 (by norm_num) hη hroot
  have hr_ne : r ≠ 0 := by
    dsimp only [r, p, q, η]
    rcases abs_sub_lt_iff.mp happrox with ⟨_, hlt⟩
    linarith
  have hη_ne : η ≠ 1 := by
    dsimp only [η, p, q]; rw [etaParam_def, trinomialDiscriminant_def]; norm_num
  have hneq : r ^ 3 ≠ q * alphaCoeff (K := ℝ) 3 1 * (shiftedAlphaSeries ℝ 3).evalAt η := by
    intro hbad
    have hfac : r ^ 3 * (1 - η) = 0 := by
      have : r ^ 3 = r ^ 3 * η := by
        calc
          r ^ 3 = q * alphaCoeff (K := ℝ) 3 1 * η * (shiftedAlphaSeries ℝ 3).evalAt η := hpow
          _ = (q * alphaCoeff (K := ℝ) 3 1 * (shiftedAlphaSeries ℝ 3).evalAt η) * η := by ring
          _ = r ^ 3 * η := by rw [← hbad]
      linarith
    rcases mul_eq_zero.mp hfac with hr3 | h1m
    · exact hr_ne (eq_zero_of_pow_eq_zero hr3)
    · exact hη_ne (by linarith)
  exact ⟨hη, hG1, hS, hpow, hneq⟩

end ShiftedSeries

/-! ### 2. Alternative Series `G̃₁`, Recurrence `α̃_k`, and Binomial Factorization -/

section AlternativePowerSeries

/-- Recurrence coefficients `α̃_k` of the alternative series `G̃₁(X) = 1 + ∑_{k ≥ 1} α̃_k X^k`
satisfying `(G̃₁)^n = shiftedAlphaSeries` (`CC26_4.tex:988-1003`). -/
noncomputable def alphaTildeCoeff {K : Type*} [Field K] (n : ℕ) : ℕ → K
  | 0 => 1
  | 1 => (alphaCoeff (K := K) n 2 / alphaCoeff (K := K) n 1) / (n : K)
  | k + 2 =>
    (alphaCoeff (K := K) n (k + 3) / alphaCoeff (K := K) n 1 -
      tailPowerCoeff (fun m ↦ if _ : m < k + 2 then alphaTildeCoeff n m else 0) n (k + 2)) /
      (n : K)
termination_by k => k

/-- Value of `alphaTildeCoeff` at `k = 0` (`CC26_4.tex:1001`). -/
@[simp] theorem alphaTildeCoeff_zero {K : Type*} [Field K] (n : ℕ) :
    alphaTildeCoeff (K := K) n 0 = 1 := by
  rw [alphaTildeCoeff]

/-- Value of `alphaTildeCoeff` at `k = 1` (`CC26_4.tex:1001`). -/
theorem alphaTildeCoeff_one {K : Type*} [Field K] (n : ℕ) :
    alphaTildeCoeff (K := K) n 1 =
      (alphaCoeff (K := K) n 2 / alphaCoeff (K := K) n 1) / (n : K) := by
  rw [alphaTildeCoeff]

/-- Recurrence relation for `alphaTildeCoeff` at `k + 2` via `tailPowerCoeff`
(`CC26_4.tex:1003`). -/
theorem alphaTildeCoeff_add_two {K : Type*} [Field K] (n k : ℕ) :
    alphaTildeCoeff (K := K) n (k + 2) =
      (alphaCoeff (K := K) n (k + 3) / alphaCoeff (K := K) n 1 -
        tailPowerCoeff (alphaTildeCoeff (K := K) n) n (k + 2)) / (n : K) := by
  rw [alphaTildeCoeff]
  have hcongr :
      tailPowerCoeff
          (fun m ↦ if _ : m < k + 2 then alphaTildeCoeff (K := K) n m else 0) n (k + 2) =
        tailPowerCoeff (alphaTildeCoeff (K := K) n) n (k + 2) :=
    tailPowerCoeff_congr fun m hm ↦ by simp [hm]
  rw [hcongr]

/-- Multinomial-partition form of the recurrence for `alphaTildeCoeff` at `k + 2` matching
`CC26_4.tex:999,1003`. -/
theorem alphaTildeCoeff_add_two_eq_multinomialPartitionSum {K : Type*} [Field K] (n k : ℕ) :
    alphaTildeCoeff (K := K) n (k + 2) =
      (alphaCoeff (K := K) n (k + 3) / alphaCoeff (K := K) n 1 -
        multinomialPartitionSum (alphaTildeCoeff (K := K) n) n (k + 2)) / (n : K) := by
  rw [alphaTildeCoeff_add_two,
    multinomialPartitionSum_eq_tailPowerCoeff (alphaTildeCoeff_zero n) n (by omega : 1 ≤ k + 2)]

/-- Simplified formula `α̃₁ = 1 / n - discCoeff n` for `2 ≤ n` in characteristic zero. -/
theorem alphaTildeCoeff_one_eq {K : Type*} [Field K] [CharZero K] {n : ℕ} (hn : 2 ≤ n) :
    alphaTildeCoeff (K := K) n 1 = 1 / (n : K) - discCoeff n := by
  rw [alphaTildeCoeff_one, alphaCoeff_add_two, tailPowerCoeff_one, mul_zero, sub_zero]
  have ha1 : alphaCoeff (K := K) n 1 ≠ 0 := by
    rw [alphaCoeff_one, neg_ne_zero]; exact discCoeff_ne_zero hn
  have hn0 : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [mul_div_cancel_right₀ _ ha1]
  field_simp [hn0]

private lemma tailPowerCoeff_two_two {K : Type*} [Field K] (a : ℕ → K) (ha0 : a 0 = 1) :
    tailPowerCoeff a 2 2 = a 1 ^ 2 := by
  rw [tailPowerCoeff_of_two_le _ _ le_rfl, truncPoly_def, Finset.sum_range_succ,
    Finset.sum_range_one, ha0]
  have hexp :
      (Polynomial.C (1 : K) * Polynomial.X ^ 0 + Polynomial.C (a 1) * Polynomial.X ^ 1) ^ 2 =
        1 + Polynomial.C (2 * a 1) * Polynomial.X + Polynomial.C (a 1 ^ 2) * Polynomial.X ^ 2 := by
    simp only [map_one, pow_zero, mul_one, pow_one, map_mul, map_ofNat, Polynomial.C_pow]
    ring
  rw [hexp]
  simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul_X,
    Polynomial.coeff_C_mul_X_pow]
  norm_num

private lemma tailPowerCoeff_three_two {K : Type*} [Field K] (a : ℕ → K) (ha0 : a 0 = 1) :
    tailPowerCoeff a 3 2 = 3 * a 1 ^ 2 := by
  rw [tailPowerCoeff_of_two_le _ _ le_rfl, truncPoly_def, Finset.sum_range_succ,
    Finset.sum_range_one, ha0]
  have hexp :
      (Polynomial.C (1 : K) * Polynomial.X ^ 0 + Polynomial.C (a 1) * Polynomial.X ^ 1) ^ 3 =
        1 + Polynomial.C (3 * a 1) * Polynomial.X +
          Polynomial.C (3 * a 1 ^ 2) * Polynomial.X ^ 2 +
          Polynomial.C (a 1 ^ 3) * Polynomial.X ^ 3 := by
    simp only [map_one, pow_zero, mul_one, pow_one, map_mul, map_ofNat, Polynomial.C_pow]
    ring
  rw [hexp]
  simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul_X,
    Polynomial.coeff_C_mul_X_pow]
  norm_num

/-- Explicit `n = 2` values of `alphaTildeCoeff`: `α̃₁ = 1 / 4`, `α̃₂ = 1 / 8`. -/
theorem alphaTildeCoeff_two_values {K : Type*} [Field K] [CharZero K] :
    alphaTildeCoeff (K := K) 2 1 = 1 / 4 ∧ alphaTildeCoeff (K := K) 2 2 = 1 / 8 := by
  obtain ⟨ha1, _, ha3⟩ := alphaCoeff_two_values (K := K)
  have ht1 : alphaTildeCoeff (K := K) 2 1 = 1 / 4 := by
    rw [alphaTildeCoeff_one_eq (by norm_num), discCoeff_two]; norm_num
  have ht2 : alphaTildeCoeff (K := K) 2 2 = 1 / 8 := by
    rw [alphaTildeCoeff_add_two, tailPowerCoeff_two_two _ (alphaTildeCoeff_zero 2), ha1, ha3, ht1]
    norm_num
  exact ⟨ht1, ht2⟩

/-- Explicit `n = 3` values of `alphaTildeCoeff`: `α̃₁ = 5 / 27`, `α̃₂ = 22 / 243`. -/
theorem alphaTildeCoeff_three_values {K : Type*} [Field K] [CharZero K] :
    alphaTildeCoeff (K := K) 3 1 = 5 / 27 ∧ alphaTildeCoeff (K := K) 3 2 = 22 / 243 := by
  have ha1 : alphaCoeff (K := K) 3 1 = -4 / 27 := by rw [alphaCoeff_one, discCoeff_three]; ring
  have ha2 : alphaCoeff (K := K) 3 2 = -20 / 243 := by
    rw [alphaCoeff_add_two, ha1, tailPowerCoeff_one, discCoeff_three]; norm_num
  have ha3 : alphaCoeff (K := K) 3 3 = -364 / 6561 := by
    rw [alphaCoeff_add_two, ha2, tailPowerCoeff_three_two _ (alphaCoeff_zero 3), ha1,
      discCoeff_three]
    norm_num
  have ht1 : alphaTildeCoeff (K := K) 3 1 = 5 / 27 := by
    rw [alphaTildeCoeff_one_eq (by norm_num), discCoeff_three]; norm_num
  have ht2 : alphaTildeCoeff (K := K) 3 2 = 22 / 243 := by
    rw [alphaTildeCoeff_add_two, tailPowerCoeff_three_two _ (alphaTildeCoeff_zero 3), ha1, ha3, ht1]
    norm_num
  exact ⟨ht1, ht2⟩

/-- Alternative formal power series `G̃₁(X) = 1 + ∑_{k ≥ 1} α̃_k X^k` (`CC26_4.tex:984,988`). -/
noncomputable def seriesG1Tilde (K : Type*) [Field K] (n : ℕ) : K⟦X⟧ :=
  PowerSeries.mk (alphaTildeCoeff n)

/-- Coefficient of `X^k` in `seriesG1Tilde K n`. -/
@[simp] theorem coeff_seriesG1Tilde {K : Type*} [Field K] (n k : ℕ) :
    PowerSeries.coeff k (seriesG1Tilde K n) = alphaTildeCoeff (K := K) n k := by
  simp [seriesG1Tilde]

/-- Constant term of `seriesG1Tilde K n` is `1`. -/
@[simp] theorem constantCoeff_seriesG1Tilde (K : Type*) [Field K] (n : ℕ) :
    PowerSeries.constantCoeff (seriesG1Tilde K n) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_seriesG1Tilde, alphaTildeCoeff_zero]

/-- Formal `n`-th power identity `(G̃₁)^n = shiftedAlphaSeries` (`CC26_4.tex:984,992`). -/
theorem seriesG1Tilde_pow_eq_shiftedAlpha (K : Type*) [Field K] [CharZero K] {n : ℕ}
    (hn : 2 ≤ n) :
    seriesG1Tilde K n ^ n = shiftedAlphaSeries K n := by
  have hn0 : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h0 : PowerSeries.constantCoeff (seriesG1Tilde K n) = 1 := constantCoeff_seriesG1Tilde K n
  ext k
  rcases k with _ | _ | m
  · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow, h0, one_pow,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_shiftedAlphaSeries hn]
  · rw [coeff_pow_eq_nsmul_add_tail h0 n (by omega : 1 ≤ 1), coeff_seriesG1Tilde,
      alphaTildeCoeff_one, tailPowerCoeff_one, add_zero, mul_div_cancel₀ _ hn0,
      coeff_shiftedAlphaSeries]
  · rw [coeff_pow_eq_nsmul_add_tail h0 n (by omega : 1 ≤ m + 2), coeff_seriesG1Tilde,
      alphaTildeCoeff_add_two, coeff_shiftedAlphaSeries]
    have hcongr :
        tailPowerCoeff (fun i ↦ PowerSeries.coeff i (seriesG1Tilde K n)) n (m + 2) =
          tailPowerCoeff (alphaTildeCoeff (K := K) n) n (m + 2) :=
      tailPowerCoeff_congr fun i _ ↦ coeff_seriesG1Tilde n i
    rw [hcongr, mul_div_cancel₀ _ hn0, sub_add_cancel]

/-- Formal algebraic relation `(1 - X) * (G̃₁)^n = (G₁)^n` for `2 ≤ n` in characteristic zero. -/
theorem one_sub_X_mul_seriesG1Tilde_pow_eq (K : Type*) [Field K] [CharZero K] {n : ℕ}
    (hn : 2 ≤ n) :
    (1 - PowerSeries.X) * seriesG1Tilde K n ^ n = seriesG1 K n ^ n := by
  have hres := implicitResidual_seriesG1_sub_one K n
  rw [implicitResidual_apply, add_sub_cancel] at hres
  have hrel :
      PowerSeries.C (-discCoeff (K := K) n) * PowerSeries.X * seriesG1 K n ^ n =
        (1 - PowerSeries.X) * (seriesG1 K n - 1) := by
    have hsimp :
        PowerSeries.C (-discCoeff (K := K) n) * PowerSeries.X * seriesG1 K n ^ n -
            (1 - PowerSeries.X) * (seriesG1 K n - 1) = 0 := by
      rw [← hres]
      simp only [PowerSeries.smul_eq_C_mul, map_sub, map_one, map_mul, map_natCast, map_neg,
        map_zero, zero_add]
      ring
    exact sub_eq_zero.mp hsimp
  have hsub :
      seriesG1 K n - 1 =
        PowerSeries.C (-discCoeff (K := K) n) * PowerSeries.X * seriesG1Tilde K n ^ n := by
    rw [seriesG1Tilde_pow_eq_shiftedAlpha K hn, ← alphaCoeff_one,
      seriesG1_eq_one_add_alpha1_mul_X_mul_shiftedAlpha K hn, add_sub_cancel_left]
  rw [hsub] at hrel
  have hCX_ne : PowerSeries.C (-discCoeff (K := K) n) * PowerSeries.X ≠ 0 := by
    intro hzero
    have h1 := congrArg (PowerSeries.coeff 1) hzero
    simp only [PowerSeries.coeff_C_mul, PowerSeries.coeff_X, ↓reduceIte, mul_one, map_zero,
      neg_eq_zero] at h1
    exact discCoeff_ne_zero hn h1
  refine mul_left_cancel₀ hCX_ne ?_
  calc
    PowerSeries.C (-discCoeff (K := K) n) * PowerSeries.X *
        ((1 - PowerSeries.X) * seriesG1Tilde K n ^ n)
      = (1 - PowerSeries.X) *
          (PowerSeries.C (-discCoeff (K := K) n) * PowerSeries.X * seriesG1Tilde K n ^ n) := by
        ring
    _ = PowerSeries.C (-discCoeff (K := K) n) * PowerSeries.X * seriesG1 K n ^ n := hrel.symm

/-- Formal binomial series `(1 - X)^(-1/n) = ∑_{k=0}^∞ (1/n)_k / k! · X^k`. -/
noncomputable def negInvNBinomSeries (K : Type*) [Field K] (n : ℕ) : K⟦X⟧ :=
  PowerSeries.mk fun k ↦ (ascPochhammer K k).eval (1 / (n : K)) / (k.factorial : K)

/-- Coefficient of `X^k` in `negInvNBinomSeries K n`. -/
@[simp] theorem coeff_negInvNBinomSeries {K : Type*} [Field K] (n k : ℕ) :
    PowerSeries.coeff k (negInvNBinomSeries K n) =
      (ascPochhammer K k).eval (1 / (n : K)) / (k.factorial : K) := by
  simp [negInvNBinomSeries]

/-- Constant term of `negInvNBinomSeries K n` is `1`. -/
@[simp] theorem constantCoeff_negInvNBinomSeries (K : Type*) [Field K] (n : ℕ) :
    PowerSeries.constantCoeff (negInvNBinomSeries K n) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_negInvNBinomSeries]; simp

private lemma one_sub_X_mul_derivative_negInvNBinomSeries (K : Type*) [Field K] [CharZero K]
    (n : ℕ) :
    (1 - PowerSeries.X) * PowerSeries.derivative (negInvNBinomSeries K n) =
      PowerSeries.C (1 / (n : K)) * negInvNBinomSeries K n := by
  have hstep : ∀ m : ℕ,
      ((m + 1 : ℕ) : K) * PowerSeries.coeff (m + 1) (negInvNBinomSeries K n) =
        (1 / (n : K) + (m : K)) * PowerSeries.coeff m (negInvNBinomSeries K n) := by
    intro m
    rw [coeff_negInvNBinomSeries, coeff_negInvNBinomSeries, ascPochhammer_succ_eval,
      Nat.factorial_succ, Nat.cast_mul]
    have hm1 : ((m + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    have hmf : (m.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    field_simp [hm1, hmf]
  ext k
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_C_mul]
  cases k with
  | zero =>
    rw [PowerSeries.coeff_zero_X_mul, sub_zero, PowerSeries.coeff_derivative]
    simp [zero_add]
  | succ m =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, PowerSeries.coeff_derivative]
    have h1 := hstep (m + 1)
    push_cast at h1 ⊢
    linear_combination h1

/-- Formal binomial power identity `(1 - X) * (negInvNBinomSeries K n)^n = 1` for `1 ≤ n`
in characteristic zero, proved via the formal derivative ODE. -/
theorem one_sub_X_mul_negInvNBinomSeries_pow (K : Type*) [Field K] [CharZero K] {n : ℕ}
    (hn : 1 ≤ n) :
    (1 - PowerSeries.X) * negInvNBinomSeries K n ^ n = 1 := by
  set f : K⟦X⟧ := negInvNBinomSeries K n
  have hode := one_sub_X_mul_derivative_negInvNBinomSeries K n
  have hn0 : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  apply PowerSeries.derivative.ext
  · rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_sub, PowerSeries.derivative_one,
      PowerSeries.derivative_X, PowerSeries.derivative_pow]
    have hpow : f ^ (n - 1) * f = f ^ n := by rw [← pow_succ, Nat.sub_add_cancel hn]
    have hCn : (n : K⟦X⟧) * PowerSeries.C (1 / (n : K)) = 1 := by
      rw [← map_natCast PowerSeries.C n, ← map_mul, mul_one_div_cancel hn0, map_one]
    calc
      (1 - PowerSeries.X) * ((n : K⟦X⟧) * f ^ (n - 1) * PowerSeries.derivative f) +
          f ^ n * (0 - 1)
        = (n : K⟦X⟧) * f ^ (n - 1) * ((1 - PowerSeries.X) * PowerSeries.derivative f) - f ^ n := by
          ring
      _ = ((n : K⟦X⟧) * PowerSeries.C (1 / (n : K))) * (f ^ (n - 1) * f) - f ^ n := by
          rw [hode]; ring
      _ = 0 := by rw [hCn, hpow, one_mul, sub_self]
  · simp [f]

private lemma powerSeries_eq_of_pow_eq {K : Type*} [Field K] [CharZero K] {n : ℕ} (hn : 1 ≤ n)
    {A B : K⟦X⟧} (hA0 : PowerSeries.constantCoeff A = 1) (hB0 : PowerSeries.constantCoeff B = 1)
    (hpow : A ^ n = B ^ n) : A = B := by
  have hn0 : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  ext k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    rcases k with _ | m
    · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, hA0, hB0]
    · have hc := congrArg (PowerSeries.coeff (m + 1)) hpow
      rw [coeff_pow_eq_nsmul_add_tail hA0 n (Nat.succ_pos m),
        coeff_pow_eq_nsmul_add_tail hB0 n (Nat.succ_pos m),
        tailPowerCoeff_congr fun i hi ↦ ih i hi] at hc
      exact mul_left_cancel₀ hn0 (add_right_cancel hc)

/-- Formal factorization `G̃₁ = (1 - X)^(-1/n) * G₁` for `2 ≤ n` in characteristic zero. -/
theorem seriesG1Tilde_eq_negInvNBinomSeries_mul_seriesG1 (K : Type*) [Field K] [CharZero K]
    {n : ℕ} (hn : 2 ≤ n) :
    seriesG1Tilde K n = negInvNBinomSeries K n * seriesG1 K n := by
  have h1 := one_sub_X_mul_seriesG1Tilde_pow_eq K hn
  have h2 := one_sub_X_mul_negInvNBinomSeries_pow K (by omega : 1 ≤ n)
  have hpow : seriesG1Tilde K n ^ n = (negInvNBinomSeries K n * seriesG1 K n) ^ n := by
    calc
      seriesG1Tilde K n ^ n
        = ((1 - PowerSeries.X) * negInvNBinomSeries K n ^ n) * seriesG1Tilde K n ^ n := by
          rw [h2, one_mul]
      _ = negInvNBinomSeries K n ^ n * ((1 - PowerSeries.X) * seriesG1Tilde K n ^ n) := by ring
      _ = (negInvNBinomSeries K n * seriesG1 K n) ^ n := by rw [h1, mul_pow]
  exact powerSeries_eq_of_pow_eq (by omega : 1 ≤ n) (constantCoeff_seriesG1Tilde K n)
    (by simp) hpow

private lemma coeff_negInvNBinomSeries_real_bounds {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    0 ≤ PowerSeries.coeff k (negInvNBinomSeries ℝ n) ∧
      PowerSeries.coeff k (negInvNBinomSeries ℝ n) ≤ 1 := by
  induction k with
  | zero => simp
  | succ m ih =>
    have hstep :
        PowerSeries.coeff (m + 1) (negInvNBinomSeries ℝ n) =
          ((1 / (n : ℝ) + (m : ℝ)) / ((m + 1 : ℕ) : ℝ)) *
            PowerSeries.coeff m (negInvNBinomSeries ℝ n) := by
      rw [coeff_negInvNBinomSeries, coeff_negInvNBinomSeries, ascPochhammer_succ_eval,
        Nat.factorial_succ, Nat.cast_mul]
      have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      have hmf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      field_simp [hm1, hmf]
    have hinv_le : 1 / (n : ℝ) ≤ 1 :=
      div_le_one_of_le₀ (by exact_mod_cast hn) (by positivity)
    have hratio_le : (1 / (n : ℝ) + (m : ℝ)) / ((m + 1 : ℕ) : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]; push_cast; linarith
    rw [hstep]
    exact ⟨mul_nonneg (by positivity) ih.1,
      (mul_le_mul hratio_le ih.2 ih.1 zero_le_one).trans_eq (one_mul 1)⟩

/-- Open unit-disc convergence of `negInvNBinomSeries ℝ n` and its complexification for `1 ≤ n`. -/
theorem negInvNBinomSeries_onOpenDisc {n : ℕ} (hn : 1 ≤ n) :
    (negInvNBinomSeries ℝ n).OnOpenDisc 1 ∧
      (PowerSeries.map Complex.ofRealHom (negInvNBinomSeries ℝ n)).OnOpenDisc 1 := by
  have hR : (negInvNBinomSeries ℝ n).OnOpenDisc 1 := by
    refine PowerSeries.onOpenDisc_of_bddAbove_norm_coeff ⟨1, ?_⟩
    rintro _ ⟨k, rfl⟩
    obtain ⟨h0, h1⟩ := coeff_negInvNBinomSeries_real_bounds hn k
    dsimp only
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    exact h1
  exact ⟨hR, hR.map Complex.ofRealHom (C := 1) (fun x ↦ by simp)⟩

private lemma map_ofReal_negInvNBinomSeries (n : ℕ) :
    PowerSeries.map Complex.ofRealHom (negInvNBinomSeries ℝ n) = negInvNBinomSeries ℂ n := by
  ext k
  simp only [PowerSeries.coeff_map, coeff_negInvNBinomSeries, map_div₀, map_natCast]
  congr 1
  have hmap : Polynomial.map Complex.ofRealHom (ascPochhammer ℝ k) = ascPochhammer ℂ k := by
    induction k with
    | zero => simp
    | succ m ih =>
      rw [ascPochhammer_succ_right, ascPochhammer_succ_right, Polynomial.map_mul, ih]
      simp
  rw [← Polynomial.eval_map_apply, hmap]
  simp

/-- Analytic evaluation of `negInvNBinomSeries` on the open complex unit disc:
`negInvNBinomSeries(η) = (1 - η)^(-(1 / n))` for `‖η‖ < 1`. -/
theorem evalAt_negInvNBinomSeries_complex {n : ℕ} (hn : 1 ≤ n) {η : ℂ} (hη : ‖η‖ < 1) :
    (PowerSeries.map Complex.ofRealHom (negInvNBinomSeries ℝ n)).evalAt η =
      (1 - η) ^ (-(1 / (n : ℂ))) := by
  have h1 := PowerSeries.OnOpenDisc.hasSum_evalAt (negInvNBinomSeries_onOpenDisc hn).2 hη
  have h2 := Complex.hasSum_one_sub_cpow_neg (1 / (n : ℂ)) hη
  have hfun :
      (fun k ↦ PowerSeries.coeff k (PowerSeries.map Complex.ofRealHom (negInvNBinomSeries ℝ n)) •
          η ^ k) =
        fun k ↦ (ascPochhammer ℂ k).eval (1 / (n : ℂ)) / (k.factorial : ℂ) * η ^ k := by
    ext k; rw [map_ofReal_negInvNBinomSeries, coeff_negInvNBinomSeries, smul_eq_mul]
  rw [hfun] at h1
  exact h1.unique h2

/-- Analytic evaluation of `negInvNBinomSeries` on `(-1, 1)`:
`negInvNBinomSeries(η) = (1 - η)^(-(1 / n))` for `|η| < 1`. -/
theorem evalAt_negInvNBinomSeries_real {n : ℕ} (hn : 1 ≤ n) {η : ℝ} (hη : |η| < 1) :
    (negInvNBinomSeries ℝ n).evalAt η = (1 - η) ^ (-(1 / (n : ℝ))) := by
  apply Complex.ofReal_injective
  have hηR : ‖η‖ < 1 := by simpa [Real.norm_eq_abs] using hη
  have hηC : ‖(η : ℂ)‖ < 1 := by simpa [Complex.norm_real, Real.norm_eq_abs] using hη
  have hmap := PowerSeries.OnOpenDisc.evalAt_map (negInvNBinomSeries_onOpenDisc hn).1
    Complex.ofRealHom Complex.continuous_ofReal hηR
  have hpos : 0 ≤ 1 - η := by rcases abs_lt.mp hη with ⟨_, hlt⟩; linarith
  have hrpow : (((1 - η) ^ (-(1 / (n : ℝ))) : ℝ) : ℂ) = (1 - (η : ℂ)) ^ (-(1 / (n : ℂ))) := by
    rw [Complex.ofReal_cpow hpos]; push_cast; rfl
  change Complex.ofRealHom ((negInvNBinomSeries ℝ n).evalAt η) = _
  rw [← hmap, Complex.ofRealHom_eq_coe, evalAt_negInvNBinomSeries_complex hn hηC, hrpow]

end AlternativePowerSeries

/-! ### 3. Signed `n`-th Root, Analytic Convergence, and Root Representations -/

section SignedNthRootAndConvergence

/-- Odd-symmetry real `n`-th root extending `x^(1/n)` to negative reals via sign preservation. -/
noncomputable def signedNthRoot (n : ℕ) (x : ℝ) : ℝ :=
  if 0 ≤ x then x ^ ((1 : ℝ) / n) else -((-x) ^ ((1 : ℝ) / n))

/-- Evaluation of `signedNthRoot` on nonnegative reals. -/
theorem signedNthRoot_of_nonneg (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    signedNthRoot n x = x ^ ((1 : ℝ) / n) := by
  simp [signedNthRoot, hx]

/-- Evaluation of `signedNthRoot` on negative reals. -/
theorem signedNthRoot_of_neg (n : ℕ) {x : ℝ} (hx : x < 0) :
    signedNthRoot n x = -((-x) ^ ((1 : ℝ) / n)) := by
  simp [signedNthRoot, not_le.mpr hx]

/-- `signedNthRoot n 0 = 0` for `n ≠ 0`. -/
theorem signedNthRoot_zero {n : ℕ} (hn : n ≠ 0) : signedNthRoot n 0 = 0 := by
  rw [signedNthRoot_of_nonneg n le_rfl, Real.zero_rpow (one_div_ne_zero (Nat.cast_ne_zero.mpr hn))]

/-- Oddness of `signedNthRoot`: `signedNthRoot n (-x) = -signedNthRoot n x` for `n ≠ 0`. -/
theorem signedNthRoot_neg {n : ℕ} (hn : n ≠ 0) (x : ℝ) :
    signedNthRoot n (-x) = -signedNthRoot n x := by
  rcases lt_trichotomy x 0 with hlt | rfl | hgt
  · rw [signedNthRoot_of_neg n hlt, signedNthRoot_of_nonneg n (by linarith), neg_neg]
  · simp [signedNthRoot_zero hn]
  · rw [signedNthRoot_of_nonneg n hgt.le, signedNthRoot_of_neg n (by linarith), neg_neg]

/-- For odd `n`, `(signedNthRoot n x)^n = x` for all real `x`. -/
theorem signedNthRoot_pow {n : ℕ} (hn : Odd n) (x : ℝ) :
    signedNthRoot n x ^ n = x := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.pos.ne'
  by_cases hx : 0 ≤ x
  · rw [signedNthRoot_of_nonneg n hx, ← Real.rpow_natCast, ← Real.rpow_mul hx,
      one_div_mul_cancel hn0, Real.rpow_one]
  · push Not at hx
    rw [signedNthRoot_of_neg n hx, neg_eq_neg_one_mul, mul_pow, hn.neg_one_pow,
      ← Real.rpow_natCast, ← Real.rpow_mul (by linarith : 0 ≤ -x),
      one_div_mul_cancel hn0, Real.rpow_one]
    ring

/-- For odd `n`, `signedNthRoot n (x^n) = x` for all real `x`. -/
theorem signedNthRoot_pow_self {n : ℕ} (hn : Odd n) (x : ℝ) :
    signedNthRoot n (x ^ n) = x :=
  hn.pow_injective (signedNthRoot_pow hn (x ^ n))

/-- Multiplicativity of `signedNthRoot n` on all of `ℝ` for odd `n`. -/
theorem signedNthRoot_mul {n : ℕ} (hn : Odd n) (x y : ℝ) :
    signedNthRoot n (x * y) = signedNthRoot n x * signedNthRoot n y := by
  have hpow : (signedNthRoot n x * signedNthRoot n y) ^ n = x * y := by
    rw [mul_pow, signedNthRoot_pow hn, signedNthRoot_pow hn]
  rw [← hpow, signedNthRoot_pow_self hn]

/-- Division compatibility of `signedNthRoot n` on all of `ℝ` for odd `n`. -/
theorem signedNthRoot_div {n : ℕ} (hn : Odd n) (x y : ℝ) :
    signedNthRoot n (x / y) = signedNthRoot n x / signedNthRoot n y := by
  have hpow : (signedNthRoot n x / signedNthRoot n y) ^ n = x / y := by
    rw [div_pow, signedNthRoot_pow hn, signedNthRoot_pow hn]
  rw [← hpow, signedNthRoot_pow_self hn]

/-- At `n = 3`, `signedNthRoot 3` coincides with `Real.signedCbrt`. -/
theorem signedNthRoot_three_eq_signedCbrt (x : ℝ) :
    signedNthRoot 3 x = Real.signedCbrt x := by
  rw [signedNthRoot, Real.signedCbrt_def]
  norm_num

private lemma evalAt_pow_of_onOpenDisc {S : Type*} [NormedCommRing S] [CompleteSpace S]
    {f : S⟦X⟧} {R₀ : ℝ} (hf : f.OnOpenDisc R₀) {z : S} (hz : ‖z‖ < R₀) (n : ℕ) :
    (f ^ n).evalAt z = f.evalAt z ^ n := by
  induction n with
  | zero => simp [PowerSeries.evalAt_one]
  | succ m ih => rw [pow_succ, pow_succ, PowerSeries.OnOpenDisc.evalAt_mul (hf.pow m) hf hz, ih]

private lemma seriesG1Tilde_onOpenDisc_of_seriesG1 {n : ℕ} (hn : 2 ≤ n) {R : ℝ} (hR1 : R ≤ 1)
    (hG1 : (seriesG1 ℝ n).OnOpenDisc R) :
    (seriesG1Tilde ℝ n).OnOpenDisc R ∧
      (PowerSeries.map Complex.ofRealHom (seriesG1Tilde ℝ n)).OnOpenDisc R ∧
      (∀ η : ℝ, |η| < R →
        (seriesG1Tilde ℝ n).evalAt η = (1 - η) ^ (-(1 / (n : ℝ))) * (seriesG1 ℝ n).evalAt η ∧
          (seriesG1Tilde ℝ n).evalAt η ^ n = (shiftedAlphaSeries ℝ n).evalAt η) ∧
      (∀ η : ℂ, ‖η‖ < R →
        (PowerSeries.map Complex.ofRealHom (seriesG1Tilde ℝ n)).evalAt η =
            (1 - η) ^ (-(1 / (n : ℂ))) *
              (PowerSeries.map Complex.ofRealHom (seriesG1 ℝ n)).evalAt η ∧
          (PowerSeries.map Complex.ofRealHom (seriesG1Tilde ℝ n)).evalAt η ^ n =
            (PowerSeries.map Complex.ofRealHom (shiftedAlphaSeries ℝ n)).evalAt η) := by
  obtain ⟨hBR, hBC⟩ := negInvNBinomSeries_onOpenDisc (by omega : 1 ≤ n)
  have hBR' := hBR.mono hR1
  have hBC' := hBC.mono hR1
  have hG1C := hG1.map Complex.ofRealHom (C := 1) (fun x ↦ by simp)
  have hfact := seriesG1Tilde_eq_negInvNBinomSeries_mul_seriesG1 ℝ hn
  have hTildeR : (seriesG1Tilde ℝ n).OnOpenDisc R := hfact ▸ hBR'.mul hG1
  have hfactC :
      PowerSeries.map Complex.ofRealHom (seriesG1Tilde ℝ n) =
        PowerSeries.map Complex.ofRealHom (negInvNBinomSeries ℝ n) *
          PowerSeries.map Complex.ofRealHom (seriesG1 ℝ n) := by rw [← map_mul, hfact]
  have hTildeC : (PowerSeries.map Complex.ofRealHom (seriesG1Tilde ℝ n)).OnOpenDisc R :=
    hfactC ▸ hBC'.mul hG1C
  have hpowC :
      (PowerSeries.map Complex.ofRealHom (seriesG1Tilde ℝ n)) ^ n =
        PowerSeries.map Complex.ofRealHom (shiftedAlphaSeries ℝ n) := by
    rw [← map_pow, seriesG1Tilde_pow_eq_shiftedAlpha ℝ hn]
  refine ⟨hTildeR, hTildeC, fun η hη ↦ ?_, fun η hη ↦ ?_⟩
  · have hη' : ‖η‖ < R := by simpa [Real.norm_eq_abs] using hη
    exact ⟨by rw [hfact, PowerSeries.OnOpenDisc.evalAt_mul hBR' hG1 hη',
      evalAt_negInvNBinomSeries_real (by omega : 1 ≤ n) (lt_of_lt_of_le hη hR1)],
      by rw [← evalAt_pow_of_onOpenDisc hTildeR hη' n, seriesG1Tilde_pow_eq_shiftedAlpha ℝ hn]⟩
  · exact ⟨by rw [hfactC, PowerSeries.OnOpenDisc.evalAt_mul hBC' hG1C hη,
      evalAt_negInvNBinomSeries_complex (by omega : 1 ≤ n) (lt_of_lt_of_le hη hR1)],
      by rw [← evalAt_pow_of_onOpenDisc hTildeC hη n, hpowC]⟩

/-- Open-disc analyticity and evaluation identities for `G̃₁` over both `ℝ` and `ℂ`
(`CC26_4.tex:984-1005`): `G̃₁(η) = (1 - η)^(-1/n) * G₁(η)` and `G̃₁(η)^n =
  shiftedAlphaSeries(η)`. -/
theorem seriesG1Tilde_onOpenDisc_and_evalAt {n : ℕ} (hn : 2 ≤ n) :
    ∃ R : ℝ, 0 < R ∧ R ≤ 1 ∧ (seriesG1Tilde ℝ n).OnOpenDisc R ∧
      (PowerSeries.map Complex.ofRealHom (seriesG1Tilde ℝ n)).OnOpenDisc R ∧
      (∀ η : ℝ, |η| < R →
        (seriesG1Tilde ℝ n).evalAt η = (1 - η) ^ (-(1 / (n : ℝ))) * (seriesG1 ℝ n).evalAt η ∧
          (seriesG1Tilde ℝ n).evalAt η ^ n = (shiftedAlphaSeries ℝ n).evalAt η) ∧
      (∀ η : ℂ, ‖η‖ < R →
        (PowerSeries.map Complex.ofRealHom (seriesG1Tilde ℝ n)).evalAt η =
            (1 - η) ^ (-(1 / (n : ℂ))) *
              (PowerSeries.map Complex.ofRealHom (seriesG1 ℝ n)).evalAt η ∧
          (PowerSeries.map Complex.ofRealHom (seriesG1Tilde ℝ n)).evalAt η ^ n =
            (PowerSeries.map Complex.ofRealHom (shiftedAlphaSeries ℝ n)).evalAt η) := by
  obtain ⟨R₁, hR₁, hG1R, _, _, _⟩ := seriesG1_onOpenDisc_and_residual n
  set R : ℝ := min R₁ 1
  obtain ⟨hTR, hTC, hevR, hevC⟩ :=
    seriesG1Tilde_onOpenDisc_of_seriesG1 hn (min_le_right R₁ 1) (hG1R.mono (min_le_left R₁ 1))
  exact ⟨R, lt_min hR₁ zero_lt_one, min_le_right R₁ 1, hTR, hTC, hevR, hevC⟩

private lemma evalAt_seriesG1_eq_rpow_mul_seriesG1Tilde {n : ℕ} (hn : 2 ≤ n) {R : ℝ}
    (hR1 : R ≤ 1) (hG1 : (seriesG1 ℝ n).OnOpenDisc R) {p q : ℝ} (hp : p ≠ 0)
    (hD : trinomialDiscriminant n p q ≠ 0) (hη : |etaParam n p q| < R) :
    (seriesG1 ℝ n).evalAt (etaParam n p q) =
      (1 - fcParam n p q) ^ (-(1 / (n : ℝ))) * (seriesG1Tilde ℝ n).evalAt (etaParam n p q) := by
  obtain ⟨_, _, hevR, _⟩ := seriesG1Tilde_onOpenDisc_of_seriesG1 hn hR1 hG1
  have h1 := (hevR (etaParam n p q) hη).1
  have h1m_pos : 0 < 1 - etaParam n p q := by
    rcases abs_lt.mp (lt_of_lt_of_le hη hR1) with ⟨_, hlt⟩; linarith
  have hden : ((n - 1 : ℕ) : ℝ) ^ (n - 1) * p ^ n ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega))) (pow_ne_zero _ hp)
  have hrel : 1 - etaParam n p q = (1 - fcParam n p q)⁻¹ := by
    rw [one_sub_etaParam_eq_etaHatParam hD, one_sub_fcParam_eq_chiHatParam hden, inv_chiHatParam]
  have h1z_pos : 0 < 1 - fcParam n p q := inv_pos.mp (hrel ▸ h1m_pos)
  have hrpow_inv :
      (1 - fcParam n p q) ^ (-(1 / (n : ℝ))) * (1 - etaParam n p q) ^ (-(1 / (n : ℝ))) = 1 := by
    rw [hrel, Real.inv_rpow h1z_pos.le, ← Real.rpow_neg h1z_pos.le, neg_neg,
      ← Real.rpow_add h1z_pos, neg_add_cancel, Real.rpow_zero]
  rw [h1, ← mul_assoc, hrpow_inv, one_mul]

/-- Repaired real root representation via `G̃₁` for odd degrees `n ≥ 3` (`CC26_4.tex:1005`, using
`G̃₁` in place of the misprinted `G₁`):
`-(q / p) * G₁(η) = signedNthRoot n (q * α₁ * η) * G̃₁(η)` is a root of `x^n + p x + q = 0`. -/
theorem seriesG1Tilde_eval_root_real_of_odd {n : ℕ} (hn_odd : Odd n) (hn : 3 ≤ n) :
    ∃ R : ℝ, 0 < R ∧ (seriesG1Tilde ℝ n).OnOpenDisc R ∧ (seriesG1 ℝ n).OnOpenDisc R ∧
      ∀ {p q : ℝ}, p ≠ 0 → q ≠ 0 → trinomialDiscriminant n p q ≠ 0 → |etaParam n p q| < R →
        -(q / p) * (seriesG1 ℝ n).evalAt (etaParam n p q) =
            signedNthRoot n (q * alphaCoeff (K := ℝ) n 1 * etaParam n p q) *
              (seriesG1Tilde ℝ n).evalAt (etaParam n p q) ∧
          (trinomialPoly n p q).eval
            (signedNthRoot n (q * alphaCoeff (K := ℝ) n 1 * etaParam n p q) *
              (seriesG1Tilde ℝ n).evalAt (etaParam n p q)) = 0 := by
  obtain ⟨R₁, hR₁, hG1R, _, hresR, _⟩ := seriesG1_onOpenDisc_and_residual n
  set R : ℝ := min R₁ 1
  have hR1 : R ≤ 1 := min_le_right R₁ 1
  have hG1R' := hG1R.mono (min_le_left R₁ 1)
  obtain ⟨hTR, _, hevR, _⟩ := seriesG1Tilde_onOpenDisc_of_seriesG1 (by omega : 2 ≤ n) hR1 hG1R'
  refine ⟨R, lt_min hR₁ zero_lt_one, hTR, hG1R', fun {p q} hp _ hD hη ↦ ?_⟩
  have h1m : 1 - etaParam n p q ≠ 0 := by
    rcases abs_lt.mp (lt_of_lt_of_le hη hR1) with ⟨_, hlt⟩; linarith
  have hroot := seriesG1_eval_trinomial_of_res (by omega : 2 ≤ n) hp hD h1m
    (hresR _ (lt_of_lt_of_le hη (min_le_left R₁ 1)))
  have hrpow := root_pow_eq_shiftedAlpha_of_eval_zero_real (by omega : 2 ≤ n) hG1R' hp hη hroot
  have heq :
      -(q / p) * (seriesG1 ℝ n).evalAt (etaParam n p q) =
        signedNthRoot n (q * alphaCoeff (K := ℝ) n 1 * etaParam n p q) *
          (seriesG1Tilde ℝ n).evalAt (etaParam n p q) := by
    apply hn_odd.pow_injective
    dsimp only
    rw [hrpow, mul_pow, signedNthRoot_pow hn_odd, (hevR _ hη).2]
  exact ⟨heq, heq ▸ hroot⟩

/-- Universal real root representation via `G̃₁` for all degrees `n ≥ 2` (even or odd):
`-(q / p) * G₁(η) = -(q / p) * (1 - fcParam n p q)^(-1/n) * G̃₁(η)` solves `x^n + p x + q = 0`
and satisfies `r^n = (q * α₁ * η) * G̃₁(η)^n`. -/
theorem seriesG1Tilde_eval_root_real_all_n {n : ℕ} (hn : 2 ≤ n) :
    ∃ R : ℝ, 0 < R ∧ R ≤ 1 ∧ (seriesG1Tilde ℝ n).OnOpenDisc R ∧ (seriesG1 ℝ n).OnOpenDisc R ∧
      ∀ {p q : ℝ}, p ≠ 0 → trinomialDiscriminant n p q ≠ 0 → |etaParam n p q| < R →
        -(q / p) * (seriesG1 ℝ n).evalAt (etaParam n p q) =
            -(q / p) * (1 - fcParam n p q) ^ (-(1 / (n : ℝ))) *
              (seriesG1Tilde ℝ n).evalAt (etaParam n p q) ∧
          (trinomialPoly n p q).eval
            (-(q / p) * (1 - fcParam n p q) ^ (-(1 / (n : ℝ))) *
              (seriesG1Tilde ℝ n).evalAt (etaParam n p q)) = 0 ∧
          (-(q / p) * (seriesG1 ℝ n).evalAt (etaParam n p q)) ^ n =
            (q * alphaCoeff (K := ℝ) n 1 * etaParam n p q) *
              (seriesG1Tilde ℝ n).evalAt (etaParam n p q) ^ n := by
  obtain ⟨R₁, hR₁, hG1R, _, hresR, _⟩ := seriesG1_onOpenDisc_and_residual n
  set R : ℝ := min R₁ 1
  have hR1 : R ≤ 1 := min_le_right R₁ 1
  have hG1R' := hG1R.mono (min_le_left R₁ 1)
  obtain ⟨hTR, _, hevR, _⟩ := seriesG1Tilde_onOpenDisc_of_seriesG1 hn hR1 hG1R'
  refine ⟨R, lt_min hR₁ zero_lt_one, hR1, hTR, hG1R', fun {p q} hp hD hη ↦ ?_⟩
  have h1m : 1 - etaParam n p q ≠ 0 := by
    rcases abs_lt.mp (lt_of_lt_of_le hη hR1) with ⟨_, hlt⟩; linarith
  have hroot := seriesG1_eval_trinomial_of_res hn hp hD h1m
    (hresR _ (lt_of_lt_of_le hη (min_le_left R₁ 1)))
  have heq :
      -(q / p) * (seriesG1 ℝ n).evalAt (etaParam n p q) =
        -(q / p) * (1 - fcParam n p q) ^ (-(1 / (n : ℝ))) *
          (seriesG1Tilde ℝ n).evalAt (etaParam n p q) := by
    rw [evalAt_seriesG1_eq_rpow_mul_seriesG1Tilde hn hR1 hG1R' hp hD hη]; ring
  have hrpow :
      (-(q / p) * (seriesG1 ℝ n).evalAt (etaParam n p q)) ^ n =
        (q * alphaCoeff (K := ℝ) n 1 * etaParam n p q) *
          (seriesG1Tilde ℝ n).evalAt (etaParam n p q) ^ n := by
    rw [root_pow_eq_shiftedAlpha_of_eval_zero_real hn hG1R' hp hη hroot, (hevR _ hη).2]
  exact ⟨heq, heq ▸ hroot, hrpow⟩

/-- Concrete witness refuting the `G₁` vs. `G̃₁` misprint in `CC26_4.tex:1005`: `G̃₁ ≠ G₁` formally
at `n = 3`, and at `(n, p, q) = (3, 6, 2)` replacing `G̃₁` by `G₁` fails to equal the root and fails
to solve `x^3 + 6 x + 2 = 0`. -/
theorem section7_G1_vs_G1Tilde_witness :
    let p : ℝ := 6
    let q : ℝ := 2
    let η : ℝ := etaParam 3 p q
    seriesG1Tilde ℚ 3 ≠ seriesG1 ℚ 3 ∧
      signedNthRoot 3 (q * alphaCoeff (K := ℝ) 3 1 * η) * (seriesG1Tilde ℝ 3).evalAt η =
        -(q / p) * (seriesG1 ℝ 3).evalAt η ∧
      (trinomialPoly 3 p q).eval
        (signedNthRoot 3 (q * alphaCoeff (K := ℝ) 3 1 * η) * (seriesG1Tilde ℝ 3).evalAt η) = 0 ∧
      signedNthRoot 3 (q * alphaCoeff (K := ℝ) 3 1 * η) * (seriesG1 ℝ 3).evalAt η ≠
        -(q / p) * (seriesG1 ℝ 3).evalAt η ∧
      (trinomialPoly 3 p q).eval
        (signedNthRoot 3 (q * alphaCoeff (K := ℝ) 3 1 * η) * (seriesG1 ℝ 3).evalAt η) ≠ 0 := by
  intro p q η
  have hneq_ps : seriesG1Tilde ℚ 3 ≠ seriesG1 ℚ 3 := by
    intro h
    have h1 := congrArg (PowerSeries.coeff 1) h
    rw [coeff_seriesG1Tilde, coeff_seriesG1, (alphaTildeCoeff_three_values (K := ℚ)).1,
      alphaCoeff_one, discCoeff_three] at h1
    norm_num at h1
  rcases fc_example_six_two with ⟨_, _, _, _, _, _, _, _, _, _, _, _,
    hG1, hη, _, _, _, _, heq_r, _, _, hroot, _, _, happrox, _, _⟩
  rw [← heq_r] at hroot happrox
  obtain ⟨_, _, hevR, _⟩ := seriesG1Tilde_onOpenDisc_of_seriesG1 (by norm_num) (by norm_num) hG1
  have hrpow := root_pow_eq_shiftedAlpha_of_eval_zero_real (by norm_num) hG1 (by norm_num) hη hroot
  have htilde_eq :
      signedNthRoot 3 (q * alphaCoeff (K := ℝ) 3 1 * η) * (seriesG1Tilde ℝ 3).evalAt η =
        -(q / p) * (seriesG1 ℝ 3).evalAt η := by
    apply (by decide : Odd 3).pow_injective
    dsimp only
    rw [mul_pow, signedNthRoot_pow (by decide : Odd 3), (hevR η hη).2, hrpow]
  have hG1_ne : (seriesG1 ℝ 3).evalAt η ≠ 0 := by
    intro h0; rw [h0, mul_zero] at happrox; norm_num at happrox
  have hpref_ne : signedNthRoot 3 (q * alphaCoeff (K := ℝ) 3 1 * η) ≠ -(q / p) := by
    intro h0
    have hcube := congrArg (· ^ 3) h0
    rw [signedNthRoot_pow (by decide : Odd 3)] at hcube
    dsimp only [η, p, q] at hcube
    rw [alphaCoeff_one, discCoeff_three, etaParam_def, trinomialDiscriminant_def] at hcube
    norm_num at hcube
  have hbad_ne :
      signedNthRoot 3 (q * alphaCoeff (K := ℝ) 3 1 * η) * (seriesG1 ℝ 3).evalAt η ≠
        -(q / p) * (seriesG1 ℝ 3).evalAt η :=
    fun h ↦ hpref_ne (mul_right_cancel₀ hG1_ne h)
  have hbad_not_root :
      (trinomialPoly 3 p q).eval
        (signedNthRoot 3 (q * alphaCoeff (K := ℝ) 3 1 * η) * (seriesG1 ℝ 3).evalAt η) ≠ 0 := by
    intro h0
    set x := signedNthRoot 3 (q * alphaCoeff (K := ℝ) 3 1 * η) * (seriesG1 ℝ 3).evalAt η
    set y := -(q / p) * (seriesG1 ℝ 3).evalAt η
    rw [trinomialPoly_eval] at h0 hroot
    have hdiff : (x - y) * (x ^ 2 + x * y + y ^ 2 + 6) = 0 := by
      dsimp only [p, q] at h0 hroot; linear_combination h0 - hroot
    have hpos : 0 < x ^ 2 + x * y + y ^ 2 + 6 := by nlinarith [sq_nonneg (x + y / 2), sq_nonneg y]
    rcases mul_eq_zero.mp hdiff with hxy | hq0
    · exact hbad_ne (sub_eq_zero.mp hxy)
    · linarith
  exact ⟨hneq_ps, htilde_eq, htilde_eq.symm ▸ hroot, hbad_ne, hbad_not_root⟩

end SignedNthRootAndConvergence

/-! ### 4. Kummer–Pfaff Argument, Prefactor Matching, and Higher-Order Transformation -/

section KummerMatching

/-- Argument transformation (`CC26_4.tex:1018-1019`): `z / (z - 1) = η` where
`z = fcParam n p q` and `η = etaParam n p q`. -/
theorem section7_arg_match {K : Type*} [Field K] [CharZero K] {n : ℕ} (hn : 2 ≤ n) {p q : K}
    (hp : p ≠ 0) (hD : trinomialDiscriminant n p q ≠ 0) :
    fcParam n p q / (fcParam n p q - 1) = etaParam n p q :=
  fcParam_div_sub_one_eq_etaParam
    (mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega))) (pow_ne_zero _ hp)) hD

/-- Algebraic `n`-th power prefactor match (`eq:pref`, `CC26_4.tex:1025-1031`) over any
characteristic-zero field `K` and all `2 ≤ n`:
`(-(q / p))^n * (1 - z)⁻¹ = q * α₁ * η = q^n * ((n - 1)^(n - 1) / D)`. -/
theorem section7_prefactor_pow_eq {K : Type*} [Field K] [CharZero K] {n : ℕ} (hn : 2 ≤ n)
    {p q : K} (hp : p ≠ 0) :
    (-(q / p)) ^ n * (1 - fcParam n p q)⁻¹ = q * alphaCoeff (K := K) n 1 * etaParam n p q ∧
      (-(q / p)) ^ n * (1 - fcParam n p q)⁻¹ =
        q ^ n * (((n - 1 : ℕ) : K) ^ (n - 1) / trinomialDiscriminant n p q) := by
  have hn0 : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hden : ((n - 1 : ℕ) : K) ^ (n - 1) * p ^ n ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega))) (pow_ne_zero _ hp)
  have hqpow : q * q ^ (n - 1) = q ^ n := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ n)]
  have hneg2 : (-1 : K) ^ n * (-1 : K) ^ n = 1 := by rw [← mul_pow]; norm_num
  have h2 :
      (-(q / p)) ^ n * (1 - fcParam n p q)⁻¹ =
        q ^ n * (((n - 1 : ℕ) : K) ^ (n - 1) / trinomialDiscriminant n p q) := by
    rw [one_sub_fcParam_eq_chiHatParam hden, inv_chiHatParam, etaHatParam_def,
      neg_eq_neg_one_mul (q / p), mul_pow, div_pow]
    calc
      (-1 : K) ^ n * (q ^ n / p ^ n) *
          ((-1 : K) ^ n * ((n - 1 : ℕ) : K) ^ (n - 1) * p ^ n / trinomialDiscriminant n p q)
        = ((-1 : K) ^ n * (-1 : K) ^ n) * (p ^ n / p ^ n) *
            (q ^ n * (((n - 1 : ℕ) : K) ^ (n - 1) / trinomialDiscriminant n p q)) := by ring
      _ = q ^ n * (((n - 1 : ℕ) : K) ^ (n - 1) / trinomialDiscriminant n p q) := by
          rw [hneg2, div_self (pow_ne_zero n hp), one_mul, one_mul]
  have h3 :
      q * alphaCoeff (K := K) n 1 * etaParam n p q =
        q ^ n * (((n - 1 : ℕ) : K) ^ (n - 1) / trinomialDiscriminant n p q) := by
    rw [alphaCoeff_one, discCoeff_def, etaParam_def]
    calc
      q * -(((n - 1 : ℕ) : K) ^ (n - 1) / (n : K) ^ n) *
          (-((n : K) ^ n * q ^ (n - 1)) / trinomialDiscriminant n p q)
        = (q * q ^ (n - 1)) * (((n : K) ^ n / (n : K) ^ n) *
            (((n - 1 : ℕ) : K) ^ (n - 1) / trinomialDiscriminant n p q)) := by ring
      _ = q ^ n * (((n - 1 : ℕ) : K) ^ (n - 1) / trinomialDiscriminant n p q) := by
          rw [hqpow, div_self (pow_ne_zero n hn0), one_mul]
  exact ⟨h2.trans h3.symm, h2⟩

/-- Real prefactor matching (`eq:pref`, `CC26_4.tex:1025-1031`) for odd degrees `n ≥ 3`:
`-(q / p) * (1 - z)^(-1/n) = signedNthRoot n (q * α₁ * η) = q * signedNthRoot n ((n-1)^(n-1)/D)`. -/
theorem section7_prefactor_eq_of_odd {n : ℕ} (hn_odd : Odd n) (hn : 2 ≤ n) {p q : ℝ}
    (hp : p ≠ 0) (h1z : 0 < 1 - fcParam n p q) :
    -(q / p) * (1 - fcParam n p q) ^ (-(1 / (n : ℝ))) =
        signedNthRoot n (q * alphaCoeff (K := ℝ) n 1 * etaParam n p q) ∧
      -(q / p) * (1 - fcParam n p q) ^ (-(1 / (n : ℝ))) =
        q * signedNthRoot n (((n - 1 : ℕ) : ℝ) ^ (n - 1) / trinomialDiscriminant n p q) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpow :
      (-(q / p) * (1 - fcParam n p q) ^ (-(1 / (n : ℝ)))) ^ n =
        (-(q / p)) ^ n * (1 - fcParam n p q)⁻¹ := by
    rw [mul_pow, ← Real.rpow_natCast ((1 - fcParam n p q) ^ _), ← Real.rpow_mul h1z.le,
      show -(1 / (n : ℝ)) * (n : ℝ) = -1 by field_simp [hn0], Real.rpow_neg_one]
  obtain ⟨h1, h2⟩ := section7_prefactor_pow_eq (q := q) hn hp
  refine ⟨?_, ?_⟩
  · apply hn_odd.pow_injective; dsimp only; rw [hpow, signedNthRoot_pow hn_odd, h1]
  · apply hn_odd.pow_injective; dsimp only; rw [hpow, mul_pow, signedNthRoot_pow hn_odd, h2]

/-- Sign-exact real prefactor matching (`eq:pref`) for even degrees `n ≥ 2` when `0 < D`:
`-(q / p) * (1 - z)^(-1/n) = -(q * |p| / p) * ((n - 1)^(n - 1) / D)^(1/n)`. -/
theorem section7_prefactor_eq_of_even {n : ℕ} (hn_even : Even n) (hn : 2 ≤ n) {p q : ℝ}
    (hp : p ≠ 0) (hD : 0 < trinomialDiscriminant n p q) :
    -(q / p) * (1 - fcParam n p q) ^ (-(1 / (n : ℝ))) =
      -(q * |p| / p) *
        (((n - 1 : ℕ) : ℝ) ^ (n - 1) / trinomialDiscriminant n p q) ^ ((1 : ℝ) / n) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) ^ (n - 1) := by
    have : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
    positivity
  have hpn : p ^ n = |p| ^ n := by
    rcases hn_even with ⟨k, rfl⟩; rw [← two_mul, pow_mul, pow_mul, sq_abs]
  have hp_pos : (0 : ℝ) < |p| ^ n := pow_pos (abs_pos.mpr hp) n
  have h1z :
      1 - fcParam n p q =
        trinomialDiscriminant n p q / (((n - 1 : ℕ) : ℝ) ^ (n - 1) * |p| ^ n) := by
    rw [one_sub_fcParam_eq_chiHatParam (mul_ne_zero hn1_pos.ne' (pow_ne_zero n hp)),
      chiHatParam_def, hn_even.neg_one_pow, one_mul, hpn]
  have hrpow :
      (1 - fcParam n p q) ^ (-(1 / (n : ℝ))) =
        |p| * (((n - 1 : ℕ) : ℝ) ^ (n - 1) / trinomialDiscriminant n p q) ^ ((1 : ℝ) / n) := by
    rw [h1z, Real.rpow_neg (div_nonneg hD.le (mul_nonneg hn1_pos.le hp_pos.le)),
      ← Real.inv_rpow (div_nonneg hD.le (mul_nonneg hn1_pos.le hp_pos.le)), inv_div,
      show ((n - 1 : ℕ) : ℝ) ^ (n - 1) * |p| ^ n / trinomialDiscriminant n p q =
        |p| ^ n * (((n - 1 : ℕ) : ℝ) ^ (n - 1) / trinomialDiscriminant n p q) by ring,
      Real.mul_rpow hp_pos.le (div_nonneg hn1_pos.le hD.le),
      ← Real.rpow_natCast |p| n, ← Real.rpow_mul (abs_nonneg p),
      mul_one_div_cancel hn0, Real.rpow_one]
  rw [hrpow]
  ring

private lemma unique_small_root_of_g1_residual {n : ℕ} (hn : 2 ≤ n) {η y₁ y₂ : ℝ}
    (hη_half : |η| < 1 / 2)
    (hη_small : discCoeff (K := ℝ) n * |η| * (n : ℝ) * (2 : ℝ) ^ (n - 1) < 1 / 2)
    (hy₁ : |y₁| ≤ 2) (hy₂ : |y₂| ≤ 2)
    (hres₁ : -discCoeff (K := ℝ) n * η * y₁ ^ n - (1 - η) * (y₁ - 1) = 0)
    (hres₂ : -discCoeff (K := ℝ) n * η * y₂ ^ n - (1 - η) * (y₂ - 1) = 0) :
    y₁ = y₂ := by
  have hsub :
      (y₁ - y₂) * (-(1 - η) - discCoeff (K := ℝ) n * η *
        ∑ j ∈ Finset.range n, y₁ ^ j * y₂ ^ (n - 1 - j)) = 0 := by
    have hgeom := geom_sum₂_mul y₁ y₂ n
    linear_combination hres₁ - hres₂ - discCoeff (K := ℝ) n * η * hgeom
  have hsum_le :
      |∑ j ∈ Finset.range n, y₁ ^ j * y₂ ^ (n - 1 - j)| ≤ (n : ℝ) * (2 : ℝ) ^ (n - 1) := by
    calc
      |∑ j ∈ Finset.range n, y₁ ^ j * y₂ ^ (n - 1 - j)|
        ≤ ∑ j ∈ Finset.range n, |y₁ ^ j * y₂ ^ (n - 1 - j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ Finset.range n, (2 : ℝ) ^ (n - 1) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          rw [Finset.mem_range] at hj
          rw [abs_mul, abs_pow, abs_pow]
          calc
            |y₁| ^ j * |y₂| ^ (n - 1 - j)
              ≤ (2 : ℝ) ^ j * (2 : ℝ) ^ (n - 1 - j) :=
                mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hy₁ j)
                  (pow_le_pow_left₀ (abs_nonneg _) hy₂ _) (pow_nonneg (abs_nonneg _) _)
                  (pow_nonneg (by norm_num) _)
            _ = (2 : ℝ) ^ (n - 1) := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
      _ = (n : ℝ) * (2 : ℝ) ^ (n - 1) := by simp
  have hd_nn : 0 ≤ discCoeff (K := ℝ) n := (discCoeff_pos hn).le
  have hterm_lt :
      |discCoeff (K := ℝ) n * η * ∑ j ∈ Finset.range n, y₁ ^ j * y₂ ^ (n - 1 - j)| < 1 / 2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg hd_nn]
    calc
      discCoeff (K := ℝ) n * |η| * |∑ j ∈ Finset.range n, y₁ ^ j * y₂ ^ (n - 1 - j)|
        ≤ discCoeff (K := ℝ) n * |η| * ((n : ℝ) * (2 : ℝ) ^ (n - 1)) :=
          mul_le_mul_of_nonneg_left hsum_le (mul_nonneg hd_nn (abs_nonneg η))
      _ < 1 / 2 := by linarith
  have hfac_ne :
      -(1 - η) - discCoeff (K := ℝ) n * η *
        ∑ j ∈ Finset.range n, y₁ ^ j * y₂ ^ (n - 1 - j) ≠ 0 := by
    rcases abs_lt.mp hη_half with ⟨_, hlt⟩
    rcases abs_lt.mp hterm_lt with ⟨hlo, _⟩
    linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right hfac_ne)

private lemma exists_radius_seriesG1_small_bound {n : ℕ} (hn : 2 ≤ n) :
    ∃ R : ℝ, 0 < R ∧ R ≤ 1 / 2 ∧ (seriesG1 ℝ n).OnOpenDisc R ∧
      discCoeff (K := ℝ) n * R * (n : ℝ) * (2 : ℝ) ^ (n - 1) ≤ 1 / 2 ∧
      (∀ η : ℝ, |η| < R →
        -discCoeff (K := ℝ) n * η * (seriesG1 ℝ n).evalAt η ^ n -
            (1 - η) * ((seriesG1 ℝ n).evalAt η - 1) = 0 ∧
          |(seriesG1 ℝ n).evalAt η| ≤ 2) := by
  have hd_pos : 0 < discCoeff (K := ℝ) n := discCoeff_pos hn
  set A : ℝ := discCoeff (K := ℝ) n + |1 - (n : ℝ) * discCoeff (K := ℝ) n| +
    discCoeff (K := ℝ) n * ((2 : ℝ) ^ n - 1 - (n : ℝ))
  have hpow_ge : (1 : ℝ) + (n : ℝ) ≤ (2 : ℝ) ^ n := by
    simpa [mul_one, show (1 : ℝ) + 1 = 2 by norm_num] using
      one_add_mul_le_pow (a := (1 : ℝ)) (by norm_num : (-2 : ℝ) ≤ 1) n
  have hA_pos : 0 < A := by
    have h3 : 0 ≤ discCoeff (K := ℝ) n * ((2 : ℝ) ^ n - 1 - (n : ℝ)) :=
      mul_nonneg hd_pos.le (by linarith)
    dsimp only [A]; linarith [abs_nonneg (1 - (n : ℝ) * discCoeff (K := ℝ) n)]
  set B : ℝ := discCoeff (K := ℝ) n * (n : ℝ) * (2 : ℝ) ^ (n - 1)
  have hB_pos : 0 < B := by have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega); positivity
  set R : ℝ := min (1 / 2) (min (1 / A) (1 / (2 * B)))
  have hR_pos : 0 < R := lt_min (by norm_num) (lt_min (one_div_pos.mpr hA_pos) (by positivity))
  have hR_A : R ≤ 1 / A := le_trans (min_le_right _ _) (min_le_left _ _)
  have hR_B : R ≤ 1 / (2 * B) := le_trans (min_le_right _ _) (min_le_right _ _)
  have hmaj :
      discCoeff (K := ℝ) n * R + |1 - (n : ℝ) * discCoeff (K := ℝ) n| * R * 1 +
          discCoeff (K := ℝ) n * R * ((1 + 1) ^ n - 1 - (n : ℝ) * 1) ≤ 1 := by
    have hAR : A * R ≤ 1 :=
      (mul_le_mul_of_nonneg_left hR_A hA_pos.le).trans_eq (mul_one_div_cancel hA_pos.ne')
    have hrew :
        discCoeff (K := ℝ) n * R + |1 - (n : ℝ) * discCoeff (K := ℝ) n| * R * 1 +
            discCoeff (K := ℝ) n * R * ((1 + 1) ^ n - 1 - (n : ℝ) * 1) = A * R := by
      dsimp only [A]; norm_num; ring
    linarith
  have hT0 : PowerSeries.constantCoeff (seriesG1 ℝ n - 1) = 0 := by simp
  have hresT := implicitResidual_seriesG1_sub_one ℝ n
  have hc1 : |-discCoeff (K := ℝ) n| ≤ discCoeff n := by rw [abs_neg, abs_of_nonneg hd_pos.le]
  have hd1 : |(0 : ℝ)| ≤ 0 := by norm_num
  have hdiscT : (seriesG1 ℝ n - 1).OnOpenDisc R :=
    onOpenDisc_of_implicitResidual hT0 hresT hc1 le_rfl hd1 hc1 hR_pos.le zero_le_one
      (by simpa [zero_add] using hmaj)
  obtain ⟨hG1, hbound, _⟩ :=
    seriesG1_eval_trinomial_real_of_majorant (by omega : 1 ≤ n) hR_pos.le zero_le_one hmaj
  have hRB_le : discCoeff (K := ℝ) n * R * (n : ℝ) * (2 : ℝ) ^ (n - 1) ≤ 1 / 2 := by
    have : B * R ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_left hR_B hB_pos.le).trans_eq (by field_simp [hB_pos.ne'])
    dsimp only [B] at this; linarith
  refine ⟨R, hR_pos, min_le_left _ _, hG1, hRB_le, fun η hη ↦ ?_⟩
  have hev := evalAt_implicit_eq_zero_real hdiscT hresT hη
  rw [add_sub_cancel] at hev
  rcases abs_sub_le_iff.mp (hbound η hη) with ⟨h1, h2⟩
  exact ⟨by linear_combination hev, abs_le.mpr ⟨by linarith, by linarith⟩⟩

private lemma fcSeries_evalAt_eq_seriesG1_of_small {n : ℕ} (hn : 2 ≤ n) {R η u : ℝ}
    (hR_half : R ≤ 1 / 2)
    (hRB_le : discCoeff (K := ℝ) n * R * (n : ℝ) * (2 : ℝ) ^ (n - 1) ≤ 1 / 2)
    (hη : |η| < R) (hu : |u| < discCoeff (K := ℝ) n)
    (hu_eq : u = -discCoeff (K := ℝ) n * η / (1 - η))
    (hres₂ : -discCoeff (K := ℝ) n * η * (seriesG1 ℝ n).evalAt η ^ n -
      (1 - η) * ((seriesG1 ℝ n).evalAt η - 1) = 0)
    (hy2_bound : |(seriesG1 ℝ n).evalAt η| ≤ 2) :
    (fcSeries ℝ n).evalAt u = (seriesG1 ℝ n).evalAt η := by
  have hy1_eq := fcSeries_evalAt_eq_one_add hn hu
  have hy1_bound : |(fcSeries ℝ n).evalAt u| ≤ 2 := by
    have hb := (abs_evalAt_fcSeries_sub_one_le hn hu).1
    have hinv_le : 1 / ((n - 1 : ℕ) : ℝ) ≤ 1 :=
      div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ n - 1)) (by positivity)
    rcases abs_sub_le_iff.mp hb with ⟨h1, h2⟩
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have h1m_ne : 1 - η ≠ 0 := by rcases abs_lt.mp (lt_of_lt_of_le hη hR_half) with ⟨_, hlt⟩; linarith
  have hres₁ :
      -discCoeff (K := ℝ) n * η * (fcSeries ℝ n).evalAt u ^ n -
        (1 - η) * ((fcSeries ℝ n).evalAt u - 1) = 0 := by
    have h1 : (fcSeries ℝ n).evalAt u - 1 = u * (fcSeries ℝ n).evalAt u ^ n := by linarith
    rw [h1, hu_eq]; field_simp [h1m_ne]; ring
  have hη_small : discCoeff (K := ℝ) n * |η| * (n : ℝ) * (2 : ℝ) ^ (n - 1) < 1 / 2 := by
    have hfac_pos : 0 < discCoeff (K := ℝ) n * (n : ℝ) * (2 : ℝ) ^ (n - 1) := by
      have := discCoeff_pos hn; have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega); positivity
    have hlt := mul_lt_mul_of_pos_left hη hfac_pos
    linarith
  exact unique_small_root_of_g1_residual hn (lt_of_lt_of_le hη hR_half) hη_small
    hy1_bound hy2_bound hres₁ hres₂

/-- Kummer-like higher-order hypergeometric transformation (`CC26_4.tex:1014-1031`) for all
degrees `n ≥ 3`: on a positive open disc `R ≤ 1`, whenever `|fcParam n p q| < 1` and
`|etaParam n p q| < R`,
`_{n-1}F_{n-2}(fcUpper n; fcLower n; z) = (1 - z)^(-1/n) * G̃₁(η)`. -/
theorem section7_fcHypergeometric_eq_kummer_seriesG1Tilde {n : ℕ} (hn : 3 ≤ n) :
    ∃ R : ℝ, 0 < R ∧ R ≤ 1 ∧ (seriesG1Tilde ℝ n).OnOpenDisc R ∧
      ∀ {p q : ℝ}, p ≠ 0 → trinomialDiscriminant n p q ≠ 0 →
        |fcParam n p q| < 1 → |etaParam n p q| < R →
        Hypergeometric.generalized (fcUpper (K := ℝ) n) (fcLower (K := ℝ) n) (fcParam n p q) =
          (1 - fcParam n p q) ^ (-(1 / (n : ℝ))) *
            (seriesG1Tilde ℝ n).evalAt (etaParam n p q) := by
  have hn2 : 2 ≤ n := by omega
  obtain ⟨R, hR_pos, hR_half, hG1, hRB_le, hG1_prop⟩ := exists_radius_seriesG1_small_bound hn2
  have hR1 : R ≤ 1 := by linarith
  obtain ⟨hTR, _, _, _⟩ := seriesG1Tilde_onOpenDisc_of_seriesG1 hn2 hR1 hG1
  refine ⟨R, hR_pos, hR1, hTR, fun {p q} hp hD hz hη ↦ ?_⟩
  set z := fcParam (K := ℝ) n p q
  set η := etaParam (K := ℝ) n p q
  set u := fcArg (K := ℝ) n p q
  have h1m_ne : 1 - η ≠ 0 := by rcases abs_lt.mp (lt_of_lt_of_le hη hR_half) with ⟨_, hlt⟩; linarith
  have hz_eq_neg : z = -η / (1 - η) := by
    have hz1 : z - 1 ≠ 0 := by rcases abs_lt.mp hz with ⟨_, hlt⟩; linarith
    have hmul : z = η * (z - 1) := (div_eq_iff hz1).mp (section7_arg_match hn2 hp hD)
    exact eq_div_of_mul_eq h1m_ne (by linear_combination hmul)
  have hu_eq : u = -discCoeff (K := ℝ) n * η / (1 - η) := by
    have hfc_z := fcParam_eq_fcArg_div_discCoeff (K := ℝ) (n := n) (p := p) (q := q)
      (Nat.cast_ne_zero.mpr (by omega)) (Nat.cast_ne_zero.mpr (by omega))
    have hu_z : u = discCoeff (K := ℝ) n * z := by
      have := (eq_div_iff (discCoeff_pos hn2).ne').mp hfc_z; linarith
    rw [hu_z, hz_eq_neg]; ring
  obtain ⟨hres₂, hy2_bound⟩ := hG1_prop η hη
  have hy_eq := fcSeries_evalAt_eq_seriesG1_of_small hn2 hR_half hRB_le hη
    ((abs_fcArg_lt_discCoeff_iff hn2 p q).mpr hz) hu_eq hres₂ hy2_bound
  rw [fcHypergeometric_eq_evalAt_fcSeries hn hz, hy_eq,
    evalAt_seriesG1_eq_rpow_mul_seriesG1Tilde hn2 hR1 hG1 hp hD hη]

/-- Exact `n = 3` identification of `G̃₁` with Gauss's hypergeometric series via Kummer's Pfaff
identity (`eq:Kum_a`, `CC26_4.tex:1009-1031`): on a positive open disc `R ≤ 1`,
`G̃₁(η) = ₂F₁(1/3, 5/6; 3/2; η)` for all `|η| < R`. -/
theorem section7_cubic_seriesG1Tilde_eq_hypergeometric :
    ∃ R : ℝ, 0 < R ∧ R ≤ 1 ∧ (seriesG1Tilde ℝ 3).OnOpenDisc R ∧
      ∀ η : ℝ, |η| < R →
        (seriesG1Tilde ℝ 3).evalAt η = ordinaryHypergeometric (1 / 3 : ℝ) (5 / 6) (3 / 2) η := by
  obtain ⟨R₀, hR₀_pos, hR₀_half, hG1₀, hRB_le, hG1_prop⟩ :=
    exists_radius_seriesG1_small_bound (n := 3) (by norm_num)
  set R : ℝ := min R₀ (1 / 3)
  have hR1 : R ≤ 1 := le_trans (min_le_right R₀ (1 / 3)) (by norm_num)
  have hG1 := hG1₀.mono (min_le_left R₀ (1 / 3))
  obtain ⟨hTR, _, hevR, _⟩ := seriesG1Tilde_onOpenDisc_of_seriesG1 (by norm_num) hR1 hG1
  refine ⟨R, lt_min hR₀_pos (by norm_num), hR1, hTR, fun η hη ↦ ?_⟩
  have hη₀ : |η| < R₀ := lt_of_lt_of_le hη (min_le_left R₀ (1 / 3))
  have hη_third : |η| < 1 / 3 := lt_of_lt_of_le hη (min_le_right R₀ (1 / 3))
  rcases abs_lt.mp hη_third with ⟨hη_lo, hη_hi⟩
  have h1m_pos : 0 < 1 - η := by linarith
  have hηm : η - 1 ≠ 0 := by linarith
  set z : ℝ := η / (η - 1)
  have hz_abs : |z| < 1 / 2 := by
    have hz_eq : z = -η / (1 - η) := by dsimp only [z]; field_simp [hηm, h1m_pos.ne']; ring
    rw [hz_eq, abs_div, abs_neg, abs_of_pos h1m_pos, div_lt_iff₀ h1m_pos]; linarith
  have hz_div : z / (z - 1) = η := by
    dsimp only [z]
    have hz1' : η / (η - 1) - 1 = 1 / (η - 1) := by field_simp [hηm]; ring
    rw [hz1']; field_simp [hηm]
  have h1z : 1 - z = (1 - η)⁻¹ := by dsimp only [z]; field_simp [hηm, h1m_pos.ne']; ring
  have hc : ∀ k : ℕ, (3 / 2 : ℝ) + k ≠ 0 := fun k h ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hpf := real_kummer_pfaff_left (1 / 3 : ℝ) (2 / 3) hc
    (by linarith [(abs_lt.mp hz_abs).1]) (abs_lt.mp hz_abs).2
  rw [show (3 / 2 : ℝ) - 2 / 3 = 5 / 6 by norm_num, hz_div] at hpf
  set u : ℝ := discCoeff (K := ℝ) 3 * z
  have hu : |u| < discCoeff (K := ℝ) 3 := by
    have hd_pos : 0 < discCoeff (K := ℝ) 3 := discCoeff_pos (by norm_num)
    dsimp only [u]; rw [abs_mul, abs_of_pos hd_pos]
    nlinarith [(abs_lt.mp hz_abs).1, (abs_lt.mp hz_abs).2]
  have hhyp_eq_fc :
      ordinaryHypergeometric (1 / 3 : ℝ) (2 / 3) (3 / 2) z = (fcSeries ℝ 3).evalAt u := by
    rw [← Hypergeometric.generalized_two_one_eq_ordinaryHypergeometric,
      ← (fcParams_three (K := ℝ)).1, ← (fcParams_three (K := ℝ)).2]
    have hhas : HasSum (fun k ↦ (Nat.raneyCatalan 3 k : ℝ) * u ^ k) ((fcSeries ℝ 3).evalAt u) := by
      simpa [coeff_fcSeries] using PowerSeries.OnOpenDisc.hasSum_evalAt
        (fcSeries_onOpenDisc (by norm_num : 2 ≤ 3)).1
        (by simpa [Real.norm_eq_abs] using hu : ‖u‖ < discCoeff (K := ℝ) 3)
    have hterm :
        (fun k ↦ Hypergeometric.generalizedCoeff (fcUpper (K := ℝ) 3) (fcLower (K := ℝ) 3) z k) =
          fun k ↦ (Nat.raneyCatalan 3 k : ℝ) * u ^ k := by
      ext k
      have hz_u : z = u / discCoeff (K := ℝ) 3 := by
        dsimp only [u]; field_simp [(discCoeff_pos (by norm_num : 2 ≤ 3)).ne']
      rw [hz_u, generalizedCoeff_fc_eq_raneyCatalan (by norm_num : 3 ≤ 3)]
    rw [Hypergeometric.generalized_def, hterm, hhas.tsum_eq]
  have hu_eq : u = -discCoeff (K := ℝ) 3 * η / (1 - η) := by
    dsimp only [u, z]; field_simp [hηm, h1m_pos.ne']; ring
  obtain ⟨hres₂, hy2_bound⟩ := hG1_prop η hη₀
  have hy_eq := fcSeries_evalAt_eq_seriesG1_of_small (by norm_num) hR₀_half hRB_le hη₀ hu hu_eq
    hres₂ hy2_bound
  have hcancel : (1 - η) ^ (-(1 / ((3 : ℕ) : ℝ))) * (1 - z) ^ (-(1 / 3 : ℝ)) = 1 := by
    rw [h1z, Real.inv_rpow h1m_pos.le, ← Real.rpow_neg h1m_pos.le, neg_neg,
      ← Real.rpow_add h1m_pos]
    norm_num
  rw [(hevR η hη).1, ← hy_eq, ← hhyp_eq_fc, hpf, ← mul_assoc, hcancel, one_mul]

/-- Non-vacuity and numerical confirmation witness at `(p, q) = (6, 2)` for `n = 3, 4, 5`
(`CC26_4.tex:1005,1014-1031`): `G̃₁` converges on the open disc of radius `1 / 8`, agrees exactly
with `-(q / p) * G₁(η)` and `-(q / p) * _{n-1}F_{n-2}(fcUpper n; fcLower n; fcParam n 6 2)` as a
root of `x^n + 6 x + 2 = 0`, and satisfies the `signedNthRoot` formula at `n = 3, 5`. -/
theorem section7_numerical_confirmation_p6_q2 :
    let p : ℝ := 6
    let q : ℝ := 2
    (seriesG1Tilde ℝ 3).OnOpenDisc (1 / 8) ∧
      (seriesG1Tilde ℝ 4).OnOpenDisc (1 / 8) ∧
      (seriesG1Tilde ℝ 5).OnOpenDisc (1 / 8) ∧
      Hypergeometric.generalized (fcUpper (K := ℝ) 3) (fcLower (K := ℝ) 3) (fcParam 3 p q) =
        (1 - fcParam 3 p q) ^ (-(1 / (3 : ℝ))) *
          (seriesG1Tilde ℝ 3).evalAt (etaParam 3 p q) ∧
      Hypergeometric.generalized (fcUpper (K := ℝ) 4) (fcLower (K := ℝ) 4) (fcParam 4 p q) =
        (1 - fcParam 4 p q) ^ (-(1 / (4 : ℝ))) *
          (seriesG1Tilde ℝ 4).evalAt (etaParam 4 p q) ∧
      Hypergeometric.generalized (fcUpper (K := ℝ) 5) (fcLower (K := ℝ) 5) (fcParam 5 p q) =
        (1 - fcParam 5 p q) ^ (-(1 / (5 : ℝ))) *
          (seriesG1Tilde ℝ 5).evalAt (etaParam 5 p q) ∧
      signedNthRoot 3 (q * alphaCoeff (K := ℝ) 3 1 * etaParam 3 p q) *
          (seriesG1Tilde ℝ 3).evalAt (etaParam 3 p q) =
        -(q / p) * (seriesG1 ℝ 3).evalAt (etaParam 3 p q) ∧
      signedNthRoot 5 (q * alphaCoeff (K := ℝ) 5 1 * etaParam 5 p q) *
          (seriesG1Tilde ℝ 5).evalAt (etaParam 5 p q) =
        -(q / p) * (seriesG1 ℝ 5).evalAt (etaParam 5 p q) ∧
      (trinomialPoly 3 p q).eval
        (signedNthRoot 3 (q * alphaCoeff (K := ℝ) 3 1 * etaParam 3 p q) *
          (seriesG1Tilde ℝ 3).evalAt (etaParam 3 p q)) = 0 ∧
      (trinomialPoly 5 p q).eval
        (signedNthRoot 5 (q * alphaCoeff (K := ℝ) 5 1 * etaParam 5 p q) *
          (seriesG1Tilde ℝ 5).evalAt (etaParam 5 p q)) = 0 := by
  intro p q
  rcases fc_example_six_two with ⟨_, _, _, _, _, _, _, _, _, _, _, _,
    hG1_3, hη3, hG1_4, hη4, hG1_5, hη5, heq3, heq4, heq5, hroot3, _, hroot5, _, _, _⟩
  have hD3 : trinomialDiscriminant 3 p q ≠ 0 := by rw [trinomialDiscriminant_def]; norm_num
  have hD4 : trinomialDiscriminant 4 p q ≠ 0 := by rw [trinomialDiscriminant_def]; norm_num
  have hD5 : trinomialDiscriminant 5 p q ≠ 0 := by rw [trinomialDiscriminant_def]; norm_num
  obtain ⟨hT3, _, hev3, _⟩ := seriesG1Tilde_onOpenDisc_of_seriesG1 (by norm_num) (by norm_num) hG1_3
  obtain ⟨hT4, _, _, _⟩ := seriesG1Tilde_onOpenDisc_of_seriesG1 (by norm_num) (by norm_num) hG1_4
  obtain ⟨hT5, _, hev5, _⟩ := seriesG1Tilde_onOpenDisc_of_seriesG1 (by norm_num) (by norm_num) hG1_5
  have hqp : -(q / p) ≠ 0 := by norm_num
  have hhyp3 :
      Hypergeometric.generalized (fcUpper (K := ℝ) 3) (fcLower (K := ℝ) 3) (fcParam 3 p q) =
        (1 - fcParam 3 p q) ^ (-(1 / (3 : ℝ))) * (seriesG1Tilde ℝ 3).evalAt (etaParam 3 p q) := by
    rw [← mul_left_cancel₀ hqp heq3]
    exact evalAt_seriesG1_eq_rpow_mul_seriesG1Tilde (by norm_num) (by norm_num) hG1_3
      (by norm_num) hD3 hη3
  have hhyp4 :
      Hypergeometric.generalized (fcUpper (K := ℝ) 4) (fcLower (K := ℝ) 4) (fcParam 4 p q) =
        (1 - fcParam 4 p q) ^ (-(1 / (4 : ℝ))) * (seriesG1Tilde ℝ 4).evalAt (etaParam 4 p q) := by
    rw [← mul_left_cancel₀ hqp heq4]
    exact evalAt_seriesG1_eq_rpow_mul_seriesG1Tilde (by norm_num) (by norm_num) hG1_4
      (by norm_num) hD4 hη4
  have hhyp5 :
      Hypergeometric.generalized (fcUpper (K := ℝ) 5) (fcLower (K := ℝ) 5) (fcParam 5 p q) =
        (1 - fcParam 5 p q) ^ (-(1 / (5 : ℝ))) * (seriesG1Tilde ℝ 5).evalAt (etaParam 5 p q) := by
    rw [← mul_left_cancel₀ hqp heq5]
    exact evalAt_seriesG1_eq_rpow_mul_seriesG1Tilde (by norm_num) (by norm_num) hG1_5
      (by norm_num) hD5 hη5
  have hs3 :
      signedNthRoot 3 (q * alphaCoeff (K := ℝ) 3 1 * etaParam 3 p q) *
          (seriesG1Tilde ℝ 3).evalAt (etaParam 3 p q) =
        -(q / p) * (seriesG1 ℝ 3).evalAt (etaParam 3 p q) := by
    apply (by decide : Odd 3).pow_injective; dsimp only
    rw [mul_pow, signedNthRoot_pow (by decide : Odd 3), (hev3 _ hη3).2,
      root_pow_eq_shiftedAlpha_of_eval_zero_real (by norm_num) hG1_3 (by norm_num) hη3
        (heq3.symm ▸ hroot3)]
  have hs5 :
      signedNthRoot 5 (q * alphaCoeff (K := ℝ) 5 1 * etaParam 5 p q) *
          (seriesG1Tilde ℝ 5).evalAt (etaParam 5 p q) =
        -(q / p) * (seriesG1 ℝ 5).evalAt (etaParam 5 p q) := by
    apply (by decide : Odd 5).pow_injective; dsimp only
    rw [mul_pow, signedNthRoot_pow (by decide : Odd 5), (hev5 _ hη5).2,
      root_pow_eq_shiftedAlpha_of_eval_zero_real (by norm_num) hG1_5 (by norm_num) hη5
        (heq5.symm ▸ hroot5)]
  exact ⟨hT3, hT4, hT5, hhyp3, hhyp4, hhyp5, hs3, hs5,
    hs3.symm ▸ (heq3.symm ▸ hroot3), hs5.symm ▸ (heq5.symm ▸ hroot5)⟩

end KummerMatching

end Papers.arxiv_2606_23750
