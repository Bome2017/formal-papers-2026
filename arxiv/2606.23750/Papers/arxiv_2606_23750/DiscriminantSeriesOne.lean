module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. R. Mane, "Power series for roots of a
   trinomial and Kummer-like identities for higher order hypergeometric series",
   arXiv:2606.23750, https://arxiv.org/abs/2606.23750. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_23750.TrinomialDefs
public import Papers.arxiv_2606_23750.DiscriminantSeriesCore

/-!
# Discriminant Series I (`G₁`–`G₄`, Section 3)

This module formalizes the universal positive-radius majorant existence theorem for
`implicitResidual` and Section 3 (`CC26_4.tex:392-608`) of S. R. Mane, *Power series for roots
of a trinomial and Kummer-like identities for higher order hypergeometric series*
(`arXiv:2606.23750`), under standard Lean axioms:

1. **Universal positive-radius majorant**: any solution `T` of `implicitResidual n c₁ c₂ d₁ d₂ T =
   0` with `constantCoeff T = 0` is analytic on an open disc of strictly positive radius `R > 0`.
2. **Section 3.1 (`G₁` / `G₂`, `α_k` in `η = etaParam n p q`)**: recurrence `alphaCoeff`, formal
   series `seriesAlpha`, exact `implicitResidual = 0` identity, open-disc root equation for
   `x^n + p x + q = 0`, even/odd parity forms (`eq:qnpn1`, `eq:qnpn2`), and parameter symmetries.
3. **Section 3.2 (`G₃` / `G₄`, `β_k` in `χ = chiParam n p q`)**: recurrence `betaCoeff`, exact
   `implicitResidual = 0` identity, open-disc root equation for `r^n + p r + (1 - D_n) q = 0`,
   repaired original-trinomial substitution `qEff1 = q / (1 - D_n)` (`rEff1`), symmetries, and
   formal disproof + repair of Erratum #3 (`CC26_4.tex:534`, missing `D_n` factor in `β₁`).
-/

public section

namespace Papers.arxiv_2606_23750

open scoped BigOperators Nat PowerSeries

/-! ### Universal positive-radius majorant theorem -/

section UniversalMajorant

private lemma pow_one_add_sub_one_sub_nsmul_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (n : ℕ) :
    (1 + x) ^ n - 1 - (n : ℝ) * x ≤ (2 : ℝ) ^ n * x ^ 2 := by
  rcases le_or_gt n 1 with hn | hn
  · interval_cases n
    · simp only [pow_zero, sub_self, CharP.cast_eq_zero, zero_mul, one_mul]
      exact sq_nonneg x
    · simp only [pow_one, add_sub_cancel_left, Nat.cast_one, one_mul, sub_self]
      positivity
  · rw [add_comm 1 x, add_pow]
    have hsplit :
        ∑ j ∈ Finset.range (n + 1), x ^ j * (1 : ℝ) ^ (n - j) * (n.choose j : ℝ) =
          1 + (n : ℝ) * x +
            ∑ j ∈ Finset.Ico 2 (n + 1), x ^ j * (n.choose j : ℝ) := by
      rw [← Finset.sum_range_add_sum_Ico _ (by omega : 2 ≤ n + 1),
        Finset.sum_range_succ, Finset.sum_range_one]
      simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one,
        pow_one, Nat.choose_one_right]
      ring
    rw [hsplit]
    have hsum_le :
        ∑ j ∈ Finset.Ico 2 (n + 1), x ^ j * (n.choose j : ℝ) ≤
          ∑ j ∈ Finset.Ico 2 (n + 1), x ^ 2 * (n.choose j : ℝ) := by
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hj2 : 2 ≤ j := (Finset.mem_Ico.mp hj).1
      exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hx0 hx1 hj2) (Nat.cast_nonneg _)
    have hchoose_le :
        ∑ j ∈ Finset.Ico 2 (n + 1), (n.choose j : ℝ) ≤ (2 : ℝ) ^ n := by
      have hsub := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.Ico_subset_Ico_left (Nat.zero_le 2) :
          Finset.Ico 2 (n + 1) ⊆ Finset.Ico 0 (n + 1))
        (fun j _ _ ↦ (Nat.cast_nonneg (n.choose j) : (0 : ℝ) ≤ n.choose j))
      have hbin : ∑ j ∈ Finset.Ico 0 (n + 1), (n.choose j : ℝ) = (2 : ℝ) ^ n := by
        rw [← Finset.range_eq_Ico]
        exact_mod_cast Nat.sum_range_choose n
      exact hsub.trans_eq hbin
    calc
      1 + (n : ℝ) * x + ∑ j ∈ Finset.Ico 2 (n + 1), x ^ j * (n.choose j : ℝ) -
          1 - (n : ℝ) * x
        = ∑ j ∈ Finset.Ico 2 (n + 1), x ^ j * (n.choose j : ℝ) := by ring
      _ ≤ ∑ j ∈ Finset.Ico 2 (n + 1), x ^ 2 * (n.choose j : ℝ) := hsum_le
      _ = x ^ 2 * ∑ j ∈ Finset.Ico 2 (n + 1), (n.choose j : ℝ) := by rw [← Finset.mul_sum]
      _ ≤ x ^ 2 * (2 : ℝ) ^ n := mul_le_mul_of_nonneg_left hchoose_le (sq_nonneg x)
      _ = (2 : ℝ) ^ n * x ^ 2 := by ring

private lemma pow_one_add_sub_one_sub_nsmul_nonneg' {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    0 ≤ (1 + x) ^ n - 1 - (n : ℝ) * x := by
  induction n with
  | zero => simp
  | succ m ih =>
    have h1 : (1 + x) ^ (m + 1) = (1 + x) ^ m * (1 + x) := pow_succ (1 + x) m
    have hm : 0 ≤ (m : ℝ) * x ^ 2 := mul_nonneg (Nat.cast_nonneg m) (sq_nonneg x)
    push_cast
    nlinarith

/-- Universal positive-radius open-disc existence: any formal solution `T : ℝ⟦X⟧` of
`implicitResidual n c₁ c₂ d₁ d₂ T = 0` with `constantCoeff T = 0` converges on an open disc of
strictly positive radius `R > 0`, as do `1 + T` and its complexification. -/
theorem exists_pos_radius_onOpenDisc_of_implicitResidual
    {n : ℕ} {c₁ c₂ d₁ d₂ : ℝ} {T : ℝ⟦X⟧}
    (hT : PowerSeries.constantCoeff T = 0)
    (hres : implicitResidual n c₁ c₂ d₁ d₂ T = 0) :
    ∃ R : ℝ, 0 < R ∧ T.OnOpenDisc R ∧ (1 + T).OnOpenDisc R ∧
      (PowerSeries.map Complex.ofRealHom (1 + T)).OnOpenDisc R := by
  let a : ℝ := |c₁|
  let b : ℝ := |c₂|
  let u₁ : ℝ := |d₁|
  let u₂ : ℝ := |d₂|
  let K : ℝ := u₁ * (2 : ℝ) ^ n + 1
  have hK : 1 ≤ K := by
    have : 0 ≤ u₁ * (2 : ℝ) ^ n := mul_nonneg (abs_nonneg d₁) (by positivity)
    dsimp only [K]
    linarith
  let M₀ : ℝ := 1 / (2 * K)
  have hM₀_pos : 0 < M₀ := by dsimp only [M₀]; positivity
  have hM₀_le_half : M₀ ≤ 1 / 2 := by
    dsimp only [M₀]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hM₀_le_one : M₀ ≤ 1 := hM₀_le_half.trans (by norm_num)
  let D : ℝ := a + b * M₀ + u₂ * (2 : ℝ) ^ n + 1
  have hD_pos : 0 < D := by
    have ha : 0 ≤ a := abs_nonneg c₁
    have hb : 0 ≤ b * M₀ := mul_nonneg (abs_nonneg c₂) hM₀_pos.le
    have hu : 0 ≤ u₂ * (2 : ℝ) ^ n := mul_nonneg (abs_nonneg d₂) (by positivity)
    dsimp only [D]
    linarith
  let R : ℝ := (M₀ / 2) / D
  have hR_pos : 0 < R := div_pos (half_pos hM₀_pos) hD_pos
  have htail : (1 + M₀) ^ n - 1 - (n : ℝ) * M₀ ≤ (2 : ℝ) ^ n * M₀ ^ 2 :=
    pow_one_add_sub_one_sub_nsmul_le hM₀_pos.le hM₀_le_one n
  have htail_nn : 0 ≤ (1 + M₀) ^ n - 1 - (n : ℝ) * M₀ :=
    pow_one_add_sub_one_sub_nsmul_nonneg' hM₀_pos.le n
  have hu₁_bound : u₁ * ((1 + M₀) ^ n - 1 - (n : ℝ) * M₀) ≤ M₀ / 2 := by
    have h1 : u₁ * ((1 + M₀) ^ n - 1 - (n : ℝ) * M₀) ≤ (u₁ * (2 : ℝ) ^ n * M₀) * M₀ := by
      calc
        u₁ * ((1 + M₀) ^ n - 1 - (n : ℝ) * M₀)
          ≤ u₁ * ((2 : ℝ) ^ n * M₀ ^ 2) := mul_le_mul_of_nonneg_left htail (abs_nonneg d₁)
        _ = (u₁ * (2 : ℝ) ^ n * M₀) * M₀ := by ring
    have h2 : u₁ * (2 : ℝ) ^ n * M₀ ≤ 1 / 2 := by
      have hden : 0 < 2 * (u₁ * (2 : ℝ) ^ n + 1) := by positivity
      dsimp only [M₀, K]
      rw [mul_one_div, div_le_iff₀ hden]
      have : 0 ≤ u₁ * (2 : ℝ) ^ n := by positivity
      linarith
    exact h1.trans ((mul_le_mul_of_nonneg_right h2 hM₀_pos.le).trans_eq (by ring))
  have hR_bound :
      a * R + b * R * M₀ + u₂ * R * ((1 + M₀) ^ n - 1 - (n : ℝ) * M₀) ≤ M₀ / 2 := by
    have hsq : M₀ ^ 2 ≤ 1 := by nlinarith
    have htail_le : (1 + M₀) ^ n - 1 - (n : ℝ) * M₀ ≤ (2 : ℝ) ^ n := by
      calc
        (1 + M₀) ^ n - 1 - (n : ℝ) * M₀ ≤ (2 : ℝ) ^ n * M₀ ^ 2 := htail
        _ ≤ (2 : ℝ) ^ n * 1 := mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = (2 : ℝ) ^ n := mul_one _
    have hD_le : a + b * M₀ + u₂ * ((1 + M₀) ^ n - 1 - (n : ℝ) * M₀) ≤ D := by
      have hu2 : u₂ * ((1 + M₀) ^ n - 1 - (n : ℝ) * M₀) ≤ u₂ * (2 : ℝ) ^ n :=
        mul_le_mul_of_nonneg_left htail_le (abs_nonneg d₂)
      dsimp only [D]
      linarith
    calc
      a * R + b * R * M₀ + u₂ * R * ((1 + M₀) ^ n - 1 - (n : ℝ) * M₀)
        = R * (a + b * M₀ + u₂ * ((1 + M₀) ^ n - 1 - (n : ℝ) * M₀)) := by ring
      _ ≤ R * D := mul_le_mul_of_nonneg_left hD_le hR_pos.le
      _ = M₀ / 2 := by dsimp only [R]; exact div_mul_cancel₀ _ hD_pos.ne'
  have hmaj :
      a * R + b * R * M₀ + (u₁ + u₂ * R) * ((1 + M₀) ^ n - 1 - (n : ℝ) * M₀) ≤ M₀ := by
    linarith
  refine ⟨R, hR_pos,
    onOpenDisc_of_implicitResidual hT hres le_rfl le_rfl le_rfl le_rfl hR_pos.le hM₀_pos.le hmaj,
    one_add_onOpenDisc_of_implicitResidual hT hres le_rfl le_rfl le_rfl le_rfl hR_pos.le hM₀_pos.le
      hmaj,
    map_complex_onOpenDisc_of_implicitResidual hT hres le_rfl le_rfl le_rfl le_rfl hR_pos.le
      hM₀_pos.le hmaj⟩

/-- Universal positive-radius open-disc evaluation bundle for `implicitResidual = 0`. -/
theorem exists_pos_radius_evalAt_implicit_eq_zero
    {n : ℕ} {c₁ c₂ d₁ d₂ : ℝ} {T : ℝ⟦X⟧}
    (hT : PowerSeries.constantCoeff T = 0)
    (hres : implicitResidual n c₁ c₂ d₁ d₂ T = 0) :
    ∃ R : ℝ, 0 < R ∧ T.OnOpenDisc R ∧ (1 + T).OnOpenDisc R ∧
      (PowerSeries.map Complex.ofRealHom (1 + T)).OnOpenDisc R ∧
      (∀ x : ℝ, |x| < R →
        c₁ * x + c₂ * (x * ((1 + T).evalAt x - 1)) +
          (d₁ + d₂ * x) * ((1 + T).evalAt x ^ n - 1 - (n : ℝ) * ((1 + T).evalAt x - 1)) -
          ((1 + T).evalAt x - 1) = 0) ∧
      (∀ z : ℂ, ‖z‖ < R →
        (c₁ : ℂ) * z +
          (c₂ : ℂ) * (z * ((PowerSeries.map Complex.ofRealHom (1 + T)).evalAt z - 1)) +
          ((d₁ : ℂ) + (d₂ : ℂ) * z) *
            ((PowerSeries.map Complex.ofRealHom (1 + T)).evalAt z ^ n - 1 -
              (n : ℂ) * ((PowerSeries.map Complex.ofRealHom (1 + T)).evalAt z - 1)) -
          ((PowerSeries.map Complex.ofRealHom (1 + T)).evalAt z - 1) = 0) := by
  obtain ⟨R, hR, hTd, h1Td, hCd⟩ := exists_pos_radius_onOpenDisc_of_implicitResidual hT hres
  exact ⟨R, hR, hTd, h1Td, hCd,
    fun x hx ↦ evalAt_implicit_eq_zero_real hTd hres hx,
    fun z hz ↦ evalAt_implicit_eq_zero_complex hTd hres hz⟩

end UniversalMajorant

/-! ### Section 3.1: `G₁` / `G₂` (`α_k` in `η = etaParam n p q`) -/

section SeriesG1G2

/-- Recursive coefficients `α_k` (`CC26_4.tex:405-445`) of the inverse-discriminant series `G₁`
(`n` even) and `G₂` (`n` odd) in `η = etaParam n p q`. -/
noncomputable def alphaCoeff {K : Type*} [Field K] (n : ℕ) : ℕ → K
  | 0 => 1
  | 1 => -discCoeff n
  | k + 2 =>
    (1 - (n : K) * discCoeff n) * alphaCoeff n (k + 1) -
      discCoeff n *
        tailPowerCoeff (fun m ↦ if _ : m < k + 2 then alphaCoeff n m else 0) n (k + 1)
termination_by k => k

/-- Value of `alphaCoeff` at `k = 0`. -/
@[simp] theorem alphaCoeff_zero {K : Type*} [Field K] (n : ℕ) :
    alphaCoeff (K := K) n 0 = 1 := by
  rw [alphaCoeff]

/-- Value of `alphaCoeff` at `k = 1` (`CC26_4.tex:412`). -/
@[simp] theorem alphaCoeff_one {K : Type*} [Field K] (n : ℕ) :
    alphaCoeff (K := K) n 1 = -discCoeff n := by
  rw [alphaCoeff]

/-- Recurrence relation for `alphaCoeff` at `k + 2` (`CC26_4.tex:445`). -/
theorem alphaCoeff_add_two {K : Type*} [Field K] (n k : ℕ) :
    alphaCoeff (K := K) n (k + 2) =
      (1 - (n : K) * discCoeff n) * alphaCoeff n (k + 1) -
        discCoeff n * tailPowerCoeff (alphaCoeff (K := K) n) n (k + 1) := by
  rw [alphaCoeff]
  have hcongr :
      tailPowerCoeff (fun m ↦ if _ : m < k + 2 then alphaCoeff (K := K) n m else 0) n (k + 1) =
        tailPowerCoeff (alphaCoeff (K := K) n) n (k + 1) :=
    tailPowerCoeff_congr fun m hm ↦ by simp [Nat.lt_trans hm (Nat.lt_succ_self (k + 1))]
  rw [hcongr]

/-- Definitional expansion of `alphaCoeff`. -/
theorem alphaCoeff_def {K : Type*} [Field K] (n k : ℕ) :
    alphaCoeff (K := K) n k =
      match k with
      | 0 => 1
      | 1 => -discCoeff n
      | m + 2 =>
        (1 - (n : K) * discCoeff n) * alphaCoeff n (m + 1) -
          discCoeff n * tailPowerCoeff (alphaCoeff (K := K) n) n (m + 1) := by
  rcases k with _ | _ | m
  · exact alphaCoeff_zero n
  · exact alphaCoeff_one n
  · exact alphaCoeff_add_two n m

/-- Quadratic (`n = 2`) first coefficients of `alphaCoeff`: `-1/4, -1/8, -5/64`. -/
theorem alphaCoeff_two_values {K : Type*} [Field K] [CharZero K] :
    alphaCoeff (K := K) 2 1 = -1 / 4 ∧
      alphaCoeff (K := K) 2 2 = -1 / 8 ∧
      alphaCoeff (K := K) 2 3 = -5 / 64 := by
  have ha1 : alphaCoeff (K := K) 2 1 = -1 / 4 := by
    rw [alphaCoeff_one, discCoeff_two]
    ring
  have hM1 : tailPowerCoeff (alphaCoeff (K := K) 2) 2 1 = 0 := tailPowerCoeff_one _ _
  have ha2 : alphaCoeff (K := K) 2 2 = -1 / 8 := by
    rw [alphaCoeff_add_two, ha1, hM1, discCoeff_two]
    norm_num
  have hM2 : tailPowerCoeff (alphaCoeff (K := K) 2) 2 2 = (1 / 16 : K) := by
    rw [tailPowerCoeff_of_two_le _ _ (le_refl 2), truncPoly_def, Finset.sum_range_succ,
      Finset.sum_range_one, alphaCoeff_zero, ha1]
    have hpoly :
        Polynomial.C (1 : K) * Polynomial.X ^ 0 + Polynomial.C (-1 / 4 : K) * Polynomial.X ^ 1 =
          1 + Polynomial.C (-1 / 4 : K) * Polynomial.X := by
      simp
    have h2x :
        2 * (Polynomial.C (-1 / 4 : K) * Polynomial.X) =
          Polynomial.C (-1 / 2 : K) * Polynomial.X := by
      rw [← mul_assoc, ← map_ofNat Polynomial.C 2, ← map_mul]
      norm_num
    rw [hpoly, add_pow_two, one_pow, mul_one, h2x, mul_pow, ← Polynomial.C_pow]
    simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul_X,
      Polynomial.coeff_C_mul_X_pow]
    norm_num
  have ha3 : alphaCoeff (K := K) 2 3 = -5 / 64 := by
    rw [alphaCoeff_add_two, ha2, hM2, discCoeff_two]
    norm_num
  exact ⟨ha1, ha2, ha3⟩

/-- Formal power series `G₁(X) = ∑' k, α_k X^k` (`CC26_4.tex:405`, even-`n` label). -/
noncomputable def seriesG1 (K : Type*) [Field K] (n : ℕ) : K⟦X⟧ :=
  PowerSeries.mk (alphaCoeff n)

/-- Formal power series `G₂(X) = ∑' k, α_k X^k` (`CC26_4.tex:432`, odd-`n` label). -/
noncomputable def seriesG2 (K : Type*) [Field K] (n : ℕ) : K⟦X⟧ :=
  seriesG1 K n

/-- Definitional expansion of `seriesG1`. -/
theorem seriesG1_def (K : Type*) [Field K] (n : ℕ) :
    seriesG1 K n = PowerSeries.mk (alphaCoeff n) := by
  rfl

/-- Definitional equality `seriesG2 = seriesG1`. -/
theorem seriesG2_eq_seriesG1 (K : Type*) [Field K] (n : ℕ) :
    seriesG2 K n = seriesG1 K n := by
  rfl

/-- Coefficient of `X^k` in `seriesG1 K n`. -/
@[simp] theorem coeff_seriesG1 {K : Type*} [Field K] (n k : ℕ) :
    PowerSeries.coeff k (seriesG1 K n) = alphaCoeff (K := K) n k := by
  rw [seriesG1_def, PowerSeries.coeff_mk]

/-- Constant term of `seriesG1 K n` is `1`. -/
@[simp] theorem constantCoeff_seriesG1 (K : Type*) [Field K] (n : ℕ) :
    PowerSeries.constantCoeff (seriesG1 K n) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_seriesG1, alphaCoeff_zero]

/-- Formal `implicitResidual = 0` equation satisfied by `T = seriesG1 K n - 1`. -/
theorem implicitResidual_seriesG1_sub_one (K : Type*) [Field K] (n : ℕ) :
    implicitResidual n (-discCoeff (K := K) n) (1 - (n : K) * discCoeff n) 0 (-discCoeff n)
      (seriesG1 K n - 1) = 0 := by
  apply implicitResidual_eq_zero_of_coeff_eq
  · simp [PowerSeries.coeff_zero_eq_constantCoeff]
  · simp [PowerSeries.coeff_one]
  · intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [show m + 2 - 1 = m + 1 by omega, zero_mul, add_zero]
    have hT0 : PowerSeries.constantCoeff (seriesG1 K n - 1) = 0 := by
      simp
    rw [tailPowerCoeff_one_add hT0]
    have hc1 : PowerSeries.coeff (m + 2) (seriesG1 K n - 1) = alphaCoeff (K := K) n (m + 2) := by
      rw [map_sub, coeff_seriesG1, PowerSeries.coeff_one,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), sub_zero]
    have hc2 : PowerSeries.coeff (m + 1) (seriesG1 K n - 1) = alphaCoeff (K := K) n (m + 1) := by
      rw [map_sub, coeff_seriesG1, PowerSeries.coeff_one,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), sub_zero]
    have hcongr :
        tailPowerCoeff (fun i ↦ if i = 0 then 1 else PowerSeries.coeff i (seriesG1 K n - 1))
            n (m + 1) =
          tailPowerCoeff (alphaCoeff (K := K) n) n (m + 1) := by
      refine tailPowerCoeff_congr fun i _ ↦ ?_
      rcases i with _ | i
      · simp
      · simp [PowerSeries.coeff_one]
    rw [hc1, hc2, hcongr, alphaCoeff_add_two, neg_mul]
    ring

/-- Open-disc analyticity and polynomial residual for `seriesG1 ℝ n` (`CC26_4.tex:405-445`). -/
theorem seriesG1_onOpenDisc_and_residual (n : ℕ) :
    ∃ R : ℝ, 0 < R ∧ (seriesG1 ℝ n).OnOpenDisc R ∧
      (PowerSeries.map Complex.ofRealHom (seriesG1 ℝ n)).OnOpenDisc R ∧
      (∀ η : ℝ, |η| < R →
        -discCoeff n * η * (seriesG1 ℝ n).evalAt η ^ n -
          (1 - η) * ((seriesG1 ℝ n).evalAt η - 1) = 0) ∧
      (∀ η : ℂ, ‖η‖ < R →
        -(discCoeff (K := ℂ) n) * η *
            (PowerSeries.map Complex.ofRealHom (seriesG1 ℝ n)).evalAt η ^ n -
          (1 - η) * ((PowerSeries.map Complex.ofRealHom (seriesG1 ℝ n)).evalAt η - 1) = 0) := by
  have hT0 : PowerSeries.constantCoeff (seriesG1 ℝ n - 1) = 0 := by simp
  obtain ⟨R, hR, _, h1Td, hCd, hreal, hcx⟩ :=
    exists_pos_radius_evalAt_implicit_eq_zero hT0 (implicitResidual_seriesG1_sub_one ℝ n)
  rw [add_sub_cancel] at h1Td hCd
  refine ⟨R, hR, h1Td, hCd, ?_, ?_⟩
  · intro η hη
    have h := hreal η hη
    rw [add_sub_cancel] at h
    linear_combination h
  · intro η hη
    have h := hcx η hη
    rw [add_sub_cancel] at h
    have hd : ((discCoeff (K := ℝ) n : ℝ) : ℂ) = discCoeff (K := ℂ) n := by
      rw [discCoeff_def, discCoeff_def]
      push_cast
      rfl
    simp only [Complex.ofReal_neg, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_mul,
      Complex.ofReal_natCast, Complex.ofReal_zero, hd] at h
    linear_combination h

private lemma seriesG1_eval_trinomial_of_residual {K : Type*} [Field K] {n : ℕ} (hn : 1 ≤ n)
    (hn0 : (n : K) ≠ 0) {p q y : K} (hp : p ≠ 0) (hD : trinomialDiscriminant n p q ≠ 0)
    (h1m : 1 - etaParam n p q ≠ 0)
    (hres : -discCoeff n * etaParam n p q * y ^ n - (1 - etaParam n p q) * (y - 1) = 0) :
    (trinomialPoly n p q).eval (-(q / p) * y) = 0 := by
  set η : K := etaParam n p q
  have hqpow := signed_q_pow_div_p_pow_eq_etaParam hn hn0 hD h1m
  have hmul : (-(q / p) * y) ^ n = (-1 : K) ^ n * q ^ n / p ^ n * y ^ n := by
    rw [mul_pow, neg_eq_neg_one_mul (q / p), mul_pow, div_pow]
    ring
  rw [trinomialPoly_eval, hmul, hqpow]
  have hcancel :
      (-q * discCoeff n * (η / (1 - η))) * y ^ n + p * (-(q / p) * y) + q =
        (q / (1 - η)) * (-discCoeff n * η * y ^ n - (1 - η) * (y - 1)) := by
    field_simp [hp, h1m]
    ring
  rw [hcancel, hres, mul_zero]

/-- Open-disc root theorem for `G₁`/`G₂` over `ℝ` (`eq:qnpn1`, `eq:qnpn2`): for `1 ≤ n`, `p ≠ 0`,
`q ≠ 0`, `trinomialDiscriminant n p q ≠ 0`, and `|etaParam n p q| < R`, `-(q/p) * G₁(η)` is a
root of `x^n + p x + q = 0` (`CC26_4.tex:405-456`). -/
theorem seriesG1_eval_trinomial_real {n : ℕ} (hn : 1 ≤ n) :
    ∃ R : ℝ, 0 < R ∧ (seriesG1 ℝ n).OnOpenDisc R ∧
      ∀ {p q : ℝ}, p ≠ 0 → q ≠ 0 → trinomialDiscriminant n p q ≠ 0 →
        1 - etaParam n p q ≠ 0 → |etaParam n p q| < R →
        (trinomialPoly n p q).eval (-(q / p) * (seriesG1 ℝ n).evalAt (etaParam n p q)) = 0 := by
  obtain ⟨R, hR, hdisc, _, hres, _⟩ := seriesG1_onOpenDisc_and_residual n
  refine ⟨R, hR, hdisc, fun {p q} hp _ hD h1m hη ↦ ?_⟩
  exact seriesG1_eval_trinomial_of_residual hn (Nat.cast_ne_zero.mpr (by omega)) hp hD h1m
    (hres _ hη)

/-- Explicit open-disc convergence, enclosure, and real trinomial root evaluation for `G₁`/`G₂`
under a concrete majorant radius `(R, M₀)`. -/
theorem seriesG1_eval_trinomial_real_of_majorant {n : ℕ} (hn : 1 ≤ n) {R M₀ : ℝ}
    (hR : 0 ≤ R) (hM₀ : 0 ≤ M₀)
    (hmaj :
      discCoeff n * R + |1 - (n : ℝ) * discCoeff n| * R * M₀ +
          discCoeff n * R * ((1 + M₀) ^ n - 1 - (n : ℝ) * M₀) ≤ M₀) :
    (seriesG1 ℝ n).OnOpenDisc R ∧
      (∀ η : ℝ, |η| < R → |(seriesG1 ℝ n).evalAt η - 1| ≤ M₀) ∧
      ∀ {p q : ℝ}, p ≠ 0 → q ≠ 0 → trinomialDiscriminant n p q ≠ 0 →
        1 - etaParam n p q ≠ 0 → |etaParam n p q| < R →
        (trinomialPoly n p q).eval (-(q / p) * (seriesG1 ℝ n).evalAt (etaParam n p q)) = 0 := by
  have hT0 : PowerSeries.constantCoeff (seriesG1 ℝ n - 1) = 0 := by simp
  have hresT := implicitResidual_seriesG1_sub_one ℝ n
  have hd_nn : 0 ≤ discCoeff (K := ℝ) n := by rw [discCoeff_def]; positivity
  have hc1 : |-discCoeff (K := ℝ) n| ≤ discCoeff n := by rw [abs_neg, abs_of_nonneg hd_nn]
  have hc2 : |1 - (n : ℝ) * discCoeff n| ≤ |1 - (n : ℝ) * discCoeff n| := le_rfl
  have hd1 : |(0 : ℝ)| ≤ 0 := by norm_num
  have hmaj' :
      discCoeff n * R + |1 - (n : ℝ) * discCoeff n| * R * M₀ +
          (0 + discCoeff n * R) * ((1 + M₀) ^ n - 1 - (n : ℝ) * M₀) ≤ M₀ := by
    simpa [zero_add] using hmaj
  have hdiscT : (seriesG1 ℝ n - 1).OnOpenDisc R :=
    onOpenDisc_of_implicitResidual hT0 hresT hc1 hc2 hd1 hc1 hR hM₀ hmaj'
  have hdisc : (seriesG1 ℝ n).OnOpenDisc R := by
    have h1 := one_add_onOpenDisc_of_implicitResidual hT0 hresT hc1 hc2 hd1 hc1 hR hM₀ hmaj'
    rwa [add_sub_cancel] at h1
  refine ⟨hdisc, fun η hη ↦ ?_, fun {p q} hp _ hD h1m hη ↦ ?_⟩
  · have hb := abs_evalAt_sub_one_le_of_majorant hT0 hresT hc1 hc2 hd1 hc1 hR hM₀ hmaj' hη
    rwa [add_sub_cancel] at hb
  · have hev := evalAt_implicit_eq_zero_real hdiscT hresT hη
    rw [add_sub_cancel] at hev
    have hresη : -discCoeff n * etaParam n p q * (seriesG1 ℝ n).evalAt (etaParam n p q) ^ n -
        (1 - etaParam n p q) * ((seriesG1 ℝ n).evalAt (etaParam n p q) - 1) = 0 := by
      linear_combination hev
    exact seriesG1_eval_trinomial_of_residual hn (Nat.cast_ne_zero.mpr (by omega)) hp hD h1m hresη

/-- Open-disc root theorem for `G₁`/`G₂` over `ℂ`: for `1 ≤ n`, `p q : ℂ` with `p ≠ 0`, `q ≠ 0`,
`D ≠ 0`, `1 - η ≠ 0`, and `‖etaParam n p q‖ < R`, `-(q/p) * G₁(η)` is a root of `x^n + p x + q =
0` over `ℂ`. -/
theorem seriesG1_eval_trinomial_complex {n : ℕ} (hn : 1 ≤ n) :
    ∃ R : ℝ, 0 < R ∧ (PowerSeries.map Complex.ofRealHom (seriesG1 ℝ n)).OnOpenDisc R ∧
      ∀ {p q : ℂ}, p ≠ 0 → q ≠ 0 → trinomialDiscriminant n p q ≠ 0 →
        1 - etaParam n p q ≠ 0 → ‖etaParam n p q‖ < R →
        (trinomialPoly n p q).eval
          (-(q / p) * (PowerSeries.map Complex.ofRealHom (seriesG1 ℝ n)).evalAt (etaParam n p q))
          = 0 := by
  obtain ⟨R, hR, _, hdisc, _, hres⟩ := seriesG1_onOpenDisc_and_residual n
  refine ⟨R, hR, hdisc, fun {p q} hp _ hD h1m hη ↦ ?_⟩
  exact seriesG1_eval_trinomial_of_residual hn (Nat.cast_ne_zero.mpr (by omega)) hp hD h1m
    (hres _ hη)

/-- Symmetries of `G₁` / `G₂` (`CC26_4.tex:449-456`): when `n` is even, replacing `p ↦ -p` sends
the `G₁` root to its negative; when `n` is odd, replacing `q ↦ -q` sends the `G₂` root to its
negative. -/
theorem seriesG1_root_symmetries (n : ℕ) (p q : ℝ) :
    (Even n →
      -(q / (-p)) * (seriesG1 ℝ n).evalAt (etaParam n (-p) q) =
        -(-(q / p) * (seriesG1 ℝ n).evalAt (etaParam n p q))) ∧
    (Odd n →
      -((-q) / p) * (seriesG2 ℝ n).evalAt (etaParam n p (-q)) =
        -(-(q / p) * (seriesG2 ℝ n).evalAt (etaParam n p q))) := by
  constructor
  · intro hn
    rw [etaParam_even_neg_p hn]
    ring
  · intro hn
    rw [etaParam_odd_neg_q hn]
    ring

end SeriesG1G2

/-! ### Section 3.2: `G₃` / `G₄` (`β_k` in `χ = chiParam n p q`) and Erratum #3 -/

section SeriesG3G4

/-- Common denominator `1 - n * D_n = 1 - (n - 1)^(n - 1) / n^(n - 1)` in Sections 3.2 and 4.1. -/
def betaDenom {K : Type*} [Field K] (n : ℕ) : K :=
  1 - (n : K) * discCoeff n

/-- Definitional expansion of `betaDenom`. -/
theorem betaDenom_def {K : Type*} [Field K] (n : ℕ) :
    betaDenom (K := K) n = 1 - (n : K) * discCoeff n := by
  rfl

/-- Simplified formula `betaDenom n = 1 - (n - 1)^(n - 1) / n^(n - 1)` for `1 ≤ n`. -/
theorem betaDenom_eq {K : Type*} [Field K] {n : ℕ} (hn : 1 ≤ n) (hn0 : (n : K) ≠ 0) :
    betaDenom (K := K) n = 1 - ((n - 1 : ℕ) : K) ^ (n - 1) / (n : K) ^ (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [betaDenom_def, discCoeff_def, Nat.add_sub_cancel, pow_succ']
  field_simp [hn0]

/-- Over `ℝ`, `0 < betaDenom n` and `betaDenom n < 1` for all `2 ≤ n`. -/
theorem betaDenom_pos {n : ℕ} (hn : 2 ≤ n) :
    0 < betaDenom (K := ℝ) n ∧ betaDenom (K := ℝ) n < 1 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [betaDenom_eq (by omega) hn0]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1_nn : (0 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hlt_base : ((n - 1 : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : n - 1 < n)
  have hpow_lt : ((n - 1 : ℕ) : ℝ) ^ (n - 1) < (n : ℝ) ^ (n - 1) :=
    pow_lt_pow_left₀ hlt_base hn1_nn (by omega)
  have hpow_pos : (0 : ℝ) < (n : ℝ) ^ (n - 1) := pow_pos hn_pos (n - 1)
  have hdiv_lt : ((n - 1 : ℕ) : ℝ) ^ (n - 1) / (n : ℝ) ^ (n - 1) < 1 :=
    (div_lt_one hpow_pos).mpr hpow_lt
  have hdiv_pos : 0 < ((n - 1 : ℕ) : ℝ) ^ (n - 1) / (n : ℝ) ^ (n - 1) := by
    have : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
    positivity
  exact ⟨by linarith, by linarith⟩

/-- Over any characteristic-zero field `K`, `betaDenom n ≠ 0` for all `2 ≤ n`. -/
theorem betaDenom_ne_zero {K : Type*} [Field K] [CharZero K] {n : ℕ} (hn : 2 ≤ n) :
    betaDenom (K := K) n ≠ 0 := by
  have hR : betaDenom (K := ℝ) n ≠ 0 := (betaDenom_pos hn).1.ne'
  intro hK
  apply hR
  have hQ : betaDenom (K := ℚ) n = 0 := by
    have hmap : algebraMap ℚ K (betaDenom (K := ℚ) n) = betaDenom (K := K) n := by
      rw [betaDenom_def, betaDenom_def, discCoeff_def, discCoeff_def]
      simp
    exact (FaithfulSMul.algebraMap_injective ℚ K) (hmap.trans (hK.trans (map_zero _).symm))
  have hmapR : algebraMap ℚ ℝ (betaDenom (K := ℚ) n) = betaDenom (K := ℝ) n := by
    rw [betaDenom_def, betaDenom_def, discCoeff_def, discCoeff_def]
    simp
  rw [← hmapR, hQ, map_zero]

/-- Recursive coefficients `β_k` (repaired from `CC26_4.tex:534,540`) of `G₃` (`n` even) and
`G₄` (`n` odd) in `χ = chiParam n p q`. -/
noncomputable def betaCoeff {K : Type*} [Field K] (n : ℕ) : ℕ → K
  | 0 => 1
  | 1 => discCoeff n / betaDenom n
  | k + 2 =>
    (1 / betaDenom n) * betaCoeff n (k + 1) +
      (discCoeff n / betaDenom n) *
        tailPowerCoeff (fun m ↦ if _ : m < k + 2 then betaCoeff n m else 0) n (k + 2)
termination_by k => k

/-- Value of `betaCoeff` at `k = 0`. -/
@[simp] theorem betaCoeff_zero {K : Type*} [Field K] (n : ℕ) :
    betaCoeff (K := K) n 0 = 1 := by
  rw [betaCoeff]

/-- Repaired linear coefficient `β₁ = D_n / (1 - n * D_n)` (Erratum #3 repair for
`CC26_4.tex:534`). -/
@[simp] theorem betaCoeff_one {K : Type*} [Field K] (n : ℕ) :
    betaCoeff (K := K) n 1 = discCoeff n / betaDenom n := by
  rw [betaCoeff]

/-- Recurrence relation for `betaCoeff` at `k + 2` (`CC26_4.tex:540`). -/
theorem betaCoeff_add_two {K : Type*} [Field K] (n k : ℕ) :
    betaCoeff (K := K) n (k + 2) =
      (1 / betaDenom n) * betaCoeff n (k + 1) +
        (discCoeff n / betaDenom n) * tailPowerCoeff (betaCoeff (K := K) n) n (k + 2) := by
  rw [betaCoeff]
  have hcongr :
      tailPowerCoeff (fun m ↦ if _ : m < k + 2 then betaCoeff (K := K) n m else 0) n (k + 2) =
        tailPowerCoeff (betaCoeff (K := K) n) n (k + 2) :=
    tailPowerCoeff_congr fun m hm ↦ by simp [hm]
  rw [hcongr]

/-- Definitional expansion of `betaCoeff`. -/
theorem betaCoeff_def {K : Type*} [Field K] (n k : ℕ) :
    betaCoeff (K := K) n k =
      match k with
      | 0 => 1
      | 1 => discCoeff n / betaDenom n
      | m + 2 =>
        (1 / betaDenom n) * betaCoeff n (m + 1) +
          (discCoeff n / betaDenom n) * tailPowerCoeff (betaCoeff (K := K) n) n (m + 2) := by
  rcases k with _ | _ | m
  · exact betaCoeff_zero n
  · exact betaCoeff_one n
  · exact betaCoeff_add_two n m

/-- Formal power series `G₃(X) = ∑' k, β_k X^k` (`CC26_4.tex:525`, even-`n` label). -/
noncomputable def seriesG3 (K : Type*) [Field K] (n : ℕ) : K⟦X⟧ :=
  PowerSeries.mk (betaCoeff n)

/-- Formal power series `G₄(X) = ∑' k, β_k X^k` (`CC26_4.tex:560`, odd-`n` label). -/
noncomputable def seriesG4 (K : Type*) [Field K] (n : ℕ) : K⟦X⟧ :=
  seriesG3 K n

/-- Definitional expansion of `seriesG3`. -/
theorem seriesG3_def (K : Type*) [Field K] (n : ℕ) :
    seriesG3 K n = PowerSeries.mk (betaCoeff n) := by
  rfl

/-- Definitional equality `seriesG4 = seriesG3`. -/
theorem seriesG4_eq_seriesG3 (K : Type*) [Field K] (n : ℕ) :
    seriesG4 K n = seriesG3 K n := by
  rfl

/-- Coefficient of `X^k` in `seriesG3 K n`. -/
@[simp] theorem coeff_seriesG3 {K : Type*} [Field K] (n k : ℕ) :
    PowerSeries.coeff k (seriesG3 K n) = betaCoeff (K := K) n k := by
  rw [seriesG3_def, PowerSeries.coeff_mk]

/-- Constant term of `seriesG3 K n` is `1`. -/
@[simp] theorem constantCoeff_seriesG3 (K : Type*) [Field K] (n : ℕ) :
    PowerSeries.constantCoeff (seriesG3 K n) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_seriesG3, betaCoeff_zero]

/-- Formal `implicitResidual = 0` equation satisfied by `T = seriesG3 K n - 1`. -/
theorem implicitResidual_seriesG3_sub_one (K : Type*) [Field K] (n : ℕ) :
    implicitResidual n (discCoeff (K := K) n / betaDenom n) (1 / betaDenom n)
      (discCoeff n / betaDenom n) 0 (seriesG3 K n - 1) = 0 := by
  apply implicitResidual_eq_zero_of_coeff_eq
  · simp [PowerSeries.coeff_zero_eq_constantCoeff]
  · simp [PowerSeries.coeff_one]
  · intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [show m + 2 - 1 = m + 1 by omega, zero_mul, add_zero]
    have hT0 : PowerSeries.constantCoeff (seriesG3 K n - 1) = 0 := by
      simp
    rw [tailPowerCoeff_one_add hT0]
    have hc1 : PowerSeries.coeff (m + 2) (seriesG3 K n - 1) = betaCoeff (K := K) n (m + 2) := by
      rw [map_sub, coeff_seriesG3, PowerSeries.coeff_one,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), sub_zero]
    have hc2 : PowerSeries.coeff (m + 1) (seriesG3 K n - 1) = betaCoeff (K := K) n (m + 1) := by
      rw [map_sub, coeff_seriesG3, PowerSeries.coeff_one,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), sub_zero]
    have hcongr :
        tailPowerCoeff (fun i ↦ if i = 0 then 1 else PowerSeries.coeff i (seriesG3 K n - 1))
            n (m + 2) =
          tailPowerCoeff (betaCoeff (K := K) n) n (m + 2) := by
      refine tailPowerCoeff_congr fun i _ ↦ ?_
      rcases i with _ | i
      · simp
      · simp [PowerSeries.coeff_one]
    rw [hc1, hc2, hcongr, betaCoeff_add_two]

/-- Open-disc analyticity and polynomial residual for `seriesG3 ℝ n` (`n ≥ 2`):
`D_n * y^n - (1 - χ) * (y - 1) - (1 - χ) * D_n = 0`. -/
theorem seriesG3_onOpenDisc_and_residual {n : ℕ} (hn : 2 ≤ n) :
    ∃ R : ℝ, 0 < R ∧ (seriesG3 ℝ n).OnOpenDisc R ∧
      (PowerSeries.map Complex.ofRealHom (seriesG3 ℝ n)).OnOpenDisc R ∧
      (∀ χ : ℝ, |χ| < R →
        discCoeff n * (seriesG3 ℝ n).evalAt χ ^ n -
          (1 - χ) * ((seriesG3 ℝ n).evalAt χ - 1) - (1 - χ) * discCoeff n = 0) ∧
      (∀ χ : ℂ, ‖χ‖ < R →
        discCoeff (K := ℂ) n *
            (PowerSeries.map Complex.ofRealHom (seriesG3 ℝ n)).evalAt χ ^ n -
          (1 - χ) * ((PowerSeries.map Complex.ofRealHom (seriesG3 ℝ n)).evalAt χ - 1) -
          (1 - χ) * discCoeff (K := ℂ) n = 0) := by
  have hT0 : PowerSeries.constantCoeff (seriesG3 ℝ n - 1) = 0 := by simp
  obtain ⟨R, hR, _, h1Td, hCd, hreal, hcx⟩ :=
    exists_pos_radius_evalAt_implicit_eq_zero hT0 (implicitResidual_seriesG3_sub_one ℝ n)
  rw [add_sub_cancel] at h1Td hCd
  have hbd_nz : betaDenom (K := ℝ) n ≠ 0 := (betaDenom_pos hn).1.ne'
  refine ⟨R, hR, h1Td, hCd, ?_, ?_⟩
  · intro χ hχ
    have h := hreal χ hχ
    rw [add_sub_cancel] at h
    have hmul : betaDenom (K := ℝ) n *
        ((discCoeff n / betaDenom n) * χ + (1 / betaDenom n) * (χ * ((seriesG3 ℝ n).evalAt χ - 1)) +
          (discCoeff n / betaDenom n + 0 * χ) *
            ((seriesG3 ℝ n).evalAt χ ^ n - 1 - (n : ℝ) * ((seriesG3 ℝ n).evalAt χ - 1)) -
          ((seriesG3 ℝ n).evalAt χ - 1)) = 0 := by
      rw [h, mul_zero]
    have hexp :
        betaDenom (K := ℝ) n *
            ((discCoeff n / betaDenom n) * χ +
              (1 / betaDenom n) * (χ * ((seriesG3 ℝ n).evalAt χ - 1)) +
              (discCoeff n / betaDenom n + 0 * χ) *
                ((seriesG3 ℝ n).evalAt χ ^ n - 1 - (n : ℝ) * ((seriesG3 ℝ n).evalAt χ - 1)) -
              ((seriesG3 ℝ n).evalAt χ - 1)) =
          discCoeff n * (seriesG3 ℝ n).evalAt χ ^ n -
            (1 - χ) * ((seriesG3 ℝ n).evalAt χ - 1) - (1 - χ) * discCoeff n := by
      have hb : betaDenom (K := ℝ) n = 1 - (n : ℝ) * discCoeff n := betaDenom_def n
      field_simp [hbd_nz]
      rw [hb]
      ring
    exact hexp.symm.trans hmul
  · intro χ hχ
    have h := hcx χ hχ
    rw [add_sub_cancel] at h
    have hd : ((discCoeff (K := ℝ) n : ℝ) : ℂ) = discCoeff (K := ℂ) n := by
      rw [discCoeff_def, discCoeff_def]; push_cast; rfl
    have hbd : ((betaDenom (K := ℝ) n : ℝ) : ℂ) = betaDenom (K := ℂ) n := by
      rw [betaDenom_def, betaDenom_def]; push_cast [hd]; rfl
    have hbdC_nz : betaDenom (K := ℂ) n ≠ 0 := betaDenom_ne_zero hn
    simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_zero, hd, hbd] at h
    have hmul : betaDenom (K := ℂ) n *
        ((discCoeff (K := ℂ) n / betaDenom n) * χ +
          (1 / betaDenom n) *
            (χ * ((PowerSeries.map Complex.ofRealHom (seriesG3 ℝ n)).evalAt χ - 1)) +
          (discCoeff n / betaDenom n + 0 * χ) *
            ((PowerSeries.map Complex.ofRealHom (seriesG3 ℝ n)).evalAt χ ^ n - 1 -
              (n : ℂ) * ((PowerSeries.map Complex.ofRealHom (seriesG3 ℝ n)).evalAt χ - 1)) -
          ((PowerSeries.map Complex.ofRealHom (seriesG3 ℝ n)).evalAt χ - 1)) = 0 := by
      rw [h, mul_zero]
    have hexp :
        betaDenom (K := ℂ) n *
            ((discCoeff (K := ℂ) n / betaDenom n) * χ +
              (1 / betaDenom n) *
                (χ * ((PowerSeries.map Complex.ofRealHom (seriesG3 ℝ n)).evalAt χ - 1)) +
              (discCoeff n / betaDenom n + 0 * χ) *
                ((PowerSeries.map Complex.ofRealHom (seriesG3 ℝ n)).evalAt χ ^ n - 1 -
                  (n : ℂ) * ((PowerSeries.map Complex.ofRealHom (seriesG3 ℝ n)).evalAt χ - 1)) -
              ((PowerSeries.map Complex.ofRealHom (seriesG3 ℝ n)).evalAt χ - 1)) =
          discCoeff (K := ℂ) n *
              (PowerSeries.map Complex.ofRealHom (seriesG3 ℝ n)).evalAt χ ^ n -
            (1 - χ) * ((PowerSeries.map Complex.ofRealHom (seriesG3 ℝ n)).evalAt χ - 1) -
            (1 - χ) * discCoeff (K := ℂ) n := by
      have hb : betaDenom (K := ℂ) n = 1 - (n : ℂ) * discCoeff n := betaDenom_def n
      field_simp [hbdC_nz]
      rw [hb]
      ring
    exact hexp.symm.trans hmul

/-- Modified-trinomial root theorem for `G₃`/`G₄` over `ℝ` (`CC26_4.tex:550-565`): `-(q / p) *
G₃(χ)` satisfies `r^n + p r + (1 - D_n) q = 0` on the open convergence disc. -/
theorem seriesG3_eval_modified_trinomial_real {n : ℕ} (hn : 2 ≤ n) :
    ∃ R : ℝ, 0 < R ∧ (seriesG3 ℝ n).OnOpenDisc R ∧
      ∀ {p q : ℝ}, p ≠ 0 → q ≠ 0 → 1 - chiParam n p q ≠ 0 → |chiParam n p q| < R →
        (trinomialPoly n p ((1 - discCoeff n) * q)).eval
          (-(q / p) * (seriesG3 ℝ n).evalAt (chiParam n p q)) = 0 := by
  obtain ⟨R, hR, hdisc, _, hres, _⟩ := seriesG3_onOpenDisc_and_residual hn
  refine ⟨R, hR, hdisc, fun {p q} hp hq h1m hχ ↦ ?_⟩
  set χ : ℝ := chiParam n p q
  set y : ℝ := (seriesG3 ℝ n).evalAt χ
  have hresχ := hres χ hχ
  have hB : (n : ℝ) ^ n * q ^ (n - 1) ≠ 0 :=
    mul_ne_zero (pow_ne_zero n (Nat.cast_ne_zero.mpr (by omega))) (pow_ne_zero (n - 1) hq)
  have hqpow := signed_q_pow_div_p_pow_eq_chiParam (by omega : 1 ≤ n) hB h1m
  have hmul : (-(q / p) * y) ^ n = (-1 : ℝ) ^ n * q ^ n / p ^ n * y ^ n := by
    rw [mul_pow, neg_eq_neg_one_mul (q / p), mul_pow, div_pow]
    ring
  rw [trinomialPoly_eval, hmul, hqpow]
  have hcancel :
      (q * discCoeff n * (1 / (1 - χ))) * y ^ n + p * (-(q / p) * y) + (1 - discCoeff n) * q =
        (q / (1 - χ)) * (discCoeff n * y ^ n - (1 - χ) * (y - 1) - (1 - χ) * discCoeff n) := by
    field_simp [hp, h1m]
    ring
  rw [hcancel, hresχ, mul_zero]

/-- Effective constant term `qEff1 n q := q / (1 - discCoeff n)` repairing `G₃`/`G₄` to solve the
original trinomial `x^n + p x + q = 0`. -/
def qEff1 {K : Type*} [Field K] (n : ℕ) (q : K) : K :=
  q / (1 - discCoeff n)

/-- Definitional expansion of `qEff1`. -/
theorem qEff1_def {K : Type*} [Field K] (n : ℕ) (q : K) :
    qEff1 n q = q / (1 - discCoeff n) := by
  rfl

/-- Effective `G₃`/`G₄` root `rEff1 n p q := -(qEff1 n q / p) * G₃(χ(n, p, qEff1 n q))` solving the
original trinomial `x^n + p x + q = 0`. -/
noncomputable def rEff1 (n : ℕ) (p q : ℝ) : ℝ :=
  -(qEff1 n q / p) * (seriesG3 ℝ n).evalAt (chiParam n p (qEff1 n q))

/-- Definitional expansion of `rEff1`. -/
theorem rEff1_def (n : ℕ) (p q : ℝ) :
    rEff1 n p q = -(qEff1 n q / p) * (seriesG3 ℝ n).evalAt (chiParam n p (qEff1 n q)) := by
  rfl

/-- Over `ℝ`, `0 < 1 - discCoeff n` for all `2 ≤ n`. -/
theorem one_sub_discCoeff_pos {n : ℕ} (hn : 2 ≤ n) :
    0 < 1 - discCoeff (K := ℝ) n := by
  have hbd := (betaDenom_pos hn).1
  rw [betaDenom_def] at hbd
  have hd : 0 < discCoeff (K := ℝ) n := discCoeff_pos hn
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  nlinarith

/-- Repaired original-trinomial root theorem for `G₃`/`G₄` over `ℝ`: for `2 ≤ n`, `p ≠ 0`,
`q ≠ 0`, `1 - χ(p, qEff1) ≠ 0`, and `|χ(p, qEff1)| < R`, `rEff1 n p q` is a root of
`x^n + p x + q = 0`. -/
theorem rEff1_eval_trinomial_real {n : ℕ} (hn : 2 ≤ n) :
    ∃ R : ℝ, 0 < R ∧ (seriesG3 ℝ n).OnOpenDisc R ∧
      ∀ {p q : ℝ}, p ≠ 0 → q ≠ 0 → 1 - chiParam n p (qEff1 n q) ≠ 0 →
        |chiParam n p (qEff1 n q)| < R →
        (trinomialPoly n p q).eval (rEff1 n p q) = 0 := by
  obtain ⟨R, hR, hdisc, hmod⟩ := seriesG3_eval_modified_trinomial_real hn
  have h1d : 1 - discCoeff (K := ℝ) n ≠ 0 := (one_sub_discCoeff_pos hn).ne'
  refine ⟨R, hR, hdisc, fun {p q} hp hq h1m hχ ↦ ?_⟩
  have hqeff : qEff1 n q ≠ 0 := div_ne_zero hq h1d
  have heq := hmod hp hqeff h1m hχ
  have hmul : (1 - discCoeff (K := ℝ) n) * qEff1 n q = q := by
    rw [qEff1_def, mul_div_cancel₀ _ h1d]
  rwa [hmul] at heq

/-- Explicit open-disc convergence, enclosure, and original-trinomial root evaluation for `rEff1`
(`G₃`/`G₄`) under a concrete majorant radius `(R, M₀)`. -/
theorem rEff1_eval_trinomial_real_of_majorant {n : ℕ} (hn : 2 ≤ n) {R M₀ : ℝ}
    (hR : 0 ≤ R) (hM₀ : 0 ≤ M₀)
    (hmaj :
      (discCoeff n / betaDenom n) * R + (1 / betaDenom n) * R * M₀ +
          (discCoeff n / betaDenom n) * ((1 + M₀) ^ n - 1 - (n : ℝ) * M₀) ≤ M₀) :
    (seriesG3 ℝ n).OnOpenDisc R ∧
      (∀ χ : ℝ, |χ| < R → |(seriesG3 ℝ n).evalAt χ - 1| ≤ M₀) ∧
      ∀ {p q : ℝ}, p ≠ 0 → q ≠ 0 → 1 - chiParam n p (qEff1 n q) ≠ 0 →
        |chiParam n p (qEff1 n q)| < R →
        (trinomialPoly n p q).eval (rEff1 n p q) = 0 := by
  have hT0 : PowerSeries.constantCoeff (seriesG3 ℝ n - 1) = 0 := by simp
  have hresT := implicitResidual_seriesG3_sub_one ℝ n
  have hd_nn : 0 ≤ discCoeff (K := ℝ) n := (discCoeff_pos hn).le
  have hbd_pos : 0 < betaDenom (K := ℝ) n := (betaDenom_pos hn).1
  have hc1 : |discCoeff (K := ℝ) n / betaDenom n| ≤ discCoeff n / betaDenom n := by
    rw [abs_of_nonneg (div_nonneg hd_nn hbd_pos.le)]
  have hc2 : |(1 : ℝ) / betaDenom n| ≤ 1 / betaDenom n := by
    rw [abs_of_nonneg (div_nonneg zero_le_one hbd_pos.le)]
  have hd2 : |(0 : ℝ)| ≤ 0 := by norm_num
  have hmaj' :
      (discCoeff n / betaDenom n) * R + (1 / betaDenom n) * R * M₀ +
          (discCoeff n / betaDenom n + 0 * R) * ((1 + M₀) ^ n - 1 - (n : ℝ) * M₀) ≤ M₀ := by
    simpa [zero_mul, add_zero] using hmaj
  have hdiscT : (seriesG3 ℝ n - 1).OnOpenDisc R :=
    onOpenDisc_of_implicitResidual hT0 hresT hc1 hc2 hc1 hd2 hR hM₀ hmaj'
  have hdisc : (seriesG3 ℝ n).OnOpenDisc R := by
    have h1 := one_add_onOpenDisc_of_implicitResidual hT0 hresT hc1 hc2 hc1 hd2 hR hM₀ hmaj'
    rwa [add_sub_cancel] at h1
  refine ⟨hdisc, fun χ hχ ↦ ?_, fun {p q} hp hq h1m hχ ↦ ?_⟩
  · have hb := abs_evalAt_sub_one_le_of_majorant hT0 hresT hc1 hc2 hc1 hd2 hR hM₀ hmaj' hχ
    rwa [add_sub_cancel] at hb
  · set χ : ℝ := chiParam n p (qEff1 n q)
    set y : ℝ := (seriesG3 ℝ n).evalAt χ
    have h := evalAt_implicit_eq_zero_real hdiscT hresT hχ
    rw [add_sub_cancel] at h
    have hbd_nz : betaDenom (K := ℝ) n ≠ 0 := hbd_pos.ne'
    have hresχ : discCoeff n * y ^ n - (1 - χ) * (y - 1) - (1 - χ) * discCoeff n = 0 := by
      have hmul : betaDenom (K := ℝ) n *
          ((discCoeff n / betaDenom n) * χ + (1 / betaDenom n) * (χ * (y - 1)) +
            (discCoeff n / betaDenom n + 0 * χ) * (y ^ n - 1 - (n : ℝ) * (y - 1)) -
            (y - 1)) = 0 := by
        dsimp only [y] at *; rw [h, mul_zero]
      have hexp :
          betaDenom (K := ℝ) n *
              ((discCoeff n / betaDenom n) * χ + (1 / betaDenom n) * (χ * (y - 1)) +
                (discCoeff n / betaDenom n + 0 * χ) * (y ^ n - 1 - (n : ℝ) * (y - 1)) -
                (y - 1)) =
            discCoeff n * y ^ n - (1 - χ) * (y - 1) - (1 - χ) * discCoeff n := by
        have hb : betaDenom (K := ℝ) n = 1 - (n : ℝ) * discCoeff n := betaDenom_def n
        field_simp [hbd_nz]; rw [hb]; ring
      exact hexp.symm.trans hmul
    have h1d : 1 - discCoeff (K := ℝ) n ≠ 0 := (one_sub_discCoeff_pos hn).ne'
    have hqeff : qEff1 n q ≠ 0 := div_ne_zero hq h1d
    have hB : (n : ℝ) ^ n * (qEff1 n q) ^ (n - 1) ≠ 0 :=
      mul_ne_zero (pow_ne_zero n (Nat.cast_ne_zero.mpr (by omega))) (pow_ne_zero (n - 1) hqeff)
    have hqpow := signed_q_pow_div_p_pow_eq_chiParam (by omega : 1 ≤ n) hB h1m
    have hqmul : (1 - discCoeff (K := ℝ) n) * qEff1 n q = q := by
      rw [qEff1_def, mul_div_cancel₀ _ h1d]
    have heq : (trinomialPoly n p ((1 - discCoeff (K := ℝ) n) * qEff1 n q)).eval
        (-(qEff1 n q / p) * y) = 0 := by
      rw [trinomialPoly_eval]
      have hpow : (-(qEff1 n q / p) * y) ^ n =
          (-1 : ℝ) ^ n * (qEff1 n q) ^ n / p ^ n * y ^ n := by
        rw [mul_pow, neg_eq_neg_one_mul (qEff1 n q / p), mul_pow, div_pow]; ring
      rw [hpow, hqpow]
      have hcancel :
          (qEff1 n q * discCoeff n * (1 / (1 - χ))) * y ^ n + p * (-(qEff1 n q / p) * y) +
              (1 - discCoeff (K := ℝ) n) * qEff1 n q =
            (qEff1 n q / (1 - χ)) *
              (discCoeff n * y ^ n - (1 - χ) * (y - 1) - (1 - χ) * discCoeff n) := by
        field_simp [hp, h1m]; ring
      rw [hcancel, hresχ, mul_zero]
    rw [hqmul] at heq
    simpa [rEff1_def] using heq

/-- Complex open-disc residual and modified-trinomial root theorem for `G₃`/`G₄` over `ℂ`. -/
theorem seriesG3_eval_modified_trinomial_complex {n : ℕ} (hn : 2 ≤ n) :
    ∃ R : ℝ, 0 < R ∧ (PowerSeries.map Complex.ofRealHom (seriesG3 ℝ n)).OnOpenDisc R ∧
      ∀ {p q : ℂ}, p ≠ 0 → q ≠ 0 → 1 - chiParam n p q ≠ 0 → ‖chiParam n p q‖ < R →
        (trinomialPoly n p ((1 - discCoeff n) * q)).eval
          (-(q / p) * (PowerSeries.map Complex.ofRealHom (seriesG3 ℝ n)).evalAt (chiParam n p q))
          = 0 := by
  obtain ⟨R, hR, _, hdisc, _, hres⟩ := seriesG3_onOpenDisc_and_residual hn
  refine ⟨R, hR, hdisc, fun {p q} hp hq h1m hχ ↦ ?_⟩
  set χ : ℂ := chiParam n p q
  set y : ℂ := (PowerSeries.map Complex.ofRealHom (seriesG3 ℝ n)).evalAt χ
  have hresχ := hres χ hχ
  have hB : (n : ℂ) ^ n * q ^ (n - 1) ≠ 0 :=
    mul_ne_zero (pow_ne_zero n (Nat.cast_ne_zero.mpr (by omega))) (pow_ne_zero (n - 1) hq)
  have hqpow := signed_q_pow_div_p_pow_eq_chiParam (by omega : 1 ≤ n) hB h1m
  have hmul : (-(q / p) * y) ^ n = (-1 : ℂ) ^ n * q ^ n / p ^ n * y ^ n := by
    rw [mul_pow, neg_eq_neg_one_mul (q / p), mul_pow, div_pow]
    ring
  rw [trinomialPoly_eval, hmul, hqpow]
  have hcancel :
      (q * discCoeff n * (1 / (1 - χ))) * y ^ n + p * (-(q / p) * y) + (1 - discCoeff n) * q =
        (q / (1 - χ)) * (discCoeff n * y ^ n - (1 - χ) * (y - 1) - (1 - χ) * discCoeff n) := by
    field_simp [hp, h1m]
    ring
  rw [hcancel, hresχ, mul_zero]

/-- Symmetries of `rEff1` under `p ↦ -p` (`Even n`) and `q ↦ -q` (`Odd n`). -/
theorem rEff1_symmetries (n : ℕ) (p q : ℝ) :
    (Even n → rEff1 n (-p) q = -rEff1 n p q) ∧
      (Odd n → rEff1 n p (-q) = -rEff1 n p q) := by
  constructor
  · intro hn
    rw [rEff1_def, rEff1_def, chiParam_even_neg_p hn]
    ring
  · intro hn
    rw [rEff1_def, rEff1_def, show qEff1 n (-q) = -qEff1 n q by simp [qEff1_def, neg_div],
      chiParam_odd_neg_q hn]
    ring

/-- Erratum #3 (`CC26_4.tex:534`): the paper's formula `1 / (1 - n * D_n)` for `β₁` omits the
numerator factor `D_n`, differing from the true `betaCoeff n 1 = D_n / (1 - n * D_n)` for every
`n ≥ 2` (witnessed at `n = 3` by `4 / 15 ≠ 9 / 5`). -/
def erratumBeta1 {K : Type*} [Field K] (n : ℕ) : K :=
  1 / betaDenom n

/-- Refutation of Erratum #3 (`CC26_4.tex:534`) for all `n ≥ 2` and explicit `n = 3` witness. -/
theorem erratum_three_beta1_disproof :
    betaCoeff (K := ℚ) 3 1 = 4 / 15 ∧
      erratumBeta1 (K := ℚ) 3 = 9 / 5 ∧
      betaCoeff (K := ℚ) 3 1 ≠ erratumBeta1 (K := ℚ) 3 ∧
      ∀ n : ℕ, 2 ≤ n → betaCoeff (K := ℝ) n 1 ≠ erratumBeta1 (K := ℝ) n := by
  have h3_true : betaCoeff (K := ℚ) 3 1 = 4 / 15 := by
    rw [betaCoeff_one, betaDenom_def, discCoeff_three]
    norm_num
  have h3_err : erratumBeta1 (K := ℚ) 3 = 9 / 5 := by
    rw [erratumBeta1, betaDenom_def, discCoeff_three]
    norm_num
  refine ⟨h3_true, h3_err, by rw [h3_true, h3_err]; norm_num, fun n hn h ↦ ?_⟩
  rw [betaCoeff_one, erratumBeta1] at h
  have hbd : betaDenom (K := ℝ) n ≠ 0 := (betaDenom_pos hn).1.ne'
  have hd_eq : discCoeff (K := ℝ) n = 1 :=
    (div_left_inj₀ hbd).mp h
  have hd_lt : discCoeff (K := ℝ) n < 1 := by
    have hbd_pos : 0 < betaDenom (K := ℝ) n := (betaDenom_pos hn).1
    rw [betaDenom_def] at hbd_pos
    have hd_pos : 0 < discCoeff (K := ℝ) n := discCoeff_pos hn
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith
  linarith

end SeriesG3G4

end Papers.arxiv_2606_23750
