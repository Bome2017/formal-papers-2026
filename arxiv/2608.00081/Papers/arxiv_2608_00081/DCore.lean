module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Yashunsky, Dmitrii Tabalin, "Value
   distributions for read-once polynomials on finite fields", arXiv:2608.00081v1
   (arXiv:2608.00081), https://arxiv.org/abs/2608.00081. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_00081.Defs
public import Papers.arxiv_2608_00081.DCoreReserve
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Papers.arxiv_2608_00081.SharpFamily

/-!
# The D-Core Inequality (`arXiv:2608.00081v1`)

This module combines the endpoint estimates from `Papers.«arxiv-2608.00081».DCoreReserve` with the
balanced path transfer, boundary `τ' = 0` reduction, stationary reserve, and residual runner-up
bounds to establish the scalar D-core theorem for Alexey Yashunsky and Dmitrii Tabalin, *Value
distributions for read-once polynomials on finite fields* (`arXiv:2608.00081v1`), under standard
Lean axioms.

## Main Declarations

* Balanced path margin `dPathMargin` and path transfer lemma `dPath_transfer`.
* Boundary quantities `dBaseC0`, `dBaseE0`, and `dBaseH0`, floor monotonicity, scaling and
  superadditivity of `delta`, the exact complement factorization, and boundary nonnegativity
  `dBaseH0_le_capRoot` and `psi_dBaseH0_le_dBaseC0`.
* Stationary reserve transfer `dPathMargin_nonneg_of_reserve`, floor-equality reserve
  `dReserve_at_floor_eq`, actual-floor reserve `dReserve_actual_floors`, and scalar D-core theorem
  `dCore_scalar`.

## Source Correspondence

* `lem:D-transfer`, `eq:D-F` (`all_q_standalone.tex:1428-1438`): `dPathMargin`, `dPath_transfer`.
* `eq:D-c0`, `eq:D-E0`, `eq:D-H-factor`, `eq:D-F0` (`all_q_standalone.tex:1458-1516`): `dBaseC0`,
  `dBaseE0`, `dBaseH0`, `dBaseH0_le_capRoot`, `psi_dBaseH0_le_dBaseC0`.
* `lem:D-reserve`, `eq:D-reserve` (`all_q_standalone.tex:1538-1545`):
  `dPathMargin_nonneg_of_reserve`, `dReserve_at_floor_eq`.
* `rem:D-reserve-floors` (`all_q_standalone.tex:1577-1590`): `dReserve_actual_floors`.
* `thm:D-core` (`all_q_standalone.tex:1592-1595`): `dCore_scalar`.
-/

public section

namespace Papers.arxiv_2608_00081

open scoped BigOperators

/-! ## Balanced one-parameter path and path transfer -/

/-- Balanced one-parameter path margin `c₀ + ζ * τ' - psi k (H₀ + (ζ + 1) * τ')`. -/
noncomputable def dPathMargin (k : ℕ) (c₀ H₀ ζ τ' : ℝ) : ℝ :=
  c₀ + ζ * τ' - psi k (H₀ + (ζ + 1) * τ')

theorem dPathMargin_def :
    dPathMargin = fun (k : ℕ) (c₀ H₀ ζ τ' : ℝ) ↦
      c₀ + ζ * τ' - psi k (H₀ + (ζ + 1) * τ') := by rfl

theorem dPathMargin_eq (k : ℕ) (c₀ H₀ ζ τ' : ℝ) :
    dPathMargin k c₀ H₀ ζ τ' = c₀ + ζ * τ' - psi k (H₀ + (ζ + 1) * τ') := by rfl

@[simp]
theorem dPathMargin_zero (k : ℕ) (c₀ H₀ ζ : ℝ) :
    dPathMargin k c₀ H₀ ζ 0 = c₀ - psi k H₀ := by
  simp [dPathMargin]

/-- Path transfer lemma: nonnegativity of `dPathMargin` along `[0, τ]` transfers the pair bounds
`B - c ≤ E₀ + τ` and `c₀ + ζ * τ ≤ c` into `psi k B ≤ c`. -/
theorem dPath_transfer {k : ℕ} (hk : 4 ≤ k) {c₀ E₀ ζ τ B c : ℝ}
    (hζ : 0 ≤ ζ) (hτ : 0 ≤ τ) (hH0 : 0 ≤ c₀ + E₀) (hHT : c₀ + E₀ ≤ capRoot k)
    (hF : ∀ τ', 0 ≤ τ' → τ' ≤ τ → (c₀ + E₀) + (ζ + 1) * τ' ≤ 1 →
      0 ≤ dPathMargin k c₀ (c₀ + E₀) ζ τ')
    (hB : B ∈ Set.Icc 0 1) (hBc : B - c ≤ E₀ + τ) (hc : c₀ + ζ * τ ≤ c) :
    psi k B ≤ c := by
  set H₀ := c₀ + E₀
  have hζ1 : 0 < ζ + 1 := by linarith
  by_cases hBH0 : B ≤ H₀
  · have hH0_le_one : H₀ + (ζ + 1) * 0 ≤ 1 := by
      simpa using hHT.trans (capRoot_le_one k)
    have hF0 := hF 0 le_rfl hτ hH0_le_one
    rw [dPathMargin_zero] at hF0
    have hmono := monotoneOn_psi_capRoot hk ⟨hB.1, hBH0.trans hHT⟩ ⟨hH0, hHT⟩ hBH0
    have hζτ : 0 ≤ ζ * τ := mul_nonneg hζ hτ
    linarith
  · push Not at hBH0
    by_cases hB_mid : B ≤ H₀ + (ζ + 1) * τ
    · set τ' := (B - H₀) / (ζ + 1)
      have hτ'_pos : 0 ≤ τ' := div_nonneg (by linarith) hζ1.le
      have hτ'_le : τ' ≤ τ := by
        rw [div_le_iff₀ hζ1]
        linarith
      have harg : H₀ + (ζ + 1) * τ' = B := by
        dsimp [τ']
        field_simp [hζ1.ne']
        ring
      have hFτ' := hF τ' hτ'_pos hτ'_le (harg.trans_le hB.2)
      rw [dPathMargin_eq, harg] at hFτ'
      have hmul : ζ * τ' ≤ ζ * τ := mul_le_mul_of_nonneg_left hτ'_le hζ
      linarith
    · push Not at hB_mid
      set H₁ := H₀ + (ζ + 1) * τ
      have hH₁_nonneg : 0 ≤ H₁ := by
        dsimp [H₁]
        exact add_nonneg hH0 (mul_nonneg hζ1.le hτ)
      have hH₁_le_one : H₁ ≤ 1 := hB_mid.le.trans hB.2
      have hFτ := hF τ hτ le_rfl hH₁_le_one
      rw [dPathMargin_eq] at hFτ
      have hdelta_H₁ : E₀ + τ ≤ delta k H₁ := by
        rw [delta_eq]
        dsimp [H₁, H₀] at hFτ ⊢
        linarith
      have hdelta_mono := monotoneOn_delta (k := k) (by omega)
        ⟨hH₁_nonneg, hH₁_le_one⟩ hB hB_mid.le
      rw [delta_eq, delta_eq] at hdelta_mono
      linarith

/-! ## Boundary quantities at `τ' = 0`, scaling of `delta`, and floor monotonicity -/

/-- Boundary baseline `n * m * ℓ + m * Q + ℓ * P` for `n = k - 1`, `P = 1 - t - n * m`, and
`Q = 1 - u - n * ℓ`. -/
noncomputable def dBaseC0 (k : ℕ) (t u m ℓ : ℝ) : ℝ :=
  ((k : ℝ) - 1) * m * ℓ + m * (1 - u - ((k : ℝ) - 1) * ℓ) +
    ℓ * (1 - t - ((k : ℝ) - 1) * m)

theorem dBaseC0_eq (k : ℕ) (t u m ℓ : ℝ) :
    dBaseC0 k t u m ℓ =
      ((k : ℝ) - 1) * m * ℓ + m * (1 - u - ((k : ℝ) - 1) * ℓ) +
        ℓ * (1 - t - ((k : ℝ) - 1) * m) := by rfl

/-- Boundary residual pairing `P * β + α * Q - α * β` for `α = t - m`, `β = u - ℓ`,
`P = 1 - t - n * m`, and `Q = 1 - u - n * ℓ`. -/
noncomputable def dBaseE0 (k : ℕ) (t u m ℓ : ℝ) : ℝ :=
  (1 - t - ((k : ℝ) - 1) * m) * (u - ℓ) +
    (t - m) * (1 - u - ((k : ℝ) - 1) * ℓ) - (t - m) * (u - ℓ)

theorem dBaseE0_eq (k : ℕ) (t u m ℓ : ℝ) :
    dBaseE0 k t u m ℓ =
      (1 - t - ((k : ℝ) - 1) * m) * (u - ℓ) +
        (t - m) * (1 - u - ((k : ℝ) - 1) * ℓ) - (t - m) * (u - ℓ) := by rfl

/-- Initial path argument `dBaseC0 k t u m ℓ + dBaseE0 k t u m ℓ` at `τ' = 0`. -/
noncomputable def dBaseH0 (k : ℕ) (t u m ℓ : ℝ) : ℝ :=
  dBaseC0 k t u m ℓ + dBaseE0 k t u m ℓ

theorem dBaseH0_eq (k : ℕ) (t u m ℓ : ℝ) :
    dBaseH0 k t u m ℓ = dBaseC0 k t u m ℓ + dBaseE0 k t u m ℓ := by rfl

theorem dBaseC0_nonneg {k : ℕ} (hk : 2 ≤ k) {t u m ℓ : ℝ}
    (hm0 : 0 ≤ m) (hℓ0 : 0 ≤ ℓ) (hm_le : m ≤ t) (hℓ_le : ℓ ≤ u)
    (hPα : 0 ≤ 1 - 2 * t - ((k : ℝ) - 2) * m)
    (hQβ : 0 ≤ 1 - 2 * u - ((k : ℝ) - 2) * ℓ) :
    0 ≤ dBaseC0 k t u m ℓ := by
  have hk1 : 0 ≤ (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ k := Nat.ofNat_le_cast.mpr hk
    linarith
  have hP : 0 ≤ 1 - t - ((k : ℝ) - 1) * m := by linarith
  have hQ : 0 ≤ 1 - u - ((k : ℝ) - 1) * ℓ := by linarith
  rw [dBaseC0_eq]
  positivity

theorem dBaseE0_nonneg {k : ℕ} {t u m ℓ : ℝ}
    (hm_le : m ≤ t) (hℓ_le : ℓ ≤ u)
    (hPα : 0 ≤ 1 - 2 * t - ((k : ℝ) - 2) * m)
    (hQβ : 0 ≤ 1 - 2 * u - ((k : ℝ) - 2) * ℓ) :
    0 ≤ dBaseE0 k t u m ℓ := by
  have hα : 0 ≤ t - m := sub_nonneg.mpr hm_le
  have hβ : 0 ≤ u - ℓ := sub_nonneg.mpr hℓ_le
  have hQ : 0 ≤ 1 - u - ((k : ℝ) - 1) * ℓ := by linarith
  have hid : dBaseE0 k t u m ℓ =
      (1 - 2 * t - ((k : ℝ) - 2) * m) * (u - ℓ) +
        (t - m) * (1 - u - ((k : ℝ) - 1) * ℓ) := by
    rw [dBaseE0_eq]
    ring
  rw [hid]
  positivity

theorem dBaseH0_nonneg {k : ℕ} (hk : 2 ≤ k) {t u m ℓ : ℝ}
    (hm0 : 0 ≤ m) (hℓ0 : 0 ≤ ℓ) (hm_le : m ≤ t) (hℓ_le : ℓ ≤ u)
    (hPα : 0 ≤ 1 - 2 * t - ((k : ℝ) - 2) * m)
    (hQβ : 0 ≤ 1 - 2 * u - ((k : ℝ) - 2) * ℓ) :
    0 ≤ dBaseH0 k t u m ℓ :=
  add_nonneg (dBaseC0_nonneg hk hm0 hℓ0 hm_le hℓ_le hPα hQβ)
    (dBaseE0_nonneg hm_le hℓ_le hPα hQβ)

private lemma dBaseC0_sub_left (k : ℕ) (t u m₁ m₂ ℓ : ℝ) :
    dBaseC0 k t u m₁ ℓ - dBaseC0 k t u m₂ ℓ =
      (1 - u - ((k : ℝ) - 1) * ℓ) * (m₁ - m₂) := by
  simp only [dBaseC0_eq]
  ring

private lemma dBaseC0_comm (k : ℕ) (t u m ℓ : ℝ) :
    dBaseC0 k t u m ℓ = dBaseC0 k u t ℓ m := by
  simp only [dBaseC0_eq]
  ring

private lemma dBaseE0_comm (k : ℕ) (t u m ℓ : ℝ) :
    dBaseE0 k t u m ℓ = dBaseE0 k u t ℓ m := by
  simp only [dBaseE0_eq]
  ring

private lemma dBaseH0_comm (k : ℕ) (t u m ℓ : ℝ) :
    dBaseH0 k t u m ℓ = dBaseH0 k u t ℓ m := by
  simp only [dBaseH0_eq, dBaseC0_comm k t u, dBaseE0_comm k t u]

private lemma dBaseH0_sub_left (k : ℕ) (t u m₁ m₂ ℓ : ℝ) :
    dBaseH0 k t u m₁ ℓ - dBaseH0 k t u m₂ ℓ =
      -((k : ℝ) - 2) * (u - ℓ) * (m₁ - m₂) := by
  simp only [dBaseH0_eq, dBaseC0_eq, dBaseE0_eq]
  ring

/-- Lowering the floors `(m, ℓ)` to `(m₀, ℓ₀)` can only raise `dBaseH0`. -/
theorem dBaseH0_antitone_floors {k : ℕ} (hk : 2 ≤ k) {t u m₀ m ℓ₀ ℓ : ℝ}
    (hm : m₀ ≤ m) (hℓ : ℓ₀ ≤ ℓ) (hm₀_le : m₀ ≤ t) (hℓ_le : ℓ ≤ u) :
    dBaseH0 k t u m ℓ ≤ dBaseH0 k t u m₀ ℓ₀ := by
  have hk2 : 0 ≤ (k : ℝ) - 2 := by
    have : (2 : ℝ) ≤ k := Nat.ofNat_le_cast.mpr hk
    linarith
  have h1 : dBaseH0 k t u m ℓ ≤ dBaseH0 k t u m₀ ℓ := by
    have hdiff := dBaseH0_sub_left k t u m m₀ ℓ
    have hnonneg : 0 ≤ ((k : ℝ) - 2) * (u - ℓ) * (m - m₀) :=
      mul_nonneg (mul_nonneg hk2 (sub_nonneg.mpr hℓ_le)) (sub_nonneg.mpr hm)
    linarith
  have h2 : dBaseH0 k t u m₀ ℓ ≤ dBaseH0 k t u m₀ ℓ₀ := by
    rw [dBaseH0_comm k t u m₀ ℓ, dBaseH0_comm k t u m₀ ℓ₀]
    have hdiff := dBaseH0_sub_left k u t ℓ ℓ₀ m₀
    have hnonneg : 0 ≤ ((k : ℝ) - 2) * (t - m₀) * (ℓ - ℓ₀) :=
      mul_nonneg (mul_nonneg hk2 (sub_nonneg.mpr hm₀_le)) (sub_nonneg.mpr hℓ)
    linarith
  exact h1.trans h2

/-- At floor equality `m = psi k t` and `ℓ = psi k u`, `dBaseC0` equals `psi k (t + u - t * u)`. -/
theorem dBaseC0_floor_eq {k : ℕ} (hk : 2 ≤ k) (t u : ℝ) :
    dBaseC0 k t u (psi k t) (psi k u) = psi k (t + u - t * u) := by
  have hk1 : ((k : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ k := Nat.ofNat_le_cast.mpr hk
    linarith
  have ht := one_sub_sub_mul_psi hk t
  have hu := one_sub_sub_mul_psi hk u
  rw [dBaseC0_eq, ht, hu, psi_eq, psi_eq, psi_eq]
  have hprod : 1 - (t + u - t * u) = (1 - t) * (1 - u) := by ring
  rw [hprod, mul_pow]
  field_simp [hk1]
  ring

/-- At floor equality `m = psi k t` and `ℓ = psi k u`, `dBaseE0` equals
`(1 - t) ^ k * delta k u + delta k t * (1 - u) ^ k - delta k t * delta k u`. -/
theorem dBaseE0_floor_eq {k : ℕ} (hk : 2 ≤ k) (t u : ℝ) :
    dBaseE0 k t u (psi k t) (psi k u) =
      (1 - t) ^ k * delta k u + delta k t * (1 - u) ^ k - delta k t * delta k u := by
  rw [dBaseE0_eq, one_sub_sub_mul_psi hk t, one_sub_sub_mul_psi hk u,
    ← delta_eq, ← delta_eq]

/-- Scaling bound for `delta k`: `ϑ ^ k * delta k x ≤ delta k (ϑ * x)` for `ϑ, x ∈ [0, 1]`. -/
theorem pow_mul_delta_le_delta_mul {k : ℕ} (hk : 2 ≤ k) {ϑ x : ℝ}
    (hϑ : ϑ ∈ Set.Icc 0 1) (hx : x ∈ Set.Icc 0 1) :
    ϑ ^ k * delta k x ≤ delta k (ϑ * x) := by
  by_cases hϑx : ϑ * x = 0
  · rcases mul_eq_zero.mp hϑx with rfl | rfl
    · simp [zero_pow (by omega : k ≠ 0)]
    · simp
  · have hϑ_pos : 0 < ϑ := lt_of_le_of_ne hϑ.1 (fun h ↦ hϑx (by simp [← h]))
    have hx_pos : 0 < x := lt_of_le_of_ne hx.1 (fun h ↦ hϑx (by simp [← h]))
    set y := ϑ * x
    have hy_pos : 0 < y := mul_pos hϑ_pos hx_pos
    have hyx : y ≤ x := mul_le_of_le_one_left hx_pos.le hϑ.2
    let f : ℝ → ℝ := fun z ↦ delta k z / z ^ k
    have hk1_pos : 0 < (k : ℝ) - 1 := by
      have : (2 : ℝ) ≤ k := Nat.ofNat_le_cast.mpr hk
      linarith
    have hderiv : ∀ z ∈ Set.Icc y x,
        HasDerivAt f ((z * (1 - psiDeriv k z) - (k : ℝ) * delta k z) / z ^ (k + 1)) z := by
      intro z hz
      have hz_pos : 0 < z := hy_pos.trans_le hz.1
      have hd_num := hasDerivAt_delta k z
      have hd_den : HasDerivAt (fun w : ℝ ↦ w ^ k) ((k : ℝ) * z ^ (k - 1)) z :=
        hasDerivAt_pow k z
      have hdiv := hd_num.fun_div hd_den (pow_pos hz_pos k).ne'
      refine hdiv.congr_deriv ?_
      have hzk : z ^ k = z ^ (k - 1) * z := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      have hzk1 : z ^ (k + 1) = z ^ k * z := pow_succ z k
      have hpow_ne : z ^ (k - 1) ≠ 0 := (pow_pos hz_pos (k - 1)).ne'
      rw [hzk1, hzk]
      field_simp [hz_pos.ne', hpow_ne]
    have hanti : AntitoneOn f (Set.Icc y x) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc y x)
        (fun z hz ↦ (hderiv z hz).continuousAt.continuousWithinAt)
        (fun z hz ↦ (hderiv z (interior_subset hz)).hasDerivWithinAt) ?_
      intro z hz
      have hz' := interior_subset hz
      have hz_pos : 0 < z := hy_pos.trans_le hz'.1
      have hz_le1 : z ≤ 1 := hz'.2.trans hx.2
      have hbern : 1 + ((k - 1 : ℕ) : ℝ) * (-z) ≤ (1 + (-z)) ^ (k - 1) :=
        one_add_mul_le_pow (by linarith) (k - 1)
      have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      have h1z : 1 + (-z) = 1 - z := by ring
      rw [hcast, h1z] at hbern
      have hid : z * (1 - psiDeriv k z) - (k : ℝ) * delta k z =
          -((k : ℝ) / ((k : ℝ) - 1)) * ((1 - z) ^ (k - 1) - (1 - ((k : ℝ) - 1) * z)) := by
        rw [psiDeriv_eq, delta_eq, psi_eq]
        have hpow_split : (1 - z) ^ k = (1 - z) ^ (k - 1) * (1 - z) := by
          rw [← pow_succ, Nat.sub_add_cancel (by omega)]
        rw [hpow_split]
        field_simp [hk1_pos.ne']
        ring
      rw [hid]
      have hbr : 0 ≤ (1 - z) ^ (k - 1) - (1 - ((k : ℝ) - 1) * z) := by linarith
      have hnum_nonpos :
          -((k : ℝ) / ((k : ℝ) - 1)) * ((1 - z) ^ (k - 1) - (1 - ((k : ℝ) - 1) * z)) ≤ 0 := by
        have hk_div_nonneg : 0 ≤ (k : ℝ) / ((k : ℝ) - 1) := by positivity
        nlinarith
      exact div_nonpos_of_nonpos_of_nonneg hnum_nonpos (pow_nonneg hz_pos.le (k + 1))
    have hfle : f x ≤ f y := hanti ⟨le_rfl, hyx⟩ ⟨hyx, le_rfl⟩ hyx
    dsimp [f] at hfle
    rw [div_le_div_iff₀ (pow_pos hx_pos k) (pow_pos hy_pos k)] at hfle
    have hy_pow : y ^ k = ϑ ^ k * x ^ k := mul_pow ϑ x k
    rw [hy_pow] at hfle
    have hmul : ϑ ^ k * delta k x * x ^ k ≤ delta k y * x ^ k := by linarith
    exact le_of_mul_le_mul_right hmul (pow_pos hx_pos k)

/-- Superadditivity of `delta k` on `[0, 1]`. -/
theorem delta_add_le {k : ℕ} (hk : 2 ≤ k) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 1) :
    delta k a + delta k b ≤ delta k (a + b) := by
  by_cases hsum : a + b = 0
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    simp [ha0, hb0]
  · have hpos : 0 < a + b := lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm hsum)
    have hconv := convexOn_delta hk
    have hmem0 : (0 : ℝ) ∈ Set.Icc 0 1 := ⟨le_rfl, zero_le_one⟩
    have hmem_ab : a + b ∈ Set.Icc 0 1 := ⟨hpos.le, hab⟩
    have hw_a : 0 ≤ a / (a + b) := div_nonneg ha hpos.le
    have hw_b : 0 ≤ b / (a + b) := div_nonneg hb hpos.le
    have hw_sum : b / (a + b) + a / (a + b) = 1 := by
      field_simp [hpos.ne']
      ring
    have h1 := hconv.2 hmem0 hmem_ab hw_b hw_a hw_sum
    have h2 := hconv.2 hmem0 hmem_ab hw_a hw_b (by linarith)
    simp only [smul_eq_mul, mul_zero, zero_add, delta_zero] at h1 h2
    have ha_eq : a / (a + b) * (a + b) = a := div_mul_cancel₀ a hpos.ne'
    have hb_eq : b / (a + b) * (a + b) = b := div_mul_cancel₀ b hpos.ne'
    rw [ha_eq] at h1
    rw [hb_eq] at h2
    have hsum_ineq := add_le_add h1 h2
    have hrhs :
        a / (a + b) * delta k (a + b) + b / (a + b) * delta k (a + b) = delta k (a + b) := by
      rw [← add_mul, show a / (a + b) + b / (a + b) = 1 by linarith, one_mul]
    rwa [hrhs] at hsum_ineq

/-- At floor equality, `dBaseH0 k t u (psi k t) (psi k u) ≤ t + u - t * u`. -/
theorem dBaseH0_floor_eq_le_pi {k : ℕ} (hk : 2 ≤ k) {t u : ℝ}
    (ht : t ∈ Set.Icc 0 1) (hu : u ∈ Set.Icc 0 1) :
    dBaseH0 k t u (psi k t) (psi k u) ≤ t + u - t * u := by
  have h1t : 1 - t ∈ Set.Icc 0 1 := ⟨sub_nonneg.mpr ht.2, by linarith [ht.1]⟩
  have h1u : 1 - u ∈ Set.Icc 0 1 := ⟨sub_nonneg.mpr hu.2, by linarith [hu.1]⟩
  have h1u_pow : (1 - u) ^ k ≤ 1 := pow_le_one₀ h1u.1 h1u.2
  have hdt : 0 ≤ delta k t := delta_nonneg hk ht
  have hdu : 0 ≤ delta k u := delta_nonneg hk hu
  have hE1 : dBaseE0 k t u (psi k t) (psi k u) ≤ delta k t + (1 - t) ^ k * delta k u := by
    rw [dBaseE0_floor_eq hk]
    have hmul1 : delta k t * (1 - u) ^ k ≤ delta k t * 1 :=
      mul_le_mul_of_nonneg_left h1u_pow hdt
    have hmul2 : 0 ≤ delta k t * delta k u := mul_nonneg hdt hdu
    linarith
  have hscale : (1 - t) ^ k * delta k u ≤ delta k ((1 - t) * u) :=
    pow_mul_delta_le_delta_mul hk h1t hu
  have hpi_le1 : t + (1 - t) * u ≤ 1 := by nlinarith [ht.1, ht.2, hu.1, hu.2]
  have hsuper : delta k t + delta k ((1 - t) * u) ≤ delta k (t + (1 - t) * u) :=
    delta_add_le hk ht.1 (mul_nonneg h1t.1 hu.1) hpi_le1
  have hpi_eq : t + (1 - t) * u = t + u - t * u := by ring
  rw [dBaseH0_eq, dBaseC0_floor_eq hk]
  have hE_le : dBaseE0 k t u (psi k t) (psi k u) ≤ delta k (t + u - t * u) := by
    rw [← hpi_eq]
    linarith
  rw [delta_eq] at hE_le
  linarith

/-- Exact complement factorization at floor equality:
`sharpComp k (t + u - t * u) - dBaseH0 k t u (psi k t) (psi k u)` factors as
`((1 - t) ^ k - delta k t) * ((1 - u) ^ k - delta k u)`. -/
theorem sharpComp_pi_sub_dBaseH0_floor_eq {k : ℕ} (hk : 2 ≤ k) (t u : ℝ) :
    sharpComp k (t + u - t * u) - dBaseH0 k t u (psi k t) (psi k u) =
      ((1 - t) ^ k - delta k t) * ((1 - u) ^ k - delta k u) := by
  have h1pi : 1 - (t + u - t * u) = (1 - t) * (1 - u) := by ring
  rw [sharpComp_eq_psi_add_pow hk, dBaseH0_eq, dBaseC0_floor_eq hk, dBaseE0_floor_eq hk,
    h1pi, mul_pow]
  ring

/-- On `[0, capRoot k]`, `delta k t ≤ (1 - t) ^ k`, so at floor equality `dBaseH0` is bounded
above by `sharpComp k (t + u - t * u)`. -/
theorem dBaseH0_floor_eq_le_sharpComp_pi {k : ℕ} (hk : 2 ≤ k) {t u : ℝ}
    (ht : t ∈ Set.Icc 0 (capRoot k)) (hu : u ∈ Set.Icc 0 (capRoot k)) :
    dBaseH0 k t u (psi k t) (psi k u) ≤ sharpComp k (t + u - t * u) := by
  have ht1 : t ∈ Set.Icc 0 1 := ⟨ht.1, ht.2.trans (capRoot_le_one k)⟩
  have hu1 : u ∈ Set.Icc 0 1 := ⟨hu.1, hu.2.trans (capRoot_le_one k)⟩
  have hcap_t : capFunc k t ≤ 1 := (le_capRoot_iff hk ht1).mp ht.2
  have hcap_u : capFunc k u ≤ 1 := (le_capRoot_iff hk hu1).mp hu.2
  have hfac_t : 0 ≤ (1 - t) ^ k - delta k t := by
    rw [← one_sub_sub_mul_psi hk t, delta_eq]
    rw [capFunc_eq] at hcap_t
    linarith
  have hfac_u : 0 ≤ (1 - u) ^ k - delta k u := by
    rw [← one_sub_sub_mul_psi hk u, delta_eq]
    rw [capFunc_eq] at hcap_u
    linarith
  have hprod : 0 ≤ ((1 - t) ^ k - delta k t) * ((1 - u) ^ k - delta k u) :=
    mul_nonneg hfac_t hfac_u
  linarith [sharpComp_pi_sub_dBaseH0_floor_eq hk t u]

/-- For valid floors `(m, ℓ)` above `(psi k t, psi k u)`, `dBaseH0 k t u m ℓ ≤ capRoot k`. -/
theorem dBaseH0_le_capRoot {k : ℕ} (hk : 2 ≤ k) {t u m ℓ : ℝ}
    (ht : t ∈ Set.Icc 0 (capRoot k)) (hu : u ∈ Set.Icc 0 (capRoot k))
    (hm : psi k t ≤ m) (hℓ : psi k u ≤ ℓ) (hℓ_le : ℓ ≤ u) :
    dBaseH0 k t u m ℓ ≤ capRoot k := by
  have ht1 : t ∈ Set.Icc 0 1 := ⟨ht.1, ht.2.trans (capRoot_le_one k)⟩
  have hu1 : u ∈ Set.Icc 0 1 := ⟨hu.1, hu.2.trans (capRoot_le_one k)⟩
  have hpi_mem : t + u - t * u ∈ Set.Icc 0 1 := by
    refine ⟨?_, ?_⟩
    · have : t + u - t * u = t + (1 - t) * u := by ring
      rw [this]
      exact add_nonneg ht1.1 (mul_nonneg (sub_nonneg.mpr ht1.2) hu1.1)
    · nlinarith [ht1.1, ht1.2, hu1.1, hu1.2]
  have hanti := dBaseH0_antitone_floors hk hm hℓ (psi_le_self hk ht1) hℓ_le
  have hmin : dBaseH0 k t u (psi k t) (psi k u) ≤
      min (t + u - t * u) (sharpComp k (t + u - t * u)) :=
    le_min (dBaseH0_floor_eq_le_pi hk ht1 hu1) (dBaseH0_floor_eq_le_sharpComp_pi hk ht hu)
  exact hanti.trans (hmin.trans (min_self_sharpComp_le_capRoot hk hpi_mem))

private lemma c0_sub_psi_H0_step_left {k : ℕ} (hk : 2 ≤ k) {t u m₀ m ℓ : ℝ}
    (hm : m₀ ≤ m) (hm_le : m ≤ t) (hℓ0 : 0 ≤ ℓ) (hℓ_le : ℓ ≤ u)
    (hPα : 0 ≤ 1 - 2 * t - ((k : ℝ) - 2) * m)
    (hQβ : 0 ≤ 1 - 2 * u - ((k : ℝ) - 2) * ℓ)
    (hm₀0 : 0 ≤ m₀) (hH0_le1 : dBaseH0 k t u m₀ ℓ ≤ 1) :
    dBaseC0 k t u m₀ ℓ - psi k (dBaseH0 k t u m₀ ℓ) ≤
      dBaseC0 k t u m ℓ - psi k (dBaseH0 k t u m ℓ) := by
  have hk2 : 0 ≤ (k : ℝ) - 2 := by
    have : (2 : ℝ) ≤ k := Nat.ofNat_le_cast.mpr hk
    linarith
  have hk1_pos : 0 < (k : ℝ) - 1 := by linarith
  set H₁ := dBaseH0 k t u m ℓ
  set H₀ := dBaseH0 k t u m₀ ℓ
  have hH_diff : H₁ - H₀ = -((k : ℝ) - 2) * (u - ℓ) * (m - m₀) :=
    dBaseH0_sub_left k t u m m₀ ℓ
  have hH_le : H₁ ≤ H₀ := by
    have : 0 ≤ ((k : ℝ) - 2) * (u - ℓ) * (m - m₀) :=
      mul_nonneg (mul_nonneg hk2 (sub_nonneg.mpr hℓ_le)) (sub_nonneg.mpr hm)
    linarith
  have hH₁_nonneg : 0 ≤ H₁ := dBaseH0_nonneg hk (hm₀0.trans hm) hℓ0 hm_le hℓ_le hPα hQβ
  have hPα₀ : 0 ≤ 1 - 2 * t - ((k : ℝ) - 2) * m₀ := by
    have : ((k : ℝ) - 2) * m₀ ≤ ((k : ℝ) - 2) * m := mul_le_mul_of_nonneg_left hm hk2
    linarith
  have hH₀_nonneg : 0 ≤ H₀ := dBaseH0_nonneg hk hm₀0 hℓ0 (hm.trans hm_le) hℓ_le hPα₀ hQβ
  have htan := psi_le_add_psiDeriv hk ⟨hH₁_nonneg, hH_le.trans hH0_le1⟩ ⟨hH₀_nonneg, hH0_le1⟩
  have hderiv_low := neg_inv_le_psiDeriv hk hH0_le1
  have hmul_deriv : psiDeriv k H₀ * (H₁ - H₀) ≤ (-1 / ((k : ℝ) - 1)) * (H₁ - H₀) := by
    have hnonneg : 0 ≤ H₀ - H₁ := sub_nonneg.mpr hH_le
    nlinarith
  have hC_diff := dBaseC0_sub_left k t u m m₀ ℓ
  have hQ_ge : ((k : ℝ) - 2) / ((k : ℝ) - 1) * (u - ℓ) ≤ 1 - u - ((k : ℝ) - 1) * ℓ := by
    have hβ : 0 ≤ u - ℓ := sub_nonneg.mpr hℓ_le
    have hfrac : ((k : ℝ) - 2) / ((k : ℝ) - 1) ≤ 1 := (div_le_one hk1_pos).mpr (by linarith)
    have hle1 : ((k : ℝ) - 2) / ((k : ℝ) - 1) * (u - ℓ) ≤ 1 * (u - ℓ) :=
      mul_le_mul_of_nonneg_right hfrac hβ
    linarith
  have hrhs_bound :
      (-1 / ((k : ℝ) - 1)) * (H₁ - H₀) ≤ (1 - u - ((k : ℝ) - 1) * ℓ) * (m - m₀) := by
    rw [hH_diff]
    have heq : (-1 / ((k : ℝ) - 1)) * (-((k : ℝ) - 2) * (u - ℓ) * (m - m₀)) =
        (((k : ℝ) - 2) / ((k : ℝ) - 1) * (u - ℓ)) * (m - m₀) := by ring
    rw [heq]
    exact mul_le_mul_of_nonneg_right hQ_ge (sub_nonneg.mpr hm)
  linarith

/-- Boundary inequality `F(0) ≥ 0`: for `4 ≤ k`, `t, u ∈ [0, capRoot k]`, and valid floors
`m ≥ psi k t`, `ℓ ≥ psi k u`, one has `psi k (dBaseH0 k t u m ℓ) ≤ dBaseC0 k t u m ℓ`. -/
theorem psi_dBaseH0_le_dBaseC0 {k : ℕ} (hk : 4 ≤ k) {t u m ℓ : ℝ}
    (ht : t ∈ Set.Icc 0 (capRoot k)) (hu : u ∈ Set.Icc 0 (capRoot k))
    (hm : psi k t ≤ m) (hℓ : psi k u ≤ ℓ) (hm_le : m ≤ t) (hℓ_le : ℓ ≤ u)
    (hPα : 0 ≤ 1 - 2 * t - ((k : ℝ) - 2) * m)
    (hQβ : 0 ≤ 1 - 2 * u - ((k : ℝ) - 2) * ℓ) :
    psi k (dBaseH0 k t u m ℓ) ≤ dBaseC0 k t u m ℓ := by
  have hk2 : 2 ≤ k := by omega
  have ht1 : t ∈ Set.Icc 0 1 := ⟨ht.1, ht.2.trans (capRoot_le_one k)⟩
  have hu1 : u ∈ Set.Icc 0 1 := ⟨hu.1, hu.2.trans (capRoot_le_one k)⟩
  set m₀ := psi k t
  set ℓ₀ := psi k u
  have hm₀0 : 0 ≤ m₀ := psi_nonneg hk2 ht1
  have hℓ₀0 : 0 ≤ ℓ₀ := psi_nonneg hk2 hu1
  have hm₀_le : m₀ ≤ t := psi_le_self hk2 ht1
  have hℓ₀_le : ℓ₀ ≤ u := psi_le_self hk2 hu1
  have hcap_t : capFunc k t ≤ 1 := (le_capRoot_iff hk2 ht1).mp ht.2
  have hcap_u : capFunc k u ≤ 1 := (le_capRoot_iff hk2 hu1).mp hu.2
  have hPα₀ : 0 ≤ 1 - 2 * t - ((k : ℝ) - 2) * m₀ := by rw [capFunc_eq] at hcap_t; linarith
  have hQβ₀ : 0 ≤ 1 - 2 * u - ((k : ℝ) - 2) * ℓ₀ := by rw [capFunc_eq] at hcap_u; linarith
  have hpi_mem : t + u - t * u ∈ Set.Icc 0 1 := by
    refine ⟨?_, ?_⟩
    · have : t + u - t * u = t + (1 - t) * u := by ring
      rw [this]
      exact add_nonneg ht1.1 (mul_nonneg (sub_nonneg.mpr ht1.2) hu1.1)
    · nlinarith [ht1.1, ht1.2, hu1.1, hu1.2]
  have hH₀₀_nonneg : 0 ≤ dBaseH0 k t u m₀ ℓ₀ :=
    dBaseH0_nonneg hk2 hm₀0 hℓ₀0 hm₀_le hℓ₀_le hPα₀ hQβ₀
  have hfloor : 0 ≤ dBaseC0 k t u m₀ ℓ₀ - psi k (dBaseH0 k t u m₀ ℓ₀) := by
    rw [dBaseC0_floor_eq hk2]
    have hle := psi_le_psi_of_le_and_le_sharpComp hk hH₀₀_nonneg hpi_mem
      (dBaseH0_floor_eq_le_pi hk2 ht1 hu1) (dBaseH0_floor_eq_le_sharpComp_pi hk2 ht hu)
    linarith
  have hH₀₀_le1 : dBaseH0 k t u m₀ ℓ₀ ≤ 1 :=
    (dBaseH0_le_capRoot hk2 ht hu le_rfl le_rfl hℓ₀_le).trans (capRoot_le_one k)
  have hH₀ℓ_le1 : dBaseH0 k t u m₀ ℓ ≤ 1 :=
    (dBaseH0_le_capRoot hk2 ht hu le_rfl hℓ hℓ_le).trans (capRoot_le_one k)
  have hstep1 :
      dBaseC0 k t u m₀ ℓ₀ - psi k (dBaseH0 k t u m₀ ℓ₀) ≤
        dBaseC0 k t u m₀ ℓ - psi k (dBaseH0 k t u m₀ ℓ) := by
    rw [dBaseC0_comm k t u m₀ ℓ₀, dBaseH0_comm k t u m₀ ℓ₀,
      dBaseC0_comm k t u m₀ ℓ, dBaseH0_comm k t u m₀ ℓ]
    exact c0_sub_psi_H0_step_left hk2 hℓ hℓ_le hm₀0 hm₀_le hQβ hPα₀ hℓ₀0
      (by rwa [dBaseH0_comm k u t])
  have hstep2 :
      dBaseC0 k t u m₀ ℓ - psi k (dBaseH0 k t u m₀ ℓ) ≤
        dBaseC0 k t u m ℓ - psi k (dBaseH0 k t u m ℓ) :=
    c0_sub_psi_H0_step_left hk2 hm hm_le (hℓ₀0.trans hℓ) hℓ_le hPα hQβ hm₀0 hH₀ℓ_le1
  linarith

/-! ## Stationary reserve transfer, Lemma 6.2, Remark 6.3, and Theorem 6.4 -/

/-- Stationary reserve lemma: if `F(0) ≥ 0` and `1 ≤ k * (ζ + 1) * c₀`, then `dPathMargin` is
nonnegative at every nonnegative `τ'` whose path argument lies in `[0, 1]`. -/
theorem dPathMargin_nonneg_of_reserve {k : ℕ} (hk : 2 ≤ k) {c₀ H₀ ζ τ' : ℝ}
    (hζ : 0 ≤ ζ) (hH0 : 0 ≤ H₀) (hF0 : psi k H₀ ≤ c₀)
    (hres : 1 ≤ (k : ℝ) * (ζ + 1) * c₀) (hτ' : 0 ≤ τ')
    (harg : H₀ + (ζ + 1) * τ' ≤ 1) :
    0 ≤ dPathMargin k c₀ H₀ ζ τ' := by
  have hk_pos : (0 : ℝ) < k := by positivity
  have hk1 : 0 < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ k := Nat.ofNat_le_cast.mpr hk
    linarith
  have hζ1 : 0 < ζ + 1 := by linarith
  set H := H₀ + (ζ + 1) * τ'
  have hH_mem : H ∈ Set.Icc 0 1 := ⟨add_nonneg hH0 (mul_nonneg hζ1.le hτ'), harg⟩
  have hH0_mem : H₀ ∈ Set.Icc 0 1 :=
    ⟨hH0, (le_add_of_nonneg_right (mul_nonneg hζ1.le hτ')).trans harg⟩
  set q := ((k : ℝ) * ζ + 1) / ((k : ℝ) * (ζ + 1))
  have hq_pos : 0 < q := by
    dsimp [q]
    positivity
  have hq_le1 : q ≤ 1 := by
    dsimp [q]
    rw [div_le_one (by positivity)]
    have hk_ge1 : (1 : ℝ) ≤ k := by linarith
    nlinarith
  set s := q ^ (1 / ((k : ℝ) - 1))
  have hs_pos : 0 < s := Real.rpow_pos_of_pos hq_pos _
  have hs_le1 : s ≤ 1 := Real.rpow_le_one hq_pos.le hq_le1 (by positivity)
  set Hstar := 1 - s
  have hHstar_mem : Hstar ∈ Set.Icc 0 1 := ⟨sub_nonneg.mpr hs_le1, by linarith⟩
  have hs_pow : s ^ (k - 1) = q := by
    have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    dsimp [s]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq_pos.le, hcast]
    have hexp : 1 / ((k : ℝ) - 1) * ((k : ℝ) - 1) = 1 := one_div_mul_cancel hk1.ne'
    rw [hexp, Real.rpow_one]
  have hderiv_star : psiDeriv k Hstar = ζ / (ζ + 1) := by
    have h1H : 1 - Hstar = s := by dsimp [Hstar]; ring
    rw [psiDeriv_eq, h1H, hs_pow]
    dsimp [q]
    field_simp [hk_pos.ne', hk1.ne', hζ1.ne']
    ring
  have hpsi_star : psi k Hstar = s / ((k : ℝ) * (ζ + 1)) := by
    have hH_eq : Hstar = 1 - s := rfl
    have hs_pow_k : s ^ k = s * q := by
      have hk_eq : k = (k - 1) + 1 := by omega
      conv_lhs => rw [hk_eq, pow_succ, hs_pow, mul_comm]
    rw [hH_eq, psi_one_sub, hs_pow_k]
    dsimp [q]
    field_simp [hk_pos.ne', hk1.ne', hζ1.ne']
    ring
  rw [dPathMargin_eq]
  rcases le_or_gt Hstar H₀ with hle | hgt
  · have hderiv_le : psiDeriv k H₀ ≤ ζ / (ζ + 1) :=
      (antitoneOn_psiDeriv hk hHstar_mem hH0_mem hle).trans_eq hderiv_star
    have htan := psi_le_add_psiDeriv hk hH_mem hH0_mem
    have hHH0 : H - H₀ = (ζ + 1) * τ' := by dsimp [H]; ring
    have hmul : psiDeriv k H₀ * (H - H₀) ≤ ζ * τ' := by
      rw [hHH0]
      calc
        psiDeriv k H₀ * ((ζ + 1) * τ') ≤ (ζ / (ζ + 1)) * ((ζ + 1) * τ') :=
          mul_le_mul_of_nonneg_right hderiv_le (mul_nonneg hζ1.le hτ')
        _ = ζ * τ' := by field_simp [hζ1.ne']
    linarith
  · have htan := psi_le_add_psiDeriv hk hH_mem hHstar_mem
    rw [hderiv_star] at htan
    have hlin : (ζ / (ζ + 1)) * (H - Hstar) ≤ ζ * τ' := by
      have hid : (ζ / (ζ + 1)) * (H - Hstar) =
          ζ * τ' - (ζ / (ζ + 1)) * (Hstar - H₀) := by
        dsimp [H]
        field_simp [hζ1.ne']
        ring
      rw [hid]
      have hnonneg : 0 ≤ (ζ / (ζ + 1)) * (Hstar - H₀) :=
        mul_nonneg (div_nonneg hζ hζ1.le) (by linarith)
      linarith
    have hpsi_le_inv : psi k Hstar ≤ 1 / ((k : ℝ) * (ζ + 1)) := by
      rw [hpsi_star]
      exact div_le_div_of_nonneg_right hs_le1 (by positivity)
    have hinv_le_c0 : 1 / ((k : ℝ) * (ζ + 1)) ≤ c₀ := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    linarith

private lemma delta_pos_of_mem_Ioc {k : ℕ} (hk : 2 ≤ k) {x : ℝ}
    (hx0 : 0 < x) (hx1 : x ≤ 1) :
    0 < delta k x := by
  have hk1_pos : 0 < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ k := Nat.ofNat_le_cast.mpr hk
    linarith
  have h1x_nn : 0 ≤ 1 - x := sub_nonneg.mpr hx1
  have hbern_tail : 1 - ((k - 2 : ℕ) : ℝ) * x ≤ (1 - x) ^ (k - 2) := by
    have h := one_add_mul_le_pow (a := -x) (by linarith) (k - 2)
    simpa [sub_eq_add_neg, mul_neg] using h
  have hcast : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by
    rw [Nat.cast_sub hk, Nat.cast_ofNat]
  rw [hcast] at hbern_tail
  have hpow_split : (1 - x) ^ k = (1 - x) ^ (k - 2) * (1 - x) ^ 2 := by
    rw [← pow_add, Nat.sub_add_cancel hk]
  have hstrict : 1 - (k : ℝ) * x < (1 - x) ^ k := by
    by_cases hpos_lin : 0 ≤ 1 - ((k : ℝ) - 2) * x
    · have hmul : (1 - ((k : ℝ) - 2) * x) * (1 - x) ^ 2 ≤ (1 - x) ^ k := by
        rw [hpow_split]
        exact mul_le_mul_of_nonneg_right hbern_tail (sq_nonneg _)
      have hexp : 1 - (k : ℝ) * x < (1 - ((k : ℝ) - 2) * x) * (1 - x) ^ 2 := by
        have : (1 - ((k : ℝ) - 2) * x) * (1 - x) ^ 2 - (1 - (k : ℝ) * x) =
            x ^ 2 * ((2 * (k : ℝ) - 3) + (2 - (k : ℝ)) * x) := by ring
        have hlin_pos : 0 < (2 * (k : ℝ) - 3) + (2 - (k : ℝ)) * x := by
          have hk2 : (2 : ℝ) ≤ k := Nat.ofNat_le_cast.mpr hk
          nlinarith
        nlinarith [sq_pos_of_pos hx0]
      exact hexp.trans_le hmul
    · push Not at hpos_lin
      have hneg : 1 - (k : ℝ) * x < 0 := by linarith
      exact hneg.trans_le (pow_nonneg h1x_nn k)
  have hmul_delta : ((k : ℝ) - 1) * delta k x = (1 - x) ^ k - (1 - (k : ℝ) * x) := by
    rw [delta_eq, psi_eq]
    field_simp [hk1_pos.ne']
    ring
  have hprod_pos : 0 < ((k : ℝ) - 1) * delta k x := by linarith
  exact pos_of_mul_pos_right hprod_pos hk1_pos.le

private lemma dReserve_at_floor_eq_ordered {k : ℕ} (hk : 4 ≤ k) {t u : ℝ}
    (hu0 : 0 < u) (hut : u ≤ t) (htT : t ≤ capRoot k) :
    1 ≤ (k : ℝ) * (psi k u / delta k u + psi k t / delta k t + 1) *
      psi k (t + u - t * u) := by
  have hk2 : 2 ≤ k := by omega
  have ht0 : 0 < t := hu0.trans_le hut
  have ht1 : t ≤ 1 := htT.trans (capRoot_le_one k)
  have hu1 : u ≤ 1 := hut.trans ht1
  have hdu_pos : 0 < delta k u := delta_pos_of_mem_Ioc hk2 hu0 hu1
  have hdt_pos : 0 < delta k t := delta_pos_of_mem_Ioc hk2 ht0 ht1
  have hpsi_t_nn : 0 ≤ psi k t := psi_nonneg hk2 ⟨ht0.le, ht1⟩
  set π := t + u - t * u
  have hπ_mem : π ∈ Set.Icc 0 1 :=
    ⟨by dsimp [π]; nlinarith, by dsimp [π]; nlinarith⟩
  have hpsi_π_nn : 0 ≤ psi k π := psi_nonneg hk2 hπ_mem
  have hu_div : psi k u / delta k u + 1 = u / delta k u := by
    rw [div_add_one hdu_pos.ne', delta_eq]
    ring
  by_cases hk5 : 5 ≤ k
  · have hkey := delta_le_mul_psi_pi_of_five_le hk5 hu0.le hut htT
    have hzeta_ge : u / delta k u ≤ psi k u / delta k u + psi k t / delta k t + 1 := by
      have : 0 ≤ psi k t / delta k t := div_nonneg hpsi_t_nn hdt_pos.le
      linarith [hu_div]
    have h1 : 1 ≤ (k : ℝ) * (u / delta k u) * psi k π := by
      have hrewrite : (k : ℝ) * (u / delta k u) * psi k π =
          ((k : ℝ) * u * psi k π) / delta k u := by ring
      rw [hrewrite, one_le_div hdu_pos]
      exact hkey
    have h2 : (k : ℝ) * (u / delta k u) * psi k π ≤
        (k : ℝ) * (psi k u / delta k u + psi k t / delta k t + 1) * psi k π := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hzeta_ge (by positivity)) hpsi_π_nn
    exact h1.trans h2
  · have hk4 : k = 4 := by omega
    subst hk4
    have hdu_le := delta_four_le_two_sq ⟨hu0.le, hu1⟩
    have hratio_t := four_fifths_le_psi_four_div_delta_four ht0 htT
    have hu_inv : 1 / (2 * u) ≤ u / delta 4 u := by
      have h1 : u / (2 * u ^ 2) ≤ u / delta 4 u :=
        div_le_div_of_nonneg_left hu0.le hdu_pos hdu_le
      have h2 : u / (2 * u ^ 2) = 1 / (2 * u) := by
        field_simp [hu0.ne']
      rwa [h2] at h1
    have hzeta_ge : (5 + 8 * u) / (10 * u) ≤
        psi 4 u / delta 4 u + psi 4 t / delta 4 t + 1 := by
      have heq : 1 / (2 * u) + 4 / 5 = (5 + 8 * u) / (10 * u) := by
        field_simp [hu0.ne']
        ring
      linarith [hu_div]
    have hπ_le35 : π ≤ 3 / 5 := by
      have ht9 : t ≤ 9 / 26 := htT.trans capRoot_four_bounds.2
      have hu9 : u ≤ 9 / 26 := hut.trans ht9
      have h1π : (17 / 26 : ℝ) ^ 2 ≤ 1 - π := by
        have : 1 - π = (1 - t) * (1 - u) := by dsimp [π]; ring
        rw [this]
        nlinarith
      norm_num at h1π
      linarith
    have hpsi_π_ge := psi_four_ge_half_mul_one_sub hπ_mem.1 hπ_le35
    have hlast := dReserve_four_pi_bound hu0.le hut htT
    have hprod1 : 1 ≤ (4 : ℝ) * ((5 + 8 * u) / (10 * u)) * (π * (1 - π) / 2) := by
      have hsimp : (4 : ℝ) * ((5 + 8 * u) / (10 * u)) * (π * (1 - π) / 2) =
          π * (1 - π) * (5 + 8 * u) / (5 * u) := by
        field_simp [hu0.ne']
        ring
      rw [hsimp, one_le_div (by positivity)]
      exact hlast
    have hprod2 :
        (4 : ℝ) * ((5 + 8 * u) / (10 * u)) * (π * (1 - π) / 2) ≤
          (4 : ℝ) * (psi 4 u / delta 4 u + psi 4 t / delta 4 t + 1) * psi 4 π := by
      have ha_nn : 0 ≤ (4 : ℝ) * ((5 + 8 * u) / (10 * u)) := by positivity
      have hb_nn : 0 ≤ π * (1 - π) / 2 := by nlinarith [hπ_mem.1, hπ_mem.2]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hzeta_ge (by norm_num)) hpsi_π_ge hb_nn
        (by linarith)
    simpa using hprod1.trans hprod2

/-- D-reserve lemma at floor equality: for `4 ≤ k` and `t, u ∈ (0, capRoot k]`,
`1 ≤ k * (psi k u / delta k u + psi k t / delta k t + 1) * psi k (t + u - t * u)`. -/
theorem dReserve_at_floor_eq {k : ℕ} (hk : 4 ≤ k) {t u : ℝ}
    (ht0 : 0 < t) (htT : t ≤ capRoot k) (hu0 : 0 < u) (huT : u ≤ capRoot k) :
    1 ≤ (k : ℝ) * (psi k u / delta k u + psi k t / delta k t + 1) *
      psi k (t + u - t * u) := by
  rcases le_total u t with hut | htu
  · exact dReserve_at_floor_eq_ordered hk hu0 hut htT
  · have h := dReserve_at_floor_eq_ordered hk ht0 htu huT
    have hpi : u + t - u * t = t + u - t * u := by ring
    have hsum : psi k t / delta k t + psi k u / delta k u =
        psi k u / delta k u + psi k t / delta k t := add_comm _ _
    rwa [hpi, hsum] at h

/-- Exact expansion of `dBaseC0 k t u m ℓ - dBaseC0 k t u (psi k t) (psi k u)` in terms of the
floor excesses `m - psi k t` and `ℓ - psi k u`. -/
theorem dBaseC0_sub_floor_eq {k : ℕ} (hk : 2 ≤ k) (t u m ℓ : ℝ) :
    dBaseC0 k t u m ℓ - dBaseC0 k t u (psi k t) (psi k u) =
      (1 - u) ^ k * (m - psi k t) + (1 - t - ((k : ℝ) - 1) * m) * (ℓ - psi k u) := by
  rw [← one_sub_sub_mul_psi hk u, dBaseC0_eq, dBaseC0_eq]
  ring

/-- Reserve at actual floors: for `4 ≤ k`, `t, u ∈ [0, capRoot k]`, `m ≥ psi k t`, `ℓ ≥ psi k u`,
`0 < t - m`, `0 < u - ℓ`, and `0 ≤ 1 - 2 * t - (k - 2) * m`, one has
`1 ≤ k * (ℓ / (u - ℓ) + m / (t - m) + 1) * dBaseC0 k t u m ℓ`. -/
theorem dReserve_actual_floors {k : ℕ} (hk : 4 ≤ k) {t u m ℓ : ℝ}
    (ht : t ∈ Set.Icc 0 (capRoot k)) (hu : u ∈ Set.Icc 0 (capRoot k))
    (hm : psi k t ≤ m) (hℓ : psi k u ≤ ℓ) (hα : 0 < t - m) (hβ : 0 < u - ℓ)
    (hPα : 0 ≤ 1 - 2 * t - ((k : ℝ) - 2) * m) :
    1 ≤ (k : ℝ) * (ℓ / (u - ℓ) + m / (t - m) + 1) * dBaseC0 k t u m ℓ := by
  have hk2 : 2 ≤ k := by omega
  have ht1 : t ∈ Set.Icc 0 1 := ⟨ht.1, ht.2.trans (capRoot_le_one k)⟩
  have hu1 : u ∈ Set.Icc 0 1 := ⟨hu.1, hu.2.trans (capRoot_le_one k)⟩
  have hdt_pos : 0 < delta k t := by rw [delta_eq]; linarith
  have hdu_pos : 0 < delta k u := by rw [delta_eq]; linarith
  have ht0 : 0 < t := lt_of_le_of_ne ht.1 fun h ↦ by
    rw [← h, delta_zero] at hdt_pos
    exact lt_irrefl 0 hdt_pos
  have hu0 : 0 < u := lt_of_le_of_ne hu.1 fun h ↦ by
    rw [← h, delta_zero] at hdu_pos
    exact lt_irrefl 0 hdu_pos
  have hres_eq := dReserve_at_floor_eq hk ht0 ht.2 hu0 hu.2
  rw [← dBaseC0_floor_eq hk2] at hres_eq
  have hc0_eq_nn : 0 ≤ dBaseC0 k t u (psi k t) (psi k u) := by
    rw [dBaseC0_floor_eq hk2]
    exact psi_nonneg hk2 ⟨by nlinarith [ht1.1, ht1.2, hu1.1], by nlinarith [ht1.2, hu1.1, hu1.2]⟩
  have hP_nn : 0 ≤ 1 - t - ((k : ℝ) - 1) * m := by linarith
  have h1u_pow_nn : 0 ≤ (1 - u) ^ k := pow_nonneg (sub_nonneg.mpr hu1.2) k
  have hc0_le : dBaseC0 k t u (psi k t) (psi k u) ≤ dBaseC0 k t u m ℓ := by
    have hdiff := dBaseC0_sub_floor_eq hk2 t u m ℓ
    have h1 : 0 ≤ (1 - u) ^ k * (m - psi k t) := mul_nonneg h1u_pow_nn (sub_nonneg.mpr hm)
    have h2 : 0 ≤ (1 - t - ((k : ℝ) - 1) * m) * (ℓ - psi k u) :=
      mul_nonneg hP_nn (sub_nonneg.mpr hℓ)
    linarith
  have hfrac_u : psi k u / delta k u ≤ ℓ / (u - ℓ) := by
    rw [div_le_div_iff₀ hdu_pos hβ, delta_eq]
    nlinarith [hu0]
  have hfrac_t : psi k t / delta k t ≤ m / (t - m) := by
    rw [div_le_div_iff₀ hdt_pos hα, delta_eq]
    nlinarith [ht0]
  have hzeta_eq_nn : 0 ≤ psi k u / delta k u + psi k t / delta k t + 1 := by
    have : 0 ≤ psi k u / delta k u := div_nonneg (psi_nonneg hk2 hu1) hdu_pos.le
    have : 0 ≤ psi k t / delta k t := div_nonneg (psi_nonneg hk2 ht1) hdt_pos.le
    linarith
  have hzeta_le :
      psi k u / delta k u + psi k t / delta k t + 1 ≤ ℓ / (u - ℓ) + m / (t - m) + 1 := by
    linarith
  have hprod :
      (k : ℝ) * (psi k u / delta k u + psi k t / delta k t + 1) *
          dBaseC0 k t u (psi k t) (psi k u) ≤
        (k : ℝ) * (ℓ / (u - ℓ) + m / (t - m) + 1) * dBaseC0 k t u m ℓ :=
    mul_le_mul (mul_le_mul_of_nonneg_left hzeta_le (by positivity)) hc0_le hc0_eq_nn
      (mul_nonneg (by positivity) (hzeta_eq_nn.trans hzeta_le))
  exact hres_eq.trans hprod

private lemma sum_fin_split_two_sub {n : ℕ} (hn : 2 ≤ n) (f : Fin n → ℝ) :
    ∑ i : Fin n, f i =
      f ⟨0, by omega⟩ + f ⟨1, hn⟩ +
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 2 ≤ i.1), f i := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, hn⟩
  have hi : i₀ ≠ i₁ := by
    intro h
    have hv := congr_arg Fin.val h
    dsimp [i₀, i₁] at hv
    omega
  let S : Finset (Fin n) := {i₀, i₁}
  have hSc : Sᶜ = Finset.univ.filter (fun i : Fin n ↦ 2 ≤ i.1) := by
    ext i
    simp only [S, i₀, i₁, Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff]
    omega
  rw [← Finset.sum_add_sum_compl S f, Finset.sum_pair hi, hSc]

private lemma dRunnerUp_le_left {n : ℕ} (hn : 2 ≤ n) {xhat yhat : Fin n → ℝ}
    (hx_nn : ∀ i, 0 ≤ xhat i) (hy_anti : Antitone yhat)
    {α β Q : ℝ} (hx1 : xhat ⟨1, hn⟩ ≤ α) (hy0 : yhat ⟨0, by omega⟩ ≤ Q)
    (hy1 : yhat ⟨1, hn⟩ ≤ β) (hQβ : 0 ≤ Q - β) :
    xhat ⟨0, by omega⟩ * yhat ⟨1, hn⟩ + xhat ⟨1, hn⟩ * yhat ⟨0, by omega⟩ +
        (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 2 ≤ i.1), xhat i * yhat i) ≤
      (∑ i, xhat i) * β + α * (Q - β) := by
  have htail :
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 2 ≤ i.1), xhat i * yhat i ≤
        (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 2 ≤ i.1), xhat i) * β := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    rw [Finset.mem_filter] at hi
    have h1i : (⟨1, hn⟩ : Fin n) ≤ i := Fin.le_def.mpr (Nat.le_of_succ_le hi.2)
    exact mul_le_mul_of_nonneg_left ((hy_anti h1i).trans hy1) (hx_nn i)
  have hRβ : (∑ i, xhat i) * β = xhat ⟨0, by omega⟩ * β + xhat ⟨1, hn⟩ * β +
      (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 2 ≤ i.1), xhat i) * β := by
    rw [sum_fin_split_two_sub hn xhat]
    ring
  have ht0 : xhat ⟨0, by omega⟩ * yhat ⟨1, hn⟩ ≤ xhat ⟨0, by omega⟩ * β :=
    mul_le_mul_of_nonneg_left hy1 (hx_nn _)
  have ht1 : xhat ⟨1, hn⟩ * yhat ⟨0, by omega⟩ ≤ xhat ⟨1, hn⟩ * Q :=
    mul_le_mul_of_nonneg_left hy0 (hx_nn _)
  have hx1_Qβ : xhat ⟨1, hn⟩ * (Q - β) ≤ α * (Q - β) :=
    mul_le_mul_of_nonneg_right hx1 hQβ
  linarith

/-- Complete scalar D-core theorem: for `4 ≤ k`, `t, u ∈ [0, capRoot k]`, valid global floors
`m ≥ psi k t` and `ℓ ≥ psi k u`, and nonnegative antitone residual blocks `xhat, yhat` satisfying
the D-type total-mass and top-two bounds, if `B = c + B_res ≤ capRoot k` then `psi k B ≤ c`. -/
theorem dCore_scalar {k : ℕ} (hk : 4 ≤ k) {t u m ℓ : ℝ}
    (ht : t ∈ Set.Icc 0 (capRoot k)) (hu : u ∈ Set.Icc 0 (capRoot k))
    (hm : psi k t ≤ m) (hℓ : psi k u ≤ ℓ) (hm_le : m ≤ t) (hℓ_le : ℓ ≤ u)
    (hPα : 0 ≤ 1 - 2 * t - ((k : ℝ) - 2) * m)
    (hQβ : 0 ≤ 1 - 2 * u - ((k : ℝ) - 2) * ℓ)
    {xhat yhat : Fin (k - 1) → ℝ}
    (hx_anti : Antitone xhat) (hy_anti : Antitone yhat)
    (hx_nn : ∀ i, 0 ≤ xhat i) (hy_nn : ∀ i, 0 ≤ yhat i)
    (hR : 1 - t - ((k : ℝ) - 1) * m ≤ ∑ i, xhat i)
    (hx0 : xhat ⟨0, by omega⟩ ≤ 1 - t - ((k : ℝ) - 1) * m)
    (hx1 : xhat ⟨1, by omega⟩ ≤ t - m)
    (hS : 1 - u - ((k : ℝ) - 1) * ℓ ≤ ∑ i, yhat i)
    (hy0 : yhat ⟨0, by omega⟩ ≤ 1 - u - ((k : ℝ) - 1) * ℓ)
    (hy1 : yhat ⟨1, by omega⟩ ≤ u - ℓ)
    (hB_cap : ((k : ℝ) - 1) * m * ℓ + m * (∑ i, yhat i) + ℓ * (∑ i, xhat i) +
      (xhat ⟨0, by omega⟩ * yhat ⟨1, by omega⟩ + xhat ⟨1, by omega⟩ * yhat ⟨0, by omega⟩ +
        ∑ i ∈ Finset.univ.filter (fun i : Fin (k - 1) ↦ 2 ≤ i.1), xhat i * yhat i) ≤
      capRoot k) :
    psi k (((k : ℝ) - 1) * m * ℓ + m * (∑ i, yhat i) + ℓ * (∑ i, xhat i) +
      (xhat ⟨0, by omega⟩ * yhat ⟨1, by omega⟩ + xhat ⟨1, by omega⟩ * yhat ⟨0, by omega⟩ +
        ∑ i ∈ Finset.univ.filter (fun i : Fin (k - 1) ↦ 2 ≤ i.1), xhat i * yhat i)) ≤
      ((k : ℝ) - 1) * m * ℓ + m * (∑ i, yhat i) + ℓ * (∑ i, xhat i) := by
  have hk2 : 2 ≤ k := by omega
  have hn2 : 2 ≤ k - 1 := by omega
  set R := ∑ i, xhat i
  set S := ∑ i, yhat i
  set P := 1 - t - ((k : ℝ) - 1) * m
  set Q := 1 - u - ((k : ℝ) - 1) * ℓ
  set α := t - m
  set β := u - ℓ
  set ρ := R - P
  set σ := S - Q
  set c := ((k : ℝ) - 1) * m * ℓ + m * S + ℓ * R
  set B_res := xhat ⟨0, by omega⟩ * yhat ⟨1, hn2⟩ + xhat ⟨1, hn2⟩ * yhat ⟨0, by omega⟩ +
    ∑ i ∈ Finset.univ.filter (fun i : Fin (k - 1) ↦ 2 ≤ i.1), xhat i * yhat i
  set B := c + B_res
  set c₀ := dBaseC0 k t u m ℓ
  set E₀ := dBaseE0 k t u m ℓ
  have hm0 : 0 ≤ m := (psi_nonneg hk2 ⟨ht.1, ht.2.trans (capRoot_le_one k)⟩).trans hm
  have hℓ0 : 0 ≤ ℓ := (psi_nonneg hk2 ⟨hu.1, hu.2.trans (capRoot_le_one k)⟩).trans hℓ
  have hρ : 0 ≤ ρ := sub_nonneg.mpr hR
  have hσ : 0 ≤ σ := sub_nonneg.mpr hS
  have hP_sub_α : 0 ≤ P - α := by dsimp [P, α]; linarith
  have hQ_sub_β : 0 ≤ Q - β := by dsimp [Q, β]; linarith
  have hc_eq : c = c₀ + m * σ + ℓ * ρ := by
    dsimp [c, c₀, σ, ρ, P, Q]
    rw [dBaseC0_eq]
    ring
  have hBres_E1 : B_res ≤ E₀ + β * ρ := by
    have h1 := dRunnerUp_le_left hn2 hx_nn hy_anti hx1 hy0 hy1 hQ_sub_β
    have hid : R * β + α * (Q - β) = E₀ + β * ρ := by
      dsimp [E₀, ρ, P, Q, α, β]
      rw [dBaseE0_eq]
      ring
    linarith
  have hBres_E2 : B_res ≤ E₀ + α * σ := by
    have h1 := dRunnerUp_le_left hn2 hy_nn hx_anti hy1 hx0 hx1 hP_sub_α
    have hsym : yhat ⟨0, by omega⟩ * xhat ⟨1, hn2⟩ + yhat ⟨1, hn2⟩ * xhat ⟨0, by omega⟩ +
        (∑ i ∈ Finset.univ.filter (fun i : Fin (k - 1) ↦ 2 ≤ i.1), yhat i * xhat i) = B_res := by
      dsimp [B_res]
      have hsum : (∑ i ∈ Finset.univ.filter (fun i : Fin (k - 1) ↦ 2 ≤ i.1), yhat i * xhat i) =
          ∑ i ∈ Finset.univ.filter (fun i : Fin (k - 1) ↦ 2 ≤ i.1), xhat i * yhat i :=
        Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      rw [hsum]
      ring
    have hid : S * α + β * (P - α) = E₀ + α * σ := by
      dsimp [E₀, σ, P, Q, α, β]
      rw [dBaseE0_eq]
      ring
    linarith
  have hc0_nn : 0 ≤ c₀ := dBaseC0_nonneg hk2 hm0 hℓ0 hm_le hℓ_le hPα hQβ
  have hH0_nn : 0 ≤ c₀ + E₀ := dBaseH0_nonneg hk2 hm0 hℓ0 hm_le hℓ_le hPα hQβ
  have hH0_cap : c₀ + E₀ ≤ capRoot k := dBaseH0_le_capRoot hk2 ht hu hm hℓ hℓ_le
  have hF0 : psi k (c₀ + E₀) ≤ c₀ := psi_dBaseH0_le_dBaseC0 hk ht hu hm hℓ hm_le hℓ_le hPα hQβ
  have hBres_nn : 0 ≤ B_res := by
    dsimp [B_res]
    have hs : 0 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin (k - 1) ↦ 2 ≤ i.1), xhat i * yhat i :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (hx_nn i) (hy_nn i)
    have h01 : 0 ≤ xhat ⟨0, by omega⟩ * yhat ⟨1, hn2⟩ := mul_nonneg (hx_nn _) (hy_nn _)
    have h10 : 0 ≤ xhat ⟨1, hn2⟩ * yhat ⟨0, by omega⟩ := mul_nonneg (hx_nn _) (hy_nn _)
    linarith
  have hc_ge_c0 : c₀ ≤ c := by
    rw [hc_eq]
    have : 0 ≤ m * σ + ℓ * ρ := add_nonneg (mul_nonneg hm0 hσ) (mul_nonneg hℓ0 hρ)
    linarith
  have hB_mem : B ∈ Set.Icc 0 1 :=
    ⟨add_nonneg (hc0_nn.trans hc_ge_c0) hBres_nn, hB_cap.trans (capRoot_le_one k)⟩
  by_cases hα0 : α = 0
  · refine dPath_transfer hk le_rfl le_rfl hH0_nn hH0_cap ?_ hB_mem ?_ ?_
    · intro τ' hτ'0 hτ'le _
      have h0 : τ' = 0 := le_antisymm hτ'le hτ'0
      subst h0
      rw [dPathMargin_zero]
      linarith
    · have hBc_eq : B - c = B_res := by dsimp [B]; ring
      rw [hα0, zero_mul, add_zero] at hBres_E2
      linarith
    · simpa using hc_ge_c0
  · by_cases hβ0 : β = 0
    · refine dPath_transfer hk le_rfl le_rfl hH0_nn hH0_cap ?_ hB_mem ?_ ?_
      · intro τ' hτ'0 hτ'le _
        have h0 : τ' = 0 := le_antisymm hτ'le hτ'0
        subst h0
        rw [dPathMargin_zero]
        linarith
      · have hBc_eq : B - c = B_res := by dsimp [B]; ring
        rw [hβ0, zero_mul, add_zero] at hBres_E1
        linarith
      · simpa using hc_ge_c0
    · have hα_pos : 0 < α := lt_of_le_of_ne (sub_nonneg.mpr hm_le) (Ne.symm hα0)
      have hβ_pos : 0 < β := lt_of_le_of_ne (sub_nonneg.mpr hℓ_le) (Ne.symm hβ0)
      set τ := min (β * ρ) (α * σ)
      set ζ := ℓ / β + m / α
      have hτ_nn : 0 ≤ τ := le_min (mul_nonneg hβ_pos.le hρ) (mul_nonneg hα_pos.le hσ)
      have hζ_nn : 0 ≤ ζ := add_nonneg (div_nonneg hℓ0 hβ_pos.le) (div_nonneg hm0 hα_pos.le)
      have hres := dReserve_actual_floors hk ht hu hm hℓ hα_pos hβ_pos hPα
      refine dPath_transfer hk hζ_nn hτ_nn hH0_nn hH0_cap ?_ hB_mem ?_ ?_
      · intro τ' hτ'0 _ harg
        exact dPathMargin_nonneg_of_reserve hk2 hζ_nn hH0_nn hF0 hres hτ'0 harg
      · have hBc_eq : B - c = B_res := by dsimp [B]; ring
        rw [hBc_eq]
        have hτ1 : τ ≤ β * ρ := min_le_left _ _
        have hτ2 : τ ≤ α * σ := min_le_right _ _
        rcases min_cases (β * ρ) (α * σ) with ⟨hmin, _⟩ | ⟨hmin, _⟩ <;> linarith
      · rw [hc_eq]
        have h1 : (ℓ / β) * τ ≤ ℓ * ρ := by
          have hτ_le : τ ≤ β * ρ := min_le_left _ _
          have hmul := mul_le_mul_of_nonneg_left hτ_le (div_nonneg hℓ0 hβ_pos.le)
          have hsimp : (ℓ / β) * (β * ρ) = ℓ * ρ := by field_simp [hβ_pos.ne']
          rwa [hsimp] at hmul
        have h2 : (m / α) * τ ≤ m * σ := by
          have hτ_le : τ ≤ α * σ := min_le_right _ _
          have hmul := mul_le_mul_of_nonneg_left hτ_le (div_nonneg hm0 hα_pos.le)
          have hsimp : (m / α) * (α * σ) = m * σ := by field_simp [hα_pos.ne']
          rwa [hsimp] at hmul
        dsimp [ζ]
        linarith

end Papers.arxiv_2608_00081

end
