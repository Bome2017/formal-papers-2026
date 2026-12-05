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
public import Papers.arxiv_2606_23750.DiscriminantSeriesOne

import Mathlib.Topology.Order.IntermediateValue

/-!
# Discriminant Series II (`G₅`–`G₈`, Section 4)

This module formalizes Section 4 (`CC26_4.tex:609-860`) of S. R. Mane, *Power series for roots
of a trinomial and Kummer-like identities for higher order hypergeometric series*
(`arXiv:2606.23750`), under standard Lean axioms:

1. **Section 4.1 (`G₅` / `G₆`, `β̂_k` in `χ̂ = chiHatParam n p q`)**: recurrence `betaHatCoeff`,
   formal series `seriesG5` / `seriesG6`, exact `implicitResidual = 0` identity, open-disc root
   equations for `r^n + p r + (1 - D_n) q = 0` over `ℝ` and `ℂ`, original-trinomial substitution
   `qEff2 = q / (1 - D_n)` (`rEff2`), parameter symmetries, and formal disproof + repair of
   Erratum #4 (`CC26_4.tex:658`, `n^(n-1)` vs `n^n` denominator in `β̂₁`).
2. **Section 4.2 (`G₇` / `G₈`, `α̂_k` in `η̂ = etaHatParam n p q`)**: recurrence `alphaHatCoeff`,
   formal series `seriesG7` / `seriesG8`, exact `implicitResidual = 0` identity, open-disc root
   equations for `r^n + p r + q * (1 + D_n / η̂) = 0` over `ℝ` and `ℂ`, auxiliary degree-`n`
   polynomial `qEff3Poly` (`CC26_4.tex:854`), existence of `qEff3` for all odd `n ≥ 3`,
   original-trinomial root theorem for any solution `qEff3`, parameter symmetries, and formal
   disproof + repair of Erratum #5 (`CC26_4.tex:786,789`, `+ M̂_k` vs `- M̂_k` in `α̂_k`).
-/

public section

namespace Papers.arxiv_2606_23750

open scoped BigOperators Nat PowerSeries

/-! ### Section 4.1: `G₅` / `G₆` (`β̂_k` in `χ̂ = chiHatParam n p q`) and Erratum #4 -/

section SeriesG5G6

/-- Recursive coefficients `β̂_k` (repaired from `CC26_4.tex:658,670`) of `G₅` (`n` odd) and
`G₆` (`n` even) in `χ̂ = chiHatParam n p q`. -/
noncomputable def betaHatCoeff {K : Type*} [Field K] (n : ℕ) : ℕ → K
  | 0 => 1
  | 1 => -discCoeff n / betaDenom n
  | k + 2 =>
    -(n : K) * discCoeff n / betaDenom n * betaHatCoeff n (k + 1) +
      (discCoeff n / betaDenom n) *
        tailPowerCoeff (fun m ↦ if _ : m < k + 2 then betaHatCoeff n m else 0) n (k + 2) -
      (discCoeff n / betaDenom n) *
        tailPowerCoeff (fun m ↦ if _ : m < k + 2 then betaHatCoeff n m else 0) n (k + 1)
termination_by k => k

/-- Value of `betaHatCoeff` at `k = 0`. -/
@[simp] theorem betaHatCoeff_zero {K : Type*} [Field K] (n : ℕ) :
    betaHatCoeff (K := K) n 0 = 1 := by
  rw [betaHatCoeff]

/-- Repaired linear coefficient `β̂₁ = -D_n / (1 - n * D_n)` (Erratum #4 repair for
`CC26_4.tex:658`). -/
@[simp] theorem betaHatCoeff_one {K : Type*} [Field K] (n : ℕ) :
    betaHatCoeff (K := K) n 1 = -discCoeff n / betaDenom n := by
  rw [betaHatCoeff]

/-- Recurrence relation for `betaHatCoeff` at `k + 2` (`CC26_4.tex:670`). -/
theorem betaHatCoeff_add_two {K : Type*} [Field K] (n k : ℕ) :
    betaHatCoeff (K := K) n (k + 2) =
      (discCoeff n / betaDenom n) *
        (-(n : K) * betaHatCoeff n (k + 1) +
          tailPowerCoeff (betaHatCoeff (K := K) n) n (k + 2) -
          tailPowerCoeff (betaHatCoeff (K := K) n) n (k + 1)) := by
  rw [betaHatCoeff]
  have h1 :
      tailPowerCoeff (fun m ↦ if _ : m < k + 2 then betaHatCoeff (K := K) n m else 0) n (k + 2) =
        tailPowerCoeff (betaHatCoeff (K := K) n) n (k + 2) :=
    tailPowerCoeff_congr fun m hm ↦ by simp [hm]
  have h2 :
      tailPowerCoeff (fun m ↦ if _ : m < k + 2 then betaHatCoeff (K := K) n m else 0) n (k + 1) =
        tailPowerCoeff (betaHatCoeff (K := K) n) n (k + 1) :=
    tailPowerCoeff_congr fun m hm ↦ by simp [Nat.lt_trans hm (Nat.lt_succ_self (k + 1))]
  rw [h1, h2]
  ring

/-- Definitional expansion of `betaHatCoeff`. -/
theorem betaHatCoeff_def {K : Type*} [Field K] (n k : ℕ) :
    betaHatCoeff (K := K) n k =
      match k with
      | 0 => 1
      | 1 => -discCoeff n / betaDenom n
      | m + 2 =>
        (discCoeff n / betaDenom n) *
          (-(n : K) * betaHatCoeff n (m + 1) +
            tailPowerCoeff (betaHatCoeff (K := K) n) n (m + 2) -
            tailPowerCoeff (betaHatCoeff (K := K) n) n (m + 1)) := by
  rcases k with _ | _ | m
  · exact betaHatCoeff_zero n
  · exact betaHatCoeff_one n
  · exact betaHatCoeff_add_two n m

/-- Formal power series `G₅(X) = ∑' k, β̂_k X^k` (`CC26_4.tex:622`, odd-`n` label). -/
noncomputable def seriesG5 (K : Type*) [Field K] (n : ℕ) : K⟦X⟧ :=
  PowerSeries.mk (betaHatCoeff n)

/-- Formal power series `G₆(X) = ∑' k, β̂_k X^k` (`CC26_4.tex:708`, even-`n` label). -/
noncomputable def seriesG6 (K : Type*) [Field K] (n : ℕ) : K⟦X⟧ :=
  seriesG5 K n

/-- Definitional expansion of `seriesG5`. -/
theorem seriesG5_def (K : Type*) [Field K] (n : ℕ) :
    seriesG5 K n = PowerSeries.mk (betaHatCoeff n) := by
  rfl

/-- Definitional equality `seriesG6 = seriesG5`. -/
theorem seriesG6_eq_seriesG5 (K : Type*) [Field K] (n : ℕ) :
    seriesG6 K n = seriesG5 K n := by
  rfl

/-- Coefficient of `X^k` in `seriesG5 K n`. -/
@[simp] theorem coeff_seriesG5 {K : Type*} [Field K] (n k : ℕ) :
    PowerSeries.coeff k (seriesG5 K n) = betaHatCoeff (K := K) n k := by
  rw [seriesG5_def, PowerSeries.coeff_mk]

/-- Constant term of `seriesG5 K n` is `1`. -/
@[simp] theorem constantCoeff_seriesG5 (K : Type*) [Field K] (n : ℕ) :
    PowerSeries.constantCoeff (seriesG5 K n) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_seriesG5, betaHatCoeff_zero]

/-- Formal `implicitResidual = 0` equation satisfied by `T = seriesG5 K n - 1`. -/
theorem implicitResidual_seriesG5_sub_one (K : Type*) [Field K] (n : ℕ) :
    implicitResidual n (-discCoeff (K := K) n / betaDenom n)
      (-(n : K) * discCoeff n / betaDenom n) (discCoeff n / betaDenom n)
      (-(discCoeff n / betaDenom n)) (seriesG5 K n - 1) = 0 := by
  apply implicitResidual_eq_zero_of_coeff_eq
  · simp [PowerSeries.coeff_zero_eq_constantCoeff]
  · simp [PowerSeries.coeff_one]
  · intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [show m + 2 - 1 = m + 1 by omega]
    have hT0 : PowerSeries.constantCoeff (seriesG5 K n - 1) = 0 := by simp
    rw [tailPowerCoeff_one_add hT0, tailPowerCoeff_one_add hT0]
    have hc1 : PowerSeries.coeff (m + 2) (seriesG5 K n - 1) =
        betaHatCoeff (K := K) n (m + 2) := by
      rw [map_sub, coeff_seriesG5, PowerSeries.coeff_one,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), sub_zero]
    have hc2 : PowerSeries.coeff (m + 1) (seriesG5 K n - 1) =
        betaHatCoeff (K := K) n (m + 1) := by
      rw [map_sub, coeff_seriesG5, PowerSeries.coeff_one,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), sub_zero]
    have hcongr2 :
        tailPowerCoeff (fun i ↦ if i = 0 then 1 else PowerSeries.coeff i (seriesG5 K n - 1))
            n (m + 2) =
          tailPowerCoeff (betaHatCoeff (K := K) n) n (m + 2) := by
      refine tailPowerCoeff_congr fun i _ ↦ ?_
      rcases i with _ | i
      · simp
      · simp [PowerSeries.coeff_one]
    have hcongr1 :
        tailPowerCoeff (fun i ↦ if i = 0 then 1 else PowerSeries.coeff i (seriesG5 K n - 1))
            n (m + 1) =
          tailPowerCoeff (betaHatCoeff (K := K) n) n (m + 1) := by
      refine tailPowerCoeff_congr fun i _ ↦ ?_
      rcases i with _ | i
      · simp
      · simp [PowerSeries.coeff_one]
    rw [hc1, hc2, hcongr2, hcongr1, betaHatCoeff_add_two]
    ring

/-- Open-disc analyticity and polynomial residual for `seriesG5 ℝ n` (`n ≥ 2`):
`D_n * (1 - χ̂) * y^n - (y - 1) - D_n = 0`. -/
theorem seriesG5_onOpenDisc_and_residual {n : ℕ} (hn : 2 ≤ n) :
    ∃ R : ℝ, 0 < R ∧ (seriesG5 ℝ n).OnOpenDisc R ∧
      (PowerSeries.map Complex.ofRealHom (seriesG5 ℝ n)).OnOpenDisc R ∧
      (∀ χ : ℝ, |χ| < R →
        discCoeff n * (1 - χ) * (seriesG5 ℝ n).evalAt χ ^ n -
          ((seriesG5 ℝ n).evalAt χ - 1) - discCoeff n = 0) ∧
      (∀ χ : ℂ, ‖χ‖ < R →
        discCoeff (K := ℂ) n * (1 - χ) *
            (PowerSeries.map Complex.ofRealHom (seriesG5 ℝ n)).evalAt χ ^ n -
          ((PowerSeries.map Complex.ofRealHom (seriesG5 ℝ n)).evalAt χ - 1) -
          discCoeff (K := ℂ) n = 0) := by
  have hT0 : PowerSeries.constantCoeff (seriesG5 ℝ n - 1) = 0 := by simp
  obtain ⟨R, hR, _, h1Td, hCd, hreal, hcx⟩ :=
    exists_pos_radius_evalAt_implicit_eq_zero hT0 (implicitResidual_seriesG5_sub_one ℝ n)
  rw [add_sub_cancel] at h1Td hCd
  have hbd_nz : betaDenom (K := ℝ) n ≠ 0 := (betaDenom_pos hn).1.ne'
  refine ⟨R, hR, h1Td, hCd, ?_, ?_⟩
  · intro χ hχ
    have h := hreal χ hχ
    rw [add_sub_cancel] at h
    have hmul : betaDenom (K := ℝ) n *
        ((-discCoeff n / betaDenom n) * χ +
          (-(n : ℝ) * discCoeff n / betaDenom n) * (χ * ((seriesG5 ℝ n).evalAt χ - 1)) +
          (discCoeff n / betaDenom n + -(discCoeff n / betaDenom n) * χ) *
            ((seriesG5 ℝ n).evalAt χ ^ n - 1 - (n : ℝ) * ((seriesG5 ℝ n).evalAt χ - 1)) -
          ((seriesG5 ℝ n).evalAt χ - 1)) = 0 := by
      rw [h, mul_zero]
    have hexp :
        betaDenom (K := ℝ) n *
            ((-discCoeff n / betaDenom n) * χ +
              (-(n : ℝ) * discCoeff n / betaDenom n) * (χ * ((seriesG5 ℝ n).evalAt χ - 1)) +
              (discCoeff n / betaDenom n + -(discCoeff n / betaDenom n) * χ) *
                ((seriesG5 ℝ n).evalAt χ ^ n - 1 - (n : ℝ) * ((seriesG5 ℝ n).evalAt χ - 1)) -
              ((seriesG5 ℝ n).evalAt χ - 1)) =
          discCoeff n * (1 - χ) * (seriesG5 ℝ n).evalAt χ ^ n -
            ((seriesG5 ℝ n).evalAt χ - 1) - discCoeff n := by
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
    simp only [Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast,
      hd, hbd] at h
    have hmul : betaDenom (K := ℂ) n *
        ((-discCoeff (K := ℂ) n / betaDenom n) * χ +
          (-(n : ℂ) * discCoeff n / betaDenom n) *
            (χ * ((PowerSeries.map Complex.ofRealHom (seriesG5 ℝ n)).evalAt χ - 1)) +
          (discCoeff n / betaDenom n + -(discCoeff n / betaDenom n) * χ) *
            ((PowerSeries.map Complex.ofRealHom (seriesG5 ℝ n)).evalAt χ ^ n - 1 -
              (n : ℂ) * ((PowerSeries.map Complex.ofRealHom (seriesG5 ℝ n)).evalAt χ - 1)) -
          ((PowerSeries.map Complex.ofRealHom (seriesG5 ℝ n)).evalAt χ - 1)) = 0 := by
      rw [h, mul_zero]
    have hexp :
        betaDenom (K := ℂ) n *
            ((-discCoeff (K := ℂ) n / betaDenom n) * χ +
              (-(n : ℂ) * discCoeff n / betaDenom n) *
                (χ * ((PowerSeries.map Complex.ofRealHom (seriesG5 ℝ n)).evalAt χ - 1)) +
              (discCoeff n / betaDenom n + -(discCoeff n / betaDenom n) * χ) *
                ((PowerSeries.map Complex.ofRealHom (seriesG5 ℝ n)).evalAt χ ^ n - 1 -
                  (n : ℂ) *
                    ((PowerSeries.map Complex.ofRealHom (seriesG5 ℝ n)).evalAt χ - 1)) -
              ((PowerSeries.map Complex.ofRealHom (seriesG5 ℝ n)).evalAt χ - 1)) =
          discCoeff (K := ℂ) n * (1 - χ) *
              (PowerSeries.map Complex.ofRealHom (seriesG5 ℝ n)).evalAt χ ^ n -
            ((PowerSeries.map Complex.ofRealHom (seriesG5 ℝ n)).evalAt χ - 1) -
            discCoeff (K := ℂ) n := by
      have hb : betaDenom (K := ℂ) n = 1 - (n : ℂ) * discCoeff n := betaDenom_def n
      field_simp [hbdC_nz]
      rw [hb]
      ring
    exact hexp.symm.trans hmul

/-- Modified-trinomial root theorem for `G₅`/`G₆` over `ℝ` (`CC26_4.tex:675-682`): `-(q / p) *
G₅(χ̂)` satisfies `r^n + p r + (1 - D_n) q = 0` on the open convergence disc. -/
theorem seriesG5_eval_modified_trinomial_real {n : ℕ} (hn : 2 ≤ n) :
    ∃ R : ℝ, 0 < R ∧ (seriesG5 ℝ n).OnOpenDisc R ∧
      ∀ {p q : ℝ}, p ≠ 0 → |chiHatParam n p q| < R →
        (trinomialPoly n p ((1 - discCoeff n) * q)).eval
          (-(q / p) * (seriesG5 ℝ n).evalAt (chiHatParam n p q)) = 0 := by
  obtain ⟨R, hR, hdisc, _, hres, _⟩ := seriesG5_onOpenDisc_and_residual hn
  refine ⟨R, hR, hdisc, fun {p q} hp hχ ↦ ?_⟩
  set χ : ℝ := chiHatParam n p q
  set y : ℝ := (seriesG5 ℝ n).evalAt χ
  have hresχ := hres χ hχ
  have hden : ((n - 1 : ℕ) : ℝ) ^ (n - 1) * p ^ n ≠ 0 := by
    have hn1 : ((n - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact mul_ne_zero (pow_ne_zero (n - 1) hn1) (pow_ne_zero n hp)
  have hqpow := signed_q_pow_div_p_pow_eq_chiHatParam (by omega : 1 ≤ n)
    (Nat.cast_ne_zero.mpr (by omega)) (q := q) hden
  have hmul : (-(q / p) * y) ^ n = (-1 : ℝ) ^ n * q ^ n / p ^ n * y ^ n := by
    rw [mul_pow, neg_eq_neg_one_mul (q / p), mul_pow, div_pow]
    ring
  rw [trinomialPoly_eval, hmul, hqpow]
  have hcancel :
      (q * discCoeff n * (1 - χ)) * y ^ n + p * (-(q / p) * y) + (1 - discCoeff n) * q =
        q * (discCoeff n * (1 - χ) * y ^ n - (y - 1) - discCoeff n) := by
    field_simp [hp]
    ring
  rw [hcancel, hresχ, mul_zero]

/-- Modified-trinomial root theorem for `G₅`/`G₆` over `ℂ`. -/
theorem seriesG5_eval_modified_trinomial_complex {n : ℕ} (hn : 2 ≤ n) :
    ∃ R : ℝ, 0 < R ∧ (PowerSeries.map Complex.ofRealHom (seriesG5 ℝ n)).OnOpenDisc R ∧
      ∀ {p q : ℂ}, p ≠ 0 → ‖chiHatParam n p q‖ < R →
        (trinomialPoly n p ((1 - discCoeff n) * q)).eval
          (-(q / p) *
            (PowerSeries.map Complex.ofRealHom (seriesG5 ℝ n)).evalAt (chiHatParam n p q))
          = 0 := by
  obtain ⟨R, hR, _, hdisc, _, hres⟩ := seriesG5_onOpenDisc_and_residual hn
  refine ⟨R, hR, hdisc, fun {p q} hp hχ ↦ ?_⟩
  set χ : ℂ := chiHatParam n p q
  set y : ℂ := (PowerSeries.map Complex.ofRealHom (seriesG5 ℝ n)).evalAt χ
  have hresχ := hres χ hχ
  have hden : ((n - 1 : ℕ) : ℂ) ^ (n - 1) * p ^ n ≠ 0 := by
    have hn1 : ((n - 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact mul_ne_zero (pow_ne_zero (n - 1) hn1) (pow_ne_zero n hp)
  have hqpow := signed_q_pow_div_p_pow_eq_chiHatParam (by omega : 1 ≤ n)
    (Nat.cast_ne_zero.mpr (by omega)) (q := q) hden
  have hmul : (-(q / p) * y) ^ n = (-1 : ℂ) ^ n * q ^ n / p ^ n * y ^ n := by
    rw [mul_pow, neg_eq_neg_one_mul (q / p), mul_pow, div_pow]
    ring
  rw [trinomialPoly_eval, hmul, hqpow]
  have hcancel :
      (q * discCoeff n * (1 - χ)) * y ^ n + p * (-(q / p) * y) + (1 - discCoeff n) * q =
        q * (discCoeff n * (1 - χ) * y ^ n - (y - 1) - discCoeff n) := by
    field_simp [hp]
    ring
  rw [hcancel, hresχ, mul_zero]

/-- Effective constant term `qEff2 n q := q / (1 - discCoeff n)` (`CC26_4.tex:688`). -/
def qEff2 {K : Type*} [Field K] (n : ℕ) (q : K) : K :=
  q / (1 - discCoeff n)

/-- Definitional expansion of `qEff2`. -/
theorem qEff2_def {K : Type*} [Field K] (n : ℕ) (q : K) :
    qEff2 n q = q / (1 - discCoeff n) := by
  rfl

/-- `qEff2` equals `qEff1` (`q / (1 - discCoeff n)`). -/
theorem qEff2_eq_qEff1 {K : Type*} [Field K] (n : ℕ) (q : K) :
    qEff2 n q = qEff1 n q := by
  rw [qEff2_def, qEff1_def]

/-- Effective `G₅`/`G₆` root `rEff2 n p q := -(qEff2 n q / p) * G₆(χ̂(n, p, qEff2 n q))` solving
the original trinomial `x^n + p x + q = 0` (`eq:reff2`, `CC26_4.tex:696`). -/
noncomputable def rEff2 (n : ℕ) (p q : ℝ) : ℝ :=
  -(qEff2 n q / p) * (seriesG6 ℝ n).evalAt (chiHatParam n p (qEff2 n q))

/-- Definitional expansion of `rEff2`. -/
theorem rEff2_def (n : ℕ) (p q : ℝ) :
    rEff2 n p q = -(qEff2 n q / p) * (seriesG6 ℝ n).evalAt (chiHatParam n p (qEff2 n q)) := by
  rfl

/-- Original-trinomial root theorem for `G₅`/`G₆` over `ℝ` (`CC26_4.tex:696-701`): for `2 ≤ n`,
`p ≠ 0`, and `|χ̂(p, qEff2)| < R`, `rEff2 n p q` is a root of `x^n + p x + q = 0`. -/
theorem rEff2_eval_trinomial_real {n : ℕ} (hn : 2 ≤ n) :
    ∃ R : ℝ, 0 < R ∧ (seriesG6 ℝ n).OnOpenDisc R ∧
      ∀ {p q : ℝ}, p ≠ 0 → |chiHatParam n p (qEff2 n q)| < R →
        (trinomialPoly n p q).eval (rEff2 n p q) = 0 := by
  obtain ⟨R, hR, hdisc, hmod⟩ := seriesG5_eval_modified_trinomial_real hn
  have h1d : 1 - discCoeff (K := ℝ) n ≠ 0 := (one_sub_discCoeff_pos hn).ne'
  refine ⟨R, hR, hdisc, fun {p q} hp hχ ↦ ?_⟩
  have heq := hmod (p := p) (q := qEff2 n q) hp hχ
  have hmul : (1 - discCoeff (K := ℝ) n) * qEff2 n q = q := by
    rw [qEff2_def, mul_div_cancel₀ _ h1d]
  rwa [hmul] at heq

/-- Explicit open-disc convergence, enclosure, and original-trinomial root evaluation for `rEff2`
(`G₅`/`G₆`) under a concrete majorant radius `(R, M₀)`. -/
theorem rEff2_eval_trinomial_real_of_majorant {n : ℕ} (hn : 2 ≤ n) {R M₀ : ℝ}
    (hR : 0 ≤ R) (hM₀ : 0 ≤ M₀)
    (hmaj :
      (discCoeff n / betaDenom n) * R + ((n : ℝ) * discCoeff n / betaDenom n) * R * M₀ +
          (discCoeff n / betaDenom n + (discCoeff n / betaDenom n) * R) *
            ((1 + M₀) ^ n - 1 - (n : ℝ) * M₀) ≤ M₀) :
    (seriesG6 ℝ n).OnOpenDisc R ∧
      (∀ χ : ℝ, |χ| < R → |(seriesG6 ℝ n).evalAt χ - 1| ≤ M₀) ∧
      ∀ {p q : ℝ}, p ≠ 0 → |chiHatParam n p (qEff2 n q)| < R →
        (trinomialPoly n p q).eval (rEff2 n p q) = 0 := by
  have hT0 : PowerSeries.constantCoeff (seriesG5 ℝ n - 1) = 0 := by simp
  have hresT := implicitResidual_seriesG5_sub_one ℝ n
  have hd_nn : 0 ≤ discCoeff (K := ℝ) n := (discCoeff_pos hn).le
  have hbd_pos : 0 < betaDenom (K := ℝ) n := (betaDenom_pos hn).1
  have hc1 : |-discCoeff (K := ℝ) n / betaDenom n| ≤ discCoeff n / betaDenom n := by
    rw [neg_div, abs_neg, abs_of_nonneg (div_nonneg hd_nn hbd_pos.le)]
  have hc2 : |-(n : ℝ) * discCoeff n / betaDenom n| ≤ (n : ℝ) * discCoeff n / betaDenom n := by
    rw [neg_mul, neg_div, abs_neg,
      abs_of_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg n) hd_nn) hbd_pos.le)]
  have hd1 : |discCoeff (K := ℝ) n / betaDenom n| ≤ discCoeff n / betaDenom n := by
    rw [abs_of_nonneg (div_nonneg hd_nn hbd_pos.le)]
  have hd2 : |-(discCoeff (K := ℝ) n / betaDenom n)| ≤ discCoeff n / betaDenom n := by
    rw [abs_neg, abs_of_nonneg (div_nonneg hd_nn hbd_pos.le)]
  have hdiscT : (seriesG5 ℝ n - 1).OnOpenDisc R :=
    onOpenDisc_of_implicitResidual hT0 hresT hc1 hc2 hd1 hd2 hR hM₀ hmaj
  have hdisc : (seriesG6 ℝ n).OnOpenDisc R := by
    have h1 := one_add_onOpenDisc_of_implicitResidual hT0 hresT hc1 hc2 hd1 hd2 hR hM₀ hmaj
    rwa [add_sub_cancel, ← seriesG6_eq_seriesG5 ℝ n] at h1
  refine ⟨hdisc, fun χ hχ ↦ ?_, fun {p q} hp hχ ↦ ?_⟩
  · have hb := abs_evalAt_sub_one_le_of_majorant hT0 hresT hc1 hc2 hd1 hd2 hR hM₀ hmaj hχ
    rwa [add_sub_cancel, ← seriesG6_eq_seriesG5 ℝ n] at hb
  · set χ : ℝ := chiHatParam n p (qEff2 n q)
    set y : ℝ := (seriesG5 ℝ n).evalAt χ
    have h := evalAt_implicit_eq_zero_real hdiscT hresT hχ
    rw [add_sub_cancel] at h
    have hbd_nz : betaDenom (K := ℝ) n ≠ 0 := hbd_pos.ne'
    have hresχ : discCoeff n * (1 - χ) * y ^ n - (y - 1) - discCoeff n = 0 := by
      have hmul : betaDenom (K := ℝ) n *
          ((-discCoeff n / betaDenom n) * χ +
            (-(n : ℝ) * discCoeff n / betaDenom n) * (χ * (y - 1)) +
            (discCoeff n / betaDenom n + -(discCoeff n / betaDenom n) * χ) *
              (y ^ n - 1 - (n : ℝ) * (y - 1)) - (y - 1)) = 0 := by
        dsimp only [y] at *; rw [h, mul_zero]
      have hexp :
          betaDenom (K := ℝ) n *
              ((-discCoeff n / betaDenom n) * χ +
                (-(n : ℝ) * discCoeff n / betaDenom n) * (χ * (y - 1)) +
                (discCoeff n / betaDenom n + -(discCoeff n / betaDenom n) * χ) *
                  (y ^ n - 1 - (n : ℝ) * (y - 1)) - (y - 1)) =
            discCoeff n * (1 - χ) * y ^ n - (y - 1) - discCoeff n := by
        have hb : betaDenom (K := ℝ) n = 1 - (n : ℝ) * discCoeff n := betaDenom_def n
        field_simp [hbd_nz]; rw [hb]; ring
      exact hexp.symm.trans hmul
    have hden : ((n - 1 : ℕ) : ℝ) ^ (n - 1) * p ^ n ≠ 0 :=
      mul_ne_zero (pow_ne_zero (n - 1) (Nat.cast_ne_zero.mpr (by omega))) (pow_ne_zero n hp)
    have hqpow := signed_q_pow_div_p_pow_eq_chiHatParam (by omega : 1 ≤ n)
      (Nat.cast_ne_zero.mpr (by omega)) (q := qEff2 n q) hden
    have h1d : 1 - discCoeff (K := ℝ) n ≠ 0 := (one_sub_discCoeff_pos hn).ne'
    have hqmul : (1 - discCoeff (K := ℝ) n) * qEff2 n q = q := by
      rw [qEff2_def, mul_div_cancel₀ _ h1d]
    have heq : (trinomialPoly n p ((1 - discCoeff (K := ℝ) n) * qEff2 n q)).eval
        (-(qEff2 n q / p) * y) = 0 := by
      rw [trinomialPoly_eval]
      have hpow : (-(qEff2 n q / p) * y) ^ n =
          (-1 : ℝ) ^ n * (qEff2 n q) ^ n / p ^ n * y ^ n := by
        rw [mul_pow, neg_eq_neg_one_mul (qEff2 n q / p), mul_pow, div_pow]; ring
      rw [hpow, hqpow]
      have hcancel :
          (qEff2 n q * discCoeff n * (1 - χ)) * y ^ n + p * (-(qEff2 n q / p) * y) +
              (1 - discCoeff (K := ℝ) n) * qEff2 n q =
            qEff2 n q * (discCoeff n * (1 - χ) * y ^ n - (y - 1) - discCoeff n) := by
        field_simp [hp]; ring
      rw [hcancel, hresχ, mul_zero]
    rw [hqmul] at heq
    simpa [rEff2_def, seriesG6_eq_seriesG5] using heq

/-- Symmetries of `rEff2` (`CC26_4.tex:725-727`): when `n` is even, `rEff2` is an odd function of
`p`; when `n` is odd, `rEff2` is an odd function of `q`. -/
theorem rEff2_symmetries (n : ℕ) (p q : ℝ) :
    (Even n → rEff2 n (-p) q = -rEff2 n p q) ∧
      (Odd n → rEff2 n p (-q) = -rEff2 n p q) := by
  constructor
  · intro hn
    rw [rEff2_def, rEff2_def, seriesG6_eq_seriesG5, chiHatParam_even_neg_p hn]
    ring
  · intro hn
    rw [rEff2_def, rEff2_def, seriesG6_eq_seriesG5,
      show qEff2 n (-q) = -qEff2 n q by simp [qEff2_def, neg_div], chiHatParam_odd_neg_q hn]
    ring

/-- Erratum #4 (`CC26_4.tex:658`): the paper's formula `-(1 - (n-1)^(n-1)/n^(n-1))⁻¹ *
((n-1)^(n-1)/n^(n-1))` uses denominator `n^(n-1)` instead of `n^n`, differing from the true
`betaHatCoeff n 1 = -D_n / (1 - n * D_n)` for all `n ≥ 2` (witnessed at `n = 3` by
`-4 / 15 ≠ -4 / 5`). -/
def erratumBetaHat1 {K : Type*} [Field K] (n : ℕ) : K :=
  -(((n - 1 : ℕ) : K) ^ (n - 1) / (n : K) ^ (n - 1)) / betaDenom n

/-- Refutation of Erratum #4 (`CC26_4.tex:658`) for all `n ≥ 2` and explicit `n = 3` witness. -/
theorem erratum_four_betaHat1_disproof :
    betaHatCoeff (K := ℚ) 3 1 = -4 / 15 ∧
      erratumBetaHat1 (K := ℚ) 3 = -4 / 5 ∧
      betaHatCoeff (K := ℚ) 3 1 ≠ erratumBetaHat1 (K := ℚ) 3 ∧
      ∀ n : ℕ, 2 ≤ n → betaHatCoeff (K := ℝ) n 1 ≠ erratumBetaHat1 (K := ℝ) n := by
  have h3_true : betaHatCoeff (K := ℚ) 3 1 = -4 / 15 := by
    rw [betaHatCoeff_one, betaDenom_def, discCoeff_three]
    norm_num
  have h3_err : erratumBetaHat1 (K := ℚ) 3 = -4 / 5 := by
    rw [erratumBetaHat1, betaDenom_def, discCoeff_three]
    norm_num
  refine ⟨h3_true, h3_err, by rw [h3_true, h3_err]; norm_num, fun n hn h ↦ ?_⟩
  rw [betaHatCoeff_one, erratumBetaHat1] at h
  have hbd : betaDenom (K := ℝ) n ≠ 0 := (betaDenom_pos hn).1.ne'
  have heq : -discCoeff (K := ℝ) n = -(((n - 1 : ℕ) : ℝ) ^ (n - 1) / (n : ℝ) ^ (n - 1)) :=
    (div_left_inj₀ hbd).mp h
  have hnd : -discCoeff (K := ℝ) n = -((n : ℝ) * discCoeff (K := ℝ) n) := by
    rw [heq]
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n)
    rw [discCoeff_def, Nat.add_sub_cancel, pow_succ']
    field_simp [hn0]
  have hd_pos : 0 < discCoeff (K := ℝ) n := discCoeff_pos hn
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  nlinarith

end SeriesG5G6

/-! ### Section 4.2: `G₇` / `G₈` (`α̂_k` in `η̂ = etaHatParam n p q`) and Erratum #5 -/

section SeriesG7G8

/-- Recursive coefficients `α̂_k` (repaired from `CC26_4.tex:777,789`) of `G₇` (`n` odd) and
`G₈` (`n` even) in `η̂ = etaHatParam n p q`. -/
noncomputable def alphaHatCoeff {K : Type*} [Field K] (n : ℕ) : ℕ → K
  | 0 => 1
  | 1 => 1 / (n : K)
  | k + 2 =>
    (1 - (n : K) ^ (n - 1) / ((n - 1 : ℕ) : K) ^ (n - 1)) * alphaHatCoeff n (k + 1) +
      (tailPowerCoeff (fun m ↦ if _ : m < k + 2 then alphaHatCoeff n m else 0) n (k + 1) -
        tailPowerCoeff (fun m ↦ if _ : m < k + 2 then alphaHatCoeff n m else 0) n (k + 2)) /
        (n : K)
termination_by k => k

/-- Value of `alphaHatCoeff` at `k = 0`. -/
@[simp] theorem alphaHatCoeff_zero {K : Type*} [Field K] (n : ℕ) :
    alphaHatCoeff (K := K) n 0 = 1 := by
  rw [alphaHatCoeff]

/-- Value of `alphaHatCoeff` at `k = 1` (`CC26_4.tex:777`). -/
@[simp] theorem alphaHatCoeff_one {K : Type*} [Field K] (n : ℕ) :
    alphaHatCoeff (K := K) n 1 = 1 / (n : K) := by
  rw [alphaHatCoeff]

/-- Repaired recurrence relation for `alphaHatCoeff` at `k + 2` (Erratum #5 repair for
`CC26_4.tex:786,789`). -/
theorem alphaHatCoeff_add_two {K : Type*} [Field K] (n k : ℕ) :
    alphaHatCoeff (K := K) n (k + 2) =
      (1 - (n : K) ^ (n - 1) / ((n - 1 : ℕ) : K) ^ (n - 1)) * alphaHatCoeff n (k + 1) +
        (tailPowerCoeff (alphaHatCoeff (K := K) n) n (k + 1) -
          tailPowerCoeff (alphaHatCoeff (K := K) n) n (k + 2)) / (n : K) := by
  rw [alphaHatCoeff]
  have h1 :
      tailPowerCoeff (fun m ↦ if _ : m < k + 2 then alphaHatCoeff (K := K) n m else 0) n (k + 1) =
        tailPowerCoeff (alphaHatCoeff (K := K) n) n (k + 1) :=
    tailPowerCoeff_congr fun m hm ↦ by simp [Nat.lt_trans hm (Nat.lt_succ_self (k + 1))]
  have h2 :
      tailPowerCoeff (fun m ↦ if _ : m < k + 2 then alphaHatCoeff (K := K) n m else 0) n (k + 2) =
        tailPowerCoeff (alphaHatCoeff (K := K) n) n (k + 2) :=
    tailPowerCoeff_congr fun m hm ↦ by simp [hm]
  rw [h1, h2]

/-- Definitional expansion of `alphaHatCoeff`. -/
theorem alphaHatCoeff_def {K : Type*} [Field K] (n k : ℕ) :
    alphaHatCoeff (K := K) n k =
      match k with
      | 0 => 1
      | 1 => 1 / (n : K)
      | m + 2 =>
        (1 - (n : K) ^ (n - 1) / ((n - 1 : ℕ) : K) ^ (n - 1)) * alphaHatCoeff n (m + 1) +
          (tailPowerCoeff (alphaHatCoeff (K := K) n) n (m + 1) -
            tailPowerCoeff (alphaHatCoeff (K := K) n) n (m + 2)) / (n : K) := by
  rcases k with _ | _ | m
  · exact alphaHatCoeff_zero n
  · exact alphaHatCoeff_one n
  · exact alphaHatCoeff_add_two n m

/-- Formal power series `G₇(X) = ∑' k, α̂_k X^k` (`CC26_4.tex:743`, odd-`n` label). -/
noncomputable def seriesG7 (K : Type*) [Field K] (n : ℕ) : K⟦X⟧ :=
  PowerSeries.mk (alphaHatCoeff n)

/-- Formal power series `G₈(X) = ∑' k, α̂_k X^k` (`CC26_4.tex:838`, even-`n` label). -/
noncomputable def seriesG8 (K : Type*) [Field K] (n : ℕ) : K⟦X⟧ :=
  seriesG7 K n

/-- Definitional expansion of `seriesG7`. -/
theorem seriesG7_def (K : Type*) [Field K] (n : ℕ) :
    seriesG7 K n = PowerSeries.mk (alphaHatCoeff n) := by
  rfl

/-- Definitional equality `seriesG8 = seriesG7`. -/
theorem seriesG8_eq_seriesG7 (K : Type*) [Field K] (n : ℕ) :
    seriesG8 K n = seriesG7 K n := by
  rfl

/-- Coefficient of `X^k` in `seriesG7 K n`. -/
@[simp] theorem coeff_seriesG7 {K : Type*} [Field K] (n k : ℕ) :
    PowerSeries.coeff k (seriesG7 K n) = alphaHatCoeff (K := K) n k := by
  rw [seriesG7_def, PowerSeries.coeff_mk]

/-- Constant term of `seriesG7 K n` is `1`. -/
@[simp] theorem constantCoeff_seriesG7 (K : Type*) [Field K] (n : ℕ) :
    PowerSeries.constantCoeff (seriesG7 K n) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_seriesG7, alphaHatCoeff_zero]

/-- Formal `implicitResidual = 0` equation satisfied by `T = seriesG7 K n - 1`. -/
theorem implicitResidual_seriesG7_sub_one (K : Type*) [Field K] (n : ℕ) :
    implicitResidual n (1 / (n : K))
      (1 - (n : K) ^ (n - 1) / ((n - 1 : ℕ) : K) ^ (n - 1)) (-(1 / (n : K))) (1 / (n : K))
      (seriesG7 K n - 1) = 0 := by
  apply implicitResidual_eq_zero_of_coeff_eq
  · simp [PowerSeries.coeff_zero_eq_constantCoeff]
  · simp [PowerSeries.coeff_one]
  · intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [show m + 2 - 1 = m + 1 by omega]
    have hT0 : PowerSeries.constantCoeff (seriesG7 K n - 1) = 0 := by simp
    rw [tailPowerCoeff_one_add hT0, tailPowerCoeff_one_add hT0]
    have hc1 : PowerSeries.coeff (m + 2) (seriesG7 K n - 1) =
        alphaHatCoeff (K := K) n (m + 2) := by
      rw [map_sub, coeff_seriesG7, PowerSeries.coeff_one,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), sub_zero]
    have hc2 : PowerSeries.coeff (m + 1) (seriesG7 K n - 1) =
        alphaHatCoeff (K := K) n (m + 1) := by
      rw [map_sub, coeff_seriesG7, PowerSeries.coeff_one,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), sub_zero]
    have hcongr2 :
        tailPowerCoeff (fun i ↦ if i = 0 then 1 else PowerSeries.coeff i (seriesG7 K n - 1))
            n (m + 2) =
          tailPowerCoeff (alphaHatCoeff (K := K) n) n (m + 2) := by
      refine tailPowerCoeff_congr fun i _ ↦ ?_
      rcases i with _ | i
      · simp
      · simp [PowerSeries.coeff_one]
    have hcongr1 :
        tailPowerCoeff (fun i ↦ if i = 0 then 1 else PowerSeries.coeff i (seriesG7 K n - 1))
            n (m + 1) =
          tailPowerCoeff (alphaHatCoeff (K := K) n) n (m + 1) := by
      refine tailPowerCoeff_congr fun i _ ↦ ?_
      rcases i with _ | i
      · simp
      · simp [PowerSeries.coeff_one]
    rw [hc1, hc2, hcongr2, hcongr1, alphaHatCoeff_add_two]
    ring

/-- Open-disc analyticity and polynomial residual for `seriesG7 ℝ n` (`n ≥ 2`):
`D_n * (η̂ - 1) * y^n - η̂ * (y - 1) + D_n = 0`. -/
theorem seriesG7_onOpenDisc_and_residual {n : ℕ} (hn : 2 ≤ n) :
    ∃ R : ℝ, 0 < R ∧ (seriesG7 ℝ n).OnOpenDisc R ∧
      (PowerSeries.map Complex.ofRealHom (seriesG7 ℝ n)).OnOpenDisc R ∧
      (∀ η : ℝ, |η| < R →
        discCoeff n * (η - 1) * (seriesG7 ℝ n).evalAt η ^ n -
          η * ((seriesG7 ℝ n).evalAt η - 1) + discCoeff n = 0) ∧
      (∀ η : ℂ, ‖η‖ < R →
        discCoeff (K := ℂ) n * (η - 1) *
            (PowerSeries.map Complex.ofRealHom (seriesG7 ℝ n)).evalAt η ^ n -
          η * ((PowerSeries.map Complex.ofRealHom (seriesG7 ℝ n)).evalAt η - 1) +
          discCoeff (K := ℂ) n = 0) := by
  have hT0 : PowerSeries.constantCoeff (seriesG7 ℝ n - 1) = 0 := by simp
  obtain ⟨R, hR, _, h1Td, hCd, hreal, hcx⟩ :=
    exists_pos_radius_evalAt_implicit_eq_zero hT0 (implicitResidual_seriesG7_sub_one ℝ n)
  rw [add_sub_cancel] at h1Td hCd
  refine ⟨R, hR, h1Td, hCd, ?_, ?_⟩
  · intro η hη
    have h := hreal η hη
    rw [add_sub_cancel] at h
    have hn_nz : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hn1_nz : ((n - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpow_nz : ((n - 1 : ℕ) : ℝ) ^ (n - 1) ≠ 0 := pow_ne_zero (n - 1) hn1_nz
    have hmul : (n : ℝ) * discCoeff n *
        ((1 / (n : ℝ)) * η +
          (1 - (n : ℝ) ^ (n - 1) / ((n - 1 : ℕ) : ℝ) ^ (n - 1)) *
            (η * ((seriesG7 ℝ n).evalAt η - 1)) +
          (-(1 / (n : ℝ)) + (1 / (n : ℝ)) * η) *
            ((seriesG7 ℝ n).evalAt η ^ n - 1 - (n : ℝ) * ((seriesG7 ℝ n).evalAt η - 1)) -
          ((seriesG7 ℝ n).evalAt η - 1)) = 0 := by
      rw [h, mul_zero]
    have hexp :
        (n : ℝ) * discCoeff n *
            ((1 / (n : ℝ)) * η +
              (1 - (n : ℝ) ^ (n - 1) / ((n - 1 : ℕ) : ℝ) ^ (n - 1)) *
                (η * ((seriesG7 ℝ n).evalAt η - 1)) +
              (-(1 / (n : ℝ)) + (1 / (n : ℝ)) * η) *
                ((seriesG7 ℝ n).evalAt η ^ n - 1 - (n : ℝ) * ((seriesG7 ℝ n).evalAt η - 1)) -
              ((seriesG7 ℝ n).evalAt η - 1)) =
          discCoeff n * (η - 1) * (seriesG7 ℝ n).evalAt η ^ n -
            η * ((seriesG7 ℝ n).evalAt η - 1) + discCoeff n := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n)
      rw [discCoeff_def, Nat.add_sub_cancel, pow_succ']
      field_simp [hn_nz, hpow_nz]
      ring
    exact hexp.symm.trans hmul
  · intro η hη
    have h := hcx η hη
    rw [add_sub_cancel] at h
    have hn_nz : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hn1_nz : ((n - 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpow_nz : ((n - 1 : ℕ) : ℂ) ^ (n - 1) ≠ 0 := pow_ne_zero (n - 1) hn1_nz
    simp only [Complex.ofReal_one, Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_neg,
      Complex.ofReal_pow, Complex.ofReal_natCast] at h
    have hmul : (n : ℂ) * discCoeff (K := ℂ) n *
        ((1 / (n : ℂ)) * η +
          (1 - (n : ℂ) ^ (n - 1) / ((n - 1 : ℕ) : ℂ) ^ (n - 1)) *
            (η * ((PowerSeries.map Complex.ofRealHom (seriesG7 ℝ n)).evalAt η - 1)) +
          (-(1 / (n : ℂ)) + (1 / (n : ℂ)) * η) *
            ((PowerSeries.map Complex.ofRealHom (seriesG7 ℝ n)).evalAt η ^ n - 1 -
              (n : ℂ) * ((PowerSeries.map Complex.ofRealHom (seriesG7 ℝ n)).evalAt η - 1)) -
          ((PowerSeries.map Complex.ofRealHom (seriesG7 ℝ n)).evalAt η - 1)) = 0 := by
      rw [h, mul_zero]
    have hexp :
        (n : ℂ) * discCoeff (K := ℂ) n *
            ((1 / (n : ℂ)) * η +
              (1 - (n : ℂ) ^ (n - 1) / ((n - 1 : ℕ) : ℂ) ^ (n - 1)) *
                (η * ((PowerSeries.map Complex.ofRealHom (seriesG7 ℝ n)).evalAt η - 1)) +
              (-(1 / (n : ℂ)) + (1 / (n : ℂ)) * η) *
                ((PowerSeries.map Complex.ofRealHom (seriesG7 ℝ n)).evalAt η ^ n - 1 -
                  (n : ℂ) *
                    ((PowerSeries.map Complex.ofRealHom (seriesG7 ℝ n)).evalAt η - 1)) -
              ((PowerSeries.map Complex.ofRealHom (seriesG7 ℝ n)).evalAt η - 1)) =
          discCoeff (K := ℂ) n * (η - 1) *
              (PowerSeries.map Complex.ofRealHom (seriesG7 ℝ n)).evalAt η ^ n -
            η * ((PowerSeries.map Complex.ofRealHom (seriesG7 ℝ n)).evalAt η - 1) +
            discCoeff (K := ℂ) n := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n)
      rw [discCoeff_def, Nat.add_sub_cancel, pow_succ']
      field_simp [hn_nz, hpow_nz]
      ring
    exact hexp.symm.trans hmul

/-- Effective constant-term shift identity (`CC26_4.tex:802-812`):
`1 + D_n / etaHatParam n p q = 1 + D_n - (-1)^n * q^(n - 1) / p^n`. -/
theorem one_add_discCoeff_div_etaHatParam {K : Type*} [Field K] {n : ℕ}
    (hn0 : (n : K) ≠ 0) {p q : K} (hden : ((n - 1 : ℕ) : K) ^ (n - 1) * p ^ n ≠ 0) :
    1 + discCoeff n / etaHatParam n p q =
      1 + discCoeff n - (-1 : K) ^ n * q ^ (n - 1) / p ^ n := by
  have hc1 : ((n - 1 : ℕ) : K) ^ (n - 1) ≠ 0 := left_ne_zero_of_mul hden
  have hpp : p ^ n ≠ 0 := right_ne_zero_of_mul hden
  have hnn : (n : K) ^ n ≠ 0 := pow_ne_zero n hn0
  have hsign : (-1 : K) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  have h1 : (-1 : K) ^ n * (-1 : K) ^ n = 1 := by rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  rw [discCoeff_def, etaHatParam_def, trinomialDiscriminant_def]
  field_simp [hc1, hpp, hnn, hsign]
  calc
    (n : K) ^ n * (-1 : K) ^ n * p ^ n +
        (((n - 1 : ℕ) : K) ^ (n - 1) * (-1 : K) ^ n * p ^ n - (n : K) ^ n * q ^ (n - 1))
      = (-1 : K) ^ n * (p ^ n * ((n : K) ^ n + ((n - 1 : ℕ) : K) ^ (n - 1))) -
          (n : K) ^ n * q ^ (n - 1) * ((-1 : K) ^ n * (-1 : K) ^ n) := by rw [h1]; ring
    _ = (-1 : K) ^ n * (p ^ n * ((n : K) ^ n + ((n - 1 : ℕ) : K) ^ (n - 1)) -
          (n : K) ^ n * (-1 : K) ^ n * q ^ (n - 1)) := by ring

/-- Modified-trinomial root theorem for `G₇`/`G₈` over `ℝ` (`CC26_4.tex:796-799`): on the open
convergence disc, `-(q / p) * G₇(η̂)` solves `r^n + p r + q * (1 + D_n / η̂) = 0`. -/
theorem seriesG7_eval_modified_trinomial_real {n : ℕ} (hn : 2 ≤ n) :
    ∃ R : ℝ, 0 < R ∧ (seriesG7 ℝ n).OnOpenDisc R ∧
      ∀ {p q : ℝ}, p ≠ 0 → trinomialDiscriminant n p q ≠ 0 → |etaHatParam n p q| < R →
        (trinomialPoly n p (q * (1 + discCoeff n / etaHatParam n p q))).eval
          (-(q / p) * (seriesG7 ℝ n).evalAt (etaHatParam n p q)) = 0 := by
  obtain ⟨R, hR, hdisc, _, hres, _⟩ := seriesG7_onOpenDisc_and_residual hn
  refine ⟨R, hR, hdisc, fun {p q} hp hD hη ↦ ?_⟩
  set η : ℝ := etaHatParam n p q
  set y : ℝ := (seriesG7 ℝ n).evalAt η
  have hresη := hres η hη
  have hden : ((n - 1 : ℕ) : ℝ) ^ (n - 1) * p ^ n ≠ 0 := by
    have hn1 : ((n - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact mul_ne_zero (pow_ne_zero (n - 1) hn1) (pow_ne_zero n hp)
  have hη_nz : η ≠ 0 := by
    rw [show η = etaHatParam n p q from rfl, etaHatParam_def]
    exact div_ne_zero (by rw [mul_assoc]; exact mul_ne_zero (pow_ne_zero n (by norm_num)) hden) hD
  have hqpow := signed_q_pow_div_p_pow_eq_etaHatParam (by omega : 1 ≤ n)
    (Nat.cast_ne_zero.mpr (by omega)) (q := q) hden
  have hmul : (-(q / p) * y) ^ n = (-1 : ℝ) ^ n * q ^ n / p ^ n * y ^ n := by
    rw [mul_pow, neg_eq_neg_one_mul (q / p), mul_pow, div_pow]
    ring
  rw [trinomialPoly_eval, hmul, hqpow]
  have hcancel :
      (q * discCoeff n * (1 - 1 / η)) * y ^ n + p * (-(q / p) * y) +
          q * (1 + discCoeff n / η) =
        (q / η) * (discCoeff n * (η - 1) * y ^ n - η * (y - 1) + discCoeff n) := by
    field_simp [hp, hη_nz]
    ring
  rw [hcancel, hresη, mul_zero]

/-- Modified-trinomial root theorem for `G₇`/`G₈` over `ℂ`. -/
theorem seriesG7_eval_modified_trinomial_complex {n : ℕ} (hn : 2 ≤ n) :
    ∃ R : ℝ, 0 < R ∧ (PowerSeries.map Complex.ofRealHom (seriesG7 ℝ n)).OnOpenDisc R ∧
      ∀ {p q : ℂ}, p ≠ 0 → trinomialDiscriminant n p q ≠ 0 → ‖etaHatParam n p q‖ < R →
        (trinomialPoly n p (q * (1 + discCoeff n / etaHatParam n p q))).eval
          (-(q / p) *
            (PowerSeries.map Complex.ofRealHom (seriesG7 ℝ n)).evalAt (etaHatParam n p q))
          = 0 := by
  obtain ⟨R, hR, _, hdisc, _, hres⟩ := seriesG7_onOpenDisc_and_residual hn
  refine ⟨R, hR, hdisc, fun {p q} hp hD hη ↦ ?_⟩
  set η : ℂ := etaHatParam n p q
  set y : ℂ := (PowerSeries.map Complex.ofRealHom (seriesG7 ℝ n)).evalAt η
  have hresη := hres η hη
  have hden : ((n - 1 : ℕ) : ℂ) ^ (n - 1) * p ^ n ≠ 0 := by
    have hn1 : ((n - 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact mul_ne_zero (pow_ne_zero (n - 1) hn1) (pow_ne_zero n hp)
  have hη_nz : η ≠ 0 := by
    rw [show η = etaHatParam n p q from rfl, etaHatParam_def]
    exact div_ne_zero (by rw [mul_assoc]; exact mul_ne_zero (pow_ne_zero n (by norm_num)) hden) hD
  have hqpow := signed_q_pow_div_p_pow_eq_etaHatParam (by omega : 1 ≤ n)
    (Nat.cast_ne_zero.mpr (by omega)) (q := q) hden
  have hmul : (-(q / p) * y) ^ n = (-1 : ℂ) ^ n * q ^ n / p ^ n * y ^ n := by
    rw [mul_pow, neg_eq_neg_one_mul (q / p), mul_pow, div_pow]
    ring
  rw [trinomialPoly_eval, hmul, hqpow]
  have hcancel :
      (q * discCoeff n * (1 - 1 / η)) * y ^ n + p * (-(q / p) * y) +
          q * (1 + discCoeff n / η) =
        (q / η) * (discCoeff n * (η - 1) * y ^ n - η * (y - 1) + discCoeff n) := by
    field_simp [hp, hη_nz]
    ring
  rw [hcancel, hresη, mul_zero]

/-- Auxiliary trinomial polynomial `t^n - (-1)^n p^n (1 + D_n) t + (-1)^n p^n q` determining
`qEff3` in Section 4.2 (`CC26_4.tex:819,854`). -/
noncomputable def qEff3Poly {K : Type*} [Field K] (n : ℕ) (p q : K) : Polynomial K :=
  trinomialPoly n (-((-1 : K) ^ n * p ^ n * (1 + discCoeff n))) ((-1 : K) ^ n * p ^ n * q)

/-- Definitional expansion of `qEff3Poly`. -/
theorem qEff3Poly_def {K : Type*} [Field K] (n : ℕ) (p q : K) :
    qEff3Poly n p q =
      trinomialPoly n (-((-1 : K) ^ n * p ^ n * (1 + discCoeff n))) ((-1 : K) ^ n * p ^ n * q) := by
  rfl

/-- Equivalence between `(qEff3Poly n p q).eval t = 0` and the shifted-constant relation
`q = t * (1 + D_n / η̂(p, t))` (`CC26_4.tex:815-820,854`). -/
theorem qEff3Poly_eval_eq_zero_iff {K : Type*} [Field K] {n : ℕ} (hn : 1 ≤ n)
    (hn0 : (n : K) ≠ 0) {p q t : K} (hden : ((n - 1 : ℕ) : K) ^ (n - 1) * p ^ n ≠ 0)
    (_hD : trinomialDiscriminant n p t ≠ 0) :
    (qEff3Poly n p q).eval t = 0 ↔ q = t * (1 + discCoeff n / etaHatParam n p t) := by
  have hpp : p ^ n ≠ 0 := right_ne_zero_of_mul hden
  have hsign : (-1 : K) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  have h1 : (-1 : K) ^ n * (-1 : K) ^ n = 1 := by rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  have htpow : t ^ n = t * t ^ (n - 1) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [Nat.add_sub_cancel, pow_succ']
  rw [qEff3Poly_def, trinomialPoly_eval, one_add_discCoeff_div_etaHatParam hn0 hden]
  have hdiff :
      t ^ n + -((-1 : K) ^ n * p ^ n * (1 + discCoeff n)) * t + (-1 : K) ^ n * p ^ n * q =
        (-1 : K) ^ n * p ^ n *
          (q - t * (1 + discCoeff n - (-1 : K) ^ n * t ^ (n - 1) / p ^ n)) := by
    rw [htpow]
    field_simp [hpp]
    calc
      t * (t ^ (n - 1) + -((-1 : K) ^ n * p ^ n * (1 + discCoeff n))) +
          (-1 : K) ^ n * p ^ n * q
        = (-1 : K) ^ n * (p ^ n * q - t * (p ^ n * (1 + discCoeff n))) +
            t * t ^ (n - 1) * ((-1 : K) ^ n * (-1 : K) ^ n) := by rw [h1]; ring
      _ = (-1 : K) ^ n *
            (p ^ n * q - t * (p ^ n * (1 + discCoeff n) - t ^ (n - 1) * (-1 : K) ^ n)) := by
          ring
  rw [hdiff, mul_eq_zero, or_iff_right (mul_ne_zero hsign hpp), sub_eq_zero, eq_comm]

/-- For every odd `n ≥ 3`, the auxiliary trinomial `qEff3Poly n p q` admits a real root
`qEff3 : ℝ`. -/
theorem exists_qEff3_of_odd {n : ℕ} (hn3 : 3 ≤ n) (hn : Odd n) (p q : ℝ) :
    ∃ t : ℝ, (qEff3Poly n p q).eval t = 0 := by
  let c : ℝ := -((-1 : ℝ) ^ n * p ^ n * (1 + discCoeff n))
  let d : ℝ := (-1 : ℝ) ^ n * p ^ n * q
  let f : ℝ → ℝ := fun t ↦ t ^ n + c * t + d
  have hf_eq : ∀ t : ℝ, f t = (qEff3Poly n p q).eval t := fun t ↦ by
    rw [qEff3Poly_def, trinomialPoly_eval]
  let M : ℝ := 1 + |c| + |d|
  have hM1 : 1 ≤ M := by
    have : 0 ≤ |c| := abs_nonneg c
    have : 0 ≤ |d| := abs_nonneg d
    dsimp only [M]
    linarith
  have hMp : M ≤ M ^ n := by
    have h1 : M ^ 1 ≤ M ^ n := pow_le_pow_right₀ hM1 (by omega)
    simpa using h1
  have hM2 : M ^ 2 ≤ M ^ n := pow_le_pow_right₀ hM1 (by omega)
  have hM_sq : |c| * M + |d| + 1 ≤ M ^ 2 := by
    have hc : 0 ≤ |c| := abs_nonneg c
    have hd : 0 ≤ |d| := abs_nonneg d
    dsimp only [M]
    nlinarith
  have hMn_ge : |c| * M + |d| + 1 ≤ M ^ n := hM_sq.trans hM2
  have hc_bound : -( |c| * M ) ≤ c * M := by
    have h := neg_abs_le (c * M)
    rw [abs_mul, abs_of_pos (by linarith : 0 < M)] at h
    exact h
  have hc_bound' : c * M ≤ |c| * M := by
    have h := le_abs_self (c * M)
    rw [abs_mul, abs_of_pos (by linarith : 0 < M)] at h
    exact h
  have hd_bound : -|d| ≤ d := neg_abs_le d
  have hd_bound' : d ≤ |d| := le_abs_self d
  have hf_pos : 0 ≤ f M := by
    dsimp only [f]
    linarith
  have hf_neg : f (-M) ≤ 0 := by
    dsimp only [f]
    rw [hn.neg_pow M]
    linarith
  have hcont : Continuous f :=
    ((continuous_pow n).add (continuous_const.mul continuous_id)).add continuous_const
  obtain ⟨t, _, ht⟩ :=
    intermediate_value_Icc (by linarith : -M ≤ M) hcont.continuousOn ⟨hf_neg, hf_pos⟩
  exact ⟨t, (hf_eq t).symm.trans ht⟩

/-- Original-trinomial root theorem for `G₇`/`G₈` over `ℝ` (`eq:reff3`, `CC26_4.tex:826-831`):
whenever `qEff3` satisfies `qEff3Poly n p q` with `trinomialDiscriminant n p qEff3 ≠ 0` and
`|etaHatParam n p qEff3| < R`, `-(qEff3 / p) * G₇(η̂(n, p, qEff3))` solves `x^n + p x + q = 0`. -/
theorem seriesG7_eval_trinomial_of_qEff3_real {n : ℕ} (hn : 2 ≤ n) :
    ∃ R : ℝ, 0 < R ∧ (seriesG7 ℝ n).OnOpenDisc R ∧
      ∀ {p q qEff3 : ℝ}, p ≠ 0 → (qEff3Poly n p q).eval qEff3 = 0 →
        trinomialDiscriminant n p qEff3 ≠ 0 → |etaHatParam n p qEff3| < R →
        (trinomialPoly n p q).eval
          (-(qEff3 / p) * (seriesG7 ℝ n).evalAt (etaHatParam n p qEff3)) = 0 := by
  obtain ⟨R, hR, hdisc, hmod⟩ := seriesG7_eval_modified_trinomial_real hn
  refine ⟨R, hR, hdisc, fun {p q qEff3} hp hpoly hD hη ↦ ?_⟩
  have hden : ((n - 1 : ℕ) : ℝ) ^ (n - 1) * p ^ n ≠ 0 := by
    have hn1 : ((n - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact mul_ne_zero (pow_ne_zero (n - 1) hn1) (pow_ne_zero n hp)
  have hq : q = qEff3 * (1 + discCoeff n / etaHatParam n p qEff3) :=
    (qEff3Poly_eval_eq_zero_iff (by omega) (Nat.cast_ne_zero.mpr (by omega)) hden hD).mp hpoly
  have hev := hmod hp hD hη
  rwa [← hq] at hev

/-- Original-trinomial root theorem for `G₇`/`G₈` over `ℂ`: whenever `qEff3` satisfies
`qEff3Poly n p q` with `trinomialDiscriminant n p qEff3 ≠ 0` and `‖etaHatParam n p qEff3‖ < R`,
`-(qEff3 / p) * G₇(η̂(n, p, qEff3))` solves `x^n + p x + q = 0`. -/
theorem seriesG7_eval_trinomial_of_qEff3_complex {n : ℕ} (hn : 2 ≤ n) :
    ∃ R : ℝ, 0 < R ∧ (PowerSeries.map Complex.ofRealHom (seriesG7 ℝ n)).OnOpenDisc R ∧
      ∀ {p q qEff3 : ℂ}, p ≠ 0 → (qEff3Poly n p q).eval qEff3 = 0 →
        trinomialDiscriminant n p qEff3 ≠ 0 → ‖etaHatParam n p qEff3‖ < R →
        (trinomialPoly n p q).eval
          (-(qEff3 / p) *
            (PowerSeries.map Complex.ofRealHom (seriesG7 ℝ n)).evalAt (etaHatParam n p qEff3))
          = 0 := by
  obtain ⟨R, hR, hdisc, hmod⟩ := seriesG7_eval_modified_trinomial_complex hn
  refine ⟨R, hR, hdisc, fun {p q qEff3} hp hpoly hD hη ↦ ?_⟩
  have hden : ((n - 1 : ℕ) : ℂ) ^ (n - 1) * p ^ n ≠ 0 := by
    have hn1 : ((n - 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact mul_ne_zero (pow_ne_zero (n - 1) hn1) (pow_ne_zero n hp)
  have hq : q = qEff3 * (1 + discCoeff n / etaHatParam n p qEff3) :=
    (qEff3Poly_eval_eq_zero_iff (by omega) (Nat.cast_ne_zero.mpr (by omega)) hden hD).mp hpoly
  have hev := hmod hp hD hη
  rwa [← hq] at hev

/-- Symmetries of `qEff3Poly` and the `G₇`/`G₈` root (`CC26_4.tex:857-859`): when `n` is even,
`qEff3` is invariant under `p ↦ -p` and the root negates; when `n` is odd, `qEff3 ↦ -qEff3` under
`q ↦ -q` and the root negates. -/
theorem seriesG7_qEff3_symmetries (n : ℕ) (p q qEff3 : ℝ) :
    (Even n →
      (qEff3Poly n (-p) q).eval qEff3 = (qEff3Poly n p q).eval qEff3 ∧
      -(qEff3 / (-p)) * (seriesG8 ℝ n).evalAt (etaHatParam n (-p) qEff3) =
        -(-(qEff3 / p) * (seriesG8 ℝ n).evalAt (etaHatParam n p qEff3))) ∧
    (Odd n →
      (qEff3Poly n p (-q)).eval (-qEff3) = -(qEff3Poly n p q).eval qEff3 ∧
      -((-qEff3) / p) * (seriesG7 ℝ n).evalAt (etaHatParam n p (-qEff3)) =
        -(-(qEff3 / p) * (seriesG7 ℝ n).evalAt (etaHatParam n p qEff3))) := by
  constructor
  · intro hn
    refine ⟨?_, ?_⟩
    · rw [qEff3Poly_def, trinomialPoly_eval, qEff3Poly_def, trinomialPoly_eval, hn.neg_pow p]
    · rw [seriesG8_eq_seriesG7, etaHatParam_even_neg_p hn]
      ring
  · intro hn
    refine ⟨?_, ?_⟩
    · rw [qEff3Poly_def, trinomialPoly_eval, qEff3Poly_def, trinomialPoly_eval, hn.neg_pow qEff3]
      ring
    · rw [etaHatParam_odd_neg_q hn]
      ring

/-- Erratum #5 (`CC26_4.tex:786,789`): the paper's recurrence adds `+ M̂_k` instead of `- M̂_k`,
giving `-11 / 36` instead of the true `-19 / 36` at `n = 3, k = 2`. -/
noncomputable def erratumAlphaHat {K : Type*} [Field K] (n : ℕ) : ℕ → K
  | 0 => 1
  | 1 => 1 / (n : K)
  | k + 2 =>
    (1 - (n : K) ^ (n - 1) / ((n - 1 : ℕ) : K) ^ (n - 1)) * erratumAlphaHat n (k + 1) +
      (tailPowerCoeff (fun m ↦ if _ : m < k + 2 then erratumAlphaHat n m else 0) n (k + 1) +
        tailPowerCoeff (fun m ↦ if _ : m < k + 2 then erratumAlphaHat n m else 0) n (k + 2)) /
        (n : K)
termination_by k => k

private lemma tailPowerCoeff_alphaHat_two {K : Type*} [Field K] (n : ℕ) :
    tailPowerCoeff (alphaHatCoeff (K := K) n) n 2 =
      ((n.choose 2 : K)) * (1 / (n : K)) ^ 2 := by
  rw [tailPowerCoeff_of_two_le _ _ (le_refl 2), truncPoly_def, Finset.sum_range_succ,
    Finset.sum_range_one, alphaHatCoeff_zero, alphaHatCoeff_one]
  have h01 :
      Polynomial.C (1 : K) * Polynomial.X ^ 0 + Polynomial.C (1 / (n : K)) * Polynomial.X ^ 1 =
        1 + Polynomial.C (1 / (n : K)) * Polynomial.X := by
    simp
  rw [h01, add_comm 1 _, add_pow]
  have hsum_coeff :
      (∑ m ∈ Finset.range (n + 1),
          (Polynomial.C (1 / (n : K)) * Polynomial.X) ^ m * (1 : Polynomial K) ^ (n - m) *
            (n.choose m : Polynomial K)).coeff 2 =
        ∑ m ∈ Finset.range (n + 1),
          ((Polynomial.C (1 / (n : K)) * Polynomial.X) ^ m *
            (n.choose m : Polynomial K)).coeff 2 := by
    rw [← Polynomial.lcoeff_apply, map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp [Polynomial.lcoeff_apply]
  rw [hsum_coeff]
  have hterm :
      ∀ m ∈ Finset.range (n + 1),
        ((Polynomial.C (1 / (n : K)) * Polynomial.X) ^ m *
            (n.choose m : Polynomial K)).coeff 2 =
          if 2 = m then ((n.choose 2 : K)) * (1 / (n : K)) ^ 2 else 0 := by
    intro m _
    rw [mul_pow, ← Polynomial.C_pow, ← Polynomial.C_eq_natCast, mul_right_comm, ← map_mul,
      Polynomial.coeff_C_mul_X_pow]
    split_ifs with hm
    · subst hm; ring
    · rfl
  rw [Finset.sum_congr rfl hterm]
  rcases lt_or_ge n 2 with hn2 | hn2
  · have hch : n.choose 2 = 0 := Nat.choose_eq_zero_of_lt hn2
    rw [Finset.sum_eq_zero (fun m hm ↦ by
      rw [Finset.mem_range] at hm
      exact ite_eq_right_iff.mpr fun h ↦ by omega)]
    simp [hch]
  · rw [Finset.sum_eq_single 2]
    · simp
    · intro m _ hm2
      exact ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hm2)
    · intro hmem
      exact absurd (Finset.mem_range.mpr (by omega)) hmem

private lemma alphaHatCoeff_two_sub_erratum {K : Type*} [Field K] {n : ℕ} :
    alphaHatCoeff (K := K) n 2 - erratumAlphaHat (K := K) n 2 =
      -(2 / (n : K)) * (((n.choose 2 : ℕ) : K) * (1 / (n : K)) ^ 2) := by
  rw [alphaHatCoeff_add_two, erratumAlphaHat]
  have hcongr1 :
      tailPowerCoeff (fun m ↦ if _ : m < 2 then erratumAlphaHat (K := K) n m else 0) n 1 =
        0 := tailPowerCoeff_one _ _
  have hcongr2 :
      tailPowerCoeff (fun m ↦ if _ : m < 2 then erratumAlphaHat (K := K) n m else 0) n 2 =
        tailPowerCoeff (alphaHatCoeff (K := K) n) n 2 := by
    refine tailPowerCoeff_congr fun m hm ↦ ?_
    rw [show (if h : m < 2 then erratumAlphaHat (K := K) n m else 0) =
        erratumAlphaHat (K := K) n m from by split_ifs; rfl]
    rcases m with _ | m
    · rw [alphaHatCoeff_zero, erratumAlphaHat]
    · have hm0 : m = 0 := by omega
      subst hm0
      rw [alphaHatCoeff_one, erratumAlphaHat]
  have he1 : erratumAlphaHat (K := K) n 1 = alphaHatCoeff (K := K) n 1 := by
    rw [erratumAlphaHat, alphaHatCoeff_one]
  rw [tailPowerCoeff_one, hcongr1, hcongr2, he1, tailPowerCoeff_alphaHat_two]
  ring

/-- Refutation of Erratum #5 (`CC26_4.tex:786,789`): for `n = 3, k = 2`, the true `alphaHatCoeff`
equals `-19 / 36` whereas the paper's `+ M̂_k` formula gives `-11 / 36`, and for every `n ≥ 2`
over `ℝ` the two values differ at `k = 2`. -/
theorem erratum_five_alphaHat2_disproof :
    alphaHatCoeff (K := ℚ) 3 0 = 1 ∧
      alphaHatCoeff (K := ℚ) 3 1 = 1 / 3 ∧
      alphaHatCoeff (K := ℚ) 3 2 = -19 / 36 ∧
      erratumAlphaHat (K := ℚ) 3 2 = -11 / 36 ∧
      alphaHatCoeff (K := ℚ) 3 2 ≠ erratumAlphaHat (K := ℚ) 3 2 ∧
      ∀ n : ℕ, 2 ≤ n → alphaHatCoeff (K := ℝ) n 2 ≠ erratumAlphaHat (K := ℝ) n 2 := by
  have hQ : alphaHatCoeff (K := ℚ) 3 2 - erratumAlphaHat (K := ℚ) 3 2 = -2 / 9 := by
    rw [alphaHatCoeff_two_sub_erratum (K := ℚ)]
    norm_num [Nat.choose]
  have ha32 : alphaHatCoeff (K := ℚ) 3 2 = -19 / 36 := by
    rw [alphaHatCoeff_add_two, alphaHatCoeff_one, tailPowerCoeff_one, tailPowerCoeff_alphaHat_two]
    norm_num [Nat.choose]
  have he32 : erratumAlphaHat (K := ℚ) 3 2 = -11 / 36 := by linarith
  refine ⟨alphaHatCoeff_zero 3, alphaHatCoeff_one 3, ha32, he32,
    by rw [ha32, he32]; norm_num, fun n hn h ↦ ?_⟩
  have hdiff := alphaHatCoeff_two_sub_erratum (K := ℝ) (n := n)
  rw [h, sub_self] at hdiff
  have hpos_ch : 0 < ((n.choose 2 : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_pos hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hneg : -(2 / (n : ℝ)) * (((n.choose 2 : ℕ) : ℝ) * (1 / (n : ℝ)) ^ 2) < 0 := by
    have h1 : 0 < (2 / (n : ℝ)) * (((n.choose 2 : ℕ) : ℝ) * (1 / (n : ℝ)) ^ 2) := by positivity
    linarith
  linarith

end SeriesG7G8

end Papers.arxiv_2606_23750
