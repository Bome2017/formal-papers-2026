
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael T. M. Emmerich, "The Prime
   Clockwork: A Dynamic Representation of Modular and Multiplicative Arithmetic",
   arXiv:2609.03896, https://arxiv.org/abs/2609.03896v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Papers.arxiv_2609_03896.BasicClockwork

/-!
# Complex-Exponential Picture of the Seconds Counters

This module formalizes Appendix B (`app:complex`, "Complex-exponential picture of the seconds
counters") of Michael T. M. Emmerich, *The Prime Clockwork: A Dynamic Representation of Modular
and Multiplicative Arithmetic* (`arXiv:2609.03896v1`).

## Main declarations

- `unitClock`, `unitClock_eq_one_iff`: the continuous unit clock `z_1(τ) = exp(2π i τ)`, which
  crosses `1` precisely at integer times `τ ∈ ℤ` (`eq:unit-clock`).
- `complexPrimeClock`, `complexPrimeClock_eq_radius_iff`: the continuous prime clock
  `z_p(τ) = p exp(2π i τ / p)`, satisfying `z_p(n) = p ↔ p ∣ n` at integers `n`
  (`eq:complex-clock`).
- `continuous_prime_discovery_iff`: continuous event-detection characterization of primes
  `n > 1` (`eq:continuous-prime-event`).
- `hasDerivAt_complexPrimeClock`, `norm_deriv_complexPrimeClock`: derivative
  `z'_p(τ) = 2π i exp(2π i τ / p)` and uniform tangential speed `‖z'_p(τ)‖ = 2π` (L1184-1188).
- `liftedClockCurve`, `liftedClockCurve_on_cone`, `liftedClockCurve_at_prime`: the lifted cone
  curve `Γ_n(h) = h exp(2π i n / h)` lying on `x^2 + y^2 = h^2` with prime-height sections
  `Γ_n(p) = z_p(n)` (`fig:complex-clockwork`, L1396-1399).

## Source correspondence

- Equations `(38)`–`(40)`: `eq:unit-clock`, `eq:complex-clock`, `eq:continuous-prime-event`.
- Figure `fig:complex-clockwork` (`prime_clockwork_arxiv_v33__4_.tex:1192-1408`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_03896

/-- The distinguished continuous unit clock `z_1(τ) = exp(2π i τ)` (`eq:unit-clock`). -/
noncomputable def unitClock (τ : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * τ)

theorem unitClock_def (τ : ℝ) : unitClock τ = Complex.exp (2 * Real.pi * Complex.I * τ) :=
  rfl

/-- The unit clock crosses its positive real reference point `1` if and only if `τ ∈ ℤ`
(L1162). -/
theorem unitClock_eq_one_iff (τ : ℝ) : unitClock τ = 1 ↔ ∃ n : ℤ, τ = n := by
  rw [unitClock_def, Complex.exp_eq_one_iff]
  have hpi : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by
    simp [Real.pi_ne_zero]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have hmul : (2 : ℂ) * Real.pi * Complex.I * τ = (2 : ℂ) * Real.pi * Complex.I * n := by
      calc
        (2 : ℂ) * Real.pi * Complex.I * τ = n * ((2 : ℂ) * Real.pi * Complex.I) := hn
        _ = (2 : ℂ) * Real.pi * Complex.I * n := mul_comm _ _
    have hcomplex : (τ : ℂ) = (n : ℂ) := mul_left_cancel₀ hpi hmul
    exact Complex.ofReal_injective hcomplex
  · rintro ⟨n, rfl⟩
    refine ⟨n, ?_⟩
    push_cast
    ring

@[simp]
theorem unitClock_intCast (n : ℤ) : unitClock n = 1 :=
  (unitClock_eq_one_iff n).mpr ⟨n, rfl⟩

@[simp]
theorem unitClock_natCast (n : ℕ) : unitClock n = 1 :=
  unitClock_intCast n

/-- Continuous complex-exponential embedding `z_p(τ) = p exp(2π i τ / p)` of the `p`-seconds
counter (`eq:complex-clock`). -/
noncomputable def complexPrimeClock (p : ℕ) (τ : ℝ) : ℂ :=
  (p : ℂ) * Complex.exp (2 * Real.pi * Complex.I * τ / p)

theorem complexPrimeClock_def (p : ℕ) (τ : ℝ) :
    complexPrimeClock p τ = (p : ℂ) * Complex.exp (2 * Real.pi * Complex.I * τ / p) :=
  rfl

/-- At an integer time `n`, `z_p(n) = p` if and only if `p ∣ n` (L1170-1172). -/
theorem complexPrimeClock_eq_radius_iff {p : ℕ} (hp : 0 < p) (n : ℤ) :
    complexPrimeClock p n = p ↔ (p : ℤ) ∣ n := by
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have hpi : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by
    simp [Real.pi_ne_zero]
  rw [complexPrimeClock_def]
  calc
    (p : ℂ) * Complex.exp (2 * Real.pi * Complex.I * n / p) = (p : ℂ)
      ↔ Complex.exp (2 * Real.pi * Complex.I * n / p) = 1 := by
          conv_lhs => rhs; rw [← mul_one (p : ℂ)]
          exact mul_right_inj' hp_ne
    _ ↔ ∃ k : ℤ, 2 * Real.pi * Complex.I * n / p = k * (2 * Real.pi * Complex.I) :=
          Complex.exp_eq_one_iff
    _ ↔ ∃ k : ℤ, (n : ℂ) = (p : ℂ) * (k : ℂ) := by
          constructor
          · rintro ⟨k, hk⟩
            refine ⟨k, ?_⟩
            have h1 : (2 : ℂ) * Real.pi * Complex.I * n =
                (2 : ℂ) * Real.pi * Complex.I * ((p : ℂ) * k) := by
              rw [div_eq_iff hp_ne] at hk
              calc
                (2 : ℂ) * Real.pi * Complex.I * n = k * ((2 : ℂ) * Real.pi * Complex.I) * p := hk
                _ = (2 : ℂ) * Real.pi * Complex.I * ((p : ℂ) * k) := by ring
            exact mul_left_cancel₀ hpi h1
          · rintro ⟨k, hk⟩
            refine ⟨k, ?_⟩
            rw [div_eq_iff hp_ne, hk]
            ring
    _ ↔ ∃ k : ℤ, n = p * k := by
          constructor
          · rintro ⟨k, hk⟩
            exact ⟨k, by exact_mod_cast hk⟩
          · rintro ⟨k, hk⟩
            exact ⟨k, by exact_mod_cast hk⟩
    _ ↔ (p : ℤ) ∣ n := Iff.rfl

/-- Equation `(40)` (`eq:continuous-prime-event`): for `n > 1`, `n` is prime if and only if
`z_1(n) = 1` and `z_p(n) ≠ p` for every prime `p < n`. -/
theorem continuous_prime_discovery_iff {n : ℕ} (hn : 1 < n) :
    n.Prime ↔
      unitClock n = 1 ∧ ∀ p : ℕ, p < n → p.Prime → complexPrimeClock p n ≠ p := by
  constructor
  · intro hn_prime
    refine ⟨unitClock_natCast n, fun p hplt hp_prime heq ↦ ?_⟩
    rw [← Int.cast_natCast] at heq
    rw [complexPrimeClock_eq_radius_iff hp_prime.pos (n : ℤ)] at heq
    have hdvd : p ∣ n := Int.ofNat_dvd.mp heq
    rcases hn_prime.eq_one_or_self_of_dvd p hdvd with rfl | rfl
    · exact hp_prime.ne_one rfl
    · omega
  · rintro ⟨_, hno_align⟩
    by_contra hcomp
    obtain ⟨p, hp_prime, hplt, hdvd⟩ := smaller_prime_factor hn hcomp
    apply hno_align p hplt hp_prime
    rw [← Int.cast_natCast, complexPrimeClock_eq_radius_iff hp_prime.pos (n : ℤ)]
    exact Int.ofNat_dvd.mpr hdvd

/-- Derivative `z'_p(τ) = 2π i exp(2π i τ / p)` of the continuous `p`-clock (L1185-1186). -/
theorem hasDerivAt_complexPrimeClock {p : ℕ} (hp : 0 < p) (τ : ℝ) :
    HasDerivAt (complexPrimeClock p)
      (2 * Real.pi * Complex.I * Complex.exp (2 * Real.pi * Complex.I * τ / p)) τ := by
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have hinner : HasDerivAt (fun t : ℝ ↦ (2 * Real.pi * Complex.I * (t : ℂ)) / (p : ℂ))
      ((2 * Real.pi * Complex.I) / (p : ℂ)) τ := by
    have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 τ := Complex.ofRealCLM.hasFDerivAt.hasDerivAt
    have h2 := h1.const_mul (2 * Real.pi * Complex.I)
    have h3 := h2.div_const (p : ℂ)
    simpa only [mul_one] using h3
  have hexp := hinner.cexp
  have hmul := hexp.const_mul (p : ℂ)
  have hval : (p : ℂ) * (Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ) / (p : ℂ)) *
      ((2 * Real.pi * Complex.I) / (p : ℂ))) =
      2 * Real.pi * Complex.I * Complex.exp (2 * Real.pi * Complex.I * τ / p) := by
    field_simp [hp_ne]
  rwa [hval] at hmul

/-- Uniform tangential speed `‖z'_p(τ)‖ = 2π` independent of the prime period `p` (L1186). -/
theorem norm_deriv_complexPrimeClock {p : ℕ} (hp : 0 < p) (τ : ℝ) :
    ‖deriv (complexPrimeClock p) τ‖ = 2 * Real.pi := by
  rw [(hasDerivAt_complexPrimeClock hp τ).deriv, norm_mul, norm_mul, norm_mul,
    Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
    Complex.norm_I, mul_one]
  have hexp_norm : ‖Complex.exp (2 * Real.pi * Complex.I * τ / p)‖ = 1 := by
    have harg : (2 : ℂ) * Real.pi * Complex.I * (τ : ℂ) / (p : ℂ) =
        ((2 * Real.pi * τ / (p : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [harg]
    exact Complex.norm_exp_ofReal_mul_I _
  rw [hexp_norm, mul_one]

/-- Lifted cone curve `Γ_n(h) = h exp(2π i n / h)` (`fig:complex-clockwork`, L1396). -/
noncomputable def liftedClockCurve (n : ℤ) (h : ℝ) : ℂ :=
  (h : ℂ) * Complex.exp (2 * Real.pi * Complex.I * n / h)

/-- The lifted point `(Re Γ_n(h), Im Γ_n(h), h)` lies on the cone `x^2 + y^2 = h^2`
(`fig:complex-clockwork`, L1397-1398). -/
theorem liftedClockCurve_on_cone (n : ℤ) (h : ℝ) :
    (liftedClockCurve n h).re ^ 2 + (liftedClockCurve n h).im ^ 2 = h ^ 2 := by
  have hnormSq : Complex.normSq (liftedClockCurve n h) =
      (liftedClockCurve n h).re ^ 2 + (liftedClockCurve n h).im ^ 2 := by
    rw [Complex.normSq_apply, sq, sq]
  rw [← hnormSq, liftedClockCurve, map_mul, Complex.normSq_ofReal]
  have hexp1 : Complex.normSq (Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) / (h : ℂ))) = 1 := by
    have harg : (2 : ℂ) * Real.pi * Complex.I * (n : ℂ) / (h : ℂ) =
        ((2 * Real.pi * (n : ℝ) / h : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [harg, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I, one_pow]
  rw [hexp1, mul_one, sq]

/-- At prime height `h = p`, the lifted curve restricts to `Γ_n(p) = z_p(n)` (L1399). -/
theorem liftedClockCurve_at_prime (n : ℤ) (p : ℕ) :
    liftedClockCurve n p = complexPrimeClock p n := by
  simp [liftedClockCurve, complexPrimeClock]

end Papers.arxiv_2609_03896
