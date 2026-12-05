module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bui Phuoc Minh, Songpon Sriwongsa, "Quantum
   fractional revival on zero-divisor graphs over $\mathbb{Z}_n$", arXiv:2605.00518,
   https://arxiv.org/abs/2605.00518. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_00518.QuadraticSupportPeriodicity
public import Papers.arxiv_2605_00518.QuotientEigenvalueExclusion

import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
# Non-Factorization into Quadratics and Quadratic-Root Exclusion for `C(Υ_{p^2 q})`

Formalizes Lemma 5.19 (`\label{no-quadratic-factor-p2q}`, `main.tex` lines 1131–1413) and its
quadratic-root-pair exclusion corollary for `p2qQuotientIntPoly p q` from
*Quantum fractional revival on zero-divisor graphs over $\mathbb{Z}_n$* (`arXiv:2605.00518v1`)
under standard Lean axioms:

1. `not_exists_quadratic_mul_quadratic_p2qQuotientIntPoly`: for distinct primes `p, q`,
   `p2qQuotientIntPoly p q` does not factor as a product of two quadratic polynomials in `ℤ[X]`.
2. `not_exists_quadratic_mul_quadratic_p2qQuotientIntPoly_rat` and
   `not_exists_quadratic_mul_quadratic_charpoly_upsilonSymQuotMatrix_prime_sq_mul_prime`:
   non-existence of a quadratic factorization over `ℚ[X]` for `p2qQuotientIntPoly p q` and for
   `(upsilonSymQuotMatrix (p ^ 2 * q)).charpoly`.
3. `not_exists_quadratic_roots_p2qQuotientIntPoly`:
   `(p2qQuotientIntPoly p q).map (Int.castRingHom ℝ)` cannot have two distinct real roots of the
   form `(a + b₁ √Δ) / 2` and `(a + b₂ √Δ) / 2` with `a, b₁, b₂ : ℤ` and squarefree `Δ : ℕ`
   (`0 < Δ`).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2605.00518v1`):
* Lines 1131–1413 (`\label{no-quadratic-factor-p2q}`):
  `not_exists_quadratic_mul_quadratic_p2qQuotientIntPoly`,
  `not_exists_quadratic_mul_quadratic_charpoly_upsilonSymQuotMatrix_prime_sq_mul_prime`.
-/

@[expose] public section

open scoped Polynomial

namespace Papers.arxiv_2605_00518

/-! ### 1. Monicity and Quadratic Coefficient System -/

section QuadraticCoefficients

private lemma p2qQuotientIntPoly_monic (p q : ℤ) : (p2qQuotientIntPoly p q).Monic := by
  rw [p2qQuotientIntPoly_def]; monicity!

private lemma p2qQuotientIntPoly_natDegree (p q : ℤ) : (p2qQuotientIntPoly p q).natDegree = 4 := by
  rw [p2qQuotientIntPoly_def]; compute_degree!

private lemma eq_X_sq_add_of_monic_natDegree_two {f : ℤ[X]}
    (hm : f.Monic) (hd : f.natDegree = 2) :
    f = Polynomial.X ^ 2 + Polynomial.C (f.coeff 1) * Polynomial.X +
      Polynomial.C (f.coeff 0) := by
  have hc2 : f.coeff 2 = 1 := by rw [← hd]; exact hm.leadingCoeff
  ext n
  rcases n with _ | _ | _ | n
  all_goals
    try rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < n + 3)]
    simp only [hc2, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul,
      Polynomial.coeff_X, Polynomial.coeff_C]
    norm_num

private lemma exists_monic_quad_factor_coeffs {p q : ℤ}
    (hfac : ∃ (f g : ℤ[X]), f.natDegree = 2 ∧ g.natDegree = 2 ∧
      p2qQuotientIntPoly p q = f * g) :
    ∃ (a b c d : ℤ),
      a + c = -(p - 2) ∧
      a * c + b + d = -2 * p * (p - 1) * (q - 1) ∧
      a * d + b * c = p * (p - 1) * (p - 2) * (q - 1) ∧
      b * d = p * (p - 1) ^ 3 * (q - 1) ^ 2 := by
  obtain ⟨f, g, hf, hg, hfg⟩ := hfac
  have hlc : f.leadingCoeff * g.leadingCoeff = 1 := by
    rw [← Polynomial.leadingCoeff_mul, ← hfg]; exact (p2qQuotientIntPoly_monic p q).leadingCoeff
  obtain ⟨f₁, g₁, hf₁_mon, hg₁_mon, hf₁_deg, hg₁_deg, hfg₁⟩ :
      ∃ (f₁ g₁ : ℤ[X]), f₁.Monic ∧ g₁.Monic ∧ f₁.natDegree = 2 ∧ g₁.natDegree = 2 ∧
        p2qQuotientIntPoly p q = f₁ * g₁ := by
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hlc with ⟨hfl, hgl⟩ | ⟨hfl, hgl⟩
    · exact ⟨f, g, hfl, hgl, hf, hg, hfg⟩
    · refine ⟨-f, -g, ?_, ?_, by simpa using hf, by simpa using hg, by simp [hfg]⟩
      · rw [Polynomial.Monic, Polynomial.leadingCoeff_neg, hfl]; ring
      · rw [Polynomial.Monic, Polynomial.leadingCoeff_neg, hgl]; ring
  let a := f₁.coeff 1; let b := f₁.coeff 0; let c := g₁.coeff 1; let d := g₁.coeff 0
  have hexp : f₁ * g₁ = Polynomial.X ^ 4 + Polynomial.C (a + c) * Polynomial.X ^ 3 +
      Polynomial.C (a * c + b + d) * Polynomial.X ^ 2 +
      Polynomial.C (a * d + b * c) * Polynomial.X + Polynomial.C (b * d) := by
    rw [eq_X_sq_add_of_monic_natDegree_two hf₁_mon hf₁_deg,
      eq_X_sq_add_of_monic_natDegree_two hg₁_mon hg₁_deg]
    simp only [map_add, map_mul]; ring
  rw [hexp] at hfg₁
  refine ⟨a, b, c, d, ?_, ?_, ?_, ?_⟩
  · have hc := congrArg (fun r : ℤ[X] ↦ r.coeff 3) hfg₁; rw [p2qQuotientIntPoly_def] at hc
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C] at hc
    norm_num at hc; linarith
  · have hc := congrArg (fun r : ℤ[X] ↦ r.coeff 2) hfg₁; rw [p2qQuotientIntPoly_def] at hc
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C] at hc
    norm_num at hc; linarith
  · have hc := congrArg (fun r : ℤ[X] ↦ r.coeff 1) hfg₁; rw [p2qQuotientIntPoly_def] at hc
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C] at hc
    norm_num at hc; linarith
  · have hc := congrArg (fun r : ℤ[X] ↦ r.coeff 0) hfg₁; rw [p2qQuotientIntPoly_def] at hc
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C] at hc
    norm_num at hc; linarith

end QuadraticCoefficients

/-! ### 2. Modulo-`p` Reduction and Exclusion of `p = 2` -/

section ModPAndPrimeTwo

private lemma prime_dvd_coeffs_and_sub_one {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    {a b c d : ℤ}
    (h1 : a + c = -((p : ℤ) - 2))
    (h2 : a * c + b + d = -2 * (p : ℤ) * ((p : ℤ) - 1) * ((q : ℤ) - 1))
    (h3 : a * d + b * c = (p : ℤ) * ((p : ℤ) - 1) * ((p : ℤ) - 2) * ((q : ℤ) - 1))
    (h4 : b * d = (p : ℤ) * ((p : ℤ) - 1) ^ 3 * ((q : ℤ) - 1) ^ 2) :
    (p : ℤ) ∣ b ∧ (p : ℤ) ∣ d ∧ p ∣ q - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  let φ : ℤ →+* ZMod p := Int.castRingHom (ZMod p)
  have hp0 : φ (p : ℤ) = 0 := by simp [φ]
  have hm1 : φ a + φ c = 2 := by
    have h := congrArg φ h1; simp only [map_add, map_neg, map_sub, hp0, map_ofNat] at h
    linear_combination h
  have hm2 : φ a * φ c + φ b + φ d = 0 := by
    have h := congrArg φ h2; simp only [map_add, map_mul, map_neg, hp0, map_ofNat] at h
    linear_combination h
  have hm3 : φ a * φ d + φ b * φ c = 0 := by
    have h := congrArg φ h3; simp only [map_add, map_mul, hp0, zero_mul] at h; exact h
  have hm4 : φ b * φ d = 0 := by
    have h := congrArg φ h4; simp only [map_mul, hp0, zero_mul] at h; exact h
  have hbd_zero : φ b = 0 ∧ φ d = 0 := by
    rcases mul_eq_zero.mp hm4 with hb | hd
    · refine ⟨hb, ?_⟩
      rw [hb, zero_mul, add_zero] at hm3
      rcases mul_eq_zero.mp hm3 with ha | hd
      · have hc2 : φ c = 2 := by linear_combination hm1 - ha
        linear_combination hm2 - φ c * ha - hb
      · exact hd
    · refine ⟨?_, hd⟩
      rw [hd, mul_zero, zero_add] at hm3
      rcases mul_eq_zero.mp hm3 with hb | hc
      · exact hb
      · have ha2 : φ a = 2 := by linear_combination hm1 - hc
        linear_combination hm2 - φ a * hc - hd
  have hpb : (p : ℤ) ∣ b := (ZMod.intCast_zmod_eq_zero_iff_dvd b p).mp hbd_zero.1
  have hpd : (p : ℤ) ∣ d := (ZMod.intCast_zmod_eq_zero_iff_dvd d p).mp hbd_zero.2
  refine ⟨hpb, hpd, ?_⟩
  obtain ⟨u, rfl⟩ := hpb; obtain ⟨v, rfl⟩ := hpd
  have hdvd_int : (p : ℤ) ∣ ((p : ℤ) - 1) ^ 3 * ((q : ℤ) - 1) ^ 2 :=
    ⟨u * v, mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.ne_zero) (by linear_combination -h4)⟩
  have hdvd_nat : p ∣ (p - 1) ^ 3 * (q - 1) ^ 2 := by
    rw [← Int.ofNat_dvd, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
      Nat.cast_sub hp.one_lt.le, Nat.cast_sub hq.one_lt.le, Nat.cast_one]
    exact hdvd_int
  rcases hp.dvd_mul.mp hdvd_nat with hp1 | hq1
  · exact absurd (hp.dvd_of_dvd_pow hp1) (Nat.not_dvd_of_pos_of_lt
      (Nat.sub_pos_of_lt hp.one_lt) (Nat.sub_lt hp.pos Nat.one_pos))
  · exact hp.dvd_of_dvd_pow hq1

private lemma not_quad_coeffs_of_prime_eq_two {q : ℕ} (hq : q.Prime) (hpq : 2 ≠ q)
    {a b c d : ℤ}
    (h1 : a + c = 0) (h2 : a * c + b + d = -4 * ((q : ℤ) - 1))
    (h3 : a * d + b * c = 0) (h4 : b * d = 2 * ((q : ℤ) - 1) ^ 2) : False := by
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  have hq1_pos : (0 : ℤ) < (q : ℤ) - 1 := by omega
  have hc : c = -a := by linarith
  subst hc
  by_cases ha : a = 0
  · subst ha
    have hbd_sum : b + d = -4 * ((q : ℤ) - 1) := by linarith
    have hsq : (2 * ((q : ℤ) - 1)) ^ 2 * (2 : ℕ) = (b - d) ^ 2 := by
      have hid : (b - d) ^ 2 = (b + d) ^ 2 - 4 * (b * d) := by ring
      rw [hid, hbd_sum, h4]; norm_num; ring
    have hne : b - d ≠ 0 := fun h0 ↦ by rw [h0] at hsq; nlinarith
    have := one_eq_squarefree_of_sq_mul_eq_sq hne Nat.prime_two.squarefree hsq; omega
  · have hd : d = b := by
      have hfactor : a * (d - b) = 0 := by linear_combination h3
      linarith [(mul_eq_zero.mp hfactor).resolve_left ha]
    rw [hd] at h4
    have hsq : ((q : ℤ) - 1) ^ 2 * (2 : ℕ) = b ^ 2 := by rw [Nat.cast_ofNat]; linear_combination -h4
    have hb_ne : b ≠ 0 := fun h0 ↦ by rw [h0] at hsq; nlinarith
    have := one_eq_squarefree_of_sq_mul_eq_sq hb_ne Nat.prime_two.squarefree hsq; omega

end ModPAndPrimeTwo

/-! ### 3. Reduction to the Cubic Diophantine Equation (`p ≥ 3`) -/

section CubicReduction

private lemma cubic_y_of_quad_coeffs {p q a b c d : ℤ}
    (h1 : a + c = -(p - 2))
    (h2 : a * c + b + d = -2 * p * (p - 1) * (q - 1))
    (h3 : a * d + b * c = p * (p - 1) * (p - 2) * (q - 1))
    (h4 : b * d = p * (p - 1) ^ 3 * (q - 1) ^ 2) :
    let M := (p - 1) * (q - 1); let N := p - 2; let y := a * (a + N)
    y ^ 3 = p * M * (y - M) * (N ^ 2 + 4 * y) := by
  intro M N y; let K := p * M
  have hbd_sum : b + d = y - 2 * K := by dsimp [y, K, M, N]; linear_combination h2 - a * h1
  have hb_rel : (2 * a + N) * (b + K) = a ^ 2 * (a + N) := by
    dsimp [K, M, N]; linear_combination a * h2 - h3 - (a ^ 2 - b) * h1
  have hd_rel : (2 * a + N) * (d + K) = a * (a + N) ^ 2 := by
    have hsum : (2 * a + N) * (b + K) + (2 * a + N) * (d + K) =
        (2 * a + N) * (b + d + 2 * K) := by ring
    rw [hb_rel, hbd_sum] at hsum; dsimp [y] at hsum; linear_combination hsum
  have hprod_lhs : ((2 * a + N) * (b + K)) * ((2 * a + N) * (d + K)) =
      (N ^ 2 + 4 * y) * (p * M * (y - M)) := by
    have hsq : (2 * a + N) ^ 2 = N ^ 2 + 4 * y := by dsimp [y]; ring
    have hbdK : (b + K) * (d + K) = p * M * (y - M) := by
      have hexp : (b + K) * (d + K) = b * d + K * (b + d) + K ^ 2 := by ring
      rw [hexp, hbd_sum]; dsimp [K, M, y]; linear_combination h4
    calc ((2 * a + N) * (b + K)) * ((2 * a + N) * (d + K))
        = (2 * a + N) ^ 2 * ((b + K) * (d + K)) := by ring
      _ = (N ^ 2 + 4 * y) * (p * M * (y - M)) := by rw [hsq, hbdK]
  rw [hb_rel, hd_rel] at hprod_lhs
  have hy3 : (a ^ 2 * (a + N)) * (a * (a + N) ^ 2) = y ^ 3 := by dsimp [y]; ring
  linarith

private lemma exists_cubic_z_of_quad_coeffs {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hp3 : 3 ≤ p)
    {a b c d : ℤ}
    (h1 : a + c = -((p : ℤ) - 2))
    (h2 : a * c + b + d = -2 * (p : ℤ) * ((p : ℤ) - 1) * ((q : ℤ) - 1))
    (h3 : a * d + b * c = (p : ℤ) * ((p : ℤ) - 1) * ((p : ℤ) - 2) * ((q : ℤ) - 1))
    (h4 : b * d = (p : ℤ) * ((p : ℤ) - 1) ^ 3 * ((q : ℤ) - 1) ^ 2)
    (hpq_dvd : p ∣ q - 1) :
    ∃ (A z : ℤ), 0 < A ∧ z ^ 3 = A * (z - A) * (((p : ℤ) - 2) ^ 2 + 4 * (p : ℤ) * z) := by
  have hy_eq := cubic_y_of_quad_coeffs h1 h2 h3 h4; dsimp only at hy_eq
  set M : ℤ := ((p : ℤ) - 1) * ((q : ℤ) - 1); set N : ℤ := (p : ℤ) - 2; set y : ℤ := a * (a + N)
  obtain ⟨z, hz⟩ := (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow
    (⟨M * (y - M) * (N ^ 2 + 4 * y), by linarith⟩ : (p : ℤ) ∣ y ^ 3)
  obtain ⟨r, hr⟩ := hpq_dvd
  have hr_pos : 0 < r := by have := hq.two_le; rcases Nat.eq_zero_or_pos r with rfl | h <;> omega
  let A : ℤ := ((p - 1) * r : ℕ)
  have hA_pos : 0 < A := Nat.cast_pos.mpr (Nat.mul_pos (by omega) hr_pos)
  have hM_eq : M = (p : ℤ) * A := by
    have hq1 : (q : ℤ) - 1 = (p : ℤ) * (r : ℤ) := by
      have hq_cast : ((q - 1 : ℕ) : ℤ) = ((p * r : ℕ) : ℤ) := congrArg Nat.cast hr
      rw [Nat.cast_sub hq.one_lt.le, Nat.cast_one, Nat.cast_mul] at hq_cast; exact hq_cast
    dsimp [M, A]; rw [hq1]; push_cast [Nat.cast_sub (by omega : 1 ≤ p)]; ring
  refine ⟨A, z, hA_pos, mul_left_cancel₀ (pow_ne_zero 3 (Nat.cast_ne_zero.mpr hp.ne_zero)) ?_⟩
  calc (p : ℤ) ^ 3 * z ^ 3 = y ^ 3 := by rw [hz]; ring
    _ = (p : ℤ) * M * (y - M) * (N ^ 2 + 4 * y) := hy_eq
    _ = (p : ℤ) ^ 3 * (A * (z - A) * (N ^ 2 + 4 * (p : ℤ) * z)) := by rw [hz, hM_eq]; ring

end CubicReduction

/-! ### 4. Diophantine Contradiction on `z^3 = A (z - A) ((p - 2)^2 + 4 p z)` -/

section DiophantineContradiction

private lemma no_neg_z_solution_subcase_eq {n l u : ℕ} (hn : 1 ≤ n) (hl : 1 ≤ l) (hu : 1 ≤ u)
    (heq : (n : ℤ) * (4 * (u : ℤ) * (l : ℤ) + (l : ℤ)) * (l : ℤ) ^ 2 = ((u : ℤ) + 2) ^ 2) :
    ¬ Nat.Prime (4 * n * l * (4 * u * l + l) * (l + (4 * u * l + l)) + 4 + u) := by
  let L : ℤ := (n : ℤ) * (l : ℤ) ^ 3
  have hL_pos : 1 ≤ L := by dsimp [L]; exact_mod_cast Nat.mul_pos hn (pow_pos hl 3)
  let Z : ℤ := (u : ℤ) - 2 * (L - 1)
  have hZ_sq : (8 * L - 7) ^ 2 - (4 * Z) ^ 2 = 49 := by
    have hL_eq : L * (4 * (u : ℤ) + 1) = ((u : ℤ) + 2) ^ 2 := by dsimp [L]; linear_combination heq
    dsimp [Z]; linear_combination 16 * hL_eq
  let x : ℤ := 8 * L - 7 - 4 * Z; let y : ℤ := 8 * L - 7 + 4 * Z
  have hxy : x * y = 49 := by dsimp [x, y]; linear_combination hZ_sq
  have hsum_pos : 0 < x + y := by
    have : x + y = 16 * L - 14 := by dsimp [x, y]; ring
    linarith only [this, hL_pos]
  have hx_pos : 0 < x := by
    by_contra hx0; have hy_pos : 0 < y := by linarith only [hx0, hsum_pos]
    nlinarith only [hx0, hy_pos, hxy]
  have hy_pos : 0 < y := by by_contra hy0; nlinarith only [hy0, hx_pos, hxy]
  have hx_le49 : x ≤ 49 := by nlinarith only [hx_pos, hy_pos, hxy]
  have hL4 : L = 4 := by
    have hx_dvd : x.natAbs ∣ 7 ^ 2 := by
      simpa using Int.natAbs_dvd_natAbs.mpr ⟨y, hxy.symm⟩
    rw [Nat.dvd_prime_pow (by decide : Nat.Prime 7)] at hx_dvd
    obtain ⟨k, hk2, hxk⟩ := hx_dvd
    have hx_eq : x = (x.natAbs : ℤ) := (Int.natAbs_of_nonneg hx_pos.le).symm
    interval_cases k <;> norm_num at hxk <;> rw [hxk] at hx_eq <;> norm_num at hx_eq <;>
      rw [hx_eq] at hxy <;> norm_num at hxy <;> omega
  have hl1 : l = 1 := by
    have hnl3 : n * l ^ 3 = 4 := by dsimp [L] at hL4; exact_mod_cast hL4
    have hl_le : l ^ 3 ≤ 4 := le_trans (Nat.le_mul_of_pos_left _ hn) hnl3.le
    have hl_lt2 : l < 2 := by
      by_contra hge2; have := Nat.pow_le_pow_left (by omega : 2 ≤ l) 3; omega
    omega
  subst hl1
  have hn4 : n = 4 := by
    have hn_z : (n : ℤ) = 4 := by dsimp [L] at hL4; simpa using hL4
    exact_mod_cast hn_z
  subst hn4
  have hu12 : u = 12 := by
    have heq' : 4 * (4 * (u : ℤ) + 1) = ((u : ℤ) + 2) ^ 2 := by simpa using heq
    have hfac : (u : ℤ) * ((u : ℤ) - 12) = 0 := by linear_combination -heq'
    rcases mul_eq_zero.mp hfac with h0 | h12 <;> omega
  subst hu12
  intro hp39; have := hp39.eq_one_or_self_of_dvd 2 ⟨19608, by norm_num⟩; omega

private lemma no_neg_z_solution {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) {A z : ℤ}
    (hA : 0 < A) (hz : z < 0)
    (heq : z ^ 3 = A * (z - A) * (((p : ℤ) - 2) ^ 2 + 4 * (p : ℤ) * z)) : False := by
  let z' : ℕ := (-z).natAbs; let A₀ : ℕ := A.natAbs
  have hz'_pos : 0 < z' := Int.natAbs_pos.mpr (by omega)
  have hz'_cast : (z' : ℤ) = -z := Int.natAbs_of_nonneg (by omega)
  have hA₀_cast : (A₀ : ℤ) = A := Int.natAbs_of_nonneg (by omega)
  let d : ℕ := Nat.gcd z' A₀
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left A₀ hz'_pos
  let k : ℕ := z' / d; let l : ℕ := A₀ / d
  have hkd : k * d = z' := Nat.div_mul_cancel (Nat.gcd_dvd_left z' A₀)
  have hld : l * d = A₀ := Nat.div_mul_cancel (Nat.gcd_dvd_right z' A₀)
  have hcop : Nat.Coprime k l := Nat.coprime_div_gcd_div_gcd hd_pos
  have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_mul] at hkd; omega
  have hl_pos : 1 ≤ l := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_mul] at hld; omega
  have hz_eq : z = -((k : ℤ) * (d : ℤ)) := by
    have : (z' : ℤ) = (k : ℤ) * (d : ℤ) := by exact_mod_cast hkd.symm
    linarith only [hz'_cast, this]
  have hA_eq : A = (l : ℤ) * (d : ℤ) := by rw [← hA₀_cast]; exact_mod_cast hld.symm
  let R_int : ℤ := ((p : ℤ) - 2) ^ 2 - 4 * (p : ℤ) * ((k : ℤ) * (d : ℤ))
  have hdk3 : (d : ℤ) * (k : ℤ) ^ 3 = (l : ℤ) * ((l : ℤ) + (k : ℤ)) * R_int := by
    apply mul_left_cancel₀ (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hd_pos.ne'))
    have h1 : z ^ 3 = -((d : ℤ) ^ 2 * ((d : ℤ) * (k : ℤ) ^ 3)) := by rw [hz_eq]; ring
    have h2 : A * (z - A) * (((p : ℤ) - 2) ^ 2 + 4 * (p : ℤ) * z) =
        -((d : ℤ) ^ 2 * ((l : ℤ) * ((l : ℤ) + (k : ℤ)) * R_int)) := by
      dsimp [R_int]; rw [hz_eq, hA_eq]; ring
    linarith only [heq, h1, h2]
  have hR_pos : 0 < R_int := by
    have h1 : (0 : ℤ) < (d : ℤ) * (k : ℤ) ^ 3 := by positivity
    have h2 : (0 : ℤ) < (l : ℤ) * ((l : ℤ) + (k : ℤ)) := by positivity
    rw [hdk3] at h1; nlinarith only [h1, h2]
  let R : ℕ := R_int.natAbs; have hR_cast : (R : ℤ) = R_int := Int.natAbs_of_nonneg hR_pos.le
  have hnat_eq : d * k ^ 3 = l * (l + k) * R :=
    Nat.cast_injective (R := ℤ) (by push_cast [hR_cast]; exact hdk3)
  have hcop_lk : Nat.Coprime (k ^ 3) (l * (l + k)) := by
    have hcop_add : k.Coprime (l + k) := by rw [add_comm]; exact Nat.coprime_self_add_right.mpr hcop
    exact (hcop.mul_right hcop_add).pow_left 3
  obtain ⟨n, hn_eq⟩ : l * (l + k) ∣ d := hcop_lk.symm.dvd_of_dvd_mul_right ⟨R, hnat_eq⟩
  have hn_pos : 1 ≤ n := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hn_eq; omega
  have hnk3_R : n * k ^ 3 = R := Nat.mul_left_cancel (n := l * (l + k))
    (Nat.mul_pos hl_pos (by omega)) (by
      calc l * (l + k) * (n * k ^ 3) = l * (l + k) * n * k ^ 3 := by ring
        _ = d * k ^ 3 := by rw [← hn_eq]
        _ = l * (l + k) * R := hnat_eq)
  let Z' : ℕ := 4 * n * l * k * (l + k)
  have hZ'_ge8 : 8 ≤ Z' := by
    dsimp [Z']
    have h1 : 1 ≤ n * l * k := Nat.mul_pos (Nat.mul_pos hn_pos hl_pos) hk_pos
    have h2 : 2 ≤ l + k := by omega
    nlinarith only [h1, h2]
  have hp_rel : (n : ℤ) * (k : ℤ) ^ 3 - 4 = (p : ℤ) * ((p : ℤ) - ((Z' : ℤ) + 4)) := by
    have hd_val : (d : ℤ) = (l : ℤ) * ((l : ℤ) + (k : ℤ)) * (n : ℤ) := by exact_mod_cast hn_eq
    have hnk3_val : (n : ℤ) * (k : ℤ) ^ 3 = R_int := by rw [← hR_cast]; exact_mod_cast hnk3_R
    dsimp [Z', R_int] at hnk3_val ⊢; rw [hd_val] at hnk3_val
    linear_combination hnk3_val
  have hnk3_gt4 : 4 < n * k ^ 3 := by
    by_contra hle4
    have hZ'_z : (8 : ℤ) ≤ (Z' : ℤ) := by exact_mod_cast hZ'_ge8
    have hp_z : (3 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp3
    have hp0 : (0 : ℤ) ≤ (p : ℤ) := by linarith only [hp_z]
    rcases lt_or_eq_of_le (not_lt.mp hle4) with hlt4 | heq4
    · have hnk3_z : (n : ℤ) * (k : ℤ) ^ 3 ≤ 3 := by exact_mod_cast (by omega : n * k ^ 3 ≤ 3)
      have hnk3_ge1 : (1 : ℤ) ≤ (n : ℤ) * (k : ℤ) ^ 3 := by
        exact_mod_cast Nat.mul_pos hn_pos (pow_pos hk_pos 3)
      have hnk3_nonneg : (0 : ℤ) ≤ (n : ℤ) * (k : ℤ) ^ 3 := by linarith only [hnk3_ge1]
      have hprod : (p : ℤ) * ((Z' : ℤ) + 4 - (p : ℤ)) = 4 - (n : ℤ) * (k : ℤ) ^ 3 := by
        have hid : (p : ℤ) * ((p : ℤ) - ((Z' : ℤ) + 4)) +
            (p : ℤ) * ((Z' : ℤ) + 4 - (p : ℤ)) = 0 := by ring
        linarith only [hp_rel, hid]
      have hdiff_ge1 : (1 : ℤ) ≤ (Z' : ℤ) + 4 - (p : ℤ) := by
        by_contra hle0; nlinarith only [hle0, hp0, hp_z, hprod, hnk3_z]
      have hp_eq3 : p = 3 := by
        have hmul : (p : ℤ) * 1 ≤ (p : ℤ) * ((Z' : ℤ) + 4 - (p : ℤ)) :=
          mul_le_mul_of_nonneg_left hdiff_ge1 hp0
        rw [mul_one] at hmul
        have : (p : ℤ) ≤ 3 := by linarith only [hmul, hprod, hnk3_ge1]
        omega
      subst hp_eq3; norm_num at hprod; linarith only [hprod, hZ'_z, hnk3_nonneg]
    · have hval_z : (n : ℤ) * (k : ℤ) ^ 3 = 4 := by exact_mod_cast heq4
      rw [hval_z] at hp_rel
      have hp_eq : p = Z' + 4 := by
        have h0 : (p : ℤ) - ((Z' : ℤ) + 4) = 0 :=
          (mul_eq_zero.mp (by linarith only [hp_rel])).resolve_left
            (Nat.cast_ne_zero.mpr hp.ne_zero)
        exact_mod_cast (sub_eq_zero.mp h0)
      dsimp [Z'] at hp_eq
      have h2dvd : 2 ∣ p := ⟨2 * n * l * k * (l + k) + 2, by linarith only [hp_eq]⟩
      have := (Nat.Prime.dvd_iff_eq hp (by decide)).mp h2dvd; omega
  have hp_gt : Z' + 4 < p := by
    have hnk3_z : (4 : ℤ) < (n : ℤ) * (k : ℤ) ^ 3 := by exact_mod_cast hnk3_gt4
    have hp_pos_z : (0 : ℤ) < (p : ℤ) := Nat.cast_pos.mpr hp.pos
    have hdiff : (0 : ℤ) < (p : ℤ) - ((Z' : ℤ) + 4) := by nlinarith only [hp_rel, hnk3_z, hp_pos_z]
    exact_mod_cast sub_pos.mp hdiff
  let u : ℕ := p - (Z' + 4)
  have hu_pos : 1 ≤ u := by omega
  have hp_decomp : p = Z' + 4 + u := by omega
  have hu_eq : (n : ℤ) * (k : ℤ) *
      ((k : ℤ) ^ 2 - 4 * (u : ℤ) * (l : ℤ) * ((l : ℤ) + (k : ℤ))) = ((u : ℤ) + 2) ^ 2 := by
    have hp_z : (p : ℤ) = 4 * (n : ℤ) * (l : ℤ) * (k : ℤ) * ((l : ℤ) + (k : ℤ)) + 4 + (u : ℤ) := by
      dsimp [Z'] at hp_decomp; exact_mod_cast hp_decomp
    have hZ'_z : (Z' : ℤ) = 4 * (n : ℤ) * (l : ℤ) * (k : ℤ) * ((l : ℤ) + (k : ℤ)) := by
      dsimp [Z']
    have hrel' : (n : ℤ) * (k : ℤ) ^ 3 - 4 =
        (4 * (n : ℤ) * (l : ℤ) * (k : ℤ) * ((l : ℤ) + (k : ℤ)) + 4 + (u : ℤ)) *
          ((4 * (n : ℤ) * (l : ℤ) * (k : ℤ) * ((l : ℤ) + (k : ℤ)) + 4 + (u : ℤ)) -
            (4 * (n : ℤ) * (l : ℤ) * (k : ℤ) * ((l : ℤ) + (k : ℤ)) + 4)) := by
      simpa only [hp_z, hZ'_z] using hp_rel
    linear_combination hrel'
  have hk_gt : 4 * u * l < k := by
    by_contra hkle
    have hkle_z : (k : ℤ) ≤ 4 * (u : ℤ) * (l : ℤ) := by exact_mod_cast (not_lt.mp hkle)
    have hk_pos_z : (0 : ℤ) < (k : ℤ) := Nat.cast_pos.mpr hk_pos
    have hu_pos_z : (0 : ℤ) < (u : ℤ) := Nat.cast_pos.mpr hu_pos
    have hl_pos_z : (0 : ℤ) < (l : ℤ) := Nat.cast_pos.mpr hl_pos
    have hneg : (k : ℤ) ^ 2 - 4 * (u : ℤ) * (l : ℤ) * ((l : ℤ) + (k : ℤ)) < 0 := by
      nlinarith only [hkle_z, hk_pos_z, hu_pos_z, hl_pos_z]
    have hnk_pos : (0 : ℤ) < (n : ℤ) * (k : ℤ) := by positivity
    have hrhs_pos : (0 : ℤ) < ((u : ℤ) + 2) ^ 2 := by positivity
    nlinarith only [hu_eq, hneg, hnk_pos, hrhs_pos]
  let w : ℕ := k - 4 * u * l
  have hw_pos : 1 ≤ w := by omega
  have hk_decomp : k = 4 * u * l + w := by omega
  have hw_eq : (n : ℤ) * (4 * (u : ℤ) * (l : ℤ) + (w : ℤ)) *
      ((w : ℤ) ^ 2 + 4 * (u : ℤ) * (l : ℤ) * ((w : ℤ) - (l : ℤ))) = ((u : ℤ) + 2) ^ 2 := by
    have hk_z : (k : ℤ) = 4 * (u : ℤ) * (l : ℤ) + (w : ℤ) := by exact_mod_cast hk_decomp
    rw [hk_z] at hu_eq; linear_combination hu_eq
  have hn_z : (1 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn_pos
  have hl_z : (1 : ℤ) ≤ (l : ℤ) := by exact_mod_cast hl_pos
  have hu_z : (1 : ℤ) ≤ (u : ℤ) := by exact_mod_cast hu_pos
  have hw_z : (1 : ℤ) ≤ (w : ℤ) := by exact_mod_cast hw_pos
  rcases lt_trichotomy w l with hlt | heqw | hgt
  · have hnk_pos : (0 : ℤ) < (n : ℤ) * (4 * (u : ℤ) * (l : ℤ) + (w : ℤ)) := by positivity
    have hrhs_pos : (0 : ℤ) < ((u : ℤ) + 2) ^ 2 := by positivity
    have hpos_fac : (1 : ℤ) ≤ (w : ℤ) ^ 2 + 4 * (u : ℤ) * (l : ℤ) * ((w : ℤ) - (l : ℤ)) := by
      have : (0 : ℤ) < (w : ℤ) ^ 2 + 4 * (u : ℤ) * (l : ℤ) * ((w : ℤ) - (l : ℤ)) := by
        nlinarith only [hw_eq, hnk_pos, hrhs_pos]
      linarith only [this]
    have h4ul_lt_w2 : 4 * u * l < w ^ 2 := by
      have hlw1 : (1 : ℤ) ≤ (l : ℤ) - (w : ℤ) := by omega
      have h4ul_nonneg : (0 : ℤ) ≤ 4 * (u : ℤ) * (l : ℤ) := by positivity
      exact_mod_cast (by nlinarith only [hpos_fac, hlw1, h4ul_nonneg] :
        4 * (u : ℤ) * (l : ℤ) < (w : ℤ) ^ 2)
    have h4u_lt_l : 4 * u < l := by
      have hw2_lt : w ^ 2 < l ^ 2 := Nat.pow_lt_pow_left hlt (by decide)
      exact Nat.lt_of_mul_lt_mul_right
        (by linarith [show l ^ 2 = l * l by ring] : 4 * u * l < l * l)
    have hl_ge : 4 * (u : ℤ) + 1 ≤ (l : ℤ) := by exact_mod_cast h4u_lt_l
    have h4ul_ge : 16 * (u : ℤ) ^ 2 + 4 * (u : ℤ) ≤ 4 * (u : ℤ) * (l : ℤ) := by
      nlinarith only [hu_z, hl_ge]
    set A₁ : ℤ := 4 * (u : ℤ) * (l : ℤ) + (w : ℤ)
    set B₁ : ℤ := (w : ℤ) ^ 2 + 4 * (u : ℤ) * (l : ℤ) * ((w : ℤ) - (l : ℤ))
    have hA₁ : 4 * (u : ℤ) * (l : ℤ) + 1 ≤ A₁ := by dsimp [A₁]; linarith only [hw_z]
    have hA₁_nonneg : (0 : ℤ) ≤ A₁ := by dsimp [A₁]; positivity
    have hB₁_nonneg : (0 : ℤ) ≤ B₁ := by linarith only [hpos_fac]
    have hle1 : A₁ * B₁ ≤ ((u : ℤ) + 2) ^ 2 := by nlinarith only [hw_eq, hpos_fac, hn_z]
    have hge1 : 4 * (u : ℤ) * (l : ℤ) + 1 ≤ A₁ * B₁ := by
      nlinarith only [hA₁, hpos_fac, hA₁_nonneg, hB₁_nonneg]
    nlinarith only [hle1, hge1, h4ul_ge, hu_z]
  · rw [heqw] at hw_eq hk_decomp
    have heq_w : (n : ℤ) * (4 * (u : ℤ) * (l : ℤ) + (l : ℤ)) * (l : ℤ) ^ 2 = ((u : ℤ) + 2) ^ 2 := by
      linear_combination hw_eq
    have hp_val : p = 4 * n * l * (4 * u * l + l) * (l + (4 * u * l + l)) + 4 + u := by
      dsimp [Z'] at hp_decomp; rw [hp_decomp, hk_decomp]
    rw [hp_val] at hp; exact no_neg_z_solution_subcase_eq hn_pos hl_pos hu_pos heq_w hp
  · have hwl_z : (1 : ℤ) ≤ (w : ℤ) - (l : ℤ) := by omega
    have hw_ge2 : (2 : ℤ) ≤ (w : ℤ) := by omega
    have hexp : ((u : ℤ) + 2) ^ 2 -
        (n : ℤ) * (4 * (u : ℤ) * (l : ℤ) + (w : ℤ)) *
          ((w : ℤ) ^ 2 + 4 * (u : ℤ) * (l : ℤ) * ((w : ℤ) - (l : ℤ))) =
        -((u : ℤ) ^ 2 * (16 * (n : ℤ) * (l : ℤ) ^ 2 * ((w : ℤ) - (l : ℤ)) - 1) +
          (u : ℤ) * (4 * (n : ℤ) * (l : ℤ) * (w : ℤ) * (2 * (w : ℤ) - (l : ℤ)) - 4) +
          ((n : ℤ) * (w : ℤ) ^ 3 - 4)) := by ring
    have hl2 : (1 : ℤ) ≤ (l : ℤ) ^ 2 := by nlinarith only [hl_z]
    have hnl : (1 : ℤ) ≤ (n : ℤ) * (l : ℤ) := by nlinarith only [hn_z, hl_z]
    have hnl2 : (1 : ℤ) ≤ (n : ℤ) * (l : ℤ) ^ 2 := by nlinarith only [hn_z, hl2]
    have hnlw : (2 : ℤ) ≤ (n : ℤ) * (l : ℤ) * (w : ℤ) := by nlinarith only [hnl, hw_ge2]
    have h2wl : (3 : ℤ) ≤ 2 * (w : ℤ) - (l : ℤ) := by linarith only [hw_ge2, hwl_z]
    have hw3 : (8 : ℤ) ≤ (w : ℤ) ^ 3 := by
      have hw2 : (4 : ℤ) ≤ (w : ℤ) ^ 2 := by nlinarith only [hw_ge2]
      nlinarith only [hw_ge2, hw2]
    have hc2 : 1 ≤ 16 * (n : ℤ) * (l : ℤ) ^ 2 * ((w : ℤ) - (l : ℤ)) - 1 := by
      nlinarith only [hnl2, hwl_z]
    have hc1 : 1 ≤ 4 * (n : ℤ) * (l : ℤ) * (w : ℤ) * (2 * (w : ℤ) - (l : ℤ)) - 4 := by
      nlinarith only [hnlw, h2wl]
    have hc0 : 1 ≤ (n : ℤ) * (w : ℤ) ^ 3 - 4 := by nlinarith only [hn_z, hw3]
    nlinarith only [hw_eq, hexp, hu_z, hc2, hc1, hc0]

private lemma no_pos_z_solution {p : ℕ} (hp3 : 3 ≤ p) {A z : ℤ}
    (hA : 0 < A) (hz : 0 < z)
    (heq : z ^ 3 = A * (z - A) * (((p : ℤ) - 2) ^ 2 + 4 * (p : ℤ) * z)) :
    False := by
  let z₀ : ℕ := z.natAbs; let A₀ : ℕ := A.natAbs
  have hz₀_pos : 0 < z₀ := Int.natAbs_pos.mpr (by omega)
  have hz₀_cast : (z₀ : ℤ) = z := Int.natAbs_of_nonneg (by omega)
  have hA₀_cast : (A₀ : ℤ) = A := Int.natAbs_of_nonneg (by omega)
  let d : ℕ := Nat.gcd z₀ A₀
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left A₀ hz₀_pos
  let k : ℕ := z₀ / d; let l : ℕ := A₀ / d
  have hkd : k * d = z₀ := Nat.div_mul_cancel (Nat.gcd_dvd_left z₀ A₀)
  have hld : l * d = A₀ := Nat.div_mul_cancel (Nat.gcd_dvd_right z₀ A₀)
  have hcop : Nat.Coprime k l := Nat.coprime_div_gcd_div_gcd hd_pos
  have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_mul] at hkd; omega
  have hl_pos : 1 ≤ l := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_mul] at hld; omega
  have hz_eq : z = (k : ℤ) * (d : ℤ) := by rw [← hz₀_cast]; exact_mod_cast hkd.symm
  have hA_eq : A = (l : ℤ) * (d : ℤ) := by rw [← hA₀_cast]; exact_mod_cast hld.symm
  let R_int : ℤ := ((p : ℤ) - 2) ^ 2 + 4 * (p : ℤ) * ((k : ℤ) * (d : ℤ))
  have hdk3 : (d : ℤ) * (k : ℤ) ^ 3 = (l : ℤ) * ((k : ℤ) - (l : ℤ)) * R_int := by
    apply mul_left_cancel₀ (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hd_pos.ne'))
    have h1 : z ^ 3 = (d : ℤ) ^ 2 * ((d : ℤ) * (k : ℤ) ^ 3) := by rw [hz_eq]; ring
    have h2 : A * (z - A) * (((p : ℤ) - 2) ^ 2 + 4 * (p : ℤ) * z) =
        (d : ℤ) ^ 2 * ((l : ℤ) * ((k : ℤ) - (l : ℤ)) * R_int) := by
      dsimp [R_int]; rw [hz_eq, hA_eq]; ring
    linarith only [heq, h1, h2]
  have hR_pos : 0 < R_int := by dsimp [R_int]; positivity
  have hl_lt_k : l < k := by
    have h1 : (0 : ℤ) < (l : ℤ) * (((k : ℤ) - (l : ℤ)) * R_int) := by
      have : (0 : ℤ) < (d : ℤ) * (k : ℤ) ^ 3 := by positivity
      linarith only [this, hdk3]
    have hl_z : (0 : ℤ) < (l : ℤ) := Nat.cast_pos.mpr hl_pos
    have hkl_pos : (0 : ℤ) < (k : ℤ) - (l : ℤ) :=
      pos_of_mul_pos_left (pos_of_mul_pos_right h1 hl_z.le) hR_pos.le
    exact_mod_cast sub_pos.mp hkl_pos
  let Δ : ℕ := k - l
  have hΔ_pos : 1 ≤ Δ := by omega
  have hk_decomp : k = l + Δ := by omega
  let R : ℕ := R_int.natAbs
  have hR_cast : (R : ℤ) = R_int := Int.natAbs_of_nonneg hR_pos.le
  have hnat_eq : d * k ^ 3 = l * Δ * R := by
    have hΔ_cast : (Δ : ℤ) = (k : ℤ) - (l : ℤ) := Nat.cast_sub hl_lt_k.le
    exact Nat.cast_injective (R := ℤ) (by push_cast [hR_cast, hΔ_cast]; exact hdk3)
  have hcop_lΔ : Nat.Coprime (k ^ 3) (l * Δ) := by
    have h1 : l.Coprime (l + Δ) := by simpa [hk_decomp] using hcop.symm
    have hcop_Δ : k.Coprime Δ := by
      rw [hk_decomp]; exact Nat.coprime_add_self_left.mpr (Nat.coprime_self_add_right.mp h1)
    exact (hcop.mul_right hcop_Δ).pow_left 3
  obtain ⟨n, hn_eq⟩ : l * Δ ∣ d := hcop_lΔ.symm.dvd_of_dvd_mul_right ⟨R, hnat_eq⟩
  have hn_pos : 1 ≤ n := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hn_eq; omega
  have hnk3_R : n * k ^ 3 = R := Nat.mul_left_cancel (Nat.mul_pos hl_pos hΔ_pos) (by
    calc l * Δ * (n * k ^ 3) = l * Δ * n * k ^ 3 := by ring
      _ = d * k ^ 3 := by rw [← hn_eq]
      _ = l * Δ * R := hnat_eq)
  let a : ℕ := max l Δ; let b : ℕ := min l Δ
  have hab_sum : a + b = k := by dsimp [a, b]; omega
  have hab_mul : a * b = l * Δ := by
    dsimp [a, b]; rcases le_total l Δ with h | h <;> simp [h, Nat.mul_comm]
  have hb_pos : 1 ≤ b := by dsimp [b]; omega
  let f : ℤ := (a : ℤ) ^ 2 - (4 * (p : ℤ) - 2) * (a : ℤ) * (b : ℤ) + (b : ℤ) ^ 2
  have hnkf : (n : ℤ) * (k : ℤ) * f = ((p : ℤ) - 2) ^ 2 := by
    have hd_val : (d : ℤ) = (l : ℤ) * (Δ : ℤ) * (n : ℤ) := by exact_mod_cast hn_eq
    have hnk3_val : (n : ℤ) * (k : ℤ) ^ 3 = R_int := by rw [← hR_cast]; exact_mod_cast hnk3_R
    have hk_val : (k : ℤ) = (a : ℤ) + (b : ℤ) := by exact_mod_cast hab_sum.symm
    have hab_val : (a : ℤ) * (b : ℤ) = (l : ℤ) * (Δ : ℤ) := by exact_mod_cast hab_mul
    dsimp [R_int] at hnk3_val; rw [hd_val] at hnk3_val
    calc (n : ℤ) * (k : ℤ) * f
        = (n : ℤ) * (k : ℤ) * (((a : ℤ) + (b : ℤ)) ^ 2 - 4 * (p : ℤ) * ((a : ℤ) * (b : ℤ))) := by
            dsimp [f]; ring
      _ = (n : ℤ) * (k : ℤ) ^ 3 - 4 * (p : ℤ) * ((k : ℤ) * ((l : ℤ) * (Δ : ℤ) * (n : ℤ))) := by
            rw [← hk_val, hab_val]; ring
      _ = ((p : ℤ) - 2) ^ 2 := by linarith only [hnk3_val]
  have hp_z : (3 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp3
  have hn_z : (1 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn_pos
  have hk_z : (1 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk_pos
  have hb_z : (1 : ℤ) ≤ (b : ℤ) := by exact_mod_cast hb_pos
  have hf_ge1 : 1 ≤ f := by
    have hrhs_pos : (0 : ℤ) < ((p : ℤ) - 2) ^ 2 := by nlinarith only [hp_z]
    have hnk_pos : (0 : ℤ) < (n : ℤ) * (k : ℤ) := by positivity
    have : 0 < f := by nlinarith only [hnkf, hrhs_pos, hnk_pos]
    linarith only [this]
  have hb_lt_a : b < a := by
    by_contra hle
    have hab_eq : (a : ℤ) = (b : ℤ) := by exact_mod_cast (by omega : a = b)
    have h4p4 : (8 : ℤ) ≤ 4 * (p : ℤ) - 4 := by linarith only [hp_z]
    have hb2 : (1 : ℤ) ≤ (b : ℤ) ^ 2 := by nlinarith only [hb_z]
    have hf_neg : f = -((4 * (p : ℤ) - 4) * (b : ℤ) ^ 2) := by dsimp [f]; rw [hab_eq]; ring
    nlinarith only [hf_ge1, hf_neg, h4p4, hb2]
  have ha_gt : (4 * p - 3) * b < a := by
    by_contra hle
    have h1 : (0 : ℤ) ≤ (a : ℤ) - (b : ℤ) := sub_nonneg.mpr (Int.ofNat_le.mpr (by omega : b ≤ a))
    have h2 : (0 : ℤ) ≤ (4 * (p : ℤ) - 3) * (b : ℤ) - (a : ℤ) := by
      have : a ≤ (4 * p - 3) * b := not_lt.mp hle
      have hcast : (a : ℤ) ≤ ((4 * p - 3 : ℕ) : ℤ) * (b : ℤ) := by exact_mod_cast this
      rw [Nat.cast_sub (by omega : 3 ≤ 4 * p), Nat.cast_mul] at hcast; push_cast at hcast
      linarith only [hcast]
    have hprod : 0 ≤ ((a : ℤ) - (b : ℤ)) * ((4 * (p : ℤ) - 3) * (b : ℤ) - (a : ℤ)) :=
      mul_nonneg h1 h2
    have hid : ((a : ℤ) - (b : ℤ)) * ((4 * (p : ℤ) - 3) * (b : ℤ) - (a : ℤ)) =
        -f - (4 * (p : ℤ) - 4) * (b : ℤ) ^ 2 := by dsimp [f]; ring
    have h4p4 : (8 : ℤ) ≤ 4 * (p : ℤ) - 4 := by linarith only [hp_z]
    have hb2 : (1 : ℤ) ≤ (b : ℤ) ^ 2 := by nlinarith only [hb_z]
    nlinarith only [hprod, hid, hf_ge1, h4p4, hb2]
  let u : ℤ := (a : ℤ) - (4 * (p : ℤ) - 2) * (b : ℤ)
  have hu_gt : -(b : ℤ) < u := by
    have hcast : ((4 * p - 3 : ℕ) : ℤ) * (b : ℤ) < (a : ℤ) := by exact_mod_cast ha_gt
    rw [Nat.cast_sub (by omega : 3 ≤ 4 * p), Nat.cast_mul] at hcast; push_cast at hcast
    dsimp [u]; linarith only [hcast]
  have hf_u : f = u ^ 2 + (4 * (p : ℤ) - 2) * u * (b : ℤ) + (b : ℤ) ^ 2 := by dsimp [f, u]; ring
  have hk_u : (k : ℤ) = (4 * (p : ℤ) - 1) * (b : ℤ) + u := by
    have hk_val : (k : ℤ) = (a : ℤ) + (b : ℤ) := by exact_mod_cast hab_sum.symm
    dsimp [u]; linarith only [hk_val]
  rcases lt_trichotomy u 0 with hlt | hu0 | hgt
  · let u' : ℕ := (-u).natAbs
    have hu'_pos : 1 ≤ u' := by omega
    have hu'_lt : u' < b := by omega
    have hu_eq : u = -(u' : ℤ) := by
      have : (u' : ℤ) = -u := Int.natAbs_of_nonneg (by omega)
      linarith only [this]
    have hu'_z : (1 : ℤ) ≤ (u' : ℤ) := by exact_mod_cast hu'_pos
    have hu'_le : (u' : ℤ) + 1 ≤ (b : ℤ) := by exact_mod_cast hu'_lt
    have hf_le : f ≤ 1 - (4 * (p : ℤ) - 2) * (b : ℤ) + (b : ℤ) ^ 2 := by
      have hnonpos : ((u' : ℤ) - 1) * ((u' : ℤ) + 1 - (4 * (p : ℤ) - 2) * (b : ℤ)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith only [hu'_z])
          (by nlinarith only [hu'_le, hb_z, hp_z])
      rw [hf_u, hu_eq]; linear_combination hnonpos
    have hb_ge : 4 * (p : ℤ) - 2 ≤ (b : ℤ) := by
      have hquad : 0 ≤ (b : ℤ) * ((b : ℤ) - (4 * (p : ℤ) - 2)) := by linarith only [hf_ge1, hf_le]
      nlinarith only [hquad, hb_z]
    have hk_gt_sq : (4 * (p : ℤ) - 2) ^ 2 < (k : ℤ) := by
      rw [hk_u, hu_eq]; nlinarith only [hb_ge, hu'_le, hp_z]
    have hk_le_rhs : (k : ℤ) ≤ ((p : ℤ) - 2) ^ 2 := by
      have hkf : (k : ℤ) ≤ (k : ℤ) * f := by nlinarith only [hf_ge1, hk_z]
      have hkf_nonneg : (0 : ℤ) ≤ (k : ℤ) * f := by nlinarith only [hf_ge1, hk_z]
      have hnkf' : (k : ℤ) * f ≤ (n : ℤ) * ((k : ℤ) * f) := by nlinarith only [hn_z, hkf_nonneg]
      have hassoc : (n : ℤ) * ((k : ℤ) * f) = (n : ℤ) * (k : ℤ) * f := by ring
      linarith only [hnkf, hkf, hnkf', hassoc]
    have hp_cmp : ((p : ℤ) - 2) ^ 2 < (4 * (p : ℤ) - 2) ^ 2 := by nlinarith only [hp_z]
    linarith only [hk_gt_sq, hk_le_rhs, hp_cmp]
  · have hf_eq : f = (b : ℤ) ^ 2 := by rw [hf_u, hu0]; ring
    have hk_eq : (k : ℤ) = (4 * (p : ℤ) - 1) * (b : ℤ) := by rw [hk_u, hu0]; ring
    rw [hf_eq, hk_eq] at hnkf
    have hdvd1 : (4 * (p : ℤ) - 1) ∣ ((p : ℤ) - 2) ^ 2 :=
      ⟨(n : ℤ) * (b : ℤ) ^ 3, by linear_combination -hnkf⟩
    have hdvd49 : (4 * (p : ℤ) - 1) ∣ 49 := by
      obtain ⟨m, hm⟩ := hdvd1
      exact ⟨16 * m - (4 * (p : ℤ) - 15), by linear_combination 16 * hm⟩
    have hdvd_nat : 4 * p - 1 ∣ 49 := by
      rw [← Int.ofNat_dvd, Nat.cast_sub (by omega : 1 ≤ 4 * p), Nat.cast_mul,
        Nat.cast_ofNat, Nat.cast_one]
      exact hdvd49
    have hle49 : 4 * p - 1 ≤ 49 := Nat.le_of_dvd (by decide) hdvd_nat
    have hp_le12 : p ≤ 12 := by omega
    interval_cases p <;> omega
  · have hu1 : (1 : ℤ) ≤ u := by linarith only [hgt]
    have h4p2 : (10 : ℤ) ≤ 4 * (p : ℤ) - 2 := by linarith only [hp_z]
    have h4p1 : (11 : ℤ) ≤ 4 * (p : ℤ) - 1 := by linarith only [hp_z]
    have hub : (1 : ℤ) ≤ u * (b : ℤ) := by nlinarith only [hu1, hb_z]
    have hf_ge : 4 * (p : ℤ) ≤ f := by rw [hf_u]; nlinarith only [hu1, hb_z, h4p2, hub]
    have hk_ge : 4 * (p : ℤ) ≤ (k : ℤ) := by rw [hk_u]; nlinarith only [hu1, hb_z, h4p1]
    have hkf_ge : 16 * (p : ℤ) ^ 2 ≤ (k : ℤ) * f := by nlinarith only [hf_ge, hk_ge, hp_z]
    have hkf_nonneg : (0 : ℤ) ≤ (k : ℤ) * f := by nlinarith only [hkf_ge, hp_z]
    have hnkf_ge : (k : ℤ) * f ≤ (n : ℤ) * ((k : ℤ) * f) := by nlinarith only [hn_z, hkf_nonneg]
    have hassoc : (n : ℤ) * ((k : ℤ) * f) = (n : ℤ) * (k : ℤ) * f := by ring
    have hp_cmp : ((p : ℤ) - 2) ^ 2 < 16 * (p : ℤ) ^ 2 := by nlinarith only [hp_z]
    linarith only [hnkf, hkf_ge, hnkf_ge, hassoc, hp_cmp]

private lemma no_int_z_solution {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) {A z : ℤ}
    (hA : 0 < A)
    (heq : z ^ 3 = A * (z - A) * (((p : ℤ) - 2) ^ 2 + 4 * (p : ℤ) * z)) :
    False := by
  rcases lt_trichotomy z 0 with hlt | rfl | hgt
  · exact no_neg_z_solution hp hp3 hA hlt heq
  · have hp_z : (3 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp3
    have hN2 : (1 : ℤ) ≤ ((p : ℤ) - 2) ^ 2 := by nlinarith only [hp_z]
    have h0 : (0 : ℤ) = -(A ^ 2 * ((p : ℤ) - 2) ^ 2) := by linear_combination heq
    have hA2 : (0 : ℤ) < A ^ 2 := sq_pos_of_pos hA
    nlinarith only [h0, hA2, hN2]
  · exact no_pos_z_solution hp3 hA hgt heq

end DiophantineContradiction

/-! ### 5. Lemma 5.19 and Quadratic-Root-Pair Exclusion -/

section MainTheorems

/-- **Lemma 5.19 (`\label{no-quadratic-factor-p2q}`)**: for distinct primes `p, q`, the integer
characteristic polynomial `p2qQuotientIntPoly p q` of `C(Υ_{p^2 q})` cannot be factored as a
product of two quadratic polynomials in `ℤ[X]`. -/
theorem not_exists_quadratic_mul_quadratic_p2qQuotientIntPoly {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    ¬ ∃ (f g : ℤ[X]), f.natDegree = 2 ∧ g.natDegree = 2 ∧
      p2qQuotientIntPoly p q = f * g := by
  intro hfac
  obtain ⟨a, b, c, d, h1, h2, h3, h4⟩ := exists_monic_quad_factor_coeffs hfac
  obtain ⟨_, _, hpq_dvd⟩ := prime_dvd_coeffs_and_sub_one hp hq h1 h2 h3 h4
  rcases eq_or_lt_of_le hp.two_le with rfl | hp_gt2
  · norm_num at h1 h2 h3 h4
    exact not_quad_coeffs_of_prime_eq_two hq hpq h1 (by linarith only [h2]) h3 h4
  · obtain ⟨A, z, hA, heq⟩ := exists_cubic_z_of_quad_coeffs hp hq hp_gt2 h1 h2 h3 h4 hpq_dvd
    exact no_int_z_solution hp hp_gt2 hA heq

private lemma exists_int_poly_mul_const_of_rat_poly (f : ℚ[X]) :
    ∃ (D : ℕ) (f_int : ℤ[X]), 0 < D ∧
      f_int.map (Int.castRingHom ℚ) = Polynomial.C (D : ℚ) * f := by
  let D : ℕ := ∏ i ∈ f.support, (f.coeff i).den
  have hD_pos : 0 < D := Finset.prod_pos fun i _ ↦ (f.coeff i).pos
  let f_int : ℤ[X] := ∑ i ∈ f.support,
    Polynomial.monomial i ((f.coeff i).num * ((D / (f.coeff i).den : ℕ) : ℤ))
  refine ⟨D, f_int, hD_pos, ?_⟩
  ext n
  rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
  dsimp [f_int]
  change (Int.castRingHom ℚ) ((Polynomial.lcoeff ℤ n) (∑ i ∈ f.support,
    Polynomial.monomial i ((f.coeff i).num * ((D / (f.coeff i).den : ℕ) : ℤ)))) =
    (D : ℚ) * f.coeff n
  rw [map_sum, Int.coe_castRingHom]
  dsimp only
  rw [Int.cast_sum]
  by_cases hn : n ∈ f.support
  · rw [Finset.sum_eq_single n]
    · simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, Finsupp.single_eq_same,
        Int.cast_mul, Int.cast_natCast]
      have hdvd : (f.coeff n).den ∣ D := Finset.dvd_prod_of_mem _ hn
      have hD_eq : (D : ℚ) = ((f.coeff n).den : ℚ) * ((D / (f.coeff n).den : ℕ) : ℚ) := by
        exact_mod_cast (Nat.mul_div_cancel' hdvd).symm
      calc ((f.coeff n).num : ℚ) * ((D / (f.coeff n).den : ℕ) : ℚ)
          = (f.coeff n * ((f.coeff n).den : ℚ)) * ((D / (f.coeff n).den : ℕ) : ℚ) := by
            rw [Rat.mul_den_eq_num]
        _ = (((f.coeff n).den : ℚ) * ((D / (f.coeff n).den : ℕ) : ℚ)) * f.coeff n := by ring
        _ = (D : ℚ) * f.coeff n := by rw [← hD_eq]
    · intro b _ hb; simp [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, hb]
    · intro habs; exact absurd hn habs
  · rw [Polynomial.notMem_support_iff.mp hn, mul_zero]
    exact Finset.sum_eq_zero fun b hb ↦ by
      simp [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, show b ≠ n from fun h ↦ hn (h ▸ hb)]

/-- Rational version of Lemma 5.19 via Gauss's lemma: for distinct primes `p, q`,
`(p2qQuotientIntPoly p q).map (Int.castRingHom ℚ)` does not factor into two quadratics in
`ℚ[X]`. -/
theorem not_exists_quadratic_mul_quadratic_p2qQuotientIntPoly_rat {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    ¬ ∃ (f g : ℚ[X]), f.natDegree = 2 ∧ g.natDegree = 2 ∧
      (p2qQuotientIntPoly p q).map (Int.castRingHom ℚ) = f * g := by
  rintro ⟨f, g, hf, hg, hfg⟩
  obtain ⟨D, f_int, hD_pos, hf_int⟩ := exists_int_poly_mul_const_of_rat_poly f
  have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
  have hf_int_deg : f_int.natDegree = 2 := by
    rw [← Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int (Int.castRingHom ℚ)),
      hf_int, Polynomial.natDegree_C_mul hD_ne, hf]
  have hf_int_ne : f_int ≠ 0 := fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at hf_int_deg; omega
  have hf₀_prim : f_int.primPart.IsPrimitive := Polynomial.isPrimitive_primPart f_int
  have hf₀_deg : f_int.primPart.natDegree = 2 := by rw [Polynomial.natDegree_primPart, hf_int_deg]
  have hf₀_dvd_Q : f_int.primPart.map (Int.castRingHom ℚ) ∣
      (p2qQuotientIntPoly p q).map (Int.castRingHom ℚ) := by
    have hc_int : f_int = Polynomial.C f_int.content * f_int.primPart :=
      Polynomial.eq_C_content_mul_primPart f_int
    have hc_ne : (f_int.content : ℚ) ≠ 0 := fun h0 ↦
      hf_int_ne (by rw [hc_int, Int.cast_eq_zero.mp h0, Polynomial.C_0, zero_mul])
    refine ⟨Polynomial.C ((f_int.content : ℚ) * (D : ℚ)⁻¹) * g, ?_⟩
    have hmap_c : f_int.map (Int.castRingHom ℚ) =
        Polynomial.C (f_int.content : ℚ) * f_int.primPart.map (Int.castRingHom ℚ) := by
      conv_lhs => rw [hc_int]
      simp
    calc (p2qQuotientIntPoly p q).map (Int.castRingHom ℚ)
        = f * g := hfg
      _ = Polynomial.C (D : ℚ)⁻¹ * (Polynomial.C (D : ℚ) * f) * g := by
            rw [← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hD_ne, Polynomial.C_1, one_mul]
      _ = Polynomial.C (D : ℚ)⁻¹ * (Polynomial.C (f_int.content : ℚ) *
            f_int.primPart.map (Int.castRingHom ℚ)) * g := by rw [← hf_int, hmap_c]
      _ = f_int.primPart.map (Int.castRingHom ℚ) *
            (Polynomial.C ((f_int.content : ℚ) * (D : ℚ)⁻¹) * g) := by
            rw [Polynomial.C_mul]; ring
  obtain ⟨g₀, hg₀⟩ :=
    (Polynomial.IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast f_int.primPart
      (p2qQuotientIntPoly p q) hf₀_prim).mpr hf₀_dvd_Q
  apply not_exists_quadratic_mul_quadratic_p2qQuotientIntPoly hp hq hpq
  refine ⟨f_int.primPart, g₀, hf₀_deg, ?_, hg₀⟩
  have hP_deg := p2qQuotientIntPoly_natDegree (p : ℤ) (q : ℤ)
  have hg₀_ne : g₀ ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at hg₀; rw [hg₀, Polynomial.natDegree_zero] at hP_deg; omega
  have hdeg_sum := Polynomial.natDegree_mul hf₀_prim.ne_zero hg₀_ne
  rw [← hg₀, hP_deg, hf₀_deg] at hdeg_sum; omega

/-- **Lemma 5.19 (`\label{no-quadratic-factor-p2q}`) for `C(Υ_{p^2 q}).charpoly`**: for distinct
primes `p, q`, `(upsilonSymQuotMatrix (p ^ 2 * q)).charpoly` does not factor into two quadratics
over `ℚ[X]`. -/
theorem not_exists_quadratic_mul_quadratic_charpoly_upsilonSymQuotMatrix_prime_sq_mul_prime
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    ¬ ∃ (f g : ℚ[X]), f.natDegree = 2 ∧ g.natDegree = 2 ∧
      (upsilonSymQuotMatrix (p ^ 2 * q)).charpoly = (f * g).map (algebraMap ℚ ℝ) := by
  rintro ⟨f, g, hf, hg, hfg⟩
  rw [charpoly_upsilonSymQuotMatrix_prime_sq_mul_prime hp hq hpq] at hfg
  apply not_exists_quadratic_mul_quadratic_p2qQuotientIntPoly_rat hp hq hpq
  refine ⟨f, g, hf, hg, Polynomial.map_injective (algebraMap ℚ ℝ)
    (RingHom.injective (algebraMap ℚ ℝ)) ?_⟩
  have hmap : ((p2qQuotientIntPoly p q).map (Int.castRingHom ℚ)).map (algebraMap ℚ ℝ) =
      (p2qQuotientIntPoly p q).map (Int.castRingHom ℝ) := by ext k; simp
  rw [hmap, hfg]

private lemma not_exists_quad_root_of_one_lt_squarefree {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    {a b : ℤ} {Δ : ℕ} {lam : ℝ}
    (hgt : 1 < Δ) (hsf : Squarefree Δ) (hb : b ≠ 0)
    (hroot : ((p2qQuotientIntPoly p q).map (Int.castRingHom ℝ)).IsRoot lam)
    (hlam : lam = ((a : ℝ) + (b : ℝ) * Real.sqrt Δ) / 2) : False := by
  have hint : IsIntegral ℤ lam := ⟨p2qQuotientIntPoly p q, p2qQuotientIntPoly_monic p q, by
    simpa [Polynomial.aeval_def, Polynomial.eval_map, Polynomial.IsRoot] using hroot⟩
  obtain ⟨c₀, hc₀⟩ := dvd_sq_sub_mul_of_isIntegral_quadratic hint (by omega) hsf hlam
  let Q : ℚ[X] := Polynomial.X ^ 2 - Polynomial.C (a : ℚ) * Polynomial.X + Polynomial.C (c₀ : ℚ)
  have hQ_monic : Q.Monic := by dsimp [Q]; monicity!
  have hQ_deg : Q.natDegree = 2 := by dsimp [Q]; compute_degree!
  have hQ_root : Polynomial.aeval lam Q = 0 := by
    have h2lam : 2 * lam - (a : ℝ) = (b : ℝ) * Real.sqrt Δ := by linarith
    have hsq : (2 * lam - (a : ℝ)) ^ 2 = ((b : ℝ) * Real.sqrt Δ) ^ 2 := congrArg (· ^ 2) h2lam
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg Δ)] at hsq
    rw [Polynomial.aeval_def, ← Polynomial.eval_map]
    simp only [Q, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow,
      Polynomial.map_mul, Polynomial.map_X, Polynomial.map_C, Polynomial.eval_add,
      Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_C, eq_ratCast, Rat.cast_intCast]
    have hc₀_real : 4 * (c₀ : ℝ) = (a : ℝ) ^ 2 - (b : ℝ) ^ 2 * (Δ : ℝ) := by
      exact_mod_cast hc₀.symm
    linarith
  let PQ : ℚ[X] := (p2qQuotientIntPoly p q).map (Int.castRingHom ℚ)
  have hPQ_root : Polynomial.aeval lam PQ = 0 := by
    have hmap : PQ.map (algebraMap ℚ ℝ) = (p2qQuotientIntPoly p q).map (Int.castRingHom ℝ) := by
      ext k; simp [PQ]
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, hmap, Polynomial.eval_map]
    simpa [Polynomial.aeval_def, Polynomial.eval_map, Polynomial.IsRoot] using hroot
  have hirr := irrational_sqrt_of_one_lt_squarefree hgt hsf
  have hrem_zero : PQ %ₘ Q = 0 := by
    have hdeg : (PQ %ₘ Q).natDegree < 2 := by
      have hlt := Polynomial.natDegree_modByMonic_lt PQ hQ_monic
      rw [hQ_deg] at hlt
      exact hlt fun hQ1 ↦ by
        have h0 := congrArg Polynomial.natDegree hQ1
        rw [hQ_deg, Polynomial.natDegree_one] at h0; omega
    have heval_rem : Polynomial.aeval lam (PQ %ₘ Q) = 0 := by
      have h := congrArg (Polynomial.aeval lam) (Polynomial.modByMonic_add_div PQ Q)
      rw [map_add, map_mul, hQ_root, zero_mul, add_zero, hPQ_root] at h; exact h
    have hrem_form : PQ %ₘ Q = Polynomial.C ((PQ %ₘ Q).coeff 0) +
        Polynomial.C ((PQ %ₘ Q).coeff 1) * Polynomial.X := by
      ext k
      rcases k with _ | _ | k
      · simp
      · simp
      · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : (PQ %ₘ Q).natDegree < k + 2)]
    rw [hrem_form] at heval_rem ⊢
    rw [Polynomial.aeval_def, ← Polynomial.eval_map] at heval_rem
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      eq_ratCast] at heval_rem
    have hlin_ind : (PQ %ₘ Q).coeff 1 = 0 := by
      by_contra hc1
      have hb_ne : ((b : ℚ) : ℝ) ≠ 0 := by exact_mod_cast hb
      have hc1_ne : (((PQ %ₘ Q).coeff 1 : ℚ) : ℝ) ≠ 0 := by exact_mod_cast hc1
      refine hirr ⟨((-2 * ((PQ %ₘ Q).coeff 0) - ((PQ %ₘ Q).coeff 1) * (a : ℚ)) /
        (((PQ %ₘ Q).coeff 1) * (b : ℚ)) : ℚ), ?_⟩
      rw [hlam] at heval_rem; push_cast; field_simp; linarith
    have hc0_rem : (PQ %ₘ Q).coeff 0 = 0 := by rw [hlin_ind] at heval_rem; simpa using heval_rem
    simp [hlin_ind, hc0_rem]
  obtain ⟨G, hG⟩ := (Polynomial.modByMonic_eq_zero_iff_dvd hQ_monic).mp hrem_zero
  apply not_exists_quadratic_mul_quadratic_p2qQuotientIntPoly_rat hp hq hpq
  refine ⟨Q, G, hQ_deg, ?_, hG⟩
  have hPQ_deg : PQ.natDegree = 4 := by
    dsimp [PQ]
    rw [Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int (Int.castRingHom ℚ))]
    exact p2qQuotientIntPoly_natDegree p q
  have hG_ne : G ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at hG; rw [hG, Polynomial.natDegree_zero] at hPQ_deg; omega
  have hdeg_sum := Polynomial.natDegree_mul hQ_monic.ne_zero hG_ne
  rw [← hG, hPQ_deg, hQ_deg] at hdeg_sum; omega

private lemma rat_isRoot_of_half_sum_isIntegral {p q a b : ℤ} {lam : ℝ}
    (hroot : ((p2qQuotientIntPoly p q).map (Int.castRingHom ℝ)).IsRoot lam)
    (hlam : lam = ((a : ℝ) + (b : ℝ) * Real.sqrt (1 : ℕ)) / 2) :
    ∃ m : ℤ, lam = (m : ℝ) ∧
      ((p2qQuotientIntPoly p q).map (Int.castRingHom ℚ)).IsRoot (m : ℚ) := by
  have hint : IsIntegral ℤ lam := ⟨p2qQuotientIntPoly p q, p2qQuotientIntPoly_monic p q, by
    simpa [Polynomial.aeval_def, Polynomial.eval_map, Polynomial.IsRoot] using hroot⟩
  have hq : lam = (((a + b : ℤ) : ℚ) / 2 : ℚ) := by push_cast; simp [hlam]
  obtain ⟨m, hm⟩ := rat_isIntegral_iff_exists_int.mp (hq ▸ hint)
  have hlam_int : lam = (m : ℝ) := by rw [hq, hm]; simp
  refine ⟨m, hlam_int, RingHom.injective (algebraMap ℚ ℝ) ?_⟩
  let PQ : ℚ[X] := (p2qQuotientIntPoly p q).map (Int.castRingHom ℚ)
  have hmap : PQ.map (algebraMap ℚ ℝ) = (p2qQuotientIntPoly p q).map (Int.castRingHom ℝ) := by
    ext k; simp [PQ]
  have hev : (algebraMap ℚ ℝ) (PQ.eval (m : ℚ)) = (PQ.map (algebraMap ℚ ℝ)).eval (m : ℝ) := by
    simp [Polynomial.eval_map]
  rw [map_zero, hev, hmap]; simpa [hlam_int] using hroot

/-- **Quadratic-root-pair exclusion for `p2qQuotientIntPoly p q`**: for distinct primes `p, q`,
`(p2qQuotientIntPoly p q).map (Int.castRingHom ℝ)` cannot have two distinct real roots of the
quadratic algebraic-integer form `((a : ℝ) + (b₁ : ℝ) * Real.sqrt Δ) / 2` and
`((a : ℝ) + (b₂ : ℝ) * Real.sqrt Δ) / 2` with `a, b₁, b₂ : ℤ` and squarefree `Δ : ℕ` (`0 < Δ`). -/
theorem not_exists_quadratic_roots_p2qQuotientIntPoly {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    ¬ ∃ (a b₁ b₂ : ℤ) (Δ : ℕ) (lam₁ lam₂ : ℝ),
      0 < Δ ∧ Squarefree Δ ∧
      lam₁ ≠ lam₂ ∧
      ((p2qQuotientIntPoly p q).map (Int.castRingHom ℝ)).IsRoot lam₁ ∧
      ((p2qQuotientIntPoly p q).map (Int.castRingHom ℝ)).IsRoot lam₂ ∧
      lam₁ = ((a : ℝ) + (b₁ : ℝ) * Real.sqrt Δ) / 2 ∧
      lam₂ = ((a : ℝ) + (b₂ : ℝ) * Real.sqrt Δ) / 2 := by
  rintro ⟨a, b₁, b₂, Δ, lam₁, lam₂, hpos, hsf, hne, hr₁, hr₂, hlam₁, hlam₂⟩
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hpos) with hΔ1 | hgt
  · subst hΔ1
    obtain ⟨m₁, hlam₁_int, hr₁Q⟩ := rat_isRoot_of_half_sum_isIntegral hr₁ hlam₁
    obtain ⟨m₂, hlam₂_int, hr₂Q⟩ := rat_isRoot_of_half_sum_isIntegral hr₂ hlam₂
    have hm_ne : m₁ ≠ m₂ := fun h ↦ hne (by rw [hlam₁_int, hlam₂_int, h])
    let PQ : ℚ[X] := (p2qQuotientIntPoly p q).map (Int.castRingHom ℚ)
    have hPQ_deg : PQ.natDegree = 4 := by
      dsimp [PQ]
      rw [Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int (Int.castRingHom ℚ))]
      exact p2qQuotientIntPoly_natDegree p q
    change PQ.IsRoot (m₁ : ℚ) at hr₁Q
    change PQ.IsRoot (m₂ : ℚ) at hr₂Q
    obtain ⟨Q₁, hQ₁⟩ := Polynomial.dvd_iff_isRoot.mpr hr₁Q
    have hr₂Q₁ : Q₁.IsRoot (m₂ : ℚ) := by
      have heval := congrArg (Polynomial.eval (m₂ : ℚ)) hQ₁
      simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C] at heval
      rw [hr₂Q] at heval
      exact (mul_eq_zero.mp heval.symm).resolve_left
        (sub_ne_zero.mpr (by exact_mod_cast hm_ne.symm))
    obtain ⟨G, hG⟩ := Polynomial.dvd_iff_isRoot.mpr hr₂Q₁
    let L : ℚ[X] := (Polynomial.X - Polynomial.C (m₁ : ℚ)) * (Polynomial.X - Polynomial.C (m₂ : ℚ))
    have hL_deg : L.natDegree = 2 := by dsimp [L]; compute_degree!
    have hPQ_fac : PQ = L * G := by rw [hQ₁, hG]; dsimp [L]; ring
    apply not_exists_quadratic_mul_quadratic_p2qQuotientIntPoly_rat hp hq hpq
    refine ⟨L, G, hL_deg, ?_, hPQ_fac⟩
    have hL_ne : L ≠ 0 := fun h0 ↦ by rw [h0] at hL_deg; simp at hL_deg
    have hG_ne : G ≠ 0 := fun h0 ↦ by
      rw [h0, mul_zero] at hPQ_fac; rw [hPQ_fac, Polynomial.natDegree_zero] at hPQ_deg; omega
    have hdeg_sum := Polynomial.natDegree_mul hL_ne hG_ne
    rw [← hPQ_fac, hPQ_deg, hL_deg] at hdeg_sum; omega
  · by_cases hb₁ : b₁ = 0
    · by_cases hb₂ : b₂ = 0
      · exact hne (by rw [hlam₁, hlam₂, hb₁, hb₂])
      · exact not_exists_quad_root_of_one_lt_squarefree hp hq hpq hgt hsf hb₂ hr₂ hlam₂
    · exact not_exists_quad_root_of_one_lt_squarefree hp hq hpq hgt hsf hb₁ hr₁ hlam₁

end MainTheorems

end Papers.arxiv_2605_00518
