module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chen Wang, He-Xia Ni, "A supercongruence
   related to Whipple's ${}_5F_4$ formula and Dwork's dash operation", arXiv:2602.13001,
   https://arxiv.org/abs/2602.13001. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_13001.PochhammerAndHarmonic

/-!
# Parametric WZ Pair $(F, G)$ and Lemma 3.3

Formalization of the parametric Wilf–Zeilberger pair $(F, G)$ (Section 3, Equation (3.5)),
auxiliary $p$-adic valuation and rational congruence helpers, and Lemma 3.3 from Chen Wang and
He-Xia Ni, *A supercongruence related to Whipple's ${}_5F_4$
formula and Dwork's dash operation* (`arXiv:2602.13001`).

## Main declarations

* `Papers.arxiv_2602_13001.wzF`, `Papers.arxiv_2602_13001.wzG`,
  `Papers.arxiv_2602_13001.wzF_sub_eq_wzG_sub`: the parametric WZ pair $(F, G)$ satisfying
  $F(x + 1, k) - F(x, k) = G(x, k + 1) - G(x, k)$ (Equation (3.5)).
* `Papers.arxiv_2602_13001.sum_wzF_dworkDash_mul_prime_pow_modEq_aux`: modulo-$p^{r+3}$
  expansion of $\sum_{k=0}^{p^r-1} F(\alpha^{*_r} p^r, k)$ valid for any odd prime $p$.
* `Papers.arxiv_2602_13001.sum_wzF_dworkDash_mul_prime_pow_modEq`: Lemma 3.3.

## Formalization Notes

None in this module (Section 2 errata on Lemmas 2.3 and 2.4 are documented in `DworkDash.lean`
and `PochhammerAndHarmonic.lean`).
-/

public section

namespace Papers.arxiv_2602_13001

/-! ### Parametric WZ Pair (Section 3, Equation (3.5)) -/

/-- The first function of the parametric Wilf–Zeilberger pair in Section 3:
$$F(x, k) = (2k + x) \frac{(x)_k^3 (\frac{1}{2})_k}{(1)_k^3 (\frac{1}{2} + x)_k}.$$ -/
@[expose] noncomputable def wzF (x : ℚ) (k : ℕ) : ℚ :=
  (2 * (k : ℚ) + x) *
    ((NumberTheory.ratPochhammer x k) ^ 3 * NumberTheory.ratPochhammer (1 / 2) k) /
    ((NumberTheory.ratPochhammer 1 k) ^ 3 * NumberTheory.ratPochhammer (1 / 2 + x) k)

/-- Definitional unfolding of `wzF`. -/
theorem wzF_def (x : ℚ) (k : ℕ) :
    wzF x k = (2 * (k : ℚ) + x) *
      ((NumberTheory.ratPochhammer x k) ^ 3 * NumberTheory.ratPochhammer (1 / 2) k) /
      ((NumberTheory.ratPochhammer 1 k) ^ 3 * NumberTheory.ratPochhammer (1 / 2 + x) k) :=
  rfl

/-- The second function of the parametric Wilf–Zeilberger pair in Section 3:
$$G(x, k) = \frac{k^3 (k + 2x)}{x^3}
\frac{(x)_k^3 (\frac{1}{2})_k}{(1)_k^3 (\frac{1}{2} + x)_k}.$$ -/
@[expose] noncomputable def wzG (x : ℚ) (k : ℕ) : ℚ :=
  ((k : ℚ) ^ 3 * ((k : ℚ) + 2 * x) *
    ((NumberTheory.ratPochhammer x k) ^ 3 * NumberTheory.ratPochhammer (1 / 2) k)) /
    (x ^ 3 * (NumberTheory.ratPochhammer 1 k) ^ 3 * NumberTheory.ratPochhammer (1 / 2 + x) k)

/-- Definitional unfolding of `wzG`. -/
theorem wzG_def (x : ℚ) (k : ℕ) :
    wzG x k = ((k : ℚ) ^ 3 * ((k : ℚ) + 2 * x) *
      ((NumberTheory.ratPochhammer x k) ^ 3 * NumberTheory.ratPochhammer (1 / 2) k)) /
      (x ^ 3 * (NumberTheory.ratPochhammer 1 k) ^ 3 * NumberTheory.ratPochhammer (1 / 2 + x) k) :=
  rfl

/-- `wzG x 0 = 0` for all $x \in \mathbb{Q}$. -/
@[simp] theorem wzG_zero (x : ℚ) : wzG x 0 = 0 := by
  simp [wzG]

/-- `wzF x 0 = x` for all $x \in \mathbb{Q}$. -/
@[simp] theorem wzF_zero (x : ℚ) : wzF x 0 = x := by
  simp [wzF]

/-- The Pochhammer symbol $(1)_k = k!$ is nonzero in $\mathbb{Q}$ for all $k \in \mathbb{N}$. -/
theorem ratPochhammer_one_ne_zero (k : ℕ) : NumberTheory.ratPochhammer 1 k ≠ 0 := by
  induction k with
  | zero => simp [NumberTheory.ratPochhammer_zero]
  | succ k ih =>
    rw [NumberTheory.ratPochhammer_succ]
    refine mul_ne_zero ih ?_
    positivity

/-- The Pochhammer symbol $(\frac{1}{2} + x)_k$ is nonzero when
$\frac{1}{2} + x \notin -\mathbb{N}$. -/
theorem ratPochhammer_half_add_ne_zero {x : ℚ}
    (hx_half : ∀ n : ℕ, 1 / 2 + x + (n : ℚ) ≠ 0) (k : ℕ) :
    NumberTheory.ratPochhammer (1 / 2 + x) k ≠ 0 := by
  induction k with
  | zero => simp [NumberTheory.ratPochhammer_zero]
  | succ k ih =>
    rw [NumberTheory.ratPochhammer_succ]
    exact mul_ne_zero ih (hx_half k)

/-- **Equation (3.5)**: for $x \ne 0$ and $x \notin -\frac{1}{2} - \mathbb{N}$,
$(F, G)$ forms a Wilf–Zeilberger pair:
$$F(x + 1, k) - F(x, k) = G(x, k + 1) - G(x, k).$$ -/
theorem wzF_sub_eq_wzG_sub {x : ℚ} (hx0 : x ≠ 0)
    (hx_half : ∀ n : ℕ, 1 / 2 + x + (n : ℚ) ≠ 0) (k : ℕ) :
    wzF (x + 1) k - wzF x k = wzG x (k + 1) - wzG x k := by
  have h1_ne : NumberTheory.ratPochhammer 1 k ≠ 0 := ratPochhammer_one_ne_zero k
  have hh_ne : NumberTheory.ratPochhammer (1 / 2 + x) k ≠ 0 :=
    ratPochhammer_half_add_ne_zero hx_half k
  have hhk_ne : 1 / 2 + x + (k : ℚ) ≠ 0 := hx_half k
  have hh0_ne : 1 / 2 + x ≠ 0 := by simpa using hx_half 0
  have hk1_ne : (k : ℚ) + 1 ≠ 0 := by positivity
  have h2xk : 1 + (k : ℚ) * 2 + x * 2 ≠ 0 := fun h ↦ hhk_ne (by linarith)
  have hx1_shift : NumberTheory.ratPochhammer (x + 1) k =
      NumberTheory.ratPochhammer x k * (x + (k : ℚ)) / x := by
    have h1 := NumberTheory.ratPochhammer_succ_left x k
    have h2 := NumberTheory.ratPochhammer_succ x k
    rw [h1] at h2
    rw [eq_div_iff hx0, mul_comm]
    exact h2
  have hh1_shift : NumberTheory.ratPochhammer (1 / 2 + (x + 1)) k =
      NumberTheory.ratPochhammer (1 / 2 + x) k * (1 / 2 + x + (k : ℚ)) / (1 / 2 + x) := by
    have h1 := NumberTheory.ratPochhammer_succ_left (1 / 2 + x) k
    have h2 := NumberTheory.ratPochhammer_succ (1 / 2 + x) k
    rw [h1, show 1 / 2 + x + 1 = 1 / 2 + (x + 1) by ring] at h2
    rw [eq_div_iff hh0_ne, mul_comm]
    exact h2
  have h1_succ : NumberTheory.ratPochhammer 1 (k + 1) =
      NumberTheory.ratPochhammer 1 k * ((k : ℚ) + 1) := by
    rw [NumberTheory.ratPochhammer_succ]; ring
  have hh_succ : NumberTheory.ratPochhammer (1 / 2 + x) (k + 1) =
      NumberTheory.ratPochhammer (1 / 2 + x) k * (1 / 2 + x + (k : ℚ)) :=
    NumberTheory.ratPochhammer_succ (1 / 2 + x) k
  dsimp only [wzF, wzG]
  rw [hx1_shift, hh1_shift, NumberTheory.ratPochhammer_succ x k,
    NumberTheory.ratPochhammer_succ (1 / 2) k, h1_succ, hh_succ]
  set P1 : ℚ := NumberTheory.ratPochhammer x k
  set P2 : ℚ := NumberTheory.ratPochhammer (1 / 2) k
  set P3 : ℚ := NumberTheory.ratPochhammer 1 k
  set P4 : ℚ := NumberTheory.ratPochhammer (1 / 2 + x) k
  have hP3 : P3 ≠ 0 := h1_ne
  have hP4 : P4 ≠ 0 := hh_ne
  have h2xk' : 1 + 2 * x + 2 * (k : ℚ) ≠ 0 := fun h ↦ h2xk (by linear_combination h)
  push_cast
  field_simp [hx0, hP3, hP4, h2xk, h2xk', hh0_ne, hk1_ne]
  ring

/-! ### Auxiliary Valuation and Rational Congruence Lemmas -/

/-- For $1 \le k < p^r$, the $p$-adic multiplicity of $k$ is at most $r - 1$. -/
theorem multiplicity_lt_of_pos_of_lt {p k r : ℕ}
    (hk1 : 1 ≤ k) (hkr : k < p ^ r) :
    multiplicity p k ≤ r - 1 := by
  by_contra hge
  have hr_le : r ≤ multiplicity p k := by omega
  have hdvd : p ^ r ∣ k := dvd_trans (Nat.pow_dvd_pow p hr_le) (pow_multiplicity_dvd p k)
  exact Nat.not_lt_of_ge (Nat.le_of_dvd (by omega) hdvd) hkr

/-- A rational number with nonnegative $p$-adic valuation is $p$-integral. -/
theorem isModIntegral_of_nonneg_padicValRat {p : ℕ} [hp : Fact p.Prime] {q : ℚ}
    (hq : q = 0 ∨ (0 : ℤ) ≤ padicValRat p q) :
    Rat.IsModIntegral p q := by
  rcases hq with rfl | hv
  · exact Rat.isModIntegral_zero p
  · rcases eq_or_ne q 0 with rfl | hq0
    · exact Rat.isModIntegral_zero p
    · refine (hp.out.coprime_iff_not_dvd.mpr fun hp_den ↦ ?_).symm
      have hnot_num : ¬ p ∣ q.num.natAbs := fun hp_num ↦
        hp.out.not_dvd_one (q.reduced.gcd_eq_one ▸ Nat.dvd_gcd hp_num hp_den)
      have hnum0 : multiplicity p q.num.natAbs = 0 :=
        Nat.multiplicity_eq_zero_iff.mpr (Or.inr (Or.inr hnot_num))
      have hden_ne0 : multiplicity p q.den ≠ 0 := by
        intro h0
        rw [Nat.multiplicity_eq_zero_iff] at h0
        rcases h0 with h1 | h2 | h3
        · exact hp.out.ne_one h1
        · exact q.den_nz h2
        · exact h3 hp_den
      have hval_num : padicValRat p (q.num : ℚ) = (multiplicity p q.num.natAbs : ℤ) := by
        rcases Int.natAbs_eq q.num with hpos | hneg
        · have hq_eq : (q.num : ℚ) = ((q.num.natAbs : ℕ) : ℚ) := congrArg (Int.cast : ℤ → ℚ) hpos
          rw [hq_eq, padicValRat.of_nat]
        · have hq_eq : (q.num : ℚ) = -((q.num.natAbs : ℕ) : ℚ) := by
            have := congrArg (Int.cast : ℤ → ℚ) hneg
            simpa using this
          rw [hq_eq, padicValRat.neg, padicValRat.of_nat]
      have hval_eq : padicValRat p q =
          (multiplicity p q.num.natAbs : ℤ) - (multiplicity p q.den : ℤ) := by
        conv_lhs => rw [← Rat.num_div_den q]
        rw [padicValRat.div (Int.cast_ne_zero.mpr (Rat.num_ne_zero.mpr hq0))
          (Nat.cast_ne_zero.mpr q.den_nz), hval_num, padicValRat.of_nat]
      omega

/-- A $p$-integral rational number is also $p^n$-integral for every $n \in \mathbb{N}$. -/
theorem isModIntegral_prime_pow_of_prime {p : ℕ} [hp : Fact p.Prime] {q : ℚ}
    (hq : Rat.IsModIntegral p q) (n : ℕ) : Rat.IsModIntegral (p ^ n) q := by
  have hp_den : ¬ p ∣ q.den := fun hd ↦
    hp.out.not_dvd_one (hq.gcd_eq_one ▸ Nat.dvd_gcd hd dvd_rfl)
  have hcop : Nat.Coprime q.den (p ^ n) :=
    ((hp.out.coprime_iff_not_dvd.mpr hp_den).symm).pow_right n
  exact (Rat.isModIntegral_and_dvd_num_of_eq_div q.den_nz hcop (Rat.num_div_den q).symm).1

/-- A rational number with $p$-adic valuation at least $m$ satisfies $q \equiv 0 \pmod{p^m}$. -/
theorem qModEq_prime_pow_zero_of_le_padicValRat {p m : ℕ} [hp : Fact p.Prime] {q : ℚ}
    (hq : q = 0 ∨ (m : ℤ) ≤ padicValRat p q) :
    Rat.QModEq (p ^ m) q 0 := by
  rcases eq_or_ne m 0 with rfl | hm
  · rw [pow_zero]
    have h1q : Rat.IsModIntegral 1 q :=
      (Rat.isModIntegral_and_dvd_num_of_eq_div q.den_nz
        (Nat.coprime_one_right q.den) (Rat.num_div_den q).symm).1
    exact (Rat.qModEq_iff_zmodOf_eq h1q (Rat.isModIntegral_zero 1)).mpr (Subsingleton.elim _ _)
  · have hm1 : 1 ≤ m := by omega
    rw [Rat.qModEq_prime_pow_iff_padicValRat hm1, sub_zero]
    exact hq

/-- Iterates of Dwork's dash operation preserve $p$-integrality on $\mathbb{Q}$. -/
theorem dworkDashRatIter_isModIntegral {p : ℕ} [hp : Fact p.Prime] {q : ℚ}
    (hq : ¬ p ∣ q.den) (n : ℕ) :
    Rat.IsModIntegral p (dworkDashRatIter p n q) := by
  have hden : ¬ p ∣ (dworkDashRatIter p n q).den := by
    induction n with
    | zero => simpa using hq
    | succ n ih =>
      rw [dworkDashRatIter_succ]
      have hnorm : ‖((dworkDashRat p (dworkDashRatIter p n q) : ℚ) : ℚ_[p])‖ ≤ 1 := by
        have hcoe : ((dworkDash p (PadicInt.ofRat p (dworkDashRatIter p n q)) : ℤ_[p]) : ℚ_[p]) =
            ((dworkDashRat p (dworkDashRatIter p n q) : ℚ) : ℚ_[p]) := by
          rw [coe_dworkDash, dworkDashRat_def, PadicInt.coe_ofRat ih]; push_cast; rfl
        rw [← hcoe, PadicInt.norm_coe]; exact PadicInt.norm_le_one _
      have hunit := PadicInt.isUnit_den _ hnorm
      rintro ⟨m, hm⟩
      have hnorm1 : ‖(((dworkDashRat p (dworkDashRatIter p n q)).den : ℕ) : ℤ_[p])‖ = 1 :=
        PadicInt.isUnit_iff.mp hunit
      rw [hm, Nat.cast_mul, norm_mul, PadicInt.norm_p] at hnorm1
      have hle_m : ‖(m : ℤ_[p])‖ ≤ 1 := PadicInt.norm_le_one _
      have hlt1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
      nlinarith [norm_nonneg (m : ℤ_[p]), inv_nonneg.mpr (Nat.cast_nonneg p : (0 : ℝ) ≤ p)]
  exact (hp.out.coprime_iff_not_dvd.mpr hden).symm

/-- The reciprocal $1/q$ of a $p$-integral rational $q \not\equiv 0 \pmod p$ is $p$-integral. -/
theorem isModIntegral_inv_of_not_qModEq_zero {p : ℕ} [hp : Fact p.Prime] {q : ℚ}
    (hq_int : Rat.IsModIntegral p q) (hq_nz : ¬ Rat.QModEq p q 0) :
    Rat.IsModIntegral p (1 / q) := by
  have hnot_dvd : ¬ p ∣ q.num.natAbs := by
    intro hdvd
    apply hq_nz
    refine ⟨by simpa using hq_int, ?_⟩
    rw [sub_zero]
    exact Int.natCast_dvd.mpr hdvd
  have hne0 : q.num ≠ 0 := by
    intro hz
    apply hnot_dvd
    rw [hz, Int.natAbs_zero]
    exact dvd_zero p
  have hcop : Nat.Coprime q.num.natAbs p :=
    (hp.out.coprime_iff_not_dvd.mpr hnot_dvd).symm
  rcases Int.natAbs_eq q.num with hpos | hneg
  · have hnum_q : (q.num : ℚ) = ((q.num.natAbs : ℕ) : ℚ) := congrArg (Int.cast : ℤ → ℚ) hpos
    have heq : 1 / q = ((q.den : ℤ) : ℚ) / ((q.num.natAbs : ℕ) : ℚ) := by
      conv_lhs => rw [← Rat.num_div_den q, hnum_q]
      have hden0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
      have hnum0 : ((q.num.natAbs : ℕ) : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Int.natAbs_ne_zero.mpr hne0)
      field_simp [hden0, hnum0]
      rfl
    exact (Rat.isModIntegral_and_dvd_num_of_eq_div (Int.natAbs_ne_zero.mpr hne0) hcop heq).1
  · have hnum_q : (q.num : ℚ) = -((q.num.natAbs : ℕ) : ℚ) := by
      have := congrArg (Int.cast : ℤ → ℚ) hneg
      simpa using this
    have heq : 1 / q = ((-(q.den : ℤ) : ℤ) : ℚ) / ((q.num.natAbs : ℕ) : ℚ) := by
      conv_lhs => rw [← Rat.num_div_den q, hnum_q]
      have hden0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
      have hnum0 : ((q.num.natAbs : ℕ) : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Int.natAbs_ne_zero.mpr hne0)
      rw [Int.cast_neg, Int.cast_natCast]
      field_simp [hden0, hnum0]
    exact (Rat.isModIntegral_and_dvd_num_of_eq_div (Int.natAbs_ne_zero.mpr hne0) hcop heq).1

/-- For $\alpha = c/d$ with $1 \le c \le d$ and $\gcd(cs, d) = 1$, every iterate $\alpha^{*_r}$ is
strictly positive. -/
theorem dworkDashRatIter_alpha_pos {c d s p r : ℕ} [hp : Fact p.Prime] (hd : 2 ≤ d)
    (hc1 : 1 ≤ c) (hcd : c ≤ d) (hs1 : 1 ≤ s) (hsd : s ≤ d)
    (hcs : Nat.Coprime (c * s) d) (hps : p ≡ s [MOD d]) :
    0 < dworkDashRatIter p r ((c : ℚ) / (d : ℚ)) := by
  rw [dworkDashRatIter_div_eq hd hc1 hcd hs1 hsd hcs hps r]
  have hc_cop : Nat.Coprime c d := Nat.Coprime.coprime_mul_right hcs
  have hs_cop : Nat.Coprime s d := Nat.Coprime.coprime_mul_left hcs
  have : NeZero d := ⟨by omega⟩
  have hne0 : leastNonnegRes d (((((s : ZMod d)⁻¹) ^ r).val : ℤ) * (c : ℤ)) ≠ 0 := by
    intro hz
    have hmod := natCast_leastNonnegRes_zmod (n := d)
      (((((s : ZMod d)⁻¹) ^ r).val : ℤ) * (c : ℤ))
    rw [hz, Nat.cast_zero] at hmod
    have hunit_s : IsUnit (s : ZMod d) := (ZMod.isUnit_iff_coprime s d).mpr hs_cop
    have hunit_c : IsUnit (c : ZMod d) := (ZMod.isUnit_iff_coprime c d).mpr hc_cop
    have hinv_s : IsUnit ((s : ZMod d)⁻¹) :=
      isUnit_iff_exists_inv.mpr
        ⟨(s : ZMod d), by rw [mul_comm]; exact ZMod.mul_inv_of_unit _ hunit_s⟩
    have hunit_prod : IsUnit (((s : ZMod d)⁻¹) ^ r * (c : ZMod d)) := (hinv_s.pow _).mul hunit_c
    have hmod' : (((s : ZMod d)⁻¹) ^ r * (c : ZMod d)) = 0 := by
      simpa [ZMod.natCast_zmod_val] using hmod.symm
    rw [hmod'] at hunit_prod
    have : Nontrivial (ZMod d) := ZMod.nontrivial_iff.mpr (by omega)
    exact not_isUnit_zero hunit_prod
  positivity

/-- Reindexing $H_n^{(2)}$ as a sum over `Finset.Icc 1 n`. -/
theorem quadraticHarmonic_eq_sum_Icc' (n : ℕ) :
    NumberTheory.quadraticHarmonic n = ∑ k ∈ Finset.Icc 1 n, (1 : ℚ) / (k : ℚ) ^ 2 := by
  induction n with
  | zero => simp [NumberTheory.quadraticHarmonic_def]
  | succ n ih =>
    rw [NumberTheory.quadraticHarmonic_def, Finset.sum_range_succ,
      ← NumberTheory.quadraticHarmonic_def, ih, Finset.sum_Icc_succ_top (by omega)]
    push_cast; ring

/-! ### Lemma 3.3 -/

/-- Auxiliary modulo-$p^{r+3}$ expansion of $\sum_{k=0}^{p^r-1} F(\alpha^{*_r} p^r, k)$ valid for
all odd primes $p$ (including $p = 3$). -/
theorem sum_wzF_dworkDash_mul_prime_pow_modEq_aux {c d s p r : ℕ} [hp : Fact p.Prime]
    (hd : 2 ≤ d) (hc1 : 1 ≤ c) (hcd : c ≤ d) (hs1 : 1 ≤ s) (hsd : s ≤ d)
    (hcs : Nat.Coprime (c * s) d) (hp2 : p ≠ 2) (hps : p ≡ s [MOD d]) (hr : 1 ≤ r)
    (hnondeg : ¬ Rat.QModEq p
      (dworkDashRatIter p r (1 / 2 + (c : ℚ) / (d : ℚ)) *
        (1 / 2 + dworkDashRatIter p r ((c : ℚ) / (d : ℚ)))) 0) :
    let α := (c : ℚ) / (d : ℚ)
    Rat.QModEq (p ^ (r + 3))
      (∑ k ∈ Finset.range (p ^ r), wzF (dworkDashRatIter p r α * (p : ℚ) ^ r) k)
      (dworkDashRatIter p r α * (p : ℚ) ^ r +
        2 * (dworkDashRatIter p r α) ^ 3 * (p : ℚ) ^ (3 * r) *
          NumberTheory.quadraticHarmonic ((p ^ r - 1) / 2) +
        (2 * (dworkDashRatIter p r α) ^ 3 * (p : ℚ) ^ (3 * r) /
          (2 * dworkDashRatIter p r α + 1)) *
          (NumberTheory.quadraticHarmonic (p ^ r - 1) -
            NumberTheory.quadraticHarmonic ((p ^ r - 1) / 2))) := by
  intro α
  set β : ℚ := dworkDashRatIter p r α
  have hs_cop : Nat.Coprime s d := Nat.Coprime.coprime_mul_left hcs
  have hpd : Nat.Coprime p d := by
    rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, hps, ← Nat.gcd_rec, Nat.gcd_comm]
    exact hs_cop
  have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hpr0 : (p : ℚ) ^ r ≠ 0 := pow_ne_zero r hp0
  have hpOdd : p % 2 = 1 := hp.out.eq_two_or_odd.resolve_left hp2
  have hprOdd : p ^ r % 2 = 1 := Nat.odd_iff.mp ((Nat.odd_iff.mpr hpOdd).pow)
  have hβ_int : Rat.IsModIntegral p β := by
    dsimp only [β, α]
    rw [dworkDashRatIter_div_eq hd hc1 hcd hs1 hsd hcs hps r]
    exact (Rat.isModIntegral_and_dvd_num_of_eq_div (by omega) hpd.symm rfl).1
  have hβ_pos : 0 < β := dworkDashRatIter_alpha_pos hd hc1 hcd hs1 hsd hcs hps
  have hβ0 : β ≠ 0 := hβ_pos.ne'
  have hβ_nonneg : 0 ≤ β := hβ_pos.le
  have hp_not_dvd_2d : ¬ p ∣ 2 * d := by
    intro hdvd
    rcases hp.out.dvd_mul.mp hdvd with h2 | hd_dvd
    · exact hp2 ((Nat.dvd_prime Nat.prime_two).mp h2 |>.resolve_left hp.out.ne_one)
    · exact hp.out.not_dvd_one (hpd.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hd_dvd)
  have h2β1_inv_int : Rat.IsModIntegral p (1 / (2 * β + 1)) := by
    have hiter_int : Rat.IsModIntegral p (dworkDashRatIter p r (1 / 2 + α)) := by
      have hint0 : Rat.IsModIntegral p (1 / 2 + α) := by
        have heq : 1 / 2 + α = ((d + 2 * c : ℕ) : ℚ) / ((2 * d : ℕ) : ℚ) := by
          dsimp only [α]; push_cast; field_simp [hd0]
        exact (Rat.isModIntegral_and_dvd_num_of_eq_div (by omega)
          (hp.out.coprime_iff_not_dvd.mpr hp_not_dvd_2d).symm heq).1
      exact dworkDashRatIter_isModIntegral (hp.out.coprime_iff_not_dvd.mp hint0.symm) r
    have hnot_zero : ¬ Rat.QModEq p (1 / 2 + β) 0 := by
      intro hz
      have hmul0 := Rat.QModEq.mul_left hiter_int hz
      rw [mul_zero] at hmul0
      exact hnondeg hmul0
    have hhalf2 : Rat.IsModIntegral p (1 / 2 : ℚ) := by
      have hcop2 : Nat.Coprime 2 p :=
        (hp.out.coprime_iff_not_dvd.mpr (by intro h2; exact hp2 ((Nat.dvd_prime
          Nat.prime_two).mp h2 |>.resolve_left hp.out.ne_one))).symm
      exact (Rat.isModIntegral_and_dvd_num_of_eq_div (by omega) hcop2
        (show (1 / 2 : ℚ) = ((1 : ℤ) : ℚ) / ((2 : ℕ) : ℚ) by norm_num)).1
    have hinv_half := isModIntegral_inv_of_not_qModEq_zero (hhalf2.add hβ_int) hnot_zero
    have heq : 1 / (2 * β + 1) = (1 / 2 : ℚ) * (1 / (1 / 2 + β)) := by
      have h1 : 1 / 2 + β ≠ 0 := by positivity
      have h2 : 2 * β + 1 ≠ 0 := by positivity
      field_simp [h1, h2]
      ring
    rw [heq]
    exact hhalf2.mul hinv_half
  have hrange_split : Finset.range (p ^ r) = insert 0 (Finset.Icc 1 (p ^ r - 1)) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    have hp_pos : 1 ≤ p ^ r := Nat.one_le_pow r p hp.out.pos
    omega
  rw [hrange_split, Finset.sum_insert (by simp), wzF_zero]
  have hIcc_split : Finset.Icc 1 (p ^ r - 1) =
      Finset.Icc 1 ((p ^ r - 1) / 2) ∪ Finset.Icc ((p ^ r + 1) / 2) (p ^ r - 1) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have hIcc_disj : Disjoint (Finset.Icc 1 ((p ^ r - 1) / 2))
      (Finset.Icc ((p ^ r + 1) / 2) (p ^ r - 1)) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_Icc] at hk1 hk2
    omega
  have hharm_tail : NumberTheory.quadraticHarmonic (p ^ r - 1) -
      NumberTheory.quadraticHarmonic ((p ^ r - 1) / 2) =
      ∑ k ∈ Finset.Icc ((p ^ r + 1) / 2) (p ^ r - 1), (1 : ℚ) / (k : ℚ) ^ 2 := by
    rw [quadraticHarmonic_eq_sum_Icc', quadraticHarmonic_eq_sum_Icc', hIcc_split,
      Finset.sum_union hIcc_disj]
    ring
  have hharm_head : NumberTheory.quadraticHarmonic ((p ^ r - 1) / 2) =
      ∑ k ∈ Finset.Icc 1 ((p ^ r - 1) / 2), (1 : ℚ) / (k : ℚ) ^ 2 :=
    quadraticHarmonic_eq_sum_Icc' ((p ^ r - 1) / 2)
  rw [hIcc_split, Finset.sum_union hIcc_disj, hharm_tail, hharm_head, Finset.mul_sum,
    Finset.mul_sum, add_assoc]
  refine (Rat.QModEq.refl (p ^ (r + 3)) (β * (p : ℚ) ^ r)).add ?_
  have hterm_decomp : ∀ k : ℕ, 1 ≤ k → k ≤ p ^ r - 1 →
      wzF (β * (p : ℚ) ^ r) k =
        2 * β ^ 3 * ((p : ℚ) ^ (3 * r) / (k : ℚ) ^ 2) *
          ((NumberTheory.ratPochhammer (1 + β * (p : ℚ) ^ r) (k - 1) /
            NumberTheory.ratPochhammer 1 (k - 1)) ^ 3 *
            (NumberTheory.ratPochhammer (1 / 2) k /
              NumberTheory.ratPochhammer (1 / 2 + β * (p : ℚ) ^ r) k)) +
        β ^ 4 * ((p : ℚ) ^ (4 * r) / (k : ℚ) ^ 3) *
          ((NumberTheory.ratPochhammer (1 + β * (p : ℚ) ^ r) (k - 1) /
            NumberTheory.ratPochhammer 1 (k - 1)) ^ 3 *
            (NumberTheory.ratPochhammer (1 / 2) k /
              NumberTheory.ratPochhammer (1 / 2 + β * (p : ℚ) ^ r) k)) := by
    intro k hk1 _
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk1
    simp only [Nat.add_sub_cancel_left]
    have h1m : 1 + m = m + 1 := Nat.add_comm 1 m
    dsimp only [wzF]
    rw [h1m, NumberTheory.ratPochhammer_succ_left (β * (p : ℚ) ^ r) m,
      NumberTheory.ratPochhammer_succ 1 m]
    have h1_ne := ratPochhammer_one_ne_zero m
    have hh_ne : NumberTheory.ratPochhammer (1 / 2 + β * (p : ℚ) ^ r) (m + 1) ≠ 0 := by
      refine ratPochhammer_half_add_ne_zero (fun n ↦ ?_) (m + 1)
      have : 0 ≤ β * (p : ℚ) ^ r := by positivity
      positivity
    have hm1_ne : (m : ℚ) + 1 ≠ 0 := by positivity
    have hcast_m1 : ((m + 1 : ℕ) : ℚ) = (m : ℚ) + 1 := by push_cast; rfl
    rw [hcast_m1]
    have hp3r : ((p : ℚ) ^ r) ^ 3 = (p : ℚ) ^ (3 * r) := by rw [← pow_mul]; ring
    have hp4r : ((p : ℚ) ^ r) ^ 4 = (p : ℚ) ^ (4 * r) := by rw [← pow_mul]; ring
    have hnum_eq : (2 * ((m : ℚ) + 1) + β * (p : ℚ) ^ r) *
        ((β * (p : ℚ) ^ r * NumberTheory.ratPochhammer (β * (p : ℚ) ^ r + 1) m) ^ 3 *
          NumberTheory.ratPochhammer (1 / 2) (m + 1)) =
        (2 * ((m : ℚ) + 1) * β ^ 3 * (p : ℚ) ^ (3 * r) +
          β ^ 4 * (p : ℚ) ^ (4 * r)) *
          (NumberTheory.ratPochhammer (1 + β * (p : ℚ) ^ r) m ^ 3 *
            NumberTheory.ratPochhammer (1 / 2) (m + 1)) := by
      have hcomm : β * (p : ℚ) ^ r + 1 = 1 + β * (p : ℚ) ^ r := add_comm _ _
      rw [hcomm, ← hp3r, ← hp4r]
      ring
    rw [hnum_eq]
    field_simp [h1_ne, hh_ne, hm1_ne]
    ring
  have hA_congr : ∀ k : ℕ, 1 ≤ k → k ≤ p ^ r - 1 →
      Rat.QModEq p
        (NumberTheory.ratPochhammer (1 + β * (p : ℚ) ^ r) (k - 1) /
          NumberTheory.ratPochhammer 1 (k - 1)) 1 := by
    intro k hk1 hkr
    rw [NumberTheory.ratPochhammer_eq_prod_range, NumberTheory.ratPochhammer_eq_prod_range,
      ← Finset.prod_div_distrib]
    refine (Rat.QModEq.prod (g := fun _ ↦ (1 : ℚ)) (Finset.range (k - 1))
        (fun j hj ↦ ?_) (fun j hj ↦ ?_)).trans (by simp)
    · have hj_lt : j < k - 1 := Finset.mem_range.mp hj
      have hj1 : 1 ≤ j + 1 := by omega
      have hjr : j + 1 < p ^ r := by omega
      have hv_le := multiplicity_lt_of_pos_of_lt (p := p) hj1 hjr
      have hterm_eq : (1 + β * (p : ℚ) ^ r + (j : ℚ)) / (1 + (j : ℚ)) - 1 =
          β * ((p : ℚ) ^ r / ((j + 1 : ℕ) : ℚ)) := by
        have hj0 : (1 : ℚ) + (j : ℚ) ≠ 0 := by positivity
        push_cast; field_simp [hj0]; ring
      have hdiv_mod : Rat.QModEq (p ^ 1) ((p : ℚ) ^ r / ((j + 1 : ℕ) : ℚ)) 0 := by
        refine qModEq_prime_pow_zero_of_le_padicValRat (Or.inr ?_)
        rw [padicValRat.div (pow_ne_zero r hp0) (Nat.cast_ne_zero.mpr (by omega)),
          padicValRat.pow (p : ℚ), padicValRat.self hp.out.one_lt, padicValRat.of_nat]
        simp only [mul_one]
        omega
      have hdiff_mod : Rat.QModEq p ((1 + β * (p : ℚ) ^ r + (j : ℚ)) / (1 + (j : ℚ)) - 1) 0 := by
        rw [hterm_eq, ← mul_zero β]
        exact Rat.QModEq.mul_left hβ_int (by simpa only [pow_one] using hdiv_mod)
      have h1_mod := hdiff_mod.add (Rat.QModEq.refl p (1 : ℚ))
      rw [sub_add_cancel, zero_add] at h1_mod
      exact h1_mod.isModIntegral_left (Rat.isModIntegral_one p)
    · have hj_lt : j < k - 1 := Finset.mem_range.mp hj
      have hj1 : 1 ≤ j + 1 := by omega
      have hjr : j + 1 < p ^ r := by omega
      have hv_le := multiplicity_lt_of_pos_of_lt (p := p) hj1 hjr
      have hterm_eq : (1 + β * (p : ℚ) ^ r + (j : ℚ)) / (1 + (j : ℚ)) - 1 =
          β * ((p : ℚ) ^ r / ((j + 1 : ℕ) : ℚ)) := by
        have hj0 : (1 : ℚ) + (j : ℚ) ≠ 0 := by positivity
        push_cast; field_simp [hj0]; ring
      have hdiv_mod : Rat.QModEq (p ^ 1) ((p : ℚ) ^ r / ((j + 1 : ℕ) : ℚ)) 0 := by
        refine qModEq_prime_pow_zero_of_le_padicValRat (Or.inr ?_)
        rw [padicValRat.div (pow_ne_zero r hp0) (Nat.cast_ne_zero.mpr (by omega)),
          padicValRat.pow (p : ℚ), padicValRat.self hp.out.one_lt, padicValRat.of_nat]
        simp only [mul_one]
        omega
      have hdiff_mod : Rat.QModEq p ((1 + β * (p : ℚ) ^ r + (j : ℚ)) / (1 + (j : ℚ)) - 1) 0 := by
        rw [hterm_eq, ← mul_zero β]
        exact Rat.QModEq.mul_left hβ_int (by simpa only [pow_one] using hdiv_mod)
      have h1_mod := hdiff_mod.add (Rat.QModEq.refl p (1 : ℚ))
      simpa using h1_mod
  have hB_factor_congr : ∀ j : ℕ, j < p ^ r - 1 → j ≠ (p ^ r - 1) / 2 →
      Rat.QModEq p ((1 / 2 + (j : ℚ)) / (1 / 2 + β * (p : ℚ) ^ r + (j : ℚ))) 1 := by
    intro j hjr hj_ne
    have h2j1_lt : 2 * j + 1 < 2 * p ^ r := by omega
    have h2j1_ne : 2 * j + 1 ≠ p ^ r := by omega
    have hnot_dvd_pr : ¬ p ^ r ∣ 2 * j + 1 := by
      rintro ⟨q, hq⟩
      have hq_lt : q < 2 := by nlinarith [show 0 < p ^ r from Nat.one_le_pow r p hp.out.pos]
      rcases (by omega : q = 0 ∨ q = 1) with rfl | rfl <;> omega
    have hv_le : multiplicity p (2 * j + 1) ≤ r - 1 := by
      by_contra hge
      exact hnot_dvd_pr
        (dvd_trans (Nat.pow_dvd_pow p (by omega : r ≤ multiplicity p (2 * j + 1)))
          (pow_multiplicity_dvd p (2 * j + 1)))
    have hhalf_eq : 1 / 2 + (j : ℚ) = ((2 * j + 1 : ℕ) : ℚ) / 2 := by push_cast; ring
    have hval_half : padicValRat p (1 / 2 + (j : ℚ)) = (multiplicity p (2 * j + 1) : ℤ) := by
      rw [hhalf_eq, padicValRat.div (Nat.cast_ne_zero.mpr (by omega)) (by norm_num),
        padicValRat.of_nat]
      have hv2 : padicValRat p (2 : ℚ) = 0 := by
        have : (2 : ℚ) = ((2 : ℕ) : ℚ) := rfl
        have hnot2 : ¬ p ∣ 2 := fun h2 ↦ by
          have := hp.out.two_le
          have : p ≤ 2 := Nat.le_of_dvd (by decide) h2
          omega
        rw [this, padicValRat.of_nat, Nat.multiplicity_eq_zero_iff.mpr (Or.inr (Or.inr hnot2)),
          Nat.cast_zero]
      rw [hv2, sub_zero]
    set y : ℚ := 1 / 2 + (j : ℚ)
    have hy_pos : 0 < y := by dsimp only [y]; positivity
    have hy_ne : y ≠ 0 := hy_pos.ne'
    have hden_pos : 0 < y + β * (p : ℚ) ^ r := by positivity
    have hden_ne : y + β * (p : ℚ) ^ r ≠ 0 := hden_pos.ne'
    have hdiff : (1 / 2 + (j : ℚ)) / (1 / 2 + β * (p : ℚ) ^ r + (j : ℚ)) - 1 =
        -(β * (p : ℚ) ^ r / (y + β * (p : ℚ) ^ r)) := by
      dsimp only [y]; field_simp [hden_ne]; ring
    have hmod1 : Rat.QModEq (p ^ 1)
        ((1 / 2 + (j : ℚ)) / (1 / 2 + β * (p : ℚ) ^ r + (j : ℚ))) 1 := by
      rw [Rat.qModEq_prime_pow_iff_padicValRat (m := 1) le_rfl]
      right
      rw [hdiff, padicValRat.neg]
      have hnum_ne : β * (p : ℚ) ^ r ≠ 0 := mul_ne_zero hβ0 hpr0
      rw [padicValRat.div hnum_ne hden_ne, padicValRat.mul hβ0 hpr0,
        padicValRat.pow (p : ℚ), padicValRat.self hp.out.one_lt]
      have hβ_val : 0 ≤ padicValRat p β := by
        by_contra hlt
        have hp_den : p ∣ β.den := by
          by_contra hnd
          have hval_num : padicValRat p (β.num : ℚ) = (multiplicity p β.num.natAbs : ℤ) := by
            rcases Int.natAbs_eq β.num with hpos | hneg
            · have hq_eq : (β.num : ℚ) = ((β.num.natAbs : ℕ) : ℚ) :=
                congrArg (Int.cast : ℤ → ℚ) hpos
              rw [hq_eq, padicValRat.of_nat]
            · have hq_eq : (β.num : ℚ) = -((β.num.natAbs : ℕ) : ℚ) := by
                have := congrArg (Int.cast : ℤ → ℚ) hneg
                simpa using this
              rw [hq_eq, padicValRat.neg, padicValRat.of_nat]
          have hval_eq : padicValRat p β =
              (multiplicity p β.num.natAbs : ℤ) - (multiplicity p β.den : ℤ) := by
            conv_lhs => rw [← Rat.num_div_den β]
            rw [padicValRat.div (Int.cast_ne_zero.mpr (Rat.num_ne_zero.mpr hβ0))
              (Nat.cast_ne_zero.mpr β.den_nz), hval_num, padicValRat.of_nat]
          have hden0 : multiplicity p β.den = 0 :=
            Nat.multiplicity_eq_zero_iff.mpr (Or.inr (Or.inr hnd))
          omega
        exact hp.out.not_dvd_one (hβ_int.gcd_eq_one ▸ Nat.dvd_gcd hp_den dvd_rfl)
      have hlt_val : padicValRat p y < padicValRat p (β * (p : ℚ) ^ r) := by
        rw [padicValRat.mul hβ0 hpr0, padicValRat.pow (p : ℚ), padicValRat.self hp.out.one_lt,
          hval_half]
        simp only [mul_one]
        have hv_le_z : (multiplicity p (2 * j + 1) : ℤ) ≤ (r : ℤ) - 1 := by omega
        omega
      rw [padicValRat.add_eq_of_lt hden_ne hy_ne hnum_ne hlt_val, hval_half]
      simp only [mul_one]
      have hv_le_z : (multiplicity p (2 * j + 1) : ℤ) ≤ (r : ℤ) - 1 := by omega
      omega
    simpa only [pow_one] using hmod1
  have hB_head_congr : ∀ k : ℕ, 1 ≤ k → k ≤ (p ^ r - 1) / 2 →
      Rat.QModEq p
        (NumberTheory.ratPochhammer (1 / 2) k /
          NumberTheory.ratPochhammer (1 / 2 + β * (p : ℚ) ^ r) k) 1 := by
    intro k hk1 hk_half
    rw [NumberTheory.ratPochhammer_eq_prod_range, NumberTheory.ratPochhammer_eq_prod_range,
      ← Finset.prod_div_distrib]
    refine (Rat.QModEq.prod (g := fun _ ↦ (1 : ℚ)) (Finset.range k)
        (fun j hj ↦ ?_) (fun j hj ↦ ?_)).trans (by simp)
    · have hj_lt : j < k := Finset.mem_range.mp hj
      exact (hB_factor_congr j (by omega) (by omega)).isModIntegral_left
        (Rat.isModIntegral_one p)
    · have hj_lt : j < k := Finset.mem_range.mp hj
      exact hB_factor_congr j (by omega) (by omega)
  have hB_tail_congr : ∀ k : ℕ, (p ^ r + 1) / 2 ≤ k → k ≤ p ^ r - 1 →
      Rat.QModEq p
        (NumberTheory.ratPochhammer (1 / 2) k /
          NumberTheory.ratPochhammer (1 / 2 + β * (p : ℚ) ^ r) k)
        (1 / (2 * β + 1)) := by
    intro k hk_low hk_high
    rw [NumberTheory.ratPochhammer_eq_prod_range, NumberTheory.ratPochhammer_eq_prod_range,
      ← Finset.prod_div_distrib]
    set j₀ : ℕ := (p ^ r - 1) / 2
    have hj₀_mem : j₀ ∈ Finset.range k := Finset.mem_range.mpr (by omega)
    rw [← Finset.mul_prod_erase (Finset.range k) _ hj₀_mem]
    have hj₀_q : (j₀ : ℚ) = ((p : ℚ) ^ r - 1) / 2 := by
      have hnat : 2 * j₀ + 1 = p ^ r := by omega
      have hq : 2 * (j₀ : ℚ) + 1 = (p : ℚ) ^ r := by exact_mod_cast hnat
      linarith
    have hj₀_val : (1 / 2 + (j₀ : ℚ)) / (1 / 2 + β * (p : ℚ) ^ r + (j₀ : ℚ)) =
        1 / (2 * β + 1) := by
      rw [hj₀_q]
      have hden_eq : (1 : ℚ) / 2 + β * (p : ℚ) ^ r + ((p : ℚ) ^ r - 1) / 2 =
          (p : ℚ) ^ r * (2 * β + 1) / 2 := by ring
      rw [hden_eq]
      have hne2 : 2 * β + 1 ≠ 0 := by positivity
      field_simp [hpr0, hne2]
      ring
    have herase : Rat.QModEq p
        (∏ j ∈ (Finset.range k).erase j₀,
          ((1 / 2 + (j : ℚ)) / (1 / 2 + β * (p : ℚ) ^ r + (j : ℚ)))) 1 := by
      refine (Rat.QModEq.prod (g := fun _ ↦ (1 : ℚ)) ((Finset.range k).erase j₀)
          (fun j hj ↦ ?_) (fun j hj ↦ ?_)).trans (by simp)
      · have hj_ne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
        have hj_lt : j < k := Finset.mem_range.mp (Finset.mem_erase.mp hj).2
        exact (hB_factor_congr j (by omega) hj_ne).isModIntegral_left (Rat.isModIntegral_one p)
      · have hj_ne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
        have hj_lt : j < k := Finset.mem_range.mp (Finset.mem_erase.mp hj).2
        exact hB_factor_congr j (by omega) hj_ne
    rw [hj₀_val]
    have hmul := Rat.QModEq.mul h2β1_inv_int (Rat.isModIntegral_one p)
      (Rat.QModEq.refl p (1 / (2 * β + 1))) herase
    simpa only [mul_one] using hmul
  have hstep_congr : ∀ k : ℕ, 1 ≤ k → k ≤ p ^ r - 1 → ∀ C : ℚ, Rat.IsModIntegral p C →
      Rat.QModEq p
        (NumberTheory.ratPochhammer (1 / 2) k /
          NumberTheory.ratPochhammer (1 / 2 + β * (p : ℚ) ^ r) k) C →
      Rat.QModEq (p ^ (r + 3)) (wzF (β * (p : ℚ) ^ r) k)
        (2 * β ^ 3 * (p : ℚ) ^ (3 * r) * C * ((1 : ℚ) / (k : ℚ) ^ 2)) := by
    intro k hk1 hkr C hC_int hB_mod
    have hv_le := multiplicity_lt_of_pos_of_lt (p := p) hk1 (by omega : k < p ^ r)
    have hA_mod := hA_congr k hk1 hkr
    have hA_int : Rat.IsModIntegral p
        (NumberTheory.ratPochhammer (1 + β * (p : ℚ) ^ r) (k - 1) /
          NumberTheory.ratPochhammer 1 (k - 1)) :=
      hA_mod.isModIntegral_left (Rat.isModIntegral_one p)
    have hA3_mod : Rat.QModEq p
        ((NumberTheory.ratPochhammer (1 + β * (p : ℚ) ^ r) (k - 1) /
          NumberTheory.ratPochhammer 1 (k - 1)) ^ 3) 1 := by
      simpa only [one_pow] using Rat.QModEq.pow hA_int hA_mod 3
    have hAB_mod : Rat.QModEq p
        ((NumberTheory.ratPochhammer (1 + β * (p : ℚ) ^ r) (k - 1) /
          NumberTheory.ratPochhammer 1 (k - 1)) ^ 3 *
          (NumberTheory.ratPochhammer (1 / 2) k /
            NumberTheory.ratPochhammer (1 / 2 + β * (p : ℚ) ^ r) k)) C := by
      have hm := Rat.QModEq.mul (hA_int.pow 3) hC_int hA3_mod hB_mod
      simpa only [one_mul] using hm
    have hAB_int : Rat.IsModIntegral p
        ((NumberTheory.ratPochhammer (1 + β * (p : ℚ) ^ r) (k - 1) /
          NumberTheory.ratPochhammer 1 (k - 1)) ^ 3 *
          (NumberTheory.ratPochhammer (1 / 2) k /
            NumberTheory.ratPochhammer (1 / 2 + β * (p : ℚ) ^ r) k)) :=
      hAB_mod.isModIntegral_left hC_int
    have hp4_mod : Rat.QModEq (p ^ (r + 3))
        (β ^ 4 * ((p : ℚ) ^ (4 * r) / (k : ℚ) ^ 3) *
          ((NumberTheory.ratPochhammer (1 + β * (p : ℚ) ^ r) (k - 1) /
            NumberTheory.ratPochhammer 1 (k - 1)) ^ 3 *
            (NumberTheory.ratPochhammer (1 / 2) k /
              NumberTheory.ratPochhammer (1 / 2 + β * (p : ℚ) ^ r) k))) 0 := by
      have hdiv_mod : Rat.QModEq (p ^ (r + 3)) ((p : ℚ) ^ (4 * r) / (k : ℚ) ^ 3) 0 := by
        refine qModEq_prime_pow_zero_of_le_padicValRat (Or.inr ?_)
        rw [padicValRat.div (pow_ne_zero (4 * r) hp0)
            (pow_ne_zero 3 (Nat.cast_ne_zero.mpr (by omega))),
          padicValRat.pow (p : ℚ), padicValRat.pow (k : ℚ),
          padicValRat.self hp.out.one_lt, padicValRat.of_nat]
        simp only [mul_one]
        omega
      have hrest_int : Rat.IsModIntegral (p ^ (r + 3))
          (β ^ 4 * ((NumberTheory.ratPochhammer (1 + β * (p : ℚ) ^ r) (k - 1) /
            NumberTheory.ratPochhammer 1 (k - 1)) ^ 3 *
            (NumberTheory.ratPochhammer (1 / 2) k /
              NumberTheory.ratPochhammer (1 / 2 + β * (p : ℚ) ^ r) k))) :=
        isModIntegral_prime_pow_of_prime ((hβ_int.pow 4).mul hAB_int) (r + 3)
      have hm := Rat.QModEq.mul_left hrest_int hdiv_mod
      rw [mul_zero] at hm
      exact hm.congr (by ring) rfl
    have hcoeff_int : Rat.IsModIntegral p
        (2 * β ^ 3 * ((p : ℚ) ^ (2 * r - 2) / (k : ℚ) ^ 2)) := by
      have hdiv_int : Rat.IsModIntegral p ((p : ℚ) ^ (2 * r - 2) / (k : ℚ) ^ 2) := by
        refine isModIntegral_of_nonneg_padicValRat (Or.inr ?_)
        rw [padicValRat.div (pow_ne_zero (2 * r - 2) hp0)
            (pow_ne_zero 2 (Nat.cast_ne_zero.mpr (by omega))),
          padicValRat.pow (p : ℚ), padicValRat.pow (k : ℚ),
          padicValRat.self hp.out.one_lt, padicValRat.of_nat]
        simp only [mul_one]
        omega
      exact ((Rat.isModIntegral_natCast p 2).mul (hβ_int.pow 3)).mul hdiv_int
    have hp3_mod : Rat.QModEq (p ^ (r + 3))
        (2 * β ^ 3 * ((p : ℚ) ^ (3 * r) / (k : ℚ) ^ 2) *
          ((NumberTheory.ratPochhammer (1 + β * (p : ℚ) ^ r) (k - 1) /
            NumberTheory.ratPochhammer 1 (k - 1)) ^ 3 *
            (NumberTheory.ratPochhammer (1 / 2) k /
              NumberTheory.ratPochhammer (1 / 2 + β * (p : ℚ) ^ r) k)))
        (2 * β ^ 3 * (p : ℚ) ^ (3 * r) * C * ((1 : ℚ) / (k : ℚ) ^ 2)) := by
      have h1 : Rat.QModEq (p ^ 1)
          (2 * β ^ 3 * ((p : ℚ) ^ (2 * r - 2) / (k : ℚ) ^ 2) *
            ((NumberTheory.ratPochhammer (1 + β * (p : ℚ) ^ r) (k - 1) /
              NumberTheory.ratPochhammer 1 (k - 1)) ^ 3 *
              (NumberTheory.ratPochhammer (1 / 2) k /
                NumberTheory.ratPochhammer (1 / 2 + β * (p : ℚ) ^ r) k)))
          (2 * β ^ 3 * ((p : ℚ) ^ (2 * r - 2) / (k : ℚ) ^ 2) * C) := by
        rw [pow_one]
        exact Rat.QModEq.mul_left hcoeff_int hAB_mod
      have hscaled := h1.mul_prime_pow_modulus (k := r + 2) le_rfl
      refine hscaled.congr ?_ ?_
      · have hpow_eq : (p : ℚ) ^ (r + 2) * (p : ℚ) ^ (2 * r - 2) = (p : ℚ) ^ (3 * r) := by
          rw [← pow_add]; congr 1; omega
        linear_combination (2 * β ^ 3 *
          ((NumberTheory.ratPochhammer (1 + β * (p : ℚ) ^ r) (k - 1) /
            NumberTheory.ratPochhammer 1 (k - 1)) ^ 3 *
            (NumberTheory.ratPochhammer (1 / 2) k /
              NumberTheory.ratPochhammer (1 / 2 + β * (p : ℚ) ^ r) k)) / (k : ℚ) ^ 2) * hpow_eq
      · have hpow_eq : (p : ℚ) ^ (r + 2) * (p : ℚ) ^ (2 * r - 2) = (p : ℚ) ^ (3 * r) := by
          rw [← pow_add]; congr 1; omega
        linear_combination (2 * β ^ 3 * C / (k : ℚ) ^ 2) * hpow_eq
    rw [hterm_decomp k hk1 hkr]
    exact (hp3_mod.add hp4_mod).congr rfl (by ring)
  refine (Rat.QModEq.sum (Finset.Icc 1 ((p ^ r - 1) / 2)) fun k hk ↦ ?_).add
    (Rat.QModEq.sum (Finset.Icc ((p ^ r + 1) / 2) (p ^ r - 1)) fun k hk ↦ ?_)
  · simp only [Finset.mem_Icc] at hk
    refine (hstep_congr k hk.1 (by omega) 1 (Rat.isModIntegral_one p)
      (hB_head_congr k hk.1 hk.2)).congr rfl ?_
    ring
  · simp only [Finset.mem_Icc] at hk
    refine (hstep_congr k (by omega) hk.2 (1 / (2 * β + 1)) h2β1_inv_int
      (hB_tail_congr k hk.1 hk.2)).congr rfl ?_
    ring

/-- **Lemma 3.3**: under the conditions of Theorem 1.1,
$$\sum_{k=0}^{p^r - 1} F(\alpha^{*_r} p^r, k) \equiv \alpha^{*_r} p^r \pmod{p^{r+3}}.$$ -/
theorem sum_wzF_dworkDash_mul_prime_pow_modEq {c d s p r : ℕ} [hp : Fact p.Prime] (hd : 2 ≤ d)
    (hc1 : 1 ≤ c) (hcd : c ≤ d) (hs1 : 1 ≤ s) (hsd : s ≤ d)
    (hcs : Nat.Coprime (c * s) d) (hp5 : 5 ≤ p) (hps : p ≡ s [MOD d]) (hr : 1 ≤ r)
    (hnondeg : ¬ Rat.QModEq p
      (dworkDashRatIter p r (1 / 2 + (c : ℚ) / (d : ℚ)) *
        (1 / 2 + dworkDashRatIter p r ((c : ℚ) / (d : ℚ)))) 0) :
    let α := (c : ℚ) / (d : ℚ)
    Rat.QModEq (p ^ (r + 3))
      (∑ k ∈ Finset.range (p ^ r), wzF (dworkDashRatIter p r α * (p : ℚ) ^ r) k)
      (dworkDashRatIter p r α * (p : ℚ) ^ r) := by
  intro α
  have haux := sum_wzF_dworkDash_mul_prime_pow_modEq_aux hd hc1 hcd hs1 hsd hcs
    (by omega : p ≠ 2) hps hr hnondeg
  dsimp only at haux
  have hharm := prime_pow_sq_mul_quadraticHarmonic_modEq_zero (p := p) (r := r) hp5 hr
  have hs_cop : Nat.Coprime s d := Nat.Coprime.coprime_mul_left hcs
  have hpd : Nat.Coprime p d := by
    rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, hps, ← Nat.gcd_rec, Nat.gcd_comm]
    exact hs_cop
  have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set β : ℚ := dworkDashRatIter p r α
  have hβ_int : Rat.IsModIntegral p β := by
    dsimp only [β, α]
    rw [dworkDashRatIter_div_eq hd hc1 hcd hs1 hsd hcs hps r]
    exact (Rat.isModIntegral_and_dvd_num_of_eq_div (by omega) hpd.symm rfl).1
  have hβ_pos : 0 < β := dworkDashRatIter_alpha_pos hd hc1 hcd hs1 hsd hcs hps
  have h2β1_inv_int : Rat.IsModIntegral p (1 / (2 * β + 1)) := by
    have hp_not_dvd_2d : ¬ p ∣ 2 * d := by
      intro hdvd
      rcases hp.out.dvd_mul.mp hdvd with h2 | hd_dvd
      · have : p ≤ 2 := Nat.le_of_dvd (by decide) h2; omega
      · exact hp.out.not_dvd_one (hpd.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hd_dvd)
    have hiter_int : Rat.IsModIntegral p (dworkDashRatIter p r (1 / 2 + α)) := by
      have hint0 : Rat.IsModIntegral p (1 / 2 + α) := by
        have heq : 1 / 2 + α = ((d + 2 * c : ℕ) : ℚ) / ((2 * d : ℕ) : ℚ) := by
          dsimp only [α]; push_cast; field_simp [hd0]
        exact (Rat.isModIntegral_and_dvd_num_of_eq_div (by omega)
          (hp.out.coprime_iff_not_dvd.mpr hp_not_dvd_2d).symm heq).1
      exact dworkDashRatIter_isModIntegral (hp.out.coprime_iff_not_dvd.mp hint0.symm) r
    have hnot_zero : ¬ Rat.QModEq p (1 / 2 + β) 0 := by
      intro hz
      have hmul0 := Rat.QModEq.mul_left hiter_int hz
      rw [mul_zero] at hmul0
      exact hnondeg hmul0
    have hhalf2 : Rat.IsModIntegral p (1 / 2 : ℚ) := by
      have hcop2 : Nat.Coprime 2 p :=
        (hp.out.coprime_iff_not_dvd.mpr fun h2 ↦ by
          have : p ≤ 2 := Nat.le_of_dvd (by decide) h2; omega).symm
      exact (Rat.isModIntegral_and_dvd_num_of_eq_div (by omega) hcop2
        (show (1 / 2 : ℚ) = ((1 : ℤ) : ℚ) / ((2 : ℕ) : ℚ) by norm_num)).1
    have hinv_half := isModIntegral_inv_of_not_qModEq_zero (hhalf2.add hβ_int) hnot_zero
    have heq : 1 / (2 * β + 1) = (1 / 2 : ℚ) * (1 / (1 / 2 + β)) := by
      have h1 : 1 / 2 + β ≠ 0 := by positivity
      have h2 : 2 * β + 1 ≠ 0 := by positivity
      field_simp [h1, h2]
      ring
    rw [heq]
    exact hhalf2.mul hinv_half
  have h1_pr : Rat.QModEq (p ^ (r + 3))
      ((p : ℚ) ^ (3 * r) * NumberTheory.quadraticHarmonic (p ^ r - 1)) 0 := by
    have hm := hharm.1.mul_prime_pow_modulus (k := r) (m := 3) (by omega)
    refine hm.congr ?_ (by simp)
    have hpow_eq : (p : ℚ) ^ r * (p : ℚ) ^ (2 * r) = (p : ℚ) ^ (3 * r) := by
      rw [← pow_add]; congr 1; omega
    linear_combination NumberTheory.quadraticHarmonic (p ^ r - 1) * hpow_eq
  have h2_pr : Rat.QModEq (p ^ (r + 3))
      ((p : ℚ) ^ (3 * r) * NumberTheory.quadraticHarmonic ((p ^ r - 1) / 2)) 0 := by
    have hm := hharm.2.mul_prime_pow_modulus (k := r) (m := 3) (by omega)
    refine hm.congr ?_ (by simp)
    have hpow_eq : (p : ℚ) ^ r * (p : ℚ) ^ (2 * r) = (p : ℚ) ^ (3 * r) := by
      rw [← pow_add]; congr 1; omega
    linear_combination NumberTheory.quadraticHarmonic ((p ^ r - 1) / 2) * hpow_eq
  have ht1 : Rat.QModEq (p ^ (r + 3))
      (2 * β ^ 3 * (p : ℚ) ^ (3 * r) * NumberTheory.quadraticHarmonic ((p ^ r - 1) / 2)) 0 := by
    have hc1 := isModIntegral_prime_pow_of_prime
      ((Rat.isModIntegral_natCast p 2).mul (hβ_int.pow 3)) (r + 3)
    have hm := Rat.QModEq.mul_left hc1 h2_pr
    rw [mul_zero] at hm
    exact hm.congr (by ring) rfl
  have ht2 : Rat.QModEq (p ^ (r + 3))
      ((2 * β ^ 3 * (p : ℚ) ^ (3 * r) / (2 * β + 1)) *
        (NumberTheory.quadraticHarmonic (p ^ r - 1) -
          NumberTheory.quadraticHarmonic ((p ^ r - 1) / 2))) 0 := by
    have hdiff := h1_pr.sub h2_pr
    rw [sub_zero] at hdiff
    have hc : Rat.IsModIntegral (p ^ (r + 3)) (2 * β ^ 3 * (1 / (2 * β + 1))) :=
      isModIntegral_prime_pow_of_prime
        (((Rat.isModIntegral_natCast p 2).mul (hβ_int.pow 3)).mul h2β1_inv_int) (r + 3)
    have hm := Rat.QModEq.mul_left hc hdiff
    rw [mul_zero] at hm
    exact hm.congr (by ring) rfl
  refine haux.trans ?_
  have hzero := ((Rat.QModEq.refl (p ^ (r + 3)) (β * (p : ℚ) ^ r)).add ht1).add ht2
  simpa only [add_zero] using hzero

end Papers.arxiv_2602_13001
