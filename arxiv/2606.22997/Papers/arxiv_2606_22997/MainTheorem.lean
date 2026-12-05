module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dakai Guo, Ruichen Qiu, Yichuan Cao, Ruyong
   Feng, Xiao-Shan Gao, "A Greatest Common Divisor Criterion of Certain Binomial Coefficients",
   arXiv:2606.22997, https://arxiv.org/abs/2606.22997. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Defs
public import Papers.arxiv_2606_22997.DigitBox
public import Papers.arxiv_2606_22997.Preliminaries

import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Data.Nat.Log
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-!
# Zero-Run Lemma, Primary Criterion, and Main Theorem

This module completes the proof of the binomial greatest common divisor criterion for
$D(k) = \gcd_{2 \le q \le k+1} \binom{qk}{k}$ by establishing the carry-free digit-box
equivalences, the zero-run lemma, the $p$-primary criterion, the main theorem for $D(k) = 1$,
and the equivalence with the benchmark predicates `GCDCondition` and `PrimePowerCondition`.

## Main declarations

- `noCarry_iff_mem_box`, `not_dvd_choose_iff_no_carry`, `not_dvd_choose_iff_mem_box`:
  equivalences relating $p \nmid \binom{m + x}{m}$, carry-free base-$p$ addition, and
  membership of $x \bmod p^L$ in `digitBox p L (p ^ L - 1 - m)`.
- `zero_run`: if $p \nmid m + 1$, $\gcd(M, p) = 1$, $p^{L-1} \le m < p^L$, and
  $p \mid \binom{m + tM}{m}$ for $1 \le t \le m$, then $M \equiv -1 \pmod{p^L}$.
- `primary_criterion`: for $n \ge 2$ and $p^a \parallel n$ with $n = p^a b$ and $p \nmid b$,
  $p \mid D(n - 1)$ if and only if $b \le p^a$.
- `a080170`: for $k \ge 2$, $D(k) = 1$ if and only if $(k + 1) / \mathrm{ppart}(k + 1) >
  \mathrm{ppart}(k + 1)$.
- `gcdCondition_iff_primePowerCondition`: benchmark equivalence `GCDCondition k` iff
  `PrimePowerCondition (k + 1)` for $k \ge 2$.
- `example_D_five` and `example_a080170_29`: concrete witness checks at $k = 5$ and $k = 29$.

## Source correspondence

Formalizes material from Sections 1, 2.4, 2.5, 2.6, 3.1, 3.3, and 3.4 of
`main.tex` (arXiv:2606.22997):
- `noCarry_iff_mem_box`, `not_dvd_choose_iff_no_carry`, `not_dvd_choose_iff_mem_box`:
  digit-box and carry conversions in Section 2.4 and Section 3.3.
- `zero_run`: Lemma `lem:zero-run` (Section 2.4, Section 3.3).
- `primary_criterion`: Lemma `lem:primary` (Section 2.5, Section 3.4).
- `a080170`: Theorem `thm:a080170` (Section 1, Section 2.6, Section 3.4).
- `gcdCondition_iff_primePowerCondition`: benchmark statement in Section 3.1 and Section 3.4.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_22997

/-! ### Carry-free addition and digit-box equivalences -/

private theorem sub_one_sub_digit {p L m i : ℕ} (hp : 0 < p) (hm : m < p ^ L) (hi : i < L) :
    (p ^ L - 1 - m) / p ^ i % p = p - 1 - m / p ^ i % p := by
  induction L generalizing m i with
  | zero => omega
  | succ L ih =>
    have hP : p ^ (L + 1) = p ^ L * p := pow_succ p L
    have hP' : p ^ (L + 1) = p * p ^ L := pow_succ' p L
    have hPL : 1 ≤ p ^ L := pow_pos hp L
    have hPpL : p ≤ p * p ^ L := Nat.le_mul_of_pos_right p hPL
    set q := m / p
    set r := m % p
    have hq : q < p ^ L := (Nat.div_lt_iff_lt_mul hp).mpr (by rwa [← hP])
    have hr : r < p := Nat.mod_lt m hp
    have hdecomp : p ^ (L + 1) - 1 - m = p * (p ^ L - 1 - q) + (p - 1 - r) := by
      have hm_eq : m = p * q + r := (Nat.div_add_mod m p).symm
      have h1 : q + (p ^ L - 1 - q) = p ^ L - 1 := by omega
      have h2 : r + (p - 1 - r) = p - 1 := by omega
      have h3 : p * (p ^ L - 1) + (p - 1) = p ^ (L + 1) - 1 := by
        rw [hP', Nat.mul_sub_left_distrib, mul_one]
        omega
      have h4 : m + (p * (p ^ L - 1 - q) + (p - 1 - r)) = p ^ (L + 1) - 1 := by
        calc
          m + (p * (p ^ L - 1 - q) + (p - 1 - r))
              = p * (q + (p ^ L - 1 - q)) + (r + (p - 1 - r)) := by rw [hm_eq]; ring
          _ = p * (p ^ L - 1) + (p - 1) := by rw [h1, h2]
          _ = p ^ (L + 1) - 1 := h3
      omega
    rw [hdecomp]
    rcases i with _ | j
    · simp only [pow_zero, Nat.div_one]
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    · have hj : j < L := Nat.succ_lt_succ_iff.mp hi
      have hpj : p ^ (j + 1) = p * p ^ j := pow_succ' p j
      rw [hpj, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
      have hdiv_lhs : (p * (p ^ L - 1 - q) + (p - 1 - r)) / p = p ^ L - 1 - q := by
        rw [Nat.mul_add_div hp, Nat.div_eq_of_lt (by omega), add_zero]
      rw [hdiv_lhs]
      exact ih hq hj

private theorem add_mod_pow_div_mod {p L m x i : ℕ} (hp : 0 < p) (hi : i < L) :
    (m + x) / p ^ i % p = (m + x % p ^ L) / p ^ i % p := by
  have hx : x = p ^ L * (x / p ^ L) + x % p ^ L := (Nat.div_add_mod x (p ^ L)).symm
  have hsplit : p ^ L = p ^ i * p ^ (L - i) := by
    rw [← pow_add, Nat.add_sub_of_le (le_of_lt hi)]
  have hsum : m + x = (m + x % p ^ L) + p ^ i * (p ^ (L - i) * (x / p ^ L)) := by
    calc
      m + x = m + (p ^ L * (x / p ^ L) + x % p ^ L) := by rw [← hx]
      _ = (m + x % p ^ L) + (p ^ i * p ^ (L - i)) * (x / p ^ L) := by rw [hsplit]; ring
      _ = (m + x % p ^ L) + p ^ i * (p ^ (L - i) * (x / p ^ L)) := by ring
  rw [hsum, Nat.add_mul_div_left _ _ (pow_pos hp i)]
  have hpow : p ^ (L - i) = p * p ^ (L - i - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ L - i)]
  rw [hpow, mul_assoc, Nat.add_mul_mod_self_left]

private theorem digit_le_add_iff_add_lt {p L m r : ℕ} (hp : 0 < p) :
    (∀ i < L, m / p ^ i % p ≤ (m + r) / p ^ i % p) ↔
      ∀ i < L, m / p ^ i % p + r / p ^ i % p < p := by
  induction L generalizing m r with
  | zero => simp
  | succ L ih =>
    have hm0 : m % p < p := Nat.mod_lt m hp
    have hr0 : r % p < p := Nat.mod_lt r hp
    have hbit0 : m % p ≤ (m + r) % p ↔ m % p + r % p < p := by
      rw [Nat.add_mod m r p]
      constructor
      · intro hle
        by_contra! hge
        have hmod : (m % p + r % p) % p = m % p + r % p - p := by
          rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
        omega
      · intro hlt
        rw [Nat.mod_eq_of_lt hlt]
        omega
    have hdiv_of_lt (hlt : m % p + r % p < p) : (m + r) / p = m / p + r / p := by
      have hm_eq : m = p * (m / p) + m % p := (Nat.div_add_mod m p).symm
      have hr_eq : r = p * (r / p) + r % p := (Nat.div_add_mod r p).symm
      have hsum : m + r = (m % p + r % p) + p * (m / p + r / p) := by
        calc
          m + r = (p * (m / p) + m % p) + (p * (r / p) + r % p) := by
            conv_lhs => rw [hm_eq, hr_eq]
          _ = (m % p + r % p) + p * (m / p + r / p) := by ring
      rw [hsum, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hlt, zero_add]
    constructor
    · intro h
      have h0 : m % p + r % p < p := hbit0.mp (by simpa using h 0 (Nat.zero_lt_succ L))
      have hdiv := hdiv_of_lt h0
      have htail : ∀ j < L, (m / p) / p ^ j % p ≤ (m / p + r / p) / p ^ j % p := by
        intro j hj
        have hstep := h (j + 1) (Nat.succ_lt_succ hj)
        simpa only [pow_succ', ← Nat.div_div_eq_div_mul, hdiv] using hstep
      have ih' := (ih (m := m / p) (r := r / p)).mp htail
      intro i hi
      rcases i with _ | j
      · simpa using h0
      · have hlt := ih' j (Nat.succ_lt_succ_iff.mp hi)
        simpa only [pow_succ', ← Nat.div_div_eq_div_mul] using hlt
    · intro h
      have h0 : m % p + r % p < p := by simpa using h 0 (Nat.zero_lt_succ L)
      have hdiv := hdiv_of_lt h0
      have htail : ∀ j < L, (m / p) / p ^ j % p + (r / p) / p ^ j % p < p := by
        intro j hj
        have hstep := h (j + 1) (Nat.succ_lt_succ hj)
        simpa only [pow_succ', ← Nat.div_div_eq_div_mul] using hstep
      have ih' := (ih (m := m / p) (r := r / p)).mpr htail
      intro i hi
      rcases i with _ | j
      · simpa using hbit0.mpr h0
      · have hle := ih' j (Nat.succ_lt_succ_iff.mp hi)
        simpa only [pow_succ', ← Nat.div_div_eq_div_mul, hdiv] using hle

/-- Carry-free base-`p` addition of `m < p ^ L` and `r < p ^ L` is equivalent to membership of `r`
in `digitBox p L (p ^ L - 1 - m)`. -/
theorem noCarry_iff_mem_box (p L m r : ℕ) (hp : p.Prime) (hL : 1 ≤ L) (hm : m < p ^ L)
    (hr : r < p ^ L) :
    (∀ i < L, m / p ^ i % p + r / p ^ i % p < p) ↔ r ∈ digitBox p L (p ^ L - 1 - m) := by
  obtain ⟨L', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : L ≠ 0)
  rw [mem_digitBox]
  refine ⟨fun h ↦ ⟨hr, fun i hi ↦ ?_⟩, fun ⟨_, h⟩ i hi ↦ ?_⟩
  · rw [sub_one_sub_digit hp.pos hm hi]
    have hlt := h i hi
    have hm_lt : m / p ^ i % p < p := Nat.mod_lt _ hp.pos
    omega
  · have hle := h i hi
    rw [sub_one_sub_digit hp.pos hm hi] at hle
    have hm_lt : m / p ^ i % p < p := Nat.mod_lt _ hp.pos
    omega

/-- Non-divisibility of `Nat.choose (m + x) m` by a prime `p` is equivalent to carry-free base-`p`
addition of `m` and `x % p ^ L` on the lowest `L` digits when `m < p ^ L`. -/
theorem not_dvd_choose_iff_no_carry (p L m x : ℕ) (hp : p.Prime) (hL : 1 ≤ L)
    (hm : m < p ^ L) :
    ¬ (p ∣ Nat.choose (m + x) m) ↔ ∀ i < L, m / p ^ i % p + (x % p ^ L) / p ^ i % p < p := by
  obtain ⟨L', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : L ≠ 0)
  rw [lucas_nonvanishing p hp (m + x) m]
  have hcut : (∀ i, m / p ^ i % p ≤ (m + x) / p ^ i % p) ↔
      ∀ i < L' + 1, m / p ^ i % p ≤ (m + x % p ^ (L' + 1)) / p ^ i % p := by
    constructor
    · intro h i hi
      rw [← add_mod_pow_div_mod hp.pos hi]
      exact h i
    · intro h i
      by_cases hi : i < L' + 1
      · rw [add_mod_pow_div_mod hp.pos hi]
        exact h i hi
      · have hmi : m < p ^ i := hm.trans_le (Nat.pow_le_pow_right hp.pos (by omega))
        rw [Nat.div_eq_of_lt hmi, Nat.zero_mod]
        exact Nat.zero_le _
  rw [hcut, digit_le_add_iff_add_lt hp.pos]

/-- Non-divisibility of `Nat.choose (m + x) m` by a prime `p` is equivalent to membership of
`x % p ^ L` in `digitBox p L (p ^ L - 1 - m)` when `m < p ^ L`. -/
theorem not_dvd_choose_iff_mem_box (p L m x : ℕ) (hp : p.Prime) (hL : 1 ≤ L)
    (hm : m < p ^ L) :
    ¬ (p ∣ Nat.choose (m + x) m) ↔ x % p ^ L ∈ digitBox p L (p ^ L - 1 - m) :=
  (not_dvd_choose_iff_no_carry p L m x hp hL hm).trans
    (noCarry_iff_mem_box p L m (x % p ^ L) hp hL hm (Nat.mod_lt x (pow_pos hp.pos L)))

/-! ### The zero-run lemma -/

/-- Zero-run lemma: if `p` is prime, `1 ≤ m`, `Nat.Coprime M p`, `¬ p ∣ m + 1`,
`p ^ (L - 1) ≤ m < p ^ L`, and `p ∣ Nat.choose (m + t * M) m` for every `t ∈ Finset.Icc 1 m`,
then `(M : ZMod (p ^ L)) = -1`. -/
theorem zero_run (p m M L : ℕ) (hp : p.Prime) (hm : 1 ≤ m) (hM : Nat.Coprime M p)
    (hm1 : ¬ (p ∣ m + 1)) (hLm : p ^ (L - 1) ≤ m) (hmL : m < p ^ L)
    (h : ∀ t ∈ Finset.Icc 1 m, p ∣ Nat.choose (m + t * M) m) :
    (M : ZMod (p ^ L)) = -1 := by
  set P := p ^ L
  have hP1 : 1 < P := by omega
  have hL : 1 ≤ L := by
    by_contra! hL0
    have hL_eq : L = 0 := by omega
    simp [P, hL_eq] at hP1
  have : NeZero P := ⟨by omega⟩
  have hP_div : P / p = p ^ (L - 1) := by
    dsimp only [P]
    conv_lhs => rw [← Nat.sub_add_cancel hL, pow_succ]
    rw [Nat.mul_div_cancel _ hp.pos]
  set c := P - 1 - m
  have hPL_pos : 1 ≤ p ^ (L - 1) := pow_pos hp.pos (L - 1)
  have hc_lt : c < P - P / p := by omega
  have hpc : ¬ p ∣ c := by
    intro hdvd
    have hpP : p ∣ P := dvd_pow_self p (by omega)
    have hm1_eq : m + 1 + c = P := by omega
    have : p ∣ m + 1 := (Nat.dvd_add_left hdvd).mp (hm1_eq ▸ hpP)
    exact hm1 this
  have hc0 : 0 < c := Nat.pos_of_ne_zero fun hc_eq ↦ hpc (hc_eq ▸ dvd_zero p)
  have hc_fac : c.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hpc
  have hnot_box : ∀ t ∈ Finset.Icc 1 m, (t * M) % P ∉ digitBox p L c := by
    intro t ht hmem
    have hdvd := h t ht
    exact ((not_dvd_choose_iff_mem_box p L m (t * M) hp hL hmL).mpr hmem) hdvd
  have hMP : Nat.Coprime M P := hM.pow_right L
  set u : ZMod P := (M : ZMod P)⁻¹
  set U : ℕ := u.val
  have hU_lt : U < P := u.val_lt
  have hMU_zmod : (M : ZMod P) * (U : ZMod P) = 1 := by
    simpa [U, u, Nat.cast_mul] using ZMod.mul_val_inv hMP
  have hUM_zmod : (U : ZMod P) * (M : ZMod P) = 1 := by
    rw [mul_comm, hMU_zmod]
  have hUM_mod : (U * M) % P = 1 := by
    have hcast : ((U * M : ℕ) : ZMod P) = ((1 : ℕ) : ZMod P) := by
      simpa [Nat.cast_mul] using hUM_zmod
    have hmod := (ZMod.natCast_eq_natCast_iff' (U * M) 1 P).mp hcast
    rwa [Nat.mod_eq_of_lt hP1] at hmod
  have hU_ne0 : U ≠ 0 := by
    intro hU0
    rw [hU0, zero_mul, Nat.zero_mod] at hUM_mod
    omega
  have h1_box : 1 ∈ digitBox p L c := one_mem_digitBox_of_not_dvd hp.pos hL hpc
  have hU_gt : m + 1 ≤ U := by
    by_contra! hUm
    have hU_Icc : U ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hnot := hnot_box U hU_Icc
    rw [hUM_mod] at hnot
    exact hnot h1_box
  set s := P - U
  have hs_pos : 1 ≤ s := by omega
  have hs_le_c : s ≤ c := by omega
  have hs_cop : Nat.Coprime s p := by
    refine (hp.coprime_iff_not_dvd.mpr ?_).symm
    intro hps
    have hpP : p ∣ P := dvd_pow_self p (by omega)
    have hsU : s + U = P := by omega
    have hpU : p ∣ U := (Nat.dvd_add_right hps).mp (hsU ▸ hpP)
    have hpUM : p ∣ U * M := dvd_mul_of_dvd_left hpU M
    have hdecomp : (U * M) % P + P * ((U * M) / P) = U * M := Nat.mod_add_div (U * M) P
    rw [hUM_mod] at hdecomp
    have hp1 : p ∣ 1 := (Nat.dvd_add_left (dvd_mul_of_dvd_left hpP _)).mp (hdecomp ▸ hpUM)
    exact hp.not_dvd_one hp1
  have hstab : ∀ y ∈ digitBox p L c, y ≠ 0 → 1 ≤ s * y % P ∧ s * y % P ≤ c := by
    intro y hy hy0
    have hy_lt : y < P := (mem_digitBox.mp hy).1
    have hUy_ne0 : (U * y) % P ≠ 0 := by
      intro h0
      have hUy_z : ((U * y : ℕ) : ZMod P) = 0 := by
        rw [← ZMod.natCast_mod, h0, Nat.cast_zero]
      have hy_z : (y : ZMod P) = 0 := by
        calc
          (y : ZMod P) = ((M : ZMod P) * (U : ZMod P)) * (y : ZMod P) := by
            rw [hMU_zmod, one_mul]
          _ = (M : ZMod P) * ((U * y : ℕ) : ZMod P) := by
            rw [Nat.cast_mul, mul_assoc]
          _ = 0 := by rw [hUy_z, mul_zero]
      have hPy : P ∣ y := (ZMod.natCast_eq_zero_iff y P).mp hy_z
      have hy_le := Nat.le_of_dvd (Nat.pos_of_ne_zero hy0) hPy
      omega
    have hUy_not_Icc : (U * y) % P ∉ Finset.Icc 1 m := by
      intro ht
      have hnot := hnot_box ((U * y) % P) ht
      have hcast : (((U * y) % P * M : ℕ) : ZMod P) = (y : ZMod P) := by
        rw [Nat.cast_mul, ZMod.natCast_mod, Nat.cast_mul, mul_assoc, mul_comm (y : ZMod P),
          ← mul_assoc, hUM_zmod, one_mul]
      have hmod := (ZMod.natCast_eq_natCast_iff' ((U * y) % P * M) y P).mp hcast
      rw [Nat.mod_eq_of_lt hy_lt] at hmod
      rw [hmod] at hnot
      exact hnot hy
    have hUy_ge : m + 1 ≤ (U * y) % P := by
      rw [Finset.mem_Icc] at hUy_not_Icc
      omega
    have hUy_lt : (U * y) % P < P := Nat.mod_lt _ (by omega)
    have hsum_mod : (s * y % P + (U * y) % P) % P = 0 := by
      rw [← Nat.add_mod, ← Nat.add_mul, show s + U = P by omega, Nat.mul_mod_right]
    have hsum_dvd : P ∣ s * y % P + (U * y) % P := Nat.dvd_of_mod_eq_zero hsum_mod
    rcases hsum_dvd with ⟨q, hq⟩
    have hsy_lt : s * y % P < P := Nat.mod_lt _ (by omega)
    have hq1 : q = 1 := by
      have h0q : 0 < q := by
        by_contra! hq0
        have : q = 0 := by omega
        subst this
        omega
      have hq2 : q < 2 := by
        by_contra! hqge
        have : 2 * P ≤ P * q := by
          rw [mul_comm P q]
          exact Nat.mul_le_mul_right P hqge
        omega
      omega
    rw [hq1, mul_one] at hq
    omega
  have hmod_s := (digitBox_stabilizer p L c s hp hL hc0 hc_lt hs_cop).mp hstab
  rw [hc_fac, Nat.sub_zero] at hmod_s
  have hs_eq1 : s = 1 := by
    have h1 : s % P = 1 % P := hmod_s
    rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hP1] at h1
  have hU_eq : U + 1 = P := by omega
  have hU_neg : (U : ZMod P) = -1 := by
    have h0 : (U : ZMod P) + 1 = 0 := by
      rw [← Nat.cast_one, ← Nat.cast_add, hU_eq, ZMod.natCast_self]
    exact eq_neg_of_add_eq_zero_left h0
  calc
    (M : ZMod P) = -((M : ZMod P) * (-1 : ZMod P)) := by ring
    _ = -((M : ZMod P) * (U : ZMod P)) := by rw [← hU_neg]
    _ = -1 := by rw [hMU_zmod]

/-! ### The primary criterion and main theorem -/

private theorem mod_pow_le_of_digits_le {p a x y : ℕ} (hp : 0 < p)
    (h : ∀ i < a, x / p ^ i % p ≤ y / p ^ i % p) : x % p ^ a ≤ y % p ^ a := by
  induction a generalizing x y with
  | zero => simp [Nat.mod_one]
  | succ a ih =>
    have hstep (z : ℕ) : z % p ^ (a + 1) = p * ((z / p) % p ^ a) + z % p := by
      have hPa : 0 < p ^ a := pow_pos hp a
      have hlt : p * ((z / p) % p ^ a) + z % p < p * p ^ a := by
        have h1 : (z / p) % p ^ a + 1 ≤ p ^ a := Nat.mod_lt _ hPa
        have h2 : z % p < p := Nat.mod_lt z hp
        calc
          p * ((z / p) % p ^ a) + z % p < p * ((z / p) % p ^ a) + p :=
            Nat.add_lt_add_left h2 _
          _ = p * ((z / p) % p ^ a + 1) := by ring
          _ ≤ p * p ^ a := Nat.mul_le_mul_left p h1
      have hdecomp : z = (p * p ^ a) * ((z / p) / p ^ a) + (p * ((z / p) % p ^ a) + z % p) := by
        conv_lhs => rw [← Nat.div_add_mod z p, ← Nat.div_add_mod (z / p) (p ^ a)]
        ring
      rw [pow_succ']
      conv_lhs => rw [hdecomp, Nat.mul_add_mod]
      exact Nat.mod_eq_of_lt hlt
    rw [hstep x, hstep y]
    have h0 : x % p ≤ y % p := by simpa using h 0 (Nat.zero_lt_succ a)
    have htail : ∀ j < a, (x / p) / p ^ j % p ≤ (y / p) / p ^ j % p := by
      intro j hj
      have hj' := h (j + 1) (Nat.succ_lt_succ hj)
      simpa only [pow_succ', ← Nat.div_div_eq_div_mul] using hj'
    exact Nat.add_le_add (Nat.mul_le_mul_left p (ih htail)) h0

private theorem mod_pow_eq_of_digits_eq {p a x y : ℕ} (hp : 0 < p)
    (h : ∀ i < a, x / p ^ i % p = y / p ^ i % p) : x % p ^ a = y % p ^ a :=
  le_antisymm (mod_pow_le_of_digits_le hp fun i hi ↦ (h i hi).le)
    (mod_pow_le_of_digits_le hp fun i hi ↦ (h i hi).ge)

private theorem block_digit_lt {p a N i : ℕ} (hp : 0 < p) (hi : i < a) :
    (p ^ a * N + (p ^ a - 1)) / p ^ i % p = p - 1 := by
  have hA : 0 < p ^ a := pow_pos hp a
  rw [add_comm, add_mod_pow_div_mod hp hi, Nat.mul_mod_right, add_zero]
  simpa using sub_one_sub_digit hp hA hi

private theorem block_digit_ge {p a N j : ℕ} (hp : 0 < p) :
    (p ^ a * N + (p ^ a - 1)) / p ^ (a + j) = N / p ^ j := by
  have hA : 0 < p ^ a := pow_pos hp a
  rw [pow_add, ← Nat.div_div_eq_div_mul, add_comm,
    Nat.add_mul_div_left _ _ hA, Nat.div_eq_of_lt (Nat.sub_lt hA Nat.one_pos), zero_add]

private theorem dvd_choose_block_iff {p a b t : ℕ} (hp : p.Prime) (hb : 1 ≤ b) :
    p ∣ Nat.choose ((1 + p ^ a * t) * (p ^ a * b - 1)) (p ^ a * b - 1) ↔
      p ∣ Nat.choose ((b - 1) + t * (p ^ a * b - 1)) (b - 1) := by
  set A := p ^ a
  have hA : 1 ≤ A := pow_pos hp.pos a
  have hAb : 1 ≤ A * b := Nat.mul_pos hA hb
  have hK : A * b - 1 = A * (b - 1) + (A - 1) := by
    have h1 : A * (b - 1) + A = A * b := by
      rw [← Nat.mul_add_one, Nat.sub_add_cancel hb]
    omega
  have hqK : (1 + A * t) * (A * b - 1) = A * ((b - 1) + t * (A * b - 1)) + (A - 1) := by
    calc
      (1 + A * t) * (A * b - 1) = (A * b - 1) + A * (t * (A * b - 1)) := by ring
      _ = (A * (b - 1) + (A - 1)) + A * (t * (A * b - 1)) := by rw [hK]
      _ = A * ((b - 1) + t * (A * b - 1)) + (A - 1) := by ring
  rw [← not_iff_not, lucas_nonvanishing p hp, lucas_nonvanishing p hp]
  rw [hqK, hK]
  constructor
  · intro h j
    have hj := h (a + j)
    rwa [block_digit_ge hp.pos, block_digit_ge hp.pos] at hj
  · intro h i
    by_cases hi : i < a
    · rw [block_digit_lt hp.pos hi, block_digit_lt hp.pos hi]
    · have hi_eq : i = a + (i - a) := (Nat.add_sub_of_le (by omega)).symm
      rw [hi_eq, block_digit_ge hp.pos, block_digit_ge hp.pos]
      exact h (i - a)

/-- Primary criterion: for `2 ≤ n`, prime `p` with `1 ≤ n.factorization p`, and
`n = p ^ n.factorization p * b` with `¬ p ∣ b`, we have `p ∣ D (n - 1)` if and only if
`b ≤ p ^ n.factorization p`. -/
theorem primary_criterion (n p b : ℕ) (hn : 2 ≤ n) (hp : p.Prime)
    (ha : 1 ≤ n.factorization p) (hb : n = p ^ n.factorization p * b) (hpb : ¬ (p ∣ b)) :
    p ∣ D (n - 1) ↔ b ≤ p ^ n.factorization p := by
  set a := n.factorization p
  set A := p ^ a
  have hA2 : 2 ≤ A := by
    calc
      2 ≤ p := hp.two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ a := Nat.pow_le_pow_right hp.pos ha
  have hA : 1 ≤ A := by omega
  have hb_pos : 1 ≤ b := by
    by_contra! hb0
    have : b = 0 := by omega
    rw [this, mul_zero] at hb
    omega
  set K := n - 1
  have hK : K = A * b - 1 := by simp [K, hb]
  have hK_block : K = A * (b - 1) + (A - 1) := by
    have h1 : A * (b - 1) + A = A * b := by
      rw [← Nat.mul_add_one, Nat.sub_add_cancel hb_pos]
    omega
  have hq_form : ∀ q ∈ Finset.Icc 2 n, ¬ (p ∣ Nat.choose (q * K) K) →
      ∃ t, 1 ≤ t ∧ t ≤ b - 1 ∧ q = 1 + A * t := by
    intro q hq hndvd
    rw [Finset.mem_Icc] at hq
    have hluc := (lucas_nonvanishing p hp (q * K) K).mp hndvd
    have hdig_eq : ∀ i < a, K / p ^ i % p = (q * K) / p ^ i % p := by
      intro i hi
      have hK_dig : K / p ^ i % p = p - 1 := by
        rw [hK_block]
        exact block_digit_lt hp.pos hi
      have hle : K / p ^ i % p ≤ (q * K) / p ^ i % p := hluc i
      have hlt : (q * K) / p ^ i % p < p := Nat.mod_lt _ hp.pos
      omega
    have hmod : K % A = (q * K) % A := mod_pow_eq_of_digits_eq hp.pos hdig_eq
    have hK_zmod : (K : ZMod A) = -1 := by
      have h0 : (K : ZMod A) + 1 = 0 := by
        rw [← Nat.cast_one, ← Nat.cast_add, show K + 1 = A * b by omega, Nat.cast_mul,
          ZMod.natCast_self, zero_mul]
      exact eq_neg_of_add_eq_zero_left h0
    have hqK_zmod : (q : ZMod A) * (K : ZMod A) = (K : ZMod A) := by
      rw [← Nat.cast_mul]
      exact (ZMod.natCast_eq_natCast_iff' (q * K) K A).mpr hmod.symm
    have hq_zmod : (q : ZMod A) = 1 := by
      rw [hK_zmod] at hqK_zmod
      calc
        (q : ZMod A) = -((q : ZMod A) * (-1 : ZMod A)) := by ring
        _ = -(-1 : ZMod A) := by rw [hqK_zmod]
        _ = 1 := by ring
    have hq_mod : q % A = 1 := by
      have h1 : ((q : ℕ) : ZMod A) = ((1 : ℕ) : ZMod A) := by simpa using hq_zmod
      have h2 := (ZMod.natCast_eq_natCast_iff' q 1 A).mp h1
      rwa [Nat.mod_eq_of_lt (by omega : 1 < A)] at h2
    refine ⟨q / A, Nat.pos_of_ne_zero fun hqt ↦ ?_, ?_, ?_⟩
    · have hq_eq : q = A * (q / A) + q % A := (Nat.div_add_mod q A).symm
      rw [hqt, mul_zero, zero_add, hq_mod] at hq_eq
      omega
    · have hq_eq : q = A * (q / A) + q % A := (Nat.div_add_mod q A).symm
      rw [hq_mod] at hq_eq
      have hAt_lt : A * (q / A) < A * b := by omega
      have ht_lt : q / A < b := Nat.lt_of_mul_lt_mul_left hAt_lt
      omega
    · have hq_eq : q = A * (q / A) + q % A := (Nat.div_add_mod q A).symm
      rw [hq_mod] at hq_eq
      omega
  constructor
  · intro hpD
    by_cases hb1 : b = 1
    · omega
    · have hb2 : 2 ≤ b := by omega
      set m := b - 1
      set M := A * b - 1
      have hm1 : 1 ≤ m := by omega
      have hMp : Nat.Coprime M p := by
        refine (hp.coprime_iff_not_dvd.mpr ?_).symm
        intro hpM
        have hpA : p ∣ A := dvd_pow_self p (by omega)
        have hpAb : p ∣ A * b := dvd_mul_of_dvd_left hpA b
        have hM_eq : M + 1 = A * b := by omega
        have hp1 : p ∣ 1 := (Nat.dvd_add_right hpM).mp (hM_eq ▸ hpAb)
        exact hp.not_dvd_one hp1
      have hmp : ¬ (p ∣ m + 1) := by rwa [show m + 1 = b by omega]
      set L := Nat.log p m + 1
      have hLm : p ^ (L - 1) ≤ m := by
        rw [Nat.add_sub_cancel]
        exact Nat.pow_log_le_self p (by omega)
      have hmL : m < p ^ L := Nat.lt_pow_succ_log_self hp.one_lt m
      have hrun : ∀ t ∈ Finset.Icc 1 m, p ∣ Nat.choose (m + t * M) m := by
        intro t ht
        rw [Finset.mem_Icc] at ht
        set q := 1 + A * t
        have hq2 : 2 ≤ q := by
          have : A * 1 ≤ A * t := Nat.mul_le_mul_left A ht.1
          omega
        have hqn : q ≤ n := by
          have : A * t ≤ A * (b - 1) := Nat.mul_le_mul_left A ht.2
          have h1 : A * (b - 1) + A = A * b := by
            rw [← Nat.mul_add_one, Nat.sub_add_cancel hb_pos]
          omega
        have hq_dvd := dvd_choose_of_dvd_D hpD hq2 (by omega : q ≤ (n - 1) + 1)
        have hq_dvd' : p ∣ Nat.choose ((1 + A * t) * (A * b - 1)) (A * b - 1) := by
          simpa [q, hK] using hq_dvd
        exact (dvd_choose_block_iff hp hb_pos).mp hq_dvd'
      have hM_neg1 := zero_run p m M L hp hm1 hMp hmp hLm hmL hrun
      have hPL_dvd : p ^ L ∣ A * b := by
        have h0 : ((M + 1 : ℕ) : ZMod (p ^ L)) = 0 := by
          rw [Nat.cast_add, Nat.cast_one, hM_neg1, neg_add_cancel]
        have hdvd := (ZMod.natCast_eq_zero_iff (M + 1) (p ^ L)).mp h0
        rwa [show M + 1 = A * b by omega] at hdvd
      have hcop_PLb : Nat.Coprime (p ^ L) b := (hp.coprime_iff_not_dvd.mpr hpb).pow_left L
      have hPL_dvd_A : p ^ L ∣ A := hcop_PLb.dvd_of_dvd_mul_right hPL_dvd
      have hPL_le_A : p ^ L ≤ A := Nat.le_of_dvd hA hPL_dvd_A
      omega
  · intro hbA
    rw [D_def]
    refine Finset.dvd_gcd fun q hq ↦ ?_
    rw [Finset.mem_Icc] at hq
    have hq' : q ∈ Finset.Icc 2 n := Finset.mem_Icc.mpr ⟨hq.1, by omega⟩
    by_contra hndvd
    obtain ⟨t, ht1, htb, rfl⟩ := hq_form q hq' hndvd
    have hndvd_m : ¬ (p ∣ Nat.choose ((b - 1) + t * (A * b - 1)) (b - 1)) := by
      intro hdvd
      apply hndvd
      change p ∣ Nat.choose ((1 + A * t) * K) K
      rw [hK]
      exact (dvd_choose_block_iff hp hb_pos).mpr hdvd
    have hluc := (lucas_nonvanishing p hp ((b - 1) + t * (A * b - 1)) (b - 1)).mp hndvd_m
    have hle_mod : (b - 1) % A ≤ ((b - 1) + t * (A * b - 1)) % A :=
      mod_pow_le_of_digits_le hp.pos fun i _ ↦ hluc i
    have hAb_pos : 1 ≤ A * b := Nat.mul_pos hA hb_pos
    have hsum_eq : (b - 1) + t * (A * b - 1) = (b - 1 - t) + A * (t * b) := by
      have hmul : t * (A * b - 1) = t * (A * b) - t := by
        rw [Nat.mul_sub_left_distrib, mul_one]
      have hmul_assoc : t * (A * b) = A * (t * b) := by ring
      have ht_le_tAb : t ≤ t * (A * b) := Nat.le_mul_of_pos_right t hAb_pos
      rw [hmul, hmul_assoc]
      omega
    rw [hsum_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : b - 1 < A),
      Nat.mod_eq_of_lt (by omega : b - 1 - t < A)] at hle_mod
    omega

private theorem not_dvd_div_pow_factorization {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) :
    ¬ (p ∣ n / p ^ n.factorization p) := by
  intro hdvd
  have hAn : p ^ n.factorization p ∣ n := Nat.ordProj_dvd n p
  have hb : n = p ^ n.factorization p * (n / p ^ n.factorization p) :=
    (Nat.mul_div_cancel' hAn).symm
  have hp_succ : p ^ (n.factorization p + 1) ∣ n := by
    conv_rhs => rw [hb]
    rw [pow_succ]
    exact mul_dvd_mul_left (p ^ n.factorization p) hdvd
  have hle := (hp.pow_dvd_iff_le_factorization hn).mp hp_succ
  omega

/-- Main theorem: for `2 ≤ k`, `D k = 1` if and only if
`(k + 1) / ppart (k + 1) > ppart (k + 1)`. -/
theorem a080170 (k : ℕ) (hk : 2 ≤ k) :
    D k = 1 ↔ (k + 1) / ppart (k + 1) > ppart (k + 1) := by
  set n := k + 1
  have hn : 2 ≤ n := by omega
  have hD_pos : 0 < D k := D_pos (by omega)
  constructor
  · intro hD1
    have hne : n.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
    have hex : ∃ p ∈ n.primeFactors, ppart n = p ^ n.factorization p := by
      rw [ppart_def]
      exact Finset.exists_mem_eq_sup n.primeFactors hne fun q ↦ q ^ n.factorization q
    obtain ⟨p, hp_mem, hpp⟩ := hex
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hp_dvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp_mem
    have ha : 1 ≤ n.factorization p := hp.factorization_pos_of_dvd (by omega) hp_dvd
    set A := p ^ n.factorization p
    set b := n / A
    have hAn : A ∣ n := Nat.ordProj_dvd n p
    have hb : n = A * b := (Nat.mul_div_cancel' hAn).symm
    have hpb : ¬ (p ∣ b) := not_dvd_div_pow_factorization (by omega) hp
    have hnot_dvd : ¬ (p ∣ D (n - 1)) := by
      rw [show n - 1 = k by omega, hD1]
      exact hp.not_dvd_one
    have hnot_le : ¬ (b ≤ A) :=
      (primary_criterion n p b hn hp ha hb hpb).not.mp hnot_dvd
    rw [hpp]
    change b > A
    omega
  · intro hgt
    by_contra hD_ne1
    have hD2 : 2 ≤ D k := by omega
    set p := (D k).minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hp_dvd_D : p ∣ D k := Nat.minFac_dvd (D k)
    have hp_dvd_n : p ∣ n := prime_dvd_succ_of_dvd_D k p (by omega) hp hp_dvd_D
    have ha : 1 ≤ n.factorization p := hp.factorization_pos_of_dvd (by omega) hp_dvd_n
    set A := p ^ n.factorization p
    set b := n / A
    have hAn : A ∣ n := Nat.ordProj_dvd n p
    have hb : n = A * b := (Nat.mul_div_cancel' hAn).symm
    have hpb : ¬ (p ∣ b) := not_dvd_div_pow_factorization (by omega) hp
    have hp_dvd_Dn : p ∣ D (n - 1) := by rwa [show n - 1 = k by omega]
    have hb_le_A : b ≤ A := (primary_criterion n p b hn hp ha hb hpb).mp hp_dvd_Dn
    have hA_le_P : A ≤ ppart n := pow_factorization_le_ppart hn
    have hn_le : n ≤ ppart n * ppart n := by
      calc
        n = A * b := hb
        _ ≤ A * A := Nat.mul_le_mul_left A hb_le_A
        _ ≤ ppart n * ppart n := Nat.mul_le_mul hA_le_P hA_le_P
    have hP_pos : 0 < ppart n := ppart_pos hn
    have hP_dvd : ppart n ∣ n := ppart_dvd hn
    have hn_gt : ppart n * ppart n < n := by
      calc
        ppart n * ppart n < ppart n * (n / ppart n) := Nat.mul_lt_mul_of_pos_left hgt hP_pos
        _ = n := Nat.mul_div_cancel' hP_dvd
    omega

/-- Benchmark equivalence: for `2 ≤ k`, `GCDCondition k` holds if and only if
`PrimePowerCondition (k + 1)` holds. -/
theorem gcdCondition_iff_primePowerCondition (k : ℕ) (hk : 2 ≤ k) :
    GCDCondition k ↔ PrimePowerCondition (k + 1) := by
  rw [gcdCondition_iff_D_eq_one k, a080170 k hk,
    primePowerCondition_iff_ppart (k + 1) (by omega)]

/-! ### Concrete witness checks -/

/-- Concrete counterexample at `k = 5`: `D 5 = 3` and `¬ GCDCondition 5`. -/
theorem example_D_five : D 5 = 3 ∧ ¬ GCDCondition 5 := by
  have hD : D 5 = 3 := by decide
  refine ⟨hD, ?_⟩
  rw [gcdCondition_iff_D_eq_one, hD]
  decide

/-- Concrete positive witness at `k = 29`: `D 29 = 1`, `GCDCondition 29`, and
`PrimePowerCondition 30`. -/
theorem example_a080170_29 : D 29 = 1 ∧ GCDCondition 29 ∧ PrimePowerCondition 30 := by
  have hp5 : Nat.Prime 5 := by decide
  have h5_le : 5 ≤ ppart 30 := by
    have ha5 : 1 ≤ (30 : ℕ).factorization 5 := hp5.factorization_pos_of_dvd (by omega) (by decide)
    calc
      5 = 5 ^ 1 := (pow_one 5).symm
      _ ≤ 5 ^ (30 : ℕ).factorization 5 := Nat.pow_le_pow_right hp5.pos ha5
      _ ≤ ppart 30 := pow_factorization_le_ppart (by omega)
  have hpp_le : ppart 30 ≤ 5 := by
    rw [ppart_def]
    refine Finset.sup_le fun p hp_mem ↦ ?_
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hp_dvd : p ∣ 2 * (3 * 5) := Nat.dvd_of_mem_primeFactors hp_mem
    have hpow_dvd : p ^ (30 : ℕ).factorization p ∣ 30 := Nat.ordProj_dvd 30 p
    have hcases : p = 2 ∨ p = 3 ∨ p = 5 := by
      rcases hp.dvd_mul.mp hp_dvd with h2 | h35
      · exact Or.inl (((Nat.dvd_prime Nat.prime_two).mp h2).resolve_left hp.ne_one)
      · rcases hp.dvd_mul.mp h35 with h3 | h5
        · exact Or.inr (Or.inl (((Nat.dvd_prime Nat.prime_three).mp h3).resolve_left hp.ne_one))
        · exact Or.inr (Or.inr (((Nat.dvd_prime hp5).mp h5).resolve_left hp.ne_one))
    rcases hcases with rfl | rfl | rfl
    · have hlt : (30 : ℕ).factorization 2 < 2 := by
        by_contra! hge
        exact (by decide : ¬ 2 ^ 2 ∣ 30) ((Nat.pow_dvd_pow 2 hge).trans hpow_dvd)
      calc
        2 ^ (30 : ℕ).factorization 2 ≤ 2 ^ 1 := Nat.pow_le_pow_right (by omega) (by omega)
        _ ≤ 5 := by decide
    · have hlt : (30 : ℕ).factorization 3 < 2 := by
        by_contra! hge
        exact (by decide : ¬ 3 ^ 2 ∣ 30) ((Nat.pow_dvd_pow 3 hge).trans hpow_dvd)
      calc
        3 ^ (30 : ℕ).factorization 3 ≤ 3 ^ 1 := Nat.pow_le_pow_right (by omega) (by omega)
        _ ≤ 5 := by decide
    · have hlt : (30 : ℕ).factorization 5 < 2 := by
        by_contra! hge
        exact (by decide : ¬ 5 ^ 2 ∣ 30) ((Nat.pow_dvd_pow 5 hge).trans hpow_dvd)
      calc
        5 ^ (30 : ℕ).factorization 5 ≤ 5 ^ 1 := Nat.pow_le_pow_right (by omega) (by omega)
        _ ≤ 5 := by decide
  have hpp : ppart 30 = 5 := le_antisymm hpp_le h5_le
  have hP : PrimePowerCondition 30 := by
    rw [primePowerCondition_iff_ppart 30 (by omega), hpp]
    decide
  have hG : GCDCondition 29 := (gcdCondition_iff_primePowerCondition 29 (by omega)).mpr hP
  have hD : D 29 = 1 := (gcdCondition_iff_D_eq_one 29).mp hG
  exact ⟨hD, hG, hP⟩

end Papers.arxiv_2606_22997
