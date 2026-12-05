module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
George E. Andrews and Mohamed El Bachraoui, "Solutions for Hecke Sum Questions of Banerjee and
Bringmann", arXiv:2605.15107 (source preprint Solution_Bnrj-Brng_conjectture.tex, May 2026),
https://arxiv.org/abs/2605.15107. Original paper copyright (c) 2026 George E. Andrews and
Mohamed El Bachraoui, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2605_15107.Defs

import Papers.arxiv_2605_15107.TwoVarTheorem

/-!
# Specializations and Residue-Class Corollaries

Formalization of Corollaries 2 and 3 (Section 1, Eqs. (4)–(5); proved in Section 3) of George E.
Andrews and Mohamed El Bachraoui, *Solutions for Hecke Sum Questions of Banerjee and Bringmann*
(`arXiv:2605.15107`, `Solution_Bnrj-Brng_conjectture.tex`), deduced from Theorem 1 by specializing
$a = 1$, together with additional proved consequences for modulo-$4$ odd residue separation and
cyclotomic specializations at $a = i, e^{\pi i / 3}, e^{2 \pi i / 3}$.

## Main declarations

* `Papers.arxiv_2605_15107.sieveFilter_two_zero_heckeP`: Corollary 2 (Eq. (4)), the even part of
  $(q^4; q^4)_\infty S(q)$.
* `Papers.arxiv_2605_15107.sieveFilter_two_one_heckeP`: Corollary 3 (Eq. (5)), the odd part of
  $(q^4; q^4)_\infty S(q)$.
* `Papers.arxiv_2605_15107.sieveFilter_four_one_heckeP`,
  `Papers.arxiv_2605_15107.sieveFilter_four_three_heckeP`,
  `Papers.arxiv_2605_15107.heckeSRes_one_four`, `Papers.arxiv_2605_15107.heckeSRes_three_four`:
  additional modulo-$4$ odd residue separation for $(q^4; q^4)_\infty S(q)$ and $S(q)$.
* `Papers.arxiv_2605_15107.heckeSa_I`, `Papers.arxiv_2605_15107.sieveFilter_two_one_heckeT`,
  `Papers.arxiv_2605_15107.qPochhammerInf_mul_heckeT`: additional $a = i$ odd-part vanishing and
  full-series formula for $T(q)$.
* `Papers.arxiv_2605_15107.heckeSa_rho`, `Papers.arxiv_2605_15107.sieveFilter_two_zero_heckeU`,
  `Papers.arxiv_2605_15107.sieveFilter_two_one_heckeU`: additional primitive sixth-root
  specialization $a = e^{\pi i / 3}$ for $U(q)$.
* `Papers.arxiv_2605_15107.heckeSa_omega`, `Papers.arxiv_2605_15107.sieveFilter_two_zero_heckeV`,
  `Papers.arxiv_2605_15107.sieveFilter_two_one_heckeV`: additional primitive cube-root
  specialization $a = e^{2 \pi i / 3}$ for $V(q)$.

## Source correspondence

* `Solution_Bnrj-Brng_conjectture.tex` (Section 1 & Section 3):
  - Corollary 2, Eq. (4): `Papers.arxiv_2605_15107.sieveFilter_two_zero_heckeP`.
  - Corollary 3, Eq. (5): `Papers.arxiv_2605_15107.sieveFilter_two_one_heckeP`.
* Additional proved consequences (beyond `Solution_Bnrj-Brng_conjectture.tex`):
  - Modulo-$4$ odd residue separation: `Papers.arxiv_2605_15107.sieveFilter_four_one_heckeP`,
    `Papers.arxiv_2605_15107.sieveFilter_four_three_heckeP`,
    `Papers.arxiv_2605_15107.heckeSRes_one_four`, `Papers.arxiv_2605_15107.heckeSRes_three_four`.
  - Cyclotomic specializations at $a = i, e^{\pi i / 3}, e^{2 \pi i / 3}$:
    `Papers.arxiv_2605_15107.heckeSa_I`, `Papers.arxiv_2605_15107.sieveFilter_two_one_heckeT`,
    `Papers.arxiv_2605_15107.qPochhammerInf_mul_heckeT`, `Papers.arxiv_2605_15107.heckeSa_rho`,
    `Papers.arxiv_2605_15107.sieveFilter_two_zero_heckeU`,
    `Papers.arxiv_2605_15107.sieveFilter_two_one_heckeU`, `Papers.arxiv_2605_15107.heckeSa_omega`,
    `Papers.arxiv_2605_15107.sieveFilter_two_zero_heckeV`,
    `Papers.arxiv_2605_15107.sieveFilter_two_one_heckeV`.
-/

@[expose] public section

namespace Papers.arxiv_2605_15107

/-! ### Specializations at `a = 1` and modulo-4 residue separation -/

section SpecializationOne

private lemma heckePa_one_fn :
    (heckePa 1) = fun w : ℂ ↦ TauCeti.qPochhammerInf (w ^ 4) (w ^ 4) * heckeS w := by
  funext w
  rw [heckePa_def, heckeSa_one]

/-- Even-part Hecke-type identity for $(q^4; q^4)_\infty S(q)$: for $\lVert q \rVert < 1$,
$(q^4; q^4)_\infty S(q) \mid \mathcal{S}_{2, 0} =
\sum_{n = 0}^\infty (-1)^n q^{6 n^2 + 4 n} (1 + q^{4 n + 2})
\sum_{|j| \le n} (-1)^j q^{-2 j^2}$. -/
theorem sieveFilter_two_zero_heckeP {q : ℂ} (hq : ‖q‖ < 1) :
    sieveFilter 2 0 (fun w ↦ TauCeti.qPochhammerInf (w ^ 4) (w ^ 4) * heckeS w) q =
      ∑' n : ℕ, (-1 : ℂ) ^ n * q ^ (6 * n ^ 2 + 4 * n) * (1 + q ^ (4 * n + 2)) *
        ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), (-1 : ℂ) ^ j * q ^ (-(2 * j ^ 2)) := by
  rw [← heckePa_one_fn, sieveFilter_two_zero_heckePa one_ne_zero hq]
  refine tsum_congr fun n ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [one_zpow, mul_one]

/-- Odd-part Hecke-type identity for $(q^4; q^4)_\infty S(q)$: for $\lVert q \rVert < 1$,
$(q^4; q^4)_\infty S(q) \mid \mathcal{S}_{2, 1} =
2 \sum_{n = 0}^\infty (-1)^{n + 1} q^{6 n^2 + 10 n + 3} (1 + q^{4 n + 4})
\sum_{j = 0}^n (-1)^j q^{-2 j (j + 1)}$. -/
theorem sieveFilter_two_one_heckeP {q : ℂ} (hq : ‖q‖ < 1) :
    sieveFilter 2 1 (fun w ↦ TauCeti.qPochhammerInf (w ^ 4) (w ^ 4) * heckeS w) q =
      2 * ∑' n : ℕ, (-1 : ℂ) ^ (n + 1) * q ^ (6 * n ^ 2 + 10 * n + 3) * (1 + q ^ (4 * n + 4)) *
        ∑ j ∈ Finset.range (n + 1), (-1 : ℂ) ^ j * q ^ (-(2 * (j : ℤ) * (j + 1))) := by
  rw [← heckePa_one_fn, sieveFilter_two_one_heckePa one_ne_zero hq, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  have hinner :
      (∑ j ∈ Finset.range (n + 1),
          (-1 : ℂ) ^ j * ((1 : ℂ) ^ (2 * j + 1) + (1 : ℂ) ^ (-((2 * j + 1 : ℕ) : ℤ))) *
            q ^ (-(2 * (j : ℤ) * (j + 1)))) =
        2 * ∑ j ∈ Finset.range (n + 1),
          (-1 : ℂ) ^ j * q ^ (-(2 * (j : ℤ) * (j + 1))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [one_pow, one_zpow]
    ring
  rw [hinner]
  ring

private lemma odd_heckeP_I_mul {w : ℂ} (hw : ‖w‖ < 1) :
    sieveFilter 2 1 (fun z ↦ TauCeti.qPochhammerInf (z ^ 4) (z ^ 4) * heckeS z)
        (Complex.I * w) =
      (-Complex.I) *
        sieveFilter 2 1 (fun z ↦ TauCeti.qPochhammerInf (z ^ 4) (z ^ 4) * heckeS z) w := by
  have hiw : ‖Complex.I * w‖ < 1 := by
    rwa [norm_mul, Complex.norm_I, one_mul]
  rw [sieveFilter_two_one_heckeP hiw, sieveFilter_two_one_heckeP hw]
  have hterm : ∀ n : ℕ,
      (-1 : ℂ) ^ (n + 1) * (Complex.I * w) ^ (6 * n ^ 2 + 10 * n + 3) *
          (1 + (Complex.I * w) ^ (4 * n + 4)) *
          ∑ j ∈ Finset.range (n + 1),
            (-1 : ℂ) ^ j * (Complex.I * w) ^ (-(2 * (j : ℤ) * (j + 1))) =
        (-Complex.I) *
          ((-1 : ℂ) ^ (n + 1) * w ^ (6 * n ^ 2 + 10 * n + 3) * (1 + w ^ (4 * n + 4)) *
            ∑ j ∈ Finset.range (n + 1),
              (-1 : ℂ) ^ j * w ^ (-(2 * (j : ℤ) * (j + 1)))) := by
    intro n
    have h4mul : ∀ k : ℕ, (Complex.I : ℂ) ^ (4 * k) = 1 := fun k ↦ by
      rw [pow_mul, Complex.I_pow_four, one_pow]
    have hexp_n : ∃ k : ℕ, 6 * n ^ 2 + 10 * n + 3 = 4 * k + 3 := by
      rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · exact ⟨6 * m ^ 2 + 5 * m, by ring⟩
      · exact ⟨6 * m ^ 2 + 11 * m + 4, by ring⟩
    obtain ⟨kn, hkn⟩ := hexp_n
    have hi_pow1 : (Complex.I * w) ^ (6 * n ^ 2 + 10 * n + 3) =
        (-Complex.I) * w ^ (6 * n ^ 2 + 10 * n + 3) := by
      rw [mul_pow, hkn, pow_add, pow_mul, Complex.I_pow_four, one_pow, one_mul,
        Complex.I_pow_three, ← hkn]
    have hi_pow2 : (Complex.I * w) ^ (4 * n + 4) = w ^ (4 * n + 4) := by
      rw [mul_pow, show 4 * n + 4 = 4 * (n + 1) by omega, h4mul, one_mul]
    have hsum :
        (∑ j ∈ Finset.range (n + 1),
            (-1 : ℂ) ^ j * (Complex.I * w) ^ (-(2 * (j : ℤ) * (j + 1)))) =
          ∑ j ∈ Finset.range (n + 1),
            (-1 : ℂ) ^ j * w ^ (-(2 * (j : ℤ) * (j + 1))) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hi_zpow : (Complex.I : ℂ) ^ (-(2 * (j : ℤ) * (j + 1))) = 1 := by
        have hkj : -(2 * (j : ℤ) * (j + 1)) = 4 * ((j * (j + 1) / 2) * (-1)) := by
          obtain ⟨t, ht⟩ := (Int.even_mul_succ_self (j : ℤ)).two_dvd
          have ht' : (j : ℤ) * (j + 1) = 2 * t := ht
          rw [ht', Int.mul_ediv_cancel_left _ (by norm_num)]
          linarith
        rw [hkj, zpow_mul,
          show (Complex.I : ℂ) ^ (4 : ℤ) = 1 by rw [show (4 : ℤ) = ((4 : ℕ) : ℤ) by rfl,
            zpow_natCast, Complex.I_pow_four], one_zpow]
      rw [mul_zpow, hi_zpow, one_mul]
    rw [hi_pow1, hi_pow2, hsum]
    ring
  rw [tsum_congr hterm, tsum_mul_left]
  ring

private lemma exp_two_pi_I_div_four_one :
    Complex.exp (2 * Real.pi * Complex.I * (1 : ℕ) / (4 : ℕ)) = Complex.I := by
  rw [show (2 * Real.pi * Complex.I * ((1 : ℕ) : ℂ) / ((4 : ℕ) : ℂ) : ℂ) =
    Real.pi / 2 * Complex.I by push_cast; ring, Complex.exp_pi_div_two_mul_I]

private lemma exp_two_pi_I_div_four_two :
    Complex.exp (2 * Real.pi * Complex.I * (2 : ℕ) / (4 : ℕ)) = -1 := by
  rw [show (2 * Real.pi * Complex.I * ((2 : ℕ) : ℂ) / ((4 : ℕ) : ℂ) : ℂ) =
    Real.pi * Complex.I by push_cast; ring, Complex.exp_pi_mul_I]

private lemma exp_two_pi_I_div_four_three :
    Complex.exp (2 * Real.pi * Complex.I * (3 : ℕ) / (4 : ℕ)) = -Complex.I := by
  rw [show (2 * Real.pi * Complex.I * ((3 : ℕ) : ℂ) / ((4 : ℕ) : ℂ) : ℂ) =
    Real.pi * Complex.I + Real.pi / 2 * Complex.I by push_cast; ring,
    Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_pi_div_two_mul_I]
  ring

private lemma exp_neg_two_pi_I_div_four_one_one :
    Complex.exp (-2 * Real.pi * Complex.I * (1 : ℕ) * (1 : ℤ) / (4 : ℕ)) = -Complex.I := by
  rw [show (-2 * Real.pi * Complex.I * ((1 : ℕ) : ℂ) * ((1 : ℤ) : ℂ) / ((4 : ℕ) : ℂ) : ℂ) =
    -(Real.pi / 2 * Complex.I) by push_cast; ring, Complex.exp_neg,
    Complex.exp_pi_div_two_mul_I, Complex.inv_I]

private lemma exp_neg_two_pi_I_div_four_two_one :
    Complex.exp (-2 * Real.pi * Complex.I * (2 : ℕ) * (1 : ℤ) / (4 : ℕ)) = -1 := by
  rw [show (-2 * Real.pi * Complex.I * ((2 : ℕ) : ℂ) * ((1 : ℤ) : ℂ) / ((4 : ℕ) : ℂ) : ℂ) =
    -(Real.pi * Complex.I) by push_cast; ring, Complex.exp_neg_pi_mul_I]

private lemma exp_neg_two_pi_I_div_four_three_one :
    Complex.exp (-2 * Real.pi * Complex.I * (3 : ℕ) * (1 : ℤ) / (4 : ℕ)) = Complex.I := by
  rw [show (-2 * Real.pi * Complex.I * ((3 : ℕ) : ℂ) * ((1 : ℤ) : ℂ) / ((4 : ℕ) : ℂ) : ℂ) =
    -(2 * Real.pi * Complex.I) + Real.pi / 2 * Complex.I by push_cast; ring,
    Complex.exp_add, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one,
    Complex.exp_pi_div_two_mul_I, one_mul]

private lemma sieveFilter_four_one_even_zero (F : ℂ → ℂ) (q : ℂ) :
    sieveFilter 4 1 (fun w ↦ sieveFilter 2 0 F w) q = 0 := by
  let E : ℂ → ℂ := fun w ↦ sieveFilter 2 0 F w
  have heven : ∀ w : ℂ, E (-w) = E w := fun w ↦ by
    dsimp only [E]
    rw [sieveFilter_two_zero, sieveFilter_two_zero, neg_neg, add_comm]
  rw [sieveFilter_def, ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  simp only [Nat.cast_zero, mul_zero, zero_mul, zero_div, Complex.exp_zero, one_mul,
    exp_two_pi_I_div_four_one, exp_two_pi_I_div_four_two, exp_two_pi_I_div_four_three,
    exp_neg_two_pi_I_div_four_one_one, exp_neg_two_pi_I_div_four_two_one,
    exp_neg_two_pi_I_div_four_three_one]
  change (4 : ℂ)⁻¹ * (E q + (-Complex.I) * E (Complex.I * q) +
    (-1) * E (-1 * q) + Complex.I * E ((-Complex.I) * q)) = 0
  rw [show (-1 : ℂ) * q = -q by ring, show (-Complex.I) * q = -(Complex.I * q) by ring,
    heven q, heven (Complex.I * q)]
  ring

private lemma sieveFilter_four_one_odd_heckeP {q : ℂ} (hq : ‖q‖ < 1) :
    sieveFilter 4 1 (fun w ↦ sieveFilter 2 1
      (fun z ↦ TauCeti.qPochhammerInf (z ^ 4) (z ^ 4) * heckeS z) w) q = 0 := by
  let P : ℂ → ℂ := fun z ↦ TauCeti.qPochhammerInf (z ^ 4) (z ^ 4) * heckeS z
  let G : ℂ → ℂ := fun w ↦ sieveFilter 2 1 P w
  have hodd : ∀ w : ℂ, G (-w) = -G w := fun w ↦ by
    dsimp only [G]
    rw [sieveFilter_two_one, sieveFilter_two_one, neg_neg]
    ring
  have hIq : G (Complex.I * q) = (-Complex.I) * G q := odd_heckeP_I_mul hq
  rw [sieveFilter_def, ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  simp only [Nat.cast_zero, mul_zero, zero_mul, zero_div, Complex.exp_zero, one_mul,
    exp_two_pi_I_div_four_one, exp_two_pi_I_div_four_two, exp_two_pi_I_div_four_three,
    exp_neg_two_pi_I_div_four_one_one, exp_neg_two_pi_I_div_four_two_one,
    exp_neg_two_pi_I_div_four_three_one]
  change (4 : ℂ)⁻¹ * (G q + (-Complex.I) * G (Complex.I * q) +
    (-1) * G (-1 * q) + Complex.I * G ((-Complex.I) * q)) = 0
  rw [show (-1 : ℂ) * q = -q by ring, show (-Complex.I) * q = -(Complex.I * q) by ring,
    hodd q, hodd (Complex.I * q), hIq]
  have hi2 : Complex.I ^ 2 = -1 := Complex.I_sq
  calc
    (4 : ℂ)⁻¹ * (G q + -Complex.I * (-Complex.I * G q) + -1 * -G q +
        Complex.I * -(-Complex.I * G q))
        = (4 : ℂ)⁻¹ * (2 * G q + 2 * (Complex.I ^ 2) * G q) := by ring
    _ = 0 := by rw [hi2]; ring

/-- Vanishing of the $q^{4 n + 1}$ residue class of $(q^4; q^4)_\infty S(q)$: for
$\lVert q \rVert < 1$, $(q^4; q^4)_\infty S(q) \mid \mathcal{S}_{4, 1} = 0$. -/
theorem sieveFilter_four_one_heckeP {q : ℂ} (hq : ‖q‖ < 1) :
    sieveFilter 4 1 (fun w ↦ TauCeti.qPochhammerInf (w ^ 4) (w ^ 4) * heckeS w) q = 0 := by
  let P : ℂ → ℂ := fun z ↦ TauCeti.qPochhammerInf (z ^ 4) (z ^ 4) * heckeS z
  have hsplit : P = fun w ↦ sieveFilter 2 0 P w + sieveFilter 2 1 P w := by
    funext w; exact (sieveFilter_two_zero_add_one P w).symm
  rw [show (fun w ↦ TauCeti.qPochhammerInf (w ^ 4) (w ^ 4) * heckeS w) = P from rfl, hsplit,
    sieveFilter_add, sieveFilter_four_one_even_zero P q, sieveFilter_four_one_odd_heckeP hq,
    zero_add]

/-- Reduction of the $q^{4 n + 3}$ residue class of $(q^4; q^4)_\infty S(q)$ to the odd part:
for $\lVert q \rVert < 1$,
$(q^4; q^4)_\infty S(q) \mid \mathcal{S}_{4, 3} =
(q^4; q^4)_\infty S(q) \mid \mathcal{S}_{2, 1}$. -/
theorem sieveFilter_four_three_heckeP {q : ℂ} (hq : ‖q‖ < 1) :
    sieveFilter 4 3 (fun w ↦ TauCeti.qPochhammerInf (w ^ 4) (w ^ 4) * heckeS w) q =
      sieveFilter 2 1 (fun w ↦ TauCeti.qPochhammerInf (w ^ 4) (w ^ 4) * heckeS w) q := by
  have hsum := sieveFilter_four_one_add_three
    (fun w ↦ TauCeti.qPochhammerInf (w ^ 4) (w ^ 4) * heckeS w) q
  rw [sieveFilter_four_one_heckeP hq, zero_add] at hsum
  exact hsum

/-- Vanishing of $S_{1, 4} = S(q) \mid \mathcal{S}_{4, 1}$: for $\lVert q \rVert < 1$,
$S_{1, 4}(q) = 0$. -/
theorem heckeSRes_one_four {q : ℂ} (hq : ‖q‖ < 1) :
    heckeSRes 1 4 q = 0 := by
  have hq4 : ‖q ^ 4‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by decide)
  have hne : TauCeti.qPochhammerInf (q ^ 4) (q ^ 4) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq4 hq4
  have hmul : TauCeti.qPochhammerInf (q ^ 4) (q ^ 4) * heckeSRes 1 4 q = 0 := by
    rw [heckeSRes_def, ← sieveFilter_four_mul_comp_pow_four 1
      (fun u ↦ TauCeti.qPochhammerInf u u) heckeS q]
    exact sieveFilter_four_one_heckeP hq
  exact (mul_eq_zero.mp hmul).resolve_left hne

/-- Equality $S_{3, 4} = S_{1, 2}$: for $\lVert q \rVert < 1$, $S_{3, 4}(q) = S_{1, 2}(q)$. -/
theorem heckeSRes_three_four {q : ℂ} (hq : ‖q‖ < 1) :
    heckeSRes 3 4 q = heckeSRes 1 2 q := by
  have hadd := sieveFilter_four_one_add_three heckeS q
  rw [← heckeSRes_def, ← heckeSRes_def, ← heckeSRes_def, heckeSRes_one_four hq, zero_add] at hadd
  exact hadd

end SpecializationOne

/-! ### Cyclotomic specializations at `i`, `ρ = e^(πi/3)`, and `ω = e^(2πi/3)` -/

section CyclotomicSpecializations

/-- Specialization $S_i(q) = T(q)$ for every $q \in \mathbb{C}$. -/
theorem heckeSa_I (q : ℂ) : heckeSa Complex.I q = heckeT q := by
  rw [heckeSa_def, heckeT_def]
  refine tsum_congr fun m ↦ ?_
  have hqdiv : q / Complex.I = -Complex.I * q := by
    rw [div_eq_mul_inv, Complex.inv_I]; ring
  have hsq : TauCeti.qPochhammer (Complex.I * q) (q ^ 2) m *
      TauCeti.qPochhammer (-Complex.I * q) (q ^ 2) m =
      TauCeti.qPochhammer (-(q ^ 2)) (q ^ 4) m := by
    have hu : (Complex.I * q) ^ 2 = -(q ^ 2) := by
      rw [mul_pow, Complex.I_sq]; ring
    have hpow : (q ^ 2) ^ 2 = q ^ 4 := by ring
    rw [← hpow, ← hu, QCalculus.qPochhammer_sq_sq (Complex.I * q) (q ^ 2) m,
      show -(Complex.I * q) = -Complex.I * q by ring]
  rw [hqdiv, hsq]

/-- Odd-part vanishing for the $a = i$ companion series: for $\lVert q \rVert < 1$,
$(q^4; q^4)_\infty T(q) \mid \mathcal{S}_{2, 1} = 0$. -/
theorem sieveFilter_two_one_heckeT {q : ℂ} (hq : ‖q‖ < 1) :
    sieveFilter 2 1 (fun w ↦ TauCeti.qPochhammerInf (w ^ 4) (w ^ 4) * heckeT w) q = 0 := by
  have hfn : (fun w ↦ TauCeti.qPochhammerInf (w ^ 4) (w ^ 4) * heckeT w) =
      heckePa Complex.I := by
    funext w; rw [heckePa_def, heckeSa_I]
  rw [hfn, sieveFilter_two_one_heckePa Complex.I_ne_zero hq]
  have hterm : ∀ n : ℕ,
      (-1 : ℂ) ^ (n + 1) * q ^ (6 * n ^ 2 + 10 * n + 3) * (1 + q ^ (4 * n + 4)) *
          ∑ j ∈ Finset.range (n + 1),
            (-1 : ℂ) ^ j * (Complex.I ^ (2 * j + 1) + Complex.I ^ (-((2 * j + 1 : ℕ) : ℤ))) *
              q ^ (-(2 * (j : ℤ) * (j + 1))) = 0 := fun n ↦ by
    have hinner : (∑ j ∈ Finset.range (n + 1),
        (-1 : ℂ) ^ j * (Complex.I ^ (2 * j + 1) + Complex.I ^ (-((2 * j + 1 : ℕ) : ℤ))) *
          q ^ (-(2 * (j : ℤ) * (j + 1)))) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hi1 : Complex.I ^ (2 * j + 1) = (-1 : ℂ) ^ j * Complex.I := by
        rw [pow_add, pow_mul, Complex.I_sq, pow_one]
      have hi2 : Complex.I ^ (-((2 * j + 1 : ℕ) : ℤ)) = -((-1 : ℂ) ^ j * Complex.I) := by
        have hsq : ((-1 : ℂ) ^ j) ^ 2 = 1 := by
          rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
        have hinv : ((-1 : ℂ) ^ j)⁻¹ = (-1 : ℂ) ^ j :=
          inv_eq_of_mul_eq_one_right (by simpa only [sq] using hsq)
        rw [zpow_neg, zpow_natCast, hi1, mul_inv, hinv, Complex.inv_I]
        ring
      rw [hi1, hi2, add_neg_cancel, mul_zero, zero_mul]
    rw [hinner, mul_zero]
  simp only [hterm, tsum_zero]

/-- Companion finite-theta expansion at $a = i$: for $\lVert q \rVert < 1$,
$(q^4; q^4)_\infty T(q) = \sum_{n = 0}^\infty (-1)^n q^{6 n^2 + 4 n} (1 + q^{4 n + 2})
\sum_{j = -n}^n q^{-2 j^2}$. -/
theorem qPochhammerInf_mul_heckeT {q : ℂ} (hq : ‖q‖ < 1) :
    TauCeti.qPochhammerInf (q ^ 4) (q ^ 4) * heckeT q =
      ∑' n : ℕ, (-1 : ℂ) ^ n * q ^ (6 * n ^ 2 + 4 * n) * (1 + q ^ (4 * n + 2)) *
        ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), q ^ (-(2 * j ^ 2)) := by
  have hfn : (fun w ↦ TauCeti.qPochhammerInf (w ^ 4) (w ^ 4) * heckeT w) =
      heckePa Complex.I := by
    funext w; rw [heckePa_def, heckeSa_I]
  rw [← sieveFilter_two_zero_add_one
    (fun w ↦ TauCeti.qPochhammerInf (w ^ 4) (w ^ 4) * heckeT w) q,
    sieveFilter_two_one_heckeT hq, add_zero, hfn,
    sieveFilter_two_zero_heckePa Complex.I_ne_zero hq]
  refine tsum_congr fun n ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsq : ((-1 : ℂ) ^ j * Complex.I ^ (2 * j)) = 1 := by
    have h2 : Complex.I ^ (2 * j) = (-1 : ℂ) ^ j := by
      rw [zpow_mul,
        show (Complex.I : ℂ) ^ (2 : ℤ) = -1 by
          rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast, Complex.I_sq]]
    rw [h2, ← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), ← two_mul, zpow_mul,
      show (-1 : ℂ) ^ (2 : ℤ) = 1 by
        rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast, neg_one_sq], one_zpow]
  rw [hsq, one_mul]

private noncomputable def rhoConst : ℂ := Complex.exp (Real.pi * Complex.I / 3)
private noncomputable def omegaConst : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)

private lemma rhoConst_ne_zero : rhoConst ≠ 0 := Complex.exp_ne_zero _
private lemma omegaConst_ne_zero : omegaConst ≠ 0 := Complex.exp_ne_zero _

private lemma rhoConst_cube : rhoConst ^ 3 = -1 := by
  dsimp only [rhoConst]
  rw [← Complex.exp_nat_mul, show ((3 : ℕ) : ℂ) * (Real.pi * Complex.I / 3) =
    Real.pi * Complex.I by push_cast; ring, Complex.exp_pi_mul_I]

private lemma rhoConst_cube_zpow : rhoConst ^ (3 : ℤ) = -1 := by
  rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) by rfl, zpow_natCast, rhoConst_cube]

private lemma neg_one_zpow_eq_rhoConst (j : ℤ) : (-1 : ℂ) ^ j = rhoConst ^ (3 * j) := by
  rw [← rhoConst_cube_zpow, ← zpow_mul]

private lemma rhoConst_six_zpow (j : ℤ) : rhoConst ^ (6 * j) = 1 := by
  rw [show (6 : ℤ) * j = 3 * (2 * j) by ring, zpow_mul, rhoConst_cube_zpow, zpow_mul,
    show (-1 : ℂ) ^ (2 : ℤ) = 1 by
      rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast, neg_one_sq], one_zpow]

private lemma rhoConst_add_inv : rhoConst + rhoConst⁻¹ = 1 := by
  have h := cyclotomicCoeffC_eq_exp_add 1
  rw [cyclotomicCoeffC_one, zpow_one, zpow_neg_one] at h
  exact h.symm

private lemma omegaConst_eq_rhoConst_sq : omegaConst = rhoConst ^ 2 := by
  dsimp only [omegaConst, rhoConst]
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private lemma omegaConst_eq_rhoConst_sq_zpow : omegaConst = rhoConst ^ (2 : ℤ) := by
  rw [omegaConst_eq_rhoConst_sq]; norm_cast

private lemma omegaConst_add_inv : omegaConst + omegaConst⁻¹ = -1 := by
  have h := cyclotomicCoeffC_eq_exp_add 2
  rw [cyclotomicCoeffC_two] at h
  have h2 : Complex.exp (Real.pi * Complex.I / 3) ^ (2 : ℤ) = omegaConst := by
    rw [omegaConst_eq_rhoConst_sq]; norm_cast
  have hm2 : Complex.exp (Real.pi * Complex.I / 3) ^ (-(2 : ℤ)) = omegaConst⁻¹ := by
    rw [zpow_neg, h2]
  rw [h2, hm2] at h
  exact h.symm

private lemma one_sub_mul_one_sub_inv_rho (x : ℂ) :
    (1 - rhoConst * x) * (1 - rhoConst⁻¹ * x) = 1 - x + x ^ 2 := by
  have hprod : rhoConst * rhoConst⁻¹ = 1 := mul_inv_cancel₀ rhoConst_ne_zero
  calc
    (1 - rhoConst * x) * (1 - rhoConst⁻¹ * x)
        = 1 - (rhoConst + rhoConst⁻¹) * x + (rhoConst * rhoConst⁻¹) * x ^ 2 := by ring
    _ = 1 - x + x ^ 2 := by rw [rhoConst_add_inv, hprod]; ring

private lemma one_sub_mul_one_sub_inv_omega (x : ℂ) :
    (1 - omegaConst * x) * (1 - omegaConst⁻¹ * x) = 1 + x + x ^ 2 := by
  have hprod : omegaConst * omegaConst⁻¹ = 1 := mul_inv_cancel₀ omegaConst_ne_zero
  calc
    (1 - omegaConst * x) * (1 - omegaConst⁻¹ * x)
        = 1 - (omegaConst + omegaConst⁻¹) * x + (omegaConst * omegaConst⁻¹) * x ^ 2 := by ring
    _ = 1 + x + x ^ 2 := by rw [omegaConst_add_inv, hprod]; ring

private lemma qPochhammer_rho_mul_neg (q : ℂ) (m : ℕ) :
    TauCeti.qPochhammer (rhoConst * q) (q ^ 2) m *
        TauCeti.qPochhammer (q / rhoConst) (q ^ 2) m *
        TauCeti.qPochhammer (-q) (q ^ 2) m =
      TauCeti.qPochhammer (-(q ^ 3)) (q ^ 6) m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [TauCeti.qPochhammer_succ, TauCeti.qPochhammer_succ, TauCeti.qPochhammer_succ,
      TauCeti.qPochhammer_succ]
    have hmul :
        (TauCeti.qPochhammer (rhoConst * q) (q ^ 2) m * (1 - rhoConst * q * (q ^ 2) ^ m)) *
          (TauCeti.qPochhammer (q / rhoConst) (q ^ 2) m * (1 - q / rhoConst * (q ^ 2) ^ m)) *
          (TauCeti.qPochhammer (-q) (q ^ 2) m * (1 - -q * (q ^ 2) ^ m)) =
        (TauCeti.qPochhammer (rhoConst * q) (q ^ 2) m *
            TauCeti.qPochhammer (q / rhoConst) (q ^ 2) m *
            TauCeti.qPochhammer (-q) (q ^ 2) m) *
          ((1 - rhoConst * (q * (q ^ 2) ^ m)) *
            (1 - rhoConst⁻¹ * (q * (q ^ 2) ^ m)) * (1 + q * (q ^ 2) ^ m)) := by
      rw [div_eq_mul_inv]
      ring
    have hstep :
        (1 - rhoConst * (q * (q ^ 2) ^ m)) *
            (1 - rhoConst⁻¹ * (q * (q ^ 2) ^ m)) * (1 + q * (q ^ 2) ^ m) =
          1 - -(q ^ 3) * (q ^ 6) ^ m := by
      rw [one_sub_mul_one_sub_inv_rho]
      have hcube : (q * (q ^ 2) ^ m) ^ 3 = q ^ 3 * (q ^ 6) ^ m := by
        rw [mul_pow, ← pow_mul, ← pow_mul]; congr 1; rw [← pow_mul]; congr 1; ring
      calc
        (1 - q * (q ^ 2) ^ m + (q * (q ^ 2) ^ m) ^ 2) * (1 + q * (q ^ 2) ^ m)
            = 1 + (q * (q ^ 2) ^ m) ^ 3 := by ring
        _ = 1 - -(q ^ 3) * (q ^ 6) ^ m := by rw [hcube]; ring
    rw [hmul, ih, hstep]

private lemma qPochhammer_omega_mul_pos (q : ℂ) (m : ℕ) :
    TauCeti.qPochhammer (omegaConst * q) (q ^ 2) m *
        TauCeti.qPochhammer (q / omegaConst) (q ^ 2) m *
        TauCeti.qPochhammer q (q ^ 2) m =
      TauCeti.qPochhammer (q ^ 3) (q ^ 6) m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [TauCeti.qPochhammer_succ, TauCeti.qPochhammer_succ, TauCeti.qPochhammer_succ,
      TauCeti.qPochhammer_succ]
    have hmul :
        (TauCeti.qPochhammer (omegaConst * q) (q ^ 2) m * (1 - omegaConst * q * (q ^ 2) ^ m)) *
          (TauCeti.qPochhammer (q / omegaConst) (q ^ 2) m * (1 - q / omegaConst * (q ^ 2) ^ m)) *
          (TauCeti.qPochhammer q (q ^ 2) m * (1 - q * (q ^ 2) ^ m)) =
        (TauCeti.qPochhammer (omegaConst * q) (q ^ 2) m *
            TauCeti.qPochhammer (q / omegaConst) (q ^ 2) m *
            TauCeti.qPochhammer q (q ^ 2) m) *
          ((1 - omegaConst * (q * (q ^ 2) ^ m)) *
            (1 - omegaConst⁻¹ * (q * (q ^ 2) ^ m)) * (1 - q * (q ^ 2) ^ m)) := by
      rw [div_eq_mul_inv]
      ring
    have hstep :
        (1 - omegaConst * (q * (q ^ 2) ^ m)) *
            (1 - omegaConst⁻¹ * (q * (q ^ 2) ^ m)) * (1 - q * (q ^ 2) ^ m) =
          1 - q ^ 3 * (q ^ 6) ^ m := by
      rw [one_sub_mul_one_sub_inv_omega]
      have hcube : (q * (q ^ 2) ^ m) ^ 3 = q ^ 3 * (q ^ 6) ^ m := by
        rw [mul_pow, ← pow_mul, ← pow_mul]; congr 1; rw [← pow_mul]; congr 1; ring
      calc
        (1 + q * (q ^ 2) ^ m + (q * (q ^ 2) ^ m) ^ 2) * (1 - q * (q ^ 2) ^ m)
            = 1 - (q * (q ^ 2) ^ m) ^ 3 := by ring
        _ = 1 - q ^ 3 * (q ^ 6) ^ m := by rw [hcube]
    rw [hmul, ih, hstep]

private lemma qPochhammer_ne_zero_of_lt_one {a b : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (m : ℕ) :
    TauCeti.qPochhammer a b m ≠ 0 :=
  QCalculus.qPochhammer_ne_zero_of_qPochhammerInf_ne_zero hb
    (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hb ha) m

/-- Specialization $S_\rho(q) = U(q)$ for $\rho = e^{\pi i / 3}$ and $\lVert q \rVert < 1$. -/
theorem heckeSa_rho {q : ℂ} (hq : ‖q‖ < 1) :
    heckeSa (Complex.exp (Real.pi * Complex.I / 3)) q = heckeU q := by
  rw [heckeSa_def, heckeU_def]
  refine tsum_congr fun m ↦ ?_
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  have hne : TauCeti.qPochhammer (-q) (q ^ 2) m ≠ 0 :=
    qPochhammer_ne_zero_of_lt_one (by simpa only [norm_neg] using hq) hq2 m
  change TauCeti.qPochhammer (rhoConst * q) (q ^ 2) m *
      TauCeti.qPochhammer (q / rhoConst) (q ^ 2) m * q ^ (2 * m) /
      TauCeti.qPochhammer (-(q ^ 2)) (q ^ 2) m =
    TauCeti.qPochhammer (-(q ^ 3)) (q ^ 6) m * q ^ (2 * m) /
      (TauCeti.qPochhammer (-q) (q ^ 2) m * TauCeti.qPochhammer (-(q ^ 2)) (q ^ 2) m)
  rw [← qPochhammer_rho_mul_neg q m]
  field_simp [hne]

private lemma neg_one_zpow_mul_rho_zpow (j : ℤ) :
    (-1 : ℂ) ^ j * rhoConst ^ (2 * j) = rhoConst ^ (-j) := by
  rw [neg_one_zpow_eq_rhoConst, ← zpow_add₀ rhoConst_ne_zero,
    show (3 : ℤ) * j + 2 * j = -j + 6 * j by ring,
    zpow_add₀ rhoConst_ne_zero, rhoConst_six_zpow, mul_one]

/-- Even-part Hecke-type identity for $U(q)$: for $\lVert q \rVert < 1$,
$(q^4; q^4)_\infty U(q) \mid \mathcal{S}_{2, 0} =
\sum_{n = 0}^\infty (-1)^n q^{6 n^2 + 4 n} (1 + q^{4 n + 2})
\left(1 + \sum_{j = 1}^n C_j q^{-2 j^2}\right)$. -/
theorem sieveFilter_two_zero_heckeU {q : ℂ} (hq : ‖q‖ < 1) :
    sieveFilter 2 0 (fun w ↦ TauCeti.qPochhammerInf (w ^ 4) (w ^ 4) * heckeU w) q =
      ∑' n : ℕ, (-1 : ℂ) ^ n * q ^ (6 * n ^ 2 + 4 * n) * (1 + q ^ (4 * n + 2)) *
        (1 + ∑ j ∈ Finset.Icc 1 n, cyclotomicCoeffC j * q ^ (-(2 * (j : ℤ) ^ 2))) := by
  have hcongr :
      sieveFilter 2 0 (fun w ↦ TauCeti.qPochhammerInf (w ^ 4) (w ^ 4) * heckeU w) q =
        sieveFilter 2 0 (heckePa rhoConst) q := by
    refine sieveFilter_congr fun w hw ↦ ?_
    have hwlt : ‖w‖ < 1 := hw.symm ▸ hq
    rw [heckePa_def]
    exact congrArg (TauCeti.qPochhammerInf (w ^ 4) (w ^ 4) * ·) (heckeSa_rho hwlt).symm
  rw [hcongr, sieveFilter_two_zero_heckePa rhoConst_ne_zero hq]
  refine tsum_congr fun n ↦ ?_
  congr 1
  have hsplit :
      (∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
          (-1 : ℂ) ^ j * rhoConst ^ (2 * j) * q ^ (-(2 * j ^ 2))) =
        1 +
          (∑ j ∈ Finset.Icc (1 : ℤ) (n : ℤ), rhoConst ^ (-j) * q ^ (-(2 * j ^ 2))) +
          ∑ j ∈ Finset.Icc (1 : ℤ) (n : ℤ), rhoConst ^ j * q ^ (-(2 * j ^ 2)) := by
    have hsplit_zero := Finset.add_sum_erase (Finset.Icc (-(n : ℤ)) (n : ℤ))
      (fun j : ℤ ↦ (-1 : ℂ) ^ j * rhoConst ^ (2 * j) * q ^ (-(2 * j ^ 2)))
      (a := (0 : ℤ)) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have h0 : (-1 : ℂ) ^ (0 : ℤ) * rhoConst ^ (2 * (0 : ℤ)) * q ^ (-(2 * (0 : ℤ) ^ 2)) = 1 := by
      simp
    have hbij :
        (∑ j ∈ (Finset.Icc (-(n : ℤ)) (n : ℤ)).erase 0,
            (-1 : ℂ) ^ j * rhoConst ^ (2 * j) * q ^ (-(2 * j ^ 2))) =
          (∑ j ∈ Finset.Icc (1 : ℤ) (n : ℤ), rhoConst ^ (-j) * q ^ (-(2 * j ^ 2))) +
            ∑ j ∈ Finset.Icc (1 : ℤ) (n : ℤ), rhoConst ^ j * q ^ (-(2 * j ^ 2)) := by
      have herase :
          (Finset.Icc (-(n : ℤ)) (n : ℤ)).erase 0 =
            Finset.Icc (1 : ℤ) (n : ℤ) ∪ Finset.Icc (-(n : ℤ)) (-1 : ℤ) := by
        ext j; simp only [Finset.mem_erase, Finset.mem_Icc, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Icc (1 : ℤ) (n : ℤ)) (Finset.Icc (-(n : ℤ)) (-1 : ℤ)) :=
        Finset.disjoint_left.mpr fun j h1 h2 ↦ by
          rw [Finset.mem_Icc] at h1 h2; omega
      rw [herase, Finset.sum_union hdisj]
      congr 1
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [neg_one_zpow_mul_rho_zpow]
      · refine Finset.sum_nbij' (fun j ↦ -j) (fun j ↦ -j) ?_ ?_ ?_ ?_ ?_
        · intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega
        · intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega
        · intro j _; omega
        · intro j _; omega
        · intro j _
          rw [neg_one_zpow_mul_rho_zpow, neg_sq]
    rw [← hsplit_zero, h0, hbij]
    ring
  have hnat :
      (∑ j ∈ Finset.Icc 1 n, cyclotomicCoeffC j * q ^ (-(2 * (j : ℤ) ^ 2))) =
        (∑ j ∈ Finset.Icc (1 : ℤ) (n : ℤ), rhoConst ^ (-j) * q ^ (-(2 * j ^ 2))) +
          ∑ j ∈ Finset.Icc (1 : ℤ) (n : ℤ), rhoConst ^ j * q ^ (-(2 * j ^ 2)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_nbij' (fun j : ℕ ↦ (j : ℤ)) Int.natAbs ?_ ?_ ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega
    · intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega
    · intro j _; rfl
    · intro j hj; rw [Finset.mem_Icc] at hj; omega
    · intro j _
      rw [cyclotomicCoeffC_eq_exp_add]
      change (rhoConst ^ (j : ℤ) + rhoConst ^ (-(j : ℤ))) * q ^ (-(2 * (j : ℤ) ^ 2)) =
        rhoConst ^ (-(j : ℤ)) * q ^ (-(2 * (j : ℤ) ^ 2)) +
          rhoConst ^ (j : ℤ) * q ^ (-(2 * (j : ℤ) ^ 2))
      ring
  rw [hsplit, hnat]
  ring

/-- Odd-part Hecke-type identity for $U(q)$: for $\lVert q \rVert < 1$,
$(q^4; q^4)_\infty U(q) \mid \mathcal{S}_{2, 1} =
\sum_{n = 0}^\infty (-1)^{n + 1} q^{6 n^2 + 10 n + 3} (1 + q^{4 n + 4})
\sum_{j = 0}^n C_{j - 1} q^{-2 j (j + 1)}$. -/
theorem sieveFilter_two_one_heckeU {q : ℂ} (hq : ‖q‖ < 1) :
    sieveFilter 2 1 (fun w ↦ TauCeti.qPochhammerInf (w ^ 4) (w ^ 4) * heckeU w) q =
      ∑' n : ℕ, (-1 : ℂ) ^ (n + 1) * q ^ (6 * n ^ 2 + 10 * n + 3) * (1 + q ^ (4 * n + 4)) *
        ∑ j ∈ Finset.range (n + 1), cyclotomicCoeffC ((j : ℤ) - 1) *
          q ^ (-(2 * (j : ℤ) * (j + 1))) := by
  have hcongr :
      sieveFilter 2 1 (fun w ↦ TauCeti.qPochhammerInf (w ^ 4) (w ^ 4) * heckeU w) q =
        sieveFilter 2 1 (heckePa rhoConst) q := by
    refine sieveFilter_congr fun w hw ↦ ?_
    have hwlt : ‖w‖ < 1 := hw.symm ▸ hq
    rw [heckePa_def]
    exact congrArg (TauCeti.qPochhammerInf (w ^ 4) (w ^ 4) * ·) (heckeSa_rho hwlt).symm
  rw [hcongr, sieveFilter_two_one_heckePa rhoConst_ne_zero hq]
  refine tsum_congr fun n ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hpair :
      (-1 : ℂ) ^ j * (rhoConst ^ (2 * j + 1) + rhoConst ^ (-((2 * j + 1 : ℕ) : ℤ))) =
        cyclotomicCoeffC ((j : ℤ) - 1) := by
    rw [cyclotomicCoeffC_eq_exp_add ((j : ℤ) - 1)]
    change (-1 : ℂ) ^ j * (rhoConst ^ (2 * j + 1) + rhoConst ^ (-((2 * j + 1 : ℕ) : ℤ))) =
      rhoConst ^ ((j : ℤ) - 1) + rhoConst ^ (-((j : ℤ) - 1))
    rw [← zpow_natCast (-1 : ℂ) j, neg_one_zpow_eq_rhoConst, ← zpow_natCast rhoConst (2 * j + 1),
      mul_add, ← zpow_add₀ rhoConst_ne_zero, ← zpow_add₀ rhoConst_ne_zero]
    have ht1 : (3 : ℤ) * j + ((2 * j + 1 : ℕ) : ℤ) = -((j : ℤ) - 1) + 6 * j := by
      push_cast; ring
    have ht2 : (3 : ℤ) * j + -((2 * j + 1 : ℕ) : ℤ) = ((j : ℤ) - 1) := by
      push_cast; ring
    rw [ht1, ht2, zpow_add₀ rhoConst_ne_zero, rhoConst_six_zpow, mul_one, add_comm]
  rw [hpair]

/-- Specialization $S_\omega(q) = V(q)$ for $\omega = e^{2 \pi i / 3}$ and $\lVert q \rVert < 1$. -/
theorem heckeSa_omega {q : ℂ} (hq : ‖q‖ < 1) :
    heckeSa (Complex.exp (2 * Real.pi * Complex.I / 3)) q = heckeV q := by
  rw [heckeSa_def, heckeV_def]
  refine tsum_congr fun m ↦ ?_
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  have hne : TauCeti.qPochhammer q (q ^ 2) m ≠ 0 := qPochhammer_ne_zero_of_lt_one hq hq2 m
  change TauCeti.qPochhammer (omegaConst * q) (q ^ 2) m *
      TauCeti.qPochhammer (q / omegaConst) (q ^ 2) m * q ^ (2 * m) /
      TauCeti.qPochhammer (-(q ^ 2)) (q ^ 2) m =
    TauCeti.qPochhammer (q ^ 3) (q ^ 6) m * q ^ (2 * m) /
      (TauCeti.qPochhammer q (q ^ 2) m * TauCeti.qPochhammer (-(q ^ 2)) (q ^ 2) m)
  rw [← qPochhammer_omega_mul_pos q m]
  field_simp [hne]

private lemma neg_one_zpow_mul_omega_zpow (j : ℤ) :
    (-1 : ℂ) ^ j * omegaConst ^ (2 * j) = rhoConst ^ j := by
  rw [neg_one_zpow_eq_rhoConst, omegaConst_eq_rhoConst_sq_zpow, ← zpow_mul,
    ← zpow_add₀ rhoConst_ne_zero, show (3 : ℤ) * j + 2 * (2 * j) = j + 6 * j by ring,
    zpow_add₀ rhoConst_ne_zero, rhoConst_six_zpow, mul_one]

/-- Even-part Hecke-type identity for $V(q)$: for $\lVert q \rVert < 1$,
$(q^4; q^4)_\infty V(q) \mid \mathcal{S}_{2, 0} =
\sum_{n = 0}^\infty (-1)^n q^{6 n^2 + 4 n} (1 + q^{4 n + 2})
\left(1 + \sum_{j = 1}^n D_j q^{-2 j^2}\right)$. -/
theorem sieveFilter_two_zero_heckeV {q : ℂ} (hq : ‖q‖ < 1) :
    sieveFilter 2 0 (fun w ↦ TauCeti.qPochhammerInf (w ^ 4) (w ^ 4) * heckeV w) q =
      ∑' n : ℕ, (-1 : ℂ) ^ n * q ^ (6 * n ^ 2 + 4 * n) * (1 + q ^ (4 * n + 2)) *
        (1 + ∑ j ∈ Finset.Icc 1 n, cyclotomicCoeffD j * q ^ (-(2 * (j : ℤ) ^ 2))) := by
  have hcongr :
      sieveFilter 2 0 (fun w ↦ TauCeti.qPochhammerInf (w ^ 4) (w ^ 4) * heckeV w) q =
        sieveFilter 2 0 (heckePa omegaConst) q := by
    refine sieveFilter_congr fun w hw ↦ ?_
    have hwlt : ‖w‖ < 1 := hw.symm ▸ hq
    rw [heckePa_def]
    exact congrArg (TauCeti.qPochhammerInf (w ^ 4) (w ^ 4) * ·) (heckeSa_omega hwlt).symm
  rw [hcongr, sieveFilter_two_zero_heckePa omegaConst_ne_zero hq]
  refine tsum_congr fun n ↦ ?_
  congr 1
  have hsplit :
      (∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
          (-1 : ℂ) ^ j * omegaConst ^ (2 * j) * q ^ (-(2 * j ^ 2))) =
        1 +
          (∑ j ∈ Finset.Icc (1 : ℤ) (n : ℤ), rhoConst ^ j * q ^ (-(2 * j ^ 2))) +
          ∑ j ∈ Finset.Icc (1 : ℤ) (n : ℤ), rhoConst ^ (-j) * q ^ (-(2 * j ^ 2)) := by
    have hsplit_zero := Finset.add_sum_erase (Finset.Icc (-(n : ℤ)) (n : ℤ))
      (fun j : ℤ ↦ (-1 : ℂ) ^ j * omegaConst ^ (2 * j) * q ^ (-(2 * j ^ 2)))
      (a := (0 : ℤ)) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have h0 : (-1 : ℂ) ^ (0 : ℤ) * omegaConst ^ (2 * (0 : ℤ)) * q ^ (-(2 * (0 : ℤ) ^ 2)) = 1 :=
      by simp
    have hbij :
        (∑ j ∈ (Finset.Icc (-(n : ℤ)) (n : ℤ)).erase 0,
            (-1 : ℂ) ^ j * omegaConst ^ (2 * j) * q ^ (-(2 * j ^ 2))) =
          (∑ j ∈ Finset.Icc (1 : ℤ) (n : ℤ), rhoConst ^ j * q ^ (-(2 * j ^ 2))) +
            ∑ j ∈ Finset.Icc (1 : ℤ) (n : ℤ), rhoConst ^ (-j) * q ^ (-(2 * j ^ 2)) := by
      have herase :
          (Finset.Icc (-(n : ℤ)) (n : ℤ)).erase 0 =
            Finset.Icc (1 : ℤ) (n : ℤ) ∪ Finset.Icc (-(n : ℤ)) (-1 : ℤ) := by
        ext j; simp only [Finset.mem_erase, Finset.mem_Icc, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Icc (1 : ℤ) (n : ℤ)) (Finset.Icc (-(n : ℤ)) (-1 : ℤ)) :=
        Finset.disjoint_left.mpr fun j h1 h2 ↦ by
          rw [Finset.mem_Icc] at h1 h2; omega
      rw [herase, Finset.sum_union hdisj]
      congr 1
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [neg_one_zpow_mul_omega_zpow]
      · refine Finset.sum_nbij' (fun j ↦ -j) (fun j ↦ -j) ?_ ?_ ?_ ?_ ?_
        · intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega
        · intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega
        · intro j _; omega
        · intro j _; omega
        · intro j _
          rw [neg_one_zpow_mul_omega_zpow, neg_neg, neg_sq]
    rw [← hsplit_zero, h0, hbij]
    ring
  have hnat :
      (∑ j ∈ Finset.Icc 1 n, cyclotomicCoeffD j * q ^ (-(2 * (j : ℤ) ^ 2))) =
        (∑ j ∈ Finset.Icc (1 : ℤ) (n : ℤ), rhoConst ^ j * q ^ (-(2 * j ^ 2))) +
          ∑ j ∈ Finset.Icc (1 : ℤ) (n : ℤ), rhoConst ^ (-j) * q ^ (-(2 * j ^ 2)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_nbij' (fun j : ℕ ↦ (j : ℤ)) Int.natAbs ?_ ?_ ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega
    · intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega
    · intro j _; rfl
    · intro j hj; rw [Finset.mem_Icc] at hj; omega
    · intro j _
      rw [cyclotomicCoeffD_eq_cyclotomicCoeffC, cyclotomicCoeffC_eq_exp_add]
      change (rhoConst ^ (j : ℤ) + rhoConst ^ (-(j : ℤ))) * q ^ (-(2 * (j : ℤ) ^ 2)) =
        rhoConst ^ (j : ℤ) * q ^ (-(2 * (j : ℤ) ^ 2)) +
          rhoConst ^ (-(j : ℤ)) * q ^ (-(2 * (j : ℤ) ^ 2))
      ring
  rw [hsplit, hnat]
  ring

/-- Odd-part Hecke-type identity for $V(q)$: for $\lVert q \rVert < 1$,
$(q^4; q^4)_\infty V(q) \mid \mathcal{S}_{2, 1} =
\sum_{n = 0}^\infty (-1)^{n + 1} q^{6 n^2 + 10 n + 3} (1 + q^{4 n + 4})
\sum_{j = 0}^n D_{j + 2} q^{-2 j (j + 1)}$. -/
theorem sieveFilter_two_one_heckeV {q : ℂ} (hq : ‖q‖ < 1) :
    sieveFilter 2 1 (fun w ↦ TauCeti.qPochhammerInf (w ^ 4) (w ^ 4) * heckeV w) q =
      ∑' n : ℕ, (-1 : ℂ) ^ (n + 1) * q ^ (6 * n ^ 2 + 10 * n + 3) * (1 + q ^ (4 * n + 4)) *
        ∑ j ∈ Finset.range (n + 1), cyclotomicCoeffD ((j : ℤ) + 2) *
          q ^ (-(2 * (j : ℤ) * (j + 1))) := by
  have hcongr :
      sieveFilter 2 1 (fun w ↦ TauCeti.qPochhammerInf (w ^ 4) (w ^ 4) * heckeV w) q =
        sieveFilter 2 1 (heckePa omegaConst) q := by
    refine sieveFilter_congr fun w hw ↦ ?_
    have hwlt : ‖w‖ < 1 := hw.symm ▸ hq
    rw [heckePa_def]
    exact congrArg (TauCeti.qPochhammerInf (w ^ 4) (w ^ 4) * ·) (heckeSa_omega hwlt).symm
  rw [hcongr, sieveFilter_two_one_heckePa omegaConst_ne_zero hq]
  refine tsum_congr fun n ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hpair :
      (-1 : ℂ) ^ j * (omegaConst ^ (2 * j + 1) + omegaConst ^ (-((2 * j + 1 : ℕ) : ℤ))) =
        cyclotomicCoeffD ((j : ℤ) + 2) := by
    rw [cyclotomicCoeffD_eq_cyclotomicCoeffC, cyclotomicCoeffC_eq_exp_add ((j : ℤ) + 2)]
    change (-1 : ℂ) ^ j * (omegaConst ^ (2 * j + 1) + omegaConst ^ (-((2 * j + 1 : ℕ) : ℤ))) =
      rhoConst ^ ((j : ℤ) + 2) + rhoConst ^ (-((j : ℤ) + 2))
    rw [← zpow_natCast (-1 : ℂ) j, neg_one_zpow_eq_rhoConst,
      ← zpow_natCast omegaConst (2 * j + 1), omegaConst_eq_rhoConst_sq_zpow, ← zpow_mul,
      ← zpow_mul, mul_add, ← zpow_add₀ rhoConst_ne_zero, ← zpow_add₀ rhoConst_ne_zero]
    have ht1 : (3 : ℤ) * j + 2 * ((2 * j + 1 : ℕ) : ℤ) = ((j : ℤ) + 2) + 6 * j := by
      push_cast; ring
    have ht2 : (3 : ℤ) * j + 2 * -((2 * j + 1 : ℕ) : ℤ) = -((j : ℤ) + 2) := by
      push_cast; ring
    rw [ht1, ht2, zpow_add₀ rhoConst_ne_zero, rhoConst_six_zpow, mul_one]
  rw [hpair]

end CyclotomicSpecializations

end Papers.arxiv_2605_15107
