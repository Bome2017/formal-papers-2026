module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George E. Andrews, Mohamed El Bachraoui,
   "On a two-color partition series and its companions", arXiv:2606.30208v1,
   https://arxiv.org/abs/2606.30208v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.EReal.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Order.LiminfLimsup
public import Papers.arxiv_2606_30208.Analytic

import Mathlib.FieldTheory.Finite.Basic

/-!
# Quintic Self-Similarity, Parity Structure, and Local Obstructions for $C(q)$

Arithmetic and structural properties of the eta-normalized companion series
$C(q) = (q; q)_\infty T_o(q) = \sum_{n \ge 0} c(n) q^n$ for George E. Andrews and
Mohamed El Bachraoui, *"On a two-color partition series and its companions"*
(`arXiv:2606.30208`), formalized under standard Lean axioms.

## Main declarations

* `fiveResiduePart`, `fiveResiduePart_eq_X_pow_mul_expand_dissect`, `fiveResiduePart_mul`,
  `fiveResiduePart_one_qPochInf`, `fiveResiduePart_three_psiSeries`,
  `fiveResiduePart_three_thetaSeries`, `fiveResiduePart_one_PSeries`: modulo-$5$ subseries.
* `dissect_five_three_CSeries`, `hasSum_cCoeff_five_mul_add_three`,
  `cCoeff_twentyFive_mul_add_eight`, `cCoeff_twentyFive_mul_add_thirteen`,
  `cCoeff_twentyFive_mul_add_eighteen`, `cCoeff_twentyFive_mul_add_twentyThree`,
  `cCoeff_twentyFive_mul_add_twentyEight`, `cCoeff_twentyFive_mul_add_three`,
  `cCoeff_twentyEight`, `infinite_cCoeff_pos`, `infinite_cCoeff_neg`,
  `exists_sign_change_cCoeff`: quintic self-similarity, vanishing modulo $25$, and sign changes.
* `cEvenPentSeries`, `cOddTriSeries`, `cOddPentSeries`, `cEvenTriSeries`,
  `X_mul_CSeries_eq_parity_split`, `CSeries_eq_parity_split`: parity-split structure of $C(q)$.
* `exists_sq_add_three_mul_sq_of_cCoeff_ne_zero`, `cCoeff_eq_zero_of_odd_padicValNat`,
  `existsUnique_mod_p_six_mul_add_seven`, `card_lifts_mod_p_sq_six_mul_add_seven`,
  `existsUnique_lift_mod_p_sq_six_mul_add_seven`, `card_vanishing_lifts_mod_p_sq`,
  `cCoeff_mul_p_sq_add_eq_zero`, `cCoeff_oneHundredTwentyOne_mul_add_eq_zero`: binary quadratic
  form support $24 n + 28 = x^2 + 3 y^2$ and modulo-$p^2$ vanishing progressions ($p \equiv 2$).
* `cCoeff_9884`, `cCoeff_11956`, `cCoeff_94836`, `cCoeff_310324`, `CCoeffLimsupConjecture`,
  `CCoeffLiminfConjecture`, `CCoeffUnboundedConjecture`: explicit values and open conjectures.

## Source correspondence

Corresponds to `arXiv:2606.30208`:
* Section 1 (`thm:C-recursions`, `thm:C-local`, `cor:C-local-progressions`, $p = 11$):
  `cCoeff_twentyFive_mul_add_eight`, `cCoeff_twentyFive_mul_add_thirteen`,
  `cCoeff_twentyFive_mul_add_eighteen`, `cCoeff_twentyFive_mul_add_twentyThree`,
  `cCoeff_twentyFive_mul_add_twentyEight`, `infinite_cCoeff_pos`, `infinite_cCoeff_neg`,
  `exists_sign_change_cCoeff`, `exists_sq_add_three_mul_sq_of_cCoeff_ne_zero`,
  `cCoeff_eq_zero_of_odd_padicValNat`, `existsUnique_mod_p_six_mul_add_seven`,
  `card_lifts_mod_p_sq_six_mul_add_seven`, `existsUnique_lift_mod_p_sq_six_mul_add_seven`,
  `card_vanishing_lifts_mod_p_sq`, `cCoeff_mul_p_sq_add_eq_zero`,
  `cCoeff_oneHundredTwentyOne_mul_add_eq_zero`.
* Section 4 (`prop:C-structure`, `C-parity-2`) and Section 7 (`sec:proof-Te-C`, `C-parity-1`):
  `cEvenPentSeries`, `cOddTriSeries`, `cOddPentSeries`, `cEvenTriSeries`,
  `X_mul_CSeries_eq_parity_split`, `CSeries_eq_parity_split`.
* Section 6 (`sec:proof-C-recursions`, `lem:five-parts`, `lem:C-quintic`, `C-quintic`):
  `fiveResiduePart`, `fiveResiduePart_one_qPochInf`, `fiveResiduePart_three_psiSeries`,
  `fiveResiduePart_three_thetaSeries`, `fiveResiduePart_one_PSeries`,
  `dissect_five_three_CSeries`, `hasSum_cCoeff_five_mul_add_three`,
  `cCoeff_twentyFive_mul_add_three`, `cCoeff_twentyEight`.
* Section 8 (`sec:proof-C-local`): quadratic-form support constraint and modulo-$p^2$ vanishing.
* Section 11 (`sec:remarks`, Remark on large values and Conjecture `limsup`/`liminf`):
  `cCoeff_9884`, `cCoeff_11956`, `cCoeff_94836`, `cCoeff_310324`, `CCoeffLimsupConjecture`,
  `CCoeffLiminfConjecture`, `CCoeffUnboundedConjecture`.
-/

public section

namespace Papers.arxiv_2606_30208

open PowerSeries QAnalogue
open scoped PowerSeries.WithPiTopology

/-! ### Private Cutoff and Convergence Helpers -/

private lemma coeff_eq_of_X_pow_dvd_sub {R : Type*} [CommRing R] {f g : R⟦X⟧} {d : ℕ}
    (h : (X : R⟦X⟧) ^ (d + 1) ∣ f - g) : coeff d f = coeff d g := by
  simpa [sub_eq_zero] using X_pow_dvd_iff.mp h d (Nat.lt_succ_self d)

private lemma coeff_cutoff_eq_of_dvd {R : Type*} [CommRing R] (f : ℕ → R⟦X⟧)
    (hf : ∀ d n, d + 1 ≤ n → (X : R⟦X⟧) ^ (d + 1) ∣ f n) {d N : ℕ} (hd : d + 1 ≤ N) :
    coeff d (PowerSeries.mk fun k ↦ coeff k (∑ n ∈ Finset.range (k + 1), f n)) =
      coeff d (∑ n ∈ Finset.range N, f n) := by
  rw [coeff_mk, ← Finset.sum_sdiff (Finset.range_mono hd), map_add,
    show coeff d (∑ n ∈ Finset.range N \ Finset.range (d + 1), f n) = 0 from by
      rw [map_sum]; refine Finset.sum_eq_zero fun n hn ↦ ?_
      rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hn
      exact X_pow_dvd_iff.mp (hf d n (by omega)) d (Nat.lt_succ_self d), zero_add]

private lemma hasSum_of_cutoff {R : Type*} [CommRing R] [TopologicalSpace R]
    (f : ℕ → R⟦X⟧) (hf : ∀ d n, d + 1 ≤ n → (X : R⟦X⟧) ^ (d + 1) ∣ f n) :
    HasSum f (PowerSeries.mk fun d ↦ coeff d (∑ n ∈ Finset.range (d + 1), f n)) := by
  rw [WithPiTopology.hasSum_iff_hasSum_coeff]; intro d; rw [coeff_mk, map_sum]
  exact hasSum_sum_of_ne_finset_zero fun n hn ↦ X_pow_dvd_iff.mp
    (hf d n (Nat.le_of_not_lt (Finset.mem_range.not.mp hn))) d (Nat.lt_succ_self d)

private lemma hasSum_mk_coeff {R : Type*} [CommRing R] [TopologicalSpace R] (a : ℕ → R) :
    HasSum (fun n : ℕ ↦ C (a n) * (X : R⟦X⟧) ^ n) (PowerSeries.mk a) := by
  convert hasSum_of_cutoff (fun n : ℕ ↦ C (a n) * (X : R⟦X⟧) ^ n) (fun d n hn ↦
    dvd_mul_of_dvd_right (pow_dvd_pow X hn) _) using 1
  ext d; rw [coeff_mk, coeff_mk, map_sum, Finset.sum_eq_single d]
  · simp [coeff_X_pow]
  · intro b _ hbd; simp [coeff_X_pow, hbd.symm]
  · intro hd; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self d)) hd

private lemma sum_range_pair {M : Type*} [AddCommMonoid M] (f : ℕ → M) (N : ℕ) :
    ∑ r ∈ Finset.range (2 * N), f r = ∑ m ∈ Finset.range N, (f (2 * m) + f (2 * m + 1)) := by
  induction N with
  | zero => simp
  | succ N ih => rw [show 2 * (N + 1) = 2 * N + 1 + 1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, Finset.sum_range_succ, add_assoc]

/-! ### Modulo-Five Subseries Extraction -/

/-- Modulo-$5$ subseries $F^{(r)}(X) = \sum_{n \equiv r \pmod 5} ([X^n] F) X^n$ in `R⟦X⟧`. -/
noncomputable def fiveResiduePart {R : Type*} [CommRing R] (r : ℕ) (F : R⟦X⟧) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ if n % 5 = r % 5 then coeff n F else 0

theorem fiveResiduePart_def {R : Type*} [CommRing R] (r : ℕ) (F : R⟦X⟧) :
    fiveResiduePart r F = PowerSeries.mk fun n ↦ if n % 5 = r % 5 then coeff n F else 0 := by rfl

@[simp, grind =] theorem coeff_fiveResiduePart {R : Type*} [CommRing R] (r n : ℕ) (F : R⟦X⟧) :
    coeff n (fiveResiduePart r F) = if n % 5 = r % 5 then coeff n F else 0 := by
  exact coeff_mk n _

@[simp, grind =] theorem fiveResiduePart_add {R : Type*} [CommRing R] (r : ℕ) (F G : R⟦X⟧) :
    fiveResiduePart r (F + G) = fiveResiduePart r F + fiveResiduePart r G := by
  ext n; simp only [coeff_fiveResiduePart, map_add]; split_ifs <;> simp

@[simp, grind =] theorem fiveResiduePart_neg {R : Type*} [CommRing R] (r : ℕ) (F : R⟦X⟧) :
    fiveResiduePart r (-F) = -fiveResiduePart r F := by
  ext n; simp only [coeff_fiveResiduePart, map_neg]; split_ifs <;> simp

@[simp, grind =] theorem fiveResiduePart_sub {R : Type*} [CommRing R] (r : ℕ) (F G : R⟦X⟧) :
    fiveResiduePart r (F - G) = fiveResiduePart r F - fiveResiduePart r G := by
  ext n; simp only [coeff_fiveResiduePart, map_sub]; split_ifs <;> simp

theorem map_fiveResiduePart {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (r : ℕ)
    (F : R⟦X⟧) :
    PowerSeries.map φ (fiveResiduePart r F) = fiveResiduePart r (PowerSeries.map φ F) := by
  ext n; simp only [coeff_map, coeff_fiveResiduePart]; split_ifs <;> simp

/-- Relation $F^{(r)}(X) = X^r (\mathrm{dissect}_{5, r} F)(X^5)$ for $r < 5$. -/
theorem fiveResiduePart_eq_X_pow_mul_expand_dissect {R : Type*} [CommRing R] {r : ℕ} (hr : r < 5)
    (F : R⟦X⟧) : fiveResiduePart r F = (X : R⟦X⟧) ^ r * expand 5 (by decide) (dissect 5 r F) := by
  ext n; rw [coeff_fiveResiduePart, coeff_X_pow_mul']; split_ifs with hmod hrle hrle
  · rw [show n - r = 5 * (n / 5) by omega, coeff_expand_mul, coeff_dissect,
      show 5 * (n / 5) + r = n by omega]
  · exfalso; omega
  · exact (coeff_expand_of_not_dvd 5 (by decide) _ fun ⟨k, hk⟩ ↦ hmod (by omega)).symm
  · rfl

/-- Modulo-$5$ residue extraction of a product $F G$ decomposed over the five residue pairs. -/
theorem fiveResiduePart_mul {R : Type*} [CommRing R] (r : ℕ) (F G : R⟦X⟧) :
    fiveResiduePart r (F * G) =
      ∑ a ∈ Finset.range 5, fiveResiduePart a F * fiveResiduePart (5 + r % 5 - a) G := by
  ext n; rw [coeff_fiveResiduePart, map_sum, coeff_mul]; simp_rw [coeff_mul]
  split_ifs with hn
  · symm; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [Finset.mem_antidiagonal] at hp; rw [Finset.sum_eq_single (p.1 % 5)]
    · rw [coeff_fiveResiduePart, coeff_fiveResiduePart]
      split_ifs <;> first | rfl | (exfalso; omega)
    · intro a ha hne; rw [Finset.mem_range] at ha; rw [coeff_fiveResiduePart,
        ite_eq_right_iff.mpr fun _ ↦ False.elim (hne (by omega)), zero_mul]
    · intro hmem; exact absurd (Finset.mem_range.mpr (Nat.mod_lt p.1 (by decide))) hmem
  · symm; refine Finset.sum_eq_zero fun a ha ↦ Finset.sum_eq_zero fun p hp ↦ ?_
    rw [Finset.mem_range] at ha; rw [Finset.mem_antidiagonal] at hp
    rw [coeff_fiveResiduePart, coeff_fiveResiduePart]
    split_ifs <;> first | (exfalso; omega) | exact mul_zero _ | exact zero_mul _

/-- Factorization $(F G)^{(r)} = F^{(a)} G^{(b)}$ when $(a, b)$ is the unique supporting pair. -/
theorem fiveResiduePart_mul_of_unique_pair {R : Type*} [CommRing R] {r a b : ℕ} {F G : R⟦X⟧}
    (hab : (a + b) % 5 = r % 5)
    (huniq : ∀ i j : ℕ, (i + j) % 5 = r % 5 → coeff i F ≠ 0 → coeff j G ≠ 0 →
      i % 5 = a % 5 ∧ j % 5 = b % 5) :
    fiveResiduePart r (F * G) = fiveResiduePart a F * fiveResiduePart b G := by
  ext n; rw [coeff_fiveResiduePart, coeff_mul, coeff_mul]; split_ifs with hn
  · refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [Finset.mem_antidiagonal] at hp; rw [coeff_fiveResiduePart, coeff_fiveResiduePart]
    by_cases hF : coeff p.1 F = 0; · simp [hF]
    by_cases hG : coeff p.2 G = 0; · simp [hG]
    obtain ⟨h1, h2⟩ := huniq p.1 p.2 (by omega) hF hG
    rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h, ite_eq_left_iff.mpr fun h ↦ absurd h2 h]
  · symm; refine Finset.sum_eq_zero fun p hp ↦ ?_
    rw [Finset.mem_antidiagonal] at hp; rw [coeff_fiveResiduePart, coeff_fiveResiduePart]
    split_ifs <;> first | (exfalso; omega) | exact mul_zero _ | exact zero_mul _

/-! ### Pentagonal and Triangular Arithmetic Helpers -/

private lemma two_mul_pentagonal_int (m : ℤ) : 2 * (pentagonal m : ℤ) = m * (3 * m - 1) := by
  have hdvd : (2 : ℤ) ∣ m * (3 * m - 1) := by
    obtain ⟨q, rfl | rfl⟩ := Int.even_or_odd' m
    · exact ⟨q * (6 * q - 1), by ring⟩
    · exact ⟨(2 * q + 1) * (3 * q + 1), by ring⟩
  have hnonneg : 0 ≤ m * (3 * m - 1) := by
    rcases le_or_gt m 0 with hm | hm; · nlinarith
    have : 1 ≤ m := by omega
    nlinarith
  rw [pentagonal_def, Int.toNat_of_nonneg (Int.ediv_nonneg hnonneg (by decide))]
  exact Int.mul_ediv_cancel' hdvd

private lemma two_mul_pent_nat (n : ℕ) : 2 * (n * (3 * n + 1) / 2) = n * (3 * n + 1) := by
  refine Nat.mul_div_cancel' ?_; rcases Nat.even_or_odd n with ⟨q, rfl⟩ | ⟨q, rfl⟩
  · exact ⟨q * (3 * (q + q) + 1), by ring⟩
  · exact ⟨(2 * q + 1) * (3 * q + 2), by ring⟩

private lemma pentagonal_neg_nat (n : ℕ) : pentagonal (-(n : ℤ)) = n * (3 * n + 1) / 2 := by
  have h1 := two_mul_pentagonal_int (-(n : ℤ)); have h2 := two_mul_pent_nat n
  have h3 : 2 * ((n * (3 * n + 1) / 2 : ℕ) : ℤ) = -(n : ℤ) * (3 * -(n : ℤ) - 1) := by
    push_cast; linarith
  omega

private lemma pentagonal_succ_nat (n : ℕ) :
    pentagonal ((n : ℤ) + 1) = n * (3 * n + 1) / 2 + (2 * n + 1) := by
  have h1 := two_mul_pentagonal_int ((n : ℤ) + 1); have h2 := two_mul_pent_nat n
  have h3 : 2 * ((n * (3 * n + 1) / 2 + (2 * n + 1) : ℕ) : ℤ) =
      ((n : ℤ) + 1) * (3 * ((n : ℤ) + 1) - 1) := by push_cast; linarith
  omega

private lemma pentagonal_mod_five_cases (m : ℤ) :
    (pentagonal m % 5 = 0 ∨ pentagonal m % 5 = 1 ∨ pentagonal m % 5 = 2) ∧
      (pentagonal m % 5 = 1 ↔ m % 5 = 1) := by
  have h2 := two_mul_pentagonal_int m; set q := m / 5; set r := m % 5
  have h : 2 * (pentagonal m : ℤ) = 5 * (15 * q ^ 2 + 6 * q * r - q) + r * (3 * r - 1) :=
    h2.trans (by rw [show m = 5 * q + r by omega]; ring)
  rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4) with hr | hr | hr | hr | hr <;>
    (rw [hr] at h; omega)

private lemma pentagonal_one_sub_five_mul (k : ℤ) :
    pentagonal (1 - 5 * k) = 25 * pentagonal k + 1 := by
  have h1 := two_mul_pentagonal_int (1 - 5 * k); have h2 := two_mul_pentagonal_int k
  have h3 : (1 - 5 * k) * (3 * (1 - 5 * k) - 1) = 25 * (k * (3 * k - 1)) + 2 := by ring
  omega

private lemma notMem_range_pentagonal_of_mod_one {d : ℕ}
    (h : ¬∃ k : ℤ, d = 25 * pentagonal k) (hmod : (d + 1) % 5 = 1) :
    d + 1 ∉ Set.range pentagonal := fun ⟨m, hm⟩ ↦ by
  have hm1 : m % 5 = 1 := (pentagonal_mod_five_cases m).2.mp (by omega)
  set k : ℤ := (1 - m) / 5; rw [show m = 1 - 5 * k by omega, pentagonal_one_sub_five_mul] at hm
  exact h ⟨k, by omega⟩

private lemma two_mul_tri_nat (r : ℕ) : 2 * (r * (r + 1) / 2) = r * (r + 1) :=
  Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self r))

private lemma tri_mod_five_cases (r : ℕ) :
    ((r * (r + 1) / 2) % 5 = 0 ∨ (r * (r + 1) / 2) % 5 = 1 ∨ (r * (r + 1) / 2) % 5 = 3) ∧
      ((r * (r + 1) / 2) % 5 = 3 ↔ r % 5 = 2) := by
  have h2 := two_mul_tri_nat r; set q := r / 5; set s := r % 5
  have h : 2 * (r * (r + 1) / 2) = 5 * (5 * q ^ 2 + 2 * q * s + q) + s * (s + 1) :=
    h2.trans (by rw [show r = 5 * q + s by omega]; ring)
  rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4) with hs | hs | hs | hs | hs <;>
    (rw [hs] at h; omega)

private lemma tri_five_mul_add_two (k : ℕ) :
    (5 * k + 2) * (5 * k + 2 + 1) / 2 = 25 * (k * (k + 1) / 2) + 3 := by
  nlinarith [two_mul_tri_nat (5 * k + 2), two_mul_tri_nat k]

private lemma not_isTriangular_add_three {d : ℕ}
    (h : ¬∃ k : ℕ, d = 25 * (k * (k + 1) / 2)) (hmod : (3 + d) % 5 = 3) :
    ¬IsTriangular (3 + d) := fun htri ↦ by
  obtain ⟨r, hr⟩ := isTriangular_iff.mp htri
  have hr2 : r % 5 = 2 := (tri_mod_five_cases r).2.mp (by omega)
  set k := r / 5; rw [show r = 5 * k + 2 by omega, tri_five_mul_add_two] at hr
  exact h ⟨k, by omega⟩

private lemma coeff_pent_eq {R : Type*} [CommRing R] (a b : ℤ) :
    coeff (pentagonal a) ((X : R⟦X⟧) ^ pentagonal b) = if a = b then 1 else 0 := by
  rw [coeff_X_pow]; exact if_congr pentagonal_injective.eq_iff rfl rfl

private lemma coeff_PSeries_pentagonal (R : Type*) [CommRing R] (m : ℤ) :
    coeff (pentagonal m) (PSeries R) = if m ≤ 0 then 1 else -1 := by
  rw [coeff_PSeries, map_sum]; simp_rw [mul_sub, mul_one, ← pow_add, ← pentagonal_succ_nat,
    ← pentagonal_neg_nat, map_sub, coeff_pent_eq]; split_ifs with hm
  · set k := (-m).toNat; have hkm : -(k : ℤ) = m := by omega
    have hkd : k ≤ pentagonal m := by
      rw [← hkm, pentagonal_neg_nat]; rcases k with _ | k; · simp
      nlinarith [two_mul_pent_nat (k + 1)]
    rw [Finset.sum_eq_single k]
    · simp [hkm, show m ≠ (k : ℤ) + 1 by omega]
    · intro n _ hnk; simp [show m ≠ -(n : ℤ) by omega, show m ≠ (n : ℤ) + 1 by omega]
    · intro hk; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hkd)) hk
  · set k := (m - 1).toNat; have hkm : (k : ℤ) + 1 = m := by omega
    have hkd : k ≤ pentagonal m := by rw [← hkm, pentagonal_succ_nat]; omega
    rw [Finset.sum_eq_single k]
    · simp [hkm, show m ≠ -(k : ℤ) by omega]
    · intro n _ hnk; simp [show m ≠ -(n : ℤ) by omega, show m ≠ (n : ℤ) + 1 by omega]
    · intro hk; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hkd)) hk

private lemma coeff_PSeries_of_notMem_range {R : Type*} [CommRing R] {d : ℕ}
    (hd : d ∉ Set.range pentagonal) : coeff d (PSeries R) = 0 := by
  rw [coeff_PSeries, map_sum]; refine Finset.sum_eq_zero fun n _ ↦ ?_
  rw [mul_sub, mul_one, ← pow_add, ← pentagonal_succ_nat, ← pentagonal_neg_nat, map_sub,
    coeff_X_pow, coeff_X_pow, ite_eq_right_iff.mpr (fun h ↦ absurd ⟨-(n : ℤ), h.symm⟩ hd),
    ite_eq_right_iff.mpr (fun h ↦ absurd ⟨(n : ℤ) + 1, h.symm⟩ hd), sub_zero]

private lemma fiveResiduePart_one_of_pentagonal {R : Type*} [CommRing R] (F : R⟦X⟧)
    (h0 : ∀ n ∉ Set.range pentagonal, coeff n F = 0)
    (h1 : ∀ k : ℤ, coeff (pentagonal (1 - 5 * k)) F = -coeff (pentagonal k) F) :
    fiveResiduePart 1 F = -(X : R⟦X⟧) * expand 25 (by decide) F := by
  ext (_ | d); · simp
  rw [coeff_fiveResiduePart, neg_mul, map_neg, coeff_succ_X_mul]; by_cases hdvd : 25 ∣ d
  · obtain ⟨e, rfl⟩ := hdvd
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h, coeff_expand_mul]
    by_cases he : e ∈ Set.range pentagonal
    · obtain ⟨k, rfl⟩ := he
      rw [show 25 * pentagonal k + 1 = pentagonal (1 - 5 * k) from
        (pentagonal_one_sub_five_mul k).symm, h1]
    · rw [h0 e he, neg_zero]
      exact h0 _ (notMem_range_pentagonal_of_mod_one (fun ⟨k, hk⟩ ↦ he ⟨k, by omega⟩) (by omega))
  · rw [coeff_expand_of_not_dvd 25 (by decide) _ hdvd, neg_zero]; split_ifs with hmod
    · exact h0 _ (notMem_range_pentagonal_of_mod_one (fun ⟨k, hk⟩ ↦ hdvd ⟨_, hk⟩) hmod)
    · rfl

private lemma fiveResiduePart_three_of_triangular {R : Type*} [CommRing R] (F : R⟦X⟧)
    (h0 : ∀ n, ¬IsTriangular n → coeff n F = 0)
    (h3 : ∀ k : ℕ, coeff ((5 * k + 2) * (5 * k + 2 + 1) / 2) F = coeff (k * (k + 1) / 2) F) :
    fiveResiduePart 3 F = (X : R⟦X⟧) ^ 3 * expand 25 (by decide) F := by
  ext n; rw [coeff_fiveResiduePart, coeff_X_pow_mul']; by_cases hn3 : 3 ≤ n
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn3
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hn3 h, Nat.add_sub_cancel_left]
    by_cases hdvd : 25 ∣ d
    · obtain ⟨e, rfl⟩ := hdvd
      rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h, coeff_expand_mul]
      by_cases he : IsTriangular e
      · obtain ⟨k, rfl⟩ := isTriangular_iff.mp he
        rw [show 3 + 25 * (k * (k + 1) / 2) = (5 * k + 2) * (5 * k + 2 + 1) / 2 by
          linarith [tri_five_mul_add_two k], h3]
      · rw [h0 e he]; exact h0 _ (not_isTriangular_add_three
          (fun ⟨k, hk⟩ ↦ he (isTriangular_iff.mpr ⟨k, by omega⟩)) (by omega))
    · rw [coeff_expand_of_not_dvd 25 (by decide) _ hdvd]; split_ifs with hmod
      · exact h0 _ (not_isTriangular_add_three (fun ⟨k, hk⟩ ↦ hdvd ⟨_, hk⟩) hmod)
      · rfl
  · rw [ite_eq_right_iff.mpr fun _ ↦ by omega, ite_eq_right_iff.mpr fun h ↦ absurd h hn3]

/-! ### Residue Extractions and Quintic Self-Similarity -/

/-- Modulo-$5$ residue-$1$ extraction $((q; q)_\infty)^{(1)} = -q (q^{25}; q^{25})_\infty$. -/
theorem fiveResiduePart_one_qPochInf (R : Type*) [CommRing R] :
    fiveResiduePart 1 (qPochInf (X : R⟦X⟧) X) = -X * qPochInf (X ^ 25) (X ^ 25) := by
  rw [qPochInf_X_X, qPochInf_X_pow_self (by decide)]
  refine fiveResiduePart_one_of_pentagonal _ (fun _ ↦ coeff_pentagonalSeries_eq_zero R) fun k ↦ ?_
  rw [coeff_pentagonalSeries_pentagonal, coeff_pentagonalSeries_pentagonal,
    show 1 - 5 * k = k + 1 + 2 * (-3 * k) by ring, Int.negOnePow_add, Int.negOnePow_two_mul,
    mul_one, Int.negOnePow_add, Int.negOnePow_one]; push_cast; ring

/-- Modulo-$5$ residue-$3$ extraction $(\Psi(q))^{(3)} = q^3 \Psi(q^{25})$. -/
theorem fiveResiduePart_three_psiSeries (R : Type*) [CommRing R] :
    fiveResiduePart 3 (psiSeries R) = (X : R⟦X⟧) ^ 3 * expand 25 (by decide) (psiSeries R) :=
  fiveResiduePart_three_of_triangular _ (fun _ ↦ coeff_psiSeries_of_not_isTriangular) fun k ↦ by
    rw [coeff_psiSeries_tri, coeff_psiSeries_tri]

/-- Modulo-$5$ residue-$3$ extraction $(\Theta(q))^{(3)} = q^3 \Theta(q^{25})$. -/
theorem fiveResiduePart_three_thetaSeries (R : Type*) [CommRing R] :
    fiveResiduePart 3 (thetaSeries R) = (X : R⟦X⟧) ^ 3 * expand 25 (by decide) (thetaSeries R) :=
  fiveResiduePart_three_of_triangular _ (fun _ ↦ coeff_thetaSeries_of_not_isTriangular) fun k ↦ by
    rw [coeff_thetaSeries_tri, coeff_thetaSeries_tri,
      show 5 * k + 2 = k + 2 * (2 * k + 1) by omega, pow_add, pow_mul, neg_one_sq, one_pow,
      mul_one]

/-- Modulo-$5$ residue-$1$ extraction $(P(q))^{(1)} = -q P(q^{25})$. -/
theorem fiveResiduePart_one_PSeries (R : Type*) [CommRing R] :
    fiveResiduePart 1 (PSeries R) = -(X : R⟦X⟧) * expand 25 (by decide) (PSeries R) :=
  fiveResiduePart_one_of_pentagonal _ (fun _ ↦ coeff_PSeries_of_notMem_range) fun k ↦ by
    rw [coeff_PSeries_pentagonal, coeff_PSeries_pentagonal]
    split_ifs <;> first | (exfalso; omega) | simp

private lemma mod_five_of_pent {n : ℕ} (h : n ∈ Set.range pentagonal) :
    n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 := by
  obtain ⟨m, rfl⟩ := h; exact (pentagonal_mod_five_cases m).1
private lemma mod_five_of_tri {n : ℕ} (h : IsTriangular n) :
    n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 3 := by
  obtain ⟨r, rfl⟩ := isTriangular_iff.mp h; exact (tri_mod_five_cases r).1

private lemma dissect_five_three_CSeries_int :
    dissect 5 3 (CSeries ℤ) = -(X : ℤ⟦X⟧) ^ 5 * expand 5 (by decide) (CSeries ℤ) := by
  have h1 : fiveResiduePart 4 (psiSeries ℤ * PSeries ℤ) =
      fiveResiduePart 3 (psiSeries ℤ) * fiveResiduePart 1 (PSeries ℤ) := by
    refine fiveResiduePart_mul_of_unique_pair (by decide) fun i j hij hpsi hP ↦ ?_
    have hi := mod_five_of_tri
      (by by_contra hc; exact hpsi (coeff_psiSeries_of_not_isTriangular hc))
    have hj := mod_five_of_pent (by by_contra hc; exact hP (coeff_PSeries_of_notMem_range hc))
    omega
  have h2 : fiveResiduePart 4 (qPochInf (X : ℤ⟦X⟧) X * thetaSeries ℤ) =
      fiveResiduePart 1 (qPochInf (X : ℤ⟦X⟧) X) * fiveResiduePart 3 (thetaSeries ℤ) := by
    refine fiveResiduePart_mul_of_unique_pair (by decide) fun i j hij hq hth ↦ ?_
    rw [qPochInf_X_X] at hq
    have hi := mod_five_of_pent (by by_contra hc; exact hq (coeff_pentagonalSeries_eq_zero ℤ hc))
    have hj := mod_five_of_tri
      (by by_contra hc; exact hth (coeff_thetaSeries_of_not_isTriangular hc))
    omega
  have hq25 : qPochInf ((X : ℤ⟦X⟧) ^ 25) (X ^ 25) =
      expand 25 (by decide) (qPochInf (X : ℤ⟦X⟧) X) := by
    rw [qPochInf_X_pow_self (by decide), qPochInf_X_X]
  have hrhs25 := congrArg (expand 25 (by decide)) (two_mul_X_mul_CSeries_eq ℤ)
  simp only [map_mul, map_sub, map_ofNat, expand_X] at hrhs25
  have hpart4 : fiveResiduePart 4 (2 * (X : ℤ⟦X⟧) * CSeries ℤ) =
      -2 * (X : ℤ⟦X⟧) ^ 29 * expand 25 (by decide) (CSeries ℤ) := by
    rw [two_mul_X_mul_CSeries_eq ℤ, fiveResiduePart_sub, h1, h2, fiveResiduePart_three_psiSeries,
      fiveResiduePart_one_PSeries, fiveResiduePart_one_qPochInf,
      fiveResiduePart_three_thetaSeries, hq25]
    linear_combination (X : ℤ⟦X⟧) ^ 4 * hrhs25
  ext n; have hcoeff := congrArg (coeff (5 * n + 4)) hpart4
  rw [coeff_fiveResiduePart, ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h] at hcoeff
  have hlhs : coeff (5 * n + 4) (2 * (X : ℤ⟦X⟧) * CSeries ℤ) =
      2 * coeff n (dissect 5 3 (CSeries ℤ)) := by
    rw [mul_assoc, show (2 : ℤ⟦X⟧) = C 2 by simp, coeff_C_mul,
      show 5 * n + 4 = (5 * n + 3) + 1 by omega, coeff_succ_X_mul, coeff_dissect]
  have hrhs : coeff (5 * n + 4) (-2 * (X : ℤ⟦X⟧) ^ 29 * expand 25 (by decide) (CSeries ℤ)) =
      -2 * coeff n ((X : ℤ⟦X⟧) ^ 5 * expand 5 (by decide) (CSeries ℤ)) := by
    have hrew : -2 * (X : ℤ⟦X⟧) ^ 29 * expand 25 (by decide) (CSeries ℤ) =
        C (-2 : ℤ) * ((X : ℤ⟦X⟧) ^ 4 *
          expand 5 (by decide) ((X : ℤ⟦X⟧) ^ 5 * expand 5 (by decide) (CSeries ℤ))) := by
      rw [expand_mul 5 (by decide) 5 (by decide) (CSeries ℤ), map_mul, map_pow, expand_X,
        ← pow_mul]; simp only [map_neg, map_ofNat]; ring
    rw [hrew, coeff_C_mul, coeff_X_pow_mul, coeff_expand_mul]
  rw [hlhs, hrhs] at hcoeff; rw [neg_mul (X ^ 5), map_neg]; omega

/-- Exact quintic self-similarity $\mathrm{dissect}_{5, 3} C(q) = -q^5 C(q^5)$ over `R`. -/
theorem dissect_five_three_CSeries (R : Type*) [CommRing R] :
    dissect 5 3 (CSeries R) = -(X : R⟦X⟧) ^ 5 * expand 5 (by decide) (CSeries R) := by
  rw [← map_CSeries (Int.castRingHom R), dissect_map, dissect_five_three_CSeries_int,
    map_mul, map_neg, map_pow, map_X, map_expand]

/-- Infinite series form $\sum_{n \ge 0} c(5n + 3) q^n = -q^5 C(q^5)$ under `WithPiTopology`. -/
theorem hasSum_cCoeff_five_mul_add_three (R : Type*) [CommRing R] [TopologicalSpace R] :
    HasSum (fun n : ℕ ↦ C (cCoeff (5 * n + 3) : R) * (X : R⟦X⟧) ^ n)
      (-(X : R⟦X⟧) ^ 5 * expand 5 (by decide) (CSeries R)) := by
  rw [← dissect_five_three_CSeries R, show dissect 5 3 (CSeries R) =
    PowerSeries.mk fun n ↦ (cCoeff (5 * n + 3) : R) by
      ext n; rw [coeff_dissect, coeff_mk, intCast_cCoeff]]; exact hasSum_mk_coeff _

/-! ### Vanishing Modulo 25, Exact Recursion, and Infinite Sign Changes -/

private lemma cCoeff_twentyFive_mul_add_of_mod {n r : ℕ} (hr0 : 0 < r) (hr5 : r < 5) :
    cCoeff (25 * n + (5 * r + 3)) = 0 := by
  have h := congrArg (coeff (5 * n + r)) (dissect_five_three_CSeries ℤ)
  rw [coeff_dissect, show 5 * (5 * n + r) + 3 = 25 * n + (5 * r + 3) by omega, ← cCoeff_def,
    neg_mul, map_neg, coeff_X_pow_mul'] at h; rw [h]; split_ifs with hle
  · rw [coeff_expand_of_not_dvd 5 (by decide) _ (by intro ⟨k, hk⟩; omega), neg_zero]
  · exact neg_zero

/-- Vanishing of $c(25n + 8)$ for all $n \ge 0$. -/
theorem cCoeff_twentyFive_mul_add_eight (n : ℕ) : cCoeff (25 * n + 8) = 0 :=
  cCoeff_twentyFive_mul_add_of_mod (r := 1) (by decide) (by decide)

/-- Vanishing of $c(25n + 13)$ for all $n \ge 0$. -/
theorem cCoeff_twentyFive_mul_add_thirteen (n : ℕ) : cCoeff (25 * n + 13) = 0 :=
  cCoeff_twentyFive_mul_add_of_mod (r := 2) (by decide) (by decide)

/-- Vanishing of $c(25n + 18)$ for all $n \ge 0$. -/
theorem cCoeff_twentyFive_mul_add_eighteen (n : ℕ) : cCoeff (25 * n + 18) = 0 :=
  cCoeff_twentyFive_mul_add_of_mod (r := 3) (by decide) (by decide)

/-- Vanishing of $c(25n + 23)$ for all $n \ge 0$. -/
theorem cCoeff_twentyFive_mul_add_twentyThree (n : ℕ) : cCoeff (25 * n + 23) = 0 :=
  cCoeff_twentyFive_mul_add_of_mod (r := 4) (by decide) (by decide)

/-- Exact sign-reversing quintic recursion $c(25n + 28) = -c(n)$ for all $n \ge 0$. -/
theorem cCoeff_twentyFive_mul_add_twentyEight (n : ℕ) : cCoeff (25 * n + 28) = -cCoeff n := by
  have h := congrArg (coeff (5 * n + 5)) (dissect_five_three_CSeries ℤ)
  rw [coeff_dissect, show 5 * (5 * n + 5) + 3 = 25 * n + 28 by omega, ← cCoeff_def,
    neg_mul, map_neg, coeff_X_pow_mul, coeff_expand_mul, ← cCoeff_def] at h; exact h

/-- Shifted quintic recursion $c(25n + 3) = -c(n - 1)$ for $n \ge 1$. -/
theorem cCoeff_twentyFive_mul_add_three {n : ℕ} (hn : 1 ≤ n) :
    cCoeff (25 * n + 3) = -cCoeff (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_sub_cancel_left, show 25 * (1 + m) + 3 = 25 * m + 28 by omega]
  exact cCoeff_twentyFive_mul_add_twentyEight m

/-- Explicit value $c(28) = -1$. -/
theorem cCoeff_twentyEight : cCoeff 28 = -1 := by
  simpa using cCoeff_twentyFive_mul_add_twentyEight 0

private def quinticOrbit : ℕ → ℕ | 0 => 0 | k + 1 => 25 * quinticOrbit k + 28
private lemma quinticOrbit_strictMono : StrictMono quinticOrbit :=
  strictMono_nat_of_lt_succ fun k ↦ by dsimp [quinticOrbit]; omega
private lemma cCoeff_quinticOrbit (k : ℕ) : cCoeff (quinticOrbit k) = (-1 : ℤ) ^ k := by
  induction k with
  | zero => simp [quinticOrbit]
  | succ k ih => rw [quinticOrbit, cCoeff_twentyFive_mul_add_twentyEight, ih, pow_succ]; ring

/-- The sequence $c(n)$ takes strictly positive values infinitely often. -/
theorem infinite_cCoeff_pos : {n : ℕ | 0 < cCoeff n}.Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ ↦ quinticOrbit (2 * k))
    (fun a b hab ↦ by have := quinticOrbit_strictMono.injective hab; omega) fun k ↦ ?_
  dsimp; rw [cCoeff_quinticOrbit, pow_mul, neg_one_sq, one_pow]; decide

/-- The sequence $c(n)$ takes strictly negative values infinitely often. -/
theorem infinite_cCoeff_neg : {n : ℕ | cCoeff n < 0}.Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ ↦ quinticOrbit (2 * k + 1))
    (fun a b hab ↦ by have := quinticOrbit_strictMono.injective hab; omega) fun k ↦ ?_
  dsimp; rw [cCoeff_quinticOrbit, pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]; decide

/-- Beyond every index $N$ there exist indices $k > m \ge N$ with $c(m) c(k) < 0$. -/
theorem exists_sign_change_cCoeff : ∀ N : ℕ, ∃ m ≥ N, ∃ k > m, cCoeff m * cCoeff k < 0 := fun N ↦
  ⟨quinticOrbit N, quinticOrbit_strictMono.id_le N, quinticOrbit (N + 1),
    quinticOrbit_strictMono (Nat.lt_succ_self N), by
      rw [cCoeff_quinticOrbit, cCoeff_quinticOrbit, pow_succ, ← mul_assoc, ← pow_two, ← pow_mul,
        mul_comm N 2, pow_mul, neg_one_sq, one_pow, one_mul]; decide⟩

/-! ### Parity-Split Decomposition of $C(q)$ -/

/-- Even-index pentagonal false theta component $\sum_{n \ge 0} q^{6n^2 + n}(1 - q^{4n + 1})$. -/
noncomputable def cEvenPentSeries (R : Type*) [CommRing R] : R⟦X⟧ :=
  PowerSeries.mk fun d ↦ coeff d (∑ n ∈ Finset.range (d + 1),
    (X : R⟦X⟧) ^ (6 * n ^ 2 + n) * (1 - X ^ (4 * n + 1)))
theorem cEvenPentSeries_def (R : Type*) [CommRing R] :
    cEvenPentSeries R = PowerSeries.mk fun d ↦ coeff d (∑ n ∈ Finset.range (d + 1),
      (X : R⟦X⟧) ^ (6 * n ^ 2 + n) * (1 - X ^ (4 * n + 1))) := by rfl
@[simp, grind =] theorem coeff_cEvenPentSeries (R : Type*) [CommRing R] (d : ℕ) :
    coeff d (cEvenPentSeries R) = coeff d (∑ n ∈ Finset.range (d + 1),
      (X : R⟦X⟧) ^ (6 * n ^ 2 + n) * (1 - X ^ (4 * n + 1))) := by exact coeff_mk d _
theorem map_cEvenPentSeries {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    PowerSeries.map φ (cEvenPentSeries R) = cEvenPentSeries S := by
  ext d; rw [coeff_map, coeff_cEvenPentSeries, ← coeff_map, coeff_cEvenPentSeries]
  congr 1; simp only [map_sum, map_mul, map_pow, map_sub, map_one, map_X]

/-- Convergence of $\sum_{n \ge 0} q^{6n^2 + n}(1 - q^{4n + 1})$ to `cEvenPentSeries R`. -/
theorem hasSum_cEvenPentSeries (R : Type*) [CommRing R] [TopologicalSpace R] :
    HasSum (fun n : ℕ ↦ (X : R⟦X⟧) ^ (6 * n ^ 2 + n) * (1 - X ^ (4 * n + 1)))
      (cEvenPentSeries R) :=
  hasSum_of_cutoff _ fun _ n hn ↦ dvd_mul_of_dvd_left (pow_dvd_pow X (by nlinarith)) _

/-- Odd-index shifted triangular component $\sum_{n \ge 0} q^{2n^2 + 3n}$. -/
noncomputable def cOddTriSeries (R : Type*) [CommRing R] : R⟦X⟧ :=
  PowerSeries.mk fun d ↦ coeff d (∑ n ∈ Finset.range (d + 1), (X : R⟦X⟧) ^ (2 * n ^ 2 + 3 * n))
theorem cOddTriSeries_def (R : Type*) [CommRing R] :
    cOddTriSeries R = PowerSeries.mk fun d ↦
      coeff d (∑ n ∈ Finset.range (d + 1), (X : R⟦X⟧) ^ (2 * n ^ 2 + 3 * n)) := by rfl
@[simp, grind =] theorem coeff_cOddTriSeries (R : Type*) [CommRing R] (d : ℕ) :
    coeff d (cOddTriSeries R) =
      coeff d (∑ n ∈ Finset.range (d + 1), (X : R⟦X⟧) ^ (2 * n ^ 2 + 3 * n)) := by
  exact coeff_mk d _
theorem map_cOddTriSeries {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    PowerSeries.map φ (cOddTriSeries R) = cOddTriSeries S := by
  ext d; rw [coeff_map, coeff_cOddTriSeries, ← coeff_map, coeff_cOddTriSeries]
  congr 1; simp only [map_sum, map_pow, map_X]

/-- Convergence of $\sum_{n \ge 0} q^{2n^2 + 3n}$ to `cOddTriSeries R`. -/
theorem hasSum_cOddTriSeries (R : Type*) [CommRing R] [TopologicalSpace R] :
    HasSum (fun n : ℕ ↦ (X : R⟦X⟧) ^ (2 * n ^ 2 + 3 * n)) (cOddTriSeries R) :=
  hasSum_of_cutoff _ fun _ n hn ↦ pow_dvd_pow X (by nlinarith)

/-- Odd-index shifted pentagonal component $\sum_{n \ge 0} q^{6n^2 + 7n + 1}(1 - q^{4n + 3})$. -/
noncomputable def cOddPentSeries (R : Type*) [CommRing R] : R⟦X⟧ :=
  PowerSeries.mk fun d ↦ coeff d (∑ n ∈ Finset.range (d + 1),
    (X : R⟦X⟧) ^ (6 * n ^ 2 + 7 * n + 1) * (1 - X ^ (4 * n + 3)))
theorem cOddPentSeries_def (R : Type*) [CommRing R] :
    cOddPentSeries R = PowerSeries.mk fun d ↦ coeff d (∑ n ∈ Finset.range (d + 1),
      (X : R⟦X⟧) ^ (6 * n ^ 2 + 7 * n + 1) * (1 - X ^ (4 * n + 3))) := by rfl
@[simp, grind =] theorem coeff_cOddPentSeries (R : Type*) [CommRing R] (d : ℕ) :
    coeff d (cOddPentSeries R) = coeff d (∑ n ∈ Finset.range (d + 1),
      (X : R⟦X⟧) ^ (6 * n ^ 2 + 7 * n + 1) * (1 - X ^ (4 * n + 3))) := by exact coeff_mk d _
theorem map_cOddPentSeries {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    PowerSeries.map φ (cOddPentSeries R) = cOddPentSeries S := by
  ext d; rw [coeff_map, coeff_cOddPentSeries, ← coeff_map, coeff_cOddPentSeries]
  congr 1; simp only [map_sum, map_mul, map_pow, map_sub, map_one, map_X]

/-- Convergence of $\sum_{n \ge 0} q^{6n^2 + 7n + 1}(1 - q^{4n + 3})$ to `cOddPentSeries R`. -/
theorem hasSum_cOddPentSeries (R : Type*) [CommRing R] [TopologicalSpace R] :
    HasSum (fun n : ℕ ↦ (X : R⟦X⟧) ^ (6 * n ^ 2 + 7 * n + 1) * (1 - X ^ (4 * n + 3)))
      (cOddPentSeries R) :=
  hasSum_of_cutoff _ fun _ n hn ↦ dvd_mul_of_dvd_left (pow_dvd_pow X (by nlinarith)) _

/-- Even-index triangular component $\sum_{n \ge 0} q^{2n^2 + n}$. -/
noncomputable def cEvenTriSeries (R : Type*) [CommRing R] : R⟦X⟧ :=
  PowerSeries.mk fun d ↦ coeff d (∑ n ∈ Finset.range (d + 1), (X : R⟦X⟧) ^ (2 * n ^ 2 + n))
theorem cEvenTriSeries_def (R : Type*) [CommRing R] :
    cEvenTriSeries R = PowerSeries.mk fun d ↦
      coeff d (∑ n ∈ Finset.range (d + 1), (X : R⟦X⟧) ^ (2 * n ^ 2 + n)) := by rfl
@[simp, grind =] theorem coeff_cEvenTriSeries (R : Type*) [CommRing R] (d : ℕ) :
    coeff d (cEvenTriSeries R) =
      coeff d (∑ n ∈ Finset.range (d + 1), (X : R⟦X⟧) ^ (2 * n ^ 2 + n)) := by
  exact coeff_mk d _
theorem map_cEvenTriSeries {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    PowerSeries.map φ (cEvenTriSeries R) = cEvenTriSeries S := by
  ext d; rw [coeff_map, coeff_cEvenTriSeries, ← coeff_map, coeff_cEvenTriSeries]
  congr 1; simp only [map_sum, map_pow, map_X]

/-- Convergence of $\sum_{n \ge 0} q^{2n^2 + n}$ to `cEvenTriSeries R`. -/
theorem hasSum_cEvenTriSeries (R : Type*) [CommRing R] [TopologicalSpace R] :
    HasSum (fun n : ℕ ↦ (X : R⟦X⟧) ^ (2 * n ^ 2 + n)) (cEvenTriSeries R) :=
  hasSum_of_cutoff _ fun _ n hn ↦ pow_dvd_pow X (by nlinarith)

private lemma cutoff_signed_even_odd {R : Type*} [CommRing R] (σ : R⟦X⟧) (hσ2 : σ ^ 2 = 1)
    (f g h : ℕ → R⟦X⟧) (hf : ∀ d m, d + 1 ≤ m → (X : R⟦X⟧) ^ (d + 1) ∣ f m)
    (heven : ∀ n, f (2 * n) = g n) (hodd : ∀ n, f (2 * n + 1) = X * h n)
    (hh : ∀ d, (X : R⟦X⟧) ^ (d + 1) ∣ h (d + 1)) :
    PowerSeries.mk (fun d ↦ coeff d (∑ m ∈ Finset.range (d + 1), σ ^ m * f m)) =
      PowerSeries.mk (fun d ↦ coeff d (∑ n ∈ Finset.range (d + 1), g n)) +
        σ * X * PowerSeries.mk (fun d ↦ coeff d (∑ n ∈ Finset.range (d + 1), h n)) := by
  ext d; rw [coeff_cutoff_eq_of_dvd _ (fun e m hm ↦ dvd_mul_of_dvd_right (hf e m hm) _)
    (show d + 1 ≤ 2 * (d + 1) by omega), sum_range_pair, Finset.sum_add_distrib, map_add,
    map_add, coeff_mk]; congr 1
  · congr 1; refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [pow_mul, hσ2, one_pow, one_mul, heven]
  · have hsum : (∑ n ∈ Finset.range (d + 1), σ ^ (2 * n + 1) * f (2 * n + 1)) =
        σ * X * ∑ n ∈ Finset.range (d + 1), h n := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [pow_add, pow_mul, hσ2, one_pow, one_mul, pow_one, hodd]; ring
    rw [hsum]; refine coeff_eq_of_X_pow_dvd_sub ?_
    rw [mul_assoc σ X, mul_assoc σ X, ← mul_sub, ← mul_sub]; refine dvd_mul_of_dvd_right ?_ σ
    rw [X_pow_dvd_iff]; intro e he; rcases e with _ | k; · simp
    rw [coeff_succ_X_mul, map_sub, coeff_mk, sub_eq_zero,
      ← Finset.sum_sdiff (Finset.range_mono (show k + 1 ≤ d + 1 by omega)), map_add,
      show coeff k (∑ n ∈ Finset.range (d + 1) \ Finset.range (k + 1), h n) = 0 from by
        rw [map_sum]; refine Finset.sum_eq_zero fun n hn ↦ ?_
        rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hn
        obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (show k + 1 ≤ n by omega)
        rw [show k + 1 + t = k + t + 1 by omega]
        exact X_pow_dvd_iff.mp (hh (k + t)) k (by omega), zero_add]

private lemma dvd_pent_term {R : Type*} [CommRing R] (d m : ℕ) (hm : d + 1 ≤ m) :
    (X : R⟦X⟧) ^ (d + 1) ∣ X ^ (m * (3 * m + 1) / 2) := by
  refine pow_dvd_pow X ?_; rcases m with _ | k; · omega
  nlinarith [two_mul_pent_nat (k + 1)]
private lemma dvd_tri_term {R : Type*} [CommRing R] (d m : ℕ) (hm : d + 1 ≤ m) :
    (X : R⟦X⟧) ^ (d + 1) ∣ X ^ (m * (m + 1) / 2) := by
  refine pow_dvd_pow X ?_; rcases m with _ | k; · omega
  nlinarith [two_mul_tri_nat (k + 1)]

private lemma CSeries_eq_parity_split_int :
    CSeries ℤ = cEvenPentSeries ℤ * cOddTriSeries ℤ + cOddPentSeries ℤ * cEvenTriSeries ℤ := by
  let : TopologicalSpace ℤ := ⊥; have : DiscreteTopology ℤ := ⟨rfl⟩
  let fP : ℕ → ℤ⟦X⟧ := fun m ↦ X ^ (m * (3 * m + 1) / 2) * (1 - X ^ (2 * m + 1))
  let fT : ℕ → ℤ⟦X⟧ := fun m ↦ X ^ (m * (m + 1) / 2)
  have hP_sign : ∀ (σ : ℤ⟦X⟧), σ ^ 2 = 1 →
      PowerSeries.mk (fun d ↦ coeff d (∑ m ∈ Finset.range (d + 1), σ ^ m * fP m)) =
        cEvenPentSeries ℤ + σ * X * cOddPentSeries ℤ := fun σ hσ ↦ by
    rw [cEvenPentSeries_def, cOddPentSeries_def]
    exact cutoff_signed_even_odd σ hσ fP _ _
      (fun d m hm ↦ dvd_mul_of_dvd_left (dvd_pent_term d m hm) _)
      (fun n ↦ by dsimp [fP]; rw [show 2 * n * (3 * (2 * n) + 1) / 2 = 6 * n ^ 2 + n by
        nlinarith [two_mul_pent_nat (2 * n)], show 2 * (2 * n) + 1 = 4 * n + 1 by omega])
      (fun n ↦ by dsimp [fP]; rw [show (2 * n + 1) * (3 * (2 * n + 1) + 1) / 2 =
        (6 * n ^ 2 + 7 * n + 1) + 1 by nlinarith [two_mul_pent_nat (2 * n + 1)],
        show 2 * (2 * n + 1) + 1 = 4 * n + 3 by omega, pow_succ]; ring)
      (fun d ↦ dvd_mul_of_dvd_left (pow_dvd_pow X (by nlinarith)) _)
  have hT_sign : ∀ (σ : ℤ⟦X⟧), σ ^ 2 = 1 →
      PowerSeries.mk (fun d ↦ coeff d (∑ m ∈ Finset.range (d + 1), σ ^ m * fT m)) =
        cEvenTriSeries ℤ + σ * X * cOddTriSeries ℤ := fun σ hσ ↦ by
    rw [cEvenTriSeries_def, cOddTriSeries_def]
    exact cutoff_signed_even_odd σ hσ fT _ _ dvd_tri_term
      (fun n ↦ by dsimp [fT]; rw [show 2 * n * (2 * n + 1) / 2 = 2 * n ^ 2 + n by
        nlinarith [two_mul_tri_nat (2 * n)]])
      (fun n ↦ by dsimp [fT]; rw [show (2 * n + 1) * (2 * n + 1 + 1) / 2 =
        (2 * n ^ 2 + 3 * n) + 1 by nlinarith [two_mul_tri_nat (2 * n + 1)], pow_succ, mul_comm])
      (fun d ↦ pow_dvd_pow X (by nlinarith))
  have hP : PSeries ℤ = cEvenPentSeries ℤ + X * cOddPentSeries ℤ := by
    rw [show PSeries ℤ = PowerSeries.mk fun d ↦ coeff d (∑ m ∈ Finset.range (d + 1),
      (1 : ℤ⟦X⟧) ^ m * fP m) by ext d; simp [coeff_PSeries, fP], hP_sign 1 (one_pow 2), one_mul]
  have hq : qPochInf (X : ℤ⟦X⟧) X = cEvenPentSeries ℤ - X * cOddPentSeries ℤ := by
    have h1 := WithPiTopology.hasSum_pow_pentagonal_sub_pentagonalSeries ℤ
    have hfun : (fun m : ℕ ↦ (-1 : ℤ⟦X⟧) ^ m * (X ^ pentagonal (-↑m) - X ^ pentagonal (↑m + 1))) =
        fun m ↦ (-1 : ℤ⟦X⟧) ^ m * fP m := by
      funext m; dsimp [fP]; rw [pentagonal_neg_nat, pentagonal_succ_nat, pow_add]; ring
    rw [hfun] at h1
    have h2 := hasSum_of_cutoff (fun m ↦ (-1 : ℤ⟦X⟧) ^ m * fP m)
      fun d m hm ↦ dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_pent_term d m hm) _) _
    rw [qPochInf_X_X, h1.unique h2, hP_sign (-1) neg_one_sq]; ring
  have hpsi : psiSeries ℤ = cEvenTriSeries ℤ + X * cOddTriSeries ℤ := by
    have h1 : HasSum (fun m ↦ (1 : ℤ⟦X⟧) ^ m * fT m) (psiSeries ℤ) :=
      (hasSum_psiSeries ℤ).congr_fun fun m ↦ by simp [fT]
    have h2 := hasSum_of_cutoff (fun m ↦ (1 : ℤ⟦X⟧) ^ m * fT m)
      fun d m hm ↦ dvd_mul_of_dvd_right (dvd_tri_term d m hm) _
    rw [h1.unique h2, hT_sign 1 (one_pow 2), one_mul]
  have hth : thetaSeries ℤ = cEvenTriSeries ℤ - X * cOddTriSeries ℤ := by
    rw [thetaSeries_def]; simpa [fT, sub_eq_add_neg, neg_mul] using hT_sign (-1) neg_one_sq
  have h2 := two_mul_X_mul_CSeries_eq ℤ; rw [hpsi, hP, hq, hth] at h2
  have hlin : 2 * X * CSeries ℤ =
      2 * X * (cEvenPentSeries ℤ * cOddTriSeries ℤ + cOddPentSeries ℤ * cEvenTriSeries ℤ) := by
    linear_combination h2
  ext d; have hd := congrArg (coeff (d + 1)) hlin
  simp only [mul_assoc, show (2 : ℤ⟦X⟧) = C 2 by simp, coeff_C_mul, coeff_succ_X_mul] at hd; omega

/-- Parity-split decomposition of $C(q)$ over any commutative ring `R`. -/
theorem CSeries_eq_parity_split (R : Type*) [CommRing R] :
    CSeries R = cEvenPentSeries R * cOddTriSeries R + cOddPentSeries R * cEvenTriSeries R := by
  rw [← map_CSeries (Int.castRingHom R), CSeries_eq_parity_split_int, map_add, map_mul, map_mul,
    map_cEvenPentSeries, map_cOddTriSeries, map_cOddPentSeries, map_cEvenTriSeries]

/-- Shifted parity-split decomposition of $q C(q)$ over any commutative ring `R`. -/
theorem X_mul_CSeries_eq_parity_split (R : Type*) [CommRing R] :
    (X : R⟦X⟧) * CSeries R =
      cEvenPentSeries R * (X * cOddTriSeries R) + (X * cOddPentSeries R) * cEvenTriSeries R := by
  rw [CSeries_eq_parity_split R]; ring

/-! ### Binary Quadratic Form Support and Local Obstructions -/

private lemma exists_uv_of_coeff_mul_ne_zero {e₁ e₂ e₃ : ℕ → ℕ} {n : ℕ}
    (h : coeff n ((PowerSeries.mk fun d ↦ coeff d (∑ u ∈ Finset.range (d + 1),
        (X : ℤ⟦X⟧) ^ e₁ u * (1 - X ^ e₂ u))) *
      PowerSeries.mk fun d ↦ coeff d (∑ v ∈ Finset.range (d + 1), (X : ℤ⟦X⟧) ^ e₃ v)) ≠ 0) :
    ∃ u v : ℕ, n = e₁ u + e₃ v ∨ n = e₁ u + e₂ u + e₃ v := by
  rw [coeff_mul] at h; obtain ⟨p, hp, hpne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [Finset.mem_antidiagonal] at hp
  have hL := left_ne_zero_of_mul hpne; rw [coeff_mk, map_sum] at hL
  obtain ⟨u, _, hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero hL
  rw [mul_sub, mul_one, ← pow_add, map_sub, coeff_X_pow, coeff_X_pow] at hu
  have hR := right_ne_zero_of_mul hpne; rw [coeff_mk, map_sum] at hR
  obtain ⟨v, _, hv⟩ := Finset.exists_ne_zero_of_sum_ne_zero hR; rw [coeff_X_pow] at hv
  have hv_eq : p.2 = e₃ v := by
    by_contra hc; exact hv (ite_eq_right_iff.mpr fun h' ↦ absurd h' hc)
  by_cases h1 : p.1 = e₁ u; · exact ⟨u, v, .inl (by omega)⟩
  by_cases h2 : p.1 = e₁ u + e₂ u; · exact ⟨u, v, .inr (by omega)⟩
  rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' h1, ite_eq_right_iff.mpr fun h' ↦ absurd h' h2,
    sub_zero] at hu; exact absurd rfl hu

/-- Every index $n$ with $c(n) \ne 0$ satisfies $24 n + 28 = x^2 + 3 y^2$ over $\mathbb{Z}$. -/
theorem exists_sq_add_three_mul_sq_of_cCoeff_ne_zero {n : ℕ} (h : cCoeff n ≠ 0) :
    ∃ x y : ℤ, 24 * (n : ℤ) + 28 = x ^ 2 + 3 * y ^ 2 := by
  rw [cCoeff_def, CSeries_eq_parity_split ℤ, map_add] at h
  by_cases h1 : coeff n (cEvenPentSeries ℤ * cOddTriSeries ℤ) ≠ 0
  · rw [cEvenPentSeries_def, cOddTriSeries_def] at h1
    obtain ⟨u, v, hn | hn⟩ := exists_uv_of_coeff_mul_ne_zero h1
    · exact ⟨12 * u + 1, 4 * v + 3, by rw [hn]; push_cast; ring⟩
    · exact ⟨12 * u + 5, 4 * v + 3, by rw [hn]; push_cast; ring⟩
  · push Not at h1; rw [h1, zero_add, cOddPentSeries_def, cEvenTriSeries_def] at h
    obtain ⟨u, v, hn | hn⟩ := exists_uv_of_coeff_mul_ne_zero h
    · exact ⟨12 * u + 7, 4 * v + 1, by rw [hn]; push_cast; ring⟩
    · exact ⟨12 * u + 11, 4 * v + 1, by rw [hn]; push_cast; ring⟩

private lemma zmod_sq_ne_neg_three {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p % 3 = 2)
    (z : ZMod p) : z ^ 2 ≠ -3 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have h2ne : (2 : ZMod p) ≠ 0 := fun h2 ↦ by
    have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp h2)
    have := hp.two_le; omega
  have h3ne : (3 : ZMod p) ≠ 0 := fun h3 ↦ by
    have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 3 p).mp h3)
    have := hp.two_le; omega
  intro hz; let ω : ZMod p := (z - 1) * (2 : ZMod p)⁻¹
  have h2ω : 2 * ω = z - 1 := by
    dsimp [ω]; rw [mul_comm, mul_assoc, inv_mul_cancel₀ h2ne, mul_one]
  have hz2 : (2 * ω + 1) ^ 2 = -3 := by rw [show 2 * ω + 1 = z by linear_combination h2ω, hz]
  have h4ω : ((2 : ZMod p) * 2) * (ω ^ 2 + ω + 1) = 0 := by linear_combination hz2
  have hω2 : ω ^ 2 + ω + 1 = 0 := (mul_eq_zero.mp h4ω).resolve_left (mul_ne_zero h2ne h2ne)
  have hω0 : ω ≠ 0 := fun h0 ↦ by rw [h0] at hω2; norm_num at hω2
  have hω3 : ω ^ 3 = 1 := sub_eq_zero.mp (by linear_combination (ω - 1) * hω2)
  have hflt : ω ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hω0
  rw [show p - 1 = 3 * ((p - 1) / 3) + 1 by have := hp.two_le; omega, pow_add, pow_mul, hω3,
    one_pow, one_mul, pow_one] at hflt; rw [hflt] at hω2; exact h3ne (by linear_combination hω2)

private lemma dvd_both_of_dvd_sq_add_three_mul_sq {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hp3 : p % 3 = 2) {x y : ℤ} (hdvd : (p : ℤ) ∣ x ^ 2 + 3 * y ^ 2) :
    (p : ℤ) ∣ x ∧ (p : ℤ) ∣ y := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hmod : ((x ^ 2 + 3 * y ^ 2 : ℤ) : ZMod p) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd
  push_cast at hmod
  have hy0 : (y : ZMod p) = 0 := by
    by_contra hyne
    refine zmod_sq_ne_neg_three hp hp2 hp3 ((x : ZMod p) * (y : ZMod p)⁻¹) ?_
    rw [mul_pow, inv_pow]; have hy2ne : (y : ZMod p) ^ 2 ≠ 0 := pow_ne_zero 2 hyne
    refine eq_neg_iff_add_eq_zero.mpr ?_
    have hmul : ((x : ZMod p) ^ 2 + 3 * (y : ZMod p) ^ 2) * ((y : ZMod p) ^ 2)⁻¹ = 0 := by
      rw [hmod, zero_mul]
    linear_combination hmul - 3 * mul_inv_cancel₀ hy2ne
  have hx0 : (x : ZMod p) = 0 := by rw [hy0] at hmod; simpa using hmod
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd x p).mp hx0,
    (ZMod.intCast_zmod_eq_zero_iff_dvd y p).mp hy0⟩

private lemma even_padicValNat_of_sq_add_three_mul_sq {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hp3 : p % 3 = 2) :
    ∀ M : ℕ, M ≠ 0 → (∃ x y : ℤ, (M : ℤ) = x ^ 2 + 3 * y ^ 2) → Even (padicValNat p M) := by
  intro M; induction M using Nat.strongRecOn with
  | ind M ih =>
    intro hM0 ⟨x, y, hMxy⟩; by_cases hdvd : p ∣ M
    · obtain ⟨⟨x', rfl⟩, ⟨y', rfl⟩⟩ :=
        dvd_both_of_dvd_sq_add_three_mul_sq hp hp2 hp3 (hMxy ▸ Int.ofNat_dvd.mpr hdvd)
      have hM'Z : (M : ℤ) = (p : ℤ) ^ 2 * (x' ^ 2 + 3 * y' ^ 2) := by rw [hMxy]; ring
      obtain ⟨K, rfl⟩ : p ^ 2 ∣ M :=
        Int.ofNat_dvd.mp ⟨x' ^ 2 + 3 * y' ^ 2, by push_cast; exact hM'Z⟩
      have hK0 : K ≠ 0 := fun h0 ↦ by simp [h0] at hM0
      have hKlt : K < p ^ 2 * K := by
        have : 0 < K := Nat.pos_of_ne_zero hK0
        have : 2 ≤ p ^ 2 := by have := hp.two_le; nlinarith
        nlinarith
      have hKxy : (K : ℤ) = x' ^ 2 + 3 * y' ^ 2 :=
        mul_left_cancel₀ (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hp.ne_zero))
          (by push_cast at hM'Z; exact hM'Z)
      obtain ⟨r, hr⟩ := ih K hKlt hK0 ⟨x', y', hKxy⟩
      rw [Nat.padicValNat_def, multiplicity_base_pow_mul hp.one_lt hK0 2, ← Nat.padicValNat_def,
        hr]; exact ⟨r + 1, by omega⟩
    · rw [Nat.padicValNat_def, multiplicity_eq_zero_of_not_dvd hdvd]; exact ⟨0, rfl⟩

private lemma padicValNat_twentyFour_mul_add_twentyEight {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (n : ℕ) : padicValNat p (24 * n + 28) = padicValNat p (6 * n + 7) := by
  set m := 6 * n + 7; have hm0 : m ≠ 0 := by omega
  have hnot4 : ¬p ∣ 4 := fun h4 ↦ by
    have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 from h4))
    have := hp.two_le; omega
  have hkl : p ^ padicValNat p m * m.divMaxPow p = m := by
    rw [mul_comm]; exact Nat.divMaxPow_mul_pow_padicValNat p m
  have hnot4l : ¬p ∣ 4 * m.divMaxPow p := fun h ↦
    (hp.dvd_mul.mp h).elim hnot4 (Nat.not_dvd_divMaxPow hp.one_lt hm0)
  have hmax := Nat.maxPowDvdDiv_of_pow_mul_eq (show 4 * m ≠ 0 by omega)
    (show p ^ padicValNat p m * (4 * m.divMaxPow p) = 4 * m by
      rw [← mul_assoc, mul_comm (p ^ _) 4, mul_assoc, hkl]) hnot4l
  rw [show 24 * n + 28 = 4 * m by omega, padicValNat, hmax]

/-- If $p \equiv 2 \pmod 3$ is an odd prime dividing $6n + 7$ to odd multiplicity, $c(n) = 0$. -/
theorem cCoeff_eq_zero_of_odd_padicValNat {p n : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hp3 : p % 3 = 2) (hodd : Odd (padicValNat p (6 * n + 7))) : cCoeff n = 0 := by
  by_contra hne
  have heven := even_padicValNat_of_sq_add_three_mul_sq hp hp2 hp3 (24 * n + 28) (by omega)
    (exists_sq_add_three_mul_sq_of_cCoeff_ne_zero hne)
  rw [padicValNat_twentyFour_mul_add_twentyEight hp hp2 n] at heven
  exact (Nat.not_even_iff_odd.mpr hodd) heven

private lemma coprime_six_of_prime_mod_three_eq_two {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hp3 : p % 3 = 2) : Nat.Coprime 6 p := by
  rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]; intro hdvd
  rcases hp.dvd_mul.mp (show p ∣ 2 * 3 from hdvd) with h2 | h3
  · have := Nat.le_of_dvd (by decide) h2; have := hp.two_le; omega
  · have := Nat.le_of_dvd (by decide) h3; have := hp.two_le; omega

private lemma existsUnique_mod_six_mul_add_seven {m : ℕ} (hm : 0 < m) (hcop : Nat.Coprime 6 m) :
    ∃! r : ℕ, r < m ∧ (6 * r + 7) % m = 0 := by
  let f : Fin m → Fin m := fun r ↦ ⟨(6 * r.1 + 7) % m, Nat.mod_lt _ hm⟩
  have hle_eq : ∀ u v : Fin m, u.1 ≤ v.1 → (6 * u.1 + 7) % m = (6 * v.1 + 7) % m → u.1 = v.1 := by
    intro u v huv hmod; by_contra hne
    have hdvd : m ∣ 6 * (v.1 - u.1) := by
      rw [show 6 * (v.1 - u.1) = (6 * v.1 + 7) - (6 * u.1 + 7) by omega]
      exact (Nat.modEq_iff_dvd' (by omega)).mp hmod
    have := Nat.le_of_dvd (by omega) (hcop.symm.dvd_of_dvd_mul_left hdvd); omega
  have hinj : Function.Injective f := fun a b hab ↦ Fin.ext <| by
    rcases le_or_gt a.1 b.1 with h | h
    · exact hle_eq a b h (congrArg Fin.val hab)
    · exact (hle_eq b a (Nat.le_of_lt h) (congrArg Fin.val hab).symm).symm
  obtain ⟨r₀, hr₀⟩ := (Finite.surjective_of_injective hinj) ⟨0, hm⟩
  refine ⟨r₀.1, ⟨r₀.2, congrArg Fin.val hr₀⟩, fun r ⟨hrlt, hrmod⟩ ↦ ?_⟩
  have hfeq : f ⟨r, hrlt⟩ = f r₀ := Fin.ext (hrmod.trans (congrArg Fin.val hr₀).symm)
  exact congrArg Fin.val (hinj hfeq)

/-- Unique residue $r_0 < p$ solving $6 r_0 + 7 \equiv 0 \pmod p$ for odd $p \equiv 2 \pmod 3$. -/
theorem existsUnique_mod_p_six_mul_add_seven {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hp3 : p % 3 = 2) : ∃! r₀ : ℕ, r₀ < p ∧ (6 * r₀ + 7) % p = 0 :=
  existsUnique_mod_six_mul_add_seven hp.pos (coprime_six_of_prime_mod_three_eq_two hp hp2 hp3)

/-- Exactly $p$ lifts $r < p^2$ solve $6 r + 7 \equiv 0 \pmod p$ for odd $p \equiv 2 \pmod 3$. -/
theorem card_lifts_mod_p_sq_six_mul_add_seven {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hp3 : p % 3 = 2) :
    ((Finset.range (p ^ 2)).filter fun r ↦ (6 * r + 7) % p = 0).card = p := by
  obtain ⟨r₀, ⟨hr₀lt, hr₀mod⟩, huniq⟩ := existsUnique_mod_p_six_mul_add_seven hp hp2 hp3
  have hbij : (Finset.range p).image (fun k ↦ p * k + r₀) =
      (Finset.range (p ^ 2)).filter fun r ↦ (6 * r + 7) % p = 0 := by
    ext r; rw [Finset.mem_image, Finset.mem_filter, Finset.mem_range]; constructor
    · rintro ⟨k, hk, rfl⟩; rw [Finset.mem_range] at hk; refine ⟨by nlinarith, ?_⟩
      rw [show 6 * (p * k + r₀) + 7 = p * (6 * k) + (6 * r₀ + 7) by ring, Nat.mul_add_mod, hr₀mod]
    · rintro ⟨hrlt, hrmod⟩
      have hrp : r % p = r₀ := huniq (r % p) ⟨Nat.mod_lt r hp.pos, by
        rw [show 6 * r + 7 = p * (6 * (r / p)) + (6 * (r % p) + 7) by
          linarith [Nat.div_add_mod r p], Nat.mul_add_mod] at hrmod; exact hrmod⟩
      exact ⟨r / p, Finset.mem_range.mpr (by nlinarith [Nat.div_add_mod r p]),
        by have := Nat.div_add_mod r p; omega⟩
  rw [← hbij, Finset.card_image_of_injective _ (fun a b h ↦ by nlinarith [hp.pos]),
    Finset.card_range]

/-- Unique lift modulo $p^2$ solving $6 r_1 + 7 \equiv 0 \pmod{p^2}$ when $p \equiv 2 \pmod 3$
is an odd prime. -/
theorem existsUnique_lift_mod_p_sq_six_mul_add_seven {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hp3 : p % 3 = 2) :
    ∃! r₁ : ℕ, r₁ ∈ (Finset.range (p ^ 2)).filter (fun r ↦ (6 * r + 7) % p = 0) ∧
      (6 * r₁ + 7) % p ^ 2 = 0 := by
  obtain ⟨r₁, ⟨hr₁lt, hr₁mod2⟩, huniq⟩ := existsUnique_mod_six_mul_add_seven (pow_pos hp.pos 2)
    ((coprime_six_of_prime_mod_three_eq_two hp hp2 hp3).pow_right 2)
  have hp_dvd : (6 * r₁ + 7) % p = 0 :=
    Nat.mod_eq_zero_of_dvd ((dvd_pow_self p (by decide)).trans (Nat.dvd_of_mod_eq_zero hr₁mod2))
  exact ⟨r₁, ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr₁lt, hp_dvd⟩, hr₁mod2⟩,
    fun r ⟨hmem, hrmod2⟩ ↦ huniq r ⟨Finset.mem_range.mp (Finset.mem_filter.mp hmem).1, hrmod2⟩⟩

/-- Exactly $p - 1$ lifts modulo $p^2$ satisfy $6 r + 7 \equiv 0 \pmod p$ and
$6 r + 7 \not\equiv 0 \pmod{p^2}$. -/
theorem card_vanishing_lifts_mod_p_sq {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p % 3 = 2) :
    ((Finset.range (p ^ 2)).filter fun r ↦ (6 * r + 7) % p = 0 ∧ (6 * r + 7) % p ^ 2 ≠ 0).card =
      p - 1 := by
  set S := (Finset.range (p ^ 2)).filter fun r ↦ (6 * r + 7) % p = 0
  obtain ⟨r₁, ⟨hr₁mem, hr₁mod2⟩, huniq⟩ := existsUnique_lift_mod_p_sq_six_mul_add_seven hp hp2 hp3
  have heq : ((Finset.range (p ^ 2)).filter fun r ↦
        (6 * r + 7) % p = 0 ∧ (6 * r + 7) % p ^ 2 ≠ 0) = S.erase r₁ := by
    ext r; simp only [S, Finset.mem_filter, Finset.mem_erase]
    exact ⟨fun ⟨hr, hp1, hp2'⟩ ↦ ⟨fun h ↦ hp2' (h ▸ hr₁mod2), hr, hp1⟩,
      fun ⟨hne, hr, hp1⟩ ↦
        ⟨hr, hp1, fun hp2' ↦ hne (huniq r ⟨Finset.mem_filter.mpr ⟨hr, hp1⟩, hp2'⟩)⟩⟩
  rw [heq, Finset.card_erase_of_mem hr₁mem, card_lifts_mod_p_sq_six_mul_add_seven hp hp2 hp3]

/-- Vanishing progression $c(p^2 n + r) = 0$ on non-divisible lifts for odd primes
$p \equiv 2 \pmod 3$. -/
theorem cCoeff_mul_p_sq_add_eq_zero {p r : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p % 3 = 2)
    (hr1 : (6 * r + 7) % p = 0) (hr2 : (6 * r + 7) % p ^ 2 ≠ 0) (n : ℕ) :
    cCoeff (p ^ 2 * n + r) = 0 := by
  refine cCoeff_eq_zero_of_odd_padicValNat hp hp2 hp3 ?_
  set m := 6 * (p ^ 2 * n + r) + 7; obtain ⟨q, hq⟩ : p ∣ 6 * r + 7 := Nat.dvd_of_mod_eq_zero hr1
  have hp2not_r : ¬p ^ 2 ∣ 6 * r + 7 := fun h ↦ hr2 (Nat.mod_eq_zero_of_dvd h)
  have hm_eq : p ^ 1 * (6 * p * n + q) = m := by dsimp [m]; rw [pow_one, mul_add, ← hq]; ring
  have hnot_p : ¬p ∣ 6 * p * n + q := fun ⟨t, ht⟩ ↦ hp2not_r <| Int.ofNat_dvd.mp <| by
    have hqZ : (6 * (r : ℤ) + 7) = (p : ℤ) * q := by exact_mod_cast hq
    have htZ : 6 * (p : ℤ) * n + q = (p : ℤ) * t := by exact_mod_cast ht
    exact ⟨(t : ℤ) - 6 * n, by push_cast; linear_combination hqZ + (p : ℤ) * htZ⟩
  rw [padicValNat, Nat.maxPowDvdDiv_of_pow_mul_eq (by omega) hm_eq hnot_p]; exact ⟨0, rfl⟩

/-- Concrete modulo-$121$ vanishing progressions for $p = 11$. -/
theorem cCoeff_oneHundredTwentyOne_mul_add_eq_zero :
    ∀ r ∈ ({8, 30, 41, 52, 63, 74, 85, 96, 107, 118} : Finset ℕ),
      ∀ n : ℕ, cCoeff (121 * n + r) = 0 := by
  intro r hr n
  have hcheck : (6 * r + 7) % 11 = 0 ∧ (6 * r + 7) % 11 ^ 2 ≠ 0 := by revert r hr; decide
  simpa using cCoeff_mul_p_sq_add_eq_zero (p := 11) (by decide) (by decide) (by decide)
    hcheck.1 hcheck.2 n

/-! ### Explicit Large-Magnitude Coefficient Values and Open Unboundedness Conjectures -/

private def isqrtStep (x : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | k + 1, acc => isqrtStep x k (if (acc + 2 ^ k) * (acc + 2 ^ k) ≤ x then acc + 2 ^ k else acc)

private lemma isqrtStep_spec (x k : ℕ) :
    ∀ acc : ℕ, acc * acc ≤ x → x < (acc + 2 ^ k) * (acc + 2 ^ k) →
      isqrtStep x k acc * isqrtStep x k acc ≤ x ∧
        x < (isqrtStep x k acc + 1) * (isqrtStep x k acc + 1) := by
  induction k with
  | zero => exact fun _ hlo hhi ↦ ⟨hlo, hhi⟩
  | succ k ih =>
    intro acc hlo hhi; dsimp [isqrtStep]
    have hpow : acc + 2 ^ k + 2 ^ k = acc + 2 ^ (k + 1) := by rw [pow_succ]; omega
    split_ifs with hcand
    · exact ih (acc + 2 ^ k) hcand (hpow.symm ▸ hhi)
    · exact ih acc hlo (Nat.lt_of_not_ge hcand)

private lemma isqrtStep_sq {K s : ℕ} (hs : s < 2 ^ K) : isqrtStep (s * s) K 0 = s := by
  have ⟨hlo, hhi⟩ := isqrtStep_spec (s * s) K 0 (Nat.zero_le _)
    (by rw [zero_add]; exact Nat.mul_lt_mul_of_lt_of_lt hs hs)
  by_contra hne; rcases lt_trichotomy (isqrtStep (s * s) K 0) s with hlt | heq | hgt
  · have : isqrtStep (s * s) K 0 + 1 ≤ s := hlt; nlinarith
  · exact hne heq
  · have : s + 1 ≤ isqrtStep (s * s) K 0 := hgt; nlinarith

private def quadTriInd (K c r m : ℕ) : ℤ :=
  let s := isqrtStep (8 * m + c) K 0
  if s * s = 8 * m + c ∧ s % 4 = r then 1 else 0

private lemma coeff_quad_tri_eq_ind {K r m : ℕ} (hr1 : 1 ≤ r) (hr4 : r < 4)
    (hm : 8 * m + r * r < 4 ^ K) :
    coeff m (PowerSeries.mk fun d ↦ coeff d (∑ v ∈ Finset.range (d + 1),
      (X : ℤ⟦X⟧) ^ (2 * v ^ 2 + r * v))) = quadTriInd K (r * r) r m := by
  rw [coeff_mk, map_sum]; dsimp [quadTriInd]
  set s := isqrtStep (8 * m + r * r) K 0 with hs_def
  have hid : ∀ v : ℕ, 8 * (2 * v ^ 2 + r * v) + r * r = (4 * v + r) * (4 * v + r) := fun _ ↦ by
    ring
  by_cases hex : ∃ v : ℕ, 2 * v ^ 2 + r * v = m
  · obtain ⟨v, hv⟩ := hex; have hvm : v ≤ m := by nlinarith
    have hlt2K : 4 * v + r < 2 ^ K := by
      have hm' : (4 * v + r) * (4 * v + r) < 2 ^ K * 2 ^ K := by
        rw [← hv, hid v, show 4 ^ K = (2 * 2) ^ K from rfl, mul_pow] at hm; exact hm
      by_contra hge; have hle := Nat.le_of_not_lt hge; have := Nat.mul_le_mul hle hle; omega
    have hs_eq : s = 4 * v + r := by rw [hs_def, ← hv, hid v, isqrtStep_sq hlt2K]
    rw [Finset.sum_eq_single v]
    · rw [hv, coeff_X_pow_self, hs_eq]
      exact (ite_eq_left_iff.mpr fun h ↦ absurd ⟨by rw [← hv, hid v], by omega⟩ h).symm
    · intro u _ huv; rw [coeff_X_pow]; refine ite_eq_right_iff.mpr fun h ↦ False.elim (huv ?_)
      rcases lt_trichotomy u v with hlt | heq | hgt <;> first | exact heq | (exfalso; nlinarith)
    · intro hmem; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hvm)) hmem
  · rw [Finset.sum_eq_zero fun v _ ↦ by
      rw [coeff_X_pow]; exact ite_eq_right_iff.mpr fun h ↦ False.elim (hex ⟨v, h.symm⟩)]
    symm; refine ite_eq_right_iff.mpr fun ⟨hsq, hmod⟩ ↦ False.elim (hex ?_)
    exact ⟨s / 4, by have := hid (s / 4); rw [show s = 4 * (s / 4) + r by omega] at hsq; linarith⟩

private def fastCCoeffStep (K N u : ℕ) : ℤ :=
  (if 6 * u ^ 2 + u ≤ N then quadTriInd K 9 3 (N - (6 * u ^ 2 + u)) else 0) -
  (if 6 * u ^ 2 + 5 * u + 1 ≤ N then quadTriInd K 9 3 (N - (6 * u ^ 2 + 5 * u + 1)) else 0) +
  (if 6 * u ^ 2 + 7 * u + 1 ≤ N then quadTriInd K 1 1 (N - (6 * u ^ 2 + 7 * u + 1)) else 0) -
  (if 6 * u ^ 2 + 11 * u + 4 ≤ N then quadTriInd K 1 1 (N - (6 * u ^ 2 + 11 * u + 4)) else 0)

private def rangeTreeSum (f : ℕ → ℤ) : ℕ → ℕ → ℤ
  | 0, base => f base
  | d + 1, base => rangeTreeSum f d base + rangeTreeSum f d (base + 2 ^ d)

private lemma rangeTreeSum_eq_sum (f : ℕ → ℤ) (d : ℕ) :
    ∀ base : ℕ, rangeTreeSum f d base = ∑ i ∈ Finset.range (2 ^ d), f (base + i) := by
  induction d with
  | zero => intro base; simp [rangeTreeSum]
  | succ d ih =>
    intro base; rw [rangeTreeSum, ih base, ih (base + 2 ^ d), pow_succ, mul_two,
      Finset.sum_range_add]; exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ by rw [add_assoc])

private lemma coeff_cutoff_mul_eq_range {B N : ℕ} (f : ℕ → ℤ⟦X⟧) (G : ℤ⟦X⟧)
    (hf1 : ∀ e u, e + 1 ≤ u → (X : ℤ⟦X⟧) ^ (e + 1) ∣ f u)
    (hfB : ∀ u, B ≤ u → (X : ℤ⟦X⟧) ^ (N + 1) ∣ f u) :
    coeff N (PowerSeries.mk (fun d ↦ coeff d (∑ u ∈ Finset.range (d + 1), f u)) * G) =
      coeff N ((∑ u ∈ Finset.range B, f u) * G) := by
  refine coeff_eq_of_X_pow_dvd_sub ?_; rw [← sub_mul]; refine dvd_mul_of_dvd_left ?_ G
  rw [X_pow_dvd_iff]; intro e he; rw [map_sub, sub_eq_zero, coeff_mk]; by_cases heB : e + 1 ≤ B
  · rw [← Finset.sum_sdiff (Finset.range_mono heB), map_add,
      show coeff e (∑ u ∈ Finset.range B \ Finset.range (e + 1), f u) = 0 from by
        rw [map_sum]; refine Finset.sum_eq_zero fun u hu ↦ ?_
        rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hu
        exact X_pow_dvd_iff.mp (hf1 e u (by omega)) e (Nat.lt_succ_self e), zero_add]
  · rw [← Finset.sum_sdiff (Finset.range_mono (by omega : B ≤ e + 1)), map_add,
      show coeff e (∑ u ∈ Finset.range (e + 1) \ Finset.range B, f u) = 0 from by
        rw [map_sum]; refine Finset.sum_eq_zero fun u hu ↦ ?_
        rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hu
        exact X_pow_dvd_iff.mp (hfB u (by omega)) e he, zero_add]

private lemma cCoeff_eq_rangeTreeSum {K D N : ℕ} (hD : N < 6 * (2 ^ D) ^ 2)
    (hK : 8 * N + 9 < 4 ^ K) : cCoeff N = rangeTreeSum (fastCCoeffStep K N) D 0 := by
  rw [rangeTreeSum_eq_sum, cCoeff_def, CSeries_eq_parity_split ℤ, map_add]
  simp only [zero_add]; set B := 2 ^ D
  have h1 : coeff N (cEvenPentSeries ℤ * cOddTriSeries ℤ) = coeff N ((∑ u ∈ Finset.range B,
      (X : ℤ⟦X⟧) ^ (6 * u ^ 2 + u) * (1 - X ^ (4 * u + 1))) * cOddTriSeries ℤ) := by
    rw [cEvenPentSeries_def]; exact coeff_cutoff_mul_eq_range _ _
      (fun e u hu ↦ dvd_mul_of_dvd_left (pow_dvd_pow X (by nlinarith)) _)
      (fun u hu ↦ dvd_mul_of_dvd_left (pow_dvd_pow X
        (by have := Nat.pow_le_pow_left hu 2; omega)) _)
  have h2 : coeff N (cOddPentSeries ℤ * cEvenTriSeries ℤ) = coeff N ((∑ u ∈ Finset.range B,
      (X : ℤ⟦X⟧) ^ (6 * u ^ 2 + 7 * u + 1) * (1 - X ^ (4 * u + 3))) * cEvenTriSeries ℤ) := by
    rw [cOddPentSeries_def]; exact coeff_cutoff_mul_eq_range _ _
      (fun e u hu ↦ dvd_mul_of_dvd_left (pow_dvd_pow X (by nlinarith)) _)
      (fun u hu ↦ dvd_mul_of_dvd_left (pow_dvd_pow X
        (by have := Nat.pow_le_pow_left hu 2; omega)) _)
  have hodd_ind : ∀ m ≤ N, coeff m (cOddTriSeries ℤ) = quadTriInd K 9 3 m := fun m hm ↦ by
    rw [cOddTriSeries_def]; exact coeff_quad_tri_eq_ind (by decide) (by decide) (by omega)
  have heven_ind : ∀ m ≤ N, coeff m (cEvenTriSeries ℤ) = quadTriInd K 1 1 m := fun m hm ↦ by
    rw [cEvenTriSeries_def]
    simpa only [one_mul] using coeff_quad_tri_eq_ind (r := 1) (by decide) (by decide) (by omega)
  rw [h1, h2, Finset.sum_mul, Finset.sum_mul, map_sum, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [mul_sub, mul_one, ← pow_add, show 6 * u ^ 2 + u + (4 * u + 1) = 6 * u ^ 2 + 5 * u + 1 by
    ring, sub_mul, map_sub, coeff_X_pow_mul', coeff_X_pow_mul', mul_sub, mul_one, ← pow_add,
    show 6 * u ^ 2 + 7 * u + 1 + (4 * u + 3) = 6 * u ^ 2 + 11 * u + 4 by ring,
    sub_mul, map_sub, coeff_X_pow_mul', coeff_X_pow_mul', hodd_ind _ (Nat.sub_le _ _),
    hodd_ind _ (Nat.sub_le _ _), heven_ind _ (Nat.sub_le _ _), heven_ind _ (Nat.sub_le _ _)]
  dsimp [fastCCoeffStep]; ring

/-- Explicit coefficient evaluation $c(9884) = 3$. -/
theorem cCoeff_9884 : cCoeff 9884 = 3 := by
  rw [cCoeff_eq_rangeTreeSum (K := 9) (D := 6) (by decide) (by decide)]; decide

/-- Explicit coefficient evaluation $c(11956) = -3$. -/
theorem cCoeff_11956 : cCoeff 11956 = -3 := by
  rw [cCoeff_eq_rangeTreeSum (K := 9) (D := 6) (by decide) (by decide)]; decide

/-- Explicit coefficient evaluation $c(94836) = 4$. -/
theorem cCoeff_94836 : cCoeff 94836 = 4 := by
  rw [cCoeff_eq_rangeTreeSum (K := 10) (D := 7) (by decide) (by decide)]; decide

/-- Explicit coefficient evaluation $c(310324) = -5$. -/
theorem cCoeff_310324 : cCoeff 310324 = -5 := by
  rw [cCoeff_eq_rangeTreeSum (K := 11) (D := 8) (by decide) (by decide)]; decide

/-- Open conjecture asserting $\limsup_{n \to \infty} c(n) = +\infty$ in `EReal`. -/
def CCoeffLimsupConjecture : Prop :=
  Filter.limsup (fun n : ℕ ↦ ((cCoeff n : ℝ) : EReal)) Filter.atTop = ⊤
theorem CCoeffLimsupConjecture_def : CCoeffLimsupConjecture =
    (Filter.limsup (fun n : ℕ ↦ ((cCoeff n : ℝ) : EReal)) Filter.atTop = ⊤) := by rfl
@[simp, grind =] theorem cCoeffLimsupConjecture_iff : CCoeffLimsupConjecture ↔
    Filter.limsup (fun n : ℕ ↦ ((cCoeff n : ℝ) : EReal)) Filter.atTop = ⊤ := by rfl

/-- Open conjecture asserting $\liminf_{n \to \infty} c(n) = -\infty$ in `EReal`. -/
def CCoeffLiminfConjecture : Prop :=
  Filter.liminf (fun n : ℕ ↦ ((cCoeff n : ℝ) : EReal)) Filter.atTop = ⊥
theorem CCoeffLiminfConjecture_def : CCoeffLiminfConjecture =
    (Filter.liminf (fun n : ℕ ↦ ((cCoeff n : ℝ) : EReal)) Filter.atTop = ⊥) := by rfl
@[simp, grind =] theorem cCoeffLiminfConjecture_iff : CCoeffLiminfConjecture ↔
    Filter.liminf (fun n : ℕ ↦ ((cCoeff n : ℝ) : EReal)) Filter.atTop = ⊥ := by rfl

/-- Combined open conjecture asserting both $\limsup c(n) = +\infty$ and
$\liminf c(n) = -\infty$. -/
def CCoeffUnboundedConjecture : Prop := CCoeffLimsupConjecture ∧ CCoeffLiminfConjecture
theorem CCoeffUnboundedConjecture_def :
    CCoeffUnboundedConjecture = (CCoeffLimsupConjecture ∧ CCoeffLiminfConjecture) := by rfl
@[simp, grind =] theorem cCoeffUnboundedConjecture_iff : CCoeffUnboundedConjecture ↔
    Filter.limsup (fun n : ℕ ↦ ((cCoeff n : ℝ) : EReal)) Filter.atTop = ⊤ ∧
      Filter.liminf (fun n : ℕ ↦ ((cCoeff n : ℝ) : EReal)) Filter.atTop = ⊥ := by
  rw [CCoeffUnboundedConjecture_def, cCoeffLimsupConjecture_iff, cCoeffLiminfConjecture_iff]

end Papers.arxiv_2606_30208
