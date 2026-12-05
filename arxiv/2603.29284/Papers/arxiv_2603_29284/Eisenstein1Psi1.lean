module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shruthi C. Bhat, B. R. Srivatsa Kumar, "On
   new identities connecting Ramanujan-Göllnitz-Gordon continued fraction and Ramanujan's
   continued fraction of order four", arXiv:2603.29284, https://arxiv.org/abs/2603.29284.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Papers.arxiv_2603_29284.Ramanujan1Psi1
public import Papers.arxiv_2603_29284.ThetaPrelims

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import TauCeti.Topology.Algebra.InfiniteSum.NatInt

/-!
# Level-Eight Eisenstein Series Identities via Ramanujan's ${}_1\psi_1$ Summation

Formalization of the first half of Section 4 of `arXiv:2603.29284v2` (`arXiv:2603.29284`) under
standard Lean axioms, establishing absolute convergence of all Section 4 Lambert/Eisenstein
$q$-series together with Theorem 4.1 (`\eqref{E1}` and its intermediate bilateral and
$q$-Pochhammer step `\eqref{e2}`), Corollary 4.2 (`\eqref{E2}`), and Theorem 4.3 `(i)`--`(iii)`
(via Chaudhary--Vanitha Theorem 3.1 `(i)`--`(iii)` and `\eqref{H-H}`, `\eqref{H+H}`).

## Main declarations

* Absolute convergence of all Section 4 Eisenstein series: `summable_norm_eisenstein_4_1_left`,
  `summable_norm_eisenstein_4_1_right`, `summable_norm_eisenstein_4_3_i_left`,
  `summable_norm_eisenstein_4_3_i_right`, `summable_norm_eisenstein_4_3_ii_left`,
  `summable_norm_eisenstein_4_3_ii_right`, `summable_norm_eisenstein_4_3_iii_one`,
  `summable_norm_eisenstein_4_3_iii_three`, `summable_norm_eisenstein_4_3_iii_five`,
  `summable_norm_eisenstein_4_3_iii_seven`, `summable_norm_eisenstein_4_4_i`,
  `summable_norm_eisenstein_4_4_ii`.
* Theorem 4.1 (`\eqref{E1}`) and proof step `\eqref{e2}`: `eisenstein_4_1_eq_bilateral`,
  `eisenstein_4_1_pochhammer`, `eisenstein_4_1_q`, `eisenstein_4_1`, `eisenstein_4_1_cpow`,
  `eisenstein_4_1_cpow_of_re_pos`.
* Corollary 4.2 (`\eqref{E2}`): `eisenstein_4_2_q`, `eisenstein_4_2`.
* Chaudhary--Vanitha Theorem 3.1 `(i)`--`(iii)` and Theorem 4.3 `(i)`--`(iii)`:
  `chaudharyVanitha_3_1_i`, `eisenstein_4_3_i`, `chaudharyVanitha_3_1_ii`, `eisenstein_4_3_ii`,
  `chaudharyVanitha_3_1_iii`, `eisenstein_4_3_iii`.

## Source correspondence

* `Identities_on_RGGCF_and_RCF_4_ArXiv_2.tex`
  (`arXiv:2603.29284v2`):
  - Section 4, Theorem 4.1 (`\eqref{E1}`) and `\eqref{e2}`: `eisenstein_4_1_eq_bilateral`,
    `eisenstein_4_1_pochhammer`, `eisenstein_4_1_q`, `eisenstein_4_1`, `eisenstein_4_1_cpow`,
    `eisenstein_4_1_cpow_of_re_pos`.
  - Section 4, Corollary 4.2 (`\eqref{E2}`): `eisenstein_4_2_q`, `eisenstein_4_2`.
  - Section 4, Theorem 4.3 `(i)`--`(iii)`: `chaudharyVanitha_3_1_i`, `eisenstein_4_3_i`,
    `chaudharyVanitha_3_1_ii`, `eisenstein_4_3_ii`, `chaudharyVanitha_3_1_iii`,
    `eisenstein_4_3_iii`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_29284

open Complex Filter Topology
open scoped Real

/-! ### Private arithmetic, eta, and $q$-Pochhammer helpers -/

section Helpers

private lemma norm_pow_lt_one_pos {q : ℂ} (hq : ‖q‖ < 1) {n : ℕ} (hn : 0 < n) : ‖q ^ n‖ < 1 := by
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq hn.ne'

private lemma qPochhammerInf_pow_ne_zero {q : ℂ} (hq : ‖q‖ < 1) {a k : ℕ} (ha : 0 < a)
    (hk : 0 < k) : TauCeti.qPochhammerInf (q ^ a) (q ^ k) ≠ 0 :=
  TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one (norm_pow_lt_one_pos hq hk)
    (norm_pow_lt_one_pos hq ha)

private lemma eta_nat_mul {τ : ℂ} (hτ : 0 < τ.im) {k : ℕ} (hk : 0 < k) :
    _root_.ModularForm.eta ((k : ℂ) * τ) =
      cexp (π * I * τ / 12) ^ k *
        TauCeti.qPochhammerInf (qParam τ ^ k) (qParam τ ^ k) := by
  have hkt : 0 < ((k : ℂ) * τ).im := by
    rw [Complex.mul_im, Complex.natCast_im, zero_mul, add_zero, Complex.natCast_re]
    exact mul_pos (Nat.cast_pos.mpr hk) hτ
  rw [eta_eq_qPochhammerInf hkt, qParam_def,
    show 2 * ↑π * I * ((k : ℂ) * τ) / 24 = (k : ℂ) * (↑π * I * τ / 12) by ring,
    show 2 * ↑π * I * ((k : ℂ) * τ) = (k : ℂ) * (2 * ↑π * I * τ) by ring,
    Complex.exp_nat_mul, Complex.exp_nat_mul]

private lemma ramanujanH_sq_eq_qPochhammerInf {q : ℂ} (hq : ‖q‖ < 1) :
    ramanujanH_sq q = q * (TauCeti.qPochhammerInf (q ^ 2) (q ^ 16) *
        TauCeti.qPochhammerInf (q ^ 14) (q ^ 16)) /
      (TauCeti.qPochhammerInf (q ^ 6) (q ^ 16) * TauCeti.qPochhammerInf (q ^ 10) (q ^ 16)) := by
  have h1 : ‖-(q ^ 2) * -(q ^ 14)‖ < 1 := by
    rw [neg_mul_neg, ← pow_add]; exact norm_pow_lt_one_pos hq (by norm_num)
  have h2 : ‖-(q ^ 6) * -(q ^ 10)‖ < 1 := by
    rw [neg_mul_neg, ← pow_add]; exact norm_pow_lt_one_pos hq (by norm_num)
  have h16ne := qPochhammerInf_pow_ne_zero hq (a := 16) (k := 16) (by norm_num) (by norm_num)
  rw [ramanujanH_sq_def, ramanujanF_eq_qPochhammerInf h1, ramanujanF_eq_qPochhammerInf h2,
    neg_mul_neg, neg_mul_neg, neg_neg, neg_neg, neg_neg, neg_neg,
    show q ^ 2 * q ^ 14 = q ^ 16 by ring, show q ^ 6 * q ^ 10 = q ^ 16 by ring]
  field_simp [h16ne]

private lemma pairing_1psi1_neg_term {q : ℂ} (hq0 : q ≠ 0) (a b c d : ℤ) (r : ℕ) :
    q ^ (a * -((r + 1 : ℕ) : ℤ) + b) / (1 - q ^ (c * -((r + 1 : ℕ) : ℤ) + d)) =
      -(q ^ ((c - a) * (r : ℤ) + (c - a + b - d)) / (1 - q ^ (c * (r : ℤ) + (c - d)))) := by
  let m : ℤ := c * ((r + 1 : ℕ) : ℤ) - d
  have hm0 : q ^ m ≠ 0 := zpow_ne_zero m hq0
  have hnum : q ^ (a * -((r + 1 : ℕ) : ℤ) + b) * q ^ m =
      q ^ ((c - a) * (r : ℤ) + (c - a + b - d)) := by
    rw [← zpow_add₀ hq0]; congr 1; dsimp only [m]; push_cast; ring
  have hden : (1 - q ^ (c * -((r + 1 : ℕ) : ℤ) + d)) * q ^ m =
      -(1 - q ^ (c * (r : ℤ) + (c - d))) := by
    rw [sub_mul, one_mul, ← zpow_add₀ hq0,
      show c * -((r + 1 : ℕ) : ℤ) + d + m = 0 by dsimp only [m]; ring, zpow_zero]
    rw [show c * (r : ℤ) + (c - d) = m by dsimp only [m]; push_cast; ring]
    ring
  rw [← mul_div_mul_right _ _ hm0, hnum, hden, div_neg]

private lemma bilateral_1psi1_eq_sub {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) {a b c d : ℤ}
    (ha : 0 < a) (hac : a < c) (hcd : ¬ c ∣ d) :
    (∑' j : ℤ, q ^ (a * j + b) / (1 - q ^ (c * j + d))) =
      (∑' k : ℕ, q ^ (a * k + b) / (1 - q ^ (c * k + d))) -
        (∑' r : ℕ, q ^ ((c - a) * r + (c - a + b - d)) / (1 - q ^ (c * r + (c - d)))) := by
  have hd : ∀ k : ℤ, q ^ d ≠ (q ^ c) ^ k := zpow_ne_zpow_pow_of_not_dvd hq0 hq1 hcd
  let f : ℤ → ℂ := fun j ↦ q ^ (a * j + b) / (1 - q ^ (c * j + d))
  have hsum : Summable f := (summable_norm_ramanujan_1psi1_pow hq0 hq1 ha hac hd).of_norm
  have hpos : Summable fun k : ℕ ↦ f (k : ℤ) := hsum.comp_injective Nat.cast_injective
  have hneg : Summable fun r : ℕ ↦ f (-((r + 1 : ℕ) : ℤ)) :=
    hsum.comp_injective fun _ _ h ↦ by omega
  have hsplit : ∑' j : ℤ, f j = (∑' k : ℕ, f k) + ∑' r : ℕ, f (-((r + 1 : ℕ) : ℤ)) :=
    (hpos.hasSum.of_nat_of_neg_add_one hneg.hasSum).tsum_eq
  have hneg_tsum : (∑' r : ℕ, f (-((r + 1 : ℕ) : ℤ))) =
      -(∑' r : ℕ, q ^ ((c - a) * (r : ℤ) + (c - a + b - d)) /
        (1 - q ^ (c * (r : ℤ) + (c - d)))) := by
    rw [← tsum_neg]
    exact tsum_congr fun r ↦ pairing_1psi1_neg_term hq0 a b c d r
  change ∑' j : ℤ, f j = _
  rw [hsplit, hneg_tsum, ← sub_eq_add_neg]

private lemma pairing_1psi1 {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) {a b c d : ℤ} (ha : 0 < a)
    (hac : a < c) (hcd : ¬ c ∣ d) :
    (∑' k : ℕ, q ^ (a * k + b) / (1 - q ^ (c * k + d))) -
        (∑' r : ℕ, q ^ ((c - a) * r + (c - a + b - d)) / (1 - q ^ (c * r + (c - d)))) =
      q ^ b *
        (TauCeti.qPochhammerInf (q ^ (a + d)) (q ^ c) *
            TauCeti.qPochhammerInf (q ^ (c - a - d)) (q ^ c) *
            TauCeti.qPochhammerInf (q ^ c) (q ^ c) ^ 2 /
          (TauCeti.qPochhammerInf (q ^ d) (q ^ c) *
            TauCeti.qPochhammerInf (q ^ (c - d)) (q ^ c) *
            TauCeti.qPochhammerInf (q ^ a) (q ^ c) *
            TauCeti.qPochhammerInf (q ^ (c - a)) (q ^ c))) := by
  rw [← bilateral_1psi1_eq_sub hq0 hq1 ha hac hcd]
  exact tsum_ramanujan_1psi1_pow hq0 hq1 ha hac (zpow_ne_zpow_pow_of_not_dvd hq0 hq1 hcd)

private lemma tsum_sub_congr_eq {f₁ f₂ g₁ g₂ : ℕ → ℂ} {rhs : ℂ}
    (h : (∑' k, f₁ k) - (∑' k, g₁ k) = rhs)
    (hf : ∀ k, f₁ k = f₂ k) (hg : ∀ k, g₁ k = g₂ k) :
    (∑' k, f₂ k) - (∑' k, g₂ k) = rhs := by
  rw [← tsum_congr hf, ← tsum_congr hg, h]

private lemma pairing_1psi1_nat {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) {a b c d : ℕ} (ha : 0 < a)
    (had : a + d ≤ c) (hcd : ¬ (c : ℤ) ∣ (d : ℤ)) :
    (∑' k : ℕ, q ^ (a * k + b) / (1 - q ^ (c * k + d))) -
        (∑' r : ℕ, q ^ ((c - a) * r + (c - a + b - d)) / (1 - q ^ (c * r + (c - d)))) =
      q ^ b *
        (TauCeti.qPochhammerInf (q ^ (a + d)) (q ^ c) *
            TauCeti.qPochhammerInf (q ^ (c - a - d)) (q ^ c) *
            TauCeti.qPochhammerInf (q ^ c) (q ^ c) ^ 2 /
          (TauCeti.qPochhammerInf (q ^ d) (q ^ c) *
            TauCeti.qPochhammerInf (q ^ (c - d)) (q ^ c) *
            TauCeti.qPochhammerInf (q ^ a) (q ^ c) *
            TauCeti.qPochhammerInf (q ^ (c - a)) (q ^ c))) := by
  have hd0 : d ≠ 0 := by rintro rfl; exact hcd (dvd_zero _)
  have h := pairing_1psi1 hq0 hq1 (a := a) (b := b) (c := c) (d := d)
    (Int.natCast_pos.mpr ha) (by omega) hcd
  have hcast : ∀ n : ℕ, q ^ (n : ℤ) = q ^ n := fun n ↦ zpow_natCast q n
  rw [show ((c : ℤ) - a - d) = ((c - a - d : ℕ) : ℤ) by omega,
    show ((c : ℤ) - a + b - d) = ((c - a + b - d : ℕ) : ℤ) by omega,
    show ((c : ℤ) - a) = ((c - a : ℕ) : ℤ) by omega,
    show ((c : ℤ) - d) = ((c - d : ℕ) : ℤ) by omega,
    show ((a : ℤ) + d) = ((a + d : ℕ) : ℤ) by omega] at h
  simp only [← Int.natCast_mul, ← Int.natCast_add, hcast] at h
  exact h

private lemma summable_norm_eisenstein_linear {q : ℂ} (hq : ‖q‖ < 1) (α β : ℂ) {a b c d e f : ℕ}
    (ha : 0 < a) (hc : 0 < c) (hf : 0 < f) :
    Summable fun k : ℕ ↦
      ‖(α * q ^ (a * k + b) + β * q ^ (c * k + d)) / (1 - q ^ (e * k + f))‖ := by
  have hqf : ‖q ^ f‖ < 1 := norm_pow_lt_one_pos hq hf
  have hden_pos : 0 < 1 - ‖q‖ ^ f := by rw [← norm_pow]; linarith
  let C : ℝ := (‖α‖ + ‖β‖) / (1 - ‖q‖ ^ f)
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left C)
  have hden : 1 - ‖q‖ ^ f ≤ ‖1 - q ^ (e * k + f)‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) (q ^ (e * k + f))
    rw [norm_one, norm_pow] at htri
    have hpow : ‖q‖ ^ (e * k + f) ≤ ‖q‖ ^ f :=
      pow_le_pow_of_le_one (norm_nonneg q) hq.le (Nat.le_add_left f (e * k))
    linarith
  have hnum : ‖α * q ^ (a * k + b) + β * q ^ (c * k + d)‖ ≤ (‖α‖ + ‖β‖) * ‖q‖ ^ k := by
    have h1 : ‖q‖ ^ (a * k + b) ≤ ‖q‖ ^ k :=
      pow_le_pow_of_le_one (norm_nonneg q) hq.le
        (le_trans (Nat.le_mul_of_pos_left k ha) (Nat.le_add_right _ b))
    have h2 : ‖q‖ ^ (c * k + d) ≤ ‖q‖ ^ k :=
      pow_le_pow_of_le_one (norm_nonneg q) hq.le
        (le_trans (Nat.le_mul_of_pos_left k hc) (Nat.le_add_right _ d))
    calc ‖α * q ^ (a * k + b) + β * q ^ (c * k + d)‖
        ≤ ‖α‖ * ‖q‖ ^ (a * k + b) + ‖β‖ * ‖q‖ ^ (c * k + d) := by
          simpa [norm_mul, norm_pow] using
            norm_add_le (α * q ^ (a * k + b)) (β * q ^ (c * k + d))
      _ ≤ ‖α‖ * ‖q‖ ^ k + ‖β‖ * ‖q‖ ^ k := by gcongr
      _ = (‖α‖ + ‖β‖) * ‖q‖ ^ k := by ring
  rw [norm_div]
  calc ‖α * q ^ (a * k + b) + β * q ^ (c * k + d)‖ / ‖1 - q ^ (e * k + f)‖
      ≤ ((‖α‖ + ‖β‖) * ‖q‖ ^ k) / (1 - ‖q‖ ^ f) :=
        div_le_div₀ (by positivity) hnum hden_pos hden
    _ = C * ‖q‖ ^ k := by dsimp only [C]; ring

private lemma summable_eisenstein_term {q : ℂ} (hq : ‖q‖ < 1) (m p r : ℕ)
    (hm : 0 < m) (hp : 0 < p) (hr : 0 < r) :
    Summable fun k : ℕ ↦ q ^ (m * (p * k + r)) / (1 - q ^ (8 * (p * k + r))) := by
  have hs := (summable_norm_eisenstein_linear hq 1 0 (a := m * p) (b := m * r) (c := 1) (d := 1)
    (e := 8 * p) (f := 8 * r) (Nat.mul_pos hm hp) Nat.one_pos (by positivity)).of_norm
  refine hs.congr fun k ↦ ?_
  simp only [one_mul, zero_mul, add_zero]
  congr 1 <;> [congr 1; congr 2] <;> ring

private lemma summable_norm_eisenstein_pair {q : ℂ} (hq : ‖q‖ < 1) (α β : ℂ) (m₁ m₂ p r : ℕ)
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hp : 0 < p) (hr : 0 < r) :
    Summable fun k : ℕ ↦
      ‖(α * q ^ (m₁ * (p * k + r)) + β * q ^ (m₂ * (p * k + r))) /
        (1 - q ^ (8 * (p * k + r)))‖ := by
  refine (summable_norm_eisenstein_linear hq α β (a := m₁ * p) (b := m₁ * r) (c := m₂ * p)
    (d := m₂ * r) (e := 8 * p) (f := 8 * r) (Nat.mul_pos hm₁ hp) (Nat.mul_pos hm₂ hp)
    (by positivity)).congr fun k ↦ ?_
  rw [show m₁ * (p * k + r) = m₁ * p * k + m₁ * r by ring,
    show m₂ * (p * k + r) = m₂ * p * k + m₂ * r by ring,
    show 8 * (p * k + r) = 8 * p * k + 8 * r by ring]

end Helpers

/-! ### Absolute convergence of Section 4 Eisenstein series -/

section Convergence

/-- Absolute convergence of the first sum in the level-eight odd-index Eisenstein identity
$\sum_{k=0}^\infty \frac{q^{2k+1} + q^{3(2k+1)}}{1 - q^{8(2k+1)}}$ for $\lVert q \rVert < 1$. -/
theorem summable_norm_eisenstein_4_1_left {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun k : ℕ ↦
      ‖(q ^ (2 * k + 1) + q ^ (3 * (2 * k + 1))) / (1 - q ^ (8 * (2 * k + 1)))‖ := by
  simpa only [one_mul] using
    summable_norm_eisenstein_pair hq 1 1 1 3 2 1
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Absolute convergence of the second sum in the level-eight odd-index Eisenstein identity
$\sum_{k=0}^\infty \frac{q^{5(2k+1)} + q^{7(2k+1)}}{1 - q^{8(2k+1)}}$ for $\lVert q \rVert < 1$. -/
theorem summable_norm_eisenstein_4_1_right {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun k : ℕ ↦
      ‖(q ^ (5 * (2 * k + 1)) + q ^ (7 * (2 * k + 1))) / (1 - q ^ (8 * (2 * k + 1)))‖ := by
  simpa only [one_mul] using
    summable_norm_eisenstein_pair hq 1 1 5 7 2 1
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Absolute convergence of the first sum in the alternating odd-index Eisenstein identity
$\sum_{k=0}^\infty \frac{q^{2k+1} - q^{3(2k+1)}}{1 - q^{8(2k+1)}}$ for $\lVert q \rVert < 1$. -/
theorem summable_norm_eisenstein_4_3_i_left {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun k : ℕ ↦
      ‖(q ^ (2 * k + 1) - q ^ (3 * (2 * k + 1))) / (1 - q ^ (8 * (2 * k + 1)))‖ := by
  simpa only [one_mul, neg_one_mul, sub_eq_add_neg] using
    summable_norm_eisenstein_pair hq 1 (-1) 1 3 2 1
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Absolute convergence of the second sum in the alternating odd-index Eisenstein identity
$\sum_{k=0}^\infty \frac{q^{5(2k+1)} - q^{7(2k+1)}}{1 - q^{8(2k+1)}}$ for $\lVert q \rVert < 1$. -/
theorem summable_norm_eisenstein_4_3_i_right {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun k : ℕ ↦
      ‖(q ^ (5 * (2 * k + 1)) - q ^ (7 * (2 * k + 1))) / (1 - q ^ (8 * (2 * k + 1)))‖ := by
  simpa only [one_mul, neg_one_mul, sub_eq_add_neg] using
    summable_norm_eisenstein_pair hq 1 (-1) 5 7 2 1
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Absolute convergence of the $m \equiv 1 \pmod 4$ sum
$\sum_{k=0}^\infty \frac{q^{4k+1} + q^{5(4k+1)}}{1 - q^{8(4k+1)}}$ for $\lVert q \rVert < 1$. -/
theorem summable_norm_eisenstein_4_3_ii_left {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun k : ℕ ↦
      ‖(q ^ (4 * k + 1) + q ^ (5 * (4 * k + 1))) / (1 - q ^ (8 * (4 * k + 1)))‖ := by
  simpa only [one_mul] using
    summable_norm_eisenstein_pair hq 1 1 1 5 4 1
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Absolute convergence of the $m \equiv 3 \pmod 4$ sum
$\sum_{k=0}^\infty \frac{q^{3(4k+3)} + q^{7(4k+3)}}{1 - q^{8(4k+3)}}$ for $\lVert q \rVert < 1$. -/
theorem summable_norm_eisenstein_4_3_ii_right {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun k : ℕ ↦
      ‖(q ^ (3 * (4 * k + 3)) + q ^ (7 * (4 * k + 3))) / (1 - q ^ (8 * (4 * k + 3)))‖ := by
  simpa only [one_mul] using
    summable_norm_eisenstein_pair hq 1 1 3 7 4 3
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Absolute convergence of the $m \equiv 1 \pmod 8$ sum
$\sum_{k=0}^\infty \frac{q^{8k+1} - q^{5(8k+1)}}{1 - q^{8(8k+1)}}$ for $\lVert q \rVert < 1$. -/
theorem summable_norm_eisenstein_4_3_iii_one {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun k : ℕ ↦
      ‖(q ^ (8 * k + 1) - q ^ (5 * (8 * k + 1))) / (1 - q ^ (8 * (8 * k + 1)))‖ := by
  simpa only [one_mul, neg_one_mul, sub_eq_add_neg] using
    summable_norm_eisenstein_pair hq 1 (-1) 1 5 8 1
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Absolute convergence of the $m \equiv 3 \pmod 8$ sum
$\sum_{k=0}^\infty \frac{q^{3(8k+3)} + q^{7(8k+3)}}{1 - q^{8(8k+3)}}$ for $\lVert q \rVert < 1$. -/
theorem summable_norm_eisenstein_4_3_iii_three {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun k : ℕ ↦
      ‖(q ^ (3 * (8 * k + 3)) + q ^ (7 * (8 * k + 3))) / (1 - q ^ (8 * (8 * k + 3)))‖ := by
  simpa only [one_mul] using
    summable_norm_eisenstein_pair hq 1 1 3 7 8 3
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Absolute convergence of the $m \equiv 5 \pmod 8$ sum
$\sum_{k=0}^\infty \frac{q^{8k+5} + q^{5(8k+5)}}{1 - q^{8(8k+5)}}$ for $\lVert q \rVert < 1$. -/
theorem summable_norm_eisenstein_4_3_iii_five {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun k : ℕ ↦
      ‖(q ^ (8 * k + 5) + q ^ (5 * (8 * k + 5))) / (1 - q ^ (8 * (8 * k + 5)))‖ := by
  simpa only [one_mul] using
    summable_norm_eisenstein_pair hq 1 1 1 5 8 5
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Absolute convergence of the $m \equiv 7 \pmod 8$ sum
$\sum_{k=0}^\infty \frac{q^{7(8k+7)} - q^{3(8k+7)}}{1 - q^{8(8k+7)}}$ for $\lVert q \rVert < 1$. -/
theorem summable_norm_eisenstein_4_3_iii_seven {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun k : ℕ ↦
      ‖(q ^ (7 * (8 * k + 7)) - q ^ (3 * (8 * k + 7))) / (1 - q ^ (8 * (8 * k + 7)))‖ := by
  simpa only [one_mul, neg_one_mul, sub_eq_add_neg] using
    summable_norm_eisenstein_pair hq 1 (-1) 7 3 8 7
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Absolute convergence of the linear-weighted level-eight Eisenstein series
$\sum_{m=0}^\infty \frac{(m + 1)(q^{m+1} - q^{3(m+1)} - q^{5(m+1)} + q^{7(m+1)})}{1 - q^{8(m+1)}}$
for $\lVert q \rVert < 1$. -/
theorem summable_norm_eisenstein_4_4_i {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun m : ℕ ↦
      ‖((m + 1 : ℂ) * (q ^ (m + 1) - q ^ (3 * (m + 1)) - q ^ (5 * (m + 1)) +
        q ^ (7 * (m + 1)))) / (1 - q ^ (8 * (m + 1)))‖ := by
  have hden_pos : 0 < 1 - ‖q‖ ^ 8 := by
    have h := norm_pow_lt_one_pos hq (n := 8) (by norm_num); rw [norm_pow] at h; linarith
  have hgeom : Summable fun m : ℕ ↦ (4 / (1 - ‖q‖ ^ 8)) * ((m : ℝ) + 1) * ‖q‖ ^ (m + 1) := by
    have hs := (hasSum_coe_mul_geometric_of_norm_lt_one (r := ‖q‖) (by simpa using hq)).summable
    refine ((hs.comp_injective Nat.succ_injective).mul_left (4 / (1 - ‖q‖ ^ 8))).congr fun m ↦ ?_
    simp [mul_assoc, mul_comm]
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hgeom
  have hden : 1 - ‖q‖ ^ 8 ≤ ‖1 - q ^ (8 * (m + 1))‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) (q ^ (8 * (m + 1)))
    rw [norm_one, norm_pow] at htri
    have hpow : ‖q‖ ^ (8 * (m + 1)) ≤ ‖q‖ ^ 8 :=
      pow_le_pow_of_le_one (norm_nonneg q) hq.le (Nat.le_mul_of_pos_right 8 (Nat.succ_pos m))
    linarith
  have hpoly : ‖q ^ (m + 1) - q ^ (3 * (m + 1)) - q ^ (5 * (m + 1)) + q ^ (7 * (m + 1))‖ ≤
      4 * ‖q‖ ^ (m + 1) := by
    have hp (k : ℕ) (hk : 1 ≤ k) : ‖q‖ ^ (k * (m + 1)) ≤ ‖q‖ ^ (m + 1) :=
      pow_le_pow_of_le_one (norm_nonneg q) hq.le (Nat.le_mul_of_pos_left (m + 1) hk)
    have h1 := norm_add_le
      (q ^ (m + 1) - q ^ (3 * (m + 1)) - q ^ (5 * (m + 1))) (q ^ (7 * (m + 1)))
    have h2 := norm_sub_le (q ^ (m + 1) - q ^ (3 * (m + 1))) (q ^ (5 * (m + 1)))
    have h3 := norm_sub_le (q ^ (m + 1)) (q ^ (3 * (m + 1)))
    simp only [norm_pow] at h1 h2 h3
    linarith [hp 3 (by norm_num), hp 5 (by norm_num), hp 7 (by norm_num)]
  have hm1 : ‖(m + 1 : ℂ)‖ = (m : ℝ) + 1 := by
    rw [show (m + 1 : ℂ) = ((m + 1 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]
    push_cast; ring
  rw [norm_div, norm_mul, hm1]
  calc ((m : ℝ) + 1) *
        ‖q ^ (m + 1) - q ^ (3 * (m + 1)) - q ^ (5 * (m + 1)) + q ^ (7 * (m + 1))‖ /
        ‖1 - q ^ (8 * (m + 1))‖
      ≤ ((m : ℝ) + 1) * (4 * ‖q‖ ^ (m + 1)) / (1 - ‖q‖ ^ 8) :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hpoly (by positivity)) hden_pos hden
    _ = 4 / (1 - ‖q‖ ^ 8) * ((m : ℝ) + 1) * ‖q‖ ^ (m + 1) := by ring

/-- Absolute convergence of the Legendre-twisted level-eight Eisenstein series
$\sum_{m=0}^\infty \left(\frac{m + 1}{3}\right)
\frac{q^{m+1} - q^{3(m+1)} - q^{5(m+1)} + q^{7(m+1)}}{1 - q^{8(m+1)}}$
for $\lVert q \rVert < 1$. -/
theorem summable_norm_eisenstein_4_4_ii {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun m : ℕ ↦
      ‖((legendreSym 3 (m + 1 : ℕ) : ℂ) *
        (q ^ (m + 1) - q ^ (3 * (m + 1)) - q ^ (5 * (m + 1)) + q ^ (7 * (m + 1)))) /
        (1 - q ^ (8 * (m + 1)))‖ := by
  have hden_pos : 0 < 1 - ‖q‖ ^ 8 := by
    have h := norm_pow_lt_one_pos hq (n := 8) (by norm_num); rw [norm_pow] at h; linarith
  have hgeom : Summable fun m : ℕ ↦ (4 / (1 - ‖q‖ ^ 8)) * ‖q‖ ^ (m + 1) :=
    ((summable_geometric_of_lt_one (norm_nonneg q) hq).comp_injective Nat.succ_injective).mul_left
      (4 / (1 - ‖q‖ ^ 8))
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hgeom
  have hden : 1 - ‖q‖ ^ 8 ≤ ‖1 - q ^ (8 * (m + 1))‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) (q ^ (8 * (m + 1)))
    rw [norm_one, norm_pow] at htri
    have hpow : ‖q‖ ^ (8 * (m + 1)) ≤ ‖q‖ ^ 8 :=
      pow_le_pow_of_le_one (norm_nonneg q) hq.le (Nat.le_mul_of_pos_right 8 (Nat.succ_pos m))
    linarith
  have hleg : ‖(legendreSym 3 (m + 1 : ℕ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast]
    have hsq : (legendreSym 3 (m + 1 : ℕ) : ℤ) ^ 2 ≤ 1 := by
      by_cases h0 : ((m + 1 : ℕ) : ZMod 3) = 0
      · rw [(legendreSym.eq_zero_iff 3 _).mpr h0]; norm_num
      · rw [legendreSym.sq_one 3 h0]
    have habs : |legendreSym 3 (m + 1 : ℕ)| ≤ 1 := by
      nlinarith [sq_abs (legendreSym 3 (m + 1 : ℕ))]
    exact_mod_cast habs
  have hpoly : ‖q ^ (m + 1) - q ^ (3 * (m + 1)) - q ^ (5 * (m + 1)) + q ^ (7 * (m + 1))‖ ≤
      4 * ‖q‖ ^ (m + 1) := by
    have hp (k : ℕ) (hk : 1 ≤ k) : ‖q‖ ^ (k * (m + 1)) ≤ ‖q‖ ^ (m + 1) :=
      pow_le_pow_of_le_one (norm_nonneg q) hq.le (Nat.le_mul_of_pos_left (m + 1) hk)
    have h1 := norm_add_le
      (q ^ (m + 1) - q ^ (3 * (m + 1)) - q ^ (5 * (m + 1))) (q ^ (7 * (m + 1)))
    have h2 := norm_sub_le (q ^ (m + 1) - q ^ (3 * (m + 1))) (q ^ (5 * (m + 1)))
    have h3 := norm_sub_le (q ^ (m + 1)) (q ^ (3 * (m + 1)))
    simp only [norm_pow] at h1 h2 h3
    linarith [hp 3 (by norm_num), hp 5 (by norm_num), hp 7 (by norm_num)]
  rw [norm_div, norm_mul]
  calc ‖(legendreSym 3 (m + 1 : ℕ) : ℂ)‖ *
        ‖q ^ (m + 1) - q ^ (3 * (m + 1)) - q ^ (5 * (m + 1)) + q ^ (7 * (m + 1))‖ /
        ‖1 - q ^ (8 * (m + 1))‖
      ≤ 1 * (4 * ‖q‖ ^ (m + 1)) / (1 - ‖q‖ ^ 8) :=
        div_le_div₀ (by positivity) (mul_le_mul hleg hpoly (norm_nonneg _) zero_le_one)
          hden_pos hden
    _ = 4 / (1 - ‖q‖ ^ 8) * ‖q‖ ^ (m + 1) := by ring

end Convergence

/-! ### Level-eight Eisenstein identities via Ramanujan's ${}_1\psi_1$ summation -/

section LevelEight1Psi1

private lemma eta_16_div_8_sq {τ : ℂ} (hτ : 0 < τ.im) :
    _root_.ModularForm.eta (16 * τ) ^ 4 / _root_.ModularForm.eta (8 * τ) ^ 2 =
      qParam τ ^ 2 * TauCeti.qPochhammerInf (qParam τ ^ 16) (qParam τ ^ 16) ^ 4 /
        TauCeti.qPochhammerInf (qParam τ ^ 8) (qParam τ ^ 8) ^ 2 := by
  have hq1 : ‖qParam τ‖ < 1 := qParam_pos_im hτ
  have h16 := eta_nat_mul hτ (k := 16) (by norm_num)
  have h8 := eta_nat_mul hτ (k := 8) (by norm_num)
  norm_num only at h16 h8
  set u := cexp (π * I * τ / 12)
  have hq_u : qParam τ = u ^ 24 := by
    dsimp only [u]; rw [qParam_def, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hu0 : u ≠ 0 := Complex.exp_ne_zero _
  rw [h16, h8]
  have hpow : (u ^ 16) ^ 4 / (u ^ 8) ^ 2 = qParam τ ^ 2 := by
    rw [hq_u]; field_simp [hu0]
  rw [← hpow]
  field_simp [hu0, qPochhammerInf_pow_ne_zero hq1 (a := 8) (k := 8) (by norm_num) (by norm_num)]

/-- Bilateral reindexing step in the proof of Theorem 4.1: replacing $m$ by $-m$ in the
$(5m, 7m)$ odd-index sum combines the difference of one-sided odd-index series into two bilateral
${}_1\psi_1$ series over $\mathbb{Z}$. -/
theorem eisenstein_4_1_eq_bilateral {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) :
    (∑' k : ℕ, (q ^ (2 * k + 1) + q ^ (3 * (2 * k + 1))) / (1 - q ^ (8 * (2 * k + 1)))) -
        (∑' k : ℕ, (q ^ (5 * (2 * k + 1)) + q ^ (7 * (2 * k + 1))) /
          (1 - q ^ (8 * (2 * k + 1)))) =
      (∑' m : ℤ, q ^ (2 * m + 1) / (1 - q ^ (16 * m + 8))) +
        (∑' m : ℤ, q ^ (6 * m + 3) / (1 - q ^ (16 * m + 8))) := by
  have hb1 := bilateral_1psi1_eq_sub hq0 hq1 (a := 2) (b := 1) (c := 16) (d := 8)
    (by norm_num) (by norm_num) (by norm_num)
  have hb2 := bilateral_1psi1_eq_sub hq0 hq1 (a := 6) (b := 3) (c := 16) (d := 8)
    (by norm_num) (by norm_num) (by norm_num)
  norm_num only at hb1 hb2
  have ha1 : Summable fun k : ℕ ↦ q ^ (2 * k + 1) / (1 - q ^ (8 * (2 * k + 1))) := by
    simpa only [one_mul] using
      summable_eisenstein_term hq1 1 2 1 (by norm_num) (by norm_num) (by norm_num)
  have ha2 : Summable fun k : ℕ ↦ q ^ (3 * (2 * k + 1)) / (1 - q ^ (8 * (2 * k + 1))) :=
    summable_eisenstein_term hq1 3 2 1 (by norm_num) (by norm_num) (by norm_num)
  have hc1 : Summable fun k : ℕ ↦ q ^ (7 * (2 * k + 1)) / (1 - q ^ (8 * (2 * k + 1))) :=
    summable_eisenstein_term hq1 7 2 1 (by norm_num) (by norm_num) (by norm_num)
  have hc2 : Summable fun k : ℕ ↦ q ^ (5 * (2 * k + 1)) / (1 - q ^ (8 * (2 * k + 1))) :=
    summable_eisenstein_term hq1 5 2 1 (by norm_num) (by norm_num) (by norm_num)
  have hsplit1 : (∑' k : ℕ, (q ^ (2 * k + 1) + q ^ (3 * (2 * k + 1))) /
        (1 - q ^ (8 * (2 * k + 1)))) =
      (∑' k : ℕ, q ^ (2 * k + 1) / (1 - q ^ (8 * (2 * k + 1)))) +
        (∑' k : ℕ, q ^ (3 * (2 * k + 1)) / (1 - q ^ (8 * (2 * k + 1)))) := by
    rw [← ha1.tsum_add ha2]; exact tsum_congr fun k ↦ by rw [add_div]
  have hsplit2 : (∑' k : ℕ, (q ^ (5 * (2 * k + 1)) + q ^ (7 * (2 * k + 1))) /
        (1 - q ^ (8 * (2 * k + 1)))) =
      (∑' k : ℕ, q ^ (5 * (2 * k + 1)) / (1 - q ^ (8 * (2 * k + 1)))) +
        (∑' k : ℕ, q ^ (7 * (2 * k + 1)) / (1 - q ^ (8 * (2 * k + 1)))) := by
    rw [← hc2.tsum_add hc1]; exact tsum_congr fun k ↦ by rw [add_div]
  have hp1 : (∑' m : ℤ, q ^ (2 * m + 1) / (1 - q ^ (16 * m + 8))) =
      (∑' k : ℕ, q ^ (2 * k + 1) / (1 - q ^ (8 * (2 * k + 1)))) -
        (∑' k : ℕ, q ^ (7 * (2 * k + 1)) / (1 - q ^ (8 * (2 * k + 1)))) := by
    rw [hb1]
    congr 1
    · refine tsum_congr fun k ↦ ?_
      rw [← zpow_natCast q (2 * k + 1), ← zpow_natCast q (8 * (2 * k + 1)),
        show (2 : ℤ) * k + 1 = ((2 * k + 1 : ℕ) : ℤ) by push_cast; ring,
        show (16 : ℤ) * k + 8 = ((8 * (2 * k + 1) : ℕ) : ℤ) by push_cast; ring]
    · refine tsum_congr fun k ↦ ?_
      rw [← zpow_natCast q (7 * (2 * k + 1)), ← zpow_natCast q (8 * (2 * k + 1)),
        show (14 : ℤ) * k + 7 = ((7 * (2 * k + 1) : ℕ) : ℤ) by push_cast; ring,
        show (16 : ℤ) * k + 8 = ((8 * (2 * k + 1) : ℕ) : ℤ) by push_cast; ring]
  have hp2 : (∑' m : ℤ, q ^ (6 * m + 3) / (1 - q ^ (16 * m + 8))) =
      (∑' k : ℕ, q ^ (3 * (2 * k + 1)) / (1 - q ^ (8 * (2 * k + 1)))) -
        (∑' k : ℕ, q ^ (5 * (2 * k + 1)) / (1 - q ^ (8 * (2 * k + 1)))) := by
    rw [hb2]
    congr 1
    · refine tsum_congr fun k ↦ ?_
      rw [← zpow_natCast q (3 * (2 * k + 1)), ← zpow_natCast q (8 * (2 * k + 1)),
        show (6 : ℤ) * k + 3 = ((3 * (2 * k + 1) : ℕ) : ℤ) by push_cast; ring,
        show (16 : ℤ) * k + 8 = ((8 * (2 * k + 1) : ℕ) : ℤ) by push_cast; ring]
    · refine tsum_congr fun k ↦ ?_
      rw [← zpow_natCast q (5 * (2 * k + 1)), ← zpow_natCast q (8 * (2 * k + 1)),
        show (10 : ℤ) * k + 5 = ((5 * (2 * k + 1) : ℕ) : ℤ) by push_cast; ring,
        show (16 : ℤ) * k + 8 = ((8 * (2 * k + 1) : ℕ) : ℤ) by push_cast; ring]
  rw [hsplit1, hsplit2, hp1, hp2]; ring

/-- Infinite $q$-Pochhammer evaluation `\eqref{e2}` in the proof of Theorem 4.1, obtained by
applying Ramanujan's ${}_1\psi_1$ summation `\eqref{e1}` to the two bilateral series in
`eisenstein_4_1_eq_bilateral`. -/
theorem eisenstein_4_1_pochhammer {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) :
    (∑' k : ℕ, (q ^ (2 * k + 1) + q ^ (3 * (2 * k + 1))) / (1 - q ^ (8 * (2 * k + 1)))) -
        (∑' k : ℕ, (q ^ (5 * (2 * k + 1)) + q ^ (7 * (2 * k + 1))) /
          (1 - q ^ (8 * (2 * k + 1)))) =
      (TauCeti.qPochhammerInf (q ^ 16) (q ^ 16) ^ 2 /
          TauCeti.qPochhammerInf (q ^ 8) (q ^ 16) ^ 2) *
        (q * (TauCeti.qPochhammerInf (q ^ 6) (q ^ 16) *
            TauCeti.qPochhammerInf (q ^ 10) (q ^ 16)) /
          (TauCeti.qPochhammerInf (q ^ 2) (q ^ 16) *
            TauCeti.qPochhammerInf (q ^ 14) (q ^ 16)) +
          q ^ 3 * (TauCeti.qPochhammerInf (q ^ 2) (q ^ 16) *
            TauCeti.qPochhammerInf (q ^ 14) (q ^ 16)) /
          (TauCeti.qPochhammerInf (q ^ 6) (q ^ 16) *
            TauCeti.qPochhammerInf (q ^ 10) (q ^ 16))) := by
  have hd : ∀ k : ℤ, q ^ (8 : ℤ) ≠ (q ^ (16 : ℤ)) ^ k :=
    zpow_ne_zpow_pow_of_not_dvd hq0 hq1 (by norm_num)
  have ht1 := tsum_ramanujan_1psi1_pow hq0 hq1 (a := 2) (b := 1) (c := 16) (d := 8)
    (by norm_num) (by norm_num) hd
  have ht2 := tsum_ramanujan_1psi1_pow hq0 hq1 (a := 6) (b := 3) (c := 16) (d := 8)
    (by norm_num) (by norm_num) hd
  norm_num only at ht1 ht2
  rw [eisenstein_4_1_eq_bilateral hq0 hq1, ht1, ht2, zpow_one]
  have hcast : ∀ n : ℕ, q ^ (n : ℤ) = q ^ n := fun n ↦ zpow_natCast q n
  simp only [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl,
    show (6 : ℤ) = ((6 : ℕ) : ℤ) from rfl, show (8 : ℤ) = ((8 : ℕ) : ℤ) from rfl,
    show (10 : ℤ) = ((10 : ℕ) : ℤ) from rfl, show (14 : ℤ) = ((14 : ℕ) : ℤ) from rfl,
    show (16 : ℤ) = ((16 : ℕ) : ℤ) from rfl, hcast]
  field_simp [qPochhammerInf_pow_ne_zero hq1 (a := 2) (k := 16) (by norm_num) (by norm_num),
    qPochhammerInf_pow_ne_zero hq1 (a := 6) (k := 16) (by norm_num) (by norm_num),
    qPochhammerInf_pow_ne_zero hq1 (a := 8) (k := 16) (by norm_num) (by norm_num),
    qPochhammerInf_pow_ne_zero hq1 (a := 10) (k := 16) (by norm_num) (by norm_num),
    qPochhammerInf_pow_ne_zero hq1 (a := 14) (k := 16) (by norm_num) (by norm_num)]

/-- Pure-$q$ form of the level-eight odd-index Eisenstein identity `\eqref{E1}` in terms of
`ramanujanH_sq` and `TauCeti.qPochhammerInf`, valid for all $q \in \mathbb{C}$ with
$0 < \lVert q \rVert < 1$. -/
theorem eisenstein_4_1_q {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) :
    (∑' k : ℕ, (q ^ (2 * k + 1) + q ^ (3 * (2 * k + 1))) / (1 - q ^ (8 * (2 * k + 1)))) -
        (∑' k : ℕ, (q ^ (5 * (2 * k + 1)) + q ^ (7 * (2 * k + 1))) /
          (1 - q ^ (8 * (2 * k + 1)))) =
      (q ^ 2 * TauCeti.qPochhammerInf (q ^ 16) (q ^ 16) ^ 4 /
          TauCeti.qPochhammerInf (q ^ 8) (q ^ 8) ^ 2) *
        ((ramanujanH_sq q)⁻¹ + ramanujanH_sq q) := by
  have heven := QCalculus.qPochhammerInf_eq_mul_even_odd (q ^ 8)
    (norm_pow_lt_one_pos hq1 (n := 8) (by norm_num))
  rw [show (q ^ 8) ^ 2 = q ^ 16 by ring, show q ^ 8 * q ^ 8 = q ^ 16 by ring] at heven
  rw [eisenstein_4_1_pochhammer hq0 hq1, ramanujanH_sq_eq_qPochhammerInf hq1, heven]
  field_simp [hq0,
    qPochhammerInf_pow_ne_zero hq1 (a := 2) (k := 16) (by norm_num) (by norm_num),
    qPochhammerInf_pow_ne_zero hq1 (a := 6) (k := 16) (by norm_num) (by norm_num),
    qPochhammerInf_pow_ne_zero hq1 (a := 8) (k := 16) (by norm_num) (by norm_num),
    qPochhammerInf_pow_ne_zero hq1 (a := 10) (k := 16) (by norm_num) (by norm_num),
    qPochhammerInf_pow_ne_zero hq1 (a := 14) (k := 16) (by norm_num) (by norm_num),
    qPochhammerInf_pow_ne_zero hq1 (a := 16) (k := 16) (by norm_num) (by norm_num)]

/-- Level-eight odd-index Eisenstein identity `\eqref{E1}` in terms of Dedekind's $\eta$ function
and the square-root-free Ramanujan--Göllnitz--Gordon continued fraction $H_{\mathrm{sq}}(q)$ on
the upper half-plane $\mathrm{Im}(\tau) > 0$. -/
theorem eisenstein_4_1 {τ : ℂ} (hτ : 0 < τ.im) :
    let q := qParam τ
    (∑' k : ℕ, (q ^ (2 * k + 1) + q ^ (3 * (2 * k + 1))) / (1 - q ^ (8 * (2 * k + 1)))) -
        (∑' k : ℕ, (q ^ (5 * (2 * k + 1)) + q ^ (7 * (2 * k + 1))) /
          (1 - q ^ (8 * (2 * k + 1)))) =
      (_root_.ModularForm.eta (16 * τ) ^ 4 / _root_.ModularForm.eta (8 * τ) ^ 2) *
        ((ramanujanH_sq q)⁻¹ + ramanujanH_sq q) := by
  intro q
  rw [eisenstein_4_1_q (qParam_ne_zero τ) (qParam_pos_im hτ), eta_16_div_8_sq hτ]

/-- Branch-selected `ramanujanH (q ^ 2)` form of the level-eight odd-index Eisenstein identity
`\eqref{E1}` under $(q^2)^{1/2} = q$ on the upper half-plane $\mathrm{Im}(\tau) > 0$. -/
theorem eisenstein_4_1_cpow {τ : ℂ} (hτ : 0 < τ.im)
    (hbranch : (qParam τ ^ 2) ^ (1 / 2 : ℂ) = qParam τ) :
    let q := qParam τ
    (∑' k : ℕ, (q ^ (2 * k + 1) + q ^ (3 * (2 * k + 1))) / (1 - q ^ (8 * (2 * k + 1)))) -
        (∑' k : ℕ, (q ^ (5 * (2 * k + 1)) + q ^ (7 * (2 * k + 1))) /
          (1 - q ^ (8 * (2 * k + 1)))) =
      (_root_.ModularForm.eta (16 * τ) ^ 4 / _root_.ModularForm.eta (8 * τ) ^ 2) *
        ((ramanujanH (q ^ 2))⁻¹ + ramanujanH (q ^ 2)) := by
  intro q
  rw [ramanujanH_of_sq_cpow hbranch]
  exact eisenstein_4_1 hτ

/-- Right half-plane variant of `eisenstein_4_1_cpow` when $\mathrm{Re}(q(\tau)) > 0$ (in
particular for purely imaginary $\tau = i y$, $y > 0$). -/
theorem eisenstein_4_1_cpow_of_re_pos {τ : ℂ} (hτ : 0 < τ.im) (hre : 0 < (qParam τ).re) :
    let q := qParam τ
    (∑' k : ℕ, (q ^ (2 * k + 1) + q ^ (3 * (2 * k + 1))) / (1 - q ^ (8 * (2 * k + 1)))) -
        (∑' k : ℕ, (q ^ (5 * (2 * k + 1)) + q ^ (7 * (2 * k + 1))) /
          (1 - q ^ (8 * (2 * k + 1)))) =
      (_root_.ModularForm.eta (16 * τ) ^ 4 / _root_.ModularForm.eta (8 * τ) ^ 2) *
        ((ramanujanH (q ^ 2))⁻¹ + ramanujanH (q ^ 2)) := by
  intro q
  rw [ramanujanH_sq_eq hre]
  exact eisenstein_4_1 hτ

/-- Pure-$q$ form of the $\varphi(q^2) / (q \psi(q^8))$ evaluation `\eqref{E2}` of the level-eight
odd-index Eisenstein series for $0 < \lVert q \rVert < 1$. -/
theorem eisenstein_4_2_q {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) :
    (∑' k : ℕ, (q ^ (2 * k + 1) + q ^ (3 * (2 * k + 1))) / (1 - q ^ (8 * (2 * k + 1)))) -
        (∑' k : ℕ, (q ^ (5 * (2 * k + 1)) + q ^ (7 * (2 * k + 1))) /
          (1 - q ^ (8 * (2 * k + 1)))) =
      (q ^ 2 * TauCeti.qPochhammerInf (q ^ 16) (q ^ 16) ^ 4 /
          TauCeti.qPochhammerInf (q ^ 8) (q ^ 8) ^ 2) *
        (ramanujanPhi (q ^ 2) / (q * ramanujanPsi (q ^ 8))) := by
  rw [eisenstein_4_1_q hq0 hq1, ramanujanH_inv_add_self_sq (norm_pos_iff.mpr hq0) hq1]

/-- Evaluation `\eqref{E2}` of the level-eight odd-index Eisenstein series in terms of $\eta$,
$\varphi$, and $\psi$ on the upper half-plane $\mathrm{Im}(\tau) > 0$. -/
theorem eisenstein_4_2 {τ : ℂ} (hτ : 0 < τ.im) :
    let q := qParam τ
    (∑' k : ℕ, (q ^ (2 * k + 1) + q ^ (3 * (2 * k + 1))) / (1 - q ^ (8 * (2 * k + 1)))) -
        (∑' k : ℕ, (q ^ (5 * (2 * k + 1)) + q ^ (7 * (2 * k + 1))) /
          (1 - q ^ (8 * (2 * k + 1)))) =
      (_root_.ModularForm.eta (16 * τ) ^ 4 / _root_.ModularForm.eta (8 * τ) ^ 2) *
        (ramanujanPhi (q ^ 2) / (q * ramanujanPsi (q ^ 8))) := by
  intro q
  rw [eisenstein_4_1 hτ,
    ramanujanH_inv_add_self_sq (norm_pos_iff.mpr (qParam_ne_zero τ)) (qParam_pos_im hτ)]

/-- Chaudhary--Vanitha (2025) Theorem 3.1 `(i)`: alternating odd-index level-eight Eisenstein
evaluation in terms of $H_{\mathrm{sq}}(q)^{-1} - H_{\mathrm{sq}}(q)$ on $\mathrm{Im}(\tau) > 0$.
-/
theorem chaudharyVanitha_3_1_i {τ : ℂ} (hτ : 0 < τ.im) :
    let q := qParam τ
    (∑' k : ℕ, (q ^ (2 * k + 1) - q ^ (3 * (2 * k + 1))) / (1 - q ^ (8 * (2 * k + 1)))) +
        (∑' k : ℕ, (q ^ (5 * (2 * k + 1)) - q ^ (7 * (2 * k + 1))) /
          (1 - q ^ (8 * (2 * k + 1)))) =
      (_root_.ModularForm.eta (16 * τ) ^ 4 / _root_.ModularForm.eta (8 * τ) ^ 2) *
        ((ramanujanH_sq q)⁻¹ - ramanujanH_sq q) := by
  intro q
  have hq0 : q ≠ 0 := qParam_ne_zero τ
  have hq1 : ‖q‖ < 1 := qParam_pos_im hτ
  have hpair1 := pairing_1psi1_nat hq0 hq1 (a := 2) (b := 1) (c := 16) (d := 8)
    (by norm_num) (by norm_num) (by norm_num)
  have hpair2 := pairing_1psi1_nat hq0 hq1 (a := 6) (b := 3) (c := 16) (d := 8)
    (by norm_num) (by norm_num) (by norm_num)
  have ha1 : Summable fun k : ℕ ↦ q ^ (2 * k + 1) / (1 - q ^ (8 * (2 * k + 1))) := by
    simpa only [one_mul] using
      summable_eisenstein_term hq1 1 2 1 (by norm_num) (by norm_num) (by norm_num)
  have ha2 : Summable fun k : ℕ ↦ q ^ (3 * (2 * k + 1)) / (1 - q ^ (8 * (2 * k + 1))) :=
    summable_eisenstein_term hq1 3 2 1 (by norm_num) (by norm_num) (by norm_num)
  have hb1 : Summable fun k : ℕ ↦ q ^ (5 * (2 * k + 1)) / (1 - q ^ (8 * (2 * k + 1))) :=
    summable_eisenstein_term hq1 5 2 1 (by norm_num) (by norm_num) (by norm_num)
  have hb2 : Summable fun k : ℕ ↦ q ^ (7 * (2 * k + 1)) / (1 - q ^ (8 * (2 * k + 1))) :=
    summable_eisenstein_term hq1 7 2 1 (by norm_num) (by norm_num) (by norm_num)
  have hsplit1 : (∑' k : ℕ, (q ^ (2 * k + 1) - q ^ (3 * (2 * k + 1))) /
        (1 - q ^ (8 * (2 * k + 1)))) =
      (∑' k : ℕ, q ^ (2 * k + 1) / (1 - q ^ (8 * (2 * k + 1)))) -
        (∑' k : ℕ, q ^ (3 * (2 * k + 1)) / (1 - q ^ (8 * (2 * k + 1)))) := by
    rw [← ha1.tsum_sub ha2]; exact tsum_congr fun k ↦ by rw [sub_div]
  have hsplit2 : (∑' k : ℕ, (q ^ (5 * (2 * k + 1)) - q ^ (7 * (2 * k + 1))) /
        (1 - q ^ (8 * (2 * k + 1)))) =
      (∑' k : ℕ, q ^ (5 * (2 * k + 1)) / (1 - q ^ (8 * (2 * k + 1)))) -
        (∑' k : ℕ, q ^ (7 * (2 * k + 1)) / (1 - q ^ (8 * (2 * k + 1)))) := by
    rw [← hb1.tsum_sub hb2]; exact tsum_congr fun k ↦ by rw [sub_div]
  have hrew : (∑' k : ℕ, (q ^ (2 * k + 1) - q ^ (3 * (2 * k + 1))) /
        (1 - q ^ (8 * (2 * k + 1)))) +
      (∑' k : ℕ, (q ^ (5 * (2 * k + 1)) - q ^ (7 * (2 * k + 1))) /
        (1 - q ^ (8 * (2 * k + 1)))) =
      ((∑' k : ℕ, q ^ (2 * k + 1) / (1 - q ^ (8 * (2 * k + 1)))) -
        (∑' k : ℕ, q ^ (7 * (2 * k + 1)) / (1 - q ^ (8 * (2 * k + 1))))) -
      ((∑' k : ℕ, q ^ (3 * (2 * k + 1)) / (1 - q ^ (8 * (2 * k + 1)))) -
        (∑' k : ℕ, q ^ (5 * (2 * k + 1)) / (1 - q ^ (8 * (2 * k + 1))))) := by
    rw [hsplit1, hsplit2]; ring
  have hp1 : (∑' k : ℕ, q ^ (2 * k + 1) / (1 - q ^ (8 * (2 * k + 1)))) -
      (∑' k : ℕ, q ^ (7 * (2 * k + 1)) / (1 - q ^ (8 * (2 * k + 1)))) =
      q * (TauCeti.qPochhammerInf (q ^ 10) (q ^ 16) *
          TauCeti.qPochhammerInf (q ^ 6) (q ^ 16) *
          TauCeti.qPochhammerInf (q ^ 16) (q ^ 16) ^ 2 /
        (TauCeti.qPochhammerInf (q ^ 8) (q ^ 16) * TauCeti.qPochhammerInf (q ^ 8) (q ^ 16) *
          TauCeti.qPochhammerInf (q ^ 2) (q ^ 16) *
          TauCeti.qPochhammerInf (q ^ 14) (q ^ 16))) :=
    tsum_sub_congr_eq (by simpa only [pow_one] using hpair1)
      (fun k ↦ by rw [show 8 * (2 * k + 1) = 16 * k + 8 by ring])
      (fun k ↦ by rw [show 7 * (2 * k + 1) = 14 * k + 7 by ring,
        show 8 * (2 * k + 1) = 16 * k + 8 by ring])
  have hp2 : (∑' k : ℕ, q ^ (3 * (2 * k + 1)) / (1 - q ^ (8 * (2 * k + 1)))) -
      (∑' k : ℕ, q ^ (5 * (2 * k + 1)) / (1 - q ^ (8 * (2 * k + 1)))) =
      q ^ 3 * (TauCeti.qPochhammerInf (q ^ 14) (q ^ 16) *
          TauCeti.qPochhammerInf (q ^ 2) (q ^ 16) *
          TauCeti.qPochhammerInf (q ^ 16) (q ^ 16) ^ 2 /
        (TauCeti.qPochhammerInf (q ^ 8) (q ^ 16) * TauCeti.qPochhammerInf (q ^ 8) (q ^ 16) *
          TauCeti.qPochhammerInf (q ^ 6) (q ^ 16) *
          TauCeti.qPochhammerInf (q ^ 10) (q ^ 16))) :=
    tsum_sub_congr_eq hpair2
      (fun k ↦ by rw [show 3 * (2 * k + 1) = 6 * k + 3 by ring,
        show 8 * (2 * k + 1) = 16 * k + 8 by ring])
      (fun k ↦ by rw [show 5 * (2 * k + 1) = 10 * k + 5 by ring,
        show 8 * (2 * k + 1) = 16 * k + 8 by ring])
  have heven := QCalculus.qPochhammerInf_eq_mul_even_odd (q ^ 8)
    (norm_pow_lt_one_pos hq1 (n := 8) (by norm_num))
  rw [show (q ^ 8) ^ 2 = q ^ 16 by ring, show q ^ 8 * q ^ 8 = q ^ 16 by ring] at heven
  have h_eta := eta_16_div_8_sq hτ
  change _root_.ModularForm.eta (16 * τ) ^ 4 / _root_.ModularForm.eta (8 * τ) ^ 2 =
      q ^ 2 * TauCeti.qPochhammerInf (q ^ 16) (q ^ 16) ^ 4 /
        TauCeti.qPochhammerInf (q ^ 8) (q ^ 8) ^ 2 at h_eta
  rw [hrew, hp1, hp2, h_eta, ramanujanH_sq_eq_qPochhammerInf hq1, heven]
  field_simp [hq0,
    qPochhammerInf_pow_ne_zero hq1 (a := 2) (k := 16) (by norm_num) (by norm_num),
    qPochhammerInf_pow_ne_zero hq1 (a := 6) (k := 16) (by norm_num) (by norm_num),
    qPochhammerInf_pow_ne_zero hq1 (a := 8) (k := 16) (by norm_num) (by norm_num),
    qPochhammerInf_pow_ne_zero hq1 (a := 10) (k := 16) (by norm_num) (by norm_num),
    qPochhammerInf_pow_ne_zero hq1 (a := 14) (k := 16) (by norm_num) (by norm_num),
    qPochhammerInf_pow_ne_zero hq1 (a := 16) (k := 16) (by norm_num) (by norm_num)]

/-- Alternating odd-index level-eight Eisenstein identity (Theorem 4.3 `(i)`) on the upper
half-plane $\mathrm{Im}(\tau) > 0$, deduced from `chaudharyVanitha_3_1_i` via `\eqref{H-H}`. -/
theorem eisenstein_4_3_i {τ : ℂ} (hτ : 0 < τ.im) :
    let q := qParam τ
    (∑' k : ℕ, (q ^ (2 * k + 1) - q ^ (3 * (2 * k + 1))) / (1 - q ^ (8 * (2 * k + 1)))) +
        (∑' k : ℕ, (q ^ (5 * (2 * k + 1)) - q ^ (7 * (2 * k + 1))) /
          (1 - q ^ (8 * (2 * k + 1)))) =
      (_root_.ModularForm.eta (16 * τ) ^ 4 / _root_.ModularForm.eta (8 * τ) ^ 2) *
        (ramanujanPhi (q ^ 4) / (q * ramanujanPsi (q ^ 8))) := by
  intro q
  rw [chaudharyVanitha_3_1_i hτ,
    ramanujanH_inv_sub_self_sq (norm_pos_iff.mpr (qParam_ne_zero τ)) (qParam_pos_im hτ)]

/-- Chaudhary--Vanitha (2025) Theorem 3.1 `(ii)`: residue-modulo-4 level-eight Eisenstein
evaluation in terms of $H_{\mathrm{sq}}(q^2)^{-1} + H_{\mathrm{sq}}(q^2)$ on
$\mathrm{Im}(\tau) > 0$. -/
theorem chaudharyVanitha_3_1_ii {τ : ℂ} (hτ : 0 < τ.im) :
    let q := qParam τ
    (∑' k : ℕ, (q ^ (4 * k + 1) + q ^ (5 * (4 * k + 1))) / (1 - q ^ (8 * (4 * k + 1)))) -
        (∑' k : ℕ, (q ^ (3 * (4 * k + 3)) + q ^ (7 * (4 * k + 3))) /
          (1 - q ^ (8 * (4 * k + 3)))) =
      (_root_.ModularForm.eta (32 * τ) ^ 2 * _root_.ModularForm.eta (16 * τ) /
          _root_.ModularForm.eta (8 * τ)) *
        ((ramanujanH_sq (q ^ 2))⁻¹ + ramanujanH_sq (q ^ 2)) := by
  intro q
  have hq0 : q ≠ 0 := qParam_ne_zero τ
  have hq1 : ‖q‖ < 1 := qParam_pos_im hτ
  have hq2_1 : ‖q ^ 2‖ < 1 := norm_pow_lt_one_pos hq1 (n := 2) (by norm_num)
  have hpair1 := pairing_1psi1_nat hq0 hq1 (a := 4) (b := 1) (c := 32) (d := 8)
    (by norm_num) (by norm_num) (by norm_num)
  have hpair2 := pairing_1psi1_nat hq0 hq1 (a := 20) (b := 5) (c := 32) (d := 8)
    (by norm_num) (by norm_num) (by norm_num)
  have ha1 : Summable fun k : ℕ ↦ q ^ (4 * k + 1) / (1 - q ^ (8 * (4 * k + 1))) := by
    simpa only [one_mul] using
      summable_eisenstein_term hq1 1 4 1 (by norm_num) (by norm_num) (by norm_num)
  have ha2 : Summable fun k : ℕ ↦ q ^ (5 * (4 * k + 1)) / (1 - q ^ (8 * (4 * k + 1))) :=
    summable_eisenstein_term hq1 5 4 1 (by norm_num) (by norm_num) (by norm_num)
  have hb1 : Summable fun k : ℕ ↦ q ^ (3 * (4 * k + 3)) / (1 - q ^ (8 * (4 * k + 3))) :=
    summable_eisenstein_term hq1 3 4 3 (by norm_num) (by norm_num) (by norm_num)
  have hb2 : Summable fun k : ℕ ↦ q ^ (7 * (4 * k + 3)) / (1 - q ^ (8 * (4 * k + 3))) :=
    summable_eisenstein_term hq1 7 4 3 (by norm_num) (by norm_num) (by norm_num)
  have hsplit1 : (∑' k : ℕ, (q ^ (4 * k + 1) + q ^ (5 * (4 * k + 1))) /
        (1 - q ^ (8 * (4 * k + 1)))) =
      (∑' k : ℕ, q ^ (4 * k + 1) / (1 - q ^ (8 * (4 * k + 1)))) +
        (∑' k : ℕ, q ^ (5 * (4 * k + 1)) / (1 - q ^ (8 * (4 * k + 1)))) := by
    rw [← ha1.tsum_add ha2]; exact tsum_congr fun k ↦ by rw [add_div]
  have hsplit2 : (∑' k : ℕ, (q ^ (3 * (4 * k + 3)) + q ^ (7 * (4 * k + 3))) /
        (1 - q ^ (8 * (4 * k + 3)))) =
      (∑' k : ℕ, q ^ (3 * (4 * k + 3)) / (1 - q ^ (8 * (4 * k + 3)))) +
        (∑' k : ℕ, q ^ (7 * (4 * k + 3)) / (1 - q ^ (8 * (4 * k + 3)))) := by
    rw [← hb1.tsum_add hb2]; exact tsum_congr fun k ↦ by rw [add_div]
  have hrew : (∑' k : ℕ, (q ^ (4 * k + 1) + q ^ (5 * (4 * k + 1))) /
        (1 - q ^ (8 * (4 * k + 1)))) -
      (∑' k : ℕ, (q ^ (3 * (4 * k + 3)) + q ^ (7 * (4 * k + 3))) /
        (1 - q ^ (8 * (4 * k + 3)))) =
      ((∑' k : ℕ, q ^ (4 * k + 1) / (1 - q ^ (8 * (4 * k + 1)))) -
        (∑' k : ℕ, q ^ (7 * (4 * k + 3)) / (1 - q ^ (8 * (4 * k + 3))))) +
      ((∑' k : ℕ, q ^ (5 * (4 * k + 1)) / (1 - q ^ (8 * (4 * k + 1)))) -
        (∑' k : ℕ, q ^ (3 * (4 * k + 3)) / (1 - q ^ (8 * (4 * k + 3))))) := by
    rw [hsplit1, hsplit2]; ring
  norm_num only at hpair1 hpair2
  have hp1 : (∑' k : ℕ, q ^ (4 * k + 1) / (1 - q ^ (8 * (4 * k + 1)))) -
      (∑' k : ℕ, q ^ (7 * (4 * k + 3)) / (1 - q ^ (8 * (4 * k + 3)))) =
      q * (TauCeti.qPochhammerInf (q ^ 12) (q ^ 32) *
          TauCeti.qPochhammerInf (q ^ 20) (q ^ 32) *
          TauCeti.qPochhammerInf (q ^ 32) (q ^ 32) ^ 2 /
        (TauCeti.qPochhammerInf (q ^ 8) (q ^ 32) * TauCeti.qPochhammerInf (q ^ 24) (q ^ 32) *
          TauCeti.qPochhammerInf (q ^ 4) (q ^ 32) *
          TauCeti.qPochhammerInf (q ^ 28) (q ^ 32))) :=
    tsum_sub_congr_eq (by simpa only [pow_one] using hpair1)
      (fun k ↦ by rw [show 8 * (4 * k + 1) = 32 * k + 8 by ring])
      (fun k ↦ by rw [show 7 * (4 * k + 3) = 28 * k + 21 by ring,
        show 8 * (4 * k + 3) = 32 * k + 24 by ring])
  have hp2 : (∑' k : ℕ, q ^ (5 * (4 * k + 1)) / (1 - q ^ (8 * (4 * k + 1)))) -
      (∑' k : ℕ, q ^ (3 * (4 * k + 3)) / (1 - q ^ (8 * (4 * k + 3)))) =
      q ^ 5 * (TauCeti.qPochhammerInf (q ^ 28) (q ^ 32) *
          TauCeti.qPochhammerInf (q ^ 4) (q ^ 32) *
          TauCeti.qPochhammerInf (q ^ 32) (q ^ 32) ^ 2 /
        (TauCeti.qPochhammerInf (q ^ 8) (q ^ 32) * TauCeti.qPochhammerInf (q ^ 24) (q ^ 32) *
          TauCeti.qPochhammerInf (q ^ 20) (q ^ 32) *
          TauCeti.qPochhammerInf (q ^ 12) (q ^ 32))) :=
    tsum_sub_congr_eq hpair2
      (fun k ↦ by rw [show 5 * (4 * k + 1) = 20 * k + 5 by ring,
        show 8 * (4 * k + 1) = 32 * k + 8 by ring])
      (fun k ↦ by rw [show 3 * (4 * k + 3) = 12 * k + 9 by ring,
        show 8 * (4 * k + 3) = 32 * k + 24 by ring])
  have h32 := eta_nat_mul hτ (k := 32) (by norm_num)
  have h16 := eta_nat_mul hτ (k := 16) (by norm_num)
  have h8 := eta_nat_mul hτ (k := 8) (by norm_num)
  norm_num only at h32 h16 h8
  change _root_.ModularForm.eta (32 * τ) = _ * TauCeti.qPochhammerInf (q ^ 32) (q ^ 32) at h32
  change _root_.ModularForm.eta (16 * τ) = _ * TauCeti.qPochhammerInf (q ^ 16) (q ^ 16) at h16
  change _root_.ModularForm.eta (8 * τ) = _ * TauCeti.qPochhammerInf (q ^ 8) (q ^ 8) at h8
  set u := cexp (π * I * τ / 12)
  have hq_u : q = u ^ 24 := by
    dsimp only [q, u]; rw [qParam_def, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have h_eta_prod : _root_.ModularForm.eta (32 * τ) ^ 2 * _root_.ModularForm.eta (16 * τ) /
      _root_.ModularForm.eta (8 * τ) =
      q ^ 3 * (TauCeti.qPochhammerInf (q ^ 32) (q ^ 32) ^ 2 *
        TauCeti.qPochhammerInf (q ^ 16) (q ^ 16) /
        TauCeti.qPochhammerInf (q ^ 8) (q ^ 8)) := by
    have hu0 : u ≠ 0 := Complex.exp_ne_zero _
    rw [h32, h16, h8]
    have hpow : (u ^ 32) ^ 2 * u ^ 16 / u ^ 8 = q ^ 3 := by
      rw [hq_u]; field_simp [hu0]
    rw [← hpow]
    field_simp [hu0, qPochhammerInf_pow_ne_zero hq1 (a := 8) (k := 8) (by norm_num) (by norm_num)]
  have hev8 := QCalculus.qPochhammerInf_eq_mul_even_odd (q ^ 8)
    (norm_pow_lt_one_pos hq1 (n := 8) (by norm_num))
  rw [show (q ^ 8) ^ 2 = q ^ 16 by ring, show q ^ 8 * q ^ 8 = q ^ 16 by ring] at hev8
  have hev8_16 := QCalculus.qPochhammerInf_eq_mul_even_odd (q ^ 8)
    (norm_pow_lt_one_pos hq1 (n := 16) (by norm_num))
  rw [show (q ^ 16) ^ 2 = q ^ 32 by ring, show q ^ 8 * q ^ 16 = q ^ 24 by ring] at hev8_16
  have hH2 := ramanujanH_sq_eq_qPochhammerInf hq2_1
  rw [show (q ^ 2) ^ 2 = q ^ 4 by ring, show (q ^ 2) ^ 6 = q ^ 12 by ring,
    show (q ^ 2) ^ 10 = q ^ 20 by ring, show (q ^ 2) ^ 14 = q ^ 28 by ring,
    show (q ^ 2) ^ 16 = q ^ 32 by ring] at hH2
  rw [hrew, hp1, hp2, h_eta_prod, hH2, hev8, hev8_16]
  field_simp [hq0,
    qPochhammerInf_pow_ne_zero hq1 (a := 4) (k := 32) (by norm_num) (by norm_num),
    qPochhammerInf_pow_ne_zero hq1 (a := 8) (k := 32) (by norm_num) (by norm_num),
    qPochhammerInf_pow_ne_zero hq1 (a := 12) (k := 32) (by norm_num) (by norm_num),
    qPochhammerInf_pow_ne_zero hq1 (a := 16) (k := 16) (by norm_num) (by norm_num),
    qPochhammerInf_pow_ne_zero hq1 (a := 20) (k := 32) (by norm_num) (by norm_num),
    qPochhammerInf_pow_ne_zero hq1 (a := 24) (k := 32) (by norm_num) (by norm_num),
    qPochhammerInf_pow_ne_zero hq1 (a := 28) (k := 32) (by norm_num) (by norm_num),
    qPochhammerInf_pow_ne_zero hq1 (a := 32) (k := 32) (by norm_num) (by norm_num)]

/-- Residue-modulo-4 level-eight Eisenstein identity (Theorem 4.3 `(ii)`) on the upper half-plane
$\mathrm{Im}(\tau) > 0$, deduced from `chaudharyVanitha_3_1_ii` via `\eqref{H+H}`. -/
theorem eisenstein_4_3_ii {τ : ℂ} (hτ : 0 < τ.im) :
    let q := qParam τ
    (∑' k : ℕ, (q ^ (4 * k + 1) + q ^ (5 * (4 * k + 1))) / (1 - q ^ (8 * (4 * k + 1)))) -
        (∑' k : ℕ, (q ^ (3 * (4 * k + 3)) + q ^ (7 * (4 * k + 3))) /
          (1 - q ^ (8 * (4 * k + 3)))) =
      (_root_.ModularForm.eta (32 * τ) ^ 2 * _root_.ModularForm.eta (16 * τ) /
          _root_.ModularForm.eta (8 * τ)) *
        (ramanujanPhi (q ^ 4) / (q ^ 2 * ramanujanPsi (q ^ 16))) := by
  intro q
  have hadd := ramanujanH_inv_add_self_sq
    (norm_pos_iff.mpr (pow_ne_zero 2 (qParam_ne_zero τ)))
    (norm_pow_lt_one_pos (qParam_pos_im hτ) (n := 2) (by norm_num))
  rw [show (qParam τ ^ 2) ^ 2 = q ^ 4 by ring, show (qParam τ ^ 2) ^ 8 = q ^ 16 by ring] at hadd
  rw [chaudharyVanitha_3_1_ii hτ]; exact congrArg (_ * ·) hadd

/-- Chaudhary--Vanitha (2025) Theorem 3.1 `(iii)`: residue-modulo-8 level-eight Eisenstein
evaluation in terms of $H_{\mathrm{sq}}(q^4)^{-1} - H_{\mathrm{sq}}(q^4)$ on
$\mathrm{Im}(\tau) > 0$. -/
theorem chaudharyVanitha_3_1_iii {τ : ℂ} (hτ : 0 < τ.im) :
    let q := qParam τ
    (∑' k : ℕ, (q ^ (8 * k + 1) - q ^ (5 * (8 * k + 1))) / (1 - q ^ (8 * (8 * k + 1)))) -
        (∑' k : ℕ, (q ^ (3 * (8 * k + 3)) + q ^ (7 * (8 * k + 3))) /
          (1 - q ^ (8 * (8 * k + 3)))) +
        (∑' k : ℕ, (q ^ (8 * k + 5) + q ^ (5 * (8 * k + 5))) /
          (1 - q ^ (8 * (8 * k + 5)))) -
        (∑' k : ℕ, (q ^ (7 * (8 * k + 7)) - q ^ (3 * (8 * k + 7))) /
          (1 - q ^ (8 * (8 * k + 7)))) =
      (_root_.ModularForm.eta (16 * τ) ^ 2 * _root_.ModularForm.eta (64 * τ) ^ 2 /
          (_root_.ModularForm.eta (8 * τ) * _root_.ModularForm.eta (32 * τ))) *
        ((ramanujanH_sq (q ^ 4))⁻¹ - ramanujanH_sq (q ^ 4)) := by
  intro q
  have hq0 : q ≠ 0 := qParam_ne_zero τ
  have hq1 : ‖q‖ < 1 := qParam_pos_im hτ
  have hq4_1 : ‖q ^ 4‖ < 1 := norm_pow_lt_one_pos hq1 (n := 4) (by norm_num)
  have hpair1 := pairing_1psi1_nat hq0 hq1 (a := 8) (b := 1) (c := 64) (d := 8)
    (by norm_num) (by norm_num) (by norm_num)
  have hpair2 := pairing_1psi1_nat hq0 hq1 (a := 40) (b := 5) (c := 64) (d := 8)
    (by norm_num) (by norm_num) (by norm_num)
  have hpair3 := pairing_1psi1_nat hq0 hq1 (a := 24) (b := 9) (c := 64) (d := 24)
    (by norm_num) (by norm_num) (by norm_num)
  have hpair4 := pairing_1psi1 hq0 hq1 (a := 56) (b := 21) (c := 64) (d := 24)
    (by norm_num) (by norm_num) (by norm_num)
  have h1a : Summable fun k : ℕ ↦ q ^ (8 * k + 1) / (1 - q ^ (8 * (8 * k + 1))) := by
    simpa only [one_mul] using
      summable_eisenstein_term hq1 1 8 1 (by norm_num) (by norm_num) (by norm_num)
  have h1b : Summable fun k : ℕ ↦ q ^ (5 * (8 * k + 1)) / (1 - q ^ (8 * (8 * k + 1))) :=
    summable_eisenstein_term hq1 5 8 1 (by norm_num) (by norm_num) (by norm_num)
  have h3a : Summable fun k : ℕ ↦ q ^ (3 * (8 * k + 3)) / (1 - q ^ (8 * (8 * k + 3))) :=
    summable_eisenstein_term hq1 3 8 3 (by norm_num) (by norm_num) (by norm_num)
  have h3b : Summable fun k : ℕ ↦ q ^ (7 * (8 * k + 3)) / (1 - q ^ (8 * (8 * k + 3))) :=
    summable_eisenstein_term hq1 7 8 3 (by norm_num) (by norm_num) (by norm_num)
  have h5a : Summable fun k : ℕ ↦ q ^ (8 * k + 5) / (1 - q ^ (8 * (8 * k + 5))) := by
    simpa only [one_mul] using
      summable_eisenstein_term hq1 1 8 5 (by norm_num) (by norm_num) (by norm_num)
  have h5b : Summable fun k : ℕ ↦ q ^ (5 * (8 * k + 5)) / (1 - q ^ (8 * (8 * k + 5))) :=
    summable_eisenstein_term hq1 5 8 5 (by norm_num) (by norm_num) (by norm_num)
  have h7a : Summable fun k : ℕ ↦ q ^ (7 * (8 * k + 7)) / (1 - q ^ (8 * (8 * k + 7))) :=
    summable_eisenstein_term hq1 7 8 7 (by norm_num) (by norm_num) (by norm_num)
  have h7b : Summable fun k : ℕ ↦ q ^ (3 * (8 * k + 7)) / (1 - q ^ (8 * (8 * k + 7))) :=
    summable_eisenstein_term hq1 3 8 7 (by norm_num) (by norm_num) (by norm_num)
  have hs1 : (∑' k : ℕ, (q ^ (8 * k + 1) - q ^ (5 * (8 * k + 1))) /
        (1 - q ^ (8 * (8 * k + 1)))) =
      (∑' k : ℕ, q ^ (8 * k + 1) / (1 - q ^ (8 * (8 * k + 1)))) -
        (∑' k : ℕ, q ^ (5 * (8 * k + 1)) / (1 - q ^ (8 * (8 * k + 1)))) := by
    rw [← h1a.tsum_sub h1b]; exact tsum_congr fun k ↦ by rw [sub_div]
  have hs3 : (∑' k : ℕ, (q ^ (3 * (8 * k + 3)) + q ^ (7 * (8 * k + 3))) /
        (1 - q ^ (8 * (8 * k + 3)))) =
      (∑' k : ℕ, q ^ (3 * (8 * k + 3)) / (1 - q ^ (8 * (8 * k + 3)))) +
        (∑' k : ℕ, q ^ (7 * (8 * k + 3)) / (1 - q ^ (8 * (8 * k + 3)))) := by
    rw [← h3a.tsum_add h3b]; exact tsum_congr fun k ↦ by rw [add_div]
  have hs5 : (∑' k : ℕ, (q ^ (8 * k + 5) + q ^ (5 * (8 * k + 5))) /
        (1 - q ^ (8 * (8 * k + 5)))) =
      (∑' k : ℕ, q ^ (8 * k + 5) / (1 - q ^ (8 * (8 * k + 5)))) +
        (∑' k : ℕ, q ^ (5 * (8 * k + 5)) / (1 - q ^ (8 * (8 * k + 5)))) := by
    rw [← h5a.tsum_add h5b]; exact tsum_congr fun k ↦ by rw [add_div]
  have hs7 : (∑' k : ℕ, (q ^ (7 * (8 * k + 7)) - q ^ (3 * (8 * k + 7))) /
        (1 - q ^ (8 * (8 * k + 7)))) =
      (∑' k : ℕ, q ^ (7 * (8 * k + 7)) / (1 - q ^ (8 * (8 * k + 7)))) -
        (∑' k : ℕ, q ^ (3 * (8 * k + 7)) / (1 - q ^ (8 * (8 * k + 7)))) := by
    rw [← h7a.tsum_sub h7b]; exact tsum_congr fun k ↦ by rw [sub_div]
  have hrew : (∑' k : ℕ, (q ^ (8 * k + 1) - q ^ (5 * (8 * k + 1))) /
        (1 - q ^ (8 * (8 * k + 1)))) -
      (∑' k : ℕ, (q ^ (3 * (8 * k + 3)) + q ^ (7 * (8 * k + 3))) /
        (1 - q ^ (8 * (8 * k + 3)))) +
      (∑' k : ℕ, (q ^ (8 * k + 5) + q ^ (5 * (8 * k + 5))) /
        (1 - q ^ (8 * (8 * k + 5)))) -
      (∑' k : ℕ, (q ^ (7 * (8 * k + 7)) - q ^ (3 * (8 * k + 7))) /
        (1 - q ^ (8 * (8 * k + 7)))) =
      ((∑' k : ℕ, q ^ (8 * k + 1) / (1 - q ^ (8 * (8 * k + 1)))) -
        (∑' k : ℕ, q ^ (7 * (8 * k + 7)) / (1 - q ^ (8 * (8 * k + 7))))) -
      ((∑' k : ℕ, q ^ (5 * (8 * k + 1)) / (1 - q ^ (8 * (8 * k + 1)))) -
        (∑' k : ℕ, q ^ (3 * (8 * k + 7)) / (1 - q ^ (8 * (8 * k + 7))))) -
      ((∑' k : ℕ, q ^ (3 * (8 * k + 3)) / (1 - q ^ (8 * (8 * k + 3)))) -
        (∑' k : ℕ, q ^ (5 * (8 * k + 5)) / (1 - q ^ (8 * (8 * k + 5))))) -
      ((∑' k : ℕ, q ^ (7 * (8 * k + 3)) / (1 - q ^ (8 * (8 * k + 3)))) -
        (∑' k : ℕ, q ^ (8 * k + 5) / (1 - q ^ (8 * (8 * k + 5))))) := by
    rw [hs1, hs3, hs5, hs7]; ring
  norm_num only at hpair1 hpair2 hpair3 hpair4
  have hp1 : (∑' k : ℕ, q ^ (8 * k + 1) / (1 - q ^ (8 * (8 * k + 1)))) -
      (∑' k : ℕ, q ^ (7 * (8 * k + 7)) / (1 - q ^ (8 * (8 * k + 7)))) =
      q * (TauCeti.qPochhammerInf (q ^ 16) (q ^ 64) *
          TauCeti.qPochhammerInf (q ^ 48) (q ^ 64) *
          TauCeti.qPochhammerInf (q ^ 64) (q ^ 64) ^ 2 /
        (TauCeti.qPochhammerInf (q ^ 8) (q ^ 64) * TauCeti.qPochhammerInf (q ^ 56) (q ^ 64) *
          TauCeti.qPochhammerInf (q ^ 8) (q ^ 64) *
          TauCeti.qPochhammerInf (q ^ 56) (q ^ 64))) :=
    tsum_sub_congr_eq (by simpa only [pow_one] using hpair1)
      (fun k ↦ by rw [show 8 * (8 * k + 1) = 64 * k + 8 by ring])
      (fun k ↦ by rw [show 7 * (8 * k + 7) = 56 * k + 49 by ring,
        show 8 * (8 * k + 7) = 64 * k + 56 by ring])
  have hp2 : (∑' k : ℕ, q ^ (5 * (8 * k + 1)) / (1 - q ^ (8 * (8 * k + 1)))) -
      (∑' k : ℕ, q ^ (3 * (8 * k + 7)) / (1 - q ^ (8 * (8 * k + 7)))) =
      q ^ 5 * (TauCeti.qPochhammerInf (q ^ 48) (q ^ 64) *
          TauCeti.qPochhammerInf (q ^ 16) (q ^ 64) *
          TauCeti.qPochhammerInf (q ^ 64) (q ^ 64) ^ 2 /
        (TauCeti.qPochhammerInf (q ^ 8) (q ^ 64) * TauCeti.qPochhammerInf (q ^ 56) (q ^ 64) *
          TauCeti.qPochhammerInf (q ^ 40) (q ^ 64) *
          TauCeti.qPochhammerInf (q ^ 24) (q ^ 64))) :=
    tsum_sub_congr_eq hpair2
      (fun k ↦ by rw [show 5 * (8 * k + 1) = 40 * k + 5 by ring,
        show 8 * (8 * k + 1) = 64 * k + 8 by ring])
      (fun k ↦ by rw [show 3 * (8 * k + 7) = 24 * k + 21 by ring,
        show 8 * (8 * k + 7) = 64 * k + 56 by ring])
  have hp3 : (∑' k : ℕ, q ^ (3 * (8 * k + 3)) / (1 - q ^ (8 * (8 * k + 3)))) -
      (∑' k : ℕ, q ^ (5 * (8 * k + 5)) / (1 - q ^ (8 * (8 * k + 5)))) =
      q ^ 9 * (TauCeti.qPochhammerInf (q ^ 48) (q ^ 64) *
          TauCeti.qPochhammerInf (q ^ 16) (q ^ 64) *
          TauCeti.qPochhammerInf (q ^ 64) (q ^ 64) ^ 2 /
        (TauCeti.qPochhammerInf (q ^ 24) (q ^ 64) * TauCeti.qPochhammerInf (q ^ 40) (q ^ 64) *
          TauCeti.qPochhammerInf (q ^ 24) (q ^ 64) *
          TauCeti.qPochhammerInf (q ^ 40) (q ^ 64))) :=
    tsum_sub_congr_eq hpair3
      (fun k ↦ by rw [show 3 * (8 * k + 3) = 24 * k + 9 by ring,
        show 8 * (8 * k + 3) = 64 * k + 24 by ring])
      (fun k ↦ by rw [show 5 * (8 * k + 5) = 40 * k + 25 by ring,
        show 8 * (8 * k + 5) = 64 * k + 40 by ring])
  have hp4 : (∑' k : ℕ, q ^ (7 * (8 * k + 3)) / (1 - q ^ (8 * (8 * k + 3)))) -
      (∑' k : ℕ, q ^ (8 * k + 5) / (1 - q ^ (8 * (8 * k + 5)))) =
      q ^ 21 * (TauCeti.qPochhammerInf (q ^ 80) (q ^ 64) *
          TauCeti.qPochhammerInf (q ^ (-16 : ℤ)) (q ^ 64) *
          TauCeti.qPochhammerInf (q ^ 64) (q ^ 64) ^ 2 /
        (TauCeti.qPochhammerInf (q ^ 24) (q ^ 64) * TauCeti.qPochhammerInf (q ^ 40) (q ^ 64) *
          TauCeti.qPochhammerInf (q ^ 56) (q ^ 64) *
          TauCeti.qPochhammerInf (q ^ 8) (q ^ 64))) :=
    tsum_sub_congr_eq hpair4
      (fun k ↦ by
        rw [← zpow_natCast q (7 * (8 * k + 3)), ← zpow_natCast q (8 * (8 * k + 3)),
          show (56 : ℤ) * k + 21 = ((7 * (8 * k + 3) : ℕ) : ℤ) by push_cast; ring,
          show (64 : ℤ) * k + 24 = ((8 * (8 * k + 3) : ℕ) : ℤ) by push_cast; ring])
      (fun k ↦ by
        rw [← zpow_natCast q (8 * k + 5), ← zpow_natCast q (8 * (8 * k + 5)),
          show (8 : ℤ) * k + 5 = ((8 * k + 5 : ℕ) : ℤ) by push_cast; ring,
          show (64 : ℤ) * k + 40 = ((8 * (8 * k + 5) : ℕ) : ℤ) by push_cast; ring])
  have hshift_neg : TauCeti.qPochhammerInf (q ^ 80) (q ^ 64) *
      TauCeti.qPochhammerInf (q ^ (-16 : ℤ)) (q ^ 64) =
      -(q ^ 16)⁻¹ * TauCeti.qPochhammerInf (q ^ 16) (q ^ 64) *
        TauCeti.qPochhammerInf (q ^ 48) (q ^ 64) := by
    have hq64 := norm_pow_lt_one_pos hq1 (n := 64) (by norm_num)
    have hs_pos := TauCeti.qPochhammerInf_eq_mul_shift hq64 (q ^ 16)
    rw [show q ^ 16 * q ^ 64 = q ^ 80 by ring] at hs_pos
    have hs_neg := TauCeti.qPochhammerInf_eq_mul_shift hq64 (q ^ (-16 : ℤ))
    rw [show q ^ (-16 : ℤ) * q ^ 64 = q ^ 48 by
      rw [← zpow_natCast q 64, ← zpow_add₀ hq0]; norm_num] at hs_neg
    have hneg16 : q ^ (-16 : ℤ) = (q ^ 16)⁻¹ := by norm_num
    rw [hs_neg, hneg16]
    calc TauCeti.qPochhammerInf (q ^ 80) (q ^ 64) *
          ((1 - (q ^ 16)⁻¹) * TauCeti.qPochhammerInf (q ^ 48) (q ^ 64))
        = -(q ^ 16)⁻¹ * ((1 - q ^ 16) * TauCeti.qPochhammerInf (q ^ 80) (q ^ 64)) *
            TauCeti.qPochhammerInf (q ^ 48) (q ^ 64) := by
          field_simp [pow_ne_zero 16 hq0]; ring
      _ = -(q ^ 16)⁻¹ * TauCeti.qPochhammerInf (q ^ 16) (q ^ 64) *
            TauCeti.qPochhammerInf (q ^ 48) (q ^ 64) := by rw [← hs_pos]
  have h8e := eta_nat_mul hτ (k := 8) (by norm_num)
  have h16e := eta_nat_mul hτ (k := 16) (by norm_num)
  have h32e := eta_nat_mul hτ (k := 32) (by norm_num)
  have h64e := eta_nat_mul hτ (k := 64) (by norm_num)
  norm_num only at h8e h16e h32e h64e
  change _root_.ModularForm.eta (8 * τ) = _ * TauCeti.qPochhammerInf (q ^ 8) (q ^ 8) at h8e
  change _root_.ModularForm.eta (16 * τ) = _ * TauCeti.qPochhammerInf (q ^ 16) (q ^ 16) at h16e
  change _root_.ModularForm.eta (32 * τ) = _ * TauCeti.qPochhammerInf (q ^ 32) (q ^ 32) at h32e
  change _root_.ModularForm.eta (64 * τ) = _ * TauCeti.qPochhammerInf (q ^ 64) (q ^ 64) at h64e
  set u := cexp (π * I * τ / 12)
  have hq_u : q = u ^ 24 := by
    dsimp only [q, u]; rw [qParam_def, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hev8 := QCalculus.qPochhammerInf_eq_mul_even_odd (q ^ 8)
    (norm_pow_lt_one_pos hq1 (n := 8) (by norm_num))
  rw [show (q ^ 8) ^ 2 = q ^ 16 by ring, show q ^ 8 * q ^ 8 = q ^ 16 by ring] at hev8
  have hev16 := QCalculus.qPochhammerInf_eq_mul_even_odd (q ^ 16)
    (norm_pow_lt_one_pos hq1 (n := 16) (by norm_num))
  rw [show (q ^ 16) ^ 2 = q ^ 32 by ring, show q ^ 16 * q ^ 16 = q ^ 32 by ring] at hev16
  have hev16_32 := QCalculus.qPochhammerInf_eq_mul_even_odd (q ^ 16)
    (norm_pow_lt_one_pos hq1 (n := 32) (by norm_num))
  rw [show (q ^ 32) ^ 2 = q ^ 64 by ring, show q ^ 16 * q ^ 32 = q ^ 48 by ring] at hev16_32
  have hev8_16 := QCalculus.qPochhammerInf_eq_mul_even_odd (q ^ 8)
    (norm_pow_lt_one_pos hq1 (n := 16) (by norm_num))
  rw [show (q ^ 16) ^ 2 = q ^ 32 by ring, show q ^ 8 * q ^ 16 = q ^ 24 by ring] at hev8_16
  have hev8_32 := QCalculus.qPochhammerInf_eq_mul_even_odd (q ^ 8)
    (norm_pow_lt_one_pos hq1 (n := 32) (by norm_num))
  rw [show (q ^ 32) ^ 2 = q ^ 64 by ring, show q ^ 8 * q ^ 32 = q ^ 40 by ring] at hev8_32
  have hev24_32 := QCalculus.qPochhammerInf_eq_mul_even_odd (q ^ 24)
    (norm_pow_lt_one_pos hq1 (n := 32) (by norm_num))
  rw [show (q ^ 32) ^ 2 = q ^ 64 by ring, show q ^ 24 * q ^ 32 = q ^ 56 by ring] at hev24_32
  have hH4 := ramanujanH_sq_eq_qPochhammerInf hq4_1
  rw [show (q ^ 4) ^ 2 = q ^ 8 by ring, show (q ^ 4) ^ 6 = q ^ 24 by ring,
    show (q ^ 4) ^ 10 = q ^ 40 by ring, show (q ^ 4) ^ 14 = q ^ 56 by ring,
    show (q ^ 4) ^ 16 = q ^ 64 by ring] at hH4
  have h_eta_prod : _root_.ModularForm.eta (16 * τ) ^ 2 * _root_.ModularForm.eta (64 * τ) ^ 2 /
      (_root_.ModularForm.eta (8 * τ) * _root_.ModularForm.eta (32 * τ)) =
      q ^ 5 * (TauCeti.qPochhammerInf (q ^ 16) (q ^ 16) ^ 2 *
        TauCeti.qPochhammerInf (q ^ 64) (q ^ 64) ^ 2 /
        (TauCeti.qPochhammerInf (q ^ 8) (q ^ 8) *
          TauCeti.qPochhammerInf (q ^ 32) (q ^ 32))) := by
    have hu0 : u ≠ 0 := Complex.exp_ne_zero _
    rw [h8e, h16e, h32e, h64e]
    have hpow : (u ^ 16) ^ 2 * (u ^ 64) ^ 2 / (u ^ 8 * u ^ 32) = q ^ 5 := by
      rw [hq_u]; field_simp [hu0]
    rw [← hpow]
    field_simp [hu0,
      qPochhammerInf_pow_ne_zero hq1 (a := 8) (k := 8) (by norm_num) (by norm_num),
      qPochhammerInf_pow_ne_zero hq1 (a := 32) (k := 32) (by norm_num) (by norm_num)]
  rw [hrew, hp1, hp2, hp3, hp4, hshift_neg, h_eta_prod, hH4,
    hev8, hev16, hev16_32, hev8_16, hev8_32, hev24_32]
  field_simp [hq0,
    qPochhammerInf_pow_ne_zero hq1 (a := 8) (k := 64) (by norm_num) (by norm_num),
    qPochhammerInf_pow_ne_zero hq1 (a := 16) (k := 64) (by norm_num) (by norm_num),
    qPochhammerInf_pow_ne_zero hq1 (a := 24) (k := 64) (by norm_num) (by norm_num),
    qPochhammerInf_pow_ne_zero hq1 (a := 32) (k := 32) (by norm_num) (by norm_num),
    qPochhammerInf_pow_ne_zero hq1 (a := 40) (k := 64) (by norm_num) (by norm_num),
    qPochhammerInf_pow_ne_zero hq1 (a := 48) (k := 64) (by norm_num) (by norm_num),
    qPochhammerInf_pow_ne_zero hq1 (a := 56) (k := 64) (by norm_num) (by norm_num),
    qPochhammerInf_pow_ne_zero hq1 (a := 64) (k := 64) (by norm_num) (by norm_num)]
  ring

/-- Residue-modulo-8 level-eight Eisenstein identity (Theorem 4.3 `(iii)`) on the upper half-plane
$\mathrm{Im}(\tau) > 0$, deduced from `chaudharyVanitha_3_1_iii` via `\eqref{H-H}`. -/
theorem eisenstein_4_3_iii {τ : ℂ} (hτ : 0 < τ.im) :
    let q := qParam τ
    (∑' k : ℕ, (q ^ (8 * k + 1) - q ^ (5 * (8 * k + 1))) / (1 - q ^ (8 * (8 * k + 1)))) -
        (∑' k : ℕ, (q ^ (3 * (8 * k + 3)) + q ^ (7 * (8 * k + 3))) /
          (1 - q ^ (8 * (8 * k + 3)))) +
        (∑' k : ℕ, (q ^ (8 * k + 5) + q ^ (5 * (8 * k + 5))) /
          (1 - q ^ (8 * (8 * k + 5)))) -
        (∑' k : ℕ, (q ^ (7 * (8 * k + 7)) - q ^ (3 * (8 * k + 7))) /
          (1 - q ^ (8 * (8 * k + 7)))) =
      (_root_.ModularForm.eta (16 * τ) ^ 2 * _root_.ModularForm.eta (64 * τ) ^ 2 /
          (_root_.ModularForm.eta (8 * τ) * _root_.ModularForm.eta (32 * τ))) *
        (ramanujanPhi (q ^ 16) / (q ^ 4 * ramanujanPsi (q ^ 32))) := by
  intro q
  have hsub := ramanujanH_inv_sub_self_sq
    (norm_pos_iff.mpr (pow_ne_zero 4 (qParam_ne_zero τ)))
    (norm_pow_lt_one_pos (qParam_pos_im hτ) (n := 4) (by norm_num))
  rw [show (qParam τ ^ 4) ^ 4 = q ^ 16 by ring, show (qParam τ ^ 4) ^ 8 = q ^ 32 by ring] at hsub
  rw [chaudharyVanitha_3_1_iii hτ]; exact congrArg (_ * ·) hsub

end LevelEight1Psi1

end Papers.arxiv_2603_29284
