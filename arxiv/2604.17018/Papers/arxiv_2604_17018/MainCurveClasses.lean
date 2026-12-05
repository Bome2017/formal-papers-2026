module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alen Andrašek, "On Regular Higher Power
   Rational Diophantine Triples", arXiv:2604.17018, https://arxiv.org/abs/2604.17018. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.GroupTheory.Torsion
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Papers.arxiv_2604_17018.MainCurve

import Mathlib.Algebra.Squarefree.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Proposition 2: Mordell--Weil Rank $0$ and Torsion Structure of $E_r(\mathbb{Q}(r))$

This module completes the proof of **Proposition 2** (lines 248--258 of Alen Andrašek, *On Regular
Higher Power Rational Diophantine Triples*, `arXiv:2604.17018v2`) under standard Lean axioms, via
an elementary polynomial $2$-descent and height-descent argument over $\mathbb{Q}[r]$:

1. Square-class classification of $(x + 2r^2, x - 2r^2, x - r^4 - 1)$ into the exact $4$ classes
   represented by $G_8$ (`mainCurve_poly_four_classes`).
2. Coset decomposition $E_r(\mathbb{Q}(r)) = G_8 + 2 E_r(\mathbb{Q}(r))$ via $3$-point Lagrange
   interpolation on `WeierstrassCurve.Affine.μ` (`mainCurve_exists_coset_two_nsmul`).
3. Polynomial height descent on $4 E_r(\mathbb{Q}(r))$ proving $4 \cdot P = 0$ for every
   $P \in E_r(\mathbb{Q}(r))$ (`mainCurve_four_nsmul_eq_zero`).
4. Full Mordell--Weil structure theorems: `mainCurve_points_eq_finset`, `mainCurvePointsEquiv`,
   `mainCurve_torsion_eq_top`, `mainCurveTorsionEquiv`, `mainCurve_rank_eq_zero`,
   `mainCurve_finrank_eq_zero`, and `mainCurve_freeRank_eq_zero`.
-/

public section

namespace Papers.arxiv_2604_17018

open Polynomial

/-! ### Polynomial UFD and $\mathbb{Q}(i)$ square-class helpers -/

private noncomputable def unitC {r : ℚ} (hr : r ≠ 0) : ℚ[X]ˣ where
  val := C r
  inv := C r⁻¹
  val_inv := by rw [← C_mul, mul_inv_cancel₀ hr, map_one]
  inv_val := by rw [← C_mul, inv_mul_cancel₀ hr, map_one]

private lemma poly_not_sq_mul_prime_eq_sq {U p q B : ℚ[X]} (hU : U ≠ 0) (hp : Prime p)
    (hpq : ¬ p ∣ q) : U ^ 2 * (p * q) ≠ B ^ 2 := by
  suffices ∀ n : ℕ, ∀ U B : ℚ[X], U.natDegree = n → U ≠ 0 → U ^ 2 * (p * q) ≠ B ^ 2 from
    this U.natDegree U B rfl hU
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro U B hdeg hU heq
    have hpB2 : p ∣ B ^ 2 := ⟨U ^ 2 * q, by linear_combination -heq⟩
    obtain ⟨B₁, rfl⟩ := hp.dvd_of_dvd_pow hpB2
    have heq1 : U ^ 2 * q = p * B₁ ^ 2 :=
      mul_left_cancel₀ hp.ne_zero
        (show p * (U ^ 2 * q) = p * (p * B₁ ^ 2) by linear_combination heq)
    have hpU2q : p ∣ U ^ 2 * q := ⟨B₁ ^ 2, heq1⟩
    have hpU2 : p ∣ U ^ 2 := (hp.dvd_or_dvd hpU2q).resolve_right hpq
    obtain ⟨U₁, rfl⟩ := hp.dvd_of_dvd_pow hpU2
    have hU₁_ne : U₁ ≠ 0 := right_ne_zero_of_mul hU
    have heq2 : U₁ ^ 2 * (p * q) = B₁ ^ 2 :=
      mul_left_cancel₀ hp.ne_zero
        (show p * (U₁ ^ 2 * (p * q)) = p * B₁ ^ 2 by linear_combination heq1)
    have hp_deg_pos : 0 < p.natDegree :=
      Polynomial.natDegree_pos_iff_degree_pos.mpr
        (Polynomial.degree_pos_of_irreducible hp.irreducible)
    have hU₁_deg : U₁.natDegree < n := by
      rw [← hdeg, Polynomial.natDegree_mul hp.ne_zero hU₁_ne]
      omega
    exact ih U₁.natDegree hU₁_deg U₁ B₁ rfl hU₁_ne heq2

private lemma irreducible_X_add_C_rat (a : ℚ) : Irreducible (X + C a : ℚ[X]) :=
  Polynomial.irreducible_of_degree_eq_one (by compute_degree!)

private lemma irreducible_X_sub_C_rat (a : ℚ) : Irreducible (X - C a : ℚ[X]) := by
  have h : (X - C a : ℚ[X]) = X + C (-a) := by rw [map_neg, sub_eq_add_neg]
  rw [h]
  exact irreducible_X_add_C_rat (-a)

private lemma irreducible_X_sq_add_one_rat : Irreducible (X ^ 2 + 1 : ℚ[X]) := by
  have hdeg : (X ^ 2 + 1 : ℚ[X]).natDegree = 2 := by compute_degree!
  have hmon : (X ^ 2 + 1 : ℚ[X]).Monic := by monicity!
  refine ⟨fun hu ↦ by linarith [Polynomial.natDegree_eq_zero_of_isUnit hu], ?_⟩
  intro a b hab
  have ha0 : a ≠ 0 := left_ne_zero_of_mul (hab ▸ hmon.ne_zero)
  have hb0 : b ≠ 0 := right_ne_zero_of_mul (hab ▸ hmon.ne_zero)
  have hsum : a.natDegree + b.natDegree = 2 := by
    rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, hdeg]
  by_cases ha_deg : a.natDegree = 0
  · have hc := Polynomial.eq_C_of_natDegree_eq_zero ha_deg
    rw [hc] at ha0 ⊢
    exact Or.inl (unitC (C_ne_zero.mp ha0)).isUnit
  · by_cases hb_deg : b.natDegree = 0
    · have hc := Polynomial.eq_C_of_natDegree_eq_zero hb_deg
      rw [hc] at hb0 ⊢
      exact Or.inr (unitC (C_ne_zero.mp hb0)).isUnit
    · exfalso
      have ha1 : a.natDegree = 1 := by omega
      obtain ⟨c, d, ha_eq⟩ := Polynomial.exists_eq_X_add_C_of_natDegree_le_one (le_of_eq ha1)
      have hc0 : c ≠ 0 := by
        intro hc
        rw [ha_eq, hc, map_zero, zero_mul, zero_add, natDegree_C] at ha1
        exact zero_ne_one ha1
      have hev := congrArg (Polynomial.eval (-d / c)) hab
      simp only [ha_eq, eval_mul, eval_add, eval_pow, eval_X, eval_C, eval_one] at hev
      rw [mul_div_cancel₀ _ hc0, neg_add_cancel, zero_mul] at hev
      nlinarith [sq_nonneg (-d / c)]

private lemma monic_irreducible_eq_of_dvd_pow {p q : ℚ[X]} (hp_mon : p.Monic)
    (hp_irr : Irreducible p) (hq_mon : q.Monic) (hq_irr : Irreducible q) {n : ℕ}
    (hdvd : p ∣ q ^ n) : p = q := by
  have hd : p ∣ q := hp_irr.prime.dvd_of_dvd_pow hdvd
  exact eq_of_monic_of_associated hp_mon hq_mon (hp_irr.associated_of_dvd hq_irr hd)

private lemma monic_squarefree_subset_pair {s p₁ p₂ : ℚ[X]} (hs_mon : s.Monic)
    (hs_sf : Squarefree s) (hp₁_mon : p₁.Monic) (hp₁_irr : Irreducible p₁)
    (hp₂_mon : p₂.Monic) (hp₂_irr : Irreducible p₂)
    (hfac : ∀ p : ℚ[X], p.Monic → Irreducible p → p ∣ s → p = p₁ ∨ p = p₂) :
    s = 1 ∨ s = p₁ ∨ s = p₂ ∨ s = p₁ * p₂ := by
  suffices ∀ n : ℕ, ∀ s : ℚ[X], s.natDegree = n → s.Monic → Squarefree s →
      (∀ p : ℚ[X], p.Monic → Irreducible p → p ∣ s → p = p₁ ∨ p = p₂) →
      s = 1 ∨ s = p₁ ∨ s = p₂ ∨ s = p₁ * p₂ from
    this s.natDegree s rfl hs_mon hs_sf hfac
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro s hdeg hmon hsf hf
    by_cases hu : IsUnit s
    · exact Or.inl (eq_of_monic_of_associated hmon monic_one (associated_one_iff_isUnit.mpr hu))
    · obtain ⟨q, hq_irr, hq_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hu hmon.ne_zero
      have hq_lc : q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hq_irr.ne_zero
      set p := C q.leadingCoeff⁻¹ * q
      have hp_mon : p.Monic := by
        rw [Monic, leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ hq_lc]
      have hp_assoc : Associated q p :=
        ⟨unitC (inv_ne_zero hq_lc), by dsimp [p, unitC]; ring⟩
      have hp_irr : Irreducible p := hp_assoc.irreducible hq_irr
      obtain ⟨t, hs_eq⟩ := hp_assoc.symm.dvd.trans hq_dvd
      have ht_mon : t.Monic := by
        have hl : (p * t).leadingCoeff = 1 := hs_eq ▸ hmon.leadingCoeff
        rwa [leadingCoeff_mul, hp_mon.leadingCoeff, one_mul] at hl
      have hpt_sf : Squarefree (p * t) := hs_eq ▸ hsf
      have ht_sf : Squarefree t := hpt_sf.of_mul_right
      have hp_not_dvd_t : ¬ p ∣ t := by
        rintro ⟨u, hu⟩
        have hpp : p * p ∣ s := ⟨u, by linear_combination hs_eq + p * hu⟩
        exact hp_irr.not_isUnit (hsf p hpp)
      have hp_deg : 0 < p.natDegree :=
        Polynomial.natDegree_pos_iff_degree_pos.mpr
          (Polynomial.degree_pos_of_irreducible hp_irr)
      have ht_deg : t.natDegree < n := by
        rw [← hdeg, hs_eq, Polynomial.natDegree_mul hp_mon.ne_zero ht_mon.ne_zero]
        omega
      have ht_fac : ∀ r : ℚ[X], r.Monic → Irreducible r → r ∣ t → r = p₁ ∨ r = p₂ :=
        fun r hr_m hr_i hrd ↦ hf r hr_m hr_i (hrd.trans ⟨p, by rw [hs_eq, mul_comm]⟩)
      have hp_or := hf p hp_mon hp_irr ⟨t, hs_eq⟩
      have ht_cases := ih t.natDegree ht_deg t rfl ht_mon ht_sf ht_fac
      rcases hp_or with hp1 | hp2 <;> rcases ht_cases with rfl | rfl | rfl | rfl
      · exact Or.inr (Or.inl (by rw [hs_eq, hp1, mul_one]))
      · exact absurd (hp1 ▸ dvd_rfl) hp_not_dvd_t
      · exact Or.inr (Or.inr (Or.inr (by rw [hs_eq, hp1])))
      · exact absurd (hp1 ▸ dvd_mul_right p₁ p₂) hp_not_dvd_t
      · exact Or.inr (Or.inr (Or.inl (by rw [hs_eq, hp2, mul_one])))
      · exact Or.inr (Or.inr (Or.inr (by rw [hs_eq, hp2, mul_comm])))
      · exact absurd (hp2 ▸ dvd_rfl) hp_not_dvd_t
      · exact absurd (hp2 ▸ dvd_mul_left p₂ p₁) hp_not_dvd_t

private lemma dvd_of_squarefree_forall_irreducible {a b : ℚ[X]} (ha_ne : a ≠ 0)
    (ha_sf : Squarefree a) (hfac : ∀ q : ℚ[X], Irreducible q → q ∣ a → q ∣ b) : a ∣ b := by
  suffices ∀ n : ℕ, ∀ a b : ℚ[X], a.natDegree = n → a ≠ 0 → Squarefree a →
      (∀ q : ℚ[X], Irreducible q → q ∣ a → q ∣ b) → a ∣ b from
    this a.natDegree a b rfl ha_ne ha_sf hfac
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro a b hdeg ha0 hasf hf
    by_cases hu : IsUnit a
    · exact hu.dvd
    · obtain ⟨q, hq_irr, a', rfl⟩ := WfDvdMonoid.exists_irreducible_factor hu ha0
      obtain ⟨b', rfl⟩ := hf q hq_irr (dvd_mul_right q a')
      have ha'_ne : a' ≠ 0 := right_ne_zero_of_mul ha0
      have ha'_sf : Squarefree a' := hasf.of_mul_right
      have hq_not_a' : ¬ q ∣ a' := fun ⟨u, hu⟩ ↦
        hq_irr.not_isUnit (hasf q ⟨u, by rw [hu]; ring⟩)
      have hq_deg : 0 < q.natDegree :=
        Polynomial.natDegree_pos_iff_degree_pos.mpr
          (Polynomial.degree_pos_of_irreducible hq_irr)
      have ha'_deg : a'.natDegree < n := by
        rw [← hdeg, Polynomial.natDegree_mul hq_irr.ne_zero ha'_ne]
        omega
      have hf' : ∀ r : ℚ[X], Irreducible r → r ∣ a' → r ∣ b' := by
        intro r hr_i hra'
        have hrb : r ∣ q * b' := hf r hr_i (hra'.trans (dvd_mul_left a' q))
        rcases hr_i.prime.dvd_or_dvd hrb with hrq | hrb'
        · exfalso
          exact hq_not_a' ((hr_i.associated_of_dvd hq_irr hrq).symm.dvd.trans hra')
        · exact hrb'
      exact mul_dvd_mul_left q (ih a'.natDegree ha'_deg a' b' rfl ha'_ne ha'_sf hf')

private lemma monic_squarefree_eq_of_sq_mul_eq_sq {t₁ t₂ U B : ℚ[X]} {c : ℚ}
    (ht1_mon : t₁.Monic) (ht1_sf : Squarefree t₁) (ht2_mon : t₂.Monic) (ht2_sf : Squarefree t₂)
    (hU : U ≠ 0) (hc : c ≠ 0) (heq : U ^ 2 * C c * (t₁ * t₂) = B ^ 2) :
    t₁ = t₂ := by
  have hdvd : ∀ a b : ℚ[X], a.Monic → Squarefree a →
      U ^ 2 * C c * (a * b) = B ^ 2 → a ∣ b := by
    intro a b ha_m ha_sf hab
    refine dvd_of_squarefree_forall_irreducible ha_m.ne_zero ha_sf fun q hq_i hqa ↦ ?_
    by_contra hqb
    obtain ⟨a', rfl⟩ := hqa
    have hqa' : ¬ q ∣ a' := fun ⟨u, hu⟩ ↦ hq_i.not_isUnit (ha_sf q ⟨u, by rw [hu]; ring⟩)
    have hnot : ¬ q ∣ C c * a' * b := by
      intro hd
      rcases hq_i.prime.dvd_or_dvd hd with hd1 | hdb
      · rcases hq_i.prime.dvd_or_dvd hd1 with hdc | hda'
        · exact hq_i.not_isUnit (isUnit_of_dvd_unit hdc (unitC hc).isUnit)
        · exact hqa' hda'
      · exact hqb hdb
    exact @poly_not_sq_mul_prime_eq_sq U q (C c * a' * b) B hU hq_i.prime hnot
      (by linear_combination hab)
  have h12 : t₁ ∣ t₂ := hdvd t₁ t₂ ht1_mon ht1_sf heq
  have h21 : t₂ ∣ t₁ := hdvd t₂ t₁ ht2_mon ht2_sf (by rw [mul_comm t₂ t₁]; exact heq)
  exact eq_of_monic_of_associated ht1_mon ht2_mon (associated_of_dvd_dvd h12 h21)

private abbrev GaussRat := QuadraticAlgebra ℚ (-1) 0

private lemma gaussRat_omega_sq : (QuadraticAlgebra.omega : GaussRat) ^ 2 = -1 := by
  ext <;> simp [sq, QuadraticAlgebra.omega]

private lemma gaussRat_eq_zero_iff (z : GaussRat) : z = 0 ↔ z.re = 0 ∧ z.im = 0 := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨h1, h2⟩; ext <;> assumption

private lemma gaussRat_re_sq_add_im_sq_pos {z : GaussRat} (hz : z ≠ 0) :
    0 < z.re ^ 2 + z.im ^ 2 := by
  by_contra hle
  have hle' : z.re ^ 2 + z.im ^ 2 ≤ 0 := not_lt.mp hle
  have hre : z.re = 0 := by nlinarith [sq_nonneg z.re, sq_nonneg z.im]
  have him : z.im = 0 := by nlinarith [sq_nonneg z.re, sq_nonneg z.im]
  exact hz ((gaussRat_eq_zero_iff z).mpr ⟨hre, him⟩)

private lemma rat_not_isSquare_two : ¬ IsSquare (2 : ℚ) := by
  rintro ⟨q, hq⟩
  have hq_rat : (q.num : ℚ) ^ 2 / (q.den : ℚ) ^ 2 = 2 := by
    rw [← div_pow, Rat.num_div_den, sq, ← hq]
  have hq_int : q.num ^ 2 = 2 * (q.den : ℤ) ^ 2 := by
    have hden_q : (q.den : ℚ) ^ 2 ≠ 0 := by positivity
    exact_mod_cast (div_eq_iff hden_q).mp hq_rat
  have h2_dvd : (2 : ℤ) ∣ q.num ^ 2 := ⟨(q.den : ℤ) ^ 2, hq_int⟩
  obtain ⟨k, hk⟩ := Int.Prime.dvd_pow' Nat.prime_two h2_dvd
  have hden_sq : (q.den : ℤ) ^ 2 = 2 * k ^ 2 := by
    linarith [show q.num ^ 2 = 4 * k ^ 2 by rw [hk]; ring]
  have h2_d : (2 : ℤ) ∣ (q.den : ℤ) := Int.Prime.dvd_pow' Nat.prime_two ⟨k ^ 2, hden_sq⟩
  have hcop : IsCoprime q.num (q.den : ℤ) := Int.isCoprime_iff_gcd_eq_one.mpr q.reduced
  rcases Int.isUnit_iff.mp (hcop.isUnit_of_dvd' ⟨k, hk⟩ h2_d) with hu | hu <;> omega

private lemma gaussRat_not_pm_two_mul_sq_eq_four_sq {c : ℚ} (hc : c = 2 ∨ c = -2)
    {u d : GaussRat} (hd : d ≠ 0) :
    algebraMap ℚ GaussRat c * u ^ 2 ≠ 4 * d ^ 2 := by
  intro heq
  have hn : 0 < d.re ^ 2 + d.im ^ 2 := gaussRat_re_sq_add_im_sq_pos hd
  have hn0 : d.re ^ 2 + d.im ^ 2 ≠ 0 := hn.ne'
  set d_inv : GaussRat := ⟨d.re / (d.re ^ 2 + d.im ^ 2), -d.im / (d.re ^ 2 + d.im ^ 2)⟩
  have hd_mul : d * d_inv = 1 := by
    ext
    · simp only [d_inv, QuadraticAlgebra.re_mul, QuadraticAlgebra.re_one]
      have hre_id : d.re * (d.re / (d.re ^ 2 + d.im ^ 2)) +
          -1 * d.im * (-d.im / (d.re ^ 2 + d.im ^ 2)) =
          (d.re ^ 2 + d.im ^ 2) / (d.re ^ 2 + d.im ^ 2) := by
        rw [mul_div_assoc', mul_div_assoc', ← add_div]
        congr 1
        ring
      rw [hre_id, div_self hn0]
    · simp only [d_inv, QuadraticAlgebra.im_mul, QuadraticAlgebra.im_one]
      ring
  set w : GaussRat := u * d_inv
  have hw2 : algebraMap ℚ GaussRat c * w ^ 2 = 4 := by
    calc algebraMap ℚ GaussRat c * (u * d_inv) ^ 2
        = (algebraMap ℚ GaussRat c * u ^ 2) * d_inv ^ 2 := by ring
      _ = 4 * (d * d_inv) ^ 2 := by rw [heq]; ring
      _ = 4 := by rw [hd_mul, one_pow, mul_one]
  have him : c * (2 * w.re * w.im) = 0 := by
    have h : c * (w.re * w.im + w.im * w.re) = (4 : GaussRat).im := by
      simpa [QuadraticAlgebra.im_mul, sq] using congrArg QuadraticAlgebra.im hw2
    change _ = (0 : ℚ) at h
    linarith
  have hre : c * (w.re ^ 2 - w.im ^ 2) = 4 := by
    have h : c * (w.re * w.re + -(w.im * w.im)) = (4 : GaussRat).re := by
      simpa [QuadraticAlgebra.re_mul, sq] using congrArg QuadraticAlgebra.re hw2
    change _ = (4 : ℚ) at h
    linarith
  rcases hc with rfl | rfl
  · have hprod : w.re * w.im = 0 := by linarith
    rcases mul_eq_zero.mp hprod with hwre | hwim
    · rw [hwre] at hre; nlinarith [sq_nonneg w.im]
    · rw [hwim, zero_pow two_ne_zero, sub_zero] at hre
      exact rat_not_isSquare_two ⟨w.re, by linarith⟩
  · have hprod : w.re * w.im = 0 := by linarith
    rcases mul_eq_zero.mp hprod with hwre | hwim
    · rw [hwre, zero_pow two_ne_zero, zero_sub] at hre
      exact rat_not_isSquare_two ⟨w.im, by linarith⟩
    · rw [hwim] at hre; nlinarith [sq_nonneg w.re]

private lemma dvd_X_sq_add_one_of_aeval_omega_eq_zero {P : ℚ[X]}
    (h : aeval (QuadraticAlgebra.omega : GaussRat) P = 0) :
    (X ^ 2 + 1 : ℚ[X]) ∣ P := by
  have hm : (X ^ 2 + 1 : ℚ[X]).Monic := by monicity!
  rw [← Polynomial.modByMonic_eq_zero_iff_dvd hm]
  obtain ⟨R, hR⟩ : ∃ R, R = P %ₘ (X ^ 2 + 1) := ⟨_, rfl⟩
  rw [← hR]
  have hdiv := Polynomial.modByMonic_add_div P (X ^ 2 + 1)
  rw [← hR] at hdiv
  have haev_div := congrArg (aeval (QuadraticAlgebra.omega : GaussRat)) hdiv
  rw [h, map_add, map_mul] at haev_div
  have haev_X2 : aeval (QuadraticAlgebra.omega : GaussRat) (X ^ 2 + 1 : ℚ[X]) = 0 := by
    simp [gaussRat_omega_sq]
  rw [haev_X2, zero_mul, add_zero] at haev_div
  have hdeg : R.degree < (X ^ 2 + 1 : ℚ[X]).degree := hR ▸ Polynomial.degree_modByMonic_lt P hm
  have hdeg2 : (X ^ 2 + 1 : ℚ[X]).degree = 2 := by
    rw [degree_eq_natDegree hm.ne_zero]
    have hn : (X ^ 2 + 1 : ℚ[X]).natDegree = 2 := by compute_degree!
    rw [hn]; rfl
  rw [hdeg2] at hdeg
  have hnat : R.natDegree ≤ 1 := by
    by_cases hR0 : R = 0
    · simp [hR0]
    · rw [degree_eq_natDegree hR0] at hdeg
      exact Nat.lt_succ_iff.mp (WithBot.coe_lt_coe.mp hdeg)
  obtain ⟨a, b, hRab⟩ := Polynomial.exists_eq_X_add_C_of_natDegree_le_one hnat
  rw [hRab] at haev_div ⊢
  simp only [map_add, map_mul, aeval_C, aeval_X] at haev_div
  have hre : b = 0 := by
    have hr := congrArg QuadraticAlgebra.re haev_div
    simpa [QuadraticAlgebra.omega] using hr
  have him : a = 0 := by
    have hi := congrArg QuadraticAlgebra.im haev_div
    simpa [QuadraticAlgebra.omega] using hi
  simp [hre, him]

/-! ### Step 2: Four-class polynomial factorization theorem -/

/-- Square-class classification for `mainCurve`: for any polynomials $A, B, D \in \mathbb{Q}[X]$
with $D$ monic, $\gcd(A, D) = 1$, $B \neq 0$, and
$B^2 = (A + 2X^2 D^2)(A - 2X^2 D^2)(A - (X^4 + 1) D^2)$, the triple
$(F_1, F_2, F_3) = (A + 2X^2 D^2, A - 2X^2 D^2, A - (X^4 + 1) D^2)$ lies in one of the exact $4$
square classes generated by $G_8$. -/
theorem mainCurve_poly_four_classes {A B D : ℚ[X]} (hD_mon : D.Monic)
    (hAD : IsCoprime A D) (hB_ne : B ≠ 0)
    (hB2 : B ^ 2 = (A + 2 * X ^ 2 * D ^ 2) * (A - 2 * X ^ 2 * D ^ 2) *
      (A - (X ^ 4 + 1) * D ^ 2)) :
    let F₁ := A + 2 * X ^ 2 * D ^ 2
    let F₂ := A - 2 * X ^ 2 * D ^ 2
    let F₃ := A - (X ^ 4 + 1) * D ^ 2
    (∃ U₁ U₂ U₃ : ℚ[X], F₁ = U₁ ^ 2 ∧ F₂ = U₂ ^ 2 ∧ F₃ = U₃ ^ 2) ∨
    (∃ U₁ U₂ U₃ : ℚ[X], F₁ = U₁ ^ 2 ∧ F₂ = -(U₂ ^ 2) ∧ F₃ = -(U₃ ^ 2)) ∨
    (∃ U₁ U₂ U₃ : ℚ[X], F₁ = C 2 * (X ^ 2 + 1) * U₁ ^ 2 ∧
      F₂ = C 2 * (X ^ 2 - 1) * U₂ ^ 2 ∧ F₃ = (X ^ 4 - 1) * U₃ ^ 2) ∨
    (∃ U₁ U₂ U₃ : ℚ[X], F₁ = C 2 * (X ^ 2 + 1) * U₁ ^ 2 ∧
      F₂ = -(C 2 * (X ^ 2 - 1) * U₂ ^ 2) ∧ F₃ = -((X ^ 4 - 1) * U₃ ^ 2)) := by
  intro F₁ F₂ F₃
  change B ^ 2 = F₁ * F₂ * F₃ at hB2
  have hF123_ne : F₁ * F₂ * F₃ ≠ 0 := by rw [← hB2]; exact pow_ne_zero 2 hB_ne
  have hF1_ne : F₁ ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hF123_ne)
  have hF2_ne : F₂ ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hF123_ne)
  have hF3_ne : F₃ ≠ 0 := right_ne_zero_of_mul hF123_ne
  have hF1D : IsCoprime F₁ D := by
    have : F₁ = A + D * (2 * X ^ 2 * D) := by dsimp [F₁]; ring
    rw [this]; exact hAD.add_mul_left_left _
  have hF2D : IsCoprime F₂ D := by
    have : F₂ = A + D * (-(2 * X ^ 2 * D)) := by dsimp [F₂]; ring
    rw [this]; exact hAD.add_mul_left_left _
  have hdiff12 : F₁ - F₂ = 4 * X ^ 2 * D ^ 2 := by dsimp [F₁, F₂]; ring
  have hdiff13 : F₁ - F₃ = (X ^ 2 + 1) ^ 2 * D ^ 2 := by dsimp [F₁, F₃]; ring
  have hdiff23 : F₂ - F₃ = (X - 1) ^ 2 * (X + 1) ^ 2 * D ^ 2 := by dsimp [F₂, F₃]; ring
  obtain ⟨V₁, d₁, hd1_eq, hd1_sf⟩ := exists_sq_mul_squarefree F₁
  obtain ⟨V₂, d₂, hd2_eq, hd2_sf⟩ := exists_sq_mul_squarefree F₂
  obtain ⟨V₃, d₃, hd3_eq, hd3_sf⟩ := exists_sq_mul_squarefree F₃
  have hd1_ne : d₁ ≠ 0 := right_ne_zero_of_mul (hd1_eq.symm ▸ hF1_ne)
  have hd2_ne : d₂ ≠ 0 := right_ne_zero_of_mul (hd2_eq.symm ▸ hF2_ne)
  have hd3_ne : d₃ ≠ 0 := right_ne_zero_of_mul (hd3_eq.symm ▸ hF3_ne)
  have hV1_ne : V₁ ≠ 0 := fun h ↦ hF1_ne (by rw [← hd1_eq, h, zero_pow two_ne_zero, zero_mul])
  have hV2_ne : V₂ ≠ 0 := fun h ↦ hF2_ne (by rw [← hd2_eq, h, zero_pow two_ne_zero, zero_mul])
  have hV3_ne : V₃ ≠ 0 := fun h ↦ hF3_ne (by rw [← hd3_eq, h, zero_pow two_ne_zero, zero_mul])
  set c₁ := d₁.leadingCoeff
  set c₂ := d₂.leadingCoeff
  set c₃ := d₃.leadingCoeff
  have hc1_ne : c₁ ≠ 0 := leadingCoeff_ne_zero.mpr hd1_ne
  have hc2_ne : c₂ ≠ 0 := leadingCoeff_ne_zero.mpr hd2_ne
  have hc3_ne : c₃ ≠ 0 := leadingCoeff_ne_zero.mpr hd3_ne
  obtain ⟨s₁, hs1_def⟩ : ∃ s₁, s₁ = C c₁⁻¹ * d₁ := ⟨_, rfl⟩
  obtain ⟨s₂, hs2_def⟩ : ∃ s₂, s₂ = C c₂⁻¹ * d₂ := ⟨_, rfl⟩
  obtain ⟨s₃, hs3_def⟩ : ∃ s₃, s₃ = C c₃⁻¹ * d₃ := ⟨_, rfl⟩
  have hs1_mon : s₁.Monic := by
    rw [hs1_def, Monic, leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ hc1_ne]
  have hs2_mon : s₂.Monic := by
    rw [hs2_def, Monic, leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ hc2_ne]
  have hs3_mon : s₃.Monic := by
    rw [hs3_def, Monic, leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ hc3_ne]
  have hs1_sf : Squarefree s₁ := fun x hx ↦
    hd1_sf x (hx.trans ⟨C c₁, by
      rw [hs1_def, mul_right_comm, ← C_mul, inv_mul_cancel₀ hc1_ne, map_one, one_mul]⟩)
  have hs2_sf : Squarefree s₂ := fun x hx ↦
    hd2_sf x (hx.trans ⟨C c₂, by
      rw [hs2_def, mul_right_comm, ← C_mul, inv_mul_cancel₀ hc2_ne, map_one, one_mul]⟩)
  have hs3_sf : Squarefree s₃ := fun x hx ↦
    hd3_sf x (hx.trans ⟨C c₃, by
      rw [hs3_def, mul_right_comm, ← C_mul, inv_mul_cancel₀ hc3_ne, map_one, one_mul]⟩)
  have hF1_s : F₁ = C c₁ * s₁ * V₁ ^ 2 := by
    rw [hs1_def, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hc1_ne, map_one, one_mul, mul_comm, hd1_eq]
  have hF2_s : F₂ = C c₂ * s₂ * V₂ ^ 2 := by
    rw [hs2_def, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hc2_ne, map_one, one_mul, mul_comm, hd2_eq]
  have hF3_s : F₃ = C c₃ * s₃ * V₃ ^ 2 := by
    rw [hs3_def, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hc3_ne, map_one, one_mul, mul_comm, hd3_eq]
  have h_common12 : ∀ p : ℚ[X], p.Monic → Irreducible p → p ∣ s₁ → p ∣ s₂ → p = X := by
    intro p hp_m hp_i hp1 hp2
    have hpF1 : p ∣ F₁ := hp1.trans ⟨C c₁ * V₁ ^ 2, by rw [hF1_s]; ring⟩
    have hpF2 : p ∣ F₂ := hp2.trans ⟨C c₂ * V₂ ^ 2, by rw [hF2_s]; ring⟩
    have hp_diff : p ∣ 4 * X ^ 2 * D ^ 2 := hdiff12 ▸ dvd_sub hpF1 hpF2
    obtain ⟨k1, hk1⟩ := hpF1
    obtain ⟨u1, v1, huv1⟩ := hF1D
    have hpD : IsCoprime p D := ⟨u1 * k1, v1, by linear_combination huv1 - u1 * hk1⟩
    have hp4X2 : p ∣ 4 * X ^ 2 := (hpD.pow_right).dvd_of_dvd_mul_right hp_diff
    obtain ⟨k4, hk4⟩ := hp4X2
    have hpX2 : p ∣ X ^ 2 := ⟨C (1 / 4 : ℚ) * k4, by
      calc X ^ 2 = C (1 / 4 : ℚ) * (C 4 * X ^ 2) := by rw [← mul_assoc, ← C_mul]; norm_num
        _ = C (1 / 4 : ℚ) * (p * k4) := by simpa [C_ofNat] using congrArg (C (1 / 4 : ℚ) * ·) hk4
        _ = p * (C (1 / 4 : ℚ) * k4) := by ring⟩
    exact monic_irreducible_eq_of_dvd_pow hp_m hp_i monic_X irreducible_X hpX2
  have h_common13 : ∀ p : ℚ[X], p.Monic → Irreducible p → p ∣ s₁ → p ∣ s₃ → p = X ^ 2 + 1 := by
    intro p hp_m hp_i hp1 hp3
    have hpF1 : p ∣ F₁ := hp1.trans ⟨C c₁ * V₁ ^ 2, by rw [hF1_s]; ring⟩
    have hpF3 : p ∣ F₃ := hp3.trans ⟨C c₃ * V₃ ^ 2, by rw [hF3_s]; ring⟩
    have hp_diff : p ∣ (X ^ 2 + 1) ^ 2 * D ^ 2 := hdiff13 ▸ dvd_sub hpF1 hpF3
    obtain ⟨k1, hk1⟩ := hpF1
    obtain ⟨u1, v1, huv1⟩ := hF1D
    have hpD : IsCoprime p D := ⟨u1 * k1, v1, by linear_combination huv1 - u1 * hk1⟩
    have hpX : p ∣ (X ^ 2 + 1) ^ 2 := (hpD.pow_right).dvd_of_dvd_mul_right hp_diff
    exact monic_irreducible_eq_of_dvd_pow hp_m hp_i (by monicity!) irreducible_X_sq_add_one_rat hpX
  have h_common23 : ∀ p : ℚ[X], p.Monic → Irreducible p → p ∣ s₂ → p ∣ s₃ →
      p = X - 1 ∨ p = X + 1 := by
    intro p hp_m hp_i hp2 hp3
    have hpF2 : p ∣ F₂ := hp2.trans ⟨C c₂ * V₂ ^ 2, by rw [hF2_s]; ring⟩
    have hpF3 : p ∣ F₃ := hp3.trans ⟨C c₃ * V₃ ^ 2, by rw [hF3_s]; ring⟩
    have hp_diff : p ∣ (X - 1) ^ 2 * (X + 1) ^ 2 * D ^ 2 := hdiff23 ▸ dvd_sub hpF2 hpF3
    obtain ⟨k2, hk2⟩ := hpF2
    obtain ⟨u2, v2, huv2⟩ := hF2D
    have hpD : IsCoprime p D := ⟨u2 * k2, v2, by linear_combination huv2 - u2 * hk2⟩
    have hpX : p ∣ (X - 1) ^ 2 * (X + 1) ^ 2 := (hpD.pow_right).dvd_of_dvd_mul_right hp_diff
    rcases hp_i.prime.dvd_or_dvd hpX with hd1 | hd2
    · exact Or.inl (monic_irreducible_eq_of_dvd_pow hp_m hp_i (monic_X_sub_C 1)
        (by simpa using irreducible_X_sub_C_rat 1) hd1)
    · exact Or.inr (monic_irreducible_eq_of_dvd_pow hp_m hp_i (monic_X_add_C 1)
        (by simpa using irreducible_X_add_C_rat 1) hd2)
  have h_not_alone : ∀ {p a b c : ℚ[X]}, Irreducible p → Squarefree a →
      s₁ * s₂ * s₃ = a * b * c → p ∣ a → ¬ p ∣ b → ¬ p ∣ c → False := by
    intro p a b c hp_i ha_sf hperm hpa hpb hpc
    obtain ⟨a', rfl⟩ := hpa
    have hpa' : ¬ p ∣ a' := fun ⟨u, hu⟩ ↦ hp_i.not_isUnit (ha_sf p ⟨u, by rw [hu]; ring⟩)
    have hnot_q : ¬ p ∣ C (c₁ * c₂ * c₃) * a' * b * c := by
      intro hd
      rcases hp_i.prime.dvd_or_dvd hd with hd1 | hdc
      · rcases hp_i.prime.dvd_or_dvd hd1 with hd2 | hdb
        · rcases hp_i.prime.dvd_or_dvd hd2 with hdC | hda'
          · exact hp_i.not_isUnit (isUnit_of_dvd_unit hdC
              (unitC (mul_ne_zero (mul_ne_zero hc1_ne hc2_ne) hc3_ne)).isUnit)
          · exact hpa' hda'
        · exact hpb hdb
      · exact hpc hdc
    have hsq_eq : (V₁ * V₂ * V₃) ^ 2 * (p * (C (c₁ * c₂ * c₃) * a' * b * c)) = B ^ 2 := by
      calc (V₁ * V₂ * V₃) ^ 2 * (p * (C (c₁ * c₂ * c₃) * a' * b * c))
          = (V₁ * V₂ * V₃) ^ 2 * C (c₁ * c₂ * c₃) * (p * a' * b * c) := by ring
        _ = (V₁ * V₂ * V₃) ^ 2 * (C c₁ * C c₂ * C c₃) * (s₁ * s₂ * s₃) := by
            rw [← hperm, C_mul, C_mul]
        _ = F₁ * F₂ * F₃ := by rw [hF1_s, hF2_s, hF3_s]; ring
        _ = B ^ 2 := hB2.symm
    exact poly_not_sq_mul_prime_eq_sq
      (mul_ne_zero (mul_ne_zero hV1_ne hV2_ne) hV3_ne) hp_i.prime hnot_q hsq_eq
  have hF1_eval_nonneg : ∀ r₀ : ℚ, 0 ≤ F₁.eval r₀ := by
    intro r₀
    have h12 : F₂.eval r₀ ≤ F₁.eval r₀ := by
      have h := congrArg (eval r₀) hdiff12
      simp only [eval_sub, eval_mul, eval_pow, eval_X, eval_ofNat] at h
      nlinarith [sq_nonneg (r₀ * D.eval r₀)]
    have h23 : F₃.eval r₀ ≤ F₂.eval r₀ := by
      have h := congrArg (eval r₀) hdiff23
      simp only [eval_sub, eval_mul, eval_pow, eval_X, eval_one, eval_add] at h
      nlinarith [sq_nonneg ((r₀ - 1) * (r₀ + 1) * D.eval r₀)]
    have hprod : 0 ≤ F₁.eval r₀ * F₂.eval r₀ * F₃.eval r₀ := by
      have h := congrArg (eval r₀) hB2
      simp only [eval_pow, eval_mul] at h
      rw [← h]; exact sq_nonneg _
    by_contra hlt_not
    have hlt : F₁.eval r₀ < 0 := not_le.mp hlt_not
    have hf2 : F₂.eval r₀ < 0 := lt_of_le_of_lt h12 hlt
    have hf3 : F₃.eval r₀ < 0 := lt_of_le_of_lt h23 hf2
    have hneg123 : F₁.eval r₀ * F₂.eval r₀ * F₃.eval r₀ < 0 :=
      mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg hlt hf2) hf3
    linarith
  have hs1_fac : ∀ p : ℚ[X], p.Monic → Irreducible p → p ∣ s₁ → p = X ∨ p = X ^ 2 + 1 := by
    intro p hp_m hp_i hp1
    by_cases hp2 : p ∣ s₂
    · exact Or.inl (h_common12 p hp_m hp_i hp1 hp2)
    · by_cases hp3 : p ∣ s₃
      · exact Or.inr (h_common13 p hp_m hp_i hp1 hp3)
      · exact False.elim (h_not_alone hp_i hs1_sf rfl hp1 hp2 hp3)
  have hs1_four := monic_squarefree_subset_pair hs1_mon hs1_sf monic_X irreducible_X
    (by monicity!) irreducible_X_sq_add_one_rat hs1_fac
  have hex_r0 : ∃ r₀ : ℚ, 0 < r₀ ∧ F₁.eval r₀ ≠ 0 ∧ F₁.eval (-r₀) ≠ 0 := by
    set P_even := F₁ * F₁.comp (-X)
    have hcomp_ne : F₁.comp (-X) ≠ 0 := fun h ↦ hF1_ne (by
      have h2 := congrArg (fun q ↦ q.comp (-X)) h
      simpa [comp_assoc] using h2)
    have hP_ne : P_even ≠ 0 := mul_ne_zero hF1_ne hcomp_ne
    set S_bad : Finset ℕ := Finset.range (P_even.natDegree + 2)
    have hex_n : ∃ n ∈ S_bad, (n : ℚ) ≠ 0 ∧ P_even.eval (n : ℚ) ≠ 0 := by
      by_contra hall
      have hsub : (S_bad.erase 0).image (Nat.cast : ℕ → ℚ) ⊆ P_even.roots.toFinset := by
        intro q hq
        rcases Finset.mem_image.mp hq with ⟨n, hn, rfl⟩
        rw [Multiset.mem_toFinset, mem_roots hP_ne]
        by_contra hne
        exact hall ⟨n, Finset.mem_of_mem_erase hn,
          Nat.cast_ne_zero.mpr (Finset.ne_of_mem_erase hn), hne⟩
      have hcard1 : ((S_bad.erase 0).image (Nat.cast : ℕ → ℚ)).card = P_even.natDegree + 1 := by
        rw [Finset.card_image_of_injective _ Nat.cast_injective,
          Finset.card_erase_of_mem (Finset.mem_range.mpr (by omega)), Finset.card_range]
        omega
      have hcard2 : P_even.roots.toFinset.card ≤ P_even.natDegree :=
        (Multiset.toFinset_card_le _).trans (card_roots' P_even)
      have hle := Finset.card_le_card hsub
      omega
    obtain ⟨n, _, hn0, hPn⟩ := hex_n
    simp only [P_even, eval_mul, eval_comp, eval_neg, eval_X] at hPn
    exact ⟨n, lt_of_le_of_ne (Nat.cast_nonneg n) hn0.symm,
      left_ne_zero_of_mul hPn, right_ne_zero_of_mul hPn⟩
  obtain ⟨r₀, hr0_pos, hF1_r0_ne, hF1_negr0_ne⟩ := hex_r0
  have hF1_r0_pos : 0 < F₁.eval r₀ := lt_of_le_of_ne (hF1_eval_nonneg r₀) hF1_r0_ne.symm
  have hF1_negr0_pos : 0 < F₁.eval (-r₀) :=
    lt_of_le_of_ne (hF1_eval_nonneg (-r₀)) hF1_negr0_ne.symm
  have hs1_two_cases : c₁ > 0 ∧ (s₁ = 1 ∨ s₁ = X ^ 2 + 1) := by
    have hev_pos := congrArg (eval r₀) hF1_s
    have hev_neg := congrArg (eval (-r₀)) hF1_s
    simp only [eval_mul, eval_C, eval_pow] at hev_pos hev_neg
    have hV1_pos_sq : 0 < V₁.eval r₀ ^ 2 := by
      by_contra h0; have : V₁.eval r₀ ^ 2 = 0 := le_antisymm (not_lt.mp h0) (sq_nonneg _)
      rw [this, mul_zero] at hev_pos; linarith
    have hV1_neg_sq : 0 < V₁.eval (-r₀) ^ 2 := by
      by_contra h0; have : V₁.eval (-r₀) ^ 2 = 0 := le_antisymm (not_lt.mp h0) (sq_nonneg _)
      rw [this, mul_zero] at hev_neg; linarith
    rcases hs1_four with rfl | rfl | rfl | rfl
    · simp only [eval_one, mul_one] at hev_pos
      exact ⟨pos_of_mul_pos_left (hev_pos ▸ hF1_r0_pos) hV1_pos_sq.le, Or.inl rfl⟩
    · simp only [eval_X] at hev_pos hev_neg
      exfalso
      have hc1_p : 0 < c₁ :=
        pos_of_mul_pos_left (show 0 < c₁ * (r₀ * V₁.eval r₀ ^ 2) by linarith)
          (mul_pos hr0_pos hV1_pos_sq).le
      have : F₁.eval (-r₀) < 0 := by
        rw [hev_neg]
        exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hc1_p (neg_neg_of_pos hr0_pos))
          hV1_neg_sq
      linarith
    · simp only [eval_add, eval_pow, eval_X, eval_one] at hev_pos
      have hr21 : 0 < r₀ ^ 2 + 1 := by positivity
      exact ⟨pos_of_mul_pos_left (show 0 < c₁ * ((r₀ ^ 2 + 1) * V₁.eval r₀ ^ 2) by linarith)
        (mul_pos hr21 hV1_pos_sq).le, Or.inr rfl⟩
    · simp only [eval_mul, eval_X, eval_add, eval_pow, eval_one] at hev_pos hev_neg
      exfalso
      have hr21 : 0 < r₀ ^ 2 + 1 := by positivity
      have hc1_p : 0 < c₁ :=
        pos_of_mul_pos_left (show 0 < c₁ * (r₀ * (r₀ ^ 2 + 1) * V₁.eval r₀ ^ 2) by linarith)
          (mul_pos (mul_pos hr0_pos hr21) hV1_pos_sq).le
      have : F₁.eval (-r₀) < 0 := by
        rw [hev_neg]
        have h1 : (-r₀) ^ 2 + 1 > 0 := by positivity
        exact mul_neg_of_neg_of_pos
          (mul_neg_of_pos_of_neg hc1_p (mul_neg_of_neg_of_pos (neg_neg_of_pos hr0_pos) h1))
          hV1_neg_sq
      linarith
  obtain ⟨_, hs1_cases⟩ := hs1_two_cases
  have hX_not_dvd_s1 : ¬ (X : ℚ[X]) ∣ s₁ := by
    rcases hs1_cases with rfl | rfl
    · intro hd; exact irreducible_X.not_isUnit (isUnit_of_dvd_one hd)
    · intro hd
      have := congrArg (eval (0 : ℚ)) (exists_eq_mul_right_of_dvd hd).choose_spec
      norm_num at this
  have hs2_fac : ∀ p : ℚ[X], p.Monic → Irreducible p → p ∣ s₂ → p = X - 1 ∨ p = X + 1 := by
    intro p hp_m hp_i hp2
    by_cases hp1 : p ∣ s₁
    · have hpX := h_common12 p hp_m hp_i hp1 hp2
      subst hpX; exact False.elim (hX_not_dvd_s1 hp1)
    · by_cases hp3 : p ∣ s₃
      · exact h_common23 p hp_m hp_i hp2 hp3
      · exact False.elim (h_not_alone hp_i hs2_sf (by ring) hp2 hp1 hp3)
  have hs2_four := monic_squarefree_subset_pair hs2_mon hs2_sf (monic_X_sub_C 1)
    (by simpa using irreducible_X_sub_C_rat 1) (monic_X_add_C 1)
    (by simpa using irreducible_X_add_C_rat 1) hs2_fac
  have hs12_cop : IsCoprime s₁ s₂ := by
    have h2c : C (1 / 2 : ℚ) + C (1 / 2 : ℚ) = 1 := by rw [← C_add]; norm_num
    have hc_m1 : IsCoprime (X ^ 2 + 1 : ℚ[X]) (X - C 1) :=
      ⟨C (1 / 2 : ℚ), -C (1 / 2 : ℚ) * (X + 1), by rw [C_1]; linear_combination h2c⟩
    have hc_p1 : IsCoprime (X ^ 2 + 1 : ℚ[X]) (X + C 1) :=
      ⟨C (1 / 2 : ℚ), -C (1 / 2 : ℚ) * (X - 1), by rw [C_1]; linear_combination h2c⟩
    rcases hs1_cases with rfl | rfl
    · exact isCoprime_one_left
    · rcases hs2_four with rfl | rfl | rfl | rfl
      · exact isCoprime_one_right
      · exact hc_m1
      · exact hc_p1
      · exact hc_m1.mul_right hc_p1
  have hs12_sf : Squarefree (s₁ * s₂) :=
    squarefree_mul_iff.mpr ⟨hs12_cop.isRelPrime, hs1_sf, hs2_sf⟩
  have hs3_eq : s₃ = s₁ * s₂ := by
    refine (monic_squarefree_eq_of_sq_mul_eq_sq (B := B) (hs1_mon.mul hs2_mon) hs12_sf hs3_mon
      hs3_sf (mul_ne_zero (mul_ne_zero hV1_ne hV2_ne) hV3_ne)
      (mul_ne_zero (mul_ne_zero hc1_ne hc2_ne) hc3_ne) ?_).symm
    rw [C_mul, C_mul, hB2, hF1_s, hF2_s, hF3_s]
    ring
  -- Parity of natDegree rules out s₂ = X - 1 and s₂ = X + 1
  have hs1_deg_even : Even s₁.natDegree := by
    rcases hs1_cases with rfl | rfl
    · simp
    · have hd : (X ^ 2 + 1 : ℚ[X]).natDegree = 2 := by compute_degree!
      rw [hd]; exact even_two
  have hF1_deg_even : Even F₁.natDegree := by
    rw [hF1_s, Polynomial.natDegree_mul (mul_ne_zero (C_ne_zero.mpr hc1_ne) hs1_mon.ne_zero)
      (pow_ne_zero 2 hV1_ne), Polynomial.natDegree_C_mul hc1_ne, Polynomial.natDegree_pow]
    exact hs1_deg_even.add (even_two_mul _)
  have hs2_two_cases : s₂ = 1 ∨ s₂ = X ^ 2 - 1 := by
    have h_not_deg1 : s₂.natDegree ≠ 1 := by
      intro hs2_d1
      have hF2_odd : Odd F₂.natDegree := by
        rw [hF2_s, Polynomial.natDegree_mul (mul_ne_zero (C_ne_zero.mpr hc2_ne) hs2_mon.ne_zero)
          (pow_ne_zero 2 hV2_ne), Polynomial.natDegree_C_mul hc2_ne, Polynomial.natDegree_pow,
          hs2_d1]
        exact ⟨V₂.natDegree, by ring⟩
      have hF3_odd : Odd F₃.natDegree := by
        rw [hF3_s, hs3_eq, Polynomial.natDegree_mul
          (mul_ne_zero (C_ne_zero.mpr hc3_ne) (hs1_mon.mul hs2_mon).ne_zero)
          (pow_ne_zero 2 hV3_ne), Polynomial.natDegree_C_mul hc3_ne,
          Polynomial.natDegree_mul hs1_mon.ne_zero hs2_mon.ne_zero, Polynomial.natDegree_pow,
          hs2_d1]
        rcases hs1_deg_even with ⟨m, hm⟩
        exact ⟨m + V₃.natDegree, by omega⟩
      have h4X2D2_ne : (4 * X ^ 2 * D ^ 2 : ℚ[X]) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 X_ne_zero))
          (pow_ne_zero 2 hD_mon.ne_zero)
      have h4X2D2_deg : (4 * X ^ 2 * D ^ 2 : ℚ[X]).natDegree = 2 + 2 * D.natDegree := by
        have h4 : (4 : ℚ[X]) = C 4 := rfl
        rw [h4, mul_assoc, Polynomial.natDegree_C_mul (by norm_num),
          Polynomial.natDegree_mul (pow_ne_zero 2 X_ne_zero) (pow_ne_zero 2 hD_mon.ne_zero),
          Polynomial.natDegree_X_pow, Polynomial.natDegree_pow]
      have hF2_eq : F₂ = F₁ + (-(4 * X ^ 2 * D ^ 2)) := by linear_combination -hdiff12
      have hF1_deg_eq : F₁.natDegree = 2 + 2 * D.natDegree := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hd : F₂.natDegree = 2 + 2 * D.natDegree := by
            rw [hF2_eq, Polynomial.natDegree_add_eq_right_of_natDegree_lt
              (by rw [Polynomial.natDegree_neg, h4X2D2_deg]; exact hlt),
              Polynomial.natDegree_neg, h4X2D2_deg]
          exact Nat.not_even_iff_odd.mpr hF2_odd ⟨1 + D.natDegree, by omega⟩
        · have hd : F₂.natDegree = F₁.natDegree := by
            rw [hF2_eq, Polynomial.natDegree_add_eq_left_of_natDegree_lt
              (by rw [Polynomial.natDegree_neg, h4X2D2_deg]; exact hgt)]
          exact Nat.not_even_iff_odd.mpr hF2_odd (hd ▸ hF1_deg_even)
      have hX21D2_mon : ((X ^ 2 + 1) ^ 2 * D ^ 2 : ℚ[X]).Monic :=
        ((by monicity! : (X ^ 2 + 1 : ℚ[X]).Monic).pow 2).mul (hD_mon.pow 2)
      have hX21D2_deg : ((X ^ 2 + 1) ^ 2 * D ^ 2 : ℚ[X]).natDegree = 4 + 2 * D.natDegree := by
        rw [Polynomial.natDegree_mul ((by monicity! : (X ^ 2 + 1 : ℚ[X]).Monic).pow 2).ne_zero
          (hD_mon.pow 2).ne_zero, Polynomial.natDegree_pow, Polynomial.natDegree_pow]
        have hd2 : (X ^ 2 + 1 : ℚ[X]).natDegree = 2 := by compute_degree!
        rw [hd2]
      have hF3_eq : F₃ = F₁ + (-((X ^ 2 + 1) ^ 2 * D ^ 2)) := by linear_combination -hdiff13
      have hF3_deg : F₃.natDegree = 4 + 2 * D.natDegree := by
        rw [hF3_eq, Polynomial.natDegree_add_eq_right_of_natDegree_lt
          (by rw [Polynomial.natDegree_neg, hX21D2_deg, hF1_deg_eq]; omega),
          Polynomial.natDegree_neg, hX21D2_deg]
      exact Nat.not_even_iff_odd.mpr hF3_odd ⟨2 + D.natDegree, by omega⟩
    rcases hs2_four with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact False.elim (h_not_deg1 (by compute_degree!))
    · exact False.elim (h_not_deg1 (by compute_degree!))
    · exact Or.inr (by rw [C_1]; ring)
  -- Leading coefficient relation c₁ * c₂ * c₃ = rc ^ 2
  have hc123_sq : ∃ rc : ℚ, rc ≠ 0 ∧ c₁ * c₂ * c₃ = rc ^ 2 := by
    set Wprod := s₁ * s₂ * V₁ * V₂ * V₃
    have hW_ne : Wprod ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hs1_mon.ne_zero hs2_mon.ne_zero)
        hV1_ne) hV2_ne) hV3_ne
    have hB2_W : B ^ 2 = C (c₁ * c₂ * c₃) * Wprod ^ 2 := by
      rw [hB2, hF1_s, hF2_s, hF3_s, hs3_eq, C_mul, C_mul]
      dsimp [Wprod]; ring
    have hlc := congrArg leadingCoeff hB2_W
    rw [leadingCoeff_pow, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_pow] at hlc
    have hW_lc : Wprod.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hW_ne
    have hB_lc : B.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hB_ne
    refine ⟨B.leadingCoeff / Wprod.leadingCoeff, div_ne_zero hB_lc hW_lc, ?_⟩
    rw [div_pow, eq_div_iff (pow_ne_zero 2 hW_lc)]
    linear_combination -hlc
  obtain ⟨rc, hrc_ne, hc123⟩ := hc123_sq
  -- Evaluation at X = 1 pins c₁ * s₁(1) = r₁ ^ 2
  have hc1_pin : ∃ r₁ : ℚ, r₁ ≠ 0 ∧ c₁ * s₁.eval 1 = r₁ ^ 2 := by
    have hf23_1 : F₂.eval 1 = F₃.eval 1 := by
      have h := congrArg (eval (1 : ℚ)) hdiff23
      simp only [eval_sub, eval_mul, eval_pow, eval_X, eval_one, eval_add] at h
      linarith
    have hf12_1 : F₁.eval 1 - F₂.eval 1 = 4 * D.eval 1 ^ 2 := by
      have h := congrArg (eval (1 : ℚ)) hdiff12; simpa using h
    by_cases hF2_1 : F₂.eval 1 = 0
    · have hdvd_F2 : (X - 1 : ℚ[X]) ∣ F₂ := by
        simpa using dvd_iff_isRoot.mpr hF2_1
      have hD1_ne : D.eval 1 ≠ 0 := by
        intro hD1
        have hdvd_D : (X - 1 : ℚ[X]) ∣ D := by simpa using dvd_iff_isRoot.mpr hD1
        exact (irreducible_X_sub_C_rat 1).not_isUnit
          (by simpa using hF2D.isUnit_of_dvd' hdvd_F2 hdvd_D)
      have hF1_1 : F₁.eval 1 = 4 * D.eval 1 ^ 2 := by linarith
      have hF1_eval_s := congrArg (eval (1 : ℚ)) hF1_s
      simp only [eval_mul, eval_C, eval_pow] at hF1_eval_s
      rw [hF1_1] at hF1_eval_s
      have hV1_1_ne : V₁.eval 1 ≠ 0 := by
        intro hv0; rw [hv0, zero_pow two_ne_zero, mul_zero] at hF1_eval_s
        exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hD1_ne) hF1_eval_s
      refine ⟨2 * D.eval 1 / V₁.eval 1, div_ne_zero (mul_ne_zero (by norm_num) hD1_ne) hV1_1_ne,
        ?_⟩
      rw [div_pow, eq_div_iff (pow_ne_zero 2 hV1_1_ne)]
      linear_combination -hF1_eval_s
    · have hs2_1 : s₂.eval 1 = 1 := by
        rcases hs2_two_cases with rfl | rfl
        · simp
        · exfalso
          have h := congrArg (eval (1 : ℚ)) hF2_s
          simp only [eval_mul, eval_C, eval_sub, eval_pow, eval_X, eval_one, one_pow, sub_self,
            mul_zero, zero_mul] at h
          exact hF2_1 h
      have h2 := congrArg (eval (1 : ℚ)) hF2_s
      have h3 := congrArg (eval (1 : ℚ)) hF3_s
      rw [hs3_eq] at h3
      simp only [eval_mul, eval_C, eval_pow, hs2_1, mul_one] at h2 h3
      have hV2_1 : V₂.eval 1 ≠ 0 := fun hv ↦ hF2_1 (by rw [h2, hv]; ring)
      have hV3_1 : V₃.eval 1 ≠ 0 := fun hv ↦ hF2_1 (by rw [hf23_1, h3, hv]; ring)
      refine ⟨rc * V₂.eval 1 / (c₃ * V₃.eval 1),
        div_ne_zero (mul_ne_zero hrc_ne hV2_1) (mul_ne_zero hc3_ne hV3_1), ?_⟩
      have heq23 : c₂ * V₂.eval 1 ^ 2 = c₃ * s₁.eval 1 * V₃.eval 1 ^ 2 := by linarith
      rw [div_pow, eq_div_iff (pow_ne_zero 2 (mul_ne_zero hc3_ne hV3_1))]
      linear_combination V₂.eval 1 ^ 2 * hc123 - c₁ * c₃ * heq23
  obtain ⟨r₁, hr1_ne, hc1_s1⟩ := hc1_pin
  -- Evaluation at X = 0 pins c₃ = ± r₃ ^ 2
  have hc3_pin : ∃ r₃ : ℚ, r₃ ≠ 0 ∧ (c₃ = r₃ ^ 2 ∨ c₃ = -(r₃ ^ 2)) := by
    have hs1_0 : s₁.eval 0 = 1 := by rcases hs1_cases with rfl | rfl <;> norm_num
    have hs2_0_pm : s₂.eval 0 = 1 ∨ s₂.eval 0 = -1 := by
      rcases hs2_two_cases with rfl | rfl
      · exact Or.inl (by norm_num)
      · exact Or.inr (by norm_num)
    have hf12_0 : F₁.eval 0 = F₂.eval 0 := by
      have h := congrArg (eval (0 : ℚ)) hdiff12
      simp only [eval_sub, eval_mul, eval_pow, eval_X, eval_ofNat] at h
      linarith
    have hf13_0 : F₁.eval 0 - F₃.eval 0 = D.eval 0 ^ 2 := by
      have h := congrArg (eval (0 : ℚ)) hdiff13; simpa using h
    by_cases hF1_0 : F₁.eval 0 = 0
    · have hdvd_F1 : (X : ℚ[X]) ∣ F₁ := by simpa using dvd_iff_isRoot.mpr hF1_0
      have hD0_ne : D.eval 0 ≠ 0 := by
        intro hD0
        have hdvd_D : (X : ℚ[X]) ∣ D := by simpa using dvd_iff_isRoot.mpr hD0
        exact irreducible_X.not_isUnit (hF1D.isUnit_of_dvd' hdvd_F1 hdvd_D)
      have h3 := congrArg (eval (0 : ℚ)) hF3_s
      rw [hs3_eq] at h3
      simp only [eval_mul, eval_C, eval_pow, hs1_0, one_mul] at h3
      have hF3_0 : F₃.eval 0 = -(D.eval 0 ^ 2) := by linarith
      rw [hF3_0] at h3
      have hV3_0 : V₃.eval 0 ≠ 0 := fun hv ↦ by
        rw [hv, zero_pow two_ne_zero, mul_zero] at h3
        exact pow_ne_zero 2 hD0_ne (by linarith)
      refine ⟨D.eval 0 / V₃.eval 0, div_ne_zero hD0_ne hV3_0, ?_⟩
      rcases hs2_0_pm with hs0 | hs0
      · rw [hs0, mul_one] at h3
        exact Or.inr (by
          rw [div_pow, ← neg_div, eq_div_iff (pow_ne_zero 2 hV3_0)]
          linear_combination -h3)
      · rw [hs0] at h3
        exact Or.inl (by
          rw [div_pow, eq_div_iff (pow_ne_zero 2 hV3_0)]
          linear_combination h3)
    · have h1 := congrArg (eval (0 : ℚ)) hF1_s
      have h2 := congrArg (eval (0 : ℚ)) hF2_s
      simp only [eval_mul, eval_C, eval_pow, hs1_0, mul_one] at h1 h2
      have hV1_0 : V₁.eval 0 ≠ 0 := fun hv ↦ hF1_0 (by rw [h1, hv]; ring)
      have hV2_0 : V₂.eval 0 ≠ 0 := fun hv ↦ hF1_0 (by rw [hf12_0, h2, hv]; ring)
      have heq12 : c₁ * V₁.eval 0 ^ 2 = c₂ * s₂.eval 0 * V₂.eval 0 ^ 2 := by linarith
      refine ⟨rc * V₁.eval 0 / (c₂ * V₂.eval 0),
        div_ne_zero (mul_ne_zero hrc_ne hV1_0) (mul_ne_zero hc2_ne hV2_0), ?_⟩
      rcases hs2_0_pm with hs0 | hs0
      · rw [hs0, mul_one] at heq12
        exact Or.inl (by
          rw [div_pow, eq_div_iff (pow_ne_zero 2 (mul_ne_zero hc2_ne hV2_0))]
          linear_combination V₁.eval 0 ^ 2 * hc123 - c₂ * c₃ * heq12)
      · rw [hs0] at heq12
        exact Or.inr (by
          rw [div_pow, ← neg_div, eq_div_iff (pow_ne_zero 2 (mul_ne_zero hc2_ne hV2_0))]
          linear_combination -V₁.eval 0 ^ 2 * hc123 + c₂ * c₃ * heq12)
  obtain ⟨r₃, hr3_ne, hc3_pm⟩ := hc3_pin
  -- Split on the 4 combinations of (s₁, s₂)
  rcases hs1_cases with rfl | rfl <;> rcases hs2_two_cases with rfl | rfl
  · -- (s₁ = 1, s₂ = 1): Classes 1 and 2
    simp only [eval_one, mul_one] at hc1_s1
    rcases hc3_pm with hc3_pos | hc3_neg
    · have hc2_eq : c₂ = (rc / (r₁ * r₃)) ^ 2 := by
        have hrr : r₁ * r₃ ≠ 0 := mul_ne_zero hr1_ne hr3_ne
        rw [div_pow, eq_div_iff (pow_ne_zero 2 hrr)]
        linear_combination hc123 - c₂ * c₃ * hc1_s1 - r₁ ^ 2 * c₂ * hc3_pos
      refine Or.inl ⟨C r₁ * V₁, C (rc / (r₁ * r₃)) * V₂, C r₃ * V₃, ?_, ?_, ?_⟩
      · rw [hF1_s, hc1_s1, C_pow]; ring
      · rw [hF2_s, hc2_eq, C_pow]; ring
      · rw [hF3_s, hs3_eq, hc3_pos, C_pow]; ring
    · have hc2_eq : c₂ = -((rc / (r₁ * r₃)) ^ 2) := by
        have hrr : r₁ * r₃ ≠ 0 := mul_ne_zero hr1_ne hr3_ne
        rw [div_pow, ← neg_div, eq_div_iff (pow_ne_zero 2 hrr)]
        linear_combination -hc123 + c₂ * c₃ * hc1_s1 + r₁ ^ 2 * c₂ * hc3_neg
      refine Or.inr (Or.inl ⟨C r₁ * V₁, C (rc / (r₁ * r₃)) * V₂, C r₃ * V₃, ?_, ?_, ?_⟩)
      · rw [hF1_s, hc1_s1, C_pow]; ring
      · rw [hF2_s, hc2_eq, map_neg, C_pow]; ring
      · rw [hF3_s, hs3_eq, hc3_neg, map_neg, C_pow]; ring
  · -- (s₁ = 1, s₂ = X^2 - 1): Impossible at X = i (GaussRat)
    exfalso
    simp only [eval_one, mul_one] at hc1_s1
    obtain ⟨ε, hε_cases⟩ : ∃ ε : ℚ, ε = 1 ∧ c₃ = r₃ ^ 2 ∨ ε = -1 ∧ c₃ = -(r₃ ^ 2) := by
      rcases hc3_pm with h | h
      · exact ⟨1, Or.inl ⟨rfl, h⟩⟩
      · exact ⟨-1, Or.inr ⟨rfl, h⟩⟩
    have hc3_ε : c₃ = ε * r₃ ^ 2 := by
      rcases hε_cases with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> linarith
    have hc2_ε : c₂ = ε * (rc / (r₁ * r₃)) ^ 2 := by
      have hrr : r₁ * r₃ ≠ 0 := mul_ne_zero hr1_ne hr3_ne
      rcases hε_cases with ⟨hε, hc3_p⟩ | ⟨hε, hc3_n⟩
      · rw [hε, one_mul, div_pow, eq_div_iff (pow_ne_zero 2 hrr)]
        linear_combination hc123 - c₂ * c₃ * hc1_s1 - r₁ ^ 2 * c₂ * hc3_p
      · rw [hε, neg_one_mul, div_pow, ← neg_div, eq_div_iff (pow_ne_zero 2 hrr)]
        linear_combination -hc123 + c₂ * c₃ * hc1_s1 + r₁ ^ 2 * c₂ * hc3_n
    have h2ε : -2 * ε = 2 ∨ -2 * ε = -2 := by
      rcases hε_cases with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> norm_num
    set ω : GaussRat := QuadraticAlgebra.omega
    have hω2 : ω ^ 2 = -1 := gaussRat_omega_sq
    have haev13 : aeval ω F₁ = aeval ω F₃ := by
      have h := congrArg (aeval ω) hdiff13
      simp only [map_sub, map_mul, map_pow, map_add, aeval_X, map_one, hω2] at h
      exact sub_eq_zero.mp (by simpa using h)
    have haev1 : aeval ω F₁ = (algebraMap ℚ GaussRat r₁ * aeval ω V₁) ^ 2 := by
      rw [hF1_s, hc1_s1]; simp only [map_mul, map_one, map_pow, aeval_C]; ring
    have haev3 : aeval ω F₃ =
        algebraMap ℚ GaussRat (-2 * ε) * (algebraMap ℚ GaussRat r₃ * aeval ω V₃) ^ 2 := by
      rw [hF3_s, hs3_eq, hc3_ε]
      simp only [map_mul, map_sub, map_pow, map_one, aeval_C, aeval_X, hω2, map_neg, map_ofNat]
      ring
    by_cases hV3_ω : aeval ω V₃ = 0
    · have hF1_ω : aeval ω F₁ = 0 := by rw [haev13, haev3, hV3_ω]; simp
      have hdvd_F1 := dvd_X_sq_add_one_of_aeval_omega_eq_zero hF1_ω
      have hD_ω : aeval ω D ≠ 0 := fun hD0 ↦
        irreducible_X_sq_add_one_rat.not_isUnit
          (hF1D.isUnit_of_dvd' hdvd_F1 (dvd_X_sq_add_one_of_aeval_omega_eq_zero hD0))
      have haev12 := congrArg (aeval ω) hdiff12
      rw [map_sub, hF1_ω, zero_sub] at haev12
      simp only [map_mul, map_pow, map_ofNat, aeval_X, hω2] at haev12
      have hF2_ω : aeval ω F₂ = 4 * (aeval ω D) ^ 2 := by linear_combination -haev12
      have haev2 : aeval ω F₂ = algebraMap ℚ GaussRat (-2 * ε) *
          (algebraMap ℚ GaussRat (rc / (r₁ * r₃)) * aeval ω V₂) ^ 2 := by
        rw [hF2_s, hc2_ε]
        simp only [map_mul, map_sub, map_pow, map_one, aeval_C, aeval_X, hω2, map_neg, map_ofNat]
        ring
      exact gaussRat_not_pm_two_mul_sq_eq_four_sq h2ε hD_ω (haev2.symm.trans hF2_ω)
    · have hr3_ω : algebraMap ℚ GaussRat r₃ * aeval ω V₃ ≠ 0 := by
        intro h0
        have hr3_inv :
            algebraMap ℚ GaussRat r₃⁻¹ * (algebraMap ℚ GaussRat r₃ * aeval ω V₃) = 0 := by
          rw [h0, mul_zero]
        rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hr3_ne, map_one, one_mul] at hr3_inv
        exact hV3_ω hr3_inv
      have hV1_ω : algebraMap ℚ GaussRat (r₁ / 2) * aeval ω V₁ ≠ 0 := by
        intro h0
        have h20 : (2 * (algebraMap ℚ GaussRat (r₁ / 2) * aeval ω V₁)) ^ 2 = 0 := by
          rw [h0]; simp
        have hsame : 2 * (algebraMap ℚ GaussRat (r₁ / 2) * aeval ω V₁) =
            algebraMap ℚ GaussRat r₁ * aeval ω V₁ := by
          have h2g : (2 : GaussRat) = algebraMap ℚ GaussRat 2 := rfl
          rw [h2g, ← mul_assoc, ← map_mul, show (2 : ℚ) * (r₁ / 2) = r₁ by ring]
        rw [hsame, ← haev1, haev13, haev3] at h20
        have hn := gaussRat_re_sq_add_im_sq_pos hr3_ω
        set z := algebraMap ℚ GaussRat r₃ * aeval ω V₃
        have hsq0 : z ^ 2 = 0 := by
          rcases h2ε with h2p | h2n
          · rw [h2p] at h20
            ext
            · have := congrArg QuadraticAlgebra.re h20; simpa using this
            · have := congrArg QuadraticAlgebra.im h20; simpa using this
          · rw [h2n] at h20
            ext
            · have h : -2 * (z ^ 2).re = 0 := by
                simpa [QuadraticAlgebra.re_mul] using congrArg QuadraticAlgebra.re h20
              change _ = (0 : ℚ)
              linarith
            · have h : -2 * (z ^ 2).im = 0 := by
                simpa [QuadraticAlgebra.im_mul] using congrArg QuadraticAlgebra.im h20
              change _ = (0 : ℚ)
              linarith
        have hz_re : z.re ^ 2 - z.im ^ 2 = 0 := by
          have h : z.re * z.re + -(z.im * z.im) = 0 := by
            simpa [sq] using congrArg QuadraticAlgebra.re hsq0
          linarith
        have hz_im : 2 * z.re * z.im = 0 := by
          have h : z.re * z.im + z.im * z.re = 0 := by
            simpa [sq] using congrArg QuadraticAlgebra.im hsq0
          linarith
        rcases mul_eq_zero.mp (show z.re * z.im = 0 by linarith) with hzr | hzi
        · rw [hzr] at hz_re hn; nlinarith [sq_nonneg z.im]
        · rw [hzi] at hz_re hn; nlinarith [sq_nonneg z.re]
      have heq_4 : algebraMap ℚ GaussRat (-2 * ε) *
          (algebraMap ℚ GaussRat r₃ * aeval ω V₃) ^ 2 =
          4 * (algebraMap ℚ GaussRat (r₁ / 2) * aeval ω V₁) ^ 2 := by
        rw [← haev3, ← haev13, haev1]
        have h4g : (4 : GaussRat) = (algebraMap ℚ GaussRat 2) ^ 2 := by
          rw [← map_pow]; norm_num; rfl
        rw [h4g, ← mul_pow, ← mul_assoc, ← map_mul]
        congr 2; ring
      exact gaussRat_not_pm_two_mul_sq_eq_four_sq h2ε hV1_ω heq_4
  · -- (s₁ = X^2 + 1, s₂ = 1): Impossible at X = i (GaussRat)
    exfalso
    have hs1_eval1 : (X ^ 2 + 1 : ℚ[X]).eval 1 = 2 := by norm_num
    rw [hs1_eval1] at hc1_s1
    have hc1_eq : c₁ = 2 * (r₁ / 2) ^ 2 := by linear_combination hc1_s1 / 2
    obtain ⟨ε, hε_cases⟩ : ∃ ε : ℚ, ε = 1 ∧ c₃ = r₃ ^ 2 ∨ ε = -1 ∧ c₃ = -(r₃ ^ 2) := by
      rcases hc3_pm with h | h
      · exact ⟨1, Or.inl ⟨rfl, h⟩⟩
      · exact ⟨-1, Or.inr ⟨rfl, h⟩⟩
    have hc2_ε : c₂ = (2 * ε) * (rc / (r₁ * r₃)) ^ 2 := by
      have hrr : r₁ * r₃ ≠ 0 := mul_ne_zero hr1_ne hr3_ne
      rcases hε_cases with ⟨hε, hc3_p⟩ | ⟨hε, hc3_n⟩
      · rw [hε, mul_one, div_pow, mul_div_assoc', eq_div_iff (pow_ne_zero 2 hrr)]
        linear_combination 2 * hc123 - c₂ * c₃ * hc1_s1 - r₁ ^ 2 * c₂ * hc3_p
      · rw [hε, mul_neg_one, div_pow, neg_mul, mul_div_assoc', ← neg_div,
          eq_div_iff (pow_ne_zero 2 hrr)]
        linear_combination -2 * hc123 + c₂ * c₃ * hc1_s1 + r₁ ^ 2 * c₂ * hc3_n
    have h2ε : 2 * ε = 2 ∨ 2 * ε = -2 := by
      rcases hε_cases with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> norm_num
    set ω : GaussRat := QuadraticAlgebra.omega
    have hω2 : ω ^ 2 = -1 := gaussRat_omega_sq
    have hF1_ω : aeval ω F₁ = 0 := by
      rw [hF1_s]; simp [hω2]
    have hdvd_F1 : (X ^ 2 + 1 : ℚ[X]) ∣ F₁ := ⟨C c₁ * V₁ ^ 2, by rw [hF1_s]; ring⟩
    have hD_ω : aeval ω D ≠ 0 := fun hD0 ↦
      irreducible_X_sq_add_one_rat.not_isUnit
        (hF1D.isUnit_of_dvd' hdvd_F1 (dvd_X_sq_add_one_of_aeval_omega_eq_zero hD0))
    have haev12 := congrArg (aeval ω) hdiff12
    rw [map_sub, hF1_ω, zero_sub] at haev12
    simp only [map_mul, map_pow, map_ofNat, aeval_X, hω2] at haev12
    have hF2_ω : aeval ω F₂ = 4 * (aeval ω D) ^ 2 := by linear_combination -haev12
    have haev2 : aeval ω F₂ = algebraMap ℚ GaussRat (2 * ε) *
        (algebraMap ℚ GaussRat (rc / (r₁ * r₃)) * aeval ω V₂) ^ 2 := by
      rw [hF2_s, hc2_ε]
      simp only [map_mul, map_one, map_pow, aeval_C]
      ring
    exact gaussRat_not_pm_two_mul_sq_eq_four_sq h2ε hD_ω (haev2.symm.trans hF2_ω)
  · -- (s₁ = X^2 + 1, s₂ = X^2 - 1): Classes 3 and 4
    have hs1_eval1 : (X ^ 2 + 1 : ℚ[X]).eval 1 = 2 := by norm_num
    rw [hs1_eval1] at hc1_s1
    have hc1_eq : c₁ = 2 * (r₁ / 2) ^ 2 := by linear_combination hc1_s1 / 2
    rcases hc3_pm with hc3_pos | hc3_neg
    · have hc2_eq : c₂ = 2 * (rc / (r₁ * r₃)) ^ 2 := by
        have hrr : r₁ * r₃ ≠ 0 := mul_ne_zero hr1_ne hr3_ne
        rw [div_pow, mul_div_assoc', eq_div_iff (pow_ne_zero 2 hrr)]
        linear_combination 2 * hc123 - c₂ * c₃ * hc1_s1 - r₁ ^ 2 * c₂ * hc3_pos
      refine Or.inr (Or.inr (Or.inl ⟨C (r₁ / 2) * V₁, C (rc / (r₁ * r₃)) * V₂, C r₃ * V₃,
        ?_, ?_, ?_⟩))
      · rw [hF1_s, hc1_eq, C_mul, C_pow]; ring
      · rw [hF2_s, hc2_eq, C_mul, C_pow]; ring
      · rw [hF3_s, hs3_eq, hc3_pos, C_pow]; ring
    · have hc2_eq : c₂ = -(2 * (rc / (r₁ * r₃)) ^ 2) := by
        have hrr : r₁ * r₃ ≠ 0 := mul_ne_zero hr1_ne hr3_ne
        rw [div_pow, mul_div_assoc', ← neg_div, eq_div_iff (pow_ne_zero 2 hrr)]
        linear_combination -2 * hc123 + c₂ * c₃ * hc1_s1 + r₁ ^ 2 * c₂ * hc3_neg
      refine Or.inr (Or.inr (Or.inr ⟨C (r₁ / 2) * V₁, C (rc / (r₁ * r₃)) * V₂, C r₃ * V₃,
        ?_, ?_, ?_⟩))
      · rw [hF1_s, hc1_eq, C_mul, C_pow]; ring
      · rw [hF2_s, hc2_eq, map_neg, C_mul, C_pow]; ring
      · rw [hF3_s, hs3_eq, hc3_neg, map_neg, C_pow]; ring

end Papers.arxiv_2604_17018

end
