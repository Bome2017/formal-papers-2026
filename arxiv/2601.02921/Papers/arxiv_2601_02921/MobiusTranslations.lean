module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pawan Singh Mehta, Biswajyoti Saha,
   "Ramaswami Type translation formulae for the polylogarithm functions", arXiv:2601.02921,
   https://arxiv.org/abs/2601.02921, DOI: https://doi.org/10.1007/s11139-026-01436-z. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_02921.Defs
public import Papers.arxiv_2601_02921.LerchSeries
public import Papers.arxiv_2601_02921.TangentNumbers
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues

/-!
# Möbius Translation Formulae and Analytic Continuation for Polylogarithms

This module formalizes the Möbius-inverted and half-range translation formulae for
$\mathrm{Li}_z(s)$ at primitive roots of unity $z$, their classical $\zeta(s)$ specializations,
and the global analytic continuation of the Apostol-type Möbius translation formula to all
$s \in \mathbb{C}$ under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2601_02921.sum_coprime_pow_mul_lerchPhi`: Möbius-Lerch sum identity.
- `Papers.arxiv_2601_02921.hasSum_polylog_mobius_translation_alt`,
  `polylog_mobius_translation_alt`, `hasSum_polylog_mobius_translation`,
  `polylog_mobius_translation`, `hasSum_polylog_mobius_translation_sub`,
  `polylog_mobius_translation_sub`, `hasSum_riemannZeta_three_mobius_translation`,
  `riemannZeta_three_mobius_translation`: Möbius translation formulae on $\mathrm{Re}(s) > 1$
  and the $z = 1, k = 3$ specialization.
- `Papers.arxiv_2601_02921.hasSum_polylog_apostol_mobius_translation`,
  `polylog_apostol_mobius_translation`, `hasSum_riemannZeta_apostol_translation`,
  `riemannZeta_apostol_translation`, `hasSum_riemannZeta_three_eq`, `riemannZeta_three_eq`,
  `hasSum_riemannZeta_six_eq`, `riemannZeta_six_eq`: half-range coprime translation formula
  ($k > 2$), Apostol's $\zeta(s)$ formula, and Ramaswami's $k = 3$ and $k = 6$ formulae.
- `Papers.arxiv_2601_02921.riemannZeta_six_literal_at_two_ne`,
  `riemannZeta_six_literal_eq_false`: $s = 2$ counterexample disproving the literal printed
  $k = 6$ identity.
- `Papers.arxiv_2601_02921.summable_polylogMeromorphic_apostol_mobius_translation`,
  `hasSum_polylogMeromorphic_apostol_mobius_translation_all`,
  `polylogMeromorphic_apostol_mobius_translation_all`,
  `hasSum_polylogMeromorphic_neg_one_five_all`, `polylogMeromorphic_neg_one_five_all`: entire
  analytic continuation of the half-range coprime formula ($q \ge 2$) and its $z = -1, k = 5$
  specialization.
- `Papers.arxiv_2601_02921.hasSum_polylog_half_range_translation`,
  `polylog_half_range_translation`: unfiltered half-range translation formula ($k \ge 2$).

## Source correspondence

- `Ramaswami-type-submission.tex` (`arXiv:2601.02921`):
  - Classical $\zeta(s)$ identities (`\eqref{Ramaswami-3}`, `\eqref{Ramaswami-6}`,
    `\eqref{TA-formula}`, lines 105–110, 125–131): `riemannZeta_three_eq`,
    `riemannZeta_six_eq`, `riemannZeta_apostol_translation`, `riemannZeta_six_literal_eq_false`.
  - Möbius-Lerch identity (`\eqref{mobius-sum-2}`, lines 478–488): `sum_coprime_pow_mul_lerchPhi`.
  - Möbius translations (, `\eqref{trans-mobius-alter}`,
    `\eqref{trans-mobius}`, `\eqref{trans-mobius-sub}`, lines 247–267, 471–501):
    `polylog_mobius_translation_alt`, `polylog_mobius_translation`,
    `polylog_mobius_translation_sub`, `riemannZeta_three_mobius_translation`.
  - Apostol-type half-range formula (, `\eqref{TA-type-1}`, lines 272–282,
    504–534): `polylog_apostol_mobius_translation`.
  - Unfiltered half-range formula (, `\eqref{req-sum-2}`,
    lines 536–568): `polylog_half_range_translation`.
  - Analytic continuation to $\mathbb{C}$ and $z = -1, k = 5$ (lines 587, 753–756):
    `polylogMeromorphic_apostol_mobius_translation_all`, `polylogMeromorphic_neg_one_five_all`.

## Formalization Notes

In `Ramaswami-type-submission.tex` (`arXiv:2601.02921`),
`\eqref{Ramaswami-6}` at line 109 prints $1 - 2^{1-s} - 3^{1-s} - 6^{1-s}$ instead of
$1 - 2^{-s} - 3^{-s} - 6^{-s}$. The literal printed formula is falsified at $s = 2$, where the
left-hand side vanishes while the right-hand side equals $\frac{11}{18}\zeta(2) \ne 0$. See
`riemannZeta_six_literal_at_two_ne`, `riemannZeta_six_literal_eq_false`, `riemannZeta_six_eq`, and
`README.md#formalization-notes`.
-/

public section

open Filter Finset
open scoped BigOperators Nat Topology

namespace Papers.arxiv_2601_02921

/-! ### Auxiliary Root-of-Unity and Möbius Helpers -/

private lemma norm_eq_one_of_isPrimitiveRoot {z : ℂ} {q : ℕ} (hq : 1 ≤ q)
    (hz : IsPrimitiveRoot z q) : ‖z‖ = 1 :=
  (pow_eq_one_iff_of_nonneg (norm_nonneg z) (Nat.one_le_iff_ne_zero.mp hq)).mp
    (by rw [← norm_pow, hz.pow_eq_one, norm_one])

private lemma pow_eq_self_of_isPrimitiveRoot {z : ℂ} {q b k : ℕ} (hz : IsPrimitiveRoot z q)
    (hk : k = b * q + 1) : z ^ k = z := by
  rw [hk, pow_add, pow_one, mul_comm b q, pow_mul, hz.pow_eq_one, one_pow, one_mul]

private lemma inv_pow_mul_eq_pow_sub {z : ℂ} {q b k h : ℕ} (hq : 1 ≤ q)
    (hz : IsPrimitiveRoot z q) (hk : k = b * q + 1) (hh : h ≤ k) :
    z⁻¹ ^ h * z = z ^ (k - h) := by
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by rw [norm_eq_one_of_isPrimitiveRoot hq hz]; norm_num)
  have hadd : z ^ (k - h) * z ^ h = z := by
    rw [← pow_add, Nat.sub_add_cancel hh, pow_eq_self_of_isPrimitiveRoot hz hk]
  calc
    z⁻¹ ^ h * z = (z ^ h)⁻¹ * (z ^ (k - h) * z ^ h) := by rw [inv_pow, hadd]
    _ = z ^ (k - h) := by rw [mul_left_comm, inv_mul_cancel₀ (pow_ne_zero h hz0), mul_one]

private lemma coprime_of_eq_mul_add_one {q b k : ℕ} (hk : k = b * q + 1) : Nat.Coprime k q := by
  refine Nat.coprime_of_dvd fun p hp hpk hpq ↦ ?_
  rw [hk] at hpk
  exact hp.not_dvd_one ((Nat.dvd_add_right (dvd_mul_of_dvd_right hpq b)).mp hpk)

private lemma coprime_sub_of_le {h k : ℕ} (hh : h ≤ k) (hc : h.Coprime k) :
    (k - h).Coprime k := by
  rw [← Nat.coprime_sub_self_right (Nat.sub_le k h), Nat.sub_sub_self hh]
  exact (Nat.coprime_sub_self_left hh).mpr hc.symm

private lemma isPrimitiveRoot_pow_of_dvd {z : ℂ} {q b k d : ℕ} (hz : IsPrimitiveRoot z q)
    (hk : k = b * q + 1) (hd : d ∣ k) : IsPrimitiveRoot (z ^ d) q :=
  hz.pow_of_coprime d ((coprime_of_eq_mul_add_one hk).coprime_dvd_left hd)

private lemma hasSum_polylog_of_re_gt_one {s w : ℂ} (hs : 1 < s.re) (hw : ‖w‖ ≤ 1) :
    HasSum (fun n : ℕ ↦ w ^ (n + 1) / ((n + 1 : ℂ) ^ s)) (Complex.polylog s w) := by
  have hsum := (hasSum_lerchPhi hs zero_lt_one hw).mul_left w
  rw [mul_lerchPhi_one] at hsum
  exact hsum.congr_fun fun n ↦ by
    rw [show (((n : ℝ) + 1 : ℝ) : ℂ) = (n + 1 : ℂ) by push_cast; rfl, pow_succ', mul_div_assoc']

private lemma sum_Icc_one_eq_sum_range {M : Type*} [AddCommMonoid M] (r : ℕ) (f : ℕ → M) :
    ∑ m ∈ Finset.Icc 1 r, f m = ∑ m ∈ Finset.range r, f (m + 1) :=
  Finset.sum_bij (fun m _ ↦ m - 1)
    (fun m hm ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hm; omega))
    (fun m₁ hm₁ m₂ hm₂ h ↦ by rw [Finset.mem_Icc] at hm₁ hm₂; omega)
    (fun m hm ↦ ⟨m + 1, Finset.mem_Icc.mpr ⟨by omega, Finset.mem_range.mp hm⟩, by omega⟩)
    (fun m hm ↦ by rw [Finset.mem_Icc] at hm; rw [Nat.sub_add_cancel hm.1])

private lemma sum_moebius_divisors_eq {n : ℕ} (hn : 0 < n) :
    (∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℂ)) = if n = 1 then 1 else 0 := by
  have hmul := congrArg (fun f : ArithmeticFunction ℤ ↦ f n)
    ArithmeticFunction.moebius_mul_coe_zeta
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal
    (fun d m ↦ ArithmeticFunction.moebius d *
      (ArithmeticFunction.zeta : ArithmeticFunction ℤ) m)] at hmul
  have hdiv : (∑ d ∈ n.divisors, ArithmeticFunction.moebius d *
      (ArithmeticFunction.zeta : ArithmeticFunction ℤ) (n / d)) =
      ∑ d ∈ n.divisors, ArithmeticFunction.moebius d :=
    Finset.sum_congr rfl fun d hd ↦ by
      have hdiv_pos : 0 < n / d :=
        Nat.div_pos (Nat.le_of_dvd hn (Nat.dvd_of_mem_divisors hd)) (Nat.pos_of_mem_divisors hd)
      simp [hdiv_pos.ne']
  rw [hdiv, ArithmeticFunction.one_apply] at hmul
  exact_mod_cast hmul

private lemma sum_filter_coprime_eq_sum_divisors {M : Type*} [AddCommMonoid M] [Module ℂ M]
    (k : ℕ) (hk : 1 ≤ k) (f : ℕ → M) :
    (∑ h ∈ (Finset.Icc 1 k).filter (fun h ↦ Nat.Coprime h k), f h) =
      ∑ d ∈ k.divisors, (ArithmeticFunction.moebius d : ℂ) •
        ∑ m ∈ Finset.Icc 1 (k / d), f (m * d) := by
  have h1 : (∑ h ∈ (Finset.Icc 1 k).filter (fun h ↦ Nat.Coprime h k), f h) =
      ∑ h ∈ Finset.Icc 1 k, ∑ d ∈ k.divisors,
        (if d ∣ h then (ArithmeticFunction.moebius d : ℂ) else 0) • f h := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun h hh ↦ ?_
    have hh_pos : 0 < h := (Finset.mem_Icc.mp hh).1
    have hsub : (Nat.gcd h k).divisors = k.divisors.filter (fun d ↦ d ∣ h) := by
      ext d; simp only [Nat.mem_divisors, Finset.mem_filter, Nat.dvd_gcd_iff]
      exact ⟨fun ⟨⟨hdh, hdk⟩, _⟩ ↦ ⟨⟨hdk, by omega⟩, hdh⟩,
        fun ⟨⟨hdk, _⟩, hdh⟩ ↦ ⟨⟨hdh, hdk⟩, (Nat.gcd_pos_of_pos_left k hh_pos).ne'⟩⟩
    have hm := sum_moebius_divisors_eq (Nat.gcd_pos_of_pos_left k hh_pos)
    rw [hsub, Finset.sum_filter] at hm
    have hlhs : (if h.Coprime k then f h else 0) =
        (if h.gcd k = 1 then (1 : ℂ) else 0) • f h := by
      by_cases hcop : h.Coprime k <;> simp [hcop]
    rw [hlhs, ← hm, Finset.sum_smul]
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hdk : d ∣ k := Nat.dvd_of_mem_divisors hd
  have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
  have hswap : (∑ h ∈ Finset.Icc 1 k,
      (if d ∣ h then (ArithmeticFunction.moebius d : ℂ) else 0) • f h) =
      (ArithmeticFunction.moebius d : ℂ) •
        ∑ h ∈ (Finset.Icc 1 k).filter (fun h ↦ d ∣ h), f h := by
    rw [Finset.sum_filter, Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
  rw [hswap]
  congr 1
  refine (Finset.sum_bij (fun m _ ↦ m * d)
    (fun m hm ↦ by
      rw [Finset.mem_Icc] at hm
      simp only [Finset.mem_filter, Finset.mem_Icc, dvd_mul_left, and_true]
      exact ⟨Nat.mul_pos hm.1 hd_pos,
        (Nat.mul_le_mul_right d hm.2).trans_eq (Nat.div_mul_cancel hdk)⟩)
    (fun _ _ _ _ h ↦ Nat.eq_of_mul_eq_mul_right hd_pos h)
    (fun h hh ↦ by
      simp only [Finset.mem_filter, Finset.mem_Icc] at hh
      rcases hh.2 with ⟨m, rfl⟩
      exact ⟨m, Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero fun hm0 ↦ by simp [hm0] at hh,
        (Nat.le_div_iff_mul_le hd_pos).mpr (by simpa [mul_comm] using hh.1.2)⟩, by ring⟩)
    (fun _ _ ↦ rfl)).symm

/-! ### Möbius-Lerch Identity -/

private lemma sum_Icc_mul_lerchPhi_eq_polylog {s z : ℂ} {q b k d : ℕ} (hs : 1 < s.re)
    (hq : 1 ≤ q) (hz : IsPrimitiveRoot z q) (hk : k = b * q + 1) (hd : d ∈ k.divisors) :
    (∑ m ∈ Finset.Icc 1 (k / d),
        z ^ (m * d) * lerchPhi s (((m * d : ℕ) : ℝ) / (k : ℝ)) z) =
      ((k : ℂ) ^ s / (d : ℂ) ^ s) * Complex.polylog s (z ^ d) := by
  have hk_pos : 0 < k := by omega
  have hd_dvd : d ∣ k := Nat.dvd_of_mem_divisors hd
  have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
  set r : ℕ := k / d
  have hdr : d * r = k := Nat.mul_div_cancel' hd_dvd
  have hr_pos : 0 < r := Nat.div_pos (Nat.le_of_dvd hk_pos hd_dvd) hd_pos
  have : NeZero r := ⟨hr_pos.ne'⟩
  have hz_norm : ‖z‖ = 1 := norm_eq_one_of_isPrimitiveRoot hq hz
  have hzd_norm : ‖z ^ d‖ ≤ 1 := by rw [norm_pow, hz_norm, one_pow]
  have hzk : z ^ k = z := pow_eq_self_of_isPrimitiveRoot hz hk
  have hr_cpow : (r : ℂ) ^ s = (k : ℂ) ^ s / (d : ℂ) ^ s := by
    have hmul : (k : ℂ) ^ s = (d : ℂ) ^ s * (r : ℂ) ^ s := by
      rw [← Complex.ofReal_natCast k, ← Complex.ofReal_natCast d, ← Complex.ofReal_natCast r,
        show (k : ℝ) = (d : ℝ) * (r : ℝ) by exact_mod_cast hdr.symm, Complex.ofReal_mul,
        Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg d) (Nat.cast_nonneg r)]
    exact (eq_div_iff_mul_eq (Complex.cpow_ne_zero_iff.mpr
      (Or.inl (Nat.cast_ne_zero.mpr hd_pos.ne')))).mpr (by rw [mul_comm, hmul])
  have hL_fiber : HasSum
      (fun n : ℕ ↦ ∑ m : Fin r,
        (z ^ d) ^ (n * r + m.val + 1) / ((n * r + m.val + 1 : ℕ) : ℂ) ^ s)
      (Complex.polylog s (z ^ d)) := by
    refine ((Nat.divModEquiv r).symm.hasSum_iff.mpr
      (hasSum_polylog_of_re_gt_one hs hzd_norm)).prod_fiberwise fun n ↦ ?_
    convert hasSum_fintype _ using 1
    exact Finset.sum_congr rfl fun m _ ↦ by simp [Nat.divModEquiv_symm_apply, add_assoc]
  have hfin_hasSum : ∀ m : Fin r,
      HasSum (fun n : ℕ ↦ (z ^ d) ^ (n * r + m.val + 1) / ((n * r + m.val + 1 : ℕ) : ℂ) ^ s)
        ((r : ℂ) ^ (-s) * (z ^ ((m.val + 1) * d) *
          lerchPhi s ((((m.val + 1) * d : ℕ) : ℝ) / (k : ℝ)) z)) := by
    intro m
    have ha_pos : 0 < (((m.val + 1) * d : ℕ) : ℝ) / (k : ℝ) := by positivity
    refine (((hasSum_lerchPhi hs ha_pos hz_norm.le).mul_left
      (z ^ ((m.val + 1) * d))).mul_left ((r : ℂ) ^ (-s))).congr_fun fun n ↦ ?_
    have hz_term : z ^ ((m.val + 1) * d) * z ^ n = (z ^ d) ^ (n * r + m.val + 1) := by
      have hzn : z ^ n = (z ^ k) ^ n := by rw [hzk]
      rw [hzn, ← pow_mul, ← hdr, show d * r * n = d * (n * r) by ring,
        show (m.val + 1) * d = d * (m.val + 1) by ring, pow_mul, pow_mul, ← pow_add,
        show m.val + 1 + n * r = n * r + m.val + 1 by omega]
    have hden_real : (r : ℝ) * ((n : ℝ) + (((m.val + 1) * d : ℕ) : ℝ) / (k : ℝ)) =
        ((n * r + m.val + 1 : ℕ) : ℝ) := by
      have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr_pos.ne'
      have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
      rw [show (k : ℝ) = (d : ℝ) * (r : ℝ) by exact_mod_cast hdr.symm]
      push_cast; field_simp [hr_ne, hd_ne]; ring
    have hden_cpow : (r : ℂ) ^ s *
        (((n : ℝ) + (((m.val + 1) * d : ℕ) : ℝ) / (k : ℝ) : ℝ) : ℂ) ^ s =
        ((n * r + m.val + 1 : ℕ) : ℂ) ^ s := by
      rw [← Complex.ofReal_natCast r, ← Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg r)
        (by positivity), ← Complex.ofReal_mul, hden_real, Complex.ofReal_natCast]
    have h1 : (r : ℂ) ^ s ≠ 0 :=
      Complex.cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_ne_zero.mpr hr_pos.ne'))
    have h2 : (((n : ℝ) + (((m.val + 1) * d : ℕ) : ℝ) / (k : ℝ) : ℝ) : ℂ) ^ s ≠ 0 :=
      Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr (by positivity)))
    rw [Complex.cpow_neg, ← hden_cpow, ← hz_term]; field_simp [h1, h2]
  have heq_fin : (r : ℂ) ^ (-s) * ∑ m : Fin r, z ^ ((m.val + 1) * d) *
      lerchPhi s ((((m.val + 1) * d : ℕ) : ℝ) / (k : ℝ)) z = Complex.polylog s (z ^ d) := by
    rw [Finset.mul_sum]; exact (hasSum_sum fun m _ ↦ hfin_hasSum m).unique hL_fiber
  have hmul := congrArg ((r : ℂ) ^ s * ·) heq_fin
  rw [← mul_assoc, ← Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hr_pos.ne'),
    add_neg_cancel, Complex.cpow_zero, one_mul] at hmul
  rw [sum_Icc_one_eq_sum_range, ← Fin.sum_univ_eq_sum_range
    (fun m : ℕ ↦ z ^ ((m + 1) * d) * lerchPhi s ((((m + 1) * d : ℕ) : ℝ) / (k : ℝ)) z) r,
    hmul, hr_cpow]

/-- Möbius-Lerch identity relating the coprime sum $\sum_{1 \le h \le k,\, (h,k)=1}
z^h \phi(s, h/k, z)$ to $k^s \sum_{d \mid k} \frac{\mu(d)}{d^s} \mathrm{Li}_{z^d}(s)$ for a
primitive $q$-th root of unity $z$ ($q \ge 1$) and $k = bq + 1$. -/
theorem sum_coprime_pow_mul_lerchPhi {s z : ℂ} {q b k : ℕ} (hs : 1 < s.re) (hq : 1 ≤ q)
    (hz : IsPrimitiveRoot z q) (hk : k = b * q + 1) :
    ∑ h ∈ (Finset.Icc 1 k).filter (fun h ↦ Nat.Coprime h k),
        z ^ h * lerchPhi s ((h : ℝ) / (k : ℝ)) z =
      (k : ℂ) ^ s * ∑ d ∈ k.divisors,
        (ArithmeticFunction.moebius d : ℂ) / (d : ℂ) ^ s * Complex.polylog s (z ^ d) := by
  rw [sum_filter_coprime_eq_sum_divisors k (by omega)
    (fun h ↦ z ^ h * lerchPhi s ((h : ℝ) / (k : ℝ)) z), Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [smul_eq_mul, sum_Icc_mul_lerchPhi_eq_polylog hs hq hz hk hd]; ring

/-! ### Möbius Translation Formulae -/

private lemma hasSum_shift_pos_over_finset {s z : ℂ} {q b k : ℕ} (hs : 1 < s.re) (hq : 1 ≤ q)
    (hz : IsPrimitiveRoot z q) (hk : k = b * q + 1) (S : Finset ℕ)
    (hS : ∀ h ∈ S, 1 ≤ h ∧ h < k) :
    HasSum
      (fun m : ℕ ↦
        (-1 : ℂ) ^ m * pochhammerCoeff m s * Complex.polylog (s + (m : ℂ)) z /
          (k : ℂ) ^ (m : ℂ) * ∑ h ∈ S, z ^ h * (h : ℂ) ^ m)
      ((∑ h ∈ S, z ^ h * lerchPhi s ((h : ℝ) / (k : ℝ)) z) -
        (k : ℂ) ^ s * ∑ h ∈ S, z ^ h * (h : ℂ) ^ (-s)) := by
  have hz_norm : ‖z‖ = 1 := norm_eq_one_of_isPrimitiveRoot hq hz
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hterm : ∀ h ∈ S,
      HasSum
        (fun m : ℕ ↦
          (-1 : ℂ) ^ m * pochhammerCoeff m s * Complex.polylog (s + (m : ℂ)) z /
            (k : ℂ) ^ (m : ℂ) * (z ^ h * (h : ℂ) ^ m))
        (z ^ h * lerchPhi s ((h : ℝ) / (k : ℝ)) z - (k : ℂ) ^ s * (z ^ h * (h : ℂ) ^ (-s))) := by
    intro h hh
    obtain ⟨hh1, hhk⟩ := hS h hh
    have ha_pos : 0 < (h : ℝ) / (k : ℝ) := by positivity
    have hshift := lerchPhi_sub_mul_add_one hs ha_pos hz_norm.le
    have hpow_hk : (((h : ℝ) / (k : ℝ) : ℝ) : ℂ) ^ (-s) = (k : ℂ) ^ s * (h : ℂ) ^ (-s) := by
      rw [Complex.cpow_neg, Complex.ofReal_div,
        Complex.div_cpow_ofReal_nonneg (Nat.cast_nonneg h) hk_pos.le, Complex.ofReal_natCast,
        Complex.ofReal_natCast, inv_div, div_eq_mul_inv, Complex.cpow_neg, mul_comm]
    have htarget : z ^ h * (z * lerchPhi s ((h : ℝ) / (k : ℝ) + 1) z) =
        z ^ h * lerchPhi s ((h : ℝ) / (k : ℝ)) z - (k : ℂ) ^ s * (z ^ h * (h : ℂ) ^ (-s)) := by
      have h1 : z * lerchPhi s ((h : ℝ) / (k : ℝ) + 1) z =
          lerchPhi s ((h : ℝ) / (k : ℝ)) z - (k : ℂ) ^ s * (h : ℂ) ^ (-s) := by
        rw [← hpow_hk]; linear_combination -hshift
      rw [h1]; ring
    rw [← htarget]
    refine ((hasSum_mul_lerchPhi_add_one hs hz_norm
      ⟨by linarith, (div_lt_one hk_pos).mpr (by exact_mod_cast hhk)⟩).mul_left
      (z ^ h)).congr_fun fun m ↦ ?_
    have hneg : (-((h : ℝ) / (k : ℝ) : ℝ) : ℂ) ^ m =
        (-1 : ℂ) ^ m * (h : ℂ) ^ m / (k : ℂ) ^ (m : ℂ) := by
      rw [Complex.cpow_natCast, show (-((h : ℝ) / (k : ℝ) : ℝ) : ℂ) =
        (-1 : ℂ) * ((h : ℂ) / (k : ℂ)) by push_cast; ring, mul_pow, div_pow]; ring
    rw [hneg]; ring
  have hsum := hasSum_sum hterm
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
  exact hsum.congr_fun fun m ↦ Finset.mul_sum S _ _

private lemma hasSum_shift_neg_over_finset {s z : ℂ} {q b k : ℕ} (hs : 1 < s.re) (hq : 1 ≤ q)
    (hz : IsPrimitiveRoot z q) (hk : k = b * q + 1) (S : Finset ℕ)
    (hS : ∀ h ∈ S, 1 ≤ h ∧ h < k) :
    HasSum
      (fun m : ℕ ↦
        pochhammerCoeff m s * Complex.polylog (s + (m : ℂ)) z / (k : ℂ) ^ (m : ℂ) *
          ∑ h ∈ S, z⁻¹ ^ h * (h : ℂ) ^ m)
      (∑ h ∈ S, z ^ (k - h) * lerchPhi s (((k - h : ℕ) : ℝ) / (k : ℝ)) z) := by
  have hz_norm : ‖z‖ = 1 := norm_eq_one_of_isPrimitiveRoot hq hz
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hterm : ∀ h ∈ S,
      HasSum
        (fun m : ℕ ↦
          pochhammerCoeff m s * Complex.polylog (s + (m : ℂ)) z / (k : ℂ) ^ (m : ℂ) *
            (z⁻¹ ^ h * (h : ℂ) ^ m))
        (z ^ (k - h) * lerchPhi s (((k - h : ℕ) : ℝ) / (k : ℝ)) z) := by
    intro h hh
    obtain ⟨hh1, hhk⟩ := hS h hh
    have ha_pos : 0 < (h : ℝ) / (k : ℝ) := by positivity
    have ha_lt : (h : ℝ) / (k : ℝ) < 1 := (div_lt_one hk_pos).mpr (by exact_mod_cast hhk)
    have hadd_one : -((h : ℝ) / (k : ℝ)) + 1 = ((k - h : ℕ) : ℝ) / (k : ℝ) := by
      rw [Nat.cast_sub hhk.le]; field_simp [hk_pos.ne']; ring
    have htarget : z⁻¹ ^ h * (z * lerchPhi s (-((h : ℝ) / (k : ℝ)) + 1) z) =
        z ^ (k - h) * lerchPhi s (((k - h : ℕ) : ℝ) / (k : ℝ)) z := by
      rw [hadd_one, ← mul_assoc, inv_pow_mul_eq_pow_sub hq hz hk hhk.le]
    rw [← htarget]
    refine ((hasSum_mul_lerchPhi_add_one hs hz_norm ⟨by linarith, by linarith⟩).mul_left
      (z⁻¹ ^ h)).congr_fun fun m ↦ ?_
    have hpos_pow : (-((-((h : ℝ) / (k : ℝ)) : ℝ) : ℂ)) ^ m =
        (h : ℂ) ^ m / (k : ℂ) ^ (m : ℂ) := by
      rw [Complex.cpow_natCast, show (-((-((h : ℝ) / (k : ℝ)) : ℝ) : ℂ)) =
        (h : ℂ) / (k : ℂ) by push_cast; ring, div_pow]
    rw [hpos_pow]; ring
  exact (hasSum_sum hterm).congr_fun fun m ↦ Finset.mul_sum S _ _

private lemma coprime_finset_bounds {k : ℕ} (hk : 2 ≤ k) :
    ∀ h ∈ (Finset.Icc 1 k).filter (fun h ↦ Nat.Coprime h k), 1 ≤ h ∧ h < k := by
  intro h hh; simp only [Finset.mem_filter, Finset.mem_Icc] at hh
  have hne : h ≠ k := fun heq ↦ by have hc := hh.2; subst heq; rw [Nat.coprime_self] at hc; omega
  exact ⟨hh.1.1, lt_of_le_of_ne hh.1.2 hne⟩

private lemma div_cpow_add_nat_eq {s x : ℂ} {k : ℕ} (hk : (k : ℂ) ≠ 0) (m : ℕ) :
    x / (k : ℂ) ^ (m : ℂ) / (k : ℂ) ^ s = x / (k : ℂ) ^ (s + (m : ℂ)) := by
  rw [div_div, mul_comm ((k : ℂ) ^ (m : ℂ)) ((k : ℂ) ^ s), ← Complex.cpow_add _ _ hk]

private lemma hasSum_half_shift_add {s z : ℂ} {q b k : ℕ} (hs : 1 < s.re) (hq : 1 ≤ q)
    (hz : IsPrimitiveRoot z q) (hk : k = b * q + 1) (S : Finset ℕ)
    (hS : ∀ h ∈ S, 1 ≤ h ∧ h < k) :
    HasSum
      (fun m : ℕ ↦
        pochhammerCoeff m s * Complex.polylog (s + (m : ℂ)) z / (k : ℂ) ^ (s + (m : ℂ)) *
          ∑ h ∈ S, (z ^ h * (-1 : ℂ) ^ m + z⁻¹ ^ h) * (h : ℂ) ^ m)
      (((∑ h ∈ S, z ^ h * lerchPhi s ((h : ℝ) / (k : ℝ)) z) +
          ∑ h ∈ S, z ^ (k - h) * lerchPhi s (((k - h : ℕ) : ℝ) / (k : ℝ)) z) /
        (k : ℂ) ^ s - ∑ h ∈ S, z ^ h * (h : ℂ) ^ (-s)) := by
  have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hks_ne : (k : ℂ) ^ s ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hk_ne)
  have hadd := ((hasSum_shift_pos_over_finset hs hq hz hk S hS).add
    (hasSum_shift_neg_over_finset hs hq hz hk S hS)).div_const ((k : ℂ) ^ s)
  rw [show ((∑ h ∈ S, z ^ h * lerchPhi s ((h : ℝ) / (k : ℝ)) z) -
      (k : ℂ) ^ s * (∑ h ∈ S, z ^ h * (h : ℂ) ^ (-s)) +
      ∑ h ∈ S, z ^ (k - h) * lerchPhi s (((k - h : ℕ) : ℝ) / (k : ℝ)) z) / (k : ℂ) ^ s =
      ((∑ h ∈ S, z ^ h * lerchPhi s ((h : ℝ) / (k : ℝ)) z) +
        ∑ h ∈ S, z ^ (k - h) * lerchPhi s (((k - h : ℕ) : ℝ) / (k : ℝ)) z) / (k : ℂ) ^ s -
      ∑ h ∈ S, z ^ h * (h : ℂ) ^ (-s) by field_simp [hks_ne]; ring] at hadd
  refine hadd.congr_fun fun m ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, add_div, Finset.sum_div, Finset.sum_div,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun h _ ↦ by rw [← div_cpow_add_nat_eq hk_ne m]; ring

/-- `HasSum` form of the alternating Möbius translation formula for $\mathrm{Li}_z(s)$ on
$\mathrm{Re}(s) > 1$. -/
theorem hasSum_polylog_mobius_translation_alt {s z : ℂ} {q b k : ℕ} (hs : 1 < s.re) (hq : 1 ≤ q)
    (hz : IsPrimitiveRoot z q) (hb : 1 ≤ b) (hk : k = b * q + 1) :
    HasSum
      (fun m : ℕ ↦
        (-1 : ℂ) ^ m * pochhammerCoeff m s * Complex.polylog (s + (m : ℂ)) z /
          (k : ℂ) ^ (s + (m : ℂ)) *
          ∑ h ∈ (Finset.Icc 1 k).filter (fun h ↦ Nat.Coprime h k), z ^ h * (h : ℂ) ^ m)
      ((∑ d ∈ k.divisors,
          (ArithmeticFunction.moebius d : ℂ) / (d : ℂ) ^ s * Complex.polylog s (z ^ d)) -
        ∑ h ∈ (Finset.Icc 1 k).filter (fun h ↦ Nat.Coprime h k), z ^ h * (h : ℂ) ^ (-s)) := by
  have hk2 : 2 ≤ k := by nlinarith
  have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hks_ne : (k : ℂ) ^ s ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hk_ne)
  have hsum := (hasSum_shift_pos_over_finset hs hq hz hk _
    (coprime_finset_bounds hk2)).div_const ((k : ℂ) ^ s)
  rw [sum_coprime_pow_mul_lerchPhi hs hq hz hk, sub_div, mul_div_cancel_left₀ _ hks_ne,
    mul_div_cancel_left₀ _ hks_ne] at hsum
  exact hsum.congr_fun fun m ↦ by rw [← div_cpow_add_nat_eq hk_ne m]; ring

/-- Alternating Möbius translation formula for $\mathrm{Li}_z(s)$ on $\mathrm{Re}(s) > 1$ for a
primitive $q$-th root of unity $z$ ($q \ge 1$) and $k = bq + 1$ ($b \ge 1$). -/
theorem polylog_mobius_translation_alt {s z : ℂ} {q b k : ℕ} (hs : 1 < s.re) (hq : 1 ≤ q)
    (hz : IsPrimitiveRoot z q) (hb : 1 ≤ b) (hk : k = b * q + 1) :
    ∑ d ∈ k.divisors,
        (ArithmeticFunction.moebius d : ℂ) / (d : ℂ) ^ s * Complex.polylog s (z ^ d) =
      (∑ h ∈ (Finset.Icc 1 k).filter (fun h ↦ Nat.Coprime h k), z ^ h * (h : ℂ) ^ (-s)) +
        ∑' m : ℕ,
          (-1 : ℂ) ^ m * pochhammerCoeff m s * Complex.polylog (s + (m : ℂ)) z /
            (k : ℂ) ^ (s + (m : ℂ)) *
            ∑ h ∈ (Finset.Icc 1 k).filter (fun h ↦ Nat.Coprime h k), z ^ h * (h : ℂ) ^ m :=
  eq_add_of_sub_eq' (hasSum_polylog_mobius_translation_alt hs hq hz hb hk).tsum_eq.symm

/-- `HasSum` form of the Möbius translation formula for $\mathrm{Li}_z(s)$ on
$\mathrm{Re}(s) > 1$. -/
theorem hasSum_polylog_mobius_translation {s z : ℂ} {q b k : ℕ} (hs : 1 < s.re) (hq : 1 ≤ q)
    (hz : IsPrimitiveRoot z q) (hb : 1 ≤ b) (hk : k = b * q + 1) :
    HasSum
      (fun m : ℕ ↦
        pochhammerCoeff m s * Complex.polylog (s + (m : ℂ)) z / (k : ℂ) ^ (s + (m : ℂ)) *
          ∑ h ∈ (Finset.Icc 1 k).filter (fun h ↦ Nat.Coprime h k), z⁻¹ ^ h * (h : ℂ) ^ m)
      (∑ d ∈ k.divisors,
        (ArithmeticFunction.moebius d : ℂ) / (d : ℂ) ^ s * Complex.polylog s (z ^ d)) := by
  have hk2 : 2 ≤ k := by nlinarith
  have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hks_ne : (k : ℂ) ^ s ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hk_ne)
  let S := (Finset.Icc 1 k).filter (fun h ↦ Nat.Coprime h k)
  have hsum := hasSum_shift_neg_over_finset hs hq hz hk S (coprime_finset_bounds hk2)
  have hbij : (∑ h ∈ S, z ^ (k - h) * lerchPhi s (((k - h : ℕ) : ℝ) / (k : ℝ)) z) =
      ∑ h ∈ S, z ^ h * lerchPhi s ((h : ℝ) / (k : ℝ)) z :=
    Finset.sum_bij (fun h _ ↦ k - h)
      (fun h hh ↦ by
        obtain ⟨_, hhk⟩ := coprime_finset_bounds hk2 h hh
        simp only [S, Finset.mem_filter, Finset.mem_Icc] at hh ⊢
        exact ⟨⟨by omega, by omega⟩, coprime_sub_of_le hhk.le hh.2⟩)
      (fun h₁ hh₁ h₂ hh₂ heq ↦ by
        have h1 := (coprime_finset_bounds hk2 h₁ hh₁).2
        have h2 := (coprime_finset_bounds hk2 h₂ hh₂).2; omega)
      (fun h hh ↦ by
        obtain ⟨_, hhk⟩ := coprime_finset_bounds hk2 h hh
        simp only [S, Finset.mem_filter, Finset.mem_Icc] at hh ⊢
        exact ⟨k - h, ⟨⟨by omega, by omega⟩, coprime_sub_of_le hhk.le hh.2⟩, by omega⟩)
      (fun _ _ ↦ rfl)
  rw [hbij, sum_coprime_pow_mul_lerchPhi hs hq hz hk] at hsum
  have hsum' := hsum.div_const ((k : ℂ) ^ s)
  rw [mul_div_cancel_left₀ _ hks_ne] at hsum'
  exact hsum'.congr_fun fun m ↦ by rw [← div_cpow_add_nat_eq hk_ne m]; ring

/-- Möbius translation formula for $\mathrm{Li}_z(s)$ on $\mathrm{Re}(s) > 1$ for a primitive
$q$-th root of unity $z$ ($q \ge 1$) and $k = bq + 1$ ($b \ge 1$). -/
theorem polylog_mobius_translation {s z : ℂ} {q b k : ℕ} (hs : 1 < s.re) (hq : 1 ≤ q)
    (hz : IsPrimitiveRoot z q) (hb : 1 ≤ b) (hk : k = b * q + 1) :
    ∑ d ∈ k.divisors,
        (ArithmeticFunction.moebius d : ℂ) / (d : ℂ) ^ s * Complex.polylog s (z ^ d) =
      ∑' m : ℕ,
        pochhammerCoeff m s * Complex.polylog (s + (m : ℂ)) z / (k : ℂ) ^ (s + (m : ℂ)) *
          ∑ h ∈ (Finset.Icc 1 k).filter (fun h ↦ Nat.Coprime h k), z⁻¹ ^ h * (h : ℂ) ^ m :=
  (hasSum_polylog_mobius_translation hs hq hz hb hk).tsum_eq.symm

/-- `HasSum` form of the difference Möbius translation formula obtained by subtracting the two
Möbius translation series. -/
theorem hasSum_polylog_mobius_translation_sub {s z : ℂ} {q b k : ℕ} (hs : 1 < s.re) (hq : 1 ≤ q)
    (hz : IsPrimitiveRoot z q) (hb : 1 ≤ b) (hk : k = b * q + 1) :
    HasSum
      (fun m : ℕ ↦
        pochhammerCoeff m s * Complex.polylog (s + (m : ℂ)) z / (k : ℂ) ^ (s + (m : ℂ)) *
          ∑ h ∈ (Finset.Icc 1 k).filter (fun h ↦ Nat.Coprime h k),
            (z ^ h * (-1 : ℂ) ^ m - z⁻¹ ^ h) * (h : ℂ) ^ m)
      (-(∑ h ∈ (Finset.Icc 1 k).filter (fun h ↦ Nat.Coprime h k), z ^ h * (h : ℂ) ^ (-s))) := by
  have hsub := (hasSum_polylog_mobius_translation_alt hs hq hz hb hk).sub
    (hasSum_polylog_mobius_translation hs hq hz hb hk)
  rw [sub_sub_cancel_left] at hsub
  refine hsub.congr_fun fun m ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Difference Möbius translation formula on $\mathrm{Re}(s) > 1$ for a primitive $q$-th root of
unity $z$ ($q \ge 1$) and $k = bq + 1$ ($b \ge 1$). -/
theorem polylog_mobius_translation_sub {s z : ℂ} {q b k : ℕ} (hs : 1 < s.re) (hq : 1 ≤ q)
    (hz : IsPrimitiveRoot z q) (hb : 1 ≤ b) (hk : k = b * q + 1) :
    (0 : ℂ) =
      (∑ h ∈ (Finset.Icc 1 k).filter (fun h ↦ Nat.Coprime h k), z ^ h * (h : ℂ) ^ (-s)) +
        ∑' m : ℕ,
          pochhammerCoeff m s * Complex.polylog (s + (m : ℂ)) z / (k : ℂ) ^ (s + (m : ℂ)) *
            ∑ h ∈ (Finset.Icc 1 k).filter (fun h ↦ Nat.Coprime h k),
              (z ^ h * (-1 : ℂ) ^ m - z⁻¹ ^ h) * (h : ℂ) ^ m := by
  have ht := (hasSum_polylog_mobius_translation_sub hs hq hz hb hk).tsum_eq
  linear_combination -ht

private lemma three_mul_cpow_neg (s : ℂ) : (3 : ℂ) * (3 : ℂ) ^ (-s) = (3 : ℂ) ^ (1 - s) := by
  nth_rw 1 [← Complex.cpow_one (3 : ℂ)]
  rw [← Complex.cpow_add _ _ (by norm_num : (3 : ℂ) ≠ 0), sub_eq_add_neg]

private lemma sum_divisors_three_moebius (s : ℂ) :
    (∑ d ∈ (3 : ℕ).divisors, (ArithmeticFunction.moebius d : ℂ) * (d : ℂ) ^ (-s)) =
      1 - (3 : ℂ) ^ (-s) := by
  rw [show (3 : ℕ).divisors = ({1, 3} : Finset ℕ) by decide,
    Finset.sum_pair (by decide : (1 : ℕ) ≠ 3), ArithmeticFunction.moebius_apply_one,
    ArithmeticFunction.moebius_apply_prime (by decide : Nat.Prime 3)]
  simp [Complex.one_cpow]; ring

/-- `HasSum` specialization of the Möbius translation formula at $z = 1$ and $k = 3$ for
$\mathrm{Re}(s) > 1$. -/
theorem hasSum_riemannZeta_three_mobius_translation {s : ℂ} (hs : 1 < s.re) :
    HasSum
      (fun m : ℕ ↦
        pochhammerCoeff (m + 1) s * riemannZeta (s + ((m + 1 : ℕ) : ℂ)) /
          (3 : ℂ) ^ (s + ((m + 1 : ℕ) : ℂ)) * (1 + (2 : ℂ) ^ (m + 1)))
      (riemannZeta s * (1 - (3 : ℂ) ^ (1 - s))) := by
  have hsum := hasSum_polylog_mobius_translation hs le_rfl
    IsPrimitiveRoot.one (by omega : 1 ≤ 2) (by omega : (3 : ℕ) = 2 * 1 + 1)
  have hcop3 : (Finset.Icc 1 3).filter (fun h ↦ Nat.Coprime h 3) = ({1, 2} : Finset ℕ) := by
    decide
  have hlhs : (∑ d ∈ (3 : ℕ).divisors,
      (ArithmeticFunction.moebius d : ℂ) / (d : ℂ) ^ s * Complex.polylog s ((1 : ℂ) ^ d)) =
      riemannZeta s * (1 - (3 : ℂ) ^ (-s)) := by
    rw [← sum_divisors_three_moebius s, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [one_pow, polylog_one_eq_riemannZeta hs, Complex.cpow_neg, div_eq_mul_inv]; ring
  have hsum' : HasSum (fun m : ℕ ↦
      pochhammerCoeff m s * riemannZeta (s + (m : ℂ)) / (3 : ℂ) ^ (s + (m : ℂ)) *
        (1 + (2 : ℂ) ^ m)) (riemannZeta s * (1 - (3 : ℂ) ^ (-s))) := by
    rw [hlhs] at hsum
    refine hsum.congr_fun fun m ↦ ?_
    have hsm : 1 < (s + (m : ℂ)).re := by
      simp only [Complex.add_re, Complex.natCast_re]; linarith
    rw [polylog_one_eq_riemannZeta hsm, hcop3, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]; simp
  rw [← hasSum_nat_add_iff' 1] at hsum'
  have h0 : (∑ m ∈ Finset.range 1, pochhammerCoeff m s * riemannZeta (s + (m : ℂ)) /
      (3 : ℂ) ^ (s + (m : ℂ)) * (1 + (2 : ℂ) ^ m)) = 2 * riemannZeta s * (3 : ℂ) ^ (-s) := by
    simp [Complex.cpow_neg]; ring
  rw [h0, show riemannZeta s * (1 - (3 : ℂ) ^ (-s)) - 2 * riemannZeta s * (3 : ℂ) ^ (-s) =
      riemannZeta s * (1 - (3 : ℂ) ^ (1 - s)) by rw [← three_mul_cpow_neg s]; ring] at hsum'
  exact hsum'.congr_fun fun m ↦ by
    rw [show ((m + 1 : ℕ) : ℂ) = (m : ℂ) + 1 by push_cast; rfl]

/-- Specialization of the Möbius translation formula at $z = 1$ and $k = 3$ for
$\mathrm{Re}(s) > 1$:
$\zeta(s)(1 - 3^{1-s}) = \sum_{m \ge 1} \frac{P_m(s)\zeta(s+m)}{3^{s+m}} (1 + 2^m)$. -/
theorem riemannZeta_three_mobius_translation {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s * (1 - (3 : ℂ) ^ (1 - s)) =
      ∑' m : ℕ,
        pochhammerCoeff (m + 1) s * riemannZeta (s + ((m + 1 : ℕ) : ℂ)) /
          (3 : ℂ) ^ (s + ((m + 1 : ℕ) : ℂ)) * (1 + (2 : ℂ) ^ (m + 1)) :=
  (hasSum_riemannZeta_three_mobius_translation hs).tsum_eq.symm

/-! ### Apostol-Type Half-Range Translation Formula -/

private lemma coprime_half_partition {k : ℕ} (hk : 2 < k) :
    let S := (Finset.Icc 1 (k / 2)).filter (fun h ↦ Nat.Coprime h k)
    Disjoint S (S.image (fun h ↦ k - h)) ∧
      S ∪ S.image (fun h ↦ k - h) = (Finset.Icc 1 k).filter (fun h ↦ Nat.Coprime h k) := by
  intro S
  have hgt_half : ∀ h ∈ S, k / 2 < k - h := by
    intro h hh; simp only [S, Finset.mem_filter, Finset.mem_Icc] at hh
    have hne : 2 * h ≠ k := fun h2 ↦ by
      have hg : h ∣ Nat.gcd h k := Nat.dvd_gcd dvd_rfl ⟨2, by omega⟩
      rw [hh.2] at hg; have h1 : h = 1 := Nat.dvd_one.mp hg; omega
    omega
  refine ⟨Finset.disjoint_left.mpr fun x hx hx_im ↦ ?_, ?_⟩
  · rcases Finset.mem_image.mp hx_im with ⟨h, hh, rfl⟩
    have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1).2
    have h2 := hgt_half h hh; omega
  · ext x; simp only [Finset.mem_union, Finset.mem_image, S, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro (hx | ⟨h, ⟨⟨hh1, hhk⟩, hcop⟩, rfl⟩)
      · exact ⟨⟨hx.1.1, hx.1.2.trans (Nat.div_le_self k 2)⟩, hx.2⟩
      · exact ⟨⟨by omega, by omega⟩, coprime_sub_of_le (hhk.trans (Nat.div_le_self k 2)) hcop⟩
    · rintro ⟨⟨hx1, hxk⟩, hcop⟩
      have hx_ne : x ≠ k := fun heq ↦ by subst heq; rw [Nat.coprime_self] at hcop; omega
      by_cases hle : x ≤ k / 2
      · exact Or.inl ⟨⟨hx1, hle⟩, hcop⟩
      · exact Or.inr ⟨k - x, ⟨⟨by omega, by omega⟩, coprime_sub_of_le hxk hcop⟩, by omega⟩

private lemma coprime_half_finset_bounds (k : ℕ) :
    ∀ h ∈ (Finset.Icc 1 (k / 2)).filter (fun h ↦ Nat.Coprime h k), 1 ≤ h ∧ h < k := by
  intro h hh; simp only [Finset.mem_filter, Finset.mem_Icc] at hh; exact ⟨hh.1.1, by omega⟩

/-- `HasSum` form of the Apostol-type half-range Möbius translation formula for $\mathrm{Li}_z(s)$
on $\mathrm{Re}(s) > 1$ when $k = bq + 1 > 2$. -/
theorem hasSum_polylog_apostol_mobius_translation {s z : ℂ} {q b k : ℕ} (hs : 1 < s.re)
    (hz : IsPrimitiveRoot z q) (hk : k = b * q + 1) (hk_gt : 2 < k) :
    HasSum
      (fun m : ℕ ↦
        pochhammerCoeff m s * Complex.polylog (s + (m : ℂ)) z / (k : ℂ) ^ (s + (m : ℂ)) *
          ∑ h ∈ (Finset.Icc 1 (k / 2)).filter (fun h ↦ Nat.Coprime h k),
            (z ^ h * (-1 : ℂ) ^ m + z⁻¹ ^ h) * (h : ℂ) ^ m)
      ((∑ d ∈ k.divisors,
          (ArithmeticFunction.moebius d : ℂ) / (d : ℂ) ^ s * Complex.polylog s (z ^ d)) -
        ∑ h ∈ (Finset.Icc 1 (k / 2)).filter (fun h ↦ Nat.Coprime h k),
          z ^ h * (h : ℂ) ^ (-s)) := by
  have hbq : 1 ≤ b * q := by omega
  have hq : 1 ≤ q := Nat.pos_of_ne_zero fun hq0 ↦ by simp [hq0] at hbq
  have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hks_ne : (k : ℂ) ^ s ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hk_ne)
  let S := (Finset.Icc 1 (k / 2)).filter (fun h ↦ Nat.Coprime h k)
  have hsum := hasSum_half_shift_add hs hq hz hk S (coprime_half_finset_bounds k)
  obtain ⟨hdisj, hunion⟩ := coprime_half_partition hk_gt
  have him : (∑ h ∈ S, z ^ (k - h) * lerchPhi s (((k - h : ℕ) : ℝ) / (k : ℝ)) z) =
      ∑ h ∈ S.image (fun h ↦ k - h), z ^ h * lerchPhi s ((h : ℝ) / (k : ℝ)) z := by
    symm; refine Finset.sum_image fun h₁ hh₁ h₂ hh₂ heq ↦ ?_
    have h1 := (coprime_half_finset_bounds k h₁ hh₁).2.le
    have h2 := (coprime_half_finset_bounds k h₂ hh₂).2.le; omega
  rw [him, ← Finset.sum_union hdisj, hunion, sum_coprime_pow_mul_lerchPhi hs hq hz hk,
    mul_div_cancel_left₀ _ hks_ne] at hsum
  exact hsum

/-- Apostol-type half-range Möbius translation formula for $\mathrm{Li}_z(s)$ on
$\mathrm{Re}(s) > 1$ when $k = bq + 1 > 2$. -/
theorem polylog_apostol_mobius_translation {s z : ℂ} {q b k : ℕ} (hs : 1 < s.re)
    (hz : IsPrimitiveRoot z q) (hk : k = b * q + 1) (hk_gt : 2 < k) :
    ∑ d ∈ k.divisors,
        (ArithmeticFunction.moebius d : ℂ) / (d : ℂ) ^ s * Complex.polylog s (z ^ d) =
      (∑ h ∈ (Finset.Icc 1 (k / 2)).filter (fun h ↦ Nat.Coprime h k),
        z ^ h * (h : ℂ) ^ (-s)) +
        ∑' m : ℕ,
          pochhammerCoeff m s * Complex.polylog (s + (m : ℂ)) z / (k : ℂ) ^ (s + (m : ℂ)) *
            ∑ h ∈ (Finset.Icc 1 (k / 2)).filter (fun h ↦ Nat.Coprime h k),
              (z ^ h * (-1 : ℂ) ^ m + z⁻¹ ^ h) * (h : ℂ) ^ m :=
  eq_add_of_sub_eq' (hasSum_polylog_apostol_mobius_translation hs hz hk hk_gt).tsum_eq.symm

/-! ### Classical Specializations (`\eqref{TA-formula}`, Ramaswami $k = 3, 6$) -/

/-- `HasSum` form of Apostol's translation formula for $\zeta(s)$ and $k > 2$ on
$\mathrm{Re}(s) > 1$. -/
theorem hasSum_riemannZeta_apostol_translation {s : ℂ} {k : ℕ} (hs : 1 < s.re) (hk : 2 < k) :
    HasSum
      (fun n : ℕ ↦
        2 * (pochhammerCoeff (2 * n) s * riemannZeta (s + (2 * n : ℂ)) /
          (k : ℂ) ^ (s + (2 * n : ℂ)) *
          ∑ h ∈ (Finset.Icc 1 (k / 2)).filter (fun h ↦ Nat.Coprime h k), (h : ℂ) ^ (2 * n)))
      (riemannZeta s * ∑ d ∈ k.divisors, (ArithmeticFunction.moebius d : ℂ) * (d : ℂ) ^ (-s) -
        ∑ h ∈ (Finset.Icc 1 (k / 2)).filter (fun h ↦ Nat.Coprime h k), (h : ℂ) ^ (-s)) := by
  have hsum := hasSum_polylog_apostol_mobius_translation hs IsPrimitiveRoot.one
    (by omega : k = (k - 1) * 1 + 1) hk
  have hlhs : (∑ d ∈ k.divisors,
      (ArithmeticFunction.moebius d : ℂ) / (d : ℂ) ^ s * Complex.polylog s ((1 : ℂ) ^ d)) =
      riemannZeta s * ∑ d ∈ k.divisors, (ArithmeticFunction.moebius d : ℂ) * (d : ℂ) ^ (-s) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun d _ ↦ by
      rw [one_pow, polylog_one_eq_riemannZeta hs, Complex.cpow_neg, div_eq_mul_inv]; ring
  have hcop : (∑ h ∈ (Finset.Icc 1 (k / 2)).filter (fun h ↦ Nat.Coprime h k),
      (1 : ℂ) ^ h * (h : ℂ) ^ (-s)) =
      ∑ h ∈ (Finset.Icc 1 (k / 2)).filter (fun h ↦ Nat.Coprime h k), (h : ℂ) ^ (-s) :=
    Finset.sum_congr rfl fun h _ ↦ by rw [one_pow, one_mul]
  rw [hlhs, hcop] at hsum
  have hinj : Function.Injective (fun n : ℕ ↦ 2 * n) := fun _ _ h ↦ by dsimp at h; omega
  refine ((hinj.hasSum_iff fun m hm ↦ ?_).mpr hsum).congr_fun fun n ↦ ?_
  · rcases Nat.even_or_odd m with ⟨n, rfl⟩ | ⟨n, rfl⟩
    · exact absurd ⟨n, by dsimp; omega⟩ hm
    · have hzero : (∑ h ∈ (Finset.Icc 1 (k / 2)).filter (fun h ↦ Nat.Coprime h k),
          ((1 : ℂ) ^ h * (-1 : ℂ) ^ (2 * n + 1) + (1 : ℂ)⁻¹ ^ h) * (h : ℂ) ^ (2 * n + 1)) = 0 :=
        Finset.sum_eq_zero fun h _ ↦ by
          rw [one_pow, inv_one, one_pow, one_mul, pow_add, pow_mul, neg_one_sq, one_pow, pow_one,
            one_mul, add_comm (-1 : ℂ) 1, add_neg_cancel, zero_mul]
      rw [hzero, mul_zero]
  · simp only [Function.comp_apply, Nat.cast_mul, Nat.cast_ofNat]
    have hsm : 1 < (s + 2 * (n : ℂ)).re := by
      simp only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.natCast_re]
      norm_num; linarith
    have hsum_h : (∑ h ∈ (Finset.Icc 1 (k / 2)).filter (fun h ↦ Nat.Coprime h k),
        ((1 : ℂ) ^ h * (-1 : ℂ) ^ (2 * n) + (1 : ℂ)⁻¹ ^ h) * (h : ℂ) ^ (2 * n)) =
        2 * ∑ h ∈ (Finset.Icc 1 (k / 2)).filter (fun h ↦ Nat.Coprime h k), (h : ℂ) ^ (2 * n) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun h _ ↦ by
        rw [one_pow, inv_one, one_pow, one_mul, pow_mul, neg_one_sq, one_pow]; ring
    rw [polylog_one_eq_riemannZeta hsm, hsum_h]; ring

/-- Apostol's translation formula for $\zeta(s)$ and $k > 2$ on $\mathrm{Re}(s) > 1$. -/
theorem riemannZeta_apostol_translation {s : ℂ} {k : ℕ} (hs : 1 < s.re) (hk : 2 < k) :
    riemannZeta s * ∑ d ∈ k.divisors, (ArithmeticFunction.moebius d : ℂ) * (d : ℂ) ^ (-s) =
      (∑ h ∈ (Finset.Icc 1 (k / 2)).filter (fun h ↦ Nat.Coprime h k), (h : ℂ) ^ (-s)) +
        2 * ∑' n : ℕ,
          pochhammerCoeff (2 * n) s * riemannZeta (s + (2 * n : ℂ)) /
            (k : ℂ) ^ (s + (2 * n : ℂ)) *
            ∑ h ∈ (Finset.Icc 1 (k / 2)).filter (fun h ↦ Nat.Coprime h k), (h : ℂ) ^ (2 * n) := by
  have ht := (hasSum_riemannZeta_apostol_translation hs hk).tsum_eq
  rw [tsum_mul_left] at ht
  exact eq_add_of_sub_eq' ht.symm

private lemma hasSum_riemannZeta_apostol_coprime_one {s : ℂ} {k : ℕ} (hs : 1 < s.re) (hk : 2 < k)
    (hcop : (Finset.Icc 1 (k / 2)).filter (fun h ↦ Nat.Coprime h k) = ({1} : Finset ℕ)) :
    HasSum
      (fun n : ℕ ↦
        2 * (pochhammerCoeff (2 * (n + 1)) s * riemannZeta (s + (2 * (n + 1) : ℂ)) /
          (k : ℂ) ^ (s + (2 * (n + 1) : ℂ))))
      (riemannZeta s * (∑ d ∈ k.divisors, (ArithmeticFunction.moebius d : ℂ) * (d : ℂ) ^ (-s)) -
        1 - 2 * riemannZeta s * (k : ℂ) ^ (-s)) := by
  have hsum := (hasSum_riemannZeta_apostol_translation hs hk).congr_fun fun n ↦ by
    rw [hcop, Finset.sum_singleton, Nat.cast_one, one_pow, mul_one]
  rw [hcop, Finset.sum_singleton, Nat.cast_one, Complex.one_cpow,
    ← hasSum_nat_add_iff' 1] at hsum
  have h0 : (∑ n ∈ Finset.range 1, 2 * (pochhammerCoeff (2 * n) s *
      riemannZeta (s + (2 * n : ℂ)) / (k : ℂ) ^ (s + (2 * n : ℂ)))) =
      2 * riemannZeta s * (k : ℂ) ^ (-s) := by simp [Complex.cpow_neg]; ring
  rw [h0] at hsum
  exact hsum.congr_fun fun n ↦ by rw [show ((n + 1 : ℕ) : ℂ) = (n : ℂ) + 1 by push_cast; rfl]

/-- `HasSum` form of Ramaswami's translation formula for $k = 3$ on $\mathrm{Re}(s) > 1$. -/
theorem hasSum_riemannZeta_three_eq {s : ℂ} (hs : 1 < s.re) :
    HasSum
      (fun n : ℕ ↦
        2 * (pochhammerCoeff (2 * (n + 1)) s * riemannZeta (s + (2 * (n + 1) : ℂ)) /
          (3 : ℂ) ^ (s + (2 * (n + 1) : ℂ))))
      (riemannZeta s * (1 - (3 : ℂ) ^ (1 - s)) - 1) := by
  have hsum := hasSum_riemannZeta_apostol_coprime_one hs (by decide : 2 < 3) (by decide)
  rw [sum_divisors_three_moebius s, Nat.cast_ofNat] at hsum
  rwa [show riemannZeta s * (1 - (3 : ℂ) ^ (-s)) - 1 - 2 * riemannZeta s * (3 : ℂ) ^ (-s) =
    riemannZeta s * (1 - (3 : ℂ) ^ (1 - s)) - 1 by rw [← three_mul_cpow_neg s]; ring] at hsum

/-- Ramaswami's translation formula for $k = 3$ on $\mathrm{Re}(s) > 1$:
$\zeta(s)(1 - 3^{1-s}) = 1 + 2\sum_{n \ge 1} \frac{P_{2n}(s)\zeta(s+2n)}{3^{s+2n}}$. -/
theorem riemannZeta_three_eq {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s * (1 - (3 : ℂ) ^ (1 - s)) =
      1 + 2 * ∑' n : ℕ,
        pochhammerCoeff (2 * (n + 1)) s * riemannZeta (s + (2 * (n + 1) : ℂ)) /
          (3 : ℂ) ^ (s + (2 * (n + 1) : ℂ)) := by
  have ht := (hasSum_riemannZeta_three_eq hs).tsum_eq
  rw [tsum_mul_left] at ht
  linear_combination ht.symm

/-- `HasSum` form of the repaired Ramaswami translation formula for $k = 6$ on
$\mathrm{Re}(s) > 1$. -/
theorem hasSum_riemannZeta_six_eq {s : ℂ} (hs : 1 < s.re) :
    HasSum
      (fun n : ℕ ↦
        2 * (pochhammerCoeff (2 * (n + 1)) s * riemannZeta (s + (2 * (n + 1) : ℂ)) /
          (6 : ℂ) ^ (s + (2 * (n + 1) : ℂ))))
      (riemannZeta s * (1 - (2 : ℂ) ^ (-s) - (3 : ℂ) ^ (-s) - (6 : ℂ) ^ (-s)) - 1) := by
  have hsum := hasSum_riemannZeta_apostol_coprime_one hs (by decide : 2 < 6) (by decide)
  have hmu6 : ArithmeticFunction.moebius 6 = 1 := by
    have hm := ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime
      (by decide : Nat.Coprime 2 3)
    rw [show 2 * 3 = 6 from rfl, ArithmeticFunction.moebius_apply_prime (by decide : Nat.Prime 2),
      ArithmeticFunction.moebius_apply_prime (by decide : Nat.Prime 3)] at hm
    norm_num at hm; exact hm
  have hsum6 : (∑ d ∈ (6 : ℕ).divisors, (ArithmeticFunction.moebius d : ℂ) * (d : ℂ) ^ (-s)) =
      1 - (2 : ℂ) ^ (-s) - (3 : ℂ) ^ (-s) + (6 : ℂ) ^ (-s) := by
    rw [show (6 : ℕ).divisors = ({1, 2, 3, 6} : Finset ℕ) by decide,
      Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3, 6} : Finset ℕ)),
      Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3, 6} : Finset ℕ)),
      Finset.sum_pair (by decide : (3 : ℕ) ≠ 6), ArithmeticFunction.moebius_apply_one,
      ArithmeticFunction.moebius_apply_prime (by decide : Nat.Prime 2),
      ArithmeticFunction.moebius_apply_prime (by decide : Nat.Prime 3), hmu6]
    simp [Complex.one_cpow]; ring
  rw [hsum6, Nat.cast_ofNat] at hsum
  rwa [show riemannZeta s * (1 - (2 : ℂ) ^ (-s) - (3 : ℂ) ^ (-s) + (6 : ℂ) ^ (-s)) - 1 -
    2 * riemannZeta s * (6 : ℂ) ^ (-s) =
    riemannZeta s * (1 - (2 : ℂ) ^ (-s) - (3 : ℂ) ^ (-s) - (6 : ℂ) ^ (-s)) - 1 by ring] at hsum

/-- Sharp repaired Ramaswami translation formula for $k = 6$ on $\mathrm{Re}(s) > 1$:
$\zeta(s)(1 - 2^{-s} - 3^{-s} - 6^{-s}) =
1 + 2\sum_{n \ge 1} \frac{P_{2n}(s)\zeta(s+2n)}{6^{s+2n}}$. -/
theorem riemannZeta_six_eq {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s * (1 - (2 : ℂ) ^ (-s) - (3 : ℂ) ^ (-s) - (6 : ℂ) ^ (-s)) =
      1 + 2 * ∑' n : ℕ,
        pochhammerCoeff (2 * (n + 1)) s * riemannZeta (s + (2 * (n + 1) : ℂ)) /
          (6 : ℂ) ^ (s + (2 * (n + 1) : ℂ)) := by
  have ht := (hasSum_riemannZeta_six_eq hs).tsum_eq
  rw [tsum_mul_left] at ht
  linear_combination ht.symm

/-- Explicit counterexample at $s = 2$ showing that the literal printed $k = 6$ identity with
factor $1 - 2^{1-s} - 3^{1-s} - 6^{1-s}$ fails (the left-hand side vanishes while the right-hand
side equals $\frac{11}{18}\zeta(2) \ne 0$). -/
theorem riemannZeta_six_literal_at_two_ne :
    riemannZeta 2 * (1 - (2 : ℂ) ^ (1 - (2 : ℂ)) - (3 : ℂ) ^ (1 - (2 : ℂ)) -
        (6 : ℂ) ^ (1 - (2 : ℂ))) ≠
      1 + 2 * ∑' n : ℕ,
        pochhammerCoeff (2 * (n + 1)) 2 * riemannZeta (2 + (2 * (n + 1) : ℂ)) /
          (6 : ℂ) ^ (2 + (2 * (n + 1) : ℂ)) := by
  rw [← riemannZeta_six_eq (by norm_num : 1 < (2 : ℂ).re)]
  have hlhs : 1 - (2 : ℂ) ^ (1 - (2 : ℂ)) - (3 : ℂ) ^ (1 - (2 : ℂ)) -
      (6 : ℂ) ^ (1 - (2 : ℂ)) = 0 := by
    rw [show (1 - (2 : ℂ)) = (-1 : ℂ) by norm_num, Complex.cpow_neg_one, Complex.cpow_neg_one,
      Complex.cpow_neg_one]; norm_num
  have hrhs : (1 - (2 : ℂ) ^ (-(2 : ℂ)) - (3 : ℂ) ^ (-(2 : ℂ)) - (6 : ℂ) ^ (-(2 : ℂ))) =
      11 / 18 := by rw [Complex.cpow_neg, Complex.cpow_neg, Complex.cpow_neg]; norm_num
  have hzeta2_ne : riemannZeta 2 ≠ 0 := by
    rw [riemannZeta_two]
    exact div_ne_zero (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) (by norm_num)
  rw [hlhs, mul_zero, hrhs]
  exact Ne.symm (mul_ne_zero hzeta2_ne (by norm_num))

/-- Negation of the universal literal printed $k = 6$ identity with left-hand factor
$1 - 2^{1-s} - 3^{1-s} - 6^{1-s}$ for $\mathrm{Re}(s) > 1$. -/
theorem riemannZeta_six_literal_eq_false :
    ¬ (∀ s : ℂ, 1 < s.re →
      riemannZeta s *
          (1 - (2 : ℂ) ^ (1 - s) - (3 : ℂ) ^ (1 - s) - (6 : ℂ) ^ (1 - s)) =
        1 + 2 * ∑' n : ℕ,
          pochhammerCoeff (2 * (n + 1)) s * riemannZeta (s + (2 * (n + 1) : ℂ)) /
            (6 : ℂ) ^ (s + (2 * (n + 1) : ℂ))) :=
  fun h ↦ riemannZeta_six_literal_at_two_ne (h 2 (by norm_num))

/-! ### Analytic Continuation of the Apostol-Type Möbius Translation Formula -/

private lemma differentiable_pochhammerCoeff (m : ℕ) :
    Differentiable ℂ (fun s : ℂ ↦ pochhammerCoeff m s) := by
  induction m with
  | zero => simp [pochhammerCoeff_zero, differentiable_const]
  | succ m ih =>
    rw [show (fun s : ℂ ↦ pochhammerCoeff (m + 1) s) =
      fun s : ℂ ↦ pochhammerCoeff m s * (s + (m : ℂ)) / ((m : ℂ) + 1) from
      funext (pochhammerCoeff_succ m)]
    exact (ih.mul (differentiable_id.add_const _)).div_const _

private lemma norm_pochhammerCoeff_le_of_le_cutoff {s : ℂ} {R : ℝ} (hR : 0 ≤ R) (hs : ‖s‖ ≤ R)
    {M m : ℕ} (hm : m ≤ M) : ‖pochhammerCoeff m s‖ ≤ (R + (M : ℝ)) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pochhammerCoeff_succ, norm_div, norm_mul]
    have hm_le : m ≤ M := by omega
    have h1 : ‖s + (m : ℂ)‖ ≤ R + (M : ℝ) :=
      (norm_add_le s (m : ℂ)).trans (by rw [Complex.norm_natCast]; gcongr)
    have hden : (1 : ℝ) ≤ ‖(m : ℂ) + 1‖ := by
      rw [show ((m : ℂ) + 1) = (((m : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) m]
    exact (div_le_div₀ (by positivity)
      (mul_le_mul (ih hm_le) h1 (norm_nonneg _) (by positivity)) zero_lt_one hden).trans_eq
      (by rw [div_one, pow_succ])

private lemma norm_pochhammerCoeff_add_cutoff_le {s : ℂ} {R : ℝ} (hR : 0 ≤ R) (hs : ‖s‖ ≤ R)
    {M : ℕ} (hM : 2 * R ≤ (M : ℝ)) (n : ℕ) :
    ‖pochhammerCoeff (n + M) s‖ ≤ (R + (M : ℝ)) ^ M * (3 / 2 : ℝ) ^ n := by
  induction n with
  | zero => simpa using norm_pochhammerCoeff_le_of_le_cutoff hR hs (le_refl M)
  | succ n ih =>
    rw [show n + 1 + M = (n + M) + 1 by omega, pochhammerCoeff_succ, norm_div, norm_mul]
    have hden_eq : ‖((n + M : ℕ) : ℂ) + 1‖ = ((n + M : ℕ) : ℝ) + 1 := by
      rw [show (((n + M : ℕ) : ℂ) + 1) = ((((n + M : ℕ) : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hnum_le : ‖s + ((n + M : ℕ) : ℂ)‖ ≤ (3 / 2 : ℝ) * (((n + M : ℕ) : ℝ) + 1) := by
      have hM_le : (M : ℝ) ≤ ((n + M : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left M n
      exact (norm_add_le s _).trans (by rw [Complex.norm_natCast]; linarith)
    have hstep : ‖s + ((n + M : ℕ) : ℂ)‖ / ‖((n + M : ℕ) : ℂ) + 1‖ ≤ (3 / 2 : ℝ) := by
      rw [hden_eq]; exact (div_le_iff₀ (by positivity)).mpr hnum_le
    rw [mul_div_assoc]
    exact (mul_le_mul ih hstep (div_nonneg (norm_nonneg _) (norm_nonneg _))
      (by positivity)).trans_eq (by rw [pow_succ]; ring)

private noncomputable def apostolMobiusTerm (z : ℂ) (k m : ℕ) (s : ℂ) : ℂ :=
  pochhammerCoeff m s * polylogMeromorphic (s + (m : ℂ)) z / (k : ℂ) ^ (s + (m : ℂ)) *
    ∑ h ∈ (Finset.Icc 1 (k / 2)).filter (fun h ↦ Nat.Coprime h k),
      (z ^ h * (-1 : ℂ) ^ m + z⁻¹ ^ h) * (h : ℂ) ^ m

private lemma differentiable_apostolMobiusTerm {z : ℂ} {q k : ℕ} (hq : 2 ≤ q)
    (hz : IsPrimitiveRoot z q) (hk : 2 < k) (m : ℕ) :
    Differentiable ℂ (apostolMobiusTerm z k m) := by
  have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact (((differentiable_pochhammerCoeff m).mul
    ((differentiable_polylogMeromorphic hq hz).comp (differentiable_id.add_const (m : ℂ)))).div
    ((differentiable_id.add_const (m : ℂ)).const_cpow (Or.inl hk_ne))
    (fun _ ↦ Complex.cpow_ne_zero_iff.mpr (Or.inl hk_ne))).mul (differentiable_const _)

private lemma norm_apostolMobiusTerm_add_le {z : ℂ} {q k : ℕ} (hq : 2 ≤ q)
    (hz : IsPrimitiveRoot z q) (hk : 2 < k) {R : ℝ} (hR : 0 ≤ R) :
    ∃ (M : ℕ) (C : ℝ), 0 ≤ C ∧
      ∀ n : ℕ, ∀ s ∈ Metric.ball (0 : ℂ) R,
        ‖apostolMobiusTerm z k (n + M) s‖ ≤ C * (3 / 4 : ℝ) ^ n := by
  let M : ℕ := 2 * ⌈R⌉₊ + 2
  have hM_cast : (M : ℝ) = 2 * (⌈R⌉₊ : ℝ) + 2 := by dsimp only [M]; push_cast; ring
  have hceil : R ≤ (⌈R⌉₊ : ℝ) := Nat.le_ceil R
  have hM_2R : 2 * R ≤ (M : ℝ) := by linarith
  have hM_R2 : R + 2 ≤ (M : ℝ) := by linarith
  have hz_norm : ‖z‖ = 1 := norm_eq_one_of_isPrimitiveRoot (by omega) hz
  let Z : ℝ := ∑' j : ℕ, ((j : ℝ) + 1) ^ (-2 : ℝ)
  have hZ_summable : Summable fun j : ℕ ↦ ((j : ℝ) + 1) ^ (-2 : ℝ) := by
    simpa [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff 1).2 ((Real.summable_nat_rpow (p := (-2 : ℝ))).mpr (by norm_num))
  have hZ_nonneg : 0 ≤ Z := tsum_nonneg fun _ ↦ by positivity
  let C : ℝ := (R + (M : ℝ)) ^ M * Z * (k : ℝ) ^ R * (2 * (k : ℝ))
  refine ⟨M, C, by positivity, fun n s hs ↦ ?_⟩
  have hs_norm : ‖s‖ ≤ R := (mem_ball_zero_iff.mp hs).le
  have hs_re_ge : -R ≤ s.re := by linarith [(abs_le.mp (Complex.abs_re_le_norm s)).1]
  have hre_ge2 : (2 : ℝ) ≤ (s + ((n + M : ℕ) : ℂ)).re := by
    have hM_le : (M : ℝ) ≤ ((n + M : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left M n
    simp only [Complex.add_re, Complex.natCast_re]; linarith
  have hpoly_norm : ‖polylogMeromorphic (s + ((n + M : ℕ) : ℂ)) z‖ ≤ Z := by
    rw [polylogMeromorphic_eq_polylog (by omega : 1 ≤ q) hz (by linarith), Complex.polylog_def]
    have hterm_le : ∀ j : ℕ,
        ‖z ^ (j + 1) / ((j + 1 : ℂ) ^ (s + ((n + M : ℕ) : ℂ)))‖ ≤ ((j : ℝ) + 1) ^ (-2 : ℝ) := by
      intro j; have hj_pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
      rw [norm_div, norm_pow, hz_norm, one_pow,
        show (j + 1 : ℂ) = (((j : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_cpow_eq_rpow_re_of_pos hj_pos, one_div, ← Real.rpow_neg hj_pos.le]
      exact Real.rpow_le_rpow_of_exponent_le
        (by linarith [Nat.cast_nonneg (α := ℝ) j]) (by linarith)
    have hsum_j := hZ_summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le
    exact (norm_tsum_le_tsum_norm hsum_j).trans (hsum_j.tsum_le_tsum hterm_le hZ_summable)
  have hpoch := norm_pochhammerCoeff_add_cutoff_le hR hs_norm hM_2R n
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hinv_den : ‖(k : ℂ) ^ (s + ((n + M : ℕ) : ℂ))‖⁻¹ ≤ (k : ℝ) ^ R * (k : ℝ)⁻¹ ^ (n + M) := by
    have hden_ge : (k : ℝ) ^ (-R) * (k : ℝ) ^ (n + M) ≤ ‖(k : ℂ) ^ (s + ((n + M : ℕ) : ℂ))‖ := by
      rw [← Complex.ofReal_natCast k, Complex.norm_cpow_eq_rpow_re_of_pos hk_pos,
        Complex.add_re, Complex.natCast_re, Real.rpow_add hk_pos, Real.rpow_natCast]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ k)) hs_re_ge)
        (by positivity)
    exact (inv_anti₀ (by positivity) hden_ge).trans_eq (by
      rw [mul_inv, inv_pow, Real.rpow_neg hk_pos.le, inv_inv])
  have hhalf_sum :
      ‖∑ h ∈ (Finset.Icc 1 (k / 2)).filter (fun h ↦ Nat.Coprime h k),
        (z ^ h * (-1 : ℂ) ^ (n + M) + z⁻¹ ^ h) * (h : ℂ) ^ (n + M)‖ ≤
        2 * (k : ℝ) * ((k / 2 : ℕ) : ℝ) ^ (n + M) := by
    let S := (Finset.Icc 1 (k / 2)).filter (fun h ↦ Nat.Coprime h k)
    have hterm_h : ∀ h ∈ S, ‖(z ^ h * (-1 : ℂ) ^ (n + M) + z⁻¹ ^ h) * (h : ℂ) ^ (n + M)‖ ≤
        2 * ((k / 2 : ℕ) : ℝ) ^ (n + M) := fun h hh ↦ by
      simp only [S, Finset.mem_filter, Finset.mem_Icc] at hh
      rw [norm_mul, norm_pow, Complex.norm_natCast]
      have h1 : ‖z ^ h * (-1 : ℂ) ^ (n + M) + z⁻¹ ^ h‖ ≤ 2 := (norm_add_le _ _).trans_eq (by
        rw [norm_mul, norm_pow, hz_norm, one_pow, one_mul, norm_pow, norm_neg, norm_one, one_pow,
          norm_pow, norm_inv, hz_norm, inv_one, one_pow]; norm_num)
      exact mul_le_mul h1 (pow_le_pow_left₀ (Nat.cast_nonneg h) (by exact_mod_cast hh.1.2)
        (n + M)) (by positivity) (by norm_num)
    have hcard : (S.card : ℝ) ≤ (k : ℝ) := by
      have hsub : S ⊆ Finset.Icc 1 k := fun h hh ↦ by
        simp only [S, Finset.mem_filter, Finset.mem_Icc] at hh ⊢
        exact ⟨hh.1.1, hh.1.2.trans (Nat.div_le_self k 2)⟩
      exact_mod_cast (Finset.card_le_card hsub).trans (by simp [Nat.card_Icc])
    exact (norm_sum_le S _).trans ((Finset.sum_le_sum hterm_h).trans (by
      rw [Finset.sum_const, nsmul_eq_mul]
      nlinarith [show (0 : ℝ) ≤ ((k / 2 : ℕ) : ℝ) ^ (n + M) by positivity]))
  have hratio_half : (((k / 2 : ℕ) : ℝ) * (k : ℝ)⁻¹) ^ (n + M) ≤ (1 / 2 : ℝ) ^ n := by
    have hle_half : ((k / 2 : ℕ) : ℝ) * (k : ℝ)⁻¹ ≤ 1 / 2 := by
      rw [← div_eq_mul_inv, div_le_div_iff₀ hk_pos (by norm_num : (0 : ℝ) < 2)]
      exact_mod_cast (Nat.div_mul_le_self k 2).trans_eq (one_mul k).symm
    exact (pow_le_pow_left₀ (by positivity) hle_half (n + M)).trans
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_right n M))
  dsimp only [apostolMobiusTerm, C]
  rw [norm_mul, norm_div, norm_mul, div_eq_mul_inv]
  calc
    ‖pochhammerCoeff (n + M) s‖ * ‖polylogMeromorphic (s + ((n + M : ℕ) : ℂ)) z‖ *
        ‖(k : ℂ) ^ (s + ((n + M : ℕ) : ℂ))‖⁻¹ *
        ‖∑ h ∈ (Finset.Icc 1 (k / 2)).filter (fun h ↦ Nat.Coprime h k),
          (z ^ h * (-1 : ℂ) ^ (n + M) + z⁻¹ ^ h) * (h : ℂ) ^ (n + M)‖
        ≤ ((R + (M : ℝ)) ^ M * (3 / 2 : ℝ) ^ n) * Z * ((k : ℝ) ^ R * (k : ℝ)⁻¹ ^ (n + M)) *
            (2 * (k : ℝ) * ((k / 2 : ℕ) : ℝ) ^ (n + M)) := by gcongr
    _ = ((R + (M : ℝ)) ^ M * Z * (k : ℝ) ^ R * (2 * (k : ℝ))) *
          ((3 / 2 : ℝ) ^ n * (((k / 2 : ℕ) : ℝ) * (k : ℝ)⁻¹) ^ (n + M)) := by rw [mul_pow]; ring
    _ ≤ ((R + (M : ℝ)) ^ M * Z * (k : ℝ) ^ R * (2 * (k : ℝ))) *
          ((3 / 2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n) := by gcongr
    _ = ((R + (M : ℝ)) ^ M * Z * (k : ℝ) ^ R * (2 * (k : ℝ))) * (3 / 4 : ℝ) ^ n := by
          rw [← mul_pow]; norm_num

/-- Global summability of the Apostol-type Möbius translation series at every $s \in \mathbb{C}$
whenever $z$ is a primitive $q$-th root of unity with $q \ge 2$ and $k = bq + 1$ ($b \ge 1$). -/
theorem summable_polylogMeromorphic_apostol_mobius_translation {z : ℂ} {q b k : ℕ}
    (hq : 2 ≤ q) (hz : IsPrimitiveRoot z q) (hb : 1 ≤ b) (hk : k = b * q + 1) (s : ℂ) :
    Summable fun m : ℕ ↦
      pochhammerCoeff m s * polylogMeromorphic (s + (m : ℂ)) z / (k : ℂ) ^ (s + (m : ℂ)) *
        ∑ h ∈ (Finset.Icc 1 (k / 2)).filter (fun h ↦ Nat.Coprime h k),
          (z ^ h * (-1 : ℂ) ^ m + z⁻¹ ^ h) * (h : ℂ) ^ m := by
  have hk_gt : 2 < k := by nlinarith
  obtain ⟨M, C, -, hbound⟩ := norm_apostolMobiusTerm_add_le hq hz hk_gt
    (by linarith [norm_nonneg s] : 0 ≤ ‖s‖ + 1)
  have hgeom : Summable fun n : ℕ ↦ C * (3 / 4 : ℝ) ^ n :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left C
  exact (summable_nat_add_iff M).mp
    ((hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ hbound n s (by simp)).of_norm)

private lemma differentiable_tsum_apostolMobiusTerm {z : ℂ} {q b k : ℕ} (hq : 2 ≤ q)
    (hz : IsPrimitiveRoot z q) (hb : 1 ≤ b) (hk : k = b * q + 1) :
    Differentiable ℂ (fun s : ℂ ↦ ∑' m : ℕ, apostolMobiusTerm z k m s) := by
  have hk_gt : 2 < k := by nlinarith
  intro s₀; let R : ℝ := ‖s₀‖ + 1
  obtain ⟨M, C, _, hbound⟩ := norm_apostolMobiusTerm_add_le hq hz hk_gt (by positivity : 0 ≤ R)
  have hgeom : Summable fun n : ℕ ↦ C * (3 / 4 : ℝ) ^ n :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left C
  have htail_diff := Complex.differentiableOn_tsum_of_summable_norm hgeom
    (fun n ↦ (differentiable_apostolMobiusTerm hq hz hk_gt (n + M)).differentiableOn)
    Metric.isOpen_ball hbound
  have hhead_diff : DifferentiableOn ℂ
      (fun s : ℂ ↦ ∑ m ∈ Finset.range M, apostolMobiusTerm z k m s) (Metric.ball 0 R) :=
    (Differentiable.fun_sum fun m _ ↦
      differentiable_apostolMobiusTerm hq hz hk_gt m).differentiableOn
  have hsum_eq : Set.EqOn (fun s : ℂ ↦ ∑' m : ℕ, apostolMobiusTerm z k m s)
      (fun s : ℂ ↦ (∑ m ∈ Finset.range M, apostolMobiusTerm z k m s) +
        ∑' n : ℕ, apostolMobiusTerm z k (n + M) s) (Metric.ball 0 R) := fun s _ ↦
    (summable_polylogMeromorphic_apostol_mobius_translation hq hz hb hk s).sum_add_tsum_nat_add
      M |>.symm
  exact ((hhead_diff.add htail_diff).congr hsum_eq).differentiableAt
    (Metric.isOpen_ball.mem_nhds (by simp [R]))

/-- Global analytic continuation of the Apostol-type Möbius translation formula to all
$s \in \mathbb{C}$ when $z$ is a primitive $q$-th root of unity ($q \ge 2$) and $k = bq + 1$
($b \ge 1$). -/
theorem polylogMeromorphic_apostol_mobius_translation_all {z : ℂ} {q b k : ℕ} (hq : 2 ≤ q)
    (hz : IsPrimitiveRoot z q) (hb : 1 ≤ b) (hk : k = b * q + 1) (s : ℂ) :
    ∑ d ∈ k.divisors,
        (ArithmeticFunction.moebius d : ℂ) / (d : ℂ) ^ s * polylogMeromorphic s (z ^ d) =
      (∑ h ∈ (Finset.Icc 1 (k / 2)).filter (fun h ↦ Nat.Coprime h k), z ^ h * (h : ℂ) ^ (-s)) +
        ∑' m : ℕ,
          pochhammerCoeff m s * polylogMeromorphic (s + (m : ℂ)) z / (k : ℂ) ^ (s + (m : ℂ)) *
            ∑ h ∈ (Finset.Icc 1 (k / 2)).filter (fun h ↦ Nat.Coprime h k),
              (z ^ h * (-1 : ℂ) ^ m + z⁻¹ ^ h) * (h : ℂ) ^ m := by
  have hk_gt : 2 < k := by nlinarith
  let L : ℂ → ℂ := fun w ↦ ∑ d ∈ k.divisors,
    (ArithmeticFunction.moebius d : ℂ) / (d : ℂ) ^ w * polylogMeromorphic w (z ^ d)
  let R : ℂ → ℂ := fun w ↦
    (∑ h ∈ (Finset.Icc 1 (k / 2)).filter (fun h ↦ Nat.Coprime h k), z ^ h * (h : ℂ) ^ (-w)) +
      ∑' m : ℕ, apostolMobiusTerm z k m w
  have hL_diff : Differentiable ℂ L := Differentiable.fun_sum fun d hd ↦ by
    have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_mem_divisors hd).ne'
    exact ((differentiable_const _).div (differentiable_id.const_cpow (Or.inl hd_ne))
      (fun _ ↦ Complex.cpow_ne_zero_iff.mpr (Or.inl hd_ne))).mul
      (differentiable_polylogMeromorphic hq
        (isPrimitiveRoot_pow_of_dvd hz hk (Nat.dvd_of_mem_divisors hd)))
  have hR_diff : Differentiable ℂ R :=
    (Differentiable.fun_sum fun h hh ↦ by
      have hh_pos : 0 < h := (Finset.mem_Icc.mp (Finset.mem_filter.mp hh).1).1
      exact (differentiable_const _).mul (differentiable_neg.const_cpow
        (Or.inl (Nat.cast_ne_zero.mpr (by omega))))).add
      (differentiable_tsum_apostolMobiusTerm hq hz hb hk)
  have hopen_re : IsOpen {w : ℂ | 1 < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have hev : L =ᶠ[𝓝 (2 : ℂ)] R := by
    filter_upwards [hopen_re.mem_nhds (by norm_num : (2 : ℂ) ∈ {w : ℂ | 1 < w.re})] with w hw
    have hL_eq : L w = ∑ d ∈ k.divisors,
        (ArithmeticFunction.moebius d : ℂ) / (d : ℂ) ^ w * Complex.polylog w (z ^ d) :=
      Finset.sum_congr rfl fun d hd ↦ by
        rw [polylogMeromorphic_eq_polylog (by omega : 1 ≤ q)
          (isPrimitiveRoot_pow_of_dvd hz hk (Nat.dvd_of_mem_divisors hd)) hw]
    have hR_eq : R w =
        (∑ h ∈ (Finset.Icc 1 (k / 2)).filter (fun h ↦ Nat.Coprime h k), z ^ h * (h : ℂ) ^ (-w)) +
          ∑' m : ℕ,
            pochhammerCoeff m w * Complex.polylog (w + (m : ℂ)) z / (k : ℂ) ^ (w + (m : ℂ)) *
              ∑ h ∈ (Finset.Icc 1 (k / 2)).filter (fun h ↦ Nat.Coprime h k),
                (z ^ h * (-1 : ℂ) ^ m + z⁻¹ ^ h) * (h : ℂ) ^ m :=
      congrArg (_ + ·) (tsum_congr fun m ↦ by
        have hwm : 1 < (w + (m : ℂ)).re := by
          simp only [Complex.add_re, Complex.natCast_re]; linarith [show (1 : ℝ) < w.re from hw]
        dsimp only [apostolMobiusTerm]
        rw [polylogMeromorphic_eq_polylog (by omega : 1 ≤ q) hz hwm])
    rw [hL_eq, polylog_apostol_mobius_translation hw hz hk hk_gt, ← hR_eq]
  exact (hL_diff.differentiableOn.analyticOnNhd isOpen_univ).eqOn_of_preconnected_of_eventuallyEq
    (hR_diff.differentiableOn.analyticOnNhd isOpen_univ) isPreconnected_univ
    (Set.mem_univ (2 : ℂ)) hev (Set.mem_univ s)

/-- `HasSum` form of the global analytic continuation of the Apostol-type Möbius translation
formula to all $s \in \mathbb{C}$ when $q \ge 2$. -/
theorem hasSum_polylogMeromorphic_apostol_mobius_translation_all {z : ℂ} {q b k : ℕ}
    (hq : 2 ≤ q) (hz : IsPrimitiveRoot z q) (hb : 1 ≤ b) (hk : k = b * q + 1) (s : ℂ) :
    HasSum
      (fun m : ℕ ↦
        pochhammerCoeff m s * polylogMeromorphic (s + (m : ℂ)) z / (k : ℂ) ^ (s + (m : ℂ)) *
          ∑ h ∈ (Finset.Icc 1 (k / 2)).filter (fun h ↦ Nat.Coprime h k),
            (z ^ h * (-1 : ℂ) ^ m + z⁻¹ ^ h) * (h : ℂ) ^ m)
      ((∑ d ∈ k.divisors,
          (ArithmeticFunction.moebius d : ℂ) / (d : ℂ) ^ s * polylogMeromorphic s (z ^ d)) -
        ∑ h ∈ (Finset.Icc 1 (k / 2)).filter (fun h ↦ Nat.Coprime h k),
          z ^ h * (h : ℂ) ^ (-s)) := by
  have heq := polylogMeromorphic_apostol_mobius_translation_all hq hz hb hk s
  rw [heq, add_sub_cancel_left]
  exact (summable_polylogMeromorphic_apostol_mobius_translation hq hz hb hk s).hasSum

private lemma isPrimitiveRoot_neg_one_two : IsPrimitiveRoot (-1 : ℂ) 2 := by
  refine ⟨by norm_num, fun l hl ↦ ?_⟩
  rcases Nat.even_or_odd l with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · exact ⟨m, by omega⟩
  · rw [pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul] at hl; norm_num at hl

/-- `HasSum` specialization of the globally analytically continued Apostol-type Möbius
translation formula at $z = -1$ and $k = 5$ for all $s \in \mathbb{C}$. -/
theorem hasSum_polylogMeromorphic_neg_one_five_all (s : ℂ) :
    HasSum
      (fun m : ℕ ↦
        2 * (pochhammerCoeff (2 * (m + 1)) s *
          polylogMeromorphic (s + (2 * (m + 1) : ℂ)) (-1) /
          (5 : ℂ) ^ (s + (2 * (m + 1) : ℂ)) * ((2 : ℂ) ^ (2 * (m + 1)) - 1)))
      (polylogMeromorphic s (-1) * (1 - (5 : ℂ) ^ (-s)) - ((2 : ℂ) ^ (-s) - 1)) := by
  have hsum := hasSum_polylogMeromorphic_apostol_mobius_translation_all le_rfl
    isPrimitiveRoot_neg_one_two (by omega : 1 ≤ 2) (by omega : (5 : ℕ) = 2 * 2 + 1) s
  have hcop5 : (Finset.Icc 1 (5 / 2)).filter (fun h ↦ Nat.Coprime h 5) = ({1, 2} : Finset ℕ) := by
    decide
  have hlhs : (∑ d ∈ (5 : ℕ).divisors,
      (ArithmeticFunction.moebius d : ℂ) / (d : ℂ) ^ s * polylogMeromorphic s ((-1 : ℂ) ^ d)) =
      polylogMeromorphic s (-1) * (1 - (5 : ℂ) ^ (-s)) := by
    rw [show (5 : ℕ).divisors = ({1, 5} : Finset ℕ) by decide,
      Finset.sum_pair (by decide : (1 : ℕ) ≠ 5), ArithmeticFunction.moebius_apply_one,
      ArithmeticFunction.moebius_apply_prime (by decide : Nat.Prime 5)]
    simp [Complex.one_cpow, Complex.cpow_neg]; ring
  have hcop_sum : (∑ h ∈ (Finset.Icc 1 (5 / 2)).filter (fun h ↦ Nat.Coprime h 5),
      (-1 : ℂ) ^ h * (h : ℂ) ^ (-s)) = (2 : ℂ) ^ (-s) - 1 := by
    rw [hcop5, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]; simp; ring
  rw [hlhs, hcop_sum] at hsum
  have hinj : Function.Injective (fun m : ℕ ↦ 2 * (m + 1)) := fun _ _ h ↦ by dsimp at h; omega
  refine ((hinj.hasSum_iff fun n hn ↦ ?_).mpr hsum).congr_fun fun m ↦ ?_
  · simp only [hcop5, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), Nat.cast_one, Nat.cast_ofNat]
    rcases Nat.even_or_odd n with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · rcases j with _ | j
      · simp
      · exact absurd ⟨j, by dsimp; omega⟩ hn
    · have hzero : ((-1 : ℂ) ^ 1 * (-1 : ℂ) ^ (2 * j + 1) + (-1 : ℂ)⁻¹ ^ 1) *
            (1 : ℂ) ^ (2 * j + 1) + ((-1 : ℂ) ^ 2 * (-1 : ℂ) ^ (2 * j + 1) + (-1 : ℂ)⁻¹ ^ 2) *
            (2 : ℂ) ^ (2 * j + 1) = 0 := by
        rw [pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul]; norm_num
      rw [hzero, mul_zero]
  · simp only [Function.comp_apply, hcop5, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2),
      Nat.cast_one, Nat.cast_ofNat]
    have hcoeff : ((-1 : ℂ) ^ 1 * (-1 : ℂ) ^ (2 * (m + 1)) + (-1 : ℂ)⁻¹ ^ 1) *
          (1 : ℂ) ^ (2 * (m + 1)) + ((-1 : ℂ) ^ 2 * (-1 : ℂ) ^ (2 * (m + 1)) + (-1 : ℂ)⁻¹ ^ 2) *
          (2 : ℂ) ^ (2 * (m + 1)) = 2 * ((2 : ℂ) ^ (2 * (m + 1)) - 1) := by
      rw [pow_mul, neg_one_sq, one_pow]; norm_num; ring
    rw [hcoeff, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]; ring

/-- Globally valid specialization of the Apostol-type Möbius translation formula at $z = -1$ and
$k = 5$ for all $s \in \mathbb{C}$:
$\mathrm{Li}_{-1}(s)(1 - 5^{-s}) = (2^{-s} - 1) +
2\sum_{m \ge 1} \frac{P_{2m}(s)\mathrm{Li}_{-1}(s+2m)}{5^{s+2m}}(2^{2m} - 1)$. -/
theorem polylogMeromorphic_neg_one_five_all (s : ℂ) :
    polylogMeromorphic s (-1) * (1 - (5 : ℂ) ^ (-s)) =
      ((2 : ℂ) ^ (-s) - 1) +
        2 * ∑' m : ℕ,
          pochhammerCoeff (2 * (m + 1)) s * polylogMeromorphic (s + (2 * (m + 1) : ℂ)) (-1) /
            (5 : ℂ) ^ (s + (2 * (m + 1) : ℂ)) * ((2 : ℂ) ^ (2 * (m + 1)) - 1) := by
  have ht := (hasSum_polylogMeromorphic_neg_one_five_all s).tsum_eq
  rw [tsum_mul_left] at ht
  linear_combination ht.symm

/-! ### Unfiltered Half-Range Translation Formula -/

private lemma sum_Icc_sub_one_pow_mul_lerchPhi {s z : ℂ} {q b k : ℕ} (hs : 1 < s.re)
    (hq : 1 ≤ q) (hz : IsPrimitiveRoot z q) (hk : k = b * q + 1) :
    (∑ h ∈ Finset.Icc 1 (k - 1), z ^ h * lerchPhi s ((h : ℝ) / (k : ℝ)) z) =
      ((k : ℂ) ^ s - 1) * Complex.polylog s z := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk_cne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hz_norm : ‖z‖ = 1 := norm_eq_one_of_isPrimitiveRoot hq hz
  have hzk : z ^ k = z := pow_eq_self_of_isPrimitiveRoot hz hk
  have hmult := lerchPhi_nat_mul hs (a := 1 / (k : ℝ)) (k := k) (by positivity) hz_norm.le
    (by omega)
  rw [mul_one_div_cancel hk_ne, hzk] at hmult
  have hmul_k := congrArg (fun w : ℂ ↦ (k : ℂ) ^ s * (z * w)) hmult
  have hks_inv : (k : ℂ) ^ s * (z * ((k : ℂ) ^ (-s) * ∑ i ∈ Finset.range k,
      z ^ i * lerchPhi s ((i : ℝ) / (k : ℝ) + 1 / (k : ℝ)) z)) =
      ∑ i ∈ Finset.range k,
        z ^ (i + 1) * lerchPhi s (((i + 1 : ℕ) : ℝ) / (k : ℝ)) z := by
    rw [mul_left_comm z ((k : ℂ) ^ (-s)), ← mul_assoc ((k : ℂ) ^ s),
      ← Complex.cpow_add _ _ hk_cne, add_neg_cancel, Complex.cpow_zero, one_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [← mul_assoc, mul_comm z (z ^ i), ← pow_succ,
        show (i : ℝ) / (k : ℝ) + 1 / (k : ℝ) = ((i + 1 : ℕ) : ℝ) / (k : ℝ) by push_cast; ring]
  have hsplit : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
    ext h; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hk_not_mem : k ∉ Finset.Icc 1 (k - 1) := by
    simp only [Finset.mem_Icc, not_and, not_le]; intro _; omega
  have htot : (k : ℂ) ^ s * Complex.polylog s z = Complex.polylog s z +
      ∑ h ∈ Finset.Icc 1 (k - 1), z ^ h * lerchPhi s ((h : ℝ) / (k : ℝ)) z := by
    calc
      (k : ℂ) ^ s * Complex.polylog s z = (k : ℂ) ^ s * (z * lerchPhi s 1 z) := by
            rw [mul_lerchPhi_one]
      _ = ∑ i ∈ Finset.range k, z ^ (i + 1) * lerchPhi s (((i + 1 : ℕ) : ℝ) / (k : ℝ)) z := by
            rw [hmul_k, hks_inv]
      _ = ∑ h ∈ Finset.Icc 1 k, z ^ h * lerchPhi s ((h : ℝ) / (k : ℝ)) z :=
            (sum_Icc_one_eq_sum_range k (fun h ↦ z ^ h * lerchPhi s ((h : ℝ) / (k : ℝ)) z)).symm
      _ = Complex.polylog s z + ∑ h ∈ Finset.Icc 1 (k - 1),
            z ^ h * lerchPhi s ((h : ℝ) / (k : ℝ)) z := by
            rw [hsplit, Finset.sum_insert hk_not_mem, hzk, div_self hk_ne, mul_lerchPhi_one]
  linear_combination -htot

private lemma sum_Icc_half_add_reflect {k : ℕ} (hk : 2 ≤ k) (f : ℕ → ℂ) :
    (∑ h ∈ Finset.Icc 1 (k / 2), f h) + (∑ h ∈ Finset.Icc 1 (k / 2), f (k - h)) =
      (∑ h ∈ Finset.Icc 1 (k - 1), f h) + ((1 + (-1 : ℂ) ^ k) / 2) * f (k / 2) := by
  have hrefl : (∑ h ∈ Finset.Icc 1 (k / 2), f (k - h)) =
      ∑ h ∈ Finset.Icc (k - k / 2) (k - 1), f h :=
    Finset.sum_bij (fun h _ ↦ k - h)
      (fun h hh ↦ by rw [Finset.mem_Icc] at hh ⊢; omega)
      (fun h₁ hh₁ h₂ hh₂ heq ↦ by rw [Finset.mem_Icc] at hh₁ hh₂; omega)
      (fun h hh ↦ ⟨k - h, Finset.mem_Icc.mpr (by rw [Finset.mem_Icc] at hh; omega),
        by rw [Finset.mem_Icc] at hh; omega⟩)
      (fun _ _ ↦ rfl)
  rw [hrefl]
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hm : 1 ≤ m := by omega
    have hsign : (1 + (-1 : ℂ) ^ (m + m)) / 2 = 1 := by
      rw [show m + m = 2 * m by omega, pow_mul, neg_one_sq, one_pow]; norm_num
    rw [show (m + m) / 2 = m by omega, show m + m - m = m by omega, hsign, one_mul,
      show Finset.Icc m (m + m - 1) = insert m (Finset.Icc (m + 1) (m + m - 1)) by
        ext h; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp only [Finset.mem_Icc, not_and, not_le]; omega)]
    have hpart : (∑ h ∈ Finset.Icc 1 m, f h) + ∑ h ∈ Finset.Icc (m + 1) (m + m - 1), f h =
        ∑ h ∈ Finset.Icc 1 (m + m - 1), f h := by
      rw [← Finset.sum_union (Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
        rw [Finset.mem_Icc] at hx1 hx2; omega)]
      congr 1; ext h; simp only [Finset.mem_union, Finset.mem_Icc]; omega
    linear_combination hpart
  · have hsign : (1 + (-1 : ℂ) ^ (2 * m + 1)) / 2 = 0 := by
      rw [pow_add, pow_mul, neg_one_sq, one_pow, pow_one]; norm_num
    rw [show (2 * m + 1) / 2 = m by omega, show 2 * m + 1 - m = m + 1 by omega, hsign, zero_mul,
      add_zero, show 2 * m + 1 - 1 = 2 * m by omega,
      ← Finset.sum_union (Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
        rw [Finset.mem_Icc] at hx1 hx2; omega)]
    congr 1; ext h; simp only [Finset.mem_union, Finset.mem_Icc]; omega

/-- `HasSum` form of the unfiltered half-range translation formula for $\mathrm{Li}_z(s)$ on
$\mathrm{Re}(s) > 1$ when $k = bq + 1 \ge 2$. -/
theorem hasSum_polylog_half_range_translation {s z : ℂ} {q b k : ℕ} (hs : 1 < s.re) (hq : 1 ≤ q)
    (hz : IsPrimitiveRoot z q) (hb : 1 ≤ b) (hk : k = b * q + 1) :
    HasSum
      (fun m : ℕ ↦
        pochhammerCoeff m s * Complex.polylog (s + (m : ℂ)) z / (k : ℂ) ^ (s + (m : ℂ)) *
          ∑ h ∈ Finset.Icc 1 (k / 2), (z ^ h * (-1 : ℂ) ^ m + z⁻¹ ^ h) * (h : ℂ) ^ m)
      (Complex.polylog s z * (1 - 1 / (k : ℂ) ^ s) +
        ((1 + (-1 : ℂ) ^ k) / (2 * (k : ℂ) ^ s)) * z ^ (k / 2) * lerchPhi s (1 / 2) z -
        ∑ h ∈ Finset.Icc 1 (k / 2), z ^ h * (h : ℂ) ^ (-s)) := by
  have hk2 : 2 ≤ k := by nlinarith
  have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hks_ne : (k : ℂ) ^ s ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hk_ne)
  let S := Finset.Icc 1 (k / 2)
  have hS : ∀ h ∈ S, 1 ≤ h ∧ h < k := fun h hh ↦ by
    rw [Finset.mem_Icc] at hh; exact ⟨hh.1, by omega⟩
  have hsum := hasSum_half_shift_add hs hq hz hk S hS
  have hcombine := sum_Icc_half_add_reflect hk2 (fun h ↦ z ^ h * lerchPhi s ((h : ℝ) / (k : ℝ)) z)
  rw [sum_Icc_sub_one_pow_mul_lerchPhi hs hq hz hk] at hcombine
  rw [hcombine] at hsum
  have htarget : (((k : ℂ) ^ s - 1) * Complex.polylog s z +
      ((1 + (-1 : ℂ) ^ k) / 2) * (z ^ (k / 2) * lerchPhi s (((k / 2 : ℕ) : ℝ) / (k : ℝ)) z)) /
      (k : ℂ) ^ s - ∑ h ∈ S, z ^ h * (h : ℂ) ^ (-s) =
      Complex.polylog s z * (1 - 1 / (k : ℂ) ^ s) +
        ((1 + (-1 : ℂ) ^ k) / (2 * (k : ℂ) ^ s)) * z ^ (k / 2) * lerchPhi s (1 / 2) z -
        ∑ h ∈ S, z ^ h * (h : ℂ) ^ (-s) := by
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hdiv_half : (((m + m) / 2 : ℕ) : ℝ) / ((m + m : ℕ) : ℝ) = 1 / 2 := by
        rw [show (m + m) / 2 = m by omega]; push_cast; field_simp [hm_ne]; ring
      rw [hdiv_half]; field_simp [hks_ne]
    · have hzero : (1 + (-1 : ℂ) ^ (2 * m + 1)) = 0 := by
        rw [pow_add, pow_mul, neg_one_sq, one_pow, pow_one]; norm_num
      rw [hzero]; simp only [zero_div, zero_mul, add_zero]; field_simp [hks_ne]
  rwa [htarget] at hsum

/-- Unfiltered half-range translation formula for $\mathrm{Li}_z(s)$ on $\mathrm{Re}(s) > 1$ when
$z$ is a primitive $q$-th root of unity ($q \ge 1$) and $k = bq + 1$ ($b \ge 1$). -/
theorem polylog_half_range_translation {s z : ℂ} {q b k : ℕ} (hs : 1 < s.re) (hq : 1 ≤ q)
    (hz : IsPrimitiveRoot z q) (hb : 1 ≤ b) (hk : k = b * q + 1) :
    Complex.polylog s z * (1 - 1 / (k : ℂ) ^ s) +
        ((1 + (-1 : ℂ) ^ k) / (2 * (k : ℂ) ^ s)) * z ^ (k / 2) * lerchPhi s (1 / 2) z =
      (∑ h ∈ Finset.Icc 1 (k / 2), z ^ h * (h : ℂ) ^ (-s)) +
        ∑' m : ℕ,
          pochhammerCoeff m s * Complex.polylog (s + (m : ℂ)) z / (k : ℂ) ^ (s + (m : ℂ)) *
            ∑ h ∈ Finset.Icc 1 (k / 2), (z ^ h * (-1 : ℂ) ^ m + z⁻¹ ^ h) * (h : ℂ) ^ m :=
  eq_add_of_sub_eq' (hasSum_polylog_half_range_translation hs hq hz hb hk).tsum_eq.symm

end Papers.arxiv_2601_02921
