module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gargi Mukherjee, "Parity of parts and
   excludant statistics in partitions", arXiv:2603.13915v1, https://arxiv.org/abs/2603.13915.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Asymptotics.Tauberian.Ingham
public import PaperLib.Analysis.QCalculus.QBinomial
public import PaperLib.Analysis.QCalculus.QGauss
public import PaperLib.NumberTheory.QSeries.EtaAsymptotics
public import Papers.arxiv_2603_13915.EulerProducts

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Preliminary $q$-Series Lemmas and Tauberian Asymptotics

Formalizes the preliminary $q$-series identities and Tauberian/eta asymptotics from Section 2
(`\label{sec1}`) of `arXiv:2603.13915v1`:

## Main declarations

- `cauchy_qBinomial` (`\label{Cauchy}`) and `cauchy_literal_false` (disproof of the `(aq; q)_n`
  typo in `MexNew6.tex`, line 469).
- `gauss_square_identity` (`\label{Gauss1}`) and `gauss_triangular_identity` (`\label{Gauss}`).
- `heine_transform` (`\label{hypg_tran_formula}`).
- `ingham_tauberian` (`\label{ingham}`), `rademacher_euler_asymp` (`\label{eqn1}`), and
  `a1_stolz_asymp` (`\label{A1(q)asymp}` in Stolz sectors).

## Source correspondence

Corresponds to Section 2 (`\label{sec1}`) and equations `\label{Cauchy}`--`\label{A1(q)asymp}`
of `MexNew6.tex` (`arXiv:2603.13915v1`).

## Formalization notes

- Lemma `\label{Cauchy}` writes `(aq; q)_n` on the left-hand side with `(at; q)_∞` on the
  right-hand side; disproved in `cauchy_literal_false`.
- Proposition `\label{ingham}` omits the Stolz-sector uniformity hypothesis required for Ingham's
  Tauberian theorem (witnessed by `Asymptotics.inghamCounterexample`).
-/

public section

open Filter Finset Complex
open scoped Topology Asymptotics

namespace Papers.arxiv_2603_13915

/-! ### 1. Section 2 $q$-Series Identities (`\label{Cauchy}`--`\label{hypg_tran_formula}`) -/

/-- **Lemma `\label{Cauchy}` (Cauchy's $q$-binomial theorem)**:
for `‖q‖ < 1` and `‖t‖ < 1`,
$\sum_{n=0}^{\infty} \frac{(a; q)_n t^n}{(q; q)_n} = \frac{(at; q)_\infty}{(t; q)_\infty}$. -/
theorem cauchy_qBinomial (a : ℂ) {q t : ℂ} (hq : ‖q‖ < 1) (ht : ‖t‖ < 1) :
    (∑' n : ℕ, TauCeti.qPochhammer a q n / TauCeti.qPochhammer q q n * t ^ n) =
      TauCeti.qPochhammerInf (a * t) q / TauCeti.qPochhammerInf t q :=
  QCalculus.tsum_qBinomial a hq ht

/-- Disproof of the literal `(aq; q)_n` typo in Lemma `\label{Cauchy}` (`MexNew6.tex`, line 469):
at `a = 1`, `q = 1 / 2`, `t = 1 / 2`, the stated left-hand side with `(aq; q)_n` equals `2`,
whereas `(at; q)_∞ / (t; q)_∞ = 1`. -/
theorem cauchy_literal_false :
    ∃ a q t : ℂ, ‖q‖ < 1 ∧ ‖t‖ < 1 ∧
      (∑' n : ℕ, TauCeti.qPochhammer (a * q) q n / TauCeti.qPochhammer q q n * t ^ n) ≠
        TauCeti.qPochhammerInf (a * t) q / TauCeti.qPochhammerInf t q := by
  refine ⟨1, 1 / 2, 1 / 2, by norm_num, by norm_num, ?_⟩
  have h1 : (∑' n : ℕ, TauCeti.qPochhammer ((1 : ℂ) * (1 / 2)) (1 / 2) n /
      TauCeti.qPochhammer (1 / 2) (1 / 2) n * (1 / 2) ^ n) = 2 := by
    have hq : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
    have hcongr : (fun n : ℕ ↦ TauCeti.qPochhammer ((1 : ℂ) * (1 / 2)) (1 / 2) n /
        TauCeti.qPochhammer (1 / 2) (1 / 2) n * (1 / 2) ^ n) =
        fun n : ℕ ↦ (1 / 2 : ℂ) ^ n := by
      ext n
      rw [one_mul, div_self, one_mul]
      rw [TauCeti.qPochhammer_ne_zero_iff]
      intro k _ heq
      have hn := congrArg norm heq
      rw [norm_one, norm_mul, norm_pow] at hn
      have : ‖(1 / 2 : ℂ)‖ ^ k ≤ 1 := pow_le_one₀ (norm_nonneg _) (by norm_num)
      norm_num at hn this
      linarith
    rw [hcongr, tsum_geometric_of_norm_lt_one hq]
    norm_num
  have h2 : TauCeti.qPochhammerInf ((1 : ℂ) * (1 / 2)) (1 / 2) /
      TauCeti.qPochhammerInf (1 / 2) (1 / 2) = 1 := by
    rw [one_mul, div_self]
    exact TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one (by norm_num) (by norm_num)
  rw [h1, h2]
  norm_num

/-- **Equation `\label{Gauss1}` (Gauss's square theta identity)**:
for `‖q‖ < 1`, $\sum_{n \in \mathbb{Z}} (-1)^n q^{n^2} = \frac{(q; q)_\infty}{(-q; q)_\infty}$. -/
theorem gauss_square_identity {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℤ, (-1 : ℂ) ^ n * q ^ (n.natAbs ^ 2)) =
      TauCeti.qPochhammerInf q q / TauCeti.qPochhammerInf (-q) q := by
  by_cases hq0 : q = 0
  · subst hq0
    rw [TauCeti.qPochhammerInf_zero_right, TauCeti.qPochhammerInf_zero_right]
    rw [tsum_eq_single (0 : ℤ)]
    · norm_num
    · intro n hn
      have hpos : 0 < n.natAbs ^ 2 := by positivity
      simp [zero_pow hpos.ne']
  · have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; nlinarith [norm_nonneg q]
    have hjtp := QCalculus.tsum_jacobi_triple_product (q := q ^ 2) (z := q) hq2 hq0
    have hlhs : (∑' n : ℤ, (-1 : ℂ) ^ n * (q ^ 2) ^ (n * (n - 1) / 2) * q ^ n) =
        ∑' n : ℤ, (-1 : ℂ) ^ n * q ^ (n.natAbs ^ 2) := by
      refine tsum_congr fun n ↦ ?_
      rw [mul_assoc]
      congr 1
      have hdiv : (2 : ℤ) ∣ n * (n - 1) := by
        rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · exact ⟨k * (2 * k - 1), by ring⟩
        · exact ⟨(2 * k + 1) * k, by ring⟩
      rw [← zpow_natCast q 2, ← zpow_mul, ← zpow_add₀ hq0]
      have hexp : ((2 : ℕ) : ℤ) * (n * (n - 1) / 2) + n = (n.natAbs ^ 2 : ℕ) := by
        have hmul := Int.mul_ediv_cancel' hdiv
        have habs : ((n.natAbs ^ 2 : ℕ) : ℤ) = n ^ 2 := by
          rw [Nat.cast_pow, Int.natAbs_sq]
        have h2 : ((2 : ℕ) : ℤ) = 2 := rfl
        rw [h2]
        linarith [show n * (n - 1) + n = n ^ 2 by ring]
      rw [hexp, zpow_natCast]
    rw [hlhs] at hjtp
    have hqdiv : q ^ 2 / q = q := by field_simp [hq0]
    rw [hqdiv] at hjtp
    rw [hjtp]
    have heuler := euler_qPochhammerInf_identity hq
    have hsplit := qPochhammerInf_odd_mul_even hq
    have hne : TauCeti.qPochhammerInf (-q) q ≠ 0 :=
      TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq (by simpa using hq)
    field_simp [hne]
    calc TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) * TauCeti.qPochhammerInf q (q ^ 2) ^ 2 *
          TauCeti.qPochhammerInf (-q) q
        = (TauCeti.qPochhammerInf q (q ^ 2) * TauCeti.qPochhammerInf (q ^ 2) (q ^ 2)) *
            (TauCeti.qPochhammerInf (-q) q * TauCeti.qPochhammerInf q (q ^ 2)) := by ring
      _ = TauCeti.qPochhammerInf q q * 1 := by rw [← hsplit, heuler]
      _ = TauCeti.qPochhammerInf q q := mul_one _

/-- **Equation `\label{Gauss}` (Gauss's triangular theta identity)**:
for `‖q‖ < 1`, $\sum_{n=0}^{\infty} q^{n(n+1)/2} = \frac{(q^2; q^2)_\infty}{(q; q^2)_\infty}$. -/
theorem gauss_triangular_identity {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, q ^ (n * (n + 1) / 2)) =
      TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) / TauCeti.qPochhammerInf q (q ^ 2) := by
  by_cases hq0 : q = 0
  · subst hq0
    rw [show (0 : ℂ) ^ 2 = 0 by ring, TauCeti.qPochhammerInf_zero_left, div_one]
    rw [tsum_eq_single 0]
    · simp
    · intro n hn
      have hpos : 0 < n * (n + 1) / 2 := by
        have h1 : 1 ≤ n := Nat.pos_of_ne_zero hn
        have : 2 ≤ n * (n + 1) := by nlinarith
        omega
      simp [zero_pow hpos.ne']
  · have hjtp := QCalculus.tsum_jacobi_triple_product_pos (q := q) (z := q) hq hq0
    have hsum_z : Summable fun n : ℤ ↦ q ^ (n * (n - 1) / 2) * q ^ n := by
      have h := QCalculus.summable_norm_jacobi_triple_product (q := q) (z := q) hq hq0
      refine Summable.of_norm (h.congr fun n ↦ ?_)
      simp
    have hsplit_z : (∑' n : ℤ, q ^ (n * (n - 1) / 2) * q ^ n) =
        2 * ∑' n : ℕ, q ^ (n * (n + 1) / 2) := by
      rw [tsum_of_nat_of_neg_add_one (f := fun n : ℤ ↦ q ^ (n * (n - 1) / 2) * q ^ n)
        (hsum_z.comp_injective Int.ofNat_injective)
        (hsum_z.comp_injective fun a b h ↦ by omega)]
      have hpos_eq : ∀ n : ℕ, q ^ ((n : ℤ) * ((n : ℤ) - 1) / 2) * q ^ (n : ℤ) =
          q ^ (n * (n + 1) / 2) := by
        intro n
        rw [← zpow_add₀ hq0]
        have hdiv : (2 : ℤ) ∣ (n : ℤ) * ((n : ℤ) - 1) := by
          rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
          · exact ⟨(k : ℤ) * (2 * k - 1), by push_cast; ring⟩
          · exact ⟨(2 * (k : ℤ) + 1) * k, by push_cast; ring⟩
        have hdiv2 : 2 ∣ n * (n + 1) := Nat.even_mul_succ_self n |>.two_dvd
        have hexp : (n : ℤ) * ((n : ℤ) - 1) / 2 + (n : ℤ) = ((n * (n + 1) / 2 : ℕ) : ℤ) := by
          have h1 := Int.mul_ediv_cancel' hdiv
          have h2 : (2 : ℤ) * ((n * (n + 1) / 2 : ℕ) : ℤ) = (n : ℤ) * ((n : ℤ) + 1) := by
            exact_mod_cast Nat.mul_div_cancel' hdiv2
          linarith
        rw [hexp, zpow_natCast]
      have hneg_eq : ∀ n : ℕ,
          q ^ ((-(n + 1 : ℕ) : ℤ) * ((-(n + 1 : ℕ) : ℤ) - 1) / 2) * q ^ (-(n + 1 : ℕ) : ℤ) =
            q ^ (n * (n + 1) / 2) := by
        intro n
        rw [← zpow_add₀ hq0]
        have hdiv : (2 : ℤ) ∣ (-(n + 1 : ℕ) : ℤ) * ((-(n + 1 : ℕ) : ℤ) - 1) := by
          rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
          · exact ⟨(2 * (k : ℤ) + 1) * (k + 1), by push_cast; ring⟩
          · exact ⟨((k : ℤ) + 1) * (2 * k + 3), by push_cast; ring⟩
        have hdiv2 : 2 ∣ n * (n + 1) := Nat.even_mul_succ_self n |>.two_dvd
        have hexp : (-(n + 1 : ℕ) : ℤ) * ((-(n + 1 : ℕ) : ℤ) - 1) / 2 + (-(n + 1 : ℕ) : ℤ) =
            ((n * (n + 1) / 2 : ℕ) : ℤ) := by
          have h1 := Int.mul_ediv_cancel' hdiv
          have h2 : (2 : ℤ) * ((n * (n + 1) / 2 : ℕ) : ℤ) = (n : ℤ) * ((n : ℤ) + 1) := by
            exact_mod_cast Nat.mul_div_cancel' hdiv2
          have hquad : (-(n + 1 : ℕ) : ℤ) * ((-(n + 1 : ℕ) : ℤ) - 1) +
              2 * (-(n + 1 : ℕ) : ℤ) = (n : ℤ) * ((n : ℤ) + 1) := by
            push_cast; ring
          linarith
        rw [hexp, zpow_natCast]
      have hneg_eq' : ∀ n : ℕ,
          q ^ (-(↑n + 1 : ℤ) * (-(↑n + 1 : ℤ) - 1) / 2) * q ^ (-(↑n + 1 : ℤ)) =
            q ^ (n * (n + 1) / 2) := by
        intro n
        simpa [Nat.cast_add, Nat.cast_one] using hneg_eq n
      simp_rw [hpos_eq, hneg_eq']
      ring
    rw [hsplit_z] at hjtp
    have hneg1 : TauCeti.qPochhammerInf (-q / q) q = 2 * TauCeti.qPochhammerInf (-q) q := by
      rw [show -q / q = -1 by field_simp [hq0]]
      rw [TauCeti.qPochhammerInf_eq_mul_shift hq (-1)]
      norm_num
    rw [hneg1] at hjtp
    have hsq := QCalculus.qPochhammerInf_sq_eq_mul_neg q hq
    have heuler := euler_qPochhammerInf_identity hq
    have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; nlinarith [norm_nonneg q]
    have hne : TauCeti.qPochhammerInf q (q ^ 2) ≠ 0 :=
      TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq
    apply mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0)
    rw [hjtp]
    field_simp [hne]
    calc TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf (-q) q ^ 2 *
          TauCeti.qPochhammerInf q (q ^ 2)
        = (TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf (-q) q) *
            (TauCeti.qPochhammerInf (-q) q * TauCeti.qPochhammerInf q (q ^ 2)) := by ring
      _ = TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) * 1 := by rw [← hsq, heuler]
      _ = TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) := mul_one _

/-- **Lemma `\label{hypg_tran_formula}` (Heine's first transformation)**. -/
theorem heine_transform (a : ℂ) {b c q z : ℂ} (hq : ‖q‖ < 1) (hz : ‖z‖ < 1) (hb : ‖b‖ < 1)
    (hb0 : b ≠ 0) (hc : ∀ k : ℕ, c * q ^ k ≠ 1) (haz : ∀ k : ℕ, a * z * q ^ k ≠ 1) :
    QCalculus.phi21 a b c q z =
      (TauCeti.qPochhammerInf b q * TauCeti.qPochhammerInf (a * z) q) /
        (TauCeti.qPochhammerInf c q * TauCeti.qPochhammerInf z q) *
        QCalculus.phi21 (c / b) z (a * z) q b :=
  QCalculus.heine_first_transform a hq hz hb hb0 hc haz

/-! ### 2. Tauberian Theorem (`\label{ingham}`) and Dedekind Eta / $A_1$ Asymptotics -/

/-- **Proposition `\label{ingham}` (Ingham's Tauberian Theorem, power-series form)**:
re-exports `Asymptotics.isEquivalent_of_stolz_powerSeries_exp_inv` with the required Stolz-sector
uniformity hypothesis (the real-axis-only statement in `MexNew6.tex` is disproved by
`Asymptotics.inghamCounterexample`). -/
theorem ingham_tauberian
    {R : ℕ → ℝ} (hR_nonneg : ∀ n, 0 ≤ R n) (hR_mono : Monotone R)
    (hR_sum : ∀ r ∈ Set.Ioo (0 : ℝ) 1, Summable fun n : ℕ ↦ R n * r ^ n)
    {ρ τ ξ : ℝ} (hρ : 0 < ρ) (hξ : 0 < ξ)
    (hT : ∀ Δ > 0,
      (fun z : ℂ ↦ ∑' n : ℕ, (R n : ℂ) * (Complex.exp (-z)) ^ n)
        ~[𝓝[Asymptotics.stolzSector Δ] 0]
      (fun z : ℂ ↦ (ρ : ℂ) * z ^ (τ : ℂ) * Complex.exp ((ξ : ℂ) / z))) :
    R ~[atTop] fun n : ℕ ↦
      ρ * ξ ^ ((2 * τ + 1) / 4) / (2 * Real.sqrt Real.pi * (n : ℝ) ^ ((2 * τ + 3) / 4)) *
        Real.exp (2 * Real.sqrt (ξ * n)) :=
  Asymptotics.isEquivalent_of_stolz_powerSeries_exp_inv hR_nonneg hR_mono hR_sum hρ hξ hT

/-- **Equation `\label{eqn1}` (Rademacher's asymptotic for Euler's function)**:
$\frac{1}{(e^{-t}; e^{-t})_\infty} \sim \sqrt{\frac{t}{2\pi}} e^{\pi^2 / (6t)}$ as $t \to 0^+$. -/
theorem rademacher_euler_asymp :
    (fun t : ℝ ↦ (TauCeti.qPochhammerInf (Real.exp (-t)) (Real.exp (-t)))⁻¹) ~[𝓝[>] (0 : ℝ)]
      (fun t : ℝ ↦ Real.sqrt (t / (2 * Real.pi)) * Real.exp (Real.pi ^ 2 / (6 * t))) :=
  QSeries.isEquivalent_inv_qPochhammerInf_exp_neg

/-- **Equation `\label{A1(q)asymp}` in Stolz sectors**:
$A_1(e^{-z}) = \frac{(-e^{-z}; e^{-2z})_\infty}{(e^{-2z}; e^{-2z})_\infty} \sim
\frac{1}{\sqrt{\pi}} z^{1/2} e^{\pi^2 / (8z)}$ as $z \to 0$ inside any Stolz sector
$\Sigma_\Delta$ ($\Delta > 0$). -/
theorem a1_stolz_asymp {Δ : ℝ} (hΔ : 0 < Δ) :
    (fun z : ℂ ↦
      TauCeti.qPochhammerInf (-Complex.exp (-z)) (Complex.exp (-z) ^ 2) /
        TauCeti.qPochhammerInf (Complex.exp (-z) ^ 2) (Complex.exp (-z) ^ 2))
    ~[𝓝[Asymptotics.stolzSector Δ] 0]
    (fun z : ℂ ↦
      ((1 / Real.sqrt Real.pi : ℝ) : ℂ) * z ^ ((1 / 2 : ℝ) : ℂ) *
        Complex.exp (((Real.pi ^ 2 / 8 : ℝ) : ℂ) / z)) := by
  have h1 := QSeries.isEquivalent_inv_qPochhammerInf_cexp_neg_mul_stolz hΔ (c := 1) one_pos
  have h2 := QSeries.isEquivalent_qPochhammerInf_cexp_neg_mul_stolz hΔ (c := 2) two_pos
  have h4 := QSeries.isEquivalent_inv_qPochhammerInf_cexp_neg_mul_stolz hΔ (c := 4) (by norm_num)
  have hprod := (h2.mul h1).mul h4
  have hlhs : (fun z : ℂ ↦
      TauCeti.qPochhammerInf (Complex.exp (-((2 : ℝ) : ℂ) * z))
          (Complex.exp (-((2 : ℝ) : ℂ) * z)) *
        (TauCeti.qPochhammerInf (Complex.exp (-((1 : ℝ) : ℂ) * z))
          (Complex.exp (-((1 : ℝ) : ℂ) * z)))⁻¹ *
        (TauCeti.qPochhammerInf (Complex.exp (-((4 : ℝ) : ℂ) * z))
          (Complex.exp (-((4 : ℝ) : ℂ) * z)))⁻¹)
      =ᶠ[𝓝[Asymptotics.stolzSector Δ] (0 : ℂ)]
      (fun z : ℂ ↦
        TauCeti.qPochhammerInf (-Complex.exp (-z)) (Complex.exp (-z) ^ 2) /
          TauCeti.qPochhammerInf (Complex.exp (-z) ^ 2) (Complex.exp (-z) ^ 2)) := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hre : 0 < z.re := hz.1
    have hq : ‖Complex.exp (-z)‖ < 1 := by
      rw [Complex.norm_exp, Complex.neg_re, Real.exp_lt_one_iff]
      linarith
    have h2eq : Complex.exp (-((2 : ℝ) : ℂ) * z) = Complex.exp (-z) ^ 2 := by
      rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have h1eq : Complex.exp (-((1 : ℝ) : ℂ) * z) = Complex.exp (-z) := by
      congr 1; push_cast; ring
    have h4eq : Complex.exp (-((4 : ℝ) : ℂ) * z) = Complex.exp (-z) ^ 4 := by
      rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    rw [h2eq, h1eq, h4eq, qPochhammerInf_neg_odd_div_even_eq hq]
    ring
  have hrhs : (fun z : ℂ ↦
      (((2 : ℂ) * z / (2 * (Real.pi : ℂ))) ^ ((1 : ℂ) / 2) *
          Complex.exp ((Real.pi : ℂ) ^ 2 / (6 * (2 : ℂ) * z)))⁻¹ *
        (((1 : ℂ) * z / (2 * (Real.pi : ℂ))) ^ ((1 : ℂ) / 2) *
          Complex.exp ((Real.pi : ℂ) ^ 2 / (6 * (1 : ℂ) * z))) *
        (((4 : ℂ) * z / (2 * (Real.pi : ℂ))) ^ ((1 : ℂ) / 2) *
          Complex.exp ((Real.pi : ℂ) ^ 2 / (6 * (4 : ℂ) * z))))
      =ᶠ[𝓝[Asymptotics.stolzSector Δ] (0 : ℂ)]
      (fun z : ℂ ↦
        ((1 / Real.sqrt Real.pi : ℝ) : ℂ) * z ^ ((1 / 2 : ℝ) : ℂ) *
          Complex.exp (((Real.pi ^ 2 / 8 : ℝ) : ℂ) / z)) := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hre : 0 < z.re := hz.1
    have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
    have hzne : z ≠ 0 := fun h ↦ by simp [h] at hre
    have hcpow_pos : ∀ c : ℝ, 0 < c →
        ((c : ℂ) * z) ^ ((1 : ℂ) / 2) = ((Real.sqrt c : ℝ) : ℂ) * z ^ ((1 : ℂ) / 2) := by
      intro c hc
      have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
      have hmul : ((c : ℂ) * z) ^ ((1 : ℂ) / 2) = (c : ℂ) ^ ((1 : ℂ) / 2) * z ^ ((1 : ℂ) / 2) := by
        rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hc' hzne), Complex.log_ofReal_mul hc hzne,
          Complex.ofReal_log hc.le, add_mul, Complex.exp_add, ← Complex.cpow_def_of_ne_zero hc',
          ← Complex.cpow_def_of_ne_zero hzne]
      rw [hmul]
      congr 1
      rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hc.le]
      congr 1; push_cast; rfl
    have h1 : (2 : ℂ) * z / (2 * (Real.pi : ℂ)) = (((1 / Real.pi : ℝ) : ℂ) * z) := by
      push_cast; field_simp [hpi.ne']
    have h2 : (1 : ℂ) * z / (2 * (Real.pi : ℂ)) = (((1 / (2 * Real.pi) : ℝ) : ℂ) * z) := by
      push_cast; field_simp [hpi.ne']
    have h3 : (4 : ℂ) * z / (2 * (Real.pi : ℂ)) = (((2 / Real.pi : ℝ) : ℂ) * z) := by
      push_cast; field_simp [hpi.ne']; ring
    rw [h1, h2, h3, hcpow_pos (1 / Real.pi) (by positivity),
      hcpow_pos (1 / (2 * Real.pi)) (by positivity), hcpow_pos (2 / Real.pi) (by positivity)]
    have hzp_ne : z ^ ((1 : ℂ) / 2) ≠ 0 := by
      rw [Complex.cpow_def_of_ne_zero hzne]; exact Complex.exp_ne_zero _
    have hreal_coeff :
        (Real.sqrt (1 / Real.pi))⁻¹ * Real.sqrt (1 / (2 * Real.pi)) * Real.sqrt (2 / Real.pi) =
          1 / Real.sqrt Real.pi := by
      rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_div zero_le_one, Real.sqrt_one,
        Real.sqrt_div (by positivity : (0 : ℝ) ≤ 2), Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2)]
      have hsp : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr hpi).ne'
      have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
      field_simp [hsp, hs2]
    have hexp_comb :
        (Complex.exp ((Real.pi : ℂ) ^ 2 / (6 * (2 : ℂ) * z)))⁻¹ *
          Complex.exp ((Real.pi : ℂ) ^ 2 / (6 * (1 : ℂ) * z)) *
          Complex.exp ((Real.pi : ℂ) ^ 2 / (6 * (4 : ℂ) * z)) =
        Complex.exp (((Real.pi ^ 2 / 8 : ℝ) : ℂ) / z) := by
      rw [← Complex.exp_neg, ← Complex.exp_add, ← Complex.exp_add]
      congr 1; push_cast; field_simp [hzne]; ring
    have hhalf : ((1 / 2 : ℝ) : ℂ) = (1 : ℂ) / 2 := by push_cast; rfl
    rw [hhalf]
    calc (((Real.sqrt (1 / Real.pi) : ℂ) * z ^ ((1 : ℂ) / 2)) *
            Complex.exp ((Real.pi : ℂ) ^ 2 / (6 * (2 : ℂ) * z)))⁻¹ *
          ((Real.sqrt (1 / (2 * Real.pi)) : ℂ) * z ^ ((1 : ℂ) / 2) *
            Complex.exp ((Real.pi : ℂ) ^ 2 / (6 * (1 : ℂ) * z))) *
          ((Real.sqrt (2 / Real.pi) : ℂ) * z ^ ((1 : ℂ) / 2) *
            Complex.exp ((Real.pi : ℂ) ^ 2 / (6 * (4 : ℂ) * z)))
        = (((Real.sqrt (1 / Real.pi) : ℂ)⁻¹ * (Real.sqrt (1 / (2 * Real.pi)) : ℂ) *
              (Real.sqrt (2 / Real.pi) : ℂ)) *
            ((z ^ ((1 : ℂ) / 2))⁻¹ * z ^ ((1 : ℂ) / 2) * z ^ ((1 : ℂ) / 2))) *
          ((Complex.exp ((Real.pi : ℂ) ^ 2 / (6 * (2 : ℂ) * z)))⁻¹ *
            Complex.exp ((Real.pi : ℂ) ^ 2 / (6 * (1 : ℂ) * z)) *
            Complex.exp ((Real.pi : ℂ) ^ 2 / (6 * (4 : ℂ) * z))) := by
          rw [mul_inv, mul_inv]; ring
      _ = ((1 / Real.sqrt Real.pi : ℝ) : ℂ) * z ^ ((1 : ℂ) / 2) *
            Complex.exp (((Real.pi ^ 2 / 8 : ℝ) : ℂ) / z) := by
          rw [inv_mul_cancel₀ hzp_ne, one_mul, hexp_comb]
          have hc : ((Real.sqrt (1 / Real.pi) : ℂ)⁻¹ * (Real.sqrt (1 / (2 * Real.pi)) : ℂ) *
              (Real.sqrt (2 / Real.pi) : ℂ)) = ((1 / Real.sqrt Real.pi : ℝ) : ℂ) := by
            exact_mod_cast hreal_coeff
          rw [hc]
  exact hlhs.symm.isEquivalent.trans (hprod.trans hrhs.isEquivalent)

end Papers.arxiv_2603_13915
