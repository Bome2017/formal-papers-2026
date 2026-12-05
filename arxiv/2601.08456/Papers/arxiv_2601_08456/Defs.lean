module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kiyoshi Sogo, "Divergent series in Gauss's
   diary and their extensions", arXiv:2601.08456, https://arxiv.org/abs/2601.08456. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.ContinuedFractions.MuirRogers
public import PaperLib.Analysis.MacdonaldPolynomialsAt.QPochhammer
public import PaperLib.Analysis.QCalculus.RamanujanContinuedFraction
public import PaperLib.Analysis.QCalculus.RogersFineExt2

/-!
# Core Definitions for Sogo (arXiv:2601.08456)

Core definitions, exponent formulas, series families, and continued-fraction coefficient sequences
for Kiyoshi Sogo, *Divergent series in Gauss's diary and their extensions* (`arXiv:2601.08456`):

1. **Polygonal number series** `polygonalExp`, `polygonalSeries` ($S_\rho^{(1)}(q)$),
   `polygonalAltTerm`, `polygonalAltSeries`, `polygonalInvTerm`, `polygonalInvSeries`,
   `trigonalProdFactor`, `trigonalQInf` ($Q_\infty$), `trigonalPartialSum` ($S_N$),
   `trigonalCesaroLimit`, and `polygonalUnsignedSeries` (Section 1, eq. (1.7); Section 2.1,
   eqs. (2.2)–(2.11); Section 3, eq. (3.1)).
2. **$q$-Pochhammer symbol series** `gaussPochhammerSeries`, `pochhammerPowerSeries`
   ($S_\kappa^{(2)}(x)$), `pochhammerSeries` ($S_\kappa^{(2)}(q)$), `pochhammerAltExp`,
   `pochhammerAltSeries`, `pochhammerInvSeries`, `g0Exp`, `g1Exp`, and `g1PrintedSeries`
   (Section 1, eqs. (1.5), (1.8), (1.9); Section 2.2, eqs. (2.16)–(2.49)).
3. **Continued fractions** `gauss1CFCoeff`, `gauss1CF` (eqs. (1.1), (1.4)), `pochhammerSCoeff`,
   `pochhammerSCF` (eqs. (1.9), (2.21)), `pochhammerCF` (eq. (2.17)), and `gauss2CF`
   (eqs. (1.2), (1.5)).
-/

public section

namespace Papers.arxiv_2601_08456

/-! ### 1. Polygonal Number Exponents and Series ($S_\rho^{(1)}$) -/

/-- The $n$-th $\rho$-gonal number $n[(\rho - 2)n - (\rho - 4)] / 2$, written without
natural-number underflow as $(\rho - 2) n (n - 1) / 2 + n$ for $\rho \ge 2$. -/
def polygonalExp (ρ n : ℕ) : ℕ :=
  (ρ - 2) * n * (n - 1) / 2 + n

/-- Defining formula for `polygonalExp`. -/
theorem polygonalExp_def (ρ n : ℕ) :
    polygonalExp ρ n = (ρ - 2) * n * (n - 1) / 2 + n := by
  rfl

@[simp] theorem polygonalExp_zero (ρ : ℕ) : polygonalExp ρ 0 = 0 := by
  simp [polygonalExp_def]

@[simp] theorem polygonalExp_one (ρ : ℕ) : polygonalExp ρ 1 = 1 := by
  simp [polygonalExp_def]

theorem polygonalExp_two {ρ : ℕ} (hρ : 2 ≤ ρ) : polygonalExp ρ 2 = ρ := by
  simp only [polygonalExp_def]; omega

theorem polygonalExp_three {ρ : ℕ} (hρ : 2 ≤ ρ) : polygonalExp ρ 3 = 3 * ρ - 3 := by
  simp only [polygonalExp_def]; omega

private lemma even_succ_mul (k : ℕ) : ∃ m : ℕ, (k + 1) * k = 2 * m := by
  obtain ⟨m, hm⟩ := even_iff_two_dvd.mp (Nat.even_mul_pred_self (k + 1))
  exact ⟨m, by simpa only [Nat.add_sub_cancel] using hm⟩

theorem polygonalExp_three_left (n : ℕ) : polygonalExp 3 n = n * (n + 1) / 2 := by
  simp only [polygonalExp_def]
  cases n with
  | zero => simp
  | succ k =>
    obtain ⟨m, hm⟩ := even_succ_mul k
    have h1 : (3 - 2) * (k + 1) * (k + 1 - 1) / 2 = m := by
      rw [show 3 - 2 = 1 by rfl, one_mul, Nat.add_sub_cancel, hm,
        Nat.mul_div_right _ (by decide)]
    have h2 : (k + 1) * (k + 1 + 1) = 2 * (m + (k + 1)) := by nlinarith
    rw [h1, h2, Nat.mul_div_right _ (by decide)]

theorem polygonalExp_four_left (n : ℕ) : polygonalExp 4 n = n ^ 2 := by
  simp only [polygonalExp_def]
  cases n with
  | zero => simp
  | succ k =>
    have hmul : 2 * (k + 1) * k / 2 = (k + 1) * k := by
      rw [mul_assoc, Nat.mul_div_right _ (by decide)]
    rw [show (4 - 2) * (k + 1) * (k + 1 - 1) / 2 = 2 * (k + 1) * k / 2 by rfl, hmul]
    ring

theorem polygonalExp_five_left (n : ℕ) : polygonalExp 5 n = n * (3 * n - 1) / 2 := by
  simp only [polygonalExp_def]
  cases n with
  | zero => simp
  | succ k =>
    obtain ⟨m, hm⟩ := even_succ_mul k
    have h3 : 3 * (k + 1) * k = 2 * (3 * m) := by linarith
    have h4 : (k + 1) * (3 * (k + 1) - 1) = 2 * (3 * m + (k + 1)) := by
      have : 3 * (k + 1) - 1 = 3 * k + 2 := by omega
      rw [this]; nlinarith
    rw [show (5 - 2) * (k + 1) * (k + 1 - 1) = 3 * (k + 1) * k by rfl, h3, h4,
      Nat.mul_div_right _ (by decide), Nat.mul_div_right _ (by decide)]

/-- Exact integer match between `polygonalExp ρ n` and the paper's formula
$n[(\rho - 2)n - (\rho - 4)] / 2$ for $\rho \ge 3$. -/
theorem polygonalExp_intCast {ρ : ℕ} (hρ : 3 ≤ ρ) (n : ℕ) :
    (polygonalExp ρ n : ℤ) = (n : ℤ) * (((ρ : ℤ) - 2) * n - ((ρ : ℤ) - 4)) / 2 := by
  simp only [polygonalExp_def]
  cases n with
  | zero => simp
  | succ k =>
    obtain ⟨m, hm⟩ := even_succ_mul k
    have hmul : (ρ - 2) * (k + 1) * k = 2 * ((ρ - 2) * m) := by
      rw [mul_assoc, hm]; ring
    have hnat : (ρ - 2) * (k + 1) * (k + 1 - 1) / 2 + (k + 1) = (ρ - 2) * m + (k + 1) := by
      rw [Nat.add_sub_cancel, hmul, Nat.mul_div_right _ (by decide)]
    rw [hnat]
    have hnum :
        ((k + 1 : ℕ) : ℤ) * (((ρ : ℤ) - 2) * ((k + 1 : ℕ) : ℤ) - ((ρ : ℤ) - 4)) =
          2 * ((((ρ - 2 : ℕ) : ℤ) * (m : ℤ) + ((k + 1 : ℕ) : ℤ))) := by
      have hmZ : ((k + 1 : ℕ) : ℤ) * (k : ℤ) = 2 * (m : ℤ) := by exact_mod_cast hm
      have hρZ : ((ρ - 2 : ℕ) : ℤ) = (ρ : ℤ) - 2 := by omega
      rw [hρZ]; push_cast at hmZ ⊢; nlinarith
    rw [hnum, Int.mul_ediv_cancel_left _ (by decide)]
    push_cast; ring

/-- Decomposition of `polygonalExp ρ n` matching the scaled Rogers--Fine substitution
$a = \rho - 2$, $b = \rho - 3$ (`arXiv.tex:180–183`). -/
theorem polygonalExp_eq_scaled {ρ : ℕ} (hρ : 3 ≤ ρ) (n : ℕ) :
    polygonalExp ρ n + n * (ρ - 3) = (ρ - 2) * (n * (n + 1) / 2) := by
  obtain ⟨t, ht⟩ := even_iff_two_dvd.mp (Nat.even_mul_succ_self n)
  have ht' : n * (n + 1) / 2 = t := by rw [ht, Nat.mul_div_right _ (by decide)]
  rw [ht']
  cases n with
  | zero => simp at ht; simp [ht]
  | succ k =>
    obtain ⟨m, hm⟩ := even_succ_mul k
    have hmul : (ρ - 2) * (k + 1) * k / 2 = (ρ - 2) * m := by
      rw [mul_assoc, hm, show (ρ - 2) * (2 * m) = 2 * ((ρ - 2) * m) by ring,
        Nat.mul_div_right _ (by decide)]
    have htm : t = m + (k + 1) := by linarith
    simp only [polygonalExp_def, Nat.add_sub_cancel, hmul, htm]
    have hρ1 : ρ - 2 = (ρ - 3) + 1 := by omega
    rw [hρ1]; ring

section SeriesDefs

variable {𝕜 : Type*} [NormedField 𝕜]

/-- The $\rho$-polygonal alternating series
$S_\rho^{(1)}(q) = \sum_{n=0}^\infty (-1)^n q^{n[(\rho-2)n - (\rho-4)]/2}$ (eq. (1.7)). -/
noncomputable def polygonalSeries (ρ : ℕ) (q : 𝕜) : 𝕜 :=
  ∑' n : ℕ, (-1 : 𝕜) ^ n * q ^ polygonalExp ρ n

/-- Defining formula for `polygonalSeries`. -/
theorem polygonalSeries_def (ρ : ℕ) (q : 𝕜) :
    polygonalSeries ρ q = ∑' n : ℕ, (-1 : 𝕜) ^ n * q ^ polygonalExp ρ n := by
  rfl

/-- The $n$-th term of the Rogers--Fine alternative series in Theorem 1 (`arXiv.tex:188, 201`). -/
noncomputable def polygonalAltTerm (ρ : ℕ) (q : 𝕜) (n : ℕ) : 𝕜 :=
  (-1 : 𝕜) ^ n * q ^ n *
    (TauCeti.qPochhammer (-q) (q ^ (2 * ρ - 4)) n /
      TauCeti.qPochhammer (-q ^ (ρ - 1)) (q ^ (2 * ρ - 4)) n)

/-- Defining formula for `polygonalAltTerm`. -/
theorem polygonalAltTerm_def (ρ : ℕ) (q : 𝕜) (n : ℕ) :
    polygonalAltTerm ρ q n =
      (-1 : 𝕜) ^ n * q ^ n *
        (TauCeti.qPochhammer (-q) (q ^ (2 * ρ - 4)) n /
          TauCeti.qPochhammer (-q ^ (ρ - 1)) (q ^ (2 * ρ - 4)) n) := by
  rfl

@[simp] theorem polygonalAltTerm_zero (ρ : ℕ) (q : 𝕜) : polygonalAltTerm ρ q 0 = 1 := by
  simp [polygonalAltTerm_def]

/-- The Rogers--Fine alternative series (second line of Theorem 1, `arXiv.tex:188, 201`). -/
noncomputable def polygonalAltSeries (ρ : ℕ) (q : 𝕜) : 𝕜 :=
  ∑' n : ℕ, polygonalAltTerm ρ q n

/-- Defining formula for `polygonalAltSeries`. -/
theorem polygonalAltSeries_def (ρ : ℕ) (q : 𝕜) :
    polygonalAltSeries ρ q = ∑' n : ℕ, polygonalAltTerm ρ q n := by
  rfl

/-- The $n$-th term of the inverted $p = q^{-1}$ series in Theorem 1 (`arXiv.tex:190, 205`). -/
noncomputable def polygonalInvTerm (ρ : ℕ) (p : 𝕜) (n : ℕ) : 𝕜 :=
  (-1 : 𝕜) ^ n * p ^ ((ρ - 3) * n) *
    (TauCeti.qPochhammer (-p) (p ^ (2 * ρ - 4)) n /
      TauCeti.qPochhammer (-p ^ (ρ - 1)) (p ^ (2 * ρ - 4)) n)

/-- Defining formula for `polygonalInvTerm`. -/
theorem polygonalInvTerm_def (ρ : ℕ) (p : 𝕜) (n : ℕ) :
    polygonalInvTerm ρ p n =
      (-1 : 𝕜) ^ n * p ^ ((ρ - 3) * n) *
        (TauCeti.qPochhammer (-p) (p ^ (2 * ρ - 4)) n /
          TauCeti.qPochhammer (-p ^ (ρ - 1)) (p ^ (2 * ρ - 4)) n) := by
  rfl

@[simp] theorem polygonalInvTerm_zero (ρ : ℕ) (p : 𝕜) : polygonalInvTerm ρ p 0 = 1 := by
  simp [polygonalInvTerm_def]

/-- The inverted $p = q^{-1}$ series (third line of Theorem 1, `arXiv.tex:190, 205`). -/
noncomputable def polygonalInvSeries (ρ : ℕ) (p : 𝕜) : 𝕜 :=
  ∑' n : ℕ, polygonalInvTerm ρ p n

/-- Defining formula for `polygonalInvSeries`. -/
theorem polygonalInvSeries_def (ρ : ℕ) (p : 𝕜) :
    polygonalInvSeries ρ p = ∑' n : ℕ, polygonalInvTerm ρ p n := by
  rfl

/-- The $n$-th positive ratio factor $\frac{(-p; p^2)_n}{(-p^2; p^2)_n}$ in the trigonal
($\rho = 3$) inverted series (`arXiv.tex:134`). -/
noncomputable def trigonalProdFactor (p : 𝕜) (n : ℕ) : 𝕜 :=
  TauCeti.qPochhammer (-p) (p ^ 2) n / TauCeti.qPochhammer (-p ^ 2) (p ^ 2) n

/-- Defining formula for `trigonalProdFactor`. -/
theorem trigonalProdFactor_def (p : 𝕜) (n : ℕ) :
    trigonalProdFactor p n =
      TauCeti.qPochhammer (-p) (p ^ 2) n / TauCeti.qPochhammer (-p ^ 2) (p ^ 2) n := by
  rfl

@[simp] theorem trigonalProdFactor_zero (p : 𝕜) : trigonalProdFactor p 0 = 1 := by
  simp [trigonalProdFactor_def]

/-- The infinite product $Q_\infty(p) = (-p; p^2)_\infty / (-p^2; p^2)_\infty$ (eq. (2.4)). -/
noncomputable def trigonalQInf (p : 𝕜) : 𝕜 :=
  TauCeti.qPochhammerInf (-p) (p ^ 2) / TauCeti.qPochhammerInf (-p ^ 2) (p ^ 2)

/-- Defining formula for `trigonalQInf`. -/
theorem trigonalQInf_def (p : 𝕜) :
    trigonalQInf p =
      TauCeti.qPochhammerInf (-p) (p ^ 2) / TauCeti.qPochhammerInf (-p ^ 2) (p ^ 2) := by
  rfl

/-- Partial sum $S_N(p) = \sum_{n=0}^N (-1)^n \frac{(-p; p^2)_n}{(-p^2; p^2)_n}$ (eq. (2.5)). -/
noncomputable def trigonalPartialSum (p : 𝕜) (N : ℕ) : 𝕜 :=
  ∑ n ∈ Finset.range (N + 1), (-1 : 𝕜) ^ n * trigonalProdFactor p n

/-- Defining formula for `trigonalPartialSum`. -/
theorem trigonalPartialSum_def (p : 𝕜) (N : ℕ) :
    trigonalPartialSum p N =
      ∑ n ∈ Finset.range (N + 1), (-1 : 𝕜) ^ n * trigonalProdFactor p n := by
  rfl

@[simp] theorem trigonalPartialSum_zero (p : 𝕜) : trigonalPartialSum p 0 = 1 := by
  simp [trigonalPartialSum_def]

/-- The Cesàro limit
$L(p) = \frac{1}{2} Q_\infty(p) + \sum_{n=0}^\infty (-1)^n (a_n(p) - Q_\infty(p))$
of the trigonal inverted series (eqs. (2.7)–(2.8)). -/
noncomputable def trigonalCesaroLimit (p : 𝕜) : 𝕜 :=
  trigonalQInf p / 2 + ∑' n : ℕ, (-1 : 𝕜) ^ n * (trigonalProdFactor p n - trigonalQInf p)

/-- Defining formula for `trigonalCesaroLimit`. -/
theorem trigonalCesaroLimit_def (p : 𝕜) :
    trigonalCesaroLimit p =
      trigonalQInf p / 2 +
        ∑' n : ℕ, (-1 : 𝕜) ^ n * (trigonalProdFactor p n - trigonalQInf p) := by
  rfl

/-- Unsigned polygonal series printed in the Concluding Remarks recap (`arXiv.tex:713`),
recorded for the erratum counterexample. -/
noncomputable def polygonalUnsignedSeries (ρ : ℕ) (q : 𝕜) : 𝕜 :=
  ∑' n : ℕ, q ^ polygonalExp ρ n

/-- Defining formula for `polygonalUnsignedSeries`. -/
theorem polygonalUnsignedSeries_def (ρ : ℕ) (q : 𝕜) :
    polygonalUnsignedSeries ρ q = ∑' n : ℕ, q ^ polygonalExp ρ n := by
  rfl

/-! ### 2. $q$-Pochhammer Symbol Series ($S_\kappa^{(2)}$) -/

/-- The second Gauss Entry 7 series $\sum_{n=0}^\infty (q; q)_n$ (eqs. (1.5), (2.16)). -/
noncomputable def gaussPochhammerSeries (q : 𝕜) : 𝕜 :=
  ∑' n : ℕ, TauCeti.qPochhammer q q n

/-- Defining formula for `gaussPochhammerSeries`. -/
theorem gaussPochhammerSeries_def (q : 𝕜) :
    gaussPochhammerSeries q = ∑' n : ℕ, TauCeti.qPochhammer q q n := by
  rfl

/-- Two-variable power series $S_\kappa^{(2)}(x) = \sum_{n=0}^\infty (q; q^\kappa)_n x^n$
(eqs. (1.9), (2.21)). -/
noncomputable def pochhammerPowerSeries (κ : ℕ) (q x : 𝕜) : 𝕜 :=
  ∑' n : ℕ, TauCeti.qPochhammer q (q ^ κ) n * x ^ n

/-- Defining formula for `pochhammerPowerSeries`. -/
theorem pochhammerPowerSeries_def (κ : ℕ) (q x : 𝕜) :
    pochhammerPowerSeries κ q x = ∑' n : ℕ, TauCeti.qPochhammer q (q ^ κ) n * x ^ n := by
  rfl

/-- The extended $q$-Pochhammer series $S_\kappa^{(2)}(q) = \sum_{n=0}^\infty q^n (q; q^\kappa)_n$
(eq. (1.8) and Theorem 2). -/
noncomputable def pochhammerSeries (κ : ℕ) (q : 𝕜) : 𝕜 :=
  ∑' n : ℕ, q ^ n * TauCeti.qPochhammer q (q ^ κ) n

/-- Defining formula for `pochhammerSeries`. -/
theorem pochhammerSeries_def (κ : ℕ) (q : 𝕜) :
    pochhammerSeries κ q = ∑' n : ℕ, q ^ n * TauCeti.qPochhammer q (q ^ κ) n := by
  rfl

theorem pochhammerSeries_eq_powerSeries (κ : ℕ) (q : 𝕜) :
    pochhammerSeries κ q = pochhammerPowerSeries κ q q := by
  simp only [pochhammerSeries_def, pochhammerPowerSeries_def]
  exact tsum_congr fun n ↦ mul_comm _ _

end SeriesDefs

/-- Exponent $n(\kappa n + 4 - \kappa) / 2 = \kappa n(n-1)/2 + 2n$ appearing in the second line
of Theorem 2 (`arXiv.tex:670`) and in the post-Heine-5 formula (`arXiv.tex:623`). -/
def pochhammerAltExp (κ n : ℕ) : ℕ :=
  κ * (n * (n - 1) / 2) + 2 * n

/-- Defining formula for `pochhammerAltExp`. -/
theorem pochhammerAltExp_def (κ n : ℕ) :
    pochhammerAltExp κ n = κ * (n * (n - 1) / 2) + 2 * n := by
  rfl

@[simp] theorem pochhammerAltExp_zero (κ : ℕ) : pochhammerAltExp κ 0 = 0 := by
  simp [pochhammerAltExp_def]

@[simp] theorem pochhammerAltExp_one (κ : ℕ) : pochhammerAltExp κ 1 = 2 := by
  simp [pochhammerAltExp_def]

theorem pochhammerAltExp_one_left (n : ℕ) : pochhammerAltExp 1 n = n * (n + 3) / 2 := by
  simp only [pochhammerAltExp_def, one_mul]
  cases n with
  | zero => simp
  | succ k =>
    obtain ⟨m, hm⟩ := even_succ_mul k
    have h1 : (k + 1) * (k + 1 - 1) / 2 = m := by
      rw [Nat.add_sub_cancel, hm, Nat.mul_div_right _ (by decide)]
    have h3 : (k + 1) * (k + 1 + 3) = 2 * (m + 2 * (k + 1)) := by nlinarith
    rw [h1, h3, Nat.mul_div_right _ (by decide)]

theorem pochhammerAltExp_two_left (n : ℕ) : pochhammerAltExp 2 n = n * (n + 1) := by
  simp only [pochhammerAltExp_def]
  cases n with
  | zero => simp
  | succ k =>
    have h2 : 2 ∣ (k + 1) * k := even_iff_two_dvd.mp (Nat.even_mul_pred_self (k + 1))
    rw [Nat.add_sub_cancel, Nat.mul_div_cancel' h2]; ring

theorem pochhammerAltExp_three_left (n : ℕ) : pochhammerAltExp 3 n = n * (3 * n + 1) / 2 := by
  simp only [pochhammerAltExp_def]
  cases n with
  | zero => simp
  | succ k =>
    obtain ⟨m, hm⟩ := even_succ_mul k
    have h1 : (k + 1) * (k + 1 - 1) / 2 = m := by
      rw [Nat.add_sub_cancel, hm, Nat.mul_div_right _ (by decide)]
    have h3 : (k + 1) * (3 * (k + 1) + 1) = 2 * (3 * m + 2 * (k + 1)) := by nlinarith
    rw [h1, h3, Nat.mul_div_right _ (by decide)]

/-- Exact integer match between `pochhammerAltExp κ n` and $n(\kappa n + 4 - \kappa) / 2$. -/
theorem pochhammerAltExp_intCast (κ n : ℕ) :
    (pochhammerAltExp κ n : ℤ) = (n : ℤ) * ((κ : ℤ) * n + 4 - κ) / 2 := by
  simp only [pochhammerAltExp_def]
  cases n with
  | zero => simp
  | succ k =>
    obtain ⟨m, hm⟩ := even_succ_mul k
    have h1 : (k + 1) * (k + 1 - 1) / 2 = m := by
      rw [Nat.add_sub_cancel, hm, Nat.mul_div_right _ (by decide)]
    rw [h1]
    have hmZ : ((k + 1 : ℕ) : ℤ) * (k : ℤ) = 2 * (m : ℤ) := by exact_mod_cast hm
    have hnum :
        ((k + 1 : ℕ) : ℤ) * ((κ : ℤ) * ((k + 1 : ℕ) : ℤ) + 4 - (κ : ℤ)) =
          2 * ((κ : ℤ) * (m : ℤ) + 2 * ((k + 1 : ℕ) : ℤ)) := by
      push_cast at hmZ ⊢; nlinarith
    rw [hnum, Int.mul_ediv_cancel_left _ (by decide)]; push_cast; ring

/-- Exponent $n[\kappa(n-1) + 2] / 2 = \kappa n(n-1)/2 + n$ in $G_0$ (`arXiv.tex:610`). -/
def g0Exp (κ n : ℕ) : ℕ :=
  κ * (n * (n - 1) / 2) + n

/-- Defining formula for `g0Exp`. -/
theorem g0Exp_def (κ n : ℕ) : g0Exp κ n = κ * (n * (n - 1) / 2) + n := by
  rfl

@[simp] theorem g0Exp_zero (κ : ℕ) : g0Exp κ 0 = 0 := by
  simp [g0Exp_def]

/-- Corrected exponent $n[\kappa(n+1) + 2] / 2 = \kappa n(n+1)/2 + n$ in $G_1$
(repair of `arXiv.tex:617`). -/
def g1Exp (κ n : ℕ) : ℕ :=
  κ * (n * (n + 1) / 2) + n

/-- Defining formula for `g1Exp`. -/
theorem g1Exp_def (κ n : ℕ) : g1Exp κ n = κ * (n * (n + 1) / 2) + n := by
  rfl

@[simp] theorem g1Exp_zero (κ : ℕ) : g1Exp κ 0 = 0 := by
  simp [g1Exp_def]

theorem g1Exp_eq_g0Exp_add (κ n : ℕ) : g1Exp κ n = g0Exp κ n + κ * n := by
  simp only [g1Exp_def, g0Exp_def]
  cases n with
  | zero => simp
  | succ k =>
    obtain ⟨m, hm⟩ := even_succ_mul k
    have h1 : (k + 1) * (k + 1 - 1) / 2 = m := by
      rw [Nat.add_sub_cancel, hm, Nat.mul_div_right _ (by decide)]
    have h3 : (k + 1) * (k + 1 + 1) / 2 = m + (k + 1) := by
      have : (k + 1) * (k + 1 + 1) = 2 * (m + (k + 1)) := by linarith
      rw [this, Nat.mul_div_right _ (by decide)]
    rw [h1, h3]; ring

section PochhammerAltDefs

variable {𝕜 : Type*} [NormedField 𝕜]

/-- The alternative series (second line of Theorem 2, `arXiv.tex:670`). -/
noncomputable def pochhammerAltSeries (κ : ℕ) (q : 𝕜) : 𝕜 :=
  ∑' n : ℕ, (-1 : 𝕜) ^ n * q ^ pochhammerAltExp κ n / TauCeti.qPochhammer q (q ^ κ) (n + 1)

/-- Defining formula for `pochhammerAltSeries`. -/
theorem pochhammerAltSeries_def (κ : ℕ) (q : 𝕜) :
    pochhammerAltSeries κ q =
      ∑' n : ℕ,
        (-1 : 𝕜) ^ n * q ^ pochhammerAltExp κ n / TauCeti.qPochhammer q (q ^ κ) (n + 1) := by
  rfl

/-- The inverted $p = q^{-1}$ series (third line of Theorem 2, `arXiv.tex:672`). -/
noncomputable def pochhammerInvSeries (κ : ℕ) (p : 𝕜) : 𝕜 :=
  -∑' n : ℕ, p ^ ((κ - 1) * n + 1) / TauCeti.qPochhammer p (p ^ κ) (n + 1)

/-- Defining formula for `pochhammerInvSeries`. -/
theorem pochhammerInvSeries_def (κ : ℕ) (p : 𝕜) :
    pochhammerInvSeries κ p =
      -∑' n : ℕ, p ^ ((κ - 1) * n + 1) / TauCeti.qPochhammer p (p ^ κ) (n + 1) := by
  rfl

/-- The literal intermediate series printed for $G_1$ at `arXiv.tex:617` (using exponent
$n[\kappa(n-1) + 4] / 2$ instead of $n[\kappa(n+1) + 2] / 2$), recorded for Erratum 1. -/
noncomputable def g1PrintedSeries (κ : ℕ) (q : 𝕜) : 𝕜 :=
  ∑' n : ℕ,
    (-1 : 𝕜) ^ n * (q ^ pochhammerAltExp κ n / TauCeti.qPochhammer (q ^ κ) (q ^ κ) n) *
      (TauCeti.qPochhammer q (q ^ κ) n / TauCeti.qPochhammer (q ^ 2) (q ^ κ) n)

/-- Defining formula for `g1PrintedSeries`. -/
theorem g1PrintedSeries_def (κ : ℕ) (q : 𝕜) :
    g1PrintedSeries κ q =
      ∑' n : ℕ,
        (-1 : 𝕜) ^ n * (q ^ pochhammerAltExp κ n / TauCeti.qPochhammer (q ^ κ) (q ^ κ) n) *
          (TauCeti.qPochhammer q (q ^ κ) n / TauCeti.qPochhammer (q ^ 2) (q ^ κ) n) := by
  rfl

end PochhammerAltDefs

/-! ### 3. Continued Fractions from Sections 1 and 2 -/

section ContinuedFractions

variable {R : Type*} [CommRing R]

/-- Partial numerators of Gauss's first Entry 7 continued fraction (eqs. (1.1), (1.4)):
$d_0 = 1$, $d_{2m+1} = q^{2m+1}$, $d_{2(m+1)} = q^{2(m+1)} - q^{m+1}$. -/
def gauss1CFCoeff (q : R) : ℕ → R
  | 0 => 1
  | n + 1 =>
    if (n + 1) % 2 = 1 then q ^ (n + 1)
    else q ^ (n + 1) - q ^ ((n + 1) / 2)

@[simp] theorem gauss1CFCoeff_zero (q : R) : gauss1CFCoeff q 0 = 1 := by
  rfl

@[simp] theorem gauss1CFCoeff_two_mul_add_one (q : R) (m : ℕ) :
    gauss1CFCoeff q (2 * m + 1) = q ^ (2 * m + 1) := by
  simp [gauss1CFCoeff]

@[simp] theorem gauss1CFCoeff_two_mul_succ (q : R) (m : ℕ) :
    gauss1CFCoeff q (2 * (m + 1)) = q ^ (2 * (m + 1)) - q ^ (m + 1) := by
  have hmod : (2 * (m + 1)) % 2 ≠ 1 := by omega
  have hdiv : (2 * (m + 1)) / 2 = m + 1 := by omega
  rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, gauss1CFCoeff]
  simp only [show 2 * m + 1 + 1 = 2 * (m + 1) by omega, hmod, ↓reduceIte, hdiv]

/-- Gauss's first Entry 7 generalized continued fraction (eqs. (1.1), (1.4)). -/
def gauss1CF (q : R) : GenContFract R :=
  { h := 0, s := Stream'.Seq.ofStream fun n ↦ ⟨gauss1CFCoeff q n, 1⟩ }

/-- Defining formula for `gauss1CF`. -/
theorem gauss1CF_def (q : R) :
    gauss1CF q = { h := 0, s := Stream'.Seq.ofStream fun n ↦ ⟨gauss1CFCoeff q n, 1⟩ } := by
  rfl

@[simp] theorem gauss1CF_h (q : R) : (gauss1CF q).h = 0 := by
  rfl

@[simp] theorem gauss1CF_s_get? (q : R) (n : ℕ) :
    (gauss1CF q).s.get? n = some ⟨gauss1CFCoeff q n, 1⟩ := by
  rfl

/-- Stieltjes continued-fraction coefficients $e_n$ for $S_\kappa^{(2)}(x)$ (eq. (2.21)):
$e_0 = 1$, $e_{2m+1} = q^{\kappa m} (1 - q^{\kappa m + 1})$,
$e_{2(m+1)} = q^{\kappa m + 1} (1 - q^{\kappa (m + 1)})$. -/
def pochhammerSCoeff (κ : ℕ) (q : R) : ℕ → R
  | 0 => 1
  | n + 1 =>
    if (n + 1) % 2 = 1 then
      q ^ (κ * (n / 2)) * (1 - q ^ (κ * (n / 2) + 1))
    else
      q ^ (κ * (n / 2) + 1) * (1 - q ^ (κ * (n / 2 + 1)))

@[simp] theorem pochhammerSCoeff_zero (κ : ℕ) (q : R) : pochhammerSCoeff κ q 0 = 1 := by
  rfl

@[simp] theorem pochhammerSCoeff_two_mul_add_one (κ : ℕ) (q : R) (m : ℕ) :
    pochhammerSCoeff κ q (2 * m + 1) = q ^ (κ * m) * (1 - q ^ (κ * m + 1)) := by
  simp [pochhammerSCoeff]

@[simp] theorem pochhammerSCoeff_two_mul_succ (κ : ℕ) (q : R) (m : ℕ) :
    pochhammerSCoeff κ q (2 * (m + 1)) = q ^ (κ * m + 1) * (1 - q ^ (κ * (m + 1))) := by
  rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, pochhammerSCoeff]
  have h1 : (2 * m + 1 + 1) % 2 ≠ 1 := by omega
  have h2 : (2 * m + 1) / 2 = m := by omega
  simp only [h1, ↓reduceIte, h2]

/-- The Stieltjes continued fraction for $S_\kappa^{(2)}(x)$ (eqs. (1.9), (2.21)). -/
def pochhammerSCF (κ : ℕ) (q x : R) : GenContFract R :=
  GenContFract.stieltjesCF (pochhammerSCoeff κ q) x

/-- Defining formula for `pochhammerSCF`. -/
theorem pochhammerSCF_def (κ : ℕ) (q x : R) :
    pochhammerSCF κ q x = GenContFract.stieltjesCF (pochhammerSCoeff κ q) x := by
  rfl

/-- The continued fraction for $S_\kappa^{(2)}(q)$ obtained at $x = q$ (eq. (2.17)). -/
def pochhammerCF (κ : ℕ) (q : R) : GenContFract R :=
  pochhammerSCF κ q q

/-- Defining formula for `pochhammerCF`. -/
theorem pochhammerCF_def (κ : ℕ) (q : R) : pochhammerCF κ q = pochhammerSCF κ q q := by
  rfl

/-- Gauss's second Entry 7 continued fraction (eqs. (1.2), (1.5)),
obtained at $\kappa = 1, x = 1$. -/
def gauss2CF (q : R) : GenContFract R :=
  pochhammerSCF 1 q 1

/-- Defining formula for `gauss2CF`. -/
theorem gauss2CF_def (q : R) : gauss2CF q = pochhammerSCF 1 q 1 := by
  rfl

end ContinuedFractions

end Papers.arxiv_2601_08456
