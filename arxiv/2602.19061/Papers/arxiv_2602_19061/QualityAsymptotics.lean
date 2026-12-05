module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karsten Müller, "Gain Bounds for Diagonal
   Superelliptic Equations under the Strong ABC Conjecture", arXiv:2602.19061,
   https://arxiv.org/abs/2602.19061. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2602.19061/README.md.
-/

public import Papers.arxiv_2602_19061.Defs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quality Factorization and Structural Approximation Gain

This module formalizes Sections 1 and 2 of Karsten Müller's *Gain Bounds for Diagonal
Superelliptic Equations under the Strong ABC Conjecture* (`arXiv:2602.19061v1`) in Lean with
standard axioms.

## Main declarations

* `termProduct_pos`, `log_termProduct_pos`, `log_radical_termProduct_pos`,
  `radical_associated_abc_triple`: positivity and radical identities for `x * y * A * B * k`.
* `abcConjecture_iff_exists_pos_const`, `abcConjecture_iff_exists_const`,
  `abcTripleQuality_lt_iff_lt_rpow`, `abcTripleQuality_lt_iff_explicitAbcBoundAt`,
  `strongAbcBound_iff_explicitAbcConjectureWithExponent`, `StrongAbcBound.mono`,
  `StrongAbcBound.abcConjectureWithExponent`, `StrongAbcBound.effectiveStrongAbcConjecture`:
  equivalences and implications for the ABC and Strong ABC conjectures.
* `isDiagSuperellipticSolInt_iff_nat`, `coprime_ax_pow_k_iff_gcd_eq_one`,
  `coprime_ax_pow_by_pow_iff_gcd_eq_one`, `coprime_by_pow_k_iff_gcd_eq_one`,
  `gcd_ax_pow_by_pow_k_iff`: integer-to-natural reduction and coprimality equivalences.
* `superellipticQuality_eq_approxGain_mul_powerGain`, `one_le_powerGain`, `powerGain_pos`,
  `StrongAbcBound.superellipticQuality_lt`, `StrongAbcBound.approxGain_lt`,
  `explicitAbcConjectureWithExponent_superellipticQuality_lt`: gain factorization `q = G_a * G_p`
  and conditional upper bounds.
* `structuralApproxGainMin_pos`, `structuralApproxGainMin_eq_div_log_by_pow`,
  `structuralApproxGainMin_lt_approxGain`, `structuralApproxGainMin_lt_approxGain_of_lt`:
  unconditional structural lower bound on `G_a` (Theorem 1).

## Source correspondence

* `Power_bound_superelliptic.tex`, lines 32–76 (§1, Definitions 1–6).
* `Power_bound_superelliptic.tex`, lines 78–96 (§2, Theorem 1).
-/

public section

open UniqueFactorizationMonoid

namespace Papers.arxiv_2602_19061

/-! ### Section 1: Term Product, Radical, and ABC Conjectures -/

private lemma log_radical_pos_of_two_le {m : ℕ} (hm : 2 ≤ m) :
    0 < Real.log ((radical m : ℕ) : ℝ) :=
  Real.log_pos (by exact_mod_cast (by have := Nat.two_le_radical_iff.mpr hm; omega : 1 < radical m))

section TermProduct
variable {n x y A B k : ℕ}

/-- If `x, y, A, B, k ≥ 1`, then `termProduct x y A B k` is positive. -/
theorem termProduct_pos (hx : 1 ≤ x) (hy : 1 ≤ y) (hA : 1 ≤ A) (hB : 1 ≤ B) (hk : 1 ≤ k) :
    0 < termProduct x y A B k := by rw [termProduct_def]; positivity

/-- If `x, A, B, k ≥ 1` and `y ≥ 2`, then `termProduct x y A B k ≥ 2`. -/
theorem two_le_termProduct (hx : 1 ≤ x) (hy : 2 ≤ y) (hA : 1 ≤ A) (hB : 1 ≤ B) (hk : 1 ≤ k) :
    2 ≤ termProduct x y A B k := by
  rw [termProduct_def]
  have : 2 ≤ x * y := by nlinarith
  have : 2 ≤ x * y * A := by nlinarith
  have : 2 ≤ x * y * A * B := by nlinarith
  nlinarith

/-- If `x, A, B, k ≥ 1` and `y ≥ 2`, then `radical (termProduct x y A B k) ≥ 2`. -/
theorem two_le_radical_termProduct (hx : 1 ≤ x) (hy : 2 ≤ y) (hA : 1 ≤ A) (hB : 1 ≤ B)
    (hk : 1 ≤ k) : 2 ≤ radical (termProduct x y A B k) :=
  Nat.two_le_radical_iff.mpr (two_le_termProduct hx hy hA hB hk)

/-- For positive parameters, `radical (termProduct x y A B k) ≤ termProduct x y A B k`. -/
theorem radical_termProduct_le_termProduct (hx : 1 ≤ x) (hy : 1 ≤ y) (hA : 1 ≤ A) (hB : 1 ≤ B)
    (hk : 1 ≤ k) : radical (termProduct x y A B k) ≤ termProduct x y A B k :=
  Nat.radical_le_self_iff.mpr (termProduct_pos hx hy hA hB hk).ne'

/-- If `x, A, B, k ≥ 1` and `y ≥ 2`, then `Real.log (termProduct x y A B k) > 0`. -/
theorem log_termProduct_pos (hx : 1 ≤ x) (hy : 2 ≤ y) (hA : 1 ≤ A) (hB : 1 ≤ B) (hk : 1 ≤ k) :
    0 < Real.log ((termProduct x y A B k : ℕ) : ℝ) :=
  Real.log_pos (by exact_mod_cast (by have := two_le_termProduct hx hy hA hB hk; omega :
    1 < termProduct x y A B k))

/-- If `x, A, B, k ≥ 1` and `y ≥ 2`, then `Real.log (radical (termProduct x y A B k)) > 0`. -/
theorem log_radical_termProduct_pos (hx : 1 ≤ x) (hy : 2 ≤ y) (hA : 1 ≤ A) (hB : 1 ≤ B)
    (hk : 1 ≤ k) : 0 < Real.log ((radical (termProduct x y A B k) : ℕ) : ℝ) :=
  log_radical_pos_of_two_le (two_le_termProduct hx hy hA hB hk)

/-- For positive parameters, `Real.log (radical P) ≤ Real.log P`. -/
theorem log_radical_termProduct_le_log_termProduct (hx : 1 ≤ x) (hy : 1 ≤ y) (hA : 1 ≤ A)
    (hB : 1 ≤ B) (hk : 1 ≤ k) :
    Real.log ((radical (termProduct x y A B k) : ℕ) : ℝ) ≤
      Real.log ((termProduct x y A B k : ℕ) : ℝ) :=
  Real.log_le_log (by exact_mod_cast Nat.radical_pos _)
    (by exact_mod_cast radical_termProduct_le_termProduct hx hy hA hB hk)

private lemma log_termProduct_eq (hx : 1 ≤ x) (hy : 1 ≤ y) (hA : 1 ≤ A) (hB : 1 ≤ B) (hk : 1 ≤ k) :
    Real.log ((termProduct x y A B k : ℕ) : ℝ) = Real.log (x : ℝ) + Real.log (y : ℝ) +
      Real.log (A : ℝ) + Real.log (B : ℝ) + Real.log (k : ℝ) := by
  simp only [termProduct_def, Nat.cast_mul]
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]

/-- For `n ≥ 1`, `radical ((A * x ^ n) * k * (B * y ^ n)) = radical (termProduct x y A B k)`. -/
theorem radical_associated_abc_triple (hn : 1 ≤ n) (x y A B k : ℕ) :
    radical (A * x ^ n * k * (B * y ^ n)) = radical (termProduct x y A B k) := by
  have hn0 : n ≠ 0 := by omega
  by_cases hzero : x = 0 ∨ y = 0 ∨ A = 0 ∨ B = 0 ∨ k = 0
  · rcases hzero with rfl | rfl | rfl | rfl | rfl <;> simp [termProduct_def, zero_pow hn0]
  · push Not at hzero; rcases hzero with ⟨hx, hy, hA, hB, hk⟩
    rw [termProduct_def, radical_eq_iff_primeFactors_eq]
    have hAxn : A * x ^ n ≠ 0 := mul_ne_zero hA (pow_ne_zero n hx)
    have hByn : B * y ^ n ≠ 0 := mul_ne_zero hB (pow_ne_zero n hy)
    have hxyA : x * y * A ≠ 0 := mul_ne_zero (mul_ne_zero hx hy) hA
    rw [primeFactors_eq_natPrimeFactors, Nat.primeFactors_mul (mul_ne_zero hAxn hk) hByn,
      Nat.primeFactors_mul hAxn hk, Nat.primeFactors_mul hA (pow_ne_zero n hx),
      Nat.primeFactors_mul hB (pow_ne_zero n hy), Nat.primeFactors_pow x hn0,
      Nat.primeFactors_pow y hn0, Nat.primeFactors_mul (mul_ne_zero hxyA hB) hk,
      Nat.primeFactors_mul hxyA hB, Nat.primeFactors_mul (mul_ne_zero hx hy) hA,
      Nat.primeFactors_mul hx hy]
    ext p; simp only [Finset.mem_union]; tauto
end TermProduct

/-- Equivalence between `TauCeti.AbcConjecture` and the strict inequality formulation with a
positive real constant `K` for all coprime positive natural triples `a + b = c`. -/
theorem abcConjecture_iff_exists_pos_const :
    TauCeti.AbcConjecture ↔ ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧ ∀ a b c : ℕ, 0 < a → 0 < b →
      Nat.Coprime a b → a + b = c → (c : ℝ) < K * ((radical (a * b * c) : ℕ) : ℝ) ^ (1 + ε) := by
  rw [TauCeti.abcConjecture_iff_nat]
  refine forall₂_congr fun ε _ ↦ ⟨fun ⟨C, hC⟩ ↦ ?_, fun ⟨K, _, hK⟩ ↦ ?_⟩
  · refine ⟨max C 0 +
    1, by positivity, fun a b c ha hb hab habc ↦ (hC a b c ha hb hab habc).trans_lt
      (mul_lt_mul_of_pos_right (lt_of_le_of_lt (le_max_left C 0) (lt_add_one _))
        (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.radical_pos _)) _))⟩
  · exact ⟨K, fun a b c ha hb hab habc ↦ (hK a b c ha hb hab habc).le⟩

/-- Exact literal Definition 2 of the ABC Conjecture: for every `ε > 0`, there exists `K : ℝ`
such that `c < K * rad(a * b * c) ^ (1 + ε)` for all coprime positive triples `a + b = c`. -/
theorem abcConjecture_iff_exists_const :
    TauCeti.AbcConjecture ↔ ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ a b c : ℕ, 0 < a → 0 < b →
      Nat.Coprime a b → a + b = c → (c : ℝ) < K * ((radical (a * b * c) : ℕ) : ℝ) ^ (1 + ε) := by
  rw [abcConjecture_iff_exists_pos_const]
  refine forall₂_congr fun ε _ ↦ ⟨fun ⟨K, _, hK⟩ ↦ ⟨K, hK⟩, fun ⟨K, hK⟩ ↦ ?_⟩
  have h1 := hK 1 1 2 Nat.zero_lt_one Nat.zero_lt_one (by decide) rfl
  have hr_pos : 0 < ((radical (1 * 1 * 2) : ℕ) : ℝ) ^ (1 + ε) :=
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.radical_pos _)) _
  refine ⟨K, ?_, hK⟩; by_contra! hle
  have := mul_nonpos_of_nonpos_of_nonneg hle hr_pos.le; norm_num at h1; linarith

/-- For positive `a, b` with `a + b = c`, `abcTripleQuality a b c < qMax` iff
`c < \mathrm{rad}(a * b * c) ^ qMax`. -/
theorem abcTripleQuality_lt_iff_lt_rpow {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (habc : a + b = c)
    (qMax : ℝ) :
    abcTripleQuality a b c < qMax ↔ (c : ℝ) < ((radical (a * b * c) : ℕ) : ℝ) ^ qMax := by
  have hab1 : 1 ≤ a * b := Nat.mul_pos ha hb
  have hlogR := log_radical_pos_of_two_le (m := a * b * c) (by nlinarith)
  have hR_pos : 0 < ((radical (a * b * c) : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.radical_pos _)
  rw [abcTripleQuality_def, div_lt_iff₀ hlogR, ← Real.log_rpow hR_pos,
    Real.log_lt_log_iff (by exact_mod_cast (by omega : 0 < c)) (Real.rpow_pos_of_pos hR_pos qMax)]

/-- Equivalence between `abcTripleQuality a b c < qMax` and `ExplicitAbcBoundAt qMax a b c`
for positive triples `a + b = c`. -/
theorem abcTripleQuality_lt_iff_explicitAbcBoundAt {a b c : ℕ} (ha : 0 < a) (hb : 0 < b)
    (habc : a + b = c) (qMax : ℝ) :
    abcTripleQuality a b c < qMax ↔ ExplicitAbcBoundAt qMax a b c := by
  rw [abcTripleQuality_lt_iff_lt_rpow ha hb habc qMax, explicitAbcBoundAt_iff]

/-- Equivalence between `StrongAbcBound qMax` and `ExplicitAbcConjectureWithExponent qMax`.
-/
theorem strongAbcBound_iff_explicitAbcConjectureWithExponent (qMax : ℝ) :
    StrongAbcBound qMax ↔ ExplicitAbcConjectureWithExponent qMax := by
  rw [strongAbcBound_iff, explicitAbcConjectureWithExponent_iff]
  refine ⟨fun h a b c ha hb habc hcop ↦ ?_, fun h a b c ha hb hcop habc ↦ ?_⟩
  · exact (abcTripleQuality_lt_iff_lt_rpow ha hb habc qMax).mp (h a b c ha hb hcop habc)
  · exact (abcTripleQuality_lt_iff_lt_rpow ha hb habc qMax).mpr (h a b c ha hb habc hcop)

/-- Increasing the quality threshold weakens `StrongAbcBound`. -/
theorem StrongAbcBound.mono {q₁ q₂ : ℝ} (h : StrongAbcBound q₁) (hq : q₁ ≤ q₂) :
    StrongAbcBound q₂ :=
  (strongAbcBound_iff q₂).mpr fun a b c ha hb hab habc ↦
    ((strongAbcBound_iff q₁).mp h a b c ha hb hab habc).trans_le hq

/-- Any global quality bound `StrongAbcBound qMax` implies `TauCeti.AbcConjectureWithExponent qMax`.
-/
theorem StrongAbcBound.abcConjectureWithExponent {qMax : ℝ} (h : StrongAbcBound qMax) :
    TauCeti.AbcConjectureWithExponent qMax := by
  rw [TauCeti.abcConjectureWithExponent_iff_nat]
  intro ε hε
  refine ⟨1, fun a b c ha hb hcop habc ↦ ?_⟩
  rw [one_mul]
  have hlt := (abcTripleQuality_lt_iff_lt_rpow ha hb habc qMax).mp
    ((strongAbcBound_iff qMax).mp h a b c ha hb hcop habc)
  have hrad_ge_one : (1 : ℝ) ≤ ((radical (a * b * c) : ℕ) : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.radical_pos (a * b * c))
  exact hlt.le.trans (Real.rpow_le_rpow_of_exponent_le hrad_ge_one (le_add_of_nonneg_right hε.le))

/-- Any `StrongAbcBound qMax` with `qMax ≤ 2` implies `EffectiveStrongAbcConjecture`. -/
theorem StrongAbcBound.effectiveStrongAbcConjecture {qMax : ℝ} (h : StrongAbcBound qMax)
    (hq : qMax ≤ 2) : EffectiveStrongAbcConjecture :=
  (strongAbcBound_iff_explicitAbcConjectureWithExponent 2).mp (h.mono hq)

/-! ### Section 1 (cont.): Solution Projections and Coprimality Equivalences -/

section SolutionProjections
variable {n x y A B k : ℕ}

theorem IsPosSuperellipticSol.one_le_n (h : IsPosSuperellipticSol n x y A B k) : 1 ≤ n :=
  ((isPosSuperellipticSol_iff ..).mp h).1
theorem IsPosSuperellipticSol.one_le_x (h : IsPosSuperellipticSol n x y A B k) : 1 ≤ x :=
  ((isPosSuperellipticSol_iff ..).mp h).2.1
theorem IsPosSuperellipticSol.two_le_y (h : IsPosSuperellipticSol n x y A B k) : 2 ≤ y :=
  ((isPosSuperellipticSol_iff ..).mp h).2.2.1
theorem IsPosSuperellipticSol.one_le_A (h : IsPosSuperellipticSol n x y A B k) : 1 ≤ A :=
  ((isPosSuperellipticSol_iff ..).mp h).2.2.2.1
theorem IsPosSuperellipticSol.one_le_B (h : IsPosSuperellipticSol n x y A B k) : 1 ≤ B :=
  ((isPosSuperellipticSol_iff ..).mp h).2.2.2.2.1
theorem IsPosSuperellipticSol.one_le_k (h : IsPosSuperellipticSol n x y A B k) : 1 ≤ k :=
  ((isPosSuperellipticSol_iff ..).mp h).2.2.2.2.2.1
theorem IsPosSuperellipticSol.eq_pow_add (h : IsPosSuperellipticSol n x y A B k) :
    B * y ^ n = A * x ^ n + k := ((isPosSuperellipticSol_iff ..).mp h).2.2.2.2.2.2
theorem IsPosSuperellipticSol.ax_pow_pos (h : IsPosSuperellipticSol n x y A B k) : 0 < A * x ^ n :=
  by have := h.one_le_A; have := h.one_le_x; positivity
theorem IsPosSuperellipticSol.two_le_by_pow (h : IsPosSuperellipticSol n x y A B k) :
    2 ≤ B * y ^ n := by
  have hyn := (Nat.pow_le_pow_left h.two_le_y 1).trans
    (Nat.pow_le_pow_right (by linarith [h.two_le_y]) h.one_le_n)
  have := h.one_le_B; nlinarith
theorem IsPosSuperellipticSol.by_pow_pos (h : IsPosSuperellipticSol n x y A B k) : 0 < B * y ^ n :=
  by linarith [h.two_le_by_pow]
theorem IsPosSuperellipticSol.ax_pow_lt_by_pow (h : IsPosSuperellipticSol n x y A B k) :
    A * x ^ n < B * y ^ n := by linarith [h.eq_pow_add, h.one_le_k]
theorem IsPosSuperellipticSol.k_lt_by_pow (h : IsPosSuperellipticSol n x y A B k) :
    k < B * y ^ n := by linarith [h.eq_pow_add, h.ax_pow_pos]
theorem IsPosSuperellipticSol.max_eq_by_pow (h : IsPosSuperellipticSol n x y A B k) :
    max (A * x ^ n) (B * y ^ n) = B * y ^ n := max_eq_right h.ax_pow_lt_by_pow.le

private lemma IsPosSuperellipticSol.log_ax_pow_lt (h : IsPosSuperellipticSol n x y A B k) :
    Real.log (A : ℝ) + (n : ℝ) * Real.log (x : ℝ) < Real.log ((B * y ^ n : ℕ) : ℝ) := by
  have hlog := Real.log_lt_log (by exact_mod_cast h.ax_pow_pos)
    (by exact_mod_cast h.ax_pow_lt_by_pow : ((A * x ^ n : ℕ) : ℝ) < ((B * y ^ n : ℕ) : ℝ))
  have : (A : ℝ) ≠ 0 := by exact_mod_cast (by linarith [h.one_le_A] : A ≠ 0)
  have : (x : ℝ) ≠ 0 := by exact_mod_cast (by linarith [h.one_le_x] : x ≠ 0)
  rwa [Nat.cast_mul, Nat.cast_pow, Real.log_mul ‹_› (pow_ne_zero n ‹_›), Real.log_pow] at hlog

theorem IsCoprimeSuperellipticSol.two_le_n (h : IsCoprimeSuperellipticSol n x y A B k) : 2 ≤ n :=
  ((isCoprimeSuperellipticSol_iff ..).mp h).1
theorem IsCoprimeSuperellipticSol.one_le_x (h : IsCoprimeSuperellipticSol n x y A B k) : 1 ≤ x :=
  ((isCoprimeSuperellipticSol_iff ..).mp h).2.1
theorem IsCoprimeSuperellipticSol.two_le_y (h : IsCoprimeSuperellipticSol n x y A B k) : 2 ≤ y :=
  ((isCoprimeSuperellipticSol_iff ..).mp h).2.2.1
theorem IsCoprimeSuperellipticSol.one_le_A (h : IsCoprimeSuperellipticSol n x y A B k) : 1 ≤ A :=
  ((isCoprimeSuperellipticSol_iff ..).mp h).2.2.2.1
theorem IsCoprimeSuperellipticSol.one_le_B (h : IsCoprimeSuperellipticSol n x y A B k) : 1 ≤ B :=
  ((isCoprimeSuperellipticSol_iff ..).mp h).2.2.2.2.1
theorem IsCoprimeSuperellipticSol.one_le_k (h : IsCoprimeSuperellipticSol n x y A B k) : 1 ≤ k :=
  ((isCoprimeSuperellipticSol_iff ..).mp h).2.2.2.2.2.1
theorem IsCoprimeSuperellipticSol.eq_pow_add (h : IsCoprimeSuperellipticSol n x y A B k) :
    B * y ^ n = A * x ^ n + k := ((isCoprimeSuperellipticSol_iff ..).mp h).2.2.2.2.2.2.1
theorem IsCoprimeSuperellipticSol.gcd_eq_one (h : IsCoprimeSuperellipticSol n x y A B k) :
    Nat.gcd (Nat.gcd (A * x) (B * y)) k = 1 :=
      ((isCoprimeSuperellipticSol_iff ..).mp h).2.2.2.2.2.2.2
/-- Every coprime superelliptic solution is a positive superelliptic solution. -/
theorem IsCoprimeSuperellipticSol.isPosSuperellipticSol
    (h : IsCoprimeSuperellipticSol n x y A B k) : IsPosSuperellipticSol n x y A B k :=
  (isPosSuperellipticSol_iff ..).mpr ⟨by linarith [h.two_le_n], h.one_le_x, h.two_le_y,
    h.one_le_A, h.one_le_B, h.one_le_k, h.eq_pow_add⟩

theorem IsDiagSuperellipticSol.two_le_n (h : IsDiagSuperellipticSol n x y A B k) : 2 ≤ n :=
  ((isDiagSuperellipticSol_iff ..).mp h).1
theorem IsDiagSuperellipticSol.two_le_x (h : IsDiagSuperellipticSol n x y A B k) : 2 ≤ x :=
  ((isDiagSuperellipticSol_iff ..).mp h).2.1
theorem IsDiagSuperellipticSol.two_le_y (h : IsDiagSuperellipticSol n x y A B k) : 2 ≤ y :=
  ((isDiagSuperellipticSol_iff ..).mp h).2.2.1
theorem IsDiagSuperellipticSol.one_le_A (h : IsDiagSuperellipticSol n x y A B k) : 1 ≤ A :=
  ((isDiagSuperellipticSol_iff ..).mp h).2.2.2.1
theorem IsDiagSuperellipticSol.one_le_B (h : IsDiagSuperellipticSol n x y A B k) : 1 ≤ B :=
  ((isDiagSuperellipticSol_iff ..).mp h).2.2.2.2.1
theorem IsDiagSuperellipticSol.one_le_k (h : IsDiagSuperellipticSol n x y A B k) : 1 ≤ k :=
  ((isDiagSuperellipticSol_iff ..).mp h).2.2.2.2.2.1
theorem IsDiagSuperellipticSol.eq_pow_add (h : IsDiagSuperellipticSol n x y A B k) :
    B * y ^ n = A * x ^ n + k := ((isDiagSuperellipticSol_iff ..).mp h).2.2.2.2.2.2.1
theorem IsDiagSuperellipticSol.gcd_eq_one (h : IsDiagSuperellipticSol n x y A B k) :
    Nat.gcd (Nat.gcd (A * x) (B * y)) k = 1 := ((isDiagSuperellipticSol_iff ..).mp h).2.2.2.2.2.2.2
/-- Every non-trivial diagonal superelliptic solution is a coprime superelliptic solution. -/
theorem IsDiagSuperellipticSol.isCoprimeSuperellipticSol
    (h : IsDiagSuperellipticSol n x y A B k) : IsCoprimeSuperellipticSol n x y A B k :=
  (isCoprimeSuperellipticSol_iff ..).mpr ⟨h.two_le_n, by linarith [h.two_le_x], h.two_le_y,
    h.one_le_A, h.one_le_B, h.one_le_k, h.eq_pow_add, h.gcd_eq_one⟩
/-- Every non-trivial diagonal superelliptic solution is a positive superelliptic solution. -/
theorem IsDiagSuperellipticSol.isPosSuperellipticSol (h : IsDiagSuperellipticSol n x y A B k) :
    IsPosSuperellipticSol n x y A B k := h.isCoprimeSuperellipticSol.isPosSuperellipticSol

/-- Coprime solution view of `DiagSuperellipticSol`. -/
theorem DiagSuperellipticSol.isCoprimeSuperellipticSol (s : DiagSuperellipticSol) :
    IsCoprimeSuperellipticSol s.n s.x s.y s.A s.B s.k :=
  s.isDiagSuperellipticSol.isCoprimeSuperellipticSol

/-- Positive solution view of `DiagSuperellipticSol`. -/
theorem DiagSuperellipticSol.isPosSuperellipticSol (s : DiagSuperellipticSol) :
    IsPosSuperellipticSol s.n s.x s.y s.A s.B s.k :=
  s.isDiagSuperellipticSol.isPosSuperellipticSol

/-- Equivalence between `IsDiagSuperellipticSolInt` on coerced naturals and
`IsDiagSuperellipticSol`. -/
theorem isDiagSuperellipticSolInt_iff_nat (n x y A B k : ℕ) :
    IsDiagSuperellipticSolInt n (x : ℤ) (y : ℤ) (A : ℤ) (B : ℤ) (k : ℤ) ↔
      IsDiagSuperellipticSol n x y A B k := by
  rw [isDiagSuperellipticSolInt_iff, isDiagSuperellipticSol_iff]; norm_cast

/-- Whenever `B * y ^ n = A * x ^ n + k` with `n ≥ 1`, coprimality of `A * x ^ n` and `k` is
equivalent to `gcd(gcd(A * x, B * y), k) = 1`. -/
theorem coprime_ax_pow_k_iff_gcd_eq_one (hn : 1 ≤ n) (heq : B * y ^ n = A * x ^ n + k) :
    Nat.Coprime (A * x ^ n) k ↔ Nat.gcd (Nat.gcd (A * x) (B * y)) k = 1 := by
  have hn0 : n ≠ 0 := by omega
  refine ⟨fun hc ↦ Nat.eq_one_of_dvd_one ?_, fun hg ↦ ?_⟩
  · rw [← hc.gcd_eq_one]
    exact Nat.dvd_gcd ((Nat.gcd_dvd_left _ k).trans
      ((Nat.gcd_dvd_left (A * x) (B * y)).trans (mul_dvd_mul_left A (dvd_pow_self x hn0))))
      (Nat.gcd_dvd_right _ k)
  · rw [Nat.coprime_iff_gcd_eq_one]; by_contra hd
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hd
    have hp_axn : p ∣ A * x ^ n := hpd.trans (Nat.gcd_dvd_left _ _)
    have hp_k : p ∣ k := hpd.trans (Nat.gcd_dvd_right _ _)
    have hp_byn : p ∣ B * y ^ n := heq ▸ dvd_add hp_axn hp_k
    have hp_ax : p ∣ A * x := (hp.dvd_mul.mp hp_axn).elim (fun hA ↦ dvd_mul_of_dvd_left hA x)
      fun hxn ↦ dvd_mul_of_dvd_right (hp.dvd_of_dvd_pow hxn) A
    have hp_by : p ∣ B * y := (hp.dvd_mul.mp hp_byn).elim (fun hB ↦ dvd_mul_of_dvd_left hB y)
      fun hyn ↦ dvd_mul_of_dvd_right (hp.dvd_of_dvd_pow hyn) B
    exact hp.not_dvd_one (hg ▸ Nat.dvd_gcd (Nat.dvd_gcd hp_ax hp_by) hp_k)

/-- Whenever `B * y ^ n = A * x ^ n + k` (`n ≥ 1`), `Nat.Coprime (A * x ^ n) (B * y ^ n)` iff
`gcd(gcd(A * x, B * y), k) = 1`. -/
theorem coprime_ax_pow_by_pow_iff_gcd_eq_one (hn : 1 ≤ n) (heq : B * y ^ n = A * x ^ n + k) :
    Nat.Coprime (A * x ^ n) (B * y ^ n) ↔ Nat.gcd (Nat.gcd (A * x) (B * y)) k = 1 := by
  rw [← coprime_ax_pow_k_iff_gcd_eq_one hn heq, heq, Nat.coprime_self_add_right]

/-- Whenever `B * y ^ n = A * x ^ n + k` (`n ≥ 1`), `Nat.Coprime (B * y ^ n) k` iff
`gcd(gcd(A * x, B * y), k) = 1`. -/
theorem coprime_by_pow_k_iff_gcd_eq_one (hn : 1 ≤ n) (heq : B * y ^ n = A * x ^ n + k) :
    Nat.Coprime (B * y ^ n) k ↔ Nat.gcd (Nat.gcd (A * x) (B * y)) k = 1 := by
  rw [← coprime_ax_pow_k_iff_gcd_eq_one hn heq, heq, Nat.coprime_add_self_left]

/-- Whenever `B * y ^ n = A * x ^ n + k` (`n ≥ 1`), `gcd(gcd(A * x ^ n, B * y ^ n), k) = 1` iff
`gcd(gcd(A * x, B * y), k) = 1`. -/
theorem gcd_ax_pow_by_pow_k_iff (hn : 1 ≤ n) (heq : B * y ^ n = A * x ^ n + k) :
    Nat.gcd (Nat.gcd (A * x ^ n) (B * y ^ n)) k = 1 ↔
      Nat.gcd (Nat.gcd (A * x) (B * y)) k = 1 := by
  have hg : Nat.gcd (Nat.gcd (A * x ^ n) (B * y ^ n)) k = Nat.gcd (A * x ^ n) k := by
    rw [heq, Nat.gcd_self_add_right, Nat.gcd_assoc, Nat.gcd_self]
  rw [hg, ← Nat.coprime_iff_gcd_eq_one, coprime_ax_pow_k_iff_gcd_eq_one hn heq]

/-- For every coprime superelliptic solution, `A * x ^ n` and `k` are coprime. -/
theorem IsCoprimeSuperellipticSol.coprime_ax_pow_k (h : IsCoprimeSuperellipticSol n x y A B k) :
    Nat.Coprime (A * x ^ n) k :=
  (coprime_ax_pow_k_iff_gcd_eq_one h.isPosSuperellipticSol.one_le_n h.eq_pow_add).mpr h.gcd_eq_one
/-- For every non-trivial diagonal superelliptic solution, `A * x ^ n` and `k` are coprime. -/
theorem IsDiagSuperellipticSol.coprime_ax_pow_k (h : IsDiagSuperellipticSol n x y A B k) :
    Nat.Coprime (A * x ^ n) k := h.isCoprimeSuperellipticSol.coprime_ax_pow_k
/-- For every `DiagSuperellipticSol`, `A * x ^ n` and `k` are coprime. -/
theorem DiagSuperellipticSol.coprime_ax_pow_k (s : DiagSuperellipticSol) :
    Nat.Coprime (s.A * s.x ^ s.n) s.k := s.isDiagSuperellipticSol.coprime_ax_pow_k
end SolutionProjections

/-! ### Section 1 (cont.): Gain Identities and Conditional Quality Bounds -/

section Gains
variable {n x y A B k : ℕ}

/-- Multiplicative factorization `q = G_a * G_p` for positive parameters with `y ≥ 2`. -/
theorem superellipticQuality_eq_approxGain_mul_powerGain (n : ℕ) (hx : 1 ≤ x) (hy : 2 ≤ y)
    (hA : 1 ≤ A) (hB : 1 ≤ B) (hk : 1 ≤ k) :
    superellipticQuality n x y A B k = approxGain n x y A B k * powerGain x y A B k := by
  have hlogP := (log_termProduct_pos hx hy hA hB hk).ne'
  rw [superellipticQuality_def, approxGain_def, powerGain_def]; field_simp

/-- For `x, A, B, k ≥ 1` and `y ≥ 2`, the power gain satisfies `1 ≤ G_p`. -/
theorem one_le_powerGain (hx : 1 ≤ x) (hy : 2 ≤ y) (hA : 1 ≤ A) (hB : 1 ≤ B) (hk : 1 ≤ k) :
    1 ≤ powerGain x y A B k := by
  rw [powerGain_def, one_le_div (log_radical_termProduct_pos hx hy hA hB hk)]
  exact log_radical_termProduct_le_log_termProduct hx (by omega) hA hB hk

/-- For `x, A, B, k ≥ 1` and `y ≥ 2`, the power gain is strictly positive. -/
theorem powerGain_pos (hx : 1 ≤ x) (hy : 2 ≤ y) (hA : 1 ≤ A) (hB : 1 ≤ B) (hk : 1 ≤ k) :
    0 < powerGain x y A B k := lt_of_lt_of_le zero_lt_one (one_le_powerGain hx hy hA hB hk)

/-- Every positive superelliptic solution has strictly positive approximation gain `G_a > 0`. -/
theorem IsPosSuperellipticSol.approxGain_pos (h : IsPosSuperellipticSol n x y A B k) :
    0 < approxGain n x y A B k := by
  rw [approxGain_def, h.max_eq_by_pow]
  exact div_pos (Real.log_pos (by exact_mod_cast (by linarith [h.two_le_by_pow] : 1 < B * y ^ n)))
    (log_termProduct_pos h.one_le_x h.two_le_y h.one_le_A h.one_le_B h.one_le_k)

/-- Every positive superelliptic solution satisfies `G_a ≤ q`. -/
theorem IsPosSuperellipticSol.approxGain_le_superellipticQuality
    (h : IsPosSuperellipticSol n x y A B k) :
    approxGain n x y A B k ≤ superellipticQuality n x y A B k := by
  rw [superellipticQuality_eq_approxGain_mul_powerGain n h.one_le_x h.two_le_y h.one_le_A
    h.one_le_B h.one_le_k]
  exact le_mul_of_one_le_right h.approxGain_pos.le
    (one_le_powerGain h.one_le_x h.two_le_y h.one_le_A h.one_le_B h.one_le_k)

/-- Every positive superelliptic solution has strictly positive quality `q > 0`. -/
theorem IsPosSuperellipticSol.superellipticQuality_pos (h : IsPosSuperellipticSol n x y A B k) :
    0 < superellipticQuality n x y A B k :=
  h.approxGain_pos.trans_le h.approxGain_le_superellipticQuality

/-- For any positive superelliptic solution, `abcTripleQuality (A * x ^ n) k (B * y ^ n)` equals
`superellipticQuality n x y A B k`. -/
theorem IsPosSuperellipticSol.abcTripleQuality_eq_superellipticQuality
    (h : IsPosSuperellipticSol n x y A B k) :
    abcTripleQuality (A * x ^ n) k (B * y ^ n) = superellipticQuality n x y A B k := by
  rw [abcTripleQuality_def, superellipticQuality_def, h.max_eq_by_pow,
    radical_associated_abc_triple h.one_le_n]

/-- Specialization of `abcTripleQuality_eq_superellipticQuality` to coprime solutions. -/
theorem IsCoprimeSuperellipticSol.abcTripleQuality_eq_superellipticQuality
    (h : IsCoprimeSuperellipticSol n x y A B k) :
    abcTripleQuality (A * x ^ n) k (B * y ^ n) = superellipticQuality n x y A B k :=
  h.isPosSuperellipticSol.abcTripleQuality_eq_superellipticQuality

/-- Under `StrongAbcBound qMax`, every coprime superelliptic solution satisfies `q < qMax`. -/
theorem StrongAbcBound.superellipticQuality_lt {qMax : ℝ} (hAbc : StrongAbcBound qMax)
    (hSol : IsCoprimeSuperellipticSol n x y A B k) : superellipticQuality n x y A B k < qMax := by
  rw [← hSol.abcTripleQuality_eq_superellipticQuality]
  exact (strongAbcBound_iff qMax).mp hAbc (A * x ^ n) k (B * y ^ n)
    hSol.isPosSuperellipticSol.ax_pow_pos (by linarith [hSol.one_le_k]) hSol.coprime_ax_pow_k
    hSol.eq_pow_add.symm

/-- Under `StrongAbcBound qMax`, every coprime superelliptic solution satisfies `G_a < qMax`. -/
theorem StrongAbcBound.approxGain_lt {qMax : ℝ} (hAbc : StrongAbcBound qMax)
    (hSol : IsCoprimeSuperellipticSol n x y A B k) : approxGain n x y A B k < qMax :=
  hSol.isPosSuperellipticSol.approxGain_le_superellipticQuality.trans_lt
    (hAbc.superellipticQuality_lt hSol)

/-- Under `ExplicitAbcConjectureWithExponent qMax`, every coprime superelliptic solution
satisfies `q < qMax`. -/
theorem explicitAbcConjectureWithExponent_superellipticQuality_lt {qMax : ℝ}
    (hAbc : ExplicitAbcConjectureWithExponent qMax)
    (hSol : IsCoprimeSuperellipticSol n x y A B k) : superellipticQuality n x y A B k < qMax :=
  ((strongAbcBound_iff_explicitAbcConjectureWithExponent qMax).mpr hAbc).superellipticQuality_lt
    hSol
end Gains

/-! ### Section 2: Unconditional Structural Lower Bound for `G_a` -/

section StructuralLowerBound
variable {n x y A B k : ℕ}

private lemma log_by_pow_eq (hy : 2 ≤ y) (hB : 1 ≤ B) :
    Real.log ((B * y ^ n : ℕ) : ℝ) = (n : ℝ) * Real.log (y : ℝ) + Real.log (B : ℝ) := by
  have hB0 : (B : ℝ) ≠ 0 := by exact_mod_cast (by omega : B ≠ 0)
  have hy0 : (y : ℝ) ^ n ≠ 0 := pow_ne_zero n (by exact_mod_cast (by omega : y ≠ 0))
  rw [Nat.cast_mul, Nat.cast_pow, Real.log_mul hB0 hy0, Real.log_pow]; ring

private lemma log_by_pow_pos (hn : 1 ≤ n) (hy : 2 ≤ y) (hB : 1 ≤ B) :
    0 < (n : ℝ) * Real.log (y : ℝ) + Real.log (B : ℝ) :=
  add_pos_of_pos_of_nonneg (mul_pos (by exact_mod_cast hn)
    (Real.log_pos (by exact_mod_cast (by omega : 1 < y)))) (Real.log_nonneg (by exact_mod_cast hB))

/-- For `n ≥ 1`, `y ≥ 2`, and `A, B ≥ 1`, `structuralApproxGainMin n y A B` is strictly positive.
-/
theorem structuralApproxGainMin_pos (hn : 1 ≤ n) (hy : 2 ≤ y) (hA : 1 ≤ A) (hB : 1 ≤ B) :
    0 < structuralApproxGainMin n y A B := by
  rw [structuralApproxGainMin_def]
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by linarith [show (1 : ℝ) ≤ n by exact_mod_cast hn]
  have hAB := Real.log_nonneg (x := ((A * B : ℕ) : ℝ)) (by exact_mod_cast Nat.mul_pos hA hB)
  have hL := log_by_pow_pos hn hy hB; positivity

/-- Equivalent expression for `structuralApproxGainMin` using `Real.log (B * y ^ n)`. -/
theorem structuralApproxGainMin_eq_div_log_by_pow (hn : 1 ≤ n) (hy : 2 ≤ y) (hB : 1 ≤ B) :
    structuralApproxGainMin n y A B = (n : ℝ) / ((n : ℝ) + 2 +
      ((n : ℝ) - 1) * Real.log ((A * B : ℕ) : ℝ) / Real.log ((B * y ^ n : ℕ) : ℝ)) := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hL_eq := log_by_pow_eq (n := n) hy hB
  have hL0 : Real.log ((B * y ^ n : ℕ) : ℝ) ≠ 0 := hL_eq ▸ (log_by_pow_pos hn hy hB).ne'
  rw [structuralApproxGainMin_def, ← hL_eq]; field_simp

/-- Unconditional structural lower bound on `G_a` (Theorem 1): for any positive integer solution
`B * y ^ n = A * x ^ n + k` with `n ≥ 1` and `y ≥ 2`,
`structuralApproxGainMin n y A B < approxGain n x y A B k`. -/
theorem structuralApproxGainMin_lt_approxGain (hn : 1 ≤ n) (hx : 1 ≤ x) (hy : 2 ≤ y) (hA : 1 ≤ A)
    (hB : 1 ≤ B) (hk : 1 ≤ k) (heq : B * y ^ n = A * x ^ n + k) :
    structuralApproxGainMin n y A B < approxGain n x y A B k := by
  have hSol : IsPosSuperellipticSol n x y A B k :=
    (isPosSuperellipticSol_iff ..).mpr ⟨hn, hx, hy, hA, hB, hk, heq⟩
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hlogP_pos := log_termProduct_pos hx hy hA hB hk
  have hlogC_eq := log_by_pow_eq (n := n) hy hB
  have hlogC_pos : 0 < Real.log ((B * y ^ n : ℕ) : ℝ) := hlogC_eq ▸ log_by_pow_pos hn hy hB
  have hlogP_sum := log_termProduct_eq hx (by omega : 1 ≤ y) hA hB hk
  have hlogAB : Real.log ((A * B : ℕ) : ℝ) = Real.log (A : ℝ) + Real.log (B : ℝ) := by
    rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
  have hlogk_lt : Real.log (k : ℝ) < Real.log ((B * y ^ n : ℕ) : ℝ) :=
    Real.log_lt_log (by exact_mod_cast (by omega : 0 < k)) (by exact_mod_cast hSol.k_lt_by_pow)
  have hlogx_lt :
      Real.log (x : ℝ) < (Real.log ((B * y ^ n : ℕ) : ℝ) - Real.log (A : ℝ)) / (n : ℝ) := by
    rw [lt_div_iff₀ hn_pos]; linarith [hSol.log_ax_pow_lt]
  have hlogy_eq :
      Real.log (y : ℝ) = (Real.log ((B * y ^ n : ℕ) : ℝ) - Real.log (B : ℝ)) / (n : ℝ) := by
    rw [eq_div_iff hn0]; linarith [hlogC_eq]
  set D : ℝ := ((n : ℝ) + 2) / (n : ℝ) + ((n : ℝ) - 1) * Real.log ((A * B : ℕ) : ℝ) /
    ((n : ℝ) * ((n : ℝ) * Real.log (y : ℝ) + Real.log (B : ℝ)))
  have hCD : Real.log ((B * y ^ n : ℕ) : ℝ) * D =
      (((n : ℝ) + 2) / (n : ℝ)) * Real.log ((B * y ^ n : ℕ) : ℝ) +
        (((n : ℝ) - 1) / (n : ℝ)) * (Real.log (A : ℝ) + Real.log (B : ℝ)) := by
    simp only [D, ← hlogC_eq, hlogAB]; have := hlogC_pos.ne'; field_simp
  have hlogP_lt :
      Real.log ((termProduct x y A B k : ℕ) : ℝ) < Real.log ((B * y ^ n : ℕ) : ℝ) * D := by
    have hcalc : (Real.log ((B * y ^ n : ℕ) : ℝ) - Real.log (A : ℝ)) / (n : ℝ) +
        (Real.log ((B * y ^ n : ℕ) : ℝ) - Real.log (B : ℝ)) / (n : ℝ) + Real.log (A : ℝ) +
        Real.log (B : ℝ) + Real.log ((B * y ^ n : ℕ) : ℝ) =
        (((n : ℝ) + 2) / (n : ℝ)) * Real.log ((B * y ^ n : ℕ) : ℝ) +
          (((n : ℝ) - 1) / (n : ℝ)) * (Real.log (A : ℝ) + Real.log (B : ℝ)) := by
      field_simp; ring
    linarith [hlogP_sum, hlogx_lt, hlogy_eq, hlogk_lt, hcalc, hCD]
  have hD_pos : 0 < D := pos_of_mul_pos_right (hlogP_pos.trans hlogP_lt) hlogC_pos.le
  rw [structuralApproxGainMin_def, approxGain_def, hSol.max_eq_by_pow]
  change 1 / D < Real.log ((B * y ^ n : ℕ) : ℝ) / Real.log ((termProduct x y A B k : ℕ) : ℝ)
  rwa [div_lt_div_iff₀ hD_pos hlogP_pos, one_mul]

/-- Literal Theorem 1 statement with `B * y ^ n > A * x ^ n` in place of `1 ≤ k`. -/
theorem structuralApproxGainMin_lt_approxGain_of_lt (hn : 1 ≤ n) (hx : 1 ≤ x) (hy : 2 ≤ y)
    (hA : 1 ≤ A) (hB : 1 ≤ B) (heq : B * y ^ n = A * x ^ n + k) (hgt : A * x ^ n < B * y ^ n) :
    structuralApproxGainMin n y A B < approxGain n x y A B k :=
  structuralApproxGainMin_lt_approxGain hn hx hy hA hB (by omega) heq

/-- Predicate version of `structuralApproxGainMin_lt_approxGain` for any `IsPosSuperellipticSol`.
-/
theorem IsPosSuperellipticSol.structuralApproxGainMin_lt_approxGain
    (h : IsPosSuperellipticSol n x y A B k) :
    structuralApproxGainMin n y A B < approxGain n x y A B k :=
  Papers.arxiv_2602_19061.structuralApproxGainMin_lt_approxGain h.one_le_n h.one_le_x
    h.two_le_y h.one_le_A h.one_le_B h.one_le_k h.eq_pow_add

/-- Structure version of `structuralApproxGainMin_lt_approxGain` for `IsDiagSuperellipticSol`. -/
theorem IsDiagSuperellipticSol.structuralApproxGainMin_lt_approxGain
    (h : IsDiagSuperellipticSol n x y A B k) :
    structuralApproxGainMin n y A B < approxGain n x y A B k :=
  h.isPosSuperellipticSol.structuralApproxGainMin_lt_approxGain

/-- Structure version of `structuralApproxGainMin_lt_approxGain` for `DiagSuperellipticSol`. -/
theorem DiagSuperellipticSol.structuralApproxGainMin_lt_approxGain (s : DiagSuperellipticSol) :
    structuralApproxGainMin s.n s.y s.A s.B < approxGain s.n s.x s.y s.A s.B s.k :=
  s.isPosSuperellipticSol.structuralApproxGainMin_lt_approxGain
end StructuralLowerBound

end Papers.arxiv_2602_19061

end
