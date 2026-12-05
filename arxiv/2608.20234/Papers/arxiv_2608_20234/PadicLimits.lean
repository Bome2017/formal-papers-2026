module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claude Gravel, "Algorithms, Complexity, and
   Entropy of the Bernard-Letac Fair-Sampling Construction", arXiv:2608.20234 (v2),
   https://arxiv.org/abs/2608.20234. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_20234.Defs
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.NumberTheory.Padics.RingHoms

import Mathlib.Data.ZMod.Units
import TauCeti.NumberTheory.Padics.RingHoms

/-!
# p-adic Limits of Multinomial Coefficients

This module formalizes the `p`-adic convergence theorem for multinomial coefficients under scaling
by powers of `p`, the `p`-adic limit `L(x) ∈ ℤ_[p]`, the stronger congruence modulo `p ^ (3 * K)`
for primes `p ≥ 5`, and a Case-1 discrepancy analysis with a sharp repair for the truncated
`p`-adic limit algorithm.

## Main declarations

- `natPadicOrderZ`, `monOrderVal`: integer `p`-adic order in `ℕ∞` and finite natural order
  `v_p(x) ∈ ℕ` of a nonzero element `x : I →₀ ℕ`.
- `padicValNat_multinomialCoeff_p_nsmul`, `padicValNat_multinomialCoeff_pow_nsmul`: invariance of
  `v_p(c(x))` under scaling `x` by powers of `p`.
- `thm_padic_dvd`, `thm_padic`, `thm_padic_padicValInt`: the `p`-adic increment bound
  `v_p(c(p^n • x) - c(p^(n-1) • x)) ≥ n + v_p(x) + v_p(c(x))`.
- `thm_padic_dvd_of_five_le`, `thm_padic_of_five_le`: Wolstenholme-type improvement giving
  exponent `3 * (n + v_p(x)) + v_p(c(x))` when `5 ≤ p`.
- `padicLimit`, `toZModPow_padicLimit`, `padicLimit_appr`, `tendsto_multinomialCoeff_padicLimit`:
  construction and convergence of `L(x) = lim_{n → ∞} c(p^n • x) ∈ ℤ_[p]`.
- `algPadicLoop`, `algPadic`: literal formalization of the early-exit modular iteration.
- `counterexampleVec`, `prop_alg5_counterexample`: verified Case-1 counterexample at `p = 5`,
  `N = 10`, `x = (1, 2, 4, 14890)` where early termination returns `223870 ≠ 4130120`.
- `algPadicRepairedRun`, `algPadicRepaired`, `algPadicRepairedSteps`, `algPadicRepaired_eq_appr`,
  `prop_alg5_repaired`: sharp `N`-iteration repair matching `(padicLimit p x).appr N`.

## Source correspondence

Read against `manuscript_arxiv_v2.tex` (`arXiv:2608.20234v2`):

- Section 2 (`\label{thm:padic}`, L415–422): `thm_padic_dvd`, `thm_padic`, `padicLimit`,
  `tendsto_multinomialCoeff_padicLimit`.
- Section 2 (`\label{prop:alg5}`, L426–429; `\label{alg:padic}`, L439–456): `algPadic`,
  `prop_alg5_counterexample` (Case-1 discrepancy), and `algPadicRepaired`, `prop_alg5_repaired`
  (sharp repair).

## Formalization Notes

Case-1 discrepancy in `\label{alg:padic}` and `\label{prop:alg5}` (L426–456, unchanged from `v1` to
`v2`): exiting as soon as `c(p^k x) ≡ c(p^(k-1) x) (mod p^N)` is unsound, as demonstrated at
`p = 5`, `N = 10`, `x = (1, 2, 4, 14890)`. Removing the premature early exit restores exactness in
`N` iterations.
-/

public section

open scoped BigOperators
open Filter Topology

namespace Papers.arxiv_2608_20234

/-! ### Integer p-adic orders and finite monoid orders -/

section Orders

variable {I : Type*}

/-- The `p`-adic order `v_p(z) ∈ ℕ∞` of an integer `z : ℤ`, with `v_p(0) = ⊤`. -/
noncomputable def natPadicOrderZ (p : ℕ) (z : ℤ) : ℕ∞ :=
  if z = 0 then ⊤ else (padicValInt p z : ℕ∞)

/-- Definitional unfolding of `natPadicOrderZ`. -/
lemma natPadicOrderZ_def (p : ℕ) (z : ℤ) :
    natPadicOrderZ p z = if z = 0 then ⊤ else (padicValInt p z : ℕ∞) := by rfl

/-- `natPadicOrderZ p 0 = ⊤`. -/
@[simp, grind =] lemma natPadicOrderZ_zero (p : ℕ) : natPadicOrderZ p 0 = ⊤ := by
  simp [natPadicOrderZ_def]

/-- For `z ≠ 0`, `natPadicOrderZ p z = (padicValInt p z : ℕ∞)`. -/
@[simp, grind =] lemma natPadicOrderZ_of_ne_zero {p : ℕ} {z : ℤ} (hz : z ≠ 0) :
    natPadicOrderZ p z = (padicValInt p z : ℕ∞) := by
  simp [natPadicOrderZ_def, hz]

/-- On nonnegative integers, `natPadicOrderZ` agrees with `natPadicOrder`. -/
lemma natPadicOrderZ_natCast (p n : ℕ) :
    natPadicOrderZ p (n : ℤ) = natPadicOrder p n := by
  rw [natPadicOrderZ_def, natPadicOrder_def]
  by_cases hn : n = 0
  · subst hn; simp
  · simp [hn, padicValInt.of_nat, Nat.padicValNat_def]

/-- Characterization of `(k : ℕ∞) ≤ natPadicOrderZ p z` via divisibility by `(p : ℤ) ^ k`. -/
lemma le_natPadicOrderZ_iff {p : ℕ} [Fact p.Prime] (k : ℕ) (z : ℤ) :
    (k : ℕ∞) ≤ natPadicOrderZ p z ↔ (p : ℤ) ^ k ∣ z := by
  by_cases hz : z = 0
  · subst hz; simp
  · rw [natPadicOrderZ_of_ne_zero hz, ENat.natCast_le_natCast, padicValInt_dvd_iff]
    simp [hz]

/-- Divisibility `(p : ℤ) ^ k ∣ z` implies `(k : ℕ∞) ≤ natPadicOrderZ p z`. -/
lemma le_natPadicOrderZ_of_dvd {p : ℕ} [Fact p.Prime] {k : ℕ} {z : ℤ} (h : (p : ℤ) ^ k ∣ z) :
    (k : ℕ∞) ≤ natPadicOrderZ p z :=
  (le_natPadicOrderZ_iff k z).mpr h

/-- Finite natural `p`-adic order `v_p(x).toNat` of `x : I →₀ ℕ`. -/
noncomputable def monOrderVal (p : ℕ) (x : I →₀ ℕ) : ℕ :=
  (monOrder p x).toNat

/-- Definitional unfolding of `monOrderVal`. -/
lemma monOrderVal_def (p : ℕ) (x : I →₀ ℕ) : monOrderVal p x = (monOrder p x).toNat := by rfl

/-- For `x ≠ 0`, `monOrder p x` is finite (`≠ ⊤`). -/
lemma monOrder_ne_top_of_ne_zero (p : ℕ) {x : I →₀ ℕ} (hx : x ≠ 0) : monOrder p x ≠ ⊤ := by
  have hne : x.support.Nonempty := Finsupp.support_nonempty_iff.mpr hx
  obtain ⟨i, hi⟩ := hne
  have hxi : x i ≠ 0 := Finsupp.mem_support_iff.mp hi
  have hle : monOrder p x ≤ natPadicOrder p (x i) := by
    rw [monOrder_def]
    exact iInf_le (fun j ↦ natPadicOrder p (x j)) i
  rw [natPadicOrder_of_ne_zero hxi] at hle
  exact ne_top_of_le_ne_top (ENat.natCast_ne_top _) hle

/-- For `x ≠ 0`, `(monOrderVal p x : ℕ∞) = monOrder p x`. -/
@[simp] lemma coe_monOrderVal (p : ℕ) {x : I →₀ ℕ} (hx : x ≠ 0) :
    (monOrderVal p x : ℕ∞) = monOrder p x := by
  rw [monOrderVal_def]
  exact ENat.natCast_toNat (monOrder_ne_top_of_ne_zero p hx)

/-- `monOrderVal p x ≤ padicValNat p (x i)` for every coordinate with `x i ≠ 0`. -/
lemma monOrderVal_le_padicValNat (p : ℕ) {x : I →₀ ℕ} (hx : x ≠ 0) {i : I} (hi : x i ≠ 0) :
    monOrderVal p x ≤ padicValNat p (x i) := by
  rw [← ENat.natCast_le_natCast, coe_monOrderVal p hx, ← natPadicOrder_of_ne_zero hi, monOrder_def]
  exact iInf_le (fun j ↦ natPadicOrder p (x j)) i

/-- `p ^ monOrderVal p x` divides every coordinate `x i` when `x ≠ 0`. -/
lemma pow_monOrderVal_dvd (p : ℕ) [Fact p.Prime] {x : I →₀ ℕ} (hx : x ≠ 0) (i : I) :
    p ^ monOrderVal p x ∣ x i := by
  by_cases hi : x i = 0
  · simp [hi]
  · have hle := monOrderVal_le_padicValNat p hx hi
    rw [Nat.padicValNat_def] at hle
    exact (multiplicity_dvd_iff_le hi).mpr hle

/-- Every nonzero `x : I →₀ ℕ` attains `monOrderVal p x` at some support index. -/
lemma exists_padicValNat_eq_monOrderVal (p : ℕ) {x : I →₀ ℕ} (hx : x ≠ 0) :
    ∃ i ∈ x.support, padicValNat p (x i) = monOrderVal p x := by
  have hne : x.support.Nonempty := Finsupp.support_nonempty_iff.mpr hx
  obtain ⟨i₀, hi₀, hmin⟩ := x.support.exists_min_image (fun i ↦ padicValNat p (x i)) hne
  refine ⟨i₀, hi₀, le_antisymm ?_ (monOrderVal_le_padicValNat p hx
    (Finsupp.mem_support_iff.mp hi₀))⟩
  rw [← ENat.natCast_le_natCast, coe_monOrderVal p hx, monOrder_def]
  refine le_iInf fun j ↦ ?_
  by_cases hj : x j = 0
  · simp [hj]
  · rw [natPadicOrder_of_ne_zero hj, ENat.natCast_le_natCast]
    exact hmin j (Finsupp.mem_support_iff.mpr hj)

end Orders

/-! ### Coprime factorial products and scaling invariance -/

section CoprimeProducts

variable {I : Type*}

private def coprimeProd (p n : ℕ) : ℕ :=
  ∏ u ∈ (Finset.Icc 1 n).filter (¬ p ∣ ·), u

private lemma prod_Icc_eq_factorial (N : ℕ) : ∏ j ∈ Finset.Icc 1 N, j = Nat.factorial N := by
  induction N with
  | zero => simp
  | succ k ih =>
    have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.prod_insert (by simp [Finset.mem_Icc]), ih, Nat.factorial_succ]

private lemma factorial_mul_eq_pow_mul_factorial_mul_coprimeProd {p : ℕ} (hp : 0 < p) (N : ℕ) :
    Nat.factorial (p * N) = p ^ N * Nat.factorial N * coprimeProd p (p * N) := by
  rw [← prod_Icc_eq_factorial (p * N), coprimeProd]
  rw [← Finset.prod_filter_mul_prod_filter_not (Finset.Icc 1 (p * N)) (p ∣ ·)]
  congr 1
  have hbij : ∏ k ∈ (Finset.Icc 1 (p * N)).filter (p ∣ ·), k =
      ∏ j ∈ Finset.Icc 1 N, (p * j) := by
    refine (Finset.prod_bij (fun j _ ↦ p * j) ?_ ?_ ?_ ?_).symm
    · intro j hj
      simp only [Finset.mem_Icc] at hj
      simp only [Finset.mem_filter, Finset.mem_Icc, dvd_mul_right, and_true]
      exact ⟨Nat.mul_pos hp hj.1, Nat.mul_le_mul_left p hj.2⟩
    · intro j₁ _ j₂ _ h
      exact Nat.mul_left_cancel hp h
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_Icc] at hk
      obtain ⟨⟨hk1, hkN⟩, ⟨j, rfl⟩⟩ := hk
      refine ⟨j, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
      · by_contra hj0
        have hjz : j = 0 := by omega
        subst hjz
        simp at hk1
      · exact Nat.le_of_mul_le_mul_left hkN hp
    · intro j _; rfl
  rw [hbij, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel,
    prod_Icc_eq_factorial]

private lemma coprime_coprimeProd (p : ℕ) [hp : Fact p.Prime] (n : ℕ) :
    Nat.Coprime p (coprimeProd p n) := by
  rw [coprimeProd]
  refine Nat.Coprime.prod_right fun u hu ↦ ?_
  rw [Finset.mem_filter] at hu
  exact hp.out.coprime_iff_not_dvd.mpr hu.2

private lemma support_nsmul_eq {m : ℕ} (hm : m ≠ 0) (y : I →₀ ℕ) :
    (m • y).support = y.support := by
  ext i
  simp [Finsupp.mem_support_iff, hm]

private lemma prod_coprimeProd_mul_multinomialCoeff_p_nsmul {p : ℕ} (hp : 0 < p) (y : I →₀ ℕ) :
    (∏ i ∈ y.support, coprimeProd p (p * y i)) * multinomialCoeff (p • y) =
      multinomialCoeff y * coprimeProd p (p * monWeight y) := by
  have hspec_py := multinomialCoeff_spec (p • y)
  have hspec_y := multinomialCoeff_spec y
  rw [monWeight_nsmul, support_nsmul_eq hp.ne' y] at hspec_py
  have hfac_lhs :
      ∏ i ∈ y.support, Nat.factorial ((p • y) i) =
        p ^ monWeight y * (∏ i ∈ y.support, Nat.factorial (y i)) *
          (∏ i ∈ y.support, coprimeProd p (p * y i)) := by
    have h1 : ∏ i ∈ y.support, Nat.factorial ((p • y) i) =
        ∏ i ∈ y.support, (p ^ y i * Nat.factorial (y i) * coprimeProd p (p * y i)) := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
      exact factorial_mul_eq_pow_mul_factorial_mul_coprimeProd hp (y i)
    rw [h1, Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    congr 2
    rw [monWeight_def, Finsupp.sum]
  rw [hfac_lhs, factorial_mul_eq_pow_mul_factorial_mul_coprimeProd hp (monWeight y),
    ← hspec_y] at hspec_py
  set A := p ^ monWeight y * ∏ i ∈ y.support, Nat.factorial (y i)
  have hA : 0 < A := by
    refine mul_pos (pow_pos hp _) (Finset.prod_pos fun i _ ↦ Nat.factorial_pos _)
  have hlin : A * ((∏ i ∈ y.support, coprimeProd p (p * y i)) * multinomialCoeff (p • y)) =
      A * (multinomialCoeff y * coprimeProd p (p * monWeight y)) := by
    calc
      A * ((∏ i ∈ y.support, coprimeProd p (p * y i)) * multinomialCoeff (p • y))
          = (A * ∏ i ∈ y.support, coprimeProd p (p * y i)) * multinomialCoeff (p • y) := by ring
      _ = A * multinomialCoeff y * coprimeProd p (p * monWeight y) := by
          simpa [A, mul_assoc] using hspec_py
      _ = A * (multinomialCoeff y * coprimeProd p (p * monWeight y)) := by ring
  exact Nat.mul_left_cancel hA hlin

/-- Scaling `x` by `p` preserves `padicValNat p (multinomialCoeff x)`. -/
theorem padicValNat_multinomialCoeff_p_nsmul (p : ℕ) [hp : Fact p.Prime] (x : I →₀ ℕ) :
    padicValNat p (multinomialCoeff (p • x)) = padicValNat p (multinomialCoeff x) := by
  have hid := prod_coprimeProd_mul_multinomialCoeff_p_nsmul hp.out.pos x
  have hcopL : Nat.Coprime p (∏ i ∈ x.support, coprimeProd p (p * x i)) :=
    Nat.Coprime.prod_right fun i _ ↦ coprime_coprimeProd p (p * x i)
  have hcopR : Nat.Coprime p (coprimeProd p (p * monWeight x)) :=
    coprime_coprimeProd p (p * monWeight x)
  have hvalL : multiplicity p (∏ i ∈ x.support, coprimeProd p (p * x i)) = 0 :=
    multiplicity_eq_zero_of_not_dvd (hp.out.coprime_iff_not_dvd.mp hcopL)
  have hvalR : multiplicity p (coprimeProd p (p * monWeight x)) = 0 :=
    multiplicity_eq_zero_of_not_dvd (hp.out.coprime_iff_not_dvd.mp hcopR)
  have hposL : (∏ i ∈ x.support, coprimeProd p (p * x i)) ≠ 0 := by
    intro h0
    rw [h0] at hcopL
    exact hp.out.ne_one (Nat.coprime_zero_right p |>.mp hcopL)
  have hposR : coprimeProd p (p * monWeight x) ≠ 0 := by
    intro h0
    rw [h0] at hcopR
    exact hp.out.ne_one (Nat.coprime_zero_right p |>.mp hcopR)
  have hmul := congrArg (multiplicity p) hid
  rw [Nat.multiplicity_mul hposL (multinomialCoeff_pos _).ne',
    Nat.multiplicity_mul (multinomialCoeff_pos _).ne' hposR,
    hvalL, hvalR, zero_add, add_zero] at hmul
  simpa only [Nat.padicValNat_def] using hmul

/-- Scaling `x` by `p ^ k` preserves `padicValNat p (multinomialCoeff x)`. -/
theorem padicValNat_multinomialCoeff_pow_nsmul (p : ℕ) [Fact p.Prime] (k : ℕ)
    (x : I →₀ ℕ) :
    padicValNat p (multinomialCoeff ((p ^ k) • x)) = padicValNat p (multinomialCoeff x) := by
  induction k with
  | zero => simp
  | succ m ih =>
    have hsm : (p ^ (m + 1)) • x = p • ((p ^ m) • x) := by
      rw [pow_succ', mul_smul]
    rw [hsm, padicValNat_multinomialCoeff_p_nsmul, ih]

private lemma coprimeProd_pow_mul_eq_prod {p K : ℕ} (hK : 1 ≤ K) (q : ℕ) :
    coprimeProd p (p ^ K * q) =
      ∏ b ∈ Finset.range q, ∏ r ∈ (Finset.Icc 1 (p ^ K)).filter (¬ p ∣ ·), (b * p ^ K + r) := by
  induction q with
  | zero => simp [coprimeProd]
  | succ q ih =>
    rw [Finset.prod_range_succ, ← ih, mul_add, mul_one, coprimeProd, coprimeProd]
    have hsplit : Finset.Icc 1 (p ^ K * q + p ^ K) =
        Finset.Icc 1 (p ^ K * q) ∪ Finset.Icc (p ^ K * q + 1) (p ^ K * q + p ^ K) := by
      ext m; simp only [Finset.mem_union, Finset.mem_Icc]; omega
    have hdisj : Disjoint (Finset.Icc 1 (p ^ K * q))
        (Finset.Icc (p ^ K * q + 1) (p ^ K * q + p ^ K)) := by
      rw [Finset.disjoint_left]
      intro m hm1 hm2
      simp only [Finset.mem_Icc] at hm1 hm2
      omega
    rw [hsplit, Finset.filter_union, Finset.prod_union (hdisj.mono (Finset.filter_subset _ _)
      (Finset.filter_subset _ _))]
    congr 1
    have himg : Finset.Icc (p ^ K * q + 1) (p ^ K * q + p ^ K) =
        (Finset.Icc 1 (p ^ K)).image (fun r ↦ q * p ^ K + r) := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_image]
      constructor
      · intro hm
        refine ⟨m - p ^ K * q, ⟨by omega, by omega⟩, ?_⟩
        rw [Nat.mul_comm q (p ^ K)]
        omega
      · rintro ⟨r, hr, rfl⟩
        rw [Nat.mul_comm q (p ^ K)]
        omega
    rw [himg, Finset.filter_image, Finset.prod_image (fun a _ b _ h ↦ Nat.add_left_cancel h)]
    refine Finset.prod_congr (Finset.filter_congr fun r _ ↦ ?_) fun _ _ ↦ rfl
    have hpK : p ∣ q * p ^ K := dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) q
    simp [Nat.dvd_add_right hpK]

private lemma coprimeProd_pow_mul_zmod (p : ℕ) {K : ℕ} (hK : 1 ≤ K) (q : ℕ) :
    (coprimeProd p (p ^ K * q) : ZMod (p ^ K)) = (coprimeProd p (p ^ K) : ZMod (p ^ K)) ^ q := by
  rw [coprimeProd_pow_mul_eq_prod hK q, Nat.cast_prod, coprimeProd]
  have hblock : ∀ b ∈ Finset.range q,
      ((∏ r ∈ (Finset.Icc 1 (p ^ K)).filter (¬ p ∣ ·), (b * p ^ K + r) : ℕ) : ZMod (p ^ K)) =
        (∏ r ∈ (Finset.Icc 1 (p ^ K)).filter (¬ p ∣ ·), r : ZMod (p ^ K)) := by
    intro b _
    push_cast
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    simp [← Nat.cast_pow]
  rw [Finset.prod_congr rfl hblock, Finset.prod_const, Finset.card_range]
  push_cast
  rfl

private lemma coprime_of_mem_filter_Icc (p : ℕ) [hp : Fact p.Prime] {M r : ℕ}
    (hr : r ∈ (Finset.Icc 1 M).filter (¬ p ∣ ·)) (d : ℕ) :
    Nat.Coprime r (p ^ d) := by
  rw [Finset.mem_filter] at hr
  exact (hp.out.coprime_iff_not_dvd.mpr hr.2).symm.pow_right d

private lemma zmod_castHom_inv {m₁ m₂ : ℕ} (hdvd : m₁ ∣ m₂) {r : ℕ}
    (hr2 : IsUnit (r : ZMod m₂)) :
    ZMod.castHom hdvd (ZMod m₁) (r : ZMod m₂)⁻¹ = (r : ZMod m₁)⁻¹ := by
  refine (ZMod.inv_eq_of_mul_eq_one m₁ (r : ZMod m₁) _ ?_).symm
  have h1 : ZMod.castHom hdvd (ZMod m₁) ((r : ZMod m₂) * (r : ZMod m₂)⁻¹) = 1 := by
    rw [ZMod.mul_inv_of_unit _ hr2, map_one]
  simpa only [map_mul, map_natCast] using h1

private lemma prod_one_add_mul_of_pow_three_eq_zero {α R : Type*} [CommRing R]
    (s : Finset α) (f : α → R) {y : R} (hy : y ^ 3 = 0) :
    (2 : R) * ∏ r ∈ s, (1 + y * f r) =
      2 + 2 * y * (∑ r ∈ s, f r) + y ^ 2 * ((∑ r ∈ s, f r) ^ 2 - ∑ r ∈ s, (f r) ^ 2) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.sum_insert ha]
    set E₁ := ∑ r ∈ s, f r
    set Q := ∑ r ∈ s, (f r) ^ 2
    calc
      (2 : R) * ((1 + y * f a) * ∏ r ∈ s, (1 + y * f r))
          = (1 + y * f a) * ((2 : R) * ∏ r ∈ s, (1 + y * f r)) := by ring
      _ = (1 + y * f a) * (2 + 2 * y * E₁ + y ^ 2 * (E₁ ^ 2 - Q)) := by rw [ih]
      _ = 2 + 2 * y * (f a + E₁) + y ^ 2 * ((f a + E₁) ^ 2 - ((f a) ^ 2 + Q)) +
            y ^ 3 * (f a * (E₁ ^ 2 - Q)) := by ring
      _ = 2 + 2 * y * (f a + E₁) + y ^ 2 * ((f a + E₁) ^ 2 - ((f a) ^ 2 + Q)) := by
          rw [hy, zero_mul, add_zero]

private lemma sum_inv_sq_zmod_pow_eq_zero {p : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p)
    {K : ℕ} (hK : 1 ≤ K) :
    ∑ r ∈ (Finset.Icc 1 (p ^ K)).filter (¬ p ∣ ·), ((r : ZMod (p ^ K))⁻¹) ^ 2 = 0 := by
  set M := p ^ K
  set S := (Finset.Icc 1 M).filter (¬ p ∣ ·)
  have hM_pos : 0 < M := pow_pos hp.out.pos K
  have hunit_map : ∑ r ∈ S, ((r : ZMod M)⁻¹) ^ 2 =
      ∑ u : (ZMod M)ˣ, (((u⁻¹ : (ZMod M)ˣ) : ZMod M)) ^ 2 := by
    refine Finset.sum_bij (fun r hr ↦ ZMod.unitOfCoprime r (coprime_of_mem_filter_Icc p hr K))
      ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro r₁ hr₁ r₂ hr₂ h
      have h1 : (r₁ : ZMod M) = (r₂ : ZMod M) := congrArg (fun u : (ZMod M)ˣ ↦ (u : ZMod M)) h
      rw [Finset.mem_filter, Finset.mem_Icc] at hr₁ hr₂
      have hr₁_lt : r₁ < M := lt_of_le_of_ne hr₁.1.2 fun heq ↦ by
        rw [heq] at hr₁
        exact hr₁.2 (dvd_pow_self p (by omega))
      have hr₂_lt : r₂ < M := lt_of_le_of_ne hr₂.1.2 fun heq ↦ by
        rw [heq] at hr₂
        exact hr₂.2 (dvd_pow_self p (by omega))
      have hv := congrArg ZMod.val h1
      rwa [ZMod.val_natCast_of_lt hr₁_lt, ZMod.val_natCast_of_lt hr₂_lt] at hv
    · intro u _
      have : NeZero M := ⟨hM_pos.ne'⟩
      refine ⟨(u : ZMod M).val, ?_, Units.ext ?_⟩
      · have hcop := ZMod.val_coe_unit_coprime u
        have hlt := ZMod.val_lt (u : ZMod M)
        have hpos : 0 < (u : ZMod M).val := by
          by_contra hz
          have hv0 : (u : ZMod M).val = 0 := by omega
          rw [hv0, Nat.coprime_zero_left] at hcop
          have hM1 : M = 1 := hcop
          have : 1 < p ^ K := one_lt_pow₀ hp.out.one_lt (by omega)
          omega
        have hndvd : ¬ p ∣ (u : ZMod M).val := by
          intro hd
          have hdM : p ∣ M := dvd_pow_self p (by omega)
          have := Nat.dvd_gcd hd hdM
          rw [Nat.coprime_iff_gcd_eq_one.mp hcop] at this
          exact hp.out.ne_one (Nat.dvd_one.mp this)
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpos, hlt.le⟩, hndvd⟩
      · simp only [ZMod.coe_unitOfCoprime, ZMod.natCast_zmod_val]
    · intro r hr
      rw [← ZMod.coe_unitOfCoprime r (coprime_of_mem_filter_Icc p hr K), ZMod.inv_coe_unit]
  rw [hunit_map]
  have hinv : ∑ u : (ZMod M)ˣ, (((u⁻¹ : (ZMod M)ˣ) : ZMod M)) ^ 2 =
      ∑ u : (ZMod M)ˣ, (u : ZMod M) ^ 2 :=
    Fintype.sum_equiv (Equiv.inv (ZMod M)ˣ) _ _ (fun _ ↦ rfl)
  rw [hinv]
  have h2_ndvd : ¬ p ∣ 2 := fun h ↦ by
    have := Nat.le_of_dvd (by decide) h; omega
  have h2_cop : Nat.Coprime 2 M := (hp.out.coprime_iff_not_dvd.mpr h2_ndvd).symm.pow_right K
  let two : (ZMod M)ˣ := ZMod.unitOfCoprime 2 h2_cop
  have hmul2 : ∑ u : (ZMod M)ˣ, (u : ZMod M) ^ 2 =
      ∑ u : (ZMod M)ˣ, ((two * u : (ZMod M)ˣ) : ZMod M) ^ 2 :=
    (Fintype.sum_equiv (Equiv.mulLeft two) _ _ (fun _ ↦ rfl)).symm
  have h4 : ∑ u : (ZMod M)ˣ, (u : ZMod M) ^ 2 =
      4 * ∑ u : (ZMod M)ˣ, (u : ZMod M) ^ 2 := by
    calc
      ∑ u : (ZMod M)ˣ, (u : ZMod M) ^ 2
          = ∑ u : (ZMod M)ˣ, ((two : ZMod M) * (u : ZMod M)) ^ 2 := hmul2
      _ = ∑ u : (ZMod M)ˣ, (4 : ZMod M) * (u : ZMod M) ^ 2 := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          have htwo : (two : ZMod M) = 2 := rfl
          rw [htwo]
          ring
      _ = 4 * ∑ u : (ZMod M)ˣ, (u : ZMod M) ^ 2 := by rw [← Finset.mul_sum]
  have h3zero : (3 : ZMod M) * ∑ u : (ZMod M)ˣ, (u : ZMod M) ^ 2 = 0 := by
    have : (4 : ZMod M) * ∑ u : (ZMod M)ˣ, (u : ZMod M) ^ 2 -
        ∑ u : (ZMod M)ˣ, (u : ZMod M) ^ 2 = 0 := by rw [← h4, sub_self]
    calc
      (3 : ZMod M) * ∑ u : (ZMod M)ˣ, (u : ZMod M) ^ 2
          = 4 * ∑ u : (ZMod M)ˣ, (u : ZMod M) ^ 2 -
              ∑ u : (ZMod M)ˣ, (u : ZMod M) ^ 2 := by ring
      _ = 0 := this
  have h3_ndvd : ¬ p ∣ 3 := fun h ↦ by
    have := Nat.le_of_dvd (by decide) h; omega
  have h3_unit : IsUnit (3 : ZMod M) :=
    (ZMod.isUnit_natCast_iff_not_dvd_pow hp.out (by omega)).mpr h3_ndvd
  exact h3_unit.mul_left_cancel (by simpa only [mul_zero] using h3zero)

private lemma zmod_mul_pow_eq_zero_of_cast_eq_zero {p a b : ℕ} [hp : Fact p.Prime] (hab : a ≤ b)
    (z : ZMod (p ^ b)) (hz : ZMod.castHom (pow_dvd_pow p hab) (ZMod (p ^ a)) z = 0) :
    ((p ^ (b - a) : ℕ) : ZMod (p ^ b)) * z = 0 := by
  have : NeZero (p ^ b) := ⟨pow_ne_zero b hp.out.ne_zero⟩
  have hcast_val : (z.val : ZMod (p ^ a)) = 0 := by
    have hpow : p ^ a ∣ p ^ b := pow_dvd_pow p hab
    rw [← ZMod.cast_natCast hpow z.val, ZMod.natCast_zmod_val]
    simpa [ZMod.castHom_apply] using hz
  have hdvd : p ^ a ∣ z.val := (ZMod.natCast_eq_zero_iff z.val (p ^ a)).mp hcast_val
  obtain ⟨q, hq⟩ := hdvd
  have hz_eq : z = ((p ^ a : ℕ) : ZMod (p ^ b)) * (q : ZMod (p ^ b)) := by
    rw [← ZMod.natCast_zmod_val z, hq, Nat.cast_mul]
  rw [hz_eq, ← mul_assoc, ← Nat.cast_mul, ← pow_add, Nat.sub_add_cancel hab, ZMod.natCast_self,
    zero_mul]

private lemma sum_inv_zmod_pow_two_eq_zero {p : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p)
    {K : ℕ} (hK : 1 ≤ K) :
    ∑ r ∈ (Finset.Icc 1 (p ^ K)).filter (¬ p ∣ ·), (r : ZMod (p ^ (2 * K)))⁻¹ = 0 := by
  set M := p ^ K
  set M₂ := p ^ (2 * K)
  set S := (Finset.Icc 1 M).filter (¬ p ∣ ·)
  let P₂ : ZMod M₂ := (M : ZMod M₂)
  have hP₂_sq : P₂ ^ 2 = 0 := by
    simp only [P₂, M, ← Nat.cast_pow, ← pow_mul, mul_comm K 2]
    simp [M₂]
  let S₁ : ZMod M₂ := ∑ r ∈ S, (r : ZMod M₂)⁻¹
  let S₂ : ZMod M₂ := ∑ r ∈ S, ((r : ZMod M₂)⁻¹) ^ 2
  have hS₂_red : ZMod.castHom (pow_dvd_pow p (by omega : K ≤ 2 * K)) (ZMod M) S₂ = 0 := by
    rw [map_sum]
    calc
      ∑ r ∈ S, ZMod.castHom (pow_dvd_pow p (by omega : K ≤ 2 * K)) (ZMod M)
          (((r : ZMod M₂)⁻¹) ^ 2)
          = ∑ r ∈ S, ((r : ZMod M)⁻¹) ^ 2 := by
            refine Finset.sum_congr rfl fun r hr ↦ ?_
            have hr_unit : IsUnit (r : ZMod M₂) :=
              (ZMod.isUnit_natCast_iff_not_dvd_pow hp.out (by omega)).mpr
                (Finset.mem_filter.mp hr).2
            rw [map_pow, zmod_castHom_inv (pow_dvd_pow p (by omega : K ≤ 2 * K)) hr_unit]
      _ = 0 := sum_inv_sq_zmod_pow_eq_zero hp5 hK
  have hP₂_S₂ : P₂ * S₂ = 0 := by
    have hmul := zmod_mul_pow_eq_zero_of_cast_eq_zero (by omega : K ≤ 2 * K) S₂ hS₂_red
    have hsub : 2 * K - K = K := by omega
    rw [hsub] at hmul
    simpa only [P₂, M] using hmul
  have hbij : ∑ r ∈ S, ((M - r : ℕ) : ZMod M₂)⁻¹ = S₁ := by
    refine Finset.sum_bij (fun r _ ↦ M - r) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro r hr
      rw [Finset.mem_filter, Finset.mem_Icc] at hr ⊢
      have hr_lt : r < M := lt_of_le_of_ne hr.1.2 fun heq ↦ by
        rw [heq] at hr; exact hr.2 (dvd_pow_self p (by omega))
      have hdvdM : p ∣ M := dvd_pow_self p (by omega)
      refine ⟨⟨by omega, by omega⟩, fun hd ↦ ?_⟩
      have := Nat.dvd_sub hdvdM hd
      have hsub : M - (M - r) = r := by omega
      rw [hsub] at this
      exact hr.2 this
    · intro r₁ hr₁ r₂ hr₂ h
      rw [Finset.mem_filter, Finset.mem_Icc] at hr₁ hr₂
      omega
    · intro r hr
      rw [Finset.mem_filter, Finset.mem_Icc] at hr
      have hr_lt : r < M := lt_of_le_of_ne hr.1.2 fun heq ↦ by
        rw [heq] at hr; exact hr.2 (dvd_pow_self p (by omega))
      have hdvdM : p ∣ M := dvd_pow_self p (by omega)
      refine ⟨M - r, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩, ?_⟩
      · intro hd
        have := Nat.dvd_sub hdvdM hd
        have hsub : M - (M - r) = r := by omega
        rw [hsub] at this
        exact hr.2 this
      · omega
  have hpair : ∀ r ∈ S, (r : ZMod M₂)⁻¹ + ((M - r : ℕ) : ZMod M₂)⁻¹ =
      - P₂ * ((r : ZMod M₂)⁻¹) ^ 2 := by
    intro r hr
    have hr_mem := hr
    rw [Finset.mem_filter, Finset.mem_Icc] at hr_mem
    have hr_le : r ≤ M := hr_mem.1.2
    have hcast : ((M - r : ℕ) : ZMod M₂) = P₂ - (r : ZMod M₂) := by
      rw [Nat.cast_sub hr_le]
    have hndvd_sub : ¬ p ∣ (M - r) := by
      intro hd
      have hdvdM : p ∣ M := dvd_pow_self p (by omega)
      have := Nat.dvd_sub hdvdM hd
      have hsub : M - (M - r) = r := by omega
      rw [hsub] at this
      exact hr_mem.2 this
    have hu1 : IsUnit (r : ZMod M₂) :=
      (ZMod.isUnit_natCast_iff_not_dvd_pow hp.out (by omega)).mpr hr_mem.2
    have hu2 : IsUnit (P₂ - (r : ZMod M₂)) := by
      rw [← hcast]
      exact (ZMod.isUnit_natCast_iff_not_dvd_pow hp.out (by omega)).mpr hndvd_sub
    have hu12 : IsUnit ((r : ZMod M₂) * (P₂ - (r : ZMod M₂))) := hu1.mul hu2
    rw [hcast]
    refine hu12.mul_left_cancel ?_
    calc
      (r : ZMod M₂) * (P₂ - (r : ZMod M₂)) * ((r : ZMod M₂)⁻¹ + (P₂ - (r : ZMod M₂))⁻¹)
          = (P₂ - (r : ZMod M₂)) * ((r : ZMod M₂) * (r : ZMod M₂)⁻¹) +
              (r : ZMod M₂) * ((P₂ - (r : ZMod M₂)) * (P₂ - (r : ZMod M₂))⁻¹) := by ring
      _ = (P₂ - (r : ZMod M₂)) * 1 + (r : ZMod M₂) * 1 := by
          rw [ZMod.mul_inv_of_unit _ hu1, ZMod.mul_inv_of_unit _ hu2]
      _ = P₂ := by ring
      _ = P₂ * 1 - P₂ ^ 2 * (r : ZMod M₂)⁻¹ := by rw [hP₂_sq]; ring
      _ = P₂ * ((r : ZMod M₂) * (r : ZMod M₂)⁻¹) ^ 2 -
            P₂ ^ 2 * ((r : ZMod M₂) * (r : ZMod M₂)⁻¹) * (r : ZMod M₂)⁻¹ := by
          rw [ZMod.mul_inv_of_unit _ hu1]; ring
      _ = (r : ZMod M₂) * (P₂ - (r : ZMod M₂)) * (-P₂ * ((r : ZMod M₂)⁻¹) ^ 2) := by ring
  have h2S₁ : (2 : ZMod M₂) * S₁ = 0 := by
    calc
      (2 : ZMod M₂) * S₁ = S₁ + S₁ := by ring
      _ = ∑ r ∈ S, (r : ZMod M₂)⁻¹ + ∑ r ∈ S, ((M - r : ℕ) : ZMod M₂)⁻¹ := by rw [hbij]
      _ = ∑ r ∈ S, ((r : ZMod M₂)⁻¹ + ((M - r : ℕ) : ZMod M₂)⁻¹) := by
          rw [← Finset.sum_add_distrib]
      _ = ∑ r ∈ S, (-P₂ * ((r : ZMod M₂)⁻¹) ^ 2) := Finset.sum_congr rfl hpair
      _ = -(P₂ * S₂) := by rw [← Finset.mul_sum]; ring
      _ = 0 := by rw [hP₂_S₂, neg_zero]
  have h2_ndvd : ¬ p ∣ 2 := fun h ↦ by
    have := Nat.le_of_dvd (by decide) h; omega
  have h2_unit : IsUnit (2 : ZMod M₂) :=
    (ZMod.isUnit_natCast_iff_not_dvd_pow hp.out (by omega)).mpr h2_ndvd
  exact h2_unit.mul_left_cancel (by simpa only [mul_zero] using h2S₁)

private lemma coprimeProd_pow_mul_zmod_three {p : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p)
    {K : ℕ} (hK : 1 ≤ K) (q : ℕ) :
    (coprimeProd p (p ^ K * q) : ZMod (p ^ (3 * K))) =
      (coprimeProd p (p ^ K) : ZMod (p ^ (3 * K))) ^ q := by
  set M := p ^ K
  set M₃ := p ^ (3 * K)
  set S := (Finset.Icc 1 M).filter (¬ p ∣ ·)
  let P : ZMod M₃ := (M : ZMod M₃)
  have hP3 : P ^ 3 = 0 := by
    simp only [P, M, ← Nat.cast_pow, ← pow_mul, mul_comm K 3]
    simp [M₃]
  let U : ZMod M₃ := (coprimeProd p M : ZMod M₃)
  let S₁ : ZMod M₃ := ∑ r ∈ S, (r : ZMod M₃)⁻¹
  let S₂ : ZMod M₃ := ∑ r ∈ S, ((r : ZMod M₃)⁻¹) ^ 2
  have hS₁_red : ZMod.castHom (pow_dvd_pow p (by omega : 2 * K ≤ 3 * K)) (ZMod (p ^ (2 * K)))
      S₁ = 0 := by
    rw [map_sum]
    calc
      ∑ r ∈ S, ZMod.castHom (pow_dvd_pow p (by omega : 2 * K ≤ 3 * K)) (ZMod (p ^ (2 * K)))
          (r : ZMod M₃)⁻¹
          = ∑ r ∈ S, (r : ZMod (p ^ (2 * K)))⁻¹ := by
            refine Finset.sum_congr rfl fun r hr ↦ ?_
            have hr_unit : IsUnit (r : ZMod M₃) :=
              (ZMod.isUnit_natCast_iff_not_dvd_pow hp.out (by omega)).mpr
                (Finset.mem_filter.mp hr).2
            exact zmod_castHom_inv (pow_dvd_pow p (by omega : 2 * K ≤ 3 * K)) hr_unit
      _ = 0 := sum_inv_zmod_pow_two_eq_zero hp5 hK
  have hS₂_red : ZMod.castHom (pow_dvd_pow p (by omega : K ≤ 3 * K)) (ZMod M) S₂ = 0 := by
    rw [map_sum]
    calc
      ∑ r ∈ S, ZMod.castHom (pow_dvd_pow p (by omega : K ≤ 3 * K)) (ZMod M)
          (((r : ZMod M₃)⁻¹) ^ 2)
          = ∑ r ∈ S, ((r : ZMod M)⁻¹) ^ 2 := by
            refine Finset.sum_congr rfl fun r hr ↦ ?_
            have hr_unit : IsUnit (r : ZMod M₃) :=
              (ZMod.isUnit_natCast_iff_not_dvd_pow hp.out (by omega)).mpr
                (Finset.mem_filter.mp hr).2
            rw [map_pow, zmod_castHom_inv (pow_dvd_pow p (by omega : K ≤ 3 * K)) hr_unit]
      _ = 0 := sum_inv_sq_zmod_pow_eq_zero hp5 hK
  have hPS₁ : P * S₁ = 0 := by
    have hmul := zmod_mul_pow_eq_zero_of_cast_eq_zero (by omega : 2 * K ≤ 3 * K) S₁ hS₁_red
    have hsub : 3 * K - 2 * K = K := by omega
    rw [hsub] at hmul
    simpa only [P, M] using hmul
  have hP2S₂ : P ^ 2 * S₂ = 0 := by
    have hmul := zmod_mul_pow_eq_zero_of_cast_eq_zero (by omega : K ≤ 3 * K) S₂ hS₂_red
    have hP2_eq : ((p ^ (3 * K - K) : ℕ) : ZMod M₃) = P ^ 2 := by
      rw [show 3 * K - K = K * 2 by omega, pow_mul, Nat.cast_pow]
    rwa [hP2_eq] at hmul
  have h2_ndvd : ¬ p ∣ 2 := fun h ↦ by
    have := Nat.le_of_dvd (by decide) h; omega
  have h2_unit : IsUnit (2 : ZMod M₃) :=
    (ZMod.isUnit_natCast_iff_not_dvd_pow hp.out (by omega)).mpr h2_ndvd
  have hblock : ∀ b ∈ Finset.range q,
      ((∏ r ∈ S, (b * M + r) : ℕ) : ZMod M₃) = U := by
    intro b _
    have hfac : ((∏ r ∈ S, (b * M + r) : ℕ) : ZMod M₃) =
        U * ∏ r ∈ S, (1 + ((b : ZMod M₃) * P) * (r : ZMod M₃)⁻¹) := by
      have hU : U = ∏ r ∈ S, (r : ZMod M₃) := by
        simp [U, coprimeProd, S, Nat.cast_prod]
      rw [Nat.cast_prod, hU, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun r hr ↦ ?_
      have hr_unit : IsUnit (r : ZMod M₃) :=
        (ZMod.isUnit_natCast_iff_not_dvd_pow hp.out (by omega)).mpr
          (Finset.mem_filter.mp hr).2
      push_cast
      rw [mul_add, mul_one,
        show (r : ZMod M₃) * ((b : ZMod M₃) * P * (r : ZMod M₃)⁻¹) =
          (b : ZMod M₃) * P * ((r : ZMod M₃) * (r : ZMod M₃)⁻¹) by ring,
        ZMod.mul_inv_of_unit _ hr_unit, mul_one, add_comm]
    rw [hfac]
    refine h2_unit.mul_left_cancel ?_
    have hy3 : ((b : ZMod M₃) * P) ^ 3 = 0 := by
      calc
        ((b : ZMod M₃) * P) ^ 3 = (b : ZMod M₃) ^ 3 * P ^ 3 := by ring
        _ = 0 := by rw [hP3, mul_zero]
    have hexp := prod_one_add_mul_of_pow_three_eq_zero S (fun r ↦ (r : ZMod M₃)⁻¹) hy3
    have hprod2 : (2 : ZMod M₃) * (U * ∏ r ∈ S, (1 + (b : ZMod M₃) * P * (r : ZMod M₃)⁻¹)) =
        U * ((2 : ZMod M₃) * ∏ r ∈ S, (1 + (b : ZMod M₃) * P * (r : ZMod M₃)⁻¹)) := by ring
    rw [hprod2, hexp]
    have hzero : 2 + 2 * ((b : ZMod M₃) * P) * S₁ +
        ((b : ZMod M₃) * P) ^ 2 * (S₁ ^ 2 - S₂) = 2 := by
      calc
        2 + 2 * ((b : ZMod M₃) * P) * S₁ + ((b : ZMod M₃) * P) ^ 2 * (S₁ ^ 2 - S₂)
            = 2 + 2 * (b : ZMod M₃) * (P * S₁) +
                (b : ZMod M₃) ^ 2 * ((P * S₁) ^ 2 - P ^ 2 * S₂) := by ring
        _ = 2 := by rw [hPS₁, hP2S₂]; ring
    rw [hzero]
    ring
  rw [coprimeProd_pow_mul_eq_prod hK q, Nat.cast_prod, Finset.prod_congr rfl hblock,
    Finset.prod_const, Finset.card_range]

end CoprimeProducts

/-! ### The p-adic increment bound and p-adic limit -/

section PadicConvergence

variable {I : Type*}

private lemma dvd_multinomialCoeff_sub_of_zmod_congr {p : ℕ} [hp : Fact p.Prime]
    {x : I →₀ ℕ} (hx : x ≠ 0) {n M : ℕ} (hn : 1 ≤ n)
    (hcongr : ∀ q : ℕ,
      (coprimeProd p (p ^ (n + monOrderVal p x) * q) : ZMod (p ^ M)) =
        (coprimeProd p (p ^ (n + monOrderVal p x)) : ZMod (p ^ M)) ^ q) :
    ((p : ℤ) ^ (M + padicValNat p (multinomialCoeff x))) ∣
      (multinomialCoeff ((p ^ n) • x) : ℤ) - multinomialCoeff ((p ^ (n - 1)) • x) := by
  set v := monOrderVal p x
  set K := n + v
  have hK : 1 ≤ K := by omega
  let x₀ : I →₀ ℕ := x.mapRange (· / p ^ v) (Nat.zero_div _)
  have hx₀_mul : ∀ i : I, p ^ v * x₀ i = x i := by
    intro i
    simp only [x₀, Finsupp.mapRange_apply]
    exact Nat.mul_div_cancel' (pow_monOrderVal_dvd p hx i)
  have hx_eq : x = (p ^ v) • x₀ := by
    ext i
    simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, hx₀_mul i]
  let y : I →₀ ℕ := (p ^ (n - 1)) • x
  have hpy : p • y = (p ^ n) • x := by
    rw [← mul_smul, ← pow_succ', Nat.sub_add_cancel hn]
  have hy_eq : y = (p ^ (K - 1)) • x₀ := by
    rw [show y = (p ^ (n - 1)) • ((p ^ v) • x₀) from congrArg ((p ^ (n - 1)) • ·) hx_eq,
      ← mul_smul, ← pow_add, show (n - 1) + v = K - 1 by omega]
  have hpy_i : ∀ i : I, p * y i = p ^ K * x₀ i := by
    intro i
    have hi : p * y i = (p • y) i := rfl
    rw [hi, hpy, hx_eq, ← mul_smul, ← pow_add]
    simp [K]
  have hpy_wt : p * monWeight y = p ^ K * monWeight x₀ := by
    rw [← monWeight_nsmul, hpy, hx_eq, ← mul_smul, ← pow_add, monWeight_nsmul]
  have hsupp_eq : y.support = x₀.support := by
    have hpow_ne : p ^ (K - 1) ≠ 0 := pow_ne_zero _ hp.out.ne_zero
    rw [hy_eq, support_nsmul_eq hpow_ne]
  have hid := prod_coprimeProd_mul_multinomialCoeff_p_nsmul hp.out.pos y
  rw [hpy] at hid
  set e := padicValNat p (multinomialCoeff x)
  have he_y : padicValNat p (multinomialCoeff y) = e :=
    padicValNat_multinomialCoeff_pow_nsmul p (n - 1) x
  have he_py : padicValNat p (multinomialCoeff ((p ^ n) • x)) = e :=
    padicValNat_multinomialCoeff_pow_nsmul p n x
  have hdvd_y : p ^ e ∣ multinomialCoeff y := by
    rw [← he_y, Nat.padicValNat_def]
    exact pow_multiplicity_dvd p (multinomialCoeff y)
  have hdvd_py : p ^ e ∣ multinomialCoeff ((p ^ n) • x) := by
    rw [← he_py, Nat.padicValNat_def]
    exact pow_multiplicity_dvd p (multinomialCoeff ((p ^ n) • x))
  obtain ⟨c₀, hc₀⟩ := hdvd_y
  obtain ⟨c₁, hc₁⟩ := hdvd_py
  set D := ∏ i ∈ y.support, coprimeProd p (p * y i)
  set N := coprimeProd p (p * monWeight y)
  have hpe_pos : 0 < p ^ e := pow_pos hp.out.pos e
  have hDc₁ : D * c₁ = c₀ * N := by
    have hmul : p ^ e * (D * c₁) = p ^ e * (c₀ * N) := by
      calc
        p ^ e * (D * c₁) = D * (p ^ e * c₁) := by ring
        _ = D * multinomialCoeff ((p ^ n) • x) := by rw [← hc₁]
        _ = multinomialCoeff y * N := hid
        _ = p ^ e * c₀ * N := by rw [hc₀]
        _ = p ^ e * (c₀ * N) := by ring
    exact Nat.mul_left_cancel hpe_pos hmul
  have hD_congr : (D : ZMod (p ^ M)) = (coprimeProd p (p ^ K) : ZMod (p ^ M)) ^ monWeight x₀ := by
    simp only [D, Nat.cast_prod]
    calc
      ∏ i ∈ y.support, (coprimeProd p (p * y i) : ZMod (p ^ M))
          = ∏ i ∈ y.support, (coprimeProd p (p ^ K) : ZMod (p ^ M)) ^ x₀ i := by
            refine Finset.prod_congr rfl fun i _ ↦ ?_
            rw [hpy_i i, hcongr (x₀ i)]
      _ = (coprimeProd p (p ^ K) : ZMod (p ^ M)) ^ (∑ i ∈ y.support, x₀ i) := by
          rw [Finset.prod_pow_eq_pow_sum]
      _ = (coprimeProd p (p ^ K) : ZMod (p ^ M)) ^ monWeight x₀ := by
          rw [hsupp_eq, monWeight_def, Finsupp.sum]
  have hN_congr : (N : ZMod (p ^ M)) = (coprimeProd p (p ^ K) : ZMod (p ^ M)) ^ monWeight x₀ := by
    simp only [N, hpy_wt]
    exact hcongr (monWeight x₀)
  have hD_unit : IsUnit (D : ZMod (p ^ M)) := by
    rw [ZMod.isUnit_iff_coprime]
    refine Nat.Coprime.prod_left fun i _ ↦ (coprime_coprimeProd p (p * y i)).symm.pow_right M
  have hc_zmod : (c₁ : ZMod (p ^ M)) = (c₀ : ZMod (p ^ M)) := by
    refine hD_unit.mul_left_cancel ?_
    have hmul : (D : ZMod (p ^ M)) * (c₁ : ZMod (p ^ M)) =
        (c₀ : ZMod (p ^ M)) * (N : ZMod (p ^ M)) := by
      simpa only [Nat.cast_mul] using congrArg (Nat.cast : ℕ → ZMod (p ^ M)) hDc₁
    rw [hmul, hN_congr, ← hD_congr, mul_comm]
  have hdvd_M : ((p : ℤ) ^ M) ∣ (c₁ : ℤ) - (c₀ : ℤ) := by
    have hz : ((c₀ : ℤ) : ZMod (p ^ M)) = ((c₁ : ℤ) : ZMod (p ^ M)) := by
      simpa only [Int.cast_natCast] using hc_zmod.symm
    rw [← Nat.cast_pow]
    exact (ZMod.intCast_eq_intCast_iff_dvd_sub (c₀ : ℤ) (c₁ : ℤ) (p ^ M)).mp hz
  rw [pow_add, hc₁, hc₀]
  push_cast
  have hsub : (p : ℤ) ^ e * (c₁ : ℤ) - (p : ℤ) ^ e * (c₀ : ℤ) =
      (p : ℤ) ^ e * ((c₁ : ℤ) - (c₀ : ℤ)) := by ring
  rw [hsub, mul_comm ((p : ℤ) ^ M) ((p : ℤ) ^ e)]
  exact mul_dvd_mul_left ((p : ℤ) ^ e) hdvd_M

/-- **Bernard–Letac `p`-adic increment divisibility**: for `x ≠ 0` and `1 ≤ n`,
`p ^ (n + v_p(x) + v_p(c(x)))` divides `c(p^n • x) - c(p^(n-1) • x)` in `ℤ`. -/
theorem thm_padic_dvd (p : ℕ) [Fact p.Prime] {x : I →₀ ℕ} (hx : x ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    ((p : ℤ) ^ (n + monOrderVal p x + padicValNat p (multinomialCoeff x))) ∣
      (multinomialCoeff ((p ^ n) • x) : ℤ) - multinomialCoeff ((p ^ (n - 1)) • x) :=
  dvd_multinomialCoeff_sub_of_zmod_congr hx hn fun q ↦
    coprimeProd_pow_mul_zmod p (by omega) q

/-- **Bernard–Letac `p`-adic increment bound** in `ℕ∞`. -/
theorem thm_padic (p : ℕ) [Fact p.Prime] {x : I →₀ ℕ} (hx : x ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    (n : ℕ∞) + monOrder p x + (padicValNat p (multinomialCoeff x) : ℕ∞) ≤
      natPadicOrderZ p
        ((multinomialCoeff ((p ^ n) • x) : ℤ) - multinomialCoeff ((p ^ (n - 1)) • x)) := by
  have hdvd := thm_padic_dvd p hx hn
  have hle := le_natPadicOrderZ_of_dvd hdvd
  simpa [coe_monOrderVal p hx, Nat.cast_add] using hle

/-- **Bernard–Letac `p`-adic increment bound** in `padicValInt` when the difference is nonzero. -/
theorem thm_padic_padicValInt (p : ℕ) [Fact p.Prime] {x : I →₀ ℕ} (hx : x ≠ 0) {n : ℕ}
    (hn : 1 ≤ n)
    (hne : (multinomialCoeff ((p ^ n) • x) : ℤ) - multinomialCoeff ((p ^ (n - 1)) • x) ≠ 0) :
    n + monOrderVal p x + padicValNat p (multinomialCoeff x) ≤
      padicValInt p
        ((multinomialCoeff ((p ^ n) • x) : ℤ) - multinomialCoeff ((p ^ (n - 1)) • x)) := by
  have hle := thm_padic p hx hn
  rw [← coe_monOrderVal p hx, natPadicOrderZ_of_ne_zero hne, ← Nat.cast_add, ← Nat.cast_add,
    ENat.natCast_le_natCast] at hle
  exact hle

/-- **Wolstenholme-strengthened `p`-adic increment divisibility** for primes `5 ≤ p`:
`p ^ (3 * (n + v_p(x)) + v_p(c(x)))` divides `c(p^n • x) - c(p^(n-1) • x)` in `ℤ`. -/
theorem thm_padic_dvd_of_five_le (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) {x : I →₀ ℕ}
    (hx : x ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    ((p : ℤ) ^ (3 * (n + monOrderVal p x) + padicValNat p (multinomialCoeff x))) ∣
      (multinomialCoeff ((p ^ n) • x) : ℤ) - multinomialCoeff ((p ^ (n - 1)) • x) :=
  dvd_multinomialCoeff_sub_of_zmod_congr hx hn fun q ↦
    coprimeProd_pow_mul_zmod_three hp5 (by omega) q

/-- **Wolstenholme-strengthened `p`-adic increment bound** in `ℕ∞` for primes `5 ≤ p`. -/
theorem thm_padic_of_five_le (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) {x : I →₀ ℕ} (hx : x ≠ 0)
    {n : ℕ} (hn : 1 ≤ n) :
    (3 : ℕ∞) * ((n : ℕ∞) + monOrder p x) + (padicValNat p (multinomialCoeff x) : ℕ∞) ≤
      natPadicOrderZ p
        ((multinomialCoeff ((p ^ n) • x) : ℤ) - multinomialCoeff ((p ^ (n - 1)) • x)) := by
  have hdvd := thm_padic_dvd_of_five_le p hp5 hx hn
  have hle := le_natPadicOrderZ_of_dvd hdvd
  have h3 : ((3 * (n + monOrderVal p x) + padicValNat p (multinomialCoeff x) : ℕ) : ℕ∞) =
      (3 : ℕ∞) * ((n : ℕ∞) + monOrder p x) + (padicValNat p (multinomialCoeff x) : ℕ∞) := by
    rw [← coe_monOrderVal p hx]
    norm_cast
  rwa [h3] at hle

private lemma pow_dvd_multinomialCoeff_pow_succ_sub (p : ℕ) [Fact p.Prime] (x : I →₀ ℕ) :
    ∀ i : ℕ, (p : ℤ) ^ i ∣
      (multinomialCoeff ((p ^ (i + 1)) • x) : ℤ) - multinomialCoeff ((p ^ i) • x) := by
  intro i
  by_cases hx : x = 0
  · subst hx; simp
  · have hdvd := thm_padic_dvd p hx (n := i + 1) (by omega)
    simp only [Nat.add_sub_cancel] at hdvd
    have hpow : (p : ℤ) ^ i ∣
        (p : ℤ) ^ (i + 1 + monOrderVal p x + padicValNat p (multinomialCoeff x)) :=
      pow_dvd_pow (p : ℤ) (by omega)
    exact hpow.trans hdvd

/-- The `p`-adic limit `L(x) = lim_{n → ∞} c(p^n • x)` in `ℤ_[p]`. -/
noncomputable def padicLimit (p : ℕ) [Fact p.Prime] (x : I →₀ ℕ) : ℤ_[p] :=
  PadicInt.ofIntSeq (fun n ↦ (multinomialCoeff ((p ^ n) • x) : ℤ))
    (PadicInt.isCauSeq_padicNorm_of_pow_dvd_sub _ p (pow_dvd_multinomialCoeff_pow_succ_sub p x))

/-- Exact residue of `padicLimit p x` modulo `p ^ N`. -/
theorem toZModPow_padicLimit (p : ℕ) [Fact p.Prime] (x : I →₀ ℕ) (N : ℕ) :
    PadicInt.toZModPow N (padicLimit p x) = (multinomialCoeff ((p ^ N) • x) : ZMod (p ^ N)) := by
  rw [padicLimit, PadicInt.toZModPow_ofIntSeq_of_pow_dvd_sub _ p
    (pow_dvd_multinomialCoeff_pow_succ_sub p x)]
  simp

/-- Exact `p`-adic approximation `(padicLimit p x).appr N`. -/
theorem padicLimit_appr (p : ℕ) [Fact p.Prime] (x : I →₀ ℕ) (N : ℕ) :
    (padicLimit p x).appr N = multinomialCoeff ((p ^ N) • x) % p ^ N := by
  rw [← PadicInt.val_toZModPow_eq_appr, toZModPow_padicLimit, ZMod.val_natCast]

/-- Convergence `c(p^n • x) → padicLimit p x` in `ℤ_[p]` as `n → ∞`. -/
theorem tendsto_multinomialCoeff_padicLimit (p : ℕ) [Fact p.Prime] (x : I →₀ ℕ) :
    Tendsto (fun n ↦ (multinomialCoeff ((p ^ n) • x) : ℤ_[p])) atTop (nhds (padicLimit p x)) := by
  have hnorm : ∀ n : ℕ, ‖(multinomialCoeff ((p ^ n) • x) : ℤ_[p]) - padicLimit p x‖ ≤
      (p : ℝ) ^ (-(n : ℤ)) := by
    intro n
    rw [PadicInt.norm_le_pow_iff_mem_span_pow, Ideal.mem_span_singleton]
    have hdvd := (PadicInt.toZModPow_eq_iff_dvd_sub n (x := padicLimit p x)
      (y := (multinomialCoeff ((p ^ n) • x) : ℤ_[p]))).mp
    refine hdvd ?_
    rw [toZModPow_padicLimit, map_natCast]
  have hsub_zero : Tendsto
      (fun n ↦ (multinomialCoeff ((p ^ n) • x) : ℤ_[p]) - padicLimit p x) atTop (nhds 0) := by
    refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
    obtain ⟨k, hk⟩ := PadicInt.exists_pow_neg_lt p hε
    refine ⟨k, fun n hn ↦ ?_⟩
    rw [dist_zero_right]
    refine (hnorm n).trans_lt ?_
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
    exact (zpow_le_zpow_right₀ hp1 (neg_le_neg (by exact_mod_cast hn))).trans_lt hk
  have hlim : Tendsto (fun n ↦
      ((multinomialCoeff ((p ^ n) • x) : ℤ_[p]) - padicLimit p x) + padicLimit p x)
      atTop (nhds (0 + padicLimit p x)) :=
    hsub_zero.add tendsto_const_nhds
  simpa using hlim

/-- `padicLimit p 0 = 1`. -/
@[simp] theorem padicLimit_zero (p : ℕ) [Fact p.Prime] :
    padicLimit p (0 : I →₀ ℕ) = 1 := by
  refine PadicInt.ext_of_toZModPow.mp fun N ↦ ?_
  rw [toZModPow_padicLimit, smul_zero, multinomialCoeff_zero, Nat.cast_one, map_one]

/-- Scale invariance `L(p • x) = L(x)`. -/
@[simp] theorem padicLimit_p_nsmul (p : ℕ) [Fact p.Prime] (x : I →₀ ℕ) :
    padicLimit p (p • x) = padicLimit p x := by
  refine PadicInt.ext_of_toZModPow.mp fun N ↦ ?_
  rw [toZModPow_padicLimit, toZModPow_padicLimit, ← mul_smul, ← pow_succ]
  symm
  have hdvd := pow_dvd_multinomialCoeff_pow_succ_sub p x N
  have hcast := (ZMod.intCast_eq_intCast_iff_dvd_sub
    (multinomialCoeff ((p ^ N) • x) : ℤ) (multinomialCoeff ((p ^ (N + 1)) • x) : ℤ)
    (p ^ N)).mpr (by simpa only [Nat.cast_pow] using hdvd)
  simpa only [Int.cast_natCast] using hcast

/-- Scale invariance `L((p ^ k) • x) = L(x)`. -/
@[simp] theorem padicLimit_pow_nsmul (p : ℕ) [Fact p.Prime] (k : ℕ) (x : I →₀ ℕ) :
    padicLimit p ((p ^ k) • x) = padicLimit p x := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_smul, padicLimit_p_nsmul, ih]

/-- If increments stabilize modulo `p ^ N` from index `k` onward, then `(padicLimit p x).appr N`
equals `c(p^k • x) % p ^ N`. -/
theorem padicLimit_appr_eq_of_ge {p : ℕ} [Fact p.Prime] {x : I →₀ ℕ} {N k : ℕ}
    (hk : k ≤ N)
    (hstab : ∀ m : ℕ, k ≤ m → (p : ℤ) ^ N ∣
      (multinomialCoeff ((p ^ (m + 1)) • x) : ℤ) - multinomialCoeff ((p ^ m) • x)) :
    (padicLimit p x).appr N = multinomialCoeff ((p ^ k) • x) % p ^ N := by
  rw [padicLimit_appr]
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk
  have hcongr : ∀ t : ℕ,
      (multinomialCoeff ((p ^ (k + t)) • x) : ZMod (p ^ N)) =
        (multinomialCoeff ((p ^ k) • x) : ZMod (p ^ N)) := by
    intro t
    induction t with
    | zero => simp
    | succ m ih =>
      rw [← ih, ← Nat.add_assoc, eq_comm]
      have hdvd := hstab (k + m) (Nat.le_add_right k m)
      have hcast := (ZMod.intCast_eq_intCast_iff_dvd_sub
        (multinomialCoeff ((p ^ (k + m)) • x) : ℤ)
        (multinomialCoeff ((p ^ (k + m + 1)) • x) : ℤ)
        (p ^ N)).mpr (by simpa only [Nat.cast_pow] using hdvd)
      simpa only [Int.cast_natCast] using hcast
  have hval := congrArg ZMod.val (hcongr d)
  rw [← hd] at hval
  simpa only [ZMod.val_natCast] using hval

end PadicConvergence

/-! ### Algorithm 5, Case-1 counterexample, and sharp repair -/

section Algorithm5

variable {I : Type*}

private noncomputable def algPadicAux (p : ℕ) (x : I →₀ ℕ) (N : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, prev => prev
  | rem + 1, k, prev =>
    let curr := multinomialCoeff ((p ^ k) • x) % p ^ N
    if curr = prev then curr else algPadicAux p x N rem (k + 1) curr

/-- Loop body of the early-exit modular `p`-adic limit algorithm from index `k` up to `N`. -/
noncomputable def algPadicLoop (p : ℕ) (x : I →₀ ℕ) (N k prev : ℕ) : ℕ :=
  algPadicAux p x N (N + 1 - k) k prev

/-- Early-exit modular `p`-adic limit algorithm computing candidate residues modulo `p ^ N`. -/
noncomputable def algPadic (p : ℕ) (x : I →₀ ℕ) (N : ℕ) : ℕ :=
  algPadicLoop p x N 1 (multinomialCoeff x % p ^ N)

/-- Definitional unfolding of `algPadic`. -/
lemma algPadic_def (p : ℕ) (x : I →₀ ℕ) (N : ℕ) :
    algPadic p x N = algPadicLoop p x N 1 (multinomialCoeff x % p ^ N) := by rfl

/-- Loop termination of `algPadicLoop` once `N < k`. -/
lemma algPadicLoop_of_gt (p : ℕ) (x : I →₀ ℕ) {N k : ℕ} (hk : N < k) (prev : ℕ) :
    algPadicLoop p x N k prev = prev := by
  have hzero : N + 1 - k = 0 := by omega
  rw [algPadicLoop, hzero, algPadicAux]

/-- One-step recurrence of `algPadicLoop` for `k ≤ N`. -/
lemma algPadicLoop_of_le (p : ℕ) (x : I →₀ ℕ) {N k : ℕ} (hk : k ≤ N) (prev : ℕ) :
    algPadicLoop p x N k prev =
      let curr := multinomialCoeff ((p ^ k) • x) % p ^ N
      if curr = prev then curr else algPadicLoop p x N (k + 1) curr := by
  have hsub : N + 1 - k = (N - k) + 1 := by omega
  have hnext : N - k = N + 1 - (k + 1) := by omega
  rw [algPadicLoop, hsub, algPadicAux, hnext]
  rfl

/-- At precision `N = 0`, `algPadic p x 0 = 0`. -/
@[simp, grind =] lemma algPadic_zero (p : ℕ) (x : I →₀ ℕ) : algPadic p x 0 = 0 := by
  rw [algPadic_def, algPadicLoop_of_gt p x (by decide)]
  simp [Nat.mod_one]

/-- Counterexample vector `(1, 2, 4, 14890) : Fin 4 →₀ ℕ`. -/
noncomputable def counterexampleVec : Fin 4 →₀ ℕ :=
  Finsupp.onFinset Finset.univ ![1, 2, 4, 14890] (fun _ _ ↦ Finset.mem_univ _)

/-- Evaluation of `counterexampleVec` at `i : Fin 4`. -/
@[simp, grind =] lemma counterexampleVec_apply (i : Fin 4) :
    counterexampleVec i = ![1, 2, 4, 14890] i :=
  Finsupp.onFinset_apply

/-- `counterexampleVec` is nonzero. -/
theorem counterexampleVec_ne_zero : counterexampleVec ≠ 0 := by
  intro h
  have h0 := congrArg (fun f : Fin 4 →₀ ℕ ↦ f 0) h
  simp at h0

private def prodMod (m a : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc % m
  | n + 1, acc => prodMod m (a + 1) n ((acc * a) % m)

private lemma zmod_prodMod_eq (m a n acc : ℕ) :
    (prodMod m a n acc : ZMod m) =
      (acc : ZMod m) * ∏ j ∈ Finset.range n, ((a + j : ℕ) : ZMod m) := by
  induction n generalizing a acc with
  | zero => simp [prodMod]
  | succ k ih =>
    rw [prodMod, ih, Finset.prod_range_succ']
    simp only [ZMod.natCast_mod, Nat.cast_mul, Nat.add_zero]
    have hshift : ∏ j ∈ Finset.range k, ((a + 1 + j : ℕ) : ZMod m) =
        ∏ j ∈ Finset.range k, ((a + (j + 1) : ℕ) : ZMod m) := by
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [show a + 1 + j = a + (j + 1) by omega]
    rw [hshift]
    ring

private lemma zmod_factorial_eq_prodMod (m n : ℕ) :
    (Nat.factorial n : ZMod m) = (prodMod m 1 n 1 : ZMod m) := by
  have hfac : Nat.factorial n = ∏ j ∈ Finset.range n, (1 + j) := by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Nat.factorial_succ, Finset.prod_range_succ, ← ih]
      ring
  rw [hfac, Nat.cast_prod, zmod_prodMod_eq, Nat.cast_one, one_mul]

private def fastProdMod (m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, a, n => prodMod m a n 1
  | d + 1, a, n =>
    if n ≤ 1 then prodMod m a n 1
    else
      let h := n / 2
      (fastProdMod m d a h * fastProdMod m d (a + h) (n - h)) % m

private lemma zmod_fastProdMod_eq (m d a n : ℕ) :
    (fastProdMod m d a n : ZMod m) = ∏ j ∈ Finset.range n, ((a + j : ℕ) : ZMod m) := by
  induction d generalizing a n with
  | zero =>
    rw [fastProdMod, zmod_prodMod_eq, Nat.cast_one, one_mul]
  | succ d ih =>
    rw [fastProdMod]
    split_ifs with hn
    · rw [zmod_prodMod_eq, Nat.cast_one, one_mul]
    · simp only [ZMod.natCast_mod, Nat.cast_mul, ih]
      have hsplit : n = n / 2 + (n - n / 2) := (Nat.add_sub_cancel' (Nat.div_le_self n 2)).symm
      conv_rhs => rw [hsplit, Finset.prod_range_add]
      refine congrArg (_ * ·) (Finset.prod_congr rfl fun j _ ↦ ?_)
      rw [Nat.add_assoc]

private lemma zmod_factorial_eq_fastProdMod (m d n : ℕ) :
    (Nat.factorial n : ZMod m) = (fastProdMod m d 1 n : ZMod m) := by
  rw [zmod_factorial_eq_prodMod, zmod_prodMod_eq, Nat.cast_one, one_mul, zmod_fastProdMod_eq]

private lemma factorial_add_eq (d s : ℕ) :
    Nat.factorial (d + s) = Nat.factorial d * ∏ j ∈ Finset.range s, (d + 1 + j) := by
  induction s with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, Nat.factorial_succ, ih, Finset.prod_range_succ]
    ring

private lemma counterexample_scaled_spec (m : ℕ) (hm : 0 < m) :
    (Nat.factorial m * Nat.factorial (2 * m) * Nat.factorial (4 * m)) *
        multinomialCoeff (m • counterexampleVec) =
      ∏ j ∈ Finset.range (7 * m), (14890 * m + 1 + j) := by
  set z := m • counterexampleVec
  have hz0 : z 0 = m := by simp [z]
  have hz1 : z 1 = 2 * m := by simp [z]; ring
  have hz2 : z 2 = 4 * m := by simp [z]; ring
  have hz3 : z 3 = 14890 * m := by simp [z]; ring
  have hsupp : z.support = Finset.univ := by
    ext i
    rw [Finsupp.mem_support_iff]
    fin_cases i <;> simp [hz0, hz1, hz2, hz3, hm.ne']
  have hwt : monWeight z = 14890 * m + 7 * m := by
    rw [monWeight_nsmul]
    have hwt0 : monWeight counterexampleVec = 14897 := by
      rw [monWeight_def, Finsupp.sum]
      have hs0 : counterexampleVec.support = Finset.univ := by
        ext i; rw [Finsupp.mem_support_iff]; fin_cases i <;> decide
      rw [hs0, Fin.sum_univ_four]
      decide
    rw [hwt0]
    ring
  have hspec := multinomialCoeff_spec z
  rw [hsupp, Fin.prod_univ_four, hz0, hz1, hz2, hz3, hwt, factorial_add_eq (14890 * m) (7 * m)]
    at hspec
  have hfac_pos : 0 < Nat.factorial (14890 * m) := Nat.factorial_pos _
  refine Nat.mul_left_cancel hfac_pos ?_
  calc
    Nat.factorial (14890 * m) *
        ((Nat.factorial m * Nat.factorial (2 * m) * Nat.factorial (4 * m)) * multinomialCoeff z)
        = (Nat.factorial m * Nat.factorial (2 * m) * Nat.factorial (4 * m) *
            Nat.factorial (14890 * m)) * multinomialCoeff z := by ring
    _ = Nat.factorial (14890 * m) * ∏ j ∈ Finset.range (7 * m), (14890 * m + 1 + j) := hspec

private lemma mod_pow_of_mul_zmod {p den c r k N M : ℕ} [hp : Fact p.Prime] (hden : 0 < den)
    (hr : r < p ^ N) (hk : k + N ≤ M) (hnot : (den : ZMod (p ^ (k + 1))) ≠ 0)
    (heq : (den : ZMod (p ^ M)) * (c : ZMod (p ^ M)) =
      (den : ZMod (p ^ M)) * (r : ZMod (p ^ M))) :
    c % p ^ N = r := by
  have hnot_dvd : ¬ p ^ (k + 1) ∣ den := by
    rwa [← ZMod.natCast_eq_zero_iff]
  set v := padicValNat p den
  have hv_le : v ≤ k := by
    by_contra! hgt
    have hdvd_v : p ^ v ∣ den := by
      dsimp [v]
      rw [Nat.padicValNat_def]
      exact pow_multiplicity_dvd p den
    exact hnot_dvd ((pow_dvd_pow p hgt).trans hdvd_v)
  let u := den.divMaxPow p
  have hden_eq : u * p ^ v = den := Nat.divMaxPow_mul_pow_padicValNat p den
  have hu_ndvd : ¬ p ∣ u := Nat.not_dvd_divMaxPow hp.out.one_lt hden.ne'
  have hu_unit : IsUnit (u : ZMod (p ^ M)) := by
    rw [ZMod.isUnit_iff_coprime]
    exact (hp.out.coprime_iff_not_dvd.mpr hu_ndvd).symm.pow_right M
  have hsub_zero : (den : ZMod (p ^ M)) * ((c : ℤ) - (r : ℤ) : ZMod (p ^ M)) = 0 := by
    push_cast
    rw [mul_sub, heq, sub_self]
  have hpow_zero : ((p ^ v : ℕ) : ZMod (p ^ M)) * ((c : ℤ) - (r : ℤ) : ZMod (p ^ M)) = 0 := by
    refine hu_unit.mul_left_cancel ?_
    rw [mul_zero, ← mul_assoc, ← Nat.cast_mul, hden_eq, hsub_zero]
  have hdvd_M : ((p ^ M : ℕ) : ℤ) ∣ (p : ℤ) ^ v * ((c : ℤ) - (r : ℤ)) := by
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd
        ((p : ℤ) ^ v * ((c : ℤ) - (r : ℤ))) (p ^ M)).mp ?_
    push_cast
    simpa [Nat.cast_pow] using hpow_zero
  have hdvd_sub : ((p ^ (M - v) : ℕ) : ℤ) ∣ (c : ℤ) - (r : ℤ) := by
    have hsplit : ((p ^ M : ℕ) : ℤ) = (p : ℤ) ^ v * (p : ℤ) ^ (M - v) := by
      rw [Nat.cast_pow, ← pow_add, Nat.add_sub_cancel' (by omega)]
    rw [hsplit] at hdvd_M
    have hres :=
      Int.dvd_of_mul_dvd_mul_left (pow_ne_zero v (by exact_mod_cast hp.out.ne_zero)) hdvd_M
    simpa [Nat.cast_pow] using hres
  have hdvd_N : ((p ^ N : ℕ) : ℤ) ∣ (c : ℤ) - (r : ℤ) :=
    (Int.natCast_dvd_natCast.mpr (pow_dvd_pow p (by omega))).trans hdvd_sub
  have hzmod_N : (c : ZMod (p ^ N)) = (r : ZMod (p ^ N)) := by
    have h := (ZMod.intCast_eq_intCast_iff_dvd_sub (r : ℤ) (c : ℤ) (p ^ N)).mpr hdvd_N
    simpa [Int.cast_natCast] using h.symm
  have hval := congrArg ZMod.val hzmod_N
  rwa [ZMod.val_natCast, ZMod.val_natCast_of_lt hr] at hval

/-- Exact value of `multinomialCoeff counterexampleVec`. -/
theorem counterexampleVec_multinomialCoeff :
    multinomialCoeff counterexampleVec = 3387179262397245044316630120 := by
  have h := counterexample_scaled_spec 1 (by decide)
  simp only [one_smul, mul_one] at h
  have hval : Nat.factorial 1 * Nat.factorial 2 * Nat.factorial 4 * 3387179262397245044316630120 =
      ∏ j ∈ Finset.range 7, (14891 + j) := by
    simp only [Finset.prod_range_succ, Finset.prod_range_zero]
    decide
  rw [← hval] at h
  exact Nat.mul_left_cancel (by decide) h

/-- Remainder `multinomialCoeff counterexampleVec % 5 ^ 10 = 223870`. -/
theorem counterexampleVec_mod :
    multinomialCoeff counterexampleVec % 5 ^ 10 = 223870 := by
  rw [counterexampleVec_multinomialCoeff]
  decide

/-- Exact `5`-adic valuation `padicValNat 5 (multinomialCoeff counterexampleVec) = 1`. -/
theorem counterexampleVec_padicValNat :
    padicValNat 5 (multinomialCoeff counterexampleVec) = 1 := by
  rw [counterexampleVec_multinomialCoeff, Nat.padicValNat_def]
  have hfac : 3387179262397245044316630120 = 5 * 677435852479449008863326024 := by decide
  rw [hfac, multiplicity_base_mul (by decide) (by decide),
    multiplicity_eq_zero_of_not_dvd (by decide), zero_add]

private lemma counterexampleVec_smul_mod_aux {m k M r : ℕ} (hm : 0 < m) (hr : r < 5 ^ 10)
    (hk : k + 10 ≤ M)
    (hnot_mod : fastProdMod (5 ^ (k + 1)) 8 1 m * fastProdMod (5 ^ (k + 1)) 8 1 (2 * m) *
        fastProdMod (5 ^ (k + 1)) 8 1 (4 * m) % 5 ^ (k + 1) ≠ 0)
    (hmul_mod : fastProdMod (5 ^ M) 8 (14890 * m + 1) (7 * m) % 5 ^ M =
      (fastProdMod (5 ^ M) 8 1 m * fastProdMod (5 ^ M) 8 1 (2 * m) *
        fastProdMod (5 ^ M) 8 1 (4 * m) * r) % 5 ^ M) :
    multinomialCoeff (m • counterexampleVec) % 5 ^ 10 = r := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hspec := counterexample_scaled_spec m hm
  set den := Nat.factorial m * Nat.factorial (2 * m) * Nat.factorial (4 * m)
  have hden_pos : 0 < den := by positivity
  have hnot : (den : ZMod (5 ^ (k + 1))) ≠ 0 := by
    intro hz
    have hprod : (den : ZMod (5 ^ (k + 1))) =
        ((fastProdMod (5 ^ (k + 1)) 8 1 m * fastProdMod (5 ^ (k + 1)) 8 1 (2 * m) *
          fastProdMod (5 ^ (k + 1)) 8 1 (4 * m) : ℕ) : ZMod (5 ^ (k + 1))) := by
      simp only [den, Nat.cast_mul, zmod_factorial_eq_fastProdMod _ 8]
    rw [hprod, ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero] at hz
    exact hnot_mod hz
  have heq : (den : ZMod (5 ^ M)) * (multinomialCoeff (m • counterexampleVec) : ZMod (5 ^ M)) =
      (den : ZMod (5 ^ M)) * (r : ZMod (5 ^ M)) := by
    have hcast := congrArg (fun t : ℕ ↦ (t : ZMod (5 ^ M))) hspec
    rw [Nat.cast_mul, Nat.cast_prod] at hcast
    have hnum : (∏ j ∈ Finset.range (7 * m), ((14890 * m + 1 + j : ℕ) : ZMod (5 ^ M))) =
        (fastProdMod (5 ^ M) 8 (14890 * m + 1) (7 * m) : ZMod (5 ^ M)) := by
      rw [zmod_fastProdMod_eq]
    have hden_z : (den : ZMod (5 ^ M)) =
        ((fastProdMod (5 ^ M) 8 1 m * fastProdMod (5 ^ M) 8 1 (2 * m) *
          fastProdMod (5 ^ M) 8 1 (4 * m) : ℕ) : ZMod (5 ^ M)) := by
      simp only [den, Nat.cast_mul, zmod_factorial_eq_fastProdMod _ 8]
    rw [hcast, hnum, hden_z]
    have hz := congrArg (fun t : ℕ ↦ (t : ZMod (5 ^ M))) hmul_mod
    simpa only [ZMod.natCast_mod, Nat.cast_mul] using hz
  exact mod_pow_of_mul_zmod hden_pos hr hk hnot heq

/-- Remainder `multinomialCoeff (5 • counterexampleVec) % 5 ^ 10 = 223870`. -/
theorem counterexampleVec_smul5_mod :
    multinomialCoeff (5 • counterexampleVec) % 5 ^ 10 = 223870 :=
  counterexampleVec_smul_mod_aux (k := 7) (M := 17) (by decide) (by decide) (by decide)
    (by decide) (by decide)

/-- Remainder `multinomialCoeff (25 • counterexampleVec) % 5 ^ 10 = 4130120`. -/
theorem counterexampleVec_smul25_mod :
    multinomialCoeff (25 • counterexampleVec) % 5 ^ 10 = 4130120 :=
  counterexampleVec_smul_mod_aux (k := 42) (M := 52) (by decide) (by decide) (by decide)
    (by decide) (by decide)

/-- On `counterexampleVec`, `algPadic 5 counterexampleVec 10` exits at `k = 1` with `223870`. -/
theorem algPadic_counterexampleVec : algPadic 5 counterexampleVec 10 = 223870 := by
  rw [algPadic_def, algPadicLoop_of_le 5 counterexampleVec (by decide)]
  simp only [pow_one, counterexampleVec_mod, counterexampleVec_smul5_mod, ↓reduceIte]

local instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- The true `5`-adic limit truncation `(padicLimit 5 counterexampleVec).appr 10` is `4130120`. -/
theorem padicLimit_appr_counterexampleVec :
    (padicLimit 5 counterexampleVec).appr 10 = 4130120 := by
  have hstab : ∀ m : ℕ, 2 ≤ m →
      (5 : ℤ) ^ 10 ∣ (multinomialCoeff ((5 ^ (m + 1)) • counterexampleVec) : ℤ) -
        multinomialCoeff ((5 ^ m) • counterexampleVec) := by
    intro m hm
    have hdvd := thm_padic_dvd_of_five_le 5 (by decide)
      counterexampleVec_ne_zero (n := m + 1) (by omega)
    simp only [Nat.add_sub_cancel, counterexampleVec_padicValNat] at hdvd
    have hexp : 10 ≤ 3 * (m + 1 + monOrderVal 5 counterexampleVec) + 1 := by omega
    exact (pow_dvd_pow (5 : ℤ) hexp).trans hdvd
  rw [padicLimit_appr_eq_of_ge (k := 2) (by decide) hstab]
  simpa only [show (5 ^ 2 : ℕ) = 25 by decide] using counterexampleVec_smul25_mod

/-- **Case-1 counterexample**: the early-exit algorithm disagrees with `(padicLimit 5 x).appr 10`
at `x = (1, 2, 4, 14890)`. -/
theorem prop_alg5_counterexample :
    algPadic 5 counterexampleVec 10 ≠ (padicLimit 5 counterexampleVec).appr 10 := by
  rw [algPadic_counterexampleVec, padicLimit_appr_counterexampleVec]
  decide

/-- Existential form of the Case-1 counterexample for the early-exit modular algorithm. -/
theorem exists_algPadic_ne_appr :
    ∃ x : Fin 4 →₀ ℕ, x ≠ 0 ∧ algPadic 5 x 10 ≠ (padicLimit 5 x).appr 10 :=
  ⟨counterexampleVec, counterexampleVec_ne_zero, prop_alg5_counterexample⟩

private noncomputable def algPadicRepairedAux (p : ℕ) (x : I →₀ ℕ) (N : ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, _, prev, steps => (prev, steps)
  | rem + 1, k, _prev, steps =>
    let curr := multinomialCoeff ((p ^ k) • x) % p ^ N
    algPadicRepairedAux p x N rem (k + 1) curr (steps + 1)

/-- Repaired `p`-adic limit runner returning `(residue mod p ^ N, iteration count)` without early
termination. -/
noncomputable def algPadicRepairedRun (p : ℕ) (x : I →₀ ℕ) (N : ℕ) : ℕ × ℕ :=
  algPadicRepairedAux p x N N 1 (multinomialCoeff x % p ^ N) 0

/-- Repaired modular `p`-adic limit algorithm executing all `N` iterations. -/
noncomputable def algPadicRepaired (p : ℕ) (x : I →₀ ℕ) (N : ℕ) : ℕ :=
  (algPadicRepairedRun p x N).1

/-- Number of loop iterations executed by `algPadicRepaired`. -/
noncomputable def algPadicRepairedSteps (p : ℕ) (x : I →₀ ℕ) (N : ℕ) : ℕ :=
  (algPadicRepairedRun p x N).2

/-- Definitional unfolding of `algPadicRepaired`. -/
lemma algPadicRepaired_def (p : ℕ) (x : I →₀ ℕ) (N : ℕ) :
    algPadicRepaired p x N = (algPadicRepairedRun p x N).1 := by rfl

/-- Definitional unfolding of `algPadicRepairedSteps`. -/
lemma algPadicRepairedSteps_def (p : ℕ) (x : I →₀ ℕ) (N : ℕ) :
    algPadicRepairedSteps p x N = (algPadicRepairedRun p x N).2 := by rfl

private lemma algPadicRepairedAux_snd (p : ℕ) (x : I →₀ ℕ) (N rem k prev steps : ℕ) :
    (algPadicRepairedAux p x N rem k prev steps).2 = steps + rem := by
  induction rem generalizing k prev steps with
  | zero => simp [algPadicRepairedAux]
  | succ r ih =>
    rw [algPadicRepairedAux, ih]
    omega

private lemma algPadicRepairedAux_fst_succ (p : ℕ) (x : I →₀ ℕ) (N r k prev steps : ℕ) :
    (algPadicRepairedAux p x N (r + 1) k prev steps).1 =
      multinomialCoeff ((p ^ (k + r)) • x) % p ^ N := by
  induction r generalizing k prev steps with
  | zero => simp [algPadicRepairedAux]
  | succ m ih =>
    rw [algPadicRepairedAux, ih, show k + 1 + m = k + (m + 1) by omega]

/-- `algPadicRepaired` executes exactly `N` loop iterations (`O(N)`). -/
theorem algPadicRepairedSteps_eq (p : ℕ) (x : I →₀ ℕ) (N : ℕ) :
    algPadicRepairedSteps p x N = N := by
  rw [algPadicRepairedSteps_def, algPadicRepairedRun, algPadicRepairedAux_snd, zero_add]

/-- `algPadicRepaired p x N` computes `c((p ^ N) • x) % p ^ N`. -/
theorem algPadicRepaired_eq_mod (p : ℕ) (x : I →₀ ℕ) (N : ℕ) :
    algPadicRepaired p x N = multinomialCoeff ((p ^ N) • x) % p ^ N := by
  rw [algPadicRepaired_def, algPadicRepairedRun]
  cases N with
  | zero => simp [algPadicRepairedAux]
  | succ r =>
    rw [algPadicRepairedAux_fst_succ]
    simp [Nat.add_comm]

/-- Full output and iteration-count characterization of `algPadicRepairedRun`. -/
theorem algPadicRepairedRun_eq (p : ℕ) (x : I →₀ ℕ) (N : ℕ) :
    algPadicRepairedRun p x N = (multinomialCoeff ((p ^ N) • x) % p ^ N, N) := by
  ext
  · exact algPadicRepaired_eq_mod p x N
  · exact algPadicRepairedSteps_eq p x N

/-- **Sharp correctness**: `algPadicRepaired p x N` equals `(padicLimit p x).appr N` for every
prime `p`, vector `x`, and precision `N`. -/
theorem algPadicRepaired_eq_appr (p : ℕ) [Fact p.Prime] (x : I →₀ ℕ) (N : ℕ) :
    algPadicRepaired p x N = (padicLimit p x).appr N := by
  rw [algPadicRepaired_eq_mod, padicLimit_appr]

/-- **Sharp correctness in `ZMod (p ^ N)`**: `(algPadicRepaired p x N : ZMod (p ^ N))` equals
`PadicInt.toZModPow N (padicLimit p x)`. -/
theorem algPadicRepaired_toZModPow (p : ℕ) [Fact p.Prime] (x : I →₀ ℕ) (N : ℕ) :
    (algPadicRepaired p x N : ZMod (p ^ N)) = PadicInt.toZModPow N (padicLimit p x) := by
  rw [algPadicRepaired_eq_mod, toZModPow_padicLimit, ZMod.natCast_mod]

/-- **Sharp repair of the truncated `p`-adic limit algorithm**: `algPadicRepaired` computes
`(padicLimit p x).appr N` (and `toZModPow N (padicLimit p x)`) in `N` iterations. -/
theorem prop_alg5_repaired (p : ℕ) [Fact p.Prime] (x : I →₀ ℕ) (N : ℕ) :
    algPadicRepaired p x N = (padicLimit p x).appr N ∧
      (algPadicRepaired p x N : ZMod (p ^ N)) = PadicInt.toZModPow N (padicLimit p x) ∧
      algPadicRepairedSteps p x N = N :=
  ⟨algPadicRepaired_eq_appr p x N, algPadicRepaired_toZModPow p x N,
    algPadicRepairedSteps_eq p x N⟩

/-- Verification of `algPadicRepaired` on `counterexampleVec` at `p = 5`, `N = 10`. -/
theorem algPadicRepaired_counterexampleVec :
    algPadicRepaired 5 counterexampleVec 10 = 4130120 := by
  rw [algPadicRepaired_eq_appr, padicLimit_appr_counterexampleVec]

end Algorithm5

end Papers.arxiv_2608_20234
