module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Octavio A. Agustín-Aquino, "The
   Wang--Sun Sum over Affine Derangements", arXiv:2610.02806, https://arxiv.org/abs/2610.02806.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2610.02806/README.md.
-/

public import Papers.arxiv_2610_02806.CotangentEvaluation
public import Papers.arxiv_2610_02806.Defs
public import Papers.arxiv_2610_02806.SubgroupsAndReduction

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_2610_02806.SignsAndCounts

/-!
# Numerical Evaluations and Examples

This module formalizes Section 9 of Agustín-Aquino's paper on the Wang--Sun sum over affine
derangements: a fast kernel-reducible bridge for `localCount` (`localCountNat`) and
`wangSunSumRat` (`wangSunSumPair`), the full Table 1 evaluations of `wangSunSumRat n` and
`wangSunSum n` for `n = 6, 8, 10, 12, 14, 16, 18, 20, 22, 24`, and all intermediate divisor,
sign, multiplicity, and cotangent-sum examples for `n = 8, 20, 22, 24`.

## Main declarations

- `localCountNat`, `localCount_eq_localCountNat`: kernel-reducible natural-number evaluator for
  `localCount n σ` via prime-power factorization.
- `wangSunTermPair`, `wangSunTermPair_eq`, `wangSunSumPair`, `wangSunSumRat_eq_div`:
  kernel-reducible integer-pair evaluator for `wangSunSumRat n` built from `localCountNat` and
  `cotSumPair`.
- `wangSunSumRat_six` .. `wangSunSumRat_twentyFour`, `wangSunSum_six` .. `wangSunSum_twentyFour`:
  Table 1 values of `S_n` for `n = 6, 8, 10, 12, 14, 16, 18, 20, 22, 24` in `ℚ` and `ℂ`.
- Intermediate Section 9 computations for `n = 8` (`cotSum_eight`, divisor contributions), `n = 20`
  (`epsSign`, `localCount`, `cotSum_four`, `cotSum_twenty`, divisor expansion), `n = 22`
  (`wangSunSum_twentyTwo_eq_cotSum`, `cotSum_two`, `cotSum_twentyTwo`), and `n = 24` (`epsSign`,
  `localCount`, `cotSum_twentyFour`, divisor expansion).

## Source correspondence

Formalizes Section 9 (lines 802--907) of Octavio A. Agustín-Aquino, *The Wang--Sun Sum over
Affine Derangements* (`arXiv:2610.02806`) under standard Lean axioms.
-/

@[expose] public section

namespace Papers.arxiv_2610_02806

/-! ### Fast kernel-reducible evaluator for `localCount` -/

/-- Bounded-fuel `p`-adic valuation of `n` (returning `0` when `n = 0` or `p < 2`). -/
def wsOrdNatAux (p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, n =>
    if n = 0 ∨ p < 2 then 0 else if n % p = 0 then 1 + wsOrdNatAux p fuel (n / p) else 0

/-- Computable `p`-adic valuation `v_p(n)` for `n ≠ 0` and prime `p`. -/
def wsOrdNat (p n : ℕ) : ℕ :=
  wsOrdNatAux p n n

private theorem wsOrdNatAux_eq_factorization {p : ℕ} (hp : p.Prime) :
    ∀ fuel n : ℕ, n ≠ 0 → n ≤ fuel → wsOrdNatAux p fuel n = n.factorization p
  | 0, n, hn0, hle => absurd (Nat.le_zero.mp hle) hn0
  | fuel + 1, n, hn0, hle => by
    rw [wsOrdNatAux]
    have hp2 : ¬ (n = 0 ∨ p < 2) := by
      have := hp.two_le
      omega
    simp only [hp2, ↓reduceIte]
    by_cases hdvd : n % p = 0
    · simp only [hdvd, ↓reduceIte]
      have hpdvd : p ∣ n := Nat.dvd_of_mod_eq_zero hdvd
      have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
      have hle_p : p ≤ n := Nat.le_of_dvd hn_pos hpdvd
      have hdiv_ne : n / p ≠ 0 := (Nat.div_pos hle_p hp.pos).ne'
      have hdiv_lt : n / p < n := Nat.div_lt_self hn_pos hp.one_lt
      have hdiv_le : n / p ≤ fuel := by omega
      rw [wsOrdNatAux_eq_factorization hp fuel (n / p) hdiv_ne hdiv_le]
      have hmul : n = p * (n / p) := (Nat.mul_div_cancel' hpdvd).symm
      conv_rhs => rw [hmul]
      rw [Nat.factorization_mul hp.ne_zero hdiv_ne, Finsupp.add_apply, hp.factorization_self,
        Nat.add_comm]
    · simp only [hdvd, ↓reduceIte]
      have hnot : ¬ p ∣ n := fun h ↦ hdvd (Nat.mod_eq_zero_of_dvd h)
      exact (Nat.factorization_eq_zero_of_not_dvd hnot).symm

private theorem wsOrdNat_eq_factorization {p n : ℕ} (hp : p.Prime) (hn0 : n ≠ 0) :
    wsOrdNat p n = n.factorization p :=
  wsOrdNatAux_eq_factorization hp n n hn0 (le_refl n)

/-- Prime-power local multiplicity factor at prime `p`. -/
def wsLocalCountFactor (n σ p : ℕ) : ℕ :=
  let a := wsOrdNat p n
  let e := wsOrdNat p σ
  if e = 0 then p ^ (a - 1) * (p - 2)
  else if e < a then p ^ (a - e - 1) * (p - 1)
  else 1

/-- Computable natural-number evaluator for `localCount n σ` via prime-power factorization. -/
def localCountNat (n σ : ℕ) : ℕ :=
  if n = 0 ∨ σ = 0 ∨ n % σ ≠ 0 then 0
  else
    ((List.range (n + 1)).filter (fun p ↦ n % p = 0 ∧ p.Prime)).foldl
      (fun acc p ↦ acc * wsLocalCountFactor n σ p) 1

private theorem foldl_mul_eq_prod {α : Type*} (f : α → ℕ) :
    ∀ (l : List α) (init : ℕ),
      l.foldl (fun acc x ↦ acc * f x) init = init * (l.map f).prod
  | [], init => by simp
  | x :: xs, init => by
    simp only [List.foldl_cons, List.map_cons, List.prod_cons]
    rw [foldl_mul_eq_prod f xs (init * f x), mul_assoc]

/-- Exact agreement between `localCount` and the kernel-reducible `localCountNat`. -/
theorem localCount_eq_localCountNat (n σ : ℕ) : localCount n σ = localCountNat n σ := by
  rw [localCountNat]
  split_ifs with hcond
  · rcases hcond with rfl | rfl | hmod
    · exact localCount_zero σ
    · by_cases hn0 : n = 0
      · subst hn0; exact localCount_zero 0
      · have : NeZero n := ⟨hn0⟩
        rw [localCount_eq_card, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro v _
        exact sigmaParam_ne_zero v
    · by_cases hn0 : n = 0
      · subst hn0; exact localCount_zero σ
      · have : NeZero n := ⟨hn0⟩
        rw [localCount_eq_card, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro v _ h
        exact hmod (Nat.mod_eq_zero_of_dvd (h ▸ sigmaParam_dvd n v))
  · rcases not_or.mp hcond with ⟨hn0, hcond'⟩
    rcases not_or.mp hcond' with ⟨hσ0, hmod⟩
    rw [not_ne_iff] at hmod
    have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
    have hσ_dvd : σ ∣ n := Nat.dvd_of_mod_eq_zero hmod
    let l : List ℕ := (List.range (n + 1)).filter (fun p ↦ n % p = 0 ∧ p.Prime)
    have hl_nodup : l.Nodup := List.nodup_range.filter _
    have htoFinset : l.toFinset = n.primeFactors := by
      ext p
      simp only [l, List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq,
        Nat.mem_primeFactors, ne_eq, hn0, not_false_eq_true, and_true]
      constructor
      · rintro ⟨_, hmod_p, hp⟩
        exact ⟨hp, Nat.dvd_of_mod_eq_zero hmod_p⟩
      · rintro ⟨hp, hp_dvd⟩
        have hle : p ≤ n := Nat.le_of_dvd hn_pos hp_dvd
        exact ⟨Nat.lt_succ_of_le hle, Nat.mod_eq_zero_of_dvd hp_dvd, hp⟩
    rw [foldl_mul_eq_prod (wsLocalCountFactor n σ) l 1, one_mul,
      ← List.prod_toFinset (wsLocalCountFactor n σ) hl_nodup, htoFinset,
      localCount_eq_prod_primeFactors_formula hn_pos hσ_dvd]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    rw [wsLocalCountFactor, wsOrdNat_eq_factorization hpp hn0,
      wsOrdNat_eq_factorization hpp hσ0]

/-! ### Fast kernel-reducible evaluator for `wangSunSumRat` -/

/-- Normalize an integer-natural fraction `(n, d)` by dividing by `gcd(|n|, d)`. -/
def wsPairNorm (n : ℤ) (d : ℕ) : ℤ × ℕ :=
  if d = 0 then (0, 1)
  else
    let g := Int.gcd n d
    (n / g, d / g)

/-- Exact rational pair addition `(a.1 / a.2) + (b.1 / b.2)` with totalized zero-denominator
handling matching `ℚ` division. -/
def wsPairAdd (a b : ℤ × ℕ) : ℤ × ℕ :=
  if a.2 = 0 then wsPairNorm b.1 b.2
  else if b.2 = 0 then wsPairNorm a.1 a.2
  else wsPairNorm (a.1 * b.2 + b.1 * a.2) (a.2 * b.2)

/-- Exact rational pair multiplication `(a.1 / a.2) * (b.1 / b.2)`. -/
def wsPairMul (a b : ℤ × ℕ) : ℤ × ℕ :=
  wsPairNorm (a.1 * b.1) (a.2 * b.2)

private theorem wsPairNorm_eq (n : ℤ) (d : ℕ) :
    ((wsPairNorm n d).1 : ℚ) / ((wsPairNorm n d).2 : ℚ) = (n : ℚ) / (d : ℚ) := by
  rw [wsPairNorm]
  split_ifs with hd
  · subst hd
    simp
  · dsimp only
    set g : ℕ := Int.gcd n d
    have hdZ : (d : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hd
    have hg_pos : 0 < g := Int.gcd_pos_of_ne_zero_right n hdZ
    have hg_neQ : (g : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hg_pos.ne'
    have hgdvd_n : (g : ℤ) ∣ n := Int.gcd_dvd_left n (d : ℤ)
    have hgdvd_d : g ∣ d := Int.ofNat_dvd.mp (Int.gcd_dvd_right n (d : ℤ))
    have hnQ : ((n / (g : ℤ) : ℤ) : ℚ) * (g : ℚ) = (n : ℚ) := by
      exact_mod_cast Int.ediv_mul_cancel hgdvd_n
    have hdQ : ((d / g : ℕ) : ℚ) * (g : ℚ) = (d : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel hgdvd_d
    have hdgQ : ((d / g : ℕ) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hd) hgdvd_d) hg_pos).ne'
    calc
      ((n / (g : ℤ) : ℤ) : ℚ) / ((d / g : ℕ) : ℚ)
          = (((n / (g : ℤ) : ℤ) : ℚ) * g) / (((d / g : ℕ) : ℚ) * g) := by
        field_simp [hg_neQ, hdgQ]
      _ = (n : ℚ) / (d : ℚ) := by rw [hnQ, hdQ]

private theorem wsPairAdd_eq (a b : ℤ × ℕ) :
    ((wsPairAdd a b).1 : ℚ) / (wsPairAdd a b).2 = (a.1 : ℚ) / a.2 + (b.1 : ℚ) / b.2 := by
  rw [wsPairAdd]
  split_ifs with ha hb
  · rw [wsPairNorm_eq, ha]
    simp
  · rw [wsPairNorm_eq, hb]
    simp
  · rw [wsPairNorm_eq]
    have haQ : (a.2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ha
    have hbQ : (b.2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb
    push_cast
    field_simp [haQ, hbQ]

private theorem wsPairMul_eq (a b : ℤ × ℕ) :
    ((wsPairMul a b).1 : ℚ) / (wsPairMul a b).2 = ((a.1 : ℚ) / a.2) * ((b.1 : ℚ) / b.2) := by
  rw [wsPairMul, wsPairNorm_eq]
  push_cast
  ring

private theorem epsSign_eq_ite (n σ : ℕ) :
    epsSign n σ = if (σ * (n / 2 - 1) / 2) % 2 = 0 then 1 else -1 := by
  rw [epsSign_def]
  split_ifs with h
  · exact (Nat.even_iff.mpr h).neg_one_pow
  · exact (Nat.not_even_iff_odd.mp (by rw [Nat.even_iff]; exact h)).neg_one_pow

/-- Kernel-reducible `(num, den)` evaluator for the `σ`-divisor summand of `wangSunSumRat n`. -/
def wangSunTermPair (n σ : ℕ) : ℤ × ℕ :=
  let eps : ℤ := if (σ * (n / 2 - 1) / 2) % 2 = 0 then 1 else -1
  let coeff : ℤ := eps * (localCountNat n σ : ℤ) * ((n / σ : ℕ) : ℤ)
  let jPair : ℤ × ℕ := if (n / σ) % 2 = 0 then (-1, 1) else cotSumPair σ
  wsPairMul (coeff, 1) jPair

/-- Exact rational agreement between `wangSunTermPair n σ` and the `σ`-summand of
`wangSunSumRat n`. -/
theorem wangSunTermPair_eq (n σ : ℕ) :
    ((wangSunTermPair n σ).1 : ℚ) / ((wangSunTermPair n σ).2 : ℚ) =
      (epsSign n σ : ℚ) * (localCount n σ : ℚ) * ((n / σ : ℕ) : ℚ) *
        if Even (n / σ) then -1 else cotSumRat σ := by
  rw [wangSunTermPair, wsPairMul_eq]
  dsimp only
  rw [← epsSign_eq_ite, ← localCount_eq_localCountNat, Nat.cast_one, div_one]
  push_cast
  congr 1
  by_cases h : Even (n / σ)
  · have hm : (n / σ) % 2 = 0 := Nat.even_iff.mp h
    simp [h, hm]
  · have hne : (n / σ) % 2 ≠ 0 := mt Nat.even_iff.mpr h
    simp [h, hne, cotSumRat_eq_div σ]

/-- Kernel-reducible `(num, den)` evaluator for `wangSunSumRat n`. -/
def wangSunSumPair (n : ℕ) : ℤ × ℕ :=
  if n = 0 then (0, 1)
  else
    ((List.range (n + 1)).filter (fun σ ↦ σ ≠ 0 ∧ σ % 2 = 0 ∧ n % σ = 0)).foldl
      (fun acc σ ↦ wsPairAdd acc (wangSunTermPair n σ)) (0, 1)

private theorem foldl_wsPairAdd_eq_sum (f : ℕ → ℤ × ℕ) :
    ∀ (l : List ℕ) (init : ℤ × ℕ),
      let res := l.foldl (fun acc x ↦ wsPairAdd acc (f x)) init
      (res.1 : ℚ) / res.2 =
        (init.1 : ℚ) / init.2 + (l.map fun x ↦ ((f x).1 : ℚ) / (f x).2).sum
  | [], init => by simp
  | x :: xs, init => by
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [foldl_wsPairAdd_eq_sum f xs (wsPairAdd init (f x)), wsPairAdd_eq]
    ring

/-- Exact agreement between `wangSunSumRat n` and `wangSunSumPair n`, allowing `decide`
evaluation of `wangSunSumRat` and `wangSunSum`. -/
theorem wangSunSumRat_eq_div (n : ℕ) :
    wangSunSumRat n = ((wangSunSumPair n).1 : ℚ) / ((wangSunSumPair n).2 : ℚ) := by
  rw [wangSunSumPair]
  by_cases hn0 : n = 0
  · subst hn0
    simp [wangSunSumRat_def]
  simp only [hn0, ↓reduceIte]
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
  let l : List ℕ := (List.range (n + 1)).filter (fun σ ↦ σ ≠ 0 ∧ σ % 2 = 0 ∧ n % σ = 0)
  have hl_nodup : l.Nodup := List.nodup_range.filter _
  have htoFinset : l.toFinset = n.divisors.filter Even := by
    ext σ
    simp only [l, List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq,
      Finset.mem_filter, Nat.mem_divisors, ne_eq, hn0, not_false_eq_true, and_true, Nat.even_iff]
    constructor
    · rintro ⟨_, _, hmod2, hmod_n⟩
      exact ⟨Nat.dvd_of_mod_eq_zero hmod_n, hmod2⟩
    · rintro ⟨hσ_dvd, hmod2⟩
      have hσ0 : σ ≠ 0 := fun h ↦ hn0 (zero_dvd_iff.mp (h ▸ hσ_dvd))
      have hle : σ ≤ n := Nat.le_of_dvd hn_pos hσ_dvd
      exact ⟨Nat.lt_succ_of_le hle, hσ0, hmod2, Nat.mod_eq_zero_of_dvd hσ_dvd⟩
  rw [foldl_wsPairAdd_eq_sum (wangSunTermPair n) l (0, 1),
    show ((0 : ℤ) : ℚ) / ((1 : ℕ) : ℚ) = 0 by simp, zero_add,
    ← List.sum_toFinset (fun σ ↦ ((wangSunTermPair n σ).1 : ℚ) / (wangSunTermPair n σ).2)
      hl_nodup,
    htoFinset, wangSunSumRat_def]
  refine Finset.sum_congr rfl fun σ _ ↦ (wangSunTermPair_eq n σ).symm

private theorem cotSumRat_of_pair {σ : ℕ} {num : ℤ} {den : ℕ}
    (h : cotSumPair σ = (num, den)) : cotSumRat σ = (num : ℚ) / (den : ℚ) := by
  rw [cotSumRat_eq_div σ, h]

private theorem wangSunSumRat_of_pair {n : ℕ} {num : ℤ} {den : ℕ}
    (h : wangSunSumPair n = (num, den)) : wangSunSumRat n = (num : ℚ) / (den : ℚ) := by
  rw [wangSunSumRat_eq_div n, h]

/-! ### Cotangent sum evaluations for Section 9 -/

/-- Rational evaluation `cotSumRat 2 = 0`. -/
theorem cotSumRat_two : cotSumRat 2 = 0 := by
  have h : cotSumPair 2 = (0, 1) := by decide
  rw [cotSumRat_of_pair h]
  simp

/-- Complex evaluation `cotSum 2 = 0`. -/
theorem cotSum_two : cotSum 2 = 0 := by
  rw [cotSum_eq_cotSumRat (by decide : Even 2), cotSumRat_two, Rat.cast_zero]

/-- Rational evaluation `cotSumRat 4 = -2`. -/
theorem cotSumRat_four : cotSumRat 4 = -2 := by
  have h : cotSumPair 4 = (-2, 1) := by decide
  rw [cotSumRat_of_pair h]
  simp

/-- Complex evaluation `cotSum 4 = -2`. -/
theorem cotSum_four : cotSum 4 = -2 := by
  rw [cotSum_eq_cotSumRat (by decide : Even 4), cotSumRat_four]
  push_cast
  rfl

/-- Rational evaluation `cotSumRat 8 = -2306`. -/
theorem cotSumRat_eight : cotSumRat 8 = -2306 := by
  have h : cotSumPair 8 = (-2306, 1) := by decide
  rw [cotSumRat_of_pair h]
  simp

/-- Complex evaluation `cotSum 8 = -2306`. -/
theorem cotSum_eight : cotSum 8 = -2306 := by
  rw [cotSum_eq_cotSumRat (by decide : Even 8), cotSumRat_eight]
  push_cast
  rfl

/-- Rational evaluation `cotSumRat 20 = -63332915694394747754 / 3125`. -/
theorem cotSumRat_twenty : cotSumRat 20 = -63332915694394747754 / 3125 := by
  have h : cotSumPair 20 = (-63332915694394747754, 3125) := by decide
  rw [cotSumRat_of_pair h]
  push_cast
  rfl

/-- Complex evaluation `cotSum 20 = -63332915694394747754 / 3125`. -/
theorem cotSum_twenty : cotSum 20 = -63332915694394747754 / 3125 := by
  rw [cotSum_eq_cotSumRat (by decide : Even 20), cotSumRat_twenty]
  push_cast
  rfl

/-- Rational evaluation `cotSumRat 22 = 74674004155100687824 / 11`. -/
theorem cotSumRat_twentyTwo : cotSumRat 22 = 74674004155100687824 / 11 := by
  have h : cotSumPair 22 = (74674004155100687824, 11) := by decide
  rw [cotSumRat_of_pair h]
  push_cast
  rfl

/-- Complex evaluation `cotSum 22 = 74674004155100687824 / 11`. -/
theorem cotSum_twentyTwo : cotSum 22 = 74674004155100687824 / 11 := by
  rw [cotSum_eq_cotSumRat (by decide : Even 22), cotSumRat_twentyTwo]
  push_cast
  rfl

/-- Rational evaluation `cotSumRat 24 = -1446060869245578141305235682 / 531441`. -/
theorem cotSumRat_twentyFour :
    cotSumRat 24 = -1446060869245578141305235682 / 531441 := by
  have h : cotSumPair 24 = (-1446060869245578141305235682, 531441) := by decide
  rw [cotSumRat_of_pair h]
  push_cast
  rfl

/-- Complex evaluation `cotSum 24 = -1446060869245578141305235682 / 531441`. -/
theorem cotSum_twentyFour :
    cotSum 24 = -1446060869245578141305235682 / 531441 := by
  rw [cotSum_eq_cotSumRat (by decide : Even 24), cotSumRat_twentyFour]
  push_cast
  rfl

/-! ### Table 1: Numerical values of `S_n` for `n = 6, 8, ..., 24` -/

/-- Exact rational evaluation `wangSunSumRat 6 = 1456 / 27`. -/
theorem wangSunSumRat_six : wangSunSumRat 6 = 1456 / 27 := by
  have h : wangSunSumPair 6 = (1456, 27) := by decide
  rw [wangSunSumRat_of_pair h]
  push_cast
  rfl

/-- Exact complex evaluation `wangSunSum 6 = 1456 / 27`. -/
theorem wangSunSum_six : wangSunSum 6 = 1456 / 27 := by
  rw [wangSunSum_eq_wangSunSumRat 6 (by decide), wangSunSumRat_six]
  push_cast
  rfl

/-- Exact rational evaluation `wangSunSumRat 8 = -2300`. -/
theorem wangSunSumRat_eight : wangSunSumRat 8 = -2300 := by
  have h : wangSunSumPair 8 = (-2300, 1) := by decide
  rw [wangSunSumRat_of_pair h]
  simp

/-- Exact complex evaluation `wangSunSum 8 = -2300`. -/
theorem wangSunSum_eight : wangSunSum 8 = -2300 := by
  rw [wangSunSum_eq_wangSunSumRat 8 (by decide), wangSunSumRat_eight]
  push_cast
  rfl

/-- Exact rational evaluation `wangSunSumRat 10 = 762256 / 5`. -/
theorem wangSunSumRat_ten : wangSunSumRat 10 = 762256 / 5 := by
  have h : wangSunSumPair 10 = (762256, 5) := by decide
  rw [wangSunSumRat_of_pair h]
  push_cast
  rfl

/-- Exact complex evaluation `wangSunSum 10 = 762256 / 5`. -/
theorem wangSunSum_ten : wangSunSum 10 = 762256 / 5 := by
  rw [wangSunSum_eq_wangSunSumRat 10 (by decide), wangSunSumRat_ten]
  push_cast
  rfl

/-- Exact rational evaluation `wangSunSumRat 12 = -10643506432 / 729`. -/
theorem wangSunSumRat_twelve : wangSunSumRat 12 = -10643506432 / 729 := by
  have h : wangSunSumPair 12 = (-10643506432, 729) := by decide
  rw [wangSunSumRat_of_pair h]
  push_cast
  rfl

/-- Exact complex evaluation `wangSunSum 12 = -10643506432 / 729`. -/
theorem wangSunSum_twelve : wangSunSum 12 = -10643506432 / 729 := by
  rw [wangSunSum_eq_wangSunSumRat 12 (by decide), wangSunSumRat_twelve]
  push_cast
  rfl

/-- Exact rational evaluation `wangSunSumRat 14 = 13444304416 / 7`. -/
theorem wangSunSumRat_fourteen : wangSunSumRat 14 = 13444304416 / 7 := by
  have h : wangSunSumPair 14 = (13444304416, 7) := by decide
  rw [wangSunSumRat_of_pair h]
  push_cast
  rfl

/-- Exact complex evaluation `wangSunSum 14 = 13444304416 / 7`. -/
theorem wangSunSum_fourteen : wangSunSum 14 = 13444304416 / 7 := by
  rw [wangSunSum_eq_wangSunSumRat 14 (by decide), wangSunSumRat_fourteen]
  push_cast
  rfl

/-- Exact rational evaluation `wangSunSumRat 16 = -332995177452`. -/
theorem wangSunSumRat_sixteen : wangSunSumRat 16 = -332995177452 := by
  have h : wangSunSumPair 16 = (-332995177452, 1) := by decide
  rw [wangSunSumRat_of_pair h]
  simp

/-- Exact complex evaluation `wangSunSum 16 = -332995177452`. -/
theorem wangSunSum_sixteen : wangSunSum 16 = -332995177452 := by
  rw [wangSunSum_eq_wangSunSumRat 16 (by decide), wangSunSumRat_sixteen]
  push_cast
  rfl

/-- Exact rational evaluation `wangSunSumRat 18 = 1450048309488389824 / 19683`. -/
theorem wangSunSumRat_eighteen : wangSunSumRat 18 = 1450048309488389824 / 19683 := by
  have h : wangSunSumPair 18 = (1450048309488389824, 19683) := by decide
  rw [wangSunSumRat_of_pair h]
  push_cast
  rfl

/-- Exact complex evaluation `wangSunSum 18 = 1450048309488389824 / 19683`. -/
theorem wangSunSum_eighteen : wangSunSum 18 = 1450048309488389824 / 19683 := by
  rw [wangSunSum_eq_wangSunSumRat 18 (by decide), wangSunSumRat_eighteen]
  push_cast
  rfl

/-- Exact rational evaluation `wangSunSumRat 20 = -63332915694394741504 / 3125`. -/
theorem wangSunSumRat_twenty : wangSunSumRat 20 = -63332915694394741504 / 3125 := by
  have h : wangSunSumPair 20 = (-63332915694394741504, 3125) := by decide
  rw [wangSunSumRat_of_pair h]
  push_cast
  rfl

/-- Exact complex evaluation `wangSunSum 20 = -63332915694394741504 / 3125`. -/
theorem wangSunSum_twenty : wangSunSum 20 = -63332915694394741504 / 3125 := by
  rw [wangSunSum_eq_wangSunSumRat 20 (by decide), wangSunSumRat_twenty]
  push_cast
  rfl

/-- Exact rational evaluation `wangSunSumRat 22 = 74674004155100687824 / 11`. -/
theorem wangSunSumRat_twentyTwo : wangSunSumRat 22 = 74674004155100687824 / 11 := by
  have h : wangSunSumPair 22 = (74674004155100687824, 11) := by decide
  rw [wangSunSumRat_of_pair h]
  push_cast
  rfl

/-- Exact complex evaluation `wangSunSum 22 = 74674004155100687824 / 11`. -/
theorem wangSunSum_twentyTwo : wangSunSum 22 = 74674004155100687824 / 11 := by
  rw [wangSunSum_eq_wangSunSumRat 22 (by decide), wangSunSumRat_twentyTwo]
  push_cast
  rfl

/-- Exact rational evaluation
`wangSunSumRat 24 = -1446060869245578144968989936 / 531441`. -/
theorem wangSunSumRat_twentyFour :
    wangSunSumRat 24 = -1446060869245578144968989936 / 531441 := by
  have h : wangSunSumPair 24 = (-1446060869245578144968989936, 531441) := by decide
  rw [wangSunSumRat_of_pair h]
  push_cast
  rfl

/-- Exact complex evaluation
`wangSunSum 24 = -1446060869245578144968989936 / 531441`. -/
theorem wangSunSum_twentyFour :
    wangSunSum 24 = -1446060869245578144968989936 / 531441 := by
  rw [wangSunSum_eq_wangSunSumRat 24 (by decide), wangSunSumRat_twentyFour]
  push_cast
  rfl

/-! ### Section 9 intermediate example: `n = 8` -/

/-- Even-divisor contribution at `n = 8, σ = 2` (rational): `8`. -/
theorem wangSunTermRat_eight_two :
    (epsSign 8 2 : ℚ) * (localCount 8 2 : ℚ) * ((8 / 2 : ℕ) : ℚ) *
      (if Even (8 / 2) then -1 else cotSumRat 2) = 8 := by
  rw [← wangSunTermPair_eq]
  have h : wangSunTermPair 8 2 = (8, 1) := by decide
  rw [h]
  simp

/-- Even-divisor contribution at `n = 8, σ = 4` (rational): `-2`. -/
theorem wangSunTermRat_eight_four :
    (epsSign 8 4 : ℚ) * (localCount 8 4 : ℚ) * ((8 / 4 : ℕ) : ℚ) *
      (if Even (8 / 4) then -1 else cotSumRat 4) = -2 := by
  rw [← wangSunTermPair_eq]
  have h : wangSunTermPair 8 4 = (-2, 1) := by decide
  rw [h]
  simp

/-- Even-divisor contribution at `n = 8, σ = 8` (rational): `-2306`. -/
theorem wangSunTermRat_eight_eight :
    (epsSign 8 8 : ℚ) * (localCount 8 8 : ℚ) * ((8 / 8 : ℕ) : ℚ) *
      (if Even (8 / 8) then -1 else cotSumRat 8) = -2306 := by
  rw [← wangSunTermPair_eq]
  have h : wangSunTermPair 8 8 = (-2306, 1) := by decide
  rw [h]
  simp

/-- Even-divisor contribution at `n = 8, σ = 2` (complex): `8`. -/
theorem wangSunTerm_eight_two :
    (epsSign 8 2 : ℂ) * (localCount 8 2 : ℂ) * ((8 / 2 : ℕ) : ℂ) * jBlock 8 2 = 8 := by
  rw [jBlock_of_even (by decide)]
  have h := congrArg (Rat.cast (K := ℂ)) wangSunTermRat_eight_two
  simpa [show Even (8 / 2) by decide] using h

/-- Even-divisor contribution at `n = 8, σ = 4` (complex): `-2`. -/
theorem wangSunTerm_eight_four :
    (epsSign 8 4 : ℂ) * (localCount 8 4 : ℂ) * ((8 / 4 : ℕ) : ℂ) * jBlock 8 4 = -2 := by
  rw [jBlock_of_even (by decide)]
  have h := congrArg (Rat.cast (K := ℂ)) wangSunTermRat_eight_four
  simpa [show Even (8 / 4) by decide] using h

/-- Even-divisor contribution at `n = 8, σ = 8` (complex): `-2306`. -/
theorem wangSunTerm_eight_eight :
    (epsSign 8 8 : ℂ) * (localCount 8 8 : ℂ) * ((8 / 8 : ℕ) : ℂ) * jBlock 8 8 = -2306 := by
  rw [jBlock_of_not_even (by decide), cotSum_eq_cotSumRat (by decide : Even 8)]
  have h := congrArg (Rat.cast (K := ℂ)) wangSunTermRat_eight_eight
  simpa [show ¬ Even (8 / 8) by decide] using h

/-- Divisor-sum breakdown for `S_8` (rational): `S_8 = 8 + (-2) + (-2306) = -2300`. -/
theorem wangSunSumRat_eight_divisor_sum :
    wangSunSumRat 8 = (8 : ℚ) + (-2) + (-2306) := by
  have hdiv : (8 : ℕ).divisors.filter Even = {2, 4, 8} := by decide
  rw [wangSunSumRat_def, hdiv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton, wangSunTermRat_eight_two, wangSunTermRat_eight_four,
    wangSunTermRat_eight_eight]
  ring

/-- Divisor-sum breakdown for `S_8` (complex): `S_8 = 8 - 2 - 2306 = -2300`. -/
theorem wangSunSum_eight_divisor_sum :
    wangSunSum 8 = (8 : ℂ) - 2 - 2306 := by
  have hdiv : (8 : ℕ).divisors.filter Even = {2, 4, 8} := by decide
  rw [wangSunSum_eq_sum_even_divisors 8 (by decide), hdiv, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton, wangSunTerm_eight_two,
    wangSunTerm_eight_four, wangSunTerm_eight_eight]
  ring

/-! ### Section 9 intermediate example: `n = 20` -/

/-- Sign evaluation `epsSign 20 2 = -1`. -/
theorem epsSign_twenty_two : epsSign 20 2 = -1 := by
  rw [epsSign_eq_ite]; decide

/-- Sign evaluation `epsSign 20 4 = 1`. -/
theorem epsSign_twenty_four : epsSign 20 4 = 1 := by
  rw [epsSign_eq_ite]; decide

/-- Sign evaluation `epsSign 20 10 = -1`. -/
theorem epsSign_twenty_ten : epsSign 20 10 = -1 := by
  rw [epsSign_eq_ite]; decide

/-- Sign evaluation `epsSign 20 20 = 1`. -/
theorem epsSign_twenty_twenty : epsSign 20 20 = 1 := by
  rw [epsSign_eq_ite]; decide

/-- Multiplicity evaluation `localCount 20 2 = 3`. -/
theorem localCount_twenty_two : localCount 20 2 = 3 := by
  rw [localCount_eq_localCountNat]; decide

/-- Multiplicity evaluation `localCount 20 4 = 3`. -/
theorem localCount_twenty_four : localCount 20 4 = 3 := by
  rw [localCount_eq_localCountNat]; decide

/-- Multiplicity evaluation `localCount 20 10 = 1`. -/
theorem localCount_twenty_ten : localCount 20 10 = 1 := by
  rw [localCount_eq_localCountNat]; decide

/-- Multiplicity evaluation `localCount 20 20 = 1`. -/
theorem localCount_twenty_twenty : localCount 20 20 = 1 := by
  rw [localCount_eq_localCountNat]; decide

/-- Prime-power factorization `N_{20}(2) = N_{2^2}(2) N_5(1)`. -/
theorem localCount_twenty_two_eq_mul :
    localCount 20 2 = localCount (2 ^ 2) 2 * localCount 5 1 := by
  simpa using localCount_mul_of_coprime (m := 4) (n := 5) (σ₁ := 2) (σ₂ := 1)
    (by decide) (by omega) (by omega) (by decide) (by decide)

/-- Prime-power factorization `N_{20}(4) = N_{2^2}(4) N_5(1)`. -/
theorem localCount_twenty_four_eq_mul :
    localCount 20 4 = localCount (2 ^ 2) 4 * localCount 5 1 := by
  simpa using localCount_mul_of_coprime (m := 4) (n := 5) (σ₁ := 4) (σ₂ := 1)
    (by decide) (by omega) (by omega) (by decide) (by decide)

/-- Prime-power factorization `N_{20}(10) = N_{2^2}(2) N_5(5)`. -/
theorem localCount_twenty_ten_eq_mul :
    localCount 20 10 = localCount (2 ^ 2) 2 * localCount 5 5 := by
  simpa using localCount_mul_of_coprime (m := 4) (n := 5) (σ₁ := 2) (σ₂ := 5)
    (by decide) (by omega) (by omega) (by decide) (by decide)

/-- Prime-power factorization `N_{20}(20) = N_{2^2}(4) N_5(5)`. -/
theorem localCount_twenty_twenty_eq_mul :
    localCount 20 20 = localCount (2 ^ 2) 4 * localCount 5 5 := by
  simpa using localCount_mul_of_coprime (m := 4) (n := 5) (σ₁ := 4) (σ₂ := 5)
    (by decide) (by omega) (by omega) (by decide) (by decide)

/-- Divisor-sum check for `S_{20}` in `ℚ`, exhibiting each even-divisor term (`σ = 2, 4, 10, 20`)
and matching `-63332915694394741504 / 3125`. -/
theorem wangSunSumRat_twenty_divisor_sum :
    wangSunSumRat 20 =
      (-1 : ℚ) * 3 * 10 * (-1) + 1 * 3 * 5 * (-2) + (-1 : ℚ) * 1 * 2 * (-1) +
        1 * 1 * 1 * (-63332915694394747754 / 3125) := by
  have hdiv : (20 : ℕ).divisors.filter Even = {2, 4, 10, 20} := by decide
  rw [wangSunSumRat_def, hdiv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  rw [epsSign_twenty_two, epsSign_twenty_four, epsSign_twenty_ten, epsSign_twenty_twenty]
  rw [localCount_twenty_two, localCount_twenty_four, localCount_twenty_ten,
    localCount_twenty_twenty]
  have h2 : Even (20 / 2) := by decide
  have h4 : ¬ Even (20 / 4) := by decide
  have h10 : Even (20 / 10) := by decide
  have h20 : ¬ Even (20 / 20) := by decide
  simp only [h2, h4, h10, h20, ↓reduceIte]
  rw [cotSumRat_four, cotSumRat_twenty]
  norm_num

/-- Divisor-sum check for `S_{20}` in `ℂ`, exhibiting each even-divisor term
(`σ = 2, 4, 10, 20`). -/
theorem wangSunSum_twenty_divisor_sum :
    wangSunSum 20 =
      (-1 : ℂ) * 3 * 10 * (-1) + 1 * 3 * 5 * (-2) + (-1 : ℂ) * 1 * 2 * (-1) +
        1 * 1 * 1 * (-63332915694394747754 / 3125) := by
  rw [wangSunSum_eq_wangSunSumRat 20 (by decide), wangSunSumRat_twenty_divisor_sum]
  push_cast
  rfl

/-! ### Section 9 intermediate example: `n = 22` -/

/-- For `n = 22`, the `σ = 2` term vanishes since `C_2 = 0`, so
`wangSunSumRat 22 = cotSumRat 22`. -/
theorem wangSunSumRat_twentyTwo_eq_cotSumRat : wangSunSumRat 22 = cotSumRat 22 := by
  have hdiv : (22 : ℕ).divisors.filter Even = {2, 22} := by decide
  rw [wangSunSumRat_def, hdiv, Finset.sum_insert (by decide), Finset.sum_singleton]
  have h2 : ¬ Even (22 / 2) := by decide
  have h22 : ¬ Even (22 / 22) := by decide
  have heps22 : epsSign 22 22 = 1 := by rw [epsSign_eq_ite]; decide
  have hcnt22 : localCount 22 22 = 1 := by rw [localCount_eq_localCountNat]; decide
  simp only [h2, h22, ↓reduceIte, cotSumRat_two, mul_zero, zero_add, heps22, hcnt22,
    show 22 / 22 = 1 by decide]
  norm_num

/-- For `n = 22`, `wangSunSum 22 = cotSum 22`. -/
theorem wangSunSum_twentyTwo_eq_cotSum : wangSunSum 22 = cotSum 22 := by
  rw [wangSunSum_eq_wangSunSumRat 22 (by decide), wangSunSumRat_twentyTwo_eq_cotSumRat,
    ← cotSum_eq_cotSumRat (by decide : Even 22)]

/-! ### Section 9 intermediate example: `n = 24` -/

/-- Sign evaluation `epsSign 24 2 = -1`. -/
theorem epsSign_twentyFour_two : epsSign 24 2 = -1 := by
  rw [epsSign_eq_ite]; decide

/-- Sign evaluation `epsSign 24 4 = 1`. -/
theorem epsSign_twentyFour_four : epsSign 24 4 = 1 := by
  rw [epsSign_eq_ite]; decide

/-- Sign evaluation `epsSign 24 6 = -1`. -/
theorem epsSign_twentyFour_six : epsSign 24 6 = -1 := by
  rw [epsSign_eq_ite]; decide

/-- Sign evaluation `epsSign 24 8 = 1`. -/
theorem epsSign_twentyFour_eight : epsSign 24 8 = 1 := by
  rw [epsSign_eq_ite]; decide

/-- Sign evaluation `epsSign 24 12 = 1`. -/
theorem epsSign_twentyFour_twelve : epsSign 24 12 = 1 := by
  rw [epsSign_eq_ite]; decide

/-- Sign evaluation `epsSign 24 24 = 1`. -/
theorem epsSign_twentyFour_twentyFour : epsSign 24 24 = 1 := by
  rw [epsSign_eq_ite]; decide

/-- Multiplicity evaluation `localCount 24 2 = 2`. -/
theorem localCount_twentyFour_two : localCount 24 2 = 2 := by
  rw [localCount_eq_localCountNat]; decide

/-- Multiplicity evaluation `localCount 24 4 = 1`. -/
theorem localCount_twentyFour_four : localCount 24 4 = 1 := by
  rw [localCount_eq_localCountNat]; decide

/-- Multiplicity evaluation `localCount 24 6 = 2`. -/
theorem localCount_twentyFour_six : localCount 24 6 = 2 := by
  rw [localCount_eq_localCountNat]; decide

/-- Multiplicity evaluation `localCount 24 8 = 1`. -/
theorem localCount_twentyFour_eight : localCount 24 8 = 1 := by
  rw [localCount_eq_localCountNat]; decide

/-- Multiplicity evaluation `localCount 24 12 = 1`. -/
theorem localCount_twentyFour_twelve : localCount 24 12 = 1 := by
  rw [localCount_eq_localCountNat]; decide

/-- Multiplicity evaluation `localCount 24 24 = 1`. -/
theorem localCount_twentyFour_twentyFour : localCount 24 24 = 1 := by
  rw [localCount_eq_localCountNat]; decide

/-- Prime-power factorization `N_{24}(2) = N_{2^3}(2) N_3(1)`. -/
theorem localCount_twentyFour_two_eq_mul :
    localCount 24 2 = localCount (2 ^ 3) 2 * localCount 3 1 := by
  simpa using localCount_mul_of_coprime (m := 8) (n := 3) (σ₁ := 2) (σ₂ := 1)
    (by decide) (by omega) (by omega) (by decide) (by decide)

/-- Prime-power factorization `N_{24}(4) = N_{2^3}(4) N_3(1)`. -/
theorem localCount_twentyFour_four_eq_mul :
    localCount 24 4 = localCount (2 ^ 3) 4 * localCount 3 1 := by
  simpa using localCount_mul_of_coprime (m := 8) (n := 3) (σ₁ := 4) (σ₂ := 1)
    (by decide) (by omega) (by omega) (by decide) (by decide)

/-- Prime-power factorization `N_{24}(6) = N_{2^3}(2) N_3(3)`. -/
theorem localCount_twentyFour_six_eq_mul :
    localCount 24 6 = localCount (2 ^ 3) 2 * localCount 3 3 := by
  simpa using localCount_mul_of_coprime (m := 8) (n := 3) (σ₁ := 2) (σ₂ := 3)
    (by decide) (by omega) (by omega) (by decide) (by decide)

/-- Prime-power factorization `N_{24}(8) = N_{2^3}(8) N_3(1)`. -/
theorem localCount_twentyFour_eight_eq_mul :
    localCount 24 8 = localCount (2 ^ 3) 8 * localCount 3 1 := by
  simpa using localCount_mul_of_coprime (m := 8) (n := 3) (σ₁ := 8) (σ₂ := 1)
    (by decide) (by omega) (by omega) (by decide) (by decide)

/-- Prime-power factorization `N_{24}(12) = N_{2^3}(4) N_3(3)`. -/
theorem localCount_twentyFour_twelve_eq_mul :
    localCount 24 12 = localCount (2 ^ 3) 4 * localCount 3 3 := by
  simpa using localCount_mul_of_coprime (m := 8) (n := 3) (σ₁ := 4) (σ₂ := 3)
    (by decide) (by omega) (by omega) (by decide) (by decide)

/-- Prime-power factorization `N_{24}(24) = N_{2^3}(8) N_3(3)`. -/
theorem localCount_twentyFour_twentyFour_eq_mul :
    localCount 24 24 = localCount (2 ^ 3) 8 * localCount 3 3 := by
  simpa using localCount_mul_of_coprime (m := 8) (n := 3) (σ₁ := 8) (σ₂ := 3)
    (by decide) (by omega) (by omega) (by decide) (by decide)

/-- Divisor-sum check for `S_{24}` in `ℚ`, exhibiting each even-divisor term
(`σ = 2, 4, 6, 8, 12, 24`) and matching `-1446060869245578144968989936 / 531441`. -/
theorem wangSunSumRat_twentyFour_divisor_sum :
    wangSunSumRat 24 =
      (-1 : ℚ) * 2 * 12 * (-1) + 1 * 1 * 6 * (-1) + (-1 : ℚ) * 2 * 4 * (-1) +
        1 * 1 * 3 * (-2306) + 1 * 1 * 2 * (-1) +
        1 * 1 * 1 * (-1446060869245578141305235682 / 531441) := by
  have hdiv : (24 : ℕ).divisors.filter Even = {2, 4, 6, 8, 12, 24} := by decide
  rw [wangSunSumRat_def, hdiv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  rw [epsSign_twentyFour_two, epsSign_twentyFour_four, epsSign_twentyFour_six,
    epsSign_twentyFour_eight, epsSign_twentyFour_twelve, epsSign_twentyFour_twentyFour]
  rw [localCount_twentyFour_two, localCount_twentyFour_four, localCount_twentyFour_six,
    localCount_twentyFour_eight, localCount_twentyFour_twelve, localCount_twentyFour_twentyFour]
  have h2 : Even (24 / 2) := by decide
  have h4 : Even (24 / 4) := by decide
  have h6 : Even (24 / 6) := by decide
  have h8 : ¬ Even (24 / 8) := by decide
  have h12 : Even (24 / 12) := by decide
  have h24 : ¬ Even (24 / 24) := by decide
  simp only [h2, h4, h6, h8, h12, h24, ↓reduceIte]
  rw [cotSumRat_eight, cotSumRat_twentyFour]
  norm_num

/-- Divisor-sum check for `S_{24}` in `ℂ`, exhibiting each even-divisor term
(`σ = 2, 4, 6, 8, 12, 24`). -/
theorem wangSunSum_twentyFour_divisor_sum :
    wangSunSum 24 =
      (-1 : ℂ) * 2 * 12 * (-1) + 1 * 1 * 6 * (-1) + (-1 : ℂ) * 2 * 4 * (-1) +
        1 * 1 * 3 * (-2306) + 1 * 1 * 2 * (-1) +
        1 * 1 * 1 * (-1446060869245578141305235682 / 531441) := by
  rw [wangSunSum_eq_wangSunSumRat 24 (by decide), wangSunSumRat_twentyFour_divisor_sum]
  push_cast
  rfl

end Papers.arxiv_2610_02806
