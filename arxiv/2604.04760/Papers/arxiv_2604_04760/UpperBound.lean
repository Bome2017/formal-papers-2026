module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benedikt Pago, "Optimal Lower Bounds for
   Symmetric Modular Circuits", arXiv:2604.04760, https://arxiv.org/abs/2604.04760. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2604_04760.CircuitSymmetry

import Papers.arxiv_2604_04760.BinomialPeriod
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Symmetric Modular Circuit Upper Bounds (Section 5)

Unconditional formalization under standard Lean axioms of Section 5 of `arXiv:2604.04760`:

1. **`ZpqExpr` and `ModCircuitOfOutputType`** (Definition of `ℤ_{pq}`-expressions and circuits of
   output type `q`).
2. **Lemma `lem:fromExpressionsToCircuits`** (`fromExpressionsToCircuits`): every
   `ℤ_{pq}`-expression is realised by a depth-2 `MOD_m`-circuit of output type `q` preserving
   `Sym_n`-symmetry.
3. **Lemma `lem:symmetricCircuitsForZpqExpressions`** (`symmetricCircuitsForZpqExpressions`):
   the indicator `t_{q^ν}(x) = [q^ν ∤ |x|_0]` is expressible as a `Sym_n`-symmetric
   `ℤ_{pq}`-expression and realised by a depth-2 `Sym_n`-symmetric `MOD_m`-circuit of output type
   `q` with `≤ 1 + q^ν * (n * p)^(q^ν)` gates.
4. **Theorem `thm:upperbound1`** (`upperbound1`, [Idziak–Kawałek–Krzaczkowski, Prop. 3.1]):
   for `m` with `r ≥ 2` distinct prime divisors, there is a `Sym_n`-symmetric depth-2
   `MOD_m`-circuit for `AND_n` of size `2^{O(n^{1/r} * log n)}`.
5. **Theorem `thm:upperbound2`** (`upperbound2`): recursive blockwise application of
   `upperbound1` yields an `Aut(T_n^k)`-symmetric depth-`2h` `MOD_m`-circuit for `AND_n` of size
   `2^{O(k_max^{1/r} * log k_max)}`.
-/

public section

namespace Papers.arxiv_2604_04760

/-! ### Part 1: `ℤ_{pq}`-Expressions and Circuits of Output Type `q` -/

section ZpqExpressions

/-- The indicator map `b : ZMod p → ZMod q` sending `0 ↦ 0` and nonzero residues to `1`. -/
@[expose] public def zpqBit (p q : ℕ) (a : ZMod p) : ZMod q :=
  if a = 0 then 0 else 1

/-- An `n`-ary `ℤ_{pq}`-expression `∑_t α_t * b(∑_i β_{t,i} x_i + c_t mod p) mod q`
(Section 5.1, `arxiv_version.tex:984`). -/
structure ZpqExpr (p q n : ℕ) where
  /-- Number of summands. -/
  numTerms : ℕ
  /-- Outer coefficients `α_t ∈ ZMod q`. -/
  coeff : Fin numTerms → ZMod q
  /-- Inner linear weights `β_{t,i} ∈ ZMod p`. -/
  weights : Fin numTerms → Fin n → ZMod p
  /-- Inner constant shifts `c_t ∈ ZMod p`. -/
  const : Fin numTerms → ZMod p

/-- Evaluate a `ℤ_{pq}`-expression on a Boolean input `x : Fin n → Bool`. -/
def ZpqExpr.eval {p q n : ℕ} (E : ZpqExpr p q n) (x : Fin n → Bool) : ZMod q :=
  ∑ t : Fin E.numTerms, E.coeff t *
    zpqBit p q ((∑ i : Fin n, E.weights t i * (if x i then (1 : ZMod p) else 0)) + E.const t)

/-- A `ℤ_{pq}`-expression is `Sym_n`-symmetric if every permutation `π ∈ Sym_n` extends to a
permutation `σ` of its terms preserving `coeff`, `const`, and `weights`. -/
def ZpqExpr.IsSymmetric {p q n : ℕ} (E : ZpqExpr p q n) : Prop :=
  ∀ π : Equiv.Perm (Fin n), ∃ σ : Equiv.Perm (Fin E.numTerms),
    ∀ t : Fin E.numTerms,
      E.coeff (σ t) = E.coeff t ∧
      E.const (σ t) = E.const t ∧
      ∀ i : Fin n, E.weights (σ t) (π i) = E.weights t i

/-- A depth-2 `MOD_m`-circuit of output type `q` (`arxiv_version.tex:996`): one layer of `MOD_m^R`
gates fed by the `n` input variables, together with designated output wire multiplicities summed
modulo `q`. -/
structure ModCircuitOfOutputType (m q n : ℕ) where
  /-- Number of modular gates in layer 1. -/
  numGates : ℕ
  /-- Accepting residue set of each gate. -/
  accept : Fin numGates → Finset (ZMod m)
  /-- Input-to-gate wire multiplicities. -/
  mult : Fin n → Fin numGates → ℕ
  /-- Output wire multiplicities from each gate. -/
  outMult : Fin numGates → ℕ

/-- Boolean output of layer-1 gate `g` on input `x`. -/
def ModCircuitOfOutputType.evalGate {m q n : ℕ} (C : ModCircuitOfOutputType m q n)
    (g : Fin C.numGates) (x : Fin n → Bool) : Bool :=
  decide (((∑ i : Fin n, C.mult i g * (x i).toNat : ℕ) : ZMod m) ∈ C.accept g)

/-- Evaluation in `ZMod q` of a `MOD_m`-circuit of output type `q`. -/
def ModCircuitOfOutputType.eval {m q n : ℕ} (C : ModCircuitOfOutputType m q n)
    (x : Fin n → Bool) : ZMod q :=
  ∑ g : Fin C.numGates, (C.outMult g : ZMod q) * (if C.evalGate g x then 1 else 0)

/-- Total size (gates + input wires + output wires) of a `MOD_m`-circuit of output type `q`. -/
def ModCircuitOfOutputType.size {m q n : ℕ} (C : ModCircuitOfOutputType m q n) : ℕ :=
  n + C.numGates + (∑ g : Fin C.numGates, ∑ i : Fin n, C.mult i g) +
    ∑ g : Fin C.numGates, C.outMult g

/-- `Sym_n`-symmetry of a `MOD_m`-circuit of output type `q`. -/
def ModCircuitOfOutputType.IsSymmetric {m q n : ℕ} (C : ModCircuitOfOutputType m q n) : Prop :=
  ∀ π : Equiv.Perm (Fin n), ∃ σ : Equiv.Perm (Fin C.numGates),
    ∀ g : Fin C.numGates,
      C.accept (σ g) = C.accept g ∧
      C.outMult (σ g) = C.outMult g ∧
      ∀ i : Fin n, C.mult (π i) (σ g) = C.mult i g

/-- `lem:fromExpressionsToCircuits` (`arxiv_version.tex:999`): if `m > 0` has prime factors `p`
and `q`, then every `ℤ_{pq}`-expression `E` is realised by a depth-2 `MOD_m`-circuit `C` of output
type `q`, with `C.numGates = E.numTerms`, `C.size ≤ n + E.numTerms * (1 + n * p + q)`, and
preserving `Sym_n`-symmetry. -/
theorem fromExpressionsToCircuits {p q m n : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpm : p ∣ m) (hm : 0 < m) (E : ZpqExpr p q n) :
    ∃ C : ModCircuitOfOutputType m q n,
      C.numGates = E.numTerms ∧
      (∀ x : Fin n → Bool, C.eval x = E.eval x) ∧
      (∀ g : Fin C.numGates, C.outMult g < q) ∧
      C.size ≤ n + E.numTerms * (1 + n * p + q) ∧
      (E.IsSymmetric → C.IsSymmetric) := by
  have : NeZero m := ⟨hm.ne'⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero q := ⟨hq.ne_zero⟩
  let C : ModCircuitOfOutputType m q n :=
    { numGates := E.numTerms
      accept := fun t ↦ Finset.univ.filter (fun r : ZMod m ↦ (r.val + (E.const t).val) % p ≠ 0)
      mult := fun i t ↦ (E.weights t i).val
      outMult := fun t ↦ (E.coeff t).val }
  refine ⟨C, rfl, ?_, fun g ↦ ZMod.val_lt (E.coeff g), ?_, ?_⟩
  · intro x
    unfold ModCircuitOfOutputType.eval ZpqExpr.eval
    apply Finset.sum_congr rfl
    intro t _
    have hcoeff : ((C.outMult t : ℕ) : ZMod q) = E.coeff t := ZMod.natCast_zmod_val (E.coeff t)
    rw [hcoeff]
    congr 1
    -- Compare `if C.evalGate t x then 1 else 0` with `zpqBit p q (...)`.
    have hsum_cast : ((∑ i : Fin n, (E.weights t i).val * (x i).toNat : ℕ) : ZMod p) =
        ∑ i : Fin n, E.weights t i * (if x i then (1 : ZMod p) else 0) := by
      push_cast
      apply Finset.sum_congr rfl
      intro i _
      rw [ZMod.natCast_zmod_val]
      cases x i <;> simp
    have hmod_eq : ((((∑ i : Fin n, (E.weights t i).val * (x i).toNat : ℕ) : ZMod m).val +
        (E.const t).val) % p = 0) ↔
        ((∑ i : Fin n, E.weights t i * (if x i then (1 : ZMod p) else 0)) + E.const t = 0) := by
      set S : ℕ := ∑ i : Fin n, (E.weights t i).val * (x i).toNat
      have hval_m : (S : ZMod m).val = S % m := ZMod.val_natCast m S
      have hmod_p : ((S % m) + (E.const t).val) % p = (S + (E.const t).val) % p := by
        rw [Nat.add_mod, Nat.mod_mod_of_dvd S hpm, ← Nat.add_mod]
      rw [hval_m, hmod_p, ← Nat.dvd_iff_mod_eq_zero,
        ← ZMod.natCast_eq_zero_iff (a := S + (E.const t).val) (b := p)]
      push_cast
      rw [hsum_cast, ZMod.natCast_zmod_val]
    unfold ModCircuitOfOutputType.evalGate zpqBit
    dsimp only [C]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
    by_cases h0 : (∑ i : Fin n, E.weights t i * (if x i then (1 : ZMod p) else 0)) + E.const t = 0
    · have h0' : ((((∑ i : Fin n, (E.weights t i).val * (x i).toNat : ℕ) : ZMod m).val +
          (E.const t).val) % p = 0) := hmod_eq.mpr h0
      simp only [h0, ↓reduceIte]
      split_ifs with hne
      · exact absurd h0' hne
      · rfl
    · have h0' : ((((∑ i : Fin n, (E.weights t i).val * (x i).toNat : ℕ) : ZMod m).val +
          (E.const t).val) % p ≠ 0) := mt hmod_eq.mp h0
      simp only [h0, ↓reduceIte]
      split_ifs
      rfl
  · unfold ModCircuitOfOutputType.size
    have hmult_le : ∀ (g : Fin C.numGates), ∑ i : Fin n, C.mult i g ≤ n * p := by
      intro g
      calc ∑ i : Fin n, C.mult i g
          ≤ ∑ _i : Fin n, p := Finset.sum_le_sum (fun i _ ↦ le_of_lt (ZMod.val_lt _))
        _ = n * p := by simp
    have hout_le : ∀ g : Fin C.numGates, C.outMult g ≤ q :=
      fun g ↦ le_of_lt (ZMod.val_lt _)
    have h1 : (∑ g : Fin C.numGates, ∑ i : Fin n, C.mult i g) ≤ E.numTerms * (n * p) := by
      calc (∑ g : Fin C.numGates, ∑ i : Fin n, C.mult i g)
          ≤ ∑ _g : Fin C.numGates, n * p := Finset.sum_le_sum (fun g _ ↦ hmult_le g)
        _ = E.numTerms * (n * p) := by simp [C]
    have h2 : (∑ g : Fin C.numGates, C.outMult g) ≤ E.numTerms * q := by
      calc (∑ g : Fin C.numGates, C.outMult g)
          ≤ ∑ _g : Fin C.numGates, q := Finset.sum_le_sum (fun g _ ↦ hout_le g)
        _ = E.numTerms * q := by simp [C]
    dsimp only [C] at h1 h2 ⊢
    nlinarith
  · intro hsym π
    rcases hsym π with ⟨σ, hσ⟩
    refine ⟨σ, fun g ↦ ?_⟩
    rcases hσ g with ⟨hc, hconst, hw⟩
    refine ⟨?_, ?_, fun i ↦ ?_⟩
    · simp only [C, hconst]
    · simp only [C, hc]
    · simp only [C, hw i]

end ZpqExpressions

/-! ### Part 2: Symmetric `ℤ_{pq}`-Expressions (`lem:symmetricCircuitsForZpqExpressions`) -/

section IndicatorZpq

/-- The indicator function `t_{q^ν}(x) = 0` if `q^ν ∣ |x|_0`, else `1` (in `ZMod q`). -/
@[expose] public def tIndicator (q ν n : ℕ) (x : Fin n → Bool) : ZMod q :=
  if q ^ ν ∣ zeroWeight x then 0 else 1

/-- Prime-power periodicity + binomial inversion identity: for any prime `q`, any `ν : ℕ`, and any
`N : ℕ`, `[q^ν ∤ N] = ∑_{k=1}^{q^ν - 1} (-1)^{k-1} C(N, k)` in `ZMod q`. -/
private theorem tIndicator_eq_sum_choose {q : ℕ} (hq : q.Prime) (ν N : ℕ) :
    (if q ^ ν ∣ N then (0 : ZMod q) else 1) =
      ∑ k ∈ Finset.Ico 1 (q ^ ν), (-1 : ZMod q) ^ (k - 1) * (Nat.choose N k : ZMod q) := by
  have : Fact q.Prime := ⟨hq⟩
  set M := q ^ ν
  have hMpos : 0 < M := pow_pos hq.pos ν
  set r := N % M
  have hr_lt : r < M := Nat.mod_lt N hMpos
  have hchoose_mod : ∀ k ∈ Finset.Ico 1 M,
      (Nat.choose N k : ZMod q) = (Nat.choose r k : ZMod q) := by
    intro k hk
    have hk_lt : k < q ^ ν := (Finset.mem_Ico.mp hk).2
    rw [ZMod.natCast_eq_natCast_iff]
    have hlog_lt : Nat.log q k < ν := (Nat.log_lt_iff_lt_pow hq.one_lt (by
      have := (Finset.mem_Ico.mp hk).1; omega)).mpr hk_lt
    have hdvd : q ^ (1 + Nat.log q k) ∣ M := pow_dvd_pow q (by omega)
    rcases hdvd with ⟨c, hc⟩
    have hN_eq : N = r + (c * (N / M)) * q ^ (1 + Nat.log q k) := by
      calc N = r + M * (N / M) := (Nat.mod_add_div N M).symm
        _ = r + (q ^ (1 + Nat.log q k) * c) * (N / M) := by rw [hc]
        _ = r + (c * (N / M)) * q ^ (1 + Nat.log q k) := by ring
    rw [hN_eq]
    have hstep : ∀ t : ℕ, Nat.choose (r + t * q ^ (1 + Nat.log q k)) k ≡
        Nat.choose r k [MOD q] := by
      intro t
      induction t with
      | zero => simp [Nat.ModEq]
      | succ t ih =>
        have hadd : r + (t + 1) * q ^ (1 + Nat.log q k) =
            (r + t * q ^ (1 + Nat.log q k)) + q ^ (1 + Nat.log q k) := by ring
        rw [hadd]
        have h1 := choose_add_prime_pow_modEq (e := 1) (x := k) hq (r + t * q ^ (1 + Nat.log q k))
        rw [pow_one] at h1
        exact h1.trans ih
    exact hstep (c * (N / M))
  rw [Finset.sum_congr rfl (fun k hk ↦ by rw [hchoose_mod k hk])]
  by_cases hr0 : r = 0
  · have hdvd : M ∣ N := Nat.dvd_of_mod_eq_zero hr0
    simp only [hdvd, ↓reduceIte, hr0]
    symm
    apply Finset.sum_eq_zero
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
    rw [Nat.choose_eq_zero_of_lt (by omega : 0 < k), Nat.cast_zero, mul_zero]
  · have hndvd : ¬ M ∣ N := fun h ↦ hr0 (Nat.mod_eq_zero_of_dvd h)
    simp only [hndvd, ↓reduceIte]
    have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
    have hsum_sub : (∑ k ∈ Finset.Ico 1 M, (-1 : ZMod q) ^ (k - 1) * (Nat.choose r k : ZMod q)) =
        ∑ k ∈ Finset.Ico 1 (r + 1), (-1 : ZMod q) ^ (k - 1) * (Nat.choose r k : ZMod q) := by
      symm
      apply Finset.sum_subset
      · intro k hk; simp only [Finset.mem_Ico] at hk ⊢; omega
      · intro k hk hnot
        simp only [Finset.mem_Ico] at hk hnot
        have hgt : r < k := by omega
        rw [Nat.choose_eq_zero_of_lt hgt, Nat.cast_zero, mul_zero]
    rw [hsum_sub]
    have hbin : (∑ k ∈ Finset.range (r + 1),
        (-1 : ZMod q) ^ k * (Nat.choose r k : ZMod q)) = 0 := by
      have h := add_pow (-1 : ZMod q) 1 r
      simp only [neg_add_cancel, zero_pow hr0, one_pow, mul_one] at h
      exact h.symm
    have hsplit : Finset.range (r + 1) = insert 0 (Finset.Ico 1 (r + 1)) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hsplit, Finset.sum_insert (by simp)] at hbin
    simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one] at hbin
    have hneg : (∑ k ∈ Finset.Ico 1 (r + 1), (-1 : ZMod q) ^ k * (Nat.choose r k : ZMod q)) =
        - ∑ k ∈ Finset.Ico 1 (r + 1), (-1 : ZMod q) ^ (k - 1) * (Nat.choose r k : ZMod q) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
      have hpow : (-1 : ZMod q) ^ k = -((-1 : ZMod q) ^ (k - 1)) := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
        ring
      rw [hpow]
      ring
    rw [hneg] at hbin
    linear_combination hbin

/-- Express `Nat.choose (zeroWeight x) k` as the sum of indicator monomials over `k`-subsets. -/
private theorem choose_zeroWeight_eq_sum {q n : ℕ} (k : ℕ) (x : Fin n → Bool) :
    (Nat.choose (zeroWeight x) k : ZMod q) =
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        if ∀ i ∈ S, x i = false then (1 : ZMod q) else 0 := by
  let Z : Finset (Fin n) := Finset.univ.filter (fun i ↦ x i = false)
  have hZ : Z.card = zeroWeight x := rfl
  rw [← hZ, ← Finset.card_powersetCard]
  have hfilt : ((Finset.univ : Finset (Fin n)).powersetCard k).filter
      (fun S ↦ ∀ i ∈ S, x i = false) = Z.powersetCard k := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and, Z]
    constructor
    · rintro ⟨hSc, hall⟩
      exact ⟨fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall i hi⟩, hSc⟩
    · rintro ⟨hsub, hSc⟩
      exact ⟨hSc, fun i hi ↦ (Finset.mem_filter.mp (hsub hi)).2⟩
  rw [← hfilt, Finset.card_filter, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro S _
  split_ifs <;> simp

/-- Affine averaging identity over `(S → ZMod p)`: for distinct primes `p ≠ q` and a nonempty
subset `S : Finset (Fin n)` of size `k ≥ 1`,
`∑ β : S → ZMod p, b(∑_{i ∈ S} β_i x_i + 1) = p^k` if `x|_S ≡ 0`, else `(p - 1) * p^{k - 1}`. -/
private theorem sum_zpqBit_affine {p q n : ℕ} [NeZero p] (hp : p.Prime)
    (S : Finset (Fin n)) (x : Fin n → Bool) :
    (∑ β : { i : Fin n // i ∈ S } → ZMod p,
      zpqBit p q ((∑ i : { i : Fin n // i ∈ S }, β i * (if x i.1 then (1 : ZMod p) else 0)) + 1)) =
      if ∀ i ∈ S, x i = false then (p : ZMod q) ^ S.card
      else ((p - 1 : ℕ) : ZMod q) * (p : ZMod q) ^ (S.card - 1) := by
  have : Fact p.Prime := ⟨hp⟩
  split_ifs with hall
  · have hterm : ∀ β : { i : Fin n // i ∈ S } → ZMod p,
        zpqBit p q ((∑ i : { i : Fin n // i ∈ S }, β i * (if x i.1 then (1 : ZMod p) else 0)) + 1) =
          1 := by
      intro β
      have hzero : (∑ i : { i : Fin n // i ∈ S }, β i * (if x i.1 then (1 : ZMod p) else 0)) =
        0 := by
        apply Finset.sum_eq_zero
        intro i _
        simp [hall i.1 i.2]
      rw [hzero, zero_add]
      simp [zpqBit]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card,
      Fintype.card_coe, nsmul_eq_mul, mul_one, Nat.cast_pow]
  · push Not at hall
    rcases hall with ⟨i₀, hi₀S, hxi₀⟩
    have hxi₀_true : x i₀ = true := Bool.eq_true_of_not_eq_false hxi₀
    let i₀' : { i : Fin n // i ∈ S } := ⟨i₀, hi₀S⟩
    let R := { j : { i : Fin n // i ∈ S } // j ≠ i₀' }
    let e : ({ i : Fin n // i ∈ S } → ZMod p) ≃ ZMod p × (R → ZMod p) :=
      { toFun := fun β ↦ (β i₀', fun j ↦ β j.1)
        invFun := fun ⟨v, β'⟩ j ↦ if hj : j = i₀' then v else β' ⟨j, hj⟩
        left_inv := fun β ↦ by funext j; by_cases hj : j = i₀' <;> simp [hj]
        right_inv := fun ⟨v, β'⟩ ↦ by
          apply Prod.ext
          · simp
          · funext ⟨j, hj⟩; simp [hj] }
    rw [Fintype.sum_equiv e
      (fun β ↦ zpqBit p q ((∑ i : { i : Fin n // i ∈ S },
        β i * (if x i.1 then (1 : ZMod p) else 0)) + 1))
      (fun p' ↦ zpqBit p q ((∑ i : { i : Fin n // i ∈ S },
        e.symm p' i * (if x i.1 then (1 : ZMod p) else 0)) + 1))
      (fun β ↦ by simp only [e.symm_apply_apply])]
    rw [Fintype.sum_prod_type_right]
    have hinner : ∀ β' : R → ZMod p,
        (∑ v : ZMod p, zpqBit p q ((∑ i : { i : Fin n // i ∈ S },
          e.symm (v, β') i * (if x i.1 then (1 : ZMod p) else 0)) + 1)) =
          ((p - 1 : ℕ) : ZMod q) := by
      intro β'
      let c : ZMod p :=
        (∑ j : R, β' j * (if x j.1.1 then (1 : ZMod p) else 0)) + 1
      have harg : ∀ v : ZMod p,
          (∑ i : { i : Fin n // i ∈ S },
            e.symm (v, β') i * (if x i.1 then (1 : ZMod p) else 0)) + 1 = v + c := by
        intro v
        have hsplit : (∑ i : { i : Fin n // i ∈ S },
            e.symm (v, β') i * (if x i.1 then (1 : ZMod p) else 0)) =
            e.symm (v, β') i₀' * (if x i₀'.1 then (1 : ZMod p) else 0) +
              ∑ j : R, β' j * (if x j.1.1 then (1 : ZMod p) else 0) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀')]
          congr 1
          refine Finset.sum_bij (fun j _ ↦ ⟨j, (Finset.mem_erase.mp ‹_›).1⟩) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro a _ b _ h; exact congrArg Subtype.val h
          · intro ⟨j, hj⟩ _; exact ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩, rfl⟩
          · intro j hj
            have hne : j ≠ i₀' := (Finset.mem_erase.mp hj).1
            simp [e, hne]
        rw [hsplit]
        have he0 : e.symm (v, β') i₀' = v := by simp [e]
        rw [he0]
        simp [i₀', hxi₀_true, c, add_assoc]
      simp_rw [harg]
      have hbad : (∑ v : ZMod p, zpqBit p q (v + c)) =
          ((Finset.univ.erase (-c)).card : ZMod q) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (-c))]
        have h0 : zpqBit p q (-c + c) = 0 := by simp [zpqBit]
        rw [h0, zero_add]
        have hone : ∀ v ∈ Finset.univ.erase (-c), zpqBit p q (v + c) = 1 := by
          intro v hv
          have hne : v ≠ -c := (Finset.mem_erase.mp hv).1
          have hnz : v + c ≠ 0 := fun h ↦ hne (eq_neg_of_add_eq_zero_left h)
          simp [zpqBit, hnz]
        rw [Finset.sum_congr rfl hone, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [hbad, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, nsmul_eq_mul]
    have hRcard : Fintype.card R = S.card - 1 := by
      have h1 : Fintype.card R = (Finset.univ.erase i₀').card := by
        rw [Fintype.card_subtype]
        congr 1; ext j; simp [Finset.mem_erase]
      rw [h1, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_coe]
    rw [hRcard, Nat.cast_pow, mul_comm]

/-- `lem:symmetricCircuitsForZpqExpressions` (`arxiv_version.tex:1007`): for distinct primes
`p ≠ q`, `ν : ℕ`, and `n : ℕ`, `t_{q^ν}(x)` is expressible as a `Sym_n`-symmetric
`ℤ_{pq}`-expression with at most `1 + ∑_{k ∈ Ico 1 (q^ν)} C(n, k) * p^k` terms; hence for any
`m > 0` divisible by `p` and `q`, it is realised by a depth-2 `Sym_n`-symmetric `MOD_m`-circuit of
output type `q` with explicit size bound. -/
theorem symmetricCircuitsForZpqExpressions {p q m : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hpm : p ∣ m) (hm : 0 < m) (ν n : ℕ) :
    ∃ E : ZpqExpr p q n,
      E.IsSymmetric ∧
      (∀ x : Fin n → Bool, E.eval x = tIndicator q ν n x) ∧
      E.numTerms = 1 + ∑ k ∈ Finset.Ico 1 (q ^ ν), Nat.choose n k * p ^ k ∧
      ∃ C : ModCircuitOfOutputType m q n,
        C.IsSymmetric ∧
        (∀ x : Fin n → Bool, C.eval x = tIndicator q ν n x) ∧
        (∀ g : Fin C.numGates, C.outMult g < q) ∧
        C.numGates = E.numTerms ∧
        C.size ≤ n + E.numTerms * (1 + n * p + q) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  have hp_ne_zero_q : (p : ZMod q) ≠ 0 := by
    intro h
    have hdvd : q ∣ p := (ZMod.natCast_eq_zero_iff p q).mp h
    exact hpq ((Nat.prime_dvd_prime_iff_eq hq hp).mp hdvd).symm
  -- Index non-constant terms by `(k, S, β)` with `k ∈ Ico 1 (q^ν)`, `S ∈ powersetCard k univ`,
  -- `β : S → ZMod p`, plus 1 constant term (`Unit`).
  let Idx := Unit ⊕ (Σ k : { k : ℕ // k ∈ Finset.Ico 1 (q ^ ν) },
    Σ S : { S : Finset (Fin n) // S ∈ (Finset.univ : Finset (Fin n)).powersetCard k.1 },
      ({ i : Fin n // i ∈ S.1 } → ZMod p))
  have hcard_Idx : Fintype.card Idx = 1 + ∑ k ∈ Finset.Ico 1 (q ^ ν), Nat.choose n k * p ^ k := by
    rw [Fintype.card_sum, Fintype.card_unit, Fintype.card_sigma]
    congr 1
    rw [← Finset.sum_attach (Finset.Ico 1 (q ^ ν))]
    refine Finset.sum_congr rfl (fun k _ ↦ ?_)
    rw [Fintype.card_sigma]
    have hinner : ∀ S : { S : Finset (Fin n) // S ∈ Finset.univ.powersetCard k.1 },
        Fintype.card ({ i : Fin n // i ∈ S.1 } → ZMod p) = p ^ k.1 := by
      intro S
      have hSc : S.1.card = k.1 := (Finset.mem_powersetCard.mp S.2).2
      rw [Fintype.card_fun, ZMod.card, Fintype.card_coe, hSc]
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_coe, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  let eIdx : Idx ≃ Fin (1 + ∑ k ∈ Finset.Ico 1 (q ^ ν), Nat.choose n k * p ^ k) :=
    Fintype.equivFinOfCardEq hcard_Idx
  let constCoeff : ZMod q :=
    - ∑ k ∈ Finset.Ico 1 (q ^ ν),
        (-1 : ZMod q) ^ (k - 1) * (Nat.choose n k : ZMod q) * ((p - 1 : ℕ) : ZMod q)
  let coeffRaw : Idx → ZMod q
    | Sum.inl () => constCoeff
    | Sum.inr ⟨k, _, _⟩ => (-1 : ZMod q) ^ (k.1 - 1) * ((p : ZMod q) ^ (k.1 - 1))⁻¹
  let weightsRaw : Idx → Fin n → ZMod p
    | Sum.inl () => fun _ ↦ 0
    | Sum.inr ⟨_, S, β⟩ => fun i ↦ if hi : i ∈ S.1 then β ⟨i, hi⟩ else 0
  let E : ZpqExpr p q n :=
    { numTerms := 1 + ∑ k ∈ Finset.Ico 1 (q ^ ν), Nat.choose n k * p ^ k
      coeff := fun t ↦ coeffRaw (eIdx.symm t)
      weights := fun t ↦ weightsRaw (eIdx.symm t)
      const := fun _ ↦ 1 }
  have hEsym : E.IsSymmetric := by
    have hfun_heq : ∀ {S₁ S₂ : Finset (Fin n)} (hS : S₁ = S₂)
        (f₁ : { i : Fin n // i ∈ S₁ } → ZMod p) (f₂ : { i : Fin n // i ∈ S₂ } → ZMod p),
        (∀ (x : Fin n) (h₁ : x ∈ S₁) (h₂ : x ∈ S₂), f₁ ⟨x, h₁⟩ = f₂ ⟨x, h₂⟩) → HEq f₁ f₂ := by
      rintro S₁ _ rfl f₁ f₂ h
      exact heq_of_eq (funext fun ⟨x, hx⟩ ↦ h x hx hx)
    intro π
    let toF : Idx → Idx := fun u ↦ match u with
      | Sum.inl () => Sum.inl ()
      | Sum.inr ⟨k, S, β⟩ => Sum.inr ⟨k,
          ⟨S.1.image π, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
            rw [Finset.card_image_of_injective _ π.injective,
              (Finset.mem_powersetCard.mp S.2).2]⟩⟩,
          fun ⟨y, hy⟩ ↦ β ⟨π⁻¹ y, by
            rcases Finset.mem_image.mp hy with ⟨a, ha, rfl⟩
            simpa using ha⟩⟩
    let invF : Idx → Idx := fun u ↦ match u with
      | Sum.inl () => Sum.inl ()
      | Sum.inr ⟨k, S, β⟩ => Sum.inr ⟨k,
          ⟨S.1.image (π⁻¹ : Equiv.Perm (Fin n)),
            Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
              rw [Finset.card_image_of_injective _ (π⁻¹ : Equiv.Perm (Fin n)).injective,
                (Finset.mem_powersetCard.mp S.2).2]⟩⟩,
          fun ⟨y, hy⟩ ↦ β ⟨π y, by
            rcases Finset.mem_image.mp hy with ⟨a, ha, rfl⟩
            simpa using ha⟩⟩
    let σRaw : Equiv.Perm Idx :=
      { toFun := toF
        invFun := invF
        left_inv := fun u ↦ by
          rcases u with ⟨⟩ | ⟨k, ⟨S, hS⟩, β⟩
          · rfl
          · have hSeq : (S.image π).image (π⁻¹ : Equiv.Perm (Fin n)) = S := by
              ext a; simp only [Finset.mem_image]
              constructor
              · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩; simpa using hb
              · intro ha; exact ⟨π a, ⟨a, ha, rfl⟩, by simp⟩
            dsimp only [toF, invF]
            refine congrArg Sum.inr (Sigma.ext rfl (heq_of_eq ?_))
            refine Sigma.ext (Subtype.ext hSeq) (hfun_heq hSeq _ _ fun x _ _ ↦ ?_)
            simp
        right_inv := fun u ↦ by
          rcases u with ⟨⟩ | ⟨k, ⟨S, hS⟩, β⟩
          · rfl
          · have hSeq : (S.image (π⁻¹ : Equiv.Perm (Fin n))).image π = S := by
              ext a; simp only [Finset.mem_image]
              constructor
              · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩; simpa using hb
              · intro ha; exact ⟨π⁻¹ a, ⟨a, ha, rfl⟩, by simp⟩
            dsimp only [toF, invF]
            refine congrArg Sum.inr (Sigma.ext rfl (heq_of_eq ?_))
            refine Sigma.ext (Subtype.ext hSeq) (hfun_heq hSeq _ _ fun x _ _ ↦ ?_)
            simp }
    let σ : Equiv.Perm (Fin E.numTerms) := eIdx.permCongr σRaw
    refine ⟨σ, fun t ↦ ?_⟩
    have hsym_eq : eIdx.symm (σ t) = σRaw (eIdx.symm t) := by
      simp [σ, Equiv.permCongr_apply]
    refine ⟨?_, rfl, fun i ↦ ?_⟩
    · change coeffRaw (eIdx.symm (σ t)) = coeffRaw (eIdx.symm t)
      rw [hsym_eq]
      rcases eIdx.symm t with ⟨⟩ | ⟨k, S, β⟩ <;> rfl
    · change weightsRaw (eIdx.symm (σ t)) (π i) = weightsRaw (eIdx.symm t) i
      rw [hsym_eq]
      rcases eIdx.symm t with ⟨⟩ | ⟨k, S, β⟩
      · rfl
      · change weightsRaw (toF (Sum.inr ⟨k, S, β⟩)) (π i) =
          weightsRaw (Sum.inr ⟨k, S, β⟩) i
        dsimp only [toF, weightsRaw]
        by_cases hi : i ∈ S.1
        · have hπi : π i ∈ S.1.image π := Finset.mem_image_of_mem π hi
          simp only [hπi, hi, ↓reduceDIte]
          congr 1; apply Subtype.ext; simp
        · have hπi : π i ∉ S.1.image π := fun h ↦ by
            rcases Finset.mem_image.mp h with ⟨a, ha, heq⟩
            exact hi (π.injective heq ▸ ha)
          simp only [hπi, hi, ↓reduceDIte]
  have hEeval : ∀ x : Fin n → Bool, E.eval x = tIndicator q ν n x := by
    intro x
    unfold ZpqExpr.eval
    dsimp only [E]
    rw [Fintype.sum_equiv eIdx.symm
      (fun t ↦ coeffRaw (eIdx.symm t) * zpqBit p q
        ((∑ i : Fin n, weightsRaw (eIdx.symm t) i * (if x i then (1 : ZMod p) else 0)) + 1))
      (fun u ↦ coeffRaw u * zpqBit p q
        ((∑ i : Fin n, weightsRaw u i * (if x i then (1 : ZMod p) else 0)) + 1))
      (fun _ ↦ rfl)]
    rw [Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_sigma]
    have hunit : coeffRaw (Sum.inl ()) * zpqBit p q
        ((∑ i : Fin n, weightsRaw (Sum.inl ()) i * (if x i then (1 : ZMod p) else 0)) + 1) =
        constCoeff := by
      simp [coeffRaw, weightsRaw, zpqBit]
    rw [hunit]
    have hsigma : (∑ k : { k : ℕ // k ∈ Finset.Ico 1 (q ^ ν) },
        ∑ p' : Σ S : { S : Finset (Fin n) // S ∈ Finset.univ.powersetCard k.1 },
            ({ i : Fin n // i ∈ S.1 } → ZMod p),
          coeffRaw (Sum.inr ⟨k, p'⟩) * zpqBit p q
            ((∑ i : Fin n, weightsRaw (Sum.inr ⟨k, p'⟩) i * (if x i then (1 : ZMod p) else 0)) +
              1)) =
        ∑ k ∈ Finset.Ico 1 (q ^ ν),
          (-1 : ZMod q) ^ (k - 1) *
            ((Nat.choose (zeroWeight x) k : ZMod q) +
              (Nat.choose n k : ZMod q) * ((p - 1 : ℕ) : ZMod q)) := by
      rw [← Finset.sum_attach (Finset.Ico 1 (q ^ ν))]
      apply Finset.sum_congr rfl
      intro k _
      rw [Fintype.sum_sigma]
      have hterm_S : ∀ S : { S : Finset (Fin n) // S ∈ Finset.univ.powersetCard k.1 },
          (∑ β : { i : Fin n // i ∈ S.1 } → ZMod p,
            coeffRaw (Sum.inr ⟨k, S, β⟩) * zpqBit p q
              ((∑ i : Fin n, weightsRaw (Sum.inr ⟨k, S, β⟩) i *
                (if x i then (1 : ZMod p) else 0)) + 1)) =
          (-1 : ZMod q) ^ (k.1 - 1) *
            ((if ∀ i ∈ S.1, x i = false then (1 : ZMod q) else 0) +
              ((p - 1 : ℕ) : ZMod q)) := by
        intro S
        have hSc : S.1.card = k.1 := (Finset.mem_powersetCard.mp S.2).2
        have hk1 : 1 ≤ k.1 := (Finset.mem_Ico.mp k.2).1
        rw [← Finset.mul_sum]
        have hsum_eq : (∑ β : { i : Fin n // i ∈ S.1 } → ZMod p,
            zpqBit p q ((∑ i : Fin n, weightsRaw (Sum.inr ⟨k, S, β⟩) i *
              (if x i then (1 : ZMod p) else 0)) + 1)) =
            ∑ β : { i : Fin n // i ∈ S.1 } → ZMod p,
              zpqBit p q ((∑ i : { i : Fin n // i ∈ S.1 },
                β i * (if x i.1 then (1 : ZMod p) else 0)) + 1) := by
          apply Finset.sum_congr rfl
          intro β _
          congr 2
          have hfilter : (∑ i : Fin n,
              (if hi : i ∈ S.1 then β ⟨i, hi⟩ else 0) * (if x i then (1 : ZMod p) else 0)) =
              ∑ i ∈ S.1, (if hi : i ∈ S.1 then β ⟨i, hi⟩ else 0) *
                (if x i then (1 : ZMod p) else 0) := by
            symm
            apply Finset.sum_subset (Finset.subset_univ _)
            intro i _ hi
            simp [hi]
          dsimp only [weightsRaw]
          rw [hfilter, ← Finset.sum_attach S.1]
          apply Finset.sum_congr rfl
          intro i _
          simp [i.2]
        rw [hsum_eq, sum_zpqBit_affine hp S.1 x, hSc]
        have hpow_ne : (p : ZMod q) ^ (k.1 - 1) ≠ 0 := pow_ne_zero _ hp_ne_zero_q
        rw [mul_assoc]
        congr 1
        split_ifs with hall
        · have hpk : (p : ZMod q) ^ k.1 = (p : ZMod q) ^ (k.1 - 1) * (p : ZMod q) := by
            conv_lhs => rw [show k.1 = (k.1 - 1) + 1 by omega, pow_succ]
          rw [hpk, inv_mul_cancel_left₀ hpow_ne]
          have hp1 : (1 : ZMod q) + ((p - 1 : ℕ) : ZMod q) = (p : ZMod q) := by
            rw [← Nat.cast_one, ← Nat.cast_add, Nat.add_sub_of_le hp.one_le]
          exact hp1.symm
        · rw [mul_comm (((p - 1 : ℕ) : ZMod q)), inv_mul_cancel_left₀ hpow_ne, zero_add]
      simp_rw [hterm_S, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_add_distrib, choose_zeroWeight_eq_sum]
      congr 1
      · rw [← Finset.sum_attach ((Finset.univ : Finset (Fin n)).powersetCard k.1)]
        rfl
      · rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, Finset.card_powersetCard,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hsigma]
    have hcombine : constCoeff + ∑ k ∈ Finset.Ico 1 (q ^ ν),
        (-1 : ZMod q) ^ (k - 1) *
          ((Nat.choose (zeroWeight x) k : ZMod q) +
            (Nat.choose n k : ZMod q) * ((p - 1 : ℕ) : ZMod q)) =
        ∑ k ∈ Finset.Ico 1 (q ^ ν),
          (-1 : ZMod q) ^ (k - 1) * (Nat.choose (zeroWeight x) k : ZMod q) := by
      have hdist : (∑ k ∈ Finset.Ico 1 (q ^ ν),
          (-1 : ZMod q) ^ (k - 1) *
            ((Nat.choose (zeroWeight x) k : ZMod q) +
              (Nat.choose n k : ZMod q) * ((p - 1 : ℕ) : ZMod q))) =
          (∑ k ∈ Finset.Ico 1 (q ^ ν),
            (-1 : ZMod q) ^ (k - 1) * (Nat.choose (zeroWeight x) k : ZMod q)) +
          ∑ k ∈ Finset.Ico 1 (q ^ ν),
            (-1 : ZMod q) ^ (k - 1) * (Nat.choose n k : ZMod q) * ((p - 1 : ℕ) : ZMod q) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro k _; ring
      rw [hdist]
      dsimp only [constCoeff]
      ring
    rw [hcombine, ← tIndicator_eq_sum_choose hq ν (zeroWeight x)]
    rfl
  rcases fromExpressionsToCircuits hp hq hpm hm E with ⟨C, hCgates, hCeval, hCout, hCsize, hCsym⟩
  exact ⟨E, hEsym, hEeval, rfl, C, hCsym hEsym, fun x ↦ (hCeval x).trans (hEeval x),
    hCout, hCgates, hCsize⟩

end IndicatorZpq

/-! ### Part 3: Theorem `thm:upperbound1` (Depth-2 `Sym_n`-Symmetric Upper Bound) -/

section UpperBound1

private theorem finset_prod_dvd_of_pairwise_coprime {ι : Type*} {s : Finset ι} {f : ι → ℕ} {b : ℕ}
    (hcop : (s : Set ι).Pairwise (fun i j ↦ Nat.Coprime (f i) (f j)))
    (hdvd : ∀ i ∈ s, f i ∣ b) :
    (∏ i ∈ s, f i) ∣ b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hcop_s : (s : Set ι).Pairwise (fun i j ↦ Nat.Coprime (f i) (f j)) :=
      hcop.mono (by simp)
    have hcop_a : Nat.Coprime (f a) (∏ i ∈ s, f i) := by
      have haux : ∀ t : Finset ι, (∀ i ∈ t, Nat.Coprime (f a) (f i)) →
          Nat.Coprime (f a) (∏ i ∈ t, f i) := by
        intro t
        induction t using Finset.induction_on with
        | empty => intro _; simp
        | insert b t hb iht =>
          intro h
          rw [Finset.prod_insert hb]
          exact (h b (Finset.mem_insert_self b t)).mul_right
            (iht (fun i hi ↦ h i (Finset.mem_insert_of_mem hi)))
      exact haux s fun i hi ↦
        hcop (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hi) (fun h ↦ ha (h ▸ hi))
    exact hcop_a.mul_dvd_of_dvd_of_dvd (hdvd a (Finset.mem_insert_self a s))
      (ih hcop_s (fun i hi ↦ hdvd i (Finset.mem_insert_of_mem hi)))

/-- Key CRT divisibility lemma (holds for ALL positive integers `m`, even non-squarefree!):
`m ∣ ∑ q ∈ m.primeFactors, (m / q) * S q ↔ ∀ q ∈ m.primeFactors, q ∣ S q`. -/
private theorem dvd_sum_div_mul_iff {m : ℕ} (hm : 0 < m) (S : ℕ → ℕ) :
    m ∣ (∑ q ∈ m.primeFactors, (m / q) * S q) ↔ ∀ q ∈ m.primeFactors, q ∣ S q := by
  have hprod_eq : ∏ p ∈ m.primeFactors, p ^ m.factorization p = m :=
    Nat.prod_factorization_pow_eq_self hm.ne'
  have hcop : (m.primeFactors : Set ℕ).Pairwise (fun p q ↦ Nat.Coprime (p ^ m.factorization p)
      (q ^ m.factorization q)) := by
    intro p hp q hq hpq
    exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq)).mpr hpq).pow _ _
  have hm_iff : ∀ N : ℕ, m ∣ N ↔ ∀ p ∈ m.primeFactors, p ^ m.factorization p ∣ N := by
    intro N
    conv_lhs => rw [← hprod_eq]
    exact ⟨fun h p hp ↦ dvd_trans (Finset.dvd_prod_of_mem (fun p ↦ p ^ m.factorization p) hp) h,
      fun h ↦ finset_prod_dvd_of_pairwise_coprime hcop h⟩
  rw [hm_iff]
  apply forall₂_congr
  intro p hp
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have he_pos : 1 ≤ m.factorization p := Nat.pos_of_ne_zero
    (Finsupp.mem_support_iff.mp (Nat.support_factorization m ▸ hp))
  have hpe_dvd_m : p ^ m.factorization p ∣ m := Nat.ordProj_dvd m p
  have hother : ∀ q ∈ m.primeFactors, q ≠ p → p ^ m.factorization p ∣ (m / q) * S q := by
    intro q hq hqp
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hq_dvd : q ∣ m := Nat.dvd_of_mem_primeFactors hq
    have hcop_pq : Nat.Coprime (p ^ m.factorization p) q :=
      ((Nat.coprime_primes hp_prime hq_prime).mpr hqp.symm).pow_left _
    have hdvd_div : p ^ m.factorization p ∣ m / q := by
      have hmul : p ^ m.factorization p ∣ q * (m / q) := by
        rw [Nat.mul_div_cancel' hq_dvd]; exact hpe_dvd_m
      exact hcop_pq.dvd_of_dvd_mul_left hmul
    exact dvd_mul_of_dvd_left hdvd_div _
  rw [← Finset.add_sum_erase _ _ hp]
  have hsum_dvd : p ^ m.factorization p ∣ ∑ q ∈ m.primeFactors.erase p, (m / q) * S q :=
    Finset.dvd_sum (fun q hq ↦ hother q (Finset.mem_of_mem_erase hq) (Finset.ne_of_mem_erase hq))
  rw [Nat.dvd_add_left hsum_dvd]
  -- Reduce `p^e ∣ (m / p) * S p` to `p ∣ S p`.
  set e := m.factorization p
  set u := m / p ^ e
  have hm_split : m = p ^ e * u := (Nat.mul_div_cancel' hpe_dvd_m).symm
  have hp_ndvd_u : ¬ p ∣ u := Nat.not_dvd_ordCompl hp_prime hm.ne'
  have hcop_pu : Nat.Coprime p u := (hp_prime.coprime_iff_not_dvd).mpr hp_ndvd_u
  have hdiv_p : m / p = p ^ (e - 1) * u := by
    have hp_e : p ^ e = p * p ^ (e - 1) := by
      conv_lhs => rw [show e = (e - 1) + 1 by omega, pow_succ']
    have h1 : m = p * (p ^ (e - 1) * u) := by rw [hm_split, hp_e]; ring
    rw [h1, Nat.mul_div_cancel_left _ hp_prime.pos]
  rw [hdiv_p]
  have hpe_eq : p ^ e = p ^ (e - 1) * p := by
    conv_lhs => rw [show e = (e - 1) + 1 by omega, pow_succ]
  rw [hpe_eq, mul_assoc, Nat.mul_dvd_mul_iff_left (pow_pos hp_prime.pos _)]
  constructor
  · intro hdvd; exact hcop_pu.dvd_of_dvd_mul_left hdvd
  · intro hdvd; exact dvd_mul_of_dvd_right hdvd u

/-- Explicit `Sym_n`-symmetric depth-2 `MOD_m`-circuit computing `AND_n` with explicit numeric
size bound (`thm:upperbound1`, [Idziak–Kawałek–Krzaczkowski, Prop. 3.1]). -/
theorem upperbound1_explicit {m : ℕ} (hm : 0 < m) (hr : 2 ≤ m.primeFactors.card) (n : ℕ) :
    ∃ C : ModCircuit m n,
      C.IsSymmetric ⊤ ∧
      C.Computes (andFun n) ∧
      C.depth ≤ 2 ∧
      (∀ g : C.Gate, C.gateDepth g ≤ 2) ∧
      (∃ rGate : Fin C.numInternal, C.root = Sum.inr rGate) ∧
      C.size ≤ n + 1 + m.primeFactors.card *
        ((1 + (m * (n + 1)) ^ (m * Nat.floor ((n : ℝ) ^ ((1 : ℝ) / (m.primeFactors.card : ℝ))) +
          m)) *
          (1 + n * m + m) +
         (1 + (m * (n + 1)) ^ (m * Nat.floor ((n : ℝ) ^ ((1 : ℝ) / (m.primeFactors.card : ℝ))) +
           m)) *
          (m * m)) := by
  classical
  set r := m.primeFactors.card
  -- For each `q ∈ m.primeFactors`, pick another prime `pOf q ∈ m.primeFactors` with `pOf q ≠ q`.
  have hex_other : ∀ q : { q : ℕ // q ∈ m.primeFactors },
      ∃ p ∈ m.primeFactors, p ≠ q.1 := by
    intro q
    have hlt : 1 < m.primeFactors.card := by omega
    rcases Finset.exists_mem_ne hlt q.1 with ⟨p, hp, hpq⟩
    exact ⟨p, hp, hpq⟩
  -- For each `q ∈ m.primeFactors`, pick `ν q` with `n^(1/r) < q^(ν q) ≤ q * (⌊n^(1/r)⌋ + 1)`.
  set B : ℕ := Nat.floor ((n : ℝ) ^ ((1 : ℝ) / (r : ℝ)))
  let ν : { q : ℕ // q ∈ m.primeFactors } → ℕ := fun q ↦ Nat.log q.1 (B + 1) + 1
  have hq_pow_gt : ∀ q : { q : ℕ // q ∈ m.primeFactors },
      ((n : ℝ) ^ ((1 : ℝ) / (r : ℝ))) < (q.1 ^ ν q : ℕ) := by
    intro q
    have hq_prime : q.1.Prime := Nat.prime_of_mem_primeFactors q.2
    have hlt_nat : B + 1 < q.1 ^ ν q := Nat.lt_pow_succ_log_self hq_prime.one_lt (B + 1)
    have hle_B : (n : ℝ) ^ ((1 : ℝ) / (r : ℝ)) < (B + 1 : ℕ) := by
      push_cast
      exact Nat.lt_floor_add_one _
    exact lt_trans hle_B (by exact_mod_cast hlt_nat)
  have hq_pow_le : ∀ q : { q : ℕ // q ∈ m.primeFactors }, q.1 ^ ν q ≤ m * B + m := by
    intro q
    have hq_prime : q.1.Prime := Nat.prime_of_mem_primeFactors q.2
    have hq_le_m : q.1 ≤ m := Nat.le_of_dvd hm (Nat.dvd_of_mem_primeFactors q.2)
    have hlog_le : q.1 ^ Nat.log q.1 (B + 1) ≤ B + 1 :=
      Nat.pow_log_le_self q.1 (Nat.succ_ne_zero B)
    calc q.1 ^ ν q = q.1 ^ Nat.log q.1 (B + 1) * q.1 := by simp [ν, pow_succ]
      _ ≤ (B + 1) * m := Nat.mul_le_mul hlog_le hq_le_m
      _ = m * B + m := by ring
  -- Construct `C_q : ModCircuitOfOutputType m q.1 n` for each `q ∈ m.primeFactors`.
  have hCq : ∀ q : { q : ℕ // q ∈ m.primeFactors },
      ∃ Cq : ModCircuitOfOutputType m q.1 n,
        Cq.IsSymmetric ∧
        (∀ x : Fin n → Bool, Cq.eval x = tIndicator q.1 (ν q) n x) ∧
        (∀ g : Fin Cq.numGates, Cq.outMult g < q.1) ∧
        Cq.numGates = 1 +
          ∑ k ∈ Finset.Ico 1 (q.1 ^ ν q), Nat.choose n k * (hex_other q).choose ^ k ∧
        Cq.size ≤ n + Cq.numGates * (1 + n * (hex_other q).choose + q.1) := by
    intro q
    set p := (hex_other q).choose
    have hp_mem : p ∈ m.primeFactors := (hex_other q).choose_spec.1
    have hpq : p ≠ q.1 := (hex_other q).choose_spec.2
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hq' : q.1.Prime := Nat.prime_of_mem_primeFactors q.2
    rcases symmetricCircuitsForZpqExpressions hp hq' hpq (Nat.dvd_of_mem_primeFactors hp_mem) hm
      (ν q) n with ⟨E, _, _, hEnum, Cq, hCqsym, hCqeval, hCqout, hCqg, hCqsz⟩
    exact ⟨Cq, hCqsym, hCqeval, hCqout, by rw [hCqg, hEnum], by rwa [← hCqg] at hCqsz⟩
  let Cq : (q : { q : ℕ // q ∈ m.primeFactors }) → ModCircuitOfOutputType m q.1 n :=
    fun q ↦ (hCq q).choose
  have hCq_sym : ∀ q, (Cq q).IsSymmetric := fun q ↦ (hCq q).choose_spec.1
  have hCq_eval : ∀ q x, (Cq q).eval x = tIndicator q.1 (ν q) n x := fun q ↦ (hCq q).choose_spec.2.1
  have hCq_out : ∀ q g, (Cq q).outMult g < q.1 := fun q ↦ (hCq q).choose_spec.2.2.1
  have hCq_gates : ∀ q, (Cq q).numGates =
      1 + ∑ k ∈ Finset.Ico 1 (q.1 ^ ν q), Nat.choose n k * (hex_other q).choose ^ k :=
    fun q ↦ (hCq q).choose_spec.2.2.2.1
  have hCq_size : ∀ q, (Cq q).size ≤ n + (Cq q).numGates * (1 + n * (hex_other q).choose + q.1) :=
    fun q ↦ (hCq q).choose_spec.2.2.2.2
  -- Combine all `Cq q` under one root gate `MOD_m^{{0}}`!
  let IntIdx := Unit ⊕ (Σ q : { q : ℕ // q ∈ m.primeFactors }, Fin (Cq q).numGates)
  let N : ℕ := Fintype.card IntIdx
  let eInt : IntIdx ≃ Fin N := Fintype.equivFin IntIdx
  let rGate : Fin N := eInt (Sum.inl ())
  let acceptRaw : IntIdx → Finset (ZMod m)
    | Sum.inl () => {0}
    | Sum.inr ⟨q, g⟩ => (Cq q).accept g
  let multRaw : (Fin n ⊕ IntIdx) → IntIdx → ℕ
    | Sum.inl i, Sum.inr ⟨q, g⟩ => (Cq q).mult i g
    | Sum.inr (Sum.inr ⟨q, g⟩), Sum.inl () => (m / q.1) * (Cq q).outMult g
    | _, _ => 0
  let C : ModCircuit m n :=
    { numInternal := N
      root := Sum.inr rGate
      accept := fun j ↦ acceptRaw (eInt.symm j)
      mult := fun u j ↦
        multRaw (match u with | Sum.inl i => Sum.inl i | Sum.inr j' => Sum.inr (eInt.symm j'))
          (eInt.symm j)
      acyclic := by
        let rk : Fin n ⊕ Fin N → ℕ
          | Sum.inl _ => 0
          | Sum.inr j => match eInt.symm j with | Sum.inl () => 2 | Sum.inr _ => 1
        refine Subrelation.wf ?_ (InvImage.wf rk wellFounded_lt)
        intro u v h
        cases v with
        | inl _ => exact False.elim h
        | inr j =>
          change rk u < rk (Sum.inr j)
          cases u with
          | inl i =>
            change 0 < (match eInt.symm j with | Sum.inl () => 2 | Sum.inr _ => 1)
            rcases eInt.symm j with ⟨⟩ | _ <;> simp
          | inr j' =>
            change (match eInt.symm j' with | Sum.inl () => 2 | Sum.inr _ => 1) <
              (match eInt.symm j with | Sum.inl () => 2 | Sum.inr _ => 1)
            have h' : 0 < multRaw (Sum.inr (eInt.symm j')) (eInt.symm j) := h
            rcases hj : eInt.symm j with ⟨⟩ | ⟨q, g⟩ <;> rcases hj' : eInt.symm j' with ⟨⟩ | ⟨q',
              g'⟩
            · rw [hj, hj'] at h'; simp [multRaw] at h'
            · simp
            · rw [hj, hj'] at h'; simp [multRaw] at h'
            · rw [hj, hj'] at h'; simp [multRaw] at h' }
  -- Helper: evaluate layer-1 gates of `C`.
  have heval_l1 : ∀ (x : Fin n → Bool) (q : { q : ℕ // q ∈ m.primeFactors })
      (g : Fin (Cq q).numGates),
      C.evalGate x (Sum.inr (eInt (Sum.inr ⟨q, g⟩))) = (Cq q).evalGate g x := by
    intro x q g
    rw [C.evalGate_inr]
    have hacc : C.accept (eInt (Sum.inr ⟨q, g⟩)) = (Cq q).accept g := by
      simp [C, acceptRaw]
    rw [hacc]
    unfold ModCircuitOfOutputType.evalGate
    congr 2
    rw [Fintype.sum_sum_type]
    have hinr0 : (∑ j' : Fin C.numInternal,
        C.mult (Sum.inr j') (eInt (Sum.inr ⟨q, g⟩)) * (C.evalGate x (Sum.inr j')).toNat) = 0 := by
      apply Finset.sum_eq_zero
      intro j' _
      simp [C, multRaw]
    rw [hinr0, add_zero]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [C.evalGate_inl]
    simp [C, multRaw]
  -- Helper: depth of every gate in `C` is `≤ 2`.
  have hdepth_l1 : ∀ (q : { q : ℕ // q ∈ m.primeFactors }) (g : Fin (Cq q).numGates),
      C.gateDepth (Sum.inr (eInt (Sum.inr ⟨q, g⟩))) ≤ 1 := by
    intro q g
    rw [C.gateDepth_inr]
    apply Finset.sup_le
    intro u _
    cases u with
    | inl i =>
      rw [C.gateDepth_inl]
      split_ifs <;> omega
    | inr j' =>
      have hz : C.mult (Sum.inr j') (eInt (Sum.inr ⟨q, g⟩)) = 0 := by simp [C, multRaw]
      simp [hz]
  have hdepth_all : ∀ u : C.Gate, C.gateDepth u ≤ 2 := by
    intro u
    cases u with
    | inl i => rw [C.gateDepth_inl]; omega
    | inr j =>
      rcases eInt.surjective j with ⟨v, rfl⟩
      rcases v with ⟨⟩ | ⟨q, g⟩
      · rw [C.gateDepth_inr]
        apply Finset.sup_le
        intro w _
        cases w with
        | inl i =>
          have hz : C.mult (Sum.inl i) (eInt (Sum.inl ())) = 0 := by simp [C, multRaw]
          simp [hz]
        | inr j' =>
          rcases eInt.surjective j' with ⟨v', rfl⟩
          rcases v' with ⟨⟩ | ⟨q', g'⟩
          · have hz : C.mult (Sum.inr (eInt (Sum.inl ()))) (eInt (Sum.inl ())) = 0 := by
              simp [C, multRaw]
            simp [hz]
          · have h1 := hdepth_l1 q' g'
            split_ifs <;> omega
      · exact le_trans (hdepth_l1 q g) (by omega)
  refine ⟨C, ?_, ?_, ?_, hdepth_all, ⟨rGate, rfl⟩, ?_⟩
  · -- `Sym_n`-symmetry of `C`!
    rw [ModCircuit.isSymmetric_iff]
    intro π _
    let σq : (q : { q : ℕ // q ∈ m.primeFactors }) → Equiv.Perm (Fin (Cq q).numGates) :=
      fun q ↦ (hCq_sym q π).choose
    have hσq : ∀ q g,
        (Cq q).accept (σq q g) = (Cq q).accept g ∧
        (Cq q).outMult (σq q g) = (Cq q).outMult g ∧
        ∀ i, (Cq q).mult (π i) (σq q g) = (Cq q).mult i g :=
      fun q ↦ (hCq_sym q π).choose_spec
    let σInt : Equiv.Perm IntIdx :=
      { toFun := fun v ↦ match v with | Sum.inl () => Sum.inl () | Sum.inr ⟨q, g⟩ => Sum.inr ⟨q,
        σq q g⟩
        invFun := fun v ↦ match v with | Sum.inl () => Sum.inl () | Sum.inr ⟨q, g⟩ => Sum.inr ⟨q,
          (σq q)⁻¹ g⟩
        left_inv := fun v ↦ by rcases v with ⟨⟩ | ⟨q, g⟩ <;> simp
        right_inv := fun v ↦ by rcases v with ⟨⟩ | ⟨q, g⟩ <;> simp }
    let σFin : Equiv.Perm (Fin N) := eInt.permCongr σInt
    let σ : Equiv.Perm C.Gate := Equiv.sumCongr π σFin
    have hAut : C.IsAut σ :=
      { map_root := by
          change Sum.inr (σFin rGate) = Sum.inr rGate
          simp [σFin, rGate, σInt, Equiv.permCongr_apply]
        map_inl := fun i ↦ ⟨π i, rfl⟩
        map_inr := fun j ↦ ⟨σFin j, rfl⟩
        map_accept := fun j j' hjj' ↦ by
          have hj' : j' = σFin j := (Sum.inr.inj hjj').symm
          subst hj'
          change acceptRaw (eInt.symm (σFin j)) = acceptRaw (eInt.symm j)
          have heq : eInt.symm (σFin j) = σInt (eInt.symm j) := by
            simp [σFin, Equiv.permCongr_apply]
          rw [heq]
          rcases eInt.symm j with ⟨⟩ | ⟨q, g⟩
          · rfl
          · exact (hσq q g).1
        map_mult := fun u j j' hjj' ↦ by
          have hj' : j' = σFin j := (Sum.inr.inj hjj').symm
          subst hj'
          have heq_j : eInt.symm (σFin j) = σInt (eInt.symm j) := by
            simp [σFin, Equiv.permCongr_apply]
          cases u with
          | inl i =>
            change multRaw (Sum.inl (π i)) (eInt.symm (σFin j)) = multRaw (Sum.inl i) (eInt.symm j)
            rw [heq_j]
            rcases eInt.symm j with ⟨⟩ | ⟨q, g⟩
            · rfl
            · exact (hσq q g).2.2 i
          | inr j₀ =>
            have heq_j0 : eInt.symm (σFin j₀) = σInt (eInt.symm j₀) := by
              simp [σFin, Equiv.permCongr_apply]
            change multRaw (Sum.inr (eInt.symm (σFin j₀))) (eInt.symm (σFin j)) =
              multRaw (Sum.inr (eInt.symm j₀)) (eInt.symm j)
            rw [heq_j, heq_j0]
            rcases eInt.symm j₀ with ⟨⟩ | ⟨q₀, g₀⟩ <;> rcases eInt.symm j with ⟨⟩ | ⟨q, g⟩
            · rfl
            · rfl
            · change multRaw (Sum.inr (σInt.toFun (Sum.inr ⟨q₀, g₀⟩))) (σInt.toFun (Sum.inl ())) =
                multRaw (Sum.inr (Sum.inr ⟨q₀, g₀⟩)) (Sum.inl ())
              dsimp only [σInt, multRaw]
              rw [(hσq q₀ g₀).2.1]
            · rfl }
    refine ⟨⟨σ, ModCircuit.mem_autGroup_iff.mpr hAut⟩, Equiv.Perm.ext fun i ↦ ?_⟩
    have h1 := C.restrictInputs_spec ⟨σ, ModCircuit.mem_autGroup_iff.mpr hAut⟩ i
    exact (Sum.inl.inj h1).symm
  · -- Correctness: `C.Computes (andFun n)`!
    rw [C.computes_iff]
    intro x
    rw [C.eval_eq]
    change C.evalGate x (Sum.inr rGate) = andFun n x
    rw [C.evalGate_inr]
    have hacc_r : C.accept rGate = {0} := by simp [C, rGate, acceptRaw]
    simp only [hacc_r, Finset.mem_singleton]
    -- Compute the weighted sum into `rGate`!
    have hsum_root : (∑ u : C.Gate, C.mult u rGate * (C.evalGate x u).toNat) =
        ∑ q ∈ m.primeFactors, (m / q) *
          (if hq : q ∈ m.primeFactors then
            ∑ g : Fin (Cq ⟨q, hq⟩).numGates,
              (Cq ⟨q, hq⟩).outMult g * ((Cq ⟨q, hq⟩).evalGate g x).toNat
           else 0) := by
      rw [Fintype.sum_sum_type]
      have hinl0 : (∑ i : Fin n, C.mult (Sum.inl i) rGate * (C.evalGate x (Sum.inl i)).toNat) =
        0 := by
        apply Finset.sum_eq_zero; intro i _; simp [C, rGate, multRaw]
      rw [hinl0, zero_add]
      rw [Fintype.sum_equiv eInt.symm
        (fun j ↦ C.mult (Sum.inr j) rGate * (C.evalGate x (Sum.inr j)).toNat)
        (fun v ↦ C.mult (Sum.inr (eInt v)) rGate * (C.evalGate x (Sum.inr (eInt v))).toNat)
        (fun j ↦ by simp)]
      rw [Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_sigma]
      have hunit0 : C.mult (Sum.inr (eInt (Sum.inl ()))) rGate *
          (C.evalGate x (Sum.inr (eInt (Sum.inl ())))).toNat = 0 := by
        simp [C, rGate, multRaw]
      rw [hunit0, zero_add, ← Finset.sum_attach m.primeFactors]
      apply Finset.sum_congr rfl
      intro q _
      simp only [q.2, ↓reduceDIte, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro g _
      rw [heval_l1 x q g]
      have hm_eq : C.mult (Sum.inr (eInt (Sum.inr ⟨q, g⟩))) rGate =
          (m / q.1) * (Cq q).outMult g := by simp [C, rGate, multRaw]
      rw [hm_eq, mul_assoc]
    rw [hsum_root, Bool.eq_iff_iff]
    simp only [decide_eq_true_eq, ZMod.natCast_eq_zero_iff, andFun_eq_true_iff_zeroWeight]
    rw [dvd_sum_div_mul_iff hm]
    -- Show `(∀ q ∈ m.primeFactors, q ∣ S q) ↔ zeroWeight x = 0`!
    have hq_iff : ∀ (q : ℕ) (hq : q ∈ m.primeFactors),
        (q ∣ (if hq' : q ∈ m.primeFactors then
            ∑ g : Fin (Cq ⟨q, hq'⟩).numGates,
              (Cq ⟨q, hq'⟩).outMult g * ((Cq ⟨q, hq'⟩).evalGate g x).toNat
           else 0)) ↔ q ^ ν ⟨q, hq⟩ ∣ zeroWeight x := by
      intro q hq
      simp only [hq, ↓reduceDIte]
      have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
      have : NeZero q := ⟨hq_prime.ne_zero⟩
      rw [← ZMod.natCast_eq_zero_iff]
      have hcast : ((∑ g : Fin (Cq ⟨q, hq⟩).numGates,
          (Cq ⟨q, hq⟩).outMult g * ((Cq ⟨q, hq⟩).evalGate g x).toNat : ℕ) : ZMod q) =
          (Cq ⟨q, hq⟩).eval x := by
        unfold ModCircuitOfOutputType.eval
        push_cast
        apply Finset.sum_congr rfl
        intro g _
        cases (Cq ⟨q, hq⟩).evalGate g x <;> simp
      rw [hcast, hCq_eval ⟨q, hq⟩ x]
      unfold tIndicator
      split_ifs with hdvd
      · simp [hdvd]
      · have h10 : (1 : ZMod q) ≠ 0 := by
          have : Fact q.Prime := ⟨hq_prime⟩; exact one_ne_zero
        simp [hdvd, h10]
    constructor
    · intro hall
      have hdvd_each : ∀ (q : ℕ) (hq : q ∈ m.primeFactors), q ^ ν ⟨q, hq⟩ ∣ zeroWeight x :=
        fun q hq ↦ (hq_iff q hq).mp (hall q hq)
      have hcop : (m.primeFactors : Set ℕ).Pairwise (fun p q ↦
          Nat.Coprime (p ^ (if hp : p ∈ m.primeFactors then ν ⟨p, hp⟩ else 0))
            (q ^ (if hq : q ∈ m.primeFactors then ν ⟨q, hq⟩ else 0))) := by
        intro p hp q hq hpq
        exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
          (Nat.prime_of_mem_primeFactors hq)).mpr hpq).pow _ _
      have hprod_dvd : (∏ q ∈ m.primeFactors,
          q ^ (if hq : q ∈ m.primeFactors then ν ⟨q, hq⟩ else 0)) ∣ zeroWeight x :=
        finset_prod_dvd_of_pairwise_coprime hcop (fun q hq ↦ by simpa [hq] using hdvd_each q hq)
      have hprod_gt : n < ∏ q ∈ m.primeFactors,
          q ^ (if hq : q ∈ m.primeFactors then ν ⟨q, hq⟩ else 0) := by
        by_cases hn0 : n = 0
        · subst hn0
          exact Finset.prod_pos (fun q hq ↦ pow_pos (Nat.prime_of_mem_primeFactors hq).pos _)
        · have hreal_prod : ∀ s : Finset ℕ, s ⊆ m.primeFactors → s.Nonempty →
              (∏ _q ∈ s, (n : ℝ) ^ ((1 : ℝ) / (r : ℝ))) <
                ∏ q ∈ s, ((q ^ (if hq : q ∈ m.primeFactors then ν ⟨q, hq⟩ else 0) : ℕ) : ℝ) := by
            intro s
            induction s using Finset.induction_on with
            | empty => intro _ hne; exact absurd hne Finset.not_nonempty_empty
            | insert a s ha ih =>
              intro hsub _
              have ha_mem : a ∈ m.primeFactors := hsub (Finset.mem_insert_self a s)
              have ha_lt : (n : ℝ) ^ ((1 : ℝ) / (r : ℝ)) <
                  ((a ^ (if hq : a ∈ m.primeFactors then ν ⟨a, hq⟩ else 0) : ℕ) : ℝ) := by
                simp only [ha_mem, ↓reduceDIte]
                exact hq_pow_gt ⟨a, ha_mem⟩
              rw [Finset.prod_insert ha, Finset.prod_insert ha]
              by_cases hs : s.Nonempty
              · have hs_lt := ih (fun x hx ↦ hsub (Finset.mem_insert_of_mem hx)) hs
                have hpos1 : 0 < (n : ℝ) ^ ((1 : ℝ) / (r : ℝ)) :=
                  Real.rpow_pos_of_pos (by exact_mod_cast Nat.pos_of_ne_zero hn0) _
                have hpos2 : 0 < ∏ _q ∈ s, (n : ℝ) ^ ((1 : ℝ) / (r : ℝ)) :=
                  Finset.prod_pos (fun _ _ ↦ hpos1)
                exact mul_lt_mul'' ha_lt hs_lt hpos1.le hpos2.le
              · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
                simpa using ha_lt
          have hreal : (n : ℝ) < ((∏ q ∈ m.primeFactors,
              q ^ (if hq : q ∈ m.primeFactors then ν ⟨q, hq⟩ else 0) : ℕ) : ℝ) := by
            have h1 : (n : ℝ) = ∏ _q ∈ m.primeFactors, (n : ℝ) ^ ((1 : ℝ) / (r : ℝ)) := by
              rw [Finset.prod_const, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
              have hrne : (r : ℝ) ≠ 0 := by positivity
              rw [one_div_mul_cancel hrne, Real.rpow_one]
            rw [h1, Nat.cast_prod]
            exact hreal_prod m.primeFactors Finset.Subset.rfl
              (Finset.card_pos.mp (by omega : 0 < m.primeFactors.card))
          exact_mod_cast hreal
      have hzw_le : zeroWeight x ≤ n := by
        have := hammingWeight_add_zeroWeight x
        rw [Fintype.card_fin] at this
        omega
      exact Nat.eq_zero_of_dvd_of_lt hprod_dvd (lt_of_le_of_lt hzw_le hprod_gt)
    · intro hzw q hq
      rw [hq_iff q hq, hzw]
      exact dvd_zero _
  · -- Depth `≤ 2`
    rw [C.depth_eq]
    exact hdepth_all C.root
  · -- Explicit size bound!
    have hN_eq : N = 1 + ∑ q : { q : ℕ // q ∈ m.primeFactors }, (Cq q).numGates := by
      simp [N, IntIdx, Fintype.card_sum, Fintype.card_sigma]
    have hCq_num_le : ∀ q : { q : ℕ // q ∈ m.primeFactors },
        (Cq q).numGates ≤ 1 + (m * (n + 1)) ^ (m * B + m) := by
      intro q
      rw [hCq_gates q]
      apply Nat.add_le_add_left
      set p := (hex_other q).choose
      have hp_le : p ≤ m :=
        Nat.le_of_dvd hm (Nat.dvd_of_mem_primeFactors (hex_other q).choose_spec.1)
      have hqν_le : q.1 ^ ν q ≤ m * B + m := hq_pow_le q
      have hsum_le : (∑ k ∈ Finset.Ico 1 (q.1 ^ ν q), Nat.choose n k * p ^ k) ≤
          ∑ k ∈ Finset.range (q.1 ^ ν q), Nat.choose n k * p ^ k :=
        Finset.sum_le_sum_of_subset (fun k hk ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2)
      -- Each `C(n, k) * p^k ≤ n^k * m^k ≤ (m * n)^k`? Wait: `∑_{k < D} C(n, k) * p^k ≤ D *
      -- (m*(n+1))^D`?
      -- Even cleaner: for `k < D`, `C(n, k) ≤ n^k`, wait at `n = 0`, `C(0, k) = 0` for `k ≥ 1`, so
      -- `C(n, k) * p^k ≤ n^k * m^k` holds for ALL `k ≥ 1`!
      -- Even simpler: `∑_{k=1}^{D-1} C(n, k) * p^k ≤ (1 + p)^n`? No, we want `≤ (m * (n+1))^D`!
      -- Since `C(n, k) ≤ n^k` and `∑_{k=1}^{D-1} x^k ≤ (x + 1)^(D - 1) ≤ (m * (n + 1))^D`!
      -- Check: `(m * n + 1)^(D - 1) ≤ (m * (n + 1))^D` since `m ≥ 1` so `m * n + 1 ≤ m * n + m = m
      -- * (n + 1)`!
      have hch_le : ∀ k : ℕ, 1 ≤ k → Nat.choose n k ≤ n ^ k := by
        intro k _
        have hdesc : Nat.descFactorial n k ≤ n ^ k := Nat.descFactorial_le_pow n k
        rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm] at hdesc
        exact le_trans (Nat.le_mul_of_pos_right _ (Nat.factorial_pos k)) hdesc
      have hgeom : ∀ D : ℕ, (∑ k ∈ Finset.Ico 1 D, Nat.choose n k * p ^ k) ≤
          (m * (n + 1)) ^ D := by
        intro D
        induction D with
        | zero => simp
        | succ D ih =>
          by_cases hD0 : D = 0
          · subst hD0; simp
          · have hico : Finset.Ico 1 (D + 1) = insert D (Finset.Ico 1 D) := by
              ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
            rw [hico, Finset.sum_insert (by simp)]
            have hterm : Nat.choose n D * p ^ D ≤ (m * n) ^ D := by
              rw [mul_pow, mul_comm (m ^ D)]
              exact Nat.mul_le_mul (hch_le D (by omega)) (Nat.pow_le_pow_left hp_le D)
            have hmn : m * n ≤ m * (n + 1) := by nlinarith
            have hterm2 : (m * n) ^ D ≤ (m * (n + 1)) ^ D := Nat.pow_le_pow_left hmn D
            have hbase2 : 2 ≤ m * (n + 1) := by
              have hm2 : 2 ≤ m := by
                rcases Finset.card_pos.mp (by omega : 0 < m.primeFactors.card) with ⟨q₀, hq₀⟩
                exact le_trans (Nat.prime_of_mem_primeFactors hq₀).two_le
                  (Nat.le_of_dvd hm (Nat.dvd_of_mem_primeFactors hq₀))
              nlinarith
            calc Nat.choose n D * p ^ D + ∑ k ∈ Finset.Ico 1 D, Nat.choose n k * p ^ k
                ≤ (m * (n + 1)) ^ D + (m * (n + 1)) ^ D :=
                  Nat.add_le_add (le_trans hterm hterm2) ih
              _ = (m * (n + 1)) ^ D * 2 := by ring
              _ ≤ (m * (n + 1)) ^ D * (m * (n + 1)) := Nat.mul_le_mul_left _ hbase2
              _ = (m * (n + 1)) ^ (D + 1) := (pow_succ _ _).symm
      exact le_trans (hgeom (q.1 ^ ν q)) (Nat.pow_le_pow_right (by nlinarith) hqν_le)
    -- Now bound `C.size = C.vertexCount + C.edgeCount`!
    rw [ModCircuit.size_eq_add, ModCircuit.vertexCount_eq_add, ModCircuit.edgeCount_eq_sum]
    have hedge : (∑ u : C.Gate, ∑ j : Fin C.numInternal, C.mult u j) =
        (∑ q : { q : ℕ // q ∈ m.primeFactors }, ∑ g : Fin (Cq q).numGates,
          ∑ i : Fin n, (Cq q).mult i g) +
        (∑ q : { q : ℕ // q ∈ m.primeFactors }, ∑ g : Fin (Cq q).numGates,
          (m / q.1) * (Cq q).outMult g) := by
      rw [Fintype.sum_sum_type]
      congr 1
      · rw [Finset.sum_comm]
        rw [Fintype.sum_equiv eInt.symm
          (fun j ↦ ∑ i : Fin n, C.mult (Sum.inl i) j)
          (fun v ↦ ∑ i : Fin n, multRaw (Sum.inl i) v)
          (fun _ ↦ rfl)]
        rw [Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_sigma]
        have h0 : (∑ i : Fin n, multRaw (Sum.inl i) (Sum.inl ())) = 0 := by simp [multRaw]
        rw [h0, zero_add]
      · rw [Fintype.sum_equiv eInt.symm
          (fun j₁ ↦ ∑ j : Fin C.numInternal, C.mult (Sum.inr j₁) j)
          (fun v₁ ↦ ∑ j : Fin C.numInternal, multRaw (Sum.inr v₁) (eInt.symm j))
          (fun _ ↦ rfl)]
        rw [Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_sigma]
        have h0 : (∑ j : Fin C.numInternal, multRaw (Sum.inr (Sum.inl ())) (eInt.symm j)) = 0 := by
          apply Finset.sum_eq_zero; intro j _; rcases eInt.symm j with ⟨⟩ | ⟨q, g⟩ <;> rfl
        rw [h0, zero_add]
        apply Finset.sum_congr rfl
        intro q _
        apply Finset.sum_congr rfl
        intro g _
        rw [Fintype.sum_equiv eInt.symm
          (fun j ↦ multRaw (Sum.inr (Sum.inr ⟨q, g⟩)) (eInt.symm j))
          (fun v₂ ↦ multRaw (Sum.inr (Sum.inr ⟨q, g⟩)) v₂)
          (fun _ ↦ rfl)]
        rw [Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_sigma]
        have h1 : (∑ x : { q : ℕ // q ∈ m.primeFactors },
            ∑ y : Fin (Cq x).numGates, multRaw (Sum.inr (Sum.inr ⟨q, g⟩)) (Sum.inr ⟨x, y⟩)) =
              0 := by
          simp [multRaw]
        rw [h1, add_zero]
    rw [hedge]
    set Mpow := 1 + (m * (n + 1)) ^ (m * B + m)
    have hV : C.numInternal ≤ 1 + m.primeFactors.card * Mpow := by
      change N ≤ _
      rw [hN_eq]
      apply Nat.add_le_add_left
      calc ∑ q : { q : ℕ // q ∈ m.primeFactors }, (Cq q).numGates
          ≤ ∑ _q : { q : ℕ // q ∈ m.primeFactors }, Mpow :=
            Finset.sum_le_sum (fun q _ ↦ hCq_num_le q)
        _ = m.primeFactors.card * Mpow := by simp
    have hE1 : (∑ q : { q : ℕ // q ∈ m.primeFactors }, ∑ g : Fin (Cq q).numGates,
          ∑ i : Fin n, (Cq q).mult i g) ≤ m.primeFactors.card * (Mpow * (n * m + m)) := by
      calc (∑ q : { q : ℕ // q ∈ m.primeFactors }, ∑ g : Fin (Cq q).numGates,
            ∑ i : Fin n, (Cq q).mult i g)
          ≤ ∑ q : { q : ℕ // q ∈ m.primeFactors }, (Cq q).numGates * (n * m + m) := by
            apply Finset.sum_le_sum
            intro q _
            have hsz := hCq_size q
            unfold ModCircuitOfOutputType.size at hsz
            have hp_le : (hex_other q).choose ≤ m :=
              Nat.le_of_dvd hm (Nat.dvd_of_mem_primeFactors (hex_other q).choose_spec.1)
            have hq_le : q.1 ≤ m := Nat.le_of_dvd hm (Nat.dvd_of_mem_primeFactors q.2)
            have h1 : (Cq q).numGates * (1 + n * (hex_other q).choose + q.1) ≤
                (Cq q).numGates * (1 + n * m + m) :=
              Nat.mul_le_mul_left _ (by nlinarith)
            have hdist : (Cq q).numGates * (1 + n * m + m) =
                (Cq q).numGates + (Cq q).numGates * (n * m + m) := by ring
            omega
        _ ≤ ∑ _q : { q : ℕ // q ∈ m.primeFactors }, Mpow * (n * m + m) :=
            Finset.sum_le_sum (fun q _ ↦ Nat.mul_le_mul_right _ (hCq_num_le q))
        _ = m.primeFactors.card * (Mpow * (n * m + m)) := by simp
    have hE2 : (∑ q : { q : ℕ // q ∈ m.primeFactors }, ∑ g : Fin (Cq q).numGates,
          (m / q.1) * (Cq q).outMult g) ≤ m.primeFactors.card * (Mpow * (m * m)) := by
      calc (∑ q : { q : ℕ // q ∈ m.primeFactors }, ∑ g : Fin (Cq q).numGates,
            (m / q.1) * (Cq q).outMult g)
          ≤ ∑ q : { q : ℕ // q ∈ m.primeFactors }, (Cq q).numGates * (m * m) := by
            apply Finset.sum_le_sum
            intro q _
            rw [← Finset.mul_sum]
            have hsz := hCq_size q
            unfold ModCircuitOfOutputType.size at hsz
            have hp_le : (hex_other q).choose ≤ m :=
              Nat.le_of_dvd hm (Nat.dvd_of_mem_primeFactors (hex_other q).choose_spec.1)
            have hq_le : q.1 ≤ m := Nat.le_of_dvd hm (Nat.dvd_of_mem_primeFactors q.2)
            have hout_sum : (∑ g : Fin (Cq q).numGates, (Cq q).outMult g) ≤
                (Cq q).numGates * m := by
              calc ∑ g : Fin (Cq q).numGates, (Cq q).outMult g
                  ≤ ∑ _g : Fin (Cq q).numGates, m :=
                    Finset.sum_le_sum (fun g _ ↦ le_trans (le_of_lt (hCq_out q g)) hq_le)
                _ = (Cq q).numGates * m := by simp
            calc (m / q.1) * ∑ g : Fin (Cq q).numGates, (Cq q).outMult g
                ≤ m * ((Cq q).numGates * m) := Nat.mul_le_mul (Nat.div_le_self m q.1) hout_sum
              _ = (Cq q).numGates * (m * m) := by ring
        _ ≤ ∑ _q : { q : ℕ // q ∈ m.primeFactors }, Mpow * (m * m) :=
            Finset.sum_le_sum (fun q _ ↦ Nat.mul_le_mul_right _ (hCq_num_le q))
        _ = m.primeFactors.card * (Mpow * (m * m)) := by simp
    linarith

/-- `thm:upperbound1` (`arxiv_version.tex:930`, [Idziak–Kawałek–Krzaczkowski, Prop. 3.1]):
for every `m > 0` with `r ≥ 2` distinct prime divisors, there is a constant `c > 0` (depending
only on `m`) such that for every `n ≥ 2`, there exists a `Sym_n`-symmetric depth-2 `MOD_m`-circuit
computing `AND_n` of size `≤ 2^(c * n^(1/r) * log n)`. -/
theorem upperbound1 {m : ℕ} (hm : 0 < m) (hr : 2 ≤ m.primeFactors.card) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 2 ≤ n →
      ∃ C : ModCircuit m n,
        C.IsSymmetric ⊤ ∧ C.Computes (andFun n) ∧ C.depth ≤ 2 ∧
        (C.size : ℝ) ≤
          (2 : ℝ) ^ (c * (n : ℝ) ^ ((1 : ℝ) / (m.primeFactors.card : ℝ)) * Real.log (n : ℝ)) := by
  set r := m.primeFactors.card
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  refine ⟨(((m + 2) * (2 * m + 5) : ℕ) : ℝ) / Real.log (2 : ℝ), by positivity, fun n hn ↦ ?_⟩
  rcases upperbound1_explicit hm hr n with ⟨C, hsym, hcomp, hdepth, _, _, hsz⟩
  refine ⟨C, hsym, hcomp, hdepth, ?_⟩
  set B : ℕ := Nat.floor ((n : ℝ) ^ ((1 : ℝ) / (r : ℝ)))
  set A : ℕ := m * (n + 1)
  have hm2 : 2 ≤ m := by
    rcases Finset.card_pos.mp (by omega : 0 < m.primeFactors.card) with ⟨q₀, hq₀⟩
    exact le_trans (Nat.prime_of_mem_primeFactors hq₀).two_le
      (Nat.le_of_dvd hm (Nat.dvd_of_mem_primeFactors hq₀))
  have hr_le_m : r ≤ m := by
    have hsub : m.primeFactors ⊆ Finset.Icc 1 m := fun p hp ↦
      Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hp).one_le,
        Nat.le_of_dvd hm (Nat.dvd_of_mem_primeFactors hp)⟩
    calc r ≤ (Finset.Icc 1 m).card := Finset.card_le_card hsub
      _ = m := by simp
  have hA2 : 2 ≤ A := by dsimp only [A]; nlinarith
  have hMpow_le : 1 + A ^ (m * B + m) ≤ A ^ (m * B + m + 1) := by
    have h1 : 1 ≤ A ^ (m * B + m) := Nat.one_le_pow _ _ (by omega)
    calc 1 + A ^ (m * B + m) ≤ A ^ (m * B + m) + A ^ (m * B + m) := Nat.add_le_add_right h1 _
      _ = A ^ (m * B + m) * 2 := by ring
      _ ≤ A ^ (m * B + m) * A := Nat.mul_le_mul_left _ hA2
      _ = A ^ (m * B + m + 1) := (pow_succ _ _).symm
  have hfactor_le : 1 + n * m + m + m * m ≤ A ^ 2 := by
    have hsq : A ^ 2 = m * m * n * n + 2 * m * m * n + m * m := by dsimp only [A]; ring
    have hmn : 4 ≤ m * n := by nlinarith
    have hmn2 : m * m * n * n = (m * n) * (m * n) := by ring
    nlinarith
  have hC_le_pow : C.size ≤ A ^ (m * B + m + 5) := by
    set M := 1 + A ^ (m * B + m)
    have hM_le : M ≤ A ^ (m * B + m + 1) := hMpow_le
    have h1 : C.size ≤ n + 1 + r * (M * (1 + n * m + m + m * m)) := by
      have hsz' : C.size ≤ n + 1 + r * (M * (1 + n * m + m) + M * (m * m)) := hsz
      have heq : M * (1 + n * m + m) + M * (m * m) = M * (1 + n * m + m + m * m) := by ring
      rwa [heq] at hsz'
    have h2 : r * (M * (1 + n * m + m + m * m)) ≤ A ^ (m * B + m + 4) := by
      calc r * (M * (1 + n * m + m + m * m))
          ≤ A * (A ^ (m * B + m + 1) * A ^ 2) :=
            Nat.mul_le_mul (by dsimp only [A]; nlinarith) (Nat.mul_le_mul hM_le hfactor_le)
        _ = A ^ (m * B + m + 4) := by ring
    have h3 : n + 1 ≤ A ^ (m * B + m + 4) := by
      calc n + 1 ≤ A := by dsimp only [A]; nlinarith
        _ = A ^ 1 := (pow_one A).symm
        _ ≤ A ^ (m * B + m + 4) := Nat.pow_le_pow_right (by omega) (by omega)
    calc C.size ≤ A ^ (m * B + m + 4) + A ^ (m * B + m + 4) := le_trans h1 (Nat.add_le_add h3 h2)
      _ = A ^ (m * B + m + 4) * 2 := by ring
      _ ≤ A ^ (m * B + m + 4) * A := Nat.mul_le_mul_left _ hA2
      _ = A ^ (m * B + m + 5) := (pow_succ _ _).symm
  have hA_le_n : A ≤ n ^ (m + 2) := by
    have h2m : 2 * m ≤ 2 ^ (m + 1) := by
      have hlt : m < 2 ^ m := Nat.lt_two_pow_self
      rw [pow_succ']
      omega
    have hpow2 : 2 ^ (m + 1) ≤ n ^ (m + 1) := Nat.pow_le_pow_left hn (m + 1)
    calc A = m * (n + 1) := rfl
      _ ≤ m * (2 * n) := Nat.mul_le_mul_left m (by omega)
      _ = (2 * m) * n := by ring
      _ ≤ n ^ (m + 1) * n := Nat.mul_le_mul_right n (le_trans h2m hpow2)
      _ = n ^ (m + 2) := (pow_succ _ _).symm
  have hC_le_n : C.size ≤ n ^ ((m + 2) * (m * B + m + 5)) := by
    calc C.size ≤ A ^ (m * B + m + 5) := hC_le_pow
      _ ≤ (n ^ (m + 2)) ^ (m * B + m + 5) := Nat.pow_le_pow_left hA_le_n _
      _ = n ^ ((m + 2) * (m * B + m + 5)) := (pow_mul _ _ _).symm
  have hnr_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / (r : ℝ)) :=
    Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) (by positivity)
  have hB_le : (B : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / (r : ℝ)) := Nat.floor_le (by positivity)
  have hexp_le : (((m + 2) * (m * B + m + 5) : ℕ) : ℝ) ≤
      (((m + 2) * (2 * m + 5) : ℕ) : ℝ) * (n : ℝ) ^ ((1 : ℝ) / (r : ℝ)) := by
    push_cast
    have hinner : (m : ℝ) * (B : ℝ) + (m : ℝ) + 5 ≤
        (2 * (m : ℝ) + 5) * (n : ℝ) ^ ((1 : ℝ) / (r : ℝ)) := by
      have h1 : (m : ℝ) * (B : ℝ) ≤ (m : ℝ) * (n : ℝ) ^ ((1 : ℝ) / (r : ℝ)) :=
        mul_le_mul_of_nonneg_left hB_le (Nat.cast_nonneg m)
      have h2 : ((m : ℝ) + 5) * 1 ≤ ((m : ℝ) + 5) * (n : ℝ) ^ ((1 : ℝ) / (r : ℝ)) :=
        mul_le_mul_of_nonneg_left hnr_ge1 (by positivity)
      linarith
    have hmul := mul_le_mul_of_nonneg_left hinner (by positivity : (0 : ℝ) ≤ (m : ℝ) + 2)
    linarith
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hC_real : (C.size : ℝ) ≤ (n : ℝ) ^ (((m + 2) * (m * B + m + 5) : ℕ) : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast hC_le_n
  have hrpow_eq : ∀ E : ℝ, (n : ℝ) ^ E = (2 : ℝ) ^ (E * Real.log (n : ℝ) / Real.log (2 : ℝ)) := by
    intro E
    rw [Real.rpow_def_of_pos (by positivity : (0 : ℝ) < (n : ℝ)),
      Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ))]
    congr 1
    field_simp
  rw [hrpow_eq] at hC_real
  refine le_trans hC_real (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
  have hmul_div :
      (((m + 2) * (m * B + m + 5) : ℕ) : ℝ) * Real.log (n : ℝ) / Real.log (2 : ℝ) ≤
      (((m + 2) * (2 * m + 5) : ℕ) : ℝ) / Real.log (2 : ℝ) *
        (n : ℝ) ^ ((1 : ℝ) / (r : ℝ)) * Real.log (n : ℝ) := by
    have h1 : (((m + 2) * (m * B + m + 5) : ℕ) : ℝ) * Real.log (n : ℝ) ≤
        (((m + 2) * (2 * m + 5) : ℕ) : ℝ) * (n : ℝ) ^ ((1 : ℝ) / (r : ℝ)) * Real.log (n : ℝ) :=
      mul_le_mul_of_nonneg_right hexp_le hlogn_pos.le
    calc (((m + 2) * (m * B + m + 5) : ℕ) : ℝ) * Real.log (n : ℝ) / Real.log (2 : ℝ)
        ≤ (((m + 2) * (2 * m + 5) : ℕ) : ℝ) * (n : ℝ) ^ ((1 : ℝ) / (r : ℝ)) * Real.log (n : ℝ) /
            Real.log (2 : ℝ) := div_le_div_of_nonneg_right h1 hlog2_pos.le
      _ = (((m + 2) * (2 * m + 5) : ℕ) : ℝ) / Real.log (2 : ℝ) *
            (n : ℝ) ^ ((1 : ℝ) / (r : ℝ)) * Real.log (n : ℝ) := by ring
  exact hmul_div

end UpperBound1

end Papers.arxiv_2604_04760

end
