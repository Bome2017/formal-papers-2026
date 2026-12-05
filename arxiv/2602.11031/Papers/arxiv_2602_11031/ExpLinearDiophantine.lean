module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mallika Roy, "Endo-Twisted Conjugacy and
   Outer Fixed Points in Solvable Baumslag--Solitar Groups", arXiv:2602.11031,
   https://arxiv.org/abs/2602.11031. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Computability.Primrec.List
public import Mathlib.Data.ZMod.Basic
import PaperLib.Computability.ComputableAnalysis.EffectiveEncoding
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Constructive Decision Procedure for Exponential Linear Diophantine Equations

This module formalizes the constructive decision procedure for the exponential linear Diophantine
equation
$$A n^x + B y = C n^z \qquad (x \in \mathbb{N},\; y, z \in \mathbb{Z},\; |n| \ge 2)$$
from Theorem 3.2 (`\label{thm: main TCP}`,
`\eqref{equ: main endo II-2}`--`\eqref{equ: main endo II-4}`) of Mallika Roy, *"Endo-Twisted
Conjugacy and Outer Fixed Points in Solvable Baumslag--Solitar Groups"* (`arXiv:2602.11031`,
`main.tex`):

- **Extracting the $n$-free part**: `nFreePartAux` and `nFreePart` divide out powers of $n$ from a
  nonzero integer $C$ to obtain $C = C' n^s$ with $n \nmid C'$ (`nFreePart_spec`).
- **Reduction to nonnegative exponents**: `exists_diophantine_zero_iff_nat` ($C = 0$),
  `exists_diophantine_ne_zero_iff_nat` ($C \neq 0$), and `exists_diophantine_iff_nat` reduce the
  rational-exponent problem over $(x \in \mathbb{N},\, y, z \in \mathbb{Z})$ to an integer
  equation with nonnegative exponents $(x, z' \in \mathbb{N},\, y \in \mathbb{Z})$.
- **Finite modular search & primitive recursiveness**: `exists_lt_pow_eq_zmod` bounds powers of
  $n$ modulo $M = |B|$ by the pigeonhole principle, `decideExpLinearEq` implements the bounded
  Boolean decision algorithm, `primrec_decideExpLinearEq` establishes primitive recursiveness for
  every fixed $n \in \mathbb{Z}$, and `decideExpLinearEq_eq_true_iff` proves soundness and
  completeness for all $|n| \ge 2$.

## Main declarations

- `Papers.arxiv_2602_11031.nFreePartAux`, `Papers.arxiv_2602_11031.nFreePartAux_zero`,
  `Papers.arxiv_2602_11031.nFreePartAux_succ`, `Papers.arxiv_2602_11031.nFreePart`,
  `Papers.arxiv_2602_11031.nFreePart_def`, `Papers.arxiv_2602_11031.nFreePart_spec`.
- `Papers.arxiv_2602_11031.exists_diophantine_zero_iff_nat`,
  `Papers.arxiv_2602_11031.exists_diophantine_ne_zero_iff_nat`,
  `Papers.arxiv_2602_11031.exists_diophantine_iff_nat`.
- `Papers.arxiv_2602_11031.exists_lt_pow_eq_zmod`,
  `Papers.arxiv_2602_11031.decideExpLinearEq`,
  `Papers.arxiv_2602_11031.decideExpLinearEq_def`,
  `Papers.arxiv_2602_11031.primrec_decideExpLinearEq`,
  `Papers.arxiv_2602_11031.decideExpLinearEq_eq_true_iff`.
-/

@[expose] public section

namespace Papers.arxiv_2602_11031

section DiophantineSolver

/-- Bounded iteration extracting the `n`-free part `(c', s)` of an integer `c`. -/
def nFreePartAux : ℕ → ℤ → ℤ → ℤ × ℕ
  | 0, _, c => (c, 0)
  | fuel + 1, n, c =>
    let acc := nFreePartAux fuel n c
    if n = 0 ∨ n = 1 ∨ n = -1 ∨ acc.1 = 0 then acc
    else if acc.1 % n = 0 then (acc.1 / n, acc.2 + 1)
    else acc

/-- Unfolding equation for `Papers.arxiv_2602_11031.nFreePartAux` at zero fuel. -/
@[simp, grind =] theorem nFreePartAux_zero (n c : ℤ) : nFreePartAux 0 n c = (c, 0) := rfl

/-- Unfolding equation for `Papers.arxiv_2602_11031.nFreePartAux` at successor fuel. -/
theorem nFreePartAux_succ (fuel : ℕ) (n c : ℤ) :
    nFreePartAux (fuel + 1) n c =
      let acc := nFreePartAux fuel n c
      if n = 0 ∨ n = 1 ∨ n = -1 ∨ acc.1 = 0 then acc
      else if acc.1 % n = 0 then (acc.1 / n, acc.2 + 1)
      else acc := rfl

/-- Extract `(c', s) : ℤ × ℕ` by dividing `n` out of `c` at most `c.natAbs` times. -/
def nFreePart (n c : ℤ) : ℤ × ℕ :=
  nFreePartAux c.natAbs n c

/-- Definitional unfolding of `Papers.arxiv_2602_11031.nFreePart`. -/
theorem nFreePart_def (n c : ℤ) : nFreePart n c = nFreePartAux c.natAbs n c := rfl

private lemma nFreePartAux_invariant {n c : ℤ} (hn0 : n ≠ 0) (hn1 : n ≠ 1) (hnm1 : n ≠ -1)
    (hc : c ≠ 0) :
    ∀ k : ℕ,
      c = (nFreePartAux k n c).1 * n ^ (nFreePartAux k n c).2 ∧
        (¬ n ∣ (nFreePartAux k n c).1 ∨ (nFreePartAux k n c).1.natAbs + k ≤ c.natAbs) := by
  intro k
  induction k with
  | zero =>
    simp only [nFreePartAux_zero, pow_zero, mul_one, add_zero, le_refl, or_true, and_self]
  | succ k ih =>
    rcases ih with ⟨hprod, hinv⟩
    rw [nFreePartAux_succ]
    set p := nFreePartAux k n c
    have hp1 : p.1 ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hprod
      exact hc hprod
    have hnbad : ¬ (n = 0 ∨ n = 1 ∨ n = -1 ∨ p.1 = 0) := by tauto
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnbad]
    by_cases hmod : p.1 % n = 0
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hmod h]
      have hdvd : n ∣ p.1 := Int.dvd_of_emod_eq_zero hmod
      have hdiv_mul : (p.1 / n) * n = p.1 := Int.ediv_mul_cancel hdvd
      have hdiv_ne : p.1 / n ≠ 0 := by
        intro h0
        rw [h0, zero_mul] at hdiv_mul
        exact hp1 hdiv_mul.symm
      refine ⟨?_, ?_⟩
      · calc c = p.1 * n ^ p.2 := hprod
          _ = ((p.1 / n) * n) * n ^ p.2 := by rw [hdiv_mul]
          _ = (p.1 / n) * n ^ (p.2 + 1) := by rw [pow_succ']; ring
      · rcases hinv with hndvd | hle
        · exact absurd hdvd hndvd
        · refine Or.inr ?_
          have hn2 : 2 ≤ n.natAbs := by omega
          have hdiv_pos : 1 ≤ (p.1 / n).natAbs := Int.natAbs_pos.mpr hdiv_ne
          have hmul_abs : p.1.natAbs = (p.1 / n).natAbs * n.natAbs := by
            conv_lhs => rw [← hdiv_mul, Int.natAbs_mul]
          have h2le : 2 * (p.1 / n).natAbs ≤ p.1.natAbs := by
            rw [hmul_abs, Nat.mul_comm]
            exact Nat.mul_le_mul_left (p.1 / n).natAbs hn2
          omega
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hmod]
      have hndvd : ¬ n ∣ p.1 := fun hd ↦ hmod (Int.emod_eq_zero_of_dvd hd)
      exact ⟨hprod, Or.inl hndvd⟩

/-- Specification of `Papers.arxiv_2602_11031.nFreePart`: for `|n| ≥ 2` and `c ≠ 0`,
`c = c' * n ^ s` and `¬ n ∣ c'` where `(c', s) = nFreePart n c`. -/
theorem nFreePart_spec {n c : ℤ} (hn0 : n ≠ 0) (hn1 : n ≠ 1) (hnm1 : n ≠ -1) (hc : c ≠ 0) :
    c = (nFreePart n c).1 * n ^ (nFreePart n c).2 ∧ ¬ (n ∣ (nFreePart n c).1) := by
  obtain ⟨hprod, hinv⟩ := nFreePartAux_invariant hn0 hn1 hnm1 hc c.natAbs
  rw [← nFreePart_def] at hprod hinv
  refine ⟨hprod, hinv.resolve_right fun hle ↦ ?_⟩
  have h1 : (nFreePart n c).1 ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hprod
    exact hc hprod
  have hpos : 1 ≤ (nFreePart n c).1.natAbs := Int.natAbs_pos.mpr h1
  omega

/-- Reduction of the rational-exponent equation `A n^x + B y = 0` (`x : ℕ`, `y z : ℤ`) to an
integer equation over `(x : ℕ)` and `(y : ℤ)`. -/
theorem exists_diophantine_zero_iff_nat (n A B : ℤ) :
    (∃ (x : ℕ) (y _z : ℤ), (A : ℚ) * (n : ℚ) ^ (x : ℤ) + (B : ℚ) * (y : ℚ) = 0) ↔
      ∃ (x : ℕ) (y : ℤ), A * n ^ x + B * y = 0 := by
  constructor
  · rintro ⟨x, y, _, h⟩
    refine ⟨x, y, ?_⟩
    have hq : ((A * n ^ x + B * y : ℤ) : ℚ) = 0 := by
      push_cast
      simpa only [zpow_natCast] using h
    exact Int.cast_eq_zero.mp hq
  · rintro ⟨x, y, h⟩
    refine ⟨x, y, 0, ?_⟩
    have hq := congrArg (Int.cast : ℤ → ℚ) h
    push_cast at hq
    simpa only [zpow_natCast] using hq

/-- Reduction of `A n^x + B y = C n^z` (`x : ℕ`, `y z : ℤ`) when `C = C' * n^s` with `¬ n ∣ C'`
to a nonnegative-exponent integer equation `A n^x + B y = C' n^{z'}` (`x z' : ℕ`, `y : ℤ`). -/
theorem exists_diophantine_ne_zero_iff_nat {n A B C C' : ℤ} {s : ℕ} (hn0 : n ≠ 0)
    (hC : C = C' * n ^ s) (hndvd : ¬ (n ∣ C')) :
    (∃ (x : ℕ) (y z : ℤ),
        (A : ℚ) * (n : ℚ) ^ (x : ℤ) + (B : ℚ) * (y : ℚ) = (C : ℚ) * (n : ℚ) ^ z) ↔
      ∃ (x z' : ℕ) (y : ℤ), A * n ^ x + B * y = C' * n ^ z' := by
  have hnq : (n : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hn0
  constructor
  · rintro ⟨x, y, z, h⟩
    have hCq : (C : ℚ) = (C' : ℚ) * (n : ℚ) ^ (s : ℤ) := by
      rw [hC]; push_cast; simp [zpow_natCast]
    rw [hCq, mul_assoc, ← zpow_add₀ hnq, zpow_natCast] at h
    by_cases hnonneg : 0 ≤ (s : ℤ) + z
    · let z' := ((s : ℤ) + z).toNat
      have hz' : (z' : ℤ) = (s : ℤ) + z := Int.toNat_of_nonneg hnonneg
      rw [← hz', zpow_natCast] at h
      refine ⟨x, z', y, ?_⟩
      exact_mod_cast h
    · exfalso
      let k := (-((s : ℤ) + z)).toNat
      have hk_pos : 0 < k := by omega
      have hk_eq : (s : ℤ) + z = -(k : ℤ) := by omega
      rw [hk_eq, zpow_neg, zpow_natCast] at h
      have hmul := congrArg (· * (n : ℚ) ^ k) h
      have hknq : (n : ℚ) ^ k ≠ 0 := pow_ne_zero k hnq
      rw [mul_assoc, inv_mul_cancel₀ hknq, mul_one] at hmul
      have hint : (A * n ^ x + B * y) * n ^ k = C' := by exact_mod_cast hmul
      have hdvd_pow : n ∣ n ^ k := dvd_pow_self n hk_pos.ne'
      exact hndvd (hint ▸ dvd_mul_of_dvd_right hdvd_pow _)
  · rintro ⟨x, z', y, h⟩
    refine ⟨x, y, (z' : ℤ) - (s : ℤ), ?_⟩
    have hCq : (C : ℚ) = (C' : ℚ) * (n : ℚ) ^ (s : ℤ) := by
      rw [hC]; push_cast; simp [zpow_natCast]
    rw [hCq, mul_assoc, ← zpow_add₀ hnq, show (s : ℤ) + ((z' : ℤ) - (s : ℤ)) = (z' : ℤ) by ring,
      zpow_natCast, zpow_natCast]
    exact_mod_cast h

/-- Combined natural-exponent reduction of `A n^x + B y = C n^z` (`|n| ≥ 2`) splitting on
`C = 0` vs `C ≠ 0`. -/
theorem exists_diophantine_iff_nat {n A B C : ℤ} (hn0 : n ≠ 0) (hn1 : n ≠ 1) (hnm1 : n ≠ -1) :
    (∃ (x : ℕ) (y z : ℤ),
        (A : ℚ) * (n : ℚ) ^ (x : ℤ) + (B : ℚ) * (y : ℚ) = (C : ℚ) * (n : ℚ) ^ z) ↔
      if C = 0 then ∃ (x : ℕ) (y : ℤ), A * n ^ x + B * y = 0
      else ∃ (x z' : ℕ) (y : ℤ), A * n ^ x + B * y = (nFreePart n C).1 * n ^ z' := by
  by_cases hC : C = 0
  · subst hC
    simpa only [Int.cast_zero, zero_mul, ↓reduceIte] using exists_diophantine_zero_iff_nat n A B
  · obtain ⟨hprod, hndvd⟩ := nFreePart_spec hn0 hn1 hnm1 hC
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hC]
    exact exists_diophantine_ne_zero_iff_nat hn0 hprod hndvd

/-- Finite period bound in `ZMod M`: for every `a : ZMod M` (`M > 0`) and `x : ℕ`, there exists
`r < M` such that `a ^ x = a ^ r`. -/
theorem exists_lt_pow_eq_zmod {M : ℕ} [NeZero M] (a : ZMod M) (x : ℕ) :
    ∃ r < M, a ^ x = a ^ r := by
  have hlt : Fintype.card (ZMod M) < Fintype.card (Fin (M + 1)) := by
    rw [ZMod.card M, Fintype.card_fin]
    exact Nat.lt_succ_self M
  obtain ⟨i, j, hij, hpow_eq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun k : Fin (M + 1) ↦ a ^ (k : ℕ)) hlt
  have hpair : ∃ i₀ j₀ : ℕ, i₀ < j₀ ∧ j₀ ≤ M ∧ a ^ i₀ = a ^ j₀ := by
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt' | hgt'
    · exact ⟨i.1, j.1, hlt', Nat.le_of_lt_succ j.2, hpow_eq⟩
    · exact ⟨j.1, i.1, hgt', Nat.le_of_lt_succ i.2, hpow_eq.symm⟩
  obtain ⟨i₀, j₀, hij₀, hjM, heq⟩ := hpair
  let d := j₀ - i₀
  have hd_pos : 0 < d := Nat.sub_pos_of_lt hij₀
  have hstep : ∀ m : ℕ, i₀ ≤ m → a ^ (m + d) = a ^ m := fun m hm ↦ by
    have hm_eq : m + d = (m - i₀) + j₀ := by omega
    have hm_eq2 : m = (m - i₀) + i₀ := by omega
    rw [hm_eq, pow_add, ← heq, ← pow_add, ← hm_eq2]
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    by_cases hxM : x < M
    · exact ⟨x, hxM, rfl⟩
    · have hMx : M ≤ x := Nat.le_of_not_lt hxM
      have hy_lt : x - d < x := Nat.sub_lt (Nat.lt_of_lt_of_le (NeZero.pos M) hMx) hd_pos
      have hy_ge : i₀ ≤ x - d := by omega
      have hxy : a ^ x = a ^ (x - d) := by
        have hadd : (x - d) + d = x := by omega
        calc a ^ x = a ^ ((x - d) + d) := by rw [hadd]
          _ = a ^ (x - d) := hstep (x - d) hy_ge
      obtain ⟨r, hrM, hrr⟩ := ih (x - d) hy_lt
      exact ⟨r, hrM, hxy.trans hrr⟩

/-- Constructive decision procedure for solvability of `A * n^x + B * y = C * n^z`
(`x : ℕ`, `y z : ℤ`) when `|n| ≥ 2`. -/
def decideExpLinearEq (n A B C : ℤ) : Bool :=
  if B = 1 ∨ B = -1 then true
  else if C = 0 then
    if B = 0 then decide (A = 0)
    else (List.range B.natAbs).any fun x ↦ decide ((A * n ^ x) % B = 0)
  else
    let C' := (nFreePart n C).1
    if B = 0 then
      if A = 0 then false else decide ((nFreePart n A).1 = C')
    else
      (List.range B.natAbs).any fun x ↦
        (List.range B.natAbs).any fun z' ↦ decide ((A * n ^ x - C' * n ^ z') % B = 0)

/-- Unfolding equation for `Papers.arxiv_2602_11031.decideExpLinearEq`. -/
theorem decideExpLinearEq_def (n A B C : ℤ) :
    decideExpLinearEq n A B C =
      if B = 1 ∨ B = -1 then true
      else if C = 0 then
        if B = 0 then decide (A = 0)
        else (List.range B.natAbs).any fun x ↦ decide ((A * n ^ x) % B = 0)
      else
        let C' := (nFreePart n C).1
        if B = 0 then
          if A = 0 then false else decide ((nFreePart n A).1 = C')
        else
          (List.range B.natAbs).any fun x ↦
            (List.range B.natAbs).any fun z' ↦ decide ((A * n ^ x - C' * n ^ z') % B = 0) := rfl

private lemma primrec₂_int_npow : Primrec₂ ((· ^ ·) : ℤ → ℕ → ℤ) :=
  Primrec₂.of_eq
    (Primrec.nat_rec (Primrec.const (1 : ℤ))
      (Computability.primrec_int_mul.comp (Primrec.snd.comp Primrec.snd) Primrec.fst).to₂)
    fun z m ↦ by
      dsimp only
      induction m with
      | zero => simp
      | succ k ih => rw [pow_succ, ← ih]

private def intEdivCases : ℤ → ℤ → ℤ
  | Int.ofNat m, Int.ofNat n => Int.ofNat (m / n)
  | Int.ofNat m, Int.negSucc n => -Int.ofNat (m / (n + 1))
  | Int.negSucc _, Int.ofNat 0 => 0
  | Int.negSucc m, Int.ofNat (n + 1) => Int.negSucc (m / (n + 1))
  | Int.negSucc m, Int.negSucc n => Int.ofNat (m / (n + 1) + 1)

private lemma intEdivCases_eq (a b : ℤ) : intEdivCases a b = a / b := by
  rcases a with m | m <;> rcases b with (_ | n) | n <;> rfl

private lemma primrec₂_int_ediv : Primrec₂ ((· / ·) : ℤ → ℤ → ℤ) := by
  have hpp : Primrec fun p : ((ℤ × ℤ) × ℕ) × ℕ ↦ Int.ofNat (p.1.2 / p.2) :=
    Computability.primrec_int_ofNat.comp
      (Primrec.nat_div.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
  have hpn : Primrec fun p : ((ℤ × ℤ) × ℕ) × ℕ ↦ -Int.ofNat (p.1.2 / (p.2 + 1)) :=
    Computability.primrec_int_neg.comp
      (Computability.primrec_int_ofNat.comp
        (Primrec.nat_div.comp (Primrec.snd.comp Primrec.fst) (Primrec.succ.comp Primrec.snd)))
  have hnp : Primrec fun p : ((ℤ × ℤ) × ℕ) × ℕ ↦
      (Nat.casesOn p.2 (0 : ℤ) fun n ↦ Int.negSucc (p.1.2 / (n + 1)) : ℤ) :=
    Primrec.nat_casesOn Primrec.snd (Primrec.const (0 : ℤ))
      (Computability.primrec_int_negSucc.comp
        (Primrec.nat_div.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
          (Primrec.succ.comp Primrec.snd))).to₂
  have hnn : Primrec fun p : ((ℤ × ℤ) × ℕ) × ℕ ↦ Int.ofNat (p.1.2 / (p.2 + 1) + 1) :=
    Computability.primrec_int_ofNat.comp
      (Primrec.succ.comp
        (Primrec.nat_div.comp (Primrec.snd.comp Primrec.fst) (Primrec.succ.comp Primrec.snd)))
  have hpos := Primrec.sumCasesOn (α := (ℤ × ℤ) × ℕ)
    (Computability.primrec_intEquivNatSumNat.comp (Primrec.snd.comp Primrec.fst)) hpp.to₂ hpn.to₂
  have hneg := Primrec.sumCasesOn (α := (ℤ × ℤ) × ℕ)
    (Computability.primrec_intEquivNatSumNat.comp (Primrec.snd.comp Primrec.fst)) hnp.to₂ hnn.to₂
  refine Primrec₂.mk <|
    (Primrec.sumCasesOn (Computability.primrec_intEquivNatSumNat.comp Primrec.fst)
      hpos.to₂ hneg.to₂).of_eq fun ⟨a, b⟩ ↦ ?_
  rw [← intEdivCases_eq]
  rcases a with m | m <;> rcases b with (_ | n) | n <;> rfl

private lemma primrec₂_int_emod : Primrec₂ ((· % ·) : ℤ → ℤ → ℤ) :=
  Primrec₂.mk <|
    (Computability.primrec_int_sub.comp Primrec.fst
      (Computability.primrec_int_mul.comp Primrec.snd primrec₂_int_ediv)).of_eq fun ⟨a, b⟩ ↦ by
      have h := Int.mul_ediv_add_emod a b
      exact (eq_sub_of_add_eq' h).symm

private lemma primrec_nFreePart (n : ℤ) : Primrec (nFreePart n) := by
  let step : ℤ × ℕ → ℤ × ℕ := fun acc ↦
    if n = 0 ∨ n = 1 ∨ n = -1 ∨ acc.1 = 0 then acc
    else if acc.1 % n = 0 then (acc.1 / n, acc.2 + 1)
    else acc
  have hbad : PrimrecPred fun acc : ℤ × ℕ ↦ n = 0 ∨ n = 1 ∨ n = -1 ∨ acc.1 = 0 :=
    ((Primrec.eq.comp (Primrec.const n) (Primrec.const (0 : ℤ))).or
      ((Primrec.eq.comp (Primrec.const n) (Primrec.const (1 : ℤ))).or
        ((Primrec.eq.comp (Primrec.const n) (Primrec.const (-1 : ℤ))).or
          (Primrec.eq.comp Primrec.fst (Primrec.const (0 : ℤ))))))
  have hmod : PrimrecPred fun acc : ℤ × ℕ ↦ acc.1 % n = 0 :=
    Primrec.eq.comp (primrec₂_int_emod.comp Primrec.fst (Primrec.const n)) (Primrec.const (0 : ℤ))
  have hdiv : Primrec fun acc : ℤ × ℕ ↦ (acc.1 / n, acc.2 + 1) :=
    (primrec₂_int_ediv.comp Primrec.fst (Primrec.const n)).pair (Primrec.succ.comp Primrec.snd)
  have hstep : Primrec step :=
    Primrec.ite hbad Primrec.id (Primrec.ite hmod hdiv Primrec.id)
  refine (Primrec.nat_rec' Computability.primrec_int_natAbs
    (Primrec.id.pair (Primrec.const 0)) (hstep.comp (Primrec.snd.comp Primrec.snd)).to₂).of_eq
    fun c ↦ ?_
  rw [nFreePart_def]
  induction c.natAbs with
  | zero => rfl
  | succ k ih =>
    rw [nFreePartAux_succ, ← ih]

private lemma primrec_list_any {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α → β → Bool} (hf : Primrec f) (hp : Primrec₂ p) :
    Primrec fun a ↦ (f a).any (p a) := by
  refine (Primrec.list_foldr hf (Primrec.const false)
    (Primrec.or.comp (hp.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)).to₂).of_eq fun a ↦ ?_
  dsimp only
  induction f a with
  | nil => rfl
  | cons b l ih => simp [List.any_cons, ih]

/-- For each `n : ℤ`, `(A, B, C) ↦ decideExpLinearEq n A B C` is primitive recursive. -/
theorem primrec_decideExpLinearEq (n : ℤ) :
    Primrec fun t : ℤ × ℤ × ℤ ↦ decideExpLinearEq n t.1 t.2.1 t.2.2 := by
  let hA : Primrec fun t : ℤ × ℤ × ℤ ↦ t.1 := Primrec.fst
  let hB : Primrec fun t : ℤ × ℤ × ℤ ↦ t.2.1 := Primrec.fst.comp Primrec.snd
  let hC : Primrec fun t : ℤ × ℤ × ℤ ↦ t.2.2 := Primrec.snd.comp Primrec.snd
  let hrange : Primrec fun t : ℤ × ℤ × ℤ ↦ List.range t.2.1.natAbs :=
    Primrec.list_range.comp (Computability.primrec_int_natAbs.comp hB)
  have hC0_test : Primrec₂ fun t : ℤ × ℤ × ℤ ↦ fun x : ℕ ↦ decide ((t.1 * n ^ x) % t.2.1 = 0) :=
    Primrec₂.mk <| (Primrec.eq.comp
      (primrec₂_int_emod.comp
        (Computability.primrec_int_mul.comp (hA.comp Primrec.fst)
          (primrec₂_int_npow.comp (Primrec.const n) Primrec.snd))
        (hB.comp Primrec.fst))
      (Primrec.const (0 : ℤ))).decide
  have hC0_any : Primrec fun t : ℤ × ℤ × ℤ ↦
      (List.range t.2.1.natAbs).any fun x ↦ decide ((t.1 * n ^ x) % t.2.1 = 0) :=
    primrec_list_any hrange hC0_test
  have hC0_branch : Primrec fun t : ℤ × ℤ × ℤ ↦
      if t.2.1 = 0 then decide (t.1 = 0)
      else (List.range t.2.1.natAbs).any fun x ↦ decide ((t.1 * n ^ x) % t.2.1 = 0) :=
    Primrec.ite (Primrec.eq.comp hB (Primrec.const (0 : ℤ)))
      (Primrec.eq.comp hA (Primrec.const (0 : ℤ))).decide hC0_any
  have hC'_fun : Primrec fun t : ℤ × ℤ × ℤ ↦ (nFreePart n t.2.2).1 :=
    Primrec.fst.comp ((primrec_nFreePart n).comp hC)
  have hA'_fun : Primrec fun t : ℤ × ℤ × ℤ ↦ (nFreePart n t.1).1 :=
    Primrec.fst.comp ((primrec_nFreePart n).comp hA)
  have hB0_nz : Primrec fun t : ℤ × ℤ × ℤ ↦
      if t.1 = 0 then false else decide ((nFreePart n t.1).1 = (nFreePart n t.2.2).1) :=
    Primrec.ite (Primrec.eq.comp hA (Primrec.const (0 : ℤ)))
      (Primrec.const false) (Primrec.eq.comp hA'_fun hC'_fun).decide
  have hinner_test : Primrec₂ fun q : (ℤ × ℤ × ℤ) × ℕ ↦ fun z' : ℕ ↦
      decide ((q.1.1 * n ^ q.2 - (nFreePart n q.1.2.2).1 * n ^ z') % q.1.2.1 = 0) :=
    Primrec₂.mk <| (Primrec.eq.comp
      (primrec₂_int_emod.comp
        (Computability.primrec_int_sub.comp
          (Computability.primrec_int_mul.comp (hA.comp (Primrec.fst.comp Primrec.fst))
            (primrec₂_int_npow.comp (Primrec.const n) (Primrec.snd.comp Primrec.fst)))
          (Computability.primrec_int_mul.comp (hC'_fun.comp (Primrec.fst.comp Primrec.fst))
            (primrec₂_int_npow.comp (Primrec.const n) Primrec.snd)))
        (hB.comp (Primrec.fst.comp Primrec.fst)))
      (Primrec.const (0 : ℤ))).decide
  have hinner_any : Primrec₂ fun t : ℤ × ℤ × ℤ ↦ fun x : ℕ ↦
      (List.range t.2.1.natAbs).any fun z' ↦
        decide ((t.1 * n ^ x - (nFreePart n t.2.2).1 * n ^ z') % t.2.1 = 0) :=
    Primrec₂.mk <| primrec_list_any (hrange.comp Primrec.fst) hinner_test
  have houter_any : Primrec fun t : ℤ × ℤ × ℤ ↦
      (List.range t.2.1.natAbs).any fun x ↦
        (List.range t.2.1.natAbs).any fun z' ↦
          decide ((t.1 * n ^ x - (nFreePart n t.2.2).1 * n ^ z') % t.2.1 = 0) :=
    primrec_list_any hrange hinner_any
  have hCnz_branch : Primrec fun t : ℤ × ℤ × ℤ ↦
      let C' := (nFreePart n t.2.2).1
      if t.2.1 = 0 then
        if t.1 = 0 then false else decide ((nFreePart n t.1).1 = C')
      else
        (List.range t.2.1.natAbs).any fun x ↦
          (List.range t.2.1.natAbs).any fun z' ↦ decide ((t.1 * n ^ x - C' * n ^ z') % t.2.1 = 0) :=
    Primrec.ite (Primrec.eq.comp hB (Primrec.const (0 : ℤ))) hB0_nz houter_any
  have hBunit : PrimrecPred fun t : ℤ × ℤ × ℤ ↦ t.2.1 = 1 ∨ t.2.1 = -1 :=
    (Primrec.eq.comp hB (Primrec.const (1 : ℤ))).or
      (Primrec.eq.comp hB (Primrec.const (-1 : ℤ)))
  have hC0 : PrimrecPred fun t : ℤ × ℤ × ℤ ↦ t.2.2 = 0 :=
    Primrec.eq.comp hC (Primrec.const (0 : ℤ))
  exact (Primrec.ite hBunit (Primrec.const true)
    (Primrec.ite hC0 hC0_branch hCnz_branch)).of_eq fun ⟨A, B, C⟩ ↦
    (decideExpLinearEq_def n A B C).symm

private lemma int_emod_eq_zero_iff_zmod {M : ℕ} {B u : ℤ} (hM : (M : ℤ) = B ∨ (M : ℤ) = -B) :
    u % B = 0 ↔ (u : ZMod M) = 0 := by
  rw [← Int.dvd_iff_emod_eq_zero, ZMod.intCast_zmod_eq_zero_iff_dvd]
  rcases hM with h | h
  · rw [h]
  · rw [← neg_dvd, ← h]

/-- Soundness and completeness of `Papers.arxiv_2602_11031.decideExpLinearEq`: for `|n| ≥ 2`,
`decideExpLinearEq n A B C = true` iff `A * n^x + B * y = C * n^z` admits a solution `(x : ℕ)`
and `(y z : ℤ)`. -/
theorem decideExpLinearEq_eq_true_iff {n A B C : ℤ} (hn0 : n ≠ 0) (hn1 : n ≠ 1) (hnm1 : n ≠ -1) :
    decideExpLinearEq n A B C = true ↔
      ∃ (x : ℕ) (y z : ℤ),
        (A : ℚ) * (n : ℚ) ^ (x : ℤ) + (B : ℚ) * (y : ℚ) = (C : ℚ) * (n : ℚ) ^ z := by
  rw [decideExpLinearEq_def]
  by_cases hBunit : B = 1 ∨ B = -1
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hBunit h]
    simp only [true_iff]
    rcases hBunit with rfl | rfl
    · exact ⟨0, C - A, 0, by simp⟩
    · exact ⟨0, A - C, 0, by simp⟩
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hBunit]
    by_cases hC0 : C = 0
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hC0 h, hC0]
      simp only [Int.cast_zero, zero_mul]
      rw [exists_diophantine_zero_iff_nat n A B]
      by_cases hB0 : B = 0
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hB0 h, hB0]
        simp only [zero_mul, add_zero, mul_eq_zero, decide_eq_true_eq]
        constructor
        · rintro rfl; exact ⟨0, 0, Or.inl rfl⟩
        · rintro ⟨x, _, hAx | hnx⟩
          · exact hAx
          · exact absurd hnx (pow_ne_zero x hn0)
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hB0]
        let M := B.natAbs
        have hM_ne : M ≠ 0 := Int.natAbs_ne_zero.mpr hB0
        have : NeZero M := ⟨hM_ne⟩
        have hM_eq : (M : ℤ) = B ∨ (M : ℤ) = -B :=
          (Int.natAbs_eq B).imp (fun h ↦ h.symm) (fun h ↦ by linarith)
        simp only [List.any_eq_true, List.mem_range, decide_eq_true_eq]
        constructor
        · rintro ⟨x, _, hmod⟩
          obtain ⟨y, hy⟩ := Int.dvd_of_emod_eq_zero hmod
          exact ⟨x, -y, by linarith⟩
        · rintro ⟨x, y, hxy⟩
          have hzmod : ((A * n ^ x : ℤ) : ZMod M) = 0 := by
            rw [← int_emod_eq_zero_iff_zmod hM_eq, ← Int.dvd_iff_emod_eq_zero]
            exact ⟨-y, by linarith⟩
          push_cast at hzmod
          obtain ⟨r, hrM, hpow⟩ := exists_lt_pow_eq_zmod (n : ZMod M) x
          rw [hpow] at hzmod
          refine ⟨r, hrM, (int_emod_eq_zero_iff_zmod hM_eq).mpr ?_⟩
          simpa using hzmod
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hC0]
      obtain ⟨hprodC, hndvdC⟩ := nFreePart_spec hn0 hn1 hnm1 hC0
      rw [exists_diophantine_ne_zero_iff_nat hn0 hprodC hndvdC]
      set C' := (nFreePart n C).1
      have hC'_ne : C' ≠ 0 := by
        intro h0
        rw [h0, zero_mul] at hprodC
        exact hC0 hprodC
      by_cases hB0 : B = 0
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hB0 h, hB0]
        simp only [zero_mul, add_zero]
        by_cases hA0 : A = 0
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hA0 h, hA0]
          simp only [zero_mul, Bool.false_eq_true, false_iff, not_exists]
          intro x z' _ h0
          exact mul_ne_zero hC'_ne (pow_ne_zero z' hn0) h0.symm
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hA0]
          obtain ⟨hprodA, hndvdA⟩ := nFreePart_spec hn0 hn1 hnm1 hA0
          set A' := (nFreePart n A).1
          set t := (nFreePart n A).2
          rw [decide_eq_true_eq]
          constructor
          · intro hAC
            refine ⟨0, t, 0, ?_⟩
            rw [pow_zero, mul_one, ← hAC, hprodA]
          · rintro ⟨x, z', _, heq⟩
            rw [hprodA, mul_assoc, ← pow_add] at heq
            rcases lt_trichotomy (t + x) z' with hlt | heqp | hgt
            · exfalso
              have hk : 1 ≤ z' - (t + x) := by omega
              have hz_eq : z' = (z' - (t + x)) + (t + x) := by omega
              conv_rhs at heq => rw [hz_eq, pow_add, ← mul_assoc]
              have hcancel := mul_right_cancel₀ (pow_ne_zero (t + x) hn0) heq
              have hdvd_pow : n ∣ n ^ (z' - (t + x)) := dvd_pow_self n (by omega)
              exact hndvdA (hcancel ▸ dvd_mul_of_dvd_right hdvd_pow C')
            · rw [heqp] at heq
              exact mul_right_cancel₀ (pow_ne_zero z' hn0) heq
            · exfalso
              have hk : 1 ≤ (t + x) - z' := by omega
              have htx_eq : t + x = ((t + x) - z') + z' := by omega
              conv_lhs at heq => rw [htx_eq, pow_add, ← mul_assoc]
              have hcancel := mul_right_cancel₀ (pow_ne_zero z' hn0) heq
              have hdvd_pow : n ∣ n ^ ((t + x) - z') := dvd_pow_self n (by omega)
              exact hndvdC (hcancel.symm ▸ dvd_mul_of_dvd_right hdvd_pow A')
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hB0]
        let M := B.natAbs
        have hM_ne : M ≠ 0 := Int.natAbs_ne_zero.mpr hB0
        have : NeZero M := ⟨hM_ne⟩
        have hM_eq : (M : ℤ) = B ∨ (M : ℤ) = -B :=
          (Int.natAbs_eq B).imp (fun h ↦ h.symm) (fun h ↦ by linarith)
        simp only [List.any_eq_true, List.mem_range, decide_eq_true_eq]
        constructor
        · rintro ⟨x, _, z', _, hmod⟩
          obtain ⟨y, hy⟩ := Int.dvd_of_emod_eq_zero hmod
          exact ⟨x, z', -y, by linarith⟩
        · rintro ⟨x, z', y, heq⟩
          have hzmod : ((A * n ^ x - C' * n ^ z' : ℤ) : ZMod M) = 0 := by
            rw [← int_emod_eq_zero_iff_zmod hM_eq, ← Int.dvd_iff_emod_eq_zero]
            exact ⟨-y, by linarith⟩
          push_cast at hzmod
          obtain ⟨rx, hrxM, hpowx⟩ := exists_lt_pow_eq_zmod (n : ZMod M) x
          obtain ⟨rz, hrzM, hpowz⟩ := exists_lt_pow_eq_zmod (n : ZMod M) z'
          rw [hpowx, hpowz] at hzmod
          refine ⟨rx, hrxM, rz, hrzM, (int_emod_eq_zero_iff_zmod hM_eq).mpr ?_⟩
          simpa using hzmod

end DiophantineSolver

end Papers.arxiv_2602_11031

end
