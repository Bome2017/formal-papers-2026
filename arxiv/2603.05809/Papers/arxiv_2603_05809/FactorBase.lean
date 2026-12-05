module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. G. Walsh, "On an elementary method for
   solving $Ax^4-By^2=1$", arXiv:2603.05809, https://arxiv.org/abs/2603.05809v1, DOI:
   https://doi.org/10.7169/facm/251013-23-12. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: P. G. Walsh,
"On an elementary method for solving $Ax^4-By^2=1$", arXiv:2603.05809 (2026-03-06 e-print),
https://arxiv.org/abs/2603.05809v1, DOI: 10.7169/facm/251013-23-12. Original paper copyright
(c) 2026 P. G. Walsh, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See Papers/arxiv_2603_05809/README.md.
-/

public import Mathlib.Data.Int.ModEq
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Papers.arxiv_2603_05809.Sequence

import Mathlib.Tactic.NormNum.Prime

/-!
# Factor Base Elimination Modulo 1680 (`arXiv:2603.05809`, Section 2.1)

This module formalizes the 27-prime factor base `factorBase` and the modular elimination argument
of Section 2.1 (`lines 184–200`), establishing:
- Primality of all 27 primes in `factorBase` and divisibility of the period of $P_k(2) \bmod p$
  by $1680$ for every $p \in \mathrm{FB}$.
- Witness existence (`Papers.arxiv_2603_05809.exists_jacobiSym_factorBase_eq_neg_one_of_odd`):
  for every odd integer $k \in \mathbb{Z}$ with
  $k \bmod 1680 \notin \{1, 3, 837, 839, 841, 843, 1677, 1679\}$, there exists $p \in \mathrm{FB}$
  with $\left(\frac{P_k(2)}{p}\right) = -1$.
- Repaired Proposition 2.1 (`Papers.arxiv_2603_05809.modEq_840_of_odd_of_seqP_eq_sq`): if
  $n \in \mathbb{Z}$ is odd and $P_n(2) = x^2$ for some integer $x$, then
  $n \equiv \pm 1, \pm 3 \pmod{840}$.
- Explicit counterexamples (`Papers.arxiv_2603_05809.even_index_zero_isSquare`,
  `Papers.arxiv_2603_05809.even_index_four_isSquare`,
  `Papers.arxiv_2603_05809.even_index_zero_no_factorBase_witness`,
  `Papers.arxiv_2603_05809.even_index_four_no_factorBase_witness`) demonstrating that the
  `Odd n` restriction is necessary in Proposition 2.1 and in the preceding residue-class claim.

## Source correspondence

- `bumbyness.tex`:
  - Section 2.1 (`lines 186–193`): `Papers.arxiv_2603_05809.factorBase`,
    `Papers.arxiv_2603_05809.prime_of_mem_factorBase`,
    `Papers.arxiv_2603_05809.seqP_add_1680_zmod_eq`,
    `Papers.arxiv_2603_05809.exists_jacobiSym_factorBase_eq_neg_one_of_odd`.
  - Proposition 2.1 (`lines 198–200`, repaired with `Odd n`):
    `Papers.arxiv_2603_05809.modEq_840_of_odd_of_seqP_eq_sq`,
    `Papers.arxiv_2603_05809.even_index_zero_isSquare`,
    `Papers.arxiv_2603_05809.even_index_four_isSquare`.

## Formalization notes

- In `bumbyness.tex` (`arXiv:2603.05809v1`), lines `191–193` and
  Proposition `prop` (lines `198–200`) omit the parity hypothesis `Odd n`, although line `184`
  restricts attention to odd indices. Sixteen even residue classes modulo $1680$ have no $-1$
  witness in `factorBase`, and $P_0(2) = 1 = 1^2$ and $P_4(2) = 49 = 7^2$ satisfy $P_n(2) = x^2$
  with $0, 4 \not\equiv \pm 1, \pm 3 \pmod{840}$.
-/

public section

namespace Papers.arxiv_2603_05809

/-- The 27-prime factor base whose modulo-$p$ periods for $P_k(2)$ divide $1680$. -/
def factorBase : List ℕ :=
  [11, 13, 29, 41, 43, 59, 71, 83, 89, 97, 109, 179, 211, 241, 337, 419, 587,
    673, 881, 1009, 1901, 3361, 3779, 4549, 5881, 8641, 9601]

/-- Definitional unfolding of `Papers.arxiv_2603_05809.factorBase`. -/
lemma factorBase_def :
    factorBase = [11, 13, 29, 41, 43, 59, 71, 83, 89, 97, 109, 179, 211, 241, 337, 419, 587,
      673, 881, 1009, 1901, 3361, 3779, 4549, 5881, 8641, 9601] := by rfl

/-- Every element of `Papers.arxiv_2603_05809.factorBase` is an odd prime (`p ≥ 11`). -/
theorem prime_of_mem_factorBase {p : ℕ} (hp : p ∈ factorBase) : p.Prime := by
  rw [factorBase_def] at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num

/-- Every prime in `Papers.arxiv_2603_05809.factorBase` is at least $11$
(in particular $2 < p$). -/
lemma eleven_le_of_mem_factorBase {p : ℕ} (hp : p ∈ factorBase) : 11 ≤ p := by
  rw [factorBase_def] at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    decide

private def pairMulMod (m : ℕ) (a b : ℕ × ℕ) : ℕ × ℕ :=
  ((a.1 * b.1 + 6 * a.2 * b.2) % m, (a.1 * b.2 + a.2 * b.1) % m)

private def pairPowModAux (m : ℕ) : ℕ → ℕ × ℕ → ℕ → ℕ × ℕ
  | 0, _, _ => (1 % m, 0)
  | fuel + 1, a, e =>
    if e = 0 then (1 % m, 0)
    else
      let half := pairPowModAux m fuel (pairMulMod m a a) (e / 2)
      if e % 2 = 0 then half else pairMulMod m a half

private def pairPowMod (m : ℕ) (a : ℕ × ℕ) (e : ℕ) : ℕ × ℕ :=
  pairPowModAux m 14 a e

private def seqPMod (p k : ℕ) : ℕ :=
  let z := pairPowMod p (5, 2) (k / 2)
  if k % 2 = 0 then z.1 else (z.1 + 2 * z.2) % p

private def natPowModAux (m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1 % m
  | fuel + 1, a, e =>
    if e = 0 then 1 % m
    else
      let half := natPowModAux m fuel ((a * a) % m) (e / 2)
      if e % 2 = 0 then half else (a * half) % m

private def natPowMod (m a e : ℕ) : ℕ :=
  natPowModAux m 14 a e

private lemma pairMulMod_cast (p : ℕ) (a b : ℕ × ℕ) :
    ((pairMulMod p a b).1 : ZMod p) =
        (a.1 : ZMod p) * (b.1 : ZMod p) + 6 * (a.2 : ZMod p) * (b.2 : ZMod p) ∧
      ((pairMulMod p a b).2 : ZMod p) =
        (a.1 : ZMod p) * (b.2 : ZMod p) + (a.2 : ZMod p) * (b.1 : ZMod p) := by
  simp only [pairMulMod, ZMod.natCast_mod]
  push_cast
  exact ⟨rfl, rfl⟩

private lemma pairPowModAux_cast (p fuel : ℕ) :
    ∀ (a : ℕ × ℕ) (z : ℤ√6) (e : ℕ), e < 2 ^ fuel →
      ((a.1 : ZMod p) = (z.re : ZMod p) ∧ (a.2 : ZMod p) = (z.im : ZMod p)) →
      ((pairPowModAux p fuel a e).1 : ZMod p) = ((z ^ e).re : ZMod p) ∧
        ((pairPowModAux p fuel a e).2 : ZMod p) = ((z ^ e).im : ZMod p) := by
  induction fuel with
  | zero =>
    intro a z e he _
    have he0 : e = 0 := by omega
    subst he0
    simp [pairPowModAux]
  | succ fuel ih =>
    intro a z e he ⟨ha1, ha2⟩
    rw [pairPowModAux]
    by_cases he0 : e = 0
    · subst he0
      simp
    · simp only [he0, ↓reduceIte]
      have hsq : ((pairMulMod p a a).1 : ZMod p) = ((z * z).re : ZMod p) ∧
          ((pairMulMod p a a).2 : ZMod p) = ((z * z).im : ZMod p) := by
        have hm := pairMulMod_cast p a a
        simp only [hm.1, hm.2, ha1, ha2, Zsqrtd.re_mul, Zsqrtd.im_mul]
        push_cast
        exact ⟨rfl, rfl⟩
      have he_half : e / 2 < 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        omega
      have hhalf := ih (pairMulMod p a a) (z * z) (e / 2) he_half hsq
      by_cases hmod : e % 2 = 0
      · simp only [hmod, ↓reduceIte]
        have hpow_even : (z * z) ^ (e / 2) = z ^ e := by
          rw [← sq, ← pow_mul, show 2 * (e / 2) = e by omega]
        rw [← hpow_even]
        exact hhalf
      · simp only [hmod, ↓reduceIte]
        have hm := pairMulMod_cast p a (pairPowModAux p fuel (pairMulMod p a a) (e / 2))
        have hpow_odd : z * (z * z) ^ (e / 2) = z ^ e := by
          rw [← sq, ← pow_mul, ← pow_succ', show 2 * (e / 2) + 1 = e by omega]
        rw [← hpow_odd, Zsqrtd.re_mul, Zsqrtd.im_mul]
        push_cast
        rw [hm.1, hm.2, ha1, ha2, hhalf.1, hhalf.2]
        exact ⟨rfl, rfl⟩

private lemma pairPowMod_five_two (p m : ℕ) (hm : m < 16384) :
    ((pairPowMod p (5, 2) m).1 : ZMod p) = ((pellUnitZPow 2 m).re : ZMod p) ∧
      ((pairPowMod p (5, 2) m).2 : ZMod p) = ((pellUnitZPow 2 m).im : ZMod p) := by
  have hcast := pairPowModAux_cast p 14 (5, 2) (pellUnit 2) m hm (by
    rw [re_pellUnit, im_pellUnit]
    norm_num)
  simpa only [pairPowMod, pellUnitZPow_natCast] using hcast

private lemma seqPMod_cast (p k : ℕ) (hk : k < 32768) :
    (seqPMod p k : ZMod p) = (seqP 2 k : ZMod p) := by
  rw [seqPMod, seqP_def]
  have hdiv : ((k : ℤ) / 2) = ((k / 2 : ℕ) : ℤ) := by omega
  have hmod : (k : ℤ) % 2 = 0 ↔ k % 2 = 0 := by omega
  have hp := pairPowMod_five_two p (k / 2) (by omega)
  rw [hdiv]
  by_cases hpar : k % 2 = 0
  · have hkZ : (k : ℤ) % 2 = 0 := hmod.mpr hpar
    simp only [hpar, hkZ, ↓reduceIte]
    exact hp.1
  · have hkZ : (k : ℤ) % 2 ≠ 0 := mt hmod.mp hpar
    simp only [hpar, hkZ, ↓reduceIte, ZMod.natCast_mod]
    push_cast
    rw [hp.1, hp.2]
    norm_num

private lemma natPowModAux_cast (p fuel : ℕ) :
    ∀ a e : ℕ, e < 2 ^ fuel → (natPowModAux p fuel a e : ZMod p) = (a : ZMod p) ^ e := by
  induction fuel with
  | zero =>
    intro a e he
    have he0 : e = 0 := by omega
    subst he0
    simp [natPowModAux]
  | succ fuel ih =>
    intro a e he
    rw [natPowModAux]
    by_cases he0 : e = 0
    · subst he0
      simp
    · simp only [he0, ↓reduceIte]
      have hsq : (((a * a) % p : ℕ) : ZMod p) = (a : ZMod p) * (a : ZMod p) := by
        rw [ZMod.natCast_mod]
        push_cast
        rfl
      have he_half : e / 2 < 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        omega
      have hhalf := ih ((a * a) % p) (e / 2) he_half
      rw [hsq] at hhalf
      by_cases hmod : e % 2 = 0
      · simp only [hmod, ↓reduceIte]
        rw [hhalf, ← sq, ← pow_mul, show 2 * (e / 2) = e by omega]
      · simp only [hmod, ↓reduceIte, ZMod.natCast_mod]
        push_cast
        rw [hhalf, ← sq, ← pow_mul, ← pow_succ', show 2 * (e / 2) + 1 = e by omega]

private lemma natPowMod_cast (p a e : ℕ) (he : e < 16384) :
    (natPowMod p a e : ZMod p) = (a : ZMod p) ^ e :=
  natPowModAux_cast p 14 a e he

private lemma period_840_all_fb :
    factorBase.all (fun p ↦ pairPowMod p (5, 2) 840 == (1, 0)) = true := by
  decide

private lemma pellUnitZPow_840_zmod_eq_one {p : ℕ} (hp : p ∈ factorBase) :
    ((pellUnitZPow 2 840).re : ZMod p) = 1 ∧ ((pellUnitZPow 2 840).im : ZMod p) = 0 := by
  have hcheck : pairPowMod p (5, 2) 840 = (1, 0) := by
    have hall := List.all_eq_true.mp period_840_all_fb p hp
    exact beq_iff_eq.mp hall
  have hcast := pairPowMod_five_two p 840 (by decide)
  change ((pairPowMod p (5, 2) 840).1 : ZMod p) = ((pellUnitZPow 2 (840 : ℕ)).re : ZMod p) ∧
    ((pairPowMod p (5, 2) 840).2 : ZMod p) = ((pellUnitZPow 2 (840 : ℕ)).im : ZMod p) at hcast
  rw [hcheck] at hcast
  exact ⟨by simpa using hcast.1.symm, by simpa using hcast.2.symm⟩

private lemma pellUnitZPow_add_840_mul_zmod {p : ℕ} (hp : p ∈ factorBase) (m q : ℤ) :
    ((pellUnitZPow 2 (m + 840 * q)).re : ZMod p) = ((pellUnitZPow 2 m).re : ZMod p) ∧
      ((pellUnitZPow 2 (m + 840 * q)).im : ZMod p) = ((pellUnitZPow 2 m).im : ZMod p) := by
  obtain ⟨hre840, him840⟩ := pellUnitZPow_840_zmod_eq_one hp
  have hstep : ∀ z : ℤ,
      ((pellUnitZPow 2 (z + 840)).re : ZMod p) = ((pellUnitZPow 2 z).re : ZMod p) ∧
        ((pellUnitZPow 2 (z + 840)).im : ZMod p) = ((pellUnitZPow 2 z).im : ZMod p) := by
    intro z
    rw [pellUnitZPow_add, Zsqrtd.re_mul, Zsqrtd.im_mul]
    push_cast
    rw [hre840, him840]
    exact ⟨by ring, by ring⟩
  induction q using Int.induction_on with
  | zero => simp
  | succ j ih =>
    rw [show m + 840 * (j + 1) = (m + 840 * j) + 840 by ring]
    exact ⟨(hstep _).1.trans ih.1, (hstep _).2.trans ih.2⟩
  | pred j ih =>
    have hs := hstep (m + 840 * (-j - 1))
    rw [show m + 840 * (-j - 1) + 840 = m + 840 * (-j) by ring] at hs
    exact ⟨hs.1.symm.trans ih.1, hs.2.symm.trans ih.2⟩

/-- Periodicity of $P_k(2) \bmod p$: for every prime $p \in \mathrm{FB}$ and $k \in \mathbb{Z}$,
$P_{k + 1680}(2) \equiv P_k(2) \pmod p$. -/
theorem seqP_add_1680_zmod_eq {p : ℕ} (hp : p ∈ factorBase) (k : ℤ) :
    (seqP 2 (k + 1680) : ZMod p) = (seqP 2 k : ZMod p) := by
  rw [seqP_def, seqP_def]
  have hdiv : (k + 1680) / 2 = k / 2 + 840 := by omega
  have hmod : (k + 1680) % 2 = k % 2 := by omega
  have hper := pellUnitZPow_add_840_mul_zmod hp (k / 2) 1
  rw [mul_one] at hper
  rw [hdiv, hmod]
  split_ifs
  · exact hper.1
  · push_cast; rw [hper.1, hper.2]

private lemma seqP_zmod_eq_seqPMod {p : ℕ} (hp : p ∈ factorBase) (k : ℤ) :
    (seqP 2 k : ZMod p) = (seqPMod p (k % 1680).toNat : ZMod p) := by
  have hmod_nonneg : 0 ≤ k % 1680 := Int.emod_nonneg k (by decide)
  have hmod_lt : k % 1680 < 1680 := Int.emod_lt_of_pos k (by decide)
  have hdiv : k / 2 = (k % 1680) / 2 + 840 * (k / 1680) := by omega
  have hpar : k % 2 = (k % 1680) % 2 := by omega
  have hper := pellUnitZPow_add_840_mul_zmod hp ((k % 1680) / 2) (k / 1680)
  have hrem : (seqP 2 k : ZMod p) = (seqP 2 (k % 1680) : ZMod p) := by
    rw [seqP_def, seqP_def, hdiv, hpar]
    split_ifs
    · exact hper.1
    · push_cast; rw [hper.1, hper.2]
  have hto : ((k % 1680).toNat : ℤ) = k % 1680 := Int.toNat_of_nonneg hmod_nonneg
  have hcast := seqPMod_cast p (k % 1680).toNat (by omega)
  rw [hto] at hcast
  exact hrem.trans hcast.symm

private def hasFBWitness (r : ℕ) : Bool :=
  factorBase.any fun p ↦ natPowMod p (seqPMod p r) (p / 2) == p - 1

private def checkOddBlock (offset : ℕ) : Bool :=
  (List.range 168).all fun m ↦
    let r := 2 * (offset + m) + 1
    r == 1 || r == 3 || r == 837 || r == 839 || r == 841 || r == 843 ||
      r == 1677 || r == 1679 || hasFBWitness r

private lemma checkOddBlock_0 : checkOddBlock 0 = true := by decide
private lemma checkOddBlock_168 : checkOddBlock 168 = true := by decide
private lemma checkOddBlock_336 : checkOddBlock 336 = true := by decide
private lemma checkOddBlock_504 : checkOddBlock 504 = true := by decide
private lemma checkOddBlock_672 : checkOddBlock 672 = true := by decide

private lemma hasFBWitness_of_odd_lt_1680 {r : ℕ} (hr_odd : r % 2 = 1) (hr_lt : r < 1680)
    (hr_not : r ∉ ([1, 3, 837, 839, 841, 843, 1677, 1679] : List ℕ)) :
    hasFBWitness r = true := by
  let q := r / 2
  have hblock : ∀ offset : ℕ, checkOddBlock offset = true →
      offset ≤ q → q < offset + 168 → hasFBWitness r = true := by
    intro offset hblk hlo hhi
    have hm_mem : q - offset ∈ List.range 168 := List.mem_range.mpr (by omega)
    have hres := List.all_eq_true.mp hblk (q - offset) hm_mem
    have hr_offset : 2 * (offset + (q - offset)) + 1 = r := by omega
    simp only [hr_offset, Bool.or_eq_true, beq_iff_eq] at hres
    rcases hres with (((((((h | h) | h) | h) | h) | h) | h) | h) | h <;>
      first
      | exact h
      | exact absurd (by simp [h] : r ∈ [1, 3, 837, 839, 841, 843, 1677, 1679]) hr_not
  by_cases h0 : q < 168
  · exact hblock 0 checkOddBlock_0 (Nat.zero_le q) h0
  · by_cases h1 : q < 336
    · exact hblock 168 checkOddBlock_168 (by omega) h1
    · by_cases h2 : q < 504
      · exact hblock 336 checkOddBlock_336 (by omega) h2
      · by_cases h3 : q < 672
        · exact hblock 504 checkOddBlock_504 (by omega) h3
        · exact hblock 672 checkOddBlock_672 (by omega) (by omega)

private lemma jacobiSym_eq_neg_one_of_natPowMod {p a : ℕ} (hp : p.Prime) (hp11 : 11 ≤ p)
    (hp_lt : p / 2 < 16384) (hpow : natPowMod p a (p / 2) = p - 1) :
    jacobiSym (a : ℤ) p = -1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hzmod : (jacobiSym (a : ℤ) p : ZMod p) = -1 := by
    rw [← jacobiSym.legendreSym.to_jacobiSym, legendreSym.eq_pow]
    have hnat : ((a : ℤ) : ZMod p) ^ (p / 2) = (natPowMod p a (p / 2) : ZMod p) := by
      simpa using (natPowMod_cast p a (p / 2) hp_lt).symm
    rw [hnat, hpow, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one, ZMod.natCast_self, zero_sub]
  rcases jacobiSym.trichotomy (a : ℤ) p with h | h | h
  · exfalso
    rw [h, Int.cast_zero] at hzmod
    exact (neg_ne_zero.mpr (one_ne_zero' (ZMod p))) hzmod.symm
  · exfalso
    rw [h, Int.cast_one] at hzmod
    have h2 : ((2 : ℕ) : ZMod p) = 0 := by
      push_cast
      linear_combination hzmod
    have h2dvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) h2dvd
    omega
  · exact h

private lemma lt_16384_div_two_of_mem_factorBase {p : ℕ} (hp : p ∈ factorBase) :
    p / 2 < 16384 := by
  rw [factorBase_def] at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    decide

/-- Factor base elimination for odd indices: for every odd integer $k \in \mathbb{Z}$ with
$k \bmod 1680 \notin \{1, 3, 837, 839, 841, 843, 1677, 1679\}$, there exists a prime
$p \in \mathrm{FB}$ such that $\left(\frac{P_k(2)}{p}\right) = -1$. -/
theorem exists_jacobiSym_factorBase_eq_neg_one_of_odd {k : ℤ} (hk : Odd k)
    (hnot : k % 1680 ∉ ([1, 3, 837, 839, 841, 843, 1677, 1679] : List ℤ)) :
    ∃ p ∈ factorBase, jacobiSym (seqP 2 k) p = -1 := by
  let r : ℕ := (k % 1680).toNat
  have hr_ge : 0 ≤ k % 1680 := Int.emod_nonneg k (by decide)
  have hr_lt_Z : k % 1680 < 1680 := Int.emod_lt_of_pos k (by decide)
  have hr_cast : (r : ℤ) = k % 1680 := Int.toNat_of_nonneg hr_ge
  have hr_lt : r < 1680 := by omega
  have hk_odd_mod : (k % 1680) % 2 = 1 := by
    rcases hk with ⟨m, rfl⟩
    omega
  have hr_odd : r % 2 = 1 := by omega
  have hr_not : r ∉ ([1, 3, 837, 839, 841, 843, 1677, 1679] : List ℕ) := by
    intro hmem
    apply hnot
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem ⊢
    rcases hmem with h | h | h | h | h | h | h | h <;> omega
  have hw := hasFBWitness_of_odd_lt_1680 hr_odd hr_lt hr_not
  rw [hasFBWitness, List.any_eq_true] at hw
  obtain ⟨p, hp_mem, hp_pow⟩ := hw
  have hp_prime : p.Prime := prime_of_mem_factorBase hp_mem
  have hp_11 : 11 ≤ p := eleven_le_of_mem_factorBase hp_mem
  have hp_lt : p / 2 < 16384 := lt_16384_div_two_of_mem_factorBase hp_mem
  have hpow_eq : natPowMod p (seqPMod p r) (p / 2) = p - 1 := beq_iff_eq.mp hp_pow
  refine ⟨p, hp_mem, ?_⟩
  have hzmod : (seqP 2 k : ZMod p) = ((seqPMod p r : ℤ) : ZMod p) := by
    simpa using seqP_zmod_eq_seqPMod hp_mem k
  have hmod_eq : seqP 2 k % (p : ℤ) = (seqPMod p r : ℤ) % (p : ℤ) :=
    (ZMod.intCast_eq_intCast_iff (seqP 2 k) (seqPMod p r : ℤ) p).mp hzmod
  rw [jacobiSym.mod_left' hmod_eq]
  exact jacobiSym_eq_neg_one_of_natPowMod hp_prime hp_11 hp_lt hpow_eq

/-- Congruence-class restriction for odd square indices: if $n \in \mathbb{Z}$ is odd and
$P_n(2) = x^2$ for some integer $x$, then $n \equiv \pm 1, \pm 3 \pmod{840}$. -/
theorem modEq_840_of_odd_of_seqP_eq_sq {n x : ℤ} (hn : Odd n) (hsq : seqP 2 n = x ^ 2) :
    n ≡ 1 [ZMOD 840] ∨ n ≡ -1 [ZMOD 840] ∨ n ≡ 3 [ZMOD 840] ∨ n ≡ -3 [ZMOD 840] := by
  by_contra! hnot
  have hnot_list : n % 1680 ∉ ([1, 3, 837, 839, 841, 843, 1677, 1679] : List ℤ) := by
    intro hmem
    have hmod840 : n % 840 = (n % 1680) % 840 := by omega
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h | h | h | h | h | h | h | h
    · exact hnot.1 (by change n % 840 = 1 % 840; omega)
    · exact hnot.2.2.1 (by change n % 840 = 3 % 840; omega)
    · exact hnot.2.2.2 (by change n % 840 = (-3 : ℤ) % 840; omega)
    · exact hnot.2.1 (by change n % 840 = (-1 : ℤ) % 840; omega)
    · exact hnot.1 (by change n % 840 = 1 % 840; omega)
    · exact hnot.2.2.1 (by change n % 840 = 3 % 840; omega)
    · exact hnot.2.2.2 (by change n % 840 = (-3 : ℤ) % 840; omega)
    · exact hnot.2.1 (by change n % 840 = (-1 : ℤ) % 840; omega)
  obtain ⟨p, _, hp_jac⟩ := exists_jacobiSym_factorBase_eq_neg_one_of_odd hn hnot_list
  have hnsq := ZMod.nonsquare_of_jacobiSym_eq_neg_one hp_jac
  apply hnsq
  refine ⟨(x : ZMod p), ?_⟩
  rw [hsq]
  push_cast
  ring

/-- Counterexample ($n = 0$, $x = 1$) showing necessity of the `Odd n` hypothesis:
$P_0(2) = 1^2$ while $0 \not\equiv \pm 1, \pm 3 \pmod{840}$. -/
theorem even_index_zero_isSquare :
    seqP 2 0 = (1 : ℤ) ^ 2 ∧
      ¬ (0 ≡ 1 [ZMOD 840] ∨ 0 ≡ -1 [ZMOD 840] ∨ 0 ≡ 3 [ZMOD 840] ∨ 0 ≡ -3 [ZMOD 840]) := by
  refine ⟨by norm_num, ?_⟩
  rintro (h | h | h | h) <;> rw [Int.ModEq] at h <;> omega

/-- Counterexample ($n = 4$, $x = 7$) showing necessity of the `Odd n` hypothesis:
$P_4(2) = 7^2$ while $4 \not\equiv \pm 1, \pm 3 \pmod{840}$. -/
theorem even_index_four_isSquare :
    seqP 2 4 = (7 : ℤ) ^ 2 ∧
      ¬ (4 ≡ 1 [ZMOD 840] ∨ 4 ≡ -1 [ZMOD 840] ∨ 4 ≡ 3 [ZMOD 840] ∨ 4 ≡ -3 [ZMOD 840]) := by
  refine ⟨by rw [seqP_two_four]; norm_num, ?_⟩
  rintro (h | h | h | h) <;> rw [Int.ModEq] at h <;> omega

/-- Counterexample ($k = 0$) showing that no prime in `Papers.arxiv_2603_05809.factorBase`
satisfies $\left(\frac{P_0(2)}{p}\right) = -1$. -/
theorem even_index_zero_no_factorBase_witness :
    ∀ p ∈ factorBase, jacobiSym (seqP 2 0) p ≠ -1 := by
  intro p _
  rw [seqP_zero, jacobiSym.one_left]
  omega

/-- Counterexample ($k = 4$) showing that no prime in `Papers.arxiv_2603_05809.factorBase`
satisfies $\left(\frac{P_4(2)}{p}\right) = -1$. -/
theorem even_index_four_no_factorBase_witness :
    ∀ p ∈ factorBase, jacobiSym (seqP 2 4) p ≠ -1 := by
  intro p _
  rw [seqP_two_four, show (49 : ℤ) = 7 ^ 2 by norm_num, jacobiSym.pow_left]
  rcases jacobiSym.trichotomy 7 p with h | h | h <;> rw [h] <;> decide

end Papers.arxiv_2603_05809
