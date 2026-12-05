module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Fornal, Yu-Chen Sun, "On the problem of
   large gcd for disjoint residue classes", arXiv:2607.24655, https://arxiv.org/abs/2607.24655.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_24655.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Misc

import Mathlib.Data.Nat.Factorization.PrimePow

/-!
# Key Structural Lemma for the Colored Complete Graph

This module defines the exceptional vertex subsets `exceptionalSetFor` inside
`maximalDivisorVertices`, proves the prime-counting cardinality upper bound `ω(m) + 1`,
establishes coprimality of the relative edge-color quotients outside the exceptional sets, and
proves the greedy block decomposition bound `relative_structural_decomposition` together with
its division form `relative_structural_decomposition_div`. All results are proved under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2607_24655.exceptionalSetFor`: exceptional subset of `maximalDivisorVertices`
  with respect to a second divisor parameter.
- `Papers.arxiv_2607_24655.card_exceptionalSetFor_le`: upper bound `ω(m) + 1` on the size of
  the exceptional set.
- `Papers.arxiv_2607_24655.coprime_edgeQuot_div_gcd_right`,
  `Papers.arxiv_2607_24655.coprime_edgeQuot_div_gcd_left`,
  `Papers.arxiv_2607_24655.coprime_edgeQuot_of_ne`: coprimality of relative edge-color
  multipliers outside the exceptional sets.
- `Papers.arxiv_2607_24655.relative_structural_decomposition`,
  `Papers.arxiv_2607_24655.relative_structural_decomposition_div`: main structural dichotomy
  relating vertex weights and incident off-color edge degrees.
-/

public section

namespace Papers.arxiv_2607_24655

section ExceptionalSet

/-- Exceptional subset of `maximalDivisorVertices f d n` relative to `m`. It is empty when
`n = m`, and otherwise consists of the intersection `K_n ∩ K_m` together with those vertices
`v ∈ K_n` whose modulus has strictly larger `p`-adic valuation than `n` at some prime `p ∣ m`
with `v_p(n) < v_p(m)`. -/
def exceptionalSetFor {k : ℕ} (f : Fin k → Int.CongruenceClass) (d n m : ℕ) : Finset (Fin k) :=
  if n = m then ∅
  else
    (maximalDivisorVertices f d n ∩ maximalDivisorVertices f d m) ∪
      (maximalDivisorVertices f d n).filter fun v ↦
        ∃ p ∈ m.primeFactors,
          padicValNat p n < padicValNat p m ∧ padicValNat p n < padicValNat p (f v).modulus

/-- Definitional equality for `exceptionalSetFor`. -/
theorem exceptionalSetFor_def {k : ℕ} (f : Fin k → Int.CongruenceClass) (d n m : ℕ) :
    exceptionalSetFor f d n m =
      if n = m then ∅
      else
        (maximalDivisorVertices f d n ∩ maximalDivisorVertices f d m) ∪
          (maximalDivisorVertices f d n).filter fun v ↦
            ∃ p ∈ m.primeFactors,
              padicValNat p n < padicValNat p m ∧
                padicValNat p n < padicValNat p (f v).modulus := by
  rw [exceptionalSetFor]

/-- When `n = m`, `exceptionalSetFor f d n n` is empty. -/
@[simp]
theorem exceptionalSetFor_self {k : ℕ} (f : Fin k → Int.CongruenceClass) (d n : ℕ) :
    exceptionalSetFor f d n n = ∅ := by
  simp [exceptionalSetFor_def]

/-- Simplified expression for `exceptionalSetFor f d n m` when `n ≠ m`. -/
theorem exceptionalSetFor_of_ne {k : ℕ} (f : Fin k → Int.CongruenceClass) {d n m : ℕ}
    (hnm : n ≠ m) :
    exceptionalSetFor f d n m =
      (maximalDivisorVertices f d n ∩ maximalDivisorVertices f d m) ∪
        (maximalDivisorVertices f d n).filter fun v ↦
          ∃ p ∈ m.primeFactors,
            padicValNat p n < padicValNat p m ∧
              padicValNat p n < padicValNat p (f v).modulus := by
  rw [exceptionalSetFor_def, ite_eq_right_iff.mpr fun h ↦ absurd h hnm]

/-- `exceptionalSetFor f d n m` is a subset of `maximalDivisorVertices f d n`. -/
theorem exceptionalSetFor_subset {k : ℕ} (f : Fin k → Int.CongruenceClass) (d n m : ℕ) :
    exceptionalSetFor f d n m ⊆ maximalDivisorVertices f d n := by
  rw [exceptionalSetFor_def]
  split_ifs
  · exact Finset.empty_subset _
  · exact Finset.union_subset Finset.inter_subset_left (Finset.filter_subset _ _)

/-- Membership characterization for `exceptionalSetFor f d n m` when `n ≠ m`. -/
theorem mem_exceptionalSetFor_of_ne {k : ℕ} {f : Fin k → Int.CongruenceClass} {d n m : ℕ}
    (hnm : n ≠ m) {v : Fin k} :
    v ∈ exceptionalSetFor f d n m ↔
      v ∈ maximalDivisorVertices f d n ∧
        (v ∈ maximalDivisorVertices f d m ∨
          ∃ p ∈ m.primeFactors,
            padicValNat p n < padicValNat p m ∧
              padicValNat p n < padicValNat p (f v).modulus) := by
  rw [exceptionalSetFor_of_ne f hnm, Finset.mem_union, Finset.mem_inter, Finset.mem_filter]
  tauto

private lemma padicValNat_eq_factorization {p n : ℕ} (hp : p.Prime) :
    padicValNat p n = n.factorization p := by
  rw [Nat.padicValNat_def, Nat.multiplicity_eq_factorization hp]

private lemma card_maximalDivisorVertices_inter_le_one {k : ℕ}
    (f : Fin k → Int.CongruenceClass) (hpos : ∀ v : Fin k, 0 < (f v).modulus) {d : ℕ}
    (hgcd : ∀ v₁ v₂ : Fin k, v₁ ≠ v₂ → Nat.gcd (f v₁).modulus (f v₂).modulus ≤ d)
    {n m : ℕ} (hn1 : 1 ≤ n) (hm1 : 1 ≤ m) (hnm : n ≠ m) :
    (maximalDivisorVertices f d n ∩ maximalDivisorVertices f d m).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro v₁ hv₁ v₂ hv₂
  by_contra hne
  rcases Finset.mem_inter.mp hv₁ with ⟨hv₁n, hv₁m⟩
  rcases Finset.mem_inter.mp hv₂ with ⟨hv₂n, hv₂m⟩
  have hlcm₁ : Nat.lcm n m ∣ (f v₁).modulus :=
    Nat.lcm_dvd (mem_maximalDivisorVertices.mp hv₁n).1 (mem_maximalDivisorVertices.mp hv₁m).1
  have hlcm₂ : Nat.lcm n m ∣ (f v₂).modulus :=
    Nat.lcm_dvd (mem_maximalDivisorVertices.mp hv₂n).1 (mem_maximalDivisorVertices.mp hv₂m).1
  have hlcm_gcd : Nat.lcm n m ∣ Nat.gcd (f v₁).modulus (f v₂).modulus :=
    Nat.dvd_gcd hlcm₁ hlcm₂
  have hgcd_pos : 0 < Nat.gcd (f v₁).modulus (f v₂).modulus :=
    Nat.gcd_pos_of_pos_left _ (hpos v₁)
  have hlcm_le : Nat.lcm n m ≤ d :=
    le_trans (Nat.le_of_dvd hgcd_pos hlcm_gcd) (hgcd v₁ v₂ hne)
  have hlcm_pos : 1 ≤ Nat.lcm n m := Nat.lcm_pos (by omega) (by omega)
  have hlcm_Icc : Nat.lcm n m ∈ Finset.Icc 1 d := Finset.mem_Icc.mpr ⟨hlcm_pos, hlcm_le⟩
  have heq_n : Nat.lcm n m = n :=
    ((mem_maximalDivisorVertices_iff_max hn1).mp hv₁n).2 (Nat.lcm n m) hlcm_Icc
      (Nat.dvd_lcm_left n m) hlcm₁
  have heq_m : Nat.lcm n m = m :=
    ((mem_maximalDivisorVertices_iff_max hm1).mp hv₁m).2 (Nat.lcm n m) hlcm_Icc
      (Nat.dvd_lcm_right n m) hlcm₁
  exact hnm (heq_n.symm.trans heq_m)

private lemma card_exceptional_filter_le {k : ℕ} (f : Fin k → Int.CongruenceClass)
    (hpos : ∀ v : Fin k, 0 < (f v).modulus) {d : ℕ}
    (hgcd : ∀ v₁ v₂ : Fin k, v₁ ≠ v₂ → Nat.gcd (f v₁).modulus (f v₂).modulus ≤ d)
    {n m : ℕ} (hn1 : 1 ≤ n) :
    ((maximalDivisorVertices f d n).filter fun v ↦
      ∃ p ∈ m.primeFactors,
        padicValNat p n < padicValNat p m ∧
          padicValNat p n < padicValNat p (f v).modulus).card ≤
      ArithmeticFunction.cardDistinctFactors m := by
  classical
  set B : Finset (Fin k) := (maximalDivisorVertices f d n).filter fun v ↦
    ∃ p ∈ m.primeFactors,
      padicValNat p n < padicValNat p m ∧ padicValNat p n < padicValNat p (f v).modulus
  rw [ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors]
  have hex : ∀ v : Fin k, v ∈ B →
      ∃ p ∈ m.primeFactors,
        padicValNat p n < padicValNat p m ∧ padicValNat p n < padicValNat p (f v).modulus :=
    fun v hv ↦ (Finset.mem_filter.mp hv).2
  let witness : Fin k → ℕ := fun v ↦ if hv : v ∈ B then Classical.choose (hex v hv) else 0
  have hw_eq : ∀ {v : Fin k} (hv : v ∈ B), witness v = Classical.choose (hex v hv) := by
    intro v hv
    dsimp only [witness]
    split_ifs
    rfl
  have hmaps : Set.MapsTo witness (B : Set (Fin k)) (m.primeFactors : Set ℕ) := by
    intro v hv
    rw [Finset.mem_coe, hw_eq hv]
    exact (Classical.choose_spec (hex v hv)).1
  have hinj : Set.InjOn witness (B : Set (Fin k)) := by
    intro v₁ hv₁ v₂ hv₂ hweq
    by_contra hne
    have h₁ : witness v₁ ∈ m.primeFactors ∧
        padicValNat (witness v₁) n < padicValNat (witness v₁) m ∧
        padicValNat (witness v₁) n < padicValNat (witness v₁) (f v₁).modulus := by
      rw [hw_eq hv₁]
      exact Classical.choose_spec (hex v₁ hv₁)
    have h₂ : witness v₂ ∈ m.primeFactors ∧
        padicValNat (witness v₂) n < padicValNat (witness v₂) m ∧
        padicValNat (witness v₂) n < padicValNat (witness v₂) (f v₂).modulus := by
      rw [hw_eq hv₂]
      exact Classical.choose_spec (hex v₂ hv₂)
    set p := witness v₁
    have hp : p.Prime := Nat.prime_of_mem_primeFactors h₁.1
    rw [← hweq] at h₂
    have hv₁n : v₁ ∈ maximalDivisorVertices f d n := (Finset.mem_filter.mp hv₁).1
    have hv₂n : v₂ ∈ maximalDivisorVertices f d n := (Finset.mem_filter.mp hv₂).1
    have hdvd_mul : ∀ v : Fin k, v ∈ maximalDivisorVertices f d n →
        padicValNat p n < padicValNat p (f v).modulus → p * n ∣ (f v).modulus := by
      intro v hv hlt
      have hvn : n ∣ (f v).modulus := (mem_maximalDivisorVertices.mp hv).1
      have hpn0 : p * n ≠ 0 := mul_ne_zero hp.ne_zero (by omega)
      have hv0 : (f v).modulus ≠ 0 := (hpos v).ne'
      rw [← Nat.factorization_prime_le_iff_dvd hpn0 hv0]
      intro q hq
      rw [Nat.factorization_mul hp.ne_zero (by omega)]
      simp only [Finsupp.coe_add, Pi.add_apply]
      by_cases hqp : q = p
      · subst hqp
        rw [hp.factorization_self]
        rw [padicValNat_eq_factorization hp, padicValNat_eq_factorization hp] at hlt
        omega
      · rw [hp.factorization, Finsupp.single_eq_of_ne hqp, zero_add]
        exact (Nat.factorization_le_iff_dvd (by omega) hv0).mpr hvn q
    have hdv₁ : p * n ∣ (f v₁).modulus := hdvd_mul v₁ hv₁n h₁.2.2
    have hdv₂ : p * n ∣ (f v₂).modulus := hdvd_mul v₂ hv₂n h₂.2.2
    have hpn_gcd : p * n ∣ Nat.gcd (f v₁).modulus (f v₂).modulus := Nat.dvd_gcd hdv₁ hdv₂
    have hgcd_pos : 0 < Nat.gcd (f v₁).modulus (f v₂).modulus :=
      Nat.gcd_pos_of_pos_left _ (hpos v₁)
    have hpn_le : p * n ≤ d := le_trans (Nat.le_of_dvd hgcd_pos hpn_gcd) (hgcd v₁ v₂ hne)
    have hp_Icc : p ∈ Finset.Icc 2 (d / n) :=
      Finset.mem_Icc.mpr ⟨hp.two_le, (Nat.le_div_iff_mul_le hn1).mpr hpn_le⟩
    exact (mem_maximalDivisorVertices.mp hv₁n).2 p hp_Icc hdv₁
  exact Finset.card_le_card_of_injOn witness hmaps hinj

/-- Upper bound on the cardinality of `exceptionalSetFor f d n m`: when `1 ≤ n` and `1 ≤ m`,
`|exceptionalSetFor f d n m| ≤ ω(m) + 1`. -/
theorem card_exceptionalSetFor_le {k : ℕ} (f : Fin k → Int.CongruenceClass)
    (hpos : ∀ v : Fin k, 0 < (f v).modulus) {d : ℕ}
    (hgcd : ∀ v₁ v₂ : Fin k, v₁ ≠ v₂ → Nat.gcd (f v₁).modulus (f v₂).modulus ≤ d)
    {n m : ℕ} (hn1 : 1 ≤ n) (hm1 : 1 ≤ m) :
    (exceptionalSetFor f d n m).card ≤ ArithmeticFunction.cardDistinctFactors m + 1 := by
  by_cases hnm : n = m
  · subst hnm
    simp
  · rw [exceptionalSetFor_of_ne f hnm]
    calc
      ((maximalDivisorVertices f d n ∩ maximalDivisorVertices f d m) ∪
          (maximalDivisorVertices f d n).filter fun v ↦
            ∃ p ∈ m.primeFactors,
              padicValNat p n < padicValNat p m ∧
                padicValNat p n < padicValNat p (f v).modulus).card
          ≤ (maximalDivisorVertices f d n ∩ maximalDivisorVertices f d m).card +
            ((maximalDivisorVertices f d n).filter fun v ↦
              ∃ p ∈ m.primeFactors,
                padicValNat p n < padicValNat p m ∧
                  padicValNat p n < padicValNat p (f v).modulus).card :=
        Finset.card_union_le _ _
      _ ≤ 1 + ArithmeticFunction.cardDistinctFactors m :=
        Nat.add_le_add
          (card_maximalDivisorVertices_inter_le_one f hpos hgcd hn1 hm1 hnm)
          (card_exceptional_filter_le f hpos hgcd hn1)
      _ = ArithmeticFunction.cardDistinctFactors m + 1 := Nat.add_comm _ _

end ExceptionalSet

section CoprimalityLemmas

/-- Whenever `n ∣ (f v).modulus` and `m ∣ (f w).modulus`, the relative edge multiplier
`e = gcd((f v).modulus, (f w).modulus) / gcd(m, n)` satisfies
`e * gcd(m, n) = gcd((f v).modulus, (f w).modulus)`. -/
theorem gcd_div_gcd_mul_gcd_eq {k : ℕ} {f : Fin k → Int.CongruenceClass} {m n : ℕ}
    {v w : Fin k} (hv : n ∣ (f v).modulus) (hw : m ∣ (f w).modulus) :
    (Nat.gcd (f v).modulus (f w).modulus / Nat.gcd m n) * Nat.gcd m n =
      Nat.gcd (f v).modulus (f w).modulus :=
  Nat.div_mul_cancel (Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_right m n) hv)
    (dvd_trans (Nat.gcd_dvd_left m n) hw))

/-- For `v ∈ K_n` and `w ∈ K_m \ S_m` with `m ≠ n`, the edge multiplier
`gcd((f v).modulus, (f w).modulus) / gcd(m, n)` is coprime to `n / gcd(m, n)`. -/
theorem coprime_edgeQuot_div_gcd_right {k : ℕ} (f : Fin k → Int.CongruenceClass)
    (hpos : ∀ x : Fin k, 0 < (f x).modulus) {d m n : ℕ} (hm1 : 1 ≤ m) (hn1 : 1 ≤ n)
    (hmn : m ≠ n) {v w : Fin k} (hv : v ∈ maximalDivisorVertices f d n)
    (hw : w ∈ maximalDivisorVertices f d m \ exceptionalSetFor f d m n) :
    Nat.Coprime (Nat.gcd (f v).modulus (f w).modulus / Nat.gcd m n) (n / Nat.gcd m n) := by
  by_contra hnc
  rcases Finset.mem_sdiff.mp hw with ⟨hwm, hwSm⟩
  set g := Nat.gcd m n
  set e := Nat.gcd (f v).modulus (f w).modulus / g
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_left n (by omega)
  have hngpos : 0 < n / g := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right m n)) hgpos
  have hgcd_ne1 : Nat.gcd e (n / g) ≠ 1 := hnc
  set p := (Nat.gcd e (n / g)).minFac
  have hp : p.Prime := Nat.minFac_prime hgcd_ne1
  have hp_dvd_e : p ∣ e := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left _ _)
  have hp_dvd_ng : p ∣ n / g := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right _ _)
  have hp_dvd_n : p ∣ n := dvd_trans hp_dvd_ng (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right m n))
  have hm0 : m ≠ 0 := by omega
  have hn0 : n ≠ 0 := by omega
  have hng_fac : 1 ≤ (n / g).factorization p :=
    (hp.dvd_iff_one_le_factorization hngpos.ne').mp hp_dvd_ng
  rw [Nat.factorization_div (Nat.gcd_dvd_right m n), Finsupp.coe_tsub, Pi.sub_apply,
    Nat.factorization_gcd hm0 hn0, Finsupp.inf_apply] at hng_fac
  have hmn_lt : m.factorization p < n.factorization p := by omega
  have hg_eq_m : g.factorization p = m.factorization p := by
    rw [Nat.factorization_gcd hm0 hn0, Finsupp.inf_apply]
    omega
  have he_mul : e * g = Nat.gcd (f v).modulus (f w).modulus :=
    gcd_div_gcd_mul_gcd_eq (mem_maximalDivisorVertices.mp hv).1
      (mem_maximalDivisorVertices.mp hwm).1
  have hpg_dvd : p * g ∣ (f w).modulus :=
    dvd_trans (Nat.mul_dvd_mul_right hp_dvd_e g) (he_mul ▸ Nat.gcd_dvd_right _ _)
  have hpg_fac : (p * g).factorization p ≤ (f w).modulus.factorization p :=
    (Nat.factorization_le_iff_dvd (mul_ne_zero hp.ne_zero hgpos.ne') (hpos w).ne').mpr hpg_dvd p
  rw [Nat.factorization_mul hp.ne_zero hgpos.ne', Finsupp.coe_add, Pi.add_apply,
    hp.factorization_self, hg_eq_m] at hpg_fac
  have hmw_lt : m.factorization p < (f w).modulus.factorization p := by omega
  have hw_ex : w ∈ exceptionalSetFor f d m n := by
    rw [mem_exceptionalSetFor_of_ne hmn]
    refine ⟨hwm, Or.inr ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hp_dvd_n, hn0⟩, ?_, ?_⟩⟩
    · rwa [padicValNat_eq_factorization hp, padicValNat_eq_factorization hp]
    · rwa [padicValNat_eq_factorization hp, padicValNat_eq_factorization hp]
  exact hwSm hw_ex

/-- For `v ∈ K_n \ S_n` and `w ∈ K_m` with `m ≠ n`, the edge multiplier
`gcd((f v).modulus, (f w).modulus) / gcd(m, n)` is coprime to `m / gcd(m, n)`. -/
theorem coprime_edgeQuot_div_gcd_left {k : ℕ} (f : Fin k → Int.CongruenceClass)
    (hpos : ∀ x : Fin k, 0 < (f x).modulus) {d m n : ℕ} (hm1 : 1 ≤ m) (hn1 : 1 ≤ n)
    (hmn : m ≠ n) {v w : Fin k}
    (hv : v ∈ maximalDivisorVertices f d n \ exceptionalSetFor f d n m)
    (hw : w ∈ maximalDivisorVertices f d m) :
    Nat.Coprime (Nat.gcd (f v).modulus (f w).modulus / Nat.gcd m n) (m / Nat.gcd m n) := by
  rw [Nat.gcd_comm (f v).modulus (f w).modulus, Nat.gcd_comm m n]
  exact coprime_edgeQuot_div_gcd_right f hpos hn1 hm1 hmn.symm hw hv

/-- For `v ∈ K_n \ S_n` and distinct `w₁, w₂ ∈ K_m \ S_m` (`m ≠ n`), the edge multipliers
`gcd((f v).modulus, (f w₁).modulus) / gcd(m, n)` and
`gcd((f v).modulus, (f w₂).modulus) / gcd(m, n)` are coprime. -/
theorem coprime_edgeQuot_of_ne {k : ℕ} (f : Fin k → Int.CongruenceClass)
    (hpos : ∀ x : Fin k, 0 < (f x).modulus) {d : ℕ}
    (hgcd : ∀ v₁ v₂ : Fin k, v₁ ≠ v₂ → Nat.gcd (f v₁).modulus (f v₂).modulus ≤ d)
    {m n : ℕ} (hm1 : 1 ≤ m) (hn1 : 1 ≤ n) (hmn : m ≠ n) {v w₁ w₂ : Fin k}
    (hv : v ∈ maximalDivisorVertices f d n \ exceptionalSetFor f d n m)
    (hw₁ : w₁ ∈ maximalDivisorVertices f d m \ exceptionalSetFor f d m n)
    (hw₂ : w₂ ∈ maximalDivisorVertices f d m \ exceptionalSetFor f d m n) (hwne : w₁ ≠ w₂) :
    Nat.Coprime (Nat.gcd (f v).modulus (f w₁).modulus / Nat.gcd m n)
      (Nat.gcd (f v).modulus (f w₂).modulus / Nat.gcd m n) := by
  by_contra hnc
  rcases Finset.mem_sdiff.mp hv with ⟨hvK, _⟩
  rcases Finset.mem_sdiff.mp hw₁ with ⟨hw₁K, _⟩
  rcases Finset.mem_sdiff.mp hw₂ with ⟨hw₂K, _⟩
  set g := Nat.gcd m n
  set e₁ := Nat.gcd (f v).modulus (f w₁).modulus / g
  set e₂ := Nat.gcd (f v).modulus (f w₂).modulus / g
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_left n (by omega)
  have he₁_mul : e₁ * g = Nat.gcd (f v).modulus (f w₁).modulus :=
    gcd_div_gcd_mul_gcd_eq (mem_maximalDivisorVertices.mp hvK).1
      (mem_maximalDivisorVertices.mp hw₁K).1
  have he₂_mul : e₂ * g = Nat.gcd (f v).modulus (f w₂).modulus :=
    gcd_div_gcd_mul_gcd_eq (mem_maximalDivisorVertices.mp hvK).1
      (mem_maximalDivisorVertices.mp hw₂K).1
  set p := (Nat.gcd e₁ e₂).minFac
  have hp : p.Prime := Nat.minFac_prime hnc
  have hp_dvd_e₁ : p ∣ e₁ := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left _ _)
  have hp_dvd_e₂ : p ∣ e₂ := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right _ _)
  have hcop_mg : Nat.Coprime e₁ (m / g) :=
    coprime_edgeQuot_div_gcd_left f hpos hm1 hn1 hmn hv hw₁K
  have hndvd_mg : ¬ p ∣ m / g := by
    intro hpmg
    exact hp.not_dvd_one (hcop_mg ▸ Nat.dvd_gcd hp_dvd_e₁ hpmg)
  have hm_le_g : m.factorization p ≤ g.factorization p := by
    have hzero : (m / g).factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hndvd_mg
    rw [Nat.factorization_div (Nat.gcd_dvd_left m n), Finsupp.coe_tsub, Pi.sub_apply] at hzero
    dsimp only [g]
    omega
  have hdvd_pm : ∀ {w : Fin k}, w ∈ maximalDivisorVertices f d m →
      p ∣ Nat.gcd (f v).modulus (f w).modulus / g → p * m ∣ (f w).modulus := by
    intro w hwK hpe
    have hmw : m ∣ (f w).modulus := (mem_maximalDivisorVertices.mp hwK).1
    have hpg_dvd : p * g ∣ (f w).modulus := by
      have hemul : (Nat.gcd (f v).modulus (f w).modulus / g) * g =
          Nat.gcd (f v).modulus (f w).modulus :=
        gcd_div_gcd_mul_gcd_eq (mem_maximalDivisorVertices.mp hvK).1 hmw
      refine dvd_trans (Nat.mul_dvd_mul_right hpe g) ?_
      rw [hemul]
      exact Nat.gcd_dvd_right _ _
    have hpm0 : p * m ≠ 0 := mul_ne_zero hp.ne_zero (by omega)
    have hw0 : (f w).modulus ≠ 0 := (hpos w).ne'
    rw [← Nat.factorization_prime_le_iff_dvd hpm0 hw0]
    intro q hq
    rw [Nat.factorization_mul hp.ne_zero (by omega)]
    simp only [Finsupp.coe_add, Pi.add_apply]
    by_cases hqp : q = p
    · subst hqp
      rw [hp.factorization_self]
      have hpg_fac : (p * g).factorization p ≤ (f w).modulus.factorization p :=
        (Nat.factorization_le_iff_dvd (mul_ne_zero hp.ne_zero hgpos.ne') hw0).mpr hpg_dvd p
      rw [Nat.factorization_mul hp.ne_zero hgpos.ne', Finsupp.coe_add, Pi.add_apply,
        hp.factorization_self] at hpg_fac
      omega
    · rw [hp.factorization, Finsupp.single_eq_of_ne hqp, zero_add]
      exact (Nat.factorization_le_iff_dvd (by omega) hw0).mpr hmw q
  have hdv₁ : p * m ∣ (f w₁).modulus := hdvd_pm hw₁K hp_dvd_e₁
  have hdv₂ : p * m ∣ (f w₂).modulus := hdvd_pm hw₂K hp_dvd_e₂
  have hpm_gcd : p * m ∣ Nat.gcd (f w₁).modulus (f w₂).modulus := Nat.dvd_gcd hdv₁ hdv₂
  have hgcd_pos : 0 < Nat.gcd (f w₁).modulus (f w₂).modulus :=
    Nat.gcd_pos_of_pos_left _ (hpos w₁)
  have hpm_le : p * m ≤ d := le_trans (Nat.le_of_dvd hgcd_pos hpm_gcd) (hgcd w₁ w₂ hwne)
  have hp_Icc : p ∈ Finset.Icc 2 (d / m) :=
    Finset.mem_Icc.mpr ⟨hp.two_le, (Nat.le_div_iff_mul_le hm1).mpr hpm_le⟩
  exact (mem_maximalDivisorVertices.mp hw₁K).2 p hp_Icc hdv₁

end CoprimalityLemmas

section GreedyBlocks

private def greedyPrefix {k : ℕ} (e : Fin k → ℕ) (cap : ℕ) :
    ℕ → List (Fin k) → List (Fin k) × List (Fin k)
  | _, [] => ([], [])
  | acc, x :: xs =>
    if acc * e x ≤ cap then
      let res := greedyPrefix e cap (acc * e x) xs
      (x :: res.1, res.2)
    else
      ([], x :: xs)

private lemma greedyPrefix_append {k : ℕ} (e : Fin k → ℕ) (cap acc : ℕ) (xs : List (Fin k)) :
    (greedyPrefix e cap acc xs).1 ++ (greedyPrefix e cap acc xs).2 = xs := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    dsimp only [greedyPrefix]
    split_ifs
    · simp [ih (acc * e x)]
    · rfl

private lemma greedyPrefix_prod_le {k : ℕ} (e : Fin k → ℕ) (cap acc : ℕ) (xs : List (Fin k))
    (hacc : acc ≤ cap) :
    acc * ((greedyPrefix e cap acc xs).1.map e).prod ≤ cap := by
  induction xs generalizing acc with
  | nil => simpa [greedyPrefix] using hacc
  | cons x xs ih =>
    dsimp only [greedyPrefix]
    split_ifs with h
    · simpa [List.map_cons, List.prod_cons, mul_assoc] using ih (acc * e x) h
    · simpa using hacc

private lemma greedyPrefix_gt_of_cons {k : ℕ} (e : Fin k → ℕ) (cap acc : ℕ)
    (xs : List (Fin k)) {y : Fin k} {ys : List (Fin k)}
    (hrest : (greedyPrefix e cap acc xs).2 = y :: ys) :
    cap < acc * ((greedyPrefix e cap acc xs).1.map e).prod * e y := by
  induction xs generalizing acc with
  | nil => simp [greedyPrefix] at hrest
  | cons x xs ih =>
    by_cases h : acc * e x ≤ cap
    · simp only [greedyPrefix, h, ↓reduceIte] at hrest ⊢
      simpa [List.map_cons, List.prod_cons, mul_assoc] using ih (acc * e x) hrest
    · simp only [greedyPrefix, h, ↓reduceIte] at hrest
      cases hrest
      simpa [greedyPrefix, h] using Nat.lt_of_not_ge h

private def greedyBlocks {k : ℕ} (e : Fin k → ℕ) (cap : ℕ) :
    List (Fin k) → List (List (Fin k))
  | [] => []
  | x :: xs =>
    if e x ≤ cap then
      let res := greedyPrefix e cap (e x) xs
      (x :: res.1) :: greedyBlocks e cap res.2
    else
      [x] :: greedyBlocks e cap xs
termination_by l => l.length
decreasing_by
  · have hlen := congrArg List.length (greedyPrefix_append e cap (e x) xs)
    simp only [List.length_append] at hlen
    simp only [List.length_cons]
    omega
  · simp

private lemma greedyBlocks_flatten {k : ℕ} (e : Fin k → ℕ) (cap : ℕ) (xs : List (Fin k)) :
    (greedyBlocks e cap xs).flatten = xs := by
  induction hlen : xs.length using Nat.strong_induction_on generalizing xs with
  | ind n ih =>
    cases xs with
    | nil => simp [greedyBlocks]
    | cons x xs' =>
      rw [greedyBlocks]
      split_ifs
      · have hcat := greedyPrefix_append e cap (e x) xs'
        have hlt : (greedyPrefix e cap (e x) xs').2.length < n := by
          have := congrArg List.length hcat
          simp only [List.length_append] at this
          simp only [List.length_cons] at hlen
          omega
        simp [List.flatten_cons, ih _ hlt _ rfl, hcat]
      · have hlt : xs'.length < n := by simp only [List.length_cons] at hlen; omega
        simp [List.flatten_cons, ih _ hlt _ rfl]

private lemma greedyBlocks_ne_nil {k : ℕ} (e : Fin k → ℕ) (cap : ℕ) (xs : List (Fin k))
    (hcap : ∀ w ∈ xs, e w ≤ cap) : ∀ B ∈ greedyBlocks e cap xs, B ≠ [] := by
  induction hlen : xs.length using Nat.strong_induction_on generalizing xs with
  | ind n ih =>
    cases xs with
    | nil => simp [greedyBlocks]
    | cons x xs' =>
      intro B hB
      have hx : e x ≤ cap := hcap x List.mem_cons_self
      rw [greedyBlocks, ite_eq_left_iff.mpr (fun h ↦ absurd hx h)] at hB
      rcases List.mem_cons.mp hB with rfl | hB'
      · exact List.cons_ne_nil _ _
      · have hcat := greedyPrefix_append e cap (e x) xs'
        have hlt : (greedyPrefix e cap (e x) xs').2.length < n := by
          have := congrArg List.length hcat
          simp only [List.length_append] at this
          simp only [List.length_cons] at hlen
          omega
        have hcap' : ∀ w ∈ (greedyPrefix e cap (e x) xs').2, e w ≤ cap := by
          intro w hw
          exact hcap w (List.mem_cons_of_mem x (hcat ▸ List.mem_append_right _ hw))
        exact ih _ hlt _ hcap' rfl B hB'

private lemma greedyBlocks_prod_le {k : ℕ} (e : Fin k → ℕ) (cap : ℕ) (xs : List (Fin k))
    (hcap : ∀ w ∈ xs, e w ≤ cap) : ∀ B ∈ greedyBlocks e cap xs, (B.map e).prod ≤ cap := by
  induction hlen : xs.length using Nat.strong_induction_on generalizing xs with
  | ind n ih =>
    cases xs with
    | nil => simp [greedyBlocks]
    | cons x xs' =>
      intro B hB
      have hx : e x ≤ cap := hcap x List.mem_cons_self
      rw [greedyBlocks, ite_eq_left_iff.mpr (fun h ↦ absurd hx h)] at hB
      rcases List.mem_cons.mp hB with rfl | hB'
      · simpa [List.map_cons, List.prod_cons] using greedyPrefix_prod_le e cap (e x) xs' hx
      · have hcat := greedyPrefix_append e cap (e x) xs'
        have hlt : (greedyPrefix e cap (e x) xs').2.length < n := by
          have := congrArg List.length hcat
          simp only [List.length_append] at this
          simp only [List.length_cons] at hlen
          omega
        have hcap' : ∀ w ∈ (greedyPrefix e cap (e x) xs').2, e w ≤ cap := by
          intro w hw
          exact hcap w (List.mem_cons_of_mem x (hcat ▸ List.mem_append_right _ hw))
        exact ih _ hlt _ hcap' rfl B hB'

private lemma single_le_prod_of_pos :
    ∀ {L : List ℕ}, (∀ a ∈ L, 1 ≤ a) → ∀ a ∈ L, a ≤ L.prod
  | [], _, _, ha => nomatch ha
  | x :: xs, hpos, a, ha => by
    rcases List.mem_cons.mp ha with rfl | hmem
    · have hprod : 1 ≤ xs.prod := List.one_le_prod (fun b hb ↦ hpos b (List.mem_cons_of_mem a hb))
      simpa [List.prod_cons] using Nat.le_mul_of_pos_right a hprod
    · have hx : 1 ≤ x := hpos x List.mem_cons_self
      have hih : a ≤ xs.prod :=
        single_le_prod_of_pos (fun b hb ↦ hpos b (List.mem_cons_of_mem x hb)) a hmem
      simpa [List.prod_cons] using le_trans hih (Nat.le_mul_of_pos_left xs.prod hx)

private lemma greedyBlocks_pairwise_gt {k : ℕ} (e : Fin k → ℕ) (cap : ℕ) (xs : List (Fin k))
    (hsort : xs.Pairwise (fun a b ↦ e a ≤ e b)) (hbounds : ∀ w ∈ xs, 1 ≤ e w ∧ e w ≤ cap) :
    (greedyBlocks e cap xs).Pairwise (fun B₁ B₂ ↦ cap < (B₁.map e).prod * (B₂.map e).prod) := by
  induction hlen : xs.length using Nat.strong_induction_on generalizing xs with
  | ind n ih =>
    cases xs with
    | nil => simp [greedyBlocks]
    | cons x xs' =>
      have hx : e x ≤ cap := (hbounds x List.mem_cons_self).2
      rw [greedyBlocks, ite_eq_left_iff.mpr (fun h ↦ absurd hx h), List.pairwise_cons]
      set res := greedyPrefix e cap (e x) xs'
      have hcat : res.1 ++ res.2 = xs' := greedyPrefix_append e cap (e x) xs'
      have hsort_tail : xs'.Pairwise (fun a b ↦ e a ≤ e b) := (List.pairwise_cons.mp hsort).2
      have hsort_rest : res.2.Pairwise (fun a b ↦ e a ≤ e b) :=
        (List.pairwise_append.mp (hcat ▸ hsort_tail)).2.1
      have hbounds_rest : ∀ w ∈ res.2, 1 ≤ e w ∧ e w ≤ cap := fun w hw ↦
        hbounds w (List.mem_cons_of_mem x (hcat ▸ List.mem_append_right _ hw))
      have hlt : res.2.length < n := by
        have := congrArg List.length hcat
        simp only [List.length_append] at this
        simp only [List.length_cons] at hlen
        omega
      refine ⟨fun B₂ hB₂ ↦ ?_, ih _ hlt _ hsort_rest hbounds_rest rfl⟩
      have hB₂_ne : B₂ ≠ [] :=
        greedyBlocks_ne_nil e cap res.2 (fun w hw ↦ (hbounds_rest w hw).2) B₂ hB₂
      obtain ⟨z, hzB₂⟩ := List.exists_mem_of_ne_nil B₂ hB₂_ne
      have hz_rest : z ∈ res.2 := by
        have hflat := greedyBlocks_flatten e cap res.2
        exact hflat ▸ List.mem_flatten.mpr ⟨B₂, hB₂, hzB₂⟩
      cases hrest : res.2 with
      | nil => simp [hrest] at hz_rest
      | cons y ys =>
        have hgt : cap < ((x :: res.1).map e).prod * e y := by
          simpa [List.map_cons, List.prod_cons] using
            greedyPrefix_gt_of_cons e cap (e x) xs' hrest
        have hyz : e y ≤ e z := by
          rw [hrest] at hz_rest hsort_rest
          rcases List.mem_cons.mp hz_rest with rfl | hz_ys
          · exact le_rfl
          · exact (List.pairwise_cons.mp hsort_rest).1 z hz_ys
        have hzB₂_prod : e z ≤ (B₂.map e).prod := by
          have hpos_B₂ : ∀ a ∈ B₂.map e, 1 ≤ a := by
            intro a ha
            rcases List.mem_map.mp ha with ⟨w, hw, rfl⟩
            have hw_rest : w ∈ res.2 :=
              greedyBlocks_flatten e cap res.2 ▸ List.mem_flatten.mpr ⟨B₂, hB₂, hw⟩
            exact (hbounds_rest w hw_rest).1
          exact single_le_prod_of_pos hpos_B₂ (e z) (List.mem_map_of_mem hzB₂)
        exact lt_of_lt_of_le hgt (Nat.mul_le_mul_left _ (le_trans hyz hzB₂_prod))

private lemma coprime_list_prod_right :
    ∀ {a : ℕ} {L : List ℕ}, (∀ b ∈ L, Nat.Coprime a b) → Nat.Coprime a L.prod
  | _, [], _ => Nat.coprime_one_right _
  | _, b :: _, h =>
    Nat.Coprime.mul_right (h b List.mem_cons_self)
      (coprime_list_prod_right fun c hc ↦ h c (List.mem_cons_of_mem b hc))

private lemma list_prod_dvd_of_pairwise_coprime {k : ℕ} (e : Fin k → ℕ) :
    ∀ {B : List (Fin k)} {Q : ℕ}, B.Pairwise (fun a b ↦ Nat.Coprime (e a) (e b)) →
      (∀ w ∈ B, e w ∣ Q) → (B.map e).prod ∣ Q
  | [], _, _, _ => one_dvd _
  | w :: ws, Q, hpw, hdvd => by
    rcases List.pairwise_cons.mp hpw with ⟨hw, hws⟩
    have ih :=
      list_prod_dvd_of_pairwise_coprime e hws fun u hu ↦ hdvd u (List.mem_cons_of_mem w hu)
    have hcop : Nat.Coprime (e w) (ws.map e).prod := by
      refine coprime_list_prod_right fun b hb ↦ ?_
      rcases List.mem_map.mp hb with ⟨u, hu, rfl⟩
      exact hw u hu
    rw [List.map_cons, List.prod_cons]
    exact hcop.mul_dvd_of_dvd_of_dvd (hdvd w List.mem_cons_self) ih

private lemma list_coprime_prod_of_disjoint {k : ℕ} (e : Fin k → ℕ) :
    ∀ {B₁ B₂ : List (Fin k)}, (∀ w₁ ∈ B₁, ∀ w₂ ∈ B₂, Nat.Coprime (e w₁) (e w₂)) →
      Nat.Coprime (B₁.map e).prod (B₂.map e).prod
  | [], _, _ => Nat.coprime_one_left _
  | w₁ :: ws₁, B₂, h => by
    rw [List.map_cons, List.prod_cons]
    have hcop₁ : Nat.Coprime (e w₁) (B₂.map e).prod := by
      refine coprime_list_prod_right fun b hb ↦ ?_
      rcases List.mem_map.mp hb with ⟨w₂, hw₂, rfl⟩
      exact h w₁ List.mem_cons_self w₂ hw₂
    have hcop₂ : Nat.Coprime (ws₁.map e).prod (B₂.map e).prod :=
      list_coprime_prod_of_disjoint e fun u hu w₂ hw₂ ↦ h u (List.mem_cons_of_mem w₁ hu) w₂ hw₂
    exact hcop₁.mul_left hcop₂

private lemma pairwise_of_nodup_of_forall_ne {α : Type*} {R : α → α → Prop} :
    ∀ {L : List α}, L.Nodup → (∀ x ∈ L, ∀ y ∈ L, x ≠ y → R x y) → L.Pairwise R
  | [], _, _ => List.Pairwise.nil
  | x :: xs, hnd, h => by
    rcases List.nodup_cons.mp hnd with ⟨hx, hxs⟩
    refine List.pairwise_cons.mpr ⟨fun y hy ↦ h x List.mem_cons_self y (List.mem_cons_of_mem x hy)
      (fun hxy ↦ hx (hxy ▸ hy)), pairwise_of_nodup_of_forall_ne hxs
      fun a ha b hb hab ↦ h a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem x hb) hab⟩

private lemma two_pow_length_le_prod {k : ℕ} (e : Fin k → ℕ) :
    ∀ {B : List (Fin k)}, (∀ w ∈ B, 2 ≤ e w) → 2 ^ B.length ≤ (B.map e).prod
  | [], _ => le_rfl
  | w :: ws, h => by
    rw [List.length_cons, pow_succ', List.map_cons, List.prod_cons]
    exact Nat.mul_le_mul (h w List.mem_cons_self)
      (two_pow_length_le_prod e fun u hu ↦ h u (List.mem_cons_of_mem w hu))

private lemma sum_length_real_le {k : ℕ} :
    ∀ {blocks : List (List (Fin k))} {C : ℝ},
      (∀ B ∈ blocks, (B.length : ℝ) ≤ C) →
      ((blocks.map List.length).sum : ℝ) ≤ (blocks.length : ℝ) * C
  | [], _, _ => by simp
  | B :: bs, C, h => by
    have hB : (B.length : ℝ) ≤ C := h B List.mem_cons_self
    have ih := sum_length_real_le fun B' hB' ↦ h B' (List.mem_cons_of_mem B hB')
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

private lemma weight_mul_card_le_log_div_log_two {k : ℕ} (f : Fin k → Int.CongruenceClass)
    (hpos : ∀ x : Fin k, 0 < (f x).modulus) {d : ℕ}
    (hgcd : ∀ v₁ v₂ : Fin k, v₁ ≠ v₂ → Nat.gcd (f v₁).modulus (f v₂).modulus ≤ d)
    {m n : ℕ} (hm1 : 1 ≤ m) (hn1 : 1 ≤ n) (hmn : m ≠ n) {v : Fin k}
    (hv : v ∈ maximalDivisorVertices f d n \ exceptionalSetFor f d n m)
    (hWne : ((maximalDivisorVertices f d m \ exceptionalSetFor f d m n).filter fun w ↦
      w ≠ v ∧ Nat.gcd (f v).modulus (f w).modulus ≠ Nat.gcd m n).Nonempty) :
    (((maximalDivisorVertices f d m \ exceptionalSetFor f d m n).filter fun w ↦
        w ≠ v ∧ Nat.gcd (f v).modulus (f w).modulus ≠ Nat.gcd m n).card : ℝ) *
        vertexWeight f d v ≤ Real.log (d : ℝ) / Real.log 2 := by
  set W := (maximalDivisorVertices f d m \ exceptionalSetFor f d m n).filter fun w ↦
    w ≠ v ∧ Nat.gcd (f v).modulus (f w).modulus ≠ Nat.gcd m n
  set g := Nat.gcd m n
  let e : Fin k → ℕ := fun w ↦ Nat.gcd (f v).modulus (f w).modulus / g
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_left n (by omega)
  have hvK : v ∈ maximalDivisorVertices f d n := (Finset.mem_sdiff.mp hv).1
  have hvn : n ∣ (f v).modulus := (mem_maximalDivisorVertices.mp hvK).1
  have hgv : g ∣ (f v).modulus := dvd_trans (Nat.gcd_dvd_right m n) hvn
  have he_bounds : ∀ w ∈ W, 2 ≤ e w ∧ e w ≤ d / g := by
    intro w hw
    rcases Finset.mem_filter.mp hw with ⟨hwS, hwne, hgcdne⟩
    have hwK : w ∈ maximalDivisorVertices f d m := (Finset.mem_sdiff.mp hwS).1
    have hwm : m ∣ (f w).modulus := (mem_maximalDivisorVertices.mp hwK).1
    have hemul : e w * g = Nat.gcd (f v).modulus (f w).modulus :=
      gcd_div_gcd_mul_gcd_eq hvn hwm
    have hgcd_pos : 0 < Nat.gcd (f v).modulus (f w).modulus :=
      Nat.gcd_pos_of_pos_left _ (hpos v)
    have he1 : 1 ≤ e w := by
      by_contra h0
      have he0 : e w = 0 := by omega
      rw [he0, zero_mul] at hemul
      omega
    have he2 : 2 ≤ e w := by
      by_contra hlt2
      have heeq1 : e w = 1 := by omega
      rw [heeq1, one_mul] at hemul
      exact hgcdne hemul.symm
    have he_le : e w ≤ d / g :=
      (Nat.le_div_iff_mul_le hgpos).mpr (hemul ▸ hgcd v w hwne.symm)
    exact ⟨he2, he_le⟩
  let leFn : Fin k → Fin k → Bool := fun a b ↦ decide (e a ≤ e b)
  let L : List (Fin k) := W.toList.mergeSort leFn
  have hLperm : L.Perm W.toList := List.mergeSort_perm W.toList leFn
  have hLnodup : L.Nodup := hLperm.nodup_iff.mpr W.nodup_toList
  have hLmem : ∀ w : Fin k, w ∈ L ↔ w ∈ W := fun w ↦ by
    rw [hLperm.mem_iff, Finset.mem_toList]
  have hLlen : L.length = W.card := by
    rw [hLperm.length_eq, Finset.length_toList]
  have hLsort : L.Pairwise (fun a b ↦ e a ≤ e b) := by
    have hp := List.pairwise_mergeSort (le := leFn)
      (fun a b c hab hbc ↦ by simp only [leFn, decide_eq_true_eq] at *; exact le_trans hab hbc)
      (fun a b ↦ by
        simp only [leFn, Bool.or_eq_true, decide_eq_true_eq]
        exact le_total (e a) (e b))
      W.toList
    exact hp.imp fun h ↦ by simpa [leFn, decide_eq_true_eq] using h
  let blocks := greedyBlocks e (d / g) L
  have hflat : blocks.flatten = L := greedyBlocks_flatten e (d / g) L
  have hblocks_ne_nil : ∀ B ∈ blocks, B ≠ [] :=
    greedyBlocks_ne_nil e (d / g) L fun w hw ↦ (he_bounds w ((hLmem w).mp hw)).2
  have hblocks_prod_le : ∀ B ∈ blocks, (B.map e).prod ≤ d / g :=
    greedyBlocks_prod_le e (d / g) L fun w hw ↦ (he_bounds w ((hLmem w).mp hw)).2
  have hblocks_pw : blocks.Pairwise (fun B₁ B₂ ↦ d / g < (B₁.map e).prod * (B₂.map e).prod) :=
    greedyBlocks_pairwise_gt e (d / g) L hLsort fun w hw ↦
      have hb := he_bounds w ((hLmem w).mp hw)
      ⟨by omega, hb.2⟩
  have hflat_nodup : blocks.flatten.Nodup := hflat ▸ hLnodup
  rcases List.nodup_flatten.mp hflat_nodup with ⟨hblocks_nodup, hblocks_disj⟩
  have hblock_dvd : ∀ B ∈ blocks, (B.map e).prod * g ∣ (f v).modulus := by
    intro B hB
    have hB_mem : ∀ w ∈ B, w ∈ W := fun w hw ↦
      (hLmem w).mp (hflat ▸ List.mem_flatten.mpr ⟨B, hB, hw⟩)
    have hB_pw : B.Pairwise (fun a b ↦ Nat.Coprime (e a) (e b)) := by
      refine pairwise_of_nodup_of_forall_ne (hblocks_nodup B hB) fun w₁ hw₁ w₂ hw₂ hwne ↦ ?_
      exact coprime_edgeQuot_of_ne f hpos hgcd hm1 hn1 hmn hv
        (Finset.mem_filter.mp (hB_mem w₁ hw₁)).1
        (Finset.mem_filter.mp (hB_mem w₂ hw₂)).1 hwne
    have hB_dvdQ : ∀ w ∈ B, e w ∣ (f v).modulus / g := by
      intro w hw
      have hwS := (Finset.mem_filter.mp (hB_mem w hw)).1
      have hwm := (mem_maximalDivisorVertices.mp (Finset.mem_sdiff.mp hwS).1).1
      have hemul : e w * g = Nat.gcd (f v).modulus (f w).modulus :=
        gcd_div_gcd_mul_gcd_eq hvn hwm
      have hewg : e w * g ∣ ((f v).modulus / g) * g := by
        rw [Nat.div_mul_cancel hgv, hemul]
        exact Nat.gcd_dvd_left _ _
      exact (Nat.mul_dvd_mul_iff_right hgpos).mp hewg
    have hprod_dvd : (B.map e).prod ∣ (f v).modulus / g :=
      list_prod_dvd_of_pairwise_coprime e hB_pw hB_dvdQ
    simpa [Nat.div_mul_cancel hgv] using Nat.mul_dvd_mul_right hprod_dvd g
  have hblock_idx : ∀ B ∈ blocks, ∃ b : ℕ, 1 ≤ b ∧ b * ((B.map e).prod * g) ≤ d ∧
      v ∈ maximalDivisorVertices f d (b * ((B.map e).prod * g)) := by
    intro B hB
    set E := (B.map e).prod
    have hE_le : E ≤ d / g := hblocks_prod_le B hB
    have hEg_le : E * g ≤ d := (Nat.le_div_iff_mul_le hgpos).mp hE_le
    have hE_pos : 1 ≤ E := by
      obtain ⟨w₀, hw₀⟩ := List.exists_mem_of_ne_nil B (hblocks_ne_nil B hB)
      have hposL : ∀ a ∈ B.map e, 1 ≤ a := fun a ha ↦ by
        rcases List.mem_map.mp ha with ⟨w, hw, rfl⟩
        have hwW := (hLmem w).mp (hflat ▸ List.mem_flatten.mpr ⟨B, hB, hw⟩)
        exact le_trans (by decide : 1 ≤ 2) (he_bounds w hwW).1
      exact le_trans (by decide : 1 ≤ 2) (le_trans (he_bounds w₀ ((hLmem w₀).mp
        (hflat ▸ List.mem_flatten.mpr ⟨B, hB, hw₀⟩))).1
        (single_le_prod_of_pos hposL (e w₀) (List.mem_map_of_mem hw₀)))
    have hEg_pos : 0 < E * g := Nat.mul_pos hE_pos hgpos
    have hEg_dvd : E * g ∣ (f v).modulus := hblock_dvd B hB
    let Sb : Finset ℕ := (Finset.Icc 1 (d / (E * g))).filter fun b ↦ b * (E * g) ∣ (f v).modulus
    have h1Sb : 1 ∈ Sb := Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨le_rfl, (Nat.le_div_iff_mul_le hEg_pos).mpr (by simpa using hEg_le)⟩,
        by simpa using hEg_dvd⟩
    let b := Sb.max' ⟨1, h1Sb⟩
    have hbSb : b ∈ Sb := Finset.max'_mem Sb ⟨1, h1Sb⟩
    rcases Finset.mem_filter.mp hbSb with ⟨hbIcc, hbdvd⟩
    rcases Finset.mem_Icc.mp hbIcc with ⟨hb1, hbd⟩
    refine ⟨b, hb1, (Nat.le_div_iff_mul_le hEg_pos).mp hbd,
      mem_maximalDivisorVertices.mpr ⟨hbdvd, fun s hs hmul ↦ ?_⟩⟩
    rcases Finset.mem_Icc.mp hs with ⟨hs2, hsd⟩
    have hsb_le_d : (s * b) * (E * g) ≤ d := by
      have := le_trans (Nat.mul_le_mul_right (b * (E * g)) hsd)
        (Nat.div_mul_le_self d (b * (E * g)))
      simpa [mul_assoc] using this
    have hsb_Sb : s * b ∈ Sb := Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by nlinarith, (Nat.le_div_iff_mul_le hEg_pos).mpr hsb_le_d⟩,
        by simpa [mul_assoc] using hmul⟩
    have hle : s * b ≤ b := Finset.le_max' Sb (s * b) hsb_Sb
    nlinarith
  have hex_fun : ∀ i : Fin blocks.length, ∃ b : ℕ,
      1 ≤ b ∧ b * (((blocks[i]).map e).prod * g) ≤ d ∧
      v ∈ maximalDivisorVertices f d (b * (((blocks[i]).map e).prod * g)) :=
    fun i ↦ hblock_idx blocks[i] (List.getElem_mem _)
  let bFn : Fin blocks.length → ℕ := fun i ↦ Classical.choose (hex_fun i)
  let idxFn : Fin blocks.length → ℕ := fun i ↦ bFn i * (((blocks[i]).map e).prod * g)
  have hidx_spec : ∀ i : Fin blocks.length, 1 ≤ bFn i ∧ idxFn i ≤ d ∧
      v ∈ maximalDivisorVertices f d (idxFn i) := fun i ↦ Classical.choose_spec (hex_fun i)
  have hidx_inj : Function.Injective idxFn := by
    have hlt_contra : ∀ {i j : Fin blocks.length}, i.1 < j.1 → idxFn i = idxFn j → False := by
      intro i j hlt hij
      have hBi : blocks[i] ∈ blocks := List.getElem_mem _
      have hBj : blocks[j] ∈ blocks := List.getElem_mem _
      have hdisj_ij : blocks[i].Disjoint blocks[j] :=
        (List.pairwise_iff_getElem.mp hblocks_disj) i.1 j.1 i.2 j.2 hlt
      have hgt_ij : d / g < ((blocks[i]).map e).prod * ((blocks[j]).map e).prod :=
        (List.pairwise_iff_getElem.mp hblocks_pw) i.1 j.1 i.2 j.2 hlt
      have hcop_ij : Nat.Coprime ((blocks[i]).map e).prod ((blocks[j]).map e).prod := by
        refine list_coprime_prod_of_disjoint e fun w₁ hw₁ w₂ hw₂ ↦ ?_
        have hw₁W : w₁ ∈ W := (hLmem w₁).mp (hflat ▸ List.mem_flatten.mpr ⟨blocks[i], hBi, hw₁⟩)
        have hw₂W : w₂ ∈ W := (hLmem w₂).mp (hflat ▸ List.mem_flatten.mpr ⟨blocks[j], hBj, hw₂⟩)
        have hwne : w₁ ≠ w₂ := fun heq ↦ hdisj_ij hw₁ (heq ▸ hw₂)
        exact coprime_edgeQuot_of_ne f hpos hgcd hm1 hn1 hmn hv
          (Finset.mem_filter.mp hw₁W).1 (Finset.mem_filter.mp hw₂W).1 hwne
      have hmul_eq : bFn i * ((blocks[i]).map e).prod = bFn j * ((blocks[j]).map e).prod := by
        have heq : (bFn i * ((blocks[i]).map e).prod) * g =
            (bFn j * ((blocks[j]).map e).prod) * g := by
          simpa [idxFn, mul_assoc] using hij
        exact Nat.eq_of_mul_eq_mul_right hgpos heq
      have hEij_dvd : ((blocks[i]).map e).prod * ((blocks[j]).map e).prod ∣
          bFn i * ((blocks[i]).map e).prod :=
        hcop_ij.mul_dvd_of_dvd_of_dvd (dvd_mul_left _ _) (hmul_eq ▸ dvd_mul_left _ _)
      have hEij_le : ((blocks[i]).map e).prod * ((blocks[j]).map e).prod ≤
          bFn i * ((blocks[i]).map e).prod := by
        refine Nat.le_of_dvd ?_ hEij_dvd
        have hb_pos : 0 < bFn i := (hidx_spec i).1
        have hBi_pos : 0 < ((blocks[i]).map e).prod := by
          refine List.prod_pos fun a ha ↦ ?_
          rcases List.mem_map.mp ha with ⟨w, hw, rfl⟩
          have hwW := (hLmem w).mp (hflat ▸ List.mem_flatten.mpr ⟨blocks[i], hBi, hw⟩)
          exact lt_of_lt_of_le (by decide : 0 < 2) (he_bounds w hwW).1
        exact Nat.mul_pos hb_pos hBi_pos
      have hbiE_le : bFn i * ((blocks[i]).map e).prod ≤ d / g := by
        refine (Nat.le_div_iff_mul_le hgpos).mpr ?_
        simpa [idxFn, mul_assoc] using (hidx_spec i).2.1
      omega
    intro i j hij
    rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
    · exact absurd hij (hlt_contra hlt)
    · exact Fin.ext heq
    · exact absurd hij.symm (hlt_contra hgt)
  have hblocks_pos : 0 < blocks.length := by
    by_contra hlen0
    have hlen_zero : blocks.length = 0 := by omega
    have hblocks_nil : blocks = [] := List.eq_nil_of_length_eq_zero hlen_zero
    have hLnil : L = [] := by rw [← hflat, hblocks_nil, List.flatten_nil]
    have hW0 : W.card = 0 := by rw [← hLlen, hLnil, List.length_nil]
    exact hWne.card_pos.ne' hW0
  let S : Finset ℕ := Finset.univ.image idxFn
  have hSIcc : S ⊆ Finset.Icc 1 d := by
    intro ℓ hℓ
    rcases Finset.mem_image.mp hℓ with ⟨i, _, rfl⟩
    have hsp := hidx_spec i
    have hBi_pos : 1 ≤ ((blocks[i]).map e).prod := by
      refine List.one_le_prod fun a ha ↦ ?_
      rcases List.mem_map.mp ha with ⟨w, hw, rfl⟩
      have hwW := (hLmem w).mp (hflat ▸ List.mem_flatten.mpr ⟨blocks[i], List.getElem_mem _, hw⟩)
      exact le_trans (by decide : 1 ≤ 2) (he_bounds w hwW).1
    have hidx_pos : 1 ≤ idxFn i := Nat.mul_pos hsp.1 (Nat.mul_pos hBi_pos hgpos)
    exact Finset.mem_Icc.mpr ⟨hidx_pos, hsp.2.1⟩
  have hSne : S.Nonempty :=
    ⟨idxFn ⟨0, hblocks_pos⟩, Finset.mem_image_of_mem idxFn (Finset.mem_univ _)⟩
  have hvS : ∀ ℓ ∈ S, v ∈ maximalDivisorVertices f d ℓ := by
    intro ℓ hℓ
    rcases Finset.mem_image.mp hℓ with ⟨i, _, rfl⟩
    exact (hidx_spec i).2.2
  have hScard : S.card = blocks.length := by
    rw [Finset.card_image_of_injective _ hidx_inj, Finset.card_univ, Fintype.card_fin]
  have hw_le : vertexWeight f d v ≤ 1 / (blocks.length : ℝ) := by
    simpa [hScard] using vertexWeight_le_one_div_card f hSIcc hSne hvS
  have hd_pos : (0 : ℝ) < (d : ℝ) := by
    have : 2 ≤ d := by
      obtain ⟨w₀, hw₀⟩ := hWne
      exact le_trans (he_bounds w₀ hw₀).1 (le_trans (he_bounds w₀ hw₀).2 (Nat.div_le_self d g))
    exact_mod_cast (by omega : 0 < d)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hB_len_le : ∀ B ∈ blocks, (B.length : ℝ) ≤ Real.log (d : ℝ) / Real.log 2 := by
    intro B hB
    have h2pow : 2 ^ B.length ≤ (B.map e).prod := two_pow_length_le_prod e fun w hw ↦
      (he_bounds w ((hLmem w).mp (hflat ▸ List.mem_flatten.mpr ⟨B, hB, hw⟩))).1
    have hprod_le_d : (B.map e).prod ≤ d :=
      le_trans (hblocks_prod_le B hB) (Nat.div_le_self d g)
    have hreal_pow : (2 : ℝ) ^ B.length ≤ (d : ℝ) := by
      exact_mod_cast le_trans h2pow hprod_le_d
    have hlog_le : Real.log ((2 : ℝ) ^ B.length) ≤ Real.log (d : ℝ) :=
      Real.log_le_log (by positivity) hreal_pow
    rw [Real.log_pow] at hlog_le
    exact (le_div_iff₀ hlog2_pos).mpr hlog_le
  have hr_eq : (W.card : ℝ) = ((blocks.map List.length).sum : ℝ) := by
    exact_mod_cast (by rw [← hLlen, ← hflat, List.length_flatten])
  have hr_le : (W.card : ℝ) ≤ (blocks.length : ℝ) * (Real.log (d : ℝ) / Real.log 2) := by
    rw [hr_eq]
    exact sum_length_real_le hB_len_le
  have hblocks_real_pos : (0 : ℝ) < (blocks.length : ℝ) := Nat.cast_pos.mpr hblocks_pos
  calc
    (W.card : ℝ) * vertexWeight f d v
        ≤ ((blocks.length : ℝ) * (Real.log (d : ℝ) / Real.log 2)) *
            (1 / (blocks.length : ℝ)) :=
      mul_le_mul hr_le hw_le (vertexWeight_nonneg f d v) (by positivity)
    _ = Real.log (d : ℝ) / Real.log 2 := by
      rw [mul_right_comm, mul_one_div_cancel hblocks_real_pos.ne', one_mul]

end GreedyBlocks

section MainTheorems

/-- Key relative structural decomposition lemma for the colored complete graph on `f`.
Given `1 ≤ d` with all pairwise moduli gcds at most `d` and `m, n ∈ [1, d]`, there exist
exceptional subsets `Sm ⊆ K_m` and `Sn ⊆ K_n` of sizes at most `ω(n) + 1` and `ω(m) + 1` such
that every `v ∈ K_n \ Sn` has `w(v) ≤ 1` and `r * w(v) ≤ log d / log 2`, where `r` is the number
of vertices `w ∈ K_m \ Sm` (`w ≠ v`) whose edge color with `v` differs from `gcd(m, n)`. -/
theorem relative_structural_decomposition {k : ℕ} (f : Fin k → Int.CongruenceClass)
    (hpos : ∀ v : Fin k, 0 < (f v).modulus) {d : ℕ} (hd : 1 ≤ d)
    (hgcd : ∀ v₁ v₂ : Fin k, v₁ ≠ v₂ → Nat.gcd (f v₁).modulus (f v₂).modulus ≤ d)
    {m n : ℕ} (hm : m ∈ Finset.Icc 1 d) (hn : n ∈ Finset.Icc 1 d) :
    ∃ Sm Sn : Finset (Fin k),
      Sm ⊆ maximalDivisorVertices f d m ∧
      Sn ⊆ maximalDivisorVertices f d n ∧
      Sm.card ≤ ArithmeticFunction.cardDistinctFactors n + 1 ∧
      Sn.card ≤ ArithmeticFunction.cardDistinctFactors m + 1 ∧
      ∀ v ∈ maximalDivisorVertices f d n \ Sn,
        let r := ((maximalDivisorVertices f d m \ Sm).filter
          fun w ↦ w ≠ v ∧ Nat.gcd (f v).modulus (f w).modulus ≠ Nat.gcd m n).card
        vertexWeight f d v ≤ 1 ∧
        (r : ℝ) * vertexWeight f d v ≤ Real.log (d : ℝ) / Real.log 2 := by
  have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  refine ⟨exceptionalSetFor f d m n, exceptionalSetFor f d n m,
    exceptionalSetFor_subset f d m n, exceptionalSetFor_subset f d n m,
    card_exceptionalSetFor_le f hpos hgcd hm1 hn1,
    card_exceptionalSetFor_le f hpos hgcd hn1 hm1, fun v hv ↦ ?_⟩
  refine ⟨vertexWeight_le_one f d v, ?_⟩
  set W := (maximalDivisorVertices f d m \ exceptionalSetFor f d m n).filter fun w ↦
    w ≠ v ∧ Nat.gcd (f v).modulus (f w).modulus ≠ Nat.gcd m n
  by_cases hmn : m = n
  · subst hmn
    have hWempty : W = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro w hw
      rcases Finset.mem_filter.mp hw with ⟨hwS, hwne, hgcdne⟩
      have hwK : w ∈ maximalDivisorVertices f d m := (Finset.mem_sdiff.mp hwS).1
      have hvK : v ∈ maximalDivisorVertices f d m := (Finset.mem_sdiff.mp hv).1
      have hgcd_dvd : m ∣ Nat.gcd (f v).modulus (f w).modulus :=
        Nat.dvd_gcd (mem_maximalDivisorVertices.mp hvK).1 (mem_maximalDivisorVertices.mp hwK).1
      have hgcd_pos : 1 ≤ Nat.gcd (f v).modulus (f w).modulus :=
        Nat.gcd_pos_of_pos_left _ (hpos v)
      have hgcd_Icc : Nat.gcd (f v).modulus (f w).modulus ∈ Finset.Icc 1 d :=
        Finset.mem_Icc.mpr ⟨hgcd_pos, hgcd v w hwne.symm⟩
      have heq : Nat.gcd (f v).modulus (f w).modulus = m :=
        ((mem_maximalDivisorVertices_iff_max hm1).mp hvK).2 _ hgcd_Icc hgcd_dvd
          (Nat.gcd_dvd_left _ _)
      exact hgcdne (by simpa [Nat.gcd_self] using heq)
    rw [hWempty, Finset.card_empty, Nat.cast_zero, zero_mul]
    have hlogd : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast hd)
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    exact div_nonneg hlogd hlog2.le
  · rcases W.eq_empty_or_nonempty with hW0 | hWne
    · rw [hW0, Finset.card_empty, Nat.cast_zero, zero_mul]
      have hlogd : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast hd)
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      exact div_nonneg hlogd hlog2.le
    · exact weight_mul_card_le_log_div_log_two f hpos hgcd hm1 hn1 hmn hv hWne

/-- Division form of `relative_structural_decomposition`: when `0 < r`,
`vertexWeight f d v ≤ (1 / Real.log 2) * (Real.log (d : ℝ) / (r : ℝ))`. -/
theorem relative_structural_decomposition_div {k : ℕ} (f : Fin k → Int.CongruenceClass)
    (hpos : ∀ v : Fin k, 0 < (f v).modulus) {d : ℕ} (hd : 1 ≤ d)
    (hgcd : ∀ v₁ v₂ : Fin k, v₁ ≠ v₂ → Nat.gcd (f v₁).modulus (f v₂).modulus ≤ d)
    {m n : ℕ} (hm : m ∈ Finset.Icc 1 d) (hn : n ∈ Finset.Icc 1 d) :
    ∃ Sm Sn : Finset (Fin k),
      Sm ⊆ maximalDivisorVertices f d m ∧
      Sn ⊆ maximalDivisorVertices f d n ∧
      Sm.card ≤ ArithmeticFunction.cardDistinctFactors n + 1 ∧
      Sn.card ≤ ArithmeticFunction.cardDistinctFactors m + 1 ∧
      ∀ v ∈ maximalDivisorVertices f d n \ Sn,
        let r := ((maximalDivisorVertices f d m \ Sm).filter
          fun w ↦ w ≠ v ∧ Nat.gcd (f v).modulus (f w).modulus ≠ Nat.gcd m n).card
        vertexWeight f d v ≤ 1 ∧
        (0 < r → vertexWeight f d v ≤ (1 / Real.log 2) * (Real.log (d : ℝ) / (r : ℝ))) := by
  obtain ⟨Sm, Sn, hSm, hSn, hcSm, hcSn, hv⟩ :=
    relative_structural_decomposition f hpos hd hgcd hm hn
  refine ⟨Sm, Sn, hSm, hSn, hcSm, hcSn, fun v hvmem ↦ ?_⟩
  rcases hv v hvmem with ⟨hw1, hmul⟩
  refine ⟨hw1, fun hr ↦ ?_⟩
  have hrpos : (0 : ℝ) <
      (((maximalDivisorVertices f d m \ Sm).filter
        fun w ↦ w ≠ v ∧ Nat.gcd (f v).modulus (f w).modulus ≠ Nat.gcd m n).card : ℝ) :=
    Nat.cast_pos.mpr hr
  have hdiv : vertexWeight f d v ≤ (Real.log (d : ℝ) / Real.log 2) /
      (((maximalDivisorVertices f d m \ Sm).filter
        fun w ↦ w ≠ v ∧ Nat.gcd (f v).modulus (f w).modulus ≠ Nat.gcd m n).card : ℝ) :=
    (le_div_iff₀' hrpos).mpr hmul
  calc
    vertexWeight f d v ≤ (Real.log (d : ℝ) / Real.log 2) /
        (((maximalDivisorVertices f d m \ Sm).filter
          fun w ↦ w ≠ v ∧ Nat.gcd (f v).modulus (f w).modulus ≠ Nat.gcd m n).card : ℝ) := hdiv
    _ = (1 / Real.log 2) * (Real.log (d : ℝ) /
        (((maximalDivisorVertices f d m \ Sm).filter
          fun w ↦ w ≠ v ∧ Nat.gcd (f v).modulus (f w).modulus ≠ Nat.gcd m n).card : ℝ)) := by
      ring

end MainTheorems

end Papers.arxiv_2607_24655
