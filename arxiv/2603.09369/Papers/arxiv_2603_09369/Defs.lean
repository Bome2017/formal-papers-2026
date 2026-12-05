module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ru Zhang, Rulin Shen, "On Zappa's question
   in the case of alternating groups", arXiv:2603.09369, https://arxiv.org/abs/2603.09369.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.FiniteSimpleGroup.ZappaCoset
public import Mathlib.Data.Nat.Multiplicity
public import Mathlib.GroupTheory.Perm.Subgroup
public import Mathlib.GroupTheory.Sylow

import Mathlib.Data.Nat.Digits.Lemmas

/-!
# Core Definitions, Legendre's Formula, and Preliminary Lemmas

This module defines the canonical blocks `Ω`, `Ω_{k, i}`, `Ω_k`, point-fixing symmetric subgroups
`symSubgroup`, wreath generators `σ_k`, and subgroups `P_k`, `P_k^{σ_{k+1}^i}`, and `Q_k`
(Section 2, Notation 2.1), and proves Legendre's base-`p` formula for `n!` (Lemma 2.3), Sylow
conjugacy reduction (Lemma 2.8), and the power-sum inequality (Lemma 2.9) from Ru Zhang and Rulin
Shen, *On Zappa's question in the case of alternating groups* (`arXiv:2603.09369`), under standard
Lean axioms. The canonical predicate `Group.IsPElement` and Conder's conjecture (Section 1,
Conjecture 1.2: `Group.ConderConjectureFor`, `Group.ConderConjecture`) are imported from
`PaperLib.GroupTheory.FiniteSimpleGroup.ZappaCoset`.

## Main declarations

* `Papers.arxiv_2603_09369.forall_coset_isPElement_imp_mem_iff_forall_sylow`: Sylow conjugacy
  reduction for cosets of `p`-elements.
* `Papers.arxiv_2603_09369.le_and_eq_iff_forall_eq_sub_one_of_sum_pow_eq_pow`: arithmetic
  characterization of sums of powers equal to a power.
* `Papers.arxiv_2603_09369.multiplicity_factorial_eq_sum_geom`,
  `factorization_factorial_eq_sum_geom`, `factorization_factorial_prime_pow`,
  `factorization_factorial_prime_pow_sub_one_eq`, `factorization_factorial_prime_pow_sub_one`:
  Legendre's base-`p` valuation formulas for `n!`, `(p ^ k)!`, and `(p ^ k - 1)!`.
* `Papers.arxiv_2603_09369.omegaSet`, `omegaBlock`, `omegaPow`, `symSubgroup`,
  `symSubgroupEquiv`, `sigmaNat`, `subgroupPkNat`, `subgroupPkBlockNat`, `subgroupQkNat` (and
  finite-domain bridges `sigmaPerm`, `sigmaIn`, `subgroupPk`, `subgroupPkIn`, `subgroupPkBlock`,
  `subgroupPkBlockIn`, `subgroupQk`, `subgroupQkIn`): canonical blocks, generators, and subgroups.

## Source correspondence

* Section 1, Conjecture 1.2: `Group.ConderConjectureFor`, `Group.ConderConjecture`,
  `Group.conderConjecture_iff_forall` (imported from
  `PaperLib.GroupTheory.FiniteSimpleGroup.ZappaCoset`).
* Section 2, Notation 2.1: `omegaSet`, `omegaBlock`, `omegaPow`, `symSubgroup`, `sigmaNat`,
  `subgroupPkNat`, `subgroupPkBlockNat`, `subgroupQkNat`.
* Section 2, Lemma 2.3: `multiplicity_factorial_eq_sum_geom`,
  `factorization_factorial_eq_sum_geom`.
* Section 2, Lemma 2.8:
  `forall_coset_isPElement_imp_mem_iff_forall_sylow`.
* Section 2, Lemma 2.9: `le_and_eq_iff_forall_eq_sub_one_of_sum_pow_eq_pow`.

## Formalization Notes

None.
-/

public section

open scoped Pointwise

namespace Papers.arxiv_2603_09369

open Group

/-! ### Sylow conjugacy reduction and arithmetic power-sum bound -/

/-- For a fixed Sylow `p`-subgroup `P` of a finite group `G`, the property that every coset `P α`
consisting solely of `p`-elements is trivial holds for `P` if and only if it holds for all Sylow
`p`-subgroups `Q` of `G`. -/
theorem forall_coset_isPElement_imp_mem_iff_forall_sylow {G : Type*} [Group G] [Finite G]
    {p : ℕ} [Fact p.Prime] (P : Sylow p G) :
    (∀ α : G, (∀ g ∈ P, IsPElement p (g * α)) → α ∈ P) ↔
      ∀ (Q : Sylow p G) (α : G), (∀ g ∈ Q, IsPElement p (g * α)) → α ∈ Q := by
  refine ⟨fun hP Q α hQ ↦ ?_, fun h α hα ↦ h P α hα⟩
  have : Finite (Sylow p G) := P.finite_of_finiteIndex
  obtain ⟨c, hc⟩ := MulAction.exists_smul_eq G Q P
  have hmem : ∀ x : G, x ∈ P ↔ c⁻¹ * x * c ∈ Q := fun x ↦ by
    rw [← hc]
    change x ∈ ((c • Q : Sylow p G) : Subgroup G) ↔ c⁻¹ * x * c ∈ Q
    rw [Sylow.coe_subgroup_smul]
    exact ⟨fun ⟨q, hq, hcq⟩ ↦ by simpa [← hcq, mul_assoc] using hq,
      fun hx ↦ ⟨c⁻¹ * x * c, hx, by simp [MulAut.conj_apply, mul_assoc]⟩⟩
  have hβ : c * α * c⁻¹ ∈ P := hP (c * α * c⁻¹) fun g hg ↦ by
    have hpe : IsPElement p ((c⁻¹ * g * c) * α) := hQ _ ((hmem g).mp hg)
    have hconj : c * ((c⁻¹ * g * c) * α) * c⁻¹ = g * (c * α * c⁻¹) := by group
    exact hconj ▸ (IsPElement.conj c ((c⁻¹ * g * c) * α)).mpr hpe
  simpa [mul_assoc] using (hmem (c * α * c⁻¹)).mp hβ

private theorem pow_lt_of_sum_pow_eq_pow {s a t : ℕ} (hs : 1 < s) (ha : 1 < a) (e : Fin s → ℕ)
    (hsum : ∑ i : Fin s, a ^ e i = a ^ t) (i : Fin s) : e i < t := by
  have ⟨j, hji⟩ : ∃ j : Fin s, j ≠ i :=
    if hi0 : i.val = 0 then ⟨⟨1, hs⟩, fun h ↦ by simp [Fin.ext_iff, hi0] at h⟩
    else ⟨⟨0, by omega⟩, fun h ↦ hi0 (by simp [← h])⟩
  have hle : a ^ e i + a ^ e j ≤ a ^ t := by
    rw [← hsum, ← Finset.sum_erase_add _ _ (Finset.mem_univ i), add_comm (a ^ e i)]
    exact Nat.add_le_add_right (Finset.single_le_sum (f := fun k : Fin s ↦ a ^ e k)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)) _
  have hpos : 0 < a ^ e j := Nat.pow_pos (by omega)
  exact (Nat.pow_lt_pow_iff_right ha).mp (by omega)

/-- If a sum of `s > 1` powers of `a > 1` equals `a ^ t`, then `0 < t`. -/
theorem pos_of_sum_pow_eq_pow {s a t : ℕ} (hs : 1 < s) (ha : 1 < a) (e : Fin s → ℕ)
    (hsum : ∑ i : Fin s, a ^ e i = a ^ t) : 0 < t := by
  have := pow_lt_of_sum_pow_eq_pow hs ha e hsum ⟨0, by omega⟩; omega

/-- If `1 < s`, `1 < a`, and `∑ i : Fin s, a ^ e i = a ^ t`, then `a ≤ s`, and equality `s = a`
holds if and only if `e i = t - 1` for every `i : Fin s`. -/
theorem le_and_eq_iff_forall_eq_sub_one_of_sum_pow_eq_pow {s a t : ℕ} (hs : 1 < s) (ha : 1 < a)
    (e : Fin s → ℕ) (hsum : ∑ i : Fin s, a ^ e i = a ^ t) :
    a ≤ s ∧ (s = a ↔ ∀ i : Fin s, e i = t - 1) := by
  have ht : 0 < t := pos_of_sum_pow_eq_pow hs ha e hsum
  have hterm : ∀ i : Fin s, a ^ e i ≤ a ^ (t - 1) := fun i ↦
    Nat.pow_le_pow_right (by omega) (by have := pow_lt_of_sum_pow_eq_pow hs ha e hsum i; omega)
  have hsum_le : a ^ t ≤ s * a ^ (t - 1) := by
    calc a ^ t = ∑ i : Fin s, a ^ e i := hsum.symm
      _ ≤ ∑ _i : Fin s, a ^ (t - 1) := Finset.sum_le_sum fun i _ ↦ hterm i
      _ = s * a ^ (t - 1) := by simp
  have hpow : a ^ t = a * a ^ (t - 1) := by
    conv_lhs => rw [show t = t - 1 + 1 by omega, pow_succ']
  have hpos : 0 < a ^ (t - 1) := Nat.pow_pos (by omega)
  refine ⟨Nat.le_of_mul_le_mul_right (hpow ▸ hsum_le) hpos, ⟨fun hsa i ↦ ?_, fun hall ↦ ?_⟩⟩
  · have heq_sum : ∑ j : Fin s, a ^ e j = ∑ _j : Fin s, a ^ (t - 1) := by simp [hsum, hpow, hsa]
    exact Nat.pow_right_injective ha
      ((Finset.sum_eq_sum_iff_of_le fun j _ ↦ hterm j).mp heq_sum i (Finset.mem_univ i))
  · have heq : a * a ^ (t - 1) = s * a ^ (t - 1) := by rw [← hpow, ← hsum]; simp [hall]
    exact (Nat.eq_of_mul_eq_mul_right hpos heq).symm

/-! ### Legendre's base-`p` formula for `n!` -/

private theorem ofDigits_map_range (p : ℕ) (a : ℕ → ℕ) :
    ∀ k : ℕ, Nat.ofDigits p ((List.range k).map a) = ∑ i ∈ Finset.range k, a i * p ^ i
  | 0 => by simp
  | k + 1 => by
    rw [List.range_succ, List.map_append, Nat.ofDigits_append, ofDigits_map_range p a k,
      Finset.sum_range_succ]; simp [mul_comm]
private theorem sum_map_range (a : ℕ → ℕ) :
    ∀ k : ℕ, ((List.range k).map a).sum = ∑ i ∈ Finset.range k, a i
  | 0 => by simp
  | k + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, sum_map_range a k,
      Finset.sum_range_succ]; simp
private theorem pow_succ_sub_one_eq {p : ℕ} (hp : 0 < p) (i : ℕ) :
    p ^ (i + 1) - 1 = (p ^ i - 1) + (p - 1) * p ^ i := by
  have h1 : 1 ≤ p ^ i := Nat.one_le_pow i p hp
  have hm : p ^ i + (p - 1) * p ^ i = p ^ (i + 1) := by
    calc p ^ i + (p - 1) * p ^ i = (1 + (p - 1)) * p ^ i := by ring
      _ = p * p ^ i := by congr 1; omega
      _ = p ^ (i + 1) := (pow_succ' p i).symm
  omega
private theorem mul_div_sub_one_pow_sub_one {p : ℕ} (hp : 1 < p) :
    ∀ i : ℕ, (p - 1) * ((p ^ i - 1) / (p - 1)) = p ^ i - 1
  | 0 => by simp
  | i + 1 => by
    rw [pow_succ_sub_one_eq (by omega) i, Nat.add_div_of_dvd_left (dvd_mul_right (p - 1) (p ^ i)),
      Nat.mul_div_cancel_left _ (by omega), mul_add, mul_div_sub_one_pow_sub_one hp i]

/-- Recurrence `(p ^ (k + 1) - 1) / (p - 1) = p * ((p ^ k - 1) / (p - 1)) + 1` for `1 < p`. -/
theorem geom_div_succ {p : ℕ} (hp : 1 < p) (k : ℕ) :
    (p ^ (k + 1) - 1) / (p - 1) = p * ((p ^ k - 1) / (p - 1)) + 1 := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.sub_pos_of_lt hp)
  rw [mul_div_sub_one_pow_sub_one hp (k + 1), mul_add, mul_one, ← mul_assoc, mul_comm (p - 1) p,
    mul_assoc, mul_div_sub_one_pow_sub_one hp k, Nat.mul_sub_one, pow_succ']
  have : p ≤ p * p ^ k := Nat.le_mul_of_pos_right p (Nat.one_le_pow k p (by omega))
  omega

private theorem sum_range_sub_eq_sub_sum (f g : ℕ → ℕ) :
    ∀ {m : ℕ}, (∀ i < m, g i ≤ f i) →
      ∑ i ∈ Finset.range m, (f i - g i) = (∑ i ∈ Finset.range m, f i) - ∑ i ∈ Finset.range m, g i
  | 0, _ => by simp
  | m + 1, hfg => by
    have hfg' : ∀ i < m, g i ≤ f i := fun i hi ↦ hfg i (Nat.lt_succ_of_lt hi)
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      sum_range_sub_eq_sub_sum f g hfg']
    have hle1 : ∑ i ∈ Finset.range m, g i ≤ ∑ i ∈ Finset.range m, f i :=
      Finset.sum_le_sum fun i hi ↦ hfg' i (Finset.mem_range.mp hi)
    have := hfg m (Nat.lt_succ_self m); omega

private theorem sum_Icc_one_eq_sum_range_succ (f : ℕ → ℕ) (hf0 : f 0 = 0) :
    ∀ m : ℕ, ∑ i ∈ Finset.Icc 1 m, f i = ∑ i ∈ Finset.range (m + 1), f i
  | 0 => by simp [hf0]
  | m + 1 => by
    rw [Finset.sum_Icc_succ_top (by omega), sum_Icc_one_eq_sum_range_succ f hf0 m,
      ← Finset.sum_range_succ]

/-- **Legendre's formula in base `p`**: if `n = ∑_{i=0}^m a_i p^i` with `a_i < p` for `0 ≤ i ≤ m`,
then the multiplicity of the prime `p` in `n!` equals `∑_{i=1}^m a_i (p^i - 1) / (p - 1)`. -/
theorem multiplicity_factorial_eq_sum_geom {p m n : ℕ} (hp : p.Prime) (a : ℕ → ℕ)
    (ha : ∀ i ≤ m, a i < p) (hn : n = ∑ i ∈ Finset.range (m + 1), a i * p ^ i) :
    multiplicity p n.factorial = ∑ i ∈ Finset.Icc 1 m, a i * ((p ^ i - 1) / (p - 1)) := by
  let L : List ℕ := (List.range (m + 1)).map a
  have hof : Nat.ofDigits p L = n := (ofDigits_map_range p a (m + 1)).trans hn.symm
  have hL : L.length = m + 1 ∧ ∀ x ∈ L, x < p := ⟨by simp [L], fun x hx ↦ by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    exact ha i (Nat.lt_succ_iff.mp (List.mem_range.mp hi))⟩
  have hmul := hp.sub_one_mul_multiplicity_factorial (n := n)
  rw [← hof, Nat.sum_digits_ofDigits_eq_sum hp.one_lt hL, sum_map_range, hof] at hmul
  have hrhs : (p - 1) * ∑ i ∈ Finset.Icc 1 m, a i * ((p ^ i - 1) / (p - 1)) =
      n - ∑ i ∈ Finset.range (m + 1), a i := by
    rw [sum_Icc_one_eq_sum_range_succ (fun i ↦ a i * ((p ^ i - 1) / (p - 1))) (by simp),
      Finset.mul_sum, hn]
    have hterm : ∀ i ∈ Finset.range (m + 1),
        (p - 1) * (a i * ((p ^ i - 1) / (p - 1))) = a i * p ^ i - a i := fun i _ ↦ by
      rw [← mul_assoc, mul_comm (p - 1) (a i), mul_assoc,
        mul_div_sub_one_pow_sub_one hp.one_lt i, Nat.mul_sub_one]
    rw [Finset.sum_congr rfl hterm]
    exact sum_range_sub_eq_sub_sum (fun i ↦ a i * p ^ i) a fun i _ ↦
      Nat.le_mul_of_pos_right _ (Nat.pow_pos hp.pos)
  exact Nat.eq_of_mul_eq_mul_left (Nat.sub_pos_of_lt hp.one_lt) (hmul.trans hrhs.symm)

/-- Base-`p` formula for `(n!).factorization p`, matching `Sylow.card_eq_multiplicity`. -/
theorem factorization_factorial_eq_sum_geom {p m n : ℕ} (hp : p.Prime) (a : ℕ → ℕ)
    (ha : ∀ i ≤ m, a i < p) (hn : n = ∑ i ∈ Finset.range (m + 1), a i * p ^ i) :
    n.factorial.factorization p = ∑ i ∈ Finset.Icc 1 m, a i * ((p ^ i - 1) / (p - 1)) := by
  rw [Nat.factorization_def _ hp, multiplicity_factorial_eq_sum_geom hp a ha hn]

/-- Multiplicity of a prime `p` in `(p ^ k)!`. -/
theorem multiplicity_factorial_prime_pow {p k : ℕ} (hp : p.Prime) :
    multiplicity p (p ^ k).factorial = (p ^ k - 1) / (p - 1) := by
  let a : ℕ → ℕ := fun i ↦ if i = k then 1 else 0
  have ha : ∀ i ≤ k, a i < p := fun i _ ↦ by dsimp [a]; split_ifs; exacts [hp.one_lt, hp.pos]
  have hk : p ^ k = ∑ i ∈ Finset.range (k + 1), a i * p ^ i := by simp [a, Finset.mem_range]
  rw [multiplicity_factorial_eq_sum_geom hp a ha hk]
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  · have hmem : k ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hk0, le_rfl⟩
    simp [a, hmem]

/-- Prime factorization exponent of `p` in `(p ^ k)!`. -/
theorem factorization_factorial_prime_pow {p k : ℕ} (hp : p.Prime) :
    (p ^ k).factorial.factorization p = (p ^ k - 1) / (p - 1) := by
  rw [Nat.factorization_def _ hp, multiplicity_factorial_prime_pow hp]

/-- Closed-form prime factorization exponent of `p` in `(p ^ k - 1)!`. -/
theorem factorization_factorial_prime_pow_sub_one_eq {p k : ℕ} (hp : p.Prime) :
    (p ^ k - 1).factorial.factorization p = (p ^ k - 1) / (p - 1) - k := by
  have hpos : 0 < p ^ k := Nat.pow_pos hp.pos
  have hfac : (p ^ k).factorial = p ^ k * (p ^ k - 1).factorial := by
    conv_lhs => rw [← Nat.sub_add_cancel hpos, Nat.factorial_succ, Nat.sub_add_cancel hpos]
  have h1 := congrArg (fun x : ℕ ↦ x.factorization p) hfac
  rw [Nat.factorization_mul hpos.ne' (Nat.factorial_ne_zero _), Finsupp.add_apply,
    hp.factorization_pow, Finsupp.single_eq_same, factorization_factorial_prime_pow hp] at h1
  omega

private theorem sum_pred_mul_pow {p : ℕ} (hp : 0 < p) :
    ∀ m : ℕ, ∑ i ∈ Finset.range m, (p - 1) * p ^ i = p ^ m - 1
  | 0 => by simp
  | m + 1 => by rw [Finset.sum_range_succ, sum_pred_mul_pow hp m, pow_succ_sub_one_eq hp m]

/-- Multiplicity of a prime `p` in `(p ^ k - 1)!` expanded along base-`p` digits `p - 1`. -/
theorem multiplicity_factorial_prime_pow_sub_one {p k : ℕ} (hp : p.Prime) (hk : 0 < k) :
    multiplicity p (p ^ k - 1).factorial =
      ∑ i ∈ Finset.Icc 1 (k - 1), (p - 1) * ((p ^ i - 1) / (p - 1)) := by
  refine multiplicity_factorial_eq_sum_geom hp (fun _ ↦ p - 1)
    (fun _ _ ↦ Nat.sub_lt hp.pos zero_lt_one) ?_
  rw [Nat.sub_add_cancel hk, sum_pred_mul_pow hp.pos k]

/-- Prime factorization exponent of `p` in `(p ^ k - 1)!` expanded along base-`p` digits `p - 1`. -/
theorem factorization_factorial_prime_pow_sub_one {p k : ℕ} (hp : p.Prime) (hk : 0 < k) :
    (p ^ k - 1).factorial.factorization p =
      ∑ i ∈ Finset.Icc 1 (k - 1), (p - 1) * ((p ^ i - 1) / (p - 1)) := by
  rw [Nat.factorization_def _ hp, multiplicity_factorial_prime_pow_sub_one hp hk]

/-! ### Canonical blocks `Ω`, point-fixing symmetric subgroups, and wreath generators `σ_k` -/

/-- The canonical interval `Ω = {1, …, n}` of cardinality `n` in `ℕ`. -/
def omegaSet (n : ℕ) : Finset ℕ := Finset.Icc 1 n
@[simp, grind =] theorem mem_omegaSet {n x : ℕ} : x ∈ omegaSet n ↔ 1 ≤ x ∧ x ≤ n := Finset.mem_Icc
@[simp] theorem card_omegaSet (n : ℕ) : (omegaSet n).card = n := by simp [omegaSet]

/-- The `i`-th block `Ω_{k, i} = {1 + i p^k, …, p^k + i p^k}` of cardinality `p^k` in `ℕ`. -/
def omegaBlock (p k : ℕ) (i : Fin p) : Finset ℕ :=
  Finset.Icc (1 + i.val * p ^ k) (p ^ k + i.val * p ^ k)
@[simp, grind =] theorem mem_omegaBlock {p k : ℕ} {i : Fin p} {x : ℕ} :
    x ∈ omegaBlock p k i ↔ 1 + i.val * p ^ k ≤ x ∧ x ≤ p ^ k + i.val * p ^ k := Finset.mem_Icc
@[simp] theorem card_omegaBlock (p k : ℕ) (i : Fin p) : (omegaBlock p k i).card = p ^ k := by
  rw [omegaBlock, Nat.card_Icc]; omega

/-- The initial prime-power interval `Ω_k = {1, …, p^k}` of cardinality `p^k` in `ℕ`. -/
def omegaPow (p k : ℕ) : Finset ℕ := Finset.Icc 1 (p ^ k)
@[simp, grind =] theorem mem_omegaPow {p k x : ℕ} : x ∈ omegaPow p k ↔ 1 ≤ x ∧ x ≤ p ^ k :=
  Finset.mem_Icc
@[simp] theorem card_omegaPow (p k : ℕ) : (omegaPow p k).card = p ^ k := by simp [omegaPow]
theorem omegaPow_eq_omegaSet (p k : ℕ) : omegaPow p k = omegaSet (p ^ k) := by rfl
@[simp] theorem omegaBlock_zero {p : ℕ} [NeZero p] (k : ℕ) : omegaBlock p k 0 = omegaPow p k := by
  simp [omegaBlock, omegaPow]
theorem omegaBlock_mk_zero {p : ℕ} (hp : 0 < p) (k : ℕ) :
    omegaBlock p k ⟨0, hp⟩ = omegaPow p k := by simp [omegaBlock, omegaPow]
theorem omegaPow_mono {p k₁ k₂ : ℕ} (hp : 0 < p) (hk : k₁ ≤ k₂) :
    omegaPow p k₁ ⊆ omegaPow p k₂ := Finset.Icc_subset_Icc_right (Nat.pow_le_pow_right hp hk)

theorem omegaBlock_subset_omegaPow_succ (p k : ℕ) (i : Fin p) :
    omegaBlock p k i ⊆ omegaPow p (k + 1) := fun x hx ↦ by
  rw [mem_omegaBlock] at hx; rw [mem_omegaPow, pow_succ']
  have hle : p ^ k + i.val * p ^ k ≤ p * p ^ k := by
    calc p ^ k + i.val * p ^ k = (i.val + 1) * p ^ k := by ring
      _ ≤ p * p ^ k := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt i.isLt)
  exact ⟨by omega, hx.2.trans hle⟩

theorem omegaBlock_subset_omegaPow {p k : ℕ} (hk : 0 < k) (i : Fin p) :
    omegaBlock p (k - 1) i ⊆ omegaPow p k := by
  simpa [Nat.sub_add_cancel hk] using omegaBlock_subset_omegaPow_succ p (k - 1) i

/-- The subgroup `S_S ≤ Perm Ω` of permutations fixing every point outside `S`. -/
def symSubgroup {Ω : Type*} (S : Set Ω) : Subgroup (Equiv.Perm Ω) where
  carrier := {g | ∀ x ∉ S, g x = x}
  one_mem' _ _ := rfl
  mul_mem' hg₁ hg₂ x hx := by simp [hg₁ x hx, hg₂ x hx]
  inv_mem' hg x hx := Equiv.Perm.inv_eq_iff_eq.mpr (hg x hx).symm
@[simp, grind =] theorem mem_symSubgroup {Ω : Type*} {S : Set Ω} {g : Equiv.Perm Ω} :
    g ∈ symSubgroup S ↔ ∀ x ∉ S, g x = x := by rfl

theorem apply_mem_iff_of_mem_symSubgroup {Ω : Type*} {S : Set Ω} {g : Equiv.Perm Ω}
    (hg : g ∈ symSubgroup S) (x : Ω) : g x ∈ S ↔ x ∈ S := by
  refine ⟨fun hgx ↦ Classical.byContradiction fun hx ↦ hx (hg x hx ▸ hgx), fun hx ↦ ?_⟩
  by_contra hgx
  have hinv : g⁻¹ (g x) = g x := (symSubgroup S).inv_mem hg (g x) hgx
  exact hgx ((g.symm_apply_apply x ▸ hinv) ▸ hx)

/-- Inclusion of sets induces inclusion of point-fixing symmetric subgroups. -/
theorem symSubgroup_mono {Ω : Type*} {S₁ S₂ : Set Ω} (h : S₁ ⊆ S₂) :
    symSubgroup S₁ ≤ symSubgroup S₂ := fun _ hg x hx ↦ hg x fun hx₁ ↦ hx (h hx₁)

/-- Conjugating `symSubgroup S` by `τ : Perm Ω` moves its support to `τ '' S`. -/
theorem conj_symSubgroup {Ω : Type*} (τ : Equiv.Perm Ω) (S : Set Ω) :
    MulAut.conj τ • symSubgroup S = symSubgroup (τ '' S) := by
  ext g
  simp only [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, MulAut.smul_def, mem_symSubgroup]
  refine ⟨fun hg x hx ↦ ?_, fun hg y hy ↦ ?_⟩
  · simpa [MulAut.conj_apply, mul_assoc] using
      congrArg τ (hg (τ⁻¹ x) fun h ↦ hx ⟨τ⁻¹ x, h, by simp⟩)
  · simpa [MulAut.conj_apply, mul_assoc] using
      congrArg (⇑τ⁻¹) (hg (τ y) fun ⟨z, hz, hzy⟩ ↦ hy (τ.injective hzy ▸ hz))

/-- Permutations supported in disjoint sets commute. -/
theorem commute_of_mem_symSubgroup_disjoint {Ω : Type*} {S₁ S₂ : Set Ω}
    (hdisj : Disjoint S₁ S₂) {g₁ g₂ : Equiv.Perm Ω}
    (hg₁ : g₁ ∈ symSubgroup S₁) (hg₂ : g₂ ∈ symSubgroup S₂) : Commute g₁ g₂ := by
  refine Equiv.Perm.Disjoint.commute fun x ↦ ?_
  by_cases hx : x ∈ S₁
  · exact Or.inr (hg₂ x (Set.disjoint_left.mp hdisj hx))
  · exact Or.inl (hg₁ x hx)

/-- Point-fixing symmetric subgroups on disjoint sets have trivial intersection. -/
theorem disjoint_symSubgroup_of_disjoint {Ω : Type*} {S₁ S₂ : Set Ω}
    (hdisj : Disjoint S₁ S₂) : Disjoint (symSubgroup S₁) (symSubgroup S₂) := by
  rw [Subgroup.disjoint_def]; intro g hg₁ hg₂; ext x
  by_cases hx : x ∈ S₁
  · exact hg₂ x (Set.disjoint_left.mp hdisj hx)
  · exact hg₁ x hx

/-- Canonical isomorphism between `Perm S` (for `S : Finset Ω`) and `symSubgroup (S : Set Ω)`. -/
def symSubgroupEquiv {Ω : Type*} [DecidableEq Ω] (S : Finset Ω) :
    Equiv.Perm S ≃* symSubgroup (S : Set Ω) where
  toFun f := ⟨Equiv.Perm.ofSubtype f, fun _ hx ↦ Equiv.Perm.ofSubtype_apply_of_not_mem f hx⟩
  invFun g := g.1.subtypePerm fun x ↦ apply_mem_iff_of_mem_symSubgroup g.2 x
  left_inv f := Equiv.Perm.subtypePerm_ofSubtype f
  right_inv g := Subtype.ext <| Equiv.Perm.ofSubtype_subtypePerm _ fun x hne ↦
    Classical.byContradiction fun hx ↦ hne (g.2 x hx)
  map_mul' f₁ f₂ := Subtype.ext (map_mul Equiv.Perm.ofSubtype f₁ f₂)
@[simp] theorem coe_symSubgroupEquiv_apply {Ω : Type*} [DecidableEq Ω] (S : Finset Ω)
    (f : Equiv.Perm S) : (symSubgroupEquiv S f : Equiv.Perm Ω) = Equiv.Perm.ofSubtype f := by rfl
@[simp] theorem symSubgroupEquiv_symm_apply_coe {Ω : Type*} [DecidableEq Ω] (S : Finset Ω)
    (g : symSubgroup (S : Set Ω)) (x : S) :
    ((symSubgroupEquiv S).symm g x : Ω) = (g : Equiv.Perm Ω) x := by rfl
@[simp] theorem ofSubtype_symSubgroupEquiv_symm {Ω : Type*} [DecidableEq Ω] (S : Finset Ω)
    (g : symSubgroup (S : Set Ω)) :
    Equiv.Perm.ofSubtype ((symSubgroupEquiv S).symm g) = (g : Equiv.Perm Ω) :=
  congrArg Subtype.val ((symSubgroupEquiv S).apply_symm_apply g)
@[simp] theorem range_ofSubtype_eq_symSubgroup {Ω : Type*} [DecidableEq Ω] (S : Finset Ω) :
    (Equiv.Perm.ofSubtype (p := (· ∈ S))).range = symSubgroup (S : Set Ω) := by
  ext g
  exact ⟨fun ⟨f, hf⟩ x hx ↦ hf ▸ Equiv.Perm.ofSubtype_apply_of_not_mem f hx, fun hg ↦
    ⟨(symSubgroupEquiv S).symm ⟨g, hg⟩,
      congrArg Subtype.val ((symSubgroupEquiv S).apply_symm_apply ⟨g, hg⟩)⟩⟩
/-- The point-fixing symmetric subgroup `symSubgroup (S : Set Ω)` on a finite subset `S` is
finite. -/
instance instFiniteSymSubgroup {Ω : Type*} (S : Finset Ω) : Finite (symSubgroup (S : Set Ω)) := by
  classical exact Finite.of_equiv (Equiv.Perm S) (symSubgroupEquiv S).toEquiv

/-- The cardinality of `symSubgroup (S : Set Ω)` for a finite set `S` is `|S|!`. -/
theorem natCard_symSubgroup {Ω : Type*} (S : Finset Ω) :
    Nat.card (symSubgroup (S : Set Ω)) = S.card.factorial := by
  classical
  rw [← Nat.card_congr (symSubgroupEquiv S).toEquiv, Nat.card_eq_fintype_card,
    Fintype.card_perm, Fintype.card_coe]

private theorem shift_mod_cancel {m a b : ℕ} (hm : 0 < m) (hab : a + b = m) {x : ℕ}
    (hx : x ∈ Finset.Icc 1 m) :
    ((x - 1 + a) % m + 1 - 1 + b) % m + 1 = x ∧ (x - 1 + a) % m + 1 ∈ Finset.Icc 1 m := by
  rw [Finset.mem_Icc] at hx
  have hlt : (x - 1 + a) % m < m := Nat.mod_lt _ hm
  refine ⟨?_, Finset.mem_Icc.mpr ⟨Nat.le_add_left 1 _, Nat.succ_le_of_lt hlt⟩⟩
  rw [Nat.add_sub_cancel, Nat.mod_add_mod, add_assoc, hab, Nat.add_mod_right,
    Nat.mod_eq_of_lt (by omega)]
  omega

/-- The block-cycling permutation `σ_k : Perm ℕ`, equal to `1` when `k = 0` or `p = 0`, and
mapping `x ∈ Ω_k` to `((x - 1 + p^{k-1}) mod p^k) + 1` while fixing `x ∉ Ω_k` for `p, k ≥ 1`. -/
def sigmaNat (p k : ℕ) : Equiv.Perm ℕ :=
  if h : k = 0 ∨ p = 0 then 1
  else
    { toFun := fun x ↦ if x ∈ omegaPow p k then (x - 1 + p ^ (k - 1)) % p ^ k + 1 else x
      invFun := fun x ↦ if x ∈ omegaPow p k then (x - 1 + (p - 1) * p ^ (k - 1)) % p ^ k + 1 else x
      left_inv := fun x ↦ by
        push Not at h
        have hpk : 0 < p ^ k := Nat.pow_pos (Nat.pos_of_ne_zero h.2)
        have hsum : p ^ (k - 1) + (p - 1) * p ^ (k - 1) = p ^ k := by
          calc p ^ (k - 1) + (p - 1) * p ^ (k - 1) = (1 + (p - 1)) * p ^ (k - 1) := by ring
            _ = p * p ^ (k - 1) := by congr 1; omega
            _ = p ^ k := by rw [← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero h.1)]
        by_cases hx : x ∈ omegaPow p k
        · obtain ⟨hc, hm⟩ := shift_mod_cancel hpk hsum hx
          have hm' : (x - 1 + p ^ (k - 1)) % p ^ k + 1 ∈ omegaPow p k := hm
          simp only [hx, ↓reduceIte, hm', hc]
        · simp [hx]
      right_inv := fun x ↦ by
        push Not at h
        have hpk : 0 < p ^ k := Nat.pow_pos (Nat.pos_of_ne_zero h.2)
        have hsum : (p - 1) * p ^ (k - 1) + p ^ (k - 1) = p ^ k := by
          calc (p - 1) * p ^ (k - 1) + p ^ (k - 1) = ((p - 1) + 1) * p ^ (k - 1) := by ring
            _ = p * p ^ (k - 1) := by congr 1; omega
            _ = p ^ k := by rw [← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero h.1)]
        by_cases hx : x ∈ omegaPow p k
        · obtain ⟨hc, hm⟩ := shift_mod_cancel hpk hsum hx
          have hm' : (x - 1 + (p - 1) * p ^ (k - 1)) % p ^ k + 1 ∈ omegaPow p k := hm
          simp only [hx, ↓reduceIte, hm', hc]
        · simp [hx] }

@[simp] theorem sigmaNat_zero (p : ℕ) : sigmaNat p 0 = 1 := by rfl
@[simp] theorem sigmaNat_zero_left (k : ℕ) : sigmaNat 0 k = 1 := by simp [sigmaNat]
theorem sigmaNat_apply_of_mem {p k x : ℕ} (hp : 0 < p) (hk : 0 < k) (hx : x ∈ omegaPow p k) :
    sigmaNat p k x = (x - 1 + p ^ (k - 1)) % p ^ k + 1 := by
  unfold sigmaNat; split_ifs with h
  · omega
  · rw [Equiv.coe_fn_mk, ite_eq_left_iff.mpr fun hnx ↦ (hnx hx).elim]
theorem sigmaNat_apply_of_notMem {p k x : ℕ} (hx : x ∉ omegaPow p k) : sigmaNat p k x = x := by
  unfold sigmaNat; split_ifs with h
  · rfl
  · rw [Equiv.coe_fn_mk, ite_eq_right_iff.mpr fun hmx ↦ (hx hmx).elim]

/-- Every `σ_k` belongs to `symSubgroup (Ω_k : Set ℕ)`. -/
theorem sigmaNat_mem_symSubgroup (p k : ℕ) : sigmaNat p k ∈ symSubgroup (omegaPow p k : Set ℕ) :=
  fun _ hx ↦ sigmaNat_apply_of_notMem (by simpa using hx)

/-- Evaluation of `σ_k` on `j + r * p^{k-1}` when `1 ≤ j ≤ p^{k-1}` and `r + 1 < p`. -/
theorem sigmaNat_apply_add_mul {p k j r : ℕ} (hp : 0 < p) (hk : 0 < k) (hj1 : 1 ≤ j)
    (hj2 : j ≤ p ^ (k - 1)) (hr : r + 1 < p) :
    sigmaNat p k (j + r * p ^ (k - 1)) = j + (r + 1) * p ^ (k - 1) := by
  have hle2 : (r + 2) * p ^ (k - 1) ≤ p ^ k := by
    rw [← Nat.sub_add_cancel hk, pow_succ']; exact Nat.mul_le_mul_right _ (by omega)
  have hexp1 : (r + 1) * p ^ (k - 1) = r * p ^ (k - 1) + p ^ (k - 1) := by ring
  have hexp2 : (r + 2) * p ^ (k - 1) = (r + 1) * p ^ (k - 1) + p ^ (k - 1) := by ring
  rw [sigmaNat_apply_of_mem hp hk (mem_omegaPow.mpr ⟨by omega, by omega⟩),
    show j + r * p ^ (k - 1) - 1 + p ^ (k - 1) = j - 1 + (r + 1) * p ^ (k - 1) by omega,
    Nat.mod_eq_of_lt (by omega)]
  omega

/-- Evaluation of `σ_k` on `j + (p - 1) * p^{k-1}` (`1 ≤ j ≤ p^{k-1}`), wrapping around to `j`. -/
theorem sigmaNat_apply_last_block {p k j : ℕ} (hp : 0 < p) (hk : 0 < k) (hj1 : 1 ≤ j)
    (hj2 : j ≤ p ^ (k - 1)) : sigmaNat p k (j + (p - 1) * p ^ (k - 1)) = j := by
  have hsum : p ^ (k - 1) + (p - 1) * p ^ (k - 1) = p ^ k := by
    calc p ^ (k - 1) + (p - 1) * p ^ (k - 1) = (1 + (p - 1)) * p ^ (k - 1) := by ring
      _ = p * p ^ (k - 1) := by congr 1; omega
      _ = p ^ k := by rw [← pow_succ', Nat.sub_add_cancel hk]
  rw [sigmaNat_apply_of_mem hp hk (mem_omegaPow.mpr ⟨by omega, by omega⟩),
    show j + (p - 1) * p ^ (k - 1) - 1 + p ^ (k - 1) = j - 1 + p ^ k by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem pow_sigmaNat_apply_nat {p k j : ℕ} (hp : 0 < p) (hk : 0 < k) (hj1 : 1 ≤ j)
    (hj2 : j ≤ p ^ (k - 1)) : ∀ r < p, (sigmaNat p k ^ r) j = j + r * p ^ (k - 1)
  | 0, _ => by simp
  | r + 1, hr => by
    rw [pow_succ', Equiv.Perm.mul_apply, pow_sigmaNat_apply_nat hp hk hj1 hj2 r (by omega)]
    exact sigmaNat_apply_add_mul hp hk hj1 hj2 hr

/-- For `1 ≤ j ≤ p^{k-1}` and `i : Fin p`, `(σ_k ^ i) j = j + i * p^{k-1}`. -/
theorem pow_sigmaNat_apply {p k j : ℕ} (hp : 0 < p) (hk : 0 < k) (hj1 : 1 ≤ j)
    (hj2 : j ≤ p ^ (k - 1)) (i : Fin p) :
    (sigmaNat p k ^ i.val) j = j + i.val * p ^ (k - 1) :=
  pow_sigmaNat_apply_nat hp hk hj1 hj2 i.val i.isLt

/-! ### Canonical wreath subgroups `P_k`, `P_k^{σ_{k+1}^i}`, `Q_k`, and finite-domain bridges -/

/-- The subgroup `P_k = ⟨σ_0, …, σ_k⟩ ≤ Perm ℕ`. -/
def subgroupPkNat (p k : ℕ) : Subgroup (Equiv.Perm ℕ) :=
  Subgroup.closure (sigmaNat p '' Set.Iic k)
@[simp] theorem subgroupPkNat_zero (p : ℕ) : subgroupPkNat p 0 = ⊥ := by
  have hset : sigmaNat p '' Set.Iic 0 = {(1 : Equiv.Perm ℕ)} := by
    ext g
    simp only [Set.mem_image, Set.mem_Iic, Nat.le_zero, exists_eq_left, sigmaNat_zero,
      Set.mem_singleton_iff, eq_comm]
  rw [subgroupPkNat, hset, Subgroup.closure_singleton_one]
theorem sigmaNat_mem_subgroupPkNat {p i k : ℕ} (hik : i ≤ k) :
    sigmaNat p i ∈ subgroupPkNat p k := Subgroup.subset_closure ⟨i, hik, rfl⟩
theorem subgroupPkNat_mono {p k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    subgroupPkNat p k₁ ≤ subgroupPkNat p k₂ :=
  Subgroup.closure_mono (Set.image_mono (Set.Iic_subset_Iic.mpr hk))

/-- Recursive generation `P_{k+1} = P_k ⊔ ⟨σ_{k+1}⟩`. -/
theorem subgroupPkNat_succ (p k : ℕ) :
    subgroupPkNat p (k + 1) = subgroupPkNat p k ⊔ Subgroup.zpowers (sigmaNat p (k + 1)) := by
  have hiic : Set.Iic (k + 1) = Set.Iic k ∪ {k + 1} := by
    ext m; simp only [Set.mem_Iic, Set.mem_union, Set.mem_singleton_iff]; omega
  rw [subgroupPkNat, hiic, Set.image_union, Set.image_singleton, Subgroup.closure_union,
    ← Subgroup.zpowers_eq_closure]; rfl

/-- `P_k` is supported inside `Ω_k`, i.e., `P_k ≤ symSubgroup (Ω_k : Set ℕ)`. -/
theorem subgroupPkNat_le_symSubgroup (p k : ℕ) :
    subgroupPkNat p k ≤ symSubgroup (omegaPow p k : Set ℕ) := by
  rw [subgroupPkNat, Subgroup.closure_le]; rintro _ ⟨i, hi, rfl⟩
  rcases eq_or_ne p 0 with rfl | hp0
  · simp
  · exact symSubgroup_mono (Finset.coe_subset.mpr (omegaPow_mono (Nat.pos_of_ne_zero hp0) hi))
      (sigmaNat_mem_symSubgroup p i)

/-- The `i`-th conjugate block subgroup `P_k^{σ_{k+1}^i} ≤ Perm ℕ`. -/
def subgroupPkBlockNat (p k : ℕ) (i : Fin p) : Subgroup (Equiv.Perm ℕ) :=
  MulAut.conj (sigmaNat p (k + 1) ^ i.val) • subgroupPkNat p k

theorem subgroupPkBlockNat_def (p k : ℕ) (i : Fin p) :
    subgroupPkBlockNat p k i = MulAut.conj (sigmaNat p (k + 1) ^ i.val) • subgroupPkNat p k := by
  rfl
theorem subgroupPkBlockNat_sub_one {p k : ℕ} (hk : 0 < k) (i : Fin p) :
    subgroupPkBlockNat p (k - 1) i =
      MulAut.conj (sigmaNat p k ^ i.val) • subgroupPkNat p (k - 1) := by
  rw [subgroupPkBlockNat, Nat.sub_add_cancel hk]
@[simp] theorem subgroupPkBlockNat_zero {p : ℕ} [NeZero p] (k : ℕ) :
    subgroupPkBlockNat p k 0 = subgroupPkNat p k := by simp [subgroupPkBlockNat]
theorem subgroupPkBlockNat_mk_zero {p : ℕ} (hp : 0 < p) (k : ℕ) :
    subgroupPkBlockNat p k ⟨0, hp⟩ = subgroupPkNat p k := by simp [subgroupPkBlockNat]
theorem subgroupPkBlockNat_le_subgroupPkNat_succ (p k : ℕ) (i : Fin p) :
    subgroupPkBlockNat p k i ≤ subgroupPkNat p (k + 1) :=
  Subgroup.conj_smul_le_of_le (subgroupPkNat_mono (Nat.le_succ k))
    ⟨sigmaNat p (k + 1) ^ i.val, pow_mem (sigmaNat_mem_subgroupPkNat le_rfl) i.val⟩
theorem subgroupPkBlockNat_sub_one_le_subgroupPkNat {p k : ℕ} (hk : 0 < k) (i : Fin p) :
    subgroupPkBlockNat p (k - 1) i ≤ subgroupPkNat p k := by
  simpa [Nat.sub_add_cancel hk] using subgroupPkBlockNat_le_subgroupPkNat_succ p (k - 1) i

/-- The point-stabilizer Sylow subgroup `Q_k ≤ P_k`, satisfying `Q_0 = ⊥`, `Q_1 = ⊥`, and
`Q_{k+1} = ⟨Q_k, P_k^{σ_{k+1}}, …, P_k^{σ_{k+1}^{p-1}}⟩`. -/
def subgroupQkNat (p : ℕ) : ℕ → Subgroup (Equiv.Perm ℕ)
  | 0 => ⊥
  | k + 1 =>
    subgroupQkNat p k ⊔
      ⨆ (i : Fin p) (_ : 0 < i.val), MulAut.conj (sigmaNat p (k + 1) ^ i.val) • subgroupPkNat p k
@[simp] theorem subgroupQkNat_zero (p : ℕ) : subgroupQkNat p 0 = ⊥ := by rfl
theorem subgroupQkNat_succ (p k : ℕ) :
    subgroupQkNat p (k + 1) = subgroupQkNat p k ⊔
      ⨆ (i : Fin p) (_ : 0 < i.val),
        MulAut.conj (sigmaNat p (k + 1) ^ i.val) • subgroupPkNat p k := by rfl
@[simp] theorem subgroupQkNat_one (p : ℕ) : subgroupQkNat p 1 = ⊥ := by simp [subgroupQkNat]

/-- Transport isomorphism between `H.comap ofSubtype` and `H` whenever `H` is supported on `S`. -/
noncomputable def comapOfSubtypeMulEquiv {S : Finset ℕ} {H : Subgroup (Equiv.Perm ℕ)}
    (hH : (H.comap (Equiv.Perm.ofSubtype (p := (· ∈ S)))).map Equiv.Perm.ofSubtype = H) :
    H.comap (Equiv.Perm.ofSubtype (p := (· ∈ S))) ≃* H :=
  ((H.comap Equiv.Perm.ofSubtype).equivMapOfInjective Equiv.Perm.ofSubtype
    Equiv.Perm.ofSubtype_injective).trans (MulEquiv.subgroupCongr hH)

/-- The generator `σ_k` restricted to `Perm (omegaPow p k)`. -/
def sigmaPerm (p k : ℕ) : Equiv.Perm (omegaPow p k) :=
  (symSubgroupEquiv (omegaPow p k)).symm ⟨sigmaNat p k, sigmaNat_mem_symSubgroup p k⟩

@[simp] theorem ofSubtype_sigmaPerm (p k : ℕ) :
    Equiv.Perm.ofSubtype (sigmaPerm p k) = sigmaNat p k :=
  congrArg Subtype.val ((symSubgroupEquiv (omegaPow p k)).apply_symm_apply _)
@[simp] theorem sigmaPerm_apply_coe (p k : ℕ) (x : omegaPow p k) :
    (sigmaPerm p k x : ℕ) = sigmaNat p k x := by rfl

/-- The generator `σ_k` restricted to `Perm Ω` for any `Ω : Finset ℕ` containing `Ω_k`. -/
def sigmaIn (p k : ℕ) (Ω : Finset ℕ) (hΩ : omegaPow p k ⊆ Ω) : Equiv.Perm Ω :=
  (symSubgroupEquiv Ω).symm
    ⟨sigmaNat p k, symSubgroup_mono (Finset.coe_subset.mpr hΩ) (sigmaNat_mem_symSubgroup p k)⟩

@[simp] theorem ofSubtype_sigmaIn (p k : ℕ) (Ω : Finset ℕ) (hΩ : omegaPow p k ⊆ Ω) :
    Equiv.Perm.ofSubtype (sigmaIn p k Ω hΩ) = sigmaNat p k :=
  congrArg Subtype.val ((symSubgroupEquiv Ω).apply_symm_apply _)
@[simp] theorem sigmaIn_apply_coe (p k : ℕ) (Ω : Finset ℕ) (hΩ : omegaPow p k ⊆ Ω) (x : Ω) :
    (sigmaIn p k Ω hΩ x : ℕ) = sigmaNat p k x := by rfl

/-- The subgroup `P_k` transported to `Perm (omegaPow p k)`. -/
def subgroupPk (p k : ℕ) : Subgroup (Equiv.Perm (omegaPow p k)) :=
  (subgroupPkNat p k).comap Equiv.Perm.ofSubtype
@[simp, grind =] theorem mem_subgroupPk {p k : ℕ} {f : Equiv.Perm (omegaPow p k)} :
    f ∈ subgroupPk p k ↔ Equiv.Perm.ofSubtype f ∈ subgroupPkNat p k := by rfl
@[simp] theorem map_ofSubtype_subgroupPk (p k : ℕ) :
    (subgroupPk p k).map Equiv.Perm.ofSubtype = subgroupPkNat p k :=
  Subgroup.map_comap_eq_self
    ((range_ofSubtype_eq_symSubgroup (omegaPow p k)).symm ▸ subgroupPkNat_le_symSubgroup p k)

/-- Canonical isomorphism between `subgroupPk p k` and `subgroupPkNat p k`. -/
noncomputable def subgroupPkMulEquiv (p k : ℕ) : subgroupPk p k ≃* subgroupPkNat p k :=
  comapOfSubtypeMulEquiv (map_ofSubtype_subgroupPk p k)

/-- The subgroup `P_k` transported to `Perm Ω` for `Ω : Finset ℕ`. -/
def subgroupPkIn (p k : ℕ) (Ω : Finset ℕ) : Subgroup (Equiv.Perm Ω) :=
  (subgroupPkNat p k).comap Equiv.Perm.ofSubtype
@[simp, grind =] theorem mem_subgroupPkIn {p k : ℕ} {Ω : Finset ℕ} {f : Equiv.Perm Ω} :
    f ∈ subgroupPkIn p k Ω ↔ Equiv.Perm.ofSubtype f ∈ subgroupPkNat p k := by rfl
@[simp] theorem map_ofSubtype_subgroupPkIn {p k : ℕ} {Ω : Finset ℕ} (hΩ : omegaPow p k ⊆ Ω) :
    (subgroupPkIn p k Ω).map Equiv.Perm.ofSubtype = subgroupPkNat p k :=
  Subgroup.map_comap_eq_self <| (range_ofSubtype_eq_symSubgroup Ω).symm ▸
    (subgroupPkNat_le_symSubgroup p k).trans (symSubgroup_mono (Finset.coe_subset.mpr hΩ))
theorem subgroupPkIn_le_symSubgroup (p k : ℕ) (Ω : Finset ℕ) :
    subgroupPkIn p k Ω ≤ symSubgroup {x : Ω | (x : ℕ) ∈ omegaPow p k} := fun _ hf x hx ↦
  Subtype.ext (by simpa using subgroupPkNat_le_symSubgroup p k hf (x : ℕ) (by simpa using hx))
theorem sigmaIn_mem_subgroupPkIn {p i k : ℕ} {Ω : Finset ℕ} (hik : i ≤ k)
    (hΩ : omegaPow p i ⊆ Ω) : sigmaIn p i Ω hΩ ∈ subgroupPkIn p k Ω := by
  rw [mem_subgroupPkIn, ofSubtype_sigmaIn]; exact sigmaNat_mem_subgroupPkNat hik

/-- The block subgroup `P_k^{σ_{k+1}^i}` transported to `Perm (omegaBlock p k i)`. -/
def subgroupPkBlock (p k : ℕ) (i : Fin p) : Subgroup (Equiv.Perm (omegaBlock p k i)) :=
  (subgroupPkBlockNat p k i).comap Equiv.Perm.ofSubtype
theorem subgroupPkBlock_def (p k : ℕ) (i : Fin p) :
    subgroupPkBlock p k i = (subgroupPkBlockNat p k i).comap Equiv.Perm.ofSubtype := by rfl
@[simp, grind =] theorem mem_subgroupPkBlock {p k : ℕ} {i : Fin p}
    {f : Equiv.Perm (omegaBlock p k i)} :
    f ∈ subgroupPkBlock p k i ↔ Equiv.Perm.ofSubtype f ∈ subgroupPkBlockNat p k i := by rfl

/-- The block subgroup `P_k^{σ_{k+1}^i}` transported to `Perm Ω` for `Ω : Finset ℕ`. -/
def subgroupPkBlockIn (p k : ℕ) (i : Fin p) (Ω : Finset ℕ) : Subgroup (Equiv.Perm Ω) :=
  (subgroupPkBlockNat p k i).comap Equiv.Perm.ofSubtype
@[simp, grind =] theorem mem_subgroupPkBlockIn {p k : ℕ} {i : Fin p} {Ω : Finset ℕ}
    {f : Equiv.Perm Ω} :
    f ∈ subgroupPkBlockIn p k i Ω ↔ Equiv.Perm.ofSubtype f ∈ subgroupPkBlockNat p k i := by rfl

/-- The subgroup `Q_k` transported to `Perm ((omegaPow p k).erase 1)`. -/
def subgroupQk (p k : ℕ) : Subgroup (Equiv.Perm ((omegaPow p k).erase 1)) :=
  (subgroupQkNat p k).comap Equiv.Perm.ofSubtype
theorem subgroupQk_def (p k : ℕ) :
    subgroupQk p k = (subgroupQkNat p k).comap Equiv.Perm.ofSubtype := by rfl
@[simp, grind =] theorem mem_subgroupQk {p k : ℕ} {f : Equiv.Perm ((omegaPow p k).erase 1)} :
    f ∈ subgroupQk p k ↔ Equiv.Perm.ofSubtype f ∈ subgroupQkNat p k := by rfl

/-- The subgroup `Q_k` transported to `Perm Ω` for `Ω : Finset ℕ`. -/
def subgroupQkIn (p k : ℕ) (Ω : Finset ℕ) : Subgroup (Equiv.Perm Ω) :=
  (subgroupQkNat p k).comap Equiv.Perm.ofSubtype
@[simp, grind =] theorem mem_subgroupQkIn {p k : ℕ} {Ω : Finset ℕ} {f : Equiv.Perm Ω} :
    f ∈ subgroupQkIn p k Ω ↔ Equiv.Perm.ofSubtype f ∈ subgroupQkNat p k := by rfl

end Papers.arxiv_2603_09369
