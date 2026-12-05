module

public import Papers.arxiv_2604_13967.CharSum
public import Papers.arxiv_2604_13967.Trinomial

import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Quadratic Character Sums, Artin–Schreier Fibers, and Kloosterman Identities over $\mathbb{F}_q$

This module establishes the character-sum evaluations over a finite field $E_q$ of cardinality
$q = 2^m$ ($m \ge 1$) that underpin the off-diagonal pair count in Lemma 4 of
Haode Yan and Kangquan Li, *A class of locally differentially $4$-uniform power functions with Niho
exponents* (`arXiv:2604.13967v1`).

## Main declarations

- `Papers.arxiv_2604_13967.stdAddChar₂_zero`,
  `Papers.arxiv_2604_13967.stdAddChar₂_add`,
  `Papers.arxiv_2604_13967.stdAddChar₂_apply_sq`,
  `Papers.arxiv_2604_13967.stdAddChar₂_apply_eq_one_or_neg_one`,
  `Papers.arxiv_2604_13967.stdAddChar₂_one`,
  `Papers.arxiv_2604_13967.stdAddChar₂_one_of_even`,
  `Papers.arxiv_2604_13967.stdAddChar₂_one_of_odd`,
  `Papers.arxiv_2604_13967.sum_stdAddChar₂`,
  `Papers.arxiv_2604_13967.sum_erase_zero_stdAddChar₂`: basic properties of $\psi_q$, evaluation
  $\psi_q(1) = (-1)^m$, and character orthogonality over $E_q$ and $E_q^*$.
- `Papers.arxiv_2604_13967.stdAddChar₂_sq_add_self`,
  `Papers.arxiv_2604_13967.card_filter_sq_add_self_eq`,
  `Papers.arxiv_2604_13967.stdAddChar₂_eq_one_iff_exists_sq_add_self`,
  `Papers.arxiv_2604_13967.card_filter_not_mem_gf2_sq_add_self_eq`,
  `Papers.arxiv_2604_13967.card_filter_erase_zero_one_sq_add_self_eq`: Artin–Schreier
  fiber-cardinality identity $|\{y \in E_q : y^2 + y = u\}| = 1 + \psi_q(u)$.
- `Papers.arxiv_2604_13967.kloostermanEq`,
  `Papers.arxiv_2604_13967.kloostermanEq_eq_kloostermanSum`,
  `Papers.arxiv_2604_13967.kloostermanEq_sq`,
  `Papers.arxiv_2604_13967.sum_kloostermanEq`,
  `Papers.arxiv_2604_13967.sum_erase_zero_one_kloostermanEq_inv`,
  `Papers.arxiv_2604_13967.sum_erase_zero_one_stdAddChar₂_inv_mul_sq_add_self`: the binary
  Kloosterman sum $\mathcal{K}(\lambda) = \sum_{u \in E_q^*} \psi_q(u + \lambda u^{-1})$ and its
  fiber sums.
- `Papers.arxiv_2604_13967.fqSubfield`, `Papers.arxiv_2604_13967.card_fqSubfield`: the subfield
  $\mathbb{F}_q = \{x \in F : x^q = x\}$ of a finite field $F$ of cardinality $q^2$.
- `Papers.arxiv_2604_13967.quadricCharSum`,
  `Papers.arxiv_2604_13967.quadricCharSum_eq_of_even`,
  `Papers.arxiv_2604_13967.quadricCharSum_fqSubfield_eq_of_odd`,
  `Papers.arxiv_2604_13967.quadricCharSum_eq_of_odd`,
  `Papers.arxiv_2604_13967.quadricCharSum_eq_neg_two_add_sum_kloostermanEq`,
  `Papers.arxiv_2604_13967.quadricCharSum_eq_neg_two_add_kloostermanEq_one_add_sum`,
  `Papers.arxiv_2604_13967.sum_one_sub_stdAddChar₂_mul_kloostermanEq_inv_of_odd`,
  `Papers.arxiv_2604_13967.sum_one_sub_stdAddChar₂_mul_kloostermanEq_inv_of_even`,
  `Papers.arxiv_2604_13967.sum_stdAddChar₂_sq_add_mul_pow_four_add_pow_three_of_odd`: the
  quadratic character sum $S_{\mathrm{mid}}(E_q)$, its Carlitz evaluations, its weighted
  Kloosterman reductions, and cubic-quartic character-sum cancellation for odd $m$.

## Source correspondence

- `locally4.tex`, Section 2.3 (lines 446–498): character-sum
  evaluation of the system solution counts $n_3, n_4, N_4$ in Lemma 4 and
  Lemma 5.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_13967

open Finset

/-! ### Basic properties of $\psi_q = \mathrm{stdAddChar}_2(E_q)$ and Artin–Schreier fibers -/

section StdAddCharProperties

variable {E_q : Type*} [Field E_q] [CharP E_q 2]

/-- The canonical characteristic-$2$ additive character sends $0$ to $1$. -/
lemma stdAddChar₂_zero : stdAddChar₂ E_q 0 = 1 :=
  AddChar.map_zero_eq_one (stdAddChar₂ E_q)

/-- The canonical characteristic-$2$ additive character converts addition into multiplication. -/
lemma stdAddChar₂_add (x y : E_q) :
    stdAddChar₂ E_q (x + y) = stdAddChar₂ E_q x * stdAddChar₂ E_q y :=
  AddChar.map_add_eq_mul (stdAddChar₂ E_q) x y

/-- Every value of `stdAddChar₂ E_q` squares to $1$. -/
@[simp]
lemma stdAddChar₂_apply_sq (x : E_q) : (stdAddChar₂ E_q x) ^ 2 = 1 := by
  rw [sq, ← stdAddChar₂_add, CharTwo.add_self_eq_zero, stdAddChar₂_zero]

/-- Every value of `stdAddChar₂ E_q` is either $1$ or $-1$. -/
lemma stdAddChar₂_apply_eq_one_or_neg_one (x : E_q) :
    stdAddChar₂ E_q x = 1 ∨ stdAddChar₂ E_q x = -1 :=
  sq_eq_one_iff.mp (stdAddChar₂_apply_sq x)

/-- For every $y \in E_q$, $\psi_q(y^2 + y) = 1$. -/
@[simp]
lemma stdAddChar₂_sq_add_self [Finite E_q] (y : E_q) :
    stdAddChar₂ E_q (y ^ 2 + y) = 1 := by
  rw [stdAddChar₂_add, stdAddChar₂_sq, ← sq, stdAddChar₂_apply_sq]

variable [Fintype E_q]

/-- Orthogonality of the canonical additive character: $\sum_{x \in E_q} \psi_q(x) = 0$. -/
theorem sum_stdAddChar₂ : ∑ x : E_q, stdAddChar₂ E_q x = 0 :=
  AddChar.sum_eq_zero_of_ne_one (stdAddChar₂_ne_one E_q)

/-- Over a finite field $E_q$ of cardinality $q = 2^m$, $\psi_q(1) = (-1)^m$. -/
theorem stdAddChar₂_one {q m : ℕ} (hq : q = 2 ^ m) (hcard_q : Fintype.card E_q = q) :
    stdAddChar₂ E_q 1 = (-1 : ℂ) ^ m := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : Algebra (ZMod 2) E_q := ZMod.algebra E_q 2
  have hfin : Module.finrank (ZMod 2) E_q = m := by
    have hpow := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := E_q)
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ZMod.card 2, hcard_q, hq] at hpow
    exact Nat.pow_right_injective (by decide : 1 < 2) hpow.symm
  have h1 : (1 : E_q) = algebraMap (ZMod 2) E_q 1 := (map_one (algebraMap (ZMod 2) E_q)).symm
  have htr : Algebra.trace (ZMod 2) E_q 1 = m • (1 : ZMod 2) := by
    rw [h1, Algebra.trace_algebraMap, hfin]
  have hcomp := congrArg (fun φ : AddChar E_q ℂ ↦ φ 1)
    (stdAddChar₂_comp_trace (F₀ := ZMod 2) (E := E_q))
  dsimp only [AddChar.compAddMonoidHom_apply, LinearMap.toAddMonoidHom_coe] at hcomp
  rw [← hcomp, htr, AddChar.map_nsmul_eq_pow]
  have hzmod1 : stdAddChar₂ (ZMod 2) 1 = -1 := by
    rcases stdAddChar₂_apply_eq_one_or_neg_one (1 : ZMod 2) with h | h
    · exfalso; apply stdAddChar₂_ne_one (ZMod 2); ext x; fin_cases x
      · exact stdAddChar₂_zero
      · exact h
    · exact h
  rw [hzmod1]

/-- Over a finite field $E_q$ of cardinality $q = 2^m$ with $m$ even, $\psi_q(1) = 1$. -/
lemma stdAddChar₂_one_of_even {q m : ℕ} (hq : q = 2 ^ m) (heven : Even m)
    (hcard_q : Fintype.card E_q = q) : stdAddChar₂ E_q 1 = 1 := by
  rw [stdAddChar₂_one hq hcard_q, heven.neg_one_pow]

/-- Over a finite field $E_q$ of cardinality $q = 2^m$ with $m$ odd, $\psi_q(1) = -1$. -/
lemma stdAddChar₂_one_of_odd {q m : ℕ} (hq : q = 2 ^ m) (hodd : Odd m)
    (hcard_q : Fintype.card E_q = q) : stdAddChar₂ E_q 1 = -1 := by
  rw [stdAddChar₂_one hq hcard_q, hodd.neg_one_pow]

variable [DecidableEq E_q]

/-- Summing $\psi_q$ over $E_q^* = E_q \setminus \{0\}$ yields $-1$. -/
theorem sum_erase_zero_stdAddChar₂ :
    ∑ x ∈ Finset.univ.erase (0 : E_q), stdAddChar₂ E_q x = -1 := by
  have h := Finset.add_sum_erase (Finset.univ : Finset E_q) (fun x ↦ stdAddChar₂ E_q x)
    (Finset.mem_univ 0)
  rw [stdAddChar₂_zero, sum_stdAddChar₂] at h; linear_combination h

private lemma filter_sq_add_self_eq_pair {u y₀ : E_q} (hy₀ : y₀ ^ 2 + y₀ = u) :
    (Finset.univ.filter fun y : E_q ↦ y ^ 2 + y = u) = {y₀, y₀ + 1} := by
  ext y; rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  simp only [Finset.mem_univ, true_and]; constructor
  · intro hy
    have hfac : (y + y₀) * (y + y₀ + 1) = 0 := by
      calc (y + y₀) * (y + y₀ + 1) = (y + y₀) ^ 2 + (y + y₀) := by ring
        _ = (y ^ 2 + y) + (y₀ ^ 2 + y₀) := by rw [add_sq_charTwo]; ring
        _ = 0 := by rw [hy, hy₀, CharTwo.add_self_eq_zero]
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact Or.inl (CharTwo.add_eq_zero.mp h1)
    · exact Or.inr (CharTwo.add_eq_zero.mp (by simpa [add_assoc] using h2))
  · rintro (rfl | rfl)
    · exact hy₀
    · rw [add_sq_charTwo, one_pow]
      calc y₀ ^ 2 + 1 + (y₀ + 1) = y₀ ^ 2 + y₀ + (1 + 1) := by ring
        _ = u := by rw [hy₀, CharTwo.add_self_eq_zero, add_zero]

private lemma card_filter_sq_add_self_eq_two_of_exists {u : E_q} (h : ∃ y : E_q, y ^ 2 + y = u) :
    (Finset.univ.filter fun y : E_q ↦ y ^ 2 + y = u).card = 2 := by
  rcases h with ⟨y₀, hy₀⟩; rw [filter_sq_add_self_eq_pair hy₀, Finset.card_pair]
  exact fun heq ↦ one_ne_zero (by linear_combination -heq)

/-- **Artin–Schreier fiber-cardinality formula**: for every $u \in E_q$,
$|\{y \in E_q : y^2 + y = u\}| = 1 + \psi_q(u)$ in $\mathbb{C}$. -/
theorem card_filter_sq_add_self_eq (u : E_q) :
    ((Finset.univ.filter fun y : E_q ↦ y ^ 2 + y = u).card : ℂ) = 1 + stdAddChar₂ E_q u := by
  let A : E_q → E_q := fun y ↦ y ^ 2 + y
  let I : Finset E_q := Finset.univ.image A
  let K : Finset E_q := Finset.univ.filter fun x : E_q ↦ stdAddChar₂ E_q x = 1
  have htwo_I : 2 * I.card = Fintype.card E_q := by
    have hmaps : ∀ y ∈ (Finset.univ : Finset E_q), A y ∈ I :=
      fun y hy ↦ Finset.mem_image_of_mem A hy
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise hmaps]
    have hfib : ∀ v ∈ I, (Finset.univ.filter fun y : E_q ↦ A y = v).card = 2 := by
      intro v hv; rcases Finset.mem_image.mp hv with ⟨y₀, _, rfl⟩
      exact card_filter_sq_add_self_eq_two_of_exists ⟨y₀, rfl⟩
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]
  have hsub : I ⊆ K := by
    intro v hv; rcases Finset.mem_image.mp hv with ⟨y, _, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, stdAddChar₂_sq_add_self y⟩
  have hsum_one_add : ∑ x : E_q, (1 + stdAddChar₂ E_q x) = (Fintype.card E_q : ℂ) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      sum_stdAddChar₂, add_zero]
  have hsplit : ∑ x : E_q, (1 + stdAddChar₂ E_q x) = (2 * K.card : ℂ) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : E_q ↦ stdAddChar₂ E_q x = 1)]
    have h1 : ∑ x ∈ K, (1 + stdAddChar₂ E_q x) = (2 * K.card : ℂ) := by
      have hcongr : ∑ x ∈ K, (1 + stdAddChar₂ E_q x) = ∑ _x ∈ K, (2 : ℂ) :=
        Finset.sum_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2]; norm_num
      rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_comm]
    have h2 : ∑ x ∈ Finset.univ.filter (fun x : E_q ↦ ¬stdAddChar₂ E_q x = 1),
        (1 + stdAddChar₂ E_q x) = 0 := by
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hne : stdAddChar₂ E_q x ≠ 1 := (Finset.mem_filter.mp hx).2
      rcases stdAddChar₂_apply_eq_one_or_neg_one x with h1' | h2'
      · exact False.elim (hne h1')
      · rw [h2', add_neg_cancel]
    rw [h1, h2, add_zero]
  have hIK : I = K := by
    have hI : (2 * I.card : ℂ) = (Fintype.card E_q : ℂ) := by exact_mod_cast htwo_I
    have hc : (2 * K.card : ℂ) = (2 * I.card : ℂ) := hsplit.symm.trans (hsum_one_add.trans hI.symm)
    have hnat : 2 * K.card = 2 * I.card := by exact_mod_cast hc
    exact Finset.eq_of_subset_of_card_le hsub (by omega)
  by_cases hu : u ∈ I
  · have huK : u ∈ K := hIK ▸ hu
    have hψ : stdAddChar₂ E_q u = 1 := (Finset.mem_filter.mp huK).2
    rcases Finset.mem_image.mp hu with ⟨y₀, _, hy₀⟩
    rw [card_filter_sq_add_self_eq_two_of_exists ⟨y₀, hy₀⟩, hψ]; norm_num
  · have huK : u ∉ K := hIK ▸ hu
    have hψ : stdAddChar₂ E_q u = -1 := (stdAddChar₂_apply_eq_one_or_neg_one u).resolve_left
      fun h ↦ huK (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have hempty : (Finset.univ.filter fun y : E_q ↦ y ^ 2 + y = u) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun y hy hEq ↦ hu (Finset.mem_image.mpr ⟨y, hy, hEq⟩)
    rw [hempty, Finset.card_empty, Nat.cast_zero, hψ, add_neg_cancel]

omit [Fintype E_q] [DecidableEq E_q] in
/-- An element $u \in E_q$ satisfies $\psi_q(u) = 1$ if and only if $u = y^2 + y$ for some
$y \in E_q$. -/
theorem stdAddChar₂_eq_one_iff_exists_sq_add_self [Finite E_q] (u : E_q) :
    stdAddChar₂ E_q u = 1 ↔ ∃ y : E_q, y ^ 2 + y = u := by
  classical
  let _ : Fintype E_q := Fintype.ofFinite E_q
  constructor
  · intro h
    have hcard : ((Finset.univ.filter fun y : E_q ↦ y ^ 2 + y = u).card : ℂ) = 2 := by
      have hc := card_filter_sq_add_self_eq u; rw [h] at hc; linear_combination hc
    have hpos : 0 < (Finset.univ.filter fun y : E_q ↦ y ^ 2 + y = u).card := by
      have : (Finset.univ.filter fun y : E_q ↦ y ^ 2 + y = u).card = 2 := by exact_mod_cast hcard
      omega
    rcases Finset.card_pos.mp hpos with ⟨y, hy⟩
    exact ⟨y, (Finset.mem_filter.mp hy).2⟩
  · rintro ⟨y, rfl⟩; exact stdAddChar₂_sq_add_self y

/-- For $u \ne 0$, excluding $y \in \{0, 1\}$ does not change the Artin–Schreier fiber
$\{y \in E_q : y^2 + y = u\}$. -/
theorem card_filter_not_mem_gf2_sq_add_self_eq {u : E_q} (hu : u ≠ 0) :
    ((Finset.univ.filter fun y : E_q ↦ y ∉ ({0, 1} : Finset E_q) ∧ y ^ 2 + y = u).card : ℂ) =
      1 + stdAddChar₂ E_q u := by
  rw [← card_filter_sq_add_self_eq u]; congr 2; ext y
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton, not_or, and_iff_right_iff_imp]
  exact fun hy ↦ ⟨fun h ↦ hu (by rw [← hy, h]; ring),
    fun h ↦ hu (by rw [← hy, h, one_pow, CharTwo.add_self_eq_zero])⟩

/-- For $u \ne 0$, the fiber of $y \mapsto y^2 + y$ over $u$ inside
$E_q \setminus \{0, 1\} = (\mathrm{univ.erase}\;0).\mathrm{erase}\;1$ has cardinality
$1 + \psi_q(u)$. -/
theorem card_filter_erase_zero_one_sq_add_self_eq {u : E_q} (hu : u ≠ 0) :
    ((((Finset.univ.erase (0 : E_q)).erase 1).filter fun y : E_q ↦ y ^ 2 + y = u).card : ℂ) =
      1 + stdAddChar₂ E_q u := by
  rw [← card_filter_not_mem_gf2_sq_add_self_eq hu]; congr 2; ext y
  simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_insert,
    Finset.mem_singleton, not_or]; tauto

end StdAddCharProperties

/-! ### Binary Kloosterman sum $\mathcal{K}(\lambda)$ over $E_q$ -/

section KloostermanEq

variable {E_q : Type*} [Field E_q] [Fintype E_q] [DecidableEq E_q] [CharP E_q 2]

variable (E_q) in
/-- The binary Kloosterman sum
$\mathcal{K}(\lambda) = \sum_{u \in E_q^*} \psi_q(u + \lambda u^{-1})$ over $E_q$. -/
noncomputable def kloostermanEq (lam : E_q) : ℂ :=
  ∑ u ∈ Finset.univ.erase 0, stdAddChar₂ E_q (u + lam * u⁻¹)

variable (E_q) in
lemma kloostermanEq_def (lam : E_q) :
    kloostermanEq E_q lam = ∑ u ∈ Finset.univ.erase 0, stdAddChar₂ E_q (u + lam * u⁻¹) := by
  rfl

/-- `kloostermanEq E_q lam` coincides with `AddChar.kloostermanSum (stdAddChar₂ E_q) 1 lam`. -/
theorem kloostermanEq_eq_kloostermanSum (lam : E_q) :
    kloostermanEq E_q lam = AddChar.kloostermanSum (stdAddChar₂ E_q) 1 lam := by
  rw [kloostermanEq, AddChar.kloostermanSum_def]; symm
  refine Finset.sum_bij (fun u : E_qˣ ↦ fun _ ↦ (u : E_q)) ?_ ?_ ?_ ?_
  · intro u _; exact Finset.mem_erase.mpr ⟨Units.ne_zero u, Finset.mem_univ _⟩
  · intro u₁ _ u₂ _ h; exact Units.ext h
  · intro x hx; exact ⟨Units.mk0 x (Finset.mem_erase.mp hx).1, Finset.mem_univ _, rfl⟩
  · intro u _; rw [one_mul, Units.val_inv_eq_inv_val]

@[simp]
lemma kloostermanEq_zero : kloostermanEq E_q 0 = -1 := by
  simp only [kloostermanEq, zero_mul, add_zero]; exact sum_erase_zero_stdAddChar₂

/-- Frobenius invariance of `kloostermanEq`: $\mathcal{K}(\lambda^2) = \mathcal{K}(\lambda)$. -/
theorem kloostermanEq_sq (lam : E_q) :
    kloostermanEq E_q (lam ^ 2) = kloostermanEq E_q lam := by
  rw [kloostermanEq, kloostermanEq]; symm
  refine Finset.sum_bij (fun u _ ↦ u ^ 2) ?_ ?_ ?_ ?_
  · intro u hu
    exact Finset.mem_erase.mpr ⟨pow_ne_zero 2 (Finset.mem_erase.mp hu).1, Finset.mem_univ _⟩
  · intro u₁ _ u₂ _ h
    have h0 : (u₁ + u₂) ^ 2 = 0 := by rw [add_sq_charTwo, h, CharTwo.add_self_eq_zero]
    exact CharTwo.add_eq_zero.mp (sq_eq_zero_iff.mp h0)
  · intro v hv
    have hbij : Function.Bijective (fun u : E_q ↦ u ^ 2) := by
      refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, rfl⟩
      intro u₁ u₂ h; dsimp only at h
      have h0 : (u₁ + u₂) ^ 2 = 0 := by rw [add_sq_charTwo, h, CharTwo.add_self_eq_zero]
      exact CharTwo.add_eq_zero.mp (sq_eq_zero_iff.mp h0)
    rcases hbij.surjective v with ⟨u, rfl⟩
    have hu0 : u ≠ 0 := by rintro rfl; exact (Finset.mem_erase.mp hv).1 (by ring)
    exact ⟨u, Finset.mem_erase.mpr ⟨hu0, Finset.mem_univ _⟩, rfl⟩
  · intro u _
    have hsq : u ^ 2 + lam ^ 2 * (u ^ 2)⁻¹ = (u + lam * u⁻¹) ^ 2 := by
      rw [add_sq_charTwo, mul_pow, inv_pow]
    rw [hsq, stdAddChar₂_sq]

/-- For any $a \in E_q^*$, $\sum_{u \in E_q^*} \psi_q(a u^{-1}) = -1$. -/
lemma sum_erase_zero_stdAddChar₂_mul_inv {a : E_q} (ha : a ≠ 0) :
    ∑ u ∈ Finset.univ.erase (0 : E_q), stdAddChar₂ E_q (a * u⁻¹) = -1 := by
  rw [← sum_erase_zero_stdAddChar₂ (E_q := E_q)]
  refine Finset.sum_bij (fun u _ ↦ a * u⁻¹) ?_ ?_ ?_ ?_
  · intro u hu
    exact Finset.mem_erase.mpr
      ⟨mul_ne_zero ha (inv_ne_zero (Finset.mem_erase.mp hu).1), Finset.mem_univ _⟩
  · intro u₁ _ u₂ _ h; exact inv_injective (mul_left_cancel₀ ha h)
  · intro v hv
    have hv0 : v ≠ 0 := (Finset.mem_erase.mp hv).1
    refine ⟨a * v⁻¹, Finset.mem_erase.mpr ⟨mul_ne_zero ha (inv_ne_zero hv0), Finset.mem_univ _⟩, ?_⟩
    rw [mul_inv_rev, inv_inv, mul_left_comm, mul_inv_cancel₀ ha, mul_one]
  · intro _ _; rfl

/-- Total sum of Kloosterman sums over $E_q^*$:
$\sum_{\lambda \in E_q^*} \mathcal{K}(\lambda) = 1$. -/
theorem sum_kloostermanEq :
    ∑ lam ∈ Finset.univ.erase (0 : E_q), kloostermanEq E_q lam = 1 := by
  simp only [kloostermanEq, stdAddChar₂_add]; rw [Finset.sum_comm]
  have hinner : ∀ u ∈ Finset.univ.erase (0 : E_q),
      ∑ lam ∈ Finset.univ.erase (0 : E_q),
        stdAddChar₂ E_q u * stdAddChar₂ E_q (lam * u⁻¹) = stdAddChar₂ E_q u * (-1) := by
    intro u hu; have hu0 : u ≠ 0 := (Finset.mem_erase.mp hu).1
    rw [← Finset.mul_sum]; congr 1
    rw [← sum_erase_zero_stdAddChar₂ (E_q := E_q)]
    refine Finset.sum_bij (fun lam _ ↦ lam * u⁻¹) ?_ ?_ ?_ ?_
    · intro lam hlam
      exact Finset.mem_erase.mpr
        ⟨mul_ne_zero (Finset.mem_erase.mp hlam).1 (inv_ne_zero hu0), Finset.mem_univ _⟩
    · intro lam₁ _ lam₂ _ h; exact mul_right_cancel₀ (inv_ne_zero hu0) h
    · intro v hv; have hv0 : v ≠ 0 := (Finset.mem_erase.mp hv).1
      exact ⟨v * u, Finset.mem_erase.mpr ⟨mul_ne_zero hv0 hu0, Finset.mem_univ _⟩,
        mul_inv_cancel_right₀ hu0 v⟩
    · intro _ _; rfl
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul, sum_erase_zero_stdAddChar₂]; ring

/-- Summing $\mathcal{K}(z^{-1})$ over $z \in E_q \setminus \{0, 1\}$ yields
$1 - \mathcal{K}(1)$. -/
theorem sum_erase_zero_one_kloostermanEq_inv :
    ∑ z ∈ (Finset.univ.erase (0 : E_q)).erase 1, kloostermanEq E_q z⁻¹ =
      1 - kloostermanEq E_q 1 := by
  have h1 : (1 : E_q) ∈ Finset.univ.erase (0 : E_q) :=
    Finset.mem_erase.mpr ⟨one_ne_zero, Finset.mem_univ _⟩
  have hadd := Finset.add_sum_erase (Finset.univ.erase (0 : E_q))
    (fun z : E_q ↦ kloostermanEq E_q z⁻¹) h1
  have hbij :
      ∑ z ∈ Finset.univ.erase (0 : E_q), kloostermanEq E_q z⁻¹ =
        ∑ lam ∈ Finset.univ.erase (0 : E_q), kloostermanEq E_q lam := by
    refine Finset.sum_bij (fun z _ ↦ z⁻¹) ?_ ?_ ?_ ?_
    · intro z hz
      exact Finset.mem_erase.mpr ⟨inv_ne_zero (Finset.mem_erase.mp hz).1, Finset.mem_univ _⟩
    · intro z₁ _ z₂ _ h; exact inv_injective h
    · intro lam hlam
      exact ⟨lam⁻¹, Finset.mem_erase.mpr
        ⟨inv_ne_zero (Finset.mem_erase.mp hlam).1, Finset.mem_univ _⟩, inv_inv lam⟩
    · intro _ _; rfl
  rw [inv_one, hbij, sum_kloostermanEq] at hadd; rw [← hadd]; ring

/-- For every nonzero $z \in E_q^*$,
$\sum_{y \in E_q \setminus \{0, 1\}} \psi_q((z(y^2 + y))^{-1}) = -1 + \mathcal{K}(z^{-1})$. -/
theorem sum_erase_zero_one_stdAddChar₂_inv_mul_sq_add_self {z : E_q} (hz : z ≠ 0) :
    ∑ y ∈ (Finset.univ.erase (0 : E_q)).erase 1, stdAddChar₂ E_q ((z * (y ^ 2 + y))⁻¹) =
      -1 + kloostermanEq E_q z⁻¹ := by
  let S : Finset E_q := (Finset.univ.erase 0).erase 1
  let T : Finset E_q := Finset.univ.erase 0
  have hmaps : ∀ y ∈ S, y ^ 2 + y ∈ T := by
    intro y hy
    have hy1 : y ≠ 1 := (Finset.mem_erase.mp hy).1
    have hy0 : y ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).1
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
    rw [show y ^ 2 + y = y * (y + 1) by ring]
    exact mul_ne_zero hy0 fun h ↦ hy1 (CharTwo.add_eq_zero.mp h)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfib : ∀ u ∈ T,
      (∑ y ∈ S.filter (fun y : E_q ↦ y ^ 2 + y = u), stdAddChar₂ E_q ((z * (y ^ 2 + y))⁻¹)) =
        stdAddChar₂ E_q (z⁻¹ * u⁻¹) + stdAddChar₂ E_q (u + z⁻¹ * u⁻¹) := by
    intro u hu; have hu0 : u ≠ 0 := (Finset.mem_erase.mp hu).1
    have hconst :
        (∑ y ∈ S.filter (fun y : E_q ↦ y ^ 2 + y = u), stdAddChar₂ E_q ((z * (y ^ 2 + y))⁻¹)) =
          ∑ _y ∈ S.filter (fun y : E_q ↦ y ^ 2 + y = u), stdAddChar₂ E_q (z⁻¹ * u⁻¹) :=
      Finset.sum_congr rfl fun y hy ↦ by
        rw [(Finset.mem_filter.mp hy).2, mul_inv_rev, mul_comm u⁻¹ z⁻¹]
    rw [hconst, Finset.sum_const, nsmul_eq_mul,
      card_filter_erase_zero_one_sq_add_self_eq hu0, add_mul, one_mul, ← stdAddChar₂_add]
  rw [Finset.sum_congr rfl hfib, Finset.sum_add_distrib,
    sum_erase_zero_stdAddChar₂_mul_inv (inv_ne_zero hz), kloostermanEq]

end KloostermanEq

/-! ### Subfield $\mathbb{F}_q \subseteq \mathbb{F}_{q^2}$ and quadratic character sum -/

section QuadricCharSum

/-- Existence of a root $\omega \in E$ of $\omega^2 + \omega + 1 = 0$ in any finite field $E$ of
characteristic $2$ with $3 \mid |E| - 1$. -/
lemma exists_sq_add_self_add_one_eq_zero {E : Type*} [Field E] [Fintype E]
    [CharP E 2] (hdvd : 3 ∣ Fintype.card E - 1) :
    ∃ ω : E, ω ^ 2 + ω + 1 = 0 := by
  classical
  have hcard3 : (Finset.univ.filter fun x : E ↦ x ^ 3 = 1).card = 3 :=
    card_filter_pow_eq_one_of_dvd (by decide) hdvd
  have h1 : (1 : E) ∈ Finset.univ.filter fun x : E ↦ x ^ 3 = 1 := by simp
  have hpos : 0 < ((Finset.univ.filter fun x : E ↦ x ^ 3 = 1).erase 1).card := by
    rw [Finset.card_erase_of_mem h1, hcard3]; decide
  rcases Finset.card_pos.mp hpos with ⟨ω, hω⟩
  have hω1 : ω ≠ 1 := (Finset.mem_erase.mp hω).1
  have hω3 : ω ^ 3 = 1 := (Finset.mem_filter.mp (Finset.mem_erase.mp hω).2).2
  have hfac : (ω + 1) * (ω ^ 2 + ω + 1) = 0 := by
    calc (ω + 1) * (ω ^ 2 + ω + 1) = (ω ^ 3 + 1) + (ω ^ 2 + ω ^ 2) + (ω + ω) := by ring
      _ = 0 := by
            rw [hω3, CharTwo.add_self_eq_zero (1 : E), CharTwo.add_self_eq_zero (ω ^ 2),
              CharTwo.add_self_eq_zero ω, add_zero, add_zero]
  exact ⟨ω, (mul_eq_zero.mp hfac).resolve_left fun h ↦ hω1 (CharTwo.add_eq_zero.mp h)⟩

private lemma omega_prod_eq_quad {E : Type*} [Field E] [CharP E 2] {ω : E}
    (hω : ω ^ 2 + ω + 1 = 0) (x y : E) :
    (x + y * ω) * (x + y * (ω + 1)) = x ^ 2 + x * y + y ^ 2 := by
  apply CharTwo.add_eq_zero.mp
  calc (x + y * ω) * (x + y * (ω + 1)) + (x ^ 2 + x * y + y ^ 2)
      = (x ^ 2 + x ^ 2) + (x * y + x * y) + x * y * (ω + ω) + y ^ 2 * (ω ^ 2 + ω + 1) := by ring
    _ = 0 := by
          rw [CharTwo.add_self_eq_zero (x ^ 2), CharTwo.add_self_eq_zero (x * y),
            CharTwo.add_self_eq_zero ω, hω, mul_zero, mul_zero, add_zero, add_zero, add_zero]

private lemma omega_add_conj {E : Type*} [Field E] [CharP E 2] (ω x y : E) :
    (x + y * ω) + (x + y * (ω + 1)) = y := by
  calc (x + y * ω) + (x + y * (ω + 1)) = (x + x) + y * (ω + ω) + y := by ring
    _ = y := by
          rw [CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero, mul_zero, add_zero, zero_add]

private lemma omega_lin_comb_fst {E : Type*} [Field E] [CharP E 2] (ω x y : E) :
    (ω + 1) * (x + y * ω) + ω * (x + y * (ω + 1)) = x := by
  calc (ω + 1) * (x + y * ω) + ω * (x + y * (ω + 1))
      = x * (ω + ω) + x + y * ((ω ^ 2 + ω) + (ω ^ 2 + ω)) := by ring
    _ = x := by
          rw [CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero, mul_zero, zero_add,
            mul_zero, add_zero]

private lemma omega_recover_u {E : Type*} [Field E] [CharP E 2] (ω u v : E) :
    ((ω + 1) * u + ω * v) + (u + v) * ω = u := by
  calc ((ω + 1) * u + ω * v) + (u + v) * ω = u * (ω + ω) + u + v * (ω + ω) := by ring
    _ = u := by rw [CharTwo.add_self_eq_zero, mul_zero, mul_zero, zero_add, add_zero]

private lemma omega_recover_v {E : Type*} [Field E] [CharP E 2] (ω u v : E) :
    ((ω + 1) * u + ω * v) + (u + v) * (ω + 1) = v := by
  calc ((ω + 1) * u + ω * v) + (u + v) * (ω + 1)
      = u * ((ω + 1) + (ω + 1)) + v * (ω + ω) + v := by ring
    _ = v := by
          rw [CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero,
            mul_zero, mul_zero, zero_add, zero_add]

private lemma omega_inv_add_conj {E : Type*} [Field E] (ω : E) {u v : E}
    (hu : u ≠ 0) (hv : v ≠ 0) :
    ω * u⁻¹ + (ω + 1) * v⁻¹ = ((ω + 1) * u + ω * v) / (u * v) := by
  rw [eq_div_iff (mul_ne_zero hu hv)]
  calc (ω * u⁻¹ + (ω + 1) * v⁻¹) * (u * v)
      = ω * (u⁻¹ * u) * v + (ω + 1) * u * (v⁻¹ * v) := by ring
    _ = (ω + 1) * u + ω * v := by rw [inv_mul_cancel₀ hu, inv_mul_cancel₀ hv]; ring

/-- The canonical subfield $\mathbb{F}_q = \{x \in F : x^q = x\}$ of a finite field $F$ of
cardinality $q^2$ ($q = 2^m$, $m \ge 1$). -/
def fqSubfield (F : Type*) [Field F] [Fintype F] (q m : ℕ)
    (hq : q = 2 ^ m) (hm : 1 ≤ m) (hcard : Fintype.card F = q ^ 2) : Subfield F where
  carrier := {x : F | x ^ q = x}
  zero_mem' := by
    change (0 : F) ^ q = 0
    have hq_pos : 1 ≤ q := hq ▸ Nat.one_le_pow m 2 (by decide)
    exact zero_pow (by omega)
  one_mem' := one_pow q
  add_mem' {x y} hx hy := by change (x + y) ^ q = x + y; rw [add_pow_q hq hm hcard, hx, hy]
  neg_mem' {x} hx := by
    have : CharP F 2 := charP_two_of_card_eq hq hm hcard
    change (-x) ^ q = -x; rw [CharTwo.neg_eq, hx]
  mul_mem' {x y} hx hy := by change (x * y) ^ q = x * y; rw [mul_pow, hx, hy]
  inv_mem' {x} hx := by change x⁻¹ ^ q = x⁻¹; rw [inv_pow, hx]

@[simp]
lemma mem_fqSubfield_iff {F : Type*} [Field F] [Fintype F] {q m : ℕ}
    (hq : q = 2 ^ m) (hm : 1 ≤ m) (hcard : Fintype.card F = q ^ 2) {x : F} :
    x ∈ fqSubfield F q m hq hm hcard ↔ x ^ q = x := Iff.rfl

instance instDecidablePredMemFqSubfield {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {q m : ℕ} (hq : q = 2 ^ m) (hm : 1 ≤ m) (hcard : Fintype.card F = q ^ 2) :
    DecidablePred (· ∈ fqSubfield F q m hq hm hcard) :=
  fun x ↦ inferInstanceAs (Decidable (x ^ q = x))

instance instCharPFqSubfield {F : Type*} [Field F] [Fintype F] {q m : ℕ}
    (hq : q = 2 ^ m) (hm : 1 ≤ m) (hcard : Fintype.card F = q ^ 2) :
    CharP (fqSubfield F q m hq hm hcard) 2 := by
  have : CharP F 2 := charP_two_of_card_eq hq hm hcard
  exact Subfield.charP (fqSubfield F q m hq hm hcard) 2

/-- The subfield `fqSubfield F q m hq hm hcard` has cardinality $q$. -/
theorem card_fqSubfield {F : Type*} [Field F] [Fintype F] [DecidableEq F] {q m : ℕ}
    (hq : q = 2 ^ m) (hm : 1 ≤ m) (hcard : Fintype.card F = q ^ 2) :
    Fintype.card (fqSubfield F q m hq hm hcard) = q := by
  refine (Fintype.card_of_bijective (f := fun x : fqSubfield F q m hq hm hcard ↦
    (⟨x.1, mem_fqFinset_iff.mpr x.2⟩ : fqFinset F q)) ⟨?_, ?_⟩).trans
    ((Fintype.card_coe (fqFinset F q)).trans (card_fqFinset hcard))
  · intro x₁ x₂ h; ext; exact congrArg (Subtype.val : fqFinset F q → F) h
  · rintro ⟨y, hy⟩; exact ⟨⟨y, mem_fqFinset_iff.mp hy⟩, rfl⟩

/-- The two-variable quadratic character sum
$S_{\mathrm{mid}}(E_q) = \sum_{a^2 + ab + b^2 \ne 0} \psi_q(b + a / (a^2 + ab + b^2))$
over a finite field $E_q$ of characteristic $2$. -/
noncomputable def quadricCharSum (E_q : Type*) [Field E_q] [Fintype E_q] [DecidableEq E_q]
    [CharP E_q 2] : ℂ :=
  ∑ p ∈ Finset.univ.filter (fun p : E_q × E_q ↦ p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 ≠ 0),
    stdAddChar₂ E_q (p.2 + p.1 / (p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2))

lemma quadricCharSum_def (E_q : Type*) [Field E_q] [Fintype E_q] [DecidableEq E_q] [CharP E_q 2] :
    quadricCharSum E_q =
      ∑ p ∈ Finset.univ.filter (fun p : E_q × E_q ↦ p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 ≠ 0),
        stdAddChar₂ E_q (p.2 + p.1 / (p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2)) := by
  rfl

/-- Any ring isomorphism $e \colon E_1 \simeq_{+\cdot} E_2$ between finite fields of characteristic
$2$ intertwines `stdAddChar₂`. -/
lemma stdAddChar₂_comp_ringEquiv {E₁ E₂ : Type*} [Field E₁] [Finite E₁] [CharP E₁ 2]
    [Field E₂] [Finite E₂] [CharP E₂ 2] (e : E₁ ≃+* E₂) (x : E₁) :
    stdAddChar₂ E₂ (e x) = stdAddChar₂ E₁ x := by
  let ψ : AddChar E₁ ℂ := (stdAddChar₂ E₂).compAddMonoidHom e.toAddMonoidHom
  have hψ_ne : ψ ≠ 1 := by
    intro h1; apply stdAddChar₂_ne_one E₂; ext y
    obtain ⟨x, rfl⟩ := e.surjective y
    exact congrArg (fun φ : AddChar E₁ ℂ ↦ φ x) h1
  have hfrob : ∀ z : E₁, ψ (z ^ 2) = ψ z := fun z ↦ by
    change stdAddChar₂ E₂ (e (z ^ 2)) = stdAddChar₂ E₂ (e z); rw [map_pow, stdAddChar₂_sq]
  exact congrArg (fun φ : AddChar E₁ ℂ ↦ φ x) (addChar_eq_stdAddChar₂_of_frob hψ_ne hfrob)

/-- Invariance of `quadricCharSum` under ring isomorphism. -/
theorem quadricCharSum_eq_of_ringEquiv {E₁ E₂ : Type*}
    [Field E₁] [Fintype E₁] [DecidableEq E₁] [CharP E₁ 2]
    [Field E₂] [Fintype E₂] [DecidableEq E₂] [CharP E₂ 2]
    (e : E₁ ≃+* E₂) : quadricCharSum E₁ = quadricCharSum E₂ := by
  rw [quadricCharSum, quadricCharSum]
  refine Finset.sum_bij (fun p _ ↦ (e p.1, e p.2)) ?_ ?_ ?_ ?_
  · intro p hp; rw [Finset.mem_filter] at hp ⊢
    refine ⟨Finset.mem_univ _, fun h0 ↦ hp.2 (e.injective ?_)⟩
    simpa [map_add, map_mul, map_pow] using h0
  · intro p₁ _ p₂ _ h
    exact Prod.ext (e.injective (congrArg Prod.fst h)) (e.injective (congrArg Prod.snd h))
  · intro q hq; rw [Finset.mem_filter] at hq
    refine ⟨(e.symm q.1, e.symm q.2),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h0 ↦ hq.2 (e.symm.injective ?_)⟩, by simp⟩
    simpa [map_add, map_mul, map_pow] using h0
  · intro p _; rw [← stdAddChar₂_comp_ringEquiv e]
    congr 1; simp [map_add, map_div₀, map_mul, map_pow]

/-- **Carlitz evaluation of `quadricCharSum` for even $m$**: over any finite field $E_q$ of
cardinality $q = 2^m$ with $m \ge 1$ even,
$S_{\mathrm{mid}}(E_q) = q(\tau_m + 2)$. -/
theorem quadricCharSum_eq_of_even {E_q : Type*} [Field E_q] [Fintype E_q] [DecidableEq E_q]
    [CharP E_q 2] {q m : ℕ} (hq : q = 2 ^ m) (hm : 1 ≤ m) (heven : Even m)
    (hcard_q : Fintype.card E_q = q) :
    quadricCharSum E_q = ((q : ℚ) * (tauSeq m + 2) : ℂ) := by
  have hdvd : 3 ∣ Fintype.card E_q - 1 := by
    rw [hcard_q, hq]; exact three_dvd_pow_two_sub_one_of_even heven
  rcases exists_sq_add_self_add_one_eq_zero hdvd with ⟨ω, hω⟩
  have hω1_sq : (ω + 1) ^ 2 = ω := by
    apply CharTwo.add_eq_zero.mp; rw [add_sq_charTwo, one_pow]
    calc ω ^ 2 + 1 + ω = ω ^ 2 + ω + 1 := by ring
      _ = 0 := hω
  let T := (Finset.univ.erase (0 : E_q)) ×ˢ (Finset.univ.erase (0 : E_q))
  have hbij :
      quadricCharSum E_q =
        ∑ uv ∈ T, stdAddChar₂ E_q ((uv.1 + ω * uv.1⁻¹) + (uv.2 + (ω + 1) * uv.2⁻¹)) := by
    rw [quadricCharSum]
    refine Finset.sum_bij (fun p _ ↦ (p.1 + p.2 * ω, p.1 + p.2 * (ω + 1))) ?_ ?_ ?_ ?_
    · intro p hp
      have hne : (p.1 + p.2 * ω) * (p.1 + p.2 * (ω + 1)) ≠ 0 :=
        omega_prod_eq_quad hω p.1 p.2 ▸ (Finset.mem_filter.mp hp).2
      exact Finset.mem_product.mpr
        ⟨Finset.mem_erase.mpr ⟨left_ne_zero_of_mul hne, Finset.mem_univ _⟩,
          Finset.mem_erase.mpr ⟨right_ne_zero_of_mul hne, Finset.mem_univ _⟩⟩
    · intro p₁ _ p₂ _ h
      have hu : p₁.1 + p₁.2 * ω = p₂.1 + p₂.2 * ω := congrArg Prod.fst h
      have hv : p₁.1 + p₁.2 * (ω + 1) = p₂.1 + p₂.2 * (ω + 1) := congrArg Prod.snd h
      ext
      · rw [← omega_lin_comb_fst ω p₁.1 p₁.2, ← omega_lin_comb_fst ω p₂.1 p₂.2, hu, hv]
      · rw [← omega_add_conj ω p₁.1 p₁.2, ← omega_add_conj ω p₂.1 p₂.2, hu, hv]
    · intro uv huv
      have hu0 : uv.1 ≠ 0 := (Finset.mem_erase.mp (Finset.mem_product.mp huv).1).1
      have hv0 : uv.2 ≠ 0 := (Finset.mem_erase.mp (Finset.mem_product.mp huv).2).1
      let a := (ω + 1) * uv.1 + ω * uv.2; let b := uv.1 + uv.2
      refine ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        Prod.ext (omega_recover_u ω uv.1 uv.2) (omega_recover_v ω uv.1 uv.2)⟩
      rw [← omega_prod_eq_quad hω a b, omega_recover_u ω uv.1 uv.2, omega_recover_v ω uv.1 uv.2]
      exact mul_ne_zero hu0 hv0
    · intro p hp
      have hne : (p.1 + p.2 * ω) * (p.1 + p.2 * (ω + 1)) ≠ 0 :=
        omega_prod_eq_quad hω p.1 p.2 ▸ (Finset.mem_filter.mp hp).2
      have hu0 : p.1 + p.2 * ω ≠ 0 := left_ne_zero_of_mul hne
      have hv0 : p.1 + p.2 * (ω + 1) ≠ 0 := right_ne_zero_of_mul hne
      congr 1
      have hdiv : ω * (p.1 + p.2 * ω)⁻¹ + (ω + 1) * (p.1 + p.2 * (ω + 1))⁻¹ =
          p.1 / (p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2) := by
        rw [omega_inv_add_conj ω hu0 hv0, omega_lin_comb_fst, omega_prod_eq_quad hω]
      calc p.2 + p.1 / (p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2)
          = ((p.1 + p.2 * ω) + (p.1 + p.2 * (ω + 1))) +
              (ω * (p.1 + p.2 * ω)⁻¹ + (ω + 1) * (p.1 + p.2 * (ω + 1))⁻¹) := by
                rw [omega_add_conj ω p.1 p.2, hdiv]
        _ = (p.1 + p.2 * ω + ω * (p.1 + p.2 * ω)⁻¹) +
              (p.1 + p.2 * (ω + 1) + (ω + 1) * (p.1 + p.2 * (ω + 1))⁻¹) := by ring
  have hfac :
      (∑ uv ∈ T, stdAddChar₂ E_q ((uv.1 + ω * uv.1⁻¹) + (uv.2 + (ω + 1) * uv.2⁻¹))) =
      kloostermanEq E_q ω * kloostermanEq E_q (ω + 1) := by
    have hsplit : ∀ uv ∈ T,
        stdAddChar₂ E_q ((uv.1 + ω * uv.1⁻¹) + (uv.2 + (ω + 1) * uv.2⁻¹)) =
          stdAddChar₂ E_q (uv.1 + ω * uv.1⁻¹) * stdAddChar₂ E_q (uv.2 + (ω + 1) * uv.2⁻¹) :=
      fun uv _ ↦ stdAddChar₂_add _ _
    rw [Finset.sum_congr rfl hsplit, kloostermanEq, kloostermanEq, Finset.sum_mul_sum,
      ← Finset.sum_product']
  have hk_eq : kloostermanEq E_q (ω + 1) = kloostermanEq E_q ω := by
    rw [← kloostermanEq_sq (ω + 1), hω1_sq]
  rw [hbij, hfac, hk_eq, ← sq, kloostermanEq_eq_kloostermanSum]
  exact kloostermanSum_fq_sq_eq_q_mul_tauSeq_add_two hq hm heven hcard_q
    (stdAddChar₂_ne_one E_q) stdAddChar₂_sq hω

/-- Over $F$ with $|F| = q^2$ and $q = 2^m$ ($m \ge 1$ odd), the quadratic character sum over the
subfield `fqSubfield F q m hq hm hcard` evaluates to $-q \tau_m$. -/
theorem quadricCharSum_fqSubfield_eq_of_odd {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {q m : ℕ} (hq : q = 2 ^ m) (hm : 1 ≤ m) (hodd : Odd m) (hcard : Fintype.card F = q ^ 2) :
    quadricCharSum (fqSubfield F q m hq hm hcard) = -((q : ℚ) * tauSeq m : ℂ) := by
  have : CharP F 2 := charP_two_of_card_eq hq hm hcard
  let E₀ := fqSubfield F q m hq hm hcard
  have hdvd3 : 3 ∣ Fintype.card F - 1 := by
    have hq2 : q ^ 2 = 2 ^ (2 * m) := by rw [hq, ← pow_mul, mul_comm]
    rw [hcard, hq2]; exact three_dvd_pow_two_sub_one_of_even ⟨m, by ring⟩
  rcases exists_sq_add_self_add_one_eq_zero hdvd3 with ⟨ω, hω⟩
  have hω2 : ω ^ 2 = ω + 1 := CharTwo.add_eq_zero.mp (by linear_combination hω)
  have hω3 : ω ^ 3 = 1 := by
    rw [pow_succ, hω2, add_mul, one_mul, ← sq, hω2, add_right_comm,
      CharTwo.add_self_eq_zero, zero_add]
  have hωq : ω ^ q = ω + 1 := by
    have hq2 : 2 ≤ q := two_le_of_card_eq_sq hcard
    rcases (hq ▸ three_dvd_pow_two_sub_two_of_odd hodd : 3 ∣ q - 2) with ⟨k, hk⟩
    rw [show q = 3 * k + 2 by omega, pow_add, pow_mul, hω3, one_pow, one_mul, hω2]
  have hω1q : (ω + 1) ^ q = ω := by
    rw [add_pow_q hq hm hcard, hωq, one_pow, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  have htr_mem : ∀ w : F, w + w ^ q ∈ E₀ := fun w ↦ by
    change (w + w ^ q) ^ q = w + w ^ q
    rw [add_pow_q hq hm hcard, ← pow_mul, ← sq, pow_card_eq_self hcard, add_comm]
  let T : F →+ E₀ :=
    { toFun := fun w ↦ ⟨w + w ^ q, htr_mem w⟩
      map_zero' := Subtype.ext <| by
        change (0 : F) + 0 ^ q = 0
        have hq_pos : 1 ≤ q := hq ▸ Nat.one_le_pow m 2 (by decide)
        rw [zero_pow (by omega), add_zero]
      map_add' := fun x y ↦ Subtype.ext <| by
        change (x + y) + (x + y) ^ q = (x + x ^ q) + (y + y ^ q)
        rw [add_pow_q hq hm hcard]; ring }
  have hT_sq : ∀ w : F, T (w ^ 2) = (T w) ^ 2 := fun w ↦ Subtype.ext <| by
    change w ^ 2 + (w ^ 2) ^ q = (w + w ^ q) ^ 2
    rw [add_sq_charTwo, ← pow_mul, mul_comm 2 q, pow_mul]
  have hT_sec : ∀ c : E₀, T ((c : F) * ω) = c := fun c ↦ Subtype.ext <| by
    change (c : F) * ω + ((c : F) * ω) ^ q = (c : F)
    rw [mul_pow, c.2, hωq, mul_add, mul_one, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  have hψ_T : ∀ w : F, stdAddChar₂ E₀ (T w) = stdAddChar₂ F w := by
    let ψ : AddChar F ℂ := (stdAddChar₂ E₀).compAddMonoidHom T
    have hψ_ne : ψ ≠ 1 := by
      intro h1; apply stdAddChar₂_ne_one E₀; ext c
      have hc := congrArg (fun φ : AddChar F ℂ ↦ φ ((c : F) * ω)) h1
      dsimp [ψ] at hc; rw [hT_sec c] at hc; exact hc
    have hfrob : ∀ w : F, ψ (w ^ 2) = ψ w := fun w ↦ by dsimp [ψ]; rw [hT_sq w, stdAddChar₂_sq]
    exact fun w ↦ congrArg (fun φ : AddChar F ℂ ↦ φ w) (addChar_eq_stdAddChar₂_of_frob hψ_ne hfrob)
  have hzq : ∀ a b : E₀, ((a : F) + (b : F) * ω) ^ q = (a : F) + (b : F) * (ω + 1) :=
    fun a b ↦ by rw [add_pow_q hq hm hcard, mul_pow, a.2, b.2, hωq]
  have hnorm : ∀ a b : E₀,
      ((a : F) + (b : F) * ω) * ((a : F) + (b : F) * ω) ^ q =
        ((a ^ 2 + a * b + b ^ 2 : E₀) : F) := fun a b ↦ by
    rw [hzq]; exact omega_prod_eq_quad hω (a : F) (b : F)
  have hrec_b : ∀ a b : E₀, ((a : F) + (b : F) * ω) + ((a : F) + (b : F) * ω) ^ q = (b : F) :=
    fun a b ↦ by rw [hzq]; exact omega_add_conj ω (a : F) (b : F)
  have hrec_a : ∀ a b : E₀,
      (ω + 1) * ((a : F) + (b : F) * ω) + ω * ((a : F) + (b : F) * ω) ^ q = (a : F) :=
    fun a b ↦ by rw [hzq]; exact omega_lin_comb_fst ω (a : F) (b : F)
  have hbij : quadricCharSum E₀ = kloostermanEq F ω := by
    rw [quadricCharSum, kloostermanEq]
    refine Finset.sum_bij (fun p _ ↦ (p.1 : F) + (p.2 : F) * ω) ?_ ?_ ?_ ?_
    · intro p hp
      have hne_E : p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 ≠ 0 := (Finset.mem_filter.mp hp).2
      have hne_F : ((p.1 : F) + (p.2 : F) * ω) * ((p.1 : F) + (p.2 : F) * ω) ^ q ≠ 0 := by
        rw [hnorm]; exact fun h ↦ hne_E (Subtype.ext h)
      exact Finset.mem_erase.mpr ⟨left_ne_zero_of_mul hne_F, Finset.mem_univ _⟩
    · intro p₁ _ p₂ _ h
      ext
      · rw [← hrec_a p₁.1 p₁.2, ← hrec_a p₂.1 p₂.2, h]
      · rw [← hrec_b p₁.1 p₁.2, ← hrec_b p₂.1 p₂.2, h]
    · intro z hz; have hz0 : z ≠ 0 := (Finset.mem_erase.mp hz).1
      have ha_mem : (ω + 1) * z + ω * z ^ q ∈ E₀ := by
        change ((ω + 1) * z + ω * z ^ q) ^ q = (ω + 1) * z + ω * z ^ q
        rw [add_pow_q hq hm hcard, mul_pow, mul_pow, hω1q, hωq, ← pow_mul, ← sq,
          pow_card_eq_self hcard]; ring
      let a : E₀ := ⟨(ω + 1) * z + ω * z ^ q, ha_mem⟩; let b : E₀ := ⟨z + z ^ q, htr_mem z⟩
      have hz_eq : (a : F) + (b : F) * ω = z := omega_recover_u ω z (z ^ q)
      refine ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hz_eq⟩
      intro h0; have hnorm0 : z * z ^ q = 0 := by rw [← hz_eq, hnorm, h0]; rfl
      exact mul_ne_zero hz0 (pow_ne_zero q hz0) hnorm0
    · intro p hp
      let z : F := (p.1 : F) + (p.2 : F) * ω
      have hne_E : p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 ≠ 0 := (Finset.mem_filter.mp hp).2
      have hnorm_ne : z * z ^ q ≠ 0 := by
        dsimp [z]; rw [hnorm]; exact fun h ↦ hne_E (Subtype.ext h)
      have hz0 : z ≠ 0 := left_ne_zero_of_mul hnorm_ne
      have hzq0 : z ^ q ≠ 0 := right_ne_zero_of_mul hnorm_ne
      rw [← hψ_T (z + ω * z⁻¹)]; congr 1; ext; symm
      change (z + ω * z⁻¹) + (z + ω * z⁻¹) ^ q =
        (p.2 : F) + (p.1 : F) / ((p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 : E₀) : F)
      rw [add_pow_q hq hm hcard, mul_pow, inv_pow, hωq, ← hnorm p.1 p.2]
      have hdiv : ω * z⁻¹ + (ω + 1) * (z ^ q)⁻¹ = (p.1 : F) / (z * z ^ q) := by
        rw [omega_inv_add_conj ω hz0 hzq0, hrec_a p.1 p.2]
      calc (z + ω * z⁻¹) + (z ^ q + (ω + 1) * (z ^ q)⁻¹)
          = (z + z ^ q) + (ω * z⁻¹ + (ω + 1) * (z ^ q)⁻¹) := by ring
        _ = (p.2 : F) + (p.1 : F) / (z * z ^ q) := by rw [hrec_b p.1 p.2, hdiv]
  rw [hbij, kloostermanEq_eq_kloostermanSum]
  exact kloostermanSum_fq_sq_eq_neg_q_mul_tauSeq hq hm hcard
    (stdAddChar₂_ne_one F) stdAddChar₂_sq hω

/-- **Carlitz evaluation of `quadricCharSum` for odd $m$**: over any finite field $E_q$ of
cardinality $q = 2^m$ with $m \ge 1$ odd,
$S_{\mathrm{mid}}(E_q) = -q \tau_m$. -/
theorem quadricCharSum_eq_of_odd {E_q : Type*} [Field E_q] [Fintype E_q] [DecidableEq E_q]
    [CharP E_q 2] {q m : ℕ} (hq : q = 2 ^ m) (hm : 1 ≤ m) (hodd : Odd m)
    (hcard_q : Fintype.card E_q = q) :
    quadricCharSum E_q = -((q : ℚ) * tauSeq m : ℂ) := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : Fintype (GaloisField 2 (2 * m)) := Fintype.ofFinite (GaloisField 2 (2 * m))
  have hcard_F : Fintype.card (GaloisField 2 (2 * m)) = q ^ 2 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 (2 * m) (by omega), hq, ← pow_mul, mul_comm]
  let E₀ := fqSubfield (GaloisField 2 (2 * m)) q m hq hm hcard_F
  let e : E_q ≃+* E₀ :=
    FiniteField.ringEquivOfCardEq (hcard_q.trans (card_fqSubfield hq hm hcard_F).symm)
  rw [quadricCharSum_eq_of_ringEquiv e]
  exact quadricCharSum_fqSubfield_eq_of_odd hq hm hodd hcard_F

end QuadricCharSum

/-! ### Relation between `quadricCharSum` and weighted Kloosterman sums -/

section QuadricToKloosterman

variable {E_q : Type*} [Field E_q] [Fintype E_q] [DecidableEq E_q] [CharP E_q 2]

/-- Partitioning `{p ∈ E_q × E_q | p.1^2 + p.1 p.2 + p.2^2 ≠ 0}` into `p.1 = 0`,
`p.1 ≠ 0 ∧ p.2 = 0`, and `p.1 ≠ 0 ∧ p.2 ≠ 0` expresses `quadricCharSum E_q` in terms of
Kloosterman sums at $c / (c^2 + c + 1)$. -/
theorem quadricCharSum_eq_neg_two_add_sum_kloostermanEq :
    quadricCharSum E_q =
      -2 + ∑ c ∈ Finset.univ.filter (fun c : E_q ↦ c ≠ 0 ∧ c ^ 2 + c + 1 ≠ 0),
        kloostermanEq E_q (c / (c ^ 2 + c + 1)) := by
  let S := Finset.univ.filter (fun p : E_q × E_q ↦ p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 ≠ 0)
  let f : E_q × E_q → ℂ := fun p ↦ stdAddChar₂ E_q (p.2 + p.1 / (p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2))
  change ∑ p ∈ S, f p = _
  rw [← Finset.sum_filter_add_sum_filter_not S (fun p : E_q × E_q ↦ p.1 = 0)]
  have hS1 : ∑ p ∈ S.filter (fun p : E_q × E_q ↦ p.1 = 0), f p = -1 := by
    rw [← sum_erase_zero_stdAddChar₂ (E_q := E_q)]
    refine Finset.sum_bij (fun p _ ↦ p.2) ?_ ?_ ?_ ?_
    · intro p hp; rw [Finset.mem_filter, Finset.mem_filter] at hp
      rcases hp with ⟨⟨_, hne⟩, ha0⟩; rw [ha0] at hne
      exact Finset.mem_erase.mpr ⟨fun hb ↦ hne (by rw [hb]; ring), Finset.mem_univ _⟩
    · intro p₁ hp₁ p₂ hp₂ h
      exact Prod.ext ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm) h
    · intro b hb; have hb0 : b ≠ 0 := (Finset.mem_erase.mp hb).1
      refine ⟨(0, b), Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩, rfl⟩
      simpa using pow_ne_zero 2 hb0
    · intro p hp; dsimp [f]; rw [(Finset.mem_filter.mp hp).2, zero_div, add_zero]
  let S_ne := S.filter (fun p : E_q × E_q ↦ ¬p.1 = 0)
  rw [hS1, ← Finset.sum_filter_add_sum_filter_not S_ne (fun p : E_q × E_q ↦ p.2 = 0)]
  have hS2 : ∑ p ∈ S_ne.filter (fun p : E_q × E_q ↦ p.2 = 0), f p = -1 := by
    rw [← sum_erase_zero_stdAddChar₂ (E_q := E_q)]
    refine Finset.sum_bij (fun p _ ↦ p.1⁻¹) ?_ ?_ ?_ ?_
    · intro p hp
      exact Finset.mem_erase.mpr
        ⟨inv_ne_zero (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2, Finset.mem_univ _⟩
    · intro p₁ hp₁ p₂ hp₂ h
      exact Prod.ext (inv_injective h)
        ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm)
    · intro u hu; have hu0 : u ≠ 0 := (Finset.mem_erase.mp hu).1
      refine ⟨(u⁻¹, 0), Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, inv_ne_zero hu0⟩,
          rfl⟩, inv_inv u⟩
      simpa using pow_ne_zero 2 (inv_ne_zero hu0)
    · intro p hp
      have ha0 : p.1 ≠ 0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2; dsimp [f]
      rw [(Finset.mem_filter.mp hp).2, zero_add, mul_zero, zero_pow (by decide), add_zero,
        add_zero, sq, div_mul_eq_div_div, div_self ha0, one_div]
  let S_both := S_ne.filter (fun p : E_q × E_q ↦ ¬p.2 = 0)
  let C := Finset.univ.filter (fun c : E_q ↦ c ≠ 0 ∧ c ^ 2 + c + 1 ≠ 0)
  have hS3 : ∑ p ∈ S_both, f p = ∑ c ∈ C, kloostermanEq E_q (c / (c ^ 2 + c + 1)) := by
    have hmaps : ∀ p ∈ S_both, p.2 / p.1 ∈ C := by
      intro p hp
      have hb0 : p.2 ≠ 0 := (Finset.mem_filter.mp hp).2
      have hp_ne := (Finset.mem_filter.mp hp).1
      have ha0 : p.1 ≠ 0 := (Finset.mem_filter.mp hp_ne).2
      have hquad : p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 ≠ 0 :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp hp_ne).1).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, div_ne_zero hb0 ha0, fun hc0 ↦ hquad ?_⟩
      have hfac :
          p.1 ^ 2 * ((p.2 / p.1) ^ 2 + p.2 / p.1 + 1) = p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 := by
        calc p.1 ^ 2 * ((p.2 / p.1) ^ 2 + p.2 / p.1 + 1)
            = p.1 ^ 2 + p.1 * (p.1 * (p.2 / p.1)) + (p.1 * (p.2 / p.1)) ^ 2 := by ring
          _ = p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 := by rw [mul_div_cancel₀ p.2 ha0]
      rw [← hfac, hc0, mul_zero]
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun c hc ↦ ?_
    have hc0 : c ≠ 0 := (Finset.mem_filter.mp hc).2.1
    have hcc0 : c ^ 2 + c + 1 ≠ 0 := (Finset.mem_filter.mp hc).2.2
    rw [kloostermanEq]
    refine Finset.sum_bij (fun p _ ↦ (p.1 * (c ^ 2 + c + 1))⁻¹) ?_ ?_ ?_ ?_
    · intro p hp
      have ha0 : p.1 ≠ 0 :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).2
      exact Finset.mem_erase.mpr ⟨inv_ne_zero (mul_ne_zero ha0 hcc0), Finset.mem_univ _⟩
    · intro p₁ hp₁ p₂ hp₂ h
      have h1 := Finset.mem_filter.mp hp₁; have h2 := Finset.mem_filter.mp hp₂
      have ha1 : p₁.1 ≠ 0 := (Finset.mem_filter.mp (Finset.mem_filter.mp h1.1).1).2
      have ha2 : p₂.1 ≠ 0 := (Finset.mem_filter.mp (Finset.mem_filter.mp h2.1).1).2
      have hp1_eq : p₁.1 = p₂.1 := mul_right_cancel₀ hcc0 (inv_injective h)
      exact Prod.ext hp1_eq (by rw [(div_eq_iff ha1).mp h1.2, (div_eq_iff ha2).mp h2.2, hp1_eq])
    · intro u hu; have hu0 : u ≠ 0 := (Finset.mem_erase.mp hu).1
      let a : E_q := (u * (c ^ 2 + c + 1))⁻¹
      have ha0 : a ≠ 0 := inv_ne_zero (mul_ne_zero hu0 hcc0)
      let b : E_q := c * a
      have hquad : a ^ 2 + a * b + b ^ 2 = a ^ 2 * (c ^ 2 + c + 1) := by dsimp [b]; ring
      have hquad_ne : a ^ 2 + a * b + b ^ 2 ≠ 0 := hquad ▸ mul_ne_zero (pow_ne_zero 2 ha0) hcc0
      refine ⟨(a, b), Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hquad_ne⟩, ha0⟩, mul_ne_zero hc0 ha0⟩,
          mul_div_cancel_right₀ c ha0⟩, ?_⟩
      have ha_mul : a * (c ^ 2 + c + 1) = u⁻¹ := by
        dsimp [a]; rw [mul_inv_rev, mul_right_comm, inv_mul_cancel₀ hcc0, one_mul]
      rw [ha_mul, inv_inv]
    · intro p hp
      have h1 := Finset.mem_filter.mp hp
      have ha0 : p.1 ≠ 0 := (Finset.mem_filter.mp (Finset.mem_filter.mp h1.1).1).2
      have hb : p.2 = c * p.1 := (div_eq_iff ha0).mp h1.2; dsimp [f]; congr 1
      have hquad : p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 = p.1 ^ 2 * (c ^ 2 + c + 1) := by rw [hb]; ring
      have hdiv1 : p.1 / (p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2) = (p.1 * (c ^ 2 + c + 1))⁻¹ := by
        rw [hquad, sq, mul_assoc, div_mul_eq_div_div, div_self ha0, one_div]
      have hdiv2 : c / (c ^ 2 + c + 1) * ((p.1 * (c ^ 2 + c + 1))⁻¹)⁻¹ = p.2 := by
        rw [inv_inv, hb, div_eq_mul_inv, mul_assoc, mul_left_comm (c ^ 2 + c + 1)⁻¹,
          inv_mul_cancel₀ hcc0, mul_one]
      rw [hdiv1, hdiv2, add_comm]
  rw [hS2, hS3]; ring

/-- Grouping $c \in E_q \setminus \{0, 1\}$ with $c^2 + c + 1 \ne 0$ by
$z = (c^2 + c + 1) / c \in E_q \setminus \{0, 1\}$ gives the Artin–Schreier weighted Kloosterman
expansion of `quadricCharSum E_q`. -/
theorem quadricCharSum_eq_neg_two_add_kloostermanEq_one_add_sum :
    quadricCharSum E_q =
      -2 + kloostermanEq E_q 1 +
        ∑ z ∈ (Finset.univ.erase (0 : E_q)).erase 1,
          (1 + stdAddChar₂ E_q ((z + 1)⁻¹)) * kloostermanEq E_q z⁻¹ := by
  rw [quadricCharSum_eq_neg_two_add_sum_kloostermanEq]
  let C := Finset.univ.filter (fun c : E_q ↦ c ≠ 0 ∧ c ^ 2 + c + 1 ≠ 0)
  have h1_mem : (1 : E_q) ∈ C := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, one_ne_zero, ?_⟩
    rw [one_pow, CharTwo.add_self_eq_zero, zero_add]; exact one_ne_zero
  have hadd := Finset.add_sum_erase C
    (fun c : E_q ↦ kloostermanEq E_q (c / (c ^ 2 + c + 1))) h1_mem
  have h1_val : (1 : E_q) / (1 ^ 2 + 1 + 1) = 1 := by
    rw [one_pow, CharTwo.add_self_eq_zero, zero_add, div_one]
  rw [h1_val] at hadd; rw [← hadd]
  let Z := (Finset.univ.erase (0 : E_q)).erase 1
  have hmaps : ∀ c ∈ C.erase 1, (c ^ 2 + c + 1) / c ∈ Z := by
    intro c hc
    have hc1 : c ≠ 1 := (Finset.mem_erase.mp hc).1
    have hcC := (Finset.mem_filter.mp (Finset.mem_erase.mp hc).2).2
    refine Finset.mem_erase.mpr
      ⟨?_, Finset.mem_erase.mpr ⟨div_ne_zero hcC.2 hcC.1, Finset.mem_univ _⟩⟩
    intro hz1
    have heq : c ^ 2 + c + 1 = c := (div_eq_one_iff_eq hcC.1).mp hz1
    have hsq : (c + 1) ^ 2 = 0 := by
      calc (c + 1) ^ 2 = c ^ 2 + 1 + (c + c) := by
              rw [add_sq_charTwo, one_pow, CharTwo.add_self_eq_zero, add_zero]
        _ = (c ^ 2 + c + 1) + c := by ring
        _ = 0 := by rw [heq, CharTwo.add_self_eq_zero]
    exact hc1 (CharTwo.add_eq_zero.mp (sq_eq_zero_iff.mp hsq))
  have hfib_sum :
      ∑ c ∈ C.erase 1, kloostermanEq E_q (c / (c ^ 2 + c + 1)) =
        ∑ z ∈ Z, (1 + stdAddChar₂ E_q ((z + 1)⁻¹)) * kloostermanEq E_q z⁻¹ := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    have hz1 : z ≠ 1 := (Finset.mem_erase.mp hz).1
    have hz0 : z ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1
    have hz1' : z + 1 ≠ 0 := fun h ↦ hz1 (CharTwo.add_eq_zero.mp h)
    have hconst :
        (∑ c ∈ (C.erase 1).filter (fun c : E_q ↦ (c ^ 2 + c + 1) / c = z),
          kloostermanEq E_q (c / (c ^ 2 + c + 1))) =
        ∑ _c ∈ (C.erase 1).filter (fun c : E_q ↦ (c ^ 2 + c + 1) / c = z),
          kloostermanEq E_q z⁻¹ :=
      Finset.sum_congr rfl fun c hc ↦ by rw [← inv_div, (Finset.mem_filter.mp hc).2]
    rw [hconst, Finset.sum_const, nsmul_eq_mul]; congr 1
    have hcard_eq :
        ((C.erase 1).filter (fun c : E_q ↦ (c ^ 2 + c + 1) / c = z)).card =
          (Finset.univ.filter (fun y : E_q ↦ y ^ 2 + y = ((z + 1)⁻¹) ^ 2)).card := by
      symm
      refine Finset.card_bij (fun y _ ↦ (z + 1) * y) ?_ ?_ ?_
      · intro y hy
        have hy_eq : y ^ 2 + y = ((z + 1)⁻¹) ^ 2 := (Finset.mem_filter.mp hy).2
        let c := (z + 1) * y
        have hc_quad : c ^ 2 + (z + 1) * c + 1 = 0 := by
          dsimp [c]
          have h1 : (z + 1) ^ 2 * ((z + 1)⁻¹) ^ 2 = 1 := by
            rw [← mul_pow, mul_inv_cancel₀ hz1', one_pow]
          calc ((z + 1) * y) ^ 2 + (z + 1) * ((z + 1) * y) + 1
              = (z + 1) ^ 2 * (y ^ 2 + y) + 1 := by ring
            _ = 1 + 1 := by rw [hy_eq, h1]
            _ = 0 := CharTwo.add_self_eq_zero 1
        have hc0 : c ≠ 0 := fun h0 ↦ one_ne_zero (by
          rw [h0, zero_pow (by decide), mul_zero, zero_add, zero_add] at hc_quad; exact hc_quad)
        have hcz_mul : c ^ 2 + c + 1 = z * c :=
          CharTwo.add_eq_zero.mp (by linear_combination hc_quad)
        have hcc0 : c ^ 2 + c + 1 ≠ 0 := hcz_mul ▸ mul_ne_zero hz0 hc0
        have hc1 : c ≠ 1 := by
          intro h1; apply hz1
          have : (1 : E_q) = z * 1 := by
            calc (1 : E_q) = 1 ^ 2 + (1 + 1) := by rw [one_pow, CharTwo.add_self_eq_zero, add_zero]
              _ = c ^ 2 + c + 1 := by rw [h1]; ring
              _ = z * 1 := by rw [hcz_mul, h1]
          simpa using this.symm
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_erase.mpr ⟨hc1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc0, hcc0⟩⟩,
            (div_eq_iff hc0).mpr hcz_mul⟩
      · intro y₁ _ y₂ _ h; exact mul_left_cancel₀ hz1' h
      · intro c hc
        have hc_mem := (Finset.mem_filter.mp hc).1
        have hcz : (c ^ 2 + c + 1) / c = z := (Finset.mem_filter.mp hc).2
        have hc0 : c ≠ 0 := (Finset.mem_filter.mp (Finset.mem_erase.mp hc_mem).2).2.1
        have hcz_mul : c ^ 2 + c + 1 = z * c := (div_eq_iff hc0).mp hcz
        refine ⟨(z + 1)⁻¹ * c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
          mul_inv_cancel_left₀ hz1' c⟩
        have hsum : c ^ 2 + (z + 1) * c = 1 := by
          apply CharTwo.add_eq_zero.mp
          calc (c ^ 2 + (z + 1) * c) + 1 = (c ^ 2 + c + 1) + z * c := by ring
            _ = 0 := by rw [hcz_mul, CharTwo.add_self_eq_zero]
        calc ((z + 1)⁻¹ * c) ^ 2 + (z + 1)⁻¹ * c
            = ((z + 1)⁻¹) ^ 2 * c ^ 2 + (z + 1)⁻¹ * ((z + 1)⁻¹ * (z + 1)) * c := by
                rw [inv_mul_cancel₀ hz1', mul_one]; ring
          _ = ((z + 1)⁻¹) ^ 2 * (c ^ 2 + (z + 1) * c) := by ring
          _ = ((z + 1)⁻¹) ^ 2 := by rw [hsum, mul_one]
    rw [hcard_eq, card_filter_sq_add_self_eq, stdAddChar₂_sq]
  rw [hfib_sum]; ring

/-- For odd $m \ge 1$ ($|E_q| = q = 2^m$),
$\sum_{z \in E_q \setminus \{0, 1\}} (1 - \psi_q(1 + (z + 1)^{-1})) \mathcal{K}(z^{-1})
= S_{\mathrm{mid}}(E_q) + 2 - \mathcal{K}(1)$. -/
theorem sum_one_sub_stdAddChar₂_mul_kloostermanEq_inv_of_odd
    {q m : ℕ} (hq : q = 2 ^ m) (hodd : Odd m) (hcard_q : Fintype.card E_q = q) :
    ∑ z ∈ (Finset.univ.erase (0 : E_q)).erase 1,
      (1 - stdAddChar₂ E_q (1 + (z + 1)⁻¹)) * kloostermanEq E_q z⁻¹ =
      quadricCharSum E_q + 2 - kloostermanEq E_q 1 := by
  have hcongr :
      (∑ z ∈ (Finset.univ.erase (0 : E_q)).erase 1,
        (1 - stdAddChar₂ E_q (1 + (z + 1)⁻¹)) * kloostermanEq E_q z⁻¹) =
      ∑ z ∈ (Finset.univ.erase (0 : E_q)).erase 1,
        (1 + stdAddChar₂ E_q ((z + 1)⁻¹)) * kloostermanEq E_q z⁻¹ :=
    Finset.sum_congr rfl fun z _ ↦ by
      rw [stdAddChar₂_add, stdAddChar₂_one_of_odd hq hodd hcard_q]; ring
  rw [hcongr, quadricCharSum_eq_neg_two_add_kloostermanEq_one_add_sum]; ring

/-- For even $m \ge 1$ ($|E_q| = q = 2^m$),
$\sum_{z \in E_q \setminus \{0, 1\}} (1 - \psi_q(1 + (z + 1)^{-1})) \mathcal{K}(z^{-1})
= -S_{\mathrm{mid}}(E_q) - \mathcal{K}(1)$. -/
theorem sum_one_sub_stdAddChar₂_mul_kloostermanEq_inv_of_even
    {q m : ℕ} (hq : q = 2 ^ m) (heven : Even m) (hcard_q : Fintype.card E_q = q) :
    ∑ z ∈ (Finset.univ.erase (0 : E_q)).erase 1,
      (1 - stdAddChar₂ E_q (1 + (z + 1)⁻¹)) * kloostermanEq E_q z⁻¹ =
      -quadricCharSum E_q - kloostermanEq E_q 1 := by
  have hsplit :
      (∑ z ∈ (Finset.univ.erase (0 : E_q)).erase 1,
        (1 - stdAddChar₂ E_q (1 + (z + 1)⁻¹)) * kloostermanEq E_q z⁻¹) +
      (∑ z ∈ (Finset.univ.erase (0 : E_q)).erase 1,
        (1 + stdAddChar₂ E_q ((z + 1)⁻¹)) * kloostermanEq E_q z⁻¹) =
      2 * (1 - kloostermanEq E_q 1) := by
    rw [← Finset.sum_add_distrib]
    have hcongr :
        (∑ z ∈ (Finset.univ.erase (0 : E_q)).erase 1,
          ((1 - stdAddChar₂ E_q (1 + (z + 1)⁻¹)) * kloostermanEq E_q z⁻¹ +
            (1 + stdAddChar₂ E_q ((z + 1)⁻¹)) * kloostermanEq E_q z⁻¹)) =
        ∑ z ∈ (Finset.univ.erase (0 : E_q)).erase 1, 2 * kloostermanEq E_q z⁻¹ :=
      Finset.sum_congr rfl fun z _ ↦ by
        rw [stdAddChar₂_add, stdAddChar₂_one_of_even hq heven hcard_q]; ring
    rw [hcongr, ← Finset.mul_sum, sum_erase_zero_one_kloostermanEq_inv]
  have hquad := quadricCharSum_eq_neg_two_add_kloostermanEq_one_add_sum (E_q := E_q)
  linear_combination hsplit + hquad

end QuadricToKloosterman

/-! ### Single-term cubic-quartic cancellation lemma for odd $m$ -/

section OddCubicQuarticSum

variable {E_q : Type*} [Field E_q] [Fintype E_q] [CharP E_q 2]

/-- For odd $m \ge 1$ and any $c \in E_q$ ($|E_q| = q = 2^m$),
$\sum_{\eta \in E_q} \psi_q(\eta^2 + c(\eta^4 + \eta^3)) = 0$. -/
theorem sum_stdAddChar₂_sq_add_mul_pow_four_add_pow_three_of_odd
    {q m : ℕ} (hq : q = 2 ^ m) (hm : 1 ≤ m) (hodd : Odd m)
    (hcard_q : Fintype.card E_q = q) (c : E_q) :
    ∑ η : E_q, stdAddChar₂ E_q (η ^ 2 + c * (η ^ 4 + η ^ 3)) = 0 := by
  by_cases hc : c = 0
  · subst hc; simp only [zero_mul, add_zero, stdAddChar₂_sq]; exact sum_stdAddChar₂
  · have hq2 : 2 ≤ q := hq ▸ (Nat.pow_le_pow_right (by decide) hm : 2 ^ 1 ≤ 2 ^ m)
    rcases (hq ▸ three_dvd_pow_two_sub_two_of_odd hodd : 3 ∣ q - 2) with ⟨k, hk⟩
    let d : E_q := (c⁻¹) ^ (2 * k + 1)
    have hd0 : d ≠ 0 := pow_ne_zero (2 * k + 1) (inv_ne_zero hc)
    have hcd3 : c * d ^ 3 = 1 := by
      have hexp : (2 * k + 1) * 3 = q + (q - 1) := by omega
      have hpow_q : (c⁻¹) ^ q = c⁻¹ := hcard_q ▸ FiniteField.pow_card c⁻¹
      have hpow_q1 : (c⁻¹) ^ (q - 1) = 1 :=
        hcard_q ▸ FiniteField.pow_card_sub_one_eq_one c⁻¹ (inv_ne_zero hc)
      have hd3 : d ^ 3 = c⁻¹ := by
        dsimp [d]; rw [← pow_mul, hexp, pow_add, hpow_q, hpow_q1, mul_one]
      rw [hd3, mul_inv_cancel₀ hc]
    let g : E_q → E_q := fun η ↦ η ^ 2 + c * (η ^ 4 + η ^ 3)
    have hshift : ∀ η : E_q,
        g (η + d) = g η + 1 + (d ^ 2 + d) + ((d⁻¹ * η) ^ 2 + d⁻¹ * η) := by
      intro η; dsimp [g]
      have h2 : (η + d) ^ 2 = η ^ 2 + d ^ 2 := add_sq_charTwo η d
      have h4 : (η + d) ^ 4 = η ^ 4 + d ^ 4 := by
        calc (η + d) ^ 4 = ((η + d) ^ 2) ^ 2 := by ring
          _ = η ^ 4 + d ^ 4 := by rw [h2, add_sq_charTwo]; ring
      have h3 : (η + d) ^ 3 = η ^ 3 + d * η ^ 2 + d ^ 2 * η + d ^ 3 := by
        calc (η + d) ^ 3 = (η + d) ^ 2 * (η + d) := by ring
          _ = η ^ 3 + d * η ^ 2 + d ^ 2 * η + d ^ 3 := by rw [h2]; ring
      have hcd4 : c * d ^ 4 = d := by linear_combination d * hcd3
      have hd_inv : d * d⁻¹ = 1 := mul_inv_cancel₀ hd0
      have hcd1 : c * (d * η ^ 2) = (d⁻¹ * η) ^ 2 := by
        calc c * (d * η ^ 2) = c * d * (d * d⁻¹) ^ 2 * η ^ 2 := by
                rw [hd_inv, one_pow, mul_one]; ring
          _ = (c * d ^ 3) * (d⁻¹ * η) ^ 2 := by ring
          _ = (d⁻¹ * η) ^ 2 := by rw [hcd3, one_mul]
      have hcd2 : c * (d ^ 2 * η) = d⁻¹ * η := by
        calc c * (d ^ 2 * η) = c * d ^ 2 * (d * d⁻¹) * η := by rw [hd_inv, mul_one]; ring
          _ = (c * d ^ 3) * (d⁻¹ * η) := by ring
          _ = d⁻¹ * η := by rw [hcd3, one_mul]
      rw [h2, h4, h3]
      calc (η ^ 2 + d ^ 2) + c * ((η ^ 4 + d ^ 4) + (η ^ 3 + d * η ^ 2 + d ^ 2 * η + d ^ 3))
          = (η ^ 2 + c * (η ^ 4 + η ^ 3)) + (c * d ^ 3) + (d ^ 2 + c * d ^ 4) +
              (c * (d * η ^ 2) + c * (d ^ 2 * η)) := by ring
        _ = (η ^ 2 + c * (η ^ 4 + η ^ 3)) + 1 + (d ^ 2 + d) +
              ((d⁻¹ * η) ^ 2 + d⁻¹ * η) := by rw [hcd3, hcd4, hcd1, hcd2]
    have hψ_shift : ∀ η : E_q, stdAddChar₂ E_q (g (η + d)) = -stdAddChar₂ E_q (g η) := fun η ↦ by
      rw [hshift η, stdAddChar₂_add, stdAddChar₂_add, stdAddChar₂_add,
        stdAddChar₂_one_of_odd hq hodd hcard_q, stdAddChar₂_sq_add_self,
        stdAddChar₂_sq_add_self]; ring
    have hsum_eq : -∑ η : E_q, stdAddChar₂ E_q (g η) = ∑ η : E_q, stdAddChar₂ E_q (g η) := by
      rw [← Finset.sum_neg_distrib]
      exact Fintype.sum_equiv (Equiv.addRight d)
        (fun η ↦ -stdAddChar₂ E_q (g η)) (fun η ↦ stdAddChar₂ E_q (g η))
        (fun η ↦ (hψ_shift η).symm)
    linear_combination -(1 / 2 : ℂ) * hsum_eq

end OddCubicQuarticSum

/-! ### Off-diagonal $\xi$-parameterization carriers and $\mathbb{F}_q$-invariants -/

section OffDiagXiDefs

variable {F : Type*} [Field F] [Fintype F]

variable (F) in
/-- The parameter finset $\Xi = \{\xi \in F : \xi \ne 0 \land \xi \ne 1 \land \xi + \xi^{2q} \ne 0
\land \xi^{q+1} \ne 1 \land (\xi + 1)^{q+1} \ne 1\}$ indexing off-diagonal pairs in Lemma 4. -/
def offDiagXiFinset [DecidableEq F] (q : ℕ) : Finset F :=
  Finset.univ.filter fun ξ : F ↦
    ξ ≠ 0 ∧ ξ ≠ 1 ∧ ξ + ξ ^ (2 * q) ≠ 0 ∧ ξ ^ (q + 1) ≠ 1 ∧ (ξ + 1) ^ (q + 1) ≠ 1

variable (F) in
lemma offDiagXiFinset_def [DecidableEq F] (q : ℕ) :
    offDiagXiFinset F q =
      Finset.univ.filter fun ξ : F ↦
        ξ ≠ 0 ∧ ξ ≠ 1 ∧ ξ + ξ ^ (2 * q) ≠ 0 ∧ ξ ^ (q + 1) ≠ 1 ∧ (ξ + 1) ^ (q + 1) ≠ 1 := by
  rfl

@[simp]
lemma mem_offDiagXiFinset_iff [DecidableEq F] {q : ℕ} {ξ : F} :
    ξ ∈ offDiagXiFinset F q ↔
      ξ ≠ 0 ∧ ξ ≠ 1 ∧ ξ + ξ ^ (2 * q) ≠ 0 ∧ ξ ^ (q + 1) ≠ 1 ∧ (ξ + 1) ^ (q + 1) ≠ 1 := by
  simp [offDiagXiFinset]

omit [Fintype F] in
/-- The relative trace $T(\xi) = \xi^q + \xi$ of $\xi \in F$ over $\mathbb{F}_q$. -/
def xiTrace (q : ℕ) (ξ : F) : F := ξ ^ q + ξ

omit [Fintype F] in
lemma xiTrace_def (q : ℕ) (ξ : F) : xiTrace q ξ = ξ ^ q + ξ := by rfl

omit [Fintype F] in
/-- The relative norm $N_1(\xi) = \xi^{q+1}$ of $\xi \in F$ over $\mathbb{F}_q$. -/
def xiNorm1 (q : ℕ) (ξ : F) : F := ξ ^ (q + 1)

omit [Fintype F] in
lemma xiNorm1_def (q : ℕ) (ξ : F) : xiNorm1 q ξ = ξ ^ (q + 1) := by rfl

omit [Fintype F] in
/-- The shifted relative norm $N_2(\xi) = (\xi + 1)^{q+1}$ of $\xi \in F$ over $\mathbb{F}_q$. -/
def xiNorm2 (q : ℕ) (ξ : F) : F := (ξ + 1) ^ (q + 1)

omit [Fintype F] in
lemma xiNorm2_def (q : ℕ) (ξ : F) : xiNorm2 q ξ = (ξ + 1) ^ (q + 1) := by rfl

omit [Fintype F] in
/-- The first $\mathbb{F}_q$-valued rational invariant
$v_1(\xi) = (N_1(\xi) N_2(\xi) + T(\xi)^3) / (N_1(\xi) (N_1(\xi) + 1)^2)$. -/
def v1XiVal (q : ℕ) (ξ : F) : F :=
  (xiNorm1 q ξ * xiNorm2 q ξ + (xiTrace q ξ) ^ 3) / (xiNorm1 q ξ * (xiNorm1 q ξ + 1) ^ 2)

omit [Fintype F] in
lemma v1XiVal_def (q : ℕ) (ξ : F) :
    v1XiVal q ξ =
      (xiNorm1 q ξ * xiNorm2 q ξ + (xiTrace q ξ) ^ 3) / (xiNorm1 q ξ * (xiNorm1 q ξ + 1) ^ 2) := by
  rfl

omit [Fintype F] in
/-- The second $\mathbb{F}_q$-valued rational invariant
$v_2(\xi) = (N_1(\xi) N_2(\xi) + T(\xi)^3) / (N_2(\xi) (N_2(\xi) + 1)^2)$. -/
def v2XiVal (q : ℕ) (ξ : F) : F :=
  (xiNorm1 q ξ * xiNorm2 q ξ + (xiTrace q ξ) ^ 3) / (xiNorm2 q ξ * (xiNorm2 q ξ + 1) ^ 2)

omit [Fintype F] in
lemma v2XiVal_def (q : ℕ) (ξ : F) :
    v2XiVal q ξ =
      (xiNorm1 q ξ * xiNorm2 q ξ + (xiTrace q ξ) ^ 3) / (xiNorm2 q ξ * (xiNorm2 q ξ + 1) ^ 2) := by
  rfl

/-- For every $\xi \in F$, $T(\xi) = \xi^q + \xi$ belongs to $\mathbb{F}_q$. -/
lemma xiTrace_mem_fqSubfield {q m : ℕ} (hq : q = 2 ^ m) (hm : 1 ≤ m)
    (hcard : Fintype.card F = q ^ 2) (ξ : F) :
    xiTrace q ξ ∈ fqSubfield F q m hq hm hcard := by
  rw [mem_fqSubfield_iff, xiTrace_def, add_pow_q hq hm hcard, ← pow_mul, ← sq,
    pow_card_eq_self hcard, add_comm]

/-- For every $\xi \in F$, $N_1(\xi) = \xi^{q+1}$ belongs to $\mathbb{F}_q$. -/
lemma xiNorm1_mem_fqSubfield {q m : ℕ} (hq : q = 2 ^ m) (hm : 1 ≤ m)
    (hcard : Fintype.card F = q ^ 2) (ξ : F) :
    xiNorm1 q ξ ∈ fqSubfield F q m hq hm hcard := by
  rw [mem_fqSubfield_iff, xiNorm1_def, pow_add, pow_one, mul_pow, ← pow_mul, ← sq,
    pow_card_eq_self hcard, mul_comm]

/-- For every $\xi \in F$, $N_2(\xi) = (\xi + 1)^{q+1}$ belongs to $\mathbb{F}_q$. -/
lemma xiNorm2_mem_fqSubfield {q m : ℕ} (hq : q = 2 ^ m) (hm : 1 ≤ m)
    (hcard : Fintype.card F = q ^ 2) (ξ : F) :
    xiNorm2 q ξ ∈ fqSubfield F q m hq hm hcard :=
  xiNorm1_mem_fqSubfield hq hm hcard (ξ + 1)

/-- For every $\xi \in F$, $v_1(\xi)$ belongs to $\mathbb{F}_q$. -/
lemma v1XiVal_mem_fqSubfield {q m : ℕ} (hq : q = 2 ^ m) (hm : 1 ≤ m)
    (hcard : Fintype.card F = q ^ 2) (ξ : F) :
    v1XiVal q ξ ∈ fqSubfield F q m hq hm hcard := by
  let E_q := fqSubfield F q m hq hm hcard
  have hT : xiTrace q ξ ∈ E_q := xiTrace_mem_fqSubfield hq hm hcard ξ
  have hN1 : xiNorm1 q ξ ∈ E_q := xiNorm1_mem_fqSubfield hq hm hcard ξ
  have hN2 : xiNorm2 q ξ ∈ E_q := xiNorm2_mem_fqSubfield hq hm hcard ξ
  exact E_q.div_mem (E_q.add_mem (E_q.mul_mem hN1 hN2) (E_q.pow_mem hT 3))
    (E_q.mul_mem hN1 (E_q.pow_mem (E_q.add_mem hN1 E_q.one_mem) 2))

/-- For every $\xi \in F$, $v_2(\xi)$ belongs to $\mathbb{F}_q$. -/
lemma v2XiVal_mem_fqSubfield {q m : ℕ} (hq : q = 2 ^ m) (hm : 1 ≤ m)
    (hcard : Fintype.card F = q ^ 2) (ξ : F) :
    v2XiVal q ξ ∈ fqSubfield F q m hq hm hcard := by
  let E_q := fqSubfield F q m hq hm hcard
  have hT : xiTrace q ξ ∈ E_q := xiTrace_mem_fqSubfield hq hm hcard ξ
  have hN1 : xiNorm1 q ξ ∈ E_q := xiNorm1_mem_fqSubfield hq hm hcard ξ
  have hN2 : xiNorm2 q ξ ∈ E_q := xiNorm2_mem_fqSubfield hq hm hcard ξ
  exact E_q.div_mem (E_q.add_mem (E_q.mul_mem hN1 hN2) (E_q.pow_mem hT 3))
    (E_q.mul_mem hN2 (E_q.pow_mem (E_q.add_mem hN2 E_q.one_mem) 2))

/-- The first off-diagonal invariant $v_1(\xi)$ viewed as an element of
`fqSubfield F q m hq hm hcard`. -/
def v1Xi {q m : ℕ} (hq : q = 2 ^ m) (hm : 1 ≤ m) (hcard : Fintype.card F = q ^ 2) (ξ : F) :
    fqSubfield F q m hq hm hcard :=
  ⟨v1XiVal q ξ, v1XiVal_mem_fqSubfield hq hm hcard ξ⟩

@[simp]
lemma v1Xi_coe {q m : ℕ} (hq : q = 2 ^ m) (hm : 1 ≤ m) (hcard : Fintype.card F = q ^ 2) (ξ : F) :
    ((v1Xi hq hm hcard ξ : fqSubfield F q m hq hm hcard) : F) = v1XiVal q ξ := by rfl

/-- The second off-diagonal invariant $v_2(\xi)$ viewed as an element of
`fqSubfield F q m hq hm hcard`. -/
def v2Xi {q m : ℕ} (hq : q = 2 ^ m) (hm : 1 ≤ m) (hcard : Fintype.card F = q ^ 2) (ξ : F) :
    fqSubfield F q m hq hm hcard :=
  ⟨v2XiVal q ξ, v2XiVal_mem_fqSubfield hq hm hcard ξ⟩

@[simp]
lemma v2Xi_coe {q m : ℕ} (hq : q = 2 ^ m) (hm : 1 ≤ m) (hcard : Fintype.card F = q ^ 2) (ξ : F) :
    ((v2Xi hq hm hcard ξ : fqSubfield F q m hq hm hcard) : F) = v2XiVal q ξ := by rfl

end OffDiagXiDefs

end Papers.arxiv_2604_13967

end
