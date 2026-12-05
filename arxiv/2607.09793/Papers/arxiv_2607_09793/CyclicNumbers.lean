module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josué Alexander Ibarra, "A counterexample
   to a subadditivity conjecture of Cohen for Sophie Germain cyclic numbers", arXiv:2607.09793,
   https://arxiv.org/abs/2607.09793. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Data.Nat.Count
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Set.Card
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

import Mathlib.Algebra.Group.ULift
import Mathlib.Data.Nat.Squarefree
import Mathlib.GroupTheory.SpecificGroups.ZGroup

/-!
# Cyclic Numbers, Szele's Theorem, and Sophie Germain Cyclic Numbers

This module formalizes the foundational definitions and structural results from Section 1 of
Josué Alexander Ibarra, *"A counterexample to a subadditivity conjecture of Cohen for Sophie
Germain cyclic numbers"* (`arXiv:2607.09793`), under standard Lean axioms.

An integer $n \ge 1$ is a *cyclic number* (OEIS A003277) if $\gcd(n, \varphi(n)) = 1$, where
$\varphi$ denotes Euler's totient function. By Szele's theorem (1947), a positive integer $n$
satisfies $\gcd(n, \varphi(n)) = 1$ if and only if every group of order $n$ is cyclic. Following
Cohen, an integer $n$ is *Sophie Germain cyclic* (OEIS A397387) if both $n$ and $2n + 1$ are
cyclic numbers, and $C_\sigma(N)$ counts the Sophie Germain cyclic integers in $[1, N]$.

## Main declarations

* `Papers.«arxiv-2607.09793».IsCyclicNumber`: predicate $\gcd(n, \varphi(n)) = 1$ characterizing
  cyclic numbers (OEIS A003277), together with decidability, squarefreeness, divisor closure,
  multiplicativity, parity restrictions, and the initial enumeration on $[1, 23]$.
* `Papers.«arxiv-2607.09793».isCyclic_of_isCyclicNumber`,
  `Papers.«arxiv-2607.09793».isCyclicNumber_of_forall_finite_group_isCyclic`,
  `Papers.«arxiv-2607.09793».isCyclicNumber_iff_forall_finite_group_isCyclic`,
  `Papers.«arxiv-2607.09793».isCyclicNumber_iff_forall_group_isCyclic`: Szele's group-theoretic
  characterization of cyclic numbers across arbitrary universes.
* `Papers.«arxiv-2607.09793».IsSophieGermainCyclic`: predicate stating that both $n$ and $2n + 1$
  are cyclic numbers (OEIS A397387).
* `Papers.«arxiv-2607.09793».sophieGermainCyclicCount`: counting function $C_\sigma(N)$ of Sophie
  Germain cyclic integers in $[1, N]$, its equivalence with `Nat.count` and `Set.ncard`, interval
  splitting identities on $(A, B]$, and the evaluation $C_\sigma(31) = 10$.

## Source correspondence

* Abstract and Section 1 (`arXiv:2607.09793`, lines 26–56): definition of cyclic numbers via
  $\gcd(n, \varphi(n)) = 1$, equivalence with every group of order $n$ being cyclic, enumeration
  of OEIS A003277 up to $23$, definition of Sophie Germain cyclic numbers and $C_\sigma(N)$,
  enumeration of OEIS A397387 up to $31$, and $C_\sigma(31) = 10$.
* Section 2 (`arXiv:2607.09793`, lines 90–100): interval splitting identity
  $C_\sigma(N + M) = C_\sigma(N) + \#\{k \in (N, N + M] : k \text{ is Sophie Germain cyclic}\}$.
* Section 3 (`arXiv:2607.09793`, lines 121–124): equivalence of the `Finset.Icc` definition of
  $C_\sigma(N)$ with `Nat.count` below $N + 1$.
-/

@[expose] public section

namespace Papers.arxiv_2607_09793

universe u

/-! ### Cyclic numbers (OEIS A003277) -/

/-- A natural number `n` is a *cyclic number* (OEIS A003277) if `n` is coprime to its Euler
totient `n.totient` (note that `0` is automatically excluded since `gcd(0, φ(0)) = 0 ≠ 1`). -/
def IsCyclicNumber (n : ℕ) : Prop :=
  n.Coprime n.totient

/-- Definitional unfolding of `IsCyclicNumber`. -/
theorem isCyclicNumber_def (n : ℕ) : IsCyclicNumber n = n.Coprime n.totient :=
  rfl

/-- Characterization of `IsCyclicNumber n` as coprimality of `n` and `n.totient`. -/
@[simp, grind =]
theorem isCyclicNumber_iff (n : ℕ) : IsCyclicNumber n ↔ n.Coprime n.totient :=
  Iff.rfl

/-- Decidability of `IsCyclicNumber`. -/
instance instDecidablePredIsCyclicNumber : DecidablePred IsCyclicNumber :=
  fun n ↦ inferInstanceAs (Decidable (n.Coprime n.totient))

/-- Zero is not a cyclic number because `gcd(0, φ(0)) = gcd(0, 0) = 0 ≠ 1`. -/
@[simp high]
theorem not_isCyclicNumber_zero : ¬ IsCyclicNumber 0 := by
  decide

/-- Every cyclic number is strictly positive. -/
theorem pos_of_isCyclicNumber {n : ℕ} (h : IsCyclicNumber n) : 0 < n := by
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · exact (not_isCyclicNumber_zero h).elim
  · exact hpos

/-- Every cyclic number is at least `1`. -/
theorem one_le_of_isCyclicNumber {n : ℕ} (h : IsCyclicNumber n) : 1 ≤ n :=
  pos_of_isCyclicNumber h

/-- A natural number `n` is cyclic if and only if `1 ≤ n` and `gcd(n, φ(n)) = 1`. -/
theorem isCyclicNumber_iff_one_le_and_coprime (n : ℕ) :
    IsCyclicNumber n ↔ 1 ≤ n ∧ n.Coprime n.totient :=
  ⟨fun h ↦ ⟨one_le_of_isCyclicNumber h, h⟩, fun h ↦ h.2⟩

/-- The integer `1` is a cyclic number. -/
@[simp high]
theorem isCyclicNumber_one : IsCyclicNumber 1 := by
  decide

/-- The integer `2` is a cyclic number. -/
@[simp high]
theorem isCyclicNumber_two : IsCyclicNumber 2 := by
  decide

/-- Every prime number `p` is a cyclic number since `φ(p) = p - 1` is coprime to `p`. -/
theorem isCyclicNumber_of_prime {p : ℕ} (hp : p.Prime) : IsCyclicNumber p := by
  rw [isCyclicNumber_iff, Nat.totient_prime hp]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hp.one_lt.le
  simp [add_comm]

/-- Every cyclic number is squarefree: if `p^2 ∣ n` for a prime `p`, then `p` divides both `n`
and `φ(n)`. -/
theorem squarefree_of_isCyclicNumber {n : ℕ} (h : IsCyclicNumber n) : Squarefree n := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hdvd
  obtain ⟨m, rfl⟩ := hdvd
  have hpn : p ∣ p * p * m := ⟨p * m, mul_assoc p p m⟩
  have hptot : p ∣ (p * p * m).totient := by
    rw [mul_assoc, Nat.totient_mul_of_dvd (dvd_mul_right p m)]
    exact dvd_mul_right p (p * m).totient
  exact hp.not_dvd_one (h.gcd_eq_one ▸ Nat.dvd_gcd hpn hptot)

/-- Any divisor of a cyclic number is itself a cyclic number. -/
theorem isCyclicNumber_of_dvd {d n : ℕ} (hdn : d ∣ n) (hn : IsCyclicNumber n) :
    IsCyclicNumber d :=
  hn.of_dvd hdn (Nat.totient_dvd_of_dvd hdn)

/-- A product `m * n` is a cyclic number if and only if `m` and `n` are coprime cyclic numbers
satisfying `gcd(m, φ(n)) = 1` and `gcd(n, φ(m)) = 1`. -/
theorem isCyclicNumber_mul_iff {m n : ℕ} :
    IsCyclicNumber (m * n) ↔
      IsCyclicNumber m ∧ IsCyclicNumber n ∧ m.Coprime n ∧
        m.Coprime n.totient ∧ n.Coprime m.totient := by
  refine ⟨fun h ↦ ?_, fun ⟨hm, hn, hmn, hmnt, hnmt⟩ ↦ ?_⟩
  · have hm : IsCyclicNumber m := isCyclicNumber_of_dvd (dvd_mul_right m n) h
    have hn : IsCyclicNumber n := isCyclicNumber_of_dvd (dvd_mul_left n m) h
    have hmn : m.Coprime n := Nat.coprime_of_squarefree_mul (squarefree_of_isCyclicNumber h)
    have hcop : (m * n).Coprime (m.totient * n.totient) := by
      rwa [isCyclicNumber_iff, Nat.totient_mul hmn] at h
    rw [Nat.coprime_mul_iff_left, Nat.coprime_mul_iff_right, Nat.coprime_mul_iff_right] at hcop
    exact ⟨hm, hn, hmn, hcop.1.2, hcop.2.1⟩
  · rw [isCyclicNumber_iff, Nat.totient_mul hmn, Nat.coprime_mul_iff_left,
      Nat.coprime_mul_iff_right, Nat.coprime_mul_iff_right]
    exact ⟨⟨hm, hmnt⟩, ⟨hnmt, hn⟩⟩

/-- No even integer strictly greater than `2` is a cyclic number, since `φ(n)` is even for all
`n > 2`. -/
theorem not_isCyclicNumber_of_even_of_two_lt {n : ℕ} (heven : Even n) (hgt : 2 < n) :
    ¬ IsCyclicNumber n := by
  intro h
  have h2n : 2 ∣ n := heven.two_dvd
  have h2tot : 2 ∣ n.totient := (Nat.totient_even hgt).two_dvd
  exact Nat.prime_two.not_dvd_one (h.gcd_eq_one ▸ Nat.dvd_gcd h2n h2tot)

/-- An integer `n` is both even and cyclic if and only if `n = 2`. -/
theorem even_and_isCyclicNumber_iff {n : ℕ} : Even n ∧ IsCyclicNumber n ↔ n = 2 := by
  refine ⟨fun ⟨heven, hcyc⟩ ↦ ?_, ?_⟩
  · have hpos : 1 ≤ n := one_le_of_isCyclicNumber hcyc
    have hle : n ≤ 2 := by
      by_contra! hgt
      exact not_isCyclicNumber_of_even_of_two_lt heven hgt hcyc
    rcases eq_or_lt_of_le hle with rfl | hlt
    · rfl
    · have hn1 : n = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp hlt) hpos
      subst hn1
      exact absurd heven (by decide)
  · rintro rfl
    exact ⟨⟨1, rfl⟩, isCyclicNumber_two⟩

/-- Every cyclic number strictly greater than `2` is odd. -/
theorem odd_of_isCyclicNumber_of_two_lt {n : ℕ} (h : IsCyclicNumber n) (hgt : 2 < n) :
    Odd n :=
  Nat.not_even_iff_odd.mp fun heven ↦ not_isCyclicNumber_of_even_of_two_lt heven hgt h

/-- The cyclic numbers in `[1, 23]` are `{1, 2, 3, 5, 7, 11, 13, 15, 17, 19, 23}` (OEIS A003277). -/
theorem filter_isCyclicNumber_Icc_one_twentyThree :
    (Finset.Icc 1 23).filter IsCyclicNumber = {1, 2, 3, 5, 7, 11, 13, 15, 17, 19, 23} := by
  decide

/-! ### Szele's theorem (1947): group-theoretic characterization of cyclic numbers -/

/-- Forward direction of Szele's theorem: if `n` is a cyclic number (`gcd(n, φ(n)) = 1`), then
every group `G` with `Nat.card G = n` is cyclic. -/
theorem isCyclic_of_isCyclicNumber {G : Type u} [Group G] {n : ℕ}
    (hcard : Nat.card G = n) (hn : IsCyclicNumber n) : IsCyclic G := by
  have hsq : Squarefree (Nat.card G) := hcard ▸ squarefree_of_isCyclicNumber hn
  have : Finite G := Nat.finite_of_card_ne_zero hsq.ne_zero
  have : IsZGroup G := IsZGroup.of_squarefree hsq
  have : IsCyclic (commutator G) := IsZGroup.isCyclic_commutator G
  let φ : G →* MulAut (commutator G) := MulAut.conjNormal
  have hdvd_n : Nat.card φ.range ∣ n := hcard ▸ Subgroup.card_range_dvd φ
  have hdvd_tot : Nat.card φ.range ∣ n.totient := by
    refine (φ.range.card_subgroup_dvd_card).trans ?_
    rw [IsCyclic.card_mulAut (commutator G)]
    exact Nat.totient_dvd_of_dvd (hcard ▸ (commutator G).card_subgroup_dvd_card)
  have hcard_one : Nat.card φ.range = 1 :=
    Nat.dvd_one.mp (hn.gcd_eq_one ▸ Nat.dvd_gcd hdvd_n hdvd_tot)
  have htriv : φ = 1 :=
    MonoidHom.range_eq_bot_iff.mp ((Subgroup.eq_bot_iff_card φ.range).mpr hcard_one)
  have hker_le : (Group.Abelianization.of (G := G)).ker ≤ Subgroup.center G := by
    rw [Group.Abelianization.ker_of]
    intro x hx
    rw [Subgroup.mem_center_iff]
    intro g
    have hg : MulAut.conjNormal g (⟨x, hx⟩ : commutator G) = ⟨x, hx⟩ := by
      have hφg : φ g = 1 := DFunLike.congr_fun htriv g
      simpa [φ] using DFunLike.congr_fun hφg ⟨x, hx⟩
    have hg' : g * x * g⁻¹ = x := by
      simpa [Subtype.ext_iff] using hg
    exact mul_inv_eq_iff_eq_mul.mp hg'
  let _ : CommGroup G := commGroupOfCyclicCenterQuotient Group.Abelianization.of hker_le
  exact IsCyclic.of_exponent_eq_card (IsZGroup.exponent_eq_card G)

/-- Transfers universal cyclicity of finite groups of cardinality `n` in `Type u` down to `Type`. -/
private theorem isCyclic_type0_of_forall {n : ℕ}
    (h : ∀ (G : Type u) [Group G] [Finite G], Nat.card G = n → IsCyclic G)
    (G₀ : Type) [Group G₀] [Finite G₀] (hcard : Nat.card G₀ = n) : IsCyclic G₀ := by
  have : Finite (ULift.{u} G₀) := Finite.of_equiv G₀ Equiv.ulift.symm
  have hcard' : Nat.card (ULift.{u} G₀) = n := (Nat.card_congr Equiv.ulift).trans hcard
  have _ : IsCyclic (ULift.{u} G₀) := h (ULift.{u} G₀) hcard'
  exact isCyclic_of_surjective MulEquiv.ulift.toMonoidHom MulEquiv.ulift.surjective

/-- If `n ≥ 1` and every finite group of order `n` in `Type` is cyclic, then `n` is squarefree. -/
private theorem squarefree_of_forall_type0_isCyclic {n : ℕ} (hn : 1 ≤ n)
    (h : ∀ (G₀ : Type) [Group G₀] [Finite G₀], Nat.card G₀ = n → IsCyclic G₀) :
    Squarefree n := by
  by_contra hsq
  rw [Nat.squarefree_iff_prime_squarefree] at hsq
  push Not at hsq
  obtain ⟨p, hp, hdvd⟩ := hsq
  obtain ⟨m, rfl⟩ := hdvd
  have hpm_ne : p * m ≠ 0 := by
    intro hzero
    rw [mul_assoc, hzero, mul_zero] at hn
    exact Nat.not_succ_le_zero 0 hn
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p * m) := ⟨hpm_ne⟩
  let G₀ := Multiplicative (ZMod p) × Multiplicative (ZMod (p * m))
  have hcard : Nat.card G₀ = p * p * m := by
    rw [Nat.card_prod, Nat.card_congr Multiplicative.toAdd, Nat.card_congr Multiplicative.toAdd,
      Nat.card_zmod, Nat.card_zmod, mul_assoc]
  have hcyc : IsCyclic G₀ := h G₀ hcard
  have hcop : (Nat.card (Multiplicative (ZMod p))).Coprime
      (Nat.card (Multiplicative (ZMod (p * m)))) :=
    (Group.isCyclic_prod_iff.mp hcyc).2.2
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_congr Multiplicative.toAdd,
    Nat.card_zmod, Nat.card_zmod] at hcop
  exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl (dvd_mul_right p m))

/-- For primes `p` and `q` with `p ∣ q - 1`, there exists a finite non-commutative (hence
non-cyclic) semidirect product in `Type` of cardinality `q * p`. -/
private theorem exists_noncyclic_group_card_mul_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ∣ q - 1) :
    ∃ (S : Type) (_ : Group S) (_ : Finite S), Nat.card S = q * p ∧ ¬ IsCyclic S := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero q := ⟨hq.ne_zero⟩
  let N := Multiplicative (ZMod q)
  have hN_cyc : IsCyclic N := isCyclic_multiplicative_iff.mpr inferInstance
  have hN_card : Nat.card N = q :=
    (Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod q)
  have hAut_card : Nat.card (MulAut N) = q - 1 := by
    rw [IsCyclic.card_mulAut N, hN_card, Nat.totient_prime hq]
  have hq_sub_ne : q - 1 ≠ 0 := Nat.sub_ne_zero_of_lt hq.one_lt
  have : Finite (MulAut N) := Nat.finite_of_card_ne_zero (hAut_card ▸ hq_sub_ne)
  have hp_dvd_aut : p ^ 1 ∣ Nat.card (MulAut N) := by
    rw [pow_one, hAut_card]
    exact hpq
  obtain ⟨K, hK_card⟩ := Sylow.exists_subgroup_card_pow_prime p hp_dvd_aut
  rw [pow_one] at hK_card
  have : Finite K := Nat.finite_of_card_ne_zero (hK_card ▸ hp.ne_zero)
  have : Nontrivial K := Finite.one_lt_card_iff_nontrivial.mp (hK_card ▸ hp.one_lt)
  obtain ⟨k, hk_ne⟩ := exists_ne (1 : K)
  have hk_aut_ne : (k : MulAut N) ≠ 1 := fun h ↦ hk_ne (Subtype.ext h)
  obtain ⟨x, hx⟩ : ∃ x : N, (k : MulAut N) x ≠ x := by
    by_contra! hall
    exact hk_aut_ne (MulEquiv.ext hall)
  let S := N ⋊[K.subtype] K
  have : Finite S := Finite.of_equiv (N × K) SemidirectProduct.equivProd.symm
  have hS_card : Nat.card S = q * p := by
    rw [Nat.card_congr SemidirectProduct.equivProd, Nat.card_prod, hN_card, hK_card]
  refine ⟨S, inferInstance, inferInstance, hS_card, fun hS_cyc ↦ ?_⟩
  let cm : CommGroup S := hS_cyc.commGroup
  have hcomm : (SemidirectProduct.inr k * SemidirectProduct.inl x : S) =
      SemidirectProduct.inl x * SemidirectProduct.inr k := cm.mul_comm _ _
  have hleft : ((SemidirectProduct.inr k * SemidirectProduct.inl x : N ⋊[K.subtype] K)).left =
      ((SemidirectProduct.inl x * SemidirectProduct.inr k : N ⋊[K.subtype] K)).left :=
    congr_arg SemidirectProduct.left hcomm
  simp only [SemidirectProduct.mul_left, SemidirectProduct.left_inr, SemidirectProduct.right_inr,
    Subgroup.coe_subtype, one_mul, SemidirectProduct.left_inl, SemidirectProduct.right_inl,
    map_one, mul_one] at hleft
  exact hx hleft

/-- Euclid's lemma over a finite product of natural numbers. -/
private theorem exists_mem_dvd_of_prime_dvd_prod {p : ℕ} (hp : p.Prime)
    {s : Finset ℕ} {f : ℕ → ℕ} (hdvd : p ∣ ∏ q ∈ s, f q) :
    ∃ q ∈ s, p ∣ f q := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty] at hdvd
    exact (hp.not_dvd_one hdvd).elim
  | insert a t hat ih =>
    rw [Finset.prod_insert hat] at hdvd
    rcases hp.dvd_mul.mp hdvd with hpa | hpt
    · exact ⟨a, Finset.mem_insert_self a t, hpa⟩
    · obtain ⟨q, hqt, hpq⟩ := ih hpt
      exact ⟨q, Finset.mem_insert_of_mem hqt, hpq⟩

/-- Converse direction of Szele's theorem for finite groups: if `1 ≤ n` and every finite group of
cardinality `n` in `Type u` is cyclic, then `n` is a cyclic number (`gcd(n, φ(n)) = 1`). -/
theorem isCyclicNumber_of_forall_finite_group_isCyclic {n : ℕ} (hn : 1 ≤ n)
    (h : ∀ (G : Type u) [Group G] [Finite G], Nat.card G = n → IsCyclic G) :
    IsCyclicNumber n := by
  have h0 : ∀ (G₀ : Type) [Group G₀] [Finite G₀], Nat.card G₀ = n → IsCyclic G₀ :=
    fun G₀ _ _ hcard ↦ isCyclic_type0_of_forall h G₀ hcard
  have hsq : Squarefree n := squarefree_of_forall_type0_isCyclic hn h0
  rw [isCyclicNumber_iff]
  by_contra hnot_cop
  obtain ⟨p, hp, hpn, hptot⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnot_cop
  rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree hsq,
    Nat.div_self (Nat.pos_of_ne_zero hsq.ne_zero), one_mul] at hptot
  obtain ⟨q, hq_mem, hpq⟩ := exists_mem_dvd_of_prime_dvd_prod hp hptot
  have hq : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hqn : q ∣ n := Nat.dvd_of_mem_primeFactors hq_mem
  have hqp_ne : q ≠ p := by
    rintro rfl
    have hle : q ≤ q - 1 := Nat.le_of_dvd (Nat.sub_pos_of_lt hq.one_lt) hpq
    exact Nat.not_succ_le_self (q - 1) (Nat.sub_add_cancel hq.one_lt.le ▸ hle)
  have hqp_dvd : q * p ∣ n :=
    ((Nat.coprime_primes hq hp).mpr hqp_ne).mul_dvd_of_dvd_of_dvd hqn hpn
  obtain ⟨m, rfl⟩ := hqp_dvd
  have hm_ne : m ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hn
    exact Nat.not_succ_le_zero 0 hn
  have : NeZero m := ⟨hm_ne⟩
  obtain ⟨S, _, _, hS_card, hS_ncyc⟩ := exists_noncyclic_group_card_mul_primes hp hq hpq
  let G₀ := S × Multiplicative (ZMod m)
  have hG₀_card : Nat.card G₀ = q * p * m := by
    rw [Nat.card_prod, hS_card, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hG₀_cyc : IsCyclic G₀ := h0 G₀ hG₀_card
  exact hS_ncyc (isCyclic_left_of_prod S (Multiplicative (ZMod m)))

/-- Szele's theorem (1947) for finite groups: for every integer `n ≥ 1`, `n` is a cyclic number
(`gcd(n, φ(n)) = 1`) if and only if every finite group of cardinality `n` in `Type u` is cyclic. -/
theorem isCyclicNumber_iff_forall_finite_group_isCyclic {n : ℕ} (hn : 1 ≤ n) :
    IsCyclicNumber n ↔ ∀ (G : Type u) [Group G] [Finite G], Nat.card G = n → IsCyclic G :=
  ⟨fun hcyc _ _ _ hcard ↦ isCyclic_of_isCyclicNumber hcard hcyc,
    isCyclicNumber_of_forall_finite_group_isCyclic hn⟩

/-- Szele's theorem across all natural numbers `n` (without a `Finite` hypothesis): `n` is a
cyclic number (`gcd(n, φ(n)) = 1`) if and only if every group `G` in `Type u` satisfying
`Nat.card G = n` is cyclic. At `n = 0`, `ULift (Multiplicative ℤ × Multiplicative ℤ)` has
`Nat.card` equal to `0` and is not cyclic. -/
theorem isCyclicNumber_iff_forall_group_isCyclic (n : ℕ) :
    IsCyclicNumber n ↔ ∀ (G : Type u) [Group G], Nat.card G = n → IsCyclic G := by
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · refine ⟨fun h ↦ (not_isCyclicNumber_zero h).elim, fun h ↦ ?_⟩
    let G₀ := Multiplicative ℤ × Multiplicative ℤ
    have hcard : Nat.card (ULift.{u} G₀) = 0 :=
      (Nat.card_congr Equiv.ulift).trans Nat.card_eq_zero_of_infinite
    have _ : IsCyclic (ULift.{u} G₀) := h (ULift.{u} G₀) hcard
    have hcyc₀ : IsCyclic G₀ :=
      isCyclic_of_surjective MulEquiv.ulift.toMonoidHom MulEquiv.ulift.surjective
    exact (not_isCyclic_prod_of_infinite_nontrivial
      (Multiplicative ℤ) (Multiplicative ℤ) hcyc₀).elim
  · refine ⟨fun hcyc _ _ hcard ↦ isCyclic_of_isCyclicNumber hcard hcyc, fun h ↦ ?_⟩
    exact isCyclicNumber_of_forall_finite_group_isCyclic hpos fun G _ _ hcard ↦ h G hcard

/-! ### Sophie Germain cyclic numbers (OEIS A397387) and counting function -/

/-- A natural number `n` is *Sophie Germain cyclic* (OEIS A397387) if both `n` and `2 * n + 1` are
cyclic numbers. -/
def IsSophieGermainCyclic (n : ℕ) : Prop :=
  IsCyclicNumber n ∧ IsCyclicNumber (2 * n + 1)

/-- Definitional unfolding of `IsSophieGermainCyclic`. -/
theorem isSophieGermainCyclic_def (n : ℕ) :
    IsSophieGermainCyclic n = (IsCyclicNumber n ∧ IsCyclicNumber (2 * n + 1)) :=
  rfl

/-- Characterization of `IsSophieGermainCyclic n` as `IsCyclicNumber n ∧ IsCyclicNumber (2*n+1)`. -/
@[simp, grind =]
theorem isSophieGermainCyclic_iff (n : ℕ) :
    IsSophieGermainCyclic n ↔ IsCyclicNumber n ∧ IsCyclicNumber (2 * n + 1) :=
  Iff.rfl

/-- Decidability of `IsSophieGermainCyclic`. -/
instance instDecidablePredIsSophieGermainCyclic : DecidablePred IsSophieGermainCyclic :=
  fun n ↦ inferInstanceAs (Decidable (IsCyclicNumber n ∧ IsCyclicNumber (2 * n + 1)))

/-- Zero is not a Sophie Germain cyclic number. -/
@[simp high]
theorem not_isSophieGermainCyclic_zero : ¬ IsSophieGermainCyclic 0 := by
  decide

/-- Every Sophie Germain cyclic number is at least `1`. -/
theorem one_le_of_isSophieGermainCyclic {n : ℕ} (h : IsSophieGermainCyclic n) : 1 ≤ n :=
  one_le_of_isCyclicNumber h.1

/-- Explicit positive-integer characterization of `IsSophieGermainCyclic`. -/
theorem isSophieGermainCyclic_iff_one_le (n : ℕ) :
    IsSophieGermainCyclic n ↔ 1 ≤ n ∧ IsCyclicNumber n ∧ IsCyclicNumber (2 * n + 1) :=
  ⟨fun h ↦ ⟨one_le_of_isSophieGermainCyclic h, h.1, h.2⟩, fun h ↦ ⟨h.2.1, h.2.2⟩⟩

/-- No even integer strictly greater than `2` is Sophie Germain cyclic. -/
theorem not_isSophieGermainCyclic_of_even_of_two_lt {n : ℕ} (heven : Even n) (hgt : 2 < n) :
    ¬ IsSophieGermainCyclic n :=
  fun h ↦ not_isCyclicNumber_of_even_of_two_lt heven hgt h.1

/-- Counting function `C_σ(N)` of Sophie Germain cyclic integers in the closed interval `[1, N]`. -/
def sophieGermainCyclicCount (N : ℕ) : ℕ :=
  ((Finset.Icc 1 N).filter IsSophieGermainCyclic).card

/-- Definitional unfolding of `sophieGermainCyclicCount`. -/
theorem sophieGermainCyclicCount_def (N : ℕ) :
    sophieGermainCyclicCount N = ((Finset.Icc 1 N).filter IsSophieGermainCyclic).card :=
  rfl

/-- Equivalence of `sophieGermainCyclicCount N` with `Nat.count IsSophieGermainCyclic (N + 1)`,
since `0` is not Sophie Germain cyclic. -/
theorem sophieGermainCyclicCount_eq_count (N : ℕ) :
    sophieGermainCyclicCount N = Nat.count IsSophieGermainCyclic (N + 1) := by
  rw [sophieGermainCyclicCount_def, Nat.count_eq_card_filter_range]
  congr 1
  ext k
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
  refine ⟨fun ⟨⟨_, hkN⟩, hsg⟩ ↦ ⟨Nat.lt_succ_of_le hkN, hsg⟩,
    fun ⟨hklt, hsg⟩ ↦ ⟨⟨one_le_of_isSophieGermainCyclic hsg, Nat.le_of_lt_succ hklt⟩, hsg⟩⟩

/-- Equivalence of `sophieGermainCyclicCount N` with the `Set.ncard` of Sophie Germain cyclic
integers in `[1, N]`, matching the set-builder notation in the source paper. -/
theorem sophieGermainCyclicCount_eq_ncard (N : ℕ) :
    sophieGermainCyclicCount N =
      {k : ℕ | 1 ≤ k ∧ k ≤ N ∧ IsSophieGermainCyclic k}.ncard := by
  rw [sophieGermainCyclicCount_def, ← Set.ncard_coe_finset]
  congr 1
  ext k
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc, Set.mem_ofPred_eq, and_assoc]

/-- At `N = 0`, the interval `[1, 0]` is empty, so `C_σ(0) = 0`. -/
@[simp]
theorem sophieGermainCyclicCount_zero : sophieGermainCyclicCount 0 = 0 := by
  decide

/-- One-step recurrence for `sophieGermainCyclicCount`. -/
theorem sophieGermainCyclicCount_succ (N : ℕ) :
    sophieGermainCyclicCount (N + 1) =
      sophieGermainCyclicCount N + if IsSophieGermainCyclic (N + 1) then 1 else 0 := by
  rw [sophieGermainCyclicCount_eq_count, sophieGermainCyclicCount_eq_count, Nat.count_succ]

/-- The counting function `sophieGermainCyclicCount` is monotone nondecreasing. -/
theorem sophieGermainCyclicCount_mono : Monotone sophieGermainCyclicCount := by
  intro A B hAB
  rw [sophieGermainCyclicCount_eq_count, sophieGermainCyclicCount_eq_count]
  exact Nat.count_monotone IsSophieGermainCyclic (Nat.add_le_add_right hAB 1)

/-- Interval splitting identity: for `A ≤ B`, `C_σ(B)` equals `C_σ(A)` plus the number of Sophie
Germain cyclic integers in the half-open window `(A, B]`. -/
theorem sophieGermainCyclicCount_eq_add_card_Ioc {A B : ℕ} (hAB : A ≤ B) :
    sophieGermainCyclicCount B =
      sophieGermainCyclicCount A + ((Finset.Ioc A B).filter IsSophieGermainCyclic).card := by
  rw [sophieGermainCyclicCount_def, sophieGermainCyclicCount_def,
    ← Finset.card_union_of_disjoint]
  · congr 1
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]
    refine ⟨fun ⟨⟨hk1, hkB⟩, hsg⟩ ↦ ?_, fun h ↦ ?_⟩
    · rcases le_or_gt k A with hkA | hAk
      · exact Or.inl ⟨⟨hk1, hkA⟩, hsg⟩
      · exact Or.inr ⟨⟨hAk, hkB⟩, hsg⟩
    · rcases h with ⟨⟨hk1, hkA⟩, hsg⟩ | ⟨⟨hAk, hkB⟩, hsg⟩
      · exact ⟨⟨hk1, hkA.trans hAB⟩, hsg⟩
      · exact ⟨⟨(Nat.zero_le A).trans_lt hAk, hkB⟩, hsg⟩
  · rw [Finset.disjoint_left]
    intro k hk₁ hk₂
    rw [Finset.mem_filter, Finset.mem_Icc] at hk₁
    rw [Finset.mem_filter, Finset.mem_Ioc] at hk₂
    exact not_lt_of_ge hk₁.1.2 hk₂.1.1

/-- Window decomposition `C_σ(N + M) = C_σ(N) + #{k ∈ (N, N + M] : IsSophieGermainCyclic k}`. -/
theorem sophieGermainCyclicCount_add_eq (N M : ℕ) :
    sophieGermainCyclicCount (N + M) =
      sophieGermainCyclicCount N +
        ((Finset.Ioc N (N + M)).filter IsSophieGermainCyclic).card :=
  sophieGermainCyclicCount_eq_add_card_Ioc (Nat.le_add_right N M)

/-- The Sophie Germain cyclic integers in `[1, 31]` are `{1, 2, 3, 5, 7, 11, 15, 17, 23, 29}`
(OEIS A397387). -/
theorem filter_isSophieGermainCyclic_Icc_one_thirtyOne :
    (Finset.Icc 1 31).filter IsSophieGermainCyclic = {1, 2, 3, 5, 7, 11, 15, 17, 23, 29} := by
  decide

/-- There are `10` Sophie Germain cyclic integers in `[1, 31]`, i.e., `C_σ(31) = 10`. -/
theorem sophieGermainCyclicCount_thirtyOne : sophieGermainCyclicCount 31 = 10 := by
  rw [sophieGermainCyclicCount_def, filter_isSophieGermainCyclic_Icc_one_thirtyOne]
  decide

end Papers.arxiv_2607_09793
