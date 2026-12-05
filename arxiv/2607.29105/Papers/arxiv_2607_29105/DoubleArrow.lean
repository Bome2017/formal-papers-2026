module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brecht F. Verbeken, "The N-Prime Graph
   Question is equivalent to the Prime Graph Question", arXiv:2607.29105,
   https://arxiv.org/abs/2607.29105. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Order.NPrimeGraph
public import Mathlib.GroupTheory.SpecificGroups.Quaternion

import Mathlib.GroupTheory.Subgroup.Centralizer

/-!
# Symmetric Edge-Set Operator, Double-Arrow Principle, and Normalizer Witness

This module formalizes the graph-theoretic preliminaries and normalizer remark from
Brecht F. Verbeken, *The $N$-Prime Graph Question is equivalent to the Prime Graph Question*
(`arXiv:2607.29105`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

- `Papers.arxiv_2607_29105.symEdgeSet`: the symmetric directed-pair operator
  $\mathrm{Sym}(E) = \{(p, q) \mid \{p, q\} \in E\}$ associating a directed arc set to an
  undirected edge set, together with its identification with `SimpleGraph.toDigraph.arcSet`.
- `Papers.arxiv_2607_29105.double_arrow_principle` (Lemma 2.1, `lem:double`): for any group $X$
  and primes $p, q \in \pi(X)$, the undirected edge $\{p, q\}$ lies in the Gruenberg--Kegel
  (prime) graph if and only if both directed arcs $(q, p)$ and $(p, q)$ lie in the $N$-prime
  graph $\Gamma_N(X)$, together with the adjacency form
  `primeGraph_adj_iff_nPrimeGraph_adj_both` and the explicit distinct-primes form
  `mem_edgeSet_primeGraph_iff_mem_arcSet_nPrimeGraph_of_ne`.
- `Papers.arxiv_2607_29105.remark_three_two_witness` (Remark 3.2): an explicit finite group
  witness using the dicyclic group $\mathrm{Dic}_{12} \cong \mathrm{QuaternionGroup}\; 3$ showing
  that even when an element $x \in N_G(\langle a \rangle)$ induces the nontrivial squaring
  automorphism $a \mapsto a^2$ of order $2$ on an element $a$ of order $3$ and the arc $2 \to 3$
  occurs in $\Gamma_N(G)$, every element $y \in G$ of order $2$ commutes with $a$ (centralizing
  $\langle a \rangle$) and hence fails to induce $a \mapsto a^2$.
-/

public section

namespace Papers.arxiv_2607_29105

/-! ### Symmetric edge-set operator -/

/-- The directed arc set obtained by replacing each undirected edge `{p, q} ∈ E` with both
ordered pairs `(p, q)` and `(q, p)`. -/
def symEdgeSet {V : Type*} (E : Set (Sym2 V)) : Set (V × V) :=
  {a | s(a.1, a.2) ∈ E}

/-- Unfolding identity for `symEdgeSet`. -/
theorem symEdgeSet_def {V : Type*} (E : Set (Sym2 V)) :
    symEdgeSet E = {a | s(a.1, a.2) ∈ E} := by
  rfl

/-- Membership characterization for `symEdgeSet`. -/
@[simp]
theorem mem_symEdgeSet_iff {V : Type*} {E : Set (Sym2 V)} {a : V × V} :
    a ∈ symEdgeSet E ↔ s(a.1, a.2) ∈ E := by
  rfl

/-- Pair-membership characterization for `symEdgeSet`. -/
theorem mem_symEdgeSet_pair_iff {V : Type*} {E : Set (Sym2 V)} {p q : V} :
    (p, q) ∈ symEdgeSet E ↔ s(p, q) ∈ E := by
  rfl

/-- Swapping coordinates preserves membership in `symEdgeSet`. -/
theorem mem_symEdgeSet_swap_iff {V : Type*} {E : Set (Sym2 V)} {p q : V} :
    (q, p) ∈ symEdgeSet E ↔ (p, q) ∈ symEdgeSet E := by
  simp [Sym2.eq_swap]

/-- `symEdgeSet` is injective on sets of unordered pairs. -/
theorem symEdgeSet_injective {V : Type*} : Function.Injective (symEdgeSet (V := V)) := by
  intro E₁ E₂ h
  ext e
  induction e using Sym2.ind with
  | _ p q =>
    simpa [mem_symEdgeSet_pair_iff] using Set.ext_iff.mp h (p, q)

/-- Equality of symmetric edge sets is equivalent to equality of the underlying edge sets. -/
theorem symEdgeSet_inj {V : Type*} {E₁ E₂ : Set (Sym2 V)} :
    symEdgeSet E₁ = symEdgeSet E₂ ↔ E₁ = E₂ :=
  symEdgeSet_injective.eq_iff

/-- Applying `symEdgeSet` to the edge set of a simple graph yields the arc set of its
associated symmetric digraph. -/
theorem symEdgeSet_edgeSet_eq_toDigraph_arcSet {V : Type*} (G : SimpleGraph V) :
    symEdgeSet G.edgeSet = G.toDigraph.arcSet := by
  ext ⟨p, q⟩
  simp [Digraph.mem_arcSet_iff, SimpleGraph.toDigraph_adj]

/-- An ordered pair `(p, q)` belongs to `symEdgeSet G.edgeSet` if and only if `p` and `q` are
adjacent in `G`. -/
theorem symEdgeSet_edgeSet_mem_iff {V : Type*} (G : SimpleGraph V) (p q : V) :
    (p, q) ∈ symEdgeSet G.edgeSet ↔ G.Adj p q := by
  simp

/-! ### Double-arrow principle -/

/-- Two primes `p, q` cannot each divide one less than the other. -/
private theorem not_dvd_pred_and_dvd_pred {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    ¬ (q ∣ p - 1 ∧ p ∣ q - 1) := by
  rintro ⟨hqp, hpq⟩
  have hp1 : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  have hq1 : 0 < q - 1 := Nat.sub_pos_of_lt hq.one_lt
  have hle1 : q ≤ p - 1 := Nat.le_of_dvd hp1 hqp
  have hle2 : p ≤ q - 1 := Nat.le_of_dvd hq1 hpq
  omega

/-- Adjacency form of the double-arrow principle: two vertices of the prime spectrum of a group
are adjacent in the Gruenberg--Kegel (prime) graph if and only if both directed arcs between them
belong to the `N`-prime graph. -/
theorem primeGraph_adj_iff_nPrimeGraph_adj_both {X : Type*} [Group X]
    (p q : Monoid.primeSpectrum X) :
    (Monoid.primeGraph X).Adj p q ↔
      (Group.nPrimeGraph X).Adj q p ∧ (Group.nPrimeGraph X).Adj p q := by
  constructor
  · intro hpq
    exact ⟨Group.nPrimeGraph_adj_of_primeGraph_adj hpq.symm,
      Group.nPrimeGraph_adj_of_primeGraph_adj hpq⟩
  · rintro ⟨hqp, hpq⟩
    by_cases h1 : (q : ℕ) ∣ (p : ℕ) - 1
    · have h2 : ¬ ((p : ℕ) ∣ (q : ℕ) - 1) := by
        intro h2
        exact not_dvd_pred_and_dvd_pred p.2.2 q.2.2 ⟨h1, h2⟩
      exact Group.primeGraph_adj_of_nPrimeGraph_adj_of_not_dvd hpq h2
    · exact (Group.primeGraph_adj_of_nPrimeGraph_adj_of_not_dvd hqp h1).symm

/-- The double-arrow principle in edge-set and arc-set form: for any group `X` and primes
`p, q ∈ Monoid.primeSpectrum X`, the undirected edge `s(p, q)` belongs to the prime graph of `X`
if and only if both directed arcs `(q, p)` and `(p, q)` belong to the `N`-prime graph of `X`. -/
theorem double_arrow_principle {X : Type*} [Group X] (p q : Monoid.primeSpectrum X) :
    s(p, q) ∈ (Monoid.primeGraph X).edgeSet ↔
      (q, p) ∈ (Group.nPrimeGraph X).arcSet ∧ (p, q) ∈ (Group.nPrimeGraph X).arcSet := by
  simpa [SimpleGraph.mem_edgeSet, Digraph.mem_arcSet_iff] using
    primeGraph_adj_iff_nPrimeGraph_adj_both p q

/-- Distinct-primes form of the double-arrow principle: for distinct primes `p, q` in the prime
spectrum of any group `X`, `{p, q}` is an edge of the prime graph if and only if both `(q, p)`
and `(p, q)` are arcs of the `N`-prime graph. -/
theorem mem_edgeSet_primeGraph_iff_mem_arcSet_nPrimeGraph_of_ne {X : Type*} [Group X]
    {p q : Monoid.primeSpectrum X} (hne : (p : ℕ) ≠ (q : ℕ)) :
    s(p, q) ∈ (Monoid.primeGraph X).edgeSet ↔
      (q, p) ∈ (Group.nPrimeGraph X).arcSet ∧ (p, q) ∈ (Group.nPrimeGraph X).arcSet := by
  rw [SimpleGraph.mem_edgeSet, Digraph.mem_arcSet_iff, Digraph.mem_arcSet_iff]
  constructor
  · intro hpq
    exact ⟨Group.nPrimeGraph_adj_of_primeGraph_adj hpq.symm,
      Group.nPrimeGraph_adj_of_primeGraph_adj hpq⟩
  · rintro ⟨hqp, hpq⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hndvd : ¬ ((q : ℕ) ∣ (p : ℕ) - 1) := by
        intro hdvd
        have hle : (q : ℕ) ≤ (p : ℕ) - 1 := Nat.le_of_dvd (Nat.sub_pos_of_lt p.2.2.one_lt) hdvd
        omega
      exact (Group.primeGraph_adj_of_nPrimeGraph_adj_of_not_dvd hqp hndvd).symm
    · have hndvd : ¬ ((p : ℕ) ∣ (q : ℕ) - 1) := by
        intro hdvd
        have hle : (p : ℕ) ≤ (q : ℕ) - 1 := Nat.le_of_dvd (Nat.sub_pos_of_lt q.2.2.one_lt) hdvd
        omega
      exact Group.primeGraph_adj_of_nPrimeGraph_adj_of_not_dvd hpq hndvd

/-- The strict symmetric simple graph underlying the `N`-prime graph is the Gruenberg--Kegel
prime graph. -/
theorem nPrimeGraph_toSimpleGraphStrict_eq_primeGraph {X : Type*} [Group X] :
    (Group.nPrimeGraph X).toSimpleGraphStrict = Monoid.primeGraph X := by
  ext p q
  rw [primeGraph_adj_iff_nPrimeGraph_adj_both]
  change (p ≠ q ∧ (Group.nPrimeGraph X).Adj p q ∧ (Group.nPrimeGraph X).Adj q p) ↔
    (Group.nPrimeGraph X).Adj q p ∧ (Group.nPrimeGraph X).Adj p q
  constructor
  · rintro ⟨_, hpq, hqp⟩
    exact ⟨hqp, hpq⟩
  · rintro ⟨hqp, hpq⟩
    exact ⟨(Group.nPrimeGraph_isLoopless X).ne_of_adj hpq, hpq, hqp⟩

/-- The symmetric edge set of the prime graph equals the intersection of the arc set of the
`N`-prime graph with its reverse. -/
theorem symEdgeSet_primeGraph_eq_arcSet_inter_reverse {X : Type*} [Group X] :
    symEdgeSet (Monoid.primeGraph X).edgeSet =
      (Group.nPrimeGraph X).arcSet ∩ (Group.nPrimeGraph X).reverse.arcSet := by
  ext ⟨p, q⟩
  simp only [mem_symEdgeSet_pair_iff, double_arrow_principle, Set.mem_inter_iff,
    Digraph.mem_arcSet_iff, Digraph.reverse_adj, and_comm]

/-! ### Normalizer witness in the dicyclic group of order twelve -/

/-- The element `a 2` in `QuaternionGroup 3` has order `3`. -/
private theorem orderOf_a_two_quaternionGroup_three :
    orderOf (QuaternionGroup.a 2 : QuaternionGroup 3) = 3 := by
  rw [QuaternionGroup.orderOf_a]
  decide

/-- The element `a 3` in `QuaternionGroup 3` has order `2`. -/
private theorem orderOf_a_three_quaternionGroup_three :
    orderOf (QuaternionGroup.a 3 : QuaternionGroup 3) = 2 := by
  rw [QuaternionGroup.orderOf_a]
  decide

/-- The prime `2` belongs to the prime spectrum of `QuaternionGroup 3`. -/
theorem two_mem_primeSpectrum_quaternionGroup_three :
    2 ∈ Monoid.primeSpectrum (QuaternionGroup 3) := by
  rw [Monoid.mem_primeSpectrum_iff, Monoid.mem_orderSpectrum_iff_pos_and_exists]
  exact ⟨⟨by decide, QuaternionGroup.a 3, orderOf_a_three_quaternionGroup_three⟩, Nat.prime_two⟩

/-- The prime `3` belongs to the prime spectrum of `QuaternionGroup 3`. -/
theorem three_mem_primeSpectrum_quaternionGroup_three :
    3 ∈ Monoid.primeSpectrum (QuaternionGroup 3) := by
  rw [Monoid.mem_primeSpectrum_iff, Monoid.mem_orderSpectrum_iff_pos_and_exists]
  exact ⟨⟨by decide, QuaternionGroup.a 2, orderOf_a_two_quaternionGroup_three⟩, Nat.prime_three⟩

/-- Conjugation by `xa 0` in `QuaternionGroup 3` sends `a 2` to `(a 2) ^ 2`. -/
private theorem xa_zero_conj_a_two_quaternionGroup_three :
    (QuaternionGroup.xa 0 : QuaternionGroup 3)⁻¹ * QuaternionGroup.a 2 *
      QuaternionGroup.xa 0 = (QuaternionGroup.a 2) ^ 2 := by
  have hinv : (QuaternionGroup.xa 0 : QuaternionGroup 3)⁻¹ = QuaternionGroup.xa 3 := by
    apply inv_eq_of_mul_eq_one_left
    simp only [QuaternionGroup.xa_mul_xa, Nat.cast_ofNat, add_zero, sub_self,
      QuaternionGroup.a_zero]
  rw [hinv, sq]
  simp only [QuaternionGroup.xa_mul_a, QuaternionGroup.xa_mul_xa, QuaternionGroup.a_mul_a]
  decide

/-- The element `xa 0` normalizes the cyclic subgroup generated by `a 2` in `QuaternionGroup 3`. -/
private theorem xa_zero_mem_normalizer_zpowers_a_two :
    (QuaternionGroup.xa 0 : QuaternionGroup 3) ∈
      Subgroup.normalizer (Subgroup.zpowers (QuaternionGroup.a 2 : QuaternionGroup 3) :
        Set (QuaternionGroup 3)) := by
  have hconj :
      (QuaternionGroup.xa 0 : QuaternionGroup 3) * QuaternionGroup.a 2 *
        (QuaternionGroup.xa 0 : QuaternionGroup 3)⁻¹ = (QuaternionGroup.a 2) ^ 2 := by
    have hinv : (QuaternionGroup.xa 0 : QuaternionGroup 3)⁻¹ = QuaternionGroup.xa 3 := by
      apply inv_eq_of_mul_eq_one_left
      simp only [QuaternionGroup.xa_mul_xa, Nat.cast_ofNat, add_zero, sub_self,
        QuaternionGroup.a_zero]
    rw [hinv, sq]
    simp only [QuaternionGroup.xa_mul_a, QuaternionGroup.xa_mul_xa, QuaternionGroup.a_mul_a]
    decide
  rw [Subgroup.mem_normalizer_iff]
  intro g
  simp only [Subgroup.mem_zpowers_iff]
  constructor
  · rintro ⟨k, rfl⟩
    refine ⟨2 * k, ?_⟩
    calc
      (QuaternionGroup.a 2 : QuaternionGroup 3) ^ (2 * k)
          = ((QuaternionGroup.a 2 : QuaternionGroup 3) ^ (2 : ℤ)) ^ k := by
            rw [zpow_mul]
      _ = ((QuaternionGroup.xa 0 : QuaternionGroup 3) * QuaternionGroup.a 2 *
            (QuaternionGroup.xa 0 : QuaternionGroup 3)⁻¹) ^ k := by
            rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast, hconj]
      _ = QuaternionGroup.xa 0 * (QuaternionGroup.a 2) ^ k * (QuaternionGroup.xa 0)⁻¹ := by
            rw [conj_zpow]
  · rintro ⟨k, hk⟩
    have hinv_conj :
        (QuaternionGroup.xa 0 : QuaternionGroup 3)⁻¹ * QuaternionGroup.a 2 *
          QuaternionGroup.xa 0 = (QuaternionGroup.a 2) ^ 2 :=
      xa_zero_conj_a_two_quaternionGroup_three
    refine ⟨2 * k, ?_⟩
    have hg : g = (QuaternionGroup.xa 0)⁻¹ * (QuaternionGroup.a 2) ^ k * QuaternionGroup.xa 0 := by
      calc
        g = (QuaternionGroup.xa 0)⁻¹ *
              (QuaternionGroup.xa 0 * g * (QuaternionGroup.xa 0)⁻¹) *
              QuaternionGroup.xa 0 := by group
        _ = (QuaternionGroup.xa 0)⁻¹ * (QuaternionGroup.a 2) ^ k * QuaternionGroup.xa 0 := by
              rw [← hk]
    rw [hg]
    calc
      (QuaternionGroup.a 2 : QuaternionGroup 3) ^ (2 * k)
          = ((QuaternionGroup.a 2 : QuaternionGroup 3) ^ (2 : ℤ)) ^ k := by
            rw [zpow_mul]
      _ = ((QuaternionGroup.xa 0 : QuaternionGroup 3)⁻¹ * QuaternionGroup.a 2 *
            ((QuaternionGroup.xa 0 : QuaternionGroup 3)⁻¹)⁻¹) ^ k := by
            rw [inv_inv, show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast, hinv_conj]
      _ = (QuaternionGroup.xa 0)⁻¹ * (QuaternionGroup.a 2) ^ k * QuaternionGroup.xa 0 := by
            rw [conj_zpow, inv_inv]

/-- Every element of order `2` in `QuaternionGroup 3` equals `a 3`. -/
private theorem eq_a_three_of_orderOf_eq_two {y : QuaternionGroup 3} (hy : orderOf y = 2) :
    y = QuaternionGroup.a 3 := by
  cases y with
  | xa i =>
    have h4 : orderOf (QuaternionGroup.xa i : QuaternionGroup 3) = 4 :=
      QuaternionGroup.orderOf_xa i
    omega
  | a i =>
    rw [QuaternionGroup.orderOf_a] at hy
    have hi : i = 3 := by
      revert hy
      decide +revert
    rw [hi]

/-- The arc `2 → 3` occurs in the `N`-prime graph of `QuaternionGroup 3`. -/
theorem nPrimeGraph_quaternionGroup_three_adj_two_three :
    (Group.nPrimeGraph (QuaternionGroup 3)).Adj
      ⟨2, two_mem_primeSpectrum_quaternionGroup_three⟩
      ⟨3, three_mem_primeSpectrum_quaternionGroup_three⟩ := by
  refine Group.nPrimeGraph_adj_of_commute (by decide)
    orderOf_a_two_quaternionGroup_three
    orderOf_a_three_quaternionGroup_three ?_
  change QuaternionGroup.a 2 * QuaternionGroup.a 3 = QuaternionGroup.a 3 * QuaternionGroup.a 2
  simp only [QuaternionGroup.a_mul_a]
  rw [add_comm]

/-- Concrete finite group witness in `QuaternionGroup 3` (the dicyclic group of order `12`):
there exist an element `a` of order `3` and an element `x` normalizing `⟨a⟩` such that
`x⁻¹ * a * x = a ^ 2`, and the arc `2 → 3` belongs to the `N`-prime graph, yet every element `y`
of order `2` commutes with `a` (centralizing `⟨a⟩`) and fails to induce `a ↦ a ^ 2`. -/
theorem remark_three_two_witness :
    ∃ a x : QuaternionGroup 3,
      orderOf a = 3 ∧
      x⁻¹ * a * x = a ^ 2 ∧
      x ∈ Subgroup.normalizer (Subgroup.zpowers a : Set (QuaternionGroup 3)) ∧
      (Group.nPrimeGraph (QuaternionGroup 3)).Adj
        ⟨2, two_mem_primeSpectrum_quaternionGroup_three⟩
        ⟨3, three_mem_primeSpectrum_quaternionGroup_three⟩ ∧
      ∀ y : QuaternionGroup 3, orderOf y = 2 →
        Commute y a ∧
        y ∈ Subgroup.centralizer (Subgroup.zpowers a : Set (QuaternionGroup 3)) ∧
        y⁻¹ * a * y ≠ a ^ 2 := by
  refine ⟨QuaternionGroup.a 2, QuaternionGroup.xa 0,
    orderOf_a_two_quaternionGroup_three,
    xa_zero_conj_a_two_quaternionGroup_three,
    xa_zero_mem_normalizer_zpowers_a_two,
    nPrimeGraph_quaternionGroup_three_adj_two_three, ?_⟩
  intro y hy
  rcases eq_a_three_of_orderOf_eq_two hy with rfl
  have hcomm : Commute (QuaternionGroup.a 3 : QuaternionGroup 3) (QuaternionGroup.a 2) := by
    change QuaternionGroup.a 3 * QuaternionGroup.a 2 = QuaternionGroup.a 2 * QuaternionGroup.a 3
    simp only [QuaternionGroup.a_mul_a]
    rw [add_comm]
  refine ⟨hcomm, ?_, ?_⟩
  · rw [Subgroup.mem_centralizer_iff]
    intro g hg
    rcases Subgroup.mem_zpowers_iff.mp hg with ⟨k, rfl⟩
    exact (hcomm.zpow_right k).symm
  · have hconj :
        (QuaternionGroup.a 3 : QuaternionGroup 3)⁻¹ * QuaternionGroup.a 2 *
          QuaternionGroup.a 3 = QuaternionGroup.a 2 := by
      rw [mul_assoc, ← hcomm.eq, inv_mul_cancel_left]
    rw [hconj, sq]
    simp only [QuaternionGroup.a_mul_a, ne_eq, QuaternionGroup.a.injEq]
    decide

end Papers.arxiv_2607_29105

end
