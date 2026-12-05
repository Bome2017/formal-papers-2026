module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayman Badawi, "On the $m$-graph of a finite
   Abelian Group", arXiv:2601.10830, https://arxiv.org/abs/2601.10830. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Factorization.Defs
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Papers.arxiv_2601_10830.Basic

import Mathlib.Data.Nat.Factorization.Basic

/-!
# Cyclic $m$-Graphs: Vertex Degrees, Tree Structure, and Connected Isomorphisms

Formalization of Section 3 (first half: `\label{T2}`, and the $n = 72$ enumeration) of Ayman Badawi,
*On the $m$-graph of a finite Abelian Group* (`arXiv:2601.10830`).

## Main declarations

* `AddGroup.instDecidableRelMGraphAdj`, `Group.instDecidableRelMGraphAdj`,
  `AddCommGroup.instDecidableRelProdMGraphAdj`: decidable adjacency instances for $m$-graphs and
  product $m$-graphs.
* `ZMod.degree_mGraph_zero`, `ZMod.degree_mGraph_of_not_dvd`, `ZMod.degree_mGraph_of_dvd`,
  `AddGroup.degree_mGraph_zero_of_isAddCyclic`, `AddGroup.degree_mGraph_of_not_exists_nsmul`,
  `AddGroup.degree_mGraph_of_exists_nsmul`: vertex degrees in connected cyclic $m$-graphs.
* `ZMod.not_isAddCyclic_zmod_two_prod_zmod_four`,
  `ZMod.degree_mGraph_zmod_two_prod_zmod_four_zero`,
  `ZMod.degree_mGraph_zmod_two_prod_zmod_four_zero_two`: non-cyclic degree witness on
  $\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/4\mathbb{Z}$.
* `ZMod.pow_nsmul_eq_zero_iff_gcd_pow_nsmul_eq_zero`,
  `ZMod.pow_mul_eq_zero_iff_gcd_pow_mul_eq_zero`, `ZMod.dvd_gcd_pow_iff_dvd_pow`: power
  nilpotency equivalence between $m$ and $k = \gcd(m, n)$ in $\mathbb{Z}/n\mathbb{Z}$.
* `AddGroup.isTree_mGraph_of_connected`, `AddGroup.chromaticNumber_mGraph_eq_two_of_connected`,
  `AddGroup.isTree_mGraph_and_gcd_of_connected`,
  `AddGroup.chromaticNumber_mGraph_and_gcd_of_connected`,
  `ZMod.card_edgeFinset_mGraph_eq`: every connected $m$-graph of a finite abelian group is a tree
  with chromatic number `2`.
* `ZMod.card_degree_eq_succ_gcd`, `ZMod.card_ne_zero_degree_eq_one`,
  `ZMod.card_degree_eq_one_of_gcd_eq_two`, `AddGroup.card_degree_eq_succ_gcd_of_isAddCyclic`,
  `AddGroup.card_ne_zero_degree_eq_one_of_isAddCyclic`,
  `AddGroup.card_degree_eq_one_of_gcd_eq_two_of_isAddCyclic`: exact vertex counts by degree.
* `ZMod.exists_equiv_nsmul_gcd_comm`, `AddGroup.mGraph_iso_gcd_of_isAddCyclic`,
  `ZMod.tciso_paper_formula_ill_defined`: directed orbit conjugacy and graph isomorphism
  `m-G(H) ≃g gcd(m, |H|)-G(H)` for connected cyclic $m$-graphs.
* `AddGroup.connectedGcdDivisors`, `AddGroup.card_connectedGcdDivisors`,
  `AddGroup.ncard_image_mGraph_connectedGcdDivisors`, `AddGroup.connectedGcdDivisors_72`,
  `AddGroup.card_connectedGcdDivisors_72`: enumeration of connected `k-G(ZMod n)` graphs
  (`\label{rng}` and the $n = 72$ example).

## Source correspondence

* `Badawi_m_graph_finite_abelian_group.tex`:
  * `\label{T2}`: `ZMod.degree_mGraph_zero`, `ZMod.degree_mGraph_of_not_dvd`,
    `ZMod.degree_mGraph_of_dvd`, `AddGroup.degree_mGraph_zero_of_isAddCyclic`,
    `AddGroup.degree_mGraph_of_not_exists_nsmul`, `AddGroup.degree_mGraph_of_exists_nsmul`.
  * `\label{E3}`: `ZMod.not_isAddCyclic_zmod_two_prod_zmod_four`,
    `ZMod.degree_mGraph_zmod_two_prod_zmod_four_zero`,
    `ZMod.degree_mGraph_zmod_two_prod_zmod_four_zero_two`.
  * `\label{L2}`: `ZMod.pow_nsmul_eq_zero_iff_gcd_pow_nsmul_eq_zero`,
    `ZMod.pow_mul_eq_zero_iff_gcd_pow_mul_eq_zero`, `ZMod.dvd_gcd_pow_iff_dvd_pow`.
  * `\label{T3}`: `AddGroup.isTree_mGraph_of_connected`,
    `AddGroup.chromaticNumber_mGraph_eq_two_of_connected`,
    `AddGroup.isTree_mGraph_and_gcd_of_connected`,
    `AddGroup.chromaticNumber_mGraph_and_gcd_of_connected`,
    `ZMod.card_edgeFinset_mGraph_eq`.
  * `\label{C2}`: `ZMod.degree_mGraph_of_not_dvd`, `ZMod.degree_mGraph_of_dvd`,
    `AddGroup.degree_mGraph_of_not_exists_nsmul`, `AddGroup.degree_mGraph_of_exists_nsmul`,
    `ZMod.card_degree_eq_succ_gcd`, `ZMod.card_ne_zero_degree_eq_one`,
    `ZMod.card_degree_eq_one_of_gcd_eq_two`, `AddGroup.card_degree_eq_succ_gcd_of_isAddCyclic`,
    `AddGroup.card_ne_zero_degree_eq_one_of_isAddCyclic`,
    `AddGroup.card_degree_eq_one_of_gcd_eq_two_of_isAddCyclic`.
  * `\label{Tciso}`: `ZMod.exists_equiv_nsmul_gcd_comm`, `AddGroup.mGraph_iso_gcd_of_isAddCyclic`.
  * `\label{rng}` and $n = 72$ count: `AddGroup.connectedGcdDivisors`,
    `AddGroup.card_connectedGcdDivisors`, `AddGroup.ncard_image_mGraph_connectedGcdDivisors`,
    `AddGroup.connectedGcdDivisors_72`, `AddGroup.card_connectedGcdDivisors_72`.

## Formalization notes

* Example `\label{E3}` states $\deg(0, 2) = 4$ in $2\text{-}G(\mathbb{Z}/2\mathbb{Z} \times
  \mathbb{Z}/4\mathbb{Z})$; the true degree is $5$
  (`ZMod.degree_mGraph_zmod_two_prod_zmod_four_zero_two`), because $(0, 2)$ is adjacent to $(0, 0)$
  as well as to the four solutions of $2X = (0, 2)$.
* In the proof of Theorem `\label{Tciso}`, the assignment $f(k^i a) = m^i a$ for $k \nmid a$
  is not well-defined in general (`ZMod.tciso_paper_formula_ill_defined` for
  $n = 54, m = 12, k = 6$). The theorem statement holds via the directed orbit conjugacy
  `ZMod.exists_equiv_nsmul_gcd_comm`.
-/

@[expose] public section

namespace Papers.arxiv_2601_10830

namespace AddGroup

/-- Decidability of adjacency in `AddGroup.mGraph` when equality on `H` is decidable. -/
instance instDecidableRelMGraphAdj {H : Type*} [AddGroup H] [DecidableEq H] (m : ℕ) :
    DecidableRel (mGraph H m).Adj :=
  fun u v ↦ decidable_of_iff (u ≠ v ∧ (m • u = v ∨ m • v = u)) (mGraph_adj m).symm

end AddGroup

namespace Group

/-- Decidability of adjacency in `Group.mGraph` when equality on `G` is decidable. -/
instance instDecidableRelMGraphAdj {G : Type*} [Group G] [DecidableEq G] (m : ℕ) :
    DecidableRel (mGraph G m).Adj :=
  fun u v ↦ decidable_of_iff (u ≠ v ∧ (u ^ m = v ∨ v ^ m = u)) (mGraph_adj m).symm

end Group

namespace AddCommGroup

/-- Decidability of adjacency in `AddCommGroup.prodMGraph`. -/
instance instDecidableRelProdMGraphAdj {r : ℕ} (n d : Fin r → ℕ) :
    DecidableRel (prodMGraph n d).Adj :=
  fun u v ↦ decidable_of_iff
    (u ≠ v ∧ ((∀ j, d j • u j = v j) ∨ (∀ j, d j • v j = u j)))
    (prodMGraph_adj n d).symm

end AddCommGroup

namespace ZMod

/-- When `k ∣ n`, `a : ZMod n` lies in `k • ZMod n` if and only if `k ∣ a.val`. -/
theorem exists_nsmul_eq_iff_dvd_val_of_dvd {k n : ℕ} (hk : k ∣ n) (a : ZMod n) :
    (∃ x : ZMod n, k • x = a) ↔ k ∣ a.val := by
  have hmul : (∃ x : ZMod n, k • x = a) ↔ ∃ x : ZMod n, (k : ZMod n) * x = a := by
    simp [nsmul_eq_mul]
  rw [hmul, exists_mul_eq_iff, Nat.gcd_eq_left hk]

private lemma exists_nsmul_eq_congr {H H' : Type*} [AddCommGroup H] [AddCommGroup H']
    (e : H ≃+ H') (k : ℕ) (a : H) :
    (∃ x : H, k • x = a) ↔ ∃ y : H', k • y = e a := by
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨e x, by rw [map_nsmul]⟩
  · rintro ⟨y, hy⟩
    refine ⟨e.symm y, e.injective ?_⟩
    rw [map_nsmul, e.apply_symm_apply, hy]

/-! ### Vertex degrees in connected cyclic $m$-graphs -/

private lemma nsmul_sq_ne_self_of_forall_prime_dvd {n m : ℕ}
    (hm : ∀ p : ℕ, p.Prime → p ∣ n → p ∣ m) {a : ZMod n} (ha : a ≠ 0) :
    m • (m • a) ≠ a := by
  rw [← mul_smul, ← sq]
  exact nsmul_ne_self_of_forall_prime_dvd
    (fun p hp hpn ↦ (hm p hp hpn).trans (dvd_pow_self m two_ne_zero)) ha

private lemma connected_mGraph_zmod_of_forall_prime_dvd {m n : ℕ} [NeZero n]
    (hprime : ∀ p : ℕ, p.Prime → p ∣ n → p ∣ m) :
    (AddGroup.mGraph (ZMod n) m).Connected :=
  (AddGroup.connected_mGraph_iff_forall_prime_dvd (ZMod n) m).mpr
    (by simpa [Nat.card_zmod] using hprime)

private lemma prime_dvd_of_connected_mGraph_zmod {m n : ℕ} [NeZero n]
    (hconn : (AddGroup.mGraph (ZMod n) m).Connected) :
    ∀ p : ℕ, p.Prime → p ∣ n → p ∣ m := by
  have hprime := (AddGroup.connected_mGraph_iff_forall_prime_dvd (ZMod n) m).mp hconn
  rwa [Nat.card_zmod] at hprime

/-- For every nonzero modulus `n` and `m : ℕ`, `deg(0) = Nat.gcd m n - 1` in `m-G(ZMod n)`. -/
theorem degree_mGraph_zero {m n : ℕ} [NeZero n] :
    (AddGroup.mGraph (ZMod n) m).degree 0 = Nat.gcd m n - 1 := by
  let S : Finset (ZMod n) := Finset.univ.filter fun v ↦ (m : ZMod n) * v = 0
  have hS : S.card = Nat.gcd m n := by
    have hcard := natCard_mul_eq (m := m) (NeZero.pos n) (a := (0 : ZMod n)) (by simp)
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hcard
    exact hcard
  have h0 : (0 : ZMod n) ∈ S := by simp [S]
  have hN : (AddGroup.mGraph (ZMod n) m).neighborFinset 0 = S.erase 0 := by
    ext v
    simp only [SimpleGraph.mem_neighborFinset, AddGroup.mGraph_zero_adj, nsmul_eq_mul,
      Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, S]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hN, Finset.card_erase_of_mem h0, hS]

/-- When `m-G(ZMod n)` (`[NeZero n]`) is connected and `Nat.gcd m n ∤ a.val`, `a` has degree `1`
in `m-G(ZMod n)`. -/
theorem degree_mGraph_of_not_dvd {m n : ℕ} [NeZero n]
    (hconn : (AddGroup.mGraph (ZMod n) m).Connected) {a : ZMod n}
    (hndvd : ¬ Nat.gcd m n ∣ a.val) :
    (AddGroup.mGraph (ZMod n) m).degree a = 1 := by
  have ha0 : a ≠ 0 := fun h ↦ hndvd (by subst h; simp)
  have hprime := prime_dvd_of_connected_mGraph_zmod hconn
  have hfix := nsmul_ne_self_of_forall_prime_dvd hprime ha0
  have hno : ∀ x : ZMod n, (m : ZMod n) * x ≠ a := fun x hx ↦
    hndvd ((exists_mul_eq_iff m n a).mp ⟨x, hx⟩)
  have hN : (AddGroup.mGraph (ZMod n) m).neighborFinset a = {m • a} := by
    ext v
    simp only [SimpleGraph.mem_neighborFinset, AddGroup.mGraph_adj, Finset.mem_singleton]
    constructor
    · rintro ⟨_, rfl | hv⟩
      · rfl
      · rw [nsmul_eq_mul] at hv
        exact absurd hv (hno v)
    · rintro rfl
      exact ⟨hfix.symm, Or.inl rfl⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hN, Finset.card_singleton]

/-- When `m-G(ZMod n)` (`[NeZero n]`) is connected, `a ≠ 0`, and `Nat.gcd m n ∣ a.val`, `a` has
degree `Nat.gcd m n + 1` in `m-G(ZMod n)`. -/
theorem degree_mGraph_of_dvd {m n : ℕ} [NeZero n]
    (hconn : (AddGroup.mGraph (ZMod n) m).Connected) {a : ZMod n} (ha : a ≠ 0)
    (hdvd : Nat.gcd m n ∣ a.val) :
    (AddGroup.mGraph (ZMod n) m).degree a = Nat.gcd m n + 1 := by
  have hprime := prime_dvd_of_connected_mGraph_zmod hconn
  have hfix := nsmul_ne_self_of_forall_prime_dvd hprime ha
  have hsq := nsmul_sq_ne_self_of_forall_prime_dvd hprime ha
  let S : Finset (ZMod n) := Finset.univ.filter fun x ↦ (m : ZMod n) * x = a
  have hS : S.card = Nat.gcd m n := by
    have hcard := natCard_mul_eq (NeZero.pos n) hdvd
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hcard
    exact hcard
  have hnot_mem : m • a ∉ S := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, S]
    intro h
    rw [← nsmul_eq_mul] at h
    exact hsq h
  have hN : (AddGroup.mGraph (ZMod n) m).neighborFinset a = insert (m • a) S := by
    ext v
    simp only [SimpleGraph.mem_neighborFinset, AddGroup.mGraph_adj, Finset.mem_insert,
      Finset.mem_filter, Finset.mem_univ, true_and, S]
    constructor
    · rintro ⟨_, rfl | hv⟩
      · exact Or.inl rfl
      · rw [nsmul_eq_mul] at hv
        exact Or.inr hv
    · rintro (rfl | hv)
      · exact ⟨hfix.symm, Or.inl rfl⟩
      · refine ⟨fun h ↦ ?_, Or.inr (by rwa [nsmul_eq_mul])⟩
        subst h
        rw [← nsmul_eq_mul] at hv
        exact hfix hv
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hN, Finset.card_insert_of_notMem hnot_mem, hS]

end ZMod

namespace AddGroup

private noncomputable def cyclicZModAddEquiv (H : Type*) [AddCommGroup H] [Fintype H]
    [IsAddCyclic H] : ZMod (Fintype.card H) ≃+ H :=
  (_root_.ZMod.ringEquivCongr (Nat.card_eq_fintype_card (α := H))).toAddEquiv.symm.trans
    (zmodAddCyclicAddEquiv inferInstance)

private lemma degree_mGraph_cyclic_eq {H : Type*} [AddCommGroup H] [Fintype H] [DecidableEq H]
    [IsAddCyclic H] (hcard : 1 < Fintype.card H) (m : ℕ) (a : H) :
    have : NeZero (Fintype.card H) := ⟨(zero_lt_one.trans hcard).ne'⟩
    (mGraph H m).degree a =
      (mGraph (ZMod (Fintype.card H)) m).degree ((cyclicZModAddEquiv H).symm a) := by
  have : NeZero (Fintype.card H) := ⟨(zero_lt_one.trans hcard).ne'⟩
  have h := (AddEquiv.mGraphIso (cyclicZModAddEquiv H) m).symm.degree_eq a
  rw [AddEquiv.mGraphIso_symm_apply] at h
  exact h.symm

private lemma connected_mGraph_cyclic_zmod {H : Type*} [AddCommGroup H] [Fintype H]
    [IsAddCyclic H] {m : ℕ} (hconn : (mGraph H m).Connected) :
    (mGraph (ZMod (Fintype.card H)) m).Connected :=
  (AddEquiv.mGraphIso (cyclicZModAddEquiv H) m).connected_iff.mpr hconn

private lemma exists_nsmul_iff_dvd_val_cyclic {H : Type*} [AddCommGroup H] [Fintype H]
    [IsAddCyclic H] (hcard : 1 < Fintype.card H) {k : ℕ} (hk : k ∣ Fintype.card H) (a : H) :
    (∃ x : H, k • x = a) ↔ k ∣ ((cyclicZModAddEquiv H).symm a).val := by
  have : NeZero (Fintype.card H) := ⟨(zero_lt_one.trans hcard).ne'⟩
  rw [ZMod.exists_nsmul_eq_congr (cyclicZModAddEquiv H).symm k a,
    ZMod.exists_nsmul_eq_iff_dvd_val_of_dvd hk]

/-- For a finite cyclic additive group `H` with `1 < Fintype.card H` and any `m : ℕ`,
`deg(0) = Nat.gcd m (Fintype.card H) - 1` in `m-G(H)`. -/
theorem degree_mGraph_zero_of_isAddCyclic {H : Type*} [AddCommGroup H] [Fintype H] [DecidableEq H]
    [IsAddCyclic H] {m : ℕ} (hcard : 1 < Fintype.card H) :
    (mGraph H m).degree 0 = Nat.gcd m (Fintype.card H) - 1 := by
  have : NeZero (Fintype.card H) := ⟨(zero_lt_one.trans hcard).ne'⟩
  rw [degree_mGraph_cyclic_eq hcard m 0, map_zero]
  exact ZMod.degree_mGraph_zero

/-- For a finite cyclic additive group `H` with `1 < Fintype.card H`, if `m-G(H)` is connected
and `a : H` is not a `Nat.gcd m (Fintype.card H)`-multiple, then `(mGraph H m).degree a = 1`. -/
theorem degree_mGraph_of_not_exists_nsmul {H : Type*} [AddCommGroup H] [Fintype H] [DecidableEq H]
    [IsAddCyclic H] {m : ℕ} (hcard : 1 < Fintype.card H)
    (hconn : (mGraph H m).Connected) {a : H}
    (hnot : ¬ ∃ x : H, Nat.gcd m (Fintype.card H) • x = a) :
    (mGraph H m).degree a = 1 := by
  have : NeZero (Fintype.card H) := ⟨(zero_lt_one.trans hcard).ne'⟩
  rw [degree_mGraph_cyclic_eq hcard m a]
  exact ZMod.degree_mGraph_of_not_dvd (connected_mGraph_cyclic_zmod hconn)
    ((exists_nsmul_iff_dvd_val_cyclic hcard
      (Nat.gcd_dvd_right m (Fintype.card H)) a).not.mp hnot)

/-- For a finite cyclic additive group `H` with `1 < Fintype.card H`, if `m-G(H)` is connected,
`a ≠ 0`, and `a` is a `Nat.gcd m (Fintype.card H)`-multiple, then
`(mGraph H m).degree a = Nat.gcd m (Fintype.card H) + 1`. -/
theorem degree_mGraph_of_exists_nsmul {H : Type*} [AddCommGroup H] [Fintype H] [DecidableEq H]
    [IsAddCyclic H] {m : ℕ} (hcard : 1 < Fintype.card H)
    (hconn : (mGraph H m).Connected) {a : H} (ha : a ≠ 0)
    (hex : ∃ x : H, Nat.gcd m (Fintype.card H) • x = a) :
    (mGraph H m).degree a = Nat.gcd m (Fintype.card H) + 1 := by
  have : NeZero (Fintype.card H) := ⟨(zero_lt_one.trans hcard).ne'⟩
  rw [degree_mGraph_cyclic_eq hcard m a]
  exact ZMod.degree_mGraph_of_dvd (connected_mGraph_cyclic_zmod hconn)
    (by simpa using ha) ((exists_nsmul_iff_dvd_val_cyclic hcard
      (Nat.gcd_dvd_right m (Fintype.card H)) a).mp hex)

end AddGroup

/-! ### Non-cyclic degree witness on `ZMod 2 × ZMod 4` -/

namespace ZMod

open _root_.ZMod

/-- `ZMod 2 × ZMod 4` is a finite additive abelian group of order `8` that is not cyclic. -/
theorem not_isAddCyclic_zmod_two_prod_zmod_four :
    Nat.card (ZMod 2 × ZMod 4) = 8 ∧ ¬ IsAddCyclic (ZMod 2 × ZMod 4) := by
  refine ⟨by rw [Nat.card_prod, Nat.card_zmod, Nat.card_zmod], fun hcyc ↦ ?_⟩
  have hexp := hcyc.exponent_eq_card
  have hle : AddMonoid.exponent (ZMod 2 × ZMod 4) ≤ 4 := by
    refine Nat.le_of_dvd (by decide) (AddMonoid.exponent_dvd_iff_forall_nsmul_eq_zero.mpr ?_)
    rintro ⟨x, y⟩
    fin_cases x <;> fin_cases y <;> decide
  rw [hexp, Nat.card_prod, Nat.card_zmod, Nat.card_zmod] at hle
  omega

/-- In `2-G(ZMod 2 × ZMod 4)`, `deg((0, 0)) = 3 ≠ Nat.gcd 2 8 - 1`. -/
theorem degree_mGraph_zmod_two_prod_zmod_four_zero :
    (AddGroup.mGraph (ZMod 2 × ZMod 4) 2).degree (0, 0) = 3 ∧
      (AddGroup.mGraph (ZMod 2 × ZMod 4) 2).degree (0, 0) ≠ Nat.gcd 2 8 - 1 := by
  have hdeg : (AddGroup.mGraph (ZMod 2 × ZMod 4) 2).degree (0, 0) = 3 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    decide
  exact ⟨hdeg, by rw [hdeg]; decide⟩

/-- In `2-G(ZMod 2 × ZMod 4)`, `deg((0, 2)) = 5`, so `deg((0, 2)) ≠ 4` and
`deg((0, 2)) ≠ Nat.gcd 2 8 + 1`. -/
theorem degree_mGraph_zmod_two_prod_zmod_four_zero_two :
    (AddGroup.mGraph (ZMod 2 × ZMod 4) 2).degree (0, 2) = 5 ∧
      (AddGroup.mGraph (ZMod 2 × ZMod 4) 2).degree (0, 2) ≠ 4 ∧
      (AddGroup.mGraph (ZMod 2 × ZMod 4) 2).degree (0, 2) ≠ Nat.gcd 2 8 + 1 := by
  have hdeg : (AddGroup.mGraph (ZMod 2 × ZMod 4) 2).degree (0, 2) = 5 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    decide
  exact ⟨hdeg, by rw [hdeg]; decide, by rw [hdeg]; decide⟩

/-! ### Power nilpotency equivalence -/

/-- For `1 ≤ i` and `a : ZMod n`, `((Nat.gcd m n) ^ i) • a = 0 ↔ (m ^ i) • a = 0`. -/
theorem pow_nsmul_eq_zero_iff_gcd_pow_nsmul_eq_zero {m n i : ℕ} (hi : 1 ≤ i) (a : ZMod n) :
    ((Nat.gcd m n) ^ i) • a = 0 ↔ (m ^ i) • a = 0 := by
  rcases eq_or_ne (Nat.gcd m n) 0 with hk0 | hk_ne
  · obtain ⟨rfl, rfl⟩ := Nat.gcd_eq_zero_iff.mp hk0
    simp
  · set k := Nat.gcd m n
    set d := n / k
    set q := m / k
    have hkd : k * d = n := Nat.mul_div_cancel' (Nat.gcd_dvd_right m n)
    have hkq : k * q = m := Nat.mul_div_cancel' (Nat.gcd_dvd_left m n)
    have hcop : Nat.Coprime d q := (Nat.coprime_div_gcd_div_gcd (Nat.pos_of_ne_zero hk_ne)).symm
    have hcop_pow : Nat.Coprime d (q ^ i) := hcop.pow_right i
    constructor
    · intro hka
      rw [← hkq, mul_pow, mul_comm (k ^ i) (q ^ i), mul_smul, hka, smul_zero]
    · intro hma
      rcases eq_or_ne n 0 with rfl | hn0
      · have hd0 : d = 0 := by simp [d]
        rw [hd0, Nat.coprime_zero_left] at hcop_pow
        have hmi : m ^ i = k ^ i := by
          rw [← hkq, mul_pow, hcop_pow, mul_one]
        rwa [← hmi]
      · have : NeZero n := ⟨hn0⟩
        rw [nsmul_eq_mul, Nat.cast_pow] at hma ⊢
        rw [← natCast_zmod_val a, ← Nat.cast_pow, ← Nat.cast_mul, natCast_eq_zero_iff] at hma ⊢
        have hk_pos : 0 < k := Nat.pos_of_ne_zero hk_ne
        have hpi : k ^ i = k * k ^ (i - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel hi]
        have hma' : k * d ∣ k * (q ^ i * (k ^ (i - 1) * a.val)) := by
          rw [hkd]
          have h1 : n ∣ (k * q) ^ i * a.val := by rwa [hkq]
          rw [mul_pow, hpi] at h1
          convert h1 using 1
          ring
        have hd_dvd : d ∣ q ^ i * (k ^ (i - 1) * a.val) :=
          (Nat.mul_dvd_mul_iff_left hk_pos).mp hma'
        have hd_dvd' : d ∣ k ^ (i - 1) * a.val := hcop_pow.dvd_of_dvd_mul_left hd_dvd
        have hres : k * d ∣ k * (k ^ (i - 1) * a.val) := Nat.mul_dvd_mul_left k hd_dvd'
        rw [← mul_assoc, ← hpi] at hres
        rwa [hkd] at hres

/-- For `1 ≤ i` and `a : ZMod n`,
`((Nat.gcd m n : ZMod n) ^ i) * a = 0 ↔ ((m : ZMod n) ^ i) * a = 0`. -/
theorem pow_mul_eq_zero_iff_gcd_pow_mul_eq_zero {m n i : ℕ} (hi : 1 ≤ i) (a : ZMod n) :
    ((Nat.gcd m n : ZMod n) ^ i) * a = 0 ↔ ((m : ZMod n) ^ i) * a = 0 := by
  simpa [nsmul_eq_mul, Nat.cast_pow] using pow_nsmul_eq_zero_iff_gcd_pow_nsmul_eq_zero hi a

/-- Divisibility equivalence between powers of `Nat.gcd m n` and powers of `m`. -/
theorem dvd_gcd_pow_iff_dvd_pow {m n i : ℕ} (hi : 1 ≤ i) :
    n ∣ (Nat.gcd m n) ^ i ↔ n ∣ m ^ i := by
  have h := @pow_mul_eq_zero_iff_gcd_pow_mul_eq_zero m n i hi (1 : ZMod n)
  simpa only [mul_one, ← Nat.cast_pow, natCast_eq_zero_iff] using h

end ZMod

/-! ### Connected $m$-graphs are trees of chromatic number `2` -/

namespace AddGroup

/-- Every connected $m$-graph of a finite abelian group is a tree. -/
theorem isTree_mGraph_of_connected {H : Type*} [AddCommGroup H] [Finite H] {m : ℕ}
    (hconn : (mGraph H m).Connected) : (mGraph H m).IsTree :=
  SimpleGraph.orbitGraph_isTree_of_forall_iterate (m • ·) 0
    (exists_iterate_nsmul_eq_zero_of_forall_prime_dvd H m
      ((connected_mGraph_iff_forall_prime_dvd H m).mp hconn))
    (smul_zero m)

/-- Every connected $m$-graph of a nontrivial finite abelian group has chromatic number `2`. -/
theorem chromaticNumber_mGraph_eq_two_of_connected {H : Type*} [AddCommGroup H] [Finite H]
    [Nontrivial H] {m : ℕ} (hconn : (mGraph H m).Connected) :
    (mGraph H m).chromaticNumber = 2 :=
  SimpleGraph.IsTree.chromaticNumber_eq_two (isTree_mGraph_of_connected hconn)

/-- When `H` is a finite abelian group and `m-G(H)` is connected, both `m-G(H)` and
`gcd(m, Nat.card H)-G(H)` are trees. -/
theorem isTree_mGraph_and_gcd_of_connected {H : Type*} [AddCommGroup H] [Finite H]
    {m : ℕ} (hconn : (mGraph H m).Connected) :
    (mGraph H m).IsTree ∧ (mGraph H (Nat.gcd m (Nat.card H))).IsTree := by
  have hconn_k : (mGraph H (Nat.gcd m (Nat.card H))).Connected :=
    (connected_mGraph_iff_forall_prime_dvd H (Nat.gcd m (Nat.card H))).mpr
      ((connected_mGraph_iff H m).mp hconn)
  exact ⟨isTree_mGraph_of_connected hconn, isTree_mGraph_of_connected hconn_k⟩

/-- When `H` is a finite abelian group with `1 < Nat.card H` and `m-G(H)` is connected, both
`m-G(H)` and `gcd(m, Nat.card H)-G(H)` have chromatic number `2`. -/
theorem chromaticNumber_mGraph_and_gcd_of_connected {H : Type*} [AddCommGroup H] [Finite H]
    {m : ℕ} (hcard : 1 < Nat.card H) (hconn : (mGraph H m).Connected) :
    (mGraph H m).chromaticNumber = 2 ∧
      (mGraph H (Nat.gcd m (Nat.card H))).chromaticNumber = 2 := by
  have : Nontrivial H := Finite.one_lt_card_iff_nontrivial.mp hcard
  have htree := isTree_mGraph_and_gcd_of_connected hconn
  exact ⟨SimpleGraph.IsTree.chromaticNumber_eq_two htree.1,
    SimpleGraph.IsTree.chromaticNumber_eq_two htree.2⟩

end AddGroup

namespace ZMod

open _root_.ZMod

/-- Every connected `m-G(ZMod n)` (`[NeZero n]`) has exactly `n - 1` edges. -/
theorem card_edgeFinset_mGraph_eq {m n : ℕ} [NeZero n]
    (hconn : (AddGroup.mGraph (ZMod n) m).Connected) :
    (AddGroup.mGraph (ZMod n) m).edgeFinset.card = n - 1 := by
  have htree := AddGroup.isTree_mGraph_of_connected hconn
  have hcard := htree.card_edgeFinset
  rw [ZMod.card] at hcard
  omega

/-! ### Exact vertex counts by degree -/

private lemma two_le_gcd_of_connected {m n : ℕ} (hn : 1 < n)
    (hm : ∀ p : ℕ, p.Prime → p ∣ n → p ∣ m) : 2 ≤ Nat.gcd m n := by
  have hp : n.minFac.Prime := Nat.minFac_prime hn.ne'
  have hpdvd : n.minFac ∣ n := Nat.minFac_dvd n
  exact hp.two_le.trans (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right m (zero_lt_one.trans hn))
    (Nat.dvd_gcd (hm _ hp hpdvd) hpdvd))

private lemma card_filter_gcd_dvd_val {k n q : ℕ} [NeZero n] (hk_pos : 0 < k)
    (hn_eq : n = q * k) :
    (Finset.univ.filter (fun a : ZMod n ↦ k ∣ a.val)).card = q := by
  rw [← Fintype.card_fin q, ← Finset.card_univ]
  refine Finset.card_bij (fun a _ ↦ (⟨a.val / k, by
    rw [Nat.div_lt_iff_lt_mul hk_pos, ← hn_eq]
    exact a.val_lt⟩ : Fin q)) ?_ ?_ ?_
  · intro a _
    exact Finset.mem_univ _
  · intro a₁ ha₁ a₂ ha₂ heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha₁ ha₂
    have hval : a₁.val / k = a₂.val / k := congrArg Fin.val heq
    have hmul : a₁.val = a₂.val := by
      rw [← Nat.div_mul_cancel ha₁, ← Nat.div_mul_cancel ha₂, hval]
    exact val_injective n hmul
  · intro i _
    have hlt : i.1 * k < n := by
      rw [hn_eq]
      exact Nat.mul_lt_mul_of_pos_right i.2 hk_pos
    have hval : (((i.1 * k : ℕ) : ZMod n)).val = i.1 * k := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
    refine ⟨(((i.1 * k : ℕ) : ZMod n)), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hval]
      exact dvd_mul_left k i.1
    · ext
      dsimp only
      rw [hval, Nat.mul_div_cancel _ hk_pos]

private lemma card_filter_ne_zero_and_gcd_dvd_val {k n q : ℕ} [NeZero n] (hk_pos : 0 < k)
    (hn_eq : n = q * k) :
    (Finset.univ.filter (fun a : ZMod n ↦ a ≠ 0 ∧ k ∣ a.val)).card = q - 1 := by
  let S := Finset.univ.filter (fun a : ZMod n ↦ k ∣ a.val)
  have hS : S.card = q := card_filter_gcd_dvd_val hk_pos hn_eq
  have h0 : (0 : ZMod n) ∈ S := by simp [S]
  have hEq : Finset.univ.filter (fun a : ZMod n ↦ a ≠ 0 ∧ k ∣ a.val) = S.erase 0 := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, S]
  rw [hEq, Finset.card_erase_of_mem h0, hS]

/-- When `1 < n`, every prime dividing `n` divides `m`, and `n = q * Nat.gcd m n`, there are
exactly `q - 1` vertices of degree `Nat.gcd m n + 1` in `m-G(ZMod n)`. -/
theorem card_degree_eq_succ_gcd {m n q : ℕ} [NeZero n] (hn : 1 < n)
    (hprime : ∀ p : ℕ, p.Prime → p ∣ n → p ∣ m) (hn_eq : n = q * Nat.gcd m n) :
    (Finset.univ.filter (fun a : ZMod n ↦
      (AddGroup.mGraph (ZMod n) m).degree a = Nat.gcd m n + 1)).card = q - 1 := by
  have hconn := connected_mGraph_zmod_of_forall_prime_dvd hprime
  have hk2 : 2 ≤ Nat.gcd m n := two_le_gcd_of_connected hn hprime
  have hfilter : Finset.univ.filter (fun a : ZMod n ↦
      (AddGroup.mGraph (ZMod n) m).degree a = Nat.gcd m n + 1) =
      Finset.univ.filter (fun a : ZMod n ↦ a ≠ 0 ∧ Nat.gcd m n ∣ a.val) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hdeg
      by_cases ha0 : a = 0
      · subst ha0
        rw [degree_mGraph_zero] at hdeg
        omega
      · by_cases hdvd : Nat.gcd m n ∣ a.val
        · exact ⟨ha0, hdvd⟩
        · rw [degree_mGraph_of_not_dvd hconn hdvd] at hdeg
          omega
    · rintro ⟨ha0, hdvd⟩
      exact degree_mGraph_of_dvd hconn ha0 hdvd
  rw [hfilter]
  exact card_filter_ne_zero_and_gcd_dvd_val (lt_of_lt_of_le zero_lt_two hk2) hn_eq

/-- When `1 < n`, every prime dividing `n` divides `m`, and `n = q * Nat.gcd m n`, there are
exactly `n - q` nonzero vertices of degree `1` in `m-G(ZMod n)`. -/
theorem card_ne_zero_degree_eq_one {m n q : ℕ} [NeZero n] (hn : 1 < n)
    (hprime : ∀ p : ℕ, p.Prime → p ∣ n → p ∣ m) (hn_eq : n = q * Nat.gcd m n) :
    (Finset.univ.filter (fun a : ZMod n ↦
      a ≠ 0 ∧ (AddGroup.mGraph (ZMod n) m).degree a = 1)).card = n - q := by
  have hconn := connected_mGraph_zmod_of_forall_prime_dvd hprime
  have hk2 : 2 ≤ Nat.gcd m n := two_le_gcd_of_connected hn hprime
  have hfilter : Finset.univ.filter (fun a : ZMod n ↦
      a ≠ 0 ∧ (AddGroup.mGraph (ZMod n) m).degree a = 1) =
      Finset.univ.filter (fun a : ZMod n ↦ ¬ Nat.gcd m n ∣ a.val) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨ha0, hdeg⟩ hdvd
      rw [degree_mGraph_of_dvd hconn ha0 hdvd] at hdeg
      omega
    · intro hndvd
      have ha0 : a ≠ 0 := by
        intro ha
        subst ha
        exact hndvd (by simp)
      exact ⟨ha0, degree_mGraph_of_not_dvd hconn hndvd⟩
  rw [hfilter, Finset.filter_not, Finset.card_sdiff]
  have hsub : Finset.univ.filter (fun a : ZMod n ↦ Nat.gcd m n ∣ a.val) ⊆ Finset.univ :=
    Finset.subset_univ _
  rw [Finset.inter_eq_left.mpr hsub, Finset.card_univ, ZMod.card,
    card_filter_gcd_dvd_val (lt_of_lt_of_le zero_lt_two hk2) hn_eq]

/-- When `1 < n`, every prime dividing `n` divides `m`, `Nat.gcd m n = 2`, and
`n = q * Nat.gcd m n`, there are `(n - q) + 1` vertices of degree `1` in `m-G(ZMod n)`. -/
theorem card_degree_eq_one_of_gcd_eq_two {m n q : ℕ} [NeZero n] (hn : 1 < n)
    (hprime : ∀ p : ℕ, p.Prime → p ∣ n → p ∣ m) (hk : Nat.gcd m n = 2)
    (hn_eq : n = q * Nat.gcd m n) :
    (Finset.univ.filter (fun a : ZMod n ↦
      (AddGroup.mGraph (ZMod n) m).degree a = 1)).card = (n - q) + 1 := by
  have hdeg0 : (AddGroup.mGraph (ZMod n) m).degree 0 = 1 := by
    rw [degree_mGraph_zero, hk]
  let S := Finset.univ.filter (fun a : ZMod n ↦
    a ≠ 0 ∧ (AddGroup.mGraph (ZMod n) m).degree a = 1)
  have hsplit : Finset.univ.filter (fun a : ZMod n ↦
      (AddGroup.mGraph (ZMod n) m).degree a = 1) = insert 0 S := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, S]
    by_cases ha0 : a = 0
    · subst ha0
      simp [hdeg0]
    · simp [ha0]
  have h0_not : (0 : ZMod n) ∉ S := by simp [S]
  rw [hsplit, Finset.card_insert_of_notMem h0_not, card_ne_zero_degree_eq_one hn hprime hn_eq]

end ZMod

namespace AddGroup

private lemma card_filter_cyclic_transfer {H : Type*} [AddCommGroup H] [Fintype H]
    [IsAddCyclic H] (hcard : 1 < Fintype.card H)
    (p : H → Prop) (q : ZMod (Fintype.card H) → Prop) [DecidablePred p] [DecidablePred q]
    (hpq : ∀ a : H, p a ↔ q ((cyclicZModAddEquiv H).symm a)) :
    (Finset.univ.filter p).card = (Finset.univ.filter q).card := by
  have : NeZero (Fintype.card H) := ⟨(zero_lt_one.trans hcard).ne'⟩
  refine Finset.card_equiv (cyclicZModAddEquiv H).symm.toEquiv fun a ↦ ?_
  simp [hpq a]

/-- For a finite cyclic additive group `H` with `1 < Fintype.card H`, every prime dividing
`Fintype.card H` dividing `m`, and `Fintype.card H = q * Nat.gcd m (Fintype.card H)`, there are
`q - 1` vertices of degree `Nat.gcd m (Fintype.card H) + 1` in `m-G(H)`. -/
theorem card_degree_eq_succ_gcd_of_isAddCyclic {H : Type*} [AddCommGroup H] [Fintype H]
    [DecidableEq H] [IsAddCyclic H] {m q : ℕ} (hcard : 1 < Fintype.card H)
    (hprime : ∀ p : ℕ, p.Prime → p ∣ Fintype.card H → p ∣ m)
    (hn_eq : Fintype.card H = q * Nat.gcd m (Fintype.card H)) :
    (Finset.univ.filter (fun a : H ↦
      (mGraph H m).degree a = Nat.gcd m (Fintype.card H) + 1)).card = q - 1 := by
  let n := Fintype.card H
  have : NeZero n := ⟨(zero_lt_one.trans hcard).ne'⟩
  let ge := AddEquiv.mGraphIso (cyclicZModAddEquiv H) m
  rw [card_filter_cyclic_transfer hcard _
    (fun x : ZMod n ↦ (mGraph (ZMod n) m).degree x = Nat.gcd m n + 1)
    (fun a ↦ by
      have hdeg := ge.symm.degree_eq a
      rw [AddEquiv.mGraphIso_symm_apply] at hdeg
      rw [hdeg])]
  exact ZMod.card_degree_eq_succ_gcd hcard hprime hn_eq

/-- For a finite cyclic additive group `H` with `1 < Fintype.card H`, every prime dividing
`Fintype.card H` dividing `m`, and `Fintype.card H = q * Nat.gcd m (Fintype.card H)`, there are
`Fintype.card H - q` nonzero vertices of degree `1` in `m-G(H)`. -/
theorem card_ne_zero_degree_eq_one_of_isAddCyclic {H : Type*} [AddCommGroup H] [Fintype H]
    [DecidableEq H] [IsAddCyclic H] {m q : ℕ} (hcard : 1 < Fintype.card H)
    (hprime : ∀ p : ℕ, p.Prime → p ∣ Fintype.card H → p ∣ m)
    (hn_eq : Fintype.card H = q * Nat.gcd m (Fintype.card H)) :
    (Finset.univ.filter (fun a : H ↦ a ≠ 0 ∧ (mGraph H m).degree a = 1)).card =
      Fintype.card H - q := by
  let n := Fintype.card H
  have : NeZero n := ⟨(zero_lt_one.trans hcard).ne'⟩
  let ge := AddEquiv.mGraphIso (cyclicZModAddEquiv H) m
  rw [card_filter_cyclic_transfer hcard _
    (fun x : ZMod n ↦ x ≠ 0 ∧ (mGraph (ZMod n) m).degree x = 1)
    (fun a ↦ by
      have hdeg := ge.symm.degree_eq a
      rw [AddEquiv.mGraphIso_symm_apply] at hdeg
      rw [← hdeg, (cyclicZModAddEquiv H).symm.map_ne_zero_iff])]
  exact ZMod.card_ne_zero_degree_eq_one hcard hprime hn_eq

/-- For a finite cyclic additive group `H` with `1 < Fintype.card H`, every prime dividing
`Fintype.card H` dividing `m`, `Nat.gcd m (Fintype.card H) = 2`, and
`Fintype.card H = q * Nat.gcd m (Fintype.card H)`, there are `(Fintype.card H - q) + 1` vertices
of degree `1` in `m-G(H)`. -/
theorem card_degree_eq_one_of_gcd_eq_two_of_isAddCyclic {H : Type*} [AddCommGroup H] [Fintype H]
    [DecidableEq H] [IsAddCyclic H] {m q : ℕ} (hcard : 1 < Fintype.card H)
    (hprime : ∀ p : ℕ, p.Prime → p ∣ Fintype.card H → p ∣ m)
    (hk : Nat.gcd m (Fintype.card H) = 2)
    (hn_eq : Fintype.card H = q * Nat.gcd m (Fintype.card H)) :
    (Finset.univ.filter (fun a : H ↦ (mGraph H m).degree a = 1)).card =
      (Fintype.card H - q) + 1 := by
  let n := Fintype.card H
  have : NeZero n := ⟨(zero_lt_one.trans hcard).ne'⟩
  let ge := AddEquiv.mGraphIso (cyclicZModAddEquiv H) m
  rw [card_filter_cyclic_transfer hcard _
    (fun x : ZMod n ↦ (mGraph (ZMod n) m).degree x = 1)
    (fun a ↦ by
      have hdeg := ge.symm.degree_eq a
      rw [AddEquiv.mGraphIso_symm_apply] at hdeg
      rw [hdeg])]
  exact ZMod.card_degree_eq_one_of_gcd_eq_two hcard hprime hk hn_eq

end AddGroup

/-! ### Directed orbit conjugacy and $m$-$G(H) \cong k$-$G(H)$ -/

namespace ZMod

open _root_.ZMod

/-- In `ZMod 54` with `m = 12` and `k = gcd(12, 54) = 6`, all standing hypotheses of
`\label{Tciso}` hold (`1 < 54`, `1 < 12`, `Nat.gcd 12 54 = 6`, and every prime dividing `54`
divides `12`), and we have `¬ (6 ∣ 15)`, `¬ (6 ∣ 1)`, and `6 • 15 = 36 = (6 ^ 2) • 1`, yet
`12 • 15 ≠ (12 ^ 2) • 1`, showing that the assignment `k^i a ↦ m^i a` (`k ∤ a`) depends on
the choice of `(a, i)`. -/
theorem tciso_paper_formula_ill_defined :
    1 < 54 ∧ 1 < 12 ∧ Nat.gcd 12 54 = 6 ∧ (∀ p : ℕ, p.Prime → p ∣ 54 → p ∣ 12) ∧
      ¬ (6 ∣ 15) ∧ ¬ (6 ∣ 1) ∧
      (6 : ℕ) • (15 : ZMod 54) = (6 ^ 2 : ℕ) • (1 : ZMod 54) ∧
      (12 : ℕ) • (15 : ZMod 54) ≠ (12 ^ 2 : ℕ) • (1 : ZMod 54) := by
  refine ⟨by decide, by decide, by decide, ?_, by decide, by decide, ?_, ?_⟩
  · intro p hp hp54
    have hle : p ≤ 54 := Nat.le_of_dvd (by decide) hp54
    interval_cases p <;> first | (exfalso; revert hp hp54; decide) | decide
  · simp only [nsmul_eq_mul, Nat.cast_pow]
    decide
  · simp only [nsmul_eq_mul, Nat.cast_pow]
    decide

private lemma dvd_val_nsmul_of_dvd {k m n : ℕ} (hkm : k ∣ m) (hk : k ∣ n) (x : ZMod n) :
    k ∣ (m • x).val := by
  obtain ⟨q, rfl⟩ := hkm
  rw [← exists_nsmul_eq_iff_dvd_val_of_dvd hk ((k * q) • x)]
  exact ⟨q • x, by rw [mul_smul]⟩

private lemma nsmul_div_eq_zero_of_dvd_val {k n : ℕ} (hn_pos : 0 < n) (hk : k ∣ n)
    {v : ZMod n} (hv : k ∣ v.val) : (n / k) • v = 0 := by
  have : NeZero n := ⟨hn_pos.ne'⟩
  obtain ⟨x, rfl⟩ := (exists_nsmul_eq_iff_dvd_val_of_dvd hk v).mpr hv
  rw [← mul_smul, Nat.div_mul_cancel hk, nsmul_eq_mul, ZMod.natCast_self, zero_mul]

private lemma nsmul_unit_mul_self_eq {n n' c : ℕ} (hn' : 0 < n') (hc : (c : ZMod n') = 1)
    {v : ZMod n} (hv : n' • v = 0) : c • v = v := by
  rcases eq_or_ne n' 1 with rfl | hn'1
  · rw [one_smul] at hv
    simp [hv]
  · have hc_ne : c ≠ 0 := by
      intro hc0
      subst hc0
      simp only [Nat.cast_zero] at hc
      exact hn'1 (ZMod.one_eq_zero_iff.mp hc.symm)
    have hc_pos : 1 ≤ c := Nat.pos_of_ne_zero hc_ne
    have hsub_zmod : ((c - 1 : ℕ) : ZMod n') = 0 := by
      rw [Nat.cast_sub hc_pos, Nat.cast_one, hc, sub_self]
    have hdvd : n' ∣ c - 1 := (ZMod.natCast_eq_zero_iff (c - 1) n').mp hsub_zmod
    obtain ⟨t, ht⟩ := hdvd
    have hceq : c = t * n' + 1 := by
      have : c - 1 = t * n' := ht.trans (mul_comm n' t)
      omega
    rw [hceq, add_smul, mul_smul, hv, smul_zero, zero_add, one_smul]

private lemma nsmul_pow_unit_cancel {n n' q r : ℕ} (hn' : 0 < n')
    (hqr : ((q * r : ℕ) : ZMod n') = 1) :
    ∀ (h : ℕ) {v : ZMod n}, n' • v = 0 → (q ^ h) • ((r ^ h) • v) = v
  | 0, _, _ => by simp
  | h + 1, v, hv => by
    calc
      (q ^ (h + 1)) • ((r ^ (h + 1)) • v)
        = (q ^ h * q) • ((r * r ^ h) • v) := by rw [pow_succ, pow_succ']
      _ = (q ^ h) • ((q * r) • ((r ^ h) • v)) := by simp only [mul_smul]
      _ = (q ^ h) • ((r ^ h) • v) := by
          have hv' : n' • ((r ^ h) • v) = 0 := by rw [smul_comm, hv, smul_zero]
          rw [nsmul_unit_mul_self_eq hn' hqr hv']
      _ = v := nsmul_pow_unit_cancel hn' hqr h hv

private lemma exists_core_equiv_nsmul_gcd_comm {m n : ℕ} (hm_pos : 0 < m) (hn_pos : 0 < n)
    (hprime : ∀ p : ℕ, p.Prime → p ∣ n → p ∣ m) :
    let k := Nat.gcd m n
    let S := {v : ZMod n // k ∣ v.val}
    ∃ e₀ : S ≃ S,
      (e₀ ⟨0, by simp⟩).1 = 0 ∧
      ∀ v : S, m • (e₀ v).1 =
        (e₀ ⟨k • v.1, dvd_val_nsmul_of_dvd dvd_rfl (Nat.gcd_dvd_right m n) v.1⟩).1 := by
  classical
  have : NeZero n := ⟨hn_pos.ne'⟩
  set k := Nat.gcd m n
  have hk_pos : 0 < k := Nat.gcd_pos_of_pos_left n hm_pos
  have hk_dvd_n : k ∣ n := Nat.gcd_dvd_right m n
  have hk_dvd_m : k ∣ m := Nat.gcd_dvd_left m n
  set n' := n / k
  set q := m / k
  have hn' : k * n' = n := Nat.mul_div_cancel' hk_dvd_n
  have hq : k * q = m := Nat.mul_div_cancel' hk_dvd_m
  have hn'_pos : 0 < n' := by
    by_contra h
    have hn'0 : n' = 0 := Nat.eq_zero_of_not_pos h
    rw [hn'0, mul_zero] at hn'
    omega
  have : NeZero n' := ⟨hn'_pos.ne'⟩
  have hcop : Nat.Coprime q n' := Nat.coprime_div_gcd_div_gcd hk_pos
  let u : (ZMod n')ˣ := ZMod.unitOfCoprime q hcop
  let r : ℕ := ((u⁻¹ : (ZMod n')ˣ) : ZMod n').val
  have hqr : ((q * r : ℕ) : ZMod n') = 1 := by
    rw [Nat.cast_mul]
    have hu : (u : ZMod n') = (q : ZMod n') := ZMod.coe_unitOfCoprime q hcop
    have hr : (r : ZMod n') = ((u⁻¹ : (ZMod n')ˣ) : ZMod n') := ZMod.natCast_zmod_val _
    rw [← hu, hr, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hk_prime : ∀ p : ℕ, p.Prime → p ∣ n → p ∣ k :=
    fun p hp hpn ↦ Nat.dvd_gcd (hprime p hp hpn) hpn
  have hreach_k : ∀ x : ZMod n, ∃ t : ℕ, ((k • ·)^[t]) x = 0 :=
    AddGroup.exists_iterate_nsmul_eq_zero_of_forall_prime_dvd (ZMod n) k
      (fun p hp hpn ↦ hk_prime p hp (Nat.card_zmod n ▸ hpn))
  have hreach_m : ∀ x : ZMod n, ∃ t : ℕ, ((m • ·)^[t]) x = 0 :=
    AddGroup.exists_iterate_nsmul_eq_zero_of_forall_prime_dvd (ZMod n) m
      (fun p hp hpn ↦ hprime p hp (Nat.card_zmod n ▸ hpn))
  let hk := SimpleGraph.orbitHit (k • ·) (0 : ZMod n) hreach_k
  let hm := SimpleGraph.orbitHit (m • ·) (0 : ZMod n) hreach_m
  let S := {v : ZMod n // k ∣ v.val}
  have hSn' : ∀ v : S, n' • v.1 = 0 := fun v ↦ nsmul_div_eq_zero_of_dvd_val hn_pos hk_dvd_n v.2
  have hmul_S : ∀ (c : ℕ) (v : S), k ∣ (c • v.1).val := fun c v ↦ by
    rw [← exists_nsmul_eq_iff_dvd_val_of_dvd hk_dvd_n]
    obtain ⟨x, hx⟩ := (exists_nsmul_eq_iff_dvd_val_of_dvd hk_dvd_n v.1).mpr v.2
    exact ⟨c • x, by rw [smul_comm, hx]⟩
  let α₀ : S → S := fun v ↦ ⟨(r ^ (hk v.1)) • v.1, hmul_S (r ^ (hk v.1)) v⟩
  have hα₀_comm : ∀ v : S,
      m • (α₀ v).1 = (α₀ ⟨k • v.1, dvd_val_nsmul_of_dvd dvd_rfl hk_dvd_n v.1⟩).1 := by
    intro v
    by_cases hv0 : v.1 = 0
    · simp [α₀, hv0]
    · have hhit : hk (k • v.1) = hk v.1 - 1 :=
        SimpleGraph.orbitHit_apply_eq_sub_one (k • ·) 0 hreach_k hv0
      have hpos : 0 < hk v.1 := SimpleGraph.orbitHit_pos_of_ne (k • ·) 0 hreach_k hv0
      have hpow : r ^ (hk v.1) = r * r ^ (hk v.1 - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hpos]
      change m • ((r ^ (hk v.1)) • v.1) = (r ^ (hk (k • v.1))) • (k • v.1)
      rw [hhit, hpow, ← hq]
      calc
        (k * q) • ((r * r ^ (hk v.1 - 1)) • v.1)
          = k • ((q * r) • ((r ^ (hk v.1 - 1)) • v.1)) := by simp only [mul_smul]
        _ = k • ((r ^ (hk v.1 - 1)) • v.1) := by
            have hv' : n' • ((r ^ (hk v.1 - 1)) • v.1) = 0 := by
              rw [smul_comm, hSn' v, smul_zero]
            rw [nsmul_unit_mul_self_eq hn'_pos hqr hv']
        _ = (r ^ (hk v.1 - 1)) • (k • v.1) := by rw [smul_comm]
  have hα₀_iter : ∀ (t : ℕ) (v : S), ∃ w : S,
      w.1 = ((k • ·)^[t]) v.1 ∧ ((m • ·)^[t]) (α₀ v).1 = (α₀ w).1 := by
    intro t
    induction t with
    | zero => intro v; exact ⟨v, rfl, rfl⟩
    | succ t ih =>
      intro v
      obtain ⟨w, hw1, hw2⟩ := ih v
      refine ⟨⟨k • w.1, dvd_val_nsmul_of_dvd dvd_rfl hk_dvd_n w.1⟩, ?_, ?_⟩
      · rw [Function.iterate_succ_apply', hw1]
      · rw [Function.iterate_succ_apply', hw2]
        exact hα₀_comm w
  have hα₀_eq_zero : ∀ v : S, (α₀ v).1 = 0 ↔ v.1 = 0 := fun v ↦
    ⟨fun h0 ↦ by
      have hinv := congrArg (fun x : ZMod n ↦ (q ^ (hk v.1)) • x) h0
      dsimp only [α₀] at hinv
      rwa [nsmul_pow_unit_cancel hn'_pos hqr (hk v.1) (hSn' v), smul_zero] at hinv,
      fun h0 ↦ by simp [α₀, h0]⟩
  have hhit_eq : ∀ v : S, hm (α₀ v).1 = hk v.1 := fun v ↦ by
    apply le_antisymm
    · refine SimpleGraph.orbitHit_min (m • ·) 0 hreach_m ?_
      obtain ⟨w, hw1, hw2⟩ := hα₀_iter (hk v.1) v
      have hz := SimpleGraph.orbitHit_iterate_eq (k • ·) 0 hreach_k v.1
      rw [hw2]
      exact (hα₀_eq_zero w).mpr (hw1.trans hz)
    · refine SimpleGraph.orbitHit_min (k • ·) 0 hreach_k ?_
      obtain ⟨w, hw1, hw2⟩ := hα₀_iter (hm (α₀ v).1) v
      have hz := SimpleGraph.orbitHit_iterate_eq (m • ·) 0 hreach_m (α₀ v).1
      rw [hw2] at hz
      exact hw1.symm.trans ((hα₀_eq_zero w).mp hz)
  have hα₀_inj : Function.Injective α₀ := fun v₁ v₂ heq ↦ by
    have h12 : hk v₁.1 = hk v₂.1 := by rw [← hhit_eq v₁, ← hhit_eq v₂, heq]
    have hval := congrArg Subtype.val heq
    dsimp only [α₀] at hval
    rw [h12] at hval
    have hcancel := congrArg (fun x : ZMod n ↦ (q ^ (hk v₂.1)) • x) hval
    rw [nsmul_pow_unit_cancel hn'_pos hqr (hk v₂.1) (hSn' v₁),
      nsmul_pow_unit_cancel hn'_pos hqr (hk v₂.1) (hSn' v₂)] at hcancel
    exact Subtype.ext hcancel
  let e₀ : S ≃ S :=
    Equiv.ofBijective α₀ ((Fintype.bijective_iff_injective_and_card α₀).mpr ⟨hα₀_inj, rfl⟩)
  exact ⟨e₀, by simp [e₀, α₀], hα₀_comm⟩

private lemma card_leaf_preimage_eq {m n : ℕ} [NeZero n] (hn_pos : 0 < n)
    (e₀ : {v : ZMod n // Nat.gcd m n ∣ v.val} ≃ {v : ZMod n // Nat.gcd m n ∣ v.val})
    (he₀_comm : ∀ v : {v : ZMod n // Nat.gcd m n ∣ v.val},
      m • (e₀ v).1 = (e₀ ⟨Nat.gcd m n • v.1,
        dvd_val_nsmul_of_dvd dvd_rfl (Nat.gcd_dvd_right m n) v.1⟩).1)
    (w : {v : ZMod n // Nat.gcd m n ∣ v.val}) :
    Nat.card {x : ZMod n // ¬ Nat.gcd m n ∣ x.val ∧ Nat.gcd m n • x = w.1} =
      Nat.card {y : ZMod n // ¬ Nat.gcd m n ∣ y.val ∧ m • y = (e₀ w).1} := by
  classical
  have hk_dvd_n : Nat.gcd m n ∣ n := Nat.gcd_dvd_right m n
  let S := {v : ZMod n // Nat.gcd m n ∣ v.val}
  have htot_k : Nat.card {x : ZMod n // Nat.gcd m n • x = w.1} = Nat.gcd m n := by
    have hc := natCard_mul_eq (m := Nat.gcd m n) hn_pos (a := w.1)
      (by rw [Nat.gcd_eq_left hk_dvd_n]; exact w.2)
    rw [Nat.gcd_eq_left hk_dvd_n] at hc
    simpa [nsmul_eq_mul] using hc
  have htot_m : Nat.card {y : ZMod n // m • y = (e₀ w).1} = Nat.gcd m n := by
    have hc := natCard_mul_eq (m := m) hn_pos (a := (e₀ w).1) (e₀ w).2
    simpa [nsmul_eq_mul] using hc
  have hsplit_k : {x : ZMod n // Nat.gcd m n • x = w.1} ≃
      {x : ZMod n // ¬ Nat.gcd m n ∣ x.val ∧ Nat.gcd m n • x = w.1} ⊕
        {u : S // Nat.gcd m n • u.1 = w.1} :=
    { toFun := fun x ↦ if hx : Nat.gcd m n ∣ x.1.val then Sum.inr ⟨⟨x.1, hx⟩, x.2⟩
        else Sum.inl ⟨x.1, hx, x.2⟩
      invFun := fun s ↦ match s with
        | Sum.inl x => ⟨x.1, x.2.2⟩
        | Sum.inr u => ⟨u.1.1, u.2⟩
      left_inv := fun ⟨x, _⟩ ↦ by by_cases h : Nat.gcd m n ∣ x.val <;> simp [h]
      right_inv := fun s ↦ by
        rcases s with ⟨x, hx, _⟩ | ⟨u, _⟩
        · simp [hx]
        · simp [u.2] }
  have hsplit_m : {y : ZMod n // m • y = (e₀ w).1} ≃
      {y : ZMod n // ¬ Nat.gcd m n ∣ y.val ∧ m • y = (e₀ w).1} ⊕
        {v : S // m • v.1 = (e₀ w).1} :=
    { toFun := fun y ↦ if hy : Nat.gcd m n ∣ y.1.val then Sum.inr ⟨⟨y.1, hy⟩, y.2⟩
        else Sum.inl ⟨y.1, hy, y.2⟩
      invFun := fun s ↦ match s with
        | Sum.inl y => ⟨y.1, y.2.2⟩
        | Sum.inr v => ⟨v.1.1, v.2⟩
      left_inv := fun ⟨y, _⟩ ↦ by by_cases h : Nat.gcd m n ∣ y.val <;> simp [h]
      right_inv := fun s ↦ by
        rcases s with ⟨y, hy, _⟩ | ⟨v, _⟩
        · simp [hy]
        · simp [v.2] }
  have hS_bij : {u : S // Nat.gcd m n • u.1 = w.1} ≃ {v : S // m • v.1 = (e₀ w).1} :=
    { toFun := fun u ↦ ⟨e₀ u.1, by
        rw [he₀_comm]
        exact congrArg (fun s : S ↦ (e₀ s).1) (Subtype.ext u.2)⟩
      invFun := fun v ↦ ⟨e₀.symm v.1, by
        have h1 : (e₀ ⟨Nat.gcd m n • (e₀.symm v.1).1,
            dvd_val_nsmul_of_dvd dvd_rfl hk_dvd_n _⟩).1 = (e₀ w).1 := by
          rw [← he₀_comm, e₀.apply_symm_apply, v.2]
        exact congrArg Subtype.val (e₀.injective (Subtype.ext h1))⟩
      left_inv := fun u ↦ Subtype.ext (e₀.symm_apply_apply u.1)
      right_inv := fun v ↦ Subtype.ext (e₀.apply_symm_apply v.1) }
  have hk_eq : Nat.card {x : ZMod n // Nat.gcd m n • x = w.1} =
      Nat.card {x : ZMod n // ¬ Nat.gcd m n ∣ x.val ∧ Nat.gcd m n • x = w.1} +
        Nat.card {u : S // Nat.gcd m n • u.1 = w.1} :=
    (Nat.card_congr hsplit_k).trans Nat.card_sum
  have hm_eq : Nat.card {y : ZMod n // m • y = (e₀ w).1} =
      Nat.card {y : ZMod n // ¬ Nat.gcd m n ∣ y.val ∧ m • y = (e₀ w).1} +
        Nat.card {v : S // m • v.1 = (e₀ w).1} :=
    (Nat.card_congr hsplit_m).trans Nat.card_sum
  have hS_card := Nat.card_congr hS_bij
  omega

/-- When `0 < m`, `0 < n`, and every prime dividing `n` divides `m`, there is a permutation
`e : ZMod n ≃ ZMod n` fixing `0` such that `e (Nat.gcd m n • x) = m • e x` for all `x : ZMod n`. -/
theorem exists_equiv_nsmul_gcd_comm {m n : ℕ} (hm_pos : 0 < m) (hn_pos : 0 < n)
    (hprime : ∀ p : ℕ, p.Prime → p ∣ n → p ∣ m) :
    ∃ e : ZMod n ≃ ZMod n, e 0 = 0 ∧ ∀ x : ZMod n, e (Nat.gcd m n • x) = m • e x := by
  classical
  have : NeZero n := ⟨hn_pos.ne'⟩
  set k := Nat.gcd m n
  have hk_dvd_n : k ∣ n := Nat.gcd_dvd_right m n
  have hk_dvd_m : k ∣ m := Nat.gcd_dvd_left m n
  let S := {v : ZMod n // k ∣ v.val}
  have h0_mem : k ∣ (0 : ZMod n).val := by simp
  obtain ⟨e₀, he₀_zero, he₀_comm⟩ := exists_core_equiv_nsmul_gcd_comm hm_pos hn_pos hprime
  let leafEquiv : ∀ w : S, {x : ZMod n // ¬ k ∣ x.val ∧ k • x = w.1} ≃
      {y : ZMod n // ¬ k ∣ y.val ∧ m • y = (e₀ w).1} := fun w ↦
    Fintype.equivOfCardEq (by
      simpa only [Fintype.card_eq_nat_card] using card_leaf_preimage_eq hn_pos e₀ he₀_comm w)
  let fwd : ZMod n → ZMod n := fun x ↦
    if hx : k ∣ x.val then (e₀ ⟨x, hx⟩).1
    else (leafEquiv ⟨k • x, dvd_val_nsmul_of_dvd dvd_rfl hk_dvd_n x⟩ ⟨x, hx, rfl⟩).1
  let inv : ZMod n → ZMod n := fun y ↦
    if hy : k ∣ y.val then (e₀.symm ⟨y, hy⟩).1
    else ((leafEquiv (e₀.symm ⟨m • y, dvd_val_nsmul_of_dvd hk_dvd_m hk_dvd_n y⟩)).symm
      ⟨y, hy, (congrArg Subtype.val (e₀.apply_symm_apply
        ⟨m • y, dvd_val_nsmul_of_dvd hk_dvd_m hk_dvd_n y⟩)).symm⟩).1
  have hcast_symm : ∀ (a b : S) (hab : a = b)
      (z : {y : ZMod n // ¬ k ∣ y.val ∧ m • y = (e₀ a).1})
      (z' : {y : ZMod n // ¬ k ∣ y.val ∧ m • y = (e₀ b).1}),
      z.1 = z'.1 → ((leafEquiv a).symm z).1 = ((leafEquiv b).symm z').1 := by
    rintro a _ rfl z z' hzz'
    exact congrArg Subtype.val (congrArg (leafEquiv a).symm (Subtype.ext hzz'))
  have hcast_fwd : ∀ (a b : S) (hab : a = b)
      (z : {x : ZMod n // ¬ k ∣ x.val ∧ k • x = a.1})
      (z' : {x : ZMod n // ¬ k ∣ x.val ∧ k • x = b.1}),
      z.1 = z'.1 → (leafEquiv a z).1 = (leafEquiv b z').1 := by
    rintro a _ rfl z z' hzz'
    exact congrArg Subtype.val (congrArg (leafEquiv a) (Subtype.ext hzz'))
  have hleft : Function.LeftInverse inv fwd := by
    intro x
    by_cases hx : k ∣ x.val
    · have hfx_eq : fwd x = (e₀ ⟨x, hx⟩).1 := dite_eq_left_of_eq_true (eq_true hx)
      have hfx : k ∣ (fwd x).val := hfx_eq ▸ (e₀ ⟨x, hx⟩).2
      have hval : (⟨fwd x, hfx⟩ : S) = e₀ ⟨x, hx⟩ := Subtype.ext hfx_eq
      change inv (fwd x) = x
      rw [show inv (fwd x) = (e₀.symm ⟨fwd x, hfx⟩).1 from dite_eq_left_of_eq_true (eq_true hfx),
        hval, e₀.symm_apply_apply]
    · have hfx_val : fwd x =
          (leafEquiv ⟨k • x, dvd_val_nsmul_of_dvd dvd_rfl hk_dvd_n x⟩ ⟨x, hx, rfl⟩).1 :=
        dite_eq_right_of_eq_false (eq_false hx)
      have hfx : ¬ k ∣ (fwd x).val := by
        rw [hfx_val]
        exact (leafEquiv ⟨k • x, dvd_val_nsmul_of_dvd dvd_rfl hk_dvd_n x⟩ ⟨x, hx, rfl⟩).2.1
      have hmy : m • fwd x = (e₀ ⟨k • x, dvd_val_nsmul_of_dvd dvd_rfl hk_dvd_n x⟩).1 := by
        rw [hfx_val]
        exact (leafEquiv ⟨k • x, dvd_val_nsmul_of_dvd dvd_rfl hk_dvd_n x⟩ ⟨x, hx, rfl⟩).2.2
      have hw : e₀.symm ⟨m • fwd x, dvd_val_nsmul_of_dvd hk_dvd_m hk_dvd_n (fwd x)⟩ =
          ⟨k • x, dvd_val_nsmul_of_dvd dvd_rfl hk_dvd_n x⟩ :=
        (e₀.symm_apply_eq).mpr (Subtype.ext hmy)
      dsimp only [inv]
      rw [dite_eq_right_of_eq_false (eq_false hfx)]
      refine (hcast_symm _ _ hw _ ⟨fwd x, hfx, by rw [hmy]⟩ rfl).trans ?_
      have hleaf_eq : (⟨fwd x, hfx, by rw [hmy]⟩ :
          {y : ZMod n // ¬ k ∣ y.val ∧
            m • y = (e₀ ⟨k • x, dvd_val_nsmul_of_dvd dvd_rfl hk_dvd_n x⟩).1}) =
          leafEquiv ⟨k • x, dvd_val_nsmul_of_dvd dvd_rfl hk_dvd_n x⟩ ⟨x, hx, rfl⟩ :=
        Subtype.ext hfx_val
      rw [hleaf_eq, Equiv.symm_apply_apply]
  have hright : Function.RightInverse inv fwd := by
    intro y
    by_cases hy : k ∣ y.val
    · have hiy_eq : inv y = (e₀.symm ⟨y, hy⟩).1 := dite_eq_left_of_eq_true (eq_true hy)
      have hiy : k ∣ (inv y).val := hiy_eq ▸ (e₀.symm ⟨y, hy⟩).2
      have hval : (⟨inv y, hiy⟩ : S) = e₀.symm ⟨y, hy⟩ := Subtype.ext hiy_eq
      change fwd (inv y) = y
      rw [show fwd (inv y) = (e₀ ⟨inv y, hiy⟩).1 from dite_eq_left_of_eq_true (eq_true hiy),
        hval, e₀.apply_symm_apply]
    · have hiy_val : inv y =
          ((leafEquiv (e₀.symm ⟨m • y, dvd_val_nsmul_of_dvd hk_dvd_m hk_dvd_n y⟩)).symm
            ⟨y, hy, (congrArg Subtype.val (e₀.apply_symm_apply
              ⟨m • y, dvd_val_nsmul_of_dvd hk_dvd_m hk_dvd_n y⟩)).symm⟩).1 :=
        dite_eq_right_of_eq_false (eq_false hy)
      have hiy : ¬ k ∣ (inv y).val := by
        rw [hiy_val]
        exact ((leafEquiv _).symm _).2.1
      have hky : k • inv y =
          (e₀.symm ⟨m • y, dvd_val_nsmul_of_dvd hk_dvd_m hk_dvd_n y⟩).1 := by
        rw [hiy_val]
        exact ((leafEquiv _).symm _).2.2
      have hw : (⟨k • inv y, dvd_val_nsmul_of_dvd dvd_rfl hk_dvd_n (inv y)⟩ : S) =
          e₀.symm ⟨m • y, dvd_val_nsmul_of_dvd hk_dvd_m hk_dvd_n y⟩ := Subtype.ext hky
      dsimp only [fwd]
      rw [dite_eq_right_of_eq_false (eq_false hiy)]
      refine (hcast_fwd _ _ hw ⟨inv y, hiy, rfl⟩ _ hiy_val).trans ?_
      simp
  refine ⟨⟨fwd, inv, hleft, hright⟩, ?_, ?_⟩
  · change fwd 0 = 0
    have h0 : fwd 0 = (e₀ ⟨0, h0_mem⟩).1 := dite_eq_left_of_eq_true (eq_true h0_mem)
    rw [h0]
    exact he₀_zero
  · intro x
    change fwd (k • x) = m • fwd x
    have hkx : k ∣ (k • x).val := dvd_val_nsmul_of_dvd dvd_rfl hk_dvd_n x
    have hfwd_kx : fwd (k • x) = (e₀ ⟨k • x, hkx⟩).1 := dite_eq_left_of_eq_true (eq_true hkx)
    rw [hfwd_kx]
    by_cases hx : k ∣ x.val
    · have hfwd_x : fwd x = (e₀ ⟨x, hx⟩).1 := dite_eq_left_of_eq_true (eq_true hx)
      rw [hfwd_x]
      exact (he₀_comm ⟨x, hx⟩).symm
    · have hfwd_x : fwd x =
          (leafEquiv ⟨k • x, dvd_val_nsmul_of_dvd dvd_rfl hk_dvd_n x⟩ ⟨x, hx, rfl⟩).1 :=
        dite_eq_right_of_eq_false (eq_false hx)
      rw [hfwd_x]
      exact ((leafEquiv ⟨k • x, dvd_val_nsmul_of_dvd dvd_rfl hk_dvd_n x⟩
        ⟨x, hx, rfl⟩).2.2).symm

end ZMod

namespace AddGroup

/-- If `H` is a finite cyclic additive group with `1 < Nat.card H`, `1 < m`, and `m-G(H)` is
connected, then `Nonempty (mGraph H m ≃g mGraph H (Nat.gcd m (Nat.card H)))`. -/
theorem mGraph_iso_gcd_of_isAddCyclic {H : Type*} [AddCommGroup H] [Finite H] [IsAddCyclic H]
    {m : ℕ} (hcard : 1 < Nat.card H) (hm : 1 < m) (hconn : (mGraph H m).Connected) :
    Nonempty (mGraph H m ≃g mGraph H (Nat.gcd m (Nat.card H))) := by
  let n := Nat.card H
  have hn_pos : 0 < n := zero_lt_one.trans hcard
  have hm_pos : 0 < m := zero_lt_one.trans hm
  have hprime : ∀ p : ℕ, p.Prime → p ∣ n → p ∣ m :=
    (connected_mGraph_iff_forall_prime_dvd H m).mp hconn
  obtain ⟨eConj, _, heConj⟩ := ZMod.exists_equiv_nsmul_gcd_comm hm_pos hn_pos hprime
  let eGroup : ZMod n ≃+ H := zmodAddCyclicAddEquiv inferInstance
  let gIso1 : mGraph H m ≃g mGraph (ZMod n) m := AddEquiv.mGraphIso eGroup.symm m
  let gIso2 : mGraph (ZMod n) (Nat.gcd m n) ≃g mGraph (ZMod n) m :=
    SimpleGraph.Equiv.orbitGraphIso eConj (fun x ↦ heConj x)
  let gIso3 : mGraph (ZMod n) (Nat.gcd m n) ≃g mGraph H (Nat.gcd m n) :=
    AddEquiv.mGraphIso eGroup (Nat.gcd m n)
  exact ⟨gIso1.trans (gIso2.symm.trans gIso3)⟩

/-! ### Connected divisor enumeration and $n = 72$ -/

/-- The finite set of divisors `k ∣ n` such that every prime factor of `n` divides `k`, i.e.
such that `k-G(ZMod n)` is connected. -/
def connectedGcdDivisors (n : ℕ) : Finset ℕ :=
  n.divisors.filter fun k ↦ ∀ p ∈ n.primeFactors, p ∣ k

/-- Definitional expansion of `AddGroup.connectedGcdDivisors`. -/
lemma connectedGcdDivisors_def (n : ℕ) :
    connectedGcdDivisors n =
      n.divisors.filter (fun k ↦ ∀ p ∈ n.primeFactors, p ∣ k) := rfl

@[simp, grind =]
theorem mem_connectedGcdDivisors {n k : ℕ} :
    k ∈ connectedGcdDivisors n ↔ k ∣ n ∧ n ≠ 0 ∧ ∀ p : ℕ, p.Prime → p ∣ n → p ∣ k := by
  simp only [connectedGcdDivisors, Finset.mem_filter, Nat.mem_divisors, Nat.mem_primeFactors]
  constructor
  · rintro ⟨⟨hkn, hn0⟩, hpk⟩
    exact ⟨hkn, hn0, fun p hp hpn ↦ hpk p ⟨hp, hpn, hn0⟩⟩
  · rintro ⟨hkn, hn0, hpk⟩
    exact ⟨⟨hkn, hn0⟩, fun p ⟨hp, hpn, _⟩ ↦ hpk p hp hpn⟩

/-- For `0 < n`, the number of divisors `k ∣ n` in `connectedGcdDivisors n` equals
`∏ p ∈ n.primeFactors, n.factorization p`. -/
theorem card_connectedGcdDivisors {n : ℕ} (hn : 0 < n) :
    (connectedGcdDivisors n).card = ∏ p ∈ n.primeFactors, n.factorization p := by
  classical
  let P := n.primeFactors
  let B := P.pi fun p ↦ Finset.Icc 1 (n.factorization p)
  have hB_card : B.card = ∏ p ∈ P, n.factorization p := by
    rw [Finset.card_pi]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    simp [Nat.card_Icc]
  rw [← hB_card]
  refine (Finset.card_bij (fun e _ ↦ ∏ p ∈ P.attach, p.1 ^ e p.1 p.2) ?_ ?_ ?_).symm
  · intro e he
    have he_mem : ∀ p (hp : p ∈ P), 1 ≤ e p hp ∧ e p hp ≤ n.factorization p := fun p hp ↦ by
      simpa using Finset.mem_pi.mp he p hp
    rw [mem_connectedGcdDivisors]
    refine ⟨?_, hn.ne', ?_⟩
    · conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hn.ne']
      rw [Finsupp.prod, ← Finset.prod_attach (f := fun p ↦ p ^ n.factorization p)]
      exact Finset.prod_dvd_prod_of_dvd _ _ fun p _ ↦ pow_dvd_pow p.1 (he_mem p.1 p.2).2
    · intro p hp hpn
      have hpP : p ∈ P := Nat.mem_primeFactors.mpr ⟨hp, hpn, hn.ne'⟩
      have hdvd : p ^ e p hpP ∣ ∏ q ∈ P.attach, q.1 ^ e q.1 q.2 :=
        Finset.dvd_prod_of_mem _ (Finset.mem_attach P ⟨p, hpP⟩)
      exact (dvd_pow_self p (Nat.ne_of_gt (he_mem p hpP).1)).trans hdvd
  · intro e₁ _ e₂ _ hprod
    ext p hp
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hfac := congrArg (fun x : ℕ ↦ x.factorization p) hprod
    rw [Nat.factorization_prod_apply (fun q _ ↦ pow_ne_zero _
        (Nat.prime_of_mem_primeFactors q.2).ne_zero),
      Nat.factorization_prod_apply (fun q _ ↦ pow_ne_zero _
        (Nat.prime_of_mem_primeFactors q.2).ne_zero)] at hfac
    have hsum1 : (∑ q ∈ P.attach, (q.1 ^ e₁ q.1 q.2).factorization p) = e₁ p hp := by
      rw [Finset.sum_eq_single ⟨p, hp⟩]
      · simp [hprime.factorization_pow]
      · intro q _ hqp
        have hq_ne : q.1 ≠ p := fun h ↦ hqp (Subtype.ext h)
        simp [Nat.factorization_pow, (Nat.prime_of_mem_primeFactors q.2).factorization, hq_ne]
      · intro hnot
        exact False.elim (hnot (Finset.mem_attach P ⟨p, hp⟩))
    have hsum2 : (∑ q ∈ P.attach, (q.1 ^ e₂ q.1 q.2).factorization p) = e₂ p hp := by
      rw [Finset.sum_eq_single ⟨p, hp⟩]
      · simp [hprime.factorization_pow]
      · intro q _ hqp
        have hq_ne : q.1 ≠ p := fun h ↦ hqp (Subtype.ext h)
        simp [Nat.factorization_pow, (Nat.prime_of_mem_primeFactors q.2).factorization, hq_ne]
      · intro hnot
        exact False.elim (hnot (Finset.mem_attach P ⟨p, hp⟩))
    rw [hsum1, hsum2] at hfac
    exact hfac
  · intro k hk
    rw [mem_connectedGcdDivisors] at hk
    rcases hk with ⟨hkn, hn0, hk_prime⟩
    have hk0 : k ≠ 0 := by
      intro h0
      subst h0
      exact hn0 (zero_dvd_iff.mp hkn)
    refine ⟨fun p _ ↦ k.factorization p, Finset.mem_pi.mpr fun p hp ↦ ?_, ?_⟩
    · have hprime := Nat.prime_of_mem_primeFactors hp
      have hpn : p ∣ n := Nat.dvd_of_mem_primeFactors hp
      have hpk : p ∣ k := hk_prime p hprime hpn
      simp only [Finset.mem_Icc]
      exact ⟨hprime.factorization_pos_of_dvd hk0 hpk,
        (Nat.factorization_le_iff_dvd hk0 hn.ne').mpr hkn p⟩
    · have hsub : k.primeFactors ⊆ P := fun p hp ↦ by
        rw [Nat.mem_primeFactors] at hp ⊢
        exact ⟨hp.1, hp.2.1.trans hkn, hn.ne'⟩
      have hsupp : k.factorization.support ⊆ P := fun p hp ↦
        hsub (Nat.support_factorization k ▸ hp)
      conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hk0]
      rw [Finsupp.prod_of_support_subset _ hsupp _ (fun _ _ ↦ pow_zero _)]
      exact Finset.prod_attach P (fun p ↦ p ^ k.factorization p)

/-- Distinct connected divisors `k₁, k₂ ∈ connectedGcdDivisors n` produce distinct simple graphs
`mGraph (ZMod n) k₁ ≠ mGraph (ZMod n) k₂` when `1 < n`, so the number of distinct connected
`k-G(ZMod n)` graphs (`k ∣ n`) equals `∏ p ∈ n.primeFactors, n.factorization p`. -/
theorem ncard_image_mGraph_connectedGcdDivisors {n : ℕ} (hn : 1 < n) :
    (mGraph (ZMod n) '' (connectedGcdDivisors n : Set ℕ)).ncard =
      ∏ p ∈ n.primeFactors, n.factorization p := by
  have hn_pos : 0 < n := zero_lt_one.trans hn
  have : NeZero n := ⟨hn_pos.ne'⟩
  rw [Set.InjOn.ncard_image, Set.ncard_coe_finset, card_connectedGcdDivisors hn_pos]
  intro k₁ hk₁ k₂ hk₂ heq
  rw [Finset.mem_coe, mem_connectedGcdDivisors] at hk₁ hk₂
  have hk₁_pos : 0 < k₁ := Nat.pos_of_dvd_of_pos hk₁.1 hn_pos
  have hk₂_pos : 0 < k₂ := Nat.pos_of_dvd_of_pos hk₂.1 hn_pos
  have hdeg : (mGraph (ZMod n) k₁).degree 0 = (mGraph (ZMod n) k₂).degree 0 := by
    rw [← (mGraph (ZMod n) k₁).ncard_neighborSet, ← (mGraph (ZMod n) k₂).ncard_neighborSet, heq]
  rw [ZMod.degree_mGraph_zero, ZMod.degree_mGraph_zero,
    Nat.gcd_eq_left hk₁.1, Nat.gcd_eq_left hk₂.1] at hdeg
  omega

/-- For `n = 72`, the connected divisor parameters are `{6, 12, 18, 24, 36, 72}`. -/
theorem connectedGcdDivisors_72 :
    connectedGcdDivisors 72 = {6, 12, 18, 24, 36, 72} := by
  ext k
  rw [mem_connectedGcdDivisors]
  constructor
  · rintro ⟨hk72, _, hpk⟩
    have hk2 : 2 ∣ k := hpk 2 Nat.prime_two (by decide)
    have hk3 : 3 ∣ k := hpk 3 Nat.prime_three (by decide)
    have hkle : k ≤ 72 := Nat.le_of_dvd (by decide) hk72
    interval_cases k <;> simp_all
  · intro hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;>
      refine ⟨by decide, by decide, fun p hp hp72 ↦ ?_⟩ <;>
      · have hle : p ≤ 72 := Nat.le_of_dvd (by decide) hp72
        interval_cases p <;> first | (exfalso; revert hp hp72; decide) | decide

/-- For `n = 72 = 3^2 * 2^3`, there are exactly `6` distinct connected `k-G(ZMod 72)` graphs. -/
theorem card_connectedGcdDivisors_72 :
    (connectedGcdDivisors 72).card = 6 ∧
      (mGraph (ZMod 72) '' (connectedGcdDivisors 72 : Set ℕ)).ncard = 6 := by
  have h72 : (connectedGcdDivisors 72).card = 6 := by
    rw [connectedGcdDivisors_72]
    decide
  refine ⟨h72, ?_⟩
  rw [ncard_image_mGraph_connectedGcdDivisors (by decide), ← card_connectedGcdDivisors (by decide)]
  exact h72

end AddGroup

end Papers.arxiv_2601_10830
