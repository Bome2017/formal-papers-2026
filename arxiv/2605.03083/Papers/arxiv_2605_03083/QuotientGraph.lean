module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob A White, "Cyclic Sieving Phenomenon
   for Independent sets of graphs", arXiv:2605.03083 (v1), https://arxiv.org/abs/2605.03083.
   Original paper copyright (c) 2026 Jacob A White, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
   of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md. -/

public import PaperLib.Combinatorics.SimpleGraph.Covering
public import Papers.arxiv_2605_03083.Basic

import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.ModEq
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Quotient Graphs by Automorphisms, Fixed Independent Sets, and Cycle-Power Isomorphisms

This module formalizes under standard Lean axioms the quotient graph $G / \mathfrak{g}$
(`G.orbitQuotientGraph ↥(Subgroup.zpowers g)`) for a group element $\mathfrak{g}$ acting on a
simple graph $G$, the sharp orbit-quotient counting formula for $\mathfrak{g}$-fixed
$k$-independent sets, the exact cycle-power quotient isomorphism
$C_n^r / \mathfrak{g} \simeq C_{n/d}^r$, and the counterexample to the unamended quotient lemma:

1. **Automorphism quotient graph decidability**: equips the canonical quotient graph
   `G.orbitQuotientGraph ↥(Subgroup.zpowers g)` on
   `MulAction.orbitRel.Quotient ↥(Subgroup.zpowers g) V` with a scoped `DecidableRel` instance.
2. **Orbit-quotient bijection for fixed independent sets**: proves the repaired quotient lemma
   `natCard_fixedBy_indepSetSet_eq_orbitQuotientGraph`, showing that when a group acts freely
   (`IsCancelSMul`) on $V$ by graph automorphisms (`SimpleGraph.IsIsometricAction`) and every
   $\langle g \rangle$-orbit is an independent set of $G$, the number of $g$-fixed
   $k$-independent sets equals $|\mathcal{I}_{k/d}(G / g)|$ when $d \mid k$ and $0$ otherwise.
3. **Cyclic subgroups and orbit independence on $C_n^r$**: characterizes $\langle g \rangle$ in
   `Multiplicative (ZMod n)` via $\gcd(n, g) = n / \mathrm{orderOf}(g)$ and proves
   `isIndepSet_orbit_cycleGraph_graphPower`, showing that all $\langle g \rangle$-orbits in
   $C_n^r$ are independent whenever $\mathrm{orderOf}(g) = 1$ or $r < n / \mathrm{orderOf}(g)$.
4. **Minimum-representative isomorphism for $C_n^r / g$**: defines `cycleMinFin` mapping each
   orbit $C$ to its minimum representative $\min C \in \mathrm{Fin}(n / d)$, proves that it
   achieves the orbit minimum and is bijective, and constructs the graph isomorphism
   `quotientCyclePowerIso : ((cycleGraph n).graphPower r).orbitQuotientGraph (Subgroup.zpowers g)`
   `≃g (cycleGraph (n / orderOf g)).graphPower r` for all $r : \mathbb{N}$.
5. **Erratum counterexample on $C_6^2$**: proves that on $G = C_6^2$ with cyclic rotation
   $g = 2 \pmod 6$ of order $d = 3$ and $k = 3$, $|\mathcal{I}_3(C_6^2)^g| = 0$ while
   $|\mathcal{I}_1(C_6^2 / g)| = 2$.

## Main declarations

* **Automorphism quotient decidability**:
  `Papers.arxiv_2605_03083.instDecidableRelOrbitQuotientGraphAdj`.
* **Fixed independent sets and orbit independence**:
  `Papers.arxiv_2605_03083.natCard_fixedBy_indepSetSet_eq_orbitQuotientGraph`,
  `Papers.arxiv_2605_03083.isIndepSet_orbit_cycleGraph_graphPower`,
  `Papers.arxiv_2605_03083.isIndepSet_orbit_cycleGraph_graphPower_of_mul_le`,
  `Papers.arxiv_2605_03083.natCard_fixedBy_cycleGraph_graphPower_eq`.
* **Cycle-power quotient isomorphism**:
  `Papers.arxiv_2605_03083.cycleMinFin`, `Papers.arxiv_2605_03083.cycleMinFin_mk`,
  `Papers.arxiv_2605_03083.mem_orbit_cycleMinFin`,
  `Papers.arxiv_2605_03083.cycleMinFin_le_of_mem`,
  `Papers.arxiv_2605_03083.bijective_cycleMinFin`,
  `Papers.arxiv_2605_03083.quotientCyclePowerIso`,
  `Papers.arxiv_2605_03083.quotientCyclePowerIso_apply`.
* **Erratum counterexample**:
  `Papers.arxiv_2605_03083.orderOf_ofAdd_two_zmod_six`,
  `Papers.arxiv_2605_03083.natCard_fixedBy_cycleSixSquare_three`,
  `Papers.arxiv_2605_03083.natCard_quotient_cycleSixSquare_one`,
  `Papers.arxiv_2605_03083.counterexample_quotient_cycleSixSquare`.

## Source correspondence

Corresponds to `arxiv.tex`:

* Section 2, line 472 (quotient graph $G / \mathfrak{g}$): `SimpleGraph.orbitQuotientGraph`,
  `instDecidableRelOrbitQuotientGraphAdj`.
* Section 2, lines 475–480 (Lemma 5):
  `natCard_fixedBy_indepSetSet_eq_orbitQuotientGraph`,
  `isIndepSet_orbit_cycleGraph_graphPower`, `orderOf_ofAdd_two_zmod_six`,
  `natCard_fixedBy_cycleSixSquare_three`, `natCard_quotient_cycleSixSquare_one`,
  `counterexample_quotient_cycleSixSquare`.
* Section 2, lines 482–488 (Lemma 6): `cycleMinFin`,
  `mem_orbit_cycleMinFin`, `cycleMinFin_le_of_mem`, `bijective_cycleMinFin`,
  `quotientCyclePowerIso`, `quotientCyclePowerIso_apply`.

## Formalization Notes

* In `arxiv.tex` (`arXiv:2605.03083v1`), Section 2, lines 475–480, the general quotient identity
  $|\mathcal{I}_k(G)^{\mathfrak{g}}| = |\mathcal{I}_{k/d}(G / \mathfrak{g})|$ (for $d \mid k$)
  omits the hypothesis that each $\langle \mathfrak{g} \rangle$-orbit on $V(G)$ is an independent
  set of $G$. Without this hypothesis, a cycle $C$ of $\mathfrak{g}$ containing an edge of $G$
  still forms a singleton independent set $\{C\} \in \mathcal{I}_1(G / \mathfrak{g})$, whereas $C$
  itself is not independent in $G$. As formalized in `counterexample_quotient_cycleSixSquare`,
  for $G = C_6^2$, $\mathfrak{g} = 2 \pmod 6$ of order $d = 3$, and $k = 3 \le |V(G)|$, both
  $\langle \mathfrak{g} \rangle$-orbits $\{0, 2, 4\}$ and $\{1, 3, 5\}$ are triangles in $C_6^2$,
  giving $|\mathcal{I}_3(C_6^2)^{\mathfrak{g}}| = 0 \neq 2 = |\mathcal{I}_1(C_6^2 / \mathfrak{g})|$.
  In the cycle-power application (`natCard_fixedBy_cycleGraph_graphPower_eq`), orbit independence
  holds whenever $d = 1$ or $r < n / d$ (`isIndepSet_orbit_cycleGraph_graphPower`).
-/

@[expose] public section

namespace Papers.arxiv_2605_03083

/-! ### 1. Automorphism Quotient Simple Graph $G / g$ -/

/-- Adjacency in `G.orbitQuotientGraph Γ` is decidable when `V` is a `Fintype`, quotient
equality is decidable, and `G.Adj` is decidable. -/
scoped instance instDecidableRelOrbitQuotientGraphAdj {V Γ : Type*} [Fintype V] [Group Γ]
    [MulAction Γ V] (G : SimpleGraph V)
    [DecidableEq (MulAction.orbitRel.Quotient Γ V)] [DecidableRel G.Adj] :
    DecidableRel (G.orbitQuotientGraph Γ).Adj :=
  fun C C' ↦
    decidable_of_iff
      (C ≠ C' ∧ ∃ u v : V,
        SimpleGraph.orbitQuotientMk Γ u = C ∧ SimpleGraph.orbitQuotientMk Γ v = C' ∧ G.Adj u v)
      (by rw [SimpleGraph.orbitQuotientGraph_adj_def])

/-! ### 2. Orbit-Quotient Bijection for Fixed Independent Sets -/

/-- Repaired orbit-quotient counting formula for $g$-fixed $k$-independent sets: if `Γ` acts freely
(`IsCancelSMul`) on a finite vertex type `V` by graph automorphisms (`G.IsIsometricAction Γ`),
`g : Γ` has positive order `d`, and every $\langle g \rangle$-orbit on `V` is an independent set
of `G`, then the number of $g$-fixed $k$-independent sets of `G` equals
$|\mathcal{I}_{k / d}(G / \langle g \rangle)|$ when `d ∣ k` and `0` otherwise. -/
theorem natCard_fixedBy_indepSetSet_eq_orbitQuotientGraph {V Γ : Type*} [Finite V]
    [Group Γ] [MulAction Γ V] [IsCancelSMul Γ V] {G : SimpleGraph V} [G.IsIsometricAction Γ]
    {g : Γ} {d : ℕ} (hd : 0 < d) (hord : orderOf g = d)
    (horb : ∀ v : V, G.IsIndepSet (MulAction.orbit (Subgroup.zpowers g) v)) (k : ℕ) :
    Nat.card (MulAction.fixedBy ↥(G.indepSetSet k) g) =
      if d ∣ k then
        Nat.card ↥((G.orbitQuotientGraph ↥(Subgroup.zpowers g)).indepSetSet (k / d))
      else 0 := by
  classical
  have _ := Fintype.ofFinite V
  let H : Subgroup Γ := Subgroup.zpowers g
  let Ω := MulAction.orbitRel.Quotient H V
  have _ := Fintype.ofFinite Ω
  let π : V → Ω := SimpleGraph.orbitQuotientMk H
  let fiber : Ω → Finset V := fun C ↦ Finset.univ.filter fun v ↦ π v = C
  have hfiber_disj : ∀ U : Finset Ω, Set.PairwiseDisjoint (U : Set Ω) fiber := by
    intro U C₁ _ C₂ _ hne
    change Disjoint (fiber C₁) (fiber C₂)
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hv₁ hv₂
    exact hne (hv₁.symm.trans hv₂)
  have hfiber_card : ∀ C : Ω, (fiber C).card = d := by
    intro C
    let x := Quotient.out C
    have hx : π x = C := Quotient.out_eq' C
    have hset : (fiber C : Set V) = MulAction.orbit H x := by
      ext v
      simp only [Finset.mem_coe, fiber, Finset.mem_filter, Finset.mem_univ, true_and, ← hx, π]
      rw [SimpleGraph.orbitQuotientMk_eq_iff]
      rfl
    have hcard : Nat.card ↥(fiber C) = Nat.card (MulAction.orbit H x) :=
      Nat.card_congr (Set.equivOfEq hset)
    rw [natCard_orbit_zpowers_of_isCancelSMul g x, hord] at hcard
    simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using hcard
  have hsat :
      ∀ S : ↥(G.indepSetSet k),
        g • S = S → S.1 = (S.1.image π).biUnion fiber := by
    intro S hS
    have hstab : H ≤ MulAction.stabilizer Γ S := Subgroup.zpowers_le.mpr hS
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_image, fiber, Finset.mem_filter, Finset.mem_univ,
      true_and]
    constructor
    · intro hv
      exact ⟨π v, ⟨v, hv, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨w, hw, rfl⟩, hvw⟩
      rcases SimpleGraph.orbitQuotientMk_eq_iff.mp hvw with ⟨h, rfl⟩
      have hhS : (h : Γ) • S = S := hstab h.2
      have hmem : (h : Γ) • w ∈ ((h : Γ) • S).1 :=
        (smul_mem_smul_indepSetSet_iff (h : Γ) S w).mpr hw
      rwa [hhS] at hmem
  by_cases hdk : d ∣ k
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hdk h]
    let e :
        MulAction.fixedBy ↥(G.indepSetSet k) g ≃
          ↥((G.orbitQuotientGraph H).indepSetSet (k / d)) :=
      { toFun := fun ⟨S, hS⟩ ↦
          ⟨S.1.image π,
            ⟨by
              intro C₁ hC₁ C₂ hC₂ hne hadj
              rcases Finset.mem_image.mp hC₁ with ⟨u₀, hu₀, rfl⟩
              rcases Finset.mem_image.mp hC₂ with ⟨v₀, hv₀, rfl⟩
              rw [SimpleGraph.orbitQuotientGraph_adj_def] at hadj
              rcases hadj with ⟨_, u, v, hu, hv, huv⟩
              have hstab : H ≤ MulAction.stabilizer Γ S := Subgroup.zpowers_le.mpr hS
              have huS : u ∈ S.1 := by
                rcases SimpleGraph.orbitQuotientMk_eq_iff.mp hu with ⟨h₁, rfl⟩
                have hmem := (smul_mem_smul_indepSetSet_iff (h₁ : Γ) S u₀).mpr hu₀
                rwa [hstab h₁.2] at hmem
              have hvS : v ∈ S.1 := by
                rcases SimpleGraph.orbitQuotientMk_eq_iff.mp hv with ⟨h₂, rfl⟩
                have hmem := (smul_mem_smul_indepSetSet_iff (h₂ : Γ) S v₀).mpr hv₀
                rwa [hstab h₂.2] at hmem
              have huv_ne : u ≠ v := fun heq ↦ hne (by rw [← hu, ← hv, heq])
              exact S.2.isIndepSet huS hvS huv_ne huv,
            by
              have hS_eq := hsat S hS
              have hc := congrArg Finset.card hS_eq
              rw [S.2.card_eq, Finset.card_biUnion (hfiber_disj (S.1.image π))] at hc
              have hmul : (S.1.image π).card * d = k := by
                simpa [hfiber_card] using hc.symm
              exact Nat.eq_div_of_mul_eq_left hd.ne' hmul⟩⟩
        invFun := fun T ↦
          ⟨⟨T.1.biUnion fiber,
            ⟨by
              intro u hu v hv huv_ne hadj
              rcases Finset.mem_biUnion.mp hu with ⟨C₁, hC₁, hu₁⟩
              rcases Finset.mem_biUnion.mp hv with ⟨C₂, hC₂, hv₂⟩
              simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hu₁ hv₂
              rcases eq_or_ne C₁ C₂ with rfl | hne
              · have horb_mem : u ∈ MulAction.orbit H v := by
                  rcases SimpleGraph.orbitQuotientMk_eq_iff.mp (hu₁.trans hv₂.symm) with ⟨h, rfl⟩
                  exact ⟨h, rfl⟩
                exact horb v horb_mem (MulAction.mem_orbit_self v) huv_ne hadj
              · exact T.2.isIndepSet hC₁ hC₂ hne
                  ((SimpleGraph.orbitQuotientGraph_adj_def G H C₁ C₂).mpr
                    ⟨hne, u, v, hu₁, hv₂, hadj⟩),
            by
              rw [Finset.card_biUnion (hfiber_disj T.1)]
              have hTc : T.1.card = k / d := T.2.card_eq
              simpa [hfiber_card, hTc] using Nat.div_mul_cancel hdk⟩⟩,
            by
              apply Subtype.ext
              ext v
              simp only [mem_smul_indepSetSet_iff, Finset.mem_biUnion, fiber, Finset.mem_filter,
                Finset.mem_univ, true_and]
              have hginv : π (g⁻¹ • v) = π v :=
                SimpleGraph.orbitQuotientMk_smul
                  (⟨g⁻¹, Subgroup.inv_mem _ (Subgroup.mem_zpowers g)⟩ : H) v
              simp [hginv]⟩
        left_inv := fun ⟨S, hS⟩ ↦ by
          apply Subtype.ext
          apply Subtype.ext
          exact (hsat S hS).symm
        right_inv := fun T ↦ by
          apply Subtype.ext
          ext C
          simp only [Finset.mem_image, Finset.mem_biUnion, fiber, Finset.mem_filter,
            Finset.mem_univ, true_and]
          constructor
          · rintro ⟨v, ⟨C', hC', hv'⟩, rfl⟩
            rwa [hv']
          · intro hC
            exact ⟨Quotient.out C, ⟨C, hC, Quotient.out_eq' C⟩, Quotient.out_eq' C⟩ }
    exact Nat.card_congr e
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hdk]
    suffices IsEmpty (MulAction.fixedBy ↥(G.indepSetSet k) g) by simp
    refine ⟨fun ⟨S, hS⟩ ↦ ?_⟩
    have hS_eq := hsat S hS
    have hc := congrArg Finset.card hS_eq
    rw [S.2.card_eq, Finset.card_biUnion (hfiber_disj (S.1.image π))] at hc
    have hdvd : d ∣ k := ⟨(S.1.image π).card, by simpa [hfiber_card, mul_comm] using hc⟩
    exact hdk hdvd

/-! ### 3. Cyclic Subgroups and Orbit Independence on $C_n^r$ -/

private lemma orderOf_multiplicative_zmod {n : ℕ} [NeZero n] (g : Multiplicative (ZMod n)) :
    orderOf g = n / Nat.gcd n (Multiplicative.toAdd g).val := by
  have hg : g = Multiplicative.ofAdd (((Multiplicative.toAdd g).val : ℕ) : ZMod n) := by
    apply Multiplicative.toAdd.injective
    exact (ZMod.natCast_zmod_val (Multiplicative.toAdd g)).symm
  conv_lhs => rw [hg]
  rw [orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_coe _ (NeZero.ne n)]

private lemma div_orderOf_eq_gcd {n : ℕ} [NeZero n] (g : Multiplicative (ZMod n)) :
    n / orderOf g = Nat.gcd n (Multiplicative.toAdd g).val := by
  have hn : 0 < n := NeZero.pos n
  have hg : 0 < Nat.gcd n (Multiplicative.toAdd g).val := Nat.gcd_pos_of_pos_left _ hn
  have hord_pos : 0 < orderOf g := orderOf_pos g
  rw [orderOf_multiplicative_zmod] at hord_pos ⊢
  apply Nat.eq_of_mul_eq_mul_left hord_pos
  rw [Nat.mul_div_cancel' (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left n _)), mul_comm,
    Nat.mul_div_cancel' (Nat.gcd_dvd_left n _)]

private lemma div_orderOf_pos {n : ℕ} [NeZero n] (g : Multiplicative (ZMod n)) :
    0 < n / orderOf g := by
  rw [div_orderOf_eq_gcd]
  exact Nat.gcd_pos_of_pos_left _ (NeZero.pos n)

private lemma div_orderOf_dvd {n : ℕ} [NeZero n] (g : Multiplicative (ZMod n)) :
    n / orderOf g ∣ n := by
  rw [div_orderOf_eq_gcd]
  exact Nat.gcd_dvd_left n _

private lemma mem_zpowers_multiplicative_zmod_iff {n : ℕ} [NeZero n]
    (g h : Multiplicative (ZMod n)) :
    h ∈ Subgroup.zpowers g ↔ (n / orderOf g) ∣ (Multiplicative.toAdd h).val := by
  rw [div_orderOf_eq_gcd]
  set q := Nat.gcd n (Multiplicative.toAdd g).val
  set a := (Multiplicative.toAdd g).val
  set b := (Multiplicative.toAdd h).val
  have hga : (a : ZMod n) = Multiplicative.toAdd g := ZMod.natCast_zmod_val _
  have hhb : (b : ZMod n) = Multiplicative.toAdd h := ZMod.natCast_zmod_val _
  constructor
  · rintro ⟨k, rfl⟩
    have hpow : (b : ZMod n) = (k : ZMod n) * (a : ZMod n) := by
      rw [hhb, toAdd_zpow, zsmul_eq_mul, ← hga]
    have hdvd_z : (n : ℤ) ∣ (b : ℤ) - k * (a : ℤ) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [hpow, sub_self]
    rcases hdvd_z with ⟨m, hm⟩
    have hqn : (q : ℤ) ∣ (n : ℤ) := Int.ofNat_dvd.mpr (Nat.gcd_dvd_left n a)
    have hqa : (q : ℤ) ∣ (a : ℤ) := Int.ofNat_dvd.mpr (Nat.gcd_dvd_right n a)
    have hqb : (q : ℤ) ∣ (b : ℤ) := by
      have hb_eq : (b : ℤ) = (n : ℤ) * m + k * (a : ℤ) := by linarith
      rw [hb_eq]
      exact dvd_add (dvd_mul_of_dvd_left hqn m) (dvd_mul_of_dvd_right hqa k)
    exact Int.ofNat_dvd.mp hqb
  · rintro ⟨t, ht⟩
    have hbez := Nat.gcd_eq_gcd_ab n a
    let k : ℤ := Nat.gcdB n a * (t : ℤ)
    refine ⟨k, ?_⟩
    apply Multiplicative.toAdd.injective
    rw [toAdd_zpow, zsmul_eq_mul, ← hga, ← hhb]
    have hb_z : (b : ℤ) = (n : ℤ) * (Nat.gcdA n a * (t : ℤ)) + k * (a : ℤ) := by
      have hb' : (b : ℤ) = (q : ℤ) * (t : ℤ) := by exact_mod_cast ht
      rw [hb', show (q : ℤ) = (n : ℤ) * Nat.gcdA n a + (a : ℤ) * Nat.gcdB n a from hbez]
      dsimp only [k]
      ring
    have hmod :
        ((b : ℤ) : ZMod n) =
          (((n : ℤ) * (Nat.gcdA n a * (t : ℤ)) + k * (a : ℤ) : ℤ) : ZMod n) := by
      rw [hb_z]
    push_cast at hmod
    simpa [ZMod.natCast_self, zero_mul, zero_add] using hmod.symm

private lemma dvd_fin_sub_val_iff_mod_eq {n q : ℕ} [NeZero n] (hq_pos : 0 < q) (hq : q ∣ n)
    (u v : Fin n) :
    q ∣ (v - u).val ↔ u.val % q = v.val % q := by
  have : NeZero q := ⟨hq_pos.ne'⟩
  have hcast : ((v - u).val : ZMod q) = (v.val : ZMod q) - (u.val : ZMod q) := by
    have hv_eq : ((v - u).val + u.val) % n = v.val := by
      rw [← Fin.val_add, sub_add_cancel]
    have hv_mod : ((v - u).val + u.val) % q = v.val % q := by
      rw [← Nat.mod_mod_of_dvd ((v - u).val + u.val) hq, hv_eq]
    have hz : (((v - u).val + u.val : ℕ) : ZMod q) = ((v.val : ℕ) : ZMod q) := by
      rw [ZMod.natCast_eq_natCast_iff]
      exact hv_mod
    push_cast at hz
    exact eq_sub_of_add_eq hz
  rw [← ZMod.natCast_eq_zero_iff, hcast, sub_eq_zero, ZMod.natCast_eq_natCast_iff]
  change (v.val % q = u.val % q) ↔ u.val % q = v.val % q
  exact eq_comm

private lemma orbitRel_zpowers_fin_iff {n : ℕ} [NeZero n] (g : Multiplicative (ZMod n))
    (u v : Fin n) :
    (⟦u⟧ : MulAction.orbitRel.Quotient (Subgroup.zpowers g) (Fin n)) = ⟦v⟧ ↔
      u.val % (n / orderOf g) = v.val % (n / orderOf g) := by
  have hq_pos : 0 < n / orderOf g := div_orderOf_pos g
  have hq_dvd : n / orderOf g ∣ n := div_orderOf_dvd g
  rw [eq_comm (a := u.val % (n / orderOf g)),
    ← dvd_fin_sub_val_iff_mod_eq hq_pos hq_dvd v u, Quotient.eq'',
    MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨⟨h, hh⟩, hhv⟩
    have hsub : ((h : Multiplicative (ZMod n)) • v - v).val = (Multiplicative.toAdd h).val := by
      rw [smul_fin_eq_add, add_sub_cancel_left]
    have hhv' : (h : Multiplicative (ZMod n)) • v = u := hhv
    rw [← hhv', hsub]
    exact (mem_zpowers_multiplicative_zmod_iff g h).mp hh
  · intro hdvd
    let h : Multiplicative (ZMod n) := Multiplicative.ofAdd ((u - v).val : ZMod n)
    have hval : (Multiplicative.toAdd h).val = (u - v).val := by
      change ((u - v).val : ZMod n).val = (u - v).val
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (u - v).isLt]
    have hh : h ∈ Subgroup.zpowers g := (mem_zpowers_multiplicative_zmod_iff g h).mpr (hval ▸ hdvd)
    refine ⟨⟨h, hh⟩, ?_⟩
    change (h : Multiplicative (ZMod n)) • v = u
    rw [smul_fin_eq_add]
    have hc : ⟨(Multiplicative.toAdd h).val, ZMod.val_lt (Multiplicative.toAdd h)⟩ = u - v :=
      Fin.ext hval
    rw [hc, add_sub_cancel]

/-- Orbit-independence criterion for powers of cycles: if `r < n / orderOf g` whenever
`1 < orderOf g` (in particular whenever `orderOf g = 1` or `(r + 1) * orderOf g ≤ n`), then every
$\langle g \rangle$-orbit on `Fin n` is an independent set of
`(SimpleGraph.cycleGraph n).graphPower r`. -/
theorem isIndepSet_orbit_cycleGraph_graphPower {n : ℕ} [NeZero n] (r : ℕ)
    (g : Multiplicative (ZMod n)) (h : 1 < orderOf g → r < n / orderOf g) :
    ∀ v : Fin n,
      ((SimpleGraph.cycleGraph n).graphPower r).IsIndepSet
        (MulAction.orbit (Subgroup.zpowers g) v) := by
  intro v x hx y hy hne hadj
  have hx_q : (⟦x⟧ : MulAction.orbitRel.Quotient (Subgroup.zpowers g) (Fin n)) = ⟦v⟧ := by
    rw [Quotient.eq'']
    exact hx
  have hy_q : (⟦y⟧ : MulAction.orbitRel.Quotient (Subgroup.zpowers g) (Fin n)) = ⟦v⟧ := by
    rw [Quotient.eq'']
    exact hy
  have hxy_q : (⟦x⟧ : MulAction.orbitRel.Quotient (Subgroup.zpowers g) (Fin n)) = ⟦y⟧ :=
    hx_q.trans hy_q.symm
  have hmod : x.val % (n / orderOf g) = y.val % (n / orderOf g) :=
    (orbitRel_zpowers_fin_iff g x y).mp hxy_q
  by_cases hord : orderOf g = 1
  · have hxn : x.val % n = y.val % n := by simpa [hord] using hmod
    rw [Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt y.isLt] at hxn
    exact hne (Fin.ext hxn)
  · have hord_gt : 1 < orderOf g := by
      have := orderOf_pos g
      omega
    have hr : r < n / orderOf g := h hord_gt
    have hq_pos : 0 < n / orderOf g := div_orderOf_pos g
    have hq_dvd : n / orderOf g ∣ n := div_orderOf_dvd g
    have hdvd1 : n / orderOf g ∣ (y - x).val :=
      (dvd_fin_sub_val_iff_mod_eq hq_pos hq_dvd x y).mpr hmod
    have hdvd2 : n / orderOf g ∣ (x - y).val :=
      (dvd_fin_sub_val_iff_mod_eq hq_pos hq_dvd y x).mpr hmod.symm
    have hpos1 : 0 < (y - x).val :=
      Nat.pos_of_ne_zero fun h0 ↦ hne (sub_eq_zero.mp (Fin.ext h0)).symm
    have hpos2 : 0 < (x - y).val :=
      Nat.pos_of_ne_zero fun h0 ↦ hne (sub_eq_zero.mp (Fin.ext h0))
    have hle1 : n / orderOf g ≤ (y - x).val := Nat.le_of_dvd hpos1 hdvd1
    have hle2 : n / orderOf g ≤ (x - y).val := Nat.le_of_dvd hpos2 hdvd2
    have hdist_ge : n / orderOf g ≤ SimpleGraph.cycleDist n x y := by
      rw [SimpleGraph.cycleDist_def]
      exact le_min hle1 hle2
    have hdist_le : SimpleGraph.cycleDist n x y ≤ r :=
      (SimpleGraph.cycleGraph_graphPower_adj_iff.mp hadj).2
    omega

/-- Convenient form of `isIndepSet_orbit_cycleGraph_graphPower` under the hypothesis
`orderOf g = 1 ∨ (r + 1) * orderOf g ≤ n`. -/
theorem isIndepSet_orbit_cycleGraph_graphPower_of_mul_le {n : ℕ} [NeZero n] (r : ℕ)
    (g : Multiplicative (ZMod n)) (h : orderOf g = 1 ∨ (r + 1) * orderOf g ≤ n) :
    ∀ v : Fin n,
      ((SimpleGraph.cycleGraph n).graphPower r).IsIndepSet
        (MulAction.orbit (Subgroup.zpowers g) v) := by
  refine isIndepSet_orbit_cycleGraph_graphPower r g fun hgt ↦ ?_
  rcases h with h1 | hle
  · omega
  · have hpos : 0 < orderOf g := by omega
    have hle_div : r + 1 ≤ n / orderOf g := (Nat.le_div_iff_mul_le hpos).mpr hle
    omega

/-! ### 4. Minimum-Representative Isomorphism for Cycle-Power Quotients -/

/-- Map sending each $\langle g \rangle$-orbit `C` on `Fin n` to its canonical representative in
`Fin (n / orderOf g)`, realized as the minimum residue `v.val % (n / orderOf g)`. -/
noncomputable def cycleMinFin {n : ℕ} [NeZero n] (g : Multiplicative (ZMod n))
    (C : MulAction.orbitRel.Quotient (Subgroup.zpowers g) (Fin n)) :
    Fin (n / orderOf g) :=
  Quotient.liftOn' C
    (fun v : Fin n ↦ ⟨v.val % (n / orderOf g), by exact Nat.mod_lt _ (div_orderOf_pos g)⟩)
    (fun u v huv ↦ by
      exact Fin.ext <| (orbitRel_zpowers_fin_iff g u v).mp (Quotient.sound' huv))

/-- Evaluation of `cycleMinFin g` on a quotient class `⟦v⟧`. -/
lemma cycleMinFin_mk {n : ℕ} [NeZero n] (g : Multiplicative (ZMod n)) (v : Fin n) :
    (cycleMinFin g (⟦v⟧ : MulAction.orbitRel.Quotient (Subgroup.zpowers g) (Fin n))).val =
      v.val % (n / orderOf g) :=
  rfl

/-- Every $\langle g \rangle$-orbit `C` on `Fin n` contains a vertex whose value equals
`(cycleMinFin g C).val`. -/
theorem mem_orbit_cycleMinFin {n : ℕ} [NeZero n] (g : Multiplicative (ZMod n))
    (C : MulAction.orbitRel.Quotient (Subgroup.zpowers g) (Fin n)) :
    ∃ u : Fin n,
      (⟦u⟧ : MulAction.orbitRel.Quotient (Subgroup.zpowers g) (Fin n)) = C ∧
        u.val = (cycleMinFin g C).val := by
  induction C using Quotient.inductionOn' with
  | h v =>
    have hq_lt : v.val % (n / orderOf g) < n :=
      Nat.lt_of_lt_of_le (Nat.mod_lt _ (div_orderOf_pos g)) (Nat.div_le_self n _)
    refine ⟨⟨v.val % (n / orderOf g), hq_lt⟩, ?_, ?_⟩
    · rw [orbitRel_zpowers_fin_iff, Nat.mod_mod]
    · rfl

/-- For every vertex `u` in the orbit `C`, `(cycleMinFin g C).val ≤ u.val`, so `cycleMinFin g C`
equals the minimum element of `C`. -/
theorem cycleMinFin_le_of_mem {n : ℕ} [NeZero n] (g : Multiplicative (ZMod n))
    (C : MulAction.orbitRel.Quotient (Subgroup.zpowers g) (Fin n)) :
    ∀ u : Fin n,
      (⟦u⟧ : MulAction.orbitRel.Quotient (Subgroup.zpowers g) (Fin n)) = C →
        (cycleMinFin g C).val ≤ u.val := by
  intro u hu
  rw [← hu, cycleMinFin_mk]
  exact Nat.mod_le _ _

/-- `cycleMinFin g` is a bijection from $\langle g \rangle$-orbits on `Fin n` to
`Fin (n / orderOf g)`. -/
theorem bijective_cycleMinFin {n : ℕ} [NeZero n] (g : Multiplicative (ZMod n)) :
    Function.Bijective (cycleMinFin g) := by
  constructor
  · intro C₁ C₂ heq
    induction C₁ using Quotient.inductionOn' with
    | h u =>
      induction C₂ using Quotient.inductionOn' with
      | h v =>
        rw [orbitRel_zpowers_fin_iff]
        exact congrArg Fin.val heq
  · intro y
    have hy_lt : y.val < n := Nat.lt_of_lt_of_le y.isLt (Nat.div_le_self n _)
    refine ⟨⟦⟨y.val, hy_lt⟩⟧, Fin.ext ?_⟩
    rw [cycleMinFin_mk]
    exact Nat.mod_eq_of_lt y.isLt

private lemma fin_sub_mod_eq {n : ℕ} [NeZero n] (g : Multiplicative (ZMod n)) (u v : Fin n) :
    (v - u).val % (n / orderOf g) =
      (cycleMinFin g (⟦v⟧ : MulAction.orbitRel.Quotient (Subgroup.zpowers g) (Fin n)) -
        cycleMinFin g (⟦u⟧ : MulAction.orbitRel.Quotient (Subgroup.zpowers g) (Fin n))).val := by
  let q := n / orderOf g
  have hq_pos : 0 < q := div_orderOf_pos g
  have hq_dvd : q ∣ n := div_orderOf_dvd g
  have : NeZero q := ⟨hq_pos.ne'⟩
  let a : Fin q := cycleMinFin g (⟦u⟧ : MulAction.orbitRel.Quotient (Subgroup.zpowers g) (Fin n))
  let b : Fin q := cycleMinFin g (⟦v⟧ : MulAction.orbitRel.Quotient (Subgroup.zpowers g) (Fin n))
  have h1 : (((v - u).val % q : ℕ) : ZMod q) + (u.val : ZMod q) = (v.val : ZMod q) := by
    have hmod : ((v - u).val % q + u.val) % q = v.val % q := by
      have hv_eq : ((v - u).val + u.val) % n = v.val := by
        rw [← Fin.val_add, sub_add_cancel]
      rw [Nat.mod_add_mod, ← Nat.mod_mod_of_dvd ((v - u).val + u.val) hq_dvd, hv_eq]
    have hz : ((((v - u).val % q + u.val : ℕ) : ZMod q)) = ((v.val : ℕ) : ZMod q) :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
    simpa [Nat.cast_add] using hz
  have h2 : (((b - a).val : ℕ) : ZMod q) + (u.val : ZMod q) = (v.val : ZMod q) := by
    have hmod : ((b - a).val + u.val) % q = v.val % q := by
      have ha : a.val = u.val % q := rfl
      have hb : b.val = v.val % q := rfl
      have hba : ((b - a).val + a.val) % q = b.val := by
        rw [← Fin.val_add, sub_add_cancel]
      rw [← Nat.add_mod_mod]
      calc
        ((b - a).val + u.val % q) % q = ((b - a).val + a.val) % q := by rw [ha]
        _ = b.val := hba
        _ = v.val % q := hb
    have hz : ((((b - a).val + u.val : ℕ) : ZMod q)) = ((v.val : ℕ) : ZMod q) :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
    simpa [Nat.cast_add] using hz
  have hz_eq : (((v - u).val % q : ℕ) : ZMod q) = (((b - a).val : ℕ) : ZMod q) :=
    add_right_cancel (h1.trans h2.symm)
  have hmod_eq : ((v - u).val % q) % q = (b - a).val % q :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mp hz_eq
  rw [Nat.mod_eq_of_lt (Nat.mod_lt _ hq_pos), Nat.mod_eq_of_lt (b - a).isLt] at hmod_eq
  exact hmod_eq

private lemma exists_lift_sub_val_eq {n : ℕ} [NeZero n] (g : Multiplicative (ZMod n))
    (i j : Fin (n / orderOf g)) :
    ∃ u v : Fin n,
      cycleMinFin g (⟦u⟧ : MulAction.orbitRel.Quotient (Subgroup.zpowers g) (Fin n)) = i ∧
        cycleMinFin g (⟦v⟧ : MulAction.orbitRel.Quotient (Subgroup.zpowers g) (Fin n)) = j ∧
        (v - u).val = (j - i).val := by
  let q := n / orderOf g
  have hq_pos : 0 < q := div_orderOf_pos g
  have hq_dvd : q ∣ n := div_orderOf_dvd g
  have hi_lt : i.val < n := Nat.lt_of_lt_of_le i.isLt (Nat.div_le_self n _)
  let u : Fin n := ⟨i.val, hi_lt⟩
  have hu :
      cycleMinFin g (⟦u⟧ : MulAction.orbitRel.Quotient (Subgroup.zpowers g) (Fin n)) = i := by
    apply Fin.ext
    rw [cycleMinFin_mk]
    exact Nat.mod_eq_of_lt i.isLt
  by_cases hij : i.val ≤ j.val
  · have hj_lt : j.val < n := Nat.lt_of_lt_of_le j.isLt (Nat.div_le_self n _)
    let v : Fin n := ⟨j.val, hj_lt⟩
    refine ⟨u, v, hu, Fin.ext (by rw [cycleMinFin_mk]; exact Nat.mod_eq_of_lt j.isLt), ?_⟩
    have huv : u ≤ v := Fin.le_iff_val_le_val.mpr hij
    have hij' : i ≤ j := Fin.le_iff_val_le_val.mpr hij
    rw [Fin.coe_sub_iff_le.mpr huv, Fin.coe_sub_iff_le.mpr hij']
  · have hji : j < i := Fin.lt_def.mpr (by omega)
    by_cases hqn : q = n
    · have hj_lt : j.val < n := Nat.lt_of_lt_of_le j.isLt (Nat.div_le_self n _)
      let v : Fin n := ⟨j.val, hj_lt⟩
      refine ⟨u, v, hu, Fin.ext (by rw [cycleMinFin_mk]; exact Nat.mod_eq_of_lt j.isLt), ?_⟩
      have hvu : v < u := Fin.lt_def.mpr (by omega)
      have hqn' : n / orderOf g = n := hqn
      rw [Fin.coe_sub_iff_lt.mpr hvu, Fin.coe_sub_iff_lt.mpr hji]
      dsimp [u, v]
      omega
    · obtain ⟨k, hk⟩ := hq_dvd
      have hk2 : 2 ≤ k := by
        by_contra hklt
        have hk_le : k ≤ 1 := by omega
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk_le with rfl | rfl
        · have hn0 : n = 0 := by simpa using hk
          exact NeZero.ne n hn0
        · exact hqn (by simpa using hk.symm)
      have h2q : 2 * q ≤ n := by
        calc
          2 * q = q * 2 := Nat.mul_comm 2 q
          _ ≤ q * k := Nat.mul_le_mul_left q hk2
          _ = n := hk.symm
      have hjq_lt : q + j.val < n := by
        have := j.isLt
        dsimp only [q] at this ⊢
        omega
      let v : Fin n := ⟨q + j.val, hjq_lt⟩
      refine ⟨u, v, hu, Fin.ext ?_, ?_⟩
      · rw [cycleMinFin_mk]
        change (q + j.val) % q = j.val
        rw [Nat.add_mod_left, Nat.mod_eq_of_lt j.isLt]
      · have huv : u ≤ v := Fin.le_iff_val_le_val.mpr (by dsimp [u, v]; omega)
        rw [Fin.coe_sub_iff_le.mpr huv, Fin.coe_sub_iff_lt.mpr hji]

/-- Graph isomorphism $C_n^r / g \simeq C_{n / d}^r$ induced by `cycleMinFin g` for every
`r : ℕ`, where $d = \mathrm{orderOf}(g)$. -/
noncomputable def quotientCyclePowerIso {n : ℕ} [NeZero n] (r : ℕ)
    (g : Multiplicative (ZMod n)) :
    ((SimpleGraph.cycleGraph n).graphPower r).orbitQuotientGraph ↥(Subgroup.zpowers g) ≃g
      (SimpleGraph.cycleGraph (n / orderOf g)).graphPower r :=
  { Equiv.ofBijective (cycleMinFin g) (by exact bijective_cycleMinFin g) with
    map_rel_iff' := by
      intro C C'
      induction C using Quotient.inductionOn' with
      | h u₀ =>
        induction C' using Quotient.inductionOn' with
        | h v₀ =>
          set i :=
            cycleMinFin g (⟦u₀⟧ : MulAction.orbitRel.Quotient (Subgroup.zpowers g) (Fin n))
          set j :=
            cycleMinFin g (⟦v₀⟧ : MulAction.orbitRel.Quotient (Subgroup.zpowers g) (Fin n))
          change
            ((SimpleGraph.cycleGraph (n / orderOf g)).graphPower r).Adj i j ↔
              (((SimpleGraph.cycleGraph n).graphPower r).orbitQuotientGraph
                ↥(Subgroup.zpowers g)).Adj ⟦u₀⟧ ⟦v₀⟧
          rw [SimpleGraph.cycleGraph_graphPower_adj_iff, SimpleGraph.orbitQuotientGraph_adj_def]
          have hne_iff :
              i ≠ j ↔
                (⟦u₀⟧ : MulAction.orbitRel.Quotient (Subgroup.zpowers g) (Fin n)) ≠ ⟦v₀⟧ := by
            change cycleMinFin g ⟦u₀⟧ ≠ cycleMinFin g ⟦v₀⟧ ↔ ⟦u₀⟧ ≠ ⟦v₀⟧
            exact (bijective_cycleMinFin g).1.ne_iff
          rw [hne_iff]
          refine and_congr_right fun hne ↦ ?_
          constructor
          · intro hdist
            rw [SimpleGraph.cycleDist_def, min_le_iff] at hdist
            rcases hdist with hji | hij
            · obtain ⟨u, v, hu, hv, hsub⟩ := exists_lift_sub_val_eq g i j
              have hu_eq :
                  (⟦u⟧ : MulAction.orbitRel.Quotient (Subgroup.zpowers g) (Fin n)) = ⟦u₀⟧ :=
                (bijective_cycleMinFin g).1 hu
              have hv_eq :
                  (⟦v⟧ : MulAction.orbitRel.Quotient (Subgroup.zpowers g) (Fin n)) = ⟦v₀⟧ :=
                (bijective_cycleMinFin g).1 hv
              have huv_ne : u ≠ v := fun heq ↦ hne (by rw [← hu_eq, ← hv_eq, heq])
              refine ⟨u, v, hu_eq, hv_eq,
                SimpleGraph.cycleGraph_graphPower_adj_iff.mpr ⟨huv_ne, ?_⟩⟩
              rw [SimpleGraph.cycleDist_def, hsub]
              exact (min_le_left _ _).trans hji
            · obtain ⟨v, u, hv, hu, hsub⟩ := exists_lift_sub_val_eq g j i
              have hu_eq :
                  (⟦u⟧ : MulAction.orbitRel.Quotient (Subgroup.zpowers g) (Fin n)) = ⟦u₀⟧ :=
                (bijective_cycleMinFin g).1 hu
              have hv_eq :
                  (⟦v⟧ : MulAction.orbitRel.Quotient (Subgroup.zpowers g) (Fin n)) = ⟦v₀⟧ :=
                (bijective_cycleMinFin g).1 hv
              have huv_ne : u ≠ v := fun heq ↦ hne (by rw [← hu_eq, ← hv_eq, heq])
              refine ⟨u, v, hu_eq, hv_eq,
                SimpleGraph.cycleGraph_graphPower_adj_iff.mpr ⟨huv_ne, ?_⟩⟩
              rw [SimpleGraph.cycleDist_def, hsub]
              exact (min_le_right _ _).trans hij
          · rintro ⟨u, v, hu, hv, hadj⟩
            have hdist := (SimpleGraph.cycleGraph_graphPower_adj_iff.mp hadj).2
            have hi_eq :
                i = cycleMinFin g
                  (⟦u⟧ : MulAction.orbitRel.Quotient (Subgroup.zpowers g) (Fin n)) :=
              congrArg (cycleMinFin g) hu.symm
            have hj_eq :
                j = cycleMinFin g
                  (⟦v⟧ : MulAction.orbitRel.Quotient (Subgroup.zpowers g) (Fin n)) :=
              congrArg (cycleMinFin g) hv.symm
            have hle1 : (j - i).val ≤ (v - u).val := by
              rw [hi_eq, hj_eq, ← fin_sub_mod_eq g u v]
              exact Nat.mod_le _ _
            have hle2 : (i - j).val ≤ (u - v).val := by
              rw [hi_eq, hj_eq, ← fin_sub_mod_eq g v u]
              exact Nat.mod_le _ _
            rw [SimpleGraph.cycleDist_def] at hdist ⊢
            exact (min_le_min hle1 hle2).trans hdist }

/-- Evaluation of `quotientCyclePowerIso r g` at an orbit `C` equals `cycleMinFin g C`. -/
@[simp, grind =]
theorem quotientCyclePowerIso_apply {n : ℕ} [NeZero n] (r : ℕ) (g : Multiplicative (ZMod n))
    (C : MulAction.orbitRel.Quotient (Subgroup.zpowers g) (Fin n)) :
    quotientCyclePowerIso r g C = cycleMinFin g C :=
  rfl

/-- Combined cycle-power reduction for $g$-fixed $k$-independent sets of
`(SimpleGraph.cycleGraph n).graphPower r`: whenever `1 < orderOf g → r < n / orderOf g`,
the number of $g$-fixed $k$-independent sets of $C_n^r$ equals $|\mathcal{I}_{k/d}(C_{n/d}^r)|$
if $d \mid k$ and $0$ otherwise, where $d = \mathrm{orderOf}(g)$. -/
theorem natCard_fixedBy_cycleGraph_graphPower_eq {n : ℕ} [NeZero n] (r k : ℕ)
    (g : Multiplicative (ZMod n)) (h : 1 < orderOf g → r < n / orderOf g) :
    Nat.card (MulAction.fixedBy ↥(((SimpleGraph.cycleGraph n).graphPower r).indepSetSet k) g) =
      if orderOf g ∣ k then
        Nat.card ↥(((SimpleGraph.cycleGraph (n / orderOf g)).graphPower r).indepSetSet
          (k / orderOf g))
      else 0 := by
  rw [natCard_fixedBy_indepSetSet_eq_orbitQuotientGraph (orderOf_pos g) rfl
    (isIndepSet_orbit_cycleGraph_graphPower r g h) k]
  split_ifs with hdvd
  · exact Nat.card_congr (indepSetSetEquivOfIso (quotientCyclePowerIso r g) (k / orderOf g))
  · rfl

/-! ### 5. Erratum Counterexample on $C_6^2$ -/

/-- The rotation element `Multiplicative.ofAdd (2 : ZMod 6)` has order `3`. -/
theorem orderOf_ofAdd_two_zmod_six :
    orderOf (Multiplicative.ofAdd (2 : ZMod 6)) = 3 := by
  rw [orderOf_ofAdd_eq_addOrderOf, show (2 : ZMod 6) = ((2 : ℕ) : ZMod 6) by rfl,
    ZMod.addOrderOf_coe 2 (by decide)]
  decide

/-- No $3$-independent set of $C_6^2$ is fixed by `Multiplicative.ofAdd (2 : ZMod 6)`: its two
orbits $\{0, 2, 4\}$ and $\{1, 3, 5\}$ are triangles in $C_6^2$. -/
theorem natCard_fixedBy_cycleSixSquare_three :
    Nat.card
      (MulAction.fixedBy ↥(((SimpleGraph.cycleGraph 6).graphPower 2).indepSetSet 3)
        (Multiplicative.ofAdd (2 : ZMod 6))) = 0 := by
  set g : Multiplicative (ZMod 6) := Multiplicative.ofAdd (2 : ZMod 6)
  suffices IsEmpty
      (MulAction.fixedBy ↥(((SimpleGraph.cycleGraph 6).graphPower 2).indepSetSet 3) g) by
    simp
  refine ⟨fun ⟨S, hS⟩ ↦ ?_⟩
  have hne_emp : S.1.Nonempty := Finset.card_pos.mp (by rw [S.2.card_eq]; decide)
  obtain ⟨v, hv⟩ := hne_emp
  have hgv : g • v ∈ S.1 := by
    have hmem := (smul_mem_smul_indepSetSet_iff g S v).mpr hv
    rwa [hS] at hmem
  have hne : v ≠ g • v := by
    intro heq
    have h1 : g = 1 := IsCancelSMul.eq_one_of_smul heq.symm
    have hord := congrArg orderOf h1
    rw [orderOf_one, orderOf_ofAdd_two_zmod_six] at hord
    omega
  have hadj : ((SimpleGraph.cycleGraph 6).graphPower 2).Adj v (g • v) := by
    rw [SimpleGraph.cycleGraph_graphPower_adj_iff]
    refine ⟨hne, ?_⟩
    rw [smul_fin_eq_add]
    have hdist : SimpleGraph.cycleDist 6 v (v + 2) = SimpleGraph.cycleDist 6 0 2 := by
      simpa [zero_add, add_comm] using SimpleGraph.cycleDist_add_right (0 : Fin 6) 2 v
    change SimpleGraph.cycleDist 6 v (v + ⟨(2 : ZMod 6).val, ZMod.val_lt 2⟩) ≤ 2
    have h2 : (⟨(2 : ZMod 6).val, ZMod.val_lt 2⟩ : Fin 6) = 2 := rfl
    rw [h2, hdist, SimpleGraph.cycleDist_def]
    decide
  exact S.2.isIndepSet hv hgv hne hadj

/-- The quotient graph $C_6^2 / g$ for $g = 2 \pmod 6$ has $2$ orbits, each forming a singleton
independent set, so $|\mathcal{I}_1(C_6^2 / g)| = 2$. -/
theorem natCard_quotient_cycleSixSquare_one :
    Nat.card
      ↥((((SimpleGraph.cycleGraph 6).graphPower 2).orbitQuotientGraph
        ↥(Subgroup.zpowers (Multiplicative.ofAdd (2 : ZMod 6)))).indepSetSet 1) = 2 := by
  set g : Multiplicative (ZMod 6) := Multiplicative.ofAdd (2 : ZMod 6)
  let H := ((SimpleGraph.cycleGraph 6).graphPower 2).orbitQuotientGraph ↥(Subgroup.zpowers g)
  let e1 : MulAction.orbitRel.Quotient (Subgroup.zpowers g) (Fin 6) ≃ ↥(H.indepSetSet 1) :=
    Equiv.ofBijective
      (fun C ↦
        ⟨{C},
          ⟨fun a ha b hb hab ↦
            absurd ((Finset.mem_singleton.mp ha).trans (Finset.mem_singleton.mp hb).symm) hab,
          Finset.card_singleton C⟩⟩)
      ⟨fun C₁ C₂ h ↦ Finset.singleton_injective (congrArg Subtype.val h),
        fun S ↦ by
          obtain ⟨C, hC⟩ := Finset.card_eq_one.mp S.2.card_eq
          exact ⟨C, Subtype.ext hC.symm⟩⟩
  have h1 :
      Nat.card ↥(H.indepSetSet 1) =
        Nat.card (MulAction.orbitRel.Quotient (Subgroup.zpowers g) (Fin 6)) :=
    (Nat.card_congr e1).symm
  have h2 :
      Nat.card (MulAction.orbitRel.Quotient (Subgroup.zpowers g) (Fin 6)) =
        Nat.card (Fin (6 / orderOf g)) :=
    Nat.card_congr (Equiv.ofBijective (cycleMinFin g) (bijective_cycleMinFin g))
  rw [h1, h2, orderOf_ofAdd_two_zmod_six, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Counterexample showing that the unamended quotient-independent-set equality fails without the
orbit-independence hypothesis: `Multiplicative (ZMod 6)` acts freely by automorphisms on `C₆²`,
`g = Multiplicative.ofAdd (2 : ZMod 6)` has order `3 ≤ 6` with `3 ∣ 3`, yet
`|I₃(C₆²)ᵍ| = 0 ≠ 2 = |I₁(C₆² / g)|`. -/
theorem counterexample_quotient_cycleSixSquare :
    let G := (SimpleGraph.cycleGraph 6).graphPower 2
    let g : Multiplicative (ZMod 6) := Multiplicative.ofAdd (2 : ZMod 6)
    IsCancelSMul (Multiplicative (ZMod 6)) (Fin 6) ∧
      G.IsIsometricAction (Multiplicative (ZMod 6)) ∧
      orderOf g = 3 ∧
      3 ≤ Fintype.card (Fin 6) ∧
      3 ∣ 3 ∧
      Nat.card (MulAction.fixedBy ↥(G.indepSetSet 3) g) ≠
        Nat.card ↥((G.orbitQuotientGraph ↥(Subgroup.zpowers g)).indepSetSet (3 / 3)) := by
  refine ⟨inferInstance, inferInstance, orderOf_ofAdd_two_zmod_six, by decide, dvd_refl 3, ?_⟩
  rw [natCard_fixedBy_cycleSixSquare_three, show (3 / 3 : ℕ) = 1 by decide,
    natCard_quotient_cycleSixSquare_one]
  decide

end Papers.arxiv_2605_03083
