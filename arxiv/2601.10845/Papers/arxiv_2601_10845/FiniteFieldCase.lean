module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Myriam AbiHabib, Ayman Badawi, "The
   $n$-total graph of an integral domain", arXiv:2601.10845, https://arxiv.org/abs/2601.10845.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.Finite.Basic
public import Papers.arxiv_2601_10845.Defs
public import Papers.arxiv_2601_10845.GraphMetrics
public import TauCeti.Algebra.Group.PowerClassGroup.Basic

/-!
# The $n$-Total Graph of a Finite Field and Products of Domains

Formalization of Section 2 of M. AbiHabib and A. Badawi, *The $n$-total graph of an integral
domain* (`arXiv:2601.10845v1`), covering the $n$-th power subgroup `TauCeti.powerSubgroup Rˣ n`,
fiber cardinalities of `x ↦ x ^ n`, complete-component decompositions of `n-TG(R)` in
characteristic `2` and complete-bipartite / edgeless decompositions of `n-TG(R \ {0})` away from
characteristic `2`, the connectivity characterization, extended diameter and girth bounds, and
disconnectedness over products of integral domains with respect to a prime ideal factor.

## Main declarations

* `Papers.arxiv_2601_10845.powerSubgroup_units_coe_eq`,
  `Papers.arxiv_2601_10845.powerSubgroup_units_isCyclic`,
  `Papers.arxiv_2601_10845.powerSubgroup_units_card`: explicit set form, cyclicity, and exact
  order `(Fintype.card R - 1) / Nat.gcd n (Fintype.card R - 1)` of `TauCeti.powerSubgroup Rˣ n`.
* `Papers.arxiv_2601_10845.exists_pow_eq_iff_mem_powerSubgroup`,
  `Papers.arxiv_2601_10845.card_pow_eq`: existence and exact fiber cardinality
  `Nat.gcd n (Fintype.card R - 1)` for `x ^ n = a` with `a ≠ 0` and `1 ≤ n`.
* `Papers.arxiv_2601_10845.nTotalGraph_induce_compl_zero_iso_of_ringChar_eq_two`,
  `Papers.arxiv_2601_10845.nTotalGraph_iso_of_ringChar_eq_two`: decomposition of `n-TG(R \ {0})`
  and `n-TG(R)` into `α` copies of `K_d` (plus `K₁`) in characteristic `2`.
* `Papers.arxiv_2601_10845.nTotalGraph_induce_compl_zero_eq_bot_iff`,
  `Papers.arxiv_2601_10845.nTotalGraph_induce_compl_zero_iso_of_even`: total disconnectedness for
  odd `α` and decomposition into `α / 2` copies of `K_{d,d}` for even `α` when `ringChar R ≠ 2`.
* `Papers.arxiv_2601_10845.nTotalGraph_induce_compl_zero_connected_iff`: connectivity of
  `n-TG(R \ {0})` iff `Nat.gcd n (Fintype.card R - 1) = (Fintype.card R - 1) / 2` when
  `ringChar R ≠ 2`.
* `Papers.arxiv_2601_10845.nTotalGraph_induce_compl_zero_ediam_mem`,
  `Papers.arxiv_2601_10845.nTotalGraph_induce_compl_zero_egirth_mem`: diameter values
  `{0, 1, 2, ⊤}` and girth values `{3, 4, ⊤}` for `n-TG(R \ {0})`.
* `Papers.arxiv_2601_10845.not_connected_nTotalGraph_prod_prime`: disconnectedness of
  `n-TG(Π i, R i)` with respect to `{x | x ⟨0, _⟩ ∈ P₁}` for `2 ≤ k`.

## Source correspondence

`Myriam-Ayman-Article.tex`, Section 2 (`arXiv:2601.10845v1`):
* : `powerSubgroup_units_coe_eq`, `powerSubgroup_units_isCyclic`,
  `powerSubgroup_units_card`.
* : `exists_pow_eq_iff_mem_powerSubgroup`, `card_pow_eq`.
* Theorem (char 2): `nTotalGraph_induce_compl_zero_iso_of_ringChar_eq_two`,
  `nTotalGraph_iso_of_ringChar_eq_two`.
* : `nTotalGraph_induce_compl_zero_eq_bot_iff`,
  `nTotalGraph_induce_compl_zero_iso_of_even`.
* Corollary (connectedness): `nTotalGraph_induce_compl_zero_connected_iff`.
* Theorem (diameter & girth): `nTotalGraph_induce_compl_zero_ediam_mem`,
  `nTotalGraph_induce_compl_zero_egirth_mem`.
* Theorem (product of domains): `not_connected_nTotalGraph_prod_prime`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2601_10845

open SimpleGraph

section PowerSubgroupProperties

/-- The underlying set of `TauCeti.powerSubgroup Rˣ n` is `{a ^ n | a ∈ R \ {0}}`. -/
theorem powerSubgroup_units_coe_eq (R : Type*) [Field R] (n : ℕ) :
    (TauCeti.powerSubgroup Rˣ n : Set Rˣ) =
      {u : Rˣ | ∃ a ∈ ({0} : Set R)ᶜ, a ^ n = (u : R)} := by
  ext u
  simp only [SetLike.mem_coe, TauCeti.mem_powerSubgroup_iff]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨(x : R), x.ne_zero, by simp⟩
  · rintro ⟨a, ha, hau⟩
    exact ⟨Units.mk0 a ha, Units.ext (by rw [Units.val_pow_eq_pow_val]; exact hau)⟩

/-- The `n`-th power subgroup `TauCeti.powerSubgroup Rˣ n` for a finite field `R` is cyclic. -/
theorem powerSubgroup_units_isCyclic (R : Type*) [Field R] [Finite R] (n : ℕ) :
    IsCyclic (TauCeti.powerSubgroup Rˣ n) :=
  inferInstance

/-- The `n`-th power subgroup `TauCeti.powerSubgroup Rˣ n` for a finite field `R` has cardinality
`(Fintype.card R - 1) / Nat.gcd n (Fintype.card R - 1)`. -/
theorem powerSubgroup_units_card (R : Type*) [Field R] [Fintype R] (n : ℕ) :
    Nat.card (TauCeti.powerSubgroup Rˣ n) =
      (Fintype.card R - 1) / Nat.gcd n (Fintype.card R - 1) := by
  rw [TauCeti.powerSubgroup_eq_range_powMonoidHom, IsCyclic.card_powMonoidHom_range,
    Nat.card_units, Nat.card_eq_fintype_card, Nat.gcd_comm]

/-- For `1 ≤ n` and `a ≠ 0` in a field `R`, `x ^ n = a` has a solution in `R` iff `a` is the
value of an element of `TauCeti.powerSubgroup Rˣ n`. -/
theorem exists_pow_eq_iff_mem_powerSubgroup {R : Type*} [Field R] {n : ℕ} (hn : 1 ≤ n)
    {a : R} (ha : a ≠ 0) :
    (∃ x : R, x ^ n = a) ↔ ∃ u ∈ TauCeti.powerSubgroup Rˣ n, (u : R) = a := by
  constructor
  · rintro ⟨x, rfl⟩
    have hx : x ≠ 0 := by
      intro hx0
      rw [hx0, zero_pow (by omega)] at ha
      exact ha rfl
    exact ⟨Units.mk0 x hx ^ n,
      (TauCeti.mem_powerSubgroup_iff n).mpr ⟨Units.mk0 x hx, rfl⟩, by simp⟩
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨x, rfl⟩ := (TauCeti.mem_powerSubgroup_iff n).mp hu
    exact ⟨(x : R), by simp⟩

private lemma card_units_pow_fiber {R : Type*} [Field R] [Fintype R] (n : ℕ)
    (a : TauCeti.powerSubgroup Rˣ n) :
    Nat.card {u : Rˣ // u ^ n = a.1} = Nat.gcd n (Fintype.card R - 1) := by
  obtain ⟨x₀, hx₀⟩ := (TauCeti.mem_powerSubgroup_iff n).mp a.2
  let e : (powMonoidHom n : Rˣ →* Rˣ).ker ≃ {u : Rˣ // u ^ n = a.1} :=
    { toFun := fun k ↦ ⟨k.1 * x₀, by
        have hk : k.1 ^ n = 1 := by
          have hk' := MonoidHom.mem_ker.mp k.2
          rwa [powMonoidHom_apply] at hk'
        rw [mul_pow, hk, one_mul, hx₀]⟩
      invFun := fun u ↦ ⟨u.1 * x₀⁻¹, by
        change (u.1 * x₀⁻¹) ^ n = 1
        rw [mul_pow, inv_pow, u.2, hx₀, mul_inv_cancel]⟩
      left_inv := fun k ↦ Subtype.ext (mul_inv_cancel_right k.1 x₀)
      right_inv := fun u ↦ Subtype.ext (inv_mul_cancel_right u.1 x₀) }
  rw [← Nat.card_congr e, IsCyclic.card_powMonoidHom_ker, Nat.card_units,
    Nat.card_eq_fintype_card, Nat.gcd_comm]

/-- If `1 ≤ n`, `a ≠ 0`, and `x ^ n = a` has a solution in a finite field `R`, then the number of
solutions in `R` is `Nat.gcd n (Fintype.card R - 1)`. -/
theorem card_pow_eq {R : Type*} [Field R] [Fintype R] {n : ℕ} (hn : 1 ≤ n)
    {a : R} (ha : a ≠ 0) (hex : ∃ x : R, x ^ n = a) :
    Nat.card {x : R // x ^ n = a} = Nat.gcd n (Fintype.card R - 1) := by
  obtain ⟨u₀, hu₀, hua⟩ := (exists_pow_eq_iff_mem_powerSubgroup hn ha).mp hex
  let e : {x : R // x ^ n = a} ≃ {u : Rˣ // u ^ n = u₀} :=
    { toFun := fun ⟨x, hx⟩ ↦
        have hx0 : x ≠ 0 := by
          intro h0
          rw [h0, zero_pow (by omega)] at hx
          exact ha hx.symm
        ⟨Units.mk0 x hx0, Units.ext (by simp [hx, hua])⟩
      invFun := fun ⟨u, hu⟩ ↦ ⟨(u : R), by simpa [hua] using congrArg Units.val hu⟩
      left_inv := fun ⟨_, _⟩ ↦ Subtype.ext rfl
      right_inv := fun ⟨_, _⟩ ↦ Subtype.ext (Units.ext rfl) }
  rw [Nat.card_congr e]
  exact card_units_pow_fiber n ⟨u₀, hu₀⟩

end PowerSubgroupProperties

section FiniteFieldDecompositions

private lemma gcd_pos_of_finiteField (R : Type*) [Field R] [Fintype R] (n : ℕ) :
    1 ≤ Nat.gcd n (Fintype.card R - 1) :=
  Nat.gcd_pos_of_pos_right n (Nat.sub_pos_of_lt Fintype.one_lt_card)

private lemma div_gcd_pos_of_finiteField (R : Type*) [Field R] [Fintype R] (n : ℕ) :
    1 ≤ (Fintype.card R - 1) / Nat.gcd n (Fintype.card R - 1) :=
  Nat.div_pos (Nat.gcd_le_right n (Nat.sub_pos_of_lt Fintype.one_lt_card))
    (gcd_pos_of_finiteField R n)

private lemma add_eq_zero_iff_eq_of_ringChar_eq_two {R : Type*} [Field R]
    (hchar : ringChar R = 2) {x y : R} : x + y = 0 ↔ x = y := by
  have h2 : (2 : R) = 0 := by
    have h : ((2 : ℕ) : R) = 0 := (ringChar.spec R 2).mpr (by rw [hchar])
    simpa using h
  have hneg : -y = y := neg_eq_iff_add_eq_zero.mpr (by rw [← two_mul, h2, zero_mul])
  rw [add_eq_zero_iff_eq_neg, hneg]

private noncomputable def unitsPowFiberEquiv {R : Type*} [Field R] [Fintype R] (n : ℕ)
    (a : TauCeti.powerSubgroup Rˣ n) :
    {u : Rˣ // u ^ n = a.1} ≃ Fin (Nat.gcd n (Fintype.card R - 1)) := by
  classical
  refine Fintype.equivFinOfCardEq ?_
  rw [← Nat.card_eq_fintype_card]
  exact card_units_pow_fiber n a

/-- In a finite field `R` of characteristic `2`, the graph `n-TG(R \ {0})` is isomorphic to
`α` disjoint copies of `K_d`, where `d = Nat.gcd n (Fintype.card R - 1)` and
`α = (Fintype.card R - 1) / d`. -/
theorem nTotalGraph_induce_compl_zero_iso_of_ringChar_eq_two
    (R : Type*) [Field R] [Fintype R] (hchar : ringChar R = 2) (n : ℕ) :
    let d := Nat.gcd n (Fintype.card R - 1)
    let α := (Fintype.card R - 1) / d
    Nonempty (((nTotalGraph R {0} n).induce ({0} : Set R)ᶜ) ≃g
      sigmaSum (fun _ : Fin α ↦ completeGraph (Fin d))) := by
  classical
  intro d α
  let S := TauCeti.powerSubgroup Rˣ n
  have hS_card : Fintype.card S = α := by
    rw [← Nat.card_eq_fintype_card]
    exact powerSubgroup_units_card R n
  let eS : S ≃ Fin α := Fintype.equivFinOfCardEq hS_card
  let U : Set R := ({0} : Set R)ᶜ
  let f : U → S := fun x ↦
    ⟨Units.mk0 x.1 x.2 ^ n, (TauCeti.mem_powerSubgroup_iff n).mpr ⟨Units.mk0 x.1 x.2, rfl⟩⟩
  have hf_eq : ∀ x y : U, f x = f y ↔ (x : R) ^ n = (y : R) ^ n := fun x y ↦ by
    simp only [f, Subtype.ext_iff, Units.ext_iff, Units.val_pow_eq_pow_val]
    rfl
  let eUnit : ∀ a : S, {x : U // f x = a} ≃ {u : Rˣ // u ^ n = a.1} := fun a ↦
    { toFun := fun ⟨x, hx⟩ ↦ ⟨Units.mk0 x.1 x.2, by simpa [f, Subtype.ext_iff] using hx⟩
      invFun := fun ⟨u, hu⟩ ↦ ⟨⟨(u : R), u.ne_zero⟩, Subtype.ext (Units.ext (by
        simp only [f, Units.val_pow_eq_pow_val]; exact congrArg Units.val hu))⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ Subtype.ext (Subtype.ext rfl)
      right_inv := fun ⟨_, _⟩ ↦ Subtype.ext (Units.ext rfl) }
  let eBase : (Σ (_ : Fin α), Fin d) ≃ U :=
    (Equiv.sigmaCongr eS.symm (fun i ↦
      (unitsPowFiberEquiv n (eS.symm i)).symm.trans (eUnit (eS.symm i)).symm)).trans
      (Equiv.sigmaFiberEquiv f)
  have hf_base : ∀ (i : Fin α) (k : Fin d), f (eBase ⟨i, k⟩) = eS.symm i := fun i k ↦
    ((unitsPowFiberEquiv n (eS.symm i)).symm.trans (eUnit (eS.symm i)).symm k).2
  let gIso : sigmaSum (fun _ : Fin α ↦ completeGraph (Fin d)) ≃g
      (nTotalGraph R {0} n).induce ({0} : Set R)ᶜ :=
    { toEquiv := eBase
      map_rel_iff' := by
        rintro ⟨i, k⟩ ⟨j, l⟩
        change ((nTotalGraph R {0} n).induce U).Adj (eBase ⟨i, k⟩) (eBase ⟨j, l⟩) ↔
          (sigmaSum (fun _ : Fin α ↦ completeGraph (Fin d))).Adj ⟨i, k⟩ ⟨j, l⟩
        rw [nTotalGraph_induce_adj, Set.mem_singleton_iff,
          add_eq_zero_iff_eq_of_ringChar_eq_two hchar, ← hf_eq, hf_base, hf_base,
          eS.symm.apply_eq_iff_eq, sigmaSum_adj]
        constructor
        · rintro ⟨hne, rfl⟩
          refine ⟨rfl, ?_⟩
          simp only [top_adj, ne_eq]
          rintro rfl
          exact hne rfl
        · rintro ⟨hij, hkl⟩
          dsimp only at hij
          subst hij
          simp only [top_adj, ne_eq] at hkl
          refine ⟨fun hEq ↦ hkl ?_, rfl⟩
          exact eq_of_heq (Sigma.mk.inj_iff.mp (eBase.injective (Subtype.ext hEq))).2 }
  exact ⟨gIso.symm⟩

/-- In a finite field `R` of characteristic `2`, `n-TG(R)` is isomorphic to `α` disjoint copies
of `K_d` together with an isolated vertex `K₁` for `0`, where `d = Nat.gcd n (Fintype.card R - 1)`
and `α = (Fintype.card R - 1) / d`. -/
theorem nTotalGraph_iso_of_ringChar_eq_two (R : Type*) [Field R] [Fintype R]
    (hchar : ringChar R = 2) {n : ℕ} (hn : 1 ≤ n) :
    let d := Nat.gcd n (Fintype.card R - 1)
    let α := (Fintype.card R - 1) / d
    Nonempty (nTotalGraph R {0} n ≃g
      (sigmaSum (fun _ : Fin α ↦ completeGraph (Fin d)) ⊕g completeGraph (Fin 1))) := by
  intro d α
  obtain ⟨eL⟩ := nTotalGraph_induce_compl_zero_iso_of_ringChar_eq_two R hchar n
  let Z : Set R := {0}
  have hno : ∀ ⦃u v : R⦄, u ∈ Z → v ∉ Z → ¬ (nTotalGraph R {0} n).Adj u v := by
    intro u v hu hv hadj
    rw [Set.mem_singleton_iff] at hu hv
    subst hu
    rw [nTotalGraph_adj, zero_pow (by omega), zero_add, Set.mem_singleton_iff] at hadj
    exact pow_ne_zero n hv hadj.2
  let hIsoZero : (nTotalGraph R {0} n).induce Z ≃g completeGraph (Fin 1) :=
    have : Unique Z :=
      { default := ⟨0, rfl⟩
        uniq := fun ⟨x, hx⟩ ↦ Subtype.ext (Set.mem_singleton_iff.mp hx) }
    { toEquiv := Equiv.ofUnique Z (Fin 1)
      map_rel_iff' := by
        intro a b
        have ha : a = b := Subsingleton.elim a b
        subst ha
        simp }
  exact ⟨((clopenSumIso (nTotalGraph R {0} n) Z hno).trans
    ((Iso.sumCongr hIsoZero eL).trans Iso.sumComm))⟩

private lemma even_card_sub_one_of_ringChar_ne_two (R : Type*) [Field R] [Fintype R]
    (hchar : ringChar R ≠ 2) : Even (Fintype.card R - 1) := by
  obtain ⟨p, _, k, hp, hcard⟩ := FiniteField.card' R
  have hp_odd : Odd p := hp.odd_of_ne_two (ringChar.eq R p ▸ hchar)
  obtain ⟨t, ht⟩ := hcard ▸ hp_odd.pow
  exact ⟨t, by omega⟩

private lemma neg_one_mem_powerSubgroup_iff_even (R : Type*) [Field R] [Fintype R]
    (hchar : ringChar R ≠ 2) (n : ℕ) :
    (-1 : Rˣ) ∈ TauCeti.powerSubgroup Rˣ n ↔
      Even ((Fintype.card R - 1) / Nat.gcd n (Fintype.card R - 1)) := by
  classical
  let S := TauCeti.powerSubgroup Rˣ n
  have hneg_ne : (-1 : Rˣ) ≠ 1 := fun h ↦
    Ring.neg_one_ne_one_of_char_ne_two hchar (congrArg Units.val h)
  constructor
  · intro hmem
    have hord : orderOf (⟨-1, hmem⟩ : S) = 2 := by
      apply orderOf_eq_prime
      · ext; simp
      · exact fun h ↦ hneg_ne (congrArg Subtype.val h)
    have hdvd : 2 ∣ Nat.card S := hord ▸ orderOf_dvd_natCard _
    rw [powerSubgroup_units_card] at hdvd
    exact even_iff_two_dvd.mpr hdvd
  · intro heven
    have hdvd : 2 ∣ Nat.card S := by
      rw [powerSubgroup_units_card]
      exact even_iff_two_dvd.mp heven
    rw [Nat.card_eq_fintype_card] at hdvd
    obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card 2 hdvd
    have hu_sq : ((u : Rˣ) : R) ^ 2 = 1 := by
      have h1 : u ^ 2 = 1 := hu ▸ pow_orderOf_eq_one u
      simpa using congrArg (fun x : S ↦ ((x : Rˣ) : R)) h1
    have hu_ne : ((u : Rˣ) : R) ≠ 1 := by
      intro h1
      have h1' : u = 1 := Subtype.ext (Units.ext h1)
      rw [h1', orderOf_one] at hu
      omega
    have hu_eq : (u : Rˣ) = -1 := Units.ext ((sq_eq_one_iff.mp hu_sq).resolve_left hu_ne)
    exact hu_eq ▸ u.2

/-- When `ringChar R ≠ 2` and `1 ≤ n`, `n-TG(R \ {0})` is edgeless (`⊥`) if and only if
`(Fintype.card R - 1) / Nat.gcd n (Fintype.card R - 1)` is odd. -/
theorem nTotalGraph_induce_compl_zero_eq_bot_iff (R : Type*) [Field R] [Fintype R]
    (hchar : ringChar R ≠ 2) {n : ℕ} (hn : 1 ≤ n) :
    (nTotalGraph R {0} n).induce ({0} : Set R)ᶜ = ⊥ ↔
      Odd ((Fintype.card R - 1) / Nat.gcd n (Fintype.card R - 1)) := by
  rw [← Nat.not_even_iff_odd, ← neg_one_mem_powerSubgroup_iff_even R hchar n]
  constructor
  · intro hbot hmem
    obtain ⟨x, hx⟩ := (exists_pow_eq_iff_mem_powerSubgroup hn
      (neg_ne_zero.mpr one_ne_zero)).mpr ⟨-1, hmem, rfl⟩
    have hx0 : x ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by omega)] at hx
      exact neg_ne_zero.mpr one_ne_zero hx.symm
    have hx1 : x ≠ 1 := by
      intro h1
      rw [h1, one_pow] at hx
      exact Ring.neg_one_ne_one_of_char_ne_two hchar hx.symm
    have hadj : ((nTotalGraph R {0} n).induce ({0} : Set R)ᶜ).Adj ⟨x, hx0⟩ ⟨1, one_ne_zero⟩ := by
      rw [nTotalGraph_induce_adj]
      exact ⟨hx1, by simp [hx]⟩
    rw [hbot] at hadj
    exact hadj
  · intro hnot
    ext ⟨x, hx⟩ ⟨y, hy⟩
    simp only [bot_adj, iff_false]
    intro hadj
    rw [nTotalGraph_induce_adj, Set.mem_singleton_iff] at hadj
    have hpow : (x * y⁻¹) ^ n = -1 := by
      rw [mul_pow, inv_pow, eq_neg_of_add_eq_zero_left hadj.2, neg_mul,
        mul_inv_cancel₀ (pow_ne_zero n hy)]
    obtain ⟨u, hu, hua⟩ := (exists_pow_eq_iff_mem_powerSubgroup hn
      (neg_ne_zero.mpr one_ne_zero)).mp ⟨x * y⁻¹, hpow⟩
    have hu_eq : u = -1 := Units.ext hua
    exact hnot (hu_eq ▸ hu)

private lemma exists_negOne_pairing {R : Type*} [Field R] [Fintype R]
    (hchar : ringChar R ≠ 2) {n : ℕ}
    (heven : Even ((Fintype.card R - 1) / Nat.gcd n (Fintype.card R - 1))) :
    let α := (Fintype.card R - 1) / Nat.gcd n (Fintype.card R - 1)
    let S := TauCeti.powerSubgroup Rˣ n
    let negOne : S := ⟨-1, (neg_one_mem_powerSubgroup_iff_even R hchar n).mpr heven⟩
    ∃ (rep : Fin (α / 2) → S) (φ : Fin (α / 2) × Bool ≃ S) (proj : S → Fin (α / 2)),
      (∀ i, φ (i, false) = rep i) ∧
      (∀ i, φ (i, true) = negOne * rep i) ∧
      (∀ i, proj (rep i) = i) ∧
      (∀ a, proj (negOne * a) = proj a) ∧
      (∀ a : S, negOne * a ≠ a) := by
  classical
  intro α S negOne
  have hneg_sq : negOne * negOne = 1 := by ext; simp [negOne]
  have hneg_ne : negOne ≠ 1 := fun h ↦
    Ring.neg_one_ne_one_of_char_ne_two hchar (congrArg (fun x : S ↦ ((x : Rˣ) : R)) h)
  have hneg_mul_ne : ∀ a : S, negOne * a ≠ a := fun a h ↦
    hneg_ne (mul_right_cancel (h.trans (one_mul a).symm))
  let pairSetoid : Setoid S :=
    { r := fun a b ↦ a = b ∨ a = negOne * b
      iseqv :=
        { refl := fun _ ↦ Or.inl rfl
          symm := by
            rintro a b (rfl | rfl)
            · exact Or.inl rfl
            · right; simp [← mul_assoc, hneg_sq]
          trans := by
            rintro a b c (rfl | rfl) (rfl | rfl)
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exact Or.inr rfl
            · left; simp [← mul_assoc, hneg_sq] } }
  let Q := Quotient pairSetoid
  let qMap : Q × Bool → S := fun (q, b) ↦ if b then negOne * q.out else q.out
  have hq_mk_neg : ∀ a : S, Quotient.mk pairSetoid (negOne * a) = Quotient.mk pairSetoid a :=
    fun a ↦ Quotient.sound (Or.inr rfl)
  have hq_bij : Function.Bijective qMap := by
    constructor
    · rintro ⟨q₁, b₁⟩ ⟨q₂, b₂⟩ hEq
      have hQ : q₁ = q₂ := by
        have hmk := congrArg (Quotient.mk pairSetoid) hEq
        cases b₁ <;> cases b₂ <;> simp only [qMap, Bool.false_eq_true, ↓reduceIte, hq_mk_neg,
          Quotient.out_eq] at hmk <;> exact hmk
      subst hQ
      cases b₁ <;> cases b₂
      · rfl
      · exact False.elim (hneg_mul_ne q₁.out (by simpa [qMap] using hEq.symm))
      · exact False.elim (hneg_mul_ne q₁.out (by simpa [qMap] using hEq))
      · rfl
    · intro a
      rcases Quotient.exact (Quotient.out_eq (Quotient.mk pairSetoid a)) with h1 | h2
      · refine ⟨(Quotient.mk pairSetoid a, false), ?_⟩
        dsimp only [qMap]
        rw [ite_eq_right_iff.mpr (fun h ↦ Bool.noConfusion h), h1]
      · refine ⟨(Quotient.mk pairSetoid a, true), ?_⟩
        dsimp only [qMap]
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), h2, ← mul_assoc, hneg_sq, one_mul]
  let eQB : Q × Bool ≃ S := Equiv.ofBijective qMap hq_bij
  have hQ_card : Fintype.card Q = α / 2 := by
    have hmul : Fintype.card Q * 2 = α := by
      calc
        Fintype.card Q * 2 = Fintype.card (Q × Bool) := by simp
        _ = Fintype.card S := Fintype.card_congr eQB
        _ = Nat.card S := (Nat.card_eq_fintype_card).symm
        _ = α := powerSubgroup_units_card R n
    omega
  let eQ : Q ≃ Fin (α / 2) := Fintype.equivFinOfCardEq hQ_card
  let rep : Fin (α / 2) → S := fun i ↦ (eQ.symm i).out
  let φ : Fin (α / 2) × Bool ≃ S := (Equiv.prodCongr eQ.symm (Equiv.refl Bool)).trans eQB
  let proj : S → Fin (α / 2) := fun a ↦ eQ (Quotient.mk pairSetoid a)
  refine ⟨rep, φ, proj, fun i ↦ by simp [φ, eQB, qMap, rep], fun i ↦ by simp [φ, eQB, qMap, rep],
    fun i ↦ by simp [proj, rep, Quotient.out_eq], fun a ↦ by simp [proj, hq_mk_neg], hneg_mul_ne⟩

/-- When `ringChar R ≠ 2`, `1 ≤ n`, and `α = (Fintype.card R - 1) / Nat.gcd n (Fintype.card R - 1)`
is even, `n-TG(R \ {0})` is isomorphic to `α / 2` disjoint copies of `K_{d,d}` where
`d = Nat.gcd n (Fintype.card R - 1)`. -/
theorem nTotalGraph_induce_compl_zero_iso_of_even (R : Type*) [Field R] [Fintype R]
    (hchar : ringChar R ≠ 2) {n : ℕ} (hn : 1 ≤ n)
    (heven : Even ((Fintype.card R - 1) / Nat.gcd n (Fintype.card R - 1))) :
    let d := Nat.gcd n (Fintype.card R - 1)
    let α := (Fintype.card R - 1) / d
    Nonempty (((nTotalGraph R {0} n).induce ({0} : Set R)ᶜ) ≃g
      sigmaSum (fun _ : Fin (α / 2) ↦ completeBipartiteGraph (Fin d) (Fin d))) := by
  classical
  intro d α
  let S := TauCeti.powerSubgroup Rˣ n
  have hneg_mem : (-1 : Rˣ) ∈ S :=
    (neg_one_mem_powerSubgroup_iff_even R hchar n).mpr heven
  let negOne : S := ⟨-1, hneg_mem⟩
  have hneg_sq : negOne * negOne = 1 := by ext; simp [negOne]
  obtain ⟨rep, φ, proj, hφ_false, hφ_true, hproj_rep, hproj_neg, hneg_mul_ne⟩ :=
    exists_negOne_pairing hchar heven
  have hproj_neg' : ∀ a : S, proj (negOne * a) = proj a := hproj_neg
  let U : Set R := ({0} : Set R)ᶜ
  let f : U → S := fun x ↦
    ⟨Units.mk0 x.1 x.2 ^ n, (TauCeti.mem_powerSubgroup_iff n).mpr ⟨Units.mk0 x.1 x.2, rfl⟩⟩
  have hf_val : ∀ x : U, ((f x).1 : R) = (x : R) ^ n := fun x ↦ by
    simp only [f, Units.val_pow_eq_pow_val]
    rfl
  let fiberEquiv : ∀ a : S, {x : U // f x = a} ≃ Fin d := fun a ↦
    have hex : ∃ x : R, x ^ n = (a.1 : R) :=
      (exists_pow_eq_iff_mem_powerSubgroup hn a.1.ne_zero).mpr ⟨a.1, a.2, rfl⟩
    have hcard : Fintype.card {x : U // f x = a} = d := by
      let eSub : {x : U // f x = a} ≃ {x : R // x ^ n = (a.1 : R)} :=
        { toFun := fun ⟨x, hx⟩ ↦
            ⟨x.1, by simpa [hf_val] using congrArg (fun s : S ↦ (s.1 : R)) hx⟩
          invFun := fun ⟨x, hx⟩ ↦
            have hx0 : x ≠ 0 := fun h0 ↦
              a.1.ne_zero (by rw [h0, zero_pow (by omega)] at hx; exact hx.symm)
            ⟨⟨x, hx0⟩, Subtype.ext (Units.ext (by
              simp only [f, Units.val_pow_eq_pow_val]; exact hx))⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ Subtype.ext (Subtype.ext rfl)
          right_inv := fun ⟨_, _⟩ ↦ Subtype.ext rfl }
      rw [Fintype.card_congr eSub, ← Nat.card_eq_fintype_card]
      exact card_pow_eq hn a.1.ne_zero hex
    Fintype.equivFinOfCardEq hcard
  let eSum : ∀ i : Fin (α / 2),
      (Fin d ⊕ Fin d) ≃ (Σ b : Bool, {x : U // f x = φ (i, b)}) := fun i ↦
    { toFun := fun
        | .inl k => ⟨false, (fiberEquiv (φ (i, false))).symm k⟩
        | .inr k => ⟨true, (fiberEquiv (φ (i, true))).symm k⟩
      invFun := fun
        | ⟨false, u⟩ => .inl (fiberEquiv (φ (i, false)) u)
        | ⟨true, u⟩ => .inr (fiberEquiv (φ (i, true)) u)
      left_inv := by rintro (k | k) <;> simp
      right_inv := by rintro ⟨(_ | _), u⟩ <;> simp }
  let eProdToS : (Σ p : Fin (α / 2) × Bool, {x : U // f x = φ p}) ≃
      (Σ a : S, {x : U // f x = a}) :=
    { toFun := fun ⟨p, x⟩ ↦ ⟨φ p, x⟩
      invFun := fun ⟨a, x⟩ ↦ ⟨φ.symm a, ⟨x.1, by simp [x.2]⟩⟩
      left_inv := fun ⟨p, ⟨x, _⟩⟩ ↦ by
        refine Sigma.ext (φ.symm_apply_apply p) ?_
        rw [Subtype.heq_iff_coe_eq]
        intro; simp
      right_inv := fun ⟨a, ⟨x, _⟩⟩ ↦ by
        refine Sigma.ext (φ.apply_symm_apply a) ?_
        rw [Subtype.heq_iff_coe_eq]
        intro; simp }
  let eBase : (Σ (_ : Fin (α / 2)), Fin d ⊕ Fin d) ≃ U :=
    (Equiv.sigmaCongrRight eSum).trans
      (((Equiv.sigmaAssocProd (γ := fun i b ↦ {x : U // f x = φ (i, b)})).symm.trans
          eProdToS).trans (Equiv.sigmaFiberEquiv f))
  have hf_inl : ∀ (i : Fin (α / 2)) (k : Fin d), f (eBase ⟨i, .inl k⟩) = rep i := fun i k ↦
    ((fiberEquiv (φ (i, false))).symm k).2.trans (hφ_false i)
  have hf_inr : ∀ (i : Fin (α / 2)) (k : Fin d), f (eBase ⟨i, .inr k⟩) = negOne * rep i :=
    fun i k ↦ ((fiberEquiv (φ (i, true))).symm k).2.trans (hφ_true i)
  have h2ne : (2 : R) ≠ 0 := Ring.two_ne_zero hchar
  have hadj_iff : ∀ x y : U,
      ((nTotalGraph R {0} n).induce U).Adj x y ↔ f x = negOne * f y := by
    intro x y
    rw [nTotalGraph_induce_adj, Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, hsum⟩
      ext : 2
      simpa [hf_val, negOne, neg_mul] using eq_neg_of_add_eq_zero_left hsum
    · intro hEq
      have hval : (x : R) ^ n = -((y : R) ^ n) := by
        simpa [hf_val, negOne, neg_mul] using congrArg (fun s : S ↦ (s.1 : R)) hEq
      refine ⟨fun hxy ↦ ?_, by rw [hval, neg_add_cancel]⟩
      have hsum : (2 : R) * (y : R) ^ n = 0 := by
        rw [two_mul]
        nth_rw 1 [← hxy]
        rw [hval, neg_add_cancel]
      exact (mul_eq_zero.mp hsum).elim h2ne (pow_ne_zero n y.2)
  let gIso : sigmaSum (fun _ : Fin (α / 2) ↦ completeBipartiteGraph (Fin d) (Fin d)) ≃g
      (nTotalGraph R {0} n).induce ({0} : Set R)ᶜ :=
    { toEquiv := eBase
      map_rel_iff' := by
        rintro ⟨i, a⟩ ⟨j, b⟩
        change ((nTotalGraph R {0} n).induce U).Adj (eBase ⟨i, a⟩) (eBase ⟨j, b⟩) ↔
          (sigmaSum (fun _ : Fin (α / 2) ↦ completeBipartiteGraph (Fin d) (Fin d))).Adj
            ⟨i, a⟩ ⟨j, b⟩
        rw [hadj_iff, sigmaSum_adj]
        rcases a with k | k <;> rcases b with l | l
        · rw [hf_inl, hf_inl]
          refine ⟨fun hEq ↦ ?_, fun ⟨hij, hadj⟩ ↦ ?_⟩
          · obtain rfl : i = j := by simpa [hproj_neg', hproj_rep] using congrArg proj hEq
            exact False.elim (hneg_mul_ne (rep i) hEq.symm)
          · dsimp only at hij; subst hij; simp at hadj
        · rw [hf_inl, hf_inr]
          refine ⟨fun hEq ↦ ?_, fun ⟨hij, _⟩ ↦ ?_⟩
          · obtain rfl : i = j := by simpa [hproj_neg', hproj_rep] using congrArg proj hEq
            exact ⟨rfl, by simp⟩
          · dsimp only at hij; subst hij; simp [← mul_assoc, hneg_sq]
        · rw [hf_inr, hf_inl]
          refine ⟨fun hEq ↦ ?_, fun ⟨hij, _⟩ ↦ ?_⟩
          · obtain rfl : i = j := by simpa [hproj_neg', hproj_rep] using congrArg proj hEq
            exact ⟨rfl, by simp⟩
          · dsimp only at hij; subst hij; rfl
        · rw [hf_inr, hf_inr]
          refine ⟨fun hEq ↦ ?_, fun ⟨hij, hadj⟩ ↦ ?_⟩
          · obtain rfl : i = j := by simpa [hproj_neg', hproj_rep] using congrArg proj hEq
            have h1 : rep i = negOne * rep i := by
              simpa [← mul_assoc, hneg_sq] using congrArg (negOne * ·) hEq
            exact False.elim (hneg_mul_ne (rep i) h1.symm)
          · dsimp only at hij; subst hij; simp at hadj }
  exact ⟨gIso.symm⟩

private lemma connected_completeBipartiteGraph {V W : Type*} [Nonempty V] [Nonempty W] :
    (completeBipartiteGraph V W).Connected := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  obtain ⟨w₀⟩ := ‹Nonempty W›
  rw [connected_iff_exists_forall_reachable]
  refine ⟨.inl v₀, fun x ↦ ?_⟩
  rcases x with v | w
  · exact (Adj.reachable (by simp : (completeBipartiteGraph V W).Adj (.inl v₀) (.inr w₀))).trans
      (Adj.reachable (by simp : (completeBipartiteGraph V W).Adj (.inr w₀) (.inl v)))
  · exact Adj.reachable (by simp : (completeBipartiteGraph V W).Adj (.inl v₀) (.inr w))

private lemma nontrivial_compl_zero {R : Type*} [Field R] (hchar : ringChar R ≠ 2) :
    Nontrivial ↥({0} : Set R)ᶜ :=
  ⟨⟨⟨1, one_ne_zero⟩, ⟨-1, neg_ne_zero.mpr one_ne_zero⟩,
    fun h ↦ Ring.neg_one_ne_one_of_char_ne_two hchar (congrArg Subtype.val h).symm⟩⟩

/-- When `ringChar R ≠ 2` and `1 ≤ n`, `n-TG(R \ {0})` is connected if and only if
`Nat.gcd n (Fintype.card R - 1) = (Fintype.card R - 1) / 2`. -/
theorem nTotalGraph_induce_compl_zero_connected_iff (R : Type*) [Field R] [Fintype R]
    (hchar : ringChar R ≠ 2) {n : ℕ} (hn : 1 ≤ n) :
    ((nTotalGraph R {0} n).induce ({0} : Set R)ᶜ).Connected ↔
      Nat.gcd n (Fintype.card R - 1) = (Fintype.card R - 1) / 2 := by
  classical
  have hm1_even := even_card_sub_one_of_ringChar_ne_two R hchar
  let d := Nat.gcd n (Fintype.card R - 1)
  let α := (Fintype.card R - 1) / d
  have hd_pos : 1 ≤ d := gcd_pos_of_finiteField R n
  have hmul : α * d = Fintype.card R - 1 := Nat.div_mul_cancel (Nat.gcd_dvd_right n _)
  have hNeV : Nonempty (Fin d ⊕ Fin d) := ⟨.inl ⟨0, hd_pos⟩⟩
  constructor
  · intro hc
    rcases Nat.even_or_odd α with heven | hodd
    · obtain ⟨e⟩ := nTotalGraph_induce_compl_zero_iso_of_even R hchar hn heven
      obtain ⟨t, ht⟩ := heven
      have hα_pos : 1 ≤ α := div_gcd_pos_of_finiteField R n
      have : Nonempty (Fin (α / 2)) := ⟨⟨0, by omega⟩⟩
      have hconn_sum : (sigmaSum (fun _ : Fin (α / 2) ↦
          completeBipartiteGraph (Fin d) (Fin d))).Connected := e.connected_iff.mp hc
      obtain ⟨hsub, _⟩ := (connected_sigmaSum_iff
        (fun _ : Fin (α / 2) ↦ completeBipartiteGraph (Fin d) (Fin d))).mp hconn_sum
      have hcard_le : α / 2 ≤ 1 := by
        simpa using Fintype.card_le_one_iff_subsingleton.mpr hsub
      have hα_eq : α = 2 := by omega
      rw [hα_eq] at hmul
      omega
    · have hbot := (nTotalGraph_induce_compl_zero_eq_bot_iff R hchar hn).mpr hodd
      have : Nontrivial ↥({0} : Set R)ᶜ := nontrivial_compl_zero hchar
      rw [hbot] at hc
      exact False.elim (not_connected_bot hc)
  · intro hd_eq
    obtain ⟨t, ht⟩ := hm1_even
    have hmul2 : Fintype.card R - 1 = 2 * d := by omega
    have hα_eq : α = 2 := by
      change (Fintype.card R - 1) / d = 2
      rw [hmul2, Nat.mul_div_cancel _ hd_pos]
    have heven : Even α := ⟨1, by omega⟩
    obtain ⟨e⟩ := nTotalGraph_induce_compl_zero_iso_of_even R hchar hn heven
    have : Nonempty (Fin (α / 2)) := ⟨⟨0, by omega⟩⟩
    have hsub : Subsingleton (Fin (α / 2)) := by
      rw [← Fintype.card_le_one_iff_subsingleton, Fintype.card_fin]; omega
    have : Nonempty (Fin d) := ⟨⟨0, hd_pos⟩⟩
    have hconn_sum : (sigmaSum (fun _ : Fin (α / 2) ↦
        completeBipartiteGraph (Fin d) (Fin d))).Connected :=
      (connected_sigmaSum_iff
        (fun _ : Fin (α / 2) ↦ completeBipartiteGraph (Fin d) (Fin d))).mpr
        ⟨hsub, fun _ ↦ connected_completeBipartiteGraph⟩
    exact e.connected_iff.mpr hconn_sum

/-- For any finite field `R` and `1 ≤ n`, the extended diameter of `n-TG(R \ {0})` belongs to
`{0, 1, 2, ⊤}`. -/
theorem nTotalGraph_induce_compl_zero_ediam_mem (R : Type*) [Field R] [Finite R]
    {n : ℕ} (hn : 1 ≤ n) :
    ((nTotalGraph R {0} n).induce ({0} : Set R)ᶜ).ediam ∈ ({0, 1, 2, ⊤} : Set ℕ∞) := by
  classical
  have : Fintype R := Fintype.ofFinite R
  let d := Nat.gcd n (Fintype.card R - 1)
  let α := (Fintype.card R - 1) / d
  have hd_pos : 1 ≤ d := gcd_pos_of_finiteField R n
  have hα_pos : 1 ≤ α := div_gcd_pos_of_finiteField R n
  by_cases hchar : ringChar R = 2
  · obtain ⟨e⟩ := nTotalGraph_induce_compl_zero_iso_of_ringChar_eq_two R hchar n
    rw [iso_ediam_eq e]
    by_cases hα_eq : α = 1
    · have : Unique (Fin α) := ⟨⟨⟨0, by omega⟩⟩, fun i ↦ Fin.ext (by omega)⟩
      rw [ediam_sigmaSum_of_unique]
      by_cases hd_eq : d = 1
      · have : Subsingleton (Fin d) := by
          rw [← Fintype.card_le_one_iff_subsingleton, Fintype.card_fin]; omega
        simp [ediam_eq_zero_of_subsingleton]
      · have : Nontrivial (Fin d) := Fintype.one_lt_card_iff_nontrivial.mp (by simp; omega)
        simp [ediam_top]
    · have : Nontrivial (Fin α) := Fintype.one_lt_card_iff_nontrivial.mp (by simp; omega)
      have hNe : ∀ i : Fin α, Nonempty (Fin d) := fun _ ↦ ⟨⟨0, hd_pos⟩⟩
      rw [@ediam_sigmaSum_eq_top _ _ _ hNe]
      simp
  · rcases Nat.even_or_odd α with heven | hodd
    · obtain ⟨e⟩ := nTotalGraph_induce_compl_zero_iso_of_even R hchar hn heven
      rw [iso_ediam_eq e]
      obtain ⟨t, ht⟩ := heven
      have hα2 : 1 ≤ α / 2 := by omega
      by_cases hα2_eq : α / 2 = 1
      · have : Unique (Fin (α / 2)) := ⟨⟨⟨0, by omega⟩⟩, fun i ↦ Fin.ext (by omega)⟩
        rw [ediam_sigmaSum_of_unique]
        by_cases hd_eq : d = 1
        · have : Unique (Fin d) := ⟨⟨⟨0, by omega⟩⟩, fun i ↦ Fin.ext (by omega)⟩
          simp [ediam_completeBipartiteGraph_eq_one]
        · have : Nonempty (Fin d) := ⟨⟨0, hd_pos⟩⟩
          have : Nontrivial (Fin d) := Fintype.one_lt_card_iff_nontrivial.mp (by simp; omega)
          simp [ediam_completeBipartiteGraph_eq_two (Or.inl inferInstance)]
      · have : Nontrivial (Fin (α / 2)) :=
          Fintype.one_lt_card_iff_nontrivial.mp (by simp; omega)
        have hNe : ∀ i : Fin (α / 2), Nonempty (Fin d ⊕ Fin d) := fun _ ↦ ⟨.inl ⟨0, hd_pos⟩⟩
        rw [@ediam_sigmaSum_eq_top _ _ _ hNe]
        simp
    · have hbot := (nTotalGraph_induce_compl_zero_eq_bot_iff R hchar hn).mpr hodd
      have : Nontrivial ↥({0} : Set R)ᶜ := nontrivial_compl_zero hchar
      rw [hbot, ediam_bot]
      simp

/-- For any finite field `R` and `1 ≤ n`, the extended girth of `n-TG(R \ {0})` belongs to
`{3, 4, ⊤}`. -/
theorem nTotalGraph_induce_compl_zero_egirth_mem (R : Type*) [Field R] [Finite R]
    {n : ℕ} (hn : 1 ≤ n) :
    ((nTotalGraph R {0} n).induce ({0} : Set R)ᶜ).egirth ∈ ({3, 4, ⊤} : Set ℕ∞) := by
  classical
  have : Fintype R := Fintype.ofFinite R
  let d := Nat.gcd n (Fintype.card R - 1)
  let α := (Fintype.card R - 1) / d
  have hd_pos : 1 ≤ d := gcd_pos_of_finiteField R n
  have hα_pos : 1 ≤ α := div_gcd_pos_of_finiteField R n
  by_cases hchar : ringChar R = 2
  · obtain ⟨e⟩ := nTotalGraph_induce_compl_zero_iso_of_ringChar_eq_two R hchar n
    have : Nonempty (Fin α) := ⟨⟨0, hα_pos⟩⟩
    rw [e.egirth_eq, egirth_sigmaSum, iInf_const]
    by_cases hd2 : d ≤ 2
    · rw [egirth_completeGraph_of_card_le_two (by simpa using hd2)]
      simp
    · have hd3 : 3 ≤ ENat.card (Fin d) := by
        rw [ENat.card_eq_coe_natCard, Nat.card_fin]
        exact_mod_cast (by omega : 3 ≤ d)
      rw [completeGraph_eq_top, egirth_top hd3]
      simp
  · rcases Nat.even_or_odd α with heven | hodd
    · obtain ⟨e⟩ := nTotalGraph_induce_compl_zero_iso_of_even R hchar hn heven
      obtain ⟨t, ht⟩ := heven
      have : Nonempty (Fin (α / 2)) := ⟨⟨0, by omega⟩⟩
      rw [e.egirth_eq, egirth_sigmaSum, iInf_const]
      by_cases hd_eq : d = 1
      · have : Subsingleton (Fin d) := by
          rw [← Fintype.card_le_one_iff_subsingleton, Fintype.card_fin]; omega
        rw [egirth_completeBipartiteGraph_eq_top (Or.inl inferInstance)]
        simp
      · have : Nontrivial (Fin d) := Fintype.one_lt_card_iff_nontrivial.mp (by simp; omega)
        rw [egirth_completeBipartiteGraph_eq_four]
        simp
    · have hbot := (nTotalGraph_induce_compl_zero_eq_bot_iff R hchar hn).mpr hodd
      rw [hbot, egirth_bot]
      simp

/-- For `2 ≤ k`, integral domains `R i`, a prime ideal `P₁` of `R 0`, and `1 ≤ n`, the
`n`-total graph of `Π i, R i` with respect to `{x | x 0 ∈ P₁}` is never connected. -/
theorem not_connected_nTotalGraph_prod_prime {k : ℕ} (hk : 2 ≤ k) (R : Fin k → Type*)
    [∀ i, CommRing (R i)] [∀ i, IsDomain (R i)] (P₁ : Ideal (R ⟨0, by omega⟩))
    (hP₁ : P₁.IsPrime) {n : ℕ} (hn : 1 ≤ n) :
    ¬ (nTotalGraph (Π i, R i) {x | x ⟨0, by omega⟩ ∈ P₁} n).Connected := by
  let i₀ : Fin k := ⟨0, by omega⟩
  let S := Π i, R i
  let Q : Ideal S := Ideal.comap (Pi.evalRingHom R i₀) P₁
  have hQ : Q.IsPrime := hP₁.comap (Pi.evalRingHom R i₀)
  let D : Set S := {x | x i₀ ∈ P₁}
  have hD_eq : D = ⋃ _ : Unit, (Q : Set S) := by
    rw [Set.iUnion_const]
    rfl
  have hno : ∀ ⦃x y : S⦄, x ∈ D → y ∉ D → ¬ (nTotalGraph S D n).Adj x y := by
    intro x y hx hy
    rw [hD_eq] at hx hy ⊢
    exact nTotalGraph_not_adj_of_ideal_union_eq_ideal (fun _ : Unit ↦ Q) (fun _ ↦ hQ)
      (Set.iUnion_const (Q : Set S)).symm hn hx hy
  have hwalk_mem : ∀ {x y : S}, (nTotalGraph S D n).Walk x y → x ∈ D → y ∈ D := by
    intro x y w
    induction w with
    | nil => exact fun hx ↦ hx
    | cons hadj _ ih =>
      intro hx
      exact ih (not_not.mp fun hnot ↦ hno hx hnot hadj)
  intro hc
  obtain ⟨w⟩ := hc.preconnected (0 : S) (1 : S)
  have h0D : (0 : S) ∈ D := P₁.zero_mem
  have h1notD : (1 : S) ∉ D := fun h1 ↦ hP₁.ne_top ((Ideal.eq_top_iff_one P₁).mpr h1)
  have hcontra : ∀ {y : S}, (nTotalGraph S D n).Walk (0 : S) y → y = 1 → False := by
    intro y w' hy
    cases w' with
    | nil => exact zero_ne_one (congrFun hy i₀)
    | cons hadj rest =>
      exact h1notD (hy ▸ hwalk_mem rest (not_not.mp fun hnot ↦ hno h0D hnot hadj))
  exact hcontra w rfl

end FiniteFieldDecompositions

end Papers.arxiv_2601_10845
