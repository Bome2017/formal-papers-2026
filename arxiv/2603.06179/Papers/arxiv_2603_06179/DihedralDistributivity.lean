module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sachin Ballal, Tushar Halder, "On Posets of
   Classes of Subgroups with Same Set of Orders of Elements", arXiv:2603.06179,
   https://arxiv.org/abs/2603.06179v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_06179.Defs
public import Papers.arxiv_2603_06179.DihedralSubgroups
public import Papers.arxiv_2603_06179.DihedralClassCode
public import Papers.arxiv_2603_06179.DihedralLattice
public import PaperLib.Order.Lattice.ForbiddenSublattice

import Mathlib.Data.Nat.Factorization.Basic

/-!
# Distributivity and Modularity Characterization of `OrderClassPoset (DihedralGroup n)`

This module completes the structural classification of the order-class lattice
`OrderClassPoset (DihedralGroup n)` (`0 < n`) from Section 2 of Sachin Ballal and Tushar Halder,
*On Posets of Classes of Subgroups with Same Set of Orders of Elements* (`arXiv:2603.06179v1`),
formalized under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2603_06179.isDistribLattice_iff_forall_sublattice`,
  `Papers.arxiv_2603_06179.isDistribLattice_iff_forall_diamondM3`,
  `Papers.arxiv_2603_06179.isDistribLattice_orderClassPoset_iff_forall_sublattice`, and
  `Papers.arxiv_2603_06179.isDistribLattice_orderClassPoset_iff_forall_diamondM3`:
  Birkhoff's `M₃`–`N₅` forbidden sublattice criterion and its `OrderClassPoset G` instantiation.
* `Papers.arxiv_2603_06179.not_exists_diamond_dihedralClassCode`,
  `Papers.arxiv_2603_06179.isEmpty_sublattice_modularM_dihedral`,
  `Papers.arxiv_2603_06179.isEmpty_sublattice_diamondM3_dihedral`, and
  `Papers.arxiv_2603_06179.isDistribLattice_orderClassPoset_dihedral_iff_isModularLattice`:
  absence of `M₃` sublattices in `OrderClassPoset (DihedralGroup n)` (`0 < n`) and equivalence of
  modularity and distributivity.
* `Papers.arxiv_2603_06179.fig2PentagonSublattice`,
  `Papers.arxiv_2603_06179.exists_sublattice_pentagonN5_of_four_dvd_of_odd_prime_dvd`,
  `Papers.arxiv_2603_06179.fig3PentagonSublattice`,
  `Papers.arxiv_2603_06179.exists_sublattice_pentagonN5_of_coprime_odd_divisors`,
  `Papers.arxiv_2603_06179.sublattice_pentagonN5_classification_of_two_dvd_not_four_dvd`,
* `exists_sublattice_pentagonN5_orderClassPoset_dihedral_iff_of_odd_prime_dvd` and
  `Papers.arxiv_2603_06179.exists_sublattice_pentagonN5_orderClassPoset_dihedral_iff`:
  explicit `N₅` sublattice constructions, complete classification of `N₅` sublattices when
  `2 ∣ n` and `¬ 4 ∣ n`, and exact characterization of `N₅` containment.
* `Papers.arxiv_2603_06179.isModularLattice_orderClassPoset_dihedral_iff` and
  `Papers.arxiv_2603_06179.isDistribLattice_orderClassPoset_dihedral_iff`: complete
  characterization of modularity and distributivity of `OrderClassPoset (DihedralGroup n)` (`0 < n`)
  as `n = 2 ^ α`, `Odd n`, or `n = 2 * p ^ α` (`p` odd prime, `1 ≤ α`), with concrete witnesses
  at `n = 1, 2, 4, 3, 6, 18, 12, 30`.

## Source correspondence

* Section 2, Theorem 2.7 (`paper2.tex`, lines 223–225):
  `isDistribLattice_iff_forall_sublattice`, `isDistribLattice_iff_forall_diamondM3`,
  `isDistribLattice_orderClassPoset_iff_forall_sublattice`,
  `isDistribLattice_orderClassPoset_iff_forall_diamondM3`.
* Section 2, Theorem 2.8 (`paper2.tex`, lines 271–307):
  `not_exists_diamond_dihedralClassCode`, `isEmpty_sublattice_modularM_dihedral`,
  `isEmpty_sublattice_diamondM3_dihedral`.
* Section 2, Theorem 2.9, Figure 2, Figure 3, and Remark 2 (`paper2.tex`, lines 309–405):
  `fig2PentagonSublattice`, `exists_sublattice_pentagonN5_of_four_dvd_of_odd_prime_dvd`,
  `fig3PentagonSublattice`, `exists_sublattice_pentagonN5_of_coprime_odd_divisors`,
  `exists_sublattice_pentagonN5_of_two_dvd_of_two_odd_primes`,
  `sublattice_pentagonN5_classification_of_two_dvd_not_four_dvd`,
  `exists_sublattice_pentagonN5_orderClassPoset_dihedral_iff_of_odd_prime_dvd`,
  `exists_sublattice_pentagonN5_orderClassPoset_dihedral_iff`.
* Section 2, Theorem 2.10 and Remark 3 (`paper2.tex`, lines 406–433):
  `isModularLattice_orderClassPoset_dihedral_iff`,
  `isDistribLattice_orderClassPoset_dihedral_iff`,
  `isDistribLattice_orderClassPoset_dihedral_iff_isModularLattice`.

## Formalization notes

* None in Theorem 2.7, Theorem 2.8, Theorem 2.9, Remark 2, Theorem 2.10, or Remark 3.

-/

@[expose] public section

namespace Papers.arxiv_2603_06179

/-! ### 1. Birkhoff's `M₃`–`N₅` Criterion (Theorem 2.7) and `OrderClassPoset` Specialization -/

/-- Birkhoff's forbidden sublattice characterization (Theorem 2.7) for an arbitrary lattice `L`:
`L` is distributive if and only if it contains no sublattice order-isomorphic to `PentagonN5` or
`ModularM (Fin 3)`. -/
theorem isDistribLattice_iff_forall_sublattice (L : Type*) [Lattice L] :
    IsDistribLattice L ↔
      (∀ K : Sublattice L, IsEmpty (K ≃o PentagonN5)) ∧
        (∀ K : Sublattice L, IsEmpty (K ≃o ModularM (Fin 3))) :=
  isDistribLattice_iff_forall_sublattice_pentagonN5_and_modularM

/-- Equivalent form of Birkhoff's criterion (Theorem 2.7) for an arbitrary lattice `L` using
`DiamondM3`. -/
theorem isDistribLattice_iff_forall_diamondM3 (L : Type*) [Lattice L] :
    IsDistribLattice L ↔
      (∀ K : Sublattice L, IsEmpty (K ≃o PentagonN5)) ∧
        (∀ K : Sublattice L, IsEmpty (K ≃o DiamondM3)) := by
  rw [isDistribLattice_iff_forall_sublattice L]
  refine and_congr_right fun _ => forall_congr' fun K => ?_
  exact ⟨fun ⟨h⟩ => ⟨fun e => h (e.trans DiamondM3.orderIsoModularMFinThree)⟩,
    fun ⟨h⟩ => ⟨fun e => h (e.trans DiamondM3.orderIsoModularMFinThree.symm)⟩⟩

/-- Birkhoff's forbidden sublattice characterization of distributivity instantiated on any lattice
structure `L` on `OrderClassPoset G` (with sublattices ordered by `L`). -/
theorem isDistribLattice_orderClassPoset_iff_forall_sublattice {G : Type*} [Group G]
    (L : Lattice (OrderClassPoset G)) :
    @IsDistribLattice (OrderClassPoset G) L ↔
      (∀ K : @Sublattice (OrderClassPoset G) L,
        IsEmpty (@OrderIso ↥K PentagonN5 (@Subtype.instLE _ L.toLE (· ∈ K)) _)) ∧
        (∀ K : @Sublattice (OrderClassPoset G) L,
          IsEmpty (@OrderIso ↥K (ModularM (Fin 3)) (@Subtype.instLE _ L.toLE (· ∈ K)) _)) := by
  let _ := L
  exact isDistribLattice_iff_forall_sublattice (OrderClassPoset G)

/-- Equivalent form of Birkhoff's criterion on `OrderClassPoset G` using `DiamondM3`. -/
theorem isDistribLattice_orderClassPoset_iff_forall_diamondM3 {G : Type*} [Group G]
    (L : Lattice (OrderClassPoset G)) :
    @IsDistribLattice (OrderClassPoset G) L ↔
      (∀ K : @Sublattice (OrderClassPoset G) L,
        IsEmpty (@OrderIso ↥K PentagonN5 (@Subtype.instLE _ L.toLE (· ∈ K)) _)) ∧
        (∀ K : @Sublattice (OrderClassPoset G) L,
          IsEmpty (@OrderIso ↥K DiamondM3 (@Subtype.instLE _ L.toLE (· ∈ K)) _)) := by
  let _ := L
  exact isDistribLattice_iff_forall_diamondM3 (OrderClassPoset G)

/-! ### 2. Absence of `M₃` Sublattices and Equivalence of Modularity and Distributivity -/

private lemma factorization_normDiv_of_ne_two {q p : ℕ} (hp : p ≠ 2) :
    (normDiv q).factorization p = q.factorization p := by
  by_cases hq : q = 2
  · subst hq
    rw [normDiv_two, Nat.factorization_one, Finsupp.zero_apply,
      Nat.prime_two.factorization, Finsupp.single_eq_of_ne hp]
  · rw [normDiv_of_ne_two hq]

private lemma max_min_cancel_nat {u v w : ℕ}
    (h1 : max u v = max v w) (h2 : max u v = max u w)
    (h3 : min u v = min v w) (h4 : min u v = min u w) : u = v ∧ v = w := by
  omega

private lemma factorization_val_sup {n p : ℕ} (a b : DihedralClassCode n) :
    (a ⊔ b).val.factorization p = max (a.val.factorization p) (b.val.factorization p) := by
  rw [DihedralClassCode.val_sup, Nat.factorization_lcm a.pos.ne' b.pos.ne', Finsupp.sup_apply]

private lemma factorization_val_inf_of_ne_two {n p : ℕ} (hp : p ≠ 2) (a b : DihedralClassCode n) :
    (a ⊓ b).val.factorization p = min (a.val.factorization p) (b.val.factorization p) := by
  rw [DihedralClassCode.val_inf, factorization_normDiv_of_ne_two hp,
    Nat.factorization_gcd a.pos.ne' b.pos.ne', Finsupp.inf_apply]

/-- `DihedralClassCode n` contains no five-element diamond configuration `M₃`. -/
theorem not_exists_diamond_dihedralClassCode {n : ℕ}
    {a b c : DihedralClassCode n} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (hsup₁ : a ⊔ b = b ⊔ c) (hsup₂ : a ⊔ b = a ⊔ c)
    (hinf₁ : a ⊓ b = b ⊓ c) (hinf₂ : a ⊓ b = a ⊓ c) : False := by
  have htwo_eq : a.hasTwo = b.hasTwo ∧ b.hasTwo = c.hasTwo := by
    have hs₁ := congrArg DihedralClassCode.hasTwo hsup₁
    have hs₂ := congrArg DihedralClassCode.hasTwo hsup₂
    have hi₁ := congrArg DihedralClassCode.hasTwo hinf₁
    have hi₂ := congrArg DihedralClassCode.hasTwo hinf₂
    simp only [DihedralClassCode.hasTwo_sup, DihedralClassCode.hasTwo_inf] at hs₁ hs₂ hi₁ hi₂
    cases ha2 : a.hasTwo <;> cases hb2 : b.hasTwo <;> cases hc2 : c.hasTwo <;>
      simp_all
  have hodd_fact : ∀ p : ℕ, p ≠ 2 →
      a.val.factorization p = b.val.factorization p ∧
        b.val.factorization p = c.val.factorization p := by
    intro p hp
    have hs₁ := congrArg (fun x : DihedralClassCode n => x.val.factorization p) hsup₁
    have hs₂ := congrArg (fun x : DihedralClassCode n => x.val.factorization p) hsup₂
    have hi₁ := congrArg (fun x : DihedralClassCode n => x.val.factorization p) hinf₁
    have hi₂ := congrArg (fun x : DihedralClassCode n => x.val.factorization p) hinf₂
    simp only [factorization_val_sup, factorization_val_inf_of_ne_two hp] at hs₁ hs₂ hi₁ hi₂
    exact max_min_cancel_nat hs₁ hs₂ hi₁ hi₂
  rcases lt_trichotomy (a.val.factorization 2) (b.val.factorization 2) with h2lt | h2eq | h2gt
  · have hdvd : a.val ∣ b.val := (Nat.factorization_le_iff_dvd a.pos.ne' b.pos.ne').mp fun p =>
      if hp : p = 2 then hp ▸ h2lt.le else (hodd_fact p hp).1.le
    have hle : a ≤ b := DihedralClassCode.le_iff.mpr ⟨le_of_eq htwo_eq.1, hdvd⟩
    have hac_le : a ≤ c := by
      have : a ⊓ b = a := inf_eq_left.mpr hle
      rw [this] at hinf₁
      exact hinf₁ ▸ inf_le_right
    have hbc_eq : b = c := by
      have : a ⊔ b = b := sup_eq_right.mpr hle
      rw [this, sup_eq_right.mpr hac_le] at hsup₂
      exact hsup₂
    exact hbc hbc_eq
  · have hval : a.val = b.val := Nat.eq_of_factorization_eq a.pos.ne' b.pos.ne' fun p =>
      if hp : p = 2 then hp ▸ h2eq else (hodd_fact p hp).1
    exact hab (DihedralClassCode.ext htwo_eq.1 hval)
  · have hdvd : b.val ∣ a.val := (Nat.factorization_le_iff_dvd b.pos.ne' a.pos.ne').mp fun p =>
      if hp : p = 2 then hp ▸ h2gt.le else (hodd_fact p hp).1.symm.le
    have hle : b ≤ a := DihedralClassCode.le_iff.mpr ⟨le_of_eq htwo_eq.1.symm, hdvd⟩
    have hbc_le : b ≤ c := by
      have : a ⊓ b = b := inf_eq_right.mpr hle
      rw [this] at hinf₂
      exact hinf₂ ▸ inf_le_right
    have hac_eq : a = c := by
      have : a ⊔ b = a := sup_eq_left.mpr hle
      rw [this, sup_eq_right.mpr hbc_le] at hsup₁
      exact hsup₁
    exact hac hac_eq

/-- For every `0 < n`, `OrderClassPoset (DihedralGroup n)` contains no sublattice
order-isomorphic to `ModularM (Fin 3)`. -/
theorem isEmpty_sublattice_modularM_dihedral {n : ℕ} (hn : 0 < n)
    (K : @Sublattice (OrderClassPoset (DihedralGroup n)) (orderClassPosetDihedralLattice hn)) :
    IsEmpty (K ≃o ModularM (Fin 3)) := by
  let _ := orderClassPosetDihedralLattice hn
  refine ⟨fun iso => ?_⟩
  let e := orderClassPosetDihedralOrderIso hn
  let f : ModularM (Fin 3) → DihedralClassCode n := fun x => e (K.subtype (iso.symm x))
  have hf_inj : Function.Injective f :=
    e.injective.comp (K.subtype_injective.comp iso.symm.injective)
  have hf_sup : ∀ x y : ModularM (Fin 3), f (x ⊔ y) = f x ⊔ f y := fun x y => by
    dsimp only [f]
    rw [map_sup, map_sup, orderClassPosetDihedralOrderIso_map_sup]
  have hf_inf : ∀ x y : ModularM (Fin 3), f (x ⊓ y) = f x ⊓ f y := fun x y => by
    dsimp only [f]
    rw [map_inf, map_inf, orderClassPosetDihedralOrderIso_map_inf]
  refine not_exists_diamond_dihedralClassCode
    (hf_inj.ne (by decide : ModularM.atom (0 : Fin 3) ≠ .atom 1))
    (hf_inj.ne (by decide : ModularM.atom (1 : Fin 3) ≠ .atom 2))
    (hf_inj.ne (by decide : ModularM.atom (0 : Fin 3) ≠ .atom 2)) ?_ ?_ ?_ ?_
  · rw [← hf_sup, ← hf_sup, ModularM.atom_sup_atom_of_ne (by decide),
      ModularM.atom_sup_atom_of_ne (by decide)]
  · rw [← hf_sup, ← hf_sup, ModularM.atom_sup_atom_of_ne (by decide),
      ModularM.atom_sup_atom_of_ne (by decide)]
  · rw [← hf_inf, ← hf_inf, ModularM.atom_inf_atom_of_ne (by decide),
      ModularM.atom_inf_atom_of_ne (by decide)]
  · rw [← hf_inf, ← hf_inf, ModularM.atom_inf_atom_of_ne (by decide),
      ModularM.atom_inf_atom_of_ne (by decide)]

/-- For every `0 < n`, `OrderClassPoset (DihedralGroup n)` contains no sublattice
order-isomorphic to `DiamondM3`. -/
theorem isEmpty_sublattice_diamondM3_dihedral {n : ℕ} (hn : 0 < n)
    (K : @Sublattice (OrderClassPoset (DihedralGroup n)) (orderClassPosetDihedralLattice hn)) :
    IsEmpty (K ≃o DiamondM3) := by
  let _ := orderClassPosetDihedralLattice hn
  have ⟨h⟩ := isEmpty_sublattice_modularM_dihedral hn K
  exact ⟨fun iso => h (iso.trans DiamondM3.orderIsoModularMFinThree)⟩

/-- For every `0 < n`, `OrderClassPoset (DihedralGroup n)` is modular if and only if it is
distributive. -/
theorem isDistribLattice_orderClassPoset_dihedral_iff_isModularLattice {n : ℕ} (hn : 0 < n) :
    @IsModularLattice (OrderClassPoset (DihedralGroup n)) (orderClassPosetDihedralLattice hn) ↔
      @IsDistribLattice (OrderClassPoset (DihedralGroup n))
        (orderClassPosetDihedralLattice hn) := by
  let _ := orderClassPosetDihedralLattice hn
  constructor
  · intro hmod
    exact (isDistribLattice_orderClassPoset_iff_forall_sublattice _).mpr
      ⟨isModularLattice_iff_forall_sublattice_pentagonN5.mp hmod,
        isEmpty_sublattice_modularM_dihedral hn⟩
  · intro hdist
    exact hdist.toIsModularLattice

/-- For every `0 < n`, `OrderClassPoset (DihedralGroup n)` is distributive if and only if it
contains no sublattice order-isomorphic to `PentagonN5`. -/
theorem isDistribLattice_orderClassPoset_dihedral_iff_forall_pentagonN5 {n : ℕ} (hn : 0 < n) :
    @IsDistribLattice (OrderClassPoset (DihedralGroup n)) (orderClassPosetDihedralLattice hn) ↔
      ∀ K : @Sublattice (OrderClassPoset (DihedralGroup n)) (orderClassPosetDihedralLattice hn),
        IsEmpty (K ≃o PentagonN5) := by
  let _ := orderClassPosetDihedralLattice hn
  rw [← isDistribLattice_orderClassPoset_dihedral_iff_isModularLattice hn]
  exact isModularLattice_iff_forall_sublattice_pentagonN5

/-! ### 3. Pentagon `N₅` Sublattices and Necessity Classification -/

private lemma odd_of_dvd_odd' {x y : ℕ} (hy : Odd y) (hxy : x ∣ y) : Odd x := by
  rw [Nat.odd_iff] at hy ⊢
  by_contra h
  have h2y : 2 ∣ y := (Nat.dvd_of_mod_eq_zero (by omega)).trans hxy
  omega

private lemma ne_two_of_odd' {x : ℕ} (hx : Odd x) : x ≠ 2 := by
  intro h; subst h; exact absurd hx (by decide)

private lemma coprime_pow_two_of_odd {k p : ℕ} (hp : Odd p) : Nat.Coprime (2 ^ k) p := by
  refine (Nat.prime_two.coprime_iff_not_dvd.mpr ?_).pow_left k
  rw [Nat.odd_iff] at hp
  omega

private lemma coprime_two_of_odd {p : ℕ} (hp : Odd p) : Nat.Coprime 2 p := by
  simpa using coprime_pow_two_of_odd (k := 1) hp

private lemma iso_mk_refl_div {n q : ℕ} (hn : 0 < n) (hq : q ∣ n) (hne : q ≠ 2) :
    orderClassPosetDihedralOrderIso hn (OrderClassPoset.mk (reflDihedralSubgroup n (n / q) 0)) =
      DihedralClassCode.reflOrEven q (Nat.mem_divisors.mpr ⟨hq, hn.ne'⟩) hne := by
  rw [orderClassPosetDihedralOrderIso_mk_reflDihedralSubgroup hn (Nat.div_dvd_of_dvd hq) 0]
  apply DihedralClassCode.ext
  · rfl
  · simp [Nat.div_div_self hq hn.ne', normDiv_of_ne_two hne]

private lemma iso_mk_refl_self {n : ℕ} (hn : 0 < n) :
    orderClassPosetDihedralOrderIso hn (OrderClassPoset.mk (reflDihedralSubgroup n n 0)) =
      DihedralClassCode.reflOrEven 1 (Nat.one_mem_divisors.mpr hn.ne') (by decide) := by
  rw [orderClassPosetDihedralOrderIso_mk_reflDihedralSubgroup hn (dvd_refl n) 0]
  apply DihedralClassCode.ext
  · rfl
  · simp [Nat.div_self hn]

private lemma pentagon_of_refl_codes {n q₁ q₂ q₃ q₅ : ℕ} (hn : 0 < n)
    (hd₁ : q₁ ∣ n) (hd₂ : q₂ ∣ n) (hd₃ : q₃ ∣ n) (hd₅ : q₅ ∣ n)
    (hne₁ : q₁ ≠ 2) (hne₂ : q₂ ≠ 2) (hne₃ : q₃ ≠ 2) (hne₅ : q₅ ≠ 2)
    (hq₁₂ : q₁ ∣ q₂) (hq₂₁ : ¬ q₂ ∣ q₁) (hgcd : normDiv (Nat.gcd q₂ q₃) = 1)
    (hlcm : Nat.lcm q₃ q₁ = q₅) (hq₂₅ : q₂ ∣ q₅) :
    let _ := orderClassPosetDihedralLattice hn
    let d := OrderClassPoset.mk (reflDihedralSubgroup n (n / q₂) 0)
    let e := OrderClassPoset.mk (reflDihedralSubgroup n (n / q₃) 0)
    let f := OrderClassPoset.mk (reflDihedralSubgroup n (n / q₁) 0)
    f ≤ d ∧ (d ⊓ e) ⊔ f < d ⊓ (e ⊔ f) ∧
      pentagonBot d e f = OrderClassPoset.mk (reflDihedralSubgroup n n 0) ∧
      pentagonLower d e f = f ∧
      pentagonUpper d e f = d ∧
      pentagonTop d e f = OrderClassPoset.mk (reflDihedralSubgroup n (n / q₅) 0) := by
  let _ := orderClassPosetDihedralLattice hn
  let iso := orderClassPosetDihedralOrderIso hn
  let d := OrderClassPoset.mk (reflDihedralSubgroup n (n / q₂) 0)
  let e := OrderClassPoset.mk (reflDihedralSubgroup n (n / q₃) 0)
  let f := OrderClassPoset.mk (reflDihedralSubgroup n (n / q₁) 0)
  have hinf_de : d ⊓ e = OrderClassPoset.mk (reflDihedralSubgroup n n 0) := by
    apply iso.injective
    rw [orderClassPosetDihedralOrderIso_map_inf, iso_mk_refl_div hn hd₂ hne₂,
      iso_mk_refl_div hn hd₃ hne₃, iso_mk_refl_self hn]
    exact DihedralClassCode.ext (by simp) (by simp [hgcd])
  have hsup_ef : e ⊔ f = OrderClassPoset.mk (reflDihedralSubgroup n (n / q₅) 0) := by
    apply iso.injective
    rw [orderClassPosetDihedralOrderIso_map_sup, iso_mk_refl_div hn hd₃ hne₃,
      iso_mk_refl_div hn hd₁ hne₁, iso_mk_refl_div hn hd₅ hne₅]
    exact DihedralClassCode.ext (by simp) (by simp [hlcm])
  have hfd : f ≤ d := by
    rw [← iso.map_rel_iff, iso_mk_refl_div hn hd₁ hne₁, iso_mk_refl_div hn hd₂ hne₂]
    exact DihedralClassCode.le_iff.mpr ⟨le_rfl, hq₁₂⟩
  have hbot_f : OrderClassPoset.mk (reflDihedralSubgroup n n 0) ≤ f := by
    rw [← iso.map_rel_iff, iso_mk_refl_self hn, iso_mk_refl_div hn hd₁ hne₁]
    exact DihedralClassCode.le_iff.mpr ⟨le_rfl, one_dvd q₁⟩
  have hd5 : d ≤ OrderClassPoset.mk (reflDihedralSubgroup n (n / q₅) 0) := by
    rw [← iso.map_rel_iff, iso_mk_refl_div hn hd₂ hne₂, iso_mk_refl_div hn hd₅ hne₅]
    exact DihedralClassCode.le_iff.mpr ⟨le_rfl, hq₂₅⟩
  have hlow : (d ⊓ e) ⊔ f = f := by rw [hinf_de, sup_eq_right.mpr hbot_f]
  have hupp : d ⊓ (e ⊔ f) = d := by rw [hsup_ef, inf_eq_left.mpr hd5]
  have hlt_fd : f < d := lt_of_le_not_ge hfd fun hge => by
    rw [← iso.map_rel_iff, iso_mk_refl_div hn hd₂ hne₂, iso_mk_refl_div hn hd₁ hne₁] at hge
    exact hq₂₁ (DihedralClassCode.le_iff.mp hge).2
  refine ⟨hfd, ?_, ?_, hlow, hupp, ?_⟩
  · rwa [hlow, hupp]
  · rw [pentagonBot_eq_inf hfd, hinf_de]
  · rw [pentagonTop_eq_sup, hsup_ef]

private lemma dvd_four_mul_of_four_dvd_of_odd {n p : ℕ} (h4 : 4 ∣ n) (hp_odd : Odd p)
    (hpn : p ∣ n) : 4 * p ∣ n ∧ 2 * p ∣ n ∧ 2 ∣ n := by
  have hcop4 : Nat.Coprime 4 p := by simpa using coprime_pow_two_of_odd (k := 2) hp_odd
  have h4p : 4 * p ∣ n := hcop4.mul_dvd_of_dvd_of_dvd h4 hpn
  have h2p : 2 * p ∣ n := (Nat.mul_dvd_mul_right (by decide : 2 ∣ 4) p).trans h4p
  have h2 : 2 ∣ n := (by decide : 2 ∣ 4).trans h4
  exact ⟨h4p, h2p, h2⟩

private lemma set_dvd_one_insert_two : insert 2 {m : ℕ | m ∣ 1} = ({1, 2} : Set ℕ) := by
  ext m
  simp only [Set.mem_insert_iff, Set.mem_ofPred_eq, Nat.dvd_one, Set.mem_singleton_iff]
  tauto

private lemma set_dvd_prime_insert_two {p : ℕ} (hp : p.Prime) :
    insert 2 {m : ℕ | m ∣ p} = ({1, 2, p} : Set ℕ) := by
  ext m
  simp only [Set.mem_insert_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff, Nat.dvd_prime hp]
  tauto

private lemma set_dvd_four_insert_two :
    insert 2 {m : ℕ | m ∣ 4} = ({1, 2, 4} : Set ℕ) := by
  ext m
  simp only [Set.mem_insert_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  have h4 : 4 = 2 ^ 2 := by norm_num
  rw [h4, Nat.dvd_prime_pow Nat.prime_two]
  constructor
  · rintro (rfl | ⟨k, hk, rfl⟩)
    · exact Or.inr (Or.inl rfl)
    · interval_cases k <;> simp
  · rintro (rfl | rfl | rfl)
    · exact Or.inr ⟨0, by decide, by decide⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨2, by decide, by decide⟩

private lemma set_dvd_two_mul_prime_insert_two {p : ℕ} (hp : p.Prime) :
    insert 2 {m : ℕ | m ∣ 2 * p} = ({1, 2, p, 2 * p} : Set ℕ) := by
  ext m
  simp only [Set.mem_insert_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro (rfl | hm)
    · exact Or.inr (Or.inl rfl)
    · obtain ⟨a, b, ha, hb, rfl⟩ := Nat.dvd_mul.mp hm
      rcases (Nat.dvd_prime Nat.prime_two).mp ha with rfl | rfl <;>
        rcases (Nat.dvd_prime hp).mp hb with rfl | rfl <;> simp
  · rintro (rfl | rfl | hm | hm)
    · exact Or.inr (one_dvd _)
    · exact Or.inl rfl
    · rw [hm]; exact Or.inr (dvd_mul_left p 2)
    · rw [hm]; exact Or.inr (dvd_refl _)

private lemma set_dvd_four_mul_prime_insert_two {p : ℕ} (hp : p.Prime) :
    insert 2 {m : ℕ | m ∣ 4 * p} = ({1, 2, 4, p, 2 * p, 4 * p} : Set ℕ) := by
  ext m
  simp only [Set.mem_insert_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro (rfl | hm)
    · exact Or.inr (Or.inl rfl)
    · obtain ⟨a, b, ha, hb, rfl⟩ := Nat.dvd_mul.mp hm
      have ha4 : a = 1 ∨ a = 2 ∨ a = 4 := by
        have h4 : 4 = 2 ^ 2 := by norm_num
        rw [h4, Nat.dvd_prime_pow Nat.prime_two] at ha
        rcases ha with ⟨k, hk, rfl⟩; interval_cases k <;> simp
      rcases ha4 with rfl | rfl | rfl <;>
        rcases (Nat.dvd_prime hp).mp hb with rfl | rfl <;> simp
  · rintro (rfl | rfl | rfl | hm | hm | hm)
    · exact Or.inr (one_dvd _)
    · exact Or.inl rfl
    · exact Or.inr (dvd_mul_right 4 p)
    · rw [hm]; exact Or.inr (dvd_mul_left p 4)
    · rw [hm]; exact Or.inr (mul_dvd_mul (by decide : 2 ∣ 4) (dvd_refl p))
    · rw [hm]; exact Or.inr (dvd_refl _)

/-- Pentagon relations for the five subgroups arising when `4 ∣ n` and an odd prime `p ∣ n`. -/
theorem fig2_pentagon_data {n p : ℕ} (hn : 0 < n) (h4 : 4 ∣ n)
    (hp : p.Prime) (hp_odd : Odd p) (hpn : p ∣ n) :
    let _ := orderClassPosetDihedralLattice hn
    let d := OrderClassPoset.mk (reflDihedralSubgroup n (n / (2 * p)) 0)
    let e := OrderClassPoset.mk (reflDihedralSubgroup n (n / 4) 0)
    let f := OrderClassPoset.mk (reflDihedralSubgroup n (n / p) 0)
    f ≤ d ∧ (d ⊓ e) ⊔ f < d ⊓ (e ⊔ f) ∧
      pentagonBot d e f = OrderClassPoset.mk (reflDihedralSubgroup n n 0) ∧
      pentagonLower d e f = f ∧
      pentagonUpper d e f = d ∧
      pentagonTop d e f = OrderClassPoset.mk (reflDihedralSubgroup n (n / (4 * p)) 0) := by
  obtain ⟨h4p, h2p, _⟩ := dvd_four_mul_of_four_dvd_of_odd h4 hp_odd hpn
  have hne_p : p ≠ 2 := ne_two_of_odd' hp_odd
  have hne_2p : 2 * p ≠ 2 := by have := hp.two_le; omega
  have hne_4p : 4 * p ≠ 2 := by have := hp.two_le; omega
  have hcop2p : Nat.Coprime p 2 := (coprime_two_of_odd hp_odd).symm
  have hcop4p : Nat.Coprime 4 p := by simpa using coprime_pow_two_of_odd (k := 2) hp_odd
  have hgcd : normDiv (Nat.gcd (2 * p) 4) = 1 := by
    have h : Nat.gcd (2 * p) (2 * 2) = 2 := by rw [Nat.gcd_mul_left, hcop2p, mul_one]
    rw [show (4 : ℕ) = 2 * 2 from rfl, h, normDiv_two]
  have hnot : ¬ 2 * p ∣ p := fun h => by
    have hle := Nat.le_of_dvd hp.pos h
    have hp_pos := hp.pos
    omega
  exact pentagon_of_refl_codes hn hpn h2p h4 h4p hne_p hne_2p (by decide) hne_4p
    (dvd_mul_left p 2) hnot hgcd hcop4p.lcm_eq_mul (mul_dvd_mul (by decide : 2 ∣ 4) (dvd_refl p))

/-- Exact element-order sets of the five subgroups forming the pentagon sublattice when `4 ∣ n`
and an odd prime `p ∣ n`. -/
theorem fig2_elemOrderSets {n p : ℕ} (hn : 0 < n) (h4 : 4 ∣ n)
    (hp : p.Prime) (hp_odd : Odd p) (hpn : p ∣ n) :
    elemOrderSet (reflDihedralSubgroup n n 0) = ({1, 2} : Set ℕ) ∧
      elemOrderSet (reflDihedralSubgroup n (n / p) 0) = ({1, 2, p} : Set ℕ) ∧
      elemOrderSet (reflDihedralSubgroup n (n / 4) 0) = ({1, 2, 4} : Set ℕ) ∧
      elemOrderSet (reflDihedralSubgroup n (n / (2 * p)) 0) = ({1, 2, p, 2 * p} : Set ℕ) ∧
      elemOrderSet (reflDihedralSubgroup n (n / (4 * p)) 0) =
        ({1, 2, 4, p, 2 * p, 4 * p} : Set ℕ) := by
  obtain ⟨h4p, h2p, _⟩ := dvd_four_mul_of_four_dvd_of_odd h4 hp_odd hpn
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [elemOrderSet_reflDihedralSubgroup hn (dvd_refl n) 0, Nat.div_self hn]
    exact set_dvd_one_insert_two
  · rw [elemOrderSet_reflDihedralSubgroup hn (Nat.div_dvd_of_dvd hpn) 0,
      Nat.div_div_self hpn hn.ne']
    exact set_dvd_prime_insert_two hp
  · rw [elemOrderSet_reflDihedralSubgroup hn (Nat.div_dvd_of_dvd h4) 0,
      Nat.div_div_self h4 hn.ne']
    exact set_dvd_four_insert_two
  · rw [elemOrderSet_reflDihedralSubgroup hn (Nat.div_dvd_of_dvd h2p) 0,
      Nat.div_div_self h2p hn.ne']
    exact set_dvd_two_mul_prime_insert_two hp
  · rw [elemOrderSet_reflDihedralSubgroup hn (Nat.div_dvd_of_dvd h4p) 0,
      Nat.div_div_self h4p hn.ne']
    exact set_dvd_four_mul_prime_insert_two hp

/-- Explicit five-element pentagon sublattice inside `OrderClassPoset (DihedralGroup n)` when
`4 ∣ n` and an odd prime `p ∣ n`. -/
noncomputable def fig2PentagonSublattice {n p : ℕ} (hn : 0 < n) (h4 : 4 ∣ n)
    (hp : p.Prime) (hp_odd : Odd p) (hpn : p ∣ n) :
    @Sublattice (OrderClassPoset (DihedralGroup n)) (orderClassPosetDihedralLattice hn) :=
  let _ := orderClassPosetDihedralLattice hn
  let hdata := fig2_pentagon_data hn h4 hp hp_odd hpn
  pentagonSublattice
    (OrderClassPoset.mk (reflDihedralSubgroup n (n / (2 * p)) 0))
    (OrderClassPoset.mk (reflDihedralSubgroup n (n / 4) 0))
    (OrderClassPoset.mk (reflDihedralSubgroup n (n / p) 0))
    hdata.1 hdata.2.1

/-- `fig2PentagonSublattice` is order-isomorphic to `PentagonN5`. -/
noncomputable def fig2PentagonSublatticeOrderIso {n p : ℕ} (hn : 0 < n) (h4 : 4 ∣ n)
    (hp : p.Prime) (hp_odd : Odd p) (hpn : p ∣ n) :
    fig2PentagonSublattice hn h4 hp hp_odd hpn ≃o PentagonN5 :=
  let _ := orderClassPosetDihedralLattice hn
  pentagonSublatticeOrderIso _ _ _
    (fig2_pentagon_data hn h4 hp hp_odd hpn).1
    (fig2_pentagon_data hn h4 hp hp_odd hpn).2.1

/-- The five vertices of `fig2PentagonSublattice` coincide with the explicit reflection subgroup
classes `H₁, H₂, H₃, H₄, H₅`. -/
theorem fig2PentagonSublattice_vertices {n p : ℕ} (hn : 0 < n) (h4 : 4 ∣ n)
    (hp : p.Prime) (hp_odd : Odd p) (hpn : p ∣ n) :
    let iso := fig2PentagonSublatticeOrderIso hn h4 hp hp_odd hpn
    (iso.symm .bot : OrderClassPoset (DihedralGroup n)) =
        OrderClassPoset.mk (reflDihedralSubgroup n n 0) ∧
      (iso.symm .a : OrderClassPoset (DihedralGroup n)) =
        OrderClassPoset.mk (reflDihedralSubgroup n (n / p) 0) ∧
      (iso.symm .b : OrderClassPoset (DihedralGroup n)) =
        OrderClassPoset.mk (reflDihedralSubgroup n (n / (2 * p)) 0) ∧
      (iso.symm .c : OrderClassPoset (DihedralGroup n)) =
        OrderClassPoset.mk (reflDihedralSubgroup n (n / 4) 0) ∧
      (iso.symm .top : OrderClassPoset (DihedralGroup n)) =
        OrderClassPoset.mk (reflDihedralSubgroup n (n / (4 * p)) 0) := by
  let _ := orderClassPosetDihedralLattice hn
  have hdata := fig2_pentagon_data hn h4 hp hp_odd hpn
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (congrArg Subtype.val
      (pentagonSublatticeOrderIso_symm_bot _ _ _ hdata.1 hdata.2.1)).trans hdata.2.2.1
  · exact (congrArg Subtype.val
      (pentagonSublatticeOrderIso_symm_a _ _ _ hdata.1 hdata.2.1)).trans hdata.2.2.2.1
  · exact (congrArg Subtype.val
      (pentagonSublatticeOrderIso_symm_b _ _ _ hdata.1 hdata.2.1)).trans hdata.2.2.2.2.1
  · exact congrArg Subtype.val
      (pentagonSublatticeOrderIso_symm_c _ _ _ hdata.1 hdata.2.1)
  · exact (congrArg Subtype.val
      (pentagonSublatticeOrderIso_symm_top _ _ _ hdata.1 hdata.2.1)).trans hdata.2.2.2.2.2

/-- If `0 < n`, `4 ∣ n`, and some odd prime `p` divides `n`, then
`OrderClassPoset (DihedralGroup n)` contains a sublattice order-isomorphic to `PentagonN5`. -/
theorem exists_sublattice_pentagonN5_of_four_dvd_of_odd_prime_dvd {n : ℕ} (hn : 0 < n)
    (h4 : 4 ∣ n) {p : ℕ} (hp : p.Prime) (hp_odd : Odd p) (hpn : p ∣ n) :
    ∃ K : @Sublattice (OrderClassPoset (DihedralGroup n)) (orderClassPosetDihedralLattice hn),
      Nonempty (K ≃o PentagonN5) :=
  ⟨fig2PentagonSublattice hn h4 hp hp_odd hpn,
    ⟨fig2PentagonSublatticeOrderIso hn h4 hp hp_odd hpn⟩⟩

/-- Pentagon relations for the five subgroups associated to coprime divisors `q₁, q₃ > 1` with
`Odd q₁`, `2 * q₁ ∣ n`, and `2 * q₃ ∣ n`. -/
theorem fig3_pentagon_data {n q₁ q₃ : ℕ} (hn : 0 < n)
    (hq₁_gt : 1 < q₁) (hq₃_gt : 1 < q₃) (hq₁_odd : Odd q₁)
    (hcop : Nat.Coprime q₁ q₃) (hq₁_dvd : 2 * q₁ ∣ n) (hq₃_dvd : 2 * q₃ ∣ n) :
    let _ := orderClassPosetDihedralLattice hn
    let d := OrderClassPoset.mk (reflDihedralSubgroup n (n / (2 * q₁)) 0)
    let e := OrderClassPoset.mk (reflDihedralSubgroup n (n / (2 * q₃)) 0)
    let f := OrderClassPoset.mk (reflDihedralSubgroup n (n / q₁) 0)
    2 * q₁ * q₃ ∣ n ∧
      f ≤ d ∧ (d ⊓ e) ⊔ f < d ⊓ (e ⊔ f) ∧
      pentagonBot d e f = OrderClassPoset.mk (reflDihedralSubgroup n n 0) ∧
      pentagonLower d e f = f ∧
      pentagonUpper d e f = d ∧
      pentagonTop d e f = OrderClassPoset.mk (reflDihedralSubgroup n (n / (2 * q₁ * q₃)) 0) := by
  have h2q₁q₃ : 2 * q₁ * q₃ ∣ n := by
    have hlcm : Nat.lcm (2 * q₁) (2 * q₃) = 2 * q₁ * q₃ := by
      rw [Nat.lcm_mul_left, hcop.lcm_eq_mul, mul_assoc]
    exact hlcm ▸ Nat.lcm_dvd hq₁_dvd hq₃_dvd
  have hq₁_n : q₁ ∣ n := (dvd_mul_left q₁ 2).trans hq₁_dvd
  have hne_q₁ : q₁ ≠ 2 := ne_two_of_odd' hq₁_odd
  have hne_2q₁ : 2 * q₁ ≠ 2 := by omega
  have hne_2q₃ : 2 * q₃ ≠ 2 := by omega
  have hne_2q₁q₃ : 2 * q₁ * q₃ ≠ 2 := by nlinarith
  have hgcd : normDiv (Nat.gcd (2 * q₁) (2 * q₃)) = 1 := by
    rw [Nat.gcd_mul_left, hcop, mul_one, normDiv_two]
  have hlcm_ef : Nat.lcm (2 * q₃) q₁ = 2 * q₁ * q₃ := by
    have hcop' : Nat.Coprime (2 * q₃) q₁ := (coprime_two_of_odd hq₁_odd).mul_left hcop.symm
    rw [hcop'.lcm_eq_mul]; ring
  have hnot : ¬ 2 * q₁ ∣ q₁ := fun h => by
    have := Nat.le_of_dvd (by omega) h
    omega
  exact ⟨h2q₁q₃, pentagon_of_refl_codes hn hq₁_n hq₁_dvd hq₃_dvd h2q₁q₃
    hne_q₁ hne_2q₁ hne_2q₃ hne_2q₁q₃ (dvd_mul_left q₁ 2) hnot hgcd hlcm_ef
    (dvd_mul_right (2 * q₁) q₃)⟩

/-- Explicit five-element pentagon sublattice inside `OrderClassPoset (DihedralGroup n)`
associated to coprime divisors `q₁, q₃ > 1` with `Odd q₁`, `2 * q₁ ∣ n`, and `2 * q₃ ∣ n`. -/
noncomputable def fig3PentagonSublattice {n q₁ q₃ : ℕ} (hn : 0 < n)
    (hq₁_gt : 1 < q₁) (hq₃_gt : 1 < q₃) (hq₁_odd : Odd q₁)
    (hcop : Nat.Coprime q₁ q₃) (hq₁_dvd : 2 * q₁ ∣ n) (hq₃_dvd : 2 * q₃ ∣ n) :
    @Sublattice (OrderClassPoset (DihedralGroup n)) (orderClassPosetDihedralLattice hn) :=
  let _ := orderClassPosetDihedralLattice hn
  let hdata := fig3_pentagon_data hn hq₁_gt hq₃_gt hq₁_odd hcop hq₁_dvd hq₃_dvd
  pentagonSublattice
    (OrderClassPoset.mk (reflDihedralSubgroup n (n / (2 * q₁)) 0))
    (OrderClassPoset.mk (reflDihedralSubgroup n (n / (2 * q₃)) 0))
    (OrderClassPoset.mk (reflDihedralSubgroup n (n / q₁) 0))
    hdata.2.1 hdata.2.2.1

/-- `fig3PentagonSublattice` is order-isomorphic to `PentagonN5`. -/
noncomputable def fig3PentagonSublatticeOrderIso {n q₁ q₃ : ℕ} (hn : 0 < n)
    (hq₁_gt : 1 < q₁) (hq₃_gt : 1 < q₃) (hq₁_odd : Odd q₁)
    (hcop : Nat.Coprime q₁ q₃) (hq₁_dvd : 2 * q₁ ∣ n) (hq₃_dvd : 2 * q₃ ∣ n) :
    fig3PentagonSublattice hn hq₁_gt hq₃_gt hq₁_odd hcop hq₁_dvd hq₃_dvd ≃o PentagonN5 :=
  let _ := orderClassPosetDihedralLattice hn
  let hdata := fig3_pentagon_data hn hq₁_gt hq₃_gt hq₁_odd hcop hq₁_dvd hq₃_dvd
  pentagonSublatticeOrderIso _ _ _ hdata.2.1 hdata.2.2.1

/-- The five vertices of `fig3PentagonSublattice` coincide with the explicit reflection subgroup
classes `⟨s⟩`, `⟨r^{n/q₁}, s⟩`, `⟨r^{n/(2q₁)}, s⟩`, `⟨r^{n/(2q₃)}, s⟩`, and
`⟨r^{n/(2q₁q₃)}, s⟩`. -/
theorem fig3PentagonSublattice_vertices {n q₁ q₃ : ℕ} (hn : 0 < n)
    (hq₁_gt : 1 < q₁) (hq₃_gt : 1 < q₃) (hq₁_odd : Odd q₁)
    (hcop : Nat.Coprime q₁ q₃) (hq₁_dvd : 2 * q₁ ∣ n) (hq₃_dvd : 2 * q₃ ∣ n) :
    let iso := fig3PentagonSublatticeOrderIso hn hq₁_gt hq₃_gt hq₁_odd hcop hq₁_dvd hq₃_dvd
    (iso.symm .bot : OrderClassPoset (DihedralGroup n)) =
        OrderClassPoset.mk (reflDihedralSubgroup n n 0) ∧
      (iso.symm .a : OrderClassPoset (DihedralGroup n)) =
        OrderClassPoset.mk (reflDihedralSubgroup n (n / q₁) 0) ∧
      (iso.symm .b : OrderClassPoset (DihedralGroup n)) =
        OrderClassPoset.mk (reflDihedralSubgroup n (n / (2 * q₁)) 0) ∧
      (iso.symm .c : OrderClassPoset (DihedralGroup n)) =
        OrderClassPoset.mk (reflDihedralSubgroup n (n / (2 * q₃)) 0) ∧
      (iso.symm .top : OrderClassPoset (DihedralGroup n)) =
        OrderClassPoset.mk (reflDihedralSubgroup n (n / (2 * q₁ * q₃)) 0) := by
  let _ := orderClassPosetDihedralLattice hn
  have hdata := fig3_pentagon_data hn hq₁_gt hq₃_gt hq₁_odd hcop hq₁_dvd hq₃_dvd
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (congrArg Subtype.val
      (pentagonSublatticeOrderIso_symm_bot _ _ _ hdata.2.1 hdata.2.2.1)).trans hdata.2.2.2.1
  · exact (congrArg Subtype.val
      (pentagonSublatticeOrderIso_symm_a _ _ _ hdata.2.1 hdata.2.2.1)).trans hdata.2.2.2.2.1
  · exact (congrArg Subtype.val
      (pentagonSublatticeOrderIso_symm_b _ _ _ hdata.2.1 hdata.2.2.1)).trans hdata.2.2.2.2.2.1
  · exact congrArg Subtype.val
      (pentagonSublatticeOrderIso_symm_c _ _ _ hdata.2.1 hdata.2.2.1)
  · exact (congrArg Subtype.val
      (pentagonSublatticeOrderIso_symm_top _ _ _ hdata.2.1 hdata.2.2.1)).trans
        hdata.2.2.2.2.2.2

/-- If `q₁, q₃ > 1` are coprime divisors with `Odd q₁`, `2 * q₁ ∣ n`, and `2 * q₃ ∣ n`, then
`OrderClassPoset (DihedralGroup n)` contains a sublattice order-isomorphic to `PentagonN5`. -/
theorem exists_sublattice_pentagonN5_of_coprime_odd_divisors {n q₁ q₃ : ℕ} (hn : 0 < n)
    (hq₁_gt : 1 < q₁) (hq₃_gt : 1 < q₃) (hq₁_odd : Odd q₁)
    (hcop : Nat.Coprime q₁ q₃) (hq₁_dvd : 2 * q₁ ∣ n) (hq₃_dvd : 2 * q₃ ∣ n) :
    ∃ K : @Sublattice (OrderClassPoset (DihedralGroup n)) (orderClassPosetDihedralLattice hn),
      Nonempty (K ≃o PentagonN5) :=
  ⟨fig3PentagonSublattice hn hq₁_gt hq₃_gt hq₁_odd hcop hq₁_dvd hq₃_dvd,
    ⟨fig3PentagonSublatticeOrderIso hn hq₁_gt hq₃_gt hq₁_odd hcop hq₁_dvd hq₃_dvd⟩⟩

/-- If `0 < n`, `2 ∣ n`, and two distinct odd primes `p₁ ≠ p₂` divide `n`, then
`OrderClassPoset (DihedralGroup n)` contains a sublattice order-isomorphic to `PentagonN5`. -/
theorem exists_sublattice_pentagonN5_of_two_dvd_of_two_odd_primes {n p₁ p₂ : ℕ} (hn : 0 < n)
    (h2 : 2 ∣ n) (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (ho₁ : Odd p₁) (ho₂ : Odd p₂)
    (hne : p₁ ≠ p₂) (hd₁ : p₁ ∣ n) (hd₂ : p₂ ∣ n) :
    ∃ K : @Sublattice (OrderClassPoset (DihedralGroup n)) (orderClassPosetDihedralLattice hn),
      Nonempty (K ≃o PentagonN5) := by
  have h2p₁ : 2 * p₁ ∣ n := (coprime_two_of_odd ho₁).mul_dvd_of_dvd_of_dvd h2 hd₁
  have h2p₂ : 2 * p₂ ∣ n := (coprime_two_of_odd ho₂).mul_dvd_of_dvd_of_dvd h2 hd₂
  have hcop : Nat.Coprime p₁ p₂ := hp₁.coprime_iff_not_dvd.mpr fun hd =>
    hne ((Nat.prime_dvd_prime_iff_eq hp₁ hp₂).mp hd)
  exact exists_sublattice_pentagonN5_of_coprime_odd_divisors hn
    hp₁.one_lt hp₂.one_lt ho₁ hcop h2p₁ h2p₂

private lemma eq_of_pentagon_odd_gcd {n : ℕ} {a b c : DihedralClassCode n}
    (h2eq : a.hasTwo = b.hasTwo) (hsup : a ⊔ c = b ⊔ c) (hinf : a ⊓ c = b ⊓ c)
    (hg1 : Nat.gcd a.val c.val ≠ 2) (hg2 : Nat.gcd b.val c.val ≠ 2) : a = b := by
  have hfact : ∀ p : ℕ, a.val.factorization p = b.val.factorization p := by
    intro p
    have hs := congrArg (fun x : DihedralClassCode n => x.val.factorization p) hsup
    have hi := congrArg (fun x : DihedralClassCode n => x.val.factorization p) hinf
    simp only [factorization_val_sup, DihedralClassCode.val_inf,
      normDiv_of_ne_two hg1, normDiv_of_ne_two hg2,
      Nat.factorization_gcd a.pos.ne' c.pos.ne',
      Nat.factorization_gcd b.pos.ne' c.pos.ne', Finsupp.inf_apply] at hs hi
    omega
  exact DihedralClassCode.ext h2eq (Nat.eq_of_factorization_eq a.pos.ne' b.pos.ne' hfact)

private lemma hasTwo_of_pentagon_dihedralClassCode {n : ℕ}
    {a b c : DihedralClassCode n} (hab : a < b)
    (hsup : a ⊔ c = b ⊔ c) (hinf : a ⊓ c = b ⊓ c) :
    a.hasTwo = true ∧ b.hasTwo = true ∧ c.hasTwo = true := by
  have ha_le_b : a.hasTwo ≤ b.hasTwo := (DihedralClassCode.le_iff.mp hab.le).1
  have hs := congrArg DihedralClassCode.hasTwo hsup
  have hi := congrArg DihedralClassCode.hasTwo hinf
  simp only [DihedralClassCode.hasTwo_sup, DihedralClassCode.hasTwo_inf] at hs hi
  cases ha2 : a.hasTwo <;> cases hb2 : b.hasTwo <;> cases hc2 : c.hasTwo
  · exfalso
    have ho1 := odd_of_dvd_odd' (DihedralClassCode.odd_of_hasTwo_false ha2)
      (Nat.gcd_dvd_left a.val c.val)
    have ho2 := odd_of_dvd_odd' (DihedralClassCode.odd_of_hasTwo_false hb2)
      (Nat.gcd_dvd_left b.val c.val)
    exact hab.ne (eq_of_pentagon_odd_gcd (ha2.trans hb2.symm) hsup hinf
      (ne_two_of_odd' ho1) (ne_two_of_odd' ho2))
  · exfalso
    have ho1 := odd_of_dvd_odd' (DihedralClassCode.odd_of_hasTwo_false ha2)
      (Nat.gcd_dvd_left a.val c.val)
    have ho2 := odd_of_dvd_odd' (DihedralClassCode.odd_of_hasTwo_false hb2)
      (Nat.gcd_dvd_left b.val c.val)
    exact hab.ne (eq_of_pentagon_odd_gcd (ha2.trans hb2.symm) hsup hinf
      (ne_two_of_odd' ho1) (ne_two_of_odd' ho2))
  · simp_all
  · simp_all
  · simp_all
  · simp_all
  · exfalso
    have ho1 := odd_of_dvd_odd' (DihedralClassCode.odd_of_hasTwo_false hc2)
      (Nat.gcd_dvd_right a.val c.val)
    have ho2 := odd_of_dvd_odd' (DihedralClassCode.odd_of_hasTwo_false hc2)
      (Nat.gcd_dvd_right b.val c.val)
    exact hab.ne (eq_of_pentagon_odd_gcd (ha2.trans hb2.symm) hsup hinf
      (ne_two_of_odd' ho1) (ne_two_of_odd' ho2))
  · exact ⟨rfl, rfl, rfl⟩

private lemma gcd_mul_two_of_odd {a q : ℕ} (ha : Odd a) :
    Nat.gcd a (2 * q) = Nat.gcd a q := by
  refine Nat.dvd_antisymm ?_ (Nat.dvd_gcd (Nat.gcd_dvd_left a q)
    ((Nat.gcd_dvd_right a q).trans (dvd_mul_left q 2)))
  have hodd_g : Odd (Nat.gcd a (2 * q)) := odd_of_dvd_odd' ha (Nat.gcd_dvd_left a (2 * q))
  have hcop : Nat.Coprime (Nat.gcd a (2 * q)) 2 := (coprime_two_of_odd hodd_g).symm
  exact Nat.dvd_gcd (Nat.gcd_dvd_left a (2 * q))
    (hcop.dvd_of_dvd_mul_left (Nat.gcd_dvd_right a (2 * q)))

private lemma pentagon_structure_of_not_four_dvd {n : ℕ} (hn4 : ¬ 4 ∣ n)
    {a b c : DihedralClassCode n} (hab : a < b)
    (hsup : a ⊔ c = b ⊔ c) (hinf : a ⊓ c = b ⊓ c) (hnac : ¬ a ≤ c) :
    a.hasTwo = true ∧ b.hasTwo = true ∧ c.hasTwo = true ∧
      Odd a.val ∧ 1 < a.val ∧ b.val = 2 * a.val ∧
      2 ∣ c.val ∧ Odd (c.val / 2) ∧ 1 < c.val / 2 ∧
      Nat.Coprime a.val (c.val / 2) ∧
      2 * a.val ∣ n ∧ 2 * (c.val / 2) ∣ n ∧
      (a ⊓ c).val = 1 ∧ (a ⊔ c).val = 2 * a.val * (c.val / 2) := by
  obtain ⟨ha2, hb2, hc2⟩ := hasTwo_of_pentagon_dihedralClassCode hab hsup hinf
  have hodd_fact : ∀ p : ℕ, p ≠ 2 → a.val.factorization p = b.val.factorization p := by
    intro p hp
    have hs := congrArg (fun x : DihedralClassCode n => x.val.factorization p) hsup
    have hi := congrArg (fun x : DihedralClassCode n => x.val.factorization p) hinf
    simp only [factorization_val_sup, factorization_val_inf_of_ne_two hp] at hs hi
    omega
  have h2le1 : ∀ x : DihedralClassCode n, x.val.factorization 2 ≤ 1 := by
    intro x
    by_contra h
    have hge2 : 2 ≤ x.val.factorization 2 := by omega
    have h4x : 2 ^ 2 ∣ x.val :=
      (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two x.pos.ne').mpr hge2
    exact hn4 ((show (4 : ℕ) = 2 ^ 2 by norm_num) ▸ h4x.trans x.dvd)
  have ha2_lt_b2 : a.val.factorization 2 < b.val.factorization 2 := by
    by_contra h
    have hba : b.val ∣ a.val := (Nat.factorization_le_iff_dvd b.pos.ne' a.pos.ne').mp fun p =>
      if hp : p = 2 then hp ▸ Nat.le_of_not_lt h else (hodd_fact p hp).symm.le
    exact hab.not_ge (DihedralClassCode.le_iff.mpr ⟨le_of_eq (hb2.trans ha2.symm), hba⟩)
  have ha_2 : a.val.factorization 2 = 0 := by have := h2le1 b; omega
  have hb_2 : b.val.factorization 2 = 1 := by have := h2le1 b; omega
  have hnot2a : ¬ 2 ∣ a.val := by
    rw [Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two a.pos.ne', ha_2]
    decide
  have hodd_a : Odd a.val := by rw [Nat.odd_iff]; omega
  have ha_gt1 : 1 < a.val := by
    by_contra h
    have ha1 : a.val = 1 := by have := a.pos; omega
    exact hnac (DihedralClassCode.le_iff.mpr ⟨le_of_eq (ha2.trans hc2.symm), ha1 ▸ one_dvd c.val⟩)
  have hb_eq : b.val = 2 * a.val := by
    refine Nat.eq_of_factorization_eq b.pos.ne' (mul_pos two_pos a.pos).ne' fun p => ?_
    rw [Nat.factorization_mul two_ne_zero a.pos.ne', Finsupp.coe_add, Pi.add_apply,
      Nat.prime_two.factorization]
    by_cases hp : p = 2
    · subst hp; simp [hb_2, ha_2]
    · simp [hp, hodd_fact p hp]
  have hc_2 : c.val.factorization 2 = 1 := by
    have hs2 := congrArg (fun x : DihedralClassCode n => x.val.factorization 2) hsup
    simp only [factorization_val_sup, ha_2, hb_2] at hs2
    have := h2le1 c
    omega
  have h2c : 2 ∣ c.val :=
    (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two c.pos.ne').mpr (by omega)
  have hc_eq : c.val = 2 * (c.val / 2) := (Nat.mul_div_cancel' h2c).symm
  have hq3_pos : 0 < c.val / 2 := Nat.div_pos (Nat.le_of_dvd c.pos h2c) two_pos
  have hq3_2 : (c.val / 2).factorization 2 = 0 := by
    have hfc := congrArg (fun m : ℕ => m.factorization 2) hc_eq
    rw [Nat.factorization_mul two_ne_zero hq3_pos.ne', Finsupp.coe_add, Pi.add_apply,
      Nat.prime_two.factorization_self, hc_2] at hfc
    omega
  have hodd_q3 : Odd (c.val / 2) := by
    rw [Nat.odd_iff]
    by_contra h
    have h2q : 2 ∣ c.val / 2 := Nat.dvd_of_mod_eq_zero (by omega)
    rw [Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two hq3_pos.ne', hq3_2] at h2q
    omega
  have hq3_gt1 : 1 < c.val / 2 := by
    by_contra h
    have hq1 : c.val / 2 = 1 := by omega
    rw [hq1, mul_one] at hc_eq
    exact c.ne_two hc_eq
  have hcop : Nat.Coprime a.val (c.val / 2) := by
    set g := Nat.gcd a.val (c.val / 2)
    have hodd_g : Odd g := odd_of_dvd_odd' hodd_a (Nat.gcd_dvd_left _ _)
    have hg_ne2 : g ≠ 2 := ne_two_of_odd' hodd_g
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ a.pos
    have hinf_val := congrArg DihedralClassCode.val hinf
    simp only [DihedralClassCode.val_inf] at hinf_val
    rw [hc_eq, gcd_mul_two_of_odd hodd_a, normDiv_of_ne_two hg_ne2, hb_eq,
      Nat.gcd_mul_left 2 a.val (c.val / 2)] at hinf_val
    by_cases h2g : 2 * g = 2
    · exact show g = 1 by omega
    · rw [normDiv_of_ne_two h2g] at hinf_val
      omega
  have hinf_val : (a ⊓ c).val = 1 := by
    rw [DihedralClassCode.val_inf, hc_eq, gcd_mul_two_of_odd hodd_a, hcop]
    rfl
  have hsup_val : (a ⊔ c).val = 2 * a.val * (c.val / 2) := by
    have hcop_ac : Nat.Coprime a.val c.val := by
      rw [hc_eq]
      exact (coprime_two_of_odd hodd_a).symm.mul_right hcop
    rw [DihedralClassCode.val_sup, hcop_ac.lcm_eq_mul]
    conv_lhs => rw [hc_eq]
    ring
  exact ⟨ha2, hb2, hc2, hodd_a, ha_gt1, hb_eq, h2c, hodd_q3, hq3_gt1, hcop,
    hb_eq ▸ b.dvd, hc_eq ▸ c.dvd, hinf_val, hsup_val⟩

private lemma exists_pentagon_codes_of_sublattice {n : ℕ} (hn : 0 < n)
    (K : @Sublattice (OrderClassPoset (DihedralGroup n)) (orderClassPosetDihedralLattice hn))
    (iso : K ≃o PentagonN5) :
    let e := orderClassPosetDihedralOrderIso hn
    let sub := @Sublattice.subtype _ (orderClassPosetDihedralLattice hn) K
    let a := e (sub (iso.symm .a))
    let b := e (sub (iso.symm .b))
    let c := e (sub (iso.symm .c))
    a < b ∧ a ⊔ c = b ⊔ c ∧ a ⊓ c = b ⊓ c ∧ ¬ a ≤ c ∧
      e (sub (iso.symm .bot)) = a ⊓ c ∧
      e (sub (iso.symm .top)) = a ⊔ c := by
  let _ := orderClassPosetDihedralLattice hn
  let e := orderClassPosetDihedralOrderIso hn
  let f : PentagonN5 → DihedralClassCode n := fun x => e (K.subtype (iso.symm x))
  have hf_le : ∀ x y : PentagonN5, f x ≤ f y ↔ x ≤ y := fun x y => by
    dsimp only [f]
    rw [e.map_rel_iff]
    exact iso.symm.map_rel_iff
  have hf_lt : ∀ x y : PentagonN5, f x < f y ↔ x < y := fun x y => by
    dsimp only [f]
    rw [e.lt_iff_lt]
    exact iso.symm.lt_iff_lt
  have hf_sup : ∀ x y : PentagonN5, f (x ⊔ y) = f x ⊔ f y := fun x y => by
    dsimp only [f]
    rw [map_sup, map_sup, orderClassPosetDihedralOrderIso_map_sup]
  have hf_inf : ∀ x y : PentagonN5, f (x ⊓ y) = f x ⊓ f y := fun x y => by
    dsimp only [f]
    rw [map_inf, map_inf, orderClassPosetDihedralOrderIso_map_inf]
  refine ⟨(hf_lt .a .b).mpr PentagonN5.a_lt_b, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hf_sup, ← hf_sup, PentagonN5.a_sup_c, PentagonN5.b_sup_c]
  · rw [← hf_inf, ← hf_inf, PentagonN5.a_inf_c, PentagonN5.b_inf_c]
  · rw [hf_le]; decide
  · rw [← hf_inf, PentagonN5.a_inf_c]
  · rw [← hf_sup, PentagonN5.a_sup_c]

private lemma lcm_div_eq_of_coprime {m q₁ q₃ : ℕ} (hq₁ : q₁ ∣ m) (hq₃ : q₃ ∣ m)
    (hcop : Nat.Coprime q₁ q₃) : Nat.lcm (m / q₁) (m / q₃) = m := by
  refine Nat.dvd_antisymm (Nat.lcm_dvd (Nat.div_dvd_of_dvd hq₁) (Nat.div_dvd_of_dvd hq₃)) ?_
  have h1 : m ∣ q₁ * Nat.lcm (m / q₁) (m / q₃) := by
    calc m = q₁ * (m / q₁) := (Nat.mul_div_cancel' hq₁).symm
      _ ∣ q₁ * Nat.lcm (m / q₁) (m / q₃) := Nat.mul_dvd_mul_left q₁ (Nat.dvd_lcm_left _ _)
  have h2 : m ∣ q₃ * Nat.lcm (m / q₁) (m / q₃) := by
    calc m = q₃ * (m / q₃) := (Nat.mul_div_cancel' hq₃).symm
      _ ∣ q₃ * Nat.lcm (m / q₁) (m / q₃) := Nat.mul_dvd_mul_left q₃ (Nat.dvd_lcm_right _ _)
  have hg : m ∣ Nat.gcd (q₁ * Nat.lcm (m / q₁) (m / q₃)) (q₃ * Nat.lcm (m / q₁) (m / q₃)) :=
    Nat.dvd_gcd h1 h2
  rwa [Nat.gcd_mul_right, hcop, one_mul] at hg

private lemma gcd_div_eq_of_coprime {m q₁ q₃ : ℕ} (hm : 0 < m) (hq₁ : q₁ ∣ m) (hq₃ : q₃ ∣ m)
    (hcop : Nat.Coprime q₁ q₃) : m / (q₁ * q₃) = Nat.gcd (m / q₁) (m / q₃) := by
  have hmul : q₁ * q₃ ∣ m := hcop.mul_dvd_of_dvd_of_dvd hq₁ hq₃
  have hq₁_pos : 0 < q₁ := Nat.pos_of_dvd_of_pos hq₁ hm
  have hq₃_pos : 0 < q₃ := Nat.pos_of_dvd_of_pos hq₃ hm
  have hmul_pos : 0 < q₁ * q₃ := Nat.pos_of_dvd_of_pos hmul hm
  refine Nat.dvd_antisymm (Nat.dvd_gcd ?_ ?_) ?_
  · exact (Nat.mul_dvd_mul_iff_left hq₁_pos).mp <| by
        calc q₁ * (m / (q₁ * q₃)) ∣ q₁ * q₃ * (m / (q₁ * q₃)) :=
              Nat.mul_dvd_mul_right (dvd_mul_right q₁ q₃) _
          _ = q₁ * (m / q₁) := (Nat.mul_div_cancel' hmul).trans (Nat.mul_div_cancel' hq₁).symm
  · exact (Nat.mul_dvd_mul_iff_left hq₃_pos).mp <| by
        calc q₃ * (m / (q₁ * q₃)) ∣ q₁ * q₃ * (m / (q₁ * q₃)) :=
              Nat.mul_dvd_mul_right (dvd_mul_left q₃ q₁) _
          _ = q₃ * (m / q₃) := (Nat.mul_div_cancel' hmul).trans (Nat.mul_div_cancel' hq₃).symm
  · set G := Nat.gcd (m / q₁) (m / q₃)
    have hGq₁ : G * q₁ ∣ m := by
      calc G * q₁ ∣ (m / q₁) * q₁ := Nat.mul_dvd_mul_right (Nat.gcd_dvd_left _ _) q₁
        _ = m := Nat.div_mul_cancel hq₁
    have hGq₃ : G * q₃ ∣ m := by
      calc G * q₃ ∣ (m / q₃) * q₃ := Nat.mul_dvd_mul_right (Nat.gcd_dvd_right _ _) q₃
        _ = m := Nat.div_mul_cancel hq₃
    have hlcm : Nat.lcm (G * q₁) (G * q₃) = G * (q₁ * q₃) := by
      rw [Nat.lcm_mul_left, hcop.lcm_eq_mul]
    have hGmul : G * (q₁ * q₃) ∣ m := hlcm ▸ Nat.lcm_dvd hGq₁ hGq₃
    exact (Nat.mul_dvd_mul_iff_right hmul_pos).mp <|
      hGmul.trans (Nat.div_mul_cancel hmul).symm.dvd

/-- Complete classification of `N₅` sublattices in `OrderClassPoset (DihedralGroup n)` when
`0 < n`, `2 ∣ n`, and `¬ 4 ∣ n`: every sublattice order-isomorphic to `PentagonN5` has its five
vertices explicitly given by coprime odd divisors `q₁, q₃ > 1` dividing `n / 2` (equivalently
`d_u = n / (2 * q₁)` and `d_v = n / (2 * q₃)` with `lcm d_u d_v = n / 2`), and yields two
distinct odd prime divisors of `n`. -/
theorem sublattice_pentagonN5_classification_of_two_dvd_not_four_dvd {n : ℕ} (hn : 0 < n)
    (h2 : 2 ∣ n) (hn4 : ¬ 4 ∣ n)
    (K : @Sublattice (OrderClassPoset (DihedralGroup n)) (orderClassPosetDihedralLattice hn))
    (iso : K ≃o PentagonN5) :
    ∃ q₁ q₃ : ℕ, 1 < q₁ ∧ 1 < q₃ ∧ Odd q₁ ∧ Odd q₃ ∧ Nat.Coprime q₁ q₃ ∧
      q₁ ∣ n / 2 ∧ q₃ ∣ n / 2 ∧
      2 * q₁ ∣ n ∧ 2 * q₃ ∣ n ∧ 2 * q₁ * q₃ ∣ n ∧
      (let d_u := n / (2 * q₁)
       let d_v := n / (2 * q₃)
       2 * d_u ∣ n ∧ 2 * d_v ∣ n ∧ Nat.lcm d_u d_v = n / 2 ∧
         n / q₁ = 2 * d_u ∧ n / (2 * q₁ * q₃) = Nat.gcd d_u d_v) ∧
      (let sub := @Sublattice.subtype _ (orderClassPosetDihedralLattice hn) K
       sub (iso.symm .bot) = OrderClassPoset.mk (reflDihedralSubgroup n n 0) ∧
       sub (iso.symm .a) = OrderClassPoset.mk (reflDihedralSubgroup n (n / q₁) 0) ∧
       sub (iso.symm .b) = OrderClassPoset.mk (reflDihedralSubgroup n (n / (2 * q₁)) 0) ∧
       sub (iso.symm .c) = OrderClassPoset.mk (reflDihedralSubgroup n (n / (2 * q₃)) 0) ∧
       sub (iso.symm .top) =
         OrderClassPoset.mk (reflDihedralSubgroup n (n / (2 * q₁ * q₃)) 0)) ∧
      (∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ Odd p₁ ∧ Odd p₂ ∧ p₁ ≠ p₂ ∧ p₁ ∣ n ∧ p₂ ∣ n) := by
  let _ := orderClassPosetDihedralLattice hn
  let e := orderClassPosetDihedralOrderIso hn
  obtain ⟨hab, hsup, hinf, hnac, hbot_eq, htop_eq⟩ :=
    exists_pentagon_codes_of_sublattice hn K iso
  obtain ⟨ha2, hb2, hc2, hodd_a, ha_gt1, hb_eq, h2c, hodd_q3, hq3_gt1, hcop,
    h2q₁, h2q₃, hinf_val, hsup_val⟩ :=
    pentagon_structure_of_not_four_dvd hn4 hab hsup hinf hnac
  set a := e (K.subtype (iso.symm .a))
  set b := e (K.subtype (iso.symm .b))
  set c := e (K.subtype (iso.symm .c))
  set q₁ := a.val
  set q₃ := c.val / 2
  have h2q₁' : 2 * q₁ ∣ n := h2q₁
  have h2q₃' : 2 * q₃ ∣ n := h2q₃
  have hn2_pos : 0 < n / 2 := Nat.div_pos (Nat.le_of_dvd hn h2) two_pos
  have hq₁_half : q₁ ∣ n / 2 := (Nat.mul_dvd_mul_iff_left two_pos).mp <| by
    rwa [Nat.mul_div_cancel' h2]
  have hq₃_half : q₃ ∣ n / 2 := (Nat.mul_dvd_mul_iff_left two_pos).mp <| by
    rwa [Nat.mul_div_cancel' h2]
  have h2q₁q₃ : 2 * q₁ * q₃ ∣ n := by
    have hlcm : Nat.lcm (2 * q₁) (2 * q₃) = 2 * q₁ * q₃ := by
      rw [Nat.lcm_mul_left, hcop.lcm_eq_mul, mul_assoc]
    exact hlcm ▸ Nat.lcm_dvd h2q₁' h2q₃'
  have hdu_2 : 2 * (n / (2 * q₁)) = n / q₁ := by
    rw [← Nat.div_div_eq_div_mul]
    have h_eq : 2 * (n / 2 / q₁) * q₁ = n := by
      calc 2 * (n / 2 / q₁) * q₁ = 2 * ((n / 2 / q₁) * q₁) := by ring
        _ = 2 * (n / 2) := by rw [Nat.div_mul_cancel hq₁_half]
        _ = n := Nat.mul_div_cancel' h2
    exact (Nat.div_eq_of_eq_mul_left (by omega : 0 < q₁) h_eq.symm).symm
  have hdv_2 : 2 * (n / (2 * q₃)) = n / q₃ := by
    rw [← Nat.div_div_eq_div_mul]
    have h_eq : 2 * (n / 2 / q₃) * q₃ = n := by
      calc 2 * (n / 2 / q₃) * q₃ = 2 * ((n / 2 / q₃) * q₃) := by ring
        _ = 2 * (n / 2) := by rw [Nat.div_mul_cancel hq₃_half]
        _ = n := Nat.mul_div_cancel' h2
    exact (Nat.div_eq_of_eq_mul_left (by omega : 0 < q₃) h_eq.symm).symm
  have hlcm_dudv : Nat.lcm (n / (2 * q₁)) (n / (2 * q₃)) = n / 2 := by
    rw [← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
    exact lcm_div_eq_of_coprime hq₁_half hq₃_half hcop
  have hgcd_dudv : n / (2 * q₁ * q₃) = Nat.gcd (n / (2 * q₁)) (n / (2 * q₃)) := by
    rw [show 2 * q₁ * q₃ = 2 * (q₁ * q₃) by ring, ← Nat.div_div_eq_div_mul,
      ← Nat.div_div_eq_div_mul (m := n), ← Nat.div_div_eq_div_mul (m := n)]
    exact gcd_div_eq_of_coprime hn2_pos hq₁_half hq₃_half hcop
  have hne_q₁ : q₁ ≠ 2 := ne_two_of_odd' hodd_a
  have hne_2q₁ : 2 * q₁ ≠ 2 := by omega
  have hne_2q₃ : 2 * q₃ ≠ 2 := by omega
  have hne_2q₁q₃ : 2 * q₁ * q₃ ≠ 2 := by nlinarith
  have hbot_v : K.subtype (iso.symm .bot) = OrderClassPoset.mk (reflDihedralSubgroup n n 0) := by
    apply e.injective
    rw [show e (K.subtype (iso.symm .bot)) = a ⊓ c from hbot_eq, iso_mk_refl_self hn]
    exact DihedralClassCode.ext (by simp [ha2, hc2]) hinf_val
  have ha_v : K.subtype (iso.symm .a) = OrderClassPoset.mk (reflDihedralSubgroup n (n / q₁) 0) := by
    apply e.injective
    rw [iso_mk_refl_div hn ((dvd_mul_left q₁ 2).trans h2q₁') hne_q₁]
    exact DihedralClassCode.ext ha2 rfl
  have hb_v : K.subtype (iso.symm .b) =
      OrderClassPoset.mk (reflDihedralSubgroup n (n / (2 * q₁)) 0) := by
    apply e.injective
    rw [iso_mk_refl_div hn h2q₁' hne_2q₁]
    exact DihedralClassCode.ext hb2 hb_eq
  have hc_v : K.subtype (iso.symm .c) =
      OrderClassPoset.mk (reflDihedralSubgroup n (n / (2 * q₃)) 0) := by
    apply e.injective
    rw [iso_mk_refl_div hn h2q₃' hne_2q₃]
    exact DihedralClassCode.ext hc2 (Nat.mul_div_cancel' h2c).symm
  have htop_v : K.subtype (iso.symm .top) =
      OrderClassPoset.mk (reflDihedralSubgroup n (n / (2 * q₁ * q₃)) 0) := by
    apply e.injective
    rw [show e (K.subtype (iso.symm .top)) = a ⊔ c from htop_eq,
      iso_mk_refl_div hn h2q₁q₃ hne_2q₁q₃]
    exact DihedralClassCode.ext (by simp [ha2, hc2]) hsup_val
  let p₁ := q₁.minFac
  let p₂ := q₃.minFac
  have hp₁ : p₁.Prime := Nat.minFac_prime (by omega)
  have hp₂ : p₂.Prime := Nat.minFac_prime (by omega)
  have hp₁_q₁ : p₁ ∣ q₁ := Nat.minFac_dvd q₁
  have hp₂_q₃ : p₂ ∣ q₃ := Nat.minFac_dvd q₃
  have ho₁ : Odd p₁ := odd_of_dvd_odd' hodd_a hp₁_q₁
  have ho₂ : Odd p₂ := odd_of_dvd_odd' hodd_q3 hp₂_q₃
  have hp₁_ne_p₂ : p₁ ≠ p₂ := fun heq => by
    have hd1 : p₁ ∣ q₁ := hp₁_q₁
    have hd2 : p₁ ∣ q₃ := heq ▸ hp₂_q₃
    exact hp₁.ne_one (Nat.dvd_one.mp (hcop ▸ Nat.dvd_gcd hd1 hd2))
  refine ⟨q₁, q₃, ha_gt1, hq3_gt1, hodd_a, hodd_q3, hcop, hq₁_half, hq₃_half,
    h2q₁', h2q₃', h2q₁q₃, ?_, ⟨hbot_v, ha_v, hb_v, hc_v, htop_v⟩,
    ⟨p₁, p₂, hp₁, hp₂, ho₁, ho₂, hp₁_ne_p₂,
      hp₁_q₁.trans ((dvd_mul_left q₁ 2).trans h2q₁'),
      hp₂_q₃.trans ((dvd_mul_left q₃ 2).trans h2q₃')⟩⟩
  refine ⟨?_, ?_, hlcm_dudv, hdu_2.symm, hgcd_dudv⟩
  · rw [hdu_2]; exact Nat.div_dvd_of_dvd ((dvd_mul_left q₁ 2).trans h2q₁')
  · rw [hdv_2]; exact Nat.div_dvd_of_dvd ((dvd_mul_left q₃ 2).trans h2q₃')

private lemma exists_odd_prime_of_pentagon_of_four_dvd {n : ℕ} (hn : 0 < n)
    (K : @Sublattice (OrderClassPoset (DihedralGroup n)) (orderClassPosetDihedralLattice hn))
    (iso : K ≃o PentagonN5) :
    ∃ p : ℕ, p.Prime ∧ Odd p ∧ p ∣ n := by
  let _ := orderClassPosetDihedralLattice hn
  by_contra hno
  push Not at hno
  obtain ⟨hab, hsup, hinf, hnac, _, _⟩ := exists_pentagon_codes_of_sublattice hn K iso
  obtain ⟨ha2, hb2, hc2⟩ := hasTwo_of_pentagon_dihedralClassCode hab hsup hinf
  let a := orderClassPosetDihedralOrderIso hn (K.subtype (iso.symm .a))
  let b := orderClassPosetDihedralOrderIso hn (K.subtype (iso.symm .b))
  let c := orderClassPosetDihedralOrderIso hn (K.subtype (iso.symm .c))
  have hodd_zero : ∀ x : DihedralClassCode n, ∀ p : ℕ, p ≠ 2 → x.val.factorization p = 0 := by
    intro x p hp2
    by_contra hne0
    have hp_mem : p ∈ x.val.primeFactors := by
      rw [← Nat.support_factorization, Finsupp.mem_support_iff]
      exact hne0
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hpdvd : p ∣ x.val :=
      (Nat.Prime.dvd_iff_one_le_factorization hp_prime x.pos.ne').mpr (Nat.pos_of_ne_zero hne0)
    have hodd_p : Odd p := by
      rw [Nat.odd_iff]
      rcases hp_prime.eq_two_or_odd with rfl | hmod
      · exact absurd rfl hp2
      · exact hmod
    exact hno p hp_prime hodd_p (hpdvd.trans x.dvd)
  have hcomp : a ≤ c ∨ c ≤ a := by
    rcases le_total (a.val.factorization 2) (c.val.factorization 2) with h2ac | h2ca
    · left
      refine DihedralClassCode.le_iff.mpr ⟨le_of_eq (ha2.trans hc2.symm), ?_⟩
      exact (Nat.factorization_le_iff_dvd a.pos.ne' c.pos.ne').mp fun p =>
        if hp : p = 2 then hp ▸ h2ac else by simp [hodd_zero a p hp, hodd_zero c p hp]
    · right
      refine DihedralClassCode.le_iff.mpr ⟨le_of_eq (hc2.trans ha2.symm), ?_⟩
      exact (Nat.factorization_le_iff_dvd c.pos.ne' a.pos.ne').mp fun p =>
        if hp : p = 2 then hp ▸ h2ca else by simp [hodd_zero c p hp, hodd_zero a p hp]
  rcases hcomp with hac | hca
  · exact hnac hac
  · have hcb : c ≤ b := hca.trans hab.le
    have hf_le : ∀ x y : PentagonN5,
        orderClassPosetDihedralOrderIso hn (K.subtype (iso.symm x)) ≤
          orderClassPosetDihedralOrderIso hn (K.subtype (iso.symm y)) ↔ x ≤ y := fun x y => by
      rw [(orderClassPosetDihedralOrderIso hn).map_rel_iff]
      exact iso.symm.map_rel_iff
    have hcb' : PentagonN5.c ≤ PentagonN5.b := (hf_le .c .b).mp hcb
    revert hcb'; decide

/-- Characterization of when `OrderClassPoset (DihedralGroup n)` (`0 < n`) contains a sublattice
order-isomorphic to `PentagonN5`. -/
theorem exists_sublattice_pentagonN5_orderClassPoset_dihedral_iff {n : ℕ} (hn : 0 < n) :
    (∃ K : @Sublattice (OrderClassPoset (DihedralGroup n)) (orderClassPosetDihedralLattice hn),
        Nonempty (K ≃o PentagonN5)) ↔
      (4 ∣ n ∧ ∃ p : ℕ, p.Prime ∧ Odd p ∧ p ∣ n) ∨
        (2 ∣ n ∧ ¬ 4 ∣ n ∧
          ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ Odd p ∧ Odd q ∧ p ≠ q ∧ p ∣ n ∧ q ∣ n) := by
  constructor
  · rintro ⟨K, ⟨iso⟩⟩
    by_cases h4 : 4 ∣ n
    · exact Or.inl ⟨h4, exists_odd_prime_of_pentagon_of_four_dvd hn K iso⟩
    · obtain ⟨hab, hsup, hinf, hnac, _, _⟩ := exists_pentagon_codes_of_sublattice hn K iso
      obtain ⟨_, _, _, _, _, _, _, _, _, _, h2q₁, _, _, _⟩ :=
        pentagon_structure_of_not_four_dvd h4 hab hsup hinf hnac
      have h2 : 2 ∣ n := (dvd_mul_right 2 _).trans h2q₁
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _,
          ⟨p₁, p₂, hp₁, hp₂, ho₁, ho₂, hne, hd₁, hd₂⟩⟩ :=
        sublattice_pentagonN5_classification_of_two_dvd_not_four_dvd hn h2 h4 K iso
      exact Or.inr ⟨h2, h4, p₁, p₂, hp₁, hp₂, ho₁, ho₂, hne, hd₁, hd₂⟩
  · rintro (⟨h4, p, hp, hp_odd, hpn⟩ | ⟨h2, _, p, q, hp, hq, ho₁, ho₂, hne, hpn, hqn⟩)
    · exact exists_sublattice_pentagonN5_of_four_dvd_of_odd_prime_dvd hn h4 hp hp_odd hpn
    · exact exists_sublattice_pentagonN5_of_two_dvd_of_two_odd_primes hn h2 hp hq ho₁ ho₂ hne
        hpn hqn

/-- Under the hypothesis that at least one odd prime divides `n`,
`OrderClassPoset (DihedralGroup n)` contains a sublattice order-isomorphic to `PentagonN5` iff
`4 ∣ n` or `2 ∣ n` with at least two distinct odd prime divisors of `n`. -/
theorem exists_sublattice_pentagonN5_orderClassPoset_dihedral_iff_of_odd_prime_dvd
    {n : ℕ} (hn : 0 < n) (hp : ∃ p : ℕ, p.Prime ∧ Odd p ∧ p ∣ n) :
    (∃ K : @Sublattice (OrderClassPoset (DihedralGroup n)) (orderClassPosetDihedralLattice hn),
        Nonempty (K ≃o PentagonN5)) ↔
      4 ∣ n ∨
        (2 ∣ n ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ Odd p ∧ Odd q ∧ p ≠ q ∧ p ∣ n ∧ q ∣ n) := by
  rw [exists_sublattice_pentagonN5_orderClassPoset_dihedral_iff hn]
  constructor
  · rintro (⟨h4, _⟩ | ⟨h2, _, htwo⟩)
    · exact Or.inl h4
    · exact Or.inr ⟨h2, htwo⟩
  · rintro (h4 | ⟨h2, htwo⟩)
    · exact Or.inl ⟨h4, hp⟩
    · by_cases h4 : 4 ∣ n
      · exact Or.inl ⟨h4, hp⟩
      · exact Or.inr ⟨h2, h4, htwo⟩

/-! ### 4. Complete Characterization of Modularity and Distributivity -/

private lemma not_odd_prime_dvd_pow_two {p α : ℕ} (hp : p.Prime) (ho : Odd p) : ¬ p ∣ 2 ^ α := by
  intro hd
  have h2 : p ∣ 2 := hp.dvd_of_dvd_pow hd
  rcases (Nat.dvd_prime Nat.prime_two).mp h2 with rfl | rfl
  · exact hp.ne_one rfl
  · exact absurd ho (by decide)

private lemma dihedral_distributive_arith_iff_not_pentagon {n : ℕ} (hn : 0 < n) :
    ((∃ α : ℕ, n = 2 ^ α) ∨ Odd n ∨
        (∃ p α : ℕ, p.Prime ∧ Odd p ∧ 1 ≤ α ∧ n = 2 * p ^ α)) ↔
      ¬ ((4 ∣ n ∧ ∃ p : ℕ, p.Prime ∧ Odd p ∧ p ∣ n) ∨
          (2 ∣ n ∧ ¬ 4 ∣ n ∧
            ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ Odd p ∧ Odd q ∧ p ≠ q ∧ p ∣ n ∧ q ∣ n)) := by
  constructor
  · rintro (⟨α, rfl⟩ | hodd | ⟨p, α, hp, ho, hα, rfl⟩)
    · rintro (⟨_, p, hp, ho, hpdvd⟩ | ⟨_, _, p, _, hp, _, ho, _, _, hpdvd, _⟩)
      · exact not_odd_prime_dvd_pow_two hp ho hpdvd
      · exact not_odd_prime_dvd_pow_two hp ho hpdvd
    · rintro (⟨h4, _⟩ | ⟨h2, _⟩)
      · have h2 : 2 ∣ n := (by decide : 2 ∣ 4).trans h4
        rw [Nat.odd_iff] at hodd; omega
      · rw [Nat.odd_iff] at hodd; omega
    · rintro (⟨h4, _⟩ | ⟨_, _, q₁, q₂, hq₁, hq₂, ho₁, ho₂, hne, hd₁, hd₂⟩)
      · have h2p : 2 ∣ p ^ α := (Nat.mul_dvd_mul_iff_left two_pos).mp <| by
          simpa using h4
        have h2p' : 2 ∣ p := Nat.prime_two.dvd_of_dvd_pow h2p
        rw [Nat.odd_iff] at ho; omega
      · have hq₁_p : q₁ = p := by
          rcases (hq₁.dvd_mul.mp hd₁) with h2 | hpα
          · rcases (Nat.dvd_prime Nat.prime_two).mp h2 with rfl | rfl
            · exact absurd hq₁.ne_one (by decide)
            · exact absurd ho₁ (by decide)
          · exact (Nat.prime_dvd_prime_iff_eq hq₁ hp).mp (hq₁.dvd_of_dvd_pow hpα)
        have hq₂_p : q₂ = p := by
          rcases (hq₂.dvd_mul.mp hd₂) with h2 | hpα
          · rcases (Nat.dvd_prime Nat.prime_two).mp h2 with rfl | rfl
            · exact absurd hq₂.ne_one (by decide)
            · exact absurd ho₂ (by decide)
          · exact (Nat.prime_dvd_prime_iff_eq hq₂ hp).mp (hq₂.dvd_of_dvd_pow hpα)
        exact hne (hq₁_p.trans hq₂_p.symm)
  · intro hnot
    set β := n.factorization 2
    have hpow_dvd : 2 ^ β ∣ n :=
      (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hn.ne').mpr le_rfl
    set m := n / 2 ^ β
    have hm_eq : 2 ^ β * m = n := Nat.mul_div_cancel' hpow_dvd
    have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd hn hpow_dvd) (pow_pos two_pos β)
    have hm_2 : m.factorization 2 = 0 := by
      have hfc := congrArg (fun k : ℕ => k.factorization 2) hm_eq
      rw [Nat.factorization_mul (pow_ne_zero β two_ne_zero) hm_pos.ne', Finsupp.coe_add,
        Pi.add_apply, Nat.prime_two.factorization_pow, Finsupp.single_eq_same] at hfc
      change β + m.factorization 2 = β at hfc
      omega
    have hm_odd : Odd m := by
      rw [Nat.odd_iff]
      by_contra h
      have h2m : 2 ∣ m := Nat.dvd_of_mod_eq_zero (by omega)
      rw [Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two hm_pos.ne', hm_2] at h2m
      omega
    by_cases hm1 : m = 1
    · left; exact ⟨β, by rw [← hm_eq, hm1, mul_one]⟩
    · have hm_gt1 : 1 < m := by omega
      rcases lt_trichotomy β 1 with hβ0 | hβ1 | hβ2
      · have hβ_zero : β = 0 := by omega
        right; left
        rw [← hm_eq, hβ_zero, pow_zero, one_mul]
        exact hm_odd
      · have hm_n : n = 2 * m := by rw [← hm_eq, hβ1, pow_one]
        have h2n : 2 ∣ n := ⟨m, hm_n⟩
        have hn4 : ¬ 4 ∣ n := fun h4 => by
          have h2m : 2 ∣ m := by rw [hm_n] at h4; omega
          rw [Nat.odd_iff] at hm_odd; omega
        set p := m.minFac
        have hp : p.Prime := Nat.minFac_prime (by omega)
        have hpm : p ∣ m := Nat.minFac_dvd m
        have hp_odd : Odd p := odd_of_dvd_odd' hm_odd hpm
        set α := m.factorization p
        have hα_pos : 1 ≤ α := (Nat.Prime.dvd_iff_one_le_factorization hp hm_pos.ne').mp hpm
        have hpα_dvd : p ^ α ∣ m :=
          (Nat.Prime.pow_dvd_iff_le_factorization hp hm_pos.ne').mpr le_rfl
        set r := m / p ^ α
        have hr_eq : p ^ α * r = m := Nat.mul_div_cancel' hpα_dvd
        have hr_pos : 0 < r := Nat.div_pos (Nat.le_of_dvd hm_pos hpα_dvd) (pow_pos hp.pos α)
        have hr_p : r.factorization p = 0 := by
          have hfc := congrArg (fun k : ℕ => k.factorization p) hr_eq
          rw [Nat.factorization_mul (pow_ne_zero α hp.ne_zero) hr_pos.ne', Finsupp.coe_add,
            Pi.add_apply, hp.factorization_pow, Finsupp.single_eq_same] at hfc
          change α + r.factorization p = α at hfc
          omega
        by_cases hr1 : r = 1
        · right; right
          exact ⟨p, α, hp, hp_odd, hα_pos, by rw [hm_n, ← hr_eq, hr1, mul_one]⟩
        · exfalso
          set q := r.minFac
          have hq : q.Prime := Nat.minFac_prime (by omega)
          have hqr : q ∣ r := Nat.minFac_dvd r
          have hqm : q ∣ m := hqr.trans (hr_eq ▸ dvd_mul_left r (p ^ α))
          have hq_odd : Odd q := odd_of_dvd_odd' hm_odd hqm
          have hp_ne_q : p ≠ q := fun heq => by
            have hpr : p ∣ r := heq ▸ hqr
            rw [Nat.Prime.dvd_iff_one_le_factorization hp hr_pos.ne', hr_p] at hpr
            omega
          exact hnot (Or.inr ⟨h2n, hn4, p, q, hp, hq, hp_odd, hq_odd, hp_ne_q,
            hpm.trans (hm_n ▸ dvd_mul_left m 2), hqm.trans (hm_n ▸ dvd_mul_left m 2)⟩)
      · exfalso
        have h4n : 4 ∣ n := (show (4 : ℕ) = 2 ^ 2 by norm_num) ▸
          (Nat.pow_dvd_pow 2 (by omega : 2 ≤ β)).trans hpow_dvd
        set p := m.minFac
        have hp : p.Prime := Nat.minFac_prime (by omega)
        have hpm : p ∣ m := Nat.minFac_dvd m
        have hp_odd : Odd p := odd_of_dvd_odd' hm_odd hpm
        exact hnot (Or.inl ⟨h4n, p, hp, hp_odd, hpm.trans (hm_eq ▸ dvd_mul_left m (2 ^ β))⟩)

/-- Complete characterization of modularity for `OrderClassPoset (DihedralGroup n)` (`0 < n`). -/
theorem isModularLattice_orderClassPoset_dihedral_iff {n : ℕ} (hn : 0 < n) :
    @IsModularLattice (OrderClassPoset (DihedralGroup n)) (orderClassPosetDihedralLattice hn) ↔
      (∃ α : ℕ, n = 2 ^ α) ∨ Odd n ∨
        (∃ p α : ℕ, p.Prime ∧ Odd p ∧ 1 ≤ α ∧ n = 2 * p ^ α) := by
  let _ := orderClassPosetDihedralLattice hn
  rw [isModularLattice_iff_forall_sublattice_pentagonN5,
    dihedral_distributive_arith_iff_not_pentagon hn,
    ← exists_sublattice_pentagonN5_orderClassPoset_dihedral_iff hn]
  push Not
  rfl

/-- Complete characterization of distributivity for `OrderClassPoset (DihedralGroup n)`
(`0 < n`). -/
theorem isDistribLattice_orderClassPoset_dihedral_iff {n : ℕ} (hn : 0 < n) :
    @IsDistribLattice (OrderClassPoset (DihedralGroup n)) (orderClassPosetDihedralLattice hn) ↔
      (∃ α : ℕ, n = 2 ^ α) ∨ Odd n ∨
        (∃ p α : ℕ, p.Prime ∧ Odd p ∧ 1 ≤ α ∧ n = 2 * p ^ α) := by
  rw [← isDistribLattice_orderClassPoset_dihedral_iff_isModularLattice hn]
  exact isModularLattice_orderClassPoset_dihedral_iff hn

/-- Bundled `DistribLattice` existence form of the characterization for `0 < n`. -/
theorem nonempty_distribLattice_orderClassPoset_dihedral_iff {n : ℕ} (hn : 0 < n) :
    (∃ D : DistribLattice (OrderClassPoset (DihedralGroup n)),
        D.toLattice = orderClassPosetDihedralLattice hn) ↔
      (∃ α : ℕ, n = 2 ^ α) ∨ Odd n ∨
        (∃ p α : ℕ, p.Prime ∧ Odd p ∧ 1 ≤ α ∧ n = 2 * p ^ α) := by
  rw [← isDistribLattice_orderClassPoset_dihedral_iff hn]
  constructor
  · rintro ⟨D, hD⟩
    rw [← hD]
    exact DistribLattice.toIsDistribLattice
  · intro hdist
    exact ⟨@IsDistribLattice.toDistribLattice _ (orderClassPosetDihedralLattice hn) hdist, rfl⟩

/-! ### 5. Concrete Non-Vacuity Witnesses (`n = 1, 2, 4, 3, 6, 18, 12, 30`) -/

/-- Witness (`n = 1 = 2^0`): `OrderClassPoset (DihedralGroup 1)` is modular. -/
theorem isModularLattice_orderClassPoset_dihedral_one :
    @IsModularLattice (OrderClassPoset (DihedralGroup 1))
      (orderClassPosetDihedralLattice Nat.one_pos) :=
  (isDistribLattice_orderClassPoset_dihedral_iff_isModularLattice Nat.one_pos).mpr
    isDistribLattice_orderClassPoset_dihedral_one

/-- Witness (`n = 2 = 2^1`): `OrderClassPoset (DihedralGroup 2)` is distributive. -/
theorem isDistribLattice_orderClassPoset_dihedral_two :
    @IsDistribLattice (OrderClassPoset (DihedralGroup 2))
      (orderClassPosetDihedralLattice (n := 2) (by decide)) :=
  (isDistribLattice_orderClassPoset_dihedral_iff (n := 2) (by decide)).mpr
    (Or.inl ⟨1, by decide⟩)

/-- Witness (`n = 2 = 2^1`): `OrderClassPoset (DihedralGroup 2)` is modular. -/
theorem isModularLattice_orderClassPoset_dihedral_two :
    @IsModularLattice (OrderClassPoset (DihedralGroup 2))
      (orderClassPosetDihedralLattice (n := 2) (by decide)) :=
  (isDistribLattice_orderClassPoset_dihedral_iff_isModularLattice (n := 2) (by decide)).mpr
    isDistribLattice_orderClassPoset_dihedral_two

/-- Witness (`n = 4 = 2^2`): `OrderClassPoset (DihedralGroup 4)` is distributive. -/
theorem isDistribLattice_orderClassPoset_dihedral_four :
    @IsDistribLattice (OrderClassPoset (DihedralGroup 4))
      (orderClassPosetDihedralLattice (n := 4) (by decide)) :=
  (isDistribLattice_orderClassPoset_dihedral_iff (n := 4) (by decide)).mpr
    (Or.inl ⟨2, by decide⟩)

/-- Witness (`n = 4 = 2^2`): `OrderClassPoset (DihedralGroup 4)` is modular. -/
theorem isModularLattice_orderClassPoset_dihedral_four :
    @IsModularLattice (OrderClassPoset (DihedralGroup 4))
      (orderClassPosetDihedralLattice (n := 4) (by decide)) :=
  (isDistribLattice_orderClassPoset_dihedral_iff_isModularLattice (n := 4) (by decide)).mpr
    isDistribLattice_orderClassPoset_dihedral_four

/-- Witness (`n = 3`, odd): `OrderClassPoset (DihedralGroup 3)` is modular. -/
theorem isModularLattice_orderClassPoset_dihedral_three :
    @IsModularLattice (OrderClassPoset (DihedralGroup 3))
      (orderClassPosetDihedralLattice (n := 3) (by decide)) :=
  (isDistribLattice_orderClassPoset_dihedral_iff_isModularLattice (n := 3) (by decide)).mpr
    isDistribLattice_orderClassPoset_dihedral_three

/-- Witness (`n = 6 = 2 * 3^1`): `OrderClassPoset (DihedralGroup 6)` is distributive. -/
theorem isDistribLattice_orderClassPoset_dihedral_six :
    @IsDistribLattice (OrderClassPoset (DihedralGroup 6))
      (orderClassPosetDihedralLattice (n := 6) (by decide)) :=
  (isDistribLattice_orderClassPoset_dihedral_iff (n := 6) (by decide)).mpr
    (Or.inr (Or.inr ⟨3, 1, by decide, by decide, by decide, by decide⟩))

/-- Witness (`n = 6 = 2 * 3^1`): `OrderClassPoset (DihedralGroup 6)` is modular. -/
theorem isModularLattice_orderClassPoset_dihedral_six :
    @IsModularLattice (OrderClassPoset (DihedralGroup 6))
      (orderClassPosetDihedralLattice (n := 6) (by decide)) :=
  (isDistribLattice_orderClassPoset_dihedral_iff_isModularLattice (n := 6) (by decide)).mpr
    isDistribLattice_orderClassPoset_dihedral_six

/-- Witness (`n = 18 = 2 * 3^2`): `OrderClassPoset (DihedralGroup 18)` is distributive. -/
theorem isDistribLattice_orderClassPoset_dihedral_eighteen :
    @IsDistribLattice (OrderClassPoset (DihedralGroup 18))
      (orderClassPosetDihedralLattice (n := 18) (by decide)) :=
  (isDistribLattice_orderClassPoset_dihedral_iff (n := 18) (by decide)).mpr
    (Or.inr (Or.inr ⟨3, 2, by decide, by decide, by decide, by decide⟩))

/-- Witness (`n = 18 = 2 * 3^2`): `OrderClassPoset (DihedralGroup 18)` is modular. -/
theorem isModularLattice_orderClassPoset_dihedral_eighteen :
    @IsModularLattice (OrderClassPoset (DihedralGroup 18))
      (orderClassPosetDihedralLattice (n := 18) (by decide)) :=
  (isDistribLattice_orderClassPoset_dihedral_iff_isModularLattice (n := 18) (by decide)).mpr
    isDistribLattice_orderClassPoset_dihedral_eighteen

/-- Explicit `N₅` sublattice witness for `n = 12` (`4 ∣ 12`, `3 ∣ 12`). -/
noncomputable def fig2PentagonSublattice_twelve :
    @Sublattice (OrderClassPoset (DihedralGroup 12))
      (orderClassPosetDihedralLattice (n := 12) (by decide)) :=
  fig2PentagonSublattice (n := 12) (p := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Witness (`n = 12`): `fig2PentagonSublattice_twelve` is order-isomorphic to `PentagonN5`. -/
theorem nonempty_orderIso_fig2PentagonSublattice_twelve :
    Nonempty (fig2PentagonSublattice_twelve ≃o PentagonN5) :=
  ⟨fig2PentagonSublatticeOrderIso (n := 12) (p := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide)⟩

/-- Witness (`n = 12`): `OrderClassPoset (DihedralGroup 12)` is not modular. -/
theorem not_isModularLattice_orderClassPoset_dihedral_twelve :
    ¬ @IsModularLattice (OrderClassPoset (DihedralGroup 12))
      (orderClassPosetDihedralLattice (n := 12) (by decide)) := by
  let _ := orderClassPosetDihedralLattice (n := 12) (by decide)
  rw [isModularLattice_iff_forall_sublattice_pentagonN5]
  push Not
  exact ⟨fig2PentagonSublattice_twelve, nonempty_orderIso_fig2PentagonSublattice_twelve⟩

/-- Witness (`n = 12`): `OrderClassPoset (DihedralGroup 12)` is not distributive. -/
theorem not_isDistribLattice_orderClassPoset_dihedral_twelve :
    ¬ @IsDistribLattice (OrderClassPoset (DihedralGroup 12))
      (orderClassPosetDihedralLattice (n := 12) (by decide)) := by
  rw [← isDistribLattice_orderClassPoset_dihedral_iff_isModularLattice (n := 12) (by decide)]
  exact not_isModularLattice_orderClassPoset_dihedral_twelve

/-- Explicit `N₅` sublattice witness for `n = 30` (`2 ∣ 30`, `¬ 4 ∣ 30`, `q₁ = 3, q₃ = 5`). -/
noncomputable def fig3PentagonSublattice_thirty :
    @Sublattice (OrderClassPoset (DihedralGroup 30))
      (orderClassPosetDihedralLattice (n := 30) (by decide)) :=
  fig3PentagonSublattice (n := 30) (q₁ := 3) (q₃ := 5)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Witness (`n = 30`): `fig3PentagonSublattice_thirty` is order-isomorphic to `PentagonN5`. -/
theorem nonempty_orderIso_fig3PentagonSublattice_thirty :
    Nonempty (fig3PentagonSublattice_thirty ≃o PentagonN5) :=
  ⟨fig3PentagonSublatticeOrderIso (n := 30) (q₁ := 3) (q₃ := 5)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩

/-- Witness (`n = 30`): `OrderClassPoset (DihedralGroup 30)` is not modular. -/
theorem not_isModularLattice_orderClassPoset_dihedral_thirty :
    ¬ @IsModularLattice (OrderClassPoset (DihedralGroup 30))
      (orderClassPosetDihedralLattice (n := 30) (by decide)) := by
  let _ := orderClassPosetDihedralLattice (n := 30) (by decide)
  rw [isModularLattice_iff_forall_sublattice_pentagonN5]
  push Not
  exact ⟨fig3PentagonSublattice_thirty, nonempty_orderIso_fig3PentagonSublattice_thirty⟩

/-- Witness (`n = 30`): `OrderClassPoset (DihedralGroup 30)` is not distributive. -/
theorem not_isDistribLattice_orderClassPoset_dihedral_thirty :
    ¬ @IsDistribLattice (OrderClassPoset (DihedralGroup 30))
      (orderClassPosetDihedralLattice (n := 30) (by decide)) := by
  rw [← isDistribLattice_orderClassPoset_dihedral_iff_isModularLattice (n := 30) (by decide)]
  exact not_isModularLattice_orderClassPoset_dihedral_thirty

end Papers.arxiv_2603_06179
