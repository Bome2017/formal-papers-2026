module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shihan Kanungo, "Classifying Groups of
   Certain Orders", arXiv:2606.25230 (v1), https://arxiv.org/abs/2606.25230. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Finite.GroupEnumeration
public import PaperLib.GroupTheory.PGroup.MaximalClassTwo
public import PaperLib.GroupTheory.SpecificGroups.PrimeCube
public import PaperLib.GroupTheory.SpecificGroups.Quaternion

import PaperLib.GroupTheory.Torsion.Homocyclic
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import TauCeti.Data.ZMod.MulCastHom

/-!
# Classification of Groups of Order $p$, $p^2$, and $p^3$

This module formalizes the classification of groups of order $p$, $p^2$, and $p^3$ for a prime
$p$:

1. **Abelian groups of order $p^2$ and $p^3$**: complete classification via elementary divisor
   decomposition into $\mathbb{Z}/p^2\mathbb{Z}$ and $(\mathbb{Z}/p\mathbb{Z})^2$ (order $p^2$)
   and into $\mathbb{Z}/p^3\mathbb{Z}$, $\mathbb{Z}/p^2\mathbb{Z} \times \mathbb{Z}/p\mathbb{Z}$,
   and $(\mathbb{Z}/p\mathbb{Z})^3$ (order $p^3$), distinguished by maximal element orders
   ($p^3$, $p^2$, and $p$).
2. **Groups of order $8$ and the quaternion group $Q_8$**: classification of non-abelian groups
   of order $8$ into $D_4$ and $Q_8$, verification of the quaternion multiplication rules
   $-1 = i^2 = j^2 = k^2 = ijk$, exhibition of all six subgroups of $Q_8$, proof that every
   subgroup of $Q_8$ is normal despite $Q_8$ being non-abelian, and the count $f(8) = 5$.
3. **Non-abelian groups of order $p^3$ for odd primes $p$**: classification into the Heisenberg
   group $\mathrm{Heis}(\mathbb{Z}/p\mathbb{Z})$ and the modular maximal-cyclic group
   $G_p \cong \mathrm{Mod}_{p, 0}$, explicit unitriangular $3 \times 3$ and upper-triangular
   $2 \times 2$ matrix models over $\mathbb{Z}/p\mathbb{Z}$ and $\mathbb{Z}/p^2\mathbb{Z}$,
   the uniform count $f(p^3) = 5$ for every prime $p$, and the small $p$-power summary
   $f(p) = 1$, $f(p^2) = 2$, $f(p^3) = 5$.

## Main declarations

- `AbelianPrimeSqTypeI`, `AbelianPrimeSqTypeII`, `not_mulEquiv_abelian_prime_sq`,
  `prime_sq_classification`, `numGroups_prime_sq`: classification and enumeration of groups of
  order $p^2$.
- `AbelianPrimeCubeTypeI`, `AbelianPrimeCubeTypeII`, `AbelianPrimeCubeTypeIII`,
  `abelianPrimeCubeTypeI_max_order`, `abelianPrimeCubeTypeII_max_order`,
  `abelianPrimeCubeTypeIII_max_order`, `pairwise_not_mulEquiv_abelian_prime_cube`,
  `abelian_prime_cube_classification`: classification of abelian groups of order $p^3$.
- `nonabelian_order_eight_classification`, `numGroups_eight`, `q8NegOne`, `q8I`, `q8J`, `q8K`,
  `quaternionGroup_two_card`, `quaternionGroup_two_elements`, `quaternionGroup_two_relations`,
  `not_isMulCommutative_quaternionGroup_two`, `forall_subgroup_normal_quaternionGroup_two`,
  `quaternionGroup_two_subgroups`: classification of groups of order $8$ and properties of $Q_8$.
- `nonabelian_prime_cube_classification`, `heisenbergMatrixSubgroup`,
  `heisenbergGroup_mulEquiv_matrixSubgroup`, `mem_heisenbergMatrixSubgroup_iff`,
  `affineModPrimeSqUnit`, `affineModPrimeSqSubgroup`, `mem_affineModPrimeSqSubgroup_iff_congr`,
  `modularMaximalCyclicGroup_mulEquiv_affineSubgroup`,
  `nonabelian_prime_cube_matrix_classification`, `numGroups_prime`, `numGroups_prime_cube`,
  `numGroups_prime_summary`: classification and matrix models for non-abelian groups of order
  $p^3$ ($p \neq 2$) and small $p$-power group counts.

All statements are proved under standard Lean axioms.

## Source correspondence

- `groups.tex` Section 6
  (`\section{Groups of Order $p^3$}`, lines 511–543, `arXiv:2606.25230v1`): abelian
  classifications for orders $p^2$ and $p^3$, non-abelian order-$8$ classification (`D_4` and
  `Q_8`, quaternion relations, and six normal subgroups), non-abelian odd-$p^3$ classification
  (`\mathrm{Heis}(\mathbb{Z}/p\mathbb{Z})` and `G_p` matrix models), and small $p$-power counts
  `f(p) = 1`, `f(p^2) = 2`, `f(p^3) = 5`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2606_25230

open scoped DirectSum

/-! ### 1. Canonical Abelian Models and Elementary-Divisor Helpers -/

/-- The cyclic group $\mathbb{Z}/p^2\mathbb{Z}$, written multiplicatively. -/
abbrev AbelianPrimeSqTypeI (p : ℕ) : Type :=
  Multiplicative (ZMod (p ^ 2))

/-- The elementary abelian group $\mathbb{Z}/p\mathbb{Z} \times \mathbb{Z}/p\mathbb{Z}$, written
multiplicatively. -/
abbrev AbelianPrimeSqTypeII (p : ℕ) : Type :=
  Multiplicative (ZMod p) × Multiplicative (ZMod p)

/-- The cyclic group $\mathbb{Z}/p^3\mathbb{Z}$, written multiplicatively. -/
abbrev AbelianPrimeCubeTypeI (p : ℕ) : Type :=
  Multiplicative (ZMod (p ^ 3))

/-- The direct product $\mathbb{Z}/p^2\mathbb{Z} \times \mathbb{Z}/p\mathbb{Z}$, written
multiplicatively. -/
abbrev AbelianPrimeCubeTypeII (p : ℕ) : Type :=
  Multiplicative (ZMod (p ^ 2)) × Multiplicative (ZMod p)

/-- The elementary abelian group $(\mathbb{Z}/p\mathbb{Z})^3$, written multiplicatively. -/
abbrev AbelianPrimeCubeTypeIII (p : ℕ) : Type :=
  Multiplicative (ZMod p) × Multiplicative (ZMod p) × Multiplicative (ZMod p)

/-- Cardinality of `AbelianPrimeSqTypeI p` for prime `p`. -/
theorem natCard_abelianPrimeSqTypeI {p : ℕ} (hp : p.Prime) :
    Nat.card (AbelianPrimeSqTypeI p) = p ^ 2 := by
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  simp

/-- Cardinality of `AbelianPrimeSqTypeII p` for prime `p`. -/
theorem natCard_abelianPrimeSqTypeII {p : ℕ} (hp : p.Prime) :
    Nat.card (AbelianPrimeSqTypeII p) = p ^ 2 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  simp [sq]

/-- Cardinality of `AbelianPrimeCubeTypeI p` for prime `p`. -/
theorem natCard_abelianPrimeCubeTypeI {p : ℕ} (hp : p.Prime) :
    Nat.card (AbelianPrimeCubeTypeI p) = p ^ 3 := by
  have : NeZero (p ^ 3) := ⟨pow_ne_zero 3 hp.ne_zero⟩
  simp

/-- Cardinality of `AbelianPrimeCubeTypeII p` for prime `p`. -/
theorem natCard_abelianPrimeCubeTypeII {p : ℕ} (hp : p.Prime) :
    Nat.card (AbelianPrimeCubeTypeII p) = p ^ 3 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  simp [pow_succ]

/-- Cardinality of `AbelianPrimeCubeTypeIII p` for prime `p`. -/
theorem natCard_abelianPrimeCubeTypeIII {p : ℕ} (hp : p.Prime) :
    Nat.card (AbelianPrimeCubeTypeIII p) = p ^ 3 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  simp [pow_succ, mul_assoc]

private lemma zmod_pow_nsmul_eq_zero (p k : ℕ) (x : ZMod (p ^ k)) : (p ^ k) • x = 0 := by
  rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]

private lemma mult_zmod_pow_eq_one (p k : ℕ) (x : Multiplicative (ZMod (p ^ k))) :
    x ^ (p ^ k) = 1 :=
  Multiplicative.toAdd.injective (zmod_pow_nsmul_eq_zero p k (Multiplicative.toAdd x))

private lemma mult_zmod_prime_pow_eq_one (p : ℕ) (x : Multiplicative (ZMod p)) : x ^ p = 1 :=
  Multiplicative.toAdd.injective <| by
    simp only [toAdd_pow, toAdd_one, nsmul_eq_mul, ZMod.natCast_self, zero_mul]

private lemma orderOf_ofAdd_one_zmod_pow {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    orderOf (Multiplicative.ofAdd (1 : ZMod (p ^ k))) = p ^ k := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  have h1 : 1 < p ^ k := one_lt_pow₀ hp.one_lt (by omega)
  have hpos : 0 < p ^ k := pow_pos hp.pos k
  refine orderOf_eq_of_pow_and_pow_div_prime (mult_zmod_pow_eq_one p k _) fun q hq hdvd hdiv1 ↦ ?_
  have hcast : ((p ^ k / q : ℕ) : ZMod (p ^ k)) = 0 := by
    have h := congrArg Multiplicative.toAdd hdiv1
    simpa [nsmul_eq_mul] using h
  have hdvd' : p ^ k ∣ p ^ k / q := (ZMod.natCast_eq_zero_iff _ _).mp hcast
  have hle : p ^ k ≤ p ^ k / q := Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd hpos hdvd) hq.pos) hdvd'
  have hlt : p ^ k / q < p ^ k := Nat.div_lt_self hpos hq.one_lt
  omega

private lemma orderOf_ofAdd_one_zmod {p : ℕ} (hp : p.Prime) :
    orderOf (Multiplicative.ofAdd (1 : ZMod p)) = p := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have h1 : 1 < p := hp.one_lt
  refine orderOf_eq_of_pow_and_pow_div_prime (mult_zmod_prime_pow_eq_one p _) ?_
  intro q hq hdvd hdiv1
  have hcast : ((p / q : ℕ) : ZMod p) = 0 := by
    have h := congrArg Multiplicative.toAdd hdiv1
    simpa [nsmul_eq_mul] using h
  have hdvd' : p ∣ p / q := (ZMod.natCast_eq_zero_iff _ _).mp hcast
  have hle : p ≤ p / q := Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd hp.pos hdvd) hq.pos) hdvd'
  have hlt : p / q < p := Nat.div_lt_self hp.pos hq.one_lt
  omega

/-- Maximal element order in `AbelianPrimeCubeTypeI p` is $p^3$. -/
theorem abelianPrimeCubeTypeI_max_order {p : ℕ} (hp : p.Prime) :
    (∀ x : AbelianPrimeCubeTypeI p, orderOf x ≤ p ^ 3) ∧
      ∃ x : AbelianPrimeCubeTypeI p, orderOf x = p ^ 3 := by
  refine ⟨fun x ↦ orderOf_le_of_pow_eq_one (pow_pos hp.pos 3) (mult_zmod_pow_eq_one p 3 x), ?_⟩
  exact ⟨Multiplicative.ofAdd 1, orderOf_ofAdd_one_zmod_pow hp (by decide)⟩

/-- Maximal element order in `AbelianPrimeCubeTypeII p` is $p^2$. -/
theorem abelianPrimeCubeTypeII_max_order {p : ℕ} (hp : p.Prime) :
    (∀ x : AbelianPrimeCubeTypeII p, orderOf x ≤ p ^ 2) ∧
      ∃ x : AbelianPrimeCubeTypeII p, orderOf x = p ^ 2 := by
  refine ⟨fun x ↦ orderOf_le_of_pow_eq_one (pow_pos hp.pos 2) ?_, ?_⟩
  · ext
    · exact mult_zmod_pow_eq_one p 2 x.1
    · change x.2 ^ (p ^ 2) = 1
      have h2 : p ^ 2 = p * p := sq p
      calc x.2 ^ (p ^ 2) = x.2 ^ (p * p) := congrArg (x.2 ^ ·) h2
        _ = (x.2 ^ p) ^ p := pow_mul _ _ _
        _ = 1 := by rw [mult_zmod_prime_pow_eq_one p x.2, one_pow]
  · refine ⟨(Multiplicative.ofAdd 1, 1), ?_⟩
    rw [Prod.orderOf_mk, orderOf_one, Nat.lcm_one_right, orderOf_ofAdd_one_zmod_pow hp (by decide)]

/-- Maximal element order in `AbelianPrimeCubeTypeIII p` is $p$. -/
theorem abelianPrimeCubeTypeIII_max_order {p : ℕ} (hp : p.Prime) :
    (∀ x : AbelianPrimeCubeTypeIII p, orderOf x ≤ p) ∧
      ∃ x : AbelianPrimeCubeTypeIII p, orderOf x = p := by
  refine ⟨fun x ↦ orderOf_le_of_pow_eq_one hp.pos ?_, ?_⟩
  · exact Prod.ext (mult_zmod_prime_pow_eq_one p x.1)
      (Prod.ext (mult_zmod_prime_pow_eq_one p x.2.1) (mult_zmod_prime_pow_eq_one p x.2.2))
  · refine ⟨(Multiplicative.ofAdd 1, 1, 1), ?_⟩
    rw [Prod.orderOf_mk, Prod.orderOf_mk, orderOf_one, Nat.lcm_one_right, Nat.lcm_one_right,
      orderOf_ofAdd_one_zmod hp]

/-- The two abelian groups of order $p^2$ are not isomorphic. -/
theorem not_mulEquiv_abelian_prime_sq {p : ℕ} (hp : p.Prime) :
    ¬ Nonempty (AbelianPrimeSqTypeI p ≃* AbelianPrimeSqTypeII p) := by
  rintro ⟨e⟩
  have hx : (e (Multiplicative.ofAdd (1 : ZMod (p ^ 2)))) ^ p = 1 :=
    Prod.ext (mult_zmod_prime_pow_eq_one p _) (mult_zmod_prime_pow_eq_one p _)
  rw [← map_pow, map_eq_one_iff e e.injective] at hx
  have hord := orderOf_ofAdd_one_zmod_pow hp (by decide : 1 ≤ 2)
  have hdvd : p ^ 2 ∣ p := hord ▸ orderOf_dvd_of_pow_eq_one hx
  have hle : p ^ 2 ≤ p := Nat.le_of_dvd hp.pos hdvd
  nlinarith [hp.one_lt]

/-- The three abelian groups of order $p^3$ are pairwise non-isomorphic because their maximal
element orders are $p^3$, $p^2$, and $p$. -/
theorem pairwise_not_mulEquiv_abelian_prime_cube {p : ℕ} (hp : p.Prime) :
    ¬ Nonempty (AbelianPrimeCubeTypeI p ≃* AbelianPrimeCubeTypeII p) ∧
      ¬ Nonempty (AbelianPrimeCubeTypeI p ≃* AbelianPrimeCubeTypeIII p) ∧
      ¬ Nonempty (AbelianPrimeCubeTypeII p ≃* AbelianPrimeCubeTypeIII p) := by
  have hp_lt : p < p ^ 2 := by nlinarith [hp.one_lt]
  have hp2_lt : p ^ 2 < p ^ 3 := by nlinarith [hp.one_lt]
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨e⟩
    obtain ⟨x, hx⟩ := (abelianPrimeCubeTypeI_max_order hp).2
    have hle := (abelianPrimeCubeTypeII_max_order hp).1 (e x)
    rw [MulEquiv.orderOf_eq, hx] at hle
    omega
  · rintro ⟨e⟩
    obtain ⟨x, hx⟩ := (abelianPrimeCubeTypeI_max_order hp).2
    have hle := (abelianPrimeCubeTypeIII_max_order hp).1 (e x)
    rw [MulEquiv.orderOf_eq, hx] at hle
    omega
  · rintro ⟨e⟩
    obtain ⟨x, hx⟩ := (abelianPrimeCubeTypeII_max_order hp).2
    have hle := (abelianPrimeCubeTypeIII_max_order hp).1 (e x)
    rw [MulEquiv.orderOf_eq, hx] at hle
    omega

private lemma isMulCommutative_of_mulEquiv {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) [hG : IsMulCommutative G] : IsMulCommutative H :=
  ⟨⟨fun x y ↦ e.symm.injective
    (by simp only [map_mul]; exact hG.is_comm.comm (e.symm x) (e.symm y))⟩⟩

private noncomputable def piEquivFin {κ : Type*} [Fintype κ] (β : κ → Type*)
    [∀ i, AddCommGroup (β i)] :
    (∀ i : κ, β i) ≃+ ∀ j : Fin (Fintype.card κ), β ((Fintype.equivFin κ).symm j) where
  toFun f j := f ((Fintype.equivFin κ).symm j)
  invFun g i :=
    (congrArg β ((Fintype.equivFin κ).symm_apply_apply i)).mp (g (Fintype.equivFin κ i))
  left_inv f := funext fun i ↦ by
    have h : ∀ (j : κ) (hj : j = i), (congrArg β hj).mp (f j) = f i := by
      rintro j rfl
      rfl
    exact h _ ((Fintype.equivFin κ).symm_apply_apply i)
  right_inv g := funext fun j ↦ by
    have h : ∀ (j' : Fin (Fintype.card κ))
        (hj : (Fintype.equivFin κ).symm j' = (Fintype.equivFin κ).symm j),
        (congrArg β hj).mp (g j') = g j := by
      intro j' hj
      have hj_eq : j' = j := (Fintype.equivFin κ).symm.injective hj
      subst hj_eq
      rfl
    exact h _ ((Fintype.equivFin κ).symm_apply_apply ((Fintype.equivFin κ).symm j))
  map_add' _ _ := rfl

private lemma prime_power_factors_of_natCard_eq {p m : ℕ} (hp : p.Prime)
    {A : Type*} [AddCommGroup A] (hcard : Nat.card A = p ^ m) :
    ∃ (n : ℕ) (d : Fin n → ℕ), (∀ j, 1 ≤ d j) ∧ (∑ j : Fin n, d j = m) ∧
      Nonempty (A ≃+ ∀ j : Fin n, ZMod (p ^ d j)) := by
  classical
  have hne0 : Nat.card A ≠ 0 := by rw [hcard]; exact pow_ne_zero m hp.ne_zero
  have : Finite A := Nat.finite_of_card_ne_zero hne0
  have hbound : ∀ x : A, (p ^ m) • x = 0 := fun x ↦ by
    have hd : orderOf (Multiplicative.ofAdd x) ∣ Nat.card (Multiplicative A) :=
      orderOf_dvd_natCard _
    rw [Nat.card_congr Multiplicative.toAdd, hcard] at hd
    have hpow : (Multiplicative.ofAdd x) ^ (p ^ m) = 1 :=
      orderOf_dvd_iff_pow_eq_one.mp hd
    exact Multiplicative.ofAdd.injective (by simpa using hpow)
  obtain ⟨κ, e, he, ⟨φ⟩⟩ :=
    AddCommGroup.exists_addEquiv_directSum_zmod_prime_pow_of_pow_nsmul_eq_zero hp m hbound
  have : Finite (⨁ i : κ, ZMod (p ^ e i)) := Finite.of_equiv A φ.toEquiv
  have hκ_inj : Function.Injective
      (fun i : κ ↦ (DirectSum.of (fun j ↦ ZMod (p ^ e j)) i (1 : ZMod (p ^ e i)) :
        ⨁ j : κ, ZMod (p ^ e j))) := by
    intro i j hij
    by_contra hne
    have h0 := congrArg (fun f : ⨁ r : κ, ZMod (p ^ e r) ↦ f i) hij
    rw [DirectSum.of_eq_same, DirectSum.of_eq_of_ne _ _ _ hne] at h0
    have h1 : 1 < p ^ e i := one_lt_pow₀ hp.one_lt (by have := (he i).1; omega)
    have hne10 : (1 : ZMod (p ^ e i)) ≠ 0 := by
      intro h10
      have h10' : ((1 : ℕ) : ZMod (p ^ e i)) = 0 := by simpa using h10
      have hdvd : p ^ e i ∣ 1 := (ZMod.natCast_eq_zero_iff 1 (p ^ e i)).mp h10'
      have hle : p ^ e i ≤ 1 := Nat.le_of_dvd zero_lt_one hdvd
      omega
    exact hne10 h0
  have : Finite κ := Finite.of_injective _ hκ_inj
  let _ : Fintype κ := Fintype.ofFinite κ
  let n : ℕ := Fintype.card κ
  let σ : Fin n ≃ κ := (Fintype.equivFin κ).symm
  let d : Fin n → ℕ := fun j ↦ e (σ j)
  have hd : ∀ j, 1 ≤ d j := fun j ↦ (he (σ j)).1
  let ψ₁ : (⨁ i : κ, ZMod (p ^ e i)) ≃+ (∀ i : κ, ZMod (p ^ e i)) :=
    { toEquiv := DFinsupp.equivFunOnFintype
      map_add' := fun _ _ ↦ rfl }
  let ψ : A ≃+ ∀ j : Fin n, ZMod (p ^ d j) := (φ.trans ψ₁).trans (piEquivFin _)
  have hcard_pi : Nat.card (∀ j : Fin n, ZMod (p ^ d j)) = p ^ (∑ j : Fin n, d j) := by
    rw [Nat.card_pi]
    have hfac : ∀ j : Fin n, Nat.card (ZMod (p ^ d j)) = p ^ d j := fun j ↦ by
      have : NeZero (p ^ d j) := ⟨pow_ne_zero (d j) hp.ne_zero⟩
      exact Nat.card_zmod (p ^ d j)
    simp_rw [hfac, Finset.prod_pow_eq_pow_sum]
  have hpow_eq : p ^ (∑ j : Fin n, d j) = p ^ m := by
    rw [← hcard_pi, ← Nat.card_congr ψ.toEquiv, hcard]
  exact ⟨n, d, hd, Nat.pow_right_injective hp.two_le hpow_eq, ⟨ψ⟩⟩

private def piFinOneAddEquiv (β : Fin 1 → Type*) [∀ j, AddCommGroup (β j)] :
    (∀ j : Fin 1, β j) ≃+ β 0 where
  toFun f := f 0
  invFun x j := (Fin.eq_zero j).symm ▸ x
  left_inv f := funext fun j ↦ by
    rw [Fin.eq_zero j]
  right_inv _ := rfl
  map_add' _ _ := rfl

private def piFinTwoAddEquiv (β : Fin 2 → Type*) [∀ j, AddCommGroup (β j)] :
    (∀ j : Fin 2, β j) ≃+ β 0 × β 1 where
  toFun f := (f 0, f 1)
  invFun x j :=
    match j with
    | ⟨0, _⟩ => x.1
    | ⟨1, _⟩ => x.2
  left_inv f := by
    ext j
    fin_cases j <;> rfl
  right_inv x := by
    rcases x with ⟨a, b⟩
    rfl
  map_add' _ _ := rfl

private def piFinThreeAddEquiv (β : Fin 3 → Type*) [∀ j, AddCommGroup (β j)] :
    (∀ j : Fin 3, β j) ≃+ β 0 × β 1 × β 2 where
  toFun f := (f 0, f 1, f 2)
  invFun x j :=
    match j with
    | ⟨0, _⟩ => x.1
    | ⟨1, _⟩ => x.2.1
    | ⟨2, _⟩ => x.2.2
  left_inv f := by
    ext j
    fin_cases j <;> rfl
  right_inv x := by
    rcases x with ⟨a, b, c⟩
    rfl
  map_add' _ _ := rfl

/-! ### 2. Classification of Groups of Order $p^2$ and Abelian Groups of Order $p^3$ -/

/-- Every group of order $p^2$ ($p$ prime) is isomorphic to $\mathbb{Z}/p^2\mathbb{Z}$ or
$\mathbb{Z}/p\mathbb{Z} \times \mathbb{Z}/p\mathbb{Z}$. -/
theorem prime_sq_classification {p : ℕ} (hp : p.Prime) {G : Type*} [Group G]
    (hcard : Nat.card G = p ^ 2) :
    Nonempty (G ≃* AbelianPrimeSqTypeI p) ∨ Nonempty (G ≃* AbelianPrimeSqTypeII p) := by
  have : Fact p.Prime := ⟨hp⟩
  have hcomm : IsMulCommutative G := IsPGroup.isMulCommutative_of_card_eq_prime_sq hcard
  let _ : CommGroup G := { ‹Group G› with mul_comm := fun a b ↦ hcomm.is_comm.comm a b }
  have hcardA : Nat.card (Additive G) = p ^ 2 := by
    rw [Nat.card_congr Additive.toMul, hcard]
  obtain ⟨n, d, hd, hsum, ⟨ψ⟩⟩ := prime_power_factors_of_natCard_eq hp hcardA
  have hn_le : n ≤ 2 := by
    calc n = ∑ _ : Fin n, 1 := by simp
      _ ≤ ∑ j : Fin n, d j := Finset.sum_le_sum fun j _ ↦ hd j
      _ = 2 := hsum
  have hn_pos : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0
    simp at hsum
  interval_cases n
  · left
    have hd0 : d 0 = 2 := by simpa using hsum
    let ψ' : Additive G ≃+ ZMod (p ^ 2) :=
      (ψ.trans (piFinOneAddEquiv _)).trans (hd0 ▸ AddEquiv.refl (ZMod (p ^ d 0)))
    exact ⟨{
      toFun := fun g ↦ Multiplicative.ofAdd (ψ' (Additive.ofMul g))
      invFun := fun y ↦ Additive.toMul (ψ'.symm (Multiplicative.toAdd y))
      left_inv := fun g ↦ ψ'.symm_apply_apply (Additive.ofMul g)
      right_inv := fun y ↦ ψ'.apply_symm_apply (Multiplicative.toAdd y)
      map_mul' := fun g₁ g₂ ↦ ψ'.map_add (Additive.ofMul g₁) (Additive.ofMul g₂) }⟩
  · right
    rw [Fin.sum_univ_two] at hsum
    have hd0 : 1 ≤ d 0 := hd 0
    have hd1 : 1 ≤ d 1 := hd 1
    have h0 : d 0 = 1 := by omega
    have h1 : d 1 = 1 := by omega
    let e0 : ZMod (p ^ d 0) ≃+ ZMod p := by
      rw [h0, pow_one]
    let e1 : ZMod (p ^ d 1) ≃+ ZMod p := by
      rw [h1, pow_one]
    let ψ' : Additive G ≃+ ZMod p × ZMod p :=
      (ψ.trans (piFinTwoAddEquiv _)).trans (e0.prodCongr e1)
    exact ⟨{
      toFun := fun g ↦ Multiplicative.ofAdd (ψ' (Additive.ofMul g))
      invFun := fun y ↦ Additive.toMul (ψ'.symm (Multiplicative.toAdd y))
      left_inv := fun g ↦ ψ'.symm_apply_apply (Additive.ofMul g)
      right_inv := fun y ↦ ψ'.apply_symm_apply (Multiplicative.toAdd y)
      map_mul' := fun g₁ g₂ ↦ ψ'.map_add (Additive.ofMul g₁) (Additive.ofMul g₂) }⟩

/-- Every abelian group of order $p^3$ ($p$ prime) is isomorphic to $\mathbb{Z}/p^3\mathbb{Z}$,
$\mathbb{Z}/p^2\mathbb{Z} \times \mathbb{Z}/p\mathbb{Z}$, or $(\mathbb{Z}/p\mathbb{Z})^3$. -/
theorem abelian_prime_cube_classification {p : ℕ} (hp : p.Prime) {G : Type*} [Group G]
    [hcomm : IsMulCommutative G] (hcard : Nat.card G = p ^ 3) :
    Nonempty (G ≃* AbelianPrimeCubeTypeI p) ∨
      Nonempty (G ≃* AbelianPrimeCubeTypeII p) ∨
      Nonempty (G ≃* AbelianPrimeCubeTypeIII p) := by
  let _ : CommGroup G := { ‹Group G› with mul_comm := fun a b ↦ hcomm.is_comm.comm a b }
  have hcardA : Nat.card (Additive G) = p ^ 3 := by
    rw [Nat.card_congr Additive.toMul, hcard]
  obtain ⟨n, d, hd, hsum, ⟨ψ⟩⟩ := prime_power_factors_of_natCard_eq hp hcardA
  have hn_le : n ≤ 3 := by
    calc n = ∑ _ : Fin n, 1 := by simp
      _ ≤ ∑ j : Fin n, d j := Finset.sum_le_sum fun j _ ↦ hd j
      _ = 3 := hsum
  have hn_pos : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0
    simp at hsum
  interval_cases n
  · left
    have hd0 : d 0 = 3 := by simpa using hsum
    let ψ' : Additive G ≃+ ZMod (p ^ 3) :=
      (ψ.trans (piFinOneAddEquiv _)).trans (hd0 ▸ AddEquiv.refl (ZMod (p ^ d 0)))
    exact ⟨{
      toFun := fun g ↦ Multiplicative.ofAdd (ψ' (Additive.ofMul g))
      invFun := fun y ↦ Additive.toMul (ψ'.symm (Multiplicative.toAdd y))
      left_inv := fun g ↦ ψ'.symm_apply_apply (Additive.ofMul g)
      right_inv := fun y ↦ ψ'.apply_symm_apply (Multiplicative.toAdd y)
      map_mul' := fun g₁ g₂ ↦ ψ'.map_add (Additive.ofMul g₁) (Additive.ofMul g₂) }⟩
  · right; left
    rw [Fin.sum_univ_two] at hsum
    have hd0 : 1 ≤ d 0 := hd 0
    have hd1 : 1 ≤ d 1 := hd 1
    have hcases : (d 0 = 2 ∧ d 1 = 1) ∨ (d 0 = 1 ∧ d 1 = 2) := by omega
    rcases hcases with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · let e0 : ZMod (p ^ d 0) ≃+ ZMod (p ^ 2) := by rw [h0]
      let e1 : ZMod (p ^ d 1) ≃+ ZMod p := by rw [h1, pow_one]
      let ψ' : Additive G ≃+ ZMod (p ^ 2) × ZMod p :=
        (ψ.trans (piFinTwoAddEquiv _)).trans (e0.prodCongr e1)
      exact ⟨{
        toFun := fun g ↦ Multiplicative.ofAdd (ψ' (Additive.ofMul g))
        invFun := fun y ↦ Additive.toMul (ψ'.symm (Multiplicative.toAdd y))
        left_inv := fun g ↦ ψ'.symm_apply_apply (Additive.ofMul g)
        right_inv := fun y ↦ ψ'.apply_symm_apply (Multiplicative.toAdd y)
        map_mul' := fun g₁ g₂ ↦ ψ'.map_add (Additive.ofMul g₁) (Additive.ofMul g₂) }⟩
    · let e0 : ZMod (p ^ d 0) ≃+ ZMod p := by rw [h0, pow_one]
      let e1 : ZMod (p ^ d 1) ≃+ ZMod (p ^ 2) := by rw [h1]
      let ψ' : Additive G ≃+ ZMod (p ^ 2) × ZMod p :=
        ((ψ.trans (piFinTwoAddEquiv _)).trans (e0.prodCongr e1)).trans (AddEquiv.prodComm)
      exact ⟨{
        toFun := fun g ↦ Multiplicative.ofAdd (ψ' (Additive.ofMul g))
        invFun := fun y ↦ Additive.toMul (ψ'.symm (Multiplicative.toAdd y))
        left_inv := fun g ↦ ψ'.symm_apply_apply (Additive.ofMul g)
        right_inv := fun y ↦ ψ'.apply_symm_apply (Multiplicative.toAdd y)
        map_mul' := fun g₁ g₂ ↦ ψ'.map_add (Additive.ofMul g₁) (Additive.ofMul g₂) }⟩
  · right; right
    rw [Fin.sum_univ_three] at hsum
    have hd0 : 1 ≤ d 0 := hd 0
    have hd1 : 1 ≤ d 1 := hd 1
    have hd2 : 1 ≤ d 2 := hd 2
    have h0 : d 0 = 1 := by omega
    have h1 : d 1 = 1 := by omega
    have h2 : d 2 = 1 := by omega
    let e0 : ZMod (p ^ d 0) ≃+ ZMod p := by rw [h0, pow_one]
    let e1 : ZMod (p ^ d 1) ≃+ ZMod p := by rw [h1, pow_one]
    let e2 : ZMod (p ^ d 2) ≃+ ZMod p := by rw [h2, pow_one]
    let ψ' : Additive G ≃+ ZMod p × ZMod p × ZMod p :=
      (ψ.trans (piFinThreeAddEquiv _)).trans (e0.prodCongr (e1.prodCongr e2))
    exact ⟨{
      toFun := fun g ↦ Multiplicative.ofAdd (ψ' (Additive.ofMul g))
      invFun := fun y ↦ Additive.toMul (ψ'.symm (Multiplicative.toAdd y))
      left_inv := fun g ↦ ψ'.symm_apply_apply (Additive.ofMul g)
      right_inv := fun y ↦ ψ'.apply_symm_apply (Multiplicative.toAdd y)
      map_mul' := fun g₁ g₂ ↦ ψ'.map_add (Additive.ofMul g₁) (Additive.ofMul g₂) }⟩

/-! ### 3. Groups of Order $8$ and the Quaternion Group $Q_8$ -/

/-- Classification of non-abelian groups of order $8$: every non-commutative group of order $8$
is isomorphic to $D_4$ (`DihedralGroup 4`) or $Q_8$ (`QuaternionGroup 2`). -/
theorem nonabelian_order_eight_classification {G : Type*} [Group G]
    (hcard : Nat.card G = 8) (hnc : ¬ IsMulCommutative G) :
    Nonempty (G ≃* DihedralGroup 4) ∨ Nonempty (G ≃* QuaternionGroup 2) :=
  (Group.not_isMulCommutative_iff_of_natCard_eq_eight hcard).mp hnc

/-- There are exactly $5$ groups of order $8$ up to isomorphism:
$\mathbb{Z}/8\mathbb{Z}$, $\mathbb{Z}/4\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z}$,
$(\mathbb{Z}/2\mathbb{Z})^3$, $D_4$, and $Q_8$. -/
theorem numGroups_eight : Group.numGroups 8 = 5 := by
  let F : Fin 5 → Type := fun i ↦
    match i with
    | ⟨0, _⟩ => AbelianPrimeCubeTypeI 2
    | ⟨1, _⟩ => AbelianPrimeCubeTypeII 2
    | ⟨2, _⟩ => AbelianPrimeCubeTypeIII 2
    | ⟨3, _⟩ => DihedralGroup 4
    | ⟨4, _⟩ => QuaternionGroup 2
  let _ : ∀ i : Fin 5, Group (F i) := fun i ↦
    match i with
    | ⟨0, _⟩ => inferInstanceAs (Group (AbelianPrimeCubeTypeI 2))
    | ⟨1, _⟩ => inferInstanceAs (Group (AbelianPrimeCubeTypeII 2))
    | ⟨2, _⟩ => inferInstanceAs (Group (AbelianPrimeCubeTypeIII 2))
    | ⟨3, _⟩ => inferInstanceAs (Group (DihedralGroup 4))
    | ⟨4, _⟩ => inferInstanceAs (Group (QuaternionGroup 2))
  have hcard : ∀ i : Fin 5, Nat.card (F i) = 8 := by
    intro i
    fin_cases i
    · exact natCard_abelianPrimeCubeTypeI Nat.prime_two
    · exact natCard_abelianPrimeCubeTypeII Nat.prime_two
    · exact natCard_abelianPrimeCubeTypeIII Nat.prime_two
    · rw [Nat.card_eq_fintype_card, DihedralGroup.card]
    · rw [QuaternionGroup.nat_card]
  obtain ⟨h01, h02, h12⟩ := pairwise_not_mulEquiv_abelian_prime_cube Nat.prime_two
  have hncD : ¬ IsMulCommutative (DihedralGroup 4) := by
    intro hcomm
    have h := hcomm.is_comm.comm (DihedralGroup.r (1 : ZMod 4)) (DihedralGroup.sr 0)
    rw [DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r, DihedralGroup.sr.injEq] at h
    exact absurd h (by decide)
  have hncQ : ¬ IsMulCommutative (QuaternionGroup 2) :=
    (QuaternionGroup.commutative_iff (n := 2)).not.mpr (by decide)
  have hnot_DQ : ¬ Nonempty (DihedralGroup 4 ≃* QuaternionGroup 2) := fun ⟨e⟩ ↦
    QuaternionGroup.not_nonempty_mulEquiv_dihedralGroup (by decide : (2 : ℕ) ≠ 0) ⟨e.symm⟩
  have hinj : ∀ i j : Fin 5, Nonempty (F i ≃* F j) → i = j := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd hij h01
    · exact absurd hij h02
    · exact absurd (isMulCommutative_of_mulEquiv hij.some) hncD
    · exact absurd (isMulCommutative_of_mulEquiv hij.some) hncQ
    · exact absurd ⟨hij.some.symm⟩ h01
    · rfl
    · exact absurd hij h12
    · exact absurd (isMulCommutative_of_mulEquiv hij.some) hncD
    · exact absurd (isMulCommutative_of_mulEquiv hij.some) hncQ
    · exact absurd ⟨hij.some.symm⟩ h02
    · exact absurd ⟨hij.some.symm⟩ h12
    · rfl
    · exact absurd (isMulCommutative_of_mulEquiv hij.some) hncD
    · exact absurd (isMulCommutative_of_mulEquiv hij.some) hncQ
    · exact absurd (isMulCommutative_of_mulEquiv hij.some.symm) hncD
    · exact absurd (isMulCommutative_of_mulEquiv hij.some.symm) hncD
    · exact absurd (isMulCommutative_of_mulEquiv hij.some.symm) hncD
    · rfl
    · exact absurd hij hnot_DQ
    · exact absurd (isMulCommutative_of_mulEquiv hij.some.symm) hncQ
    · exact absurd (isMulCommutative_of_mulEquiv hij.some.symm) hncQ
    · exact absurd (isMulCommutative_of_mulEquiv hij.some.symm) hncQ
    · exact absurd ⟨hij.some.symm⟩ hnot_DQ
    · rfl
  have hsurj : ∀ (G : Type) [Group G], Nat.card G = 8 → ∃ i : Fin 5, Nonempty (G ≃* F i) := by
    intro G _ hG
    by_cases hcomm : IsMulCommutative G
    · rcases abelian_prime_cube_classification Nat.prime_two hG with h0 | h1 | h2
      · exact ⟨0, h0⟩
      · exact ⟨1, h1⟩
      · exact ⟨2, h2⟩
    · rcases nonabelian_order_eight_classification hG hcomm with hD | hQ
      · exact ⟨3, hD⟩
      · exact ⟨4, hQ⟩
  have h := Group.numGroups_eq_card_of_family.{0, 0, 0} (by decide : (8 : ℕ) ≠ 0) F hcard hinj hsurj
  simpa using h

/-- The central involution $-1 = a_2$ in `QuaternionGroup 2`. -/
@[expose] def q8NegOne : QuaternionGroup 2 :=
  QuaternionGroup.a 2

/-- The quaternion unit $i = a_1$ in `QuaternionGroup 2`. -/
@[expose] def q8I : QuaternionGroup 2 :=
  QuaternionGroup.a 1

/-- The quaternion unit $j = xa_0$ in `QuaternionGroup 2`. -/
@[expose] def q8J : QuaternionGroup 2 :=
  QuaternionGroup.xa 0

/-- The quaternion unit $k = xa_3$ in `QuaternionGroup 2`. -/
@[expose] def q8K : QuaternionGroup 2 :=
  QuaternionGroup.xa 3

/-- The quaternion group $Q_8$ (`QuaternionGroup 2`) has order $8$. -/
theorem quaternionGroup_two_card : Nat.card (QuaternionGroup 2) = 8 := by
  rw [QuaternionGroup.nat_card]

/-- The $8$ elements of $Q_8$ are $\{1, -1, i, j, k, -i, -j, -k\}$. -/
theorem quaternionGroup_two_elements (g : QuaternionGroup 2) :
    g = 1 ∨ g = q8NegOne ∨ g = q8I ∨ g = q8J ∨ g = q8K ∨
      g = q8NegOne * q8I ∨ g = q8NegOne * q8J ∨ g = q8NegOne * q8K := by
  rcases g with m | m <;> fin_cases m
  · exact Or.inl rfl
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inl rfl)
  · right; right; right; right; right; left
    change QuaternionGroup.a 3 = QuaternionGroup.a 2 * QuaternionGroup.a 1
    rw [QuaternionGroup.a_mul_a]
    decide
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · right; right; right; right; right; right; right
    change QuaternionGroup.xa 1 = QuaternionGroup.a 2 * QuaternionGroup.xa 3
    rw [QuaternionGroup.a_mul_xa]
    decide
  · right; right; right; right; right; right; left
    change QuaternionGroup.xa 2 = QuaternionGroup.a 2 * QuaternionGroup.xa 0
    rw [QuaternionGroup.a_mul_xa]
    decide
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))

/-- The quaternion group $Q_8$ satisfies $-1 \neq 1$, $(-1)^2 = 1$, $-1 \in Z(Q_8)$, and
$i^2 = j^2 = k^2 = ijk = -1$. -/
theorem quaternionGroup_two_relations :
    q8NegOne ≠ 1 ∧ q8NegOne ^ 2 = 1 ∧ q8NegOne ∈ Subgroup.center (QuaternionGroup 2) ∧
      q8I ^ 2 = q8NegOne ∧ q8J ^ 2 = q8NegOne ∧ q8K ^ 2 = q8NegOne ∧
      q8I * q8J * q8K = q8NegOne := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    rw [q8NegOne, QuaternionGroup.one_def, QuaternionGroup.a.injEq] at h
    exact absurd h (by decide)
  · rw [q8NegOne, sq, QuaternionGroup.a_mul_a, QuaternionGroup.one_def, QuaternionGroup.a.injEq]
    decide
  · rw [QuaternionGroup.center_eq_zpowers_a (by decide : 2 ≤ 2)]
    exact Subgroup.mem_zpowers (QuaternionGroup.a ((2 : ℕ) : ZMod (2 * 2)))
  · rw [q8I, q8NegOne, sq, QuaternionGroup.a_mul_a, QuaternionGroup.a.injEq]
    decide
  · rw [q8J, q8NegOne, sq, QuaternionGroup.xa_mul_xa, QuaternionGroup.a.injEq]
    decide
  · rw [q8K, q8NegOne, sq, QuaternionGroup.xa_mul_xa, QuaternionGroup.a.injEq]
    decide
  · rw [q8I, q8J, q8K, q8NegOne, QuaternionGroup.a_mul_xa, QuaternionGroup.xa_mul_xa,
      QuaternionGroup.a.injEq]
    decide

/-- The quaternion group $Q_8$ is non-abelian. -/
theorem not_isMulCommutative_quaternionGroup_two :
    ¬ IsMulCommutative (QuaternionGroup 2) :=
  (QuaternionGroup.commutative_iff (n := 2)).not.mpr (by decide)

/-- Every subgroup of $Q_8$ (`QuaternionGroup 2`) is normal. -/
theorem forall_subgroup_normal_quaternionGroup_two (H : Subgroup (QuaternionGroup 2)) :
    H.Normal := by
  have hdvd : Nat.card H ∣ 8 :=
    quaternionGroup_two_card ▸ Subgroup.card_subgroup_dvd_card H
  have hmem : Nat.card H ∈ (8 : ℕ).divisors := Nat.mem_divisors.mpr ⟨hdvd, by decide⟩
  have hdiv : (8 : ℕ).divisors = {1, 2, 4, 8} := by decide
  rw [hdiv] at hmem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with h1 | h2 | h4 | h8
  · have hbot : H = ⊥ := Subgroup.eq_bot_of_card_eq H h1
    rw [hbot]
    infer_instance
  · have hz : H = Subgroup.zpowers (QuaternionGroup.a ((2 : ℕ) : ZMod (2 * 2))) :=
      (QuaternionGroup.natCard_subgroup_eq_two_iff (by decide : (2 : ℕ) ≠ 0)).mp h2
    rw [hz, ← QuaternionGroup.center_eq_zpowers_a (by decide : 2 ≤ 2)]
    infer_instance
  · have hmul := H.card_mul_index
    rw [h4, quaternionGroup_two_card] at hmul
    exact Subgroup.normal_of_index_eq_two (by omega)
  · have htop : H = ⊤ :=
      Subgroup.eq_top_of_card_eq H (h8.trans quaternionGroup_two_card.symm)
    rw [htop]
    infer_instance

private lemma orderOf_eq_four_of_sq_eq_q8NegOne {x : QuaternionGroup 2} (hx : x ^ 2 = q8NegOne) :
    orderOf x = 4 := by
  have h4 : x ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, hx, quaternionGroup_two_relations.2.1]
  have hdvd : orderOf x ∣ 4 := orderOf_dvd_of_pow_eq_one h4
  have hmem : orderOf x ∈ (4 : ℕ).divisors := Nat.mem_divisors.mpr ⟨hdvd, by decide⟩
  have hdiv : (4 : ℕ).divisors = {1, 2, 4} := by decide
  rw [hdiv] at hmem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with h1 | h2 | h4'
  · exfalso
    have hx1 : x = 1 := orderOf_eq_one_iff.mp h1
    rw [hx1, one_pow] at hx
    exact quaternionGroup_two_relations.1 hx.symm
  · exfalso
    have hx2 : x ^ orderOf x = 1 := pow_orderOf_eq_one x
    rw [h2, hx] at hx2
    exact quaternionGroup_two_relations.1 hx2
  · exact h4'

/-- Every subgroup of $Q_8$ is one of the six subgroups $\{1\}$, $\{1, -1\}$,
$\{1, -1, i, -i\}$, $\{1, -1, j, -j\}$, $\{1, -1, k, -k\}$, or $Q_8$. -/
theorem quaternionGroup_two_subgroups (H : Subgroup (QuaternionGroup 2)) :
    H = ⊥ ∨ H = Subgroup.zpowers q8NegOne ∨ H = Subgroup.zpowers q8I ∨
      H = Subgroup.zpowers q8J ∨ H = Subgroup.zpowers q8K ∨ H = ⊤ := by
  have hdvd : Nat.card H ∣ 8 :=
    quaternionGroup_two_card ▸ Subgroup.card_subgroup_dvd_card H
  have hmem : Nat.card H ∈ (8 : ℕ).divisors := Nat.mem_divisors.mpr ⟨hdvd, by decide⟩
  have hdiv : (8 : ℕ).divisors = {1, 2, 4, 8} := by decide
  rw [hdiv] at hmem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with h1 | h2 | h4 | h8
  · exact Or.inl (Subgroup.eq_bot_of_card_eq H h1)
  · exact Or.inr (Or.inl ((QuaternionGroup.natCard_subgroup_eq_two_iff (by decide)).mp h2))
  · have hsub : ∃ g ∈ H, g ≠ 1 ∧ g ≠ q8NegOne := by
      by_contra hall
      push Not at hall
      have hle : H ≤ Subgroup.zpowers (QuaternionGroup.a ((2 : ℕ) : ZMod (2 * 2))) := fun g hg ↦ by
        rcases eq_or_ne g 1 with rfl | hg1
        · exact one_mem _
        · rw [hall g hg hg1]
          exact Subgroup.mem_zpowers (QuaternionGroup.a ((2 : ℕ) : ZMod (2 * 2)))
      have hcard_le := Subgroup.card_le_of_le hle
      rw [h4, Nat.card_zpowers,
        (QuaternionGroup.orderOf_eq_two_iff (by decide : (2 : ℕ) ≠ 0)).mpr rfl] at hcard_le
      omega
    obtain ⟨g, hgH, hg1, hgm1⟩ := hsub
    have hord_I : orderOf q8I = 4 :=
      orderOf_eq_four_of_sq_eq_q8NegOne quaternionGroup_two_relations.2.2.2.1
    have hord_J : orderOf q8J = 4 :=
      orderOf_eq_four_of_sq_eq_q8NegOne quaternionGroup_two_relations.2.2.2.2.1
    have hord_K : orderOf q8K = 4 :=
      orderOf_eq_four_of_sq_eq_q8NegOne quaternionGroup_two_relations.2.2.2.2.2.1
    have hinv_of {x : QuaternionGroup 2} (hx : x ^ 2 = q8NegOne) : q8NegOne * x = x⁻¹ := by
      refine (inv_eq_of_mul_eq_one_right ?_).symm
      rw [← mul_assoc, Subgroup.mem_center_iff.mp quaternionGroup_two_relations.2.2.1 x,
        mul_assoc, ← sq, hx, ← sq, quaternionGroup_two_relations.2.1]
    have hz_eq {x : QuaternionGroup 2} (hxH : x ∈ H) (hordx : orderOf x = 4) :
        H = Subgroup.zpowers x := by
      refine (Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hxH) ?_).symm
      rw [h4, Nat.card_zpowers, hordx]
    rcases quaternionGroup_two_elements g with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl hg1
    · exact absurd rfl hgm1
    · exact Or.inr (Or.inr (Or.inl (hz_eq hgH hord_I)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (hz_eq hgH hord_J))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hz_eq hgH hord_K)))))
    · rw [hinv_of quaternionGroup_two_relations.2.2.2.1] at hgH
      exact Or.inr (Or.inr (Or.inl (hz_eq (H.inv_mem_iff.mp hgH) hord_I)))
    · rw [hinv_of quaternionGroup_two_relations.2.2.2.2.1] at hgH
      exact Or.inr (Or.inr (Or.inr (Or.inl (hz_eq (H.inv_mem_iff.mp hgH) hord_J))))
    · rw [hinv_of quaternionGroup_two_relations.2.2.2.2.2.1] at hgH
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hz_eq (H.inv_mem_iff.mp hgH) hord_K)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Subgroup.eq_top_of_card_eq H (h8.trans quaternionGroup_two_card.symm))))))

/-! ### 4. Non-Abelian Groups of Order $p^3$ ($p \neq 2$) and Matrix Models -/

/-- Classification of non-abelian groups of order $p^3$ for odd primes $p$: every non-commutative
group of order $p^3$ ($p \neq 2$) is isomorphic either to the Heisenberg group
`TauCeti.HeisenbergGroup (ZMod p)` or to `ModularMaximalCyclicGroup p 0`. -/
theorem nonabelian_prime_cube_classification {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {G : Type*} [Group G] (hcard : Nat.card G = p ^ 3) (hnc : ¬ IsMulCommutative G) :
    Nonempty (G ≃* TauCeti.HeisenbergGroup (ZMod p)) ∨
      Nonempty (G ≃* ModularMaximalCyclicGroup p 0) := by
  have : Fact p.Prime := ⟨hp⟩
  exact nonempty_mulEquiv_heisenberg_or_modular_of_card_eq_prime_cube hp2 hcard hnc

private def heisenbergToGL (p : ℕ) :
    TauCeti.HeisenbergGroup (ZMod p) →* GL (Fin 3) (ZMod p) :=
  TauCeti.HeisenbergGroup.toMatrix.toHomUnits

/-- The unitriangular matrix subgroup of `GL (Fin 3) (ZMod p)` corresponding to
`TauCeti.HeisenbergGroup (ZMod p)`. -/
def heisenbergMatrixSubgroup (p : ℕ) : Subgroup (GL (Fin 3) (ZMod p)) :=
  (heisenbergToGL p).range

/-- Isomorphism between `TauCeti.HeisenbergGroup (ZMod p)` and the unitriangular $3 \times 3$
matrix subgroup `heisenbergMatrixSubgroup p` of `GL (Fin 3) (ZMod p)`. -/
noncomputable def heisenbergGroup_mulEquiv_matrixSubgroup (p : ℕ) :
    TauCeti.HeisenbergGroup (ZMod p) ≃* heisenbergMatrixSubgroup p :=
  MulEquiv.ofBijective (heisenbergToGL p).rangeRestrict
    ⟨fun _ _ h ↦ TauCeti.HeisenbergGroup.toMatrix_injective
        (congrArg (fun u : heisenbergMatrixSubgroup p ↦ (u.1 : Matrix (Fin 3) (Fin 3) (ZMod p))) h),
      fun ⟨_, a, rfl⟩ ↦ ⟨a, rfl⟩⟩

/-- An invertible $3 \times 3$ matrix over $\mathbb{Z}/p\mathbb{Z}$ lies in
`heisenbergMatrixSubgroup p` if and only if it has unitriangular form
`!![1, a, b; 0, 1, c; 0, 0, 1]`. -/
theorem mem_heisenbergMatrixSubgroup_iff (p : ℕ) (g : GL (Fin 3) (ZMod p)) :
    g ∈ heisenbergMatrixSubgroup p ↔
      ∃ a b c : ZMod p, (g : Matrix (Fin 3) (Fin 3) (ZMod p)) = !![1, a, b; 0, 1, c; 0, 0, 1] := by
  constructor
  · rintro ⟨h, rfl⟩
    exact ⟨h.x, h.z, h.y, TauCeti.HeisenbergGroup.toMatrix_apply h⟩
  · rintro ⟨a, b, c, hg⟩
    refine ⟨TauCeti.HeisenbergGroup.mk a c b, Units.ext ?_⟩
    change TauCeti.HeisenbergGroup.toMatrix (TauCeti.HeisenbergGroup.mk a c b) =
      (g : Matrix (Fin 3) (Fin 3) (ZMod p))
    rw [TauCeti.HeisenbergGroup.toMatrix_apply, hg]

private lemma zmod_prime_sq_cast_sq (p : ℕ) : ((p : ZMod (p ^ 2)) ^ 2) = 0 := by
  rw [← Nat.cast_pow, ZMod.natCast_self]

private lemma matrix_fin_two_mul {R : Type*} [Semiring R] (a b c d e f g h : R) :
    !![a, b; c, d] * !![e, f; g, h] =
      !![a * e + b * g, a * f + b * h; c * e + d * g, c * f + d * h] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- The upper-triangular matrix $\begin{pmatrix} 1 + pm & b \\ 0 & 1 \end{pmatrix}$ in
`GL (Fin 2) (ZMod (p ^ 2))`. -/
@[expose] def affineModPrimeSqUnit (p : ℕ) (m b : ZMod (p ^ 2)) : GL (Fin 2) (ZMod (p ^ 2)) where
  val := !![1 + (p : ZMod (p ^ 2)) * m, b; 0, 1]
  inv := !![1 - (p : ZMod (p ^ 2)) * m, -(1 - (p : ZMod (p ^ 2)) * m) * b; 0, 1]
  val_inv := by
    rw [matrix_fin_two_mul]
    have h00 : (1 + (p : ZMod (p ^ 2)) * m) * (1 - (p : ZMod (p ^ 2)) * m) + b * 0 = 1 := by
      calc (1 + (p : ZMod (p ^ 2)) * m) * (1 - (p : ZMod (p ^ 2)) * m) + b * 0
          = 1 - ((p : ZMod (p ^ 2)) ^ 2) * m ^ 2 := by ring
        _ = 1 := by rw [zmod_prime_sq_cast_sq, zero_mul, sub_zero]
    have h01 : (1 + (p : ZMod (p ^ 2)) * m) * (-(1 - (p : ZMod (p ^ 2)) * m) * b) + b * 1 = 0 := by
      calc (1 + (p : ZMod (p ^ 2)) * m) * (-(1 - (p : ZMod (p ^ 2)) * m) * b) + b * 1
          = -((1 - ((p : ZMod (p ^ 2)) ^ 2) * m ^ 2) * b) + b := by ring
        _ = 0 := by rw [zmod_prime_sq_cast_sq, zero_mul, sub_zero, one_mul, neg_add_cancel]
    rw [h00, h01]
    simp only [zero_mul, add_zero, one_mul, zero_add]
    exact Matrix.one_fin_two.symm
  inv_val := by
    rw [matrix_fin_two_mul]
    have h00 :
        (1 - (p : ZMod (p ^ 2)) * m) * (1 + (p : ZMod (p ^ 2)) * m) +
          (-(1 - (p : ZMod (p ^ 2)) * m) * b) * 0 = 1 := by
      calc (1 - (p : ZMod (p ^ 2)) * m) * (1 + (p : ZMod (p ^ 2)) * m) +
            (-(1 - (p : ZMod (p ^ 2)) * m) * b) * 0
          = 1 - ((p : ZMod (p ^ 2)) ^ 2) * m ^ 2 := by ring
        _ = 1 := by rw [zmod_prime_sq_cast_sq, zero_mul, sub_zero]
    have h01 : (1 - (p : ZMod (p ^ 2)) * m) * b + (-(1 - (p : ZMod (p ^ 2)) * m) * b) * 1 = 0 := by
      ring
    rw [h00, h01]
    simp only [zero_mul, add_zero, one_mul, zero_add]
    exact Matrix.one_fin_two.symm

@[simp]
theorem affineModPrimeSqUnit_val (p : ℕ) (m b : ZMod (p ^ 2)) :
    (affineModPrimeSqUnit p m b : Matrix (Fin 2) (Fin 2) (ZMod (p ^ 2))) =
      !![1 + (p : ZMod (p ^ 2)) * m, b; 0, 1] := rfl

private lemma affineModPrimeSqUnit_one (p : ℕ) : affineModPrimeSqUnit p 0 0 = 1 := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [affineModPrimeSqUnit_val]

private lemma affineModPrimeSqUnit_mul (p : ℕ) (m₁ b₁ m₂ b₂ : ZMod (p ^ 2)) :
    affineModPrimeSqUnit p m₁ b₁ * affineModPrimeSqUnit p m₂ b₂ =
      affineModPrimeSqUnit p (m₁ + m₂) ((1 + (p : ZMod (p ^ 2)) * m₁) * b₂ + b₁) := by
  apply Units.ext
  rw [Units.val_mul, affineModPrimeSqUnit_val, affineModPrimeSqUnit_val,
    affineModPrimeSqUnit_val, matrix_fin_two_mul]
  have h00 :
      (1 + (p : ZMod (p ^ 2)) * m₁) * (1 + (p : ZMod (p ^ 2)) * m₂) + b₁ * 0 =
        1 + (p : ZMod (p ^ 2)) * (m₁ + m₂) := by
    calc (1 + (p : ZMod (p ^ 2)) * m₁) * (1 + (p : ZMod (p ^ 2)) * m₂) + b₁ * 0
        = 1 + (p : ZMod (p ^ 2)) * (m₁ + m₂) + ((p : ZMod (p ^ 2)) ^ 2) * (m₁ * m₂) := by ring
      _ = 1 + (p : ZMod (p ^ 2)) * (m₁ + m₂) := by rw [zmod_prime_sq_cast_sq, zero_mul, add_zero]
  rw [h00]
  simp only [mul_one, zero_mul, add_zero, one_mul, zero_add]

private lemma affineModPrimeSqUnit_inv (p : ℕ) (m b : ZMod (p ^ 2)) :
    (affineModPrimeSqUnit p m b)⁻¹ =
      affineModPrimeSqUnit p (-m) (-(1 - (p : ZMod (p ^ 2)) * m) * b) := by
  apply inv_eq_of_mul_eq_one_right
  rw [affineModPrimeSqUnit_mul, add_neg_cancel, ← affineModPrimeSqUnit_one]
  congr 1
  calc (1 + (p : ZMod (p ^ 2)) * m) * (-(1 - (p : ZMod (p ^ 2)) * m) * b) + b
      = -((1 - ((p : ZMod (p ^ 2)) ^ 2) * m ^ 2) * b) + b := by ring
    _ = 0 := by rw [zmod_prime_sq_cast_sq, zero_mul, sub_zero, one_mul, neg_add_cancel]

/-- The matrix group $G_p = \{\bigl(\begin{smallmatrix} 1+pm & b \\ 0 & 1 \end{smallmatrix}\bigr)
: m, b \in \mathbb{Z}/p^2\mathbb{Z}\}$ as a subgroup of `GL (Fin 2) (ZMod (p ^ 2))`. -/
def affineModPrimeSqSubgroup (p : ℕ) : Subgroup (GL (Fin 2) (ZMod (p ^ 2))) where
  carrier := {g | ∃ m b : ZMod (p ^ 2), g = affineModPrimeSqUnit p m b}
  mul_mem' := by
    rintro _ _ ⟨m₁, b₁, rfl⟩ ⟨m₂, b₂, rfl⟩
    exact ⟨_, _, affineModPrimeSqUnit_mul p m₁ b₁ m₂ b₂⟩
  one_mem' := ⟨0, 0, (affineModPrimeSqUnit_one p).symm⟩
  inv_mem' := by
    rintro _ ⟨m, b, rfl⟩
    exact ⟨_, _, affineModPrimeSqUnit_inv p m b⟩

/-- Equivalence between the two matrix descriptions of $G_p$: upper-triangular matrices
$\bigl(\begin{smallmatrix} a & b \\ 0 & 1 \end{smallmatrix}\bigr)$ over $\mathbb{Z}/p^2\mathbb{Z}$
with $a \equiv 1 \pmod p$ and matrices $\bigl(\begin{smallmatrix} 1 + pm & b \\ 0 & 1
\end{smallmatrix}\bigr)$. -/
theorem mem_affineModPrimeSqSubgroup_iff_congr (p : ℕ) (g : GL (Fin 2) (ZMod (p ^ 2))) :
    g ∈ affineModPrimeSqSubgroup p ↔
      ∃ a b : ZMod (p ^ 2),
        ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p) a = 1 ∧
        (g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ 2))) = !![a, b; 0, 1] := by
  constructor
  · rintro ⟨m, b, rfl⟩
    refine ⟨1 + (p : ZMod (p ^ 2)) * m, b, ?_, rfl⟩
    simp
  · rintro ⟨a, b, ha, hg⟩
    have hker :
        (ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)) (a - 1) = 0 := by
      rw [map_sub, ha, map_one, sub_self]
    rw [ZMod.exact_mulCastHom_castHom p (sq p).symm] at hker
    obtain ⟨m₀, hm⟩ := hker
    let m : ZMod (p ^ 2) := ZMod.cast m₀
    refine ⟨m, b, Units.ext ?_⟩
    rw [hg, affineModPrimeSqUnit_val]
    have ha_eq : a = 1 + (p : ZMod (p ^ 2)) * m := by
      calc a = 1 + (a - 1) := by ring
        _ = 1 + ZMod.mulCastHom p (sq p).symm m₀ := by rw [hm]
        _ = 1 + (p : ZMod (p ^ 2)) * m := by
            rw [ZMod.mulCastHom_apply, mul_comm]
    rw [ha_eq]

private lemma affineModPrimeSqUnit_zero_pow (p k : ℕ) :
    (affineModPrimeSqUnit p 0 1) ^ k = affineModPrimeSqUnit p 0 (k : ZMod (p ^ 2)) := by
  induction k with
  | zero =>
    rw [pow_zero, Nat.cast_zero]
    exact (affineModPrimeSqUnit_one p).symm
  | succ k ih =>
    calc (affineModPrimeSqUnit p 0 1) ^ (k + 1)
        = (affineModPrimeSqUnit p 0 1) ^ k * affineModPrimeSqUnit p 0 1 := pow_succ _ k
      _ = affineModPrimeSqUnit p 0 (k : ZMod (p ^ 2)) * affineModPrimeSqUnit p 0 1 := by rw [ih]
      _ = affineModPrimeSqUnit p 0 ((k + 1 : ℕ) : ZMod (p ^ 2)) := by
        rw [affineModPrimeSqUnit_mul]
        simp [add_comm]

private lemma affineModPrimeSqUnit_one_pow (p k : ℕ) :
    (affineModPrimeSqUnit p 1 0) ^ k = affineModPrimeSqUnit p (k : ZMod (p ^ 2)) 0 := by
  induction k with
  | zero =>
    rw [pow_zero, Nat.cast_zero]
    exact (affineModPrimeSqUnit_one p).symm
  | succ k ih =>
    calc (affineModPrimeSqUnit p 1 0) ^ (k + 1)
        = (affineModPrimeSqUnit p 1 0) ^ k * affineModPrimeSqUnit p 1 0 := pow_succ _ k
      _ = affineModPrimeSqUnit p (k : ZMod (p ^ 2)) 0 * affineModPrimeSqUnit p 1 0 := by rw [ih]
      _ = affineModPrimeSqUnit p ((k + 1 : ℕ) : ZMod (p ^ 2)) 0 := by
        rw [affineModPrimeSqUnit_mul]
        simp [add_comm]

/-- Explicit isomorphism between `ModularMaximalCyclicGroup p 0` and the $2 \times 2$
upper-triangular matrix group `affineModPrimeSqSubgroup p` for every prime `p`. -/
noncomputable def modularMaximalCyclicGroup_mulEquiv_affineSubgroup {p : ℕ} (hp : p.Prime) :
    ModularMaximalCyclicGroup p 0 ≃* affineModPrimeSqSubgroup p := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  let u : affineModPrimeSqSubgroup p := ⟨affineModPrimeSqUnit p 0 1, ⟨0, 1, rfl⟩⟩
  let v : affineModPrimeSqSubgroup p := ⟨affineModPrimeSqUnit p 1 0, ⟨1, 0, rfl⟩⟩
  have hu : u ^ (p ^ 2) = 1 := by
    apply Subtype.ext
    change (affineModPrimeSqUnit p 0 1) ^ (p ^ 2) = 1
    have h0 : affineModPrimeSqUnit p 0 ((p ^ 2 : ℕ) : ZMod (p ^ 2)) = 1 := by
      rw [ZMod.natCast_self]
      exact affineModPrimeSqUnit_one p
    rw [affineModPrimeSqUnit_zero_pow, h0]
  have hup : u ^ p ≠ 1 := by
    intro h1
    have h1' :
        ((u ^ p : affineModPrimeSqSubgroup p).1 : Matrix (Fin 2) (Fin 2) (ZMod (p ^ 2))) =
          (1 : Matrix (Fin 2) (Fin 2) (ZMod (p ^ 2))) :=
      congrArg
        (fun x : affineModPrimeSqSubgroup p ↦ (x.1 : Matrix (Fin 2) (Fin 2) (ZMod (p ^ 2)))) h1
    have hval := congrFun (congrFun h1' 0) 1
    have hpow_val :
        (((affineModPrimeSqUnit p 0 1) ^ p : GL (Fin 2) (ZMod (p ^ 2))) :
            Matrix (Fin 2) (Fin 2) (ZMod (p ^ 2))) =
          !![1, (p : ZMod (p ^ 2)); 0, 1] := by
      rw [affineModPrimeSqUnit_zero_pow, affineModPrimeSqUnit_val, mul_zero, add_zero]
    change (((affineModPrimeSqUnit p 0 1) ^ p : GL (Fin 2) (ZMod (p ^ 2))) :
        Matrix (Fin 2) (Fin 2) (ZMod (p ^ 2))) 0 1 =
      (1 : Matrix (Fin 2) (Fin 2) (ZMod (p ^ 2))) 0 1 at hval
    rw [hpow_val] at hval
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1)] at hval
    have hle := Nat.le_of_dvd hp.pos ((ZMod.natCast_eq_zero_iff p (p ^ 2)).mp hval)
    nlinarith [hp.one_lt]
  have hv : v ^ p = 1 := by
    apply Subtype.ext
    change (affineModPrimeSqUnit p 1 0) ^ p = 1
    have h0 : affineModPrimeSqUnit p ((p : ℕ) : ZMod (p ^ 2)) 0 = 1 := by
      apply Units.ext
      rw [affineModPrimeSqUnit_val, Units.val_one]
      have h11 : 1 + (p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) = 1 := by
        calc 1 + (p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))
            = 1 + ((p : ZMod (p ^ 2)) ^ 2) := by ring
          _ = 1 := by rw [zmod_prime_sq_cast_sq, add_zero]
      rw [h11]
      exact Matrix.one_fin_two.symm
    rw [affineModPrimeSqUnit_one_pow, h0]
  have hvu : v * u = u ^ (p + 1) * v := by
    apply Subtype.ext
    change affineModPrimeSqUnit p 1 0 * affineModPrimeSqUnit p 0 1 =
      (affineModPrimeSqUnit p 0 1) ^ (p + 1) * affineModPrimeSqUnit p 1 0
    rw [affineModPrimeSqUnit_zero_pow, affineModPrimeSqUnit_mul, affineModPrimeSqUnit_mul]
    simp [add_comm]
  let φ : ModularMaximalCyclicGroup p 0 →* affineModPrimeSqSubgroup p :=
    ModularMaximalCyclicGroup.liftHomZero p u v hu hv hvu
  have hinj : Function.Injective φ :=
    ModularMaximalCyclicGroup.liftHomZero_injective p u v hu hup hv hvu
  have hsurj : Function.Surjective φ := by
    rintro ⟨_, ⟨m, b, rfl⟩⟩
    refine ⟨(ModularMaximalCyclicGroup.genU p) ^ b.val *
      (ModularMaximalCyclicGroup.genV p) ^ m.val, ?_⟩
    apply Subtype.ext
    rw [map_mul, map_pow, map_pow, ModularMaximalCyclicGroup.liftHomZero_genU,
      ModularMaximalCyclicGroup.liftHomZero_genV]
    change (affineModPrimeSqUnit p 0 1) ^ b.val * (affineModPrimeSqUnit p 1 0) ^ m.val =
      affineModPrimeSqUnit p m b
    rw [affineModPrimeSqUnit_zero_pow, affineModPrimeSqUnit_one_pow, ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val, affineModPrimeSqUnit_mul]
    simp
  exact MulEquiv.ofBijective φ ⟨hinj, hsurj⟩

/-- Matrix-subgroup formulation of Theorem 6.2 (`groups.tex`, lines 529–534): for every odd prime
$p$, a non-abelian group of order $p^3$ is isomorphic either to the $3 \times 3$ unitriangular
Heisenberg matrix subgroup `heisenbergMatrixSubgroup p` or to the $2 \times 2$ upper-triangular
affine matrix subgroup `affineModPrimeSqSubgroup p`. -/
theorem nonabelian_prime_cube_matrix_classification {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {G : Type*} [Group G] (hcard : Nat.card G = p ^ 3) (hnc : ¬ IsMulCommutative G) :
    Nonempty (G ≃* heisenbergMatrixSubgroup p) ∨
      Nonempty (G ≃* affineModPrimeSqSubgroup p) := by
  rcases nonabelian_prime_cube_classification hp hp2 hcard hnc with ⟨⟨eH⟩⟩ | ⟨⟨eG⟩⟩
  · exact Or.inl ⟨eH.trans (heisenbergGroup_mulEquiv_matrixSubgroup p)⟩
  · exact Or.inr ⟨eG.trans (modularMaximalCyclicGroup_mulEquiv_affineSubgroup hp)⟩

/-! ### 5. Enumeration of Groups of Order $p$, $p^2$, and $p^3$ -/

/-- For every prime $p$, there is a unique group of order $p$ up to isomorphism. -/
theorem numGroups_prime {p : ℕ} (hp : p.Prime) : Group.numGroups p = 1 :=
  Group.numGroups_prime hp

/-- For every prime $p$, there are exactly $2$ groups of order $p^2$ up to isomorphism:
$\mathbb{Z}/p^2\mathbb{Z}$ and $\mathbb{Z}/p\mathbb{Z} \times \mathbb{Z}/p\mathbb{Z}$. -/
theorem numGroups_prime_sq {p : ℕ} (hp : p.Prime) : Group.numGroups (p ^ 2) = 2 := by
  let F : Fin 2 → Type := fun i ↦
    match i with
    | ⟨0, _⟩ => AbelianPrimeSqTypeI p
    | ⟨1, _⟩ => AbelianPrimeSqTypeII p
  let _ : ∀ i : Fin 2, Group (F i) := fun i ↦
    match i with
    | ⟨0, _⟩ => inferInstanceAs (Group (AbelianPrimeSqTypeI p))
    | ⟨1, _⟩ => inferInstanceAs (Group (AbelianPrimeSqTypeII p))
  have hcard : ∀ i : Fin 2, Nat.card (F i) = p ^ 2 := fun i ↦ by
    fin_cases i
    · exact natCard_abelianPrimeSqTypeI hp
    · exact natCard_abelianPrimeSqTypeII hp
  have hinj : ∀ i j : Fin 2, Nonempty (F i ≃* F j) → i = j := fun i j hij ↦ by
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd hij (not_mulEquiv_abelian_prime_sq hp)
    · exact absurd ⟨hij.some.symm⟩ (not_mulEquiv_abelian_prime_sq hp)
    · rfl
  have hsurj :
      ∀ (G : Type) [Group G], Nat.card G = p ^ 2 → ∃ i : Fin 2, Nonempty (G ≃* F i) := by
    intro G _ hG
    rcases prime_sq_classification hp hG with h0 | h1
    · exact ⟨0, h0⟩
    · exact ⟨1, h1⟩
  have h :=
    Group.numGroups_eq_card_of_family.{0, 0, 0} (pow_ne_zero 2 hp.ne_zero) F hcard hinj hsurj
  simpa using h

/-- For every prime $p$, there are exactly $5$ groups of order $p^3$ up to isomorphism. -/
theorem numGroups_prime_cube {p : ℕ} (hp : p.Prime) : Group.numGroups (p ^ 3) = 5 := by
  rcases eq_or_ne p 2 with rfl | hp2
  · exact numGroups_eight
  · have : Fact p.Prime := ⟨hp⟩
    let F : Fin 5 → Type := fun i ↦
      match i with
      | ⟨0, _⟩ => AbelianPrimeCubeTypeI p
      | ⟨1, _⟩ => AbelianPrimeCubeTypeII p
      | ⟨2, _⟩ => AbelianPrimeCubeTypeIII p
      | ⟨3, _⟩ => TauCeti.HeisenbergGroup (ZMod p)
      | ⟨4, _⟩ => ModularMaximalCyclicGroup p 0
    let _ : ∀ i : Fin 5, Group (F i) := fun i ↦
      match i with
      | ⟨0, _⟩ => inferInstanceAs (Group (AbelianPrimeCubeTypeI p))
      | ⟨1, _⟩ => inferInstanceAs (Group (AbelianPrimeCubeTypeII p))
      | ⟨2, _⟩ => inferInstanceAs (Group (AbelianPrimeCubeTypeIII p))
      | ⟨3, _⟩ => inferInstanceAs (Group (TauCeti.HeisenbergGroup (ZMod p)))
      | ⟨4, _⟩ => inferInstanceAs (Group (ModularMaximalCyclicGroup p 0))
    have hcard : ∀ i : Fin 5, Nat.card (F i) = p ^ 3 := fun i ↦ by
      fin_cases i
      · exact natCard_abelianPrimeCubeTypeI hp
      · exact natCard_abelianPrimeCubeTypeII hp
      · exact natCard_abelianPrimeCubeTypeIII hp
      · have : NeZero p := ⟨hp.ne_zero⟩
        rw [TauCeti.HeisenbergGroup.card_eq, Nat.card_zmod]
      · rw [ModularMaximalCyclicGroup.nat_card]
    obtain ⟨h01, h02, h12⟩ := pairwise_not_mulEquiv_abelian_prime_cube hp
    have hncH : ¬ IsMulCommutative (TauCeti.HeisenbergGroup (ZMod p)) :=
      (isExtraspecialPGroup_heisenbergGroup_zmod (p := p)).not_isMulCommutative
    have hncM : ¬ IsMulCommutative (ModularMaximalCyclicGroup p 0) :=
      ModularMaximalCyclicGroup.not_isMulCommutative hp 0
    have hnot_HM := not_nonempty_mulEquiv_heisenberg_modular p hp2
    have hinj : ∀ i j : Fin 5, Nonempty (F i ≃* F j) → i = j := fun i j hij ↦ by
      fin_cases i <;> fin_cases j
      · rfl
      · exact absurd hij h01
      · exact absurd hij h02
      · exact absurd (isMulCommutative_of_mulEquiv hij.some) hncH
      · exact absurd (isMulCommutative_of_mulEquiv hij.some) hncM
      · exact absurd ⟨hij.some.symm⟩ h01
      · rfl
      · exact absurd hij h12
      · exact absurd (isMulCommutative_of_mulEquiv hij.some) hncH
      · exact absurd (isMulCommutative_of_mulEquiv hij.some) hncM
      · exact absurd ⟨hij.some.symm⟩ h02
      · exact absurd ⟨hij.some.symm⟩ h12
      · rfl
      · exact absurd (isMulCommutative_of_mulEquiv hij.some) hncH
      · exact absurd (isMulCommutative_of_mulEquiv hij.some) hncM
      · exact absurd (isMulCommutative_of_mulEquiv hij.some.symm) hncH
      · exact absurd (isMulCommutative_of_mulEquiv hij.some.symm) hncH
      · exact absurd (isMulCommutative_of_mulEquiv hij.some.symm) hncH
      · rfl
      · exact absurd hij hnot_HM
      · exact absurd (isMulCommutative_of_mulEquiv hij.some.symm) hncM
      · exact absurd (isMulCommutative_of_mulEquiv hij.some.symm) hncM
      · exact absurd (isMulCommutative_of_mulEquiv hij.some.symm) hncM
      · exact absurd ⟨hij.some.symm⟩ hnot_HM
      · rfl
    have hsurj :
        ∀ (G : Type) [Group G], Nat.card G = p ^ 3 → ∃ i : Fin 5, Nonempty (G ≃* F i) := by
      intro G _ hG
      by_cases hcomm : IsMulCommutative G
      · rcases abelian_prime_cube_classification hp hG with h0 | h1 | h2
        · exact ⟨0, h0⟩
        · exact ⟨1, h1⟩
        · exact ⟨2, h2⟩
      · rcases nonabelian_prime_cube_classification hp hp2 hG hcomm with hH | hM
        · exact ⟨3, hH⟩
        · exact ⟨4, hM⟩
    have h :=
      Group.numGroups_eq_card_of_family.{0, 0, 0} (pow_ne_zero 3 hp.ne_zero) F hcard hinj hsurj
    simpa using h

/-- Summary of small $p$-power group counts for a prime $p$: $f(p) = 1$, $f(p^2) = 2$, and
$f(p^3) = 5$. -/
theorem numGroups_prime_summary {p : ℕ} (hp : p.Prime) :
    Group.numGroups p = 1 ∧ Group.numGroups (p ^ 2) = 2 ∧ Group.numGroups (p ^ 3) = 5 :=
  ⟨numGroups_prime hp, numGroups_prime_sq hp, numGroups_prime_cube hp⟩

end Papers.arxiv_2606_25230

end
