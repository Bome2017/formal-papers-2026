module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan McCulloch, "An answer regarding
   automorphisms of finite abelian groups", arXiv:2603.29299, https://arxiv.org/abs/2603.29299,
   DOI: https://doi.org/10.1142/s0219498828500077. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_29299.PGroupValuation

import PaperLib.GroupTheory.FiniteAbelian.AutomorphismBound
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Rat.Lemmas
import Mathlib.GroupTheory.PGroup

/-!
# Classification of $|\mathrm{Aut}(G)|/|G|$ for Finite Abelian $p$-Groups

Formalization of Proposition `\label{prop: class}` from Ryan McCulloch's
*"An answer regarding automorphisms of finite abelian groups"* (`arXiv:2603.29299`), classifying
$|\mathrm{Aut}(G)|/|G|$ for any nontrivial finite abelian $p$-group $G$ into five cases:
1. $G$ cyclic: $|\mathrm{Aut}(G)|/|G| = (p - 1) / p$.
2. $G \cong \mathbb{Z}_p \times \mathbb{Z}_p$:
   $|\mathrm{Aut}(G)|/|G| = (p - 1)^2 (p + 1) / p$.
3. $G \cong \mathbb{Z}_p \times \mathbb{Z}_{p^i}$ ($i > 1$):
   $|\mathrm{Aut}(G)|/|G| = (p - 1)^2$.
4. $G \cong \mathbb{Z}_p \times \mathbb{Z}_p \times \mathbb{Z}_p$:
   $|\mathrm{Aut}(G)|/|G| = (p - 1)^3 (p + 1)(p^2 + p + 1)$.
5. All other cases: $|\mathrm{Aut}(G)|/|G|$ is a positive integer divisible by $p(p - 1)^2$.

## Main declarations

- **Explicit formulas (items 1--4)**: `addAut_div_card_of_isAddCyclic`,
  `mulAut_div_card_of_isCyclic`, `addAut_div_card_of_addEquiv_zmod_prod_zmod`,
  `mulAut_div_card_of_mulEquiv_zmod_prod_zmod`, `addAut_div_card_of_addEquiv_zmod_prod_zmod_pow`,
  `mulAut_div_card_of_mulEquiv_zmod_prod_zmod_pow`, `addAut_div_card_of_addEquiv_zmod_cube`,
  `mulAut_div_card_of_mulEquiv_zmod_cube`.
- **Non-cyclic divisibility and all other cases**:
  `sq_sub_one_dvd_card_addAut_of_not_isAddCyclic`,
  `sq_sub_one_dvd_card_mulAut_of_not_isCyclic`, `natCard_mul_dvd_card_addAut_of_other`,
  `natCard_mul_dvd_card_mulAut_of_other`, `prop_class_other_add`, `prop_class_other`.
- **Exhaustive classification and numerator/denominator corollary**:
  `prop_class_classification`, `addPGroup_aut_div_card_cases`, `pgroup_aut_div_card_cases`,
  `mulAut_div_card_num_den_of_isPGroup`.

## Source correspondence

`An_Answer.tex` (`arXiv:2603.29299`), Section 2,
`\label{prop: class}` (lines 155--170). Proofs use standard Lean axioms.

## Formalization Notes

None (trivial groups are excluded via `[Nontrivial G]`, matching the paper's convention
$G \cong \mathbb{Z}_{p^{e_1}} \times \cdots \times \mathbb{Z}_{p^{e_n}}$ with $n \ge 1$).
-/

public section

namespace Papers.arxiv_2603_29299

/-! ### 1. Equivalence and arithmetic helpers -/

private def mulEquivMultiplicativeOfAddEquiv {G B : Type*} [Group G] [AddGroup B]
    (e : Additive G ≃+ B) : G ≃* Multiplicative B where
  toFun g := Multiplicative.ofAdd (e (Additive.ofMul g))
  invFun y := (e.symm y.toAdd).toMul
  left_inv g := by simp
  right_inv y := by simp
  map_mul' g₁ g₂ := by
    change Multiplicative.ofAdd (e (Additive.ofMul g₁ + Additive.ofMul g₂)) =
      Multiplicative.ofAdd (e (Additive.ofMul g₁)) *
        Multiplicative.ofAdd (e (Additive.ofMul g₂))
    rw [map_add]; rfl

private def addEquivOfMulEquivMultiplicative {G B : Type*} [Group G] [AddGroup B]
    (e : G ≃* Multiplicative B) : Additive G ≃+ B where
  toFun x := (e x.toMul).toAdd
  invFun y := Additive.ofMul (e.symm (Multiplicative.ofAdd y))
  left_inv x := by simp
  right_inv y := by simp
  map_add' x y := by
    change (e (x.toMul * y.toMul)).toAdd = (e x.toMul).toAdd + (e y.toMul).toAdd
    rw [map_mul]; rfl

private def piFinEqOneAddEquiv {n : ℕ} (hn : n = 1) {α : Fin n → Type*} [∀ i, Add (α i)] :
    (∀ i : Fin n, α i) ≃+ α ⟨0, by omega⟩ where
  toFun f := f ⟨0, by omega⟩
  invFun x i := (show i = ⟨0, by omega⟩ from Fin.ext (by have := i.isLt; omega)).symm ▸ x
  left_inv f := by
    ext i
    have hi : i = ⟨0, by omega⟩ := Fin.ext (by have := i.isLt; omega)
    subst hi
    rfl
  right_inv _ := rfl
  map_add' _ _ := by simp

private def piFinTwoAddEquiv {α : Fin 2 → Type*} [∀ i, Add (α i)] :
    (∀ i : Fin 2, α i) ≃+ α 0 × α 1 where
  toFun f := (f 0, f 1)
  invFun x i := match i with
    | ⟨0, _⟩ => x.1
    | ⟨1, _⟩ => x.2
    | ⟨_ + 2, h⟩ => absurd h (by omega)
  left_inv f := by ext i; fin_cases i <;> rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

private def piFinThreeAddEquiv (A : Type*) [Add A] : (Fin 3 → A) ≃+ A × A × A where
  toFun f := (f 0, f 1, f 2)
  invFun x := ![x.1, x.2.1, x.2.2]
  left_inv f := by ext i; fin_cases i <;> rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

private def finCongrAddEquiv (A : Type*) [Add A] {k m : ℕ} (h : k = m) :
    (Fin k → A) ≃+ (Fin m → A) where
  toFun f i := f (Fin.cast h.symm i)
  invFun g i := g (Fin.cast h i)
  left_inv f := by subst h; rfl
  right_inv g := by subst h; rfl
  map_add' _ _ := rfl

private lemma isAddCyclic_congr {A B : Type*} [AddGroup A] [AddGroup B] (e : A ≃+ B) :
    IsAddCyclic A ↔ IsAddCyclic B :=
  ⟨fun _ ↦ isAddCyclic_of_surjective e.toAddMonoidHom e.surjective,
   fun _ ↦ isAddCyclic_of_surjective e.symm.toAddMonoidHom e.symm.surjective⟩

private lemma coprime_sub_one_prime {p : ℕ} (hp : p.Prime) : Nat.Coprime (p - 1) p :=
  (hp.coprime_iff_not_dvd.mpr fun h ↦ by
    have := hp.one_lt
    exact absurd (Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) h) (by omega)).symm

private lemma coprime_add_one_prime {p : ℕ} (hp : p.Prime) : Nat.Coprime (p + 1) p :=
  (hp.coprime_iff_not_dvd.mpr fun h ↦
    hp.not_dvd_one ((Nat.dvd_add_right (dvd_refl p)).mp h)).symm

/-! ### 2. Explicit formulas for items (1)--(4) of `\label{prop: class}` -/

section ExplicitCases

/-- Additive ratio formula for cyclic $p$-groups: if $A$ is a nontrivial cyclic finite abelian
$p$-group, then $|\mathrm{AddAut}(A)|/|A| = (p - 1) / p$. -/
theorem addAut_div_card_of_isAddCyclic {A : Type*} [AddCommGroup A] [Finite A] [Nontrivial A]
    {p : ℕ} (hp : p.Prime) (hA : IsAddPGroup p A) [IsAddCyclic A] :
    (Nat.card (AddAut A) : ℚ) / Nat.card A = ((p : ℚ) - 1) / p := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨n, hn⟩ := (IsPGroup.iff_card (G := Multiplicative A)).mp hA
  have hn_card : Nat.card A = p ^ n := by rwa [Nat.card_congr Multiplicative.toAdd] at hn
  have h1_lt : 1 < Nat.card A := Finite.one_lt_card
  have hn_pos : 0 < n := by
    by_contra! h0
    have hn0 : n = 0 := Nat.le_zero.mp h0
    rw [hn0, pow_zero] at hn_card
    omega
  rw [IsAddCyclic.card_addAut A, hn_card, Nat.totient_prime_pow hp hn_pos]
  have hp_pos : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hp_ge1 : 1 ≤ p := hp.one_lt.le
  have hpow : p ^ n = p ^ (n - 1) * p := by
    conv_lhs => rw [← Nat.sub_add_cancel hn_pos, pow_add, pow_one]
  rw [hpow]
  push_cast [Nat.cast_sub hp_ge1]
  have hpow_ne : (p : ℚ) ^ (n - 1) ≠ 0 := pow_ne_zero _ hp_pos
  field_simp

/-- Multiplicative ratio formula for cyclic $p$-groups: if $G$ is a nontrivial cyclic finite
abelian $p$-group, then $|\mathrm{MulAut}(G)|/|G| = (p - 1) / p$. -/
theorem mulAut_div_card_of_isCyclic {G : Type*} [CommGroup G] [Finite G] [Nontrivial G]
    {p : ℕ} (hp : p.Prime) (hG : IsPGroup p G) [IsCyclic G] :
    (Nat.card (MulAut G) : ℚ) / Nat.card G = ((p : ℚ) - 1) / p := by
  have : IsAddCyclic (Additive G) := isAddCyclic_additive_iff.mpr inferInstance
  rw [mulAut_div_card_eq_addAut_div_card]
  exact addAut_div_card_of_isAddCyclic hp (isAddPGroup_additive_iff.mpr hG)

/-- Additive ratio formula for rank-2 elementary $p$-groups: if
$A \simeq_+ \mathbb{Z}_p \times \mathbb{Z}_p$, then
$|\mathrm{AddAut}(A)|/|A| = (p - 1)^2 (p + 1) / p$. -/
theorem addAut_div_card_of_addEquiv_zmod_prod_zmod {A : Type*} [AddCommGroup A] {p : ℕ}
    (hp : p.Prime) (hiso : Nonempty (A ≃+ ZMod p × ZMod p)) :
    (Nat.card (AddAut A) : ℚ) / Nat.card A = ((p : ℚ) - 1) ^ 2 * (p + 1) / p := by
  obtain ⟨iso⟩ := hiso
  let fullIso : A ≃+ (Fin 2 → ZMod p) :=
    iso.trans (piFinTwoAddEquiv (α := fun _ ↦ ZMod p)).symm
  rw [addAut_div_card_congr fullIso]
  have : NeZero p := ⟨hp.ne_zero⟩
  have hcard : Nat.card (Fin 2 → ZMod p) = p ^ 2 := by simp
  have haut : Nat.card (AddAut (Fin 2 → ZMod p)) = (p ^ 2 - 1) * (p ^ 2 - p) := by
    rw [AddCommGroup.card_addAut_fin_pi_zmod_prime hp, Fin.prod_univ_two]
    simp
  rw [haut, hcard]
  have h1 : 1 ≤ p ^ 2 := Nat.one_le_pow 2 p hp.pos
  have hp_le : p ≤ p ^ 2 := Nat.le_self_pow (by decide) p
  have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  push_cast [Nat.cast_sub h1, Nat.cast_sub hp_le]
  field_simp
  ring

/-- Multiplicative ratio formula for rank-2 elementary $p$-groups: if
$G \simeq_* \mathrm{Multiplicative}(\mathbb{Z}_p \times \mathbb{Z}_p)$, then
$|\mathrm{MulAut}(G)|/|G| = (p - 1)^2 (p + 1) / p$. -/
theorem mulAut_div_card_of_mulEquiv_zmod_prod_zmod {G : Type*} [CommGroup G] {p : ℕ}
    (hp : p.Prime) (hiso : Nonempty (G ≃* Multiplicative (ZMod p × ZMod p))) :
    (Nat.card (MulAut G) : ℚ) / Nat.card G = ((p : ℚ) - 1) ^ 2 * (p + 1) / p := by
  obtain ⟨iso⟩ := hiso
  rw [mulAut_div_card_eq_addAut_div_card]
  exact addAut_div_card_of_addEquiv_zmod_prod_zmod hp ⟨addEquivOfMulEquivMultiplicative iso⟩

/-- Additive ratio formula for groups $A \simeq_+ \mathbb{Z}_p \times \mathbb{Z}_{p^i}$ with
$i > 1$: $|\mathrm{AddAut}(A)|/|A| = (p - 1)^2$. -/
theorem addAut_div_card_of_addEquiv_zmod_prod_zmod_pow {A : Type*} [AddCommGroup A]
    {p i : ℕ} (hp : p.Prime) (hi : 1 < i) (hiso : Nonempty (A ≃+ ZMod p × ZMod (p ^ i))) :
    (Nat.card (AddAut A) : ℚ) / Nat.card A = ((p : ℚ) - 1) ^ 2 := by
  obtain ⟨iso⟩ := hiso
  let e : Fin 2 → ℕ := ![1, i]
  have he_strict : StrictMono e := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp_all [e]
  have he_pos : ∀ k, 1 ≤ e k := fun k ↦ by fin_cases k <;> [exact le_rfl; exact hi.le]
  let eProd : (ZMod p × ZMod (p ^ i)) ≃+ ∀ k : Fin 2, ZMod (p ^ e k) :=
    (AddEquiv.prodCongr (ZMod.ringEquivCongr (pow_one p).symm).toAddEquiv
      (AddEquiv.refl (ZMod (p ^ i)))).trans
        (piFinTwoAddEquiv (α := fun k ↦ ZMod (p ^ e k))).symm
  let fullIso : A ≃+ ∀ k : Fin 2, ZMod (p ^ e k) := iso.trans eProd
  have haut : Nat.card (AddAut A) = (p - 1) * (p ^ 2 - p) * p * p ^ (i - 1) := by
    rw [card_addAut_of_addEquiv_pi_zmod_prime_pow hp he_strict.monotone he_pos fullIso]
    simp_rw [AddCommGroup.hillarRheaMaxIdx_of_strictMono he_strict,
      AddCommGroup.hillarRheaMinIdx_of_strictMono he_strict]
    rw [Fin.prod_univ_two, Fin.prod_univ_two, Fin.prod_univ_two]
    simp [e, mul_assoc]
  have hcard : Nat.card A = p * p ^ i := by
    have : NeZero p := ⟨hp.ne_zero⟩
    have : NeZero (p ^ i) := ⟨pow_ne_zero i hp.ne_zero⟩
    rw [Nat.card_congr iso.toEquiv, Nat.card_prod, Nat.card_zmod, Nat.card_zmod]
  rw [haut, hcard]
  have hp_le : p ≤ p ^ 2 := Nat.le_self_pow (by decide) p
  have hp_ge1 : 1 ≤ p := hp.one_lt.le
  have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hpow : p ^ i = p * p ^ (i - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hi.le, pow_add, pow_one, mul_comm]
  rw [hpow]
  push_cast [Nat.cast_sub hp_ge1, Nat.cast_sub hp_le]
  have hpow_ne : (p : ℚ) ^ (i - 1) ≠ 0 := pow_ne_zero _ hp_ne
  field_simp

/-- Multiplicative ratio formula for groups
$G \simeq_* \mathrm{Multiplicative}(\mathbb{Z}_p \times \mathbb{Z}_{p^i})$ with $i > 1$:
$|\mathrm{MulAut}(G)|/|G| = (p - 1)^2$. -/
theorem mulAut_div_card_of_mulEquiv_zmod_prod_zmod_pow {G : Type*} [CommGroup G]
    {p i : ℕ} (hp : p.Prime) (hi : 1 < i)
    (hiso : Nonempty (G ≃* Multiplicative (ZMod p × ZMod (p ^ i)))) :
    (Nat.card (MulAut G) : ℚ) / Nat.card G = ((p : ℚ) - 1) ^ 2 := by
  obtain ⟨iso⟩ := hiso
  rw [mulAut_div_card_eq_addAut_div_card]
  exact addAut_div_card_of_addEquiv_zmod_prod_zmod_pow hp hi
    ⟨addEquivOfMulEquivMultiplicative iso⟩

/-- Additive ratio formula for rank-3 elementary $p$-groups: if
$A \simeq_+ \mathbb{Z}_p \times \mathbb{Z}_p \times \mathbb{Z}_p$, then
$|\mathrm{AddAut}(A)|/|A| = (p - 1)^3 (p + 1) (p^2 + p + 1)$. -/
theorem addAut_div_card_of_addEquiv_zmod_cube {A : Type*} [AddCommGroup A] {p : ℕ}
    (hp : p.Prime) (hiso : Nonempty (A ≃+ ZMod p × ZMod p × ZMod p)) :
    (Nat.card (AddAut A) : ℚ) / Nat.card A =
      ((p : ℚ) - 1) ^ 3 * (p + 1) * (p ^ 2 + p + 1) := by
  obtain ⟨iso⟩ := hiso
  let fullIso : A ≃+ (Fin 3 → ZMod p) := iso.trans (piFinThreeAddEquiv (ZMod p)).symm
  rw [addAut_div_card_congr fullIso]
  have : NeZero p := ⟨hp.ne_zero⟩
  have hcard : Nat.card (Fin 3 → ZMod p) = p ^ 3 := by simp
  have haut : Nat.card (AddAut (Fin 3 → ZMod p)) =
      (p ^ 3 - 1) * (p ^ 3 - p) * (p ^ 3 - p ^ 2) := by
    rw [AddCommGroup.card_addAut_fin_pi_zmod_prime hp, Fin.prod_univ_three]
    simp [mul_assoc]
  rw [haut, hcard]
  have h1 : 1 ≤ p ^ 3 := Nat.one_le_pow 3 p hp.pos
  have hp_le : p ≤ p ^ 3 := Nat.le_self_pow (by decide) p
  have hp2_le : p ^ 2 ≤ p ^ 3 := Nat.pow_le_pow_right hp.pos (by decide)
  have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  push_cast [Nat.cast_sub h1, Nat.cast_sub hp_le, Nat.cast_sub hp2_le]
  field_simp
  ring

/-- Multiplicative ratio formula for rank-3 elementary $p$-groups: if
$G \simeq_* \mathrm{Multiplicative}(\mathbb{Z}_p \times \mathbb{Z}_p \times \mathbb{Z}_p)$, then
$|\mathrm{MulAut}(G)|/|G| = (p - 1)^3 (p + 1) (p^2 + p + 1)$. -/
theorem mulAut_div_card_of_mulEquiv_zmod_cube {G : Type*} [CommGroup G] {p : ℕ}
    (hp : p.Prime) (hiso : Nonempty (G ≃* Multiplicative (ZMod p × ZMod p × ZMod p))) :
    (Nat.card (MulAut G) : ℚ) / Nat.card G =
      ((p : ℚ) - 1) ^ 3 * (p + 1) * (p ^ 2 + p + 1) := by
  obtain ⟨iso⟩ := hiso
  rw [mulAut_div_card_eq_addAut_div_card]
  exact addAut_div_card_of_addEquiv_zmod_cube hp ⟨addEquivOfMulEquivMultiplicative iso⟩

end ExplicitCases

/-! ### 3. Non-cyclic divisibility and all other cases of `\label{prop: class}` -/

section OtherCases

/-- If $A$ is a non-cyclic finite abelian $p$-group, $(p - 1)^2 \mid |\mathrm{AddAut}(A)|$. -/
theorem sq_sub_one_dvd_card_addAut_of_not_isAddCyclic {A : Type*} [AddCommGroup A] [Finite A]
    {p : ℕ} (hp : p.Prime) (hA : IsAddPGroup p A) (hnc : ¬ IsAddCyclic A) :
    (p - 1) ^ 2 ∣ Nat.card (AddAut A) := by
  obtain ⟨m, e, k, he, hpos, _, ⟨iso⟩⟩ := exists_block_normalForm_of_isAddPGroup hp hA
  let n := ∑ j : Fin m, k j
  let eFlat := blockExponents e k
  have heFlat_mono : Monotone eFlat := blockExponents_monotone he.monotone
  have heFlat_pos : ∀ u, 1 ≤ eFlat u := fun u ↦ by
    dsimp [eFlat]; rw [blockExponents_def]; exact hpos ((sigmaFinEquivFin k).symm u).1
  let curry : (∀ j : Fin m, Fin (k j) → ZMod (p ^ e j)) ≃+
      ∀ x : Σ j : Fin m, Fin (k j), ZMod (p ^ e x.1) :=
    { toFun := fun f x ↦ f x.1 x.2
      invFun := fun g j i ↦ g ⟨j, i⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  let reidx0 : (∀ x : Σ j : Fin m, Fin (k j), ZMod (p ^ e x.1)) ≃+
      ∀ u : Fin n, ZMod (p ^ e ((sigmaFinEquivFin k).symm u).1) :=
    (RingEquiv.piCongrLeft' (fun x : Σ j : Fin m, Fin (k j) ↦ ZMod (p ^ e x.1))
      (sigmaFinEquivFin k)).toAddEquiv
  let reidx1 : (∀ u : Fin n, ZMod (p ^ e ((sigmaFinEquivFin k).symm u).1)) ≃+
      ∀ u : Fin n, ZMod (p ^ eFlat u) :=
    AddEquiv.piCongrRight fun u ↦
      (ZMod.ringEquivCongr (by dsimp [eFlat]; rw [blockExponents_def])).toAddEquiv
  let fullIso : A ≃+ ∀ u : Fin n, ZMod (p ^ eFlat u) :=
    iso.trans (curry.trans (reidx0.trans reidx1))
  have hn_ge2 : 2 ≤ n := by
    by_contra! hlt
    have hcases : n = 0 ∨ n = 1 := by omega
    rcases hcases with hn0 | hn1
    · have : IsEmpty (Fin n) := ⟨fun u ↦ by have := u.isLt; omega⟩
      have : Subsingleton A := fullIso.toEquiv.subsingleton
      exact hnc inferInstance
    · let cEquiv : A ≃+ ZMod (p ^ eFlat ⟨0, by omega⟩) :=
        fullIso.trans (piFinEqOneAddEquiv hn1)
      exact hnc ((isAddCyclic_congr cEquiv).mpr inferInstance)
  let u0 : Fin n := ⟨0, by omega⟩
  let u1 : Fin n := ⟨1, by omega⟩
  have hu01 : u0 ≠ u1 := by simp [Fin.ext_iff, u0, u1]
  let f : Fin n → ℕ := fun u ↦ p ^ AddCommGroup.hillarRheaMaxIdx eFlat u - p ^ u.1
  have hf0 : p - 1 ∣ f u0 := by
    simpa [f, u0] using Nat.sub_one_dvd_pow_sub_one (x := p)
      (n := AddCommGroup.hillarRheaMaxIdx eFlat u0)
  have hf1 : p - 1 ∣ f u1 := by
    have hd1 : 1 + 1 ≤ AddCommGroup.hillarRheaMaxIdx eFlat u1 :=
      AddCommGroup.le_hillarRheaMaxIdx_of_monotone heFlat_mono u1
    have hfact : f u1 = p * (p ^ (AddCommGroup.hillarRheaMaxIdx eFlat u1 - 1) - 1) := by
      dsimp [f, u1]
      rw [pow_one, Nat.mul_sub_left_distrib, mul_one, ← pow_succ',
        Nat.sub_add_cancel (le_trans (by decide) hd1)]
    rw [hfact]
    exact dvd_mul_of_dvd_right
      (@Nat.sub_one_dvd_pow_sub_one p (AddCommGroup.hillarRheaMaxIdx eFlat u1 - 1)) p
  have hprod_dvd : (p - 1) ^ 2 ∣ ∏ u : Fin n, f u := by
    rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ u0),
      ← Finset.mul_prod_erase (Finset.univ.erase u0) f
        (Finset.mem_erase.mpr ⟨hu01.symm, Finset.mem_univ u1⟩),
      ← mul_assoc, sq]
    exact dvd_mul_of_dvd_left (mul_dvd_mul hf0 hf1) _
  rw [Nat.card_congr (AddAut.congr fullIso).toEquiv,
    AddCommGroup.card_addAut_pi_zmod_prime_pow_hillarRhea hp heFlat_mono heFlat_pos]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hprod_dvd _) _

/-- If $G$ is a non-cyclic finite abelian $p$-group, $(p - 1)^2 \mid |\mathrm{MulAut}(G)|$. -/
theorem sq_sub_one_dvd_card_mulAut_of_not_isCyclic {G : Type*} [CommGroup G] [Finite G]
    {p : ℕ} (hp : p.Prime) (hG : IsPGroup p G) (hnc : ¬ IsCyclic G) :
    (p - 1) ^ 2 ∣ Nat.card (MulAut G) := by
  rw [natCard_mulAut_eq_natCard_addAut_additive]
  exact sq_sub_one_dvd_card_addAut_of_not_isAddCyclic hp (isAddPGroup_additive_iff.mpr hG)
    (fun hc ↦ hnc (isAddCyclic_additive_iff.mp hc))

private lemma le_hillarRheaC_add_sum {m : ℕ} (e k : Fin m → ℕ)
    (hpos : ∀ j, 1 ≤ e j) (hk : ∀ j, 1 ≤ k j) :
    ∑ j : Fin m, e j * k j ≤ hillarRheaC e k + ∑ j : Fin m, k j := by
  rw [hillarRheaC_def, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hle_inner : 1 ≤ ∑ i : Fin m, if j ≤ i then k i else 0 := by
    have hmem := Finset.single_le_sum (f := fun i : Fin m ↦ if j ≤ i then k i else 0)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
    simp only [le_refl, ↓reduceIte] at hmem
    exact le_trans (hk j) hmem
  have h1 : (e j - 1) * k j ≤ (e j - 1) * k j * ∑ i : Fin m, if j ≤ i then k i else 0 :=
    Nat.le_mul_of_pos_right _ hle_inner
  have h2 : e j * k j = (e j - 1) * k j + k j := by
    conv_lhs => rw [← Nat.sub_add_cancel (hpos j), add_mul, one_mul]
  omega

private lemma block_valExp_classification {m : ℕ} {e k : Fin m → ℕ}
    (hpos : ∀ j, 1 ≤ e j) (hk : ∀ j, 1 ≤ k j) (hn_pos : 0 < ∑ j : Fin m, k j) :
    (∑ j : Fin m, k j = 1) ∨
    (∑ j : Fin m, k j = 2 ∧ m = 1 ∧ ∀ j : Fin m, j.1 = 0 → e j = 1) ∨
    (∑ j : Fin m, k j = 2 ∧ m = 2 ∧ ∀ j : Fin m, j.1 = 0 → e j = 1) ∨
    (∑ j : Fin m, k j = 3 ∧ m = 1 ∧ ∀ j : Fin m, j.1 = 0 → e j = 1) ∨
    (∑ j : Fin m, e j * k j + 1 ≤ hillarRheaValExp e k) := by
  have hm_pos : 0 < m := by
    by_contra! hm0
    have hm_zero : m = 0 := Nat.le_zero.mp hm0
    subst hm_zero
    simp at hn_pos
  have hm_le_n : m ≤ ∑ j : Fin m, k j := by
    simpa using Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hk j
  rcases Nat.lt_trichotomy (∑ j : Fin m, k j) 2 with hn1 | hn2 | hn3
  · left; omega
  · have hm_cases : m = 1 ∨ m = 2 := by omega
    rcases hm_cases with rfl | rfl
    · have hk0 : k 0 = 2 := by simpa using hn2
      by_cases he0 : e 0 = 1
      · right; left
        exact ⟨hn2, rfl, fun j hj ↦ by rw [show j = 0 from Fin.ext hj]; exact he0⟩
      · right; right; right; right
        have he0_ge2 : 2 ≤ e 0 := by have := hpos 0; omega
        have ha_eq : ∑ j : Fin 1, e j * k j = 2 * e 0 := by simp [hk0, mul_comm]
        have hd_eq : hillarRheaD e k = 0 := by simp [hillarRheaD_def]
        have hc_eq : hillarRheaC e k = 4 * (e 0 - 1) := by
          simp [hillarRheaC_def, hk0]; ring
        rw [hillarRheaValExp_def, hn2, hd_eq, hc_eq, ha_eq]
        omega
    · have hk01 : k 0 + k 1 = 2 := by simpa [Fin.sum_univ_two] using hn2
      have hk0_eq : k 0 = 1 := by have := hk 0; have := hk 1; omega
      have hk1_eq : k 1 = 1 := by omega
      by_cases he0 : e 0 = 1
      · right; right; left
        exact ⟨hn2, rfl, fun j hj ↦ by rw [show j = 0 from Fin.ext hj]; exact he0⟩
      · right; right; right; right
        have he0_ge2 : 2 ≤ e 0 := by have := hpos 0; omega
        have hd_ge : e 0 ≤ hillarRheaD e k := by
          rw [hillarRheaD_def, Fin.sum_univ_two]; simp [hk0_eq, hk1_eq]
        have hc_ge := le_hillarRheaC_add_sum e k hpos hk
        rw [hillarRheaValExp_def]
        rw [hn2] at hc_ge ⊢
        omega
  · have hn_ge3 : 3 ≤ ∑ j : Fin m, k j := hn3
    by_cases h4 : m = 1 ∧ ∑ j : Fin m, k j = 3 ∧ ∀ j : Fin m, j.1 = 0 → e j = 1
    · right; right; right; left; exact ⟨h4.2.1, h4.1, h4.2.2⟩
    · right; right; right; right
      have hc_ge := le_hillarRheaC_add_sum e k hpos hk
      rw [hillarRheaValExp_def]
      by_cases hm2 : 2 ≤ m
      · have htri : ∑ j : Fin m, k j ≤ (∑ j : Fin m, k j - 1) * (∑ j : Fin m, k j) / 2 := by
          rw [Nat.le_div_iff_mul_le (by decide)]
          calc (∑ j : Fin m, k j) * 2 ≤ (∑ j : Fin m, k j) * (∑ j : Fin m, k j - 1) :=
                Nat.mul_le_mul_left _ (by omega)
            _ = (∑ j : Fin m, k j - 1) * (∑ j : Fin m, k j) := mul_comm _ _
        have hd_pos : 1 ≤ hillarRheaD e k := by
          rw [hillarRheaD_def]
          let j0 : Fin m := ⟨0, by omega⟩
          let j1 : Fin m := ⟨1, by omega⟩
          have hj01 : j0 < j1 := by simp [j0, j1]
          have hmem0 := Finset.single_le_sum (f := fun j : Fin m ↦
            e j * k j * ∑ i : Fin m, if j < i then k i else 0)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j0)
          have hmem1 := Finset.single_le_sum (f := fun i : Fin m ↦ if j0 < i then k i else 0)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j1)
          simp only [hj01, ↓reduceIte] at hmem1
          exact le_trans (Nat.mul_pos (Nat.mul_pos (hpos j0) (hk j0)) (hk j1))
            (le_trans (Nat.mul_le_mul_left _ hmem1) hmem0)
        omega
      · have hm1 : m = 1 := by omega
        subst hm1
        have hk0 : k 0 = ∑ j : Fin 1, k j := by simp
        have ha_eq : ∑ j : Fin 1, e j * k j = e 0 * k 0 := by simp
        have hc_eq : hillarRheaC e k = (e 0 - 1) * k 0 * k 0 := by simp [hillarRheaC_def]
        by_cases hk_gt3 : 4 ≤ k 0
        · have htri : k 0 + 1 ≤ (k 0 - 1) * k 0 / 2 := by
            rw [Nat.le_div_iff_mul_le (by decide)]
            calc (k 0 + 1) * 2 = 2 * k 0 + 2 := by ring
              _ ≤ 3 * k 0 := by omega
              _ = k 0 * 3 := mul_comm 3 _
              _ ≤ k 0 * (k 0 - 1) := Nat.mul_le_mul_left _ (by omega)
              _ = (k 0 - 1) * k 0 := mul_comm _ _
          rw [← hk0]
          omega
        · have hk_eq3 : k 0 = 3 := by omega
          have he0_ge2 : 2 ≤ e 0 := by
            have := hpos 0
            by_contra! hle
            exact h4 ⟨rfl, by simpa using hk_eq3,
              fun j hj ↦ by rw [show j = 0 from Fin.ext hj]; omega⟩
          obtain ⟨t, ht⟩ : ∃ t, e 0 = t + 1 := ⟨e 0 - 1, by omega⟩
          rw [ha_eq, hc_eq, ← hk0, hk_eq3, ht]
          norm_num
          omega

/-- In all cases other than items (1)--(4), $|A| \cdot (p (p - 1)^2)$ divides
$|\mathrm{AddAut}(A)|$. -/
theorem natCard_mul_dvd_card_addAut_of_other {A : Type*} [AddCommGroup A] [Finite A]
    [Nontrivial A] {p : ℕ} (hp : p.Prime) (hA : IsAddPGroup p A)
    (h1 : ¬ IsAddCyclic A)
    (h2 : ¬ Nonempty (A ≃+ ZMod p × ZMod p))
    (h3 : ∀ i : ℕ, 1 < i → ¬ Nonempty (A ≃+ ZMod p × ZMod (p ^ i)))
    (h4 : ¬ Nonempty (A ≃+ ZMod p × ZMod p × ZMod p)) :
    Nat.card A * (p * (p - 1) ^ 2) ∣ Nat.card (AddAut A) := by
  obtain ⟨m, e, k, he, hpos, hk, ⟨iso⟩⟩ := exists_block_normalForm_of_isAddPGroup hp hA
  set n := ∑ j : Fin m, k j
  set a := ∑ j : Fin m, e j * k j
  have hcardA : Nat.card A = p ^ a := by
    rw [Nat.card_congr iso.toEquiv, natCard_block hp e k]
  have h1_lt : 1 < Nat.card A := Finite.one_lt_card
  have ha_pos : 0 < a := by
    by_contra! ha0
    have ha_zero : a = 0 := Nat.le_zero.mp ha0
    rw [ha_zero, pow_zero] at hcardA
    omega
  have hn_pos : 0 < n := by
    by_contra! hn0
    have hn_zero : n = 0 := Nat.le_zero.mp hn0
    have hk_zero : ∀ j : Fin m, k j = 0 := fun j ↦ by
      have := Finset.single_le_sum (f := k) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
      omega
    have ha_zero : a = 0 := by simp [a, hk_zero]
    omega
  have hval_ge : a + 1 ≤ hillarRheaValExp e k := by
    rcases block_valExp_classification hpos hk hn_pos with
      hn1 | ⟨hn2, hm1, he0⟩ | ⟨hn2, hm2, he0⟩ | ⟨hn3, hm1, he0⟩ | hge
    · exfalso
      have hm_pos : 0 < m := by
        by_contra! hm0
        have hm_zero : m = 0 := Nat.le_zero.mp hm0
        subst hm_zero
        simp at hn1
      have hm1 : m = 1 := by
        have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hk j
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
          at hsum
        omega
      subst hm1
      have hk0 : k 0 = 1 := by simpa [n] using hn1
      let cEquiv : A ≃+ ZMod (p ^ e 0) :=
        iso.trans ((piFinEqOneAddEquiv rfl).trans (piFinEqOneAddEquiv hk0))
      exact h1 ((isAddCyclic_congr cEquiv).mpr inferInstance)
    · exfalso
      subst hm1
      have hk0 : k 0 = 2 := by simpa [n] using hn2
      have he0' : e 0 = 1 := he0 0 rfl
      let zEquiv : ZMod (p ^ e 0) ≃+ ZMod p :=
        (ZMod.ringEquivCongr (by rw [he0', pow_one])).toAddEquiv
      let cEquiv : A ≃+ ZMod p × ZMod p :=
        iso.trans ((piFinEqOneAddEquiv rfl).trans ((finCongrAddEquiv _ hk0).trans
          ((piFinTwoAddEquiv (α := fun _ ↦ ZMod (p ^ e 0))).trans
            (AddEquiv.prodCongr zEquiv zEquiv))))
      exact h2 ⟨cEquiv⟩
    · exfalso
      subst hm2
      have hk01 : k 0 + k 1 = 2 := by simpa [n, Fin.sum_univ_two] using hn2
      have hk0 : k 0 = 1 := by have := hk 0; have := hk 1; omega
      have hk1 : k 1 = 1 := by omega
      have he0' : e 0 = 1 := he0 0 rfl
      have hi : 1 < e 1 := by have := he (show (0 : Fin 2) < 1 by decide); omega
      let cEquiv : A ≃+ ZMod p × ZMod (p ^ e 1) :=
        iso.trans (piFinTwoAddEquiv.trans
          (AddEquiv.prodCongr
            ((piFinEqOneAddEquiv hk0).trans
              (ZMod.ringEquivCongr (by rw [he0', pow_one])).toAddEquiv)
            (piFinEqOneAddEquiv hk1)))
      exact h3 (e 1) hi ⟨cEquiv⟩
    · exfalso
      subst hm1
      have hk0 : k 0 = 3 := by simpa [n] using hn3
      have he0' : e 0 = 1 := he0 0 rfl
      let zEquiv : ZMod (p ^ e 0) ≃+ ZMod p :=
        (ZMod.ringEquivCongr (by rw [he0', pow_one])).toAddEquiv
      let cEquiv : A ≃+ ZMod p × ZMod p × ZMod p :=
        iso.trans ((piFinEqOneAddEquiv rfl).trans ((finCongrAddEquiv _ hk0).trans
          ((piFinThreeAddEquiv (ZMod (p ^ e 0))).trans
            (AddEquiv.prodCongr zEquiv (AddEquiv.prodCongr zEquiv zEquiv)))))
      exact h4 ⟨cEquiv⟩
    · exact hge
  have haut_ne : Nat.card (AddAut A) ≠ 0 := Nat.card_pos.ne'
  have hfac : (Nat.card (AddAut A)).factorization p = hillarRheaValExp e k := by
    rw [Nat.card_congr (AddAut.congr iso).toEquiv]
    exact factorization_card_addAut_block hp he hpos
  have hp_pow_dvd : Nat.card A * p ∣ Nat.card (AddAut A) := by
    rw [hcardA, ← pow_succ, hp.pow_dvd_iff_le_factorization haut_ne, hfac]
    exact hval_ge
  have hsq_dvd : (p - 1) ^ 2 ∣ Nat.card (AddAut A) :=
    sq_sub_one_dvd_card_addAut_of_not_isAddCyclic hp hA h1
  have hcop : Nat.Coprime (Nat.card A * p) ((p - 1) ^ 2) := by
    rw [hcardA, ← pow_succ]
    exact ((coprime_sub_one_prime hp).symm.pow_left (a + 1)).pow_right 2
  simpa [mul_assoc] using hcop.mul_dvd_of_dvd_of_dvd hp_pow_dvd hsq_dvd

/-- In all cases other than items (1)--(4), $|G| \cdot (p (p - 1)^2)$ divides
$|\mathrm{MulAut}(G)|$. -/
theorem natCard_mul_dvd_card_mulAut_of_other {G : Type*} [CommGroup G] [Finite G]
    [Nontrivial G] {p : ℕ} (hp : p.Prime) (hG : IsPGroup p G)
    (h1 : ¬ IsCyclic G)
    (h2 : ¬ Nonempty (G ≃* Multiplicative (ZMod p × ZMod p)))
    (h3 : ∀ i : ℕ, 1 < i → ¬ Nonempty (G ≃* Multiplicative (ZMod p × ZMod (p ^ i))))
    (h4 : ¬ Nonempty (G ≃* Multiplicative (ZMod p × ZMod p × ZMod p))) :
    Nat.card G * (p * (p - 1) ^ 2) ∣ Nat.card (MulAut G) := by
  have hcard : Nat.card G = Nat.card (Additive G) := Nat.card_congr Additive.ofMul
  rw [hcard, natCard_mulAut_eq_natCard_addAut_additive]
  exact natCard_mul_dvd_card_addAut_of_other hp (isAddPGroup_additive_iff.mpr hG)
    (fun hc ↦ h1 (isAddCyclic_additive_iff.mp hc))
    (fun ⟨e⟩ ↦ h2 ⟨mulEquivMultiplicativeOfAddEquiv e⟩)
    (fun i hi ⟨e⟩ ↦ h3 i hi ⟨mulEquivMultiplicativeOfAddEquiv e⟩)
    (fun ⟨e⟩ ↦ h4 ⟨mulEquivMultiplicativeOfAddEquiv e⟩)

/-- Additive all-other-cases bound: when $A$ is outside the cyclic and small-rank families,
$|\mathrm{AddAut}(A)|/|A|$ equals a positive natural number divisible by $p(p - 1)^2$. -/
theorem prop_class_other_add {A : Type*} [AddCommGroup A] [Finite A] [Nontrivial A]
    {p : ℕ} (hp : p.Prime) (hA : IsAddPGroup p A)
    (h1 : ¬ IsAddCyclic A)
    (h2 : ¬ Nonempty (A ≃+ ZMod p × ZMod p))
    (h3 : ∀ i : ℕ, 1 < i → ¬ Nonempty (A ≃+ ZMod p × ZMod (p ^ i)))
    (h4 : ¬ Nonempty (A ≃+ ZMod p × ZMod p × ZMod p)) :
    ∃ q : ℕ, 0 < q ∧ p * (p - 1) ^ 2 ∣ q ∧
      (Nat.card (AddAut A) : ℚ) / Nat.card A = q := by
  obtain ⟨k, hk⟩ := natCard_mul_dvd_card_addAut_of_other hp hA h1 h2 h3 h4
  refine ⟨p * (p - 1) ^ 2 * k, ?_, dvd_mul_right _ _, ?_⟩
  · by_contra! h0
    have hk0 : p * (p - 1) ^ 2 * k = 0 := Nat.le_zero.mp h0
    have haut0 : Nat.card (AddAut A) = 0 := calc
      Nat.card (AddAut A) = Nat.card A * (p * (p - 1) ^ 2) * k := hk
      _ = (p * (p - 1) ^ 2 * k) * Nat.card A := by ring
      _ = 0 := by rw [hk0, zero_mul]
    exact Nat.card_pos.ne' haut0
  · have hA_ne : (Nat.card A : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    have hmul : Nat.card (AddAut A) = Nat.card A * (p * (p - 1) ^ 2 * k) := by rw [hk, mul_assoc]
    rw [hmul]; push_cast; field_simp

/-- Multiplicative all-other-cases bound: when $G$ is outside the cyclic and small-rank families,
$|\mathrm{MulAut}(G)|/|G|$ equals a positive natural number divisible by $p(p - 1)^2$. -/
theorem prop_class_other {G : Type*} [CommGroup G] [Finite G] [Nontrivial G]
    {p : ℕ} (hp : p.Prime) (hG : IsPGroup p G)
    (h1 : ¬ IsCyclic G)
    (h2 : ¬ Nonempty (G ≃* Multiplicative (ZMod p × ZMod p)))
    (h3 : ∀ i : ℕ, 1 < i → ¬ Nonempty (G ≃* Multiplicative (ZMod p × ZMod (p ^ i))))
    (h4 : ¬ Nonempty (G ≃* Multiplicative (ZMod p × ZMod p × ZMod p))) :
    ∃ q : ℕ, 0 < q ∧ p * (p - 1) ^ 2 ∣ q ∧
      (Nat.card (MulAut G) : ℚ) / Nat.card G = q := by
  rw [mulAut_div_card_eq_addAut_div_card]
  exact prop_class_other_add hp (isAddPGroup_additive_iff.mpr hG)
    (fun hc ↦ h1 (isAddCyclic_additive_iff.mp hc))
    (fun ⟨e⟩ ↦ h2 ⟨mulEquivMultiplicativeOfAddEquiv e⟩)
    (fun i hi ⟨e⟩ ↦ h3 i hi ⟨mulEquivMultiplicativeOfAddEquiv e⟩)
    (fun ⟨e⟩ ↦ h4 ⟨mulEquivMultiplicativeOfAddEquiv e⟩)

end OtherCases

/-! ### 4. Complete 5-case classification and rational `num`/`den` corollary -/

section Classification

/-- Five-case classification of $|\mathrm{MulAut}(G)|/|G|$ for any nontrivial finite abelian
$p$-group $G$. -/
theorem prop_class_classification {G : Type*} [CommGroup G] [Finite G] [Nontrivial G]
    {p : ℕ} (hp : p.Prime) (hG : IsPGroup p G) :
    (IsCyclic G → (Nat.card (MulAut G) : ℚ) / Nat.card G = ((p : ℚ) - 1) / p) ∧
    (Nonempty (G ≃* Multiplicative (ZMod p × ZMod p)) →
      (Nat.card (MulAut G) : ℚ) / Nat.card G = ((p : ℚ) - 1) ^ 2 * (p + 1) / p) ∧
    (∀ i : ℕ, 1 < i → Nonempty (G ≃* Multiplicative (ZMod p × ZMod (p ^ i))) →
      (Nat.card (MulAut G) : ℚ) / Nat.card G = ((p : ℚ) - 1) ^ 2) ∧
    (Nonempty (G ≃* Multiplicative (ZMod p × ZMod p × ZMod p)) →
      (Nat.card (MulAut G) : ℚ) / Nat.card G =
        ((p : ℚ) - 1) ^ 3 * (p + 1) * (p ^ 2 + p + 1)) ∧
    (¬ IsCyclic G →
      ¬ Nonempty (G ≃* Multiplicative (ZMod p × ZMod p)) →
      (∀ i : ℕ, 1 < i → ¬ Nonempty (G ≃* Multiplicative (ZMod p × ZMod (p ^ i)))) →
      ¬ Nonempty (G ≃* Multiplicative (ZMod p × ZMod p × ZMod p)) →
      ∃ q : ℕ, 0 < q ∧ p * (p - 1) ^ 2 ∣ q ∧
        (Nat.card (MulAut G) : ℚ) / Nat.card G = q) :=
  ⟨fun _ ↦ mulAut_div_card_of_isCyclic hp hG,
   fun h ↦ mulAut_div_card_of_mulEquiv_zmod_prod_zmod hp h,
   fun _ hi h ↦ mulAut_div_card_of_mulEquiv_zmod_prod_zmod_pow hp hi h,
   fun h ↦ mulAut_div_card_of_mulEquiv_zmod_cube hp h,
   fun h1 h2 h3 h4 ↦ prop_class_other hp hG h1 h2 h3 h4⟩

/-- Exhaustive 5-way disjunction for $|\mathrm{AddAut}(A)|/|A|$ on any nontrivial finite
additive abelian $p$-group $A$. -/
theorem addPGroup_aut_div_card_cases {A : Type*} [AddCommGroup A] [Finite A] [Nontrivial A]
    {p : ℕ} (hp : p.Prime) (hA : IsAddPGroup p A) :
    (IsAddCyclic A ∧ (Nat.card (AddAut A) : ℚ) / Nat.card A = ((p : ℚ) - 1) / p) ∨
    (Nonempty (A ≃+ ZMod p × ZMod p) ∧
      (Nat.card (AddAut A) : ℚ) / Nat.card A = ((p : ℚ) - 1) ^ 2 * (p + 1) / p) ∨
    ((∃ i : ℕ, 1 < i ∧ Nonempty (A ≃+ ZMod p × ZMod (p ^ i))) ∧
      (Nat.card (AddAut A) : ℚ) / Nat.card A = ((p : ℚ) - 1) ^ 2) ∨
    (Nonempty (A ≃+ ZMod p × ZMod p × ZMod p) ∧
      (Nat.card (AddAut A) : ℚ) / Nat.card A =
        ((p : ℚ) - 1) ^ 3 * (p + 1) * (p ^ 2 + p + 1)) ∨
    (∃ q : ℕ, 0 < q ∧ p * (p - 1) ^ 2 ∣ q ∧
      (Nat.card (AddAut A) : ℚ) / Nat.card A = q) := by
  by_cases h1 : IsAddCyclic A
  · exact Or.inl ⟨h1, addAut_div_card_of_isAddCyclic hp hA⟩
  · by_cases h2 : Nonempty (A ≃+ ZMod p × ZMod p)
    · exact Or.inr (Or.inl ⟨h2, addAut_div_card_of_addEquiv_zmod_prod_zmod hp h2⟩)
    · by_cases h3 : ∃ i : ℕ, 1 < i ∧ Nonempty (A ≃+ ZMod p × ZMod (p ^ i))
      · rcases h3 with ⟨i, hi, hiso⟩
        exact Or.inr (Or.inr (Or.inl ⟨⟨i, hi, hiso⟩,
          addAut_div_card_of_addEquiv_zmod_prod_zmod_pow hp hi hiso⟩))
      · by_cases h4 : Nonempty (A ≃+ ZMod p × ZMod p × ZMod p)
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h4,
            addAut_div_card_of_addEquiv_zmod_cube hp h4⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr
            (prop_class_other_add hp hA h1 h2 (fun i hi hiso ↦ h3 ⟨i, hi, hiso⟩) h4))))

/-- Exhaustive 5-way disjunction for $|\mathrm{MulAut}(G)|/|G|$ on any nontrivial finite
multiplicative abelian $p$-group $G$. -/
theorem pgroup_aut_div_card_cases {G : Type*} [CommGroup G] [Finite G] [Nontrivial G]
    {p : ℕ} (hp : p.Prime) (hG : IsPGroup p G) :
    (IsCyclic G ∧ (Nat.card (MulAut G) : ℚ) / Nat.card G = ((p : ℚ) - 1) / p) ∨
    (Nonempty (G ≃* Multiplicative (ZMod p × ZMod p)) ∧
      (Nat.card (MulAut G) : ℚ) / Nat.card G = ((p : ℚ) - 1) ^ 2 * (p + 1) / p) ∨
    ((∃ i : ℕ, 1 < i ∧ Nonempty (G ≃* Multiplicative (ZMod p × ZMod (p ^ i)))) ∧
      (Nat.card (MulAut G) : ℚ) / Nat.card G = ((p : ℚ) - 1) ^ 2) ∨
    (Nonempty (G ≃* Multiplicative (ZMod p × ZMod p × ZMod p)) ∧
      (Nat.card (MulAut G) : ℚ) / Nat.card G =
        ((p : ℚ) - 1) ^ 3 * (p + 1) * (p ^ 2 + p + 1)) ∨
    (∃ q : ℕ, 0 < q ∧ p * (p - 1) ^ 2 ∣ q ∧
      (Nat.card (MulAut G) : ℚ) / Nat.card G = q) := by
  by_cases h1 : IsCyclic G
  · exact Or.inl ⟨h1, mulAut_div_card_of_isCyclic hp hG⟩
  · by_cases h2 : Nonempty (G ≃* Multiplicative (ZMod p × ZMod p))
    · exact Or.inr (Or.inl ⟨h2, mulAut_div_card_of_mulEquiv_zmod_prod_zmod hp h2⟩)
    · by_cases h3 : ∃ i : ℕ, 1 < i ∧ Nonempty (G ≃* Multiplicative (ZMod p × ZMod (p ^ i)))
      · rcases h3 with ⟨i, hi, hiso⟩
        exact Or.inr (Or.inr (Or.inl ⟨⟨i, hi, hiso⟩,
          mulAut_div_card_of_mulEquiv_zmod_prod_zmod_pow hp hi hiso⟩))
      · by_cases h4 : Nonempty (G ≃* Multiplicative (ZMod p × ZMod p × ZMod p))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h4,
            mulAut_div_card_of_mulEquiv_zmod_cube hp h4⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr
            (prop_class_other hp hG h1 h2 (fun i hi hiso ↦ h3 ⟨i, hi, hiso⟩) h4))))

private lemma rat_num_den_of_nat_div_coprime {a b : ℕ} (hb : 0 < b) (hcop : Nat.Coprime a b) :
    (((a : ℚ) / b).num = (a : ℤ)) ∧ (((a : ℚ) / b).den = b) := by
  have hb_int : (0 : ℤ) < (b : ℤ) := Int.natCast_pos.mpr hb
  have hcop_int : Nat.Coprime (a : ℤ).natAbs (b : ℤ).natAbs := by simpa using hcop
  have hnum : ((a : ℤ) / (b : ℤ) : ℚ).num = (a : ℤ) := Rat.num_div_eq_of_coprime hb_int hcop_int
  have hden : ((a : ℤ) / (b : ℤ) : ℚ).den = b :=
    Int.ofNat.inj (Rat.den_div_eq_of_coprime hb_int hcop_int)
  simpa using And.intro hnum hden

private lemma num_den_props_of_nat_pos {r : ℚ} (q : ℕ) {p : ℕ} (hr : r = q) (hq : 0 < q)
    (hp : p.Prime) (hsq : (p - 1) ^ 2 ∣ q) :
    (r.den = 1 ∨ r.den = p) ∧ 0 < r.num ∧ p - 1 ∣ r.num.natAbs ∧
      (r.den = 1 → (p - 1) ^ 2 ∣ r.num.natAbs) ∧
      (r.den = p → r = ((p : ℚ) - 1) / p ∨ r = ((p : ℚ) - 1) ^ 2 * (p + 1) / p) := by
  have hnum : (q : ℚ).num = (q : ℤ) := by simp
  have hden : (q : ℚ).den = 1 := by simp
  rw [hr, hnum, hden]
  refine ⟨Or.inl rfl, Int.natCast_pos.mpr hq, ?_, ?_, fun hp1 ↦ absurd hp1.symm hp.ne_one⟩
  · rw [Int.natAbs_natCast]
    exact dvd_trans (by rw [sq]; exact dvd_mul_right _ _) hsq
  · intro _; rwa [Int.natAbs_natCast]

/-- Reduced numerator and denominator characterization of $r = |\mathrm{MulAut}(G)|/|G|$ for any
nontrivial finite abelian $p$-group $G$: $r.\mathrm{den} \in \{1, p\}$, $0 < r.\mathrm{num}$,
$p - 1 \mid r.\mathrm{num.natAbs}$, $(p - 1)^2 \mid r.\mathrm{num.natAbs}$ if
$r.\mathrm{den} = 1$, and $r \in \{(p - 1)/p,\, (p - 1)^2 (p + 1)/p\}$ if $r.\mathrm{den} = p$. -/
theorem mulAut_div_card_num_den_of_isPGroup {G : Type*} [CommGroup G] [Finite G]
    [Nontrivial G] {p : ℕ} (hp : p.Prime) (hG : IsPGroup p G) :
    let r : ℚ := (Nat.card (MulAut G) : ℚ) / Nat.card G
    (r.den = 1 ∨ r.den = p) ∧
      0 < r.num ∧
      p - 1 ∣ r.num.natAbs ∧
      (r.den = 1 → (p - 1) ^ 2 ∣ r.num.natAbs) ∧
      (r.den = p → r = ((p : ℚ) - 1) / p ∨ r = ((p : ℚ) - 1) ^ 2 * (p + 1) / p) := by
  intro r
  have hp_ge1 : 1 ≤ p := hp.one_lt.le
  have hp_sub_pos : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  rcases pgroup_aut_div_card_cases hp hG with
    ⟨_, hr⟩ | ⟨_, hr⟩ | ⟨_, hr⟩ | ⟨_, hr⟩ | ⟨q, hq_pos, hdvd, hr⟩
  · have hr_eq : r = ((p - 1 : ℕ) : ℚ) / (p : ℕ) := by
      dsimp [r]; rw [hr]; push_cast [Nat.cast_sub hp_ge1]; rfl
    obtain ⟨hnum, hden⟩ := rat_num_den_of_nat_div_coprime hp.pos (coprime_sub_one_prime hp)
    rw [hr_eq, hnum, hden]
    exact ⟨Or.inr rfl, Int.natCast_pos.mpr hp_sub_pos, by simp,
      fun h1 ↦ absurd h1 hp.ne_one, fun _ ↦ Or.inl (by rw [← hr_eq]; exact hr)⟩
  · have hcop : Nat.Coprime ((p - 1) ^ 2 * (p + 1)) p :=
      ((coprime_sub_one_prime hp).pow_left 2).mul_left (coprime_add_one_prime hp)
    have hr_eq : r = (((p - 1) ^ 2 * (p + 1) : ℕ) : ℚ) / (p : ℕ) := by
      dsimp [r]; rw [hr]; push_cast [Nat.cast_sub hp_ge1]; rfl
    obtain ⟨hnum, hden⟩ := rat_num_den_of_nat_div_coprime hp.pos hcop
    rw [hr_eq, hnum, hden]
    have hpos_num : 0 < (p - 1) ^ 2 * (p + 1) :=
      Nat.mul_pos (pow_pos hp_sub_pos 2) (Nat.succ_pos p)
    refine ⟨Or.inr rfl, Int.natCast_pos.mpr hpos_num, ?_,
      fun h1 ↦ absurd h1 hp.ne_one, fun _ ↦ Or.inr (by rw [← hr_eq]; exact hr)⟩
    rw [Int.natAbs_natCast, sq, mul_assoc]
    exact dvd_mul_right _ _
  · exact num_den_props_of_nat_pos ((p - 1) ^ 2)
      (by dsimp [r]; rw [hr]; push_cast [Nat.cast_sub hp_ge1]; rfl)
      (pow_pos hp_sub_pos 2) hp dvd_rfl
  · refine num_den_props_of_nat_pos ((p - 1) ^ 3 * (p + 1) * (p ^ 2 + p + 1))
      (by dsimp [r]; rw [hr]; push_cast [Nat.cast_sub hp_ge1]; rfl)
      (Nat.mul_pos (Nat.mul_pos (pow_pos hp_sub_pos 3) (Nat.succ_pos p)) (Nat.succ_pos _)) hp ?_
    rw [show (p - 1) ^ 3 = (p - 1) ^ 2 * (p - 1) by ring, mul_assoc, mul_assoc]
    exact dvd_mul_right _ _
  · exact num_den_props_of_nat_pos q hr hq_pos hp (dvd_trans (dvd_mul_left _ p) hdvd)

end Classification

end Papers.arxiv_2603_29299
