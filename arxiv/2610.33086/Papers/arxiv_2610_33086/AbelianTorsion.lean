module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sean Dimmock, "Non-Induced Representations
   in Characteristic Zero", arXiv:2610.33086, https://arxiv.org/abs/2610.33086. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2610_33086.Defs
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Torsion, Mod-`p` Reduction, and Order-`p` Subgroup Sums for Abelian Groups

This module formalizes the first half of Section 2.2 (Lemma 5, its two immediate corollaries,
Proposition 6, and Lemma 7) of Sean Dimmock, *Non-Induced Representations in Characteristic Zero*
(`arXiv:2610.33086`).

## Main declarations

* `Papers.«arxiv-2610.33086».pPrimaryComponent`: the `p`-primary subgroup
  `G_p = {g ∈ G | ∃ k, g^{p^k} = 1}` of an abelian group `G`.
* `Papers.«arxiv-2610.33086».pTorsionSubgroup`: the `p`-torsion subgroup
  `G[p] = {g ∈ G | g^p = 1}` of an abelian group `G`.
* `Papers.«arxiv-2610.33086».pRank`: the `p`-rank `r_p` of a finite abelian group `G`.
* `Papers.«arxiv-2610.33086».HasNonCyclicPPrimary`: predicate that `p` is prime and `G_p` is
  non-cyclic (`r_p > 1`).
* `Papers.«arxiv-2610.33086».HasPPrimaryType`: predicate that `G_p` is isomorphic to
  `∏_{i : Fin r} C_{p^{a_i}}` with `a_i > 0`.
* `Papers.«arxiv-2610.33086».nsmul_prime_nonInducedRepRing_eq_zero` and
  `Papers.«arxiv-2610.33086».zmodAlgebraOfNonCyclicPPrimary`: Lemma 5 (`main.tex:125-127`) — if `G`
  has a non-cyclic `p`-primary component, then `p Q_k(G) = 0` and `Q_k(G)` carries a canonical
  `𝔽_p`-algebra structure.
* `Papers.«arxiv-2610.33086».nonInducedRepRing_subsingleton_of_two_nonCyclicPPrimary`: Corollary of
  Lemma 5 (`main.tex:164`) — if `G` has non-cyclic `p`-primary and `q`-primary components for two
  distinct primes `p ≠ q`, then `Q_k(G) = 0`.
* `Papers.«arxiv-2610.33086».modPInducedIdeal` and
  `Papers.«arxiv-2610.33086».nonInducedRepRing_abelianPGroup_equiv_modP`: Proposition 6
  (`main.tex:167-170`) — `Q_k(G) ≃+* 𝔽_p[Â] ⧸ J(G)` for a non-cyclic abelian `p`-group `G`.
* `Papers.«arxiv-2610.33086».orderPSubgroupSumIdeal` and
  `Papers.«arxiv-2610.33086».modPInducedIdeal_eq_map_pTorsion`: Lemma 7 (`main.tex:196-198`) —
  `J(G) = 𝔽_p[Â] · J(Â[p])`.

## Source correspondence

* Section 2.2 setup (`main.tex:116-123`): `pPrimaryComponent`, `pTorsionSubgroup`, `pRank`,
  `HasNonCyclicPPrimary`, `HasPPrimaryType`.
* Lemma 5 (`main.tex:125-162`): `nsmul_prime_nonInducedRepRing_eq_zero`,
  `natCast_prime_nonInducedRepRing_eq_zero`, `zmodAlgebraOfNonCyclicPPrimary`.
* Immediate corollaries of Lemma 5 (`main.tex:164`):
  `nonInducedRepRing_subsingleton_of_two_nonCyclicPPrimary`.
* Proposition 6 (`main.tex:167-192`): `modPInducedIdeal`,
  `modPInducedIdeal_eq_orderPSubgroupSumIdeal`, `nonInducedRepRing_abelianPGroup_equiv_modP`.
* Lemma 7 (`main.tex:196-201`): `orderPSubgroupSumIdeal`, `modPInducedIdeal_eq_map_pTorsion`.

-/

public section

open scoped MonoidAlgebra

namespace Papers.arxiv_2610_33086

universe u

section PPrimaryStructure

/-- The `p`-primary subgroup `G_p := {g ∈ G | ∃ m : ℕ, g ^ (p ^ m) = 1}` of an abelian group `G`,
consisting of all elements whose order is a power of `p`. -/
def pPrimaryComponent (p : ℕ) (G : Type*) [CommGroup G] : Subgroup G where
  carrier := {g : G | ∃ m : ℕ, g ^ (p ^ m) = 1}
  mul_mem' := by
    rintro a b ⟨m₁, hm₁⟩ ⟨m₂, hm₂⟩
    refine ⟨m₁ + m₂, ?_⟩
    rw [pow_add, mul_pow, pow_mul, hm₁, one_pow, pow_mul', hm₂, one_pow, mul_one]
  one_mem' := ⟨0, one_pow _⟩
  inv_mem' := by
    rintro a ⟨m, hm⟩
    exact ⟨m, by rw [inv_pow, hm, inv_one]⟩

@[simp]
theorem mem_pPrimaryComponent_iff {p : ℕ} {G : Type*} [CommGroup G] {g : G} :
    g ∈ pPrimaryComponent p G ↔ ∃ m : ℕ, g ^ (p ^ m) = 1 :=
  Iff.rfl

/-- The `p`-primary component of an abelian group is a `p`-group. -/
theorem isPGroup_pPrimaryComponent (p : ℕ) (G : Type*) [CommGroup G] :
    IsPGroup p (pPrimaryComponent p G) :=
  fun ⟨_, m, hm⟩ => ⟨m, Subtype.ext hm⟩

/-- An abelian group `G` is a `p`-group if and only if `pPrimaryComponent p G = ⊤`. -/
theorem pPrimaryComponent_eq_top_of_isPGroup {p : ℕ} {G : Type*} [CommGroup G]
    (hG : IsPGroup p G) : pPrimaryComponent p G = ⊤ :=
  eq_top_iff.mpr fun g _ => hG g

/-- The `p`-torsion subgroup `G[p] := {g ∈ G | g ^ p = 1}` of an abelian group `G`. -/
def pTorsionSubgroup (p : ℕ) (G : Type*) [CommGroup G] : Subgroup G :=
  MonoidHom.ker (powMonoidHom p : G →* G)

@[simp]
theorem mem_pTorsionSubgroup_iff {p : ℕ} {G : Type*} [CommGroup G] {g : G} :
    g ∈ pTorsionSubgroup p G ↔ g ^ p = 1 :=
  Iff.rfl

/-- Every `p`-torsion element of `G` belongs to `pPrimaryComponent p G`. -/
theorem pTorsionSubgroup_le_pPrimaryComponent (p : ℕ) (G : Type*) [CommGroup G] :
    pTorsionSubgroup p G ≤ pPrimaryComponent p G :=
  fun _ hg => ⟨1, by simpa using hg⟩

/-- The `p`-rank `r_p` of an abelian group `G`, defined as the `p`-adic valuation of `|G[p]|`. -/
noncomputable def pRank (p : ℕ) (G : Type*) [CommGroup G] : ℕ :=
  (Nat.card (pTorsionSubgroup p G)).factorization p

/-- Predicate that `p` is prime and the `p`-primary component of `G` is non-cyclic. -/
@[expose] def HasNonCyclicPPrimary (p : ℕ) (G : Type*) [CommGroup G] : Prop :=
  p.Prime ∧ ¬ IsCyclic (pPrimaryComponent p G)

/-- Predicate that `G` has `p`-primary component of invariant-factor type `(a_1, ..., a_r)` with
`p` prime and `a_i > 0`, i.e., `G_p ≃* ∏_{i : Fin r} Multiplicative (ZMod (p ^ a_i))`. -/
@[expose] def HasPPrimaryType (p : ℕ) (G : Type u) [CommGroup G] {r : ℕ} (a : Fin r → ℕ) : Prop :=
  p.Prime ∧ (∀ i, 0 < a i) ∧
    Nonempty (pPrimaryComponent p G ≃* ∀ i : Fin r, Multiplicative (ZMod (p ^ a i)))

/-- Congruence of `Multiplicative (ZMod m)` along `m = k`. -/
def multiplicativeZModCongr {m k : ℕ} (h : m = k) :
    Multiplicative (ZMod m) ≃* Multiplicative (ZMod k) :=
  h ▸ MulEquiv.refl _

theorem multiplicativeZModCongr_ofAdd_one {m k : ℕ} (h : m = k) :
    multiplicativeZModCongr h (Multiplicative.ofAdd (1 : ZMod m)) =
      Multiplicative.ofAdd (1 : ZMod k) := by
  subst h
  rfl

@[simp]
theorem multiplicativeZModCongr_symm {m k : ℕ} (h : m = k) :
    (multiplicativeZModCongr h).symm = multiplicativeZModCongr h.symm := by
  subst h
  rfl

private theorem multiplicativeZModCongr_trans {m k l : ℕ} (h₁ : m = k) (h₂ : k = l)
    (x : Multiplicative (ZMod m)) :
    multiplicativeZModCongr h₂ (multiplicativeZModCongr h₁ x) =
      multiplicativeZModCongr (h₁.trans h₂) x := by
  subst h₁
  subst h₂
  rfl

private theorem multiplicativeZModCongr_apply_eq {ι : Type*} {n : ι → ℕ}
    (f : ∀ i, Multiplicative (ZMod (n i))) {i₁ i₂ : ι} (h : i₁ = i₂) :
    multiplicativeZModCongr (congrArg n h) (f i₁) = f i₂ := by
  subst h
  rfl

/-- Every finite abelian `p`-group is isomorphic to a finite product
`∏_{i : Fin r} Multiplicative (ZMod (p ^ a_i))` with `a_i > 0`. -/
theorem exists_mulEquiv_pi_zmod_pow_of_isPGroup {p : ℕ} (hp : p.Prime)
    (P : Type u) [CommGroup P] [Finite P] (hP : IsPGroup p P) :
    ∃ (r : ℕ) (a : Fin r → ℕ), (∀ i, 0 < a i) ∧
      Nonempty (P ≃* ∀ i : Fin r, Multiplicative (ZMod (p ^ a i))) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨ι, hFin, n, hn_gt1, ⟨e⟩⟩ := CommGroup.equiv_prod_multiplicative_zmod_of_finite P
  let eqvFin : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  have hexp : ∀ i : ι, ∃ k : ℕ, 0 < k ∧ n i = p ^ k := by
    intro i
    let : NeZero (n i) := ⟨by have := hn_gt1 i; omega⟩
    let proj : P →* Multiplicative (ZMod (n i)) := (Pi.evalMonoidHom _ i).comp e.toMonoidHom
    have hProjSurj : Function.Surjective proj :=
      (Function.surjective_eval i).comp e.surjective
    have hFactorP : IsPGroup p (Multiplicative (ZMod (n i))) :=
      hP.of_surjective proj hProjSurj
    obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hFactorP
    have hcard : Nat.card (Multiplicative (ZMod (n i))) = n i := by
      rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
    rw [hcard] at hk
    have hk_pos : 0 < k := by
      by_contra hk0
      have hk0' : k = 0 := Nat.eq_zero_of_not_pos hk0
      rw [hk0', pow_zero] at hk
      have := hn_gt1 i
      omega
    exact ⟨k, hk_pos, hk⟩
  let a : Fin (Fintype.card ι) → ℕ := fun j => (hexp (eqvFin j)).choose
  have ha_pos : ∀ j, 0 < a j := fun j => (hexp (eqvFin j)).choose_spec.1
  have hn_eq : ∀ j, n (eqvFin j) = p ^ a j := fun j => (hexp (eqvFin j)).choose_spec.2
  let ePi : ((i : ι) → Multiplicative (ZMod (n i))) ≃*
      ∀ j : Fin (Fintype.card ι), Multiplicative (ZMod (p ^ a j)) :=
    { toFun := fun f j => multiplicativeZModCongr (hn_eq j) (f (eqvFin j))
      invFun := fun g i =>
        let j := eqvFin.symm i
        multiplicativeZModCongr
          ((hn_eq j).symm.trans (congrArg n (eqvFin.apply_symm_apply i))) (g j)
      left_inv := fun f => by
        ext i
        dsimp only
        rw [multiplicativeZModCongr_trans]
        exact multiplicativeZModCongr_apply_eq f (eqvFin.apply_symm_apply i)
      right_inv := fun g => by
        ext j
        dsimp only
        rw [multiplicativeZModCongr_trans]
        exact multiplicativeZModCongr_apply_eq (n := fun k => p ^ a k) g
          (eqvFin.symm_apply_apply j)
      map_mul' := fun f₁ f₂ => by
        ext j
        exact map_mul (multiplicativeZModCongr (hn_eq j)) (f₁ (eqvFin j)) (f₂ (eqvFin j)) }
  exact ⟨Fintype.card ι, a, ha_pos, ⟨e.trans ePi⟩⟩

private noncomputable def zmodPowPTorsionEquiv {p a : ℕ} (hp : p.Prime) (ha : 0 < a) :
    Multiplicative (ZMod p) ≃*
      pTorsionSubgroup p (Multiplicative (ZMod (p ^ a))) := by
  let : NeZero p := ⟨hp.ne_zero⟩
  let : NeZero (p ^ a) := ⟨pow_ne_zero a hp.ne_zero⟩
  have ha_split : p ^ (a - 1) * p = p ^ a := by
    rw [← pow_succ, Nat.sub_add_cancel ha]
  let embFun (x : Multiplicative (ZMod p)) : Multiplicative (ZMod (p ^ a)) :=
    Multiplicative.ofAdd (((Multiplicative.toAdd x).val * p ^ (a - 1) : ℕ) : ZMod (p ^ a))
  have hemb_mem : ∀ x, embFun x ∈ pTorsionSubgroup p (Multiplicative (ZMod (p ^ a))) := by
    intro x
    rw [mem_pTorsionSubgroup_iff]
    apply Multiplicative.toAdd.injective
    dsimp only [embFun]
    rw [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, ← Nat.cast_mul]
    have hmul : p * ((Multiplicative.toAdd x).val * p ^ (a - 1)) =
        (Multiplicative.toAdd x).val * p ^ a := by
      calc p * ((Multiplicative.toAdd x).val * p ^ (a - 1))
          = (Multiplicative.toAdd x).val * (p ^ (a - 1) * p) := by ring
        _ = (Multiplicative.toAdd x).val * p ^ a := by rw [ha_split]
    rw [hmul, Nat.cast_mul, ZMod.natCast_self, mul_zero, toAdd_one]
  have hemb_one : embFun 1 = 1 := by
    simp [embFun]
  have hemb_mul : ∀ x y, embFun (x * y) = embFun x * embFun y := by
    intro x y
    simp only [embFun, ← ofAdd_add]
    congr 1
    have hval : (Multiplicative.toAdd (x * y)).val =
        ((Multiplicative.toAdd x).val + (Multiplicative.toAdd y).val) % p := by
      rw [toAdd_mul]
      exact ZMod.val_add _ _
    have hdiv := Nat.div_add_mod
      ((Multiplicative.toAdd x).val + (Multiplicative.toAdd y).val) p
    have hEqNat : ((Multiplicative.toAdd x).val + (Multiplicative.toAdd y).val) *
        p ^ (a - 1) =
        (((Multiplicative.toAdd x).val + (Multiplicative.toAdd y).val) / p) * p ^ a +
          (Multiplicative.toAdd (x * y)).val * p ^ (a - 1) := by
      calc ((Multiplicative.toAdd x).val + (Multiplicative.toAdd y).val) * p ^ (a - 1)
          = (p * (((Multiplicative.toAdd x).val + (Multiplicative.toAdd y).val) / p) +
              ((Multiplicative.toAdd x).val + (Multiplicative.toAdd y).val) % p) *
            p ^ (a - 1) := by rw [hdiv]
        _ = (((Multiplicative.toAdd x).val + (Multiplicative.toAdd y).val) / p) *
              (p ^ (a - 1) * p) +
            (((Multiplicative.toAdd x).val + (Multiplicative.toAdd y).val) % p) *
              p ^ (a - 1) := by ring
        _ = (((Multiplicative.toAdd x).val + (Multiplicative.toAdd y).val) / p) * p ^ a +
            (Multiplicative.toAdd (x * y)).val * p ^ (a - 1) := by rw [ha_split, hval]
    have hCastEq := congrArg (Nat.cast : ℕ → ZMod (p ^ a)) hEqNat
    rw [add_mul, Nat.cast_add, Nat.cast_add, Nat.cast_mul _ (p ^ a), ZMod.natCast_self,
      mul_zero, zero_add] at hCastEq
    exact hCastEq.symm
  let toSub : Multiplicative (ZMod p) →*
      pTorsionSubgroup p (Multiplicative (ZMod (p ^ a))) :=
    { toFun := fun x => ⟨embFun x, hemb_mem x⟩
      map_one' := Subtype.ext hemb_one
      map_mul' := fun x y => Subtype.ext (hemb_mul x y) }
  have hInj : Function.Injective toSub := by
    rw [injective_iff_map_eq_one]
    intro x hx
    have hx' : embFun x = 1 := congrArg Subtype.val hx
    have h0 : (((Multiplicative.toAdd x).val * p ^ (a - 1) : ℕ) : ZMod (p ^ a)) = 0 :=
      congrArg Multiplicative.toAdd hx'
    have hdvd0 : p ^ a ∣ (Multiplicative.toAdd x).val * p ^ (a - 1) :=
      (ZMod.natCast_eq_zero_iff _ _).mp h0
    have hdvd1 : p * p ^ (a - 1) ∣ (Multiplicative.toAdd x).val * p ^ (a - 1) := by
      rwa [mul_comm p (p ^ (a - 1)), ha_split]
    have hp_dvd : p ∣ (Multiplicative.toAdd x).val :=
      (Nat.mul_dvd_mul_iff_right (pow_pos hp.pos (a - 1))).mp hdvd1
    have hval0 : (Multiplicative.toAdd x).val = 0 :=
      Nat.eq_zero_of_dvd_of_lt hp_dvd (ZMod.val_lt _)
    exact Multiplicative.toAdd.injective (ZMod.val_injective p (hval0.trans ZMod.val_zero.symm))
  have hSurj : Function.Surjective toSub := by
    rintro ⟨y, hy⟩
    rw [mem_pTorsionSubgroup_iff] at hy
    have hy_add : p • Multiplicative.toAdd y = 0 := by
      simpa [toAdd_pow] using congrArg Multiplicative.toAdd hy
    have hy_cast : ((p * (Multiplicative.toAdd y).val : ℕ) : ZMod (p ^ a)) = 0 := by
      rw [Nat.cast_mul, ZMod.natCast_zmod_val, ← nsmul_eq_mul]
      exact hy_add
    have hy_dvd : p ^ a ∣ p * (Multiplicative.toAdd y).val :=
      (ZMod.natCast_eq_zero_iff _ _).mp hy_cast
    have hy_dvd' : p * p ^ (a - 1) ∣ p * (Multiplicative.toAdd y).val := by
      rwa [mul_comm p (p ^ (a - 1)), ha_split]
    have hdvd : p ^ (a - 1) ∣ (Multiplicative.toAdd y).val :=
      (Nat.mul_dvd_mul_iff_left hp.pos).mp hy_dvd'
    rcases hdvd with ⟨c, hc⟩
    have hc_lt : c < p := by
      have hlt : (Multiplicative.toAdd y).val < p ^ a := ZMod.val_lt _
      rw [hc, ← ha_split] at hlt
      exact (Nat.mul_lt_mul_left (pow_pos hp.pos (a - 1))).mp hlt
    refine ⟨Multiplicative.ofAdd (c : ZMod p), ?_⟩
    ext1
    apply Multiplicative.toAdd.injective
    simp only [toSub, embFun, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
    rw [ZMod.val_natCast_of_lt hc_lt, mul_comm c, ← hc, ZMod.natCast_zmod_val]
  exact MulEquiv.ofBijective toSub ⟨hInj, hSurj⟩

/-- For `P := ∏_{i : Fin r} Multiplicative (ZMod (p ^ a_i))` with `p` prime and `a_i > 0`, the
`p`-torsion subgroup `P[p]` is canonically isomorphic to `(Fin r → Multiplicative (ZMod p))`. -/
noncomputable def piZModPowPTorsionEquiv {p r : ℕ} {a : Fin r → ℕ}
    (hp : p.Prime) (ha : ∀ i, 0 < a i) :
    (Fin r → Multiplicative (ZMod p)) ≃*
      pTorsionSubgroup p (∀ i : Fin r, Multiplicative (ZMod (p ^ a i))) where
  toFun f := ⟨fun i => (zmodPowPTorsionEquiv hp (ha i) (f i) : Multiplicative (ZMod (p ^ a i))), by
    rw [mem_pTorsionSubgroup_iff]
    ext i
    exact (zmodPowPTorsionEquiv hp (ha i) (f i)).2⟩
  invFun g i := (zmodPowPTorsionEquiv hp (ha i)).symm
    ⟨g.1 i, by
      rw [mem_pTorsionSubgroup_iff]
      exact congrFun g.2 i⟩
  left_inv f := by
    ext i
    exact (zmodPowPTorsionEquiv hp (ha i)).symm_apply_apply (f i)
  right_inv g := by
    ext i
    exact congrArg Subtype.val ((zmodPowPTorsionEquiv hp (ha i)).apply_symm_apply _)
  map_mul' f₁ f₂ := by
    ext i
    exact congrArg Subtype.val (map_mul (zmodPowPTorsionEquiv hp (ha i)) (f₁ i) (f₂ i))

theorem piZModPowPTorsionEquiv_mulSingle_one {p r : ℕ} {a : Fin r → ℕ}
    (hp : p.Prime) (ha : ∀ i, 0 < a i) (i : Fin r) :
    (piZModPowPTorsionEquiv hp ha
      (Pi.mulSingle i (Multiplicative.ofAdd (1 : ZMod p)))).1 =
      (Pi.mulSingle i (Multiplicative.ofAdd (1 : ZMod (p ^ a i)))) ^ (p ^ (a i - 1)) := by
  let : NeZero p := ⟨hp.ne_zero⟩
  let : ∀ j : Fin r, NeZero (p ^ a j) := fun j => ⟨pow_ne_zero (a j) hp.ne_zero⟩
  let u : Fin r → Multiplicative (ZMod p) :=
    Pi.mulSingle i (Multiplicative.ofAdd (1 : ZMod p))
  let v : ∀ j : Fin r, Multiplicative (ZMod (p ^ a j)) :=
    Pi.mulSingle i (Multiplicative.ofAdd (1 : ZMod (p ^ a i)))
  ext j
  change (zmodPowPTorsionEquiv hp (ha j) (u j)).1 = (v ^ (p ^ (a i - 1))) j
  by_cases hji : j = i
  · subst hji
    simp only [u, v, Pi.mulSingle_eq_same, Pi.pow_apply]
    apply Multiplicative.toAdd.injective
    rw [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, mul_one]
    change (((1 : ZMod p).val * p ^ (a j - 1) : ℕ) : ZMod (p ^ a j)) = (p ^ (a j - 1) : ZMod _)
    rw [ZMod.val_one'' hp.ne_one, one_mul, Nat.cast_pow]
  · have huj : u j = 1 := Pi.mulSingle_eq_of_ne hji _
    have hvj : v j = 1 := Pi.mulSingle_eq_of_ne hji _
    rw [huj, map_one, Subgroup.coe_one, Pi.pow_apply, hvj, one_pow]

/-- A group isomorphism `G ≃* H` between abelian groups induces `G[p] ≃* H[p]`. -/
def pTorsionCongr (p : ℕ) {G H : Type*} [CommGroup G] [CommGroup H] (e : G ≃* H) :
    pTorsionSubgroup p G ≃* pTorsionSubgroup p H where
  toFun x := ⟨e x.1, by
    have hx : x.1 ^ p = 1 := x.2
    rw [mem_pTorsionSubgroup_iff, ← map_pow, hx, map_one]⟩
  invFun y := ⟨e.symm y.1, by
    have hy : y.1 ^ p = 1 := y.2
    rw [mem_pTorsionSubgroup_iff, ← map_pow, hy, map_one]⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)
  map_mul' x y := Subtype.ext (map_mul e x.1 y.1)

/-- The `p`-torsion subgroup of `pPrimaryComponent p G` is isomorphic to `pTorsionSubgroup p G`. -/
def pTorsionPPrimaryEquiv (p : ℕ) (G : Type*) [CommGroup G] :
    pTorsionSubgroup p (pPrimaryComponent p G) ≃* pTorsionSubgroup p G where
  toFun x := ⟨x.1.1, by
    have hx := x.2
    rw [mem_pTorsionSubgroup_iff] at hx ⊢
    exact congrArg Subtype.val hx⟩
  invFun y := ⟨⟨y.1, pTorsionSubgroup_le_pPrimaryComponent p G y.2⟩, by
    rw [mem_pTorsionSubgroup_iff]
    exact Subtype.ext y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

theorem pRank_congr (p : ℕ) {G H : Type*} [CommGroup G] [CommGroup H]
    (e : G ≃* H) : pRank p G = pRank p H := by
  simp only [pRank, Nat.card_congr (pTorsionCongr p e).toEquiv]

theorem pRank_pPrimaryComponent (p : ℕ) (G : Type*) [CommGroup G] :
    pRank p (pPrimaryComponent p G) = pRank p G := by
  simp only [pRank, Nat.card_congr (pTorsionPPrimaryEquiv p G).toEquiv]

/-- The `p`-rank of `∏_{i : Fin r} Multiplicative (ZMod (p ^ a_i))` with `a_i > 0` equals `r`. -/
theorem pRank_pi_zmod_pow {p r : ℕ} {a : Fin r → ℕ} (hp : p.Prime) (ha : ∀ i, 0 < a i) :
    pRank p (∀ i : Fin r, Multiplicative (ZMod (p ^ a i))) = r := by
  let : NeZero p := ⟨hp.ne_zero⟩
  let eqv := piZModPowPTorsionEquiv hp ha
  have hcard : Nat.card (pTorsionSubgroup p (∀ i : Fin r, Multiplicative (ZMod (p ^ a i)))) =
      p ^ r := by
    rw [← Nat.card_congr eqv.toEquiv, Nat.card_eq_fintype_card, Fintype.card_pi,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fintype.card_multiplicative,
      ZMod.card]
  unfold pRank
  rw [hcard, hp.factorization_pow, Finsupp.single_eq_same]

/-- If `G` has `p`-primary type `(a_1, ..., a_r)`, then `pRank p G = r`. -/
theorem HasPPrimaryType.pRank_eq {p r : ℕ} {G : Type u} [CommGroup G]
    {a : Fin r → ℕ} (h : HasPPrimaryType p G a) : pRank p G = r := by
  rcases h with ⟨hp, ha, ⟨e⟩⟩
  rw [← pRank_pPrimaryComponent p G, pRank_congr p e, pRank_pi_zmod_pow hp ha]

/-- A finite abelian `p`-group `P` is cyclic if and only if `pRank p P ≤ 1`. -/
theorem isCyclic_iff_pRank_le_one_of_isPGroup {p : ℕ} (hp : p.Prime)
    (P : Type u) [CommGroup P] [Finite P] (hP : IsPGroup p P) :
    IsCyclic P ↔ pRank p P ≤ 1 := by
  obtain ⟨r, a, ha, ⟨e⟩⟩ := exists_mulEquiv_pi_zmod_pow_of_isPGroup hp P hP
  rw [pRank_congr p e, pRank_pi_zmod_pow hp ha]
  constructor
  · intro hCyc
    have hPiCyc : IsCyclic (∀ i : Fin r, Multiplicative (ZMod (p ^ a i))) :=
      isCyclic_of_surjective e e.surjective
    have hTorsCyc : IsCyclic (pTorsionSubgroup p (∀ i : Fin r, Multiplicative (ZMod (p ^ a i)))) :=
      Subgroup.isCyclic _
    let eqv := piZModPowPTorsionEquiv hp ha
    have hElemCyc : IsCyclic (Fin r → Multiplicative (ZMod p)) :=
      isCyclic_of_surjective eqv.symm eqv.symm.surjective
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fin r → Multiplicative (ZMod p))
    have hg_pow : g ^ p = 1 := by
      ext i
      apply Multiplicative.toAdd.injective
      let : NeZero p := ⟨hp.ne_zero⟩
      simp [toAdd_pow]
    have hord_dvd : orderOf g ∣ p := orderOf_dvd_iff_pow_eq_one.mpr hg_pow
    have hord_le : orderOf g ≤ p := Nat.le_of_dvd hp.pos hord_dvd
    have htop : Subgroup.zpowers g = ⊤ := eq_top_iff.mpr fun x _ => hg x
    have hcard_le : Nat.card (Fin r → Multiplicative (ZMod p)) ≤ p := by
      rw [← Subgroup.card_top, ← htop, Nat.card_zpowers]
      exact hord_le
    let : NeZero p := ⟨hp.ne_zero⟩
    have hcard_eq : Nat.card (Fin r → Multiplicative (ZMod p)) = p ^ r := by
      rw [Nat.card_eq_fintype_card, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, Fintype.card_multiplicative, ZMod.card]
    rw [hcard_eq] at hcard_le
    by_contra hr_gt1
    have hr2 : 2 ≤ r := by omega
    have hp_lt : p ^ 1 < p ^ r := Nat.pow_lt_pow_right hp.one_lt (by omega)
    rw [pow_one] at hp_lt
    omega
  · intro hr_le
    interval_cases r
    · have : Subsingleton (∀ i : Fin 0, Multiplicative (ZMod (p ^ a i))) := inferInstance
      have : Subsingleton P := e.toEquiv.subsingleton
      infer_instance
    · let : NeZero (p ^ a 0) := ⟨pow_ne_zero _ hp.ne_zero⟩
      let e1 : Multiplicative (ZMod (p ^ a 0)) ≃*
          ∀ i : Fin 1, Multiplicative (ZMod (p ^ a i)) :=
        { toFun := fun x i => Fin.cases x (fun j => Fin.elim0 j) i
          invFun := fun f => f 0
          left_inv := fun _ => rfl
          right_inv := fun f => by
            ext i
            rcases i with ⟨i, hi⟩
            have hi0 : i = 0 := by omega
            subst hi0
            rfl
          map_mul' := fun x y => by
            ext i
            rcases i with ⟨i, hi⟩
            have hi0 : i = 0 := by omega
            subst hi0
            rfl }
      have : IsCyclic (Multiplicative (ZMod (p ^ a 0))) := inferInstance
      exact isCyclic_of_surjective (e1.trans e.symm) (e1.trans e.symm).surjective

/-- For a prime `p`, `G` has a non-cyclic `p`-primary component if and only if `1 < pRank p G`. -/
theorem hasNonCyclicPPrimary_iff_one_lt_pRank {p : ℕ} (hp : p.Prime)
    (G : Type u) [CommGroup G] [Finite G] :
    HasNonCyclicPPrimary p G ↔ 1 < pRank p G := by
  rw [HasNonCyclicPPrimary, and_iff_right hp,
    isCyclic_iff_pRank_le_one_of_isPGroup hp (pPrimaryComponent p G)
      (isPGroup_pPrimaryComponent p G),
    pRank_pPrimaryComponent, not_le]

end PPrimaryStructure

section LemmaFive

private theorem exists_klein_p_subgroup_of_one_lt_pRank {p : ℕ} (hp : p.Prime)
    {A : Type u} [CommGroup A] [Finite A] (hr : 1 < pRank p A) :
    ∃ φ : Multiplicative (ZMod p) × Multiplicative (ZMod p) →* A,
      Function.Injective φ := by
  obtain ⟨r, a, ha, ⟨eP⟩⟩ :=
    exists_mulEquiv_pi_zmod_pow_of_isPGroup hp (pPrimaryComponent p A)
      (isPGroup_pPrimaryComponent p A)
  have hr_eq : r = pRank p A := by
    rw [← pRank_pPrimaryComponent p A, pRank_congr p eP, pRank_pi_zmod_pow hp ha]
  have hr_gt1 : 1 < r := hr_eq ▸ hr
  let i₀ : Fin r := ⟨0, by omega⟩
  let i₁ : Fin r := ⟨1, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := Fin.ne_of_val_ne (by simp [i₀, i₁])
  let embPi : Multiplicative (ZMod p) × Multiplicative (ZMod p) →*
      (Fin r → Multiplicative (ZMod p)) :=
    { toFun := fun q i => if i = i₀ then q.1 else if i = i₁ then q.2 else 1
      map_one' := by ext i; split_ifs <;> rfl
      map_mul' := fun q₁ q₂ => by
        ext i
        by_cases h0 : i = i₀
        · simp [h0]
        · by_cases h1 : i = i₁ <;> simp [h0, h1, hi₀₁.symm] }
  have hEmbInj : Function.Injective embPi := by
    intro q₁ q₂ hEq
    have h0 := congrFun hEq i₀
    have h1 := congrFun hEq i₁
    simp only [embPi, MonoidHom.coe_mk, OneHom.coe_mk, ↓reduceIte, hi₀₁.symm] at h0 h1
    exact Prod.ext h0 h1
  let eqvTors := piZModPowPTorsionEquiv hp ha
  let φ : Multiplicative (ZMod p) × Multiplicative (ZMod p) →* A :=
    (pPrimaryComponent p A).subtype.comp
      (eP.symm.toMonoidHom.comp
        ((pTorsionSubgroup p _).subtype.comp (eqvTors.toMonoidHom.comp embPi)))
  refine ⟨φ, ?_⟩
  exact Subtype.val_injective.comp
    (eP.symm.injective.comp (Subtype.val_injective.comp (eqvTors.injective.comp hEmbInj)))

/-- **Lemma 5 (`main.tex:125-127`, scalar annihilation form)**: If `G` is a finite abelian group
with non-cyclic `p`-primary component and `k` is an algebraically closed field of characteristic
`0`, then `p • x = 0` for every `x ∈ Q_k(G)`. -/
theorem nsmul_prime_nonInducedRepRing_eq_zero (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    {p : ℕ} {G : Type u} [CommGroup G] [Finite G] (hG : HasNonCyclicPPrimary p G)
    (x : nonInducedRepRing k G) : p • x = 0 := by
  have hp : p.Prime := hG.1
  have : Fact p.Prime := ⟨hp⟩
  let : NeZero p := ⟨hp.ne_zero⟩
  have hCardNe : (Nat.card G : k) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp Nat.card_pos)
  let : Invertible (Nat.card G : k) := invertibleOfNonzero hCardNe
  have := hasEnoughRootsOfUnity_exponent k (G := G)
  obtain ⟨eAG⟩ := CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity G k
  have hrA : 1 < pRank p (G →* kˣ) := by
    rw [pRank_congr p eAG]
    exact (hasNonCyclicPPrimary_iff_one_lt_pRank hp G).mp hG
  obtain ⟨φ, hφInj⟩ := exists_klein_p_subgroup_of_one_lt_pRank hp hrA
  let Jchar : Ideal (MonoidAlgebra ℤ (G →* kˣ)) :=
    Ideal.comap (abelianRepRingEquivMonoidAlgebra k).toRingHom (fullInducedIdeal k G)
  have hJchar : Jchar = Ideal.span { z : MonoidAlgebra ℤ (G →* kˣ) |
      ∃ B : Subgroup (G →* kˣ), B ≠ ⊥ ∧ z = subgroupSum (k := k) B } :=
    comap_fullInducedIdeal_eq_span_subgroupSum k (G := G)
  let Y : Subgroup (G →* kˣ) := φ.range
  let L_inf : Subgroup (G →* kˣ) :=
    Subgroup.zpowers (φ (1, Multiplicative.ofAdd (1 : ZMod p)))
  let L_slope (c : ZMod p) : Subgroup (G →* kˣ) :=
    Subgroup.zpowers (φ (Multiplicative.ofAdd (1 : ZMod p), Multiplicative.ofAdd c))
  have hOrderElem : ∀ u : Multiplicative (ZMod p) × Multiplicative (ZMod p),
      u ≠ 1 → Function.Bijective (fun j : ZMod p =>
        (⟨(φ u) ^ j.val, Subgroup.pow_mem _ (Subgroup.mem_zpowers (φ u)) j.val⟩ :
          Subgroup.zpowers (φ u))) := by
    intro u hu
    have hu_pow_p : (φ u) ^ p = 1 := by
      rw [← map_pow]
      have hup : u ^ p = 1 := by
        ext <;> apply Multiplicative.toAdd.injective <;> simp [toAdd_pow]
      rw [hup, map_one]
    have hφu_ne1 : φ u ≠ 1 := fun h1 => hu (hφInj (h1.trans (map_one φ).symm))
    refine ⟨fun j₁ j₂ hj => ?_, fun b => ?_⟩
    · have hEq : (φ u) ^ j₁.val = (φ u) ^ j₂.val := congrArg Subtype.val hj
      have hAux : ∀ {m₁ m₂ : ℕ}, m₁ < p → m₂ ≤ m₁ → (φ u) ^ m₁ = (φ u) ^ m₂ → m₁ = m₂ := by
        intro m₁ m₂ hm₁ hm₂ hmEq
        have hSub : (φ u) ^ (m₁ - m₂) = 1 := by
          apply mul_right_cancel (b := (φ u) ^ m₂)
          rw [← pow_add, Nat.sub_add_cancel hm₂, one_mul, hmEq]
        have hord_dvd_p : orderOf (φ u) ∣ p := orderOf_dvd_iff_pow_eq_one.mpr hu_pow_p
        have hord_ne1 : orderOf (φ u) ≠ 1 := fun h1 => hφu_ne1 (orderOf_eq_one_iff.mp h1)
        have hord_eq_p : orderOf (φ u) = p :=
          ((hp.dvd_iff_eq hord_ne1).mp hord_dvd_p).symm
        have hp_dvd : p ∣ m₁ - m₂ := by
          rw [← hord_eq_p]
          exact orderOf_dvd_iff_pow_eq_one.mpr hSub
        have hlt : m₁ - m₂ < p := Nat.lt_of_le_of_lt (Nat.sub_le _ _) hm₁
        have hsub0 : m₁ - m₂ = 0 := Nat.eq_zero_of_dvd_of_lt hp_dvd hlt
        exact Nat.le_antisymm (Nat.le_of_sub_eq_zero hsub0) hm₂
      rcases le_total j₂.val j₁.val with hle | hle
      · exact ZMod.val_injective p (hAux j₁.val_lt hle hEq)
      · exact ZMod.val_injective p (hAux j₂.val_lt hle hEq.symm).symm
    · obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp b.2
      let j : ZMod p := (z : ZMod p)
      refine ⟨j, ?_⟩
      ext1
      change (φ u) ^ j.val = (b : G →* kˣ)
      rw [← hz]
      have hSubCast : ((z - (j.val : ℤ) : ℤ) : ZMod p) = 0 := by
        rw [Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val, sub_self]
      obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hSubCast
      have hz_eq : z = (j.val : ℤ) + (p : ℤ) * q := by linarith
      rw [hz_eq, zpow_add, zpow_mul, zpow_natCast (φ u) j.val, zpow_natCast (φ u) p,
        hu_pow_p, one_zpow, mul_one]
  have hNe_inf : ((1 : Multiplicative (ZMod p)), Multiplicative.ofAdd (1 : ZMod p)) ≠ 1 := by
    intro h
    have h2 : (1 : ZMod p) = 0 := congrArg (fun q => Multiplicative.toAdd q.2) h
    exact one_ne_zero h2
  have hNe_slope : ∀ c : ZMod p,
      (Multiplicative.ofAdd (1 : ZMod p), Multiplicative.ofAdd c) ≠ 1 := by
    intro c h
    have h1 : (1 : ZMod p) = 0 := congrArg (fun q => Multiplicative.toAdd q.1) h
    exact one_ne_zero h1
  have hLineSumEq :
      subgroupSum (k := k) L_inf + ∑ c : ZMod p, subgroupSum (k := k) (L_slope c) =
        (p : ℤ) • (1 : MonoidAlgebra ℤ (G →* kˣ)) + subgroupSum (k := k) Y := by
    have hSubSumLine : ∀ u : Multiplicative (ZMod p) × Multiplicative (ZMod p), u ≠ 1 →
        subgroupSum (k := k) (Subgroup.zpowers (φ u)) =
          ∑ j : ZMod p, MonoidAlgebra.single ((φ u) ^ j.val) 1 := by
      intro u hu
      let : Fintype (Subgroup.zpowers (φ u)) := Fintype.ofFinite _
      rw [subgroupSum_eq_sum]
      symm
      exact Fintype.sum_bijective _ (hOrderElem u hu) _ _ fun _ => rfl
    have hSubSumY : subgroupSum (k := k) Y =
        ∑ q : ZMod p × ZMod p,
          MonoidAlgebra.single (φ (Multiplicative.ofAdd q.1, Multiplicative.ofAdd q.2)) 1 := by
      let : Fintype Y := Fintype.ofFinite Y
      rw [subgroupSum_eq_sum]
      let eqvY : (ZMod p × ZMod p) ≃ Y :=
        (Equiv.prodCongr Multiplicative.ofAdd Multiplicative.ofAdd).trans
          (Equiv.ofBijective (fun u => (⟨φ u, ⟨u, rfl⟩⟩ : Y))
            ⟨fun u₁ u₂ h => hφInj (congrArg Subtype.val h),
              fun ⟨_, u, rfl⟩ => ⟨u, rfl⟩⟩)
      symm
      exact Fintype.sum_equiv eqvY _ _ fun _ => rfl
    rw [hSubSumLine _ hNe_inf, Finset.sum_congr rfl fun c _ => hSubSumLine _ (hNe_slope c),
      hSubSumY]
    have hPowPair : ∀ (a b j : ZMod p),
        (φ (Multiplicative.ofAdd a, Multiplicative.ofAdd b)) ^ j.val =
          φ (Multiplicative.ofAdd (j * a), Multiplicative.ofAdd (j * b)) := by
      intro a b j
      rw [← map_pow]
      congr 1
      ext <;>
      · simp only [Prod.pow_fst, Prod.pow_snd, ← ofAdd_nsmul, nsmul_eq_mul, ZMod.natCast_zmod_val]
    have hInfTerm : (∑ j : ZMod p,
        MonoidAlgebra.single ((φ (1, Multiplicative.ofAdd (1 : ZMod p))) ^ j.val) (1 : ℤ)) =
        MonoidAlgebra.single 1 1 +
          ∑ j ∈ Finset.univ.erase (0 : ZMod p),
            MonoidAlgebra.single (φ (Multiplicative.ofAdd 0, Multiplicative.ofAdd j)) 1 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))]
      congr 1
      · simp
      · refine Finset.sum_congr rfl fun j _ => ?_
        have h1 : (1 : Multiplicative (ZMod p)) = Multiplicative.ofAdd 0 := rfl
        rw [h1, hPowPair 0 1 j, mul_zero, mul_one]
    have hSlopeTerm : (∑ c : ZMod p, ∑ j : ZMod p,
        MonoidAlgebra.single
          ((φ (Multiplicative.ofAdd (1 : ZMod p), Multiplicative.ofAdd c)) ^ j.val) (1 : ℤ)) =
        (p : ℤ) • MonoidAlgebra.single 1 1 +
          ∑ j ∈ Finset.univ.erase (0 : ZMod p), ∑ b : ZMod p,
            MonoidAlgebra.single (φ (Multiplicative.ofAdd j, Multiplicative.ofAdd b)) 1 := by
      rw [Finset.sum_comm]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))]
      congr 1
      · simp [ZMod.card]
      · refine Finset.sum_congr rfl fun j hj => ?_
        have hj0 : j ≠ 0 := Finset.ne_of_mem_erase hj
        refine Fintype.sum_equiv (Equiv.mulLeft₀ j hj0) _ _ fun c => ?_
        rw [hPowPair 1 c j, mul_one]
        rfl
    have hYSplit : (∑ q : ZMod p × ZMod p,
        MonoidAlgebra.single (φ (Multiplicative.ofAdd q.1, Multiplicative.ofAdd q.2)) (1 : ℤ)) =
        (MonoidAlgebra.single 1 1 +
          ∑ b ∈ Finset.univ.erase (0 : ZMod p),
            MonoidAlgebra.single (φ (Multiplicative.ofAdd 0, Multiplicative.ofAdd b)) 1) +
          ∑ j ∈ Finset.univ.erase (0 : ZMod p), ∑ b : ZMod p,
            MonoidAlgebra.single (φ (Multiplicative.ofAdd j, Multiplicative.ofAdd b)) 1 := by
      rw [Fintype.sum_prod_type, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))]
      congr 1
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))]
      congr 1
      have h00 : (Multiplicative.ofAdd (0 : ZMod p), Multiplicative.ofAdd (0 : ZMod p)) = 1 := rfl
      rw [h00, map_one]
    rw [hInfTerm, hSlopeTerm, hYSplit]
    have hOne : (1 : MonoidAlgebra ℤ (G →* kˣ)) = MonoidAlgebra.single 1 1 := rfl
    rw [hOne]
    abel
  have hSubMem : ∀ {B : Subgroup (G →* kˣ)}, B ≠ ⊥ → subgroupSum (k := k) B ∈ Jchar := by
    intro B hB
    rw [hJchar]
    exact Ideal.subset_span ⟨B, hB, rfl⟩
  have hLinfNe : L_inf ≠ ⊥ := by
    intro hBot
    have hm : φ (1, Multiplicative.ofAdd (1 : ZMod p)) ∈ L_inf := Subgroup.mem_zpowers _
    rw [hBot, Subgroup.mem_bot] at hm
    exact hNe_inf (hφInj (hm.trans (map_one φ).symm))
  have hSlopeNe : ∀ c : ZMod p, L_slope c ≠ ⊥ := by
    intro c hBot
    have hm : φ (Multiplicative.ofAdd (1 : ZMod p), Multiplicative.ofAdd c) ∈ L_slope c :=
      Subgroup.mem_zpowers _
    rw [hBot, Subgroup.mem_bot] at hm
    exact hNe_slope c (hφInj (hm.trans (map_one φ).symm))
  have hYNe : Y ≠ ⊥ := by
    intro hBot
    have hm : φ (1, Multiplicative.ofAdd (1 : ZMod p)) ∈ Y := ⟨_, rfl⟩
    rw [hBot, Subgroup.mem_bot] at hm
    exact hNe_inf (hφInj (hm.trans (map_one φ).symm))
  have hLhsMem : subgroupSum (k := k) L_inf +
      ∑ c : ZMod p, subgroupSum (k := k) (L_slope c) ∈ Jchar :=
    Jchar.add_mem (hSubMem hLinfNe) (Jchar.sum_mem fun c _ => hSubMem (hSlopeNe c))
  rw [hLineSumEq] at hLhsMem
  have hpOneMem : (p : ℤ) • (1 : MonoidAlgebra ℤ (G →* kˣ)) ∈ Jchar := by
    have hsub := Jchar.sub_mem hLhsMem (hSubMem hYNe)
    simpa using hsub
  have hpMemFull : (p : TauCeti.repRing k G) ∈ fullInducedIdeal k G := by
    have hMap : (abelianRepRingEquivMonoidAlgebra k).toRingHom
        ((p : ℤ) • (1 : MonoidAlgebra ℤ (G →* kˣ))) = (p : TauCeti.repRing k G) := by
      rw [zsmul_one, map_intCast, Int.cast_natCast]
    rw [← hMap]
    exact hpOneMem
  obtain ⟨r, rfl⟩ := nonInducedMk_surjective k x
  rw [nsmul_eq_mul, ← map_natCast (nonInducedMk k G) p, ← map_mul]
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  exact Ideal.mul_mem_right r _ hpMemFull

/-- **Lemma 5 (`main.tex:125-127`, cast form)**: If `G` is a finite abelian group with non-cyclic
`p`-primary component and `k` is an algebraically closed field of characteristic `0`, then
`(p : Q_k(G)) = 0`. -/
theorem natCast_prime_nonInducedRepRing_eq_zero (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    {p : ℕ} {G : Type u} [CommGroup G] [Finite G] (hG : HasNonCyclicPPrimary p G) :
    (p : nonInducedRepRing k G) = 0 := by
  simpa using nsmul_prime_nonInducedRepRing_eq_zero k hG 1

/-- Any commutative ring `R` in which `(p : R) = 0` (`p ≠ 0`) carries a canonical `ZMod p`-algebra
structure. -/
@[reducible]
def zmodAlgebraOfNatCastEqZero {p : ℕ} [NeZero p] {R : Type*} [CommRing R] (hp0 : (p : R) = 0) :
    Algebra (ZMod p) R :=
  RingHom.toAlgebra
    { toFun := fun c => (c.val : R)
      map_one' := by
        rcases eq_or_ne p 1 with rfl | hp1
        · have h10 : (1 : R) = 0 := by simpa using hp0
          have h0 : (1 : ZMod 1).val = 0 := Nat.lt_one_iff.mp (ZMod.val_lt _)
          rw [h0, Nat.cast_zero, h10]
        · rw [ZMod.val_one'' hp1, Nat.cast_one]
      map_mul' := fun a b => by
        have hdiv := Nat.div_add_mod (a.val * b.val) p
        rw [ZMod.val_mul]
        have hCast := congrArg (Nat.cast : ℕ → R) hdiv
        push_cast [hp0] at hCast
        rw [zero_mul, zero_add] at hCast
        exact hCast
      map_zero' := by simp
      map_add' := fun a b => by
        have hdiv := Nat.div_add_mod (a.val + b.val) p
        rw [ZMod.val_add]
        have hCast := congrArg (Nat.cast : ℕ → R) hdiv
        push_cast [hp0] at hCast
        rw [zero_mul, zero_add] at hCast
        exact hCast }

/-- **Lemma 5 (`main.tex:125-127`, `𝔽_p`-algebra structure)**: If `G` is a finite abelian group
with non-cyclic `p`-primary component over an algebraically closed field `k` of characteristic `0`,
`Q_k(G)` is canonically a `ZMod p`-algebra. -/
@[reducible]
noncomputable def zmodAlgebraOfNonCyclicPPrimary (k : Type u) [Field k] [IsAlgClosed k]
    [CharZero k] {p : ℕ} {G : Type u} [CommGroup G] [Finite G] (hG : HasNonCyclicPPrimary p G) :
    Algebra (ZMod p) (nonInducedRepRing k G) :=
  let : NeZero p := ⟨hG.1.ne_zero⟩
  zmodAlgebraOfNatCastEqZero (natCast_prime_nonInducedRepRing_eq_zero k hG)

/-- **Immediate Corollary of Lemma 5 (`main.tex:164`)**: If a finite abelian group `G` has
non-cyclic `p`-primary and `q`-primary components for two distinct primes `p ≠ q`, then
`Q_k(G) = 0`. -/
theorem nonInducedRepRing_subsingleton_of_two_nonCyclicPPrimary (k : Type u) [Field k]
    [IsAlgClosed k] [CharZero k] {p q : ℕ} {G : Type u} [CommGroup G] [Finite G]
    (hpq : p ≠ q) (hp : HasNonCyclicPPrimary p G) (hq : HasNonCyclicPPrimary q G) :
    Subsingleton (nonInducedRepRing k G) := by
  have hp0 : (p : nonInducedRepRing k G) = 0 := natCast_prime_nonInducedRepRing_eq_zero k hp
  have hq0 : (q : nonInducedRepRing k G) = 0 := natCast_prime_nonInducedRepRing_eq_zero k hq
  have hcop : Nat.Coprime p q :=
    (hp.1.coprime_iff_not_dvd).mpr fun hdvd => hpq ((hq.1.dvd_iff_eq hp.1.ne_one).mp hdvd).symm
  have hBez := Nat.gcd_eq_gcd_ab p q
  rw [hcop.gcd_eq_one] at hBez
  have hOneZero : (1 : nonInducedRepRing k G) = 0 := by
    have hCast := congrArg (Int.cast : ℤ → nonInducedRepRing k G) hBez
    push_cast at hCast
    rw [hp0, hq0, zero_mul, zero_mul, add_zero] at hCast
    exact hCast
  exact subsingleton_of_zero_eq_one hOneZero.symm

end LemmaFive

section PropositionSixAndLemmaSeven

/-- Coefficient reduction modulo `p` from `ℤ[M]` to `(ZMod p)[M]`. -/
noncomputable def modPReduction (p : ℕ) (M : Type*) [Monoid M] :
    MonoidAlgebra ℤ M →+* MonoidAlgebra (ZMod p) M :=
  MonoidAlgebra.mapRingHom M (Int.castRingHom (ZMod p))

@[simp]
theorem modPReduction_single (p : ℕ) {M : Type*} [Monoid M] (m : M) (a : ℤ) :
    modPReduction p M (MonoidAlgebra.single m a) = MonoidAlgebra.single m (a : ZMod p) := by
  simp [modPReduction]

theorem modPReduction_surjective (p : ℕ) (M : Type*) [Monoid M] :
    Function.Surjective (modPReduction p M) :=
  MonoidAlgebra.map_surjective (Int.castRingHom (ZMod p)).toAddMonoidHom ZMod.intCast_surjective

theorem ker_modPReduction (p : ℕ) (M : Type*) [CommGroup M] :
    RingHom.ker (modPReduction p M) = Ideal.span {(p : MonoidAlgebra ℤ M)} := by
  refine le_antisymm ?_ ?_
  · intro x hx
    rw [RingHom.mem_ker] at hx
    have hCoeffDiv : ∀ m : M, (p : ℤ) ∣ x.coeff m := by
      intro m
      have hm : (x.coeff m : ZMod p) = 0 := by
        simpa [modPReduction] using congrArg (fun z => z.coeff m) hx
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hm
    let qCoeff : M →₀ ℤ :=
      { support := x.coeff.support
        toFun := fun m => x.coeff m / (p : ℤ)
        mem_support_toFun := fun m => by
          rcases eq_or_ne p 0 with rfl | hp0
          · simp only [Finsupp.mem_support_iff, Nat.cast_zero] at hCoeffDiv ⊢
            exact ⟨fun h => by exfalso; exact h (zero_dvd_iff.mp (hCoeffDiv m)),
              fun h => False.elim (h (Int.ediv_zero _))⟩
          · simp only [Finsupp.mem_support_iff]
            obtain ⟨c, hc⟩ := hCoeffDiv m
            have hpZ : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp0
            rw [hc, Int.mul_ediv_cancel_left c hpZ]
            exact ⟨fun h hc0 => h (by rw [hc0, mul_zero]),
              fun hc0 h => hc0 (mul_eq_zero.mp h |>.resolve_left hpZ)⟩ }
    rw [Ideal.mem_span_singleton]
    refine ⟨MonoidAlgebra.ofCoeff qCoeff, ?_⟩
    apply MonoidAlgebra.ext
    ext m
    rw [← nsmul_eq_mul p (MonoidAlgebra.ofCoeff qCoeff)]
    have hns := DFunLike.congr_fun
      (map_nsmul (MonoidAlgebra.coeffAddEquiv (R := ℤ) (M := M)) p
        (MonoidAlgebra.ofCoeff qCoeff)) m
    change (p • MonoidAlgebra.ofCoeff qCoeff).coeff m = p • qCoeff m at hns
    rw [hns, nsmul_eq_mul]
    change x.coeff m = (p : ℤ) * (x.coeff m / (p : ℤ))
    obtain ⟨c, hc⟩ := hCoeffDiv m
    rcases eq_or_ne p 0 with rfl | hp0
    · simp [zero_dvd_iff.mp ⟨c, hc⟩]
    · rw [hc, Int.mul_ediv_cancel_left c (Nat.cast_ne_zero.mpr hp0)]
  · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, map_natCast,
      ← map_natCast (algebraMap (ZMod p) (MonoidAlgebra (ZMod p) M)) p, ZMod.natCast_self,
      map_zero]

/-- **Proposition 6 (`main.tex:169`)**: The mod-`p` induced ideal `J(G)` in `𝔽_p[Hom(G, kˣ)]`,
defined as the image modulo `p` of the full induced ideal `I(G)`. -/
noncomputable def modPInducedIdeal (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    (p : ℕ) (G : Type u) [CommGroup G] [Finite G] :
    Ideal (MonoidAlgebra (ZMod p) (G →* kˣ)) :=
  let : Invertible (Nat.card G : k) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp Nat.card_pos))
  Ideal.map (modPReduction p (G →* kˣ))
    (Ideal.comap (abelianRepRingEquivMonoidAlgebra k).toRingHom (fullInducedIdeal k G))

theorem modPInducedIdeal_def (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    (p : ℕ) (G : Type u) [CommGroup G] [Finite G] [instInv : Invertible (Nat.card G : k)] :
    modPInducedIdeal k p G =
      Ideal.map (modPReduction p (G →* kˣ))
        (Ideal.comap (abelianRepRingEquivMonoidAlgebra k).toRingHom (fullInducedIdeal k G)) := by
  have hInst : invertibleOfNonzero
      (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (Nat.card_pos (α := G)))) = instInv :=
    Subsingleton.elim _ _
  rw [modPInducedIdeal, hInst]

/-- The subgroup-sum `s_C := ∑_{x ∈ C} e_x` in `(ZMod p)[M]` for a finite subgroup `C ≤ M`. -/
noncomputable def modPSubgroupSum (p : ℕ) {M : Type*} [Group M] (C : Subgroup M) [Finite C] :
    MonoidAlgebra (ZMod p) M :=
  let : Fintype C := Fintype.ofFinite C
  ∑ x : C, MonoidAlgebra.single (x : M) 1

theorem modPSubgroupSum_eq_sum (p : ℕ) {M : Type*} [Group M] (C : Subgroup M) [Fintype C] :
    modPSubgroupSum p C = ∑ x : C, MonoidAlgebra.single (x : M) 1 := by
  simp only [modPSubgroupSum]
  congr
  exact Subsingleton.elim _ _

/-- The ideal in `(ZMod p)[M]` generated by the subgroup-sums `s_C` over all subgroups `C ≤ M` of
order `p`. -/
noncomputable def orderPSubgroupSumIdeal (p : ℕ) (M : Type*) [Group M] [Finite M] :
    Ideal (MonoidAlgebra (ZMod p) M) :=
  Ideal.span { z : MonoidAlgebra (ZMod p) M |
    ∃ C : Subgroup M, Nat.card C = p ∧ z = modPSubgroupSum p C }

theorem orderPSubgroupSumIdeal_def (p : ℕ) (M : Type*) [Group M] [Finite M] :
    orderPSubgroupSumIdeal p M =
      Ideal.span { z : MonoidAlgebra (ZMod p) M |
        ∃ C : Subgroup M, Nat.card C = p ∧ z = modPSubgroupSum p C } := by
  rfl

/-- **Proposition 6 (`main.tex:187`)**: For any finite abelian `p`-group `G`, the mod-`p` induced
ideal `J(G) ≤ 𝔽_p[Hom(G, kˣ)]` is generated by the subgroup-sums `s_C` over all subgroups
`C ≤ Hom(G, kˣ)` of order `p`. -/
theorem modPInducedIdeal_eq_orderPSubgroupSumIdeal (k : Type u) [Field k] [IsAlgClosed k]
    [CharZero k] {p : ℕ} (hp : p.Prime) {G : Type u} [CommGroup G] [Finite G]
    (hPG : IsPGroup p G) :
    modPInducedIdeal k p G = orderPSubgroupSumIdeal p (G →* kˣ) := by
  have : Fact p.Prime := ⟨hp⟩
  let : Invertible (Nat.card G : k) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp Nat.card_pos))
  have := hasEnoughRootsOfUnity_exponent k (G := G)
  obtain ⟨eAG⟩ := CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity G k
  have hPA : IsPGroup p (G →* kˣ) := hPG.of_surjective eAG.symm.toMonoidHom eAG.symm.surjective
  rw [modPInducedIdeal, comap_fullInducedIdeal_eq_span_subgroupSum, Ideal.map_span]
  refine le_antisymm ?_ ?_
  · rw [Ideal.span_le]
    rintro _ ⟨_, ⟨B, hB, rfl⟩, rfl⟩
    have hPB : IsPGroup p B := hPA.to_subgroup B
    obtain ⟨m, hm⟩ := IsPGroup.iff_card.mp hPB
    have hm_pos : 0 < m := by
      by_contra hm0
      have hm0' : m = 0 := Nat.eq_zero_of_not_pos hm0
      rw [hm0', pow_zero] at hm
      have hSub : Subsingleton B := Finite.card_le_one_iff_subsingleton.mp (by omega)
      apply hB
      ext χ
      simp only [Subgroup.mem_bot]
      exact ⟨fun hχ => congrArg Subtype.val (@Subsingleton.elim B hSub ⟨χ, hχ⟩ 1),
        fun hχ => hχ ▸ B.one_mem⟩
    have hp_dvd : p ∣ Nat.card B := by
      rw [hm, ← Nat.sub_add_cancel hm_pos, pow_succ]
      exact dvd_mul_left p _
    let : Fintype B := Fintype.ofFinite B
    have hp_dvd_fintype : p ∣ Fintype.card B := by
      rwa [← Nat.card_eq_fintype_card]
    obtain ⟨c_sub, hc_ord⟩ := exists_prime_orderOf_dvd_card p hp_dvd_fintype
    let c : G →* kˣ := c_sub.1
    have hc_ord' : orderOf c = p := by
      rw [← Subgroup.orderOf_coe c_sub] at hc_ord
      exact hc_ord
    let C_sub : Subgroup B := Subgroup.zpowers c_sub
    let C : Subgroup (G →* kˣ) := C_sub.map B.subtype
    have hCardC : Nat.card C = p := by
      let eC : C_sub ≃* C := Subgroup.equivMapOfInjective C_sub B.subtype Subtype.val_injective
      rw [← Nat.card_congr eC.toEquiv, Nat.card_zpowers, hc_ord]
    let : Fintype (B ⧸ C_sub) := Fintype.ofFinite _
    let : Fintype C_sub := Fintype.ofFinite _
    let : Fintype C := Fintype.ofFinite _
    have hCosetFactor : modPReduction p (G →* kˣ) (subgroupSum (k := k) B) =
        (∑ q : B ⧸ C_sub, MonoidAlgebra.single ((Quotient.out q : B) : G →* kˣ) 1) *
          modPSubgroupSum p C := by
      rw [subgroupSum_eq_sum, map_sum, modPSubgroupSum_eq_sum, Finset.sum_mul]
      simp_rw [Finset.mul_sum, modPReduction_single, Int.cast_one,
        MonoidAlgebra.single_mul_single, one_mul]
      rw [← Finset.sum_product']
      let mulCoset (p_qc : (B ⧸ C_sub) × C) : B :=
        ⟨((Quotient.out p_qc.1 : B) : G →* kˣ) * p_qc.2.1, by
          obtain ⟨u, _, hu_eq⟩ := Subgroup.mem_map.mp p_qc.2.2
          rw [← hu_eq]
          exact B.mul_mem (Quotient.out p_qc.1).2 u.2⟩
      let eCoset : (B ⧸ C_sub) × C ≃ B :=
        { toFun := mulCoset
          invFun := fun b =>
            let q : B ⧸ C_sub := QuotientGroup.mk b
            let u : B := (Quotient.out q)⁻¹ * b
            have hu : u ∈ C_sub := by
              have hmk : (QuotientGroup.mk (Quotient.out q) : B ⧸ C_sub) = QuotientGroup.mk b :=
                QuotientGroup.out_eq' q
              exact QuotientGroup.leftRel_apply.mp (Quotient.exact' hmk)
            (q, ⟨u.1, Subgroup.mem_map.mpr ⟨u, hu, rfl⟩⟩)
          left_inv := fun ⟨q, y⟩ => by
            obtain ⟨u, hu, hu_eq⟩ := Subgroup.mem_map.mp y.2
            have hu_coe : (u : G →* kˣ) = y.1 := hu_eq
            have hq_eq : (QuotientGroup.mk (Quotient.out q * u) : B ⧸ C_sub) = q := by
              rw [QuotientGroup.mk_mul, QuotientGroup.out_eq',
                (QuotientGroup.eq_one_iff u).mpr hu, mul_one]
            have hb_coe : mulCoset (q, y) = Quotient.out q * u := by
              ext1
              simp [mulCoset, hu_coe]
            ext1
            · dsimp only
              rw [hb_coe, hq_eq]
            · ext1
              dsimp only
              rw [hb_coe, hq_eq, inv_mul_cancel_left]
              exact hu_coe
          right_inv := fun b => by
            ext1
            simp [mulCoset] }
      symm
      refine Finset.sum_bij (fun (p_qc : (B ⧸ C_sub) × C) _ => eCoset p_qc)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => eCoset.injective h)
        (fun b _ => ⟨eCoset.symm b, Finset.mem_univ _, eCoset.apply_symm_apply b⟩) ?_
      rintro ⟨q, y⟩ _
      rfl
    rw [hCosetFactor]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨C, hCardC, rfl⟩)
  · rw [orderPSubgroupSumIdeal, Ideal.span_le]
    rintro _ ⟨C, hCardC, rfl⟩
    have hCNe : C ≠ ⊥ := by
      intro hBot
      rw [hBot, Subgroup.card_bot] at hCardC
      exact hp.ne_one hCardC.symm
    let : Fintype C := Fintype.ofFinite C
    have hImg : modPReduction p (G →* kˣ) (subgroupSum (k := k) C) = modPSubgroupSum p C := by
      rw [subgroupSum_eq_sum, modPSubgroupSum_eq_sum, map_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp
    rw [← hImg]
    exact Ideal.subset_span ⟨subgroupSum (k := k) C, ⟨C, hCNe, rfl⟩, rfl⟩

/-- **Proposition 6 (`main.tex:167-170`)**: If `G` is a non-cyclic finite abelian `p`-group and
`k` is an algebraically closed field of characteristic `0`, then `Q_k(G)` is isomorphic as a ring
to `𝔽_p[Hom(G, kˣ)] ⧸ J(G)`. -/
noncomputable def nonInducedRepRing_abelianPGroup_equiv_modP (k : Type u) [Field k]
    [IsAlgClosed k] [CharZero k] {p : ℕ} (hp : p.Prime) {G : Type u} [CommGroup G] [Finite G]
    (hPG : IsPGroup p G) (hNonCyc : ¬ IsCyclic G) :
    nonInducedRepRing k G ≃+*
      MonoidAlgebra (ZMod p) (G →* kˣ) ⧸ modPInducedIdeal k p G := by
  let : NeZero p := ⟨hp.ne_zero⟩
  let : Invertible (Nat.card G : k) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp Nat.card_pos))
  have hNonCycP : HasNonCyclicPPrimary p G := by
    refine ⟨hp, ?_⟩
    rw [pPrimaryComponent_eq_top_of_isPGroup hPG]
    intro hTopCyc
    exact hNonCyc (isCyclic_of_surjective Subgroup.topEquiv Subgroup.topEquiv.surjective)
  let Jchar : Ideal (MonoidAlgebra ℤ (G →* kˣ)) :=
    Ideal.comap (abelianRepRingEquivMonoidAlgebra k).toRingHom (fullInducedIdeal k G)
  have hMapFull : fullInducedIdeal k G =
      Ideal.map (abelianRepRingEquivMonoidAlgebra k).toRingHom Jchar :=
    (Ideal.map_comap_of_surjective (abelianRepRingEquivMonoidAlgebra k).toRingHom
      (abelianRepRingEquivMonoidAlgebra k).surjective _).symm
  let eqv1 : nonInducedRepRing k G ≃+* MonoidAlgebra ℤ (G →* kˣ) ⧸ Jchar :=
    (Ideal.quotientEquiv Jchar (fullInducedIdeal k G)
      (abelianRepRingEquivMonoidAlgebra k) hMapFull).symm
  have hpMemJ : (p : MonoidAlgebra ℤ (G →* kˣ)) ∈ Jchar := by
    rw [Ideal.mem_comap, map_natCast]
    have h0 := natCast_prime_nonInducedRepRing_eq_zero k hNonCycP
    rw [← map_natCast (nonInducedMk k G) p] at h0
    exact Ideal.Quotient.eq_zero_iff_mem.mp h0
  let π := (Ideal.Quotient.mk (modPInducedIdeal k p G)).comp (modPReduction p (G →* kˣ))
  have hπ_surj : Function.Surjective π :=
    Ideal.Quotient.mk_surjective.comp (modPReduction_surjective p (G →* kˣ))
  have hKerπ : RingHom.ker π = Jchar := by
    refine le_antisymm ?_ ?_
    · intro x hx
      rw [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem] at hx
      change modPReduction p (G →* kˣ) x ∈ Ideal.map (modPReduction p (G →* kˣ)) Jchar at hx
      rw [Ideal.mem_map_iff_of_surjective _ (modPReduction_surjective p (G →* kˣ))] at hx
      rcases hx with ⟨y, hy, hyx⟩
      have hdiff : x - y ∈ RingHom.ker (modPReduction p (G →* kˣ)) := by
        rw [RingHom.mem_ker, map_sub, hyx, sub_self]
      rw [ker_modPReduction, Ideal.mem_span_singleton] at hdiff
      rcases hdiff with ⟨q, hq⟩
      have hx_eq : x = y + (p : MonoidAlgebra ℤ (G →* kˣ)) * q := sub_eq_iff_eq_add'.mp hq
      rw [hx_eq]
      exact Jchar.add_mem hy (Jchar.mul_mem_right q hpMemJ)
    · intro x hx
      rw [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_map_of_mem _ hx
  let eqv2 : MonoidAlgebra ℤ (G →* kˣ) ⧸ Jchar ≃+*
      MonoidAlgebra (ZMod p) (G →* kˣ) ⧸ modPInducedIdeal k p G :=
    (Ideal.quotEquivOfEq hKerπ.symm).trans (RingHom.quotientKerEquivOfSurjective hπ_surj)
  exact eqv1.trans eqv2

/-- **Lemma 7 (`main.tex:196-198`)**: For a finite abelian `p`-group `G` over an algebraically
closed field `k` of characteristic `0`, the mod-`p` induced ideal `J(G) ≤ 𝔽_p[Â]` equals the ideal
extended from the order-`p` subgroup-sum ideal `J(B) ≤ 𝔽_p[B]` of the `p`-torsion subgroup
`B := Â[p]`. -/
theorem modPInducedIdeal_eq_map_pTorsion (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    {p : ℕ} (hp : p.Prime) {G : Type u} [CommGroup G] [Finite G] (hPG : IsPGroup p G) :
    modPInducedIdeal k p G =
      Ideal.map
        (MonoidAlgebra.mapDomainRingHom (ZMod p) (pTorsionSubgroup p (G →* kˣ)).subtype)
        (orderPSubgroupSumIdeal p (pTorsionSubgroup p (G →* kˣ))) := by
  rw [modPInducedIdeal_eq_orderPSubgroupSumIdeal k hp hPG, orderPSubgroupSumIdeal,
    orderPSubgroupSumIdeal, Ideal.map_span]
  congr 1
  ext w
  simp only [Set.mem_image]
  let B := pTorsionSubgroup p (G →* kˣ)
  constructor
  · rintro ⟨C, hCardC, rfl⟩
    let : Fintype C := Fintype.ofFinite C
    have hCB : C ≤ B := by
      intro x hx
      rw [mem_pTorsionSubgroup_iff]
      have hxC : (⟨x, hx⟩ : C) ^ p = 1 := by
        rw [← hCardC, Nat.card_eq_fintype_card]
        exact pow_card_eq_one
      exact congrArg Subtype.val hxC
    let C_B : Subgroup B := C.subgroupOf B
    have hMapCB : C_B.map B.subtype = C := Subgroup.map_subgroupOf_eq_of_le hCB
    let eC : C_B ≃* C :=
      (Subgroup.equivMapOfInjective C_B B.subtype Subtype.val_injective).trans
        (MulEquiv.subgroupCongr hMapCB)
    have hCardCB : Nat.card C_B = p := by
      rw [Nat.card_congr eC.toEquiv, hCardC]
    refine ⟨modPSubgroupSum p C_B, ⟨C_B, hCardCB, rfl⟩, ?_⟩
    let : Fintype C_B := Fintype.ofFinite C_B
    rw [modPSubgroupSum_eq_sum, modPSubgroupSum_eq_sum, map_sum]
    refine Fintype.sum_equiv eC.toEquiv _ _ fun x => ?_
    rw [MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single]
    rfl
  · rintro ⟨_, ⟨C_B, hCardCB, rfl⟩, rfl⟩
    let C : Subgroup (G →* kˣ) := C_B.map B.subtype
    let eC : C_B ≃* C := Subgroup.equivMapOfInjective C_B B.subtype Subtype.val_injective
    have hCardC : Nat.card C = p := by
      rw [← Nat.card_congr eC.toEquiv, hCardCB]
    refine ⟨C, hCardC, ?_⟩
    let : Fintype C_B := Fintype.ofFinite C_B
    let : Fintype C := Fintype.ofFinite C
    rw [modPSubgroupSum_eq_sum, modPSubgroupSum_eq_sum, map_sum]
    refine Fintype.sum_equiv eC.toEquiv _ _ fun x => ?_
    rw [MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single]
    rfl

end PropositionSixAndLemmaSeven

end Papers.arxiv_2610_33086
