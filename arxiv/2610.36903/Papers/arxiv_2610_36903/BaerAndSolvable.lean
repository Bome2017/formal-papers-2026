module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander S. Panasenko, "The Kothe Radical
   in Novikov Algebras", arXiv:2610.36903, https://arxiv.org/abs/2610.36903. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.SuccPred.Limit
public import Mathlib.SetTheory.Ordinal.Arithmetic
public import Papers.arxiv_2610_36903.Defs

import Mathlib.SetTheory.Ordinal.Family

/-!
# Baer Chain, Baer Radical, and Weakly Solvable Radical for `arXiv:2610.36903`

Formalization of the weakly solvable radical $\mathcal{WS}$ (Parfenov), the transfinite Baer chain
$\mathcal{B}_\alpha(A)$ and Baer radical $\mathcal{B}(A)$, and the inclusion
$\mathcal{B}(A) \subseteq \mathcal{WS}(A)$ from Section 2 (and Section 5) of Alexander S.
Panasenko's *The Köthe Radical in Novikov Algebras* (`arXiv:2610.36903`), under standard Lean
axioms:

1. **Weakly solvable radical $\mathcal{WS}$** (`isWeaklySolvable_of_quotient_of_ideal`,
   `isWeaklySolvable_bot`, `isWeaklySolvable_sup`, `isWeaklySolvable_weaklySolvableRadical`,
   `eq_bot_of_isWeaklySolvable_quotient_weaklySolvableRadical`,
   `isRadicalSemisimple_quotient_weaklySolvableRadical`, `weaklySolvable_isNovikovRadicalClass`):
   extension closure of local solvability in non-associative algebras and radicality of
   $\mathcal{WS}$ in the variety of left Novikov algebras.
2. **Transfinite Baer chain and Baer radical** (`baerStepOne`, `baerChain`, `baerRadical`,
   `exists_baerChain_eq_succ`, `exists_baerChain_eq_baerRadical`, `isSemiprime_baerRadical`,
   `baerRadical_eq_sInf_isSemiprime`, `IsBaerRadical`): recursive construction of
   $\mathcal{B}_\alpha(A)$, stabilization by Burali–Forti cardinality (`not_injective_of_ordinal`),
   and characterization of $\mathcal{B}(A)$ as the smallest semiprime ideal.
3. **Inclusion $\mathcal{B}(A) \subseteq \mathcal{WS}(A)$** (`isWeaklySolvable_baerChain`,
   `isWeaklySolvable_baerRadical`, `baerRadical_le_weaklySolvableRadical`): every term of the Baer
   chain and the Baer radical $\mathcal{B}(A)$ are weakly solvable.

## Main declarations

- `Papers.arxiv_2610_36903.isWeaklySolvable_of_quotient_of_ideal`,
  `Papers.arxiv_2610_36903.isWeaklySolvable_bot`,
  `Papers.arxiv_2610_36903.isWeaklySolvable_sup`,
  `Papers.arxiv_2610_36903.isWeaklySolvable_weaklySolvableRadical`,
  `Papers.arxiv_2610_36903.eq_bot_of_isWeaklySolvable_quotient_weaklySolvableRadical`,
  `Papers.arxiv_2610_36903.isRadicalSemisimple_quotient_weaklySolvableRadical`,
  `Papers.arxiv_2610_36903.weaklySolvable_isNovikovRadicalClass`.
- `Papers.arxiv_2610_36903.baerStepOne`, `Papers.arxiv_2610_36903.baerChain`,
  `Papers.arxiv_2610_36903.exists_baerChain_eq_succ`,
  `Papers.arxiv_2610_36903.baerRadical`,
  `Papers.arxiv_2610_36903.exists_baerChain_eq_baerRadical`,
  `Papers.arxiv_2610_36903.isSemiprime_quotient_baerRadical`,
  `Papers.arxiv_2610_36903.isSemiprime_baerRadical`,
  `Papers.arxiv_2610_36903.baerRadical_eq_sInf_isSemiprime`,
  `Papers.arxiv_2610_36903.baerRadical_eq_bot_iff_isSemiprime`,
  `Papers.arxiv_2610_36903.IsBaerRadical`.
- `Papers.arxiv_2610_36903.isWeaklySolvable_baerChain`,
  `Papers.arxiv_2610_36903.isWeaklySolvable_baerRadical`,
  `Papers.arxiv_2610_36903.baerRadical_le_weaklySolvableRadical`.

## Source correspondence

- `main__10_.tex` (`arXiv:2610.36903`, Section 2, lines 95–103 &
  112–116; Section 5, line 398).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_36903

open PaperLib PaperLib.NonAssocIdeal

/-! ### 1. Weakly solvable radical $\mathcal{WS}$ -/

section WeaklySolvableRadical

/-- Canonical injective non-unital `R`-algebra homomorphism from the pullback ideal
`J.comap K.subtype` of `↥K` into `↥J`. -/
private def comapSubtypeHom {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
    (K J : NonAssocIdeal R A) : ↥(J.comap K.subtype) →ₙₐ[R] ↥J where
  toFun x := ⟨(x.1 : A), x.2⟩
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_smul' _ _ := rfl

private lemma comapSubtypeHom_injective {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A]
    [Module R A] (K J : NonAssocIdeal R A) : Function.Injective (comapSubtypeHom K J) :=
  fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (fun z : ↥J ↦ (z : A)) h))

/-- Extension closure for weak solvability (Parfenov [P1971]): if `A ⧸ I` and `↥I` are weakly
solvable, then `A` is weakly solvable. -/
theorem isWeaklySolvable_of_quotient_of_ideal {R A : Type*} [CommRing R]
    [NonUnitalNonAssocRing A] [Module R A] {I : NonAssocIdeal R A}
    (hquot : IsWeaklySolvable (A ⧸ I)) (hI : IsWeaklySolvable ↥I) : IsWeaklySolvable A := by
  classical
  rw [isWeaklySolvable_iff] at hquot hI ⊢
  intro F
  let Fbar : Finset (A ⧸ I) := F.image (NonAssocIdeal.Quotient.mk I)
  obtain ⟨a, ha⟩ := hquot Fbar
  rw [isSolvableWrt_iff] at ha
  have hmem : ∀ g : Fin (2 ^ a) → F, solvableEval a (fun i ↦ (g i).1) ∈ I := by
    intro g
    rw [← NonAssocIdeal.Quotient.mk_eq_zero_iff, map_solvableEval]
    exact ha (fun i ↦ NonAssocIdeal.Quotient.mk I (g i).1)
      (fun i ↦ Finset.mem_image_of_mem _ (g i).2)
  let liftElem (g : Fin (2 ^ a) → F) : ↥I := ⟨solvableEval a (fun i ↦ (g i).1), hmem g⟩
  let G : Finset ↥I := Finset.univ.image liftElem
  obtain ⟨b, hb⟩ := hI G
  rw [isSolvableWrt_iff] at hb
  refine ⟨a + b, (isSolvableWrt_iff F (a + b)).mpr fun f hf ↦ ?_⟩
  rw [solvableEval_add a b f]
  let block (j : Fin (2 ^ b)) : Fin (2 ^ a) → F :=
    fun i ↦ ⟨f ⟨j.1 * 2 ^ a + i.1, by
      calc
        j.1 * 2 ^ a + i.1 < j.1 * 2 ^ a + 2 ^ a := Nat.add_lt_add_left i.2 _
        _ = (j.1 + 1) * 2 ^ a := by ring
        _ ≤ 2 ^ b * 2 ^ a := Nat.mul_le_mul_right _ j.2
        _ = 2 ^ (a + b) := by rw [Nat.pow_add, Nat.mul_comm]⟩, hf _⟩
  have hG : ∀ j : Fin (2 ^ b), liftElem (block j) ∈ G :=
    fun j ↦ Finset.mem_image_of_mem liftElem (Finset.mem_univ (block j))
  have hzeroI : solvableEval b (fun j ↦ liftElem (block j)) = 0 := hb _ hG
  have hmap := map_solvableEval I.subtype b (fun j ↦ liftElem (block j))
  rw [hzeroI, map_zero] at hmap
  exact hmap.symm

/-- The zero ideal of any non-unital non-associative `R`-algebra is weakly solvable. -/
theorem isWeaklySolvable_bot {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A]
    [Module R A] : IsWeaklySolvable ↥(⊥ : NonAssocIdeal R A) := by
  rw [isWeaklySolvable_iff]
  intro F
  refine ⟨0, (isSolvableWrt_iff F 0).mpr fun f _ ↦ ?_⟩
  rw [solvableEval_zero]
  exact Subtype.ext (NonAssocIdeal.mem_bot.mp (f _).2)

/-- The sum `I ⊔ J` of two weakly solvable ideals of `A` is weakly solvable. -/
theorem isWeaklySolvable_sup {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
    {I J : NonAssocIdeal R A} (hI : IsWeaklySolvable ↥I) (hJ : IsWeaklySolvable ↥J) :
    IsWeaklySolvable ↥(I ⊔ J) := by
  let K : NonAssocIdeal R ↥(I ⊔ J) := J.comap (I ⊔ J).subtype
  have hK : IsWeaklySolvable ↥K := hJ.of_injective (comapSubtypeHom_injective (I ⊔ J) J)
  have hquotI : IsWeaklySolvable (↥I ⧸ J.comap I.subtype) :=
    hI.map_of_surjective (NonAssocIdeal.Quotient.mk_surjective (J.comap I.subtype))
  have hquot : IsWeaklySolvable (↥(I ⊔ J) ⧸ K) :=
    hquotI.map_of_surjective (f := (quotientInfEquivSupQuotient I J).toNonUnitalAlgHom)
      (quotientInfEquivSupQuotient I J).surjective
  exact isWeaklySolvable_of_quotient_of_ideal hquot hK

/-- The sum `weaklySolvableRadical R A` of all weakly solvable ideals of `A` is weakly solvable. -/
theorem isWeaklySolvable_weaklySolvableRadical (R A : Type*) [CommRing R]
    [NonUnitalNonAssocRing A] [Module R A] :
    IsWeaklySolvable ↥(weaklySolvableRadical R A) := by
  classical
  let W : NonAssocIdeal R A := weaklySolvableRadical R A
  let S : Set (NonAssocIdeal R A) := {I : NonAssocIdeal R A | IsWeaklySolvable ↥I}
  have hbot_mem : (⊥ : NonAssocIdeal R A) ∈ S := isWeaklySolvable_bot (R := R) (A := A)
  have hdir : DirectedOn (· ≤ ·) S := fun I hI J hJ ↦
    ⟨I ⊔ J, isWeaklySolvable_sup hI hJ, le_sup_left, le_sup_right⟩
  have hmem_W : ∀ x : ↥W, ∃ I ∈ S, (x : A) ∈ I := by
    intro x
    have hx : (x : A) ∈ sSup S := by
      rw [← weaklySolvableRadical_def R A]; exact x.2
    exact (NonAssocIdeal.mem_sSup_of_directed ⟨⊥, hbot_mem⟩ hdir).mp hx
  rw [isWeaklySolvable_iff]
  intro F
  have hexists_ideal : ∃ I ∈ S, ∀ x ∈ F, (x : A) ∈ I := by
    induction F using Finset.induction_on with
    | empty => exact ⟨⊥, hbot_mem, fun _ hx ↦ by simp at hx⟩
    | insert x F' _ ih =>
      obtain ⟨I₁, hI₁, hF'⟩ := ih
      obtain ⟨I₂, hI₂, hx₂⟩ := hmem_W x
      refine ⟨I₁ ⊔ I₂, isWeaklySolvable_sup hI₁ hI₂, fun y hy ↦ ?_⟩
      rcases Finset.mem_insert.mp hy with rfl | hy'
      · exact NonAssocIdeal.mem_sup_right hx₂
      · exact NonAssocIdeal.mem_sup_left (hF' y hy')
  obtain ⟨I, hI, hFI⟩ := hexists_ideal
  let FI : Finset ↥I := F.attach.image (fun x ↦ ⟨(x.1 : A), hFI x.1 x.2⟩)
  obtain ⟨t, ht⟩ := (isWeaklySolvable_iff ↥I).mp hI FI
  rw [isSolvableWrt_iff] at ht
  refine ⟨t, (isSolvableWrt_iff F t).mpr fun f hf ↦ ?_⟩
  let fI : Fin (2 ^ t) → ↥I := fun i ↦ ⟨(f i : A), hFI (f i) (hf i)⟩
  have hsol_I : solvableEval t fI = 0 :=
    ht fI fun i ↦ Finset.mem_image.mpr ⟨⟨f i, hf i⟩, Finset.mem_attach _ _, rfl⟩
  let inc : ↥I →ₙₐ[R] ↥W := NonAssocIdeal.inclusion (le_weaklySolvableRadical hI)
  have hm := map_solvableEval inc t fI
  rw [hsol_I, map_zero] at hm
  have harg : (fun i ↦ inc (fI i)) = f := funext fun i ↦ Subtype.ext rfl
  rw [harg] at hm
  exact hm.symm

/-- For any non-unital non-associative `R`-algebra `A`, the quotient
`A ⧸ weaklySolvableRadical R A` contains no nonzero weakly solvable ideals. -/
theorem eq_bot_of_isWeaklySolvable_quotient_weaklySolvableRadical {R A : Type*} [CommRing R]
    [NonUnitalNonAssocRing A] [Module R A]
    {J : NonAssocIdeal R (A ⧸ weaklySolvableRadical R A)} (hJ : IsWeaklySolvable ↥J) :
    J = ⊥ := by
  let W : NonAssocIdeal R A := weaklySolvableRadical R A
  let L : NonAssocIdeal R A := J.comap (NonAssocIdeal.Quotient.mk W)
  have hLW_map : L.map (NonAssocIdeal.Quotient.mk W) = J :=
    NonAssocIdeal.map_comap_of_surjective
      (NonAssocIdeal.Quotient.mk W) (NonAssocIdeal.Quotient.mk_surjective W) J
  have hK : IsWeaklySolvable ↥(W.comap L.subtype) :=
    (isWeaklySolvable_weaklySolvableRadical R A).of_injective (comapSubtypeHom_injective L W)
  let φ : ↥L ⧸ W.comap L.subtype →ₙₐ[R] ↥J :=
    (NonAssocIdeal.inclusion hLW_map.le).comp (quotientComapEquivMap L W).toNonUnitalAlgHom
  have hφ_inj : Function.Injective φ := fun x y h ↦
    (quotientComapEquivMap L W).injective
      (Subtype.ext (congrArg (fun z : ↥J ↦ (z : A ⧸ W)) h))
  have hquot : IsWeaklySolvable (↥L ⧸ W.comap L.subtype) := hJ.of_injective hφ_inj
  have hL : IsWeaklySolvable ↥L := isWeaklySolvable_of_quotient_of_ideal hquot hK
  have hL_le : L ≤ W := le_weaklySolvableRadical hL
  rw [NonAssocIdeal.eq_bot_iff]
  intro q hq
  obtain ⟨a, rfl⟩ := NonAssocIdeal.Quotient.mk_surjective W q
  exact NonAssocIdeal.Quotient.mk_eq_zero_iff.mpr (hL_le hq)

/-- For every left Novikov `R`-algebra `A`, the quotient `A ⧸ weaklySolvableRadical R A` is
weakly-solvable semisimple. -/
theorem isRadicalSemisimple_quotient_weaklySolvableRadical (R A : Type*) [CommRing R]
    [LeftNovikovRing A] [LeftNovikovAlgebra R A] :
    IsRadicalSemisimple R (fun B _ _ ↦ IsWeaklySolvable B) (A ⧸ weaklySolvableRadical R A) :=
  (isRadicalSemisimple_iff R _ _).mpr fun _ hJ ↦
    eq_bot_of_isWeaklySolvable_quotient_weaklySolvableRadical hJ

universe u v in
/-- Weakly solvable algebras form a radical class in the variety of left Novikov `R`-algebras. -/
theorem weaklySolvable_isNovikovRadicalClass (R : Type v) [CommRing R] :
    IsNovikovRadicalClass R
      (fun (A : Type u) [LeftNovikovRing A] [LeftNovikovAlgebra R A] ↦ IsWeaklySolvable A) := by
  rw [isNovikovRadicalClass_def]
  refine ⟨fun f hf hA ↦ hA.map_of_surjective hf, fun A _ _ ↦ ?_⟩
  exact ⟨weaklySolvableRadical R A,
    isWeaklySolvable_weaklySolvableRadical R A,
    fun _ hI ↦ le_weaklySolvableRadical hI,
    (isRadicalSemisimple_iff R _ _).mp
      (isRadicalSemisimple_quotient_weaklySolvableRadical R A)⟩

end WeaklySolvableRadical

/-! ### 2. Baer chain $\mathcal{B}_\alpha(A)$ and Baer radical $\mathcal{B}(A)$ -/

section BaerStepOne

/-- The first step $\mathcal{B}_1(A)$ of the Baer chain: the sum of all trivial (abelian)
two-sided ideals of `A`. -/
noncomputable def baerStepOne (R A : Type*) [CommRing R] [NonUnitalNonAssocRing A] [Module R A] :
    NonAssocIdeal R A :=
  sSup {I : NonAssocIdeal R A | I.IsAbelian}

/-- Unfolding equation for `baerStepOne`. -/
theorem baerStepOne_def (R A : Type*) [CommRing R] [NonUnitalNonAssocRing A] [Module R A] :
    baerStepOne R A = sSup {I : NonAssocIdeal R A | I.IsAbelian} := by rfl

/-- Any abelian two-sided ideal of `A` is contained in `baerStepOne R A`. -/
theorem le_baerStepOne {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
    {I : NonAssocIdeal R A} (hI : I.IsAbelian) : I ≤ baerStepOne R A :=
  le_sSup hI

/-- `baerStepOne R A = ⊥` if and only if `A` is semiprime. -/
theorem baerStepOne_eq_bot_iff_isSemiprime (R A : Type*) [CommRing R] [NonUnitalNonAssocRing A]
    [Module R A] : baerStepOne R A = ⊥ ↔ NonAssocAlg.IsSemiprime R A := by
  rw [baerStepOne_def, sSup_eq_bot, NonAssocAlg.isSemiprime_iff_forall_isAbelian]
  rfl

private lemma baerStepOne_le_comap_of_equiv {R A B : Type*} [CommRing R] [NonUnitalNonAssocRing A]
    [Module R A] [NonUnitalNonAssocRing B] [Module R B] (e : A ≃ₙₐ[R] B) :
    baerStepOne R A ≤ (baerStepOne R B).comap e.toNonUnitalAlgHom := by
  rw [baerStepOne_def]
  exact sSup_le fun I hI ↦
    (NonAssocIdeal.map_le_iff_le_comap _).mp (le_baerStepOne ((e.isAbelian_map_iff I).mpr hI))

private lemma comap_baerStepOne {R A B : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
    [NonUnitalNonAssocRing B] [Module R B] (e : A ≃ₙₐ[R] B) :
    (baerStepOne R B).comap e.toNonUnitalAlgHom = baerStepOne R A := by
  refine le_antisymm ?_ (baerStepOne_le_comap_of_equiv e)
  have hle := NonAssocIdeal.comap_mono e.toNonUnitalAlgHom (baerStepOne_le_comap_of_equiv e.symm)
  exact hle.trans (le_of_eq (by ext x; simp [NonAssocIdeal.mem_comap]))

/-- The sum `baerStepOne R A` of all abelian ideals of `A` is weakly solvable. -/
theorem isWeaklySolvable_baerStepOne (R A : Type*) [CommRing R] [NonUnitalNonAssocRing A]
    [Module R A] : IsWeaklySolvable ↥(baerStepOne R A) := by
  have hle : baerStepOne R A ≤ weaklySolvableRadical R A := by
    rw [baerStepOne_def]
    exact sSup_le fun I hI ↦ le_weaklySolvableRadical (isWeaklySolvable_of_isAbelian hI)
  have hinj : Function.Injective (NonAssocIdeal.inclusion hle) :=
    fun _ _ h ↦ Subtype.ext (congrArg (fun z : ↥(weaklySolvableRadical R A) ↦ (z : A)) h)
  exact (isWeaklySolvable_weaklySolvableRadical R A).of_injective hinj

end BaerStepOne

section BaerChain

universe u v

/-- Transfinite Baer chain $\mathcal{B}_\alpha(A)$ indexed by ordinals $\alpha$. -/
noncomputable def baerChain (R : Type v) (A : Type u) [CommRing R] [NonUnitalNonAssocRing A]
    [Module R A] (α : Ordinal.{u}) : NonAssocIdeal R A :=
  Ordinal.limitRecOn α (⊥ : NonAssocIdeal R A)
    (fun _ Iβ ↦ (baerStepOne R (A ⧸ Iβ)).comap (NonAssocIdeal.Quotient.mk Iβ))
    (fun _ _ f ↦ ⨆ β : {β : Ordinal.{u} // β < _}, f β.1 β.2)

@[simp] theorem baerChain_zero (R : Type v) (A : Type u) [CommRing R] [NonUnitalNonAssocRing A]
    [Module R A] : baerChain R A 0 = ⊥ := by
  rw [baerChain, Ordinal.limitRecOn_zero]

/-- Successor step of the Baer chain:
$\mathcal{B}_{\alpha + 1}(A) / \mathcal{B}_\alpha(A) = \mathcal{B}_1(A / \mathcal{B}_\alpha(A))$.
-/
theorem baerChain_succ (R : Type v) (A : Type u) [CommRing R] [NonUnitalNonAssocRing A]
    [Module R A] (α : Ordinal.{u}) :
    baerChain R A (α + 1) =
      (baerStepOne R (A ⧸ baerChain R A α)).comap
        (NonAssocIdeal.Quotient.mk (baerChain R A α)) := by
  rw [baerChain, Ordinal.limitRecOn_add_one]
  rfl

/-- At ordinal `1`, `baerChain R A 1` coincides with `baerStepOne R A`. -/
theorem baerChain_one (R : Type v) (A : Type u) [CommRing R] [NonUnitalNonAssocRing A]
    [Module R A] : baerChain R A 1 = baerStepOne R A := by
  rw [show (1 : Ordinal.{u}) = 0 + 1 from (zero_add 1).symm, baerChain_succ, baerChain_zero]
  let hom : A →ₙₐ[R] A ⧸ (⊥ : NonAssocIdeal R A) := NonAssocIdeal.Quotient.mk ⊥
  let inv : A ⧸ (⊥ : NonAssocIdeal R A) →ₙₐ[R] A :=
    NonAssocIdeal.Quotient.lift ⊥ (NonUnitalAlgHom.id R A) fun _ hx ↦ NonAssocIdeal.mem_bot.mp hx
  let e : A ≃ₙₐ[R] A ⧸ (⊥ : NonAssocIdeal R A) :=
    NonUnitalAlgEquiv.ofNonUnitalAlgHom hom inv (by ext; simp [hom, inv]) (by ext; simp [hom, inv])
  exact comap_baerStepOne e

/-- Limit step of the Baer chain: $\mathcal{B}_\alpha(A) = \sup_{\beta < \alpha}
\mathcal{B}_\beta(A)$ for limit ordinals $\alpha$. -/
theorem baerChain_limit (R : Type v) (A : Type u) [CommRing R] [NonUnitalNonAssocRing A]
    [Module R A] {α : Ordinal.{u}} (h : Order.IsSuccLimit α) :
    baerChain R A α = ⨆ β : {β : Ordinal.{u} // β < α}, baerChain R A β.1 := by
  rw [baerChain, Ordinal.limitRecOn_limit _ _ _ _ h]
  rfl

/-- Each stage of the Baer chain is contained in its successor stage. -/
theorem baerChain_le_succ (R : Type v) (A : Type u) [CommRing R] [NonUnitalNonAssocRing A]
    [Module R A] (α : Ordinal.{u}) : baerChain R A α ≤ baerChain R A (α + 1) := by
  rw [baerChain_succ]
  intro x hx
  rw [NonAssocIdeal.mem_comap, NonAssocIdeal.Quotient.mk_eq_zero_iff.mpr hx]
  exact NonAssocIdeal.zero_mem _

/-- The Baer chain is monotone in the ordinal index. -/
theorem baerChain_mono (R : Type v) (A : Type u) [CommRing R] [NonUnitalNonAssocRing A]
    [Module R A] : Monotone (baerChain R A) := by
  intro α β hαβ
  induction β using Ordinal.limitRecOn generalizing α with
  | zero => rw [le_bot_iff.mp hαβ, Ordinal.bot_eq_zero]
  | add_one γ ih =>
    rcases eq_or_lt_of_le hαβ with rfl | hlt
    · exact le_rfl
    · exact (ih (Order.lt_succ_iff.mp hlt)).trans (baerChain_le_succ R A γ)
  | limit γ hγ _ =>
    rcases eq_or_lt_of_le hαβ with rfl | hlt
    · exact le_rfl
    · rw [baerChain_limit R A hγ]
      exact le_iSup (fun δ : {δ : Ordinal.{u} // δ < γ} ↦ baerChain R A δ.1) ⟨α, hlt⟩

/-- At a limit ordinal $\alpha$, membership in `baerChain R A α` reduces to membership in
`baerChain R A β` for some $\beta < \alpha$. -/
theorem mem_baerChain_of_isSuccLimit {R : Type v} {A : Type u} [CommRing R]
    [NonUnitalNonAssocRing A] [Module R A] {α : Ordinal.{u}} (h : Order.IsSuccLimit α) {x : A} :
    x ∈ baerChain R A α ↔ ∃ β < α, x ∈ baerChain R A β := by
  rw [baerChain_limit R A h, ← sSup_range]
  have hne : (Set.range fun β : {β : Ordinal.{u} // β < α} ↦ baerChain R A β.1).Nonempty :=
    ⟨_, ⟨⟨0, h.pos⟩, rfl⟩⟩
  have hdir : DirectedOn (· ≤ ·)
      (Set.range fun β : {β : Ordinal.{u} // β < α} ↦ baerChain R A β.1) := by
    rintro _ ⟨⟨β₁, h₁⟩, rfl⟩ _ ⟨⟨β₂, h₂⟩, rfl⟩
    refine ⟨baerChain R A (max β₁ β₂), ⟨⟨max β₁ β₂, max_lt h₁ h₂⟩, rfl⟩, ?_, ?_⟩
    · exact baerChain_mono R A (le_max_left β₁ β₂)
    · exact baerChain_mono R A (le_max_right β₁ β₂)
  rw [NonAssocIdeal.mem_sSup_of_directed hne hdir]
  exact ⟨fun ⟨_, ⟨⟨β, hβ⟩, rfl⟩, hx⟩ ↦ ⟨β, hβ, hx⟩, fun ⟨β, hβ, hx⟩ ↦ ⟨_, ⟨⟨β, hβ⟩, rfl⟩, hx⟩⟩

/-- The Baer chain stabilizes at some ordinal $\alpha$. -/
theorem exists_baerChain_eq_succ (R : Type v) (A : Type u) [CommRing R] [NonUnitalNonAssocRing A]
    [Module R A] : ∃ α : Ordinal.{u}, baerChain R A (α + 1) = baerChain R A α := by
  by_contra h
  push Not at h
  have hstrict : StrictMono (baerChain R A) := by
    intro α β hαβ
    have hlt_succ : baerChain R A α < baerChain R A (α + 1) :=
      lt_of_le_of_ne (baerChain_le_succ R A α) (Ne.symm (h α))
    exact lt_of_lt_of_le hlt_succ (baerChain_mono R A (Order.succ_le_of_lt hαβ))
  have hinj : Function.Injective (fun α : Ordinal.{u} ↦ (baerChain R A α : Set A)) :=
    SetLike.coe_injective.comp hstrict.injective
  exact not_injective_of_ordinal _ hinj

/-- Once the Baer chain stabilizes at $\alpha$, it remains equal to `baerChain R A α` for all
$\beta \ge \alpha$. -/
theorem baerChain_eq_of_eq_succ {R : Type v} {A : Type u} [CommRing R] [NonUnitalNonAssocRing A]
    [Module R A] {α β : Ordinal.{u}} (h : baerChain R A (α + 1) = baerChain R A α)
    (hαβ : α ≤ β) : baerChain R A β = baerChain R A α := by
  induction β using Ordinal.limitRecOn with
  | zero => rw [le_bot_iff.mp hαβ, Ordinal.bot_eq_zero]
  | add_one γ ih =>
    rcases eq_or_lt_of_le hαβ with rfl | hlt
    · rfl
    · have hγ := ih (Order.lt_succ_iff.mp hlt)
      have hsucc : baerChain R A (γ + 1) = baerChain R A (α + 1) := by
        rw [baerChain_succ, baerChain_succ]
        exact congrArg
          (fun I : NonAssocIdeal R A ↦
            (baerStepOne R (A ⧸ I)).comap (NonAssocIdeal.Quotient.mk I))
          hγ
      exact hsucc.trans h
  | limit γ hγ ih =>
    rcases eq_or_lt_of_le hαβ with rfl | hlt
    · rfl
    · refine le_antisymm ?_ (baerChain_mono R A hlt.le)
      rw [baerChain_limit R A hγ]
      refine iSup_le fun ⟨δ, hδ⟩ ↦ ?_
      rcases le_total δ α with hδα | hαδ
      · exact baerChain_mono R A hδα
      · exact (ih δ hδ hαδ).le

/-- The Baer radical $\mathcal{B}(A)$, defined as the supremum of the transfinite Baer chain
$\mathcal{B}_\alpha(A)$. -/
noncomputable def baerRadical (R : Type v) (A : Type u) [CommRing R] [NonUnitalNonAssocRing A]
    [Module R A] : NonAssocIdeal R A :=
  ⨆ α : Ordinal.{u}, baerChain R A α

/-- Unfolding equation for `baerRadical`. -/
theorem baerRadical_def (R : Type v) (A : Type u) [CommRing R] [NonUnitalNonAssocRing A]
    [Module R A] : baerRadical R A = ⨆ α : Ordinal.{u}, baerChain R A α := by rfl

/-- Every term of the Baer chain is contained in `baerRadical R A`. -/
theorem baerChain_le_baerRadical (R : Type v) (A : Type u) [CommRing R] [NonUnitalNonAssocRing A]
    [Module R A] (α : Ordinal.{u}) : baerChain R A α ≤ baerRadical R A :=
  le_iSup (baerChain R A) α

/-- The Baer chain terminates at `baerRadical R A` at some ordinal $\alpha$. -/
theorem exists_baerChain_eq_baerRadical (R : Type v) (A : Type u) [CommRing R]
    [NonUnitalNonAssocRing A] [Module R A] :
    ∃ α : Ordinal.{u}, baerChain R A α = baerRadical R A ∧ ∀ β ≥ α, baerChain R A β =
      baerRadical R A := by
  obtain ⟨α, hα⟩ := exists_baerChain_eq_succ R A
  have hα_rad : baerChain R A α = baerRadical R A := by
    refine le_antisymm (baerChain_le_baerRadical R A α) ?_
    rw [baerRadical_def]
    refine iSup_le fun β ↦ ?_
    rcases le_total β α with hβα | hαβ
    · exact baerChain_mono R A hβα
    · exact (baerChain_eq_of_eq_succ hα hαβ).le
  refine ⟨α, hα_rad, fun β hαβ ↦ ?_⟩
  exact (baerChain_eq_of_eq_succ hα hαβ).trans hα_rad

/-- The quotient `A ⧸ baerRadical R A` contains no nonzero abelian ideals. -/
theorem baerStepOne_quotient_baerRadical (R : Type v) (A : Type u) [CommRing R]
    [NonUnitalNonAssocRing A] [Module R A] : baerStepOne R (A ⧸ baerRadical R A) = ⊥ := by
  obtain ⟨α, hα, hα_ge⟩ := exists_baerChain_eq_baerRadical R A
  have hfixed : baerChain R A (α + 1) = baerChain R A α :=
    (hα_ge (α + 1) (Order.le_succ α)).trans hα.symm
  rw [baerChain_succ, hα] at hfixed
  have hmap := congrArg (NonAssocIdeal.map (NonAssocIdeal.Quotient.mk (baerRadical R A))) hfixed
  rw [NonAssocIdeal.map_comap_of_surjective _ (NonAssocIdeal.Quotient.mk_surjective _)] at hmap
  refine hmap.trans (le_bot_iff.mp ((NonAssocIdeal.map_le_iff_le_comap _).mpr ?_))
  rw [NonAssocIdeal.comap_bot_eq_ker, NonAssocIdeal.Quotient.ker_mk]

/-- The quotient `A ⧸ baerRadical R A` is semiprime. -/
theorem isSemiprime_quotient_baerRadical (R : Type v) (A : Type u) [CommRing R]
    [NonUnitalNonAssocRing A] [Module R A] :
    NonAssocAlg.IsSemiprime R (A ⧸ baerRadical R A) :=
  (baerStepOne_eq_bot_iff_isSemiprime R (A ⧸ baerRadical R A)).mp
    (baerStepOne_quotient_baerRadical R A)

/-- `baerRadical R A` is a semiprime ideal of `A`. -/
theorem isSemiprime_baerRadical (R : Type v) (A : Type u) [CommRing R] [NonUnitalNonAssocRing A]
    [Module R A] : (baerRadical R A).IsSemiprime :=
  (NonAssocIdeal.isSemiprime_iff_isSemiprime_quotient (baerRadical R A)).mpr
    (isSemiprime_quotient_baerRadical R A)

/-- `baerRadical R A` is contained in every semiprime ideal `P` of `A`. -/
theorem baerRadical_le_of_isSemiprime {R : Type v} {A : Type u} [CommRing R]
    [NonUnitalNonAssocRing A] [Module R A] {P : NonAssocIdeal R A} (hP : P.IsSemiprime) :
    baerRadical R A ≤ P := by
  have hchain : ∀ α : Ordinal.{u}, baerChain R A α ≤ P := by
    intro α
    induction α using Ordinal.limitRecOn with
    | zero => rw [baerChain_zero]; exact bot_le
    | add_one β ih =>
      rw [baerChain_succ]
      let f := NonAssocIdeal.Quotient.mk (baerChain R A β)
      have hfsurj := NonAssocIdeal.Quotient.mk_surjective (baerChain R A β)
      have hker : NonAssocIdeal.ker f ≤ P := by
        rw [NonAssocIdeal.Quotient.ker_mk]; exact ih
      have hPmap_semi : (P.map f).IsSemiprime := by
        rw [← NonAssocIdeal.comap_isSemiprime_iff_of_surjective f hfsurj,
          NonAssocIdeal.comap_map_eq_self_of_ker_le f hfsurj hker]
        exact hP
      have hstep : baerStepOne R (A ⧸ baerChain R A β) ≤ P.map f := by
        rw [baerStepOne_def]
        refine sSup_le fun J hJ ↦ hPmap_semi.le_of_mul_self_le ?_
        rw [(NonAssocIdeal.isAbelian_iff J).mp hJ]
        exact bot_le
      calc
        (baerStepOne R (A ⧸ baerChain R A β)).comap f ≤ (P.map f).comap f :=
          NonAssocIdeal.comap_mono f hstep
        _ = P := NonAssocIdeal.comap_map_eq_self_of_ker_le f hfsurj hker
    | limit β hβ ih =>
      rw [baerChain_limit R A hβ]
      exact iSup_le fun ⟨δ, hδ⟩ ↦ ih δ hδ
  rw [baerRadical_def]
  exact iSup_le hchain

/-- `baerRadical R A` is the intersection of all semiprime ideals of `A`. -/
theorem baerRadical_eq_sInf_isSemiprime (R : Type v) (A : Type u) [CommRing R]
    [NonUnitalNonAssocRing A] [Module R A] :
    baerRadical R A = sInf {P : NonAssocIdeal R A | P.IsSemiprime} :=
  le_antisymm (le_sInf fun _ hP ↦ baerRadical_le_of_isSemiprime hP)
    (sInf_le (isSemiprime_baerRadical R A))

/-- `baerRadical R A = ⊥` if and only if `A` is semiprime. -/
theorem baerRadical_eq_bot_iff_isSemiprime (R : Type v) (A : Type u) [CommRing R]
    [NonUnitalNonAssocRing A] [Module R A] :
    baerRadical R A = ⊥ ↔ NonAssocAlg.IsSemiprime R A := by
  rw [← NonAssocIdeal.isSemiprime_bot_iff (R := R) (A := A)]
  refine ⟨fun h ↦ h ▸ isSemiprime_baerRadical R A, fun h ↦ ?_⟩
  exact le_bot_iff.mp (baerRadical_le_of_isSemiprime h)

/-- An algebra `A` is Baer-radical if it equals its Baer radical (`baerRadical R A = ⊤`). -/
def IsBaerRadical (R : Type v) (A : Type u) [CommRing R] [NonUnitalNonAssocRing A] [Module R A] :
    Prop :=
  baerRadical R A = ⊤

/-- Unfolding equation for `IsBaerRadical`. -/
theorem isBaerRadical_def (R : Type v) (A : Type u) [CommRing R] [NonUnitalNonAssocRing A]
    [Module R A] : IsBaerRadical R A = (baerRadical R A = ⊤) := by rfl

/-- Characterization of `IsBaerRadical`. -/
@[simp, grind =] theorem isBaerRadical_iff (R : Type v) (A : Type u) [CommRing R]
    [NonUnitalNonAssocRing A] [Module R A] : IsBaerRadical R A ↔ baerRadical R A = ⊤ := by rfl

/-! ### 3. Inclusion $\mathcal{B}(A) \subseteq \mathcal{WS}(A)$ -/

/-- Every stage `baerChain R A α` of the Baer chain is weakly solvable. -/
theorem isWeaklySolvable_baerChain (R : Type v) (A : Type u) [CommRing R]
    [NonUnitalNonAssocRing A] [Module R A] (α : Ordinal.{u}) :
    IsWeaklySolvable ↥(baerChain R A α) := by
  classical
  induction α using Ordinal.limitRecOn with
  | zero => rw [baerChain_zero]; exact isWeaklySolvable_bot (R := R) (A := A)
  | add_one β ih =>
    rw [baerChain_succ]
    let I : NonAssocIdeal R A := baerChain R A β
    let J : NonAssocIdeal R A := (baerStepOne R (A ⧸ I)).comap (NonAssocIdeal.Quotient.mk I)
    have hK : IsWeaklySolvable ↥(I.comap J.subtype) :=
      ih.of_injective (comapSubtypeHom_injective J I)
    have hmap_le : J.map (NonAssocIdeal.Quotient.mk I) ≤ baerStepOne R (A ⧸ I) :=
      (NonAssocIdeal.map_le_iff_le_comap _).mpr le_rfl
    let φ : ↥J ⧸ I.comap J.subtype →ₙₐ[R] ↥(baerStepOne R (A ⧸ I)) :=
      (NonAssocIdeal.inclusion hmap_le).comp (quotientComapEquivMap J I).toNonUnitalAlgHom
    have hφ_inj : Function.Injective φ := fun x y h ↦
      (quotientComapEquivMap J I).injective
        (Subtype.ext (congrArg (fun z : ↥(baerStepOne R (A ⧸ I)) ↦ (z : A ⧸ I)) h))
    have hquot : IsWeaklySolvable (↥J ⧸ I.comap J.subtype) :=
      (isWeaklySolvable_baerStepOne R (A ⧸ I)).of_injective hφ_inj
    exact isWeaklySolvable_of_quotient_of_ideal hquot hK
  | limit β hβ ih =>
    rw [isWeaklySolvable_iff]
    intro F
    have hexists_stage : ∃ δ < β, ∀ x ∈ F, (x : A) ∈ baerChain R A δ := by
      induction F using Finset.induction_on with
      | empty => exact ⟨0, hβ.pos, fun _ hx ↦ by simp at hx⟩
      | insert x F' _ ihF =>
        obtain ⟨δ₁, hδ₁, hF'⟩ := ihF
        obtain ⟨δ₂, hδ₂, hx₂⟩ := (mem_baerChain_of_isSuccLimit hβ).mp x.2
        refine ⟨max δ₁ δ₂, max_lt hδ₁ hδ₂, fun y hy ↦ ?_⟩
        rcases Finset.mem_insert.mp hy with rfl | hy'
        · exact baerChain_mono R A (le_max_right δ₁ δ₂) hx₂
        · exact baerChain_mono R A (le_max_left δ₁ δ₂) (hF' y hy')
    obtain ⟨δ, hδ, hFδ⟩ := hexists_stage
    let Fδ : Finset ↥(baerChain R A δ) := F.attach.image (fun x ↦ ⟨(x.1 : A), hFδ x.1 x.2⟩)
    obtain ⟨t, ht⟩ := (isWeaklySolvable_iff ↥(baerChain R A δ)).mp (ih δ hδ) Fδ
    rw [isSolvableWrt_iff] at ht
    refine ⟨t, (isSolvableWrt_iff F t).mpr fun f hf ↦ ?_⟩
    let fδ : Fin (2 ^ t) → ↥(baerChain R A δ) := fun i ↦ ⟨(f i : A), hFδ (f i) (hf i)⟩
    have hsol_δ : solvableEval t fδ = 0 :=
      ht fδ fun i ↦ Finset.mem_image.mpr ⟨⟨f i, hf i⟩, Finset.mem_attach _ _, rfl⟩
    let inc : ↥(baerChain R A δ) →ₙₐ[R] ↥(baerChain R A β) :=
      NonAssocIdeal.inclusion (baerChain_mono R A hδ.le)
    have hm := map_solvableEval inc t fδ
    rw [hsol_δ, map_zero] at hm
    have harg : (fun i ↦ inc (fδ i)) = f := funext fun i ↦ Subtype.ext rfl
    rw [harg] at hm
    exact hm.symm

/-- The Baer radical `baerRadical R A` is weakly solvable. -/
theorem isWeaklySolvable_baerRadical (R : Type v) (A : Type u) [CommRing R]
    [NonUnitalNonAssocRing A] [Module R A] : IsWeaklySolvable ↥(baerRadical R A) := by
  obtain ⟨α, hα, _⟩ := exists_baerChain_eq_baerRadical R A
  rw [← hα]
  exact isWeaklySolvable_baerChain R A α

/-- The Baer radical is always contained in the weakly solvable radical:
$\mathcal{B}(A) \subseteq \mathcal{WS}(A)$. -/
theorem baerRadical_le_weaklySolvableRadical (R : Type v) (A : Type u) [CommRing R]
    [NonUnitalNonAssocRing A] [Module R A] :
    baerRadical R A ≤ weaklySolvableRadical R A :=
  le_weaklySolvableRadical (isWeaklySolvable_baerRadical R A)

end BaerChain

end Papers.arxiv_2610_36903
