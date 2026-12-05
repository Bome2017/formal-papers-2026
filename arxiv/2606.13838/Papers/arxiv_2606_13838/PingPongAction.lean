module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Alonso, Cristóbal Rivas, "Free product
   of bi-orderable group is bi-orderable: A simple dynamical proof", arXiv:2606.13838,
   https://arxiv.org/abs/2606.13838. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_13838.PeriodicLifts
public import Papers.arxiv_2606_13838.PingPongGeometry
public import Papers.arxiv_2606_13838.Preliminaries

import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith

/-!
# Periodic Ping-Pong Representation and Left-Ordering Free Products

This file formalizes Proposition 3.4 and Corollary 3.5 of Alonso–Rivas (`arXiv:2606.13838`) under
standard Lean axioms: faithfulness of `widetildeRho : A ∗ B →* (ℝ ≃o ℝ)`, free orbits on `setI`,
`setUA`, `setUB`, and `setU`, characterization of the stabilizer of `1/2`, empty interior of
fixed-point sets of nontrivial elements, and left-orderability of `A ∗ B` extending countable
left-ordered factors.

## Main declarations

- `Papers.arxiv_2606_13838.widetildeRho_apply_mem_union`,
  `Papers.arxiv_2606_13838.widetildeRho_injective`,
  `Papers.arxiv_2606_13838.widetildeRho_free_orbit_of_mem_setI`,
  `Papers.arxiv_2606_13838.widetildeRho_eq_self_iff_eq_one_of_mem_setI`: ping-pong
  faithfulness and free orbits on `setI`.
- `Papers.arxiv_2606_13838.widetildeRho_apply_one_half_eq_iff`: the stabilizer of `1/2` under
  `widetildeRho A B` is the right factor `(Monoid.Coprod.inr).range`.
- `Papers.arxiv_2606_13838.widetildeRho_ne_of_mem_setUA`,
  `Papers.arxiv_2606_13838.widetildeRho_free_orbit_of_mem_setUA`,
  `Papers.arxiv_2606_13838.widetildeRho_ne_of_mem_setUB`,
  `Papers.arxiv_2606_13838.widetildeRho_free_orbit_of_mem_setUB`,
  `Papers.arxiv_2606_13838.exists_mem_Ioo_forall_widetildeRho_ne`,
  `Papers.arxiv_2606_13838.exists_widetildeRho_ne_on_Ioo`,
  `Papers.arxiv_2606_13838.interior_fixedPoints_widetildeRho_eq_empty`: density of simultaneous
  free orbits and empty interior of fixed-point sets for nontrivial elements of `A ∗ B`.
- `Papers.arxiv_2606_13838.coprodLeftOrder`,
  `Papers.arxiv_2606_13838.coprodLeftOrder_mulLeftStrictMono`,
  `Papers.arxiv_2606_13838.coprodLeftOrder_inl_lt_iff`,
  `Papers.arxiv_2606_13838.coprodLeftOrder_inl_le_iff`,
  `Papers.arxiv_2606_13838.coprodLeftOrder_inr_lt_iff`,
  `Papers.arxiv_2606_13838.coprodLeftOrder_inr_le_iff`,
  `Papers.arxiv_2606_13838.exists_leftOrder_coprod_extending`: left-invariant linear orders on
  `A ∗ B` extending given left-orders on countable factors `A` and `B`.

## Source correspondence

Corresponds to `Biorders_V6.tex`,
Section 3, Step 2 (lines 514–549):
- Proposition 3.4 (`\label{prop ping pong}`, lines 514–533): `widetildeRho_injective`,
  `widetildeRho_free_orbit_of_mem_setI`, `widetildeRho_apply_one_half_eq_iff`,
  `exists_mem_Ioo_forall_widetildeRho_ne`, `exists_widetildeRho_ne_on_Ioo`,
  `interior_fixedPoints_widetildeRho_eq_empty`.
- Corollary 3.5 (`\label{coro left-orders}`, lines 538–549): `coprodLeftOrder`,
  `coprodLeftOrder_mulLeftStrictMono`, `coprodLeftOrder_inl_le_iff`, `coprodLeftOrder_inr_le_iff`,
  `exists_leftOrder_coprod_extending`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_13838

open Function
open scoped Monoid.Coprod Topology Papers.arxiv_2606_13838

/-! ### Faithfulness, free orbits, and stabilizer of `1/2` -/

section MainPingPong

private def orderIsoToPermHom : (ℝ ≃o ℝ) →* Equiv.Perm ℝ where
  toFun f := f.toEquiv
  map_one' := rfl
  map_mul' _ _ := rfl

private abbrev CoprodRangeFamily (A B : Type*) [Group A] [Group B] : Bool → Type _ :=
  fun b ↦ Bool.rec ↥(Monoid.Coprod.inl (M := A) (N := B)).range
    ↥(Monoid.Coprod.inr (M := A) (N := B)).range b

section CoprodWord

variable {A B : Type*} [Group A] [Group B]

private noncomputable def coprodRangeEquiv :
    A ∗ B ≃* Monoid.CoprodI (CoprodRangeFamily A B) := by
  let inlAB := Monoid.Coprod.inl (M := A) (N := B)
  let inrAB := Monoid.Coprod.inr (M := A) (N := B)
  let eA : A ≃* ↥inlAB.range := MulEquiv.ofBijective inlAB.rangeRestrict
    ⟨fun _ _ h ↦ Monoid.Coprod.inl_injective (congrArg Subtype.val h),
      inlAB.rangeRestrict_surjective⟩
  let eB : B ≃* ↥inrAB.range := MulEquiv.ofBijective inrAB.rangeRestrict
    ⟨fun _ _ h ↦ Monoid.Coprod.inr_injective (congrArg Subtype.val h),
      inrAB.rangeRestrict_surjective⟩
  exact (MulEquiv.coprodCongr eA eB).trans
    (coprodEquivCoprodIBool ↥inlAB.range ↥inrAB.range)

private lemma coprodRangeEquiv_symm_of_false
    (m : ↥(Monoid.Coprod.inl (M := A) (N := B)).range) :
    (coprodRangeEquiv (A := A) (B := B)).symm
      (Monoid.CoprodI.of (M := CoprodRangeFamily A B) (i := false) m) = m.1 := by
  let inlAB := Monoid.Coprod.inl (M := A) (N := B)
  let inrAB := Monoid.Coprod.inr (M := A) (N := B)
  let eA : A ≃* ↥inlAB.range := MulEquiv.ofBijective inlAB.rangeRestrict
    ⟨fun _ _ h ↦ Monoid.Coprod.inl_injective (congrArg Subtype.val h),
      inlAB.rangeRestrict_surjective⟩
  let eB : B ≃* ↥inrAB.range := MulEquiv.ofBijective inrAB.rangeRestrict
    ⟨fun _ _ h ↦ Monoid.Coprod.inr_injective (congrArg Subtype.val h),
      inrAB.rangeRestrict_surjective⟩
  let eAB := MulEquiv.coprodCongr eA eB
  have hhom : (Monoid.Coprod.lift inlAB.range.subtype inrAB.range.subtype).comp
      eAB.toMonoidHom = MonoidHom.id (A ∗ B) := by ext y <;> rfl
  change eAB.symm ((coprodEquivCoprodIBool _ _).symm (Monoid.CoprodI.of (i := false) m)) = m.1
  rw [coprodEquivCoprodIBool_symm_apply_of_false]
  have h1 := DFunLike.congr_fun hhom (eAB.symm (Monoid.Coprod.inl m))
  change Monoid.Coprod.lift inlAB.range.subtype inrAB.range.subtype
      (eAB (eAB.symm (Monoid.Coprod.inl m))) = eAB.symm (Monoid.Coprod.inl m) at h1
  rw [eAB.apply_symm_apply, Monoid.Coprod.lift_apply_inl] at h1
  exact h1.symm

private lemma coprodRangeEquiv_symm_of_true
    (m : ↥(Monoid.Coprod.inr (M := A) (N := B)).range) :
    (coprodRangeEquiv (A := A) (B := B)).symm
      (Monoid.CoprodI.of (M := CoprodRangeFamily A B) (i := true) m) = m.1 := by
  let inlAB := Monoid.Coprod.inl (M := A) (N := B)
  let inrAB := Monoid.Coprod.inr (M := A) (N := B)
  let eA : A ≃* ↥inlAB.range := MulEquiv.ofBijective inlAB.rangeRestrict
    ⟨fun _ _ h ↦ Monoid.Coprod.inl_injective (congrArg Subtype.val h),
      inlAB.rangeRestrict_surjective⟩
  let eB : B ≃* ↥inrAB.range := MulEquiv.ofBijective inrAB.rangeRestrict
    ⟨fun _ _ h ↦ Monoid.Coprod.inr_injective (congrArg Subtype.val h),
      inrAB.rangeRestrict_surjective⟩
  let eAB := MulEquiv.coprodCongr eA eB
  have hhom : (Monoid.Coprod.lift inlAB.range.subtype inrAB.range.subtype).comp
      eAB.toMonoidHom = MonoidHom.id (A ∗ B) := by ext y <;> rfl
  change eAB.symm ((coprodEquivCoprodIBool _ _).symm (Monoid.CoprodI.of (i := true) m)) = m.1
  rw [coprodEquivCoprodIBool_symm_apply_of_true]
  have h1 := DFunLike.congr_fun hhom (eAB.symm (Monoid.Coprod.inr m))
  change Monoid.Coprod.lift inlAB.range.subtype inrAB.range.subtype
      (eAB (eAB.symm (Monoid.Coprod.inr m))) = eAB.symm (Monoid.Coprod.inr m) at h1
  rw [eAB.apply_symm_apply, Monoid.Coprod.lift_apply_inr] at h1
  exact h1.symm

private lemma exists_neWord_coprod {w : A ∗ B} (hw : w ≠ 1) :
    ∃ (i j : Bool) (nw : Monoid.CoprodI.NeWord (CoprodRangeFamily A B) i j),
      (coprodRangeEquiv (A := A) (B := B)).symm nw.prod = w := by
  classical
  let e := coprodRangeEquiv (A := A) (B := B)
  let wr := Monoid.CoprodI.Word.equiv (e w)
  have hwr_ne : wr ≠ Monoid.CoprodI.Word.empty := fun heq ↦ hw <| e.map_eq_one_iff.mp <| by
    rw [← Monoid.CoprodI.Word.equiv.symm_apply_apply (e w)]
    change Monoid.CoprodI.Word.equiv.symm wr = 1
    rw [heq]; rfl
  obtain ⟨i, j, nw, hnw⟩ := Monoid.CoprodI.NeWord.of_word wr hwr_ne
  refine ⟨i, j, nw, ?_⟩
  change e.symm nw.toWord.prod = w
  rw [hnw]
  change e.symm (Monoid.CoprodI.Word.equiv.symm wr) = w
  rw [Monoid.CoprodI.Word.equiv.symm_apply_apply (e w)]
  exact e.symm_apply_apply w

end CoprodWord

section ImplicitFactors

variable {A B : Type*} [Group A] [Countable A] [LinearOrder A] [MulLeftStrictMono A]
  [Group B] [Countable B] [LinearOrder B] [MulLeftStrictMono B]

private lemma widetildeRho_pingPong_A (a : A) (ha : a ≠ 1) :
    (orderIsoToPermHom (widetildeRhoA A a)) '' setCAᶜ ⊆ setCA := by
  rw [compl_setCA_eq_setIA]
  exact widetildeRhoA_image_setIA_subset_setCA ha

private lemma widetildeRho_pingPong_B (b : B) (hb : b ≠ 1) :
    (orderIsoToPermHom (widetildeRhoB B b)) '' setCBᶜ ⊆ setCB := by
  rw [compl_setCB_eq_setIB]
  exact widetildeRhoB_image_setIB_subset_setCB hb

/-- Every nontrivial `w : A ∗ B` sends `setI` into `setCA ∪ setCB`. -/
theorem widetildeRho_apply_mem_union {x : ℝ} (hx : x ∈ setI) {w : A ∗ B} (hw : w ≠ 1) :
    widetildeRho A B w x ∈ setCA ∪ setCB := by
  have hx' : x ∈ (setCA ∪ setCB)ᶜ := by rwa [compl_union_setCA_setCB]
  have hcompl : (setCA ∪ setCB)ᶜ.Nonempty := by
    rw [compl_union_setCA_setCB]; exact setI_nonempty
  have hmem := coprodLift_apply_mem_union
    (φ_A := orderIsoToPermHom.comp (widetildeRhoA A))
    (φ_B := orderIsoToPermHom.comp (widetildeRhoB B))
    disjoint_setCA_setCB hcompl (widetildeRho_pingPong_A (A := A))
    (widetildeRho_pingPong_B (B := B)) hx' hw
  have hcomp : Monoid.Coprod.lift (orderIsoToPermHom.comp (widetildeRhoA A))
      (orderIsoToPermHom.comp (widetildeRhoB B)) = orderIsoToPermHom.comp (widetildeRho A B) := by
    rw [widetildeRho_def]
    exact (Monoid.Coprod.comp_lift orderIsoToPermHom (widetildeRhoA A) (widetildeRhoB B)).symm
  rwa [hcomp] at hmem

/-- **Faithfulness of `widetildeRho`**: the periodic ping-pong action `A ∗ B →* (ℝ ≃o ℝ)` is
injective. -/
theorem widetildeRho_injective : Injective (widetildeRho A B) := by
  have hcompl : (setCA ∪ setCB)ᶜ.Nonempty := by
    rw [compl_union_setCA_setCB]; exact setI_nonempty
  have hinj := coprodLift_injective_of_pingPong
    (φ_A := orderIsoToPermHom.comp (widetildeRhoA A))
    (φ_B := orderIsoToPermHom.comp (widetildeRhoB B))
    disjoint_setCA_setCB hcompl (widetildeRho_pingPong_A (A := A))
    (widetildeRho_pingPong_B (B := B))
  have hcomp : Monoid.Coprod.lift (orderIsoToPermHom.comp (widetildeRhoA A))
      (orderIsoToPermHom.comp (widetildeRhoB B)) = orderIsoToPermHom.comp (widetildeRho A B) := by
    rw [widetildeRho_def]
    exact (Monoid.Coprod.comp_lift orderIsoToPermHom (widetildeRhoA A) (widetildeRhoB B)).symm
  rw [hcomp] at hinj
  exact fun w₁ w₂ hw ↦ hinj (congrArg orderIsoToPermHom hw)

/-- **Free orbits on `setI`**: for every `x ∈ setI`, the orbit map `w ↦ widetildeRho A B w x` on
`A ∗ B` is injective. -/
theorem widetildeRho_free_orbit_of_mem_setI {x : ℝ} (hx : x ∈ setI) :
    Injective (fun w : A ∗ B ↦ widetildeRho A B w x) := by
  have hx' : x ∈ (setCA ∪ setCB)ᶜ := by rwa [compl_union_setCA_setCB]
  have hcompl : (setCA ∪ setCB)ᶜ.Nonempty := by
    rw [compl_union_setCA_setCB]; exact setI_nonempty
  have hfree := coprodLift_free_orbit_of_pingPong
    (φ_A := orderIsoToPermHom.comp (widetildeRhoA A))
    (φ_B := orderIsoToPermHom.comp (widetildeRhoB B))
    disjoint_setCA_setCB hcompl (widetildeRho_pingPong_A (A := A))
    (widetildeRho_pingPong_B (B := B)) hx'
  have hcomp : Monoid.Coprod.lift (orderIsoToPermHom.comp (widetildeRhoA A))
      (orderIsoToPermHom.comp (widetildeRhoB B)) = orderIsoToPermHom.comp (widetildeRho A B) := by
    rw [widetildeRho_def]
    exact (Monoid.Coprod.comp_lift orderIsoToPermHom (widetildeRhoA A) (widetildeRhoB B)).symm
  rw [hcomp] at hfree
  exact fun w₁ w₂ hw ↦ hfree hw

/-- Triviality of point stabilizers on `setI`: for `x ∈ setI`,
`widetildeRho A B w x = x ↔ w = 1`. -/
theorem widetildeRho_eq_self_iff_eq_one_of_mem_setI {x : ℝ} (hx : x ∈ setI) (w : A ∗ B) :
    widetildeRho A B w x = x ↔ w = 1 :=
  ⟨fun h ↦ widetildeRho_free_orbit_of_mem_setI hx (h.trans (by simp)),
   fun h ↦ by subst h; simp⟩

/-- **Stabilizer of `1/2`**: for any `w : A ∗ B`, `widetildeRho A B w (1/2) = 1/2` if and only if
`w` belongs to the subgroup `B` (`(Monoid.Coprod.inr).range`). -/
theorem widetildeRho_apply_one_half_eq_iff (w : A ∗ B) :
    widetildeRho A B w (1 / 2) = 1 / 2 ↔
      w ∈ (Monoid.Coprod.inr (M := A) (N := B)).range := by
  refine ⟨fun hfix ↦ ?_, ?_⟩
  · by_cases hw1 : w = 1
    · subst hw1; exact ⟨1, map_one _⟩
    let R : Bool → Set ℝ := fun b ↦ Bool.rec setCB setCA b
    let Q : Bool → Set ℝ := fun b ↦ Bool.rec setCA (setCB \ {1 / 2}) b
    have hQR : ∀ {j k : Bool}, j ≠ k → Q k ⊆ R j := by
      intro j k hjk
      cases j <;> cases k
      · exact absurd rfl hjk
      · exact Set.sdiff_subset
      · exact Set.Subset.rfl
      · exact absurd rfl hjk
    have hstep : ∀ {i j : Bool} (nw : Monoid.CoprodI.NeWord (CoprodRangeFamily A B) i j)
        {x : ℝ}, x ∈ R j →
        widetildeRho A B ((coprodRangeEquiv (A := A) (B := B)).symm nw.prod) x ∈ Q i := by
      intro i j nw
      induction nw with
      | @singleton b m hm1 =>
        intro x hx
        cases b
        · rw [Monoid.CoprodI.NeWord.prod_singleton, coprodRangeEquiv_symm_of_false]
          obtain ⟨a, ha⟩ := m.2
          have ha1 : a ≠ 1 := fun h ↦ hm1 (Subtype.ext (by rw [← ha, h, map_one]; rfl))
          rw [← ha, widetildeRho_inl]
          exact widetildeRhoA_image_setIA_subset_setCA ha1 ⟨x, setCB_subset_setIA hx, rfl⟩
        · rw [Monoid.CoprodI.NeWord.prod_singleton, coprodRangeEquiv_symm_of_true]
          obtain ⟨b, hb⟩ := m.2
          have hb1 : b ≠ 1 := fun h ↦ hm1 (Subtype.ext (by rw [← hb, h, map_one]; rfl))
          rw [← hb, widetildeRho_inr]
          refine ⟨widetildeRhoB_image_setIB_subset_setCB hb1 ⟨x, setCA_subset_setIB hx, rfl⟩, ?_⟩
          intro heq
          have hx_half : x = 1 / 2 := (widetildeRhoB B b).injective
            (heq.trans (widetildeRhoB_apply_one_half b).symm)
          exact one_half_notMem_setCA (hx_half ▸ hx)
      | @append i' j' k' l' w₁ hjk w₂ ih₁ ih₂ =>
        intro x hx
        rw [Monoid.CoprodI.NeWord.append_prod, map_mul, map_mul, RelIso.mul_apply]
        exact ih₁ (hQR hjk (ih₂ hx))
    have hhalf : ∀ {i j : Bool} (nw : Monoid.CoprodI.NeWord (CoprodRangeFamily A B) i j),
        (i = true ∧ (coprodRangeEquiv (A := A) (B := B)).symm nw.prod ∈
          (Monoid.Coprod.inr (M := A) (N := B)).range) ∨
        widetildeRho A B ((coprodRangeEquiv (A := A) (B := B)).symm nw.prod) (1 / 2) ∈ Q i := by
      intro i j nw
      induction nw with
      | @singleton b m hm1 =>
        cases b
        · exact Or.inr (hstep (Monoid.CoprodI.NeWord.singleton m hm1) one_half_mem_setCB)
        · rw [Monoid.CoprodI.NeWord.prod_singleton, coprodRangeEquiv_symm_of_true]
          exact Or.inl ⟨rfl, m.2⟩
      | @append i' j' k' l' w₁ hjk w₂ ih₁ ih₂ =>
        rw [Monoid.CoprodI.NeWord.append_prod, map_mul, map_mul, RelIso.mul_apply]
        rcases ih₂ with ⟨rfl, ⟨b, hb⟩⟩ | hmem₂
        · have hj' : j' = false := by cases j' <;> [rfl; exact absurd rfl hjk]
          subst hj'
          rw [← hb, widetildeRho_inr, widetildeRhoB_apply_one_half]
          exact Or.inr (hstep w₁ one_half_mem_setCB)
        · exact Or.inr (hstep w₁ (hQR hjk hmem₂))
    obtain ⟨i, j, nw, hnw⟩ := exists_neWord_coprod hw1
    rcases hhalf nw with ⟨_, hrange⟩ | hmem
    · rwa [hnw] at hrange
    · rw [hnw, hfix] at hmem
      cases i
      · exact False.elim (one_half_notMem_setCA hmem)
      · exact False.elim (hmem.2 rfl)
  · rintro ⟨b, rfl⟩
    rw [widetildeRho_inr]
    exact widetildeRhoB_apply_one_half b

end ImplicitFactors

end MainPingPong

/-! ### Wandering-set freeness and empty interior of fixed points on `A ∗ B` -/

private def freePts (A B : Type*) [Group A] [Countable A] [LinearOrder A] [MulLeftStrictMono A]
    [Group B] [Countable B] [LinearOrder B] [MulLeftStrictMono B] : Set ℝ :=
  {x : ℝ | ∀ w : A ∗ B, w ≠ 1 → widetildeRho A B w x ≠ x}

section DensityAndEmptyInterior

variable {A B : Type*} [Group A] [Countable A] [LinearOrder A] [MulLeftStrictMono A]
  [Group B] [Countable B] [LinearOrder B] [MulLeftStrictMono B]

private lemma neWord_mem_setXA_or_setXB {i j : Bool}
    (nw : Monoid.CoprodI.NeWord (CoprodRangeFamily A B) i j)
    {x : ℝ} (hx : x ∈ (Bool.rec setIA setIB j : Set ℝ)) :
    widetildeRho A B ((coprodRangeEquiv (A := A) (B := B)).symm nw.prod) x ∈
      (Bool.rec (setXA A) (setXB B) i : Set ℝ) := by
  induction nw generalizing x with
  | @singleton b m hm1 =>
    cases b
    · rw [Monoid.CoprodI.NeWord.prod_singleton, coprodRangeEquiv_symm_of_false]
      obtain ⟨a, ha⟩ := m.2
      have ha1 : a ≠ 1 := fun h ↦ hm1 (Subtype.ext (by rw [← ha, h, map_one]; rfl))
      rw [← ha, widetildeRho_inl]
      exact (mem_setXA_iff A _).mpr ⟨a, ha1, x, hx, rfl⟩
    · rw [Monoid.CoprodI.NeWord.prod_singleton, coprodRangeEquiv_symm_of_true]
      obtain ⟨b, hb⟩ := m.2
      have hb1 : b ≠ 1 := fun h ↦ hm1 (Subtype.ext (by rw [← hb, h, map_one]; rfl))
      rw [← hb, widetildeRho_inr]
      exact (mem_setXB_iff B _).mpr ⟨b, hb1, x, hx, rfl⟩
  | @append i' j' k' l' w₁ hjk w₂ ih₁ ih₂ =>
    rw [Monoid.CoprodI.NeWord.append_prod, map_mul, map_mul, RelIso.mul_apply]
    have hy := ih₂ hx
    refine ih₁ ?_
    cases j' <;> cases k'
    · exact absurd rfl hjk
    · exact setCB_subset_setIA (setXB_subset_setCB hy)
    · exact setCA_subset_setIB (setXA_subset_setCA hy)
    · exact absurd rfl hjk

private lemma setUA_disjoint_setXA_union_setXB :
    Disjoint (setUA A) (setXA A ∪ setXB B) := by
  rw [Set.disjoint_left]
  rintro x hxUA (hxXA | hxXB)
  · obtain ⟨_, -, -, hnot⟩ := (mem_setUA_iff A x).mp hxUA
    exact hnot (subset_closure hxXA)
  · exact Set.disjoint_left.mp disjoint_setCA_setCB (setUA_subset_setCA hxUA)
      (setXB_subset_setCB hxXB)

private lemma setUB_disjoint_setXA_union_setXB :
    Disjoint (setUB B) (setXA A ∪ setXB B) := by
  rw [Set.disjoint_left]
  rintro x hxUB (hxXA | hxXB)
  · exact Set.disjoint_right.mp disjoint_setCA_setCB (setUB_subset_setCB hxUB)
      (setXA_subset_setCA hxXA)
  · obtain ⟨_, -, -, hnot⟩ := (mem_setUB_iff B x).mp hxUB
    exact hnot (subset_closure hxXB)

/-- Every point of `setUA A` is moved by every nontrivial `w : A ∗ B`. -/
theorem widetildeRho_ne_of_mem_setUA {w : A ∗ B} (hw : w ≠ 1) {x : ℝ} (hx : x ∈ setUA A) :
    widetildeRho A B w x ≠ x := by
  have hnw_prop : ∀ {i j : Bool} (nw : Monoid.CoprodI.NeWord (CoprodRangeFamily A B) i j)
      {y : ℝ}, y ∈ setUA A →
      (i = false ∧ j = false ∧ ∃ a : A, a ≠ 1 ∧
        (coprodRangeEquiv (A := A) (B := B)).symm nw.prod = Monoid.Coprod.inl a) ∨
      widetildeRho A B ((coprodRangeEquiv (A := A) (B := B)).symm nw.prod) y ∈
        (Bool.rec (setXA A) (setXB B) i : Set ℝ) := by
    intro i j nw
    induction nw with
    | @singleton b m hm1 =>
      intro y hy
      cases b
      · rw [Monoid.CoprodI.NeWord.prod_singleton, coprodRangeEquiv_symm_of_false]
        obtain ⟨a, ha⟩ := m.2
        exact Or.inl ⟨rfl, rfl, a, fun h ↦ hm1 (Subtype.ext (by rw [← ha, h, map_one]; rfl)),
          ha.symm⟩
      · exact Or.inr (neWord_mem_setXA_or_setXB (Monoid.CoprodI.NeWord.singleton m hm1)
          (setCA_subset_setIB (setUA_subset_setCA hy)))
    | @append i' j' k' l' w₁ hjk w₂ ih₁ ih₂ =>
      intro y hy
      rcases ih₂ hy with ⟨rfl, rfl, a₂, _, ha₂⟩ | hmem₂
      · rw [Monoid.CoprodI.NeWord.append_prod, map_mul, map_mul, RelIso.mul_apply, ha₂,
          widetildeRho_inl]
        rcases ih₁ (widetildeRhoA_mem_setUA a₂ hy) with ⟨_, rfl, _⟩ | hmem₁
        · exact absurd rfl hjk
        · exact Or.inr hmem₁
      · rw [Monoid.CoprodI.NeWord.append_prod, map_mul, map_mul, RelIso.mul_apply]
        refine Or.inr (neWord_mem_setXA_or_setXB w₁ ?_)
        cases j' <;> cases k'
        · exact absurd rfl hjk
        · exact setCB_subset_setIA (setXB_subset_setCB hmem₂)
        · exact setCA_subset_setIB (setXA_subset_setCA hmem₂)
        · exact absurd rfl hjk
  obtain ⟨i, j, nw, hnw⟩ := exists_neWord_coprod hw
  rcases hnw_prop nw hx with ⟨_, _, a, ha, ha_eq⟩ | hmem
  · rw [hnw] at ha_eq
    rw [ha_eq, widetildeRho_inl]
    exact widetildeRhoA_ne_of_mem_setUA ha hx
  · rw [hnw] at hmem
    have hmem_union : widetildeRho A B w x ∈ setXA A ∪ setXB B := by
      cases i <;> [exact Or.inl hmem; exact Or.inr hmem]
    intro heq
    rw [heq] at hmem_union
    exact Set.disjoint_left.mp setUA_disjoint_setXA_union_setXB hx hmem_union

/-- Every point of `setUA A` has a free orbit under `widetildeRho A B`. -/
theorem widetildeRho_free_orbit_of_mem_setUA {x : ℝ} (hx : x ∈ setUA A) :
    Injective (fun w : A ∗ B ↦ widetildeRho A B w x) := by
  intro w₁ w₂ h
  dsimp only at h
  by_contra hne
  have hinv : w₁⁻¹ * w₂ ≠ 1 := inv_mul_eq_one.not.mpr hne
  refine widetildeRho_ne_of_mem_setUA hinv hx ?_
  rw [map_mul, map_inv, RelIso.mul_apply]
  change (widetildeRho A B w₁).symm (widetildeRho A B w₂ x) = x
  rw [← h]
  exact (widetildeRho A B w₁).symm_apply_apply x

/-- Every point of `setUB B` is moved by every nontrivial `w : A ∗ B`. -/
theorem widetildeRho_ne_of_mem_setUB {w : A ∗ B} (hw : w ≠ 1) {x : ℝ} (hx : x ∈ setUB B) :
    widetildeRho A B w x ≠ x := by
  have hnw_prop : ∀ {i j : Bool} (nw : Monoid.CoprodI.NeWord (CoprodRangeFamily A B) i j)
      {y : ℝ}, y ∈ setUB B →
      (i = true ∧ j = true ∧ ∃ b : B, b ≠ 1 ∧
        (coprodRangeEquiv (A := A) (B := B)).symm nw.prod = Monoid.Coprod.inr b) ∨
      widetildeRho A B ((coprodRangeEquiv (A := A) (B := B)).symm nw.prod) y ∈
        (Bool.rec (setXA A) (setXB B) i : Set ℝ) := by
    intro i j nw
    induction nw with
    | @singleton b m hm1 =>
      intro y hy
      cases b
      · exact Or.inr (neWord_mem_setXA_or_setXB (Monoid.CoprodI.NeWord.singleton m hm1)
          (setCB_subset_setIA (setUB_subset_setCB hy)))
      · rw [Monoid.CoprodI.NeWord.prod_singleton, coprodRangeEquiv_symm_of_true]
        obtain ⟨b, hb⟩ := m.2
        exact Or.inl ⟨rfl, rfl, b, fun h ↦ hm1 (Subtype.ext (by rw [← hb, h, map_one]; rfl)),
          hb.symm⟩
    | @append i' j' k' l' w₁ hjk w₂ ih₁ ih₂ =>
      intro y hy
      rcases ih₂ hy with ⟨rfl, rfl, b₂, _, hb₂⟩ | hmem₂
      · rw [Monoid.CoprodI.NeWord.append_prod, map_mul, map_mul, RelIso.mul_apply, hb₂,
          widetildeRho_inr]
        rcases ih₁ (widetildeRhoB_mem_setUB b₂ hy) with ⟨_, rfl, _⟩ | hmem₁
        · exact absurd rfl hjk
        · exact Or.inr hmem₁
      · rw [Monoid.CoprodI.NeWord.append_prod, map_mul, map_mul, RelIso.mul_apply]
        refine Or.inr (neWord_mem_setXA_or_setXB w₁ ?_)
        cases j' <;> cases k'
        · exact absurd rfl hjk
        · exact setCB_subset_setIA (setXB_subset_setCB hmem₂)
        · exact setCA_subset_setIB (setXA_subset_setCA hmem₂)
        · exact absurd rfl hjk
  obtain ⟨i, j, nw, hnw⟩ := exists_neWord_coprod hw
  rcases hnw_prop nw hx with ⟨_, _, b, hb, hb_eq⟩ | hmem
  · rw [hnw] at hb_eq
    rw [hb_eq, widetildeRho_inr]
    exact widetildeRhoB_ne_of_mem_setUB hb hx
  · rw [hnw] at hmem
    have hmem_union : widetildeRho A B w x ∈ setXA A ∪ setXB B := by
      cases i <;> [exact Or.inl hmem; exact Or.inr hmem]
    intro heq
    rw [heq] at hmem_union
    exact Set.disjoint_left.mp setUB_disjoint_setXA_union_setXB hx hmem_union

/-- Every point of `setUB B` has a free orbit under `widetildeRho A B`. -/
theorem widetildeRho_free_orbit_of_mem_setUB {x : ℝ} (hx : x ∈ setUB B) :
    Injective (fun w : A ∗ B ↦ widetildeRho A B w x) := by
  intro w₁ w₂ h
  dsimp only at h
  by_contra hne
  have hinv : w₁⁻¹ * w₂ ≠ 1 := inv_mul_eq_one.not.mpr hne
  refine widetildeRho_ne_of_mem_setUB hinv hx ?_
  rw [map_mul, map_inv, RelIso.mul_apply]
  change (widetildeRho A B w₁).symm (widetildeRho A B w₂ x) = x
  rw [← h]
  exact (widetildeRho A B w₁).symm_apply_apply x

private lemma freePts_invariant (g : A ∗ B) {x : ℝ} (hx : x ∈ freePts A B) :
    widetildeRho A B g x ∈ freePts A B := by
  intro w hw heq
  have hconj_ne : g⁻¹ * w * g ≠ 1 := by
    intro hc
    apply hw
    calc
      w = g * (g⁻¹ * w * g) * g⁻¹ := by group
      _ = 1 := by rw [hc]; group
  refine hx (g⁻¹ * w * g) hconj_ne ?_
  rw [map_mul, map_mul, map_inv, RelIso.mul_apply, RelIso.mul_apply]
  change (widetildeRho A B g).symm (widetildeRho A B w (widetildeRho A B g x)) = x
  rw [heq]
  exact (widetildeRho A B g).symm_apply_apply x

private lemma setI_subset_freePts : setI ⊆ freePts A B :=
  fun _ hx w hw ↦ mt (widetildeRho_eq_self_iff_eq_one_of_mem_setI hx w).mp hw

private lemma setUA_subset_freePts : setUA A ⊆ freePts A B :=
  fun _ hx _ hw ↦ widetildeRho_ne_of_mem_setUA hw hx

private lemma setUB_subset_freePts : setUB B ⊆ freePts A B :=
  fun _ hx _ hw ↦ widetildeRho_ne_of_mem_setUB hw hx

private lemma orderIso_image_Ioo (f : ℝ ≃o ℝ) (p q : ℝ) :
    f '' Set.Ioo p q = Set.Ioo (f p) (f q) := by
  ext y
  refine ⟨fun ⟨x, ⟨h1, h2⟩, hxy⟩ ↦ hxy ▸ ⟨f.strictMono h1, f.strictMono h2⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
  refine ⟨f.symm y, ⟨?_, ?_⟩, f.apply_symm_apply y⟩
  · simpa using f.symm.strictMono h1
  · simpa using f.symm.strictMono h2

private lemma endpoints_of_Ioo_disjoint_collars {α β L₁ L₂ R₁ R₂ : ℝ}
    (hL : L₁ < L₂) (hR : R₁ < R₂)
    (hinter : (Set.Ioo α β ∩ Set.Ioo L₁ R₂).Nonempty)
    (hdisjL : Disjoint (Set.Ioo α β) (Set.Ioo L₁ L₂))
    (hdisjR : Disjoint (Set.Ioo α β) (Set.Ioo R₁ R₂)) :
    L₂ ≤ α ∧ β ≤ R₁ := by
  obtain ⟨z, ⟨hzα, hzβ⟩, ⟨hzL₁, hzR₂⟩⟩ := hinter
  have hz_ge : L₂ ≤ z := not_lt.mp fun hlt ↦
    Set.disjoint_left.mp hdisjL ⟨hzα, hzβ⟩ ⟨hzL₁, hlt⟩
  have hz_le : z ≤ R₁ := not_lt.mp fun hlt ↦
    Set.disjoint_left.mp hdisjR ⟨hzα, hzβ⟩ ⟨hlt, hzR₂⟩
  refine ⟨not_lt.mp fun hαL₂ ↦ ?_, not_lt.mp fun hR₁β ↦ ?_⟩
  · let m := (max α L₁ + L₂) / 2
    have hmax : max α L₁ < L₂ := max_lt hαL₂ hL
    have hm_αβ : m ∈ Set.Ioo α β :=
      ⟨(le_max_left α L₁).trans_lt (by dsimp [m]; linarith), by dsimp [m]; linarith⟩
    have hm_L : m ∈ Set.Ioo L₁ L₂ :=
      ⟨(le_max_right α L₁).trans_lt (by dsimp [m]; linarith), by dsimp [m]; linarith⟩
    exact Set.disjoint_left.mp hdisjL hm_αβ hm_L
  · let m := (R₁ + min β R₂) / 2
    have hmin : R₁ < min β R₂ := lt_min hR₁β hR
    have hm_αβ : m ∈ Set.Ioo α β :=
      ⟨by dsimp [m]; linarith, (by dsimp [m]; linarith : m < min β R₂).trans_le (min_le_left β R₂)⟩
    have hm_R : m ∈ Set.Ioo R₁ R₂ :=
      ⟨by dsimp [m]; linarith,
        (by dsimp [m]; linarith : m < min β R₂).trans_le (min_le_right β R₂)⟩
    exact Set.disjoint_left.mp hdisjR hm_αβ hm_R

private lemma exists_punctured_point_in_Ioo {α β c : ℝ} (hαβ : α < β) :
    ∃ m ∈ Set.Ioo α β, m ≠ c := by
  by_cases hc : α < c
  · refine ⟨(α + min β c) / 2, ⟨?_, ?_⟩, ?_⟩
    · have hmin : α < min β c := lt_min hαβ hc
      linarith
    · linarith [min_le_left β c]
    · have hmin : α < min β c := lt_min hαβ hc
      linarith [min_le_right β c]
  · refine ⟨(α + β) / 2, ⟨by linarith, by linarith⟩, by linarith⟩

private lemma shrink_disjoint_freePts {α β : ℝ} (hαβ : α < β)
    (hdisj : Disjoint (Set.Ioo α β) (freePts A B))
    (hcomp : (∃ j : ℤ, (j : ℝ) - 1 / 5 ≤ α ∧ β ≤ (j : ℝ) + 1 / 5) ∨
      (∃ j : ℤ, (j : ℝ) + 3 / 10 ≤ α ∧ β ≤ (j : ℝ) + 7 / 10)) :
    ∃ α' β' : ℝ, α' < β' ∧ Disjoint (Set.Ioo α' β') (freePts A B) ∧
      ((∃ k : ℤ, (k : ℝ) - 1 / 5 ≤ α' ∧ β' ≤ (k : ℝ) + 1 / 5) ∨
        (∃ k : ℤ, (k : ℝ) + 3 / 10 ≤ α' ∧ β' ≤ (k : ℝ) + 7 / 10)) ∧
      3 * (β - α) ≤ β' - α' := by
  rcases hcomp with ⟨j, hjL, hjR⟩ | ⟨j, hjL, hjR⟩
  · obtain ⟨m, hm_αβ, hm_ne⟩ := exists_punctured_point_in_Ioo (c := (j : ℝ)) hαβ
    have hm_not_UA : m ∉ setUA A :=
      fun hm ↦ Set.disjoint_left.mp hdisj hm_αβ (setUA_subset_freePts hm)
    have hm_cl : m ∈ closure (setXA A) := by
      by_contra hm_ncl
      exact hm_not_UA ((mem_setUA_iff A m).mpr
        ⟨j, ⟨by linarith [hm_αβ.1], by linarith [hm_αβ.2]⟩, hm_ne, hm_ncl⟩)
    obtain ⟨z, hz_αβ, hz_XA⟩ := mem_closure_iff.mp hm_cl (Set.Ioo α β) isOpen_Ioo hm_αβ
    obtain ⟨a, ha, y, hy_IA, rfl⟩ := (mem_setXA_iff A z).mp hz_XA
    obtain ⟨k, hy_k⟩ := (mem_setIA_iff y).mp hy_IA
    rw [mem_intervalIA_iff] at hy_k
    let f : ℝ ≃o ℝ := widetildeRhoA A a
    have hf_eq : f = widetildeRho A B (Monoid.Coprod.inl a) := (widetildeRho_inl a).symm
    let p₁ : ℝ := (k : ℝ) + 1 / 5
    let p₂ : ℝ := (k : ℝ) + 3 / 10
    let p₃ : ℝ := (k : ℝ) + 7 / 10
    let p₄ : ℝ := (k : ℝ) + 4 / 5
    have hcolL : Set.Ioo (f p₁) (f p₂) ⊆ freePts A B := by
      rw [← orderIso_image_Ioo, hf_eq]
      rintro _ ⟨x, hx, rfl⟩
      refine freePts_invariant _ (setI_subset_freePts ?_)
      rw [mem_setI_iff]
      refine ⟨?_, ?_⟩
      · exact (mem_setIA_iff x).mpr
          ⟨k, (mem_intervalIA_iff k x).mpr ⟨hx.1, by dsimp [p₂] at hx; linarith [hx.2]⟩⟩
      · refine (mem_setIB_iff x).mpr ⟨k - 1, (mem_intervalIB_iff (k - 1) x).mpr ?_⟩
        push_cast
        dsimp [p₁, p₂] at hx
        exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hcolR : Set.Ioo (f p₃) (f p₄) ⊆ freePts A B := by
      rw [← orderIso_image_Ioo, hf_eq]
      rintro _ ⟨x, hx, rfl⟩
      refine freePts_invariant _ (setI_subset_freePts ?_)
      rw [mem_setI_iff]
      refine ⟨?_, ?_⟩
      · exact (mem_setIA_iff x).mpr
          ⟨k, (mem_intervalIA_iff k x).mpr ⟨by dsimp [p₃] at hx; linarith [hx.1], hx.2⟩⟩
      · refine (mem_setIB_iff x).mpr ⟨k, (mem_intervalIB_iff k x).mpr ?_⟩
        dsimp [p₃, p₄] at hx
        exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hinter : (Set.Ioo α β ∩ Set.Ioo (f p₁) (f p₄)).Nonempty :=
      ⟨f y, hz_αβ, f.strictMono hy_k.1, f.strictMono hy_k.2⟩
    obtain ⟨hfp₂_le, hle_fp₃⟩ := endpoints_of_Ioo_disjoint_collars
      (f.strictMono (by dsimp [p₁, p₂]; linarith))
      (f.strictMono (by dsimp [p₃, p₄]; linarith))
      hinter (hdisj.mono_right hcolL) (hdisj.mono_right hcolR)
    let α' : ℝ := f.symm α
    let β' : ℝ := f.symm β
    have hα'β' : α' < β' := f.symm.strictMono hαβ
    have hp₂α' : p₂ ≤ α' := by simpa [α'] using f.symm.monotone hfp₂_le
    have hβ'p₃ : β' ≤ p₃ := by simpa [β'] using f.symm.monotone hle_fp₃
    refine ⟨α', β', hα'β', ?_, Or.inr ⟨k, hp₂α', hβ'p₃⟩, ?_⟩
    · rw [Set.disjoint_left]
      intro y hy hy_free
      have hfy_αβ : f y ∈ Set.Ioo α β := by
        have h1 : f α' < f y := f.strictMono hy.1
        have h2 : f y < f β' := f.strictMono hy.2
        simpa [α', β'] using And.intro h1 h2
      have hfy_free : f y ∈ freePts A B := by
        rw [hf_eq]; exact freePts_invariant _ hy_free
      exact Set.disjoint_left.mp hdisj hfy_αβ hfy_free
    · have hslope := widetildeRhoA_sub_le_one_third_on_compCB ha k
        ((mem_compCB_iff k α').mpr ⟨hp₂α', hβ'p₃.trans' hα'β'.le⟩)
        ((mem_compCB_iff k β').mpr ⟨hp₂α'.trans hα'β'.le, hβ'p₃⟩) hα'β'.le
      have hfα' : widetildeRhoA A a α' = α := f.apply_symm_apply α
      have hfβ' : widetildeRhoA A a β' = β := f.apply_symm_apply β
      rw [hfα', hfβ'] at hslope
      linarith [hslope.2]
  · obtain ⟨m, hm_αβ, hm_ne⟩ := exists_punctured_point_in_Ioo (c := (j : ℝ) + 1 / 2) hαβ
    have hm_not_UB : m ∉ setUB B :=
      fun hm ↦ Set.disjoint_left.mp hdisj hm_αβ (setUB_subset_freePts hm)
    have hm_cl : m ∈ closure (setXB B) := by
      by_contra hm_ncl
      exact hm_not_UB ((mem_setUB_iff B m).mpr
        ⟨j, ⟨by linarith [hm_αβ.1], by linarith [hm_αβ.2]⟩, hm_ne, hm_ncl⟩)
    obtain ⟨z, hz_αβ, hz_XB⟩ := mem_closure_iff.mp hm_cl (Set.Ioo α β) isOpen_Ioo hm_αβ
    obtain ⟨b, hb, y, hy_IB, rfl⟩ := (mem_setXB_iff B z).mp hz_XB
    obtain ⟨k, hy_k⟩ := (mem_setIB_iff y).mp hy_IB
    rw [mem_intervalIB_iff] at hy_k
    let g : ℝ ≃o ℝ := widetildeRhoB B b
    have hg_eq : g = widetildeRho A B (Monoid.Coprod.inr b) := (widetildeRho_inr b).symm
    let q₁ : ℝ := (k : ℝ) + 7 / 10
    let q₂ : ℝ := (k : ℝ) + 4 / 5
    let q₃ : ℝ := (k : ℝ) + 6 / 5
    let q₄ : ℝ := (k : ℝ) + 13 / 10
    have hcolL : Set.Ioo (g q₁) (g q₂) ⊆ freePts A B := by
      rw [← orderIso_image_Ioo, hg_eq]
      rintro _ ⟨x, hx, rfl⟩
      refine freePts_invariant _ (setI_subset_freePts ?_)
      rw [mem_setI_iff]
      refine ⟨?_, ?_⟩
      · refine (mem_setIA_iff x).mpr ⟨k, (mem_intervalIA_iff k x).mpr ?_⟩
        dsimp [q₁, q₂] at hx
        exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
      · exact (mem_setIB_iff x).mpr
          ⟨k, (mem_intervalIB_iff k x).mpr ⟨hx.1, by dsimp [q₂] at hx; linarith [hx.2]⟩⟩
    have hcolR : Set.Ioo (g q₃) (g q₄) ⊆ freePts A B := by
      rw [← orderIso_image_Ioo, hg_eq]
      rintro _ ⟨x, hx, rfl⟩
      refine freePts_invariant _ (setI_subset_freePts ?_)
      rw [mem_setI_iff]
      refine ⟨?_, ?_⟩
      · refine (mem_setIA_iff x).mpr ⟨k + 1, (mem_intervalIA_iff (k + 1) x).mpr ?_⟩
        push_cast
        dsimp [q₃, q₄] at hx
        exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
      · exact (mem_setIB_iff x).mpr
          ⟨k, (mem_intervalIB_iff k x).mpr ⟨by dsimp [q₃] at hx; linarith [hx.1], hx.2⟩⟩
    have hinter : (Set.Ioo α β ∩ Set.Ioo (g q₁) (g q₄)).Nonempty :=
      ⟨g y, hz_αβ, g.strictMono hy_k.1, g.strictMono hy_k.2⟩
    obtain ⟨hgq₂_le, hle_gq₃⟩ := endpoints_of_Ioo_disjoint_collars
      (g.strictMono (by dsimp [q₁, q₂]; linarith))
      (g.strictMono (by dsimp [q₃, q₄]; linarith))
      hinter (hdisj.mono_right hcolL) (hdisj.mono_right hcolR)
    let α' : ℝ := g.symm α
    let β' : ℝ := g.symm β
    have hα'β' : α' < β' := g.symm.strictMono hαβ
    have hq₂α' : q₂ ≤ α' := by simpa [α'] using g.symm.monotone hgq₂_le
    have hβ'q₃ : β' ≤ q₃ := by simpa [β'] using g.symm.monotone hle_gq₃
    refine ⟨α', β', hα'β', ?_, Or.inl ⟨k + 1, ?_, ?_⟩, ?_⟩
    · rw [Set.disjoint_left]
      intro y hy hy_free
      have hgy_αβ : g y ∈ Set.Ioo α β := by
        have h1 : g α' < g y := g.strictMono hy.1
        have h2 : g y < g β' := g.strictMono hy.2
        simpa [α', β'] using And.intro h1 h2
      have hgy_free : g y ∈ freePts A B := by
        rw [hg_eq]; exact freePts_invariant _ hy_free
      exact Set.disjoint_left.mp hdisj hgy_αβ hgy_free
    · push_cast; dsimp [q₂] at hq₂α'; linarith
    · push_cast; dsimp [q₃] at hβ'q₃; linarith
    · have hα'_mem : α' ∈ compCA (k + 1) := by
        rw [mem_compCA_iff]; push_cast
        dsimp [q₂, q₃] at hq₂α' hβ'q₃
        exact ⟨by linarith, by linarith [hα'β'.le]⟩
      have hβ'_mem : β' ∈ compCA (k + 1) := by
        rw [mem_compCA_iff]; push_cast
        dsimp [q₂, q₃] at hq₂α' hβ'q₃
        exact ⟨by linarith [hα'β'.le], by linarith⟩
      have hslope := widetildeRhoB_sub_le_one_third_on_compCA hb k hα'_mem hβ'_mem hα'β'.le
      have hgα' : widetildeRhoB B b α' = α := g.apply_symm_apply α
      have hgβ' : widetildeRhoB B b β' = β := g.apply_symm_apply β
      rw [hgα', hgβ'] at hslope
      linarith [hslope.2]

private lemma exists_sub_Ioo_in_Icc {u v L R : ℝ} (hLR : L < R)
    (hm_uv : (u + v) / 2 ∈ Set.Ioo u v) (hm_LR : (u + v) / 2 ∈ Set.Icc L R) :
    ∃ α₀ β₀ : ℝ, α₀ < β₀ ∧ Set.Ioo α₀ β₀ ⊆ Set.Ioo u v ∧ L ≤ α₀ ∧ β₀ ≤ R := by
  let m := (u + v) / 2
  by_cases hLm : L < m
  · refine ⟨max u L, m, max_lt hm_uv.1 hLm, ?_, le_max_right u L, hm_LR.2⟩
    intro x hx
    exact ⟨(le_max_left u L).trans_lt hx.1, hx.2.trans hm_uv.2⟩
  · have hm_eq : m = L := le_antisymm (not_lt.mp hLm) hm_LR.1
    refine ⟨m, min v R, lt_min hm_uv.2 (hm_eq ▸ hLR), ?_, hm_LR.1, min_le_right v R⟩
    intro x hx
    exact ⟨hm_uv.1.trans hx.1, hx.2.trans_le (min_le_left v R)⟩

/-- **Density of simultaneous free-orbit points**: every nonempty open interval `(u, v)` in `ℝ`
contains a point `x` moved by every nontrivial element of `A ∗ B`. -/
theorem exists_mem_Ioo_forall_widetildeRho_ne {u v : ℝ} (huv : u < v) :
    ∃ x ∈ Set.Ioo u v, ∀ w : A ∗ B, w ≠ 1 → widetildeRho A B w x ≠ x := by
  by_contra hno
  have hdisj_uv : Disjoint (Set.Ioo u v) (freePts A B) := by
    rw [Set.disjoint_left]
    intro x hx hx_free
    exact hno ⟨x, hx, hx_free⟩
  let m := (u + v) / 2
  have hm_uv : m ∈ Set.Ioo u v := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
  have hm_not_I : m ∉ setI :=
    fun hmI ↦ Set.disjoint_left.mp hdisj_uv hm_uv (setI_subset_freePts hmI)
  have hm_compl : m ∈ setCA ∪ setCB := by
    rw [← compl_union_setCA_setCB] at hm_not_I
    exact Set.notMem_compl_iff.mp hm_not_I
  have hinit : ∃ α₀ β₀ : ℝ, α₀ < β₀ ∧ Disjoint (Set.Ioo α₀ β₀) (freePts A B) ∧
      ((∃ j : ℤ, (j : ℝ) - 1 / 5 ≤ α₀ ∧ β₀ ≤ (j : ℝ) + 1 / 5) ∨
        (∃ j : ℤ, (j : ℝ) + 3 / 10 ≤ α₀ ∧ β₀ ≤ (j : ℝ) + 7 / 10)) := by
    rcases hm_compl with hmCA | hmCB
    · obtain ⟨j, hj⟩ := (mem_setCA_iff m).mp hmCA
      rw [mem_compCA_iff] at hj
      obtain ⟨α₀, β₀, hlt, hsub, hjL, hjR⟩ :=
        exists_sub_Ioo_in_Icc (by linarith) hm_uv hj
      exact ⟨α₀, β₀, hlt, hdisj_uv.mono_left hsub, Or.inl ⟨j, hjL, hjR⟩⟩
    · obtain ⟨j, hj⟩ := (mem_setCB_iff m).mp hmCB
      rw [mem_compCB_iff] at hj
      obtain ⟨α₀, β₀, hlt, hsub, hjL, hjR⟩ :=
        exists_sub_Ioo_in_Icc (by linarith) hm_uv hj
      exact ⟨α₀, β₀, hlt, hdisj_uv.mono_left hsub, Or.inr ⟨j, hjL, hjR⟩⟩
  obtain ⟨α₀, β₀, hα₀β₀, hdisj₀, hcomp₀⟩ := hinit
  have hind : ∀ n : ℕ, ∃ α' β' : ℝ, α' < β' ∧ Disjoint (Set.Ioo α' β') (freePts A B) ∧
      ((∃ j : ℤ, (j : ℝ) - 1 / 5 ≤ α' ∧ β' ≤ (j : ℝ) + 1 / 5) ∨
        (∃ j : ℤ, (j : ℝ) + 3 / 10 ≤ α' ∧ β' ≤ (j : ℝ) + 7 / 10)) ∧
      (3 : ℝ) ^ n * (β₀ - α₀) ≤ β' - α' := by
    intro n
    induction n with
    | zero => exact ⟨α₀, β₀, hα₀β₀, hdisj₀, hcomp₀, by simp⟩
    | succ n ih =>
      obtain ⟨αₙ, βₙ, hltₙ, hdisjₙ, hcompₙ, hpowₙ⟩ := ih
      obtain ⟨α', β', hlt', hdisj', hcomp', hstep⟩ :=
        shrink_disjoint_freePts hltₙ hdisjₙ hcompₙ
      refine ⟨α', β', hlt', hdisj', hcomp', ?_⟩
      rw [pow_succ']
      linarith
  obtain ⟨n, hn⟩ := exists_nat_gt ((2 / 5 : ℝ) / (β₀ - α₀))
  obtain ⟨αₙ, βₙ, _, _, hcompₙ, hpowₙ⟩ := hind n
  have hlen_le : βₙ - αₙ ≤ 2 / 5 := by
    rcases hcompₙ with ⟨j, hjL, hjR⟩ | ⟨j, hjL, hjR⟩ <;> linarith
  have hn_lt_pow : (n : ℝ) < (3 : ℝ) ^ n := by
    exact_mod_cast Nat.lt_pow_self (by decide : 1 < 3)
  have hδ : 0 < β₀ - α₀ := sub_pos.mpr hα₀β₀
  have hgt : 2 / 5 < (3 : ℝ) ^ n * (β₀ - α₀) :=
    (div_lt_iff₀ hδ).mp (hn.trans hn_lt_pow)
  linarith

/-- **Empty interior of fixed points (interval form)**: for any nontrivial `w : A ∗ B` and any
`u < v` in `ℝ`, there exists `x ∈ (u, v)` with `widetildeRho A B w x ≠ x`. -/
theorem exists_widetildeRho_ne_on_Ioo {w : A ∗ B} (hw : w ≠ 1) {u v : ℝ} (huv : u < v) :
    ∃ x ∈ Set.Ioo u v, widetildeRho A B w x ≠ x := by
  obtain ⟨x, hx_uv, hx_free⟩ := exists_mem_Ioo_forall_widetildeRho_ne (A := A) (B := B) huv
  exact ⟨x, hx_uv, hx_free w hw⟩

/-- **Empty interior of fixed points (topological form)**: for any nontrivial `w : A ∗ B`, the
fixed-point set `{x : ℝ | widetildeRho A B w x = x}` has empty interior in `ℝ`. -/
theorem interior_fixedPoints_widetildeRho_eq_empty {w : A ∗ B} (hw : w ≠ 1) :
    interior {x : ℝ | widetildeRho A B w x = x} = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro x hx
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  obtain ⟨y, hy_uv, hy_ne⟩ :=
    exists_widetildeRho_ne_on_Ioo hw (by linarith : x - ε / 2 < x + ε / 2)
  refine hy_ne (hball (Metric.mem_ball.mpr ?_))
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [hy_uv.1, hy_uv.2]

end DensityAndEmptyInterior

/-! ### Left-orderings of countable free products extending factor left-orders -/

section LeftOrders

variable {A B : Type*} [Group A] [Countable A] [LinearOrder A] [MulLeftStrictMono A]
  [Group B] [Countable B] [LinearOrder B] [MulLeftStrictMono B]

/-- The left-invariant linear order on `A ∗ B` induced by evaluating `widetildeRho A B` at a
ping-pong intersection point `x ∈ setI`. -/
@[instance_reducible]
noncomputable def coprodLeftOrder {x : ℝ} (hx : x ∈ setI) : LinearOrder (A ∗ B) :=
  LinearOrder.lift' (fun w : A ∗ B ↦ widetildeRho A B w x)
    (widetildeRho_free_orbit_of_mem_setI hx)

/-- Strict inequality in `coprodLeftOrder hx` is strict comparison of orbits of `x`. -/
theorem coprodLeftOrder_lt_iff {x : ℝ} (hx : x ∈ setI) (w₁ w₂ : A ∗ B) :
    (coprodLeftOrder (A := A) (B := B) hx).lt w₁ w₂ ↔
      widetildeRho A B w₁ x < widetildeRho A B w₂ x := by
  rfl

/-- Weak inequality in `coprodLeftOrder hx` is weak comparison of orbits of `x`. -/
theorem coprodLeftOrder_le_iff {x : ℝ} (hx : x ∈ setI) (w₁ w₂ : A ∗ B) :
    (coprodLeftOrder (A := A) (B := B) hx).le w₁ w₂ ↔
      widetildeRho A B w₁ x ≤ widetildeRho A B w₂ x := by
  rfl

/-- `coprodLeftOrder hx` is strictly invariant under left multiplication on `A ∗ B`. -/
theorem coprodLeftOrder_mulLeftStrictMono {x : ℝ} (hx : x ∈ setI) :
    @MulLeftStrictMono (A ∗ B) _ (coprodLeftOrder (A := A) (B := B) hx).toLT :=
  ⟨fun w w₁ w₂ hlt ↦ by
    change widetildeRho A B (w * w₁) x < widetildeRho A B (w * w₂) x
    rw [map_mul, map_mul, RelIso.mul_apply, RelIso.mul_apply]
    exact (widetildeRho A B w).strictMono hlt⟩

private lemma widetildeRhoA_strictMono_orbit {x : ℝ} (hx : x ∈ setIA) :
    StrictMono (fun a : A ↦ widetildeRhoA A a x) := by
  intro a₁ a₂ hlt
  have h1 : 1 < a₁⁻¹ * a₂ := by simpa using mul_lt_mul_right hlt a₁⁻¹
  have h2 := (one_lt_iff_lt_widetildeRhoA (a₁⁻¹ * a₂) hx).mp h1
  have h3 := (widetildeRhoA A a₁).strictMono h2
  have hmul : widetildeRhoA A a₁ (widetildeRhoA A (a₁⁻¹ * a₂) x) = widetildeRhoA A a₂ x := by
    change (widetildeRhoA A a₁ * widetildeRhoA A (a₁⁻¹ * a₂)) x = widetildeRhoA A a₂ x
    rw [← map_mul, mul_inv_cancel_left]
  rwa [hmul] at h3

private lemma widetildeRhoB_strictMono_orbit {x : ℝ} (hx : x ∈ setIB) :
    StrictMono (fun b : B ↦ widetildeRhoB B b x) := by
  intro b₁ b₂ hlt
  have h1 : 1 < b₁⁻¹ * b₂ := by simpa using mul_lt_mul_right hlt b₁⁻¹
  have h2 := (one_lt_iff_lt_widetildeRhoB (b₁⁻¹ * b₂) hx).mp h1
  have h3 := (widetildeRhoB B b₁).strictMono h2
  have hmul : widetildeRhoB B b₁ (widetildeRhoB B (b₁⁻¹ * b₂) x) = widetildeRhoB B b₂ x := by
    change (widetildeRhoB B b₁ * widetildeRhoB B (b₁⁻¹ * b₂)) x = widetildeRhoB B b₂ x
    rw [← map_mul, mul_inv_cancel_left]
  rwa [hmul] at h3

/-- `coprodLeftOrder hx` strictly extends the left order on `A` along `Monoid.Coprod.inl`. -/
theorem coprodLeftOrder_inl_lt_iff {x : ℝ} (hx : x ∈ setI) (a₁ a₂ : A) :
    (coprodLeftOrder (A := A) (B := B) hx).lt (Monoid.Coprod.inl a₁) (Monoid.Coprod.inl a₂) ↔
      a₁ < a₂ := by
  rw [coprodLeftOrder_lt_iff, widetildeRho_inl, widetildeRho_inl]
  exact (widetildeRhoA_strictMono_orbit ((mem_setI_iff x).mp hx).1).lt_iff_lt

/-- `coprodLeftOrder hx` extends the weak left order on `A` along `Monoid.Coprod.inl`. -/
theorem coprodLeftOrder_inl_le_iff {x : ℝ} (hx : x ∈ setI) (a₁ a₂ : A) :
    (coprodLeftOrder (A := A) (B := B) hx).le (Monoid.Coprod.inl a₁) (Monoid.Coprod.inl a₂) ↔
      a₁ ≤ a₂ := by
  rw [coprodLeftOrder_le_iff, widetildeRho_inl, widetildeRho_inl]
  exact (widetildeRhoA_strictMono_orbit ((mem_setI_iff x).mp hx).1).le_iff_le

/-- `coprodLeftOrder hx` strictly extends the left order on `B` along `Monoid.Coprod.inr`. -/
theorem coprodLeftOrder_inr_lt_iff {x : ℝ} (hx : x ∈ setI) (b₁ b₂ : B) :
    (coprodLeftOrder (A := A) (B := B) hx).lt (Monoid.Coprod.inr b₁) (Monoid.Coprod.inr b₂) ↔
      b₁ < b₂ := by
  rw [coprodLeftOrder_lt_iff, widetildeRho_inr, widetildeRho_inr]
  exact (widetildeRhoB_strictMono_orbit ((mem_setI_iff x).mp hx).2).lt_iff_lt

/-- `coprodLeftOrder hx` extends the weak left order on `B` along `Monoid.Coprod.inr`. -/
theorem coprodLeftOrder_inr_le_iff {x : ℝ} (hx : x ∈ setI) (b₁ b₂ : B) :
    (coprodLeftOrder (A := A) (B := B) hx).le (Monoid.Coprod.inr b₁) (Monoid.Coprod.inr b₂) ↔
      b₁ ≤ b₂ := by
  rw [coprodLeftOrder_le_iff, widetildeRho_inr, widetildeRho_inr]
  exact (widetildeRhoB_strictMono_orbit ((mem_setI_iff x).mp hx).2).le_iff_le

/-- **Extension of left-orderings to countable free products**: if `(A, ≤)` and `(B, ≤)` are
countable left-ordered groups, then `A ∗ B` admits a left-invariant linear order extending the
orders on both `A` and `B`. -/
theorem exists_leftOrder_coprod_extending :
    ∃ l : LinearOrder (A ∗ B), @MulLeftStrictMono (A ∗ B) _ l.toLT ∧
      (∀ a₁ a₂ : A, l.le (Monoid.Coprod.inl a₁) (Monoid.Coprod.inl a₂) ↔ a₁ ≤ a₂) ∧
      (∀ b₁ b₂ : B, l.le (Monoid.Coprod.inr b₁) (Monoid.Coprod.inr b₂) ↔ b₁ ≤ b₂) :=
  ⟨coprodLeftOrder one_fourth_mem_setI,
   coprodLeftOrder_mulLeftStrictMono one_fourth_mem_setI,
   coprodLeftOrder_inl_le_iff one_fourth_mem_setI,
   coprodLeftOrder_inr_le_iff one_fourth_mem_setI⟩

end LeftOrders

end Papers.arxiv_2606_13838
