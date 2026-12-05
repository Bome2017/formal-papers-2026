module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vaibhav Keshari, Taher I. Mayassi, Madeti
   Prabhakar, Mohamad N. Nasser, "Presentations and Representations of the Multi-Virtual Twin
   Group and Associated Subgroups", arXiv:2605.13090, https://arxiv.org/abs/2605.13090. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_13090.PurePresentation

import Mathlib.Data.ZMod.Basic

/-!
# Presentation of the Multi-Virtual Semi-Pure Twin Group $M_kVHT_n$

This module formalizes Theorem 3.3 of Keshari, Mayassi, Prabhakar, and Nasser (`arXiv:2605.13090`,
Section 3, lines 621–646), together with counterexamples proving that the literal relation list
printed in displays (3.17)–(3.22) omits necessary type-$0$ relations.

## Main declarations

* `Papers.arxiv_2605_13090.LiteralSemiPureTwinRel`,
  `Papers.arxiv_2605_13090.literalSemiPureTwinRels`,
  `Papers.arxiv_2605_13090.LiteralSemiPureMultiVirtualTwinGroup`: literal presentation
  (3.17)–(3.22) from Theorem 3.3.
* `Papers.arxiv_2605_13090.SemiPureTwinRel`,
  `Papers.arxiv_2605_13090.semiPureTwinRels`,
  `Papers.arxiv_2605_13090.SemiPureMultiVirtualTwinGroup`,
  `Papers.arxiv_2605_13090.semiPurePresGen`,
  `Papers.arxiv_2605_13090.semiPureToSubgroup`,
  `Papers.arxiv_2605_13090.semiPurePermAct`,
  `Papers.arxiv_2605_13090.semiPurePresentationEquiv`: completed presentation and group
  isomorphism with $M_kVHT_n$ for all $k \ge 1, n \in \mathbb{N}$.
* `Papers.arxiv_2605_13090.literalSemiPureTwinRels_one_eq_empty`,
  `Papers.arxiv_2605_13090.not_nonempty_mulEquiv_literalSemiPure_semiPureSubgroup_1_2`,
  `Papers.arxiv_2605_13090.literalSemiPure_zero_far_not_commute_1_4`,
  `Papers.arxiv_2605_13090.semiPureGen_zero_far_commute_1_4`,
  `Papers.arxiv_2605_13090.literalSemiPure_zero_pos_not_commute_2_4`,
  `Papers.arxiv_2605_13090.semiPureGen_zero_pos_commute_2_4`: counterexamples to the literal
  relation list of Theorem 3.3.

## Formalization Notes

* Theorem 3.3 (`main.tex:621-640`): displays (3.17)–(3.22) omit $(\kappa_{i,j}^0)^2 = 1$,
  $\kappa_{i,j}^0 \kappa_{c,d}^0 = \kappa_{c,d}^0 \kappa_{i,j}^0$, and
  $\kappa_{i,j}^0 \kappa_{c,d}^\gamma = \kappa_{c,d}^\gamma \kappa_{i,j}^0$.
-/

public section

namespace Papers.arxiv_2605_13090

open TauCeti

/-! ### Theorem 3.3: Presentation of $M_kVHT_n$ and literal counterexamples -/

/-- Literal defining relators (3.17)–(3.22) printed in Theorem 3.3 of `arXiv:2605.13090`. -/
inductive LiteralSemiPureTwinRel (k n : ℕ) : FreeGroup (SemiPureTwinGen k n) → Prop
  | pos_far_comm {α γ : Fin (k - 1)} (hαγ : α ≤ γ) {i j c d : Fin n} (hij : i ≠ j) (hic : i ≠ c)
      (hid : i ≠ d) (hjc : j ≠ c) (hjd : j ≠ d) (hcd : c ≠ d) : LiteralSemiPureTwinRel k n
      (semiPureGenWord k n (some α) i j hij * semiPureGenWord k n (some γ) c d hcd *
        (semiPureGenWord k n (some γ) c d hcd * semiPureGenWord k n (some α) i j hij)⁻¹)
  | pos_yb (α : Fin (k - 1)) {i j c : Fin n} (hij : i ≠ j) (hic : i ≠ c) (hjc : j ≠ c) :
      LiteralSemiPureTwinRel k n (semiPureGenWord k n (some α) i j hij *
        semiPureGenWord k n (some α) i c hic * semiPureGenWord k n (some α) j c hjc *
          (semiPureGenWord k n (some α) j c hjc * semiPureGenWord k n (some α) i c hic *
            semiPureGenWord k n (some α) i j hij)⁻¹)
  | pos_mixed_right {α β : Fin (k - 1)} (hαβ : α < β) {i j c : Fin n} (hij : i ≠ j) (hic : i ≠ c)
      (hjc : j ≠ c) : LiteralSemiPureTwinRel k n (semiPureGenWord k n (some α) i j hij *
      semiPureGenWord k n (some β) i c hic * semiPureGenWord k n (some β) j c hjc *
        (semiPureGenWord k n (some β) j c hjc * semiPureGenWord k n (some β) i c hic *
          semiPureGenWord k n (some α) i j hij)⁻¹)
  | pos_mixed_left {α β : Fin (k - 1)} (hαβ : α < β) {i j c : Fin n} (hij : i ≠ j) (hic : i ≠ c)
      (hjc : j ≠ c) : LiteralSemiPureTwinRel k n (semiPureGenWord k n (some α) i j hij *
      semiPureGenWord k n (some α) i c hic * semiPureGenWord k n (some β) j c hjc *
        (semiPureGenWord k n (some β) j c hjc * semiPureGenWord k n (some α) i c hic *
          semiPureGenWord k n (some α) i j hij)⁻¹)
  | pos_zero_yb (α : Fin (k - 1)) {i j c : Fin n} (hij : i ≠ j) (hic : i ≠ c) (hjc : j ≠ c) :
      LiteralSemiPureTwinRel k n (semiPureGenWord k n (some α) i c hic *
        semiPureGenWord k n (some α) i j hij * semiPureGenWord k n none j c hjc *
          (semiPureGenWord k n none j c hjc * semiPureGenWord k n (some α) i c hic *
            semiPureGenWord k n (some α) i j hij)⁻¹)
  | pos_share_right (β : Fin (k - 1)) {i j c : Fin n} (hij : i ≠ j) (hic : i ≠ c) (hjc : j ≠ c) :
      LiteralSemiPureTwinRel k n (semiPureGenWord k n (some β) i c hic *
        semiPureGenWord k n (some β) j c hjc * (semiPureGenWord k n (some β) j c hjc *
          semiPureGenWord k n (some β) i c hic)⁻¹)

/-- The set of literal defining relators (3.17)–(3.22) of Theorem 3.3. -/
def literalSemiPureTwinRels (k n : ℕ) : Set (FreeGroup (SemiPureTwinGen k n)) :=
  {r | LiteralSemiPureTwinRel k n r}

/-- The group presented by the literal relation list (3.17)–(3.22) of Theorem 3.3. -/
abbrev LiteralSemiPureMultiVirtualTwinGroup (k n : ℕ) : Type :=
  PresentedGroup (literalSemiPureTwinRels k n)

/-- Completed defining relators for $M_kVHT_n$: extends `LiteralSemiPureTwinRel` with
$(\kappa_{i,j}^0)^2 = 1$, $\kappa_{i,j}^0 \kappa_{c,d}^0 = \kappa_{c,d}^0 \kappa_{i,j}^0$, and
$\kappa_{i,j}^0 \kappa_{c,d}^\gamma = \kappa_{c,d}^\gamma \kappa_{i,j}^0$. -/
inductive SemiPureTwinRel (k n : ℕ) : FreeGroup (SemiPureTwinGen k n) → Prop
  | of_literal {r : FreeGroup (SemiPureTwinGen k n)} (hr : LiteralSemiPureTwinRel k n r) :
      SemiPureTwinRel k n r
  | zero_sq {i j : Fin n} (hij : i ≠ j) :
      SemiPureTwinRel k n (semiPureGenWord k n none i j hij * semiPureGenWord k n none i j hij)
  | zero_far_comm {i j c d : Fin n} (hij : i ≠ j) (hic : i ≠ c) (hid : i ≠ d) (hjc : j ≠ c)
      (hjd : j ≠ d) (hcd : c ≠ d) : SemiPureTwinRel k n (semiPureGenWord k n none i j hij *
      semiPureGenWord k n none c d hcd * (semiPureGenWord k n none c d hcd *
        semiPureGenWord k n none i j hij)⁻¹)
  | zero_pos_far_comm (γ : Fin (k - 1)) {i j c d : Fin n} (hij : i ≠ j) (hic : i ≠ c)
      (hid : i ≠ d) (hjc : j ≠ c) (hjd : j ≠ d) (hcd : c ≠ d) : SemiPureTwinRel k n
      (semiPureGenWord k n none i j hij * semiPureGenWord k n (some γ) c d hcd *
        (semiPureGenWord k n (some γ) c d hcd * semiPureGenWord k n none i j hij)⁻¹)

/-- The completed relator set for $M_kVHT_n$. -/
def semiPureTwinRels (k n : ℕ) : Set (FreeGroup (SemiPureTwinGen k n)) :=
  {r | SemiPureTwinRel k n r}

/-- The completed presented group isomorphic to $M_kVHT_n$. -/
abbrev SemiPureMultiVirtualTwinGroup (k n : ℕ) : Type := PresentedGroup (semiPureTwinRels k n)

/-- Unified generator element in `SemiPureMultiVirtualTwinGroup k n`. -/
def semiPurePresGen (k n : ℕ) (α : Option (Fin (k - 1))) (a b : Fin n) (hab : a ≠ b) :
    SemiPureMultiVirtualTwinGroup k n :=
  PresentedGroup.mk (semiPureTwinRels k n) (semiPureGenWord k n α a b hab)

section SemiPurePresentation
open MultiVirtualTwinGroup BraidGroup

private lemma semiPurePresGen_zero_mul_self {k n : ℕ} (a b : Fin n) (hab : a ≠ b) :
    semiPurePresGen k n none a b hab * semiPurePresGen k n none a b hab = 1 :=
  (map_mul (PresentedGroup.mk _) _ _).symm.trans
    (PresentedGroup.one_of_mem (rels := semiPureTwinRels k n) (SemiPureTwinRel.zero_sq hab))
private lemma semiPurePresGen_zero_inv {k n : ℕ} (a b : Fin n) (hab : a ≠ b) :
    (semiPurePresGen k n none a b hab)⁻¹ = semiPurePresGen k n none a b hab :=
  inv_eq_of_mul_eq_one_right (semiPurePresGen_zero_mul_self a b hab)
private lemma semiPurePresGen_far_comm {k n : ℕ} (α γ : Option (Fin (k - 1))) {i j c d : Fin n}
    (hij : i ≠ j) (hic : i ≠ c) (hid : i ≠ d) (hjc : j ≠ c) (hjd : j ≠ d) (hcd : c ≠ d) :
    presMk (semiPureTwinRels k n) α i j hij * presMk (semiPureTwinRels k n) γ c d hcd =
      presMk (semiPureTwinRels k n) γ c d hcd * presMk (semiPureTwinRels k n) α i j hij :=
  pres_far_comm (fun hij hic hid hjc hjd hcd ↦
      SemiPureTwinRel.zero_far_comm (k := k) hij hic hid hjc hjd hcd)
    (fun γ {_ _ _ _} ↦ SemiPureTwinRel.zero_pos_far_comm γ)
    (fun {_ _} hle {_ _ _ _} hij hic hid hjc hjd hcd ↦ SemiPureTwinRel.of_literal
      (LiteralSemiPureTwinRel.pos_far_comm hle hij hic hid hjc hjd hcd)) α γ hij hic hid hjc hjd hcd

/-- Forward homomorphism from `SemiPureMultiVirtualTwinGroup k n` into `semiPureSubgroup k n`. -/
def semiPureToSubgroup (k n : ℕ) (hk : 1 ≤ k) :
    SemiPureMultiVirtualTwinGroup k n →* semiPureSubgroup k n :=
  let g0 : (a b : Fin n) → a ≠ b → semiPureSubgroup k n :=
    fun a b hab ↦ ⟨semiPureGen k n hk ⟨0, hk⟩ a b hab, semiPureGen_mem_semiPureSubgroup ..⟩
  let g1 : Fin (k - 1) → (a b : Fin n) → a ≠ b → semiPureSubgroup k n :=
    fun β a b hab ↦ ⟨semiPureGen k n hk (posFin hk β) a b hab, semiPureGen_mem_semiPureSubgroup ..⟩
  PresentedGroup.toGroup (rels := semiPureTwinRels k n) (f := fun g : PureTwinGen k n ↦ match g with
      | .zero a b hab => g0 a b hab | .pos β a b hab => g1 β a b hab.ne) (by
    have hw := mkToSubgroupWord hk g0 g1 (semiPureGen k n hk ⟨0, hk⟩) (fun _ _ _ ↦ rfl)
      (fun _ _ _ _ ↦ semiPureGen_pos_eq ..)
      (fun β a b hab ↦ Subtype.ext (semiPureGen_pos_inv_eq k n hk β a b hab))
    rintro r hr; apply Subtype.ext; cases hr with
    | of_literal hr => cases hr with
      | pos_far_comm _ h1 h2 h3 h4 h5 h6 =>
        exact lift_commRelWord_eq_one hw h1 h6 (pureGen_far_comm hk _ _ h1 h2 h3 h4 h5 h6)
      | pos_yb _ h1 h2 h3 =>
        exact lift_ybRelWord_eq_one hw h1 h2 h3
          (pureGen_pos_triple hk _ _ _ h1 h2 h3 (.inl ⟨rfl, rfl⟩))
      | pos_mixed_right hαβ h1 h2 h3 =>
        exact lift_ybRelWord_eq_one hw h1 h2 h3
          (pureGen_pos_triple hk _ _ _ h1 h2 h3 (.inr (.inl ⟨hαβ, rfl⟩)))
      | pos_mixed_left hαβ h1 h2 h3 =>
        exact lift_ybRelWord_eq_one hw h1 h2 h3
          (pureGen_pos_triple hk _ _ _ h1 h2 h3 (.inr (.inr (.inr ⟨_, hαβ, rfl, rfl⟩))))
      | pos_zero_yb α h1 h2 h3 =>
        simp only [map_mul, map_inv, Subgroup.coe_mul, InvMemClass.coe_inv, Subgroup.coe_one,
          semiPureGenWord_def]
        have h_ic : ((FreeGroup.lift (fun g : PureTwinGen k n ↦ match g with
            | .zero a b hab => g0 a b hab | .pos β a b hab => g1 β a b hab.ne)
            (pureGenWord k n (some α) _ _ h2) : semiPureSubgroup k n) : MultiVirtualTwinGroup k n) =
            pureGen k n hk (posFin hk α) _ _ h2 := hw (some α) _ _ h2
        have h_ij : ((FreeGroup.lift (fun g : PureTwinGen k n ↦ match g with
            | .zero a b hab => g0 a b hab | .pos β a b hab => g1 β a b hab.ne)
            (pureGenWord k n (some α) _ _ h1) : semiPureSubgroup k n) : MultiVirtualTwinGroup k n) =
            pureGen k n hk (posFin hk α) _ _ h1 := hw (some α) _ _ h1
        have h_jc : ((FreeGroup.lift (fun g : PureTwinGen k n ↦ match g with
            | .zero a b hab => g0 a b hab | .pos β a b hab => g1 β a b hab.ne)
            (pureGenWord k n none _ _ h3) : semiPureSubgroup k n) : MultiVirtualTwinGroup k n) =
            semiPureGen k n hk ⟨0, hk⟩ _ _ h3 := hw none _ _ h3
        rw [h_ic, h_ij, h_jc, ← semiPureGen_pos_eq hk α _ _ h2, ← semiPureGen_pos_eq hk α _ _ h1]
        exact mul_inv_eq_one.mpr (semiPureGen_pos_zero_yb hk α h1 h2 h3)
      | pos_share_right _ h1 h2 h3 =>
        exact lift_commRelWord_eq_one hw h2 h3 (pureGen_pos_share_right hk _ h1 h2 h3)
    | zero_sq hij =>
      simp [semiPureGenWord_def, pureGenWord_none, g0, semiPureGen_zero_mul_self]
    | zero_far_comm h1 h2 h3 h4 h5 h6 =>
      exact lift_commRelWord_eq_one hw h1 h6 (semiPureGen_zero_far_comm hk h1 h2 h3 h4 h5 h6)
    | zero_pos_far_comm γ h1 h2 h3 h4 h5 h6 =>
      exact lift_commRelWord_eq_one hw h1 h6 (by
        dsimp only; rw [← semiPureGen_pos_eq hk γ _ _ h6]
        exact semiPureGen_zero_pos_far_comm hk γ h1 h2 h3 h4 h5 h6))

@[simp] theorem semiPureToSubgroup_semiPurePresGen (k n : ℕ) (hk : 1 ≤ k) (α : Option (Fin (k - 1)))
    (a b : Fin n) (hab : a ≠ b) :
    ((semiPureToSubgroup k n hk (semiPurePresGen k n α a b hab) : semiPureSubgroup k n) :
      MultiVirtualTwinGroup k n) = semiPureGen k n hk (optToFin hk α) a b hab := by
  cases α with
  | none => simp [semiPureToSubgroup, semiPurePresGen, semiPureGenWord_def, pureGenWord_none]
  | some β => rcases lt_or_gt_of_ne hab with h | h <;>
      simp [semiPureToSubgroup, semiPurePresGen, semiPureGenWord_def, pureGenWord_some_lt,
        pureGenWord_some_gt, h, optToFin_some, semiPureGen_pos_inv_eq]

private lemma semiPureTwinRels_perm_closed {k n : ℕ} (π : Equiv.Perm (Fin n))
    (r : FreeGroup (SemiPureTwinGen k n)) (hr : r ∈ semiPureTwinRels k n) :
    permFreeEndo π r ∈ semiPureTwinRels k n := by
  have hi := fun {x y : Fin n} (h : x ≠ y) ↦ π.injective.ne h
  cases hr with
  | of_literal hr =>
    apply SemiPureTwinRel.of_literal; cases hr with
    | pos_far_comm h h1 h2 h3 h4 h5 h6 =>
      rw [permFreeEndo_commRelWord]
      exact .pos_far_comm h (hi h1) (hi h2) (hi h3) (hi h4) (hi h5) (hi h6)
    | pos_yb α h1 h2 h3 =>
      rw [permFreeEndo_ybRelWord]; exact .pos_yb α (hi h1) (hi h2) (hi h3)
    | pos_mixed_right h h1 h2 h3 =>
      rw [permFreeEndo_ybRelWord]; exact .pos_mixed_right h (hi h1) (hi h2) (hi h3)
    | pos_mixed_left h h1 h2 h3 =>
      rw [permFreeEndo_ybRelWord]; exact .pos_mixed_left h (hi h1) (hi h2) (hi h3)
    | pos_zero_yb α h1 h2 h3 =>
      simp only [map_mul, map_inv, semiPureGenWord_def, permFreeEndo_pureGenWord]
      exact .pos_zero_yb α (hi h1) (hi h2) (hi h3)
    | pos_share_right β h1 h2 h3 =>
      rw [permFreeEndo_commRelWord]; exact .pos_share_right β (hi h1) (hi h2) (hi h3)
  | zero_sq hij =>
    simp only [map_mul, semiPureGenWord_def, permFreeEndo_pureGenWord]; exact .zero_sq (hi hij)
  | zero_far_comm h1 h2 h3 h4 h5 h6 =>
    rw [permFreeEndo_commRelWord]
    exact .zero_far_comm (hi h1) (hi h2) (hi h3) (hi h4) (hi h5) (hi h6)
  | zero_pos_far_comm γ h1 h2 h3 h4 h5 h6 =>
    rw [permFreeEndo_commRelWord]
    exact .zero_pos_far_comm γ (hi h1) (hi h2) (hi h3) (hi h4) (hi h5) (hi h6)

/-- Symmetric-group action $S_n \to^* \mathrm{Aut}(H_{k,n})$ permuting strand indices. -/
def semiPurePermAct (k n : ℕ) : Equiv.Perm (Fin n) →* MulAut (SemiPureMultiVirtualTwinGroup k n) :=
  mkPresPermAct (semiPureTwinRels_perm_closed (k := k) (n := n))

@[simp] theorem semiPurePermAct_semiPurePresGen (k n : ℕ) (π : Equiv.Perm (Fin n))
    (α : Option (Fin (k - 1))) (a b : Fin n) (hab : a ≠ b) :
    semiPurePermAct k n π (semiPurePresGen k n α a b hab) =
      semiPurePresGen k n α (π a) (π b) (π.injective.ne hab) :=
  mkPresPermAct_apply semiPureTwinRels_perm_closed π α a b hab

private lemma semiPurePermAct_presMk (k n : ℕ) (π : Equiv.Perm (Fin n))
    (α : Option (Fin (k - 1))) (a b : Fin n) (hab : a ≠ b) :
    semiPurePermAct k n π (presMk (semiPureTwinRels k n) α a b hab) =
      presMk (semiPureTwinRels k n) α (π a) (π b) (π.injective.ne hab) :=
  mkPresPermAct_apply semiPureTwinRels_perm_closed π α a b hab

private lemma mem_semiPureTwinRels {k n : ℕ} {r : FreeGroup (SemiPureTwinGen k n)}
    (h : SemiPureTwinRel k n r) : r ∈ semiPureTwinRels k n := h

private lemma semiPure_hmixR {k n : ℕ} {α β : Fin (k - 1)} (hlt : α < β) {i j c : Fin n}
    (hij : i ≠ j) (hic : i ≠ c) (hjc : j ≠ c) :
    ybRelWord (some α) (some β) (some β) hij hic hjc ∈ semiPureTwinRels k n :=
  mem_semiPureTwinRels (.of_literal (.pos_mixed_right hlt hij hic hjc))

private lemma semiPure_hmixL {k n : ℕ} {α β : Fin (k - 1)} (hlt : α < β) {i j c : Fin n}
    (hij : i ≠ j) (hic : i ≠ c) (hjc : j ≠ c) :
    ybRelWord (some α) (some α) (some β) hij hic hjc ∈ semiPureTwinRels k n :=
  mem_semiPureTwinRels (.of_literal (.pos_mixed_left hlt hij hic hjc))

private lemma semiPure_hf_comm {k n : ℕ} {i j : Fin (n - 1)}
    (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    SemidirectProduct.inl (φ := semiPurePermAct k n)
        (presMk (semiPureTwinRels k n) none (strand i) (strandSucc i) (strand_ne_strandSucc i)) *
      SemidirectProduct.inl (φ := semiPurePermAct k n)
        (presMk (semiPureTwinRels k n) none (strand j) (strandSucc j) (strand_ne_strandSucc j)) =
      SemidirectProduct.inl (φ := semiPurePermAct k n)
        (presMk (semiPureTwinRels k n) none (strand j) (strandSucc j)
          (strand_ne_strandSucc j)) *
      SemidirectProduct.inl (φ := semiPurePermAct k n)
        (presMk (semiPureTwinRels k n) none (strand i) (strandSucc i)
          (strand_ne_strandSucc i)) := by
  have hne := strand_pair_ne h; rw [← map_mul, ← map_mul]
  exact congrArg SemidirectProduct.inl (semiPurePresGen_far_comm none none
    (strand_ne_strandSucc i) hne.1 hne.2.1 hne.2.2.1 hne.2.2.2 (strand_ne_strandSucc j))

private lemma semiPure_hvf_comm {k n : ℕ} {α : Fin k} {i j : Fin (n - 1)}
    (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    sdpVirtualGen (semiPurePermAct k n) α i *
      SemidirectProduct.inl (φ := semiPurePermAct k n)
        (presMk (semiPureTwinRels k n) none (strand j) (strandSucc j) (strand_ne_strandSucc j)) =
      SemidirectProduct.inl (φ := semiPurePermAct k n)
        (presMk (semiPureTwinRels k n) none (strand j) (strandSucc j) (strand_ne_strandSucc j)) *
      sdpVirtualGen (semiPurePermAct k n) α i := by
  rw [sdpVirtualGen_def]; have hne := strand_pair_ne h
  have hfi := transposition_apply_far h; split_ifs
  · rw [sdp_inr_mul_inl, semiPurePermAct_presMk]; simp only [hfi.1, hfi.2]
  · rw [sdpElem_def, sdp_pair_mul_inl, sdp_inl_mul_pair, semiPurePermAct_presMk]
    congr 2; simp only [hfi.1, hfi.2]
    exact semiPurePresGen_far_comm (some _) none (strand_ne_strandSucc i).symm
      hne.2.2.1 hne.2.2.2 hne.1 hne.2.1 (strand_ne_strandSucc j)

private lemma semiPure_hvf_braid {k n : ℕ} {α : Fin k} {i j : Fin (n - 1)}
    (hij : (i : ℕ) + 1 = j) :
    sdpVirtualGen (semiPurePermAct k n) α i * sdpVirtualGen (semiPurePermAct k n) α j *
      SemidirectProduct.inl (φ := semiPurePermAct k n)
        (presMk (semiPureTwinRels k n) none (strand i) (strandSucc i) (strand_ne_strandSucc i)) =
      SemidirectProduct.inl (φ := semiPurePermAct k n)
        (presMk (semiPureTwinRels k n) none (strand j) (strandSucc j) (strand_ne_strandSucc j)) *
      sdpVirtualGen (semiPurePermAct k n) α i * sdpVirtualGen (semiPurePermAct k n) α j := by
  rw [sdpVirtualGen_def, sdpVirtualGen_def]
  have hji := strand_eq_strandSucc_of_succ hij; have hadj := transposition_apply_adj hij
  split_ifs
  · rw [← map_mul, sdp_inr_mul_inl, semiPurePermAct_presMk, mul_assoc, ← map_mul]
    congr 2; simp only [Equiv.Perm.mul_apply, hji, hadj.1, hadj.2.1, hadj.2.2,
      transposition_apply_strand]
  · let α' : Fin (k - 1) := ⟨α.1 - 1, by omega⟩
    rw [sdpElem_def, sdpElem_def, sdp_mul_pair, sdp_pair_mul_inl, sdp_inl_mul_pair, sdp_mul_pair]
    congr 2; simp only [semiPurePermAct_presMk, Equiv.Perm.mul_apply, hji, hadj.1, hadj.2.1,
      hadj.2.2, transposition_apply_strand, transposition_apply_strandSucc]
    have hinv0 := congrArg Inv.inv (PresentedGroup.mk_eq_mk_of_mul_inv_mem
      (rels := semiPureTwinRels k n) (SemiPureTwinRel.of_literal
        (.pos_zero_yb α' (strand_ne_strandSucc i) (strand_ne_strandSucc_of_succ hij)
          (hji ▸ strand_ne_strandSucc j))))
    have hz : (presMk (semiPureTwinRels k n) none (strandSucc i) (strandSucc j)
        (hji ▸ strand_ne_strandSucc j))⁻¹ = presMk (semiPureTwinRels k n) none (strandSucc i)
          (strandSucc j) (hji ▸ strand_ne_strandSucc j) := semiPurePresGen_zero_inv _ _ _
    simpa only [semiPureGenWord_def, map_mul, presMk_def, mul_inv_rev, hz, pres_pos_inv,
      mul_assoc] using hinv0.symm

private def semiPureToSemidirect (k n : ℕ) : MultiVirtualTwinGroup k n →*
    SemiPureMultiVirtualTwinGroup k n ⋊[semiPurePermAct k n] Equiv.Perm (Fin n) :=
  mkToSemidirect (semiPurePermAct k n) (semiPurePermAct_presMk k n)
    (fun i ↦ SemidirectProduct.inl (presMk (semiPureTwinRels k n) none (strand i) (strandSucc i)
      (strand_ne_strandSucc i)))
    (fun α γ {_ _ _ _} ↦ semiPurePresGen_far_comm α γ)
    (fun α {_ _ _} hij hic hjc ↦ mem_semiPureTwinRels (.of_literal (.pos_yb α hij hic hjc)))
    (fun β {_ _ _} hij hic hjc ↦
      mem_semiPureTwinRels (.of_literal (.pos_share_right β hij hic hjc)))
    semiPure_hmixR semiPure_hmixL
    (fun i ↦ by rw [← map_mul]; exact (congrArg SemidirectProduct.inl
      (semiPurePresGen_zero_mul_self _ _ _)).trans (map_one _))
    semiPure_hf_comm semiPure_hvf_comm semiPure_hvf_braid

private lemma semiPureToSemidirect_twinGen (k n : ℕ) (i : Fin (n - 1)) :
    semiPureToSemidirect k n (twinGen i) =
      SemidirectProduct.inl (presMk (semiPureTwinRels k n) none (strand i) (strandSucc i)
        (strand_ne_strandSucc i)) := by
  dsimp only [semiPureToSemidirect]
  exact mkToSemidirect_twinGen (hmixR := semiPure_hmixR) (hmixL := semiPure_hmixL)
    (hf_comm := semiPure_hf_comm) (hvf_comm := semiPure_hvf_comm)
    (hvf_braid := semiPure_hvf_braid) i

/-- Theorem 3.3 (completed): group isomorphism between `SemiPureMultiVirtualTwinGroup k n` and
`MultiVirtualTwinGroup.semiPureSubgroup k n` ($M_kVHT_n$) for all $k \ge 1, n \in \mathbb{N}$. -/
noncomputable def semiPurePresentationEquiv (k n : ℕ) (hk : 1 ≤ k) :
    SemiPureMultiVirtualTwinGroup k n ≃* semiPureSubgroup k n :=
  subgroupEquivOfSemidirect hk (semiPermHom k n) (semiPurePermAct k n)
    (semiPureToSubgroup k n hk) (semiPureToSemidirect k n) (semiPureGen k n hk ⟨0, hk⟩)
    (fun i ↦ ⟨semiPurePresGen k n none (strand i) (strandSucc i) (strand_ne_strandSucc i), 1,
      by
        simp only [semiPurePresGen, semiPureGenWord_def, presMk_def, map_one, mul_one]
        exact semiPureToSemidirect_twinGen k n i,
      by simp [semiPureToSubgroup_semiPurePresGen, semiPureGen_zero_adj_right],
      (semiPermHom_twinGen k n i).symm⟩)
    (fun α i ↦ by
      dsimp only [semiPureToSemidirect]
      exact mkToSemidirect_virtualGen (hmixR := semiPure_hmixR) (hmixL := semiPure_hmixL)
        (hf_comm := semiPure_hf_comm) (hvf_comm := semiPure_hvf_comm)
        (hvf_braid := semiPure_hvf_braid) α i)
    (semiPermHom_virtualGen k n) (semiPurePermAct_presMk k n)
    (fun a b hab ↦
      show ((semiPureToSubgroup k n hk (presMk (semiPureTwinRels k n) none a b hab) :
          semiPureSubgroup k n) : MultiVirtualTwinGroup k n) = semiPureGen k n hk ⟨0, hk⟩ a b hab
      from (semiPureToSubgroup_semiPurePresGen k n hk none a b hab).trans
        (by simp only [optToFin_none]))
    (fun β a b hab ↦
      show ((semiPureToSubgroup k n hk (presMk (semiPureTwinRels k n) (some β) a b hab) :
          semiPureSubgroup k n) : MultiVirtualTwinGroup k n) =
        pureGen k n hk (posFin hk β) a b hab
      from (semiPureToSubgroup_semiPurePresGen k n hk (some β) a b hab).trans
        (by simp [semiPureGen_pos_eq]))
    (fun π ↦ permSection_conj_semiPureGen k n hk π ⟨0, hk⟩)
    (fun _ ↦ by
      rw [semiPureGen_zero_adj_right]
      exact semiPureToSemidirect_twinGen k n ⟨0, by omega⟩)

@[simp] theorem semiPurePresentationEquiv_semiPurePresGen (k n : ℕ) (hk : 1 ≤ k)
    (α : Option (Fin (k - 1))) (a b : Fin n) (hab : a ≠ b) :
    ((semiPurePresentationEquiv k n hk (semiPurePresGen k n α a b hab) : semiPureSubgroup k n) :
      MultiVirtualTwinGroup k n) = semiPureGen k n hk (optToFin hk α) a b hab := by
  dsimp only [semiPurePresentationEquiv]
  rw [subgroupEquivOfSemidirect_apply, semiPureToSubgroup_semiPurePresGen]

/-! #### Counterexamples to the literal relation list of Theorem 3.3 -/

/-- For $k = 1$ and any $n \in \mathbb{N}$, the literal relation set (3.17)–(3.22) of Theorem 3.3
is empty because every printed relation quantifies over $\alpha, \beta \in \{1, \dots, k - 1\}$. -/
theorem literalSemiPureTwinRels_one_eq_empty (n : ℕ) : literalSemiPureTwinRels 1 n = ∅ := by
  ext r; simp only [literalSemiPureTwinRels, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro hr; cases hr with
  | @pos_far_comm α _ _ _ _ _ _ _ _ _ _ _ _ => exact α.elim0
  | pos_yb α _ _ _ | pos_zero_yb α _ _ _ | pos_share_right α _ _ _ => exact α.elim0
  | @pos_mixed_right α _ _ _ _ _ _ _ _ | @pos_mixed_left α _ _ _ _ _ _ _ _ => exact α.elim0

/-- Literal Theorem 3.3 fails at `(k, n) = (1, 2)`: every homomorphism from $M_1VHT_2$ into
`Multiplicative (ZMod 3)` is trivial, whereas `LiteralSemiPureMultiVirtualTwinGroup 1 2` admits a
nontrivial homomorphism into `Multiplicative (ZMod 3)`. -/
theorem not_nonempty_mulEquiv_literalSemiPure_semiPureSubgroup_1_2 :
    ¬ Nonempty (LiteralSemiPureMultiVirtualTwinGroup 1 2 ≃* semiPureSubgroup 1 2) := by
  rintro ⟨e⟩
  let f : SemiPureTwinGen 1 2 → Multiplicative (ZMod 3)
    | .zero a _ _ => if a = 0 then Multiplicative.ofAdd (1 : ZMod 3) else 1
    | .pos β _ _ _ => β.elim0
  let φ : LiteralSemiPureMultiVirtualTwinGroup 1 2 →* Multiplicative (ZMod 3) :=
    PresentedGroup.toGroup (rels := literalSemiPureTwinRels 1 2) (f := f) (fun r hr ↦ by
      rw [literalSemiPureTwinRels_one_eq_empty] at hr; exact hr.elim)
  let eqv := semiPurePresentationEquiv 1 2 le_rfl
  let ψ : SemiPureMultiVirtualTwinGroup 1 2 →* Multiplicative (ZMod 3) :=
    (φ.comp e.symm.toMonoidHom).comp eqv.toMonoidHom
  have htriv : ψ = 1 := pres_hom_ext (fun a b hab ↦ by
    have hz : Multiplicative.toAdd (ψ (semiPurePresGen 1 2 none a b hab)) +
        Multiplicative.toAdd (ψ (semiPurePresGen 1 2 none a b hab)) = 0 := by
      simpa [← toAdd_mul, ← map_mul, semiPurePresGen_zero_mul_self] using
        congrArg (Multiplicative.toAdd ∘ ψ) (semiPurePresGen_zero_mul_self (k := 1) a b hab)
    exact Multiplicative.toAdd.injective ((by decide : ∀ z : ZMod 3, z + z = 0 → z = 0) _ hz))
    (fun β _ _ _ ↦ β.elim0)
  let g0 : LiteralSemiPureMultiVirtualTwinGroup 1 2 := PresentedGroup.of (.zero 0 1 (by decide))
  have hψ := DFunLike.congr_fun htriv (eqv.symm (e g0))
  simp only [ψ, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply,
    MulEquiv.symm_apply_apply, MonoidHom.one_apply] at hψ
  exact absurd (congrArg Multiplicative.toAdd ((by simp [φ, g0, f] :
    φ g0 = Multiplicative.ofAdd (1 : ZMod 3)).symm.trans hψ)) (by decide)

/-- At `(k, n) = (1, 4)`, the literal Theorem 3.3 presentation does not force $\kappa_{0,1}^0$
and $\kappa_{2,3}^0$ to commute (witnessing the omission of type-$0$ far commutation). -/
theorem literalSemiPure_zero_far_not_commute_1_4 :
    PresentedGroup.of (rels := literalSemiPureTwinRels 1 4) (.zero 0 1 (by decide)) *
      PresentedGroup.of (rels := literalSemiPureTwinRels 1 4) (.zero 2 3 (by decide)) ≠
    PresentedGroup.of (rels := literalSemiPureTwinRels 1 4) (.zero 2 3 (by decide)) *
      PresentedGroup.of (rels := literalSemiPureTwinRels 1 4) (.zero 0 1 (by decide)) := by
  let f : SemiPureTwinGen 1 4 → Equiv.Perm (Fin 3)
    | .zero a b _ => if a = 0 ∧ b = 1 then Equiv.swap 0 1
        else if a = 2 ∧ b = 3 then Equiv.swap 1 2 else 1
    | .pos β _ _ _ => β.elim0
  let φ : LiteralSemiPureMultiVirtualTwinGroup 1 4 →* Equiv.Perm (Fin 3) :=
    PresentedGroup.toGroup (rels := literalSemiPureTwinRels 1 4) (f := f) (fun r hr ↦ by
      rw [literalSemiPureTwinRels_one_eq_empty] at hr; exact hr.elim)
  exact fun h ↦ swap_01_12_ne (by simpa [φ, f] using congrArg φ h)

/-- By contrast, in $M_1VHT_4$ the actual semi-pure generators $\kappa_{0,1}^0$ and
$\kappa_{2,3}^0$ commute. -/
theorem semiPureGen_zero_far_commute_1_4 :
    semiPureGen 1 4 le_rfl 0 0 1 (by decide) * semiPureGen 1 4 le_rfl 0 2 3 (by decide) =
      semiPureGen 1 4 le_rfl 0 2 3 (by decide) * semiPureGen 1 4 le_rfl 0 0 1 (by decide) :=
  semiPureGen_zero_far_comm le_rfl (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)

/-- At `(k, n) = (2, 4)`, the literal Theorem 3.3 presentation does not force $\kappa_{0,1}^0$
and $\kappa_{2,3}^1$ to commute (witnessing the omission of mixed far commutation). -/
theorem literalSemiPure_zero_pos_not_commute_2_4 :
    PresentedGroup.of (rels := literalSemiPureTwinRels 2 4) (.zero 0 1 (by decide)) *
      PresentedGroup.of (rels := literalSemiPureTwinRels 2 4) (.pos 0 2 3 (by decide)) ≠
    PresentedGroup.of (rels := literalSemiPureTwinRels 2 4) (.pos 0 2 3 (by decide)) *
      PresentedGroup.of (rels := literalSemiPureTwinRels 2 4) (.zero 0 1 (by decide)) := by
  have hword0 : ∀ (a b : Fin 4) (hab : a ≠ b),
      FreeGroup.lift (literal24Map false) (semiPureGenWord 2 4 none a b hab) =
        if a = 0 ∧ b = 1 then Equiv.swap 0 1 else 1 := fun _ _ _ ↦ by
    rw [semiPureGenWord_def, pureGenWord_none]; simp [literal24Map_zero]
  let φ : LiteralSemiPureMultiVirtualTwinGroup 2 4 →* Equiv.Perm (Fin 3) :=
    PresentedGroup.toGroup (rels := literalSemiPureTwinRels 2 4) (f := literal24Map false) (by
      rintro r hr; cases hr with
      | pos_far_comm | pos_yb | pos_share_right =>
        simp only [map_mul, map_inv, semiPureGenWord_def, literal24Map_pos]; split_ifs <;> simp
      | pos_mixed_right hαβ | pos_mixed_left hαβ => exact absurd hαβ (by omega)
      | pos_zero_yb α hij hic hjc =>
        rename_i i j c
        simp only [map_mul, map_inv, hword0, semiPureGenWord_def, literal24Map_pos]
        have hnot : ¬ ((((i = 2 ∧ c = 3) ∨ (i = 3 ∧ c = 2)) ∨
              ((i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2))) ∧ (j = 0 ∧ c = 1)) := by
          fin_cases i <;> fin_cases j <;> fin_cases c <;> decide
        split_ifs at hnot ⊢ <;> simp_all)
  exact fun h ↦ swap_01_12_ne (by
    simpa [φ, literal24Map_zero, literal24Map_pos_gen] using congrArg φ h)

/-- By contrast, in $M_2VHT_4$ the actual semi-pure generators $\kappa_{0,1}^0$ and
$\kappa_{2,3}^1$ commute. -/
theorem semiPureGen_zero_pos_commute_2_4 :
    semiPureGen 2 4 (by omega) 0 0 1 (by decide) * semiPureGen 2 4 (by omega) 1 2 3 (by decide) =
      semiPureGen 2 4 (by omega) 1 2 3 (by decide) *
        semiPureGen 2 4 (by omega) 0 0 1 (by decide) := by
  rw [(Fin.ext (by simp [val_posFin]) : (1 : Fin 2) = posFin (by omega) 0)]
  exact semiPureGen_zero_pos_far_comm (by omega) 0 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

end SemiPurePresentation

end Papers.arxiv_2605_13090
