module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Filip Jankovec and Wolfgang Poiger,
   "Pointed Modal Abelian Logic, Algebraically", arXiv:2606.31882
   (EPTCS 447, 2026, pp. 518-531, doi:10.4204/EPTCS.447.29), https://arxiv.org/abs/2606.31882.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_31882.Defs
public import Papers.arxiv_2606_31882.AbelianLGroup

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Modal Abelian $\ell$-Groups, Complex Algebras, and Canonical Frames (`arXiv:2606.31882`)

Formalization of Section 3 of Filip Jankovec and Wolfgang Poiger, *"Pointed Modal Abelian Logic,
Algebraically"* (`arXiv:2606.31882`, EPTCS 447, 2026, pp. 518–531):
- Real-valued Kripke soundness identities for the box modality;
- Basic equational and order identities of modal and pointed modal Abelian $\ell$-groups,
  including the superadditivity equivalence `(A1*)`, an analysis of `(A5*)`, and the counterexample
  for non-negative `p` in `point_le_box_point`;
- Complex algebras of Kripke frames, algebraic soundness for $\mathsf{mAb}_{\mathsf{p}}^-$,
  and canonical Kripke frames and models of strongly negatively pointed modal Abelian $\ell$-groups.

## Main declarations

- `BoundedKripkeModel.eval_box_sub_le`, `BoundedKripkeModel.eval_box_add_self`,
  `BoundedKripkeModel.eval_box_sup_zero`, `BoundedKripkeModel.eval_box_inf`,
  `BoundedKripkeModel.eval_abs_box_point_sub_inf_abs_box`,
  `BoundedKripkeModel.eval_neg_box_point`: Kripke soundness identities for `□`.
- `IsModalAbelianLGroup.box_zero`, `IsModalAbelianLGroup.box_two_pow_nsmul`,
  `IsModalAbelianLGroup.box_nonneg`, `IsModalAbelianLGroup.box_mono`,
  `IsPointedModalAbelianLGroup.box_add_point`, `IsPointedModalAbelianLGroup.box_sub_point`,
  `IsPointedModalAbelianLGroup.box_add_zsmul_point`,
  `IsPointedModalAbelianLGroup.box_sup_point`, `IsPointedModalAbelianLGroup.point_le_box_point`,
  `not_point_le_box_point_real_one_zero`, `IsPointedModalAbelianLGroup.box_neg_nsmul_point`:
  basic laws in modal and pointed modal Abelian $\ell$-groups and boundary counterexample.
- `isModalAbelianLGroup_iff_add_le`, `isModalAbelianLGroup_iff_superadd`: superadditivity
  reformulation `(A1*)`.
- `IsPointedModalAbelianLGroup.abs_box_inf_abs_box_sub_paren`, `not_A5_star_literal_real_id`,
  `intInfZeroBox_isPointed_A1_to_A5_and_A5_star_paren_not_A6`: analysis and counterexamples for
  `(A5*)`.
- `instIsPointedModalAbelianLGroupComplexBox`, `instIsPointedModalAbelianLGroupComplexBoxMk`,
  `complexPoint_nonpos`, `isPointedStrongUnit_complexPoint`,
  `BoundedKripkeModel.eval_eq_coe_evalAlg_complexAlgebra`, `soundness_full_variety`: complex
  algebras and algebraic soundness.
- `canonicalFrame`, `canonicalFrame_rel`, `canonicalModel`, `canonicalModel_toKripkeFrame`,
  `canonicalModel_val`: canonical Kripke frames and bounded canonical models.

## Source correspondence (`main.tex`)

- `\label{lemma:Soundness}`: `BoundedKripkeModel.eval_box_sub_le`,
  `BoundedKripkeModel.eval_box_add_self`, `BoundedKripkeModel.eval_box_sup_zero`,
  `BoundedKripkeModel.eval_box_inf`, `BoundedKripkeModel.eval_abs_box_point_sub_inf_abs_box`,
  `BoundedKripkeModel.eval_neg_box_point`
- `\label{l:modal basics}`: `IsModalAbelianLGroup.box_zero`,
  `IsModalAbelianLGroup.box_two_pow_nsmul`, `IsModalAbelianLGroup.box_nonneg`,
  `IsModalAbelianLGroup.box_mono`, `IsPointedModalAbelianLGroup.box_add_point`,
  `IsPointedModalAbelianLGroup.box_sub_point`, `IsPointedModalAbelianLGroup.box_add_zsmul_point`,
  `IsPointedModalAbelianLGroup.box_sup_point`, `IsPointedModalAbelianLGroup.point_le_box_point`,
  `not_point_le_box_point_real_one_zero`, `IsPointedModalAbelianLGroup.box_neg_nsmul_point`
- `\label{e:superadditivity}`: `isModalAbelianLGroup_iff_add_le`,
  `isModalAbelianLGroup_iff_superadd`
- `(A5*)`: `IsPointedModalAbelianLGroup.abs_box_inf_abs_box_sub_paren`,
  `not_A5_star_literal_real_id`,
  `intInfZeroBox_isPointed_A1_to_A5_and_A5_star_paren_not_A6`
- `\label{definition:ComplexAlgebra}`: `instIsPointedModalAbelianLGroupComplexBox`,
  `instIsPointedModalAbelianLGroupComplexBoxMk`, `complexPoint_nonpos`,
  `isPointedStrongUnit_complexPoint`
- `\label{proposition:SoundnessFullVariety}`:
  `BoundedKripkeModel.eval_eq_coe_evalAlg_complexAlgebra`, `soundness_full_variety`
- `\label{definition:CanonicalFrames}`: `canonicalFrame`, `canonicalFrame_rel`, `canonicalModel`,
  `canonicalModel_toKripkeFrame`, `canonicalModel_val`
-/

@[expose] public section

namespace Papers.arxiv_2606_31882

open Order AddSubgroup
open scoped Papers.arxiv_2606_31882

/-! ### Real Infimum Helpers and Relational Soundness -/

section RealInfHelpers

private lemma sInf_image_sub_le {W : Type*} {f g : W → ℝ} {s : Set W}
    (hf : BddBelow (f '' s)) (hgf : BddBelow ((fun v ↦ g v - f v) '' s)) :
    sInf ((fun v ↦ g v - f v) '' s) ≤ sInf (g '' s) - sInf (f '' s) := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨v₀, hv₀⟩
  · simp [Real.sInf_empty]
  · refine le_sub_iff_add_le.mpr (le_csInf ⟨g v₀, v₀, hv₀, rfl⟩ ?_)
    rintro _ ⟨v, hv, rfl⟩
    have h1 : sInf ((fun w ↦ g w - f w) '' s) ≤ g v - f v := csInf_le hgf ⟨v, hv, rfl⟩
    have h2 : sInf (f '' s) ≤ f v := csInf_le hf ⟨v, hv, rfl⟩
    linarith

private lemma sInf_image_add_self {W : Type*} {f : W → ℝ} {s : Set W}
    (hf : BddBelow (f '' s)) :
    sInf (f '' s) + sInf (f '' s) = sInf ((fun v ↦ f v + f v) '' s) := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨v₀, hv₀⟩
  · simp [Real.sInf_empty]
  · refine le_antisymm ?_ ?_
    · refine le_csInf ⟨f v₀ + f v₀, v₀, hv₀, rfl⟩ ?_
      rintro _ ⟨v, hv, rfl⟩
      have h1 : sInf (f '' s) ≤ f v := csInf_le hf ⟨v, hv, rfl⟩
      linarith
    · have h2f : BddBelow ((fun v ↦ f v + f v) '' s) := by
        obtain ⟨b, hb⟩ := hf
        refine ⟨b + b, ?_⟩
        rintro _ ⟨v, hv, rfl⟩
        exact add_le_add (hb ⟨v, hv, rfl⟩) (hb ⟨v, hv, rfl⟩)
      have hhalf : sInf ((fun v ↦ f v + f v) '' s) / 2 ≤ sInf (f '' s) := by
        refine le_csInf ⟨f v₀, v₀, hv₀, rfl⟩ ?_
        rintro _ ⟨v, hv, rfl⟩
        have hle : sInf ((fun w ↦ f w + f w) '' s) ≤ f v + f v := csInf_le h2f ⟨v, hv, rfl⟩
        linarith
      linarith

private lemma sInf_image_sup_zero {W : Type*} {f : W → ℝ} {s : Set W}
    (hf : BddBelow (f '' s)) :
    sInf (f '' s) ⊔ 0 = sInf ((fun v ↦ f v ⊔ 0) '' s) := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨v₀, hv₀⟩
  · simp [Real.sInf_empty]
  · have hsup_bdd : BddBelow ((fun v ↦ f v ⊔ 0) '' s) :=
      ⟨0, by rintro _ ⟨v, _, rfl⟩; exact le_sup_right⟩
    refine le_antisymm (sup_le ?_ ?_) ?_
    · refine le_csInf ⟨f v₀ ⊔ 0, v₀, hv₀, rfl⟩ ?_
      rintro _ ⟨v, hv, rfl⟩
      exact (csInf_le hf ⟨v, hv, rfl⟩).trans le_sup_left
    · refine le_csInf ⟨f v₀ ⊔ 0, v₀, hv₀, rfl⟩ ?_
      rintro _ ⟨v, hv, rfl⟩
      exact le_sup_right
    · by_cases h0 : 0 ≤ sInf (f '' s)
      · have heq : (fun v ↦ f v ⊔ 0) '' s = f '' s := by
          ext y
          constructor
          · rintro ⟨v, hv, rfl⟩
            have hfv : 0 ≤ f v := h0.trans (csInf_le hf ⟨v, hv, rfl⟩)
            exact ⟨v, hv, (sup_eq_left.mpr hfv).symm⟩
          · rintro ⟨v, hv, rfl⟩
            have hfv : 0 ≤ f v := h0.trans (csInf_le hf ⟨v, hv, rfl⟩)
            exact ⟨v, hv, sup_eq_left.mpr hfv⟩
        rw [heq]
        exact le_sup_left
      · push Not at h0
        have hex : ∃ v ∈ s, f v < 0 := by
          by_contra! hall
          exact h0.not_ge (le_csInf ⟨f v₀, v₀, hv₀, rfl⟩ fun y ⟨v, hv, hy⟩ ↦ hy ▸ hall v hv)
        obtain ⟨v, hv, hfv⟩ := hex
        have hle0 : sInf ((fun w ↦ f w ⊔ 0) '' s) ≤ 0 := by
          calc sInf ((fun w ↦ f w ⊔ 0) '' s) ≤ f v ⊔ 0 := csInf_le hsup_bdd ⟨v, hv, rfl⟩
            _ = 0 := sup_eq_right.mpr hfv.le
        exact hle0.trans le_sup_right

private lemma sInf_image_inf {W : Type*} {f g : W → ℝ} {s : Set W}
    (hf : BddBelow (f '' s)) (hg : BddBelow (g '' s)) :
    sInf (f '' s) ⊓ sInf (g '' s) = sInf ((fun v ↦ f v ⊓ g v) '' s) := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨v₀, hv₀⟩
  · simp [Real.sInf_empty]
  · obtain ⟨bf, hbf⟩ := hf
    obtain ⟨bg, hbg⟩ := hg
    have hinf_bdd : BddBelow ((fun v ↦ f v ⊓ g v) '' s) :=
      ⟨bf ⊓ bg, by rintro _ ⟨v, hv, rfl⟩; exact inf_le_inf (hbf ⟨v, hv, rfl⟩) (hbg ⟨v, hv, rfl⟩)⟩
    refine le_antisymm ?_ (le_inf ?_ ?_)
    · refine le_csInf ⟨f v₀ ⊓ g v₀, v₀, hv₀, rfl⟩ ?_
      rintro _ ⟨v, hv, rfl⟩
      exact inf_le_inf (csInf_le ⟨bf, hbf⟩ ⟨v, hv, rfl⟩) (csInf_le ⟨bg, hbg⟩ ⟨v, hv, rfl⟩)
    · refine le_csInf ⟨f v₀, v₀, hv₀, rfl⟩ ?_
      rintro _ ⟨v, hv, rfl⟩
      exact (csInf_le hinf_bdd ⟨v, hv, rfl⟩).trans inf_le_left
    · refine le_csInf ⟨g v₀, v₀, hv₀, rfl⟩ ?_
      rintro _ ⟨v, hv, rfl⟩
      exact (csInf_le hinf_bdd ⟨v, hv, rfl⟩).trans inf_le_right

private lemma sInf_image_const_neg_one_abs_inf {W : Type*} {g : W → ℝ} {s : Set W} :
    |sInf ((fun _ : W ↦ (-1 : ℝ)) '' s) - (-1)| ⊓ |sInf (g '' s)| = 0 := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨v₀, hv₀⟩
  · simp [Real.sInf_empty]
  · have heq : (fun _ : W ↦ (-1 : ℝ)) '' s = {(-1 : ℝ)} := by
      ext y
      simp only [Set.mem_image, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ ⟨v₀, hv₀, h.symm⟩⟩
    rw [heq, csInf_singleton, sub_self, abs_zero]
    exact inf_eq_left.mpr (abs_nonneg _)

private lemma neg_sInf_image_const_neg_one {W : Type*} {s : Set W} :
    -sInf ((fun _ : W ↦ (-1 : ℝ)) '' s) = sInf ((fun _ : W ↦ (1 : ℝ)) '' s) := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨v₀, hv₀⟩
  · simp [Real.sInf_empty]
  · have h1 : (fun _ : W ↦ (-1 : ℝ)) '' s = {(-1 : ℝ)} := by
      ext y
      simp only [Set.mem_image, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ ⟨v₀, hv₀, h.symm⟩⟩
    have h2 : (fun _ : W ↦ (1 : ℝ)) '' s = {(1 : ℝ)} := by
      ext y
      simp only [Set.mem_image, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ ⟨v₀, hv₀, h.symm⟩⟩
    rw [h1, h2, csInf_singleton, csInf_singleton, neg_neg]

end RealInfHelpers

namespace BoundedKripkeModel

universe u

private lemma bddBelow_eval_image (M : BoundedKripkeModel.{u}) (φ : PointedModalFormula)
    (u : M.W) : BddBelow ((fun v ↦ M.eval φ v) '' {v : M.W | M.rel u v}) := by
  obtain ⟨r, _, hmem⟩ := M.bounded_eval φ
  exact ⟨-r, by rintro _ ⟨v, _, rfl⟩; exact (hmem v).1⟩

/-- Kripke soundness law `(i)`:
`M.eval (.box (ψ.sub φ)) u ≤ M.eval (.box ψ) u - M.eval (.box φ) u`. -/
theorem eval_box_sub_le (M : BoundedKripkeModel.{u}) (u : M.W) (φ ψ : PointedModalFormula) :
    M.eval (.box (ψ.sub φ)) u ≤ M.eval (.box ψ) u - M.eval (.box φ) u := by
  simp only [eval_box]
  have hsub : (fun v ↦ M.eval (ψ.sub φ) v) = (fun v ↦ M.eval ψ v - M.eval φ v) :=
    funext fun v ↦ M.eval_sub ψ φ v
  have hbdd : BddBelow ((fun v ↦ M.eval ψ v - M.eval φ v) '' {v : M.W | M.rel u v}) :=
    hsub ▸ bddBelow_eval_image M (ψ.sub φ) u
  rw [hsub]
  exact sInf_image_sub_le (bddBelow_eval_image M φ u) hbdd

/-- Kripke soundness law `(ii)`:
`M.eval (.box φ) u + M.eval (.box φ) u = M.eval (.box (.add φ φ)) u`. -/
theorem eval_box_add_self (M : BoundedKripkeModel.{u}) (u : M.W) (φ : PointedModalFormula) :
    M.eval (.box φ) u + M.eval (.box φ) u = M.eval (.box (.add φ φ)) u := by
  simp only [eval_box, eval_add]
  exact sInf_image_add_self (bddBelow_eval_image M φ u)

/-- Kripke soundness law `(iii)`: `M.eval (.box φ) u ⊔ 0 = M.eval (.box (.sup φ .zero)) u`. -/
theorem eval_box_sup_zero (M : BoundedKripkeModel.{u}) (u : M.W) (φ : PointedModalFormula) :
    M.eval (.box φ) u ⊔ 0 = M.eval (.box (.sup φ .zero)) u := by
  simp only [eval_box, eval_sup, eval_zero]
  exact sInf_image_sup_zero (bddBelow_eval_image M φ u)

/-- Kripke soundness law `(iv)`:
`M.eval (.box φ) u ⊓ M.eval (.box ψ) u = M.eval (.box (.inf φ ψ)) u`. -/
theorem eval_box_inf (M : BoundedKripkeModel.{u}) (u : M.W) (φ ψ : PointedModalFormula) :
    M.eval (.box φ) u ⊓ M.eval (.box ψ) u = M.eval (.box (.inf φ ψ)) u := by
  simp only [eval_box, eval_inf]
  exact sInf_image_inf (bddBelow_eval_image M φ u) (bddBelow_eval_image M ψ u)

/-- Kripke soundness law `(v)`: `M.eval (.inf ((.box .point).sub .point).abs (.box φ).abs) u = 0`.
-/
theorem eval_abs_box_point_sub_inf_abs_box (M : BoundedKripkeModel.{u}) (u : M.W)
    (φ : PointedModalFormula) :
    M.eval (.inf ((PointedModalFormula.box .point).sub .point).abs
      (PointedModalFormula.box φ).abs) u = 0 := by
  simp only [eval_inf, eval_abs, eval_sub, eval_point, eval_box]
  exact sInf_image_const_neg_one_abs_inf

/-- Kripke soundness law `(vi)`: `M.eval (.neg (.box .point)) u = M.eval (.box (.neg .point)) u`. -/
theorem eval_neg_box_point (M : BoundedKripkeModel.{u}) (u : M.W) :
    M.eval (.neg (.box .point)) u = M.eval (.box (.neg .point)) u := by
  simp only [eval_neg, eval_box, eval_point, neg_neg]
  exact neg_sInf_image_const_neg_one

end BoundedKripkeModel

/-! ### Basic Identities of Modal and Pointed Modal Abelian $\ell$-Groups -/

namespace IsModalAbelianLGroup

variable {A : Type*} [AddCommGroup A] [Lattice A] [IsOrderedAddMonoid A]
  {box : A → A} [IsModalAbelianLGroup box]

/-- In any modal Abelian $\ell$-group, `box 0 = 0`. -/
theorem box_zero : box (0 : A) = 0 := by
  have h := box_add_self (box := box) (0 : A)
  rw [add_zero] at h
  exact left_eq_add.mp h

/-- In any modal Abelian $\ell$-group, `box ((2 ^ k) • x) = (2 ^ k) • box x` for all `k : ℕ`. -/
theorem box_two_pow_nsmul (k : ℕ) (x : A) : box ((2 ^ k) • x) = (2 ^ k) • box x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, mul_nsmul, two_nsmul, box_add_self (box := box), ih, ← two_nsmul, ← mul_nsmul,
      ← pow_succ]

/-- In any modal Abelian $\ell$-group, `box` preserves nonnegativity: `0 ≤ x → 0 ≤ box x`. -/
theorem box_nonneg {x : A} (hx : 0 ≤ x) : 0 ≤ box x := by
  have h := box_sup_zero (box := box) x
  rw [sup_eq_left.mpr hx] at h
  exact h ▸ le_sup_right

/-- In any modal Abelian $\ell$-group, `box` is monotone: `x ≤ y → box x ≤ box y`. -/
theorem box_mono {x y : A} (hxy : x ≤ y) : box x ≤ box y := by
  have h0 : 0 ≤ box (y - x) := box_nonneg (sub_nonneg.mpr hxy)
  exact sub_nonneg.mp (h0.trans (box_sub_le x y))

end IsModalAbelianLGroup

namespace IsPointedModalAbelianLGroup

variable {A : Type*} [AddCommGroup A] [Lattice A] [IsOrderedAddMonoid A]
  {box : A → A} {p : A} [IsPointedModalAbelianLGroup box p]

/-- In any pointed modal Abelian $\ell$-group, `box (x + p) = box x + box p`. -/
theorem box_add_point (x : A) : box (x + p) = box x + box p := by
  refine le_antisymm ?_ ?_
  · calc box (x + p) = box (x - (-p)) := by rw [sub_neg_eq_add]
      _ ≤ box x - box (-p) := IsModalAbelianLGroup.box_sub_le (-p) x
      _ = box x + box p := by rw [box_neg_point (box := box), sub_neg_eq_add]
  · refine le_sub_iff_add_le.mp ?_
    calc box x = box ((x + p) - p) := by rw [add_sub_cancel_right]
      _ ≤ box (x + p) - box p := IsModalAbelianLGroup.box_sub_le p (x + p)

/-- In any pointed modal Abelian $\ell$-group, `box (x - p) = box x - box p`. -/
theorem box_sub_point (x : A) : box (x - p) = box x - box p := by
  refine eq_sub_of_add_eq ?_
  rw [← box_add_point (box := box), sub_add_cancel]

/-- In any pointed modal Abelian $\ell$-group, `box (x + z • p) = box x + z • box p` for every
`z : ℤ`. -/
theorem box_add_zsmul_point (x : A) (z : ℤ) : box (x + z • p) = box x + z • box p := by
  have hnat : ∀ n : ℕ, ∀ y : A, box (y + n • p) = box y + n • box p := by
    intro n
    induction n with
    | zero => intro y; simp
    | succ n ih =>
      intro y
      rw [succ_nsmul, ← add_assoc, box_add_point (box := box), ih, add_assoc, ← succ_nsmul]
  have hsubnat : ∀ n : ℕ, ∀ y : A, box (y - n • p) = box y - n • box p := by
    intro n
    induction n with
    | zero => intro y; simp
    | succ n ih =>
      intro y
      rw [succ_nsmul, sub_add_eq_sub_sub, box_sub_point (box := box), ih, ← sub_add_eq_sub_sub,
        ← succ_nsmul]
  cases z with
  | ofNat n => simp only [Int.ofNat_eq_natCast, natCast_zsmul, hnat]
  | negSucc n =>
    simp_rw [negSucc_zsmul, ← sub_eq_add_neg]
    exact hsubnat (n + 1) x

/-- In any pointed modal Abelian $\ell$-group, `box (x ⊔ p) = box x ⊔ box p`. -/
theorem box_sup_point (x : A) : box (x ⊔ p) = box x ⊔ box p := by
  calc box (x ⊔ p) = box (((x - p) ⊔ 0) + p) := by rw [sup_add, sub_add_cancel, zero_add]
    _ = box ((x - p) ⊔ 0) + box p := box_add_point ((x - p) ⊔ 0)
    _ = (box (x - p) ⊔ 0) + box p := by rw [IsModalAbelianLGroup.box_sup_zero (box := box)]
    _ = (box (x - p) + box p) ⊔ (0 + box p) := by rw [sup_add]
    _ = box x ⊔ box p := by rw [box_sub_point (box := box), sub_add_cancel, zero_add]

/-- In any negatively pointed modal Abelian $\ell$-group (`p ≤ 0`), `p ≤ box p`. -/
theorem point_le_box_point (hp : p ≤ 0) : p ≤ box p := by
  have hsub_inf : |box p| - (|box p| ⊓ |box p - p|) = (|box p| - |box p - p|) ⊔ 0 := by
    calc |box p| - (|box p| ⊓ |box p - p|) = |box p| + -(|box p| ⊓ |box p - p|) :=
          sub_eq_add_neg _ _
      _ = |box p| + (-|box p| ⊔ -|box p - p|) := by rw [neg_inf]
      _ = (|box p| + -|box p|) ⊔ (|box p| + -|box p - p|) := by rw [add_sup]
      _ = 0 ⊔ (|box p| - |box p - p|) := by rw [add_neg_cancel, ← sub_eq_add_neg]
      _ = (|box p| - |box p - p|) ⊔ 0 := sup_comm _ _
  have htri : |box p| - |box p - p| ≤ |p| :=
    sub_le_iff_le_add'.mpr (by simpa only [sub_add_cancel] using abs_add_le (box p - p) p)
  have habs_le : |box p| ≤ |p| := by
    have h1 : |box p| = (|box p| - |box p - p|) ⊔ 0 := by
      rw [← hsub_inf, abs_box_inf_abs_box_sub p, sub_zero]
    rw [h1]
    exact sup_le htri (abs_nonneg p)
  have hbp0 : box p ≤ 0 :=
    (IsModalAbelianLGroup.box_mono hp).trans_eq IsModalAbelianLGroup.box_zero
  rw [abs_of_nonpos hbp0, abs_of_nonpos hp] at habs_le
  exact neg_le_neg_iff.mp habs_le

/-- In any pointed modal Abelian $\ell$-group, `box (-(k • p)) = -box (k • p)` for every
`k : ℕ`. -/
theorem box_neg_nsmul_point (k : ℕ) : box (-(k • p)) = -box (k • p) := by
  have h1 : box (-(k • p)) = -(k • box p) := by
    simpa [IsModalAbelianLGroup.box_zero, neg_zsmul] using
      box_add_zsmul_point (box := box) 0 (-(k : ℤ))
  have h2 : box (k • p) = k • box p := by
    simpa [IsModalAbelianLGroup.box_zero] using box_add_zsmul_point (box := box) 0 (k : ℤ)
  rw [h1, h2]

/-- Parenthesized `(A5*)` holds in every pointed modal Abelian $\ell$-group:
`|box x| ⊓ |box (x + x - p) - (box x + box x - p)| = 0`. -/
theorem abs_box_inf_abs_box_sub_paren (x : A) :
    |box x| ⊓ |box (x + x - p) - (box x + box x - p)| = 0 := by
  have hbox : box (x + x - p) - (box x + box x - p) = -(box p - p) := by
    rw [box_sub_point (box := box), IsModalAbelianLGroup.box_add_self (box := box)]
    abel
  rw [hbox, abs_neg]
  exact abs_box_inf_abs_box_sub x

end IsPointedModalAbelianLGroup

/-- Counterexample to `p ≤ box p` when `p ≤ 0` is omitted: `ℝ` with `p = 1 > 0` and `box = 0`
is a strongly pointed modal Abelian $\ell$-group satisfying `1 > box 1`. -/
theorem not_point_le_box_point_real_one_zero :
    IsPointedModalAbelianLGroup (fun _ : ℝ ↦ (0 : ℝ)) (1 : ℝ) ∧
      IsPointedStrongUnit (1 : ℝ) ∧
      ¬ (1 : ℝ) ≤ (fun _ : ℝ ↦ (0 : ℝ)) (1 : ℝ) := by
  refine ⟨inferInstance, fun a ↦ ?_, by norm_num⟩
  obtain ⟨z, hz⟩ := exists_int_gt a
  exact ⟨z, by simpa only [zsmul_eq_mul, mul_one] using hz.le⟩

/-- Axiom `(A1)` (`∀ x y, box (y - x) ≤ box y - box x`) is equivalent to superadditivity `(A1*)`
(`∀ x y, box x + box y ≤ box (x + y)`) in every Abelian $\ell$-group. -/
theorem isModalAbelianLGroup_iff_add_le {A : Type*} [AddCommGroup A] [Lattice A]
    [IsOrderedAddMonoid A] (box : A → A) :
    (∀ x y : A, box (y - x) ≤ box y - box x) ↔ (∀ x y : A, box x + box y ≤ box (x + y)) := by
  refine ⟨fun h x y ↦ ?_, fun h x y ↦ ?_⟩
  · exact le_sub_iff_add_le.mp (by simpa only [add_sub_cancel_right] using h y (x + y))
  · exact le_sub_iff_add_le.mpr (by simpa only [sub_add_cancel] using h (y - x) x)

/-- Superadditivity characterization of `IsModalAbelianLGroup`, replacing `(A1)` by `(A1*)`. -/
theorem isModalAbelianLGroup_iff_superadd {A : Type*} [AddCommGroup A] [Lattice A]
    [IsOrderedAddMonoid A] (box : A → A) :
    IsModalAbelianLGroup box ↔
      (∀ x y : A, box x + box y ≤ box (x + y)) ∧
      (∀ x : A, box (x + x) = box x + box x) ∧
      (∀ x : A, box (x ⊔ 0) = box x ⊔ 0) ∧
      (∀ x : A, box (x ⊓ 0) = box x ⊓ 0) :=
  isModalAbelianLGroup_iff.trans (and_congr_left fun _ ↦ isModalAbelianLGroup_iff_add_le box)

/-- Counterexample to the literal (unparenthesized) formula of `(A5*)` on `ℝ_{-1}` with
`box = id` at `x = 1`. -/
theorem not_A5_star_literal_real_id :
    |id (1 : ℝ)| ⊓ |id ((1 : ℝ) + 1 - (-1)) - id 1 + id 1 - (-1)| ≠ 0 := by
  norm_num

/-- Counterexample showing that even parenthesized `(A5*)` does not replace `(A6)`: on `ℤ` with
`p = -1` and `box x = x ⊓ 0`, axioms `(A1)`–`(A5)` and parenthesized `(A5*)` hold for all `x : ℤ`,
yet `(A6)` fails (`box (-(-1)) ≠ -box (-1)`). -/
theorem intInfZeroBox_isPointed_A1_to_A5_and_A5_star_paren_not_A6 :
    (-1 : ℤ) ≤ 0 ∧
      IsPointedStrongUnit (-1 : ℤ) ∧
      IsModalAbelianLGroup (fun x : ℤ ↦ x ⊓ 0) ∧
      (∀ x : ℤ, |(x ⊓ 0 : ℤ)| ⊓ |((-1 : ℤ) ⊓ 0) - (-1)| = 0) ∧
      (∀ x : ℤ,
        |(x ⊓ 0 : ℤ)| ⊓ |((x + x - (-1)) ⊓ 0) - ((x ⊓ 0) + (x ⊓ 0) - (-1))| = 0) ∧
      ((-(-1 : ℤ)) ⊓ 0) ≠ -((-1 : ℤ) ⊓ 0) := by
  refine ⟨by decide, fun a ↦ ⟨-a, by simp⟩, ?_, ?_, ?_, by decide⟩
  · rw [isModalAbelianLGroup_iff]
    refine ⟨fun x y ↦ ?_, fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
    · simp only [min_def]; split_ifs <;> omega
    · simp only [min_def]; split_ifs <;> omega
    · simp only [max_def, min_def]; split_ifs <;> omega
    · rfl
  · intro x
    simp only [min_def, abs, max_def]
    split_ifs <;> omega
  · intro x
    simp only [min_def, abs, max_def]
    split_ifs <;> omega

/-! ### Complex Algebras, Algebraic Soundness, and Canonical Frames -/

section ComplexAlgebraAndSoundness

universe u

private lemma bddBelow_complex_image (F : KripkeFrame.{u}) (f : ComplexAlgebra F) (u : F.W) :
    BddBelow ((f : F.W → ℝ) '' {v : F.W | F.rel u v}) := by
  obtain ⟨n, hn⟩ := f.2
  refine ⟨-(n : ℝ), ?_⟩
  rintro _ ⟨v, _, rfl⟩
  have hv := hn v
  simp only [nsmul_eq_mul, mul_one] at hv
  exact (abs_le.mp hv).1

/-- Every complex algebra `ComplexAlgebra F` equipped with `complexBox F` and `complexPoint F` is a
pointed modal Abelian $\ell$-group. -/
instance instIsPointedModalAbelianLGroupComplexBox (F : KripkeFrame.{u}) :
    IsPointedModalAbelianLGroup (complexBox F) (complexPoint F) where
  box_sub_le f g u := by
    change (complexBox F (g - f) : F.W → ℝ) u ≤
      (complexBox F g : F.W → ℝ) u - (complexBox F f : F.W → ℝ) u
    rw [coe_complexBox, coe_complexBox, coe_complexBox]
    exact sInf_image_sub_le (bddBelow_complex_image F f u)
      (bddBelow_complex_image F (g - f) u)
  box_add_self f := Subtype.ext <| funext fun u ↦ by
    change (complexBox F (f + f) : F.W → ℝ) u =
      (complexBox F f : F.W → ℝ) u + (complexBox F f : F.W → ℝ) u
    rw [coe_complexBox, coe_complexBox]
    exact (sInf_image_add_self (bddBelow_complex_image F f u)).symm
  box_sup_zero f := Subtype.ext <| funext fun u ↦ by
    simp_rw [coe_complexBox, AddSubgroup.coe_sup_boundedPi, Pi.sup_apply]
    change sInf ((fun v ↦ (f : F.W → ℝ) v ⊔ 0) '' {v : F.W | F.rel u v}) =
      sInf ((f : F.W → ℝ) '' {v : F.W | F.rel u v}) ⊔ 0
    exact (sInf_image_sup_zero (bddBelow_complex_image F f u)).symm
  box_inf_zero f := Subtype.ext <| funext fun u ↦ by
    simp_rw [coe_complexBox, AddSubgroup.coe_inf_boundedPi, Pi.inf_apply]
    change sInf ((fun v ↦ (f : F.W → ℝ) v ⊓ 0) '' {v : F.W | F.rel u v}) =
      sInf ((f : F.W → ℝ) '' {v : F.W | F.rel u v}) ⊓ 0
    have h0 : sInf ((fun _ : F.W ↦ (0 : ℝ)) '' {v : F.W | F.rel u v}) = 0 := by
      rcases ({v : F.W | F.rel u v}).eq_empty_or_nonempty with hem | ⟨v₀, hv₀⟩
      · simp [hem, Real.sInf_empty]
      · have heq : (fun _ : F.W ↦ (0 : ℝ)) '' {v : F.W | F.rel u v} = {(0 : ℝ)} := by
          ext y
          simp only [Set.mem_image, Set.mem_singleton_iff]
          exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ ⟨v₀, hv₀, h.symm⟩⟩
        rw [heq, csInf_singleton]
    conv_rhs => rw [← h0]
    exact (sInf_image_inf (bddBelow_complex_image F f u)
      ⟨0, by rintro _ ⟨_, _, rfl⟩; exact le_rfl⟩).symm
  abs_box_inf_abs_box_sub f := Subtype.ext <| funext fun u ↦ by
    rw [AddSubgroup.coe_inf_boundedPi, Pi.inf_apply]
    have habs : ∀ g : ComplexAlgebra F, ((|g| : ComplexAlgebra F) : F.W → ℝ) u =
        |(g : F.W → ℝ) u| := fun g ↦ by
      change ((g ⊔ -g : ComplexAlgebra F) : F.W → ℝ) u = _
      rw [AddSubgroup.coe_sup_boundedPi, Pi.sup_apply, AddSubgroup.coe_neg, Pi.neg_apply]
      rfl
    rw [habs, habs, coe_complexBox]
    change |sInf ((f : F.W → ℝ) '' {v : F.W | F.rel u v})| ⊓
      |(complexBox F (complexPoint F) : F.W → ℝ) u - (complexPoint F : F.W → ℝ) u| = 0
    rw [coe_complexBox]
    simp_rw [coe_complexPoint]
    rw [inf_comm]
    exact sInf_image_const_neg_one_abs_inf
  box_neg_point := Subtype.ext <| funext fun u ↦ by
    change (complexBox F (-complexPoint F) : F.W → ℝ) u =
      -(complexBox F (complexPoint F) : F.W → ℝ) u
    rw [coe_complexBox, coe_complexBox]
    simp_rw [AddSubgroup.coe_neg, Pi.neg_apply, coe_complexPoint, neg_neg]
    exact neg_sInf_image_const_neg_one.symm

/-- Constructor-headed companion instance so typeclass synthesis succeeds on transparent
`KripkeFrame` terms `⟨W, rel⟩`. -/
instance instIsPointedModalAbelianLGroupComplexBoxMk {W : Type u} [Nonempty W]
    (rel : W → W → Prop) :
    IsPointedModalAbelianLGroup (complexBox ⟨W, rel⟩) (complexPoint ⟨W, rel⟩) :=
  instIsPointedModalAbelianLGroupComplexBox ⟨W, rel⟩

/-- The distinguished point `complexPoint F` of `ComplexAlgebra F` is nonpositive. -/
theorem complexPoint_nonpos (F : KripkeFrame.{u}) : complexPoint F ≤ 0 := fun u ↦ by
  change (complexPoint F : F.W → ℝ) u ≤ 0
  rw [coe_complexPoint]
  norm_num

/-- The distinguished point `complexPoint F` is a pointed strong unit of `ComplexAlgebra F`. -/
theorem isPointedStrongUnit_complexPoint (F : KripkeFrame.{u}) :
    IsPointedStrongUnit (complexPoint F) := by
  rw [isPointedStrongUnit_iff]
  intro a
  obtain ⟨n, hn⟩ := a.2
  refine ⟨-(n : ℤ), fun u ↦ ?_⟩
  have hnu := hn u
  simp only [nsmul_eq_mul, mul_one] at hnu
  change (a : F.W → ℝ) u ≤ ((-(n : ℤ) • complexPoint F : ComplexAlgebra F) : F.W → ℝ) u
  have hval : ((-(n : ℤ) • complexPoint F : ComplexAlgebra F) : F.W → ℝ) u = (n : ℝ) := by
    rw [AddSubgroup.coe_zsmul, Pi.smul_apply, coe_complexPoint, neg_zsmul, natCast_zsmul,
      nsmul_eq_mul, mul_neg_one, neg_neg]
  rw [hval]
  exact (le_abs_self _).trans hnu

/-- Non-degenerate two-world Kripke frame witness showing that `ComplexAlgebra` admits a
strongly negatively pointed modal Abelian $\ell$-group structure whose modality is neither `id`
nor `0`. -/
theorem complexAlgebra_twoWorld_nondegenerate :
    let F : KripkeFrame.{0} := ⟨Bool, fun u v ↦ u = false ∧ v = true⟩
    IsPointedModalAbelianLGroup (complexBox F) (complexPoint F) ∧
      complexPoint F ≤ 0 ∧
      IsPointedStrongUnit (complexPoint F) ∧
      complexPoint F ≠ 0 ∧
      complexBox F ≠ id ∧
      complexBox F ≠ 0 := by
  let F : KripkeFrame.{0} := ⟨Bool, fun u v ↦ u = false ∧ v = true⟩
  refine ⟨inferInstance, complexPoint_nonpos F, isPointedStrongUnit_complexPoint F, ?_, ?_, ?_⟩
  · intro h0
    have h := congrArg (fun f : ComplexAlgebra F ↦ (f : Bool → ℝ) false) h0
    rw [coe_complexPoint] at h
    norm_num at h
  · intro hid
    let one : ComplexAlgebra F := AddSubgroup.boundedPiUnit fun _ ↦ zero_le_one
    have h := congrArg (fun b : ComplexAlgebra F → ComplexAlgebra F ↦ (b one : Bool → ℝ) true) hid
    rw [coe_complexBox] at h
    have hem : ({v : Bool | F.rel true v} : Set Bool) = ∅ := by
      ext v; simp [F]
    rw [hem, Set.image_empty, Real.sInf_empty] at h
    change (0 : ℝ) = 1 at h
    norm_num at h
  · intro hzero
    let one : ComplexAlgebra F := AddSubgroup.boundedPiUnit fun _ ↦ zero_le_one
    have h := congrArg (fun b : ComplexAlgebra F → ComplexAlgebra F ↦ (b one : Bool → ℝ) false)
      hzero
    rw [coe_complexBox] at h
    have hsing : ((one : Bool → ℝ) '' {v : Bool | F.rel false v}) = {(1 : ℝ)} := by
      ext y
      simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_singleton_iff, F]
      constructor
      · rintro ⟨v, ⟨_, rfl⟩, rfl⟩; rfl
      · rintro rfl; exact ⟨true, ⟨trivial, rfl⟩, rfl⟩
    rw [hsing, csInf_singleton] at h
    change (1 : ℝ) = 0 at h
    norm_num at h

/-- Formula evaluation in a bounded Kripke model `M` coincides pointwise with algebraic evaluation
in the complex algebra `ComplexAlgebra M.toKripkeFrame`. -/
theorem BoundedKripkeModel.eval_eq_coe_evalAlg_complexAlgebra (M : BoundedKripkeModel.{u})
    {e : ℕ → ComplexAlgebra M.toKripkeFrame}
    (he : ∀ i (w : M.W), (e i : M.W → ℝ) w = M.val w i)
    (φ : PointedModalFormula) (u : M.W) :
    M.eval φ u =
      ((φ.evalAlg (complexBox M.toKripkeFrame) (complexPoint M.toKripkeFrame) e :
        ComplexAlgebra M.toKripkeFrame) : M.W → ℝ) u := by
  suffices h : ∀ w : M.W, M.eval φ w =
      ((φ.evalAlg (complexBox M.toKripkeFrame) (complexPoint M.toKripkeFrame) e :
        ComplexAlgebra M.toKripkeFrame) : M.W → ℝ) w from h u
  induction φ with
  | var i => intro w; simp [he i w]
  | zero => intro w; simp
  | point => intro w; simp
  | add φ ψ ih1 ih2 => intro w; simp [ih1 w, ih2 w]
  | neg φ ih => intro w; simp [ih w]
  | sup φ ψ ih1 ih2 => intro w; simp [ih1 w, ih2 w]
  | inf φ ψ ih1 ih2 => intro w; simp [ih1 w, ih2 w]
  | box φ ih =>
    intro w
    simp only [BoundedKripkeModel.eval_box, PointedModalFormula.evalAlg_box, coe_complexBox]
    congr 1
    ext y
    simp [ih]

/-- **Algebraic Soundness**: every formula valid in the variety $\mathsf{mAb}_{\mathsf{p}}^-$ is
valid in all bounded real-valued Kripke models. -/
theorem soundness_full_variety (φ : PointedModalFormula) :
    VarietyValid.{u} φ → KripkeValid.{u} φ := by
  rw [varietyValid_iff, kripkeValid_iff]
  intro hV M u
  rw [BoundedKripkeModel.satisfies_iff]
  classical
  have hmem : ∀ i : ℕ, ∃ n : ℕ, ∀ w : M.W, |M.val w i| ≤ n • (1 : ℝ) := fun i ↦ by
    obtain ⟨r, _, hr⟩ := M.bounded i
    obtain ⟨n, hn⟩ := exists_nat_ge r
    refine ⟨n, fun w ↦ ?_⟩
    rw [nsmul_eq_mul, mul_one]
    exact (abs_le.mpr (hr w)).trans hn
  let e : ℕ → ComplexAlgebra M.toKripkeFrame := fun i ↦
    ⟨fun w ↦ M.val w i, (hmem i).choose, (hmem i).choose_spec⟩
  have he : ∀ i (w : M.W), (e i : M.W → ℝ) w = M.val w i := fun _ _ ↦ rfl
  have halg : 0 ≤ φ.evalAlg (complexBox M.toKripkeFrame) (complexPoint M.toKripkeFrame) e :=
    hV (ComplexAlgebra M.toKripkeFrame) (complexBox M.toKripkeFrame)
      (complexPoint M.toKripkeFrame) (complexPoint_nonpos M.toKripkeFrame) e
  rw [BoundedKripkeModel.eval_eq_coe_evalAlg_complexAlgebra M he φ u]
  exact halg u

end ComplexAlgebraAndSoundness

section CanonicalFrames

universe u

/-- The *canonical Kripke frame* `⟨Hom(A_p, ℝ_{-1}), R_□⟩` of a strongly negatively pointed modal
Abelian $\ell$-group `(A, box, p)` with `p ≠ 0`. -/
def canonicalFrame (A : Type u) [AddCommGroup A] [Lattice A] [IsOrderedAddMonoid A]
    (box : A → A) (p : A) (hp_neg : p ≤ 0) (hp_unit : IsPointedStrongUnit p)
    (hp_ne : p ≠ 0) : KripkeFrame.{u} where
  W := PointedLatticeAddMonoidHom A ℝ p (-1)
  nonempty := PointedLatticeAddMonoidHom.nonempty_real hp_neg hp_unit hp_ne
  rel := canonicalRel box p

/-- Accessibility characterization of `canonicalFrame`. -/
@[simp, grind =] lemma canonicalFrame_rel (A : Type u) [AddCommGroup A] [Lattice A]
    [IsOrderedAddMonoid A] (box : A → A) (p : A) (hp_neg : p ≤ 0)
    (hp_unit : IsPointedStrongUnit p) (hp_ne : p ≠ 0)
    (u v : PointedLatticeAddMonoidHom A ℝ p (-1)) :
    (canonicalFrame A box p hp_neg hp_unit hp_ne).rel u v ↔ canonicalRel box p u v :=
  Iff.rfl

/-- The *canonical bounded Kripke model* on `canonicalFrame` induced by an algebraic assignment
`e : ℕ → A`, with valuation `(u, i) ↦ u (e i)`. -/
def canonicalModel (A : Type u) [AddCommGroup A] [Lattice A] [IsOrderedAddMonoid A]
    (box : A → A) (p : A) (hp_neg : p ≤ 0) (hp_unit : IsPointedStrongUnit p)
    (hp_ne : p ≠ 0) (e : ℕ → A) : BoundedKripkeModel.{u} :=
  { toKripkeFrame := canonicalFrame A box p hp_neg hp_unit hp_ne
    val := fun (u : PointedLatticeAddMonoidHom A ℝ p (-1)) i ↦ u (e i)
    bounded := fun i ↦ by
      obtain ⟨n, hlo, hhi⟩ :=
        (isStrongOrderUnit_iff_neg_nsmul_le_and_le.mp
          ((isPointedStrongUnit_iff_isStrongOrderUnit_neg hp_neg).mp hp_unit)).2 (e i)
      refine ⟨(n : ℝ) + 1, by positivity, fun (u : PointedLatticeAddMonoidHom A ℝ p (-1)) ↦ ?_⟩
      have hu_neg : u (-p) = 1 := by rw [map_neg, u.map_point, neg_neg]
      have h1 : -((n : ℝ) + 1) ≤ u (e i) := by
        have hm := OrderHomClass.mono u hlo
        rw [map_neg, map_nsmul, hu_neg, nsmul_eq_mul, mul_one] at hm
        linarith
      have h2 : u (e i) ≤ (n : ℝ) + 1 := by
        have hm := OrderHomClass.mono u hhi
        rw [map_nsmul, hu_neg, nsmul_eq_mul, mul_one] at hm
        linarith
      exact ⟨h1, h2⟩ }

/-- Underlying Kripke frame of `canonicalModel`. -/
@[simp, grind =] lemma canonicalModel_toKripkeFrame (A : Type u) [AddCommGroup A] [Lattice A]
    [IsOrderedAddMonoid A] (box : A → A) (p : A) (hp_neg : p ≤ 0)
    (hp_unit : IsPointedStrongUnit p) (hp_ne : p ≠ 0) (e : ℕ → A) :
    (canonicalModel A box p hp_neg hp_unit hp_ne e).toKripkeFrame =
      canonicalFrame A box p hp_neg hp_unit hp_ne := rfl

/-- Atomic valuation of `canonicalModel` at homomorphism `u` and variable `i`. -/
@[simp, grind =] lemma canonicalModel_val (A : Type u) [AddCommGroup A] [Lattice A]
    [IsOrderedAddMonoid A] (box : A → A) (p : A) (hp_neg : p ≤ 0)
    (hp_unit : IsPointedStrongUnit p) (hp_ne : p ≠ 0) (e : ℕ → A)
    (u : PointedLatticeAddMonoidHom A ℝ p (-1)) (i : ℕ) :
    (canonicalModel A box p hp_neg hp_unit hp_ne e).val u i = u (e i) := rfl

end CanonicalFrames

end Papers.arxiv_2606_31882
