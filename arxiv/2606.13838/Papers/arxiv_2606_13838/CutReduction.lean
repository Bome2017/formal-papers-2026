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
public import Papers.arxiv_2606_13838.PingPongAction
public import Papers.arxiv_2606_13838.PingPongGeometry
public import Papers.arxiv_2606_13838.Preliminaries

import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith

/-!
# Cut Ping-Pong Action, Support Infimum, and Word Reduction

This file formalizes the first half of Step 3 of Alonso–Rivas (`arXiv:2606.13838`, Section 3)
under standard Lean axioms: the cut representations `cutRhoA`, `cutRhoB`, and `cutRho`,
faithfulness of `cutRho`, the infimum of support `supportInf`, Remark 3.7 for the factor actions,
conjugate-word decomposition `inl a₀ * evalConjList cs`, trajectories `trajPoint`, the word
reduction `redConjList` / `redWord` (Definition 3.8), and Lemma 3.9 (`lem_reduction`).

## Main declarations

- `Papers.arxiv_2606_13838.cutRhoA`, `Papers.arxiv_2606_13838.cutRhoB`,
  `Papers.arxiv_2606_13838.cutRho`: cut representations fixing `(-∞, 0]` (for `A`),
  `(-∞, 1/2]` (for `B`), and `(-∞, 0]` (for `A ∗ B`), together with `cutRho_injective`.
- `Papers.arxiv_2606_13838.supportInf`: infimum of `{x | cutRho A B w x ≠ x}`, together with
  `supportInf_nonneg`, `cutRho_supportInf`, and `exists_cutRho_ne_in_Ioo_right`.
- `Papers.arxiv_2606_13838.supportInf_inl`,
  `Papers.arxiv_2606_13838.one_lt_iff_le_cutRho_inl_of_pos`,
  `Papers.arxiv_2606_13838.supportInf_inr`,
  `Papers.arxiv_2606_13838.one_lt_iff_le_cutRho_inr_of_half_lt`: Remark 3.7 for factors.
- `Papers.arxiv_2606_13838.conjElem`, `Papers.arxiv_2606_13838.evalConjList`,
  `Papers.arxiv_2606_13838.exists_inl_mul_evalConjList`,
  `Papers.arxiv_2606_13838.supportInf_inl_mul_evalConjList_eq_zero`: conjugate-word
  normal form and support infimum `0` when the leading `A`-factor is nontrivial.
- `Papers.arxiv_2606_13838.trajPoint`, `Papers.arxiv_2606_13838.redConjList`,
  `Papers.arxiv_2606_13838.redWord`, `Papers.arxiv_2606_13838.lem_reduction`,
  `Papers.arxiv_2606_13838.exists_Icc_left_redConjList_const`,
  `Papers.arxiv_2606_13838.exists_trajPoint_eq_cutRhoA_half_of_redConjList_jump`,
  `Papers.arxiv_2606_13838.exists_trajPoint_eq_cutRhoA_half_of_redWord_jump`: trajectory,
  reduction at a point (Definition 3.8), and right-neighborhood and jump properties (Lemma 3.9).

## Source correspondence

Corresponds to `Biorders_V6.tex`,
Section 3, Step 3 (lines 557–641):
- Cut action and faithfulness (lines 561–569): `cutRhoA`, `cutRhoB`, `cutRho`,
  `cutRho_eventuallyEq_widetildeRho`, `cutRho_injective`, `supportInf`.
- Remark 3.7 (`\label{rem free orbit under A}`, lines 589–597): `supportInf_inl`,
  `one_lt_iff_le_cutRho_inl_of_pos`, `supportInf_inr`, `one_lt_iff_le_cutRho_inr_of_half_lt`.
- Conjugate-word decomposition (lines 602–611): `conjElem`, `evalConjList`,
  `exists_inl_mul_evalConjList`, `cutRho_conjElem_eq_self_of_le`,
  `cutRho_inl_mul_evalConjList_eq_near_zero`, `supportInf_inl_mul_evalConjList_eq_zero`.
- Definition 3.8 (`\label{def reduction}`, lines 613–615): `trajPoint`, `redConjList`, `redWord`.
- Lemma 3.9 (`\label{lem reduction}`, lines 628–640): `exists_Ico_right_redConjList_const`,
  `cutRho_redWord_eq_widetildeRho_of_le`, `lem_reduction`, `exists_Icc_left_redConjList_const`,
  `exists_trajPoint_eq_cutRhoA_half_of_redConjList_jump`,
  `exists_trajPoint_eq_cutRhoA_half_of_redWord_jump`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_13838

open Function
open scoped Monoid.Coprod Topology

/-! ### Cut representations `cutRhoA`, `cutRhoB`, and `cutRho` -/

section CutAction

private noncomputable def cutAtThreshold (c : ℝ) (f : ℝ ≃o ℝ) (hf : f c = c) : ℝ ≃o ℝ where
  toFun x := if c ≤ x then f x else x
  invFun x := if c ≤ x then f.symm x else x
  left_inv x := by
    have hle : c ≤ f x ↔ c ≤ x := by simpa [hf] using f.le_iff_le (x := c) (y := x)
    dsimp only
    by_cases hx : c ≤ x
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hx h,
        ite_eq_left_iff.mpr fun h ↦ absurd (hle.mpr hx) h]
      exact f.symm_apply_apply x
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx, ite_eq_right_iff.mpr fun h ↦ absurd h hx]
  right_inv x := by
    have hfsymm : f.symm c = c := f.symm_apply_eq.mpr hf.symm
    have hle : c ≤ f.symm x ↔ c ≤ x := by
      simpa [hfsymm] using f.symm.le_iff_le (x := c) (y := x)
    dsimp only
    by_cases hx : c ≤ x
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hx h,
        ite_eq_left_iff.mpr fun h ↦ absurd (hle.mpr hx) h]
      exact f.apply_symm_apply x
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx, ite_eq_right_iff.mpr fun h ↦ absurd h hx]
  map_rel_iff' := by
    have hstrict : StrictMono (fun x ↦ if c ≤ x then f x else x) := by
      intro x y hxy; dsimp only
      split_ifs with hx hy hy
      · exact f.strictMono hxy
      · exact False.elim (hy (hx.trans hxy.le))
      · exact (lt_of_not_ge hx).trans_le (by simpa [hf] using f.monotone hy)
      · exact hxy
    intro x y; exact hstrict.le_iff_le

private lemma cutAtThreshold_ext {c : ℝ} {f g : ℝ ≃o ℝ} (h : f = g) (hf : f c = c)
    (hg : g c = c) : cutAtThreshold c f hf = cutAtThreshold c g hg := by
  subst h; rfl

private lemma cutAtThreshold_one (c : ℝ) : cutAtThreshold c 1 rfl = 1 := by
  ext x; change (if c ≤ x then (1 : ℝ ≃o ℝ) x else x) = (1 : ℝ ≃o ℝ) x; simp

private lemma cutAtThreshold_mul {c : ℝ} {f₁ f₂ : ℝ ≃o ℝ} (hf₁ : f₁ c = c) (hf₂ : f₂ c = c) :
    cutAtThreshold c (f₁ * f₂) (by rw [RelIso.mul_apply, hf₂, hf₁]) =
      cutAtThreshold c f₁ hf₁ * cutAtThreshold c f₂ hf₂ := by
  ext x
  have hle : c ≤ f₂ x ↔ c ≤ x := by simpa [hf₂] using f₂.le_iff_le (x := c) (y := x)
  change (if c ≤ x then f₁ (f₂ x) else x) =
    if c ≤ (if c ≤ x then f₂ x else x) then f₁ (if c ≤ x then f₂ x else x)
    else (if c ≤ x then f₂ x else x)
  by_cases hx : c ≤ x
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hx h, ite_eq_left_iff.mpr fun h ↦ absurd hx h,
      ite_eq_left_iff.mpr fun h ↦ absurd (hle.mpr hx) h]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx, ite_eq_right_iff.mpr fun h ↦ absurd h hx,
      ite_eq_right_iff.mpr fun h ↦ absurd h hx]

/-- The cut representation `A →* (ℝ ≃o ℝ)` equal to `widetildeRhoA A a` on `[0, ∞)` and the
identity on `(-∞, 0]`. -/
noncomputable def cutRhoA (A : Type*) [Group A] [Countable A] [LinearOrder A]
    [MulLeftStrictMono A] : A →* (ℝ ≃o ℝ) where
  toFun a := cutAtThreshold 0 (widetildeRhoA A a) (widetildeRhoA_apply_zero a)
  map_one' :=
    (cutAtThreshold_ext (map_one (widetildeRhoA A)) _ rfl).trans (cutAtThreshold_one 0)
  map_mul' a₁ a₂ :=
    (cutAtThreshold_ext (map_mul (widetildeRhoA A) a₁ a₂) _ _).trans (cutAtThreshold_mul _ _)

/-- The cut representation `B →* (ℝ ≃o ℝ)` equal to `widetildeRhoB B b` on `[1/2, ∞)` and the
identity on `(-∞, 1/2]`. -/
noncomputable def cutRhoB (B : Type*) [Group B] [Countable B] [LinearOrder B]
    [MulLeftStrictMono B] : B →* (ℝ ≃o ℝ) where
  toFun b := cutAtThreshold (1 / 2) (widetildeRhoB B b) (widetildeRhoB_apply_one_half b)
  map_one' :=
    (cutAtThreshold_ext (map_one (widetildeRhoB B)) _ rfl).trans (cutAtThreshold_one (1 / 2))
  map_mul' b₁ b₂ :=
    (cutAtThreshold_ext (map_mul (widetildeRhoB B) b₁ b₂) _ _).trans (cutAtThreshold_mul _ _)

/-- The combined cut representation `A ∗ B →* (ℝ ≃o ℝ)` induced by `cutRhoA A` and
`cutRhoB B`. -/
noncomputable def cutRho (A B : Type*) [Group A] [Countable A] [LinearOrder A]
    [MulLeftStrictMono A] [Group B] [Countable B] [LinearOrder B] [MulLeftStrictMono B] :
    A ∗ B →* (ℝ ≃o ℝ) :=
  Monoid.Coprod.lift (cutRhoA A) (cutRhoB B)

/-- Definitional unfolding of `cutRhoA` at the function level. -/
theorem cutRhoA_def (A : Type*) [Group A] [Countable A] [LinearOrder A] [MulLeftStrictMono A]
    (a : A) :
    (cutRhoA A a : ℝ → ℝ) = fun x ↦ if 0 ≤ x then widetildeRhoA A a x else x := by rfl

/-- Pointwise formula for `cutRhoA`. -/
theorem cutRhoA_apply (A : Type*) [Group A] [Countable A] [LinearOrder A] [MulLeftStrictMono A]
    (a : A) (x : ℝ) :
    cutRhoA A a x = if 0 ≤ x then widetildeRhoA A a x else x := by rfl

/-- Definitional unfolding of `cutRhoB` at the function level. -/
theorem cutRhoB_def (B : Type*) [Group B] [Countable B] [LinearOrder B] [MulLeftStrictMono B]
    (b : B) :
    (cutRhoB B b : ℝ → ℝ) = fun x ↦ if 1 / 2 ≤ x then widetildeRhoB B b x else x := by rfl

/-- Pointwise formula for `cutRhoB`. -/
theorem cutRhoB_apply (B : Type*) [Group B] [Countable B] [LinearOrder B] [MulLeftStrictMono B]
    (b : B) (x : ℝ) :
    cutRhoB B b x = if 1 / 2 ≤ x then widetildeRhoB B b x else x := by rfl

/-- Definitional unfolding of `cutRho`. -/
theorem cutRho_def (A B : Type*) [Group A] [Countable A] [LinearOrder A] [MulLeftStrictMono A]
    [Group B] [Countable B] [LinearOrder B] [MulLeftStrictMono B] :
    cutRho A B = Monoid.Coprod.lift (cutRhoA A) (cutRhoB B) := by rfl

/-- Evaluation of `cutRho` on the left factor `Monoid.Coprod.inl a`. -/
@[simp, grind =]
theorem cutRho_inl {A B : Type*} [Group A] [Countable A] [LinearOrder A] [MulLeftStrictMono A]
    [Group B] [Countable B] [LinearOrder B] [MulLeftStrictMono B] (a : A) :
    cutRho A B (Monoid.Coprod.inl a) = cutRhoA A a := by
  rw [cutRho_def]; exact Monoid.Coprod.lift_apply_inl _ _ a

/-- Evaluation of `cutRho` on the right factor `Monoid.Coprod.inr b`. -/
@[simp, grind =]
theorem cutRho_inr {A B : Type*} [Group A] [Countable A] [LinearOrder A] [MulLeftStrictMono A]
    [Group B] [Countable B] [LinearOrder B] [MulLeftStrictMono B] (b : B) :
    cutRho A B (Monoid.Coprod.inr b) = cutRhoB B b := by
  rw [cutRho_def]; exact Monoid.Coprod.lift_apply_inr _ _ b

section CutProperties

variable {A B : Type*} [Group A] [Countable A] [LinearOrder A] [MulLeftStrictMono A]
  [Group B] [Countable B] [LinearOrder B] [MulLeftStrictMono B]

/-- On `[0, ∞)`, `cutRhoA A a` agrees with `widetildeRhoA A a`. -/
theorem cutRhoA_apply_of_nonneg (a : A) {x : ℝ} (hx : 0 ≤ x) :
    cutRhoA A a x = widetildeRhoA A a x := by
  rw [cutRhoA_apply, ite_eq_left_iff.mpr fun h ↦ absurd hx h]

/-- On `(-∞, 0]`, `cutRhoA A a` acts as the identity. -/
theorem cutRhoA_apply_of_nonpos (a : A) {x : ℝ} (hx : x ≤ 0) : cutRhoA A a x = x := by
  rw [cutRhoA_apply]
  split_ifs with h
  · have h0 : x = 0 := le_antisymm hx h; subst h0; exact widetildeRhoA_apply_zero a
  · rfl

/-- `cutRhoA A a` fixes `0`. -/
@[simp]
theorem cutRhoA_apply_zero (a : A) : cutRhoA A a 0 = 0 :=
  cutRhoA_apply_of_nonpos a le_rfl

/-- `cutRhoA A a` preserves `[0, ∞)`. -/
@[simp]
theorem cutRhoA_nonneg_iff (a : A) (x : ℝ) : 0 ≤ cutRhoA A a x ↔ 0 ≤ x := by
  simpa [cutRhoA_apply_zero] using (cutRhoA A a).le_iff_le (x := (0 : ℝ)) (y := x)

/-- `cutRhoA A a` preserves `(0, ∞)`. -/
@[simp]
theorem cutRhoA_pos_iff (a : A) (x : ℝ) : 0 < cutRhoA A a x ↔ 0 < x := by
  simpa [cutRhoA_apply_zero] using (cutRhoA A a).lt_iff_lt (x := (0 : ℝ)) (y := x)

/-- `cutRhoA A a` preserves `(-∞, 0]`. -/
@[simp]
theorem cutRhoA_nonpos_iff (a : A) (x : ℝ) : cutRhoA A a x ≤ 0 ↔ x ≤ 0 := by
  simpa [cutRhoA_apply_zero] using (cutRhoA A a).le_iff_le (x := x) (y := (0 : ℝ))

/-- On `[1/2, ∞)`, `cutRhoB B b` agrees with `widetildeRhoB B b`. -/
theorem cutRhoB_apply_of_half_le (b : B) {x : ℝ} (hx : 1 / 2 ≤ x) :
    cutRhoB B b x = widetildeRhoB B b x := by
  rw [cutRhoB_apply, ite_eq_left_iff.mpr fun h ↦ absurd hx h]

/-- On `(-∞, 1/2]`, `cutRhoB B b` acts as the identity. -/
theorem cutRhoB_apply_of_le_half (b : B) {x : ℝ} (hx : x ≤ 1 / 2) : cutRhoB B b x = x := by
  rw [cutRhoB_apply]
  split_ifs with h
  · have hhalf : x = 1 / 2 := le_antisymm hx h; subst hhalf; exact widetildeRhoB_apply_one_half b
  · rfl

/-- `cutRhoB B b` fixes `1/2`. -/
theorem cutRhoB_apply_one_half (b : B) : cutRhoB B b (1 / 2) = 1 / 2 :=
  cutRhoB_apply_of_le_half b le_rfl

/-- `cutRhoB B b` preserves `[1/2, ∞)`. -/
theorem cutRhoB_ge_half_iff (b : B) (x : ℝ) : 1 / 2 ≤ cutRhoB B b x ↔ 1 / 2 ≤ x := by
  have hiff := (cutRhoB B b).le_iff_le (x := (1 / 2 : ℝ)) (y := x)
  rwa [cutRhoB_apply_one_half] at hiff

/-- `cutRhoB B b` preserves `(1/2, ∞)`. -/
theorem cutRhoB_gt_half_iff (b : B) (x : ℝ) : 1 / 2 < cutRhoB B b x ↔ 1 / 2 < x := by
  have hiff := (cutRhoB B b).lt_iff_lt (x := (1 / 2 : ℝ)) (y := x)
  rwa [cutRhoB_apply_one_half] at hiff

/-- `cutRhoB B b` preserves `(-∞, 1/2]`. -/
theorem cutRhoB_le_half_iff (b : B) (x : ℝ) : cutRhoB B b x ≤ 1 / 2 ↔ x ≤ 1 / 2 := by
  have hiff := (cutRhoB B b).le_iff_le (x := x) (y := (1 / 2 : ℝ))
  rwa [cutRhoB_apply_one_half] at hiff

/-- `cutRho A B w` fixes every nonpositive real `x ≤ 0`. -/
theorem cutRho_apply_nonpos (w : A ∗ B) {x : ℝ} (hx : x ≤ 0) : cutRho A B w x = x := by
  induction w using Monoid.Coprod.induction_on with
  | inl a => rw [cutRho_inl, cutRhoA_apply_of_nonpos a hx]
  | inr b => rw [cutRho_inr, cutRhoB_apply_of_le_half b (hx.trans (by norm_num))]
  | mul w₁ w₂ ih₁ ih₂ => rw [map_mul, RelIso.mul_apply, ih₂, ih₁]

/-- `cutRho A B w` fixes `0`. -/
@[simp]
theorem cutRho_apply_zero (w : A ∗ B) : cutRho A B w 0 = 0 :=
  cutRho_apply_nonpos w le_rfl

/-- `cutRho A B w` preserves `[0, ∞)`. -/
@[simp]
theorem cutRho_nonneg_iff (w : A ∗ B) (x : ℝ) : 0 ≤ cutRho A B w x ↔ 0 ≤ x := by
  simpa [cutRho_apply_zero] using (cutRho A B w).le_iff_le (x := (0 : ℝ)) (y := x)

/-- `cutRho A B w` preserves `(0, ∞)`. -/
@[simp]
theorem cutRho_pos_iff (w : A ∗ B) (x : ℝ) : 0 < cutRho A B w x ↔ 0 < x := by
  simpa [cutRho_apply_zero] using (cutRho A B w).lt_iff_lt (x := (0 : ℝ)) (y := x)

/-- `cutRho A B w` preserves `(-∞, 0]`. -/
@[simp]
theorem cutRho_nonpos_iff (w : A ∗ B) (x : ℝ) : cutRho A B w x ≤ 0 ↔ x ≤ 0 := by
  simpa [cutRho_apply_zero] using (cutRho A B w).le_iff_le (x := x) (y := (0 : ℝ))

/-- For each `w : A ∗ B`, `cutRho A B w` agrees with `widetildeRho A B w` for all sufficiently
large real inputs. -/
theorem cutRho_eventuallyEq_widetildeRho (w : A ∗ B) :
    ∃ M : ℝ, ∀ x ≥ M, cutRho A B w x = widetildeRho A B w x := by
  induction w using Monoid.Coprod.induction_on with
  | inl a =>
    exact ⟨0, fun x hx ↦ by rw [cutRho_inl, widetildeRho_inl, cutRhoA_apply_of_nonneg a hx]⟩
  | inr b =>
    exact ⟨1 / 2, fun x hx ↦ by rw [cutRho_inr, widetildeRho_inr, cutRhoB_apply_of_half_le b hx]⟩
  | mul w₁ w₂ ih₁ ih₂ =>
    rcases ih₁ with ⟨M₁, h₁⟩; rcases ih₂ with ⟨M₂, h₂⟩
    refine ⟨max M₂ ((cutRho A B w₂).symm M₁), fun x hx ↦ ?_⟩
    rw [map_mul, map_mul, RelIso.mul_apply, RelIso.mul_apply,
      h₁ _ (by simpa using (cutRho A B w₂).monotone ((le_max_right _ _).trans hx)),
      h₂ _ ((le_max_left _ _).trans hx)]

/-- **Faithfulness of `cutRho`**: the cut action `A ∗ B →* (ℝ ≃o ℝ)` is injective. -/
theorem cutRho_injective : Injective (cutRho A B) := by
  refine (injective_iff_map_eq_one (cutRho A B)).mpr fun w hw ↦ ?_
  by_contra hw1
  obtain ⟨M, hM⟩ := cutRho_eventuallyEq_widetildeRho (A := A) (B := B) w
  obtain ⟨x, hx_Ioo, hx_ne⟩ := exists_widetildeRho_ne_on_Ioo hw1 (by linarith : M < M + 1)
  exact hx_ne ((hM x hx_Ioo.1.le).symm.trans (by rw [hw]; rfl))

end CutProperties

end CutAction

/-! ### Infimum of support `supportInf` -/

section SupportInf

variable {A B : Type*} [Group A] [Countable A] [LinearOrder A] [MulLeftStrictMono A]
  [Group B] [Countable B] [LinearOrder B] [MulLeftStrictMono B]

/-- Infimum `x_w := sInf {x ∈ ℝ | cutRho A B w x ≠ x}` of the support of `cutRho A B w`. -/
noncomputable def supportInf (w : A ∗ B) : ℝ := sInf {x : ℝ | cutRho A B w x ≠ x}

/-- Definitional unfolding of `supportInf`. -/
theorem supportInf_def (w : A ∗ B) : supportInf w = sInf {x : ℝ | cutRho A B w x ≠ x} := by rfl

private lemma bddBelow_supportSet (w : A ∗ B) : BddBelow {x : ℝ | cutRho A B w x ≠ x} :=
  ⟨0, fun _ hx ↦ not_le.mp (fun hle ↦ hx (cutRho_apply_nonpos w hle)) |>.le⟩

private lemma supportSet_nonempty {w : A ∗ B} (hw : w ≠ 1) :
    {x : ℝ | cutRho A B w x ≠ x}.Nonempty := by
  by_contra hempty; rw [Set.not_nonempty_iff_eq_empty] at hempty
  apply hw; apply cutRho_injective (A := A) (B := B); ext x
  by_contra hne_x
  have hx_mem : x ∈ ({y : ℝ | cutRho A B w y ≠ y} : Set ℝ) := by simpa using hne_x
  rw [hempty] at hx_mem; exact hx_mem

/-- Every `w : A ∗ B` has nonnegative support infimum `0 ≤ supportInf w`. -/
theorem supportInf_nonneg (w : A ∗ B) : 0 ≤ supportInf w :=
  Real.sInf_nonneg fun _ hx ↦ not_le.mp (fun hle ↦ hx (cutRho_apply_nonpos w hle)) |>.le

/-- The identity element has `supportInf 1 = 0`. -/
@[simp]
theorem supportInf_one : supportInf (1 : A ∗ B) = 0 := by
  rw [supportInf_def, show {x : ℝ | cutRho A B (1 : A ∗ B) x ≠ x} = ∅ by ext x; simp,
    Real.sInf_empty]

/-- For every `x < supportInf w`, `cutRho A B w x = x`. -/
theorem cutRho_eq_self_of_lt_supportInf {w : A ∗ B} {x : ℝ} (hx : x < supportInf w) :
    cutRho A B w x = x := by
  by_contra hne; exact hx.not_ge (csInf_le (bddBelow_supportSet w) hne)

/-- By continuity from the left, `cutRho A B w` fixes `supportInf w`. -/
theorem cutRho_supportInf (w : A ∗ B) : cutRho A B w (supportInf w) = supportInf w :=
  closure_minimal (fun _ hx ↦ cutRho_eq_self_of_lt_supportInf hx)
    (isClosed_eq (cutRho A B w).continuous continuous_id)
    (by rw [closure_Iio]; exact le_rfl)

/-- For every `x ≤ supportInf w`, `cutRho A B w x = x`. -/
theorem cutRho_eq_self_of_le_supportInf {w : A ∗ B} {x : ℝ} (hx : x ≤ supportInf w) :
    cutRho A B w x = x :=
  (lt_or_eq_of_le hx).elim cutRho_eq_self_of_lt_supportInf fun h ↦ h ▸ cutRho_supportInf w

/-- For any nontrivial `w : A ∗ B` and `ε > 0`, `cutRho A B w` acts nontrivially on some point in
the right-neighborhood `(supportInf w, supportInf w + ε)`. -/
theorem exists_cutRho_ne_in_Ioo_right {w : A ∗ B} (hw : w ≠ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ x ∈ Set.Ioo (supportInf w) (supportInf w + ε), cutRho A B w x ≠ x := by
  obtain ⟨x, hx_mem, hx_lt⟩ :=
    exists_lt_of_csInf_lt (supportSet_nonempty hw) (lt_add_of_pos_right (supportInf w) hε)
  have hx_ge : supportInf w ≤ x := csInf_le (bddBelow_supportSet w) hx_mem
  have hx_ne : x ≠ supportInf w := fun heq ↦ hx_mem (heq ▸ cutRho_supportInf w)
  exact ⟨x, ⟨lt_of_le_of_ne hx_ge hx_ne.symm, hx_lt⟩, hx_mem⟩

end SupportInf

/-! ### Remark 3.7: support infimum and sign on factors -/

section Remark37

variable {A B : Type*} [Group A] [Countable A] [LinearOrder A] [MulLeftStrictMono A]
  [Group B] [Countable B] [LinearOrder B] [MulLeftStrictMono B]

/-- Every nontrivial `a : A` has `supportInf (Monoid.Coprod.inl a) = 0`. -/
theorem supportInf_inl {a : A} (ha : a ≠ 1) :
    supportInf (Monoid.Coprod.inl a : A ∗ B) = 0 := by
  refine le_antisymm ?_ (supportInf_nonneg _)
  by_contra! hpos
  obtain ⟨x, hx_Ioo, hx_ne⟩ := exists_widetildeRhoA_ne_on_Ioo ha hpos
  have hcut : cutRho A B (Monoid.Coprod.inl a : A ∗ B) x = x :=
    cutRho_eq_self_of_lt_supportInf hx_Ioo.2
  rw [cutRho_inl, cutRhoA_apply_of_nonneg a hx_Ioo.1.le] at hcut
  exact hx_ne hcut

/-- Factor sign characterization for `A` (Remark 3.7): for `a ≠ 1` in a countable bi-ordered
group `A`, `1 < a ↔ ∀ x > 0, x ≤ cutRho A B (Monoid.Coprod.inl a) x`. -/
theorem one_lt_iff_le_cutRho_inl_of_pos [MulRightStrictMono A] {a : A} (ha : a ≠ 1) :
    1 < a ↔ ∀ x : ℝ, 0 < x → x ≤ cutRho A B (Monoid.Coprod.inl a) x := by
  refine ⟨fun hlt x hx ↦ ?_, fun hle ↦ ?_⟩
  · rw [cutRho_inl, cutRhoA_apply_of_nonneg a hx.le]
    exact le_widetildeRhoA_of_one_lt hlt x
  · have h12 : (1 / 2 : ℝ) ≤ cutRho A B (Monoid.Coprod.inl a) (1 / 2) := hle (1 / 2) (by norm_num)
    rw [cutRho_inl, cutRhoA_apply_of_nonneg a (by norm_num)] at h12
    have hne : widetildeRhoA A a (1 / 2) ≠ 1 / 2 :=
      (widetildeRhoA_eq_self_iff_eq_one a one_half_mem_setIA).not.mpr ha
    exact (one_lt_iff_lt_widetildeRhoA a one_half_mem_setIA).mpr (lt_of_le_of_ne h12 hne.symm)

/-- Every nontrivial `b : B` has `supportInf (Monoid.Coprod.inr b) = 1 / 2`. -/
theorem supportInf_inr {b : B} (hb : b ≠ 1) :
    supportInf (Monoid.Coprod.inr b : A ∗ B) = 1 / 2 := by
  have hw_ne : (Monoid.Coprod.inr b : A ∗ B) ≠ 1 := fun h ↦
    hb (Monoid.Coprod.inr_injective (h.trans (map_one _).symm))
  have hge : 1 / 2 ≤ supportInf (Monoid.Coprod.inr b : A ∗ B) := by
    rw [supportInf_def]
    refine le_csInf (supportSet_nonempty hw_ne) fun x hx ↦ ?_
    by_contra! hlt
    exact hx (by rw [cutRho_inr, cutRhoB_apply_of_le_half b hlt.le])
  refine le_antisymm ?_ hge
  by_contra! hgt
  obtain ⟨x, hx_Ioo, hx_ne⟩ := exists_widetildeRhoB_ne_on_Ioo hb hgt
  have hcut : cutRho A B (Monoid.Coprod.inr b : A ∗ B) x = x :=
    cutRho_eq_self_of_lt_supportInf hx_Ioo.2
  rw [cutRho_inr, cutRhoB_apply_of_half_le b hx_Ioo.1.le] at hcut
  exact hx_ne hcut

/-- Factor sign characterization for `B` (Remark 3.7): for `b ≠ 1` in a countable bi-ordered
group `B`, `1 < b ↔ ∀ x > 1 / 2, x ≤ cutRho A B (Monoid.Coprod.inr b) x`. -/
theorem one_lt_iff_le_cutRho_inr_of_half_lt [MulRightStrictMono B] {b : B} (hb : b ≠ 1) :
    1 < b ↔ ∀ x : ℝ, 1 / 2 < x → x ≤ cutRho A B (Monoid.Coprod.inr b) x := by
  refine ⟨fun hlt x hx ↦ ?_, fun hle ↦ ?_⟩
  · rw [cutRho_inr, cutRhoB_apply_of_half_le b hx.le]
    exact le_widetildeRhoB_of_one_lt hlt x
  · have h34_mem : (3 / 4 : ℝ) ∈ setIB := ((mem_setI_iff _).mp three_fourths_mem_setI).2
    have h34 : (3 / 4 : ℝ) ≤ cutRho A B (Monoid.Coprod.inr b) (3 / 4) := hle (3 / 4) (by norm_num)
    rw [cutRho_inr, cutRhoB_apply_of_half_le b (by norm_num)] at h34
    have hne : widetildeRhoB B b (3 / 4) ≠ 3 / 4 :=
      (widetildeRhoB_eq_self_iff_eq_one b h34_mem).not.mpr hb
    exact (one_lt_iff_lt_widetildeRhoB b h34_mem).mpr (lt_of_le_of_ne h34 hne.symm)

end Remark37

/-! ### Conjugate-word decomposition `inl a₀ * evalConjList cs` -/

section ConjugateWords

/-- Conjugate generator `inl a * inr b * (inl a)⁻¹` in `A ∗ B` for `(a, b) : A × B`. -/
noncomputable def conjElem {A B : Type*} [Group A] [Group B] (p : A × B) : A ∗ B :=
  Monoid.Coprod.inl p.1 * Monoid.Coprod.inr p.2 * (Monoid.Coprod.inl p.1)⁻¹

/-- Definitional unfolding of `conjElem`. -/
theorem conjElem_def {A B : Type*} [Group A] [Group B] :
    (conjElem (A := A) (B := B)) = fun p ↦
      Monoid.Coprod.inl p.1 * Monoid.Coprod.inr p.2 * (Monoid.Coprod.inl p.1)⁻¹ := by rfl

/-- Pointwise evaluation of `conjElem`. -/
@[simp]
theorem conjElem_apply {A B : Type*} [Group A] [Group B] (p : A × B) :
    conjElem p =
      Monoid.Coprod.inl p.1 * Monoid.Coprod.inr p.2 * (Monoid.Coprod.inl p.1)⁻¹ := by rfl

/-- Product `c_n * ⋯ * c_1` of conjugate generators, where the head of the list acts first. -/
noncomputable def evalConjList {A B : Type*} [Group A] [Group B] : List (A × B) → A ∗ B
  | [] => 1
  | p :: cs => evalConjList cs * conjElem p

/-- Evaluation of the empty conjugate list. -/
@[simp]
theorem evalConjList_nil {A B : Type*} [Group A] [Group B] :
    evalConjList ([] : List (A × B)) = (1 : A ∗ B) := by rfl

/-- Evaluation of a cons conjugate list `p :: cs`. -/
@[simp]
theorem evalConjList_cons {A B : Type*} [Group A] [Group B] (p : A × B) (cs : List (A × B)) :
    evalConjList (p :: cs) = evalConjList cs * conjElem p := by rfl

/-- Evaluation of a concatenated conjugate list reverses factor order. -/
theorem evalConjList_append {A B : Type*} [Group A] [Group B] (cs₁ cs₂ : List (A × B)) :
    evalConjList (cs₁ ++ cs₂) = evalConjList cs₂ * evalConjList cs₁ := by
  induction cs₁ with
  | nil => simp
  | cons p cs ih => simp [ih, mul_assoc]

private lemma conjElem_mul_inl {A B : Type*} [Group A] [Group B] (p : A × B) (a₀ : A) :
    conjElem p * Monoid.Coprod.inl a₀ = Monoid.Coprod.inl a₀ * conjElem (a₀⁻¹ * p.1, p.2) := by
  simp only [conjElem_apply, map_mul, map_inv]; group

private lemma evalConjList_mul_inl {A B : Type*} [Group A] [Group B]
    (cs : List (A × B)) (a₀ : A) :
    evalConjList cs * Monoid.Coprod.inl a₀ =
      Monoid.Coprod.inl a₀ * evalConjList (cs.map fun p ↦ (a₀⁻¹ * p.1, p.2)) := by
  induction cs with
  | nil => simp
  | cons p cs ih =>
    rw [evalConjList_cons, mul_assoc, conjElem_mul_inl, ← mul_assoc, ih, List.map_cons,
      evalConjList_cons, mul_assoc]

/-- Every `w : A ∗ B` decomposes as `Monoid.Coprod.inl a₀ * evalConjList cs` for some `a₀ : A`
and `cs : List (A × B)`. -/
theorem exists_inl_mul_evalConjList {A B : Type*} [Group A] [Group B] (w : A ∗ B) :
    ∃ (a₀ : A) (cs : List (A × B)), w = Monoid.Coprod.inl a₀ * evalConjList cs := by
  induction w using Monoid.Coprod.induction_on with
  | inl a => exact ⟨a, [], by simp⟩
  | inr b => exact ⟨1, [(1, b)], by simp⟩
  | mul w₁ w₂ ih₁ ih₂ =>
    rcases ih₁ with ⟨a₁, cs₁, rfl⟩; rcases ih₂ with ⟨a₂, cs₂, rfl⟩
    refine ⟨a₁ * a₂, cs₂ ++ cs₁.map fun p ↦ (a₂⁻¹ * p.1, p.2), ?_⟩
    rw [map_mul, evalConjList_append, mul_assoc, ← mul_assoc (evalConjList cs₁),
      evalConjList_mul_inl]
    group

section CutConjugates

variable {A B : Type*} [Group A] [Countable A] [LinearOrder A] [MulLeftStrictMono A]
  [Group B] [Countable B] [LinearOrder B] [MulLeftStrictMono B]

private lemma cutRhoA_cancel (a : A) (x : ℝ) : cutRhoA A a (cutRhoA A a⁻¹ x) = x := by
  change (cutRhoA A a * cutRhoA A a⁻¹) x = x
  rw [← map_mul, mul_inv_cancel, map_one]; rfl

/-- For every `a : A`, `0 < cutRhoA A a (1 / 2)`. -/
theorem cutRhoA_half_pos (a : A) : 0 < cutRhoA A a (1 / 2) :=
  (cutRhoA_pos_iff a (1 / 2)).mpr (by norm_num)

/-- Threshold equivalence: `cutRhoA A a⁻¹ x < 1 / 2 ↔ x < cutRhoA A a (1 / 2)`. -/
theorem cutRhoA_inv_lt_half_iff (a : A) (x : ℝ) :
    cutRhoA A a⁻¹ x < 1 / 2 ↔ x < cutRhoA A a (1 / 2) := by
  have hlt := (cutRhoA A a).lt_iff_lt (x := cutRhoA A a⁻¹ x) (y := (1 / 2 : ℝ))
  rw [cutRhoA_cancel] at hlt; exact hlt.symm

/-- Threshold equivalence: `cutRhoA A a⁻¹ x = 1 / 2 ↔ x = cutRhoA A a (1 / 2)`. -/
theorem cutRhoA_inv_eq_half_iff (a : A) (x : ℝ) :
    cutRhoA A a⁻¹ x = 1 / 2 ↔ x = cutRhoA A a (1 / 2) := by
  have heq := (cutRhoA A a).injective.eq_iff (a := cutRhoA A a⁻¹ x) (b := (1 / 2 : ℝ))
  rw [cutRhoA_cancel] at heq; exact heq.symm

/-- Threshold equivalence: `1 / 2 ≤ cutRhoA A a⁻¹ x ↔ cutRhoA A a (1 / 2) ≤ x`. -/
theorem half_le_cutRhoA_inv_iff (a : A) (x : ℝ) :
    1 / 2 ≤ cutRhoA A a⁻¹ x ↔ cutRhoA A a (1 / 2) ≤ x := by
  rw [← not_lt, ← not_lt, cutRhoA_inv_lt_half_iff]

/-- Threshold equivalence: `1 / 2 < cutRhoA A a⁻¹ x ↔ cutRhoA A a (1 / 2) < x`. -/
theorem half_lt_cutRhoA_inv_iff (a : A) (x : ℝ) :
    1 / 2 < cutRhoA A a⁻¹ x ↔ cutRhoA A a (1 / 2) < x := by
  have hle := (cutRhoA A a).le_iff_le (x := cutRhoA A a⁻¹ x) (y := (1 / 2 : ℝ))
  rw [cutRhoA_cancel] at hle; rw [← not_le, ← not_le]; exact not_congr hle.symm

/-- Evaluation of `cutRho A B (conjElem p) x`. -/
theorem cutRho_conjElem (p : A × B) (x : ℝ) :
    cutRho A B (conjElem p) x = cutRhoA A p.1 (cutRhoB B p.2 (cutRhoA A p.1⁻¹ x)) := by
  rw [conjElem_apply, map_mul, map_mul, map_inv, cutRho_inl, cutRho_inr, ← map_inv,
    RelIso.mul_apply, RelIso.mul_apply]

/-- Evaluation of `widetildeRho A B (conjElem p) x`. -/
theorem widetildeRho_conjElem (p : A × B) (x : ℝ) :
    widetildeRho A B (conjElem p) x =
      widetildeRhoA A p.1 (widetildeRhoB B p.2 (widetildeRhoA A p.1⁻¹ x)) := by
  rw [conjElem_apply, map_mul, map_mul, map_inv, widetildeRho_inl, widetildeRho_inr, ← map_inv,
    RelIso.mul_apply, RelIso.mul_apply]

/-- For `x ≤ cutRhoA A p.1 (1 / 2)`, `cutRho A B (conjElem p)` fixes `x`. -/
theorem cutRho_conjElem_eq_self_of_le (p : A × B) {x : ℝ} (hx : x ≤ cutRhoA A p.1 (1 / 2)) :
    cutRho A B (conjElem p) x = x := by
  have hx' : cutRhoA A p.1⁻¹ x ≤ 1 / 2 := by
    rcases lt_or_eq_of_le hx with hlt | rfl
    · exact ((cutRhoA_inv_lt_half_iff p.1 x).mpr hlt).le
    · exact ((cutRhoA_inv_eq_half_iff p.1 _).mpr rfl).le
  rw [cutRho_conjElem, cutRhoB_apply_of_le_half p.2 hx', cutRhoA_cancel]

/-- For `cutRhoA A p.1 (1 / 2) ≤ x`, `cutRho A B (conjElem p) x` equals
`widetildeRho A B (conjElem p) x`. -/
theorem cutRho_conjElem_eq_widetildeRho_of_le (p : A × B) {x : ℝ}
    (hx : cutRhoA A p.1 (1 / 2) ≤ x) :
    cutRho A B (conjElem p) x = widetildeRho A B (conjElem p) x := by
  have hx_nonneg : 0 ≤ x := (cutRhoA_half_pos p.1).le.trans hx
  have hhalf_le : 1 / 2 ≤ cutRhoA A p.1⁻¹ x := (half_le_cutRhoA_inv_iff p.1 x).mpr hx
  have hB_ge : 1 / 2 ≤ cutRhoB B p.2 (cutRhoA A p.1⁻¹ x) :=
    (cutRhoB_ge_half_iff p.2 _).mpr hhalf_le
  have hB_nonneg : 0 ≤ cutRhoB B p.2 (cutRhoA A p.1⁻¹ x) :=
    (by norm_num : (0 : ℝ) ≤ 1 / 2).trans hB_ge
  rw [cutRho_conjElem, widetildeRho_conjElem, cutRhoA_apply_of_nonneg p.1 hB_nonneg,
    cutRhoB_apply_of_half_le p.2 hhalf_le, cutRhoA_apply_of_nonneg p.1⁻¹ hx_nonneg]

/-- Every conjugate product `evalConjList cs` fixes all points `x ≤ δ` for some `δ > 0`. -/
theorem cutRho_evalConjList_eq_self_near_zero (cs : List (A × B)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ≤ δ, cutRho A B (evalConjList cs) x = x := by
  induction cs with
  | nil => exact ⟨1, zero_lt_one, fun x _ ↦ by simp⟩
  | cons p cs ih =>
    obtain ⟨δ₀, hδ₀, hcs⟩ := ih
    refine ⟨min δ₀ (cutRhoA A p.1 (1 / 2)), lt_min hδ₀ (cutRhoA_half_pos p.1), fun x hx ↦ ?_⟩
    rw [evalConjList_cons, map_mul, RelIso.mul_apply,
      cutRho_conjElem_eq_self_of_le p (hx.trans (min_le_right _ _)),
      hcs x (hx.trans (min_le_left _ _))]

/-- `cutRho A B (Monoid.Coprod.inl a₀ * evalConjList cs)` agrees with
`cutRho A B (Monoid.Coprod.inl a₀)` on `(-∞, δ]` for some `δ > 0`. -/
theorem cutRho_inl_mul_evalConjList_eq_near_zero (a₀ : A) (cs : List (A × B)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ≤ δ,
      cutRho A B (Monoid.Coprod.inl a₀ * evalConjList cs) x =
        cutRho A B (Monoid.Coprod.inl a₀) x := by
  obtain ⟨δ, hδ, hcs⟩ := cutRho_evalConjList_eq_self_near_zero (A := A) (B := B) cs
  exact ⟨δ, hδ, fun x hx ↦ by rw [map_mul, RelIso.mul_apply, hcs x hx]⟩

/-- When `a₀ ≠ 1`, `supportInf (Monoid.Coprod.inl a₀ * evalConjList cs) = 0`. -/
theorem supportInf_inl_mul_evalConjList_eq_zero {a₀ : A} (ha₀ : a₀ ≠ 1) (cs : List (A × B)) :
    supportInf (Monoid.Coprod.inl a₀ * evalConjList cs : A ∗ B) = 0 := by
  refine le_antisymm ?_ (supportInf_nonneg _)
  by_contra! hpos
  obtain ⟨δ, hδ, hnear⟩ := cutRho_inl_mul_evalConjList_eq_near_zero (B := B) a₀ cs
  obtain ⟨x, hx_Ioo, hx_ne⟩ := exists_widetildeRhoA_ne_on_Ioo ha₀ (lt_min hδ hpos)
  have hcut : cutRho A B (Monoid.Coprod.inl a₀ * evalConjList cs) x = x :=
    cutRho_eq_self_of_lt_supportInf (hx_Ioo.2.trans_le (min_le_right _ _))
  rw [hnear x (hx_Ioo.2.le.trans (min_le_left _ _)), cutRho_inl,
    cutRhoA_apply_of_nonneg a₀ hx_Ioo.1.le] at hcut
  exact hx_ne hcut

end CutConjugates

end ConjugateWords

/-! ### Trajectory, Definition 3.8 (`redConjList`, `redWord`), and Lemma 3.9 -/

section Reduction

variable {A B : Type*} [Group A] [Countable A] [LinearOrder A] [MulLeftStrictMono A]
  [Group B] [Countable B] [LinearOrder B] [MulLeftStrictMono B]

/-- The `i`-th point `x_i = cutRho A B (c_i ⋯ c_1) x` along the trajectory of `x` under `cs`. -/
noncomputable def trajPoint (cs : List (A × B)) (i : ℕ) (x : ℝ) : ℝ :=
  cutRho A B (evalConjList (cs.take i)) x

/-- Definitional unfolding of `trajPoint` as a function of `x`. -/
theorem trajPoint_def (cs : List (A × B)) (i : ℕ) :
    trajPoint cs i = fun x ↦ cutRho A B (evalConjList (cs.take i)) x := by rfl

/-- Pointwise formula for `trajPoint`. -/
theorem trajPoint_apply (cs : List (A × B)) (i : ℕ) (x : ℝ) :
    trajPoint cs i x = cutRho A B (evalConjList (cs.take i)) x := by rfl

/-- At time `0`, `trajPoint cs 0 x = x`. -/
@[simp]
theorem trajPoint_zero (cs : List (A × B)) (x : ℝ) : trajPoint cs 0 x = x := by
  rw [trajPoint_apply, List.take_zero, evalConjList_nil, map_one, RelIso.one_apply]

/-- For the empty list, `trajPoint [] i x = x`. -/
@[simp]
theorem trajPoint_nil (i : ℕ) (x : ℝ) : trajPoint ([] : List (A × B)) i x = x := by
  rw [trajPoint_apply, List.take_nil, evalConjList_nil, map_one, RelIso.one_apply]

/-- Recursive step on `p :: cs`: `trajPoint (p :: cs) (i + 1) x`. -/
theorem trajPoint_succ_cons (p : A × B) (cs : List (A × B)) (i : ℕ) (x : ℝ) :
    trajPoint (p :: cs) (i + 1) x = trajPoint cs i (cutRho A B (conjElem p) x) := by
  rw [trajPoint_apply, List.take_succ_cons, evalConjList_cons, map_mul, RelIso.mul_apply,
    trajPoint_apply]

/-- Single-step recurrence `trajPoint cs (i + 1) x = cutRho A B (conjElem cs[i]) ...`
for `i < cs.length`. -/
theorem trajPoint_succ (cs : List (A × B)) {i : ℕ} (hi : i < cs.length) (x : ℝ) :
    trajPoint cs (i + 1) x = cutRho A B (conjElem cs[i]) (trajPoint cs i x) := by
  induction cs generalizing i x with
  | nil => exact absurd hi (Nat.not_lt_zero i)
  | cons p cs ih =>
    cases i with
    | zero => rw [trajPoint_succ_cons, trajPoint_zero, trajPoint_zero]; rfl
    | succ k =>
      rw [trajPoint_succ_cons, trajPoint_succ_cons, ih (Nat.succ_lt_succ_iff.mp hi)]; rfl

/-- At `cs.length`, `trajPoint cs cs.length x = cutRho A B (evalConjList cs) x`. -/
theorem trajPoint_length (cs : List (A × B)) (x : ℝ) :
    trajPoint cs cs.length x = cutRho A B (evalConjList cs) x := by
  rw [trajPoint_apply, List.take_length]

/-- Every trajectory map `x ↦ trajPoint cs i x` is strictly increasing. -/
theorem trajPoint_strictMono (cs : List (A × B)) (i : ℕ) : StrictMono (trajPoint cs i) :=
  (cutRho A B (evalConjList (cs.take i))).strictMono

/-- Every trajectory map `x ↦ trajPoint cs i x` is continuous. -/
theorem trajPoint_continuous (cs : List (A × B)) (i : ℕ) : Continuous (trajPoint cs i) :=
  (cutRho A B (evalConjList (cs.take i))).continuous

/-- **Definition 3.8**: the reduced conjugate list `redConjList cs x`
obtained by removing every factor `p` at step `i` with `cutRhoA A p.1⁻¹ x_{i-1} < 1 / 2`. -/
noncomputable def redConjList : List (A × B) → ℝ → List (A × B)
  | [], _ => []
  | p :: cs, x =>
    if cutRhoA A p.1⁻¹ x < 1 / 2 then redConjList cs (cutRho A B (conjElem p) x)
    else p :: redConjList cs (cutRho A B (conjElem p) x)

/-- Reduction of the empty conjugate list is empty. -/
@[simp]
theorem redConjList_nil (x : ℝ) : redConjList ([] : List (A × B)) x = [] := by rfl

/-- Reduction step when `cutRhoA A p.1⁻¹ x < 1 / 2` drops `p`. -/
theorem redConjList_cons_of_lt {p : A × B} (cs : List (A × B)) {x : ℝ}
    (hx : cutRhoA A p.1⁻¹ x < 1 / 2) :
    redConjList (p :: cs) x = redConjList cs (cutRho A B (conjElem p) x) := by
  rw [redConjList, ite_eq_left_iff.mpr fun h ↦ absurd hx h]

/-- Reduction step when `1 / 2 ≤ cutRhoA A p.1⁻¹ x` keeps `p`. -/
theorem redConjList_cons_of_ge {p : A × B} (cs : List (A × B)) {x : ℝ}
    (hx : 1 / 2 ≤ cutRhoA A p.1⁻¹ x) :
    redConjList (p :: cs) x = p :: redConjList cs (cutRho A B (conjElem p) x) := by
  rw [redConjList, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hx)]

/-- **Definition 3.8**: the reduced word `redWord cs x := evalConjList (redConjList cs x)` in
`A ∗ B`. -/
noncomputable def redWord (cs : List (A × B)) (x : ℝ) : A ∗ B :=
  evalConjList (redConjList cs x)

/-- Definitional unfolding of `redWord`. -/
theorem redWord_def :
    (redWord (A := A) (B := B)) = fun cs x ↦ evalConjList (redConjList cs x) := by rfl

/-- Pointwise evaluation of `redWord` as `evalConjList (redConjList cs x)`. -/
theorem redWord_eq_evalConjList (cs : List (A × B)) (x : ℝ) :
    redWord cs x = evalConjList (redConjList cs x) := by rfl

/-- The reduced word of the empty list is `1 : A ∗ B`. -/
@[simp]
theorem redWord_nil (x : ℝ) : redWord ([] : List (A × B)) x = (1 : A ∗ B) := by
  rw [redWord_eq_evalConjList, redConjList_nil, evalConjList_nil]

/-- Pointwise agreement: `cutRho A B (evalConjList cs) x = cutRho A B (redWord cs x) x`. -/
theorem evalConjList_redConjList_apply (cs : List (A × B)) (x : ℝ) :
    cutRho A B (evalConjList cs) x = cutRho A B (redWord cs x) x := by
  induction cs generalizing x with
  | nil => simp
  | cons p cs ih =>
    by_cases hlt : cutRhoA A p.1⁻¹ x < 1 / 2
    · have hfix : cutRho A B (conjElem p) x = x :=
        cutRho_conjElem_eq_self_of_le p ((cutRhoA_inv_lt_half_iff p.1 x).mp hlt).le
      rw [evalConjList_cons, map_mul, RelIso.mul_apply, ih (cutRho A B (conjElem p) x),
        redWord_eq_evalConjList (p :: cs) x, redConjList_cons_of_lt cs hlt,
        ← redWord_eq_evalConjList, hfix]
    · have hge : 1 / 2 ≤ cutRhoA A p.1⁻¹ x := not_lt.mp hlt
      rw [evalConjList_cons, map_mul, RelIso.mul_apply, ih (cutRho A B (conjElem p) x),
        redWord_eq_evalConjList (p :: cs) x, redConjList_cons_of_ge cs hge, evalConjList_cons,
        map_mul, RelIso.mul_apply, ← redWord_eq_evalConjList]

/-- **Lemma 3.9(i)–(ii)**: on a small right-neighborhood `[x, x + δ)`,
`redConjList cs` is constant and `cutRho A B (evalConjList cs)` agrees with
`cutRho A B (redWord cs x)`. -/
theorem exists_Ico_right_redConjList_const (cs : List (A × B)) (x : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ Set.Ico x (x + δ),
      redConjList cs y = redConjList cs x ∧
        cutRho A B (evalConjList cs) y = cutRho A B (redWord cs x) y := by
  induction cs generalizing x with
  | nil => exact ⟨1, zero_lt_one, fun y _ ↦ by simp⟩
  | cons p cs ih =>
    let f : ℝ ≃o ℝ := cutRho A B (conjElem p)
    obtain ⟨δ', hδ', hih⟩ := ih (f x)
    obtain ⟨δ₁, hδ₁, hball⟩ := Metric.continuousAt_iff.mp f.continuous.continuousAt δ' hδ'
    have hmem_f : ∀ {y : ℝ}, y ∈ Set.Ico x (x + δ₁) → f y ∈ Set.Ico (f x) (f x + δ') := by
      intro y hy; refine ⟨f.monotone hy.1, ?_⟩
      have hfdist := hball <| by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hy.1)]; linarith [hy.2]
      rw [Real.dist_eq, abs_lt] at hfdist; linarith [hfdist.2]
    by_cases hlt : cutRhoA A p.1⁻¹ x < 1 / 2
    · have hx_lt : x < cutRhoA A p.1 (1 / 2) := (cutRhoA_inv_lt_half_iff p.1 x).mp hlt
      refine ⟨min δ₁ (cutRhoA A p.1 (1 / 2) - x), lt_min hδ₁ (sub_pos.mpr hx_lt), fun y hy ↦ ?_⟩
      have hy_δ₁ : y ∈ Set.Ico x (x + δ₁) :=
        ⟨hy.1, hy.2.trans_le (add_le_add_right (min_le_left _ _) x)⟩
      have hy_lt : y < cutRhoA A p.1 (1 / 2) := by
        have := hy.2.trans_le (add_le_add_right (min_le_right _ _) x); linarith
      have hy_cut : cutRhoA A p.1⁻¹ y < 1 / 2 := (cutRhoA_inv_lt_half_iff p.1 y).mpr hy_lt
      have hfy_eq : f y = y := cutRho_conjElem_eq_self_of_le p hy_lt.le
      obtain ⟨hred, heval⟩ := hih (f y) (hmem_f hy_δ₁)
      refine ⟨?_, ?_⟩
      · rw [redConjList_cons_of_lt cs hy_cut, redConjList_cons_of_lt cs hlt]; exact hred
      · rw [evalConjList_cons, map_mul, RelIso.mul_apply, heval,
          redWord_eq_evalConjList (p :: cs) x, redConjList_cons_of_lt cs hlt,
          ← redWord_eq_evalConjList, hfy_eq]
    · have hge : 1 / 2 ≤ cutRhoA A p.1⁻¹ x := not_lt.mp hlt
      refine ⟨δ₁, hδ₁, fun y hy ↦ ?_⟩
      have hy_ge : 1 / 2 ≤ cutRhoA A p.1⁻¹ y := hge.trans ((cutRhoA A p.1⁻¹).monotone hy.1)
      obtain ⟨hred, heval⟩ := hih (f y) (hmem_f hy)
      refine ⟨?_, ?_⟩
      · rw [redConjList_cons_of_ge cs hy_ge, redConjList_cons_of_ge cs hge]
        exact congrArg (p :: ·) hred
      · rw [evalConjList_cons, map_mul, RelIso.mul_apply, heval,
          redWord_eq_evalConjList (p :: cs) x, redConjList_cons_of_ge cs hge,
          evalConjList_cons, map_mul, RelIso.mul_apply, ← redWord_eq_evalConjList]

/-- **Lemma 3.9(iii)**: on `[x, ∞)`, `cutRho A B (redWord cs x)`
agrees with `widetildeRho A B (redWord cs x)`. -/
theorem cutRho_redWord_eq_widetildeRho_of_le (cs : List (A × B)) (x : ℝ) {y : ℝ} (hxy : x ≤ y) :
    cutRho A B (redWord cs x) y = widetildeRho A B (redWord cs x) y := by
  induction cs generalizing x y with
  | nil => simp
  | cons p cs ih =>
    by_cases hlt : cutRhoA A p.1⁻¹ x < 1 / 2
    · have hfx_eq : cutRho A B (conjElem p) x = x :=
        cutRho_conjElem_eq_self_of_le p ((cutRhoA_inv_lt_half_iff p.1 x).mp hlt).le
      have hxy' : cutRho A B (conjElem p) x ≤ y := by rwa [hfx_eq]
      rw [redWord_eq_evalConjList, redConjList_cons_of_lt cs hlt, ← redWord_eq_evalConjList]
      exact ih (cutRho A B (conjElem p) x) hxy'
    · have hge : 1 / 2 ≤ cutRhoA A p.1⁻¹ x := not_lt.mp hlt
      have hx_ge : cutRhoA A p.1 (1 / 2) ≤ x := (half_le_cutRhoA_inv_iff p.1 x).mp hge
      have hconj_eq : cutRho A B (conjElem p) y = widetildeRho A B (conjElem p) y :=
        cutRho_conjElem_eq_widetildeRho_of_le p (hx_ge.trans hxy)
      have hle_img : cutRho A B (conjElem p) x ≤ cutRho A B (conjElem p) y :=
        (cutRho A B (conjElem p)).monotone hxy
      rw [redWord_eq_evalConjList, redConjList_cons_of_ge cs hge, evalConjList_cons, map_mul,
        map_mul, RelIso.mul_apply, RelIso.mul_apply, ← redWord_eq_evalConjList,
        ih (cutRho A B (conjElem p) x) hle_img, hconj_eq]

/-- **Lemma 3.9, parts (i)–(iii)** packaged together on `[x, x + δ)` and
`[x, ∞)`. -/
theorem lem_reduction (cs : List (A × B)) (x : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧
      (∀ y ∈ Set.Ico x (x + δ),
        redConjList cs y = redConjList cs x ∧
        redWord cs y = redWord cs x ∧
        cutRho A B (evalConjList cs) y = cutRho A B (redWord cs x) y) ∧
      (∀ y : ℝ, x ≤ y → cutRho A B (redWord cs x) y = widetildeRho A B (redWord cs x) y) := by
  obtain ⟨δ, hδ, hIco⟩ := exists_Ico_right_redConjList_const (A := A) (B := B) cs x
  refine ⟨δ, hδ, fun y hy ↦ ?_, fun y hy ↦ cutRho_redWord_eq_widetildeRho_of_le cs x hy⟩
  obtain ⟨hred, heval⟩ := hIco y hy
  exact ⟨hred, congrArg evalConjList hred, heval⟩

/-- Contrapositive of the Lemma 3.9 jump criterion: if no step along the trajectory of `x` hits
`1/2` under `cutRhoA A (cs[i]).1⁻¹`, then `redConjList cs` is locally constant on some `[y₀, x]`
with `y₀ < x`. -/
theorem exists_Icc_left_redConjList_const (cs : List (A × B)) (x : ℝ)
    (h : ∀ i : Fin cs.length, cutRhoA A (cs[i]).1⁻¹ (trajPoint cs i.1 x) ≠ 1 / 2) :
    ∃ y₀ : ℝ, y₀ < x ∧ ∀ y ∈ Set.Icc y₀ x, redConjList cs y = redConjList cs x := by
  induction cs generalizing x with
  | nil => exact ⟨x - 1, by linarith, fun _ _ ↦ rfl⟩
  | cons p cs ih =>
    have h0 : cutRhoA A p.1⁻¹ x ≠ 1 / 2 := by simpa [trajPoint_zero] using h ⟨0, Nat.succ_pos _⟩
    let f : ℝ ≃o ℝ := cutRho A B (conjElem p)
    have htail : ∀ j : Fin cs.length, cutRhoA A (cs[j]).1⁻¹ (trajPoint cs j.1 (f x)) ≠ 1 / 2 :=
      fun j ↦ by have hj := h j.succ; rwa [Fin.val_succ, trajPoint_succ_cons] at hj
    obtain ⟨z₀, hz₀, hih⟩ := ih (f x) htail
    let y₁ : ℝ := f.symm z₀
    have hy₁ : y₁ < x := by simpa [y₁] using f.symm.strictMono hz₀
    have hmem_f : ∀ {y : ℝ}, y ∈ Set.Icc y₁ x → f y ∈ Set.Icc z₀ (f x) := fun hy ↦
      ⟨by simpa [y₁] using f.monotone hy.1, f.monotone hy.2⟩
    rcases lt_or_gt_of_ne h0 with hlt | hgt
    · refine ⟨y₁, hy₁, fun y hy ↦ ?_⟩
      have hy_lt : cutRhoA A p.1⁻¹ y < 1 / 2 := ((cutRhoA A p.1⁻¹).monotone hy.2).trans_lt hlt
      rw [redConjList_cons_of_lt cs hy_lt, redConjList_cons_of_lt cs hlt]
      exact hih (f y) (hmem_f hy)
    · have hcut_lt : cutRhoA A p.1 (1 / 2) < x := (half_lt_cutRhoA_inv_iff p.1 x).mp hgt
      refine ⟨max y₁ (cutRhoA A p.1 (1 / 2)), max_lt hy₁ hcut_lt, fun y hy ↦ ?_⟩
      have hy_ge : 1 / 2 ≤ cutRhoA A p.1⁻¹ y :=
        (half_le_cutRhoA_inv_iff p.1 y).mpr ((le_max_right _ _).trans hy.1)
      rw [redConjList_cons_of_ge cs hy_ge, redConjList_cons_of_ge cs hgt.le]
      exact congrArg (p :: ·) (hih (f y) (hmem_f ⟨(le_max_left _ _).trans hy.1, hy.2⟩))

/-- **Lemma 3.9 jump criterion (list form)**: if `redConjList cs y ≠ redConjList cs x` for all
`y < x`, then `trajPoint cs i.1 x = cutRhoA A (cs[i]).1 (1 / 2)` for some `i : Fin cs.length`. -/
theorem exists_trajPoint_eq_cutRhoA_half_of_redConjList_jump (cs : List (A × B)) (x : ℝ)
    (hjump : ∀ y : ℝ, y < x → redConjList cs y ≠ redConjList cs x) :
    ∃ i : Fin cs.length, trajPoint cs i.1 x = cutRhoA A (cs[i]).1 (1 / 2) := by
  by_contra hno; push Not at hno
  have hne : ∀ i : Fin cs.length, cutRhoA A (cs[i]).1⁻¹ (trajPoint cs i.1 x) ≠ 1 / 2 :=
    fun i ↦ (cutRhoA_inv_eq_half_iff (cs[i]).1 (trajPoint cs i.1 x)).not.mpr (hno i)
  obtain ⟨y₀, hy₀, hconst⟩ := exists_Icc_left_redConjList_const cs x hne
  exact hjump y₀ hy₀ (hconst y₀ ⟨le_rfl, hy₀.le⟩)

/-- **Lemma 3.9 jump criterion (word form)**: if `redWord cs y ≠ redWord cs x` for all `y < x`,
then `trajPoint cs i.1 x = cutRhoA A (cs[i]).1 (1 / 2)` for some `i : Fin cs.length`. -/
theorem exists_trajPoint_eq_cutRhoA_half_of_redWord_jump (cs : List (A × B)) (x : ℝ)
    (hjump : ∀ y : ℝ, y < x → redWord cs y ≠ redWord cs x) :
    ∃ i : Fin cs.length, trajPoint cs i.1 x = cutRhoA A (cs[i]).1 (1 / 2) :=
  exists_trajPoint_eq_cutRhoA_half_of_redConjList_jump cs x fun y hy heq ↦
    hjump y hy (congrArg evalConjList heq)

/-- **Lemma 3.9 jump criterion (inverse threshold form)**: if `redWord cs y ≠ redWord cs x` for
all `y < x`, then `cutRhoA A (cs[i]).1⁻¹ (trajPoint cs i.1 x) = 1 / 2` for some `i`. -/
theorem exists_cutRhoA_inv_trajPoint_eq_half_of_redWord_jump (cs : List (A × B)) (x : ℝ)
    (hjump : ∀ y : ℝ, y < x → redWord cs y ≠ redWord cs x) :
    ∃ i : Fin cs.length, cutRhoA A (cs[i]).1⁻¹ (trajPoint cs i.1 x) = 1 / 2 := by
  obtain ⟨i, hi⟩ := exists_trajPoint_eq_cutRhoA_half_of_redWord_jump cs x hjump
  exact ⟨i, (cutRhoA_inv_eq_half_iff (cs[i]).1 (trajPoint cs i.1 x)).mpr hi⟩

end Reduction

end Papers.arxiv_2606_13838
