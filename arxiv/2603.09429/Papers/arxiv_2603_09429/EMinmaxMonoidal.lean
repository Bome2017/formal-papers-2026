module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eigil Fjeldgren Rischel, "Convex Duality
   Made Difficult", arXiv:2603.09429 (v1), https://arxiv.org/abs/2603.09429, DOI:
   https://doi.org/10.4204/EPTCS.442.1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Monoidal.Category
public import Mathlib.CategoryTheory.Monoidal.Functor
public import Mathlib.CategoryTheory.Monoidal.Opposite
public import Papers.arxiv_2603_09429.MinmaxMonoidal

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Extended-Real Monoidal Structure on Minmax and Optimization Categories

This module formalizes the extended-real ($\overline{\mathbb{R}}$) monoidal
structures on `EConcObjᵒᵖ`, `EConvNoBotObj`, `EConvSemiObj`, `EConcNoTopObjᵒᵖ`,
`EMinmaxNoBotObj`, `EMinmaxNoTopObj`, and `MinmaxNonemptyPrimalObj`, together with strong
monoidality of the embeddings and optimal-value functors $(-)^+$ and $(-)^-$, from Section 4
(`Definition efr-001N`, `Proposition efr-002D`, `Remark efr-002Q`) of Eigil Fjeldgren Rischel,
*Convex Duality Made Difficult* (`arXiv:2603.09429v1`), under standard Lean axioms.

In Lean's `EReal`, `⊥ + ⊤ = ⊥`, so unrestricted `IsEConvexFn` is not closed under pointwise
sums (`counterexample_isEConvexFn_sum`). Restricting to `(-∞, ∞]` (`≠ ⊥`), `[-∞, ∞)` (`≠ ⊤`),
or functions that are either everywhere `≠ ⊥` or identically `⊥` restores monoidality, while
`IsEConcaveFn` is unconditionally closed under `+`.

## Source correspondence

* Definition `efr-001N`, Proposition `efr-002D`, Remark `efr-002Q` (`convex.tex`, lines 84–90,
  161–167): `counterexample_isEConvexFn_sum`, `isEConvexFn_sum_of_ne_bot`,
  `isEConvexFn_sum_of_ne_top`, `isEConvexFn_sum_of_ne_bot_or_const_bot`, `isEConcaveFn_sum`,
  `EConcObj.tensorObj`, `EConvNoBotObj`, `EConvSemiObj`, `EConcNoTopObj`, `EMinmaxNoBotObj`,
  `EMinmaxNoTopObj`, `MinmaxNonemptyPrimalObj`, `econvNoBotToEMinmaxNoBot`,
  `econcNoTopOpToEMinmaxNoTop`, `minmaxPrimalSemi`, `minmaxDualNoTop`,
  `minmaxDual_tensorObj_iso`, `eminmaxMonoidal_nondegenerate_witness`.
-/

public section

open CategoryTheory Convexity
open scoped CategoryTheory.MonoidalCategory

namespace Papers.arxiv_2603_09429

open scoped Papers.arxiv_2603_09429

universe u v

section ExtendedMonoidalStructure

private lemma ereal_coe_mul_ne_bot_monoidal {c : ℝ} (hc : 0 ≤ c) {a : EReal} (ha : a ≠ ⊥) :
    (c : EReal) * a ≠ ⊥ := by
  by_cases hc0 : c = 0
  · subst hc0; simp
  have hcpos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
  intro hbot
  rcases (EReal.mul_eq_bot _ _).mp hbot with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
  · exact absurd h1 (EReal.coe_ne_bot _)
  · exact absurd h2 ha
  · exact absurd h1 (EReal.coe_ne_top _)
  · exact (EReal.coe_pos.mpr hcpos).asymm h1

private lemma ereal_coe_mul_ne_top_monoidal {c : ℝ} (hc : 0 ≤ c) {a : EReal} (ha : a ≠ ⊤) :
    (c : EReal) * a ≠ ⊤ := by
  by_cases hc0 : c = 0
  · subst hc0; simp
  have hcpos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
  intro htop
  rcases (EReal.mul_eq_top _ _).mp htop with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩
  · exact absurd h1 (EReal.coe_ne_bot _)
  · exact (EReal.coe_pos.mpr hcpos).asymm h1
  · exact absurd h1 (EReal.coe_ne_top _)
  · exact absurd h2 ha

private lemma ereal_coe_mul_add_le {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (a₁ a₂ b₁ b₂ : EReal) :
    ((θ : EReal) * a₁ + ((1 - θ : ℝ) : EReal) * a₂) +
        ((θ : EReal) * b₁ + ((1 - θ : ℝ) : EReal) * b₂) ≤
      (θ : EReal) * (a₁ + b₁) + ((1 - θ : ℝ) : EReal) * (a₂ + b₂) := by
  have h1θ : 0 ≤ 1 - θ := sub_nonneg.mpr h1
  rcases eq_or_ne θ 0 with rfl | hθ0
  · simp
  rcases eq_or_ne θ 1 with rfl | hθ1
  · simp
  have hθp : 0 < θ := lt_of_le_of_ne h0 (Ne.symm hθ0)
  have h1θp : 0 < 1 - θ := lt_of_le_of_ne h1θ (sub_ne_zero.mpr (Ne.symm hθ1)).symm
  by_cases hbot : a₁ = ⊥ ∨ a₂ = ⊥ ∨ b₁ = ⊥ ∨ b₂ = ⊥
  · rcases hbot with rfl | rfl | rfl | rfl
    · rw [EReal.coe_mul_bot_of_pos hθp, EReal.bot_add, EReal.bot_add]; exact bot_le
    · rw [EReal.coe_mul_bot_of_pos h1θp, EReal.add_bot, EReal.bot_add]; exact bot_le
    · rw [EReal.coe_mul_bot_of_pos hθp, EReal.bot_add, EReal.add_bot]; exact bot_le
    · rw [EReal.coe_mul_bot_of_pos h1θp, EReal.add_bot, EReal.add_bot]; exact bot_le
  push Not at hbot
  rcases hbot with ⟨ha1b, ha2b, hb1b, hb2b⟩
  by_cases htop : a₁ = ⊤ ∨ a₂ = ⊤ ∨ b₁ = ⊤ ∨ b₂ = ⊤
  · have hm1 : (θ : EReal) * (a₁ + b₁) ≠ ⊥ :=
      ereal_coe_mul_ne_bot_monoidal h0 (EReal.add_ne_bot_iff.mpr ⟨ha1b, hb1b⟩)
    have hm2 : ((1 - θ : ℝ) : EReal) * (a₂ + b₂) ≠ ⊥ :=
      ereal_coe_mul_ne_bot_monoidal h1θ (EReal.add_ne_bot_iff.mpr ⟨ha2b, hb2b⟩)
    rcases htop with rfl | rfl | rfl | rfl
    · rw [EReal.top_add_of_ne_bot hb1b, EReal.coe_mul_top_of_pos hθp,
        EReal.top_add_of_ne_bot hm2]; exact le_top
    · rw [EReal.top_add_of_ne_bot hb2b, EReal.coe_mul_top_of_pos h1θp,
        EReal.add_top_of_ne_bot hm1]; exact le_top
    · rw [EReal.add_top_of_ne_bot ha1b, EReal.coe_mul_top_of_pos hθp,
        EReal.top_add_of_ne_bot hm2]; exact le_top
    · rw [EReal.add_top_of_ne_bot ha2b, EReal.coe_mul_top_of_pos h1θp,
        EReal.add_top_of_ne_bot hm1]; exact le_top
  push Not at htop
  rcases htop with ⟨ha1t, ha2t, hb1t, hb2t⟩
  lift a₁ to ℝ using ⟨ha1t, ha1b⟩; lift a₂ to ℝ using ⟨ha2t, ha2b⟩
  lift b₁ to ℝ using ⟨hb1t, hb1b⟩; lift b₂ to ℝ using ⟨hb2t, hb2b⟩
  norm_cast; linarith

lemma ereal_add_ne_top {a b : EReal} (ha : a ≠ ⊤) (hb : b ≠ ⊤) : a + b ≠ ⊤ := by
  intro h
  rcases (EReal.add_eq_top_iff).mp h with ⟨h1, _⟩ | ⟨_, h2⟩
  · exact ha h1
  · exact hb h2

lemma ne_bot_or_const_bot_add {X Y : Type*} (f : X → EReal) (g : Y → EReal)
    (hf : (∀ x, f x ≠ ⊥) ∨ (∀ x, f x = ⊥)) (hg : (∀ y, g y ≠ ⊥) ∨ (∀ y, g y = ⊥)) :
    (∀ p : X × Y, f p.1 + g p.2 ≠ ⊥) ∨ (∀ p : X × Y, f p.1 + g p.2 = ⊥) := by
  rcases hf with hf_nb | hf_bot
  · rcases hg with hg_nb | hg_bot
    · exact Or.inl fun p ↦ EReal.add_ne_bot_iff.mpr ⟨hf_nb p.1, hg_nb p.2⟩
    · exact Or.inr fun p ↦ by rw [hg_bot p.2, EReal.add_bot]
  · exact Or.inr fun p ↦ by rw [hf_bot p.1, EReal.bot_add]

lemma unitProblem_primalVal_eq_zero (x : PUnit.{u + 1}) :
    (⟨fun _ : PUnit.{u + 1} × PUnit.{v + 1} ↦ (0 : ℝ), fun _ ↦ IsConvexFn.const 0,
      fun _ ↦ IsConcaveFn.const 0⟩ : MinmaxProblem PUnit.{u + 1} PUnit.{v + 1}).primalVal x =
      0 := by
  rw [MinmaxProblem.primalVal_def]
  exact le_antisymm (iSup_le fun _ ↦ le_rfl)
    (le_iSup (fun _ : PUnit.{v + 1} ↦ (0 : EReal)) PUnit.unit)

lemma unitProblem_dualVal_eq_zero (y : PUnit.{v + 1}) :
    (⟨fun _ : PUnit.{u + 1} × PUnit.{v + 1} ↦ (0 : ℝ), fun _ ↦ IsConvexFn.const 0,
      fun _ ↦ IsConcaveFn.const 0⟩ : MinmaxProblem PUnit.{u + 1} PUnit.{v + 1}).dualVal y =
      0 := by
  rw [MinmaxProblem.dualVal_def]
  exact le_antisymm (iInf_le (fun _ : PUnit.{u + 1} ↦ (0 : EReal)) PUnit.unit)
    (le_iInf fun _ ↦ le_rfl)

lemma isEConcaveFn_const_zero {Z : Type*} [ConvexSpace ℝ Z] :
    IsEConcaveFn (fun _ : Z ↦ (0 : EReal)) := by
  have h : (fun _ : Z ↦ (0 : EReal)) = -(fun _ : Z ↦ (0 : EReal)) := by ext; simp
  rw [h]
  exact (isEConvexFn_const (Z := Z) 0).neg

private noncomputable def cexF (t : ℝ) : EReal :=
  if t < 0 then ⊥ else if t = 0 then 0 else ⊤

private noncomputable def cexG (s : ℝ) : EReal := cexF (-s)

private lemma cexF_isEConvexFn :
    @IsEConvexFn ℝ ConvexSpace.ofModule cexF := by
  let _ : ConvexSpace ℝ ℝ := ConvexSpace.ofModule
  let _ : IsModuleConvexSpace ℝ ℝ := IsModuleConvexSpace.of_module
  intro x y θ h0 h1 hne1 hne2
  rw [convexCombPair_eq_sum]; simp only [smul_eq_mul]
  by_cases hx : x < 0
  · have hfx : cexF x = ⊥ := by simp [cexF, hx]
    have hfy_nt : cexF y ≠ ⊤ := fun h ↦ hne1 ⟨hfx, h⟩
    have hy : y ≤ 0 := by
      by_contra h; push Not at h
      exact hfy_nt (by simp [cexF, not_lt_of_gt h, ne_of_gt h])
    rcases eq_or_ne θ 0 with rfl | hθ0
    · simp
    have hθp : 0 < θ := lt_of_le_of_ne h0 (Ne.symm hθ0)
    have hcomb : θ * x + (1 - θ) * y < 0 := by nlinarith
    have hres : cexF (θ * x + (1 - θ) * y) = ⊥ := by simp [cexF, hcomb]
    rw [hres]; exact bot_le
  · by_cases hy : y < 0
    · have hfy : cexF y = ⊥ := by simp [cexF, hy]
      have hfx_nt : cexF x ≠ ⊤ := fun h ↦ hne2 ⟨h, hfy⟩
      have hx' : x ≤ 0 := by
        by_contra h; push Not at h
        exact hfx_nt (by simp [cexF, not_lt_of_gt h, ne_of_gt h])
      rcases eq_or_ne θ 1 with rfl | hθ1
      · simp
      have h1θp : 0 < 1 - θ := sub_pos.mpr (lt_of_le_of_ne h1 hθ1)
      have hcomb : θ * x + (1 - θ) * y < 0 := by nlinarith
      have hres : cexF (θ * x + (1 - θ) * y) = ⊥ := by simp [cexF, hcomb]
      rw [hres]; exact bot_le
    · have hx0 : 0 ≤ x := not_lt.mp hx
      have hy0 : 0 ≤ y := not_lt.mp hy
      rcases eq_or_ne θ 0 with rfl | hθ0
      · simp
      rcases eq_or_ne θ 1 with rfl | hθ1
      · simp
      have hθp : 0 < θ := lt_of_le_of_ne h0 (Ne.symm hθ0)
      have h1θp : 0 < 1 - θ := sub_pos.mpr (lt_of_le_of_ne h1 hθ1)
      rcases eq_or_ne x 0 with rfl | hxne
      · rcases eq_or_ne y 0 with rfl | hyne
        · simp [cexF]
        · have hfy : cexF y = ⊤ := by simp [cexF, hy, hyne]
          have hfx : cexF 0 = 0 := by simp [cexF]
          rw [hfy, hfx, mul_zero, EReal.coe_mul_top_of_pos h1θp, zero_add]; exact le_top
      · have hfx : cexF x = ⊤ := by simp [cexF, hx, hxne]
        have hfy_nb : cexF y ≠ ⊥ := by dsimp [cexF]; split_ifs <;> simp_all
        have hm2 : ((1 - θ : ℝ) : EReal) * cexF y ≠ ⊥ :=
          ereal_coe_mul_ne_bot_monoidal (sub_nonneg.mpr h1) hfy_nb
        rw [hfx, EReal.coe_mul_top_of_pos hθp, EReal.top_add_of_ne_bot hm2]; exact le_top

private lemma cexG_isEConvexFn :
    @IsEConvexFn ℝ ConvexSpace.ofModule cexG := by
  let _ : ConvexSpace ℝ ℝ := ConvexSpace.ofModule
  let _ : IsModuleConvexSpace ℝ ℝ := IsModuleConvexSpace.of_module
  have haff : IsAffineMap ℝ (fun s : ℝ ↦ -s) :=
    (isVectorAffine_iff_isAffineMap _).mp (fun n w x _ ↦ by
      simp only [Finset.sum_neg_distrib, smul_neg])
  exact cexF_isEConvexFn.comp_affine haff

/-- Counterexample showing unrestricted `IsEConvexFn` is not closed under pointwise addition in
`EReal` (since `⊥ + ⊤ = ⊥`). -/
theorem counterexample_isEConvexFn_sum :
    let _ : ConvexSpace ℝ ℝ := ConvexSpace.ofModule
    ∃ (f g : ℝ → EReal), IsEConvexFn f ∧ IsEConvexFn g ∧
      ¬ IsEConvexFn (fun p : ℝ × ℝ ↦ f p.1 + g p.2) := by
  let _ : ConvexSpace ℝ ℝ := ConvexSpace.ofModule
  let _ : IsModuleConvexSpace ℝ ℝ := IsModuleConvexSpace.of_module
  refine ⟨cexF, cexG, cexF_isEConvexFn, cexG_isEConvexFn, fun hconv ↦ ?_⟩
  have h := hconv ((-1 : ℝ), (-1 : ℝ)) ((1 : ℝ), (1 : ℝ)) (1 / 2 : ℝ)
    (by norm_num) (by norm_num) (by simp [cexF, cexG]) (by simp [cexF, cexG])
  dsimp only at h
  rw [Prod.fst_convexCombPair, Prod.snd_convexCombPair] at h
  have hmid1 : convexCombPair (1 / 2 : ℝ) (1 - 1 / 2) (by norm_num) (by norm_num) (by norm_num)
      (-1 : ℝ) 1 = 0 := by rw [convexCombPair_eq_sum]; norm_num
  rw [hmid1] at h
  have hf0 : cexF 0 = 0 := by simp [cexF]
  have hg0 : cexG 0 = 0 := by simp [cexG, cexF]
  have hp1 : cexF (-1) + cexG (-1) = ⊥ := by simp [cexF, cexG]
  have hp2 : cexF 1 + cexG 1 = ⊥ := by simp [cexF, cexG]
  rw [hf0, hg0, hp1, hp2, zero_add, EReal.coe_mul_bot_of_pos (by norm_num),
    EReal.bot_add] at h
  exact absurd (le_bot_iff.mp h) (by norm_num)

/-- Sum of extended-real convex functions taking values in `(-∞, ∞]` is convex
(Remark `efr-002Q`). -/
lemma isEConvexFn_sum_of_ne_bot {X Y : Type*} [ConvexSpace ℝ X] [ConvexSpace ℝ Y]
    {f : X → EReal} {g : Y → EReal} (hf : IsEConvexFn f) (hg : IsEConvexFn g)
    (hf_nb : ∀ x, f x ≠ ⊥) (hg_nb : ∀ y, g y ≠ ⊥) :
    IsEConvexFn (fun p : X × Y ↦ f p.1 + g p.2) := by
  intro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ θ h0 h1 _ _
  dsimp only
  rw [Prod.fst_convexCombPair, Prod.snd_convexCombPair]
  exact (add_le_add (hf x₁ x₂ θ h0 h1 (fun h ↦ hf_nb x₁ h.1) (fun h ↦ hf_nb x₂ h.2))
    (hg y₁ y₂ θ h0 h1 (fun h ↦ hg_nb y₁ h.1) (fun h ↦ hg_nb y₂ h.2))).trans
    (ereal_coe_mul_add_le h0 h1 (f x₁) (f x₂) (g y₁) (g y₂))

/-- Sum of extended-real convex functions taking values in `[-∞, ∞)` is convex
(Remark `efr-002Q`). -/
lemma isEConvexFn_sum_of_ne_top {X Y : Type*} [ConvexSpace ℝ X] [ConvexSpace ℝ Y]
    {f : X → EReal} {g : Y → EReal} (hf : IsEConvexFn f) (hg : IsEConvexFn g)
    (hf_nt : ∀ x, f x ≠ ⊤) (hg_nt : ∀ y, g y ≠ ⊤) :
    IsEConvexFn (fun p : X × Y ↦ f p.1 + g p.2) := by
  intro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ θ h0 h1 _ _
  dsimp only
  rw [Prod.fst_convexCombPair, Prod.snd_convexCombPair]
  exact (add_le_add (hf x₁ x₂ θ h0 h1 (fun h ↦ hf_nt x₂ h.2) (fun h ↦ hf_nt x₁ h.1))
    (hg y₁ y₂ θ h0 h1 (fun h ↦ hg_nt y₂ h.2) (fun h ↦ hg_nt y₁ h.1))).trans
    (ereal_coe_mul_add_le h0 h1 (f x₁) (f x₂) (g y₁) (g y₂))

/-- Sum of extended-real convex functions that are either everywhere `≠ ⊥` or identically `⊥`
is convex. -/
lemma isEConvexFn_sum_of_ne_bot_or_const_bot {X Y : Type*} [ConvexSpace ℝ X] [ConvexSpace ℝ Y]
    {f : X → EReal} {g : Y → EReal} (hf : IsEConvexFn f) (hg : IsEConvexFn g)
    (hf_disj : (∀ x, f x ≠ ⊥) ∨ (∀ x, f x = ⊥))
    (hg_disj : (∀ y, g y ≠ ⊥) ∨ (∀ y, g y = ⊥)) :
    IsEConvexFn (fun p : X × Y ↦ f p.1 + g p.2) := by
  rcases hf_disj with hf_nb | hf_bot
  · rcases hg_disj with hg_nb | hg_bot
    · exact isEConvexFn_sum_of_ne_bot hf hg hf_nb hg_nb
    · have : (fun p : X × Y ↦ f p.1 + g p.2) = fun _ ↦ ⊥ := by ext p; simp [hg_bot p.2]
      rw [this]; exact isEConvexFn_const ⊥
  · have : (fun p : X × Y ↦ f p.1 + g p.2) = fun _ ↦ ⊥ := by ext p; simp [hf_bot p.1]
    rw [this]; exact isEConvexFn_const ⊥

/-- Unconditionally, the pointwise sum of two extended-real concave functions is concave. -/
lemma isEConcaveFn_sum {X Y : Type*} [ConvexSpace ℝ X] [ConvexSpace ℝ Y]
    {f : X → EReal} {g : Y → EReal} (hf : IsEConcaveFn f) (hg : IsEConcaveFn g) :
    IsEConcaveFn (fun p : X × Y ↦ f p.1 + g p.2) := by
  intro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ θ h0 h1 hne1 hne2
  change -(f _ + g _) ≤ (θ : EReal) * (-(f x₁ + g y₁)) + ((1 - θ : ℝ) : EReal) * (-(f x₂ + g y₂))
  dsimp only [Pi.neg_apply] at hne1 hne2
  rw [Prod.fst_convexCombPair, Prod.snd_convexCombPair]
  rcases eq_or_ne θ 0 with rfl | hθ0
  · simp
  rcases eq_or_ne θ 1 with rfl | hθ1
  · simp
  have hθp : 0 < θ := lt_of_le_of_ne h0 (Ne.symm hθ0)
  have h1θp : 0 < 1 - θ := sub_pos.mpr (lt_of_le_of_ne h1 hθ1)
  by_cases h1b : f x₁ + g y₁ = ⊥
  · have hnt2 : f x₂ + g y₂ ≠ ⊤ := fun h2t ↦ hne2 ⟨by simp [h1b], by simp [h2t]⟩
    have hm2 : ((1 - θ : ℝ) : EReal) * (-(f x₂ + g y₂)) ≠ ⊥ :=
      ereal_coe_mul_ne_bot_monoidal (sub_nonneg.mpr h1) (by simp [hnt2])
    rw [h1b, EReal.neg_bot, EReal.coe_mul_top_of_pos hθp, EReal.top_add_of_ne_bot hm2]
    exact le_top
  by_cases h2b : f x₂ + g y₂ = ⊥
  · have hnt1 : f x₁ + g y₁ ≠ ⊤ := fun h1t ↦ hne1 ⟨by simp [h1t], by simp [h2b]⟩
    have hm1 : (θ : EReal) * (-(f x₁ + g y₁)) ≠ ⊥ :=
      ereal_coe_mul_ne_bot_monoidal h0 (by simp [hnt1])
    rw [h2b, EReal.neg_bot, EReal.coe_mul_top_of_pos h1θp, EReal.add_top_of_ne_bot hm1]
    exact le_top
  rw [EReal.add_eq_bot_iff, not_or] at h1b h2b
  rcases h1b with ⟨hf1b, hg1b⟩
  rcases h2b with ⟨hf2b, hg2b⟩
  have hf_le := hf x₁ x₂ θ h0 h1 (fun h ↦ hf2b (EReal.neg_eq_top_iff.mp h.2))
    (fun h ↦ hf1b (EReal.neg_eq_top_iff.mp h.1))
  have hg_le := hg y₁ y₂ θ h0 h1 (fun h ↦ hg2b (EReal.neg_eq_top_iff.mp h.2))
    (fun h ↦ hg1b (EReal.neg_eq_top_iff.mp h.1))
  have hxm_nb : f (convexCombPair θ (1 - θ) h0 (sub_nonneg.mpr h1)
      (add_sub_cancel θ 1) x₁ x₂) ≠ ⊥ := by
    intro hxm_b
    have hf_le' := hf_le; dsimp only [Pi.neg_apply] at hf_le'; rw [hxm_b, EReal.neg_bot] at hf_le'
    have h1t : (θ : EReal) * (-f x₁) ≠ ⊤ := ereal_coe_mul_ne_top_monoidal h0 (by simp [hf1b])
    have h2t : ((1 - θ : ℝ) : EReal) * (-f x₂) ≠ ⊤ :=
      ereal_coe_mul_ne_top_monoidal (sub_nonneg.mpr h1) (by simp [hf2b])
    rcases (EReal.add_eq_top_iff).mp (top_le_iff.mp hf_le') with ⟨h, _⟩ | ⟨_, h⟩
    · exact absurd h h1t
    · exact absurd h h2t
  have hym_nb : g (convexCombPair θ (1 - θ) h0 (sub_nonneg.mpr h1)
      (add_sub_cancel θ 1) y₁ y₂) ≠ ⊥ := by
    intro hym_b
    have hg_le' := hg_le; dsimp only [Pi.neg_apply] at hg_le'; rw [hym_b, EReal.neg_bot] at hg_le'
    have h1t : (θ : EReal) * (-g y₁) ≠ ⊤ := ereal_coe_mul_ne_top_monoidal h0 (by simp [hg1b])
    have h2t : ((1 - θ : ℝ) : EReal) * (-g y₂) ≠ ⊤ :=
      ereal_coe_mul_ne_top_monoidal (sub_nonneg.mpr h1) (by simp [hg2b])
    rcases (EReal.add_eq_top_iff).mp (top_le_iff.mp hg_le') with ⟨h, _⟩ | ⟨_, h⟩
    · exact absurd h h1t
    · exact absurd h h2t
  have hneg_m : -(f (convexCombPair θ (1 - θ) h0 (sub_nonneg.mpr h1)
      (add_sub_cancel θ 1) x₁ x₂) +
    g (convexCombPair θ (1 - θ) h0 (sub_nonneg.mpr h1)
      (add_sub_cancel θ 1) y₁ y₂)) =
    (-f (convexCombPair θ (1 - θ) h0 (sub_nonneg.mpr h1) (add_sub_cancel θ 1) x₁ x₂)) +
    (-g (convexCombPair θ (1 - θ) h0 (sub_nonneg.mpr h1) (add_sub_cancel θ 1) y₁ y₂)) := by
    rw [EReal.neg_add (.inl hxm_nb) (.inr hym_nb), sub_eq_add_neg]
  have hneg_1 : -(f x₁ + g y₁) = (-f x₁) + (-g y₁) := by
    rw [EReal.neg_add (.inl hf1b) (.inr hg1b), sub_eq_add_neg]
  have hneg_2 : -(f x₂ + g y₂) = (-f x₂) + (-g y₂) := by
    rw [EReal.neg_add (.inl hf2b) (.inr hg2b), sub_eq_add_neg]
  rw [hneg_m, hneg_1, hneg_2]
  exact (add_le_add hf_le hg_le).trans
    (ereal_coe_mul_add_le h0 h1 (-f x₁) (-f x₂) (-g y₁) (-g y₂))

/-- Monoidal product in `EConcObj` (Proposition `efr-002D` / Remark `efr-002Q`). -/
@[expose] noncomputable def EConcObj.tensorObj (X Y : EConcObj.{u}) : EConcObj.{u} where
  carrier := X.carrier × Y.carrier
  instConvex := inferInstance
  fn p := X.fn p.1 + Y.fn p.2
  concave_fn := isEConcaveFn_sum X.concave_fn Y.concave_fn

/-- Monoidal unit in `EConcObj.{u}` (Proposition `efr-002D` / Remark `efr-002Q`). -/
@[expose] noncomputable def EConcObj.unit : EConcObj.{u} :=
  ⟨PUnit.{u + 1}, instConvexSpacePUnit, fun _ ↦ 0, isEConcaveFn_const_zero⟩

lemma econcOp_eq_of_fun {X Y : EConcObj.{u}ᵒᵖ} {f g : X ⟶ Y}
    (h : (f.unop.1 : Y.unop.carrier → X.unop.carrier) = g.unop.1) : f = g :=
  Quiver.Hom.unop_inj (Subtype.ext (ConvexSpace.AffineMap.ext h))

/-- Scoped `MonoidalCategoryStruct` instance on `EConcObjᵒᵖ`. -/
noncomputable scoped instance instMonoidalCategoryStructEConcObjOp :
    MonoidalCategoryStruct (EConcObj.{u}ᵒᵖ) where
  tensorObj X Y := Opposite.op (X.unop.tensorObj Y.unop)
  whiskerLeft X _ _ g := Opposite.op ⟨affineProdMap (ConvexSpace.AffineMap.id _) g.unop.1,
    fun p ↦ add_le_add le_rfl (g.unop.2 p.2)⟩
  whiskerRight f Y := Opposite.op ⟨affineProdMap f.unop.1 (ConvexSpace.AffineMap.id _),
    fun p ↦ add_le_add (f.unop.2 p.1) le_rfl⟩
  tensorHom f g := Opposite.op ⟨affineProdMap f.unop.1 g.unop.1,
    fun p ↦ add_le_add (f.unop.2 p.1) (g.unop.2 p.2)⟩
  tensorUnit := Opposite.op EConcObj.unit.{u}
  associator _ _ _ :=
    { hom := Opposite.op ⟨{ toFun := fun p ↦ ((p.1, p.2.1), p.2.2) },
        fun _ ↦ le_of_eq (add_assoc _ _ _).symm⟩
      inv := Opposite.op ⟨{ toFun := fun p ↦ (p.1.1, (p.1.2, p.2)) },
        fun _ ↦ le_of_eq (add_assoc _ _ _)⟩
      hom_inv_id := econcOp_eq_of_fun rfl, inv_hom_id := econcOp_eq_of_fun rfl }
  leftUnitor _ :=
    { hom := Opposite.op ⟨{ toFun := fun x ↦ ((PUnit.unit : PUnit.{u + 1}), x) },
        fun _ ↦ le_of_eq (zero_add _).symm⟩
      inv := Opposite.op ⟨{ toFun := Prod.snd }, fun _ ↦ le_of_eq (zero_add _)⟩
      hom_inv_id := econcOp_eq_of_fun rfl, inv_hom_id := econcOp_eq_of_fun rfl }
  rightUnitor _ :=
    { hom := Opposite.op ⟨{ toFun := fun x ↦ (x, (PUnit.unit : PUnit.{u + 1})) },
        fun _ ↦ le_of_eq (add_zero _).symm⟩
      inv := Opposite.op ⟨{ toFun := Prod.fst }, fun _ ↦ le_of_eq (add_zero _)⟩
      hom_inv_id := econcOp_eq_of_fun rfl, inv_hom_id := econcOp_eq_of_fun rfl }

/-- Scoped `MonoidalCategory` instance on `EConcObjᵒᵖ` (Remark `efr-002Q`). -/
noncomputable scoped instance instMonoidalCategoryEConcObjOp :
    MonoidalCategory (EConcObj.{u}ᵒᵖ) :=
  MonoidalCategory.ofTensorHom (fun _ _ ↦ econcOp_eq_of_fun rfl)
    (fun _ _ _ _ ↦ econcOp_eq_of_fun rfl) (fun _ _ ↦ econcOp_eq_of_fun rfl)
    (fun _ _ _ _ ↦ econcOp_eq_of_fun rfl) (fun _ _ _ ↦ econcOp_eq_of_fun rfl)
      (fun _ ↦ econcOp_eq_of_fun rfl) (fun _ ↦ econcOp_eq_of_fun rfl)
    (fun _ _ _ _ ↦ econcOp_eq_of_fun rfl) (fun _ _ ↦ econcOp_eq_of_fun rfl)

/-- Extended-real convex spaces whose objective never takes `⊥` (domain `(-∞, ∞]`,
Remark `efr-002Q`). -/
@[ext]
structure EConvNoBotObj : Type (u + 1) where
  /-- Underlying `EConvObj`. -/
  toEConvObj : EConvObj.{u}
  /-- Absence of `⊥` values. -/
  ne_bot : ∀ x : toEConvObj.carrier, toEConvObj.fn x ≠ ⊥

/-- Scoped `Category` instance on `EConvNoBotObj`. -/
scoped instance instCategoryEConvNoBotObj : Category (EConvNoBotObj.{u}) :=
  { Hom := fun X Y ↦ X.toEConvObj ⟶ Y.toEConvObj, id := fun X ↦ 𝟙 X.toEConvObj,
    comp := fun f g ↦ f ≫ g }

/-- Monoidal product in `EConvNoBotObj` (Remark `efr-002Q`). -/
@[expose] noncomputable def EConvNoBotObj.tensorObj (X Y : EConvNoBotObj.{u}) :
    EConvNoBotObj.{u} where
  toEConvObj :=
    { carrier := X.toEConvObj.carrier × Y.toEConvObj.carrier, instConvex := inferInstance
      fn := fun p ↦ X.toEConvObj.fn p.1 + Y.toEConvObj.fn p.2
      convex_fn := isEConvexFn_sum_of_ne_bot X.toEConvObj.convex_fn Y.toEConvObj.convex_fn
        X.ne_bot Y.ne_bot }
  ne_bot p := EReal.add_ne_bot_iff.mpr ⟨X.ne_bot p.1, Y.ne_bot p.2⟩

/-- Monoidal unit in `EConvNoBotObj.{u}` (Remark `efr-002Q`). -/
@[expose] noncomputable def EConvNoBotObj.unit : EConvNoBotObj.{u} where
  toEConvObj := ⟨PUnit.{u + 1}, instConvexSpacePUnit, fun _ ↦ 0, isEConvexFn_const 0⟩
  ne_bot _ := EReal.coe_ne_bot 0

lemma econvNoBot_eq_of_fun {X Y : EConvNoBotObj.{u}} {f g : X ⟶ Y}
    (h : (f.1 : X.toEConvObj.carrier → Y.toEConvObj.carrier) = g.1) : f = g :=
  Subtype.ext (ConvexSpace.AffineMap.ext h)

/-- Scoped `MonoidalCategoryStruct` instance on `EConvNoBotObj`. -/
noncomputable scoped instance instMonoidalCategoryStructEConvNoBotObj :
    MonoidalCategoryStruct (EConvNoBotObj.{u}) where
  tensorObj := EConvNoBotObj.tensorObj
  whiskerLeft X _ _ g := ⟨affineProdMap (ConvexSpace.AffineMap.id _) g.1,
    fun p ↦ add_le_add le_rfl (g.2 p.2)⟩
  whiskerRight f Y := ⟨affineProdMap f.1 (ConvexSpace.AffineMap.id _),
    fun p ↦ add_le_add (f.2 p.1) le_rfl⟩
  tensorHom f g := ⟨affineProdMap f.1 g.1, fun p ↦ add_le_add (f.2 p.1) (g.2 p.2)⟩
  tensorUnit := EConvNoBotObj.unit.{u}
  associator _ _ _ :=
    { hom := ⟨{ toFun := fun p ↦ (p.1.1, (p.1.2, p.2)) }, fun _ ↦ le_of_eq (add_assoc _ _ _).symm⟩
      inv := ⟨{ toFun := fun p ↦ ((p.1, p.2.1), p.2.2) }, fun _ ↦ le_of_eq (add_assoc _ _ _)⟩
      hom_inv_id := econvNoBot_eq_of_fun rfl, inv_hom_id := econvNoBot_eq_of_fun rfl }
  leftUnitor _ :=
    { hom := ⟨{ toFun := Prod.snd }, fun _ ↦ le_of_eq (zero_add _).symm⟩
      inv := ⟨{ toFun := fun x ↦ (PUnit.unit, x) }, fun _ ↦ le_of_eq (zero_add _)⟩
      hom_inv_id := econvNoBot_eq_of_fun rfl, inv_hom_id := econvNoBot_eq_of_fun rfl }
  rightUnitor _ :=
    { hom := ⟨{ toFun := Prod.fst }, fun _ ↦ le_of_eq (add_zero _).symm⟩
      inv := ⟨{ toFun := fun x ↦ (x, PUnit.unit) }, fun _ ↦ le_of_eq (add_zero _)⟩
      hom_inv_id := econvNoBot_eq_of_fun rfl, inv_hom_id := econvNoBot_eq_of_fun rfl }

/-- Scoped `MonoidalCategory` instance on `EConvNoBotObj` (Remark `efr-002Q`). -/
noncomputable scoped instance instMonoidalCategoryEConvNoBotObj :
    MonoidalCategory (EConvNoBotObj.{u}) :=
  MonoidalCategory.ofTensorHom (fun _ _ ↦ econvNoBot_eq_of_fun rfl)
    (fun _ _ _ _ ↦ econvNoBot_eq_of_fun rfl) (fun _ _ ↦ econvNoBot_eq_of_fun rfl)
    (fun _ _ _ _ ↦ econvNoBot_eq_of_fun rfl) (fun _ _ _ ↦ econvNoBot_eq_of_fun rfl)
      (fun _ ↦ econvNoBot_eq_of_fun rfl) (fun _ ↦ econvNoBot_eq_of_fun rfl)
    (fun _ _ _ _ ↦ econvNoBot_eq_of_fun rfl) (fun _ _ ↦ econvNoBot_eq_of_fun rfl)

/-- Extended-real convex spaces whose objective is either everywhere `≠ ⊥` or identically `⊥`
(the image category of `minmaxPrimal`, Proposition `efr-002D`). -/
@[ext]
structure EConvSemiObj : Type (u + 1) where
  /-- Underlying `EConvObj`. -/
  toEConvObj : EConvObj.{u}
  /-- Objective is either everywhere `≠ ⊥` or identically `⊥`. -/
  ne_bot_or_const_bot : (∀ x : toEConvObj.carrier, toEConvObj.fn x ≠ ⊥) ∨
    (∀ x : toEConvObj.carrier, toEConvObj.fn x = ⊥)

/-- Scoped `Category` instance on `EConvSemiObj`. -/
scoped instance instCategoryEConvSemiObj : Category (EConvSemiObj.{u}) :=
  { Hom := fun X Y ↦ X.toEConvObj ⟶ Y.toEConvObj, id := fun X ↦ 𝟙 X.toEConvObj,
    comp := fun f g ↦ f ≫ g }

/-- Monoidal product in `EConvSemiObj` (Proposition `efr-002D`). -/
@[expose] noncomputable def EConvSemiObj.tensorObj (X Y : EConvSemiObj.{u}) :
    EConvSemiObj.{u} where
  toEConvObj :=
    { carrier := X.toEConvObj.carrier × Y.toEConvObj.carrier, instConvex := inferInstance
      fn := fun p ↦ X.toEConvObj.fn p.1 + Y.toEConvObj.fn p.2
      convex_fn := isEConvexFn_sum_of_ne_bot_or_const_bot X.toEConvObj.convex_fn
        Y.toEConvObj.convex_fn X.ne_bot_or_const_bot Y.ne_bot_or_const_bot }
  ne_bot_or_const_bot := ne_bot_or_const_bot_add X.toEConvObj.fn Y.toEConvObj.fn
    X.ne_bot_or_const_bot Y.ne_bot_or_const_bot

/-- Monoidal unit in `EConvSemiObj.{u}` (Proposition `efr-002D`). -/
@[expose] noncomputable def EConvSemiObj.unit : EConvSemiObj.{u} where
  toEConvObj := ⟨PUnit.{u + 1}, instConvexSpacePUnit, fun _ ↦ 0, isEConvexFn_const 0⟩
  ne_bot_or_const_bot := Or.inl fun _ ↦ EReal.coe_ne_bot 0

lemma econvSemi_eq_of_fun {X Y : EConvSemiObj.{u}} {f g : X ⟶ Y}
    (h : (f.1 : X.toEConvObj.carrier → Y.toEConvObj.carrier) = g.1) : f = g :=
  Subtype.ext (ConvexSpace.AffineMap.ext h)

/-- Scoped `MonoidalCategoryStruct` instance on `EConvSemiObj`. -/
noncomputable scoped instance instMonoidalCategoryStructEConvSemiObj :
    MonoidalCategoryStruct (EConvSemiObj.{u}) where
  tensorObj := EConvSemiObj.tensorObj
  whiskerLeft X _ _ g := ⟨affineProdMap (ConvexSpace.AffineMap.id _) g.1,
    fun p ↦ add_le_add le_rfl (g.2 p.2)⟩
  whiskerRight f Y := ⟨affineProdMap f.1 (ConvexSpace.AffineMap.id _),
    fun p ↦ add_le_add (f.2 p.1) le_rfl⟩
  tensorHom f g := ⟨affineProdMap f.1 g.1, fun p ↦ add_le_add (f.2 p.1) (g.2 p.2)⟩
  tensorUnit := EConvSemiObj.unit.{u}
  associator _ _ _ :=
    { hom := ⟨{ toFun := fun p ↦ (p.1.1, (p.1.2, p.2)) }, fun _ ↦ le_of_eq (add_assoc _ _ _).symm⟩
      inv := ⟨{ toFun := fun p ↦ ((p.1, p.2.1), p.2.2) }, fun _ ↦ le_of_eq (add_assoc _ _ _)⟩
      hom_inv_id := econvSemi_eq_of_fun rfl, inv_hom_id := econvSemi_eq_of_fun rfl }
  leftUnitor _ :=
    { hom := ⟨{ toFun := Prod.snd }, fun _ ↦ le_of_eq (zero_add _).symm⟩
      inv := ⟨{ toFun := fun x ↦ (PUnit.unit, x) }, fun _ ↦ le_of_eq (zero_add _)⟩
      hom_inv_id := econvSemi_eq_of_fun rfl, inv_hom_id := econvSemi_eq_of_fun rfl }
  rightUnitor _ :=
    { hom := ⟨{ toFun := Prod.fst }, fun _ ↦ le_of_eq (add_zero _).symm⟩
      inv := ⟨{ toFun := fun x ↦ (x, PUnit.unit) }, fun _ ↦ le_of_eq (add_zero _)⟩
      hom_inv_id := econvSemi_eq_of_fun rfl, inv_hom_id := econvSemi_eq_of_fun rfl }

/-- Scoped `MonoidalCategory` instance on `EConvSemiObj` (Proposition `efr-002D`). -/
noncomputable scoped instance instMonoidalCategoryEConvSemiObj :
    MonoidalCategory (EConvSemiObj.{u}) :=
  MonoidalCategory.ofTensorHom (fun _ _ ↦ econvSemi_eq_of_fun rfl)
    (fun _ _ _ _ ↦ econvSemi_eq_of_fun rfl) (fun _ _ ↦ econvSemi_eq_of_fun rfl)
    (fun _ _ _ _ ↦ econvSemi_eq_of_fun rfl) (fun _ _ _ ↦ econvSemi_eq_of_fun rfl)
      (fun _ ↦ econvSemi_eq_of_fun rfl) (fun _ ↦ econvSemi_eq_of_fun rfl)
    (fun _ _ _ _ ↦ econvSemi_eq_of_fun rfl) (fun _ _ ↦ econvSemi_eq_of_fun rfl)

/-- Extended-real concave spaces whose objective never takes `⊤` (domain `[-∞, ∞)`,
Remark `efr-002Q`). -/
@[ext]
structure EConcNoTopObj : Type (u + 1) where
  /-- Underlying `EConcObj`. -/
  toEConcObj : EConcObj.{u}
  /-- Absence of `⊤` values. -/
  ne_top : ∀ y : toEConcObj.carrier, toEConcObj.fn y ≠ ⊤

/-- Scoped `Category` instance on `EConcNoTopObj`. -/
scoped instance instCategoryEConcNoTopObj : Category (EConcNoTopObj.{u}) :=
  { Hom := fun X Y ↦ X.toEConcObj ⟶ Y.toEConcObj, id := fun X ↦ 𝟙 X.toEConcObj,
    comp := fun f g ↦ f ≫ g }

/-- Monoidal product in `EConcNoTopObj` (Remark `efr-002Q`). -/
@[expose] noncomputable def EConcNoTopObj.tensorObj (X Y : EConcNoTopObj.{u}) :
    EConcNoTopObj.{u} where
  toEConcObj :=
    { carrier := X.toEConcObj.carrier × Y.toEConcObj.carrier, instConvex := inferInstance
      fn := fun p ↦ X.toEConcObj.fn p.1 + Y.toEConcObj.fn p.2
      concave_fn := isEConcaveFn_sum X.toEConcObj.concave_fn Y.toEConcObj.concave_fn }
  ne_top p := ereal_add_ne_top (X.ne_top p.1) (Y.ne_top p.2)

/-- Monoidal unit in `EConcNoTopObj.{u}` (Remark `efr-002Q`). -/
@[expose] noncomputable def EConcNoTopObj.unit : EConcNoTopObj.{u} where
  toEConcObj := ⟨PUnit.{u + 1}, instConvexSpacePUnit, fun _ ↦ 0, isEConcaveFn_const_zero⟩
  ne_top _ := EReal.coe_ne_top 0

lemma econcNoTopOp_eq_of_fun {X Y : EConcNoTopObj.{u}ᵒᵖ} {f g : X ⟶ Y}
    (h : (f.unop.1 : Y.unop.toEConcObj.carrier → X.unop.toEConcObj.carrier) = g.unop.1) :
    f = g :=
  Quiver.Hom.unop_inj (Subtype.ext (ConvexSpace.AffineMap.ext h))

/-- Scoped `MonoidalCategoryStruct` instance on `EConcNoTopObjᵒᵖ`. -/
noncomputable scoped instance instMonoidalCategoryStructEConcNoTopObjOp :
    MonoidalCategoryStruct (EConcNoTopObj.{u}ᵒᵖ) where
  tensorObj X Y := Opposite.op (X.unop.tensorObj Y.unop)
  whiskerLeft X _ _ g := Opposite.op ⟨affineProdMap (ConvexSpace.AffineMap.id _) g.unop.1,
    fun p ↦ add_le_add le_rfl (g.unop.2 p.2)⟩
  whiskerRight f Y := Opposite.op ⟨affineProdMap f.unop.1 (ConvexSpace.AffineMap.id _),
    fun p ↦ add_le_add (f.unop.2 p.1) le_rfl⟩
  tensorHom f g := Opposite.op ⟨affineProdMap f.unop.1 g.unop.1,
    fun p ↦ add_le_add (f.unop.2 p.1) (g.unop.2 p.2)⟩
  tensorUnit := Opposite.op EConcNoTopObj.unit.{u}
  associator _ _ _ :=
    { hom := Opposite.op ⟨{ toFun := fun p ↦ ((p.1, p.2.1), p.2.2) },
        fun _ ↦ le_of_eq (add_assoc _ _ _).symm⟩
      inv := Opposite.op ⟨{ toFun := fun p ↦ (p.1.1, (p.1.2, p.2)) },
        fun _ ↦ le_of_eq (add_assoc _ _ _)⟩
      hom_inv_id := econcNoTopOp_eq_of_fun rfl, inv_hom_id := econcNoTopOp_eq_of_fun rfl }
  leftUnitor _ :=
    { hom := Opposite.op ⟨{ toFun := fun x ↦ ((PUnit.unit : PUnit.{u + 1}), x) },
        fun _ ↦ le_of_eq (zero_add _).symm⟩
      inv := Opposite.op ⟨{ toFun := Prod.snd }, fun _ ↦ le_of_eq (zero_add _)⟩
      hom_inv_id := econcNoTopOp_eq_of_fun rfl, inv_hom_id := econcNoTopOp_eq_of_fun rfl }
  rightUnitor _ :=
    { hom := Opposite.op ⟨{ toFun := fun x ↦ (x, (PUnit.unit : PUnit.{u + 1})) },
        fun _ ↦ le_of_eq (add_zero _).symm⟩
      inv := Opposite.op ⟨{ toFun := Prod.fst }, fun _ ↦ le_of_eq (add_zero _)⟩
      hom_inv_id := econcNoTopOp_eq_of_fun rfl, inv_hom_id := econcNoTopOp_eq_of_fun rfl }

/-- Scoped `MonoidalCategory` instance on `EConcNoTopObjᵒᵖ` (Remark `efr-002Q`). -/
noncomputable scoped instance instMonoidalCategoryEConcNoTopObjOp :
    MonoidalCategory (EConcNoTopObj.{u}ᵒᵖ) :=
  MonoidalCategory.ofTensorHom (fun _ _ ↦ econcNoTopOp_eq_of_fun rfl)
    (fun _ _ _ _ ↦ econcNoTopOp_eq_of_fun rfl) (fun _ _ ↦ econcNoTopOp_eq_of_fun rfl)
    (fun _ _ _ _ ↦ econcNoTopOp_eq_of_fun rfl) (fun _ _ _ ↦ econcNoTopOp_eq_of_fun rfl)
      (fun _ ↦ econcNoTopOp_eq_of_fun rfl) (fun _ ↦ econcNoTopOp_eq_of_fun rfl)
    (fun _ _ _ _ ↦ econcNoTopOp_eq_of_fun rfl) (fun _ _ ↦ econcNoTopOp_eq_of_fun rfl)

/-- Extended-real minmax problems whose payoff never takes `⊥` (domain `(-∞, ∞]`,
Remark `efr-002Q`). -/
@[ext]
structure EMinmaxNoBotObj : Type (max (u + 1) (v + 1)) where
  /-- Underlying `EMinmaxObj`. -/
  toEMinmaxObj : EMinmaxObj.{u, v}
  /-- Absence of `⊥` payoff values. -/
  ne_bot : ∀ p : toEMinmaxObj.primal × toEMinmaxObj.dual, toEMinmaxObj.problem.payoff p ≠ ⊥

/-- Scoped `Category` instance on `EMinmaxNoBotObj`. -/
scoped instance instCategoryEMinmaxNoBotObj : Category (EMinmaxNoBotObj.{u, v}) :=
  { Hom := fun M N ↦ M.toEMinmaxObj ⟶ N.toEMinmaxObj, id := fun M ↦ 𝟙 M.toEMinmaxObj,
    comp := fun f g ↦ f ≫ g }

/-- Monoidal product in `EMinmaxNoBotObj` (Remark `efr-002Q`). -/
@[expose] noncomputable def EMinmaxNoBotObj.tensorObj (M N : EMinmaxNoBotObj.{u, v}) :
    EMinmaxNoBotObj.{u, v} where
  toEMinmaxObj :=
    { primal := M.toEMinmaxObj.primal × N.toEMinmaxObj.primal
      dual := M.toEMinmaxObj.dual × N.toEMinmaxObj.dual
      instPrimal := inferInstance, instDual := inferInstance
      problem :=
        { payoff := fun p ↦ M.toEMinmaxObj.problem.payoff (p.1.1, p.2.1) +
            N.toEMinmaxObj.problem.payoff (p.1.2, p.2.2)
          convex_left := fun yy ↦
            isEConvexFn_sum_of_ne_bot (M.toEMinmaxObj.problem.convex_left yy.1)
              (N.toEMinmaxObj.problem.convex_left yy.2)
              (fun x ↦ M.ne_bot (x, yy.1)) (fun x' ↦ N.ne_bot (x', yy.2))
          concave_right := fun xx ↦
            isEConcaveFn_sum (M.toEMinmaxObj.problem.concave_right xx.1)
              (N.toEMinmaxObj.problem.concave_right xx.2) } }
  ne_bot p := EReal.add_ne_bot_iff.mpr ⟨M.ne_bot (p.1.1, p.2.1), N.ne_bot (p.1.2, p.2.2)⟩

/-- Monoidal unit in `EMinmaxNoBotObj.{u, v}` (Remark `efr-002Q`). -/
@[expose] noncomputable def EMinmaxNoBotObj.unit : EMinmaxNoBotObj.{u, v} where
  toEMinmaxObj :=
    { primal := PUnit.{u + 1}, dual := PUnit.{v + 1}
      instPrimal := instConvexSpacePUnit, instDual := instConvexSpacePUnit
      problem :=
        { payoff := fun _ ↦ 0, convex_left := fun _ ↦ isEConvexFn_const (Z := PUnit.{u + 1}) 0
          concave_right := fun _ ↦ isEConcaveFn_const_zero } }
  ne_bot _ := EReal.coe_ne_bot 0

lemma eminmaxNoBot_eq_of_fun {M N : EMinmaxNoBotObj.{u, v}} {f g : M ⟶ N}
    (hf : (f.fwd : M.toEMinmaxObj.primal → N.toEMinmaxObj.primal) = g.fwd)
    (hb : (f.bwd : N.toEMinmaxObj.dual → M.toEMinmaxObj.dual) = g.bwd) : f = g :=
  EMinmaxHom.ext (ConvexSpace.AffineMap.ext hf) (ConvexSpace.AffineMap.ext hb)

/-- Scoped `MonoidalCategoryStruct` instance on `EMinmaxNoBotObj`. -/
noncomputable scoped instance instMonoidalCategoryStructEMinmaxNoBotObj :
    MonoidalCategoryStruct (EMinmaxNoBotObj.{u, v}) where
  tensorObj := EMinmaxNoBotObj.tensorObj
  whiskerLeft M _ _ g := ⟨affineProdMap (ConvexSpace.AffineMap.id _) g.fwd,
    affineProdMap (ConvexSpace.AffineMap.id _) g.bwd,
    fun p q ↦ add_le_add le_rfl (g.payoff_le p.2 q.2)⟩
  whiskerRight f N := ⟨affineProdMap f.fwd (ConvexSpace.AffineMap.id _),
    affineProdMap f.bwd (ConvexSpace.AffineMap.id _),
    fun p q ↦ add_le_add (f.payoff_le p.1 q.1) le_rfl⟩
  tensorHom f g := ⟨affineProdMap f.fwd g.fwd, affineProdMap f.bwd g.bwd,
    fun p q ↦ add_le_add (f.payoff_le p.1 q.1) (g.payoff_le p.2 q.2)⟩
  tensorUnit := EMinmaxNoBotObj.unit.{u, v}
  associator _ _ _ :=
    { hom := ⟨{ toFun := fun p ↦ (p.1.1, (p.1.2, p.2)) },
        { toFun := fun p ↦ ((p.1, p.2.1), p.2.2) }, fun _ _ ↦ le_of_eq (add_assoc _ _ _).symm⟩
      inv := ⟨{ toFun := fun p ↦ ((p.1, p.2.1), p.2.2) },
        { toFun := fun p ↦ (p.1.1, (p.1.2, p.2)) }, fun _ _ ↦ le_of_eq (add_assoc _ _ _)⟩
      hom_inv_id := eminmaxNoBot_eq_of_fun rfl rfl, inv_hom_id := eminmaxNoBot_eq_of_fun rfl rfl }
  leftUnitor _ :=
    { hom := ⟨{ toFun := Prod.snd }, { toFun := fun y ↦ ((PUnit.unit : PUnit.{v + 1}), y) },
        fun _ _ ↦ le_of_eq (zero_add _).symm⟩
      inv := ⟨{ toFun := fun x ↦ ((PUnit.unit : PUnit.{u + 1}), x) }, { toFun := Prod.snd },
        fun _ _ ↦ le_of_eq (zero_add _)⟩
      hom_inv_id := eminmaxNoBot_eq_of_fun rfl rfl, inv_hom_id := eminmaxNoBot_eq_of_fun rfl rfl }
  rightUnitor _ :=
    { hom := ⟨{ toFun := Prod.fst }, { toFun := fun y ↦ (y, (PUnit.unit : PUnit.{v + 1})) },
        fun _ _ ↦ le_of_eq (add_zero _).symm⟩
      inv := ⟨{ toFun := fun x ↦ (x, (PUnit.unit : PUnit.{u + 1})) }, { toFun := Prod.fst },
        fun _ _ ↦ le_of_eq (add_zero _)⟩
      hom_inv_id := eminmaxNoBot_eq_of_fun rfl rfl, inv_hom_id := eminmaxNoBot_eq_of_fun rfl rfl }

/-- Scoped `MonoidalCategory` instance on `EMinmaxNoBotObj` (Remark `efr-002Q`). -/
noncomputable scoped instance instMonoidalCategoryEMinmaxNoBotObj :
    MonoidalCategory (EMinmaxNoBotObj.{u, v}) :=
  MonoidalCategory.ofTensorHom (fun _ _ ↦ eminmaxNoBot_eq_of_fun rfl rfl)
    (fun _ _ _ _ ↦ eminmaxNoBot_eq_of_fun rfl rfl) (fun _ _ ↦ eminmaxNoBot_eq_of_fun rfl rfl)
    (fun _ _ _ _ ↦ eminmaxNoBot_eq_of_fun rfl rfl) (fun _ _ _ ↦ eminmaxNoBot_eq_of_fun rfl rfl)
      (fun _ ↦ eminmaxNoBot_eq_of_fun rfl rfl) (fun _ ↦ eminmaxNoBot_eq_of_fun rfl rfl)
    (fun _ _ _ _ ↦ eminmaxNoBot_eq_of_fun rfl rfl) (fun _ _ ↦ eminmaxNoBot_eq_of_fun rfl rfl)

/-- Extended-real minmax problems whose payoff never takes `⊤` (domain `[-∞, ∞)`,
Remark `efr-002Q`). -/
@[ext]
structure EMinmaxNoTopObj : Type (max (u + 1) (v + 1)) where
  /-- Underlying `EMinmaxObj`. -/
  toEMinmaxObj : EMinmaxObj.{u, v}
  /-- Absence of `⊤` payoff values. -/
  ne_top : ∀ p : toEMinmaxObj.primal × toEMinmaxObj.dual, toEMinmaxObj.problem.payoff p ≠ ⊤

/-- Scoped `Category` instance on `EMinmaxNoTopObj`. -/
scoped instance instCategoryEMinmaxNoTopObj : Category (EMinmaxNoTopObj.{u, v}) :=
  { Hom := fun M N ↦ M.toEMinmaxObj ⟶ N.toEMinmaxObj, id := fun M ↦ 𝟙 M.toEMinmaxObj,
    comp := fun f g ↦ f ≫ g }

/-- Monoidal product in `EMinmaxNoTopObj` (Remark `efr-002Q`). -/
@[expose] noncomputable def EMinmaxNoTopObj.tensorObj (M N : EMinmaxNoTopObj.{u, v}) :
    EMinmaxNoTopObj.{u, v} where
  toEMinmaxObj :=
    { primal := M.toEMinmaxObj.primal × N.toEMinmaxObj.primal
      dual := M.toEMinmaxObj.dual × N.toEMinmaxObj.dual
      instPrimal := inferInstance, instDual := inferInstance
      problem :=
        { payoff := fun p ↦ M.toEMinmaxObj.problem.payoff (p.1.1, p.2.1) +
            N.toEMinmaxObj.problem.payoff (p.1.2, p.2.2)
          convex_left := fun yy ↦
            isEConvexFn_sum_of_ne_top (M.toEMinmaxObj.problem.convex_left yy.1)
              (N.toEMinmaxObj.problem.convex_left yy.2)
              (fun x ↦ M.ne_top (x, yy.1)) (fun x' ↦ N.ne_top (x', yy.2))
          concave_right := fun xx ↦
            isEConcaveFn_sum (M.toEMinmaxObj.problem.concave_right xx.1)
              (N.toEMinmaxObj.problem.concave_right xx.2) } }
  ne_top p := ereal_add_ne_top (M.ne_top (p.1.1, p.2.1)) (N.ne_top (p.1.2, p.2.2))

/-- Monoidal unit in `EMinmaxNoTopObj.{u, v}` (Remark `efr-002Q`). -/
@[expose] noncomputable def EMinmaxNoTopObj.unit : EMinmaxNoTopObj.{u, v} where
  toEMinmaxObj :=
    { primal := PUnit.{u + 1}, dual := PUnit.{v + 1}
      instPrimal := instConvexSpacePUnit, instDual := instConvexSpacePUnit
      problem :=
        { payoff := fun _ ↦ 0, convex_left := fun _ ↦ isEConvexFn_const (Z := PUnit.{u + 1}) 0
          concave_right := fun _ ↦ isEConcaveFn_const_zero } }
  ne_top _ := EReal.coe_ne_top 0

lemma eminmaxNoTop_eq_of_fun {M N : EMinmaxNoTopObj.{u, v}} {f g : M ⟶ N}
    (hf : (f.fwd : M.toEMinmaxObj.primal → N.toEMinmaxObj.primal) = g.fwd)
    (hb : (f.bwd : N.toEMinmaxObj.dual → M.toEMinmaxObj.dual) = g.bwd) : f = g :=
  EMinmaxHom.ext (ConvexSpace.AffineMap.ext hf) (ConvexSpace.AffineMap.ext hb)

/-- Scoped `MonoidalCategoryStruct` instance on `EMinmaxNoTopObj`. -/
noncomputable scoped instance instMonoidalCategoryStructEMinmaxNoTopObj :
    MonoidalCategoryStruct (EMinmaxNoTopObj.{u, v}) where
  tensorObj := EMinmaxNoTopObj.tensorObj
  whiskerLeft M _ _ g := ⟨affineProdMap (ConvexSpace.AffineMap.id _) g.fwd,
    affineProdMap (ConvexSpace.AffineMap.id _) g.bwd,
    fun p q ↦ add_le_add le_rfl (g.payoff_le p.2 q.2)⟩
  whiskerRight f N := ⟨affineProdMap f.fwd (ConvexSpace.AffineMap.id _),
    affineProdMap f.bwd (ConvexSpace.AffineMap.id _),
    fun p q ↦ add_le_add (f.payoff_le p.1 q.1) le_rfl⟩
  tensorHom f g := ⟨affineProdMap f.fwd g.fwd, affineProdMap f.bwd g.bwd,
    fun p q ↦ add_le_add (f.payoff_le p.1 q.1) (g.payoff_le p.2 q.2)⟩
  tensorUnit := EMinmaxNoTopObj.unit.{u, v}
  associator _ _ _ :=
    { hom := ⟨{ toFun := fun p ↦ (p.1.1, (p.1.2, p.2)) },
        { toFun := fun p ↦ ((p.1, p.2.1), p.2.2) }, fun _ _ ↦ le_of_eq (add_assoc _ _ _).symm⟩
      inv := ⟨{ toFun := fun p ↦ ((p.1, p.2.1), p.2.2) },
        { toFun := fun p ↦ (p.1.1, (p.1.2, p.2)) }, fun _ _ ↦ le_of_eq (add_assoc _ _ _)⟩
      hom_inv_id := eminmaxNoTop_eq_of_fun rfl rfl, inv_hom_id := eminmaxNoTop_eq_of_fun rfl rfl }
  leftUnitor _ :=
    { hom := ⟨{ toFun := Prod.snd }, { toFun := fun y ↦ ((PUnit.unit : PUnit.{v + 1}), y) },
        fun _ _ ↦ le_of_eq (zero_add _).symm⟩
      inv := ⟨{ toFun := fun x ↦ ((PUnit.unit : PUnit.{u + 1}), x) }, { toFun := Prod.snd },
        fun _ _ ↦ le_of_eq (zero_add _)⟩
      hom_inv_id := eminmaxNoTop_eq_of_fun rfl rfl, inv_hom_id := eminmaxNoTop_eq_of_fun rfl rfl }
  rightUnitor _ :=
    { hom := ⟨{ toFun := Prod.fst }, { toFun := fun y ↦ (y, (PUnit.unit : PUnit.{v + 1})) },
        fun _ _ ↦ le_of_eq (add_zero _).symm⟩
      inv := ⟨{ toFun := fun x ↦ (x, (PUnit.unit : PUnit.{u + 1})) }, { toFun := Prod.fst },
        fun _ _ ↦ le_of_eq (add_zero _)⟩
      hom_inv_id := eminmaxNoTop_eq_of_fun rfl rfl, inv_hom_id := eminmaxNoTop_eq_of_fun rfl rfl }

/-- Scoped `MonoidalCategory` instance on `EMinmaxNoTopObj` (Remark `efr-002Q`). -/
noncomputable scoped instance instMonoidalCategoryEMinmaxNoTopObj :
    MonoidalCategory (EMinmaxNoTopObj.{u, v}) :=
  MonoidalCategory.ofTensorHom (fun _ _ ↦ eminmaxNoTop_eq_of_fun rfl rfl)
    (fun _ _ _ _ ↦ eminmaxNoTop_eq_of_fun rfl rfl) (fun _ _ ↦ eminmaxNoTop_eq_of_fun rfl rfl)
    (fun _ _ _ _ ↦ eminmaxNoTop_eq_of_fun rfl rfl) (fun _ _ _ ↦ eminmaxNoTop_eq_of_fun rfl rfl)
      (fun _ ↦ eminmaxNoTop_eq_of_fun rfl rfl) (fun _ ↦ eminmaxNoTop_eq_of_fun rfl rfl)
    (fun _ _ _ _ ↦ eminmaxNoTop_eq_of_fun rfl rfl) (fun _ _ ↦ eminmaxNoTop_eq_of_fun rfl rfl)

/-- Full subcategory of `MinmaxObj` on problems with nonempty primal spaces (for strong monoidality
of `(-)^-`, Proposition `efr-002D`). -/
@[ext]
structure MinmaxNonemptyPrimalObj : Type (max (u + 1) (v + 1)) where
  /-- Underlying `MinmaxObj`. -/
  toMinmaxObj : MinmaxObj.{u, v}
  /-- Nonemptiness of the primal convex space. -/
  nonempty_primal : Nonempty toMinmaxObj.primal

/-- Scoped `Category` instance on `MinmaxNonemptyPrimalObj`. -/
scoped instance instCategoryMinmaxNonemptyPrimalObj :
    Category (MinmaxNonemptyPrimalObj.{u, v}) :=
  { Hom := fun M N ↦ M.toMinmaxObj ⟶ N.toMinmaxObj, id := fun M ↦ 𝟙 M.toMinmaxObj,
    comp := fun f g ↦ f ≫ g }

/-- Monoidal product in `MinmaxNonemptyPrimalObj` (Proposition `efr-002D`). -/
@[expose] noncomputable def MinmaxNonemptyPrimalObj.tensorObj
    (M N : MinmaxNonemptyPrimalObj.{u, v}) : MinmaxNonemptyPrimalObj.{u, v} where
  toMinmaxObj := M.toMinmaxObj.tensorObj N.toMinmaxObj
  nonempty_primal := let ⟨x⟩ := M.nonempty_primal; let ⟨x'⟩ := N.nonempty_primal; ⟨(x, x')⟩

/-- Monoidal unit in `MinmaxNonemptyPrimalObj.{u, v}` (Proposition `efr-002D`). -/
@[expose] def MinmaxNonemptyPrimalObj.unit : MinmaxNonemptyPrimalObj.{u, v} :=
  ⟨MinmaxObj.unit.{u, v}, ⟨PUnit.unit⟩⟩

lemma minmaxNonempty_eq_of_fun {M N : MinmaxNonemptyPrimalObj.{u, v}} {f g : M ⟶ N}
    (hf : (f.fwd : M.toMinmaxObj.primal → N.toMinmaxObj.primal) = g.fwd)
    (hb : (f.bwd : N.toMinmaxObj.dual → M.toMinmaxObj.dual) = g.bwd) : f = g :=
  MinmaxHom.ext (ConvexSpace.AffineMap.ext hf) (ConvexSpace.AffineMap.ext hb)

/-- Scoped `MonoidalCategoryStruct` instance on `MinmaxNonemptyPrimalObj`. -/
noncomputable scoped instance instMonoidalCategoryStructMinmaxNonemptyPrimalObj :
    MonoidalCategoryStruct (MinmaxNonemptyPrimalObj.{u, v}) where
  tensorObj := MinmaxNonemptyPrimalObj.tensorObj
  whiskerLeft M _ _ g := MinmaxObj.tensorHom (𝟙 M.toMinmaxObj) g
  whiskerRight f N := MinmaxObj.tensorHom f (𝟙 N.toMinmaxObj)
  tensorHom f g := MinmaxObj.tensorHom f g
  tensorUnit := MinmaxNonemptyPrimalObj.unit.{u, v}
  associator M N P :=
    { hom := (α_ M.toMinmaxObj N.toMinmaxObj P.toMinmaxObj).hom
      inv := (α_ M.toMinmaxObj N.toMinmaxObj P.toMinmaxObj).inv
      hom_inv_id := minmaxNonempty_eq_of_fun rfl rfl
      inv_hom_id := minmaxNonempty_eq_of_fun rfl rfl }
  leftUnitor M :=
    { hom := (λ_ M.toMinmaxObj).hom, inv := (λ_ M.toMinmaxObj).inv
      hom_inv_id := minmaxNonempty_eq_of_fun rfl rfl
      inv_hom_id := minmaxNonempty_eq_of_fun rfl rfl }
  rightUnitor M :=
    { hom := (ρ_ M.toMinmaxObj).hom, inv := (ρ_ M.toMinmaxObj).inv
      hom_inv_id := minmaxNonempty_eq_of_fun rfl rfl
      inv_hom_id := minmaxNonempty_eq_of_fun rfl rfl }

/-- Scoped `MonoidalCategory` instance on `MinmaxNonemptyPrimalObj` (Proposition `efr-002D`). -/
noncomputable scoped instance instMonoidalCategoryMinmaxNonemptyPrimalObj :
    MonoidalCategory (MinmaxNonemptyPrimalObj.{u, v}) :=
  MonoidalCategory.ofTensorHom (fun _ _ ↦ minmaxNonempty_eq_of_fun rfl rfl)
    (fun _ _ _ _ ↦ minmaxNonempty_eq_of_fun rfl rfl) (fun _ _ ↦ minmaxNonempty_eq_of_fun rfl rfl)
    (fun _ _ _ _ ↦ minmaxNonempty_eq_of_fun rfl rfl) (fun _ _ _ ↦ minmaxNonempty_eq_of_fun rfl rfl)
      (fun _ ↦ minmaxNonempty_eq_of_fun rfl rfl) (fun _ ↦ minmaxNonempty_eq_of_fun rfl rfl)
    (fun _ _ _ _ ↦ minmaxNonempty_eq_of_fun rfl rfl) (fun _ _ ↦ minmaxNonempty_eq_of_fun rfl rfl)

/-- Embedding of `(-∞, ∞]`-valued convex functions into `(-∞, ∞]`-valued minmax problems
(Remark `efr-002Q`). -/
@[expose] noncomputable def econvNoBotToEMinmaxNoBot :
    EConvNoBotObj.{u} ⥤ EMinmaxNoBotObj.{u, v} where
  obj X :=
    { toEMinmaxObj := econvToEMinmax.{u, v}.obj X.toEConvObj, ne_bot := fun p ↦ X.ne_bot p.1 }
  map f := econvToEMinmax.{u, v}.map f

/-- Strong monoidal structure on `econvNoBotToEMinmaxNoBot` (Remark `efr-002Q`). -/
noncomputable def econvNoBotToEMinmaxNoBotCoreMonoidal :
    (econvNoBotToEMinmaxNoBot.{u, v}).CoreMonoidal where
  εIso :=
    { hom := ⟨{ toFun := fun x ↦ x }, { toFun := fun _ ↦ (PUnit.unit : PUnit.{v + 1}) },
        fun _ _ ↦ le_rfl⟩
      inv := ⟨{ toFun := fun x ↦ x }, { toFun := fun _ ↦ (PUnit.unit : PUnit.{v + 1}) },
        fun _ _ ↦ le_rfl⟩
      hom_inv_id := eminmaxNoBot_eq_of_fun rfl rfl, inv_hom_id := eminmaxNoBot_eq_of_fun rfl rfl }
  μIso _ _ :=
    { hom := ⟨{ toFun := fun p ↦ p },
        { toFun := fun _ ↦ ((PUnit.unit : PUnit.{v + 1}), (PUnit.unit : PUnit.{v + 1})) },
        fun _ _ ↦ le_rfl⟩
      inv := ⟨{ toFun := fun p ↦ p }, { toFun := fun _ ↦ (PUnit.unit : PUnit.{v + 1}) },
        fun _ _ ↦ le_rfl⟩
      hom_inv_id := eminmaxNoBot_eq_of_fun rfl rfl, inv_hom_id := eminmaxNoBot_eq_of_fun rfl rfl }
  μIso_hom_natural_left _ _ := eminmaxNoBot_eq_of_fun rfl rfl
  μIso_hom_natural_right _ _ := eminmaxNoBot_eq_of_fun rfl rfl
  associativity _ _ _ := eminmaxNoBot_eq_of_fun rfl rfl
  left_unitality _ := eminmaxNoBot_eq_of_fun rfl rfl
  right_unitality _ := eminmaxNoBot_eq_of_fun rfl rfl

/-- Scoped monoidal functor instance for `econvNoBotToEMinmaxNoBot` (Remark `efr-002Q`). -/
noncomputable scoped instance instFunctorMonoidalEConvNoBotToEMinmaxNoBot :
    (econvNoBotToEMinmaxNoBot.{u, v}).Monoidal :=
  econvNoBotToEMinmaxNoBotCoreMonoidal.{u, v}.toMonoidal

/-- Embedding of `[-∞, ∞)`-valued opposite concave functions into `[-∞, ∞)`-valued minmax problems
(Remark `efr-002Q`). -/
@[expose] noncomputable def econcNoTopOpToEMinmaxNoTop :
    EConcNoTopObj.{v}ᵒᵖ ⥤ EMinmaxNoTopObj.{u, v} where
  obj X :=
    { toEMinmaxObj := econcOpToEMinmax.{u, v}.obj (Opposite.op X.unop.toEConcObj)
      ne_top := fun p ↦ X.unop.ne_top p.2 }
  map f := econcOpToEMinmax.{u, v}.map (Opposite.op f.unop)

/-- Strong monoidal structure on `econcNoTopOpToEMinmaxNoTop` (Remark `efr-002Q`). -/
noncomputable def econcNoTopOpToEMinmaxNoTopCoreMonoidal :
    (econcNoTopOpToEMinmaxNoTop.{u, v}).CoreMonoidal where
  εIso :=
    { hom := ⟨{ toFun := fun _ ↦ (PUnit.unit : PUnit.{u + 1}) },
        ConvexSpace.AffineMap.id (R := ℝ) PUnit.{v + 1}, fun _ _ ↦ le_rfl⟩
      inv := ⟨{ toFun := fun _ ↦ (PUnit.unit : PUnit.{u + 1}) },
        ConvexSpace.AffineMap.id (R := ℝ) PUnit.{v + 1}, fun _ _ ↦ le_rfl⟩
      hom_inv_id := eminmaxNoTop_eq_of_fun rfl rfl, inv_hom_id := eminmaxNoTop_eq_of_fun rfl rfl }
  μIso X Y :=
    { hom := ⟨{ toFun := fun _ ↦ (PUnit.unit : PUnit.{u + 1}) },
        ConvexSpace.AffineMap.id (R := ℝ) (X.unop.toEConcObj.carrier × Y.unop.toEConcObj.carrier),
        fun _ _ ↦ le_rfl⟩
      inv := ⟨{ toFun := fun _ ↦ ((PUnit.unit : PUnit.{u + 1}), (PUnit.unit : PUnit.{u + 1})) },
        ConvexSpace.AffineMap.id (R := ℝ) (X.unop.toEConcObj.carrier × Y.unop.toEConcObj.carrier),
        fun _ _ ↦ le_rfl⟩
      hom_inv_id := eminmaxNoTop_eq_of_fun rfl rfl, inv_hom_id := eminmaxNoTop_eq_of_fun rfl rfl }
  μIso_hom_natural_left _ _ := eminmaxNoTop_eq_of_fun rfl (by ext p; rfl)
  μIso_hom_natural_right _ _ := eminmaxNoTop_eq_of_fun rfl (by ext p; rfl)
  associativity _ _ _ := eminmaxNoTop_eq_of_fun rfl (by ext p; rfl)
  left_unitality _ := eminmaxNoTop_eq_of_fun rfl (by ext x; rfl)
  right_unitality _ := eminmaxNoTop_eq_of_fun rfl (by ext x; rfl)

/-- Scoped monoidal functor instance for `econcNoTopOpToEMinmaxNoTop` (Remark `efr-002Q`). -/
noncomputable scoped instance instFunctorMonoidalEConcNoTopOpToEMinmaxNoTop :
    (econcNoTopOpToEMinmaxNoTop.{u, v}).Monoidal :=
  econcNoTopOpToEMinmaxNoTopCoreMonoidal.{u, v}.toMonoidal

/-- Primal optimal-value functor $(-)^+ : \mathsf{Minmax} \to \mathsf{Conv}_{\mathrm{semi}}$
landing in the monoidal subcategory of extended-real convex functions that are everywhere `≠ ⊥`
or identically `⊥` (Proposition `efr-002D`). -/
@[expose] noncomputable def minmaxPrimalSemi : MinmaxObj.{u, v} ⥤ EConvSemiObj.{u} where
  obj M :=
    { toEConvObj := minmaxPrimal.obj M
      ne_bot_or_const_bot := by
        by_cases hY : Nonempty M.dual
        · exact Or.inl fun x ↦ primalVal_ne_bot M.problem x
        · rw [not_nonempty_iff] at hY
          refine Or.inr fun (x : M.primal) ↦ ?_
          change M.problem.primalVal x = ⊥
          rw [MinmaxProblem.primalVal_def, iSup_of_empty] }
  map f := minmaxPrimal.map f

/-- Strong monoidal structure on `minmaxPrimalSemi : MinmaxObj.{u, v} ⥤ EConvSemiObj.{u}`
(Proposition `efr-002D`). -/
noncomputable def minmaxPrimalSemiCoreMonoidal : (minmaxPrimalSemi.{u, v}).CoreMonoidal where
  εIso :=
    { hom := ⟨ConvexSpace.AffineMap.id _, fun x ↦ by
        change (MinmaxObj.unit.{u, v}).problem.primalVal x ≤ 0
        exact le_of_eq (unitProblem_primalVal_eq_zero.{u, v} x)⟩
      inv := ⟨ConvexSpace.AffineMap.id _, fun x ↦ by
        change 0 ≤ (MinmaxObj.unit.{u, v}).problem.primalVal x
        exact le_of_eq (unitProblem_primalVal_eq_zero.{u, v} x).symm⟩
      hom_inv_id := econvSemi_eq_of_fun rfl, inv_hom_id := econvSemi_eq_of_fun rfl }
  μIso M N :=
    { hom := ⟨ConvexSpace.AffineMap.id _, fun p ↦ by
        change (M.problem.tensorProd N.problem).primalVal (p.1, p.2) ≤
          M.problem.primalVal p.1 + N.problem.primalVal p.2
        exact le_of_eq (M.problem.tensorProd_primalVal_eq_add N.problem p.1 p.2)⟩
      inv := ⟨ConvexSpace.AffineMap.id _, fun p ↦ by
        change M.problem.primalVal p.1 + N.problem.primalVal p.2 ≤
          (M.problem.tensorProd N.problem).primalVal (p.1, p.2)
        exact le_of_eq (M.problem.tensorProd_primalVal_eq_add N.problem p.1 p.2).symm⟩
      hom_inv_id := econvSemi_eq_of_fun rfl, inv_hom_id := econvSemi_eq_of_fun rfl }
  μIso_hom_natural_left _ _ := econvSemi_eq_of_fun rfl
  μIso_hom_natural_right _ _ := econvSemi_eq_of_fun rfl
  associativity _ _ _ := econvSemi_eq_of_fun rfl
  left_unitality _ := econvSemi_eq_of_fun rfl
  right_unitality _ := econvSemi_eq_of_fun rfl

/-- Scoped monoidal functor instance for `minmaxPrimalSemi` (Proposition `efr-002D`). -/
noncomputable scoped instance instFunctorMonoidalMinmaxPrimalSemi :
    (minmaxPrimalSemi.{u, v}).Monoidal := minmaxPrimalSemiCoreMonoidal.toMonoidal

/-- Dual optimal-value functor $(-)^- : \mathsf{Minmax}_{\ne \emptyset} \to
\mathsf{Conc}_{< \infty}^{\mathrm{op}}$ on minmax problems with nonempty primal spaces
(Proposition `efr-002D`). -/
@[expose] noncomputable def minmaxDualNoTop :
    MinmaxNonemptyPrimalObj.{u, v} ⥤ EConcNoTopObj.{v}ᵒᵖ where
  obj M := Opposite.op
    { toEConcObj := (minmaxDual.obj M.toMinmaxObj).unop
      ne_top := let _ := M.nonempty_primal; fun y ↦ dualVal_ne_top M.toMinmaxObj.problem y }
  map f := Opposite.op (minmaxDual.map f).unop

/-- Strong monoidal structure on
`minmaxDualNoTop : MinmaxNonemptyPrimalObj.{u, v} ⥤ EConcNoTopObj.{v}ᵒᵖ`
(Proposition `efr-002D`). -/
noncomputable def minmaxDualNoTopCoreMonoidal : (minmaxDualNoTop.{u, v}).CoreMonoidal where
  εIso :=
    { hom := Opposite.op ⟨ConvexSpace.AffineMap.id (R := ℝ) PUnit.{v + 1}, fun y ↦ by
        change (MinmaxObj.unit.{u, v}).problem.dualVal y ≤ 0
        exact le_of_eq (unitProblem_dualVal_eq_zero.{u, v} y)⟩
      inv := Opposite.op ⟨ConvexSpace.AffineMap.id (R := ℝ) PUnit.{v + 1}, fun y ↦ by
        change 0 ≤ (MinmaxObj.unit.{u, v}).problem.dualVal y
        exact le_of_eq (unitProblem_dualVal_eq_zero.{u, v} y).symm⟩
      hom_inv_id := econcNoTopOp_eq_of_fun rfl, inv_hom_id := econcNoTopOp_eq_of_fun rfl }
  μIso M N :=
    { hom := Opposite.op
        ⟨ConvexSpace.AffineMap.id (R := ℝ) (M.toMinmaxObj.dual × N.toMinmaxObj.dual), fun p ↦ by
          let _ := M.nonempty_primal; let _ := N.nonempty_primal
          change (M.toMinmaxObj.problem.tensorProd N.toMinmaxObj.problem).dualVal (p.1, p.2) ≤
            M.toMinmaxObj.problem.dualVal p.1 + N.toMinmaxObj.problem.dualVal p.2
          exact le_of_eq
            (M.toMinmaxObj.problem.tensorProd_dualVal_eq_add N.toMinmaxObj.problem p.1 p.2)⟩
      inv := Opposite.op
        ⟨ConvexSpace.AffineMap.id (R := ℝ) (M.toMinmaxObj.dual × N.toMinmaxObj.dual), fun p ↦ by
          let _ := M.nonempty_primal; let _ := N.nonempty_primal
          change M.toMinmaxObj.problem.dualVal p.1 + N.toMinmaxObj.problem.dualVal p.2 ≤
            (M.toMinmaxObj.problem.tensorProd N.toMinmaxObj.problem).dualVal (p.1, p.2)
          exact le_of_eq
            (M.toMinmaxObj.problem.tensorProd_dualVal_eq_add N.toMinmaxObj.problem p.1 p.2).symm⟩
      hom_inv_id := econcNoTopOp_eq_of_fun rfl, inv_hom_id := econcNoTopOp_eq_of_fun rfl }
  μIso_hom_natural_left _ _ := econcNoTopOp_eq_of_fun (by ext p; rfl)
  μIso_hom_natural_right _ _ := econcNoTopOp_eq_of_fun (by ext p; rfl)
  associativity _ _ _ := econcNoTopOp_eq_of_fun (by ext p; rfl)
  left_unitality _ := econcNoTopOp_eq_of_fun (by ext x; rfl)
  right_unitality _ := econcNoTopOp_eq_of_fun (by ext x; rfl)

/-- Scoped monoidal functor instance for `minmaxDualNoTop` (Proposition `efr-002D`). -/
noncomputable scoped instance instFunctorMonoidalMinmaxDualNoTop :
    (minmaxDualNoTop.{u, v}).Monoidal := minmaxDualNoTopCoreMonoidal.toMonoidal

/-- On nonempty primal spaces, `minmaxDual` preserves tensor products via the isomorphism
`minmaxDual.obj M ⊗ minmaxDual.obj N ≅ minmaxDual.obj (M ⊗ N)` in `EConcObj.{v}ᵒᵖ`
(Proposition `efr-002D`). -/
noncomputable def minmaxDual_tensorObj_iso (M N : MinmaxObj.{u, v})
    [Nonempty M.primal] [Nonempty N.primal] :
    minmaxDual.obj M ⊗ minmaxDual.obj N ≅ minmaxDual.obj (M ⊗ N) where
  hom := Opposite.op ⟨ConvexSpace.AffineMap.id (R := ℝ) (M.dual × N.dual), fun p ↦ le_of_eq (by
    change (M.problem.tensorProd N.problem).dualVal (p.1, p.2) =
      M.problem.dualVal p.1 + N.problem.dualVal p.2
    exact M.problem.tensorProd_dualVal_eq_add N.problem p.1 p.2)⟩
  inv := Opposite.op ⟨ConvexSpace.AffineMap.id (R := ℝ) (M.dual × N.dual), fun p ↦ le_of_eq (by
    change M.problem.dualVal p.1 + N.problem.dualVal p.2 =
      (M.problem.tensorProd N.problem).dualVal (p.1, p.2)
    exact (M.problem.tensorProd_dualVal_eq_add N.problem p.1 p.2).symm)⟩
  hom_inv_id := econcOp_eq_of_fun (by ext p; rfl)
  inv_hom_id := econcOp_eq_of_fun (by ext p; rfl)

private noncomputable def witnessPosSq (x : ℝ) : EReal :=
  if 0 ≤ x then ((x ^ 2 : ℝ) : EReal) else ⊤

private noncomputable def witnessNegSq (y : ℝ) : EReal :=
  if 0 ≤ y then ((-(y ^ 2) : ℝ) : EReal) else ⊥

private lemma witnessPosSq_add_const_ne_bot (c x : ℝ) :
    witnessPosSq x + (c : EReal) ≠ ⊥ := by
  by_cases hx : 0 ≤ x
  · simp [witnessPosSq, hx, ← EReal.coe_add]
  · simp [witnessPosSq, hx]

private lemma witnessPosSq_add_const_isEConvexFn (c : ℝ) :
    @IsEConvexFn ℝ ConvexSpace.ofModule (fun x : ℝ ↦ witnessPosSq x + (c : EReal)) := by
  let _ : ConvexSpace ℝ ℝ := ConvexSpace.ofModule
  let _ : IsModuleConvexSpace ℝ ℝ := IsModuleConvexSpace.of_module
  refine (isEConvexFn_iff_convex_dom (fun x : ℝ ↦ witnessPosSq x + (c : EReal))
    (witnessPosSq_add_const_ne_bot c)).mpr ⟨?_, ?_⟩
  · refine IsConvexSet.of_convexCombPair_mem fun a b ha hb _ u hu v hv ↦ ?_
    have hu0 : 0 ≤ u := by
      by_contra hlt; apply hu; simp [witnessPosSq, hlt]
    have hv0 : 0 ≤ v := by
      by_contra hlt; apply hv; simp [witnessPosSq, hlt]
    rw [convexCombPair_eq_sum]
    simp only [smul_eq_mul]
    have hcomb : 0 ≤ a * u + b * v := add_nonneg (mul_nonneg ha hu0) (mul_nonneg hb hv0)
    simp [witnessPosSq, hcomb]
  · intro x x' hx hx' θ h0 h1
    have hx0 : 0 ≤ x := by
      by_contra hlt; apply hx; simp [witnessPosSq, hlt]
    have hx'0 : 0 ≤ x' := by
      by_contra hlt; apply hx'; simp [witnessPosSq, hlt]
    let z := convexCombPair θ (1 - θ) h0 (sub_nonneg.mpr h1) (add_sub_cancel θ 1) x x'
    have hz_eq : z = θ * x + (1 - θ) * x' := by
      dsimp only [z]
      rw [convexCombPair_eq_sum]
      simp [smul_eq_mul]
    have hz0 : 0 ≤ z := by
      rw [hz_eq]
      exact add_nonneg (mul_nonneg h0 hx0) (mul_nonneg (sub_nonneg.mpr h1) hx'0)
    change witnessPosSq z + (c : EReal) ≤
      ((θ * (witnessPosSq x + (c : EReal)).toReal +
        (1 - θ) * (witnessPosSq x' + (c : EReal)).toReal : ℝ) : EReal)
    simp only [witnessPosSq, hz0, hx0, hx'0, ↓reduceIte, ← EReal.coe_add, EReal.toReal_coe]
    norm_cast
    rw [hz_eq]
    have hsq : 0 ≤ θ * (1 - θ) * (x - x') ^ 2 :=
      mul_nonneg (mul_nonneg h0 (sub_nonneg.mpr h1)) (sq_nonneg _)
    linarith

/-- Non-degenerate witness constructing nontrivial `(-∞, ∞]` and `[-∞, ∞)` objects on carrier
`ℝ` (`x^2` restricted to `[0, ∞)` with `⊤`, `-y^2` restricted to `[0, ∞)` with `⊥`, and real
payoffs `x^2 - y^2` and `x * y`), verifying monoidal products and the functors
`econvNoBotToEMinmaxNoBot`, `econcNoTopOpToEMinmaxNoTop`, `minmaxPrimalSemi`, and
`minmaxDualNoTop`. -/
theorem eminmaxMonoidal_nondegenerate_witness :
    ∃ (X : EConvNoBotObj.{0}) (Y : EConcNoTopObj.{0})
      (Mnb : EMinmaxNoBotObj.{0, 0}) (Mnt : EMinmaxNoTopObj.{0, 0})
      (M₁ M₂ : MinmaxNonemptyPrimalObj.{0, 0}),
      X.toEConvObj.carrier = ℝ ∧
      Y.toEConcObj.carrier = ℝ ∧
      Mnb.toEMinmaxObj.primal = ℝ ∧ Mnb.toEMinmaxObj.dual = ℝ ∧
      Mnt.toEMinmaxObj.primal = ℝ ∧ Mnt.toEMinmaxObj.dual = ℝ ∧
      M₁.toMinmaxObj.primal = ℝ ∧ M₁.toMinmaxObj.dual = ℝ ∧
      M₂.toMinmaxObj.primal = ℝ ∧ M₂.toMinmaxObj.dual = ℝ ∧
      (∃ x₀ x₁ x₂ : X.toEConvObj.carrier,
        X.toEConvObj.fn x₀ = 0 ∧ X.toEConvObj.fn x₁ = 1 ∧ X.toEConvObj.fn x₂ = ⊤ ∧
        (X ⊗ X).toEConvObj.fn (x₀, x₁) = 1 ∧ (X ⊗ X).toEConvObj.fn (x₂, x₀) = ⊤) ∧
      (∃ y₀ y₁ y₂ : Y.toEConcObj.carrier,
        Y.toEConcObj.fn y₀ = 0 ∧ Y.toEConcObj.fn y₁ = (-1 : ℝ) ∧ Y.toEConcObj.fn y₂ = ⊥ ∧
        ((Opposite.op Y ⊗ Opposite.op Y).unop).toEConcObj.fn (y₀, y₁) = (-1 : ℝ) ∧
        ((Opposite.op Y ⊗ Opposite.op Y).unop).toEConcObj.fn (y₂, y₀) = ⊥) ∧
      (∃ (x₀ x₁ x₂ : Mnb.toEMinmaxObj.primal) (y₀ y₁ : Mnb.toEMinmaxObj.dual),
        Mnb.toEMinmaxObj.problem.payoff (x₁, y₀) = 1 ∧
        Mnb.toEMinmaxObj.problem.payoff (x₀, y₁) = (-1 : ℝ) ∧
        Mnb.toEMinmaxObj.problem.payoff (x₂, y₀) = ⊤ ∧
        (Mnb ⊗ Mnb).toEMinmaxObj.problem.payoff ((x₁, x₀), (y₀, y₁)) = 0 ∧
        (Mnb ⊗ Mnb).toEMinmaxObj.problem.payoff ((x₂, x₀), (y₀, y₀)) = ⊤) ∧
      (∃ (x₀ x₁ : Mnt.toEMinmaxObj.primal) (y₀ y₁ y₂ : Mnt.toEMinmaxObj.dual),
        Mnt.toEMinmaxObj.problem.payoff (x₁, y₀) = 1 ∧
        Mnt.toEMinmaxObj.problem.payoff (x₀, y₁) = (-1 : ℝ) ∧
        Mnt.toEMinmaxObj.problem.payoff (x₀, y₂) = ⊥ ∧
        (Mnt ⊗ Mnt).toEMinmaxObj.problem.payoff ((x₁, x₀), (y₀, y₁)) = 0 ∧
        (Mnt ⊗ Mnt).toEMinmaxObj.problem.payoff ((x₀, x₀), (y₂, y₀)) = ⊥) ∧
      Nonempty (econvNoBotToEMinmaxNoBot.{0, 0}.obj X ⊗
        econvNoBotToEMinmaxNoBot.{0, 0}.obj X ≅
        econvNoBotToEMinmaxNoBot.{0, 0}.obj (X ⊗ X)) ∧
      Nonempty (econcNoTopOpToEMinmaxNoTop.{0, 0}.obj (Opposite.op Y) ⊗
        econcNoTopOpToEMinmaxNoTop.{0, 0}.obj (Opposite.op Y) ≅
        econcNoTopOpToEMinmaxNoTop.{0, 0}.obj (Opposite.op Y ⊗ Opposite.op Y)) ∧
      (∃ x₀ x₁ x₂ : X.toEConvObj.carrier,
        (econvNoBotToEMinmaxNoBot.{0, 0}.obj (X ⊗ X)).toEMinmaxObj.problem.payoff
          ((x₀, x₁), ()) = 1 ∧
        (econvNoBotToEMinmaxNoBot.{0, 0}.obj (X ⊗ X)).toEMinmaxObj.problem.payoff
          ((x₂, x₀), ()) = ⊤) ∧
      (∃ y₀ y₁ y₂ : Y.toEConcObj.carrier,
        (econcNoTopOpToEMinmaxNoTop.{0, 0}.obj
            (Opposite.op Y ⊗ Opposite.op Y)).toEMinmaxObj.problem.payoff ((), (y₀, y₁)) =
          (-1 : ℝ) ∧
        (econcNoTopOpToEMinmaxNoTop.{0, 0}.obj
            (Opposite.op Y ⊗ Opposite.op Y)).toEMinmaxObj.problem.payoff ((), (y₂, y₀)) = ⊥) ∧
      Nonempty (minmaxPrimalSemi.obj (M₁.toMinmaxObj ⊗ M₂.toMinmaxObj) ≅
        minmaxPrimalSemi.obj M₁.toMinmaxObj ⊗ minmaxPrimalSemi.obj M₂.toMinmaxObj) ∧
      Nonempty (minmaxDualNoTop.obj (M₁ ⊗ M₂) ≅
        minmaxDualNoTop.obj M₁ ⊗ minmaxDualNoTop.obj M₂) ∧
      (∃ (x₁₀ x₁₁ : M₁.toMinmaxObj.primal) (x₂₀ x₂₁ : M₂.toMinmaxObj.primal)
        (y₁₀ y₁₁ : M₁.toMinmaxObj.dual) (y₂₀ y₂₁ : M₂.toMinmaxObj.dual),
        (minmaxPrimalSemi.obj (M₁.toMinmaxObj ⊗ M₂.toMinmaxObj)).toEConvObj.fn (x₁₁, x₂₀) = 1 ∧
        (minmaxPrimalSemi.obj (M₁.toMinmaxObj ⊗ M₂.toMinmaxObj)).toEConvObj.fn (x₁₀, x₂₁) = ⊤ ∧
        (minmaxDualNoTop.obj (M₁ ⊗ M₂)).unop.toEConcObj.fn (y₁₁, y₂₀) = (-1 : ℝ) ∧
        (minmaxDualNoTop.obj (M₁ ⊗ M₂)).unop.toEConcObj.fn (y₁₀, y₂₁) = ⊥) := by
  let instR : ConvexSpace ℝ ℝ := ConvexSpace.ofModule
  let _ : IsModuleConvexSpace ℝ ℝ := IsModuleConvexSpace.of_module
  have hf_conv : @IsEConvexFn ℝ instR witnessPosSq := by
    have heq : (fun x : ℝ ↦ witnessPosSq x + ((0 : ℝ) : EReal)) = witnessPosSq := by
      ext x; simp
    rw [← heq]
    exact witnessPosSq_add_const_isEConvexFn 0
  have hf_nb : ∀ x : ℝ, witnessPosSq x ≠ ⊥ := fun x ↦ by
    by_cases hx : 0 ≤ x <;> simp [witnessPosSq, hx]
  let X : EConvNoBotObj.{0} :=
    { toEConvObj :=
        { carrier := ℝ
          instConvex := instR
          fn := witnessPosSq
          convex_fn := hf_conv }
      ne_bot := hf_nb }
  have hg_nt : ∀ y : ℝ, witnessNegSq y ≠ ⊤ := fun y ↦ by
    by_cases hy : 0 ≤ y <;> simp [witnessNegSq, hy]
  have hg_conc : @IsEConcaveFn ℝ instR witnessNegSq := by
    have heq : witnessNegSq = -witnessPosSq := by
      ext y
      dsimp [Pi.neg_apply, witnessNegSq, witnessPosSq]
      split_ifs <;> simp
    rw [heq]
    exact hf_conv.neg
  let Y : EConcNoTopObj.{0} :=
    { toEConcObj :=
        { carrier := ℝ
          instConvex := instR
          fn := witnessNegSq
          concave_fn := hg_conc }
      ne_top := hg_nt }
  let Mnb : EMinmaxNoBotObj.{0, 0} :=
    { toEMinmaxObj :=
        { primal := ℝ
          dual := ℝ
          instPrimal := instR
          instDual := instR
          problem :=
            { payoff := fun p ↦ witnessPosSq p.1 + ((-(p.2 ^ 2) : ℝ) : EReal)
              convex_left := fun y ↦ witnessPosSq_add_const_isEConvexFn (-(y ^ 2))
              concave_right := fun x ↦ by
                by_cases hx : 0 ≤ x
                · have heq : (fun y : ℝ ↦ witnessPosSq x + ((-(y ^ 2) : ℝ) : EReal)) =
                      -(fun y : ℝ ↦ ((y ^ 2 - x ^ 2 : ℝ) : EReal)) := by
                    ext y
                    simp only [Pi.neg_apply, witnessPosSq, hx, ↓reduceIte, ← EReal.coe_add,
                      ← EReal.coe_neg]
                    congr 1; ring
                  rw [heq]
                  refine IsEConvexFn.neg (IsConvexFn.toEConvexFn fun y₁ y₂ θ h0 h1 ↦ ?_)
                  rw [convexCombPair_eq_sum]
                  simp only [smul_eq_mul]
                  have hsq : 0 ≤ θ * (1 - θ) * (y₁ - y₂) ^ 2 :=
                    mul_nonneg (mul_nonneg h0 (sub_nonneg.mpr h1)) (sq_nonneg _)
                  linarith
                · have heq : (fun y : ℝ ↦ witnessPosSq x + ((-(y ^ 2) : ℝ) : EReal)) =
                      -(fun _ : ℝ ↦ (⊥ : EReal)) := by
                    ext y
                    simp [witnessPosSq, hx]
                  rw [heq]
                  exact (isEConvexFn_const ⊥).neg } }
      ne_bot := fun p ↦ witnessPosSq_add_const_ne_bot (-(p.2 ^ 2)) p.1 }
  let Mnt : EMinmaxNoTopObj.{0, 0} :=
    { toEMinmaxObj :=
        { primal := ℝ
          dual := ℝ
          instPrimal := instR
          instDual := instR
          problem :=
            { payoff := fun p ↦ ((p.1 ^ 2 : ℝ) : EReal) + witnessNegSq p.2
              convex_left := fun y ↦ by
                by_cases hy : 0 ≤ y
                · have heq : (fun x : ℝ ↦ ((x ^ 2 : ℝ) : EReal) + witnessNegSq y) =
                      fun x : ℝ ↦ ((x ^ 2 - y ^ 2 : ℝ) : EReal) := by
                    ext x
                    simp only [witnessNegSq, hy, ↓reduceIte, ← EReal.coe_add, sub_eq_add_neg]
                  rw [heq]
                  refine IsConvexFn.toEConvexFn fun x₁ x₂ θ h0 h1 ↦ ?_
                  rw [convexCombPair_eq_sum]
                  simp only [smul_eq_mul]
                  have hsq : 0 ≤ θ * (1 - θ) * (x₁ - x₂) ^ 2 :=
                    mul_nonneg (mul_nonneg h0 (sub_nonneg.mpr h1)) (sq_nonneg _)
                  linarith
                · have heq : (fun x : ℝ ↦ ((x ^ 2 : ℝ) : EReal) + witnessNegSq y) =
                      fun _ : ℝ ↦ ⊥ := by
                    ext x
                    simp [witnessNegSq, hy]
                  rw [heq]
                  exact isEConvexFn_const ⊥
              concave_right := fun x ↦ by
                have heq : (fun y : ℝ ↦ ((x ^ 2 : ℝ) : EReal) + witnessNegSq y) =
                    -(fun y : ℝ ↦ witnessPosSq y + ((-(x ^ 2) : ℝ) : EReal)) := by
                  ext y
                  dsimp [Pi.neg_apply, witnessNegSq, witnessPosSq]
                  split_ifs
                  · simp only [← EReal.coe_add, ← EReal.coe_neg]
                    congr 1; ring
                  · simp
                rw [heq]
                exact (witnessPosSq_add_const_isEConvexFn (-(x ^ 2))).neg } }
      ne_top := fun p ↦ ereal_add_ne_top (EReal.coe_ne_top _) (hg_nt p.2) }
  let M₁ : MinmaxNonemptyPrimalObj.{0, 0} :=
    { toMinmaxObj :=
        { primal := ℝ
          dual := ℝ
          instPrimal := instR
          instDual := instR
          problem :=
            { payoff := fun p ↦ p.1 ^ 2 - p.2 ^ 2
              convex_left := fun y x₁ x₂ θ h0 h1 ↦ by
                dsimp only
                rw [convexCombPair_eq_sum]
                simp only [smul_eq_mul]
                have hsq : 0 ≤ θ * (1 - θ) * (x₁ - x₂) ^ 2 :=
                  mul_nonneg (mul_nonneg h0 (sub_nonneg.mpr h1)) (sq_nonneg _)
                linarith
              concave_right := fun x ↦ by
                rw [isConcaveFn_iff]
                intro y₁ y₂ θ h0 h1
                dsimp only
                rw [convexCombPair_eq_sum]
                simp only [smul_eq_mul]
                have hsq : 0 ≤ θ * (1 - θ) * (y₁ - y₂) ^ 2 :=
                  mul_nonneg (mul_nonneg h0 (sub_nonneg.mpr h1)) (sq_nonneg _)
                linarith } }
      nonempty_primal := ⟨0⟩ }
  let M₂ : MinmaxNonemptyPrimalObj.{0, 0} :=
    { toMinmaxObj :=
        { primal := ℝ
          dual := ℝ
          instPrimal := instR
          instDual := instR
          problem :=
            { payoff := fun p ↦ p.1 * p.2
              convex_left := fun y x₁ x₂ θ h0 h1 ↦ by
                dsimp only
                rw [convexCombPair_eq_sum]
                simp only [smul_eq_mul]
                linarith
              concave_right := fun x ↦ by
                rw [isConcaveFn_iff]
                intro y₁ y₂ θ h0 h1
                dsimp only
                rw [convexCombPair_eq_sum]
                simp only [smul_eq_mul]
                linarith } }
      nonempty_primal := ⟨0⟩ }
  refine ⟨X, Y, Mnb, Mnt, M₁, M₂,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_,
    ⟨econvNoBotToEMinmaxNoBotCoreMonoidal.{0, 0}.μIso X X⟩,
    ⟨econcNoTopOpToEMinmaxNoTopCoreMonoidal.{0, 0}.μIso (Opposite.op Y) (Opposite.op Y)⟩,
    ?_, ?_,
    ⟨(minmaxPrimalSemiCoreMonoidal.μIso M₁.toMinmaxObj M₂.toMinmaxObj).symm⟩,
    ⟨(minmaxDualNoTopCoreMonoidal.μIso M₁ M₂).symm⟩, ?_⟩
  · refine ⟨(0 : ℝ), (1 : ℝ), (-1 : ℝ), ?_, ?_, ?_, ?_, ?_⟩
    · simp [X, witnessPosSq]
    · simp [X, witnessPosSq]
    · simp [X, witnessPosSq]
    · change witnessPosSq (0 : ℝ) + witnessPosSq (1 : ℝ) = 1
      simp [witnessPosSq]
    · change witnessPosSq (-1 : ℝ) + witnessPosSq (0 : ℝ) = ⊤
      simp [witnessPosSq]
  · refine ⟨(0 : ℝ), (1 : ℝ), (-1 : ℝ), ?_, ?_, ?_, ?_, ?_⟩
    · simp [Y, witnessNegSq]
    · simp [Y, witnessNegSq]
    · simp [Y, witnessNegSq]
    · change witnessNegSq (0 : ℝ) + witnessNegSq (1 : ℝ) = ((-1 : ℝ) : EReal)
      simp [witnessNegSq]
    · change witnessNegSq (-1 : ℝ) + witnessNegSq (0 : ℝ) = ⊥
      simp [witnessNegSq]
  · refine ⟨(0 : ℝ), (1 : ℝ), (-1 : ℝ), (0 : ℝ), (1 : ℝ), ?_, ?_, ?_, ?_, ?_⟩
    · simp [Mnb, witnessPosSq]
    · simp [Mnb, witnessPosSq]
    · simp [Mnb, witnessPosSq]
    · change (witnessPosSq 1 + ((-(0 ^ 2) : ℝ) : EReal)) +
          (witnessPosSq 0 + ((-(1 ^ 2) : ℝ) : EReal)) = ((0 : ℝ) : EReal)
      simp only [witnessPosSq, ↓reduceIte, le_refl, zero_le_one, ← EReal.coe_add]
      norm_cast
    · change (witnessPosSq (-1) + ((-(0 ^ 2) : ℝ) : EReal)) +
          (witnessPosSq 0 + ((-(0 ^ 2) : ℝ) : EReal)) = ⊤
      simp [witnessPosSq]
  · refine ⟨(0 : ℝ), (1 : ℝ), (0 : ℝ), (1 : ℝ), (-1 : ℝ), ?_, ?_, ?_, ?_, ?_⟩
    · simp [Mnt, witnessNegSq]
    · simp [Mnt, witnessNegSq]
    · simp [Mnt, witnessNegSq]
    · change (((1 : ℝ) ^ 2 : ℝ) : EReal) + witnessNegSq 0 +
          ((((0 : ℝ) ^ 2 : ℝ) : EReal) + witnessNegSq 1) = ((0 : ℝ) : EReal)
      simp only [witnessNegSq, ↓reduceIte, le_refl, zero_le_one, ← EReal.coe_add]
      norm_cast
    · change (((0 : ℝ) ^ 2 : ℝ) : EReal) + witnessNegSq (-1) +
          ((((0 : ℝ) ^ 2 : ℝ) : EReal) + witnessNegSq 0) = ⊥
      simp [witnessNegSq]
  · refine ⟨(0 : ℝ), (1 : ℝ), (-1 : ℝ), ?_, ?_⟩
    · change witnessPosSq (0 : ℝ) + witnessPosSq (1 : ℝ) = 1
      simp [witnessPosSq]
    · change witnessPosSq (-1 : ℝ) + witnessPosSq (0 : ℝ) = ⊤
      simp [witnessPosSq]
  · refine ⟨(0 : ℝ), (1 : ℝ), (-1 : ℝ), ?_, ?_⟩
    · change witnessNegSq (0 : ℝ) + witnessNegSq (1 : ℝ) = ((-1 : ℝ) : EReal)
      simp [witnessNegSq]
    · change witnessNegSq (-1 : ℝ) + witnessNegSq (0 : ℝ) = ⊥
      simp [witnessNegSq]
  · refine ⟨(0 : ℝ), (1 : ℝ), (0 : ℝ), (1 : ℝ), (0 : ℝ), (1 : ℝ), (0 : ℝ), (1 : ℝ),
      ?_, ?_, ?_, ?_⟩
    · change (M₁.toMinmaxObj.problem.tensorProd M₂.toMinmaxObj.problem).primalVal (1, 0) = 1
      rw [MinmaxProblem.tensorProd_primalVal_eq_add]
      have h1 : M₁.toMinmaxObj.problem.primalVal (1 : ℝ) = 1 := by
        rw [MinmaxProblem.primalVal_def]
        exact le_antisymm (iSup_le fun y ↦ by
          dsimp [M₁]
          exact_mod_cast (by nlinarith [sq_nonneg y] : (1 : ℝ) ^ 2 - y ^ 2 ≤ 1))
          (le_iSup_of_le (0 : ℝ) (by simp [M₁]))
      have h2 : M₂.toMinmaxObj.problem.primalVal (0 : ℝ) = 0 := by
        rw [MinmaxProblem.primalVal_def]
        exact le_antisymm (iSup_le fun y ↦ by simp [M₂]) (le_iSup_of_le (0 : ℝ) (by simp [M₂]))
      rw [h1, h2]; norm_num
    · change (M₁.toMinmaxObj.problem.tensorProd M₂.toMinmaxObj.problem).primalVal (0, 1) = ⊤
      rw [MinmaxProblem.tensorProd_primalVal_eq_add]
      have h1 : M₁.toMinmaxObj.problem.primalVal (0 : ℝ) = 0 := by
        rw [MinmaxProblem.primalVal_def]
        exact le_antisymm (iSup_le fun y ↦ by
          dsimp [M₁]
          exact_mod_cast (by nlinarith [sq_nonneg y] : (0 : ℝ) ^ 2 - y ^ 2 ≤ 0))
          (le_iSup_of_le (0 : ℝ) (by simp [M₁]))
      have h2 : M₂.toMinmaxObj.problem.primalVal (1 : ℝ) = ⊤ := by
        rw [MinmaxProblem.primalVal_def]
        by_contra hne
        obtain ⟨r, hr, _⟩ := EReal.lt_iff_exists_real_btwn.mp (lt_top_iff_ne_top.mpr hne)
        have hle := le_iSup (fun y : ℝ ↦ (M₂.toMinmaxObj.problem.payoff (1, y) : EReal)) (r + 1)
        have hlt := lt_of_le_of_lt hle hr
        have hlt' : M₂.toMinmaxObj.problem.payoff (1, r + 1) < r := EReal.coe_lt_coe_iff.mp hlt
        dsimp [M₂] at hlt'
        linarith
      rw [h1, h2, zero_add]
    · change (M₁.toMinmaxObj.problem.tensorProd M₂.toMinmaxObj.problem).dualVal (1, 0) =
        ((-1 : ℝ) : EReal)
      let _ := M₁.nonempty_primal
      let _ := M₂.nonempty_primal
      rw [MinmaxProblem.tensorProd_dualVal_eq_add]
      have h1 : M₁.toMinmaxObj.problem.dualVal (1 : ℝ) = ((-1 : ℝ) : EReal) := by
        rw [MinmaxProblem.dualVal_def]
        exact le_antisymm (iInf_le_of_le (0 : ℝ) (by simp [M₁]))
          (le_iInf fun x ↦ by
            dsimp [M₁]
            rw [← EReal.coe_one, ← EReal.coe_neg]
            exact_mod_cast (by nlinarith [sq_nonneg x] : (-1 : ℝ) ≤ x ^ 2 - (1 : ℝ) ^ 2))
      have h2 : M₂.toMinmaxObj.problem.dualVal (0 : ℝ) = 0 := by
        rw [MinmaxProblem.dualVal_def]
        exact le_antisymm (iInf_le_of_le (0 : ℝ) (by simp [M₂])) (le_iInf fun x ↦ by simp [M₂])
      rw [h1, h2, add_zero]
    · change (M₁.toMinmaxObj.problem.tensorProd M₂.toMinmaxObj.problem).dualVal (0, 1) = ⊥
      let _ := M₁.nonempty_primal
      let _ := M₂.nonempty_primal
      rw [MinmaxProblem.tensorProd_dualVal_eq_add]
      have h1 : M₁.toMinmaxObj.problem.dualVal (0 : ℝ) = 0 := by
        rw [MinmaxProblem.dualVal_def]
        exact le_antisymm (iInf_le_of_le (0 : ℝ) (by simp [M₁]))
          (le_iInf fun x ↦ by
            dsimp [M₁]
            exact_mod_cast (by nlinarith [sq_nonneg x] : (0 : ℝ) ≤ x ^ 2 - (0 : ℝ) ^ 2))
      have h2 : M₂.toMinmaxObj.problem.dualVal (1 : ℝ) = ⊥ := by
        rw [MinmaxProblem.dualVal_def]
        by_contra hne
        obtain ⟨r, _, hr⟩ := EReal.lt_iff_exists_real_btwn.mp (bot_lt_iff_ne_bot.mpr hne)
        have hle := iInf_le (fun x : ℝ ↦ (M₂.toMinmaxObj.problem.payoff (x, 1) : EReal)) (r - 1)
        have hlt := lt_of_lt_of_le hr hle
        have hlt' : r < M₂.toMinmaxObj.problem.payoff (r - 1, 1) := EReal.coe_lt_coe_iff.mp hlt
        dsimp [M₂] at hlt'
        linarith
      rw [h1, h2, zero_add]

end ExtendedMonoidalStructure

end Papers.arxiv_2603_09429
