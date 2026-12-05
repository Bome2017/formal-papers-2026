module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satoru Iwata, Haruto Konno, "A Unified
   Approach to Minimizing Symmetric Submodular Functions", arXiv:2605.01473,
   https://arxiv.org/abs/2605.01473. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Option
public import Papers.arxiv_2605_01473.Defs

import Mathlib.Tactic.Linarith

/-!
# One-Step Contraction of Contractible Pairs

This module formalizes the one-step contraction construction from Section 3 of
Satoru Iwata and Haruto Konno, *A Unified Approach to Minimizing Symmetric Submodular Functions*
(`arXiv:2605.01473`):

- `ContractedVertex`: the contracted ground set `V' = (V \ {u, v}) ∪ {w}`.
- `contractFun`: the contracted set function `f' : 2^{V'} → ℝ` defined by `f'(X) = f(X)` for
  `w ∉ X` and `f'(X) = f(V' \ X)` for `w ∈ X`.
- `isSymmSubmodular_contractFun`: contracting a pair preserves symmetric submodularity.
- `isNontrivialMinimizer_of_contractFun`: given a contractible pair `(u, v)` and a nontrivial
  minimizer `Y` of `f'`, taking the minimum among `Y` (complemented if `w ∈ Y`), `{u}`, and `{v}`
  yields a nontrivial minimizer of `f`.
-/

public section

open Finset
open Cslib.WeightedCut (IsNonTrivialCut)

namespace Papers.arxiv_2605_01473

section OneStepContraction

variable {V : Type*}

/-- Contracted ground set `V' = (V \ {u, v}) ∪ {w}`, where `none` represents the new element `w`
and `some ⟨x, hx⟩` represents `x ∈ V \ {u, v}` (`main.tex`, Section 3). -/
abbrev ContractedVertex (u v : V) := Option {x : V // x ≠ u ∧ x ≠ v}

variable [Fintype V] [DecidableEq V]

/-- View a subset of `V'` as the subset of uncontracted elements in `V \ {u, v}`. -/
def embedNonContracted {u v : V} (S : Finset (ContractedVertex u v)) : Finset V :=
  Finset.univ.filter (fun x : V ↦ ∃ hx : x ≠ u ∧ x ≠ v, some ⟨x, hx⟩ ∈ S)

/-- Membership in `embedNonContracted S`. -/
theorem mem_embedNonContracted_iff {u v : V} {S : Finset (ContractedVertex u v)} {x : V} :
    x ∈ embedNonContracted S ↔ ∃ hx : x ≠ u ∧ x ≠ v, some ⟨x, hx⟩ ∈ S := by
  simp only [embedNonContracted, mem_filter, mem_univ, true_and]

/-- Pullback of a subset `X ⊆ V'` to `V` along the contraction map sending `u, v ↦ w`. -/
def expandContracted (u v : V) (X : Finset (ContractedVertex u v)) : Finset V :=
  if none ∈ X then insert u (insert v (embedNonContracted X)) else embedNonContracted X

/-- Contracted set function `f' : 2^{V'} → ℝ` defined verbatim as in `main.tex`, Section 3:
`f'(X) = f(X)` if `w ∉ X`, and `f'(X) = f(V' \ X)` if `w ∈ X`. -/
def contractFun (f : Finset V → ℝ) (u v : V) (X : Finset (ContractedVertex u v)) : ℝ :=
  if none ∈ X then f (embedNonContracted Xᶜ) else f (embedNonContracted X)

/-- Formula for `contractFun` when `w ∉ X`. -/
theorem contractFun_of_notMem (f : Finset V → ℝ) {u v : V}
    {X : Finset (ContractedVertex u v)} (h : none ∉ X) :
    contractFun f u v X = f (embedNonContracted X) := by
  simp only [contractFun, h, ↓reduceIte]

/-- Formula for `contractFun` when `w ∈ X`. -/
theorem contractFun_of_mem (f : Finset V → ℝ) {u v : V}
    {X : Finset (ContractedVertex u v)} (h : none ∈ X) :
    contractFun f u v X = f (embedNonContracted Xᶜ) := by
  simp only [contractFun, h, ↓reduceIte]

private theorem mem_expandContracted_iff {u v : V} {X : Finset (ContractedVertex u v)} {x : V} :
    x ∈ expandContracted u v X ↔
      if hx : x ≠ u ∧ x ≠ v then some ⟨x, hx⟩ ∈ X else none ∈ X := by
  simp only [expandContracted]
  split_ifs with hnone hx hx
  · simp only [mem_insert, mem_embedNonContracted_iff]
    constructor
    · rintro (rfl | rfl | ⟨_, hmem⟩)
      · exact absurd rfl hx.1
      · exact absurd rfl hx.2
      · exact hmem
    · intro hmem
      exact Or.inr (Or.inr ⟨hx, hmem⟩)
  · simp only [mem_insert, mem_embedNonContracted_iff, hnone, iff_true]
    push Not at hx
    by_cases hxu : x = u
    · exact Or.inl hxu
    · exact Or.inr (Or.inl (hx hxu))
  · simp only [mem_embedNonContracted_iff]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hx, h⟩⟩
  · simp only [mem_embedNonContracted_iff, hnone, iff_false, not_exists]
    intro hx'
    exact absurd hx' hx

private theorem expandContracted_union (u v : V) (A B : Finset (ContractedVertex u v)) :
    expandContracted u v (A ∪ B) = expandContracted u v A ∪ expandContracted u v B := by
  ext x
  simp only [mem_expandContracted_iff, mem_union]
  split_ifs <;> simp

private theorem expandContracted_inter (u v : V) (A B : Finset (ContractedVertex u v)) :
    expandContracted u v (A ∩ B) = expandContracted u v A ∩ expandContracted u v B := by
  ext x
  simp only [mem_expandContracted_iff, mem_inter]
  split_ifs <;> simp

private theorem expandContracted_compl (u v : V) (X : Finset (ContractedVertex u v)) :
    expandContracted u v Xᶜ = (expandContracted u v X)ᶜ := by
  ext x
  simp only [mem_expandContracted_iff, mem_compl]
  split_ifs <;> simp

/-- For symmetric `f`, `contractFun f u v` coincides with `f ∘ expandContracted u v`. -/
theorem contractFun_eq_expandContracted {f : Finset V → ℝ} (hf : TauCeti.IsSymmSubmodular f)
    (u v : V) (X : Finset (ContractedVertex u v)) :
    contractFun f u v X = f (expandContracted u v X) := by
  by_cases h : none ∈ X
  · rw [contractFun_of_mem f h, ← hf.symm (expandContracted u v X), ← expandContracted_compl]
    have hnc : none ∉ Xᶜ := by simp [h]
    simp only [expandContracted, hnc, ↓reduceIte]
  · rw [contractFun_of_notMem f h]
    simp only [expandContracted, h, ↓reduceIte]

/-- Contracting a pair `(u, v)` preserves symmetric submodularity (`main.tex`, Section 3). -/
theorem isSymmSubmodular_contractFun {f : Finset V → ℝ} (hf : TauCeti.IsSymmSubmodular f)
    (u v : V) : TauCeti.IsSymmSubmodular (contractFun f u v) := by
  refine ⟨fun X ↦ ?_, ?_⟩
  · rw [contractFun_eq_expandContracted hf, contractFun_eq_expandContracted hf,
      expandContracted_compl, hf.symm]
  · rw [TauCeti.isSubmodular_def]
    intro A B
    simp only [contractFun_eq_expandContracted hf,
      expandContracted_union, expandContracted_inter]
    exact hf.submodular.apply (expandContracted u v A) (expandContracted u v B)

/-- Correctness of one contraction step of Algorithm 1 (`main.tex`, Section 3):
given a contractible pair `(u, v)` of a symmetric submodular function `f` on `|V| ≥ 3` and a
nontrivial minimizer `Y` of `contractFun f u v`, lifting `Y` (complementing if `w ∈ Y`) and
taking the best of `{Y, {u}, {v}}` yields a nontrivial minimizer of `f`. -/
theorem isNontrivialMinimizer_of_contractFun {f : Finset V → ℝ} (hV : 3 ≤ Fintype.card V)
    (hf : TauCeti.IsSymmSubmodular f) {u v : V} (huv : IsContractiblePair f u v)
    {Y : Finset (ContractedVertex u v)} (hY : IsNontrivialMinimizer (contractFun f u v) Y) :
    let Y₁ := if none ∈ Y then embedNonContracted Yᶜ else embedNonContracted Y
    let Y₂ := if f {u} < f Y₁ then {u} else Y₁
    let Y₃ := if f {v} < f Y₂ then {v} else Y₂
    IsNontrivialMinimizer f Y₃ := by
  intro Y₁ Y₂ Y₃
  obtain ⟨hY_nt, hY_min⟩ := isNontrivialMinimizer_iff.mp hY
  obtain ⟨huv_ne, huv_le⟩ := isContractiblePair_iff.mp huv
  have hY₁_val : f Y₁ = contractFun f u v Y := by
    simp only [Y₁, contractFun]
    split_ifs <;> rfl
  have hY₁_nt : IsNonTrivialCut Y₁ := by
    refine ⟨?_, ?_⟩
    · by_cases hnone : none ∈ Y
      · have hne : Yᶜ.Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro hempty
          have : Y = Finset.univ := by rw [← compl_compl Y, hempty, compl_empty]
          exact hY_nt.2 this
        obtain ⟨p, hp⟩ := hne
        cases p with
        | none => exact absurd (mem_compl.mp hp) (not_not.mpr hnone)
        | some x =>
          refine ⟨x.val, ?_⟩
          simp only [Y₁, hnone, ↓reduceIte, mem_embedNonContracted_iff]
          exact ⟨x.property, hp⟩
      · obtain ⟨p, hp⟩ := hY_nt.1
        cases p with
        | none => exact absurd hp hnone
        | some x =>
          refine ⟨x.val, ?_⟩
          simp only [Y₁, hnone, ↓reduceIte, mem_embedNonContracted_iff]
          exact ⟨x.property, hp⟩
    · intro huniv
      have hu : u ∈ Y₁ := huniv ▸ mem_univ u
      simp only [Y₁] at hu
      split_ifs at hu <;>
        · obtain ⟨⟨hneq, _⟩, _⟩ := mem_embedNonContracted_iff.mp hu
          exact hneq rfl
  have hu_nt : IsNonTrivialCut ({u} : Finset V) :=
    Cslib.WeightedCut.isNonTrivialCut_singleton (by omega) u
  have hv_nt : IsNonTrivialCut ({v} : Finset V) :=
    Cslib.WeightedCut.isNonTrivialCut_singleton (by omega) v
  have hY₂_nt : IsNonTrivialCut Y₂ := by
    simp only [Y₂]; split_ifs <;> assumption
  have hY₃_nt : IsNonTrivialCut Y₃ := by
    simp only [Y₃]; split_ifs <;> assumption
  have hY₃_le_Y₁ : f Y₃ ≤ contractFun f u v Y := by
    rw [← hY₁_val]
    simp only [Y₃, Y₂]
    split_ifs <;> linarith
  have hY₃_le_u : f Y₃ ≤ f {u} := by
    simp only [Y₃, Y₂]
    split_ifs <;> linarith
  have hY₃_le_v : f Y₃ ≤ f {v} := by
    simp only [Y₃, Y₂]
    split_ifs <;> linarith
  have hdisj_le : ∀ W : Finset V, IsNonTrivialCut W → u ∉ W → v ∉ W → f Y₃ ≤ f W := by
    intro W hW huW hvW
    classical
    let Z : Finset (ContractedVertex u v) := Finset.univ.filter fun p ↦
      match p with
      | none => False
      | some x => x.val ∈ W
    have hnoneZ : none ∉ Z := by simp [Z]
    have hembZ : embedNonContracted Z = W := by
      ext x
      simp only [mem_embedNonContracted_iff, Z, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨_, hxW⟩; exact hxW
      · intro hxW
        exact ⟨⟨fun h ↦ huW (h ▸ hxW), fun h ↦ hvW (h ▸ hxW)⟩, hxW⟩
    have hZ_nt : IsNonTrivialCut Z := by
      refine ⟨?_, fun huniv ↦ hnoneZ (huniv ▸ mem_univ none)⟩
      obtain ⟨x, hxW⟩ := hW.1
      have hxu : x ≠ u := fun h ↦ huW (h ▸ hxW)
      have hxv : x ≠ v := fun h ↦ hvW (h ▸ hxW)
      refine ⟨some ⟨x, hxu, hxv⟩, ?_⟩
      simp [Z, hxW]
    have hvalZ : contractFun f u v Z = f W := by
      rw [contractFun_of_notMem f hnoneZ, hembZ]
    exact hY₃_le_Y₁.trans ((hY_min Z hZ_nt).trans_eq hvalZ)
  rw [isNontrivialMinimizer_iff]
  refine ⟨hY₃_nt, fun X hX ↦ ?_⟩
  by_cases hsep : (X ∩ {u, v}).card = 1
  · have hXsub : X ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr hX.2
    have hcle := huv_le X hXsub hsep
    obtain ⟨z, -, hzEq⟩ := Finset.exists_mem_eq_inf' ⟨u, mem_univ u⟩ (fun x ↦ f {x})
    rw [hzEq] at hcle
    by_cases hzu : z = u
    · exact hY₃_le_u.trans (hzu ▸ hcle)
    · by_cases hzv : z = v
      · exact hY₃_le_v.trans (hzv ▸ hcle)
      · have hz_nt : IsNonTrivialCut ({z} : Finset V) :=
          Cslib.WeightedCut.isNonTrivialCut_singleton (by omega) z
        have h1 : u ∉ ({z} : Finset V) := by simp [Ne.symm hzu]
        have h2 : v ∉ ({z} : Finset V) := by simp [Ne.symm hzv]
        exact (hdisj_le {z} hz_nt h1 h2).trans hcle
  · have hsame : (u ∈ X ∧ v ∈ X) ∨ (u ∉ X ∧ v ∉ X) := by
      rw [card_inter_pair_eq_one_iff huv_ne] at hsep
      tauto
    rcases hsame with ⟨huX, hvX⟩ | ⟨huX, hvX⟩
    · have hXc_nt : IsNonTrivialCut Xᶜ := by
        refine ⟨?_, ?_⟩
        · rw [Finset.nonempty_iff_ne_empty]
          intro h
          exact hX.2 (by rw [← compl_compl X, h, compl_empty])
        · intro h
          have : X = ∅ := by rw [← compl_compl X, h, compl_univ]
          exact hX.1.ne_empty this
      have huXc : u ∉ Xᶜ := by simp [huX]
      have hvXc : v ∉ Xᶜ := by simp [hvX]
      exact (hdisj_le Xᶜ hXc_nt huXc hvXc).trans_eq (hf.symm X)
    · exact hdisj_le X hX huX hvX

end OneStepContraction

end Papers.arxiv_2605_01473
