/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamás Terpai, "A note on numerical symmetry
   of the product-zero variety", arXiv:2607.09386 (v1), https://arxiv.org/abs/2607.09386.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_09386.Commutation
public import Papers.arxiv_2607_09386.ComponentCounting

import Mathlib.Tactic.FinCases

/-!
# Symmetry Theorems, Erratum Counterexample, and Non-Vacuity Witnesses (`arXiv:2607.09386`)

This module combines the combinatorial permutation invariance (`genPoly_perm_sim`,
`\label{lemma:symm}`) and the Zariski component/codimension bridge (`ComponentCounting`) to prove
the main symmetry results of Tamás Terpai's *A note on numerical symmetry of the product-zero
variety* (`symm.tex`, `arXiv:2607.09386v1`, Section 2):

1. **Symmetry of codimension and top-dimensional component count
   (`productZero_codim_and_topCount_perm`)**: for any permutation `σ : Equiv.Perm (Fin (n + 1))`
   relating the vertex dimensions of `V₁` and `V₂`, the product-zero varieties
   `productZeroVariety V₁` and `productZeroVariety V₂` have the same codimension
   `productZeroCodim` in their ambient quiver representation spaces and the same number of
   top-dimensional irreducible components `Nat.card (TopIrreducibleComponents ...)`.
2. **Symmetry of dimension when ambient representation dimension matches**:
   - `productZero_dim_and_topCount_perm_of_ambientDim_eq`: when `ambientDim d₁ = ambientDim d₂`,
     `topologicalKrullDim ↥(productZeroVariety V₁) = topologicalKrullDim ↥(productZeroVariety V₂)`
     as well;
   - `productZero_dim_and_topCount_rev`: in particular, dimension and top-component count are
     preserved under order reversal `d₂ j = d₁ j.rev`.
3. **Compiled-source erratum counterexample (`erratum_211_vs_121` and
   `not_productZero_topologicalKrullDim_perm_invariant`)**: for `n = 2`, `d₁ = ![2, 1, 1]`, and
   `d₂ = ![1, 2, 1]` (related by `Equiv.swap 0 1`), both varieties have codimension `1` and `1`
   top-dimensional component, yet `ambientDim d₁ = 3 ≠ 4 = ambientDim d₂`, so
   `topologicalKrullDim ↥(productZeroVariety V₁) = 2` whereas
   `topologicalKrullDim ↥(productZeroVariety V₂) = 3`.
4. **Non-vacuity witness (`witness_3221_rev`)**: on `n = 3`, `d = ![3, 2, 2, 1]` and its reversal
   `![1, 2, 2, 3]`, both product-zero varieties have ambient dimension `12`, codimension `2`,
   topological Krull dimension `10`, and `2` distinct top-dimensional irreducible components.

## Source correspondence

- `\label{lemma:symm}` (`symm.tex` lines 73–75): `genPoly_perm_sim` (`Commutation`).
- Theorem 1 (`symm.tex` lines 77–79) and Introduction (`symm.tex` line 38):
  `productZero_codim_and_topCount_perm` (unconditional permutation symmetry of codimension and
  top-component count), `productZero_dim_and_topCount_perm_of_ambientDim_eq`, and
  `productZero_dim_and_topCount_rev` (full dimension symmetry under ambient-dimension-preserving
  permutations / reversal).

-/

public section

namespace Papers.arxiv_2607_09386

open scoped BigOperators
open AlgebraicGeometry

/-! ### Main symmetry theorems (`symm.tex` lines 77–79) -/

section MainSymmetry

private lemma coeff_zero_leading_eq_of_perm {n : ℕ} (d : Fin (n + 1) → ℕ)
    (σ : Equiv.Perm (Fin (n + 1))) :
    ((genPoly d).coeff 0).natTrailingDegree = ((genPoly (d ∘ σ)).coeff 0).natTrailingDegree ∧
      ((genPoly d).coeff 0).trailingCoeff = ((genPoly (d ∘ σ)).coeff 0).trailingCoeff := by
  have hsim := (leadingSim_def _ _).1 (genPoly_perm_sim d σ) 0
  rcases hsim with ⟨h1, h2⟩ | ⟨_, _, hdeg, hcoeff⟩
  · simp [h1, h2]
  · exact ⟨hdeg, hcoeff⟩

/-- **Permutation symmetry of codimension and top-dimensional component count** (repaired form of
Theorem 1, `symm.tex` lines 77–79): for any permutation `σ : Equiv.Perm (Fin (n + 1))` relating
the vertex dimensions of `V₁` and `V₂`, the product-zero varieties `Σ_{\vec{d_1}}` and
`Σ_{\vec{d_2}}` have equal codimension in their ambient quiver representation spaces and equal
numbers of top-dimensional irreducible components. -/
theorem productZero_codim_and_topCount_perm {n : ℕ}
    (V₁ V₂ : Fin (n + 1) → Type*)
    [∀ j, AddCommGroup (V₁ j)] [∀ j, Module ℂ (V₁ j)] [∀ j, FiniteDimensional ℂ (V₁ j)]
    [∀ j, AddCommGroup (V₂ j)] [∀ j, Module ℂ (V₂ j)] [∀ j, FiniteDimensional ℂ (V₂ j)]
    (σ : Equiv.Perm (Fin (n + 1)))
    (hperm : ∀ j, Module.finrank ℂ (V₂ j) = Module.finrank ℂ (V₁ (σ j))) :
    productZeroCodim V₁ = productZeroCodim V₂ ∧
      @Nat.card (@TopIrreducibleComponents ↥(productZeroVariety V₁)
          (@instTopologicalSpaceSubtype _ _ (Module.zariskiTopology ℂ (QuiverRep V₁)))) =
        @Nat.card (@TopIrreducibleComponents ↥(productZeroVariety V₂)
          (@instTopologicalSpaceSubtype _ _ (Module.zariskiTopology ℂ (QuiverRep V₂)))) := by
  let d₁ : Fin (n + 1) → ℕ := fun j ↦ Module.finrank ℂ (V₁ j)
  let d₂ : Fin (n + 1) → ℕ := fun j ↦ Module.finrank ℂ (V₂ j)
  have hd₂ : d₂ = d₁ ∘ σ := funext hperm
  obtain ⟨hdeg, hcoeff⟩ := coeff_zero_leading_eq_of_perm d₁ σ
  constructor
  · rw [productZeroCodim_eq_natTrailingDegree_coeff_zero_genPoly V₁,
      productZeroCodim_eq_natTrailingDegree_coeff_zero_genPoly V₂]
    change ((genPoly d₁).coeff 0).natTrailingDegree = ((genPoly d₂).coeff 0).natTrailingDegree
    rw [hd₂]
    exact hdeg
  · refine Int.natCast_inj.1 ?_
    rw [card_topIrreducibleComponents_eq_trailingCoeff_coeff_zero_genPoly V₁,
      card_topIrreducibleComponents_eq_trailingCoeff_coeff_zero_genPoly V₂]
    change ((genPoly d₁).coeff 0).trailingCoeff = ((genPoly d₂).coeff 0).trailingCoeff
    rw [hd₂]
    exact hcoeff

/-- **Dimension and top-component symmetry under ambient-dimension-preserving permutations**: if
`σ : Equiv.Perm (Fin (n + 1))` permutes the vertex dimensions of `V₁` to `V₂` and preserves the
ambient representation dimension `ambientDim`, then `Σ_{\vec{d_1}}` and `Σ_{\vec{d_2}}` have
the same topological Krull dimension and the same number of top-dimensional irreducible
components. -/
theorem productZero_dim_and_topCount_perm_of_ambientDim_eq {n : ℕ}
    (V₁ V₂ : Fin (n + 1) → Type*)
    [∀ j, AddCommGroup (V₁ j)] [∀ j, Module ℂ (V₁ j)] [∀ j, FiniteDimensional ℂ (V₁ j)]
    [∀ j, AddCommGroup (V₂ j)] [∀ j, Module ℂ (V₂ j)] [∀ j, FiniteDimensional ℂ (V₂ j)]
    (σ : Equiv.Perm (Fin (n + 1)))
    (hperm : ∀ j, Module.finrank ℂ (V₂ j) = Module.finrank ℂ (V₁ (σ j)))
    (hamb : ambientDim (fun j ↦ Module.finrank ℂ (V₁ j)) =
      ambientDim (fun j ↦ Module.finrank ℂ (V₂ j))) :
    @topologicalKrullDim ↥(productZeroVariety V₁)
        (@instTopologicalSpaceSubtype _ _ (Module.zariskiTopology ℂ (QuiverRep V₁))) =
      @topologicalKrullDim ↥(productZeroVariety V₂)
        (@instTopologicalSpaceSubtype _ _ (Module.zariskiTopology ℂ (QuiverRep V₂))) ∧
      @Nat.card (@TopIrreducibleComponents ↥(productZeroVariety V₁)
          (@instTopologicalSpaceSubtype _ _ (Module.zariskiTopology ℂ (QuiverRep V₁)))) =
        @Nat.card (@TopIrreducibleComponents ↥(productZeroVariety V₂)
          (@instTopologicalSpaceSubtype _ _ (Module.zariskiTopology ℂ (QuiverRep V₂)))) := by
  let d₁ : Fin (n + 1) → ℕ := fun j ↦ Module.finrank ℂ (V₁ j)
  let d₂ : Fin (n + 1) → ℕ := fun j ↦ Module.finrank ℂ (V₂ j)
  have hd₂ : d₂ = d₁ ∘ σ := funext hperm
  obtain ⟨hdeg, _⟩ := coeff_zero_leading_eq_of_perm d₁ σ
  refine ⟨?_, (productZero_codim_and_topCount_perm V₁ V₂ σ hperm).2⟩
  by_cases hne₁ : 1 ≤ n ∨ Module.finrank ℂ (V₁ 0) = 0
  · have hne₂ : 1 ≤ n ∨ Module.finrank ℂ (V₂ 0) = 0 := by
      by_cases hn : 1 ≤ n
      · exact Or.inl hn
      · have h0 : Module.finrank ℂ (V₁ 0) = 0 := hne₁.resolve_left hn
        have hn0 : n = 0 := by omega
        right
        rw [hperm 0]
        have hσ0 : σ 0 = 0 := Fin.ext (by omega)
        rw [hσ0]
        exact h0
    have hd₁_eq : (fun j ↦ Module.finrank ℂ (V₁ j)) = d₁ := rfl
    have hd₂_eq : (fun j ↦ Module.finrank ℂ (V₂ j)) = d₁ ∘ σ := hd₂
    rw [topologicalKrullDim_productZeroVariety_eq_of_nonempty V₁ hne₁,
      topologicalKrullDim_productZeroVariety_eq_of_nonempty V₂ hne₂,
      hamb, hd₁_eq, hd₂_eq, hdeg]
  · have hne₂ : ¬ (1 ≤ n ∨ Module.finrank ℂ (V₂ 0) = 0) := by
      intro h
      rcases h with hn | h0
      · exact hne₁ (Or.inl hn)
      · have hn0 : n = 0 := by omega
        have hσ0 : σ 0 = 0 := Fin.ext (by omega)
        rw [hperm 0, hσ0] at h0
        exact hne₁ (Or.inr h0)
    rw [topologicalKrullDim_productZeroVariety_eq_bot V₁ hne₁,
      topologicalKrullDim_productZeroVariety_eq_bot V₂ hne₂]

/-- **Reversal symmetry of dimension and top-dimensional component count**: reversing the vertex
dimensions (`finrank ℂ (V₂ j) = finrank ℂ (V₁ j.rev)`) preserves both `topologicalKrullDim` and
`Nat.card (TopIrreducibleComponents ...)` of the product-zero variety. -/
theorem productZero_dim_and_topCount_rev {n : ℕ}
    (V₁ V₂ : Fin (n + 1) → Type*)
    [∀ j, AddCommGroup (V₁ j)] [∀ j, Module ℂ (V₁ j)] [∀ j, FiniteDimensional ℂ (V₁ j)]
    [∀ j, AddCommGroup (V₂ j)] [∀ j, Module ℂ (V₂ j)] [∀ j, FiniteDimensional ℂ (V₂ j)]
    (hrev : ∀ j, Module.finrank ℂ (V₂ j) = Module.finrank ℂ (V₁ j.rev)) :
    @topologicalKrullDim ↥(productZeroVariety V₁)
        (@instTopologicalSpaceSubtype _ _ (Module.zariskiTopology ℂ (QuiverRep V₁))) =
      @topologicalKrullDim ↥(productZeroVariety V₂)
        (@instTopologicalSpaceSubtype _ _ (Module.zariskiTopology ℂ (QuiverRep V₂))) ∧
      @Nat.card (@TopIrreducibleComponents ↥(productZeroVariety V₁)
          (@instTopologicalSpaceSubtype _ _ (Module.zariskiTopology ℂ (QuiverRep V₁)))) =
        @Nat.card (@TopIrreducibleComponents ↥(productZeroVariety V₂)
          (@instTopologicalSpaceSubtype _ _ (Module.zariskiTopology ℂ (QuiverRep V₂)))) := by
  let revPerm : Equiv.Perm (Fin (n + 1)) := ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩
  have hamb : ambientDim (fun j ↦ Module.finrank ℂ (V₁ j)) =
      ambientDim (fun j ↦ Module.finrank ℂ (V₂ j)) := by
    have hd₂ : (fun j ↦ Module.finrank ℂ (V₂ j)) =
        (fun j ↦ Module.finrank ℂ (V₁ j)) ∘ Fin.rev := funext hrev
    rw [hd₂, ambientDim_rev]
  exact productZero_dim_and_topCount_perm_of_ambientDim_eq V₁ V₂ revPerm hrev hamb

end MainSymmetry

/-! ### Compiled-source erratum counterexample (`symm.tex` lines 38, 77–79) -/

section ErratumCounterexample

private lemma zeroRankSeq_211_exact :
    ∃ r₀ : TopZeroRankSeq ![2, 1, 1],
      r₀.1.1.1 = ![2, 1, 0] ∧
      codimDelta ![2, 1, 1] r₀.1.1.1 = 1 ∧
      ∀ s : ZeroRankSeq ![2, 1, 1], codimDelta ![2, 1, 1] s.1.1 = 1 → s = r₀.1 := by
  let rVec : Fin 3 → ℕ := ![2, 1, 0]
  have hrVec_adm : IsAdmissibleRankSeq ![2, 1, 1] rVec := by
    refine ⟨rfl, fun a b hab ↦ ?_, fun j ↦ ?_⟩
    · fin_cases a <;> fin_cases b <;> simp_all [rVec]
    · fin_cases j <;> simp [rVec]
  let z₀ : ZeroRankSeq ![2, 1, 1] := ⟨⟨rVec, hrVec_adm⟩, rfl⟩
  have hz₀_codim : codimDelta ![2, 1, 1] z₀.1.1 = 1 := by
    rw [codimDelta_def, Fin.sum_univ_two]
    rfl
  have hs_props (s : ZeroRankSeq ![2, 1, 1]) :
      1 ≤ codimDelta ![2, 1, 1] s.1.1 ∧
        (codimDelta ![2, 1, 1] s.1.1 = 1 → s = z₀) := by
    have hs0 : s.1.1 0 = 2 := s.1.2.1
    have hs2 : s.1.1 2 = 0 := s.2
    have hs1_le : s.1.1 1 ≤ 1 := s.1.2.2.2 1
    have hcod : codimDelta ![2, 1, 1] s.1.1 =
        (2 - s.1.1 1) * (1 - s.1.1 1) + s.1.1 1 := by
      rw [codimDelta_def, Fin.sum_univ_two]
      change (s.1.1 0 - s.1.1 1) * ((![2, 1, 1] : Fin 3 → ℕ) 1 - s.1.1 1) +
          (s.1.1 1 - s.1.1 2) * ((![2, 1, 1] : Fin 3 → ℕ) 2 - s.1.1 2) = _
      rw [hs0, hs2]
      simp [mul_one]
    have hcases : s.1.1 1 = 0 ∨ s.1.1 1 = 1 := by omega
    rcases hcases with hs1 | hs1
    · rw [hcod, hs1]
      exact ⟨by decide, fun h1 ↦ by simp at h1⟩
    · rw [hcod, hs1]
      refine ⟨by decide, fun _ ↦ Subtype.ext (Subtype.ext (funext fun j ↦ ?_))⟩
      fin_cases j
      · exact hs0
      · exact hs1
      · exact hs2
  refine ⟨⟨z₀, fun s ↦ hz₀_codim.symm ▸ (hs_props s).1⟩, rfl, hz₀_codim,
    fun s h1 ↦ (hs_props s).2 h1⟩

/-- Concrete erratum counterexample (`symm.tex` lines 38, 77–79, `arXiv:2607.09386v1`):
for `V₁ j = Fin (![2, 1, 1] j) → ℂ` and `V₂ j = Fin (![1, 2, 1] j) → ℂ` (permuted by
`Equiv.swap 0 1`), both varieties have codimension `1` and `1` top-dimensional component, yet
`dim Σ_{\vec{d_1}} = 2 ≠ 3 = dim Σ_{\vec{d_2}}`. -/
theorem erratum_211_vs_121 :
    let V₁ : Fin 3 → Type := fun j ↦ Fin (![2, 1, 1] j) → ℂ
    let V₂ : Fin 3 → Type := fun j ↦ Fin (![1, 2, 1] j) → ℂ
    (∀ j, Module.finrank ℂ (V₂ j) = Module.finrank ℂ (V₁ (Equiv.swap 0 1 j))) ∧
      productZeroCodim V₁ = 1 ∧ productZeroCodim V₂ = 1 ∧
      @Nat.card (@TopIrreducibleComponents ↥(productZeroVariety V₁)
          (@instTopologicalSpaceSubtype _ _ (Module.zariskiTopology ℂ (QuiverRep V₁)))) = 1 ∧
      @Nat.card (@TopIrreducibleComponents ↥(productZeroVariety V₂)
          (@instTopologicalSpaceSubtype _ _ (Module.zariskiTopology ℂ (QuiverRep V₂)))) = 1 ∧
      @topologicalKrullDim ↥(productZeroVariety V₁)
          (@instTopologicalSpaceSubtype _ _ (Module.zariskiTopology ℂ (QuiverRep V₁))) =
        (2 : WithBot ℕ∞) ∧
      @topologicalKrullDim ↥(productZeroVariety V₂)
          (@instTopologicalSpaceSubtype _ _ (Module.zariskiTopology ℂ (QuiverRep V₂))) =
        (3 : WithBot ℕ∞) ∧
      @topologicalKrullDim ↥(productZeroVariety V₁)
          (@instTopologicalSpaceSubtype _ _ (Module.zariskiTopology ℂ (QuiverRep V₁))) ≠
        @topologicalKrullDim ↥(productZeroVariety V₂)
          (@instTopologicalSpaceSubtype _ _ (Module.zariskiTopology ℂ (QuiverRep V₂))) := by
  intro V₁ V₂
  have hd₁ : (fun j ↦ Module.finrank ℂ (V₁ j)) = ![2, 1, 1] := funext fun j ↦ by
    simp [V₁]
  have hd₂ : (fun j ↦ Module.finrank ℂ (V₂ j)) = ![1, 2, 1] := funext fun j ↦ by
    simp [V₂]
  have hperm : ∀ j, Module.finrank ℂ (V₂ j) = Module.finrank ℂ (V₁ (Equiv.swap 0 1 j)) := by
    intro j
    rw [congrFun hd₂ j, congrFun hd₁ (Equiv.swap 0 1 j)]
    fin_cases j <;> rfl
  obtain ⟨r₀, _, hr₀_codim, hr₀_uniq⟩ := zeroRankSeq_211_exact
  have htrail₁ : ((genPoly ![2, 1, 1]).coeff 0).natTrailingDegree = 1 := by
    rw [← codimDelta_topZeroRankSeq r₀, hr₀_codim]
  have hcard₁ : ((genPoly ![2, 1, 1]).coeff 0).trailingCoeff = 1 := by
    rw [trailingCoeff_coeff_zero_genPoly ![2, 1, 1] r₀.1 r₀.2]
    have hfilt : Finset.univ.filter (fun s : ZeroRankSeq ![2, 1, 1] ↦
        codimDelta ![2, 1, 1] s.1.1 = codimDelta ![2, 1, 1] r₀.1.1.1) = {r₀.1} := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hr₀_codim]
      exact ⟨hr₀_uniq s, fun h ↦ h ▸ hr₀_codim⟩
    rw [hfilt, Finset.card_singleton]
    rfl
  have hcod₁ : productZeroCodim V₁ = 1 := by
    rw [productZeroCodim_eq_natTrailingDegree_coeff_zero_genPoly V₁, hd₁, htrail₁]
  have hcnt₁ : @Nat.card (@TopIrreducibleComponents ↥(productZeroVariety V₁)
      (@instTopologicalSpaceSubtype _ _ (Module.zariskiTopology ℂ (QuiverRep V₁)))) = 1 := by
    refine Int.natCast_inj.1 ?_
    rw [card_topIrreducibleComponents_eq_trailingCoeff_coeff_zero_genPoly V₁, hd₁, hcard₁]
    rfl
  obtain ⟨hcod_eq, hcnt_eq⟩ := productZero_codim_and_topCount_perm V₁ V₂ (Equiv.swap 0 1) hperm
  have hamb₁ : ambientDim ![2, 1, 1] = 3 := by
    rw [ambientDim_def, Fin.sum_univ_two]
    rfl
  have hamb₂ : ambientDim ![1, 2, 1] = 4 := by
    rw [ambientDim_def, Fin.sum_univ_two]
    rfl
  have hdim₁ :
      @topologicalKrullDim ↥(productZeroVariety V₁)
          (@instTopologicalSpaceSubtype _ _ (Module.zariskiTopology ℂ (QuiverRep V₁))) =
        (2 : WithBot ℕ∞) := by
    rw [topologicalKrullDim_productZeroVariety_eq_of_nonempty V₁ (Or.inl (by omega)),
      hd₁, hamb₁, htrail₁]
    rfl
  have htrail₂ : ((genPoly ![1, 2, 1]).coeff 0).natTrailingDegree = 1 := by
    rw [← hd₂, ← productZeroCodim_eq_natTrailingDegree_coeff_zero_genPoly V₂, ← hcod_eq, hcod₁]
  have hdim₂ :
      @topologicalKrullDim ↥(productZeroVariety V₂)
          (@instTopologicalSpaceSubtype _ _ (Module.zariskiTopology ℂ (QuiverRep V₂))) =
        (3 : WithBot ℕ∞) := by
    rw [topologicalKrullDim_productZeroVariety_eq_of_nonempty V₂ (Or.inl (by omega)),
      hd₂, hamb₂, htrail₂]
    rfl
  have hneq : (2 : WithBot ℕ∞) ≠ 3 := by decide
  refine ⟨hperm, hcod₁, hcod_eq ▸ hcod₁, hcnt₁, hcnt_eq ▸ hcnt₁, hdim₁, hdim₂, ?_⟩
  rw [hdim₁, hdim₂]
  exact hneq

/-- Formal refutation of literal permutation invariance of
`topologicalKrullDim ↥(productZeroVariety V)` across arbitrary vertex-dimension permutations
(`symm.tex` lines 38, 77–79, `arXiv:2607.09386v1`). -/
theorem not_productZero_topologicalKrullDim_perm_invariant :
    ¬ (∀ {n : ℕ} (V₁ V₂ : Fin (n + 1) → Type)
        [∀ j, AddCommGroup (V₁ j)] [∀ j, Module ℂ (V₁ j)] [∀ j, FiniteDimensional ℂ (V₁ j)]
        [∀ j, AddCommGroup (V₂ j)] [∀ j, Module ℂ (V₂ j)] [∀ j, FiniteDimensional ℂ (V₂ j)],
        (∃ σ : Equiv.Perm (Fin (n + 1)),
          ∀ j, Module.finrank ℂ (V₂ j) = Module.finrank ℂ (V₁ (σ j))) →
        @topologicalKrullDim ↥(productZeroVariety V₁)
            (@instTopologicalSpaceSubtype _ _ (Module.zariskiTopology ℂ (QuiverRep V₁))) =
          @topologicalKrullDim ↥(productZeroVariety V₂)
            (@instTopologicalSpaceSubtype _ _ (Module.zariskiTopology ℂ (QuiverRep V₂)))) := by
  intro hall
  obtain ⟨hperm, _, _, _, _, _, _, hneq⟩ := erratum_211_vs_121
  exact hneq (hall (fun j ↦ Fin (![2, 1, 1] j) → ℂ) (fun j ↦ Fin (![1, 2, 1] j) → ℂ)
    ⟨Equiv.swap 0 1, hperm⟩)

end ErratumCounterexample

/-! ### Joint non-vacuity and multi-component witness (`n = 3`, `d = ![3, 2, 2, 1]`) -/

section NonVacuityWitness

private lemma zeroRankSeq_3221_exact :
    ∃ (r₁ r₂ : TopZeroRankSeq ![3, 2, 2, 1]),
      r₁.1 ≠ r₂.1 ∧
      codimDelta ![3, 2, 2, 1] r₁.1.1.1 = 2 ∧
      ∀ s : ZeroRankSeq ![3, 2, 2, 1],
        codimDelta ![3, 2, 2, 1] s.1.1 = 2 → s = r₁.1 ∨ s = r₂.1 := by
  let v₁ : Fin 4 → ℕ := ![3, 2, 2, 0]
  let v₂ : Fin 4 → ℕ := ![3, 2, 1, 0]
  have hv₁_adm : IsAdmissibleRankSeq ![3, 2, 2, 1] v₁ := by
    refine ⟨rfl, fun a b hab ↦ ?_, fun j ↦ ?_⟩
    · fin_cases a <;> fin_cases b <;> simp_all [v₁]
    · fin_cases j <;> simp [v₁]
  have hv₂_adm : IsAdmissibleRankSeq ![3, 2, 2, 1] v₂ := by
    refine ⟨rfl, fun a b hab ↦ ?_, fun j ↦ ?_⟩
    · fin_cases a <;> fin_cases b <;> simp_all [v₂]
    · fin_cases j <;> simp [v₂]
  let z₁ : ZeroRankSeq ![3, 2, 2, 1] := ⟨⟨v₁, hv₁_adm⟩, rfl⟩
  let z₂ : ZeroRankSeq ![3, 2, 2, 1] := ⟨⟨v₂, hv₂_adm⟩, rfl⟩
  have hz₁_codim : codimDelta ![3, 2, 2, 1] z₁.1.1 = 2 := by
    rw [codimDelta_def, Fin.sum_univ_three]
    rfl
  have hs_props (s : ZeroRankSeq ![3, 2, 2, 1]) :
      2 ≤ codimDelta ![3, 2, 2, 1] s.1.1 ∧
        (codimDelta ![3, 2, 2, 1] s.1.1 = 2 → s = z₁ ∨ s = z₂) := by
    have hs0 : s.1.1 0 = 3 := s.1.2.1
    have hs3 : s.1.1 3 = 0 := s.2
    have hs1_le : s.1.1 1 ≤ 2 := s.1.2.2.2 1
    have hs2_le1 : s.1.1 2 ≤ s.1.1 1 := s.1.2.2.1 (by decide : (1 : Fin 4) ≤ 2)
    have hcod : codimDelta ![3, 2, 2, 1] s.1.1 =
        (3 - s.1.1 1) * (2 - s.1.1 1) + (s.1.1 1 - s.1.1 2) * (2 - s.1.1 2) + s.1.1 2 := by
      rw [codimDelta_def, Fin.sum_univ_three]
      change (s.1.1 0 - s.1.1 1) * ((![3, 2, 2, 1] : Fin 4 → ℕ) 1 - s.1.1 1) +
          (s.1.1 1 - s.1.1 2) * ((![3, 2, 2, 1] : Fin 4 → ℕ) 2 - s.1.1 2) +
          (s.1.1 2 - s.1.1 3) * ((![3, 2, 2, 1] : Fin 4 → ℕ) 3 - s.1.1 3) = _
      rw [hs0, hs3]
      simp [mul_one]
    have h1 : s.1.1 1 = 0 ∨ s.1.1 1 = 1 ∨ s.1.1 1 = 2 := by omega
    have h2 : s.1.1 2 = 0 ∨ s.1.1 2 = 1 ∨ s.1.1 2 = 2 := by omega
    rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2
    · rw [hcod, h1, h2]; exact ⟨by decide, fun h ↦ by simp at h⟩
    · omega
    · omega
    · rw [hcod, h1, h2]; exact ⟨by decide, fun h ↦ by simp at h⟩
    · rw [hcod, h1, h2]; exact ⟨by decide, fun h ↦ by simp at h⟩
    · omega
    · rw [hcod, h1, h2]; exact ⟨by decide, fun h ↦ by simp at h⟩
    · rw [hcod, h1, h2]
      refine ⟨by decide, fun _ ↦ Or.inr (Subtype.ext (Subtype.ext (funext fun j ↦ ?_)))⟩
      fin_cases j <;> simp_all [z₂, v₂]
    · rw [hcod, h1, h2]
      refine ⟨by decide, fun _ ↦ Or.inl (Subtype.ext (Subtype.ext (funext fun j ↦ ?_)))⟩
      fin_cases j <;> simp_all [z₁, v₁]
  have hne : z₁ ≠ z₂ := fun heq ↦ by
    have h2 := congrFun (congrArg (fun x : ZeroRankSeq ![3, 2, 2, 1] ↦ x.1.1) heq) 2
    simp [z₁, z₂, v₁, v₂] at h2
  refine ⟨⟨z₁, fun s ↦ hz₁_codim.symm ▸ (hs_props s).1⟩,
    ⟨z₂, fun s ↦ hz₁_codim.symm ▸ (hs_props s).1⟩, hne, hz₁_codim, fun s h2 ↦ (hs_props s).2 h2⟩

/-- Non-degenerate 4-vertex intended-domain witness (`n = 3`, `d = ![3, 2, 2, 1]` and its reversal
`![1, 2, 2, 3]`): both product-zero varieties have ambient dimension `12`, codimension `2`,
topological Krull dimension `10`, and `2` distinct top-dimensional irreducible components. -/
theorem witness_3221_rev :
    let V : Fin 4 → Type := fun j ↦ Fin (![3, 2, 2, 1] j) → ℂ
    let Vrev : Fin 4 → Type := fun j ↦ Fin (![1, 2, 2, 3] j) → ℂ
    ambientDim (fun j ↦ Module.finrank ℂ (V j)) = 12 ∧
      productZeroCodim V = 2 ∧
      productZeroCodim Vrev = 2 ∧
      @topologicalKrullDim ↥(productZeroVariety V)
          (@instTopologicalSpaceSubtype _ _ (Module.zariskiTopology ℂ (QuiverRep V))) =
        (10 : WithBot ℕ∞) ∧
      @topologicalKrullDim ↥(productZeroVariety Vrev)
          (@instTopologicalSpaceSubtype _ _ (Module.zariskiTopology ℂ (QuiverRep Vrev))) =
        (10 : WithBot ℕ∞) ∧
      @Nat.card (@TopIrreducibleComponents ↥(productZeroVariety V)
          (@instTopologicalSpaceSubtype _ _ (Module.zariskiTopology ℂ (QuiverRep V)))) = 2 ∧
      @Nat.card (@TopIrreducibleComponents ↥(productZeroVariety Vrev)
          (@instTopologicalSpaceSubtype _ _ (Module.zariskiTopology ℂ (QuiverRep Vrev)))) = 2 := by
  intro V Vrev
  classical
  have hd : (fun j ↦ Module.finrank ℂ (V j)) = ![3, 2, 2, 1] := funext fun j ↦ by simp [V]
  have hd_rev : (fun j ↦ Module.finrank ℂ (Vrev j)) = ![1, 2, 2, 3] :=
    funext fun j ↦ by simp [Vrev]
  have hrev : ∀ j, Module.finrank ℂ (Vrev j) = Module.finrank ℂ (V j.rev) := fun j ↦ by
    rw [congrFun hd_rev j, congrFun hd j.rev]
    fin_cases j <;> rfl
  obtain ⟨r₁, r₂, hne, hr₁_codim, huniq⟩ := zeroRankSeq_3221_exact
  have hamb : ambientDim ![3, 2, 2, 1] = 12 := by
    rw [ambientDim_def, Fin.sum_univ_three]
    rfl
  have htrail : ((genPoly ![3, 2, 2, 1]).coeff 0).natTrailingDegree = 2 := by
    rw [← codimDelta_topZeroRankSeq r₁, hr₁_codim]
  have hcard : ((genPoly ![3, 2, 2, 1]).coeff 0).trailingCoeff = 2 := by
    rw [trailingCoeff_coeff_zero_genPoly ![3, 2, 2, 1] r₁.1 r₁.2]
    have hfilt : Finset.univ.filter (fun s : ZeroRankSeq ![3, 2, 2, 1] ↦
        codimDelta ![3, 2, 2, 1] s.1.1 = codimDelta ![3, 2, 2, 1] r₁.1.1.1) = {r₁.1, r₂.1} := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, hr₁_codim]
      refine ⟨huniq s, ?_⟩
      rintro (rfl | rfl)
      · exact hr₁_codim
      · exact (le_antisymm (r₂.2 r₁.1) (r₁.2 r₂.1)).trans hr₁_codim
    rw [hfilt, Finset.card_pair hne]
    rfl
  have hcod : productZeroCodim V = 2 := by
    rw [productZeroCodim_eq_natTrailingDegree_coeff_zero_genPoly V, hd, htrail]
  have hdim :
      @topologicalKrullDim ↥(productZeroVariety V)
          (@instTopologicalSpaceSubtype _ _ (Module.zariskiTopology ℂ (QuiverRep V))) =
        (10 : WithBot ℕ∞) := by
    rw [topologicalKrullDim_productZeroVariety_eq_of_nonempty V (Or.inl (by omega)),
      hd, hamb, htrail]
    rfl
  have hcnt : @Nat.card (@TopIrreducibleComponents ↥(productZeroVariety V)
      (@instTopologicalSpaceSubtype _ _ (Module.zariskiTopology ℂ (QuiverRep V)))) = 2 := by
    refine Int.natCast_inj.1 ?_
    rw [card_topIrreducibleComponents_eq_trailingCoeff_coeff_zero_genPoly V, hd, hcard]
    rfl
  let revPerm : Equiv.Perm (Fin 4) := ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩
  obtain ⟨hcod_rev, _⟩ := productZero_codim_and_topCount_perm V Vrev revPerm hrev
  obtain ⟨hdim_rev, hcnt_rev⟩ := productZero_dim_and_topCount_rev V Vrev hrev
  refine ⟨?_, hcod, hcod_rev ▸ hcod, hdim, hdim_rev ▸ hdim, hcnt, hcnt_rev ▸ hcnt⟩
  rw [hd]
  exact hamb

end NonVacuityWitness

end Papers.arxiv_2607_09386
