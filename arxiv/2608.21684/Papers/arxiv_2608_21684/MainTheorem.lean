module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jensen Bridges and Michael Waite, "A Bijective Proof of an Unbalanced Wilf-Equivalence",
arXiv:2608.21684v2 (submitted 2026-10-06, updated 2026-10-08),
https://arxiv.org/abs/2608.21684v2. Original paper copyright (c) 2026 the authors, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2608_21684.ForwardMap
public import Papers.arxiv_2608_21684.BackwardMap

/-!
# Section 5: Bijection and Unbalanced Wilf-Equivalence

Combines in `namespace Papers.arxiv_2608_21684` the forward injection `forwardPhi`
(`Papers.arxiv_2608_21684.ForwardMap`) and backward injection `backwardPsi`
(`Papers.arxiv_2608_21684.BackwardMap`) into an explicit bijection `unbalancedWilfEquiv` between
`Av_n(3412, 4321)` and `Av_n(3412, 4231, 45321, 54312)` for all `n : ℕ`.

## Main declarations

- `unbalancedWilfEquiv`: explicit equivalence between
  `{ω : Perm (Fin n) // AvoidsPatternSet ω sourcePatternSet}` and
  `{ω : Perm (Fin n) // AvoidsPatternSet ω targetPatternSet}`.
- `unbalancedWilfEquiv_apply`, `unbalancedWilfEquiv_symm_apply`: evaluation lemmas for
  `unbalancedWilfEquiv`.
- `corollary5_1`: equality of pattern-avoidance cardinalities
  `|(avoidsSetFinset n sourcePatternSet)| = |(avoidsSetFinset n targetPatternSet)|` for all
  `n : ℕ` (generalizing the paper's `n ≥ 1` hypothesis).
- `isSetWilfEquivalent_source_target`, `isUnbalancedWilfEquivalent_source_target`: set
  Wilf-equivalence and unbalanced Wilf-equivalence between `{3412, 4321}` and
  `{3412, 4231, 45321, 54312}`.
- `unbalancedWilfEquiv_witness_six`: concrete `S₆` witness mapping `623451` to `654321`
  (`Fin.revPerm`) in six steps via `654231` (demonstrating non-vacuity and transient `54312`
  occurrence along the iteration).

## Source correspondence

- `main_3_.tex`, Section 5 (`Conclusion and Further Directions`):
  - Corollary 5.1: `unbalancedWilfEquiv`, `corollary5_1`, `isSetWilfEquivalent_source_target`,
    `isUnbalancedWilfEquivalent_source_target`.
-/

public section

namespace Papers.arxiv_2608_21684

open Equiv (Perm)
open Equiv.Perm

section MainBijection

/-- Explicit bijection between `Av_n(3412, 4321)` and `Av_n(3412, 4231, 45321, 54312)` for all
`n : ℕ`, given forward by `forwardPhi` and backward by `backwardPsi`. -/
@[expose] def unbalancedWilfEquiv (n : ℕ) :
    {ω : Perm (Fin n) // AvoidsPatternSet ω sourcePatternSet} ≃
      {ω : Perm (Fin n) // AvoidsPatternSet ω targetPatternSet} where
  toFun x := ⟨forwardPhi x.1, theorem3_3 x.1 x.2⟩
  invFun y := ⟨backwardPsi y.1, theorem4_3 y.1 y.2⟩
  left_inv x := Subtype.ext (backwardPsi_forwardPhi x.1 x.2)
  right_inv y := Subtype.ext (forwardPhi_backwardPsi y.1 y.2)

@[simp, grind =] theorem unbalancedWilfEquiv_apply {n : ℕ}
    (x : {ω : Perm (Fin n) // AvoidsPatternSet ω sourcePatternSet}) :
    (unbalancedWilfEquiv n x).1 = forwardPhi x.1 := rfl

@[simp, grind =] theorem unbalancedWilfEquiv_symm_apply {n : ℕ}
    (y : {ω : Perm (Fin n) // AvoidsPatternSet ω targetPatternSet}) :
    ((unbalancedWilfEquiv n).symm y).1 = backwardPsi y.1 := rfl

/-- Cardinality equality between `Av_n(3412, 4321)` and `Av_n(3412, 4231, 45321, 54312)` for all
`n : ℕ` (including `n = 0`). -/
theorem corollary5_1 (n : ℕ) :
    (avoidsSetFinset n sourcePatternSet).card =
      (avoidsSetFinset n targetPatternSet).card := by
  rw [card_avoidsSetFinset_eq_card_subtype, card_avoidsSetFinset_eq_card_subtype]
  exact Fintype.card_congr (unbalancedWilfEquiv n)

/-- The pattern sets `{3412, 4321}` and `{3412, 4231, 45321, 54312}` are Wilf-equivalent,
witnessed by `unbalancedWilfEquiv`. -/
theorem isSetWilfEquivalent_source_target :
    IsSetWilfEquivalent sourcePatternSet targetPatternSet :=
  isSetWilfEquivalent_of_equiv unbalancedWilfEquiv

/-- The pattern sets `{3412, 4321}` and `{3412, 4231, 45321, 54312}` form an unbalanced
Wilf-equivalence (Wilf-equivalent sets of sizes `2` and `4`). -/
theorem isUnbalancedWilfEquivalent_source_target :
    IsUnbalancedWilfEquivalent sourcePatternSet targetPatternSet :=
  ⟨isSetWilfEquivalent_source_target, by decide⟩

end MainBijection

section ConcreteWitness

private lemma backwardPsi_step_fin6 (ω τ : Perm (Fin 6)) (a b : Fin 6)
    (h1a : (0 : Fin 6) < a) (hab : a < b) (hb4 : b < 5)
    (h42 : ω 5 < ω b) (h23 : ω b < ω a) (h31 : ω a < ω 0)
    (hmax : ∀ c d : Fin 6, 0 < c → c < d → d < 5 → ω d < ω c → PairLexLe (c, d) (a, b))
    (hswap : (ω * Equiv.swap a b).toWord = τ.toWord) :
    backwardPsi ω = backwardPsi τ := by
  have hmid : Is4321Mid ω a b := (is4321Mid_def ω a b).mpr ⟨0, 5, h1a, hab, hb4, h42, h23, h31⟩
  have h4321 : ω.ContainsPattern perm4321 :=
    (containsPattern_perm4321_iff_exists_is4321Mid ω).mpr ⟨a, b, hmid⟩
  have hrm : rightmost32 ω h4321 = (a, b) := by
    refine rightmost32_eq_of_isMaximal ω h4321 hmid fun c d hcd ↦ ?_
    obtain ⟨i₁, i₄, h1c, hcd', hd4, _, hdc, _⟩ := (is4321Mid_def ω c d).mp hcd
    have h0c : (0 : Fin 6) < c := Fin.lt_def.mpr (Nat.lt_of_le_of_lt (Nat.zero_le i₁.val) h1c)
    have hd5 : d < (5 : Fin 6) :=
      Fin.lt_def.mpr (Nat.lt_of_lt_of_le hd4 (Nat.le_of_lt_succ i₄.isLt))
    exact hmax c d h0c hcd' hd5 hdc
  have hpsi : psi ω h4321 = τ := by
    rw [psi_def, hrm]
    exact toWord_injective hswap
  rw [backwardPsi_of_contains ω h4321, hpsi]

/-- Joint non-vacuity and non-trivial `S₆` witness: `623451` belongs to `Av₆(3412, 4321)`,
`Fin.revPerm` (`654321`) belongs to `Av₆(3412, 4231, 45321, 54312)`, and `unbalancedWilfEquiv 6`
maps `623451` to `654321` (with inverse `654321 ↦ 623451` passing through `654231`, `653241`,
`652341`, `642351`, `632451`). -/
theorem unbalancedWilfEquiv_witness_six :
    let ω₀ : Perm (Fin 6) := ofWord [5, 1, 2, 3, 4, 0] (by decide)
    let ω₆ : Perm (Fin 6) := Fin.revPerm
    ∃ (h₀ : AvoidsPatternSet ω₀ sourcePatternSet)
      (h₆ : AvoidsPatternSet ω₆ targetPatternSet),
      unbalancedWilfEquiv 6 ⟨ω₀, h₀⟩ = ⟨ω₆, h₆⟩ ∧
        (unbalancedWilfEquiv 6).symm ⟨ω₆, h₆⟩ = ⟨ω₀, h₀⟩ := by
  dsimp only
  let ω₀ : Perm (Fin 6) := ofWord [5, 1, 2, 3, 4, 0] (by decide)
  let ω₁ : Perm (Fin 6) := ofWord [5, 4, 3, 1, 2, 0] (by decide)
  let ω₂ : Perm (Fin 6) := ofWord [5, 4, 2, 1, 3, 0] (by decide)
  let ω₃ : Perm (Fin 6) := ofWord [5, 4, 1, 2, 3, 0] (by decide)
  let ω₄ : Perm (Fin 6) := ofWord [5, 3, 1, 2, 4, 0] (by decide)
  let ω₅ : Perm (Fin 6) := ofWord [5, 2, 1, 3, 4, 0] (by decide)
  let ω₆ : Perm (Fin 6) := Fin.revPerm
  have hdec0 : ∀ x y : Fin 6, x < y → ω₀ y < ω₀ x → x = 0 ∨ y = 5 := by
    intro x y hxy hval
    fin_cases x <;> fin_cases y <;>
      first | exact absurd hxy (by decide) | exact absurd hval (by decide)
            | exact Or.inl rfl | exact Or.inr rfl
  have h0_3412 : ω₀.AvoidsPattern PatternPerm.perm3412 := by
    rw [avoidsPattern_perm3412_iff]
    intro i j k l hij hjk hkl ⟨hklv, hli, hijv⟩
    rcases hdec0 i l ((hij.trans hjk).trans hkl) hli with rfl | rfl
    · have hw0 : (ω₀ 0).val = 5 := rfl
      have hlt : (ω₀ 0).val < (ω₀ j).val := hijv
      have hj6 : (ω₀ j).val < 6 := (ω₀ j).isLt
      omega
    · have hw5 : (ω₀ 5).val = 0 := rfl
      have hlt : (ω₀ k).val < (ω₀ 5).val := hklv
      omega
  have h0_4321 : ω₀.AvoidsPattern perm4321 := by
    rw [avoidsPattern_perm4321_iff]
    intro i j k l hij hjk hkl ⟨_, hkj, _⟩
    rcases hdec0 j k hjk hkj with rfl | rfl
    · exact absurd hij (Fin.not_lt_zero _)
    · have hlt : (5 : Fin 6).val < l.val := hkl
      have hl6 : l.val < 6 := l.isLt
      omega
  have h0_src : AvoidsPatternSet ω₀ sourcePatternSet :=
    (avoidsPatternSet_sourcePatternSet_iff ω₀).mpr ⟨h0_3412, h0_4321⟩
  have hanti : ∀ i j : Fin 6, i < j → ω₆ j < ω₆ i := fun i j hij ↦ by
    simpa [ω₆, Fin.revPerm_apply] using Fin.rev_lt_rev.mpr hij
  have h6_tgt : AvoidsPatternSet ω₆ targetPatternSet :=
    (avoidsPatternSet_targetPatternSet_iff ω₆).mpr
      ⟨(avoidsPattern_perm3412_iff ω₆).mpr fun i j _ _ hij _ _ ⟨_, _, hij'⟩ ↦
          (hanti i j hij).asymm hij',
       (avoidsPattern_perm4231_iff ω₆).mpr fun _ j k _ _ hjk _ ⟨_, hjk', _⟩ ↦
          (hanti j k hjk).asymm hjk',
       (avoidsPattern_perm45321_iff ω₆).mpr fun i j _ _ _ hij _ _ _ ⟨_, _, _, hij'⟩ ↦
          (hanti i j hij).asymm hij',
       (avoidsPattern_perm54312_iff ω₆).mpr fun _ _ _ l m _ _ _ hlm ⟨hlm', _⟩ ↦
          (hanti l m hlm).asymm hlm'⟩
  have hstep6 : backwardPsi ω₆ = backwardPsi ω₁ :=
    backwardPsi_step_fin6 ω₆ ω₁ 3 4 (by decide) (by decide) (by decide)
      (hanti 4 5 (by decide)) (hanti 3 4 (by decide)) (hanti 0 3 (by decide))
      (fun a b h0a hab hb5 _ ↦ by
        rw [pairLexLe_iff]; dsimp only
        have habv : a.val < b.val := hab
        have hb5v : b.val < 5 := hb5
        by_cases ha : a < 3
        · exact Or.inl ha
        · have ha3 : a.val ≥ 3 := Fin.le_def.mp (not_lt.mp ha)
          exact Or.inr ⟨Fin.ext (by omega), Fin.le_def.mpr (by omega)⟩)
      (by decide)
  have hstep5 : backwardPsi ω₁ = backwardPsi ω₂ :=
    backwardPsi_step_fin6 ω₁ ω₂ 2 4 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have hstep4 : backwardPsi ω₂ = backwardPsi ω₃ :=
    backwardPsi_step_fin6 ω₂ ω₃ 2 3 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have hstep3 : backwardPsi ω₃ = backwardPsi ω₄ :=
    backwardPsi_step_fin6 ω₃ ω₄ 1 4 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have hstep2 : backwardPsi ω₄ = backwardPsi ω₅ :=
    backwardPsi_step_fin6 ω₄ ω₅ 1 3 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have hstep1 : backwardPsi ω₅ = backwardPsi ω₀ :=
    backwardPsi_step_fin6 ω₅ ω₀ 1 2 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have hbwd : backwardPsi ω₆ = ω₀ := by
    rw [hstep6, hstep5, hstep4, hstep3, hstep2, hstep1, backwardPsi_of_avoids ω₀ h0_4321]
  have hfwd : forwardPhi ω₀ = ω₆ := by
    rw [← hbwd]
    exact forwardPhi_backwardPsi ω₆ h6_tgt
  exact ⟨h0_src, h6_tgt, Subtype.ext hfwd, Subtype.ext hbwd⟩

end ConcreteWitness

end Papers.arxiv_2608_21684
