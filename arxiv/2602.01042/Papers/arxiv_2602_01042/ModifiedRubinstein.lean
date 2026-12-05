module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sai Soumya Nalli, Karthikeya Polisetty,
   Jayalal Sarma, "On Condensation of Block Sensitivity, Certificate Complexity and the
   $\mathsf{AND}$ (and $\mathsf{OR}$) Decision Tree Complexity", arXiv:2602.01042,
   https://arxiv.org/abs/2602.01042. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Computability.QueryComplexity.Measures
public import CslibFrontier.Computability.QueryComplexity.OneSided
public import CslibFrontier.Foundations.Data.BitString.PartialAssignment
public import Mathlib.Basic.Real.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Incondensability of Block Sensitivity and Certificate Complexity

This module formalizes Section 3 (`def:Mod_Rub`, `obs:0cert_mod_Rub`, `obs:cc_partial`,
`thm:cc_incon`, `cor:bs_incon`), Theorem 1.1 (`thm:bscccond`), Appendix A (`obs:bs_partial`,
`thm:bs_incon`), and Appendix B (`obs:bs_gen_partial`, `thm:bs_gen_incon`, and the optimality
exponent bound `3 / 2`) of `arXiv:2602.01042`.

All complexity measures reuse `Cslib.BitString.sensitivity`,
`Cslib.QueryComplexity.blockSensitivity`, `Cslib.QueryComplexity.certificateComplexity`, their
one-sided counterparts in `CslibFrontier.Computability.QueryComplexity.OneSided`, and
`Cslib.BitString.PartialAssignment`.

## Main definitions

* `Papers.arxiv_2602_01042.rubinsteinBase`: generalized base function $g_{b,n}$ on $n \cdot b$
  variables (Appendix B).
* `Papers.arxiv_2602_01042.rubinsteinOr`: disjunction $f_{b,n,r} = \bigvee_{m \in [r]} g_{b,n}$
  on $r \cdot (n \cdot b)$ variables (Appendix B).
* `Papers.arxiv_2602_01042.modRubinsteinBase`, `modRubinstein`: the Modified Rubinstein
  component $g$ on $k^2$ variables and full function $f$ on $k^4$ variables (Definition 3.1).

## Main results

* `Papers.arxiv_2602_01042.modRubinsteinBase_eq_false_iff`: Observation 3.2 (`obs:0cert_mod_Rub`).
* `Papers.arxiv_2602_01042.certificateComplexityFor_modRubinsteinBase_restrict_false_le`:
  Observation 3.3 (`obs:cc_partial`).
* `Papers.arxiv_2602_01042.certificateComplexity_modRubinstein_restrict_le`:
  Theorem 3.4 (`thm:cc_incon`).
* `Papers.arxiv_2602_01042.blockSensitivity_modRubinstein_restrict_le_of_cc`:
  Corollary 3.5 (`cor:bs_incon`).
* `Papers.arxiv_2602_01042.blockSensitivityFor_modRubinsteinBase_restrict_false_le`:
  Lemma A.1 (`obs:bs_partial`).
* `Papers.arxiv_2602_01042.blockSensitivity_modRubinstein_restrict_le`:
  Theorem A.2 (`thm:bs_incon`).
* `Papers.arxiv_2602_01042.exists_incondensable_blockSensitivity_certificateComplexity`:
  Theorem 1.1 (`thm:bscccond`).
* `Papers.arxiv_2602_01042.blockSensitivityFor_rubinsteinBase_restrict_false_le`,
  `blockSensitivity_rubinsteinOr_restrict_le`, `rubinstein_incondensability_exponent_le`:
  Observation B.1, Theorem B.2, and the `3 / 2` optimality bound of Appendix B.
-/

public section

namespace Papers.arxiv_2602_01042

open Cslib Cslib.BitString Cslib.QueryComplexity Finset

/-! ## Coordinate Equivariance for `s`, `bs`, `C` -/

section Equivariance

private theorem isSensitiveCoord_iff {n : ℕ} {f : BooleanFunction n} {x : BitString n}
    {i : Fin n} : IsSensitiveCoord f x i ↔ f (Function.update x i (!x i)) ≠ f x := Iff.rfl

private theorem isSensitiveBlock_iff {n : ℕ} {f : BooleanFunction n} {x : BitString n}
    {B : Block n} : IsSensitiveBlock f x B ↔ f (flipBlock B x) ≠ f x := Iff.rfl

private theorem sensitivityAt_eq_card {n : ℕ} (f : BooleanFunction n) (x : BitString n) :
    sensitivityAt f x = (sensitiveCoords f x).card := rfl

/-- Reindexing a `BooleanFunction` along a coordinate equivalence preserves sensitivity. -/
theorem sensitivity_comp_equiv {m n : ℕ} (e : Fin m ≃ Fin n) (f : BooleanFunction n) :
    sensitivity (fun x : BitString m ↦ f (x ∘ e.symm)) = sensitivity f := by
  have hAt (x : BitString m) :
      sensitivityAt (fun y : BitString m ↦ f (y ∘ e.symm)) x = sensitivityAt f (x ∘ e.symm) := by
    rw [sensitivityAt_eq_card, sensitivityAt_eq_card]
    refine Finset.card_bij (fun i _ ↦ e i) ?_ ?_ ?_
    · intro i hi
      simp only [mem_sensitiveCoords, isSensitiveCoord_iff] at hi ⊢
      have hupd : Function.update x i (!x i) ∘ e.symm =
          Function.update (x ∘ e.symm) (e i) (!(x ∘ e.symm) (e i)) := by
        funext j
        by_cases hj : j = e i
        · subst hj; simp
        · have hne : e.symm j ≠ i := fun h ↦ hj (by rw [← h, Equiv.apply_symm_apply])
          simp [Function.update_of_ne hj, Function.update_of_ne hne]
      rwa [hupd] at hi
    · intro i₁ _ i₂ _ h; exact e.injective h
    · intro j hj
      refine ⟨e.symm j, ?_, Equiv.apply_symm_apply e j⟩
      simp only [mem_sensitiveCoords, isSensitiveCoord_iff] at hj ⊢
      have hupd : Function.update x (e.symm j) (!x (e.symm j)) ∘ e.symm =
          Function.update (x ∘ e.symm) j (!(x ∘ e.symm) j) := by
        funext k
        by_cases hk : k = j
        · subst hk; simp
        · have hne : e.symm k ≠ e.symm j := fun h ↦ hk (e.symm.injective h)
          simp [Function.update_of_ne hk, Function.update_of_ne hne]
      rwa [hupd]
  apply le_antisymm
  · refine Finset.sup_le fun x _ ↦ ?_
    rw [hAt]
    exact sensitivityAt_le_sensitivity f (x ∘ e.symm)
  · refine Finset.sup_le fun y _ ↦ ?_
    have hy : y = (y ∘ e) ∘ e.symm := by funext i; simp
    rw [hy, ← hAt (y ∘ e)]
    exact sensitivityAt_le_sensitivity _ (y ∘ e)

/-- Reindexing a `BooleanFunction` along a coordinate equivalence preserves block sensitivity. -/
theorem blockSensitivity_comp_equiv {m n : ℕ} (e : Fin m ≃ Fin n) (f : BooleanFunction n) :
    blockSensitivity (fun x : BitString m ↦ f (x ∘ e.symm)) = blockSensitivity f := by
  have hflip (B : Block m) (x : BitString m) :
      flipBlock B x ∘ e.symm = flipBlock (B.map e.toEmbedding) (x ∘ e.symm) := by
    funext j
    simp only [Function.comp_apply, flipBlock, mem_map_equiv]
  have hAt (x : BitString m) :
      blockSensitivityAt (fun y : BitString m ↦ f (y ∘ e.symm)) x =
        blockSensitivityAt f (x ∘ e.symm) := by
    apply le_antisymm
    · refine Finset.sup_le fun F hF ↦ ?_
      rw [mem_sensitiveFamilies] at hF
      let F' : Finset (Block n) := F.image (Finset.map e.toEmbedding)
      have hinj : Function.Injective (Finset.map e.toEmbedding) :=
        Finset.map_injective e.toEmbedding
      have hF' : IsSensitiveFamily f (x ∘ e.symm) F' := by
        refine ⟨fun B' hB' ↦ ?_, ?_⟩
        · obtain ⟨B, hB, rfl⟩ := mem_image.mp hB'
          simpa only [isSensitiveBlock_iff, ← hflip] using hF.1 B hB
        · intro B₁' hB₁' B₂' hB₂' hne
          obtain ⟨B₁, hB₁, rfl⟩ := mem_image.mp hB₁'
          obtain ⟨B₂, hB₂, rfl⟩ := mem_image.mp hB₂'
          have hne' : B₁ ≠ B₂ := fun h ↦ hne (by rw [h])
          exact Finset.disjoint_map e.toEmbedding |>.mpr (hF.2 hB₁ hB₂ hne')
      have hcard := card_le_blockSensitivityAt hF'
      rwa [Finset.card_image_of_injective F hinj] at hcard
    · refine Finset.sup_le fun F hF ↦ ?_
      rw [mem_sensitiveFamilies] at hF
      let F' : Finset (Block m) := F.image (Finset.map e.symm.toEmbedding)
      have hinj : Function.Injective (Finset.map e.symm.toEmbedding) :=
        Finset.map_injective e.symm.toEmbedding
      have hF' : IsSensitiveFamily (fun y : BitString m ↦ f (y ∘ e.symm)) x F' := by
        refine ⟨fun B' hB' ↦ ?_, ?_⟩
        · obtain ⟨B, hB, rfl⟩ := mem_image.mp hB'
          have hmap : (B.map e.symm.toEmbedding).map e.toEmbedding = B := by
            ext j; simp
          simpa only [isSensitiveBlock_iff, hflip, hmap] using hF.1 B hB
        · intro B₁' hB₁' B₂' hB₂' hne
          obtain ⟨B₁, hB₁, rfl⟩ := mem_image.mp hB₁'
          obtain ⟨B₂, hB₂, rfl⟩ := mem_image.mp hB₂'
          have hne' : B₁ ≠ B₂ := fun h ↦ hne (by rw [h])
          exact Finset.disjoint_map e.symm.toEmbedding |>.mpr (hF.2 hB₁ hB₂ hne')
      have hcard := card_le_blockSensitivityAt hF'
      rwa [Finset.card_image_of_injective F hinj] at hcard
  apply le_antisymm
  · refine Finset.sup_le fun x _ ↦ ?_
    rw [hAt]
    exact blockSensitivityAt_le_blockSensitivity f (x ∘ e.symm)
  · refine Finset.sup_le fun y _ ↦ ?_
    have hy : y = (y ∘ e) ∘ e.symm := by funext i; simp
    rw [hy, ← hAt (y ∘ e)]
    exact blockSensitivityAt_le_blockSensitivity _ (y ∘ e)

/-- Reindexing a `BooleanFunction` along a coordinate equivalence preserves certificate
complexity. -/
theorem certificateComplexity_comp_equiv {m n : ℕ} (e : Fin m ≃ Fin n) (f : BooleanFunction n) :
    certificateComplexity (fun x : BitString m ↦ f (x ∘ e.symm)) = certificateComplexity f := by
  have hAt (x : BitString m) :
      certificateComplexityAt (fun y : BitString m ↦ f (y ∘ e.symm)) x =
        certificateComplexityAt f (x ∘ e.symm) := by
    apply le_antisymm
    · obtain ⟨S, hS, hScard⟩ := exists_isCertificate_card_eq f (x ∘ e.symm)
      refine (certificateComplexityAt_le (S := S.map e.symm.toEmbedding) fun y hy ↦ ?_).trans ?_
      · exact hS (y ∘ e.symm) fun j hj ↦ hy (e.symm j) (by simp [hj])
      · rw [card_map, hScard]
    · obtain ⟨S, hS, hScard⟩ :=
        exists_isCertificate_card_eq (fun y : BitString m ↦ f (y ∘ e.symm)) x
      refine (certificateComplexityAt_le (S := S.map e.toEmbedding) fun y hy ↦ ?_).trans ?_
      · have hcomp : (y ∘ e) ∘ e.symm = y := by funext j; simp
        have h' := hS (y ∘ e) fun i hi ↦ by
          simpa using hy (e i) (by simp [hi])
        dsimp only at h'
        rwa [hcomp] at h'
      · rw [card_map, hScard]
  apply le_antisymm
  · refine Finset.sup_le fun x _ ↦ ?_
    rw [hAt]
    exact certificateComplexityAt_le_certificateComplexity f (x ∘ e.symm)
  · refine Finset.sup_le fun y _ ↦ ?_
    have hy : y = (y ∘ e) ∘ e.symm := by funext i; simp
    rw [hy, ← hAt (y ∘ e)]
    exact certificateComplexityAt_le_certificateComplexity _ (y ∘ e)

end Equivariance

/-! ## Generalized Rubinstein Base Function $g_{b,n}$ and Disjunction $f_{b,n,r}$ -/

/-- The indicator bit-string with `true` on block `j` (of size `b`) and `false` elsewhere. -/
@[expose] def rubinsteinBlockInput (b n : ℕ) (j : Fin n) : BitString (n * b) :=
  fun idx ↦ decide ((finProdFinEquiv.symm idx).1 = j)

@[simp] theorem rubinsteinBlockInput_apply (b n : ℕ) (j j' : Fin n) (i : Fin b) :
    rubinsteinBlockInput b n j (finProdFinEquiv (j', i)) = decide (j' = j) := by
  simp [rubinsteinBlockInput]

/-- Distinct blocks yield distinct indicator inputs whenever `1 ≤ b`. -/
theorem rubinsteinBlockInput_injective {b n : ℕ} (hb : 1 ≤ b) :
    Function.Injective (rubinsteinBlockInput b n) := by
  intro j₁ j₂ h
  have := congrFun h (finProdFinEquiv (j₁, ⟨0, hb⟩))
  simpa using this

/-- Generalized Rubinstein base function $g_{b,n}$ on $n \cdot b$ variables divided into `n` blocks
of `b` variables each (Appendix B, eq. (3) of `arXiv:2602.01042`): accepts iff some block is all
`true` and all coordinates outside that block are `false`. -/
@[expose] def rubinsteinBase (b n : ℕ) (x : BitString (n * b)) : Bool :=
  decide (∃ j : Fin n,
    (∀ i : Fin b, x (finProdFinEquiv (j, i)) = true) ∧
    (∀ j' : Fin n, j' ≠ j → ∀ i : Fin b, x (finProdFinEquiv (j', i)) = false))

/-- `rubinsteinBase b n` accepts `x` iff `x` equals some block indicator input. -/
theorem rubinsteinBase_eq_true_iff {b n : ℕ} {x : BitString (n * b)} :
    rubinsteinBase b n x = true ↔ ∃ j : Fin n, x = rubinsteinBlockInput b n j := by
  simp only [rubinsteinBase, decide_eq_true_iff]
  constructor
  · rintro ⟨j, hj, hout⟩
    refine ⟨j, funext fun idx ↦ ?_⟩
    obtain ⟨⟨j', i⟩, rfl⟩ := finProdFinEquiv.surjective idx
    rw [rubinsteinBlockInput_apply]
    by_cases hjj : j' = j
    · subst hjj; simp [hj i]
    · simp [hjj, hout j' hjj i]
  · rintro ⟨j, rfl⟩
    refine ⟨j, fun i ↦ by simp, fun j' hj' i ↦ by simp [hj']⟩

/-- **Observation 3.2** (generalized to $g_{b,n}$, `obs:0cert_mod_Rub`): `g_{b,n}(x) = 0` iff either
every block contains a `0`, or two distinct blocks each contain a `1`. -/
theorem rubinsteinBase_eq_false_iff {b n : ℕ} (hb : 1 ≤ b) {x : BitString (n * b)} :
    rubinsteinBase b n x = false ↔
      (∀ j : Fin n, ∃ i : Fin b, x (finProdFinEquiv (j, i)) = false) ∨
      (∃ j₁ j₂ : Fin n, j₁ ≠ j₂ ∧
        (∃ i₁ : Fin b, x (finProdFinEquiv (j₁, i₁)) = true) ∧
        (∃ i₂ : Fin b, x (finProdFinEquiv (j₂, i₂)) = true)) := by
  rw [← Bool.not_eq_true, rubinsteinBase_eq_true_iff]
  constructor
  · intro h
    by_cases h1 : ∀ j : Fin n, ∃ i : Fin b, x (finProdFinEquiv (j, i)) = false
    · exact Or.inl h1
    · right
      push Not at h1
      obtain ⟨j₁, hj₁⟩ := h1
      have hj₁' : ∀ i : Fin b, x (finProdFinEquiv (j₁, i)) = true := fun i ↦ by
        cases hx : x (finProdFinEquiv (j₁, i))
        · exact absurd hx (hj₁ i)
        · rfl
      have hne : x ≠ rubinsteinBlockInput b n j₁ := fun heq ↦ h ⟨j₁, heq⟩
      have hex : ∃ idx, x idx ≠ rubinsteinBlockInput b n j₁ idx := by
        by_contra hall
        push Not at hall
        exact hne (funext hall)
      obtain ⟨idx, hidx⟩ := hex
      obtain ⟨⟨j₂, i₂⟩, rfl⟩ := finProdFinEquiv.surjective idx
      by_cases hjj : j₂ = j₁
      · subst hjj
        simp [hj₁' i₂] at hidx
      · refine ⟨j₁, j₂, Ne.symm hjj, ⟨⟨0, hb⟩, hj₁' ⟨0, hb⟩⟩, ⟨i₂, ?_⟩⟩
        rw [rubinsteinBlockInput_apply, decide_eq_false hjj] at hidx
        cases hx : x (finProdFinEquiv (j₂, i₂))
        · exact absurd hx hidx
        · rfl
  · rintro (h1 | ⟨j₁, j₂, hne, ⟨i₁, hi₁⟩, ⟨i₂, hi₂⟩⟩) ⟨j, rfl⟩
    · obtain ⟨i, hi⟩ := h1 j
      simp at hi
    · simp only [rubinsteinBlockInput_apply, decide_eq_true_eq] at hi₁ hi₂
      exact hne (hi₁.trans hi₂.symm)

/-! ### Exact Sensitivity, Block Sensitivity, and Certificate Complexity of $g_{b,n}$ -/

/-- Every coordinate is sensitive at every accepting input of `rubinsteinBase b n` (`b ≥ 1`). -/
theorem isSensitiveCoord_rubinsteinBase_of_true {b n : ℕ} (hb : 1 ≤ b)
    {x : BitString (n * b)} (hx : rubinsteinBase b n x = true) (idx : Fin (n * b)) :
    IsSensitiveCoord (rubinsteinBase b n) x idx := by
  obtain ⟨j, rfl⟩ := rubinsteinBase_eq_true_iff.mp hx
  obtain ⟨⟨j', i'⟩, rfl⟩ := finProdFinEquiv.surjective idx
  rw [isSensitiveCoord_iff, rubinsteinBase_eq_true_iff.mpr ⟨j, rfl⟩]
  intro h
  obtain ⟨j₂, hj₂⟩ := rubinsteinBase_eq_true_iff.mp h
  by_cases hjj : j' = j
  · subst hjj
    have h0 := congrFun hj₂ (finProdFinEquiv (j', i'))
    simp only [Function.update_self, rubinsteinBlockInput_apply, decide_true, Bool.not_true] at h0
    have hneq : j' ≠ j₂ := by
      intro heq; subst heq; simp at h0
    have h1 := congrFun hj₂ (finProdFinEquiv (j₂, ⟨0, hb⟩))
    have hne_idx : finProdFinEquiv (j₂, ⟨0, hb⟩) ≠ finProdFinEquiv (j', i') := by
      intro heq
      exact hneq (congrArg Prod.fst (finProdFinEquiv.injective heq)).symm
    rw [Function.update_of_ne hne_idx, rubinsteinBlockInput_apply, rubinsteinBlockInput_apply,
      decide_eq_false hneq.symm] at h1
    simp at h1
  · have h1 := congrFun hj₂ (finProdFinEquiv (j', i'))
    simp only [Function.update_self, rubinsteinBlockInput_apply, decide_eq_false hjj,
      Bool.not_false] at h1
    have hj₂_eq : j' = j₂ := by
      simpa using h1.symm
    subst hj₂_eq
    have h2 := congrFun hj₂ (finProdFinEquiv (j, ⟨0, hb⟩))
    have hne_idx : finProdFinEquiv (j, ⟨0, hb⟩) ≠ finProdFinEquiv (j', i') := by
      intro heq
      exact hjj (congrArg Prod.fst (finProdFinEquiv.injective heq)).symm
    rw [Function.update_of_ne hne_idx, rubinsteinBlockInput_apply, rubinsteinBlockInput_apply,
      decide_eq_false (Ne.symm hjj)] at h2
    simp at h2

/-- At every accepting input of `rubinsteinBase b n` (`b ≥ 1`), `s = bs = C = n * b`. -/
theorem sensitivityAt_rubinsteinBase_of_true {b n : ℕ} (hb : 1 ≤ b)
    {x : BitString (n * b)} (hx : rubinsteinBase b n x = true) :
    sensitivityAt (rubinsteinBase b n) x = n * b := by
  apply le_antisymm (sensitivityAt_le_card _ _)
  have hcard := card_le_sensitivityAt (f := rubinsteinBase b n) (x := x) (S := Finset.univ)
    fun idx _ ↦ isSensitiveCoord_rubinsteinBase_of_true hb hx idx
  simpa using hcard

theorem certificateComplexityFor_rubinsteinBase_true {b n : ℕ} (hb : 1 ≤ b) (hn : 1 ≤ n) :
    certificateComplexityFor (rubinsteinBase b n) true = n * b := by
  apply le_antisymm
  · refine Finset.sup_le fun x _ ↦ certificateComplexityAt_le_card _ _
  · let x := rubinsteinBlockInput b n ⟨0, hn⟩
    have hx : rubinsteinBase b n x = true := rubinsteinBase_eq_true_iff.mpr ⟨⟨0, hn⟩, rfl⟩
    calc n * b = sensitivityAt (rubinsteinBase b n) x :=
          (sensitivityAt_rubinsteinBase_of_true hb hx).symm
      _ ≤ blockSensitivityAt (rubinsteinBase b n) x := sensitivityAt_le_blockSensitivityAt _ _
      _ ≤ certificateComplexityAt (rubinsteinBase b n) x :=
          blockSensitivityAt_le_certificateComplexityAt _ _
      _ ≤ certificateComplexityFor (rubinsteinBase b n) true :=
          certificateComplexityAt_le_certificateComplexityFor hx

theorem blockSensitivityFor_rubinsteinBase_true {b n : ℕ} (hb : 1 ≤ b) (hn : 1 ≤ n) :
    blockSensitivityFor (rubinsteinBase b n) true = n * b := by
  apply le_antisymm
  · refine Finset.sup_le fun x _ ↦ blockSensitivityAt_le_card _ _
  · let x := rubinsteinBlockInput b n ⟨0, hn⟩
    have hx : rubinsteinBase b n x = true := rubinsteinBase_eq_true_iff.mpr ⟨⟨0, hn⟩, rfl⟩
    calc n * b = sensitivityAt (rubinsteinBase b n) x :=
          (sensitivityAt_rubinsteinBase_of_true hb hx).symm
      _ ≤ blockSensitivityAt (rubinsteinBase b n) x := sensitivityAt_le_blockSensitivityAt _ _
      _ ≤ blockSensitivityFor (rubinsteinBase b n) true :=
          blockSensitivityAt_le_blockSensitivityFor hx

theorem sensitivityFor_rubinsteinBase_true {b n : ℕ} (hb : 1 ≤ b) (hn : 1 ≤ n) :
    sensitivityFor (rubinsteinBase b n) true = n * b := by
  apply le_antisymm
  · refine Finset.sup_le fun x _ ↦ sensitivityAt_le_card _ _
  · let x := rubinsteinBlockInput b n ⟨0, hn⟩
    have hx : rubinsteinBase b n x = true := rubinsteinBase_eq_true_iff.mpr ⟨⟨0, hn⟩, rfl⟩
    calc n * b = sensitivityAt (rubinsteinBase b n) x :=
          (sensitivityAt_rubinsteinBase_of_true hb hx).symm
      _ ≤ sensitivityFor (rubinsteinBase b n) true :=
          sensitivityAt_le_sensitivityFor hx

/-- At the all-`false` input, `rubinsteinBase b n` has `bs ≥ n` (`b ≥ 1`). -/
theorem le_blockSensitivityAt_rubinsteinBase_zero {b n : ℕ} (hb : 1 ≤ b) :
    n ≤ blockSensitivityAt (rubinsteinBase b n) (fun _ ↦ false) := by
  let B : Fin n → Block (n * b) :=
    fun j ↦ Finset.univ.image (fun i : Fin b ↦ finProdFinEquiv (j, i))
  have hBinj : Function.Injective B := by
    intro j₁ j₂ h
    have hmem : finProdFinEquiv (j₁, ⟨0, hb⟩) ∈ B j₁ :=
      mem_image.mpr ⟨⟨0, hb⟩, mem_univ _, rfl⟩
    rw [h] at hmem
    obtain ⟨i₂, -, heq⟩ := mem_image.mp hmem
    exact (congrArg Prod.fst (finProdFinEquiv.injective heq)).symm
  have hF : IsSensitiveFamily (rubinsteinBase b n) (fun _ ↦ false) (Finset.univ.image B) := by
    refine ⟨fun C hC ↦ ?_, ?_⟩
    · obtain ⟨j, -, rfl⟩ := mem_image.mp hC
      have hflip : flipBlock (B j) (fun _ ↦ false) = rubinsteinBlockInput b n j := by
        funext idx
        obtain ⟨⟨j', i'⟩, rfl⟩ := finProdFinEquiv.surjective idx
        by_cases hjj : j' = j
        · subst hjj
          have hmem : finProdFinEquiv (j', i') ∈ B j' := mem_image.mpr ⟨i', mem_univ _, rfl⟩
          simp [hmem]
        · have hnot : finProdFinEquiv (j', i') ∉ B j := by
            intro hmem
            obtain ⟨i, -, heq⟩ := mem_image.mp hmem
            exact hjj (congrArg Prod.fst (finProdFinEquiv.injective heq)).symm
          simp [hnot, hjj]
      have h0 : rubinsteinBase b n (fun _ ↦ false) = false := by
        rw [rubinsteinBase_eq_false_iff hb]
        exact Or.inl fun j' ↦ ⟨⟨0, hb⟩, rfl⟩
      rw [isSensitiveBlock_iff, hflip, rubinsteinBase_eq_true_iff.mpr ⟨j, rfl⟩, h0]
      decide
    · intro C₁ hC₁ C₂ hC₂ hne
      obtain ⟨j₁, -, rfl⟩ := mem_image.mp hC₁
      obtain ⟨j₂, -, rfl⟩ := mem_image.mp hC₂
      have hjne : j₁ ≠ j₂ := fun h ↦ hne (by rw [h])
      refine disjoint_left.mpr fun idx h₁ h₂ ↦ ?_
      obtain ⟨i₁, -, rfl⟩ := mem_image.mp h₁
      obtain ⟨i₂, -, heq⟩ := mem_image.mp h₂
      exact hjne (congrArg Prod.fst (finProdFinEquiv.injective heq)).symm
  have hcard := card_le_blockSensitivityAt hF
  simpa [Finset.card_image_of_injective _ hBinj] using hcard

/-- Exact `0`-certificate complexity of `rubinsteinBase b n` is `n` for all `b, n ≥ 1`. -/
theorem certificateComplexityFor_rubinsteinBase_false {b n : ℕ} (hb : 1 ≤ b) :
    certificateComplexityFor (rubinsteinBase b n) false = n := by
  apply le_antisymm
  · refine Finset.sup_le fun x hx ↦ ?_
    have hxf : rubinsteinBase b n x = false := (mem_filter.mp hx).2
    rcases (rubinsteinBase_eq_false_iff hb).mp hxf with h1 | ⟨j₁, j₂, hne, ⟨i₁, hi₁⟩, ⟨i₂, hi₂⟩⟩
    · choose f hf using h1
      let S : Finset (Fin (n * b)) := Finset.univ.image (fun j ↦ finProdFinEquiv (j, f j))
      refine (certificateComplexityAt_le (S := S) fun y hy ↦ ?_).trans ?_
      · rw [hxf, rubinsteinBase_eq_false_iff hb]
        exact Or.inl fun j ↦ ⟨f j, (hy _ (mem_image.mpr ⟨j, mem_univ _, rfl⟩)).trans (hf j)⟩
      · exact Finset.card_image_le.trans (by simp)
    · let S : Finset (Fin (n * b)) :=
        {finProdFinEquiv (j₁, i₁), finProdFinEquiv (j₂, i₂)}
      refine (certificateComplexityAt_le (S := S) fun y hy ↦ ?_).trans ?_
      · rw [hxf, rubinsteinBase_eq_false_iff hb]
        refine Or.inr ⟨j₁, j₂, hne, ⟨i₁, ?_⟩, ⟨i₂, ?_⟩⟩
        · exact (hy _ (by simp [S])).trans hi₁
        · exact (hy _ (by simp [S])).trans hi₂
      · have hn2 : 2 ≤ n := by
          by_contra hlt
          have hsub : Subsingleton (Fin n) := ⟨fun a b ↦ Fin.ext (by omega)⟩
          exact hne (Subsingleton.elim j₁ j₂)
        exact (Finset.card_le_two).trans hn2
  · have h0 : rubinsteinBase b n (fun _ ↦ false) = false := by
      rw [rubinsteinBase_eq_false_iff hb]
      exact Or.inl fun j ↦ ⟨⟨0, hb⟩, rfl⟩
    exact (le_blockSensitivityAt_rubinsteinBase_zero hb).trans
      ((blockSensitivityAt_le_certificateComplexityAt _ _).trans
        (certificateComplexityAt_le_certificateComplexityFor h0))

/-- Exact `0`-block sensitivity of `rubinsteinBase b n` is `n` for all `b ≥ 1`. -/
theorem blockSensitivityFor_rubinsteinBase_false {b n : ℕ} (hb : 1 ≤ b) :
    blockSensitivityFor (rubinsteinBase b n) false = n := by
  apply le_antisymm
  · refine Finset.sup_le fun x hx ↦ ?_
    have hxf : rubinsteinBase b n x = false := (mem_filter.mp hx).2
    exact (blockSensitivityAt_le_certificateComplexityAt _ _).trans
      ((certificateComplexityAt_le_certificateComplexityFor hxf).trans_eq
        (certificateComplexityFor_rubinsteinBase_false hb))
  · have h0 : rubinsteinBase b n (fun _ ↦ false) = false := by
      rw [rubinsteinBase_eq_false_iff hb]
      exact Or.inl fun j ↦ ⟨⟨0, hb⟩, rfl⟩
    exact (le_blockSensitivityAt_rubinsteinBase_zero hb).trans
      (blockSensitivityAt_le_blockSensitivityFor h0)

/-- `0`-sensitivity of `rubinsteinBase b n` is at most `1` whenever `2 ≤ b ∨ n ≤ 1`. -/
theorem sensitivityFor_rubinsteinBase_false_le_one {b n : ℕ} (hbn : 2 ≤ b ∨ n ≤ 1) :
    sensitivityFor (rubinsteinBase b n) false ≤ 1 := by
  refine Finset.sup_le fun x hx ↦ ?_
  have hxf : rubinsteinBase b n x = false := (mem_filter.mp hx).2
  refine Finset.card_le_one.mpr fun idx₁ h₁ idx₂ h₂ ↦ ?_
  simp only [mem_sensitiveCoords, isSensitiveCoord_iff, hxf, ne_eq] at h₁ h₂
  obtain ⟨j₁, hj₁⟩ := rubinsteinBase_eq_true_iff.mp (Bool.eq_true_of_not_eq_false h₁)
  obtain ⟨j₂, hj₂⟩ := rubinsteinBase_eq_true_iff.mp (Bool.eq_true_of_not_eq_false h₂)
  by_contra hne
  by_cases hjeq : j₁ = j₂
  · subst hjeq
    have hsame : Function.update x idx₁ (!x idx₁) = Function.update x idx₂ (!x idx₂) :=
      hj₁.trans hj₂.symm
    have heval := congrFun hsame idx₁
    simp [Function.update_of_ne hne] at heval
  · rcases hbn with hb2 | hn1
    · -- In block `j₁` (of size `b ≥ 2`), `rubinsteinBlockInput b n j₁` is `true` while
      -- `rubinsteinBlockInput b n j₂` is `false`; similarly in block `j₂` (of size `b ≥ 2`).
      -- Thus `j₁` and `j₂` differ on `2 * b ≥ 4` coordinates, whereas two single-bit updates
      -- of `x` differ on at most `2` coordinates.
      let D : Finset (Fin (n * b)) :=
        Finset.univ.filter fun k ↦
          rubinsteinBlockInput b n j₁ k ≠ rubinsteinBlockInput b n j₂ k
      have hDsub : D ⊆ {idx₁, idx₂} := fun k hk ↦ by
        simp only [D, mem_filter, mem_univ, true_and] at hk
        by_contra hnot
        simp only [mem_insert, mem_singleton, not_or] at hnot
        have hk1 : rubinsteinBlockInput b n j₁ k = x k := by
          rw [← hj₁, Function.update_of_ne hnot.1]
        have hk2 : rubinsteinBlockInput b n j₂ k = x k := by
          rw [← hj₂, Function.update_of_ne hnot.2]
        exact hk (hk1.trans hk2.symm)
      have hDle : D.card ≤ 2 := (Finset.card_le_card hDsub).trans Finset.card_le_two
      let B₁ : Finset (Fin (n * b)) := Finset.univ.image fun i : Fin b ↦ finProdFinEquiv (j₁, i)
      let B₂ : Finset (Fin (n * b)) := Finset.univ.image fun i : Fin b ↦ finProdFinEquiv (j₂, i)
      have hdisj : Disjoint B₁ B₂ := disjoint_left.mpr fun k h₁ h₂ ↦ by
        obtain ⟨i₁, -, rfl⟩ := mem_image.mp h₁
        obtain ⟨i₂, -, heq⟩ := mem_image.mp h₂
        exact hjeq (congrArg Prod.fst (finProdFinEquiv.injective heq)).symm
      have hsub1 : B₁ ⊆ D := fun k hk ↦ by
        obtain ⟨i, -, rfl⟩ := mem_image.mp hk
        simp [D, hjeq]
      have hsub2 : B₂ ⊆ D := fun k hk ↦ by
        obtain ⟨i, -, rfl⟩ := mem_image.mp hk
        simp [D, Ne.symm hjeq]
      have hB1 : B₁.card = b := by
        rw [Finset.card_image_of_injective _ (fun _ _ h ↦
          congrArg Prod.snd (finProdFinEquiv.injective h))]
        simp
      have hB2 : B₂.card = b := by
        rw [Finset.card_image_of_injective _ (fun _ _ h ↦
          congrArg Prod.snd (finProdFinEquiv.injective h))]
        simp
      have hge : 2 * b ≤ D.card := by
        have := Finset.card_le_card (Finset.union_subset hsub1 hsub2)
        rw [Finset.card_union_of_disjoint hdisj, hB1, hB2] at this
        omega
      omega
    · have : j₁ = j₂ := Fin.ext (by omega)
      exact hjeq this

/-! ### Restriction Bounds on $g_{b,n}$ (Observation 3.3, Lemma A.1, Observation B.1) -/

/-- A block `j : Fin n` is viable under restriction `ρ` if `ρ` is compatible with the indicator
input `rubinsteinBlockInput b n j`. -/
private def IsViableBlock {b n : ℕ} (ρ : PartialAssignment (Fin (n * b))) (j : Fin n) : Prop :=
  ρ.Agrees (rubinsteinBlockInput b n j)

private instance {b n : ℕ} (ρ : PartialAssignment (Fin (n * b))) :
    DecidablePred (IsViableBlock ρ) :=
  fun j ↦ inferInstanceAs (Decidable (ρ.Agrees (rubinsteinBlockInput b n j)))

/-- Under a restriction `ρ`, `g_{b,n}(ρ.fill x) = true` iff `ρ.fill x` is a viable block input. -/
private theorem rubinsteinBase_fill_eq_true_iff {b n : ℕ}
    (ρ : PartialAssignment (Fin (n * b))) (x : BitString (n * b)) :
    rubinsteinBase b n (ρ.fill x) = true ↔
      ∃ j : Fin n, IsViableBlock ρ j ∧ ρ.fill x = rubinsteinBlockInput b n j := by
  rw [rubinsteinBase_eq_true_iff]
  constructor
  · rintro ⟨j, hj⟩
    refine ⟨j, ?_, hj⟩
    rw [IsViableBlock, ← hj]
    exact PartialAssignment.agrees_fill ρ x
  · rintro ⟨j, _, hj⟩
    exact ⟨j, hj⟩

/-- When `ρ` assigns no `true` bits, every viable block consists entirely of free variables, so
the number of viable blocks is at most `ρ.free.card / b`. -/
private theorem card_viable_le_div {b n : ℕ} (hb : 1 ≤ b)
    (ρ : PartialAssignment (Fin (n * b))) (hno1 : ∀ idx, ρ idx ≠ some true) :
    (Finset.univ.filter (IsViableBlock ρ)).card ≤ ρ.free.card / b := by
  let V := Finset.univ.filter (IsViableBlock ρ)
  have hmul : V.card * b ≤ ρ.free.card := by
    let emb : Fin n × Fin b ↪ Fin (n * b) := finProdFinEquiv.toEmbedding
    have hsub : (V ×ˢ (Finset.univ : Finset (Fin b))).map emb ⊆ ρ.free := by
      intro idx hidx
      obtain ⟨⟨j, i⟩, hmem, rfl⟩ := mem_map.mp hidx
      have hj : IsViableBlock ρ j := (mem_filter.mp (mem_product.mp hmem).1).2
      rw [PartialAssignment.mem_free]
      cases hρ : ρ (finProdFinEquiv (j, i)) with
      | none => rfl
      | some v =>
        cases v with
        | true => exact absurd hρ (hno1 _)
        | false =>
          have := hj (finProdFinEquiv (j, i)) false hρ
          simp at this
    have hcard := Finset.card_le_card hsub
    simpa [card_map, card_product] using hcard
  exact (Nat.le_div_iff_mul_le hb).mpr hmul

/-- **Observation B.1 / Lemma A.1** (`obs:bs_gen_partial`, `obs:bs_partial`): for any restriction
`ρ` on $g_{b,n}$ ($b \ge 1$), $\mathsf{bs}_0((g_{b,n})_\rho) \le \max(1, |\rho.\mathrm{free}|/b)$.
-/
theorem blockSensitivityFor_rubinsteinBase_restrict_false_le {b n : ℕ} (hb : 1 ≤ b)
    (ρ : PartialAssignment (Fin (n * b))) :
    blockSensitivityFor (rubinsteinBase b n ∘ ρ.fill) false ≤ max 1 (ρ.free.card / b) := by
  refine Finset.sup_le fun x hx ↦ ?_
  have hxf : rubinsteinBase b n (ρ.fill x) = false := (mem_filter.mp hx).2
  refine Finset.sup_le fun F hF ↦ ?_
  rw [mem_sensitiveFamilies] at hF
  -- Key uniqueness fact: for every sensitive block `B ∈ F`, `B ∩ ρ.free` is nonempty and equals
  -- the exact set of free coordinates where `x` differs from the unique target block `j_B`.
  have hB_target : ∀ B ∈ F, ∃ j : Fin n, IsViableBlock ρ j ∧
      (B ∩ ρ.free).Nonempty ∧
      B ∩ ρ.free = ρ.free.filter (fun idx ↦ x idx ≠ rubinsteinBlockInput b n j idx) := by
    intro B hB
    have hsens : rubinsteinBase b n (ρ.fill (flipBlock B x)) = true := by
      have h1 := hF.1 B hB
      simp only [isSensitiveBlock_iff, Function.comp_apply, hxf, ne_eq] at h1
      exact Bool.eq_true_of_not_eq_false h1
    obtain ⟨j, hviable, hfill⟩ := (rubinsteinBase_fill_eq_true_iff ρ _).mp hsens
    have heq : B ∩ ρ.free = ρ.free.filter (fun idx ↦ x idx ≠ rubinsteinBlockInput b n j idx) := by
      ext idx
      simp only [mem_inter, mem_filter]
      by_cases hfree : idx ∈ ρ.free
      · have hnone : ρ idx = none := PartialAssignment.mem_free.mp hfree
        have hval := congrFun hfill idx
        rw [PartialAssignment.fill_of_eq_none hnone] at hval
        by_cases hmem : idx ∈ B
        · rw [flipBlock_apply_of_mem hmem] at hval
          simp only [hmem, hfree, true_and, true_iff]
          intro hsame
          rw [hsame] at hval
          cases rubinsteinBlockInput b n j idx <;> simp at hval
        · rw [flipBlock_apply_of_notMem hmem] at hval
          simp [hmem, hfree, hval]
      · simp [hfree]
    have hne : (B ∩ ρ.free).Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have hsame : ρ.fill (flipBlock B x) = ρ.fill x := by
        funext idx
        cases hρ : ρ idx with
        | some v => simp [PartialAssignment.fill_of_eq_some hρ]
        | none =>
          have hnotB : idx ∉ B := fun hBmem ↦ by
            have : idx ∈ B ∩ ρ.free := mem_inter.mpr ⟨hBmem, PartialAssignment.mem_free.mpr hρ⟩
            rw [hemp] at this
            exact Finset.notMem_empty idx this
          simp [PartialAssignment.fill_of_eq_none hρ, flipBlock_apply_of_notMem hnotB]
      rw [hsame, hxf] at hsens
      exact Bool.false_ne_true hsens
    exact ⟨j, hviable, hne, heq⟩
  by_cases hhas1 : ∃ idx, ρ idx = some true
  · obtain ⟨idx, hidx⟩ := hhas1
    obtain ⟨⟨j₀, i₀⟩, rfl⟩ := finProdFinEquiv.surjective idx
    have hF1 : F.card ≤ 1 := Finset.card_le_one.mpr fun B₁ hB₁ B₂ hB₂ ↦ by
      obtain ⟨j₁, hv₁, hne₁, heq₁⟩ := hB_target B₁ hB₁
      obtain ⟨j₂, hv₂, _, heq₂⟩ := hB_target B₂ hB₂
      have hj₁ : j₁ = j₀ := by
        have h := hv₁ _ true hidx
        simpa [eq_comm] using h
      have hj₂ : j₂ = j₀ := by
        have h := hv₂ _ true hidx
        simpa [eq_comm] using h
      subst hj₁; subst hj₂
      by_contra hne
      obtain ⟨k, hk⟩ := hne₁
      have hk₂ : k ∈ B₂ ∩ ρ.free := heq₂ ▸ (heq₁ ▸ hk)
      exact disjoint_left.mp (hF.2 hB₁ hB₂ hne) (mem_inter.mp hk).1 (mem_inter.mp hk₂).1
    exact hF1.trans (le_max_left _ _)
  · push Not at hhas1
    let V := Finset.univ.filter (IsViableBlock ρ)
    have hF_le_V : F.card ≤ V.card := by
      by_cases hFe : F = ∅
      · simp [hFe]
      obtain ⟨B₀, hB₀⟩ := Finset.nonempty_iff_ne_empty.mpr hFe
      obtain ⟨j₀, hv₀, _, _⟩ := hB_target B₀ hB₀
      have hsub : ∀ B ∈ F, ∃ j ∈ V,
          (B ∩ ρ.free).Nonempty ∧
          B ∩ ρ.free = ρ.free.filter (fun idx ↦ x idx ≠ rubinsteinBlockInput b n j idx) := by
        intro B hB
        obtain ⟨j, hv, hne, heq⟩ := hB_target B hB
        exact ⟨j, mem_filter.mpr ⟨mem_univ _, hv⟩, hne, heq⟩
      choose f hfV hfne hfeq using hsub
      refine Finset.card_le_card_of_injOn (fun B ↦ if hB : B ∈ F then f B hB else j₀) ?_ ?_
      · intro B hB
        have hBF : B ∈ F := Finset.mem_coe.mp hB
        simp only [Finset.mem_coe, dite_eq_left hBF]
        exact hfV B hBF
      · intro B₁ hB₁ B₂ hB₂ hfeq'
        have hBF₁ : B₁ ∈ F := Finset.mem_coe.mp hB₁
        have hBF₂ : B₂ ∈ F := Finset.mem_coe.mp hB₂
        simp only [dite_eq_left hBF₁, dite_eq_left hBF₂] at hfeq'
        by_contra hne
        obtain ⟨k, hk⟩ := hfne B₁ hBF₁
        have hk₂ : k ∈ B₂ ∩ ρ.free := by
          rw [hfeq B₂ hBF₂, ← hfeq', ← hfeq B₁ hBF₁]
          exact hk
        exact disjoint_left.mp (hF.2 hBF₁ hBF₂ hne) (mem_inter.mp hk).1 (mem_inter.mp hk₂).1
    exact (hF_le_V.trans (card_viable_le_div hb ρ hhas1)).trans (le_max_right _ _)

/-- **Observation 3.3** (generalized to $g_{b,n}$, `obs:cc_partial`): for any restriction `ρ` on
$g_{b,n}$ ($b \ge 1$), $\mathsf{C}_0((g_{b,n})_\rho) \le \max(2, |\rho.\mathrm{free}| / b)$. -/
theorem certificateComplexityFor_rubinsteinBase_restrict_false_le {b n : ℕ} (hb : 1 ≤ b)
    (ρ : PartialAssignment (Fin (n * b))) :
    certificateComplexityFor (rubinsteinBase b n ∘ ρ.fill) false ≤ max 2 (ρ.free.card / b) := by
  refine Finset.sup_le fun x hx ↦ ?_
  have hxf : rubinsteinBase b n (ρ.fill x) = false := (mem_filter.mp hx).2
  by_cases hhas1 : ∃ idx, ρ idx = some true
  · obtain ⟨idx, hidx⟩ := hhas1
    obtain ⟨⟨j₀, i₀⟩, rfl⟩ := finProdFinEquiv.surjective idx
    have huniq : ∀ j, IsViableBlock ρ j → j = j₀ := fun j hv ↦ by
      have h := hv _ true hidx
      simpa [eq_comm] using h
    by_cases hv0 : IsViableBlock ρ j₀
    · have hne : ρ.fill x ≠ rubinsteinBlockInput b n j₀ := fun heq ↦ by
        have ht : rubinsteinBase b n (ρ.fill x) = true :=
          rubinsteinBase_eq_true_iff.mpr ⟨j₀, heq⟩
        rw [hxf] at ht
        exact Bool.false_ne_true ht
      have hex : ∃ k, ρ.fill x k ≠ rubinsteinBlockInput b n j₀ k := by
        by_contra hall; push Not at hall; exact hne (funext hall)
      obtain ⟨k, hk⟩ := hex
      refine (certificateComplexityAt_le (S := {k}) fun y hy ↦ ?_).trans ?_
      · simp only [Function.comp_apply, hxf]
        rw [← Bool.not_eq_true, rubinsteinBase_fill_eq_true_iff]
        rintro ⟨j, hv, hfill⟩
        have hjeq := huniq j hv
        subst hjeq
        have hsame : ρ.fill y k = ρ.fill x k := by
          simp only [PartialAssignment.fill, hy k (mem_singleton_self k)]
        exact hk (hsame.symm.trans (congrFun hfill k))
      · exact (by simp : ({k} : Finset (Fin (n * b))).card ≤ 2).trans (le_max_left _ _)
    · refine (certificateComplexityAt_le (S := ∅) fun y _ ↦ ?_).trans (Nat.zero_le _)
      simp only [Function.comp_apply, hxf]
      rw [← Bool.not_eq_true, rubinsteinBase_fill_eq_true_iff]
      rintro ⟨j, hv, _⟩
      exact hv0 (huniq j hv ▸ hv)
  · push Not at hhas1
    let V := Finset.univ.filter (IsViableBlock ρ)
    by_cases hex1 : ∃ idx ∈ ρ.free, x idx = true
    · obtain ⟨idx, hfree, hx1⟩ := hex1
      obtain ⟨⟨j₀, i₀⟩, rfl⟩ := finProdFinEquiv.surjective idx
      have hfill1 : ρ.fill x (finProdFinEquiv (j₀, i₀)) = true := by
        rw [PartialAssignment.fill_of_eq_none (PartialAssignment.mem_free.mp hfree), hx1]
      by_cases hv0 : IsViableBlock ρ j₀
      · have hne : ρ.fill x ≠ rubinsteinBlockInput b n j₀ := fun heq ↦ by
          have ht : rubinsteinBase b n (ρ.fill x) = true :=
            rubinsteinBase_eq_true_iff.mpr ⟨j₀, heq⟩
          rw [hxf] at ht
          exact Bool.false_ne_true ht
        have hex : ∃ k, ρ.fill x k ≠ rubinsteinBlockInput b n j₀ k := by
          by_contra hall; push Not at hall; exact hne (funext hall)
        obtain ⟨k, hk⟩ := hex
        let S : Finset (Fin (n * b)) := {finProdFinEquiv (j₀, i₀), k}
        refine (certificateComplexityAt_le (S := S) fun y hy ↦ ?_).trans ?_
        · simp only [Function.comp_apply, hxf]
          rw [← Bool.not_eq_true, rubinsteinBase_fill_eq_true_iff]
          rintro ⟨j, _, hfill⟩
          by_cases hjj : j = j₀
          · subst hjj
            have hsame : ρ.fill y k = ρ.fill x k := by
              simp only [PartialAssignment.fill, hy k (by simp [S])]
            exact hk (hsame.symm.trans (congrFun hfill k))
          · have h1 := congrFun hfill (finProdFinEquiv (j₀, i₀))
            have hsame : ρ.fill y (finProdFinEquiv (j₀, i₀)) = true := by
              rw [PartialAssignment.fill_of_eq_none (PartialAssignment.mem_free.mp hfree),
                hy _ (by simp [S]), hx1]
            rw [hsame, rubinsteinBlockInput_apply, decide_eq_false (Ne.symm hjj)] at h1
            exact Bool.false_ne_true h1.symm
        · exact Finset.card_le_two.trans (le_max_left _ _)
      · let S : Finset (Fin (n * b)) := {finProdFinEquiv (j₀, i₀)}
        refine (certificateComplexityAt_le (S := S) fun y hy ↦ ?_).trans ?_
        · simp only [Function.comp_apply, hxf]
          rw [← Bool.not_eq_true, rubinsteinBase_fill_eq_true_iff]
          rintro ⟨j, hv, hfill⟩
          have hjj : j ≠ j₀ := fun heq ↦ hv0 (heq ▸ hv)
          have h1 := congrFun hfill (finProdFinEquiv (j₀, i₀))
          have hsame : ρ.fill y (finProdFinEquiv (j₀, i₀)) = true := by
            rw [PartialAssignment.fill_of_eq_none (PartialAssignment.mem_free.mp hfree),
              hy _ (by simp [S]), hx1]
          rw [hsame, rubinsteinBlockInput_apply, decide_eq_false (Ne.symm hjj)] at h1
          exact Bool.false_ne_true h1.symm
        · exact (by simp [S] : S.card ≤ 2).trans (le_max_left _ _)
    · push Not at hex1
      let S : Finset (Fin (n * b)) := V.image (fun j ↦ finProdFinEquiv (j, ⟨0, hb⟩))
      refine (certificateComplexityAt_le (S := S) fun y hy ↦ ?_).trans ?_
      · simp only [Function.comp_apply, hxf]
        rw [← Bool.not_eq_true, rubinsteinBase_fill_eq_true_iff]
        rintro ⟨j, hv, hfill⟩
        have hjV : j ∈ V := mem_filter.mpr ⟨mem_univ _, hv⟩
        have hmemS : finProdFinEquiv (j, ⟨0, hb⟩) ∈ S := mem_image.mpr ⟨j, hjV, rfl⟩
        have hfree : finProdFinEquiv (j, ⟨0, hb⟩) ∈ ρ.free := by
          rw [PartialAssignment.mem_free]
          cases hρ : ρ (finProdFinEquiv (j, ⟨0, hb⟩)) with
          | none => rfl
          | some v =>
            cases v with
            | true => exact absurd hρ (hhas1 _)
            | false =>
              have := hv _ false hρ
              simp at this
        have hx0 : x (finProdFinEquiv (j, ⟨0, hb⟩)) = false := by
          cases hx' : x (finProdFinEquiv (j, ⟨0, hb⟩))
          · rfl
          · exact absurd hx' (hex1 _ hfree)
        have h1 := congrFun hfill (finProdFinEquiv (j, ⟨0, hb⟩))
        rw [PartialAssignment.fill_of_eq_none (PartialAssignment.mem_free.mp hfree),
          hy _ hmemS, hx0, rubinsteinBlockInput_apply] at h1
        simp at h1
      · exact (Finset.card_image_le.trans (card_viable_le_div hb ρ hhas1)).trans (le_max_right _ _)

/-! ## Disjunction $f_{b,n,r} = \bigvee_{m \in [r]} g_{b,n}(x_m)$ -/

/-- Extract the `m`-th copy (of size `n * b`) from an input of `rubinsteinOr b n r`. -/
@[expose] def rubinsteinCopy {b n r : ℕ} (x : BitString (r * (n * b))) (m : Fin r) :
    BitString (n * b) :=
  fun idx ↦ x (finProdFinEquiv (m, idx))

/-- Extract the `m`-th copy of a restriction `ρ` on `Fin (r * (n * b))`. -/
@[expose] def restrictCopy {b n r : ℕ} (ρ : PartialAssignment (Fin (r * (n * b)))) (m : Fin r) :
    PartialAssignment (Fin (n * b)) :=
  fun idx ↦ ρ (finProdFinEquiv (m, idx))

/-- Generalized Rubinstein disjunction $f_{b,n,r} = \bigvee_{m \in [r]} g_{b,n}(x_m)$ on
$r \cdot (n \cdot b)$ variables (Appendix B of `arXiv:2602.01042`). -/
@[expose] def rubinsteinOr (b n r : ℕ) (x : BitString (r * (n * b))) : Bool :=
  decide (∃ m : Fin r, rubinsteinBase b n (rubinsteinCopy x m) = true)

theorem rubinsteinOr_eq_true_iff {b n r : ℕ} {x : BitString (r * (n * b))} :
    rubinsteinOr b n r x = true ↔ ∃ m : Fin r, rubinsteinBase b n (rubinsteinCopy x m) = true :=
  decide_eq_true_iff

theorem rubinsteinCopy_fill {b n r : ℕ} (ρ : PartialAssignment (Fin (r * (n * b))))
    (x : BitString (r * (n * b))) (m : Fin r) :
    rubinsteinCopy (ρ.fill x) m = (restrictCopy ρ m).fill (rubinsteinCopy x m) :=
  rfl

/-- The free variables of `ρ` partition across the `r` copies. -/
theorem sum_card_free_restrictCopy {b n r : ℕ} (ρ : PartialAssignment (Fin (r * (n * b)))) :
    ∑ m : Fin r, (restrictCopy ρ m).free.card = ρ.free.card := by
  have hbij : ρ.free.card = (Finset.univ.sigma fun m : Fin r ↦ (restrictCopy ρ m).free).card := by
    refine Finset.card_bij
      (fun idx _ ↦ ⟨(finProdFinEquiv.symm idx).1, (finProdFinEquiv.symm idx).2⟩) ?_ ?_ ?_
    · intro idx hidx
      simp only [mem_sigma, mem_univ, true_and, PartialAssignment.mem_free, restrictCopy,
        Prod.mk.eta, Equiv.apply_symm_apply]
      exact PartialAssignment.mem_free.mp hidx
    · intro a _ c _ h
      have h1 := congrArg Sigma.fst h
      have h2 := congrArg Sigma.snd h
      have heq : finProdFinEquiv.symm a = finProdFinEquiv.symm c := Prod.ext h1 h2
      exact finProdFinEquiv.symm.injective heq
    · intro ⟨m, idx⟩ hmem
      simp only [mem_sigma, mem_univ, true_and, PartialAssignment.mem_free, restrictCopy] at hmem
      exact ⟨finProdFinEquiv (m, idx), PartialAssignment.mem_free.mpr hmem, by simp⟩
  rw [hbij, card_sigma]

/-- Sum of floor divisions is at most the floor division of the sum. -/
theorem sum_div_le_div_sum {α : Type*} (s : Finset α) (f : α → ℕ) {b : ℕ} (hb : 1 ≤ b) :
    ∑ a ∈ s, f a / b ≤ (∑ a ∈ s, f a) / b := by
  refine (Nat.le_div_iff_mul_le hb).mpr ?_
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun a _ ↦ Nat.div_mul_le_self (f a) b

/-! ### Exact Measures of $f_{b,n,r}$ -/

/-- `C₁((f_{b,n,r})_ρ) ≤ n * b` for every restriction `ρ`. -/
theorem certificateComplexityFor_rubinsteinOr_restrict_true_le {b n r : ℕ}
    (ρ : PartialAssignment (Fin (r * (n * b)))) :
    certificateComplexityFor (rubinsteinOr b n r ∘ ρ.fill) true ≤ n * b := by
  refine Finset.sup_le fun x hx ↦ ?_
  have hxt : rubinsteinOr b n r (ρ.fill x) = true := (mem_filter.mp hx).2
  obtain ⟨m, hm⟩ := rubinsteinOr_eq_true_iff.mp hxt
  let S : Finset (Fin (r * (n * b))) :=
    Finset.univ.image (fun idx : Fin (n * b) ↦ finProdFinEquiv (m, idx))
  refine (certificateComplexityAt_le (S := S) fun y hy ↦ ?_).trans ?_
  · simp only [Function.comp_apply, hxt, rubinsteinOr_eq_true_iff]
    refine ⟨m, ?_⟩
    have hcopy : rubinsteinCopy (ρ.fill y) m = rubinsteinCopy (ρ.fill x) m := by
      funext idx
      simp only [rubinsteinCopy, PartialAssignment.fill,
        hy _ (mem_image.mpr ⟨idx, mem_univ _, rfl⟩)]
    rwa [hcopy]
  · exact Finset.card_image_le.trans (by simp)

/-- `bs₁((f_{b,n,r})_ρ) ≤ n * b` for every restriction `ρ`. -/
theorem blockSensitivityFor_rubinsteinOr_restrict_true_le {b n r : ℕ}
    (ρ : PartialAssignment (Fin (r * (n * b)))) :
    blockSensitivityFor (rubinsteinOr b n r ∘ ρ.fill) true ≤ n * b := by
  let g : BooleanFunction (r * (n * b)) := rubinsteinOr b n r ∘ ρ.fill
  refine Finset.sup_le fun x hx ↦ ?_
  have hxt : g x = true := (mem_filter.mp hx).2
  exact (blockSensitivityAt_le_certificateComplexityAt g x).trans
    ((certificateComplexityAt_le_certificateComplexityFor hxt).trans
      (certificateComplexityFor_rubinsteinOr_restrict_true_le ρ))

/-- `C₀((f_{b,n,r})_ρ) ≤ ∑ m, C₀((g_{b,n})_{ρ_m})`. -/
theorem certificateComplexityFor_rubinsteinOr_restrict_false_le_sum {b n r : ℕ}
    (ρ : PartialAssignment (Fin (r * (n * b)))) :
    certificateComplexityFor (rubinsteinOr b n r ∘ ρ.fill) false ≤
      ∑ m : Fin r,
        certificateComplexityFor (rubinsteinBase b n ∘ (restrictCopy ρ m).fill) false := by
  refine Finset.sup_le fun x hx ↦ ?_
  have hxf : rubinsteinOr b n r (ρ.fill x) = false := (mem_filter.mp hx).2
  have hcopy_f : ∀ m : Fin r, (rubinsteinBase b n ∘ (restrictCopy ρ m).fill)
      (rubinsteinCopy x m) = false := fun m ↦ by
    cases h : rubinsteinBase b n (rubinsteinCopy (ρ.fill x) m)
    · exact h
    · exfalso
      have ht : rubinsteinOr b n r (ρ.fill x) = true := rubinsteinOr_eq_true_iff.mpr ⟨m, h⟩
      rw [hxf] at ht
      exact Bool.false_ne_true ht
  have hex : ∀ m : Fin r, ∃ S : Finset (Fin (n * b)),
      IsCertificate (rubinsteinBase b n ∘ (restrictCopy ρ m).fill) (rubinsteinCopy x m) S ∧
      S.card = certificateComplexityAt (rubinsteinBase b n ∘ (restrictCopy ρ m).fill)
        (rubinsteinCopy x m) :=
    fun m ↦ exists_isCertificate_card_eq _ _
  choose Sm hSm_cert hSm_card using hex
  let S : Finset (Fin (r * (n * b))) :=
    Finset.univ.biUnion fun m : Fin r ↦ (Sm m).image (fun idx ↦ finProdFinEquiv (m, idx))
  refine (certificateComplexityAt_le (S := S) fun y hy ↦ ?_).trans ?_
  · simp only [Function.comp_apply, hxf]
    rw [← Bool.not_eq_true, rubinsteinOr_eq_true_iff]
    rintro ⟨m, hm⟩
    have hcert := hSm_cert m (rubinsteinCopy y m) fun idx hidx ↦
      hy _ (mem_biUnion.mpr ⟨m, mem_univ _, mem_image.mpr ⟨idx, hidx, rfl⟩⟩)
    rw [hcopy_f m] at hcert
    exact Bool.false_ne_true (hcert.symm.trans hm)
  · calc S.card ≤ ∑ m : Fin r, ((Sm m).image (fun idx ↦ finProdFinEquiv (m, idx))).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ m : Fin r, (Sm m).card := Finset.sum_le_sum fun m _ ↦ Finset.card_image_le
      _ = ∑ m : Fin r, certificateComplexityAt (rubinsteinBase b n ∘ (restrictCopy ρ m).fill)
            (rubinsteinCopy x m) := Finset.sum_congr rfl fun m _ ↦ hSm_card m
      _ ≤ ∑ m : Fin r, certificateComplexityFor (rubinsteinBase b n ∘ (restrictCopy ρ m).fill)
            false := Finset.sum_le_sum fun m _ ↦
              certificateComplexityAt_le_certificateComplexityFor (hcopy_f m)

/-- Direct proof of `bs₀((f_{b,n,r})_ρ) ≤ ∑ m, bs₀((g_{b,n})_{ρ_m})` (Appendix A & B). -/
theorem blockSensitivityFor_rubinsteinOr_restrict_false_le_sum {b n r : ℕ}
    (ρ : PartialAssignment (Fin (r * (n * b)))) :
    blockSensitivityFor (rubinsteinOr b n r ∘ ρ.fill) false ≤
      ∑ m : Fin r, blockSensitivityFor (rubinsteinBase b n ∘ (restrictCopy ρ m).fill) false := by
  refine Finset.sup_le fun x hx ↦ ?_
  have hxf : rubinsteinOr b n r (ρ.fill x) = false := (mem_filter.mp hx).2
  have hcopy_f : ∀ m : Fin r, (rubinsteinBase b n ∘ (restrictCopy ρ m).fill)
      (rubinsteinCopy x m) = false := fun m ↦ by
    cases h : rubinsteinBase b n (rubinsteinCopy (ρ.fill x) m)
    · exact h
    · exfalso
      have ht : rubinsteinOr b n r (ρ.fill x) = true := rubinsteinOr_eq_true_iff.mpr ⟨m, h⟩
      rw [hxf] at ht
      exact Bool.false_ne_true ht
  refine Finset.sup_le fun F hF ↦ ?_
  rw [mem_sensitiveFamilies] at hF
  -- Assign each sensitive block `B ∈ F` to a copy `m(B)` that `B` flips to `true`.
  have hassign : ∀ B : Block (r * (n * b)), B ∈ F →
      ∃ m : Fin r, rubinsteinBase b n (rubinsteinCopy (ρ.fill (flipBlock B x)) m) = true := by
    intro B hB
    have hs := hF.1 B hB
    simp only [isSensitiveBlock_iff, Function.comp_apply, hxf, ne_eq, Bool.not_eq_false] at hs
    exact rubinsteinOr_eq_true_iff.mp hs
  let mOf : Block (r * (n * b)) → Option (Fin r) :=
    fun B ↦ if hB : B ∈ F then some (hassign B hB).choose else none
  let proj (m : Fin r) (B : Block (r * (n * b))) : Block (n * b) :=
    Finset.univ.filter fun idx ↦ finProdFinEquiv (m, idx) ∈ B
  have hflip_copy (m : Fin r) (B : Block (r * (n * b))) :
      rubinsteinCopy (flipBlock B x) m = flipBlock (proj m B) (rubinsteinCopy x m) := by
    funext idx
    simp only [rubinsteinCopy, flipBlock, proj, mem_filter, mem_univ, true_and]
  have hpart : F.card = ∑ m : Fin r, (F.filter fun B ↦ mOf B = some m).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun B ↦ mOf B)
      (t := Finset.univ.image some)]
    · rw [Finset.sum_image (by intro a _ c _ h; exact Option.some.inj h)]
    · intro B hB
      have hBF : B ∈ F := Finset.mem_coe.mp hB
      simp only [Finset.mem_coe, mem_image, mem_univ, true_and]
      refine ⟨(hassign B hBF).choose, ?_⟩
      simp only [mOf, hBF, ↓reduceDIte]
  rw [hpart]
  refine Finset.sum_le_sum fun m _ ↦ ?_
  let Fm := F.filter fun B ↦ mOf B = some m
  have hFm_sens : ∀ B ∈ Fm,
      IsSensitiveBlock (rubinsteinBase b n ∘ (restrictCopy ρ m).fill)
        (rubinsteinCopy x m) (proj m B) := by
    intro B hB
    have ⟨hBF, hmB⟩ := mem_filter.mp hB
    simp only [mOf, hBF, ↓reduceDIte, Option.some.injEq] at hmB
    have ht : rubinsteinBase b n (rubinsteinCopy (ρ.fill (flipBlock B x)) m) = true :=
      hmB ▸ (hassign B hBF).choose_spec
    rw [rubinsteinCopy_fill, hflip_copy] at ht
    rw [isSensitiveBlock_iff, Function.comp_apply, ht, hcopy_f m]
    decide
  have hFm_inj : Set.InjOn (proj m) (Fm : Set (Block (r * (n * b)))) := by
    intro B₁ hB₁ B₂ hB₂ heq
    have h₁ := hFm_sens B₁ hB₁
    by_contra hne
    have hne_proj : (proj m B₁).Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      rw [isSensitiveBlock_iff, hemp, flipBlock_empty] at h₁
      exact h₁ rfl
    obtain ⟨idx, hidx⟩ := hne_proj
    have hidx₂ : idx ∈ proj m B₂ := heq ▸ hidx
    have h1B : finProdFinEquiv (m, idx) ∈ B₁ := (mem_filter.mp hidx).2
    have h2B : finProdFinEquiv (m, idx) ∈ B₂ := (mem_filter.mp hidx₂).2
    exact disjoint_left.mp (hF.2 (mem_filter.mp hB₁).1 (mem_filter.mp hB₂).1 hne) h1B h2B
  have hFam : IsSensitiveFamily (rubinsteinBase b n ∘ (restrictCopy ρ m).fill)
      (rubinsteinCopy x m) (Fm.image (proj m)) := by
    refine ⟨fun C hC ↦ ?_, ?_⟩
    · obtain ⟨B, hB, rfl⟩ := mem_image.mp hC
      exact hFm_sens B hB
    · intro C₁ hC₁ C₂ hC₂ hne
      obtain ⟨B₁, hB₁, rfl⟩ := mem_image.mp hC₁
      obtain ⟨B₂, hB₂, rfl⟩ := mem_image.mp hC₂
      have hneB : B₁ ≠ B₂ := fun h ↦ hne (by rw [h])
      refine disjoint_left.mpr fun idx h₁ h₂ ↦ ?_
      exact disjoint_left.mp (hF.2 (mem_filter.mp hB₁).1 (mem_filter.mp hB₂).1 hneB)
        (mem_filter.mp h₁).2 (mem_filter.mp h₂).2
  calc Fm.card = (Fm.image (proj m)).card := (Finset.card_image_of_injOn hFm_inj).symm
    _ ≤ blockSensitivityAt (rubinsteinBase b n ∘ (restrictCopy ρ m).fill) (rubinsteinCopy x m) :=
        card_le_blockSensitivityAt hFam
    _ ≤ blockSensitivityFor (rubinsteinBase b n ∘ (restrictCopy ρ m).fill) false :=
        blockSensitivityAt_le_blockSensitivityFor (hcopy_f m)

/-- Exact `bs(f_{b,n,r}) = max (n * b) (r * n)` for `b, n, r ≥ 1`. -/
theorem blockSensitivity_rubinsteinOr {b n r : ℕ} (hb : 1 ≤ b) (hn : 1 ≤ n) (hr : 1 ≤ r) :
    blockSensitivity (rubinsteinOr b n r) = max (n * b) (r * n) := by
  have hle : blockSensitivity (rubinsteinOr b n r) ≤ max (n * b) (r * n) := by
    refine Finset.sup_le fun x _ ↦ ?_
    cases hx : rubinsteinOr b n r x with
    | true =>
      have h1 := blockSensitivityFor_rubinsteinOr_restrict_true_le (b := b) (n := n) (r := r)
        PartialAssignment.empty
      have hcomp : rubinsteinOr b n r ∘ PartialAssignment.empty.fill = rubinsteinOr b n r := rfl
      rw [hcomp] at h1
      exact ((blockSensitivityAt_le_blockSensitivityFor hx).trans h1).trans (le_max_left _ _)
    | false =>
      have h0 := blockSensitivityFor_rubinsteinOr_restrict_false_le_sum (b := b) (n := n) (r := r)
        PartialAssignment.empty
      have hcomp : rubinsteinOr b n r ∘ PartialAssignment.empty.fill = rubinsteinOr b n r := rfl
      rw [hcomp] at h0
      have hsum : ∑ m : Fin r, blockSensitivityFor
          (rubinsteinBase b n ∘ (restrictCopy PartialAssignment.empty m).fill) false = r * n := by
        have hterm (m : Fin r) : blockSensitivityFor
            (rubinsteinBase b n ∘ (restrictCopy PartialAssignment.empty m).fill) false = n := by
          have hcm : rubinsteinBase b n ∘ (restrictCopy PartialAssignment.empty m).fill =
              rubinsteinBase b n := rfl
          rw [hcm]
          exact blockSensitivityFor_rubinsteinBase_false hb
        simp [hterm]
      rw [hsum] at h0
      exact ((blockSensitivityAt_le_blockSensitivityFor hx).trans h0).trans (le_max_right _ _)
  refine le_antisymm hle (max_le ?_ ?_)
  · -- Lower bound `n * b`: one copy set to `rubinsteinBlockInput b n 0`, others all `false`.
    let x : BitString (r * (n * b)) := fun idx ↦
      let p := finProdFinEquiv.symm idx
      if p.1 = ⟨0, hr⟩ then rubinsteinBlockInput b n ⟨0, hn⟩ p.2 else false
    have hcopy0 : rubinsteinCopy x ⟨0, hr⟩ = rubinsteinBlockInput b n ⟨0, hn⟩ := by
      funext idx
      simp only [rubinsteinCopy, x, Equiv.symm_apply_apply, ↓reduceIte]
    have hcopy_ne : ∀ m : Fin r, m ≠ ⟨0, hr⟩ → rubinsteinCopy x m = fun _ ↦ false := by
      intro m hm; funext idx
      simp only [rubinsteinCopy, x, Equiv.symm_apply_apply, ite_eq_right hm]
    have hxt : rubinsteinOr b n r x = true :=
      rubinsteinOr_eq_true_iff.mpr ⟨⟨0, hr⟩, hcopy0 ▸ rubinsteinBase_eq_true_iff.mpr ⟨⟨0, hn⟩, rfl⟩⟩
    let S : Finset (Fin (r * (n * b))) :=
      Finset.univ.image fun idx : Fin (n * b) ↦ finProdFinEquiv (⟨0, hr⟩, idx)
    have hsens : ∀ i ∈ S, IsSensitiveCoord (rubinsteinOr b n r) x i := by
      intro i hi
      obtain ⟨idx, -, rfl⟩ := mem_image.mp hi
      rw [isSensitiveCoord_iff, hxt]
      intro ht
      obtain ⟨m, hm⟩ := rubinsteinOr_eq_true_iff.mp ht
      by_cases hm0 : m = ⟨0, hr⟩
      · subst hm0
        have hupd : rubinsteinCopy (Function.update x (finProdFinEquiv (⟨0, hr⟩, idx))
            (!x (finProdFinEquiv (⟨0, hr⟩, idx)))) ⟨0, hr⟩ =
            Function.update (rubinsteinBlockInput b n ⟨0, hn⟩) idx
              (!(rubinsteinBlockInput b n ⟨0, hn⟩ idx)) := by
          funext j
          by_cases hj : j = idx
          · subst hj
            simp only [rubinsteinCopy, Function.update_self, x, Equiv.symm_apply_apply, ↓reduceIte]
          · have hne : finProdFinEquiv (⟨0, hr⟩, j) ≠ finProdFinEquiv (⟨0, hr⟩, idx) :=
              fun h ↦ hj (congrArg Prod.snd (finProdFinEquiv.injective h))
            simp only [rubinsteinCopy, Function.update_of_ne hne, Function.update_of_ne hj, x,
              Equiv.symm_apply_apply, ↓reduceIte]
        rw [hupd] at hm
        have hbase := isSensitiveCoord_rubinsteinBase_of_true hb
          (rubinsteinBase_eq_true_iff.mpr ⟨⟨0, hn⟩, rfl⟩) idx
        rw [isSensitiveCoord_iff, rubinsteinBase_eq_true_iff.mpr ⟨⟨0, hn⟩, rfl⟩] at hbase
        exact hbase hm
      · have hupd : rubinsteinCopy (Function.update x (finProdFinEquiv (⟨0, hr⟩, idx))
            (!x (finProdFinEquiv (⟨0, hr⟩, idx)))) m = fun _ ↦ false := by
          funext j
          have hne : finProdFinEquiv (m, j) ≠ finProdFinEquiv (⟨0, hr⟩, idx) :=
            fun h ↦ hm0 (congrArg Prod.fst (finProdFinEquiv.injective h))
          simp only [rubinsteinCopy, Function.update_of_ne hne, x, Equiv.symm_apply_apply,
            ite_eq_right hm0]
        rw [hupd] at hm
        have h0 : rubinsteinBase b n (fun _ ↦ false) = false :=
          (rubinsteinBase_eq_false_iff hb).mpr (Or.inl fun j ↦ ⟨⟨0, hb⟩, rfl⟩)
        rw [h0] at hm
        exact Bool.false_ne_true hm
    have hcard : S.card = n * b := by
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦
        congrArg Prod.snd (finProdFinEquiv.injective h))]
      simp
    calc n * b = S.card := hcard.symm
      _ ≤ sensitivity (rubinsteinOr b n r) :=
          card_le_sensitivity_of_forall_isSensitiveCoord hsens
      _ ≤ blockSensitivity (rubinsteinOr b n r) := sensitivity_le_blockSensitivity _
  · -- Lower bound `r * n`: at `fun _ ↦ false`, all `r * n` blocks of size `b` are disjoint and
    -- sensitive.
    let B : Fin r × Fin n → Block (r * (n * b)) := fun p ↦
      Finset.univ.image fun i : Fin b ↦ finProdFinEquiv (p.1, finProdFinEquiv (p.2, i))
    have hBinj : Function.Injective B := by
      intro p₁ p₂ h
      have hmem : finProdFinEquiv (p₁.1, finProdFinEquiv (p₁.2, ⟨0, hb⟩)) ∈ B p₁ :=
        mem_image.mpr ⟨⟨0, hb⟩, mem_univ _, rfl⟩
      rw [h] at hmem
      obtain ⟨i₂, -, heq⟩ := mem_image.mp hmem
      have h1 := congrArg Prod.fst (finProdFinEquiv.injective heq)
      have h2 := congrArg Prod.fst (finProdFinEquiv.injective
        (congrArg Prod.snd (finProdFinEquiv.injective heq)))
      exact Prod.ext h1.symm h2.symm
    have hF : IsSensitiveFamily (rubinsteinOr b n r) (fun _ ↦ false) (Finset.univ.image B) := by
      refine ⟨fun C hC ↦ ?_, ?_⟩
      · obtain ⟨⟨m, j⟩, -, rfl⟩ := mem_image.mp hC
        have h0 : rubinsteinOr b n r (fun _ ↦ false) = false := by
          rw [← Bool.not_eq_true, rubinsteinOr_eq_true_iff]
          rintro ⟨m', hm'⟩
          have hf : rubinsteinBase b n (fun _ ↦ false) = false :=
            (rubinsteinBase_eq_false_iff hb).mpr (Or.inl fun j' ↦ ⟨⟨0, hb⟩, rfl⟩)
          rw [show rubinsteinCopy (fun _ ↦ false) m' = fun _ ↦ false from rfl, hf] at hm'
          exact Bool.false_ne_true hm'
        have ht : rubinsteinOr b n r (flipBlock (B (m, j)) (fun _ ↦ false)) = true := by
          rw [rubinsteinOr_eq_true_iff]
          refine ⟨m, rubinsteinBase_eq_true_iff.mpr ⟨j, funext fun idx ↦ ?_⟩⟩
          obtain ⟨⟨j', i'⟩, rfl⟩ := finProdFinEquiv.surjective idx
          by_cases hjj : j' = j
          · subst hjj
            have hmem : finProdFinEquiv (m, finProdFinEquiv (j', i')) ∈ B (m, j') :=
              mem_image.mpr ⟨i', mem_univ _, rfl⟩
            simp [rubinsteinCopy, hmem]
          · have hnot : finProdFinEquiv (m, finProdFinEquiv (j', i')) ∉ B (m, j) := by
              intro hmem
              obtain ⟨i, -, heq⟩ := mem_image.mp hmem
              have h2 := congrArg Prod.fst (finProdFinEquiv.injective
                (congrArg Prod.snd (finProdFinEquiv.injective heq)))
              exact hjj h2.symm
            simp [rubinsteinCopy, hnot, hjj]
        rw [isSensitiveBlock_iff, ht, h0]
        decide
      · intro C₁ hC₁ C₂ hC₂ hne
        obtain ⟨p₁, -, rfl⟩ := mem_image.mp hC₁
        obtain ⟨p₂, -, rfl⟩ := mem_image.mp hC₂
        have hpne : p₁ ≠ p₂ := fun h ↦ hne (by rw [h])
        refine disjoint_left.mpr fun idx h₁ h₂ ↦ ?_
        obtain ⟨i₁, -, rfl⟩ := mem_image.mp h₁
        obtain ⟨i₂, -, heq⟩ := mem_image.mp h₂
        have h1 := congrArg Prod.fst (finProdFinEquiv.injective heq)
        have h2 := congrArg Prod.fst (finProdFinEquiv.injective
          (congrArg Prod.snd (finProdFinEquiv.injective heq)))
        exact hpne (Prod.ext h1.symm h2.symm)
    have hcard := card_le_blockSensitivity hF
    simpa [Finset.card_image_of_injective _ hBinj] using hcard

/-- Exact `C(f_{b,n,r}) = max (n * b) (r * n)` for `b, n, r ≥ 1`. -/
theorem certificateComplexity_rubinsteinOr {b n r : ℕ} (hb : 1 ≤ b) (hn : 1 ≤ n) (hr : 1 ≤ r) :
    certificateComplexity (rubinsteinOr b n r) = max (n * b) (r * n) := by
  apply le_antisymm
  · refine Finset.sup_le fun x _ ↦ ?_
    cases hx : rubinsteinOr b n r x with
    | true =>
      have h1 := certificateComplexityFor_rubinsteinOr_restrict_true_le (b := b) (n := n) (r := r)
        PartialAssignment.empty
      have hcomp : rubinsteinOr b n r ∘ PartialAssignment.empty.fill = rubinsteinOr b n r := rfl
      rw [hcomp] at h1
      exact ((certificateComplexityAt_le_certificateComplexityFor hx).trans h1).trans
        (le_max_left _ _)
    | false =>
      have h0 := certificateComplexityFor_rubinsteinOr_restrict_false_le_sum (b := b) (n := n)
        (r := r) PartialAssignment.empty
      have hcomp : rubinsteinOr b n r ∘ PartialAssignment.empty.fill = rubinsteinOr b n r := rfl
      rw [hcomp] at h0
      have hsum : ∑ m : Fin r, certificateComplexityFor
          (rubinsteinBase b n ∘ (restrictCopy PartialAssignment.empty m).fill) false = r * n := by
        have hterm (m : Fin r) : certificateComplexityFor
            (rubinsteinBase b n ∘ (restrictCopy PartialAssignment.empty m).fill) false = n := by
          have hcm : rubinsteinBase b n ∘ (restrictCopy PartialAssignment.empty m).fill =
              rubinsteinBase b n := rfl
          rw [hcm]
          exact certificateComplexityFor_rubinsteinBase_false hb
        simp [hterm]
      rw [hsum] at h0
      exact ((certificateComplexityAt_le_certificateComplexityFor hx).trans h0).trans
        (le_max_right _ _)
  · rw [← blockSensitivity_rubinsteinOr hb hn hr]
    exact blockSensitivity_le_certificateComplexity _

/-- **Theorem B.2** (`thm:bs_gen_incon`, general form): for any restriction `ρ` on $f_{b,n,r}$
($b \ge 1$), $\mathsf{bs}((f_{b,n,r})_\rho) \le \max(r + |\rho.\mathrm{free}| / b, n \cdot b)$. -/
theorem blockSensitivity_rubinsteinOr_restrict_le {b n r : ℕ} (hb : 1 ≤ b)
    (ρ : PartialAssignment (Fin (r * (n * b)))) :
    blockSensitivity (rubinsteinOr b n r ∘ ρ.fill) ≤ max (r + ρ.free.card / b) (n * b) := by
  refine Finset.sup_le fun x _ ↦ ?_
  cases hx : (rubinsteinOr b n r ∘ ρ.fill) x with
  | true =>
    exact ((blockSensitivityAt_le_blockSensitivityFor hx).trans
      (blockSensitivityFor_rubinsteinOr_restrict_true_le ρ)).trans (le_max_right _ _)
  | false =>
    refine ((blockSensitivityAt_le_blockSensitivityFor hx).trans ?_).trans (le_max_left _ _)
    calc blockSensitivityFor (rubinsteinOr b n r ∘ ρ.fill) false
        ≤ ∑ m : Fin r, blockSensitivityFor
            (rubinsteinBase b n ∘ (restrictCopy ρ m).fill) false :=
          blockSensitivityFor_rubinsteinOr_restrict_false_le_sum ρ
      _ ≤ ∑ m : Fin r, max 1 ((restrictCopy ρ m).free.card / b) :=
          Finset.sum_le_sum fun m _ ↦ blockSensitivityFor_rubinsteinBase_restrict_false_le hb _
      _ ≤ ∑ m : Fin r, (1 + (restrictCopy ρ m).free.card / b) :=
          Finset.sum_le_sum fun m _ ↦ max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
      _ = r + ∑ m : Fin r, (restrictCopy ρ m).free.card / b := by
          rw [Finset.sum_add_distrib]
          simp
      _ ≤ r + (∑ m : Fin r, (restrictCopy ρ m).free.card) / b :=
          Nat.add_le_add_left (sum_div_le_div_sum _ _ hb) r
      _ = r + ρ.free.card / b := by rw [sum_card_free_restrictCopy]

/-- **Theorem B.2** (`thm:bs_gen_incon`, asymptotic $O(m)$ free-variable form): when
$|\rho.\mathrm{free}| \le c \cdot m$ with $m = \max(n \cdot b, r \cdot n) = \mathsf{bs}(f_{b,n,r})$,
$\mathsf{bs}((f_{b,n,r})_\rho) \le (c + 1) \cdot \max(r + m / b, n \cdot b)$. -/
theorem blockSensitivity_rubinsteinOr_restrict_le_of_free_le {b n r c : ℕ} (hb : 1 ≤ b)
    (ρ : PartialAssignment (Fin (r * (n * b))))
    (hfree : ρ.free.card ≤ c * max (n * b) (r * n)) :
    blockSensitivity (rubinsteinOr b n r ∘ ρ.fill) ≤
      (c + 1) * max (r + max (n * b) (r * n) / b) (n * b) := by
  set m := max (n * b) (r * n)
  have h1 := blockSensitivity_rubinsteinOr_restrict_le hb ρ
  have hdiv : ρ.free.card / b ≤ c * (m / b) + c := by
    have hmul : c * m ≤ c * (b * (m / b) + b) := by
      apply Nat.mul_le_mul_left
      have := Nat.div_add_mod m b
      have hlt := Nat.mod_lt m hb
      omega
    have hstep : ρ.free.card ≤ b * (c * (m / b) + c) := by
      calc ρ.free.card ≤ c * m := hfree
        _ ≤ c * (b * (m / b) + b) := hmul
        _ = b * (c * (m / b) + c) := by ring
    exact (Nat.div_le_iff_le_mul_add_pred hb).mpr (by omega)
  have h2 : r + ρ.free.card / b ≤ (c + 1) * (r + m / b) := by
    by_cases hr0 : r = 0
    · subst hr0
      have hfree0 : ρ.free.card = 0 := by
        have := Finset.card_le_univ ρ.free
        simp only [Fintype.card_fin, zero_mul, Nat.le_zero] at this
        exact this
      simp [hfree0]
    · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
      have hc : c ≤ c * r := Nat.le_mul_of_pos_right c hr1
      have hexp : r + (c * (m / b) + c * r) + m / b = (c + 1) * (r + m / b) := by ring
      calc r + ρ.free.card / b ≤ r + (c * (m / b) + c) := Nat.add_le_add_left hdiv r
        _ ≤ r + (c * (m / b) + c * r) := by omega
        _ ≤ (c + 1) * (r + m / b) := by rw [← hexp]; exact Nat.le_add_right _ _
  have h3 : n * b ≤ (c + 1) * (n * b) := Nat.le_mul_of_pos_left _ (Nat.succ_pos c)
  calc blockSensitivity (rubinsteinOr b n r ∘ ρ.fill)
      ≤ max (r + ρ.free.card / b) (n * b) := h1
    _ ≤ max ((c + 1) * (r + m / b)) ((c + 1) * (n * b)) := max_le_max h2 h3
    _ = (c + 1) * max (r + m / b) (n * b) := Nat.mul_max_mul_left (c + 1) _ _

/-- Certificate complexity bound for general $f_{b,n,r}$ under any restriction `ρ`. -/
theorem certificateComplexity_rubinsteinOr_restrict_le {b n r : ℕ} (hb : 1 ≤ b)
    (ρ : PartialAssignment (Fin (r * (n * b)))) :
    certificateComplexity (rubinsteinOr b n r ∘ ρ.fill) ≤
      max (2 * r + ρ.free.card / b) (n * b) := by
  refine Finset.sup_le fun x _ ↦ ?_
  cases hx : (rubinsteinOr b n r ∘ ρ.fill) x with
  | true =>
    exact ((certificateComplexityAt_le_certificateComplexityFor hx).trans
      (certificateComplexityFor_rubinsteinOr_restrict_true_le ρ)).trans (le_max_right _ _)
  | false =>
    refine ((certificateComplexityAt_le_certificateComplexityFor hx).trans ?_).trans
      (le_max_left _ _)
    calc certificateComplexityFor (rubinsteinOr b n r ∘ ρ.fill) false
        ≤ ∑ m : Fin r, certificateComplexityFor
            (rubinsteinBase b n ∘ (restrictCopy ρ m).fill) false :=
          certificateComplexityFor_rubinsteinOr_restrict_false_le_sum ρ
      _ ≤ ∑ m : Fin r, max 2 ((restrictCopy ρ m).free.card / b) :=
          Finset.sum_le_sum fun m _ ↦
            certificateComplexityFor_rubinsteinBase_restrict_false_le hb _
      _ ≤ ∑ m : Fin r, (2 + (restrictCopy ρ m).free.card / b) :=
          Finset.sum_le_sum fun m _ ↦ max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
      _ = 2 * r + ∑ m : Fin r, (restrictCopy ρ m).free.card / b := by
          rw [Finset.sum_add_distrib]
          simp [mul_comm]
      _ ≤ 2 * r + (∑ m : Fin r, (restrictCopy ρ m).free.card) / b :=
          Nat.add_le_add_left (sum_div_le_div_sum _ _ hb) _
      _ = 2 * r + ρ.free.card / b := by rw [sum_card_free_restrictCopy]

/-! ## Modified Rubinstein's Function (Definition 3.1, Section 3, Appendix A, Theorem 1.1) -/

/-- The coordinate equivalence `Fin (k ^ 4) ≃ Fin ((k * k) * (k * k))`. -/
@[expose] def powFourEquiv (k : ℕ) : Fin (k ^ 4) ≃ Fin ((k * k) * (k * k)) :=
  finCongr (by ring)

/-- The Modified Rubinstein base function $g$ on $k^2$ variables (Definition 3.1, `def:Mod_Rub`). -/
@[expose] def modRubinsteinBase (k : ℕ) : BooleanFunction (k * k) :=
  rubinsteinBase k k

/-- **Definition 3.1** (`def:Mod_Rub`): Modified Rubinstein's function $f$ on $k^4$ variables,
defined as the disjunction of $k^2$ disjoint copies of $g$ on $k^2$ variables. -/
@[expose] def modRubinstein (k : ℕ) : BooleanFunction (k ^ 4) :=
  fun x ↦ rubinsteinOr k k (k * k) (x ∘ (powFourEquiv k).symm)

/-- **Observation 3.2** (`obs:0cert_mod_Rub`): characterization of `g(x) = 0` for the Modified
Rubinstein base function `modRubinsteinBase k`. -/
theorem modRubinsteinBase_eq_false_iff {k : ℕ} (hk : 1 ≤ k) {x : BitString (k * k)} :
    modRubinsteinBase k x = false ↔
      (∀ j : Fin k, ∃ i : Fin k, x (finProdFinEquiv (j, i)) = false) ∨
      (∃ j₁ j₂ : Fin k, j₁ ≠ j₂ ∧
        (∃ i₁ : Fin k, x (finProdFinEquiv (j₁, i₁)) = true) ∧
        (∃ i₂ : Fin k, x (finProdFinEquiv (j₂, i₂)) = true)) :=
  rubinsteinBase_eq_false_iff hk

/-- **Observation 3.3** (`obs:cc_partial`): for any restriction `ρ` on $g$ ($k^2$ variables,
$k \ge 1$), $\mathsf{C}_0(g_\rho) \le \max(2, |\rho.\mathrm{free}| / k)$. -/
theorem certificateComplexityFor_modRubinsteinBase_restrict_false_le {k : ℕ} (hk : 1 ≤ k)
    (ρ : PartialAssignment (Fin (k * k))) :
    certificateComplexityFor (modRubinsteinBase k ∘ ρ.fill) false ≤ max 2 (ρ.free.card / k) :=
  certificateComplexityFor_rubinsteinBase_restrict_false_le hk ρ

/-- **Lemma A.1** (`obs:bs_partial`): for any restriction `ρ` on $g$ ($k^2$ variables, $k \ge 1$),
$\mathsf{bs}_0(g_\rho) \le \max(1, |\rho.\mathrm{free}| / k)$. -/
theorem blockSensitivityFor_modRubinsteinBase_restrict_false_le {k : ℕ} (hk : 1 ≤ k)
    (ρ : PartialAssignment (Fin (k * k))) :
    blockSensitivityFor (modRubinsteinBase k ∘ ρ.fill) false ≤ max 1 (ρ.free.card / k) :=
  blockSensitivityFor_rubinsteinBase_restrict_false_le hk ρ

/-- Exact certificate complexity of Modified Rubinstein's function: $\mathsf{C}(f) = k^3$. -/
theorem certificateComplexity_modRubinstein {k : ℕ} (hk : 1 ≤ k) :
    certificateComplexity (modRubinstein k) = k ^ 3 := by
  have hk2 : 1 ≤ k * k := Nat.mul_pos hk hk
  change certificateComplexity (fun x ↦ rubinsteinOr k k (k * k) (x ∘ (powFourEquiv k).symm)) = _
  rw [certificateComplexity_comp_equiv (powFourEquiv k),
    certificateComplexity_rubinsteinOr hk hk hk2]
  have hle : k * k ≤ k * k * k := Nat.le_mul_of_pos_right _ hk
  rw [max_eq_right hle]
  ring

/-- Exact block sensitivity of Modified Rubinstein's function: $\mathsf{bs}(f) = k^3$. -/
theorem blockSensitivity_modRubinstein {k : ℕ} (hk : 1 ≤ k) :
    blockSensitivity (modRubinstein k) = k ^ 3 := by
  have hk2 : 1 ≤ k * k := Nat.mul_pos hk hk
  change blockSensitivity (fun x ↦ rubinsteinOr k k (k * k) (x ∘ (powFourEquiv k).symm)) = _
  rw [blockSensitivity_comp_equiv (powFourEquiv k),
    blockSensitivity_rubinsteinOr hk hk hk2]
  have hle : k * k ≤ k * k * k := Nat.le_mul_of_pos_right _ hk
  rw [max_eq_right hle]
  ring

/-- Transport a restriction across `powFourEquiv k`. -/
private def transportPartial (k : ℕ) (ρ : PartialAssignment (Fin (k ^ 4))) :
    PartialAssignment (Fin ((k * k) * (k * k))) :=
  fun j ↦ ρ ((powFourEquiv k).symm j)

private theorem card_free_transportPartial (k : ℕ) (ρ : PartialAssignment (Fin (k ^ 4))) :
    (transportPartial k ρ).free.card = ρ.free.card := by
  refine Finset.card_bij (fun j _ ↦ (powFourEquiv k).symm j) ?_ ?_ ?_
  · intro j hj
    simpa [PartialAssignment.mem_free, transportPartial] using hj
  · intro a _ b _ h
    exact (powFourEquiv k).symm.injective h
  · intro i hi
    exact ⟨powFourEquiv k i, by simpa [PartialAssignment.mem_free, transportPartial] using hi,
      by simp⟩

private theorem modRubinstein_comp_fill_eq (k : ℕ) (ρ : PartialAssignment (Fin (k ^ 4))) :
    modRubinstein k ∘ ρ.fill =
      fun x ↦ (rubinsteinOr k k (k * k) ∘ (transportPartial k ρ).fill)
        (x ∘ (powFourEquiv k).symm) := by
  funext x
  simp only [Function.comp_apply, modRubinstein]
  congr 1

/-- **Theorem 3.4** (`thm:cc_incon`): any restriction `ρ` on Modified Rubinstein's function $f$
leaving at most $c \cdot k^3$ free variables has $\mathsf{C}(f_\rho) \le (c + 2) k^2$. -/
theorem certificateComplexity_modRubinstein_restrict_le {k c : ℕ} (hk : 1 ≤ k)
    (ρ : PartialAssignment (Fin (k ^ 4))) (hfree : ρ.free.card ≤ c * k ^ 3) :
    certificateComplexity (modRubinstein k ∘ ρ.fill) ≤ (c + 2) * k ^ 2 := by
  rw [modRubinstein_comp_fill_eq, certificateComplexity_comp_equiv (powFourEquiv k)]
  have h1 := certificateComplexity_rubinsteinOr_restrict_le (b := k) (n := k) (r := k * k) hk
    (transportPartial k ρ)
  rw [card_free_transportPartial] at h1
  have hdiv : ρ.free.card / k ≤ c * k ^ 2 := by
    refine Nat.div_le_of_le_mul ?_
    calc ρ.free.card ≤ c * k ^ 3 := hfree
      _ = k * (c * k ^ 2) := by ring
  have hbound : max (2 * (k * k) + ρ.free.card / k) (k * k) ≤ (c + 2) * k ^ 2 := by
    refine max_le ?_ ?_
    · calc 2 * (k * k) + ρ.free.card / k ≤ 2 * (k * k) + c * k ^ 2 := Nat.add_le_add_left hdiv _
        _ = (c + 2) * k ^ 2 := by ring
    · have : k * k = 1 * k ^ 2 := by ring
      rw [this]
      exact Nat.mul_le_mul_right _ (by omega)
  exact h1.trans hbound

/-- **Corollary 3.5** (`cor:bs_incon`): incondensability of block sensitivity deduced from
Theorem 3.4 via $\mathsf{bs}(f_\rho) \le \mathsf{C}(f_\rho)$. -/
theorem blockSensitivity_modRubinstein_restrict_le_of_cc {k c : ℕ} (hk : 1 ≤ k)
    (ρ : PartialAssignment (Fin (k ^ 4))) (hfree : ρ.free.card ≤ c * k ^ 3) :
    blockSensitivity (modRubinstein k ∘ ρ.fill) ≤ (c + 2) * k ^ 2 :=
  (blockSensitivity_le_certificateComplexity _).trans
    (certificateComplexity_modRubinstein_restrict_le hk ρ hfree)

/-- **Theorem A.2** (`thm:bs_incon`): direct proof that any restriction `ρ` on Modified
Rubinstein's function $f$ leaving at most $c \cdot k^3$ free variables has
$\mathsf{bs}(f_\rho) \le (c + 1) k^2$. -/
theorem blockSensitivity_modRubinstein_restrict_le {k c : ℕ} (hk : 1 ≤ k)
    (ρ : PartialAssignment (Fin (k ^ 4))) (hfree : ρ.free.card ≤ c * k ^ 3) :
    blockSensitivity (modRubinstein k ∘ ρ.fill) ≤ (c + 1) * k ^ 2 := by
  rw [modRubinstein_comp_fill_eq, blockSensitivity_comp_equiv (powFourEquiv k)]
  have h1 := blockSensitivity_rubinsteinOr_restrict_le (b := k) (n := k) (r := k * k) hk
    (transportPartial k ρ)
  rw [card_free_transportPartial] at h1
  have hdiv : ρ.free.card / k ≤ c * k ^ 2 := by
    refine Nat.div_le_of_le_mul ?_
    calc ρ.free.card ≤ c * k ^ 3 := hfree
      _ = k * (c * k ^ 2) := by ring
  have hbound : max (k * k + ρ.free.card / k) (k * k) ≤ (c + 1) * k ^ 2 := by
    refine max_le ?_ ?_
    · calc k * k + ρ.free.card / k ≤ k * k + c * k ^ 2 := Nat.add_le_add_left hdiv _
        _ = (c + 1) * k ^ 2 := by ring
    · have : k * k = 1 * k ^ 2 := by ring
      rw [this]
      exact Nat.mul_le_mul_right _ (by omega)
  exact h1.trans hbound

/-- **Theorem 1.1** (`thm:bscccond`): for every `k ≥ 1`, there exists a Boolean function on `k ^ 4`
variables with block sensitivity `k ^ 3` and certificate complexity `k ^ 3` such that every
restriction to `c * k ^ 3` free variables has block sensitivity at most `(c + 1) * k ^ 2` and
certificate complexity at most `(c + 2) * k ^ 2`. -/
theorem exists_incondensable_blockSensitivity_certificateComplexity {k : ℕ} (hk : 1 ≤ k) :
    ∃ f : BooleanFunction (k ^ 4),
      blockSensitivity f = k ^ 3 ∧
      certificateComplexity f = k ^ 3 ∧
      ∀ (c : ℕ) (ρ : PartialAssignment (Fin (k ^ 4))),
        ρ.free.card ≤ c * k ^ 3 →
        blockSensitivity (f ∘ ρ.fill) ≤ (c + 1) * k ^ 2 ∧
        certificateComplexity (f ∘ ρ.fill) ≤ (c + 2) * k ^ 2 :=
  ⟨modRubinstein k, blockSensitivity_modRubinstein hk, certificateComplexity_modRubinstein hk,
    fun _ ρ hfree ↦ ⟨blockSensitivity_modRubinstein_restrict_le hk ρ hfree,
      certificateComplexity_modRubinstein_restrict_le hk ρ hfree⟩⟩

/-! ## Appendix B Optimality Bound (`3 / 2`) -/

/-- **Appendix B optimality bound** (`subsec:Optimal_gaps`): for all real exponents `α, β : ℝ`,
the Rubinstein-like incondensability exponent ratio
`max (α + 1) (β + 1) / max 1 (max β (max (α + 1) (β + 1 - α)))` is at most `3 / 2`. -/
theorem rubinstein_incondensability_exponent_le (α β : ℝ) :
    max (α + 1) (β + 1) / max 1 (max β (max (α + 1) (β + 1 - α))) ≤ 3 / 2 := by
  set D := max 1 (max β (max (α + 1) (β + 1 - α)))
  have hD1 : (1 : ℝ) ≤ D := le_max_left _ _
  have hDβ : β ≤ D := (le_max_left _ _).trans (le_max_right _ _)
  have hDα : α + 1 ≤ D := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hDdiff : β + 1 - α ≤ D :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hDpos : 0 < D := by linarith
  rw [div_le_iff₀ hDpos]
  have hnum : max (α + 1) (β + 1) ≤ (3 / 2 : ℝ) * D := max_le (by linarith) (by linarith)
  exact hnum

/-- Equality in the Appendix B optimality bound is attained at `α = 1, β = 2` (matching
$b = k, r = k^2$ in Theorem A.2). -/
theorem rubinstein_incondensability_exponent_eq_at_one_two :
    max ((1 : ℝ) + 1) ((2 : ℝ) + 1) /
      max (1 : ℝ) (max (2 : ℝ) (max ((1 : ℝ) + 1) ((2 : ℝ) + 1 - 1))) = 3 / 2 := by
  norm_num

end Papers.arxiv_2602_01042
