module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaolei Shao, Mengya Yue, "The unique limit
   subvariety of the max-plus variety and finite basis properties", arXiv:2609.25843,
   https://arxiv.org/abs/2609.25843. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_25843.ExclusionNormalForm

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma

/-!
# Normal-Form Representations, Subvarieties of `varK`, and Inclusion in `varM`

This module formalizes the normal-form representation of terms in `varK`, the ten-variable
reduction for normal-form absorption identities, the finiteness of the subvariety lattice and
hereditary finite basedness of `varK`, and the inclusion `varK ≤ varM`, proved in Lean with
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_25843.NormalRep`,
  `Papers.arxiv_2609_25843.exists_normalRep_with_support_props`,
  `Papers.arxiv_2609_25843.exists_normalRep`.
- `Papers.arxiv_2609_25843.IsReducedRhsWord`,
  `Papers.arxiv_2609_25843.exists_ten_var_equiv_of_normalRep`,
  `Papers.arxiv_2609_25843.exists_finite_basis_le_ten_of_le_varK`,
  `Papers.arxiv_2609_25843.finite_subvarietyLattice_varK`,
  `Papers.arxiv_2609_25843.isHereditarilyFinitelyBased_varK`,
  `Papers.arxiv_2609_25843.exists_finset_subset_inf_varK_eq`.
- `Papers.arxiv_2609_25843.varK_le_varM`.

## Source correspondence

- Source file: `SY.tex` (Section 4.5–4.8, lines 377–512, and
  Proposition 5.1, lines 521–552).

## Formalization Notes

None.
-/

@[expose] public section

open FirstOrder FirstOrder.Language CategoryTheory

namespace Papers.arxiv_2609_25843

/-! ### Normal-Form Representations in `varK` -/

section NormalRepresentations

private lemma powPos_three_eq {M : Type*} [Mul M] (x : M) : powPos x 3 = x * x * x := rfl

/-- Normal-form representation `(r, L, C, U_0, V_0, ..., U_{m-1}, V_{m-1})` for an arbitrary
term in `varK`. -/
structure NormalRep (α : Type*) where
  /-- Exponent `r ∈ {2, 3}` of the diagonal power sum. -/ r : ℕ
  /-- Number of bipartite product blocks. -/ m : ℕ
  /-- Variables occurring as linear summands `∑_{x ∈ L} x`. -/ L : Finset α
  /-- Variables occurring in the power sum `∑_{x ∈ C} x^r`. -/ C : Finset α
  /-- Left factors `U_i` of the bipartite product blocks. -/ U : Fin m → Finset α
  /-- Right factors `V_i` of the bipartite product blocks. -/ V : Fin m → Finset α
  /-- Exponent `r` is `2` or `3`. -/ hr : r = 2 ∨ r = 3
  /-- Every `U_i` is nonempty. -/ nonempty_U : ∀ i, (U i).Nonempty
  /-- Every `V_i` is nonempty. -/ nonempty_V : ∀ i, (V i).Nonempty
  /-- Total variable support is nonempty. -/ nonempty_vars : L.Nonempty ∨ C.Nonempty ∨ 0 < m
  /-- `L` and `C` are disjoint. -/ disj_L_C : Disjoint L C
  /-- `L` is disjoint from every `U_i`. -/ disj_L_U : ∀ i, Disjoint L (U i)
  /-- `L` is disjoint from every `V_i`. -/ disj_L_V : ∀ i, Disjoint L (V i)
  /-- `C` is disjoint from every `U_i`. -/ disj_C_U : ∀ i, Disjoint C (U i)
  /-- `C` is disjoint from every `V_i`. -/ disj_C_V : ∀ i, Disjoint C (V i)
  /-- Every `U_i` is disjoint from every `V_j`. -/ disj_U_V : ∀ i j, Disjoint (U i) (V j)
  /-- Distinct `U_i, U_j` are disjoint. -/ disj_U : Pairwise fun i j ↦ Disjoint (U i) (U j)
  /-- Distinct `V_i, V_j` are disjoint. -/ disj_V : Pairwise fun i j ↦ Disjoint (V i) (V j)

namespace NormalRep

/-- Total variable set `L ∪ C ∪ ⋃_i (U_i ∪ V_i)` of `R : NormalRep α`. -/
def vars {α : Type*} [DecidableEq α] (R : NormalRep α) : Finset α :=
  R.L ∪ R.C ∪ Finset.univ.biUnion fun i ↦ R.U i ∪ R.V i

/-- Definitional equality for `NormalRep.vars`. -/
theorem vars_def {α : Type*} [DecidableEq α] (R : NormalRep α) :
    R.vars = R.L ∪ R.C ∪ Finset.univ.biUnion fun i ↦ R.U i ∪ R.V i := rfl

/-- List of nonempty summand terms of `R`. -/
def summands {α : Type*} [LinearOrder α] (R : NormalRep α) : List (addIdempSemiring.Term α) :=
  (if hL : R.L.Nonempty then [linSumTerm R.L hL] else []) ++
    (if hC : R.C.Nonempty then [powSumTerm R.C hC R.r] else []) ++
    (List.finRange R.m).map fun i ↦
      AddIdempSemiring.mulTerm (linSumTerm (R.U i) (R.nonempty_U i))
        (linSumTerm (R.V i) (R.nonempty_V i))

/-- Definitional equality for `NormalRep.summands`. -/
theorem summands_def {α : Type*} [LinearOrder α] (R : NormalRep α) :
    R.summands =
      (if hL : R.L.Nonempty then [linSumTerm R.L hL] else []) ++
        (if hC : R.C.Nonempty then [powSumTerm R.C hC R.r] else []) ++
        (List.finRange R.m).map fun i ↦
          AddIdempSemiring.mulTerm (linSumTerm (R.U i) (R.nonempty_U i))
            (linSumTerm (R.V i) (R.nonempty_V i)) := rfl

/-- The summand list `R.summands` of a `NormalRep` is nonempty. -/
lemma summands_ne_nil {α : Type*} [LinearOrder α] (R : NormalRep α) : R.summands ≠ [] := by
  rw [summands_def]; rcases R.nonempty_vars with hL | hC | hm
  · simp [hL]
  · simp [hC]
  · intro h; have hlen := congrArg List.length h; simp at hlen; omega

/-- Syntactic term `∑_{x ∈ L} x + ∑_{x ∈ C} x^r + ∑_i ℓ_{U_i} ℓ_{V_i}` represented by `R`. -/
def toTerm {α : Type*} [LinearOrder α] (R : NormalRep α) : addIdempSemiring.Term α :=
  AddIdempSemiring.termListSum R.summands R.summands_ne_nil

/-- Definitional equality for `NormalRep.toTerm`. -/
theorem toTerm_def {α : Type*} [LinearOrder α] (R : NormalRep α) :
    R.toTerm = AddIdempSemiring.termListSum R.summands R.summands_ne_nil := rfl

end NormalRep

/-- Commutative-word support of `R.toTerm` for `R : NormalRep α`. -/
theorem NormalRep.commWordSupport_toTerm {α : Type*} [LinearOrder α] (R : NormalRep α) :
    commWordSupport R.toTerm =
      R.L.image CommWord.of ∪
        R.C.image (fun x ↦ powPos (CommWord.of x) R.r) ∪
        Finset.univ.biUnion fun i ↦
          mulCommFinset ((R.U i).image CommWord.of) ((R.V i).image CommWord.of) := by
  have hr1 : 1 ≤ R.r := by rcases R.hr with h | h <;> omega
  rw [NormalRep.toTerm_def, commWordSupport_termListSum, NormalRep.summands_def]; ext w
  rw [mem_foldr_commWordSupport]
  simp only [List.mem_append, List.mem_map, List.mem_finRange, true_and, Finset.mem_union,
    Finset.mem_image, Finset.mem_biUnion, Finset.mem_univ]
  refine ⟨?_, ?_⟩
  · rintro ⟨t, (htL | htC) | ⟨i, rfl⟩, hw⟩
    · split_ifs at htL with hL
      · rcases List.mem_singleton.mp htL with rfl
        rw [commWordSupport_linSumTerm, Finset.mem_image] at hw; exact Or.inl (Or.inl hw)
      · exact (List.not_mem_nil htL).elim
    · split_ifs at htC with hC
      · rcases List.mem_singleton.mp htC with rfl
        rw [commWordSupport_powSumTerm R.C hC hr1, Finset.mem_image] at hw
        exact Or.inl (Or.inr hw)
      · exact (List.not_mem_nil htC).elim
    · rw [commWordSupport_mulTerm_linSumTerm] at hw; exact Or.inr ⟨i, hw⟩
  · rintro ((⟨x, hxL, rfl⟩ | ⟨x, hxC, rfl⟩) | ⟨i, hw⟩)
    · have hL : R.L.Nonempty := ⟨x, hxL⟩
      exact ⟨linSumTerm R.L hL, Or.inl (Or.inl (by simp [hL])),
        commWordSupport_linSumTerm R.L hL ▸ Finset.mem_image_of_mem _ hxL⟩
    · have hC : R.C.Nonempty := ⟨x, hxC⟩
      exact ⟨powSumTerm R.C hC R.r, Or.inl (Or.inr (by simp [hC])),
        commWordSupport_powSumTerm R.C hC hr1 ▸ Finset.mem_image_of_mem _ hxC⟩
    · exact ⟨_, Or.inr ⟨i, rfl⟩, by rwa [commWordSupport_mulTerm_linSumTerm]⟩

/-- Variable set of `R.toTerm` equals `R.vars`. -/
@[simp, grind =] theorem NormalRep.varFinset_toTerm {α : Type*} [LinearOrder α]
    (R : NormalRep α) : R.toTerm.varFinset = R.vars := by
  have hpow_cont : ∀ x : α, (powPos (CommWord.of x) R.r).content = {x} := fun x ↦ by
    rcases R.hr with hr | hr <;> rw [hr]
    · simp
    · change (CommWord.of x * CommWord.of x * CommWord.of x).content = {x}; simp
  rw [varFinset_eq_biUnion_content, NormalRep.commWordSupport_toTerm, NormalRep.vars_def]; ext z
  simp only [Finset.mem_biUnion, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
    mem_mulCommFinset]
  refine ⟨?_, ?_⟩
  · rintro ⟨w, ((⟨x, hxL, rfl⟩ | ⟨x, hxC, rfl⟩) |
        ⟨i, _, ⟨a, haU, rfl⟩, _, ⟨b, hbV, rfl⟩, rfl⟩), hzw⟩
    · left; left; have hzx : z = x := by simpa using hzw
      exact hzx ▸ hxL
    · left; right; rw [hpow_cont x, Finset.mem_singleton] at hzw; exact hzw ▸ hxC
    · right
      rcases (by simpa using hzw : z = a ∨ z = b) with rfl | rfl
      · exact ⟨i, Or.inl haU⟩
      · exact ⟨i, Or.inr hbV⟩
  · rintro ((hzL | hzC) | ⟨i, hzU | hzV⟩)
    · exact ⟨CommWord.of z, Or.inl (Or.inl ⟨z, hzL, rfl⟩), by simp⟩
    · exact ⟨powPos (CommWord.of z) R.r, Or.inl (Or.inr ⟨z, hzC, rfl⟩), by simp [hpow_cont]⟩
    · obtain ⟨b, hbV⟩ := R.nonempty_V i
      exact ⟨CommWord.of z * CommWord.of b,
        Or.inr ⟨i, _, ⟨z, hzU, rfl⟩, _, ⟨b, hbV, rfl⟩, rfl⟩, by simp⟩
    · obtain ⟨a, haU⟩ := R.nonempty_U i
      exact ⟨CommWord.of a * CommWord.of z,
        Or.inr ⟨i, _, ⟨a, haU, rfl⟩, _, ⟨z, hzV, rfl⟩, rfl⟩, by simp⟩

/-- Normal-form representation theorem with original-support properties: every term `t` is
equivalent modulo `sigmaK` to `R.toTerm` for a `NormalRep` partitioning `t.varFinset` and
satisfying the three original-support invariants. -/
theorem exists_normalRep_with_support_props {α : Type} [LinearOrder α]
    (t : addIdempSemiring.Term α) :
    ∃ R : NormalRep α,
      R.vars = t.varFinset ∧
      Derives (sigmaK : Set addIdempSemiring.FinEquation) t R.toTerm ∧
      (∀ x ∈ R.L, ∀ w ∈ commWordSupport t, x ∈ w.content → w = CommWord.of x) ∧
      (∀ (i : Fin R.m) (w : CommWord α), w ∈ commWordSupport t →
        ((R.U i ∪ R.V i) ∩ w.content).Nonempty →
        w.length = 1 ∨ ∃ a ∈ R.U i, ∃ b ∈ R.V i, w = CommWord.of a * CommWord.of b) ∧
      ((∃ w ∈ commWordSupport t, 3 ≤ w.length) → R.r = 3) := by
  classical
  let W := commWordSupport t
  let L := t.varFinset.filter fun x ↦ ∀ w ∈ W, x ∈ w.content → w = CommWord.of x
  let NL := t.varFinset \ L
  by_cases hNL : NL.Nonempty
  · let Qset := t.varFinset.filter fun x ↦ CommWord.of x * CommWord.of x ∈ W
    let Tset := t.varFinset.filter fun x ↦ ∃ w ∈ W, 3 ≤ w.length ∧ x ∈ w.content
    let Eset := W.filter fun w ↦ w.length = 2 ∧ w.IsLinear
    let hWords : Finset (CommWord α) :=
      (Qset ∪ Tset).image (fun x ↦ CommWord.of x * CommWord.of x) ∪ Eset
    have hw_len2_mem : ∀ w ∈ W, w.length = 2 → w ∈ hWords := fun w hwW h2 ↦ by
      by_cases hlin : w.IsLinear
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hwW, h2, hlin⟩)
      · obtain ⟨z, rfl⟩ := eq_sq_of_length_eq_two_of_not_isLinear h2 hlin
        exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨mem_varFinset_of_mem_commWordSupport hwW (by simp), hwW⟩)))
    have hNL_sub : ∀ x ∈ NL, ∃ w ∈ hWords, x ∈ w.content := fun x hxNL ↦ by
      have hxvar := (Finset.mem_sdiff.mp hxNL).1
      have hex : ∃ w ∈ W, x ∈ w.content ∧ w ≠ CommWord.of x := by
        by_contra hall; push Not at hall
        exact (Finset.mem_sdiff.mp hxNL).2 (Finset.mem_filter.mpr ⟨hxvar, hall⟩)
      obtain ⟨w, hwW, hxw, hwne⟩ := hex
      by_cases h3 : 3 ≤ w.length
      · exact ⟨CommWord.of x * CommWord.of x, Finset.mem_union_left _ (Finset.mem_image_of_mem _
          (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxvar, w, hwW, h3, hxw⟩))), by simp⟩
      · have hlen2 : w.length = 2 := by
          have := w.one_le_length; by_contra hne2
          obtain ⟨z, rfl⟩ := eq_of_of_length_eq_one (w := w) (by omega)
          exact hwne ((by simpa using hxw : x = z) ▸ rfl)
        exact ⟨w, hw_len2_mem w hwW hlen2, hxw⟩
    have hhWords_ne : hWords.Nonempty :=
      let ⟨x, hx⟩ := hNL; let ⟨w, hw, _⟩ := hNL_sub x hx; ⟨w, hw⟩
    let hTerm : addIdempSemiring.Term α :=
      AddIdempSemiring.termListSum (hWords.toList.map CommWord.toTerm)
        (List.length_pos_iff_ne_nil.mp (by have := hhWords_ne.card_pos; simp; omega))
    have hsupp_h : commWordSupport hTerm = hWords := by
      rw [commWordSupport_termListSum]; ext w; rw [mem_foldr_commWordSupport]; simp
    have hlen2_h : ∀ w ∈ commWordSupport hTerm, w.length = 2 := by
      rw [hsupp_h]; rintro w hw; rcases Finset.mem_union.mp hw with hwQT | hwE
      · obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hwQT; rfl
      · exact (Finset.mem_filter.mp hwE).2.1
    have hvar_h : hTerm.varFinset = NL := by
      rw [varFinset_eq_biUnion_content, hsupp_h]; ext x; simp only [Finset.mem_biUnion]
      refine ⟨?_, hNL_sub x⟩; rintro ⟨w, hw, hxw⟩
      rcases Finset.mem_union.mp hw with hwQT | hwE
      · obtain ⟨z, hzQT, rfl⟩ := Finset.mem_image.mp hwQT
        have hxz : x = z := by simpa using hxw
        subst hxz; rcases Finset.mem_union.mp hzQT with hxQ | hxT
        · have hx1 := Finset.mem_filter.mp hxQ
          exact Finset.mem_sdiff.mpr ⟨hx1.1, fun hxL ↦ by
            have hlen := congrArg CommWord.length ((Finset.mem_filter.mp hxL).2 _ hx1.2 (by simp))
            simp at hlen⟩
        · obtain ⟨hxvar, w₀, hw₀, h3, hxw₀⟩ := Finset.mem_filter.mp hxT
          exact Finset.mem_sdiff.mpr ⟨hxvar, fun hxL ↦ by
            rw [(Finset.mem_filter.mp hxL).2 w₀ hw₀ hxw₀] at h3; simp at h3⟩
      · obtain ⟨hwW, hlen2, _⟩ := Finset.mem_filter.mp hwE
        exact Finset.mem_sdiff.mpr ⟨mem_varFinset_of_mem_commWordSupport hwW hxw,
          fun hxL ↦ by rw [(Finset.mem_filter.mp hxL).2 w hwW hxw] at hlen2; simp at hlen2⟩
    obtain ⟨Q, hQvars, hQder, hQC, hQpair⟩ := exists_quadraticRep hTerm hlen2_h
    rw [hvar_h] at hQvars; rw [hsupp_h] at hQC hQpair
    have hQT_sub_C : Qset ∪ Tset ⊆ Q.C := fun x hx ↦
      hQC x (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx))
    let r : ℕ := if Tset.Nonempty then 3 else 2
    have hr : r = 2 ∨ r = 3 := by dsimp [r]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]
    have hdisj_L_NL : Disjoint L NL := disjoint_sdiff_self_right
    let R : NormalRep α :=
      { r := r, m := Q.m, L := L, C := Q.C, U := Q.U, V := Q.V, hr := hr
        nonempty_U := Q.nonempty_U, nonempty_V := Q.nonempty_V
        nonempty_vars := Or.inr Q.nonempty_vars
        disj_L_C := hdisj_L_NL.mono_right (hQvars ▸ Finset.subset_union_left)
        disj_L_U := fun i ↦ hdisj_L_NL.mono_right fun z hz ↦ hQvars ▸ Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_union_left _ hz⟩)
        disj_L_V := fun i ↦ hdisj_L_NL.mono_right fun z hz ↦ hQvars ▸ Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_union_right _ hz⟩)
        disj_C_U := Q.disj_C_U, disj_C_V := Q.disj_C_V, disj_U_V := Q.disj_U_V
        disj_U := Q.disj_U, disj_V := Q.disj_V }
    have hRvars : R.vars = t.varFinset := by
      rw [NormalRep.vars_def, Finset.union_assoc]
      change L ∪ Q.vars = t.varFinset
      rw [hQvars]; exact Finset.union_sdiff_of_subset (Finset.filter_subset _ _)
    refine ⟨R, hRvars, derives_sigmaK_of_forall_mem_varK fun S _ _ hSK v ↦ ?_,
      fun x hxL w hwW hxw ↦ (Finset.mem_filter.mp hxL).2 w hwW hxw, ?_, ?_⟩
    · have hQ_eval : hTerm.realize v = Q.toTerm.realize v :=
        hQder.sound (mem_modelsFinEquations_iff.mp hSK) v
      have hleQ_R : AddIdempSemiring.natLE (Q.toTerm.realize v) (R.toTerm.realize v) := by
        rw [realize_eq_finsetSum_commWordSupport Q.toTerm, AddIdempSemiring.finsetSum_natLE_iff]
        intro u hu; rw [QuadraticRep.commWordSupport_toTerm, Finset.mem_union] at hu
        rcases hu with huC | huUV
        · obtain ⟨y, hyC, rfl⟩ := Finset.mem_image.mp huC
          have hle_yr := commWord_eval_natLE_realize R.toTerm v (w := powPos (CommWord.of y) R.r)
            (by rw [NormalRep.commWordSupport_toTerm, Finset.mem_union, Finset.mem_union]
                exact Or.inl (Or.inr (Finset.mem_image_of_mem _ hyC)))
          rcases R.hr with hr2 | hr3
          · rwa [hr2] at hle_yr
          · rw [hr3] at hle_yr
            change AddIdempSemiring.natLE
              ((CommWord.of y * CommWord.of y * CommWord.of y).eval v) _ at hle_yr
            simp only [CommWord.eval_mul, CommWord.eval_of] at hle_yr
            exact AddIdempSemiring.natLE_trans
              (natLE_mul_left_of_mem_varK hSK (v y * v y) (v y)) hle_yr
        · exact commWord_eval_natLE_realize R.toTerm v
            (by rw [NormalRep.commWordSupport_toTerm, Finset.mem_union]; exact Or.inr huUV)
      have h_le_t : AddIdempSemiring.natLE (hTerm.realize v) (t.realize v) := by
        rw [realize_eq_finsetSum_commWordSupport hTerm, AddIdempSemiring.finsetSum_natLE_iff]
        intro w hw; rw [hsupp_h] at hw; rcases Finset.mem_union.mp hw with hwQT | hwE
        · obtain ⟨x, hxQT, rfl⟩ := Finset.mem_image.mp hwQT
          rcases Finset.mem_union.mp hxQT with hxQ | hxT
          · exact commWord_eval_natLE_realize t v (Finset.mem_filter.mp hxQ).2
          · obtain ⟨_, w₀, hw₀, h3, hxw₀⟩ := Finset.mem_filter.mp hxT
            have h1 : AddIdempSemiring.natLE (powPos (v x) 3) (w₀.eval v) := by
              rw [eval_long_word_of_mem_varK hSK v h3]
              exact AddIdempSemiring.natLE_finsetSum w₀.content_nonempty
                (fun z ↦ powPos (v z) 3) hxw₀
            simpa using AddIdempSemiring.natLE_trans
              (natLE_mul_left_of_mem_varK hSK (v x * v x) (v x))
              (AddIdempSemiring.natLE_trans h1 (commWord_eval_natLE_realize t v hw₀))
        · exact commWord_eval_natLE_realize t v (Finset.mem_filter.mp hwE).1
      refine AddIdempSemiring.natLE_antisymm ?_ ?_
      · rw [realize_eq_finsetSum_commWordSupport t, AddIdempSemiring.finsetSum_natLE_iff]
        intro w hwW
        by_cases h3 : 3 ≤ w.length
        · have hwT : w.content ⊆ Tset := fun x hxw ↦
            Finset.mem_filter.mpr ⟨mem_varFinset_of_mem_commWordSupport hwW hxw, w, hwW, h3, hxw⟩
          have hTne : Tset.Nonempty := w.content_nonempty.mono hwT
          have hr3 : R.r = 3 := by simp [R, r, hTne]
          rw [eval_long_word_of_mem_varK hSK v h3, AddIdempSemiring.finsetSum_natLE_iff]
          intro x hxw
          have hle := commWord_eval_natLE_realize R.toTerm v (w := powPos (CommWord.of x) R.r) (by
            rw [NormalRep.commWordSupport_toTerm, Finset.mem_union, Finset.mem_union]
            exact Or.inl (Or.inr (Finset.mem_image_of_mem _
              (hQT_sub_C (Finset.mem_union_right _ (hwT hxw))))))
          rw [hr3] at hle; simpa [powPos_three_eq] using hle
        · have h12 : w.length = 1 ∨ w.length = 2 := by have := w.one_le_length; omega
          rcases h12 with h1 | h2
          · obtain ⟨x, rfl⟩ := eq_of_of_length_eq_one h1
            by_cases hxL : x ∈ L
            · exact commWord_eval_natLE_realize R.toTerm v (by
                rw [NormalRep.commWordSupport_toTerm, Finset.mem_union, Finset.mem_union]
                exact Or.inl (Or.inl (Finset.mem_image_of_mem _ hxL)))
            · obtain ⟨w', hw', hxw'⟩ := hNL_sub x
                (Finset.mem_sdiff.mpr ⟨mem_varFinset_of_mem_commWordSupport hwW (by simp), hxL⟩)
              have hfac : (CommWord.of x).IsFactorOf w' := by
                rw [CommWord.isFactorOf_iff_forall_count_le]; intro z
                rcases eq_or_ne z x with rfl | hzx
                · simpa using Nat.succ_le_of_lt (CommWord.mem_content_iff_count_pos.mp hxw')
                · simp [Ne.symm hzx]
              exact AddIdempSemiring.natLE_trans (eval_factor_natLE_of_mem_varK hSK v hfac)
                (AddIdempSemiring.natLE_trans
                  (hQ_eval ▸ commWord_eval_natLE_realize hTerm v (hsupp_h ▸ hw')) hleQ_R)
          · exact AddIdempSemiring.natLE_trans
              (hQ_eval ▸ commWord_eval_natLE_realize hTerm v (hsupp_h ▸ hw_len2_mem w hwW h2))
              hleQ_R
      · rw [realize_eq_finsetSum_commWordSupport R.toTerm, AddIdempSemiring.finsetSum_natLE_iff]
        intro u hu; rw [NormalRep.commWordSupport_toTerm, Finset.mem_union, Finset.mem_union] at hu
        rcases hu with (huL | huC) | huUV
        · obtain ⟨x, hxL, rfl⟩ := Finset.mem_image.mp huL
          have hxvar := (Finset.mem_filter.mp hxL).1
          rw [varFinset_eq_biUnion_content, Finset.mem_biUnion] at hxvar
          obtain ⟨w, hwW, hxw⟩ := hxvar
          exact commWord_eval_natLE_realize t v (((Finset.mem_filter.mp hxL).2 w hwW hxw) ▸ hwW)
        · obtain ⟨x, hxC, rfl⟩ := Finset.mem_image.mp huC
          have hxsq_le : AddIdempSemiring.natLE (v x * v x) (t.realize v) :=
            AddIdempSemiring.natLE_trans
              (by simpa using commWord_eval_natLE_realize Q.toTerm v
                    (w := CommWord.of x * CommWord.of x)
                    (by rw [QuadraticRep.commWordSupport_toTerm, Finset.mem_union]
                        exact Or.inl (Finset.mem_image_of_mem _ hxC)))
              (hQ_eval ▸ h_le_t)
          by_cases hT : Tset.Nonempty
          · obtain ⟨z, hzT⟩ := hT
            obtain ⟨_, w₀, hw₀, h3, hzw₀⟩ := Finset.mem_filter.mp hzT
            have h1 : AddIdempSemiring.natLE (powPos (v z) 3) (w₀.eval v) := by
              rw [eval_long_word_of_mem_varK hSK v h3]
              exact AddIdempSemiring.natLE_finsetSum w₀.content_nonempty
                (fun y ↦ powPos (v y) 3) hzw₀
            have hsum_le : AddIdempSemiring.natLE (powPos (v z) 3 + powPos (v x) 3)
                (t.realize v) := by
              rw [← powPos_three_add_sq_of_mem_varK hSK (v z) (v x)]
              exact AddIdempSemiring.add_natLE_iff.mpr
                ⟨AddIdempSemiring.natLE_trans h1 (commWord_eval_natLE_realize t v hw₀), hxsq_le⟩
            have hTne : Tset.Nonempty := ⟨z, hzT⟩
            have hr3 : R.r = 3 := by simp [R, r, hTne]
            rw [hr3]; simpa [powPos_three_eq] using
              AddIdempSemiring.natLE_trans (AddIdempSemiring.natLE_add_right _ _) hsum_le
          · have hr2 : R.r = 2 := by simp [R, r, hT]
            rw [hr2]; simpa using hxsq_le
        · exact AddIdempSemiring.natLE_trans
            (commWord_eval_natLE_realize Q.toTerm v
              (by rw [QuadraticRep.commWordSupport_toTerm, Finset.mem_union]; exact Or.inr huUV))
            (hQ_eval ▸ h_le_t)
    · intro i w hwW ⟨z, hz_inter⟩
      obtain ⟨hzUV, hzw⟩ := Finset.mem_inter.mp hz_inter
      change z ∈ Q.U i ∪ Q.V i at hzUV
      have hznotC : z ∉ Q.C := (Finset.mem_union.mp hzUV).elim
        (fun hzU ↦ Finset.disjoint_right.mp (Q.disj_C_U i) hzU)
        (fun hzV ↦ Finset.disjoint_right.mp (Q.disj_C_V i) hzV)
      by_cases h1 : w.length = 1; · exact Or.inl h1
      right
      have hnot3 : ¬ 3 ≤ w.length := fun h3 ↦ hznotC <| hQT_sub_C <| Finset.mem_union_right _ <|
        Finset.mem_filter.mpr ⟨mem_varFinset_of_mem_commWordSupport hwW hzw, w, hwW, h3, hzw⟩
      obtain ⟨a, b, rfl⟩ :=
        eq_mul_of_length_eq_two (by have := w.one_le_length; omega : w.length = 2)
      have hab_ne : a ≠ b := by
        rintro rfl; have hza : z = a := by simpa using hzw
        subst hza
        exact hznotC <| hQT_sub_C <| Finset.mem_union_left _ <|
          Finset.mem_filter.mpr ⟨mem_varFinset_of_mem_commWordSupport hwW (by simp), hwW⟩
      have hwE : CommWord.of a * CommWord.of b ∈ Eset := Finset.mem_filter.mpr ⟨hwW, rfl, by
        rw [CommWord.isLinear_iff_count_le_one]; intro u
        rcases eq_or_ne u a with rfl | hua; · simp [hab_ne.symm]
        rcases eq_or_ne u b with rfl | hub; · simp [hab_ne]
        simp [Ne.symm hua, Ne.symm hub]⟩
      have hzab : z = a ∨ z = b := by simpa using hzw
      rcases hQpair a b (Finset.mem_union_right _ hwE) with ⟨haC, hbC⟩ | ⟨j, hpair⟩
      · exact (hznotC (hzab.elim (fun h ↦ h ▸ haC) (fun h ↦ h ▸ hbC))).elim
      · have hij : j = i := by
          by_contra hij
          have hzj : z ∈ Q.U j ∪ Q.V j := by
            rcases hpair with ⟨haU, hbV⟩ | ⟨hbU, haV⟩ <;> rcases hzab with rfl | rfl
            · exact Finset.mem_union_left _ haU
            · exact Finset.mem_union_right _ hbV
            · exact Finset.mem_union_right _ haV
            · exact Finset.mem_union_left _ hbU
          have hdisj_ji : Disjoint (Q.U j ∪ Q.V j) (Q.U i ∪ Q.V i) := by
            simp only [Finset.disjoint_union_left, Finset.disjoint_union_right]
            exact ⟨⟨Q.disj_U hij, (Q.disj_U_V i j).symm⟩, ⟨Q.disj_U_V j i, Q.disj_V hij⟩⟩
          exact Finset.disjoint_left.mp hdisj_ji hzj hzUV
        subst hij
        exact hpair.elim (fun ⟨haU, hbV⟩ ↦ ⟨a, haU, b, hbV, rfl⟩)
          (fun ⟨hbU, haV⟩ ↦ ⟨b, hbU, a, haV, mul_comm _ _⟩)
    · rintro ⟨w, hwW, h3⟩; obtain ⟨x, hxw⟩ := w.content_nonempty
      have hTne : Tset.Nonempty :=
        ⟨x, Finset.mem_filter.mpr ⟨mem_varFinset_of_mem_commWordSupport hwW hxw, w, hwW, h3, hxw⟩⟩
      simp [R, r, hTne]
  · rw [Finset.not_nonempty_iff_eq_empty] at hNL
    have hL_eq : L = t.varFinset :=
      Finset.Subset.antisymm (Finset.filter_subset _ _) (Finset.sdiff_eq_empty_iff_subset.mp hNL)
    let R : NormalRep α :=
      { r := 2, m := 0, L := L, C := ∅, U := Fin.elim0, V := Fin.elim0, hr := Or.inl rfl
        nonempty_U := fun i ↦ i.elim0, nonempty_V := fun i ↦ i.elim0
        nonempty_vars := Or.inl (hL_eq ▸ AddIdempSemiring.varFinset_nonempty t)
        disj_L_C := Finset.disjoint_empty_right _
        disj_L_U := fun i ↦ i.elim0, disj_L_V := fun i ↦ i.elim0
        disj_C_U := fun i ↦ i.elim0, disj_C_V := fun i ↦ i.elim0
        disj_U_V := fun i ↦ i.elim0, disj_U := fun i ↦ i.elim0, disj_V := fun i ↦ i.elim0 }
    have hsupp_eq : commWordSupport t = commWordSupport R.toTerm := by
      rw [NormalRep.commWordSupport_toTerm]; ext w
      simp only [R, Finset.image_empty, Finset.union_empty, Finset.univ_eq_empty,
        Finset.biUnion_empty, Finset.mem_image]
      refine ⟨fun hwW ↦ ?_, ?_⟩
      · obtain ⟨x, hxw⟩ := w.content_nonempty
        have hxL : x ∈ L := hL_eq ▸ mem_varFinset_of_mem_commWordSupport hwW hxw
        exact ⟨x, hxL, ((Finset.mem_filter.mp hxL).2 w hwW hxw).symm⟩
      · rintro ⟨x, hxL, rfl⟩
        have hxvar := (Finset.mem_filter.mp hxL).1
        rw [varFinset_eq_biUnion_content, Finset.mem_biUnion] at hxvar
        obtain ⟨w', hw'W, hxw'⟩ := hxvar
        exact ((Finset.mem_filter.mp hxL).2 w' hw'W hxw') ▸ hw'W
    refine ⟨R, by simp [NormalRep.vars_def, R, hL_eq],
      (derives_commAiAxioms_of_commWordSupport_eq hsupp_eq).mono
        (Finset.coe_subset.mpr <| (Finset.subset_insert _ _).trans <|
          (Finset.subset_insert _ _).trans (Finset.subset_insert _ _)),
      fun x hxL w hwW hxw ↦ (Finset.mem_filter.mp hxL).2 w hwW hxw, fun i ↦ i.elim0, ?_⟩
    rintro ⟨w, hwW, h3⟩; obtain ⟨x, hxw⟩ := w.content_nonempty
    have hxL : x ∈ L := hL_eq ▸ mem_varFinset_of_mem_commWordSupport hwW hxw
    rw [(Finset.mem_filter.mp hxL).2 w hwW hxw] at h3; simp at h3

/-- Normal-form representation theorem in `varK`: every term `t` is equivalent modulo `sigmaK` to
`R.toTerm` for some `R : NormalRep α` partitioning `t.varFinset`. -/
theorem exists_normalRep {α : Type} [LinearOrder α] (t : addIdempSemiring.Term α) :
    ∃ R : NormalRep α,
      R.vars = t.varFinset ∧
      Derives (sigmaK : Set addIdempSemiring.FinEquation) t R.toTerm :=
  let ⟨R, h1, h2, _, _, _⟩ := exists_normalRep_with_support_props t
  ⟨R, h1, h2⟩

end NormalRepresentations

/-! ### Ten-Variable Reduction, Subvariety Lattice, and Finite Basis -/

section SubvarietiesOfVarK

/-- A commutative word `w` is a reduced right-hand-side word in `varK` if `w.length ≤ 2` or
`w = x^3` for some variable `x`. -/
def IsReducedRhsWord {α : Type*} (w : CommWord α) : Prop :=
  w.length ≤ 2 ∨ ∃ x : α, w = powPos (CommWord.of x) 3

/-- Definitional equality for `IsReducedRhsWord`. -/
theorem isReducedRhsWord_def {α : Type*} (w : CommWord α) :
    IsReducedRhsWord w = (w.length ≤ 2 ∨ ∃ x : α, w = powPos (CommWord.of x) 3) := rfl

/-- Equivalence characterization of `IsReducedRhsWord`. -/
@[simp, grind =] theorem isReducedRhsWord_iff {α : Type*} {w : CommWord α} :
    IsReducedRhsWord w ↔ w.length ≤ 2 ∨ ∃ x : α, w = powPos (CommWord.of x) 3 := Iff.rfl

private lemma card_content_le_two {α : Type*} [DecidableEq α] {w : CommWord α}
    (hw : IsReducedRhsWord w) : w.content.card ≤ 2 := by
  rcases hw with hle | ⟨x, rfl⟩
  · have h12 : w.length = 1 ∨ w.length = 2 := by have := w.one_le_length; omega
    rcases h12 with h1 | h2
    · obtain ⟨a, rfl⟩ := eq_of_of_length_eq_one h1; simp
    · obtain ⟨a, b, rfl⟩ := eq_mul_of_length_eq_two h2
      simpa using (Finset.card_union_le {a} {b}).trans (by simp)
  · have hc : (powPos (CommWord.of x) 3).content = {x} := by
      change (CommWord.of x * CommWord.of x * CommWord.of x).content = {x}; simp
    simp [hc]

private lemma eval_congr_content {S α : Type*} [AddIdempSemiring S] [IsCommMul S]
    [DecidableEq α] {v₁ v₂ : α → S} {w : CommWord α}
    (h : ∀ x ∈ w.content, v₁ x = v₂ x) : w.eval v₁ = w.eval v₂ := by
  induction w using CommWord.recOnMul with
  | of a => exact h a (by simp)
  | mul w₁ w₂ ih₁ ih₂ =>
    simp only [CommWord.eval_mul]
    rw [ih₁ fun x hx ↦ h x (by simp [hx]), ih₂ fun x hx ↦ h x (by simp [hx])]

private lemma natLE_mul_compat {S : Type*} [AddIdempSemiring S] {a₁ a₂ b₁ b₂ : S}
    (ha : AddIdempSemiring.natLE a₁ a₂) (hb : AddIdempSemiring.natLE b₁ b₂) :
    AddIdempSemiring.natLE (a₁ * b₁) (a₂ * b₂) := by
  rw [AddIdempSemiring.natLE_iff] at ha hb ⊢
  calc
    a₁ * b₁ + a₂ * b₂ = a₁ * b₁ + ((a₁ + a₂) * (b₁ + b₂)) := by rw [ha, hb]
    _ = a₁ * b₁ + ((a₁ * b₁ + a₁ * b₂) + (a₂ * b₁ + a₂ * b₂)) := by
      rw [right_distrib, left_distrib, left_distrib]
    _ = (a₁ * b₁ + a₁ * b₂) + (a₂ * b₁ + a₂ * b₂) := by
      rw [← add_assoc (a₁ * b₁) (a₁ * b₁ + a₁ * b₂), ← add_assoc (a₁ * b₁) (a₁ * b₁),
        AddIdempSemiring.add_self]
    _ = (a₁ + a₂) * (b₁ + b₂) := by rw [← left_distrib, ← left_distrib, ← right_distrib]
    _ = a₂ * b₂ := by rw [ha, hb]

private lemma exists_fin2_index {α : Type*} (s : Finset α) (hs : s.card ≤ 2) :
    ∃ (idx : α → Fin 2) (inv : Fin 2 → Option α), ∀ x ∈ s, inv (idx x) = some x := by
  classical
  by_cases hs0 : s.Nonempty
  · obtain ⟨a, ha⟩ := hs0
    by_cases hs1 : (s \ {a}).Nonempty
    · obtain ⟨b, hb⟩ := hs1
      have hba : b ≠ a := by simpa using (Finset.mem_sdiff.mp hb).2
      have hsub : ({a, b} : Finset α) ⊆ s := Finset.insert_subset_iff.mpr
        ⟨ha, Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mp hb).1⟩
      have heq : ({a, b} : Finset α) = s := Finset.eq_of_subset_of_card_le hsub
        (by rw [Finset.card_pair hba.symm]; exact hs)
      refine ⟨fun x ↦ if x = a then 0 else 1, fun k ↦ if k = 0 then some a else some b, ?_⟩
      intro x hx; rw [← heq] at hx; rcases Finset.mem_insert.mp hx with rfl | hxb
      · simp
      · rw [Finset.mem_singleton.mp hxb]; simp [hba]
    · rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hs1
      refine ⟨fun _ ↦ 0, fun k ↦ if k = 0 then some a else none, fun x hx ↦ ?_⟩
      rw [Finset.mem_singleton.mp (hs1 hx)]; simp
  · rw [Finset.not_nonempty_iff_eq_empty] at hs0; subst hs0
    exact ⟨fun _ ↦ 0, fun _ ↦ none, by simp⟩

private lemma exists_fin10_equiv_of_normalRep {α : Type} [LinearOrder α]
    (R : NormalRep α) (w : CommWord α) (hw : IsReducedRhsWord w) :
    ∃ (s₁ s₂ : addIdempSemiring.Term (Fin 10)),
      ∀ B ∈ varK,
        SatisfiesEquation B R.toTerm (AddIdempSemiring.addTerm R.toTerm w.toTerm) ↔
          SatisfiesEquation B s₁ s₂ := by
  classical
  let D := w.content
  obtain ⟨x₀, _⟩ := w.content_nonempty
  obtain ⟨idxD, invD, hinvD⟩ := exists_fin2_index D (card_content_le_two hw)
  let Iw : Finset (Fin R.m) := Finset.univ.filter fun i ↦ ((R.U i ∪ R.V i) ∩ D).Nonempty
  have hdisj_UV : Pairwise fun i j : Fin R.m ↦ Disjoint (R.U i ∪ R.V i) (R.U j ∪ R.V j) := by
    intro i j hij; simp only [Finset.disjoint_union_left, Finset.disjoint_union_right]
    exact ⟨⟨R.disj_U hij, (R.disj_U_V j i).symm⟩, ⟨R.disj_U_V i j, R.disj_V hij⟩⟩
  have hIw_card : Iw.card ≤ 2 := by
    let pick : Fin R.m → α := fun i ↦
      if h : ((R.U i ∪ R.V i) ∩ D).Nonempty then Classical.choose h else x₀
    have hmaps : ∀ i ∈ Iw, pick i ∈ D := fun i hi ↦ by
      have hne := (Finset.mem_filter.mp hi).2
      simpa [pick, hne] using (Finset.mem_inter.mp (Classical.choose_spec hne)).2
    have hinj : Set.InjOn pick Iw := fun i hi j hj hij_eq ↦ by
      by_contra hij
      have hnei := (Finset.mem_filter.mp hi).2; have hnej := (Finset.mem_filter.mp hj).2
      have hpi : pick i ∈ R.U i ∪ R.V i := by
        simpa [pick, hnei] using (Finset.mem_inter.mp (Classical.choose_spec hnei)).1
      have hpj : pick j ∈ R.U j ∪ R.V j := by
        simpa [pick, hnej] using (Finset.mem_inter.mp (Classical.choose_spec hnej)).1
      exact Finset.disjoint_left.mp (hdisj_UV hij) hpi (hij_eq ▸ hpj)
    exact (Finset.card_le_card_of_injOn pick hmaps hinj).trans (card_content_le_two hw)
  obtain ⟨idxI, invI, hinvI⟩ := exists_fin2_index Iw hIw_card
  let J : Finset (Fin R.m) := Finset.univ \ Iw
  let f : α → Fin 10 := fun x ↦
    if x ∈ D then ⟨(idxD x).1, by omega⟩
    else if x ∈ R.L then 2
    else if x ∈ R.C then 3
    else if hU : ∃ i, x ∈ R.U i then
      let i := Classical.choose hU
      if i ∈ Iw then ⟨4 + 2 * (idxI i).1, by omega⟩ else 8
    else if hV : ∃ i, x ∈ R.V i then
      let i := Classical.choose hV
      if i ∈ Iw then ⟨5 + 2 * (idxI i).1, by omega⟩ else 9
    else 0
  let s₁ := R.toTerm.relabel f
  let s₂ := (AddIdempSemiring.addTerm R.toTerm w.toTerm).relabel f
  refine ⟨s₁, s₂, fun B hBK ↦ ⟨fun hsat val ↦ ?_, fun hsat ↦ ?_⟩⟩
  · simp only [s₁, s₂, Term.realize_relabel]; exact hsat (val ∘ f)
  · rcases exists_addIdempSemiring_of_mem_varK hBK with ⟨inst1, hstr, hc⟩
    rcases B with ⟨β, str⟩; dsimp only at inst1 hstr hc hBK hsat ⊢; subst hstr; let _ := inst1
    intro v
    let s₀ : β := v x₀
    let uVal (k : Fin 2) : β := match invI k with
      | some i =>
        if h : (R.U i \ D).Nonempty then AddIdempSemiring.finsetSum (R.U i \ D) h v else s₀
      | none => s₀
    let vVal (k : Fin 2) : β := match invI k with
      | some i =>
        if h : (R.V i \ D).Nonempty then AddIdempSemiring.finsetSum (R.V i \ D) h v else s₀
      | none => s₀
    let val : Fin 10 → β := fun k ↦
      if hk2 : k.1 < 2 then
        match invD ⟨k.1, hk2⟩ with | some x => v x | none => s₀
      else if k.1 = 2 then
        if h : (R.L \ D).Nonempty then AddIdempSemiring.finsetSum (R.L \ D) h v else s₀
      else if k.1 = 3 then
        if h : (R.C \ D).Nonempty then AddIdempSemiring.finsetSum (R.C \ D) h v else s₀
      else if k.1 = 4 then uVal 0
      else if k.1 = 5 then vVal 0
      else if k.1 = 6 then uVal 1
      else if k.1 = 7 then vVal 1
      else if k.1 = 8 then
        if hJ : J.Nonempty then AddIdempSemiring.finsetSum (R.U (Classical.choose hJ))
          (R.nonempty_U _) v else s₀
      else
        if hJ : J.Nonempty then AddIdempSemiring.finsetSum (R.V (Classical.choose hJ))
          (R.nonempty_V _) v else s₀
    have hval_D : ∀ x ∈ D, val (f x) = v x := fun x hxD ↦ by
      have hfx : f x = ⟨(idxD x).1, by omega⟩ := by simp [f, hxD]
      have hval_d : ∀ k : Fin 2, val ⟨k.1, by omega⟩ =
          match invD k with | some y => v y | none => s₀ := fun k ↦ by fin_cases k <;> rfl
      rw [hfx, hval_d (idxD x), hinvD x hxD]
    have hw_eq : w.eval (val ∘ f) = w.eval v := eval_congr_content hval_D
    have hle_R : AddIdempSemiring.natLE (R.toTerm.realize (val ∘ f)) (R.toTerm.realize v) := by
      rw [realize_eq_finsetSum_commWordSupport R.toTerm (val ∘ f),
        AddIdempSemiring.finsetSum_natLE_iff]
      intro u hu; rw [NormalRep.commWordSupport_toTerm, Finset.mem_union, Finset.mem_union] at hu
      rcases hu with (huL | huC) | huUV
      · obtain ⟨x, hxL, rfl⟩ := Finset.mem_image.mp huL
        simp only [CommWord.eval_of, Function.comp_apply]
        by_cases hxD : x ∈ D
        · rw [hval_D x hxD]
          simpa using commWord_eval_natLE_realize R.toTerm v (w := CommWord.of x) (by
            rw [NormalRep.commWordSupport_toTerm, Finset.mem_union, Finset.mem_union]
            exact Or.inl (Or.inl (Finset.mem_image_of_mem _ hxL)))
        · have hneL : (R.L \ D).Nonempty := ⟨x, Finset.mem_sdiff.mpr ⟨hxL, hxD⟩⟩
          have hfx : f x = 2 := by simp [f, hxD, hxL]
          have hv2 : val 2 = AddIdempSemiring.finsetSum (R.L \ D) hneL v := by simp [val, hneL]
          rw [hfx, hv2, AddIdempSemiring.finsetSum_natLE_iff]
          intro y hy
          simpa using commWord_eval_natLE_realize R.toTerm v (w := CommWord.of y) (by
            rw [NormalRep.commWordSupport_toTerm, Finset.mem_union, Finset.mem_union]
            exact Or.inl (Or.inl (Finset.mem_image_of_mem _ (Finset.mem_sdiff.mp hy).1)))
      · obtain ⟨x, hxC, rfl⟩ := Finset.mem_image.mp huC
        have hpow_eval : ∀ (z : α) (g : α → β),
            (powPos (CommWord.of z) R.r).eval g = powPos (g z) R.r := fun z g ↦ by
          rcases R.hr with hr | hr <;> rw [hr]
          · simp
          · change (CommWord.of z * CommWord.of z * CommWord.of z).eval g = _
            simp [powPos_three_eq]
        rw [hpow_eval x]
        have hxC_le : ∀ y ∈ R.C, AddIdempSemiring.natLE (powPos (v y) R.r) (R.toTerm.realize v) :=
          fun y hyC ↦ by
            rw [← hpow_eval y v]
            exact commWord_eval_natLE_realize R.toTerm v (by
              rw [NormalRep.commWordSupport_toTerm, Finset.mem_union, Finset.mem_union]
              exact Or.inl (Or.inr (Finset.mem_image_of_mem _ hyC)))
        by_cases hxD : x ∈ D
        · simp only [Function.comp_apply, hval_D x hxD]; exact hxC_le x hxC
        · have hxL : x ∉ R.L := Finset.disjoint_right.mp R.disj_L_C hxC
          have hneC : (R.C \ D).Nonempty := ⟨x, Finset.mem_sdiff.mpr ⟨hxC, hxD⟩⟩
          have hfx : f x = 3 := by simp [f, hxD, hxL, hxC]
          have hv3 : val 3 = AddIdempSemiring.finsetSum (R.C \ D) hneC v := by simp [val, hneC]
          simp only [Function.comp_apply, hfx, hv3]
          rw [powPos_finsetSum_of_mem_varK hBK (R.C \ D) hneC v R.hr,
            AddIdempSemiring.finsetSum_natLE_iff]
          exact fun y hy ↦ hxC_le y (Finset.mem_sdiff.mp hy).1
      · obtain ⟨i, _, hw_i⟩ := Finset.mem_biUnion.mp huUV
        obtain ⟨_, huU, _, hvV, rfl⟩ := mem_mulCommFinset.mp hw_i
        obtain ⟨a, haU, rfl⟩ := Finset.mem_image.mp huU
        obtain ⟨b, hbV, rfl⟩ := Finset.mem_image.mp hvV
        simp only [CommWord.eval_mul, CommWord.eval_of, Function.comp_apply]
        have ha_notL : a ∉ R.L := Finset.disjoint_right.mp (R.disj_L_U i) haU
        have ha_notC : a ∉ R.C := Finset.disjoint_right.mp (R.disj_C_U i) haU
        have hb_notL : b ∉ R.L := Finset.disjoint_right.mp (R.disj_L_V i) hbV
        have hb_notC : b ∉ R.C := Finset.disjoint_right.mp (R.disj_C_V i) hbV
        have hb_notU : ¬ ∃ j, b ∈ R.U j := fun ⟨j, hbj⟩ ↦
          Finset.disjoint_left.mp (R.disj_U_V j i) hbj hbV
        have hexU : ∃ j, a ∈ R.U j := ⟨i, haU⟩
        have hchU : Classical.choose hexU = i := by
          by_contra hij
          exact Finset.disjoint_left.mp (R.disj_U hij) (Classical.choose_spec hexU) haU
        have hexV : ∃ j, b ∈ R.V j := ⟨i, hbV⟩
        have hchV : Classical.choose hexV = i := by
          by_contra hij
          exact Finset.disjoint_left.mp (R.disj_V hij) (Classical.choose_spec hexV) hbV
        have hprod_le : ∀ j : Fin R.m,
            AddIdempSemiring.natLE
              (AddIdempSemiring.finsetSum (R.U j) (R.nonempty_U j) v *
                AddIdempSemiring.finsetSum (R.V j) (R.nonempty_V j) v)
              (R.toTerm.realize v) := fun j ↦ by
          rw [AddIdempSemiring.finsetSum_mul, AddIdempSemiring.finsetSum_natLE_iff]
          intro x hxU; rw [AddIdempSemiring.mul_finsetSum, AddIdempSemiring.finsetSum_natLE_iff]
          intro y hyV
          simpa using commWord_eval_natLE_realize R.toTerm v (w := CommWord.of x * CommWord.of y)
            (by rw [NormalRep.commWordSupport_toTerm, Finset.mem_union]
                exact Or.inr (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j,
                  mem_mulCommFinset.mpr ⟨_, Finset.mem_image_of_mem _ hxU,
                    _, Finset.mem_image_of_mem _ hyV, rfl⟩⟩))
        have hval_u : ∀ k : Fin 2, val ⟨4 + 2 * k.1, by omega⟩ = uVal k := fun k ↦ by
          fin_cases k <;> rfl
        have hval_v : ∀ k : Fin 2, val ⟨5 + 2 * k.1, by omega⟩ = vVal k := fun k ↦ by
          fin_cases k <;> rfl
        by_cases hiw : i ∈ Iw
        · have ha_le : AddIdempSemiring.natLE (val (f a))
              (AddIdempSemiring.finsetSum (R.U i) (R.nonempty_U i) v) := by
            by_cases haD : a ∈ D
            · rw [hval_D a haD]; exact AddIdempSemiring.natLE_finsetSum (R.nonempty_U i) v haU
            · have hneU : (R.U i \ D).Nonempty := ⟨a, Finset.mem_sdiff.mpr ⟨haU, haD⟩⟩
              have hfa : f a = ⟨4 + 2 * (idxI i).1, by omega⟩ := by
                simp [f, haD, ha_notL, ha_notC, hexU, hchU, hiw]
              rw [hfa, hval_u (idxI i)]; dsimp only [uVal]; rw [hinvI i hiw]
              simp only [hneU, ↓reduceDIte, AddIdempSemiring.finsetSum_natLE_iff]
              exact fun x hx ↦ AddIdempSemiring.natLE_finsetSum _ v (Finset.mem_sdiff.mp hx).1
          have hb_le : AddIdempSemiring.natLE (val (f b))
              (AddIdempSemiring.finsetSum (R.V i) (R.nonempty_V i) v) := by
            by_cases hbD : b ∈ D
            · rw [hval_D b hbD]; exact AddIdempSemiring.natLE_finsetSum (R.nonempty_V i) v hbV
            · have hneV : (R.V i \ D).Nonempty := ⟨b, Finset.mem_sdiff.mpr ⟨hbV, hbD⟩⟩
              have hfb : f b = ⟨5 + 2 * (idxI i).1, by omega⟩ := by
                simp [f, hbD, hb_notL, hb_notC, hb_notU, hexV, hchV, hiw]
              rw [hfb, hval_v (idxI i)]; dsimp only [vVal]; rw [hinvI i hiw]
              simp only [hneV, ↓reduceDIte, AddIdempSemiring.finsetSum_natLE_iff]
              exact fun y hy ↦ AddIdempSemiring.natLE_finsetSum _ v (Finset.mem_sdiff.mp hy).1
          exact AddIdempSemiring.natLE_trans (natLE_mul_compat ha_le hb_le) (hprod_le i)
        · have hiJ : i ∈ J := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hiw⟩
          have hneJ : J.Nonempty := ⟨i, hiJ⟩
          have hnot_inter : ¬ ((R.U i ∪ R.V i) ∩ D).Nonempty := fun h ↦
            hiw (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
          have haD : a ∉ D := fun haD ↦ hnot_inter ⟨a, Finset.mem_inter.mpr
            ⟨Finset.mem_union_left _ haU, haD⟩⟩
          have hbD : b ∉ D := fun hbD ↦ hnot_inter ⟨b, Finset.mem_inter.mpr
            ⟨Finset.mem_union_right _ hbV, hbD⟩⟩
          have hfa : f a = 8 := by simp [f, haD, ha_notL, ha_notC, hexU, hchU, hiw]
          have hfb : f b = 9 := by simp [f, hbD, hb_notL, hb_notC, hb_notU, hexV, hchV, hiw]
          rw [hfa, hfb]
          have hv8 : val 8 = AddIdempSemiring.finsetSum (R.U (Classical.choose hneJ))
              (R.nonempty_U _) v := by simp [val, hneJ]
          have hv9 : val 9 = AddIdempSemiring.finsetSum (R.V (Classical.choose hneJ))
              (R.nonempty_V _) v := by simp [val, hneJ]
          rw [hv8, hv9]; exact hprod_le (Classical.choose hneJ)
    have hsat_val := hsat val
    change s₁.realize val = s₂.realize val at hsat_val
    simp only [s₁, s₂, Term.realize_relabel, AddIdempSemiring.realize_addTerm,
      CommWord.realize_toTerm, hw_eq] at hsat_val
    have hw_le : AddIdempSemiring.natLE (w.eval v) (R.toTerm.realize (val ∘ f)) := by
      rw [AddIdempSemiring.natLE_iff, add_comm]; exact hsat_val.symm
    have hw_le_R := AddIdempSemiring.natLE_trans hw_le hle_R
    rw [AddIdempSemiring.realize_addTerm, CommWord.realize_toTerm, eq_comm, add_comm,
      ← AddIdempSemiring.natLE_iff]
    exact hw_le_R

/-- Every normal-form absorption identity `R.toTerm ≈ R.toTerm + w.toTerm` with
`IsReducedRhsWord w` is equivalent within `varK` to a single identity in at most `10`
variables. -/
theorem exists_ten_var_equiv_of_normalRep {α : Type} [LinearOrder α]
    (R : NormalRep α) (w : CommWord α) (hw : IsReducedRhsWord w) :
    ∃ e : addIdempSemiring.FinEquation, e.1 ≤ 10 ∧
      ∀ B ∈ varK,
        SatisfiesEquation B R.toTerm (AddIdempSemiring.addTerm R.toTerm w.toTerm) ↔
          SatisfiesEquation B e.2.1 e.2.2 := by
  obtain ⟨s₁, s₂, h⟩ := exists_fin10_equiv_of_normalRep R w hw
  exact ⟨⟨10, s₁, s₂⟩, le_rfl, h⟩

private def reduceWord {α : Type*} [DecidableEq α] (w : CommWord α) : Finset (CommWord α) :=
  if 3 ≤ w.length then w.content.image (fun x ↦ powPos (CommWord.of x) 3) else {w}

private lemma reduceWord_nonempty {α : Type*} [DecidableEq α] (w : CommWord α) :
    (reduceWord w).Nonempty := by
  unfold reduceWord; split_ifs; · exact w.content_nonempty.image _
  exact Finset.singleton_nonempty w

private lemma reduceWord_isReduced {α : Type*} [DecidableEq α] (w : CommWord α) :
    ∀ u ∈ reduceWord w, IsReducedRhsWord u := by
  intro u hu; unfold reduceWord at hu; split_ifs at hu with h3
  · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hu; exact Or.inr ⟨x, rfl⟩
  · rw [Finset.mem_singleton.mp hu]; exact Or.inl (by omega)

private lemma eval_reduceWord {S : Type} {α : Type*} [AddIdempSemiring S] [IsCommMul S]
    [DecidableEq α] (hS : AddIdempSemiring.bundled S ∈ varK) (v : α → S) (w : CommWord α) :
    w.eval v =
      AddIdempSemiring.finsetSum (reduceWord w) (reduceWord_nonempty w) (CommWord.eval v) := by
  unfold reduceWord; split_ifs with h3
  · rw [eval_long_word_of_mem_varK hS v h3]
    have hpow3 : ∀ x : α, (powPos (CommWord.of x) 3).eval v = powPos (v x) 3 := fun x ↦ by
      change (CommWord.of x * CommWord.of x * CommWord.of x).eval v = _; simp [powPos_three_eq]
    exact AddIdempSemiring.natLE_antisymm
      ((AddIdempSemiring.finsetSum_natLE_iff _ _).mpr fun x hx ↦ by
        rw [← hpow3 x]
        exact AddIdempSemiring.natLE_finsetSum _ (CommWord.eval v) (Finset.mem_image_of_mem _ hx))
      ((AddIdempSemiring.finsetSum_natLE_iff _ _).mpr fun u hu ↦ by
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu; rw [hpow3 x]
        exact AddIdempSemiring.natLE_finsetSum w.content_nonempty (fun y ↦ powPos (v y) 3) hx)
  · simp

private def canonSupport {α : Type*} [DecidableEq α] (t : addIdempSemiring.Term α) :
    Finset (CommWord α) :=
  (commWordSupport t).biUnion reduceWord

private lemma canonSupport_nonempty {α : Type*} [DecidableEq α] (t : addIdempSemiring.Term α) :
    (canonSupport t).Nonempty := by
  obtain ⟨w, hw⟩ := commWordSupport_nonempty t
  obtain ⟨u, hu⟩ := reduceWord_nonempty w
  exact ⟨u, Finset.mem_biUnion.mpr ⟨w, hw, hu⟩⟩

private lemma canonSupport_isReduced {α : Type*} [DecidableEq α] (t : addIdempSemiring.Term α) :
    ∀ u ∈ canonSupport t, IsReducedRhsWord u := fun u hu ↦ by
  obtain ⟨w, _, huw⟩ := Finset.mem_biUnion.mp hu; exact reduceWord_isReduced w u huw

private lemma realize_eq_canonSupport {S : Type} {α : Type*} [AddIdempSemiring S] [IsCommMul S]
    [DecidableEq α] (hS : AddIdempSemiring.bundled S ∈ varK) (t : addIdempSemiring.Term α)
    (v : α → S) :
    t.realize v =
      AddIdempSemiring.finsetSum (canonSupport t) (canonSupport_nonempty t) (CommWord.eval v) := by
  rw [realize_eq_finsetSum_commWordSupport]
  refine AddIdempSemiring.natLE_antisymm
    ((AddIdempSemiring.finsetSum_natLE_iff _ _).mpr fun w hw ↦ ?_)
    ((AddIdempSemiring.finsetSum_natLE_iff _ _).mpr fun u hu ↦ ?_)
  · rw [eval_reduceWord hS v w, AddIdempSemiring.finsetSum_natLE_iff]
    exact fun u hu ↦ AddIdempSemiring.natLE_finsetSum _ (CommWord.eval v)
      (Finset.mem_biUnion.mpr ⟨w, hw, hu⟩)
  · obtain ⟨w, hw, huw⟩ := Finset.mem_biUnion.mp hu
    exact AddIdempSemiring.natLE_trans
      (AddIdempSemiring.natLE_finsetSum (reduceWord_nonempty w) (CommWord.eval v) huw)
      (eval_reduceWord hS v w ▸ AddIdempSemiring.natLE_finsetSum _ (CommWord.eval v) hw)

private lemma satisfies_varK_iff_canonSupport_absorb {α : Type*} [LinearOrder α]
    {B : Bundled.{0} addIdempSemiring.Structure} (hBK : B ∈ varK)
    (t₁ t₂ : addIdempSemiring.Term α) :
    SatisfiesEquation B t₁ t₂ ↔
      (∀ w ∈ canonSupport t₂, SatisfiesEquation B t₁ (AddIdempSemiring.addTerm t₁ w.toTerm)) ∧
      (∀ w ∈ canonSupport t₁, SatisfiesEquation B t₂ (AddIdempSemiring.addTerm t₂ w.toTerm)) := by
  rcases exists_addIdempSemiring_of_mem_varK hBK with ⟨inst1, hstr, hc⟩
  rcases B with ⟨β, str⟩; dsimp only at inst1 hstr hc hBK ⊢; subst hstr; let _ := inst1
  have habs : ∀ (s : addIdempSemiring.Term α) (t : addIdempSemiring.Term α),
      (∀ v : α → β, AddIdempSemiring.natLE (t.realize v) (s.realize v)) ↔
        ∀ w ∈ canonSupport t, SatisfiesEquation β s (AddIdempSemiring.addTerm s w.toTerm) := by
    intro s t; constructor
    · intro hle w hw v
      rw [AddIdempSemiring.realize_addTerm, CommWord.realize_toTerm, eq_comm, add_comm,
        ← AddIdempSemiring.natLE_iff]
      exact AddIdempSemiring.natLE_trans
        (realize_eq_canonSupport hBK t v ▸
          AddIdempSemiring.natLE_finsetSum (canonSupport_nonempty t) (CommWord.eval v) hw)
        (hle v)
    · intro hw v; rw [realize_eq_canonSupport hBK t v, AddIdempSemiring.finsetSum_natLE_iff]
      intro w hwm; have hv := hw w hwm v
      rw [AddIdempSemiring.realize_addTerm, CommWord.realize_toTerm] at hv
      rw [AddIdempSemiring.natLE_iff, add_comm]; exact hv.symm
  rw [← habs t₁ t₂, ← habs t₂ t₁]
  exact ⟨fun h ↦ ⟨fun v ↦ (h v).symm ▸ AddIdempSemiring.natLE_refl _,
      fun v ↦ h v ▸ AddIdempSemiring.natLE_refl _⟩,
    fun ⟨h1, h2⟩ v ↦ AddIdempSemiring.natLE_antisymm (h2 v) (h1 v)⟩

private abbrev Idx10 : Type := Fin 10 ⊕ (Fin 10 × Fin 10) ⊕ Fin 10

private def enumReduced10 : Idx10 → CommWord (Fin 10)
  | .inl x => CommWord.of x
  | .inr (.inl p) => CommWord.of p.1 * CommWord.of p.2
  | .inr (.inr x) => powPos (CommWord.of x) 3

private lemma mem_range_enumReduced10 {w : CommWord (Fin 10)} (hw : IsReducedRhsWord w) :
    w ∈ Set.range enumReduced10 := by
  rcases hw with hle | ⟨x, rfl⟩
  · have h12 : w.length = 1 ∨ w.length = 2 := by have := w.one_le_length; omega
    rcases h12 with h1 | h2
    · obtain ⟨x, rfl⟩ := eq_of_of_length_eq_one h1; exact ⟨.inl x, rfl⟩
    · obtain ⟨a, b, rfl⟩ := eq_mul_of_length_eq_two h2; exact ⟨.inr (.inl (a, b)), rfl⟩
  · exact ⟨.inr (.inr x), rfl⟩

private noncomputable def wordFinsetTerm10 (W : Finset (CommWord (Fin 10))) (hW : W.Nonempty) :
    addIdempSemiring.Term (Fin 10) :=
  AddIdempSemiring.termListSum (W.toList.map CommWord.toTerm)
    (List.length_pos_iff_ne_nil.mp (by have := hW.card_pos; simp; omega))

private lemma commWordSupport_wordFinsetTerm10 (W : Finset (CommWord (Fin 10)))
    (hW : W.Nonempty) : commWordSupport (wordFinsetTerm10 W hW) = W := by
  unfold wordFinsetTerm10; rw [commWordSupport_termListSum]; ext w
  rw [mem_foldr_commWordSupport]; simp

private noncomputable def idxSetTerm10 (S : {S : Set Idx10 // S.Nonempty}) :
    addIdempSemiring.Term (Fin 10) := by
  classical
  exact wordFinsetTerm10 (S.1.toFinset.image enumReduced10)
    ((Set.toFinset_nonempty.mpr S.2).image _)

private lemma commWordSupport_idxSetTerm10 (S : {S : Set Idx10 // S.Nonempty}) :
    (commWordSupport (idxSetTerm10 S) : Set (CommWord (Fin 10))) = enumReduced10 '' S.1 := by
  classical
  unfold idxSetTerm10
  rw [commWordSupport_wordFinsetTerm10, Finset.coe_image, Set.coe_toFinset]

private noncomputable def theta10 : Finset addIdempSemiring.FinEquation :=
  (Set.finite_range fun pq : {S : Set Idx10 // S.Nonempty} × {S : Set Idx10 // S.Nonempty} ↦
    (⟨10, idxSetTerm10 pq.1, idxSetTerm10 pq.2⟩ : addIdempSemiring.FinEquation)).toFinset

private lemma arity_eq_ten_of_mem_theta10 {d : addIdempSemiring.FinEquation} (hd : d ∈ theta10) :
    d.1 = 10 := by
  unfold theta10 at hd; rw [Set.Finite.mem_toFinset] at hd
  obtain ⟨_, rfl⟩ := hd; rfl

private lemma exists_mem_theta10_equiv (s₁ s₂ : addIdempSemiring.Term (Fin 10)) :
    ∃ d ∈ theta10, ∀ B ∈ varK, SatisfiesEquation B s₁ s₂ ↔ SatisfiesEquation B d.2.1 d.2.2 := by
  have hpre : ∀ s : addIdempSemiring.Term (Fin 10),
      ∃ S : {S : Set Idx10 // S.Nonempty}, commWordSupport (idxSetTerm10 S) = canonSupport s := by
    intro s
    let S₀ : Set Idx10 := enumReduced10 ⁻¹' (canonSupport s : Set (CommWord (Fin 10)))
    obtain ⟨w₀, hw₀⟩ := canonSupport_nonempty s
    obtain ⟨i₀, hi₀⟩ := mem_range_enumReduced10 (canonSupport_isReduced s w₀ hw₀)
    have hne : S₀.Nonempty := ⟨i₀, by
      change enumReduced10 i₀ ∈ (canonSupport s : Set (CommWord (Fin 10))); rw [hi₀]; exact hw₀⟩
    refine ⟨⟨S₀, hne⟩, Finset.coe_inj.mp ?_⟩
    rw [commWordSupport_idxSetTerm10]; ext w; simp only [Set.mem_image, S₀, Set.mem_preimage,
      Finset.mem_coe]
    refine ⟨fun ⟨i, hi, hEq⟩ ↦ hEq ▸ hi, fun hw ↦ ?_⟩
    obtain ⟨i, rfl⟩ := mem_range_enumReduced10 (canonSupport_isReduced s w hw)
    exact ⟨i, hw, rfl⟩
  obtain ⟨S₁, hS₁⟩ := hpre s₁
  obtain ⟨S₂, hS₂⟩ := hpre s₂
  refine ⟨⟨10, idxSetTerm10 S₁, idxSetTerm10 S₂⟩, ?_, fun B hBK ↦ ?_⟩
  · unfold theta10; rw [Set.Finite.mem_toFinset]; exact ⟨(S₁, S₂), rfl⟩
  · rcases exists_addIdempSemiring_of_mem_varK hBK with ⟨inst1, hstr, hc⟩
    rcases B with ⟨β, str⟩; dsimp only at inst1 hstr hc hBK ⊢; subst hstr; let _ := inst1
    have heq1 : ∀ v : Fin 10 → β, (idxSetTerm10 S₁).realize v = s₁.realize v := fun v ↦ by
      rw [realize_eq_finsetSum_commWordSupport, realize_eq_canonSupport hBK s₁ v]
      exact AddIdempSemiring.finsetSum_congr _ _ hS₁ fun _ _ ↦ rfl
    have heq2 : ∀ v : Fin 10 → β, (idxSetTerm10 S₂).realize v = s₂.realize v := fun v ↦ by
      rw [realize_eq_finsetSum_commWordSupport, realize_eq_canonSupport hBK s₂ v]
      exact AddIdempSemiring.finsetSum_congr _ _ hS₂ fun _ _ ↦ rfl
    exact ⟨fun h v ↦ by rw [heq1 v, heq2 v]; exact h v,
      fun h v ↦ by rw [← heq1 v, ← heq2 v]; exact h v⟩

private lemma exists_theta10_equiv_finset (e : addIdempSemiring.FinEquation) :
    ∃ Θ : Finset addIdempSemiring.FinEquation, Θ ⊆ theta10 ∧
      ∀ B ∈ varK, SatisfiesEquation B e.2.1 e.2.2 ↔ ∀ d ∈ Θ, SatisfiesEquation B d.2.1 d.2.2 := by
  classical
  rcases e with ⟨n, t₁, t₂⟩
  obtain ⟨R₁, _, hder₁⟩ := exists_normalRep t₁
  obtain ⟨R₂, _, hder₂⟩ := exists_normalRep t₂
  have hsingle : ∀ (R : NormalRep (Fin n)) (w : CommWord (Fin n)), IsReducedRhsWord w →
      ∃ d ∈ theta10, ∀ B ∈ varK,
        SatisfiesEquation B R.toTerm (AddIdempSemiring.addTerm R.toTerm w.toTerm) ↔
          SatisfiesEquation B d.2.1 d.2.2 := fun R w hw ↦ by
    obtain ⟨s₁, s₂, hs⟩ := exists_fin10_equiv_of_normalRep R w hw
    obtain ⟨d, hd, hdeq⟩ := exists_mem_theta10_equiv s₁ s₂
    exact ⟨d, hd, fun B hBK ↦ (hs B hBK).trans (hdeq B hBK)⟩
  let f₁ : {w // w ∈ canonSupport t₂} → addIdempSemiring.FinEquation :=
    fun w ↦ Classical.choose (hsingle R₁ w.1 (canonSupport_isReduced t₂ w.1 w.2))
  let f₂ : {w // w ∈ canonSupport t₁} → addIdempSemiring.FinEquation :=
    fun w ↦ Classical.choose (hsingle R₂ w.1 (canonSupport_isReduced t₁ w.1 w.2))
  let Θ : Finset addIdempSemiring.FinEquation :=
    (canonSupport t₂).attach.image f₁ ∪ (canonSupport t₁).attach.image f₂
  have hΘ_sub : Θ ⊆ theta10 := Finset.union_subset
    (fun d hd ↦ by
      obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hd
      exact (Classical.choose_spec (hsingle R₁ w.1 (canonSupport_isReduced t₂ w.1 w.2))).1)
    (fun d hd ↦ by
      obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hd
      exact (Classical.choose_spec (hsingle R₂ w.1 (canonSupport_isReduced t₁ w.1 w.2))).1)
  refine ⟨Θ, hΘ_sub, fun B hBK ↦ ?_⟩
  have hmodK := mem_modelsFinEquations_iff.mp hBK
  have heq₁ : SatisfiesEquation B t₁ R₁.toTerm := hder₁.sound hmodK
  have heq₂ : SatisfiesEquation B t₂ R₂.toTerm := hder₂.sound hmodK
  have hrw_abs : ∀ (t : addIdempSemiring.Term (Fin n)) (R : NormalRep (Fin n)),
      SatisfiesEquation B t R.toTerm → ∀ w : CommWord (Fin n),
        SatisfiesEquation B t (AddIdempSemiring.addTerm t w.toTerm) ↔
          SatisfiesEquation B R.toTerm (AddIdempSemiring.addTerm R.toTerm w.toTerm) := by
    intro t R htR w
    rcases exists_addIdempSemiring_of_mem_varK hBK with ⟨inst1, hstr, hc⟩
    rcases B with ⟨β, str⟩; dsimp only at inst1 hstr hc htR ⊢; subst hstr; let _ := inst1
    exact ⟨fun h v ↦ by
        have hv := h v
        rwa [AddIdempSemiring.realize_addTerm, htR v, ← AddIdempSemiring.realize_addTerm] at hv,
      fun h v ↦ by
        have hv := h v
        rwa [AddIdempSemiring.realize_addTerm, ← htR v, ← AddIdempSemiring.realize_addTerm] at hv⟩
  rw [satisfies_varK_iff_canonSupport_absorb hBK t₁ t₂]
  refine ⟨fun ⟨h1, h2⟩ d hd ↦ ?_, fun hd ↦ ⟨fun w hw ↦ ?_, fun w hw ↦ ?_⟩⟩
  · rcases Finset.mem_union.mp hd with hd₁ | hd₂
    · obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hd₁
      exact ((Classical.choose_spec (hsingle R₁ w.1 (canonSupport_isReduced t₂ w.1 w.2))).2
        B hBK).mp ((hrw_abs t₁ R₁ heq₁ w.1).mp (h1 w.1 w.2))
    · obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hd₂
      exact ((Classical.choose_spec (hsingle R₂ w.1 (canonSupport_isReduced t₁ w.1 w.2))).2
        B hBK).mp ((hrw_abs t₂ R₂ heq₂ w.1).mp (h2 w.1 w.2))
  · refine (hrw_abs t₁ R₁ heq₁ w).mpr
      (((Classical.choose_spec (hsingle R₁ w (canonSupport_isReduced t₂ w hw))).2 B hBK).mpr ?_)
    exact hd (f₁ ⟨w, hw⟩) (Finset.mem_union_left _
      (Finset.mem_image_of_mem f₁ (Finset.mem_attach _ ⟨w, hw⟩)))
  · refine (hrw_abs t₂ R₂ heq₂ w).mpr
      (((Classical.choose_spec (hsingle R₂ w (canonSupport_isReduced t₁ w hw))).2 B hBK).mpr ?_)
    exact hd (f₂ ⟨w, hw⟩) (Finset.mem_union_right _
      (Finset.mem_image_of_mem f₂ (Finset.mem_attach _ ⟨w, hw⟩)))

private lemma arity_le_four_of_mem_sigmaK : ∀ e ∈ sigmaK, e.1 ≤ 4 := by
  intro e he
  rcases Finset.mem_insert.mp he with rfl | heA
  · decide
  · rcases Finset.mem_insert.mp heA with rfl | heB
    · decide
    · rcases Finset.mem_insert.mp heB with rfl | heC
      · decide
      · exact (arity_le_of_mem_commAiAxioms e heC).trans (by decide)

private lemma eq_aiVarietyModels_sigmaK_union_theta10 {V : AiVariety} (hVK : V ≤ varK) :
    V = aiVarietyModels ((sigmaK : Set addIdempSemiring.FinEquation) ∪
      {d ∈ (theta10 : Set addIdempSemiring.FinEquation) |
        ∀ B ∈ V, SatisfiesEquation B d.2.1 d.2.2}) := by
  apply AiVariety.ext; rw [coe_aiVarietyModels]; ext B; rw [mem_modelsFinEquations_iff]
  refine ⟨fun hBV e he ↦ ?_, fun hmod ↦ ?_⟩
  · rcases he with heK | heΔ
    · exact mem_modelsFinEquations_iff.mp (hVK hBV) e heK
    · exact heΔ.2 B hBV
  · have hBK : B ∈ varK := mem_modelsFinEquations_iff.mpr fun e heK ↦ hmod e (Or.inl heK)
    rw [isEquationalVariety_iff_eq_modelsFinEquations_finEquationalTheory.mp
      V.isEquationalVariety, mem_modelsFinEquations_iff]
    intro e heV; obtain ⟨Θ, hΘsub, hΘeq⟩ := exists_theta10_equiv_finset e
    refine (hΘeq B hBK).mpr fun d hdΘ ↦ hmod d (Or.inr ⟨Finset.mem_coe.mpr (hΘsub hdΘ), ?_⟩)
    exact fun M hMV ↦ (hΘeq M (hVK hMV)).mp (heV M hMV) d hdΘ

/-- Every subvariety `V ≤ varK` has a finite equational basis involving at most `10` variables. -/
theorem exists_finite_basis_le_ten_of_le_varK {V : AiVariety} (hVK : V ≤ varK) :
    ∃ E : Finset addIdempSemiring.FinEquation,
      (∀ e ∈ E, e.1 ≤ 10) ∧ V = aiVarietyModels (E : Set addIdempSemiring.FinEquation) := by
  classical
  let Δ : Finset addIdempSemiring.FinEquation :=
    theta10.filter fun d ↦ ∀ B ∈ V, SatisfiesEquation B d.2.1 d.2.2
  have hcoe : ((sigmaK ∪ Δ : Finset _) : Set addIdempSemiring.FinEquation) =
      (sigmaK : Set _) ∪ {d ∈ (theta10 : Set _) | ∀ B ∈ V, SatisfiesEquation B d.2.1 d.2.2} := by
    ext d; simp [Δ]
  refine ⟨sigmaK ∪ Δ, fun e he ↦ ?_, hcoe ▸ eq_aiVarietyModels_sigmaK_union_theta10 hVK⟩
  rcases Finset.mem_union.mp he with heK | heΔ
  · exact (arity_le_four_of_mem_sigmaK e heK).trans (by decide)
  · rw [arity_eq_ten_of_mem_theta10 (Finset.mem_filter.mp heΔ).1]

/-- The subvariety lattice `SubvarietyLattice varK` of `varK` is finite. -/
theorem finite_subvarietyLattice_varK : Finite (SubvarietyLattice varK) := by
  let φ : SubvarietyLattice varK → Set addIdempSemiring.FinEquation := fun V ↦
    {d ∈ (theta10 : Set addIdempSemiring.FinEquation) |
      ∀ B ∈ V.1, SatisfiesEquation B d.2.1 d.2.2}
  have hrange : (Set.range φ).Finite :=
    (Set.Finite.finite_subsets theta10.finite_toSet).subset <| by
      rintro _ ⟨V, rfl⟩ d hd; exact hd.1
  let ψ : SubvarietyLattice varK → Set.range φ := fun V ↦ ⟨φ V, ⟨V, rfl⟩⟩
  have : Finite (Set.range φ) := hrange.to_subtype
  refine Finite.of_injective ψ fun V₁ V₂ hEq ↦ Subtype.ext ?_
  have hφ : φ V₁ = φ V₂ := Subtype.ext_iff.mp hEq
  rw [eq_aiVarietyModels_sigmaK_union_theta10 V₁.2, eq_aiVarietyModels_sigmaK_union_theta10 V₂.2]
  change aiVarietyModels (_ ∪ φ V₁) = aiVarietyModels (_ ∪ φ V₂); rw [hφ]

/-- The variety `varK` is hereditarily finitely based. -/
theorem isHereditarilyFinitelyBased_varK : IsHereditarilyFinitelyBased (varK : AiClass) := by
  refine ⟨varK.isEquationalVariety, fun W hW hWsub ↦ ?_⟩
  obtain ⟨E, _, hEq⟩ := exists_finite_basis_le_ten_of_le_varK (V := mkAiVariety W hW) hWsub
  exact ⟨(E : Set addIdempSemiring.FinEquation), E.finite_toSet,
    congrArg (fun V : AiVariety ↦ (V : AiClass)) hEq⟩

/-- Relative finite basis property inside `varK`: every identity set `SigmaSet` has a finite subset
`Sigma0` cutting out the same subvariety of `varK`. -/
theorem exists_finset_subset_inf_varK_eq (SigmaSet : Set addIdempSemiring.FinEquation) :
    ∃ Sigma0 : Finset addIdempSemiring.FinEquation,
      (Sigma0 : Set addIdempSemiring.FinEquation) ⊆ SigmaSet ∧
      varK ⊓ aiVarietyModels SigmaSet =
        varK ⊓ aiVarietyModels (Sigma0 : Set addIdempSemiring.FinEquation) := by
  classical
  let Θf : addIdempSemiring.FinEquation → Finset addIdempSemiring.FinEquation :=
    fun e ↦ Classical.choose (exists_theta10_equiv_finset e)
  have hΘf := fun e ↦ Classical.choose_spec (exists_theta10_equiv_finset e)
  let Δ := theta10.filter fun d ↦ ∃ e ∈ SigmaSet, d ∈ Θf e
  let pick : {d // d ∈ Δ} → addIdempSemiring.FinEquation :=
    fun d ↦ Classical.choose (Finset.mem_filter.mp d.2).2
  have hpick : ∀ d : {d // d ∈ Δ}, pick d ∈ SigmaSet ∧ d.1 ∈ Θf (pick d) :=
    fun d ↦ Classical.choose_spec (Finset.mem_filter.mp d.2).2
  let Sigma0 : Finset addIdempSemiring.FinEquation := Δ.attach.image pick
  have hsub : (Sigma0 : Set addIdempSemiring.FinEquation) ⊆ SigmaSet := by
    intro e he; obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he)
    exact (hpick d).1
  refine ⟨Sigma0, hsub, AiVariety.ext ?_⟩
  ext B; simp only [AiVariety.coe_inf, Set.mem_inter_iff, coe_aiVarietyModels,
    mem_modelsFinEquations_iff]
  refine ⟨fun ⟨hBK, hS⟩ ↦ ⟨hBK, fun e he0 ↦ hS e (hsub he0)⟩,
    fun ⟨hBK, h0⟩ ↦ ⟨hBK, fun e heS ↦ ?_⟩⟩
  refine ((hΘf e).2 B hBK).mpr fun d hdΘ ↦ ?_
  have hdΔ : d ∈ Δ := Finset.mem_filter.mpr ⟨(hΘf e).1 hdΘ, e, heS, hdΘ⟩
  have hsat_pick := h0 (pick ⟨d, hdΔ⟩)
    (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_attach _ ⟨d, hdΔ⟩)))
  exact ((hΘf (pick ⟨d, hdΔ⟩)).2 B hBK).mp hsat_pick d (hpick ⟨d, hdΔ⟩).2

end SubvarietiesOfVarK

/-! ### Inclusion `varK ≤ varM` -/

section InclusionVarKLeVarM

private lemma absorb_varK_of_maxPlusNat {n : ℕ} (t : addIdempSemiring.Term (Fin n))
    (q : CommWord (Fin n))
    (hN : SatisfiesEquation MaxPlusNat t (AddIdempSemiring.addTerm t q.toTerm))
    {S : Type} [AddIdempSemiring S] [IsCommMul S] (hSK : AddIdempSemiring.bundled S ∈ varK)
    (val : Fin n → S) :
    AddIdempSemiring.natLE (q.eval val) (t.realize val) := by
  have hsub_var : q.content ⊆ t.varFinset := content_subset_of_satisfies_maxPlusNat hN
  obtain ⟨R, hRvars, hRder, hL_supp, hUV_supp, hr_supp⟩ := exists_normalRep_with_support_props t
  have hR_eval : t.realize val = R.toTerm.realize val :=
    hRder.sound (mem_modelsFinEquations_iff.mp hSK) val
  rw [hR_eval]
  have hN_le : ∀ ν : Fin n → MaxPlusNat,
      (q.eval ν).val ≤ (commWordSupport t).sup' (commWordSupport_nonempty t)
        (fun w ↦ (w.eval ν).val) := fun ν ↦ by
    have hle : AddIdempSemiring.natLE (q.eval ν) (t.realize ν) := by
      rw [AddIdempSemiring.natLE_iff, add_comm, ← CommWord.realize_toTerm,
        ← AddIdempSemiring.realize_addTerm]; exact (hN ν).symm
    rwa [MaxPlusNat.natLE_iff, realize_eq_finsetSum_commWordSupport, MaxPlusNat.val_finsetSum]
      at hle
  have hpart_out : ∀ x₀ ∈ R.vars, x₀ ∉ R.C →
      ∃ D opp : Finset (Fin n), x₀ ∈ D ∧ Disjoint D opp ∧
        (∀ y₀, y₀ ∈ opp → ∃ i : Fin R.m, (x₀ ∈ R.U i ∧ y₀ ∈ R.V i) ∨ (y₀ ∈ R.U i ∧ x₀ ∈ R.V i)) ∧
        ∀ w ∈ commWordSupport t, (D ∩ w.content).Nonempty →
          (∃ a ∈ D, w = CommWord.of a) ∨
            (∃ a ∈ D, ∃ b ∈ opp, w = CommWord.of a * CommWord.of b) := by
    intro x₀ hx₀ hnotC
    rw [NormalRep.vars_def, Finset.mem_union, Finset.mem_union] at hx₀
    rcases hx₀ with (hxL | hxC) | hxUV
    · refine ⟨{x₀}, ∅, Finset.mem_singleton_self _, Finset.disjoint_empty_right _,
        fun _ h ↦ by simp at h, fun w hw ⟨z, hz⟩ ↦ ?_⟩
      have hzx : z = x₀ := Finset.mem_singleton.mp (Finset.mem_inter.mp hz).1
      exact Or.inl ⟨x₀, Finset.mem_singleton_self _,
        hL_supp x₀ hxL w hw (hzx ▸ (Finset.mem_inter.mp hz).2)⟩
    · exact (hnotC hxC).elim
    · obtain ⟨i, _, hx_i⟩ := Finset.mem_biUnion.mp hxUV
      rcases Finset.mem_union.mp hx_i with hxU | hxV
      · refine ⟨R.U i, R.V i, hxU, R.disj_U_V i i, fun y₀ hyV ↦ ⟨i, Or.inl ⟨hxU, hyV⟩⟩,
          fun w hw ⟨z, hz⟩ ↦ ?_⟩
        obtain ⟨hzU, hzw⟩ := Finset.mem_inter.mp hz
        rcases hUV_supp i w hw ⟨z, Finset.mem_inter.mpr ⟨Finset.mem_union_left _ hzU, hzw⟩⟩
          with h1 | ⟨a, haU, b, hbV, rfl⟩
        · obtain ⟨a, rfl⟩ := eq_of_of_length_eq_one h1
          exact Or.inl ⟨a, (by simpa using hzw : z = a) ▸ hzU, rfl⟩
        · exact Or.inr ⟨a, haU, b, hbV, rfl⟩
      · refine ⟨R.V i, R.U i, hxV, (R.disj_U_V i i).symm, fun y₀ hyU ↦ ⟨i, Or.inr ⟨hyU, hxV⟩⟩,
          fun w hw ⟨z, hz⟩ ↦ ?_⟩
        obtain ⟨hzV, hzw⟩ := Finset.mem_inter.mp hz
        rcases hUV_supp i w hw ⟨z, Finset.mem_inter.mpr ⟨Finset.mem_union_right _ hzV, hzw⟩⟩
          with h1 | ⟨a, haU, b, hbV, rfl⟩
        · obtain ⟨a, rfl⟩ := eq_of_of_length_eq_one h1
          exact Or.inl ⟨a, (by simpa using hzw : z = a) ▸ hzV, rfl⟩
        · exact Or.inr ⟨b, hbV, a, haU, mul_comm _ _⟩
  let d : ℕ := (commWordSupport t).sup' (commWordSupport_nonempty t) CommWord.length
  by_cases h3 : 3 ≤ q.length
  · have h3_le_d : 3 ≤ d := by
      let ν : Fin n → MaxPlusNat := fun _ ↦ ⟨1⟩
      have hev : ∀ w : CommWord (Fin n), (w.eval ν).val = w.length := fun w ↦ by
        rw [MaxPlusNat.val_eval_commWord, ← w.sum_count_eq_length]
        exact Finset.sum_congr rfl fun z _ ↦ by simp [ν]
      have hle := hN_le ν
      simp_rw [hev] at hle; exact h3.trans hle
    obtain ⟨w₀, hw₀, h3w₀⟩ : ∃ w₀ ∈ commWordSupport t, 3 ≤ w₀.length := by
      have hlt : 2 < (commWordSupport t).sup' (commWordSupport_nonempty t) CommWord.length := by
        change 2 < d; omega
      obtain ⟨w₀, hw₀, hw₀2⟩ := (Finset.lt_sup'_iff _).mp hlt
      exact ⟨w₀, hw₀, by omega⟩
    have hr3 : R.r = 3 := hr_supp ⟨w₀, hw₀, h3w₀⟩
    have hq_sub_C : q.content ⊆ R.C := by
      intro x₀ hx₀q
      by_contra hnotC
      obtain ⟨D, opp, hx₀D, hdisj, _, hD_supp⟩ :=
        hpart_out x₀ (hRvars ▸ hsub_var hx₀q) hnotC
      let N := d + 1
      let ν : Fin n → MaxPlusNat := fun z ↦ if z ∈ D then ⟨N⟩ else ⟨1⟩
      have hub : (q.eval ν).val ≤ N + 1 :=
        (hN_le ν).trans <| (Finset.sup'_le_iff _ _).mpr fun w hw ↦ by
          by_cases hne : (D ∩ w.content).Nonempty
          · rcases hD_supp w hw hne with ⟨a, haD, rfl⟩ | ⟨a, haD, b, hbO, rfl⟩
            · simp [ν, haD]
            · have hbD : b ∉ D := Finset.disjoint_right.mp hdisj hbO
              simp [ν, haD, hbD]
          · rw [Finset.not_nonempty_iff_eq_empty] at hne
            have h1 : (w.eval ν).val = w.length := by
              rw [MaxPlusNat.val_eval_commWord, ← w.sum_count_eq_length]
              refine Finset.sum_congr rfl fun z hz ↦ ?_
              have hzD : z ∉ D := fun hzD ↦ by
                have hmem : z ∈ (∅ : Finset (Fin n)) := hne ▸ Finset.mem_inter.mpr ⟨hzD, hz⟩
                simp at hmem
              simp [ν, hzD]
            have hwd : w.length ≤ d := Finset.le_sup' CommWord.length hw
            omega
      have hlb : N + 2 ≤ (q.eval ν).val := by
        rw [MaxPlusNat.val_eval_commWord,
          ← Finset.add_sum_erase q.content (fun z ↦ q.count z * (ν z).val) hx₀q]
        have hlen_split : q.length = q.count x₀ + ∑ z ∈ q.content.erase x₀, q.count z := by
          rw [← q.sum_count_eq_length, ← Finset.add_sum_erase q.content q.count hx₀q]
        have hc_pos : 1 ≤ q.count x₀ := CommWord.mem_content_iff_count_pos.mp hx₀q
        have hvx₀ : (ν x₀).val = d + 1 := by simp [ν, hx₀D, N]
        have h1 : d + q.count x₀ ≤ q.count x₀ * (ν x₀).val := by
          rw [hvx₀, mul_add, mul_one]
          exact Nat.add_le_add_right (Nat.le_mul_of_pos_left d hc_pos) _
        have h2 : ∑ z ∈ q.content.erase x₀, q.count z ≤
            ∑ z ∈ q.content.erase x₀, q.count z * (ν z).val :=
          Finset.sum_le_sum fun z _ ↦ by
            have hvz : 1 ≤ (ν z).val := by dsimp [ν]; split_ifs <;> simp; omega
            exact Nat.le_mul_of_pos_right _ hvz
        omega
      omega
    rw [eval_long_word_of_mem_varK hSK val h3, AddIdempSemiring.finsetSum_natLE_iff]
    intro x hxq
    have hle := commWord_eval_natLE_realize R.toTerm val (w := powPos (CommWord.of x) R.r) (by
      rw [NormalRep.commWordSupport_toTerm, Finset.mem_union, Finset.mem_union]
      exact Or.inl (Or.inr (Finset.mem_image_of_mem _ (hq_sub_C hxq))))
    rw [hr3] at hle; simpa [powPos_three_eq] using hle
  · have h12 : q.length = 1 ∨ q.length = 2 := by have := q.one_le_length; omega
    rcases h12 with h1 | h2
    · obtain ⟨x, rfl⟩ := eq_of_of_length_eq_one h1
      have hxR : x ∈ R.toTerm.varFinset := by
        rw [NormalRep.varFinset_toTerm, hRvars]; exact hsub_var (by simp)
      rw [varFinset_eq_biUnion_content, Finset.mem_biUnion] at hxR
      obtain ⟨u, hu, hxu⟩ := hxR
      have hfac : (CommWord.of x).IsFactorOf u := by
        rw [CommWord.isFactorOf_iff_forall_count_le]; intro z
        rcases eq_or_ne z x with rfl | hzx
        · simpa using Nat.succ_le_of_lt (CommWord.mem_content_iff_count_pos.mp hxu)
        · simp [Ne.symm hzx]
      exact AddIdempSemiring.natLE_trans (eval_factor_natLE_of_mem_varK hSK val hfac)
        (commWord_eval_natLE_realize R.toTerm val hu)
    · by_cases hlin : q.IsLinear
      · obtain ⟨x, y, rfl⟩ := eq_mul_of_length_eq_two h2
        have hxy_ne : x ≠ y := by
          rintro rfl; have := (CommWord.isLinear_iff_count_le_one.mp hlin) x; simp at this
        have hx_vars : x ∈ R.vars := hRvars ▸ hsub_var (by simp)
        have hy_vars : y ∈ R.vars := hRvars ▸ hsub_var (by simp)
        have hpow_ge_sq : ∀ z ∈ R.C, AddIdempSemiring.natLE (val z * val z)
            (R.toTerm.realize val) := fun z hzC ↦ by
          have hle := commWord_eval_natLE_realize R.toTerm val (w := powPos (CommWord.of z) R.r)
            (by rw [NormalRep.commWordSupport_toTerm, Finset.mem_union, Finset.mem_union]
                exact Or.inl (Or.inr (Finset.mem_image_of_mem _ hzC)))
          rcases R.hr with hr2 | hr3
          · rwa [hr2] at hle
          · rw [hr3] at hle
            change AddIdempSemiring.natLE
              ((CommWord.of z * CommWord.of z * CommWord.of z).eval val) _ at hle
            simp only [CommWord.eval_mul, CommWord.eval_of] at hle
            exact AddIdempSemiring.natLE_trans
              (natLE_mul_left_of_mem_varK hSK (val z * val z) (val z)) hle
        by_cases hbothC : x ∈ R.C ∧ y ∈ R.C
        · rw [CommWord.eval_mul, CommWord.eval_of, CommWord.eval_of]
          exact AddIdempSemiring.natLE_trans
            (natLE_sq_add_sq_of_mem_varK hSK (val x) (val y))
            (AddIdempSemiring.add_natLE_iff.mpr ⟨hpow_ge_sq x hbothC.1, hpow_ge_sq y hbothC.2⟩)
        · by_cases hpair : ∃ i : Fin R.m, (x ∈ R.U i ∧ y ∈ R.V i) ∨ (y ∈ R.U i ∧ x ∈ R.V i)
          · obtain ⟨i, ⟨hxU, hyV⟩ | ⟨hyU, hxV⟩⟩ := hpair
            · exact commWord_eval_natLE_realize R.toTerm val (by
                rw [NormalRep.commWordSupport_toTerm, Finset.mem_union]
                exact Or.inr (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
                  mem_mulCommFinset.mpr ⟨_, Finset.mem_image_of_mem _ hxU,
                    _, Finset.mem_image_of_mem _ hyV, rfl⟩⟩))
            · rw [mul_comm (CommWord.of x) (CommWord.of y)]
              exact commWord_eval_natLE_realize R.toTerm val (by
                rw [NormalRep.commWordSupport_toTerm, Finset.mem_union]
                exact Or.inr (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
                  mem_mulCommFinset.mpr ⟨_, Finset.mem_image_of_mem _ hyU,
                    _, Finset.mem_image_of_mem _ hxV, rfl⟩⟩))
          · exfalso
            have hex_out : ∃ x₀ y₀ : Fin n, x₀ ∈ R.vars ∧ x₀ ∉ R.C ∧ x₀ ≠ y₀ ∧
                CommWord.of x₀ * CommWord.of y₀ = CommWord.of x * CommWord.of y ∧
                ¬ ∃ i : Fin R.m, (x₀ ∈ R.U i ∧ y₀ ∈ R.V i) ∨ (y₀ ∈ R.U i ∧ x₀ ∈ R.V i) := by
              by_cases hxC : x ∈ R.C
              · have hyC : y ∉ R.C := fun hyC ↦ hbothC ⟨hxC, hyC⟩
                exact ⟨y, x, hy_vars, hyC, hxy_ne.symm, mul_comm _ _,
                  fun ⟨i, h⟩ ↦ hpair ⟨i, h.symm⟩⟩
              · exact ⟨x, y, hx_vars, hxC, hxy_ne, rfl, hpair⟩
            obtain ⟨x₀, y₀, hx₀v, hx₀notC, hne0, hmul_eq, hnopair⟩ := hex_out
            obtain ⟨D, opp, hx₀D, hdisj, hopp_pair, hD_supp⟩ := hpart_out x₀ hx₀v hx₀notC
            have hy₀_not_opp : y₀ ∉ opp := fun hyO ↦ hnopair (hopp_pair y₀ hyO)
            by_cases hy₀D : y₀ ∈ D
            · let ν : Fin n → MaxPlusNat := fun z ↦ if z ∈ D then ⟨1⟩ else ⟨0⟩
              have hub : ((CommWord.of x * CommWord.of y).eval ν).val ≤ 1 :=
                (hN_le ν).trans <| (Finset.sup'_le_iff _ _).mpr fun w hw ↦ by
                  by_cases hne : (D ∩ w.content).Nonempty
                  · rcases hD_supp w hw hne with ⟨a, haD, rfl⟩ | ⟨a, haD, b, hbO, rfl⟩
                    · simp [ν, haD]
                    · simp [ν, haD, Finset.disjoint_right.mp hdisj hbO]
                  · rw [Finset.not_nonempty_iff_eq_empty] at hne
                    have h0 : (w.eval ν).val = 0 := by
                      rw [MaxPlusNat.val_eval_commWord]
                      exact Finset.sum_eq_zero fun z hz ↦ by
                        have hzD : z ∉ D := fun hzD ↦ by
                          have hm : z ∈ (∅ : Finset (Fin n)) := hne ▸ Finset.mem_inter.mpr ⟨hzD, hz⟩
                          simp at hm
                        simp [ν, hzD]
                    omega
              rw [← hmul_eq] at hub; simp [ν, hx₀D, hy₀D] at hub
            · let N := d + 1
              let ν : Fin n → MaxPlusNat :=
                fun z ↦ if z ∈ D then ⟨N⟩ else if z = y₀ then ⟨1⟩ else ⟨0⟩
              have hub : ((CommWord.of x * CommWord.of y).eval ν).val ≤ N :=
                (hN_le ν).trans <| (Finset.sup'_le_iff _ _).mpr fun w hw ↦ by
                  by_cases hne : (D ∩ w.content).Nonempty
                  · rcases hD_supp w hw hne with ⟨a, haD, rfl⟩ | ⟨a, haD, b, hbO, rfl⟩
                    · simp [ν, haD]
                    · have hbD : b ∉ D := Finset.disjoint_right.mp hdisj hbO
                      have hby : b ≠ y₀ := fun hEq ↦ hy₀_not_opp (hEq ▸ hbO)
                      simp [ν, haD, hbD, hby]
                  · rw [Finset.not_nonempty_iff_eq_empty] at hne
                    have hle_len : (w.eval ν).val ≤ w.length := by
                      rw [MaxPlusNat.val_eval_commWord, ← w.sum_count_eq_length]
                      exact Finset.sum_le_sum fun z hz ↦ by
                        have hzD : z ∉ D := fun hzD ↦ by
                          have hm : z ∈ (∅ : Finset (Fin n)) := hne ▸ Finset.mem_inter.mpr ⟨hzD, hz⟩
                          simp at hm
                        have hvz : (ν z).val ≤ 1 := by
                          dsimp [ν]; rw [ite_eq_right_iff.mpr fun h ↦ (hzD h).elim]
                          split_ifs <;> simp
                        simpa using Nat.mul_le_mul_left (w.count z) hvz
                    exact hle_len.trans ((Finset.le_sup' CommWord.length hw).trans (Nat.le_succ d))
              rw [← hmul_eq] at hub; simp [ν, hx₀D, hy₀D] at hub
      · obtain ⟨x, rfl⟩ := eq_sq_of_length_eq_two_of_not_isLinear h2 hlin
        let ν : Fin n → MaxPlusNat := fun z ↦ if z = x then ⟨1⟩ else ⟨0⟩
        have hq2 : ((CommWord.of x * CommWord.of x).eval ν).val = 2 := by simp [ν]
        have hlt : 1 < (commWordSupport t).sup' (commWordSupport_nonempty t)
            (fun w ↦ (w.eval ν).val) := by
          have hle := hN_le ν; rw [hq2] at hle; omega
        obtain ⟨w, hw, hw2⟩ := (Finset.lt_sup'_iff _).mp hlt
        have hc2 : 2 ≤ w.count x := by
          have hev : (w.eval ν).val = w.count x := by
            rw [MaxPlusNat.val_eval_commWord_fintype,
              ← Finset.add_sum_erase Finset.univ (fun z ↦ w.count z * (ν z).val)
                (Finset.mem_univ x)]
            have h0 : ∑ z ∈ Finset.univ.erase x, w.count z * (ν z).val = 0 :=
              Finset.sum_eq_zero fun z hz ↦ by simp [ν, Finset.ne_of_mem_erase hz]
            simp [ν, h0]
          omega
        have hfac : (CommWord.of x * CommWord.of x).IsFactorOf w := by
          rw [CommWord.isFactorOf_iff_forall_count_le]; intro z
          rcases eq_or_ne z x with rfl | hzx; · simp; omega
          · simp [Ne.symm hzx]
        exact AddIdempSemiring.natLE_trans (eval_factor_natLE_of_mem_varK hSK val hfac)
          (hR_eval ▸ commWord_eval_natLE_realize t val hw)

/-- The variety `varK` is a subvariety of the max-plus variety `varM`. -/
theorem varK_le_varM : varK ≤ varM := by
  intro B hBK
  change B ∈ aiVarietyOf MaxPlusNat
  rw [mem_aiVarietyOf_iff]
  rintro ⟨n, t₁, t₂⟩ hN
  rcases exists_addIdempSemiring_of_mem_varK hBK with ⟨inst1, hstr, hc⟩
  rcases B with ⟨β, str⟩; dsimp only at inst1 hstr hc hBK ⊢; subst hstr; let _ := inst1
  rw [satisfiesEquation_iff_forall_commWordSupport_absorb] at hN ⊢
  refine ⟨fun q hq val ↦ ?_, fun q hq val ↦ ?_⟩
  · rw [AddIdempSemiring.realize_addTerm, CommWord.realize_toTerm, eq_comm, add_comm,
      ← AddIdempSemiring.natLE_iff]
    exact absorb_varK_of_maxPlusNat t₁ q (hN.1 q hq) hBK val
  · rw [AddIdempSemiring.realize_addTerm, CommWord.realize_toTerm, eq_comm, add_comm,
      ← AddIdempSemiring.natLE_iff]
    exact absorb_varK_of_maxPlusNat t₂ q (hN.2 q hq) hBK val

end InclusionVarKLeVarM

end Papers.arxiv_2609_25843
