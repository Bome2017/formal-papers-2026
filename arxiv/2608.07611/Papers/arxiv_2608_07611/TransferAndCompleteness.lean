/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karthik Sheshadri, "Two-Cut Coherence of
   Quintic Forms: Lifting Separations and Second-Derivative Completeness", arXiv:2608.07611,
   https://arxiv.org/abs/2608.07611. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2608_07611.Defs
public import Papers.arxiv_2608_07611.Prelims
public import Papers.arxiv_2608_07611.ZariskiClosed

import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Data.Rat.Floor
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Second-Derivative Transfer and Second-Derivative Completeness

This module formalizes Sections 4 and 6 (and Theorem 1.1) of *Two-Cut Coherence of Quintic Forms:
Lifting Separations and Second-Derivative Completeness* (`arXiv:2608.07611`):

1. **Lemma 4.1 (`lem:three-group`, `eq:three-group`, `eq:derivative-transfer`)**: The three-group
   Leibniz identity for `∂_u^2 (p^T M q)` and the resulting slice-rank bound
   `C_1(∂_u^2 H) ≤ 3 r`.
2. **Corollary 4.2 (`cor:border-transfer`, `eq:Delta-lower`)**: Border-stable transfer
   `Δ_2(f) ≤ 3 \underline{C}_{1,3}(f)`, equivalently `⌈Δ_2(f) / 3⌉ ≤ \underline{C}_{1,3}(f)`.
3. **Lemma 6.1 (`lem:eval-dual`)**: Quadratic point evaluations `Q ↦ Q(u)` span the dual `W^*` of
   every finite-dimensional subspace `W ≤ R_2` over an infinite field.
4. **Theorem 6.2 & Theorem 1.1 (`thm:completeness`, `thm:main-intro`, `eq:completeness-upper`,
   `eq:main-sandwich`)**: Universal completeness upper bound
   `C_{1,3}(f) ≤ C_3(f) Δ_2(f) + 2 C_3(f)^2` and the full sandwich inequality
   `⌈Δ_2(f) / 3⌉ ≤ \underline{C}_{1,3}(f) ≤ C_{1,3}(f) ≤ C_3(f) Δ_2(f) + 2 C_3(f)^2`.
5. **Corollary 6.3 (`cor:bounded-equivalence`, `eq:bounded-equivalence`)**: Equivalence of
   `Δ_2(f)`, `\underline{C}_{1,3}(f)`, and `C_{1,3}(f)` up to constants depending only on `t_0`
   when `C_3(f) ≤ t_0`.
6. **Corollary 6.4 (`cor:no-intrinsic`)**: No family of quintics with `C_3(f_n) = O(1)` and
   `\underline{C}_{1,3}(f_n) → ∞` can satisfy `Δ_2(f_n) = o(\underline{C}_{1,3}(f_n))`.

## Main results

* `Papers.arxiv_2608_07611.three_group_leibniz_identity` (Lemma 4.1, `eq:three-group`).
* `Papers.arxiv_2608_07611.oneCutComplexity_dirDerivSq_le_three_mul` (Lemma 4.1,
  `eq:derivative-transfer`).
* `Papers.arxiv_2608_07611.secondDerivSliceMax_le_three_mul_borderTwoCutComplexity` &
  `Papers.arxiv_2608_07611.ceil_div_three_secondDerivSliceMax_le_borderTwoCutComplexity`
  (Corollary 4.2).
* `Papers.arxiv_2608_07611.span_quadEvalDual_eq_top` (Lemma 6.1).
* `Papers.arxiv_2608_07611.twoCutComplexity_le_completeness_bound` &
  `Papers.arxiv_2608_07611.second_derivative_completeness` (Theorem 6.2 & Theorem 1.1).
* `Papers.arxiv_2608_07611.bounded_local_width_equivalence` (Corollary 6.3).
* `Papers.arxiv_2608_07611.no_extraction_invisible_family` &
  `Papers.arxiv_2608_07611.no_extraction_invisible_family_bounded_C1` (Corollary 6.4).
-/

public section

namespace Papers.arxiv_2608_07611

open MvPolynomial Filter
open scoped BigOperators

/-! ### Section 4: Second-derivative transfer -/

section SecondDerivativeTransfer

/-- **Lemma 4.1 (`lem:three-group`, `eq:three-group`)**: Three-group Leibniz identity for a
quintic width-`r` two-cut representation `H = ∑ i, ∑ j, p i * m i j * q j` (`main.tex:395-401`). -/
theorem three_group_leibniz_identity {σ F : Type*} [CommRing F] {r : ℕ}
    (u : σ → F)
    (p : Fin r → MvPolynomial σ F)
    (m : Fin r → Fin r → MvPolynomial σ F)
    (q : Fin r → MvPolynomial σ F)
    (hp : ∀ i, (p i).IsHomogeneous 1) :
    dirDerivSq u (∑ i, ∑ j, p i * m i j * q j) =
      (∑ j, (∑ i, (2 * dirDeriv u (p i) * dirDeriv u (m i j) + p i * dirDerivSq u (m i j))) * q j)
      + (∑ j, (∑ i, (2 * dirDeriv u (p i) * m i j + 2 * p i * dirDeriv u (m i j))) *
          dirDeriv u (q j))
      + (∑ i, p i * (∑ j, m i j * dirDerivSq u (q j))) := by
  have hterm : ∀ i j : Fin r,
      dirDerivSq u (p i * m i j * q j) =
        (2 * dirDeriv u (p i) * dirDeriv u (m i j) + p i * dirDerivSq u (m i j)) * q j +
        (2 * dirDeriv u (p i) * m i j + 2 * p i * dirDeriv u (m i j)) * dirDeriv u (q j) +
        p i * (m i j * dirDerivSq u (q j)) := by
    intro i j
    rw [dirDerivSq_mul, dirDerivSq_mul, Derivation.leibniz,
      dirDerivSq_of_isHomogeneous_one (hp i) u]
    ring
  calc
    dirDerivSq u (∑ i, ∑ j, p i * m i j * q j)
      = ∑ i, ∑ j, dirDerivSq u (p i * m i j * q j) := by
          simp_rw [dirDerivSq_sum]
    _ = ∑ i, ∑ j,
          ((2 * dirDeriv u (p i) * dirDeriv u (m i j) + p i * dirDerivSq u (m i j)) * q j +
           (2 * dirDeriv u (p i) * m i j + 2 * p i * dirDeriv u (m i j)) * dirDeriv u (q j) +
           p i * (m i j * dirDerivSq u (q j))) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hterm i j
    _ = (∑ i, ∑ j,
            (2 * dirDeriv u (p i) * dirDeriv u (m i j) + p i * dirDerivSq u (m i j)) * q j) +
        (∑ i, ∑ j,
            (2 * dirDeriv u (p i) * m i j + 2 * p i * dirDeriv u (m i j)) * dirDeriv u (q j)) +
        (∑ i, ∑ j, p i * (m i j * dirDerivSq u (q j))) := by
          simp only [Finset.sum_add_distrib]
    _ = (∑ j, (∑ i, (2 * dirDeriv u (p i) * dirDeriv u (m i j) + p i * dirDerivSq u (m i j))) *
            q j) +
        (∑ j, (∑ i, (2 * dirDeriv u (p i) * m i j + 2 * p i * dirDeriv u (m i j))) *
            dirDeriv u (q j)) +
        (∑ i, p i * (∑ j, m i j * dirDerivSq u (q j))) := by
          congr 1
          · congr 1
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ ↦ (Finset.sum_mul ..).symm
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ ↦ (Finset.sum_mul ..).symm
          · refine Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum ..).symm

private lemma hasOneCutWidth_three_group_lines {σ F : Type*} [CommRing F] {r : ℕ}
    (u : σ → F)
    (p : Fin r → MvPolynomial σ F)
    (m : Fin r → Fin r → MvPolynomial σ F)
    (q : Fin r → MvPolynomial σ F)
    (hp : ∀ i, (p i).IsHomogeneous 1)
    (hm : ∀ i j, (m i j).IsHomogeneous 2)
    (hq : ∀ j, (q j).IsHomogeneous 2) :
    HasOneCutWidth 1 3
      (∑ j, (∑ i, (2 * dirDeriv u (p i) * dirDeriv u (m i j) + p i * dirDerivSq u (m i j))) *
        q j) r ∧
    HasOneCutWidth 1 3
      (∑ j, (∑ i, (2 * dirDeriv u (p i) * m i j + 2 * p i * dirDeriv u (m i j))) *
        dirDeriv u (q j)) r ∧
    HasOneCutWidth 1 3
      (∑ i, p i * (∑ j, m i j * dirDerivSq u (q j))) r := by
  have h2c : (2 : MvPolynomial σ F).IsHomogeneous 0 := by
    rw [← map_ofNat C 2]
    exact isHomogeneous_C σ (2 : F)
  have h1 : HasOneCutWidth 1 3
      (∑ j, (∑ i, (2 * dirDeriv u (p i) * dirDeriv u (m i j) + p i * dirDerivSq u (m i j))) *
        q j) r := by
    rw [hasOneCutWidth_iff]
    refine ⟨fun j ↦ ∑ i, (2 * dirDeriv u (p i) * dirDeriv u (m i j) +
        p i * dirDerivSq u (m i j)), q, ?_, hq, rfl⟩
    intro j
    refine IsHomogeneous.sum _ _ 1 fun i _ ↦ ?_
    have hdp0 : (dirDeriv u (p i)).IsHomogeneous 0 := isHomogeneous_dirDeriv (hp i) u
    have hdm1 : (dirDeriv u (m i j)).IsHomogeneous 1 := isHomogeneous_dirDeriv (hm i j) u
    have hd2m0 : (dirDerivSq u (m i j)).IsHomogeneous 0 := isHomogeneous_dirDerivSq (hm i j) u
    have ht1 : (2 * dirDeriv u (p i) * dirDeriv u (m i j)).IsHomogeneous 1 := by
      simpa using (h2c.mul hdp0).mul hdm1
    have ht2 : (p i * dirDerivSq u (m i j)).IsHomogeneous 1 := by
      simpa using (hp i).mul hd2m0
    exact ht1.add ht2
  have h2 : HasOneCutWidth 1 3
      (∑ j, (∑ i, (2 * dirDeriv u (p i) * m i j + 2 * p i * dirDeriv u (m i j))) *
        dirDeriv u (q j)) r := by
    rw [hasOneCutWidth_iff]
    refine ⟨fun j ↦ dirDeriv u (q j),
      fun j ↦ ∑ i, (2 * dirDeriv u (p i) * m i j + 2 * p i * dirDeriv u (m i j)),
      fun j ↦ isHomogeneous_dirDeriv (hq j) u, ?_, ?_⟩
    · intro j
      refine IsHomogeneous.sum _ _ 2 fun i _ ↦ ?_
      have hdp0 : (dirDeriv u (p i)).IsHomogeneous 0 := isHomogeneous_dirDeriv (hp i) u
      have hdm1 : (dirDeriv u (m i j)).IsHomogeneous 1 := isHomogeneous_dirDeriv (hm i j) u
      have ht1 : (2 * dirDeriv u (p i) * m i j).IsHomogeneous 2 := by
        simpa using (h2c.mul hdp0).mul (hm i j)
      have ht2 : (2 * p i * dirDeriv u (m i j)).IsHomogeneous 2 := by
        simpa using (h2c.mul (hp i)).mul hdm1
      exact ht1.add ht2
    · refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have h3 : HasOneCutWidth 1 3 (∑ i, p i * (∑ j, m i j * dirDerivSq u (q j))) r := by
    rw [hasOneCutWidth_iff]
    refine ⟨p, fun i ↦ ∑ j, m i j * dirDerivSq u (q j), hp, ?_, rfl⟩
    intro i
    refine IsHomogeneous.sum _ _ 2 fun j _ ↦ ?_
    simpa using (hm i j).mul (isHomogeneous_dirDerivSq (hq j) u)
  exact ⟨h1, h2, h3⟩

/-- Each of the three grouped lines in Lemma 4.1 (`eq:three-group`) has polynomial slice rank at
most `r` (`main.tex:402`). -/
theorem oneCutComplexity_three_group_lines_le {σ F : Type*} [CommRing F] {r : ℕ}
    (u : σ → F)
    (p : Fin r → MvPolynomial σ F)
    (m : Fin r → Fin r → MvPolynomial σ F)
    (q : Fin r → MvPolynomial σ F)
    (hp : ∀ i, (p i).IsHomogeneous 1)
    (hm : ∀ i j, (m i j).IsHomogeneous 2)
    (hq : ∀ j, (q j).IsHomogeneous 2) :
    oneCutComplexity 1 3
      (∑ j, (∑ i, (2 * dirDeriv u (p i) * dirDeriv u (m i j) + p i * dirDerivSq u (m i j))) *
        q j) ≤ r ∧
    oneCutComplexity 1 3
      (∑ j, (∑ i, (2 * dirDeriv u (p i) * m i j + 2 * p i * dirDeriv u (m i j))) *
        dirDeriv u (q j)) ≤ r ∧
    oneCutComplexity 1 3
      (∑ i, p i * (∑ j, m i j * dirDerivSq u (q j))) ≤ r := by
  obtain ⟨h1, h2, h3⟩ := hasOneCutWidth_three_group_lines u p m q hp hm hq
  exact ⟨oneCutComplexity_le h1, oneCutComplexity_le h2, oneCutComplexity_le h3⟩

/-- **Lemma 4.1 (`lem:three-group`, `eq:derivative-transfer`)**: If a quintic `H` has a width-`r`
two-cut representation at cuts `(1, 3)`, then every square directional derivative `∂_u^2 H` has
polynomial slice rank at most `3 * r` (`main.tex:403-405`). -/
theorem oneCutComplexity_dirDerivSq_le_three_mul {σ F : Type*} [CommRing F]
    {H : MvPolynomial σ F} {r : ℕ} (u : σ → F) (hH : HasTwoCutWidth 1 3 5 H r) :
    oneCutComplexity 1 3 (dirDerivSq u H) ≤ 3 * r := by
  rw [hasTwoCutWidth_iff] at hH
  rcases hH with ⟨p, m, q, hp, hm, hq, rfl⟩
  rw [three_group_leibniz_identity u p m q hp]
  obtain ⟨h1, h2, h3⟩ := hasOneCutWidth_three_group_lines u p m q hp hm hq
  have htot := oneCutComplexity_le ((h1.add h2).add h3)
  omega

/-- **Corollary 4.2 (`cor:border-transfer`, `eq:Delta-lower`)**: For every quintic `f` over an
algebraically closed field of characteristic zero, `Δ_2(f) ≤ 3 \underline{C}_{1,3}(f)`
(`main.tex:412-425`). -/
theorem secondDerivSliceMax_le_three_mul_borderTwoCutComplexity {σ F : Type*} [Fintype σ]
    [Field F] [IsAlgClosed F] [CharZero F] {f : MvPolynomial σ F} (hf : f.IsHomogeneous 5) :
    secondDerivSliceMax f ≤ 3 * borderTwoCutComplexity 1 3 5 f := by
  set r := borderTwoCutComplexity 1 3 5 f
  have hbr : HasBorderTwoCutWidth 1 3 5 f r :=
    hasBorderTwoCutWidth_borderTwoCutComplexity hf (by omega) (by omega)
  rw [hasBorderTwoCutWidth_iff] at hbr
  obtain ⟨_, hmem_cl⟩ := hbr
  rw [secondDerivSliceMax_le_iff hf]
  intro u
  have hcl3 : IsZariskiClosed 3
      {g : MvPolynomial.homogeneousSubmodule σ F 3 | oneCutComplexity 1 3 g.1 ≤ 3 * r} :=
    isZariskiClosed_sliceRank_le (by omega) (3 * r)
  have hpre : IsZariskiClosed 5
      (dirDerivSqHomog u 5 ⁻¹'
        {g : MvPolynomial.homogeneousSubmodule σ F 3 | oneCutComplexity 1 3 g.1 ≤ 3 * r}) :=
    isZariskiClosed_preimage_linearMap (dirDerivSqHomog u 5) hcl3
  have hsub : {H : MvPolynomial.homogeneousSubmodule σ F 5 | HasTwoCutWidth 1 3 5 H.1 r} ⊆
      dirDerivSqHomog u 5 ⁻¹'
        {g : MvPolynomial.homogeneousSubmodule σ F 3 | oneCutComplexity 1 3 g.1 ≤ 3 * r} := by
    intro H hHw
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, dirDerivSqHomog_apply]
    exact oneCutComplexity_dirDerivSq_le_three_mul u hHw
  have hres := zariskiClosure_minimal hsub hpre hmem_cl
  simpa only [Set.mem_preimage, Set.mem_ofPred_eq, dirDerivSqHomog_apply] using hres

/-- **Corollary 4.2 (`cor:border-transfer`, ceiling form)**:
`⌈Δ_2(f) / 3⌉ ≤ \underline{C}_{1,3}(f)` (`main.tex:419`). -/
theorem ceil_div_three_secondDerivSliceMax_le_borderTwoCutComplexity {σ F : Type*} [Fintype σ]
    [Field F] [IsAlgClosed F] [CharZero F] {f : MvPolynomial σ F} (hf : f.IsHomogeneous 5) :
    Nat.ceil ((secondDerivSliceMax f : ℚ) / 3) ≤ borderTwoCutComplexity 1 3 5 f := by
  have h := secondDerivSliceMax_le_three_mul_borderTwoCutComplexity hf
  rw [Nat.ceil_le]
  have hq : (secondDerivSliceMax f : ℚ) ≤ 3 * (borderTwoCutComplexity 1 3 5 f : ℚ) := by
    exact_mod_cast h
  linarith

end SecondDerivativeTransfer

/-! ### Section 6: Second-derivative completeness -/

section SecondDerivativeCompleteness

/-- Point evaluation functional `e_u : W →ₗ[F] F`, `e_u(Q) = Q(u)`, on a subspace `W ≤ R_2` of
homogeneous quadrics (`main.tex:556-561`). -/
def quadEvalDual {σ F : Type*} [Field F]
    (W : Submodule F (MvPolynomial.homogeneousSubmodule σ F 2)) (u : σ → F) :
    Module.Dual F W where
  toFun Q := MvPolynomial.eval u Q.1.1
  map_add' Q₁ Q₂ := by simp
  map_smul' c Q := by simp

/-- **Lemma 6.1 (`lem:eval-dual`)**: For every finite-dimensional subspace `W ≤ R_2` of quadrics
over an infinite field `F`, the evaluation functionals `e_u : W → F` span `W^*`
(`main.tex:555-566`). -/
theorem span_quadEvalDual_eq_top {σ F : Type*} [Field F] [Infinite F]
    (W : Submodule F (MvPolynomial.homogeneousSubmodule σ F 2)) [FiniteDimensional F W] :
    Submodule.span F (Set.range (quadEvalDual W)) = ⊤ := by
  by_contra hne
  obtain ⟨Φ, hΦ_ne, hΦ_ker⟩ :=
    Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.mpr hne) inferInstance
  let Q : W := (Module.evalEquiv F W).symm Φ
  have hQ_ne : Q ≠ 0 := by
    intro h0
    apply hΦ_ne
    have h1 := congrArg (Module.evalEquiv F W) h0
    simpa [Q] using h1
  have hQ_eval : ∀ u : σ → F, MvPolynomial.eval u Q.1.1 = 0 := by
    intro u
    have hmem : quadEvalDual W u ∈ Submodule.span F (Set.range (quadEvalDual W)) :=
      Submodule.subset_span ⟨u, rfl⟩
    have h0 : Φ (quadEvalDual W u) = 0 := by
      have hm : Φ (quadEvalDual W u) ∈
          Submodule.map Φ (Submodule.span F (Set.range (quadEvalDual W))) :=
        Submodule.mem_map_of_mem hmem
      rw [hΦ_ker] at hm
      exact hm
    have hev : (Module.evalEquiv F W Q) (quadEvalDual W u) = quadEvalDual W u Q := rfl
    rw [show Module.evalEquiv F W Q = Φ from (Module.evalEquiv F W).apply_symm_apply Φ] at hev
    simpa [quadEvalDual] using hev.symm.trans h0
  have hQ0 : Q.1.1 = 0 := MvPolynomial.funext fun u ↦ by rw [hQ_eval u, map_zero]
  exact hQ_ne (Subtype.ext (Subtype.ext hQ0))

/-- **Theorem 6.2 (`thm:completeness`, `eq:completeness-upper`)**: Every quintic `f ∈ R_5` over a
field of characteristic zero satisfies `C_{1,3}(f) ≤ C_3(f) Δ_2(f) + 2 C_3(f)^2`
(`main.tex:570-629`). -/
theorem twoCutComplexity_le_completeness_bound {σ F : Type*} [Finite σ] [Field F] [CharZero F]
    {f : MvPolynomial σ F} (hf : f.IsHomogeneous 5) :
    twoCutComplexity 1 3 5 f ≤
      oneCutComplexity 3 5 f * secondDerivSliceMax f + 2 * (oneCutComplexity 3 5 f) ^ 2 := by
  classical
  have := finiteDimensional_homogeneousSubmodule σ F 2
  set t := oneCutComplexity 3 5 f
  have hsym : oneCutComplexity 2 5 f = t := oneCutComplexity_symm (by omega)
  have hw2 : HasOneCutWidth 2 5 f t := by
    rw [← hsym]
    exact hasOneCutWidth_oneCutComplexity hf (by omega)
  obtain ⟨W, hWdim, hfW⟩ := hasOneCutWidth_iff_exists_subspace.mp hw2
  have := Module.Finite.of_injective W.subtype Subtype.val_injective
  set s := Module.finrank F W
  have hspan := span_quadEvalDual_eq_top W
  obtain ⟨S, hS_sub, hS_span, hS_li⟩ := exists_linearIndependent F (Set.range (quadEvalDual W))
  have hS_top : Submodule.span F S = ⊤ := hS_span.trans hspan
  let bS : Module.Basis S F (Module.Dual F W) :=
    Module.Basis.mk hS_li (by simpa [Subtype.range_coe_subtype] using hS_top.ge)
  have : Finite S := (IsNoetherian.finite_basis_index bS).to_subtype
  have : Fintype S := Fintype.ofFinite S
  have hcard_S : Fintype.card S = s := by
    have h1 := Module.finrank_eq_card_basis bS
    rw [Subspace.dual_finrank_eq] at h1
    exact h1.symm
  let eS : Fin s ≃ S := (Fintype.equivFinOfCardEq hcard_S).symm
  choose u hu using fun j : Fin s ↦ hS_sub (eS j).2
  -- Form the basis `bDual : Fin s → Module.Dual F W` scaled by `2` so `bDual j Q = 2 * Q(u j)`.
  have h2ne : (2 : F) ≠ 0 := by norm_num
  let bDual0 : Module.Basis (Fin s) F (Module.Dual F W) := bS.reindex eS.symm
  have hbDual0_apply : ∀ j : Fin s, bDual0 j = quadEvalDual W (u j) := by
    intro j
    rw [Module.Basis.reindex_apply, Equiv.symm_symm, Module.Basis.mk_apply]
    exact (hu j).symm
  let bDual : Module.Basis (Fin s) F (Module.Dual F W) :=
    bDual0.unitsSMul (fun _ ↦ Units.mk0 (2 : F) h2ne)
  have hbDual_apply : ∀ (j : Fin s) (Q : W), bDual j Q = 2 * MvPolynomial.eval (u j) Q.1.1 := by
    intro j Q
    simp [bDual, Module.Basis.unitsSMul_apply, hbDual0_apply, quadEvalDual]
  -- Take the dual basis `bQ` of `W` via `evalEquiv`: `bDual j (bQ i) = δ_{ij}`.
  let bQ : Module.Basis (Fin s) F W := bDual.dualBasis.map (Module.evalEquiv F W).symm
  have hbQ_orth : ∀ i j : Fin s,
      dirDerivSq (u j) (bQ i).1.1 = if i = j then 1 else 0 := by
    intro i j
    rw [dirDerivSq_quadratic_eq_two_mul_eval (bQ i).1.2 (u j)]
    have hev : bDual j (bQ i) = if i = j then 1 else 0 := by
      have hmap : (Module.evalEquiv F W) (bQ i) = bDual.dualBasis i := by
        simp [bQ]
      have hval : bDual j (bQ i) = bDual.dualBasis i (bDual j) := by
        rw [← hmap]; rfl
      rw [hval, Module.Basis.dualBasis_apply_self]
      by_cases h : i = j
      · subst h; simp
      · simp [h, Ne.symm h]
    rw [hbDual_apply] at hev
    rw [hev]
    split_ifs <;> simp
  -- Express `f = ∑ i : Fin s, G i * (bQ i).1.1` with `G i ∈ R_3`.
  have hex_G : ∃ G : Fin s → MvPolynomial σ F,
      (∀ i, (G i).IsHomogeneous 3) ∧ f = ∑ i : Fin s, G i * (bQ i).1.1 := by
    refine Submodule.span_induction (p := fun x _ ↦
        ∃ G : Fin s → MvPolynomial σ F,
          (∀ i, (G i).IsHomogeneous 3) ∧ x = ∑ i : Fin s, G i * (bQ i).1.1)
      ?_ ?_ ?_ ?_ (by rwa [oneCutEndpointSpan_eq_span] at hfW)
    · rintro _ ⟨q, hqW, g, rfl⟩
      let c := bQ.repr ⟨q, hqW⟩
      refine ⟨fun i ↦ C (c i) * g.1, fun i ↦ by
        simpa using (isHomogeneous_C σ (c i)).mul g.2, ?_⟩
      have hq_eq : q.1 = ∑ i : Fin s, C (c i) * (bQ i).1.1 := by
        have hsum := congrArg
          (fun w : W ↦ ((MvPolynomial.homogeneousSubmodule σ F 2).subtype.comp W.subtype) w)
          (bQ.sum_repr ⟨q, hqW⟩).symm
        simp only [map_sum, map_smul, LinearMap.comp_apply, Submodule.coe_subtype,
          smul_eq_C_mul] at hsum
        exact hsum
      rw [hq_eq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    · exact ⟨fun _ ↦ 0, fun _ ↦ isHomogeneous_zero σ F 3, by simp⟩
    · rintro x y _ _ ⟨Gx, hGx, rfl⟩ ⟨Gy, hGy, rfl⟩
      refine ⟨fun i ↦ Gx i + Gy i, fun i ↦ (hGx i).add (hGy i), ?_⟩
      simp [add_mul, Finset.sum_add_distrib]
    · rintro a x _ ⟨Gx, hGx, rfl⟩
      refine ⟨fun i ↦ a • Gx i, fun i ↦ isHomogeneous_smul (hGx i) a, ?_⟩
      simp [Finset.smul_sum]
  obtain ⟨G, hG, hfeq⟩ := hex_G
  -- For each `j`, differentiate `f` twice in direction `u j` to isolate `G j` and bound `C_1(G j)`.
  have hG_bound : ∀ j : Fin s, oneCutComplexity 1 3 (G j) ≤ secondDerivSliceMax f + 2 * s := by
    intro j
    have hisol : dirDerivSq (u j) f =
        G j +
        ∑ i : Fin s, (2 * dirDeriv (u j) (G i) * dirDeriv (u j) (bQ i).1.1 +
          dirDerivSq (u j) (G i) * (bQ i).1.1) := by
      rw [hfeq, dirDerivSq_sum]
      calc
        ∑ i : Fin s, dirDerivSq (u j) (G i * (bQ i).1.1)
          = ∑ i : Fin s,
              (G i * (if i = j then 1 else 0) +
                (2 * dirDeriv (u j) (G i) * dirDeriv (u j) (bQ i).1.1 +
                  dirDerivSq (u j) (G i) * (bQ i).1.1)) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [dirDerivSq_mul, hbQ_orth i j]
              ring
        _ = (∑ i : Fin s, G i * (if i = j then 1 else 0)) +
            ∑ i : Fin s, (2 * dirDeriv (u j) (G i) * dirDeriv (u j) (bQ i).1.1 +
              dirDerivSq (u j) (G i) * (bQ i).1.1) := Finset.sum_add_distrib
        _ = G j + ∑ i : Fin s, (2 * dirDeriv (u j) (G i) * dirDeriv (u j) (bQ i).1.1 +
              dirDerivSq (u j) (G i) * (bQ i).1.1) := by
              congr 1
              rw [Finset.sum_eq_single j]
              · simp
              · intro i _ hij; simp [hij]
              · intro h; exact absurd (Finset.mem_univ j) h
    have hGj_eq : G j =
        dirDerivSq (u j) f +
        (∑ i : Fin s, ((-2 : MvPolynomial σ F) * dirDeriv (u j) (bQ i).1.1) *
            dirDeriv (u j) (G i)) +
        (∑ i : Fin s, (-dirDerivSq (u j) (G i)) * (bQ i).1.1) := by
      rw [hisol]
      simp only [Finset.sum_add_distrib]
      have hneg1 : ∑ i : Fin s,
            ((-2 : MvPolynomial σ F) * dirDeriv (u j) (bQ i).1.1) * dirDeriv (u j) (G i) =
          -∑ i : Fin s, 2 * dirDeriv (u j) (G i) * dirDeriv (u j) (bQ i).1.1 := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      have hneg2 : ∑ i : Fin s, (-dirDerivSq (u j) (G i)) * (bQ i).1.1 =
          -∑ i : Fin s, dirDerivSq (u j) (G i) * (bQ i).1.1 := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hneg1, hneg2]
      ring
    have hw_err1 : HasOneCutWidth 1 3
        (∑ i : Fin s, ((-2 : MvPolynomial σ F) * dirDeriv (u j) (bQ i).1.1) *
            dirDeriv (u j) (G i)) s := by
      rw [hasOneCutWidth_iff]
      refine ⟨fun i ↦ (-2 : MvPolynomial σ F) * dirDeriv (u j) (bQ i).1.1,
        fun i ↦ dirDeriv (u j) (G i), ?_, fun i ↦ isHomogeneous_dirDeriv (hG i) (u j), rfl⟩
      intro i
      have hneg2 : (-2 : MvPolynomial σ F).IsHomogeneous 0 := by
        rw [show (-2 : MvPolynomial σ F) = C (-2 : F) by rw [map_neg, map_ofNat]]
        exact isHomogeneous_C σ (-2 : F)
      simpa using hneg2.mul (isHomogeneous_dirDeriv (bQ i).1.2 (u j))
    have hw_err2 : HasOneCutWidth 1 3
        (∑ i : Fin s, (-dirDerivSq (u j) (G i)) * (bQ i).1.1) s := by
      rw [hasOneCutWidth_iff]
      refine ⟨fun i ↦ -dirDerivSq (u j) (G i), fun i ↦ (bQ i).1.1, ?_, fun i ↦ (bQ i).1.2, rfl⟩
      intro i
      simpa using isHomogeneous_smul (isHomogeneous_dirDerivSq (hG i) (u j)) (-1 : F)
    have hw_main : HasOneCutWidth 1 3 (dirDerivSq (u j) f) (secondDerivSliceMax f) :=
      (hasOneCutWidth_oneCutComplexity (isHomogeneous_dirDerivSq hf (u j)) (by omega)).mono
        (oneCutComplexity_dirDerivSq_le_secondDerivSliceMax hf (u j))
    rw [hGj_eq]
    have htot := oneCutComplexity_le ((hw_main.add hw_err1).add hw_err2)
    omega
  -- Choose optimal slice decompositions for each `G j` and assemble a rectangular two-cut
  -- representation of `f` of left width `∑ j, C_1(G j)` and right width `s`.
  obtain ⟨sj, hsj_eq⟩ : ∃ sj : Fin s → ℕ, ∀ j, sj j = oneCutComplexity 1 3 (G j) :=
    ⟨fun j ↦ oneCutComplexity 1 3 (G j), fun _ ↦ rfl⟩
  have hG_decomp : ∀ j : Fin s, ∃ (ℓ A : Fin (sj j) → MvPolynomial σ F),
      (∀ h, (ℓ h).IsHomogeneous 1) ∧ (∀ h, (A h).IsHomogeneous 2) ∧
      G j = ∑ h, ℓ h * A h := fun j ↦ by
    rw [hsj_eq j]
    exact hasOneCutWidth_iff.mp (hasOneCutWidth_oneCutComplexity (hG j) (by omega))
  choose ℓ A hℓ hA hGeq using hG_decomp
  set rL := ∑ j : Fin s, sj j
  let eL : (Σ j : Fin s, Fin (sj j)) ≃ Fin rL :=
    Fintype.equivFinOfCardEq (by simp [rL])
  let pL : Fin rL → MvPolynomial σ F := fun idx ↦ ℓ (eL.symm idx).1 (eL.symm idx).2
  let mL : Fin rL → Fin s → MvPolynomial σ F := fun idx j ↦
    if (eL.symm idx).1 = j then A (eL.symm idx).1 (eL.symm idx).2 else 0
  let qR : Fin s → MvPolynomial σ F := fun j ↦ (bQ j).1.1
  have hpL : ∀ idx, (pL idx).IsHomogeneous 1 := fun idx ↦ hℓ _ _
  have hmL : ∀ idx j, (mL idx j).IsHomogeneous (3 - 1) := by
    intro idx j
    dsimp only [mL]
    split_ifs
    · exact hA _ _
    · exact isHomogeneous_zero σ F 2
  have hqR : ∀ j, (qR j).IsHomogeneous (5 - 3) := fun j ↦ (bQ j).1.2
  have hf_rect : f = ∑ idx : Fin rL, ∑ j : Fin s, pL idx * mL idx j * qR j := by
    rw [hfeq]
    calc
      ∑ j : Fin s, G j * (bQ j).1.1
        = ∑ j : Fin s, ∑ h : Fin (sj j), ℓ j h * A j h * qR j := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [hGeq j, Finset.sum_mul]
      _ = ∑ x : (Σ j : Fin s, Fin (sj j)), ℓ x.1 x.2 * A x.1 x.2 * qR x.1 :=
            (Fintype.sum_sigma (fun x : Σ j : Fin s, Fin (sj j) ↦
              ℓ x.1 x.2 * A x.1 x.2 * qR x.1)).symm
      _ = ∑ idx : Fin rL, ℓ (eL.symm idx).1 (eL.symm idx).2 *
            A (eL.symm idx).1 (eL.symm idx).2 * qR (eL.symm idx).1 :=
            (Fintype.sum_equiv eL.symm _ _ fun _ ↦ rfl).symm
      _ = ∑ idx : Fin rL, ∑ j : Fin s, pL idx * mL idx j * qR j := by
            refine Finset.sum_congr rfl fun idx _ ↦ ?_
            symm
            rw [Finset.sum_eq_single (eL.symm idx).1]
            · simp [pL, mL]
            · intro j _ hj; simp [mL, Ne.symm hj]
            · intro h; exact absurd (Finset.mem_univ _) h
  have hC13_le : twoCutComplexity 1 3 5 f ≤ max rL s := by
    rw [hf_rect]
    exact twoCutComplexity_le (hasTwoCutWidth_of_rect pL mL qR hpL hmL hqR)
  have hrL_le : rL ≤ t * secondDerivSliceMax f + 2 * t ^ 2 := by
    calc
      rL = ∑ j : Fin s, sj j := rfl
      _ ≤ ∑ _j : Fin s, (secondDerivSliceMax f + 2 * s) :=
            Finset.sum_le_sum fun j _ ↦ by rw [hsj_eq j]; exact hG_bound j
      _ = s * (secondDerivSliceMax f + 2 * s) := by simp
      _ ≤ t * (secondDerivSliceMax f + 2 * t) := by
            have : secondDerivSliceMax f + 2 * s ≤ secondDerivSliceMax f + 2 * t := by omega
            exact Nat.mul_le_mul hWdim this
      _ = t * secondDerivSliceMax f + 2 * t ^ 2 := by ring
  have hs_le : s ≤ t * secondDerivSliceMax f + 2 * t ^ 2 := by
    have ht2 : t ≤ 2 * t ^ 2 := by
      rcases Nat.eq_zero_or_pos t with ht0 | ht
      · rw [ht0]; simp
      · nlinarith
    omega
  exact hC13_le.trans (max_le hrL_le hs_le)

/-- **Theorem 6.2 & Theorem 1.1 (`thm:completeness`, `thm:main-intro`, `eq:main-sandwich`)**:
Full second-derivative completeness sandwich for every quintic `f ∈ R_5` over an algebraically
closed field of characteristic zero:
`⌈Δ_2(f) / 3⌉ ≤ \underline{C}_{1,3}(f) ≤ C_{1,3}(f) ≤ C_3(f) Δ_2(f) + 2 C_3(f)^2`
(`main.tex:89-99, 570-582`). -/
theorem second_derivative_completeness {σ F : Type*} [Fintype σ] [Field F] [IsAlgClosed F]
    [CharZero F] {f : MvPolynomial σ F} (hf : f.IsHomogeneous 5) :
    Nat.ceil ((secondDerivSliceMax f : ℚ) / 3) ≤ borderTwoCutComplexity 1 3 5 f ∧
      borderTwoCutComplexity 1 3 5 f ≤ twoCutComplexity 1 3 5 f ∧
      twoCutComplexity 1 3 5 f ≤
        oneCutComplexity 3 5 f * secondDerivSliceMax f + 2 * (oneCutComplexity 3 5 f) ^ 2 :=
  ⟨ceil_div_three_secondDerivSliceMax_le_borderTwoCutComplexity hf,
    borderTwoCutComplexity_le_twoCutComplexity hf (by omega) (by omega),
    twoCutComplexity_le_completeness_bound hf⟩

/-- **Corollary 6.3 (`cor:bounded-equivalence`, `eq:bounded-equivalence`)**: For every fixed `t₀`,
every quintic `f` with `C_3(f) ≤ t₀` satisfies
`Δ_2(f) / 3 ≤ \underline{C}_{1,3}(f) ≤ C_{1,3}(f) ≤ (t₀ + 2 t₀^2) Δ_2(f)`
(`main.tex:632-644`). -/
theorem bounded_local_width_equivalence {σ F : Type*} [Fintype σ] [Field F] [IsAlgClosed F]
    [CharZero F] {f : MvPolynomial σ F} (hf : f.IsHomogeneous 5) {t₀ : ℕ}
    (ht : oneCutComplexity 3 5 f ≤ t₀) :
    (secondDerivSliceMax f : ℚ) / 3 ≤ (borderTwoCutComplexity 1 3 5 f : ℚ) ∧
      (borderTwoCutComplexity 1 3 5 f : ℚ) ≤ (twoCutComplexity 1 3 5 f : ℚ) ∧
      (twoCutComplexity 1 3 5 f : ℚ) ≤
        ((t₀ + 2 * t₀ ^ 2 : ℕ) : ℚ) * (secondDerivSliceMax f : ℚ) := by
  have h1 : (secondDerivSliceMax f : ℚ) / 3 ≤ (borderTwoCutComplexity 1 3 5 f : ℚ) := by
    have := secondDerivSliceMax_le_three_mul_borderTwoCutComplexity hf
    have hq : (secondDerivSliceMax f : ℚ) ≤ 3 * (borderTwoCutComplexity 1 3 5 f : ℚ) := by
      exact_mod_cast this
    linarith
  have h2 : (borderTwoCutComplexity 1 3 5 f : ℚ) ≤ (twoCutComplexity 1 3 5 f : ℚ) := by
    exact_mod_cast borderTwoCutComplexity_le_twoCutComplexity hf (by omega) (by omega)
  have h3 : (twoCutComplexity 1 3 5 f : ℚ) ≤
      ((t₀ + 2 * t₀ ^ 2 : ℕ) : ℚ) * (secondDerivSliceMax f : ℚ) := by
    by_cases hf0 : f = 0
    · subst hf0
      simp [twoCutComplexity_zero, secondDerivSliceMax_zero]
    · have hΔ1 : 1 ≤ secondDerivSliceMax f := one_le_secondDerivSliceMax hf hf0
      have hup := twoCutComplexity_le_completeness_bound hf
      have hnat : twoCutComplexity 1 3 5 f ≤ (t₀ + 2 * t₀ ^ 2) * secondDerivSliceMax f := by
        have h1' : oneCutComplexity 3 5 f * secondDerivSliceMax f ≤ t₀ * secondDerivSliceMax f :=
          Nat.mul_le_mul_right _ ht
        have h2' : 2 * (oneCutComplexity 3 5 f) ^ 2 ≤ 2 * t₀ ^ 2 * secondDerivSliceMax f := by
          calc
            2 * (oneCutComplexity 3 5 f) ^ 2 ≤ 2 * t₀ ^ 2 := by nlinarith
            _ = 2 * t₀ ^ 2 * 1 := (mul_one _).symm
            _ ≤ 2 * t₀ ^ 2 * secondDerivSliceMax f := Nat.mul_le_mul_left _ hΔ1
        calc
          twoCutComplexity 1 3 5 f
            ≤ oneCutComplexity 3 5 f * secondDerivSliceMax f + 2 * (oneCutComplexity 3 5 f) ^ 2 :=
                hup
          _ ≤ t₀ * secondDerivSliceMax f + 2 * t₀ ^ 2 * secondDerivSliceMax f :=
                Nat.add_le_add h1' h2'
          _ = (t₀ + 2 * t₀ ^ 2) * secondDerivSliceMax f := by ring
      exact_mod_cast hnat
  exact ⟨h1, h2, h3⟩

/-- **Corollary 6.4 (`cor:no-intrinsic`)**: There is no family of quintics `(f_n)` with
`C_3(f_n) = O(1)`, `\underline{C}_{1,3}(f_n) → ∞`, and `Δ_2(f_n) = o(\underline{C}_{1,3}(f_n))`
(`main.tex:646-655`). -/
theorem no_extraction_invisible_family {F : Type*} [Field F] [IsAlgClosed F] [CharZero F]
    {σ : ℕ → Type*} [∀ n, Fintype (σ n)]
    (f : (n : ℕ) → MvPolynomial (σ n) F) (hf : ∀ n, (f n).IsHomogeneous 5) :
    ¬ ((∃ t₀ : ℕ, ∀ n, oneCutComplexity 3 5 (f n) ≤ t₀) ∧
       Tendsto (fun n ↦ (borderTwoCutComplexity 1 3 5 (f n) : ℝ)) atTop atTop ∧
       Asymptotics.IsLittleO atTop
         (fun n ↦ (secondDerivSliceMax (f n) : ℝ))
         (fun n ↦ (borderTwoCutComplexity 1 3 5 (f n) : ℝ))) := by
  rintro ⟨⟨t₀, ht₀⟩, htend, hlittle⟩
  set K : ℝ := (t₀ + 2 * t₀ ^ 2 : ℕ) + 1
  have hKpos : 0 < K := by positivity
  have hinv_pos : 0 < K⁻¹ := inv_pos.mpr hKpos
  have hev1 : ∀ᶠ n in atTop,
      ‖(secondDerivSliceMax (f n) : ℝ)‖ ≤
        K⁻¹ * ‖(borderTwoCutComplexity 1 3 5 (f n) : ℝ)‖ :=
    hlittle.bound hinv_pos
  have hev2 : ∀ᶠ n in atTop, (1 : ℝ) ≤ (borderTwoCutComplexity 1 3 5 (f n) : ℝ) :=
    htend.eventually (Filter.eventually_ge_atTop 1)
  obtain ⟨n, hn1, hn2⟩ := (hev1.and hev2).exists
  have hbd := bounded_local_width_equivalence (hf n) (ht₀ n)
  have hupper_q : (borderTwoCutComplexity 1 3 5 (f n) : ℚ) ≤
      ((t₀ + 2 * t₀ ^ 2 : ℕ) : ℚ) * (secondDerivSliceMax (f n) : ℚ) :=
    hbd.2.1.trans hbd.2.2
  have hupper : (borderTwoCutComplexity 1 3 5 (f n) : ℝ) ≤
      ((t₀ + 2 * t₀ ^ 2 : ℕ) : ℝ) * (secondDerivSliceMax (f n) : ℝ) := by
    exact_mod_cast hupper_q
  have hΔ_le : (secondDerivSliceMax (f n) : ℝ) ≤
      K⁻¹ * (borderTwoCutComplexity 1 3 5 (f n) : ℝ) := by
    simpa [Real.norm_of_nonneg (Nat.cast_nonneg _)] using hn1
  have hmul : K * (secondDerivSliceMax (f n) : ℝ) ≤
      (borderTwoCutComplexity 1 3 5 (f n) : ℝ) := by
    have hmul' := mul_le_mul_of_nonneg_left hΔ_le hKpos.le
    simpa [mul_inv_cancel_left₀ hKpos.ne'] using hmul'
  have hΔ_nonneg : (0 : ℝ) ≤ (secondDerivSliceMax (f n) : ℝ) := Nat.cast_nonneg _
  have hΔ_pos : (0 : ℝ) < (secondDerivSliceMax (f n) : ℝ) := by
    by_contra hle
    have h0 : (secondDerivSliceMax (f n) : ℝ) = 0 := le_antisymm (not_lt.mp hle) hΔ_nonneg
    rw [h0, mul_zero] at hupper
    linarith
  have hstrict : ((t₀ + 2 * t₀ ^ 2 : ℕ) : ℝ) * (secondDerivSliceMax (f n) : ℝ) <
      K * (secondDerivSliceMax (f n) : ℝ) := by
    have : ((t₀ + 2 * t₀ ^ 2 : ℕ) : ℝ) < K := by simp [K]
    exact mul_lt_mul_of_pos_right this hΔ_pos
  linarith

/-- **Corollary 6.4 (`cor:no-intrinsic`, second sentence)**: The impossibility remains true when
one additionally requires `C_1(f_n) = O(1)` (`main.tex:655`). -/
theorem no_extraction_invisible_family_bounded_C1 {F : Type*} [Field F] [IsAlgClosed F]
    [CharZero F] {σ : ℕ → Type*} [∀ n, Fintype (σ n)]
    (f : (n : ℕ) → MvPolynomial (σ n) F) (hf : ∀ n, (f n).IsHomogeneous 5) :
    ¬ ((∃ t₀ : ℕ, ∀ n, oneCutComplexity 3 5 (f n) ≤ t₀) ∧
       (∃ s₀ : ℕ, ∀ n, oneCutComplexity 1 5 (f n) ≤ s₀) ∧
       Tendsto (fun n ↦ (borderTwoCutComplexity 1 3 5 (f n) : ℝ)) atTop atTop ∧
       Asymptotics.IsLittleO atTop
         (fun n ↦ (secondDerivSliceMax (f n) : ℝ))
         (fun n ↦ (borderTwoCutComplexity 1 3 5 (f n) : ℝ))) :=
  fun ⟨hC3, _, htend, hlittle⟩ ↦ no_extraction_invisible_family f hf ⟨hC3, htend, hlittle⟩

end SecondDerivativeCompleteness

end Papers.arxiv_2608_07611
