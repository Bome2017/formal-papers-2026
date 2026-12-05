module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jerzy Kąkol, "Normal sequences without
   strongly normal subsequences", arXiv:2609.17432, https://arxiv.org/abs/2609.17432. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Normed.DemiDunfordPettis.Basic
public import Mathlib.SetTheory.Cardinal.Order
public import Papers.arxiv_2609_17432.Construction
public import TauCeti.Analysis.Normed.Module.WeakSpace.EberleinSmulian
public import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Structural Remarks on Subsequence Summability Domains and $\ell_1(\Gamma)$

Formalization of Section 2 Remarks 2.2 and 2.3 of
Jerzy Kąkol, *"Normal sequences without strongly normal subsequences"*:

- **Remark 2.2**: For the sequence $(y_n^*) \subset \ell_1([\mathbb{N}]^\infty)^*$ constructed in
  Proposition 2.1, the closed linear span of
  $\{v_A = \frac{1}{2}(e_A - e_{A \cup \{0\}}) : A \subseteq \mathbb{N} \setminus \{0\}\text{
  infinite}\}$ is linearly isometric to $\ell_1(\mathfrak{c})$ and lies inside $D_B(y^*)$ for
  every $B \in [\mathbb{N}]^\infty$. Consequently, every $D_B(y^*)$ is non-separable; moreover,
  $e_A \in D_B(y^*)$ whenever $A \cap B$ is finite.
- **Remark 2.3**: Every infinite-dimensional $\ell_1(\Gamma)^*$ admits a strongly normal sequence
  (coordinate functionals along a countably infinite subset of $\Gamma$, whose summability domain
  is all of $\ell_1(\Gamma)$). By the Schur property of $\ell_1(\Gamma)$ and the
  Eberlein–Šmulian theorem, weakly compact subsets of $\ell_1(\Gamma)$ are norm compact, so
  $\ell_1(\Gamma)$ is not weakly compactly generated whenever $\Gamma$ is uncountable.

## Main declarations

- `Papers.arxiv_2609_17432.InfPosNatSubsets`: infinite subsets $A \subseteq \mathbb{N}$ with
  $0 \notin A$.
- `Papers.arxiv_2609_17432.domainBasisVec`: vectors
  $v_A = \frac{1}{2}(e_A - e_{A \cup \{0\}})$.
- `Papers.arxiv_2609_17432.linearIsometryEquiv_closure_span_domainBasisVec` and
  `Papers.arxiv_2609_17432.linearIsometryEquiv_lp_continuum_closure_span_domainBasisVec`:
  linear isometries identifying $\overline{\mathrm{span}}\{v_A\}$ with
  $\ell_1(\{A \in [\mathbb{N}]^\infty : 0 \notin A\})$ and $\ell_1(\mathfrak{c})$.
- `Papers.arxiv_2609_17432.closure_span_domainBasisVec_le_subseqSummabilityDomain`: inclusion
  $\overline{\mathrm{span}}\{v_A\} \subseteq D_B(y^*)$ for all $B \in [\mathbb{N}]^\infty$.
- `Papers.arxiv_2609_17432.not_separableSpace_subseqSummabilityDomain`: non-separability of
  $D_B(y^*)$ for every $B \in [\mathbb{N}]^\infty$.
- `Papers.arxiv_2609_17432.single_mem_subseqSummabilityDomain_of_finite_inter`: membership
  $e_A \in D_B(y^*)$ whenever $A \cap B$ is finite.
- `Papers.arxiv_2609_17432.exists_isStronglyNormalSequence_lp_one`: existence of a strongly normal
  sequence in $\ell_1(\Gamma)^*$ for every infinite set $\Gamma$.
- `Papers.arxiv_2609_17432.isCompact_of_isCompact_toWeakSpace_lp_one` and
  `Papers.arxiv_2609_17432.not_wcg_lp_one_of_uncountable`: weak compactness implies norm
  compactness in $\ell_1(\Gamma)$, and uncountable $\ell_1(\Gamma)$ is not WCG.

## Source correspondence

- `Kakol_normal_sequences_revised.tex`:
  - Section 2, lines 226–270.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_17432

open Cardinal Filter Topology
open scoped ENNReal

section Remarks

universe u

/-- The family of infinite subsets of $\mathbb{N} \setminus \{0\}$ (`0 ∉ A`). -/
abbrev InfPosNatSubsets : Type := {A : Set ℕ // A.Infinite ∧ 0 ∉ A}

/-- The family of infinite subsets of $\mathbb{N} \setminus \{0\}$ has cardinality
$\mathfrak{c}$. -/
theorem mk_infPosNatSubsets : #InfPosNatSubsets = 𝔠 := by
  refine le_antisymm ?_ ?_
  · calc
      #InfPosNatSubsets ≤ #(Set ℕ) := Cardinal.mk_le_of_injective Subtype.val_injective
      _ = 𝔠 := Cardinal.mk_set_nat
  · rw [← mk_infNatSubsets]
    refine Cardinal.mk_le_of_injective (f := fun A : InfNatSubsets ↦
      (⟨(· + 1) '' A.1, A.2.image (add_left_injective 1).injOn, by simp⟩ : InfPosNatSubsets)) ?_
    intro A B h
    have himg : (· + 1) '' A.1 = (· + 1) '' B.1 :=
      congrArg (Subtype.val : InfPosNatSubsets → Set ℕ) h
    exact Subtype.ext ((Set.image_injective.mpr (add_left_injective 1)) himg)

private def inclZero (A : InfPosNatSubsets) : InfNatSubsets := ⟨A.1, A.2.1⟩

private def inclUnionZero (A : InfPosNatSubsets) : InfNatSubsets :=
  ⟨A.1 ∪ {0}, A.2.1.mono Set.subset_union_left⟩

private lemma inclZero_ne_inclUnionZero' (A A' : InfPosNatSubsets) :
    inclZero A ≠ inclUnionZero A' := by
  intro h; have hmem : (0 : ℕ) ∈ (inclUnionZero A').1 := Or.inr rfl
  rw [← h] at hmem; exact A.2.2 hmem

private lemma inclZero_ne_inclUnionZero (A : InfPosNatSubsets) : inclZero A ≠ inclUnionZero A :=
  inclZero_ne_inclUnionZero' A A

private lemma inclZero_injective : Function.Injective inclZero :=
  fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : InfNatSubsets → Set ℕ) h)

private lemma inclUnionZero_injective : Function.Injective inclUnionZero := by
  intro A B h
  have hdiff : (A.1 ∪ {0}) \ {0} = (B.1 ∪ {0}) \ {0} :=
    congrArg (· \ {0}) (congrArg (Subtype.val : InfNatSubsets → Set ℕ) h)
  simp only [Set.union_sdiff_right, Set.sdiff_singleton_eq_self A.2.2,
    Set.sdiff_singleton_eq_self B.2.2] at hdiff
  exact Subtype.ext hdiff

/-- The vector $v_A = \frac{1}{2}(e_A - e_{A \cup \{0\}}) \in \ell_1([\mathbb{N}]^\infty)$ for
an infinite subset $A \subseteq \mathbb{N} \setminus \{0\}$ (Remark 2.2, ). -/
noncomputable def domainBasisVec (𝕜 : Type*) [RCLike 𝕜] (A : InfPosNatSubsets) :
    lp (fun _ : InfNatSubsets ↦ 𝕜) 1 :=
  ((1 / 2 : 𝕜)) • (lp.single 1 (inclZero A) (1 : 𝕜) - lp.single 1 (inclUnionZero A) (1 : 𝕜))

private lemma domainBasisVec_apply (𝕜 : Type*) [RCLike 𝕜] (A : InfPosNatSubsets)
    (C : InfNatSubsets) :
    domainBasisVec 𝕜 A C = ((1 / 2 : 𝕜)) *
      ((lp.single 1 (inclZero A) (1 : 𝕜) : lp (fun _ : InfNatSubsets ↦ 𝕜) 1) C -
        (lp.single 1 (inclUnionZero A) (1 : 𝕜) : lp (fun _ : InfNatSubsets ↦ 𝕜) 1) C) :=
  rfl

private lemma domainBasisVec_apply_inclZero (𝕜 : Type*) [RCLike 𝕜] (A : InfPosNatSubsets) :
    domainBasisVec 𝕜 A (inclZero A) = 1 / 2 := by
  classical
  rw [domainBasisVec_apply, lp.single_apply_self,
    lp.single_apply_ne (E := fun _ : InfNatSubsets ↦ 𝕜) 1 _ _ (inclZero_ne_inclUnionZero A)]
  ring

private lemma domainBasisVec_apply_inclUnionZero (𝕜 : Type*) [RCLike 𝕜] (A : InfPosNatSubsets) :
    domainBasisVec 𝕜 A (inclUnionZero A) = -(1 / 2) := by
  classical
  rw [domainBasisVec_apply,
    lp.single_apply_ne (E := fun _ : InfNatSubsets ↦ 𝕜) 1 _ _ (inclZero_ne_inclUnionZero A).symm,
    lp.single_apply_self]
  ring

private lemma domainBasisVec_apply_of_ne (𝕜 : Type*) [RCLike 𝕜] (A : InfPosNatSubsets)
    {C : InfNatSubsets} (h1 : C ≠ inclZero A) (h2 : C ≠ inclUnionZero A) :
    domainBasisVec 𝕜 A C = 0 := by
  classical
  rw [domainBasisVec_apply, lp.single_apply_ne (E := fun _ : InfNatSubsets ↦ 𝕜) 1 _ _ h1,
    lp.single_apply_ne (E := fun _ : InfNatSubsets ↦ 𝕜) 1 _ _ h2]
  ring

/-- Each vector `domainBasisVec 𝕜 A` has unit norm (`‖domainBasisVec 𝕜 A‖ = 1`). -/
theorem norm_domainBasisVec (𝕜 : Type*) [RCLike 𝕜] (A : InfPosNatSubsets) :
    ‖domainBasisVec 𝕜 A‖ = 1 := by
  classical
  rw [← (lp.hasSum_norm_one (domainBasisVec 𝕜 A)).tsum_eq,
    tsum_eq_sum (s := ({inclZero A, inclUnionZero A} : Finset InfNatSubsets))]
  · rw [Finset.sum_pair (inclZero_ne_inclUnionZero A),
      domainBasisVec_apply_inclZero, domainBasisVec_apply_inclUnionZero, norm_neg]
    have hhalf : ‖(1 / 2 : 𝕜)‖ = 1 / 2 := by norm_num
    linarith
  · intro C hC; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hC
    rw [domainBasisVec_apply_of_ne 𝕜 A hC.1 hC.2, norm_zero]

private lemma dist_domainBasisVec_ge_half (𝕜 : Type*) [RCLike 𝕜]
    {A A' : InfPosNatSubsets} (hAA' : A ≠ A') :
    1 / 2 ≤ dist (domainBasisVec 𝕜 A) (domainBasisVec 𝕜 A') := by
  rw [dist_eq_norm]
  have hcoord : (domainBasisVec 𝕜 A - domainBasisVec 𝕜 A') (inclZero A) = 1 / 2 := by
    rw [lp.coeFn_sub, Pi.sub_apply, domainBasisVec_apply_inclZero,
      domainBasisVec_apply_of_ne 𝕜 A' (fun h ↦ hAA' (inclZero_injective h))
        (inclZero_ne_inclUnionZero' A A'), sub_zero]
  have hle := lp.norm_apply_le_norm (by norm_num : (1 : ℝ≥0∞) ≠ 0)
    (domainBasisVec 𝕜 A - domainBasisVec 𝕜 A') (inclZero A)
  rw [hcoord] at hle
  have hhalf : ‖(1 / 2 : 𝕜)‖ = 1 / 2 := by norm_num
  linarith

private lemma count_union_zero_of_mem {A : InfPosNatSubsets} {k : ℕ} (hk : k ∈ A.1) :
    @Nat.count (· ∈ (inclUnionZero A).1) (Classical.decPred _) k =
      @Nat.count (· ∈ (inclZero A).1) (Classical.decPred _) k + 1 := by
  classical
  have h0_mem : 0 ∈ Finset.range k :=
    Finset.mem_range.mpr (Nat.pos_of_ne_zero fun h0 ↦ A.2.2 (by rwa [h0] at hk))
  have hfilter :
      (Finset.range k).filter (fun x ↦ x ∈ (inclUnionZero A).1) =
        insert 0 ((Finset.range k).filter (fun x ↦ x ∈ (inclZero A).1)) := by
    ext x; rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_filter]
    change x ∈ Finset.range k ∧ (x ∈ A.1 ∨ x = 0) ↔ x = 0 ∨ x ∈ Finset.range k ∧ x ∈ A.1
    constructor
    · rintro ⟨hx, hxA | rfl⟩
      · exact Or.inr ⟨hx, hxA⟩
      · exact Or.inl rfl
    · rintro (rfl | ⟨hx, hxA⟩)
      · exact ⟨h0_mem, Or.inr rfl⟩
      · exact ⟨hx, Or.inl hxA⟩
  have h0_notMem : 0 ∉ (Finset.range k).filter (fun x ↦ x ∈ (inclZero A).1) := by
    rw [Finset.mem_filter]; exact fun h ↦ A.2.2 h.2
  have h1 : @Nat.count (· ∈ (inclUnionZero A).1) (Classical.decPred _) k =
      ((Finset.range k).filter (fun x ↦ x ∈ (inclUnionZero A).1)).card := by
    convert Nat.count_eq_card_filter_range (p := fun x ↦ x ∈ (inclUnionZero A).1) k
  have h2 : @Nat.count (· ∈ (inclZero A).1) (Classical.decPred _) k =
      ((Finset.range k).filter (fun x ↦ x ∈ (inclZero A).1)).card := by
    convert Nat.count_eq_card_filter_range (p := fun x ↦ x ∈ (inclZero A).1) k
  rw [h1, h2, hfilter, Finset.card_insert_of_notMem h0_notMem]

private lemma constructionSeq_domainBasisVec_zero (𝕜 : Type*) [RCLike 𝕜] (A : InfPosNatSubsets) :
    ‖constructionSeq 𝕜 0 (domainBasisVec 𝕜 A)‖ = 1 / 2 := by
  have hval : constructionSeq 𝕜 0 (domainBasisVec 𝕜 A) =
      ((1 / 2 : 𝕜)) * ((coeffReal 0 (inclZero A) - coeffReal 0 (inclUnionZero A) : ℝ) : 𝕜) := by
    dsimp only [domainBasisVec]
    rw [map_smul, map_sub, constructionSeq_apply_single, constructionSeq_apply_single,
      RCLike.ofReal_sub]; ring
  have hc1 : coeffReal 0 (inclUnionZero A) = 1 := by
    have hnth0 : Nat.nth (· ∈ (inclUnionZero A).1) 0 = 0 := by
      rw [Nat.nth_zero]; exact Nat.sInf_eq_zero.mpr (Or.inl (Or.inr rfl))
    have h := coeffReal_nth (inclUnionZero A) 0; rw [hnth0] at h; simpa using h
  rw [hval, coeffReal_of_notMem A.2.2, hc1, norm_mul]
  have hhalf : ‖(1 / 2 : 𝕜)‖ = 1 / 2 := by norm_num
  have hdiff : ‖(((0 : ℝ) - 1 : ℝ) : 𝕜)‖ = 1 := by rw [RCLike.norm_ofReal]; norm_num
  rw [hhalf, hdiff, mul_one]

private lemma norm_constructionSeq_domainBasisVec_succ (𝕜 : Type*) [RCLike 𝕜]
    (A : InfPosNatSubsets) (m : ℕ) :
    ‖constructionSeq 𝕜 (m + 1) (domainBasisVec 𝕜 A)‖ =
      @ite _ (m + 1 ∈ A.1) (Classical.propDecidable _)
        ((1 / 2 : ℝ) *
          (1 / ((@Nat.count (· ∈ (inclZero A).1) (Classical.decPred _) (m + 1) + 1 : ℕ) : ℝ) -
            1 / ((@Nat.count (· ∈ (inclZero A).1) (Classical.decPred _) (m + 1) + 2 : ℕ) : ℝ)))
        0 := by
  classical
  have hval : constructionSeq 𝕜 (m + 1) (domainBasisVec 𝕜 A) =
      ((1 / 2 : 𝕜)) *
        ((coeffReal (m + 1) (inclZero A) - coeffReal (m + 1) (inclUnionZero A) : ℝ) : 𝕜) := by
    dsimp only [domainBasisVec]
    rw [map_smul, map_sub, constructionSeq_apply_single, constructionSeq_apply_single,
      RCLike.ofReal_sub]; ring
  rw [hval, norm_mul, RCLike.norm_ofReal]
  have hhalf : ‖(1 / 2 : 𝕜)‖ = 1 / 2 := by norm_num
  rw [hhalf]
  by_cases hm : m + 1 ∈ A.1
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hm h]
    have hc1 : coeffReal (m + 1) (inclZero A) =
        1 / ((@Nat.count (· ∈ (inclZero A).1) (Classical.decPred _) (m + 1) + 1 : ℕ) : ℝ) :=
      coeffReal_of_mem (A := inclZero A) hm
    have hc2 : coeffReal (m + 1) (inclUnionZero A) =
        1 / ((@Nat.count (· ∈ (inclZero A).1) (Classical.decPred _) (m + 1) + 2 : ℕ) : ℝ) := by
      have h := coeffReal_of_mem (A := inclUnionZero A) (Or.inl hm)
      convert h using 2; rw [count_union_zero_of_mem hm]
    rw [hc1, hc2, abs_of_nonneg]
    exact sub_nonneg.mpr
      (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.le_succ _))
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm]
    have hm2 : m + 1 ∉ (inclUnionZero A).1 := by simp [inclUnionZero, hm]
    rw [coeffReal_of_notMem (A := inclZero A) hm, coeffReal_of_notMem hm2,
      sub_self, abs_zero, mul_zero]

private lemma hasSum_telescoping_harmonic_diff :
    HasSum (fun j : ℕ ↦ 1 / ((j + 1 : ℕ) : ℝ) - 1 / ((j + 2 : ℕ) : ℝ)) 1 := by
  rw [hasSum_iff_tendsto_nat_of_nonneg]
  · have hsum : ∀ N : ℕ,
        ∑ j ∈ Finset.range N, (1 / ((j + 1 : ℕ) : ℝ) - 1 / ((j + 2 : ℕ) : ℝ)) =
          1 - 1 / ((N + 1 : ℕ) : ℝ) := by
      intro N; induction N with
      | zero => norm_num
      | succ N ih => rw [Finset.sum_range_succ, ih]; ring
    simp_rw [hsum]
    simpa [Nat.cast_add] using
      tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  · intro j; exact sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.le_succ _))

/-- For every infinite $A \subseteq \mathbb{N} \setminus \{0\}$, we have
$\sum_{n=0}^{\infty} \|y_n^*(v_A)\| = 1$, so $v_A \in D_{\mathbb{N}}(y^*)$. -/
theorem hasSum_norm_constructionSeq_domainBasisVec (𝕜 : Type*) [RCLike 𝕜] (A : InfPosNatSubsets) :
    HasSum (fun n : ℕ ↦ ‖constructionSeq 𝕜 n (domainBasisVec 𝕜 A)‖) 1 := by
  classical
  rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one, constructionSeq_domainBasisVec_zero]
  have hgoal : (1 : ℝ) - 1 / 2 = (1 / 2 : ℝ) * 1 := by norm_num
  rw [hgoal]
  let ψ : ℕ → ℕ := fun j ↦ Nat.nth (· ∈ (inclZero A).1) j - 1
  have hψ_add : ∀ j : ℕ, ψ j + 1 = Nat.nth (· ∈ (inclZero A).1) j := by
    intro j
    have hmem : Nat.nth (· ∈ (inclZero A).1) j ∈ A.1 := Nat.nth_mem_of_infinite A.2.1 j
    exact Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr fun h0 ↦ A.2.2 (by rwa [h0] at hmem))
  have hψ_inj : Function.Injective ψ := by
    intro j₁ j₂ h
    have h' : Nat.nth (· ∈ (inclZero A).1) j₁ = Nat.nth (· ∈ (inclZero A).1) j₂ := by
      rw [← hψ_add j₁, ← hψ_add j₂, h]
    exact Nat.nth_injective A.2.1 h'
  have hsub : HasSum (fun j : ℕ ↦ ‖constructionSeq 𝕜 (ψ j + 1) (domainBasisVec 𝕜 A)‖)
      ((1 / 2 : ℝ) * 1) := by
    refine (hasSum_telescoping_harmonic_diff.mul_left (1 / 2 : ℝ)).congr_fun fun j ↦ ?_
    rw [norm_constructionSeq_domainBasisVec_succ, hψ_add j]
    have hmem : Nat.nth (· ∈ (inclZero A).1) j ∈ A.1 := Nat.nth_mem_of_infinite A.2.1 j
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hmem h]
    have hcnt : @Nat.count (· ∈ (inclZero A).1) (Classical.decPred _)
        (Nat.nth (· ∈ (inclZero A).1) j) = j :=
      Nat.nth_injective A.2.1 (Nat.nth_count hmem)
    rw [hcnt]
  refine (Function.Injective.hasSum_iff hψ_inj ?_).mp hsub
  intro m hm
  rw [norm_constructionSeq_domainBasisVec_succ]
  have hnotMem : m + 1 ∉ A.1 := by
    intro hmem; apply hm
    let j := @Nat.count (· ∈ (inclZero A).1) (Classical.decPred _) (m + 1)
    refine ⟨j, ?_⟩
    have hj : Nat.nth (· ∈ (inclZero A).1) j = m + 1 := Nat.nth_count hmem
    dsimp only [ψ]; omega
  convert ite_eq_right_iff.mpr fun h ↦ absurd h hnotMem

/-- Each vector `domainBasisVec 𝕜 A` belongs to `summabilityDomain (constructionSeq 𝕜)`. -/
theorem domainBasisVec_mem_summabilityDomain (𝕜 : Type*) [RCLike 𝕜] (A : InfPosNatSubsets) :
    domainBasisVec 𝕜 A ∈ summabilityDomain (constructionSeq 𝕜) :=
  (hasSum_norm_constructionSeq_domainBasisVec 𝕜 A).summable

private noncomputable def embedPosCoord (𝕜 : Type*) [RCLike 𝕜]
    (w : lp (fun _ : InfPosNatSubsets ↦ 𝕜) 1) (C : InfNatSubsets) : 𝕜 :=
  @dite _ (0 ∉ C.1) (Classical.propDecidable _)
    (fun h ↦ ((1 / 2 : 𝕜)) * w ⟨C.1, ⟨C.2, h⟩⟩)
    (fun _ ↦ -(((1 / 2 : 𝕜)) * w ⟨C.1 \ {0}, ⟨C.2.sdiff (Set.finite_singleton 0), by simp⟩⟩))

private lemma embedPosCoord_of_notMem (𝕜 : Type*) [RCLike 𝕜]
    (w : lp (fun _ : InfPosNatSubsets ↦ 𝕜) 1) {C : InfNatSubsets} (h : 0 ∉ C.1) :
    embedPosCoord 𝕜 w C = ((1 / 2 : 𝕜)) * w ⟨C.1, ⟨C.2, h⟩⟩ := by
  classical
  dsimp only [embedPosCoord]
  convert dite_eq_left_iff.mpr fun h' ↦ absurd h h'
  rfl

private lemma embedPosCoord_of_mem (𝕜 : Type*) [RCLike 𝕜]
    (w : lp (fun _ : InfPosNatSubsets ↦ 𝕜) 1) {C : InfNatSubsets} (h : ¬ (0 ∉ C.1)) :
    embedPosCoord 𝕜 w C =
      -(((1 / 2 : 𝕜)) * w ⟨C.1 \ {0}, ⟨C.2.sdiff (Set.finite_singleton 0), by simp⟩⟩) := by
  classical
  dsimp only [embedPosCoord]
  convert dite_eq_right_iff.mpr fun h' ↦ absurd h h'
  simp

private lemma embedPosCoord_inclZero (𝕜 : Type*) [RCLike 𝕜]
    (w : lp (fun _ : InfPosNatSubsets ↦ 𝕜) 1) (A : InfPosNatSubsets) :
    embedPosCoord 𝕜 w (inclZero A) = ((1 / 2 : 𝕜)) * w A :=
  embedPosCoord_of_notMem 𝕜 w A.2.2

private lemma embedPosCoord_inclUnionZero (𝕜 : Type*) [RCLike 𝕜]
    (w : lp (fun _ : InfPosNatSubsets ↦ 𝕜) 1) (A : InfPosNatSubsets) :
    embedPosCoord 𝕜 w (inclUnionZero A) = -(((1 / 2 : 𝕜)) * w A) := by
  rw [embedPosCoord_of_mem 𝕜 w (not_not.mpr (Or.inr rfl))]
  have hsub : (⟨(inclUnionZero A).1 \ {0},
      ⟨(inclUnionZero A).2.sdiff (Set.finite_singleton 0), by simp⟩⟩ : InfPosNatSubsets) = A :=
    inclUnionZero_injective (by apply Subtype.ext; dsimp only [inclUnionZero]; simp)
  rw [hsub]

private def noZeroSet : Set InfNatSubsets := {C : InfNatSubsets | 0 ∉ C.1}

private def equivNoZeroSet : InfPosNatSubsets ≃ noZeroSet where
  toFun A := ⟨inclZero A, A.2.2⟩
  invFun C := ⟨C.1.1, ⟨C.1.2, C.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def equivComplNoZeroSet : InfPosNatSubsets ≃ (noZeroSetᶜ : Set InfNatSubsets) where
  toFun A := ⟨inclUnionZero A, not_not.mpr (Or.inr rfl)⟩
  invFun C := ⟨C.1.1 \ {0}, ⟨C.1.2.sdiff (Set.finite_singleton 0), by simp⟩⟩
  left_inv A := inclUnionZero_injective (by
    apply Subtype.ext; dsimp only [inclUnionZero]; ext x; simp)
  right_inv C := by
    apply Subtype.ext; apply Subtype.ext; dsimp only [inclUnionZero]; ext x
    change x ∈ C.1.1 \ {0} ∪ {0} ↔ x ∈ C.1.1
    simp only [Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff]
    constructor
    · rintro (⟨hx, _⟩ | rfl)
      · exact hx
      · exact not_not.mp C.2
    · intro hx
      by_cases hx0 : x = 0
      · exact Or.inr hx0
      · exact Or.inl ⟨hx, hx0⟩

private lemma summable_and_tsum_norm_embedPosCoord (𝕜 : Type*) [RCLike 𝕜]
    (w : lp (fun _ : InfPosNatSubsets ↦ 𝕜) 1) :
    Summable (fun C : InfNatSubsets ↦ ‖embedPosCoord 𝕜 w C‖) ∧
      ∑' C : InfNatSubsets, ‖embedPosCoord 𝕜 w C‖ = ‖w‖ := by
  have hw : Summable (fun A : InfPosNatSubsets ↦ ‖w A‖) := (lp.hasSum_norm_one w).summable
  have hhalf : ‖(1 / 2 : 𝕜)‖ = 1 / 2 := by norm_num
  have hL_eq : (fun x : noZeroSet ↦ ‖embedPosCoord 𝕜 w x.1‖) ∘ equivNoZeroSet =
      fun A : InfPosNatSubsets ↦ (1 / 2 : ℝ) * ‖w A‖ := by
    ext A; change ‖embedPosCoord 𝕜 w (inclZero A)‖ = (1 / 2 : ℝ) * ‖w A‖
    rw [embedPosCoord_inclZero, norm_mul, hhalf]
  have hR_eq : (fun x : (noZeroSetᶜ : Set InfNatSubsets) ↦ ‖embedPosCoord 𝕜 w x.1‖) ∘
      equivComplNoZeroSet = fun A : InfPosNatSubsets ↦ (1 / 2 : ℝ) * ‖w A‖ := by
    ext A; change ‖embedPosCoord 𝕜 w (inclUnionZero A)‖ = (1 / 2 : ℝ) * ‖w A‖
    rw [embedPosCoord_inclUnionZero, norm_neg, norm_mul, hhalf]
  have hsumL : Summable (fun x : noZeroSet ↦ ‖embedPosCoord 𝕜 w x.1‖) := by
    rw [← equivNoZeroSet.summable_iff, hL_eq]; exact hw.mul_left (1 / 2 : ℝ)
  have hsumR : Summable (fun x : (noZeroSetᶜ : Set InfNatSubsets) ↦ ‖embedPosCoord 𝕜 w x.1‖) := by
    rw [← equivComplNoZeroSet.summable_iff, hR_eq]; exact hw.mul_left (1 / 2 : ℝ)
  refine ⟨(summable_subtype_and_compl (s := noZeroSet)).mp ⟨hsumL, hsumR⟩, ?_⟩
  rw [← Summable.tsum_add_tsum_compl hsumL hsumR]
  have htsumL : ∑' x : noZeroSet, ‖embedPosCoord 𝕜 w x.1‖ = (1 / 2 : ℝ) * ‖w‖ := by
    rw [← equivNoZeroSet.tsum_eq,
      show (fun c : InfPosNatSubsets ↦ ‖embedPosCoord 𝕜 w (equivNoZeroSet c).1‖) = _ from hL_eq,
      tsum_mul_left, (lp.hasSum_norm_one w).tsum_eq]
  have htsumR : ∑' x : (noZeroSetᶜ : Set InfNatSubsets), ‖embedPosCoord 𝕜 w x.1‖ =
      (1 / 2 : ℝ) * ‖w‖ := by
    have hcongr : (fun c : InfPosNatSubsets ↦ ‖embedPosCoord 𝕜 w (equivComplNoZeroSet c).1‖) =
        fun A : InfPosNatSubsets ↦ (1 / 2 : ℝ) * ‖w A‖ := hR_eq
    rw [← equivComplNoZeroSet.tsum_eq, hcongr, tsum_mul_left, (lp.hasSum_norm_one w).tsum_eq]
  linarith

/-- Linear isometry $\ell_1(\{A \in [\mathbb{N}]^\infty : 0 \notin A\}) \to_{\mathrm{li}}
\ell_1([\mathbb{N}]^\infty)$ sending $e_A \mapsto v_A = \frac{1}{2}(e_A - e_{A \cup \{0\}})$. -/
noncomputable def domainSpanIsometry (𝕜 : Type*) [RCLike 𝕜] :
    lp (fun _ : InfPosNatSubsets ↦ 𝕜) 1 →ₗᵢ[𝕜] lp (fun _ : InfNatSubsets ↦ 𝕜) 1 where
  toFun w := ⟨embedPosCoord 𝕜 w, memℓp_gen (by
    have h := (summable_and_tsum_norm_embedPosCoord 𝕜 w).1
    exact h.congr fun C ↦ by rw [ENNReal.toReal_one, Real.rpow_one])⟩
  map_add' w₁ w₂ := by
    apply lp.ext; funext C
    change embedPosCoord 𝕜 (w₁ + w₂) C = embedPosCoord 𝕜 w₁ C + embedPosCoord 𝕜 w₂ C
    by_cases h0 : 0 ∉ C.1
    · rw [embedPosCoord_of_notMem 𝕜 _ h0, embedPosCoord_of_notMem 𝕜 _ h0,
        embedPosCoord_of_notMem 𝕜 _ h0, lp.coeFn_add, Pi.add_apply, mul_add]
    · rw [embedPosCoord_of_mem 𝕜 _ h0, embedPosCoord_of_mem 𝕜 _ h0,
        embedPosCoord_of_mem 𝕜 _ h0, lp.coeFn_add, Pi.add_apply]; ring
  map_smul' c w := by
    apply lp.ext; funext C
    change embedPosCoord 𝕜 (c • w) C = c • embedPosCoord 𝕜 w C
    by_cases h0 : 0 ∉ C.1
    · rw [embedPosCoord_of_notMem 𝕜 _ h0, embedPosCoord_of_notMem 𝕜 _ h0,
        lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_left_comm]
    · rw [embedPosCoord_of_mem 𝕜 _ h0, embedPosCoord_of_mem 𝕜 _ h0,
        lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, smul_eq_mul]; ring
  norm_map' w := by
    rw [← (lp.hasSum_norm_one _).tsum_eq]
    exact (summable_and_tsum_norm_embedPosCoord 𝕜 w).2

private lemma domainSpanIsometry_single (𝕜 : Type*) [RCLike 𝕜] (A : InfPosNatSubsets) :
    domainSpanIsometry 𝕜 (lp.single 1 A (1 : 𝕜)) = domainBasisVec 𝕜 A := by
  classical
  apply lp.ext; funext C
  change embedPosCoord 𝕜 (lp.single 1 A (1 : 𝕜)) C = domainBasisVec 𝕜 A C
  by_cases h0 : 0 ∉ C.1
  · by_cases hCA : C = inclZero A
    · subst hCA; rw [embedPosCoord_inclZero, lp.single_apply_self, domainBasisVec_apply_inclZero,
        mul_one]
    · rw [embedPosCoord_of_notMem 𝕜 _ h0]
      have hne : (⟨C.1, ⟨C.2, h0⟩⟩ : InfPosNatSubsets) ≠ A := fun h ↦
        hCA (Subtype.ext (congrArg (Subtype.val : InfPosNatSubsets → Set ℕ) h))
      have hne2 : C ≠ inclUnionZero A := fun h ↦ h0 (h ▸ Or.inr rfl)
      rw [lp.single_apply_ne (E := fun _ : InfPosNatSubsets ↦ 𝕜) 1 A (1 : 𝕜) hne,
        domainBasisVec_apply_of_ne 𝕜 A hCA hne2, mul_zero]
  · by_cases hCA : C = inclUnionZero A
    · subst hCA; rw [embedPosCoord_inclUnionZero, lp.single_apply_self,
        domainBasisVec_apply_inclUnionZero, mul_one]
    · rw [embedPosCoord_of_mem 𝕜 _ h0]
      have hne : (⟨C.1 \ {0}, ⟨C.2.sdiff (Set.finite_singleton 0), by simp⟩⟩ :
          InfPosNatSubsets) ≠ A := by
        intro h; apply hCA
        have hset : (C.1 \ {0}) ∪ {0} = A.1 ∪ {0} :=
          congrArg (· ∪ {0}) (congrArg (Subtype.val : InfPosNatSubsets → Set ℕ) h)
        apply Subtype.ext; dsimp only [inclUnionZero]; rw [← hset]; ext x
        change x ∈ C.1 ↔ x ∈ C.1 \ {0} ∪ {0}
        simp only [Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff]
        constructor
        · intro hx
          by_cases hx0 : x = 0
          · exact Or.inr hx0
          · exact Or.inl ⟨hx, hx0⟩
        · rintro (⟨hx, _⟩ | rfl)
          · exact hx
          · exact not_not.mp h0
      have hne1 : C ≠ inclZero A := fun h ↦ h0 (h ▸ A.2.2)
      rw [lp.single_apply_ne (E := fun _ : InfPosNatSubsets ↦ 𝕜) 1 A (1 : 𝕜) hne,
        domainBasisVec_apply_of_ne 𝕜 A hne1 hCA, mul_zero, neg_zero]

private lemma tendsto_sum_single_lp_one {ι : Type*} {𝕜 : Type*} [RCLike 𝕜] [DecidableEq ι]
    (w : lp (fun _ : ι ↦ 𝕜) 1) :
    Tendsto (fun s : Finset ι ↦ ∑ i ∈ s, w i • lp.single 1 i (1 : 𝕜)) atTop (𝓝 w) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hsum : HasSum (fun i : ι ↦ ‖w i‖) ‖w‖ := lp.hasSum_norm_one w
  have hev := Metric.tendsto_nhds.mp hsum ε hε
  rw [SummationFilter.unconditional_filter, Filter.eventually_atTop] at hev
  obtain ⟨s₀, hs₀⟩ := hev
  refine ⟨s₀, fun s hs ↦ ?_⟩
  have hdiff_norm : dist (∑ i ∈ s, w i • lp.single 1 i (1 : 𝕜)) w = ‖w‖ - ∑ i ∈ s, ‖w i‖ := by
    rw [dist_comm, dist_eq_norm, ← (lp.hasSum_norm_one _).tsum_eq]
    have hcoord : ∀ i : ι, ‖(w - ∑ j ∈ s, w j • lp.single 1 j (1 : 𝕜)) i‖ =
        ‖w i‖ - if i ∈ s then ‖w i‖ else 0 := by
      intro i
      rw [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_sum, Finset.sum_apply]
      by_cases hi : i ∈ s
      · rw [Finset.sum_eq_single i]
        · simp [hi]
        · intro j _ hji
          rw [lp.coeFn_smul, Pi.smul_apply,
            lp.single_apply_ne (E := fun _ : ι ↦ 𝕜) 1 j (1 : 𝕜) hji.symm, smul_zero]
        · intro hnot; exact absurd hi hnot
      · rw [Finset.sum_eq_zero]
        · simp [hi]
        · intro j hj
          have hji : i ≠ j := fun h ↦ hi (h ▸ hj)
          rw [lp.coeFn_smul, Pi.smul_apply,
            lp.single_apply_ne (E := fun _ : ι ↦ 𝕜) 1 j (1 : 𝕜) hji, smul_zero]
    simp_rw [hcoord]
    have hfin : Summable (fun i : ι ↦ if i ∈ s then ‖w i‖ else 0) :=
      summable_of_ne_finset_zero (s := s) fun i hi ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hi
    have hfin_tsum : ∑' i : ι, (if i ∈ s then ‖w i‖ else 0) = ∑ i ∈ s, ‖w i‖ := by
      rw [tsum_eq_sum (f := fun i : ι ↦ if i ∈ s then ‖w i‖ else 0)
        (L := SummationFilter.unconditional ι) (s := s)
        fun i hi ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hi]
      exact Finset.sum_congr rfl fun i hi ↦ ite_eq_left_iff.mpr fun h ↦ absurd hi h
    rw [hsum.summable.tsum_sub hfin, (lp.hasSum_norm_one w).tsum_eq, hfin_tsum]
  rw [hdiff_norm]
  have hs' : dist (∑ i ∈ s, ‖w i‖) ‖w‖ < ε := hs₀ s hs
  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg] at hs'
  · exact hs'
  · have hle : ∑ i ∈ s, ‖w i‖ ≤ ‖w‖ := by
      rw [← (lp.hasSum_norm_one w).tsum_eq]
      exact hsum.summable.sum_le_tsum s (fun _ _ ↦ norm_nonneg _)
    exact sub_nonneg.mpr hle

private lemma range_domainSpanIsometry_eq_closure_span (𝕜 : Type*) [RCLike 𝕜] :
    LinearMap.range (domainSpanIsometry 𝕜).toLinearMap =
      (Submodule.span 𝕜 (Set.range (domainBasisVec 𝕜))).topologicalClosure := by
  classical
  refine le_antisymm ?_ ?_
  · rintro _ ⟨w, rfl⟩
    change domainSpanIsometry 𝕜 w ∈
      ((Submodule.span 𝕜 (Set.range (domainBasisVec 𝕜))).topologicalClosure :
        Set (lp (fun _ : InfNatSubsets ↦ 𝕜) 1))
    rw [Submodule.topologicalClosure_coe]
    refine mem_closure_of_tendsto
      ((domainSpanIsometry 𝕜).continuous.tendsto w |>.comp (tendsto_sum_single_lp_one w))
      (Eventually.of_forall fun s ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [map_sum]
    refine Submodule.sum_mem _ fun A _ ↦ ?_
    rw [LinearIsometry.map_smul, domainSpanIsometry_single]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨A, rfl⟩)
  · refine Submodule.topologicalClosure_minimal _ ?_ ?_
    · rw [Submodule.span_le]
      rintro _ ⟨A, rfl⟩
      exact ⟨lp.single 1 A (1 : 𝕜), domainSpanIsometry_single 𝕜 A⟩
    · exact AntilipschitzWith.isClosed_range (domainSpanIsometry 𝕜).antilipschitzWith
        (domainSpanIsometry 𝕜).isometry.uniformContinuous

/-- **Remark 2.2**: the closed linear span of
$\{v_A : A \subseteq \mathbb{N} \setminus \{0\}\text{ infinite}\}$ in $\ell_1([\mathbb{N}]^\infty)$
is linearly isometric to $\ell_1(\{A \in [\mathbb{N}]^\infty : 0 \notin A\})$. -/
noncomputable def linearIsometryEquiv_closure_span_domainBasisVec (𝕜 : Type*) [RCLike 𝕜] :
    lp (fun _ : InfPosNatSubsets ↦ 𝕜) 1 ≃ₗᵢ[𝕜]
      (Submodule.span 𝕜 (Set.range (domainBasisVec 𝕜))).topologicalClosure :=
  (domainSpanIsometry 𝕜).equivRange.trans
    (LinearIsometryEquiv.ofEq _ _ (range_domainSpanIsometry_eq_closure_span 𝕜))

private noncomputable def lpCongrLeftOne (𝕜 : Type*) [RCLike 𝕜] {α β : Type*} (e : α ≃ β) :
    lp (fun _ : α ↦ 𝕜) 1 ≃ₗᵢ[𝕜] lp (fun _ : β ↦ 𝕜) 1 where
  toFun x := ⟨fun b ↦ x (e.symm b), memℓp_gen (by
    have hx : Summable (fun a : α ↦ ‖x a‖) := (lp.hasSum_norm_one x).summable
    exact (e.symm.summable_iff.mpr hx).congr fun b ↦ by
      dsimp only [Function.comp_apply]; rw [ENNReal.toReal_one, Real.rpow_one])⟩
  invFun y := ⟨fun a ↦ y (e a), memℓp_gen (by
    have hy : Summable (fun b : β ↦ ‖y b‖) := (lp.hasSum_norm_one y).summable
    exact (e.summable_iff.mpr hy).congr fun a ↦ by
      dsimp only [Function.comp_apply]; rw [ENNReal.toReal_one, Real.rpow_one])⟩
  left_inv x := by apply lp.ext; funext a; simp
  right_inv y := by apply lp.ext; funext b; simp
  map_add' _ _ := by apply lp.ext; funext _; rfl
  map_smul' _ _ := by apply lp.ext; funext _; rfl
  norm_map' x := by
    rw [← (lp.hasSum_norm_one _).tsum_eq, ← (lp.hasSum_norm_one x).tsum_eq]
    exact e.symm.tsum_eq (fun a ↦ ‖x a‖)

/-- **Remark 2.2**: explicit linear isometry between
$\ell_1(\mathfrak{c})$ (`lp (fun _ : Cardinal.continuum.{0}.out ↦ 𝕜) 1`) and the closed linear
span of $\{v_A : A \subseteq \mathbb{N} \setminus \{0\}\text{ infinite}\}$ in
$\ell_1([\mathbb{N}]^\infty)$. -/
noncomputable def linearIsometryEquiv_lp_continuum_closure_span_domainBasisVec
    (𝕜 : Type*) [RCLike 𝕜] :
    lp (fun _ : Cardinal.continuum.{0}.out ↦ 𝕜) 1 ≃ₗᵢ[𝕜]
      (Submodule.span 𝕜 (Set.range (domainBasisVec 𝕜))).topologicalClosure :=
  let e : Cardinal.continuum.{0}.out ≃ InfPosNatSubsets :=
    Classical.choice (Cardinal.eq.mp (by rw [Cardinal.mk_out, mk_infPosNatSubsets]))
  (lpCongrLeftOne 𝕜 e).trans (linearIsometryEquiv_closure_span_domainBasisVec 𝕜)

/-- The entire closed linear span of
$\{v_A : A \subseteq \mathbb{N} \setminus \{0\}\text{ infinite}\}$ is contained in
`summabilityDomain (constructionSeq 𝕜)` and hence in `subseqSummabilityDomain (constructionSeq 𝕜) B`
for every $B \in [\mathbb{N}]^\infty$. -/
theorem closure_span_domainBasisVec_le_subseqSummabilityDomain (𝕜 : Type*) [RCLike 𝕜]
    (B : InfNatSubsets) :
    (Submodule.span 𝕜 (Set.range (domainBasisVec 𝕜))).topologicalClosure ≤
      subseqSummabilityDomain (constructionSeq 𝕜) B := by
  classical
  have hle_dom : (Submodule.span 𝕜 (Set.range (domainBasisVec 𝕜))).topologicalClosure ≤
      summabilityDomain (constructionSeq 𝕜) := by
    rw [← range_domainSpanIsometry_eq_closure_span]
    rintro _ ⟨w, rfl⟩
    rw [mem_summabilityDomain_iff]
    refine summable_of_sum_le (c := ‖w‖) (fun _ ↦ norm_nonneg _) fun F ↦ ?_
    have hcontF : Continuous (fun x : lp (fun _ : InfNatSubsets ↦ 𝕜) 1 ↦
        ∑ n ∈ F, ‖constructionSeq 𝕜 n x‖) := by
      induction F using Finset.induction_on with
      | empty => simp only [Finset.sum_empty]; exact continuous_const
      | insert a s ha ih =>
        simp only [Finset.sum_insert ha]; exact ((constructionSeq 𝕜 a).continuous.norm).add ih
    have hlim : Tendsto
        (fun s : Finset InfPosNatSubsets ↦
          ∑ n ∈ F, ‖constructionSeq 𝕜 n (domainSpanIsometry 𝕜
            (∑ A ∈ s, w A • lp.single 1 A (1 : 𝕜)))‖)
        atTop (𝓝 (∑ n ∈ F, ‖constructionSeq 𝕜 n (domainSpanIsometry 𝕜 w)‖)) :=
      (hcontF.tendsto (domainSpanIsometry 𝕜 w)).comp
        ((domainSpanIsometry 𝕜).continuous.tendsto w |>.comp (tendsto_sum_single_lp_one w))
    refine le_of_tendsto' hlim fun s ↦ ?_
    calc
      ∑ n ∈ F, ‖constructionSeq 𝕜 n (domainSpanIsometry 𝕜
          (∑ A ∈ s, w A • lp.single 1 A (1 : 𝕜)))‖
          ≤ ∑ n ∈ F, ∑ A ∈ s, ‖w A‖ * ‖constructionSeq 𝕜 n (domainBasisVec 𝕜 A)‖ := by
        refine Finset.sum_le_sum fun n _ ↦ ?_
        rw [map_sum, map_sum]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun A _ ↦ ?_)
        rw [LinearIsometry.map_smul, domainSpanIsometry_single, map_smul, smul_eq_mul, norm_mul]
      _ = ∑ A ∈ s, ‖w A‖ * ∑ n ∈ F, ‖constructionSeq 𝕜 n (domainBasisVec 𝕜 A)‖ := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun A _ ↦ (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ A ∈ s, ‖w A‖ * 1 := by
        refine Finset.sum_le_sum fun A _ ↦ ?_
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        have hsumA := hasSum_norm_constructionSeq_domainBasisVec 𝕜 A
        calc
          ∑ n ∈ F, ‖constructionSeq 𝕜 n (domainBasisVec 𝕜 A)‖
              ≤ ∑' n : ℕ, ‖constructionSeq 𝕜 n (domainBasisVec 𝕜 A)‖ :=
            hsumA.summable.sum_le_tsum F (fun _ _ ↦ norm_nonneg _)
          _ = 1 := hsumA.tsum_eq
      _ ≤ ‖w‖ := by
        simp only [mul_one]
        rw [← (lp.hasSum_norm_one w).tsum_eq]
        exact (lp.hasSum_norm_one w).summable.sum_le_tsum s (fun _ _ ↦ norm_nonneg _)
  intro x hx
  have hx0 : x ∈ summabilityDomain (constructionSeq 𝕜) := hle_dom hx
  rw [mem_summabilityDomain_iff] at hx0
  rw [mem_subseqSummabilityDomain_iff]
  exact hx0.comp_injective (Nat.nth_injective B.2)

private lemma not_separableSpace_of_uncountable_separated {M : Type*} {ι : Type u} [MetricSpace M]
    (hι : Cardinal.aleph0.{u} < #ι) (v : ι → M) {r : ℝ} (hr : 0 < r)
    (hsep : ∀ i j : ι, i ≠ j → r ≤ dist (v i) (v j)) :
    ¬ TopologicalSpace.SeparableSpace M := by
  intro hsepSpace
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense M
  have hchoice : ∀ i : ι, ∃ d ∈ D, dist (v i) d < r / 2 := by
    intro i
    obtain ⟨d, hd_ball, hdD⟩ := Metric.dense_iff.mp hD_dense (v i) (r / 2) (half_pos hr)
    rw [Metric.mem_ball, dist_comm] at hd_ball
    exact ⟨d, hdD, hd_ball⟩
  choose d hd_mem hd_dist using hchoice
  have hinj : Function.Injective (fun i : ι ↦ (⟨d i, hd_mem i⟩ : D)) := by
    intro i j hij
    by_contra hne
    have hdeq : d i = d j := congrArg Subtype.val hij
    have hlt : dist (v i) (v j) < r := by
      calc
        dist (v i) (v j) ≤ dist (v i) (d i) + dist (d i) (v j) := dist_triangle _ _ _
        _ = dist (v i) (d i) + dist (v j) (d j) := by rw [hdeq, dist_comm (d j) (v j)]
        _ < r / 2 + r / 2 := add_lt_add (hd_dist i) (hd_dist j)
        _ = r := add_halves r
    exact not_lt_of_ge (hsep i j hne) hlt
  have hle : #ι ≤ Cardinal.aleph0.{u} := by
    let f : ι ↪ D := ⟨fun i ↦ ⟨d i, hd_mem i⟩, hinj⟩
    have h1 := Cardinal.lift_mk_le'.mpr ⟨f⟩
    have h2 := Cardinal.lift_le.{u}.mpr hD_count.le_aleph0
    rw [Cardinal.lift_aleph0] at h2
    have h3 : Cardinal.lift #ι ≤ Cardinal.lift Cardinal.aleph0.{u} := by
      rw [Cardinal.lift_aleph0]; exact h1.trans h2
    exact Cardinal.lift_le.mp h3
  exact not_lt_of_ge hle hι

/-- **Remark 2.2**: for every $B \in [\mathbb{N}]^\infty$, the
subsequence summability domain $D_B(y^*)$ is not separable. -/
theorem not_separableSpace_subseqSummabilityDomain (𝕜 : Type*) [RCLike 𝕜] (B : InfNatSubsets) :
    ¬ TopologicalSpace.SeparableSpace (subseqSummabilityDomain (constructionSeq 𝕜) B) := by
  have hmem : ∀ A : InfPosNatSubsets,
      domainBasisVec 𝕜 A ∈ subseqSummabilityDomain (constructionSeq 𝕜) B := fun A ↦
    closure_span_domainBasisVec_le_subseqSummabilityDomain 𝕜 B
      (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨A, rfl⟩))
  have hcard : Cardinal.aleph0 < #InfPosNatSubsets := by
    rw [mk_infPosNatSubsets]; exact Cardinal.aleph0_lt_continuum
  exact not_separableSpace_of_uncountable_separated hcard
    (fun A : InfPosNatSubsets ↦ (⟨domainBasisVec 𝕜 A, hmem A⟩ :
      subseqSummabilityDomain (constructionSeq 𝕜) B))
    (by norm_num : (0 : ℝ) < 1 / 2)
    (fun A A' hAA' ↦ dist_domainBasisVec_ge_half 𝕜 hAA')

/-- **Remark 2.2**: $e_A \in D_B(y^*)$ whenever $A \cap B$ is finite. -/
theorem single_mem_subseqSummabilityDomain_of_finite_inter (𝕜 : Type*) [RCLike 𝕜]
    {A B : InfNatSubsets} (hfin : (A.1 ∩ B.1).Finite) :
    lp.single 1 A (1 : 𝕜) ∈ subseqSummabilityDomain (constructionSeq 𝕜) B := by
  rw [mem_subseqSummabilityDomain_iff]
  have hsupp : {j : ℕ | ‖constructionSeq 𝕜 (Nat.nth (· ∈ B.1) j) (lp.single 1 A (1 : 𝕜))‖ ≠ 0} ⊆
      (Nat.nth (· ∈ B.1)) ⁻¹' (A.1 ∩ B.1) := by
    intro j hj
    simp only [Set.mem_ofPred_eq, constructionSeq_apply_single, RCLike.norm_ofReal, ne_eq,
      abs_eq_zero] at hj
    have hmemA : Nat.nth (· ∈ B.1) j ∈ A.1 := by
      by_contra hnot; exact hj (coeffReal_of_notMem hnot)
    exact ⟨hmemA, Nat.nth_mem_of_infinite B.2 j⟩
  exact summable_of_ne_finset_zero (s := (hfin.preimage (Nat.nth_injective B.2).injOn).toFinset)
    fun j hj ↦ by
      by_contra hne; apply hj; rw [Set.Finite.mem_toFinset]; exact hsupp hne

private noncomputable def coordEvalDual (𝕜 : Type*) [RCLike 𝕜] (Γ : Type u) (g : Γ) :
    StrongDual 𝕜 (lp (fun _ : Γ ↦ 𝕜) 1) :=
  lp.evalCLM 𝕜 (fun _ : Γ ↦ 𝕜) 1 g

private lemma norm_coordEvalDual (𝕜 : Type*) [RCLike 𝕜] (Γ : Type u) (g : Γ) :
    ‖coordEvalDual 𝕜 Γ g‖ = 1 := by
  classical
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    rw [one_mul]; exact lp.norm_apply_le_norm (by norm_num : (1 : ℝ≥0∞) ≠ 0) x g
  · have hle := ContinuousLinearMap.le_opNorm (coordEvalDual 𝕜 Γ g)
      (lp.single 1 g (1 : 𝕜) : lp (fun _ : Γ ↦ 𝕜) 1)
    have heval : coordEvalDual 𝕜 Γ g (lp.single 1 g (1 : 𝕜) : lp (fun _ : Γ ↦ 𝕜) 1) = 1 := by
      change (lp.single 1 g (1 : 𝕜) : lp (fun _ : Γ ↦ 𝕜) 1) g = 1
      exact lp.single_apply_self (E := fun _ : Γ ↦ 𝕜) 1 g (1 : 𝕜)
    have hnorm1 : ‖(lp.single 1 g (1 : 𝕜) : lp (fun _ : Γ ↦ 𝕜) 1)‖ = 1 := by
      rw [lp.norm_single (by norm_num), norm_one]
    rw [heval, hnorm1, norm_one, mul_one] at hle; exact hle

/-- **Remark 2.3**: for every infinite set $\Gamma$, the dual
$\ell_1(\Gamma)^*$ contains a strongly normal sequence (coordinate functionals along a countably
infinite subset $\Gamma_1 \subseteq \Gamma$, whose summability domain is all of
$\ell_1(\Gamma)$). -/
theorem exists_isStronglyNormalSequence_lp_one (𝕜 : Type*) [RCLike 𝕜]
    (Γ : Type u) [Infinite Γ] :
    ∃ y : ℕ → StrongDual 𝕜 (lp (fun _ : Γ ↦ 𝕜) 1), IsStronglyNormalSequence y := by
  let ι : ℕ ↪ Γ := Infinite.natEmbedding Γ
  refine ⟨fun n ↦ coordEvalDual 𝕜 Γ (ι n), fun n ↦ norm_coordEvalDual 𝕜 Γ (ι n), ?_⟩
  have htop : summabilityDomain (fun n ↦ coordEvalDual 𝕜 Γ (ι n)) = ⊤ := by
    ext x; simp only [mem_summabilityDomain_iff, Submodule.mem_top, iff_true]
    exact (lp.hasSum_norm_one x).summable.comp_injective ι.injective
  rw [htop, Submodule.top_coe]; exact dense_univ

/-- **Remark 2.3**: by the Schur property of $\ell_1(\Gamma)$ and the
Eberlein–Šmulian theorem, every weakly compact subset of $\ell_1(\Gamma)$ is norm compact. -/
theorem isCompact_of_isCompact_toWeakSpace_lp_one (𝕜 : Type*) [RCLike 𝕜]
    (Γ : Type u) {K : Set (lp (fun _ : Γ ↦ 𝕜) 1)}
    (hK : IsCompact (toWeakSpace 𝕜 (lp (fun _ : Γ ↦ 𝕜) 1) '' K)) :
    IsCompact K := by
  rw [isCompact_iff_isSeqCompact]
  have hseq : IsSeqCompact (toWeakSpace 𝕜 (lp (fun _ : Γ ↦ 𝕜) 1) '' K) :=
    TauCeti.isCompact_toWeakSpace_iff_isSeqCompact.mp hK
  intro u hu
  obtain ⟨_, ⟨x, hxK, rfl⟩, φ, hφ_mono, hφ_tendsto⟩ := hseq (fun n ↦ ⟨u n, hu n, rfl⟩)
  exact ⟨x, hxK, φ, hφ_mono,
    (PaperLib.lp.hasSchurProperty_one (𝕜 := 𝕜) (ι := Γ)).tendsto hφ_tendsto⟩

/-- For every uncountable set $\Gamma$ ($\aleph_0 < |\Gamma|$), $\ell_1(\Gamma)$ is not
separable. -/
theorem not_separableSpace_lp_one_of_uncountable (𝕜 : Type*) [RCLike 𝕜]
    (Γ : Type u) (hΓ : Cardinal.aleph0 < #Γ) :
    ¬ TopologicalSpace.SeparableSpace (lp (fun _ : Γ ↦ 𝕜) 1) := by
  classical
  refine not_separableSpace_of_uncountable_separated hΓ
    (fun i : Γ ↦ (lp.single 1 i (1 : 𝕜) : lp (fun _ : Γ ↦ 𝕜) 1)) (by norm_num : (0 : ℝ) < 1) ?_
  intro i j hij
  have hle := lp.norm_apply_le_norm (by norm_num : (1 : ℝ≥0∞) ≠ 0)
    ((lp.single 1 i (1 : 𝕜) : lp (fun _ : Γ ↦ 𝕜) 1) -
      (lp.single 1 j (1 : 𝕜) : lp (fun _ : Γ ↦ 𝕜) 1)) i
  rw [lp.coeFn_sub, Pi.sub_apply, lp.single_apply_self,
    lp.single_apply_ne (E := fun _ : Γ ↦ 𝕜) 1 j (1 : 𝕜) hij, sub_zero, norm_one] at hle
  rwa [dist_eq_norm]

/-- **Remark 2.3**: for every uncountable set $\Gamma$, $\ell_1(\Gamma)$
is not weakly compactly generated (no weakly compact subset $K \subseteq \ell_1(\Gamma)$ has
norm-dense linear span). -/
theorem not_wcg_lp_one_of_uncountable (𝕜 : Type*) [RCLike 𝕜]
    (Γ : Type u) (hΓ : Cardinal.aleph0 < #Γ) {K : Set (lp (fun _ : Γ ↦ 𝕜) 1)}
    (hK : IsCompact (toWeakSpace 𝕜 (lp (fun _ : Γ ↦ 𝕜) 1) '' K)) :
    (Submodule.span 𝕜 K).topologicalClosure ≠ ⊤ := by
  intro htop
  have hspan_sep : TopologicalSpace.IsSeparable
      ((Submodule.span 𝕜 K).topologicalClosure : Set (lp (fun _ : Γ ↦ 𝕜) 1)) := by
    rw [Submodule.topologicalClosure_coe]
    exact (isCompact_of_isCompact_toWeakSpace_lp_one 𝕜 Γ hK).isSeparable.span.closure
  rw [htop, Submodule.top_coe] at hspan_sep
  exact not_separableSpace_lp_one_of_uncountable 𝕜 Γ hΓ
    (TopologicalSpace.isSeparable_univ_iff.mp hspan_sep)

end Remarks

end Papers.arxiv_2609_17432
end
