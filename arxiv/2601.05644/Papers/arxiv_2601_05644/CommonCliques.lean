module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Immanuel Bomze, Chiara Faccio, Francesco
   Rinaldi, Giovanni Spisso, "The Maximum Clique Problem under Adversarial Uncertainty: a
   min-max approach", arXiv:2601.05644, https://arxiv.org/abs/2601.05644. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_05644.Defs

import Mathlib.Basic.Real.Basic

/-!
# Common Cliques, Characteristic Vectors, Faces, and Regularized Motzkin–Straus

Combinatorial and polyhedral structures for common cliques across an uncertainty set `𝒰` of graphs,
alongside the regularized Motzkin–Straus theorem and Section 1.1 robust min-max comparison from
Immanuel Bomze, Chiara Faccio, Francesco Rinaldi, and Giovanni Spisso,
*"The Maximum Clique Problem under Adversarial Uncertainty: a min-max approach"*
(`arXiv:2601.05644`, `v1`).

## Main declarations

- Supports, characteristic vectors, and binary indicators:
  `Papers.arxiv_2601_05644.supp`, `Papers.arxiv_2601_05644.charVec`,
  `Papers.arxiv_2601_05644.indicatorVec`.
- Common cliques across `𝒰`:
  `Papers.arxiv_2601_05644.IsCommonClique`, `Papers.arxiv_2601_05644.IsMaximalCommonClique`,
  `Papers.arxiv_2601_05644.IsMaximumCommonClique`,
  `Papers.arxiv_2601_05644.commonCliqueNum`.
- Face decomposition `Δ^V_ε(S)` and common-clique union `Δ^0_ε`:
  `Papers.arxiv_2601_05644.faceSet`, `Papers.arxiv_2601_05644.deltaZero`.
- Regularized Motzkin–Straus theorem and Section 1.1 min-max comparison:
  `Papers.arxiv_2601_05644.quadForm_regAdj_le`,
  `Papers.arxiv_2601_05644.sSup_quadForm_regAdj_eq`,
  `Papers.arxiv_2601_05644.maxMin_regAdj_le_minMax`,
  `Papers.arxiv_2601_05644.exists_fin4_maxMin_gt_singleton_clique`.

## Source correspondence

Corresponds to `template.tex` Section 1 (`\eqref{msreg}` and
`\label{sec:subsec:preliminary}`, lines 271–333) and Section 2.2 (`\label{subsec:common_cliques}`,
equations `\eqref{delta0}`).

## Formalization Notes

None.
-/

public section

open Filter Set Finset
open scoped BigOperators Matrix RealInnerProductSpace Topology

namespace Papers.arxiv_2601_05644

/-! ### 1. Supports, Characteristic Vectors, and Indicators -/

section SupportsAndCharVec

variable {V : Type*} [Fintype V]

/-- Support finset `{i : V | x i ≠ 0}` of `x : EuclideanSpace ℝ V`. -/
noncomputable def supp (x : EuclideanSpace ℝ V) : Finset V := by
  classical exact Finset.univ.filter fun i ↦ x i ≠ 0

/-- Definitional unfolding of `supp`. -/
theorem supp_def (x : EuclideanSpace ℝ V) :
    supp x = by classical exact Finset.univ.filter fun i ↦ x i ≠ 0 := by
  unfold supp; rfl

/-- Membership characterization for `supp x`. -/
@[simp, grind =]
theorem mem_supp_iff {x : EuclideanSpace ℝ V} {i : V} : i ∈ supp x ↔ x i ≠ 0 := by
  classical rw [supp_def, Finset.mem_filter]; simp

/-- Sum over `supp x` equals `1` when `x ∈ Optimization.stdSimplex V`. -/
theorem sum_supp_eq_one_of_mem_stdSimplex {x : EuclideanSpace ℝ V}
    (hx : x ∈ Optimization.stdSimplex V) : ∑ i ∈ supp x, x i = 1 := by
  rw [Finset.sum_subset (Finset.subset_univ (supp x))]
  · exact (Optimization.mem_stdSimplex_iff.1 hx).2
  · intro i _ hi
    exact not_not.1 (by simpa [mem_supp_iff] using hi)

/-- Support of any simplex vector is nonempty. -/
theorem supp_nonempty_of_mem_stdSimplex {x : EuclideanSpace ℝ V}
    (hx : x ∈ Optimization.stdSimplex V) : (supp x).Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  have hsum := sum_supp_eq_one_of_mem_stdSimplex hx
  rw [h, Finset.sum_empty] at hsum
  norm_num at hsum

/-- Variance identity on `supp x` for `x ∈ Optimization.stdSimplex V`:
`∑ i ∈ supp x, (x i - 1 / |(supp x)|)^2 = ‖x‖^2 - 1 / |(supp x)|`. -/
theorem sum_sq_sub_inv_card_supp {x : EuclideanSpace ℝ V}
    (hx : x ∈ Optimization.stdSimplex V) :
    ∑ i ∈ supp x, (x i - 1 / ((supp x).card : ℝ)) ^ 2 = ‖x‖ ^ 2 - 1 / ((supp x).card : ℝ) := by
  have hne := supp_nonempty_of_mem_stdSimplex hx
  have hcard_pos : (0 : ℝ) < (supp x).card := Nat.cast_pos.2 hne.card_pos
  have hnorm : ‖x‖ ^ 2 = ∑ i ∈ supp x, x i ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    rw [← Finset.sum_subset (Finset.subset_univ (supp x)) fun i _ hi ↦ by
      have hi0 : x i = 0 := not_not.1 (by simpa [mem_supp_iff] using hi)
      simp [hi0]]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]
  rw [hnorm]
  have hexp : ∀ i, (x i - 1 / ((supp x).card : ℝ)) ^ 2 =
      x i ^ 2 - 2 * (1 / ((supp x).card : ℝ)) * x i + (1 / ((supp x).card : ℝ)) ^ 2 :=
    fun i ↦ by ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_supp_eq_one_of_mem_stdSimplex hx, Finset.sum_const, nsmul_eq_mul]
  field_simp [hcard_pos.ne']
  ring

/-- Cauchy–Schwarz lower bound `1 / |(supp x)| ≤ ‖x‖²` for `x ∈ Optimization.stdSimplex V`. -/
theorem inv_card_supp_le_norm_sq {x : EuclideanSpace ℝ V}
    (hx : x ∈ Optimization.stdSimplex V) : 1 / ((supp x).card : ℝ) ≤ ‖x‖ ^ 2 := by
  have hnn : 0 ≤ ∑ i ∈ supp x, (x i - 1 / ((supp x).card : ℝ)) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  linarith [sum_sq_sub_inv_card_supp hx]

/-- Characteristic vector `x(S) = (1 / |S|) ∑ i ∈ S, e_i` of a vertex subset `S : Finset V`. -/
noncomputable def charVec (S : Finset V) : EuclideanSpace ℝ V :=
  WithLp.toLp 2 fun i ↦ by classical exact if i ∈ S then 1 / (S.card : ℝ) else 0

end SupportsAndCharVec

section CharVecDef

variable {V : Type*}

/-- Definitional unfolding of `charVec`. -/
theorem charVec_def (S : Finset V) :
    charVec S = WithLp.toLp 2 fun i ↦ by classical exact if i ∈ S then 1 / (S.card : ℝ) else 0 := by
  unfold charVec; rfl

/-- Coordinate evaluation of `charVec S`. -/
@[simp, grind =]
theorem charVec_apply (S : Finset V) (i : V) :
    charVec S i = by classical exact if i ∈ S then 1 / (S.card : ℝ) else 0 := by
  rw [charVec_def]

end CharVecDef

section CharVecAPI

variable {V : Type*} [Fintype V]

/-- Equality case of `inv_card_supp_le_norm_sq`:
`‖x‖² = 1 / |(supp x)|` forces `x = charVec (supp x)`. -/
theorem eq_charVec_of_mem_stdSimplex_of_norm_sq_eq {x : EuclideanSpace ℝ V}
    (hx : x ∈ Optimization.stdSimplex V) (heq : ‖x‖ ^ 2 = 1 / ((supp x).card : ℝ)) :
    x = charVec (supp x) := by
  have hsum0 : ∑ i ∈ supp x, (x i - 1 / ((supp x).card : ℝ)) ^ 2 = 0 := by
    linarith [sum_sq_sub_inv_card_supp hx]
  have hterm0 : ∀ i ∈ supp x, (x i - 1 / ((supp x).card : ℝ)) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).1 hsum0
  ext i
  rw [charVec_apply]
  classical
  split_ifs with hi
  · exact sub_eq_zero.1 (sq_eq_zero_iff.1 (hterm0 i hi))
  · exact not_not.1 (by simpa [mem_supp_iff] using hi)

/-- `charVec S ∈ Optimization.stdSimplex V` for nonempty `S`. -/
theorem charVec_mem_stdSimplex {S : Finset V} (hS : S.Nonempty) :
    charVec S ∈ Optimization.stdSimplex V := by
  classical
  rw [Optimization.mem_stdSimplex_iff]
  refine ⟨fun i ↦ ?_, ?_⟩
  · rw [charVec_apply]; split_ifs <;> positivity
  · simp_rw [charVec_apply]
    rw [← Finset.sum_subset (Finset.subset_univ S) fun i _ hi ↦ ite_eq_right fun h ↦ absurd h hi]
    have hconst : ∑ i ∈ S, (if i ∈ S then 1 / (S.card : ℝ) else 0) =
        ∑ _i ∈ S, 1 / (S.card : ℝ) :=
      Finset.sum_congr rfl fun i hi ↦ ite_eq_left hi
    rw [hconst, Finset.sum_const, nsmul_eq_mul,
      mul_one_div_cancel (Nat.cast_ne_zero.2 hS.card_pos.ne')]

/-- Support of `charVec S` equals `S`. -/
@[simp]
theorem supp_charVec (S : Finset V) : supp (charVec S) = S := by
  classical
  ext i
  rw [mem_supp_iff, charVec_apply]
  split_ifs with hi
  · have hpos : (0 : ℝ) < S.card := Nat.cast_pos.2 (Finset.card_pos.2 ⟨i, hi⟩)
    simp [hi, hpos.ne']
  · simp [hi]

/-- Squared Euclidean norm `‖charVec S‖² = 1 / |S|` for nonempty `S`. -/
theorem norm_sq_charVec {S : Finset V} (hS : S.Nonempty) :
    ‖charVec S‖ ^ 2 = 1 / (S.card : ℝ) := by
  have hmem := charVec_mem_stdSimplex hS
  have hvar := sum_sq_sub_inv_card_supp hmem
  rw [supp_charVec] at hvar
  have hzero : ∑ i ∈ S, (charVec S i - 1 / (S.card : ℝ)) ^ 2 = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by simp [charVec_apply, hi]
  linarith

/-- Orthogonal projection identity: for any `x ∈ stdSimplex V` with `supp x ⊆ S`,
`⟪charVec S, x⟫ = 1 / |S|`. -/
theorem inner_charVec_eq_inv_card {S : Finset V} {x : EuclideanSpace ℝ V}
    (hx : x ∈ Optimization.stdSimplex V) (hsub : supp x ⊆ S) :
    ⟪charVec S, x⟫ = 1 / (S.card : ℝ) := by
  classical
  rw [PiLp.inner_apply]
  have hzero : ∀ i ∉ supp x, ⟪charVec S i, x i⟫ = 0 := fun i hi ↦ by
    have hi0 : x i = 0 := not_not.1 (by simpa [mem_supp_iff] using hi)
    simp [hi0]
  rw [← Finset.sum_subset (Finset.subset_univ (supp x)) fun i _ hi ↦ hzero i hi]
  have hcongr : ∑ i ∈ supp x, ⟪charVec S i, x i⟫ =
      ∑ i ∈ supp x, (1 / (S.card : ℝ)) * x i :=
    Finset.sum_congr rfl fun i hi ↦ by
      simp [charVec_apply, hsub hi, mul_comm]
  rw [hcongr, ← Finset.mul_sum, sum_supp_eq_one_of_mem_stdSimplex hx, mul_one]

/-- Binary `{0, 1}` indicator vector of `S : Finset V`, wrapping `Optimization.simplexIndicator`. -/
noncomputable def indicatorVec (S : Finset V) : EuclideanSpace ℝ V :=
  Optimization.simplexIndicator S

end CharVecAPI

section IndicatorDef

variable {V : Type*}

/-- Definitional unfolding of `indicatorVec`. -/
theorem indicatorVec_def (S : Finset V) :
    indicatorVec S = Optimization.simplexIndicator S := by
  unfold indicatorVec; rfl

/-- Coordinate evaluation of `indicatorVec S`. -/
@[simp, grind =]
theorem indicatorVec_apply (S : Finset V) (i : V) :
    indicatorVec S i = by classical exact if i ∈ S then (1 : ℝ) else 0 := by
  rw [indicatorVec_def, Optimization.simplexIndicator_apply]

end IndicatorDef

section IndicatorAPI

variable {V : Type*} [Fintype V]

/-- Support of `indicatorVec S` equals `S`. -/
@[simp]
theorem supp_indicatorVec (S : Finset V) : supp (indicatorVec S) = S := by
  classical
  ext i
  rw [mem_supp_iff, indicatorVec_apply]
  split_ifs <;> simp [*]

/-- Squared Euclidean norm `‖indicatorVec S‖² = |S|`. -/
theorem norm_sq_indicatorVec (S : Finset V) :
    ‖indicatorVec S‖ ^ 2 = (S.card : ℝ) := by
  classical
  rw [EuclideanSpace.norm_sq_eq]
  have hcongr : ∑ i : V, ‖indicatorVec S i‖ ^ 2 = ∑ i ∈ S, (1 : ℝ) := by
    rw [← Finset.sum_subset (Finset.subset_univ S) fun i _ hi ↦ by simp [indicatorVec_apply, hi]]
    exact Finset.sum_congr rfl fun i hi ↦ by simp [indicatorVec_apply, hi]
  rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- Joint characteristic-indicator pair `(charVec S, indicatorVec S)` lies in `feasibleDomain V ε`
for any nonempty `S` whenever `0 < ε` (or `ε ≤ 1 / |V|`). -/
theorem charVec_indicatorVec_mem_feasibleDomain {S : Finset V} (hS : S.Nonempty)
    {ε : ℝ} (hεle : ε ≤ 1 / (Fintype.card V : ℝ)) :
    WithLp.toLp 2 (charVec S, indicatorVec S) ∈ feasibleDomain V ε := by
  classical
  rw [mem_feasibleDomain_iff]
  have hcard_S : (0 : ℝ) < S.card := Nat.cast_pos.2 hS.card_pos
  have hS_le_V : (S.card : ℝ) ≤ Fintype.card V := by
    exact_mod_cast Finset.card_le_univ S
  have hε_S : ε ≤ 1 / (S.card : ℝ) :=
    hεle.trans (div_le_div_of_nonneg_left zero_le_one hcard_S hS_le_V)
  have h1_S : 1 / (S.card : ℝ) ≤ 1 := (div_le_one hcard_S).2 (by
    exact_mod_cast hS.card_pos)
  refine ⟨charVec_mem_stdSimplex hS, fun i ↦ ?_, fun i ↦ ?_⟩
  · change ε * indicatorVec S i ≤ charVec S i ∧ charVec S i ≤ indicatorVec S i
    rw [charVec_apply, indicatorVec_apply]
    by_cases hi : i ∈ S
    · simp only [hi, ↓reduceIte, mul_one]; exact ⟨hε_S, h1_S⟩
    · simp [hi]
  · change 0 ≤ indicatorVec S i ∧ indicatorVec S i ≤ 1
    rw [indicatorVec_apply]
    split_ifs <;> norm_num

/-- Whenever `0 < ε` and `z ∈ feasibleDomain V ε`, the supports of `z.fst` and `z.snd` agree. -/
theorem supp_fst_eq_supp_snd_of_mem_feasibleDomain {ε : ℝ} (hεpos : 0 < ε)
    {z : StateVec V} (hz : z ∈ feasibleDomain V ε) : supp z.fst = supp z.snd := by
  ext i
  rw [mem_supp_iff, mem_supp_iff]
  have hxi := (mem_feasibleDomain_iff.1 hz).2.1 i
  have hyi := (mem_feasibleDomain_iff.1 hz).2.2 i
  constructor
  · intro hx h0
    rw [h0] at hxi
    exact hx (le_antisymm hxi.2 (by linarith))
  · intro hy hx0
    rw [hx0] at hxi
    have hy_pos : 0 < z.snd i := lt_of_le_of_ne hyi.1 (Ne.symm hy)
    have hmul_pos : 0 < ε * z.snd i := mul_pos hεpos hy_pos
    linarith [hxi.1]

end IndicatorAPI

/-! ### 2. Common Cliques, Faces `Δ^V_ε(S)`, and `Δ^0_ε` -/

section CommonCliquesAndFaces

variable {V : Type*}

/-- Predicate that a vertex set `C` is a clique in every graph `G ∈ 𝒰`. -/
def IsCommonClique (𝒰 : Finset (SimpleGraph V)) (C : Set V) : Prop :=
  ∀ G ∈ 𝒰, G.IsClique C

/-- Definitional unfolding of `IsCommonClique`. -/
theorem isCommonClique_def (𝒰 : Finset (SimpleGraph V)) (C : Set V) :
    IsCommonClique 𝒰 C = ∀ G ∈ 𝒰, G.IsClique C := by
  unfold IsCommonClique; rfl

/-- Characterization of `IsCommonClique`. -/
@[simp, grind =]
theorem isCommonClique_iff {𝒰 : Finset (SimpleGraph V)} {C : Set V} :
    IsCommonClique 𝒰 C ↔ ∀ G ∈ 𝒰, G.IsClique C := by
  rw [isCommonClique_def]

/-- Empty set is always a common clique. -/
theorem isCommonClique_empty (𝒰 : Finset (SimpleGraph V)) : IsCommonClique 𝒰 ∅ :=
  fun _ _ ↦ SimpleGraph.isClique_empty

/-- Any singleton `{v}` is always a common clique. -/
theorem isCommonClique_singleton (𝒰 : Finset (SimpleGraph V)) (v : V) :
    IsCommonClique 𝒰 {v} :=
  fun _ _ ↦ SimpleGraph.isClique_singleton v

/-- Subset hereditary property for `IsCommonClique`. -/
theorem IsCommonClique.subset {𝒰 : Finset (SimpleGraph V)} {C D : Set V}
    (hC : IsCommonClique 𝒰 C) (hDC : D ⊆ C) : IsCommonClique 𝒰 D :=
  fun G hG ↦ (hC G hG).subset hDC

/-- Predicate that `C` is an inclusion-maximal common clique across `𝒰`. -/
def IsMaximalCommonClique (𝒰 : Finset (SimpleGraph V)) (C : Set V) : Prop :=
  IsCommonClique 𝒰 C ∧ ∀ D : Set V, IsCommonClique 𝒰 D → C ⊆ D → D ⊆ C

/-- Definitional unfolding of `IsMaximalCommonClique`. -/
theorem isMaximalCommonClique_def (𝒰 : Finset (SimpleGraph V)) (C : Set V) :
    IsMaximalCommonClique 𝒰 C =
      (IsCommonClique 𝒰 C ∧ ∀ D : Set V, IsCommonClique 𝒰 D → C ⊆ D → D ⊆ C) := by
  unfold IsMaximalCommonClique; rfl

/-- Characterization of `IsMaximalCommonClique`. -/
@[simp, grind =]
theorem isMaximalCommonClique_iff {𝒰 : Finset (SimpleGraph V)} {C : Set V} :
    IsMaximalCommonClique 𝒰 C ↔
      IsCommonClique 𝒰 C ∧ ∀ D : Set V, IsCommonClique 𝒰 D → C ⊆ D → D ⊆ C := by
  rw [isMaximalCommonClique_def]

/-- Finite-set characterization of `IsMaximalCommonClique`: no outside vertex `i ∉ C` extends
`C` to a common clique. -/
theorem isMaximalCommonClique_finset_iff [DecidableEq V] {𝒰 : Finset (SimpleGraph V)}
    {C : Finset V} :
    IsMaximalCommonClique 𝒰 (C : Set V) ↔
      IsCommonClique 𝒰 C ∧ ∀ i ∉ C, ¬ IsCommonClique 𝒰 (↑(insert i C) : Set V) := by
  constructor
  · rintro ⟨hC, hmax⟩
    refine ⟨hC, fun i hi hinc ↦ ?_⟩
    have hsub : (↑(insert i C) : Set V) ⊆ C := hmax _ hinc (by simp)
    exact hi (hsub (by simp))
  · rintro ⟨hC, hno⟩
    refine ⟨hC, fun D hD hCD x hxD ↦ ?_⟩
    by_contra hxC
    have hsub : (↑(insert x C) : Set V) ⊆ D := by
      intro y hy
      simp only [Finset.coe_insert, Set.mem_insert_iff, SetLike.mem_coe] at hy
      rcases hy with rfl | hyC
      · exact hxD
      · exact hCD hyC
    exact hno x hxC (hD.subset hsub)

/-- Every common clique on a finite vertex type extends to a maximal common clique. -/
theorem exists_isMaximalCommonClique_of_isCommonClique [Finite V] {𝒰 : Finset (SimpleGraph V)}
    {C : Finset V} (hC : IsCommonClique 𝒰 C) :
    ∃ C' : Finset V, C ⊆ C' ∧ IsMaximalCommonClique 𝒰 (C' : Set V) := by
  cases nonempty_fintype V
  classical
  let S : Finset (Finset V) := Finset.univ.filter fun D : Finset V ↦ C ⊆ D ∧ IsCommonClique 𝒰 D
  have hS_ne : S.Nonempty :=
    ⟨C, Finset.mem_filter.2 ⟨Finset.mem_univ C, Finset.Subset.rfl, hC⟩⟩
  obtain ⟨C', hC'_mem, hC'_max⟩ := S.exists_max_image Finset.card hS_ne
  rw [Finset.mem_filter] at hC'_mem
  refine ⟨C', hC'_mem.2.1, (isMaximalCommonClique_finset_iff).2 ⟨hC'_mem.2.2, fun i hi hinc ↦ ?_⟩⟩
  have hmem : insert i C' ∈ S := Finset.mem_filter.2
    ⟨Finset.mem_univ _, hC'_mem.2.1.trans (Finset.subset_insert i C'), hinc⟩
  have hle := hC'_max (insert i C') hmem
  rw [Finset.card_insert_of_notMem hi] at hle
  omega

/-- Predicate that `C : Finset V` is a maximum common clique across `𝒰` (largest cardinality). -/
structure IsMaximumCommonClique (𝒰 : Finset (SimpleGraph V)) (C : Finset V) : Prop where
  isCommonClique : IsCommonClique 𝒰 C
  maximum : ∀ D : Finset V, IsCommonClique 𝒰 D → D.card ≤ C.card

/-- Equivalence characterization for `IsMaximumCommonClique`. -/
theorem isMaximumCommonClique_iff {𝒰 : Finset (SimpleGraph V)} {C : Finset V} :
    IsMaximumCommonClique 𝒰 C ↔
      IsCommonClique 𝒰 C ∧ ∀ D : Finset V, IsCommonClique 𝒰 D → D.card ≤ C.card :=
  ⟨fun h ↦ ⟨h.1, h.2⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- Every maximum common clique is maximal under inclusion. -/
theorem IsMaximumCommonClique.isMaximalCommonClique {𝒰 : Finset (SimpleGraph V)} {C : Finset V}
    (hC : IsMaximumCommonClique 𝒰 C) : IsMaximalCommonClique 𝒰 (C : Set V) := by
  classical
  rw [isMaximalCommonClique_finset_iff]
  refine ⟨hC.isCommonClique, fun i hi hinc ↦ ?_⟩
  have hle := hC.maximum (insert i C) hinc
  rw [Finset.card_insert_of_notMem hi] at hle
  omega

/-- Every maximum common clique is nonempty when `V` is nonempty. -/
theorem IsMaximumCommonClique.nonempty [Nonempty V] {𝒰 : Finset (SimpleGraph V)} {C : Finset V}
    (hC : IsMaximumCommonClique 𝒰 C) : C.Nonempty := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have h1 := hC.maximum {v₀} (by simp)
  exact Finset.card_pos.1 (by simpa using h1)

/-- Common clique number `ω(𝒰)` = maximum cardinality of a common clique across `𝒰`. -/
noncomputable def commonCliqueNum [Fintype V] (𝒰 : Finset (SimpleGraph V)) : ℕ := by
  classical exact (Finset.univ.filter fun C : Finset V ↦ IsCommonClique 𝒰 C).sup Finset.card

/-- Definitional unfolding of `commonCliqueNum`. -/
theorem commonCliqueNum_def [Fintype V] (𝒰 : Finset (SimpleGraph V)) :
    commonCliqueNum 𝒰 = by
      classical
      exact (Finset.univ.filter fun C : Finset V ↦ IsCommonClique 𝒰 C).sup Finset.card := by
  unfold commonCliqueNum; rfl

/-- Existence of a maximum common clique and characterization of `commonCliqueNum`. -/
theorem exists_isMaximumCommonClique [Finite V] (𝒰 : Finset (SimpleGraph V)) :
    ∃ C : Finset V, IsMaximumCommonClique 𝒰 C := by
  cases nonempty_fintype V
  classical
  let S : Finset (Finset V) := Finset.univ.filter fun C : Finset V ↦ IsCommonClique 𝒰 C
  have hS : S.Nonempty := ⟨∅, Finset.mem_filter.2 ⟨Finset.mem_univ ∅, by simp⟩⟩
  obtain ⟨C, hCm, hCmax⟩ := S.exists_max_image Finset.card hS
  rw [Finset.mem_filter] at hCm
  exact ⟨C, ⟨hCm.2, fun D hD ↦ hCmax D (Finset.mem_filter.2 ⟨Finset.mem_univ D, hD⟩)⟩⟩

/-- Cardinality of any maximum common clique equals `commonCliqueNum 𝒰`. -/
theorem IsMaximumCommonClique.card_eq_commonCliqueNum [Fintype V] {𝒰 : Finset (SimpleGraph V)}
    {C : Finset V} (hC : IsMaximumCommonClique 𝒰 C) : C.card = commonCliqueNum 𝒰 := by
  classical
  rw [commonCliqueNum_def]
  refine le_antisymm ?_ ?_
  · exact Finset.le_sup (Finset.mem_filter.2 ⟨Finset.mem_univ C, hC.isCommonClique⟩)
  · refine Finset.sup_le fun D hD ↦ hC.maximum D (Finset.mem_filter.1 hD).2

/-- Upper bound `D.card ≤ commonCliqueNum 𝒰` for any common clique `D`. -/
theorem IsCommonClique.card_le_commonCliqueNum [Fintype V] {𝒰 : Finset (SimpleGraph V)}
    {D : Finset V} (hD : IsCommonClique 𝒰 D) : D.card ≤ commonCliqueNum 𝒰 := by
  obtain ⟨C, hC⟩ := exists_isMaximumCommonClique 𝒰
  rw [← hC.card_eq_commonCliqueNum]
  exact hC.maximum D hD

/-- When `[Nonempty V]`, `commonCliqueNum 𝒰 ≥ 1`. -/
theorem commonCliqueNum_pos [Fintype V] [Nonempty V] (𝒰 : Finset (SimpleGraph V)) :
    0 < commonCliqueNum 𝒰 := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have h1 := (show IsCommonClique 𝒰 ({v₀} : Finset V) by simp).card_le_commonCliqueNum
  rw [Finset.card_singleton] at h1
  omega

/-- Upper bound `commonCliqueNum 𝒰 ≤ Fintype.card V`. -/
theorem commonCliqueNum_le_card [Fintype V] (𝒰 : Finset (SimpleGraph V)) :
    commonCliqueNum 𝒰 ≤ Fintype.card V := by
  obtain ⟨C, hC⟩ := exists_isMaximumCommonClique 𝒰
  rw [← hC.card_eq_commonCliqueNum]
  exact Finset.card_le_univ C

section Faces

/-- Restricted face `Δ^V_ε(S) = { (x, y) ∈ Δ^V_ε | supp(x) = supp(y) ⊆ S }`. -/
def faceSet (V : Type*) [Fintype V] (ε : ℝ) (S : Finset V) : Set (StateVec V) :=
  {z ∈ feasibleDomain V ε | supp z.fst = supp z.snd ∧ supp z.snd ⊆ S}

/-- Definitional unfolding of `faceSet`. -/
theorem faceSet_def [Fintype V] (ε : ℝ) (S : Finset V) :
    faceSet V ε S = {z ∈ feasibleDomain V ε | supp z.fst = supp z.snd ∧ supp z.snd ⊆ S} := by
  unfold faceSet; rfl

/-- Membership characterization for `faceSet V ε S`. -/
@[simp, grind =]
theorem mem_faceSet_iff [Fintype V] {ε : ℝ} {S : Finset V} {z : StateVec V} :
    z ∈ faceSet V ε S ↔
      z ∈ feasibleDomain V ε ∧ supp z.fst = supp z.snd ∧ supp z.snd ⊆ S := by
  rw [faceSet_def, Set.mem_ofPred_eq]

/-- `faceSet V ε S` is closed whenever `0 < ε`. -/
theorem isClosed_faceSet [Fintype V] {ε : ℝ} (hεpos : 0 < ε) (S : Finset V) :
    IsClosed (faceSet V ε S) := by
  classical
  have heq : faceSet V ε S =
      feasibleDomain V ε ∩ ⋂ i ∈ (Finset.univ \ S), {z : StateVec V | z.snd i = 0} := by
    ext z
    simp only [mem_faceSet_iff, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq,
      Finset.mem_sdiff, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hz, _, hsub⟩
      refine ⟨hz, fun i hi ↦ ?_⟩
      by_contra hne
      exact hi (hsub (mem_supp_iff.2 hne))
    · rintro ⟨hz, hzero⟩
      refine ⟨hz, supp_fst_eq_supp_snd_of_mem_feasibleDomain hεpos hz, fun i hi ↦ ?_⟩
      by_contra hiS
      exact (mem_supp_iff.1 hi) (hzero i hiS)
  rw [heq]
  have hsc (i : V) : Continuous (fun z : StateVec V ↦ z.snd i) :=
    (PiLp.continuous_apply 2 _ i).comp (WithLp.continuous_snd 2 _ _)
  exact (isClosed_feasibleDomain ε).inter
    (isClosed_biInter fun i _ ↦ isClosed_eq (hsc i) continuous_const)

/-- Common-clique union `Δ^0_ε = ⋃_{C ∈ 𝒞_𝒰} Δ^V_ε(C)`. -/
def deltaZero (V : Type*) [Fintype V] (𝒰 : Finset (SimpleGraph V)) (ε : ℝ) : Set (StateVec V) :=
  ⋃ (C : Finset V) (_hC : IsCommonClique 𝒰 C), faceSet V ε C

section FacesAPI

variable [Fintype V]

/-- Definitional unfolding of `deltaZero`. -/
theorem deltaZero_def (𝒰 : Finset (SimpleGraph V)) (ε : ℝ) :
    deltaZero V 𝒰 ε = ⋃ (C : Finset V) (_hC : IsCommonClique 𝒰 C), faceSet V ε C := by
  unfold deltaZero; rfl

/-- Membership characterization for `deltaZero V 𝒰 ε`. -/
@[simp, grind =]
theorem mem_deltaZero_iff {𝒰 : Finset (SimpleGraph V)} {ε : ℝ} {z : StateVec V} :
    z ∈ deltaZero V 𝒰 ε ↔
      z ∈ feasibleDomain V ε ∧ supp z.fst = supp z.snd ∧ IsCommonClique 𝒰 (supp z.snd) := by
  rw [deltaZero_def]
  simp only [Set.mem_iUnion, mem_faceSet_iff]
  constructor
  · rintro ⟨C, hC, hz, hsupp, hsub⟩
    exact ⟨hz, hsupp, hC.subset hsub⟩
  · rintro ⟨hz, hsupp, hC⟩
    exact ⟨supp z.snd, hC, hz, hsupp, Finset.Subset.rfl⟩

/-- `deltaZero V 𝒰 ε` is a subset of `feasibleDomain V ε`. -/
theorem deltaZero_subset_feasibleDomain (𝒰 : Finset (SimpleGraph V)) (ε : ℝ) :
    deltaZero V 𝒰 ε ⊆ feasibleDomain V ε := fun _ hz ↦ (mem_deltaZero_iff.1 hz).1

/-- `deltaZero V 𝒰 ε` is nonempty when `[Nonempty V]` and `ε ≤ 1 / |V|`. -/
theorem deltaZero_nonempty [Nonempty V] (𝒰 : Finset (SimpleGraph V)) {ε : ℝ}
    (hεle : ε ≤ 1 / (Fintype.card V : ℝ)) : (deltaZero V 𝒰 ε).Nonempty := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  refine ⟨WithLp.toLp 2 (charVec {v₀}, indicatorVec {v₀}), ?_⟩
  rw [mem_deltaZero_iff]
  refine ⟨charVec_indicatorVec_mem_feasibleDomain (Finset.singleton_nonempty v₀) hεle, ?_, ?_⟩
  · simp [supp_charVec, supp_indicatorVec]
  · simp [supp_indicatorVec]

end FacesAPI

end Faces

end CommonCliquesAndFaces

/-! ### 3. Bomze Regularized Motzkin–Straus Theorem & Section 1.1 Min-Max Inequality -/

section RegularizedMotzkinStraus

variable {V : Type*} [Fintype V]

/-- Perturbation formula for `quadForm (regAdj G)` along `x + t • d` with symmetric `regAdj G`. -/
private lemma quadForm_regAdj_add_smul (G : SimpleGraph V) (x d : EuclideanSpace ℝ V) (t : ℝ) :
    quadForm (regAdj G) (x + t • d) =
      quadForm (regAdj G) x + (2 * dotProduct (regAdj G *ᵥ WithLp.ofLp x) (WithLp.ofLp d)) * t +
        quadForm (regAdj G) d * t ^ 2 := by
  simp only [quadForm_eq_sum, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, dotProduct,
    Matrix.mulVec, Finset.mul_sum]
  have hcomm : ∑ i : V, ∑ j : V, regAdj G i j * x i * d j =
      ∑ i : V, ∑ j : V, regAdj G i j * d i * x j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hij : regAdj G j i = regAdj G i j := by
      simpa [Matrix.transpose_apply] using congr_fun (congr_fun (isSymm_regAdj G) i) j
    rw [hij]; ring
  have hexp : ∀ i j : V, regAdj G i j * (x i + t * d i) * (x j + t * d j) =
      regAdj G i j * x i * x j +
        (regAdj G i j * x i * d j + regAdj G i j * d i * x j) * t +
        (regAdj G i j * d i * d j) * t ^ 2 := fun i j ↦ by ring
  simp_rw [hexp, Finset.sum_add_distrib, ← Finset.sum_mul]
  have hdot : ∑ i : V, 2 * ((∑ j : V, regAdj G i j * x j) * d i) =
      ∑ i : V, ∑ j : V, (regAdj G i j * x i * d j + regAdj G i j * d i * x j) := by
    simp_rw [Finset.sum_add_distrib]
    rw [← Finset.mul_sum, ← hcomm]
    have hre : ∑ i : V, (∑ j : V, regAdj G i j * x j) * d i =
        ∑ i : V, ∑ j : V, regAdj G i j * x i * d j := by
      have h1 : ∑ i : V, (∑ j : V, regAdj G i j * x j) * d i =
          ∑ i : V, ∑ j : V, regAdj G i j * x j * d i :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_mul _ _ _
      rw [h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hij : regAdj G j i = regAdj G i j := by
        simpa [Matrix.transpose_apply] using congr_fun (congr_fun (isSymm_regAdj G) i) j
      rw [hij]
    rw [hre]; ring
  rw [← hdot]

/-- Bomze regularized Motzkin–Straus upper bound (`\eqref{msreg}`):
for every `x ∈ Optimization.stdSimplex V`, `xᵀ (1/2 I + A_G) x ≤ 1 - 1 / (2 * G.cliqueNum)`. -/
theorem quadForm_regAdj_le [Nonempty V] (G : SimpleGraph V) {x : EuclideanSpace ℝ V}
    (hx : x ∈ Optimization.stdSimplex V) :
    quadForm (regAdj G) x ≤ 1 - 1 / (2 * (G.cliqueNum : ℝ)) := by
  classical
  obtain ⟨xStar, hxStar, hmax⟩ := Optimization.isCompact_stdSimplex.exists_isMaxOn
    Optimization.stdSimplex_nonempty (continuous_quadForm (regAdj G)).continuousOn
  have hcl : G.IsClique (supp xStar : Set V) := by
    intro u hu v hv huv
    rw [SetLike.mem_coe, mem_supp_iff] at hu hv
    by_contra hnadj
    have hnadj' : ¬ G.Adj v u := fun hadj ↦ hnadj hadj.symm
    let d : EuclideanSpace ℝ V :=
      WithLp.toLp 2 fun i ↦ (if i = u then (1 : ℝ) else 0) - if i = v then (1 : ℝ) else 0
    have hqd : quadForm (regAdj G) d = 1 := by
      rw [quadForm_eq_sum]
      have hterm (i j : V) : regAdj G i j * d i * d j =
          (if i = u ∧ j = u then (1 / 2 : ℝ) else 0) +
            (if i = v ∧ j = v then (1 / 2 : ℝ) else 0) := by
        have hdi : d i = (if i = u then (1 : ℝ) else 0) - if i = v then (1 : ℝ) else 0 := rfl
        have hdj : d j = (if j = u then (1 : ℝ) else 0) - if j = v then (1 : ℝ) else 0 := rfl
        rw [hdi, hdj, regAdj_apply]
        by_cases hiu : i = u <;> by_cases hiv : i = v <;>
          by_cases hju : j = u <;> by_cases hjv : j = v <;>
          simp_all [huv.symm]
      simp_rw [hterm, Finset.sum_add_distrib]
      have hu1 : ∑ i : V, ∑ j : V, (if i = u ∧ j = u then (1 / 2 : ℝ) else 0) = 1 / 2 := by
        simp [ite_and]
      have hv1 : ∑ i : V, ∑ j : V, (if i = v ∧ j = v then (1 / 2 : ℝ) else 0) = 1 / 2 := by
        simp [ite_and]
      rw [hu1, hv1]; norm_num
    let c : ℝ := 2 * dotProduct (regAdj G *ᵥ WithLp.ofLp xStar) (WithLp.ofLp d)
    have hxStar_nn : ∀ i, 0 ≤ xStar i := (Optimization.mem_stdSimplex_iff.1 hxStar).1
    have hu_pos : 0 < xStar u := lt_of_le_of_ne (hxStar_nn u) (Ne.symm hu)
    have hv_pos : 0 < xStar v := lt_of_le_of_ne (hxStar_nn v) (Ne.symm hv)
    have hmem_seg : ∀ t : ℝ, -xStar u ≤ t → t ≤ xStar v →
        xStar + t • d ∈ Optimization.stdSimplex V := fun t hlo hhi ↦ by
      rw [Optimization.mem_stdSimplex_iff]
      refine ⟨fun i ↦ ?_, ?_⟩
      · rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        change 0 ≤ xStar i + t * ((if i = u then 1 else 0) - if i = v then 1 else 0)
        by_cases hiu : i = u
        · subst hiu; simp [huv]; linarith
        · by_cases hiv : i = v
          · subst hiv; simp [hiu]; linarith
          · simp [hiu, hiv, hxStar_nn i]
      · simp_rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        have hsum_d : ∑ i : V, ((if i = u then (1 : ℝ) else 0) - if i = v then (1 : ℝ) else 0) =
            0 := by simp [Finset.sum_sub_distrib]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum_d, mul_zero, add_zero,
          (Optimization.mem_stdSimplex_iff.1 hxStar).2]
    rcases le_total 0 c with hc | hc
    · have hmem := hmem_seg (xStar v) (by linarith) le_rfl
      have hle := hmax hmem
      simp only [Set.mem_ofPred_eq] at hle
      have hval := quadForm_regAdj_add_smul G xStar d (xStar v)
      rw [hqd, one_mul] at hval
      have hct : 0 ≤ c * xStar v := mul_nonneg hc hv_pos.le
      dsimp only [c] at hct
      have hsq : 0 < xStar v ^ 2 := sq_pos_of_pos hv_pos
      linarith
    · have hmem := hmem_seg (-xStar u) le_rfl (by linarith)
      have hle := hmax hmem
      simp only [Set.mem_ofPred_eq] at hle
      have hval := quadForm_regAdj_add_smul G xStar d (-xStar u)
      rw [hqd, one_mul] at hval
      have hct : 0 ≤ c * (-xStar u) := mul_nonneg_of_nonpos_of_nonpos hc (by linarith)
      dsimp only [c] at hct
      have hsq : 0 < (-xStar u) ^ 2 := sq_pos_of_neg (neg_lt_zero.2 hu_pos)
      linarith
  have hle_max : quadForm (regAdj G) x ≤ quadForm (regAdj G) xStar := hmax hx
  have hsupp_eq : {i | xStar i ≠ 0} = (supp xStar : Set V) := by
    ext i; rw [Set.mem_ofPred_eq, Finset.mem_coe, mem_supp_iff]
  have hzero : quadForm (denseRegAdj V - regAdj G) xStar = 0 := by
    rw [quadForm_denseRegAdj_sub_regAdj_eq_zero_iff G
      (Optimization.mem_stdSimplex_iff.1 hxStar).1, hsupp_eq]
    exact hcl
  have hval_star : quadForm (regAdj G) xStar = 1 - (1 / 2 : ℝ) * ‖xStar‖ ^ 2 := by
    have hsub := quadForm_sub (denseRegAdj V) (regAdj G) xStar
    rw [hzero, quadForm_denseRegAdj_of_mem_stdSimplex hxStar] at hsub
    linarith
  have hcard_le : ((supp xStar).card : ℝ) ≤ G.cliqueNum := by
    exact_mod_cast hcl.card_le_cliqueNum
  have hcard_pos : (0 : ℝ) < (supp xStar).card :=
    Nat.cast_pos.2 (supp_nonempty_of_mem_stdSimplex hxStar).card_pos
  have hinv_le : 1 / (2 * (G.cliqueNum : ℝ)) ≤ 1 / (2 * ((supp xStar).card : ℝ)) :=
    div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
  have hnorm_ge : 1 / (2 * ((supp xStar).card : ℝ)) ≤ (1 / 2 : ℝ) * ‖xStar‖ ^ 2 := by
    have h1 := inv_card_supp_le_norm_sq hxStar
    linarith [show 1 / (2 * ((supp xStar).card : ℝ)) = (1 / 2 : ℝ) * (1 / ((supp xStar).card : ℝ))
      by ring]
  linarith

/-- Attainment of `1 - 1 / (2 * G.cliqueNum)` at `charVec C` of a maximum clique `C` of `G`. -/
theorem exists_mem_stdSimplex_quadForm_regAdj_eq [Nonempty V] (G : SimpleGraph V) :
    ∃ x ∈ Optimization.stdSimplex V,
      quadForm (regAdj G) x = 1 - 1 / (2 * (G.cliqueNum : ℝ)) := by
  obtain ⟨C, hC⟩ := SimpleGraph.maximumClique_exists (G := G)
  have hC_card : C.card = G.cliqueNum := G.maximumClique_card_eq_cliqueNum C hC
  have hC_ne : C.Nonempty := Finset.card_pos.1 (by
    rw [hC_card]; exact Nat.pos_of_ne_zero (G.cliqueNum_ne_zero_of_finite))
  refine ⟨charVec C, charVec_mem_stdSimplex hC_ne, ?_⟩
  have hsupp_eq : {i | charVec C i ≠ 0} = (supp (charVec C) : Set V) := by
    ext i; rw [Set.mem_ofPred_eq, Finset.mem_coe, mem_supp_iff]
  have hzero : quadForm (denseRegAdj V - regAdj G) (charVec C) = 0 := by
    rw [quadForm_denseRegAdj_sub_regAdj_eq_zero_iff G
      (Optimization.mem_stdSimplex_iff.1 (charVec_mem_stdSimplex hC_ne)).1, hsupp_eq, supp_charVec]
    exact hC.isClique
  have hsub := quadForm_sub (denseRegAdj V) (regAdj G) (charVec C)
  rw [hzero, quadForm_denseRegAdj_of_mem_stdSimplex (charVec_mem_stdSimplex hC_ne),
    norm_sq_charVec hC_ne, hC_card] at hsub
  have hhalf : (1 / 2 : ℝ) * (1 / (G.cliqueNum : ℝ)) = 1 / (2 * (G.cliqueNum : ℝ)) := by ring
  linarith

/-- Bomze regularized Motzkin–Straus theorem (`\eqref{msreg}`):
`sSup ((quadForm (regAdj G)) '' Optimization.stdSimplex V) = 1 - 1 / (2 * G.cliqueNum)`. -/
theorem sSup_quadForm_regAdj_eq [Nonempty V] (G : SimpleGraph V) :
    sSup ((quadForm (regAdj G)) '' Optimization.stdSimplex V) =
      1 - 1 / (2 * (G.cliqueNum : ℝ)) := by
  obtain ⟨x, hx, hEq⟩ := exists_mem_stdSimplex_quadForm_regAdj_eq G
  refine IsGreatest.csSup_eq ⟨⟨x, hx, hEq⟩, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact quadForm_regAdj_le G hy

/-- Weak min-max inequality for the unpenalized formulation in Section 1.1 (`\eqref{grob}`):
`max_{x ∈ Δ^V} min_{U ∈ 𝒰} xᵀ U x ≤ min_{U ∈ 𝒰} max_{x ∈ Δ^V} xᵀ U x`. -/
theorem maxMin_regAdj_le_minMax [Nonempty V] (𝒰 : Finset (SimpleGraph V)) (h𝒰 : 𝒰.Nonempty) :
    sSup ((fun x : EuclideanSpace ℝ V ↦ 𝒰.inf' h𝒰 fun G ↦ quadForm (regAdj G) x) ''
        Optimization.stdSimplex V) ≤
      𝒰.inf' h𝒰 fun G ↦ sSup ((quadForm (regAdj G)) '' Optimization.stdSimplex V) := by
  refine csSup_le (Optimization.stdSimplex_nonempty.image _) ?_
  rintro _ ⟨x, hx, rfl⟩
  refine Finset.le_inf' h𝒰 _ fun G hG ↦ ?_
  have h1 : 𝒰.inf' h𝒰 (fun H ↦ quadForm (regAdj H) x) ≤ quadForm (regAdj G) x :=
    Finset.inf'_le (fun H ↦ quadForm (regAdj H) x) hG
  have h2 : quadForm (regAdj G) x ≤ 1 - 1 / (2 * (G.cliqueNum : ℝ)) :=
    quadForm_regAdj_le G hx
  rw [sSup_quadForm_regAdj_eq G]
  exact h1.trans h2

/-- Section 1.1 counterexample showing that unpenalized `max_{x ∈ Δ} min_{G ∈ 𝒰} xᵀ U_G x`
may attain values strictly greater than `1 / 2` even when every common clique has size `1`:
taking three `4`-cycle subgraphs of `K_4` (each omitting one perfect matching), `commonCliqueNum`
is `1` whereas `(1/4, 1/4, 1/4, 1/4)` yields objective value `5 / 8 > 1 / 2`. -/
theorem exists_fin4_maxMin_gt_singleton_clique :
    ∃ (𝒰 : Finset (SimpleGraph (Fin 4))) (h𝒰 : 𝒰.Nonempty) (x : EuclideanSpace ℝ (Fin 4)),
      commonCliqueNum 𝒰 = 1 ∧ x ∈ Optimization.stdSimplex (Fin 4) ∧
        1 / 2 < 𝒰.inf' h𝒰 fun G ↦ quadForm (regAdj G) x := by
  classical
  let g1 : SimpleGraph (Fin 4) := SimpleGraph.fromRel fun i j ↦
    i ≠ j ∧ ¬ ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2))
  let g2 : SimpleGraph (Fin 4) := SimpleGraph.fromRel fun i j ↦
    i ≠ j ∧ ¬ ((i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨ (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1))
  let g3 : SimpleGraph (Fin 4) := SimpleGraph.fromRel fun i j ↦
    i ≠ j ∧ ¬ ((i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1))
  let 𝒰 : Finset (SimpleGraph (Fin 4)) := {g1, g2, g3}
  have h𝒰 : 𝒰.Nonempty := by simp [𝒰]
  let x : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 fun _ : Fin 4 ↦ (1 / 4 : ℝ)
  refine ⟨𝒰, h𝒰, x, ?_, ?_, ?_⟩
  · refine le_antisymm ?_ (commonCliqueNum_pos 𝒰)
    rw [commonCliqueNum_def]
    refine Finset.sup_le fun C hC ↦ ?_
    rw [Finset.mem_filter] at hC
    by_contra hlt
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (by omega : 1 < C.card)
    have h1 := hC.2 g1 (by simp [𝒰]) ha hb hab
    have h2' := hC.2 g2 (by simp [𝒰]) ha hb hab
    have h3 := hC.2 g3 (by simp [𝒰]) ha hb hab
    fin_cases a <;> fin_cases b <;> simp_all [g1, g2, g3, SimpleGraph.fromRel]
  · rw [Optimization.mem_stdSimplex_iff]
    refine ⟨fun _ ↦ by norm_num, ?_⟩
    simp [x]
  · rw [Finset.lt_inf'_iff]
    intro G hG
    simp only [𝒰, Finset.mem_insert, Finset.mem_singleton] at hG
    rcases hG with rfl | rfl | rfl <;>
    · rw [quadForm_eq_sum]
      simp [regAdj_apply, x, g1, g2, g3, SimpleGraph.fromRel, Fin.sum_univ_four]
      norm_num

end RegularizedMotzkinStraus

end Papers.arxiv_2601_05644
