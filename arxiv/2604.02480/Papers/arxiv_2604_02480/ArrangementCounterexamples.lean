module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pragnya Das, "Piecewise Linear Functions and
   Neural Network Expressivity via Discriminantal Arrangements", arXiv:2604.02480,
   https://arxiv.org/abs/2604.02480. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2604_02480.ArrangementRealization

import PaperLib.Topology.PL.Lattice

/-!
# Concrete Realizations and Counterexamples for Arrangement-Compatible CPWL Spaces

Formalization of concrete realizations and sharpness counterexamples for Sections 3.2 and 3.3
(`lines 271–332`, `354–384`) of Pragnya Das, *Piecewise Linear Functions and Neural Network
Expressivity via Discriminantal Arrangements* (`arXiv:2604.02480`), establishing:

1. On `coordPlusSumArr` (`IsDiscriminantalArrangement 3 2 coordPlusSumArr`), every compatible CPWL
   function induces a set function in `unifCircuitSpace 3 2`, while `zetaIndicator {0, 1}` is not
   realized by any `coordPlusSumArr`-compatible CPWL function.
2. On `braidThreeArr` (`IsDiscriminantalArrangement 3 2 braidThreeArr`), `maxCoordThree` and
   `minCoordThree` are compatible CPWL functions whose induced set functions lie outside
   `unifCircuitSpace 3 2`, and `setFunOf` maps `arrangementCPWLSubmodule braidThreeArr`
   surjectively onto `Finset (Fin 3) → ℝ`, giving `8 ≤ dim(V_{braidThreeArr})`.
3. On the single-hyperplane central arrangement `3 x₀ - 2 x₁ - 2 x₂ = 0` in `ℝ³`, every
   full-dimensional chamber closure has `coneIndicatorSet` affinely spanning `ℝ³`, yet local
   affine interpolants for `F(S) = 1_{S ∈ {{0}, {0, 1}}} ∈ unifCircuitSpace 3 2` disagree on the
   separating hyperplane overlap.

## Main declarations

- **Concrete realizations and counterexamples (`coordPlusSumArr`, `braidThreeArr`)**:
  - `Papers.arxiv_2604_02480.setFunOf_mem_unifCircuitSpace_of_coordPlusSumArr`,
    `Papers.arxiv_2604_02480.not_exists_realization_zetaIndicator_pair_coordPlusSumArr`,
    `Papers.arxiv_2604_02480.maxCoordThree`,
    `Papers.arxiv_2604_02480.maxCoordThree_apply`,
    `Papers.arxiv_2604_02480.minCoordThree`,
    `Papers.arxiv_2604_02480.minCoordThree_apply`,
    `Papers.arxiv_2604_02480.maxCoordThree_mem_arrangementCPWLSubmodule`,
    `Papers.arxiv_2604_02480.minCoordThree_mem_arrangementCPWLSubmodule`,
    `Papers.arxiv_2604_02480.setFunOf_maxCoordThree_notMem_unifCircuitSpace`,
    `Papers.arxiv_2604_02480.setFunOf_minCoordThree_notMem_unifCircuitSpace`,
    `Papers.arxiv_2604_02480.surjective_setFunOf_braidThreeArr`,
    `Papers.arxiv_2604_02480.eight_le_finrank_arrangementCPWLSubmodule_braidThreeArr`,
    `Papers.arxiv_2604_02480.finrank_arrangementCPWLSubmodule_braidThreeArr_gt_bound`.
- **Overlap obstruction counterexample**:
  - `Papers.arxiv_2604_02480.overlapObstructionFan_counterexample`.

## Source correspondence

In `main.tex`:

- Section 3.2 (`lines 271–330`):
  `setFunOf_mem_unifCircuitSpace_of_coordPlusSumArr`,
  `not_exists_realization_zetaIndicator_pair_coordPlusSumArr`,
  `setFunOf_maxCoordThree_notMem_unifCircuitSpace`,
  `setFunOf_minCoordThree_notMem_unifCircuitSpace`,
  `overlapObstructionFan_counterexample`.
- Section 3.3 (`lines 354–384`): `surjective_setFunOf_braidThreeArr`,
  `eight_le_finrank_arrangementCPWLSubmodule_braidThreeArr`,
  `finrank_arrangementCPWLSubmodule_braidThreeArr_gt_bound`.

## Formalization Notes

- **Local affine realizability and overlap compatibility (`lines 271–325`)**: Requiring
  `affineSpan ℝ (coneIndicatorSet (closure F.1.1)) = ⊤` for
  every full-dimensional cone
  does not ensure that an arbitrary `F : Finset (Fin n) → ℝ` admits a local affine interpolant
  (`not_exists_realization_zetaIndicator_pair_coordPlusSumArr`), nor does it ensure that local
  affine interpolants agree on overlaps `closure F₁.1.1 ∩ closure F₂.1.1` when
  `coneIndicatorSet (closure F₁.1.1 ∩ closure F₂.1.1)` fails to span
  `affineSpan ℝ (closure F₁.1.1 ∩ closure F₂.1.1)` (`overlapObstructionFan_counterexample`).
- **Codomain and dimension bound for `V_A` (`lines 282, 354–384`)**:
  On `braidThreeArr` (`IsDiscriminantalArrangement 3 2 braidThreeArr`), `maxCoordThree` and
  `minCoordThree` lie in `arrangementCPWLSubmodule braidThreeArr`, yet their induced set functions
  do not lie in `unifCircuitSpace 3 2`; moreover `setFunOfLinearMap 3` maps
  `arrangementCPWLSubmodule braidThreeArr` surjectively onto `Finset (Fin 3) → ℝ`, giving
  `8 ≤ dim(V_{braidThreeArr})` whereas `∑ i ≤ 2, choose 3 i = 7`.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2604_02480

/-! ### 1. Concrete Realizations and Counterexamples -/

section ConcreteAndCounterexamples

private lemma posQuadClosure_mem_coordPlusSumArr :
    ∃ K : HyperplaneArrangement.FaceOfDim coordPlusSumArr 3,
      ∀ S : Finset (Fin 3), indicatorVec S ∈ closure K.1.1 := by
  let p₀ : Fin 3 → ℝ := ![1, 1, 0]
  let F₀ : HyperplaneArrangement.Face coordPlusSumArr :=
    HyperplaneArrangement.faceAt coordPlusSumArr p₀
  have hF₀_eq : F₀.1 = {x : Fin 3 → ℝ | 0 < x 0 ∧ 0 < x 1} := by
    ext x
    simp only [F₀, HyperplaneArrangement.coe_faceAt, HyperplaneArrangement.mem_faceOfPoint_iff,
      funext_iff, HyperplaneArrangement.signVector_apply, Set.mem_ofPred_eq]
    refine ⟨fun h ↦ ?_, fun ⟨hx0, hx1⟩ i ↦ ?_⟩
    · have h0 := h 0; have h1 := h 1
      simp only [eval_coordPlusSumArr_zero, eval_coordPlusSumArr_one, p₀,
        Matrix.cons_val_zero, Matrix.cons_val_one, sign_one] at h0 h1
      exact ⟨sign_eq_one_iff.mp h0, sign_eq_one_iff.mp h1⟩
    · fin_cases i <;> simp [p₀, sign_eq_one_iff.mpr hx0, sign_eq_one_iff.mpr hx1,
        sign_eq_one_iff.mpr (add_pos hx0 hx1)]
  have hdim : HyperplaneArrangement.faceDim F₀.1 = 3 := by
    refine le_antisymm ?_ ?_
    · simpa [Module.finrank_fin_fun] using HyperplaneArrangement.faceDim_le_finrank F₀.1
    · refine HyperplaneArrangement.le_faceDim_of_openBox (k := 3) (L := LinearMap.id)
        (fun _ _ h ↦ h) (a := fun _ ↦ 1) (b := fun _ ↦ 2) (fun _ ↦ by norm_num) ?_
      rintro _ ⟨w, hw, rfl⟩
      rw [hF₀_eq]
      exact ⟨lt_trans zero_lt_one (hw 0 (Set.mem_univ 0)).1,
        lt_trans zero_lt_one (hw 1 (Set.mem_univ 1)).1⟩
  refine ⟨⟨F₀, hdim⟩, fun S ↦ ?_⟩
  rw [mem_closure_iff_seq_limit]
  refine ⟨fun m : ℕ ↦ indicatorVec S + (fun _ ↦ 1 / ((m : ℝ) + 1)), fun m ↦ ?_, ?_⟩
  · rw [hF₀_eq]
    have hnonneg : ∀ i : Fin 3, 0 ≤ indicatorVec S i := fun i ↦ by
      simp only [indicatorVec_apply]; split_ifs <;> norm_num
    have hpos : 0 < (1 : ℝ) / ((m : ℝ) + 1) := by positivity
    exact ⟨add_pos_of_nonneg_of_pos (hnonneg 0) hpos, add_pos_of_nonneg_of_pos (hnonneg 1) hpos⟩
  · have htend : Filter.Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 1)) Filter.atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hlim : Filter.Tendsto (fun m : ℕ ↦ indicatorVec S + (fun _ ↦ (1 : ℝ) / ((m : ℝ) + 1)))
        Filter.atTop (nhds (indicatorVec S + (0 : Fin 3 → ℝ))) :=
      (tendsto_const_nhds (x := indicatorVec S)).add (tendsto_pi_nhds.mpr fun _ ↦ htend)
    rwa [add_zero] at hlim

/-- Every function compatible with `coordPlusSumArr` (`A(3, 2)`) agrees with a single continuous
affine map on the positive quadrant closure `closure {x | 0 < x 0 ∧ 0 < x 1 ∧ 0 < x 0 + x 1}`,
and therefore induces a set function in `unifCircuitSpace 3 2`. -/
theorem setFunOf_mem_unifCircuitSpace_of_coordPlusSumArr
    {f : (Fin 3 → ℝ) → ℝ} (hf : f ∈ arrangementCPWLSubmodule coordPlusSumArr) :
    setFunOf f ∈ unifCircuitSpace 3 2 := by
  obtain ⟨K₀, hind_mem⟩ := posQuadClosure_mem_coordPlusSumArr
  obtain ⟨g, hg⟩ := ((mem_arrangementCPWLSubmodule_iff coordPlusSumArr f).mp hf).eqOn_closure K₀
  rw [mem_unifCircuitSpace_iff]
  intro C _
  refine alphaOp_eq_zero_of_eqOn_affine g (by omega) ?_
  rintro _ ⟨S, _, rfl⟩
  exact hg (hind_mem S)

/-- Counterexample showing `unifCircuitSpace 3 2` (and even `indepSupportSpace
(discriminantalMatroid 3 2)`) fails surjectivity onto `coordPlusSumArr`-compatible CPWL functions:
`zetaIndicator {0, 1}` violates the affine parallelogram identity on `{∅, {0}, {1}, {0, 1}}` which
all lie in a single full-dimensional chamber closure of `coordPlusSumArr`. -/
theorem not_exists_realization_zetaIndicator_pair_coordPlusSumArr :
    zetaIndicator ({0, 1} : Finset (Fin 3)) ∈ unifCircuitSpace 3 2 ∧
      ¬ ∃ f ∈ arrangementCPWLSubmodule coordPlusSumArr,
        setFunOf f = zetaIndicator ({0, 1} : Finset (Fin 3)) := by
  refine ⟨indepSupportSpace_le_circuitSpace _ (zetaIndicator_mem_indepSupportSpace ?_), ?_⟩
  · rw [discriminantalMatroid_finset_indep_iff]
    decide
  · rintro ⟨f, hf, hfeq⟩
    obtain ⟨K₀, hind_mem⟩ := posQuadClosure_mem_coordPlusSumArr
    obtain ⟨g, hg⟩ := ((mem_arrangementCPWLSubmodule_iff coordPlusSumArr f).mp hf).eqOn_closure K₀
    have hval (S : Finset (Fin 3)) :
        g (indicatorVec S) = zetaIndicator ({0, 1} : Finset (Fin 3)) S :=
      (hg (hind_mem S)).symm.trans (congr_fun hfeq S)
    have hpar : g (indicatorVec ({0, 1} : Finset (Fin 3))) -
        g (indicatorVec ({0} : Finset (Fin 3))) -
        g (indicatorVec ({1} : Finset (Fin 3))) + g (indicatorVec (∅ : Finset (Fin 3))) = 0 := by
      have h01 : indicatorVec ({0, 1} : Finset (Fin 3)) =
          indicatorVec ({0} : Finset (Fin 3)) + indicatorVec ({1} : Finset (Fin 3)) := by
        rw [← Finset.singleton_union,
          ← indicatorVec_union_of_disjoint (Finset.disjoint_singleton.mpr (by decide))]
      have hm1 :=
        g.map_vadd (indicatorVec ({1} : Finset (Fin 3))) (indicatorVec ({0} : Finset (Fin 3)))
      have hm0 := g.map_vadd (0 : Fin 3 → ℝ) (indicatorVec ({0} : Finset (Fin 3)))
      simp only [vadd_eq_add, add_zero] at hm0 hm1
      rw [← indicatorVec_empty] at hm0
      rw [h01, hm1]
      linarith [hm0]
    rw [hval {0, 1}, hval {0}, hval {1}, hval ∅] at hpar
    simp only [zetaIndicator_apply] at hpar
    have h01_sub : ({0, 1} : Finset (Fin 3)) ⊆ {0, 1} := Finset.Subset.rfl
    have h0_sub : ¬ ({0, 1} : Finset (Fin 3)) ⊆ {0} := by decide
    have h1_sub : ¬ ({0, 1} : Finset (Fin 3)) ⊆ {1} := by decide
    have he_sub : ¬ ({0, 1} : Finset (Fin 3)) ⊆ ∅ := by decide
    simp only [h01_sub, h0_sub, h1_sub, he_sub, ↓reduceIte] at hpar
    norm_num at hpar

/-- Pointwise coordinate maximum `x ↦ max (x 0) (max (x 1) (x 2))` on `Fin 3 → ℝ`. -/
def maxCoordThree (x : Fin 3 → ℝ) : ℝ :=
  max (x 0) (max (x 1) (x 2))

@[simp, grind =]
lemma maxCoordThree_apply (x : Fin 3 → ℝ) :
    maxCoordThree x = max (x 0) (max (x 1) (x 2)) :=
  rfl

/-- Pointwise coordinate minimum `x ↦ min (x 0) (min (x 1) (x 2))` on `Fin 3 → ℝ`. -/
def minCoordThree (x : Fin 3 → ℝ) : ℝ :=
  min (x 0) (min (x 1) (x 2))

@[simp, grind =]
lemma minCoordThree_apply (x : Fin 3 → ℝ) :
    minCoordThree x = min (x 0) (min (x 1) (x 2)) :=
  rfl

private lemma isPiecewiseAffineOn_coordProj (i : Fin 3) :
    TauCeti.IsPiecewiseAffineOn (fun x : Fin 3 → ℝ ↦ x i) Set.univ :=
  TauCeti.isPiecewiseAffineOn_continuousAffineMap
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).toContinuousAffineMap Set.univ

private lemma le_of_mem_face_braidThreeArr {F : HyperplaneArrangement.FaceOfDim braidThreeArr 3}
    {x₀ x : Fin 3 → ℝ} (hx₀ : x₀ ∈ F.1.1) (hx : x ∈ F.1.1) {i j : Fin 3} (h : x₀ i ≤ x₀ j) :
    x i ≤ x j :=
  not_lt.mp fun hlt ↦ (not_lt.mpr h) <|
    ((signVector_braidThreeArr_eq_iff x₀ x).mp
      ((HyperplaneArrangement.signOfFace_eq_signVector hx₀).symm.trans
        (HyperplaneArrangement.signOfFace_eq_signVector hx)) j i).mpr hlt

private lemma alphaOp_univ_finThree (G : Finset (Fin 3) → ℝ) :
    alphaOp (Finset.univ : Finset (Fin 3)) G =
      G {0, 1, 2} - G {0, 1} - G {0, 2} - G {1, 2} + G {0} + G {1} + G {2} - G ∅ := by
  have huniv : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
  have hsingle : ∀ H : Finset (Fin 3) → ℝ, alphaOp {2} H = H {2} - H ∅ := by
    intro H
    rw [← Finset.insert_empty (a := (2 : Fin 3)), alphaOp_insert_notMem (Finset.notMem_empty 2)]
    simp only [alphaOp_apply, Finset.powerset_empty, Finset.sum_singleton, Finset.card_empty,
      tsub_zero, pow_zero, one_mul, Finset.insert_empty]
  rw [huniv, alphaOp_insert_notMem (by decide : (0 : Fin 3) ∉ ({1, 2} : Finset (Fin 3))),
    alphaOp_insert_notMem (by decide : (1 : Fin 3) ∉ ({2} : Finset (Fin 3))),
    alphaOp_insert_notMem (by decide : (1 : Fin 3) ∉ ({2} : Finset (Fin 3))),
    hsingle, hsingle, hsingle, hsingle]
  simp only [Finset.insert_empty]
  ring

/-- `maxCoordThree` is a CPWL function compatible with `braidThreeArr`. -/
theorem maxCoordThree_mem_arrangementCPWLSubmodule :
    maxCoordThree ∈ arrangementCPWLSubmodule braidThreeArr := by
  rw [mem_arrangementCPWLSubmodule_iff, isArrangementCompatible_iff]
  refine ⟨(isPiecewiseAffineOn_coordProj 0).sup
    ((isPiecewiseAffineOn_coordProj 1).sup (isPiecewiseAffineOn_coordProj 2)), fun F ↦ ?_⟩
  obtain ⟨x₀, hx₀⟩ := F.1.2.1
  have hle : ∀ x ∈ F.1.1, ∀ i j : Fin 3, x₀ i ≤ x₀ j → x i ≤ x j :=
    fun _ hx _ _ h ↦ le_of_mem_face_braidThreeArr hx₀ hx h
  by_cases h01 : x₀ 1 ≤ x₀ 0
  · by_cases h02 : x₀ 2 ≤ x₀ 0
    · exact ⟨(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0).toContinuousAffineMap,
        fun x hx ↦ by simp [maxCoordThree_apply, hle x hx 1 0 h01, hle x hx 2 0 h02]⟩
    · have h20 : x₀ 0 ≤ x₀ 2 := (lt_of_not_ge h02).le
      exact ⟨(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2).toContinuousAffineMap,
        fun x hx ↦ by simp [maxCoordThree_apply, hle x hx 0 2 h20, hle x hx 1 2 (h01.trans h20)]⟩
  · have h10 : x₀ 0 ≤ x₀ 1 := (lt_of_not_ge h01).le
    by_cases h12 : x₀ 2 ≤ x₀ 1
    · exact ⟨(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1).toContinuousAffineMap,
        fun x hx ↦ by simp [maxCoordThree_apply, hle x hx 0 1 h10, hle x hx 2 1 h12]⟩
    · have h21 : x₀ 1 ≤ x₀ 2 := (lt_of_not_ge h12).le
      exact ⟨(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2).toContinuousAffineMap,
        fun x hx ↦ by simp [maxCoordThree_apply, hle x hx 0 2 (h10.trans h21), hle x hx 1 2 h21]⟩

/-- `minCoordThree` is a CPWL function compatible with `braidThreeArr`. -/
theorem minCoordThree_mem_arrangementCPWLSubmodule :
    minCoordThree ∈ arrangementCPWLSubmodule braidThreeArr := by
  rw [mem_arrangementCPWLSubmodule_iff, isArrangementCompatible_iff]
  refine ⟨(isPiecewiseAffineOn_coordProj 0).inf
    ((isPiecewiseAffineOn_coordProj 1).inf (isPiecewiseAffineOn_coordProj 2)), fun F ↦ ?_⟩
  obtain ⟨x₀, hx₀⟩ := F.1.2.1
  have hle : ∀ x ∈ F.1.1, ∀ i j : Fin 3, x₀ i ≤ x₀ j → x i ≤ x j :=
    fun _ hx _ _ h ↦ le_of_mem_face_braidThreeArr hx₀ hx h
  by_cases h01 : x₀ 0 ≤ x₀ 1
  · by_cases h02 : x₀ 0 ≤ x₀ 2
    · exact ⟨(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0).toContinuousAffineMap,
        fun x hx ↦ by simp [minCoordThree_apply, hle x hx 0 1 h01, hle x hx 0 2 h02]⟩
    · have h20 : x₀ 2 ≤ x₀ 0 := (lt_of_not_ge h02).le
      exact ⟨(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2).toContinuousAffineMap,
        fun x hx ↦ by simp [minCoordThree_apply, hle x hx 2 0 h20, hle x hx 2 1 (h20.trans h01)]⟩
  · have h10 : x₀ 1 ≤ x₀ 0 := (lt_of_not_ge h01).le
    by_cases h12 : x₀ 1 ≤ x₀ 2
    · exact ⟨(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1).toContinuousAffineMap,
        fun x hx ↦ by simp [minCoordThree_apply, hle x hx 1 0 h10, hle x hx 1 2 h12]⟩
    · have h21 : x₀ 2 ≤ x₀ 1 := (lt_of_not_ge h12).le
      exact ⟨(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2).toContinuousAffineMap,
        fun x hx ↦ by simp [minCoordThree_apply, hle x hx 2 0 (h21.trans h10), hle x hx 2 1 h21]⟩

/-- Counterexample showing `setFunOf maxCoordThree ∉ unifCircuitSpace 3 2` even though
`maxCoordThree ∈ arrangementCPWLSubmodule braidThreeArr` and
`IsDiscriminantalArrangement 3 2 braidThreeArr`. -/
theorem setFunOf_maxCoordThree_notMem_unifCircuitSpace :
    setFunOf maxCoordThree ∉ unifCircuitSpace 3 2 := by
  intro hmem
  have hzero := (mem_unifCircuitSpace_iff 3 2 _).mp hmem Finset.univ (by decide)
  rw [alphaOp_univ_finThree] at hzero
  simp only [setFunOf_apply, maxCoordThree_apply, indicatorVec_apply,
    Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty] at hzero
  norm_num at hzero

/-- Counterexample showing `setFunOf minCoordThree ∉ unifCircuitSpace 3 2` even though
`minCoordThree ∈ arrangementCPWLSubmodule braidThreeArr` and `setFunOf minCoordThree` vanishes on
all subsets of size at most `2`. -/
theorem setFunOf_minCoordThree_notMem_unifCircuitSpace :
    setFunOf minCoordThree ∉ unifCircuitSpace 3 2 := by
  intro hmem
  have hzero := (mem_unifCircuitSpace_iff 3 2 _).mp hmem Finset.univ (by decide)
  rw [alphaOp_univ_finThree] at hzero
  simp only [setFunOf_apply, minCoordThree_apply, indicatorVec_apply,
    Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty] at hzero
  norm_num at hzero

private lemma posPart_diff_mem_braidThreeArr (i j : Fin 3) :
    (fun x : Fin 3 → ℝ ↦ max 0 (x i - x j)) ∈ arrangementCPWLSubmodule braidThreeArr := by
  rw [mem_arrangementCPWLSubmodule_iff, isArrangementCompatible_iff]
  let hdiff : (Fin 3 → ℝ) →ᴬ[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i -
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j).toContinuousAffineMap
  have hpa : TauCeti.IsPiecewiseAffineOn (fun x : Fin 3 → ℝ ↦ max 0 (x i - x j)) Set.univ :=
    (TauCeti.isPiecewiseAffineOn_const (c := (0 : ℝ))).sup
      (TauCeti.isPiecewiseAffineOn_continuousAffineMap hdiff Set.univ)
  refine ⟨hpa, fun F ↦ ?_⟩
  obtain ⟨x₀, hx₀⟩ := F.1.2.1
  by_cases hij : x₀ j ≤ x₀ i
  · refine ⟨hdiff, fun x hx ↦ ?_⟩
    have hxi : x j ≤ x i := le_of_mem_face_braidThreeArr hx₀ hx hij
    simpa [hdiff] using max_eq_right (sub_nonneg.mpr hxi)
  · refine ⟨0, fun x hx ↦ ?_⟩
    have hxi : x i ≤ x j := le_of_mem_face_braidThreeArr hx₀ hx (lt_of_not_ge hij).le
    simpa using max_eq_left (sub_nonpos.mpr hxi)

/-- `setFunOfLinearMap 3` maps `arrangementCPWLSubmodule braidThreeArr` surjectively onto all of
`Finset (Fin 3) → ℝ`. -/
theorem surjective_setFunOf_braidThreeArr :
    Function.Surjective
      (fun f : arrangementCPWLSubmodule braidThreeArr ↦ setFunOf f.1) := by
  let b : Fin 8 → arrangementCPWLSubmodule braidThreeArr :=
    ![ ⟨fun _ ↦ 1, IsArrangementCompatible.const braidThreeArr 1⟩,
       ⟨fun x ↦ x 0, IsArrangementCompatible.continuousAffineMap braidThreeArr
         (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0).toContinuousAffineMap⟩,
       ⟨fun x ↦ x 1, IsArrangementCompatible.continuousAffineMap braidThreeArr
         (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1).toContinuousAffineMap⟩,
       ⟨fun x ↦ x 2, IsArrangementCompatible.continuousAffineMap braidThreeArr
         (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2).toContinuousAffineMap⟩,
       ⟨fun x ↦ max 0 (x 0 - x 1), posPart_diff_mem_braidThreeArr 0 1⟩,
       ⟨fun x ↦ max 0 (x 0 - x 2), posPart_diff_mem_braidThreeArr 0 2⟩,
       ⟨fun x ↦ max 0 (x 1 - x 2), posPart_diff_mem_braidThreeArr 1 2⟩,
       ⟨minCoordThree, minCoordThree_mem_arrangementCPWLSubmodule⟩ ]
  let φ : arrangementCPWLSubmodule braidThreeArr →ₗ[ℝ] (Finset (Fin 3) → ℝ) :=
    (setFunOfLinearMap 3).comp (arrangementCPWLSubmodule braidThreeArr).subtype
  have hli : LinearIndependent ℝ (fun i : Fin 8 ↦ φ (b i)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hev (S : Finset (Fin 3)) : (∑ i : Fin 8, c i • φ (b i)) S = 0 := by rw [hc]; rfl
    have h0 := hev ∅; have h1 := hev {0}; have h2 := hev {1}; have h3 := hev {2}
    have h4 := hev {0, 1}; have h5 := hev {0, 2}; have h6 := hev {1, 2}; have h7 := hev {0, 1, 2}
    simp only [Fin.sum_univ_eight, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      LinearMap.comp_apply, Submodule.coe_subtype, setFunOfLinearMap_apply, setFunOf_apply, φ, b,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, minCoordThree_apply,
      indicatorVec_apply] at h0 h1 h2 h3 h4 h5 h6 h7
    norm_num at h0 h1 h2 h3 h4 h5 h6 h7
    have hc0 : c 0 = 0 := by linarith
    have hc3 : c 3 = 0 := by linarith
    have hc2 : c 2 = 0 := by linarith
    have hc6 : c 6 = 0 := by linarith
    have hc1 : c 1 = 0 := by linarith
    have hc5 : c 5 = 0 := by linarith
    have hc4 : c 4 = 0 := by linarith
    have hc7 : c 7 = 0 := by linarith
    intro i; fin_cases i <;> assumption
  have hsp : LinearMap.range φ = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    have hle : 8 ≤ Module.finrank ℝ (LinearMap.range φ) := by
      have hcard : Fintype.card (Fin 8) = 8 := Fintype.card_fin 8
      rw [← hcard, ← finrank_span_eq_card hli]
      refine Submodule.finrank_mono ?_
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact ⟨b i, rfl⟩
    have hdim : Module.finrank ℝ (Finset (Fin 3) → ℝ) = 8 := by
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_finset, Fintype.card_fin]; norm_num
    have hge : Module.finrank ℝ (LinearMap.range φ) ≤ 8 := hdim ▸ Submodule.finrank_le _
    rw [hdim]
    exact le_antisymm hge hle
  intro F
  have hmem : F ∈ LinearMap.range φ := by rw [hsp]; trivial
  exact hmem

/-- `8 ≤ Module.finrank ℝ (arrangementCPWLSubmodule braidThreeArr)`, proved via the surjection onto
`Finset (Fin 3) → ℝ`. -/
theorem eight_le_finrank_arrangementCPWLSubmodule_braidThreeArr :
    8 ≤ Module.finrank ℝ (arrangementCPWLSubmodule braidThreeArr) := by
  have := finite_arrangementCPWLSubmodule braidThreeArr braidThreeArr_proper
  let φ : arrangementCPWLSubmodule braidThreeArr →ₗ[ℝ] (Finset (Fin 3) → ℝ) :=
    (setFunOfLinearMap 3).comp (arrangementCPWLSubmodule braidThreeArr).subtype
  have hsurj : Function.Surjective φ := surjective_setFunOf_braidThreeArr
  have hdim : Module.finrank ℝ (Finset (Fin 3) → ℝ) = 8 := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_finset, Fintype.card_fin]; norm_num
  have hle : Module.finrank ℝ (Finset (Fin 3) → ℝ) ≤
      Module.finrank ℝ (arrangementCPWLSubmodule braidThreeArr) :=
    LinearMap.finrank_le_finrank_of_surjective hsurj
  linarith

/-- Counterexample refuting the Section 3.3 bound `\dim(V_A) \le \sum_{i=0}^k \binom{n}{i}` on
`braidThreeArr` (`IsDiscriminantalArrangement 3 2 braidThreeArr`). -/
theorem finrank_arrangementCPWLSubmodule_braidThreeArr_gt_bound :
    ∑ i ∈ Finset.range (2 + 1), Nat.choose 3 i <
      Module.finrank ℝ (arrangementCPWLSubmodule braidThreeArr) := by
  have hsum : ∑ i ∈ Finset.range (2 + 1), Nat.choose 3 i = 7 := by decide
  linarith [eight_le_finrank_arrangementCPWLSubmodule_braidThreeArr]

/-- Hyperplane arrangement overlap obstruction counterexample for `\label{thm:indicator}`: on
the single-hyperplane central arrangement `A₀ : Fin 1 → ((Fin 3 → ℝ) →ₗ[ℝ] ℝ) × ℝ` defined by
`3 x₀ - 2 x₁ - 2 x₂ = 0`, every full-dimensional chamber closure `closure K.1.1` has `4`
affinely independent indicator vectors (`affineSpan ℝ (coneIndicatorSet (closure K.1.1)) = ⊤`),
yet the overlap hyperplane `{x | 3 x₀ - 2 x₁ - 2 x₂ = 0}` contains only `0 = indicatorVec ∅` among
indicator vectors. Consequently, for `F S = if S = {0} ∨ S = {0, 1} then 1 else 0` (which
belongs to `unifCircuitSpace 3 2`), there exist local continuous affine interpolants `g₁`,
`g₂` on the two chamber closures that disagree on the overlap `(2, 3, 0)`. -/
theorem overlapObstructionFan_counterexample :
    ∃ (A : Fin 1 → ((Fin 3 → ℝ) →ₗ[ℝ] ℝ) × ℝ),
      (∀ i, (A i).1 ≠ 0) ∧
      (∀ K : HyperplaneArrangement.FaceOfDim A 3,
        affineSpan ℝ (coneIndicatorSet (closure K.1.1)) = ⊤) ∧
      ∃ F : Finset (Fin 3) → ℝ, F ∈ unifCircuitSpace 3 2 ∧
        ∃ K₁ K₂ : HyperplaneArrangement.FaceOfDim A 3,
          ∃ g₁ g₂ : (Fin 3 → ℝ) →ᴬ[ℝ] ℝ,
            (∀ S : Finset (Fin 3), indicatorVec S ∈ closure K₁.1.1 →
              g₁ (indicatorVec S) = F S) ∧
            (∀ S : Finset (Fin 3), indicatorVec S ∈ closure K₂.1.1 →
              g₂ (indicatorVec S) = F S) ∧
            ∃ x ∈ closure K₁.1.1 ∩ closure K₂.1.1, g₁ x ≠ g₂ x := by
  let φ : (Fin 3 → ℝ) →ₗ[ℝ] ℝ :=
    (3 : ℝ) • LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0 -
      (2 : ℝ) • LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1 -
      (2 : ℝ) • LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2
  let A : Fin 1 → ((Fin 3 → ℝ) →ₗ[ℝ] ℝ) × ℝ := fun _ ↦ (φ, 0)
  have hproper : ∀ i : Fin 1, (A i).1 ≠ 0 := by
    intro _ h0
    have hev := LinearMap.congr_fun h0 ![1, 0, 0]
    simp [A, φ] at hev
  let p₁ : Fin 3 → ℝ := ![1, 0, 0]
  let p₂ : Fin 3 → ℝ := ![0, 1, 0]
  have hp₁ : 0 < φ p₁ := by simp [φ, p₁]
  have hp₂ : φ p₂ < 0 := by simp [φ, p₂]
  let F₁ : HyperplaneArrangement.Face A := HyperplaneArrangement.faceAt A p₁
  let F₂ : HyperplaneArrangement.Face A := HyperplaneArrangement.faceAt A p₂
  have hface_pos : ∀ {y : Fin 3 → ℝ}, 0 < φ y →
      (HyperplaneArrangement.faceAt A y).1 = {x : Fin 3 → ℝ | 0 < φ x} := fun {y} hy ↦ by
    ext x
    simp only [HyperplaneArrangement.coe_faceAt, HyperplaneArrangement.mem_faceOfPoint_iff,
      funext_iff, HyperplaneArrangement.signVector_apply, HyperplaneArrangement.eval_def, A,
      sub_zero, Set.mem_ofPred_eq]
    refine ⟨fun h ↦ by simpa [sign_eq_one_iff.mpr hy, sign_eq_one_iff] using h 0, fun hx i ↦ ?_⟩
    fin_cases i; rw [sign_eq_one_iff.mpr hx, sign_eq_one_iff.mpr hy]
  have hface_neg : ∀ {y : Fin 3 → ℝ}, φ y < 0 →
      (HyperplaneArrangement.faceAt A y).1 = {x : Fin 3 → ℝ | φ x < 0} := fun {y} hy ↦ by
    ext x
    simp only [HyperplaneArrangement.coe_faceAt, HyperplaneArrangement.mem_faceOfPoint_iff,
      funext_iff, HyperplaneArrangement.signVector_apply, HyperplaneArrangement.eval_def, A,
      sub_zero, Set.mem_ofPred_eq]
    refine ⟨fun h ↦ by simpa [sign_eq_neg_one_iff.mpr hy, sign_eq_neg_one_iff] using h 0,
      fun hx i ↦ ?_⟩
    fin_cases i; rw [sign_eq_neg_one_iff.mpr hx, sign_eq_neg_one_iff.mpr hy]
  have hF₁_eq : F₁.1 = {x : Fin 3 → ℝ | 0 < φ x} := hface_pos hp₁
  have hF₂_eq : F₂.1 = {x : Fin 3 → ℝ | φ x < 0} := hface_neg hp₂
  have hdim₁ : HyperplaneArrangement.faceDim F₁.1 = 3 := faceDim_eq_finrank_of_isOpen A F₁
    (hF₁_eq ▸ isOpen_lt continuous_const φ.continuous_of_finiteDimensional)
  have hdim₂ : HyperplaneArrangement.faceDim F₂.1 = 3 := faceDim_eq_finrank_of_isOpen A F₂
    (hF₂_eq ▸ isOpen_lt φ.continuous_of_finiteDimensional continuous_const)
  let K₁ : HyperplaneArrangement.FaceOfDim A 3 := ⟨F₁, hdim₁⟩
  let K₂ : HyperplaneArrangement.FaceOfDim A 3 := ⟨F₂, hdim₂⟩
  have hcl₁ : closure K₁.1.1 = {x : Fin 3 → ℝ | 0 ≤ φ x} := by
    change closure F₁.1 = _; rw [hF₁_eq]
    refine subset_antisymm
      ((isClosed_le continuous_const φ.continuous_of_finiteDimensional).closure_subset_iff.mpr
        fun _ hx ↦ le_of_lt hx) fun x hx ↦ mem_closure_iff_seq_limit.mpr ?_
    refine ⟨fun m : ℕ ↦ x + (1 / ((m : ℝ) + 1)) • p₁, fun m ↦ ?_, ?_⟩
    · simp only [Set.mem_ofPred_eq, map_add, map_smul, smul_eq_mul]
      have hpos : 0 < (1 : ℝ) / ((m : ℝ) + 1) := by positivity
      nlinarith [Set.mem_ofPred_eq.mp hx, hp₁]
    · have htend : Filter.Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 1)) Filter.atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using (tendsto_const_nhds (x := x)).add (htend.smul (tendsto_const_nhds (x := p₁)))
  have hcl₂ : closure K₂.1.1 = {x : Fin 3 → ℝ | φ x ≤ 0} := by
    change closure F₂.1 = _; rw [hF₂_eq]
    refine subset_antisymm
      ((isClosed_le φ.continuous_of_finiteDimensional continuous_const).closure_subset_iff.mpr
        fun _ hx ↦ le_of_lt hx) fun x hx ↦ mem_closure_iff_seq_limit.mpr ?_
    refine ⟨fun m : ℕ ↦ x + (1 / ((m : ℝ) + 1)) • p₂, fun m ↦ ?_, ?_⟩
    · simp only [Set.mem_ofPred_eq, map_add, map_smul, smul_eq_mul]
      have hpos : 0 < (1 : ℝ) / ((m : ℝ) + 1) := by positivity
      nlinarith [Set.mem_ofPred_eq.mp hx, hp₂]
    · have htend : Filter.Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 1)) Filter.atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using (tendsto_const_nhds (x := x)).add (htend.smul (tendsto_const_nhds (x := p₂)))
  have huniv : (Finset.univ : Finset {x : Fin 4 // x ≠ 0}) =
      {⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩} := by decide
  have haff_pos : affineSpan ℝ (coneIndicatorSet (closure K₁.1.1)) = ⊤ := by
    let S₁ : Fin 4 → Finset (Fin 3) := ![∅, {0}, {0, 1}, {0, 2}]
    refine affineSpan_coneIndicatorSet_eq_top (S := S₁)
      (fun i ↦ by rw [hcl₁, Set.mem_ofPred_eq]; fin_cases i <;> simp [S₁, φ] <;> norm_num) ?_
    rw [affineIndependent_iff_linearIndependent_vsub ℝ _ (0 : Fin 4), Fintype.linearIndependent_iff]
    intro c hc
    have h0 := congr_fun hc 0; have h1 := congr_fun hc 1; have h2 := congr_fun hc 2
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vsub_eq_sub, Pi.zero_apply,
      huniv, S₁] at h0 h1 h2
    simp at h0 h1 h2
    have hc1 : c ⟨1, by decide⟩ = 0 := by linarith
    have hc2 : c ⟨2, by decide⟩ = 0 := by linarith
    have hc3 : c ⟨3, by decide⟩ = 0 := by linarith
    rintro ⟨i, hi⟩; fin_cases i <;> [exact absurd rfl hi; exact hc1; exact hc2; exact hc3]
  have haff_neg : affineSpan ℝ (coneIndicatorSet (closure K₂.1.1)) = ⊤ := by
    let S₂ : Fin 4 → Finset (Fin 3) := ![∅, {1}, {2}, {0, 1, 2}]
    refine affineSpan_coneIndicatorSet_eq_top (S := S₂)
      (fun i ↦ by rw [hcl₂, Set.mem_ofPred_eq]; (fin_cases i <;> simp [S₂, φ]); norm_num) ?_
    rw [affineIndependent_iff_linearIndependent_vsub ℝ _ (0 : Fin 4), Fintype.linearIndependent_iff]
    intro c hc
    have h0 := congr_fun hc 0; have h1 := congr_fun hc 1; have h2 := congr_fun hc 2
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vsub_eq_sub, Pi.zero_apply,
      huniv, S₂] at h0 h1 h2
    simp at h0 h1 h2
    have hc1 : c ⟨1, by decide⟩ = 0 := by linarith
    have hc2 : c ⟨2, by decide⟩ = 0 := by linarith
    have hc3 : c ⟨3, by decide⟩ = 0 := by linarith
    rintro ⟨i, hi⟩; fin_cases i <;> [exact absurd rfl hi; exact hc1; exact hc2; exact hc3]
  have hspan_all : ∀ K : HyperplaneArrangement.FaceOfDim A 3,
      affineSpan ℝ (coneIndicatorSet (closure K.1.1)) = ⊤ := by
    intro K
    obtain ⟨x₀, hx₀⟩ := K.1.2.1
    have hx₀_ne : φ x₀ ≠ 0 := by
      intro hzero
      have hsub : K.1.1 ⊆ LinearMap.ker φ := fun y hy ↦ by
        have hs0 := congr_fun ((HyperplaneArrangement.signOfFace_eq_signVector hx₀).symm.trans
          (HyperplaneArrangement.signOfFace_eq_signVector hy)) 0
        simp only [HyperplaneArrangement.signVector_apply, HyperplaneArrangement.eval_def, A,
          sub_zero, hzero, sign_zero] at hs0
        exact LinearMap.mem_ker.mpr (sign_eq_zero_iff.mp hs0.symm)
      have hvec : vectorSpan ℝ K.1.1 ≤ LinearMap.ker φ := by
        rw [vectorSpan_def, Submodule.span_le]
        rintro _ ⟨a, ha, b, hb, rfl⟩
        exact Submodule.sub_mem _ (hsub ha) (hsub hb)
      have hker_ne : LinearMap.ker φ ≠ ⊤ := fun htop ↦ hproper 0 <|
        LinearMap.ext fun y ↦ LinearMap.mem_ker.mp (by rw [htop]; exact Submodule.mem_top)
      have hdim_lt : Module.finrank ℝ (LinearMap.ker φ) < Module.finrank ℝ (Fin 3 → ℝ) :=
        Submodule.finrank_lt hker_ne
      have hle : Module.finrank ℝ (vectorSpan ℝ K.1.1) ≤ Module.finrank ℝ (LinearMap.ker φ) :=
        Submodule.finrank_mono hvec
      have hk := K.2
      rw [HyperplaneArrangement.faceDim_def] at hk
      rw [hk] at hle
      rw [Module.finrank_fin_fun] at hdim_lt
      omega
    rcases lt_or_gt_of_ne hx₀_ne with hx_neg | hx_pos
    · have hKeq : K = K₂ := HyperplaneArrangement.FaceOfDim.ext <| by
        rw [← HyperplaneArrangement.faceAt_eq_of_mem hx₀]
        exact HyperplaneArrangement.Face.ext <|
          (HyperplaneArrangement.coe_faceAt A x₀).trans ((hface_neg hx_neg).trans hF₂_eq.symm)
      exact hKeq ▸ haff_neg
    · have hKeq : K = K₁ := HyperplaneArrangement.FaceOfDim.ext <| by
        rw [← HyperplaneArrangement.faceAt_eq_of_mem hx₀]
        exact HyperplaneArrangement.Face.ext <|
          (HyperplaneArrangement.coe_faceAt A x₀).trans ((hface_pos hx_pos).trans hF₁_eq.symm)
      exact hKeq ▸ haff_pos
  let F : Finset (Fin 3) → ℝ := fun S ↦ if S = {0} ∨ S = {0, 1} then 1 else 0
  have hF_circ : F ∈ unifCircuitSpace 3 2 := by
    rw [mem_unifCircuitSpace_iff]
    intro C hC
    have hCeq : C = Finset.univ := Finset.eq_univ_of_card C (by simpa [Fintype.card_fin] using hC)
    rw [hCeq, alphaOp_univ_finThree]
    simp only [F, show ({0, 1, 2} : Finset (Fin 3)) ≠ {0} by decide,
      show ({0, 1, 2} : Finset (Fin 3)) ≠ {0, 1} by decide,
      show ({0, 2} : Finset (Fin 3)) ≠ {0} by decide,
      show ({0, 2} : Finset (Fin 3)) ≠ {0, 1} by decide,
      show ({1, 2} : Finset (Fin 3)) ≠ {0} by decide,
      show ({1, 2} : Finset (Fin 3)) ≠ {0, 1} by decide,
      show ({1} : Finset (Fin 3)) ≠ {0} by decide,
      show ({1} : Finset (Fin 3)) ≠ {0, 1} by decide,
      show ({2} : Finset (Fin 3)) ≠ {0} by decide,
      show ({2} : Finset (Fin 3)) ≠ {0, 1} by decide,
      show (∅ : Finset (Fin 3)) ≠ {0} by decide,
      show (∅ : Finset (Fin 3)) ≠ {0, 1} by decide,
      or_self, true_or, or_true, ↓reduceIte]
    norm_num
  let g₁ : (Fin 3 → ℝ) →ᴬ[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0 -
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2).toContinuousAffineMap
  let g₂ : (Fin 3 → ℝ) →ᴬ[ℝ] ℝ := 0
  have hallS : ∀ S : Finset (Fin 3), S = ∅ ∨ S = {0} ∨ S = {1} ∨ S = {2} ∨
      S = {0, 1} ∨ S = {0, 2} ∨ S = {1, 2} ∨ S = {0, 1, 2} := by decide
  have hind₁ : ∀ S : Finset (Fin 3), indicatorVec S ∈ closure K₁.1.1 →
      S = ∅ ∨ S = {0} ∨ S = {0, 1} ∨ S = {0, 2} := by
    intro S hS
    rw [hcl₁, Set.mem_ofPred_eq] at hS
    rcases hallS S with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exfalso; simp [φ, indicatorVec_apply] at hS; norm_num at hS
    · exfalso; simp [φ, indicatorVec_apply] at hS; norm_num at hS
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
    · exfalso; simp [φ, indicatorVec_apply] at hS; norm_num at hS
    · exfalso; simp [φ, indicatorVec_apply] at hS; norm_num at hS
  have hind₂ : ∀ S : Finset (Fin 3), indicatorVec S ∈ closure K₂.1.1 →
      S ≠ {0} ∧ S ≠ {0, 1} := by
    intro S hS
    rw [hcl₂, Set.mem_ofPred_eq] at hS
    constructor <;> intro hEq <;>
      (rw [hEq] at hS; simp [φ, indicatorVec_apply] at hS; norm_num at hS)
  refine ⟨A, hproper, hspan_all, F, hF_circ, K₁, K₂, g₁, g₂, ?_, ?_, ![2, 3, 0], ?_, ?_⟩
  · intro S hS
    rcases hind₁ S hS with rfl | rfl | rfl | rfl
    · simp [F, g₁, show (∅ : Finset (Fin 3)) ≠ {0} by decide,
        show (∅ : Finset (Fin 3)) ≠ {0, 1} by decide]
    · simp [F, g₁]
    · simp [F, g₁]
    · simp [F, g₁, show ({0, 2} : Finset (Fin 3)) ≠ {0} by decide,
        show ({0, 2} : Finset (Fin 3)) ≠ {0, 1} by decide]
  · intro S hS
    obtain ⟨hn0, hn01⟩ := hind₂ S hS
    simp [F, g₂, hn0, hn01]
  · rw [hcl₁, hcl₂]
    constructor <;> simp [φ] <;> norm_num
  · simp [g₁, g₂]

end ConcreteAndCounterexamples

end Papers.arxiv_2604_02480

end
