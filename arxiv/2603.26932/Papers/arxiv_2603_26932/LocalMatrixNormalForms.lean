module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Lvov, Alexander Van Werde, "On the
   satisfaction frequency of spectral characterization conditions", arXiv:2603.26932,
   https://arxiv.org/abs/2603.26932. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.LocalRing.ResidueField.Defs
public import Papers.arxiv_2603_26932.FiniteFieldRank
public import Papers.arxiv_2603_26932.ProfiniteMatrixModel
public import Papers.arxiv_2603_26932.RectangularRankZeta

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Matrix Normal Forms, Residue Rank Bounds, and Ideal Haar Invariance over Local Rings

This module formalizes the topological unit/matrix inversion continuity, finite-field residue
rank pushforwards and `3 / q^n` convergence bounds, congruence and two-sided `GL_n(𝒪)`
block-diagonal decompositions, `GL_n(𝒪)` invariance of ideal Haar matrix ensembles, and cokernel
invariance equivalences from Section 4.2 and Appendix B.1 of Nikita Lvov and Alexander Van Werde,
*On the satisfaction frequency of spectral characterization conditions* (`arXiv:2603.26932v1`),
under standard Lean axioms.

## Main declarations

* `continuousOn_ringInverse_isUnit`, `isOpen_isUnit_of_isOpen_maximalIdeal`,
  `continuousAt_matrix_inv_of_isOpen_maximalIdeal`: continuity of unit and nonsingular matrix
  inversion over compact Hausdorff topological local rings with open maximal ideal.
* `symMatrixMeasure_real_residue_rank_eq`, `abs_symMatrixMeasure_residue_rank_sub_limit_le`,
  `tendsto_symMatrixMeasure_residue_rank`, `symMatrixMeasure_residue_rank_ne_zero`,
  `rectMatrixMeasure_real_residue_rank_eq`, `abs_rectMatrixMeasure_residue_rank_sub_limit_le`,
  `tendsto_rectMatrixMeasure_residue_rank`, `rectMatrixMeasure_residue_rank_ne_zero`:
  uniform finite-field pushforwards, positivity of every corank-`k` residue event, and
  non-asymptotic `3 / q^n` rank convergence bounds over a compact topological local ring `𝒪`
  with open maximal ideal.
* `isUnit_det_iff_residue_mapMatrix`, `submatrix_mul_equiv`, `schurClearLeft`, `schurClearRight`,
  `schurClear_mul`, `rank_residue_mapMatrix_eq_iff_exists_congruence`,
  `rank_residue_mapMatrix_eq_iff_exists_mul_units`: elementary Schur-complement clearing matrices
  and symmetric congruence / unsymmetric two-sided `GL_n(𝒪)` block-diagonal decompositions over a
  commutative local ring.
* `map_idealSymCongr_symMatrixMeasure`, `map_idealMatConj_rectMatrixMeasure`,
  `map_mulVec_vecMeasure`: invariance of ideal Haar matrix ensembles and `ringHaar` vector
  ensembles under `GL_n(𝒪)`.
* `matrixCokerEquivOfMulUnits`, `matrixCokerFromBlocksSubmatrixEquiv`,
  `matrixCokerFromBlocksEquiv`, `subsingleton_matrixCoker_of_isUnit_det`,
  `matrixCokerEquivOfBlockDiag`, `matrixVecCokerEquivOfMulUnits`,
  `matrixVecCokerEquivOfBlockDiag`: module-isomorphism invariance of matrix and vector-augmented
  cokernels under `GL` equivalence and invertible block-diagonal splitting.

## Source correspondence

* Section 4.2 (`lem: BlockDiagonalDecomposition`, `lem: InvarianceSymHaar`, `eq:BlueClaw`,
  `eq:NoisyHut`, `eq:VagueDad`): `rank_residue_mapMatrix_eq_iff_exists_congruence`,
  `map_idealSymCongr_symMatrixMeasure`, `tendsto_symMatrixMeasure_residue_rank`,
  `abs_symMatrixMeasure_residue_rank_sub_limit_le`, `schurClear_mul`.
* Appendix B.1 (`eq:GoodOtter`, unsymmetric `lem: BlockDiagonalDecomposition` and
  `lem: InvarianceSymHaar`): `abs_rectMatrixMeasure_residue_rank_sub_limit_le`,
  `rank_residue_mapMatrix_eq_iff_exists_mul_units`, `map_idealMatConj_rectMatrixMeasure`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2603_26932

open Matrix MeasureTheory
open scoped ENNReal Topology

universe u

/-! ### Continuity of unit inversion and openness of residue events -/

/-- In any compact Hausdorff topological commutative ring, `Ring.inverse` is continuous on the set
of units `{ u : R | IsUnit u }`. -/
theorem continuousOn_ringInverse_isUnit {R : Type u} [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] [CompactSpace R] [T2Space R] :
    ContinuousOn Ring.inverse { u : R | IsUnit u } := by
  let U : Set (R × R) := { p | p.1 * p.2 = 1 }
  have hU_closed : IsClosed U := isClosed_eq (continuous_fst.mul continuous_snd) continuous_const
  let instCompU : CompactSpace U := isCompact_iff_compactSpace.mp hU_closed.isCompact
  let φ : U ≃ { u : R | IsUnit u } :=
    { toFun := fun p ↦ ⟨p.1.1, IsUnit.of_mul_eq_one p.1.2 p.2⟩
      invFun := fun u ↦ ⟨(u.1, Ring.inverse u.1), Ring.mul_inverse_cancel u.1 u.2⟩
      left_inv := fun ⟨⟨a, b⟩, hab⟩ ↦ by
        have hu : IsUnit a := IsUnit.of_mul_eq_one b hab
        ext
        · rfl
        · dsimp only
          calc Ring.inverse a = Ring.inverse a * (a * b) := by rw [hab, mul_one]
            _ = (Ring.inverse a * a) * b := (mul_assoc _ _ _).symm
            _ = b := by rw [Ring.inverse_mul_cancel a hu, one_mul]
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  let hHomeo : U ≃ₜ { u : R | IsUnit u } :=
    ((continuous_fst.comp continuous_subtype_val).subtype_mk _).homeoOfEquivCompactToT2 (f := φ)
  rw [continuousOn_iff_continuous_domRestrict]
  have heq : { u : R | IsUnit u }.domRestrict Ring.inverse =
      (fun p : U ↦ p.1.2) ∘ hHomeo.symm := by
    ext ⟨u, hu⟩; rfl
  rw [heq]
  exact (continuous_snd.comp continuous_subtype_val).comp hHomeo.symm.continuous

/-- In a topological local ring `𝒪` whose maximal ideal is open, `{ u : 𝒪 | IsUnit u }` is open. -/
theorem isOpen_isUnit_of_isOpen_maximalIdeal {𝒪 : Type u} [CommRing 𝒪] [TopologicalSpace 𝒪]
    [IsTopologicalRing 𝒪] [IsLocalRing 𝒪]
    (hopen : IsOpen ((IsLocalRing.maximalIdeal 𝒪 : Ideal 𝒪) : Set 𝒪)) :
    IsOpen { u : 𝒪 | IsUnit u } := by
  rw [isOpen_iff_mem_nhds]; intro u hu
  have hsub : (-u + ·) ⁻¹' ((IsLocalRing.maximalIdeal 𝒪 : Ideal 𝒪) : Set 𝒪) ⊆
      { x : 𝒪 | IsUnit x } := by
    intro x hx
    rw [Set.mem_ofPred_eq, ← IsLocalRing.notMem_maximalIdeal]
    intro hx_mem
    have hu_mem : u ∈ IsLocalRing.maximalIdeal 𝒪 := by
      have h := (IsLocalRing.maximalIdeal 𝒪).sub_mem hx_mem hx
      have hux : x - (-u + x) = u := by abel
      rwa [hux] at h
    exact IsLocalRing.notMem_maximalIdeal.mpr hu hu_mem
  have hopen_coset : IsOpen ((-u + ·) ⁻¹' ((IsLocalRing.maximalIdeal 𝒪 : Ideal 𝒪) : Set 𝒪)) :=
    hopen.preimage (continuous_const.add continuous_id)
  refine Filter.mem_of_superset (hopen_coset.mem_nhds ?_) hsub
  simp

/-- Continuity of nonsingular matrix inversion `Q ↦ Q⁻¹` at every `Q` with unit determinant over a
compact Hausdorff topological local ring `𝒪` with open maximal ideal. -/
theorem continuousAt_matrix_inv_of_isOpen_maximalIdeal {𝒪 : Type u} [CommRing 𝒪]
    [TopologicalSpace 𝒪] [IsTopologicalRing 𝒪] [CompactSpace 𝒪] [T2Space 𝒪] [IsLocalRing 𝒪]
    (hopen : IsOpen ((IsLocalRing.maximalIdeal 𝒪 : Ideal 𝒪) : Set 𝒪))
    {m : ℕ} {Q : Matrix (Fin m) (Fin m) 𝒪} (hQ : IsUnit Q.det) :
    ContinuousAt Inv.inv Q :=
  continuousAt_matrix_inv Q (continuousOn_ringInverse_isUnit.continuousAt
    ((isOpen_isUnit_of_isOpen_maximalIdeal hopen).mem_nhds hQ))

/-- Every residue fiber `{ x : 𝒪 | IsLocalRing.residue 𝒪 x = y }` is open when `maximalIdeal 𝒪` is
open. -/
theorem isOpen_residue_preimage_singleton {𝒪 : Type u} [CommRing 𝒪] [IsLocalRing 𝒪]
    [TopologicalSpace 𝒪] [IsTopologicalRing 𝒪]
    (hopen : IsOpen ((IsLocalRing.maximalIdeal 𝒪 : Ideal 𝒪) : Set 𝒪))
    (y : IsLocalRing.ResidueField 𝒪) :
    IsOpen { x : 𝒪 | IsLocalRing.residue 𝒪 x = y } := by
  obtain ⟨x₀, hx₀⟩ := Ideal.Quotient.mk_surjective y
  have hy : IsLocalRing.residue 𝒪 x₀ = y := hx₀
  rw [← hy]
  have hpre : { x : 𝒪 | IsLocalRing.residue 𝒪 x = IsLocalRing.residue 𝒪 x₀ } =
      (fun x : 𝒪 ↦ x - x₀) ⁻¹' ((IsLocalRing.maximalIdeal 𝒪 : Ideal 𝒪) : Set 𝒪) := by
    ext x
    change Ideal.Quotient.mk _ x = Ideal.Quotient.mk _ x₀ ↔ x - x₀ ∈ IsLocalRing.maximalIdeal 𝒪
    rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
  rw [hpre]
  exact hopen.preimage (continuous_id.sub continuous_const)

/-- In a compact topological local ring `𝒪` with open maximal ideal, the residue field
`IsLocalRing.ResidueField 𝒪` is automatically finite. -/
theorem finite_residueField_of_isOpen_maximalIdeal {𝒪 : Type u} [CommRing 𝒪] [IsLocalRing 𝒪]
    [TopologicalSpace 𝒪] [IsTopologicalRing 𝒪] [CompactSpace 𝒪]
    (hopen : IsOpen ((IsLocalRing.maximalIdeal 𝒪 : Ideal 𝒪) : Set 𝒪)) :
    Finite (IsLocalRing.ResidueField 𝒪) := by
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun y : IsLocalRing.ResidueField 𝒪 ↦ { x : 𝒪 | IsLocalRing.residue 𝒪 x = y })
    (fun y ↦ isOpen_residue_preimage_singleton hopen y)
    (fun x _ ↦ Set.mem_iUnion.mpr ⟨IsLocalRing.residue 𝒪 x, rfl⟩)
  refine Set.finite_univ_iff.mp (s.finite_toSet.subset fun y _ ↦ ?_)
  obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective y
  have hy : IsLocalRing.residue 𝒪 x = y := hx
  obtain ⟨y', hy'⟩ := Set.mem_iUnion.mp (hs (Set.mem_univ x))
  obtain ⟨hy's, hx'⟩ := Set.mem_iUnion.mp hy'
  rw [← hy]
  exact hx' ▸ hy's

/-- Any predicate on the residue reduction `(residue 𝒪).mapMatrix M.1` defines an open (hence Borel
measurable) subset of `SymMatrix 𝒪 n` when `maximalIdeal 𝒪` is open. -/
theorem isOpen_symMatrix_residue_pred {𝒪 : Type u} [CommRing 𝒪] [IsLocalRing 𝒪]
    [TopologicalSpace 𝒪] [IsTopologicalRing 𝒪]
    (hopen : IsOpen ((IsLocalRing.maximalIdeal 𝒪 : Ideal 𝒪) : Set 𝒪)) {n : ℕ}
    (P : Matrix (Fin n) (Fin n) (IsLocalRing.ResidueField 𝒪) → Prop) :
    IsOpen { M : SymMatrix 𝒪 n | P ((IsLocalRing.residue 𝒪).mapMatrix M.1) } := by
  rw [isOpen_iff_forall_mem_open]
  intro M₀ hM₀
  let U : Set (SymMatrix 𝒪 n) :=
    ⋂ (i : Fin n) (j : Fin n),
      (fun M : SymMatrix 𝒪 n ↦ M.1 i j) ⁻¹'
        { x : 𝒪 | IsLocalRing.residue 𝒪 x = IsLocalRing.residue 𝒪 (M₀.1 i j) }
  have hU_open : IsOpen U := isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦
    (isOpen_residue_preimage_singleton hopen _).preimage
      (continuous_subtype_val.matrix_elem i j)
  refine ⟨U, fun M hM ↦ ?_, hU_open, by simp [U]⟩
  have heq : (IsLocalRing.residue 𝒪).mapMatrix M.1 = (IsLocalRing.residue 𝒪).mapMatrix M₀.1 := by
    ext i j
    exact Set.mem_iInter.mp (Set.mem_iInter.mp hM i) j
  rw [Set.mem_ofPred_eq, heq]
  exact hM₀

/-- Any predicate on the entrywise residue reduction `U.map (IsLocalRing.residue 𝒪)` defines an
open subset of `Matrix (Fin n) (Fin m) 𝒪` when `maximalIdeal 𝒪` is open. -/
theorem isOpen_matrix_residue_pred {𝒪 : Type u} [CommRing 𝒪] [IsLocalRing 𝒪]
    [TopologicalSpace 𝒪] [IsTopologicalRing 𝒪]
    (hopen : IsOpen ((IsLocalRing.maximalIdeal 𝒪 : Ideal 𝒪) : Set 𝒪)) {n m : ℕ}
    (P : Matrix (Fin n) (Fin m) (IsLocalRing.ResidueField 𝒪) → Prop) :
    IsOpen { U : Matrix (Fin n) (Fin m) 𝒪 | P (U.map (IsLocalRing.residue 𝒪)) } := by
  rw [isOpen_iff_forall_mem_open]
  intro U₀ hU₀
  let V : Set (Matrix (Fin n) (Fin m) 𝒪) :=
    ⋂ (i : Fin n) (j : Fin m),
      (fun U : Matrix (Fin n) (Fin m) 𝒪 ↦ U i j) ⁻¹'
        { x : 𝒪 | IsLocalRing.residue 𝒪 x = IsLocalRing.residue 𝒪 (U₀ i j) }
  have hV_open : IsOpen V := isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦
    (isOpen_residue_preimage_singleton hopen _).preimage (continuous_apply_apply i j)
  refine ⟨V, fun U hU ↦ ?_, hV_open, by simp [V]⟩
  have heq : U.map (IsLocalRing.residue 𝒪) = U₀.map (IsLocalRing.residue 𝒪) := by
    ext i j
    exact Set.mem_iInter.mp (Set.mem_iInter.mp hU i) j
  rw [Set.mem_ofPred_eq, heq]
  exact hU₀

/-! ### Finite-field residue rank distribution over a compact local ring -/

/-- Under `ringHaar 𝒪`, every fiber of `IsLocalRing.residue 𝒪` has measure `1 / #ResidueField 𝒪`.
-/
theorem ringHaar_residue_singleton {𝒪 : Type u} [CommRing 𝒪] [IsLocalRing 𝒪]
    [TopologicalSpace 𝒪] [IsTopologicalRing 𝒪] [CompactSpace 𝒪]
    [MeasurableSpace 𝒪] [BorelSpace 𝒪] [Fintype (IsLocalRing.ResidueField 𝒪)]
    (hopen : IsOpen ((IsLocalRing.maximalIdeal 𝒪 : Ideal 𝒪) : Set 𝒪))
    (y : IsLocalRing.ResidueField 𝒪) :
    ringHaar 𝒪 { x : 𝒪 | IsLocalRing.residue 𝒪 x = y } =
      1 / (Fintype.card (IsLocalRing.ResidueField 𝒪) : ℝ≥0∞) := by
  have h := haar_preimage_of_surjective_open_ker (ringHaar 𝒪)
    (IsLocalRing.residue 𝒪).toAddMonoidHom Ideal.Quotient.mk_surjective
    (isOpen_residue_preimage_singleton hopen 0) ({y} : Set (IsLocalRing.ResidueField 𝒪))
  simpa [Nat.card_eq_fintype_card] using h

/-- Uniform symmetric residue pushforward law on `symMatrixFinset (ResidueField 𝒪) n` under
`symMatrixMeasure (ringHaar 𝒪) n`. -/
theorem symMatrixMeasure_residue_pred {𝒪 : Type u} [CommRing 𝒪] [IsLocalRing 𝒪]
    [TopologicalSpace 𝒪] [IsTopologicalRing 𝒪] [CompactSpace 𝒪]
    [MeasurableSpace 𝒪] [BorelSpace 𝒪] [Fintype (IsLocalRing.ResidueField 𝒪)]
    (hopen : IsOpen ((IsLocalRing.maximalIdeal 𝒪 : Ideal 𝒪) : Set 𝒪)) (n : ℕ)
    (P : Matrix (Fin n) (Fin n) (IsLocalRing.ResidueField 𝒪) → Prop) :
    symMatrixMeasure (ringHaar 𝒪) n
        { M : SymMatrix 𝒪 n | P ((IsLocalRing.residue 𝒪).mapMatrix M.1) } =
      ((by classical exact ((symMatrixFinset (IsLocalRing.ResidueField 𝒪) n).filter P).card : ℕ) :
        ℝ≥0∞) / ((symMatrixFinset (IsLocalRing.ResidueField 𝒪) n).card : ℝ≥0∞) := by
  classical
  let F := IsLocalRing.ResidueField 𝒪
  let π := IsLocalRing.residue 𝒪
  have hcard : (symMatrixFinset F n).card = (Fintype.card F) ^ Fintype.card (UpperTriIdx n) := by
    let eSub : { A : Matrix (Fin n) (Fin n) F // A ∈ symMatrixFinset F n } ≃ SymMatrix F n :=
      { toFun := fun A ↦ ⟨A.1, (mem_symMatrixFinset.mp A.2)⟩
        invFun := fun A ↦ ⟨A.1, mem_symMatrixFinset.mpr A.2⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    rw [← Fintype.card_coe, Fintype.card_congr (eSub.trans (symUpperEquiv F n)), Fintype.card_fun]
  have hfiber : ∀ A ∈ symMatrixFinset F n,
      symMatrixMeasure (ringHaar 𝒪) n { M : SymMatrix 𝒪 n | π.mapMatrix M.1 = A } =
        1 / ((symMatrixFinset F n).card : ℝ≥0∞) := by
    intro A hA
    have hAsym : A.IsSymm := mem_symMatrixFinset.mp hA
    have hbox : { M : SymMatrix 𝒪 n | π.mapMatrix M.1 = A } =
        { M : SymMatrix 𝒪 n |
          ∀ p : UpperTriIdx n, M.1 p.1.1 p.1.2 ∈ { x : 𝒪 | π x = A p.1.1 p.1.2 } } := by
      ext M; simp only [Set.mem_ofPred_eq]
      refine ⟨fun h p ↦ by rw [← h]; rfl, fun h ↦ ?_⟩
      ext i j; simp only [RingHom.mapMatrix_apply, map_apply]
      by_cases hij : i ≤ j
      · exact h ⟨(i, j), hij⟩
      · have hji : j ≤ i := le_of_not_ge hij
        exact (congr_arg π (M.2.apply i j)).symm.trans
          ((h ⟨(j, i), hji⟩).trans (hAsym.apply i j))
    rw [hbox, symMatrixMeasure_upperTri_box (ringHaar 𝒪) n]
    have hprod : (∏ p : UpperTriIdx n, ringHaar 𝒪 { x : 𝒪 | π x = A p.1.1 p.1.2 }) =
        (1 / (Fintype.card F : ℝ≥0∞)) ^ Fintype.card (UpperTriIdx n) := by
      calc (∏ p : UpperTriIdx n, ringHaar 𝒪 { x : 𝒪 | π x = A p.1.1 p.1.2 })
          = ∏ _p : UpperTriIdx n, (1 / (Fintype.card F : ℝ≥0∞)) :=
            Finset.prod_congr rfl fun p _ ↦ ringHaar_residue_singleton hopen (A p.1.1 p.1.2)
        _ = (1 / (Fintype.card F : ℝ≥0∞)) ^ Fintype.card (UpperTriIdx n) := by simp
    rw [hprod, one_div, ← ENNReal.inv_pow, ← one_div, hcard]; norm_cast
  let SF := (symMatrixFinset F n).filter P
  have hunion : { M : SymMatrix 𝒪 n | P (π.mapMatrix M.1) } =
      ⋃ A ∈ SF, { M : SymMatrix 𝒪 n | π.mapMatrix M.1 = A } := by
    ext M; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop, SF, Finset.mem_filter,
      mem_symMatrixFinset]
    exact ⟨fun h ↦ ⟨π.mapMatrix M.1, ⟨M.2.map π, h⟩, rfl⟩, fun ⟨_, ⟨_, h⟩, hEq⟩ ↦ hEq.symm ▸ h⟩
  have hmeas_fib : ∀ A ∈ SF,
      MeasurableSet { M : SymMatrix 𝒪 n | π.mapMatrix M.1 = A } := fun A _ ↦ by
    have heq : { M : SymMatrix 𝒪 n | π.mapMatrix M.1 = A } =
        ⋂ (i : Fin n) (j : Fin n),
          (fun M : SymMatrix 𝒪 n ↦ M.1 i j) ⁻¹' { x : 𝒪 | π x = A i j } := by
      ext M; simp [← Matrix.ext_iff]
    rw [heq]
    exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
      (isOpen_residue_preimage_singleton hopen (A i j)).measurableSet.preimage
        (Matrix.measurable_apply.comp measurable_subtype_coe)
  have hdisj : Set.PairwiseDisjoint (SF : Set (Matrix (Fin n) (Fin n) F))
      (fun A ↦ { M : SymMatrix 𝒪 n | π.mapMatrix M.1 = A }) :=
    fun A _ B _ hne ↦ Set.disjoint_left.mpr fun M hMA hMB ↦ hne (hMA.symm.trans hMB)
  rw [hunion, measure_biUnion_finset hdisj hmeas_fib]
  calc (∑ A ∈ SF, symMatrixMeasure (ringHaar 𝒪) n { M : SymMatrix 𝒪 n | π.mapMatrix M.1 = A })
      = ∑ _A ∈ SF, (1 / ((symMatrixFinset F n).card : ℝ≥0∞)) :=
        Finset.sum_congr rfl fun A hA ↦ hfiber A (Finset.mem_of_mem_filter A hA)
    _ = (SF.card : ℝ≥0∞) / ((symMatrixFinset F n).card : ℝ≥0∞) := by
        rw [Finset.sum_const, nsmul_eq_mul, ← div_eq_mul_one_div]

/-- Exact residue rank probability under `symMatrixMeasure (ringHaar 𝒪) n`. -/
theorem symMatrixMeasure_real_residue_rank_eq {𝒪 : Type u} [CommRing 𝒪] [IsLocalRing 𝒪]
    [TopologicalSpace 𝒪] [IsTopologicalRing 𝒪] [CompactSpace 𝒪]
    [MeasurableSpace 𝒪] [BorelSpace 𝒪] [Fintype (IsLocalRing.ResidueField 𝒪)]
    (hopen : IsOpen ((IsLocalRing.maximalIdeal 𝒪 : Ideal 𝒪) : Set 𝒪)) (n r : ℕ) :
    (symMatrixMeasure (ringHaar 𝒪) n).real
        { M : SymMatrix 𝒪 n | ((IsLocalRing.residue 𝒪).mapMatrix M.1).rank = r } =
      unifSymRankProb (IsLocalRing.ResidueField 𝒪) n r := by
  classical
  rw [measureReal_def, symMatrixMeasure_residue_pred hopen n (fun A ↦ A.rank = r),
    ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast, unifSymRankProb_def]
  congr 3; ext; simp

/-- Non-asymptotic `3 / q^n` symmetric residue rank convergence bound over a compact topological
local ring `𝒪` with open maximal ideal and finite residue field. -/
theorem abs_symMatrixMeasure_residue_rank_sub_limit_le {𝒪 : Type u} [CommRing 𝒪] [IsLocalRing 𝒪]
    [TopologicalSpace 𝒪] [IsTopologicalRing 𝒪] [CompactSpace 𝒪]
    [MeasurableSpace 𝒪] [BorelSpace 𝒪] [Fintype (IsLocalRing.ResidueField 𝒪)]
    (hopen : IsOpen ((IsLocalRing.maximalIdeal 𝒪 : Ideal 𝒪) : Set 𝒪)) {n k : ℕ} (hk : k ≤ n) :
    |(symMatrixMeasure (ringHaar 𝒪) n).real
        { M : SymMatrix 𝒪 n | ((IsLocalRing.residue 𝒪).mapMatrix M.1).rank = n - k } -
      symRankLimitProb (Fintype.card (IsLocalRing.ResidueField 𝒪)) k| ≤
      3 / (Fintype.card (IsLocalRing.ResidueField 𝒪) : ℝ) ^ n := by
  rw [symMatrixMeasure_real_residue_rank_eq hopen n (n - k)]
  exact abs_unifSymRankProb_sub_symRankLimitProb_le (IsLocalRing.ResidueField 𝒪) hk

/-- Limiting symmetric residue rank distribution as `n → ∞` over a compact topological local ring
`𝒪` with open maximal ideal and finite residue field. -/
theorem tendsto_symMatrixMeasure_residue_rank {𝒪 : Type u} [CommRing 𝒪] [IsLocalRing 𝒪]
    [TopologicalSpace 𝒪] [IsTopologicalRing 𝒪] [CompactSpace 𝒪]
    [MeasurableSpace 𝒪] [BorelSpace 𝒪] [Fintype (IsLocalRing.ResidueField 𝒪)]
    (hopen : IsOpen ((IsLocalRing.maximalIdeal 𝒪 : Ideal 𝒪) : Set 𝒪)) (k : ℕ) :
    Filter.Tendsto
      (fun n ↦ (symMatrixMeasure (ringHaar 𝒪) n).real
        { M : SymMatrix 𝒪 n | ((IsLocalRing.residue 𝒪).mapMatrix M.1).rank = n - k })
      Filter.atTop (𝓝 (symRankLimitProb (Fintype.card (IsLocalRing.ResidueField 𝒪)) k)) := by
  simp_rw [symMatrixMeasure_real_residue_rank_eq hopen _ _]
  exact tendsto_unifSymRankProb (IsLocalRing.ResidueField 𝒪) k

/-- Uniform rectangular residue pushforward law under `rectMatrixMeasure (ringHaar 𝒪) n c`. -/
theorem rectMatrixMeasure_residue_pred {𝒪 : Type u} [CommRing 𝒪] [IsLocalRing 𝒪]
    [TopologicalSpace 𝒪] [IsTopologicalRing 𝒪] [CompactSpace 𝒪]
    [MeasurableSpace 𝒪] [BorelSpace 𝒪] [Fintype (IsLocalRing.ResidueField 𝒪)]
    (hopen : IsOpen ((IsLocalRing.maximalIdeal 𝒪 : Ideal 𝒪) : Set 𝒪)) (n c : ℕ)
    (P : Matrix (Fin n) (Fin c) (IsLocalRing.ResidueField 𝒪) → Prop) :
    rectMatrixMeasure (ringHaar 𝒪) n c
        { U : Matrix (Fin n) (Fin c) 𝒪 | P (U.map (IsLocalRing.residue 𝒪)) } =
      ((by classical exact
          ((Finset.univ : Finset (Matrix (Fin n) (Fin c) (IsLocalRing.ResidueField 𝒪))).filter
            P).card : ℕ) : ℝ≥0∞) /
        (Fintype.card (Matrix (Fin n) (Fin c) (IsLocalRing.ResidueField 𝒪)) : ℝ≥0∞) := by
  classical
  let F := IsLocalRing.ResidueField 𝒪
  let π := IsLocalRing.residue 𝒪
  have hcard : Fintype.card (Matrix (Fin n) (Fin c) F) = (Fintype.card F) ^ (n * c) := by
    change Fintype.card (Fin n → Fin c → F) = (Fintype.card F) ^ (n * c)
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← pow_mul, mul_comm]
  have hfiber : ∀ B : Matrix (Fin n) (Fin c) F,
      rectMatrixMeasure (ringHaar 𝒪) n c { U : Matrix (Fin n) (Fin c) 𝒪 | U.map π = B } =
        1 / (Fintype.card (Matrix (Fin n) (Fin c) F) : ℝ≥0∞) := by
    intro B
    have hbox : { U : Matrix (Fin n) (Fin c) 𝒪 | U.map π = B } =
        { U : Matrix (Fin n) (Fin c) 𝒪 | ∀ i j, U i j ∈ { x : 𝒪 | π x = B i j } } := by
      ext U; simp [← Matrix.ext_iff]
    rw [hbox, rectMatrixMeasure_box (ringHaar 𝒪) n c]
    have hprod : (∏ i : Fin n, ∏ j : Fin c, ringHaar 𝒪 { x : 𝒪 | π x = B i j }) =
        (1 / (Fintype.card F : ℝ≥0∞)) ^ (n * c) := by
      calc (∏ i : Fin n, ∏ j : Fin c, ringHaar 𝒪 { x : 𝒪 | π x = B i j })
          = ∏ _i : Fin n, ∏ _j : Fin c, (1 / (Fintype.card F : ℝ≥0∞)) :=
            Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦
              ringHaar_residue_singleton hopen (B i j)
        _ = (1 / (Fintype.card F : ℝ≥0∞)) ^ (n * c) := by simp [← pow_mul, mul_comm]
    rw [hprod, one_div, ← ENNReal.inv_pow, ← one_div, hcard]; norm_cast
  let SF := (Finset.univ : Finset (Matrix (Fin n) (Fin c) F)).filter P
  have hunion : { U : Matrix (Fin n) (Fin c) 𝒪 | P (U.map π) } =
      ⋃ B ∈ SF, { U : Matrix (Fin n) (Fin c) 𝒪 | U.map π = B } := by
    ext U; simp [SF]
  have hmeas_fib : ∀ B ∈ SF,
      MeasurableSet { U : Matrix (Fin n) (Fin c) 𝒪 | U.map π = B } := fun B _ ↦ by
    have heq : { U : Matrix (Fin n) (Fin c) 𝒪 | U.map π = B } =
        ⋂ (i : Fin n) (j : Fin c),
          (fun U : Matrix (Fin n) (Fin c) 𝒪 ↦ U i j) ⁻¹' { x : 𝒪 | π x = B i j } := by
      ext U; simp [← Matrix.ext_iff]
    rw [heq]
    exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
      (isOpen_residue_preimage_singleton hopen (B i j)).measurableSet.preimage
        Matrix.measurable_apply
  have hdisj : Set.PairwiseDisjoint (SF : Set (Matrix (Fin n) (Fin c) F))
      (fun B ↦ { U : Matrix (Fin n) (Fin c) 𝒪 | U.map π = B }) :=
    fun A _ B _ hne ↦ Set.disjoint_left.mpr fun U hUA hUB ↦ hne (hUA.symm.trans hUB)
  rw [hunion, measure_biUnion_finset hdisj hmeas_fib]
  calc (∑ B ∈ SF, rectMatrixMeasure (ringHaar 𝒪) n c { U | U.map π = B })
      = ∑ _B ∈ SF, (1 / (Fintype.card (Matrix (Fin n) (Fin c) F) : ℝ≥0∞)) :=
        Finset.sum_congr rfl fun B _ ↦ hfiber B
    _ = (SF.card : ℝ≥0∞) / (Fintype.card (Matrix (Fin n) (Fin c) F) : ℝ≥0∞) := by
        rw [Finset.sum_const, nsmul_eq_mul, ← div_eq_mul_one_div]

/-- Exact residue rank probability under `rectMatrixMeasure (ringHaar 𝒪) n (n + m)`. -/
theorem rectMatrixMeasure_real_residue_rank_eq {𝒪 : Type u} [CommRing 𝒪] [IsLocalRing 𝒪]
    [TopologicalSpace 𝒪] [IsTopologicalRing 𝒪] [CompactSpace 𝒪]
    [MeasurableSpace 𝒪] [BorelSpace 𝒪] [Fintype (IsLocalRing.ResidueField 𝒪)]
    (hopen : IsOpen ((IsLocalRing.maximalIdeal 𝒪 : Ideal 𝒪) : Set 𝒪)) (n m r : ℕ) :
    (rectMatrixMeasure (ringHaar 𝒪) n (n + m)).real
        { U : Matrix (Fin n) (Fin (n + m)) 𝒪 | (U.map (IsLocalRing.residue 𝒪)).rank = r } =
      unifRectRankProb (IsLocalRing.ResidueField 𝒪) n m r := by
  classical
  rw [measureReal_def, rectMatrixMeasure_residue_pred hopen n (n + m) (fun B ↦ B.rank = r),
    ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast, unifRectRankProb_def]
  congr 3; ext; simp

/-- Non-asymptotic `3 / q^n` rectangular residue rank convergence bound over a compact topological
local ring `𝒪` with open maximal ideal and finite residue field. -/
theorem abs_rectMatrixMeasure_residue_rank_sub_limit_le {𝒪 : Type u} [CommRing 𝒪] [IsLocalRing 𝒪]
    [TopologicalSpace 𝒪] [IsTopologicalRing 𝒪] [CompactSpace 𝒪]
    [MeasurableSpace 𝒪] [BorelSpace 𝒪] [Fintype (IsLocalRing.ResidueField 𝒪)]
    (hopen : IsOpen ((IsLocalRing.maximalIdeal 𝒪 : Ideal 𝒪) : Set 𝒪)) (m : ℕ) {n k : ℕ}
    (hk : k ≤ n) :
    |(rectMatrixMeasure (ringHaar 𝒪) n (n + m)).real
        { U : Matrix (Fin n) (Fin (n + m)) 𝒪 |
          (U.map (IsLocalRing.residue 𝒪)).rank = n - k } -
      rectRankLimitProb (Fintype.card (IsLocalRing.ResidueField 𝒪)) m k| ≤
      3 / (Fintype.card (IsLocalRing.ResidueField 𝒪) : ℝ) ^ n := by
  rw [rectMatrixMeasure_real_residue_rank_eq hopen n m (n - k)]
  exact abs_unifRectRankProb_sub_rectRankLimitProb_le (IsLocalRing.ResidueField 𝒪) m hk

/-- Limiting rectangular residue rank distribution as `n → ∞` over a compact topological local ring
`𝒪` with open maximal ideal and finite residue field. -/
theorem tendsto_rectMatrixMeasure_residue_rank {𝒪 : Type u} [CommRing 𝒪] [IsLocalRing 𝒪]
    [TopologicalSpace 𝒪] [IsTopologicalRing 𝒪] [CompactSpace 𝒪]
    [MeasurableSpace 𝒪] [BorelSpace 𝒪] [Fintype (IsLocalRing.ResidueField 𝒪)]
    (hopen : IsOpen ((IsLocalRing.maximalIdeal 𝒪 : Ideal 𝒪) : Set 𝒪)) (m k : ℕ) :
    Filter.Tendsto
      (fun n ↦ (rectMatrixMeasure (ringHaar 𝒪) n (n + m)).real
        { U : Matrix (Fin n) (Fin (n + m)) 𝒪 |
          (U.map (IsLocalRing.residue 𝒪)).rank = n - k })
      Filter.atTop (𝓝 (rectRankLimitProb (Fintype.card (IsLocalRing.ResidueField 𝒪)) m k)) := by
  simp_rw [rectMatrixMeasure_real_residue_rank_eq hopen _ m _]
  exact tendsto_unifRectRankProb (IsLocalRing.ResidueField 𝒪) m k

/-! ### Block-diagonal decompositions over a local ring -/

/-- Order-preserving index equivalence `Fin n ≃ Fin (n - k) ⊕ Fin k` for `k ≤ n`. -/
@[expose] def splitBlockEquiv {n k : ℕ} (hk : k ≤ n) : Fin n ≃ Fin (n - k) ⊕ Fin k :=
  (finCongr (Nat.sub_add_cancel hk).symm).trans finSumFinEquiv.symm

theorem splitBlockEquiv_def {n k : ℕ} (hk : k ≤ n) :
    splitBlockEquiv hk = (finCongr (Nat.sub_add_cancel hk).symm).trans finSumFinEquiv.symm := rfl

private lemma isUnit_iff_residue_ne_zero {𝒪 : Type u} [CommRing 𝒪] [IsLocalRing 𝒪] {x : 𝒪} :
    IsUnit x ↔ IsLocalRing.residue 𝒪 x ≠ 0 := by
  rw [← IsLocalRing.notMem_maximalIdeal]
  exact not_congr Ideal.Quotient.eq_zero_iff_mem.symm

/-- Over a commutative local ring `𝒪`, a square matrix `A` has unit determinant if and only if its
residue reduction `(IsLocalRing.residue 𝒪).mapMatrix A` has unit determinant. -/
theorem isUnit_det_iff_residue_mapMatrix {𝒪 : Type u} [CommRing 𝒪] [IsLocalRing 𝒪]
    {m : ℕ} (A : Matrix (Fin m) (Fin m) 𝒪) :
    IsUnit A.det ↔ IsUnit ((IsLocalRing.residue 𝒪).mapMatrix A).det := by
  rw [isUnit_iff_residue_ne_zero, ← RingHom.map_det, isUnit_iff_ne_zero]

/-- Lower block-triangular unitriangular matrix clearing a `(2, 1)` off-diagonal block `B₂₁`
against an invertible `(1, 1)` block `Q₁`. -/
noncomputable def schurClearLeft {R : Type u} [CommRing R] {r k : ℕ}
    (Q₁ : Matrix (Fin r) (Fin r) R) (B₂₁ : Matrix (Fin k) (Fin r) R) :
    Matrix (Fin r ⊕ Fin k) (Fin r ⊕ Fin k) R :=
  Matrix.fromBlocks 1 0 (-(B₂₁ * Q₁⁻¹)) 1

theorem schurClearLeft_def {R : Type u} [CommRing R] {r k : ℕ}
    (Q₁ : Matrix (Fin r) (Fin r) R) (B₂₁ : Matrix (Fin k) (Fin r) R) :
    schurClearLeft Q₁ B₂₁ = Matrix.fromBlocks 1 0 (-(B₂₁ * Q₁⁻¹)) 1 := by rfl

/-- Upper block-triangular unitriangular matrix clearing a `(1, 2)` off-diagonal block `B₁₂`
against an invertible `(1, 1)` block `Q₁`. -/
noncomputable def schurClearRight {R : Type u} [CommRing R] {r k : ℕ}
    (Q₁ : Matrix (Fin r) (Fin r) R) (B₁₂ : Matrix (Fin r) (Fin k) R) :
    Matrix (Fin r ⊕ Fin k) (Fin r ⊕ Fin k) R :=
  Matrix.fromBlocks 1 (-(Q₁⁻¹ * B₁₂)) 0 1

theorem schurClearRight_def {R : Type u} [CommRing R] {r k : ℕ}
    (Q₁ : Matrix (Fin r) (Fin r) R) (B₁₂ : Matrix (Fin r) (Fin k) R) :
    schurClearRight Q₁ B₁₂ = Matrix.fromBlocks 1 (-(Q₁⁻¹ * B₁₂)) 0 1 := by rfl

/-- Unit determinant of `schurClearLeft Q₁ B₂₁`. -/
theorem isUnit_det_schurClearLeft {R : Type u} [CommRing R] {r k : ℕ}
    (Q₁ : Matrix (Fin r) (Fin r) R) (B₂₁ : Matrix (Fin k) (Fin r) R) :
    IsUnit (schurClearLeft Q₁ B₂₁).det := by
  rw [schurClearLeft, det_fromBlocks_zero₁₂, det_one, det_one, mul_one]; exact isUnit_one

/-- Unit determinant of `schurClearRight Q₁ B₁₂`. -/
theorem isUnit_det_schurClearRight {R : Type u} [CommRing R] {r k : ℕ}
    (Q₁ : Matrix (Fin r) (Fin r) R) (B₁₂ : Matrix (Fin r) (Fin k) R) :
    IsUnit (schurClearRight Q₁ B₁₂).det := by
  rw [schurClearRight, det_fromBlocks_zero₂₁, det_one, det_one, mul_one]; exact isUnit_one

/-- For symmetric `Q₁`, the transpose of `schurClearRight Q₁ B₁₂` equals `schurClearLeft Q₁ B₁₂ᵀ`.
-/
theorem transpose_schurClearRight_of_isSymm {R : Type u} [CommRing R] {r k : ℕ}
    {Q₁ : Matrix (Fin r) (Fin r) R} (hQ₁ : Q₁.IsSymm) (B₁₂ : Matrix (Fin r) (Fin k) R) :
    (schurClearRight Q₁ B₁₂)ᵀ = schurClearLeft Q₁ B₁₂ᵀ := by
  have hQinv : (Q₁⁻¹)ᵀ = Q₁⁻¹ := by rw [Matrix.transpose_nonsing_inv, hQ₁.eq]
  simp [schurClearRight, schurClearLeft, fromBlocks_transpose, transpose_mul, hQinv]

/-- Schur-complement block diagonalization identity clearing off-diagonal blocks `(B₁₂, B₂₁)` when
`IsUnit Q₁.det`. -/
theorem schurClear_mul {R : Type u} [CommRing R] {r k : ℕ}
    {Q₁ : Matrix (Fin r) (Fin r) R} (hQ₁ : IsUnit Q₁.det)
    (B₁₂ : Matrix (Fin r) (Fin k) R) (B₂₁ : Matrix (Fin k) (Fin r) R)
    (B₂₂ : Matrix (Fin k) (Fin k) R) :
    schurClearLeft Q₁ B₂₁ * Matrix.fromBlocks Q₁ B₁₂ B₂₁ B₂₂ * schurClearRight Q₁ B₁₂ =
      Matrix.fromBlocks Q₁ 0 0 (B₂₂ - B₂₁ * Q₁⁻¹ * B₁₂) := by
  have h12 : Q₁ * (-(Q₁⁻¹ * B₁₂)) + B₁₂ = 0 := by
    rw [Matrix.mul_neg, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv Q₁ hQ₁, Matrix.one_mul,
      neg_add_cancel]
  have h21 : -(B₂₁ * Q₁⁻¹) * Q₁ + B₂₁ = 0 := by
    rw [Matrix.neg_mul, Matrix.mul_assoc, Matrix.nonsing_inv_mul Q₁ hQ₁, Matrix.mul_one,
      neg_add_cancel]
  simp only [schurClearLeft, schurClearRight, fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one,
    Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, h12, h21]
  congr 1
  rw [Matrix.neg_mul]; abel

private lemma rank_fromBlocks_diag_field {F : Type*} [Field F] {r k : ℕ}
    (A : Matrix (Fin r) (Fin r) F) (D : Matrix (Fin k) (Fin k) F) :
    (Matrix.fromBlocks A 0 0 D).rank = A.rank + D.rank := by
  let eOut : (Fin r ⊕ Fin k → F) ≃ₗ[F] (Fin r → F) × (Fin k → F) :=
    LinearEquiv.sumArrowLequivProdArrow (Fin r) (Fin k) F F
  have hrange : Submodule.map eOut.toLinearMap
      (LinearMap.range (Matrix.fromBlocks A 0 0 D).mulVecLin) =
      (LinearMap.range A.mulVecLin).prod (LinearMap.range D.mulVecLin) := by
    ext ⟨y₁, y₂⟩
    simp only [Submodule.mem_map, LinearMap.mem_range, mulVecLin_apply, Submodule.mem_prod,
      LinearEquiv.coe_coe]
    refine ⟨?_, ?_⟩
    · rintro ⟨z, ⟨x, rfl⟩, hxy⟩
      refine ⟨⟨x ∘ Sum.inl, ?_⟩, ⟨x ∘ Sum.inr, ?_⟩⟩
      · have h1 := congr_arg Prod.fst hxy
        ext i; simpa [eOut, fromBlocks_mulVec] using congr_fun h1 i
      · have h2 := congr_arg Prod.snd hxy
        ext j; simpa [eOut, fromBlocks_mulVec] using congr_fun h2 j
    · rintro ⟨⟨x₁, rfl⟩, ⟨x₂, rfl⟩⟩
      exact ⟨Sum.elim (A *ᵥ x₁) (D *ᵥ x₂), ⟨Sum.elim x₁ x₂, by simp [fromBlocks_mulVec]⟩,
        by ext i <;> simp [eOut]⟩
  rw [Matrix.rank, Matrix.rank, Matrix.rank, ← LinearEquiv.finrank_map_eq eOut, hrange,
    (Submodule.prodEquiv _ _).finrank_eq, Module.finrank_prod]

/-- Every corank-`k` symmetric residue event (`k ≤ n`) has strictly positive Haar probability over a
compact topological local ring `𝒪` with open maximal ideal. -/
theorem symMatrixMeasure_residue_rank_ne_zero {𝒪 : Type u} [CommRing 𝒪] [IsLocalRing 𝒪]
    [TopologicalSpace 𝒪] [IsTopologicalRing 𝒪] [CompactSpace 𝒪]
    [MeasurableSpace 𝒪] [BorelSpace 𝒪]
    (hopen : IsOpen ((IsLocalRing.maximalIdeal 𝒪 : Ideal 𝒪) : Set 𝒪)) {n k : ℕ} (hk : k ≤ n) :
    symMatrixMeasure (ringHaar 𝒪) n
        { M : SymMatrix 𝒪 n | ((IsLocalRing.residue 𝒪).mapMatrix M.1).rank = n - k } ≠ 0 := by
  classical
  have hfin : Finite (IsLocalRing.ResidueField 𝒪) :=
    finite_residueField_of_isOpen_maximalIdeal hopen
  let _ : Fintype (IsLocalRing.ResidueField 𝒪) := Fintype.ofFinite _
  let F := IsLocalRing.ResidueField 𝒪
  let A₀ : Matrix (Fin n) (Fin n) F :=
    (Matrix.fromBlocks (1 : Matrix (Fin (n - k)) (Fin (n - k)) F) 0 0
      (0 : Matrix (Fin k) (Fin k) F)).submatrix (splitBlockEquiv hk) (splitBlockEquiv hk)
  have hA₀_symm : A₀.IsSymm := by
    have hfb : (Matrix.fromBlocks (1 : Matrix (Fin (n - k)) (Fin (n - k)) F) 0 0
        (0 : Matrix (Fin k) (Fin k) F)).IsSymm :=
      isSymm_fromBlocks_iff.mpr ⟨isSymm_one, rfl, transpose_zero, isSymm_zero⟩
    rw [Matrix.IsSymm]; ext i j; exact hfb.apply _ _
  have hA₀_rk : A₀.rank = n - k := by
    rw [Matrix.rank_submatrix, rank_fromBlocks_diag_field, Matrix.rank_one, Fintype.card_fin,
      Matrix.rank_zero, add_zero]
  rw [symMatrixMeasure_residue_pred hopen n (fun A ↦ A.rank = n - k), ENNReal.div_ne_zero]
  refine ⟨?_, ENNReal.natCast_ne_top _⟩
  rw [Nat.cast_ne_zero, Finset.card_ne_zero]
  refine ⟨A₀, ?_⟩
  simp [mem_symMatrixFinset, hA₀_symm, hA₀_rk]

/-- Every corank-`k` square residue event (`k ≤ n`) has strictly positive Haar probability over a
compact topological local ring `𝒪` with open maximal ideal. -/
theorem rectMatrixMeasure_residue_rank_ne_zero {𝒪 : Type u} [CommRing 𝒪] [IsLocalRing 𝒪]
    [TopologicalSpace 𝒪] [IsTopologicalRing 𝒪] [CompactSpace 𝒪]
    [MeasurableSpace 𝒪] [BorelSpace 𝒪]
    (hopen : IsOpen ((IsLocalRing.maximalIdeal 𝒪 : Ideal 𝒪) : Set 𝒪)) {n k : ℕ} (hk : k ≤ n) :
    rectMatrixMeasure (ringHaar 𝒪) n n
        { M : Matrix (Fin n) (Fin n) 𝒪 | ((IsLocalRing.residue 𝒪).mapMatrix M).rank = n - k } ≠
      0 := by
  classical
  have hfin : Finite (IsLocalRing.ResidueField 𝒪) :=
    finite_residueField_of_isOpen_maximalIdeal hopen
  let _ : Fintype (IsLocalRing.ResidueField 𝒪) := Fintype.ofFinite _
  let F := IsLocalRing.ResidueField 𝒪
  let A₀ : Matrix (Fin n) (Fin n) F :=
    (Matrix.fromBlocks (1 : Matrix (Fin (n - k)) (Fin (n - k)) F) 0 0
      (0 : Matrix (Fin k) (Fin k) F)).submatrix (splitBlockEquiv hk) (splitBlockEquiv hk)
  have hA₀_rk : A₀.rank = n - k := by
    rw [Matrix.rank_submatrix, rank_fromBlocks_diag_field, Matrix.rank_one, Fintype.card_fin,
      Matrix.rank_zero, add_zero]
  have heq : { M : Matrix (Fin n) (Fin n) 𝒪 |
        ((IsLocalRing.residue 𝒪).mapMatrix M).rank = n - k } =
      { M : Matrix (Fin n) (Fin n) 𝒪 | (M.map (IsLocalRing.residue 𝒪)).rank = n - k } := by
    ext M; simp [RingHom.mapMatrix_apply]
  rw [heq, rectMatrixMeasure_residue_pred hopen n n (fun B ↦ B.rank = n - k), ENNReal.div_ne_zero]
  refine ⟨?_, ENNReal.natCast_ne_top _⟩
  rw [Nat.cast_ne_zero, Finset.card_ne_zero]
  refine ⟨A₀, ?_⟩
  simp [hA₀_rk]

private def permMat {F : Type*} [CommRing F] {n : ℕ} (τ : Fin n ≃ Fin n) :
    Matrix (Fin n) (Fin n) F :=
  (1 : Matrix (Fin n) (Fin n) F).submatrix τ.symm id

private lemma permMat_isUnit_det {F : Type*} [CommRing F] {n : ℕ} (τ : Fin n ≃ Fin n) :
    IsUnit (permMat (F := F) τ).det := by
  let P : Matrix (Fin n) (Fin n) F := permMat τ
  have hmul : P * Pᵀ = 1 := by
    ext i j
    simp only [P, permMat, Matrix.mul_apply, transpose_apply, submatrix_apply, id_eq,
      Matrix.one_apply]
    rw [Finset.sum_eq_single (τ.symm i) (fun b _ hbi ↦ by simp [hbi.symm]) (by simp)]
    simp [τ.symm.injective.eq_iff, eq_comm]
  exact IsUnit.of_mul_eq_one Pᵀ.det (by rw [← det_mul, hmul, det_one])

private lemma permMat_conj {F : Type*} [CommRing F] {n : ℕ} (τ : Fin n ≃ Fin n)
    (A : Matrix (Fin n) (Fin n) F) :
    (permMat (F := F) τ)ᵀ * A * permMat (F := F) τ = A.submatrix τ τ := by
  ext i j
  simp only [permMat, Matrix.mul_apply, transpose_apply, submatrix_apply, id_eq, Matrix.one_apply]
  have h1 : (∑ b : Fin n, (∑ a : Fin n, (if τ.symm a = i then 1 else 0) * A a b) *
      (if τ.symm b = j then 1 else 0)) =
      (∑ b : Fin n, if b = τ j then ∑ a : Fin n, (if a = τ i then A a b else 0)
        else 0) := by
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases hbj : b = τ j
    · subst hbj; simp only [Equiv.symm_apply_apply, ↓reduceIte, mul_one]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      by_cases hai : a = τ i
      · subst hai; simp
      · have hne : τ.symm a ≠ i := fun h ↦ hai (by simpa using congr_arg τ h)
        simp [hai, hne]
    · have hne : τ.symm b ≠ j := fun h ↦ hbj (by simpa using congr_arg τ h)
      simp [hbj, hne]
  rw [h1]; simp

/-- Reindexing square matrices along an equivalence `e : Fin n ≃ α` commutes with multiplication. -/
theorem submatrix_mul_equiv {R : Type*} [CommRing R] {n : ℕ} {α : Type*} [Fintype α]
    (e : Fin n ≃ α) (X Y : Matrix α α R) :
    X.submatrix e e * Y.submatrix e e = (X * Y).submatrix e e := by
  ext i j; simp only [submatrix_apply, Matrix.mul_apply]
  exact e.sum_comp fun x ↦ X (e i) x * Y x (e j)

/-- Block-diagonal congruence decomposition over a commutative local ring `𝒪`: for any symmetric
`M : Matrix (Fin n) (Fin n) 𝒪` and `k ≤ n`, the residue reduction `(residue 𝒪).mapMatrix M` has
rank `n - k` if and only if there exist `G ∈ GL_n(𝒪)`, symmetric `Q ∈ GL_{n - k}(𝒪)`, and
symmetric `K : Matrix (Fin k) (Fin k) 𝒪` with entries in `maximalIdeal 𝒪` such that `Gᵀ M G` is
the reindexed block-diagonal matrix `diag(Q, K)`. -/
theorem rank_residue_mapMatrix_eq_iff_exists_congruence {𝒪 : Type u} [CommRing 𝒪] [IsLocalRing 𝒪]
    {n k : ℕ} (hk : k ≤ n) {M : Matrix (Fin n) (Fin n) 𝒪} (hM : M.IsSymm) :
    ((IsLocalRing.residue 𝒪).mapMatrix M).rank = n - k ↔
      ∃ (G : Matrix.GeneralLinearGroup (Fin n) 𝒪)
        (Q : Matrix.GeneralLinearGroup (Fin (n - k)) 𝒪)
        (K : Matrix (Fin k) (Fin k) 𝒪),
        Q.1.IsSymm ∧ K.IsSymm ∧ (∀ i j, K i j ∈ IsLocalRing.maximalIdeal 𝒪) ∧
        G.1ᵀ * M * G.1 =
          (Matrix.fromBlocks Q.1 0 0 K).submatrix (splitBlockEquiv hk) (splitBlockEquiv hk) := by
  let π := IsLocalRing.residue 𝒪
  let e := splitBlockEquiv hk
  refine ⟨fun hr ↦ ?_, ?_⟩
  · set Mbar := π.mapMatrix M
    obtain ⟨Gbar₀, Qbar₀, e₀, _, hGbar₀⟩ :=
      exists_isSymm_congruence_fromBlocks Mbar (hM.map π)
    have hsub_rk : n - Mbar.rank = k := by omega
    let eCast : Fin Mbar.rank ⊕ Fin (n - Mbar.rank) ≃ Fin (n - k) ⊕ Fin k :=
      (finCongr hr).sumCongr (finCongr hsub_rk)
    let τ : Fin n ≃ Fin n := e.trans (eCast.symm.trans e₀.symm)
    let Pbar : Matrix (Fin n) (Fin n) (IsLocalRing.ResidueField 𝒪) := permMat τ
    have hPbar_det : IsUnit Pbar.det := permMat_isUnit_det τ
    let Gbar₁ : Matrix (Fin n) (Fin n) (IsLocalRing.ResidueField 𝒪) := Gbar₀.1 * Pbar
    have hGbar₁_det : IsUnit Gbar₁.det := by
      rw [det_mul]; exact ((Matrix.isUnit_iff_isUnit_det _).mp Gbar₀.isUnit).mul hPbar_det
    let Qbar₁ : Matrix (Fin (n - k)) (Fin (n - k)) (IsLocalRing.ResidueField 𝒪) :=
      Qbar₀.1.submatrix (finCongr hr).symm (finCongr hr).symm
    have hQbar₁_det : IsUnit Qbar₁.det := by
      simpa [Qbar₁] using (Matrix.isUnit_iff_isUnit_det _).mp Qbar₀.isUnit
    have hGbar₁_eq : Gbar₁ᵀ * Mbar * Gbar₁ = (Matrix.fromBlocks Qbar₁ 0 0 0).submatrix e e := by
      calc Gbar₁ᵀ * Mbar * Gbar₁ = Pbarᵀ * (Gbar₀.1ᵀ * Mbar * Gbar₀.1) * Pbar := by
            simp [Gbar₁, transpose_mul, Matrix.mul_assoc]
        _ = ((Matrix.fromBlocks Qbar₀.1 0 0 0).submatrix e₀ e₀).submatrix τ τ := by
            rw [hGbar₀]; exact permMat_conj τ _
        _ = (Matrix.fromBlocks Qbar₁ 0 0 0).submatrix e e := by
            ext i j; simp only [submatrix_apply, τ, Equiv.trans_apply, Equiv.apply_symm_apply]
            rcases e i with i₁ | i₂ <;> rcases e j with j₁ | j₂ <;> simp [eCast, Qbar₁]
    let G₀mat : Matrix (Fin n) (Fin n) 𝒪 :=
      Matrix.of fun i j ↦ Classical.choose (Ideal.Quotient.mk_surjective (Gbar₁ i j))
    have hG₀_map : π.mapMatrix G₀mat = Gbar₁ := by
      ext i j; exact Classical.choose_spec (Ideal.Quotient.mk_surjective (Gbar₁ i j))
    have hG₀_det : IsUnit G₀mat.det :=
      (isUnit_det_iff_residue_mapMatrix G₀mat).mpr (hG₀_map.symm ▸ hGbar₁_det)
    let B : Matrix (Fin (n - k) ⊕ Fin k) (Fin (n - k) ⊕ Fin k) 𝒪 :=
      (G₀matᵀ * M * G₀mat).submatrix e.symm e.symm
    have hB_symm : B.IsSymm := by
      rw [Matrix.IsSymm]; ext x y; simp only [B, transpose_apply, submatrix_apply]
      have hGMG : (G₀matᵀ * M * G₀mat).IsSymm := by
        rw [Matrix.IsSymm, transpose_mul, transpose_mul, transpose_transpose, hM.eq,
          Matrix.mul_assoc]
      exact hGMG.apply _ _
    have hB_blocks := isSymm_fromBlocks_iff.mp (B.fromBlocks_toBlocks ▸ hB_symm)
    let Q₁ := B.toBlocks₁₁; let D₁₂ := B.toBlocks₁₂; let D₂₂ := B.toBlocks₂₂
    have hB_eq : B = Matrix.fromBlocks Q₁ D₁₂ D₁₂ᵀ D₂₂ := by
      conv_lhs => rw [← B.fromBlocks_toBlocks]
      rw [hB_blocks.2.1]
    have hB_map : π.mapMatrix B = Matrix.fromBlocks Qbar₁ 0 0 0 := by
      have h1 : π.mapMatrix (G₀matᵀ * M * G₀mat) = Gbar₁ᵀ * Mbar * Gbar₁ := by
        simp only [RingHom.mapMatrix_apply, Matrix.map_mul]
        change (π.mapMatrix G₀mat)ᵀ * π.mapMatrix M * π.mapMatrix G₀mat = _
        rw [hG₀_map]
      ext x y
      have h2 := congr_fun (congr_fun h1 (e.symm x)) (e.symm y)
      rw [hGbar₁_eq] at h2
      simpa [B] using h2
    have hQ₁_map : π.mapMatrix Q₁ = Qbar₁ := by
      ext i j; exact congr_fun (congr_fun hB_map (Sum.inl i)) (Sum.inl j)
    have hQ₁_det : IsUnit Q₁.det :=
      (isUnit_det_iff_residue_mapMatrix Q₁).mpr (hQ₁_map.symm ▸ hQbar₁_det)
    have hD₁₂_mem : ∀ i j, D₁₂ i j ∈ IsLocalRing.maximalIdeal 𝒪 := fun i j ↦
      Ideal.Quotient.eq_zero_iff_mem.mp (congr_fun (congr_fun hB_map (Sum.inl i)) (Sum.inr j))
    have hD₂₂_mem : ∀ i j, D₂₂ i j ∈ IsLocalRing.maximalIdeal 𝒪 := fun i j ↦
      Ideal.Quotient.eq_zero_iff_mem.mp (congr_fun (congr_fun hB_map (Sum.inr i)) (Sum.inr j))
    let G₁mat : Matrix (Fin n) (Fin n) 𝒪 := (schurClearRight Q₁ D₁₂).submatrix e e
    have hG₁_det : IsUnit G₁mat.det := by
      simpa [G₁mat, det_submatrix_equiv_self] using isUnit_det_schurClearRight Q₁ D₁₂
    let G : Matrix.GeneralLinearGroup (Fin n) 𝒪 :=
      Matrix.GeneralLinearGroup.mk'' (G₀mat * G₁mat) (by rw [det_mul]; exact hG₀_det.mul hG₁_det)
    let Q : Matrix.GeneralLinearGroup (Fin (n - k)) 𝒪 :=
      Matrix.GeneralLinearGroup.mk'' Q₁ hQ₁_det
    let K : Matrix (Fin k) (Fin k) 𝒪 := D₂₂ - D₁₂ᵀ * Q₁⁻¹ * D₁₂
    have hK_symm : K.IsSymm := by
      have hQinv : (Q₁⁻¹)ᵀ = Q₁⁻¹ := by rw [Matrix.transpose_nonsing_inv, hB_blocks.1.eq]
      rw [Matrix.IsSymm]; dsimp only [K]
      rw [transpose_sub, hB_blocks.2.2.2.eq, transpose_mul, transpose_mul, transpose_transpose,
        hQinv, Matrix.mul_assoc]
    have hK_mem : ∀ i j, K i j ∈ IsLocalRing.maximalIdeal 𝒪 := fun i j ↦ by
      refine (IsLocalRing.maximalIdeal 𝒪).sub_mem (hD₂₂_mem i j) ?_
      simp only [Matrix.mul_apply, transpose_apply]
      refine (IsLocalRing.maximalIdeal 𝒪).sum_mem fun a _ ↦ ?_
      exact (IsLocalRing.maximalIdeal 𝒪).mul_mem_left _ (hD₁₂_mem a j)
    refine ⟨G, Q, K, hB_blocks.1, hK_symm, hK_mem, ?_⟩
    have hB_sub : G₀matᵀ * M * G₀mat = B.submatrix e e := by ext i j; simp [B]
    have hG₁T : G₁matᵀ = (schurClearLeft Q₁ D₁₂ᵀ).submatrix e e := by
      have ht := transpose_schurClearRight_of_isSymm hB_blocks.1 D₁₂
      ext i j
      change (schurClearRight Q₁ D₁₂) (e j) (e i) = schurClearLeft Q₁ D₁₂ᵀ (e i) (e j)
      exact congr_fun (congr_fun ht (e i)) (e j)
    change (G₀mat * G₁mat)ᵀ * M * (G₀mat * G₁mat) = (Matrix.fromBlocks Q₁ 0 0 K).submatrix e e
    calc (G₀mat * G₁mat)ᵀ * M * (G₀mat * G₁mat)
        = G₁matᵀ * (G₀matᵀ * M * G₀mat) * G₁mat := by simp [transpose_mul, Matrix.mul_assoc]
      _ = (schurClearLeft Q₁ D₁₂ᵀ * B * schurClearRight Q₁ D₁₂).submatrix e e := by
            rw [hG₁T, hB_sub, submatrix_mul_equiv e, submatrix_mul_equiv e]
      _ = (Matrix.fromBlocks Q₁ 0 0 K).submatrix e e := by
            rw [hB_eq, schurClear_mul hQ₁_det]
  · rintro ⟨G, Q, K, _, _, hK_mem, hGMG⟩
    have hG_det : IsUnit (π.mapMatrix G.1).det :=
      (isUnit_det_iff_residue_mapMatrix G.1).mp ((Matrix.isUnit_iff_isUnit_det _).mp G.isUnit)
    have hGT_det : IsUnit (π.mapMatrix G.1)ᵀ.det := by rwa [det_transpose]
    have hQ_det : IsUnit (π.mapMatrix Q.1).det :=
      (isUnit_det_iff_residue_mapMatrix Q.1).mp ((Matrix.isUnit_iff_isUnit_det _).mp Q.isUnit)
    have hQ_unit : IsUnit (π.mapMatrix Q.1) := (Matrix.isUnit_iff_isUnit_det _).mpr hQ_det
    have hK_zero : π.mapMatrix K = 0 := by
      ext i j; exact Ideal.Quotient.eq_zero_iff_mem.mpr (hK_mem i j)
    have hmap := congr_arg π.mapMatrix hGMG
    have hlhs : π.mapMatrix (G.1ᵀ * M * G.1) =
        (π.mapMatrix G.1)ᵀ * π.mapMatrix M * π.mapMatrix G.1 := by
      simp only [RingHom.mapMatrix_apply, Matrix.map_mul]; rfl
    have hrhs : π.mapMatrix ((Matrix.fromBlocks Q.1 0 0 K).submatrix e e) =
        (Matrix.fromBlocks (π.mapMatrix Q.1) 0 0 0).submatrix e e := by
      ext i j; simp only [RingHom.mapMatrix_apply, map_apply, submatrix_apply]
      rcases e i with i₁ | i₂ <;> rcases e j with j₁ | j₂
      · rfl
      · simp
      · simp
      · exact congr_fun (congr_fun hK_zero i₂) j₂
    rw [hlhs, hrhs] at hmap
    obtain ⟨uQ, huQ⟩ := hQ_unit
    have hQ_rk : (π.mapMatrix Q.1).rank = n - k := by
      rw [← huQ]; simpa using Matrix.rank_unit uQ
    calc (π.mapMatrix M).rank
        = ((π.mapMatrix G.1)ᵀ * π.mapMatrix M * π.mapMatrix G.1).rank := by
            rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ hG_det,
              Matrix.rank_mul_eq_right_of_isUnit_det _ _ hGT_det]
      _ = ((Matrix.fromBlocks (π.mapMatrix Q.1) 0 0 0).submatrix e e).rank := by rw [hmap]
      _ = n - k := by rw [Matrix.rank_submatrix, rank_fromBlocks_diag_field, hQ_rk,
                        Matrix.rank_zero, add_zero]

/-- Unsymmetric block-diagonal decomposition over a commutative local ring `𝒪`: for any
`M : Matrix (Fin n) (Fin n) 𝒪` and `k ≤ n`, `((residue 𝒪).mapMatrix M).rank = n - k` if and only
if there exist `G₁, G₂ ∈ GL_n(𝒪)`, `Q ∈ GL_{n - k}(𝒪)`, and `K : Matrix (Fin k) (Fin k) 𝒪` with
entries in `maximalIdeal 𝒪` such that `G₁ M G₂` is reindexed `diag(Q, K)`. -/
theorem rank_residue_mapMatrix_eq_iff_exists_mul_units {𝒪 : Type u} [CommRing 𝒪] [IsLocalRing 𝒪]
    {n k : ℕ} (hk : k ≤ n) (M : Matrix (Fin n) (Fin n) 𝒪) :
    ((IsLocalRing.residue 𝒪).mapMatrix M).rank = n - k ↔
      ∃ (G₁ G₂ : Matrix.GeneralLinearGroup (Fin n) 𝒪)
        (Q : Matrix.GeneralLinearGroup (Fin (n - k)) 𝒪)
        (K : Matrix (Fin k) (Fin k) 𝒪),
        (∀ i j, K i j ∈ IsLocalRing.maximalIdeal 𝒪) ∧
        G₁.1 * M * G₂.1 =
          (Matrix.fromBlocks Q.1 0 0 K).submatrix (splitBlockEquiv hk) (splitBlockEquiv hk) := by
  let π := IsLocalRing.residue 𝒪
  let e := splitBlockEquiv hk
  refine ⟨fun hr ↦ ?_, ?_⟩
  · set Mbar := π.mapMatrix M
    obtain ⟨Vbar, Ubar, e₀, hV, hU, hVMU⟩ := Matrix.exists_rank_normal_form Mbar
    have hsub_rk : n - Mbar.rank = k := by omega
    let eCast : Fin Mbar.rank ⊕ Fin (Fintype.card (Fin n) - Mbar.rank) ≃ Fin (n - k) ⊕ Fin k :=
      (finCongr hr).sumCongr (finCongr (by simpa using hsub_rk))
    let τ : Fin n ≃ Fin n := e.trans (eCast.symm.trans e₀.symm)
    let Pbar : Matrix (Fin n) (Fin n) (IsLocalRing.ResidueField 𝒪) := permMat τ
    have hPbar_det : IsUnit Pbar.det := permMat_isUnit_det τ
    let Lbar := Pbarᵀ * Vbar
    let Rbar := Ubar * Pbar
    have hLbar_det : IsUnit Lbar.det := by
      rw [det_mul, det_transpose]; exact hPbar_det.mul ((Matrix.isUnit_iff_isUnit_det _).mp hV)
    have hRbar_det : IsUnit Rbar.det := by
      rw [det_mul]; exact ((Matrix.isUnit_iff_isUnit_det _).mp hU).mul hPbar_det
    have hLR_eq : Lbar * Mbar * Rbar =
        (Matrix.fromBlocks (1 : Matrix (Fin (n - k)) (Fin (n - k)) _) 0 0 0).submatrix e e := by
      calc Lbar * Mbar * Rbar = Pbarᵀ * (Vbar * Mbar * Ubar) * Pbar := by
            simp [Lbar, Rbar, Matrix.mul_assoc]
        _ = (Vbar * Mbar * Ubar).submatrix τ τ := permMat_conj τ _
        _ = (Matrix.fromBlocks (1 : Matrix (Fin (n - k)) (Fin (n - k)) _) 0 0 0).submatrix e e := by
            rw [hVMU]; ext i j
            simp only [submatrix_apply, τ, Equiv.trans_apply]
            have h0 : e₀ (e₀.symm (eCast.symm (e i))) = eCast.symm (e i) := e₀.apply_symm_apply _
            have h1 : e₀ (e₀.symm (eCast.symm (e j))) = eCast.symm (e j) := e₀.apply_symm_apply _
            rw [h0, h1]
            rcases e i with i₁ | i₂ <;> rcases e j with j₁ | j₂ <;>
              simp [eCast, Matrix.one_apply]
    let L₀ : Matrix (Fin n) (Fin n) 𝒪 :=
      Matrix.of fun i j ↦ Classical.choose (Ideal.Quotient.mk_surjective (Lbar i j))
    let R₀ : Matrix (Fin n) (Fin n) 𝒪 :=
      Matrix.of fun i j ↦ Classical.choose (Ideal.Quotient.mk_surjective (Rbar i j))
    have hL₀_map : π.mapMatrix L₀ = Lbar := by
      ext i j; exact Classical.choose_spec (Ideal.Quotient.mk_surjective (Lbar i j))
    have hR₀_map : π.mapMatrix R₀ = Rbar := by
      ext i j; exact Classical.choose_spec (Ideal.Quotient.mk_surjective (Rbar i j))
    have hL₀_det : IsUnit L₀.det :=
      (isUnit_det_iff_residue_mapMatrix L₀).mpr (hL₀_map.symm ▸ hLbar_det)
    have hR₀_det : IsUnit R₀.det :=
      (isUnit_det_iff_residue_mapMatrix R₀).mpr (hR₀_map.symm ▸ hRbar_det)
    let B : Matrix (Fin (n - k) ⊕ Fin k) (Fin (n - k) ⊕ Fin k) 𝒪 :=
      (L₀ * M * R₀).submatrix e.symm e.symm
    let Q₁ := B.toBlocks₁₁; let D₁₂ := B.toBlocks₁₂
    let D₂₁ := B.toBlocks₂₁; let D₂₂ := B.toBlocks₂₂
    have hB_map : π.mapMatrix B =
        Matrix.fromBlocks (1 : Matrix (Fin (n - k)) (Fin (n - k)) _) 0 0 0 := by
      have h1 : π.mapMatrix (L₀ * M * R₀) = Lbar * Mbar * Rbar := by
        simp only [RingHom.mapMatrix_apply, Matrix.map_mul]
        change π.mapMatrix L₀ * π.mapMatrix M * π.mapMatrix R₀ = _
        rw [hL₀_map, hR₀_map]
      ext x y; have h2 := congr_fun (congr_fun h1 (e.symm x)) (e.symm y)
      rw [hLR_eq] at h2; simpa [B] using h2
    have hQ₁_map : π.mapMatrix Q₁ = 1 := by
      ext i j; exact congr_fun (congr_fun hB_map (Sum.inl i)) (Sum.inl j)
    have hQ₁_det : IsUnit Q₁.det :=
      (isUnit_det_iff_residue_mapMatrix Q₁).mpr (by rw [hQ₁_map, det_one]; exact isUnit_one)
    have hD₁₂_mem : ∀ i j, D₁₂ i j ∈ IsLocalRing.maximalIdeal 𝒪 := fun i j ↦
      Ideal.Quotient.eq_zero_iff_mem.mp (congr_fun (congr_fun hB_map (Sum.inl i)) (Sum.inr j))
    have hD₂₂_mem : ∀ i j, D₂₂ i j ∈ IsLocalRing.maximalIdeal 𝒪 := fun i j ↦
      Ideal.Quotient.eq_zero_iff_mem.mp (congr_fun (congr_fun hB_map (Sum.inr i)) (Sum.inr j))
    let L₁ : Matrix (Fin n) (Fin n) 𝒪 := (schurClearLeft Q₁ D₂₁).submatrix e e
    let R₁ : Matrix (Fin n) (Fin n) 𝒪 := (schurClearRight Q₁ D₁₂).submatrix e e
    have hL₁_det : IsUnit L₁.det := by
      simpa [L₁, det_submatrix_equiv_self] using isUnit_det_schurClearLeft Q₁ D₂₁
    have hR₁_det : IsUnit R₁.det := by
      simpa [R₁, det_submatrix_equiv_self] using isUnit_det_schurClearRight Q₁ D₁₂
    let G₁ := Matrix.GeneralLinearGroup.mk'' (L₁ * L₀) (by rw [det_mul]; exact hL₁_det.mul hL₀_det)
    let G₂ := Matrix.GeneralLinearGroup.mk'' (R₀ * R₁) (by rw [det_mul]; exact hR₀_det.mul hR₁_det)
    let Q := Matrix.GeneralLinearGroup.mk'' Q₁ hQ₁_det
    let K := D₂₂ - D₂₁ * Q₁⁻¹ * D₁₂
    have hK_mem : ∀ i j, K i j ∈ IsLocalRing.maximalIdeal 𝒪 := fun i j ↦ by
      refine (IsLocalRing.maximalIdeal 𝒪).sub_mem (hD₂₂_mem i j) ?_
      simp only [Matrix.mul_apply]
      exact (IsLocalRing.maximalIdeal 𝒪).sum_mem fun a _ ↦
        (IsLocalRing.maximalIdeal 𝒪).mul_mem_left _ (hD₁₂_mem a j)
    refine ⟨G₁, G₂, Q, K, hK_mem, ?_⟩
    have hB_sub : L₀ * M * R₀ = B.submatrix e e := by ext i j; simp [B]
    change (L₁ * L₀) * M * (R₀ * R₁) = (Matrix.fromBlocks Q₁ 0 0 K).submatrix e e
    calc (L₁ * L₀) * M * (R₀ * R₁) = L₁ * (L₀ * M * R₀) * R₁ := by simp [Matrix.mul_assoc]
      _ = (schurClearLeft Q₁ D₂₁ * B * schurClearRight Q₁ D₁₂).submatrix e e := by
            rw [hB_sub, submatrix_mul_equiv e, submatrix_mul_equiv e]
      _ = (Matrix.fromBlocks Q₁ 0 0 K).submatrix e e := by
            conv_lhs => rw [← B.fromBlocks_toBlocks]
            rw [schurClear_mul hQ₁_det]
  · rintro ⟨G₁, G₂, Q, K, hK_mem, hGMG⟩
    have hG₁_det : IsUnit (π.mapMatrix G₁.1).det :=
      (isUnit_det_iff_residue_mapMatrix G₁.1).mp ((Matrix.isUnit_iff_isUnit_det _).mp G₁.isUnit)
    have hG₂_det : IsUnit (π.mapMatrix G₂.1).det :=
      (isUnit_det_iff_residue_mapMatrix G₂.1).mp ((Matrix.isUnit_iff_isUnit_det _).mp G₂.isUnit)
    have hQ_unit : IsUnit (π.mapMatrix Q.1) := (Matrix.isUnit_iff_isUnit_det _).mpr
      ((isUnit_det_iff_residue_mapMatrix Q.1).mp ((Matrix.isUnit_iff_isUnit_det _).mp Q.isUnit))
    have hK_zero : π.mapMatrix K = 0 := by
      ext i j; exact Ideal.Quotient.eq_zero_iff_mem.mpr (hK_mem i j)
    have hmap := congr_arg π.mapMatrix hGMG
    have hlhs : π.mapMatrix (G₁.1 * M * G₂.1) =
        π.mapMatrix G₁.1 * π.mapMatrix M * π.mapMatrix G₂.1 := by
      simp only [RingHom.mapMatrix_apply, Matrix.map_mul]
    have hrhs : π.mapMatrix ((Matrix.fromBlocks Q.1 0 0 K).submatrix e e) =
        (Matrix.fromBlocks (π.mapMatrix Q.1) 0 0 0).submatrix e e := by
      ext i j; simp only [RingHom.mapMatrix_apply, map_apply, submatrix_apply]
      rcases e i with i₁ | i₂ <;> rcases e j with j₁ | j₂
      · rfl
      · simp
      · simp
      · exact congr_fun (congr_fun hK_zero i₂) j₂
    rw [hlhs, hrhs] at hmap
    obtain ⟨uQ, huQ⟩ := hQ_unit
    have hQ_rk : (π.mapMatrix Q.1).rank = n - k := by
      rw [← huQ]; simpa using Matrix.rank_unit uQ
    calc (π.mapMatrix M).rank
        = (π.mapMatrix G₁.1 * π.mapMatrix M * π.mapMatrix G₂.1).rank := by
            rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ hG₂_det,
              Matrix.rank_mul_eq_right_of_isUnit_det _ _ hG₁_det]
      _ = ((Matrix.fromBlocks (π.mapMatrix Q.1) 0 0 0).submatrix e e).rank := by rw [hmap]
      _ = n - k := by rw [Matrix.rank_submatrix, rank_fromBlocks_diag_field, hQ_rk,
                        Matrix.rank_zero, add_zero]

/-! ### Ideal Haar invariance under `GL_n(𝒪)` -/

/-- Two-sided multiplication `X ↦ U * X * V` on matrices with entries in an ideal `↥𝔞`. -/
@[expose] def idealMatConj {𝒪 : Type u} [CommRing 𝒪] (𝔞 : Ideal 𝒪) {n m p q : ℕ}
    (U : Matrix (Fin n) (Fin m) 𝒪) (V : Matrix (Fin p) (Fin q) 𝒪)
    (X : Matrix (Fin m) (Fin p) ↥𝔞) : Matrix (Fin n) (Fin q) ↥𝔞 :=
  Matrix.of fun i j ↦
    ⟨(U * X.map Subtype.val * V) i j, by
      simp only [Matrix.mul_apply, map_apply]
      refine 𝔞.sum_mem fun k _ ↦ ?_
      refine 𝔞.mul_mem_right (V k j) (𝔞.sum_mem fun l _ ↦ ?_)
      exact 𝔞.mul_mem_left (U i l) (X l k).2⟩

@[simp] theorem coe_map_idealMatConj {𝒪 : Type u} [CommRing 𝒪] (𝔞 : Ideal 𝒪) {n m p q : ℕ}
    (U : Matrix (Fin n) (Fin m) 𝒪) (V : Matrix (Fin p) (Fin q) 𝒪)
    (X : Matrix (Fin m) (Fin p) ↥𝔞) :
    (idealMatConj 𝔞 U V X).map Subtype.val = U * X.map Subtype.val * V := rfl

/-- Symmetric congruence action `M ↦ Gᵀ M G` of `G ∈ GL_n(𝒪)` on `SymMatrix ↥𝔞 n`. -/
@[expose] def idealSymCongr {𝒪 : Type u} [CommRing 𝒪] (𝔞 : Ideal 𝒪) {n : ℕ}
    (G : Matrix.GeneralLinearGroup (Fin n) 𝒪) (M : SymMatrix ↥𝔞 n) : SymMatrix ↥𝔞 n :=
  ⟨idealMatConj 𝔞 G.1ᵀ G.1 M.1, by
    rw [Matrix.IsSymm]; ext i j
    have hsym : (G.1ᵀ * M.1.map Subtype.val * G.1).IsSymm := by
      rw [Matrix.IsSymm, transpose_mul, transpose_mul, transpose_transpose, (M.2.map _).eq,
        Matrix.mul_assoc]
    exact hsym.apply i j⟩

@[simp] theorem coe_map_idealSymCongr {𝒪 : Type u} [CommRing 𝒪] (𝔞 : Ideal 𝒪) {n : ℕ}
    (G : Matrix.GeneralLinearGroup (Fin n) 𝒪) (M : SymMatrix ↥𝔞 n) :
    ((idealSymCongr 𝔞 G M).1).map Subtype.val = G.1ᵀ * M.1.map Subtype.val * G.1 := rfl

/-- Congruence invariance of `symMatrixMeasure (idealHaar 𝔞) n` under any deterministic
`G ∈ GL_n(𝒪)`. -/
theorem map_idealSymCongr_symMatrixMeasure {𝒪 : Type u} [CommRing 𝒪] [IsNoetherianRing 𝒪]
    [TopologicalSpace 𝒪] [IsTopologicalRing 𝒪] [CompactSpace 𝒪] [SecondCountableTopology 𝒪]
    [MeasurableSpace 𝒪] [BorelSpace 𝒪] (𝔞 : Ideal 𝒪) {n : ℕ}
    (G : Matrix.GeneralLinearGroup (Fin n) 𝒪) :
    (symMatrixMeasure (idealHaar 𝔞) n).map (idealSymCongr 𝔞 G) =
      symMatrixMeasure (idealHaar 𝔞) n := by
  let φ : SymMatrix ↥𝔞 n →+ SymMatrix ↥𝔞 n :=
    { toFun := idealSymCongr 𝔞 G
      map_zero' := by ext i j; simp [idealSymCongr, idealMatConj]
      map_add' := fun M N ↦ by
        ext i j
        have hmap : (M + N).1.map (Subtype.val : ↥𝔞 → 𝒪) =
            M.1.map Subtype.val + N.1.map Subtype.val := by ext a b; rfl
        change (G.1ᵀ * (M + N).1.map Subtype.val * G.1) i j =
          (G.1ᵀ * M.1.map Subtype.val * G.1 + G.1ᵀ * N.1.map Subtype.val * G.1) i j
        rw [hmap, Matrix.mul_add, Matrix.add_mul] }
  have hcont : Continuous φ := by
    refine Continuous.subtype_mk (continuous_matrix fun i j ↦ Continuous.subtype_mk ?_ _) _
    have hval : Continuous (fun M : SymMatrix ↥𝔞 n ↦ M.1.map (Subtype.val : ↥𝔞 → 𝒪)) :=
      continuous_subtype_val.matrix_map continuous_subtype_val
    exact ((continuous_const.matrix_mul hval).matrix_mul continuous_const).matrix_elem i j
  have hsurj : Function.Surjective φ := fun S ↦ by
    refine ⟨idealSymCongr 𝔞 G⁻¹ S, ?_⟩
    ext i j
    have hinvG : (↑G⁻¹ : Matrix (Fin n) (Fin n) 𝒪) * G.1 = 1 := by
      change ((G⁻¹ * G : Matrix.GeneralLinearGroup (Fin n) 𝒪) : Matrix (Fin n) (Fin n) 𝒪) = 1
      simp
    have hLHS : G.1ᵀ * ((↑G⁻¹ : Matrix (Fin n) (Fin n) 𝒪)ᵀ * S.1.map Subtype.val *
        (↑G⁻¹ : Matrix (Fin n) (Fin n) 𝒪)) * G.1 = S.1.map Subtype.val := by
      calc G.1ᵀ * ((↑G⁻¹ : Matrix (Fin n) (Fin n) 𝒪)ᵀ * S.1.map Subtype.val *
            (↑G⁻¹ : Matrix (Fin n) (Fin n) 𝒪)) * G.1
          = (G.1ᵀ * (↑G⁻¹ : Matrix (Fin n) (Fin n) 𝒪)ᵀ) * S.1.map Subtype.val *
              ((↑G⁻¹ : Matrix (Fin n) (Fin n) 𝒪) * G.1) := by simp [Matrix.mul_assoc]
        _ = ((↑G⁻¹ : Matrix (Fin n) (Fin n) 𝒪) * G.1)ᵀ * S.1.map Subtype.val *
              ((↑G⁻¹ : Matrix (Fin n) (Fin n) 𝒪) * G.1) := by rw [← transpose_mul]
        _ = S.1.map Subtype.val := by rw [hinvG, transpose_one, Matrix.one_mul, Matrix.mul_one]
    change (G.1ᵀ * ((↑G⁻¹ : Matrix (Fin n) (Fin n) 𝒪)ᵀ * S.1.map Subtype.val *
        (↑G⁻¹ : Matrix (Fin n) (Fin n) 𝒪)) * G.1) i j = (S.1.map Subtype.val) i j
    rw [hLHS]
  have hhaar : symMatrixMeasure (idealHaar 𝔞) n =
      Measure.addHaarMeasure (⊤ : TopologicalSpace.PositiveCompacts (SymMatrix ↥𝔞 n)) :=
    symMatrixMeasure_addHaar_eq_addHaar ↥𝔞 n
  rw [hhaar]
  exact (φ.measurePreserving (ν := Measure.addHaarMeasure ⊤) hcont hsurj rfl).map_eq

/-- Two-sided `GL` invariance of `rectMatrixMeasure (idealHaar 𝔞) n m` under `X ↦ G₁ X G₂`. -/
theorem map_idealMatConj_rectMatrixMeasure {𝒪 : Type u} [CommRing 𝒪] [IsNoetherianRing 𝒪]
    [TopologicalSpace 𝒪] [IsTopologicalRing 𝒪] [CompactSpace 𝒪] [SecondCountableTopology 𝒪]
    [MeasurableSpace 𝒪] [BorelSpace 𝒪] (𝔞 : Ideal 𝒪) {n m : ℕ}
    (G₁ : Matrix.GeneralLinearGroup (Fin n) 𝒪) (G₂ : Matrix.GeneralLinearGroup (Fin m) 𝒪) :
    (rectMatrixMeasure (idealHaar 𝔞) n m).map (idealMatConj 𝔞 G₁.1 G₂.1) =
      rectMatrixMeasure (idealHaar 𝔞) n m := by
  let φ : Matrix (Fin n) (Fin m) ↥𝔞 →+ Matrix (Fin n) (Fin m) ↥𝔞 :=
    { toFun := idealMatConj 𝔞 G₁.1 G₂.1
      map_zero' := by ext i j; simp [idealMatConj]
      map_add' := fun X Y ↦ by
        ext i j
        have hmap : (X + Y).map (Subtype.val : ↥𝔞 → 𝒪) =
            X.map Subtype.val + Y.map Subtype.val := by ext a b; rfl
        change (G₁.1 * (X + Y).map Subtype.val * G₂.1) i j =
          (G₁.1 * X.map Subtype.val * G₂.1 + G₁.1 * Y.map Subtype.val * G₂.1) i j
        rw [hmap, Matrix.mul_add, Matrix.add_mul] }
  have hcont : Continuous φ := by
    refine continuous_matrix fun i j ↦ Continuous.subtype_mk ?_ _
    have hval : Continuous (fun X : Matrix (Fin n) (Fin m) ↥𝔞 ↦ X.map (Subtype.val : ↥𝔞 → 𝒪)) :=
      continuous_id.matrix_map continuous_subtype_val
    exact ((continuous_const.matrix_mul hval).matrix_mul continuous_const).matrix_elem i j
  have hsurj : Function.Surjective φ := fun S ↦ by
    refine ⟨idealMatConj 𝔞 (↑G₁⁻¹ : Matrix (Fin n) (Fin n) 𝒪)
        (↑G₂⁻¹ : Matrix (Fin m) (Fin m) 𝒪) S, ?_⟩
    ext i j
    have h1 : G₁.1 * (↑G₁⁻¹ : Matrix (Fin n) (Fin n) 𝒪) = 1 := by
      change ((G₁ * G₁⁻¹ : Matrix.GeneralLinearGroup (Fin n) 𝒪) : Matrix (Fin n) (Fin n) 𝒪) = 1
      simp
    have h2 : (↑G₂⁻¹ : Matrix (Fin m) (Fin m) 𝒪) * G₂.1 = 1 := by
      change ((G₂⁻¹ * G₂ : Matrix.GeneralLinearGroup (Fin m) 𝒪) : Matrix (Fin m) (Fin m) 𝒪) = 1
      simp
    have hmul : G₁.1 * ((↑G₁⁻¹ : Matrix (Fin n) (Fin n) 𝒪) * S.map Subtype.val *
        (↑G₂⁻¹ : Matrix (Fin m) (Fin m) 𝒪)) * G₂.1 = S.map Subtype.val := by
      calc G₁.1 * ((↑G₁⁻¹ : Matrix (Fin n) (Fin n) 𝒪) * S.map Subtype.val *
            (↑G₂⁻¹ : Matrix (Fin m) (Fin m) 𝒪)) * G₂.1
          = (G₁.1 * (↑G₁⁻¹ : Matrix (Fin n) (Fin n) 𝒪)) * S.map Subtype.val *
              ((↑G₂⁻¹ : Matrix (Fin m) (Fin m) 𝒪) * G₂.1) := by simp [Matrix.mul_assoc]
        _ = S.map Subtype.val := by rw [h1, h2, Matrix.one_mul, Matrix.mul_one]
    change (G₁.1 * ((↑G₁⁻¹ : Matrix (Fin n) (Fin n) 𝒪) * S.map Subtype.val *
        (↑G₂⁻¹ : Matrix (Fin m) (Fin m) 𝒪)) * G₂.1) i j = (S.map Subtype.val) i j
    rw [hmul]
  have hhaar : rectMatrixMeasure (idealHaar 𝔞) n m =
      Measure.addHaarMeasure (⊤ : TopologicalSpace.PositiveCompacts (Matrix (Fin n) (Fin m) ↥𝔞)) :=
    rectMatrixMeasure_addHaar_eq_addHaar ↥𝔞 n m
  rw [hhaar]
  exact (φ.measurePreserving (ν := Measure.addHaarMeasure ⊤) hcont hsurj rfl).map_eq

/-- Left `GL_n(𝒪)` invariance of `vecMeasure (ringHaar 𝒪) n` under `z ↦ G *ᵥ z`. -/
theorem map_mulVec_vecMeasure {𝒪 : Type u} [CommRing 𝒪] [TopologicalSpace 𝒪]
    [IsTopologicalRing 𝒪] [CompactSpace 𝒪] [SecondCountableTopology 𝒪]
    [MeasurableSpace 𝒪] [BorelSpace 𝒪] {n : ℕ} (G : Matrix.GeneralLinearGroup (Fin n) 𝒪) :
    (vecMeasure (ringHaar 𝒪) n).map (G.1 *ᵥ ·) = vecMeasure (ringHaar 𝒪) n := by
  let φ : (Fin n → 𝒪) →+ (Fin n → 𝒪) := (Matrix.mulVecLin G.1).toAddMonoidHom
  have hcont : Continuous φ := by
    change Continuous (fun (z : Fin n → 𝒪) (i : Fin n) ↦ ∑ j : Fin n, G.1 i j * z j)
    exact continuous_pi fun i ↦
      continuous_finsetSum Finset.univ fun j _ ↦ continuous_const.mul (continuous_apply j)
  have hsurj : Function.Surjective φ := fun w ↦ by
    refine ⟨(↑G⁻¹ : Matrix (Fin n) (Fin n) 𝒪) *ᵥ w, ?_⟩
    have hG : G.1 * (↑G⁻¹ : Matrix (Fin n) (Fin n) 𝒪) = 1 := by
      change ((G * G⁻¹ : Matrix.GeneralLinearGroup (Fin n) 𝒪) : Matrix (Fin n) (Fin n) 𝒪) = 1
      simp
    change G.1 *ᵥ ((↑G⁻¹ : Matrix (Fin n) (Fin n) 𝒪) *ᵥ w) = w
    rw [mulVec_mulVec, hG, one_mulVec]
  have hhaar : vecMeasure (ringHaar 𝒪) n =
      Measure.addHaarMeasure (⊤ : TopologicalSpace.PositiveCompacts (Fin n → 𝒪)) :=
    vecMeasure_addHaar_eq_addHaar 𝒪 n
  rw [hhaar]
  exact (φ.measurePreserving (ν := Measure.addHaarMeasure ⊤) hcont hsurj rfl).map_eq

/-! ### Cokernel invariance equivalences -/

/-- For `U ∈ GL_n(R)` and `V ∈ GL_m(R)`, `matrixCoker (U * X * V)` is `R`-linearly isomorphic to
`matrixCoker X`. -/
noncomputable def matrixCokerEquivOfMulUnits {R : Type u} [CommRing R] {n m : ℕ}
    (U : Matrix.GeneralLinearGroup (Fin n) R) (V : Matrix.GeneralLinearGroup (Fin m) R)
    (X : Matrix (Fin n) (Fin m) R) :
    matrixCoker (U.1 * X * V.1) ≃ₗ[R] matrixCoker X := by
  have hU1 : U.1 * (↑U⁻¹ : Matrix (Fin n) (Fin n) R) = 1 := by
    change ((U * U⁻¹ : Matrix.GeneralLinearGroup (Fin n) R) : Matrix (Fin n) (Fin n) R) = 1; simp
  have hU2 : (↑U⁻¹ : Matrix (Fin n) (Fin n) R) * U.1 = 1 := by
    change ((U⁻¹ * U : Matrix.GeneralLinearGroup (Fin n) R) : Matrix (Fin n) (Fin n) R) = 1; simp
  have hV1 : V.1 * (↑V⁻¹ : Matrix (Fin m) (Fin m) R) = 1 := by
    change ((V * V⁻¹ : Matrix.GeneralLinearGroup (Fin m) R) : Matrix (Fin m) (Fin m) R) = 1; simp
  let eU : (Fin n → R) ≃ₗ[R] (Fin n → R) :=
    { Matrix.mulVecLin (↑U⁻¹ : Matrix (Fin n) (Fin n) R) with
      invFun := Matrix.mulVecLin U.1
      left_inv := fun v ↦ by
        change U.1 *ᵥ ((↑U⁻¹ : Matrix (Fin n) (Fin n) R) *ᵥ v) = v
        rw [mulVec_mulVec, hU1, one_mulVec]
      right_inv := fun v ↦ by
        change (↑U⁻¹ : Matrix (Fin n) (Fin n) R) *ᵥ (U.1 *ᵥ v) = v
        rw [mulVec_mulVec, hU2, one_mulVec] }
  refine Submodule.Quotient.equiv _ _ eU ?_
  ext w
  simp only [Submodule.mem_map, LinearMap.mem_range, mulVecLin_apply]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
    refine ⟨V.1 *ᵥ v, ?_⟩
    change X *ᵥ (V.1 *ᵥ v) = (↑U⁻¹ : Matrix (Fin n) (Fin n) R) *ᵥ ((U.1 * X * V.1) *ᵥ v)
    have hmul : (↑U⁻¹ : Matrix (Fin n) (Fin n) R) * (U.1 * X * V.1) = X * V.1 := by
      calc (↑U⁻¹ : Matrix (Fin n) (Fin n) R) * (U.1 * X * V.1)
          = ((↑U⁻¹ : Matrix (Fin n) (Fin n) R) * U.1) * (X * V.1) := by simp [Matrix.mul_assoc]
        _ = X * V.1 := by rw [hU2, Matrix.one_mul]
    rw [mulVec_mulVec, mulVec_mulVec, hmul]
  · rintro ⟨v, rfl⟩
    refine ⟨(U.1 * X * V.1) *ᵥ ((↑V⁻¹ : Matrix (Fin m) (Fin m) R) *ᵥ v), ⟨_, rfl⟩, ?_⟩
    change (↑U⁻¹ : Matrix (Fin n) (Fin n) R) *ᵥ
      ((U.1 * X * V.1) *ᵥ ((↑V⁻¹ : Matrix (Fin m) (Fin m) R) *ᵥ v)) = X *ᵥ v
    have hmul : (↑U⁻¹ : Matrix (Fin n) (Fin n) R) *
        (U.1 * X * V.1) * (↑V⁻¹ : Matrix (Fin m) (Fin m) R) = X := by
      calc (↑U⁻¹ : Matrix (Fin n) (Fin n) R) *
            (U.1 * X * V.1) * (↑V⁻¹ : Matrix (Fin m) (Fin m) R)
          = ((↑U⁻¹ : Matrix (Fin n) (Fin n) R) * U.1) * X *
              (V.1 * (↑V⁻¹ : Matrix (Fin m) (Fin m) R)) := by simp [Matrix.mul_assoc]
        _ = X := by rw [hU2, hV1, Matrix.one_mul, Matrix.mul_one]
    rw [mulVec_mulVec, mulVec_mulVec, hmul]

private noncomputable def quotProdEquiv {R M₁ M₂ : Type*} [Ring R] [AddCommGroup M₁]
    [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    (p₁ : Submodule R M₁) (p₂ : Submodule R M₂) :
    ((M₁ × M₂) ⧸ p₁.prod p₂) ≃ₗ[R] (M₁ ⧸ p₁) × (M₂ ⧸ p₂) :=
  LinearEquiv.ofBijective
    (Submodule.liftQ (p₁.prod p₂) (p₁.mkQ.prodMap p₂.mkQ) (by
      rintro ⟨x₁, x₂⟩ hx
      rw [Submodule.mem_prod] at hx
      change (Submodule.Quotient.mk x₁, Submodule.Quotient.mk x₂) = (0, 0)
      rw [(Submodule.Quotient.mk_eq_zero p₁).mpr hx.1,
        (Submodule.Quotient.mk_eq_zero p₂).mpr hx.2]))
    ⟨fun x y hxy ↦ by
      obtain ⟨⟨a₁, a₂⟩, rfl⟩ := p₁.prod p₂ |>.mkQ_surjective x
      obtain ⟨⟨b₁, b₂⟩, rfl⟩ := p₁.prod p₂ |>.mkQ_surjective y
      rw [← sub_eq_zero, ← map_sub] at hxy ⊢
      change (Submodule.Quotient.mk (a₁ - b₁), Submodule.Quotient.mk (a₂ - b₂)) = (0, 0) at hxy
      have hp := Prod.ext_iff.mp hxy
      exact (Submodule.Quotient.mk_eq_zero (p₁.prod p₂)).mpr
        ⟨(Submodule.Quotient.mk_eq_zero p₁).mp hp.1, (Submodule.Quotient.mk_eq_zero p₂).mp hp.2⟩,
    fun ⟨q₁, q₂⟩ ↦ by
      obtain ⟨x₁, rfl⟩ := p₁.mkQ_surjective q₁
      obtain ⟨x₂, rfl⟩ := p₂.mkQ_surjective q₂
      exact ⟨(p₁.prod p₂).mkQ (x₁, x₂), rfl⟩⟩

/-- Reindexing rows and columns of `X` along `e₁ : Fin n ≃ Fin n₁ ⊕ Fin n₂` and
`e₂ : Fin m ≃ Fin m₁ ⊕ Fin m₂` identifies `matrixCoker ((fromBlocks A 0 0 B).submatrix e₁ e₂)`
with `matrixCoker A × matrixCoker B`. -/
noncomputable def matrixCokerFromBlocksSubmatrixEquiv {R : Type u} [CommRing R]
    {n m n₁ m₁ n₂ m₂ : ℕ} (e₁ : Fin n ≃ Fin n₁ ⊕ Fin n₂) (e₂ : Fin m ≃ Fin m₁ ⊕ Fin m₂)
    (A : Matrix (Fin n₁) (Fin m₁) R) (B : Matrix (Fin n₂) (Fin m₂) R) :
    matrixCoker ((Matrix.fromBlocks A 0 0 B).submatrix e₁ e₂) ≃ₗ[R]
      (matrixCoker A × matrixCoker B) := by
  let eRow : (Fin n → R) ≃ₗ[R] (Fin n₁ → R) × (Fin n₂ → R) :=
    (LinearEquiv.funCongrLeft R R e₁.symm).trans (LinearEquiv.sumArrowLequivProdArrow _ _ R R)
  refine (Submodule.Quotient.equiv _ _ eRow ?_).trans (quotProdEquiv _ _)
  ext ⟨w₁, w₂⟩
  simp only [Submodule.mem_map, LinearMap.mem_range, mulVecLin_apply, Submodule.mem_prod]
  refine ⟨?_, ?_⟩
  · rintro ⟨y, ⟨v, rfl⟩, hy⟩
    refine ⟨⟨fun j₁ ↦ v (e₂.symm (Sum.inl j₁)), ?_⟩, ⟨fun j₂ ↦ v (e₂.symm (Sum.inr j₂)), ?_⟩⟩
    · ext i₁
      have h1 := congr_fun (congr_arg Prod.fst hy) i₁
      have hs : (((Matrix.fromBlocks A 0 0 B).submatrix e₁ e₂) *ᵥ v) (e₁.symm (Sum.inl i₁)) =
          (A *ᵥ fun j₁ ↦ v (e₂.symm (Sum.inl j₁))) i₁ := by
        simp only [mulVec, dotProduct, submatrix_apply, Equiv.apply_symm_apply]
        have hcomp := e₂.sum_comp
          (fun s : Fin m₁ ⊕ Fin m₂ ↦ Matrix.fromBlocks A 0 0 B (Sum.inl i₁) s * v (e₂.symm s))
        simp only [Equiv.symm_apply_apply] at hcomp
        rw [hcomp]; simp [Fintype.sum_sum_type]
      simpa [eRow, hs] using h1
    · ext i₂
      have h2 := congr_fun (congr_arg Prod.snd hy) i₂
      have hs : (((Matrix.fromBlocks A 0 0 B).submatrix e₁ e₂) *ᵥ v) (e₁.symm (Sum.inr i₂)) =
          (B *ᵥ fun j₂ ↦ v (e₂.symm (Sum.inr j₂))) i₂ := by
        simp only [mulVec, dotProduct, submatrix_apply, Equiv.apply_symm_apply]
        have hcomp := e₂.sum_comp
          (fun s : Fin m₁ ⊕ Fin m₂ ↦ Matrix.fromBlocks A 0 0 B (Sum.inr i₂) s * v (e₂.symm s))
        simp only [Equiv.symm_apply_apply] at hcomp
        rw [hcomp]; simp [Fintype.sum_sum_type]
      simpa [eRow, hs] using h2
  · rintro ⟨⟨u₁, rfl⟩, ⟨u₂, rfl⟩⟩
    let v : Fin m → R := Sum.elim u₁ u₂ ∘ e₂
    refine ⟨((Matrix.fromBlocks A 0 0 B).submatrix e₁ e₂) *ᵥ v, ⟨v, rfl⟩, ?_⟩
    apply Prod.ext
    · ext i₁
      change (((Matrix.fromBlocks A 0 0 B).submatrix e₁ e₂) *ᵥ v) (e₁.symm (Sum.inl i₁)) =
        (A *ᵥ u₁) i₁
      simp only [mulVec, dotProduct, submatrix_apply, Equiv.apply_symm_apply, v,
        Function.comp_apply]
      rw [e₂.sum_comp (fun s : Fin m₁ ⊕ Fin m₂ ↦
        Matrix.fromBlocks A 0 0 B (Sum.inl i₁) s * Sum.elim u₁ u₂ s)]
      simp [Fintype.sum_sum_type]
    · ext i₂
      change (((Matrix.fromBlocks A 0 0 B).submatrix e₁ e₂) *ᵥ v) (e₁.symm (Sum.inr i₂)) =
        (B *ᵥ u₂) i₂
      simp only [mulVec, dotProduct, submatrix_apply, Equiv.apply_symm_apply, v,
        Function.comp_apply]
      rw [e₂.sum_comp (fun s : Fin m₁ ⊕ Fin m₂ ↦
        Matrix.fromBlocks A 0 0 B (Sum.inr i₂) s * Sum.elim u₁ u₂ s)]
      simp [Fintype.sum_sum_type]

/-- Canonical `finSumFinEquiv` specialization of `matrixCokerFromBlocksSubmatrixEquiv`. -/
noncomputable def matrixCokerFromBlocksEquiv {R : Type u} [CommRing R]
    {n₁ m₁ n₂ m₂ : ℕ} (A : Matrix (Fin n₁) (Fin m₁) R) (B : Matrix (Fin n₂) (Fin m₂) R) :
    matrixCoker ((Matrix.fromBlocks A 0 0 B).submatrix finSumFinEquiv.symm finSumFinEquiv.symm)
      ≃ₗ[R] (matrixCoker A × matrixCoker B) :=
  matrixCokerFromBlocksSubmatrixEquiv finSumFinEquiv.symm finSumFinEquiv.symm A B

/-- Any square matrix `Q : Matrix (Fin m) (Fin m) R` with unit determinant has trivial cokernel. -/
theorem subsingleton_matrixCoker_of_isUnit_det {R : Type u} [CommRing R] {m : ℕ}
    {Q : Matrix (Fin m) (Fin m) R} (hQ : IsUnit Q.det) :
    Subsingleton (matrixCoker Q) := by
  refine Submodule.Quotient.subsingleton_iff.mpr (eq_top_iff.mpr fun w _ ↦ ?_)
  exact ⟨Q⁻¹ *ᵥ w, by rw [mulVecLin_apply, mulVec_mulVec, Matrix.mul_nonsing_inv Q hQ, one_mulVec]⟩

/-- Any `Q ∈ GL_m(R)` has trivial cokernel `Subsingleton (matrixCoker Q.1)`. -/
theorem subsingleton_matrixCoker_generalLinearGroup {R : Type u} [CommRing R] {m : ℕ}
    (Q : Matrix.GeneralLinearGroup (Fin m) R) : Subsingleton (matrixCoker Q.1) :=
  subsingleton_matrixCoker_of_isUnit_det ((Matrix.isUnit_iff_isUnit_det _).mp Q.isUnit)

/-- If `U * M * V = (fromBlocks Q 0 0 K).submatrix e₁ e₂` with `U, V ∈ GL_n(R)` and `Q ∈ GL_r(R)`,
then `matrixCoker M ≃ₗ[R] matrixCoker K`. -/
noncomputable def matrixCokerEquivOfBlockDiag {R : Type u} [CommRing R] {n r k : ℕ}
    {U V : Matrix.GeneralLinearGroup (Fin n) R} {Q : Matrix.GeneralLinearGroup (Fin r) R}
    {e₁ e₂ : Fin n ≃ Fin r ⊕ Fin k} {M : Matrix (Fin n) (Fin n) R} {K : Matrix (Fin k) (Fin k) R}
    (h : U.1 * M * V.1 = (Matrix.fromBlocks Q.1 0 0 K).submatrix e₁ e₂) :
    matrixCoker M ≃ₗ[R] matrixCoker K :=
  let hrange : LinearMap.range (U.1 * M * V.1).mulVecLin =
      LinearMap.range ((Matrix.fromBlocks Q.1 0 0 K).submatrix e₁ e₂).mulVecLin := by rw [h]
  (matrixCokerEquivOfMulUnits U V M).symm.trans
    ((Submodule.quotEquivOfEq _ _ hrange).trans
      ((matrixCokerFromBlocksSubmatrixEquiv e₁ e₂ Q.1 K).trans
        { toFun := Prod.snd, invFun := fun y ↦ (0, y)
          map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
          left_inv := fun ⟨x, y⟩ ↦
            Prod.ext ((subsingleton_matrixCoker_generalLinearGroup Q).elim 0 x) rfl
          right_inv := fun _ ↦ rfl }))

/-- Vector-augmented cokernel invariance `matrixVecCoker (U * X * V) (U *ᵥ z) ≃ₗ[R]
matrixVecCoker X z` for `U ∈ GL_n(R)` and `V ∈ GL_m(R)`. -/
noncomputable def matrixVecCokerEquivOfMulUnits {R : Type u} [CommRing R] {n m : ℕ}
    (U : Matrix.GeneralLinearGroup (Fin n) R) (V : Matrix.GeneralLinearGroup (Fin m) R)
    (X : Matrix (Fin n) (Fin m) R) (z : Fin n → R) :
    matrixVecCoker (U.1 * X * V.1) (U.1 *ᵥ z) ≃ₗ[R] matrixVecCoker X z := by
  have hU1 : U.1 * (↑U⁻¹ : Matrix (Fin n) (Fin n) R) = 1 := by
    change ((U * U⁻¹ : Matrix.GeneralLinearGroup (Fin n) R) : Matrix (Fin n) (Fin n) R) = 1; simp
  have hU2 : (↑U⁻¹ : Matrix (Fin n) (Fin n) R) * U.1 = 1 := by
    change ((U⁻¹ * U : Matrix.GeneralLinearGroup (Fin n) R) : Matrix (Fin n) (Fin n) R) = 1; simp
  have hV1 : V.1 * (↑V⁻¹ : Matrix (Fin m) (Fin m) R) = 1 := by
    change ((V * V⁻¹ : Matrix.GeneralLinearGroup (Fin m) R) : Matrix (Fin m) (Fin m) R) = 1; simp
  let eU : (Fin n → R) ≃ₗ[R] (Fin n → R) :=
    { Matrix.mulVecLin (↑U⁻¹ : Matrix (Fin n) (Fin n) R) with
      invFun := Matrix.mulVecLin U.1
      left_inv := fun v ↦ by
        change U.1 *ᵥ ((↑U⁻¹ : Matrix (Fin n) (Fin n) R) *ᵥ v) = v
        rw [mulVec_mulVec, hU1, one_mulVec]
      right_inv := fun v ↦ by
        change (↑U⁻¹ : Matrix (Fin n) (Fin n) R) *ᵥ (U.1 *ᵥ v) = v
        rw [mulVec_mulVec, hU2, one_mulVec] }
  refine Submodule.Quotient.equiv _ _ eU ?_
  rw [range_mulVecLin_concatCols, range_mulVecLin_concatCols,
    range_mulVecLin_vecToCol, range_mulVecLin_vecToCol, Submodule.map_sup, Submodule.map_span]
  congr 1
  · ext w
    simp only [Submodule.mem_map, LinearMap.mem_range, mulVecLin_apply]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
      refine ⟨V.1 *ᵥ v, ?_⟩
      change X *ᵥ (V.1 *ᵥ v) = (↑U⁻¹ : Matrix (Fin n) (Fin n) R) *ᵥ ((U.1 * X * V.1) *ᵥ v)
      have hmul : (↑U⁻¹ : Matrix (Fin n) (Fin n) R) * (U.1 * X * V.1) = X * V.1 := by
        calc (↑U⁻¹ : Matrix (Fin n) (Fin n) R) * (U.1 * X * V.1)
            = ((↑U⁻¹ : Matrix (Fin n) (Fin n) R) * U.1) * (X * V.1) := by simp [Matrix.mul_assoc]
          _ = X * V.1 := by rw [hU2, Matrix.one_mul]
      rw [mulVec_mulVec, mulVec_mulVec, hmul]
    · rintro ⟨v, rfl⟩
      refine ⟨(U.1 * X * V.1) *ᵥ ((↑V⁻¹ : Matrix (Fin m) (Fin m) R) *ᵥ v), ⟨_, rfl⟩, ?_⟩
      change (↑U⁻¹ : Matrix (Fin n) (Fin n) R) *ᵥ
        ((U.1 * X * V.1) *ᵥ ((↑V⁻¹ : Matrix (Fin m) (Fin m) R) *ᵥ v)) = X *ᵥ v
      have hmul : (↑U⁻¹ : Matrix (Fin n) (Fin n) R) *
          (U.1 * X * V.1) * (↑V⁻¹ : Matrix (Fin m) (Fin m) R) = X := by
        calc (↑U⁻¹ : Matrix (Fin n) (Fin n) R) *
              (U.1 * X * V.1) * (↑V⁻¹ : Matrix (Fin m) (Fin m) R)
            = ((↑U⁻¹ : Matrix (Fin n) (Fin n) R) * U.1) * X *
                (V.1 * (↑V⁻¹ : Matrix (Fin m) (Fin m) R)) := by simp [Matrix.mul_assoc]
          _ = X := by rw [hU2, hV1, Matrix.one_mul, Matrix.mul_one]
      rw [mulVec_mulVec, mulVec_mulVec, hmul]
  · congr 1
    rw [Set.image_singleton]
    have hez : eU.toLinearMap (U.1 *ᵥ z) = z := by
      change (↑U⁻¹ : Matrix (Fin n) (Fin n) R) *ᵥ (U.1 *ᵥ z) = z
      rw [mulVec_mulVec, hU2, one_mulVec]
    rw [hez]

/-- If `U * M * V = (fromBlocks Q 0 0 K).submatrix e₁ e₂` with `U, V ∈ GL_n(R)` and `Q ∈ GL_r(R)`,
then `matrixVecCoker M ζ ≃ₗ[R] matrixVecCoker K (fun j ↦ (U *ᵥ ζ) (e₁.symm (Sum.inr j)))`. -/
noncomputable def matrixVecCokerEquivOfBlockDiag {R : Type u} [CommRing R] {n r k : ℕ}
    {U V : Matrix.GeneralLinearGroup (Fin n) R} {Q : Matrix.GeneralLinearGroup (Fin r) R}
    {e₁ e₂ : Fin n ≃ Fin r ⊕ Fin k} {M : Matrix (Fin n) (Fin n) R} {K : Matrix (Fin k) (Fin k) R}
    (h : U.1 * M * V.1 = (Matrix.fromBlocks Q.1 0 0 K).submatrix e₁ e₂) (ζ : Fin n → R) :
    matrixVecCoker M ζ ≃ₗ[R] matrixVecCoker K (fun j ↦ (U.1 *ᵥ ζ) (e₁.symm (Sum.inr j))) := by
  let w := U.1 *ᵥ ζ
  let w₁ : Fin r → R := fun i ↦ w (e₁.symm (Sum.inl i))
  let w₂ : Fin k → R := fun j ↦ w (e₁.symm (Sum.inr j))
  let eRow : (Fin n → R) ≃ₗ[R] (Fin r → R) × (Fin k → R) :=
    (LinearEquiv.funCongrLeft R R e₁.symm).trans (LinearEquiv.sumArrowLequivProdArrow _ _ R R)
  have hQ_det : IsUnit Q.1.det := (Matrix.isUnit_iff_isUnit_det _).mp Q.isUnit
  have hrange : Submodule.map eRow.toLinearMap
      (LinearMap.range (concatCols ((Matrix.fromBlocks Q.1 0 0 K).submatrix e₁ e₂)
        (vecToCol w)).mulVecLin) =
      (⊤ : Submodule R (Fin r → R)).prod
        (LinearMap.range (concatCols K (vecToCol w₂)).mulVecLin) := by
    ext ⟨y₁, y₂⟩
    simp only [Submodule.mem_map, Submodule.mem_prod, Submodule.mem_top, true_and,
      range_mulVecLin_concatCols, range_mulVecLin_vecToCol, Submodule.mem_sup,
      LinearMap.mem_range, mulVecLin_apply, Submodule.mem_span_singleton]
    refine ⟨?_, ?_⟩
    · rintro ⟨u, ⟨_, ⟨v, rfl⟩, _, ⟨c, rfl⟩, rfl⟩, hu⟩
      refine ⟨K *ᵥ (fun j ↦ v (e₂.symm (Sum.inr j))), ⟨_, rfl⟩, c • w₂, ⟨c, rfl⟩, ?_⟩
      ext j
      have h2 := congr_fun (congr_arg Prod.snd hu) j
      change (eRow _).2 j = y₂ j at h2
      have he2 : (eRow (((Matrix.fromBlocks Q.1 0 0 K).submatrix e₁ e₂ *ᵥ v + c • w))).2 j =
          ((K *ᵥ fun j ↦ v (e₂.symm (Sum.inr j))) + c • w₂) j := by
        change ((Matrix.fromBlocks Q.1 0 0 K).submatrix e₁ e₂ *ᵥ v + c • w)
            (e₁.symm (Sum.inr j)) = _
        simp only [Pi.add_apply, Pi.smul_apply, mulVec, dotProduct, submatrix_apply,
          Equiv.apply_symm_apply]
        congr 1
        have hcomp := e₂.sum_comp
          (fun s : Fin r ⊕ Fin k ↦ Matrix.fromBlocks Q.1 0 0 K (Sum.inr j) s * v (e₂.symm s))
        simp only [Equiv.symm_apply_apply] at hcomp
        rw [hcomp]; simp [Fintype.sum_sum_type]
      rwa [he2] at h2
    · rintro ⟨_, ⟨u₂, rfl⟩, _, ⟨c, rfl⟩, rfl⟩
      let u₁ : Fin r → R := Q.1⁻¹ *ᵥ (y₁ - c • w₁)
      have hQu₁ : Q.1 *ᵥ u₁ + c • w₁ = y₁ := by
        dsimp only [u₁]
        rw [mulVec_mulVec, Matrix.mul_nonsing_inv Q.1 hQ_det, one_mulVec, sub_add_cancel]
      let v : Fin n → R := Sum.elim u₁ u₂ ∘ e₂
      refine ⟨((Matrix.fromBlocks Q.1 0 0 K).submatrix e₁ e₂) *ᵥ v + c • w,
        ⟨_, ⟨v, rfl⟩, _, ⟨c, rfl⟩, rfl⟩, ?_⟩
      apply Prod.ext
      · ext i
        change ((Matrix.fromBlocks Q.1 0 0 K).submatrix e₁ e₂ *ᵥ v + c • w)
            (e₁.symm (Sum.inl i)) = y₁ i
        simp only [Pi.add_apply, Pi.smul_apply, mulVec, dotProduct, submatrix_apply,
          Equiv.apply_symm_apply, v, Function.comp_apply]
        have hs : (∑ x : Fin n, Matrix.fromBlocks Q.1 0 0 K (Sum.inl i) (e₂ x) *
            Sum.elim u₁ u₂ (e₂ x)) = (Q.1 *ᵥ u₁) i := by
          rw [e₂.sum_comp (fun s : Fin r ⊕ Fin k ↦
            Matrix.fromBlocks Q.1 0 0 K (Sum.inl i) s * Sum.elim u₁ u₂ s)]
          simp [Fintype.sum_sum_type, mulVec, dotProduct]
        rw [hs]; exact congr_fun hQu₁ i
      · ext j
        change ((Matrix.fromBlocks Q.1 0 0 K).submatrix e₁ e₂ *ᵥ v + c • w)
            (e₁.symm (Sum.inr j)) = (K *ᵥ u₂ + c • w₂) j
        simp only [Pi.add_apply, Pi.smul_apply, mulVec, dotProduct, submatrix_apply,
          Equiv.apply_symm_apply, v, Function.comp_apply]
        congr 1
        rw [e₂.sum_comp (fun s : Fin r ⊕ Fin k ↦
          Matrix.fromBlocks Q.1 0 0 K (Sum.inr j) s * Sum.elim u₁ u₂ s)]
        simp [Fintype.sum_sum_type]
  have htop : Subsingleton ((Fin r → R) ⧸ (⊤ : Submodule R (Fin r → R))) :=
    Submodule.Quotient.subsingleton_iff.mpr rfl
  have hrange_eq : LinearMap.range (concatCols (U.1 * M * V.1) (vecToCol w)).mulVecLin =
      LinearMap.range (concatCols ((Matrix.fromBlocks Q.1 0 0 K).submatrix e₁ e₂)
        (vecToCol w)).mulVecLin := by rw [h]
  exact (matrixVecCokerEquivOfMulUnits U V M ζ).symm.trans
    ((Submodule.quotEquivOfEq _ _ hrange_eq).trans
      ((Submodule.Quotient.equiv _ _ eRow hrange).trans
        ((quotProdEquiv _ _).trans
          { toFun := Prod.snd, invFun := fun y ↦ (0, y)
            map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
            left_inv := fun ⟨x, y⟩ ↦ Prod.ext (Subsingleton.elim 0 x) rfl
            right_inv := fun _ ↦ rfl })))

end Papers.arxiv_2603_26932

end
