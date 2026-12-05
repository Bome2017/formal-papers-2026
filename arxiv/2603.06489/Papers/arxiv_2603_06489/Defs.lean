module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Bertuzzo, Alberto Ravagnani, Eitan
   Yaakobi, "The DNA Coverage Depth Problem: Duality, Weight Distributions, and Applications",
   arXiv:2603.06489, https://arxiv.org/abs/2603.06489, DOI:
   https://doi.org/10.1109/tit.2026.3744572. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Shannon
public import Mathlib.Basic.Real.Basic
public import Mathlib.Probability.ProductMeasure
public import TauCeti.InformationTheory.Coding.Equivalence
public import TauCeti.InformationTheory.Coding.InformationSet
public import TauCeti.InformationTheory.Coding.Matrix

import Mathlib.Basic.Real.ENatENNReal

/-!
# Problem Statement and Generator-Matrix Independence for DNA Coverage Depth

This module formalizes Section 2 (Problems A and B and Proposition
`independence_from_G_proposition`) of Bertuzzo–Ravagnani–Yaakobi (`arXiv:2603.06489`):

* The infinite i.i.d. uniform column-sampling probability measure `drawMeasure` on `ℕ → ι`.
* Equivalence between spanning `⊤ : Submodule F (ρ → F)`, containing all standard basis
  vectors, having drawn submatrix rank `k = Fintype.card ρ`, and having trivial shortened subcode
  `TauCeti.shorten C Sᶜ = ⊥` (for `C = G.generatedBy` with linearly independent rows).
* The random coverage time `matrixCoverageTime` and expected coverage depth
  `matrixExpectedCoverageDepth G` of a generator matrix `G`.
* Proof that `matrixExpectedCoverageDepth G` depends only on the row space `G.generatedBy`
  (`matrixExpectedCoverageDepth_eq_of_generatedBy_eq`, corresponding to Proposition
  `independence_from_G_proposition`), along with invertible left-multiplication invariance
  (`matrixExpectedCoverageDepth_mul_left`).
* The code-level expected coverage depth `expectedCoverageDepth C`, monomial-equivalence
  invariance (`expectedCoverageDepth_eq_of_isMonomialEquivalent`), and the optimal coverage depth
  `optCoverageDepth F n k` (Problem B).
-/

public section

noncomputable section

open scoped BigOperators ENNReal Matrix
open MeasureTheory ProbabilityTheory TauCeti

namespace Papers.arxiv_2603_06489

/-! ### Sampling measure and column-span characterizations -/

section MeasureAndSpan

/-- The i.i.d. uniform probability measure on infinite column-draw sequences `ω : ℕ → ι`, using
the discrete product σ-algebra `@MeasurableSpace.pi ℕ (fun _ ↦ ι) (fun _ ↦ ⊤)` without leaking
global `MeasurableSpace` instances. -/
def drawMeasure (ι : Type*) [Fintype ι] [Nonempty ι] :
    @Measure (ℕ → ι) (@MeasurableSpace.pi ℕ (fun _ ↦ ι) (fun _ ↦ ⊤)) :=
  @Measure.infinitePi ℕ (fun _ ↦ ι) (fun _ ↦ ⊤)
    (fun _ ↦ @PMF.toMeasure ι ⊤ (PMF.uniformFintype ι))

/-- Unfolding formula for `drawMeasure`. -/
theorem drawMeasure_def (ι : Type*) [Fintype ι] [Nonempty ι] :
    drawMeasure ι =
      @Measure.infinitePi ℕ (fun _ ↦ ι) (fun _ ↦ ⊤)
        (fun _ ↦ @PMF.toMeasure ι ⊤ (PMF.uniformFintype ι)) :=
  (rfl)

/-- `drawMeasure ι` is a probability measure on `ℕ → ι`. -/
theorem isProbabilityMeasure_drawMeasure (ι : Type*) [Fintype ι] [Nonempty ι] :
    @IsProbabilityMeasure (ℕ → ι) (@MeasurableSpace.pi ℕ (fun _ ↦ ι) (fun _ ↦ ⊤))
      (drawMeasure ι) := by
  let _ : MeasurableSpace ι := ⊤
  rw [drawMeasure_def]
  exact Measure.instIsProbabilityMeasureForallInfinitePi _

/-- A subset of columns spans `⊤ : Submodule F (ρ → F)` iff every standard basis vector lies in
their span. -/
theorem span_col_image_eq_top_iff_piSingle_mem {F ι ρ : Type*} [Field F] [Finite ρ]
    [DecidableEq ρ] (G : Matrix ρ ι F) (S : Set ι) :
    Submodule.span F (G.col '' S) = ⊤ ↔
      ∀ r : ρ, Pi.single r (1 : F) ∈ Submodule.span F (G.col '' S) := by
  constructor
  · intro h r
    rw [h]
    exact Submodule.mem_top
  · intro h
    refine eq_top_iff.mpr fun v _ ↦ ?_
    have hbas : ⇑(Pi.basisFun F ρ) = fun r ↦ Pi.single r (1 : F) := by
      ext i j
      simp [Pi.basisFun_apply]
    have hbasis : Submodule.span F (Set.range fun r : ρ ↦ Pi.single r (1 : F)) = ⊤ := by
      rw [← hbas]
      exact (Pi.basisFun F ρ).span_eq
    have hv : v ∈ Submodule.span F (Set.range fun r : ρ ↦ Pi.single r (1 : F)) := by
      rw [hbasis]
      exact Submodule.mem_top
    exact Submodule.span_le.mpr (Set.range_subset_iff.mpr h) hv

/-- A finite subset `S` of columns spans `⊤` iff the `ρ × S` column submatrix has rank
`Fintype.card ρ`. -/
theorem span_col_image_eq_top_iff_submatrix_rank {F ι ρ : Type*} [Field F] [Fintype ρ]
    (G : Matrix ρ ι F) (S : Finset ι) :
    Submodule.span F (G.col '' (S : Set ι)) = ⊤ ↔
      (G.submatrix id (fun j : S ↦ j.1)).rank = Fintype.card ρ := by
  let M : Matrix ρ S F := G.submatrix id (fun j : S ↦ j.1)
  have hr : M.rank = Module.finrank F (Submodule.span F (G.col '' (S : Set ι))) := by
    rw [← Matrix.rank_transpose, Matrix.rank_eq_finrank_span_row]
    have hset : Set.range Mᵀ.row = G.col '' (S : Set ι) := by
      ext v
      simp only [Set.mem_range, Set.mem_image, Finset.mem_coe, Subtype.exists]
      exact ⟨fun ⟨a, ha, hv⟩ ↦ ⟨a, ha, hv⟩, fun ⟨a, ha, hv⟩ ↦ ⟨a, ha, hv⟩⟩
    rw [hset]
  rw [hr]
  constructor
  · intro h
    rw [h, finrank_top, Module.finrank_fintype_fun_eq_card]
  · intro h
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [h, Module.finrank_fintype_fun_eq_card]

/-- Equivalence between spanning `⊤` by the first `t` drawn columns and full rank of the
`ρ × Fin t` drawn submatrix. -/
theorem span_col_drawn_eq_top_iff_submatrix_rank {F ι ρ : Type*} [Field F] [Fintype ρ]
    (G : Matrix ρ ι F) (ω : ℕ → ι) (t : ℕ) :
    Submodule.span F (G.col '' (ω '' {i : ℕ | i < t})) = ⊤ ↔
      (G.submatrix id (fun i : Fin t ↦ ω i)).rank = Fintype.card ρ := by
  let M : Matrix ρ (Fin t) F := G.submatrix id (fun i : Fin t ↦ ω i)
  have hset : Set.range Mᵀ.row = G.col '' (ω '' {i : ℕ | i < t}) := by
    ext v
    simp only [Set.mem_range, Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨ω i, ⟨i.1, i.2, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
      exact ⟨⟨i, hi⟩, rfl⟩
  have hr : M.rank =
      Module.finrank F (Submodule.span F (G.col '' (ω '' {i : ℕ | i < t}))) := by
    rw [← Matrix.rank_transpose, Matrix.rank_eq_finrank_span_row, hset]
  rw [hr]
  constructor
  · intro h
    rw [h, finrank_top, Module.finrank_fintype_fun_eq_card]
  · intro h
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [h, Module.finrank_fintype_fun_eq_card]

private lemma dual_apply_eq_dotProduct {F ρ : Type*} [Field F] [Fintype ρ] [DecidableEq ρ]
    (φ : Module.Dual F (ρ → F)) (v : ρ → F) :
    φ v = (fun r : ρ ↦ φ (Pi.single r 1)) ⬝ᵥ v := by
  have hv_sum : v = ∑ r : ρ, v r • Pi.single r (1 : F) := by
    ext r
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv_sum]
  rw [map_sum]
  simp only [map_smul, smul_eq_mul, dotProduct, mul_comm]

/-- A subset of columns of `G` spans the entire column space of `G` iff every codeword in
`G.generatedBy` vanishing on `S` is `0`. -/
theorem span_col_image_eq_span_range_iff_forall_generatedBy {F ι ρ : Type*} [Field F]
    [Fintype ρ] (G : Matrix ρ ι F) (S : Set ι) :
    Submodule.span F (G.col '' S) = Submodule.span F (Set.range G.col) ↔
      ∀ x ∈ G.generatedBy, (∀ j ∈ S, x j = 0) → x = 0 := by
  classical
  have hle : Submodule.span F (G.col '' S) ≤ Submodule.span F (Set.range G.col) :=
    Submodule.span_mono (Set.image_subset_range _ _)
  constructor
  · intro heq x hx hS
    rw [Matrix.mem_generatedBy_iff] at hx
    obtain ⟨a, rfl⟩ := hx
    have hker : ∀ v ∈ Submodule.span F (G.col '' S), a ⬝ᵥ v = 0 := by
      intro v hv
      induction hv using Submodule.span_induction with
      | mem u hu =>
        obtain ⟨j, hj, rfl⟩ := hu
        simpa [Matrix.vecMul_apply] using hS j hj
      | zero => simp
      | add u w _ _ hu hw => simp [dotProduct_add, hu, hw]
      | smul c u _ hu => simp [dotProduct_smul, hu]
    ext j
    have hj_mem : G.col j ∈ Submodule.span F (G.col '' S) := by
      rw [heq]
      exact Submodule.subset_span (Set.mem_range_self j)
    simpa [Matrix.vecMul_apply] using hker (G.col j) hj_mem
  · intro hvanish
    refine le_antisymm hle ?_
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    by_contra hnot
    obtain ⟨φ, hφ_ne, hφ_zero⟩ :=
      Submodule.exists_dual_map_eq_bot_of_notMem hnot inferInstance
    let a : ρ → F := fun r ↦ φ (Pi.single r 1)
    have hφ_dot : ∀ v : ρ → F, φ v = a ⬝ᵥ v := dual_apply_eq_dotProduct φ
    have hx_vanish : ∀ i ∈ S, (a ᵥ* G) i = 0 := by
      intro i hi
      have hmem : G.col i ∈ Submodule.span F (G.col '' S) :=
        Submodule.subset_span ⟨i, hi, rfl⟩
      have hzero : φ (G.col i) = 0 := by
        have hm : φ (G.col i) ∈ Submodule.map φ (Submodule.span F (G.col '' S)) :=
          Submodule.mem_map_of_mem hmem
        rw [hφ_zero, Submodule.mem_bot] at hm
        exact hm
      rw [hφ_dot] at hzero
      simpa [Matrix.vecMul_apply] using hzero
    have hx0 := hvanish (a ᵥ* G) (Matrix.mem_generatedBy_iff.mpr ⟨a, rfl⟩) hx_vanish
    have hj0 : φ (G.col j) = 0 := by
      rw [hφ_dot]
      have := congrFun hx0 j
      simpa [Matrix.vecMul_apply] using this
    exact hφ_ne hj0

/-- When `G` has linearly independent rows, the columns of `G` span all of `ρ → F`. -/
theorem span_range_col_eq_top_of_linearIndependent_row {F ι ρ : Type*} [Field F] [Finite ρ]
    (G : Matrix ρ ι F) (hli : LinearIndependent F G.row) :
    Submodule.span F (Set.range G.col) = ⊤ := by
  classical
  let _ : Fintype ρ := Fintype.ofFinite ρ
  refine eq_top_iff.mpr fun v _ ↦ ?_
  by_contra hnot
  obtain ⟨φ, hφ_ne, hφ_zero⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hnot inferInstance
  let a : ρ → F := fun r ↦ φ (Pi.single r 1)
  have hφ_dot : ∀ w : ρ → F, φ w = a ⬝ᵥ w := dual_apply_eq_dotProduct φ
  have hsum_zero : ∑ r : ρ, a r • G.row r = 0 := by
    ext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    have hmem : G.col j ∈ Submodule.span F (Set.range G.col) :=
      Submodule.subset_span (Set.mem_range_self j)
    have hm : φ (G.col j) ∈ Submodule.map φ (Submodule.span F (Set.range G.col)) :=
      Submodule.mem_map_of_mem hmem
    rw [hφ_zero, Submodule.mem_bot, hφ_dot] at hm
    simpa [dotProduct, Matrix.col_apply, Matrix.row_apply] using hm
  have ha0 : a = 0 := funext (Fintype.linearIndependent_iff.mp hli a hsum_zero)
  apply hφ_ne
  rw [hφ_dot, ha0, zero_dotProduct]

/-- When `G` has linearly independent rows, a column subset `S` spans `⊤` iff shortening
`G.generatedBy` to `Sᶜ` gives `⊥`. -/
theorem span_col_image_eq_top_iff_shorten_compl_eq_bot {F ι ρ : Type*} [Field F]
    [Fintype ρ] (G : Matrix ρ ι F) (hli : LinearIndependent F G.row) (S : Set ι) :
    Submodule.span F (G.col '' S) = ⊤ ↔ TauCeti.shorten G.generatedBy Sᶜ = ⊥ := by
  rw [← span_range_col_eq_top_of_linearIndependent_row G hli,
    span_col_image_eq_span_range_iff_forall_generatedBy]
  constructor
  · intro h
    refine (Submodule.eq_bot_iff _).mpr fun y hy ↦ ?_
    obtain ⟨x, hx, hx0, hxy⟩ := TauCeti.mem_shorten.mp hy
    have hS : ∀ j ∈ S, x j = 0 := fun j hj ↦ hx0 j (by simpa using hj)
    have hx_eq := h x hx hS
    ext ⟨j, hj⟩
    rw [← hxy ⟨j, hj⟩, hx_eq]
    rfl
  · intro hbot x hx hS
    let y : ↥(Sᶜ) → F := fun j ↦ x j.1
    have hy : y ∈ TauCeti.shorten G.generatedBy Sᶜ := by
      refine TauCeti.mem_shorten.mpr ⟨x, hx, ?_, fun _ ↦ rfl⟩
      intro i hi
      exact hS i (by simpa using hi)
    rw [hbot, Submodule.mem_bot] at hy
    ext j
    by_cases hj : j ∈ S
    · exact hS j hj
    · exact congrFun hy ⟨j, hj⟩

/-- When `G` has linearly independent rows, a column subset `S` spans `⊤` iff puncturing
`G.generatedBy` to `S` preserves dimension. -/
theorem span_col_image_eq_top_iff_finrank_puncture {F ι ρ : Type*} [Field F]
    [Finite ι] [Fintype ρ] (G : Matrix ρ ι F) (hli : LinearIndependent F G.row) (S : Set ι) :
    Submodule.span F (G.col '' S) = ⊤ ↔
      Module.finrank F (TauCeti.puncture G.generatedBy S) = Module.finrank F G.generatedBy := by
  rw [span_col_image_eq_top_iff_shorten_compl_eq_bot G hli S]
  have hdim := TauCeti.finrank_puncture_add_finrank_shorten_compl G.generatedBy S
  constructor
  · intro h
    rw [h, finrank_bot, add_zero] at hdim
    exact hdim
  · intro h
    have hzero : Module.finrank F (TauCeti.shorten G.generatedBy Sᶜ) = 0 := by omega
    exact Submodule.finrank_eq_zero.mp hzero

end MeasureAndSpan

/-! ### Coverage time, expected coverage depth, and generator-matrix independence -/

section CoverageDepth

/-- The random stopping time `τ_G(ω) : ℕ∞` at which the drawn columns `{ω 0, ..., ω (t-1)}`
first span `⊤ : Submodule F (ρ → F)`. -/
def matrixCoverageTime {F ι ρ : Type*} [Field F] (G : Matrix ρ ι F)
    (ω : ℕ → ι) : ℕ∞ :=
  ⨅ (t : ℕ) (_ : Submodule.span F (G.col '' (ω '' {i : ℕ | i < t})) = ⊤), (t : ℕ∞)

/-- Unfolding formula for `matrixCoverageTime`. -/
theorem matrixCoverageTime_def {F ι ρ : Type*} [Field F] (G : Matrix ρ ι F)
    (ω : ℕ → ι) :
    matrixCoverageTime G ω =
      ⨅ (t : ℕ) (_ : Submodule.span F (G.col '' (ω '' {i : ℕ | i < t})) = ⊤), (t : ℕ∞) :=
  (rfl)

/-- `t < matrixCoverageTime G ω` holds iff the first `t` drawn columns do not yet span `⊤`. -/
theorem natCast_lt_matrixCoverageTime_iff {F ι ρ : Type*} [Field F]
    (G : Matrix ρ ι F) (ω : ℕ → ι) (t : ℕ) :
    (t : ℕ∞) < matrixCoverageTime G ω ↔
      Submodule.span F (G.col '' (ω '' {i : ℕ | i < t})) ≠ ⊤ := by
  have hlt_iff : (t : ℕ∞) + 1 ≤ matrixCoverageTime G ω ↔ (t : ℕ∞) < matrixCoverageTime G ω :=
    ENat.add_one_le_iff (WithTop.coe_ne_top : (t : ℕ∞) ≠ ⊤)
  rw [← hlt_iff, matrixCoverageTime_def, le_iInf_iff]
  constructor
  · intro h htop
    have hle := (le_iInf_iff.mp (h t)) htop
    norm_cast at hle
    omega
  · intro hne s
    refine le_iInf fun htop ↦ ?_
    have hlt : t < s := by
      by_contra hle
      have hsub : ω '' {i : ℕ | i < s} ⊆ ω '' {i : ℕ | i < t} :=
        Set.image_mono fun i hi ↦ lt_of_lt_of_le hi (not_lt.mp hle)
      have hspan : Submodule.span F (G.col '' (ω '' {i : ℕ | i < s})) ≤
          Submodule.span F (G.col '' (ω '' {i : ℕ | i < t})) :=
        Submodule.span_mono (Set.image_mono hsub)
      rw [htop] at hspan
      exact hne (eq_top_iff.mpr hspan)
    norm_cast

/-- The stopping-time indicator `{ω | span (G.col '' drawn t) = ⊤}` is measurable. -/
theorem measurableSet_span_col_drawn_eq_top {F ι ρ : Type*} [Field F] [Finite ι]
    (G : Matrix ρ ι F) (t : ℕ) :
    @MeasurableSet (ℕ → ι) (@MeasurableSpace.pi ℕ (fun _ ↦ ι) (fun _ ↦ ⊤))
      {ω : ℕ → ι | Submodule.span F (G.col '' (ω '' {i : ℕ | i < t})) = ⊤} := by
  let _ : MeasurableSpace ι := ⊤
  let _ : Fintype ι := Fintype.ofFinite ι
  let φ : (ℕ → ι) → (Fin t → ι) := fun ω i ↦ ω i.1
  let S : Set (Fin t → ι) :=
    {v : Fin t → ι | Submodule.span F (G.col '' Set.range v) = ⊤}
  have hmeas_φ : Measurable φ := Measurable.of_eval fun i ↦ measurable_pi_apply i.1
  have hmeas_S : MeasurableSet S := by
    let _ : MeasurableSpace (Fin t → ι) := MeasurableSpace.pi
    have hpt : ∀ v : Fin t → ι, MeasurableSet ({v} : Set (Fin t → ι)) := fun v ↦ by
      rw [← Set.univ_pi_singleton]
      exact MeasurableSet.univ_pi fun _ ↦ trivial
    have _ : MeasurableSingletonClass (Fin t → ι) := ⟨hpt⟩
    exact (Set.to_countable S).measurableSet
  have heq : {ω : ℕ → ι | Submodule.span F (G.col '' (ω '' {i : ℕ | i < t})) = ⊤} =
      φ ⁻¹' S := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, S, φ]
    have himg : ω '' {i : ℕ | i < t} = Set.range (fun i : Fin t ↦ ω i.1) := by
      ext j
      simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_range]
      exact ⟨fun ⟨i, hi, h⟩ ↦ ⟨⟨i, hi⟩, h⟩, fun ⟨i, h⟩ ↦ ⟨i.1, i.2, h⟩⟩
    rw [himg]
  rw [heq]
  exact hmeas_S.preimage hmeas_φ

/-- Layer-cake expansion of `ENat.toENNReal (matrixCoverageTime G ω)` as a series of stopping
indicators. -/
theorem toENNReal_matrixCoverageTime_eq_tsum {F ι ρ : Type*} [Field F]
    (G : Matrix ρ ι F) (ω : ℕ → ι) :
    ENat.toENNReal (matrixCoverageTime G ω) =
      ∑' t : ℕ, {ω' : ℕ → ι | (t : ℕ∞) < matrixCoverageTime G ω'}.indicator (fun _ ↦ 1) ω := by
  cases hτ : matrixCoverageTime G ω with
  | top =>
    simp only [ENat.toENNReal_top]
    have h1 : ∀ t : ℕ,
        {ω' : ℕ → ι | (t : ℕ∞) < matrixCoverageTime G ω'}.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω =
          1 := fun t ↦ by
      rw [Set.indicator_of_mem]
      simp [hτ]
    simp_rw [h1]
    exact (ENNReal.tsum_const_eq_top_of_ne_zero (α := ℕ) one_ne_zero).symm
  | coe k =>
    simp only [ENat.toENNReal_coe]
    have hiff : ∀ t : ℕ,
        {ω' : ℕ → ι | (t : ℕ∞) < matrixCoverageTime G ω'}.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω =
          if t < k then 1 else 0 := fun t ↦ by
      by_cases ht : t < k
      · simp [Set.indicator, hτ, ht]
      · simp [Set.indicator, hτ, ht]
    simp_rw [hiff]
    rw [tsum_eq_sum (s := Finset.range k) fun t ht ↦ by
      simp [Finset.mem_range.not.mp ht]]
    have hsum1 : ∀ t ∈ Finset.range k, (if t < k then (1 : ℝ≥0∞) else 0) = 1 :=
      fun t ht ↦ ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mp ht) h
    rw [Finset.sum_congr rfl hsum1]
    simp

/-- `fun ω ↦ ENat.toENNReal (matrixCoverageTime G ω)` is measurable for the product discrete
σ-algebra. -/
theorem measurable_toENNReal_matrixCoverageTime {F ι ρ : Type*} [Field F] [Finite ι]
    (G : Matrix ρ ι F) :
    @Measurable (ℕ → ι) ℝ≥0∞ (@MeasurableSpace.pi ℕ (fun _ ↦ ι) (fun _ ↦ ⊤)) _
      fun ω ↦ ENat.toENNReal (matrixCoverageTime G ω) := by
  let _ : MeasurableSpace ι := ⊤
  have hfun : (fun ω ↦ ENat.toENNReal (matrixCoverageTime G ω)) =
      fun ω ↦ ∑' t : ℕ,
        {ω' : ℕ → ι | Submodule.span F (G.col '' (ω' '' {i : ℕ | i < t})) ≠ ⊤}.indicator
          (fun _ ↦ (1 : ℝ≥0∞)) ω := by
    ext ω
    rw [toENNReal_matrixCoverageTime_eq_tsum]
    congr 1 with t
    simp_rw [natCast_lt_matrixCoverageTime_iff]
  rw [hfun]
  refine Measurable.tsum fun t ↦ ?_
  exact measurable_const.indicator (measurableSet_span_col_drawn_eq_top G t).compl

/-- `matrixCoverageTime G ω` depends only on the generated code `G.generatedBy` when `G` has
linearly independent rows. -/
theorem matrixCoverageTime_eq_of_generatedBy_eq {F ι ρ ρ' : Type*} [Field F]
    [Fintype ρ] [Fintype ρ'] {G : Matrix ρ ι F} {G' : Matrix ρ' ι F}
    (hli : LinearIndependent F G.row) (hli' : LinearIndependent F G'.row)
    (hgen : G.generatedBy = G'.generatedBy) (ω : ℕ → ι) :
    matrixCoverageTime G ω = matrixCoverageTime G' ω := by
  simp only [matrixCoverageTime_def,
    span_col_image_eq_top_iff_shorten_compl_eq_bot G hli,
    span_col_image_eq_top_iff_shorten_compl_eq_bot G' hli', hgen]

/-- Expected coverage depth `𝔼[G]` of a generator matrix `G` under uniform i.i.d. column sampling.
-/
def matrixExpectedCoverageDepth {F ι ρ : Type*} [Field F] [Fintype ι] [Nonempty ι]
    (G : Matrix ρ ι F) : ℝ :=
  (@MeasureTheory.lintegral (ℕ → ι) (@MeasurableSpace.pi ℕ (fun _ ↦ ι) (fun _ ↦ ⊤))
    (drawMeasure ι) fun ω ↦ ENat.toENNReal (matrixCoverageTime G ω)).toReal

/-- Unfolding formula for `matrixExpectedCoverageDepth`. -/
theorem matrixExpectedCoverageDepth_def {F ι ρ : Type*} [Field F] [Fintype ι] [Nonempty ι]
    (G : Matrix ρ ι F) :
    matrixExpectedCoverageDepth G =
      (@MeasureTheory.lintegral (ℕ → ι) (@MeasurableSpace.pi ℕ (fun _ ↦ ι) (fun _ ↦ ⊤))
        (drawMeasure ι) fun ω ↦ ENat.toENNReal (matrixCoverageTime G ω)).toReal :=
  (rfl)

/-- `matrixExpectedCoverageDepth G` is always nonnegative. -/
theorem matrixExpectedCoverageDepth_nonneg {F ι ρ : Type*} [Field F] [Fintype ι] [Nonempty ι]
    (G : Matrix ρ ι F) : 0 ≤ matrixExpectedCoverageDepth G :=
  ENNReal.toReal_nonneg

/-- **Proposition (`independence_from_G_proposition`)**: generator matrices with linearly
independent rows that generate the same linear code have the same expected coverage depth. -/
theorem matrixExpectedCoverageDepth_eq_of_generatedBy_eq {F ι ρ ρ' : Type*} [Field F]
    [Fintype ι] [Nonempty ι] [Fintype ρ] [Fintype ρ'] {G : Matrix ρ ι F} {G' : Matrix ρ' ι F}
    (hli : LinearIndependent F G.row) (hli' : LinearIndependent F G'.row)
    (hgen : G.generatedBy = G'.generatedBy) :
    matrixExpectedCoverageDepth G = matrixExpectedCoverageDepth G' := by
  simp only [matrixExpectedCoverageDepth_def,
    matrixCoverageTime_eq_of_generatedBy_eq hli hli' hgen]

/-- Left multiplication by an invertible matrix `A` preserves `matrixExpectedCoverageDepth G`. -/
theorem matrixExpectedCoverageDepth_mul_left {F ι ρ : Type*} [Field F] [Fintype ι] [Nonempty ι]
    [Fintype ρ] [DecidableEq ρ] {A : Matrix ρ ρ F} (hA : IsUnit A) (G : Matrix ρ ι F) :
    matrixExpectedCoverageDepth (A * G) = matrixExpectedCoverageDepth G := by
  obtain ⟨u, hu⟩ := hA
  let e : (ρ → F) ≃ₗ[F] (ρ → F) :=
    { toFun := fun v ↦ A *ᵥ v
      invFun := fun v ↦ (u⁻¹ : Matrix ρ ρ F) *ᵥ v
      map_add' := fun v w ↦ Matrix.mulVec_add A v w
      map_smul' := fun c v ↦ Matrix.mulVec_smul A c v
      left_inv := fun v ↦ by
        dsimp only
        rw [Matrix.mulVec_mulVec, ← hu]
        simp
      right_inv := fun v ↦ by
        dsimp only
        rw [Matrix.mulVec_mulVec, ← hu]
        simp }
  have hcol : ∀ j : ι, (A * G).col j = e (G.col j) := fun j ↦ by
    ext r
    simp [e, Matrix.mul_apply, Matrix.mulVec_apply, dotProduct]
  have htime : ∀ ω : ℕ → ι, matrixCoverageTime (A * G) ω = matrixCoverageTime G ω := by
    intro ω
    simp only [matrixCoverageTime_def]
    congr 1 with t
    have himg : (A * G).col '' (ω '' {i : ℕ | i < t}) =
        e '' (G.col '' (ω '' {i : ℕ | i < t})) := by
      ext v
      simp only [Set.mem_image, exists_exists_and_eq_and, hcol]
    have hspan : Submodule.span F (e '' (G.col '' (ω '' {i : ℕ | i < t}))) =
        Submodule.map e.toLinearMap (Submodule.span F (G.col '' (ω '' {i : ℕ | i < t}))) :=
      (Submodule.map_span e.toLinearMap _).symm
    have hiff : Submodule.span F (e '' (G.col '' (ω '' {i : ℕ | i < t}))) = ⊤ ↔
        Submodule.span F (G.col '' (ω '' {i : ℕ | i < t})) = ⊤ := by
      rw [hspan, Submodule.map_eq_top_iff]
    simp_rw [himg, hiff]
  simp only [matrixExpectedCoverageDepth_def, htime]

/-- Expected coverage depth `𝔼[𝒞]` of a linear code `𝒞 ≤ ι → F`, defined via any full-row-rank
generator matrix of `𝒞`. -/
def expectedCoverageDepth {F ι : Type*} [Field F] [Fintype ι] [Nonempty ι]
    (C : LinearCode F ι) : ℝ :=
  matrixExpectedCoverageDepth (Classical.choose (TauCeti.LinearCode.exists_isGeneratorMatrix C))

/-- `expectedCoverageDepth C` agrees with `matrixExpectedCoverageDepth G` for every full-row-rank
generator matrix `G` of `C`. -/
theorem expectedCoverageDepth_eq_matrixExpectedCoverageDepth {F ι ρ : Type*} [Field F]
    [Fintype ι] [Nonempty ι] [Fintype ρ] {C : LinearCode F ι} {G : Matrix ρ ι F}
    (hG : C.IsGeneratorMatrix G) (hli : LinearIndependent F G.row) :
    expectedCoverageDepth C = matrixExpectedCoverageDepth G := by
  have hspec := Classical.choose_spec (TauCeti.LinearCode.exists_isGeneratorMatrix C)
  have h1 : (Classical.choose (TauCeti.LinearCode.exists_isGeneratorMatrix C)).generatedBy = C :=
    (TauCeti.LinearCode.isGeneratorMatrix_def C _).mp hspec.1
  have h2 : G.generatedBy = C := (TauCeti.LinearCode.isGeneratorMatrix_def C G).mp hG
  exact matrixExpectedCoverageDepth_eq_of_generatedBy_eq hspec.2 hli (h1.trans h2.symm)

/-- `expectedCoverageDepth C` is always nonnegative. -/
theorem expectedCoverageDepth_nonneg {F ι : Type*} [Field F] [Fintype ι] [Nonempty ι]
    (C : LinearCode F ι) : 0 ≤ expectedCoverageDepth C :=
  matrixExpectedCoverageDepth_nonneg _

/-- Scaling and permuting coordinates preserves `expectedCoverageDepth`. -/
theorem expectedCoverageDepth_eq_of_isMonomialEquivalent {F ι κ : Type*} [Field F]
    [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ] {C : LinearCode F ι}
    {D : LinearCode F κ} (h : IsMonomialEquivalent C D) :
    expectedCoverageDepth C = expectedCoverageDepth D := by
  obtain ⟨u, e, hmap⟩ := TauCeti.isMonomialEquivalent_iff.mp h
  obtain ⟨G, hG, hli⟩ := TauCeti.LinearCode.exists_isGeneratorMatrix C
  have hGC : G.generatedBy = C := (TauCeti.LinearCode.isGeneratorMatrix_def C G).mp hG
  let G' : Matrix (Fin (Module.finrank F C)) κ F :=
    Matrix.of fun r j ↦ (u (e.symm j) : F) * G r (e.symm j)
  have hvec : ∀ a : Fin (Module.finrank F C) → F,
      a ᵥ* G' = monomialEquiv u e (a ᵥ* G) := fun a ↦ by
    ext j
    simp only [Matrix.vecMul_apply, dotProduct, monomialEquiv_apply, G']
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [Matrix.col_apply, Matrix.of_apply]
    ring
  have hG' : D.IsGeneratorMatrix G' := by
    rw [TauCeti.LinearCode.isGeneratorMatrix_def, ← hmap]
    ext y
    simp only [Matrix.mem_generatedBy_iff, Submodule.mem_map, LinearEquiv.coe_coe, ← hGC]
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨a ᵥ* G, ⟨a, rfl⟩, (hvec a).symm⟩
    · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
      exact ⟨a, hvec a⟩
  have hli' : LinearIndependent F G'.row := by
    have hrow : G'.row = fun r ↦ monomialEquiv u e (G.row r) := by
      ext r j
      simp [G', monomialEquiv_apply]
    rw [hrow]
    exact hli.map' (monomialEquiv u e : (ι → F) →ₗ[F] (κ → F))
      (LinearEquiv.ker (monomialEquiv u e))
  rw [expectedCoverageDepth_eq_matrixExpectedCoverageDepth hG hli,
    expectedCoverageDepth_eq_matrixExpectedCoverageDepth hG' hli']
  have hcol_span : ∀ S : Set ι,
      Submodule.span F (G'.col '' (e '' S)) = Submodule.span F (G.col '' S) := by
    intro S
    refine le_antisymm ?_ ?_
    · rw [Submodule.span_le]
      rintro _ ⟨_, ⟨i, hi, rfl⟩, rfl⟩
      have heq : G'.col (e i) = (u i : F) • G.col i := by
        ext r
        simp [G']
      rw [heq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨i, hi, rfl⟩
      have heq : G.col i = ((u i : F)⁻¹) • G'.col (e i) := by
        ext r
        simp only [Pi.smul_apply, smul_eq_mul, Matrix.col_apply, G', Matrix.of_apply,
          Equiv.symm_apply_apply, inv_mul_cancel_left₀ (u i).ne_zero]
      rw [heq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨e i, ⟨i, hi, rfl⟩, rfl⟩)
  let φ : (ℕ → ι) → (ℕ → κ) := fun ω n ↦ e (ω n)
  have htime : ∀ ω : ℕ → ι, matrixCoverageTime G' (φ ω) = matrixCoverageTime G ω := by
    intro ω
    simp only [matrixCoverageTime_def]
    congr 1 with t
    have himg : (φ ω) '' {i : ℕ | i < t} = e '' (ω '' {i : ℕ | i < t}) := by
      change (e ∘ ω) '' {i : ℕ | i < t} = e '' (ω '' {i : ℕ | i < t})
      exact Set.image_comp e ω {i : ℕ | i < t}
    rw [himg, hcol_span]
  let _ : MeasurableSpace ι := ⊤
  let _ : MeasurableSpace κ := ⊤
  have he_meas : Measurable e := measurable_of_countable e
  have hφ_meas : Measurable φ := Measurable.of_eval fun n ↦ he_meas.comp (measurable_pi_apply n)
  have hmap_single : Measure.map e (PMF.uniformFintype ι).toMeasure =
      (PMF.uniformFintype κ).toMeasure := by
    rw [PMF.toMeasure_map _ _ he_meas]
    congr 1
    ext y
    rw [PMF.map_apply, tsum_eq_single (e.symm y)]
    · simp only [Equiv.apply_symm_apply, ↓reduceIte, PMF.uniformFintype_apply,
        Fintype.card_congr e]
    · intro x hx
      split_ifs with hxy
      · exact absurd (by simp [hxy]) hx
      · rfl
  have hmap_draw : Measure.map φ (drawMeasure ι) = drawMeasure κ := by
    rw [drawMeasure_def, drawMeasure_def, Measure.infinitePi_map_pi _ fun _ ↦ he_meas]
    simp_rw [hmap_single]
  simp only [matrixExpectedCoverageDepth_def]
  rw [← hmap_draw, MeasureTheory.lintegral_map (measurable_toENNReal_matrixCoverageTime G') hφ_meas]
  simp_rw [htime]

/-- Coordinate reindexing preserves `expectedCoverageDepth`. -/
theorem expectedCoverageDepth_reindex {F ι κ : Type*} [Field F]
    [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ] (C : LinearCode F ι) (e : κ ≃ ι) :
    expectedCoverageDepth (reindex C e) = expectedCoverageDepth C :=
  expectedCoverageDepth_eq_of_isMonomialEquivalent
    (isPermutationEquivalent_reindex C e).isMonomialEquivalent

/-- **Problem B (`second_problem`)**: minimum expected coverage depth among all `k`-dimensional
linear codes of length `n` over `F`. -/
def optCoverageDepth (F : Type*) [Field F] (n k : ℕ) [NeZero n] : ℝ :=
  sInf { r : ℝ | ∃ C : LinearCode F (Fin n), Module.finrank F C = k ∧ r = expectedCoverageDepth C }

/-- Unfolding formula for `optCoverageDepth`. -/
theorem optCoverageDepth_def (F : Type*) [Field F] (n k : ℕ) [NeZero n] :
    optCoverageDepth F n k =
      sInf { r : ℝ |
        ∃ C : LinearCode F (Fin n), Module.finrank F C = k ∧ r = expectedCoverageDepth C } :=
  (rfl)

/-- Every `k`-dimensional linear code of length `n` has expected coverage depth at least
`optCoverageDepth F n k`. -/
theorem optCoverageDepth_le {F : Type*} [Field F] {n k : ℕ} [NeZero n]
    {C : LinearCode F (Fin n)} (hdim : Module.finrank F C = k) :
    optCoverageDepth F n k ≤ expectedCoverageDepth C := by
  refine csInf_le ⟨0, ?_⟩ ⟨C, hdim, rfl⟩
  rintro _ ⟨D, _, rfl⟩
  exact expectedCoverageDepth_nonneg D

/-- Existence of a `k`-dimensional linear code in `Fin n → F` whenever `k ≤ n`. -/
theorem exists_linearCode_finrank_eq {F : Type*} [Field F] {n k : ℕ} (hk : k ≤ n) :
    ∃ C : LinearCode F (Fin n), Module.finrank F C = k := by
  let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i.1 < k
  let f : Fin k → Fin n := fun i ↦ ⟨i.1, lt_of_lt_of_le i.2 hk⟩
  have hf_inj : Function.Injective f := fun a b h ↦ by
    have hv : (f a).1 = (f b).1 := congrArg Fin.val h
    exact Fin.ext hv
  have hS : S.card = k := by
    have hinj : Finset.image f Finset.univ = S := by
      ext j
      simp only [Finset.mem_image, Finset.mem_univ, true_and, S, Finset.mem_filter, f]
      exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ i.2, fun hj ↦ ⟨⟨j.1, hj⟩, Fin.ext rfl⟩⟩
    rw [← hinj, Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
  refine ⟨Submodule.span F (Set.range fun i : S ↦ Pi.single i.1 (1 : F)), ?_⟩
  have hbas : (⇑(Pi.basisFun F (Fin n))) = fun i : Fin n ↦ Pi.single i (1 : F) := by
    ext i j
    simp [Pi.basisFun_apply]
  have hli : LinearIndependent F (fun i : S ↦ (Pi.single i.1 (1 : F) : Fin n → F)) := by
    have hli0 := (Pi.basisFun F (Fin n)).linearIndependent.comp
      (Subtype.val : S → Fin n) Subtype.val_injective
    simpa [Function.comp_def, hbas] using hli0
  rw [finrank_span_eq_card hli, Fintype.card_coe, hS]

/-- Over a finite field `F`, `optCoverageDepth F n k` is attained by some `k`-dimensional code
whenever `k ≤ n`. -/
theorem exists_linearCode_expectedCoverageDepth_eq_opt {F : Type*} [Field F] [Finite F]
    {n k : ℕ} [NeZero n] (hk : k ≤ n) :
    ∃ C : LinearCode F (Fin n),
      Module.finrank F C = k ∧ expectedCoverageDepth C = optCoverageDepth F n k := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  let _ : Finite (LinearCode F (Fin n)) :=
    Finite.of_injective (fun C : LinearCode F (Fin n) ↦ (C : Set (Fin n → F))) SetLike.coe_injective
  let _ : Fintype (LinearCode F (Fin n)) := Fintype.ofFinite _
  let s : Finset (LinearCode F (Fin n)) :=
    Finset.univ.filter fun C : LinearCode F (Fin n) ↦ Module.finrank F C = k
  obtain ⟨C₀, hC₀⟩ := exists_linearCode_finrank_eq (F := F) hk
  have hs_ne : s.Nonempty := ⟨C₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hC₀⟩⟩
  obtain ⟨Cmin, hCmin, hle⟩ := Finset.exists_min_image s expectedCoverageDepth hs_ne
  have hCmin_dim : Module.finrank F Cmin = k := (Finset.mem_filter.mp hCmin).2
  refine ⟨Cmin, hCmin_dim, le_antisymm ?_ (optCoverageDepth_le hCmin_dim)⟩
  refine le_csInf ⟨expectedCoverageDepth C₀, ⟨C₀, hC₀, rfl⟩⟩ ?_
  rintro _ ⟨D, hD, rfl⟩
  exact hle D (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hD⟩)

end CoverageDepth

end Papers.arxiv_2603_06489
