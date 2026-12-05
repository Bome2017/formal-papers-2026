module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fredrik Dahlqvist, Mohamed Hamza Bandukara,
   Niki Omidvari, "Exact Evaluation of Probabilistic Programs with Cylindrical Algebraic
   Decomposition", arXiv:2606.24514 (v1), https://arxiv.org/abs/2606.24514v1, DOI:
   https://doi.org/10.1007/978-3-032-35298-9_5. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Papers.arxiv_2606_24514.Defs
public import TauCeti.Geometry.RealAlgebraic.CAD.Basic
public import TauCeti.Geometry.RealAlgebraic.CAD.Partition
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Basic
public import TauCeti.Geometry.RealAlgebraic.Stack.Basic

import Mathlib.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.MvPolynomialZeroLocus

/-!
# CAD Measurability, Slicing, Open-Cell Reduction, and Iterated Sector Integration

This module develops the measure-theoretic and geometric integration machinery for cylindrical
algebraic decompositions (CADs) used in Section 2 (`sections/cad.tex`) of
*Exact Evaluation of Probabilistic Programs with Cylindrical Algebraic Decomposition*
(`arXiv:2606.24514v1`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2606_24514.isSemialgebraic_measurableSet`: every semialgebraic subset of `ℝⁿ` is
  Borel measurable.
- `Papers.arxiv_2606_24514.volume_image_cylinder_sectionSet_eq_zero`,
  `Papers.arxiv_2606_24514.volume_preimage_tail_eq_zero`,
  `Papers.arxiv_2606_24514.volume_of_mem_stackCells_eq_zero_of_base`,
  `Papers.arxiv_2606_24514.setIntegral_stackCells_eq_sum_sectors`: Lebesgue nullity of CAD
  section cells and lower-dimensional cylinders, reducing cylinder integrals to sums over sectors.
- `Papers.arxiv_2606_24514.IsCAD.isOpen_or_volume_eq_zero`,
  `Papers.arxiv_2606_24514.IsCAD.setIntegral_sUnion_eq_sum_open`: every cell of a CAD is either
  open or Lebesgue-null, so integrals over unions of CAD cells reduce to sums over open cells.
- `Papers.arxiv_2606_24514.cadSliceSnoc`, `Papers.arxiv_2606_24514.IsCAD.fiber_snoc`,
  `Papers.arxiv_2606_24514.jointSlice_isOpen_or_volume_eq_zero`,
  `Papers.arxiv_2606_24514.setIntegral_jointSlice_sUnion_eq_sum_open`: slicing a `(k + 1)`-CAD
  at the base threshold coordinate `Fin.last k` yields a `k`-CAD, transferring the open-cell
  integral decomposition along `jointEmbed t`.
- `Papers.arxiv_2606_24514.sectorFiber`,
  `Papers.arxiv_2606_24514.setIntegral_image_cylinder_eq_iterated`,
  `Papers.arxiv_2606_24514.setIntegral_image_cylinder_sectorSet_eq_iterated`: Fubini-based
  iterated-integral decomposition of CAD sector integrals matching `\label{eq:CAD_CDF}` (for
  bounded, lower unbounded, upper unbounded, and full-line sectors, including factorized product
  densities).

## Source correspondence

- Section 2 (`\label{sec:prelim}` in `sections/cad.tex`, lines 73–88):
  measure-zero elimination of CAD section cells and cells above them, threshold-coordinate CAD
  slicing, reduction of CAD integrals to full-dimensional open cells, and nested iterated sector
  integration.

## Formalization Notes

None.
-/

public section

open Function MeasureTheory Set

namespace Papers.arxiv_2606_24514

/-! ### Semialgebraic measurability, section nullity, and stack-cell integral reduction -/

/-- Every semialgebraic subset of `Fin n → ℝ` is Borel measurable. -/
theorem isSemialgebraic_measurableSet {n : ℕ} {s : Set (Fin n → ℝ)}
    (hs : TauCeti.IsSemialgebraic s) : MeasurableSet s :=
  hs.induction
    (fun p ↦ MvPolynomial.measurableSet_setOfPred_eval_eq_zero p)
    (fun p ↦ (isOpen_lt continuous_const (MvPolynomial.continuous_eval p)).measurableSet)
    (fun _ _ ih ↦ ih.compl)
    (fun _ _ _ _ ih₁ ih₂ ↦ ih₁.union ih₂)

/-- Every section cell `TauCeti.cylinder C '' TauCeti.sectionSet θ i` over any base set
`C : Set (Fin n → ℝ)` defined by a continuous function `θ i : C → ℝ` has Lebesgue measure `0`
in `Fin (n + 1) → ℝ`. -/
theorem volume_image_cylinder_sectionSet_eq_zero {n k : ℕ} {C : Set (Fin n → ℝ)}
    {θ : Fin k → C → ℝ} (i : Fin k) (hc : Continuous (θ i)) :
    (volume : Measure (Fin (n + 1) → ℝ)) (TauCeti.cylinder C '' TauCeti.sectionSet θ i) = 0 := by
  obtain ⟨F, hFclosed, hFpre⟩ :=
    TauCeti.isEmbedding_cylinder.isInducing.isClosed_iff.mp (TauCeti.isClosed_sectionSet hc)
  let e : ℝ × (Fin n → ℝ) ≃ᵐ (Fin (n + 1) → ℝ) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm
  have he : MeasurePreserving e ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ)))
      (volume : Measure (Fin (n + 1) → ℝ)) :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ (volume : Measure ℝ)) 0).symm
  let T : Set (ℝ × (Fin n → ℝ)) := e ⁻¹' F
  have hT : MeasurableSet T := e.measurable hFclosed.measurableSet
  let B : Set (Fin n → ℝ) := {x : Fin n → ℝ | volume ((Prod.mk · x) ⁻¹' T) = 0}
  have hB : MeasurableSet B :=
    (measurable_measure_prodMk_right hT) (measurableSet_singleton 0)
  have hCB : C ⊆ B := by
    intro x hx
    have hfib : ((Prod.mk · x) ⁻¹' T) = {θ i ⟨x, hx⟩} := by
      ext t
      have hcons : e (t, x) = TauCeti.cylinder C (⟨x, hx⟩, t) :=
        (MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons t x).trans
          (TauCeti.cylinder_def (⟨x, hx⟩, t)).symm
      change e (t, x) ∈ F ↔ t = θ i ⟨x, hx⟩
      rw [hcons, ← mem_preimage, hFpre, TauCeti.mem_sectionSet, eq_comm]
    change volume ((Prod.mk · x) ⁻¹' T) = 0
    rw [hfib, Real.volume_singleton]
  let T' : Set (ℝ × (Fin n → ℝ)) := T ∩ (Set.univ ×ˢ B)
  have hT' : MeasurableSet T' := hT.inter (MeasurableSet.univ.prod hB)
  have hsub : e ⁻¹' (TauCeti.cylinder C '' TauCeti.sectionSet θ i) ⊆ T' := by
    rintro ⟨t, x⟩ htx
    rw [mem_preimage, MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons,
      TauCeti.mem_image_cylinder] at htx
    obtain ⟨hxC, hsec⟩ := htx
    refine ⟨?_, mem_univ t, hCB hxC⟩
    change e (t, x) ∈ F
    rw [MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons,
      ← TauCeti.cylinder_def (⟨x, hxC⟩, t), ← mem_preimage, hFpre]
    exact hsec
  have hvolT' : ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ))) T' = 0 := by
    rw [Measure.prod_apply_symm hT']
    have hzero : ∀ x : Fin n → ℝ, volume ((Prod.mk · x) ⁻¹' T') = 0 := by
      intro x
      by_cases hxB : x ∈ B
      · have hfib : ((Prod.mk · x) ⁻¹' T') = ((Prod.mk · x) ⁻¹' T) := by
          ext t
          simp [T', hxB]
        rw [hfib]
        exact hxB
      · have hfib : ((Prod.mk · x) ⁻¹' T') = ∅ := by
          ext t
          simp [T', hxB]
        simp [hfib]
    simp [hzero]
  rw [← he.measure_preimage_equiv (TauCeti.cylinder C '' TauCeti.sectionSet θ i)]
  exact measure_mono_null hsub hvolT'

/-- Integrating any function over a section cell `TauCeti.cylinder C '' TauCeti.sectionSet θ i`
with continuous `θ i` yields `0`. -/
theorem setIntegral_image_cylinder_sectionSet_eq_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {n k : ℕ} {C : Set (Fin n → ℝ)} {θ : Fin k → C → ℝ} (i : Fin k)
    (hc : Continuous (θ i)) (g : (Fin (n + 1) → ℝ) → E) :
    ∫ y in TauCeti.cylinder C '' TauCeti.sectionSet θ i, g y = 0 :=
  setIntegral_measure_zero g (volume_image_cylinder_sectionSet_eq_zero i hc)

/-- If a base set `C ⊆ Fin n → ℝ` has Lebesgue measure `0`, then the cylinder `Fin.tail ⁻¹' C`
above `C` in `Fin (n + 1) → ℝ` also has Lebesgue measure `0`. -/
theorem volume_preimage_tail_eq_zero {n : ℕ} {C : Set (Fin n → ℝ)} (hC : volume C = 0) :
    (volume : Measure (Fin (n + 1) → ℝ)) (Fin.tail ⁻¹' C) = 0 := by
  let e : ℝ × (Fin n → ℝ) ≃ᵐ (Fin (n + 1) → ℝ) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm
  have he : MeasurePreserving e ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ)))
      (volume : Measure (Fin (n + 1) → ℝ)) :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ (volume : Measure ℝ)) 0).symm
  rw [← he.measure_preimage_equiv (Fin.tail ⁻¹' C)]
  have hpre : e ⁻¹' (Fin.tail ⁻¹' C) = Set.univ ×ˢ C := by
    ext ⟨t, x⟩
    simp [e]
  rw [hpre, Measure.prod_prod, hC, mul_zero]

/-- Any stack cell `E ∈ TauCeti.stackCells C θ` (whether section or sector) lying above a
measure-zero base set `C` has Lebesgue measure `0`. -/
theorem volume_of_mem_stackCells_eq_zero_of_base {n k : ℕ} {C : Set (Fin n → ℝ)}
    {θ : Fin k → C → ℝ} (hC : volume C = 0) {E : Set (Fin (n + 1) → ℝ)}
    (hE : E ∈ TauCeti.stackCells C θ) : volume E = 0 := by
  refine measure_mono_null (fun y hy ↦ ?_) (volume_preimage_tail_eq_zero hC)
  rcases TauCeti.mem_stackCells.mp hE with ⟨i, rfl⟩ | ⟨j, rfl⟩ <;>
    exact (TauCeti.mem_image_cylinder.mp hy).1

/-- For any semialgebraic stack `θ : Fin k → C → ℝ` over `C ⊆ Fin n → ℝ` and any function
`g : (Fin (n + 1) → ℝ) → E` integrable on the cylinder `Fin.tail ⁻¹' C`, the integral of `g` over
`Fin.tail ⁻¹' C` equals the sum of the integrals of `g` over the `k + 1` open sector cells
`TauCeti.cylinder C '' TauCeti.sectorSet θ j`, as all `k` section cells have Lebesgue measure
zero. -/
theorem setIntegral_stackCells_eq_sum_sectors {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {n k : ℕ} {C : Set (Fin n → ℝ)} {θ : Fin k → C → ℝ}
    (hθ : TauCeti.IsSemialgebraicStack C θ) {g : (Fin (n + 1) → ℝ) → E}
    (hg : IntegrableOn g (Fin.tail ⁻¹' C)) :
    ∫ y in Fin.tail ⁻¹' C, g y =
      ∑ j : Fin (k + 1), ∫ y in TauCeti.cylinder C '' TauCeti.sectorSet θ j, g y := by
  let secUnion : Set (Fin (n + 1) → ℝ) :=
    ⋃ i : Fin k, TauCeti.cylinder C '' TauCeti.sectionSet θ i
  let sectUnion : Set (Fin (n + 1) → ℝ) :=
    ⋃ j : Fin (k + 1), TauCeti.cylinder C '' TauCeti.sectorSet θ j
  have hdecomp : Fin.tail ⁻¹' C = sectUnion ∪ secUnion := by
    rw [← TauCeti.sUnion_stackCells (fun x ↦ (hθ.strictMono x).monotone)]
    ext y
    simp only [mem_sUnion, TauCeti.mem_stackCells, mem_union, sectUnion, secUnion, mem_iUnion]
    constructor
    · rintro ⟨_, (⟨i, rfl⟩ | ⟨j, rfl⟩), hy⟩
      · exact Or.inr ⟨i, hy⟩
      · exact Or.inl ⟨j, hy⟩
    · rintro (⟨j, hy⟩ | ⟨i, hy⟩)
      · exact ⟨_, Or.inr ⟨j, rfl⟩, hy⟩
      · exact ⟨_, Or.inl ⟨i, rfl⟩, hy⟩
  have hnull : volume secUnion = 0 :=
    measure_iUnion_null fun i ↦ volume_image_cylinder_sectionSet_eq_zero i (hθ.continuous i)
  have hae : (Fin.tail ⁻¹' C : Set (Fin (n + 1) → ℝ)) =ᵐ[volume] sectUnion := by
    rw [hdecomp]
    exact union_ae_eq_left_of_ae_eq_empty (ae_eq_empty.mpr hnull)
  rw [setIntegral_congr_set hae]
  have hmeas (j : Fin (k + 1)) : MeasurableSet (TauCeti.cylinder C '' TauCeti.sectorSet θ j) :=
    isSemialgebraic_measurableSet (hθ.isSemialgebraic_sectorSet j)
  have hdisj : Pairwise (Disjoint on fun j : Fin (k + 1) ↦
      TauCeti.cylinder C '' TauCeti.sectorSet θ j) := by
    intro j₁ j₂ hj
    rw [onFun, disjoint_image_iff TauCeti.cylinder_injective]
    exact TauCeti.pairwise_disjoint_sectorSet θ hj
  have hg_sect (j : Fin (k + 1)) :
      IntegrableOn g (TauCeti.cylinder C '' TauCeti.sectorSet θ j) := by
    refine hg.mono_set ?_
    rw [hdecomp]
    exact (subset_iUnion (fun j ↦ TauCeti.cylinder C '' TauCeti.sectorSet θ j) j).trans
      subset_union_left
  exact integral_iUnion_fintype hmeas hdisj hg_sect

/-! ### Open-cell dichotomy and open-cell integral reduction for CADs -/

/-- When the base set `B ⊆ Fin n → ℝ` is open, `TauCeti.cylinder B` is an open embedding into
`Fin (n + 1) → ℝ`. -/
theorem isOpenEmbedding_cylinder {n : ℕ} {B : Set (Fin n → ℝ)} (hB : IsOpen B) :
    Topology.IsOpenEmbedding (TauCeti.cylinder B) := by
  refine ⟨TauCeti.isEmbedding_cylinder, ?_⟩
  rw [TauCeti.range_cylinder]
  exact hB.preimage (continuous_pi fun i ↦ continuous_apply i.succ)

/-- Every sector cell over an open base `B ⊆ Fin n → ℝ` cut out by continuous section functions is
open in `Fin (n + 1) → ℝ`. -/
theorem isOpen_image_cylinder_sectorSet {n k : ℕ} {B : Set (Fin n → ℝ)} (hB : IsOpen B)
    {θ : Fin k → B → ℝ} (hθ : ∀ i, Continuous (θ i)) (j : Fin (k + 1)) :
    IsOpen (TauCeti.cylinder B '' TauCeti.sectorSet θ j) :=
  (isOpenEmbedding_cylinder hB).isOpenMap _ (TauCeti.isOpen_sectorSet hθ j)

/-- Every cell `S` of a cylindrical algebraic decomposition of `ℝᵐ` is either open or has Lebesgue
measure zero. -/
theorem IsCAD.isOpen_or_volume_eq_zero {m : ℕ} {C : Set (Set (Fin m → ℝ))}
    (hC : TauCeti.IsCAD m C) {S : Set (Fin m → ℝ)} (hS : S ∈ C) :
    IsOpen S ∨ volume S = 0 := by
  induction m with
  | zero =>
    rw [TauCeti.isCAD_zero_iff] at hC
    rw [hC, mem_singleton_iff] at hS
    exact Or.inl (hS ▸ isOpen_univ)
  | succ m ih =>
    obtain ⟨hC_tail, hStack⟩ := TauCeti.isCAD_succ_iff_exists_isSemialgebraicStack.mp hC
    have hBmem : Fin.tail '' S ∈ Set.image Fin.tail '' C := ⟨S, hS, rfl⟩
    obtain ⟨k, θ, hθ, hEq⟩ := hStack (Fin.tail '' S) hBmem
    have hS_stack : S ∈ TauCeti.stackCells (Fin.tail '' S) θ := by
      rw [← hEq]
      exact ⟨hS, rfl⟩
    rcases ih hC_tail hBmem with hBopen | hBzero
    · rcases TauCeti.mem_stackCells.mp hS_stack with ⟨i, hSi⟩ | ⟨j, hSj⟩
      · exact Or.inr (hSi ▸ volume_image_cylinder_sectionSet_eq_zero i (hθ.continuous i))
      · exact Or.inl (hSj ▸ isOpen_image_cylinder_sectorSet hBopen hθ.continuous j)
    · exact Or.inr (volume_of_mem_stackCells_eq_zero_of_base hBzero hS_stack)

/-- The integral of an integrable function over a finite union `⋃₀ D` of cells from a CAD `C`
equals the sum of its integrals over the open cells in `D`. -/
theorem IsCAD.setIntegral_sUnion_eq_sum_open {m : ℕ} {C : Set (Set (Fin m → ℝ))}
    (hC : TauCeti.IsCAD m C) {D : Set (Set (Fin m → ℝ))} (hDC : D ⊆ C) (hDfin : D.Finite)
    {f : (Fin m → ℝ) → ℝ} (hf : Integrable f volume) :
    ∫ x in ⋃₀ D, f x =
      ∑ c ∈ @Finset.filter _ (fun c ↦ IsOpen c) (Classical.decPred _) hDfin.toFinset,
        ∫ x in c, f x := by
  classical
  have hUnion : ⋃₀ D = ⋃ c ∈ hDfin.toFinset, c := by
    ext x
    simp
  rw [hUnion, integral_biUnion_finset]
  · rw [← Finset.sum_filter_add_sum_filter_not hDfin.toFinset (fun c ↦ IsOpen c)]
    have hzero :
        ∑ c ∈ hDfin.toFinset.filter (fun c ↦ ¬ IsOpen c), ∫ x in c, f x = 0 := by
      refine Finset.sum_eq_zero fun c hc ↦ ?_
      rw [Finset.mem_filter, Set.Finite.mem_toFinset] at hc
      rcases IsCAD.isOpen_or_volume_eq_zero hC (hDC hc.1) with hopen | hvol
      · exact (hc.2 hopen).elim
      · exact setIntegral_measure_zero f hvol
    rw [hzero, add_zero]
  · intro c hc
    rw [Set.Finite.mem_toFinset] at hc
    exact isSemialgebraic_measurableSet (hC.isSemialgebraic (hDC hc))
  · intro c₁ hc₁ c₂ hc₂ hne
    rw [Finset.mem_coe, Set.Finite.mem_toFinset] at hc₁ hc₂
    exact hC.isPartition.pairwiseDisjoint (hDC hc₁) (hDC hc₂) hne
  · intro c _
    exact hf.integrableOn

/-! ### Threshold-coordinate CAD slicing (`Fin.snoc` and `jointEmbed`) -/

/-- The slice of a `(k + 1)`-dimensional cell family `C` at a fixed last coordinate `t : ℝ`,
consisting of all nonempty preimages `(fun z ↦ Fin.snoc z t) ⁻¹' c` for `c ∈ C`. -/
def cadSliceSnoc {k : ℕ} (C : Set (Set (Fin (k + 1) → ℝ))) (t : ℝ) :
    Set (Set (Fin k → ℝ)) :=
  { S | ∃ c ∈ C, S = (fun z ↦ Fin.snoc z t) ⁻¹' c ∧ S.Nonempty }

/-- Explicit definitional formula for `cadSliceSnoc`. -/
theorem cadSliceSnoc_def {k : ℕ} (C : Set (Set (Fin (k + 1) → ℝ))) (t : ℝ) :
    cadSliceSnoc C t =
      { S | ∃ c ∈ C, S = (fun z ↦ Fin.snoc z t) ⁻¹' c ∧ S.Nonempty } := by rfl

/-- Membership characterization for `cadSliceSnoc`. -/
@[simp]
theorem mem_cadSliceSnoc {k : ℕ} {C : Set (Set (Fin (k + 1) → ℝ))} {t : ℝ}
    {S : Set (Fin k → ℝ)} :
    S ∈ cadSliceSnoc C t ↔ ∃ c ∈ C, S = (fun z ↦ Fin.snoc z t) ⁻¹' c ∧ S.Nonempty := by rfl

private lemma tail_snoc_eq {k : ℕ} (y : Fin (k + 1) → ℝ) (t : ℝ) :
    Fin.tail (Fin.snoc (α := fun _ ↦ ℝ) y t) = Fin.snoc (α := fun _ ↦ ℝ) (Fin.tail y) t := by
  ext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · change Fin.snoc (α := fun _ ↦ ℝ) y t (Fin.last k).succ =
      Fin.snoc (α := fun _ ↦ ℝ) (Fin.tail y) t (Fin.last k)
    rw [Fin.succ_last, Fin.snoc_last, Fin.snoc_last]
  · change Fin.snoc (α := fun _ ↦ ℝ) y t j.castSucc.succ =
      Fin.snoc (α := fun _ ↦ ℝ) (Fin.tail y) t j.castSucc
    rw [Fin.snoc_castSucc, ← Fin.castSucc_succ, Fin.snoc_castSucc]
    rfl

private lemma cons_zero_snoc_tail {k : ℕ} (y : Fin (k + 1) → ℝ) (t : ℝ) :
    Fin.cons (y 0) (Fin.snoc (α := fun _ ↦ ℝ) (Fin.tail y) t) =
      Fin.snoc (α := fun _ ↦ ℝ) y t := by
  have h0 : Fin.snoc (α := fun _ ↦ ℝ) y t 0 = y 0 := by
    change Fin.snoc (α := fun _ ↦ ℝ) y t (0 : Fin (k + 1)).castSucc = y 0
    simp
  rw [← h0, ← tail_snoc_eq y t, Fin.cons_self_tail]

private lemma continuous_snoc_const {k : ℕ} (t : ℝ) :
    Continuous (fun z : Fin k → ℝ ↦ Fin.snoc (α := fun _ ↦ ℝ) z t) := by
  refine continuous_pi fun i ↦ ?_
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simpa using (continuous_const : Continuous fun _ : Fin k → ℝ ↦ t)
  · simpa using (continuous_apply j : Continuous fun z : Fin k → ℝ ↦ z j)

private lemma isSemialgebraic_preimage_snoc {k : ℕ} {s : Set (Fin (k + 1) → ℝ)}
    (hs : TauCeti.IsSemialgebraic s) (t : ℝ) :
    TauCeti.IsSemialgebraic ((fun z : Fin k → ℝ ↦ Fin.snoc z t) ⁻¹' s) := by
  let p : Fin (k + 1) → MvPolynomial (Fin k) ℝ :=
    Fin.lastCases (MvPolynomial.C t) MvPolynomial.X
  have heval : (fun z : Fin k → ℝ ↦ Fin.snoc z t) =
      (fun z i ↦ MvPolynomial.eval z (p i)) := by
    ext z i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [p]
  rw [heval]
  exact hs.preimage_eval p

private lemma image_tail_preimage_snoc {k : ℕ} (E : Set (Fin (k + 2) → ℝ)) (t : ℝ) :
    Fin.tail '' ((fun y : Fin (k + 1) → ℝ ↦ Fin.snoc y t) ⁻¹' E) =
      (fun z : Fin k → ℝ ↦ Fin.snoc z t) ⁻¹' (Fin.tail '' E) := by
  ext z
  constructor
  · rintro ⟨y, hyE, rfl⟩
    exact ⟨Fin.snoc y t, hyE, tail_snoc_eq y t⟩
  · rintro ⟨w, hwE, hwtail⟩
    dsimp only at hwtail
    refine ⟨Fin.cons (w 0) z, ?_, Fin.tail_cons (α := fun _ ↦ ℝ) (w 0) z⟩
    change Fin.snoc (α := fun _ ↦ ℝ) (Fin.cons (w 0) z) t ∈ E
    rw [← cons_zero_snoc_tail (Fin.cons (w 0) z) t, Fin.cons_zero, Fin.tail_cons, ← hwtail,
      Fin.cons_self_tail]
    exact hwE

private lemma image_tail_cadSliceSnoc {k : ℕ} (C : Set (Set (Fin (k + 2) → ℝ))) (t : ℝ) :
    Set.image Fin.tail '' cadSliceSnoc C t =
      cadSliceSnoc (Set.image Fin.tail '' C) t := by
  ext T
  constructor
  · rintro ⟨S, ⟨E, hEC, rfl, hSne⟩, rfl⟩
    refine ⟨Fin.tail '' E, ⟨E, hEC, rfl⟩, ?_, hSne.image Fin.tail⟩
    exact image_tail_preimage_snoc E t
  · rintro ⟨B, ⟨E, hEC, rfl⟩, rfl, ⟨z₀, hz₀⟩⟩
    obtain ⟨w, hwE, hwtail⟩ := hz₀
    dsimp only at hwtail
    let S : Set (Fin (k + 1) → ℝ) := (fun y ↦ Fin.snoc y t) ⁻¹' E
    have hSne : S.Nonempty := by
      refine ⟨Fin.cons (w 0) z₀, ?_⟩
      change Fin.snoc (α := fun _ ↦ ℝ) (Fin.cons (w 0) z₀) t ∈ E
      rw [← cons_zero_snoc_tail (Fin.cons (w 0) z₀) t, Fin.cons_zero, Fin.tail_cons, ← hwtail,
        Fin.cons_self_tail]
      exact hwE
    exact ⟨S, ⟨E, hEC, rfl, hSne⟩, image_tail_preimage_snoc E t⟩

/-- Slicing a `(k + 1)`-dimensional CAD at any fixed value `t : ℝ` of its base coordinate
`Fin.last k` produces a `k`-dimensional CAD `cadSliceSnoc C t`. -/
theorem IsCAD.fiber_snoc {k : ℕ} {C : Set (Set (Fin (k + 1) → ℝ))}
    (hC : TauCeti.IsCAD (k + 1) C) (t : ℝ) :
    TauCeti.IsCAD k (cadSliceSnoc C t) := by
  induction k with
  | zero =>
    rw [TauCeti.isCAD_zero_iff]
    ext S
    simp only [mem_cadSliceSnoc, mem_singleton_iff]
    constructor
    · rintro ⟨_, _, rfl, ⟨z₀, hz₀⟩⟩
      ext z
      simp only [mem_preimage, mem_univ, iff_true]
      have hsub : z = z₀ := Subsingleton.elim z z₀
      simpa [hsub] using hz₀
    · rintro rfl
      have hex : ∃ c ∈ C, (fun _ : Fin 1 ↦ t) ∈ c := by
        have hmem : (fun _ : Fin 1 ↦ t) ∈ ⋃₀ C := by
          rw [hC.isPartition.sUnion_eq_univ]
          exact mem_univ _
        exact mem_sUnion.mp hmem
      obtain ⟨c, hcC, htc⟩ := hex
      refine ⟨c, hcC, ?_, ⟨Fin.elim0, mem_univ _⟩⟩
      ext z
      have hsnoc : Fin.snoc (α := fun _ ↦ ℝ) z t = fun _ : Fin 1 ↦ t := by
        ext i
        rw [Fin.eq_zero i]
        change Fin.snoc (α := fun _ ↦ ℝ) z t (Fin.last 0) = t
        exact Fin.snoc_last (α := fun _ ↦ ℝ) t z
      simp [hsnoc, htc]
  | succ k ih =>
    obtain ⟨hC_tail, hStack⟩ := TauCeti.isCAD_succ_iff_exists_isSemialgebraicStack.mp hC
    rw [TauCeti.isCAD_succ_iff_exists_isSemialgebraicStack, image_tail_cadSliceSnoc]
    refine ⟨ih hC_tail, fun T hT ↦ ?_⟩
    obtain ⟨B, hBmem, rfl, hTne⟩ := hT
    obtain ⟨m, θ, hθ, hEq⟩ := hStack B hBmem
    let f : (Fin k → ℝ) → Fin (k + 1) → ℝ := fun z ↦ Fin.snoc z t
    let θ' : Fin m → (f ⁻¹' B) → ℝ := fun i x ↦ θ i ⟨f x.1, x.2⟩
    have hcons_eq :
        (fun y : Fin (k + 1) → ℝ ↦ Fin.cons (y 0) (f (Fin.tail y))) =
          (fun y : Fin (k + 1) → ℝ ↦ Fin.snoc (α := fun _ ↦ ℝ) y t) := by
      ext y i
      exact congrFun (cons_zero_snoc_tail y t) i
    refine ⟨m, θ', ?_, ?_⟩
    · refine ⟨fun i ↦ ?_, fun x ↦ hθ.strictMono ⟨f x.1, x.2⟩, fun i ↦ ?_, fun j ↦ ?_⟩
      · exact (hθ.continuous i).comp
          (((continuous_snoc_const t).comp continuous_subtype_val).subtype_mk fun x ↦ x.2)
      · rw [TauCeti.image_cylinder_sectionSet_comp, hcons_eq]
        exact isSemialgebraic_preimage_snoc (hθ.isSemialgebraic_sectionSet i) t
      · rw [TauCeti.image_cylinder_sectorSet_comp, hcons_eq]
        exact isSemialgebraic_preimage_snoc (hθ.isSemialgebraic_sectorSet j) t
    · rw [TauCeti.stackCells_comp, hcons_eq, ← hEq]
      ext S
      constructor
      · rintro ⟨⟨E, hEC, rfl, hSne⟩, htailS⟩
        refine ⟨E, ⟨hEC, ?_⟩, rfl⟩
        obtain ⟨z₀, hz₀⟩ := hTne
        have hB' : Fin.tail '' E ∈ Set.image Fin.tail '' C := ⟨E, hEC, rfl⟩
        have hz₀' : f z₀ ∈ Fin.tail '' E := by
          have : z₀ ∈ f ⁻¹' (Fin.tail '' E) := by
            rw [← image_tail_preimage_snoc E t, htailS]
            exact hz₀
          exact this
        by_contra hne
        exact (hC_tail.isPartition.pairwiseDisjoint hB' hBmem hne).le_bot ⟨hz₀', hz₀⟩
      · rintro ⟨E, ⟨hEC, htailE⟩, rfl⟩
        have htailS :
            Fin.tail '' ((fun y : Fin (k + 1) → ℝ ↦ Fin.snoc y t) ⁻¹' E) = f ⁻¹' B := by
          rw [image_tail_preimage_snoc E t, htailE]
        have hSne : ((fun y : Fin (k + 1) → ℝ ↦ Fin.snoc y t) ⁻¹' E).Nonempty := by
          obtain ⟨z₀, hz₀⟩ := hTne
          rw [← htailS] at hz₀
          obtain ⟨y₀, hy₀, _⟩ := hz₀
          exact ⟨y₀, hy₀⟩
        exact ⟨⟨E, hEC, rfl, hSne⟩, htailS⟩

/-- Reversing coordinates `x ↦ x ∘ Fin.rev` on `Fin k → ℝ` preserves Lebesgue measure. -/
theorem measurePreserving_comp_rev (k : ℕ) :
    MeasurePreserving (fun x : Fin k → ℝ ↦ x ∘ Fin.rev)
      (volume : Measure (Fin k → ℝ)) (volume : Measure (Fin k → ℝ)) := by
  have hmp :=
    MeasureTheory.volume_measurePreserving_piCongrLeft (fun _ : Fin k ↦ ℝ) Fin.revPerm
  have heq : (MeasurableEquiv.piCongrLeft (fun _ : Fin k ↦ ℝ) Fin.revPerm :
      (Fin k → ℝ) → Fin k → ℝ) = fun x ↦ x ∘ Fin.rev := by
    ext x i
    simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
  simpa [heq] using hmp

/-- For every cell `c` of a `(k + 1)`-CAD and every threshold `t : ℝ`, the `jointEmbed t`-slice
`(jointEmbed t) ⁻¹' c` is either open or has Lebesgue measure zero. -/
theorem jointSlice_isOpen_or_volume_eq_zero {k : ℕ} {C : Set (Set (Fin (k + 1) → ℝ))}
    (hC : TauCeti.IsCAD (k + 1) C) {c : Set (Fin (k + 1) → ℝ)} (hc : c ∈ C) (t : ℝ) :
    IsOpen ((jointEmbed t) ⁻¹' c) ∨ volume ((jointEmbed t) ⁻¹' c) = 0 := by
  let S : Set (Fin k → ℝ) := (fun z ↦ Fin.snoc z t) ⁻¹' c
  have hpre : (jointEmbed t) ⁻¹' c = (fun x : Fin k → ℝ ↦ x ∘ Fin.rev) ⁻¹' S := by
    ext x
    simp [S, jointEmbed_def]
  rw [hpre]
  by_cases hSne : S.Nonempty
  · have hScad : S ∈ cadSliceSnoc C t := ⟨c, hc, rfl, hSne⟩
    rcases IsCAD.isOpen_or_volume_eq_zero (IsCAD.fiber_snoc hC t) hScad with hopen | hzero
    · exact Or.inl (hopen.preimage (continuous_pi fun i ↦ continuous_apply (Fin.rev i)))
    · refine Or.inr ?_
      let e : (Fin k → ℝ) ≃ᵐ (Fin k → ℝ) :=
        MeasurableEquiv.piCongrLeft (fun _ : Fin k ↦ ℝ) Fin.revPerm
      have heq : (e : (Fin k → ℝ) → Fin k → ℝ) = fun x ↦ x ∘ Fin.rev := by
        ext x i
        simp [e, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply_eq_cast, Fin.revPerm]
      have hmp : MeasurePreserving e volume volume := by
        rw [← heq] at *
        exact MeasureTheory.volume_measurePreserving_piCongrLeft (fun _ : Fin k ↦ ℝ) Fin.revPerm
      rw [← heq, hmp.measure_preimage_equiv S, hzero]
  · rw [not_nonempty_iff_eq_empty.mp hSne, preimage_empty]
    exact Or.inl isOpen_empty

/-- For a finite subset `D` of a `(k + 1)`-CAD `C`, any threshold `t : ℝ`, and any integrable
function `f : (Fin k → ℝ) → ℝ`, integrating `f` over the `jointEmbed t`-slice of `⋃₀ D` equals
the sum of its integrals over the open slices `(jointEmbed t) ⁻¹' c` for `c ∈ D`. -/
theorem setIntegral_jointSlice_sUnion_eq_sum_open {k : ℕ} {C : Set (Set (Fin (k + 1) → ℝ))}
    (hC : TauCeti.IsCAD (k + 1) C) {D : Set (Set (Fin (k + 1) → ℝ))} (hDC : D ⊆ C)
    (hDfin : D.Finite) (t : ℝ) {f : (Fin k → ℝ) → ℝ} (hf : Integrable f volume) :
    ∫ x in {x | jointEmbed t x ∈ ⋃₀ D}, f x =
      ∑ c ∈ @Finset.filter _ (fun c ↦ IsOpen ((jointEmbed t) ⁻¹' c))
          (Classical.decPred _) hDfin.toFinset,
        ∫ x in (jointEmbed t) ⁻¹' c, f x := by
  classical
  have hcont : Continuous (jointEmbed (k := k) t) := by
    have heq : jointEmbed (k := k) t =
        (fun z : Fin k → ℝ ↦ Fin.snoc (α := fun _ ↦ ℝ) z t) ∘
          (fun x : Fin k → ℝ ↦ x ∘ Fin.rev) := by
      ext x i
      simp [jointEmbed_def]
    rw [heq]
    exact (continuous_snoc_const t).comp (continuous_pi fun i ↦ continuous_apply (Fin.rev i))
  have hUnion :
      {x : Fin k → ℝ | jointEmbed t x ∈ ⋃₀ D} =
        ⋃ c ∈ hDfin.toFinset, (jointEmbed t) ⁻¹' c := by
    ext x
    simp
  rw [hUnion, integral_biUnion_finset]
  · rw [← Finset.sum_filter_add_sum_filter_not hDfin.toFinset
      (fun c ↦ IsOpen ((jointEmbed t) ⁻¹' c))]
    have hzero :
        ∑ c ∈ hDfin.toFinset.filter (fun c ↦ ¬ IsOpen ((jointEmbed t) ⁻¹' c)),
          ∫ x in (jointEmbed t) ⁻¹' c, f x = 0 := by
      refine Finset.sum_eq_zero fun c hc ↦ ?_
      rw [Finset.mem_filter, Set.Finite.mem_toFinset] at hc
      rcases jointSlice_isOpen_or_volume_eq_zero hC (hDC hc.1) t with hopen | hvol
      · exact (hc.2 hopen).elim
      · exact setIntegral_measure_zero f hvol
    rw [hzero, add_zero]
  · intro c hc
    rw [Set.Finite.mem_toFinset] at hc
    exact (isSemialgebraic_measurableSet (hC.isSemialgebraic (hDC hc))).preimage hcont.measurable
  · intro c₁ hc₁ c₂ hc₂ hne
    rw [Finset.mem_coe, Set.Finite.mem_toFinset] at hc₁ hc₂
    exact (hC.isPartition.pairwiseDisjoint (hDC hc₁) (hDC hc₂) hne).preimage _
  · intro c _
    exact hf.integrableOn

/-! ### Iterated sector integration -/

/-- The vertical `ℝ`-fiber above `y : Fin m → ℝ` of the `j`-th sector of a stack `θ` over `B`
(empty when `y ∉ B`). -/
def sectorFiber {m k : ℕ} {B : Set (Fin m → ℝ)} (θ : Fin k → B → ℝ)
    (j : Fin (k + 1)) (y : Fin m → ℝ) : Set ℝ :=
  {z : ℝ | ∃ hy : y ∈ B, (⟨y, hy⟩, z) ∈ TauCeti.sectorSet θ j}

/-- Explicit definitional formula for `sectorFiber`. -/
theorem sectorFiber_def {m k : ℕ} {B : Set (Fin m → ℝ)} (θ : Fin k → B → ℝ)
    (j : Fin (k + 1)) (y : Fin m → ℝ) :
    sectorFiber θ j y = {z : ℝ | ∃ hy : y ∈ B, (⟨y, hy⟩, z) ∈ TauCeti.sectorSet θ j} := by rfl

/-- Membership characterization for `sectorFiber`. -/
@[simp]
theorem mem_sectorFiber {m k : ℕ} {B : Set (Fin m → ℝ)} {θ : Fin k → B → ℝ}
    {j : Fin (k + 1)} {y : Fin m → ℝ} {z : ℝ} :
    z ∈ sectorFiber θ j y ↔ ∃ hy : y ∈ B, (⟨y, hy⟩, z) ∈ TauCeti.sectorSet θ j := by rfl

/-- For a 0-section stack over `B`, the sector fiber above any `y ∈ B` is the whole real line. -/
theorem sectorFiber_eq_univ_of_fin_zero {m : ℕ} {B : Set (Fin m → ℝ)} (θ : Fin 0 → B → ℝ)
    (j : Fin 1) {y : Fin m → ℝ} (hy : y ∈ B) :
    sectorFiber θ j y = Set.univ := by
  ext z
  simp [TauCeti.sectorSet_fin_zero, hy]

/-- For a monotone stack `θ : Fin (k + 1) → B → ℝ`, the lowest sector fiber (`j = 0`) above
`y ∈ B` is the lower open ray `(-∞, θ 0 ⟨y, hy⟩)`. -/
theorem sectorFiber_zero_eq_Iio {m k : ℕ} {B : Set (Fin m → ℝ)} {θ : Fin (k + 1) → B → ℝ}
    (hmono : ∀ x, Monotone fun i ↦ θ i x) {y : Fin m → ℝ} (hy : y ∈ B) :
    sectorFiber θ 0 y = Set.Iio (θ 0 ⟨y, hy⟩) := by
  ext z
  simp [TauCeti.sectorSet_zero hmono, hy]

/-- For a monotone stack `θ : Fin (k + 1) → B → ℝ`, the highest sector fiber (`j = Fin.last (k+1)`)
above `y ∈ B` is the upper open ray `(θ (Fin.last k) ⟨y, hy⟩, ∞)`. -/
theorem sectorFiber_last_eq_Ioi {m k : ℕ} {B : Set (Fin m → ℝ)} {θ : Fin (k + 1) → B → ℝ}
    (hmono : ∀ x, Monotone fun i ↦ θ i x) {y : Fin m → ℝ} (hy : y ∈ B) :
    sectorFiber θ (Fin.last (k + 1)) y = Set.Ioi (θ (Fin.last k) ⟨y, hy⟩) := by
  ext z
  simp [TauCeti.sectorSet_last hmono, hy]

/-- For a monotone stack `θ : Fin (k + 1) → B → ℝ`, the bounded middle sector fiber
`j = i.castSucc.succ` above `y ∈ B` is the open interval
`(θ i.castSucc ⟨y, hy⟩, θ i.succ ⟨y, hy⟩)`. -/
theorem sectorFiber_castSucc_succ_eq_Ioo {m k : ℕ} {B : Set (Fin m → ℝ)} {θ : Fin (k + 1) → B → ℝ}
    (hmono : ∀ x, Monotone fun i ↦ θ i x) (i : Fin k) {y : Fin m → ℝ} (hy : y ∈ B) :
    sectorFiber θ i.castSucc.succ y = Set.Ioo (θ i.castSucc ⟨y, hy⟩) (θ i.succ ⟨y, hy⟩) := by
  ext z
  simp [TauCeti.sectorSet_castSucc_succ hmono i, hy]

/-- For any measurable base set `B ⊆ Fin m → ℝ` and open subset `S ⊆ B × ℝ`, the cylindrical image
`TauCeti.cylinder B '' S` is Borel measurable in `Fin (m + 1) → ℝ`. -/
theorem measurableSet_image_cylinder_of_isOpen {m : ℕ} {B : Set (Fin m → ℝ)}
    (hB : MeasurableSet B) {S : Set (B × ℝ)} (hS : IsOpen S) :
    MeasurableSet (TauCeti.cylinder B '' S) := by
  obtain ⟨U, hUopen, hUpre⟩ :=
    TauCeti.isEmbedding_cylinder.isInducing.isOpen_iff.mp hS
  have heq : TauCeti.cylinder B '' S = U ∩ Fin.tail ⁻¹' B := by
    ext x
    rw [TauCeti.mem_image_cylinder]
    constructor
    · rintro ⟨hxB, hxS⟩
      rw [← hUpre] at hxS
      refine ⟨?_, hxB⟩
      have hcyl : TauCeti.cylinder B (⟨Fin.tail x, hxB⟩, x 0) = x := by
        rw [TauCeti.cylinder_def, Fin.cons_self_tail]
      simpa [hcyl] using hxS
    · rintro ⟨hxU, hxB⟩
      refine ⟨hxB, ?_⟩
      rw [← hUpre]
      have hcyl : TauCeti.cylinder B (⟨Fin.tail x, hxB⟩, x 0) = x := by
        rw [TauCeti.cylinder_def, Fin.cons_self_tail]
      simpa [hcyl] using hxU
  rw [heq]
  exact hUopen.measurableSet.inter
    (hB.preimage (continuous_pi fun i ↦ continuous_apply i.succ).measurable)

/-- General Fubini iterated-integral formula for cylindrical subsets `TauCeti.cylinder B '' S`
over a measurable base `B ⊆ Fin m → ℝ`. -/
theorem setIntegral_image_cylinder_eq_iterated {m : ℕ} {B : Set (Fin m → ℝ)}
    (hB : MeasurableSet B) {S : Set (B × ℝ)}
    (hS_meas : MeasurableSet (TauCeti.cylinder B '' S))
    (hS_fib : ∀ y : B, MeasurableSet {z : ℝ | (y, z) ∈ S})
    {h : (Fin (m + 1) → ℝ) → ℝ} (hh : IntegrableOn h (TauCeti.cylinder B '' S) volume) :
    ∫ x in TauCeti.cylinder B '' S, h x =
      ∫ y in B, ∫ z in {z : ℝ | ∃ hy : y ∈ B, (⟨y, hy⟩, z) ∈ S}, h (Fin.cons z y) := by
  let e : ℝ × (Fin m → ℝ) ≃ᵐ (Fin (m + 1) → ℝ) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).symm
  have he : MeasurePreserving e ((volume : Measure ℝ).prod (volume : Measure (Fin m → ℝ)))
      (volume : Measure (Fin (m + 1) → ℝ)) :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ (volume : Measure ℝ)) 0).symm
  let T : Set (ℝ × (Fin m → ℝ)) := e ⁻¹' (TauCeti.cylinder B '' S)
  have hT : MeasurableSet T := e.measurable hS_meas
  have hcomp_int : IntegrableOn (h ∘ e) T (volume.prod volume) :=
    (he.integrableOn_comp_preimage e.measurableEmbedding).mpr hh
  have hind_int : Integrable (T.indicator (h ∘ e)) (volume.prod volume) :=
    (integrable_indicator_iff hT).mpr hcomp_int
  have hstep1 :
      ∫ x in TauCeti.cylinder B '' S, h x =
        ∫ p in T, (h ∘ e) p ∂(volume.prod volume) := by
    exact (he.setIntegral_preimage_emb e.measurableEmbedding h (TauCeti.cylinder B '' S)).symm
  rw [hstep1, ← integral_indicator hT, integral_prod_symm _ hind_int]
  rw [← integral_indicator hB]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  by_cases hy : y ∈ B
  · rw [indicator_of_mem hy]
    have hfib_eq : {z : ℝ | ∃ hy' : y ∈ B, (⟨y, hy'⟩, z) ∈ S} = {z : ℝ | (⟨y, hy⟩, z) ∈ S} := by
      ext z
      simp [hy]
    rw [hfib_eq, ← integral_indicator (hS_fib ⟨y, hy⟩)]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    have hmem : (z, y) ∈ T ↔ z ∈ {z : ℝ | (⟨y, hy⟩, z) ∈ S} := by
      change e (z, y) ∈ TauCeti.cylinder B '' S ↔ (⟨y, hy⟩, z) ∈ S
      rw [MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons, TauCeti.mem_image_cylinder]
      simp [hy]
    by_cases hz : z ∈ {z : ℝ | (⟨y, hy⟩, z) ∈ S}
    · dsimp only
      rw [indicator_of_mem (hmem.mpr hz), indicator_of_mem hz]
      simp [e]
    · dsimp only
      rw [indicator_of_notMem (mt hmem.mp hz), indicator_of_notMem hz]
  · rw [indicator_of_notMem hy]
    have hzero : ∀ z : ℝ, T.indicator (h ∘ e) (z, y) = 0 := by
      intro z
      refine indicator_of_notMem ?_ _
      intro hmem
      change e (z, y) ∈ TauCeti.cylinder B '' S at hmem
      rw [MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons, TauCeti.mem_image_cylinder]
        at hmem
      exact hy (by simpa using hmem.1)
    simp [hzero]

/-- Iterated sector-integral formula for any CAD sector
`TauCeti.cylinder B '' TauCeti.sectorSet θ j` over a measurable base `B ⊆ Fin m → ℝ` cut out by
continuous section functions `θ`. -/
theorem setIntegral_image_cylinder_sectorSet_eq_iterated {m k : ℕ} {B : Set (Fin m → ℝ)}
    (hB : MeasurableSet B) {θ : Fin k → B → ℝ} (hθ : ∀ i, Continuous (θ i)) (j : Fin (k + 1))
    {h : (Fin (m + 1) → ℝ) → ℝ}
    (hh : IntegrableOn h (TauCeti.cylinder B '' TauCeti.sectorSet θ j) volume) :
    ∫ x in TauCeti.cylinder B '' TauCeti.sectorSet θ j, h x =
      ∫ y in B, ∫ z in sectorFiber θ j y, h (Fin.cons z y) := by
  have hopen : IsOpen (TauCeti.sectorSet θ j) := TauCeti.isOpen_sectorSet hθ j
  exact setIntegral_image_cylinder_eq_iterated hB
    (measurableSet_image_cylinder_of_isOpen hB hopen)
    (fun y ↦ (hopen.preimage (continuous_const.prodMk continuous_id)).measurableSet)
    hh

/-- Iterated sector-integral formula for a factorized integrand `g (Fin.tail x) * f (x 0)`,
pulling the base factor `g y` outside the inner vertical integral as in `\label{eq:CAD_CDF}`. -/
theorem setIntegral_image_cylinder_sectorSet_mul_eq_iterated {m k : ℕ} {B : Set (Fin m → ℝ)}
    (hB : MeasurableSet B) {θ : Fin k → B → ℝ} (hθ : ∀ i, Continuous (θ i)) (j : Fin (k + 1))
    {g : (Fin m → ℝ) → ℝ} {f : ℝ → ℝ}
    (hh : IntegrableOn (fun x : Fin (m + 1) → ℝ ↦ g (Fin.tail x) * f (x 0))
      (TauCeti.cylinder B '' TauCeti.sectorSet θ j) volume) :
    ∫ x in TauCeti.cylinder B '' TauCeti.sectorSet θ j, g (Fin.tail x) * f (x 0) =
      ∫ y in B, g y * ∫ z in sectorFiber θ j y, f z := by
  rw [setIntegral_image_cylinder_sectorSet_eq_iterated hB hθ j hh]
  refine setIntegral_congr_fun hB fun y _ ↦ ?_
  simpa using (integral_const_mul (g y) fun z ↦ f z)

/-- Iterated integral over a full-line cylinder sector (`k = 0`). -/
theorem setIntegral_image_cylinder_sectorSet_fin_zero {m : ℕ} {B : Set (Fin m → ℝ)}
    (hB : MeasurableSet B) (θ : Fin 0 → B → ℝ) (j : Fin 1) {h : (Fin (m + 1) → ℝ) → ℝ}
    (hh : IntegrableOn h (TauCeti.cylinder B '' TauCeti.sectorSet θ j) volume) :
    ∫ x in TauCeti.cylinder B '' TauCeti.sectorSet θ j, h x =
      ∫ y in B, ∫ z : ℝ, h (Fin.cons z y) := by
  rw [setIntegral_image_cylinder_sectorSet_eq_iterated hB (fun i ↦ Fin.elim0 i) j hh]
  refine setIntegral_congr_fun hB fun y hy ↦ ?_
  rw [sectorFiber_eq_univ_of_fin_zero θ j hy, Measure.restrict_univ]

/-- Iterated integral over the lowest unbounded sector `(-∞, hi y)` (`j = 0`). -/
theorem setIntegral_image_cylinder_sectorSet_zero {m k : ℕ} {B : Set (Fin m → ℝ)}
    (hB : MeasurableSet B) {θ : Fin (k + 1) → B → ℝ} (hθ : ∀ i, Continuous (θ i))
    (hmono : ∀ x, Monotone fun i ↦ θ i x) {hi : (Fin m → ℝ) → ℝ}
    (hhi : ∀ y : B, hi y.1 = θ 0 y) {h : (Fin (m + 1) → ℝ) → ℝ}
    (hh : IntegrableOn h (TauCeti.cylinder B '' TauCeti.sectorSet θ 0) volume) :
    ∫ x in TauCeti.cylinder B '' TauCeti.sectorSet θ 0, h x =
      ∫ y in B, ∫ z in Set.Iio (hi y), h (Fin.cons z y) := by
  rw [setIntegral_image_cylinder_sectorSet_eq_iterated hB hθ 0 hh]
  refine setIntegral_congr_fun hB fun y hy ↦ ?_
  rw [sectorFiber_zero_eq_Iio hmono hy, hhi ⟨y, hy⟩]

/-- Iterated integral over the highest unbounded sector `(lo y, ∞)` (`j = Fin.last (k + 1)`). -/
theorem setIntegral_image_cylinder_sectorSet_last {m k : ℕ} {B : Set (Fin m → ℝ)}
    (hB : MeasurableSet B) {θ : Fin (k + 1) → B → ℝ} (hθ : ∀ i, Continuous (θ i))
    (hmono : ∀ x, Monotone fun i ↦ θ i x) {lo : (Fin m → ℝ) → ℝ}
    (hlo : ∀ y : B, lo y.1 = θ (Fin.last k) y) {h : (Fin (m + 1) → ℝ) → ℝ}
    (hh : IntegrableOn h (TauCeti.cylinder B '' TauCeti.sectorSet θ (Fin.last (k + 1))) volume) :
    ∫ x in TauCeti.cylinder B '' TauCeti.sectorSet θ (Fin.last (k + 1)), h x =
      ∫ y in B, ∫ z in Set.Ioi (lo y), h (Fin.cons z y) := by
  rw [setIntegral_image_cylinder_sectorSet_eq_iterated hB hθ (Fin.last (k + 1)) hh]
  refine setIntegral_congr_fun hB fun y hy ↦ ?_
  rw [sectorFiber_last_eq_Ioi hmono hy, hlo ⟨y, hy⟩]

/-- Iterated integral over a bounded middle sector `(lo y, hi y)` (`j = i.castSucc.succ`). -/
theorem setIntegral_image_cylinder_sectorSet_castSucc_succ {m k : ℕ} {B : Set (Fin m → ℝ)}
    (hB : MeasurableSet B) {θ : Fin (k + 1) → B → ℝ} (hθ : ∀ i, Continuous (θ i))
    (hmono : ∀ x, Monotone fun i ↦ θ i x) (i : Fin k) {lo hi : (Fin m → ℝ) → ℝ}
    (hlo : ∀ y : B, lo y.1 = θ i.castSucc y) (hhi : ∀ y : B, hi y.1 = θ i.succ y)
    {h : (Fin (m + 1) → ℝ) → ℝ}
    (hh : IntegrableOn h (TauCeti.cylinder B '' TauCeti.sectorSet θ i.castSucc.succ) volume) :
    ∫ x in TauCeti.cylinder B '' TauCeti.sectorSet θ i.castSucc.succ, h x =
      ∫ y in B, ∫ z in Set.Ioo (lo y) (hi y), h (Fin.cons z y) := by
  rw [setIntegral_image_cylinder_sectorSet_eq_iterated hB hθ i.castSucc.succ hh]
  refine setIntegral_congr_fun hB fun y hy ↦ ?_
  rw [sectorFiber_castSucc_succ_eq_Ioo hmono i hy, hlo ⟨y, hy⟩, hhi ⟨y, hy⟩]

/-- Iterated interval-integral form of `setIntegral_image_cylinder_sectorSet_castSucc_succ`,
directly matching the inner definite integral `∫_{lo y}^{hi y} h (Fin.cons z y) dz` in
`\label{eq:CAD_CDF}`. -/
theorem setIntegral_image_cylinder_sectorSet_castSucc_succ_intervalIntegral {m k : ℕ}
    {B : Set (Fin m → ℝ)} (hB : MeasurableSet B) {θ : Fin (k + 1) → B → ℝ}
    (hθ : ∀ i, Continuous (θ i)) (hmono : ∀ x, Monotone fun i ↦ θ i x) (i : Fin k)
    {lo hi : (Fin m → ℝ) → ℝ} (hlo : ∀ y : B, lo y.1 = θ i.castSucc y)
    (hhi : ∀ y : B, hi y.1 = θ i.succ y) {h : (Fin (m + 1) → ℝ) → ℝ}
    (hh : IntegrableOn h (TauCeti.cylinder B '' TauCeti.sectorSet θ i.castSucc.succ) volume) :
    ∫ x in TauCeti.cylinder B '' TauCeti.sectorSet θ i.castSucc.succ, h x =
      ∫ y in B, ∫ z in lo y..hi y, h (Fin.cons z y) := by
  rw [setIntegral_image_cylinder_sectorSet_castSucc_succ hB hθ hmono i hlo hhi hh]
  refine setIntegral_congr_fun hB fun y hy ↦ ?_
  have hle : lo y ≤ hi y := by
    rw [hlo ⟨y, hy⟩, hhi ⟨y, hy⟩]
    exact hmono ⟨y, hy⟩ (Fin.castSucc_le_succ i)
  rw [intervalIntegral.integral_of_le hle, ← MeasureTheory.integral_Ioc_eq_integral_Ioo]

/-- Direct iterated-integral formula for an open band `{(y, z) ∈ B × ℝ | lo y < z < hi y}` cut out
by arbitrary continuous boundary functions `lo hi : B → ℝ` over a measurable base `B`. -/
theorem setIntegral_image_cylinder_Ioo_eq_iterated {m : ℕ} {B : Set (Fin m → ℝ)}
    (hB : MeasurableSet B) {lo hi : B → ℝ} (hlo : Continuous lo) (hhi : Continuous hi)
    {h : (Fin (m + 1) → ℝ) → ℝ}
    (hh : IntegrableOn h
      (TauCeti.cylinder B '' {p : B × ℝ | lo p.1 < p.2 ∧ p.2 < hi p.1}) volume) :
    ∫ x in TauCeti.cylinder B '' {p : B × ℝ | lo p.1 < p.2 ∧ p.2 < hi p.1}, h x =
      ∫ y in B, ∫ z in {z : ℝ | ∃ hy : y ∈ B, lo ⟨y, hy⟩ < z ∧ z < hi ⟨y, hy⟩},
        h (Fin.cons z y) := by
  have hopen : IsOpen {p : B × ℝ | lo p.1 < p.2 ∧ p.2 < hi p.1} :=
    (isOpen_lt (hlo.comp continuous_fst) continuous_snd).inter
      (isOpen_lt continuous_snd (hhi.comp continuous_fst))
  exact setIntegral_image_cylinder_eq_iterated hB
    (measurableSet_image_cylinder_of_isOpen hB hopen)
    (fun y ↦ (hopen.preimage (continuous_const.prodMk continuous_id)).measurableSet)
    hh

end Papers.arxiv_2606_24514
