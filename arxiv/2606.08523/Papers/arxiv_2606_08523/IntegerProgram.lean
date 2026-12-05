module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Riley Brown, Istvan Miklos,
   "Fixed-Parameter Tractability of $t$-Uniform Hypergraphicality", arXiv:2606.08523 (v1),
   https://arxiv.org/abs/2606.08523. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.IntegerProgramming.BoxEqualityILP.Defs
public import PaperLib.Optimization.IntegerProgramming.HalfspaceSystem
public import Papers.arxiv_2606_08523.Spectrum

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Papers.arxiv_2606_08523.HingeFlip

/-!
# Integer Programming Formulation and Equivalence for $t$-Uniform Hypergraphicality

This module formalizes the integer programming formulation of $t$-uniform hypergraphicality in
fixed dimension and proves its exact equivalence with degree-sequence realizability under standard
Lean axioms:

1. **Degree constraints, capacity constraints, and equivalence**: defines
   `SatisfiesDegreeConstraints`, `SatisfiesCapacityConstraints`, `IsFeasibleSpectrum`, and the
   subtype-indexed variant `IsFeasibleEdgeTypeSpectrum`, proves the forward soundness direction
   `isFeasibleSpectrum_spectrum_of_degree_eq`, constructs a realizing spectrum union
   `exists_uniformHypergraph_with_spectrum`, performs iterative subset balancing across vertex
   classes in `exists_realization_of_class_degree_sums`, and concludes the full characterization
   `isHypergraphical_prescribedDegree_iff_exists_isFeasibleSpectrum` and
   `isHypergraphical_prescribedDegreeSeq_iff_exists_isFeasibleSpectrum`.
2. **Canonical base-`(t + 1)` type-code enumeration, `hypergraphIP`, and `hypergraphBoxILP`**:
   defines the computable digit representation `typeCodeDigit`, `typeCodeDigitSum`,
   `validTypeCodes`, the bijection `validTypeCodesEquivEdgeType` with `EdgeType k t` via
   `edgeTypeOfCode` and `codeOfEdgeType`, the capacity formula `hypergraphCodeCapacity`, the
   explicit `Optimization.IntHalfspaceProblem` instance `hypergraphIP` and companion
   `Optimization.BoxEqualityILP` instance `hypergraphBoxILP`, together with their dimensions,
   exact `boxEqualityILPParam`, `toIntList` serializations, and feasibility equivalence theorems.

## Main declarations

- `Papers.arxiv_2606_08523.SatisfiesDegreeConstraints`, `SatisfiesCapacityConstraints`,
  `IsFeasibleSpectrum`, `IsFeasibleEdgeTypeSpectrum`
- `Papers.arxiv_2606_08523.isFeasibleSpectrum_spectrum_of_degree_eq`,
  `exists_uniformHypergraph_with_spectrum`, `exists_realization_of_class_degree_sums`
- `Papers.arxiv_2606_08523.isHypergraphical_prescribedDegree_iff_exists_isFeasibleSpectrum`,
  `isHypergraphical_prescribedDegreeSeq_iff_exists_isFeasibleSpectrum`
- `Papers.arxiv_2606_08523.typeCodeDigit`, `typeCodeDigitSum`, `validTypeCodes`,
  `edgeTypeOfCode`, `codeOfEdgeType`, `validTypeCodesEquivEdgeType`
- `Papers.arxiv_2606_08523.hypergraphCodeCapacity`, `hypergraphIP`, `hypergraphBoxILP`,
  `hypergraphIP_toIntList`, `hypergraphBoxILP_toIntList`,
  `boxEqualityILPParam_hypergraphBoxILP`, `isHypergraphical_iff_hypergraphIP_isFeasible`,
  `isHypergraphical_iff_hypergraphBoxILP_isFeasible`,
  `mem_compressedHypergraphicalityLanguage_iff_hypergraphIP_isFeasible`,
  `mem_compressedHypergraphicalityLanguage_iff_hypergraphBoxILP_isFeasible`

## Source correspondence

- `sn-article.tex` (`arXiv:2606.08523v1`, Section 3,
  lines 418–487):
  - Degree constraints (`\label{eq:degree-constraints}`, `sn-article.tex:418–423`):
    `SatisfiesDegreeConstraints`.
  - Capacity constraints and IP formulation (`\label{eq:capacity-constraints}`,
    `sn-article.tex:454–464`): `SatisfiesCapacityConstraints`, `IsFeasibleSpectrum`,
    `validTypeCodes`, `hypergraphCodeCapacity`, `hypergraphIP`, `hypergraphBoxILP`,
    `hypergraphIP_numVars_eq_choose`, `hypergraphIP_numRows`,
    `boxEqualityILPParam_hypergraphBoxILP`.
  - Lemma 4 (`\label{lem:ip_equivalence}`, `sn-article.tex:468–487`):
    `isFeasibleSpectrum_spectrum_of_degree_eq`, `exists_uniformHypergraph_with_spectrum`,
    `exists_realization_of_class_degree_sums`,
    `isHypergraphical_prescribedDegree_iff_exists_isFeasibleSpectrum`,
    `isHypergraphical_prescribedDegreeSeq_iff_exists_isFeasibleSpectrum`,
    `isHypergraphical_iff_hypergraphIP_isFeasible`,
    `isHypergraphical_iff_hypergraphBoxILP_isFeasible`,
    `mem_compressedHypergraphicalityLanguage_iff_hypergraphIP_isFeasible`,
    `mem_compressedHypergraphicalityLanguage_iff_hypergraphBoxILP_isFeasible`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2606_08523

open Finset

/-! ### Degree constraints, capacity constraints, and Lemma 4 -/

/-- Degree-constraint predicate requiring that the spectrum vector `y` matches the total
prescribed degree `(classes[i]).2 * (classes[i]).1` in every degree class `i`. -/
def SatisfiesDegreeConstraints (t : ℕ) (classes : List (ℕ × ℕ))
    (y : (Fin classes.length →₀ ℕ) → ℤ) : Prop :=
  ∀ i : Fin classes.length,
    ∑ x ∈ edgeTypes classes.length t, (x i : ℤ) * y x =
      ((classes[i]).2 : ℤ) * ((classes[i]).1 : ℤ)

/-- Definitional unfolding of `SatisfiesDegreeConstraints`. -/
theorem satisfiesDegreeConstraints_def (t : ℕ) (classes : List (ℕ × ℕ))
    (y : (Fin classes.length →₀ ℕ) → ℤ) :
    SatisfiesDegreeConstraints t classes y =
      (∀ i : Fin classes.length,
        ∑ x ∈ edgeTypes classes.length t, (x i : ℤ) * y x =
          ((classes[i]).2 : ℤ) * ((classes[i]).1 : ℤ)) := by
  rfl

/-- Equivalence characterization of `SatisfiesDegreeConstraints`. -/
@[simp, grind =]
theorem satisfiesDegreeConstraints_iff {t : ℕ} {classes : List (ℕ × ℕ)}
    {y : (Fin classes.length →₀ ℕ) → ℤ} :
    SatisfiesDegreeConstraints t classes y ↔
      ∀ i : Fin classes.length,
        ∑ x ∈ edgeTypes classes.length t, (x i : ℤ) * y x =
          ((classes[i]).2 : ℤ) * ((classes[i]).1 : ℤ) := by
  rfl

/-- Capacity-constraint predicate requiring `0 ≤ y x ≤ typeCapacity classes x` for every
hyperedge type `x ∈ edgeTypes classes.length t`. -/
def SatisfiesCapacityConstraints (t : ℕ) (classes : List (ℕ × ℕ))
    (y : (Fin classes.length →₀ ℕ) → ℤ) : Prop :=
  ∀ x ∈ edgeTypes classes.length t, 0 ≤ y x ∧ y x ≤ (typeCapacity classes x : ℤ)

/-- Definitional unfolding of `SatisfiesCapacityConstraints`. -/
theorem satisfiesCapacityConstraints_def (t : ℕ) (classes : List (ℕ × ℕ))
    (y : (Fin classes.length →₀ ℕ) → ℤ) :
    SatisfiesCapacityConstraints t classes y =
      (∀ x ∈ edgeTypes classes.length t, 0 ≤ y x ∧ y x ≤ (typeCapacity classes x : ℤ)) := by
  rfl

/-- Equivalence characterization of `SatisfiesCapacityConstraints`. -/
@[simp, grind =]
theorem satisfiesCapacityConstraints_iff {t : ℕ} {classes : List (ℕ × ℕ)}
    {y : (Fin classes.length →₀ ℕ) → ℤ} :
    SatisfiesCapacityConstraints t classes y ↔
      ∀ x ∈ edgeTypes classes.length t, 0 ≤ y x ∧ y x ≤ (typeCapacity classes x : ℤ) := by
  rfl

/-- Combined feasibility predicate requiring both degree and capacity constraints for an
integer-valued spectrum vector `y`. -/
def IsFeasibleSpectrum (t : ℕ) (classes : List (ℕ × ℕ))
    (y : (Fin classes.length →₀ ℕ) → ℤ) : Prop :=
  SatisfiesDegreeConstraints t classes y ∧ SatisfiesCapacityConstraints t classes y

/-- Definitional unfolding of `IsFeasibleSpectrum`. -/
theorem isFeasibleSpectrum_def (t : ℕ) (classes : List (ℕ × ℕ))
    (y : (Fin classes.length →₀ ℕ) → ℤ) :
    IsFeasibleSpectrum t classes y =
      (SatisfiesDegreeConstraints t classes y ∧ SatisfiesCapacityConstraints t classes y) := by
  rfl

/-- Equivalence characterization of `IsFeasibleSpectrum`. -/
@[simp, grind =]
theorem isFeasibleSpectrum_iff {t : ℕ} {classes : List (ℕ × ℕ)}
    {y : (Fin classes.length →₀ ℕ) → ℤ} :
    IsFeasibleSpectrum t classes y ↔
      SatisfiesDegreeConstraints t classes y ∧ SatisfiesCapacityConstraints t classes y := by
  rfl

/-- Subtype-indexed feasibility predicate on `EdgeType classes.length t → ℤ`. -/
def IsFeasibleEdgeTypeSpectrum (t : ℕ) (classes : List (ℕ × ℕ))
    (y : EdgeType classes.length t → ℤ) : Prop :=
  (∀ i : Fin classes.length,
    ∑ x : EdgeType classes.length t, (x.1 i : ℤ) * y x =
      ((classes[i]).2 : ℤ) * ((classes[i]).1 : ℤ)) ∧
    ∀ x : EdgeType classes.length t, 0 ≤ y x ∧ y x ≤ (typeCapacity classes x.1 : ℤ)

/-- Definitional unfolding of `IsFeasibleEdgeTypeSpectrum`. -/
theorem isFeasibleEdgeTypeSpectrum_def (t : ℕ) (classes : List (ℕ × ℕ))
    (y : EdgeType classes.length t → ℤ) :
    IsFeasibleEdgeTypeSpectrum t classes y =
      ((∀ i : Fin classes.length,
        ∑ x : EdgeType classes.length t, (x.1 i : ℤ) * y x =
          ((classes[i]).2 : ℤ) * ((classes[i]).1 : ℤ)) ∧
        ∀ x : EdgeType classes.length t, 0 ≤ y x ∧ y x ≤ (typeCapacity classes x.1 : ℤ)) := by
  rfl

/-- Equivalence characterization of `IsFeasibleEdgeTypeSpectrum`. -/
@[simp, grind =]
theorem isFeasibleEdgeTypeSpectrum_iff {t : ℕ} {classes : List (ℕ × ℕ)}
    {y : EdgeType classes.length t → ℤ} :
    IsFeasibleEdgeTypeSpectrum t classes y ↔
      (∀ i : Fin classes.length,
        ∑ x : EdgeType classes.length t, (x.1 i : ℤ) * y x =
          ((classes[i]).2 : ℤ) * ((classes[i]).1 : ℤ)) ∧
        ∀ x : EdgeType classes.length t, 0 ≤ y x ∧ y x ≤ (typeCapacity classes x.1 : ℤ) := by
  rfl

/-- Existence of a feasible spectrum vector on `Fin classes.length →₀ ℕ` is equivalent to
existence of a feasible spectrum vector indexed by `EdgeType classes.length t`. -/
theorem exists_isFeasibleSpectrum_iff_exists_isFeasibleEdgeTypeSpectrum
    (t : ℕ) (classes : List (ℕ × ℕ)) :
    (∃ y, IsFeasibleSpectrum t classes y) ↔ ∃ y, IsFeasibleEdgeTypeSpectrum t classes y := by
  constructor
  · rintro ⟨y, hy⟩
    rw [isFeasibleSpectrum_iff, satisfiesDegreeConstraints_iff,
      satisfiesCapacityConstraints_iff] at hy
    refine ⟨fun x ↦ y x.1, isFeasibleEdgeTypeSpectrum_iff.mpr ⟨fun i ↦ ?_, fun x ↦ hy.2 x.1 x.2⟩⟩
    rw [Finset.sum_coe_sort (edgeTypes classes.length t) (fun x ↦ (x i : ℤ) * y x)]
    exact hy.1 i
  · rintro ⟨y, hy⟩
    rw [isFeasibleEdgeTypeSpectrum_iff] at hy
    let y' : (Fin classes.length →₀ ℕ) → ℤ :=
      fun x ↦ if hx : x ∈ edgeTypes classes.length t then y ⟨x, hx⟩ else 0
    refine ⟨y', isFeasibleSpectrum_iff.mpr ⟨satisfiesDegreeConstraints_iff.mpr fun i ↦ ?_,
      satisfiesCapacityConstraints_iff.mpr fun x hx ↦ ?_⟩⟩
    · rw [← Finset.sum_coe_sort (edgeTypes classes.length t) (fun x ↦ (x i : ℤ) * y' x)]
      have hcongr :
          ∑ x : EdgeType classes.length t, (x.1 i : ℤ) * y' x.1 =
            ∑ x : EdgeType classes.length t, (x.1 i : ℤ) * y x := by
        refine sum_congr rfl fun x _ ↦ ?_
        dsimp only [y']
        rw [dite_eq_left x.2]
      rw [hcongr]
      exact hy.1 i
    · dsimp only [y']
      rw [dite_eq_left hx]
      exact hy.2 ⟨x, hx⟩

/-- Forward soundness direction: the spectrum vector of any realization `H` of
`prescribedDegree classes` satisfies both the degree and capacity constraints. -/
theorem isFeasibleSpectrum_spectrum_of_degree_eq {t : ℕ} {classes : List (ℕ × ℕ)}
    {H : TauCeti.UniformHypergraph t (ClassVertex classes)}
    (hdeg : ∀ v : ClassVertex classes, H.degree v = prescribedDegree classes v) :
    IsFeasibleSpectrum t classes (fun x ↦ (spectrum classes H x : ℤ)) := by
  rw [isFeasibleSpectrum_iff, satisfiesDegreeConstraints_iff, satisfiesCapacityConstraints_iff]
  refine ⟨fun i ↦ ?_, fun x _ ↦ ⟨Int.natCast_nonneg _, Int.ofNat_le.mpr ?_⟩⟩
  · exact_mod_cast sum_edgeType_mul_spectrum_eq_mul_of_degree_eq classes H hdeg i
  · exact spectrum_le_typeCapacity classes H x

/-- Given a capacity-feasible spectrum `y`, taking the union of single-type realizations across
`edgeTypes classes.length t` yields a `t`-uniform hypergraph with spectrum `y`. -/
theorem exists_uniformHypergraph_with_spectrum {t : ℕ} {classes : List (ℕ × ℕ)}
    {y : (Fin classes.length →₀ ℕ) → ℤ} (hy : SatisfiesCapacityConstraints t classes y) :
    ∃ H : TauCeti.UniformHypergraph t (ClassVertex classes),
      ∀ x ∈ edgeTypes classes.length t, (spectrum classes H x : ℤ) = y x := by
  rw [satisfiesCapacityConstraints_iff] at hy
  let Hfam : (Fin classes.length →₀ ℕ) → TauCeti.UniformHypergraph t (ClassVertex classes) :=
    fun x ↦
      if hx : x ∈ edgeTypes classes.length t then
        Classical.choose (exists_uniformHypergraph_of_type_card_int hx (hy x hx).1 (hy x hx).2)
      else TauCeti.UniformHypergraph.empty t (ClassVertex classes)
  have hfam_type : ∀ x ∈ edgeTypes classes.length t,
      ∀ e ∈ (Hfam x).edges, edgeType classes e = x := by
    intro x hx
    have hspec :=
      Classical.choose_spec (exists_uniformHypergraph_of_type_card_int hx (hy x hx).1 (hy x hx).2)
    dsimp only [Hfam]
    rw [dite_eq_left hx]
    exact hspec.1
  have hfam_card : ∀ x ∈ edgeTypes classes.length t, (#(Hfam x).edges : ℤ) = y x := by
    intro x hx
    have hspec :=
      Classical.choose_spec (exists_uniformHypergraph_of_type_card_int hx (hy x hx).1 (hy x hx).2)
    dsimp only [Hfam]
    rw [dite_eq_left hx]
    exact hspec.2
  let H : TauCeti.UniformHypergraph t (ClassVertex classes) :=
    { edges := (edgeTypes classes.length t).biUnion (fun x ↦ (Hfam x).edges)
      edge_card := fun e he ↦ by
        rcases mem_biUnion.mp he with ⟨x, _, hex⟩
        exact (Hfam x).edge_card e hex }
  refine ⟨H, fun x hx ↦ ?_⟩
  have hfactor : (factor classes H x).edges = (Hfam x).edges := by
    ext e
    rw [mem_factor_edges_iff]
    constructor
    · rintro ⟨heH, hetype⟩
      rcases mem_biUnion.mp heH with ⟨x', hx', hex'⟩
      obtain rfl : x' = x := (hfam_type x' hx' e hex').symm.trans hetype
      exact hex'
    · intro hex
      exact ⟨mem_biUnion.mpr ⟨x, hx, hex⟩, hfam_type x hx e hex⟩
  rw [spectrum_apply, hfactor, hfam_card x hx]

/-- Iterative subset balancing across degree classes: any `t`-uniform hypergraph whose total
degree in each class `degreeClassFinset classes i` equals `(classes[i]).2 * (classes[i]).1` can
be transformed into a realization of `prescribedDegree classes`. -/
theorem exists_realization_of_class_degree_sums {t : ℕ} {classes : List (ℕ × ℕ)}
    (H : TauCeti.UniformHypergraph t (ClassVertex classes))
    (hsum : ∀ i : Fin classes.length,
      ∑ v ∈ degreeClassFinset classes i, H.degree v = (classes[i]).2 * (classes[i]).1) :
    ∃ H' : TauCeti.UniformHypergraph t (ClassVertex classes),
      ∀ v : ClassVertex classes, H'.degree v = prescribedDegree classes v := by
  have hind : ∀ m : ℕ, m ≤ classes.length →
      ∃ Hm : TauCeti.UniformHypergraph t (ClassVertex classes),
        (∀ i : Fin classes.length, i.1 < m →
          ∀ v ∈ degreeClassFinset classes i, Hm.degree v = prescribedDegree classes v) ∧
        (∀ i : Fin classes.length, m ≤ i.1 →
          ∀ v ∈ degreeClassFinset classes i, Hm.degree v = H.degree v) := by
    intro m hm
    induction m with
    | zero =>
      exact ⟨H, fun _ hi ↦ (Nat.not_lt_zero _ hi).elim, fun _ _ _ _ ↦ rfl⟩
    | succ m ih =>
      rcases ih (Nat.le_of_succ_le hm) with ⟨Hm, hdone, hrest⟩
      let im : Fin classes.length := ⟨m, hm⟩
      have hsum_im : ∑ v ∈ degreeClassFinset classes im, Hm.degree v =
          #(degreeClassFinset classes im) * (classes[im]).1 := by
        rw [card_degreeClassFinset]
        calc ∑ v ∈ degreeClassFinset classes im, Hm.degree v
            = ∑ v ∈ degreeClassFinset classes im, H.degree v :=
              sum_congr rfl fun v hv ↦ hrest im (le_refl m) v hv
          _ = (classes[im]).2 * (classes[im]).1 := hsum im
      rcases exists_regular_on_subset_of_sum_eq_card_mul Hm (degreeClassFinset classes im)
        (classes[im]).1 hsum_im with ⟨Hm', hout, hin⟩
      refine ⟨Hm', fun i hi v hv ↦ ?_, fun i hi v hv ↦ ?_⟩
      · by_cases him : i.1 = m
        · obtain rfl : i = im := Fin.ext him
          rw [hin v hv, prescribedDegree_of_mem_degreeClassFinset hv]
        · have hne : i ≠ im := fun h ↦ him (congrArg Fin.val h)
          have hvnot : v ∉ degreeClassFinset classes im :=
            Finset.disjoint_left.mp (disjoint_degreeClassFinset hne) hv
          rw [hout v hvnot]
          exact hdone i (by omega) v hv
      · have hne : i ≠ im := fun h ↦ by
          have hval := congrArg Fin.val h
          dsimp [im] at hval
          omega
        have hvnot : v ∉ degreeClassFinset classes im :=
          Finset.disjoint_left.mp (disjoint_degreeClassFinset hne) hv
        rw [hout v hvnot]
        exact hrest i (by omega) v hv
  rcases hind classes.length le_rfl with ⟨H', hdone, _⟩
  exact ⟨H', fun v ↦ hdone v.1 v.1.2 v (mem_degreeClassFinset_iff.mpr rfl)⟩

/-- Lemma 4 (`prescribedDegree` version): `prescribedDegree classes` is `t`-hypergraphical on
`ClassVertex classes` if and only if there exists a feasible spectrum vector. -/
theorem isHypergraphical_prescribedDegree_iff_exists_isFeasibleSpectrum
    (t : ℕ) (classes : List (ℕ × ℕ)) :
    IsHypergraphical t (prescribedDegree classes) ↔ ∃ y, IsFeasibleSpectrum t classes y := by
  constructor
  · intro hd
    rcases isHypergraphical_iff.mp hd with ⟨H, hH⟩
    exact ⟨fun x ↦ (spectrum classes H x : ℤ), isFeasibleSpectrum_spectrum_of_degree_eq hH⟩
  · rintro ⟨y, hdeg, hcap⟩
    rcases exists_uniformHypergraph_with_spectrum hcap with ⟨H, hspec⟩
    have hsum : ∀ i : Fin classes.length,
        ∑ v ∈ degreeClassFinset classes i, H.degree v = (classes[i]).2 * (classes[i]).1 := by
      intro i
      rw [← sum_edgeType_mul_spectrum_eq_sum_degree classes H i]
      have hcongr :
          ∑ x ∈ edgeTypes classes.length t, (x i : ℤ) * (spectrum classes H x : ℤ) =
            ∑ x ∈ edgeTypes classes.length t, (x i : ℤ) * y x := by
        refine sum_congr rfl fun x hx ↦ ?_
        rw [hspec x hx]
      have hz := hcongr.trans (satisfiesDegreeConstraints_iff.mp hdeg i)
      exact_mod_cast hz
    exact isHypergraphical_iff.mpr (exists_realization_of_class_degree_sums H hsum)

/-- Lemma 4 (`prescribedDegreeSeq` version): `prescribedDegreeSeq classes` is `t`-hypergraphical
on `Fin (totalVertices classes)` if and only if there exists a feasible spectrum vector. -/
theorem isHypergraphical_prescribedDegreeSeq_iff_exists_isFeasibleSpectrum
    (t : ℕ) (classes : List (ℕ × ℕ)) :
    IsHypergraphical t (prescribedDegreeSeq classes) ↔ ∃ y, IsFeasibleSpectrum t classes y := by
  rw [isHypergraphical_prescribedDegreeSeq_iff,
    isHypergraphical_prescribedDegree_iff_exists_isFeasibleSpectrum]

/-! ### Canonical base-`(t + 1)` type-code enumeration and `hypergraphIP` -/

/-- Extracts the `i`-th base-`(t + 1)` digit of a nonnegative integer type code `c`. -/
def typeCodeDigit (t c i : ℕ) : ℕ :=
  (c / (t + 1) ^ i) % (t + 1)

/-- Definitional unfolding of `typeCodeDigit`. -/
theorem typeCodeDigit_def (t c i : ℕ) :
    typeCodeDigit t c i = (c / (t + 1) ^ i) % (t + 1) := by rfl

/-- Evaluating `typeCodeDigit` at index `0` reduces to `c % (t + 1)`. -/
@[simp, grind =]
theorem typeCodeDigit_zero_right (t c : ℕ) : typeCodeDigit t c 0 = c % (t + 1) := by
  simp [typeCodeDigit_def]

/-- Shifting the index of `typeCodeDigit` by `1` divides the code `c` by `t + 1`. -/
@[simp, grind =]
theorem typeCodeDigit_succ (t c i : ℕ) :
    typeCodeDigit t c (i + 1) = typeCodeDigit t (c / (t + 1)) i := by
  rw [typeCodeDigit_def, typeCodeDigit_def, pow_succ', Nat.div_div_eq_div_mul]

/-- Every base-`(t + 1)` digit is strictly less than `t + 1`. -/
theorem typeCodeDigit_lt (t c i : ℕ) : typeCodeDigit t c i < t + 1 :=
  Nat.mod_lt _ (Nat.succ_pos t)

/-- Every base-`(t + 1)` digit is at most `t`. -/
theorem typeCodeDigit_le (t c i : ℕ) : typeCodeDigit t c i ≤ t :=
  Nat.lt_succ_iff.mp (typeCodeDigit_lt t c i)

/-- Sum of the first `k` base-`(t + 1)` digits of a type code `c`. -/
def typeCodeDigitSum (k t c : ℕ) : ℕ :=
  ((List.range k).map (typeCodeDigit t c)).sum

/-- Definitional unfolding of `typeCodeDigitSum`. -/
theorem typeCodeDigitSum_def (k t c : ℕ) :
    typeCodeDigitSum k t c = ((List.range k).map (typeCodeDigit t c)).sum := by rfl

/-- Summation formula for `typeCodeDigitSum k t c` over `Fin k`. -/
theorem typeCodeDigitSum_eq_sum_fin (k t c : ℕ) :
    typeCodeDigitSum k t c = ∑ i : Fin k, typeCodeDigit t c i.1 := by
  rw [typeCodeDigitSum_def]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      ih, Fin.sum_univ_castSucc]
    rfl

/-- Canonical list of valid base-`(t + 1)` codes `c < (t + 1) ^ k` whose first `k` digits sum to
`t`. -/
def validTypeCodes (k t : ℕ) : List ℕ :=
  (List.range ((t + 1) ^ k)).filter (fun c ↦ decide (typeCodeDigitSum k t c = t))

/-- Definitional unfolding of `validTypeCodes`. -/
theorem validTypeCodes_def (k t : ℕ) :
    validTypeCodes k t =
      (List.range ((t + 1) ^ k)).filter (fun c ↦ decide (typeCodeDigitSum k t c = t)) := by rfl

/-- The list `validTypeCodes k t` contains no duplicates. -/
theorem nodup_validTypeCodes (k t : ℕ) : (validTypeCodes k t).Nodup :=
  List.Nodup.filter _ List.nodup_range

/-- Membership characterization for `validTypeCodes k t`. -/
@[simp, grind =]
theorem mem_validTypeCodes_iff {k t c : ℕ} :
    c ∈ validTypeCodes k t ↔ c < (t + 1) ^ k ∧ typeCodeDigitSum k t c = t := by
  simp [validTypeCodes_def]

/-- Decodes a base-`(t + 1)` integer code `c` into a finitely supported vector `Fin k →₀ ℕ`. -/
noncomputable def edgeTypeOfCode (k t c : ℕ) : Fin k →₀ ℕ :=
  Finsupp.onFinset Finset.univ (fun i ↦ typeCodeDigit t c i.1) (fun i _ ↦ Finset.mem_univ i)

/-- Definitional unfolding of `edgeTypeOfCode`. -/
theorem edgeTypeOfCode_def (k t c : ℕ) :
    edgeTypeOfCode k t c =
      Finsupp.onFinset Finset.univ (fun i ↦ typeCodeDigit t c i.1)
        (fun i _ ↦ Finset.mem_univ i) := by
  rfl

/-- Coordinate evaluation of `edgeTypeOfCode k t c` at index `i : Fin k`. -/
@[simp, grind =]
theorem edgeTypeOfCode_apply (k t c : ℕ) (i : Fin k) :
    edgeTypeOfCode k t c i = typeCodeDigit t c i.1 := by
  rw [edgeTypeOfCode_def, Finsupp.onFinset_apply]

/-- Encodes a finitely supported vector `x : Fin k →₀ ℕ` as its base-`(t + 1)` integer code. -/
def codeOfEdgeType {k : ℕ} (t : ℕ) (x : Fin k →₀ ℕ) : ℕ :=
  ∑ i : Fin k, x i * (t + 1) ^ i.1

/-- Definitional unfolding of `codeOfEdgeType`. -/
theorem codeOfEdgeType_def {k : ℕ} (t : ℕ) (x : Fin k →₀ ℕ) :
    codeOfEdgeType t x = ∑ i : Fin k, x i * (t + 1) ^ i.1 := by rfl

private lemma sum_base_digits_lt_pow {k : ℕ} (t : ℕ) (f : Fin k → ℕ) (hf : ∀ i, f i ≤ t) :
    ∑ i : Fin k, f i * (t + 1) ^ i.1 < (t + 1) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    have hhead : ∑ i : Fin k, f i.castSucc * (t + 1) ^ i.1 < (t + 1) ^ k :=
      ih (fun i ↦ f i.castSucc) (fun i ↦ hf i.castSucc)
    have hlast : f (Fin.last k) * (t + 1) ^ k ≤ t * (t + 1) ^ k :=
      Nat.mul_le_mul_right ((t + 1) ^ k) (hf (Fin.last k))
    have hpow : (t + 1) ^ k + t * (t + 1) ^ k = (t + 1) ^ (k + 1) := by
      rw [pow_succ']
      ring
    change (∑ i : Fin k, f i.castSucc * (t + 1) ^ i.1) + f (Fin.last k) * (t + 1) ^ k <
      (t + 1) ^ (k + 1)
    omega

/-- If all entries of `x : Fin k →₀ ℕ` are at most `t`, then
`codeOfEdgeType t x < (t + 1) ^ k`. -/
theorem codeOfEdgeType_lt_pow {k t : ℕ} {x : Fin k →₀ ℕ} (hx : ∀ i, x i ≤ t) :
    codeOfEdgeType t x < (t + 1) ^ k :=
  sum_base_digits_lt_pow t x hx

private lemma typeCodeDigit_sum_base_digits {k : ℕ} (t : ℕ) (f : Fin k → ℕ) (hf : ∀ i, f i ≤ t)
    (i : Fin k) :
    typeCodeDigit t (∑ j : Fin k, f j * (t + 1) ^ j.1) i.1 = f i := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    rw [Fin.sum_univ_succ]
    have hmul :
        ∑ j : Fin k, f j.succ * (t + 1) ^ j.succ.1 =
          (t + 1) * ∑ j : Fin k, f j.succ * (t + 1) ^ j.1 := by
      rw [mul_sum]
      refine sum_congr rfl fun j _ ↦ ?_
      rw [Fin.val_succ, pow_succ']
      ring
    rw [Fin.val_zero, pow_zero, mul_one, hmul]
    let rest := ∑ j : Fin k, f j.succ * (t + 1) ^ j.1
    change typeCodeDigit t (f 0 + (t + 1) * rest) i.1 = f i
    have h0 : f 0 < t + 1 := Nat.lt_succ_of_le (hf 0)
    refine Fin.cases ?_ ?_ i
    · rw [Fin.val_zero, typeCodeDigit_zero_right, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0]
    · intro j
      rw [Fin.val_succ, typeCodeDigit_succ, Nat.add_mul_div_left _ _ (Nat.succ_pos t),
        Nat.div_eq_of_lt h0, zero_add]
      exact ih (fun m ↦ f m.succ) (fun m ↦ hf m.succ) j

/-- Reading the `i`-th digit of `codeOfEdgeType t x` recovers `x i` whenever all coordinates of
`x` are at most `t`. -/
theorem typeCodeDigit_codeOfEdgeType {k t : ℕ} {x : Fin k →₀ ℕ} (hx : ∀ i, x i ≤ t) (i : Fin k) :
    typeCodeDigit t (codeOfEdgeType t x) i.1 = x i :=
  typeCodeDigit_sum_base_digits t x hx i

private lemma sum_base_digits_typeCodeDigit {k t c : ℕ} (hc : c < (t + 1) ^ k) :
    ∑ i : Fin k, typeCodeDigit t c i.1 * (t + 1) ^ i.1 = c := by
  induction k generalizing c with
  | zero =>
    simp only [pow_zero, Nat.lt_one_iff] at hc
    subst hc
    simp
  | succ k ih =>
    rw [Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one, typeCodeDigit_zero_right]
    have hc_div : c / (t + 1) < (t + 1) ^ k := by
      rw [pow_succ'] at hc
      exact Nat.div_lt_of_lt_mul hc
    have htail :
        ∑ i : Fin k, typeCodeDigit t c i.succ.1 * (t + 1) ^ i.succ.1 =
          (t + 1) * ∑ i : Fin k, typeCodeDigit t (c / (t + 1)) i.1 * (t + 1) ^ i.1 := by
      rw [mul_sum]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [Fin.val_succ, typeCodeDigit_succ, pow_succ']
      ring
    rw [htail, ih hc_div, Nat.mod_add_div]

/-- Encoding `edgeTypeOfCode k t c` recovers `c` whenever `c < (t + 1) ^ k`. -/
theorem codeOfEdgeType_edgeTypeOfCode {k t c : ℕ} (hc : c < (t + 1) ^ k) :
    codeOfEdgeType t (edgeTypeOfCode k t c) = c := by
  rw [codeOfEdgeType_def]
  simp only [edgeTypeOfCode_apply]
  exact sum_base_digits_typeCodeDigit hc

/-- Every code in `validTypeCodes k t` decodes to a member of `edgeTypes k t`. -/
theorem edgeTypeOfCode_mem_edgeTypes {k t c : ℕ} (hc : c ∈ validTypeCodes k t) :
    edgeTypeOfCode k t c ∈ edgeTypes k t := by
  rw [mem_edgeTypes_iff]
  simp only [edgeTypeOfCode_apply, ← typeCodeDigitSum_eq_sum_fin]
  exact (mem_validTypeCodes_iff.mp hc).2

/-- Every type `x ∈ edgeTypes k t` encodes to a member of `validTypeCodes k t`. -/
theorem codeOfEdgeType_mem_validTypeCodes {k t : ℕ} {x : Fin k →₀ ℕ} (hx : x ∈ edgeTypes k t) :
    codeOfEdgeType t x ∈ validTypeCodes k t := by
  have hxle := le_of_mem_edgeTypes hx
  refine mem_validTypeCodes_iff.mpr ⟨codeOfEdgeType_lt_pow hxle, ?_⟩
  rw [typeCodeDigitSum_eq_sum_fin]
  calc ∑ i : Fin k, typeCodeDigit t (codeOfEdgeType t x) i.1
      = ∑ i : Fin k, x i := sum_congr rfl fun i _ ↦ typeCodeDigit_codeOfEdgeType hxle i
    _ = t := mem_edgeTypes_iff.mp hx

/-- Explicit equivalence between indices `Fin (validTypeCodes k t).length` and `EdgeType k t`. -/
noncomputable def validTypeCodesEquivEdgeType (k t : ℕ) :
    Fin (validTypeCodes k t).length ≃ EdgeType k t where
  toFun j := ⟨edgeTypeOfCode k t (validTypeCodes k t)[j],
    edgeTypeOfCode_mem_edgeTypes (List.getElem_mem j.2)⟩
  invFun x := ⟨(validTypeCodes k t).idxOf (codeOfEdgeType t x.1),
    List.idxOf_lt_length_iff.mpr (codeOfEdgeType_mem_validTypeCodes x.2)⟩
  left_inv j := by
    ext
    have hmem : (validTypeCodes k t)[j.1] ∈ validTypeCodes k t := List.getElem_mem j.2
    have hlt : (validTypeCodes k t)[j.1] < (t + 1) ^ k := (mem_validTypeCodes_iff.mp hmem).1
    dsimp
    rw [codeOfEdgeType_edgeTypeOfCode hlt, (nodup_validTypeCodes k t).idxOf_getElem j.1 j.2]
  right_inv x := by
    ext i
    have hidx : (validTypeCodes k t)[(validTypeCodes k t).idxOf (codeOfEdgeType t x.1)]'(
        List.idxOf_lt_length_iff.mpr (codeOfEdgeType_mem_validTypeCodes x.2)) =
        codeOfEdgeType t x.1 :=
      List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (codeOfEdgeType_mem_validTypeCodes x.2))
    dsimp
    rw [hidx, edgeTypeOfCode_apply, typeCodeDigit_codeOfEdgeType (le_of_mem_edgeTypes x.2) i]

/-- Underlying `Fin k →₀ ℕ` value of `validTypeCodesEquivEdgeType k t j`. -/
@[simp]
theorem validTypeCodesEquivEdgeType_apply_coe (k t : ℕ)
    (j : Fin (validTypeCodes k t).length) :
    ((validTypeCodesEquivEdgeType k t j) : Fin k →₀ ℕ) =
      edgeTypeOfCode k t (validTypeCodes k t)[j] := by
  rfl

/-- The number of valid type codes equals `#(edgeTypes k t)`. -/
theorem length_validTypeCodes_eq_card_edgeTypes (k t : ℕ) :
    (validTypeCodes k t).length = #(edgeTypes k t) := by
  have hcard := Fintype.card_congr (validTypeCodesEquivEdgeType k t)
  simpa [Fintype.card_fin, Fintype.card_coe] using hcard

/-- For `1 ≤ k`, the number of valid type codes equals `(t + k - 1).choose (k - 1)`. -/
theorem length_validTypeCodes_eq_choose {k t : ℕ} (hk : 1 ≤ k) :
    (validTypeCodes k t).length = (t + k - 1).choose (k - 1) := by
  rw [length_validTypeCodes_eq_card_edgeTypes, card_edgeTypes_eq_choose hk]

/-- Computable capacity upper bound `∏ᵢ nᵢ.choose (typeCodeDigit t c i)` for a base-`(t + 1)`
type code `c`. -/
def hypergraphCodeCapacity (t : ℕ) (classes : List (ℕ × ℕ)) (c : ℕ) : ℕ :=
  ∏ i : Fin classes.length, ((classes[i]).2).choose (typeCodeDigit t c i.1)

/-- Definitional unfolding of `hypergraphCodeCapacity`. -/
theorem hypergraphCodeCapacity_def (t : ℕ) (classes : List (ℕ × ℕ)) (c : ℕ) :
    hypergraphCodeCapacity t classes c =
      ∏ i : Fin classes.length, ((classes[i]).2).choose (typeCodeDigit t c i.1) := by
  rfl

/-- `hypergraphCodeCapacity` agrees with `typeCapacity classes` evaluated on `edgeTypeOfCode`. -/
@[simp]
theorem hypergraphCodeCapacity_eq_typeCapacity (t : ℕ) (classes : List (ℕ × ℕ)) (c : ℕ) :
    hypergraphCodeCapacity t classes c =
      typeCapacity classes (edgeTypeOfCode classes.length t c) := by
  simp [hypergraphCodeCapacity_def, typeCapacity_apply, edgeTypeOfCode_apply]

/-- Canonical integer half-space feasibility instance `hypergraphIP q` for a compressed
hypergraphicality instance `q = (t, classes)`. -/
def hypergraphIP (q : ℕ × List (ℕ × ℕ)) : Optimization.IntHalfspaceProblem :=
  let t := q.1
  let classes := q.2
  let k := classes.length
  let codes := validTypeCodes k t
  Optimization.IntHalfspaceProblem.ofEqAndBox
    (Matrix.of fun (i : Fin k) (j : Fin codes.length) ↦ (typeCodeDigit t codes[j] i.1 : ℤ))
    (fun i : Fin k ↦ ((classes[i]).2 : ℤ) * ((classes[i]).1 : ℤ))
    (fun _ : Fin codes.length ↦ 0)
    (fun j : Fin codes.length ↦ (hypergraphCodeCapacity t classes codes[j] : ℤ))

/-- Definitional unfolding of `hypergraphIP`. -/
theorem hypergraphIP_def (q : ℕ × List (ℕ × ℕ)) :
    hypergraphIP q =
      let t := q.1
      let classes := q.2
      let k := classes.length
      let codes := validTypeCodes k t
      Optimization.IntHalfspaceProblem.ofEqAndBox
        (Matrix.of fun (i : Fin k) (j : Fin codes.length) ↦ (typeCodeDigit t codes[j] i.1 : ℤ))
        (fun i : Fin k ↦ ((classes[i]).2 : ℤ) * ((classes[i]).1 : ℤ))
        (fun _ : Fin codes.length ↦ 0)
        (fun j : Fin codes.length ↦ (hypergraphCodeCapacity t classes codes[j] : ℤ)) := by
  rfl

/-- Number of decision variables of `hypergraphIP q`. -/
@[simp, grind =]
theorem hypergraphIP_numVars (q : ℕ × List (ℕ × ℕ)) :
    (hypergraphIP q).numVars = (validTypeCodes q.2.length q.1).length := by
  rw [hypergraphIP_def, Optimization.IntHalfspaceProblem.ofEqAndBox_numVars]

/-- Number of decision variables of `hypergraphIP q` expressed via
`#(edgeTypes q.2.length q.1)`. -/
theorem hypergraphIP_numVars_eq_card_edgeTypes (q : ℕ × List (ℕ × ℕ)) :
    (hypergraphIP q).numVars = #(edgeTypes q.2.length q.1) := by
  rw [hypergraphIP_numVars, length_validTypeCodes_eq_card_edgeTypes]

/-- For `1 ≤ q.2.length`, `(hypergraphIP q).numVars` equals
`(q.1 + q.2.length - 1).choose (q.2.length - 1)`. -/
theorem hypergraphIP_numVars_eq_choose {q : ℕ × List (ℕ × ℕ)} (hk : 1 ≤ q.2.length) :
    (hypergraphIP q).numVars = (q.1 + q.2.length - 1).choose (q.2.length - 1) := by
  rw [hypergraphIP_numVars, length_validTypeCodes_eq_choose hk]

/-- Number of half-space rows of `hypergraphIP q`. -/
@[simp, grind =]
theorem hypergraphIP_numRows (q : ℕ × List (ℕ × ℕ)) :
    (hypergraphIP q).numRows = 2 * q.2.length + 2 * (validTypeCodes q.2.length q.1).length := by
  rw [hypergraphIP_def, Optimization.IntHalfspaceProblem.ofEqAndBox_numRows]

/-- Explicit `List ℤ` serialization of `(hypergraphIP q).toIntList`. -/
theorem hypergraphIP_toIntList (q : ℕ × List (ℕ × ℕ)) :
    let t := q.1
    let classes := q.2
    let k := classes.length
    let codes := validTypeCodes k t
    let n := codes.length
    (hypergraphIP q).toIntList =
      ((2 * k + 2 * n : ℕ) : ℤ) :: (n : ℤ) ::
        (((List.finRange k).flatMap fun i ↦
            ((classes[i]).2 : ℤ) * ((classes[i]).1 : ℤ) ::
              (List.finRange n).map fun j ↦ (typeCodeDigit t codes[j] i.1 : ℤ)) ++
          ((List.finRange k).flatMap fun i ↦
            (-(((classes[i]).2 : ℤ) * ((classes[i]).1 : ℤ))) ::
              (List.finRange n).map fun j ↦ -(typeCodeDigit t codes[j] i.1 : ℤ)) ++
          ((List.finRange n).flatMap fun m ↦
            (0 : ℤ) :: (List.finRange n).map fun j ↦ if j = m then (-1 : ℤ) else 0) ++
          ((List.finRange n).flatMap fun m ↦
            (hypergraphCodeCapacity t classes codes[m] : ℤ) ::
              (List.finRange n).map fun j ↦ if j = m then (1 : ℤ) else 0)) := by
  rw [hypergraphIP_def]
  simpa [Matrix.of_apply] using
    Optimization.IntHalfspaceProblem.ofEqAndBox_toIntList
      (Matrix.of fun (i : Fin q.2.length) (j : Fin (validTypeCodes q.2.length q.1).length) ↦
        (typeCodeDigit q.1 (validTypeCodes q.2.length q.1)[j] i.1 : ℤ))
      (fun i : Fin q.2.length ↦ ((q.2[i]).2 : ℤ) * ((q.2[i]).1 : ℤ))
      (fun _ : Fin (validTypeCodes q.2.length q.1).length ↦ 0)
      (fun j : Fin (validTypeCodes q.2.length q.1).length ↦
        (hypergraphCodeCapacity q.1 q.2 (validTypeCodes q.2.length q.1)[j] : ℤ))

/-- Equivalence between `t`-hypergraphicality of `prescribedDegree q.2` and feasibility of
`hypergraphIP q`. -/
theorem isHypergraphical_iff_hypergraphIP_isFeasible (q : ℕ × List (ℕ × ℕ)) :
    IsHypergraphical q.1 (prescribedDegree q.2) ↔ (hypergraphIP q).IsFeasible := by
  rw [isHypergraphical_prescribedDegree_iff_exists_isFeasibleSpectrum,
    exists_isFeasibleSpectrum_iff_exists_isFeasibleEdgeTypeSpectrum, hypergraphIP_def,
    Optimization.IntHalfspaceProblem.isFeasible_ofEqAndBox_iff]
  let e := validTypeCodesEquivEdgeType q.2.length q.1
  constructor
  · rintro ⟨y, hdeg, hcap⟩
    refine ⟨y ∘ e, funext fun i ↦ ?_, fun j ↦ ?_⟩
    · simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
      calc ∑ j : Fin (validTypeCodes q.2.length q.1).length,
              (typeCodeDigit q.1 (validTypeCodes q.2.length q.1)[j] i.1 : ℤ) * y (e j)
          = ∑ j : Fin (validTypeCodes q.2.length q.1).length,
              (((e j).1 i : ℕ) : ℤ) * y (e j) := by
            refine sum_congr rfl fun j _ ↦ ?_
            simp [e]
        _ = ∑ x : EdgeType q.2.length q.1, (x.1 i : ℤ) * y x :=
            Fintype.sum_equiv e _ (fun x ↦ (x.1 i : ℤ) * y x) (fun _ ↦ rfl)
        _ = ((q.2[i]).2 : ℤ) * ((q.2[i]).1 : ℤ) := hdeg i
    · simpa [e] using hcap (e j)
  · rintro ⟨y, heq, hbox⟩
    refine ⟨y ∘ e.symm, isFeasibleEdgeTypeSpectrum_iff.mpr ⟨fun i ↦ ?_, fun x ↦ ?_⟩⟩
    · have hi := congrFun heq i
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply] at hi
      calc ∑ x : EdgeType q.2.length q.1, (x.1 i : ℤ) * (y ∘ e.symm) x
          = ∑ j : Fin (validTypeCodes q.2.length q.1).length, ((e j).1 i : ℤ) * y j := by
            symm
            exact Fintype.sum_equiv e _ (fun x ↦ (x.1 i : ℤ) * (y ∘ e.symm) x)
              (fun j ↦ by simp)
        _ = ∑ j : Fin (validTypeCodes q.2.length q.1).length,
              (typeCodeDigit q.1 (validTypeCodes q.2.length q.1)[j] i.1 : ℤ) * y j := by
            refine sum_congr rfl fun j _ ↦ ?_
            simp [e]
        _ = ((q.2[i]).2 : ℤ) * ((q.2[i]).1 : ℤ) := hi
    · have hcap_eq :
          hypergraphCodeCapacity q.1 q.2 (validTypeCodes q.2.length q.1)[e.symm x] =
            typeCapacity q.2 x.1 := by
        rw [hypergraphCodeCapacity_eq_typeCapacity, ← validTypeCodesEquivEdgeType_apply_coe]
        exact congrArg (typeCapacity q.2 ∘ Subtype.val) (e.apply_symm_apply x)
      simpa only [Function.comp_apply, hcap_eq] using hbox (e.symm x)

/-- Membership in `compressedHypergraphicalityLanguage` is equivalent to feasibility of
`hypergraphIP q`. -/
theorem mem_compressedHypergraphicalityLanguage_iff_hypergraphIP_isFeasible
    (q : ℕ × List (ℕ × ℕ)) :
    q ∈ compressedHypergraphicalityLanguage ↔ (hypergraphIP q).IsFeasible :=
  mem_compressedHypergraphicalityLanguage_iff.trans
    (isHypergraphical_iff_hypergraphIP_isFeasible q)

/-- Canonical box-constrained equality integer program `hypergraphBoxILP q` associated to a
compressed hypergraphicality instance `q = (t, classes)`. -/
def hypergraphBoxILP (q : ℕ × List (ℕ × ℕ)) : Optimization.BoxEqualityILP where
  numEqs := q.2.length
  numVars := (validTypeCodes q.2.length q.1).length
  A := Matrix.of fun (i : Fin q.2.length)
      (j : Fin (validTypeCodes q.2.length q.1).length) ↦
    (typeCodeDigit q.1 (validTypeCodes q.2.length q.1)[j] i.1 : ℤ)
  b := fun i : Fin q.2.length ↦ ((q.2[i]).2 : ℤ) * ((q.2[i]).1 : ℤ)
  lb := fun _ : Fin (validTypeCodes q.2.length q.1).length ↦ 0
  ub := fun j : Fin (validTypeCodes q.2.length q.1).length ↦
    (hypergraphCodeCapacity q.1 q.2 (validTypeCodes q.2.length q.1)[j] : ℤ)

/-- Definitional unfolding of `hypergraphBoxILP`. -/
theorem hypergraphBoxILP_def (q : ℕ × List (ℕ × ℕ)) :
    hypergraphBoxILP q =
      { numEqs := q.2.length
        numVars := (validTypeCodes q.2.length q.1).length
        A := Matrix.of fun (i : Fin q.2.length)
            (j : Fin (validTypeCodes q.2.length q.1).length) ↦
          (typeCodeDigit q.1 (validTypeCodes q.2.length q.1)[j] i.1 : ℤ)
        b := fun i : Fin q.2.length ↦ ((q.2[i]).2 : ℤ) * ((q.2[i]).1 : ℤ)
        lb := fun _ : Fin (validTypeCodes q.2.length q.1).length ↦ 0
        ub := fun j : Fin (validTypeCodes q.2.length q.1).length ↦
          (hypergraphCodeCapacity q.1 q.2 (validTypeCodes q.2.length q.1)[j] : ℤ) } := by
  rfl

/-- Number of linear equality constraints of `hypergraphBoxILP q`. -/
@[simp, grind =]
theorem hypergraphBoxILP_numEqs (q : ℕ × List (ℕ × ℕ)) :
    (hypergraphBoxILP q).numEqs = q.2.length := by
  rfl

/-- Number of decision variables of `hypergraphBoxILP q`. -/
@[simp, grind =]
theorem hypergraphBoxILP_numVars (q : ℕ × List (ℕ × ℕ)) :
    (hypergraphBoxILP q).numVars = (validTypeCodes q.2.length q.1).length := by
  rfl

/-- Converting `hypergraphBoxILP q` to a half-space system yields `hypergraphIP q`. -/
theorem hypergraphBoxILP_toIntHalfspace (q : ℕ × List (ℕ × ℕ)) :
    (hypergraphBoxILP q).toIntHalfspace = hypergraphIP q := by
  rw [Optimization.BoxEqualityILP.toIntHalfspace_def, hypergraphIP_def]
  rfl

/-- Maximum absolute matrix coefficient of `hypergraphBoxILP q`: equals `0` if `q.2.length = 0`,
and equals `q.1` otherwise. -/
theorem hypergraphBoxILP_maxAbsEntry (q : ℕ × List (ℕ × ℕ)) :
    (hypergraphBoxILP q).maxAbsEntry = if q.2.length = 0 then 0 else q.1 := by
  by_cases hk : q.2.length = 0
  · simp [hk]
  · simp only [hk, ↓reduceIte]
    refine le_antisymm ?_ ?_
    · rw [Optimization.BoxEqualityILP.maxAbsEntry_le_iff]
      intro i j
      exact typeCodeDigit_le q.1 _ i.1
    · have hk_pos : 0 < q.2.length := Nat.pos_of_ne_zero hk
      have hcode_lt : q.1 < (q.1 + 1) ^ q.2.length := by
        calc q.1 < q.1 + 1 := Nat.lt_succ_self q.1
          _ = (q.1 + 1) ^ 1 := (pow_one (q.1 + 1)).symm
          _ ≤ (q.1 + 1) ^ q.2.length := Nat.pow_le_pow_right (Nat.succ_pos q.1) hk_pos
      have hcode_sum : typeCodeDigitSum q.2.length q.1 q.1 = q.1 := by
        rcases Nat.exists_eq_succ_of_ne_zero hk with ⟨k', hk'⟩
        rw [typeCodeDigitSum_eq_sum_fin, hk', Fin.sum_univ_succ, Fin.val_zero,
          typeCodeDigit_zero_right, Nat.mod_eq_of_lt (Nat.lt_succ_self q.1)]
        have hzero : ∑ i : Fin k', typeCodeDigit q.1 q.1 i.succ.1 = 0 :=
          Finset.sum_eq_zero fun i _ ↦ by
            rw [Fin.val_succ, typeCodeDigit_def, Nat.div_eq_of_lt, Nat.zero_mod]
            calc q.1 < q.1 + 1 := Nat.lt_succ_self q.1
              _ = (q.1 + 1) ^ 1 := (pow_one (q.1 + 1)).symm
              _ ≤ (q.1 + 1) ^ (i.1 + 1) :=
                Nat.pow_le_pow_right (Nat.succ_pos q.1) (Nat.succ_pos i.1)
        rw [hzero, add_zero]
      have ht_mem : q.1 ∈ validTypeCodes q.2.length q.1 :=
        mem_validTypeCodes_iff.mpr ⟨hcode_lt, hcode_sum⟩
      let j₀ : Fin (validTypeCodes q.2.length q.1).length :=
        ⟨(validTypeCodes q.2.length q.1).idxOf q.1, List.idxOf_lt_length_iff.mpr ht_mem⟩
      let i₀ : Fin q.2.length := ⟨0, hk_pos⟩
      have hget : (validTypeCodes q.2.length q.1)[j₀] = q.1 := List.getElem_idxOf j₀.2
      have hle := Optimization.BoxEqualityILP.natAbs_le_maxAbsEntry (hypergraphBoxILP q) i₀ j₀
      simpa [hypergraphBoxILP, i₀, j₀, hget, typeCodeDigit_zero_right,
        Nat.mod_eq_of_lt (Nat.lt_succ_self q.1)] using hle

/-- Exact parameter `Optimization.boxEqualityILPParam (hypergraphBoxILP q)` in terms of
`(q.2.length, q.1)`. -/
theorem boxEqualityILPParam_hypergraphBoxILP (q : ℕ × List (ℕ × ℕ)) :
    Optimization.boxEqualityILPParam (hypergraphBoxILP q) =
      Nat.pair q.2.length
        (Nat.pair (validTypeCodes q.2.length q.1).length (if q.2.length = 0 then 0 else q.1)) := by
  rw [Optimization.boxEqualityILPParam_apply, hypergraphBoxILP_numEqs, hypergraphBoxILP_numVars,
    hypergraphBoxILP_maxAbsEntry]

/-- Explicit `List ℤ` serialization of `(hypergraphBoxILP q).toIntList`. -/
theorem hypergraphBoxILP_toIntList (q : ℕ × List (ℕ × ℕ)) :
    let t := q.1
    let classes := q.2
    let k := classes.length
    let codes := validTypeCodes k t
    let n := codes.length
    (hypergraphBoxILP q).toIntList =
      (k : ℤ) :: (n : ℤ) ::
        (((List.finRange k).flatMap fun i ↦
            ((classes[i]).2 : ℤ) * ((classes[i]).1 : ℤ) ::
              (List.finRange n).map fun j ↦ (typeCodeDigit t codes[j] i.1 : ℤ)) ++
          (List.finRange n).map (fun _ ↦ (0 : ℤ)) ++
          (List.finRange n).map fun j ↦ (hypergraphCodeCapacity t classes codes[j] : ℤ)) := by
  rw [Optimization.BoxEqualityILP.toIntList_def]
  rfl

/-- Equivalence between `t`-hypergraphicality of `prescribedDegree q.2` and feasibility of
`hypergraphBoxILP q`. -/
theorem isHypergraphical_iff_hypergraphBoxILP_isFeasible (q : ℕ × List (ℕ × ℕ)) :
    IsHypergraphical q.1 (prescribedDegree q.2) ↔ (hypergraphBoxILP q).IsFeasible :=
  (isHypergraphical_iff_hypergraphIP_isFeasible q).trans (by
    rw [← hypergraphBoxILP_toIntHalfspace q,
      Optimization.BoxEqualityILP.isFeasible_iff_toIntHalfspace])

/-- Membership in `compressedHypergraphicalityLanguage` is equivalent to feasibility of
`hypergraphBoxILP q`. -/
theorem mem_compressedHypergraphicalityLanguage_iff_hypergraphBoxILP_isFeasible
    (q : ℕ × List (ℕ × ℕ)) :
    q ∈ compressedHypergraphicalityLanguage ↔ (hypergraphBoxILP q).IsFeasible :=
  mem_compressedHypergraphicalityLanguage_iff.trans
    (isHypergraphical_iff_hypergraphBoxILP_isFeasible q)

end Papers.arxiv_2606_08523
