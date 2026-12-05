module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Lvov, Alexander Van Werde, "On the
   satisfaction frequency of spectral characterization conditions", arXiv:2603.26932v1,
   https://arxiv.org/abs/2603.26932. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Topology.Instances.Matrix
public import Papers.arxiv_2603_26932.ProfiniteCompletion

/-!
# Profinite Random Matrix Ensembles and Ideal Haar Measures

This module formalizes the symmetric, rectangular, and vector Haar random matrix ensembles of
Section 4.1, the unsymmetric random matrix setup of Appendix B, and the additive Haar probability
measures on ideals of compact Noetherian rings from Section 4.2 of Nikita Lvov and Alexander
Van Werde, *On the satisfaction frequency of spectral characterization conditions*
(`arXiv:2603.26932v1`), under standard Lean axioms.

## Main declarations

* `SymMatrix`, `UpperTriIdx`, `symUpperEquiv`, `symUpperAddEquiv`, `symUpperHomeomorph`,
  `symUpperMeasurableEquiv`, `rectEntryMeasurableEquiv`: symmetric `n × n` matrices over `A` and
  upper-triangular and rectangular coordinate equivalences.
* `symMatrixMeasure`, `rectMatrixMeasure`, `vecMeasure`, `symMatrixMeasure_upperTri_box`,
  `rectMatrixMeasure_box`: symmetric, rectangular, and vector i.i.d. Haar ensembles.
* `map_add_const_symMatrixMeasure`, `map_sub_const_symMatrixMeasure`,
  `map_charShift_symMatrixMeasure`, `map_charShift_symMatrixVecMeasure`,
  `map_add_const_rectMatrixMeasure`, `map_sub_const_rectMatrixMeasure`,
  `map_charShift_rectMatrixMeasure`, `map_charShift_rectMatrixVecMeasure`: additive shift
  invariance of symmetric and unsymmetric matrix-vector Haar ensembles.
* `matrixCokerRingEquiv`, `matrixCokerPiEquiv`, `matrixVecCokerPiEquiv`,
  `map_symMatrixPiMap_eq_infinitePi`, `map_rectMatrixPiMap_eq_infinitePi`,
  `map_vecPiMap_eq_infinitePi`: product-ring cokernel and measure decompositions.
* `ringHaar`, `exists_fin_generators_of_ideal`, `isCompact_ideal`, `isClosed_ideal`,
  `compactSpace_ideal`, `secondCountableTopology_ideal`, `idealHaar`, `idealHaarSub`,
  `map_pi_ringHaar_idealSum_eq_idealHaar`, `map_pi_ringHaar_idealSum_eq_idealHaarSub`: compactness
  of ideals and Haar probability measures on ideals of compact Noetherian rings.

## Source correspondence

* Section 4.1 (`sec: ModelDefinition`, `eq: DefSymHaar`, `eq:WeepyJar`, `eq:BoldAnt`):
  `SymMatrix`, `symMatrixMeasure`, `symMatrixMeasure_upperTri_box`,
  `map_sub_const_symMatrixMeasure`, `map_charShift_symMatrixMeasure`, `matrixCokerPiEquiv`,
  `map_symMatrixPiMap_eq_infinitePi`.
* Section 4.2 (compact Noetherian ring and ideal Haar probability measures): `ringHaar`,
  `isCompact_ideal`, `idealHaar`, `map_pi_ringHaar_idealSum_eq_idealHaar`.
* Appendix B (`sec: ConjWithoutSymmetry`): `rectMatrixMeasure`,
  `map_charShift_rectMatrixMeasure`, `map_charShift_rectMatrixVecMeasure`,
  `map_rectMatrixPiMap_eq_infinitePi`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2603_26932

open Matrix Polynomial MeasureTheory
open scoped ENNReal Topology

universe u v

/-! ### Section 4.1: Symmetric and rectangular Haar random matrix ensembles -/

/-- Index type `{ ij : Fin n × Fin n // ij.1 ≤ ij.2 }` of upper-triangular matrix entries. -/
abbrev UpperTriIdx (n : ℕ) : Type := { ij : Fin n × Fin n // ij.1 ≤ ij.2 }

/-- The space `{ M : Matrix (Fin n) (Fin n) A // M.IsSymm }` of symmetric `n × n` matrices. -/
@[expose] def SymMatrix (A : Type u) (n : ℕ) : Type u :=
  { M : Matrix (Fin n) (Fin n) A // M.IsSymm }

theorem SymMatrix_def (A : Type u) (n : ℕ) :
    SymMatrix A n = { M : Matrix (Fin n) (Fin n) A // M.IsSymm } := rfl

namespace SymMatrix

@[ext] theorem ext {A : Type u} {n : ℕ} {M N : SymMatrix A n} (h : M.1 = N.1) : M = N :=
  Subtype.ext h

/-- Map entries of a symmetric matrix along `f : A → B`. -/
@[expose] def map {A : Type u} {B : Type v} {n : ℕ} (f : A → B) (M : SymMatrix A n) :
    SymMatrix B n := ⟨M.1.map f, M.2.map f⟩

@[simp] theorem coe_map {A : Type u} {B : Type v} {n : ℕ} (f : A → B) (M : SymMatrix A n) :
    (M.map f).1 = M.1.map f := rfl

/-- Zero symmetric matrix. -/
instance instZero (A : Type u) [Zero A] (n : ℕ) : Zero (SymMatrix A n) :=
  ⟨⟨0, Matrix.isSymm_zero⟩⟩

/-- Entrywise addition of symmetric matrices. -/
instance instAdd (A : Type u) [Add A] (n : ℕ) : Add (SymMatrix A n) :=
  ⟨fun M N ↦ ⟨M.1 + N.1, M.2.add N.2⟩⟩

/-- Entrywise negation of symmetric matrices. -/
instance instNeg (A : Type u) [Neg A] (n : ℕ) : Neg (SymMatrix A n) :=
  ⟨fun M ↦ ⟨-M.1, M.2.neg⟩⟩

/-- Entrywise subtraction of symmetric matrices. -/
instance instSub (A : Type u) [Sub A] (n : ℕ) : Sub (SymMatrix A n) :=
  ⟨fun M N ↦ ⟨M.1 - N.1, M.2.sub N.2⟩⟩

/-- Scalar multiplication on symmetric matrices. -/
instance instSMul (R : Type*) (A : Type u) [SMul R A] (n : ℕ) : SMul R (SymMatrix A n) :=
  ⟨fun c M ↦ ⟨c • M.1, by rw [Matrix.IsSymm, transpose_smul, M.2.eq]⟩⟩

@[simp] theorem coe_zero (A : Type u) [Zero A] (n : ℕ) : ((0 : SymMatrix A n).1) = 0 := rfl
@[simp] theorem coe_add {A : Type u} [Add A] {n : ℕ} (M N : SymMatrix A n) :
    (M + N).1 = M.1 + N.1 := rfl
@[simp] theorem coe_neg {A : Type u} [Neg A] {n : ℕ} (M : SymMatrix A n) : (-M).1 = -M.1 := rfl
@[simp] theorem coe_sub {A : Type u} [Sub A] {n : ℕ} (M N : SymMatrix A n) :
    (M - N).1 = M.1 - N.1 := rfl
@[simp] theorem coe_smul {R : Type*} {A : Type u} [SMul R A] {n : ℕ} (c : R) (M : SymMatrix A n) :
    (c • M).1 = c • M.1 := rfl

/-- Additive commutative group structure on `SymMatrix A n`. -/
instance instAddCommGroup (A : Type u) [AddCommGroup A] (n : ℕ) : AddCommGroup (SymMatrix A n) :=
  Function.Injective.addCommGroup Subtype.val Subtype.val_injective
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- `R`-module structure on `SymMatrix A n`. -/
instance instModule (R : Type*) [Semiring R] (A : Type u) [AddCommGroup A] [Module R A] (n : ℕ) :
    Module R (SymMatrix A n) :=
  Function.Injective.module R ⟨⟨Subtype.val, rfl⟩, fun _ _ ↦ rfl⟩ Subtype.val_injective
    fun _ _ ↦ rfl

/-- Subspace topology on `SymMatrix A n`. -/
instance instTopologicalSpace (A : Type u) [TopologicalSpace A] (n : ℕ) :
    TopologicalSpace (SymMatrix A n) :=
  inferInstanceAs (TopologicalSpace { M : Matrix (Fin n) (Fin n) A // M.IsSymm })

/-- Hausdorff separation on `SymMatrix A n`. -/
instance instT2Space (A : Type u) [TopologicalSpace A] [T2Space A] (n : ℕ) :
    T2Space (SymMatrix A n) :=
  inferInstanceAs (T2Space { M : Matrix (Fin n) (Fin n) A // M.IsSymm })

/-- Topological additive group structure on `SymMatrix A n`. -/
instance instIsTopologicalAddGroup (A : Type u) [AddCommGroup A] [TopologicalSpace A]
    [IsTopologicalAddGroup A] (n : ℕ) : IsTopologicalAddGroup (SymMatrix A n) where
  continuous_add := (continuous_subtype_val.fst'.add continuous_subtype_val.snd').subtype_mk _
  continuous_neg := continuous_subtype_val.neg.subtype_mk _

/-- Subtype measurable space on `SymMatrix A n`. -/
instance instMeasurableSpace (A : Type u) [MeasurableSpace A] (n : ℕ) :
    MeasurableSpace (SymMatrix A n) :=
  inferInstanceAs (MeasurableSpace { M : Matrix (Fin n) (Fin n) A // M.IsSymm })

/-- Measurability of entrywise translations on `SymMatrix A n`. -/
instance instMeasurableAdd (A : Type u) [Add A] [MeasurableSpace A] [MeasurableAdd A] (n : ℕ) :
    MeasurableAdd (SymMatrix A n) where
  measurable_const_add S := Measurable.subtype_mk (Measurable.of_eval_matrix _ fun i j ↦
    (measurable_const_add (S.1 i j)).comp (Matrix.measurable_apply.comp measurable_subtype_coe))
  measurable_add_const S := Measurable.subtype_mk (Measurable.of_eval_matrix _ fun i j ↦
    (measurable_add_const (S.1 i j)).comp (Matrix.measurable_apply.comp measurable_subtype_coe))

end SymMatrix

/-- Scoped measurability of entrywise translations on `Matrix (Fin n) (Fin m) A`. -/
scoped instance instMeasurableAddMatrix {A : Type u} [Add A] [MeasurableSpace A] [MeasurableAdd A]
    {n m : ℕ} : MeasurableAdd (Matrix (Fin n) (Fin m) A) where
  measurable_const_add S := Measurable.of_eval_matrix _ fun i j ↦
    (measurable_const_add (S i j)).comp Matrix.measurable_apply
  measurable_add_const S := Measurable.of_eval_matrix _ fun i j ↦
    (measurable_add_const (S i j)).comp Matrix.measurable_apply

/-- Scoped compactness of `Matrix (Fin n) (Fin m) A` over a compact space `A`. -/
scoped instance instCompactSpaceMatrix {A : Type u} [TopologicalSpace A] [CompactSpace A]
    {n m : ℕ} : CompactSpace (Matrix (Fin n) (Fin m) A) :=
  inferInstanceAs (CompactSpace (Fin n → Fin m → A))

/-- Scoped second-countability of `Matrix (Fin n) (Fin m) A` over a second-countable space `A`. -/
scoped instance instSecondCountableTopologyMatrix {A : Type u} [TopologicalSpace A]
    [SecondCountableTopology A] {n m : ℕ} : SecondCountableTopology (Matrix (Fin n) (Fin m) A) :=
  inferInstanceAs (SecondCountableTopology (Fin n → Fin m → A))

/-- Scoped measurability of binary addition on `Matrix (Fin n) (Fin m) A`. -/
scoped instance instMeasurableAdd₂Matrix {A : Type u} [Add A] [MeasurableSpace A]
    [MeasurableAdd₂ A] {n m : ℕ} : MeasurableAdd₂ (Matrix (Fin n) (Fin m) A) where
  measurable_add := Measurable.of_eval_matrix _ fun _ _ ↦
    (Matrix.measurable_apply.comp measurable_fst).add (Matrix.measurable_apply.comp measurable_snd)

/-- Scoped open-set measurability on `Matrix (Fin n) (Fin m) A`. -/
scoped instance instOpensMeasurableSpaceMatrix {A : Type u} [TopologicalSpace A]
    [SecondCountableTopology A] [MeasurableSpace A] [OpensMeasurableSpace A] {n m : ℕ} :
    OpensMeasurableSpace (Matrix (Fin n) (Fin m) A) :=
  inferInstanceAs (OpensMeasurableSpace (Fin n → Fin m → A))

/-- Equivalence between `SymMatrix A n` and upper-triangular entry arrays `UpperTriIdx n → A`. -/
@[expose] def symUpperEquiv (A : Type u) (n : ℕ) : SymMatrix A n ≃ (UpperTriIdx n → A) where
  toFun M p := M.1 p.1.1 p.1.2
  invFun u :=
    ⟨Matrix.of fun i j ↦ if h : i ≤ j then u ⟨(i, j), h⟩ else u ⟨(j, i), le_of_not_ge h⟩, by
      rw [Matrix.IsSymm]; ext i j; simp only [transpose_apply, of_apply]
      by_cases hij : j ≤ i <;> by_cases hji : i ≤ j
      · obtain rfl : i = j := le_antisymm hji hij; simp
      · simp [hij, hji]
      · simp [hij, hji]
      · exact absurd (le_of_not_ge hij) hji⟩
  left_inv M := by
    ext i j; simp only [of_apply]; split_ifs with hij
    · rfl
    · exact M.2.apply i j
  right_inv u := by ext ⟨⟨i, j⟩, hij⟩; simp [hij]

@[simp] theorem symUpperEquiv_apply {A : Type u} {n : ℕ} (M : SymMatrix A n) (p : UpperTriIdx n) :
    symUpperEquiv A n M p = M.1 p.1.1 p.1.2 := rfl

@[simp] theorem symUpperEquiv_symm_apply_of_le {A : Type u} {n : ℕ} (u : UpperTriIdx n → A)
    {i j : Fin n} (hij : i ≤ j) :
    ((symUpperEquiv A n).symm u).1 i j = u ⟨(i, j), hij⟩ := by
  change (if h : i ≤ j then u ⟨(i, j), h⟩ else u ⟨(j, i), le_of_not_ge h⟩) = u ⟨(i, j), hij⟩
  simp [hij]

theorem symUpperEquiv_symm_apply {A : Type u} {n : ℕ} (u : UpperTriIdx n → A) (i j : Fin n) :
    ((symUpperEquiv A n).symm u).1 i j =
      if h : i ≤ j then u ⟨(i, j), h⟩ else u ⟨(j, i), le_of_not_ge h⟩ := rfl

/-- Additive isomorphism `SymMatrix A n ≃+ (UpperTriIdx n → A)`. -/
@[expose] def symUpperAddEquiv (A : Type u) [AddCommGroup A] (n : ℕ) :
    SymMatrix A n ≃+ (UpperTriIdx n → A) := { symUpperEquiv A n with map_add' := fun _ _ ↦ rfl }

/-- Homeomorphism `SymMatrix A n ≃ₜ (UpperTriIdx n → A)` via upper-triangular coordinates. -/
@[expose] def symUpperHomeomorph (A : Type u) [TopologicalSpace A] (n : ℕ) :
    SymMatrix A n ≃ₜ (UpperTriIdx n → A) where
  toEquiv := symUpperEquiv A n
  continuous_toFun := continuous_pi fun p ↦
    (continuous_apply_apply p.1.1 p.1.2).comp continuous_subtype_val
  continuous_invFun := Continuous.subtype_mk (continuous_matrix fun i j ↦ by
    dsimp only [symUpperEquiv, Equiv.coe_fn_symm_mk, of_apply]
    by_cases hij : i ≤ j <;> simp only [hij, ↓reduceDIte] <;> exact continuous_apply _) _

/-- Compactness of `SymMatrix A n` over a compact space `A`. -/
instance SymMatrix.instCompactSpace (A : Type u) [TopologicalSpace A] [CompactSpace A] (n : ℕ) :
    CompactSpace (SymMatrix A n) := (symUpperHomeomorph A n).symm.compactSpace

/-- Second-countability of `SymMatrix A n` over a second-countable space `A`. -/
instance SymMatrix.instSecondCountableTopology (A : Type u) [TopologicalSpace A]
    [SecondCountableTopology A] (n : ℕ) : SecondCountableTopology (SymMatrix A n) :=
  (symUpperHomeomorph A n).isEmbedding.secondCountableTopology

/-- Borel measurable space on `SymMatrix A n`. -/
instance SymMatrix.instBorelSpace (A : Type u) [TopologicalSpace A] [SecondCountableTopology A]
    [MeasurableSpace A] [BorelSpace A] (n : ℕ) : BorelSpace (SymMatrix A n) :=
  inferInstanceAs (BorelSpace { M : Matrix (Fin n) (Fin n) A // M.IsSymm })

/-- Binary addition measurability on `SymMatrix A n`. -/
instance SymMatrix.instMeasurableAdd₂ (A : Type u) [Add A] [MeasurableSpace A]
    [MeasurableAdd₂ A] (n : ℕ) : MeasurableAdd₂ (SymMatrix A n) where
  measurable_add := Measurable.subtype_mk (Measurable.of_eval_matrix _ fun _ _ ↦
    (Matrix.measurable_apply.comp (measurable_subtype_coe.comp measurable_fst)).add
      (Matrix.measurable_apply.comp (measurable_subtype_coe.comp measurable_snd)))

/-- Open sets in `SymMatrix A n` are measurable whenever open sets in `A` are measurable and `A` is
second-countable. -/
instance SymMatrix.instOpensMeasurableSpace (A : Type u) [TopologicalSpace A]
    [SecondCountableTopology A] [MeasurableSpace A] [OpensMeasurableSpace A] (n : ℕ) :
    OpensMeasurableSpace (SymMatrix A n) :=
  ⟨MeasurableSpace.generateFrom_le fun _ hs ↦ by
    obtain ⟨U, hU, rfl⟩ := isOpen_induced_iff.mp hs
    exact hU.measurableSet.preimage measurable_subtype_coe⟩

/-- Measurable equivalence `SymMatrix A n ≃ᵐ (UpperTriIdx n → A)`. -/
@[expose] def symUpperMeasurableEquiv (A : Type u) [MeasurableSpace A] (n : ℕ) :
    SymMatrix A n ≃ᵐ (UpperTriIdx n → A) where
  toEquiv := symUpperEquiv A n
  measurable_toFun := Measurable.of_eval fun _ ↦ Matrix.measurable_apply.comp measurable_subtype_coe
  measurable_invFun := Measurable.subtype_mk (Measurable.of_eval_matrix _ fun i j ↦ by
    dsimp only [symUpperEquiv, Equiv.coe_fn_symm_mk, of_apply]
    by_cases hij : i ≤ j <;> simp only [hij, ↓reduceDIte] <;> exact measurable_pi_apply _)

@[simp] theorem coe_symUpperMeasurableEquiv (A : Type u) [MeasurableSpace A] (n : ℕ) :
    (symUpperMeasurableEquiv A n : SymMatrix A n → UpperTriIdx n → A) = symUpperEquiv A n := rfl

@[simp] theorem coe_symUpperMeasurableEquiv_symm (A : Type u) [MeasurableSpace A] (n : ℕ) :
    ((symUpperMeasurableEquiv A n).symm : (UpperTriIdx n → A) → SymMatrix A n) =
      (symUpperEquiv A n).symm := rfl

/-- Measurable equivalence between `Fin n × Fin m → A` and `Matrix (Fin n) (Fin m) A`. -/
@[expose] def rectEntryMeasurableEquiv (A : Type u) [MeasurableSpace A] (n m : ℕ) :
    (Fin n × Fin m → A) ≃ᵐ Matrix (Fin n) (Fin m) A :=
  (MeasurableEquiv.curry (Fin n) (Fin m) A).trans (Matrix.ofMeasurableEquiv (Fin n) (Fin m) A)

@[simp] theorem rectEntryMeasurableEquiv_apply {A : Type u} [MeasurableSpace A] {n m : ℕ}
    (u : Fin n × Fin m → A) (i : Fin n) (j : Fin m) :
    rectEntryMeasurableEquiv A n m u i j = u (i, j) := rfl

@[simp] theorem rectEntryMeasurableEquiv_symm_apply {A : Type u} [MeasurableSpace A] {n m : ℕ}
    (M : Matrix (Fin n) (Fin m) A) (p : Fin n × Fin m) :
    (rectEntryMeasurableEquiv A n m).symm M p = M p.1 p.2 := rfl

/-- Symmetric random matrix measure on `SymMatrix A n` with i.i.d. `μ` upper-triangular entries. -/
@[expose] noncomputable def symMatrixMeasure {A : Type u} [MeasurableSpace A]
    (μ : Measure A) (n : ℕ) : Measure (SymMatrix A n) :=
  (Measure.pi fun _ : UpperTriIdx n ↦ μ).map (symUpperMeasurableEquiv A n).symm

theorem symMatrixMeasure_def {A : Type u} [MeasurableSpace A] (μ : Measure A) (n : ℕ) :
    symMatrixMeasure μ n =
      (Measure.pi fun _ : UpperTriIdx n ↦ μ).map (symUpperMeasurableEquiv A n).symm := rfl

/-- `symMatrixMeasure μ n` is a probability measure whenever `μ` is. -/
instance instIsProbabilityMeasureSymMatrixMeasure {A : Type u} [MeasurableSpace A]
    (μ : Measure A) [IsProbabilityMeasure μ] (n : ℕ) :
    IsProbabilityMeasure (symMatrixMeasure μ n) :=
  ⟨by rw [symMatrixMeasure_def, MeasurableEquiv.map_apply, Set.preimage_univ, measure_univ]⟩

/-- Rectangular random matrix measure on `Matrix (Fin n) (Fin m) A` with i.i.d. `μ` entries. -/
@[expose] noncomputable def rectMatrixMeasure {A : Type u} [MeasurableSpace A]
    (μ : Measure A) (n m : ℕ) : Measure (Matrix (Fin n) (Fin m) A) :=
  (Measure.pi fun _ : Fin n × Fin m ↦ μ).map (rectEntryMeasurableEquiv A n m)

theorem rectMatrixMeasure_def {A : Type u} [MeasurableSpace A] (μ : Measure A) (n m : ℕ) :
    rectMatrixMeasure μ n m =
      (Measure.pi fun _ : Fin n × Fin m ↦ μ).map (rectEntryMeasurableEquiv A n m) := rfl

/-- `rectMatrixMeasure μ n m` is a probability measure whenever `μ` is. -/
instance instIsProbabilityMeasureRectMatrixMeasure {A : Type u} [MeasurableSpace A]
    (μ : Measure A) [IsProbabilityMeasure μ] (n m : ℕ) :
    IsProbabilityMeasure (rectMatrixMeasure μ n m) :=
  ⟨by rw [rectMatrixMeasure_def, MeasurableEquiv.map_apply, Set.preimage_univ, measure_univ]⟩

/-- Random vector measure on `Fin n → A` with i.i.d. `μ` coordinates. -/
@[expose] noncomputable def vecMeasure {A : Type u} [MeasurableSpace A]
    (μ : Measure A) (n : ℕ) : Measure (Fin n → A) := Measure.pi fun _ : Fin n ↦ μ

theorem vecMeasure_def {A : Type u} [MeasurableSpace A] (μ : Measure A) (n : ℕ) :
    vecMeasure μ n = Measure.pi fun _ : Fin n ↦ μ := rfl

/-- `vecMeasure μ n` is a probability measure whenever `μ` is. -/
instance instIsProbabilityMeasureVecMeasure {A : Type u} [MeasurableSpace A]
    (μ : Measure A) [IsProbabilityMeasure μ] (n : ℕ) : IsProbabilityMeasure (vecMeasure μ n) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : Fin n ↦ μ))

/-- Upper-triangular box identity (`eq: DefSymHaar`) for `symMatrixMeasure`. -/
theorem symMatrixMeasure_upperTri_box {A : Type u} [MeasurableSpace A]
    (μ : Measure A) [SigmaFinite μ] (n : ℕ) (E : UpperTriIdx n → Set A) :
    symMatrixMeasure μ n { M : SymMatrix A n | ∀ p : UpperTriIdx n, M.1 p.1.1 p.1.2 ∈ E p } =
      ∏ p : UpperTriIdx n, μ (E p) := by
  rw [symMatrixMeasure_def, MeasurableEquiv.map_apply]
  have hpre : (symUpperMeasurableEquiv A n).symm ⁻¹'
      { M : SymMatrix A n | ∀ p : UpperTriIdx n, M.1 p.1.1 p.1.2 ∈ E p } = Set.pi Set.univ E := by
    ext u; simp only [Set.mem_preimage, coe_symUpperMeasurableEquiv_symm, Set.mem_ofPred_eq,
      Set.mem_pi, Set.mem_univ, forall_true_left]
    exact forall_congr' fun ⟨⟨a, b⟩, hab⟩ ↦ by simp [symUpperEquiv_symm_apply_of_le u hab]
  rw [hpre, Measure.pi_pi]

/-- Rectangular entry-box identity for `rectMatrixMeasure`. -/
theorem rectMatrixMeasure_box {A : Type u} [MeasurableSpace A]
    (μ : Measure A) [SigmaFinite μ] (n m : ℕ) (E : Fin n → Fin m → Set A) :
    rectMatrixMeasure μ n m { M : Matrix (Fin n) (Fin m) A | ∀ i j, M i j ∈ E i j } =
      ∏ i : Fin n, ∏ j : Fin m, μ (E i j) := by
  rw [rectMatrixMeasure_def, MeasurableEquiv.map_apply]
  have hpre : (rectEntryMeasurableEquiv A n m) ⁻¹'
      { M : Matrix (Fin n) (Fin m) A | ∀ i j, M i j ∈ E i j } =
      Set.pi Set.univ (fun p : Fin n × Fin m ↦ E p.1 p.2) := by
    ext u; simp [Set.mem_pi, Prod.forall]
  rw [hpre, Measure.pi_pi, Fintype.prod_prod_type]

/-! #### Shift invariance and product-ring decomposition -/

private lemma isAddLeftInvariant_pi {ι : Type*} [Fintype ι] {A : Type u} [AddCommGroup A]
    [MeasurableSpace A] [MeasurableAdd A] (μ : Measure A) [SigmaFinite μ] [μ.IsAddLeftInvariant] :
    (Measure.pi fun _ : ι ↦ μ).IsAddLeftInvariant := by
  rw [← forall_measure_preimage_add_iff]; intro u₀ S hS
  have hmeas_add : Measurable (u₀ + · : (ι → A) → (ι → A)) :=
    Measurable.of_eval fun i ↦ (measurable_const_add (u₀ i)).comp (measurable_pi_apply i)
  have heq : (Measure.pi fun _ : ι ↦ μ).map (u₀ + ·) = Measure.pi fun _ : ι ↦ μ := by
    symm; refine Measure.pi_eq fun E hE ↦ ?_
    rw [Measure.map_apply hmeas_add (.univ_pi hE)]
    have hpre : (u₀ + ·) ⁻¹' Set.pi Set.univ E =
        Set.pi Set.univ (fun i ↦ (u₀ i + ·) ⁻¹' E i) := by ext u; simp [Set.mem_pi]
    rw [hpre, Measure.pi_pi]
    exact Finset.prod_congr rfl fun i _ ↦ measure_preimage_add μ (u₀ i) (E i)
  rw [← Measure.map_apply hmeas_add hS, heq]

/-- Left additive translation invariance of `vecMeasure μ n`. -/
instance instIsAddLeftInvariantVecMeasure {A : Type u} [AddCommGroup A] [MeasurableSpace A]
    [MeasurableAdd A] (μ : Measure A) [SigmaFinite μ] [μ.IsAddLeftInvariant] (n : ℕ) :
    (vecMeasure μ n).IsAddLeftInvariant := isAddLeftInvariant_pi μ

/-- Left additive translation invariance of `symMatrixMeasure μ n`. -/
instance instIsAddLeftInvariantSymMatrixMeasure {A : Type u} [AddCommGroup A] [MeasurableSpace A]
    [MeasurableAdd A] (μ : Measure A) [SigmaFinite μ] [μ.IsAddLeftInvariant] (n : ℕ) :
    (symMatrixMeasure μ n).IsAddLeftInvariant := by
  let instPi : (Measure.pi fun _ : UpperTriIdx n ↦ μ).IsAddLeftInvariant := isAddLeftInvariant_pi μ
  rw [← forall_measure_preimage_add_iff]; intro S₀ T _
  rw [symMatrixMeasure_def, MeasurableEquiv.map_apply, MeasurableEquiv.map_apply]
  have hpre : (symUpperMeasurableEquiv A n).symm ⁻¹' ((S₀ + ·) ⁻¹' T) =
      (symUpperEquiv A n S₀ + ·) ⁻¹' ((symUpperMeasurableEquiv A n).symm ⁻¹' T) := by
    ext u; simp only [Set.mem_preimage, coe_symUpperMeasurableEquiv_symm]
    have hadd : S₀ + (symUpperEquiv A n).symm u =
        (symUpperEquiv A n).symm (symUpperEquiv A n S₀ + u) := by
      apply (symUpperEquiv A n).injective; rw [Equiv.apply_symm_apply]
      ext ⟨⟨a, b⟩, hab⟩; simp [symUpperEquiv_symm_apply_of_le u hab]
    rw [hadd]
  rw [hpre, measure_preimage_add]

/-- Left additive translation invariance of `rectMatrixMeasure μ n m`. -/
instance instIsAddLeftInvariantRectMatrixMeasure {A : Type u} [AddCommGroup A] [MeasurableSpace A]
    [MeasurableAdd A] (μ : Measure A) [SigmaFinite μ] [μ.IsAddLeftInvariant] (n m : ℕ) :
    (rectMatrixMeasure μ n m).IsAddLeftInvariant := by
  let instPi : (Measure.pi fun _ : Fin n × Fin m ↦ μ).IsAddLeftInvariant := isAddLeftInvariant_pi μ
  rw [← forall_measure_preimage_add_iff]; intro M₀ T _
  rw [rectMatrixMeasure_def, MeasurableEquiv.map_apply, MeasurableEquiv.map_apply]
  have hpre : (rectEntryMeasurableEquiv A n m) ⁻¹' ((M₀ + ·) ⁻¹' T) =
      ((rectEntryMeasurableEquiv A n m).symm M₀ + ·) ⁻¹'
        ((rectEntryMeasurableEquiv A n m) ⁻¹' T) := by
    ext u; simp only [Set.mem_preimage]
    have hadd : M₀ + rectEntryMeasurableEquiv A n m u =
        rectEntryMeasurableEquiv A n m ((rectEntryMeasurableEquiv A n m).symm M₀ + u) := by
      ext i j; simp
    rw [hadd]
  rw [hpre, measure_preimage_add]

/-- Identification of `symMatrixMeasure` of the Haar probability measure on `A` with the Haar
probability measure on `SymMatrix A n`. -/
theorem symMatrixMeasure_addHaar_eq_addHaar (A : Type u) [AddCommGroup A] [TopologicalSpace A]
    [IsTopologicalAddGroup A] [CompactSpace A] [SecondCountableTopology A]
    [MeasurableSpace A] [BorelSpace A] (n : ℕ) :
    symMatrixMeasure (Measure.addHaarMeasure (⊤ : TopologicalSpace.PositiveCompacts A)) n =
      Measure.addHaarMeasure (⊤ : TopologicalSpace.PositiveCompacts (SymMatrix A n)) := by
  let instProb : IsProbabilityMeasure
      (Measure.addHaarMeasure (⊤ : TopologicalSpace.PositiveCompacts A)) :=
    ⟨Measure.addHaarMeasure_self (K₀ := ⊤)⟩
  exact eq_addHaarMeasure_top_of_isAddLeftInvariant _

/-- Identification of `rectMatrixMeasure` of the Haar probability measure on `A` with the Haar
probability measure on `Matrix (Fin n) (Fin m) A`. -/
theorem rectMatrixMeasure_addHaar_eq_addHaar (A : Type u) [AddCommGroup A] [TopologicalSpace A]
    [IsTopologicalAddGroup A] [CompactSpace A] [SecondCountableTopology A]
    [MeasurableSpace A] [BorelSpace A] (n m : ℕ) :
    rectMatrixMeasure (Measure.addHaarMeasure (⊤ : TopologicalSpace.PositiveCompacts A)) n m =
      Measure.addHaarMeasure
        (⊤ : TopologicalSpace.PositiveCompacts (Matrix (Fin n) (Fin m) A)) := by
  let instProb : IsProbabilityMeasure
      (Measure.addHaarMeasure (⊤ : TopologicalSpace.PositiveCompacts A)) :=
    ⟨Measure.addHaarMeasure_self (K₀ := ⊤)⟩
  exact eq_addHaarMeasure_top_of_isAddLeftInvariant _

/-- Identification of `vecMeasure` of the Haar probability measure on `A` with the Haar
probability measure on `Fin n → A`. -/
theorem vecMeasure_addHaar_eq_addHaar (A : Type u) [AddCommGroup A] [TopologicalSpace A]
    [IsTopologicalAddGroup A] [CompactSpace A] [SecondCountableTopology A]
    [MeasurableSpace A] [BorelSpace A] (n : ℕ) :
    vecMeasure (Measure.addHaarMeasure (⊤ : TopologicalSpace.PositiveCompacts A)) n =
      Measure.addHaarMeasure (⊤ : TopologicalSpace.PositiveCompacts (Fin n → A)) := by
  let instProb : IsProbabilityMeasure
      (Measure.addHaarMeasure (⊤ : TopologicalSpace.PositiveCompacts A)) :=
    ⟨Measure.addHaarMeasure_self (K₀ := ⊤)⟩
  exact eq_addHaarMeasure_top_of_isAddLeftInvariant _

/-- Shift invariance of `symMatrixMeasure μ n` under adding `S : SymMatrix A n`. -/
theorem map_add_const_symMatrixMeasure {A : Type u} [AddCommGroup A] [MeasurableSpace A]
    [MeasurableAdd A] (μ : Measure A) [SigmaFinite μ] [μ.IsAddLeftInvariant]
    {n : ℕ} (S : SymMatrix A n) :
    (symMatrixMeasure μ n).map (· + S) = symMatrixMeasure μ n := by
  have hadd : (· + S : SymMatrix A n → SymMatrix A n) = (S + ·) := funext fun M ↦ add_comm M S
  rw [hadd]; ext T hT; rw [Measure.map_apply (measurable_const_add S) hT, measure_preimage_add]

/-- Shift invariance of `symMatrixMeasure μ n` under subtracting `S : SymMatrix A n`. -/
theorem map_sub_const_symMatrixMeasure {A : Type u} [AddCommGroup A] [MeasurableSpace A]
    [MeasurableAdd A] (μ : Measure A) [SigmaFinite μ] [μ.IsAddLeftInvariant]
    {n : ℕ} (S : SymMatrix A n) :
    (symMatrixMeasure μ n).map (· - S) = symMatrixMeasure μ n := by
  have hsub : (· - S : SymMatrix A n → SymMatrix A n) = (-S + ·) :=
    funext fun M ↦ sub_eq_neg_add M S
  rw [hsub]; ext T hT; rw [Measure.map_apply (measurable_const_add (-S)) hT, measure_preimage_add]

/-- Joint shift invariance of `(symMatrixMeasure μ n).prod (vecMeasure μ n)`. -/
theorem map_sub_const_symMatrixVecMeasure {A : Type u} [AddCommGroup A] [MeasurableSpace A]
    [MeasurableAdd A] (μ : Measure A) [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant]
    {n : ℕ} (S : SymMatrix A n) :
    ((symMatrixMeasure μ n).prod (vecMeasure μ n)).map
      (fun p : SymMatrix A n × (Fin n → A) ↦ (p.1 - S, p.2)) =
      (symMatrixMeasure μ n).prod (vecMeasure μ n) := by
  have hsub : (· - S : SymMatrix A n → SymMatrix A n) = (-S + ·) :=
    funext fun M ↦ sub_eq_neg_add M S
  have hmeas1 : Measurable (· - S : SymMatrix A n → SymMatrix A n) :=
    hsub ▸ measurable_const_add (-S)
  exact (MeasurePreserving.prod ⟨hmeas1, map_sub_const_symMatrixMeasure μ S⟩
    (MeasurePreserving.id (vecMeasure μ n))).map_eq

/-- Shift invariance of `rectMatrixMeasure μ n m` under adding `S`. -/
theorem map_add_const_rectMatrixMeasure {A : Type u} [AddCommGroup A] [MeasurableSpace A]
    [MeasurableAdd A] (μ : Measure A) [SigmaFinite μ] [μ.IsAddLeftInvariant]
    {n m : ℕ} (S : Matrix (Fin n) (Fin m) A) :
    (rectMatrixMeasure μ n m).map (· + S) = rectMatrixMeasure μ n m := by
  have hadd : (· + S : Matrix (Fin n) (Fin m) A → Matrix (Fin n) (Fin m) A) = (S + ·) :=
    funext fun M ↦ add_comm M S
  rw [hadd]; ext T hT; rw [Measure.map_apply (measurable_const_add S) hT, measure_preimage_add]

/-- Shift invariance of `rectMatrixMeasure μ n m` under subtracting `S`. -/
theorem map_sub_const_rectMatrixMeasure {A : Type u} [AddCommGroup A] [MeasurableSpace A]
    [MeasurableAdd A] (μ : Measure A) [SigmaFinite μ] [μ.IsAddLeftInvariant]
    {n m : ℕ} (S : Matrix (Fin n) (Fin m) A) :
    (rectMatrixMeasure μ n m).map (· - S) = rectMatrixMeasure μ n m := by
  have hsub : (· - S : Matrix (Fin n) (Fin m) A → Matrix (Fin n) (Fin m) A) = (-S + ·) :=
    funext fun M ↦ sub_eq_neg_add M S
  rw [hsub]; ext T hT; rw [Measure.map_apply (measurable_const_add (-S)) hT, measure_preimage_add]

/-- Joint shift invariance of `(rectMatrixMeasure μ n m).prod (vecMeasure μ n)`. -/
theorem map_sub_const_rectMatrixVecMeasure {A : Type u} [AddCommGroup A] [MeasurableSpace A]
    [MeasurableAdd A] (μ : Measure A) [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant]
    {n m : ℕ} (S : Matrix (Fin n) (Fin m) A) :
    ((rectMatrixMeasure μ n m).prod (vecMeasure μ n)).map
      (fun p : Matrix (Fin n) (Fin m) A × (Fin n → A) ↦ (p.1 - S, p.2)) =
      (rectMatrixMeasure μ n m).prod (vecMeasure μ n) := by
  have hsub : (· - S : Matrix (Fin n) (Fin m) A → Matrix (Fin n) (Fin m) A) = (-S + ·) :=
    funext fun M ↦ sub_eq_neg_add M S
  have hmeas1 : Measurable (· - S : Matrix (Fin n) (Fin m) A → Matrix (Fin n) (Fin m) A) :=
    hsub ▸ measurable_const_add (-S)
  exact (MeasurePreserving.prod ⟨hmeas1, map_sub_const_rectMatrixMeasure μ S⟩
    (MeasurePreserving.id (vecMeasure μ n))).map_eq

/-- Shift invariance of `vecMeasure μ n` under adding `v : Fin n → A`. -/
theorem map_add_const_vecMeasure {A : Type u} [AddCommGroup A] [MeasurableSpace A]
    [MeasurableAdd A] (μ : Measure A) [SigmaFinite μ] [μ.IsAddLeftInvariant]
    {n : ℕ} (v : Fin n → A) :
    (vecMeasure μ n).map (· + v) = vecMeasure μ n := by
  have hadd : (· + v : (Fin n → A) → (Fin n → A)) = (v + ·) := funext fun w ↦ add_comm w v
  have hmeas : Measurable (v + · : (Fin n → A) → (Fin n → A)) :=
    Measurable.of_eval fun i ↦ (measurable_const_add (v i)).comp (measurable_pi_apply i)
  rw [hadd]; ext T hT; rw [Measure.map_apply hmeas hT, measure_preimage_add]

/-- Shift invariance of `vecMeasure μ n` under subtracting `v : Fin n → A`. -/
theorem map_sub_const_vecMeasure {A : Type u} [AddCommGroup A] [MeasurableSpace A]
    [MeasurableAdd A] (μ : Measure A) [SigmaFinite μ] [μ.IsAddLeftInvariant]
    {n : ℕ} (v : Fin n → A) :
    (vecMeasure μ n).map (· - v) = vecMeasure μ n := by
  have hsub : (· - v : (Fin n → A) → (Fin n → A)) = (-v + ·) := funext fun w ↦ sub_eq_neg_add w v
  have hmeas : Measurable (-v + · : (Fin n → A) → (Fin n → A)) :=
    Measurable.of_eval fun i ↦ (measurable_const_add ((-v) i)).comp (measurable_pi_apply i)
  rw [hsub]; ext T hT; rw [Measure.map_apply hmeas hT, measure_preimage_add]

/-- Symmetric scalar-identity shift `x • 1` in `SymMatrix (ProfiniteRingCompletion R[X]) n`. -/
@[expose] noncomputable def profiniteCharShift (R : Type u) [CommRing R] (n : ℕ) :
    SymMatrix (ProfiniteRingCompletion R[X]) n :=
  ⟨algebraMap R[X] (ProfiniteRingCompletion R[X]) Polynomial.X •
      (1 : Matrix (Fin n) (Fin n) (ProfiniteRingCompletion R[X])),
    by rw [Matrix.IsSymm, transpose_smul, transpose_one]⟩

theorem profiniteCharShift_def (R : Type u) [CommRing R] (n : ℕ) :
    (profiniteCharShift R n).1 =
      algebraMap R[X] (ProfiniteRingCompletion R[X]) Polynomial.X •
        (1 : Matrix (Fin n) (Fin n) (ProfiniteRingCompletion R[X])) := rfl

/-- Distributional equality (`eq:WeepyJar`) of `M - x • I` and `M` under `profiniteHaar R[X]`. -/
theorem map_charShift_symMatrixMeasure (R : Type u) [CommRing R] (n : ℕ) :
    (symMatrixMeasure (profiniteHaar R[X]) n).map (· - profiniteCharShift R n) =
      symMatrixMeasure (profiniteHaar R[X]) n :=
  map_sub_const_symMatrixMeasure (profiniteHaar R[X]) (profiniteCharShift R n)

/-- Cokernel-event form of shift invariance (`eq:WeepyJar`) for `M - x • I` under
`profiniteHaar R[X]`. -/
theorem symMatrixMeasure_coker_charShift_eq (R : Type u) [CommRing R] (n : ℕ)
    (P : ∀ (N : Type u) [AddCommGroup N] [Module (ProfiniteRingCompletion R[X]) N], Prop)
    (hmeas : MeasurableSet
      { M : SymMatrix (ProfiniteRingCompletion R[X]) n | P (matrixCoker M.1) }) :
    symMatrixMeasure (profiniteHaar R[X]) n
        { M | P (matrixCoker (M.1 - (profiniteCharShift R n).1)) } =
      symMatrixMeasure (profiniteHaar R[X]) n { M | P (matrixCoker M.1) } := by
  have hsub : (· - profiniteCharShift R n :
      SymMatrix (ProfiniteRingCompletion R[X]) n → SymMatrix (ProfiniteRingCompletion R[X]) n) =
      (-profiniteCharShift R n + ·) := funext fun M ↦ sub_eq_neg_add M _
  have hmeas_shift : Measurable (· - profiniteCharShift R n) := hsub ▸ measurable_const_add _
  have hpre : (· - profiniteCharShift R n) ⁻¹'
      { M : SymMatrix (ProfiniteRingCompletion R[X]) n | P (matrixCoker M.1) } =
      { M | P (matrixCoker (M.1 - (profiniteCharShift R n).1)) } := rfl
  rw [← hpre, ← Measure.map_apply hmeas_shift hmeas, map_charShift_symMatrixMeasure]

/-- Joint distributional equality of `(M - x • I, ζ)` and `(M, ζ)` under `profiniteHaar R[X]`. -/
theorem map_charShift_symMatrixVecMeasure (R : Type u) [CommRing R] (n : ℕ) :
    ((symMatrixMeasure (profiniteHaar R[X]) n).prod (vecMeasure (profiniteHaar R[X]) n)).map
      (fun p : SymMatrix (ProfiniteRingCompletion R[X]) n ×
        (Fin n → ProfiniteRingCompletion R[X]) ↦ (p.1 - profiniteCharShift R n, p.2)) =
      (symMatrixMeasure (profiniteHaar R[X]) n).prod (vecMeasure (profiniteHaar R[X]) n) :=
  map_sub_const_symMatrixVecMeasure (profiniteHaar R[X]) (profiniteCharShift R n)

/-- Unsymmetric distributional equality of `M - x • I` and `M` under
`rectMatrixMeasure (profiniteHaar R[X]) n n`. -/
theorem map_charShift_rectMatrixMeasure (R : Type u) [CommRing R] (n : ℕ) :
    (rectMatrixMeasure (profiniteHaar R[X]) n n).map (· - (profiniteCharShift R n).1) =
      rectMatrixMeasure (profiniteHaar R[X]) n n :=
  map_sub_const_rectMatrixMeasure (profiniteHaar R[X]) (profiniteCharShift R n).1

/-- Unsymmetric joint distributional equality of `(M - x • I, ζ)` and `(M, ζ)` under
`profiniteHaar R[X]` (Appendix B, `sec: ConjWithoutSymmetry`). -/
theorem map_charShift_rectMatrixVecMeasure (R : Type u) [CommRing R] (n : ℕ) :
    ((rectMatrixMeasure (profiniteHaar R[X]) n n).prod (vecMeasure (profiniteHaar R[X]) n)).map
      (fun p : Matrix (Fin n) (Fin n) (ProfiniteRingCompletion R[X]) ×
        (Fin n → ProfiniteRingCompletion R[X]) ↦ (p.1 - (profiniteCharShift R n).1, p.2)) =
      (rectMatrixMeasure (profiniteHaar R[X]) n n).prod (vecMeasure (profiniteHaar R[X]) n) :=
  map_sub_const_rectMatrixVecMeasure (profiniteHaar R[X]) (profiniteCharShift R n).1

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm in
/-- Semilinear isomorphism of matrix cokernels induced by a ring isomorphism `f : A ≃+* B`. -/
noncomputable def matrixCokerRingEquiv {A : Type u} {B : Type v} [CommRing A]
    [CommRing B] (f : A ≃+* B) {n m : ℕ} (M : Matrix (Fin n) (Fin m) A) :
    matrixCoker M ≃ₛₗ[(f : A →+* B)] matrixCoker (M.map f) := by
  let φ : (Fin n → A) →ₛₗ[(f : A →+* B)] matrixCoker (M.map f) :=
    { toFun := fun w ↦ matrixCokerMk (M.map f) (fun r ↦ f (w r))
      map_add' := fun w₁ w₂ ↦ by
        have h : (fun r ↦ f ((w₁ + w₂) r)) = (fun r ↦ f (w₁ r)) + (fun r ↦ f (w₂ r)) := by
          ext r; simp
        rw [h, map_add]
      map_smul' := fun c w ↦ by
        have h : (fun r ↦ f ((c • w) r)) = f c • (fun r ↦ f (w r)) := by ext r; simp
        rw [h, map_smul]; rfl }
  have hker : LinearMap.range (Matrix.mulVecLin M) ≤ LinearMap.ker φ := by
    rintro _ ⟨v, rfl⟩; rw [LinearMap.mem_ker]
    change matrixCokerMk (M.map f) (fun r ↦ f ((M *ᵥ v) r)) = 0
    have hmv : (fun r ↦ f ((M *ᵥ v) r)) = (M.map f) *ᵥ (fun c ↦ f (v c)) := by
      ext r; simp [mulVec, dotProduct]
    rw [hmv, matrixCokerMk_mulVec]
  refine LinearEquiv.ofBijective (Submodule.liftQ _ φ hker) ⟨fun x y hxy ↦ ?_, fun q ↦ ?_⟩
  · obtain ⟨w₁, rfl⟩ := matrixCokerMk_surjective M x
    obtain ⟨w₂, rfl⟩ := matrixCokerMk_surjective M y
    rw [← sub_eq_zero, ← map_sub] at hxy ⊢
    change matrixCokerMk (M.map f) (fun r ↦ f ((w₁ - w₂) r)) = 0 at hxy
    rw [matrixCokerMk_eq_zero_iff] at hxy ⊢
    obtain ⟨u, hu⟩ := hxy
    refine ⟨fun c ↦ f.symm (u c), ?_⟩
    ext r; apply f.injective; simpa [mulVec, dotProduct] using congr_fun hu r
  · obtain ⟨u, rfl⟩ := matrixCokerMk_surjective (M.map f) q
    refine ⟨matrixCokerMk M (fun r ↦ f.symm (u r)), ?_⟩
    change φ (fun r ↦ f.symm (u r)) = matrixCokerMk (M.map f) u; simp [φ]

/-- Forward `(∀ i, R i)`-linear projection into coordinatewise cokernels. -/
@[expose] def matrixCokerPiProj {ι : Type*} {R : ι → Type*} [∀ i, CommRing (R i)]
    {n m : ℕ} (M : Matrix (Fin n) (Fin m) (∀ i, R i)) :
    (Fin n → ∀ i, R i) →ₗ[∀ i, R i] ∀ i : ι, matrixCoker (Matrix.of fun r c ↦ M r c i) where
  toFun w i := matrixCokerMk (Matrix.of fun r c ↦ M r c i) (fun r ↦ w r i)
  map_add' w₁ w₂ := funext fun i ↦
    (matrixCokerMk (Matrix.of fun r c ↦ M r c i)).map_add (fun r ↦ w₁ r i) (fun r ↦ w₂ r i)
  map_smul' c w := funext fun i ↦
    (matrixCokerMk (Matrix.of fun r c ↦ M r c i)).map_smul (c i) (fun r ↦ w r i)

/-- Product-ring decomposition (`eq:BoldAnt`) of matrix cokernels `matrixCoker M` over `∀ i, R i`.
-/
@[expose] noncomputable def matrixCokerPiEquiv {ι : Type*} {R : ι → Type*} [∀ i, CommRing (R i)]
    {n m : ℕ} (M : Matrix (Fin n) (Fin m) (∀ i, R i)) :
    matrixCoker M ≃ₗ[∀ i, R i] ∀ i : ι, matrixCoker (Matrix.of fun r c ↦ M r c i) :=
  LinearEquiv.ofBijective
    (Submodule.liftQ (LinearMap.range (Matrix.mulVecLin M)) (matrixCokerPiProj M) (by
      rintro _ ⟨v, rfl⟩; rw [LinearMap.mem_ker]; ext i
      change matrixCokerMk (Matrix.of fun r c ↦ M r c i) (fun r ↦ (M *ᵥ v) r i) = 0
      have hmv : (fun r ↦ (M *ᵥ v) r i) = (Matrix.of fun r c ↦ M r c i) *ᵥ (fun c ↦ v c i) := by
        ext r; simp [mulVec, dotProduct]
      rw [hmv, matrixCokerMk_mulVec]))
    ⟨fun x y hxy ↦ by
      obtain ⟨w₁, rfl⟩ := matrixCokerMk_surjective M x
      obtain ⟨w₂, rfl⟩ := matrixCokerMk_surjective M y
      rw [← sub_eq_zero, ← map_sub] at hxy ⊢
      change matrixCokerPiProj M (w₁ - w₂) = 0 at hxy
      have hi : ∀ i : ι, ∃ v : Fin m → R i,
          (Matrix.of fun r c ↦ M r c i) *ᵥ v = fun r ↦ (w₁ - w₂) r i := fun i ↦
        (matrixCokerMk_eq_zero_iff _ _).mp (congr_fun hxy i)
      rw [matrixCokerMk_eq_zero_iff]
      refine ⟨fun c i ↦ Classical.choose (hi i) c, ?_⟩
      ext r i; simpa [mulVec, dotProduct] using congr_fun (Classical.choose_spec (hi i)) r,
    fun q ↦ by
      have hi : ∀ i : ι, ∃ u : Fin n → R i,
          matrixCokerMk (Matrix.of fun r c ↦ M r c i) u = q i :=
        fun i ↦ matrixCokerMk_surjective _ (q i)
      exact ⟨matrixCokerMk M (fun r i ↦ Classical.choose (hi i) r),
        funext fun i ↦ Classical.choose_spec (hi i)⟩⟩

@[simp] theorem matrixCokerPiEquiv_mk {ι : Type*} {R : ι → Type*} [∀ i, CommRing (R i)]
    {n m : ℕ} (M : Matrix (Fin n) (Fin m) (∀ i, R i)) (w : Fin n → ∀ i, R i) (i : ι) :
    matrixCokerPiEquiv M (matrixCokerMk M w) i =
      matrixCokerMk (Matrix.of fun r c ↦ M r c i) (fun r ↦ w r i) := rfl

/-- Product-ring decomposition of vector-augmented matrix cokernels `matrixVecCoker M z`. -/
noncomputable def matrixVecCokerPiEquiv {ι : Type*} {R : ι → Type*}
    [∀ i, CommRing (R i)] {n m : ℕ} (M : Matrix (Fin n) (Fin m) (∀ i, R i))
    (z : Fin n → ∀ i, R i) :
    matrixVecCoker M z ≃ₗ[∀ i, R i]
      ∀ i : ι, matrixVecCoker (Matrix.of fun r c ↦ M r c i) (fun r ↦ z r i) :=
  let ei (i : ι) : matrixCoker (Matrix.of fun r c ↦ concatCols M (vecToCol z) r c i) ≃ₗ[R i]
      matrixVecCoker (Matrix.of fun r c ↦ M r c i) (fun r ↦ z r i) :=
    Submodule.quotEquivOfEq _ _ (congr_arg (fun A ↦ LinearMap.range (Matrix.mulVecLin A)) (by
      ext r c; simp only [concatCols_apply, of_apply]
      rcases finSumFinEquiv.symm c with c₁ | c₂ <;> simp))
  (matrixCokerPiEquiv (concatCols M (vecToCol z))).trans
    { toFun := fun q i ↦ ei i (q i), invFun := fun q i ↦ (ei i).symm (q i)
      map_add' := fun q₁ q₂ ↦ funext fun i ↦ (ei i).map_add (q₁ i) (q₂ i)
      map_smul' := fun c q ↦ funext fun i ↦ (ei i).map_smul (c i) (q i)
      left_inv := fun q ↦ funext fun i ↦ (ei i).symm_apply_apply (q i)
      right_inv := fun q ↦ funext fun i ↦ (ei i).apply_symm_apply (q i) }

/-- Entrywise decomposition `SymMatrix G n → ∀ i, SymMatrix (R i) n` along `f`. -/
@[expose] def symMatrixPiMap {ι : Type*} {G : Type*} {R : ι → Type*} {n : ℕ}
    (f : G → ∀ i : ι, R i) (M : SymMatrix G n) : ∀ i : ι, SymMatrix (R i) n :=
  fun i ↦ M.map (fun g ↦ f g i)

@[simp] theorem symMatrixPiMap_apply {ι : Type*} {G : Type*} {R : ι → Type*} {n : ℕ}
    (f : G → ∀ i : ι, R i) (M : SymMatrix G n) (i : ι) (r c : Fin n) :
    (symMatrixPiMap f M i).1 r c = f (M.1 r c) i := rfl

private lemma map_pi_infinitePi_comm {J ι : Type*} [Fintype J] {G : Type*} [MeasurableSpace G]
    {R : ι → Type*} [∀ i, MeasurableSpace (R i)]
    (μG : Measure G) [IsProbabilityMeasure μG]
    (μ : ∀ i : ι, Measure (R i)) [∀ i, IsProbabilityMeasure (μ i)]
    {f : G → ∀ i : ι, R i} (hf : Measurable f) (hmap : μG.map f = Measure.infinitePi μ) :
    (Measure.pi fun _ : J ↦ μG).map (fun (u : J → G) (i : ι) (j : J) ↦ f (u j) i) =
      Measure.infinitePi (fun i : ι ↦ Measure.pi fun _ : J ↦ μ i) := by
  have hmeas_g : Measurable (fun (u : J → G) (j : J) ↦ f (u j)) :=
    Measurable.of_eval fun j ↦ hf.comp (measurable_pi_apply j)
  have h1 : (Measure.pi fun _ : J ↦ μG).map (fun (u : J → G) (j : J) ↦ f (u j)) =
      Measure.pi fun _ : J ↦ Measure.infinitePi μ := by
    have hsf : ∀ _ : J, SigmaFinite (μG.map f) := fun _ ↦ by rw [hmap]; infer_instance
    rw [Measure.pi_map_pi (fun _ ↦ hf.aemeasurable)]; simp only [hmap]
  let sigmaSwap : (Sigma fun _ : J ↦ ι) ≃ (Sigma fun _ : ι ↦ J) :=
    ⟨fun p ↦ ⟨p.2, p.1⟩, fun q ↦ ⟨q.2, q.1⟩, fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
  let e1 := (MeasurableEquiv.piCurry (fun (_ : J) (i : ι) ↦ R i)).symm
  let e2 := MeasurableEquiv.piCongrLeft (fun p : Sigma fun _ : ι ↦ J ↦ R p.1) sigmaSwap
  let e3 := MeasurableEquiv.piCurry (fun (i : ι) (_ : J) ↦ R i)
  have hcomp : (fun (u : J → G) (i : ι) (j : J) ↦ f (u j) i) =
      e3 ∘ e2 ∘ e1 ∘ (fun (u : J → G) (j : J) ↦ f (u j)) := rfl
  rw [hcomp, ← Measure.map_map e3.measurable (e2.measurable.comp (e1.measurable.comp hmeas_g)),
    ← Measure.map_map e2.measurable (e1.measurable.comp hmeas_g),
    ← Measure.map_map e1.measurable hmeas_g, h1, ← Measure.infinitePi_eq_pi,
    Measure.infinitePi_map_piCurry_symm]
  have hcongr : (Measure.infinitePi fun p : Sigma fun _ : J ↦ ι ↦ μ p.2).map e2 =
      Measure.infinitePi (fun p : Sigma fun _ : ι ↦ J ↦ μ p.1) :=
    Measure.infinitePi_map_piCongrLeft (X := fun p : Sigma fun _ : ι ↦ J ↦ R p.1)
      (fun p : Sigma fun _ : ι ↦ J ↦ μ p.1) sigmaSwap
  rw [hcongr]; dsimp only [e3]
  rw [Measure.infinitePi_map_piCurry (fun (i : ι) (_ : J) ↦ μ i)]
  have heq : (fun i : ι ↦ Measure.infinitePi fun _ : J ↦ μ i) =
      (fun i : ι ↦ Measure.pi fun _ : J ↦ μ i) :=
    funext fun i ↦ Measure.infinitePi_eq_pi (fun _ : J ↦ μ i)
  rw [heq]

/-- Entrywise `infinitePi` decomposition (`eq:BoldAnt`) of `symMatrixMeasure`. -/
theorem map_symMatrixPiMap_eq_infinitePi {ι : Type*} {G : Type*} [MeasurableSpace G]
    {R : ι → Type*} [∀ i, MeasurableSpace (R i)]
    (μG : Measure G) [IsProbabilityMeasure μG]
    (μ : ∀ i : ι, Measure (R i)) [∀ i, IsProbabilityMeasure (μ i)]
    {f : G → ∀ i : ι, R i} (hf : Measurable f) (hmap : μG.map f = Measure.infinitePi μ) (n : ℕ) :
    (symMatrixMeasure μG n).map (symMatrixPiMap f) =
      Measure.infinitePi (fun i : ι ↦ symMatrixMeasure (μ i) n) := by
  have hmeas_pi : Measurable (symMatrixPiMap f : SymMatrix G n → ∀ i : ι, SymMatrix (R i) n) :=
    Measurable.of_eval fun i ↦ Measurable.subtype_mk (Measurable.of_eval_matrix _ fun _ _ ↦
      ((measurable_pi_apply i).comp hf).comp (Matrix.measurable_apply.comp measurable_subtype_coe))
  have hmeas_post : Measurable (fun (w : ∀ i : ι, UpperTriIdx n → R i) (i : ι) ↦
      (symUpperMeasurableEquiv (R i) n).symm (w i)) :=
    Measurable.of_eval fun i ↦
      (symUpperMeasurableEquiv (R i) n).symm.measurable.comp (measurable_pi_apply i)
  have hmeas_pre : Measurable (fun (u : UpperTriIdx n → G) (i : ι) (p : UpperTriIdx n) ↦
      f (u p) i) :=
    Measurable.of_eval fun i ↦ Measurable.of_eval fun p ↦
      ((measurable_pi_apply i).comp hf).comp (measurable_pi_apply p)
  rw [symMatrixMeasure_def, Measure.map_map hmeas_pi (symUpperMeasurableEquiv G n).symm.measurable]
  have hcomm : (symMatrixPiMap f ∘ (symUpperMeasurableEquiv G n).symm) =
      (fun (w : ∀ i : ι, UpperTriIdx n → R i) (i : ι) ↦
        (symUpperMeasurableEquiv (R i) n).symm (w i)) ∘
      (fun (u : UpperTriIdx n → G) (i : ι) (p : UpperTriIdx n) ↦ f (u p) i) := by
    ext u i r c; simp only [Function.comp_apply, symMatrixPiMap_apply,
      coe_symUpperMeasurableEquiv_symm, symUpperEquiv_symm_apply]; split_ifs <;> rfl
  rw [hcomm, ← Measure.map_map hmeas_post hmeas_pre, map_pi_infinitePi_comm μG μ hf hmap,
    Measure.infinitePi_map_pi _ fun i ↦ (symUpperMeasurableEquiv (R i) n).symm.measurable]; rfl

/-- Entrywise `infinitePi` decomposition of `rectMatrixMeasure`. -/
theorem map_rectMatrixPiMap_eq_infinitePi {ι : Type*} {G : Type*} [MeasurableSpace G]
    {R : ι → Type*} [∀ i, MeasurableSpace (R i)]
    (μG : Measure G) [IsProbabilityMeasure μG]
    (μ : ∀ i : ι, Measure (R i)) [∀ i, IsProbabilityMeasure (μ i)]
    {f : G → ∀ i : ι, R i} (hf : Measurable f) (hmap : μG.map f = Measure.infinitePi μ)
    (n m : ℕ) :
    (rectMatrixMeasure μG n m).map (fun M i ↦ M.map (fun g ↦ f g i)) =
      Measure.infinitePi (fun i : ι ↦ rectMatrixMeasure (μ i) n m) := by
  have hmeas_pi : Measurable (fun (M : Matrix (Fin n) (Fin m) G) (i : ι) ↦
      M.map (fun g ↦ f g i)) :=
    Measurable.of_eval fun i ↦ Measurable.of_eval_matrix _ fun _ _ ↦
      ((measurable_pi_apply i).comp hf).comp Matrix.measurable_apply
  have hmeas_post : Measurable (fun (w : ∀ i : ι, Fin n × Fin m → R i) (i : ι) ↦
      rectEntryMeasurableEquiv (R i) n m (w i)) :=
    Measurable.of_eval fun i ↦
      (rectEntryMeasurableEquiv (R i) n m).measurable.comp (measurable_pi_apply i)
  have hmeas_pre : Measurable (fun (u : Fin n × Fin m → G) (i : ι) (p : Fin n × Fin m) ↦
      f (u p) i) :=
    Measurable.of_eval fun i ↦ Measurable.of_eval fun p ↦
      ((measurable_pi_apply i).comp hf).comp (measurable_pi_apply p)
  rw [rectMatrixMeasure_def, Measure.map_map hmeas_pi (rectEntryMeasurableEquiv G n m).measurable]
  have hcomm : ((fun (M : Matrix (Fin n) (Fin m) G) (i : ι) ↦ M.map (fun g ↦ f g i)) ∘
      rectEntryMeasurableEquiv G n m) =
      (fun (w : ∀ i : ι, Fin n × Fin m → R i) (i : ι) ↦
        rectEntryMeasurableEquiv (R i) n m (w i)) ∘
      (fun (u : Fin n × Fin m → G) (i : ι) (p : Fin n × Fin m) ↦ f (u p) i) := rfl
  rw [hcomm, ← Measure.map_map hmeas_post hmeas_pre, map_pi_infinitePi_comm μG μ hf hmap,
    Measure.infinitePi_map_pi _ fun i ↦ (rectEntryMeasurableEquiv (R i) n m).measurable]; rfl

/-- Entrywise `infinitePi` decomposition of `vecMeasure`. -/
theorem map_vecPiMap_eq_infinitePi {ι : Type*} {G : Type*} [MeasurableSpace G]
    {R : ι → Type*} [∀ i, MeasurableSpace (R i)]
    (μG : Measure G) [IsProbabilityMeasure μG]
    (μ : ∀ i : ι, Measure (R i)) [∀ i, IsProbabilityMeasure (μ i)]
    {f : G → ∀ i : ι, R i} (hf : Measurable f) (hmap : μG.map f = Measure.infinitePi μ) (n : ℕ) :
    (vecMeasure μG n).map (fun (z : Fin n → G) (i : ι) (r : Fin n) ↦ f (z r) i) =
      Measure.infinitePi (fun i : ι ↦ vecMeasure (μ i) n) :=
  map_pi_infinitePi_comm μG μ hf hmap

/-! ### Section 4.2 (Part 1): Haar measure on ideals of a compact Noetherian ring -/

/-- The unique additive Haar probability measure on a compact Borel topological commutative ring
`𝒪`. -/
@[expose] noncomputable def ringHaar (𝒪 : Type u) [CommRing 𝒪] [TopologicalSpace 𝒪]
    [IsTopologicalRing 𝒪] [CompactSpace 𝒪] [MeasurableSpace 𝒪] [BorelSpace 𝒪] : Measure 𝒪 :=
  Measure.addHaarMeasure (⊤ : TopologicalSpace.PositiveCompacts 𝒪)

theorem ringHaar_def (𝒪 : Type u) [CommRing 𝒪] [TopologicalSpace 𝒪]
    [IsTopologicalRing 𝒪] [CompactSpace 𝒪] [MeasurableSpace 𝒪] [BorelSpace 𝒪] :
    ringHaar 𝒪 = Measure.addHaarMeasure (⊤ : TopologicalSpace.PositiveCompacts 𝒪) := rfl

/-- `ringHaar 𝒪` is an additive Haar measure. -/
instance instIsAddHaarMeasureRingHaar (𝒪 : Type u) [CommRing 𝒪] [TopologicalSpace 𝒪]
    [IsTopologicalRing 𝒪] [CompactSpace 𝒪] [MeasurableSpace 𝒪] [BorelSpace 𝒪] :
    (ringHaar 𝒪).IsAddHaarMeasure := Measure.isAddHaarMeasure_addHaarMeasure ⊤

/-- `ringHaar 𝒪` is left translation invariant. -/
instance instIsAddLeftInvariantRingHaar (𝒪 : Type u) [CommRing 𝒪] [TopologicalSpace 𝒪]
    [IsTopologicalRing 𝒪] [CompactSpace 𝒪] [MeasurableSpace 𝒪] [BorelSpace 𝒪] :
    (ringHaar 𝒪).IsAddLeftInvariant := inferInstance

/-- `ringHaar 𝒪` is a probability measure. -/
instance instIsProbabilityMeasureRingHaar (𝒪 : Type u) [CommRing 𝒪] [TopologicalSpace 𝒪]
    [IsTopologicalRing 𝒪] [CompactSpace 𝒪] [MeasurableSpace 𝒪] [BorelSpace 𝒪] :
    IsProbabilityMeasure (ringHaar 𝒪) := ⟨Measure.addHaarMeasure_self (K₀ := ⊤)⟩

/-- Uniqueness of `ringHaar 𝒪` by additive translation invariance. -/
theorem eq_ringHaar_of_isAddLeftInvariant {𝒪 : Type u} [CommRing 𝒪] [TopologicalSpace 𝒪]
    [IsTopologicalRing 𝒪] [CompactSpace 𝒪] [MeasurableSpace 𝒪] [BorelSpace 𝒪]
    (μ : Measure 𝒪) [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant] :
    μ = ringHaar 𝒪 := eq_addHaarMeasure_top_of_isAddLeftInvariant μ

/-- Every ideal `𝔞` of a Noetherian commutative ring `𝒪` is generated by a finite tuple. -/
theorem exists_fin_generators_of_ideal {𝒪 : Type u} [CommRing 𝒪] [IsNoetherianRing 𝒪]
    (𝔞 : Ideal 𝒪) : ∃ (r : ℕ) (a : Fin r → 𝒪), Ideal.span (Set.range a) = 𝔞 := by
  obtain ⟨s, hs⟩ := (IsNoetherian.noetherian 𝔞 : 𝔞.FG)
  refine ⟨s.card, fun j ↦ (s.equivFin.symm j).1, ?_⟩
  have hrange : Set.range (fun j : Fin s.card ↦ (s.equivFin.symm j).1) = (s : Set 𝒪) := by
    ext x; simp only [Set.mem_range, Finset.mem_coe]
    exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ (s.equivFin.symm j).2, fun hx ↦ ⟨s.equivFin ⟨x, hx⟩, by simp⟩⟩
  rw [hrange]; exact hs

/-- If `Ideal.span (Set.range a) = 𝔞`, `(𝔞 : Set 𝒪)` is the range of `u ↦ ∑ j, a j * u j`. -/
theorem range_idealLinearComb_eq {𝒪 : Type u} [CommRing 𝒪] {r : ℕ} {a : Fin r → 𝒪}
    {𝔞 : Ideal 𝒪} (ha : Ideal.span (Set.range a) = 𝔞) :
    Set.range (fun u : Fin r → 𝒪 ↦ ∑ j : Fin r, a j * u j) = (𝔞 : Set 𝒪) := by
  let J : Ideal 𝒪 :=
    { carrier := Set.range (fun u : Fin r → 𝒪 ↦ ∑ j : Fin r, a j * u j)
      add_mem' := by
        rintro _ _ ⟨u, rfl⟩ ⟨v, rfl⟩
        exact ⟨u + v, by simp [mul_add, Finset.sum_add_distrib]⟩
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := by
        rintro c _ ⟨u, rfl⟩; refine ⟨c • u, ?_⟩
        simp only [smul_eq_mul, Finset.mul_sum, Pi.smul_apply]
        exact Finset.sum_congr rfl fun j _ ↦ by ring }
  apply Set.Subset.antisymm
  · rintro _ ⟨u, rfl⟩
    exact 𝔞.sum_mem fun j _ ↦
      mul_comm (a j) (u j) ▸ 𝔞.mul_mem_left (u j) (ha ▸ Ideal.subset_span ⟨j, rfl⟩)
  · have hle : 𝔞 ≤ J := by
      rw [← ha, Ideal.span_le]; rintro _ ⟨i, rfl⟩
      classical exact ⟨Pi.single i 1, by simp [Pi.single_apply]⟩
    exact hle

/-- Every ideal `𝔞` of a compact topological Noetherian commutative ring `𝒪` is compact. -/
theorem isCompact_ideal {𝒪 : Type u} [CommRing 𝒪] [IsNoetherianRing 𝒪] [TopologicalSpace 𝒪]
    [IsTopologicalRing 𝒪] [CompactSpace 𝒪] (𝔞 : Ideal 𝒪) : IsCompact (𝔞 : Set 𝒪) := by
  obtain ⟨r, a, ha⟩ := exists_fin_generators_of_ideal 𝔞
  rw [← range_idealLinearComb_eq ha]
  exact isCompact_range (continuous_finsetSum _ fun j _ ↦ continuous_const.mul (continuous_apply j))

/-- Every ideal `𝔞` of a compact Hausdorff topological Noetherian ring `𝒪` is closed. -/
theorem isClosed_ideal {𝒪 : Type u} [CommRing 𝒪] [IsNoetherianRing 𝒪] [TopologicalSpace 𝒪]
    [IsTopologicalRing 𝒪] [CompactSpace 𝒪] [T2Space 𝒪] (𝔞 : Ideal 𝒪) : IsClosed (𝔞 : Set 𝒪) :=
  (isCompact_ideal 𝔞).isClosed

/-- Compactness of the subtype `↥𝔞` of any ideal `𝔞` in a compact Noetherian ring `𝒪`. -/
theorem compactSpace_ideal {𝒪 : Type u} [CommRing 𝒪] [IsNoetherianRing 𝒪] [TopologicalSpace 𝒪]
    [IsTopologicalRing 𝒪] [CompactSpace 𝒪] (𝔞 : Ideal 𝒪) : CompactSpace ↥𝔞 :=
  isCompact_iff_compactSpace.mp (isCompact_ideal 𝔞)

/-- Second-countability of the subtype `↥𝔞` of any ideal `𝔞` in a second-countable ring `𝒪`. -/
theorem secondCountableTopology_ideal {𝒪 : Type u} [CommRing 𝒪] [TopologicalSpace 𝒪]
    [SecondCountableTopology 𝒪] (𝔞 : Ideal 𝒪) : SecondCountableTopology ↥𝔞 :=
  Topology.IsInducing.secondCountableTopology (f := (Subtype.val : ↥𝔞 → 𝒪)) ⟨rfl⟩

/-- Scoped second-countability instance on `↥𝔞` for ideals `𝔞` of a second-countable ring `𝒪`. -/
scoped instance instSecondCountableTopologyIdeal {𝒪 : Type u} [CommRing 𝒪] [TopologicalSpace 𝒪]
    [SecondCountableTopology 𝒪] (𝔞 : Ideal 𝒪) : SecondCountableTopology ↥𝔞 :=
  secondCountableTopology_ideal 𝔞

/-- Scoped compactness instance on `↥𝔞` for ideals `𝔞` of a compact Noetherian ring `𝒪`. -/
scoped instance instCompactSpaceIdeal {𝒪 : Type u} [CommRing 𝒪] [IsNoetherianRing 𝒪]
    [TopologicalSpace 𝒪] [IsTopologicalRing 𝒪] [CompactSpace 𝒪] (𝔞 : Ideal 𝒪) :
    CompactSpace ↥𝔞 := compactSpace_ideal 𝔞

/-- The unique additive Haar probability measure on an ideal `↥𝔞` of `𝒪`. -/
@[expose] noncomputable def idealHaar {𝒪 : Type u} [CommRing 𝒪] [IsNoetherianRing 𝒪]
    [TopologicalSpace 𝒪] [IsTopologicalRing 𝒪] [CompactSpace 𝒪] [MeasurableSpace 𝒪] [BorelSpace 𝒪]
    (𝔞 : Ideal 𝒪) : Measure ↥𝔞 :=
  Measure.addHaarMeasure (⊤ : TopologicalSpace.PositiveCompacts ↥𝔞)

theorem idealHaar_def {𝒪 : Type u} [CommRing 𝒪] [IsNoetherianRing 𝒪]
    [TopologicalSpace 𝒪] [IsTopologicalRing 𝒪] [CompactSpace 𝒪] [MeasurableSpace 𝒪] [BorelSpace 𝒪]
    (𝔞 : Ideal 𝒪) :
    idealHaar 𝔞 = Measure.addHaarMeasure (⊤ : TopologicalSpace.PositiveCompacts ↥𝔞) := rfl

/-- `idealHaar 𝔞` is an additive Haar measure on `↥𝔞`. -/
instance instIsAddHaarMeasureIdealHaar {𝒪 : Type u} [CommRing 𝒪] [IsNoetherianRing 𝒪]
    [TopologicalSpace 𝒪] [IsTopologicalRing 𝒪] [CompactSpace 𝒪] [MeasurableSpace 𝒪] [BorelSpace 𝒪]
    (𝔞 : Ideal 𝒪) : (idealHaar 𝔞).IsAddHaarMeasure := Measure.isAddHaarMeasure_addHaarMeasure ⊤

/-- `idealHaar 𝔞` is left translation invariant on `↥𝔞`. -/
instance instIsAddLeftInvariantIdealHaar {𝒪 : Type u} [CommRing 𝒪] [IsNoetherianRing 𝒪]
    [TopologicalSpace 𝒪] [IsTopologicalRing 𝒪] [CompactSpace 𝒪] [MeasurableSpace 𝒪] [BorelSpace 𝒪]
    (𝔞 : Ideal 𝒪) : (idealHaar 𝔞).IsAddLeftInvariant := inferInstance

/-- `idealHaar 𝔞` is a probability measure on `↥𝔞`. -/
instance instIsProbabilityMeasureIdealHaar {𝒪 : Type u} [CommRing 𝒪] [IsNoetherianRing 𝒪]
    [TopologicalSpace 𝒪] [IsTopologicalRing 𝒪] [CompactSpace 𝒪] [MeasurableSpace 𝒪] [BorelSpace 𝒪]
    (𝔞 : Ideal 𝒪) : IsProbabilityMeasure (idealHaar 𝔞) := ⟨Measure.addHaarMeasure_self (K₀ := ⊤)⟩

/-- Pushforward of `idealHaar 𝔞` into the ambient ring `𝒪`. -/
@[expose] noncomputable def idealHaarSub {𝒪 : Type u} [CommRing 𝒪] [IsNoetherianRing 𝒪]
    [TopologicalSpace 𝒪] [IsTopologicalRing 𝒪] [CompactSpace 𝒪] [MeasurableSpace 𝒪] [BorelSpace 𝒪]
    (𝔞 : Ideal 𝒪) : Measure 𝒪 := (idealHaar 𝔞).map Subtype.val

theorem idealHaarSub_def {𝒪 : Type u} [CommRing 𝒪] [IsNoetherianRing 𝒪]
    [TopologicalSpace 𝒪] [IsTopologicalRing 𝒪] [CompactSpace 𝒪] [MeasurableSpace 𝒪] [BorelSpace 𝒪]
    (𝔞 : Ideal 𝒪) : idealHaarSub 𝔞 = (idealHaar 𝔞).map Subtype.val := rfl

/-- `idealHaarSub 𝔞` is a probability measure on `𝒪`. -/
instance instIsProbabilityMeasureIdealHaarSub {𝒪 : Type u} [CommRing 𝒪] [IsNoetherianRing 𝒪]
    [TopologicalSpace 𝒪] [IsTopologicalRing 𝒪] [CompactSpace 𝒪] [MeasurableSpace 𝒪] [BorelSpace 𝒪]
    (𝔞 : Ideal 𝒪) : IsProbabilityMeasure (idealHaarSub 𝔞) :=
  ⟨by rw [idealHaarSub_def, Measure.map_apply measurable_subtype_coe .univ, Set.preimage_univ,
        measure_univ]⟩

/-- Uniqueness of `idealHaar 𝔞` by `↥𝔞`-translation invariance. -/
theorem eq_idealHaar_of_isAddLeftInvariant {𝒪 : Type u} [CommRing 𝒪] [IsNoetherianRing 𝒪]
    [TopologicalSpace 𝒪] [IsTopologicalRing 𝒪] [CompactSpace 𝒪] [MeasurableSpace 𝒪] [BorelSpace 𝒪]
    (𝔞 : Ideal 𝒪) (μ : Measure ↥𝔞) [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant] :
    μ = idealHaar 𝔞 := eq_addHaarMeasure_top_of_isAddLeftInvariant μ

/-- Generator law for `idealHaar 𝔞`: `∑ j, a j * H j` with i.i.d. `H_j ∼ ringHaar 𝒪` has law
`idealHaar 𝔞`. -/
theorem map_pi_ringHaar_idealSum_eq_idealHaar {𝒪 : Type u} [CommRing 𝒪] [IsNoetherianRing 𝒪]
    [TopologicalSpace 𝒪] [IsTopologicalRing 𝒪] [CompactSpace 𝒪] [SecondCountableTopology 𝒪]
    [MeasurableSpace 𝒪] [BorelSpace 𝒪] {r : ℕ} {a : Fin r → 𝒪} {𝔞 : Ideal 𝒪}
    (ha : Ideal.span (Set.range a) = 𝔞) :
    (Measure.pi fun _ : Fin r ↦ ringHaar 𝒪).map
        (fun H : Fin r → 𝒪 ↦ (⟨∑ j : Fin r, a j * H j, by
          rw [← SetLike.mem_coe, ← range_idealLinearComb_eq ha]; exact ⟨H, rfl⟩⟩ : ↥𝔞)) =
      idealHaar 𝔞 := by
  let ψ : (Fin r → 𝒪) →+ ↥𝔞 :=
    { toFun := fun H ↦ ⟨∑ j : Fin r, a j * H j, by
        rw [← SetLike.mem_coe, ← range_idealLinearComb_eq ha]; exact ⟨H, rfl⟩⟩
      map_zero' := Subtype.ext (by simp)
      map_add' := fun _ _ ↦ Subtype.ext (by simp [mul_add, Finset.sum_add_distrib]) }
  have hcont : Continuous ψ :=
    (continuous_finsetSum _ fun j _ ↦ continuous_const.mul (continuous_apply j)).subtype_mk _
  have hsurj : Function.Surjective ψ := fun ⟨x, hx⟩ ↦ by
    rw [← SetLike.mem_coe, ← range_idealLinearComb_eq ha] at hx
    obtain ⟨H, rfl⟩ := hx; exact ⟨H, rfl⟩
  let instPi : (Measure.pi fun _ : Fin r ↦ ringHaar 𝒪).IsAddLeftInvariant :=
    isAddLeftInvariant_pi (ringHaar 𝒪)
  have hpi_haar : Measure.pi (fun _ : Fin r ↦ ringHaar 𝒪) =
      Measure.addHaarMeasure (⊤ : TopologicalSpace.PositiveCompacts (Fin r → 𝒪)) :=
    eq_addHaarMeasure_top_of_isAddLeftInvariant _
  let instProb : IsProbabilityMeasure
      (Measure.addHaarMeasure (⊤ : TopologicalSpace.PositiveCompacts (Fin r → 𝒪))) :=
    ⟨Measure.addHaarMeasure_self (K₀ := ⊤)⟩
  rw [hpi_haar]
  exact (ψ.measurePreserving (ν := idealHaar 𝔞) hcont hsurj
    (by rw [measure_univ, measure_univ])).map_eq

/-- Ambient-ring form of `map_pi_ringHaar_idealSum_eq_idealHaar` for `idealHaarSub 𝔞`. -/
theorem map_pi_ringHaar_idealSum_eq_idealHaarSub {𝒪 : Type u} [CommRing 𝒪] [IsNoetherianRing 𝒪]
    [TopologicalSpace 𝒪] [IsTopologicalRing 𝒪] [CompactSpace 𝒪] [SecondCountableTopology 𝒪]
    [MeasurableSpace 𝒪] [BorelSpace 𝒪] {r : ℕ} {a : Fin r → 𝒪} {𝔞 : Ideal 𝒪}
    (ha : Ideal.span (Set.range a) = 𝔞) :
    (Measure.pi fun _ : Fin r ↦ ringHaar 𝒪).map (fun H : Fin r → 𝒪 ↦ ∑ j : Fin r, a j * H j) =
      idealHaarSub 𝔞 := by
  let f₁ : (Fin r → 𝒪) → ↥𝔞 := fun H ↦ ⟨∑ j : Fin r, a j * H j, by
    rw [← SetLike.mem_coe, ← range_idealLinearComb_eq ha]; exact ⟨H, rfl⟩⟩
  have hmeas₁ : Measurable f₁ :=
    ((continuous_finsetSum _ fun j _ ↦
      continuous_const.mul (continuous_apply j)).subtype_mk _).measurable
  rw [idealHaarSub_def, ← map_pi_ringHaar_idealSum_eq_idealHaar ha,
    Measure.map_map measurable_subtype_coe hmeas₁]; rfl

end Papers.arxiv_2603_26932

end
