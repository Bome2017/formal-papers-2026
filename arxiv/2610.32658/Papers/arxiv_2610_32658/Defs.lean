module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Tesio, "How much do increasing
   events occur disjointly?", arXiv:2610.32658, https://arxiv.org/abs/2610.32658. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.KearnsSaul
public import PaperLib.Probability.Percolation.DisjointOccurrence
public import PaperLib.Probability.Percolation.PivotalRusso

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Core Definitions for Quantitative Lower Bounds on the BK Gap

This module defines the objects from Section 1 (`abkt.tex`, `arXiv:2610.32658`), building on
`PaperLib.Probability.Percolation.{BernoulliProduct,PivotalRusso,DisjointOccurrence}` and
`PaperLib.Probability.Concentration.KearnsSaul`:

1. **BK gap and disjoint testimony**: `bkGap`, `disjointTestimony`, `defectEvent`, and
   `productGap`, with open-witness characterization, monotonicity/symmetry laws, and the identity
   $D(A, B) = (\mu_p \otimes \mu_p)(\mathcal{E}(A, B))$.
2. **Pivotality, influences, and symmetric disjoint pivots**: `coordInf`, `totalInfProduct`,
   `symmDisjointPivot`, `symmDisjointPivotProb`, `rhoCoord`, and `rhoL2Norm`.
3. **Orthonormal systems, Talagrand's $\varphi$, hypercontractivity constant, and thresholds**:
   `rademacherBias`, `diagChar`, `talagrandPhi`, `talagrandPersp`, `kkHyperconst` ($B(p) \ge 1$),
   and `thresholdEvent` ($H_{n, k}$).

## Main declarations

- `Papers.«arxiv-2610.32658».bkGap`, `Papers.«arxiv-2610.32658».disjointTestimony`,
  `Papers.«arxiv-2610.32658».defectEvent`, `Papers.«arxiv-2610.32658».productGap`.
- `Papers.«arxiv-2610.32658».symmDisjointPivot`,
  `Papers.«arxiv-2610.32658».symmDisjointPivotProb`, `Papers.«arxiv-2610.32658».coordInf`,
  `Papers.«arxiv-2610.32658».totalInfProduct`, `Papers.«arxiv-2610.32658».rhoCoord`,
  `Papers.«arxiv-2610.32658».rhoL2Norm`.
- `Papers.«arxiv-2610.32658».rademacherBias`, `Papers.«arxiv-2610.32658».diagChar`,
  `Papers.«arxiv-2610.32658».talagrandPhi`, `Papers.«arxiv-2610.32658».talagrandPersp`,
  `Papers.«arxiv-2610.32658».kkHyperconst`, `Papers.«arxiv-2610.32658».thresholdEvent`.

## Source correspondence

- `abkt.tex` (`arXiv:2610.32658`), Section 1 and Section 3:
  - Definition (Witness) (`abkt.tex:79-84`): `ProbabilityTheory.IsCylinderWitness`,
    `ProbabilityTheory.disjointOccur`, `bkGap`.
  - Definition (Pivotality and influence) (`abkt.tex:108-122`): `ProbabilityTheory.sensitiveSet`,
    `coordInf`, `totalInfProduct`.
  - Definition (Disjoint testimony) (`abkt.tex:155-170`): `disjointTestimony`, `defectEvent`,
    `productGap`.
  - Definition (Symmetric disjoint pivot) (`abkt.tex:290-308`): `symmDisjointPivot`,
    `symmDisjointPivotProb`, `rhoCoord`, `rhoL2Norm`.
  - Analytic auxiliary definitions (`abkt.tex:128-131, 217-223, 376-387, 1351-1357, 1651-1657`):
    `talagrandPhi`, `talagrandPersp`, `kkHyperconst`, `rademacherBias`, `diagChar`,
    `thresholdEvent`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2610_32658

open MeasureTheory ProbabilityTheory
open scoped unitInterval

/-! ### Finite measurability helpers on Boolean cubes -/

section FiniteMeasurability

private lemma measurableSet_boolFun {ι : Type*} [Finite ι] (A : Set (ι → Bool)) :
    MeasurableSet A := by
  rw [measurableSpace_pi_bool_eq_top]
  trivial

private lemma measurableSet_prod_boolFun {ι : Type*} [Finite ι]
    (E : Set ((ι → Bool) × (ι → Bool))) : MeasurableSet E :=
  Set.Countable.measurableSet (Set.to_countable E)

end FiniteMeasurability

/-! ### BK gap, disjoint testimony, and product-space gap -/

section DisjointTestimonyAndGaps

/-- The van den Berg–Kesten gap
$\Delta_{\mathrm{BK}}(A, B) = \mu_p(A)\mu_p(B) - \mu_p(A \circ B)$. -/
noncomputable def bkGap {ι : Type*} (p : unitInterval) (A B : Set (ι → Bool)) : ℝ :=
  (bernoulliHomMeasure ι p).real A * (bernoulliHomMeasure ι p).real B -
    (bernoulliHomMeasure ι p).real (disjointOccur A B)

/-- Definitional expansion of `bkGap`. -/
theorem bkGap_def {ι : Type*} (p : unitInterval) (A B : Set (ι → Bool)) :
    bkGap p A B =
      (bernoulliHomMeasure ι p).real A * (bernoulliHomMeasure ι p).real B -
        (bernoulliHomMeasure ι p).real (disjointOccur A B) := by rfl

/-- Nonnegativity of `bkGap` for increasing events over a finite index set. -/
theorem bkGap_nonneg {ι : Type*} [Finite ι] (p : unitInterval) {A B : Set (ι → Bool)}
    (hA : IsUpperSet A) (hB : IsUpperSet B) : 0 ≤ bkGap p A B := by
  rw [bkGap_def, sub_nonneg]
  exact bernoulliHomMeasure_real_disjointOccur_le p hA hB

/-- Disjoint testimony $A \boxtimes B \subseteq (\iota \to \mathrm{Bool}) \times
(\iota \to \mathrm{Bool})$, consisting of pairs $(x, y)$ admitting disjoint witnesses $K, L$
for $A$ in $x$ and $B$ in $y$. -/
def disjointTestimony {ι : Type*} (A B : Set (ι → Bool)) :
    Set ((ι → Bool) × (ι → Bool)) :=
  {z | ∃ K L : Set ι, Disjoint K L ∧ IsCylinderWitness A z.1 K ∧ IsCylinderWitness B z.2 L}

/-- Definitional expansion of `disjointTestimony`. -/
theorem disjointTestimony_def {ι : Type*} (A B : Set (ι → Bool)) :
    disjointTestimony A B =
      {z | ∃ K L : Set ι,
        Disjoint K L ∧ IsCylinderWitness A z.1 K ∧ IsCylinderWitness B z.2 L} := by rfl

/-- Membership characterization of `disjointTestimony`. -/
@[simp, grind =]
theorem mem_disjointTestimony {ι : Type*} {A B : Set (ι → Bool)}
    {z : (ι → Bool) × (ι → Bool)} :
    z ∈ disjointTestimony A B ↔
      ∃ K L : Set ι, Disjoint K L ∧ IsCylinderWitness A z.1 K ∧ IsCylinderWitness B z.2 L := by
  rfl

/-- Disjoint testimony is contained in the product event $A \times B$. -/
theorem disjointTestimony_subset_prod {ι : Type*} (A B : Set (ι → Bool)) :
    disjointTestimony A B ⊆ A ×ˢ B := by
  rintro ⟨x, y⟩ hxy
  rw [mem_disjointTestimony] at hxy
  obtain ⟨K, L, _, hK, hL⟩ := hxy
  rw [isCylinderWitness_iff] at hK hL
  exact ⟨hK (self_mem_cylinderFiber x K), hL (self_mem_cylinderFiber y L)⟩

/-- Monotonicity of `disjointTestimony` in both event arguments. -/
theorem disjointTestimony_mono {ι : Type*} {A A' B B' : Set (ι → Bool)}
    (hA : A ⊆ A') (hB : B ⊆ B') :
    disjointTestimony A B ⊆ disjointTestimony A' B' := by
  rintro ⟨x, y⟩ hxy
  rw [mem_disjointTestimony] at hxy ⊢
  obtain ⟨K, L, hKL, hK, hL⟩ := hxy
  exact ⟨K, L, hKL, isCylinderWitness_iff.mpr ((isCylinderWitness_iff.mp hK).trans hA),
    isCylinderWitness_iff.mpr ((isCylinderWitness_iff.mp hL).trans hB)⟩

/-- Open-witness characterization of `disjointTestimony` for increasing events. -/
theorem mem_disjointTestimony_iff_of_isUpperSet {ι : Type*} {A B : Set (ι → Bool)}
    (hA : IsUpperSet A) (hB : IsUpperSet B) {x y : ι → Bool} :
    (x, y) ∈ disjointTestimony A B ↔
      ∃ K L : Set ι, K ⊆ openCoords x ∧ L ⊆ openCoords y ∧ Disjoint K L ∧
        indicatorConfig K ∈ A ∧ indicatorConfig L ∈ B := by
  have hinter : ∀ (ω : ι → Bool) (S : Set ι) {i : ι},
      i ∈ S → indicatorConfig (S ∩ openCoords ω) i = ω i := by
    intro ω S i hi
    cases hωi : ω i
    · exact indicatorConfig_apply_eq_false.mpr fun hmem ↦ by simp [hωi] at hmem
    · exact indicatorConfig_apply_eq_true.mpr ⟨hi, hωi⟩
  rw [mem_disjointTestimony]
  refine ⟨fun ⟨K₀, L₀, hKL₀, hK₀, hL₀⟩ ↦ ⟨K₀ ∩ openCoords x, L₀ ∩ openCoords y,
      Set.inter_subset_right, Set.inter_subset_right,
      hKL₀.mono Set.inter_subset_left Set.inter_subset_left,
      hK₀ fun _ hi ↦ hinter x K₀ hi, hL₀ fun _ hi ↦ hinter y L₀ hi⟩,
    fun ⟨K, L, hKx, hLy, hKL, hKA, hLB⟩ ↦ ⟨K, L, hKL,
      fun _ hω' ↦ hA (indicatorConfig_le_iff_subset_openCoords.mpr fun i hi ↦
        (hω' i hi).trans (hKx hi)) hKA,
      fun _ hω' ↦ hB (indicatorConfig_le_iff_subset_openCoords.mpr fun i hi ↦
        (hω' i hi).trans (hLy hi)) hLB⟩⟩

/-- Disjoint testimony preserves upward-closure in the product order. -/
theorem isUpperSet_disjointTestimony {ι : Type*} {A B : Set (ι → Bool)}
    (hA : IsUpperSet A) (hB : IsUpperSet B) : IsUpperSet (disjointTestimony A B) := by
  rintro ⟨x, y⟩ ⟨x', y'⟩ ⟨hx, hy⟩ hxy
  obtain ⟨K, L, hKx, hLy, hKL, hKA, hLB⟩ :=
    (mem_disjointTestimony_iff_of_isUpperSet hA hB).mp hxy
  exact (mem_disjointTestimony_iff_of_isUpperSet hA hB).mpr
    ⟨K, L, hKx.trans (openCoords_mono hx), hLy.trans (openCoords_mono hy), hKL, hKA, hLB⟩

/-- Symmetry of `disjointTestimony` under swapping coordinates. -/
theorem prod_swap_mem_disjointTestimony {ι : Type*} (A B : Set (ι → Bool))
    {x y : ι → Bool} :
    (y, x) ∈ disjointTestimony B A ↔ (x, y) ∈ disjointTestimony A B := by
  simp only [mem_disjointTestimony]
  exact ⟨fun ⟨L, K, hLK, hL, hK⟩ ↦ ⟨K, L, hLK.symm, hK, hL⟩,
    fun ⟨K, L, hKL, hK, hL⟩ ↦ ⟨L, K, hKL.symm, hL, hK⟩⟩

/-- `disjointTestimony` with `∅` on the right is empty. -/
@[simp]
theorem disjointTestimony_empty {ι : Type*} (A : Set (ι → Bool)) :
    disjointTestimony A ∅ = ∅ :=
  Set.subset_empty_iff.mp ((disjointTestimony_subset_prod A ∅).trans (by simp))

/-- `disjointTestimony` with `∅` on the left is empty. -/
@[simp]
theorem empty_disjointTestimony {ι : Type*} (B : Set (ι → Bool)) :
    disjointTestimony ∅ B = ∅ :=
  Set.subset_empty_iff.mp ((disjointTestimony_subset_prod ∅ B).trans (by simp))

/-- `disjointTestimony A Set.univ` equals `A ×ˢ Set.univ`. -/
@[simp]
theorem disjointTestimony_univ {ι : Type*} (A : Set (ι → Bool)) :
    disjointTestimony A Set.univ = A ×ˢ Set.univ := by
  refine Set.Subset.antisymm (disjointTestimony_subset_prod A Set.univ) ?_
  rintro ⟨x, y⟩ ⟨hx, _⟩
  rw [mem_disjointTestimony]
  exact ⟨Set.univ, ∅, Set.disjoint_empty _,
    by simpa [isCylinderWitness_iff, cylinderFiber_univ] using hx, Set.subset_univ _⟩

/-- `disjointTestimony Set.univ B` equals `Set.univ ×ˢ B`. -/
@[simp]
theorem univ_disjointTestimony {ι : Type*} (B : Set (ι → Bool)) :
    disjointTestimony Set.univ B = Set.univ ×ˢ B := by
  refine Set.Subset.antisymm (disjointTestimony_subset_prod Set.univ B) ?_
  rintro ⟨x, y⟩ ⟨_, hy⟩
  rw [mem_disjointTestimony]
  exact ⟨∅, Set.univ, Set.empty_disjoint _, Set.subset_univ _,
    by simpa [isCylinderWitness_iff, cylinderFiber_univ] using hy⟩

/-- The defect event $\mathcal{E}(A, B) = (A \times B) \setminus (A \boxtimes B)$. -/
def defectEvent {ι : Type*} (A B : Set (ι → Bool)) : Set ((ι → Bool) × (ι → Bool)) :=
  (A ×ˢ B) \ disjointTestimony A B

/-- Definitional expansion of `defectEvent`. -/
theorem defectEvent_def {ι : Type*} (A B : Set (ι → Bool)) :
    defectEvent A B = (A ×ˢ B) \ disjointTestimony A B := by rfl

/-- Membership characterization of `defectEvent`. -/
@[simp, grind =]
theorem mem_defectEvent {ι : Type*} {A B : Set (ι → Bool)}
    {z : (ι → Bool) × (ι → Bool)} :
    z ∈ defectEvent A B ↔ z.1 ∈ A ∧ z.2 ∈ B ∧ z ∉ disjointTestimony A B := by
  simp [defectEvent_def, Set.mem_prod, and_assoc]

/-- The product-space BK gap
$D(A, B) = \mu_p(A)\mu_p(B) - (\mu_p \otimes \mu_p)(A \boxtimes B)$. -/
noncomputable def productGap {ι : Type*} (p : unitInterval) (A B : Set (ι → Bool)) : ℝ :=
  (bernoulliHomMeasure ι p).real A * (bernoulliHomMeasure ι p).real B -
    ((bernoulliHomMeasure ι p).prod (bernoulliHomMeasure ι p)).real (disjointTestimony A B)

/-- Definitional expansion of `productGap`. -/
theorem productGap_def {ι : Type*} (p : unitInterval) (A B : Set (ι → Bool)) :
    productGap p A B =
      (bernoulliHomMeasure ι p).real A * (bernoulliHomMeasure ι p).real B -
        ((bernoulliHomMeasure ι p).prod (bernoulliHomMeasure ι p)).real
          (disjointTestimony A B) := by rfl

/-- Over a finite index set, $D(A, B)$ equals the product measure of the defect event
$\mathcal{E}(A, B)$. -/
theorem productGap_eq_defectEvent_measureReal {ι : Type*} [Finite ι] (p : unitInterval)
    (A B : Set (ι → Bool)) :
    productGap p A B =
      ((bernoulliHomMeasure ι p).prod (bernoulliHomMeasure ι p)).real (defectEvent A B) := by
  let μ := bernoulliHomMeasure ι p
  have hprod : (μ.prod μ).real (A ×ˢ B) = μ.real A * μ.real B := by
    rw [measureReal_prod_prod]
  rw [productGap_def, ← hprod, defectEvent_def,
    measureReal_sdiff (disjointTestimony_subset_prod A B)
      (measurableSet_prod_boolFun _) (measure_ne_top _ _)]

/-- Over a finite index set, `0 ≤ productGap p A B`. -/
theorem productGap_nonneg {ι : Type*} [Finite ι] (p : unitInterval)
    (A B : Set (ι → Bool)) : 0 ≤ productGap p A B := by
  rw [productGap_eq_defectEvent_measureReal]
  exact measureReal_nonneg

/-- Over any index set, `productGap p A B ≤ μ_p(A) * μ_p(B)`. -/
theorem productGap_le_mul {ι : Type*} (p : unitInterval)
    (A B : Set (ι → Bool)) :
    productGap p A B ≤
      (bernoulliHomMeasure ι p).real A * (bernoulliHomMeasure ι p).real B := by
  rw [productGap_def]
  exact sub_le_self _ measureReal_nonneg

/-- Over a finite index set, `productGap p A B ≤ 1`. -/
theorem productGap_le_one {ι : Type*} [Finite ι] (p : unitInterval)
    (A B : Set (ι → Bool)) : productGap p A B ≤ 1 := by
  rw [productGap_eq_defectEvent_measureReal]
  exact measureReal_le_one

/-- `productGap` vanishes when either event is empty. -/
@[simp]
theorem productGap_empty_left {ι : Type*} (p : unitInterval)
    (B : Set (ι → Bool)) : productGap p ∅ B = 0 := by
  simp [productGap_def]

/-- `productGap` vanishes when the right event is empty. -/
@[simp]
theorem productGap_empty_right {ι : Type*} (p : unitInterval)
    (A : Set (ι → Bool)) : productGap p A ∅ = 0 := by
  simp [productGap_def]

/-- `productGap` vanishes when the left event is `Set.univ`. -/
@[simp]
theorem productGap_univ_left {ι : Type*} [Finite ι] (p : unitInterval)
    (B : Set (ι → Bool)) : productGap p Set.univ B = 0 := by
  rw [productGap_def, univ_disjointTestimony, measureReal_prod_prod]
  simp

/-- `productGap` vanishes when the right event is `Set.univ`. -/
@[simp]
theorem productGap_univ_right {ι : Type*} [Finite ι] (p : unitInterval)
    (A : Set (ι → Bool)) : productGap p A Set.univ = 0 := by
  rw [productGap_def, disjointTestimony_univ, measureReal_prod_prod]
  simp

end DisjointTestimonyAndGaps

/-! ### Influences, symmetric disjoint pivots, and $\rho(A, B)$ -/

section PivotsAndInfluences

/-- Coordinate influence $\mathrm{Inf}_i(A) = \mu_p(\mathrm{Piv}(i, A))$ where
$\mathrm{Piv}(i, A) = \{x \mid \mathbf{1}_A(x(i \leftarrow 1)) \ne
\mathbf{1}_A(x(i \leftarrow 0))\}$ is `sensitiveSet A i`. -/
noncomputable def coordInf {ι : Type*} (p : unitInterval) (A : Set (ι → Bool))
    (i : ι) : ℝ :=
  (bernoulliHomMeasure ι p).real (sensitiveSet A i)

/-- Definitional expansion of `coordInf`. -/
theorem coordInf_def {ι : Type*} (p : unitInterval) (A : Set (ι → Bool)) (i : ι) :
    coordInf p A i = (bernoulliHomMeasure ι p).real (sensitiveSet A i) := by rfl

/-- For an increasing event, `coordInf p A i` agrees with `coordInfluence (fun _ ↦ p) A i`. -/
theorem coordInf_eq_coordInfluence_of_isUpperSet {ι : Type*} (p : unitInterval)
    {A : Set (ι → Bool)} (hA : IsUpperSet A) (i : ι) :
    coordInf p A i = coordInfluence (fun _ ↦ p) A i := by
  rw [coordInf_def, coordInfluence_def, bernoulliHomMeasure_def,
    pivotalSet_eq_sensitiveSet_of_isUpperSet hA i]

/-- Nonnegativity of `coordInf`. -/
theorem coordInf_nonneg {ι : Type*} (p : unitInterval) (A : Set (ι → Bool)) (i : ι) :
    0 ≤ coordInf p A i := measureReal_nonneg

/-- Upper bound `coordInf p A i ≤ 1`. -/
theorem coordInf_le_one {ι : Type*} (p : unitInterval) (A : Set (ι → Bool)) (i : ι) :
    coordInf p A i ≤ 1 := measureReal_le_one

/-- `coordInf` vanishes for the empty event. -/
@[simp]
theorem coordInf_empty {ι : Type*} (p : unitInterval) (i : ι) :
    coordInf p ∅ i = 0 := by simp [coordInf_def]

/-- `coordInf` vanishes for `Set.univ`. -/
@[simp]
theorem coordInf_univ {ι : Type*} (p : unitInterval) (i : ι) :
    coordInf p Set.univ i = 0 := by simp [coordInf_def]

/-- Total influence product $\mathcal{I}(A, B) = \sum_{i} \mathrm{Inf}_i(A)\mathrm{Inf}_i(B)$. -/
noncomputable def totalInfProduct {ι : Type*} [Fintype ι] (p : unitInterval)
    (A B : Set (ι → Bool)) : ℝ :=
  ∑ i : ι, coordInf p A i * coordInf p B i

/-- Definitional expansion of `totalInfProduct`. -/
theorem totalInfProduct_def {ι : Type*} [Fintype ι] (p : unitInterval)
    (A B : Set (ι → Bool)) :
    totalInfProduct p A B = ∑ i : ι, coordInf p A i * coordInf p B i := by rfl

/-- Nonnegativity of `totalInfProduct`. -/
theorem totalInfProduct_nonneg {ι : Type*} [Fintype ι] (p : unitInterval)
    (A B : Set (ι → Bool)) : 0 ≤ totalInfProduct p A B :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (coordInf_nonneg p A i) (coordInf_nonneg p B i)

/-- `totalInfProduct` vanishes when either event is `∅`. -/
@[simp]
theorem totalInfProduct_empty_left {ι : Type*} [Fintype ι] (p : unitInterval)
    (B : Set (ι → Bool)) : totalInfProduct p ∅ B = 0 := by simp [totalInfProduct_def]

/-- `totalInfProduct` vanishes when the right event is `∅`. -/
@[simp]
theorem totalInfProduct_empty_right {ι : Type*} [Fintype ι] (p : unitInterval)
    (A : Set (ι → Bool)) : totalInfProduct p A ∅ = 0 := by simp [totalInfProduct_def]

/-- `totalInfProduct` vanishes when the left event is `Set.univ`. -/
@[simp]
theorem totalInfProduct_univ_left {ι : Type*} [Fintype ι] (p : unitInterval)
    (B : Set (ι → Bool)) : totalInfProduct p Set.univ B = 0 := by simp [totalInfProduct_def]

/-- `totalInfProduct` vanishes when the right event is `Set.univ`. -/
@[simp]
theorem totalInfProduct_univ_right {ι : Type*} [Fintype ι] (p : unitInterval)
    (A : Set (ι → Bool)) : totalInfProduct p A Set.univ = 0 := by simp [totalInfProduct_def]

/-- The symmetric disjoint pivot event $\mathrm{SDP}_i(A, B)$: coordinate $i$ is a symmetric
disjoint pivot for $(A, B)$ in $(x, y)$ if $(x(i \leftarrow 0), y(i \leftarrow 0)) \notin
A \boxtimes B$ while $(x(i \leftarrow 1), y(i \leftarrow 0)) \in A \boxtimes B$ and
$(x(i \leftarrow 0), y(i \leftarrow 1)) \in A \boxtimes B$. -/
def symmDisjointPivot {ι : Type*} (A B : Set (ι → Bool)) (i : ι) :
    Set ((ι → Bool) × (ι → Bool)) :=
  {z | (setCoord z.1 i false, setCoord z.2 i false) ∉ disjointTestimony A B ∧
    (setCoord z.1 i true, setCoord z.2 i false) ∈ disjointTestimony A B ∧
    (setCoord z.1 i false, setCoord z.2 i true) ∈ disjointTestimony A B}

/-- Definitional expansion of `symmDisjointPivot`. -/
theorem symmDisjointPivot_def {ι : Type*} (A B : Set (ι → Bool)) (i : ι) :
    symmDisjointPivot A B i =
      {z | (setCoord z.1 i false, setCoord z.2 i false) ∉ disjointTestimony A B ∧
        (setCoord z.1 i true, setCoord z.2 i false) ∈ disjointTestimony A B ∧
        (setCoord z.1 i false, setCoord z.2 i true) ∈ disjointTestimony A B} := by rfl

/-- Membership characterization of `symmDisjointPivot`. -/
@[simp, grind =]
theorem mem_symmDisjointPivot {ι : Type*} {A B : Set (ι → Bool)} {i : ι}
    {z : (ι → Bool) × (ι → Bool)} :
    z ∈ symmDisjointPivot A B i ↔
      (setCoord z.1 i false, setCoord z.2 i false) ∉ disjointTestimony A B ∧
      (setCoord z.1 i true, setCoord z.2 i false) ∈ disjointTestimony A B ∧
      (setCoord z.1 i false, setCoord z.2 i true) ∈ disjointTestimony A B := by rfl

/-- Symmetric disjoint pivot probability $\pi_i(A, B) = \nu_p(\mathrm{SDP}_i(A, B))$. -/
noncomputable def symmDisjointPivotProb {ι : Type*} (p : unitInterval)
    (A B : Set (ι → Bool)) (i : ι) : ℝ :=
  ((bernoulliHomMeasure ι p).prod (bernoulliHomMeasure ι p)).real (symmDisjointPivot A B i)

/-- Definitional expansion of `symmDisjointPivotProb`. -/
theorem symmDisjointPivotProb_def {ι : Type*} (p : unitInterval)
    (A B : Set (ι → Bool)) (i : ι) :
    symmDisjointPivotProb p A B i =
      ((bernoulliHomMeasure ι p).prod (bernoulliHomMeasure ι p)).real
        (symmDisjointPivot A B i) := by rfl

/-- Nonnegativity of `symmDisjointPivotProb`. -/
theorem symmDisjointPivotProb_nonneg {ι : Type*} (p : unitInterval)
    (A B : Set (ι → Bool)) (i : ι) : 0 ≤ symmDisjointPivotProb p A B i :=
  measureReal_nonneg

/-- Upper bound `symmDisjointPivotProb p A B i ≤ 1`. -/
theorem symmDisjointPivotProb_le_one {ι : Type*} (p : unitInterval)
    (A B : Set (ι → Bool)) (i : ι) : symmDisjointPivotProb p A B i ≤ 1 :=
  measureReal_le_one

/-- `rhoCoord p A B i = Inf_i(A) * Inf_i(B) + π_i(A, B)`. -/
noncomputable def rhoCoord {ι : Type*} (p : unitInterval) (A B : Set (ι → Bool))
    (i : ι) : ℝ :=
  coordInf p A i * coordInf p B i + symmDisjointPivotProb p A B i

/-- Definitional expansion of `rhoCoord`. -/
theorem rhoCoord_def {ι : Type*} (p : unitInterval) (A B : Set (ι → Bool)) (i : ι) :
    rhoCoord p A B i = coordInf p A i * coordInf p B i + symmDisjointPivotProb p A B i := by rfl

/-- Nonnegativity of `rhoCoord`. -/
theorem rhoCoord_nonneg {ι : Type*} (p : unitInterval) (A B : Set (ι → Bool)) (i : ι) :
    0 ≤ rhoCoord p A B i :=
  add_nonneg (mul_nonneg (coordInf_nonneg p A i) (coordInf_nonneg p B i))
    (symmDisjointPivotProb_nonneg p A B i)

/-- The $\ell^2$-norm $\|\rho(A, B)\|_2 = (\sum_i \rho_i(A, B)^2)^{1/2}$. -/
noncomputable def rhoL2Norm {ι : Type*} [Fintype ι] (p : unitInterval)
    (A B : Set (ι → Bool)) : ℝ :=
  Real.sqrt (∑ i : ι, rhoCoord p A B i ^ 2)

/-- Definitional expansion of `rhoL2Norm`. -/
theorem rhoL2Norm_def {ι : Type*} [Fintype ι] (p : unitInterval)
    (A B : Set (ι → Bool)) :
    rhoL2Norm p A B = Real.sqrt (∑ i : ι, rhoCoord p A B i ^ 2) := by rfl

/-- Nonnegativity of `rhoL2Norm`. -/
theorem rhoL2Norm_nonneg {ι : Type*} [Fintype ι] (p : unitInterval)
    (A B : Set (ι → Bool)) : 0 ≤ rhoL2Norm p A B := Real.sqrt_nonneg _

/-- Squaring `rhoL2Norm` yields the sum of squares of `rhoCoord`. -/
theorem rhoL2Norm_sq {ι : Type*} [Fintype ι] (p : unitInterval)
    (A B : Set (ι → Bool)) :
    rhoL2Norm p A B ^ 2 = ∑ i : ι, rhoCoord p A B i ^ 2 := by
  rw [rhoL2Norm_def, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]

end PivotsAndInfluences

/-! ### Standardized Bernoulli basis, Talagrand $\varphi$, $B(p)$, and thresholds -/

section AnalyticAndThresholdDefs

/-- Standardized coordinate function $r_i(x) = (x_i - p) / \sqrt{pq}$ on `ι → Bool`. -/
noncomputable def rademacherBias {ι : Type*} (p : ℝ) (i : ι) (x : ι → Bool) : ℝ :=
  ((if x i then (1 : ℝ) else 0) - p) / Real.sqrt (p * (1 - p))

/-- Definitional expansion of `rademacherBias`. -/
theorem rademacherBias_def {ι : Type*} (p : ℝ) (i : ι) (x : ι → Bool) :
    rademacherBias p i x =
      ((if x i then (1 : ℝ) else 0) - p) / Real.sqrt (p * (1 - p)) := by rfl

/-- Value of `rademacherBias` when coordinate $i$ is `true`. -/
@[simp]
theorem rademacherBias_of_true {ι : Type*} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {i : ι} {x : ι → Bool} (hx : x i = true) :
    rademacherBias p i x = Real.sqrt ((1 - p) / p) := by
  rw [rademacherBias_def, hx]
  simp only [ite_true]
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  rw [Real.sqrt_div h1p.le, Real.sqrt_mul hp0.le]
  have hsqp : Real.sqrt p ≠ 0 := (Real.sqrt_pos.mpr hp0).ne'
  have hsq1p : Real.sqrt (1 - p) ≠ 0 := (Real.sqrt_pos.mpr h1p).ne'
  field_simp [hsqp, hsq1p]
  rw [Real.sq_sqrt h1p.le]

/-- Value of `rademacherBias` when coordinate $i$ is `false`. -/
@[simp]
theorem rademacherBias_of_false {ι : Type*} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {i : ι} {x : ι → Bool} (hx : x i = false) :
    rademacherBias p i x = -Real.sqrt (p / (1 - p)) := by
  rw [rademacherBias_def, hx]
  simp only [Bool.false_eq_true, ↓reduceIte, zero_sub]
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  rw [Real.sqrt_div hp0.le, Real.sqrt_mul hp0.le]
  have hsqp : Real.sqrt p ≠ 0 := (Real.sqrt_pos.mpr hp0).ne'
  have hsq1p : Real.sqrt (1 - p) ≠ 0 := (Real.sqrt_pos.mpr h1p).ne'
  field_simp [hsqp, hsq1p]
  rw [Real.sq_sqrt hp0.le]

/-- Diagonal product basis function $\chi_i(x, y) = r_i(x) r_i(y)$. -/
noncomputable def diagChar {ι : Type*} (p : ℝ) (i : ι) (z : (ι → Bool) × (ι → Bool)) : ℝ :=
  rademacherBias p i z.1 * rademacherBias p i z.2

/-- Definitional expansion of `diagChar`. -/
theorem diagChar_def {ι : Type*} (p : ℝ) (i : ι) (z : (ι → Bool) × (ι → Bool)) :
    diagChar p i z = rademacherBias p i z.1 * rademacherBias p i z.2 := by rfl

/-- Talagrand's function $\varphi(x) = x / \log(e / x)$ for $x > 0$ and $\varphi(0) = 0$
(guarded at $x \le 0$). -/
noncomputable def talagrandPhi (x : ℝ) : ℝ :=
  if x ≤ 0 then 0 else x / Real.log (Real.exp 1 / x)

/-- Definitional expansion of `talagrandPhi`. -/
theorem talagrandPhi_def (x : ℝ) :
    talagrandPhi x = if x ≤ 0 then 0 else x / Real.log (Real.exp 1 / x) := by rfl

/-- `talagrandPhi x = 0` for `x ≤ 0`. -/
@[simp]
theorem talagrandPhi_of_nonpos {x : ℝ} (hx : x ≤ 0) : talagrandPhi x = 0 := by
  rw [talagrandPhi_def, ite_eq_left_iff]
  exact fun h ↦ absurd hx h

/-- `talagrandPhi 0 = 0`. -/
theorem talagrandPhi_zero : talagrandPhi 0 = 0 := talagrandPhi_of_nonpos le_rfl

/-- Formula for `talagrandPhi x` when `0 < x`. -/
theorem talagrandPhi_of_pos {x : ℝ} (hx : 0 < x) :
    talagrandPhi x = x / Real.log (Real.exp 1 / x) := by
  rw [talagrandPhi_def, ite_eq_right_iff]
  exact fun h ↦ absurd hx (not_lt_of_ge h)

/-- Alternative form `talagrandPhi x = x / (1 - Real.log x)` for `0 < x`. -/
theorem talagrandPhi_of_pos_eq {x : ℝ} (hx : 0 < x) :
    talagrandPhi x = x / (1 - Real.log x) := by
  rw [talagrandPhi_of_pos hx, Real.log_div (Real.exp_pos 1).ne' hx.ne', Real.log_exp]

/-- Nonnegativity of `talagrandPhi` on `x ≤ 1`. -/
theorem talagrandPhi_nonneg {x : ℝ} (hx1 : x ≤ 1) : 0 ≤ talagrandPhi x := by
  rcases le_or_gt x 0 with hx0 | hx0
  · rw [talagrandPhi_of_nonpos hx0]
  · rw [talagrandPhi_of_pos_eq hx0]
    exact div_nonneg hx0.le (by linarith [Real.log_le_log hx0 hx1, Real.log_one])

/-- Upper bound `talagrandPhi x ≤ x` for `0 ≤ x ≤ 1`. -/
theorem talagrandPhi_le_self {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    talagrandPhi x ≤ x := by
  rcases hx0.eq_or_lt with rfl | hx_pos
  · simp
  · rw [talagrandPhi_of_pos_eq hx_pos]
    have hden : 1 ≤ 1 - Real.log x := by linarith [Real.log_le_log hx_pos hx1, Real.log_one]
    exact div_le_self hx0 hden

/-- Perspective function $F(R, s) = R\,\varphi(s / R)$ for $R > 0, s > 0$ (and $0$ otherwise). -/
noncomputable def talagrandPersp (R s : ℝ) : ℝ :=
  if R ≤ 0 ∨ s ≤ 0 then 0 else R * talagrandPhi (s / R)

/-- Definitional expansion of `talagrandPersp`. -/
theorem talagrandPersp_def (R s : ℝ) :
    talagrandPersp R s = if R ≤ 0 ∨ s ≤ 0 then 0 else R * talagrandPhi (s / R) := by rfl

/-- `talagrandPersp R 0 = 0`. -/
@[simp]
theorem talagrandPersp_zero_right (R : ℝ) : talagrandPersp R 0 = 0 := by
  rw [talagrandPersp_def, ite_eq_left_iff]
  exact fun h ↦ absurd (Or.inr le_rfl) h

/-- `talagrandPersp 0 s = 0`. -/
@[simp]
theorem talagrandPersp_zero_left (s : ℝ) : talagrandPersp 0 s = 0 := by
  rw [talagrandPersp_def, ite_eq_left_iff]
  exact fun h ↦ absurd (Or.inl le_rfl) h

/-- Direct quotient formula `talagrandPersp R s = s / Real.log (Real.exp 1 * R / s)` when
`0 < R` and `0 < s`. -/
theorem talagrandPersp_pos_eq {R s : ℝ} (hR : 0 < R) (hs : 0 < s) :
    talagrandPersp R s = s / Real.log (Real.exp 1 * R / s) := by
  rw [talagrandPersp_def,
    ite_eq_right_iff.mpr (fun h ↦ False.elim (by rcases h with h1 | h2 <;> linarith)),
    talagrandPhi_of_pos (div_pos hs hR)]
  have heq : Real.exp 1 / (s / R) = Real.exp 1 * R / s := by field_simp [hR.ne', hs.ne']
  rw [heq]
  field_simp [hR.ne']

/-- The Keller–Kindler biased hypercontractivity constant
$B(p) = \frac{q - p}{2pq(\log q - \log p)}$ for $p \ne 1/2$ and $B(1/2) = 1$, expressed via
`ProbabilityTheory.kearnsSaulConst`. -/
noncomputable def kkHyperconst (p : ℝ) : ℝ :=
  2 * kearnsSaulConst p / (p * (1 - p))

/-- Definitional expansion of `kkHyperconst`. -/
theorem kkHyperconst_def (p : ℝ) :
    kkHyperconst p = 2 * kearnsSaulConst p / (p * (1 - p)) := by rfl

/-- At $p = 1/2$, `kkHyperconst (1 / 2) = 1`. -/
theorem kkHyperconst_half : kkHyperconst (1 / 2) = 1 := by
  rw [kkHyperconst_def, kearnsSaulConst_half]
  norm_num

/-- Off-midpoint formula matching `B(p) = (q - p) / (2 * p * q * (log q - log p))`. -/
theorem kkHyperconst_of_ne {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hneq : p ≠ 1 / 2) :
    kkHyperconst p = (1 - p - p) / (2 * p * (1 - p) * (Real.log (1 - p) - Real.log p)) := by
  rw [kkHyperconst_def, kearnsSaulConst_of_ne hneq, bernoulliLogOdds_apply,
    Real.log_div (sub_pos.mpr hp1).ne' hp0.ne']
  have hden : Real.log (1 - p) - Real.log p ≠ 0 := by
    intro h
    have heq : 1 - p = p := Real.log_injOn_pos (sub_pos.mpr hp1) hp0 (sub_eq_zero.mp h)
    exact hneq (by linarith)
  have h1p : 1 - p ≠ 0 := (sub_pos.mpr hp1).ne'
  field_simp [hp0.ne', h1p, hden]
  ring

/-- Complement symmetry `kkHyperconst (1 - p) = kkHyperconst p`. -/
theorem kkHyperconst_one_sub (p : ℝ) : kkHyperconst (1 - p) = kkHyperconst p := by
  rw [kkHyperconst_def, kkHyperconst_def, kearnsSaulConst_one_sub]
  ring_nf

/-- Positivity of `kkHyperconst p` for `p ∈ (0, 1)`. -/
theorem kkHyperconst_pos {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) : 0 < kkHyperconst p :=
  div_pos (mul_pos two_pos (kearnsSaulConst_pos hp)) (mul_pos hp.1 (sub_pos.mpr hp.2))

/-- Lower bound `1 ≤ kkHyperconst p` for all `p ∈ (0, 1)`. -/
theorem one_le_kkHyperconst {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) : 1 ≤ kkHyperconst p := by
  have hks_le : p * (1 - p) / 2 ≤ kearnsSaulConst p := by
    have hlim := tendsto_kearnsSaulRatio_nhdsGT_zero hp
    refine le_of_tendsto hlim ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    rw [kearnsSaulRatio_apply, div_le_iff₀ (sq_pos_of_pos hs)]
    exact bernoulliCenteredCgf_le_kearnsSaul hp s
  have hden : 0 < p * (1 - p) := mul_pos hp.1 (sub_pos.mpr hp.2)
  rw [kkHyperconst_def, one_le_div hden]
  linarith

/-- Symmetric threshold event $H_{n, k} = \{x \in \{0, 1\}^n : \sum_{i=1}^n x_i \ge k\}$. -/
def thresholdEvent (n k : ℕ) : Set (Fin n → Bool) :=
  {x | k ≤ ∑ i : Fin n, (x i).toNat}

/-- Definitional expansion of `thresholdEvent`. -/
theorem thresholdEvent_def (n k : ℕ) :
    thresholdEvent n k = {x | k ≤ ∑ i : Fin n, (x i).toNat} := by rfl

/-- Membership characterization of `thresholdEvent` in terms of `openCoords`. -/
@[simp, grind =]
theorem mem_thresholdEvent {n k : ℕ} {x : Fin n → Bool} :
    x ∈ thresholdEvent n k ↔ k ≤ ∑ i : Fin n, (x i).toNat := by rfl

/-- Cardinality form of `thresholdEvent` membership. -/
theorem mem_thresholdEvent_iff_card {n k : ℕ} {x : Fin n → Bool} :
    x ∈ thresholdEvent n k ↔ k ≤ (Finset.univ.filter fun i : Fin n ↦ x i = true).card := by
  rw [mem_thresholdEvent]
  have hsum : ∑ i : Fin n, (x i).toNat =
      (Finset.univ.filter fun i : Fin n ↦ x i = true).card := by
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    cases x i <;> simp
  rw [hsum]

/-- Every threshold event $H_{n, k}$ is an increasing (upper-set) event. -/
theorem isUpperSet_thresholdEvent (n k : ℕ) : IsUpperSet (thresholdEvent n k) := by
  intro x y hle hx
  rw [mem_thresholdEvent] at hx ⊢
  refine hx.trans (Finset.sum_le_sum fun i _ ↦ ?_)
  cases hxi : x i <;> cases hyi : y i
  · simp
  · simp
  · have h := hle i
    rw [hxi, hyi] at h
    exact absurd (Bool.le_iff_imp.mp h rfl) Bool.false_ne_true
  · simp

end AnalyticAndThresholdDefs

end Papers.arxiv_2610_32658
