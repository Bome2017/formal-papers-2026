module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pragnya Das, "Piecewise Linear Functions and
   Neural Network Expressivity via Discriminantal Arrangements", arXiv:2604.02480,
   https://arxiv.org/abs/2604.02480. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import PaperLib.Combinatorics.Matroid.Representable
public import PaperLib.Geometry.HyperplaneArrangement.Face
public import Mathlib.Topology.Algebra.ContinuousAffineMap
public import Mathlib.Topology.Algebra.Ring.Real

/-!
# Preliminaries: Indicator Encodings, Discriminantal Matroids, and Arrangements

Formalization of Sections 2.1–2.3 (`lines 126–196`) of Pragnya Das, *Piecewise Linear Functions and
Neural Network Expressivity via Discriminantal Arrangements* (`arXiv:2604.02480`), establishing
indicator encodings of subsets, uniform discriminantal matroids $\mathcal{M}_{n,k}$, linear matroids
of hyperplane arrangements, central discriminantal arrangements $A(n,k)$, and explicit central
realizations (`braidThreeArr` and `coordPlusSumArr`).

## Main declarations

- **Indicator vectors and induced set functions**:
  - `Papers.arxiv_2604_02480.indicatorVec`,
    `Papers.arxiv_2604_02480.indicatorVec_def`,
    `Papers.arxiv_2604_02480.indicatorVec_apply`,
    `Papers.arxiv_2604_02480.indicatorVec_empty`,
    `Papers.arxiv_2604_02480.indicatorVec_singleton`,
    `Papers.arxiv_2604_02480.indicatorVec_univ`,
    `Papers.arxiv_2604_02480.indicatorVec_injective`,
    `Papers.arxiv_2604_02480.indicatorVec_union_of_disjoint`,
    `Papers.arxiv_2604_02480.indicatorVec_insert_of_notMem`,
    `Papers.arxiv_2604_02480.sum_indicatorVec_eq_card`,
    `Papers.arxiv_2604_02480.linearIndependent_indicatorVec_singleton`.
  - `Papers.arxiv_2604_02480.setFunOf`,
    `Papers.arxiv_2604_02480.setFunOf_def`,
    `Papers.arxiv_2604_02480.setFunOf_apply`,
    `Papers.arxiv_2604_02480.setFunOfLinearMap`,
    `Papers.arxiv_2604_02480.setFunOfLinearMap_apply`.
- **Discriminantal matroids and arrangements**:
  - `Papers.arxiv_2604_02480.discriminantalMatroid`,
    `Papers.arxiv_2604_02480.discriminantalMatroid_def`,
    `Papers.arxiv_2604_02480.discriminantalMatroid_ground`,
    `Papers.arxiv_2604_02480.discriminantalMatroid_indep_iff`,
    `Papers.arxiv_2604_02480.discriminantalMatroid_finset_indep_iff`,
    `Papers.arxiv_2604_02480.discriminantalMatroid_isCircuit_iff`,
    `Papers.arxiv_2604_02480.discriminantalMatroid_finset_isCircuit_iff`,
    `Papers.arxiv_2604_02480.discriminantalMatroid_rank_eq`,
    `Papers.arxiv_2604_02480.discriminantalMatroid_dep_iff`.
  - `Papers.arxiv_2604_02480.arrangementMatroid`,
    `Papers.arxiv_2604_02480.arrangementMatroid_def`,
    `Papers.arxiv_2604_02480.arrangementMatroid_ground`,
    `Papers.arxiv_2604_02480.arrangementMatroid_indep_iff`,
    `Papers.arxiv_2604_02480.IsCentralArrangement`,
    `Papers.arxiv_2604_02480.isCentralArrangement_def`,
    `Papers.arxiv_2604_02480.isCentralArrangement_iff`,
    `Papers.arxiv_2604_02480.IsDiscriminantalArrangement`,
    `Papers.arxiv_2604_02480.isDiscriminantalArrangement_def`,
    `Papers.arxiv_2604_02480.isDiscriminantalArrangement_iff`.
  - `Papers.arxiv_2604_02480.braidThreeArr`,
    `Papers.arxiv_2604_02480.eval_braidThreeArr_zero`,
    `Papers.arxiv_2604_02480.eval_braidThreeArr_one`,
    `Papers.arxiv_2604_02480.eval_braidThreeArr_two`,
    `Papers.arxiv_2604_02480.braidThreeArr_proper`,
    `Papers.arxiv_2604_02480.isDiscriminantalArrangement_braidThreeArr`,
    `Papers.arxiv_2604_02480.signVector_braidThreeArr_eq_iff`,
    `Papers.arxiv_2604_02480.coordPlusSumArr`,
    `Papers.arxiv_2604_02480.eval_coordPlusSumArr_zero`,
    `Papers.arxiv_2604_02480.eval_coordPlusSumArr_one`,
    `Papers.arxiv_2604_02480.eval_coordPlusSumArr_two`,
    `Papers.arxiv_2604_02480.coordPlusSumArr_proper`,
    `Papers.arxiv_2604_02480.isDiscriminantalArrangement_coordPlusSumArr`.

## Source correspondence

In `main.tex`:

- Section 2.2 (`lines 149–161`): `indicatorVec`, `setFunOf`, `setFunOfLinearMap`.
- Section 2.3 (`lines 172–196`): `discriminantalMatroid`, `arrangementMatroid`,
  `IsCentralArrangement`, `IsDiscriminantalArrangement`, `braidThreeArr`, `coordPlusSumArr`.

## Formalization Notes
None.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2604_02480

/-! ### 1. Indicator Vectors and Induced Set Functions -/

section IndicatorAndSetFun

/-- The indicator vector `1_S : Fin n → ℝ` of a subset `S : Finset (Fin n)`, taking value `1` on
elements of `S` and `0` outside `S`. -/
def indicatorVec {n : ℕ} (S : Finset (Fin n)) : Fin n → ℝ :=
  fun i ↦ if i ∈ S then 1 else 0

lemma indicatorVec_def {n : ℕ} (S : Finset (Fin n)) :
    indicatorVec S = fun i ↦ if i ∈ S then 1 else 0 := rfl

@[simp, grind =]
lemma indicatorVec_apply {n : ℕ} (S : Finset (Fin n)) (i : Fin n) :
    indicatorVec S i = if i ∈ S then 1 else 0 := rfl

@[simp]
lemma indicatorVec_empty {n : ℕ} : indicatorVec (∅ : Finset (Fin n)) = 0 := by
  ext i; simp

lemma indicatorVec_singleton {n : ℕ} (i : Fin n) :
    indicatorVec ({i} : Finset (Fin n)) = Pi.single i 1 := by
  ext j; simp [Pi.single_apply]

lemma indicatorVec_univ {n : ℕ} :
    indicatorVec (Finset.univ : Finset (Fin n)) = fun _ ↦ 1 := by
  ext i; simp

/-- The indicator-vector encoding `indicatorVec : Finset (Fin n) → (Fin n → ℝ)` is injective. -/
theorem indicatorVec_injective {n : ℕ} : Function.Injective (indicatorVec (n := n)) := by
  intro S T h
  ext i
  have hi := congr_fun h i
  simp only [indicatorVec_apply] at hi
  by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> simp [hS, hT] at hi ⊢

/-- Disjoint union of finite subsets corresponds to addition of indicator vectors. -/
theorem indicatorVec_union_of_disjoint {n : ℕ} {S T : Finset (Fin n)} (h : Disjoint S T) :
    indicatorVec (S ∪ T) = indicatorVec S + indicatorVec T := by
  ext i
  simp only [indicatorVec_apply, Pi.add_apply, Finset.mem_union]
  by_cases hS : i ∈ S <;> by_cases hT : i ∈ T
  · exact False.elim (Finset.disjoint_left.mp h hS hT)
  · simp [hS, hT]
  · simp [hS, hT]
  · simp [hS, hT]

/-- Inserting an element `i ∉ S` adds `indicatorVec {i}` to `indicatorVec S`. -/
theorem indicatorVec_insert_of_notMem {n : ℕ} {i : Fin n} {S : Finset (Fin n)} (hi : i ∉ S) :
    indicatorVec (insert i S) = indicatorVec {i} + indicatorVec S := by
  rw [← Finset.singleton_union]
  exact indicatorVec_union_of_disjoint (Finset.disjoint_singleton_left.mpr hi)

/-- The coordinate sum of `indicatorVec S` equals the cardinality `#S`. -/
theorem sum_indicatorVec_eq_card {n : ℕ} (S : Finset (Fin n)) :
    ∑ i, indicatorVec S i = #S := by
  simp

/-- The singleton indicator vectors `{indicatorVec {i} | i : Fin n}` are `ℝ`-linearly
independent in `Fin n → ℝ`. -/
theorem linearIndependent_indicatorVec_singleton (n : ℕ) :
    LinearIndependent ℝ (fun i : Fin n ↦ indicatorVec ({i} : Finset (Fin n))) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hi := congr_fun hc i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
    indicatorVec_apply, Finset.mem_singleton, mul_ite, mul_one, mul_zero] at hi
  simpa using hi

/-- The set function `F(S) = f(1_S)` on `Finset (Fin n)` induced by a function
`f : (Fin n → ℝ) → ℝ`. -/
def setFunOf {n : ℕ} (f : (Fin n → ℝ) → ℝ) (S : Finset (Fin n)) : ℝ :=
  f (indicatorVec S)

lemma setFunOf_def {n : ℕ} (f : (Fin n → ℝ) → ℝ) :
    setFunOf f = fun S ↦ f (indicatorVec S) := rfl

@[simp, grind =]
lemma setFunOf_apply {n : ℕ} (f : (Fin n → ℝ) → ℝ) (S : Finset (Fin n)) :
    setFunOf f S = f (indicatorVec S) := rfl

/-- The `ℝ`-linear map sending `f : (Fin n → ℝ) → ℝ` to the induced set function `setFunOf f`. -/
def setFunOfLinearMap (n : ℕ) : ((Fin n → ℝ) → ℝ) →ₗ[ℝ] (Finset (Fin n) → ℝ) where
  toFun := setFunOf
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =]
lemma setFunOfLinearMap_apply (n : ℕ) (f : (Fin n → ℝ) → ℝ) :
    setFunOfLinearMap n f = setFunOf f := rfl

end IndicatorAndSetFun

/-! ### 2. Discriminantal Matroids and Arrangements -/

section DiscriminantalMatroids

/-- The discriminantal matroid `\mathcal{M}_{n,k}` on `Fin n`, defined as the uniform matroid
`Matroid.unif k n` of rank bound `k` on `Fin n`. -/
def discriminantalMatroid (n k : ℕ) : Matroid (Fin n) := Matroid.unif k n

lemma discriminantalMatroid_def (n k : ℕ) :
    discriminantalMatroid n k = Matroid.unif k n := rfl

@[simp]
lemma discriminantalMatroid_ground (n k : ℕ) :
    (discriminantalMatroid n k).E = Set.univ :=
  Matroid.unif_ground k n

/-- A set `I : Set (Fin n)` is independent in `discriminantalMatroid n k` if and only if
`I.encard ≤ k`. -/
theorem discriminantalMatroid_indep_iff {n k : ℕ} {I : Set (Fin n)} :
    (discriminantalMatroid n k).Indep I ↔ I.encard ≤ k :=
  Matroid.unif_indep_iff

/-- A `Finset` `I : Finset (Fin n)` is independent in `discriminantalMatroid n k` if and only if
`#I ≤ k`. -/
theorem discriminantalMatroid_finset_indep_iff {n k : ℕ} {I : Finset (Fin n)} :
    (discriminantalMatroid n k).Indep (I : Set (Fin n)) ↔ #I ≤ k := by
  rw [discriminantalMatroid_indep_iff, Set.encard_coe_eq_coe_finsetCard, Nat.cast_le]

/-- The circuits of `discriminantalMatroid n k` are precisely the `(k + 1)`-element subsets of
`Fin n`. -/
theorem discriminantalMatroid_isCircuit_iff {n k : ℕ} {C : Set (Fin n)} :
    (discriminantalMatroid n k).IsCircuit C ↔ C.encard = k + 1 :=
  Matroid.unif_isCircuit_iff

/-- A `Finset` `C : Finset (Fin n)` is a circuit of `discriminantalMatroid n k` if and only if
`#C = k + 1`. -/
theorem discriminantalMatroid_finset_isCircuit_iff {n k : ℕ} {C : Finset (Fin n)} :
    (discriminantalMatroid n k).IsCircuit (C : Set (Fin n)) ↔ #C = k + 1 := by
  rw [discriminantalMatroid_isCircuit_iff, Set.encard_coe_eq_coe_finsetCard,
    ← Nat.cast_one, ← Nat.cast_add, Nat.cast_inj]

/-- The natural-number rank of `discriminantalMatroid n k` equals `min n k`. -/
theorem discriminantalMatroid_rank_eq (n k : ℕ) :
    (discriminantalMatroid n k).rank = min n k :=
  Matroid.unif_rank_eq k n

/-- A set `D : Set (Fin n)` is dependent in `discriminantalMatroid n k` if and only if
`(k : ℕ∞) < D.encard`. -/
theorem discriminantalMatroid_dep_iff {n k : ℕ} {D : Set (Fin n)} :
    (discriminantalMatroid n k).Dep D ↔ (k : ℕ∞) < D.encard := by
  rw [Matroid.dep_iff, discriminantalMatroid_indep_iff, discriminantalMatroid_ground,
    and_iff_left (Set.subset_univ D), not_le]

/-- The linear matroid on `ι` associated with an indexed real hyperplane arrangement
`A : ι → ((Fin n → ℝ) →ₗ[ℝ] ℝ) × ℝ`, defined as the vector matroid of the linear parts
`fun i ↦ (A i).1` over `ℝ`. -/
noncomputable def arrangementMatroid {ι : Type*} {n : ℕ}
    (A : ι → ((Fin n → ℝ) →ₗ[ℝ] ℝ) × ℝ) : Matroid ι :=
  Matroid.vectorMatroid ℝ (fun i ↦ (A i).1) Set.univ

lemma arrangementMatroid_def {ι : Type*} {n : ℕ}
    (A : ι → ((Fin n → ℝ) →ₗ[ℝ] ℝ) × ℝ) :
    arrangementMatroid A = Matroid.vectorMatroid ℝ (fun i ↦ (A i).1) Set.univ := rfl

@[simp]
lemma arrangementMatroid_ground {ι : Type*} {n : ℕ}
    (A : ι → ((Fin n → ℝ) →ₗ[ℝ] ℝ) × ℝ) :
    (arrangementMatroid A).E = Set.univ := rfl

@[simp]
lemma arrangementMatroid_indep_iff {ι : Type*} {n : ℕ}
    (A : ι → ((Fin n → ℝ) →ₗ[ℝ] ℝ) × ℝ) (I : Set ι) :
    (arrangementMatroid A).Indep I ↔ LinearIndependent ℝ (fun i : I ↦ (A i).1) := by
  rw [arrangementMatroid_def, Matroid.vectorMatroid_indep_iff, and_iff_right (Set.subset_univ I)]

/-- Predicate asserting that every affine hyperplane `(f, c)` in `A` is central (`c = 0`). -/
def IsCentralArrangement {ι : Type*} {n : ℕ}
    (A : ι → ((Fin n → ℝ) →ₗ[ℝ] ℝ) × ℝ) : Prop :=
  ∀ i, (A i).2 = 0

lemma isCentralArrangement_def {ι : Type*} {n : ℕ}
    (A : ι → ((Fin n → ℝ) →ₗ[ℝ] ℝ) × ℝ) :
    IsCentralArrangement A ↔ ∀ i, (A i).2 = 0 := Iff.rfl

@[simp, grind =]
theorem isCentralArrangement_iff {ι : Type*} {n : ℕ}
    (A : ι → ((Fin n → ℝ) →ₗ[ℝ] ℝ) × ℝ) :
    IsCentralArrangement A ↔ ∀ i, (A i).2 = 0 := Iff.rfl

/-- Predicate asserting that `A` is a central hyperplane arrangement on `Fin n` whose associated
linear matroid coincides with `discriminantalMatroid n k`. -/
def IsDiscriminantalArrangement (n k : ℕ)
    (A : Fin n → ((Fin n → ℝ) →ₗ[ℝ] ℝ) × ℝ) : Prop :=
  IsCentralArrangement A ∧ arrangementMatroid A = discriminantalMatroid n k

lemma isDiscriminantalArrangement_def (n k : ℕ)
    (A : Fin n → ((Fin n → ℝ) →ₗ[ℝ] ℝ) × ℝ) :
    IsDiscriminantalArrangement n k A ↔
      IsCentralArrangement A ∧ arrangementMatroid A = discriminantalMatroid n k := Iff.rfl

@[simp, grind =]
theorem isDiscriminantalArrangement_iff (n k : ℕ)
    (A : Fin n → ((Fin n → ℝ) →ₗ[ℝ] ℝ) × ℝ) :
    IsDiscriminantalArrangement n k A ↔
      IsCentralArrangement A ∧ arrangementMatroid A = discriminantalMatroid n k := Iff.rfl

private lemma linearIndependent_pair_of_det_ne_zero
    (A : Fin 3 → ((Fin 3 → ℝ) →ₗ[ℝ] ℝ) × ℝ) {a b : Fin 3} (hab : a ≠ b)
    (v₁ v₂ : Fin 3 → ℝ)
    (hdet : (A a).1 v₁ * (A b).1 v₂ - (A a).1 v₂ * (A b).1 v₁ ≠ 0) :
    LinearIndependent ℝ (fun i : ({a, b} : Set (Fin 3)) ↦ (A i).1) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hmem : ∀ i : ({a, b} : Set (Fin 3)), i = ⟨a, by simp⟩ ∨ i = ⟨b, by simp⟩ := by
    rintro ⟨x, hx⟩
    rcases hx with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  have heval : ∀ v : Fin 3 → ℝ,
      c ⟨a, by simp⟩ * (A a).1 v + c ⟨b, by simp⟩ * (A b).1 v = 0 := by
    intro v
    have hv := LinearMap.congr_fun hc v
    simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      LinearMap.zero_apply] at hv
    have huniv : (Finset.univ : Finset ({a, b} : Set (Fin 3))) =
        {⟨a, by simp⟩, ⟨b, by simp⟩} := by
      ext i; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      exact hmem i
    have hne : (⟨a, by simp⟩ : ({a, b} : Set (Fin 3))) ≠ ⟨b, by simp⟩ :=
      fun h ↦ hab (congr_arg Subtype.val h)
    rw [huniv, Finset.sum_pair hne] at hv
    exact hv
  have hv1 := heval v₁
  have hv2 := heval v₂
  have hca : c ⟨a, by simp⟩ * ((A a).1 v₁ * (A b).1 v₂ - (A a).1 v₂ * (A b).1 v₁) = 0 := by
    calc
      _ = (A b).1 v₂ * (c ⟨a, by simp⟩ * (A a).1 v₁ + c ⟨b, by simp⟩ * (A b).1 v₁) -
            (A b).1 v₁ * (c ⟨a, by simp⟩ * (A a).1 v₂ + c ⟨b, by simp⟩ * (A b).1 v₂) := by ring
      _ = 0 := by rw [hv1, hv2]; ring
  have hcb : c ⟨b, by simp⟩ * ((A a).1 v₁ * (A b).1 v₂ - (A a).1 v₂ * (A b).1 v₁) = 0 := by
    calc
      _ = (A a).1 v₁ * (c ⟨a, by simp⟩ * (A a).1 v₂ + c ⟨b, by simp⟩ * (A b).1 v₂) -
            (A a).1 v₂ * (c ⟨a, by simp⟩ * (A a).1 v₁ + c ⟨b, by simp⟩ * (A b).1 v₁) := by ring
      _ = 0 := by rw [hv1, hv2]; ring
  have ha0 : c ⟨a, by simp⟩ = 0 := (mul_eq_zero.mp hca).resolve_right hdet
  have hb0 : c ⟨b, by simp⟩ = 0 := (mul_eq_zero.mp hcb).resolve_right hdet
  intro i
  rcases hmem i with rfl | rfl <;> assumption

private lemma arrangementMatroid_finThree_eq_unifTwoThree
    (A : Fin 3 → ((Fin 3 → ℝ) →ₗ[ℝ] ℝ) × ℝ)
    (h01 : LinearIndependent ℝ (fun i : ({0, 1} : Set (Fin 3)) ↦ (A i).1))
    (h02 : LinearIndependent ℝ (fun i : ({0, 2} : Set (Fin 3)) ↦ (A i).1))
    (h12 : LinearIndependent ℝ (fun i : ({1, 2} : Set (Fin 3)) ↦ (A i).1))
    (huniv : ¬ LinearIndependent ℝ (fun i : (Set.univ : Set (Fin 3)) ↦ (A i).1)) :
    arrangementMatroid A = discriminantalMatroid 3 2 := by
  refine Matroid.ext_indep rfl fun I _ ↦ ?_
  rw [arrangementMatroid_indep_iff, discriminantalMatroid_indep_iff]
  have hle_of_pair : ∀ {a b : Fin 3} (hsub : I ⊆ {a, b}),
      LinearIndependent ℝ (fun i : ({a, b} : Set (Fin 3)) ↦ (A i).1) →
      (LinearIndependent ℝ (fun i : I ↦ (A i).1) ↔ I.encard ≤ 2) := by
    intro a b hsub hpair
    refine iff_of_true ?_ ?_
    · exact hpair.comp (Set.inclusion hsub) (Set.inclusion_injective hsub)
    · have hpair_le : ({a, b} : Set (Fin 3)).encard ≤ 2 := by
        calc
          ({a, b} : Set (Fin 3)).encard ≤ ({b} : Set (Fin 3)).encard + 1 :=
            Set.encard_insert_le {b} a
          _ = 2 := by rw [Set.encard_singleton]; norm_num
      exact (Set.encard_mono hsub).trans hpair_le
  by_cases h2 : (2 : Fin 3) ∉ I
  · exact hle_of_pair (fun x hx ↦ by fin_cases x <;> simp [h2] at hx ⊢) h01
  · by_cases h1 : (1 : Fin 3) ∉ I
    · exact hle_of_pair (fun x hx ↦ by fin_cases x <;> simp [h1] at hx ⊢) h02
    · by_cases h0 : (0 : Fin 3) ∉ I
      · exact hle_of_pair (fun x hx ↦ by fin_cases x <;> simp [h0] at hx ⊢) h12
      · have hIuniv : I = Set.univ := by
          ext x; fin_cases x <;> simp [not_not.mp h0, not_not.mp h1, not_not.mp h2]
        subst hIuniv
        refine iff_of_false huniv ?_
        rw [Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
        decide

/-- The three-hyperplane central braid arrangement in `ℝ³`, indexed by `Fin 3` with defining
forms `x₀ - x₁`, `x₀ - x₂`, and `x₁ - x₂`. -/
def braidThreeArr : Fin 3 → ((Fin 3 → ℝ) →ₗ[ℝ] ℝ) × ℝ
  | 0 => (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0 -
      LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1, 0)
  | 1 => (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0 -
      LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2, 0)
  | 2 => (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1 -
      LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2, 0)

@[simp]
lemma eval_braidThreeArr_zero (x : Fin 3 → ℝ) :
    HyperplaneArrangement.eval (braidThreeArr 0) x = x 0 - x 1 := by
  simp [braidThreeArr, HyperplaneArrangement.eval_def]

@[simp]
lemma eval_braidThreeArr_one (x : Fin 3 → ℝ) :
    HyperplaneArrangement.eval (braidThreeArr 1) x = x 0 - x 2 := by
  simp [braidThreeArr, HyperplaneArrangement.eval_def]

@[simp]
lemma eval_braidThreeArr_two (x : Fin 3 → ℝ) :
    HyperplaneArrangement.eval (braidThreeArr 2) x = x 1 - x 2 := by
  simp [braidThreeArr, HyperplaneArrangement.eval_def]

/-- Every hyperplane in `braidThreeArr` has nonzero linear part. -/
theorem braidThreeArr_proper : ∀ i : Fin 3, (braidThreeArr i).1 ≠ 0 := by
  intro i h0
  have h1 := congrArg (fun f : (Fin 3 → ℝ) →ₗ[ℝ] ℝ ↦ f ![1, 0, -1]) h0
  fin_cases i <;> simp [braidThreeArr] at h1

/-- `braidThreeArr` is a discriminantal arrangement `A(3, 2)`. -/
theorem isDiscriminantalArrangement_braidThreeArr :
    IsDiscriminantalArrangement 3 2 braidThreeArr := by
  refine ⟨fun i ↦ by fin_cases i <;> rfl, ?_⟩
  refine arrangementMatroid_finThree_eq_unifTwoThree braidThreeArr ?_ ?_ ?_ ?_
  · refine linearIndependent_pair_of_det_ne_zero braidThreeArr (by decide)
      ![1, 0, 0] ![0, 0, 1] ?_
    simp [braidThreeArr]
  · refine linearIndependent_pair_of_det_ne_zero braidThreeArr (by decide)
      ![1, 0, 0] ![0, 1, 0] ?_
    simp [braidThreeArr]
  · refine linearIndependent_pair_of_det_ne_zero braidThreeArr (by decide)
      ![0, 1, 0] ![1, 0, 0] ?_
    simp [braidThreeArr]
  · intro hli
    let c : ↥(Set.univ : Set (Fin 3)) → ℝ := fun i ↦ ![1, -1, 1] i.1
    have hc : ∑ i : ↥(Set.univ : Set (Fin 3)), c i • (braidThreeArr i).1 = 0 := by
      refine LinearMap.ext fun x ↦ ?_
      rw [LinearMap.sum_apply, Fintype.sum_equiv (Equiv.Set.univ (Fin 3)) _
        (fun i : Fin 3 ↦ ![1, -1, 1] i * (braidThreeArr i).1 x)
        (fun i ↦ by simp [c]), Fin.sum_univ_three]
      simp [braidThreeArr]
    have hz := (Fintype.linearIndependent_iff.mp hli c hc) ⟨0, Set.mem_univ 0⟩
    norm_num [c] at hz

/-- Two points in `ℝ³` have the same `braidThreeArr` sign vector if and only if they induce the
same strict coordinate order on `Fin 3`. -/
theorem signVector_braidThreeArr_eq_iff (x y : Fin 3 → ℝ) :
    HyperplaneArrangement.signVector braidThreeArr x =
        HyperplaneArrangement.signVector braidThreeArr y ↔
      ∀ i j : Fin 3, (x i < x j ↔ y i < y j) := by
  constructor
  · intro h i j
    have h0 : SignType.sign (x 0 - x 1) = SignType.sign (y 0 - y 1) := by
      simpa [HyperplaneArrangement.signVector_apply] using congr_fun h 0
    have h1 : SignType.sign (x 0 - x 2) = SignType.sign (y 0 - y 2) := by
      simpa [HyperplaneArrangement.signVector_apply] using congr_fun h 1
    have h2 : SignType.sign (x 1 - x 2) = SignType.sign (y 1 - y 2) := by
      simpa [HyperplaneArrangement.signVector_apply] using congr_fun h 2
    have hlt01 : x 0 < x 1 ↔ y 0 < y 1 := by
      rw [← sub_neg, ← sign_eq_neg_one_iff, h0, sign_eq_neg_one_iff, sub_neg]
    have hlt10 : x 1 < x 0 ↔ y 1 < y 0 := by
      rw [← sub_pos, ← sign_eq_one_iff, h0, sign_eq_one_iff, sub_pos]
    have hlt02 : x 0 < x 2 ↔ y 0 < y 2 := by
      rw [← sub_neg, ← sign_eq_neg_one_iff, h1, sign_eq_neg_one_iff, sub_neg]
    have hlt20 : x 2 < x 0 ↔ y 2 < y 0 := by
      rw [← sub_pos, ← sign_eq_one_iff, h1, sign_eq_one_iff, sub_pos]
    have hlt12 : x 1 < x 2 ↔ y 1 < y 2 := by
      rw [← sub_neg, ← sign_eq_neg_one_iff, h2, sign_eq_neg_one_iff, sub_neg]
    have hlt21 : x 2 < x 1 ↔ y 2 < y 1 := by
      rw [← sub_pos, ← sign_eq_one_iff, h2, sign_eq_one_iff, sub_pos]
    fin_cases i <;> fin_cases j <;> simp [hlt01, hlt10, hlt02, hlt20, hlt12, hlt21]
  · intro h
    funext i
    fin_cases i <;>
      simp [HyperplaneArrangement.signVector_apply, sign_apply,
        h 0 1, h 1 0, h 0 2, h 2 0, h 1 2, h 2 1]

/-- A non-braid central hyperplane arrangement in `ℝ³` with defining forms `x₀`, `x₁`, and
`x₀ + x₁`, providing an independent witness of a discriminantal arrangement `A(3, 2)`. -/
def coordPlusSumArr : Fin 3 → ((Fin 3 → ℝ) →ₗ[ℝ] ℝ) × ℝ
  | 0 => (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0, 0)
  | 1 => (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1, 0)
  | 2 => (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0 +
      LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1, 0)

@[simp]
lemma eval_coordPlusSumArr_zero (x : Fin 3 → ℝ) :
    HyperplaneArrangement.eval (coordPlusSumArr 0) x = x 0 := by
  simp [coordPlusSumArr, HyperplaneArrangement.eval_def]

@[simp]
lemma eval_coordPlusSumArr_one (x : Fin 3 → ℝ) :
    HyperplaneArrangement.eval (coordPlusSumArr 1) x = x 1 := by
  simp [coordPlusSumArr, HyperplaneArrangement.eval_def]

@[simp]
lemma eval_coordPlusSumArr_two (x : Fin 3 → ℝ) :
    HyperplaneArrangement.eval (coordPlusSumArr 2) x = x 0 + x 1 := by
  simp [coordPlusSumArr, HyperplaneArrangement.eval_def]

/-- Every hyperplane in `coordPlusSumArr` has nonzero linear part. -/
theorem coordPlusSumArr_proper : ∀ i : Fin 3, (coordPlusSumArr i).1 ≠ 0 := by
  intro i h0
  have h1 := congrArg (fun f : (Fin 3 → ℝ) →ₗ[ℝ] ℝ ↦ f ![1, 1, 0]) h0
  fin_cases i <;> simp [coordPlusSumArr] at h1

/-- `coordPlusSumArr` is a discriminantal arrangement `A(3, 2)`. -/
theorem isDiscriminantalArrangement_coordPlusSumArr :
    IsDiscriminantalArrangement 3 2 coordPlusSumArr := by
  refine ⟨fun i ↦ by fin_cases i <;> rfl, ?_⟩
  refine arrangementMatroid_finThree_eq_unifTwoThree coordPlusSumArr ?_ ?_ ?_ ?_
  · refine linearIndependent_pair_of_det_ne_zero coordPlusSumArr (by decide)
      ![1, 0, 0] ![0, 1, 0] ?_
    simp [coordPlusSumArr]
  · refine linearIndependent_pair_of_det_ne_zero coordPlusSumArr (by decide)
      ![1, 0, 0] ![0, 1, 0] ?_
    simp [coordPlusSumArr]
  · refine linearIndependent_pair_of_det_ne_zero coordPlusSumArr (by decide)
      ![0, 1, 0] ![1, 0, 0] ?_
    simp [coordPlusSumArr]
  · intro hli
    let c : ↥(Set.univ : Set (Fin 3)) → ℝ := fun i ↦ ![1, 1, -1] i.1
    have hc : ∑ i : ↥(Set.univ : Set (Fin 3)), c i • (coordPlusSumArr i).1 = 0 := by
      refine LinearMap.ext fun x ↦ ?_
      rw [LinearMap.sum_apply, Fintype.sum_equiv (Equiv.Set.univ (Fin 3)) _
        (fun i : Fin 3 ↦ ![1, 1, -1] i * (coordPlusSumArr i).1 x)
        (fun i ↦ by simp [c]), Fin.sum_univ_three]
      simp [coordPlusSumArr]
    have hz := (Fintype.linearIndependent_iff.mp hli c hc) ⟨0, Set.mem_univ 0⟩
    norm_num [c] at hz

end DiscriminantalMatroids

end Papers.arxiv_2604_02480

end
