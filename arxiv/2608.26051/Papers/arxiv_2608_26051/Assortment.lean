module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bradley Sturt, "The Value of Human
   Expertise", arXiv:2608.26051, https://arxiv.org/abs/2608.26051. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_26051.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Geometry.Convex.ConvexSpace.Defs

import Papers.arxiv_2608_26051.Theory
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import Mathlib.Tactic.FinCases

/-!
# Identifiability in Data-Driven Assortment Optimization

Formalization of the nonparametric random utility maximization (RUM) assortment optimization
framework and the four-product data-driven identifiability case study from Bradley Sturt,
*The Value of Human Expertise* (`arXiv:2608.26051`, §4.1–§4.3 and Appendix D).

## Main declarations

* **General nonparametric RUM assortment optimization (§4.1, Appendix D)**:
  `Papers.arxiv_2608_26051.assortments`, `Papers.arxiv_2608_26051.choiceProbOfWeights`,
  `Papers.arxiv_2608_26051.rumModels`, `Papers.arxiv_2608_26051.isCompact_rumModels`,
  `Papers.arxiv_2608_26051.convex_rumModels`, `Papers.arxiv_2608_26051.rumModels_mem_Icc`,
  `Papers.arxiv_2608_26051.rumModels_sum_eq_one`, `Papers.arxiv_2608_26051.assortmentRev`,
  `Papers.arxiv_2608_26051.assortmentRev_le_of_forall_le`,
  `Papers.arxiv_2608_26051.assortmentRev_le_insert_of_isMax`,
  `Papers.arxiv_2608_26051.worstCaseVal_assortmentRev_le_insert`,
  `Papers.arxiv_2608_26051.nominalCurveVal_assortmentRev_le_insert`.
* **Four-product retail case study and nominal curves (§4.1–§4.3, Appendix D)**:
  `Papers.arxiv_2608_26051.storeRevenues`, `Papers.arxiv_2608_26051.pastAssortment1`,
  `Papers.arxiv_2608_26051.pastAssortment2`, `Papers.arxiv_2608_26051.newAssortment`,
  `Papers.arxiv_2608_26051.storeDataUncertaintySet`,
  `Papers.arxiv_2608_26051.storeData_assumptions`,
  `Papers.arxiv_2608_26051.nominalCurveVal_pastAssortment1`,
  `Papers.arxiv_2608_26051.nominalCurveVal_pastAssortment2`,
  `Papers.arxiv_2608_26051.worstCaseVal_storeData_le_twenty_one`,
  `Papers.arxiv_2608_26051.not_exists_assortment_identifiable`,
  `Papers.arxiv_2608_26051.robustVal_storeData`,
  `Papers.arxiv_2608_26051.exists_cell_weight_bounds`,
  `Papers.arxiv_2608_26051.minmaxVal_storeData`, `Papers.arxiv_2608_26051.etaLower_storeData`,
  `Papers.arxiv_2608_26051.valueOfHumanExpertise_storeData`,
  `Papers.arxiv_2608_26051.nominalCurveVal_newAssortment`,
  `Papers.arxiv_2608_26051.isMaxOn_newAssortment_of_le`,
  `Papers.arxiv_2608_26051.reducedRobustVal_storeData_of_le`,
  `Papers.arxiv_2608_26051.isMaxOn_pastAssortment2_of_ge`,
  `Papers.arxiv_2608_26051.reducedRobustVal_storeData_of_ge`.

## Source correspondence

* `sections/casestudy_assortment.tex`:
  `\label{sec:assortment:setting}`, `\label{sec:assortment:results}`.
* `sections/appx_assortment_extra.tex`:
  `\label{appx:assortment_extra}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_26051

/-! ### General nonparametric RUM assortment optimization -/

section GeneralRUM

/-- Discrete topology on finite subsets `Finset α`, equipping finite assortment spaces with
their discrete compact topology. -/
scoped instance instTopologicalSpaceFinset (α : Type*) : TopologicalSpace (Finset α) := ⊥

/-- Discrete-topology witness for `Finset α`. -/
scoped instance instDiscreteTopologyFinset (α : Type*) : DiscreteTopology (Finset α) := ⟨rfl⟩

/-- Collection of feasible assortments over `n` products and the no-purchase option `0`:
all subsets `S ⊆ {0, …, n}` containing `0`. -/
def assortments (n : ℕ) : Set (Finset (Fin (n + 1))) := {S | (0 : Fin (n + 1)) ∈ S}

theorem assortments_def (n : ℕ) : assortments n = {S | (0 : Fin (n + 1)) ∈ S} := by rfl

@[simp, grind =]
theorem mem_assortments_iff {n : ℕ} {S : Finset (Fin (n + 1))} :
    S ∈ assortments n ↔ (0 : Fin (n + 1)) ∈ S := by rfl

/-- Every feasible assortment in `assortments n` is nonempty since it contains `0`. -/
theorem nonempty_of_mem_assortments {n : ℕ} {S : Finset (Fin (n + 1))} (hS : S ∈ assortments n) :
    S.Nonempty := ⟨0, mem_assortments_iff.mp hS⟩

/-- Inserting any product `k` into a feasible assortment preserves membership in `assortments n`. -/
theorem insert_mem_assortments {n : ℕ} {S : Finset (Fin (n + 1))} (hS : S ∈ assortments n)
    (k : Fin (n + 1)) : insert k S ∈ assortments n :=
  mem_assortments_iff.mpr (Finset.mem_insert_of_mem (mem_assortments_iff.mp hS))

/-- `assortments n` is nonempty, witnessed by `{0}`. -/
theorem assortments_nonempty (n : ℕ) : (assortments n).Nonempty :=
  ⟨{0}, mem_assortments_iff.mpr (Finset.mem_singleton_self 0)⟩

/-- `assortments n` is finite. -/
theorem assortments_finite (n : ℕ) : (assortments n).Finite := Set.toFinite (assortments n)

/-- `assortments n` is compact in the discrete topology on `Finset (Fin (n + 1))`. -/
theorem isCompact_assortments (n : ℕ) : IsCompact (assortments n) :=
  (assortments_finite n).isCompact

/-- Discrete choice probability table induced by a weight vector `w` over preference rankings
`σ : Equiv.Perm (Fin (n + 1))`, where ranking `σ` selects the unique item `i ∈ S` maximizing
`σ i`. -/
def choiceProbOfWeights {n : ℕ} (w : Equiv.Perm (Fin (n + 1)) → ℝ)
    (S : Finset (Fin (n + 1))) (i : Fin (n + 1)) : ℝ :=
  if i ∈ S then ∑ σ : Equiv.Perm (Fin (n + 1)), (if ∀ j ∈ S, σ j ≤ σ i then w σ else 0) else 0

theorem choiceProbOfWeights_def {n : ℕ} (w : Equiv.Perm (Fin (n + 1)) → ℝ) :
    choiceProbOfWeights w = fun S i ↦
      if i ∈ S then ∑ σ : Equiv.Perm (Fin (n + 1)), (if ∀ j ∈ S, σ j ≤ σ i then w σ else 0)
      else 0 := by rfl

@[simp, grind =]
theorem choiceProbOfWeights_apply {n : ℕ} (w : Equiv.Perm (Fin (n + 1)) → ℝ)
    (S : Finset (Fin (n + 1))) (i : Fin (n + 1)) :
    choiceProbOfWeights w S i =
      if i ∈ S then ∑ σ : Equiv.Perm (Fin (n + 1)), (if ∀ j ∈ S, σ j ≤ σ i then w σ else 0)
      else 0 := by rfl

/-- Class of all random utility maximization (RUM) discrete choice models on `Fin (n + 1)`,
parametrized by probability weight distributions in `Convexity.StdSimplex ℝ` over
preference rankings `Equiv.Perm (Fin (n + 1))`. -/
def rumModels (n : ℕ) : Set (Finset (Fin (n + 1)) → Fin (n + 1) → ℝ) :=
  Set.range fun w : Convexity.StdSimplex ℝ (Equiv.Perm (Fin (n + 1))) ↦
    choiceProbOfWeights w.weights

theorem rumModels_def (n : ℕ) :
    rumModels n =
      Set.range fun w : Convexity.StdSimplex ℝ (Equiv.Perm (Fin (n + 1))) ↦
        choiceProbOfWeights w.weights := by rfl

@[simp, grind =]
theorem mem_rumModels_iff {n : ℕ} {P : Finset (Fin (n + 1)) → Fin (n + 1) → ℝ} :
    P ∈ rumModels n ↔
      ∃ w : Convexity.StdSimplex ℝ (Equiv.Perm (Fin (n + 1))),
        choiceProbOfWeights w.weights = P := by rfl

private def topChoice {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) (S : Finset (Fin (n + 1)))
    (hS : S.Nonempty) : Fin (n + 1) := σ.symm ((S.image σ).max' (hS.image σ))

private lemma topChoice_mem {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) {S : Finset (Fin (n + 1))}
    (hS : S.Nonempty) : topChoice σ S hS ∈ S := by
  obtain ⟨j, hjS, hj_eq⟩ := Finset.mem_image.mp ((S.image σ).max'_mem (hS.image σ))
  have hsymm : topChoice σ S hS = j := by dsimp [topChoice]; rw [← hj_eq, σ.symm_apply_apply]
  exact hsymm ▸ hjS

private lemma le_apply_topChoice {n : ℕ} (σ : Equiv.Perm (Fin (n + 1)))
    {S : Finset (Fin (n + 1))} (hS : S.Nonempty) {j : Fin (n + 1)} (hj : j ∈ S) :
    σ j ≤ σ (topChoice σ S hS) := by
  dsimp [topChoice]; rw [σ.apply_symm_apply]
  exact (S.image σ).le_max' (σ j) (Finset.mem_image_of_mem σ hj)

private lemma forall_le_iff_eq_topChoice {n : ℕ} (σ : Equiv.Perm (Fin (n + 1)))
    {S : Finset (Fin (n + 1))} (hS : S.Nonempty) {i : Fin (n + 1)} (hi : i ∈ S) :
    (∀ j ∈ S, σ j ≤ σ i) ↔ i = topChoice σ S hS :=
  ⟨fun hle ↦ σ.injective (le_antisymm (le_apply_topChoice σ hS hi) (hle _ (topChoice_mem σ hS))),
   fun h ↦ h ▸ fun _ hj ↦ le_apply_topChoice σ hS hj⟩

private lemma topChoice_ne_of_le {n : ℕ} {σ : Equiv.Perm (Fin (n + 1))}
    {S : Finset (Fin (n + 1))} (hS : S.Nonempty) {i j : Fin (n + 1)}
    (hj : j ∈ S) (hij : i ≠ j) (hle : σ i ≤ σ j) : topChoice σ S hS ≠ i := fun h ↦
  hij (σ.injective (le_antisymm hle (h ▸ le_apply_topChoice σ hS hj)))

private lemma sum_mul_choiceProbOfWeights {n : ℕ} (g : Fin (n + 1) → ℝ)
    (w : Equiv.Perm (Fin (n + 1)) → ℝ) {S : Finset (Fin (n + 1))} (hS : S.Nonempty) :
    ∑ i ∈ S, g i * choiceProbOfWeights w S i =
      ∑ σ : Equiv.Perm (Fin (n + 1)), w σ * g (topChoice σ S hS) := by
  have hterm : ∀ i ∈ S, g i * choiceProbOfWeights w S i =
      ∑ σ : Equiv.Perm (Fin (n + 1)), if i = topChoice σ S hS then w σ * g i else 0 := fun i hi ↦ by
    rw [choiceProbOfWeights_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hi h), Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp only [forall_le_iff_eq_topChoice σ hS hi]; split_ifs <;> ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Finset.sum_ite_eq' S (topChoice σ S hS) (fun i ↦ w σ * g i),
    ite_eq_left_iff.mpr (fun h ↦ absurd (topChoice_mem σ hS) h)]

/-- Additivity of `choiceProbOfWeights` in the ranking weight vector. -/
theorem choiceProbOfWeights_add {n : ℕ} (w₁ w₂ : Equiv.Perm (Fin (n + 1)) → ℝ) :
    choiceProbOfWeights (w₁ + w₂) = choiceProbOfWeights w₁ + choiceProbOfWeights w₂ := by
  ext S i; simp only [choiceProbOfWeights_apply, Pi.add_apply]
  split_ifs
  · rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun _ _ ↦ ?_; split_ifs <;> ring
  · ring

/-- Scalar homogeneity of `choiceProbOfWeights` in the ranking weight vector. -/
theorem choiceProbOfWeights_smul {n : ℕ} (c : ℝ) (w : Equiv.Perm (Fin (n + 1)) → ℝ) :
    choiceProbOfWeights (c • w) = c • choiceProbOfWeights w := by
  ext S i; simp only [choiceProbOfWeights_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs
  · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_; split_ifs <;> ring
  · ring

/-- Continuity of the linear map `choiceProbOfWeights`. -/
theorem continuous_choiceProbOfWeights (n : ℕ) :
    Continuous (choiceProbOfWeights (n := n)) := by
  refine continuous_pi fun S ↦ continuous_pi fun i ↦ ?_
  by_cases hi : i ∈ S
  · have hfun : (fun w ↦ choiceProbOfWeights w S i) = fun w : Equiv.Perm (Fin (n + 1)) → ℝ ↦
        ∑ σ : Equiv.Perm (Fin (n + 1)), (if ∀ j ∈ S, σ j ≤ σ i then (1 : ℝ) else 0) * w σ := by
      ext w; simp only [choiceProbOfWeights_apply, hi, ↓reduceIte]
      exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
    rw [hfun]; fun_prop
  · have hfun : (fun w ↦ choiceProbOfWeights w S i) = fun _ ↦ (0 : ℝ) := by ext w; simp [hi]
    rw [hfun]; exact continuous_const

/-- `rumModels n` is nonempty. -/
theorem rumModels_nonempty (n : ℕ) : (rumModels n).Nonempty := by
  rw [rumModels_def]; exact Set.range_nonempty _

/-- `rumModels n` is compact. -/
theorem isCompact_rumModels (n : ℕ) : IsCompact (rumModels n) := by
  rw [rumModels_def]
  refine isCompact_range ((continuous_choiceProbOfWeights n).comp (continuous_pi fun σ ↦ ?_))
  exact Convexity.StdSimplex.continuous_weights_apply ℝ σ

/-- `rumModels n` is convex over `ℝ`. -/
theorem convex_rumModels (n : ℕ) : Convex ℝ (rumModels n) := by
  intro P₁ hP₁ P₂ hP₂ a b ha hb hab
  rcases mem_rumModels_iff.mp hP₁ with ⟨w₁, rfl⟩
  rcases mem_rumModels_iff.mp hP₂ with ⟨w₂, rfl⟩
  refine mem_rumModels_iff.mpr ⟨Convexity.convexCombPair a b ha hb hab w₁ w₂, ?_⟩
  have hw : ((Convexity.convexCombPair a b ha hb hab w₁ w₂).weights :
      Equiv.Perm (Fin (n + 1)) → ℝ) = a • (w₁.weights : Equiv.Perm (Fin (n + 1)) → ℝ) +
        b • (w₂.weights : Equiv.Perm (Fin (n + 1)) → ℝ) := by
    ext σ; simp [Convexity.StdSimplex.weights_convexCombPair]
  rw [hw, choiceProbOfWeights_add, choiceProbOfWeights_smul, choiceProbOfWeights_smul]

/-- Any RUM choice model assigns zero choice probability to items outside the offered assortment. -/
theorem rumModels_apply_notMem {n : ℕ} {P : Finset (Fin (n + 1)) → Fin (n + 1) → ℝ}
    (hP : P ∈ rumModels n) {S : Finset (Fin (n + 1))} {i : Fin (n + 1)} (hi : i ∉ S) :
    P S i = 0 := by rcases mem_rumModels_iff.mp hP with ⟨w, rfl⟩; simp [hi]

/-- Choice probabilities of any RUM model sum to `1` over any nonempty assortment `S`. -/
theorem rumModels_sum_eq_one {n : ℕ} {P : Finset (Fin (n + 1)) → Fin (n + 1) → ℝ}
    (hP : P ∈ rumModels n) {S : Finset (Fin (n + 1))} (hS : S.Nonempty) :
    ∑ i ∈ S, P S i = 1 := by
  rcases mem_rumModels_iff.mp hP with ⟨w, rfl⟩
  have hsum := sum_mul_choiceProbOfWeights (fun _ ↦ (1 : ℝ)) w.weights hS
  simp only [one_mul, mul_one] at hsum
  exact hsum.trans w.total_of_fintype

/-- Every entry `P S i` of a RUM choice model lies in `[0, 1]`. -/
theorem rumModels_mem_Icc {n : ℕ} {P : Finset (Fin (n + 1)) → Fin (n + 1) → ℝ}
    (hP : P ∈ rumModels n) (S : Finset (Fin (n + 1))) (i : Fin (n + 1)) :
    P S i ∈ Set.Icc 0 1 := by
  rcases mem_rumModels_iff.mp hP with ⟨w, rfl⟩
  by_cases hi : i ∈ S
  · have hnonneg : ∀ j ∈ S, 0 ≤ choiceProbOfWeights w.weights S j := fun j hj ↦ by
      rw [choiceProbOfWeights_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hj h)]
      exact Finset.sum_nonneg fun σ _ ↦ by split_ifs; exacts [w.weights_nonneg σ, le_rfl]
    exact ⟨hnonneg i hi, rumModels_sum_eq_one (mem_rumModels_iff.mpr ⟨w, rfl⟩) ⟨i, hi⟩ ▸
      Finset.single_le_sum hnonneg hi⟩
  · simp [hi]

/-- Expected revenue of offering assortment `S` under unit product revenues `r` and discrete
choice model `P`. -/
def assortmentRev {n : ℕ} (r : Fin (n + 1) → ℝ) (S : Finset (Fin (n + 1)))
    (P : Finset (Fin (n + 1)) → Fin (n + 1) → ℝ) : ℝ := ∑ i ∈ S, r i * P S i

theorem assortmentRev_def {n : ℕ} (r : Fin (n + 1) → ℝ) (S : Finset (Fin (n + 1)))
    (P : Finset (Fin (n + 1)) → Fin (n + 1) → ℝ) :
    assortmentRev r S P = ∑ i ∈ S, r i * P S i := by rfl

/-- Additivity of `assortmentRev r S` in the choice model `P`. -/
theorem assortmentRev_add {n : ℕ} (r : Fin (n + 1) → ℝ) (S : Finset (Fin (n + 1)))
    (P₁ P₂ : Finset (Fin (n + 1)) → Fin (n + 1) → ℝ) :
    assortmentRev r S (P₁ + P₂) = assortmentRev r S P₁ + assortmentRev r S P₂ := by
  simp only [assortmentRev_def, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Scalar homogeneity of `assortmentRev r S` in the choice model `P`. -/
theorem assortmentRev_smul {n : ℕ} (r : Fin (n + 1) → ℝ) (S : Finset (Fin (n + 1)))
    (c : ℝ) (P : Finset (Fin (n + 1)) → Fin (n + 1) → ℝ) :
    assortmentRev r S (c • P) = c * assortmentRev r S P := by
  rw [assortmentRev_def, assortmentRev_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring

/-- Continuity of `P ↦ assortmentRev r S P`. -/
theorem continuous_assortmentRev {n : ℕ} (r : Fin (n + 1) → ℝ) (S : Finset (Fin (n + 1))) :
    Continuous (assortmentRev r S) := by
  have hfun : assortmentRev r S = fun P ↦ ∑ i ∈ S, r i * P S i := by ext P; rfl
  rw [hfun]; fun_prop

/-- Convexity of `P ↦ assortmentRev r S P` on any convex set `U` of choice models. -/
theorem convexOn_assortmentRev {n : ℕ} (r : Fin (n + 1) → ℝ) (S : Finset (Fin (n + 1)))
    {U : Set (Finset (Fin (n + 1)) → Fin (n + 1) → ℝ)} (hU : Convex ℝ U) :
    ConvexOn ℝ U (assortmentRev r S) :=
  ⟨hU, fun _ _ _ _ _ _ _ _ _ ↦ by simp only [assortmentRev_add, assortmentRev_smul, smul_eq_mul,
    le_refl]⟩

/-- Nonnegativity of `assortmentRev r S P` when product revenues are nonnegative and `P` is RUM. -/
theorem assortmentRev_nonneg {n : ℕ} {r : Fin (n + 1) → ℝ} (hr : ∀ i, 0 ≤ r i)
    {S : Finset (Fin (n + 1))} {P : Finset (Fin (n + 1)) → Fin (n + 1) → ℝ}
    (hP : P ∈ rumModels n) : 0 ≤ assortmentRev r S P := by
  rw [assortmentRev_def]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hr i) (rumModels_mem_Icc hP S i).1

/-- Upper bound on `assortmentRev r S P` by any uniform bound `M` on product revenues. -/
theorem assortmentRev_le_of_forall_le {n : ℕ} {r : Fin (n + 1) → ℝ} {M : ℝ}
    (hM : ∀ i, r i ≤ M) {S : Finset (Fin (n + 1))} (hS : S ∈ assortments n)
    {P : Finset (Fin (n + 1)) → Fin (n + 1) → ℝ} (hP : P ∈ rumModels n) :
    assortmentRev r S P ≤ M := by
  calc
    assortmentRev r S P = ∑ i ∈ S, r i * P S i := assortmentRev_def r S P
    _ ≤ ∑ i ∈ S, M * P S i :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hM i) (rumModels_mem_Icc hP S i).1
    _ = M * ∑ i ∈ S, P S i := (Finset.mul_sum S (P S) M).symm
    _ = M := by rw [rumModels_sum_eq_one hP (nonempty_of_mem_assortments hS), mul_one]

/-- Upper bound on the nominal optimal assortment revenue by any uniform revenue bound `M`. -/
theorem nominalOpt_assortmentRev_le {n : ℕ} {r : Fin (n + 1) → ℝ} {M : ℝ}
    (hM : ∀ i, r i ≤ M) {P : Finset (Fin (n + 1)) → Fin (n + 1) → ℝ} (hP : P ∈ rumModels n) :
    nominalOpt (assortments n) (assortmentRev r) P ≤ M :=
  (nominalOpt_le_iff (assortments_nonempty n)
    ⟨M, Set.forall_mem_image.mpr fun _ hS ↦ assortmentRev_le_of_forall_le hM hS hP⟩).mpr
    fun _ hS ↦ assortmentRev_le_of_forall_le hM hS hP

/-- Adding a highest-revenue product `k` to a feasible assortment `S` never decreases expected
revenue under any RUM model. -/
theorem assortmentRev_le_insert_of_isMax {n : ℕ} {r : Fin (n + 1) → ℝ} {k : Fin (n + 1)}
    (hk : ∀ i, r i ≤ r k) {S : Finset (Fin (n + 1))} (hS : S ∈ assortments n)
    {P : Finset (Fin (n + 1)) → Fin (n + 1) → ℝ} (hP : P ∈ rumModels n) :
    assortmentRev r S P ≤ assortmentRev r (insert k S) P := by
  rcases mem_rumModels_iff.mp hP with ⟨w, rfl⟩
  have hneS : S.Nonempty := nonempty_of_mem_assortments hS
  have hneI : (insert k S).Nonempty := Finset.insert_nonempty k S
  rw [assortmentRev_def, assortmentRev_def, sum_mul_choiceProbOfWeights r w.weights hneS,
    sum_mul_choiceProbOfWeights r w.weights hneI]
  refine Finset.sum_le_sum fun σ _ ↦
    mul_le_mul_of_nonneg_left ?_ (w.weights_nonneg σ)
  rcases Finset.mem_insert.mp (topChoice_mem σ hneI) with hi'k | hi'S
  · rw [hi'k]; exact hk (topChoice σ S hneS)
  · rw [(forall_le_iff_eq_topChoice σ hneS hi'S).mp fun j hj ↦
      le_apply_topChoice σ hneI (Finset.mem_insert_of_mem hj)]

/-- Adding a highest-revenue product `k` to `S` never decreases worst-case expected revenue over
any nonempty RUM uncertainty set `U`. -/
theorem worstCaseVal_assortmentRev_le_insert {n : ℕ} {r : Fin (n + 1) → ℝ} (hr : ∀ i, 0 ≤ r i)
    {k : Fin (n + 1)} (hk : ∀ i, r i ≤ r k)
    {U : Set (Finset (Fin (n + 1)) → Fin (n + 1) → ℝ)} (hU_sub : U ⊆ rumModels n)
    (hU_ne : U.Nonempty) {S : Finset (Fin (n + 1))} (hS : S ∈ assortments n) :
    worstCaseVal U (assortmentRev r) S ≤ worstCaseVal U (assortmentRev r) (insert k S) :=
  (le_worstCaseVal_iff hU_ne
    ⟨0, Set.forall_mem_image.mpr fun _ hP ↦ assortmentRev_nonneg hr (hU_sub hP)⟩).mpr fun _ hP ↦
    (worstCaseVal_le ⟨0, Set.forall_mem_image.mpr fun _ hQ ↦ assortmentRev_nonneg hr (hU_sub hQ)⟩
      hP).trans (assortmentRev_le_insert_of_isMax hk hS (hU_sub hP))

/-- Adding a highest-revenue product `k` to `S` never decreases the nominal curve value at any
threshold `η` with nonempty reduced uncertainty set. -/
theorem nominalCurveVal_assortmentRev_le_insert {n : ℕ} {r : Fin (n + 1) → ℝ}
    (hr : ∀ i, 0 ≤ r i) {k : Fin (n + 1)} (hk : ∀ i, r i ≤ r k)
    {U : Set (Finset (Fin (n + 1)) → Fin (n + 1) → ℝ)} (hU_sub : U ⊆ rumModels n) {η : ℝ}
    (hUη : (reducedUncertaintySet (assortments n) U (assortmentRev r) η).Nonempty)
    {S : Finset (Fin (n + 1))} (hS : S ∈ assortments n) :
    nominalCurveVal (assortments n) U (assortmentRev r) S η ≤
      nominalCurveVal (assortments n) U (assortmentRev r) (insert k S) η := by
  rw [nominalCurveVal_def, nominalCurveVal_def, ← worstCaseVal_def, ← worstCaseVal_def]
  exact worstCaseVal_assortmentRev_le_insert hr hk
    ((reducedUncertaintySet_subset (assortments n) U (assortmentRev r) η).trans hU_sub) hUη hS

end GeneralRUM

/-! ### Four-product retail case study, impossibility of identification, and nominal curves -/

section FourProductCaseStudy

/-- Per-unit revenues `![0, 2, 10, 31, 40]` for the no-purchase option `0` and the four store
products `1, 2, 3, 4`. -/
def storeRevenues : Fin 5 → ℝ := ![0, 2, 10, 31, 40]

/-- First historical assortment `{0, 2, 3}` offered by the local store. -/
def pastAssortment1 : Finset (Fin 5) := {0, 2, 3}

/-- Second historical assortment `{0, 1, 3, 4}` offered by the local store. -/
def pastAssortment2 : Finset (Fin 5) := {0, 1, 3, 4}

/-- Candidate new assortment `{0, 2, 3, 4}` evaluated via nominal curves. -/
def newAssortment : Finset (Fin 5) := {0, 2, 3, 4}

theorem storeRevenues_def : storeRevenues = ![0, 2, 10, 31, 40] := by rfl
theorem pastAssortment1_def : pastAssortment1 = {0, 2, 3} := by rfl
theorem pastAssortment2_def : pastAssortment2 = {0, 1, 3, 4} := by rfl
theorem newAssortment_def : newAssortment = {0, 2, 3, 4} := by rfl

/-- Uncertainty set of all four-product RUM models consistent with the store's historical sales
data on `pastAssortment1` and `pastAssortment2`. -/
def storeDataUncertaintySet : Set (Finset (Fin 5) → Fin 5 → ℝ) :=
  {P ∈ rumModels 4 |
    P pastAssortment1 0 = 0 ∧ P pastAssortment1 2 = 1 / 2 ∧ P pastAssortment1 3 = 1 / 2 ∧
    P pastAssortment2 0 = 0 ∧ P pastAssortment2 3 = 0 ∧
    P pastAssortment2 1 = 1 / 2 ∧ P pastAssortment2 4 = 1 / 2}

theorem storeDataUncertaintySet_def :
    storeDataUncertaintySet =
      {P ∈ rumModels 4 |
        P pastAssortment1 0 = 0 ∧ P pastAssortment1 2 = 1 / 2 ∧ P pastAssortment1 3 = 1 / 2 ∧
        P pastAssortment2 0 = 0 ∧ P pastAssortment2 3 = 0 ∧
        P pastAssortment2 1 = 1 / 2 ∧ P pastAssortment2 4 = 1 / 2} := by rfl

@[simp, grind =]
theorem mem_storeDataUncertaintySet_iff {P : Finset (Fin 5) → Fin 5 → ℝ} :
    P ∈ storeDataUncertaintySet ↔
      P ∈ rumModels 4 ∧
      P pastAssortment1 0 = 0 ∧ P pastAssortment1 2 = 1 / 2 ∧ P pastAssortment1 3 = 1 / 2 ∧
      P pastAssortment2 0 = 0 ∧ P pastAssortment2 3 = 0 ∧
      P pastAssortment2 1 = 1 / 2 ∧ P pastAssortment2 4 = 1 / 2 := by rfl

/-- `pastAssortment1` is a feasible four-product assortment. -/
theorem pastAssortment1_mem_assortments : pastAssortment1 ∈ assortments 4 := by
  simp [pastAssortment1_def]

/-- `pastAssortment2` is a feasible four-product assortment. -/
theorem pastAssortment2_mem_assortments : pastAssortment2 ∈ assortments 4 := by
  simp [pastAssortment2_def]

/-- `newAssortment` is a feasible four-product assortment. -/
theorem newAssortment_mem_assortments : newAssortment ∈ assortments 4 := by
  simp [newAssortment_def]

/-- The no-purchase option `0` has zero revenue under `storeRevenues`. -/
theorem storeRevenues_zero : storeRevenues 0 = 0 := by rfl

/-- Each of the four store products `1, 2, 3, 4` has strictly positive revenue. -/
theorem storeRevenues_pos (i : Fin 4) : 0 < storeRevenues i.succ := by
  fin_cases i <;> norm_num [storeRevenues_def]

/-- Every option in `Fin 5` has nonnegative revenue under `storeRevenues`. -/
theorem storeRevenues_nonneg (i : Fin 5) : 0 ≤ storeRevenues i := by
  fin_cases i <;> norm_num [storeRevenues_def]

/-- Product `4` attains the highest per-unit revenue `$40` among all options in `Fin 5`. -/
theorem storeRevenues_le_four (i : Fin 5) : storeRevenues i ≤ storeRevenues 4 := by
  fin_cases i <;> norm_num [storeRevenues_def]

/-! #### Explicit witness rankings and one-parameter segment of RUM models -/

private def permSigma1 : Equiv.Perm (Fin 5) :=
  ⟨![2, 4, 0, 3, 1], ![2, 4, 0, 3, 1], fun x ↦ by fin_cases x <;> rfl,
    fun x ↦ by fin_cases x <;> rfl⟩

private def permSigma2 : Equiv.Perm (Fin 5) :=
  ⟨![2, 0, 4, 1, 3], ![1, 3, 0, 4, 2], fun x ↦ by fin_cases x <;> rfl,
    fun x ↦ by fin_cases x <;> rfl⟩

private def permTau1 : Equiv.Perm (Fin 5) :=
  ⟨![2, 4, 3, 0, 1], ![3, 4, 0, 2, 1], fun x ↦ by fin_cases x <;> rfl,
    fun x ↦ by fin_cases x <;> rfl⟩

private def permTau2 : Equiv.Perm (Fin 5) := Equiv.refl (Fin 5)

private lemma choiceProbOfWeights_single_of_max {n : ℕ} (σ : Equiv.Perm (Fin (n + 1)))
    {S : Finset (Fin (n + 1))} {iStar : Fin (n + 1)} (hiS : iStar ∈ S)
    (hmax : ∀ j ∈ S, σ j ≤ σ iStar) (i : Fin (n + 1)) :
    choiceProbOfWeights (Pi.single σ (1 : ℝ)) S i = if i = iStar then 1 else 0 := by
  classical
  by_cases hi : i ∈ S
  · rw [choiceProbOfWeights_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hi h),
      Finset.sum_eq_single σ (fun τ _ hne ↦ by simp [Pi.single_eq_of_ne hne])
        (fun h ↦ absurd (Finset.mem_univ σ) h)]
    have heq : (∀ j ∈ S, σ j ≤ σ i) ↔ i = iStar :=
      ⟨fun hle ↦ σ.injective (le_antisymm (hmax i hi) (hle iStar hiS)), fun h ↦ h ▸ hmax⟩
    simp [heq]
  · simp [choiceProbOfWeights_apply, hi, show i ≠ iStar from fun h ↦ hi (h ▸ hiS)]

private lemma assortmentRev_single_of_max {n : ℕ} (r : Fin (n + 1) → ℝ)
    (σ : Equiv.Perm (Fin (n + 1))) {S : Finset (Fin (n + 1))} {iStar : Fin (n + 1)}
    (hiS : iStar ∈ S) (hmax : ∀ j ∈ S, σ j ≤ σ iStar) :
    assortmentRev r S (choiceProbOfWeights (Pi.single σ (1 : ℝ))) = r iStar := by
  rw [assortmentRev_def]
  have hterm : ∀ i ∈ S, r i * choiceProbOfWeights (Pi.single σ (1 : ℝ)) S i =
      if i = iStar then r iStar else 0 := fun i _ ↦ by
    rw [choiceProbOfWeights_single_of_max σ hiS hmax i]; split_ifs with h <;> simp [h]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' S iStar (fun _ ↦ r iStar),
    ite_eq_left_iff.mpr (fun h ↦ absurd hiS h)]

private noncomputable def modelOfPerm (σ : Equiv.Perm (Fin 5)) : Finset (Fin 5) → Fin 5 → ℝ :=
  choiceProbOfWeights (Pi.single σ (1 : ℝ))

private lemma modelOfPerm_mem_rumModels (σ : Equiv.Perm (Fin 5)) : modelOfPerm σ ∈ rumModels 4 := by
  refine mem_rumModels_iff.mpr ⟨Convexity.StdSimplex.single σ, ?_⟩
  congr 1
  ext τ
  classical
  simp [Convexity.StdSimplex.single, Pi.single_apply, Finsupp.single_apply, eq_comm]

private noncomputable def modelBase : Finset (Fin 5) → Fin 5 → ℝ :=
  (1 / 2 : ℝ) • modelOfPerm permSigma1 + (1 / 2 : ℝ) • modelOfPerm permSigma2

private noncomputable def modelAlt : Finset (Fin 5) → Fin 5 → ℝ :=
  (1 / 2 : ℝ) • modelOfPerm permTau1 + (1 / 2 : ℝ) • modelOfPerm permTau2

private noncomputable def modelSeg (u : ℝ) : Finset (Fin 5) → Fin 5 → ℝ :=
  (1 - u) • modelBase + u • modelAlt

private lemma half_pair_apply (σ₁ σ₂ : Equiv.Perm (Fin 5)) {S : Finset (Fin 5)} {i₁ i₂ : Fin 5}
    (h1 : i₁ ∈ S) (hm1 : ∀ j ∈ S, σ₁ j ≤ σ₁ i₁) (h2 : i₂ ∈ S) (hm2 : ∀ j ∈ S, σ₂ j ≤ σ₂ i₂)
    (i : Fin 5) :
    ((1 / 2 : ℝ) • modelOfPerm σ₁ + (1 / 2 : ℝ) • modelOfPerm σ₂) S i =
      (1 / 2 : ℝ) * (if i = i₁ then 1 else 0) + (1 / 2 : ℝ) * (if i = i₂ then 1 else 0) := by
  dsimp only [modelOfPerm, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [choiceProbOfWeights_single_of_max σ₁ h1 hm1 i, choiceProbOfWeights_single_of_max σ₂ h2 hm2 i]

private lemma modelBase_mem_storeData : modelBase ∈ storeDataUncertaintySet := by
  have hrum : modelBase ∈ rumModels 4 :=
    convex_rumModels 4 (modelOfPerm_mem_rumModels permSigma1)
      (modelOfPerm_mem_rumModels permSigma2) (by norm_num) (by norm_num) (by norm_num)
  have h1 := half_pair_apply permSigma1 permSigma2 (S := pastAssortment1) (i₁ := 3) (i₂ := 2)
    (by decide) (by decide) (by decide) (by decide)
  have h2 := half_pair_apply permSigma1 permSigma2 (S := pastAssortment2) (i₁ := 1) (i₂ := 4)
    (by decide) (by decide) (by decide) (by decide)
  rw [mem_storeDataUncertaintySet_iff]
  refine ⟨hrum, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (dsimp only [modelBase]; first | (rw [h1]; norm_num) | (rw [h2]; norm_num))

private lemma modelAlt_mem_storeData : modelAlt ∈ storeDataUncertaintySet := by
  have hrum : modelAlt ∈ rumModels 4 :=
    convex_rumModels 4 (modelOfPerm_mem_rumModels permTau1)
      (modelOfPerm_mem_rumModels permTau2) (by norm_num) (by norm_num) (by norm_num)
  have h1 := half_pair_apply permTau1 permTau2 (S := pastAssortment1) (i₁ := 2) (i₂ := 3)
    (by decide) (by decide) (by decide) (by decide)
  have h2 := half_pair_apply permTau1 permTau2 (S := pastAssortment2) (i₁ := 1) (i₂ := 4)
    (by decide) (by decide) (by decide) (by decide)
  rw [mem_storeDataUncertaintySet_iff]
  refine ⟨hrum, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (dsimp only [modelAlt]; first | (rw [h1]; norm_num) | (rw [h2]; norm_num))

/-! #### Regularity, joint assumptions, and constant nominal curves of past assortments -/

/-- `storeDataUncertaintySet` is nonempty, witnessed by `modelBase`. -/
theorem storeDataUncertaintySet_nonempty : storeDataUncertaintySet.Nonempty :=
  ⟨modelBase, modelBase_mem_storeData⟩

/-- `storeDataUncertaintySet` is compact as a closed subset of `rumModels 4`. -/
theorem isCompact_storeDataUncertaintySet : IsCompact storeDataUncertaintySet := by
  rw [storeDataUncertaintySet_def]
  have evalCont : ∀ (S : Finset (Fin 5)) (i : Fin 5),
      Continuous (fun P : Finset (Fin 5) → Fin 5 → ℝ ↦ P S i) :=
    fun S i ↦ (continuous_apply i).comp (continuous_apply S)
  exact (isCompact_rumModels 4).inter_right <|
    (isClosed_eq (evalCont _ _) continuous_const).and <|
    (isClosed_eq (evalCont _ _) continuous_const).and <|
    (isClosed_eq (evalCont _ _) continuous_const).and <|
    (isClosed_eq (evalCont _ _) continuous_const).and <|
    (isClosed_eq (evalCont _ _) continuous_const).and <|
    (isClosed_eq (evalCont _ _) continuous_const).and (isClosed_eq (evalCont _ _) continuous_const)

/-- `storeDataUncertaintySet` is convex. -/
theorem convex_storeDataUncertaintySet : Convex ℝ storeDataUncertaintySet := by
  intro P₁ hP₁ P₂ hP₂ a b ha hb hab
  rw [mem_storeDataUncertaintySet_iff] at hP₁ hP₂ ⊢
  rcases hP₁ with ⟨hr₁, h10₁, h12₁, h13₁, h20₁, h23₁, h21₁, h24₁⟩
  rcases hP₂ with ⟨hr₂, h10₂, h12₂, h13₂, h20₂, h23₂, h21₂, h24₂⟩
  refine ⟨convex_rumModels 4 hr₁ hr₂ ha hb hab, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      h10₁, h12₁, h13₁, h20₁, h23₁, h21₁, h24₁,
      h10₂, h12₂, h13₂, h20₂, h23₂, h21₂, h24₂] <;> linarith

private lemma modelSeg_mem_storeData {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    modelSeg u ∈ storeDataUncertaintySet :=
  convex_storeDataUncertaintySet modelBase_mem_storeData modelAlt_mem_storeData
    (sub_nonneg.mpr hu.2) hu.1 (sub_add_cancel 1 u)

private lemma storeData_subset_rumModels : storeDataUncertaintySet ⊆ rumModels 4 :=
  fun _ hP ↦ (mem_storeDataUncertaintySet_iff.mp hP).1

private lemma storeData_bddBelow :
    BddBelow (Set.image2 (assortmentRev storeRevenues) (assortments 4) storeDataUncertaintySet) :=
  ⟨0, by rintro _ ⟨_, _, _, hP, rfl⟩
         exact assortmentRev_nonneg storeRevenues_nonneg (storeData_subset_rumModels hP)⟩

private lemma storeData_bddAbove :
    BddAbove (Set.image2 (assortmentRev storeRevenues) (assortments 4) storeDataUncertaintySet) :=
  ⟨40, by rintro _ ⟨S, hS, _, hP, rfl⟩
          exact assortmentRev_le_of_forall_le storeRevenues_le_four hS
            (storeData_subset_rumModels hP)⟩

private lemma storeData_usc :
    ∀ P ∈ storeDataUncertaintySet,
      UpperSemicontinuousOn (fun S ↦ assortmentRev storeRevenues S P) (assortments 4) :=
  fun _ _ ↦ continuous_of_discreteTopology.continuousOn.upperSemicontinuousOn

private lemma storeData_lsc :
    ∀ S ∈ assortments 4,
      LowerSemicontinuousOn (assortmentRev storeRevenues S) storeDataUncertaintySet :=
  fun S _ ↦ (continuous_assortmentRev storeRevenues S).continuousOn.lowerSemicontinuousOn

/-- Joint verification of all compactness, semicontinuity, boundedness, and convexity assumptions
of the general theory on `(assortments 4, storeDataUncertaintySet, assortmentRev storeRevenues)`. -/
theorem storeData_assumptions :
    (assortments 4).Nonempty ∧ IsCompact (assortments 4) ∧
    storeDataUncertaintySet.Nonempty ∧ IsCompact storeDataUncertaintySet ∧
    BddBelow (Set.image2 (assortmentRev storeRevenues) (assortments 4) storeDataUncertaintySet) ∧
    BddAbove (Set.image2 (assortmentRev storeRevenues) (assortments 4) storeDataUncertaintySet) ∧
    (∀ P ∈ storeDataUncertaintySet,
      UpperSemicontinuousOn (fun S ↦ assortmentRev storeRevenues S P) (assortments 4)) ∧
    (∀ S ∈ assortments 4,
      LowerSemicontinuousOn (assortmentRev storeRevenues S) storeDataUncertaintySet) ∧
    Convex ℝ storeDataUncertaintySet ∧
    ∀ S ∈ assortments 4, ConvexOn ℝ storeDataUncertaintySet (assortmentRev storeRevenues S) :=
  ⟨assortments_nonempty 4, isCompact_assortments 4, storeDataUncertaintySet_nonempty,
    isCompact_storeDataUncertaintySet, storeData_bddBelow, storeData_bddAbove, storeData_usc,
    storeData_lsc, convex_storeDataUncertaintySet,
    fun S _ ↦ convexOn_assortmentRev storeRevenues S convex_storeDataUncertaintySet⟩

/-- Expected revenue of `pastAssortment1 = {0, 2, 3}` equals `41 / 2` across all models in
`storeDataUncertaintySet`. -/
theorem assortmentRev_pastAssortment1 {P : Finset (Fin 5) → Fin 5 → ℝ}
    (hP : P ∈ storeDataUncertaintySet) :
    assortmentRev storeRevenues pastAssortment1 P = 41 / 2 := by
  rcases mem_storeDataUncertaintySet_iff.mp hP with ⟨_, h10, h12, h13, _, _, _, _⟩
  rw [assortmentRev_def, pastAssortment1_def]
  simp only [Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self, not_false_eq_true,
    Finset.sum_insert, Finset.sum_singleton]
  rw [← pastAssortment1_def, h10, h12, h13]; norm_num [storeRevenues_def]

/-- Expected revenue of `pastAssortment2 = {0, 1, 3, 4}` equals `21` across all models in
`storeDataUncertaintySet`. -/
theorem assortmentRev_pastAssortment2 {P : Finset (Fin 5) → Fin 5 → ℝ}
    (hP : P ∈ storeDataUncertaintySet) :
    assortmentRev storeRevenues pastAssortment2 P = 21 := by
  rcases mem_storeDataUncertaintySet_iff.mp hP with ⟨_, _, _, _, h20, h23, h21, h24⟩
  rw [assortmentRev_def, pastAssortment2_def]
  simp only [Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self, not_false_eq_true,
    Finset.sum_insert, Finset.sum_singleton]
  rw [← pastAssortment2_def, h20, h21, h23, h24]; norm_num [storeRevenues_def]

/-- Worst-case expected revenue of `pastAssortment1` over `storeDataUncertaintySet` is `41 / 2`. -/
theorem worstCaseVal_pastAssortment1 :
    worstCaseVal storeDataUncertaintySet (assortmentRev storeRevenues) pastAssortment1 = 41 / 2 :=
  (IsMinOn.worstCaseVal_eq modelBase_mem_storeData <| isMinOn_iff.mpr fun _ hP ↦ by
    rw [assortmentRev_pastAssortment1 modelBase_mem_storeData, assortmentRev_pastAssortment1 hP]
  ).trans (assortmentRev_pastAssortment1 modelBase_mem_storeData)

/-- Worst-case expected revenue of `pastAssortment2` over `storeDataUncertaintySet` is `21`. -/
theorem worstCaseVal_pastAssortment2 :
    worstCaseVal storeDataUncertaintySet (assortmentRev storeRevenues) pastAssortment2 = 21 :=
  (IsMinOn.worstCaseVal_eq modelBase_mem_storeData <| isMinOn_iff.mpr fun _ hP ↦ by
    rw [assortmentRev_pastAssortment2 modelBase_mem_storeData, assortmentRev_pastAssortment2 hP]
  ).trans (assortmentRev_pastAssortment2 modelBase_mem_storeData)

/-- Nominal curve of `pastAssortment1` is identically `41 / 2` whenever `U_η` is nonempty. -/
theorem nominalCurveVal_pastAssortment1 {η : ℝ}
    (hη : (reducedUncertaintySet (assortments 4) storeDataUncertaintySet
      (assortmentRev storeRevenues) η).Nonempty) :
    nominalCurveVal (assortments 4) storeDataUncertaintySet (assortmentRev storeRevenues)
      pastAssortment1 η = 41 / 2 := by
  obtain ⟨P₀, hP₀⟩ := hη
  have hP₀U := (mem_reducedUncertaintySet_iff.mp hP₀).1
  refine (IsMinOn.nominalCurveVal_eq hP₀ <| isMinOn_iff.mpr fun _ hP ↦ ?_).trans
    (assortmentRev_pastAssortment1 hP₀U)
  rw [assortmentRev_pastAssortment1 hP₀U,
    assortmentRev_pastAssortment1 (mem_reducedUncertaintySet_iff.mp hP).1]

/-- Nominal curve of `pastAssortment2` is identically `21` whenever `U_η` is nonempty. -/
theorem nominalCurveVal_pastAssortment2 {η : ℝ}
    (hη : (reducedUncertaintySet (assortments 4) storeDataUncertaintySet
      (assortmentRev storeRevenues) η).Nonempty) :
    nominalCurveVal (assortments 4) storeDataUncertaintySet (assortmentRev storeRevenues)
      pastAssortment2 η = 21 := by
  obtain ⟨P₀, hP₀⟩ := hη
  have hP₀U := (mem_reducedUncertaintySet_iff.mp hP₀).1
  refine (IsMinOn.nominalCurveVal_eq hP₀ <| isMinOn_iff.mpr fun _ hP ↦ ?_).trans
    (assortmentRev_pastAssortment2 hP₀U)
  rw [assortmentRev_pastAssortment2 hP₀U,
    assortmentRev_pastAssortment2 (mem_reducedUncertaintySet_iff.mp hP).1]

/-! #### Revenue table on `modelSeg`, impossibility of identification, and robust value -/

private lemma evalHalf (σ₁ σ₂ : Equiv.Perm (Fin 5)) (S : Finset (Fin 5)) (i₁ i₂ : Fin 5) (v : ℝ)
    (h1 : i₁ ∈ S) (hm1 : ∀ j ∈ S, σ₁ j ≤ σ₁ i₁) (h2 : i₂ ∈ S) (hm2 : ∀ j ∈ S, σ₂ j ≤ σ₂ i₂)
    (hv : (1 / 2 : ℝ) * storeRevenues i₁ + (1 / 2 : ℝ) * storeRevenues i₂ = v) :
    assortmentRev storeRevenues S ((1 / 2 : ℝ) • modelOfPerm σ₁ + (1 / 2 : ℝ) • modelOfPerm σ₂) =
      v := by
  dsimp [modelOfPerm]
  rw [assortmentRev_add, assortmentRev_smul, assortmentRev_smul,
    assortmentRev_single_of_max storeRevenues σ₁ h1 hm1,
    assortmentRev_single_of_max storeRevenues σ₂ h2 hm2, hv]

private lemma assortmentRev_modelBase_eight :
    assortmentRev storeRevenues ({0, 4} : Finset (Fin 5)) modelBase = 20 ∧
    assortmentRev storeRevenues ({0, 1, 4} : Finset (Fin 5)) modelBase = 21 ∧
    assortmentRev storeRevenues ({0, 2, 4} : Finset (Fin 5)) modelBase = 5 ∧
    assortmentRev storeRevenues ({0, 3, 4} : Finset (Fin 5)) modelBase = 71 / 2 ∧
    assortmentRev storeRevenues ({0, 1, 2, 4} : Finset (Fin 5)) modelBase = 6 ∧
    assortmentRev storeRevenues ({0, 1, 3, 4} : Finset (Fin 5)) modelBase = 21 ∧
    assortmentRev storeRevenues ({0, 2, 3, 4} : Finset (Fin 5)) modelBase = 41 / 2 ∧
    assortmentRev storeRevenues ({0, 1, 2, 3, 4} : Finset (Fin 5)) modelBase = 6 :=
  ⟨evalHalf _ _ _ 0 4 20 (by decide) (by decide) (by decide) (by decide)
      (by norm_num [storeRevenues_def]),
   evalHalf _ _ _ 1 4 21 (by decide) (by decide) (by decide) (by decide)
      (by norm_num [storeRevenues_def]),
   evalHalf _ _ _ 0 2 5 (by decide) (by decide) (by decide) (by decide)
      (by norm_num [storeRevenues_def]),
   evalHalf _ _ _ 3 4 (71 / 2) (by decide) (by decide) (by decide) (by decide)
      (by norm_num [storeRevenues_def]),
   evalHalf _ _ _ 1 2 6 (by decide) (by decide) (by decide) (by decide)
      (by norm_num [storeRevenues_def]),
   evalHalf _ _ _ 1 4 21 (by decide) (by decide) (by decide) (by decide)
      (by norm_num [storeRevenues_def]),
   evalHalf _ _ _ 3 2 (41 / 2) (by decide) (by decide) (by decide) (by decide)
      (by norm_num [storeRevenues_def]),
   evalHalf _ _ _ 1 2 6 (by decide) (by decide) (by decide) (by decide)
      (by norm_num [storeRevenues_def])⟩

private lemma assortmentRev_modelAlt_eight :
    assortmentRev storeRevenues ({0, 4} : Finset (Fin 5)) modelAlt = 20 ∧
    assortmentRev storeRevenues ({0, 1, 4} : Finset (Fin 5)) modelAlt = 21 ∧
    assortmentRev storeRevenues ({0, 2, 4} : Finset (Fin 5)) modelAlt = 25 ∧
    assortmentRev storeRevenues ({0, 3, 4} : Finset (Fin 5)) modelAlt = 20 ∧
    assortmentRev storeRevenues ({0, 1, 2, 4} : Finset (Fin 5)) modelAlt = 21 ∧
    assortmentRev storeRevenues ({0, 1, 3, 4} : Finset (Fin 5)) modelAlt = 21 ∧
    assortmentRev storeRevenues ({0, 2, 3, 4} : Finset (Fin 5)) modelAlt = 25 ∧
    assortmentRev storeRevenues ({0, 1, 2, 3, 4} : Finset (Fin 5)) modelAlt = 21 :=
  ⟨evalHalf _ _ _ 0 4 20 (by decide) (by decide) (by decide) (by decide)
      (by norm_num [storeRevenues_def]),
   evalHalf _ _ _ 1 4 21 (by decide) (by decide) (by decide) (by decide)
      (by norm_num [storeRevenues_def]),
   evalHalf _ _ _ 2 4 25 (by decide) (by decide) (by decide) (by decide)
      (by norm_num [storeRevenues_def]),
   evalHalf _ _ _ 0 4 20 (by decide) (by decide) (by decide) (by decide)
      (by norm_num [storeRevenues_def]),
   evalHalf _ _ _ 1 4 21 (by decide) (by decide) (by decide) (by decide)
      (by norm_num [storeRevenues_def]),
   evalHalf _ _ _ 1 4 21 (by decide) (by decide) (by decide) (by decide)
      (by norm_num [storeRevenues_def]),
   evalHalf _ _ _ 2 4 25 (by decide) (by decide) (by decide) (by decide)
      (by norm_num [storeRevenues_def]),
   evalHalf _ _ _ 1 4 21 (by decide) (by decide) (by decide) (by decide)
      (by norm_num [storeRevenues_def])⟩

private lemma forall_assortments_four_mem (Q : Finset (Fin 5) → Prop)
    (q1 : Q {0, 4}) (q2 : Q {0, 1, 4}) (q3 : Q {0, 2, 4}) (q4 : Q {0, 3, 4})
    (q5 : Q {0, 1, 2, 4}) (q6 : Q {0, 1, 3, 4}) (q7 : Q {0, 2, 3, 4}) (q8 : Q {0, 1, 2, 3, 4})
    {S : Finset (Fin 5)} (h0 : (0 : Fin 5) ∈ S) (h4 : (4 : Fin 5) ∈ S) : Q S := by
  by_cases h1 : (1 : Fin 5) ∈ S <;> by_cases h2 : (2 : Fin 5) ∈ S <;> by_cases h3 : (3 : Fin 5) ∈ S
  · convert q8; ext x; fin_cases x <;> simp [h0, h1, h2, h3, h4]
  · convert q5; ext x; fin_cases x <;> simp [h0, h1, h2, h3, h4]
  · convert q6; ext x; fin_cases x <;> simp [h0, h1, h2, h3, h4]
  · convert q2; ext x; fin_cases x <;> simp [h0, h1, h2, h3, h4]
  · convert q7; ext x; fin_cases x <;> simp [h0, h1, h2, h3, h4]
  · convert q3; ext x; fin_cases x <;> simp [h0, h1, h2, h3, h4]
  · convert q4; ext x; fin_cases x <;> simp [h0, h1, h2, h3, h4]
  · convert q1; ext x; fin_cases x <;> simp [h0, h1, h2, h3, h4]

private lemma assortmentRev_modelSeg (u : ℝ) (S : Finset (Fin 5)) :
    assortmentRev storeRevenues S (modelSeg u) =
      (1 - u) * assortmentRev storeRevenues S modelBase +
        u * assortmentRev storeRevenues S modelAlt := by
  dsimp [modelSeg]; rw [assortmentRev_add, assortmentRev_smul, assortmentRev_smul]

private lemma nominalOpt_modelSeg {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    nominalOpt (assortments 4) (assortmentRev storeRevenues) (modelSeg u) =
      max (71 / 2 - 31 / 2 * u) (41 / 2 + 9 / 2 * u) := by
  have hseg := modelSeg_mem_storeData hu
  have hbdd := bddAbove_image_of_bddAbove_image2 storeData_bddAbove hseg
  rcases assortmentRev_modelBase_eight with ⟨hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8⟩
  rcases assortmentRev_modelAlt_eight with ⟨ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8⟩
  refine le_antisymm ((nominalOpt_le_iff (assortments_nonempty 4) hbdd).mpr fun S hS ↦ ?_) ?_
  · refine (assortmentRev_le_insert_of_isMax storeRevenues_le_four hS
      (storeData_subset_rumModels hseg)).trans ?_
    refine forall_assortments_four_mem
      (fun T ↦ assortmentRev storeRevenues T (modelSeg u) ≤
        max (71 / 2 - 31 / 2 * u) (41 / 2 + 9 / 2 * u))
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      (mem_assortments_iff.mp (insert_mem_assortments hS 4)) (Finset.mem_insert_self 4 S) <;>
      (rw [assortmentRev_modelSeg];
       simp only [hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8];
       by_cases hc : 71 / 2 - 31 / 2 * u ≤ 41 / 2 + 9 / 2 * u;
       · rw [max_eq_right hc]; linarith [hu.1, hu.2]
       · rw [max_eq_left (le_of_not_ge hc)]; linarith [hu.1, hu.2])
  · refine max_le
      ((le_of_eq ?_).trans (le_nominalOpt hbdd (show {0, 3, 4} ∈ assortments 4 by simp)))
      ((le_of_eq ?_).trans (le_nominalOpt hbdd newAssortment_mem_assortments))
    · rw [assortmentRev_modelSeg, hb4, ha4]; ring
    · rw [assortmentRev_modelSeg, newAssortment_def, hb7, ha7]; ring

/-- Every feasible assortment `S ∈ assortments 4` has worst-case expected revenue at most `21`
over `storeDataUncertaintySet`. -/
theorem worstCaseVal_storeData_le_twenty_one {S : Finset (Fin 5)} (hS : S ∈ assortments 4) :
    worstCaseVal storeDataUncertaintySet (assortmentRev storeRevenues) S ≤ 21 := by
  refine (worstCaseVal_assortmentRev_le_insert storeRevenues_nonneg storeRevenues_le_four
    storeData_subset_rumModels storeDataUncertaintySet_nonempty hS).trans ?_
  rcases assortmentRev_modelBase_eight with ⟨hb1, hb2, hb3, _, hb5, hb6, hb7, hb8⟩
  exact forall_assortments_four_mem
    (fun T ↦ worstCaseVal storeDataUncertaintySet (assortmentRev storeRevenues) T ≤ 21)
    ((worstCaseVal_le (bddBelow_image_of_bddBelow_image2 storeData_bddBelow (by simp))
      modelBase_mem_storeData).trans (by rw [hb1]; norm_num))
    ((worstCaseVal_le (bddBelow_image_of_bddBelow_image2 storeData_bddBelow (by simp))
      modelBase_mem_storeData).trans (by rw [hb2]))
    ((worstCaseVal_le (bddBelow_image_of_bddBelow_image2 storeData_bddBelow (by simp))
      modelBase_mem_storeData).trans (by rw [hb3]; norm_num))
    ((worstCaseVal_le (bddBelow_image_of_bddBelow_image2 storeData_bddBelow (by simp))
      modelAlt_mem_storeData).trans
      (by rw [assortmentRev_modelAlt_eight.2.2.2.1]; norm_num))
    ((worstCaseVal_le (bddBelow_image_of_bddBelow_image2 storeData_bddBelow (by simp))
      modelBase_mem_storeData).trans (by rw [hb5]; norm_num))
    ((worstCaseVal_le (bddBelow_image_of_bddBelow_image2 storeData_bddBelow (by simp))
      modelBase_mem_storeData).trans (by rw [hb6]))
    ((worstCaseVal_le (bddBelow_image_of_bddBelow_image2 storeData_bddBelow (by simp))
      modelBase_mem_storeData).trans (by rw [hb7]; norm_num))
    ((worstCaseVal_le (bddBelow_image_of_bddBelow_image2 storeData_bddBelow (by simp))
      modelBase_mem_storeData).trans (by rw [hb8]; norm_num))
    (mem_assortments_iff.mp (insert_mem_assortments hS 4)) (Finset.mem_insert_self 4 S)

/-- Impossibility of identification (§4.1): no feasible assortment guarantees expected revenue
strictly above `21` across all RUM models consistent with the historical store data. -/
theorem not_exists_assortment_identifiable :
    ¬ ∃ S ∈ assortments 4, ∀ P ∈ storeDataUncertaintySet,
      21 < assortmentRev storeRevenues S P := by
  rintro ⟨S, hS, hgt⟩
  obtain ⟨P₀, hP₀, hmin⟩ := exists_worstCaseVal_eq storeDataUncertaintySet_nonempty
    isCompact_storeDataUncertaintySet storeData_lsc hS
  exact not_lt_of_ge (hmin ▸ worstCaseVal_storeData_le_twenty_one hS) (hgt P₀ hP₀)

/-- `pastAssortment2 = {0, 1, 3, 4}` maximizes worst-case expected revenue over `assortments 4`. -/
theorem isMaxOn_worstCaseVal_pastAssortment2 :
    IsMaxOn (worstCaseVal storeDataUncertaintySet (assortmentRev storeRevenues))
      (assortments 4) pastAssortment2 :=
  isMaxOn_iff.mpr fun _ hS ↦ worstCaseVal_pastAssortment2.symm ▸
    worstCaseVal_storeData_le_twenty_one hS

/-- Standard robust optimal value over `storeDataUncertaintySet` equals `21`. -/
theorem robustVal_storeData :
    robustVal (assortments 4) storeDataUncertaintySet (assortmentRev storeRevenues) = 21 := by
  rw [IsMaxOn.robustVal_eq pastAssortment2_mem_assortments isMaxOn_worstCaseVal_pastAssortment2,
    worstCaseVal_pastAssortment2]

/-! #### Four-cell ranking trade-off, min-max threshold, and Value of Human Expertise -/

/-- Four-cell ranking mass decomposition (Appendix D): for every `P ∈ storeDataUncertaintySet`,
there exists a cell probability `a ∈ [0, 1 / 2]` such that `newAssortment` earns at least
`41 / 2 + 9 * a` and `{0, 3, 4}` earns at least `71 / 2 - 31 * a`. -/
theorem exists_cell_weight_bounds {P : Finset (Fin 5) → Fin 5 → ℝ}
    (hP : P ∈ storeDataUncertaintySet) :
    ∃ a ∈ Set.Icc (0 : ℝ) (1 / 2),
      41 / 2 + 9 * a ≤ assortmentRev storeRevenues newAssortment P ∧
      71 / 2 - 31 * a ≤ assortmentRev storeRevenues ({0, 3, 4} : Finset (Fin 5)) P := by
  rcases mem_storeDataUncertaintySet_iff.mp hP with ⟨hPrum, h10, h12, _, h20, h23, h21, h24⟩
  rcases mem_rumModels_iff.mp hPrum with ⟨w, rfl⟩
  have hne1 := nonempty_of_mem_assortments pastAssortment1_mem_assortments
  have hne2 := nonempty_of_mem_assortments pastAssortment2_mem_assortments
  have hneN := nonempty_of_mem_assortments newAssortment_mem_assortments
  have hne34 : ({0, 3, 4} : Finset (Fin 5)).Nonempty := ⟨0, by simp⟩
  let c₁ : Equiv.Perm (Fin 5) → Fin 5 := fun σ ↦ topChoice σ pastAssortment1 hne1
  let c₂ : Equiv.Perm (Fin 5) → Fin 5 := fun σ ↦ topChoice σ pastAssortment2 hne2
  let u₁ : Equiv.Perm (Fin 5) → ℝ := fun σ ↦ if c₁ σ = 2 then 1 else 0
  let v₁ : Equiv.Perm (Fin 5) → ℝ := fun σ ↦ if c₂ σ = 1 then 1 else 0
  let v₄ : Equiv.Perm (Fin 5) → ℝ := fun σ ↦ if c₂ σ = 4 then 1 else 0
  let z : Equiv.Perm (Fin 5) → ℝ := fun σ ↦ if c₁ σ = 2 ∧ c₂ σ = 1 then 1 else 0
  let a : ℝ := ∑ σ : Equiv.Perm (Fin 5), w.weights σ * z σ
  have prob_eq : ∀ (S : Finset (Fin 5)) (hne : S.Nonempty) (i : Fin 5), i ∈ S →
      ∑ σ : Equiv.Perm (Fin 5),
          w.weights σ * (if topChoice σ S hne = i then (1 : ℝ) else 0) =
        choiceProbOfWeights w.weights S i := fun S hne i hi ↦ by
    rw [choiceProbOfWeights_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hi h)]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp only [forall_le_iff_eq_topChoice σ hne hi, eq_comm]; split_ifs <;> ring
  have hsum_u₁ : ∑ σ, w.weights σ * u₁ σ = 1 / 2 :=
    (prob_eq pastAssortment1 hne1 2 (by simp [pastAssortment1_def])).trans h12
  have hsum_v₁ : ∑ σ, w.weights σ * v₁ σ = 1 / 2 :=
    (prob_eq pastAssortment2 hne2 1 (by simp [pastAssortment2_def])).trans h21
  have hsum_v₄ : ∑ σ, w.weights σ * v₄ σ = 1 / 2 :=
    (prob_eq pastAssortment2 hne2 4 (by simp [pastAssortment2_def])).trans h24
  have ha0 : 0 ≤ a := Finset.sum_nonneg fun σ _ ↦
    mul_nonneg (w.weights_nonneg σ) (by dsimp [z]; split_ifs <;> norm_num)
  have ha1 : a ≤ 1 / 2 := by
    rw [← hsum_u₁]
    refine Finset.sum_le_sum fun σ _ ↦ mul_le_mul_of_nonneg_left ?_ (w.weights_nonneg σ)
    dsimp [z, u₁]; split_ifs with hz hu; exacts [le_rfl, absurd hz.1 hu, by norm_num, le_rfl]
  have zero_of_p0 : ∀ (S : Finset (Fin 5)) (hne : S.Nonempty) (i : Fin 5),
      i ∈ S → choiceProbOfWeights w.weights S i = 0 →
        ∀ σ, w.weights σ ≠ 0 → topChoice σ S hne ≠ i := by
    intro S hne i hi hzero σ hwσ htop
    have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg fun τ _ ↦ mul_nonneg (w.weights_nonneg τ)
      (by split_ifs <;> norm_num)).mp ((prob_eq S hne i hi).trans hzero) σ (Finset.mem_univ σ)
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd htop h), mul_one] at hterm0; exact hwσ hterm0
  have hc₁ : ∀ σ, w.weights σ ≠ 0 → c₁ σ = 2 ∨ c₁ σ = 3 := fun σ hwσ ↦ by
    have hne0 := zero_of_p0 pastAssortment1 hne1 0 (by simp [pastAssortment1_def]) h10 σ hwσ
    have hm : c₁ σ ∈ ({0, 2, 3} : Finset (Fin 5)) := pastAssortment1_def ▸ topChoice_mem σ hne1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h | h | h; exacts [absurd h hne0, Or.inl h, Or.inr h]
  have hc₂ : ∀ σ, w.weights σ ≠ 0 → c₂ σ = 1 ∨ c₂ σ = 4 := fun σ hwσ ↦ by
    have hne0 := zero_of_p0 pastAssortment2 hne2 0 (by simp [pastAssortment2_def]) h20 σ hwσ
    have hne3 := zero_of_p0 pastAssortment2 hne2 3 (by simp [pastAssortment2_def]) h23 σ hwσ
    have hm : c₂ σ ∈ ({0, 1, 3, 4} : Finset (Fin 5)) := pastAssortment2_def ▸ topChoice_mem σ hne2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h | h | h | h; exacts [absurd h hne0, Or.inl h, absurd h hne3, Or.inr h]
  refine ⟨a, ⟨ha0, ha1⟩, ?_, ?_⟩
  · rw [assortmentRev_def, sum_mul_choiceProbOfWeights storeRevenues w.weights hneN]
    have hpt : ∀ σ, w.weights σ * (-30 * u₁ σ + 31 * v₁ σ + 40 * v₄ σ + 9 * z σ) ≤
        w.weights σ * storeRevenues (topChoice σ newAssortment hneN) := fun σ ↦ by
      by_cases hwσ : w.weights σ = 0
      · simp [hwσ]
      · refine mul_le_mul_of_nonneg_left ?_ (w.weights_nonneg σ)
        let tN := topChoice σ newAssortment hneN
        have htN : tN = 0 ∨ tN = 2 ∨ tN = 3 ∨ tN = 4 := by
          simpa [tN, newAssortment_def] using topChoice_mem σ hneN
        change -30 * u₁ σ + 31 * v₁ σ + 40 * v₄ σ + 9 * z σ ≤ storeRevenues tN
        rcases hc₁ σ hwσ with h1 | h1
        · have hlhs : -30 * u₁ σ + 31 * v₁ σ + 40 * v₄ σ + 9 * z σ = 10 := by
            rcases hc₂ σ hwσ with h2 | h2 <;> simp [u₁, v₁, v₄, z, h1, h2] <;> norm_num
          have ht0 : tN ≠ 0 := topChoice_ne_of_le hneN (j := 2) (by simp [newAssortment_def])
            (by decide) (h1 ▸ le_apply_topChoice σ hne1 (by simp [pastAssortment1_def]))
          rw [hlhs]
          rcases htN with ht | ht | ht | ht
          · exact absurd ht ht0
          · rw [ht]; norm_num [storeRevenues_def]
          · rw [ht]; norm_num [storeRevenues_def]
          · rw [ht]; norm_num [storeRevenues_def]
        · have ht0 : tN ≠ 0 := topChoice_ne_of_le hneN (j := 3) (by simp [newAssortment_def])
            (by decide) (h1 ▸ le_apply_topChoice σ hne1 (by simp [pastAssortment1_def]))
          have ht2 : tN ≠ 2 := topChoice_ne_of_le hneN (j := 3) (by simp [newAssortment_def])
            (by decide) (h1 ▸ le_apply_topChoice σ hne1 (by simp [pastAssortment1_def]))
          rcases hc₂ σ hwσ with h2 | h2
          · have hlhs : -30 * u₁ σ + 31 * v₁ σ + 40 * v₄ σ + 9 * z σ = 31 := by
              simp [u₁, v₁, v₄, z, h1, h2]
            rw [hlhs]
            rcases htN with ht | ht | ht | ht
            · exact absurd ht ht0
            · exact absurd ht ht2
            · rw [ht]; norm_num [storeRevenues_def]
            · rw [ht]; norm_num [storeRevenues_def]
          · have hlhs : -30 * u₁ σ + 31 * v₁ σ + 40 * v₄ σ + 9 * z σ = 40 := by
              simp [u₁, v₁, v₄, z, h1, h2]
            have ht3 : tN ≠ 3 := topChoice_ne_of_le hneN (j := 4) (by simp [newAssortment_def])
              (by decide) (h2 ▸ le_apply_topChoice σ hne2 (by simp [pastAssortment2_def]))
            rw [hlhs]
            rcases htN with ht | ht | ht | ht
            · exact absurd ht ht0
            · exact absurd ht ht2
            · exact absurd ht ht3
            · rw [ht]; norm_num [storeRevenues_def]
    have hexp : ∀ σ, w.weights σ * (-30 * u₁ σ + 31 * v₁ σ + 40 * v₄ σ + 9 * z σ) =
        -30 * (w.weights σ * u₁ σ) + 31 * (w.weights σ * v₁ σ) +
          40 * (w.weights σ * v₄ σ) + 9 * (w.weights σ * z σ) := fun _ ↦ by ring
    have hsum_lhs :
        ∑ σ, w.weights σ * (-30 * u₁ σ + 31 * v₁ σ + 40 * v₄ σ + 9 * z σ) =
          41 / 2 + 9 * a := by
      simp only [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_u₁, hsum_v₁, hsum_v₄, a]
      ring
    linarith [Finset.sum_le_sum fun σ (_ : σ ∈ Finset.univ) ↦ hpt σ]
  · rw [assortmentRev_def, sum_mul_choiceProbOfWeights storeRevenues w.weights hne34]
    have hpt : ∀ σ, w.weights σ * (31 * v₁ σ + 40 * v₄ σ - 31 * z σ) ≤
        w.weights σ * storeRevenues (topChoice σ ({0, 3, 4} : Finset (Fin 5)) hne34) :=
      fun σ ↦ by
        by_cases hwσ : w.weights σ = 0
        · simp [hwσ]
        · refine mul_le_mul_of_nonneg_left ?_ (w.weights_nonneg σ)
          let t34 := topChoice σ ({0, 3, 4} : Finset (Fin 5)) hne34
          have ht34 : t34 = 0 ∨ t34 = 3 ∨ t34 = 4 := by
            simpa [t34] using topChoice_mem σ hne34
          change 31 * v₁ σ + 40 * v₄ σ - 31 * z σ ≤ storeRevenues t34
          rcases hc₂ σ hwσ with h2 | h2
          · rcases hc₁ σ hwσ with h1 | h1
            · have hlhs : 31 * v₁ σ + 40 * v₄ σ - 31 * z σ = 0 := by simp [v₁, v₄, z, h1, h2]
              rw [hlhs]; exact storeRevenues_nonneg _
            · have hlhs : 31 * v₁ σ + 40 * v₄ σ - 31 * z σ = 31 := by simp [v₁, v₄, z, h1, h2]
              have ht0 : t34 ≠ 0 := topChoice_ne_of_le hne34 (j := 3) (by simp) (by decide)
                (h1 ▸ le_apply_topChoice σ hne1 (by simp [pastAssortment1_def]))
              rw [hlhs]
              rcases ht34 with ht | ht | ht
              · exact absurd ht ht0
              · rw [ht]; norm_num [storeRevenues_def]
              · rw [ht]; norm_num [storeRevenues_def]
          · have hlhs : 31 * v₁ σ + 40 * v₄ σ - 31 * z σ = 40 := by
              rcases hc₁ σ hwσ with h1 | h1 <;> simp [v₁, v₄, z, h1, h2]
            have ht0 : t34 ≠ 0 := topChoice_ne_of_le hne34 (j := 4) (by simp) (by decide)
              (h2 ▸ le_apply_topChoice σ hne2 (by simp [pastAssortment2_def]))
            have ht3 : t34 ≠ 3 := topChoice_ne_of_le hne34 (j := 4) (by simp) (by decide)
              (h2 ▸ le_apply_topChoice σ hne2 (by simp [pastAssortment2_def]))
            rw [hlhs]
            rcases ht34 with ht | ht | ht
            · exact absurd ht ht0
            · exact absurd ht ht3
            · rw [ht]; norm_num [storeRevenues_def]
    have hexp : ∀ σ, w.weights σ * (31 * v₁ σ + 40 * v₄ σ - 31 * z σ) =
        31 * (w.weights σ * v₁ σ) + 40 * (w.weights σ * v₄ σ) -
          31 * (w.weights σ * z σ) := fun _ ↦ by ring
    have hsum_lhs :
        ∑ σ, w.weights σ * (31 * v₁ σ + 40 * v₄ σ - 31 * z σ) = 71 / 2 - 31 * a := by
      simp only [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        hsum_v₁, hsum_v₄, a]; ring
    linarith [Finset.sum_le_sum fun σ (_ : σ ∈ Finset.univ) ↦ hpt σ]

/-- Every RUM model consistent with the historical store data has optimal nominal expected revenue
at least `191 / 8 = 23.875`. -/
theorem le_nominalOpt_storeData {P : Finset (Fin 5) → Fin 5 → ℝ}
    (hP : P ∈ storeDataUncertaintySet) :
    191 / 8 ≤ nominalOpt (assortments 4) (assortmentRev storeRevenues) P := by
  obtain ⟨a, _, hnew, h34⟩ := exists_cell_weight_bounds hP
  have hbdd := bddAbove_image_of_bddAbove_image2 storeData_bddAbove hP
  linarith [le_nominalOpt hbdd newAssortment_mem_assortments,
    le_nominalOpt hbdd (show ({0, 3, 4} : Finset (Fin 5)) ∈ assortments 4 by simp)]

/-- Min-max nominal expected revenue over `storeDataUncertaintySet` equals `191 / 8 = 23.875`. -/
theorem minmaxVal_storeData :
    minmaxVal (assortments 4) storeDataUncertaintySet (assortmentRev storeRevenues) = 191 / 8 := by
  have hstar_mem : modelSeg (3 / 4) ∈ storeDataUncertaintySet :=
    modelSeg_mem_storeData ⟨by norm_num, by norm_num⟩
  have hstar_opt : nominalOpt (assortments 4) (assortmentRev storeRevenues) (modelSeg (3 / 4)) =
      191 / 8 := by rw [nominalOpt_modelSeg ⟨by norm_num, by norm_num⟩]; norm_num
  have hmin : IsMinOn (nominalOpt (assortments 4) (assortmentRev storeRevenues))
      storeDataUncertaintySet (modelSeg (3 / 4)) :=
    isMinOn_iff.mpr fun _ hP ↦ hstar_opt.symm ▸ le_nominalOpt_storeData hP
  rw [IsMinOn.minmaxVal_eq hstar_mem hmin, hstar_opt]

/-- Lower threshold `η̲` for nonemptiness of `U_η` in the four-product case study equals
`191 / 8 = 23.875`. -/
theorem etaLower_storeData :
    etaLower (assortments 4) storeDataUncertaintySet (assortmentRev storeRevenues) = 191 / 8 := by
  rw [etaLower_eq_minmaxVal (assortments_nonempty 4) storeDataUncertaintySet_nonempty
      isCompact_storeDataUncertaintySet storeData_bddAbove storeData_lsc, minmaxVal_storeData]

/-- `U_η` in the four-product case study is nonempty if and only if `191 / 8 ≤ η`. -/
theorem storeData_reducedUncertaintySet_nonempty_iff (η : ℝ) :
    (reducedUncertaintySet (assortments 4) storeDataUncertaintySet
      (assortmentRev storeRevenues) η).Nonempty ↔ 191 / 8 ≤ η := by
  rw [reducedUncertaintySet_nonempty_iff (assortments_nonempty 4) storeDataUncertaintySet_nonempty
      isCompact_storeDataUncertaintySet storeData_bddAbove storeData_lsc η, minmaxVal_storeData]

/-- For `40 ≤ η`, the reduced uncertainty set coincides with `storeDataUncertaintySet`. -/
theorem storeData_reducedUncertaintySet_eq_self {η : ℝ} (hη : 40 ≤ η) :
    reducedUncertaintySet (assortments 4) storeDataUncertaintySet
      (assortmentRev storeRevenues) η = storeDataUncertaintySet :=
  reducedUncertaintySet_eq_self_of_le fun _ hP _ hS ↦
    (assortmentRev_le_of_forall_le storeRevenues_le_four hS (storeData_subset_rumModels hP)).trans
      hη

/-- Value of human expertise in the four-product case study equals `23 / 8 = 2.875`. -/
theorem valueOfHumanExpertise_storeData :
    valueOfHumanExpertise (assortments 4) storeDataUncertaintySet
      (assortmentRev storeRevenues) = 23 / 8 := by
  rw [valueOfHumanExpertise_eq_minimaxGap (assortments_nonempty 4) (isCompact_assortments 4)
      storeDataUncertaintySet_nonempty isCompact_storeDataUncertaintySet
      storeData_bddBelow storeData_bddAbove storeData_usc storeData_lsc
      convex_storeDataUncertaintySet
      (fun S _ ↦ convexOn_assortmentRev storeRevenues S convex_storeDataUncertaintySet),
    minmaxVal_storeData, robustVal_storeData]
  norm_num

/-! #### Exact nominal curve of `{0, 2, 3, 4}` and optimality phase transition at `304 / 9` -/

private lemma modelSeg_mem_reducedUncertaintySet {u : ℝ} (η : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (h1 : 71 / 2 - 31 / 2 * u ≤ η) (h2 : 41 / 2 + 9 / 2 * u ≤ η) :
    modelSeg u ∈ reducedUncertaintySet (assortments 4) storeDataUncertaintySet
      (assortmentRev storeRevenues) η := by
  rw [mem_reducedUncertaintySet_iff_nominalOpt_le (assortments_nonempty 4)
      (bddAbove_image_of_bddAbove_image2 storeData_bddAbove (modelSeg_mem_storeData hu)),
    nominalOpt_modelSeg hu]
  exact ⟨modelSeg_mem_storeData hu, max_le h1 h2⟩

/-- Unconstrained worst-case expected revenue of `newAssortment = {0, 2, 3, 4}` over
`storeDataUncertaintySet` is `41 / 2 = 20.50`. -/
theorem worstCaseVal_newAssortment :
    worstCaseVal storeDataUncertaintySet (assortmentRev storeRevenues) newAssortment = 41 / 2 := by
  have hb7 : assortmentRev storeRevenues newAssortment modelBase = 41 / 2 := by
    rw [newAssortment_def]; exact assortmentRev_modelBase_eight.2.2.2.2.2.2.1
  refine (IsMinOn.worstCaseVal_eq modelBase_mem_storeData <|
    isMinOn_iff.mpr fun _ hP ↦ ?_).trans hb7
  obtain ⟨a, ⟨ha, _⟩, hnew, _⟩ := exists_cell_weight_bounds hP
  rw [hb7]; linarith

/-- Exact closed-form nominal curve of `newAssortment = {0, 2, 3, 4}` for all `η ≥ 191 / 8`:
`max (41 / 2) ((955 - 9 * η) / 31)`. -/
theorem nominalCurveVal_newAssortment {η : ℝ} (hη : 191 / 8 ≤ η) :
    nominalCurveVal (assortments 4) storeDataUncertaintySet (assortmentRev storeRevenues)
      newAssortment η = max (41 / 2) ((955 - 9 * η) / 31) := by
  have hUη_ne := (storeData_reducedUncertaintySet_nonempty_iff η).mpr hη
  have hbdd := bddBelow_nominalCurveVal_image storeData_bddBelow newAssortment_mem_assortments η
  refine le_antisymm ?_ ?_
  · by_cases hhi : η ≤ 71 / 2
    · set u : ℝ := (71 - 2 * η) / 31
      have hu : u ∈ Set.Icc (0 : ℝ) 1 := ⟨by dsimp [u]; linarith, by dsimp [u]; linarith⟩
      have hu_mem := modelSeg_mem_reducedUncertaintySet η hu (by dsimp [u]; linarith)
        (by dsimp [u]; linarith)
      have hval : assortmentRev storeRevenues newAssortment (modelSeg u) = (955 - 9 * η) / 31 := by
        rw [assortmentRev_modelSeg, newAssortment_def, assortmentRev_modelBase_eight.2.2.2.2.2.2.1,
          assortmentRev_modelAlt_eight.2.2.2.2.2.2.1]
        dsimp [u]; ring
      exact (nominalCurveVal_le hbdd hu_mem).trans (hval.le.trans (le_max_right _ _))
    · have h0_mem := modelSeg_mem_reducedUncertaintySet η (u := 0) ⟨by norm_num, by norm_num⟩
        (by linarith) (by linarith)
      have hval : assortmentRev storeRevenues newAssortment (modelSeg 0) = 41 / 2 := by
        rw [assortmentRev_modelSeg, newAssortment_def, assortmentRev_modelBase_eight.2.2.2.2.2.2.1]
        ring
      exact (nominalCurveVal_le hbdd h0_mem).trans (hval.le.trans (le_max_left _ _))
  · refine (le_nominalCurveVal_iff hUη_ne hbdd).mpr fun P hP ↦ ?_
    rcases mem_reducedUncertaintySet_iff.mp hP with ⟨hPU, hPle⟩
    obtain ⟨a, ⟨ha, _⟩, hnew, h34⟩ := exists_cell_weight_bounds hPU
    have h34_le := hPle {0, 3, 4} (by simp)
    exact max_le (by linarith) (by linarith)

/-- At `η = 191 / 8`, `newAssortment` attains worst-case expected revenue `191 / 8 = 23.875`. -/
theorem nominalCurveVal_newAssortment_at_min :
    nominalCurveVal (assortments 4) storeDataUncertaintySet (assortmentRev storeRevenues)
      newAssortment (191 / 8) = 191 / 8 := by
  rw [nominalCurveVal_newAssortment le_rfl]; norm_num

/-- At `η = 30`, `newAssortment` attains worst-case expected revenue `685 / 31 ≈ 22.10`. -/
theorem nominalCurveVal_newAssortment_thirty :
    nominalCurveVal (assortments 4) storeDataUncertaintySet (assortmentRev storeRevenues)
      newAssortment 30 = 685 / 31 := by
  rw [nominalCurveVal_newAssortment (by norm_num)]; norm_num

/-- For every `η ∈ [191 / 8, 304 / 9)`, `newAssortment` strictly outperforms the best past
assortment's revenue `21` on `U_η`. -/
theorem nominalCurveVal_newAssortment_gt_twenty_one {η : ℝ} (hη_lo : 191 / 8 ≤ η)
    (hη_hi : η < 304 / 9) :
    21 < nominalCurveVal (assortments 4) storeDataUncertaintySet (assortmentRev storeRevenues)
      newAssortment η := by
  rw [nominalCurveVal_newAssortment hη_lo]; exact lt_max_of_lt_right (by linarith)

private lemma nominalCurveVal_34_le_of_le_twenty_five {η : ℝ} (hη_lo : 191 / 8 ≤ η)
    (hη_hi : η ≤ 25) :
    nominalCurveVal (assortments 4) storeDataUncertaintySet (assortmentRev storeRevenues)
      ({0, 3, 4} : Finset (Fin 5)) η ≤ (955 - 31 * η) / 9 := by
  have hbdd := bddBelow_nominalCurveVal_image storeData_bddBelow
    (show ({0, 3, 4} : Finset (Fin 5)) ∈ assortments 4 by simp) η
  set u : ℝ := (2 * η - 41) / 9
  have hu : u ∈ Set.Icc (0 : ℝ) 1 := ⟨by dsimp [u]; linarith, by dsimp [u]; linarith⟩
  have hu_mem := modelSeg_mem_reducedUncertaintySet η hu (by dsimp [u]; linarith)
    (by dsimp [u]; linarith)
  have hval : assortmentRev storeRevenues ({0, 3, 4} : Finset (Fin 5)) (modelSeg u) =
      (955 - 31 * η) / 9 := by
    rw [assortmentRev_modelSeg, assortmentRev_modelBase_eight.2.2.2.1,
      assortmentRev_modelAlt_eight.2.2.2.1]
    dsimp [u]; ring
  exact (nominalCurveVal_le hbdd hu_mem).trans hval.le

private lemma nominalCurveVal_34_le_twenty_of_ge_twenty_five {η : ℝ} (hη : 25 ≤ η) :
    nominalCurveVal (assortments 4) storeDataUncertaintySet (assortmentRev storeRevenues)
      ({0, 3, 4} : Finset (Fin 5)) η ≤ 20 := by
  have hbdd := bddBelow_nominalCurveVal_image storeData_bddBelow
    (show ({0, 3, 4} : Finset (Fin 5)) ∈ assortments 4 by simp) η
  have h1_mem := modelSeg_mem_reducedUncertaintySet η (u := 1) ⟨by norm_num, by norm_num⟩
    (by linarith) (by linarith)
  have hval : assortmentRev storeRevenues ({0, 3, 4} : Finset (Fin 5)) (modelSeg 1) = 20 := by
    rw [assortmentRev_modelSeg, assortmentRev_modelAlt_eight.2.2.2.1]; ring
  exact (nominalCurveVal_le hbdd h1_mem).trans hval.le

private lemma nominalCurveVal_other_six_le_twenty_one {η : ℝ} (hη : 191 / 8 ≤ η)
    {S : Finset (Fin 5)} (h0 : (0 : Fin 5) ∈ S) (h4 : (4 : Fin 5) ∈ S)
    (hne34 : S ≠ {0, 3, 4}) (hneN : S ≠ newAssortment) :
    nominalCurveVal (assortments 4) storeDataUncertaintySet (assortmentRev storeRevenues) S η ≤
      21 := by
  have hs_mem := modelSeg_mem_reducedUncertaintySet η (u := 3 / 4) ⟨by norm_num, by norm_num⟩
    (by linarith) (by linarith)
  rcases assortmentRev_modelBase_eight with ⟨hb1, hb2, hb3, _, hb5, hb6, _, hb8⟩
  rcases assortmentRev_modelAlt_eight with ⟨ha1, ha2, ha3, _, ha5, ha6, _, ha8⟩
  have hle : ∀ T : Finset (Fin 5), (0 : Fin 5) ∈ T → (4 : Fin 5) ∈ T →
      (T ≠ {0, 3, 4} → T ≠ newAssortment → assortmentRev storeRevenues T (modelSeg (3 / 4)) ≤ 21) :=
    fun T hT0 hT4 ↦ forall_assortments_four_mem
      (fun T ↦ T ≠ {0, 3, 4} → T ≠ newAssortment →
        assortmentRev storeRevenues T (modelSeg (3 / 4)) ≤ 21)
      (fun _ _ ↦ by rw [assortmentRev_modelSeg, hb1, ha1]; norm_num)
      (fun _ _ ↦ by rw [assortmentRev_modelSeg, hb2, ha2]; norm_num)
      (fun _ _ ↦ by rw [assortmentRev_modelSeg, hb3, ha3]; norm_num)
      (fun h _ ↦ absurd rfl h)
      (fun _ _ ↦ by rw [assortmentRev_modelSeg, hb5, ha5]; norm_num)
      (fun _ _ ↦ by rw [assortmentRev_modelSeg, hb6, ha6]; norm_num)
      (fun _ h ↦ absurd newAssortment_def.symm h)
      (fun _ _ ↦ by rw [assortmentRev_modelSeg, hb8, ha8]; norm_num) hT0 hT4
  exact (nominalCurveVal_le (bddBelow_nominalCurveVal_image storeData_bddBelow
    (mem_assortments_iff.mpr h0) η) hs_mem).trans (hle S h0 h4 hne34 hneN)

/-- For all `η ∈ [191 / 8, 304 / 9]`, `newAssortment = {0, 2, 3, 4}` maximizes the nominal curve
over all feasible assortments `assortments 4`. -/
theorem isMaxOn_newAssortment_of_le {η : ℝ} (hη_lo : 191 / 8 ≤ η) (hη_hi : η ≤ 304 / 9) :
    IsMaxOn (fun S ↦ nominalCurveVal (assortments 4) storeDataUncertaintySet
      (assortmentRev storeRevenues) S η) (assortments 4) newAssortment := by
  have hUη_ne := (storeData_reducedUncertaintySet_nonempty_iff η).mpr hη_lo
  have hvalN : nominalCurveVal (assortments 4) storeDataUncertaintySet
      (assortmentRev storeRevenues) newAssortment η = (955 - 9 * η) / 31 := by
    rw [nominalCurveVal_newAssortment hη_lo, max_eq_right (by linarith)]
  refine isMaxOn_iff.mpr fun S hS ↦ ?_
  rw [hvalN]
  refine (nominalCurveVal_assortmentRev_le_insert storeRevenues_nonneg storeRevenues_le_four
    storeData_subset_rumModels hUη_ne hS).trans ?_
  by_cases hN : insert 4 S = newAssortment
  · rw [hN, hvalN]
  · by_cases h34 : insert 4 S = ({0, 3, 4} : Finset (Fin 5))
    · rw [h34]
      by_cases h25 : η ≤ 25
      · exact (nominalCurveVal_34_le_of_le_twenty_five hη_lo h25).trans (by linarith)
      · exact (nominalCurveVal_34_le_twenty_of_ge_twenty_five (by linarith)).trans (by linarith)
    · exact (nominalCurveVal_other_six_le_twenty_one hη_lo
        (mem_assortments_iff.mp (insert_mem_assortments hS 4))
        (Finset.mem_insert_self 4 S) h34 hN).trans (by linarith)

/-- Exact reduced robust value `(955 - 9 * η) / 31` for all `η ∈ [191 / 8, 304 / 9]`. -/
theorem reducedRobustVal_storeData_of_le {η : ℝ} (hη_lo : 191 / 8 ≤ η) (hη_hi : η ≤ 304 / 9) :
    reducedRobustVal (assortments 4) storeDataUncertaintySet (assortmentRev storeRevenues) η =
      (955 - 9 * η) / 31 := by
  rw [IsMaxOn.reducedRobustVal_eq newAssortment_mem_assortments
      (isMaxOn_newAssortment_of_le hη_lo hη_hi),
    nominalCurveVal_newAssortment hη_lo, max_eq_right (by linarith)]

/-- For all `η ≥ 304 / 9`, `pastAssortment2 = {0, 1, 3, 4}` maximizes the nominal curve over all
feasible assortments `assortments 4`. -/
theorem isMaxOn_pastAssortment2_of_ge {η : ℝ} (hη : 304 / 9 ≤ η) :
    IsMaxOn (fun S ↦ nominalCurveVal (assortments 4) storeDataUncertaintySet
      (assortmentRev storeRevenues) S η) (assortments 4) pastAssortment2 := by
  have hη_lo : (191 / 8 : ℝ) ≤ η := by linarith
  have hUη_ne := (storeData_reducedUncertaintySet_nonempty_iff η).mpr hη_lo
  refine isMaxOn_iff.mpr fun S hS ↦ ?_
  rw [nominalCurveVal_pastAssortment2 hUη_ne]
  refine (nominalCurveVal_assortmentRev_le_insert storeRevenues_nonneg storeRevenues_le_four
    storeData_subset_rumModels hUη_ne hS).trans ?_
  by_cases hN : insert 4 S = newAssortment
  · rw [hN, nominalCurveVal_newAssortment hη_lo]; exact max_le (by norm_num) (by linarith)
  · by_cases h34 : insert 4 S = ({0, 3, 4} : Finset (Fin 5))
    · rw [h34]
      exact (nominalCurveVal_34_le_twenty_of_ge_twenty_five (by linarith)).trans (by norm_num)
    · exact nominalCurveVal_other_six_le_twenty_one hη_lo
        (mem_assortments_iff.mp (insert_mem_assortments hS 4))
        (Finset.mem_insert_self 4 S) h34 hN

/-- Exact reduced robust value `21` for all `η ≥ 304 / 9`. -/
theorem reducedRobustVal_storeData_of_ge {η : ℝ} (hη : 304 / 9 ≤ η) :
    reducedRobustVal (assortments 4) storeDataUncertaintySet (assortmentRev storeRevenues) η =
      21 := by
  have hUη_ne := (storeData_reducedUncertaintySet_nonempty_iff η).mpr (by linarith)
  rw [IsMaxOn.reducedRobustVal_eq pastAssortment2_mem_assortments
      (isMaxOn_pastAssortment2_of_ge hη), nominalCurveVal_pastAssortment2 hUη_ne]

end FourProductCaseStudy

end Papers.arxiv_2608_26051
