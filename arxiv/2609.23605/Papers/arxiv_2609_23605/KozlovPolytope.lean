module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Snellman, "Hilbert functions over the
   exterior algebra and f-vectors in higher rank I: Amata-Crupi monomial modules, Kozlov
   polytopes, and r-vectors of simplicial complexes", arXiv:2609.23605,
   https://arxiv.org/abs/2609.23605. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_23605.PermissiveConvention
public import Papers.arxiv_2609_23605.ExteriorModule
public import Mathlib.Data.Set.Card

import Papers.arxiv_2609_23605.KozlovMatrix
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# ff-Vectors, Indicator Modules, the Kozlov Polytope Theorem, and Dimension Formula

Formalization of Sections 7 and 8 (`sec-combinatorial`, `sec-main`) of `arXiv:2609.23605`
(`exterior-convex_article1_latest.tex`):

- **Section 7 (`sec-combinatorial`)**: `ffVec` (`def-ffvector`), `ex_ffvector` (`ex-ffvector`),
  `indicatorSubmodule` and `indicatorModule` (`def-indicator-module`), graded direct-sum splitting
  `quotientDirectSumEquiv`, `quotientDirectSumEquiv_mem_piece_iff`, `quotientDirectSumPieceEquiv`,
  `idealQuotientHilbertSeries`, `quotientHilbertSeries_directSumSubmodule`,
  `quotientHilbertFn_ids_eq_faceCount_initialIdeal`, `hilbertFVec`, `hilbertFVec_indicatorSubmodule`
  (`prop-splitting`), and sumset identifications
  `properMonomialHilbertFVecSet_eq_ffVecSet`, `properIdsHilbertFVecSet_eq_ffVecSet`,
  `ffVecSet_eq_minkowski_sum` (`prop-sumset`).
- **Section 8 (`sec-main`)**: `kozlovPolytope`, projected right-angle comparison (`eq:koz-as-ra`),
  convex-hull rules (`lem-convex`), the main Kozlov polytope theorem (`thm-main`), shift
  normalization (`cor-normalization`), boundary and permissive edge cases (`prop-edge-cases`),
  worked `n = 3, r = 2, d = (0, 1)` example (`ex-worked`), and dimension formula (`prop-dimension`).

## Formalization Notes

None.
-/

public section

open Set Finset ExteriorAlgebra
open scoped Pointwise DirectSum LaurentPolynomial

namespace Papers.arxiv_2609_23605

/-! ### Private Helpers -/

private lemma mem_finset_sum_sets {ι E : Type*} [AddCommMonoid E] (s : Finset ι)
    (A : ι → Set E) {x : E} :
    x ∈ ∑ i ∈ s, A i ↔ ∃ f : ι → E, (∀ i ∈ s, f i ∈ A i) ∧ ∑ i ∈ s, f i = x := by
  classical
  induction s using Finset.induction generalizing x with
  | empty => simp [eq_comm]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Set.mem_add]
    refine ⟨fun ⟨y, hy, z, hz, h⟩ ↦ ?_, fun ⟨f, hf, hfx⟩ ↦ ⟨f a, hf a (Finset.mem_insert_self a s),
      ∑ i ∈ s, f i, (ih (x := ∑ i ∈ s, f i)).mpr
        ⟨f, fun i hi ↦ hf i (Finset.mem_insert_of_mem hi), rfl⟩,
      hfx ▸ (Finset.sum_insert ha).symm⟩⟩
    subst h; obtain ⟨f, hf, rfl⟩ := (ih (x := z)).mp hz
    refine ⟨fun i ↦ if i = a then y else f i, fun i hi ↦ ?_, ?_⟩
    · rcases Finset.mem_insert.mp hi with rfl | his
      · simpa using hy
      · have hne : i ≠ a := fun h ↦ ha (h ▸ his); simpa [hne] using hf i his
    · rw [Finset.sum_insert ha, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]; congr 1
      exact Finset.sum_congr rfl fun i his ↦ by
        have hne : i ≠ a := fun h ↦ ha (h ▸ his); simp [hne]

private lemma linearMap_image_finset_sum {ι E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (L : E →ₗ[ℝ] F) (s : Finset ι) (A : ι → Set E) :
    L '' (∑ i ∈ s, A i) = ∑ i ∈ s, L '' A i := by
  ext y; simp only [Set.mem_image, mem_finset_sum_sets]
  refine ⟨fun ⟨_, ⟨f, hf, rfl⟩, hy⟩ ↦ ⟨fun i ↦ L (f i), fun i hi ↦ ⟨f i, hf i hi, rfl⟩,
    (map_sum L f s).symm.trans hy⟩, fun ⟨g, hg, hgy⟩ ↦ ?_⟩
  choose f hf using fun i (hi : i ∈ s) ↦ hg i hi; classical
  exact ⟨∑ i ∈ s, if hi : i ∈ s then f i hi else 0,
    ⟨fun i ↦ if hi : i ∈ s then f i hi else 0, fun i hi ↦ by simp [hi, (hf i hi).1], rfl⟩,
    by rw [map_sum, ← hgy]; exact Finset.sum_congr rfl fun i hi ↦ by simp [hi, (hf i hi).2]⟩

private lemma shiftLinearMap_congr {m N d₁ d₂ : ℕ} (hd : d₁ = d₂) (h₁ : d₁ + m ≤ N)
    (h₂ : d₂ + m ≤ N) : shiftLinearMap d₁ h₁ = shiftLinearMap d₂ h₂ := by subst hd; rfl
private lemma shiftLinearMap_add_const_finset_sum {n r : ℕ} (d : Fin r → ℕ) (c N : ℕ)
    (hN : ∀ i, d i + n ≤ N) (S : Set (EuclideanSpace ℝ (Fin (n + 1)))) :
    (∑ i : Fin r, shiftLinearMap (d i + c) (by have := hN i; omega) '' S) =
      shiftLinearMap c (by omega : c + (N + 1) ≤ N + c + 1) ''
        (∑ i : Fin r, shiftLinearMap (d i) (by have := hN i; omega) '' S) := by
  rw [linearMap_image_finset_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Set.image_image]
  change (shiftLinearMap (d i + c) (by have := hN i; omega) : _ → _) '' S =
    ((shiftLinearMap c (by omega)).comp (shiftLinearMap (d i) (by have := hN i; omega)) :
      _ → _) '' S
  rw [shiftLinearMap_comp, shiftLinearMap_congr (Nat.add_comm (d i) c)]
private lemma finset_sum_add_const_image {ι E : Type*} [AddCommMonoid E] (s : Finset ι)
    (A : ι → Set E) (t : ι → E) :
    ∑ i ∈ s, (fun x ↦ x + t i) '' A i = (fun x ↦ x + ∑ i ∈ s, t i) '' (∑ i ∈ s, A i) := by
  have himg : ∀ (S : Set E) (c : E), (fun x ↦ x + c) '' S = S + {c} := fun S c ↦ by ext; simp
  have hsing : ∀ u : Finset ι, (∑ i ∈ u, ({t i} : Set E)) = {∑ i ∈ u, t i} := fun u ↦ by
    classical induction u using Finset.induction with
    | empty => rfl
    | @insert a u ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, Set.singleton_add_singleton]
  simp_rw [himg, Finset.sum_add_distrib, hsing]
private lemma convex_coord_eq_kp {N : ℕ} (i : Fin N) (c : ℝ) :
    Convex ℝ {x : EuclideanSpace ℝ (Fin N) | x i = c} := fun _ hx _ hy _ _ _ _ hab ↦ by
  simp only [mem_ofPred_eq, WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_smul, Pi.smul_apply,
    smul_eq_mul] at hx hy ⊢; rw [hx, hy, ← add_mul, hab, one_mul]
private lemma isSimplicialComplex_top (n : ℕ) :
    IsSimplicialComplex (⊤ : LowerSet (Finset (Fin n))) := ⟨trivial, fun _ ↦ trivial⟩
private lemma kozlovSimplex_nonempty (n : ℕ) : (kozlovSimplex n).Nonempty :=
  ⟨fVec (⊤ : LowerSet (Finset (Fin n))),
    subset_convexHull ℝ _ ⟨⊤, isSimplicialComplex_top n, rfl⟩⟩
private lemma mem_kozlovSimplex_one_eq {n : ℕ} (hn : 1 ≤ n)
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ kozlovSimplex n) : x ⟨1, by omega⟩ = n := by
  refine convexHull_min ?_ (convex_coord_eq_kp (N := n + 1) ⟨1, by omega⟩ (n : ℝ)) hx
  rintro _ ⟨Δ, hΔ, rfl⟩; exact fVec_succ_zero_of_isSimplicialComplex hn hΔ

private lemma vectorSpan_add_eq_sup {E : Type*} [AddCommGroup E] [Module ℝ E]
    {A B : Set E} (hA : A.Nonempty) (hB : B.Nonempty) :
    vectorSpan ℝ (A + B) = vectorSpan ℝ A ⊔ vectorSpan ℝ B := by
  refine le_antisymm ?_ (sup_le ?_ ?_)
  · rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨_, ⟨a₁, ha₁, b₁, hb₁, rfl⟩, _, ⟨a₂, ha₂, b₂, hb₂, rfl⟩, rfl⟩; dsimp only
    rw [show (a₁ + b₁) -ᵥ (a₂ + b₂) = (a₁ -ᵥ a₂) + (b₁ -ᵥ b₂) by simp [vsub_eq_sub]; abel]
    exact Submodule.add_mem_sup (vsub_mem_vectorSpan ℝ ha₁ ha₂) (vsub_mem_vectorSpan ℝ hb₁ hb₂)
  · obtain ⟨b₀, hb₀⟩ := hB; rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨a₁, ha₁, a₂, ha₂, rfl⟩; dsimp only
    rw [show a₁ -ᵥ a₂ = (a₁ + b₀) -ᵥ (a₂ + b₀) by simp [vsub_eq_sub]]
    exact vsub_mem_vectorSpan ℝ (Set.add_mem_add ha₁ hb₀) (Set.add_mem_add ha₂ hb₀)
  · obtain ⟨a₀, ha₀⟩ := hA; rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨b₁, hb₁, b₂, hb₂, rfl⟩; dsimp only
    rw [show b₁ -ᵥ b₂ = (a₀ + b₁) -ᵥ (a₀ + b₂) by simp [vsub_eq_sub]]
    exact vsub_mem_vectorSpan ℝ (Set.add_mem_add ha₀ hb₁) (Set.add_mem_add ha₀ hb₂)

private lemma vectorSpan_finset_sum {ι E : Type*} [AddCommGroup E] [Module ℝ E]
    (s : Finset ι) (P : ι → Set E) (hne : ∀ i ∈ s, (P i).Nonempty) :
    vectorSpan ℝ (∑ i ∈ s, P i) = ⨆ i ∈ s, vectorSpan ℝ (P i) := by
  classical
  induction s using Finset.induction with
  | empty => rw [Finset.sum_empty]; change vectorSpan ℝ ({0} : Set E) = _; simp
  | @insert a s ha ih =>
    have hne_s : (∑ i ∈ s, P i).Nonempty := by
      choose f hf using fun i (hi : i ∈ s) ↦ hne i (Finset.mem_insert_of_mem hi)
      exact ⟨∑ i ∈ s, if hi : i ∈ s then f i hi else 0, (mem_finset_sum_sets s P).mpr
        ⟨fun i ↦ if hi : i ∈ s then f i hi else 0, fun i hi ↦ by simp [hi, hf i hi], rfl⟩⟩
    rw [Finset.sum_insert ha, vectorSpan_add_eq_sup (hne a (Finset.mem_insert_self a s)) hne_s,
      ih (fun i hi ↦ hne i (Finset.mem_insert_of_mem hi)), Finset.iSup_insert]

private lemma vectorSpan_linearMap_image {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (L : E →ₗ[ℝ] F) (S : Set E) :
    vectorSpan ℝ (L '' S) = (vectorSpan ℝ S).map L := by
  rw [vectorSpan_def, vectorSpan_def, Submodule.map_span]
  congr 1; ext y; simp only [Set.mem_image, Set.mem_vsub, vsub_eq_sub]
  exact ⟨fun ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, h⟩ ↦
      ⟨a - b, ⟨a, ha, b, hb, rfl⟩, by rw [map_sub, h]⟩,
    fun ⟨_, ⟨a, ha, b, hb, rfl⟩, h⟩ ↦
      ⟨L a, ⟨a, ha, rfl⟩, L b, ⟨b, hb, rfl⟩, by rw [← map_sub, h]⟩⟩

private lemma extremePoints_image_affineMap {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (f : E →ᵃ[ℝ] F) (hf : Function.Injective f) (S : Set E) :
    (f '' S).extremePoints ℝ = f '' (S.extremePoints ℝ) := by
  have hmap : ∀ a b : E, ∀ s t : ℝ, s + t = 1 → f (s • a + t • b) = s • f a + t • f b :=
    fun a b s t hst ↦ by
      have hs : s = 1 - t := by linarith
      rw [show s • a + t • b = AffineMap.lineMap a b t by rw [AffineMap.lineMap_apply_module, hs],
        show s • f a + t • f b = AffineMap.lineMap (f a) (f b) t by
          rw [AffineMap.lineMap_apply_module, hs], AffineMap.apply_lineMap]
  ext y; refine ⟨?_, ?_⟩
  · rintro ⟨⟨x, hxS, rfl⟩, hseg⟩
    exact ⟨x, ⟨hxS, fun a ha b hb ⟨s, t, hs, ht, hst, hc⟩ ↦ hf (hseg (Set.mem_image_of_mem f ha)
      (Set.mem_image_of_mem f hb) ⟨s, t, hs, ht, hst, by rw [← hmap a b s t hst, hc]⟩)⟩, rfl⟩
  · rintro ⟨x, ⟨hxS, hseg⟩, rfl⟩
    refine ⟨Set.mem_image_of_mem f hxS, fun u hu v hv ⟨s, t, hs, ht, hst, hc⟩ ↦ ?_⟩
    rcases hu with ⟨a, haS, rfl⟩; rcases hv with ⟨b, hbS, rfl⟩
    exact congrArg f (hseg haS hbS ⟨s, t, hs, ht, hst, hf ((hmap a b s t hst).trans hc)⟩)

private lemma coeff_T_mul_laurent (n : ℤ) (p : LaurentPolynomial ℤ) (j : ℤ) :
    (LaurentPolynomial.T n * p).coeff j = p.coeff (j - n) := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    rw [mul_add, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      Finsupp.add_apply, hp, hq]
  | C_mul_T m a =>
    rw [← LaurentPolynomial.single_eq_C_mul_T, LaurentPolynomial.T,
      AddMonoidAlgebra.single_mul_single, one_mul]
    change (Finsupp.single (n + m) a) j = (Finsupp.single m a) (j - n)
    simp only [Finsupp.single_apply]
    by_cases h : n + m = j
    · rw [ite_eq_left_iff.mpr fun hc ↦ (hc h).elim,
        ite_eq_left_iff.mpr fun hc ↦ (hc (by omega)).elim]
    · rw [ite_eq_right_iff.mpr fun hc ↦ (h hc).elim,
        ite_eq_right_iff.mpr fun hc ↦ (h (by omega)).elim]

/-! ### 1. Section 7 (`sec-combinatorial`): ff-Vectors, Indicator Modules, and Splitting -/

/-- The **ff-vector** of an `r`-vector `Δ` of simplicial complexes on `Fin n` with shifts `d`
(`def-ffvector`). -/
noncomputable def ffVec {n r : ℕ} (Δ : Fin r → LowerSet (Finset (Fin n))) (d : Fin r → ℕ)
    (N : ℕ) (hN : ∀ i, d i + n ≤ N) : EuclideanSpace ℝ (Fin (N + 1)) :=
  ∑ i : Fin r, shiftLinearMap (d i) (by have := hN i; omega) (fVec (Δ i))
theorem ffVec_def {n r : ℕ} (Δ : Fin r → LowerSet (Finset (Fin n))) (d : Fin r → ℕ) (N : ℕ)
    (hN : ∀ i, d i + n ≤ N) :
    ffVec Δ d N hN = ∑ i : Fin r, shiftLinearMap (d i) (by have := hN i; omega) (fVec (Δ i)) := by
  rfl
@[simp] theorem ffVec_apply {n r : ℕ} (Δ : Fin r → LowerSet (Finset (Fin n))) (d : Fin r → ℕ)
    (N : ℕ) (hN : ∀ i, d i + n ≤ N) (j : Fin (N + 1)) :
    ffVec Δ d N hN j =
      ∑ i : Fin r, if d i ≤ j.val ∧ j.val ≤ d i + n then
        ((Δ i).faceCount (j.val - d i) : ℝ) else 0 := by
  rw [ffVec_def, WithLp.ofLp_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [shiftLinearMap_apply]; split_ifs <;> first | rfl | omega

/-- The degree-`0` entry of `ffVec Δ d N hN` counts the indices with `d i = 0` (`ex-ffvector`). -/
theorem ffVec_zero_eq_card_eq_zero {n r : ℕ} {Δ : Fin r → LowerSet (Finset (Fin n))}
    (hΔ : ∀ i, IsSimplicialComplex (Δ i)) (d : Fin r → ℕ) (N : ℕ) (hN : ∀ i, d i + n ≤ N) :
    ffVec Δ d N hN 0 = ((Finset.univ.filter fun i : Fin r ↦ d i = 0).card : ℝ) := by
  rw [ffVec_apply, Finset.card_filter, Nat.cast_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by by_cases hi : d i = 0 <;> simp [hi, (hΔ i).faceCount_zero]

/-- The sum of all coordinates of `ffVec Δ d N hN` equals the total number of faces across `Δ`
(`ex-ffvector`). -/
theorem sum_ffVec_eq_sum_card {n r : ℕ} (Δ : Fin r → LowerSet (Finset (Fin n))) (d : Fin r → ℕ)
    (N : ℕ) (hN : ∀ i, d i + n ≤ N) :
    ∑ j : Fin (N + 1), ffVec Δ d N hN j = ∑ i : Fin r, ((Δ i).facesFinset.card : ℝ) := by
  simp_rw [ffVec_apply]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsr : ∑ k ∈ Finset.range (n + 1), ((Δ i).faceCount k : ℝ) =
      ((Δ i).facesFinset.card : ℝ) := by
    have h := LowerSet.sum_faceCount (Δ i); rw [Fintype.card_fin] at h; exact_mod_cast h
  rw [← hsr, ← Finset.sum_filter]
  refine Finset.sum_nbij (fun j : Fin (N + 1) ↦ j.val - d i)
    (fun j hj ↦ Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hj).2; omega))
    (fun j₁ hj₁ j₂ hj₂ h ↦ by
      have := (Finset.mem_filter.mp hj₁).2; have := (Finset.mem_filter.mp hj₂).2
      dsimp at h; exact Fin.ext (by omega))
    (fun k hk ↦ ⟨⟨d i + k, by have := hN i; have := Finset.mem_range.mp hk; omega⟩,
      Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by dsimp; omega, by have := Finset.mem_range.mp hk; dsimp; omega⟩), by dsimp; omega⟩)
    (fun _ _ ↦ rfl)

/-- Worked example (`ex-ffvector`): for `n = 3, r = 3, d = (0, 1, 1), N = 4` and the tuple
`(Δ_full, ∂Δ_full, 3 isolated vertices)`, the `ff`-vector is `(1, 5, 9, 4, 0)` with sum `19`. -/
theorem ex_ffvector :
    let d : Fin 3 → ℕ := ![0, 1, 1]
    let hN : ∀ i : Fin 3, d i + 3 ≤ 4 := fun i ↦ by fin_cases i <;> decide
    let Δ : Fin 3 → LowerSet (Finset (Fin 3)) :=
      ![⊤, completeSkeletonComplex 3 2, completeSkeletonComplex 3 1]
    (∀ i : Fin 3, IsSimplicialComplex (Δ i)) ∧
    fVec (Δ 0) = WithLp.toLp 2 ![1, 3, 3, 1] ∧ fVec (Δ 1) = WithLp.toLp 2 ![1, 3, 3, 0] ∧
    fVec (Δ 2) = WithLp.toLp 2 ![1, 3, 0, 0] ∧
    ffVec Δ d 4 hN = WithLp.toLp 2 ![1, 5, 9, 4, 0] ∧ ∑ j : Fin 5, ffVec Δ d 4 hN j = 19 := by
  intro d hN Δ
  have hff : ffVec Δ d 4 hN = WithLp.toLp 2 ![1, 5, 9, 4, 0] := by
    ext j; rw [ffVec_apply, Fin.sum_univ_three]
    fin_cases j <;> simp [d, Δ, LowerSet.faceCount_top, faceCount_completeSkeletonComplex_of_le,
      faceCount_completeSkeletonComplex_of_gt] <;> norm_num
  refine ⟨fun i ↦ by fin_cases i <;> first | exact isSimplicialComplex_top 3 |
      exact isSimplicialComplex_completeSkeletonComplex (by decide),
    by ext j; fin_cases j <;> simp [Δ, LowerSet.faceCount_top],
    by ext j; fin_cases j <;> simp [Δ, faceCount_completeSkeletonComplex_of_le,
      faceCount_completeSkeletonComplex_of_gt],
    by ext j; fin_cases j <;> simp [Δ, faceCount_completeSkeletonComplex_of_le,
      faceCount_completeSkeletonComplex_of_gt],
    hff, by rw [hff, Fin.sum_univ_five]; norm_num⟩

/-- The rank-one **Hilbert series** $H_{E/I}(t) = \sum_{q=0}^{\dim V} H_{E/I}(q)\, t^q \in
\mathbb{Z}[t, t^{-1}]$ (`prop-splitting`). -/
noncomputable def idealQuotientHilbertSeries (k V : Type*) [Field k] [AddCommGroup V]
    [Module k V] (I : Ideal (ExteriorAlgebra k V)) [I.IsTwoSided] : LaurentPolynomial ℤ :=
  ∑ q ∈ Finset.range (Module.finrank k V + 1),
    LaurentPolynomial.C (idealQuotientHilbertFn k V I q : ℤ) * LaurentPolynomial.T (q : ℤ)

/-- The set of `ff`-vectors of `r`-vectors of proper simplicial complexes on `Fin n`
(`prop-sumset`). -/
def ffVecSet (n : ℕ) {r : ℕ} (d : Fin r → ℕ) (N : ℕ) (hN : ∀ i, d i + n ≤ N) :
    Set (EuclideanSpace ℝ (Fin (N + 1))) :=
  {v | ∃ Δ : Fin r → LowerSet (Finset (Fin n)),
    (∀ i, IsSimplicialComplex (Δ i)) ∧ ffVec Δ d N hN = v}
theorem ffVecSet_def (n : ℕ) {r : ℕ} (d : Fin r → ℕ) (N : ℕ) (hN : ∀ i, d i + n ≤ N) :
    ffVecSet n d N hN = {v | ∃ Δ : Fin r → LowerSet (Finset (Fin n)),
      (∀ i, IsSimplicialComplex (Δ i)) ∧ ffVec Δ d N hN = v} := by rfl
theorem mem_ffVecSet_iff {n r : ℕ} {d : Fin r → ℕ} {N : ℕ} {hN : ∀ i, d i + n ≤ N}
    {v : EuclideanSpace ℝ (Fin (N + 1))} :
    v ∈ ffVecSet n d N hN ↔ ∃ Δ : Fin r → LowerSet (Finset (Fin n)),
      (∀ i, IsSimplicialComplex (Δ i)) ∧ ffVec Δ d N hN = v := Iff.rfl

section AlgebraicGadget
variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- The **indicator submodule** $M(\vec\Delta) = \bigoplus_i I_{\Delta_i} g_i$ of an `r`-vector
of simplicial complexes (`def-indicator-module`). -/
noncomputable def indicatorSubmodule {n r : ℕ} (b : Module.Basis (Fin n) k V)
    (Δ : Fin r → LowerSet (Finset (Fin n))) :
    Submodule (ExteriorAlgebra k V) (Fin r → ExteriorAlgebra k V) :=
  directSumSubmodule fun i ↦ stanleyReisnerIdeal b (Δ i)
theorem indicatorSubmodule_def {n r : ℕ} (b : Module.Basis (Fin n) k V)
    (Δ : Fin r → LowerSet (Finset (Fin n))) :
    indicatorSubmodule b Δ = directSumSubmodule fun i ↦ stanleyReisnerIdeal b (Δ i) := by rfl
/-- The **indicator module** $\mathrm{IM}(\vec\Delta) := F / M(\vec\Delta)$
(`def-indicator-module`). -/
abbrev indicatorModule {n r : ℕ} (b : Module.Basis (Fin n) k V)
    (Δ : Fin r → LowerSet (Finset (Fin n))) : Type _ :=
  (Fin r → ExteriorAlgebra k V) ⧸ indicatorSubmodule b Δ
theorem isHomogeneous_indicatorSubmodule {n r : ℕ} (b : Module.Basis (Fin n) k V)
    (Δ : Fin r → LowerSet (Finset (Fin n))) (d : Fin r → ℕ) :
    DirectSum.SetLike.IsHomogeneous (freeGrading k V (fun i ↦ (d i : ℤ))).piece
      (indicatorSubmodule b Δ) := by
  rw [indicatorSubmodule_def]
  exact isHomogeneous_directSumSubmodule (fun i ↦ (d i : ℤ)) _
    fun i ↦ isHomogeneous_stanleyReisnerIdeal b (Δ i)
theorem isMonomialSubmodule_indicatorSubmodule {n r : ℕ} (b : Module.Basis (Fin n) k V)
    (Δ : Fin r → LowerSet (Finset (Fin n))) : IsMonomialSubmodule b (indicatorSubmodule b Δ) := by
  rw [indicatorSubmodule_def, isMonomialSubmodule_iff]
  intro x hx i σ hσ; rw [freeBasis_apply, ← mem_slotIdeal_iff, slotIdeal_directSumSubmodule]
  exact isMonomialIdeal_stanleyReisnerIdeal b (Δ i)
    ((mem_directSumSubmodule_iff _ _).mp hx i) σ hσ
theorem isProperMonomialSubmodule_indicatorSubmodule {n r : ℕ} (b : Module.Basis (Fin n) k V)
    (Δ : Fin r → LowerSet (Finset (Fin n))) :
    IsProperMonomialSubmodule b (indicatorSubmodule b Δ) ↔
      ∀ i : Fin r, IsSimplicialComplex (Δ i) := by
  rw [indicatorSubmodule_def]
  exact isProperMonomialSubmodule_directSumSubmodule_stanleyReisnerIdeal_iff b Δ

/-- Direct-sum quotient isomorphism $F / (\bigoplus_i I_i g_i) \cong \bigoplus_i (E / I_i)$ as
`ExteriorAlgebra k V`-modules (`prop-splitting`). -/
noncomputable def quotientDirectSumEquiv {ι : Type*} (I : ι → Ideal (ExteriorAlgebra k V)) :
    ((ι → ExteriorAlgebra k V) ⧸ directSumSubmodule I) ≃ₗ[ExteriorAlgebra k V]
      ∀ i : ι, (ExteriorAlgebra k V ⧸ I i) := by
  let φ : (ι → ExteriorAlgebra k V) →ₗ[ExteriorAlgebra k V]
      ∀ i : ι, (ExteriorAlgebra k V ⧸ I i) :=
    { toFun := fun x i ↦ Submodule.Quotient.mk (x i), map_add' := fun _ _ ↦ rfl,
      map_smul' := fun _ _ ↦ rfl }
  refine LinearEquiv.ofBijective (Submodule.liftQ (directSumSubmodule I) φ fun x hx ↦ by
    rw [LinearMap.mem_ker]; ext i
    exact (Submodule.Quotient.mk_eq_zero (I i)).mpr ((mem_directSumSubmodule_iff I x).mp hx i))
    ⟨fun q₁ q₂ hq ↦ ?_, fun y ↦ ?_⟩
  · induction q₁ using Submodule.Quotient.induction_on with | H x₁ =>
    induction q₂ using Submodule.Quotient.induction_on with | H x₂ =>
    rw [Submodule.Quotient.eq, mem_directSumSubmodule_iff]
    exact fun i ↦ (Submodule.Quotient.eq (I i)).mp (congrFun hq i)
  · choose x hx using fun i ↦ Submodule.Quotient.mk_surjective (I i) (y i)
    exact ⟨Submodule.Quotient.mk x, funext hx⟩

@[simp] theorem quotientDirectSumEquiv_mk {ι : Type*} (I : ι → Ideal (ExteriorAlgebra k V))
    (x : ι → ExteriorAlgebra k V) (i : ι) :
    quotientDirectSumEquiv I (Submodule.Quotient.mk x) i = Submodule.Quotient.mk (x i) := by rfl

/-- The `ExteriorAlgebra k V`-module isomorphism `quotientDirectSumEquiv I` is homogeneous of
degree `0`: an element `q` lies in the degree-`j` piece `(F / M)_j` if and only if each
coordinate `i` lies in the shifted degree-`(j - d_i)` piece `(E / I_i)_{j - d_i}`
(`prop-splitting`, Eq. `eq:splitting`). -/
theorem quotientDirectSumEquiv_mem_piece_iff {ι : Type*} [Finite ι] (d : ι → ℤ)
    (I : ι → Ideal (ExteriorAlgebra k V)) [∀ i, (I i).IsTwoSided]
    (hM : DirectSum.SetLike.IsHomogeneous (freeGrading k V d).piece (directSumSubmodule I))
    (j : ℤ) (q : (ι → ExteriorAlgebra k V) ⧸ directSumSubmodule I) :
    q ∈ ((freeGrading k V d).quotient (directSumSubmodule I) hM).piece j ↔
      ∀ i : ι, quotientDirectSumEquiv I q i ∈
        TauCeti.GradedAlgebra.quotientPiece (TauCeti.ExteriorAlgebra.integerGrading k V)
          (I i) (j - d i) := by
  constructor
  · intro hq i
    obtain ⟨x, hx, rfl⟩ := ((freeGrading k V d).mem_quotient_piece_iff _ hM).mp hq
    rw [quotientDirectSumEquiv_mk]
    exact TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _ ((mem_freeGrading_piece_iff d j x).mp hx i)
  · intro hq
    induction q using Submodule.Quotient.induction_on with | H x =>
    have hpre : ∀ i : ι, ∃ a ∈ TauCeti.ExteriorAlgebra.integerGrading k V (j - d i),
        Ideal.Quotient.mk (I i) a = Ideal.Quotient.mk (I i) (x i) := fun i ↦
      (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp (hq i)
    let y : ι → ExteriorAlgebra k V := fun i ↦ Classical.choose (hpre i)
    have hy : y ∈ (freeGrading k V d).piece j :=
      (mem_freeGrading_piece_iff d j y).mpr fun i ↦ (Classical.choose_spec (hpre i)).1
    have hxy : (Submodule.Quotient.mk x : (ι → ExteriorAlgebra k V) ⧸ directSumSubmodule I) =
        Submodule.Quotient.mk y := by
      rw [Submodule.Quotient.eq, mem_directSumSubmodule_iff]
      intro i
      exact (Submodule.Quotient.eq (I i)).mp (Classical.choose_spec (hpre i)).2.symm
    rw [hxy]
    exact (freeGrading k V d).mk_mem_quotient_piece (directSumSubmodule I) hM hy

/-- Degree-`j` graded component of the direct-sum quotient isomorphism
`(F / M)_j ≃ₗ[k] ∏_i (E / I_i)_{j - d_i}` (`prop-splitting`, Eq. `eq:splitting`), obtained by
restricting `quotientDirectSumEquiv I` to the degree-`j` piece. -/
noncomputable def quotientDirectSumPieceEquiv {ι : Type*} [Finite ι] (d : ι → ℤ)
    (I : ι → Ideal (ExteriorAlgebra k V)) [∀ i, (I i).IsTwoSided]
    (hM : DirectSum.SetLike.IsHomogeneous (freeGrading k V d).piece (directSumSubmodule I))
    (j : ℤ) :
    (((freeGrading k V d).quotient (directSumSubmodule I) hM).piece j) ≃ₗ[k]
      ∀ i : ι,
        TauCeti.GradedAlgebra.quotientPiece (TauCeti.ExteriorAlgebra.integerGrading k V)
          (I i) (j - d i) :=
  LinearEquiv.ofBijective
    { toFun := fun x i ↦
        ⟨quotientDirectSumEquiv I x.1 i,
          (quotientDirectSumEquiv_mem_piece_iff d I hM j x.1).mp x.2 i⟩
      map_add' := fun _ _ ↦ funext fun _ ↦ Subtype.ext (by simp)
      map_smul' := fun r x ↦ funext fun i ↦ Subtype.ext <| by
        change quotientDirectSumEquiv I (r • x.1) i = r • quotientDirectSumEquiv I x.1 i
        rw [← algebraMap_smul (ExteriorAlgebra k V) r x.1,
          ← algebraMap_smul (ExteriorAlgebra k V) r (quotientDirectSumEquiv I x.1 i),
          (quotientDirectSumEquiv I).map_smul]; rfl }
    ⟨fun x y hxy ↦ Subtype.ext <| (quotientDirectSumEquiv I).injective <| funext fun i ↦
        congrArg Subtype.val (congrFun hxy i),
      fun g ↦ by
        let q := (quotientDirectSumEquiv I).symm fun i ↦ (g i).1
        have hq : q ∈ ((freeGrading k V d).quotient (directSumSubmodule I) hM).piece j :=
          (quotientDirectSumEquiv_mem_piece_iff d I hM j q).mpr fun i ↦ by
            simp only [q, LinearEquiv.apply_symm_apply]; exact (g i).2
        refine ⟨⟨q, hq⟩, funext fun i ↦ Subtype.ext ?_⟩
        exact congrFun ((quotientDirectSumEquiv I).apply_symm_apply fun i ↦ (g i).1) i⟩

@[simp] theorem quotientDirectSumPieceEquiv_coe {ι : Type*} [Finite ι] (d : ι → ℤ)
    (I : ι → Ideal (ExteriorAlgebra k V)) [∀ i, (I i).IsTwoSided]
    (hM : DirectSum.SetLike.IsHomogeneous (freeGrading k V d).piece (directSumSubmodule I))
    (j : ℤ) (x : ((freeGrading k V d).quotient (directSumSubmodule I) hM).piece j) (i : ι) :
    (quotientDirectSumPieceEquiv d I hM j x i : ExteriorAlgebra k V ⧸ I i) =
      quotientDirectSumEquiv I x.1 i := by
  unfold quotientDirectSumPieceEquiv; rfl

theorem idealQuotientHilbertSeries_def (I : Ideal (ExteriorAlgebra k V)) [I.IsTwoSided] :
    idealQuotientHilbertSeries k V I =
      ∑ q ∈ Finset.range (Module.finrank k V + 1),
        LaurentPolynomial.C (idealQuotientHilbertFn k V I q : ℤ) *
          LaurentPolynomial.T (q : ℤ) := by rfl

private lemma idealQuotientHilbertFn_eq_zero_of_gt [Module.Finite k V]
    (I : Ideal (ExteriorAlgebra k V)) [I.IsTwoSided] {q : ℕ} (hq : Module.finrank k V < q) :
    idealQuotientHilbertFn k V I q = 0 := by
  have _ : Subsingleton (⋀[k]^q V) := Module.finrank_zero_iff.mp (by
    rw [exteriorPower.finrank_eq, Nat.choose_eq_zero_of_lt hq])
  have hbot : (⋀[k]^q V) = (⊥ : Submodule k (ExteriorAlgebra k V)) :=
    (Submodule.eq_bot_iff _).mpr fun x hx ↦
      congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : ⋀[k]^q V) 0)
  rw [idealQuotientHilbertFn_def, TauCeti.GradedAlgebra.quotientPiece_def, hbot,
    Submodule.map_bot, finrank_bot]

@[simp] theorem coeff_idealQuotientHilbertSeries [Module.Finite k V]
    (I : Ideal (ExteriorAlgebra k V)) [I.IsTwoSided] (j : ℤ) :
    (idealQuotientHilbertSeries k V I).coeff j =
      if 0 ≤ j then (idealQuotientHilbertFn k V I j.toNat : ℤ) else 0 := by
  rw [idealQuotientHilbertSeries_def]; simp_rw [← LaurentPolynomial.single_eq_C_mul_T]
  rw [AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
  simp_rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases hj0 : 0 ≤ j
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hj0).elim]
    by_cases hjle : j.toNat ≤ Module.finrank k V
    · rw [Finset.sum_eq_single j.toNat
        (fun q _ hqne ↦ ite_eq_right_iff.mpr fun hq ↦ (hqne (by omega)).elim)
        (fun h ↦ (h (Finset.mem_range.mpr (by omega))).elim),
        ite_eq_left_iff.mpr fun h ↦ (h (Int.toNat_of_nonneg hj0)).elim]
    · rw [idealQuotientHilbertFn_eq_zero_of_gt I (by omega), Nat.cast_zero]
      exact Finset.sum_eq_zero fun q hq ↦
        ite_eq_right_iff.mpr fun hqj ↦ by have := Finset.mem_range.mp hq; omega
  · rw [ite_eq_right_iff.mpr fun h ↦ (hj0 h).elim]
    exact Finset.sum_eq_zero fun q _ ↦ ite_eq_right_iff.mpr fun hqj ↦ by omega

/-- **Hilbert-series splitting (`prop-splitting`)**: for a homogeneous `ids`-module
`M = directSumSubmodule I`, $H_{F/M}(t) = \sum_i t^{d_i} H_{E/I_i}(t)$. -/
theorem quotientHilbertSeries_directSumSubmodule [Module.Finite k V] {ι : Type*} [Fintype ι]
    (d : ι → ℤ) (I : ι → Ideal (ExteriorAlgebra k V)) [∀ i, (I i).IsTwoSided]
    (hM : DirectSum.SetLike.IsHomogeneous (freeGrading k V d).piece (directSumSubmodule I)) :
    quotientHilbertSeries k V d (directSumSubmodule I) hM =
      ∑ i : ι, LaurentPolynomial.T (d i) * idealQuotientHilbertSeries k V (I i) := by
  refine LaurentPolynomial.ext fun j ↦ ?_
  rw [coeff_quotientHilbertSeries, quotientHilbertFn_directSumSubmodule, Nat.cast_sum,
    AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [coeff_T_mul_laurent, coeff_idealQuotientHilbertSeries]; split_ifs <;> simp

/-- **Coordinatewise splitting and face-count equality (`prop-splitting`)**: for a homogeneous
`ids`-module `M = directSumSubmodule I` and monomial order `m`, the Hilbert function equals
the shifted sum of face counts of `Δ_i = Δ(in(I_i))`. -/
theorem quotientHilbertFn_ids_eq_faceCount_initialIdeal {κ ι : Type*} [Fintype κ] [LinearOrder κ]
    [Fintype ι] (m : ExteriorFreeMonomialOrder κ ι) (b : Module.Basis κ k V) (d : ι → ℤ)
    (I : ι → Ideal (ExteriorAlgebra k V)) [∀ i, (I i).IsTwoSided]
    (hM : DirectSum.SetLike.IsHomogeneous (freeGrading k V d).piece (directSumSubmodule I))
    (j : ℤ) :
    quotientHilbertFn k V d (directSumSubmodule I) hM j =
      ∑ i : ι, if 0 ≤ j - d i then
        (stanleyReisnerComplex b (initialIdeal (m.restrict i) b (I i))).faceCount (j - d i).toNat
      else 0 := by
  classical
  have _ : Module.Finite k V := Module.Finite.of_basis b
  rw [quotientHilbertFn_directSumSubmodule]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs with hji
  · have hIi : (I i).IsHomogeneous (fun q : ℕ ↦ ⋀[k]^q V) := by
      simpa [slotIdeal_directSumSubmodule] using isHomogeneous_slotIdeal_of_isHomogeneous d hM i
    have hJeq := stanleyReisnerIdeal_stanleyReisnerComplex_eq_self b
      (isMonomialIdeal_initialIdeal (m.restrict i) b (I i))
    rw [← idealQuotientHilbertFn_initialIdeal_eq (m.restrict i) b hIi,
      ← idealQuotientHilbertFn_congr hJeq, idealQuotientHilbertFn_stanleyReisnerIdeal]
  · rfl

/-- The Hilbert function of a graded quotient `F / M` packed as a vector in
`EuclideanSpace ℝ (Fin (N + 1))` (`prop-splitting`, `prop-sumset`). -/
noncomputable def hilbertFVec {r : ℕ} (d : Fin r → ℕ) (N : ℕ)
    (M : Submodule (ExteriorAlgebra k V) (Fin r → ExteriorAlgebra k V))
    (hM : DirectSum.SetLike.IsHomogeneous (freeGrading k V (fun i ↦ (d i : ℤ))).piece M) :
    EuclideanSpace ℝ (Fin (N + 1)) :=
  WithLp.toLp 2 fun j : Fin (N + 1) ↦
    (quotientHilbertFn k V (fun i ↦ (d i : ℤ)) M hM (j.val : ℤ) : ℝ)
theorem hilbertFVec_def {r : ℕ} (d : Fin r → ℕ) (N : ℕ)
    (M : Submodule (ExteriorAlgebra k V) (Fin r → ExteriorAlgebra k V))
    (hM : DirectSum.SetLike.IsHomogeneous (freeGrading k V (fun i ↦ (d i : ℤ))).piece M) :
    hilbertFVec d N M hM = WithLp.toLp 2 fun j : Fin (N + 1) ↦
      (quotientHilbertFn k V (fun i ↦ (d i : ℤ)) M hM (j.val : ℤ) : ℝ) := by rfl
@[simp] theorem hilbertFVec_apply {r : ℕ} (d : Fin r → ℕ) (N : ℕ)
    (M : Submodule (ExteriorAlgebra k V) (Fin r → ExteriorAlgebra k V))
    (hM : DirectSum.SetLike.IsHomogeneous (freeGrading k V (fun i ↦ (d i : ℤ))).piece M)
    (j : Fin (N + 1)) :
    hilbertFVec d N M hM j =
      (quotientHilbertFn k V (fun i ↦ (d i : ℤ)) M hM (j.val : ℤ) : ℝ) := by rfl

/-- The Hilbert function of the indicator module `IM(Δ)` equals `ffVec Δ d N hN`
(`prop-splitting`). -/
theorem hilbertFVec_indicatorSubmodule {n r : ℕ} (b : Module.Basis (Fin n) k V)
    (Δ : Fin r → LowerSet (Finset (Fin n))) (d : Fin r → ℕ) (N : ℕ) (hN : ∀ i, d i + n ≤ N) :
    hilbertFVec d N (indicatorSubmodule b Δ) (isHomogeneous_indicatorSubmodule b Δ d) =
      ffVec Δ d N hN := by
  ext j
  rw [hilbertFVec_apply, ffVec_apply,
    quotientHilbertFn_congr (fun i ↦ (d i : ℤ)) (indicatorSubmodule_def b Δ) (j.val : ℤ)
      (h₂ := isHomogeneous_directSumSubmodule (fun i ↦ (d i : ℤ)) _
        fun i ↦ isHomogeneous_stanleyReisnerIdeal b (Δ i)),
    quotientHilbertFn_directSumSubmodule_stanleyReisnerIdeal b, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs with h1 h2 h2 <;> try omega
  · rw [show ((j.val : ℤ) - (d i : ℤ)).toNat = j.val - d i by omega]
  · rw [LowerSet.faceCount_eq_zero_of_gt_card (by rw [Fintype.card_fin]; omega), Nat.cast_zero]
  · rw [Nat.cast_zero]

private lemma hilbertFVec_of_isMonomialSubmodule {n r : ℕ} {b : Module.Basis (Fin n) k V}
    {M : Submodule (ExteriorAlgebra k V) (Fin r → ExteriorAlgebra k V)}
    (hM : IsMonomialSubmodule b M) (d : Fin r → ℕ) (N : ℕ) (hN : ∀ i, d i + n ≤ N) :
    hilbertFVec d N M (hM.isHomogeneous (fun i ↦ (d i : ℤ))) =
      ffVec (fun i ↦ stanleyReisnerComplex b (slotIdeal M i)) d N hN := by
  let Δ : Fin r → LowerSet (Finset (Fin n)) := fun i ↦ stanleyReisnerComplex b (slotIdeal M i)
  have hMeq : M = indicatorSubmodule b Δ := by
    rw [indicatorSubmodule_def, (isIdealDirectSum_def M).mp hM.isIdealDirectSum.1]
    congr 1; funext i
    exact (stanleyReisnerIdeal_stanleyReisnerComplex_eq_self b (hM.isIdealDirectSum.2 i)).symm
  rw [← hilbertFVec_indicatorSubmodule b Δ d N hN]; ext j; simp only [hilbertFVec_apply]
  exact congrArg (Nat.cast (R := ℝ)) (quotientHilbertFn_congr _ hMeq (j.val : ℤ))

/-- The set of Hilbert-function vectors of Amata--Crupi (proper) monomial submodules of
`F = ⨁_i E(-d_i)` (`prop-sumset`). -/
def properMonomialHilbertFVecSet {n r : ℕ} (b : Module.Basis (Fin n) k V) (d : Fin r → ℕ)
    (N : ℕ) : Set (EuclideanSpace ℝ (Fin (N + 1))) :=
  {v | ∃ (M : Submodule (ExteriorAlgebra k V) (Fin r → ExteriorAlgebra k V))
    (hM : IsProperMonomialSubmodule b M),
    hilbertFVec d N M (hM.isMonomialSubmodule.isHomogeneous (fun i ↦ (d i : ℤ))) = v}
theorem properMonomialHilbertFVecSet_def {n r : ℕ} (b : Module.Basis (Fin n) k V) (d : Fin r → ℕ)
    (N : ℕ) : properMonomialHilbertFVecSet b d N =
      {v | ∃ (M : Submodule (ExteriorAlgebra k V) (Fin r → ExteriorAlgebra k V))
        (hM : IsProperMonomialSubmodule b M),
        hilbertFVec d N M (hM.isMonomialSubmodule.isHomogeneous (fun i ↦ (d i : ℤ))) = v} := by rfl
theorem mem_properMonomialHilbertFVecSet_iff {n r : ℕ} {b : Module.Basis (Fin n) k V}
    {d : Fin r → ℕ} {N : ℕ} {v : EuclideanSpace ℝ (Fin (N + 1))} :
    v ∈ properMonomialHilbertFVecSet b d N ↔
      ∃ (M : Submodule (ExteriorAlgebra k V) (Fin r → ExteriorAlgebra k V))
        (hM : IsProperMonomialSubmodule b M),
        hilbertFVec d N M (hM.isMonomialSubmodule.isHomogeneous (fun i ↦ (d i : ℤ))) = v :=
  Iff.rfl
end AlgebraicGadget

/-- The set of Hilbert-function vectors of proper homogeneous `ids`-submodules of
`F = ⨁_i E(-d_i)` (`prop-sumset`, `sec-hierarchy`). -/
def properIdsHilbertFVecSet (k V : Type*) [Field k] [AddCommGroup V] [Module k V]
    {r : ℕ} (d : Fin r → ℕ) (N : ℕ) : Set (EuclideanSpace ℝ (Fin (N + 1))) :=
  {v | ∃ (M : Submodule (ExteriorAlgebra k V) (Fin r → ExteriorAlgebra k V))
    (hM : DirectSum.SetLike.IsHomogeneous (freeGrading k V (fun i ↦ (d i : ℤ))).piece M),
    IsProperIdsSubmodule k V M ∧ hilbertFVec d N M hM = v}

section SumsetAlgebraic
variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
theorem properIdsHilbertFVecSet_def {r : ℕ} (d : Fin r → ℕ) (N : ℕ) :
    properIdsHilbertFVecSet k V d N =
      {v | ∃ (M : Submodule (ExteriorAlgebra k V) (Fin r → ExteriorAlgebra k V))
        (hM : DirectSum.SetLike.IsHomogeneous (freeGrading k V (fun i ↦ (d i : ℤ))).piece M),
        IsProperIdsSubmodule k V M ∧ hilbertFVec d N M hM = v} := by rfl
theorem mem_properIdsHilbertFVecSet_iff {r : ℕ} {d : Fin r → ℕ} {N : ℕ}
    {v : EuclideanSpace ℝ (Fin (N + 1))} :
    v ∈ properIdsHilbertFVecSet k V d N ↔
      ∃ (M : Submodule (ExteriorAlgebra k V) (Fin r → ExteriorAlgebra k V))
        (hM : DirectSum.SetLike.IsHomogeneous (freeGrading k V (fun i ↦ (d i : ℤ))).piece M),
        IsProperIdsSubmodule k V M ∧ hilbertFVec d N M hM = v := Iff.rfl

/-- **Sumset proposition, Part (1) (`prop-sumset`)**: the Hilbert-function set of proper
monomial submodules coincides with `ffVecSet`. -/
theorem properMonomialHilbertFVecSet_eq_ffVecSet {n r : ℕ} (b : Module.Basis (Fin n) k V)
    (d : Fin r → ℕ) (N : ℕ) (hN : ∀ i, d i + n ≤ N) :
    properMonomialHilbertFVecSet b d N = ffVecSet n d N hN := by
  ext v; rw [mem_properMonomialHilbertFVecSet_iff, mem_ffVecSet_iff]
  exact ⟨fun ⟨M, hM, hv⟩ ↦ ⟨fun i ↦ stanleyReisnerComplex b (slotIdeal M i),
      (isProperMonomialSubmodule_iff_isSimplicialComplex b hM.isMonomialSubmodule).mp hM,
      (hilbertFVec_of_isMonomialSubmodule hM.isMonomialSubmodule d N hN).symm.trans hv⟩,
    fun ⟨Δ, hΔ, hv⟩ ↦ ⟨indicatorSubmodule b Δ,
      (isProperMonomialSubmodule_indicatorSubmodule b Δ).mpr hΔ,
      (hilbertFVec_indicatorSubmodule b Δ d N hN).trans hv⟩⟩

/-- **Sumset proposition, `ids` equivalence (`prop-sumset`, `sec-hierarchy`)**: the
Hilbert-function set of proper homogeneous `ids`-submodules coincides with `ffVecSet`. -/
theorem properIdsHilbertFVecSet_eq_ffVecSet {n r : ℕ} (b : Module.Basis (Fin n) k V)
    (d : Fin r → ℕ) (N : ℕ) (hN : ∀ i, d i + n ≤ N) :
    properIdsHilbertFVecSet k V d N = ffVecSet n d N hN := by
  rw [← properMonomialHilbertFVecSet_eq_ffVecSet b d N hN]
  ext v; rw [mem_properIdsHilbertFVecSet_iff, mem_properMonomialHilbertFVecSet_iff]
  refine ⟨fun ⟨M, hM, hprop, hv⟩ ↦ ?_, fun ⟨M, hM, hv⟩ ↦
    ⟨M, hM.isMonomialSubmodule.isHomogeneous (fun i ↦ (d i : ℤ)), hM.isProperIdsSubmodule, hv⟩⟩
  have hmem : quotientHilbertFn k V (fun i ↦ (d i : ℤ)) M hM ∈
      {h : ℤ → ℕ | ∃ (M' : Submodule (ExteriorAlgebra k V) (Fin r → ExteriorAlgebra k V))
        (hM' : DirectSum.SetLike.IsHomogeneous (freeGrading k V (fun i ↦ (d i : ℤ))).piece M'),
        IsProperIdsSubmodule k V M' ∧
        ∀ j, quotientHilbertFn k V (fun i ↦ (d i : ℤ)) M' hM' j = h j} :=
    ⟨M, hM, hprop, fun _ ↦ rfl⟩
  rw [hilbertFn_set_properIds_eq_properMonomial b (fun i ↦ (d i : ℤ))] at hmem
  obtain ⟨M', hM', hh⟩ := hmem
  exact ⟨M', hM', hv ▸ by ext j; simp [hh (j.val : ℤ)]⟩

end SumsetAlgebraic

/-- **Sumset proposition, Part (2) (`prop-sumset`)**: `ffVecSet n d N hN` is the Minkowski sum
of shifted copies of `properFVecSet n` ($S_n$). -/
theorem ffVecSet_eq_minkowski_sum (n : ℕ) {r : ℕ} (d : Fin r → ℕ) (N : ℕ)
    (hN : ∀ i, d i + n ≤ N) :
    ffVecSet n d N hN =
      ∑ i : Fin r, shiftLinearMap (d i) (by have := hN i; omega) '' properFVecSet n := by
  ext v; rw [mem_ffVecSet_iff, mem_finset_sum_sets]
  refine ⟨fun ⟨Δ, hΔ, hv⟩ ↦ ⟨fun i ↦ shiftLinearMap (d i) (by have := hN i; omega) (fVec (Δ i)),
      fun i _ ↦ ⟨fVec (Δ i), ⟨Δ i, hΔ i, rfl⟩, rfl⟩, (ffVec_def Δ d N hN).symm.trans hv⟩, ?_⟩
  rintro ⟨f, hf, rfl⟩
  choose s hs hsf using fun i : Fin r ↦ hf i (Finset.mem_univ i)
  choose Δ hΔ hΔf using fun i : Fin r ↦ hs i
  exact ⟨Δ, hΔ, by rw [ffVec_def]; exact Finset.sum_congr rfl fun i _ ↦ by rw [hΔf i, hsf i]⟩

/-! ### 2. Section 8 (`sec-main`): The Kozlov Polytope and Main Theorem -/

/-- The **Kozlov polytope** $\mathrm{Koz}(n; d_1, \dots, d_r) = \sum_i \mathrm{shift}^{d_i}
(\mathrm{Koz}(n)) \subseteq \mathbb{R}^{N + 1}$ (`thm-main`). -/
noncomputable def kozlovPolytope (n : ℕ) {r : ℕ} (d : Fin r → ℕ) (N : ℕ)
    (hN : ∀ i, d i + n ≤ N) : Set (EuclideanSpace ℝ (Fin (N + 1))) :=
  ∑ i : Fin r, shiftLinearMap (d i) (by have := hN i; omega) '' kozlovSimplex n
theorem kozlovPolytope_def (n : ℕ) {r : ℕ} (d : Fin r → ℕ) (N : ℕ) (hN : ∀ i, d i + n ≤ N) :
    kozlovPolytope n d N hN =
      ∑ i : Fin r, shiftLinearMap (d i) (by have := hN i; omega) '' kozlovSimplex n := by rfl
theorem isPolytope_kozlovSimplex (n : ℕ) : Convex.IsPolytope (kozlovSimplex n) :=
  ⟨(finite_properFVecSet n).toFinset, by rw [Set.Finite.coe_toFinset, kozlovSimplex_def]⟩
theorem isPolytope_kozlovPolytope (n : ℕ) {r : ℕ} (d : Fin r → ℕ) (N : ℕ)
    (hN : ∀ i, d i + n ≤ N) : Convex.IsPolytope (kozlovPolytope n d N hN) := by
  let P : Fin r → Set (EuclideanSpace ℝ (Fin (N + 1))) :=
    fun i ↦ shiftLinearMap (d i) (by have := hN i; omega) '' kozlovSimplex n
  have hsum : ∀ s : Finset (Fin r), Convex.IsPolytope (∑ i ∈ s, P i) := fun s ↦ by
    induction s using Finset.induction with
    | empty => rw [Finset.sum_empty]; exact Convex.isPolytope_singleton _
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi]; exact ((isPolytope_kozlovSimplex n).image_linearMap _).add ih
  exact hsum Finset.univ

/-- **Projected Kozlov simplex (`eq:koz-as-ra`)**: for `1 ≤ n`,
`projDropZero '' kozlovSimplex n = rightAngleSimplex (kozlovVec n)`. -/
theorem projDropZero_kozlovSimplex_eq_rightAngleSimplex {n : ℕ} (hn : 1 ≤ n) :
    projDropZero '' kozlovSimplex n = rightAngleSimplex (kozlovVec n) := by
  rw [projDropZero_kozlovSimplex, convexHull_projDropZero_properFVecSet hn, rightAngleSimplex_def]
  rfl

private lemma projDropZero_shiftLinearMap_of_zero_eq_one {n N d : ℕ} (hn : 1 ≤ n)
    (hN : d + n ≤ N) {x : EuclideanSpace ℝ (Fin (n + 1))} (hx0 : x 0 = 1) :
    projDropZero (shiftLinearMap d (by omega : d + (n + 1) ≤ N + 1) x) =
      shiftLinearMap d hN (projDropZero x) +
        if 1 ≤ d then EuclideanSpace.single ⟨d - 1, by omega⟩ (1 : ℝ) else 0 := by
  ext k
  simp only [projDropZero_apply, shiftLinearMap_apply, WithLp.ofLp_add, Pi.add_apply, Fin.val_succ]
  split_ifs with h1 h2 h3 h4 h5 <;>
    simp only [PiLp.single_apply, WithLp.ofLp_zero, Pi.zero_apply, add_zero, zero_add]
  all_goals try omega
  · rw [ite_eq_right_iff.mpr fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega, add_zero]
    exact congrArg x.ofLp (Fin.ext (by simp; omega))
  · exact congrArg x.ofLp (Fin.ext (by simp; omega))
  · rw [ite_eq_left_iff.mpr fun h ↦ (h (Fin.ext (by dsimp; omega))).elim]
    exact (congrArg x.ofLp (Fin.ext (by change k.val + 1 - d = 0; omega))).trans hx0
  · rw [ite_eq_right_iff.mpr fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega]

/-- **Projected Kozlov polytope (`eq:koz-as-ra`)**: for `1 ≤ n`, projecting away the degree-`0`
coordinate identifies `kozlovPolytope n d N hN` with a translate of
`rightAnglePolytope (kozlovVec n) d N hN` by `∑_{d_i ≥ 1} e_{d_i}`. -/
theorem projDropZero_kozlovPolytope_eq_rightAnglePolytope_add {n r : ℕ} (hn : 1 ≤ n)
    (d : Fin r → ℕ) (N : ℕ) (hN : ∀ i, d i + n ≤ N) :
    projDropZero '' kozlovPolytope n d N hN =
      (fun x ↦ x + ∑ i ∈ Finset.univ.filter (fun i : Fin r ↦ 1 ≤ d i),
        EuclideanSpace.single ⟨d i - 1, by have := hN i; omega⟩ (1 : ℝ)) ''
        rightAnglePolytope (kozlovVec n) d N hN := by
  rw [Finset.sum_filter, kozlovPolytope_def, rightAnglePolytope_def, linearMap_image_finset_sum,
    ← finset_sum_add_const_image]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; ext y; simp only [Set.mem_image]
  refine ⟨fun ⟨_, ⟨x, hx, rfl⟩, hy⟩ ↦ ⟨shiftLinearMap (d i) (hN i) (projDropZero x),
      ⟨projDropZero x, (projDropZero_kozlovSimplex_eq_rightAngleSimplex hn) ▸
        Set.mem_image_of_mem _ hx, rfl⟩,
      (projDropZero_shiftLinearMap_of_zero_eq_one hn (hN i)
        (mem_kozlovSimplex_zero_eq_one n x hx)).symm.trans hy⟩,
    fun ⟨_, ⟨z, hz, rfl⟩, hy⟩ ↦ by
      obtain ⟨x, hx, rfl⟩ := (projDropZero_kozlovSimplex_eq_rightAngleSimplex hn) ▸ hz
      exact ⟨shiftLinearMap (d i) (by have := hN i; omega) x, ⟨x, hx, rfl⟩,
        (projDropZero_shiftLinearMap_of_zero_eq_one hn (hN i)
          (mem_kozlovSimplex_zero_eq_one n x hx)).trans hy⟩⟩

/-- **Convex hull commutes with Minkowski addition (`lem-convex` (A))**. -/
theorem convexHull_add_eq {E : Type*} [AddCommGroup E] [Module ℝ E] (U V : Set E) :
    convexHull ℝ (U + V) = convexHull ℝ U + convexHull ℝ V := convexHull_add U V

/-- **Convex hull commutes with finite Minkowski sums (`lem-convex` (A))**. -/
theorem convexHull_finset_sum_eq {ι E : Type*} [AddCommGroup E] [Module ℝ E]
    (s : Finset ι) (U : ι → Set E) :
    convexHull ℝ (∑ i ∈ s, U i) = ∑ i ∈ s, convexHull ℝ (U i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    change convexHull ℝ ({0} : Set E) = {0}; exact convexHull_singleton 0
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, convexHull_add, ih]

/-- **Convex hull commutes with linear images (`lem-convex` (B))**. -/
theorem convexHull_linearMap_image_eq {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (L : E →ₗ[ℝ] F) (U : Set E) :
    convexHull ℝ (L '' U) = L '' convexHull ℝ U := (L.image_convexHull U).symm

/-- **Main theorem (`thm-main`, combinatorial form)**: the convex hull of `ffVecSet n d N hN` is
the Kozlov polytope `kozlovPolytope n d N hN`. -/
theorem convexHull_ffVecSet_eq_kozlovPolytope (n : ℕ) {r : ℕ} (d : Fin r → ℕ) (N : ℕ)
    (hN : ∀ i, d i + n ≤ N) : convexHull ℝ (ffVecSet n d N hN) = kozlovPolytope n d N hN := by
  rw [ffVecSet_eq_minkowski_sum, convexHull_finset_sum_eq, kozlovPolytope_def]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [convexHull_linearMap_image_eq, ← kozlovSimplex_def]

section AlgebraicMain
variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- **Main theorem (`thm-main`, Amata--Crupi monomial form)**: the convex hull of Hilbert
functions of proper monomial submodules of `F = ⨁_i E(-d_i)` is `kozlovPolytope n d N hN`. -/
theorem convexHull_properMonomialHilbertFVecSet_eq_kozlovPolytope {n r : ℕ}
    (b : Module.Basis (Fin n) k V) (d : Fin r → ℕ) (N : ℕ) (hN : ∀ i, d i + n ≤ N) :
    convexHull ℝ (properMonomialHilbertFVecSet b d N) = kozlovPolytope n d N hN := by
  rw [properMonomialHilbertFVecSet_eq_ffVecSet b d N hN, convexHull_ffVecSet_eq_kozlovPolytope]
/-- **Main theorem (`thm-main`, `ids` form)**: the convex hull of Hilbert functions of proper
homogeneous `ids`-submodules of `F = ⨁_i E(-d_i)` is `kozlovPolytope n d N hN`. -/
theorem convexHull_properIdsHilbertFVecSet_eq_kozlovPolytope {n r : ℕ}
    (b : Module.Basis (Fin n) k V) (d : Fin r → ℕ) (N : ℕ) (hN : ∀ i, d i + n ≤ N) :
    convexHull ℝ (properIdsHilbertFVecSet k V d N) = kozlovPolytope n d N hN := by
  rw [properIdsHilbertFVecSet_eq_ffVecSet b d N hN, convexHull_ffVecSet_eq_kozlovPolytope]

/-- **Shift normalization, Part (1) (`cor-normalization`)**: adding a constant `c` to every
generator degree applies `shiftLinearMap c` to the achievable Hilbert-function set. -/
theorem properMonomialHilbertFVecSet_add_const {n r : ℕ} (b : Module.Basis (Fin n) k V)
    (d : Fin r → ℕ) (c N : ℕ) (hN : ∀ i, d i + n ≤ N) :
    properMonomialHilbertFVecSet b (fun i ↦ d i + c) (N + c) =
      shiftLinearMap c (by omega : c + (N + 1) ≤ N + c + 1) ''
        properMonomialHilbertFVecSet b d N := by
  have hNc : ∀ i, d i + c + n ≤ N + c := fun i ↦ by have := hN i; omega
  rw [properMonomialHilbertFVecSet_eq_ffVecSet b _ (N + c) hNc,
    properMonomialHilbertFVecSet_eq_ffVecSet b d N hN,
    ffVecSet_eq_minkowski_sum, ffVecSet_eq_minkowski_sum]
  exact shiftLinearMap_add_const_finset_sum d c N hN (properFVecSet n)
end AlgebraicMain

/-- **Shift normalization, Part (2) (`cor-normalization`)**: adding a constant `c` to every
generator degree applies `shiftLinearMap c` to the Kozlov polytope. -/
theorem kozlovPolytope_add_const (n : ℕ) {r : ℕ} (d : Fin r → ℕ) (c N : ℕ)
    (hN : ∀ i, d i + n ≤ N) :
    kozlovPolytope n (fun i ↦ d i + c) (N + c) (fun i ↦ by have := hN i; omega) =
      shiftLinearMap c (by omega : c + (N + 1) ≤ N + c + 1) '' kozlovPolytope n d N hN := by
  rw [kozlovPolytope_def, kozlovPolytope_def]
  exact shiftLinearMap_add_const_finset_sum d c N hN (kozlovSimplex n)

/-! ### 3. Edge Cases (`prop-edge-cases`) -/

private lemma ffVecSet_and_kozlovPolytope_of_singleton {n r : ℕ}
    (v₀ : EuclideanSpace ℝ (Fin (n + 1))) (hS : properFVecSet n = {v₀})
    (d : Fin r → ℕ) (N : ℕ) (hN : ∀ i, d i + n ≤ N) :
    ffVecSet n d N hN = {∑ i : Fin r, shiftLinearMap (d i) (by have := hN i; omega) v₀} ∧
    kozlovPolytope n d N hN = {∑ i : Fin r, shiftLinearMap (d i) (by have := hN i; omega) v₀} := by
  have hff : ffVecSet n d N hN =
      {∑ i : Fin r, shiftLinearMap (d i) (by have := hN i; omega) v₀} := by
    rw [ffVecSet_eq_minkowski_sum, hS]; ext v; rw [mem_finset_sum_sets, Set.mem_singleton_iff]
    exact ⟨fun ⟨f, hf, hv⟩ ↦ hv ▸ Finset.sum_congr rfl fun i _ ↦ by
        simpa using hf i (Finset.mem_univ i),
      fun hv ↦ hv ▸ ⟨fun i ↦ shiftLinearMap (d i) (by have := hN i; omega) v₀,
        fun _ _ ↦ ⟨v₀, rfl, rfl⟩, rfl⟩⟩
  exact ⟨hff, by rw [← convexHull_ffVecSet_eq_kozlovPolytope n d N hN, hff, convexHull_singleton]⟩

/-- **Edge case (1) (`prop-edge-cases`)**: at `r = 1, d = (0), N = n`, `kozlovPolytope` is
`kozlovSimplex n`. -/
theorem kozlovPolytope_rank_one (n : ℕ) :
    kozlovPolytope n (![0] : Fin 1 → ℕ) n (fun i ↦ by fin_cases i; simp) = kozlovSimplex n := by
  rw [kozlovPolytope_def, Fin.sum_univ_one]; simp [shiftLinearMap_zero]

/-- **Edge case (2) (`prop-edge-cases`)**: at `r = 2` with tied degree `d = (0, 0)`, the Kozlov
polytope is `2 • kozlovSimplex n`. -/
theorem kozlovPolytope_tied_two (n : ℕ) :
    kozlovPolytope n (![0, 0] : Fin 2 → ℕ) n (fun i ↦ by fin_cases i <;> simp) =
      (2 : ℝ) • kozlovSimplex n := by
  rw [kozlovPolytope_def, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    shiftLinearMap_zero, LinearMap.id_coe, Set.image_id]
  ext x; simp only [Set.mem_add, Set.mem_smul_set]
  refine ⟨fun ⟨a, ha, b, hb, hab⟩ ↦ ⟨(1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b,
      convex_convexHull ℝ _ ha hb (by norm_num) (by norm_num) (by norm_num), by
        rw [smul_add, smul_smul, smul_smul]; norm_num; exact hab⟩,
    fun ⟨a, ha, hax⟩ ↦ ⟨a, ha, a, ha, by rw [← two_smul ℝ a, hax]⟩⟩

/-- **Edge case (3) (`prop-edge-cases`)**: for `n = 1`, `properFVecSet 1 = {(1, 1)}`, so both
`ffVecSet` and `kozlovPolytope` collapse to `{∑_i shift^{d_i}(1, 1)}`. -/
theorem kozlovPolytope_n_one {r : ℕ} (d : Fin r → ℕ) (N : ℕ) (hN : ∀ i, d i + 1 ≤ N) :
    ffVecSet 1 d N hN =
      {∑ i : Fin r, shiftLinearMap (d i) (by have := hN i; omega) (WithLp.toLp 2 ![1, 1])} ∧
    kozlovPolytope 1 d N hN =
      {∑ i : Fin r, shiftLinearMap (d i) (by have := hN i; omega) (WithLp.toLp 2 ![1, 1])} :=
  ffVecSet_and_kozlovPolytope_of_singleton (WithLp.toLp 2 ![1, 1]) (by
    ext v; rw [mem_properFVecSet_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨Δ, hΔ, hv⟩ ↦ hv ▸ by
        ext j; fin_cases j <;> [simpa using hΔ.faceCount_zero; simpa using hΔ.faceCount_one],
      fun hv ↦ hv ▸ ⟨⊤, isSimplicialComplex_top 1, by
        ext j; fin_cases j <;> simp [LowerSet.faceCount_top]⟩⟩) d N hN

/-- **Edge case (4) (`prop-edge-cases`)**: at `n = 0`, `properFVecSet 0 = {(1)}`, so `ffVecSet`
and `kozlovPolytope` reduce to `{∑_i shift^{d_i}(1)}` while `Set.range (completeSkeletonVec 0)`
is empty. -/
theorem kozlovPolytope_n_zero {r : ℕ} (d : Fin r → ℕ) (N : ℕ) (hN : ∀ i, d i + 0 ≤ N) :
    ffVecSet 0 d N hN =
      {∑ i : Fin r, shiftLinearMap (d i) (by have := hN i; omega) (WithLp.toLp 2 ![1])} ∧
    kozlovPolytope 0 d N hN =
      {∑ i : Fin r, shiftLinearMap (d i) (by have := hN i; omega) (WithLp.toLp 2 ![1])} ∧
    Set.range (completeSkeletonVec 0) = ∅ := by
  have h := ffVecSet_and_kozlovPolytope_of_singleton (WithLp.toLp 2 ![1]) (by
    ext v; rw [mem_properFVecSet_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨Δ, hΔ, hv⟩ ↦ hv ▸ by ext j; fin_cases j; simpa using hΔ.faceCount_zero,
      fun hv ↦ hv ▸ ⟨⊤, isSimplicialComplex_top 0, by
        ext j; fin_cases j; simp [LowerSet.faceCount_top]⟩⟩) d N hN
  exact ⟨h.1, h.2, Set.range_eq_empty _⟩

section PermissiveEdgeCase
variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- The set of Hilbert-function vectors of permissive monomial submodules (each slot ideal
distinct from `⊤`, dropping degree-`1` properness) (`prop-edge-cases` (5)). -/
def permissiveMonomialHilbertFVecSet {n r : ℕ} (b : Module.Basis (Fin n) k V) (d : Fin r → ℕ)
    (N : ℕ) : Set (EuclideanSpace ℝ (Fin (N + 1))) :=
  {v | ∃ (M : Submodule (ExteriorAlgebra k V) (Fin r → ExteriorAlgebra k V))
    (hM : IsMonomialSubmodule b M),
    (∀ i : Fin r, slotIdeal M i ≠ ⊤) ∧
    hilbertFVec d N M (hM.isHomogeneous (fun i ↦ (d i : ℤ))) = v}
theorem permissiveMonomialHilbertFVecSet_def {n r : ℕ} (b : Module.Basis (Fin n) k V)
    (d : Fin r → ℕ) (N : ℕ) : permissiveMonomialHilbertFVecSet b d N =
      {v | ∃ (M : Submodule (ExteriorAlgebra k V) (Fin r → ExteriorAlgebra k V))
        (hM : IsMonomialSubmodule b M),
        (∀ i : Fin r, slotIdeal M i ≠ ⊤) ∧
        hilbertFVec d N M (hM.isHomogeneous (fun i ↦ (d i : ℤ))) = v} := by rfl

/-- **Edge case (5) (`prop-edge-cases`)**: dropping properness replaces `kozlovSimplex n` by
the permissive right-angle simplex `rightAngleSimplex (fun j ↦ (n.choose j.val : ℝ))` in every
summand. -/
theorem convexHull_permissiveSum_eq {n r : ℕ} (hn : 1 ≤ n) (b : Module.Basis (Fin n) k V)
    (d : Fin r → ℕ) (N : ℕ) (hN : ∀ i, d i + n ≤ N) :
    convexHull ℝ (permissiveMonomialHilbertFVecSet b d N) =
      ∑ i : Fin r, shiftLinearMap (d i) (by have := hN i; omega) ''
        rightAngleSimplex (fun j : Fin (n + 1) ↦ (n.choose j.val : ℝ)) := by
  have hset : permissiveMonomialHilbertFVecSet b d N =
      ∑ i : Fin r, shiftLinearMap (d i) (by have := hN i; omega) '' permissiveFVecSet n := by
    ext v; rw [permissiveMonomialHilbertFVecSet_def, mem_ofPred_eq, mem_finset_sum_sets]
    refine ⟨fun ⟨M, hM, hne, hv⟩ ↦ ?_, fun ⟨f, hf, hfv⟩ ↦ ?_⟩
    · let Δ : Fin r → LowerSet (Finset (Fin n)) := fun i ↦ stanleyReisnerComplex b (slotIdeal M i)
      refine ⟨fun i ↦ shiftLinearMap (d i) (by have := hN i; omega) (fVec (Δ i)),
        fun i _ ↦ ⟨fVec (Δ i), ⟨Δ i, fun hbot ↦ hne i (by
          rw [← stanleyReisnerIdeal_stanleyReisnerComplex_eq_self b (hM.isIdealDirectSum.2 i),
            show stanleyReisnerComplex b (slotIdeal M i) = ⊥ from hbot,
            stanleyReisnerIdeal_bot]), rfl⟩, rfl⟩,
        (ffVec_def Δ d N hN).symm.trans ((hilbertFVec_of_isMonomialSubmodule hM d N hN).symm.trans
          hv)⟩
    · choose s hs hsf using fun i : Fin r ↦ hf i (Finset.mem_univ i)
      choose Δ hΔne hΔf using fun i : Fin r ↦ hs i
      refine ⟨indicatorSubmodule b Δ, isMonomialSubmodule_indicatorSubmodule b Δ,
        fun i htop ↦ hΔne i ?_, by
          rw [hilbertFVec_indicatorSubmodule b Δ d N hN, ffVec_def, ← hfv]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [hΔf i, hsf i]⟩
      rw [indicatorSubmodule_def, slotIdeal_directSumSubmodule] at htop
      have := congrArg (stanleyReisnerComplex b) htop
      rwa [stanleyReisnerComplex_stanleyReisnerIdeal, stanleyReisnerComplex_top] at this
  rw [hset, convexHull_finset_sum_eq]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [convexHull_linearMap_image_eq, convexHull_permissiveFVecSet_eq_rightAngleSimplex hn]

end PermissiveEdgeCase

/-! ### 4. Dimension Formula (`prop-dimension`) and Worked Example (`ex-worked`) -/

private lemma vectorSpan_kozlovSimplex {n : ℕ} (hn : 1 ≤ n) :
    vectorSpan ℝ (kozlovSimplex n) =
      Submodule.span ℝ ((fun k : Fin (n + 1) ↦ EuclideanSpace.single k (1 : ℝ)) ''
        {k : Fin (n + 1) | 2 ≤ k.val}) := by
  refine le_antisymm ?_ ?_
  · rw [vectorSpan_def, Submodule.span_le]; rintro _ ⟨x, hx, y, hy, rfl⟩
    dsimp only; rw [vsub_eq_sub]
    have h0 : (x - y) 0 = 0 := by
      simp [mem_kozlovSimplex_zero_eq_one n x hx, mem_kozlovSimplex_zero_eq_one n y hy]
    have h1 : (x - y) ⟨1, by omega⟩ = 0 := by
      simp [mem_kozlovSimplex_one_eq hn hx, mem_kozlovSimplex_one_eq hn hy]
    have hexp : x - y = ∑ k ∈ Finset.univ.filter (fun k : Fin (n + 1) ↦ 2 ≤ k.val),
        (x - y) k • EuclideanSpace.single k (1 : ℝ) := by
      ext j; rw [WithLp.ofLp_sum, Finset.sum_apply]
      by_cases hj : 2 ≤ j.val
      · rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [hkj.symm])
          (fun h ↦ (h (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)).elim)]; simp
      · rw [Finset.sum_eq_zero fun k hk ↦ by
          have : j ≠ k := fun h ↦ hj (h ▸ (Finset.mem_filter.mp hk).2); simp [this]]
        rcases Nat.lt_or_eq_of_le (show j.val ≤ 1 by omega) with hlt | heq
        · exact (Fin.ext (by change j.val = 0; omega) : j = 0) ▸ h0
        · exact (Fin.ext heq : j = ⟨1, by omega⟩) ▸ h1
    rw [hexp]; exact Submodule.sum_mem _ fun k hk ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, (Finset.mem_filter.mp hk).2, rfl⟩)
  · rw [Submodule.span_le]; rintro _ ⟨k, hk, rfl⟩; rw [Set.mem_ofPred_eq] at hk
    have hpos : (0 : ℝ) < (n.choose k.val : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (by have := k.isLt; omega))
    let Δ₁ := completeSkeletonComplex n k.val; let Δ₂ := completeSkeletonComplex n (k.val - 1)
    have h1 : fVec Δ₁ ∈ kozlovSimplex n :=
      subset_convexHull ℝ _ ⟨Δ₁, isSimplicialComplex_completeSkeletonComplex (by omega), rfl⟩
    have h2 : fVec Δ₂ ∈ kozlovSimplex n :=
      subset_convexHull ℝ _ ⟨Δ₂, isSimplicialComplex_completeSkeletonComplex (by omega), rfl⟩
    have hdiff : fVec Δ₁ -ᵥ fVec Δ₂ =
        (n.choose k.val : ℝ) • EuclideanSpace.single k (1 : ℝ) := by
      ext j; simp only [vsub_eq_sub, WithLp.ofLp_sub, Pi.sub_apply, fVec_apply, WithLp.ofLp_smul,
        Pi.smul_apply, smul_eq_mul, PiLp.single_apply]
      by_cases hjk : j = k
      · subst hjk; rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, mul_one,
          faceCount_completeSkeletonComplex_of_le le_rfl,
          faceCount_completeSkeletonComplex_of_gt (by omega), Nat.cast_zero, sub_zero]
      · rw [ite_eq_right_iff.mpr fun h ↦ (hjk h).elim, mul_zero]
        have hjv : j.val ≠ k.val := fun h ↦ hjk (Fin.ext h)
        by_cases hlt : j.val < k.val
        · rw [faceCount_completeSkeletonComplex_of_le hlt.le,
            faceCount_completeSkeletonComplex_of_le (by omega), sub_self]
        · rw [faceCount_completeSkeletonComplex_of_gt (by omega),
            faceCount_completeSkeletonComplex_of_gt (by omega), sub_self]
    have hmem := Submodule.smul_mem _ (n.choose k.val : ℝ)⁻¹ (vsub_mem_vectorSpan ℝ h1 h2)
    rwa [hdiff, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul] at hmem

/-- **Dimension formula (`prop-dimension`)**: for `1 ≤ n`, the affine dimension of
`kozlovPolytope n d N hN` equals the cardinality of `⋃_i {d_i + 2, ..., d_i + n}`. -/
theorem affineDim_kozlovPolytope {n r : ℕ} (hn : 1 ≤ n) (d : Fin r → ℕ) (N : ℕ)
    (hN : ∀ i, d i + n ≤ N) :
    Convex.affineDim (kozlovPolytope n d N hN) =
      (Finset.univ.biUnion fun i : Fin r ↦ Finset.Icc (d i + 2) (d i + n)).card := by
  let T : Finset (Fin (N + 1)) :=
    Finset.univ.filter fun m : Fin (N + 1) ↦ ∃ i : Fin r, d i + 2 ≤ m.val ∧ m.val ≤ d i + n
  have hspan : vectorSpan ℝ (kozlovPolytope n d N hN) =
      Submodule.span ℝ ((fun m : Fin (N + 1) ↦ EuclideanSpace.single m (1 : ℝ)) ''
        (T : Set (Fin (N + 1)))) := by
    rw [kozlovPolytope_def, vectorSpan_finset_sum Finset.univ _
      (fun i _ ↦ (kozlovSimplex_nonempty n).image _)]
    have hterm : ∀ i : Fin r,
        vectorSpan ℝ (shiftLinearMap (d i) (by have := hN i; omega) '' kozlovSimplex n) =
          Submodule.span ℝ ((fun m : Fin (N + 1) ↦ EuclideanSpace.single m (1 : ℝ)) ''
            {m : Fin (N + 1) | d i + 2 ≤ m.val ∧ m.val ≤ d i + n}) := fun i ↦ by
      rw [vectorSpan_linearMap_image, vectorSpan_kozlovSimplex hn, Submodule.map_span]
      congr 1; ext y; simp only [Set.mem_image, Set.mem_ofPred_eq]; refine ⟨?_, ?_⟩
      · rintro ⟨_, ⟨k, hk, rfl⟩, rfl⟩; rw [shiftLinearMap_single]
        exact ⟨⟨d i + k.val, by have := hN i; have := k.isLt; omega⟩,
          ⟨by dsimp; omega, by dsimp; have := k.isLt; omega⟩, rfl⟩
      · rintro ⟨m, ⟨h1, h2⟩, rfl⟩
        exact ⟨EuclideanSpace.single ⟨m.val - d i, by omega⟩ (1 : ℝ),
          ⟨⟨m.val - d i, by omega⟩, by dsimp; omega, rfl⟩,
          by rw [shiftLinearMap_single]; congr 1; ext; dsimp; omega⟩
    simp_rw [hterm, Finset.mem_univ, iSup_pos, ← Submodule.span_iUnion]
    congr 1; ext y; simp only [Set.mem_iUnion, Set.mem_image, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_univ, true_and, T]
    exact ⟨fun ⟨i, m, hm, hmy⟩ ↦ ⟨m, ⟨i, hm⟩, hmy⟩, fun ⟨m, ⟨i, hm⟩, hmy⟩ ↦ ⟨i, m, hm, hmy⟩⟩
  have hli : LinearIndependent ℝ (fun m : T ↦ EuclideanSpace.single m.1 (1 : ℝ)) :=
    (show LinearIndependent ℝ (fun m : Fin (N + 1) ↦ EuclideanSpace.single m (1 : ℝ)) by
      convert (EuclideanSpace.basisFun (Fin (N + 1)) ℝ).toBasis.linearIndependent using 1
      ext m j; simp [EuclideanSpace.basisFun_apply]).comp Subtype.val Subtype.val_injective
  have hcard : T.card =
      (Finset.univ.biUnion fun i : Fin r ↦ Finset.Icc (d i + 2) (d i + n)).card := by
    rw [← Finset.card_image_of_injective T Fin.val_injective]; congr 1; ext a
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_biUnion, Finset.mem_Icc, T]
    exact ⟨fun ⟨_, ⟨i, h1, h2⟩, hm⟩ ↦ ⟨i, hm ▸ h1, hm ▸ h2⟩,
      fun ⟨i, h1, h2⟩ ↦ ⟨⟨a, by have := hN i; omega⟩, ⟨i, h1, h2⟩, rfl⟩⟩
  rw [Convex.affineDim_def, hspan,
    show ((fun m : Fin (N + 1) ↦ EuclideanSpace.single m (1 : ℝ)) '' (T : Set (Fin (N + 1)))) =
      Set.range (fun m : T ↦ EuclideanSpace.single m.1 (1 : ℝ)) by ext; simp,
    finrank_span_eq_card hli, Fintype.card_coe, hcard]

/-- Upper bound in `prop-dimension`: `dim Koz(n; d) ≤ r * (n - 1)`. -/
theorem affineDim_kozlovPolytope_le_mul {n r : ℕ} (hn : 1 ≤ n) (d : Fin r → ℕ) (N : ℕ)
    (hN : ∀ i, d i + n ≤ N) : Convex.affineDim (kozlovPolytope n d N hN) ≤ r * (n - 1) := by
  rw [affineDim_kozlovPolytope hn d N hN]
  calc (Finset.univ.biUnion fun i : Fin r ↦ Finset.Icc (d i + 2) (d i + n)).card
      ≤ ∑ i : Fin r, (Finset.Icc (d i + 2) (d i + n)).card := Finset.card_biUnion_le
    _ = ∑ _i : Fin r, (n - 1) := Finset.sum_congr rfl fun _ _ ↦ by rw [Nat.card_Icc]; omega
    _ = r * (n - 1) := by simp

/-- Sharpness characterization in `prop-dimension`: for monotone shifts `d`,
`dim Koz(n; d) = r * (n - 1)` iff consecutive shifts satisfy `d (i + 1) - d i ≥ n - 1`. -/
theorem affineDim_kozlovPolytope_eq_mul_iff {n r : ℕ} (hn : 1 ≤ n) {d : Fin r → ℕ}
    (hd : Monotone d) (N : ℕ) (hN : ∀ i, d i + n ≤ N) :
    Convex.affineDim (kozlovPolytope n d N hN) = r * (n - 1) ↔
      ∀ i : Fin r, ∀ hi : i.val + 1 < r, n - 1 ≤ d ⟨i.val + 1, hi⟩ - d i := by
  let I : Fin r → Finset ℕ := fun i ↦ Finset.Icc (d i + 2) (d i + n)
  have hsum : ∑ i : Fin r, (I i).card = r * (n - 1) := by
    simp [I, Nat.card_Icc, show ∀ i, d i + n + 1 - (d i + 2) = n - 1 by intro; omega]
  rw [affineDim_kozlovPolytope hn d N hN]; refine ⟨fun heq i hi ↦ ?_, fun hgap ↦ ?_⟩
  · by_cases hn1 : n = 1
    · omega
    · let j : Fin r := ⟨i.val + 1, hi⟩; by_contra hlt; change ¬ n - 1 ≤ d j - d i at hlt
      have hle : d i ≤ d j := hd (Fin.le_def.mpr (by dsimp [j]; omega))
      have hji : j ≠ i := fun h ↦ by have := congrArg Fin.val h; dsimp [j] at this; omega
      have hsplit : Finset.univ.biUnion I = I i ∪ (Finset.univ.erase i).biUnion I := by
        rw [← Finset.biUnion_insert, Finset.insert_erase (Finset.mem_univ i)]
      have hinter : 1 ≤ (I i ∩ (Finset.univ.erase i).biUnion I).card :=
        Finset.card_pos.mpr ⟨d j + 2, Finset.mem_inter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
          Finset.mem_biUnion.mpr ⟨j, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩,
            Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩⟩⟩
      have hadd := Finset.card_union_add_card_inter (I i) ((Finset.univ.erase i).biUnion I)
      have hle_s : ((Finset.univ.erase i).biUnion I).card ≤ ∑ k ∈ Finset.univ.erase i, (I k).card :=
        Finset.card_biUnion_le
      have htot := Finset.add_sum_erase Finset.univ (fun k : Fin r ↦ (I k).card) (Finset.mem_univ i)
      rw [hsplit] at heq; omega
  · have hstep : ∀ p q : Fin r, p < q → d p + (n - 1) ≤ d q := fun p q hpq ↦ by
      have hp1 : p.val + 1 < r := lt_of_le_of_lt hpq q.isLt
      have := hgap p hp1
      have : d ⟨p.val + 1, hp1⟩ ≤ d q := hd (Fin.le_def.mpr hpq)
      have : d p ≤ d ⟨p.val + 1, hp1⟩ := hd (Fin.le_def.mpr (by dsimp; omega)); omega
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin r))) I := fun i _ j _ hij ↦ by
      rw [Function.onFun, Finset.disjoint_left]; intro a hai haj; rw [Finset.mem_Icc] at hai haj
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have := hstep i j hlt; omega
      · have := hstep j i hgt; omega
    rw [Finset.card_biUnion (fun i hi j hj hij ↦ hdisj hi hj hij), hsum]

/-- **Worked example (`ex-worked`)**: at `n = 3, r = 2, d = (0, 1), N = 4`, for `Δ₁ = ⊤` and
`Δ₂ = completeSkeletonComplex 3 1`, the `ff`-vector and indicator Hilbert vector equal
`(1, 4, 6, 1, 0)`; `kozlovPolytope 3 ![0, 1] 4 _` has affine dimension `3` and exactly `7` extreme
points; and `(1, 4, 6, 1, 0)` lies in the polytope, is not extreme, and is tight on `x 2 ≤ 6` and
`0 ≤ x 4`. -/
theorem ex_worked {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    (b : Module.Basis (Fin 3) k V) :
    let d : Fin 2 → ℕ := ![0, 1]
    let hN : ∀ i : Fin 2, d i + 3 ≤ 4 := fun i ↦ by fin_cases i <;> decide
    let Δ : Fin 2 → LowerSet (Finset (Fin 3)) := ![⊤, completeSkeletonComplex 3 1]
    let p : EuclideanSpace ℝ (Fin 5) := WithLp.toLp 2 ![1, 4, 6, 1, 0]
    let V7 : Set (EuclideanSpace ℝ (Fin 5)) :=
      {WithLp.toLp 2 ![1, 4, 3, 0, 0], WithLp.toLp 2 ![1, 4, 3, 3, 0],
       WithLp.toLp 2 ![1, 4, 3, 3, 1], WithLp.toLp 2 ![1, 4, 6, 0, 0],
       WithLp.toLp 2 ![1, 4, 6, 3, 1], WithLp.toLp 2 ![1, 4, 6, 4, 0],
       WithLp.toLp 2 ![1, 4, 6, 4, 1]}
    (∀ i : Fin 2, IsSimplicialComplex (Δ i)) ∧ ffVec Δ d 4 hN = p ∧
    hilbertFVec d 4 (indicatorSubmodule b Δ) (isHomogeneous_indicatorSubmodule b Δ d) = p ∧
    Convex.affineDim (kozlovPolytope 3 d 4 hN) = 3 ∧
    (kozlovPolytope 3 d 4 hN).extremePoints ℝ = V7 ∧ V7.ncard = 7 ∧
    p ∈ kozlovPolytope 3 d 4 hN ∧ p ∉ (kozlovPolytope 3 d 4 hN).extremePoints ℝ ∧
    (∀ x ∈ kozlovPolytope 3 d 4 hN, x 2 ≤ 6 ∧ 0 ≤ x 4) ∧ p 2 = 6 ∧ p 4 = 0 := by
  intro d hN Δ p V7
  have hsc : ∀ i : Fin 2, IsSimplicialComplex (Δ i) := fun i ↦ by
    fin_cases i <;> first | exact isSimplicialComplex_top 3 |
      exact isSimplicialComplex_completeSkeletonComplex (by decide)
  have hff : ffVec Δ d 4 hN = p := by
    ext j; rw [ffVec_apply, Fin.sum_univ_two]
    fin_cases j <;> simp [d, Δ, p, LowerSet.faceCount_top, faceCount_completeSkeletonComplex_of_le,
      faceCount_completeSkeletonComplex_of_gt] <;> norm_num
  have hdim : Convex.affineDim (kozlovPolytope 3 d 4 hN) = 3 := by
    rw [affineDim_kozlovPolytope (by decide) d 4 hN,
      show (Finset.univ.biUnion fun i : Fin 2 ↦ Finset.Icc (d i + 2) (d i + 3)) = {2, 3, 4} by
        ext a; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_Icc,
          Finset.mem_insert, Finset.mem_singleton, Fin.exists_fin_two, d,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; omega]; decide
  let A : EuclideanSpace ℝ (Fin 4) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 5) :=
    (shiftLinearMap 1 (by decide : 1 + 4 ≤ 5)).toAffineMap +
      AffineMap.const ℝ _ (WithLp.toLp 2 ![1, 1, 0, 0, 0])
  have hA_apply : ∀ z : EuclideanSpace ℝ (Fin 4),
      A z = WithLp.toLp 2 ![1, z 0 + 1, z 1, z 2, z 3] := fun z ↦ by
    ext j; fin_cases j <;> simp [A, shiftLinearMap_apply]
  have hA_inj : Function.Injective A := fun x y hxy ↦ by
    rw [hA_apply, hA_apply] at hxy
    ext k; have hk := congrArg (fun u : EuclideanSpace ℝ (Fin 5) ↦ u k.succ) hxy
    fin_cases k <;> simpa using hk
  have hK0 : ∀ x ∈ kozlovPolytope 3 d 4 hN, x 0 = 1 := fun x hx ↦ by
    rw [kozlovPolytope_def, Fin.sum_univ_two, Set.mem_add] at hx
    rcases hx with ⟨_, ⟨y₁, hy₁, rfl⟩, _, ⟨y₂, hy₂, rfl⟩, rfl⟩
    simp [d, shiftLinearMap_apply, mem_kozlovSimplex_zero_eq_one 3 y₁ hy₁]
  have hK_eq : kozlovPolytope 3 d 4 hN =
      A '' rightAnglePolytope (kozlovVec 3) (rankTwoShifts 1) (3 + 1)
        (rankTwoShifts_bound 3 1) := by
    have hproj := projDropZero_kozlovPolytope_eq_rightAnglePolytope_add (by decide : 1 ≤ 3) d 4 hN
    have htr : ∀ z : EuclideanSpace ℝ (Fin 4),
        projDropZero (A z) = z + EuclideanSpace.single (0 : Fin 4) (1 : ℝ) := fun z ↦ by
      ext k; fin_cases k <;> simp [hA_apply]
    rw [show (Finset.univ.filter fun i : Fin 2 ↦ 1 ≤ d i) = {1} by
        ext i; fin_cases i <;> simp [d], Finset.sum_singleton,
      show rightAnglePolytope (kozlovVec 3) d 4 hN = rightAnglePolytope (kozlovVec 3)
        (rankTwoShifts 1) (3 + 1) (rankTwoShifts_bound 3 1) by
          rw [rightAnglePolytope_def, rightAnglePolytope_def]; rfl] at hproj
    ext x; refine ⟨fun hx ↦ ?_, fun ⟨z, hz, hzx⟩ ↦ ?_⟩
    · rcases (hproj ▸ Set.mem_image_of_mem projDropZero hx) with ⟨z, hz, hzx⟩
      exact ⟨z, hz, eq_of_coord_zero_eq_of_projDropZero_eq ((by simp [hA_apply] : A z 0 = 1).trans
        (hK0 x hx).symm) (by simpa [d] using (htr z).trans hzx)⟩
    · subst hzx
      rcases (hproj ▸ ⟨z, hz, by simpa [d] using (htr z).symm⟩ :
        projDropZero (A z) ∈ projDropZero '' kozlovPolytope 3 d 4 hN) with ⟨x, hx, hxz⟩
      exact (eq_of_coord_zero_eq_of_projDropZero_eq ((hK0 x hx).trans
        (by simp [hA_apply] : A z 0 = 1).symm) hxz) ▸ hx
  have hext : (kozlovPolytope 3 d 4 hN).extremePoints ℝ = V7 := by
    rw [hK_eq, extremePoints_image_affineMap A hA_inj,
      extremePoints_rightAnglePolytope_rankTwo_eq_image (kozlovVec 3) 1, Set.image_image]
    have hmat : ∀ i j : Fin 3, extremalMatrix (kozlovVec 3) 1 i j ↔
        ¬ (1 ≤ i.val ∧ j.val < 2 ∧ (j.val < i.val - 1 ∨ j.val = i.val - 1 + 1)) := fun i j ↦ by
      rw [← not_iff_not, not_not]
      exact thm_kozlov_matrix (n := 3) (d := 1) (by decide) (by decide) i j
    have hval : ∀ i j : Fin 3,
        A (firstLegVertex (kozlovVec 3) 1 i + secondLegVertex (kozlovVec 3) 1 j) =
          match i.val, j.val with
          | 0, 0 => WithLp.toLp 2 ![1, 4, 3, 0, 0] | 0, 1 => WithLp.toLp 2 ![1, 4, 3, 3, 0]
          | 0, 2 => WithLp.toLp 2 ![1, 4, 3, 3, 1] | 1, 0 => WithLp.toLp 2 ![1, 4, 6, 0, 0]
          | 1, 1 => WithLp.toLp 2 ![1, 4, 6, 3, 0] | 1, 2 => WithLp.toLp 2 ![1, 4, 6, 3, 1]
          | 2, 0 => WithLp.toLp 2 ![1, 4, 6, 1, 0] | 2, 1 => WithLp.toLp 2 ![1, 4, 6, 4, 0]
          | _, _ => WithLp.toLp 2 ![1, 4, 6, 4, 1] := fun i j ↦ by
      fin_cases i <;> fin_cases j <;> (ext k; fin_cases k <;>
        simp [hA_apply, firstLegVertex_apply, secondLegVertex_apply, kozlovVec_apply] <;> norm_num)
    ext x; refine ⟨fun ⟨⟨i, j⟩, hij, h⟩ ↦ ?_, fun hx ↦ ?_⟩
    · rw [mem_ofPred_eq, hmat] at hij; dsimp only at h; rw [← h, hval i j]
      fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> simp [V7]
    · simp only [V7, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨(0, 0), (hmat 0 0).mpr (by decide), hval 0 0⟩
      · exact ⟨(0, 1), (hmat 0 1).mpr (by decide), hval 0 1⟩
      · exact ⟨(0, 2), (hmat 0 2).mpr (by decide), hval 0 2⟩
      · exact ⟨(1, 0), (hmat 1 0).mpr (by decide), hval 1 0⟩
      · exact ⟨(1, 2), (hmat 1 2).mpr (by decide), hval 1 2⟩
      · exact ⟨(2, 1), (hmat 2 1).mpr (by decide), hval 2 1⟩
      · exact ⟨(2, 2), (hmat 2 2).mpr (by decide), hval 2 2⟩
  have hcard : V7.ncard = 7 := by
    rw [← hext, hK_eq, extremePoints_image_affineMap A hA_inj,
      Set.ncard_image_of_injective _ hA_inj,
      ncard_extremePoints_kozlovVec (n := 3) (d := 1) (by decide) (by decide)]; decide
  have hp_not_ext : p ∉ (kozlovPolytope 3 d 4 hN).extremePoints ℝ := by
    rw [hext]; simp only [V7, Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro (h | h | h | h | h | h | h) <;> first
      | (have h2 := congrArg (fun z : EuclideanSpace ℝ (Fin 5) ↦ z 2) h; norm_num [p] at h2; done)
      | (have h3 := congrArg (fun z : EuclideanSpace ℝ (Fin 5) ↦ z 3) h; norm_num [p] at h3)
  have htight : ∀ x ∈ kozlovPolytope 3 d 4 hN, x 2 ≤ 6 ∧ 0 ≤ x 4 := fun x hx ↦ by
    rw [kozlovPolytope_def, Fin.sum_univ_two, Set.mem_add] at hx
    rcases hx with ⟨_, ⟨y₁, hy₁, rfl⟩, _, ⟨y₂, hy₂, rfl⟩, rfl⟩
    have h1 := mem_projDropZero_kozlovSimplex_fin_three_iff.mp (Set.mem_image_of_mem _ hy₁)
    have h2 := mem_projDropZero_kozlovSimplex_fin_three_iff.mp (Set.mem_image_of_mem _ hy₂)
    simp only [projDropZero_apply] at h1 h2
    simp only [d, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      WithLp.ofLp_add, Pi.add_apply, shiftLinearMap_apply]
    exact ⟨by change y₁ (Fin.succ 1) + y₂ (Fin.succ 0) ≤ 6; linarith [h1.2.1, h2.1],
      by change 0 ≤ 0 + y₂ (Fin.succ 2); linarith [h2.2.2.2]⟩
  exact ⟨hsc, hff, (hilbertFVec_indicatorSubmodule b Δ d 4 hN).trans hff, hdim, hext, hcard,
    (convexHull_ffVecSet_eq_kozlovPolytope 3 d 4 hN) ▸ subset_convexHull ℝ _ ⟨Δ, hsc, hff⟩,
    hp_not_ext, htight, by norm_num [p], by norm_num [p]⟩

end Papers.arxiv_2609_23605
