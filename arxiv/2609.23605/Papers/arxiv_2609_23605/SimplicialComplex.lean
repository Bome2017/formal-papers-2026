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

public import PaperLib.Combinatorics.SetFamily.Cascade
public import PaperLib.Geometry.Convex.Polytope.MinkowskiVertex

import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Simplicial Complexes, Projections, Shifts, and Right-Angle Simplices

Formalization of the foundational combinatorial and geometric objects of `arXiv:2609.23605`
(`exterior-convex_article1_latest.tex`):

1. **Simplicial complexes and $f$-vectors (`def-complex`, `def-proper`, `eq:Splus`)**:
   proper simplicial complexes `IsSimplicialComplex` on `Fin n`, equivalence
   `simplicialComplexEquivAbstract` with `AbstractSimplicialComplex (Fin n)`, $f$-vectors
   `fVec Δ : EuclideanSpace ℝ (Fin (n + 1))`, finite sets `properFVecSet n` ($S_n$) and
   `permissiveFVecSet n` ($S_n^+$), and the $n = 3$ non-injectivity witness for `(1, 3, 1, 0)`.
2. **Projections, shifts, and right-angle simplices (`sec-notation`, `def-shift`, `def-rasimp`,
   `def-kozvec`)**: `projDropZero`, `shiftLinearMap`, `legVertex`, `rightAngleSimplex`,
   `rightAnglePolytope`, `kozlovVec`, and `onesVec`.

## Main declarations

- `Papers.arxiv_2609_23605.IsSimplicialComplex`,
  `Papers.arxiv_2609_23605.simplicialComplexEquivAbstract`,
  `Papers.arxiv_2609_23605.fVec`, `Papers.arxiv_2609_23605.properFVecSet`,
  `Papers.arxiv_2609_23605.permissiveFVecSet`,
  `Papers.arxiv_2609_23605.exists_three_simplicialComplex_fVec_fin_three`
- `Papers.arxiv_2609_23605.projDropZero`, `Papers.arxiv_2609_23605.shiftLinearMap`,
  `Papers.arxiv_2609_23605.legVertex`, `Papers.arxiv_2609_23605.rightAngleSimplex`,
  `Papers.arxiv_2609_23605.rightAnglePolytope`, `Papers.arxiv_2609_23605.kozlovVec`,
  `Papers.arxiv_2609_23605.onesVec`

## Formalization Notes

None.
-/

@[expose] public section

open Set Finset
open scoped Pointwise RealInnerProductSpace

namespace Papers.arxiv_2609_23605

private lemma linearIndependent_upperTri {n : ℕ} {v : Fin n → EuclideanSpace ℝ (Fin n)}
    (hupper : ∀ k j : Fin n, j < k → v j k = 0) (hdiag : ∀ k : Fin n, v k k ≠ 0) :
    LinearIndependent ℝ v := by
  rw [Fintype.linearIndependent_iff]; intro g hsum j
  have hstrong : ∀ m : ℕ, ∀ k : Fin n, n - 1 - k.val ≤ m → g k = 0 := by
    intro m; induction m with
    | zero =>
      intro k hk; have hcoord := congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z k) hsum
      simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
        WithLp.ofLp_zero, Pi.zero_apply] at hcoord
      rw [Finset.sum_eq_single k (fun i _ hik ↦ by
        rw [hupper k i (lt_of_le_of_ne (Fin.le_def.mpr (by have := i.isLt; omega)) hik), mul_zero])
        (fun hm ↦ False.elim (hm (Finset.mem_univ _)))] at hcoord
      exact (mul_eq_zero.mp hcoord).resolve_right (hdiag k)
    | succ m ih =>
      intro k hk; have hcoord := congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z k) hsum
      simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
        WithLp.ofLp_zero, Pi.zero_apply] at hcoord
      rw [Finset.sum_eq_single k (fun i _ hik ↦ by
        by_cases hlt : i < k
        · rw [hupper k i hlt, mul_zero]
        · rw [ih i (by have := Fin.lt_def.mp (lt_of_le_of_ne (Fin.not_lt.mp hlt) hik.symm); omega),
            zero_mul]) (fun hm ↦ False.elim (hm (Finset.mem_univ _)))] at hcoord
      exact (mul_eq_zero.mp hcoord).resolve_right (hdiag k)
  exact hstrong (n - 1 - j.val) j le_rfl

/-! ### 1. Simplicial Complexes, f-Vectors, and Properness -/

section SimplicialComplexes

/-- A downward-closed family `Δ : LowerSet (Finset (Fin n))` is a **simplicial complex** in the
strict (Kozlov) convention (`def-complex`) if it contains `∅` and every singleton `{i}`. -/
def IsSimplicialComplex {n : ℕ} (Δ : LowerSet (Finset (Fin n))) : Prop :=
  (∅ : Finset (Fin n)) ∈ Δ ∧ ∀ i : Fin n, ({i} : Finset (Fin n)) ∈ Δ

theorem isSimplicialComplex_def {n : ℕ} (Δ : LowerSet (Finset (Fin n))) :
    IsSimplicialComplex Δ =
      ((∅ : Finset (Fin n)) ∈ Δ ∧ ∀ i : Fin n, ({i} : Finset (Fin n)) ∈ Δ) := rfl

@[simp, grind =] theorem isSimplicialComplex_iff {n : ℕ} {Δ : LowerSet (Finset (Fin n))} :
    IsSimplicialComplex Δ ↔
      (∅ : Finset (Fin n)) ∈ Δ ∧ ∀ i : Fin n, ({i} : Finset (Fin n)) ∈ Δ := Iff.rfl

theorem IsSimplicialComplex.ne_bot {n : ℕ} {Δ : LowerSet (Finset (Fin n))}
    (hΔ : IsSimplicialComplex Δ) : Δ ≠ ⊥ := LowerSet.empty_mem_finset_iff_ne_bot.mp hΔ.1
theorem IsSimplicialComplex.faceCount_zero {n : ℕ} {Δ : LowerSet (Finset (Fin n))}
    (hΔ : IsSimplicialComplex Δ) : Δ.faceCount 0 = 1 := LowerSet.faceCount_zero_of_ne_bot hΔ.ne_bot
theorem IsSimplicialComplex.faceCount_one {n : ℕ} {Δ : LowerSet (Finset (Fin n))}
    (hΔ : IsSimplicialComplex Δ) : Δ.faceCount 1 = n := by
  have hfaces : Δ.facesOfCard 1 = (Finset.univ : Finset (Fin n)).powersetCard 1 := by
    ext σ; rw [LowerSet.mem_facesOfCard, Finset.mem_powersetCard_univ]
    refine ⟨And.right, fun hcard ↦ ⟨?_, hcard⟩⟩
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hcard; exact hΔ.2 i
  rw [LowerSet.faceCount_def, hfaces, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin, Nat.choose_one_right]

/-- Equivalence between strict simplicial complexes `{Δ : LowerSet (Finset (Fin n)) // ...}` and
Mathlib's `AbstractSimplicialComplex (Fin n)`. -/
def simplicialComplexEquivAbstract (n : ℕ) :
    {Δ : LowerSet (Finset (Fin n)) // IsSimplicialComplex Δ} ≃ AbstractSimplicialComplex (Fin n)
    where
  toFun Δ :=
    { faces := {σ : Finset (Fin n) | σ ∈ Δ.1 ∧ σ.Nonempty}
      isRelLowerSet_faces := fun {_} hσ ↦ ⟨hσ.2, fun _ hτσ hτne ↦ ⟨Δ.1.lower hτσ hσ.1, hτne⟩⟩
      singleton_mem := fun i ↦ ⟨Δ.2.2 i, Finset.singleton_nonempty i⟩ }
  invFun K :=
    ⟨⟨{σ : Finset (Fin n) | σ = ∅ ∨ σ ∈ K}, fun _ τ hτσ hσ ↦
      τ.eq_empty_or_nonempty.elim (fun h ↦ Or.inl h) fun hτne ↦
        hσ.elim (fun h ↦ Or.inl (Finset.subset_empty.mp (h ▸ hτσ)))
          fun hσK ↦ Or.inr ((K.isRelLowerSet_faces hσK).2 hτσ hτne)⟩,
      Or.inl rfl, fun i ↦ Or.inr (K.singleton_mem i)⟩
  left_inv Δ := Subtype.ext <| SetLike.ext fun σ ↦
    σ.eq_empty_or_nonempty.elim (fun h ↦ by subst h; exact ⟨fun _ ↦ Δ.2.1, fun _ ↦ Or.inl rfl⟩)
      fun hσne ↦ ⟨fun h ↦ h.elim (fun he ↦ False.elim (hσne.ne_empty he)) And.left,
        fun h ↦ Or.inr ⟨h, hσne⟩⟩
  right_inv K := AbstractSimplicialComplex.ext <| Set.ext fun _ ↦
    ⟨fun h ↦ h.1.elim (fun he ↦ False.elim (h.2.ne_empty he)) id,
      fun h ↦ ⟨Or.inr h, (K.isRelLowerSet_faces h).1⟩⟩

@[simp] theorem mem_simplicialComplexEquivAbstract_iff {n : ℕ}
    {Δ : {Δ : LowerSet (Finset (Fin n)) // IsSimplicialComplex Δ}} {σ : Finset (Fin n)} :
    σ ∈ simplicialComplexEquivAbstract n Δ ↔ σ ∈ Δ.1 ∧ σ.Nonempty := by rfl

@[simp] theorem mem_simplicialComplexEquivAbstract_symm_iff {n : ℕ}
    {K : AbstractSimplicialComplex (Fin n)} {σ : Finset (Fin n)} :
    σ ∈ ((simplicialComplexEquivAbstract n).symm K).1 ↔ σ = ∅ ∨ σ ∈ K := by rfl

/-- The **$f$-vector** `(f_0(Δ), ..., f_n(Δ))` of `Δ` in `EuclideanSpace ℝ (Fin (n + 1))`
(`def-complex`). -/
noncomputable def fVec {n : ℕ} (Δ : LowerSet (Finset (Fin n))) : EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 fun j : Fin (n + 1) ↦ (Δ.faceCount j.val : ℝ)

theorem fVec_def {n : ℕ} (Δ : LowerSet (Finset (Fin n))) :
    fVec Δ = WithLp.toLp 2 fun j : Fin (n + 1) ↦ (Δ.faceCount j.val : ℝ) := rfl
@[simp] theorem fVec_apply {n : ℕ} (Δ : LowerSet (Finset (Fin n))) (j : Fin (n + 1)) :
    fVec Δ j = (Δ.faceCount j.val : ℝ) := rfl
@[simp] theorem fVec_bot (n : ℕ) : fVec (⊥ : LowerSet (Finset (Fin n))) = 0 := by ext; simp
theorem fVec_zero_of_ne_bot {n : ℕ} {Δ : LowerSet (Finset (Fin n))} (hΔ : Δ ≠ ⊥) :
    fVec Δ 0 = 1 := by simp [LowerSet.faceCount_zero_of_ne_bot hΔ]
theorem fVec_succ_zero_of_isSimplicialComplex {n : ℕ} (hn : 1 ≤ n)
    {Δ : LowerSet (Finset (Fin n))} (hΔ : IsSimplicialComplex Δ) :
    fVec Δ ⟨1, by omega⟩ = n := by simp [hΔ.faceCount_one]

/-- The finite set $S_n \subseteq \mathbb{R}^{n+1}$ of proper $f$-vectors (`def-proper`). -/
def properFVecSet (n : ℕ) : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
  {v | ∃ Δ : LowerSet (Finset (Fin n)), IsSimplicialComplex Δ ∧ fVec Δ = v}
/-- The finite set $S_n^+ \subseteq \mathbb{R}^{n+1}$ of nonempty order-ideal $f$-vectors
(`eq:Splus`). -/
def permissiveFVecSet (n : ℕ) : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
  {v | ∃ Δ : LowerSet (Finset (Fin n)), Δ ≠ ⊥ ∧ fVec Δ = v}

theorem mem_properFVecSet_iff {n : ℕ} {v : EuclideanSpace ℝ (Fin (n + 1))} :
    v ∈ properFVecSet n ↔ ∃ Δ : LowerSet (Finset (Fin n)), IsSimplicialComplex Δ ∧ fVec Δ = v :=
  Iff.rfl
theorem mem_permissiveFVecSet_iff {n : ℕ} {v : EuclideanSpace ℝ (Fin (n + 1))} :
    v ∈ permissiveFVecSet n ↔ ∃ Δ : LowerSet (Finset (Fin n)), Δ ≠ ⊥ ∧ fVec Δ = v := Iff.rfl
theorem properFVecSet_subset_permissiveFVecSet (n : ℕ) :
    properFVecSet n ⊆ permissiveFVecSet n := fun _ ⟨Δ, hΔ, hv⟩ ↦ ⟨Δ, hΔ.ne_bot, hv⟩
theorem finite_permissiveFVecSet (n : ℕ) : (permissiveFVecSet n).Finite := by
  have : Finite (LowerSet (Finset (Fin n))) :=
    Finite.of_injective (fun Δ : LowerSet (Finset (Fin n)) ↦ (Δ : Set (Finset (Fin n))))
      SetLike.coe_injective
  exact (Set.finite_range (fVec (n := n))).subset fun _ ⟨Δ, _, hΔ⟩ ↦ ⟨Δ, hΔ⟩
theorem finite_properFVecSet (n : ℕ) : (properFVecSet n).Finite :=
  (finite_permissiveFVecSet n).subset (properFVecSet_subset_permissiveFVecSet n)

private lemma single_edge_complex_fVec (a b c : Fin 3) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    let Δ : LowerSet (Finset (Fin 3)) := LowerSet.Iic {a, b} ⊔ LowerSet.Iic {c}
    IsSimplicialComplex Δ ∧ fVec Δ = WithLp.toLp 2 ![1, 3, 1, 0] := by
  intro Δ
  have hmem : ∀ x : Fin 3, x = a ∨ x = b ∨ x = c := fun x ↦ by
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases x <;> simp_all
  have hsc : IsSimplicialComplex Δ := ⟨Or.inl (Finset.empty_subset _), fun i ↦ by
    rcases hmem i with rfl | rfl | rfl <;> [exact Or.inl (by simp); exact Or.inl (by simp);
      exact Or.inr (by simp)]⟩
  have hf2 : Δ.facesOfCard 2 = {{a, b}} := by
    ext σ; rw [LowerSet.mem_facesOfCard, Finset.mem_singleton]
    refine ⟨fun ⟨hσ, hcard⟩ ↦ hσ.elim
      (fun h ↦ Finset.eq_of_subset_of_card_le h (by rw [hcard, Finset.card_pair hab]))
      (fun h ↦ by have := Finset.card_le_card h; simp at this; omega),
      fun h ↦ ⟨Or.inl (h ▸ Finset.Subset.rfl), by rw [h, Finset.card_pair hab]⟩⟩
  have hf3 : Δ.facesOfCard 3 = ∅ := by
    ext σ; simp only [LowerSet.mem_facesOfCard, Finset.notMem_empty, iff_false, not_and]
    rintro (hsub | hsub) hcard
    · have := (Finset.card_le_card hsub).trans Finset.card_le_two; omega
    · have := Finset.card_le_card hsub; simp at this; omega
  exact ⟨hsc, by ext j; fin_cases j <;> simp [hsc.faceCount_zero, hsc.faceCount_one,
    LowerSet.faceCount_def, hf2, hf3]⟩

/-- Non-injectivity witness (`L544-545`): at `n = 3`, three pairwise distinct proper simplicial
complexes on `Fin 3` realize `(1, 3, 1, 0)`. -/
theorem exists_three_simplicialComplex_fVec_fin_three :
    ∃ Δ₁ Δ₂ Δ₃ : LowerSet (Finset (Fin 3)),
      Δ₁ ≠ Δ₂ ∧ Δ₁ ≠ Δ₃ ∧ Δ₂ ≠ Δ₃ ∧
      IsSimplicialComplex Δ₁ ∧ IsSimplicialComplex Δ₂ ∧ IsSimplicialComplex Δ₃ ∧
      fVec Δ₁ = WithLp.toLp 2 ![1, 3, 1, 0] ∧ fVec Δ₂ = WithLp.toLp 2 ![1, 3, 1, 0] ∧
      fVec Δ₃ = WithLp.toLp 2 ![1, 3, 1, 0] := by
  let Δ₁ : LowerSet (Finset (Fin 3)) := LowerSet.Iic {0, 1} ⊔ LowerSet.Iic {2}
  let Δ₂ : LowerSet (Finset (Fin 3)) := LowerSet.Iic {0, 2} ⊔ LowerSet.Iic {1}
  let Δ₃ : LowerSet (Finset (Fin 3)) := LowerSet.Iic {1, 2} ⊔ LowerSet.Iic {0}
  have h12 : Δ₁ ≠ Δ₂ := fun h ↦ by
    have hm : ({0, 1} : Finset (Fin 3)) ∈ Δ₂ := h ▸ Or.inl Finset.Subset.rfl
    simp only [Δ₂, LowerSet.mem_sup_iff, LowerSet.mem_Iic_iff] at hm; revert hm; decide
  have h13 : Δ₁ ≠ Δ₃ := fun h ↦ by
    have hm : ({0, 1} : Finset (Fin 3)) ∈ Δ₃ := h ▸ Or.inl Finset.Subset.rfl
    simp only [Δ₃, LowerSet.mem_sup_iff, LowerSet.mem_Iic_iff] at hm; revert hm; decide
  have h23 : Δ₂ ≠ Δ₃ := fun h ↦ by
    have hm : ({0, 2} : Finset (Fin 3)) ∈ Δ₃ := h ▸ Or.inl Finset.Subset.rfl
    simp only [Δ₃, LowerSet.mem_sup_iff, LowerSet.mem_Iic_iff] at hm; revert hm; decide
  obtain ⟨hc1, hf1⟩ := single_edge_complex_fVec 0 1 2 (by decide) (by decide) (by decide)
  obtain ⟨hc2, hf2⟩ := single_edge_complex_fVec 0 2 1 (by decide) (by decide) (by decide)
  obtain ⟨hc3, hf3⟩ := single_edge_complex_fVec 1 2 0 (by decide) (by decide) (by decide)
  exact ⟨Δ₁, Δ₂, Δ₃, h12, h13, h23, hc1, hc2, hc3, hf1, hf2, hf3⟩

end SimplicialComplexes

/-! ### 2. Projections, Shifts, and Right-Angle Simplices -/

section ProjectionsAndShifts

/-- The projection `π : EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)` forgetting
the degree-`0` entry (`sec-notation`). -/
noncomputable def projDropZero {n : ℕ} :
    EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun x := WithLp.toLp 2 fun j : Fin n ↦ x j.succ
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

theorem projDropZero_def {n : ℕ} (x : EuclideanSpace ℝ (Fin (n + 1))) :
    projDropZero x = WithLp.toLp 2 fun j : Fin n ↦ x j.succ := rfl
@[simp] theorem projDropZero_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin (n + 1))) (j : Fin n) :
    projDropZero x j = x j.succ := rfl
@[simp] theorem projDropZero_single_zero (n : ℕ) (c : ℝ) :
    projDropZero (EuclideanSpace.single (0 : Fin (n + 1)) c) = 0 := by
  ext j; simp [Fin.succ_ne_zero]
@[simp] theorem projDropZero_single_succ {n : ℕ} (j : Fin n) (c : ℝ) :
    projDropZero (EuclideanSpace.single j.succ c) = EuclideanSpace.single j c := by
  ext k; simp [PiLp.single_apply, Fin.succ_inj]

/-- Two vectors in `EuclideanSpace ℝ (Fin (n + 1))` with equal degree-`0` coordinate and equal
`projDropZero` images coincide. -/
theorem eq_of_coord_zero_eq_of_projDropZero_eq {n : ℕ}
    {x y : EuclideanSpace ℝ (Fin (n + 1))} (h0 : x 0 = y 0)
    (hp : projDropZero x = projDropZero y) : x = y := by
  ext j; refine Fin.cases h0 (fun k ↦ ?_) j
  simpa using congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z k) hp

/-- The linear shift map $\mathrm{shift}^d : \mathbb{R}^m \to \mathbb{R}^N$ (`def-shift`),
prepending `d` zeros and padding on the right when `d + m ≤ N`. -/
noncomputable def shiftLinearMap {m N : ℕ} (d : ℕ) (_h : d + m ≤ N) :
    EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin N) where
  toFun x := WithLp.toLp 2 fun j : Fin N ↦
    if hj : d ≤ j.val ∧ j.val < d + m then x ⟨j.val - d, by omega⟩ else 0
  map_add' _ _ := by ext j; simp only [WithLp.ofLp_add, Pi.add_apply]; split_ifs <;> simp
  map_smul' _ _ := by
    ext j; simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp

theorem shiftLinearMap_apply {m N : ℕ} (d : ℕ) (h : d + m ≤ N)
    (x : EuclideanSpace ℝ (Fin m)) (j : Fin N) :
    shiftLinearMap d h x j =
      if hj : d ≤ j.val ∧ j.val < d + m then x ⟨j.val - d, by omega⟩ else 0 := rfl
@[simp] theorem shiftLinearMap_apply_add {m N : ℕ} (d : ℕ) (h : d + m ≤ N)
    (x : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    shiftLinearMap d h x ⟨d + i.val, by omega⟩ = x i := by
  rw [shiftLinearMap_apply, dite_eq_left ⟨Nat.le_add_right _ _, by dsimp only; omega⟩]
  exact congrArg x.ofLp (Fin.ext (by simp))
theorem shiftLinearMap_apply_lt {m N : ℕ} (d : ℕ) (h : d + m ≤ N)
    (x : EuclideanSpace ℝ (Fin m)) {j : Fin N} (hj : j.val < d) :
    shiftLinearMap d h x j = 0 := by rw [shiftLinearMap_apply, dite_eq_right fun hc ↦ by omega]
theorem shiftLinearMap_apply_ge {m N : ℕ} (d : ℕ) (h : d + m ≤ N)
    (x : EuclideanSpace ℝ (Fin m)) {j : Fin N} (hj : d + m ≤ j.val) :
    shiftLinearMap d h x j = 0 := by rw [shiftLinearMap_apply, dite_eq_right fun hc ↦ by omega]
@[simp] theorem shiftLinearMap_zero {m : ℕ} (h : 0 + m ≤ m) :
    shiftLinearMap 0 h = LinearMap.id := by ext x j; simp [shiftLinearMap_apply, j.isLt]

theorem shiftLinearMap_comp {m K N : ℕ} (d₁ : ℕ) (h₁ : d₁ + m ≤ K)
    (d₂ : ℕ) (h₂ : d₂ + K ≤ N) :
    (shiftLinearMap d₂ h₂).comp (shiftLinearMap d₁ h₁) = shiftLinearMap (d₂ + d₁) (by omega) := by
  ext x j; simp only [LinearMap.comp_apply, shiftLinearMap_apply]
  by_cases hA : d₂ ≤ j.val ∧ j.val < d₂ + K
  · rw [dite_eq_left hA]; by_cases hB : d₁ ≤ j.val - d₂ ∧ j.val - d₂ < d₁ + m
    · rw [dite_eq_left hB, dite_eq_left ⟨by omega, by omega⟩]
      exact congrArg x.ofLp (Fin.ext (by dsimp only; omega))
    · rw [dite_eq_right hB, dite_eq_right fun hc ↦ hB ⟨by omega, by omega⟩]
  · rw [dite_eq_right hA, dite_eq_right fun hc ↦ hA ⟨by omega, by omega⟩]

theorem injective_shiftLinearMap {m N : ℕ} (d : ℕ) (h : d + m ≤ N) :
    Function.Injective (shiftLinearMap d h) := fun x y hxy ↦ by
  ext i; simpa using congrArg (fun z : EuclideanSpace ℝ (Fin N) ↦ z ⟨d + i.val, by omega⟩) hxy

@[simp] theorem shiftLinearMap_single {m N : ℕ} (d : ℕ) (h : d + m ≤ N) (i : Fin m) (c : ℝ) :
    shiftLinearMap d h (EuclideanSpace.single i c) =
      EuclideanSpace.single ⟨d + i.val, by omega⟩ c := by
  ext j; rw [shiftLinearMap_apply]; simp only [PiLp.single_apply]
  by_cases hj : d ≤ j.val ∧ j.val < d + m
  · rw [dite_eq_left hj]; by_cases h1 : (⟨j.val - d, by omega⟩ : Fin m) = i
    · have h2 : j = ⟨d + i.val, by omega⟩ := by
        ext; have := congrArg Fin.val h1; dsimp only at this ⊢; omega
      rw [ite_eq_left h1, ite_eq_left h2]
    · have h2 : j ≠ ⟨d + i.val, by omega⟩ := fun h2 ↦ h1 (by
        ext; have := congrArg Fin.val h2; dsimp only at this ⊢; omega)
      simp [h1, h2]
  · rw [dite_eq_right hj]
    have h2 : j ≠ ⟨d + i.val, by omega⟩ := fun h2 ↦ hj (by
      have := congrArg Fin.val h2; dsimp only at this; exact ⟨by omega, by omega⟩)
    simp [h2]

/-- The $j$-th vertex `legVertex a j` of the right-angle simplex (`def-rasimp`). -/
noncomputable def legVertex {n : ℕ} (a : Fin n → ℝ) (j : Fin n) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun k : Fin n ↦ if k ≤ j then a k else 0
theorem legVertex_def {n : ℕ} (a : Fin n → ℝ) (j : Fin n) :
    legVertex a j = WithLp.toLp 2 fun k : Fin n ↦ if k ≤ j then a k else 0 := rfl
@[simp] theorem legVertex_apply {n : ℕ} (a : Fin n → ℝ) (j k : Fin n) :
    legVertex a j k = if k ≤ j then a k else 0 := rfl

/-- Whenever `a j ≠ 0` for all `j`, `legVertex a` is linearly independent. -/
theorem linearIndependent_legVertex {n : ℕ} {a : Fin n → ℝ} (ha : ∀ j : Fin n, a j ≠ 0) :
    LinearIndependent ℝ (legVertex a) :=
  linearIndependent_upperTri (fun k j hjk ↦ by simp [hjk.not_ge]) (fun k ↦ by simpa using ha k)

/-- The **right-angle simplex** $\mathrm{rasimp}(\vec a)$ (`def-rasimp`). -/
noncomputable def rightAngleSimplex {n : ℕ} (a : Fin n → ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  convexHull ℝ (Set.range (legVertex a))
theorem rightAngleSimplex_def {n : ℕ} (a : Fin n → ℝ) :
    rightAngleSimplex a = convexHull ℝ (Set.range (legVertex a)) := rfl
theorem isPolytope_rightAngleSimplex {n : ℕ} (a : Fin n → ℝ) :
    Convex.IsPolytope (rightAngleSimplex a) :=
  ⟨Finset.univ.image (legVertex a), by simp [rightAngleSimplex_def]⟩
theorem rightAngleSimplex_nonempty {n : ℕ} (hn : 1 ≤ n) (a : Fin n → ℝ) :
    (rightAngleSimplex a).Nonempty := ⟨legVertex a ⟨0, hn⟩, subset_convexHull ℝ _ ⟨⟨0, hn⟩, rfl⟩⟩

/-- Whenever `a j ≠ 0` for all `j ≥ 1`, `legVertex a` is affinely independent. -/
theorem affineIndependent_legVertex {n : ℕ} {a : Fin n → ℝ}
    (ha : ∀ j : Fin n, 0 < j.val → a j ≠ 0) : AffineIndependent ℝ (legVertex a) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn; · exact affineIndependent_of_subsingleton ℝ _
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [affineIndependent_iff_linearIndependent_vsub ℝ (legVertex a) 0]
  let e : Fin m ≃ {x : Fin (m + 1) // x ≠ 0} :=
    ⟨fun i ↦ ⟨i.succ, Fin.succ_ne_zero i⟩, fun j ↦ j.1.pred j.2,
      fun i ↦ by simp, fun j ↦ Subtype.ext (Fin.succ_pred j.1 j.2)⟩
  have hv_lin : LinearIndependent ℝ
      (fun i : Fin m ↦ projDropZero (legVertex a (e i).1 -ᵥ legVertex a 0)) :=
    linearIndependent_upperTri (fun k j hjk ↦ by
      change legVertex a j.succ k.succ - legVertex a 0 k.succ = 0
      simp [legVertex_apply, Fin.succ_le_succ_iff, (Fin.succ_pos k).not_ge, hjk.not_ge])
      (fun k ↦ by
        change legVertex a k.succ k.succ - legVertex a 0 k.succ ≠ 0
        simp only [legVertex_apply, le_rfl, ite_true, (Fin.succ_pos k).not_ge, ite_false, sub_zero]
        exact ha k.succ (by simp))
  have hcomp : (fun i : {x : Fin (m + 1) // x ≠ 0} ↦ legVertex a i.1 -ᵥ legVertex a 0) =
      (fun j ↦ legVertex a (e j).1 -ᵥ legVertex a 0) ∘ e.symm := by
    ext i k; simp [e.apply_symm_apply]
  rw [hcomp]; exact (hv_lin.of_comp projDropZero).comp e.symm e.symm.injective

/-- For `1 ≤ n` and `∀ j > 0, a j ≠ 0`, `rightAngleSimplex a` has affine dimension `n - 1`. -/
theorem affineDim_rightAngleSimplex {n : ℕ} (hn : 1 ≤ n) {a : Fin n → ℝ}
    (ha : ∀ j : Fin n, 0 < j.val → a j ≠ 0) : Convex.affineDim (rightAngleSimplex a) = n - 1 := by
  rw [Convex.affineDim_def, rightAngleSimplex_def, ← direction_affineSpan, affineSpan_convexHull,
    direction_affineSpan]
  exact (affineIndependent_legVertex ha).finrank_vectorSpan
    (by rw [Fintype.card_fin, Nat.sub_add_cancel hn])

/-- The **right-angle polytope** $\mathrm{RA}(\vec a; d_1, \dots, d_r)$ (`def-rasimp`). -/
noncomputable def rightAnglePolytope {n r : ℕ} (a : Fin n → ℝ) (d : Fin r → ℕ) (N : ℕ)
    (hN : ∀ i, d i + n ≤ N) : Set (EuclideanSpace ℝ (Fin N)) :=
  ∑ i : Fin r, shiftLinearMap (d i) (hN i) '' rightAngleSimplex a
theorem rightAnglePolytope_def {n r : ℕ} (a : Fin n → ℝ) (d : Fin r → ℕ) (N : ℕ)
    (hN : ∀ i, d i + n ≤ N) :
    rightAnglePolytope a d N hN =
      ∑ i : Fin r, shiftLinearMap (d i) (hN i) '' rightAngleSimplex a := rfl
theorem isPolytope_rightAnglePolytope {n r : ℕ} (a : Fin n → ℝ) (d : Fin r → ℕ) (N : ℕ)
    (hN : ∀ i, d i + n ≤ N) : Convex.IsPolytope (rightAnglePolytope a d N hN) := by
  rw [rightAnglePolytope_def]
  have hsum : ∀ s : Finset (Fin r),
      Convex.IsPolytope (∑ i ∈ s, shiftLinearMap (d i) (hN i) '' rightAngleSimplex a) := by
    intro s; induction s using Finset.induction with
    | empty =>
      rw [Finset.sum_empty]; exact Convex.isPolytope_singleton (0 : EuclideanSpace ℝ (Fin N))
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi]; exact ((isPolytope_rightAngleSimplex a).image_linearMap _).add ih
  exact hsum Finset.univ

/-- The **Kozlov vector** $\vec\kappa(n) = (\binom{n}{1}, \dots, \binom{n}{n})$ (`def-kozvec`). -/
noncomputable def kozlovVec (n : ℕ) : Fin n → ℝ := fun j ↦ (n.choose (j.val + 1) : ℝ)
theorem kozlovVec_def (n : ℕ) :
    kozlovVec n = fun j : Fin n ↦ (n.choose (j.val + 1) : ℝ) := rfl
@[simp] theorem kozlovVec_apply (n : ℕ) (j : Fin n) :
    kozlovVec n j = (n.choose (j.val + 1) : ℝ) := rfl
theorem kozlovVec_pos (n : ℕ) (j : Fin n) : 0 < kozlovVec n j :=
  Nat.cast_pos.mpr (Nat.choose_pos j.isLt)
/-- The all-ones leg vector $\vec{\mathbf{1}}(n) = (1, \dots, 1)$ of length `n`. -/
def onesVec (n : ℕ) : Fin n → ℝ := fun _ ↦ 1
theorem onesVec_def (n : ℕ) : onesVec n = fun _ : Fin n ↦ (1 : ℝ) := rfl
@[simp] theorem onesVec_apply (n : ℕ) (j : Fin n) : onesVec n j = 1 := rfl

end ProjectionsAndShifts

end Papers.arxiv_2609_23605
