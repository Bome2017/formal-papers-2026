module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Puthawala, "Maximal Equidistant
   Spacings", arXiv:2602.18440v1, https://arxiv.org/abs/2602.18440v1. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2602_18440.Basic
import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# Linear-Time Algorithm for Testing Equidistant Spacings

This module formalizes the Gram–Schmidt verification algorithm (`arXiv:2602.18440v1`) for
testing whether a finite indexed family of point sets in `EuclideanSpace ℝ (Fin n)` forms an
equidistant spacing, with soundness, completeness, and linear operation-count bounds under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2602_18440.gramSchmidtOrthonormal`: Explicit recursive Gram–Schmidt orthonormal
  basis extraction on a finite list of vectors in `EuclideanSpace ℝ (Fin n)`, together with unit
  norm, pairwise orthogonality, `Orthonormal ℝ`, span preservation, and `finrank` length theorems.
* `Papers.arxiv_2602_18440.verifySpacingLists` and
  `Papers.arxiv_2602_18440.verifySpacingFinsets`: Verification algorithm deciding whether a
  finite list family or `Finset` family of points in `ℝ^n` forms an equidistant spacing.
* `Papers.arxiv_2602_18440.step2_unfiltered_self_pair_false`: Discrepancy witness showing that
  omitting the distinct-class guard `i ≠ j` in the pairwise subspace orthogonality loop causes any
  input with a positive-dimensional class (such as the unit-side rhombus spacing) to be rejected.
* `Papers.arxiv_2602_18440.verifySpacingLists_eq_true_iff` and
  `Papers.arxiv_2602_18440.verifySpacingFinsets_eq_true_iff`: Exact soundness and completeness
  characterizations equating `true` output with `IsEquidistantSpacing`, plus invariance under list
  reordering and deduplication.
* `Papers.arxiv_2602_18440.verifySpacingOpCount`,
  `Papers.arxiv_2602_18440.verifySpacingOpCount_le`,
  `Papers.arxiv_2602_18440.verifySpacingOpCount_finsets_le_of_pos`, and
  `Papers.arxiv_2602_18440.verifySpacingOpCount_isBigO`: Explicit scalar arithmetic operation
  count across all five stages of the verification algorithm and linear-in-points upper bounds
  $O(n^2 \#(\mathcal{Y}) + n^2 I^2)$.

## Source correspondence

* `main.tex`, Subsection 2.8 (lines 2558–2648), covering the
  verification algorithm and its correctness
  and operation-count theorem.

## Formalization Notes

* In `\label{alg:verification-of-equidistant-spacing}`, the pseudocode loop for pairwise subspace
  orthogonality is written over all `(i, j)` rather than distinct pairs `i ≠ j` (unlike the center
  compatibility loop, which specifies `i ≠ j`). Testing `i = j` on any class with
  positive-dimensional span checks `⟪e₁, e₁⟫ = 0` on a unit vector `e₁`, returning `false`
  (`step2_unfiltered_self_pair_false`, `step2UnfilteredCheck_benchmarkRhombus_eq_false`).
  Accordingly, `verifySpacingLists` restricts the pairwise subspace-orthogonality check to `i ≠ j`;
  for `I = 1`, candidate center recovery uses triangular forward substitution on the recorded
  Gram–Schmidt pivots together with the radius bound `r₀ ≤ 1`.
-/

public section

noncomputable section

open scoped RealInnerProductSpace Finset

namespace Papers.arxiv_2602_18440

/-! ### Explicit Gram–Schmidt Orthonormal Basis Extraction -/

/-- Projection of `u` onto the span of a list `basis` of orthonormal vectors in `ℝ^n`, computed
explicitly as `∑ e ∈ basis, ⟪u, e⟫ • e`. -/
@[expose]
def gsProject {n : ℕ} (basis : List (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (basis.map fun e ↦ ⟪u, e⟫ • e).sum

/-- Explicit unfolding of `gsProject`. -/
theorem gsProject_def {n : ℕ} (basis : List (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n)) :
    gsProject basis u = (basis.map fun e ↦ ⟪u, e⟫ • e).sum := rfl

/-- `gsProject` on the empty list is zero. -/
@[simp, grind =]
theorem gsProject_nil {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) : gsProject [] u = 0 := rfl

/-- `gsProject` on `e :: es` splits off `⟪u, e⟫ • e`. -/
@[simp, grind =]
theorem gsProject_cons {n : ℕ} (e : EuclideanSpace ℝ (Fin n))
    (es : List (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n)) :
    gsProject (e :: es) u = ⟪u, e⟫ • e + gsProject es u := rfl

/-- `gsProject` distributes over list concatenation. -/
@[simp]
theorem gsProject_append {n : ℕ} (b₁ b₂ : List (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n)) :
    gsProject (b₁ ++ b₂) u = gsProject b₁ u + gsProject b₂ u := by
  simp [gsProject, List.map_append, List.sum_append]

/-- Single step of the Gram–Schmidt procedure: projects `u` off `basis`, discards the residual `w`
when `‖w‖ = 0`, and appends `‖w‖⁻¹ • w` to `basis` when `‖w‖ ≠ 0`. -/
@[expose]
def gramSchmidtStep {n : ℕ} (basis : List (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n)) : List (EuclideanSpace ℝ (Fin n)) :=
  let w := u - gsProject basis u
  if ‖w‖ = 0 then basis else basis ++ [‖w‖⁻¹ • w]

/-- Explicit recursive Gram–Schmidt orthonormal basis extraction on a finite list of vectors in
`EuclideanSpace ℝ (Fin n)`. Processes `vs` sequentially, projecting each vector off the
already-accepted orthonormal basis vectors and appending the normalized residual when nonzero. -/
@[expose]
def gramSchmidtOrthonormal {n : ℕ} (vs : List (EuclideanSpace ℝ (Fin n))) :
    List (EuclideanSpace ℝ (Fin n)) :=
  vs.foldl gramSchmidtStep []

/-- Explicit unfolding of `gramSchmidtOrthonormal`. -/
theorem gramSchmidtOrthonormal_def {n : ℕ} (vs : List (EuclideanSpace ℝ (Fin n))) :
    gramSchmidtOrthonormal vs = vs.foldl gramSchmidtStep [] := rfl

/-- `gramSchmidtOrthonormal` on the empty list is empty. -/
@[simp, grind =]
theorem gramSchmidtOrthonormal_nil {n : ℕ} :
    gramSchmidtOrthonormal ([] : List (EuclideanSpace ℝ (Fin n))) = [] := rfl

/-- Leading zero vectors are discarded by `gramSchmidtOrthonormal`. -/
@[simp]
theorem gramSchmidtOrthonormal_zero_cons {n : ℕ} (vs : List (EuclideanSpace ℝ (Fin n))) :
    gramSchmidtOrthonormal ((0 : EuclideanSpace ℝ (Fin n)) :: vs) = gramSchmidtOrthonormal vs := by
  simp [gramSchmidtOrthonormal, gramSchmidtStep]

private def IsOrthonormalList {n : ℕ} (basis : List (EuclideanSpace ℝ (Fin n))) : Prop :=
  (∀ e ∈ basis, ‖e‖ = 1) ∧ basis.Pairwise (fun a b ↦ ⟪a, b⟫ = 0)

private theorem gsProject_mem_span {n : ℕ} (basis : List (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n)) :
    gsProject basis u ∈ Submodule.span ℝ {v | v ∈ basis} := by
  induction basis with
  | nil => simp
  | cons e es ih =>
    rw [gsProject_cons]
    refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))) ?_
    exact Submodule.span_mono (fun _ hx ↦ List.mem_cons_of_mem e hx) ih

private theorem inner_gsProject_of_ortho {n : ℕ} {basis : List (EuclideanSpace ℝ (Fin n))}
    {u z : EuclideanSpace ℝ (Fin n)} (hz : ∀ e ∈ basis, ⟪e, z⟫ = 0) :
    ⟪gsProject basis u, z⟫ = 0 := by
  induction basis with
  | nil => simp
  | cons e es ih =>
    rw [gsProject_cons, inner_add_left, inner_smul_left]
    simp [hz e (by simp), ih (fun x hx ↦ hz x (List.mem_cons_of_mem e hx))]

private theorem inner_gsProject_mem {n : ℕ} {basis : List (EuclideanSpace ℝ (Fin n))}
    (hon : IsOrthonormalList basis) (u : EuclideanSpace ℝ (Fin n))
    {e : EuclideanSpace ℝ (Fin n)} (he : e ∈ basis) :
    ⟪gsProject basis u, e⟫ = ⟪u, e⟫ := by
  induction basis with
  | nil => cases he
  | cons b bs ih =>
    obtain ⟨hnorm, hpw⟩ := hon
    rw [List.pairwise_cons] at hpw
    have hon_bs : IsOrthonormalList bs :=
      ⟨fun x hx ↦ hnorm x (List.mem_cons_of_mem b hx), hpw.2⟩
    rw [gsProject_cons, inner_add_left, inner_smul_left]
    simp only [List.mem_cons] at he
    rcases he with hbe_eq | he_bs
    · subst hbe_eq
      have hbs : ⟪gsProject bs u, e⟫ = 0 :=
        inner_gsProject_of_ortho fun x hx ↦ by rw [real_inner_comm, hpw.1 x hx]
      simp [hnorm e (by simp), hbs]
    · simp [hpw.1 e he_bs, ih hon_bs he_bs]

private theorem inner_sub_gsProject_eq_zero {n : ℕ} {basis : List (EuclideanSpace ℝ (Fin n))}
    (hon : IsOrthonormalList basis) (u : EuclideanSpace ℝ (Fin n))
    {e : EuclideanSpace ℝ (Fin n)} (he : e ∈ basis) :
    ⟪u - gsProject basis u, e⟫ = 0 := by
  rw [inner_sub_left, inner_gsProject_mem hon u he, sub_self]

private theorem eq_gsProject_of_mem_span {n : ℕ} {basis : List (EuclideanSpace ℝ (Fin n))}
    (hon : IsOrthonormalList basis) {u : EuclideanSpace ℝ (Fin n)}
    (hu : u ∈ Submodule.span ℝ {v | v ∈ basis}) :
    u = gsProject basis u := by
  have hmem : u - gsProject basis u ∈ Submodule.span ℝ {v | v ∈ basis} :=
    Submodule.sub_mem _ hu (gsProject_mem_span basis u)
  have hortho : ∀ z ∈ Submodule.span ℝ {v | v ∈ basis}, ⟪u - gsProject basis u, z⟫ = 0 := by
    intro z hz
    refine Submodule.span_induction ?_ (by simp)
      (fun x y _ _ hx hy ↦ by rw [inner_add_right, hx, hy, add_zero])
      (fun a x _ hx ↦ by rw [inner_smul_right, hx, mul_zero]) hz
    exact fun e he ↦ inner_sub_gsProject_eq_zero hon u he
  exact sub_eq_zero.mp (inner_self_eq_zero.mp (hortho _ hmem))

private theorem gramSchmidtStep_invariant {n : ℕ} {basis : List (EuclideanSpace ℝ (Fin n))}
    (hon : IsOrthonormalList basis) (u : EuclideanSpace ℝ (Fin n)) :
    IsOrthonormalList (gramSchmidtStep basis u) ∧
      Submodule.span ℝ {v | v ∈ gramSchmidtStep basis u} =
        Submodule.span ℝ ({v | v ∈ basis} ∪ {u}) ∧
      basis.length ≤ (gramSchmidtStep basis u).length ∧
      (gramSchmidtStep basis u).length ≤ basis.length + 1 := by
  dsimp only [gramSchmidtStep]
  set w := u - gsProject basis u
  split_ifs with hw
  · have hu_eq : u = gsProject basis u := sub_eq_zero.mp (norm_eq_zero.mp hw)
    refine ⟨hon, le_antisymm (Submodule.span_mono Set.subset_union_left)
      (Submodule.span_le.mpr ?_), le_rfl, Nat.le_succ _⟩
    rintro x (hx | hx_eq)
    · exact Submodule.subset_span hx
    · rw [Set.mem_singleton_iff.mp hx_eq, hu_eq]
      exact gsProject_mem_span basis u
  · have hw_pos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw)
    let enew := ‖w‖⁻¹ • w
    have henew_norm : ‖enew‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hw_pos), inv_mul_cancel₀ hw]
    have hon_new : IsOrthonormalList (basis ++ [enew]) := by
      refine ⟨fun x hx ↦ ?_, ?_⟩
      · simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hxb | rfl
        · exact hon.1 x hxb
        · exact henew_norm
      · rw [List.pairwise_append]
        refine ⟨hon.2, List.pairwise_singleton _ _, fun a ha b hb ↦ ?_⟩
        simp only [List.mem_singleton] at hb
        subst hb
        rw [inner_smul_right, real_inner_comm w a, inner_sub_gsProject_eq_zero hon u ha, mul_zero]
    have hspan :
        Submodule.span ℝ {v | v ∈ basis ++ [enew]} =
          Submodule.span ℝ ({v | v ∈ basis} ∪ {u}) := by
      refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
      · intro x hx
        change x ∈ basis ++ [enew] at hx
        simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hxb | rfl
        · exact Submodule.subset_span (Or.inl hxb)
        · refine Submodule.smul_mem _ ‖w‖⁻¹ (Submodule.sub_mem _ ?_ ?_)
          · exact Submodule.subset_span (Or.inr rfl)
          · exact Submodule.span_mono Set.subset_union_left (gsProject_mem_span basis u)
      · rintro x (hxb | hx_eq)
        · exact Submodule.subset_span (List.mem_append_left _ hxb)
        · rw [Set.mem_singleton_iff.mp hx_eq]
          have hu_decomp : u = gsProject basis u + ‖w‖ • enew := by
            simp [enew, w, smul_smul, mul_inv_cancel₀ hw]
          rw [hu_decomp]
          refine Submodule.add_mem _
            (Submodule.span_mono (fun z hz ↦ List.mem_append_left _ hz)
              (gsProject_mem_span basis u))
            (Submodule.smul_mem _ ‖w‖ (Submodule.subset_span (by simp)))
    refine ⟨hon_new, hspan, ?_, ?_⟩ <;> simp

private theorem foldl_gramSchmidtStep_invariant {n : ℕ}
    (vs : List (EuclideanSpace ℝ (Fin n))) {basis : List (EuclideanSpace ℝ (Fin n))}
    (hon : IsOrthonormalList basis) :
    IsOrthonormalList (vs.foldl gramSchmidtStep basis) ∧
      Submodule.span ℝ {v | v ∈ vs.foldl gramSchmidtStep basis} =
        Submodule.span ℝ ({v | v ∈ basis} ∪ {v | v ∈ vs}) ∧
      basis.length ≤ (vs.foldl gramSchmidtStep basis).length ∧
      (vs.foldl gramSchmidtStep basis).length ≤ basis.length + vs.length := by
  induction vs generalizing basis with
  | nil => simp [hon]
  | cons u rest ih =>
    simp only [List.foldl_cons]
    obtain ⟨hon1, hspan1, hle1, hle2⟩ := gramSchmidtStep_invariant hon u
    obtain ⟨hon2, hspan2, hle3, hle4⟩ := ih hon1
    refine ⟨hon2, ?_, hle1.trans hle3, ?_⟩
    · rw [hspan2, Submodule.span_union, hspan1, ← Submodule.span_union]
      congr 1; ext x; constructor
      · rintro ((hb | hx_eq) | hr)
        · exact Or.inl hb
        · exact Or.inr (Set.mem_singleton_iff.mp hx_eq ▸ List.mem_cons_self)
        · exact Or.inr (List.mem_cons_of_mem u hr)
      · rintro (hb | hr)
        · exact Or.inl (Or.inl hb)
        · rcases List.mem_cons.mp hr with rfl | hr'
          · exact Or.inl (Or.inr rfl)
          · exact Or.inr hr'
    · simp only [List.length_cons]; omega

private theorem orthonormal_of_isOrthonormalList {n : ℕ} {l : List (EuclideanSpace ℝ (Fin n))}
    (hon : IsOrthonormalList l) :
    Orthonormal ℝ (fun i : Fin l.length ↦ l[i]) := by
  refine ⟨fun i ↦ hon.1 l[i] (List.getElem_mem _), fun i j hij ↦ ?_⟩
  dsimp only
  have hpw := List.pairwise_iff_getElem.mp hon.2
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
  · exact hpw i.1 j.1 i.2 j.2 hlt
  · rw [real_inner_comm]
    exact hpw j.1 i.1 j.2 i.2 hgt

private theorem length_le_of_isOrthonormalList {n : ℕ} {l : List (EuclideanSpace ℝ (Fin n))}
    (hon : IsOrthonormalList l) : l.length ≤ n := by
  have horth := orthonormal_of_isOrthonormalList hon
  simpa [finrank_euclideanSpace_fin] using horth.linearIndependent.fintype_card_le_finrank

private theorem isOrthonormalList_gramSchmidtOrthonormal {n : ℕ}
    (vs : List (EuclideanSpace ℝ (Fin n))) :
    IsOrthonormalList (gramSchmidtOrthonormal vs) :=
  (foldl_gramSchmidtStep_invariant vs ⟨by simp, List.Pairwise.nil⟩).1

/-- Every vector produced by `gramSchmidtOrthonormal` has unit Euclidean norm. -/
theorem norm_eq_one_of_mem_gramSchmidtOrthonormal {n : ℕ}
    {vs : List (EuclideanSpace ℝ (Fin n))} {e : EuclideanSpace ℝ (Fin n)}
    (he : e ∈ gramSchmidtOrthonormal vs) : ‖e‖ = 1 :=
  (isOrthonormalList_gramSchmidtOrthonormal vs).1 e he

/-- Distinct entries of `gramSchmidtOrthonormal vs` have inner product zero. -/
theorem pairwise_inner_eq_zero_gramSchmidtOrthonormal {n : ℕ}
    (vs : List (EuclideanSpace ℝ (Fin n))) :
    (gramSchmidtOrthonormal vs).Pairwise (fun a b ↦ ⟪a, b⟫ = 0) :=
  (isOrthonormalList_gramSchmidtOrthonormal vs).2

/-- Indexed family view of `gramSchmidtOrthonormal vs` is `Orthonormal ℝ`. -/
theorem orthonormal_gramSchmidtOrthonormal {n : ℕ} (vs : List (EuclideanSpace ℝ (Fin n))) :
    Orthonormal ℝ (fun i : Fin (gramSchmidtOrthonormal vs).length ↦
      (gramSchmidtOrthonormal vs)[i]) :=
  orthonormal_of_isOrthonormalList (isOrthonormalList_gramSchmidtOrthonormal vs)

/-- `gramSchmidtOrthonormal vs` spans the exact same submodule as `vs`. -/
@[simp]
theorem span_gramSchmidtOrthonormal {n : ℕ} (vs : List (EuclideanSpace ℝ (Fin n))) :
    Submodule.span ℝ {v | v ∈ gramSchmidtOrthonormal vs} = Submodule.span ℝ {v | v ∈ vs} := by
  have h := (foldl_gramSchmidtStep_invariant vs (basis := []) ⟨by simp, List.Pairwise.nil⟩).2.1
  simpa [gramSchmidtOrthonormal] using h

/-- `gramSchmidtOrthonormal vs` outputs at most `vs.length` vectors. -/
theorem length_gramSchmidtOrthonormal_le_length {n : ℕ}
    (vs : List (EuclideanSpace ℝ (Fin n))) :
    (gramSchmidtOrthonormal vs).length ≤ vs.length := by
  have h := (foldl_gramSchmidtStep_invariant vs (basis := []) ⟨by simp, List.Pairwise.nil⟩).2.2.2
  simpa [gramSchmidtOrthonormal] using h

/-- The length of `gramSchmidtOrthonormal vs` equals the `ℝ`-dimension (`Module.finrank`) of the
linear span of `vs`. -/
theorem length_gramSchmidtOrthonormal_eq_finrank {n : ℕ}
    (vs : List (EuclideanSpace ℝ (Fin n))) :
    (gramSchmidtOrthonormal vs).length =
      Module.finrank ℝ (Submodule.span ℝ {v | v ∈ vs}) := by
  let B := gramSchmidtOrthonormal vs
  have hrange : Set.range (fun i : Fin B.length ↦ B[i]) = {v | v ∈ B} := by
    ext v
    simp only [Set.mem_range, List.mem_iff_getElem]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨i.1, i.2, hi⟩, fun ⟨k, hk, hv⟩ ↦ ⟨⟨k, hk⟩, hv⟩⟩
  rw [← span_gramSchmidtOrthonormal vs, ← hrange,
    finrank_span_eq_card (orthonormal_gramSchmidtOrthonormal vs).linearIndependent,
    Fintype.card_fin]

/-- The length of `gramSchmidtOrthonormal vs` in `EuclideanSpace ℝ (Fin n)` never exceeds `n`. -/
theorem length_gramSchmidtOrthonormal_le {n : ℕ} (vs : List (EuclideanSpace ℝ (Fin n))) :
    (gramSchmidtOrthonormal vs).length ≤ n :=
  length_le_of_isOrthonormalList (isOrthonormalList_gramSchmidtOrthonormal vs)

/-- Running `gramSchmidtOrthonormal` on all differences `y - y₀` (including the leading zero
vector `y₀ - y₀`) agrees with running it on the tail differences. -/
theorem gramSchmidtOrthonormal_map_sub_head {n : ℕ} (y₀ : EuclideanSpace ℝ (Fin n))
    (ys : List (EuclideanSpace ℝ (Fin n))) :
    gramSchmidtOrthonormal ((y₀ :: ys).map fun y ↦ y - y₀) =
      gramSchmidtOrthonormal (ys.map fun y ↦ y - y₀) := by
  simp

/-! ### Pivot Recording & Triangular Forward Substitution for Single-Class Center Recovery -/

/-- Accepted pivot record from Gram–Schmidt orthonormalization, caching the normalized basis
vector, the original input difference vector, its inner-product row against earlier basis vectors,
and the positive residual norm `‖w‖ = ⟪pivotVec, basisVec⟫`. -/
private structure GramSchmidtPivot (n : ℕ) where
  basisVec : EuclideanSpace ℝ (Fin n)
  pivotVec : EuclideanSpace ℝ (Fin n)
  projCoeffs : List ℝ
  residualNorm : ℝ

private theorem zipWith_smul_map_inner_eq_gsProject {n : ℕ}
    (basis : List (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n)) :
    (basis.zipWith (fun e c ↦ c • e) (basis.map fun e ↦ ⟪u, e⟫)).sum = gsProject basis u := by
  induction basis with
  | nil => rfl
  | cons _ _ ih => simp [gsProject_cons, ih]

private def gramSchmidtPivotStep {n : ℕ} (pivots : List (GramSchmidtPivot n))
    (u : EuclideanSpace ℝ (Fin n)) : List (GramSchmidtPivot n) :=
  let basis := pivots.map GramSchmidtPivot.basisVec
  let coeffs := basis.map fun e ↦ ⟪u, e⟫
  let w := u - (basis.zipWith (fun e c ↦ c • e) coeffs).sum
  let nw := ‖w‖
  if nw = 0 then pivots else pivots ++ [⟨nw⁻¹ • w, u, coeffs, nw⟩]

private def gramSchmidtPivots {n : ℕ} (vs : List (EuclideanSpace ℝ (Fin n))) :
    List (GramSchmidtPivot n) :=
  vs.foldl gramSchmidtPivotStep []

private theorem map_basisVec_gramSchmidtPivotStep {n : ℕ} (pivots : List (GramSchmidtPivot n))
    (u : EuclideanSpace ℝ (Fin n)) :
    (gramSchmidtPivotStep pivots u).map GramSchmidtPivot.basisVec =
      gramSchmidtStep (pivots.map GramSchmidtPivot.basisVec) u := by
  dsimp only [gramSchmidtPivotStep, gramSchmidtStep]
  rw [zipWith_smul_map_inner_eq_gsProject]
  split_ifs <;> simp

private theorem map_basisVec_gramSchmidtPivots {n : ℕ} (vs : List (EuclideanSpace ℝ (Fin n))) :
    (gramSchmidtPivots vs).map GramSchmidtPivot.basisVec = gramSchmidtOrthonormal vs := by
  have h : ∀ pivots : List (GramSchmidtPivot n),
      (vs.foldl gramSchmidtPivotStep pivots).map GramSchmidtPivot.basisVec =
        vs.foldl gramSchmidtStep (pivots.map GramSchmidtPivot.basisVec) := by
    induction vs with
    | nil => intro _; rfl
    | cons _ _ ih => intro pivots; simp [List.foldl_cons, ih, map_basisVec_gramSchmidtPivotStep]
  exact h []

/-- Forward-substitution step solving the `s`-th row
`∑_{t < s} ⟪u_s, e_t⟫ * ξ_t + ‖w_s‖ * ξ_s = (1 / 2) * ‖u_s‖ ^ 2` of the lower-triangular center
system for a single class (`I = 1`). -/
private def forwardSubstStep {n : ℕ} (xis : List ℝ) (p : GramSchmidtPivot n) : List ℝ :=
  let prevSum := (p.projCoeffs.zipWith (· * ·) xis).sum
  let xi := ((1 / 2 : ℝ) * ‖p.pivotVec‖ ^ 2 - prevSum) / p.residualNorm
  xis ++ [xi]

/-- Recovers the candidate displacement `c₀ - y₀ = ∑_t ξ_t • e_t` in `span(B₀)` by forward
substitution on the recorded Gram–Schmidt pivots. -/
private def forwardSubstitute {n : ℕ} (pivots : List (GramSchmidtPivot n)) :
    EuclideanSpace ℝ (Fin n) :=
  let xis := pivots.foldl forwardSubstStep []
  ((pivots.map GramSchmidtPivot.basisVec).zipWith (fun e xi ↦ xi • e) xis).sum

private theorem zipWith_mul_map_inner_eq_inner_gsProject {n : ℕ}
    (basis : List (EuclideanSpace ℝ (Fin n))) (u v : EuclideanSpace ℝ (Fin n)) :
    ((basis.map fun e ↦ ⟪u, e⟫).zipWith (· * ·) (basis.map fun e ↦ ⟪v, e⟫)).sum =
      ⟪gsProject basis u, v⟫ := by
  induction basis with
  | nil => simp
  | cons e es ih =>
    simp only [List.map_cons, List.zipWith_cons_cons, List.sum_cons, gsProject_cons,
      inner_add_left, inner_smul_left, real_inner_comm e v, RCLike.conj_to_real]
    rw [ih]

private theorem foldl_forwardSubstStep_eq_map_inner {n : ℕ}
    (vs : List (EuclideanSpace ℝ (Fin n))) (v : EuclideanSpace ℝ (Fin n))
    (hv : ∀ u ∈ vs, ⟪u, v⟫ = (1 / 2 : ℝ) * ‖u‖ ^ 2) :
    (gramSchmidtPivots vs).foldl forwardSubstStep [] =
      (gramSchmidtOrthonormal vs).map fun e ↦ ⟪v, e⟫ := by
  rw [← map_basisVec_gramSchmidtPivots vs]
  have hgen : ∀ (rem : List (EuclideanSpace ℝ (Fin n))) (pivots : List (GramSchmidtPivot n)),
      (∀ u ∈ rem, ⟪u, v⟫ = (1 / 2 : ℝ) * ‖u‖ ^ 2) →
      (pivots.foldl forwardSubstStep [] =
        (pivots.map GramSchmidtPivot.basisVec).map fun e ↦ ⟪v, e⟫) →
      (rem.foldl gramSchmidtPivotStep pivots).foldl forwardSubstStep [] =
        ((rem.foldl gramSchmidtPivotStep pivots).map GramSchmidtPivot.basisVec).map
          fun e ↦ ⟪v, e⟫ := by
    intro rem
    induction rem with
    | nil => intro _ _ hpiv; exact hpiv
    | cons u rest ih =>
      intro pivots hrem hpiv
      simp only [List.foldl_cons]
      refine ih (gramSchmidtPivotStep pivots u) (fun x hx ↦ hrem x (List.mem_cons_of_mem u hx)) ?_
      dsimp only [gramSchmidtPivotStep]
      set basis := pivots.map GramSchmidtPivot.basisVec
      set coeffs := basis.map fun e ↦ ⟪u, e⟫
      set w := u - (basis.zipWith (fun e c ↦ c • e) coeffs).sum
      set nw := ‖w‖
      split_ifs with hnw
      · exact hpiv
      · rw [List.foldl_append, List.foldl_cons, List.foldl_nil, hpiv]
        simp only [List.map_append, List.map_singleton]
        dsimp only [forwardSubstStep]
        congr 1
        congr 1
        have hw_eq : w = u - gsProject basis u := by
          simp [w, coeffs, zipWith_smul_map_inner_eq_gsProject]
        have hprev :
            (coeffs.zipWith (· * ·) (basis.map fun e ↦ ⟪v, e⟫)).sum = ⟪gsProject basis u, v⟫ :=
          zipWith_mul_map_inner_eq_inner_gsProject basis u v
        have hu_decomp : u = gsProject basis u + nw • (nw⁻¹ • w) := by
          rw [hw_eq, smul_smul, mul_inv_cancel₀ hnw, one_smul, add_sub_cancel]
        have huv : ⟪u, v⟫ = ⟪gsProject basis u, v⟫ + nw * ⟪v, nw⁻¹ • w⟫ := by
          conv_lhs => rw [hu_decomp]
          rw [inner_add_left, inner_smul_left, real_inner_comm (nw⁻¹ • w) v]
          simp
        have hu_half : ⟪u, v⟫ = (1 / 2 : ℝ) * ‖u‖ ^ 2 := hrem u (by simp)
        rw [hprev]
        have hnum : (1 / 2 : ℝ) * ‖u‖ ^ 2 - ⟪gsProject basis u, v⟫ = nw * ⟪v, nw⁻¹ • w⟫ := by
          linarith
        rw [hnum, mul_div_cancel_left₀ _ hnw]
  exact hgen vs [] hv rfl

private theorem forwardSubstitute_eq_of_mem_span {n : ℕ}
    (vs : List (EuclideanSpace ℝ (Fin n))) {v : EuclideanSpace ℝ (Fin n)}
    (hv_span : v ∈ Submodule.span ℝ {u | u ∈ vs})
    (hv_eq : ∀ u ∈ vs, ⟪u, v⟫ = (1 / 2 : ℝ) * ‖u‖ ^ 2) :
    forwardSubstitute (gramSchmidtPivots vs) = v := by
  dsimp only [forwardSubstitute]
  rw [foldl_forwardSubstStep_eq_map_inner vs v hv_eq, map_basisVec_gramSchmidtPivots,
    zipWith_smul_map_inner_eq_gsProject]
  refine (eq_gsProject_of_mem_span (isOrthonormalList_gramSchmidtOrthonormal vs) ?_).symm
  rwa [span_gramSchmidtOrthonormal]

/-! ### Equidistant Spacing Verification Algorithm & Operation Counting -/

/-- Short-circuiting universal check over `xs` paired with the exact accumulated cost `cost x`
of all elements inspected up to termination. -/
private def allWithCost {α : Type*} (xs : List α) (cost : α → ℕ) (p : α → Bool) : Bool × ℕ :=
  match xs with
  | [] => (true, 0)
  | x :: rest =>
    if p x then
      let res := allWithCost rest cost p
      (res.1, cost x + res.2)
    else
      (false, cost x)

private theorem allWithCost_fst {α : Type*} (xs : List α) (cost : α → ℕ) (p : α → Bool) :
    (allWithCost xs cost p).1 = xs.all p := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    dsimp only [allWithCost, List.all_cons]
    split_ifs with hx <;> simp [hx, ih]

private theorem allWithCost_snd_le_sum {α : Type*} (xs : List α) (cost : α → ℕ) (p : α → Bool) :
    (allWithCost xs cost p).2 ≤ (xs.map cost).sum := by
  induction xs with
  | nil => simp [allWithCost]
  | cons x rest ih =>
    simp only [allWithCost, List.map_cons, List.sum_cons]
    split_ifs <;> omega

private theorem allWithCost_exists_passed {α : Type*} (xs : List α) (cost : α → ℕ)
    (p : α → Bool) :
    ∃ passed : List α,
      passed.Sublist xs ∧
      (∀ x ∈ passed, p x = true) ∧
      ((allWithCost xs cost p).2 = (passed.map cost).sum ∨
        ∃ xfail ∈ xs, (allWithCost xs cost p).2 = (passed.map cost).sum + cost xfail) := by
  induction xs with
  | nil => exact ⟨[], List.Sublist.slnil, by simp, Or.inl rfl⟩
  | cons x rest ih =>
    dsimp only [allWithCost]
    split_ifs with hx
    · obtain ⟨passed, hsub, hpass, hcost⟩ := ih
      refine ⟨x :: passed, hsub.cons_cons x, ?_, ?_⟩
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hyr
        · exact hx
        · exact hpass y hyr
      · rcases hcost with heq | ⟨xfail, hxf, heq⟩
        · exact Or.inl (by simp [heq])
        · exact Or.inr ⟨xfail, List.mem_cons_of_mem x hxf, by simp [heq, Nat.add_assoc]⟩
    · exact ⟨[], List.nil_sublist _, by simp, Or.inr ⟨x, by simp, by simp⟩⟩

/-- Scalar arithmetic cost of one Gram–Schmidt step in `ℝ^n` against `basis`: `basis.length`
inner products and vector updates, residual norm and zero comparison, plus scalar normalization
when the residual is nonzero. -/
def gramSchmidtStepCost (n : ℕ) (basis : List (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n)) : ℕ :=
  4 * basis.length * n + 3 * n + 2 +
    if ‖u - gsProject basis u‖ = 0 then 0 else n + 1

private def gramSchmidtOpCountAux {n : ℕ} (basis : List (EuclideanSpace ℝ (Fin n)))
    (acc : ℕ) (vs : List (EuclideanSpace ℝ (Fin n))) : ℕ :=
  match vs with
  | [] => acc
  | u :: rest =>
    gramSchmidtOpCountAux (gramSchmidtStep basis u) (acc + gramSchmidtStepCost n basis u) rest

/-- Total scalar operation count of `gramSchmidtOrthonormal vs` in `ℝ^n`. -/
def gramSchmidtOpCount (n : ℕ) (vs : List (EuclideanSpace ℝ (Fin n))) : ℕ :=
  gramSchmidtOpCountAux [] 0 vs

private theorem gramSchmidtOpCountAux_le {n : ℕ}
    (vs : List (EuclideanSpace ℝ (Fin n))) (basis : List (EuclideanSpace ℝ (Fin n)))
    (hon : IsOrthonormalList basis) (acc : ℕ) :
    gramSchmidtOpCountAux basis acc vs ≤
      acc + vs.length * (4 * (vs.foldl gramSchmidtStep basis).length * n + 4 * n + 3) := by
  induction vs generalizing basis acc with
  | nil => simp [gramSchmidtOpCountAux]
  | cons u rest ih =>
    dsimp only [gramSchmidtOpCountAux, List.foldl_cons, List.length_cons]
    obtain ⟨hon1, _, hlen_step, _⟩ := gramSchmidtStep_invariant hon u
    obtain ⟨_, _, hlen_rest, _⟩ := foldl_gramSchmidtStep_invariant rest hon1
    have hlen_b : basis.length ≤ (rest.foldl gramSchmidtStep (gramSchmidtStep basis u)).length :=
      hlen_step.trans hlen_rest
    have hstep :
        gramSchmidtStepCost n basis u ≤
          4 * (rest.foldl gramSchmidtStep (gramSchmidtStep basis u)).length * n + 4 * n + 3 := by
      dsimp only [gramSchmidtStepCost]
      have hmul :
          4 * basis.length * n ≤
            4 * (rest.foldl gramSchmidtStep (gramSchmidtStep basis u)).length * n :=
        Nat.mul_le_mul_right n (Nat.mul_le_mul_left 4 hlen_b)
      split_ifs <;> omega
    have hrec := ih (gramSchmidtStep basis u) hon1 (acc + gramSchmidtStepCost n basis u)
    set M := 4 * (rest.foldl gramSchmidtStep (gramSchmidtStep basis u)).length * n + 4 * n + 3
    calc
      gramSchmidtOpCountAux (gramSchmidtStep basis u) (acc + gramSchmidtStepCost n basis u) rest
          ≤ acc + gramSchmidtStepCost n basis u + rest.length * M := hrec
      _ ≤ acc + M + rest.length * M := by omega
      _ = acc + (rest.length + 1) * M := by ring

/-- Scalar operation bound for `gramSchmidtOrthonormal vs` in terms of `d ≤ n` and `vs.length`. -/
theorem gramSchmidtOpCount_le {n : ℕ} (vs : List (EuclideanSpace ℝ (Fin n))) :
    gramSchmidtOpCount n vs ≤
      vs.length * (4 * (gramSchmidtOrthonormal vs).length * n + 4 * n + 3) := by
  simpa [gramSchmidtOpCount, gramSchmidtOrthonormal] using
    gramSchmidtOpCountAux_le vs [] ⟨by simp, List.Pairwise.nil⟩ 0

/-- Universal polynomial bound `gramSchmidtOpCount n vs ≤ 4 * (n + 1) ^ 2 * vs.length`. -/
theorem gramSchmidtOpCount_le_sq {n : ℕ} (vs : List (EuclideanSpace ℝ (Fin n))) :
    gramSchmidtOpCount n vs ≤ 4 * (n + 1) ^ 2 * vs.length := by
  have hd : (gramSchmidtOrthonormal vs).length ≤ n := length_gramSchmidtOrthonormal_le vs
  have h1 := gramSchmidtOpCount_le vs
  have hfactor : 4 * (gramSchmidtOrthonormal vs).length * n + 4 * n + 3 ≤ 4 * (n + 1) ^ 2 := by
    nlinarith
  calc
    gramSchmidtOpCount n vs ≤
        vs.length * (4 * (gramSchmidtOrthonormal vs).length * n + 4 * n + 3) := h1
    _ ≤ vs.length * (4 * (n + 1) ^ 2) := Nat.mul_le_mul_left _ hfactor
    _ = 4 * (n + 1) ^ 2 * vs.length := Nat.mul_comm _ _

private def step2WithCost {I n : ℕ} (B : Fin I → List (EuclideanSpace ℝ (Fin n))) : Bool × ℕ :=
  allWithCost (List.finRange I)
    (fun i ↦ ∑ j ∈ Finset.univ.erase i, (B i).length * (B j).length * (2 * n + 1))
    (fun i ↦ (List.finRange I).all fun j ↦
      if i = j then true else (B i).all fun e₁ ↦ (B j).all fun e₂ ↦ decide (⟪e₁, e₂⟫ = 0))

private def step3Centers {I n : ℕ} (y0 : Fin I → EuclideanSpace ℝ (Fin n))
    (pivots : Fin I → List (GramSchmidtPivot n)) : Fin I → EuclideanSpace ℝ (Fin n) :=
  if hI2 : 2 ≤ I then
    fun i ↦
      let i' : Fin I := ⟨(i.1 + 1) % I, Nat.mod_lt _ (by omega)⟩
      y0 i + gsProject ((pivots i).map GramSchmidtPivot.basisVec) (y0 i' - y0 i)
  else
    fun i ↦ y0 i + forwardSubstitute (pivots i)

private def step3Check {I n : ℕ} (hI : 1 ≤ I) (pts : Fin I → List (EuclideanSpace ℝ (Fin n)))
    (c : Fin I → EuclideanSpace ℝ (Fin n)) (r : Fin I → ℝ) : Bool :=
  (if 2 ≤ I then true else decide (r ⟨0, hI⟩ ≤ 1)) &&
    (List.finRange I).all fun i ↦ (pts i).all fun y ↦ decide (‖y - c i‖ = r i)

private def step3OpCount {I : ℕ} (hI : 1 ≤ I) (n : ℕ)
    (pts : Fin I → List (EuclideanSpace ℝ (Fin n))) (d : Fin I → ℕ) : ℕ :=
  let i0 : Fin I := ⟨0, hI⟩
  if 2 ≤ I then
    ∑ i : Fin I, (2 * n + 4 * d i * n + (3 * n + 1) + (pts i).length * (3 * n + 2))
  else
    d i0 * (2 * n + 2 * d i0 + 3) + (n + 2 * d i0 * n) + (3 * n + 2) +
      (pts i0).length * (3 * n + 2)

private def step4Check {I n : ℕ} (B : Fin I → List (EuclideanSpace ℝ (Fin n)))
    (Btilde : List (EuclideanSpace ℝ (Fin n))) : Bool :=
  (List.finRange I).all fun i ↦
    (B i).all fun e ↦ Btilde.all fun et ↦ decide (⟪e, et⟫ = 0)

private def step5Check {I n : ℕ} (c : Fin I → EuclideanSpace ℝ (Fin n)) (r : Fin I → ℝ) : Bool :=
  (List.finRange I).all fun i ↦
    (List.finRange I).all fun j ↦
      if i = j then true else decide (‖c i - c j‖ ^ 2 + r i ^ 2 + r j ^ 2 = 1)

private def verifySpacingCore {I n : ℕ} (hI : 1 ≤ I)
    (pts : Fin I → List (EuclideanSpace ℝ (Fin n))) (hne : ∀ i, pts i ≠ []) : Bool :=
  let y0 : Fin I → EuclideanSpace ℝ (Fin n) := fun i ↦ (pts i).head (hne i)
  let diffs : Fin I → List (EuclideanSpace ℝ (Fin n)) :=
    fun i ↦ (pts i).tail.map fun y ↦ y - y0 i
  let pivots : Fin I → List (GramSchmidtPivot n) := fun i ↦ gramSchmidtPivots (diffs i)
  let B : Fin I → List (EuclideanSpace ℝ (Fin n)) :=
    fun i ↦ (pivots i).map GramSchmidtPivot.basisVec
  let c := step3Centers y0 pivots
  let r : Fin I → ℝ := fun i ↦ ‖y0 i - c i‖
  let centerDiffs := (List.finRange I).map fun j ↦ c ⟨0, hI⟩ - c j
  let Btilde := gramSchmidtOrthonormal centerDiffs
  (step2WithCost B).1 && step3Check hI pts c r && step4Check B Btilde && step5Check c r

private def verifySpacingCoreCost {I : ℕ} (hI : 1 ≤ I) (n : ℕ)
    (pts : Fin I → List (EuclideanSpace ℝ (Fin n))) (hne : ∀ i, pts i ≠ []) : ℕ :=
  let y0 : Fin I → EuclideanSpace ℝ (Fin n) := fun i ↦ (pts i).head (hne i)
  let diffs : Fin I → List (EuclideanSpace ℝ (Fin n)) :=
    fun i ↦ (pts i).tail.map fun y ↦ y - y0 i
  let pivots : Fin I → List (GramSchmidtPivot n) := fun i ↦ gramSchmidtPivots (diffs i)
  let B : Fin I → List (EuclideanSpace ℝ (Fin n)) :=
    fun i ↦ (pivots i).map GramSchmidtPivot.basisVec
  let d : Fin I → ℕ := fun i ↦ (B i).length
  let step1Cost : ℕ := ∑ i : Fin I, ((diffs i).length * n + gramSchmidtOpCount n (diffs i))
  let step2 := step2WithCost B
  let cost2 := step1Cost + step2.2
  if !step2.1 then cost2
  else
    let c := step3Centers y0 pivots
    let r : Fin I → ℝ := fun i ↦ ‖y0 i - c i‖
    let cost3 := cost2 + step3OpCount hI n pts d
    if !(step3Check hI pts c r) then cost3
    else
      let centerDiffs := (List.finRange I).map fun j ↦ c ⟨0, hI⟩ - c j
      let Btilde := gramSchmidtOrthonormal centerDiffs
      let step4Cost :=
        I * n + gramSchmidtOpCount n centerDiffs +
          ∑ i : Fin I, d i * Btilde.length * (2 * n + 1)
      let cost4 := cost3 + step4Cost
      if !(step4Check B Btilde) then cost4
      else cost4 + I * (I - 1) * (3 * n + 5)

private theorem nonEmptyGuard_false_iff {I n : ℕ}
    (pts : Fin I → List (EuclideanSpace ℝ (Fin n)))
    (h : (allWithCost (List.finRange I) (fun _ ↦ 1) (fun j ↦ !(pts j).isEmpty)).1 ≠ false) :
    ∀ i : Fin I, pts i ≠ [] := by
  intro i
  have hall : (List.finRange I).all (fun j ↦ !(pts j).isEmpty) = true := by
    rw [← allWithCost_fst _ (fun _ ↦ 1)]
    cases hb : (allWithCost (List.finRange I) (fun _ ↦ 1) (fun j ↦ !(pts j).isEmpty)).1
    · exact absurd hb h
    · rfl
  simpa [List.isEmpty_iff] using List.all_eq_true.mp hall i (List.mem_finRange i)

/-- Linear-time verification algorithm deciding whether an indexed family of finite point lists
`pts : Fin I → List (EuclideanSpace ℝ (Fin n))` forms an equidistant spacing:
1. Extracts an orthonormal basis `B i` of `V_i = vectorSpan ℝ {y | y ∈ pts i}` via Gram–Schmidt.
2. Verifies pairwise orthogonality between distinct class subspaces `i ≠ j`.
3. Computes candidate centers `c_i` (by affine projection of an adjacent class representative when
   `2 ≤ I`, and by triangular forward substitution on the Gram–Schmidt pivots when `I = 1`) and
   verifies constant distance `‖y - c_i‖ = r_i` across each class.
4. Orthonormalizes the center differences `c_0 - c_j` into `B̃` and verifies orthogonality of every
   `B i` against `B̃`.
5. Verifies the pairwise center-radius compatibility equations
   `‖c_i - c_j‖ ^ 2 + r_i ^ 2 + r_j ^ 2 = 1` for `i ≠ j`. -/
def verifySpacingLists {I n : ℕ} (pts : Fin I → List (EuclideanSpace ℝ (Fin n))) : Bool :=
  if hI0 : I = 0 then false
  else
    let nonEmptyGuard := allWithCost (List.finRange I) (fun _ ↦ 1) (fun i ↦ !(pts i).isEmpty)
    if hne_bool : nonEmptyGuard.1 = false then false
    else verifySpacingCore (Nat.pos_of_ne_zero hI0) pts (nonEmptyGuard_false_iff pts hne_bool)

/-- Finset interface to the equidistant spacing verification algorithm, converting each finite
class `Y i : Finset (EuclideanSpace ℝ (Fin n))` via `Finset.toList`. -/
@[expose]
def verifySpacingFinsets {I n : ℕ} (Y : Fin I → Finset (EuclideanSpace ℝ (Fin n))) : Bool :=
  verifySpacingLists fun i ↦ (Y i).toList

/-- Explicit unfolding of `verifySpacingFinsets`. -/
theorem verifySpacingFinsets_def {I n : ℕ} (Y : Fin I → Finset (EuclideanSpace ℝ (Fin n))) :
    verifySpacingFinsets Y = verifySpacingLists fun i ↦ (Y i).toList :=
  rfl

/-- Total scalar operation count performed by `verifySpacingLists pts` in `ℝ^n`. -/
def verifySpacingOpCount {I : ℕ} (n : ℕ)
    (pts : Fin I → List (EuclideanSpace ℝ (Fin n))) : ℕ :=
  if hI0 : I = 0 then 1
  else
    let nonEmptyGuard := allWithCost (List.finRange I) (fun _ ↦ 1) (fun i ↦ !(pts i).isEmpty)
    if hne_bool : nonEmptyGuard.1 = false then 1 + nonEmptyGuard.2
    else
      1 + nonEmptyGuard.2 +
        verifySpacingCoreCost (Nat.pos_of_ne_zero hI0) n pts (nonEmptyGuard_false_iff pts hne_bool)

/-! ### Self-Pair Discrepancy Witness in Unfiltered Pairwise Orthogonality Loop -/

/-- Unfiltered version of the pairwise subspace-orthogonality loop iterating over all pairs
`(i, j) ∈ Fin I × Fin I` without excluding the diagonal `i = j`. -/
@[expose]
def step2UnfilteredCheck {I n : ℕ} (pts : Fin I → List (EuclideanSpace ℝ (Fin n))) : Bool :=
  (List.finRange I).all fun i ↦
    (List.finRange I).all fun j ↦
      let B_i := gramSchmidtOrthonormal ((pts i).tail.map fun y ↦ y - (pts i).headD 0)
      let B_j := gramSchmidtOrthonormal ((pts j).tail.map fun y ↦ y - (pts j).headD 0)
      B_i.all fun e₁ ↦ B_j.all fun e₂ ↦ decide (⟪e₁, e₂⟫ = 0)

/-- Omitting the distinct-class filter `i ≠ j` in the pairwise subspace-orthogonality loop causes
any input possessing a class `i` with positive-dimensional Gram–Schmidt basis `B_i` to fail at the
diagonal self-pair `(i, i)` because `⟪e_1, e_1⟫ = 1 ≠ 0`. -/
theorem step2_unfiltered_self_pair_false {I n : ℕ}
    (pts : Fin I → List (EuclideanSpace ℝ (Fin n))) (i : Fin I)
    (hpos : 0 < (gramSchmidtOrthonormal
      ((pts i).tail.map fun y ↦ y - (pts i).headD 0)).length) :
    step2UnfilteredCheck pts = false := by
  set B_i := gramSchmidtOrthonormal ((pts i).tail.map fun y ↦ y - (pts i).headD 0)
  let e₀ := B_i[0]'hpos
  have he₀_mem : e₀ ∈ B_i := List.getElem_mem hpos
  have he₀_norm : ‖e₀‖ = 1 := norm_eq_one_of_mem_gramSchmidtOrthonormal he₀_mem
  by_contra htrue
  have hall : step2UnfilteredCheck pts = true := by
    cases h : step2UnfilteredCheck pts
    · exact absurd h htrue
    · rfl
  have hi := List.all_eq_true.mp hall i (List.mem_finRange i)
  have hii := List.all_eq_true.mp hi i (List.mem_finRange i)
  have he1 := List.all_eq_true.mp hii e₀ he₀_mem
  have he2 := List.all_eq_true.mp he1 e₀ he₀_mem
  simp only [decide_eq_true_eq, inner_self_eq_zero] at he2
  rw [he2, norm_zero] at he₀_norm
  norm_num at he₀_norm

/-! ### Helper Lemmas on Spans of Point and Center Differences -/

private theorem span_tail_sub_head_eq_vectorSpan {n : ℕ} {l : List (EuclideanSpace ℝ (Fin n))}
    (hl : l ≠ []) :
    Submodule.span ℝ {v | v ∈ l.tail.map fun y ↦ y - l.head hl} =
      vectorSpan ℝ {y | y ∈ l} := by
  cases l with
  | nil => exact absurd rfl hl
  | cons y₀ ys =>
    simp only [List.tail_cons, List.head_cons]
    rw [vectorSpan_def]
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · intro v hv
      change v ∈ ys.map fun y ↦ y - y₀ at hv
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hv
      exact Submodule.subset_span ⟨y, by simp [hy], y₀, by simp, rfl⟩
    · rintro v ⟨y₁, hy₁, y₂, hy₂, rfl⟩
      change y₁ - y₂ ∈ _
      have hmem : ∀ y ∈ y₀ :: ys,
          y - y₀ ∈ Submodule.span ℝ {v | v ∈ ys.map fun z ↦ z - y₀} := by
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hys
        · simp
        · exact Submodule.subset_span (show y - y₀ ∈ ys.map fun z ↦ z - y₀ from
            List.mem_map_of_mem hys)
      rw [show y₁ - y₂ = (y₁ - y₀) - (y₂ - y₀) by abel]
      exact Submodule.sub_mem _ (hmem y₁ hy₁) (hmem y₂ hy₂)

private theorem span_centerDiffs_eq_vectorSpan {I n : ℕ} (c : Fin I → EuclideanSpace ℝ (Fin n))
    (i₀ : Fin I) :
    Submodule.span ℝ {v | v ∈ (List.finRange I).map fun j ↦ c i₀ - c j} =
      vectorSpan ℝ (Set.range c) := by
  rw [vectorSpan_def]
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · intro v hv
    change v ∈ (List.finRange I).map fun j ↦ c i₀ - c j at hv
    simp only [List.mem_map, List.mem_finRange, true_and] at hv
    obtain ⟨j, rfl⟩ := hv
    exact Submodule.subset_span ⟨c i₀, Set.mem_range_self i₀, c j, Set.mem_range_self j, rfl⟩
  · rintro v ⟨_, ⟨j, rfl⟩, _, ⟨k, rfl⟩, rfl⟩
    change c j - c k ∈ _
    have hj : c i₀ - c j ∈ Submodule.span ℝ {v | v ∈ (List.finRange I).map fun m ↦ c i₀ - c m} :=
      Submodule.subset_span (show c i₀ - c j ∈ (List.finRange I).map fun m ↦ c i₀ - c m from
        List.mem_map_of_mem (List.mem_finRange j))
    have hk : c i₀ - c k ∈ Submodule.span ℝ {v | v ∈ (List.finRange I).map fun m ↦ c i₀ - c m} :=
      Submodule.subset_span (show c i₀ - c k ∈ (List.finRange I).map fun m ↦ c i₀ - c m from
        List.mem_map_of_mem (List.mem_finRange k))
    rw [show c j - c k = (c i₀ - c k) - (c i₀ - c j) by abel]
    exact Submodule.sub_mem _ hk hj

private theorem wrapNext_ne {I : ℕ} (hI2 : 2 ≤ I) (i : Fin I) :
    (⟨(i.1 + 1) % I, Nat.mod_lt _ (by omega)⟩ : Fin I) ≠ i := by
  intro heq
  have hval : (i.1 + 1) % I = i.1 := congrArg Fin.val heq
  rcases lt_or_eq_of_le (show i.1 + 1 ≤ I by omega) with hlt | heqI
  · rw [Nat.mod_eq_of_lt hlt] at hval; omega
  · rw [heqI, Nat.mod_self] at hval; omega

/-! ### Soundness and Completeness of the Verification Algorithm -/

/-- Soundness and completeness of `verifySpacingLists`: the verification algorithm outputs `true`
if and only if the underlying family of point sets `{y | y ∈ pts i}` forms an equidistant spacing.
-/
@[simp, grind =]
theorem verifySpacingLists_eq_true_iff {I n : ℕ}
    (pts : Fin I → List (EuclideanSpace ℝ (Fin n))) :
    verifySpacingLists pts = true ↔ IsEquidistantSpacing (fun i ↦ {y | y ∈ pts i}) := by
  dsimp only [verifySpacingLists]
  split_ifs with hI0 hne_bool
  · rw [isEquidistantSpacing_def]; simp [hI0]
  · simp only [false_iff]; intro hY
    have hall : (List.finRange I).all (fun i ↦ !(pts i).isEmpty) = true := by
      rw [List.all_eq_true]; intro i _
      obtain ⟨y, hy⟩ := hY.2.1 i
      cases hpi : pts i with
      | nil => simp [hpi] at hy
      | cons _ _ => rfl
    rw [← allWithCost_fst _ (fun _ ↦ 1)] at hall
    exact absurd hall (by simp [hne_bool])
  · set hI : 1 ≤ I := Nat.pos_of_ne_zero hI0
    set hne_list : ∀ i : Fin I, pts i ≠ [] := nonEmptyGuard_false_iff pts hne_bool
    have hne_set : ∀ i : Fin I, ({y | y ∈ pts i} : Set (EuclideanSpace ℝ (Fin n))).Nonempty :=
      fun i ↦ ⟨(pts i).head (hne_list i), List.head_mem (hne_list i)⟩
    dsimp only [verifySpacingCore]
    set y0 : Fin I → EuclideanSpace ℝ (Fin n) := fun i ↦ (pts i).head (hne_list i)
    set diffs : Fin I → List (EuclideanSpace ℝ (Fin n)) :=
      fun i ↦ (pts i).tail.map fun y ↦ y - y0 i
    set pivots : Fin I → List (GramSchmidtPivot n) := fun i ↦ gramSchmidtPivots (diffs i)
    set B : Fin I → List (EuclideanSpace ℝ (Fin n)) :=
      fun i ↦ (pivots i).map GramSchmidtPivot.basisVec
    have hB_eq : ∀ i, B i = gramSchmidtOrthonormal (diffs i) :=
      fun i ↦ map_basisVec_gramSchmidtPivots (diffs i)
    have hB_span : ∀ i, Submodule.span ℝ {v | v ∈ B i} = vectorSpan ℝ {y | y ∈ pts i} := fun i ↦ by
      rw [hB_eq i, span_gramSchmidtOrthonormal, span_tail_sub_head_eq_vectorSpan (hne_list i)]
    set c := step3Centers y0 pivots
    set r : Fin I → ℝ := fun i ↦ ‖y0 i - c i‖
    let i0 : Fin I := ⟨0, hI⟩
    set centerDiffs := (List.finRange I).map fun j ↦ c i0 - c j
    set Btilde := gramSchmidtOrthonormal centerDiffs
    simp only [Bool.and_eq_true, and_assoc]
    constructor
    · rintro ⟨h2, h3, h4, h5⟩
      dsimp only [step3Check] at h3; rw [Bool.and_eq_true] at h3
      obtain ⟨h3_rad, h3_pts⟩ := h3
      have hdist_all : ∀ i : Fin I, ∀ y ∈ pts i, ‖y - c i‖ = r i := fun i y hy ↦
        decide_eq_true_eq.mp (List.all_eq_true.mp
          (List.all_eq_true.mp h3_pts i (List.mem_finRange i)) y hy)
      rcases le_or_gt 2 I with hI2 | hI1
      · rw [isEquidistantSpacing_iff_exists_centers_radii_subspaces hI hne_set]
        let A : Fin I → AffineSubspace ℝ (EuclideanSpace ℝ (Fin n)) :=
          fun i ↦ affineSpan ℝ {y | y ∈ pts i}
        have hA_dir : ∀ i, (A i).direction = Submodule.span ℝ {v | v ∈ B i} :=
          fun i ↦ by rw [direction_affineSpan, hB_span i]
        have hc_mem : ∀ i, c i ∈ A i := by
          intro i
          have hci : c i = y0 i + gsProject (B i)
              (y0 ⟨(i.1 + 1) % I, Nat.mod_lt _ (by omega)⟩ - y0 i) := by
            simp [c, step3Centers, hI2, B]
          rw [hci, add_comm, ← vadd_eq_add]
          exact AffineSubspace.vadd_mem_of_mem_direction
            (by rw [hA_dir i]; exact gsProject_mem_span (B i) _)
            (subset_affineSpan ℝ _ (List.head_mem (hne_list i)))
        have hc_eq : ∀ i j : Fin I, i ≠ j → ‖c i - c j‖ ^ 2 = 1 - r i ^ 2 - r j ^ 2 := by
          intro i j hij
          have hj := List.all_eq_true.mp
            (List.all_eq_true.mp h5 i (List.mem_finRange i)) j (List.mem_finRange j)
          simp only [hij, ↓reduceIte, decide_eq_true_eq] at hj
          linarith
        have hr_Icc : ∀ i : Fin I, r i ∈ Set.Icc 0 1 := by
          intro i
          let i' : Fin I := ⟨(i.1 + 1) % I, Nat.mod_lt _ (by omega)⟩
          have hsq := hc_eq i i' (wrapNext_ne hI2 i).symm
          exact ⟨norm_nonneg _, by nlinarith [sq_nonneg ‖c i - c i'‖, sq_nonneg (r i')]⟩
        have hdim : ∀ i : Fin I, 0 < r i ↔ 0 < Module.finrank ℝ (A i).direction := by
          intro i
          refine ⟨fun hrpos ↦ ?_, fun hdpos ↦ ?_⟩
          · by_contra hd0
            have hbot : (A i).direction = ⊥ :=
              Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero (not_lt.mp hd0))
            have hyc : y0 i - c i ∈ (A i).direction := AffineSubspace.vsub_mem_direction
              (subset_affineSpan ℝ _ (List.head_mem (hne_list i))) (hc_mem i)
            rw [hbot, Submodule.mem_bot] at hyc
            linarith [show r i = 0 by simp [r, hyc]]
          · by_contra hrle
            have hr_zero : r i = 0 := le_antisymm (not_lt.mp hrle) (hr_Icc i).1
            have hsub_sing : ({y | y ∈ pts i} : Set (EuclideanSpace ℝ (Fin n))) ⊆ {c i} :=
              fun y hy ↦ Set.mem_singleton_iff.mpr
                (sub_eq_zero.mp (norm_eq_zero.mp (by rw [hdist_all i y hy, hr_zero])))
            have hsing : ({y | y ∈ pts i} : Set (EuclideanSpace ℝ (Fin n))) = {c i} :=
              Set.Subset.antisymm hsub_sing (by
                obtain ⟨z, hz⟩ := hne_set i
                rintro _ rfl; rwa [← hsub_sing hz])
            rw [show (A i).direction = ⊥ by
              rw [direction_affineSpan, hsing, vectorSpan_singleton], finrank_bot] at hdpos
            omega
        have hAortho : Pairwise (fun i j ↦ (A i).direction ⟂ (A j).direction) := by
          intro i j hij
          rw [hA_dir i, hA_dir j, Submodule.isOrtho_span]
          intro e₁ he₁ e₂ he₂
          dsimp only [step2WithCost] at h2; rw [allWithCost_fst] at h2
          have hj := List.all_eq_true.mp
            (List.all_eq_true.mp h2 i (List.mem_finRange i)) j (List.mem_finRange j)
          simp only [hij, ↓reduceIte] at hj
          exact decide_eq_true_eq.mp
            (List.all_eq_true.mp (List.all_eq_true.mp hj e₁ he₁) e₂ he₂)
        have hAcenters : ∀ i : Fin I, (A i).direction ⟂ vectorSpan ℝ (Set.range c) := by
          intro i
          rw [hA_dir i, ← span_centerDiffs_eq_vectorSpan c i0,
            ← span_gramSchmidtOrthonormal centerDiffs, Submodule.isOrtho_span]
          intro e he et het
          have hi := List.all_eq_true.mp h4 i (List.mem_finRange i)
          exact decide_eq_true_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp hi e he) et het)
        exact ⟨c, r, A, hr_Icc, hc_eq, hc_mem, hdim, hAortho, hAcenters, fun i y hy ↦
          ⟨by rw [Metric.mem_sphere, dist_eq_norm]; exact hdist_all i y hy,
            subset_affineSpan ℝ _ hy⟩⟩
      · have hIeq : I = 1 := by omega
        simp only [show ¬ (2 ≤ I) by omega, ↓reduceIte, decide_eq_true_eq] at h3_rad
        refine IsEquidistantSpacing.of_eq_one hIeq hne_set (c i0) (r i0) (norm_nonneg _) h3_rad ?_
        intro i y hy
        obtain rfl : i = i0 := by subst hIeq; exact Subsingleton.elim i i0
        exact hdist_all i0 y hy
    · intro hY
      let YS : EquidistantSpacing I n := ⟨fun i ↦ {y | y ∈ pts i}, hY⟩
      have hB_dir : ∀ i : Fin I, Submodule.span ℝ {v | v ∈ B i} = YS.classDirection i :=
        fun i ↦ by rw [hB_span i, ← YS.classDirection_eq_vectorSpan]
      have h2_true : (step2WithCost B).1 = true := by
        dsimp only [step2WithCost]; rw [allWithCost_fst]; simp only [List.all_eq_true]
        intro i _ j _
        split_ifs with hij
        · trivial
        · simp only [List.all_eq_true, decide_eq_true_eq]
          exact fun e₁ he₁ e₂ he₂ ↦ (YS.classDirection_ortho hij).inner_eq
            (hB_dir i ▸ Submodule.subset_span he₁) (hB_dir j ▸ Submodule.subset_span he₂)
      have hcr_eq : ∀ i : Fin I, c i = YS.center i ∧ r i = YS.radius i := by
        rcases le_or_gt 2 I with hI2 | hI1
        · intro i
          let i' : Fin I := ⟨(i.1 + 1) % I, Nat.mod_lt _ (by omega)⟩
          have hii' : i' ≠ i := wrapNext_ne hI2 i
          have hci_def : c i = y0 i + gsProject (B i) (y0 i' - y0 i) := by
            simp [c, step3Centers, hI2, i', B]
          have hy0_mem : y0 i ∈ YS.classes i := List.head_mem (hne_list i)
          have hy0'_mem : y0 i' ∈ YS.classes i' := List.head_mem (hne_list i')
          have hci_aff : c i ∈ YS.classAffineSpan i := by
            rw [hci_def, add_comm, ← vadd_eq_add]
            refine AffineSubspace.vadd_mem_of_mem_direction ?_
              (YS.classes_subset_classAffineSpan i hy0_mem)
            rw [← YS.classDirection_def, ← hB_dir i]
            exact gsProject_mem_span (B i) _
          have hortho_span : ∀ z ∈ YS.classDirection i, ⟪z, c i - y0 i'⟫ = 0 := by
            rw [← hB_dir i]; intro z hz
            rw [show c i - y0 i' = -((y0 i' - y0 i) - gsProject (B i) (y0 i' - y0 i)) by
              rw [hci_def]; abel, inner_neg_right, real_inner_comm]
            have h0 : ⟪(y0 i' - y0 i) - gsProject (B i) (y0 i' - y0 i), z⟫ = 0 := by
              refine Submodule.span_induction ?_ (by simp)
                (fun x y _ _ hx hy ↦ by rw [inner_add_right, hx, hy, add_zero])
                (fun a x _ hx ↦ by rw [inner_smul_right, hx, mul_zero]) hz
              exact fun e he ↦ inner_sub_gsProject_eq_zero
                (hB_eq i ▸ isOrthonormalList_gramSchmidtOrthonormal _) _ he
            rw [h0, neg_zero]
          have hpyth_all : ∀ y ∈ YS.classes i, ‖y - c i‖ ^ 2 + ‖c i - y0 i'‖ ^ 2 = 1 := by
            intro y hy
            have hy_dir : y - c i ∈ YS.classDirection i := AffineSubspace.vsub_mem_direction
              (YS.classes_subset_classAffineSpan i hy) hci_aff
            have hsq : ‖y - y0 i'‖ ^ 2 = ‖y - c i‖ ^ 2 + ‖c i - y0 i'‖ ^ 2 := by
              rw [show y - y0 i' = (y - c i) + (c i - y0 i') by abel, sq, sq, sq,
                norm_add_sq_eq_norm_sq_add_norm_sq_real (hortho_span _ hy_dir)]
            rw [YS.norm_sub_eq_one hii'.symm hy hy0'_mem] at hsq
            linarith
          have hconst : ∀ y ∈ YS.classes i, ‖y - c i‖ = r i := by
            intro y hy
            have hsq : ‖y - c i‖ ^ 2 = r i ^ 2 := by
              dsimp only [r]; linarith [hpyth_all y hy, hpyth_all (y0 i) hy0_mem]
            nlinarith [norm_nonneg (y - c i), norm_nonneg (y0 i - c i)]
          exact YS.eq_center_and_radius_of_mem_classAffineSpan hci_aff hconst
        · intro i
          have hci_def : c i = y0 i + forwardSubstitute (pivots i) := by
            simp [c, step3Centers, show ¬ (2 ≤ I) by omega]
          let vstar : EuclideanSpace ℝ (Fin n) := YS.center i - y0 i
          have hy0_mem : y0 i ∈ YS.classes i := List.head_mem (hne_list i)
          have hvstar_span : vstar ∈ Submodule.span ℝ {u | u ∈ diffs i} := by
            rw [span_tail_sub_head_eq_vectorSpan (hne_list i), ← YS.classDirection_eq_vectorSpan]
            exact AffineSubspace.vsub_mem_direction (YS.center_mem_classAffineSpan i)
              (YS.classes_subset_classAffineSpan i hy0_mem)
          have hvstar_eq : ∀ u ∈ diffs i, ⟪u, vstar⟫ = (1 / 2 : ℝ) * ‖u‖ ^ 2 := by
            intro u hu
            obtain ⟨y, hy_tail, rfl⟩ := List.mem_map.mp hu
            have hny : ‖y - YS.center i‖ ^ 2 = YS.radius i ^ 2 := by
              rw [YS.norm_sub_center_eq_radius (List.mem_of_mem_tail hy_tail)]
            have hny0 : ‖vstar‖ ^ 2 = YS.radius i ^ 2 := by
              dsimp only [vstar]; rw [YS.norm_center_sub_eq_radius hy0_mem]
            rw [show y - YS.center i = (y - y0 i) - vstar by dsimp [vstar]; abel,
              norm_sub_sq_real] at hny
            linarith
          have hceq : c i = YS.center i := by
            rw [hci_def, forwardSubstitute_eq_of_mem_span (diffs i) hvstar_span hvstar_eq]
            dsimp [vstar]; abel
          exact ⟨hceq, by dsimp only [r]; rw [hceq, YS.norm_sub_center_eq_radius hy0_mem]⟩
      have hc_eq_center : c = YS.center := funext fun i ↦ (hcr_eq i).1
      have hr_eq_radius : r = YS.radius := funext fun i ↦ (hcr_eq i).2
      have h3_true : step3Check hI pts c r = true := by
        dsimp only [step3Check]
        rw [Bool.and_eq_true]
        refine ⟨?_, ?_⟩
        · split_ifs
          · rfl
          · simp only [decide_eq_true_eq, hr_eq_radius]
            exact YS.radius_le_one _
        · simp only [List.all_eq_true, decide_eq_true_eq, hc_eq_center, hr_eq_radius]
          exact fun i _ _ hy ↦ YS.norm_sub_center_eq_radius hy
      have h4_true : step4Check B Btilde = true := by
        dsimp only [step4Check]
        simp only [List.all_eq_true, decide_eq_true_eq]
        intro i _ e he et het
        have het_dir : et ∈ YS.centersDirection := by
          rw [YS.centersDirection_eq_vectorSpan, ← hc_eq_center,
            ← span_centerDiffs_eq_vectorSpan c i0, ← span_gramSchmidtOrthonormal centerDiffs]
          exact Submodule.subset_span het
        exact (YS.classDirection_ortho_centersDirection i).inner_eq
          (hB_dir i ▸ Submodule.subset_span he) het_dir
      have h5_true : step5Check c r = true := by
        dsimp only [step5Check]
        simp only [List.all_eq_true]
        intro i _ j _
        split_ifs with hij
        · trivial
        · simp only [decide_eq_true_eq, hc_eq_center, hr_eq_radius]
          linarith [YS.norm_center_sub_center_sq hij]
      exact ⟨h2_true, h3_true, h4_true, h5_true⟩

/-- `verifySpacingLists` depends only on the underlying set `{y | y ∈ pts i}` of each class and is
invariant under list permutations and duplicate points. -/
theorem verifySpacingLists_congr_set {I n : ℕ}
    {pts₁ pts₂ : Fin I → List (EuclideanSpace ℝ (Fin n))}
    (hset : ∀ i, {y | y ∈ pts₁ i} = {y | y ∈ pts₂ i}) :
    verifySpacingLists pts₁ = verifySpacingLists pts₂ := by
  rw [Bool.eq_iff_iff, verifySpacingLists_eq_true_iff, verifySpacingLists_eq_true_iff]
  simp [funext hset]

/-- Classwise list permutation leaves `verifySpacingLists` unchanged. -/
theorem verifySpacingLists_congr_perm {I n : ℕ}
    {pts₁ pts₂ : Fin I → List (EuclideanSpace ℝ (Fin n))}
    (hperm : ∀ i, (pts₁ i).Perm (pts₂ i)) :
    verifySpacingLists pts₁ = verifySpacingLists pts₂ :=
  verifySpacingLists_congr_set fun i ↦ Set.ext fun _ ↦ (hperm i).mem_iff

/-- Soundness and completeness of `verifySpacingFinsets` on finite point-set families. -/
@[simp, grind =]
theorem verifySpacingFinsets_eq_true_iff {I n : ℕ}
    (Y : Fin I → Finset (EuclideanSpace ℝ (Fin n))) :
    verifySpacingFinsets Y = true ↔
      IsEquidistantSpacing (fun i ↦ (Y i : Set (EuclideanSpace ℝ (Fin n)))) := by
  rw [verifySpacingFinsets_def, verifySpacingLists_eq_true_iff]
  simp

/-- Every bundled `EquidistantSpacing` with finite classes is accepted by `verifySpacingFinsets`. -/
theorem EquidistantSpacing.verifySpacingFinsets_toFinset {I n : ℕ}
    (Y : EquidistantSpacing I n) (hfin : ∀ i, (Y.classes i).Finite) :
    verifySpacingFinsets (fun i ↦ (hfin i).toFinset) = true := by
  rw [verifySpacingFinsets_eq_true_iff]
  simpa using Y.isEquidistant

/-! ### Linear-in-Points Scalar Operation-Count Bounds -/

private theorem sum_passed_lengths_le {I n : ℕ}
    (B : Fin I → List (EuclideanSpace ℝ (Fin n)))
    (hon : ∀ i, IsOrthonormalList (B i))
    {passed : List (Fin I)} (hnodup : passed.Nodup)
    (hortho : ∀ i ∈ passed, ∀ j ∈ passed, i ≠ j →
      ∀ e₁ ∈ B i, ∀ e₂ ∈ B j, ⟪e₁, e₂⟫ = 0) :
    (passed.map fun i ↦ (B i).length).sum ≤ n := by
  have hon_flat : IsOrthonormalList (passed.flatMap B) := by
    induction passed with
    | nil => exact ⟨by simp, List.Pairwise.nil⟩
    | cons i rest ih =>
      rw [List.nodup_cons] at hnodup
      have hon_rest := ih hnodup.2 (fun a ha b hb ↦
        hortho a (List.mem_cons_of_mem i ha) b (List.mem_cons_of_mem i hb))
      simp only [List.flatMap_cons]
      refine ⟨fun e he ↦ ?_, ?_⟩
      · rcases List.mem_append.mp he with hei | her
        · exact (hon i).1 e hei
        · exact hon_rest.1 e her
      · rw [List.pairwise_append]
        refine ⟨(hon i).2, hon_rest.2, fun e₁ he₁ e₂ he₂ ↦ ?_⟩
        obtain ⟨j, hj, he₂j⟩ := List.mem_flatMap.mp he₂
        exact hortho i (by simp) j (List.mem_cons_of_mem i hj)
          (fun heq ↦ hnodup.1 (heq ▸ hj)) e₁ he₁ e₂ he₂j
  have hlen : (passed.flatMap B).length = (passed.map fun i ↦ (B i).length).sum :=
    List.length_flatMap
  rw [← hlen]
  exact length_le_of_isOrthonormalList hon_flat

private theorem list_sum_map_le_mul {α : Type*} (xs : List α) (f d : α → ℕ) (M : ℕ)
    (h : ∀ x ∈ xs, f x ≤ d x * M) :
    (xs.map f).sum ≤ (xs.map d).sum * M := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    simp only [List.map_cons, List.sum_cons, add_mul]
    exact Nat.add_le_add (h x (by simp)) (ih fun y hy ↦ h y (List.mem_cons_of_mem x hy))

private theorem verifySpacingCoreCost_le {I : ℕ} (hI : 1 ≤ I) (n : ℕ)
    (pts : Fin I → List (EuclideanSpace ℝ (Fin n))) (hne : ∀ i, pts i ≠ []) :
    verifySpacingCoreCost hI n pts hne ≤
      15 * ((n + 1) ^ 2 * (∑ i, (pts i).length)) + 16 * ((n + 1) ^ 2 * I ^ 2) := by
  dsimp only [verifySpacingCoreCost]
  set y0 : Fin I → EuclideanSpace ℝ (Fin n) := fun i ↦ (pts i).head (hne i)
  set diffs : Fin I → List (EuclideanSpace ℝ (Fin n)) :=
    fun i ↦ (pts i).tail.map fun y ↦ y - y0 i
  set pivots : Fin I → List (GramSchmidtPivot n) := fun i ↦ gramSchmidtPivots (diffs i)
  set B : Fin I → List (EuclideanSpace ℝ (Fin n)) :=
    fun i ↦ (pivots i).map GramSchmidtPivot.basisVec
  set d : Fin I → ℕ := fun i ↦ (B i).length
  set S_pts : ℕ := ∑ i : Fin I, (pts i).length
  set NS : ℕ := (n + 1) ^ 2 * S_pts
  set NI : ℕ := (n + 1) ^ 2 * I ^ 2
  have hI_le_sq : I ≤ I ^ 2 := by nlinarith
  have hB_eq : ∀ i, B i = gramSchmidtOrthonormal (diffs i) :=
    fun i ↦ map_basisVec_gramSchmidtPivots (diffs i)
  have hdiffs_len : ∀ i, (diffs i).length ≤ (pts i).length :=
    fun i ↦ by simp [diffs, List.length_tail]
  have hd_le_len : ∀ i, d i ≤ (pts i).length := by
    intro i; dsimp only [d]; rw [hB_eq i]
    exact (length_gramSchmidtOrthonormal_le_length (diffs i)).trans (hdiffs_len i)
  have hd_le_n : ∀ i, d i ≤ n := by
    intro i; dsimp only [d]; rw [hB_eq i]; exact length_gramSchmidtOrthonormal_le (diffs i)
  have honB : ∀ i, IsOrthonormalList (B i) := by
    intro i; rw [hB_eq i]; exact isOrthonormalList_gramSchmidtOrthonormal (diffs i)
  have hpts_pos : ∀ i, 1 ≤ (pts i).length := fun i ↦ List.length_pos_iff.mpr (hne i)
  have hsum_d_le : ∑ i : Fin I, d i ≤ S_pts := Finset.sum_le_sum fun i _ ↦ hd_le_len i
  set step1Cost : ℕ := ∑ i : Fin I, ((diffs i).length * n + gramSchmidtOpCount n (diffs i))
  have hstep1_le : step1Cost ≤ 5 * NS := by
    have hmul : 5 * NS = ∑ i : Fin I, 5 * (n + 1) ^ 2 * (pts i).length := by
      dsimp only [NS, S_pts]; rw [← Finset.mul_sum]; ring
    rw [hmul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have h1 : (diffs i).length * n ≤ (n + 1) ^ 2 * (pts i).length := by
      calc
        (diffs i).length * n ≤ (pts i).length * (n + 1) ^ 2 :=
          Nat.mul_le_mul (hdiffs_len i) (by nlinarith)
        _ = (n + 1) ^ 2 * (pts i).length := Nat.mul_comm _ _
    have h2 : gramSchmidtOpCount n (diffs i) ≤ 4 * (n + 1) ^ 2 * (pts i).length :=
      (gramSchmidtOpCount_le_sq (diffs i)).trans (Nat.mul_le_mul_left _ (hdiffs_len i))
    linarith
  have hstep2_le : (step2WithCost B).2 ≤ 4 * NS := by
    dsimp only [step2WithCost]
    let rowCost : Fin I → ℕ := fun i ↦ ∑ j ∈ Finset.univ.erase i, d i * d j * (2 * n + 1)
    let rowPass : Fin I → Bool := fun i ↦
      (List.finRange I).all fun j ↦
        if i = j then true else (B i).all fun e₁ ↦ (B j).all fun e₂ ↦ decide (⟪e₁, e₂⟫ = 0)
    have hrowCost_le : ∀ i : Fin I, rowCost i ≤ d i * (S_pts * (2 * n + 1)) := by
      intro i
      calc
        rowCost i ≤ ∑ j : Fin I, d i * d j * (2 * n + 1) :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
        _ = d i * ((∑ j : Fin I, d j) * (2 * n + 1)) := by
          simp only [Nat.mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
        _ ≤ d i * (S_pts * (2 * n + 1)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hsum_d_le)
    obtain ⟨passed, hsub, hpass, hcost⟩ :=
      allWithCost_exists_passed (List.finRange I) rowCost rowPass
    have hortho_passed : ∀ i ∈ passed, ∀ j ∈ passed, i ≠ j →
        ∀ e₁ ∈ B i, ∀ e₂ ∈ B j, ⟪e₁, e₂⟫ = 0 := by
      intro i hi j _ hij e₁ he₁ e₂ he₂
      have hj_all := List.all_eq_true.mp (hpass i hi) j (List.mem_finRange j)
      simp only [hij, ↓reduceIte] at hj_all
      exact decide_eq_true_eq.mp
        (List.all_eq_true.mp (List.all_eq_true.mp hj_all e₁ he₁) e₂ he₂)
    have hpassed_d_le : (passed.map d).sum ≤ n :=
      sum_passed_lengths_le B honB ((List.nodup_finRange I).sublist hsub) hortho_passed
    have hpassed_cost :
        (passed.map rowCost).sum ≤ (passed.map d).sum * (S_pts * (2 * n + 1)) :=
      list_sum_map_le_mul passed rowCost d (S_pts * (2 * n + 1)) fun i _ ↦ hrowCost_le i
    have hp1 : (passed.map rowCost).sum ≤ n * (S_pts * (2 * n + 1)) :=
      hpassed_cost.trans (Nat.mul_le_mul_right _ hpassed_d_le)
    have hmid : (allWithCost (List.finRange I) rowCost rowPass).2 ≤
        2 * n * (S_pts * (2 * n + 1)) := by
      rcases hcost with heq | ⟨xfail, _, heq⟩
      · rw [heq]
        calc
          (passed.map rowCost).sum ≤ n * (S_pts * (2 * n + 1)) := hp1
          _ ≤ 2 * n * (S_pts * (2 * n + 1)) := Nat.mul_le_mul_right _ (by omega)
      · rw [heq]
        have hxf : rowCost xfail ≤ n * (S_pts * (2 * n + 1)) :=
          (hrowCost_le xfail).trans (Nat.mul_le_mul_right _ (hd_le_n xfail))
        calc
          (passed.map rowCost).sum + rowCost xfail ≤
              n * (S_pts * (2 * n + 1)) + n * (S_pts * (2 * n + 1)) := Nat.add_le_add hp1 hxf
          _ = 2 * n * (S_pts * (2 * n + 1)) := by ring
    calc
      (allWithCost (List.finRange I) rowCost rowPass).2 ≤ (2 * n * (2 * n + 1)) * S_pts :=
        hmid.trans (le_of_eq (by ring))
      _ ≤ (4 * (n + 1) ^ 2) * S_pts := Nat.mul_le_mul_right S_pts (by nlinarith)
      _ = 4 * NS := by dsimp only [NS]; ring
  have hstep3_le : step3OpCount hI n pts d ≤ 4 * NS + 6 * NI := by
    dsimp only [step3OpCount]
    split_ifs with hI2
    · have hsum3 :
          ∑ i : Fin I, (2 * n + 4 * d i * n + (3 * n + 1) + (pts i).length * (3 * n + 2)) ≤
            4 * NS := by
        have hmul : 4 * NS = ∑ i : Fin I, 4 * (n + 1) ^ 2 * (pts i).length := by
          dsimp only [NS, S_pts]; rw [← Finset.mul_sum]; ring
        rw [hmul]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have h2 : 2 * n + 4 * n ^ 2 + (3 * n + 1) + (3 * n + 2) ≤ 4 * (n + 1) ^ 2 := by nlinarith
        have h3 : 2 * n + 4 * d i * n + (3 * n + 1) + (pts i).length * (3 * n + 2) ≤
            (pts i).length * (2 * n + 4 * n ^ 2 + (3 * n + 1) + (3 * n + 2)) := by
          nlinarith [hd_le_n i, hpts_pos i]
        exact h3.trans ((Nat.mul_le_mul_left _ h2).trans (le_of_eq (Nat.mul_comm _ _)))
      omega
    · set i0 : Fin I := ⟨0, hI⟩
      have hi0_le : (pts i0).length ≤ S_pts := Finset.single_le_sum (f := fun j ↦ (pts j).length)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i0)
      have hI2_pos : 1 ≤ I ^ 2 := Nat.succ_le_of_lt (by positivity)
      have hp1 : d i0 * (2 * n + 2 * d i0 + 3) + (n + 2 * d i0 * n) + (3 * n + 2) ≤ 6 * NI := by
        calc
          d i0 * (2 * n + 2 * d i0 + 3) + (n + 2 * d i0 * n) + (3 * n + 2) ≤
              6 * (n + 1) ^ 2 := by nlinarith [hd_le_n i0]
          _ ≤ 6 * (n + 1) ^ 2 * I ^ 2 := Nat.le_mul_of_pos_right _ hI2_pos
          _ = 6 * NI := by dsimp only [NI]; ring
      have hp2 : (pts i0).length * (3 * n + 2) ≤ 4 * NS :=
        (Nat.mul_le_mul hi0_le (show 3 * n + 2 ≤ 4 * (n + 1) ^ 2 by nlinarith)).trans
          (le_of_eq (by dsimp only [NS]; ring))
      omega
  set c := step3Centers y0 pivots
  set centerDiffs := (List.finRange I).map fun j ↦ c ⟨0, hI⟩ - c j
  set Btilde := gramSchmidtOrthonormal centerDiffs
  set step4Cost := I * n + gramSchmidtOpCount n centerDiffs +
    ∑ i : Fin I, d i * Btilde.length * (2 * n + 1)
  have hstep4_le : step4Cost ≤ 2 * NS + 5 * NI := by
    have hgs_cd : gramSchmidtOpCount n centerDiffs ≤ 4 * NI := by
      have h := gramSchmidtOpCount_le_sq centerDiffs
      simp only [centerDiffs, List.length_map, List.length_finRange] at h
      exact h.trans ((Nat.mul_le_mul_left _ hI_le_sq).trans (le_of_eq (by dsimp [NI]; ring)))
    have hdt_le : Btilde.length ≤ n := length_gramSchmidtOrthonormal_le centerDiffs
    have hortho4_le : ∑ i : Fin I, d i * Btilde.length * (2 * n + 1) ≤ 2 * NS := by
      calc
        ∑ i : Fin I, d i * Btilde.length * (2 * n + 1) =
            (∑ i : Fin I, d i) * (Btilde.length * (2 * n + 1)) := by
          simp only [Nat.mul_assoc, ← Finset.sum_mul]
        _ ≤ S_pts * (2 * (n + 1) ^ 2) := Nat.mul_le_mul hsum_d_le (by nlinarith)
        _ = 2 * NS := by dsimp only [NS]; ring
    have hIn_le : I * n ≤ NI :=
      (Nat.mul_le_mul hI_le_sq (show n ≤ (n + 1) ^ 2 by nlinarith)).trans
        (le_of_eq (Nat.mul_comm _ _))
    dsimp only [step4Cost]; omega
  have hstep5_le : I * (I - 1) * (3 * n + 5) ≤ 5 * NI := by
    have hII : I * (I - 1) ≤ I ^ 2 :=
      (Nat.mul_le_mul_left I (Nat.sub_le I 1)).trans (le_of_eq (sq I).symm)
    exact (Nat.mul_le_mul hII (show 3 * n + 5 ≤ 5 * (n + 1) ^ 2 by nlinarith)).trans
      (le_of_eq (by dsimp only [NI]; ring))
  split_ifs <;> omega

/-- Non-asymptotic linear-in-points operation bound: for all `I, n : ℕ` and all finite point-list
families `pts : Fin I → List (EuclideanSpace ℝ (Fin n))`, `verifySpacingOpCount n pts` executes at
most `20 * ((n + 1) ^ 2 * (∑ i, (pts i).length) + (n + 1) ^ 2 * I ^ 2 + 1)` scalar operations. -/
theorem verifySpacingOpCount_le {I : ℕ} (n : ℕ)
    (pts : Fin I → List (EuclideanSpace ℝ (Fin n))) :
    verifySpacingOpCount n pts ≤
      20 * ((n + 1) ^ 2 * (∑ i, (pts i).length) + (n + 1) ^ 2 * I ^ 2 + 1) := by
  have hI_le_sq : I ≤ I ^ 2 := by nlinarith
  have hn1_pos : 1 ≤ (n + 1) ^ 2 := Nat.succ_le_of_lt (by positivity)
  have hguard_le :
      (allWithCost (List.finRange I) (fun _ ↦ 1) (fun i ↦ !(pts i).isEmpty)).2 ≤ I := by
    simpa using allWithCost_snd_le_sum (List.finRange I) (fun _ ↦ 1) (fun i ↦ !(pts i).isEmpty)
  have hguard_bound :
      1 + (allWithCost (List.finRange I) (fun _ ↦ 1) (fun i ↦ !(pts i).isEmpty)).2 ≤
        (n + 1) ^ 2 * I ^ 2 + 1 := by
    calc
      1 + (allWithCost (List.finRange I) (fun _ ↦ 1) (fun i ↦ !(pts i).isEmpty)).2 ≤ 1 + I :=
        Nat.add_le_add_left hguard_le 1
      _ ≤ 1 + 1 * I ^ 2 := by omega
      _ ≤ 1 + (n + 1) ^ 2 * I ^ 2 :=
        Nat.add_le_add_left (Nat.mul_le_mul_right (I ^ 2) hn1_pos) 1
      _ = (n + 1) ^ 2 * I ^ 2 + 1 := Nat.add_comm _ _
  dsimp only [verifySpacingOpCount]
  split_ifs with hI0 hne_bool
  · omega
  · omega
  · have hcore := verifySpacingCoreCost_le (Nat.pos_of_ne_zero hI0) n pts
      (nonEmptyGuard_false_iff pts hne_bool)
    omega

/-- Non-asymptotic linear-in-points operation bound on `Finset` families: for all `I, n : ℕ` and
all `Y : Fin I → Finset (EuclideanSpace ℝ (Fin n))`, running `verifySpacingFinsets Y` takes at
most `20 * ((n + 1) ^ 2 * (∑ i, #(Y i)) + (n + 1) ^ 2 * I ^ 2 + 1)` scalar operations. -/
theorem verifySpacingOpCount_finsets_le {I : ℕ} (n : ℕ)
    (Y : Fin I → Finset (EuclideanSpace ℝ (Fin n))) :
    verifySpacingOpCount n (fun i ↦ (Y i).toList) ≤
      20 * ((n + 1) ^ 2 * (∑ i, #(Y i)) + (n + 1) ^ 2 * I ^ 2 + 1) := by
  simpa [Finset.length_toList] using verifySpacingOpCount_le n (fun i ↦ (Y i).toList)

/-- Homogeneous $O(n^2 \#(\mathcal{Y}) + n^2 I^2)$ operation bound on nonempty point-list families
in positive ambient dimension (`1 ≤ n`, `1 ≤ I`). -/
theorem verifySpacingOpCount_le_of_pos {I : ℕ} (n : ℕ) (hn : 1 ≤ n) (hI : 1 ≤ I)
    (pts : Fin I → List (EuclideanSpace ℝ (Fin n))) :
    verifySpacingOpCount n pts ≤
      100 * (n ^ 2 * (∑ i, (pts i).length) + n ^ 2 * I ^ 2) := by
  have hbase := verifySpacingOpCount_le n pts
  have hn_sq : (n + 1) ^ 2 ≤ 4 * n ^ 2 := by nlinarith
  have hmul1 : (n + 1) ^ 2 * (∑ i, (pts i).length) ≤ 4 * (n ^ 2 * ∑ i, (pts i).length) :=
    (Nat.mul_le_mul_right _ hn_sq).trans (le_of_eq (by ring))
  have hmul2 : (n + 1) ^ 2 * I ^ 2 ≤ 4 * (n ^ 2 * I ^ 2) :=
    (Nat.mul_le_mul_right _ hn_sq).trans (le_of_eq (by ring))
  have h1_le : 1 ≤ n ^ 2 * I ^ 2 := by
    simpa using Nat.mul_le_mul (show 1 ≤ n ^ 2 by nlinarith) (show 1 ≤ I ^ 2 by nlinarith)
  omega

/-- Homogeneous $O(n^2 \#(\mathcal{Y}) + n^2 I^2)$ operation bound on `Finset` families with
`1 ≤ n` and `1 ≤ I` (including all families with nonempty classes `∀ i, 1 ≤ #(Y i)`). -/
theorem verifySpacingOpCount_finsets_le_of_pos {I : ℕ} (n : ℕ) (hn : 1 ≤ n) (hI : 1 ≤ I)
    (Y : Fin I → Finset (EuclideanSpace ℝ (Fin n))) :
    verifySpacingOpCount n (fun i ↦ (Y i).toList) ≤
      100 * (n ^ 2 * (∑ i, #(Y i)) + n ^ 2 * I ^ 2) := by
  simpa [Finset.length_toList] using
    verifySpacingOpCount_le_of_pos n hn hI (fun i ↦ (Y i).toList)

/-- Asymptotic `IsBigO` formulation of the linear-in-points runtime bound across all inputs
`(I, n, pts)` with `1 ≤ I` and `1 ≤ n`. -/
theorem verifySpacingOpCount_isBigO :
    (fun p : {q : Σ I : ℕ, Σ n : ℕ, Fin I → List (EuclideanSpace ℝ (Fin n)) //
        1 ≤ q.1 ∧ 1 ≤ q.2.1} ↦
      (verifySpacingOpCount p.1.2.1 p.1.2.2 : ℝ)) =O[⊤]
    (fun p ↦
      ((p.1.2.1 ^ 2 * (∑ i, (p.1.2.2 i).length) + p.1.2.1 ^ 2 * p.1.1 ^ 2 : ℕ) : ℝ)) := by
  rw [Asymptotics.isBigO_top]
  refine ⟨100, fun p ↦ ?_⟩
  rw [Real.norm_natCast, Real.norm_natCast]
  exact_mod_cast verifySpacingOpCount_le_of_pos p.1.2.1 p.2.2 p.2.1 p.1.2.2

/-! ### Concrete Positive and Negative Benchmark Checks -/

/-- Finite point-list representation of the three-class equilateral triangle spacing in `ℝ^2`. -/
def benchmarkEquilateralTriangleLists : Fin 3 → List (EuclideanSpace ℝ (Fin 2)) :=
  ![[!₂[(0 : ℝ), 0]], [!₂[(1 : ℝ), 0]], [!₂[(1 / 2 : ℝ), Real.sqrt 3 / 2]]]

/-- Finite point-list representation of the two-class unit-side rhombus spacing in `ℝ^2`. -/
def benchmarkRhombusLists : Fin 2 → List (EuclideanSpace ℝ (Fin 2)) :=
  ![[!₂[(3 / 5 : ℝ), 0], !₂[(-3 / 5 : ℝ), 0]],
    [!₂[(0 : ℝ), 4 / 5], !₂[(0 : ℝ), -4 / 5]]]

/-- Finite point-list representation of a non-degenerate single-class (`I = 1`, `d₀ = 2`) spacing
of three points on the unit circle in `ℝ^2`. -/
def benchmarkSingleClassCircleLists : Fin 1 → List (EuclideanSpace ℝ (Fin 2)) :=
  ![[!₂[(1 : ℝ), 0], !₂[(-1 : ℝ), 0], !₂[(0 : ℝ), 1]]]

/-- Finite point-list configuration of two singleton classes at distance `2 ≠ 1` in `ℝ^2`. -/
def benchmarkNonEquidistantLists : Fin 2 → List (EuclideanSpace ℝ (Fin 2)) :=
  ![[!₂[(0 : ℝ), 0]], [!₂[(2 : ℝ), 0]]]

/-- `verifySpacingLists` returns `true` on the equilateral triangle spacing in `ℝ^2`. -/
@[simp]
theorem verifySpacingLists_benchmarkEquilateralTriangle :
    verifySpacingLists benchmarkEquilateralTriangleLists = true := by
  rw [verifySpacingLists_eq_true_iff]
  refine IsEquidistantSpacing.of_two_le (by decide)
    (fun i ↦ by fin_cases i <;> exact ⟨_, List.mem_cons_self⟩) ?_
  intro i j hij x hx y hy
  have hsq : ‖x - y‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
    all_goals
      change x ∈ [_] at hx; change y ∈ [_] at hy
      rw [List.mem_singleton.mp hx, List.mem_singleton.mp hy]
      simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  nlinarith [norm_nonneg (x - y)]

/-- `verifySpacingLists` returns `true` on the unit-side rhombus spacing in `ℝ^2`. -/
@[simp]
theorem verifySpacingLists_benchmarkRhombus :
    verifySpacingLists benchmarkRhombusLists = true := by
  rw [verifySpacingLists_eq_true_iff]
  refine IsEquidistantSpacing.of_two_le (by decide)
    (fun i ↦ by fin_cases i <;> exact ⟨_, List.mem_cons_self⟩) ?_
  intro i j hij x hx y hy
  have hsq : ‖x - y‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
    all_goals
      change x ∈ [_, _] at hx; change y ∈ [_, _] at hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> norm_num
  nlinarith [norm_nonneg (x - y)]

/-- Concrete discrepancy check: while `benchmarkRhombusLists` is a valid equidistant spacing
accepted by `verifySpacingLists`, the unfiltered pairwise subspace-orthogonality loop without
`i ≠ j` rejects it with `false`. -/
theorem step2UnfilteredCheck_benchmarkRhombus_eq_false :
    step2UnfilteredCheck benchmarkRhombusLists = false := by
  refine step2_unfiltered_self_pair_false benchmarkRhombusLists 0 ?_
  rw [length_gramSchmidtOrthonormal_eq_finrank]
  let u : EuclideanSpace ℝ (Fin 2) := !₂[(-3 / 5 : ℝ), 0] - !₂[(3 / 5 : ℝ), 0]
  have hu_ne : u ≠ 0 := fun h0 ↦ by
    have hval : u 0 = (0 : EuclideanSpace ℝ (Fin 2)) 0 := congrArg (fun v ↦ v 0) h0
    norm_num [u] at hval
  have hu_mem : u ∈ Submodule.span ℝ
      {v | v ∈ (benchmarkRhombusLists 0).tail.map
        fun y ↦ y - (benchmarkRhombusLists 0).headD 0} := by
    refine Submodule.subset_span ?_
    change u ∈ (benchmarkRhombusLists 0).tail.map fun y ↦ y - (benchmarkRhombusLists 0).headD 0
    simp [benchmarkRhombusLists, u]
  by_contra h0
  have hbot : Submodule.span ℝ {v | v ∈ (benchmarkRhombusLists 0).tail.map
      fun y ↦ y - (benchmarkRhombusLists 0).headD 0} = ⊥ :=
    Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero (not_lt.mp h0))
  rw [hbot, Submodule.mem_bot] at hu_mem
  exact hu_ne hu_mem

/-- `verifySpacingLists` returns `true` on the single-class (`I = 1`) three-point unit-circle
configuration in `ℝ^2`. -/
@[simp]
theorem verifySpacingLists_benchmarkSingleClassCircle :
    verifySpacingLists benchmarkSingleClassCircleLists = true := by
  rw [verifySpacingLists_eq_true_iff]
  refine IsEquidistantSpacing.of_eq_one rfl
    (fun i ↦ by fin_cases i; exact ⟨!₂[(1 : ℝ), 0], List.mem_cons_self⟩)
    0 1 zero_le_one le_rfl ?_
  intro i y hy; fin_cases i
  change y ∈ [_, _, _] at hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  rw [sub_zero]
  have hsq : ‖y‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    rcases hy with rfl | rfl | rfl <;> norm_num
  nlinarith [norm_nonneg y]

/-- `verifySpacingLists` returns `false` on the non-equidistant two-point configuration at
distance `2` in `ℝ^2`. -/
@[simp]
theorem verifySpacingLists_benchmarkNonEquidistant :
    verifySpacingLists benchmarkNonEquidistantLists = false := by
  rw [Bool.eq_false_iff, ne_eq, verifySpacingLists_eq_true_iff]
  intro hY
  have hdist := hY.2.2.1 (by decide) 0 1 (by decide)
    !₂[(0 : ℝ), 0] (by simp [benchmarkNonEquidistantLists])
    !₂[(2 : ℝ), 0] (by simp [benchmarkNonEquidistantLists])
  have hsq : ‖!₂[(0 : ℝ), 0] - !₂[(2 : ℝ), 0]‖ ^ 2 = 4 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; norm_num
  rw [hdist] at hsq; norm_num at hsq

end Papers.arxiv_2602_18440
