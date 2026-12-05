module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javier Pena, Elias Wirth, "Calculus of the
   Facial Distance", arXiv:2608.28971, https://arxiv.org/abs/2608.28971. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.RandomMatrix.BilinearTensor
public import Mathlib.Analysis.Convex.Birkhoff
public import Mathlib.Analysis.Matrix.Normed
public import Papers.arxiv_2608_28971.Facets

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.GroupTheory.Perm.Fin

/-!
# Facial Distance and Diameter of the Birkhoff Polytope

Concrete facet classification, sparsity-based facial-distance lower bound, exact Frobenius
diameter, and ratio lower bound for the $n \times n$ Birkhoff polytope
`doublyStochastic ℝ (Fin n)` under the Frobenius norm:

- **Birkhoff polytopality and facets**: polytopality of `doublyStochastic ℝ (Fin n)`, nontriviality
  for $n \ge 2$, complete facet classification (`birkhoffFacet` for $n \ge 3$), unit dual entry
  functionals `entryDual` with unit exposing gaps and exact sum norm $\sqrt{|S|}$.
- **Facial distance, diameter, and ratio bounds**: sparsity lower bound via `birkhoffZeroEntries`,
  facial distance bound $1 / \sqrt{n^2 - 1} \le \Phi(\mathcal{B}_n)$ ($n \ge 3$), exact
  Frobenius diameter $\sqrt{2 n}$ ($n \ge 2$), and ratio bound
  $1 / (n \sqrt{2 n}) \le \Phi(\mathcal{B}_n) / \mathrm{diam}(\mathcal{B}_n)$ ($n \ge 3$).

## Main declarations

- `Papers.arxiv_2608_28971.isPolytope_doublyStochastic`,
  `Papers.arxiv_2608_28971.nontrivial_doublyStochastic`,
  `Papers.arxiv_2608_28971.birkhoffFacet`,
  `Papers.arxiv_2608_28971.isFacet_birkhoffFacet`,
  `Papers.arxiv_2608_28971.exists_eq_birkhoffFacet_of_isFacet`,
  `Papers.arxiv_2608_28971.entryDual`,
  `Papers.arxiv_2608_28971.isFacetExposingDir_and_exposingGap_birkhoffFacet`,
  `Papers.arxiv_2608_28971.birkhoffZeroEntries`,
  `Papers.arxiv_2608_28971.one_div_sqrt_birkhoffZeroEntries_le_setDist_affineSpan`,
  `Papers.arxiv_2608_28971.one_div_sqrt_sq_sub_one_le_facialDist_doublyStochastic`,
  `Papers.arxiv_2608_28971.diam_doublyStochastic`,
  `Papers.arxiv_2608_28971.one_div_mul_sqrt_two_mul_le_facialDist_div_diam_doublyStochastic`:
  Birkhoff polytope facet classification, sparsity lower bound, Frobenius diameter, and ratio
  bound.

## Source correspondence

`arxiv.tex` (`arXiv:2608.28971v1`, formalized under standard Lean
axioms):
- Section 6, Example 6.4 (, lines 541–569) and Section 7 (line 615):
  `isPolytope_doublyStochastic`, `birkhoffFacet`, `isFacet_birkhoffFacet`,
  `exists_eq_birkhoffFacet_of_isFacet`, `entryDual`,
  `isFacetExposingDir_and_exposingGap_birkhoffFacet`, `birkhoffZeroEntries`,
  `one_div_sqrt_birkhoffZeroEntries_le_setDist_affineSpan`,
  `one_div_sqrt_sq_sub_one_le_facialDist_doublyStochastic`, `diam_doublyStochastic`,
  `one_div_mul_sqrt_two_mul_le_facialDist_div_diam_doublyStochastic`.

## Formalization Notes

None.
-/

public section

open Set Filter Topology Matrix
open scoped Matrix.Norms.Frobenius

namespace Papers.arxiv_2608_28971

private lemma strict_lt_affineDim_of_face_ssubset {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {C F H : Set E}
    (hC : Convex.IsPolytope C) (hF : Convex.IsFace C F) (hH : Convex.IsFace C H)
    (hFne : F.Nonempty) (hFH : F ⊂ H) :
    Convex.affineDim F < Convex.affineDim H := by
  obtain ⟨K, hKfacet, hFK⟩ := Convex.exists_isFacet_superset (hC.of_isFace hH)
    (hF.mono hH.subset hFH.subset) hFne hFH.ne
  have hle : Convex.affineDim F ≤ Convex.affineDim K := Convex.affineDim_mono hFK
  have hKdim : Convex.affineDim K + 1 = Convex.affineDim H := hKfacet.2.2.2
  omega

/-! ### Example 6.4: Birkhoff polytope under the Frobenius norm -/

section BirkhoffPolytope

noncomputable local instance instLocalFrobeniusDualSeminormedAddCommGroup {n : ℕ} :
    SeminormedAddCommGroup (StrongDual ℝ (Matrix (Fin n) (Fin n) ℝ)) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (E := Matrix (Fin n) (Fin n) ℝ) (F := ℝ)

noncomputable local instance instLocalFrobeniusDualNormedAddCommGroup {n : ℕ} :
    NormedAddCommGroup (StrongDual ℝ (Matrix (Fin n) (Fin n) ℝ)) :=
  ContinuousLinearMap.toNormedAddCommGroup (E := Matrix (Fin n) (Fin n) ℝ) (F := ℝ)

noncomputable local instance instLocalFrobeniusDualNormedSpace {n : ℕ} :
    NormedSpace ℝ (StrongDual ℝ (Matrix (Fin n) (Fin n) ℝ)) :=
  ContinuousLinearMap.toNormedSpace (E := Matrix (Fin n) (Fin n) ℝ) (F := ℝ)

private lemma frobenius_norm_sq_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    ‖A‖ ^ 2 = ∑ i : Fin n, ∑ j : Fin n, (A i j) ^ 2 := by
  have hnorm : ‖A‖ = Real.sqrt (∑ i : Fin n, ∑ j : Fin n, (A i j) ^ 2) := by
    rw [Matrix.frobenius_norm_def, Real.sqrt_eq_rpow]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Real.norm_eq_abs, Real.rpow_two, sq_abs]
  rw [hnorm]
  exact Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _)

/-- For every `n : ℕ`, the Birkhoff polytope `(doublyStochastic ℝ (Fin n) : Set _)` is a convex
polytope. -/
theorem isPolytope_doublyStochastic (n : ℕ) :
    Convex.IsPolytope (doublyStochastic ℝ (Fin n) : Set (Matrix (Fin n) (Fin n) ℝ)) := by
  classical
  refine ⟨Finset.univ.image (fun σ : Equiv.Perm (Fin n) ↦ σ.permMatrix ℝ), ?_⟩
  rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
  have hrange : Set.range (fun σ : Equiv.Perm (Fin n) ↦ σ.permMatrix ℝ) =
      {σ.permMatrix ℝ | σ : Equiv.Perm (Fin n)} := rfl
  rw [hrange, doublyStochastic_eq_convexHull_permMatrix]

/-- When `2 ≤ n`, the Birkhoff polytope `(doublyStochastic ℝ (Fin n) : Set _)` is nontrivial. -/
theorem nontrivial_doublyStochastic {n : ℕ} (hn : 2 ≤ n) :
    (doublyStochastic ℝ (Fin n) : Set (Matrix (Fin n) (Fin n) ℝ)).Nontrivial := by
  let σ₀ : Equiv.Perm (Fin n) := 1; let σ₁ : Equiv.Perm (Fin n) := finRotate n
  refine ⟨σ₀.permMatrix ℝ, permMatrix_mem_doublyStochastic,
    σ₁.permMatrix ℝ, permMatrix_mem_doublyStochastic, fun h ↦ ?_⟩
  have h00 := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M ⟨0, by omega⟩ ⟨0, by omega⟩) h
  have hrot : σ₁ ⟨0, by omega⟩ = ⟨1, by omega⟩ := by
    change finRotate n ⟨0, by omega⟩ = ⟨1, by omega⟩
    rw [finRotate_apply]; ext
    simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < n)]
  have hne : (⟨1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ := fun heq ↦ by
    have : (1 : ℕ) = 0 := Fin.ext_iff.mp heq; omega
  simp [σ₀, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, hrot, hne] at h00

/-- The coordinate zero-section facet `birkhoffFacet n i j = {X ∈ B_n | X i j = 0}` of the
Birkhoff polytope. -/
@[expose] def birkhoffFacet (n : ℕ) (i j : Fin n) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  {X ∈ (doublyStochastic ℝ (Fin n) : Set (Matrix (Fin n) (Fin n) ℝ)) | X i j = 0}

theorem birkhoffFacet_def (n : ℕ) (i j : Fin n) :
    birkhoffFacet n i j =
      {X ∈ (doublyStochastic ℝ (Fin n) : Set (Matrix (Fin n) (Fin n) ℝ)) | X i j = 0} := rfl

@[simp, grind =]
theorem mem_birkhoffFacet_iff {n : ℕ} {i j : Fin n} {X : Matrix (Fin n) (Fin n) ℝ} :
    X ∈ birkhoffFacet n i j ↔
      X ∈ (doublyStochastic ℝ (Fin n) : Set (Matrix (Fin n) (Fin n) ℝ)) ∧ X i j = 0 := Iff.rfl

/-- The unit dual coordinate functional `X ↦ X i j` on `Matrix (Fin n) (Fin n) ℝ` under the
Frobenius norm. -/
@[expose] noncomputable def entryDual {n : ℕ} (i j : Fin n) :
    StrongDual ℝ (Matrix (Fin n) (Fin n) ℝ) :=
  let L : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun X ↦ X i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  L.mkContinuous 1 (fun X ↦ by
    have h := Matrix.norm_apply_le_frobenius_norm X i j
    change |L X| ≤ 1 * ‖X‖
    rw [one_mul]; exact h)

@[simp]
theorem entryDual_apply {n : ℕ} (i j : Fin n) (X : Matrix (Fin n) (Fin n) ℝ) :
    entryDual i j X = X i j := rfl

/-- For any finite subset `S : Finset (Fin n × Fin n)` of matrix positions, the Frobenius dual
norm of `∑ p ∈ S, entryDual p.1 p.2` equals `Real.sqrt S.card`. -/
theorem norm_sum_entryDual {n : ℕ} (S : Finset (Fin n × Fin n)) :
    ‖∑ p ∈ S, entryDual p.1 p.2‖ = Real.sqrt S.card := by
  let f : StrongDual ℝ (Matrix (Fin n) (Fin n) ℝ) := ∑ p ∈ S, entryDual p.1 p.2
  change ‖f‖ = Real.sqrt S.card
  have hf_apply (X : Matrix (Fin n) (Fin n) ℝ) : f X = ∑ p ∈ S, X p.1 p.2 := by
    change (∑ p ∈ S, entryDual p.1 p.2) X = _
    rw [FunLike.coe_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun p _ ↦ rfl
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound f (Real.sqrt_nonneg S.card) fun X ↦ ?_
    change |f X| ≤ Real.sqrt S.card * ‖X‖
    rw [hf_apply X, ← Real.sqrt_sq (abs_nonneg _), ← Real.sqrt_sq (norm_nonneg X),
      ← Real.sqrt_mul (Nat.cast_nonneg S.card)]
    refine Real.sqrt_le_sqrt ?_
    rw [sq_abs, frobenius_norm_sq_eq X]
    have hcs := sq_sum_le_card_mul_sum_sq (s := S) (f := fun p ↦ X p.1 p.2)
    refine hcs.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg S.card))
    calc ∑ p ∈ S, (X p.1 p.2) ^ 2
        ≤ ∑ p : Fin n × Fin n, (X p.1 p.2) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun _ _ _ ↦ sq_nonneg _
      _ = ∑ i : Fin n, ∑ j : Fin n, (X i j) ^ 2 := Fintype.sum_prod_type _
  · rcases S.eq_empty_or_nonempty with rfl | hSne
    · simp only [Finset.card_empty, Nat.cast_zero, Real.sqrt_zero]
      exact norm_nonneg f
    · let E_S : Matrix (Fin n) (Fin n) ℝ := Matrix.of (fun i j ↦ if (i, j) ∈ S then 1 else 0)
      have hE_norm : ‖E_S‖ = Real.sqrt S.card := by
        rw [← Real.sqrt_sq (norm_nonneg E_S), frobenius_norm_sq_eq E_S]; congr 1
        have hterm (p : Fin n × Fin n) : (E_S p.1 p.2) ^ 2 = if p ∈ S then (1 : ℝ) else 0 := by
          dsimp [E_S]; split_ifs <;> norm_num
        calc ∑ i : Fin n, ∑ j : Fin n, (E_S i j) ^ 2
            = ∑ p : Fin n × Fin n, (E_S p.1 p.2) ^ 2 :=
                (Fintype.sum_prod_type (fun p : Fin n × Fin n ↦ (E_S p.1 p.2) ^ 2)).symm
          _ = ∑ p : Fin n × Fin n, (if p ∈ S then (1 : ℝ) else 0) :=
              Finset.sum_congr rfl fun p _ ↦ hterm p
          _ = S.card := by simp
      have hE_val : f E_S = S.card := by
        rw [hf_apply E_S]
        calc ∑ p ∈ S, E_S p.1 p.2
            = ∑ p ∈ S, (1 : ℝ) := Finset.sum_congr rfl fun p hp ↦ by simp [E_S, hp]
          _ = S.card := by simp
      have hpos : 0 < Real.sqrt S.card := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hSne.card_pos)
      have hle : (S.card : ℝ) ≤ ‖f‖ * Real.sqrt S.card := by
        have h := ContinuousLinearMap.le_opNorm f E_S
        have h' : |f E_S| ≤ ‖f‖ * ‖E_S‖ := h
        rw [hE_val, abs_of_nonneg (Nat.cast_nonneg S.card), hE_norm] at h'
        exact h'
      have hsq : Real.sqrt S.card * Real.sqrt S.card = S.card :=
        Real.mul_self_sqrt (Nat.cast_nonneg S.card)
      nlinarith

@[simp]
theorem norm_entryDual {n : ℕ} (i j : Fin n) : ‖entryDual i j‖ = 1 := by
  have h := norm_sum_entryDual ({(i, j)} : Finset (Fin n × Fin n))
  simpa using h

private lemma exists_two_ne_fin {n : ℕ} (hn : 3 ≤ n) (a : Fin n) :
    ∃ b c : Fin n, b ≠ a ∧ c ≠ a ∧ b ≠ c := by
  have hb_ne : (Finset.univ.erase a).Nonempty := Finset.card_pos.mp
    (by rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_fin]; omega)
  obtain ⟨b, hb⟩ := hb_ne
  have hc_ne : ((Finset.univ.erase a).erase b).Nonempty := Finset.card_pos.mp
    (by rw [Finset.card_erase_of_mem hb, Finset.card_erase_of_mem (Finset.mem_univ a),
          Finset.card_fin]; omega)
  obtain ⟨c, hc⟩ := hc_ne
  obtain ⟨hcb, hca⟩ := Finset.mem_erase.mp hc
  exact ⟨b, c, (Finset.mem_erase.mp hb).1, (Finset.mem_erase.mp hca).1, hcb.symm⟩

private lemma exists_perm_map_triple {n : ℕ} {i₀ i₁ i₂ j₀ j₁ j₂ : Fin n}
    (hi01 : i₀ ≠ i₁) (hi02 : i₀ ≠ i₂) (hi12 : i₁ ≠ i₂)
    (hj01 : j₀ ≠ j₁) (hj02 : j₀ ≠ j₂) (hj12 : j₁ ≠ j₂) :
    ∃ τ : Equiv.Perm (Fin n), τ i₀ = j₀ ∧ τ i₁ = j₁ ∧ τ i₂ = j₂ := by
  let τ₀ : Equiv.Perm (Fin n) := Equiv.swap i₀ j₀
  have hτ₀_0 : τ₀ i₀ = j₀ := Equiv.swap_apply_left i₀ j₀
  have hτ₀_1ne : τ₀ i₁ ≠ j₀ := by rw [← hτ₀_0]; exact fun h ↦ hi01 (τ₀.injective h).symm
  let τ₁ : Equiv.Perm (Fin n) := Equiv.swap (τ₀ i₁) j₁ * τ₀
  have hτ₁_0 : τ₁ i₀ = j₀ := by
    rw [Equiv.Perm.mul_apply, hτ₀_0, Equiv.swap_apply_of_ne_of_ne hτ₀_1ne.symm hj01]
  have hτ₁_1 : τ₁ i₁ = j₁ := by rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
  have hτ₁_2ne0 : τ₁ i₂ ≠ j₀ := by rw [← hτ₁_0]; exact fun h ↦ hi02 (τ₁.injective h).symm
  have hτ₁_2ne1 : τ₁ i₂ ≠ j₁ := by rw [← hτ₁_1]; exact fun h ↦ hi12 (τ₁.injective h).symm
  let τ₂ : Equiv.Perm (Fin n) := Equiv.swap (τ₁ i₂) j₂ * τ₁
  refine ⟨τ₂, ?_, ?_, ?_⟩
  · rw [Equiv.Perm.mul_apply, hτ₁_0, Equiv.swap_apply_of_ne_of_ne hτ₁_2ne0.symm hj02]
  · rw [Equiv.Perm.mul_apply, hτ₁_1, Equiv.swap_apply_of_ne_of_ne hτ₁_2ne1.symm hj12]
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]

private lemma doublyStochastic_eq_affineSpan_inter_nonneg (n : ℕ) :
    (doublyStochastic ℝ (Fin n) : Set (Matrix (Fin n) (Fin n) ℝ)) =
      {X : Matrix (Fin n) (Fin n) ℝ |
        X ∈ affineSpan ℝ (doublyStochastic ℝ (Fin n) : Set (Matrix (Fin n) (Fin n) ℝ)) ∧
          ∀ i j : Fin n, 0 ≤ X i j} := by
  let P : Set (Matrix (Fin n) (Fin n) ℝ) := doublyStochastic ℝ (Fin n)
  refine Subset.antisymm (fun X hX ↦ ⟨subset_affineSpan ℝ P hX, fun i j ↦ hX.1 i j⟩) ?_
  rintro X ⟨hxA, hxnn⟩
  rw [SetLike.mem_coe, mem_doublyStochastic_iff_sum]
  refine ⟨hxnn, fun i ↦ ?_, fun j ↦ ?_⟩
  · let rowSumL : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] ℝ :=
      { toFun := fun M ↦ ∑ j : Fin n, M i j
        map_add' := fun _ _ ↦ Finset.sum_add_distrib
        map_smul' := fun c A ↦ by simp [Finset.mul_sum] }
    exact AffineMap.eqOn_affineSpan (f := rowSumL.toAffineMap) (g := AffineMap.const ℝ _ 1)
      (fun M hM ↦ sum_row_of_mem_doublyStochastic hM i) hxA
  · let colSumL : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] ℝ :=
      { toFun := fun M ↦ ∑ i : Fin n, M i j
        map_add' := fun _ _ ↦ Finset.sum_add_distrib
        map_smul' := fun c A ↦ by simp [Finset.mul_sum] }
    exact AffineMap.eqOn_affineSpan (f := colSumL.toAffineMap) (g := AffineMap.const ℝ _ 1)
      (fun M hM ↦ sum_col_of_mem_doublyStochastic hM j) hxA

/-- Every coordinate zero-section `birkhoffFacet n i₀ j₀` of the Birkhoff polytope is a facet
when `3 ≤ n`. -/
theorem isFacet_birkhoffFacet {n : ℕ} (hn : 3 ≤ n) (i₀ j₀ : Fin n) :
    Convex.IsFacet (doublyStochastic ℝ (Fin n) : Set (Matrix (Fin n) (Fin n) ℝ))
      (birkhoffFacet n i₀ j₀) := by
  classical
  let P : Set (Matrix (Fin n) (Fin n) ℝ) := doublyStochastic ℝ (Fin n)
  let F : Set (Matrix (Fin n) (Fin n) ℝ) := birkhoffFacet n i₀ j₀
  have hPeq := doublyStochastic_eq_affineSpan_inter_nonneg n
  have hn_pos : (0 : ℝ) < n := by positivity
  let p₀ : Matrix (Fin n) (Fin n) ℝ := Matrix.of (fun _ _ ↦ (n : ℝ)⁻¹)
  have hp₀P : p₀ ∈ P := by
    rw [SetLike.mem_coe, mem_doublyStochastic_iff_sum]
    refine ⟨fun _ _ ↦ inv_nonneg.mpr hn_pos.le, fun _ ↦ ?_, fun _ ↦ ?_⟩ <;>
      simp [p₀, hn_pos.ne']
  have hp₀_pos : ∀ i j : Fin n, 0 < p₀ i j := fun _ _ ↦ inv_pos.mpr hn_pos
  obtain ⟨i₁, i₂, hi10, hi20, hi12⟩ := exists_two_ne_fin hn i₀
  obtain ⟨j₁, j₂, hj10, hj20, hj12⟩ := exists_two_ne_fin hn j₀
  obtain ⟨τ, hτ0, hτ1, hτ2⟩ :=
    exists_perm_map_triple hi10.symm hi20.symm hi12 hj10.symm hj20.symm hj12
  let σ₀ : Equiv.Perm (Fin n) := τ
  let σ₁ : Equiv.Perm (Fin n) := Equiv.swap j₀ j₁ * τ
  let σ₂ : Equiv.Perm (Fin n) := Equiv.swap j₀ j₂ * τ
  let σ₃ : Equiv.Perm (Fin n) := Equiv.swap j₀ j₁ * Equiv.swap j₁ j₂ * τ
  let M₀ := σ₀.permMatrix ℝ; let M₁ := σ₁.permMatrix ℝ
  let M₂ := σ₂.permMatrix ℝ; let M₃ := σ₃.permMatrix ℝ
  let Z : Matrix (Fin n) (Fin n) ℝ := (1 / 2 : ℝ) • (M₁ + M₂ + M₃ - M₀)
  have hZ_aff : Z ∈ affineSpan ℝ P := by
    have hZ_eq : Z = ((1 / 2 : ℝ) • (M₁ - M₀) + (1 / 2 : ℝ) • (M₂ - M₀) +
        (1 / 2 : ℝ) • (M₃ - M₀)) +ᵥ M₀ := by
      rw [vadd_eq_add]; ext i j; simp [Z]; ring
    rw [hZ_eq]
    refine AffineSubspace.vadd_mem_of_mem_direction ?_
      (subset_affineSpan ℝ P permMatrix_mem_doublyStochastic)
    rw [direction_affineSpan]
    refine Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (vsub_mem_vectorSpan ℝ permMatrix_mem_doublyStochastic
        permMatrix_mem_doublyStochastic))
      (Submodule.smul_mem _ _ (vsub_mem_vectorSpan ℝ permMatrix_mem_doublyStochastic
        permMatrix_mem_doublyStochastic)))
      (Submodule.smul_mem _ _ (vsub_mem_vectorSpan ℝ permMatrix_mem_doublyStochastic
        permMatrix_mem_doublyStochastic))
  have hσ₀_0 : σ₀ i₀ = j₀ := hτ0
  have hσ₁_0 : σ₁ i₀ = j₁ := by simp [σ₁, hτ0, Equiv.swap_apply_left]
  have hσ₂_0 : σ₂ i₀ = j₂ := by simp [σ₂, hτ0, Equiv.swap_apply_left]
  have hσ₃_0 : σ₃ i₀ = j₁ := by
    simp only [σ₃, Equiv.Perm.mul_apply, hτ0]
    rw [Equiv.swap_apply_of_ne_of_ne hj10.symm hj20.symm, Equiv.swap_apply_left]
  have hσ₁_2 : σ₁ i₂ = j₂ := by
    simp [σ₁, hτ2, Equiv.swap_apply_of_ne_of_ne hj20 hj12.symm]
  have hσ₂_1 : σ₂ i₁ = j₁ := by
    simp [σ₂, hτ1, Equiv.swap_apply_of_ne_of_ne hj10 hj12]
  have hZ_neg : Z i₀ j₀ < 0 := by
    have hM₀ : M₀ i₀ j₀ = 1 := by simp [M₀, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, hσ₀_0]
    have hM₁ : M₁ i₀ j₀ = 0 := by
      simp [M₁, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, hσ₁_0, hj10]
    have hM₂ : M₂ i₀ j₀ = 0 := by
      simp [M₂, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, hσ₂_0, hj20]
    have hM₃ : M₃ i₀ j₀ = 0 := by
      simp [M₃, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, hσ₃_0, hj10]
    have hval : Z i₀ j₀ = (1 / 2 : ℝ) * (M₁ i₀ j₀ + M₂ i₀ j₀ + M₃ i₀ j₀ - M₀ i₀ j₀) := rfl
    rw [hval, hM₀, hM₁, hM₂, hM₃]; norm_num
  have hZ_nn : ∀ i j : Fin n, (i, j) ≠ (i₀, j₀) → 0 ≤ Z i j := by
    intro i j hij
    have hval : Z i j = (1 / 2 : ℝ) * (M₁ i j + M₂ i j + M₃ i j - M₀ i j) := rfl
    rw [hval]
    have hM_nn (σ : Equiv.Perm (Fin n)) : 0 ≤ σ.permMatrix ℝ i j := by
      simp [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]; split_ifs <;> norm_num
    by_cases hM0 : σ₀ i = j
    · have hi_ne : i ≠ i₀ := fun hi ↦ hij (Prod.ext hi (by simpa [hi, hσ₀_0] using hM0.symm))
      have hM0_val : M₀ i j = 1 := by simp [M₀, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, hM0]
      have hcover : σ₁ i = j ∨ σ₂ i = j := by
        by_cases hi1 : i = i₁
        · right; subst hi1; exact hσ₂_1.trans (hτ1.symm.trans hM0)
        · by_cases hi2 : i = i₂
          · left; subst hi2; exact hσ₁_2.trans (hτ2.symm.trans hM0)
          · left
            have hτne0 : τ i ≠ j₀ := by rw [← hτ0]; exact fun h ↦ hi_ne (τ.injective h)
            have hτne1 : τ i ≠ j₁ := by rw [← hτ1]; exact fun h ↦ hi1 (τ.injective h)
            simpa [σ₁, Equiv.swap_apply_of_ne_of_ne hτne0 hτne1] using hM0
      rcases hcover with h1 | h2
      · have hM1_val : M₁ i j = 1 := by simp [M₁, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, h1]
        linarith [hM_nn σ₂, hM_nn σ₃]
      · have hM2_val : M₂ i j = 1 := by simp [M₂, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, h2]
        linarith [hM_nn σ₁, hM_nn σ₃]
    · have hM0_val : M₀ i j = 0 := by simp [M₀, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, hM0]
      linarith [hM_nn σ₁, hM_nn σ₂, hM_nn σ₃]
  have hdenom : 0 < p₀ i₀ j₀ - Z i₀ j₀ := by linarith [hp₀_pos i₀ j₀]
  let t : ℝ := p₀ i₀ j₀ / (p₀ i₀ j₀ - Z i₀ j₀)
  let Y : Matrix (Fin n) (Fin n) ℝ := AffineMap.lineMap p₀ Z t
  have ht_pos : 0 < t := div_pos (hp₀_pos i₀ j₀) hdenom
  have ht_lt1 : t < 1 := by dsimp [t]; rw [div_lt_one hdenom]; linarith
  have hYA : Y ∈ affineSpan ℝ P := AffineMap.lineMap_mem t (subset_affineSpan ℝ P hp₀P) hZ_aff
  have hY_apply (i j : Fin n) : Y i j = (1 - t) * p₀ i j + t * Z i j := by
    simp [Y, AffineMap.lineMap_apply_module]
  have hY0 : Y i₀ j₀ = 0 := by rw [hY_apply]; dsimp [t]; field_simp; ring
  have hY_pos : ∀ i j : Fin n, (i, j) ≠ (i₀, j₀) → 0 < Y i j := fun i j hij ↦ by
    rw [hY_apply]; linarith [mul_pos (sub_pos.mpr ht_lt1) (hp₀_pos i j),
      mul_nonneg ht_pos.le (hZ_nn i j hij)]
  have hYP : Y ∈ P := by
    change Y ∈ (doublyStochastic ℝ (Fin n) : Set (Matrix (Fin n) (Fin n) ℝ))
    rw [hPeq]; refine ⟨hYA, fun i j ↦ ?_⟩
    by_cases hij : (i, j) = (i₀, j₀)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hij; exact hY0.ge
    · exact (hY_pos i j hij).le
  have hYF : Y ∈ F := ⟨hYP, hY0⟩
  let L : vectorSpan ℝ P →ₗ[ℝ] ℝ :=
    (entryDual i₀ j₀).toLinearMap.domRestrict (vectorSpan ℝ P)
  have hL_ne : L ≠ 0 := fun h0 ↦ by
    have hmem : Z - p₀ ∈ vectorSpan ℝ P := by
      simpa [vsub_eq_sub] using direction_affineSpan ℝ P ▸
        AffineSubspace.vsub_mem_direction hZ_aff (subset_affineSpan ℝ P hp₀P)
    have hev := LinearMap.congr_fun h0 ⟨Z - p₀, hmem⟩
    have hval : (Z - p₀) i₀ j₀ = 0 := hev
    have hsub : Z i₀ j₀ - p₀ i₀ j₀ = 0 := hval
    linarith [hp₀_pos i₀ j₀]
  have hspanF : vectorSpan ℝ F = (LinearMap.ker L).map (vectorSpan ℝ P).subtype := by
    refine le_antisymm ?_ ?_
    · rw [vectorSpan_def, Submodule.span_le]
      rintro _ ⟨A, hAF, B, hBF, rfl⟩
      refine ⟨⟨A - B, vsub_mem_vectorSpan ℝ hAF.1 hBF.1⟩, LinearMap.mem_ker.mpr ?_, rfl⟩
      simp [L, hAF.2, hBF.2]
    · rintro V ⟨⟨V', hV'P⟩, hV'ker, rfl⟩
      have hV'0 : V' i₀ j₀ = 0 := by simpa [L] using LinearMap.mem_ker.mp hV'ker
      let S_off : Finset (Fin n × Fin n) := Finset.univ.erase (i₀, j₀)
      have hev_pos : ∀ᶠ ε : ℝ in 𝓝 (0 : ℝ), ∀ p ∈ S_off, 0 < (Y + ε • V') p.1 p.2 :=
        (Filter.eventually_all_finset S_off).mpr fun p hp ↦
          let f : ℝ → ℝ := fun ε ↦ Y p.1 p.2 + ε * V' p.1 p.2
          have hf_cont : Continuous f :=
            continuous_const.add (continuous_id.mul continuous_const)
          have hf0 : (0 : ℝ) < f 0 := by
            dsimp [f]; rw [zero_mul, add_zero]
            exact hY_pos p.1 p.2 (Finset.mem_erase.mp hp).1
          (continuousAt_const (x := (0 : ℝ)) (y := (0 : ℝ))).eventually_lt
            (hf_cont.continuousAt (x := (0 : ℝ))) hf0
      obtain ⟨ε, hε_pos, hε_gt⟩ := (Filter.Eventually.and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))
        (hev_pos.filter_mono nhdsWithin_le_nhds)).exists
      have hε : 0 < ε := mem_Ioi.mp hε_pos
      have hYe_A : Y + ε • V' ∈ affineSpan ℝ P := by
        rw [add_comm, ← vadd_eq_add]
        exact AffineSubspace.vadd_mem_of_mem_direction
          (Submodule.smul_mem _ ε (direction_affineSpan ℝ P ▸ hV'P)) hYA
      have hYe_0 : (Y + ε • V') i₀ j₀ = 0 := by simp [hY0, hV'0]
      have hYe_F : Y + ε • V' ∈ F := by
        refine ⟨?_, hYe_0⟩
        rw [hPeq]; refine ⟨hYe_A, fun i j ↦ ?_⟩
        by_cases hij : (i, j) = (i₀, j₀)
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hij; exact hYe_0.ge
        · exact (hε_gt (i, j) (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ _⟩)).le
      simpa [add_sub_cancel_left, inv_smul_smul₀ hε.ne'] using
        (vectorSpan ℝ F).smul_mem ε⁻¹ (vsub_mem_vectorSpan ℝ hYe_F hYF)
  have hface : Convex.IsFace P F := by
    rw [Convex.isFace_iff]; intro _
    refine ⟨-entryDual i₀ j₀, ?_⟩
    ext X
    simp only [F, mem_birkhoffFacet_iff, mem_ofPred_eq]
    exact and_congr_right fun hXP ↦
      ⟨fun hX0 Y hYP ↦ by change -Y i₀ j₀ ≤ -X i₀ j₀; linarith [hYP.1 i₀ j₀],
       fun hmin ↦ by
         have hle := hmin Y hYP
         change -Y i₀ j₀ ≤ -X i₀ j₀ at hle
         linarith [hXP.1 i₀ j₀]⟩
  rw [Convex.isFacet_iff_finrank_vectorSpan]
  refine ⟨hface, ⟨Y, hYF⟩, ?_⟩
  rw [hspanF, Submodule.finrank_map_subtype_eq (vectorSpan ℝ P) (LinearMap.ker L)]
  exact Module.Dual.finrank_ker_add_one_of_ne_zero hL_ne

/-- Every facet of the Birkhoff polytope `(doublyStochastic ℝ (Fin n) : Set _)` equals
`birkhoffFacet n i j` for some `(i, j) : Fin n × Fin n`. -/
theorem exists_eq_birkhoffFacet_of_isFacet {n : ℕ}
    {H : Set (Matrix (Fin n) (Fin n) ℝ)}
    (hH : Convex.IsFacet (doublyStochastic ℝ (Fin n) : Set (Matrix (Fin n) (Fin n) ℝ)) H) :
    ∃ i j : Fin n, H = birkhoffFacet n i j := by
  classical
  let P : Set (Matrix (Fin n) (Fin n) ℝ) := doublyStochastic ℝ (Fin n)
  have hPpoly := isPolytope_doublyStochastic n
  have hPeq := doublyStochastic_eq_affineSpan_inter_nonneg n
  have hnn : ∀ X ∈ P, ∀ p : Fin n × Fin n, 0 ≤ X p.1 p.2 := fun X hX p ↦ hX.1 p.1 p.2
  let J : Finset (Fin n × Fin n) := Finset.univ.filter (fun p ↦ ∀ X ∈ H, X p.1 p.2 = 0)
  obtain ⟨X₁, hX₁P, hX₁notH⟩ := Set.exists_of_ssubset hH.ssubset
  have hex_p : ∃ p ∈ J, 0 < X₁ p.1 p.2 := by
    by_contra hall; push Not at hall
    have hX₁J : ∀ p ∈ J, X₁ p.1 p.2 = 0 := fun p hp ↦ le_antisymm (hall p hp) (hnn X₁ hX₁P p)
    let K : Finset (Fin n × Fin n) := Finset.univ.filter (fun p ↦ p ∉ J)
    have hK_pos : ∀ p ∈ K, ∃ X ∈ H, 0 < X p.1 p.2 := fun p hp ↦ by
      have hpJ : ¬ ∀ X ∈ H, X p.1 p.2 = 0 := fun h ↦
        (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ p, h⟩)
      push Not at hpJ; obtain ⟨X, hXH, hXne⟩ := hpJ
      exact ⟨X, hXH, lt_of_le_of_ne (hnn X (hH.isFace.subset hXH) p) hXne.symm⟩
    have hX₀_ex : ∃ X₀ ∈ H, ∀ p ∈ K, 0 < X₀ p.1 p.2 := by
      rcases K.eq_empty_or_nonempty with hKe | hKne
      · obtain ⟨X₀, hX₀H⟩ := hH.nonempty
        exact ⟨X₀, hX₀H, fun p hp ↦ False.elim (by rw [hKe] at hp; exact Finset.notMem_empty p hp)⟩
      · choose pts hptsH hpts_pos using hK_pos
        let pt : Fin n × Fin n → Matrix (Fin n) (Fin n) ℝ :=
          fun p ↦ if hp : p ∈ K then pts p hp else 0
        have hcard : (0 : ℝ) < K.card := Nat.cast_pos.mpr hKne.card_pos
        refine ⟨∑ p ∈ K, (K.card : ℝ)⁻¹ • pt p,
          (hH.isFace.convex hPpoly.convex).sum_mem (fun _ _ ↦ inv_nonneg.mpr hcard.le)
            (by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard.ne'])
            (fun p hp ↦ by simpa [pt, hp] using hptsH p hp), fun q hq ↦ ?_⟩
        have happly : (∑ p ∈ K, (K.card : ℝ)⁻¹ • pt p) q.1 q.2 =
            ∑ p ∈ K, (K.card : ℝ)⁻¹ * (pt p) q.1 q.2 := by
          simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
        rw [happly]
        exact Finset.sum_pos' (fun p _ ↦ mul_nonneg (inv_nonneg.mpr hcard.le)
          (by by_cases hp' : p ∈ K
              · simpa [pt, hp'] using hnn _ (hH.isFace.subset (hptsH p hp')) q
              · simp [pt, hp']))
          ⟨q, hq, mul_pos (inv_pos.mpr hcard) (by simpa [pt, hq] using hpts_pos q hq)⟩
    obtain ⟨X₀, hX₀H, hX₀_pos⟩ := hX₀_ex
    have hX₀P : X₀ ∈ P := hH.isFace.subset hX₀H
    let M : ℝ := 1 + ∑ p ∈ K, |X₀ p.1 p.2 - X₁ p.1 p.2| / X₀ p.1 p.2
    have hterm_nn : ∀ p ∈ K, 0 ≤ |X₀ p.1 p.2 - X₁ p.1 p.2| / X₀ p.1 p.2 := fun p hp ↦
      div_nonneg (abs_nonneg _) (hX₀_pos p hp).le
    have hM_pos : 0 < M := add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg hterm_nn)
    let ε : ℝ := M⁻¹; have hε_pos : 0 < ε := inv_pos.mpr hM_pos
    let Z : Matrix (Fin n) (Fin n) ℝ := X₀ + ε • (X₀ - X₁)
    have hZP : Z ∈ P := by
      change Z ∈ (doublyStochastic ℝ (Fin n) : Set (Matrix (Fin n) (Fin n) ℝ))
      rw [hPeq]; refine ⟨?_, fun i j ↦ ?_⟩
      · have hZ_vadd : Z = ε • (X₀ - X₁) +ᵥ X₀ := by rw [vadd_eq_add, add_comm]
        rw [hZ_vadd]
        exact AffineSubspace.vadd_mem_of_mem_direction
          (Submodule.smul_mem _ ε (direction_affineSpan ℝ P ▸
            vsub_mem_vectorSpan ℝ hX₀P hX₁P))
          (subset_affineSpan ℝ P hX₀P)
      · by_cases hpJ : (i, j) ∈ J
        · simp [Z, (Finset.mem_filter.mp hpJ).2 X₀ hX₀H, hX₁J (i, j) hpJ]
        · have hpK : (i, j) ∈ K := Finset.mem_filter.mpr ⟨Finset.mem_univ (i, j), hpJ⟩
          have hleM : |X₀ i j - X₁ i j| / X₀ i j ≤ M := by
            have := Finset.single_le_sum hterm_nn hpK; dsimp [M]; linarith
          have hmul : ε * |X₀ i j - X₁ i j| ≤ X₀ i j := by
            rw [inv_mul_le_iff₀ hM_pos]; rwa [div_le_iff₀ (hX₀_pos (i, j) hpK)] at hleM
          have habs : -(X₀ i j - X₁ i j) ≤ |X₀ i j - X₁ i j| := neg_le_abs _
          have hval : Z i j = X₀ i j + ε * (X₀ i j - X₁ i j) := rfl
          rw [hval]; nlinarith
    have h1ne : (1 : ℝ) + ε ≠ 0 := by linarith
    have hopen : X₀ ∈ openSegment ℝ X₁ Z := by
      refine ⟨ε * (1 + ε)⁻¹, (1 + ε)⁻¹, mul_pos hε_pos (inv_pos.mpr (by linarith)),
        inv_pos.mpr (by linarith), by field_simp; ring, ?_⟩
      dsimp [Z]
      calc (ε * (1 + ε)⁻¹) • X₁ + (1 + ε)⁻¹ • (X₀ + ε • (X₀ - X₁))
          = ((1 + ε)⁻¹ * (1 + ε)) • X₀ + (ε * (1 + ε)⁻¹ - (1 + ε)⁻¹ * ε) • X₁ := by module
        _ = X₀ := by
          rw [inv_mul_cancel₀ h1ne, one_smul, show ε * (1 + ε)⁻¹ - (1 + ε)⁻¹ * ε = 0 by ring,
            zero_smul, add_zero]
    exact hX₁notH (hH.isFace.isExtreme.left_mem_of_mem_openSegment hX₁P hZP hX₀H hopen)
  obtain ⟨⟨i, j⟩, hijJ, hX₁_pos⟩ := hex_p
  let B : Set (Matrix (Fin n) (Fin n) ℝ) := birkhoffFacet n i j
  have hHB : H ⊆ B := fun X hXH ↦ ⟨hH.isFace.subset hXH, (Finset.mem_filter.mp hijJ).2 X hXH⟩
  obtain ⟨X₀, hX₀H⟩ := hH.nonempty
  have hBface : Convex.IsFace P B := by
    rw [Convex.isFace_iff]; intro _
    refine ⟨-entryDual i j, ?_⟩
    ext X
    simp only [B, mem_birkhoffFacet_iff, mem_ofPred_eq]
    exact and_congr_right fun hXP ↦
      ⟨fun hX0 Y hYP ↦ by change -Y i j ≤ -X i j; linarith [hYP.1 i j],
       fun hmin ↦ by
         have hle := hmin X₀ (hH.isFace.subset hX₀H)
         change -X₀ i j ≤ -X i j at hle
         linarith [(hHB hX₀H).2, hXP.1 i j]⟩
  have hBC : B ⊂ P := ssubset_iff_subset_not_subset.mpr
    ⟨fun _ hX ↦ hX.1, fun hsub ↦ hX₁_pos.ne' (hsub hX₁P).2⟩
  have hHeqB : H = B := by
    by_contra hne
    have hlt1 := strict_lt_affineDim_of_face_ssubset hPpoly hH.isFace hBface ⟨X₀, hX₀H⟩
      (hHB.ssubset_of_ne hne)
    have hlt2 := strict_lt_affineDim_of_face_ssubset hPpoly hBface (Convex.isFace_self P)
      ⟨X₀, hHB hX₀H⟩ hBC
    have hdim := hH.2.2.2; change Convex.affineDim H + 1 = Convex.affineDim P at hdim
    omega
  exact ⟨i, j, hHeqB⟩

/-- For `3 ≤ n` and `(i, j) : Fin n × Fin n`, `entryDual i j` is a facet-exposing direction for
`birkhoffFacet n i j` with `exposingGap = 1`. -/
theorem isFacetExposingDir_and_exposingGap_birkhoffFacet {n : ℕ} (hn : 3 ≤ n) (i j : Fin n) :
    IsFacetExposingDir (doublyStochastic ℝ (Fin n) : Set (Matrix (Fin n) (Fin n) ℝ))
        (birkhoffFacet n i j) (entryDual i j) ∧
      exposingGap (doublyStochastic ℝ (Fin n) : Set (Matrix (Fin n) (Fin n) ℝ))
        (birkhoffFacet n i j) (entryDual i j) = 1 := by
  have hfacet := isFacet_birkhoffFacet hn i j
  have hdir : IsFaceExposingDir (doublyStochastic ℝ (Fin n) : Set (Matrix (Fin n) (Fin n) ℝ))
      (birkhoffFacet n i j) (entryDual i j) := by
    refine ⟨norm_entryDual i j, ?_⟩
    obtain ⟨X₀, hX₀⟩ := hfacet.nonempty
    ext X
    simp only [mem_birkhoffFacet_iff, mem_ofPred_eq]
    exact and_congr_right fun hXP ↦
      ⟨fun hX0 Y hYP ↦ by change X i j ≤ Y i j; linarith [hYP.1 i j],
       fun hmin ↦ by
         have hle := hmin X₀ hX₀.1
         change X i j ≤ X₀ i j at hle
         linarith [hX₀.2, hXP.1 i j]⟩
  refine ⟨⟨hfacet, hdir⟩, ?_⟩
  obtain ⟨X₀, hX₀⟩ := hfacet.nonempty
  rw [exposingGap_eq_unshifted_of_apply_eq_zero hdir hX₀ hX₀.2]
  change sInf ((entryDual i j) ''
      ((doublyStochastic ℝ (Fin n) : Set (Matrix (Fin n) (Fin n) ℝ)).extremePoints ℝ \
        birkhoffFacet n i j)) = 1
  let τ : Equiv.Perm (Fin n) := Equiv.swap i j
  have hτ_mem : τ.permMatrix ℝ ∈
      (doublyStochastic ℝ (Fin n) : Set (Matrix (Fin n) (Fin n) ℝ)) \ birkhoffFacet n i j :=
    ⟨permMatrix_mem_doublyStochastic, fun h ↦ by
      have h1 : τ.permMatrix ℝ i j = 1 := by
        simp [τ, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Equiv.swap_apply_left]
      linarith [h.2]⟩
  have hτ_ext : τ.permMatrix ℝ ∈
      (doublyStochastic ℝ (Fin n) : Set (Matrix (Fin n) (Fin n) ℝ)).extremePoints ℝ := by
    rw [extremePoints_doublyStochastic]; exact ⟨τ, rfl⟩
  have himg : (entryDual i j) ''
      ((doublyStochastic ℝ (Fin n) : Set (Matrix (Fin n) (Fin n) ℝ)).extremePoints ℝ \
        birkhoffFacet n i j) = {1} := by
    refine Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨τ.permMatrix ℝ, ⟨hτ_ext, hτ_mem.2⟩,
      by simp [τ, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Equiv.swap_apply_left]⟩)
    rintro _ ⟨V, ⟨hVext, hVnotF⟩, rfl⟩
    rw [extremePoints_doublyStochastic] at hVext
    obtain ⟨σ, rfl⟩ := hVext
    rw [mem_singleton_iff]; rw [entryDual_apply]
    by_cases hσ : σ i = j
    · simp [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, hσ]
    · exfalso; apply hVnotF
      exact ⟨permMatrix_mem_doublyStochastic, by
        simp [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, hσ]⟩
  rw [himg, csInf_singleton]

/-- The finite set of zero-entry positions `(i, j) : Fin n × Fin n` on a subset `F` of
`Matrix (Fin n) (Fin n) ℝ`. -/
@[expose] noncomputable def birkhoffZeroEntries {n : ℕ}
    (F : Set (Matrix (Fin n) (Fin n) ℝ)) : Finset (Fin n × Fin n) :=
  (Set.toFinite {p : Fin n × Fin n | ∀ X ∈ F, X p.1 p.2 = 0}).toFinset

theorem birkhoffZeroEntries_def {n : ℕ} (F : Set (Matrix (Fin n) (Fin n) ℝ)) :
    birkhoffZeroEntries F =
      (Set.toFinite {p : Fin n × Fin n | ∀ X ∈ F, X p.1 p.2 = 0}).toFinset := rfl

@[simp, grind =]
theorem mem_birkhoffZeroEntries_iff {n : ℕ} {F : Set (Matrix (Fin n) (Fin n) ℝ)}
    {p : Fin n × Fin n} :
    p ∈ birkhoffZeroEntries F ↔ ∀ X ∈ F, X p.1 p.2 = 0 := by
  rw [birkhoffZeroEntries_def, Set.Finite.mem_toFinset]; rfl

/-- For any nonempty face `F` of `doublyStochastic ℝ (Fin n)` (`1 ≤ n`),
`(birkhoffZeroEntries F).card ≤ n ^ 2 - 1`. -/
theorem birkhoffZeroEntries_card_le {n : ℕ} (hn : 1 ≤ n)
    {F : Set (Matrix (Fin n) (Fin n) ℝ)}
    (hF : F ∈ nonemptyFaces (doublyStochastic ℝ (Fin n) : Set (Matrix (Fin n) (Fin n) ℝ))) :
    (birkhoffZeroEntries F).card ≤ n ^ 2 - 1 := by
  obtain ⟨hFface, ⟨X, hXF⟩⟩ := mem_nonemptyFaces_iff.mp hF
  have hXP := hFface.subset hXF
  have i₀ : Fin n := ⟨0, hn⟩
  have hex : ∃ j₀ : Fin n, X i₀ j₀ ≠ 0 := by
    by_contra hall; push Not at hall
    have hsum := sum_row_of_mem_doublyStochastic hXP i₀
    simp [hall] at hsum
  obtain ⟨j₀, hXne⟩ := hex
  have hp_not : (i₀, j₀) ∉ birkhoffZeroEntries F := fun h ↦
    hXne (mem_birkhoffZeroEntries_iff.mp h X hXF)
  have hsub : birkhoffZeroEntries F ⊆ Finset.univ.erase (i₀, j₀) := fun p hp ↦
    Finset.mem_erase.mpr ⟨fun hpeq ↦ hp_not (hpeq ▸ hp), Finset.mem_univ p⟩
  calc (birkhoffZeroEntries F).card
      ≤ (Finset.univ.erase (i₀, j₀)).card := Finset.card_le_card hsub
    _ = n ^ 2 - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_prod,
          Fintype.card_fin]; ring_nf

/-- **Birkhoff sparsity affine-distance lower bound**: for `3 ≤ n` and any proper nonempty face
`F` of `(doublyStochastic ℝ (Fin n) : Set _)`,
`1 / Real.sqrt (birkhoffZeroEntries F).card ≤ setDist (affineSpan ℝ F) (vertexComp _ F)`. -/
theorem one_div_sqrt_birkhoffZeroEntries_le_setDist_affineSpan {n : ℕ} (hn : 3 ≤ n)
    {F : Set (Matrix (Fin n) (Fin n) ℝ)}
    (hF : F ∈ nonemptyFaces (doublyStochastic ℝ (Fin n) : Set (Matrix (Fin n) (Fin n) ℝ)))
    (hFC : F ⊂ (doublyStochastic ℝ (Fin n) : Set (Matrix (Fin n) (Fin n) ℝ))) :
    1 / Real.sqrt (birkhoffZeroEntries F).card ≤
      setDist (affineSpan ℝ F : Set (Matrix (Fin n) (Fin n) ℝ))
        (vertexComp (doublyStochastic ℝ (Fin n) : Set (Matrix (Fin n) (Fin n) ℝ)) F) := by
  let P : Set (Matrix (Fin n) (Fin n) ℝ) := doublyStochastic ℝ (Fin n)
  have hPpoly := isPolytope_doublyStochastic n
  let facet : Fin n × Fin n → Set (Matrix (Fin n) (Fin n) ℝ) := fun p ↦ birkhoffFacet n p.1 p.2
  let a : Fin n × Fin n → StrongDual ℝ (Matrix (Fin n) (Fin n) ℝ) := fun p ↦ entryDual p.1 p.2
  have hcover : ∀ H, Convex.IsFacet P H → ∃ p : Fin n × Fin n, facet p = H := fun H hH ↦ by
    obtain ⟨i, j, rfl⟩ := exists_eq_birkhoffFacet_of_isFacet hH
    exact ⟨(i, j), rfl⟩
  have ha : ∀ p : Fin n × Fin n, IsFacetExposingDir P (facet p) (a p) := fun p ↦
    (isFacetExposingDir_and_exposingGap_birkhoffFacet hn p.1 p.2).1
  have hgap : ∀ p : Fin n × Fin n, exposingGap P (facet p) (a p) = 1 := fun p ↦
    (isFacetExposingDir_and_exposingGap_birkhoffFacet hn p.1 p.2).2
  have hbound := one_div_norm_sum_exposingGap_le_setDist_affineSpan hPpoly facet a hcover ha hF hFC
  let I : Finset (Fin n × Fin n) := activeFacetIndices facet F
  have hI_sub : I ⊆ birkhoffZeroEntries F := fun p hp ↦ by
    have hFH : F ⊆ facet p := mem_activeFacetIndices_iff.mp hp
    exact mem_birkhoffZeroEntries_iff.mpr fun X hXF ↦ (hFH hXF).2
  have hI_ne : I.Nonempty := by
    obtain ⟨H, hH⟩ := activeFacets_nonempty hPpoly hF hFC
    obtain ⟨hHfacet, hFH⟩ := (mem_activeFacets_iff hPpoly).mp hH
    obtain ⟨p, rfl⟩ := hcover H hHfacet
    exact ⟨p, mem_activeFacetIndices_iff.mpr hFH⟩
  have hnorm_eq : ‖∑ p ∈ I, (exposingGap P (facet p) (a p))⁻¹ • a p‖ = Real.sqrt I.card := by
    have hsum : ∑ p ∈ I, (exposingGap P (facet p) (a p))⁻¹ • a p =
        ∑ p ∈ I, entryDual p.1 p.2 :=
      Finset.sum_congr rfl fun p _ ↦ by rw [hgap p, inv_one, one_smul]
    rw [hsum, norm_sum_entryDual]
  have hI_pos : 0 < Real.sqrt I.card := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hI_ne.card_pos)
  have hsqrt_le : Real.sqrt I.card ≤ Real.sqrt (birkhoffZeroEntries F).card :=
    Real.sqrt_le_sqrt (Nat.cast_le.mpr (Finset.card_le_card hI_sub))
  exact (one_div_le_one_div_of_le hI_pos hsqrt_le).trans (hnorm_eq ▸ hbound)

/-- **Sparsity lower bound on the facial distance of the Birkhoff polytope**: for `3 ≤ n`,
`1 / Real.sqrt (n ^ 2 - 1 : ℕ) ≤ facialDist (doublyStochastic ℝ (Fin n) : Set _)`. -/
theorem one_div_sqrt_sq_sub_one_le_facialDist_doublyStochastic {n : ℕ} (hn : 3 ≤ n) :
    1 / Real.sqrt ((n ^ 2 - 1 : ℕ) : ℝ) ≤
      facialDist (doublyStochastic ℝ (Fin n) : Set (Matrix (Fin n) (Fin n) ℝ)) := by
  let P : Set (Matrix (Fin n) (Fin n) ℝ) := doublyStochastic ℝ (Fin n)
  have hPpoly := isPolytope_doublyStochastic n
  have hPn := nontrivial_doublyStochastic (by omega : 2 ≤ n)
  rw [facialDist_eq_sInf_setDist_affineSpan hPpoly hPn]
  refine le_csInf ((properNonemptyFaces_nonempty_of_nontrivial hPpoly hPn
    (self_mem_nonemptyFaces hPn.nonempty)).image _) ?_
  rintro _ ⟨F, ⟨hFF, hFC⟩, rfl⟩
  have hle_dist := one_div_sqrt_birkhoffZeroEntries_le_setDist_affineSpan hn hFF hFC
  have hI_pos : 0 < (birkhoffZeroEntries F).card := by
    obtain ⟨H, hH⟩ := activeFacets_nonempty hPpoly hFF hFC
    obtain ⟨hHfacet, hFH⟩ := (mem_activeFacets_iff hPpoly).mp hH
    obtain ⟨i, j, rfl⟩ := exists_eq_birkhoffFacet_of_isFacet hHfacet
    exact Finset.card_pos.mpr ⟨(i, j), mem_birkhoffZeroEntries_iff.mpr fun X hXF ↦ (hFH hXF).2⟩
  have hpos : (0 : ℝ) < Real.sqrt (birkhoffZeroEntries F).card :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr hI_pos)
  have hle_sqrt : Real.sqrt (birkhoffZeroEntries F).card ≤ Real.sqrt ((n ^ 2 - 1 : ℕ) : ℝ) :=
    Real.sqrt_le_sqrt (Nat.cast_le.mpr (birkhoffZeroEntries_card_le (by omega) hFF))
  exact (one_div_le_one_div_of_le hpos hle_sqrt).trans hle_dist

/-- **Exact Frobenius diameter of the Birkhoff polytope**: for `2 ≤ n`,
`Metric.diam (doublyStochastic ℝ (Fin n) : Set _) = Real.sqrt (2 * n)`. -/
theorem diam_doublyStochastic {n : ℕ} (hn : 2 ≤ n) :
    Metric.diam (doublyStochastic ℝ (Fin n) : Set (Matrix (Fin n) (Fin n) ℝ)) =
      Real.sqrt (2 * n) := by
  let P : Set (Matrix (Fin n) (Fin n) ℝ) := doublyStochastic ℝ (Fin n)
  refine le_antisymm ?_ ?_
  · refine Metric.diam_le_of_forall_dist_le (Real.sqrt_nonneg _) fun X hXP Y hYP ↦ ?_
    rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg (X - Y))]; refine Real.sqrt_le_sqrt ?_
    rw [frobenius_norm_sq_eq]
    have hsq_le (M : Matrix (Fin n) (Fin n) ℝ) (hM : M ∈ P) :
        ∑ i : Fin n, ∑ j : Fin n, (M i j) ^ 2 ≤ n := by
      have hle : ∀ i j : Fin n, (M i j) ^ 2 ≤ M i j := fun i j ↦ by
        have h0 := hM.1 i j
        have h1 := le_one_of_mem_doublyStochastic hM (i := i) (j := j)
        nlinarith
      calc ∑ i : Fin n, ∑ j : Fin n, (M i j) ^ 2
          ≤ ∑ i : Fin n, ∑ j : Fin n, M i j :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hle i j
        _ = ∑ _i : Fin n, (1 : ℝ) :=
            Finset.sum_congr rfl fun i _ ↦ sum_row_of_mem_doublyStochastic hM i
        _ = n := by simp
    have hinner_nn : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, X i j * Y i j :=
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg (hXP.1 i j) (hYP.1 i j)
    have hnorm_expand : ∑ i : Fin n, ∑ j : Fin n, ((X - Y) i j) ^ 2 =
        (∑ i : Fin n, ∑ j : Fin n, (X i j) ^ 2) +
          (∑ i : Fin n, ∑ j : Fin n, (Y i j) ^ 2) -
          2 * ∑ i : Fin n, ∑ j : Fin n, X i j * Y i j := by
      have hterm (i j : Fin n) :
          ((X - Y) i j) ^ 2 = (X i j) ^ 2 + (Y i j) ^ 2 - 2 * (X i j * Y i j) := by
        change (X i j - Y i j) ^ 2 = _; ring
      simp only [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hnorm_expand]
    linarith [hsq_le X hXP, hsq_le Y hYP]
  · let M₀ : Matrix (Fin n) (Fin n) ℝ := (1 : Equiv.Perm (Fin n)).permMatrix ℝ
    let M₁ : Matrix (Fin n) (Fin n) ℝ := (finRotate n).permMatrix ℝ
    have hdist := Metric.dist_le_diam_of_mem (isPolytope_doublyStochastic n).isCompact.isBounded
      (permMatrix_mem_doublyStochastic (σ := (1 : Equiv.Perm (Fin n))))
      (permMatrix_mem_doublyStochastic (σ := finRotate n))
    have hrot_ne : ∀ i : Fin n, finRotate n i ≠ i := fun i h ↦ by
      have hneZero : NeZero n := ⟨by omega⟩
      rw [finRotate_apply] at h
      have hv : ((i + 1 : Fin n) : ℕ) = (i : ℕ) := congrArg Fin.val h
      change (i.1 + 1 % n) % n = i.1 at hv
      have h1 : 1 % n = 1 := Nat.mod_eq_of_lt (by omega)
      rw [h1] at hv
      rcases lt_or_ge (i.1 + 1) n with hlt | hge
      · rw [Nat.mod_eq_of_lt hlt] at hv; omega
      · have hsum : i.1 + 1 = n := by omega
        rw [hsum, Nat.mod_self] at hv; omega
    have hnorm : dist M₀ M₁ = Real.sqrt (2 * n) := by
      rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), frobenius_norm_sq_eq]; congr 1
      have hrow (i : Fin n) : ∑ j : Fin n, ((M₀ - M₁) i j) ^ 2 = 2 := by
        have hsum_eq : ∑ j : Fin n, ((M₀ - M₁) i j) ^ 2 =
            ((M₀ - M₁) i i) ^ 2 + ∑ j ∈ Finset.univ.erase i, ((M₀ - M₁) i j) ^ 2 :=
          (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)).symm
        have hdiag : ((M₀ - M₁) i i) ^ 2 = 1 := by
          have hM0 : M₀ i i = 1 := by simp [M₀]
          have hM1 : M₁ i i = 0 := by
            have hne : finRotate n i ≠ i := hrot_ne i
            change (finRotate n).toPEquiv.toMatrix i i = 0
            rw [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
            exact ite_eq_right_iff.mpr fun h ↦ absurd (Option.some.inj h) hne
          change (M₀ i i - M₁ i i) ^ 2 = 1; rw [hM0, hM1]; norm_num
        have hoff : ∑ j ∈ Finset.univ.erase i, ((M₀ - M₁) i j) ^ 2 = 1 := by
          rw [Finset.sum_eq_single (finRotate n i)]
          · have hM0 : M₀ i (finRotate n i) = 0 := by
              have hne : i ≠ finRotate n i := (hrot_ne i).symm
              simpa [M₀, Matrix.one_apply] using hne
            have hM1 : M₁ i (finRotate n i) = 1 := by
              change (finRotate n).toPEquiv.toMatrix i (finRotate n i) = 1
              rw [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
              exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h
            change (M₀ i (finRotate n i) - M₁ i (finRotate n i)) ^ 2 = 1
            rw [hM0, hM1]; norm_num
          · intro j hj hne
            have hji : j ≠ i := (Finset.mem_erase.mp hj).1
            have hM0 : M₀ i j = 0 := by simp [M₀, hji.symm]
            have hM1 : M₁ i j = 0 := by
              have hne' : finRotate n i ≠ j := hne.symm
              change (finRotate n).toPEquiv.toMatrix i j = 0
              rw [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
              exact ite_eq_right_iff.mpr fun h ↦ absurd (Option.some.inj h) hne'
            change (M₀ i j - M₁ i j) ^ 2 = 0; rw [hM0, hM1]; norm_num
          · intro hnot
            exact False.elim (hnot (Finset.mem_erase.mpr ⟨hrot_ne i, Finset.mem_univ _⟩))
        rw [hsum_eq, hdiag, hoff]; norm_num
      calc ∑ i : Fin n, ∑ j : Fin n, ((M₀ - M₁) i j) ^ 2
          = ∑ _i : Fin n, (2 : ℝ) := Finset.sum_congr rfl fun i _ ↦ hrow i
        _ = 2 * n := by simp [mul_comm]
    linarith

/-- **Facial-distance-to-diameter ratio bound on the Birkhoff polytope**: for `3 ≤ n`,
`1 / ((n : ℝ) * Real.sqrt (2 * n)) ≤
facialDist (doublyStochastic ℝ (Fin n) : Set _) /
Metric.diam (doublyStochastic ℝ (Fin n) : Set _)`. -/
theorem one_div_mul_sqrt_two_mul_le_facialDist_div_diam_doublyStochastic {n : ℕ} (hn : 3 ≤ n) :
    1 / ((n : ℝ) * Real.sqrt (2 * n)) ≤
      facialDist (doublyStochastic ℝ (Fin n) : Set (Matrix (Fin n) (Fin n) ℝ)) /
        Metric.diam (doublyStochastic ℝ (Fin n) : Set (Matrix (Fin n) (Fin n) ℝ)) := by
  have hnr_pos : (0 : ℝ) < n := by positivity
  have hsqrt_2n_pos : 0 < Real.sqrt (2 * n) := Real.sqrt_pos.mpr (by positivity)
  have hsq_sub_pos : (0 : ℝ) < (n ^ 2 - 1 : ℕ) := by
    have h9 : 9 ≤ n ^ 2 := by nlinarith
    exact Nat.cast_pos.mpr (by omega)
  have hfd_ge : 1 / (n : ℝ) ≤
      facialDist (doublyStochastic ℝ (Fin n) : Set (Matrix (Fin n) (Fin n) ℝ)) := by
    have h1 := one_div_sqrt_sq_sub_one_le_facialDist_doublyStochastic hn
    have hsqrt_le : Real.sqrt ((n ^ 2 - 1 : ℕ) : ℝ) ≤ n := by
      rw [← Real.sqrt_sq hnr_pos.le]
      refine Real.sqrt_le_sqrt ?_
      have : (n ^ 2 - 1 : ℕ) ≤ n ^ 2 := Nat.sub_le _ _
      exact_mod_cast this
    exact (one_div_le_one_div_of_le (Real.sqrt_pos.mpr hsq_sub_pos) hsqrt_le).trans h1
  rw [diam_doublyStochastic (by omega : 2 ≤ n)]
  calc 1 / ((n : ℝ) * Real.sqrt (2 * n))
      = (1 / (n : ℝ)) / Real.sqrt (2 * n) := by rw [div_div]
    _ ≤ facialDist (doublyStochastic ℝ (Fin n) : Set (Matrix (Fin n) (Fin n) ℝ)) /
          Real.sqrt (2 * n) := div_le_div_of_nonneg_right hfd_ge hsqrt_2n_pos.le

end BirkhoffPolytope

end Papers.arxiv_2608_28971
