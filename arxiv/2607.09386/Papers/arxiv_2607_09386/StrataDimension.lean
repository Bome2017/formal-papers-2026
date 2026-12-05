/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamás Terpai, "A note on numerical symmetry
   of the product-zero variety", arXiv:2607.09386 (v1), https://arxiv.org/abs/2607.09386.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.KrullDimension
public import Papers.arxiv_2607_09386.StrataIrreducibility

import PaperLib.AlgebraicGeometry.Variety.BorelOrbit
import PaperLib.AlgebraicGeometry.Variety.PolynomialImageDim
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.RingTheory.MvPolynomial.Jacobian.Basic

/-!
# Exact Dimension and Codimension of Rank Strata (`arXiv:2607.09386`, Sec. 2)

This module computes the exact Zariski topological Krull dimension and codimension of every
nonempty rank stratum `rankStratum V r` (`H_{\vec d}(\vec r)`) and its Zariski closure from
Section 2 (`\label{sec:trunk}`) of Tamás Terpai's *A note on numerical symmetry of the
product-zero variety* (`symm.tex`, `arXiv:2607.09386v1`):

- **Exact dimension and codimension (`symm.tex` lines 58–62)**:
  `topologicalKrullDim ↥(rankStratum V r) = ambientDim d - codimDelta d r` and
  `topologicalKrullDim ↥(closure (rankStratum V r)) = ambientDim d - codimDelta d r`
  (`topologicalKrullDim_zariski_rankStratum`, `topologicalKrullDim_zariski_closure_rankStratum`).
  - Upper bound (`topologicalKrullDim_zariski_closure_rankStratum_le`): `rankStratum V r` is
    covered by finitely many polynomial charts of affine parameter dimension
    `ambientDim d - codimDelta d r` (`topologicalKrullDim_iUnion_le` and
    `topologicalKrullDim_zariskiClosure_range_poly_le`).
  - Lower bound (`le_topologicalKrullDim_zariski_rankStratum`): the canonical pivot chart around
    the diagonal-block normal form has unit (`det = 1`) Jacobian minor on a nonempty Zariski-open
    locus mapping into `rankStratum V r` (`TauCeti.jacobiMatrixAt_mulVec_apply_eq_snd_aeval` and
    `le_topologicalKrullDim_image_poly_of_det_submatrix_ne_zero`).

## Source correspondence

- Codimension formula `\delta(\vec d, \vec r) = \sum (r_{j-1}-r_j)(d_j-r_j)` (`symm.tex` lines
  58–62): `topologicalKrullDim_zariski_rankStratum`,
  `topologicalKrullDim_zariski_closure_rankStratum`.

-/

@[expose] public section

namespace Papers.arxiv_2607_09386

open scoped BigOperators
open AlgebraicGeometry

/-! ### Exact Krull dimension and codimension of rank strata (`symm.tex` lines 58–62) -/

section Dimension

private lemma rank_mul_eq_left_of_rank_eq_card {m r o : ℕ}
    (A : Matrix (Fin m) (Fin r) ℂ) (B : Matrix (Fin r) (Fin o) ℂ) (hB : B.rank = r) :
    (A * B).rank = A.rank := by
  refine le_antisymm (Matrix.rank_mul_le_left A B) ?_
  have h := Matrix.rank_mul_ge A B
  rw [hB, Fintype.card_fin] at h
  omega

private lemma rank_eq_card_of_det_submatrix_cols_ne_zero {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℂ)
    (e : Fin k ↪ Fin m) (hdet : (A.submatrix e id).det ≠ 0) :
    A.rank = k := by
  refine le_antisymm (by simpa using A.rank_le_card_width) ?_
  exact Matrix.le_rank_iff_exists_det_submatrix_ne_zero.2 ⟨e, Function.Embedding.refl _, hdet⟩

private lemma rank_eq_card_of_det_submatrix_rows_ne_zero {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℂ)
    (c : Fin m ↪ Fin k) (hdet : (A.submatrix id c).det ≠ 0) :
    A.rank = m := by
  refine le_antisymm (by simpa using A.rank_le_card_height) ?_
  exact Matrix.le_rank_iff_exists_det_submatrix_ne_zero.2 ⟨Function.Embedding.refl _, c, hdet⟩

private abbrev DimChartParam {n : ℕ} (d r : Fin (n + 1) → ℕ) : Type :=
  Σ j : Fin n,
    (Fin (d j.succ - r j.succ) × Fin (r j.succ)) ⊕
    (Fin (r j.succ) × Fin (r j.castSucc)) ⊕
    (Fin (d j.succ) × Fin (d j.castSucc - r j.castSucc))

private def inlEmb (α β : Type*) : α ↪ α ⊕ β :=
  ⟨Sum.inl, Sum.inl_injective⟩

private noncomputable def chartX {n : ℕ} (d r : Fin (n + 1) → ℕ) (w : DimChartParam d r) :
    MvPolynomial (DimChartParam d r) ℂ :=
  MvPolynomial.X w

private lemma card_dimChartParam {n : ℕ} {d r : Fin (n + 1) → ℕ}
    (hr : IsAdmissibleRankSeq d r) :
    Fintype.card (DimChartParam d r) = ambientDim d - codimDelta d r := by
  have hle := codimDelta_le_ambientDim hr
  rw [ambientDim_def, codimDelta_def]
  suffices hsum : Fintype.card (DimChartParam d r) +
      ∑ j : Fin n, (r j.castSucc - r j.succ) * (d j.succ - r j.succ) =
      ∑ j : Fin n, d j.castSucc * d j.succ by omega
  simp only [DimChartParam, Fintype.card_sigma, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_fin]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h1 : r j.succ ≤ r j.castSucc := hr.2.1 (Fin.castSucc_le_succ j)
  have h2 : r j.succ ≤ d j.succ := hr.2.2 j.succ
  have h3 : r j.castSucc ≤ d j.castSucc := hr.2.2 j.castSucc
  zify [h1, h2, h3]
  ring

private abbrev ChartSplit {n : ℕ} (d r : Fin (n + 1) → ℕ) : Type :=
  ∀ j : Fin n, (Fin (r j.succ) ⊕ Fin (d j.succ - r j.succ)) ≃ Fin (d j.succ)

private def chartSplitVert {n : ℕ} {d r : Fin (n + 1) → ℕ} (hr : IsAdmissibleRankSeq d r)
    (π : ChartSplit d r) (k : Fin (n + 1)) :
    Fin (r k) ⊕ Fin (d k - r k) ≃ Fin (d k) :=
  Fin.cases (motive := fun k ↦ Fin (r k) ⊕ Fin (d k - r k) ≃ Fin (d k))
    (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le (hr.2.2 0)))) π k

private lemma chartSplitVert_zero {n : ℕ} {d r : Fin (n + 1) → ℕ} (hr : IsAdmissibleRankSeq d r)
    (π : ChartSplit d r) :
    chartSplitVert hr π 0 =
      finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le (hr.2.2 0))) :=
  rfl

private lemma chartSplitVert_succ {n : ℕ} {d r : Fin (n + 1) → ℕ} (hr : IsAdmissibleRankSeq d r)
    (π : ChartSplit d r) (m : Fin n) :
    chartSplitVert hr π m.succ = π m :=
  Fin.cases_succ m

private def chartL {n : ℕ} {d r : Fin (n + 1) → ℕ} (hr : IsAdmissibleRankSeq d r)
    (π : ChartSplit d r) {R : Type*} [CommRing R] (x : DimChartParam d r → R)
    (k : Fin (n + 1)) : Matrix (Fin (d k)) (Fin (r k)) R :=
  Fin.cases (motive := fun k ↦ Matrix (Fin (d k)) (Fin (r k)) R)
    ((1 : Matrix (Fin (d 0)) (Fin (d 0)) R).submatrix id (finCongr hr.1))
    (fun m ↦ Matrix.of fun a t ↦ match (π m).symm a with
      | Sum.inl t' => if t' = t then 1 else 0
      | Sum.inr a' => x ⟨m, Sum.inl (a', t)⟩)
    k

private lemma chartL_zero {n : ℕ} {d r : Fin (n + 1) → ℕ} (hr : IsAdmissibleRankSeq d r)
    (π : ChartSplit d r) {R : Type*} [CommRing R] (x : DimChartParam d r → R) :
    chartL hr π x 0 =
      (1 : Matrix (Fin (d 0)) (Fin (d 0)) R).submatrix id (finCongr hr.1) :=
  rfl

private lemma chartL_succ {n : ℕ} {d r : Fin (n + 1) → ℕ} (hr : IsAdmissibleRankSeq d r)
    (π : ChartSplit d r) {R : Type*} [CommRing R] (x : DimChartParam d r → R) (m : Fin n) :
    chartL hr π x m.succ = Matrix.of fun a t ↦ match (π m).symm a with
      | Sum.inl t' => if t' = t then 1 else 0
      | Sum.inr a' => x ⟨m, Sum.inl (a', t)⟩ :=
  Fin.cases_succ m

private lemma chartL_inl {n : ℕ} {d r : Fin (n + 1) → ℕ} (hr : IsAdmissibleRankSeq d r)
    (π : ChartSplit d r) {R : Type*} [CommRing R] (x : DimChartParam d r → R)
    (k : Fin (n + 1)) (t' t : Fin (r k)) :
    chartL hr π x k (chartSplitVert hr π k (Sum.inl t')) t = if t' = t then 1 else 0 := by
  induction k using Fin.cases with
  | zero =>
    rw [chartL_zero, chartSplitVert_zero]
    simp [Matrix.one_apply, Fin.ext_iff, eq_comm]
  | succ m =>
    rw [chartL_succ, chartSplitVert_succ]
    simp

private def chartR {n : ℕ} {d r : Fin (n + 1) → ℕ} {R : Type*} (x : DimChartParam d r → R)
    (j : Fin n) : Matrix (Fin (r j.succ)) (Fin (r j.castSucc)) R :=
  Matrix.of fun t i ↦ x ⟨j, Sum.inr (Sum.inl (t, i))⟩

private def chartW {n : ℕ} {d r : Fin (n + 1) → ℕ} {R : Type*} (x : DimChartParam d r → R)
    (j : Fin n) : Matrix (Fin (d j.succ)) (Fin (d j.castSucc - r j.castSucc)) R :=
  Matrix.of fun a l ↦ x ⟨j, Sum.inr (Sum.inr (a, l))⟩

private noncomputable def chartPoly {n : ℕ} {d r : Fin (n + 1) → ℕ} (hr : IsAdmissibleRankSeq d r)
    (π : ChartSplit d r) : QuiverCoordIdx d → MvPolynomial (DimChartParam d r) ℂ :=
  fun ⟨j, a, b⟩ ↦ match (chartSplitVert hr π j.castSucc).symm b with
    | Sum.inl i =>
        (chartL hr π (chartX d r) j.succ * chartR (chartX d r) j) a i -
          ∑ l : Fin (d j.castSucc - r j.castSucc),
            chartW (chartX d r) j a l *
              chartL hr π (chartX d r) j.castSucc (chartSplitVert hr π j.castSucc (Sum.inr l)) i
    | Sum.inr l => chartW (chartX d r) j a l

private lemma aeval_chartL {n : ℕ} {d r : Fin (n + 1) → ℕ} (hr : IsAdmissibleRankSeq d r)
    (π : ChartSplit d r) (x : DimChartParam d r → ℂ) (k : Fin (n + 1)) (a : Fin (d k))
    (t : Fin (r k)) :
    MvPolynomial.aeval x (chartL hr π (chartX d r) k a t) = chartL hr π x k a t := by
  induction k using Fin.cases with
  | zero =>
    rw [chartL_zero, chartL_zero]
    simp only [Matrix.submatrix_apply, id_eq, Matrix.one_apply]
    split_ifs <;> simp
  | succ m =>
    rw [chartL_succ, chartL_succ]
    simp only [Matrix.of_apply]
    rcases (π m).symm a with t' | a'
    · dsimp only
      split_ifs <;> simp
    · simp [chartX]

private lemma aeval_chartPoly {n : ℕ} {d r : Fin (n + 1) → ℕ} (hr : IsAdmissibleRankSeq d r)
    (π : ChartSplit d r) (x : DimChartParam d r → ℂ) (j : Fin n) (a : Fin (d j.succ))
    (b : Fin (d j.castSucc)) :
    MvPolynomial.aeval x (chartPoly hr π ⟨j, (a, b)⟩) =
      match (chartSplitVert hr π j.castSucc).symm b with
      | Sum.inl i =>
          (chartL hr π x j.succ * chartR x j) a i -
            ∑ l : Fin (d j.castSucc - r j.castSucc),
              chartW x j a l *
                chartL hr π x j.castSucc (chartSplitVert hr π j.castSucc (Sum.inr l)) i
      | Sum.inr l => chartW x j a l := by
  dsimp only [chartPoly]
  rcases (chartSplitVert hr π j.castSucc).symm b with i | l
  · simp only [map_sub, map_sum, map_mul, Matrix.mul_apply, aeval_chartL]
    congr 1
    · refine Finset.sum_congr rfl fun t _ ↦ by simp [chartR, chartX]
    · refine Finset.sum_congr rfl fun s _ ↦ by simp [chartW, chartX]
  · simp [chartW, chartX]

private lemma extend_embedding_to_equiv {a b : ℕ} (emb : Fin a ↪ Fin b) (hab : a ≤ b) :
    ∃ π : Fin a ⊕ Fin (b - a) ≃ Fin b, ∀ t : Fin a, π (Sum.inl t) = emb t := by
  classical
  let S : Finset (Fin b) := (Finset.univ.image emb)ᶜ
  have hS_card : S.card = b - a := by
    rw [Finset.card_compl, Finset.card_image_of_injective _ emb.injective,
      Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
  let eS : Fin (b - a) ≃ S := (Fintype.equivFinOfCardEq (by simp [hS_card])).symm
  let f : Fin a ⊕ Fin (b - a) → Fin b := Sum.elim emb fun s ↦ (eS s).1
  have hf_inj : Function.Injective f := by
    intro z₁ z₂ hz
    rcases z₁ with t₁ | s₁ <;> rcases z₂ with t₂ | s₂ <;>
      simp only [f, Sum.elim_inl, Sum.elim_inr] at hz
    · exact congrArg Sum.inl (emb.injective hz)
    · have hmem : (eS s₂).1 ∈ S := (eS s₂).2
      rw [← hz] at hmem
      simp [S] at hmem
    · have hmem : (eS s₁).1 ∈ S := (eS s₁).2
      rw [hz] at hmem
      simp [S] at hmem
    · exact congrArg Sum.inr (eS.injective (Subtype.ext hz))
  have hf_bij : Function.Bijective f := by
    refine (Fintype.bijective_iff_injective_and_card f).2 ⟨hf_inj, ?_⟩
    simp [Nat.add_sub_of_le hab]
  exact ⟨Equiv.ofBijective f hf_bij, fun _ ↦ rfl⟩

private noncomputable def basisSliceEquiv {n : ℕ} {d r : Fin (n + 1) → ℕ}
    (y : QuiverCoordIdx d → ℂ) (m : Fin n) (hm : (prefixMat d y m.succ).rank = r m.succ)
    (πm : Fin (r m.succ) ⊕ Fin (d m.succ - r m.succ) ≃ Fin (d m.succ))
    (col : Fin (r m.succ) ↪ Fin (d 0))
    (hdet : ((prefixMat d y m.succ).submatrix
      ((inlEmb _ _).trans πm.toEmbedding) col).det ≠ 0) :
    LinearMap.range (prefixMat d y m.succ).mulVecLin ≃ₗ[ℂ] (Fin (r m.succ) → ℂ) :=
  let Uk := LinearMap.range (prefixMat d y m.succ).mulVecLin
  have hUk_dim : Module.finrank ℂ Uk = r m.succ := by
    rw [← Matrix.rank]; exact hm
  let proj : Uk →ₗ[ℂ] (Fin (r m.succ) → ℂ) :=
    { toFun := fun u t ↦ u.1 (πm (Sum.inl t))
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hproj_surj : Function.Surjective proj := by
    let Msub : Matrix (Fin (r m.succ)) (Fin (r m.succ)) ℂ :=
      (prefixMat d y m.succ).submatrix ((inlEmb _ _).trans πm.toEmbedding) col
    intro w
    let c : Fin (r m.succ) → ℂ := Msub⁻¹.mulVec w
    let z : Fin (d 0) → ℂ := fun i₀ ↦ ∑ b : Fin (r m.succ), if col b = i₀ then c b else 0
    let uvec : Fin (d m.succ) → ℂ := (prefixMat d y m.succ).mulVec z
    refine ⟨⟨uvec, z, Matrix.mulVecLin_apply _ _⟩, funext fun t ↦ ?_⟩
    have hw : (Msub.mulVec c) t = w t := by
      rw [show Msub.mulVec c = (Msub * Msub⁻¹).mulVec w by rw [Matrix.mulVec_mulVec],
        Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdet), Matrix.one_mulVec]
    dsimp only [proj]
    calc uvec (πm (Sum.inl t))
        = ∑ i₀ : Fin (d 0), prefixMat d y m.succ (πm (Sum.inl t)) i₀ *
            ∑ b : Fin (r m.succ), (if col b = i₀ then c b else 0) := rfl
      _ = ∑ i₀ : Fin (d 0), ∑ b : Fin (r m.succ),
            prefixMat d y m.succ (πm (Sum.inl t)) i₀ * (if col b = i₀ then c b else 0) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
      _ = ∑ b : Fin (r m.succ), ∑ i₀ : Fin (d 0),
            prefixMat d y m.succ (πm (Sum.inl t)) i₀ * (if col b = i₀ then c b else 0) :=
          Finset.sum_comm
      _ = ∑ b : Fin (r m.succ), Msub t b * c b := by
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [Finset.sum_eq_single (col b)]
          · simp only [↓reduceIte]; rfl
          · intro i₀ _ hi₀; simp [Ne.symm hi₀]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
      _ = (Msub.mulVec c) t := rfl
      _ = w t := hw
  have hproj_bij : Function.Bijective proj :=
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [hUk_dim, Module.finrank_fintype_fun_eq_card, Fintype.card_fin])).2 hproj_surj,
      hproj_surj⟩
  LinearEquiv.ofBijective proj hproj_bij

/-- Upper bound: the Zariski closure of `rankStratum V r` has topological Krull dimension at most
`ambientDim d - codimDelta d r`. -/
theorem topologicalKrullDim_zariski_closure_rankStratum_le {n : ℕ} (V : Fin (n + 1) → Type*)
    [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)] [∀ j, FiniteDimensional ℂ (V j)]
    {r : Fin (n + 1) → ℕ} (hr : IsAdmissibleRankSeq (fun j ↦ Module.finrank ℂ (V j)) r) :
    @topologicalKrullDim
        {A : QuiverRep V // A ∈ @closure (QuiverRep V) (Module.zariskiTopology ℂ (QuiverRep V))
          (rankStratum V r)}
        (@instTopologicalSpaceSubtype _ _ (Module.zariskiTopology ℂ (QuiverRep V))) ≤
      ((ambientDim (fun j ↦ Module.finrank ℂ (V j)) -
        codimDelta (fun j ↦ Module.finrank ℂ (V j)) r : ℕ) : WithBot ℕ∞) := by
  classical
  let d : Fin (n + 1) → ℕ := fun j ↦ Module.finrank ℂ (V j)
  let b : ∀ j : Fin (n + 1), Module.Basis (Fin (d j)) ℂ (V j) :=
    fun j ↦ Module.finBasis ℂ (V j)
  rw [topologicalKrullDim_zariski_closure_subtype_eq_coord b (rankStratum V r)]
  let _ : TopologicalSpace (QuiverCoordIdx d → ℂ) := affineZariskiTopology ℂ (QuiverCoordIdx d)
  let Z (π : ChartSplit d r) : Set (QuiverCoordIdx d → ℂ) :=
    MvPolynomial.zariskiClosure ℂ
      (Set.range (fun (x : DimChartParam d r → ℂ) idx ↦ MvPolynomial.aeval x (chartPoly hr π idx)))
  have hcov_stratum : quiverCoordEquiv b '' rankStratum V r ⊆ ⋃ π : ChartSplit d r, Z π := by
    rw [image_rankStratum_coord_eq b r]
    intro y hy
    change ∀ k, (prefixMat d y k).rank = r k at hy
    have hπj (j : Fin n) :
        ∃ πj : Fin (r j.succ) ⊕ Fin (d j.succ - r j.succ) ≃ Fin (d j.succ),
          ∃ col : Fin (r j.succ) ↪ Fin (d 0),
            ((prefixMat d y j.succ).submatrix
              ((inlEmb _ _).trans πj.toEmbedding) col).det ≠ 0 := by
      have hle : r j.succ ≤ (prefixMat d y j.succ).rank := (hy j.succ).ge
      obtain ⟨emb, col, hdet⟩ := Matrix.le_rank_iff_exists_det_submatrix_ne_zero.1 hle
      obtain ⟨πj, hπj_eq⟩ := extend_embedding_to_equiv emb (hr.2.2 j.succ)
      refine ⟨πj, col, ?_⟩
      convert hdet using 2
      ext a c
      simp [inlEmb, hπj_eq a]
    let π : ChartSplit d r := fun j ↦ Classical.choose (hπj j)
    let col (j : Fin n) : Fin (r j.succ) ↪ Fin (d 0) :=
      Classical.choose (Classical.choose_spec (hπj j))
    have hπ_det (j : Fin n) :
        ((prefixMat d y j.succ).submatrix
          ((inlEmb _ _).trans (π j).toEmbedding) (col j)).det ≠ 0 :=
      Classical.choose_spec (Classical.choose_spec (hπj j))
    let Lvert (k : Fin (n + 1)) : Matrix (Fin (d k)) (Fin (r k)) ℂ :=
      Fin.cases (motive := fun k ↦ Matrix (Fin (d k)) (Fin (r k)) ℂ)
        ((1 : Matrix (Fin (d 0)) (Fin (d 0)) ℂ).submatrix id (finCongr hr.1))
        (fun m ↦ Matrix.of fun a t ↦
          ((basisSliceEquiv y m (hy m.succ) (π m) (col m) (hπ_det m)).symm (Pi.single t 1)).1 a)
        k
    have hL_inl (k : Fin (n + 1)) (t' t : Fin (r k)) :
        Lvert k (chartSplitVert hr π k (Sum.inl t')) t = if t' = t then 1 else 0 := by
      induction k using Fin.cases with
      | zero =>
        change ((1 : Matrix (Fin (d 0)) (Fin (d 0)) ℂ).submatrix id (finCongr hr.1))
          (chartSplitVert hr π 0 (Sum.inl t')) t = _
        rw [chartSplitVert_zero]
        simp [Matrix.one_apply, Fin.ext_iff]
      | succ m =>
        dsimp only [Lvert]
        rw [Fin.cases_succ, chartSplitVert_succ]
        simp only [Matrix.of_apply]
        have hbij :=
          (basisSliceEquiv y m (hy m.succ) (π m) (col m) (hπ_det m)).apply_symm_apply
            (Pi.single t 1)
        exact (congrFun hbij t').trans (by simp [Pi.single_apply])
    have hL_rng (k : Fin (n + 1)) :
        LinearMap.range (Lvert k).mulVecLin = LinearMap.range (prefixMat d y k).mulVecLin := by
      induction k using Fin.cases with
      | zero =>
        change LinearMap.range
          ((1 : Matrix (Fin (d 0)) (Fin (d 0)) ℂ).submatrix id (finCongr hr.1)).mulVecLin = _
        rw [prefixMat_zero, Matrix.mulVecLin_one, LinearMap.range_id]
        refine eq_top_iff.2 fun v _ ↦ ⟨fun t ↦ v (finCongr hr.1 t), funext fun a ↦ ?_⟩
        change ∑ t : Fin (r 0), (1 : Matrix (Fin (d 0)) (Fin (d 0)) ℂ) a (finCongr hr.1 t) *
            v (finCongr hr.1 t) = v a
        rw [Fintype.sum_equiv (finCongr hr.1) _
          (fun b ↦ (1 : Matrix (Fin (d 0)) (Fin (d 0)) ℂ) a b * v b) fun _ ↦ rfl]
        simp [Matrix.one_apply]
      | succ m =>
        let Uk := LinearMap.range (prefixMat d y m.succ).mulVecLin
        have hsub : LinearMap.range (Lvert m.succ).mulVecLin ≤ Uk := by
          rintro _ ⟨v, rfl⟩
          have hcol (t : Fin (r m.succ)) : (Lvert m.succ).col t ∈ Uk := by
            dsimp only [Lvert]
            rw [Fin.cases_succ]
            exact
              ((basisSliceEquiv y m (hy m.succ) (π m) (col m) (hπ_det m)).symm (Pi.single t 1)).2
          have hmv : (Lvert m.succ).mulVec v =
              ∑ t : Fin (r m.succ), v t • (Lvert m.succ).col t := by
            ext a
            rw [Matrix.mulVec, dotProduct, Finset.sum_apply]
            refine Finset.sum_congr rfl fun t _ ↦ ?_
            rw [Pi.smul_apply, smul_eq_mul, mul_comm]
            rfl
          rw [Matrix.mulVecLin_apply, hmv]
          exact Submodule.sum_mem _ fun t _ ↦ Submodule.smul_mem _ _ (hcol t)
        refine Submodule.eq_of_le_of_finrank_eq hsub ?_
        have hrk : (Lvert m.succ).rank = r m.succ := by
          refine rank_eq_card_of_det_submatrix_cols_ne_zero _
            ((inlEmb _ _).trans (π m).toEmbedding) ?_
          have hm : (Lvert m.succ).submatrix ((π m) ∘ Sum.inl) id = 1 := by
            ext t' t
            have h := hL_inl m.succ t' t
            rw [chartSplitVert_succ] at h
            simpa [Matrix.one_apply] using h
          change ((Lvert m.succ).submatrix ((π m) ∘ Sum.inl) id).det ≠ 0
          rw [hm, Matrix.det_one]
          exact one_ne_zero
        rw [← Matrix.rank, hrk, ← Matrix.rank, hy m.succ]
    have hRchoice (j : Fin n) :
        ∃ R : Matrix (Fin (r j.succ)) (Fin (r j.castSucc)) ℂ,
          matEdge y j * Lvert j.castSucc = Lvert j.succ * R := by
      have hcol (t : Fin (r j.castSucc)) :
          ∃ c : Fin (r j.succ) → ℂ,
            (Lvert j.succ).mulVec c = (matEdge y j * Lvert j.castSucc).col t := by
        have hmem : (matEdge y j * Lvert j.castSucc).col t ∈
            LinearMap.range (Lvert j.succ).mulVecLin := by
          rw [hL_rng j.succ, prefixMat_succ, Matrix.mulVecLin_mul, LinearMap.range_comp,
            ← hL_rng j.castSucc, ← LinearMap.range_comp, ← Matrix.mulVecLin_mul]
          exact ⟨Pi.single t 1, by rw [Matrix.mulVecLin_apply, Matrix.mulVec_single]; simp⟩
        exact hmem
      refine ⟨Matrix.of fun s t ↦ Classical.choose (hcol t) s, ?_⟩
      ext a t
      have hc := congrFun (Classical.choose_spec (hcol t)) a
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using hc.symm
    let Rsel (j : Fin n) := Classical.choose (hRchoice j)
    have hRsel_eq (j : Fin n) : matEdge y j * Lvert j.castSucc = Lvert j.succ * Rsel j :=
      Classical.choose_spec (hRchoice j)
    let x : DimChartParam d r → ℂ := fun w ↦ match w with
      | ⟨m, Sum.inl (a', t)⟩ => Lvert m.succ (π m (Sum.inr a')) t
      | ⟨j, Sum.inr (Sum.inl (t, i))⟩ => Rsel j t i
      | ⟨j, Sum.inr (Sum.inr (a, l))⟩ =>
          matEdge y j a (chartSplitVert hr π j.castSucc (Sum.inr l))
    have hxL (k : Fin (n + 1)) : chartL hr π x k = Lvert k := by
      ext a t
      induction k using Fin.cases with
      | zero => rw [chartL_zero]; rfl
      | succ m =>
        rw [chartL_succ, Matrix.of_apply]
        rcases hsym : (π m).symm a with t' | a'
        · have ha : a = chartSplitVert hr π m.succ (Sum.inl t') := by
            rw [chartSplitVert_succ]; exact (Equiv.symm_apply_eq _).1 hsym
          rw [ha, hL_inl]
        · have ha : a = π m (Sum.inr a') := (Equiv.symm_apply_eq _).1 hsym
          rw [ha]
    have hxR (j : Fin n) : chartR x j = Rsel j := rfl
    have hxW (j : Fin n) (a : Fin (d j.succ)) (l : Fin (d j.castSucc - r j.castSucc)) :
        chartW x j a l = matEdge y j a (chartSplitVert hr π j.castSucc (Sum.inr l)) := rfl
    refine Set.mem_iUnion.2 ⟨π, (MvPolynomial.zariskiClosure ℂ).le_closure _
      ⟨x, funext fun ⟨j, a, b⟩ ↦ ?_⟩⟩
    dsimp only
    rw [aeval_chartPoly]
    rcases hsym : (chartSplitVert hr π j.castSucc).symm b with i | l
    · have hb : b = chartSplitVert hr π j.castSucc (Sum.inl i) :=
        (Equiv.symm_apply_eq _).1 hsym
      dsimp only
      rw [hxL, hxL, hxR, ← hRsel_eq j]
      have hmul : (matEdge y j * Lvert j.castSucc) a i =
          matEdge y j a b + ∑ l : Fin (d j.castSucc - r j.castSucc),
            chartW x j a l * Lvert j.castSucc (chartSplitVert hr π j.castSucc (Sum.inr l)) i := by
        rw [Matrix.mul_apply,
          ← Fintype.sum_equiv (chartSplitVert hr π j.castSucc) _ _ fun _ ↦ rfl,
          Fintype.sum_sum_type]
        congr 1
        rw [Finset.sum_eq_single i]
        · simp [hL_inl, hb]
        · intro i' _ hi'; simp [hL_inl, hi']
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      rw [hmul, add_sub_cancel_right]
      exact matEdge_apply y j a b
    · have hb : b = chartSplitVert hr π j.castSucc (Sum.inr l) :=
        (Equiv.symm_apply_eq _).1 hsym
      dsimp only
      rw [hxW, hb]
      exact matEdge_apply y j a (chartSplitVert hr π j.castSucc (Sum.inr l))
  have hcov_cl : closure (quiverCoordEquiv b '' rankStratum V r) ⊆ ⋃ π : ChartSplit d r, Z π := by
    refine closure_minimal hcov_stratum ?_
    refine isClosed_iUnion_of_finite fun π ↦ ?_
    dsimp only [Z]
    rw [← closure_affineZariski_eq_zariskiClosure]
    exact isClosed_closure
  refine (topologicalKrullDim_iUnion_le (fun π ↦ ?_) hcov_cl).trans ?_
  · dsimp only [Z]
    rw [← closure_affineZariski_eq_zariskiClosure]
    exact isClosed_closure
  · refine iSup_le fun π ↦ ?_
    have hdim := topologicalKrullDim_zariskiClosure_range_poly_le (K := ℂ) (chartPoly hr π)
    rwa [Nat.card_eq_fintype_card, card_dimChartParam hr] at hdim

/-- Lower bound: `rankStratum V r` has topological Krull dimension at least
`ambientDim d - codimDelta d r`. -/
theorem le_topologicalKrullDim_zariski_rankStratum {n : ℕ} (V : Fin (n + 1) → Type*)
    [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)] [∀ j, FiniteDimensional ℂ (V j)]
    {r : Fin (n + 1) → ℕ} (hr : IsAdmissibleRankSeq (fun j ↦ Module.finrank ℂ (V j)) r) :
    ((ambientDim (fun j ↦ Module.finrank ℂ (V j)) -
        codimDelta (fun j ↦ Module.finrank ℂ (V j)) r : ℕ) : WithBot ℕ∞) ≤
      @topologicalKrullDim {A : QuiverRep V // A ∈ rankStratum V r}
        (@instTopologicalSpaceSubtype _ _ (Module.zariskiTopology ℂ (QuiverRep V))) := by
  classical
  let d : Fin (n + 1) → ℕ := fun j ↦ Module.finrank ℂ (V j)
  let b : ∀ j : Fin (n + 1), Module.Basis (Fin (d j)) ℂ (V j) :=
    fun j ↦ Module.finBasis ℂ (V j)
  rw [topologicalKrullDim_zariski_subtype_eq_coord b (rankStratum V r)]
  let _ : TopologicalSpace (QuiverCoordIdx d → ℂ) := affineZariskiTopology ℂ (QuiverCoordIdx d)
  let π₀ : ChartSplit d r := fun j ↦
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le (hr.2.2 j.succ)))
  let P₀ := chartPoly hr π₀
  let detR (j : Fin n) : MvPolynomial (DimChartParam d r) ℂ :=
    ((chartR (chartX d r) j).submatrix id
      (Fin.castLEEmb (hr.2.1 (Fin.castSucc_le_succ j)))).det
  let U₀ : Set (DimChartParam d r → ℂ) :=
    {x | ∀ j : Fin n, MvPolynomial.aeval x (detR j) ≠ 0}
  have hU₀_open :
      @IsOpen (DimChartParam d r → ℂ) (affineZariskiTopology ℂ (DimChartParam d r)) U₀ := by
    let _ : TopologicalSpace (DimChartParam d r → ℂ) := affineZariskiTopology ℂ (DimChartParam d r)
    have hUeq : U₀ = ⋂ j : Fin n,
        {x : DimChartParam d r → ℂ | MvPolynomial.aeval x (detR j) ≠ 0} := by
      ext x; simp [U₀]
    rw [hUeq]
    exact isOpen_iInter_of_finite fun j ↦ isOpen_affineZariski_basicOpen (detR j)
  let v₀ : DimChartParam d r → ℂ := fun w ↦ match w with
    | ⟨_, Sum.inl _⟩ => 0
    | ⟨_, Sum.inr (Sum.inl (t, i))⟩ => if (t : ℕ) = (i : ℕ) then 1 else 0
    | ⟨_, Sum.inr (Sum.inr _)⟩ => 0
  have hv₀ : v₀ ∈ U₀ := fun j ↦ by
    change (MvPolynomial.aeval v₀).toRingHom (detR j) ≠ 0
    dsimp only [detR]
    rw [RingHom.map_det]
    have hm : (((chartR (chartX d r) j).submatrix id
        (Fin.castLEEmb (hr.2.1 (Fin.castSucc_le_succ j)))).map
        (MvPolynomial.aeval v₀).toRingHom) = 1 := by
      ext a c; simp [chartR, chartX, v₀, Matrix.one_apply, Fin.ext_iff]
    rw [RingHom.mapMatrix_apply, hm, Matrix.det_one]
    exact one_ne_zero
  have himg_sub :
      ((fun x idx ↦ MvPolynomial.aeval x (P₀ idx)) '' U₀) ⊆
        quiverCoordEquiv b '' rankStratum V r := by
    rw [image_rankStratum_coord_eq b r]
    rintro _ ⟨x, hx, rfl⟩
    let Φ : QuiverCoordIdx d → ℂ := fun idx ↦ MvPolynomial.aeval x (P₀ idx)
    change ∀ k, (prefixMat d Φ k).rank = r k
    have hstep (j : Fin n) : matEdge Φ j * chartL hr π₀ x j.castSucc =
        chartL hr π₀ x j.succ * chartR x j := by
      ext a i
      rw [Matrix.mul_apply, ← Fintype.sum_equiv (chartSplitVert hr π₀ j.castSucc) _ _ fun _ ↦ rfl,
        Fintype.sum_sum_type]
      have hL_term : ∑ t : Fin (r j.castSucc),
          matEdge Φ j a (chartSplitVert hr π₀ j.castSucc (Sum.inl t)) *
            chartL hr π₀ x j.castSucc (chartSplitVert hr π₀ j.castSucc (Sum.inl t)) i =
          matEdge Φ j a (chartSplitVert hr π₀ j.castSucc (Sum.inl i)) := by
        rw [Finset.sum_eq_single i]
        · simp [chartL_inl]
        · intro t _ ht; simp [chartL_inl, ht]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      have hR_term : ∑ l : Fin (d j.castSucc - r j.castSucc),
          matEdge Φ j a (chartSplitVert hr π₀ j.castSucc (Sum.inr l)) *
            chartL hr π₀ x j.castSucc (chartSplitVert hr π₀ j.castSucc (Sum.inr l)) i =
          ∑ l : Fin (d j.castSucc - r j.castSucc),
            chartW x j a l *
              chartL hr π₀ x j.castSucc (chartSplitVert hr π₀ j.castSucc (Sum.inr l)) i := by
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        have hm : matEdge Φ j a (chartSplitVert hr π₀ j.castSucc (Sum.inr l)) = chartW x j a l := by
          dsimp only [Φ, P₀]
          rw [matEdge_apply, aeval_chartPoly]
          simp
        rw [hm]
      have hm_i : matEdge Φ j a (chartSplitVert hr π₀ j.castSucc (Sum.inl i)) =
          (chartL hr π₀ x j.succ * chartR x j) a i -
            ∑ l : Fin (d j.castSucc - r j.castSucc),
              chartW x j a l *
                chartL hr π₀ x j.castSucc (chartSplitVert hr π₀ j.castSucc (Sum.inr l)) i := by
        dsimp only [Φ, P₀]
        rw [matEdge_apply, aeval_chartPoly, Equiv.symm_apply_apply]
      rw [hL_term, hR_term, hm_i, sub_add_cancel]
    have hfactor (k : Fin (n + 1)) :
        ∃ Rprod : Matrix (Fin (r k)) (Fin (d 0)) ℂ,
          Rprod.rank = r k ∧ prefixMat d Φ k = chartL hr π₀ x k * Rprod := by
      induction k using Fin.induction with
      | zero =>
        refine ⟨(1 : Matrix (Fin (d 0)) (Fin (d 0)) ℂ).submatrix (finCongr hr.1) id, ?_, ?_⟩
        · have hsub :
              ((1 : Matrix (Fin (d 0)) (Fin (d 0)) ℂ).submatrix (finCongr hr.1) id).submatrix
                id (finCongr hr.1) = 1 := by
            ext a c; simp [Matrix.one_apply]
          exact rank_eq_card_of_det_submatrix_rows_ne_zero _ (finCongr hr.1).toEmbedding
            (by change (((1 : Matrix (Fin (d 0)) (Fin (d 0)) ℂ).submatrix (finCongr hr.1)
                  id).submatrix id (finCongr hr.1)).det ≠ 0
                rw [hsub, Matrix.det_one]; exact one_ne_zero)
        · rw [prefixMat_zero, chartL_zero]
          ext a c
          simp only [Matrix.one_apply, Matrix.mul_apply, Matrix.submatrix_apply, id_eq]
          rw [Finset.sum_eq_single ((finCongr hr.1).symm a)]
          · simp [Fin.ext_iff]
          · intro t _ ht
            by_cases h1 : (a : ℕ) = (t : ℕ)
            · exact absurd (Fin.ext (by simpa using h1.symm)) ht
            · simp [Fin.ext_iff, h1]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
      | succ j ih =>
        obtain ⟨Rprev, hRprev_rk, hRprev_eq⟩ := ih
        have hRj_rk : (chartR x j).rank = r j.succ := by
          refine rank_eq_card_of_det_submatrix_rows_ne_zero _
            (Fin.castLEEmb (hr.2.1 (Fin.castSucc_le_succ j))) ?_
          have hdet : MvPolynomial.aeval x (detR j) =
              ((chartR x j).submatrix id
                (Fin.castLEEmb (hr.2.1 (Fin.castSucc_le_succ j)))).det := by
            change (MvPolynomial.aeval x).toRingHom (detR j) = _
            dsimp only [detR]
            rw [RingHom.map_det]
            congr 1; ext a c; simp [chartR, chartX]
          rw [← hdet]
          exact hx j
        refine ⟨chartR x j * Rprev, ?_, ?_⟩
        · rw [rank_mul_eq_left_of_rank_eq_card _ _ hRprev_rk, hRj_rk]
        · rw [prefixMat_succ, hRprev_eq, ← Matrix.mul_assoc, hstep j, Matrix.mul_assoc]
    intro k
    obtain ⟨Rprod, hRprod_rk, hpref⟩ := hfactor k
    rw [hpref]
    have hL_rk : (chartL hr π₀ x k).rank = r k := by
      refine rank_eq_card_of_det_submatrix_cols_ne_zero _
        ((inlEmb _ _).trans (chartSplitVert hr π₀ k).toEmbedding) ?_
      have hm : (chartL hr π₀ x k).submatrix ((chartSplitVert hr π₀ k) ∘ Sum.inl) id = 1 := by
        ext a c
        simp only [Matrix.submatrix_apply, Function.comp_apply, id_eq, Matrix.one_apply]
        exact chartL_inl hr π₀ x k a c
      change ((chartL hr π₀ x k).submatrix ((chartSplitVert hr π₀ k) ∘ Sum.inl) id).det ≠ 0
      rw [hm, Matrix.det_one]
      exact one_ne_zero
    exact (Matrix.rank_mul_eq_right_of_rank_eq_card _ _ (by simpa using hL_rk)).trans hRprod_rk
  refine le_trans ?_ (topologicalKrullDim_subspace_mono himg_sub)
  let dim := ambientDim d - codimDelta d r
  let eParam : Fin dim ≃ DimChartParam d r :=
    (Fintype.equivFinOfCardEq (card_dimChartParam hr)).symm
  let rIdxP : DimChartParam d r → QuiverCoordIdx d := fun w ↦ match w with
    | ⟨j, Sum.inl (a', t)⟩ =>
        ⟨j, (chartSplitVert hr π₀ j.succ (Sum.inr a'),
          chartSplitVert hr π₀ j.castSucc
            (Sum.inl (Fin.castLE (hr.2.1 (Fin.castSucc_le_succ j)) t)))⟩
    | ⟨j, Sum.inr (Sum.inl (t, i))⟩ =>
        ⟨j, (chartSplitVert hr π₀ j.succ (Sum.inl t),
          chartSplitVert hr π₀ j.castSucc (Sum.inl i))⟩
    | ⟨j, Sum.inr (Sum.inr (a, l))⟩ =>
        ⟨j, (a, chartSplitVert hr π₀ j.castSucc (Sum.inr l))⟩
  have hrIdxP_inj : Function.Injective rIdxP := by
    rintro ⟨j₁, ⟨a₁', t₁⟩ | ⟨t₁, i₁⟩ | ⟨a₁, l₁⟩⟩ ⟨j₂, ⟨a₂', t₂⟩ | ⟨t₂, i₂⟩ | ⟨a₂, l₂⟩⟩ hw <;>
      have hj : j₁ = j₂ := congrArg Sigma.fst hw <;>
      subst hj <;>
      dsimp only [rIdxP] at hw <;>
      have hpair := eq_of_heq (Sigma.mk.inj_iff.1 hw).2
    · have hrow : chartSplitVert hr π₀ j₁.succ (Sum.inr a₁') =
          chartSplitVert hr π₀ j₁.succ (Sum.inr a₂') := congrArg Prod.fst hpair
      have hcol : chartSplitVert hr π₀ j₁.castSucc
            (Sum.inl (Fin.castLE (hr.2.1 (Fin.castSucc_le_succ j₁)) t₁)) =
          chartSplitVert hr π₀ j₁.castSucc
            (Sum.inl (Fin.castLE (hr.2.1 (Fin.castSucc_le_succ j₁)) t₂)) :=
        congrArg Prod.snd hpair
      have ha : a₁' = a₂' := Sum.inr.inj ((chartSplitVert hr π₀ j₁.succ).injective hrow)
      have ht : t₁ = t₂ := Fin.castLE_injective _ (Sum.inl.inj
        ((chartSplitVert hr π₀ j₁.castSucc).injective hcol))
      simp [ha, ht]
    · exact absurd ((chartSplitVert hr π₀ j₁.succ).injective (congrArg Prod.fst hpair)) (by simp)
    · exact absurd ((chartSplitVert hr π₀ j₁.castSucc).injective (congrArg Prod.snd hpair))
        (by simp)
    · exact absurd ((chartSplitVert hr π₀ j₁.succ).injective (congrArg Prod.fst hpair)) (by simp)
    · have ht : t₁ = t₂ := Sum.inl.inj ((chartSplitVert hr π₀ j₁.succ).injective
        (congrArg Prod.fst hpair))
      have hi : i₁ = i₂ := Sum.inl.inj ((chartSplitVert hr π₀ j₁.castSucc).injective
        (congrArg Prod.snd hpair))
      simp [ht, hi]
    · exact absurd ((chartSplitVert hr π₀ j₁.castSucc).injective (congrArg Prod.snd hpair))
        (by simp)
    · exact absurd ((chartSplitVert hr π₀ j₁.castSucc).injective (congrArg Prod.snd hpair))
        (by simp)
    · exact absurd ((chartSplitVert hr π₀ j₁.castSucc).injective (congrArg Prod.snd hpair))
        (by simp)
    · have ha : a₁ = a₂ := congrArg Prod.fst hpair
      have hl : l₁ = l₂ := Sum.inr.inj ((chartSplitVert hr π₀ j₁.castSucc).injective
        (congrArg Prod.snd hpair))
      simp [ha, hl]
  let rIdx : Fin dim ↪ QuiverCoordIdx d := eParam.toEmbedding.trans ⟨rIdxP, hrIdxP_inj⟩
  let cIdx : Fin dim ↪ DimChartParam d r := eParam.toEmbedding
  have hjac_mulVec (w : DimChartParam d r → ℂ) (p : DimChartParam d r) :
      ((TauCeti.jacobiMatrixAt P₀ v₀).mulVec w) (rIdxP p) = w p := by
    rw [TauCeti.jacobiMatrixAt_mulVec_apply_eq_snd_aeval]
    let φ : DimChartParam d r → TrivSqZeroExt ℂ ℂ :=
      fun s ↦ TrivSqZeroExt.inl (v₀ s) + TrivSqZeroExt.inr (w s)
    have hL_eval (k : Fin (n + 1)) (a : Fin (d k)) (t : Fin (r k)) :
        MvPolynomial.aeval φ (chartL hr π₀ (chartX d r) k a t) = chartL hr π₀ φ k a t := by
      induction k using Fin.cases with
      | zero =>
        rw [chartL_zero, chartL_zero]
        simp only [Matrix.submatrix_apply, id_eq, Matrix.one_apply]
        split_ifs <;> simp
      | succ m =>
        rw [chartL_succ, chartL_succ]
        simp only [Matrix.of_apply]
        rcases (π₀ m).symm a with t' | a'
        · dsimp only; split_ifs <;> simp
        · simp [chartX]
    have hW_inr (j : Fin n) (a : Fin (d j.succ)) (l : Fin (d j.castSucc - r j.castSucc)) :
        MvPolynomial.aeval φ (chartW (chartX d r) j a l) =
          TrivSqZeroExt.inr (w ⟨j, Sum.inr (Sum.inr (a, l))⟩) := by
      simp [chartW, chartX, φ, v₀]
    have hL_inr_inr (k : Fin (n + 1)) (l : Fin (d k - r k)) (i : Fin (r k)) :
        ∃ z : ℂ,
          chartL hr π₀ φ k (chartSplitVert hr π₀ k (Sum.inr l)) i = TrivSqZeroExt.inr z := by
      induction k using Fin.cases with
      | zero =>
        exfalso
        have hlt := l.2
        have h1 : r 0 = d 0 := hr.1
        omega
      | succ m =>
        refine ⟨w ⟨m, Sum.inl (l, i)⟩, ?_⟩
        rw [chartL_succ, chartSplitVert_succ]
        simp [φ, v₀]
    have hL_inr_prod (j : Fin n) (a : Fin (d j.succ)) (i : Fin (r j.castSucc)) :
        (∑ l : Fin (d j.castSucc - r j.castSucc),
          MvPolynomial.aeval φ (chartW (chartX d r) j a l *
            chartL hr π₀ (chartX d r) j.castSucc
              (chartSplitVert hr π₀ j.castSucc (Sum.inr l)) i)) = 0 := by
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      obtain ⟨z, hz⟩ := hL_inr_inr j.castSucc l i
      rw [map_mul, hW_inr, hL_eval, hz, TrivSqZeroExt.inr_mul_inr]
    rcases p with ⟨j, ⟨a', t⟩ | (⟨t, i⟩ | ⟨a, l⟩)⟩
    · dsimp only [rIdxP, P₀, chartPoly]
      rw [Equiv.symm_apply_apply]
      rw [map_sub, map_sum, hL_inr_prod, sub_zero]
      rw [Matrix.mul_apply, map_sum]
      simp_rw [map_mul]
      have hsum : (∑ u : Fin (r j.succ), MvPolynomial.aeval φ
            (chartL hr π₀ (chartX d r) j.succ (chartSplitVert hr π₀ j.succ (Sum.inr a')) u) *
            MvPolynomial.aeval φ (chartR (chartX d r) j u
              (Fin.castLE (hr.2.1 (Fin.castSucc_le_succ j)) t))) =
          TrivSqZeroExt.inr (w ⟨j, Sum.inl (a', t)⟩) := by
        have hterm (u : Fin (r j.succ)) :
            MvPolynomial.aeval φ
              (chartL hr π₀ (chartX d r) j.succ (chartSplitVert hr π₀ j.succ (Sum.inr a')) u) *
            MvPolynomial.aeval φ (chartR (chartX d r) j u
              (Fin.castLE (hr.2.1 (Fin.castSucc_le_succ j)) t)) =
            if u = t then TrivSqZeroExt.inr (w ⟨j, Sum.inl (a', t)⟩) else 0 := by
          rw [hL_eval, chartL_succ, chartSplitVert_succ]
          simp only [Matrix.of_apply, Equiv.symm_apply_apply, chartR, chartX, MvPolynomial.aeval_X,
            φ, v₀, Fin.val_castLE]
          by_cases hut : u = t
          · subst hut
            simp [mul_add, DualNumber.eps_mul_eps]
          · have hneq : (u : ℕ) ≠ (t : ℕ) := fun heq ↦ hut (Fin.ext heq)
            simp [hut, hneq]
        simp_rw [hterm]
        simp
      rw [hsum]
      rfl
    · dsimp only [rIdxP, P₀, chartPoly]
      rw [Equiv.symm_apply_apply]
      rw [map_sub, map_sum, hL_inr_prod, sub_zero]
      rw [Matrix.mul_apply, map_sum]
      simp_rw [map_mul]
      have hsum : (∑ u : Fin (r j.succ), MvPolynomial.aeval φ
            (chartL hr π₀ (chartX d r) j.succ (chartSplitVert hr π₀ j.succ (Sum.inl t)) u) *
            MvPolynomial.aeval φ (chartR (chartX d r) j u i)) =
          φ ⟨j, Sum.inr (Sum.inl (t, i))⟩ := by
        rw [Finset.sum_eq_single t]
        · rw [hL_eval, chartL_inl]; simp [chartR, chartX]
        · intro u _ hut
          rw [hL_eval, chartL_inl]; simp [hut.symm]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      rw [hsum]
      simp [φ]
    · dsimp only [rIdxP, P₀, chartPoly]
      rw [Equiv.symm_apply_apply]
      simp [chartW, chartX]
  have hdet : ((TauCeti.jacobiMatrixAt P₀ v₀).submatrix rIdx cIdx).det ≠ 0 := by
    have hm : (TauCeti.jacobiMatrixAt P₀ v₀).submatrix rIdx cIdx = 1 := by
      ext a c
      change TauCeti.jacobiMatrixAt P₀ v₀ (rIdxP (eParam a)) (eParam c) = if a = c then 1 else 0
      have hmv := hjac_mulVec (Pi.single (eParam c) 1) (eParam a)
      have hcol :
          ((TauCeti.jacobiMatrixAt P₀ v₀).mulVec (Pi.single (eParam c) 1)) (rIdxP (eParam a)) =
            TauCeti.jacobiMatrixAt P₀ v₀ (rIdxP (eParam a)) (eParam c) := by
        simp [Matrix.mulVec, dotProduct, Pi.single_apply]
      rw [← hcol, hmv, Pi.single_apply]
      split_ifs with h1 h2 h2
      · rfl
      · exact absurd (eParam.injective h1) h2
      · exact absurd (congrArg eParam h2) h1
      · rfl
    rw [hm, Matrix.det_one]
    exact one_ne_zero
  exact le_topologicalKrullDim_image_poly_of_det_submatrix_ne_zero P₀ hU₀_open hv₀ rIdx cIdx hdet

/-- Exact topological Krull dimension of each nonempty rank stratum `H_{\vec d}(\vec r)`:
`dim H_{\vec d}(\vec r) = ambientDim d - codimDelta d r` (`symm.tex` lines 58–62). -/
theorem topologicalKrullDim_zariski_rankStratum {n : ℕ} (V : Fin (n + 1) → Type*)
    [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)] [∀ j, FiniteDimensional ℂ (V j)]
    {r : Fin (n + 1) → ℕ} (hr : IsAdmissibleRankSeq (fun j ↦ Module.finrank ℂ (V j)) r) :
    @topologicalKrullDim {A : QuiverRep V // A ∈ rankStratum V r}
        (@instTopologicalSpaceSubtype _ _ (Module.zariskiTopology ℂ (QuiverRep V))) =
      ((ambientDim (fun j ↦ Module.finrank ℂ (V j)) -
        codimDelta (fun j ↦ Module.finrank ℂ (V j)) r : ℕ) : WithBot ℕ∞) := by
  let _ : TopologicalSpace (QuiverRep V) := Module.zariskiTopology ℂ (QuiverRep V)
  refine le_antisymm ?_ (le_topologicalKrullDim_zariski_rankStratum V hr)
  exact (topologicalKrullDim_subspace_mono subset_closure).trans
    (topologicalKrullDim_zariski_closure_rankStratum_le V hr)

/-- Exact topological Krull dimension of the Zariski closure of `H_{\vec d}(\vec r)`:
`dim (closure H_{\vec d}(\vec r)) = ambientDim d - codimDelta d r` (`symm.tex` lines 58–62). -/
theorem topologicalKrullDim_zariski_closure_rankStratum {n : ℕ} (V : Fin (n + 1) → Type*)
    [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)] [∀ j, FiniteDimensional ℂ (V j)]
    {r : Fin (n + 1) → ℕ} (hr : IsAdmissibleRankSeq (fun j ↦ Module.finrank ℂ (V j)) r) :
    @topologicalKrullDim
        {A : QuiverRep V // A ∈ @closure (QuiverRep V) (Module.zariskiTopology ℂ (QuiverRep V))
          (rankStratum V r)}
        (@instTopologicalSpaceSubtype _ _ (Module.zariskiTopology ℂ (QuiverRep V))) =
      ((ambientDim (fun j ↦ Module.finrank ℂ (V j)) -
        codimDelta (fun j ↦ Module.finrank ℂ (V j)) r : ℕ) : WithBot ℕ∞) := by
  let _ : TopologicalSpace (QuiverRep V) := Module.zariskiTopology ℂ (QuiverRep V)
  refine le_antisymm (topologicalKrullDim_zariski_closure_rankStratum_le V hr) ?_
  exact (le_topologicalKrullDim_zariski_rankStratum V hr).trans
    (topologicalKrullDim_subspace_mono subset_closure)

end Dimension

end Papers.arxiv_2607_09386
