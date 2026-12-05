/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Zhang, Jia-Yin Peng, Bing-Zhao Li,
   "Graph Fractional Fourier Transform: A Unified and Efficient Sampling Theory",
   arXiv:2605.26180 (v1), https://arxiv.org/abs/2605.26180v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_26180.LocalizationError
public import Papers.arxiv_2605_26180.CutoffAndErrorCriteria
public import Papers.arxiv_2605_26180.LocalizedBasisCriteria
public import Papers.arxiv_2605_26180.FastSampling

import PaperLib.NumericalAnalysis.LinearAlgebra.RandomizedSketching
import Mathlib.Tactic.FinCases
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Connected-Graph Framework Witnesses and Source Counterexamples

Joint intended-domain non-vacuity witnesses on the connected 4-cycle graph `C₄` (`cycle4Graph`)
with its exact dyadic-rational unitary Laplacian Graph Fourier Transform (`cycle4Gft`), together
with compiling simple-graph counterexamples on `C₄` and `K₄` (`(⊤ : SimpleGraph (Fin 4))`) for
discrepancies documented in `README.md#formalization-notes` (`arXiv:2605.26180v1`; see also
`Papers.arxiv_2605_26180.SamplingErrata`).

## Main declarations

* `cycle4Graph`, `cycle4Graph_adj`, `cycle4Weighted`, `cycle4Weighted_def`,
  `cycle4Graph_connected`, `cycle4Gft`, `cycle4Gft_eq_of`, `cycle4Gft_conjTranspose`,
  `cycle4_laplacian_spectralDecomp`, `cycle4_joint_sampling_framework_witness`.
* `k4Graph_connected`, `k4GftA`, `k4_laplacian_spectralDecomp_A`, `k4GftB`, `k4GftB_eq_of`,
  `k4_laplacian_spectralDecomp_B`, `errata_thm3_out_of_band_counterexample`,
  `errata_eq_maxtrace_spectral_vs_trace_counterexample`,
  `errata_eq_det_full_cov_zero_counterexample`, `errata_eq_y1_argmin_vs_argmax_counterexample`,
  `errata_sec4_3_unsquared_singularValues_and_oversampled_pinv`.

## Source correspondence & errata

* `elsarticle-template.tex`: Sections 2–5, Table 1, Appendix C, and
  `README.md#formalization-notes`.
-/

public section
noncomputable section

open Complex Matrix SimpleGraph PaperLib.SimpleGraph
open scoped ComplexOrder InnerProductSpace Matrix.Norms.L2Operator

namespace Papers.arxiv_2605_26180

/-! ### 1. Submatrix Helpers and the Connected 4-Cycle Graph Carrier -/

private def pairEquiv {a b : Fin 4} (hab : a ≠ b) : Fin 2 ≃ ({a, b} : Finset (Fin 4)) where
  toFun i := if i = 0 then ⟨a, by simp⟩ else ⟨b, by simp⟩
  invFun x := if x.1 = a then 0 else 1
  left_inv i := by fin_cases i <;> simp [hab.symm]
  right_inv x := by
    rcases Finset.mem_insert.mp x.2 with hx | hx
    · ext; simp [hx]
    · rw [Finset.mem_singleton] at hx; ext; simp [hx, hab.symm]

@[simp] private lemma pairEquiv_zero {a b : Fin 4} (h : a ≠ b) : ((pairEquiv h) 0).1 = a := rfl
@[simp] private lemma pairEquiv_one {a b : Fin 4} (h : a ≠ b) : ((pairEquiv h) 1).1 = b := rfl

private lemma permitsPerfectRecovery_pair {Fα : unitaryGroup (Fin 4) ℂ} {s₀ s₁ f₀ f₁ : Fin 4}
    (hs : s₀ ≠ s₁) (hf : f₀ ≠ f₁)
    (hdet : (Fα : Matrix (Fin 4) (Fin 4) ℂ)ᴴ s₀ f₀ * (Fα : Matrix (Fin 4) (Fin 4) ℂ)ᴴ s₁ f₁ -
      (Fα : Matrix (Fin 4) (Fin 4) ℂ)ᴴ s₀ f₁ * (Fα : Matrix (Fin 4) (Fin 4) ℂ)ᴴ s₁ f₀ ≠ 0) :
    PermitsPerfectRecovery Fα {s₀, s₁} {f₀, f₁} := by
  rw [permitsPerfectRecovery_iff_injective_submatrixSlice]
  let eS := pairEquiv hs; let eF := pairEquiv hf
  let B := (submatrixSlice (Fα : Matrix (Fin 4) (Fin 4) ℂ)ᴴ {s₀, s₁} {f₀, f₁}).submatrix eS eF
  have hBdet : B.det ≠ 0 := by simpa [B, eS, eF, Matrix.det_fin_two] using hdet
  have hinjB : Function.Injective B.mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det B).mpr hBdet.isUnit)
  intro x y hxy; refine eF.surjective.right_cancellable.mp (hinjB (funext fun i ↦ ?_))
  have hi := congrFun hxy (eS i)
  simp only [B, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Function.comp_apply] at hi ⊢
  exact (eF.sum_comp (fun f ↦ submatrixSlice (Fα : Matrix (Fin 4) (Fin 4) ℂ)ᴴ _ _ (eS i) f *
    x f)).trans (hi.trans (eF.sum_comp (fun f ↦
      submatrixSlice (Fα : Matrix (Fin 4) (Fin 4) ℂ)ᴴ _ _ (eS i) f * y f)).symm)

private lemma permitsPerfectRecovery_singleton {Fα : unitaryGroup (Fin 4) ℂ}
    {S : Finset (Fin 4)} {s f : Fin 4} (hs : s ∈ S)
    (hne : (Fα : Matrix (Fin 4) (Fin 4) ℂ)ᴴ s f ≠ 0) : PermitsPerfectRecovery Fα S {f} := by
  rw [permitsPerfectRecovery_iff_injective_submatrixSlice]; intro x y hxy; ext f₀
  let fStar : ({f} : Finset (Fin 4)) := ⟨f, Finset.mem_singleton_self f⟩
  rw [Subsingleton.elim f₀ fStar]; have hs0 := congrFun hxy ⟨s, hs⟩
  simp only [Matrix.mulVec, dotProduct] at hs0
  rw [Finset.sum_eq_single fStar (fun g _ hg ↦ (hg (Subsingleton.elim g fStar)).elim)
      (fun h ↦ (h (Finset.mem_univ _)).elim),
    Finset.sum_eq_single fStar (fun g _ hg ↦ (hg (Subsingleton.elim g fStar)).elim)
      (fun h ↦ (h (Finset.mem_univ _)).elim)] at hs0
  exact mul_left_cancel₀ (by simpa [fStar] using hne) hs0

private lemma trace_submatrixSlice_pair (A : Matrix (Fin 4) (Fin 4) ℂ) {a b : Fin 4} (h : a ≠ b) :
    (submatrixSlice A {a, b} {a, b}).trace = A a a + A b b := by
  rw [Matrix.trace, ← (pairEquiv h).sum_comp, Fin.sum_univ_two]; simp

private lemma det_submatrixSlice_pair (A : Matrix (Fin 4) (Fin 4) ℂ) {a b : Fin 4} (h : a ≠ b) :
    (submatrixSlice A {a, b} {a, b}).det = A a a * A b b - A a b * A b a := by
  rw [← Matrix.det_reindex_self (pairEquiv h).symm, Matrix.det_fin_two]; simp

private lemma trace_inv_submatrixSlice_pair {A : Matrix (Fin 4) (Fin 4) ℂ} {a b : Fin 4}
    (hab : a ≠ b) (hdet : A a a * A b b - A a b * A b a ≠ 0) :
    ((submatrixSlice A {a, b} {a, b})⁻¹).trace =
      (A a a + A b b) / (A a a * A b b - A a b * A b a) := by
  let e := pairEquiv hab; let B := submatrixSlice A {a, b} {a, b}; let B₀ := B.submatrix e e
  let d : ℂ := A a a * A b b - A a b * A b a
  let N₀ : Matrix (Fin 2) (Fin 2) ℂ := d⁻¹ • Matrix.of ![![A b b, -A a b], ![-A b a, A a a]]
  have hBdet : IsUnit B.det := (det_submatrixSlice_pair A hab ▸ hdet).isUnit
  have hmul₀ : B₀ * N₀ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [B₀, B, N₀, e, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp [d, hdet] <;> ring
  have h1 : B₀ * (B⁻¹.submatrix e e) = 1 := by
    ext i j; have hij := congrFun (congrFun (B.mul_nonsing_inv hBdet) (e i)) (e j)
    simp only [B₀, Matrix.mul_apply, Matrix.submatrix_apply, ← e.sum_comp,
      Matrix.one_apply, e.injective.eq_iff] at hij ⊢; exact hij
  have hdet₀ : IsUnit B₀.det := by simpa [B₀] using hBdet
  have hsub_inv : B⁻¹.submatrix e e = N₀ := by
    rw [← Matrix.one_mul (B⁻¹.submatrix e e), ← B₀.nonsing_inv_mul hdet₀, Matrix.mul_assoc, h1,
      ← hmul₀, ← Matrix.mul_assoc, B₀.nonsing_inv_mul hdet₀, Matrix.one_mul]
  have htr : (B⁻¹).trace = ∑ i : Fin 2, (B⁻¹.submatrix e e) i i := by
    rw [Matrix.trace, ← e.sum_comp]; rfl
  rw [htr, hsub_inv, Fin.sum_univ_two]; simp [N₀, div_eq_mul_inv]; ring

private lemma l2_opNorm_submatrix_le {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (e : α ≃ β) (M : Matrix β β ℂ) : ‖M.submatrix e e‖ ≤ ‖M‖ := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg M) fun x ↦ ?_
  let y : EuclideanSpace ℂ β := WithLp.toLp 2 (x.ofLp ∘ e.symm)
  have hy : ‖y‖ ^ 2 = ‖x‖ ^ 2 := by
    simp_rw [EuclideanSpace.norm_sq_eq]; exact e.symm.sum_comp (fun a ↦ ‖x.ofLp a‖ ^ 2)
  have hMy : ‖(M.submatrix e e).toEuclideanLin x‖ ^ 2 = ‖M.toEuclideanLin y‖ ^ 2 := by
    simp_rw [EuclideanSpace.norm_sq_eq]; rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun a _ ↦ congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) ?_
    change (M.submatrix e e *ᵥ x.ofLp) a = (M *ᵥ y.ofLp) (e a)
    simpa [Matrix.mulVec, dotProduct, y] using
      (e.symm.sum_comp (fun a' ↦ M (e a) (e a') * x.ofLp a')).symm
  have hy0 : ‖y‖ = ‖x‖ := by nlinarith [norm_nonneg y, norm_nonneg x]
  have hm0 : ‖(M.submatrix e e).toEuclideanLin x‖ = ‖M.toEuclideanLin y‖ := by
    nlinarith [norm_nonneg ((M.submatrix e e).toEuclideanLin x), norm_nonneg (M.toEuclideanLin y)]
  rw [Matrix.toEuclideanCLM_apply, hm0, ← hy0]
  simpa only [Matrix.toEuclideanCLM_apply, Matrix.l2_opNorm_toEuclideanCLM] using
    ContinuousLinearMap.le_opNorm (Matrix.toEuclideanCLM (n := β) (𝕜 := ℂ) M) y

private lemma l2_opNorm_submatrix_equiv {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (e : α ≃ β) (M : Matrix β β ℂ) : ‖M.submatrix e e‖ = ‖M‖ :=
  le_antisymm (l2_opNorm_submatrix_le e M)
    (by simpa [Matrix.submatrix_submatrix] using l2_opNorm_submatrix_le e.symm (M.submatrix e e))

private lemma minSingularValue_submatrixSlice_singleton (A : Matrix (Fin 4) (Fin 4) ℂ)
    (y f : Fin 4) :
    (submatrixSlice A ({y} : Finset (Fin 4)) ({f} : Finset (Fin 4))).minSingularValue =
      ‖A y f‖ := by
  let Sy : Finset (Fin 4) := {y}; let Sf : Finset (Fin 4) := {f}
  let M : Matrix Sy Sf ℂ := submatrixSlice A Sy Sf
  let u : EuclideanSpace ℂ Sf := WithLp.toLp 2 (fun _ ↦ 1)
  have hcard : Fintype.card Sf = 1 := by simp [Sf]
  have hu : ‖u‖ = 1 := by
    nlinarith [norm_nonneg u, show ‖u‖ ^ 2 = 1 by rw [EuclideanSpace.norm_sq_eq]; simp [u, Sf]]
  let y₀ : Sy := ⟨y, Finset.mem_singleton_self y⟩; let f₀ : Sf := ⟨f, Finset.mem_singleton_self f⟩
  have hsq : ‖M.toEuclideanLin u‖ ^ 2 = ‖A y f‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single y₀
      (fun z _ hz ↦ (hz (Subsingleton.elim z y₀)).elim) (fun h ↦ (h (Finset.mem_univ _)).elim)]
    change ‖(M *ᵥ u.ofLp) y₀‖ ^ 2 = ‖A y f‖ ^ 2
    simp only [Matrix.mulVec, dotProduct, u, Finset.sum_eq_single f₀
      (fun g _ hg ↦ (hg (Subsingleton.elim g f₀)).elim) (fun h ↦ (h (Finset.mem_univ _)).elim)]
    simp [M, y₀, f₀]
  rw [Matrix.minSingularValue_def, hcard, Nat.sub_self,
    M.toEuclideanLin.singularValues_eq_single_of_finrank_eq_one
      (by rw [finrank_euclideanSpace, hcard]) hu, Finsupp.single_eq_same]
  nlinarith [norm_nonneg (M.toEuclideanLin u), norm_nonneg (A y f)]

private lemma spectralLimiting_apply_fin4 (Fα : unitaryGroup (Fin 4) ℂ) (F : Finset (Fin 4))
    (u v : Fin 4) : spectralLimiting Fα F u v =
      ∑ l : Fin 4, ((if l ∈ F then (1 : ℝ) else 0 : ℝ) : ℂ) *
        star ((Fα : Matrix (Fin 4) (Fin 4) ℂ) l u) * (Fα : Matrix (Fin 4) (Fin 4) ℂ) l v := by
  rw [← fracLocalizationMatrix_indicator, fracLocalizationMatrix_apply]

private lemma pair_frob_and_singularValues {Fα : unitaryGroup (Fin 4) ℂ} {a b : Fin 4}
    {F : Finset (Fin 4)} (hab : a ≠ b) (hF : F.card = 2)
    (hrec : PermitsPerfectRecovery Fα {a, b} F) {p q r : ℝ} (hq : 0 < q) (hr : 0 < r)
    (hnum : RCLike.re (spectralLimiting Fα F a a + spectralLimiting Fα F b b) = p ∧
      spectralLimiting Fα F a a * spectralLimiting Fα F b b -
        spectralLimiting Fα F a b * spectralLimiting Fα F b a ≠ 0 ∧
      RCLike.re ((spectralLimiting Fα F a a + spectralLimiting Fα F b b) /
        (spectralLimiting Fα F a a * spectralLimiting Fα F b b -
          spectralLimiting Fα F a b * spectralLimiting Fα F b a)) = q ∧ p = q * r ^ 2) :
    let M := vertexLimiting F * (Fα : Matrix (Fin 4) (Fin 4) ℂ) * vertexLimiting {a, b}
    frobNorm M = Real.sqrt p ∧ frobNorm M.pinv = Real.sqrt q ∧
      (∑ i : Fin F.card, M.toEuclideanLin.singularValues i) = Real.sqrt (p + 2 * r) ∧
      (∑ i : Fin F.card, (M.toEuclideanLin.singularValues i)⁻¹) = Real.sqrt (q + 2 / r) := by
  dsimp only
  let M := vertexLimiting F * (Fα : Matrix (Fin 4) (Fin 4) ℂ) * vertexLimiting {a, b}
  have hS : ({a, b} : Finset (Fin 4)).card = 2 := Finset.card_pair hab
  have hfM : frobNorm M ^ 2 = p := (frobNorm_sq_vertexLimiting_mul_eq_re_trace Fα {a, b} F).trans
    (by rw [trace_submatrixSlice_pair _ hab]; exact hnum.1)
  have hfP : frobNorm M.pinv ^ 2 = q :=
    (frobNorm_sq_pinv_vertexLimiting_mul_eq_re_trace_inv (hS.trans hF.symm) hrec).trans
      (by rw [trace_inv_submatrixSlice_pair hab hnum.2.1]; exact hnum.2.2.1)
  let e : Fin 2 ≃ Fin F.card := (finCongr hF).symm
  let x := M.toEuclideanLin.singularValues (e 0); let y := M.toEuclideanLin.singularValues (e 1)
  have hx : 0 < x := singularValues_vertexLimiting_mul_pos hrec (e 0).2
  have hy : 0 < y := singularValues_vertexLimiting_mul_pos hrec (e 1).2
  have hsum_sq : x ^ 2 + y ^ 2 = p := by
    simpa only [← e.sum_comp, Fin.sum_univ_two] using
      (frobNorm_sq_vertexLimiting_mul_eq_sum_sq Fα {a, b} F).symm.trans hfM
  have hsum_inv_sq : x⁻¹ ^ 2 + y⁻¹ ^ 2 = q := by
    simpa only [← e.sum_comp, Fin.sum_univ_two] using
      (frobNorm_sq_pinv_vertexLimiting_mul_eq_sum_inv_sq hrec).symm.trans hfP
  have hxy : x * y = r := by
    have hrel : q * (x * y) ^ 2 = p := by
      rw [← hsum_sq, ← hsum_inv_sq]; field_simp [hx.ne', hy.ne']; ring
    nlinarith [mul_pos hx hy, mul_left_cancel₀ hq.ne' (hrel.trans hnum.2.2.2)]
  have hs1 : (x + y) ^ 2 = p + 2 * r := by nlinarith
  have hs2 : (x⁻¹ + y⁻¹) ^ 2 = q + 2 / r := by
    calc (x⁻¹ + y⁻¹) ^ 2 = (x⁻¹ ^ 2 + y⁻¹ ^ 2) + 2 * (x * y)⁻¹ := by rw [mul_inv]; ring
      _ = q + 2 / r := by rw [hsum_inv_sq, hxy]; ring
  rw [← e.sum_comp, ← e.sum_comp, Fin.sum_univ_two, Fin.sum_univ_two]
  exact ⟨by rw [← hfM, Real.sqrt_sq (frobNorm_nonneg M)],
    by rw [← hfP, Real.sqrt_sq (frobNorm_nonneg M.pinv)],
    by rw [← hs1, Real.sqrt_sq (by positivity)], by rw [← hs2, Real.sqrt_sq (by positivity)]⟩

/-- Undirected 4-cycle graph on `Fin 4` with cyclic adjacency `j = i + 1` or `i = j + 1`. -/
def cycle4Graph : SimpleGraph (Fin 4) where
  Adj i j := i ≠ j ∧ (j = i + 1 ∨ i = j + 1)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization for `cycle4Graph`. -/
@[simp] theorem cycle4Graph_adj (i j : Fin 4) :
    cycle4Graph.Adj i j ↔ i ≠ j ∧ (j = i + 1 ∨ i = j + 1) := Iff.rfl

private instance instDecidableRelCycle4Adj : DecidableRel cycle4Graph.Adj :=
  fun i j ↦ inferInstanceAs (Decidable (i ≠ j ∧ (j = i + 1 ∨ i = j + 1)))

/-- Canonical unit-weight promotion of `cycle4Graph` to `SimpleGraph.WeightedGraph (Fin 4)`. -/
def cycle4Weighted : WeightedGraph (Fin 4) := WeightedGraph.ofSimpleGraph cycle4Graph

/-- Definitional expansion of `cycle4Weighted`. -/
theorem cycle4Weighted_def : cycle4Weighted = WeightedGraph.ofSimpleGraph cycle4Graph := by
  rw [cycle4Weighted]

/-- The 4-cycle graph `cycle4Graph` is connected. -/
theorem cycle4Graph_connected : cycle4Graph.Connected := by
  have h01 : cycle4Graph.Adj 0 1 := ⟨by decide, Or.inl rfl⟩
  have h0 : ∀ w : Fin 4, cycle4Graph.Reachable 0 w := fun w ↦ by
    fin_cases w
    · exact SimpleGraph.Reachable.refl 0
    · exact h01.reachable
    · exact h01.reachable.trans (SimpleGraph.Adj.reachable ⟨by decide, Or.inl rfl⟩)
    · exact SimpleGraph.Adj.reachable ⟨by decide, Or.inr rfl⟩
  exact ⟨fun u v ↦ (h0 u).symm.trans (h0 v)⟩

private def cycle4GftMat : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of
  ![![(1 / 2 : ℂ), 1 / 2, 1 / 2, 1 / 2], ![(1 / 2 : ℂ), 1 / 2, -1 / 2, -1 / 2],
    ![(1 / 2 : ℂ), -1 / 2, -1 / 2, 1 / 2], ![(1 / 2 : ℂ), -1 / 2, 1 / 2, -1 / 2]]

private lemma cycle4GftMat_mem_unitary : cycle4GftMat ∈ unitaryGroup (Fin 4) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [cycle4GftMat, Matrix.mul_apply, Fin.sum_univ_four, Matrix.star_eq_conjTranspose,
      map_ofNat] <;> norm_num

/-- Exact dyadic-rational unitary Graph Fourier Transform eigenbasis of `cycle4Weighted`. -/
def cycle4Gft : unitaryGroup (Fin 4) ℂ := ⟨cycle4GftMat, cycle4GftMat_mem_unitary⟩

@[simp] private lemma cycle4Gft_coe : (cycle4Gft : Matrix (Fin 4) (Fin 4) ℂ) = cycle4GftMat := rfl

/-- Explicit rational unitary matrix entries of `cycle4Gft`. -/
theorem cycle4Gft_eq_of :
    (cycle4Gft : Matrix (Fin 4) (Fin 4) ℂ) = Matrix.of
      ![![(1 / 2 : ℂ), 1 / 2, 1 / 2, 1 / 2], ![(1 / 2 : ℂ), 1 / 2, -1 / 2, -1 / 2],
        ![(1 / 2 : ℂ), -1 / 2, -1 / 2, 1 / 2], ![(1 / 2 : ℂ), -1 / 2, 1 / 2, -1 / 2]] := by
  rw [cycle4Gft_coe, cycle4GftMat]

/-- The unitary eigenbasis `cycle4Gft` is real symmetric and equals its conjugate transpose. -/
theorem cycle4Gft_conjTranspose :
    (cycle4Gft : Matrix (Fin 4) (Fin 4) ℂ)ᴴ = (cycle4Gft : Matrix (Fin 4) (Fin 4) ℂ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [cycle4Gft, cycle4GftMat]

/-- Spectral diagonalization of the complexified `C₄` Laplacian by `cycle4Gft`. -/
theorem cycle4_laplacian_spectralDecomp :
    cycle4Weighted.laplacian.map Complex.ofReal =
      (cycle4Gft : Matrix (Fin 4) (Fin 4) ℂ)ᴴ * diagonal ![(0 : ℂ), 2, 2, 4] *
        (cycle4Gft : Matrix (Fin 4) (Fin 4) ℂ) := by
  rw [weightedLaplacian_eq_sub, cycle4Gft_conjTranspose]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [cycle4Weighted_def, weightedDegreeMatrix_apply, weightedDegree_apply,
      WeightedGraph.weightMatrix_apply, WeightedGraph.ofSimpleGraph_weight_def, cycle4Gft,
      cycle4GftMat, Matrix.vecMul_diagonal, Matrix.mul_apply, Fin.sum_univ_four] <;>
    norm_num <;> norm_cast

/-! ### 2. Joint Non-Vacuity of the Sampling Framework on the 4-Cycle -/

/-- Joint intended-domain witness on `cycle4Graph` instantiating simultaneous localization,
unrecoverable and recoverable sampling sets (critical and oversampled), exact localization-based
bandlimited recovery, positive-definite shift submatrix and cutoff frequency on the unshifted
Laplacian, positive localized volume determinant, and greedy coverage selection cardinality. -/
theorem cycle4_joint_sampling_framework_witness :
    let F : Finset (Fin 4) := {0, 1}; let S : Finset (Fin 4) := {0, 2}
    let S_over : Finset (Fin 4) := {0, 1, 2}; let w : Fin 4 → ℝ := ![2, 1, 0, 0]
    let x : EuclideanSpace ℂ (Fin 4) := WithLp.toLp 2 ![1, 1, 0, 0]
    cycle4Graph.Connected ∧ cycle4Weighted.laplacian.map Complex.ofReal =
        (cycle4Gft : Matrix (Fin 4) (Fin 4) ℂ)ᴴ * diagonal ![(0 : ℂ), 2, 2, 4] *
          (cycle4Gft : Matrix (Fin 4) (Fin 4) ℂ) ∧
      ‖spectralLimiting cycle4Gft F * vertexLimiting {2, 3}‖ = 1 ∧
      ¬ PermitsPerfectRecovery cycle4Gft {0, 1} F ∧
      ‖spectralLimiting cycle4Gft F * vertexLimitingCompl {0, 1}‖ = 1 ∧
      PermitsPerfectRecovery cycle4Gft S F ∧ PermitsPerfectRecovery cycle4Gft S_over F ∧
      ‖spectralLimiting cycle4Gft F * vertexLimitingCompl S‖ < 1 ∧
      x ≠ 0 ∧ IsFracBandlimited cycle4Gft F x ∧
      Nat.card {i : Fin 4 // ((cycle4Gft : Matrix (Fin 4) (Fin 4) ℂ) *ᵥ x.ofLp) i ≠ 0} = 2 ∧
      (locReconFull cycle4Gft w S).toEuclideanLin ((vertexLimiting S).toEuclideanLin x) = x ∧
      (cutoffSubmatrix cycle4Gft ![0, 2, 2, 4] 1 1 S).PosDef ∧
      0 < cutoffFreq cycle4Gft ![0, 2, 2, 4] 1 1 S ∧
      0 < RCLike.re (submatrixSlice (spectralLimiting cycle4Gft F) S S).det ∧
      (maxCovGreedySample cycle4Gft w 1 2).card = 2 := by
  dsimp only; let F : Finset (Fin 4) := {0, 1}; let S : Finset (Fin 4) := {0, 2}
  let w : Fin 4 → ℝ := ![2, 1, 0, 0]
  let x : EuclideanSpace ℂ (Fin 4) := WithLp.toLp 2 ![1, 1, 0, 0]
  let uLoc : EuclideanSpace ℂ (Fin 4) := WithLp.toLp 2 ![0, 0, 1, 1]
  have huLoc_ne : uLoc ≠ 0 := fun h ↦ by simpa [uLoc] using congrFun (congrArg WithLp.ofLp h) 2
  have huLoc_V : IsVertexLimited {2, 3} uLoc := by
    rw [isVertexLimited_iff_support]; intro v hv; fin_cases v <;> simp [uLoc] at hv ⊢
  have huLoc_F : IsFracBandlimited cycle4Gft F uLoc := by
    rw [isFracBandlimited_iff_spectrum_support]; intro k hk; fin_cases k <;>
      simp [F, cycle4Gft, cycle4GftMat, uLoc, Matrix.mulVec, dotProduct,
        Fin.sum_univ_four] at hk ⊢ <;> norm_num
  have hnorm_loc : ‖spectralLimiting cycle4Gft F * vertexLimiting {2, 3}‖ = 1 :=
    (thm1_perfectLocalization_iff cycle4Gft {2, 3} F).mp ⟨uLoc, huLoc_ne, huLoc_V, huLoc_F⟩
  have hnorm_bad : ‖spectralLimiting cycle4Gft F * vertexLimitingCompl {0, 1}‖ = 1 := by
    rw [vertexLimitingCompl_eq_vertexLimiting_sdiff,
      show (Finset.univ \ {0, 1} : Finset (Fin 4)) = {2, 3} by decide, hnorm_loc]
  have hrec_S : PermitsPerfectRecovery cycle4Gft S F := permitsPerfectRecovery_pair
    (by decide) (by decide)
    (by rw [cycle4Gft_conjTranspose]; simp [cycle4Gft, cycle4GftMat]; norm_num)
  have hx_ne : x ≠ 0 := fun h ↦ by simpa [x] using congrFun (congrArg WithLp.ofLp h) 0
  have hx_spec : (cycle4Gft : Matrix (Fin 4) (Fin 4) ℂ) *ᵥ x.ofLp = ![(1 : ℂ), 1, 0, 0] := by
    ext k; fin_cases k <;>
      simp [cycle4Gft, cycle4GftMat, x, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> norm_num
  have hx_bl : IsFracBandlimited cycle4Gft F x := by
    rw [isFracBandlimited_iff_spectrum_support, hx_spec]
    intro k hk; fin_cases k <;> simp [F] at hk ⊢
  have hx_supp :
      Nat.card {i : Fin 4 // ((cycle4Gft : Matrix (Fin 4) (Fin 4) ℂ) *ᵥ x.ofLp) i ≠ 0} = 2 := by
    have hiff : ∀ i : Fin 4, (![(1 : ℂ), 1, 0, 0] : Fin 4 → ℂ) i ≠ 0 ↔ i ∈ F := fun i ↦ by
      fin_cases i <;> simp [F]
    rw [hx_spec, Nat.card_congr (Equiv.subtypeEquivRight hiff), Nat.card_eq_fintype_card,
      Fintype.card_coe]; decide
  have hw_pos : ∀ i ∈ F, 0 < w i := fun i hi ↦ by fin_cases i <;> simp [F, w] at hi ⊢
  have hw_zero : ∀ i ∉ F, w i = 0 := fun i hi ↦ by fin_cases i <;> simp [F, w] at hi ⊢
  have hposDef_cut : (cutoffSubmatrix cycle4Gft ![0, 2, 2, 4] 1 1 S).PosDef := by
    refine (posSemidef_cutoffSubmatrix _ ![0, 2, 2, 4] 1 1 S).posDef_iff_det_ne_zero.mpr ?_
    rw [cutoffSubmatrix_def, show (Finset.univ \ S : Finset (Fin 4)) = {1, 3} by decide,
      fracShiftMatrix_pow_even, det_submatrixSlice_pair _ (by decide)]
    simp only [fracLocalizationMatrix_apply, Fin.sum_univ_four, cycle4Gft_coe, cycle4GftMat,
      Real.rpow_one]; norm_num
  exact ⟨cycle4Graph_connected, cycle4_laplacian_spectralDecomp, hnorm_loc,
    by rw [thm2_perfectRecovery_iff, hnorm_bad]; exact lt_irrefl 1, hnorm_bad, hrec_S,
    hrec_S.subset (by decide), (thm2_perfectRecovery_iff cycle4Gft S F).mp hrec_S, hx_ne, hx_bl,
    hx_supp, (thm3_localization_reconstruct_eq hrec_S hw_pos hw_zero hx_bl).1, hposDef_cut,
    by rw [cutoffFreq_of_ne_zero _ _ _ one_ne_zero]
       exact Real.rpow_pos_of_pos (cutoffMinEig_pos_of_posDef hposDef_cut (by decide)) _,
    re_det_submatrixSlice_spectralLimiting_pos (by decide) hrec_S,
    by rw [card_maxCovGreedySample]; decide⟩

/-! ### 3. Complete-Graph Eigenbases and Source Discrepancy Counterexamples -/

/-- The complete simple graph `(⊤ : SimpleGraph (Fin 4))` on four vertices is connected. -/
theorem k4Graph_connected : (⊤ : SimpleGraph (Fin 4)).Connected :=
  ⟨fun u v ↦ if h : u = v then h ▸ SimpleGraph.Reachable.refl u else SimpleGraph.Adj.reachable h⟩

private def k4GftAMat : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of
  ![![(1 / 2 : ℂ), 1 / 2, 1 / 2, 1 / 2], ![(1 / 18 : ℂ), -5 / 6, 7 / 18, 7 / 18],
    ![(-11 / 18 : ℂ), 1 / 6, 13 / 18, -5 / 18], ![(-11 / 18 : ℂ), 1 / 6, -5 / 18, 13 / 18]]

private lemma k4GftAMat_mem_unitary : k4GftAMat ∈ unitaryGroup (Fin 4) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [k4GftAMat, Matrix.mul_apply, Fin.sum_univ_four, Matrix.star_eq_conjTranspose,
      map_ofNat] <;> norm_num

/-- First exact rational unitary Graph Fourier Transform eigenbasis of `K₄`. -/
def k4GftA : unitaryGroup (Fin 4) ℂ := ⟨k4GftAMat, k4GftAMat_mem_unitary⟩

@[simp] private lemma k4GftA_coe : (k4GftA : Matrix (Fin 4) (Fin 4) ℂ) = k4GftAMat := rfl

/-- Spectral diagonalization of the complexified `K₄` Laplacian by `k4GftA`. -/
theorem k4_laplacian_spectralDecomp_A :
    (WeightedGraph.ofSimpleGraph (⊤ : SimpleGraph (Fin 4))).laplacian.map Complex.ofReal =
      (k4GftA : Matrix (Fin 4) (Fin 4) ℂ)ᴴ * diagonal ![(0 : ℂ), 4, 4, 4] *
        (k4GftA : Matrix (Fin 4) (Fin 4) ℂ) := by
  rw [WeightedGraph.ofSimpleGraph_laplacian]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, k4GftA, k4GftAMat, Matrix.mul_apply,
      Fin.sum_univ_four, map_ofNat] <;> norm_num

private def k4GftBMat : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of
  ![![(1 / 2 : ℂ), 1 / 2, 1 / 2, 1 / 2], ![(5 / 14 : ℂ), -11 / 14, -1 / 14, 1 / 2],
    ![(-11 / 14 : ℂ), -1 / 14, 5 / 14, 1 / 2], ![(-1 / 14 : ℂ), 5 / 14, -11 / 14, 1 / 2]]

private lemma k4GftBMat_mem_unitary : k4GftBMat ∈ unitaryGroup (Fin 4) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [k4GftBMat, Matrix.mul_apply, Fin.sum_univ_four, Matrix.star_eq_conjTranspose,
      map_ofNat] <;> norm_num

/-- Second exact rational unitary Graph Fourier Transform eigenbasis of `K₄`. -/
def k4GftB : unitaryGroup (Fin 4) ℂ := ⟨k4GftBMat, k4GftBMat_mem_unitary⟩

@[simp] private lemma k4GftB_coe : (k4GftB : Matrix (Fin 4) (Fin 4) ℂ) = k4GftBMat := rfl

/-- Explicit rational unitary matrix entries of `k4GftB`. -/
theorem k4GftB_eq_of :
    (k4GftB : Matrix (Fin 4) (Fin 4) ℂ) = Matrix.of
      ![![(1 / 2 : ℂ), 1 / 2, 1 / 2, 1 / 2], ![(5 / 14 : ℂ), -11 / 14, -1 / 14, 1 / 2],
        ![(-11 / 14 : ℂ), -1 / 14, 5 / 14, 1 / 2], ![(-1 / 14 : ℂ), 5 / 14, -11 / 14, 1 / 2]] := by
  rw [k4GftB_coe, k4GftBMat]

/-- Spectral diagonalization of the complexified `K₄` Laplacian by `k4GftB`. -/
theorem k4_laplacian_spectralDecomp_B :
    (WeightedGraph.ofSimpleGraph (⊤ : SimpleGraph (Fin 4))).laplacian.map Complex.ofReal =
      (k4GftB : Matrix (Fin 4) (Fin 4) ℂ)ᴴ * diagonal ![(0 : ℂ), 4, 4, 4] *
        (k4GftB : Matrix (Fin 4) (Fin 4) ℂ) := by
  rw [WeightedGraph.ofSimpleGraph_laplacian]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, k4GftB, k4GftBMat, Matrix.mul_apply,
      Fin.sum_univ_four, map_ofNat] <;> norm_num

private lemma k4GftA_rec_01_12 : PermitsPerfectRecovery k4GftA {0, 1} {1, 2} :=
  permitsPerfectRecovery_pair (by decide) (by decide) (by simp [k4GftA, k4GftAMat]; norm_num)

private lemma k4GftA_rec_13_12 : PermitsPerfectRecovery k4GftA {1, 3} {1, 2} :=
  permitsPerfectRecovery_pair (by decide) (by decide) (by simp [k4GftA, k4GftAMat]; norm_num)

/-- Connected-graph counterexample on `cycle4Graph` where strictly positive out-of-band filter
weights `w i = (1 + δ_i)⁻¹` yield a Hermitian positive-definite localization operator whose
reconstruction on `S = {0, 2}` fails to recover `x = (1, 1, 1, 1)` (`x_R(1) = 2 / 3 ≠ 1`). -/
theorem errata_thm3_out_of_band_counterexample :
    let F : Finset (Fin 4) := {0}; let S : Finset (Fin 4) := {0, 2}
    let w : Fin 4 → ℝ := fun i ↦ (1 + (![0, 2, 2, 4] : Fin 4 → ℝ) i)⁻¹
    let x : EuclideanSpace ℂ (Fin 4) := WithLp.toLp 2 ![1, 1, 1, 1]
    cycle4Graph.Connected ∧ F.card ≤ S.card ∧ S.card < Fintype.card (Fin 4) ∧
      PermitsPerfectRecovery cycle4Gft S F ∧ (∀ i : Fin 4, 0 < w i) ∧
      (fracLocalizationMatrix cycle4Gft w).IsHermitian ∧
      (fracLocalizationMatrix cycle4Gft w).PosDef ∧ x ≠ 0 ∧ IsFracBandlimited cycle4Gft F x ∧
      ((locReconFull cycle4Gft w S).toEuclideanLin ((vertexLimiting S).toEuclideanLin x)).ofLp 1 =
        (2 / 3 : ℂ) ∧
      (locReconFull cycle4Gft w S).toEuclideanLin ((vertexLimiting S).toEuclideanLin x) ≠ x := by
  dsimp only; let F : Finset (Fin 4) := {0}; let S : Finset (Fin 4) := {0, 2}
  let w : Fin 4 → ℝ := fun i ↦ (1 + (![0, 2, 2, 4] : Fin 4 → ℝ) i)⁻¹
  let x : EuclideanSpace ℂ (Fin 4) := WithLp.toLp 2 ![1, 1, 1, 1]
  let T : Matrix (Fin 4) (Fin 4) ℂ := fracLocalizationMatrix cycle4Gft w
  have hrec : PermitsPerfectRecovery cycle4Gft S F := permitsPerfectRecovery_singleton (s := 0)
    (by decide) (by rw [cycle4Gft_conjTranspose]; simp [cycle4Gft, cycle4GftMat])
  have hw_pos : ∀ i : Fin 4, 0 < w i := fun i ↦ by fin_cases i <;> norm_num [w]
  have hT_pd : T.PosDef := by
    refine (posSemidef_fracLocalizationMatrix cycle4Gft
      (fun i ↦ (hw_pos i).le)).posDef_iff_det_ne_zero.mpr ?_
    have hU : (cycle4Gft : Matrix (Fin 4) (Fin 4) ℂ).det ≠ 0 := by
      have h1 := congrArg Matrix.det (show (cycle4Gft : Matrix (Fin 4) (Fin 4) ℂ) *
          (cycle4Gft : Matrix (Fin 4) (Fin 4) ℂ)ᴴ = 1 by
        simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp cycle4Gft.2)
      rw [Matrix.det_mul, Matrix.det_one] at h1; exact left_ne_zero_of_mul_eq_one h1
    rw [fracLocalizationMatrix_def, cycle4Gft_conjTranspose, Matrix.det_mul, Matrix.det_mul,
      Matrix.det_diagonal]
    exact mul_ne_zero (mul_ne_zero hU (Finset.prod_ne_zero_iff.mpr fun i _ ↦
      Complex.ofReal_ne_zero.mpr (hw_pos i).ne')) hU
  have hx_ne : x ≠ 0 := fun h ↦ by simpa [x] using congrFun (congrArg WithLp.ofLp h) 0
  have hx_bl : IsFracBandlimited cycle4Gft F x := by
    rw [isFracBandlimited_iff_spectrum_support]; intro k hk; fin_cases k <;>
      simp [F, cycle4Gft, cycle4GftMat, x, Matrix.mulVec, dotProduct,
        Fin.sum_univ_four] at hk ⊢ <;> norm_num
  have hT : T 0 0 = 7 / 15 ∧ T 0 2 = 2 / 15 ∧ T 2 0 = 2 / 15 ∧ T 2 2 = 7 / 15 ∧
      T 1 0 = 1 / 5 ∧ T 1 2 = 1 / 5 := by
    simp only [T, fracLocalizationMatrix_apply, Fin.sum_univ_four, cycle4Gft_coe, cycle4GftMat, w]
    norm_num
  have hunit_TS : IsUnit (submatrixSlice T S S) := (PosDef.submatrixSlice hT_pd S).isUnit
  let c : S → ℂ := fun _ ↦ 5 / 3
  have hTS_mul : submatrixSlice T S S *ᵥ c = (inclMatrix S)ᴴ *ᵥ x.ofLp := by
    ext s; have hs_x : ((inclMatrix S)ᴴ *ᵥ x.ofLp) s = 1 := by
      rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single s.1
        (fun v _ hvs ↦ by simp [inclMatrix_apply, hvs]) (fun h ↦ (h (Finset.mem_univ _)).elim)]
      rcases s with ⟨v, hv⟩; fin_cases v <;> simp [S, x, inclMatrix_apply] at hv ⊢
    rw [hs_x, Matrix.mulVec, dotProduct, ← (pairEquiv (by decide : (0 : Fin 4) ≠ 2)).sum_comp,
      Fin.sum_univ_two]
    rcases s with ⟨v, hv⟩; rcases Finset.mem_insert.mp hv with rfl | hv2
    · simp [c, hT.1, hT.2.1]; norm_num
    · rcases Finset.mem_singleton.mp hv2 with rfl; simp [c, hT.2.2.1, hT.2.2.2.1]; norm_num
  have hpinv_x : (submatrixSlice T S S).pinv *ᵥ ((inclMatrix S)ᴴ *ᵥ x.ofLp) = c := by
    rw [hunit_TS.pinv_eq_inv, ← hTS_mul, Matrix.mulVec_mulVec,
      (submatrixSlice T S S).nonsing_inv_mul ((Matrix.isUnit_iff_isUnit_det _).mp hunit_TS),
      Matrix.one_mulVec]
  have hval1 : ((locReconFull cycle4Gft w S).toEuclideanLin
      ((vertexLimiting S).toEuclideanLin x)).ofLp 1 = (2 / 3 : ℂ) := by
    rw [reconstruct_sampled_eq, locReconFull_mul_vertexLimiting,
      congrFun (locReconFull_toEuclideanLin_ofLp cycle4Gft w S x) 1, locReconMatrix_def,
      ← Matrix.mulVec_mulVec, hpinv_x]
    change ((T * inclMatrix S) *ᵥ c) 1 = 2 / 3
    rw [Matrix.mulVec, dotProduct, ← (pairEquiv (by decide : (0 : Fin 4) ≠ 2)).sum_comp,
      Fin.sum_univ_two]
    have hcol : ∀ s : S, (T * inclMatrix S) 1 s = T 1 s.1 := fun s ↦ by
      rw [Matrix.mul_apply, Finset.sum_eq_single s.1 (fun v _ hvs ↦ by simp [hvs])
        (fun h ↦ (h (Finset.mem_univ _)).elim)]; simp
    simp only [hcol, pairEquiv_zero, pairEquiv_one, c]; rw [hT.2.2.2.2.1, hT.2.2.2.2.2]; norm_num
  exact ⟨cycle4Graph_connected, by decide, by decide, hrec, hw_pos,
    isHermitian_fracLocalizationMatrix cycle4Gft w, hT_pd, hx_ne, hx_bl, hval1, fun heq ↦ by
      have h1 := congrFun (congrArg WithLp.ofLp heq) 1; rw [hval1] at h1; norm_num [x] at h1⟩

/-- Connected-graph counterexample on `K₄` with `k4GftA` where recoverable 2-vertex subsets
`S₁ = {0, 1}` and `S₂ = {1, 3}` reverse order between `√(re tr(T^α_S))` and
`‖(T^α)^{1/2}_{S V}‖`. -/
theorem errata_eq_maxtrace_spectral_vs_trace_counterexample :
    let F : Finset (Fin 4) := {1, 2}; let w : Fin 4 → ℝ := fun i ↦ if i ∈ F then 1 else 0
    let S₁ : Finset (Fin 4) := {0, 1}; let S₂ : Finset (Fin 4) := {1, 3}
    (⊤ : SimpleGraph (Fin 4)).Connected ∧ S₁.card = 2 ∧ S₂.card = 2 ∧
      PermitsPerfectRecovery k4GftA S₁ F ∧ PermitsPerfectRecovery k4GftA S₂ F ∧
      Real.sqrt (RCLike.re (submatrixSlice (fracLocalizationMatrix k4GftA w) S₂ S₂).trace) <
        Real.sqrt (RCLike.re (submatrixSlice (fracLocalizationMatrix k4GftA w) S₁ S₁).trace) ∧
      ‖locSqrtRowSlice k4GftA w S₁‖ < ‖locSqrtRowSlice k4GftA w S₂‖ := by
  dsimp only
  let F : Finset (Fin 4) := {1, 2}; let w : Fin 4 → ℝ := fun i ↦ if i ∈ F then 1 else 0
  let S₁ : Finset (Fin 4) := {0, 1}; let S₂ : Finset (Fin 4) := {1, 3}
  let T : Matrix (Fin 4) (Fin 4) ℂ := fracLocalizationMatrix k4GftA w
  have hw : ∀ i : Fin 4, 0 ≤ w i := fun i ↦ by fin_cases i <;> simp [w, F]
  have hT : T 0 0 = 61 / 162 ∧ T 1 1 = 13 / 18 ∧ T 3 3 = 37 / 162 ∧
      T 0 1 = -4 / 27 ∧ T 1 0 = -4 / 27 ∧ T 1 3 = -10 / 27 ∧ T 3 1 = -10 / 27 := by
    simp only [T, fracLocalizationMatrix_apply, Fin.sum_univ_four, k4GftA_coe, k4GftAMat, w, F]
    norm_num
  let e₁ := pairEquiv (by decide : (0 : Fin 4) ≠ 1)
  let e₂ := pairEquiv (by decide : (1 : Fin 4) ≠ 3)
  have hpsd_T : T.PosSemidef := posSemidef_fracLocalizationMatrix k4GftA hw
  have hpsd₁ := (PosSemidef.submatrixSlice hpsd_T S₁).submatrix e₁
  have hpsd₂ := (PosSemidef.submatrixSlice hpsd_T S₂).submatrix e₂
  have hnorm_sq : ∀ (S : Finset (Fin 4)) (e : Fin 2 ≃ S)
      (hpsd : ((submatrixSlice T S S).submatrix e e).PosSemidef),
      ‖locSqrtRowSlice k4GftA w S‖ ^ 2 = hpsd.isHermitian.maxEigenvalue := fun S e hpsd ↦ by
    have hmul : ‖locSqrtRowSlice k4GftA w S * (locSqrtRowSlice k4GftA w S)ᴴ‖ =
        ‖locSqrtRowSlice k4GftA w S‖ ^ 2 := by
      simpa only [conjTranspose_conjTranspose, Matrix.l2_opNorm_conjTranspose, sq] using
        Matrix.l2_opNorm_conjTranspose_mul_self (locSqrtRowSlice k4GftA w S)ᴴ
    rw [← hmul, locSqrtRowSlice_mul_conjTranspose k4GftA hw S, ← l2_opNorm_submatrix_equiv e,
      hpsd.l2_opNorm_eq_maxEigenvalue]
  have hM : RCLike.re ((submatrixSlice T S₁ S₁).submatrix e₁ e₁).trace = 89 / 81 ∧
      RCLike.re ((submatrixSlice T S₁ S₁).submatrix e₁ e₁).det = 1 / 4 ∧
      RCLike.re ((submatrixSlice T S₂ S₂).submatrix e₂ e₂).trace = 77 / 81 ∧
      RCLike.re ((submatrixSlice T S₂ S₂).submatrix e₂ e₂).det = 1 / 36 := by
    simp only [Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.submatrix_apply,
      submatrixSlice_apply, e₁, e₂, pairEquiv_zero, pairEquiv_one, hT.1, hT.2.1, hT.2.2.1,
      hT.2.2.2.1, hT.2.2.2.2.1, hT.2.2.2.2.2.1, hT.2.2.2.2.2.2]; norm_num
  have hsq_lt : ‖locSqrtRowSlice k4GftA w S₁‖ ^ 2 < ‖locSqrtRowSlice k4GftA w S₂‖ ^ 2 := by
    rw [hnorm_sq S₁ e₁ hpsd₁, hnorm_sq S₂ e₂ hpsd₂, hpsd₁.isHermitian.maxEigenvalue_fin_two,
      hpsd₂.isHermitian.maxEigenvalue_fin_two, hM.1, hM.2.1, hM.2.2.1, hM.2.2.2,
      show ((89 / 81 : ℝ) ^ 2 - 4 * (1 / 4)) = 1360 / 81 ^ 2 by norm_num,
      show ((77 / 81 : ℝ) ^ 2 - 4 * (1 / 36)) = 5200 / 81 ^ 2 by norm_num,
      Real.sqrt_div (by norm_num), Real.sqrt_div (by norm_num),
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 81)]
    have hb₁ : Real.sqrt 1360 < 37 :=
      (Real.sqrt_lt_sqrt (by norm_num) (by norm_num : (1360 : ℝ) < 37 ^ 2)).trans_eq
        (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 37))
    have hb₂ : (49 : ℝ) < Real.sqrt 5200 :=
      (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 49)).symm.trans_lt
        (Real.sqrt_lt_sqrt (by norm_num) (by norm_num))
    linarith
  exact ⟨k4Graph_connected, by decide, by decide, k4GftA_rec_01_12, k4GftA_rec_13_12,
    by rw [trace_submatrixSlice_pair T (by decide), trace_submatrixSlice_pair T (by decide),
         hT.1, hT.2.1, hT.2.2.1]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num),
    by nlinarith [norm_nonneg (locSqrtRowSlice k4GftA w S₁),
         norm_nonneg (locSqrtRowSlice k4GftA w S₂)]⟩

/-- Connected-graph counterexample on `K₄` with `k4GftA` where full-ambient error covariance
determinants vanish on proper recoverable subsets while `re det((T^α_S)⁻¹)` gives `4 < 36`. -/
theorem errata_eq_det_full_cov_zero_counterexample :
    let F : Finset (Fin 4) := {1, 2}; let w : Fin 4 → ℝ := fun i ↦ if i ∈ F then 1 else 0
    let S₁ : Finset (Fin 4) := {0, 1}; let S₂ : Finset (Fin 4) := {1, 3}
    (⊤ : SimpleGraph (Fin 4)).Connected ∧
      PermitsPerfectRecovery k4GftA S₁ F ∧ PermitsPerfectRecovery k4GftA S₂ F ∧
      (locErrorCov k4GftA w S₁).det = 0 ∧ (locErrorCov k4GftA w S₂).det = 0 ∧
      0 < RCLike.re ((submatrixSlice (fracLocalizationMatrix k4GftA w) S₁ S₁)⁻¹).det ∧
      RCLike.re ((submatrixSlice (fracLocalizationMatrix k4GftA w) S₁ S₁)⁻¹).det <
        RCLike.re ((submatrixSlice (fracLocalizationMatrix k4GftA w) S₂ S₂)⁻¹).det := by
  dsimp only
  let F : Finset (Fin 4) := {1, 2}; let w : Fin 4 → ℝ := fun i ↦ if i ∈ F then 1 else 0
  let T : Matrix (Fin 4) (Fin 4) ℂ := fracLocalizationMatrix k4GftA w
  have hind : T = spectralLimiting k4GftA F := fracLocalizationMatrix_indicator k4GftA F
  have hinv : RCLike.re ((submatrixSlice T {0, 1} {0, 1})⁻¹).det = 4 ∧
      RCLike.re ((submatrixSlice T {1, 3} {1, 3})⁻¹).det = 36 := by
    rw [hind, re_det_inv_submatrixSlice_spectralLimiting (by decide) k4GftA_rec_01_12,
      re_det_inv_submatrixSlice_spectralLimiting (by decide) k4GftA_rec_13_12, ← hind,
      det_submatrixSlice_pair _ (by decide), det_submatrixSlice_pair _ (by decide)]
    simp only [T, fracLocalizationMatrix_apply, Fin.sum_univ_four, k4GftA_coe, k4GftAMat, w, F]
    norm_num
  exact ⟨k4Graph_connected, k4GftA_rec_01_12, k4GftA_rec_13_12,
    det_locErrorCov_eq_zero_of_card_lt k4GftA w (by decide),
    det_locErrorCov_eq_zero_of_card_lt k4GftA w (by decide), by linarith, by linarith⟩

/-- Connected-graph counterexample on `K₄` with `k4GftA` and `F = {1}` at `S₀ = ∅`: vertex `0`
minimizes `minSingularValue` (`1 / 18`, pseudoinverse norm `18`), whereas vertex `1` uniquely
maximizes `minSingularValue` (`5 / 6`, optimal pseudoinverse norm `6 / 5 < 18`). -/
theorem errata_eq_y1_argmin_vs_argmax_counterexample :
    let F : Finset (Fin 4) := {1}
    let σ (y : Fin 4) :=
      (submatrixSlice (k4GftA : Matrix (Fin 4) (Fin 4) ℂ)ᴴ ({y} : Finset (Fin 4))
        F).minSingularValue
    (⊤ : SimpleGraph (Fin 4)).Connected ∧ (∀ y : Fin 4, PermitsPerfectRecovery k4GftA {y} F) ∧
      σ 0 = 1 / 18 ∧ σ 1 = 5 / 6 ∧
      (∀ y ∈ (Finset.univ \ ∅ : Finset (Fin 4)), σ 0 ≤ σ y) ∧
      (∀ y ∈ (Finset.univ \ ∅ : Finset (Fin 4)), y ≠ 1 → σ y < σ 1) ∧
      greedySampleStep (fun S y ↦
          (submatrixSlice (k4GftA : Matrix (Fin 4) (Fin 4) ℂ)ᴴ (insert y S) F).minSingularValue)
        ∅ = {1} ∧
      greedySampleStep (fun S y ↦
          -(submatrixSlice (k4GftA : Matrix (Fin 4) (Fin 4) ℂ)ᴴ (insert y S) F).minSingularValue)
        ∅ = {0} ∧
      ‖(submatrixSlice (k4GftA : Matrix (Fin 4) (Fin 4) ℂ)ᴴ {1} F).pinv‖ = 6 / 5 ∧
      ‖(submatrixSlice (k4GftA : Matrix (Fin 4) (Fin 4) ℂ)ᴴ {0} F).pinv‖ = 18 ∧
      ‖(submatrixSlice (k4GftA : Matrix (Fin 4) (Fin 4) ℂ)ᴴ {1} F).pinv‖ <
        ‖(submatrixSlice (k4GftA : Matrix (Fin 4) (Fin 4) ℂ)ᴴ {0} F).pinv‖ := by
  dsimp only; let F : Finset (Fin 4) := {1}
  have hσ : ∀ y : Fin 4,
      (submatrixSlice (k4GftA : Matrix (Fin 4) (Fin 4) ℂ)ᴴ {y} F).minSingularValue =
        (![1 / 18, 5 / 6, 7 / 18, 7 / 18] : Fin 4 → ℝ) y := fun y ↦ by
    rw [minSingularValue_submatrixSlice_singleton]; fin_cases y <;> simp [k4GftA, k4GftAMat]
  have hrec : ∀ y : Fin 4, PermitsPerfectRecovery k4GftA {y} F := fun y ↦
    permitsPerfectRecovery_singleton (Finset.mem_singleton_self y)
      (by fin_cases y <;> simp [k4GftA, k4GftAMat])
  have hmax : ∀ y ∈ (Finset.univ \ ∅ : Finset (Fin 4)), y ≠ 1 →
      (submatrixSlice (k4GftA : Matrix (Fin 4) (Fin 4) ℂ)ᴴ {y} F).minSingularValue <
      (submatrixSlice (k4GftA : Matrix (Fin 4) (Fin 4) ℂ)ᴴ {1} F).minSingularValue := by
    intro y _ hy; rw [hσ, hσ]; fin_cases y <;> simp at hy ⊢ <;> norm_num
  have hpinv1 : ‖(submatrixSlice (k4GftA : Matrix (Fin 4) (Fin 4) ℂ)ᴴ {1} F).pinv‖ = 6 / 5 := by
    rw [l2_opNorm_pinv_submatrixSlice_eq_inv_minSingularValue (hrec 1), hσ]; norm_num
  have hpinv0 : ‖(submatrixSlice (k4GftA : Matrix (Fin 4) (Fin 4) ℂ)ᴴ {0} F).pinv‖ = 18 := by
    rw [l2_opNorm_pinv_submatrixSlice_eq_inv_minSingularValue (hrec 0), hσ]; norm_num
  exact ⟨k4Graph_connected, hrec, by rw [hσ]; norm_num, by rw [hσ]; norm_num,
    fun y _ ↦ by rw [hσ, hσ]; fin_cases y <;> norm_num, hmax,
    greedySampleStep_eq_insert_of_strict_max _ (by decide) fun y hy hne ↦ hmax y hy hne,
    greedySampleStep_eq_insert_of_strict_max _ (by decide) fun y _ hy ↦ by
      rw [neg_lt_neg_iff, show insert 0 ∅ = ({0} : Finset (Fin 4)) from rfl,
        show insert y ∅ = ({y} : Finset (Fin 4)) from rfl, hσ, hσ]
      fin_cases y <;> simp at hy ⊢ <;> norm_num,
    hpinv1, hpinv0, by linarith⟩

/-- Three-part connected-graph counterexample: (a) on `(K₄, k4GftA)`, `{0, 2}` and `{0, 3}`
reverse order between `frobNorm (M S).pinv` and the unsquared reciprocal singular-value sum;
(b) on `(K₄, k4GftB)`, `{0, 3}` and `{2, 3}` reverse order between `frobNorm (M S)` and the
unsquared singular-value sum; and (c) on `(cycle4Graph, cycle4Gft)` with oversampled
`S_over = {0, 1, 2}`, `T^α_{S_over}` is singular while `(T^α_{S_over}).pinv.trace` matches the
Gram-inverse trace. -/
theorem errata_sec4_3_unsquared_singularValues_and_oversampled_pinv :
    let F_a : Finset (Fin 4) := {1, 2}; let F_b : Finset (Fin 4) := {0, 1}
    let M_a (S : Finset (Fin 4)) :=
      vertexLimiting F_a * (k4GftA : Matrix (Fin 4) (Fin 4) ℂ) * vertexLimiting S
    let M_b (S : Finset (Fin 4)) :=
      vertexLimiting F_b * (k4GftB : Matrix (Fin 4) (Fin 4) ℂ) * vertexLimiting S
    let S_over : Finset (Fin 4) := {0, 1, 2}
    (⊤ : SimpleGraph (Fin 4)).Connected ∧ cycle4Graph.Connected ∧
      (PermitsPerfectRecovery k4GftA {0, 2} F_a ∧ PermitsPerfectRecovery k4GftA {0, 3} F_a ∧
        frobNorm (M_a {0, 3}).pinv < frobNorm (M_a {0, 2}).pinv ∧
        ∑ i : Fin F_a.card, ((M_a {0, 2}).toEuclideanLin.singularValues i)⁻¹ <
          ∑ i : Fin F_a.card, ((M_a {0, 3}).toEuclideanLin.singularValues i)⁻¹) ∧
      (PermitsPerfectRecovery k4GftB {0, 3} F_b ∧ PermitsPerfectRecovery k4GftB {2, 3} F_b ∧
        frobNorm (M_b {2, 3}) < frobNorm (M_b {0, 3}) ∧
        ∑ i : Fin F_b.card, (M_b {0, 3}).toEuclideanLin.singularValues i <
          ∑ i : Fin F_b.card, (M_b {2, 3}).toEuclideanLin.singularValues i) ∧
      (F_b.card < S_over.card ∧ PermitsPerfectRecovery cycle4Gft S_over F_b ∧
        ¬ IsUnit (submatrixSlice (spectralLimiting cycle4Gft F_b) S_over S_over) ∧
        ((submatrixSlice (spectralLimiting cycle4Gft F_b) S_over S_over).pinv).trace =
          (((submatrixSlice (cycle4Gft : Matrix (Fin 4) (Fin 4) ℂ)ᴴ S_over F_b)ᴴ *
            submatrixSlice (cycle4Gft : Matrix (Fin 4) (Fin 4) ℂ)ᴴ S_over F_b)⁻¹).trace) := by
  dsimp only; let F_a : Finset (Fin 4) := {1, 2}; let F_b : Finset (Fin 4) := {0, 1}
  let S_over : Finset (Fin 4) := {0, 1, 2}
  have hrec_a1 : PermitsPerfectRecovery k4GftA {0, 2} F_a :=
    permitsPerfectRecovery_pair (by decide) (by decide) (by simp [k4GftA, k4GftAMat]; norm_num)
  have hrec_a2 : PermitsPerfectRecovery k4GftA {0, 3} F_a :=
    permitsPerfectRecovery_pair (by decide) (by decide) (by simp [k4GftA, k4GftAMat]; norm_num)
  have ha1 := pair_frob_and_singularValues (by decide) (by decide) hrec_a1 (p := 85 / 81)
    (q := 68 / 5) (r := 5 / 18) (by norm_num) (by norm_num) (by
      simp only [spectralLimiting_apply_fin4, Fin.sum_univ_four, k4GftA_coe, k4GftAMat, F_a]
      norm_num)
  have ha2 := pair_frob_and_singularValues (by decide) (by decide) hrec_a2 (p := 49 / 81)
    (q := 49 / 4) (r := 2 / 9) (by norm_num) (by norm_num) (by
      simp only [spectralLimiting_apply_fin4, Fin.sum_univ_four, k4GftA_coe, k4GftAMat, F_a]
      norm_num)
  have hrec_b1 : PermitsPerfectRecovery k4GftB {0, 3} F_b :=
    permitsPerfectRecovery_pair (by decide) (by decide) (by simp [k4GftB, k4GftBMat]; norm_num)
  have hrec_b2 : PermitsPerfectRecovery k4GftB {2, 3} F_b :=
    permitsPerfectRecovery_pair (by decide) (by decide) (by simp [k4GftB, k4GftBMat]; norm_num)
  have hb1 := pair_frob_and_singularValues (by decide) (by decide) hrec_b1 (p := 43 / 49)
    (q := 172) (r := 1 / 14) (by norm_num) (by norm_num) (by
      simp only [spectralLimiting_apply_fin4, Fin.sum_univ_four, k4GftB_coe, k4GftBMat, F_b]
      norm_num)
  have hb2 := pair_frob_and_singularValues (by decide) (by decide) hrec_b2 (p := 37 / 49)
    (q := 37 / 4) (r := 2 / 7) (by norm_num) (by norm_num) (by
      simp only [spectralLimiting_apply_fin4, Fin.sum_univ_four, k4GftB_coe, k4GftBMat, F_b]
      norm_num)
  have hrec_c : PermitsPerfectRecovery cycle4Gft S_over F_b :=
    (permitsPerfectRecovery_pair (s₀ := 0) (s₁ := 2) (f₀ := 0) (f₁ := 1) (by decide) (by decide)
      (by rw [cycle4Gft_conjTranspose]; simp [cycle4Gft, cycle4GftMat]; norm_num)).subset
      (by decide : ({0, 2} : Finset (Fin 4)) ⊆ S_over)
  have hnot_unit : ¬ IsUnit (submatrixSlice (spectralLimiting cycle4Gft F_b) S_over S_over) := by
    intro hunit
    have hrank_eq : (submatrixSlice (spectralLimiting cycle4Gft F_b) S_over S_over).rank = 3 := by
      rw [(Matrix.rank_eq_card_iff_mulVec_injective _).mpr
        (Matrix.mulVec_injective_iff_isUnit.mpr hunit), Fintype.card_coe]; decide
    have hrank_le : (submatrixSlice (spectralLimiting cycle4Gft F_b) S_over S_over).rank ≤ 2 := by
      rw [submatrixSlice_spectralLimiting_eq_mul_conjTranspose]
      exact (Matrix.rank_mul_le_left _ _).trans
        ((Matrix.rank_le_card_width _).trans_eq (by rw [Fintype.card_coe]; decide))
    omega
  exact ⟨k4Graph_connected, cycle4Graph_connected,
    ⟨hrec_a1, hrec_a2,
      by rw [ha2.2.1, ha1.2.1]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num),
      by rw [ha1.2.2.2, ha2.2.2.2]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)⟩,
    ⟨hrec_b1, hrec_b2,
      by rw [hb2.1, hb1.1]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num),
      by rw [hb1.2.2.1, hb2.2.2.1]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)⟩,
    ⟨by decide, hrec_c, hnot_unit, (minTrac_inv_trace_eq_pinv_submatrixSlice_trace hrec_c).symm⟩⟩

end Papers.arxiv_2605_26180
