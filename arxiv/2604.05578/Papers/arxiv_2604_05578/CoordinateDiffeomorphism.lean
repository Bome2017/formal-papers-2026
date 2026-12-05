/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isabeau Birindelli, Ariela Briani, Hitoshi
   Ishii, "Fully nonlinear elliptic PDEs in thin domains with oblique-Dirichlet mixed boundary
   conditions", arXiv:2604.05578v1, https://arxiv.org/abs/2604.05578v1, DOI:
   https://doi.org/10.3934/dcds.2026137. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_05578.DomainAndProblem

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

/-!
# Global `C^2` Cutoff Extensions and Coordinate-Straightening Diffeomorphism

Formalizes the global `C^2` extension setup and the coordinate-twist diffeomorphism
`P(z, y) = (z + y • γ(z), y)` with bounded inverse `Q = P⁻¹` from Section 6, Step 2 of
`arXiv:2604.05578` (`Lemmas s2.lem1` and `s2.lem4`).

## Main declarations

* `Papers.«arxiv-2604.05578».exists_norm_le_and_fderiv_le_of_hasCompactSupport`,
  `Papers.«arxiv-2604.05578».exists_contDiff_extension_with_bounds`: global `C^2` compactly
  supported extension agreeing with a `C^2` function near `closure Ω` with uniform bounds up to
  second order.
* `Papers.«arxiv-2604.05578».coordTwistMap`, `Papers.«arxiv-2604.05578».coordTwistDeriv`,
  `Papers.«arxiv-2604.05578».coordTwistDerivEquiv`: coordinate twist mapping `P(z, y)` and its
  invertible Fréchet derivative on thin strips.
* `Papers.«arxiv-2604.05578».coordUntwistMap`, `Papers.«arxiv-2604.05578».coordTwistMap_diffeo`,
  `Papers.«arxiv-2604.05578».norm_coordUntwistMap_sub_le`: global strip bijection, `C^2` inverse
  regularity, uniform derivative bounds up to second order (`Lemma s2.lem1`), and displacement
  estimate (`Lemma s2.lem4`).

## Source correspondence

Corresponds to `Ver20bliqueDirchletJanuary2026DCDS.tex`:
* Section 6, Step 2 (`\label{s2.1}`): global `C^2` bounded extension to `ℝ^N` and coordinate
  change `P(z, y) = (z + y γ(z), y)`.
* Section 6, Step 2, Lemma `\ref{s2.lem1}`: `C^2`-diffeomorphism property of `P` on
  `ℝ^N × [-r, r]` and uniform bounds up to second order on `P⁻¹`.
* Section 6, Step 2, Lemma `\ref{s2.lem4}`: uniform displacement bound
  `|P⁻¹(x, y) - (x, y)| ≤ r ‖γ‖_∞` on `ℝ^N × [-r, r]`.
-/

public section

noncomputable section

namespace Papers.arxiv_2604_05578

open Filter InnerProductSpace Metric Set Topology
open scoped NNReal

/-! ### Section 1: Global `C^2` Extensions with Uniform Second-Order Bounds -/

section GlobalExtension

/-- A compactly supported `C^2` function on `SpatialVec N` admits a uniform nonnegative bound on
its value, first Fréchet derivative, and second Fréchet derivative. -/
theorem exists_norm_le_and_fderiv_le_of_hasCompactSupport {N : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : SpatialVec N → F}
    (hf : ContDiff ℝ 2 f) (hcpt : HasCompactSupport f) :
    ∃ M : ℝ, 0 ≤ M ∧ (∀ x, ‖f x‖ ≤ M) ∧ (∀ x, ‖fderiv ℝ f x‖ ≤ M) ∧
      (∀ x, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ M) := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (m := 1) (by norm_num)
  obtain ⟨C₀, hC₀⟩ := hf.continuous.norm.bddAbove_range_of_hasCompactSupport hcpt.norm
  obtain ⟨C₁, hC₁⟩ := (hf.continuous_fderiv (by norm_num)).norm.bddAbove_range_of_hasCompactSupport
    (hcpt.fderiv ℝ).norm
  obtain ⟨C₂, hC₂⟩ := (h1.continuous_fderiv (by norm_num)).norm.bddAbove_range_of_hasCompactSupport
    ((hcpt.fderiv ℝ).fderiv ℝ).norm
  refine ⟨max 0 (max C₀ (max C₁ C₂)), le_max_left _ _, fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · exact (hC₀ ⟨x, rfl⟩).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (hC₁ ⟨x, rfl⟩).trans
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  · exact (hC₂ ⟨x, rfl⟩).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))

/-- Global `C^2` compactly supported extension of a function `f ∈ C^2(closure Ω, F)` over a
bounded set `Ω ⊆ ℝ^N`, agreeing with `f` on an open neighborhood of `closure Ω` and bounded
uniformly up to second order on all of `ℝ^N`. -/
theorem exists_contDiff_extension_with_bounds {N : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω : Set (SpatialVec N)}
    (hΩ : Bornology.IsBounded Ω) {f : SpatialVec N → F}
    (hf : IsContDiffOnClosure 2 f (closure Ω)) :
    ∃ fExt : SpatialVec N → F, ContDiff ℝ 2 fExt ∧
      (∃ V : Set (SpatialVec N), IsOpen V ∧ closure Ω ⊆ V ∧ ∀ x ∈ V, fExt x = f x) ∧
      ∃ M : ℝ, 0 ≤ M ∧ (∀ x, ‖fExt x‖ ≤ M) ∧ (∀ x, ‖fderiv ℝ fExt x‖ ≤ M) ∧
        (∀ x, ‖fderiv ℝ (fderiv ℝ fExt) x‖ ≤ M) := by
  obtain ⟨U, hU, hKU, hfU⟩ := isContDiffOnClosure_iff.mp hf
  obtain ⟨ψ, hψ, -, hψV, hψcpt, hψU⟩ :=
    IsCompact.exists_contDiff_cutoff hΩ.isCompact_closure hU hKU
  let fExt : SpatialVec N → F := fun x ↦ ψ x • f x
  have hfExt_cd : ContDiff ℝ 2 fExt :=
    hfU.contDiff_smul_of_tsupport_subset hU ((hψ.of_le (by simp)).contDiffOn) hψU
  have hfExt_cpt : HasCompactSupport fExt :=
    hψcpt.mono fun x hx ↦ by
      simp only [fExt, Function.mem_support, ne_eq] at hx ⊢
      exact fun h0 ↦ hx (by simp [h0])
  obtain ⟨M, hM0, hM₀, hM₁, hM₂⟩ :=
    exists_norm_le_and_fderiv_le_of_hasCompactSupport hfExt_cd hfExt_cpt
  refine ⟨fExt, hfExt_cd, ⟨interior (ψ ⁻¹' {1}), isOpen_interior, hψV, fun x hx ↦ ?_⟩,
    M, hM0, hM₀, hM₁, hM₂⟩
  have hψ1 : ψ x = 1 := interior_subset hx
  simp [fExt, hψ1]

end GlobalExtension

/-! ### Section 2: Coordinate Twist Map `P(z, y) = (z + y • γ(z), y)` and Derivative -/

section TwistMap

/-- First-coordinate continuous linear projection `ThinVec N →L[ℝ] SpatialVec N`. -/
private def thinFstCLM (N : ℕ) : ThinVec N →L[ℝ] SpatialVec N :=
  (ContinuousLinearMap.fst ℝ (SpatialVec N) ℝ).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ (SpatialVec N) ℝ).toContinuousLinearMap

/-- Second-coordinate continuous linear projection `ThinVec N →L[ℝ] ℝ`. -/
private def thinSndCLM (N : ℕ) : ThinVec N →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ (SpatialVec N) ℝ).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ (SpatialVec N) ℝ).toContinuousLinearMap

/-- Continuous linear constructor `(SpatialVec N × ℝ) →L[ℝ] ThinVec N` for `rowVecToThin`. -/
private def rowVecToThinCLM (N : ℕ) : (SpatialVec N × ℝ) →L[ℝ] ThinVec N :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (SpatialVec N) ℝ).symm.toContinuousLinearMap

@[simp]
private theorem thinFstCLM_apply (N : ℕ) (z : ThinVec N) : thinFstCLM N z = z.fst := rfl

@[simp]
private theorem thinSndCLM_apply (N : ℕ) (z : ThinVec N) : thinSndCLM N z = z.snd := rfl

private theorem rowVecToThinCLM_apply (N : ℕ) (p : SpatialVec N × ℝ) :
    rowVecToThinCLM N p = rowVecToThin p.1 p.2 := by
  rw [rowVecToThin_apply]; rfl

private theorem hasFDerivAt_thinFst {N : ℕ} (z : ThinVec N) :
    HasFDerivAt (fun w : ThinVec N ↦ w.fst) (thinFstCLM N) z :=
  (thinFstCLM N).hasFDerivAt

private theorem hasFDerivAt_thinSnd {N : ℕ} (z : ThinVec N) :
    HasFDerivAt (fun w : ThinVec N ↦ w.snd) (thinSndCLM N) z :=
  (thinSndCLM N).hasFDerivAt

private theorem rowVecToThin_fst {N : ℕ} (r : SpatialVec N) (s : ℝ) :
    (rowVecToThin r s).fst = r := by
  rw [rowVecToThin_apply]; rfl

private theorem rowVecToThin_snd {N : ℕ} (r : SpatialVec N) (s : ℝ) :
    (rowVecToThin r s).snd = s := by
  rw [rowVecToThin_apply]; rfl

private theorem rowVecToThin_fst_snd {N : ℕ} (z : ThinVec N) :
    rowVecToThin z.fst z.snd = z := by
  rw [rowVecToThin_apply]; apply WithLp.ofLp_injective 2; rfl

private theorem norm_fst_le_thinVec {N : ℕ} (z : ThinVec N) : ‖z.fst‖ ≤ ‖z‖ := by
  have hsq : ‖z.fst‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    have h := norm_sq_rowVecToThin z.fst z.snd
    rw [rowVecToThin_fst_snd] at h
    nlinarith [sq_nonneg z.snd]
  nlinarith [norm_nonneg z.fst, norm_nonneg z]

private theorem abs_snd_le_thinVec {N : ℕ} (z : ThinVec N) : |z.snd| ≤ ‖z‖ := by
  have hsq : z.snd ^ 2 ≤ ‖z‖ ^ 2 := by
    have h := norm_sq_rowVecToThin z.fst z.snd
    rw [rowVecToThin_fst_snd] at h
    nlinarith [sq_nonneg ‖z.fst‖]
  have habs : |z.snd| ^ 2 ≤ ‖z‖ ^ 2 := by simpa [sq_abs] using hsq
  nlinarith [abs_nonneg z.snd, norm_nonneg z]

private theorem norm_rowVecToThin_le {N : ℕ} (r : SpatialVec N) (s : ℝ) :
    ‖rowVecToThin r s‖ ≤ ‖r‖ + |s| := by
  have hsq : ‖rowVecToThin r s‖ ^ 2 ≤ (‖r‖ + |s|) ^ 2 := by
    rw [norm_sq_rowVecToThin]
    nlinarith [norm_nonneg r, abs_nonneg s, sq_abs s]
  nlinarith [norm_nonneg (rowVecToThin r s), norm_nonneg r, abs_nonneg s]

/-- Coordinate-straightening twist mapping `P(z, y) = (z + y • γ(z), y)` on `ThinVec N`
(`\eqref{s2.1}`). -/
def coordTwistMap {N : ℕ} (γ : SpatialVec N → SpatialVec N) (z : ThinVec N) : ThinVec N :=
  rowVecToThin (z.fst + z.snd • γ z.fst) z.snd

/-- Unfolding equality for `coordTwistMap`. -/
theorem coordTwistMap_def {N : ℕ} (γ : SpatialVec N → SpatialVec N) (z : ThinVec N) :
    coordTwistMap γ z = rowVecToThin (z.fst + z.snd • γ z.fst) z.snd := by
  rw [coordTwistMap]

@[simp, grind =]
theorem coordTwistMap_apply {N : ℕ} (γ : SpatialVec N → SpatialVec N) (z : ThinVec N) :
    coordTwistMap γ z = rowVecToThin (z.fst + z.snd • γ z.fst) z.snd := by
  rw [coordTwistMap]

theorem coordTwistMap_fst {N : ℕ} (γ : SpatialVec N → SpatialVec N) (z : ThinVec N) :
    (coordTwistMap γ z).fst = z.fst + z.snd • γ z.fst := by
  rw [coordTwistMap_apply, rowVecToThin_fst]

theorem coordTwistMap_snd {N : ℕ} (γ : SpatialVec N → SpatialVec N) (z : ThinVec N) :
    (coordTwistMap γ z).snd = z.snd := by
  rw [coordTwistMap_apply, rowVecToThin_snd]

theorem coordTwistMap_zero_snd {N : ℕ} (γ : SpatialVec N → SpatialVec N) (x : SpatialVec N) :
    coordTwistMap γ (rowVecToThin x 0) = rowVecToThin x 0 := by
  rw [coordTwistMap_apply, rowVecToThin_fst, rowVecToThin_snd]
  simp

/-- Regularity `ContDiff ℝ 2 (coordTwistMap γ)` when `γ` is `C^2`. -/
theorem contDiff_coordTwistMap {N : ℕ} {γ : SpatialVec N → SpatialVec N}
    (hγ : ContDiff ℝ 2 γ) : ContDiff ℝ 2 (coordTwistMap γ) := by
  have h1 : ContDiff ℝ 2 (fun z : ThinVec N ↦ z.fst) := (thinFstCLM N).contDiff
  have h2 : ContDiff ℝ 2 (fun z : ThinVec N ↦ z.snd) := (thinSndCLM N).contDiff
  have h3 : ContDiff ℝ 2 (fun z : ThinVec N ↦ γ z.fst) := hγ.comp h1
  have h4 : ContDiff ℝ 2 (fun z : ThinVec N ↦ (z.fst + z.snd • γ z.fst, z.snd)) :=
    (h1.add (h2.smul h3)).prodMk h2
  have hcomp : (fun z : ThinVec N ↦ rowVecToThinCLM N (z.fst + z.snd • γ z.fst, z.snd)) =
      coordTwistMap γ := by
    ext z; rw [rowVecToThinCLM_apply, coordTwistMap_apply]
  rw [← hcomp]
  exact (rowVecToThinCLM N).contDiff.comp h4

/-- Explicit Fréchet derivative `DP(z, y)(dx, dy) = (dx + y • Dγ(z) dx + dy • γ(z), dy)` of
`coordTwistMap γ`. -/
def coordTwistDeriv {N : ℕ} (γ : SpatialVec N → SpatialVec N) (z : ThinVec N) :
    ThinVec N →L[ℝ] ThinVec N :=
  (rowVecToThinCLM N).comp
    (((thinFstCLM N + z.snd • ((fderiv ℝ γ z.fst).comp (thinFstCLM N))) +
      (thinSndCLM N).smulRight (γ z.fst)).prod (thinSndCLM N))

@[simp, grind =]
theorem coordTwistDeriv_apply {N : ℕ} (γ : SpatialVec N → SpatialVec N) (z v : ThinVec N) :
    coordTwistDeriv γ z v =
      rowVecToThin (v.fst + z.snd • fderiv ℝ γ z.fst v.fst + v.snd • γ z.fst) v.snd := by
  rw [coordTwistDeriv, ContinuousLinearMap.comp_apply, rowVecToThinCLM_apply]
  simp

theorem hasFDerivAt_coordTwistMap {N : ℕ} {γ : SpatialVec N → SpatialVec N} {z : ThinVec N}
    (hγ : DifferentiableAt ℝ γ z.fst) :
    HasFDerivAt (coordTwistMap γ) (coordTwistDeriv γ z) z := by
  have h1 := hasFDerivAt_thinFst z
  have h2 := hasFDerivAt_thinSnd z
  have h3 : HasFDerivAt (fun w : ThinVec N ↦ γ w.fst)
      ((fderiv ℝ γ z.fst).comp (thinFstCLM N)) z := hγ.hasFDerivAt.comp z h1
  have h4 : HasFDerivAt (fun w : ThinVec N ↦ w.snd • γ w.fst)
      (z.snd • ((fderiv ℝ γ z.fst).comp (thinFstCLM N)) +
        (thinSndCLM N).smulRight (γ z.fst)) z := h2.smul h3
  have h5 := (rowVecToThinCLM N).hasFDerivAt.comp z ((h1.add h4).prodMk h2)
  convert h5 using 1
  · ext z; simp [coordTwistMap_apply, rowVecToThinCLM_apply]
  · ext v; simp [coordTwistDeriv_apply, rowVecToThinCLM_apply]; abel

theorem fderiv_coordTwistMap {N : ℕ} {γ : SpatialVec N → SpatialVec N} {z : ThinVec N}
    (hγ : DifferentiableAt ℝ γ z.fst) :
    fderiv ℝ (coordTwistMap γ) z = coordTwistDeriv γ z :=
  (hasFDerivAt_coordTwistMap hγ).fderiv

/-- Second Fréchet derivative bound `‖D²P(z)‖ ≤ 3 * M_γ` when `|z.snd| ≤ 1` and
`‖Dγ(x)‖, ‖D²γ(x)‖ ≤ M_γ`. -/
private theorem norm_fderiv_fderiv_coordTwistMap_le {N : ℕ} {γ : SpatialVec N → SpatialVec N}
    (hγ : ContDiff ℝ 2 γ) {M_γ : ℝ} (hM₁ : ∀ x, ‖fderiv ℝ γ x‖ ≤ M_γ)
    (hM₂ : ∀ x, ‖fderiv ℝ (fderiv ℝ γ) x‖ ≤ M_γ) {z : ThinVec N} (hz1 : |z.snd| ≤ 1) :
    ‖fderiv ℝ (fderiv ℝ (coordTwistMap γ)) z‖ ≤ 3 * M_γ := by
  have hM0 : 0 ≤ M_γ := (norm_nonneg _).trans (hM₁ 0)
  have hdγ : Differentiable ℝ γ := hγ.differentiable (by norm_num)
  have hddγ : Differentiable ℝ (fderiv ℝ γ) :=
    (hγ.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hdiff2 : DifferentiableAt ℝ (fderiv ℝ (coordTwistMap γ)) z :=
    (((contDiff_coordTwistMap hγ).contDiffAt (x := z)).fderiv_right (m := 1)
      (by norm_num)).differentiableAt (by norm_num)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h ↦ ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  have hd_apply : HasFDerivAt (fun w : ThinVec N ↦ fderiv ℝ (coordTwistMap γ) w v)
      ((ContinuousLinearMap.apply ℝ (ThinVec N) v).comp
        (fderiv ℝ (fderiv ℝ (coordTwistMap γ)) z)) z :=
    (ContinuousLinearMap.apply ℝ (ThinVec N) v).hasFDerivAt.comp z hdiff2.hasFDerivAt
  have h1 : HasFDerivAt (fun w : ThinVec N ↦ w.snd • fderiv ℝ γ w.fst v.fst)
      (z.snd • (((ContinuousLinearMap.apply ℝ (SpatialVec N) v.fst).comp
          (fderiv ℝ (fderiv ℝ γ) z.fst)).comp (thinFstCLM N)) +
        (thinSndCLM N).smulRight (fderiv ℝ γ z.fst v.fst)) z := by
    have hb : HasFDerivAt (fun w : ThinVec N ↦ fderiv ℝ γ w.fst v.fst)
        (((ContinuousLinearMap.apply ℝ (SpatialVec N) v.fst).comp
          (fderiv ℝ (fderiv ℝ γ) z.fst)).comp (thinFstCLM N)) z :=
      (ContinuousLinearMap.apply ℝ (SpatialVec N) v.fst).hasFDerivAt.comp z
        ((hddγ z.fst).hasFDerivAt.comp z (hasFDerivAt_thinFst z))
    have h1' : HasFDerivAt (𝕜 := ℝ) (fun w : ThinVec N ↦ w.snd • fderiv ℝ γ w.fst v.fst) _ z :=
      (hasFDerivAt_thinSnd z).smul hb
    exact h1'
  have h2 : HasFDerivAt (fun w : ThinVec N ↦ v.snd • γ w.fst)
      ((v.snd • fderiv ℝ γ z.fst).comp (thinFstCLM N)) z :=
    HasFDerivAt.const_smul ((hdγ z.fst).hasFDerivAt.comp z (hasFDerivAt_thinFst z)) v.snd
  have h12 : HasFDerivAt (fun w : ThinVec N ↦
      v.fst + w.snd • fderiv ℝ γ w.fst v.fst + v.snd • γ w.fst) _ z :=
    ((hasFDerivAt_const v.fst z).add h1).add h2
  have htot := HasFDerivAt.comp (𝕜 := ℝ) z (rowVecToThinCLM N).hasFDerivAt
    (h12.prodMk (hasFDerivAt_const v.snd z))
  have htot_fun :
      (⇑(rowVecToThinCLM N) ∘ fun x : ThinVec N ↦
        (((fun _ : ThinVec N ↦ v.fst) + (fun w : ThinVec N ↦ w.snd • fderiv ℝ γ w.fst v.fst) +
          fun w : ThinVec N ↦ v.snd • γ w.fst) x, v.snd)) =
      fun w : ThinVec N ↦ fderiv ℝ (coordTwistMap γ) w v := by
    ext w
    simp [rowVecToThinCLM_apply, fderiv_coordTwistMap (hdγ w.fst), coordTwistDeriv_apply]
  have htot' := htot_fun ▸ htot
  have heval : (fderiv ℝ (fderiv ℝ (coordTwistMap γ)) z h) v =
      rowVecToThin (z.snd • fderiv ℝ (fderiv ℝ γ) z.fst h.fst v.fst +
        h.snd • fderiv ℝ γ z.fst v.fst + v.snd • fderiv ℝ γ z.fst h.fst) 0 := by
    have huniq := congrArg (fun L : ThinVec N →L[ℝ] ThinVec N ↦ L h) (hd_apply.unique htot')
    simpa [rowVecToThinCLM_apply] using huniq
  rw [heval]
  have hnorm0 : ‖rowVecToThin (z.snd • fderiv ℝ (fderiv ℝ γ) z.fst h.fst v.fst +
      h.snd • fderiv ℝ γ z.fst v.fst + v.snd • fderiv ℝ γ z.fst h.fst) 0‖ =
      ‖z.snd • fderiv ℝ (fderiv ℝ γ) z.fst h.fst v.fst +
        h.snd • fderiv ℝ γ z.fst v.fst + v.snd • fderiv ℝ γ z.fst h.fst‖ := by
    have hsq := norm_sq_rowVecToThin (z.snd • fderiv ℝ (fderiv ℝ γ) z.fst h.fst v.fst +
      h.snd • fderiv ℝ γ z.fst v.fst + v.snd • fderiv ℝ γ z.fst h.fst) 0
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at hsq
    nlinarith [norm_nonneg (rowVecToThin (z.snd • fderiv ℝ (fderiv ℝ γ) z.fst h.fst v.fst +
      h.snd • fderiv ℝ γ z.fst v.fst + v.snd • fderiv ℝ γ z.fst h.fst) 0),
      norm_nonneg (z.snd • fderiv ℝ (fderiv ℝ γ) z.fst h.fst v.fst +
        h.snd • fderiv ℝ γ z.fst v.fst + v.snd • fderiv ℝ γ z.fst h.fst)]
  rw [hnorm0]
  have hh1 := norm_fst_le_thinVec h
  have hh2 := abs_snd_le_thinVec h
  have hv1 := norm_fst_le_thinVec v
  have hv2 := abs_snd_le_thinVec v
  have t1 : ‖z.snd • fderiv ℝ (fderiv ℝ γ) z.fst h.fst v.fst‖ ≤ M_γ * ‖h‖ * ‖v‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    have hd2 : ‖fderiv ℝ (fderiv ℝ γ) z.fst h.fst v.fst‖ ≤ M_γ * ‖h.fst‖ * ‖v.fst‖ :=
      ((fderiv ℝ (fderiv ℝ γ) z.fst h.fst).le_of_opNorm_le
        ((fderiv ℝ (fderiv ℝ γ) z.fst).le_of_opNorm_le (hM₂ z.fst) h.fst) v.fst).trans_eq
        (by ring)
    calc |z.snd| * ‖fderiv ℝ (fderiv ℝ γ) z.fst h.fst v.fst‖
      _ ≤ 1 * (M_γ * ‖h‖ * ‖v‖) := by
          refine mul_le_mul hz1 (hd2.trans ?_) (norm_nonneg _) zero_le_one
          gcongr
      _ = M_γ * ‖h‖ * ‖v‖ := one_mul _
  have t2 : ‖h.snd • fderiv ℝ γ z.fst v.fst‖ ≤ M_γ * ‖h‖ * ‖v‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    calc |h.snd| * ‖fderiv ℝ γ z.fst v.fst‖
      _ ≤ ‖h‖ * (M_γ * ‖v.fst‖) :=
          mul_le_mul hh2 ((fderiv ℝ γ z.fst).le_of_opNorm_le (hM₁ z.fst) v.fst)
            (norm_nonneg _) (norm_nonneg _)
      _ ≤ ‖h‖ * (M_γ * ‖v‖) := by gcongr
      _ = M_γ * ‖h‖ * ‖v‖ := by ring
  have t3 : ‖v.snd • fderiv ℝ γ z.fst h.fst‖ ≤ M_γ * ‖h‖ * ‖v‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    calc |v.snd| * ‖fderiv ℝ γ z.fst h.fst‖
      _ ≤ ‖v‖ * (M_γ * ‖h.fst‖) :=
          mul_le_mul hv2 ((fderiv ℝ γ z.fst).le_of_opNorm_le (hM₁ z.fst) h.fst)
            (norm_nonneg _) (norm_nonneg _)
      _ ≤ ‖v‖ * (M_γ * ‖h‖) := by gcongr
      _ = M_γ * ‖h‖ * ‖v‖ := by ring
  calc ‖z.snd • fderiv ℝ (fderiv ℝ γ) z.fst h.fst v.fst +
        h.snd • fderiv ℝ γ z.fst v.fst + v.snd • fderiv ℝ γ z.fst h.fst‖
    _ ≤ ‖z.snd • fderiv ℝ (fderiv ℝ γ) z.fst h.fst v.fst +
          h.snd • fderiv ℝ γ z.fst v.fst‖ + ‖v.snd • fderiv ℝ γ z.fst h.fst‖ := norm_add_le _ _
    _ ≤ ‖z.snd • fderiv ℝ (fderiv ℝ γ) z.fst h.fst v.fst‖ +
          ‖h.snd • fderiv ℝ γ z.fst v.fst‖ + ‖v.snd • fderiv ℝ γ z.fst h.fst‖ := by
        gcongr; exact norm_add_le _ _
    _ ≤ M_γ * ‖h‖ * ‖v‖ + M_γ * ‖h‖ * ‖v‖ + M_γ * ‖h‖ * ‖v‖ := by gcongr
    _ = 3 * M_γ * ‖h‖ * ‖v‖ := by ring

/-- Inverse block continuous linear map for `coordTwistDeriv γ z` given a unit `u` representing
`I + z.snd • Dγ(z.fst)`. -/
private def coordTwistDerivInvCLM {N : ℕ} (u : (SpatialVec N →L[ℝ] SpatialVec N)ˣ)
    (v₀ : SpatialVec N) : ThinVec N →L[ℝ] ThinVec N :=
  (rowVecToThinCLM N).comp
    (((Units.val u⁻¹).comp
      (thinFstCLM N - (thinSndCLM N).smulRight v₀)).prod (thinSndCLM N))

/-- Invertibility of `coordTwistDeriv γ z` when `‖z.snd • fderiv ℝ γ z.fst‖ < 1`, returning a
continuous linear equivalence `ThinVec N ≃L[ℝ] ThinVec N`. -/
def coordTwistDerivEquiv {N : ℕ} (γ : SpatialVec N → SpatialVec N) (z : ThinVec N)
    (hsmall : ‖z.snd • fderiv ℝ γ z.fst‖ < 1) : ThinVec N ≃L[ℝ] ThinVec N :=
  let T : SpatialVec N →L[ℝ] SpatialVec N := -(z.snd • fderiv ℝ γ z.fst)
  have hT : ‖T‖ < 1 := by simpa [T] using hsmall
  let u : (SpatialVec N →L[ℝ] SpatialVec N)ˣ := Units.oneSub T hT
  have hu : (u : SpatialVec N →L[ℝ] SpatialVec N) =
      ContinuousLinearMap.id ℝ (SpatialVec N) + z.snd • fderiv ℝ γ z.fst := by
    simp [u, T, sub_neg_eq_add]; rfl
  { toLinearEquiv :=
      { toFun := coordTwistDeriv γ z
        invFun := coordTwistDerivInvCLM u (γ z.fst)
        map_add' := map_add _
        map_smul' := map_smul _
        left_inv := fun v ↦ by
          have hu_inv : (Units.val u⁻¹) ((u : SpatialVec N →L[ℝ] SpatialVec N) v.fst) = v.fst := by
            change ((u⁻¹ * u : (SpatialVec N →L[ℝ] SpatialVec N)ˣ) :
              SpatialVec N →L[ℝ] SpatialVec N) v.fst = v.fst
            simp
          have hu_apply : (u : SpatialVec N →L[ℝ] SpatialVec N) v.fst =
              v.fst + z.snd • fderiv ℝ γ z.fst v.fst := by
            rw [hu]; rfl
          rw [coordTwistDeriv_apply, coordTwistDerivInvCLM, ContinuousLinearMap.comp_apply,
            rowVecToThinCLM_apply]
          simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
            sub_apply, ContinuousLinearMap.smulRight_apply,
            thinFstCLM_apply, thinSndCLM_apply, rowVecToThin_fst, rowVecToThin_snd,
            add_sub_cancel_right]
          rw [← hu_apply, hu_inv, rowVecToThin_fst_snd]
        right_inv := fun w ↦ by
          set d := w.fst - w.snd • γ z.fst
          have hu_inv : (u : SpatialVec N →L[ℝ] SpatialVec N) ((Units.val u⁻¹) d) = d := by
            change ((u * u⁻¹ : (SpatialVec N →L[ℝ] SpatialVec N)ˣ) :
              SpatialVec N →L[ℝ] SpatialVec N) d = d
            simp
          have hu_apply : (u : SpatialVec N →L[ℝ] SpatialVec N) ((Units.val u⁻¹) d) =
              (Units.val u⁻¹) d + z.snd • fderiv ℝ γ z.fst ((Units.val u⁻¹) d) := by
            rw [hu]; rfl
          have hstep1 : coordTwistDerivInvCLM u (γ z.fst) w =
              rowVecToThin ((Units.val u⁻¹) d) w.snd := by
            rw [coordTwistDerivInvCLM, ContinuousLinearMap.comp_apply, rowVecToThinCLM_apply]
            simp [d]
          rw [hstep1, coordTwistDeriv_apply, rowVecToThin_fst, rowVecToThin_snd,
            ← hu_apply, hu_inv, sub_add_cancel, rowVecToThin_fst_snd] }
    continuous_toFun := (coordTwistDeriv γ z).continuous
    continuous_invFun := (coordTwistDerivInvCLM u (γ z.fst)).continuous }

/-- Unfolding equality for `coordTwistDerivEquiv` as a continuous linear map. -/
theorem coordTwistDerivEquiv_toCLM {N : ℕ} (γ : SpatialVec N → SpatialVec N) (z : ThinVec N)
    (hsmall : ‖z.snd • fderiv ℝ γ z.fst‖ < 1) :
    (coordTwistDerivEquiv γ z hsmall : ThinVec N →L[ℝ] ThinVec N) = coordTwistDeriv γ z := by
  ext v; rw [coordTwistDerivEquiv]; rfl

@[simp, grind =]
theorem coordTwistDerivEquiv_apply {N : ℕ} (γ : SpatialVec N → SpatialVec N) (z : ThinVec N)
    (hsmall : ‖z.snd • fderiv ℝ γ z.fst‖ < 1) (v : ThinVec N) :
    coordTwistDerivEquiv γ z hsmall v = coordTwistDeriv γ z v := by
  rw [coordTwistDerivEquiv]; rfl

/-- Uniform operator-norm bound `‖(coordTwistDerivEquiv γ z hsmall).symm‖ ≤ 3 + 2 * M_γ` when
`‖γ z.fst‖ ≤ M_γ` and `‖z.snd • fderiv ℝ γ z.fst‖ ≤ 1 / 2`. -/
theorem norm_coordTwistDerivEquiv_symm_le {N : ℕ} (γ : SpatialVec N → SpatialVec N) (z : ThinVec N)
    {M_γ : ℝ} (hM₀ : ‖γ z.fst‖ ≤ M_γ) (hhalf : ‖z.snd • fderiv ℝ γ z.fst‖ ≤ 1 / 2) :
    ‖((coordTwistDerivEquiv γ z (lt_of_le_of_lt hhalf (by norm_num))).symm :
      ThinVec N →L[ℝ] ThinVec N)‖ ≤ 3 + 2 * M_γ := by
  have hM0 : 0 ≤ M_γ := (norm_nonneg _).trans hM₀
  set e := coordTwistDerivEquiv γ z (lt_of_le_of_lt hhalf (by norm_num))
  have hsnd : ∀ w : ThinVec N, (e.symm w).snd = w.snd := by
    intro w
    have hw : coordTwistDeriv γ z (e.symm w) = w := e.apply_symm_apply w
    have hw2 := congrArg (fun p : ThinVec N ↦ p.snd) hw
    rwa [coordTwistDeriv_apply, rowVecToThin_snd] at hw2
  have hinv_id : ∀ w : ThinVec N,
      (e.symm w).fst + z.snd • fderiv ℝ γ z.fst (e.symm w).fst = w.fst - w.snd • γ z.fst := by
    intro w
    have hw : coordTwistDeriv γ z (e.symm w) = w := e.apply_symm_apply w
    have hw1 := congrArg (fun p : ThinVec N ↦ p.fst) hw
    rw [coordTwistDeriv_apply, rowVecToThin_fst, hsnd w] at hw1
    exact eq_sub_of_add_eq hw1
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
  have hfst_bound : ‖(e.symm w).fst‖ ≤ 2 * (1 + M_γ) * ‖w‖ := by
    have heq : (e.symm w).fst =
        (w.fst - w.snd • γ z.fst) - z.snd • fderiv ℝ γ z.fst (e.symm w).fst :=
      eq_sub_of_add_eq (hinv_id w)
    have h1 : ‖(e.symm w).fst‖ ≤
        ‖w.fst - w.snd • γ z.fst‖ + ‖z.snd • fderiv ℝ γ z.fst (e.symm w).fst‖ := by
      calc ‖(e.symm w).fst‖
        _ = ‖(w.fst - w.snd • γ z.fst) - z.snd • fderiv ℝ γ z.fst (e.symm w).fst‖ :=
            congrArg norm heq
        _ ≤ ‖w.fst - w.snd • γ z.fst‖ + ‖z.snd • fderiv ℝ γ z.fst (e.symm w).fst‖ :=
            norm_sub_le _ _
    have h2 : ‖w.fst - w.snd • γ z.fst‖ ≤ (1 + M_γ) * ‖w‖ := by
      calc ‖w.fst - w.snd • γ z.fst‖
        _ ≤ ‖w.fst‖ + ‖w.snd • γ z.fst‖ := norm_sub_le _ _
        _ = ‖w.fst‖ + |w.snd| * ‖γ z.fst‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ ‖w‖ + ‖w‖ * M_γ :=
            add_le_add (norm_fst_le_thinVec w)
              (mul_le_mul (abs_snd_le_thinVec w) hM₀ (norm_nonneg _) (norm_nonneg _))
        _ = (1 + M_γ) * ‖w‖ := by ring
    have h3 : ‖z.snd • fderiv ℝ γ z.fst (e.symm w).fst‖ ≤ (1 / 2) * ‖(e.symm w).fst‖ :=
      ((z.snd • fderiv ℝ γ z.fst).le_of_opNorm_le hhalf (e.symm w).fst)
    linarith
  have he_eq : (e.symm : ThinVec N →L[ℝ] ThinVec N) w =
      rowVecToThin (e.symm w).fst w.snd := by
    change e.symm w = rowVecToThin (e.symm w).fst w.snd
    rw [← hsnd w, rowVecToThin_fst_snd]
  rw [he_eq]
  calc ‖rowVecToThin (e.symm w).fst w.snd‖
    _ ≤ ‖(e.symm w).fst‖ + |w.snd| := norm_rowVecToThin_le _ _
    _ ≤ 2 * (1 + M_γ) * ‖w‖ + ‖w‖ := add_le_add hfst_bound (abs_snd_le_thinVec w)
    _ = (3 + 2 * M_γ) * ‖w‖ := by ring

end TwistMap

/-! ### Section 3: Global Strip Bijection, `C^2` Inverse, and Displacement Estimate -/

section UntwistMap

/-- Fixed-point contraction map `w ↦ x - y • γ(w)` used to invert `P(w, y) = (x, y)`. -/
private def twistFixedPointStep {N : ℕ} (γ : SpatialVec N → SpatialVec N)
    (x : SpatialVec N) (y : ℝ) (w : SpatialVec N) : SpatialVec N :=
  x - y • γ w

private theorem contractingWith_twistFixedPointStep {N : ℕ} {γ : SpatialVec N → SpatialVec N}
    (hγ : Differentiable ℝ γ) {M_γ : ℝ} (hM₁ : ∀ w, ‖fderiv ℝ γ w‖ ≤ M_γ)
    {r₀ : ℝ} (hr₀ : r₀ * M_γ ≤ 1 / 2) (x : SpatialVec N) {y : ℝ} (hy : |y| ≤ r₀) :
    ContractingWith (1 / 2 : ℝ≥0) (twistFixedPointStep γ x y) := by
  have hM0 : 0 ≤ M_γ := (norm_nonneg _).trans (hM₁ 0)
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm, twistFixedPointStep, twistFixedPointStep, sub_sub_sub_cancel_left,
    ← smul_sub, norm_smul, Real.norm_eq_abs]
  have hlip : ‖γ w₂ - γ w₁‖ ≤ M_γ * ‖w₁ - w₂‖ := by
    rw [norm_sub_rev]
    exact convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun w _ ↦ hγ w) (fun w _ ↦ hM₁ w)
      (mem_univ w₂) (mem_univ w₁)
  calc |y| * ‖γ w₂ - γ w₁‖
    _ ≤ r₀ * (M_γ * ‖w₁ - w₂‖) :=
        mul_le_mul hy hlip (norm_nonneg _) ((abs_nonneg y).trans hy)
    _ = (r₀ * M_γ) * ‖w₁ - w₂‖ := by ring
    _ ≤ (1 / 2 : ℝ) * ‖w₁ - w₂‖ :=
        mul_le_mul_of_nonneg_right hr₀ (norm_nonneg _)
    _ = ↑(1 / 2 : ℝ≥0) * ‖w₁ - w₂‖ := by norm_num

/-- Inverse coordinate map `Q = P⁻¹` defined on `ThinVec N` via the unique fixed point of
`w ↦ x - y • γ(w)` on the strip `|y| ≤ r₀` (and extended as the identity outside). -/
def coordUntwistMap {N : ℕ} (γ : SpatialVec N → SpatialVec N) (r₀ : ℝ) (z : ThinVec N) :
    ThinVec N := by
  classical
  exact if h : ∃ w : SpatialVec N, w + z.snd • γ w = z.fst ∧ |z.snd| ≤ r₀ then
    rowVecToThin (Classical.choose h) z.snd
  else z

/-- Unfolding equality for `coordUntwistMap`. -/
theorem coordUntwistMap_def {N : ℕ} (γ : SpatialVec N → SpatialVec N) (r₀ : ℝ) :
    coordUntwistMap γ r₀ = fun z : ThinVec N ↦ by
      classical
      exact if h : ∃ w : SpatialVec N, w + z.snd • γ w = z.fst ∧ |z.snd| ≤ r₀ then
        rowVecToThin (Classical.choose h) z.snd
      else z := by
  ext z; rw [coordUntwistMap]

private theorem exists_unique_twist_preimage {N : ℕ} {γ : SpatialVec N → SpatialVec N}
    (hγ : Differentiable ℝ γ) {M_γ : ℝ} (hM₁ : ∀ w, ‖fderiv ℝ γ w‖ ≤ M_γ)
    {r₀ : ℝ} (hr₀ : r₀ * M_γ ≤ 1 / 2) (x : SpatialVec N) {y : ℝ} (hy : |y| ≤ r₀) :
    ∃! w : SpatialVec N, w + y • γ w = x := by
  have hc := contractingWith_twistFixedPointStep hγ hM₁ hr₀ x hy
  refine ⟨hc.fixedPoint (twistFixedPointStep γ x y), ?_, fun w' hw' ↦ hc.fixedPoint_unique ?_⟩
  · have hfp : x - y • γ (hc.fixedPoint (twistFixedPointStep γ x y)) =
        hc.fixedPoint (twistFixedPointStep γ x y) := hc.fixedPoint_isFixedPt
    exact add_eq_of_eq_sub hfp.symm
  · exact sub_eq_of_eq_add hw'.symm

theorem coordUntwistMap_snd {N : ℕ} (γ : SpatialVec N → SpatialVec N) (r₀ : ℝ) (z : ThinVec N) :
    (coordUntwistMap γ r₀ z).snd = z.snd := by
  classical
  rw [coordUntwistMap]
  split_ifs with h
  · exact rowVecToThin_snd _ _
  · rfl

theorem coordTwistMap_coordUntwistMap {N : ℕ} {γ : SpatialVec N → SpatialVec N}
    (hγ : Differentiable ℝ γ) {M_γ : ℝ} (hM₁ : ∀ w, ‖fderiv ℝ γ w‖ ≤ M_γ)
    {r₀ : ℝ} (hr₀ : r₀ * M_γ ≤ 1 / 2) {z : ThinVec N} (hz : |z.snd| ≤ r₀) :
    coordTwistMap γ (coordUntwistMap γ r₀ z) = z := by
  classical
  obtain ⟨w, hw, -⟩ := exists_unique_twist_preimage hγ hM₁ hr₀ z.fst hz
  have hex : ∃ w : SpatialVec N, w + z.snd • γ w = z.fst ∧ |z.snd| ≤ r₀ := ⟨w, hw, hz⟩
  rw [coordUntwistMap, dite_eq_left hex, coordTwistMap_apply,
    rowVecToThin_fst, rowVecToThin_snd, (Classical.choose_spec hex).1, rowVecToThin_fst_snd]

theorem coordUntwistMap_coordTwistMap {N : ℕ} {γ : SpatialVec N → SpatialVec N}
    (hγ : Differentiable ℝ γ) {M_γ : ℝ} (hM₁ : ∀ w, ‖fderiv ℝ γ w‖ ≤ M_γ)
    {r₀ : ℝ} (hr₀ : r₀ * M_γ ≤ 1 / 2) {w : ThinVec N} (hw : |w.snd| ≤ r₀) :
    coordUntwistMap γ r₀ (coordTwistMap γ w) = w := by
  classical
  have hz : |(coordTwistMap γ w).snd| ≤ r₀ := by simpa using hw
  have hex : ∃ u : SpatialVec N,
      u + (coordTwistMap γ w).snd • γ u = (coordTwistMap γ w).fst ∧
      |(coordTwistMap γ w).snd| ≤ r₀ :=
    ⟨w.fst, by simp, hz⟩
  rw [coordUntwistMap, dite_eq_left hex]
  obtain ⟨u₀, -, huniq⟩ := exists_unique_twist_preimage hγ hM₁ hr₀ (coordTwistMap γ w).fst hz
  have h1 : Classical.choose hex = u₀ := huniq _ (Classical.choose_spec hex).1
  have h2 : w.fst = u₀ := huniq _ (by simp)
  rw [h1, ← h2, coordTwistMap_snd, rowVecToThin_fst_snd]

theorem coordUntwistMap_zero_snd {N : ℕ} {γ : SpatialVec N → SpatialVec N}
    (hγ : Differentiable ℝ γ) {M_γ : ℝ} (hM₁ : ∀ w, ‖fderiv ℝ γ w‖ ≤ M_γ)
    {r₀ : ℝ} (hr₀0 : 0 ≤ r₀) (hr₀ : r₀ * M_γ ≤ 1 / 2) (x : SpatialVec N) :
    coordUntwistMap γ r₀ (rowVecToThin x 0) = rowVecToThin x 0 := by
  have h0 : |(rowVecToThin x 0).snd| ≤ r₀ := by rw [rowVecToThin_snd]; simpa using hr₀0
  simpa using coordUntwistMap_coordTwistMap hγ hM₁ hr₀ h0

/-- **Lemma `s2.lem4` (`\label{s2.lem4}`)**: uniform displacement estimate
`‖P⁻¹(x, y) - (x, y)‖ ≤ r * M_γ` on `ℝ^N × [-r, r]`. -/
theorem norm_coordUntwistMap_sub_le {N : ℕ} {γ : SpatialVec N → SpatialVec N}
    (hγ : Differentiable ℝ γ) {M_γ : ℝ} (hM₀ : ∀ w, ‖γ w‖ ≤ M_γ)
    (hM₁ : ∀ w, ‖fderiv ℝ γ w‖ ≤ M_γ) {r₀ r : ℝ} (hr₀ : r₀ * M_γ ≤ 1 / 2)
    (hrr₀ : r ≤ r₀) {z : ThinVec N} (hz : z ∈ thinProd univ (Icc (-r) r)) :
    ‖coordUntwistMap γ r₀ z - z‖ ≤ r * M_γ := by
  have hysnd : |z.snd| ≤ r := abs_le.mpr (mem_thinProd_iff.mp hz).2
  have hysnd₀ : |z.snd| ≤ r₀ := hysnd.trans hrr₀
  set w := coordUntwistMap γ r₀ z
  have hPw : coordTwistMap γ w = z := coordTwistMap_coordUntwistMap hγ hM₁ hr₀ hysnd₀
  have hwsnd : w.snd = z.snd := coordUntwistMap_snd γ r₀ z
  have hdiff : w - z = rowVecToThin (-(w.snd • γ w.fst)) 0 := by
    apply WithLp.ofLp_injective 2
    have hPw' := congrArg WithLp.ofLp hPw
    rw [coordTwistMap_apply] at hPw'
    rw [rowVecToThin_apply] at hPw' ⊢
    ext1
    · have h1 := congrArg Prod.fst hPw'
      change w.fst + w.snd • γ w.fst = z.fst at h1
      change w.fst - z.fst = -(w.snd • γ w.fst)
      rw [← h1]; abel
    · have h2 := congrArg Prod.snd hPw'
      change w.snd = z.snd at h2
      change w.snd - z.snd = 0
      rw [h2]; ring
  rw [hdiff]
  have hnorm0 : ‖rowVecToThin (-(w.snd • γ w.fst)) 0‖ = ‖w.snd • γ w.fst‖ := by
    have hsq := norm_sq_rowVecToThin (-(w.snd • γ w.fst)) 0
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
      norm_neg] at hsq
    nlinarith [norm_nonneg (rowVecToThin (-(w.snd • γ w.fst)) 0), norm_nonneg (w.snd • γ w.fst)]
  rw [hnorm0, norm_smul, Real.norm_eq_abs, hwsnd]
  exact mul_le_mul hysnd (hM₀ w.fst) (norm_nonneg _) ((abs_nonneg z.snd).trans hysnd)

/-- **Lemma `s2.lem1` (`\label{s2.lem1}`)**: for `0 < r < r₀ ≤ 1` with `r₀ * M_γ ≤ 1 / 2`,
`coordTwistMap γ` is a bijection on `thinProd univ (Icc (-r) r)`, its inverse
`Q = coordUntwistMap γ r₀` is `ContDiff ℝ 2` on `thinProd univ (Ioo (-r₀) r₀)`, and the first
and second Fréchet derivatives of `Q` are uniformly bounded on `thinProd univ (Icc (-r) r)`. -/
theorem coordTwistMap_diffeo {N : ℕ} {γ : SpatialVec N → SpatialVec N}
    (hγ : ContDiff ℝ 2 γ) {M_γ : ℝ} (hM₀ : ∀ x, ‖γ x‖ ≤ M_γ)
    (hM₁ : ∀ x, ‖fderiv ℝ γ x‖ ≤ M_γ) (hM₂ : ∀ x, ‖fderiv ℝ (fderiv ℝ γ) x‖ ≤ M_γ)
    {r₀ r : ℝ} (_hr : 0 < r) (hrr₀ : r < r₀) (hr₀1 : r₀ ≤ 1) (hr₀ : r₀ * M_γ ≤ 1 / 2) :
    let Q := coordUntwistMap γ r₀
    Set.BijOn (coordTwistMap γ) (thinProd univ (Icc (-r) r)) (thinProd univ (Icc (-r) r)) ∧
    ContDiffOn ℝ 2 Q (thinProd univ (Ioo (-r₀) r₀)) ∧
    (∀ z ∈ thinProd univ (Ioo (-r₀) r₀), coordTwistMap γ (Q z) = z ∧ Q (coordTwistMap γ z) = z) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ thinProd univ (Icc (-r) r),
      ‖fderiv ℝ Q z‖ ≤ C ∧ ‖fderiv ℝ (fderiv ℝ Q) z‖ ≤ C := by
  intro Q
  have hM0 : 0 ≤ M_γ := (norm_nonneg _).trans (hM₀ 0)
  have hdγ : Differentiable ℝ γ := hγ.differentiable (by norm_num)
  have hP_cd : ContDiff ℝ 2 (coordTwistMap γ) := contDiff_coordTwistMap hγ
  have hU₀_open : IsOpen (thinProd (univ : Set (SpatialVec N)) (Ioo (-r₀) r₀)) := by
    rw [thinProd_def]
    exact (isOpen_univ.prod isOpen_Ioo).preimage (WithLp.prod_continuous_ofLp 2 (SpatialVec N) ℝ)
  have hbij : Set.BijOn (coordTwistMap γ) (thinProd univ (Icc (-r) r))
      (thinProd univ (Icc (-r) r)) := by
    refine ⟨fun z hz ↦ ?_, fun z₁ hz₁ z₂ hz₂ hEq ↦ ?_, fun z hz ↦ ?_⟩
    · rw [mem_thinProd_iff] at hz ⊢
      exact ⟨trivial, by simpa using hz.2⟩
    · have h1 := abs_le.mpr (mem_thinProd_iff.mp hz₁).2
      have h2 := abs_le.mpr (mem_thinProd_iff.mp hz₂).2
      calc z₁ = Q (coordTwistMap γ z₁) :=
            (coordUntwistMap_coordTwistMap hdγ hM₁ hr₀ (h1.trans hrr₀.le)).symm
        _ = Q (coordTwistMap γ z₂) := by rw [hEq]
        _ = z₂ := coordUntwistMap_coordTwistMap hdγ hM₁ hr₀ (h2.trans hrr₀.le)
    · have h1 := abs_le.mpr (mem_thinProd_iff.mp hz).2
      refine ⟨Q z, ?_, coordTwistMap_coordUntwistMap hdγ hM₁ hr₀ (h1.trans hrr₀.le)⟩
      rw [mem_thinProd_iff] at hz ⊢
      exact ⟨trivial, by simpa [Q, coordUntwistMap_snd] using hz.2⟩
  have hinv_U₀ : ∀ z ∈ thinProd univ (Ioo (-r₀) r₀),
      coordTwistMap γ (Q z) = z ∧ Q (coordTwistMap γ z) = z := by
    intro z hz
    have h1 : |z.snd| ≤ r₀ := (abs_lt.mpr (mem_thinProd_iff.mp hz).2).le
    exact ⟨coordTwistMap_coordUntwistMap hdγ hM₁ hr₀ h1,
      coordUntwistMap_coordTwistMap hdγ hM₁ hr₀ h1⟩
  have hsmall_U₀ : ∀ w ∈ thinProd univ (Ioo (-r₀) r₀),
      ‖w.snd • fderiv ℝ γ w.fst‖ ≤ 1 / 2 := by
    intro w hw
    have h1 : |w.snd| ≤ r₀ := (abs_lt.mpr (mem_thinProd_iff.mp hw).2).le
    rw [norm_smul, Real.norm_eq_abs]
    calc |w.snd| * ‖fderiv ℝ γ w.fst‖
      _ ≤ r₀ * M_γ := mul_le_mul h1 (hM₁ w.fst) (norm_nonneg _) ((abs_nonneg w.snd).trans h1)
      _ ≤ 1 / 2 := hr₀
  have hQ_mem : ∀ z ∈ thinProd univ (Ioo (-r₀) r₀), Q z ∈ thinProd univ (Ioo (-r₀) r₀) := by
    intro z hz
    rw [mem_thinProd_iff] at hz ⊢
    exact ⟨trivial, by simpa [Q, coordUntwistMap_snd] using hz.2⟩
  have hQ_fderiv : ∀ (z : ThinVec N) (hz : z ∈ thinProd univ (Ioo (-r₀) r₀)),
      HasFDerivAt Q ((coordTwistDerivEquiv γ (Q z)
        (lt_of_le_of_lt (hsmall_U₀ (Q z) (hQ_mem z hz)) (by norm_num : (1 : ℝ) / 2 < 1))).symm :
        ThinVec N →L[ℝ] ThinVec N) z := by
    intro z hz
    have hsmall : ‖(Q z).snd • fderiv ℝ γ (Q z).fst‖ < 1 :=
      lt_of_le_of_lt (hsmall_U₀ (Q z) (hQ_mem z hz)) (by norm_num)
    have hf : HasStrictFDerivAt (coordTwistMap γ)
        (coordTwistDerivEquiv γ (Q z) hsmall : ThinVec N →L[ℝ] ThinVec N) (Q z) := by
      rw [coordTwistDerivEquiv_toCLM]
      exact (hP_cd.contDiffAt (n := 2) (x := Q z)).hasStrictFDerivAt
        (hasFDerivAt_coordTwistMap (hdγ (Q z).fst)) two_ne_zero
    have hleft : ∀ᶠ w in 𝓝 (Q z), Q (coordTwistMap γ w) = w := by
      filter_upwards [hU₀_open.mem_nhds (hQ_mem z hz)] with w hw
      exact (hinv_U₀ w hw).2
    have hres := hf.to_local_left_inverse hleft
    rw [(hinv_U₀ z hz).1] at hres
    exact hres.hasFDerivAt
  have hQ_cd : ContDiffOn ℝ 2 Q (thinProd univ (Ioo (-r₀) r₀)) := by
    intro z hz
    have hsmall : ‖(Q z).snd • fderiv ℝ γ (Q z).fst‖ < 1 :=
      lt_of_le_of_lt (hsmall_U₀ (Q z) (hQ_mem z hz)) (by norm_num)
    have hcdP : ContDiffAt ℝ 2 (coordTwistMap γ) (Q z) := hP_cd.contDiffAt
    have hder : HasFDerivAt (coordTwistMap γ)
        (coordTwistDerivEquiv γ (Q z) hsmall : ThinVec N →L[ℝ] ThinVec N) (Q z) := by
      rw [coordTwistDerivEquiv_toCLM]
      exact hasFDerivAt_coordTwistMap (hdγ (Q z).fst)
    have hf : HasStrictFDerivAt (coordTwistMap γ)
        (coordTwistDerivEquiv γ (Q z) hsmall : ThinVec N →L[ℝ] ThinVec N) (Q z) :=
      hcdP.hasStrictFDerivAt hder two_ne_zero
    have hleft : ∀ᶠ w in 𝓝 (Q z), Q (coordTwistMap γ w) = w := by
      filter_upwards [hU₀_open.mem_nhds (hQ_mem z hz)] with w hw
      exact (hinv_U₀ w hw).2
    have hev : Q =ᶠ[𝓝 z] hf.localInverse (coordTwistMap γ)
        (coordTwistDerivEquiv γ (Q z) hsmall) (Q z) := by
      have huniq := hf.localInverse_unique hleft
      rwa [(hinv_U₀ z hz).1] at huniq
    have hloc : ContDiffAt ℝ 2 (hf.localInverse (coordTwistMap γ)
        (coordTwistDerivEquiv γ (Q z) hsmall) (Q z)) z := by
      have h1 := hcdP.to_localInverse hder two_ne_zero
      rwa [(hinv_U₀ z hz).1] at h1
    exact (hloc.congr_of_eventuallyEq hev).contDiffWithinAt
  let C₁ : ℝ := 3 + 2 * M_γ
  let C₂ : ℝ := C₁ ^ 3 * (3 * M_γ)
  refine ⟨hbij, hQ_cd, hinv_U₀, max C₁ C₂, by positivity, fun z hz ↦ ?_⟩
  have hz_U₀ : z ∈ thinProd univ (Ioo (-r₀) r₀) := by
    rw [mem_thinProd_iff] at hz ⊢
    exact ⟨trivial, Icc_subset_Ioo (neg_lt_neg hrr₀) hrr₀ hz.2⟩
  have hQz_U₀ : Q z ∈ thinProd univ (Ioo (-r₀) r₀) := hQ_mem z hz_U₀
  have hDQ_norm : ‖fderiv ℝ Q z‖ ≤ C₁ := by
    rw [(hQ_fderiv z hz_U₀).fderiv]
    exact norm_coordTwistDerivEquiv_symm_le γ (Q z) (hM₀ (Q z).fst) (hsmall_U₀ (Q z) hQz_U₀)
  have hD2Q_norm : ‖fderiv ℝ (fderiv ℝ Q) z‖ ≤ C₂ := by
    let w := Q z
    have hwP : coordTwistMap γ w = z := (hinv_U₀ z hz_U₀).1
    have hcomp_eq : (fun x ↦ (fderiv ℝ Q (coordTwistMap γ x)).comp (fderiv ℝ (coordTwistMap γ) x))
        =ᶠ[𝓝 w] fun _ ↦ ContinuousLinearMap.id ℝ (ThinVec N) := by
      have hP_cont : Continuous (coordTwistMap γ) := hP_cd.continuous
      have hpre : coordTwistMap γ ⁻¹' thinProd univ (Ioo (-r₀) r₀) ∈ 𝓝 w :=
        hP_cont.continuousAt.preimage_mem_nhds (by rw [hwP]; exact hU₀_open.mem_nhds hz_U₀)
      filter_upwards [hU₀_open.mem_nhds hQz_U₀, hpre] with x hx hPx
      ext v
      have hdiff1 : DifferentiableAt ℝ Q (coordTwistMap γ x) := (hQ_fderiv _ hPx).differentiableAt
      have hdiff2 : DifferentiableAt ℝ (coordTwistMap γ) x :=
        (hasFDerivAt_coordTwistMap (hdγ x.fst)).differentiableAt
      have hchain : fderiv ℝ (fun y ↦ Q (coordTwistMap γ y)) x =
          (fderiv ℝ Q (coordTwistMap γ x)).comp (fderiv ℝ (coordTwistMap γ) x) :=
        fderiv_comp x hdiff1 hdiff2
      have hid : (fun y ↦ Q (coordTwistMap γ y)) =ᶠ[𝓝 x] id := by
        filter_upwards [hU₀_open.mem_nhds hx] with y hy
        exact (hinv_U₀ y hy).2
      rw [← hchain, hid.fderiv_eq, fderiv_id]
    have hdiff_DQ : DifferentiableAt ℝ (fderiv ℝ Q) z :=
      ((hQ_cd.contDiffAt (hU₀_open.mem_nhds hz_U₀)).fderiv_right (m := 1)
        (by norm_num)).differentiableAt (by norm_num)
    have hdiff_DQ' : DifferentiableAt ℝ (fderiv ℝ Q) (coordTwistMap γ w) := by rwa [hwP]
    have hdiff_DP : DifferentiableAt ℝ (fderiv ℝ (coordTwistMap γ)) w :=
      ((hP_cd.contDiffAt (x := w)).fderiv_right (m := 1) (by norm_num)).differentiableAt
        (by norm_num)
    have hdiff_DQP : DifferentiableAt ℝ (fun x ↦ fderiv ℝ Q (coordTwistMap γ x)) w :=
      hdiff_DQ'.comp w (hasFDerivAt_coordTwistMap (hdγ w.fst)).differentiableAt
    have hfderiv_zero : fderiv ℝ (fun x ↦
        (fderiv ℝ Q (coordTwistMap γ x)).comp (fderiv ℝ (coordTwistMap γ) x)) w = 0 := by
      rw [hcomp_eq.fderiv_eq, fderiv_const_apply]
    have hbilin := hdiff_DQP.hasFDerivAt.clm_comp hdiff_DP.hasFDerivAt
    have hchain_DQ : fderiv ℝ (fun x ↦ fderiv ℝ Q (coordTwistMap γ x)) w =
        (fderiv ℝ (fderiv ℝ Q) z).comp (fderiv ℝ (coordTwistMap γ) w) := by
      have h := fderiv_comp w hdiff_DQ' (hasFDerivAt_coordTwistMap (hdγ w.fst)).differentiableAt
      rw [hwP] at h
      exact h
    have hD2P_bound : ‖fderiv ℝ (fderiv ℝ (coordTwistMap γ)) w‖ ≤ 3 * M_γ := by
      have hwsnd1 : |w.snd| ≤ 1 :=
        (abs_lt.mpr (mem_thinProd_iff.mp hQz_U₀).2).le.trans hr₀1
      exact norm_fderiv_fderiv_coordTwistMap_le hγ hM₁ hM₂ hwsnd1
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
    let h := fderiv ℝ Q z u
    have hDP_h : fderiv ℝ (coordTwistMap γ) w h = u := by
      have h1 := (hasFDerivAt_coordTwistMap (hdγ w.fst)).fderiv
      have h2 := (hQ_fderiv z hz_U₀).fderiv
      change (fderiv ℝ (coordTwistMap γ) (Q z)) (fderiv ℝ Q z u) = u
      rw [h1, h2, ← coordTwistDerivEquiv_apply]
      exact (coordTwistDerivEquiv γ (Q z)
        (lt_of_le_of_lt (hsmall_U₀ (Q z) hQz_U₀) (by norm_num))).apply_symm_apply u
    have h0_simpl : (fderiv ℝ (fderiv ℝ Q) z u).comp (fderiv ℝ (coordTwistMap γ) w) +
        (fderiv ℝ Q z).comp (fderiv ℝ (fderiv ℝ (coordTwistMap γ)) w h) = 0 := by
      have h0_eval : (fderiv ℝ (fun x ↦
          (fderiv ℝ Q (coordTwistMap γ x)).comp (fderiv ℝ (coordTwistMap γ) x)) w h) = 0 := by
        rw [hfderiv_zero]; rfl
      simp only [hbilin.fderiv, add_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.compL_apply, ContinuousLinearMap.flip_apply, hwP, hchain_DQ]
        at h0_eval
      rw [hDP_h, add_comm] at h0_eval
      exact h0_eval
    have hD2Q_u : fderiv ℝ (fderiv ℝ Q) z u =
        -((fderiv ℝ Q z).comp (fderiv ℝ (fderiv ℝ (coordTwistMap γ)) w h)).comp (fderiv ℝ Q z) := by
      have hneg := eq_neg_of_add_eq_zero_left h0_simpl
      ext v
      have hv := congrArg (fun L : ThinVec N →L[ℝ] ThinVec N ↦ L (fderiv ℝ Q z v)) hneg
      have hDP_DQ : fderiv ℝ (coordTwistMap γ) w (fderiv ℝ Q z v) = v := by
        have h1 := (hasFDerivAt_coordTwistMap (hdγ w.fst)).fderiv
        have h2 := (hQ_fderiv z hz_U₀).fderiv
        change (fderiv ℝ (coordTwistMap γ) (Q z)) (fderiv ℝ Q z v) = v
        rw [h1, h2, ← coordTwistDerivEquiv_apply]
        exact (coordTwistDerivEquiv γ (Q z)
          (lt_of_le_of_lt (hsmall_U₀ (Q z) hQz_U₀) (by norm_num))).apply_symm_apply v
      simpa [hDP_DQ] using hv
    rw [hD2Q_u, norm_neg]
    have hh_norm : ‖h‖ ≤ C₁ * ‖u‖ :=
      (fderiv ℝ Q z).le_of_opNorm_le hDQ_norm u
    calc ‖((fderiv ℝ Q z).comp (fderiv ℝ (fderiv ℝ (coordTwistMap γ)) w h)).comp (fderiv ℝ Q z)‖
      _ ≤ ‖(fderiv ℝ Q z).comp (fderiv ℝ (fderiv ℝ (coordTwistMap γ)) w h)‖ * ‖fderiv ℝ Q z‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (‖fderiv ℝ Q z‖ * ‖fderiv ℝ (fderiv ℝ (coordTwistMap γ)) w h‖) * ‖fderiv ℝ Q z‖ := by
          gcongr; exact ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (C₁ * (3 * M_γ * ‖h‖)) * C₁ := by
          gcongr
          exact (fderiv ℝ (fderiv ℝ (coordTwistMap γ)) w).le_of_opNorm_le hD2P_bound h
      _ ≤ (C₁ * (3 * M_γ * (C₁ * ‖u‖))) * C₁ := by gcongr
      _ = C₂ * ‖u‖ := by dsimp [C₂]; ring
  exact ⟨hDQ_norm.trans (le_max_left _ _), hD2Q_norm.trans (le_max_right _ _)⟩

end UntwistMap

end Papers.arxiv_2604_05578
