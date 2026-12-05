module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaguang Yang, "An arc-search BFGS algorithm
   for unconstrained nonlinear optimization problems", arXiv:2606.01506,
   https://arxiv.org/abs/2606.01506v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_01506.ArcWolfeAndMatrix
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Genuine-Carrier Counterexamples for Compiled Source Discrepancies

Two-dimensional counterexamples on `EuclideanSpace ℝ (Fin 2)` for the mathematical discrepancies
documented in `README.md#formalization-notes` against `arXiv:2606.01506v1` (`arcBFGS.tex`),
verified under standard Lean axioms:

* `erratum_algo1_secantVecZMinus_fin2` (`arcBFGS.tex:392`, Algorithm 2.1 Step 11): `secantVecZMinus`
  yields `z ⬝ᵥ s = -1 < 0` and an indefinite inverse BFGS update on `f z = (1 / 2) * ‖z‖ ^ 2`.
* `erratum_inGammaRangeOriginal_middle_branch_fin2` (`arcBFGS.tex:368, 479-494`, Eq. `\ref{gamma}`
  & Lemma 3.2): `γ = 0` on `s ⬝ᵥ s = y ⬝ᵥ s` in `InGammaRangeOriginal` violates
  `CurvatureUpperCondition`.
* `erratum_lemma_ykskp0_large_arc_fin2` (`arcBFGS.tex:425-428`, Lemma 3.1 `\label{ykskp0}`): an arc
  step `α = π / 2` on a bounded-below quartic satisfies `SatisfiesArcWolfe` yet gives
  `y ⬝ᵥ s = -23 / 4 < 0`.
* `erratum_lemma_arcWolfe_fixed_sigma_fin2` (`arcBFGS.tex:623-626`, Lemma 3.5 `\label{arcWolfe}`):
  fixed `0 < σ₁ < σ₂ < 1` admits no Wolfe step on unbounded linear descent and fails on every
  interval `(0, α₀)` on `f z = (1 / 2) * ‖z‖ ^ 2`.
* `erratum_thm_nocedal_cosSearchAngle_tendsto_zero_fin2` (`arcBFGS.tex:762-775`, Theorem 3.3
  `\label{nocedal}`): a valid run `r : IsArcBFGSRun f` on a Lipschitz-gradient quadratic with
  `cosSearchAngle f (r.x k) (r.d k) → 0`.
* `erratum_thm_superlinear_without_sin_alpha_one_fin2` (`arcBFGS.tex:783-786`, Theorem 3.4): a
  valid run `r : IsArcBFGSRun f` on `f z = (1 / 2) * ‖z‖ ^ 2` satisfying Assumptions 1–4 and
  `‖s^k‖ = o(1 / k^{1 + ε})` for all `ε > 0`, yet converging only linearly with ratio `1 / 2`.
-/

public section

open Asymptotics Filter Matrix Set
open scoped Gradient InnerProductSpace RealInnerProductSpace Topology

namespace Papers.arxiv_2606_01506

section Helpers2D

private abbrev R2 := EuclideanSpace ℝ (Fin 2)
private noncomputable abbrev proj2 (i : Fin 2) : StrongDual ℝ R2 := EuclideanSpace.proj (𝕜 := ℝ) i

private lemma inner_eq_dotProduct2 (u v : R2) : ⟪u, v⟫_ℝ = u.ofLp ⬝ᵥ v.ofLp := by
  simp [PiLp.inner_apply, dotProduct, mul_comm]

private lemma norm_sq_eq2 (z : R2) : ‖z‖ ^ 2 = (z 0) ^ 2 + (z 1) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]

private lemma le_norm_of_sq_le {c : ℝ} {v : R2} (h : c ^ 2 ≤ (v 0) ^ 2 + (v 1) ^ 2) : c ≤ ‖v‖ := by
  nlinarith [norm_nonneg v, norm_sq_eq2 v]

private lemma ne_zero_of_coord0 {v : R2} (h : v 0 ≠ 0) : v ≠ 0 := fun h0 ↦ h (by rw [h0]; rfl)

private lemma sqrt_four : Real.sqrt 4 = 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private lemma hasFDerivAt_coord_sq2 (i : Fin 2) (z : R2) :
    HasFDerivAt (fun y : R2 ↦ (y i) ^ 2) ((2 * z i) • proj2 i) z :=
  (((proj2 i).hasFDerivAt (x := z)).pow 2).congr_fderiv (by ext v; dsimp only [proj2]; simp)

private lemma grad_apply_eq_fderiv_single {f : R2 → ℝ} (z : R2) (j : Fin 2) :
    (∇ f z).ofLp j = fderiv ℝ f z (EuclideanSpace.single j (1 : ℝ)) := by
  have h : (∇ f z).ofLp j = ⟪∇ f z, EuclideanSpace.single j (1 : ℝ)⟫_ℝ := by
    simp only [EuclideanSpace.inner_single_right, one_mul, starRingEnd_apply, star_trivial]
  rw [h, gradient, InnerProductSpace.toDual_symm_apply]

private noncomputable def crossQuad (b : ℝ) (z : R2) : ℝ :=
  (1 / 2 : ℝ) * (z 0) ^ 2 + b * (z 0) * (z 1) + (1 / 2 : ℝ) * (z 1) ^ 2

private lemma contDiff_crossQuad (b : ℝ) : ContDiff ℝ ⊤ (crossQuad b) :=
  ((contDiff_const.mul ((proj2 0).contDiff.pow 2)).add
    ((contDiff_const.mul (proj2 0).contDiff).mul (proj2 1).contDiff)).add
    (contDiff_const.mul ((proj2 1).contDiff.pow 2))

private lemma hasFDerivAt_crossQuad (b : ℝ) (z : R2) :
    HasFDerivAt (crossQuad b) ((z 0 + b * z 1) • proj2 0 + (b * z 0 + z 1) • proj2 1) z := by
  have ht1 := (((proj2 0).hasFDerivAt (x := z)).const_mul b).mul ((proj2 1).hasFDerivAt (x := z))
  convert (((hasFDerivAt_coord_sq2 0 z).const_mul (1 / 2 : ℝ)).add ht1).add
    ((hasFDerivAt_coord_sq2 1 z).const_mul (1 / 2 : ℝ)) using 1
  · ext v; dsimp only [crossQuad, proj2]; simp
  · ext v; dsimp only [proj2]; simp; ring

private lemma grad_crossQuad (b : ℝ) (z : R2) :
    ∇ (crossQuad b) z = WithLp.toLp 2 ![z 0 + b * z 1, b * z 0 + z 1] := by
  ext j; rw [grad_apply_eq_fderiv_single z j, (hasFDerivAt_crossQuad b z).fderiv]
  fin_cases j <;> simp

private lemma grad_sub_ofLp (b : ℝ) (u v : R2) :
    (∇ (crossQuad b) u - ∇ (crossQuad b) v).ofLp =
      ![u 0 + b * u 1 - (v 0 + b * v 1), b * u 0 + u 1 - (b * v 0 + v 1)] := by
  change (∇ (crossQuad b) u).ofLp - (∇ (crossQuad b) v).ofLp = _
  rw [grad_crossQuad, grad_crossQuad]; ext i; fin_cases i <;> simp

private lemma half_norm_sq_eq_crossQuad : (fun z : R2 ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) = crossQuad 0 := by
  ext z; rw [norm_sq_eq2]; dsimp only [crossQuad]; ring

private lemma contDiff_half_norm_sq : ContDiff ℝ ⊤ (fun z : R2 ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) :=
  half_norm_sq_eq_crossQuad ▸ contDiff_crossQuad 0

private lemma grad_half_norm_sq (z : R2) : ∇ (fun y : R2 ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) z = z := by
  rw [half_norm_sq_eq_crossQuad, grad_crossQuad]; ext j; fin_cases j <;> simp

private lemma hessianMatrix_half_norm_sq (z : R2) :
    Optimization.hessianMatrix (fun y : R2 ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) z = 1 := by
  have hEq : fderiv ℝ (crossQuad 0) = fun y : R2 ↦ (y 0) • proj2 0 + (y 1) • proj2 1 := by
    ext y v; rw [(hasFDerivAt_crossQuad 0 y).fderiv]; simp
  have hf2 : fderiv ℝ (fderiv ℝ (crossQuad 0)) z =
      (proj2 0).smulRight (proj2 0) + (proj2 1).smulRight (proj2 1) := by
    rw [hEq]
    exact (((proj2 0).hasFDerivAt (x := z) |>.smul_const (proj2 0)).add
      ((proj2 1).hasFDerivAt (x := z) |>.smul_const (proj2 1))).fderiv
  ext j k; rw [half_norm_sq_eq_crossQuad, Optimization.hessianMatrix_apply, hf2]
  fin_cases j <;> fin_cases k <;> norm_num

private lemma bddBelow_half_norm_sq : BddBelow (Set.range (fun z : R2 ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2)) :=
  ⟨0, by rintro _ ⟨z, rfl⟩; positivity⟩

private lemma bfgsInvUpdate_one_self {s : Fin 2 → ℝ} (hs : s ⬝ᵥ s ≠ 0) :
    Optimization.bfgsInvUpdate (1 : Matrix (Fin 2) (Fin 2) ℝ) s s = 1 := by
  ext i j; rw [Optimization.bfgsInvUpdate_apply, Matrix.vecMul_one, Matrix.one_mulVec]
  field_simp [hs]; ring

private lemma bfgsInvUpdate_smul (B : Matrix (Fin 2) (Fin 2) ℝ) (d w : Fin 2 → ℝ)
    {t : ℝ} (ht : t ≠ 0) :
    Optimization.bfgsInvUpdate B (t • d) (t • w) = Optimization.bfgsInvUpdate B d w := by
  ext i j; simp only [Optimization.bfgsInvUpdate_apply, Matrix.mulVec, Matrix.vecMul, dotProduct,
    Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul]
  by_cases hwd : w 0 * d 0 + w 1 * d 1 = 0
  · have htwd : t * w 0 * (t * d 0) + t * w 1 * (t * d 1) = 0 := by linear_combination t ^ 2 * hwd
    simp [hwd, htwd]
  · have hmul : t * w 0 * (t * d 0) + t * w 1 * (t * d 1) = t ^ 2 * (w 0 * d 0 + w 1 * d 1) := by
      ring
    have htwd : t * w 0 * (t * d 0) + t * w 1 * (t * d 1) ≠ 0 :=
      hmul ▸ mul_ne_zero (pow_ne_zero 2 ht) hwd
    field_simp [ht, hwd, htwd]

end Helpers2D

/-- On `f z = (1 / 2) * ‖z‖ ^ 2` on `EuclideanSpace ℝ (Fin 2)`, stepping from `x = 0` to
`x' = (1, 0)` satisfies `SatisfiesSecantBounds (1 / 2) 2 s y`, `InGammaRange (1 / 2) 2 s y 0`, and
`0 < y ⬝ᵥ s`, yet evaluating `secantVecZMinus 0 s y` gives `secantVecZMinus 0 s y ⬝ᵥ s = -1 < 0`
and yields an indefinite inverse BFGS update matrix. -/
theorem erratum_algo1_secantVecZMinus_fin2 :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2
    let x : EuclideanSpace ℝ (Fin 2) := 0
    let x' : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let s : Fin 2 → ℝ := (x' - x).ofLp
    let y : Fin 2 → ℝ := (∇ f x' - ∇ f x).ofLp
    ContDiff ℝ ⊤ f ∧ (0 : ℝ) ∈ Set.Icc 0 1 ∧ SatisfiesSecantBounds (1 / 2) 2 s y ∧
      InGammaRange (1 / 2) 2 s y 0 ∧ 0 < y ⬝ᵥ s ∧ secantVecZMinus 0 s y ⬝ᵥ s = -1 ∧
      secantVecZMinus 0 s y ⬝ᵥ s < 0 ∧
      ¬ (Optimization.bfgsInvUpdate (1 : Matrix (Fin 2) (Fin 2) ℝ) s
          (secantVecZMinus 0 s y)).PosDef := by
  intro f x x' s y
  have hs : s = ![1, 0] := by ext i; fin_cases i <;> simp [s, x', x]
  have hy : y = ![1, 0] := by
    change (∇ f x' - ∇ f x).ofLp = ![1, 0]; rw [grad_half_norm_sq, grad_half_norm_sq]; exact hs
  have hsb : SatisfiesSecantBounds (1 / 2) 2 s y := by
    rw [satisfiesSecantBounds_iff, hs, hy]; norm_num [dotProduct, Fin.sum_univ_two]
  have hγ : InGammaRange (1 / 2) 2 s y 0 :=
    (inGammaRange_iff_Icc_of_satisfiesSecantBounds (by norm_num) hsb).mpr (by norm_num)
  have hz : secantVecZMinus 0 s y = ![-1, 0] := by
    ext i; fin_cases i <;> simp [secantVecZMinus_apply, hs, hy]
  have hzs : secantVecZMinus 0 s y ⬝ᵥ s = -1 := by
    rw [hz, hs]; norm_num [dotProduct, Fin.sum_univ_two]
  refine ⟨contDiff_half_norm_sq, by norm_num, hsb, hγ,
    by rw [hs, hy]; norm_num [dotProduct, Fin.sum_univ_two], hzs, by linarith, fun hpd ↦ ?_⟩
  have hmul := Optimization.bfgsInvUpdate_mulVec (1 : Matrix (Fin 2) (Fin 2) ℝ) (by linarith [hzs])
  have hpos := hpd.dotProduct_mulVec_pos (x := secantVecZMinus 0 s y)
    (by rw [hz]; intro h0; have hv := congr_fun h0 0; norm_num at hv)
  simp only [star_trivial, hmul, hzs] at hpos; linarith

/-- On the smooth quadratic `f z = (1 / 2) * z₀² + 3 z₀ z₁ + (1 / 2) * z₁²`, stepping from `0` to
`(1, 0)` hits the middle branch `s ⬝ᵥ s = y ⬝ᵥ s` (`= 1`) with `y = (1, 3)` and `y ⬝ᵥ y = 10`:
the parameter `γ = 0` belongs to `InGammaRangeOriginal (1 / 2) 2 s y` yet violates both
`InGammaRange (1 / 2) 2 s y` and `CurvatureUpperCondition 2 s (secantVecZ 0 s y)`. -/
theorem erratum_inGammaRangeOriginal_middle_branch_fin2 :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun z ↦ (1 / 2 : ℝ) * (z 0) ^ 2 + 3 * (z 0) * (z 1) + (1 / 2 : ℝ) * (z 1) ^ 2
    let x : EuclideanSpace ℝ (Fin 2) := 0
    let x' : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let s : Fin 2 → ℝ := (x' - x).ofLp
    let y : Fin 2 → ℝ := (∇ f x' - ∇ f x).ofLp
    let m : ℝ := 1 / 2; let M : ℝ := 2
    ContDiff ℝ ⊤ f ∧ (0 < m ∧ m < 1 ∧ 1 < M) ∧ s ⬝ᵥ s = y ⬝ᵥ s ∧
      InGammaRangeOriginal m M s y 0 ∧ ¬ InGammaRange m M s y 0 ∧
      ¬ CurvatureUpperCondition M s (secantVecZ 0 s y) := by
  intro f x x' s y m M
  have hf_eq : f = crossQuad 3 := rfl
  have hs : s = ![1, 0] := by ext i; fin_cases i <;> simp [s, x', x]
  have hy : y = ![1, 3] := by
    change (∇ (crossQuad 3) x' - ∇ (crossQuad 3) x).ofLp = ![1, 3]
    rw [grad_sub_ofLp]; ext i; fin_cases i <;> norm_num [x', x]
  have heq : s ⬝ᵥ s = y ⬝ᵥ s := by rw [hs, hy]; norm_num [dotProduct, Fin.sum_univ_two]
  have hnot_up : ¬ CurvatureUpperCondition M s (secantVecZ 0 s y) := by
    rw [curvatureUpperCondition_iff, secantVecZ_zero, hs, hy]
    norm_num [M, dotProduct, Fin.sum_univ_two]
  exact ⟨hf_eq ▸ contDiff_crossQuad 3, by norm_num [m, M], heq,
    (inGammaRangeOriginal_iff _ _ _ _ _).mpr
      ⟨fun h ↦ by linarith [heq], fun _ ↦ by norm_num, fun h ↦ by linarith [heq]⟩,
    fun hγ ↦ hnot_up (curvatureUpperCondition_of_inGammaRange (m := m) (by norm_num [M]) hγ),
    hnot_up⟩

/-- On the smooth bounded-below objective `f z = (1 / 2) * z₀² + (1 / 4) * (z₁² - 4)²` (with
strict local minimizer `(0, 2)`), an arc step of length `α = π / 2` from `x = (3, 1)` along
descent direction `d = (-3, 0)` and curvature vector `dDot = (-1 / 2, 2)` satisfies
`SatisfiesArcWolfe f x d dDot (1 / 10) (3 / 4) (π / 2)` yet yields negative secant inner product
`y ⬝ᵥ s = -23 / 4 < 0`. -/
theorem erratum_lemma_ykskp0_large_arc_fin2 :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun z ↦ (1 / 2 : ℝ) * (z 0) ^ 2 + (1 / 4 : ℝ) * ((z 1) ^ 2 - 4) ^ 2
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, 1]
    let d : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-3, 0]
    let dDot : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1 / 2, 2]
    let α : ℝ := Real.pi / 2; let σ₁ : ℝ := 1 / 10; let σ₂ : ℝ := 3 / 4
    ContDiff ℝ ⊤ f ∧ BddBelow (Set.range f) ∧
      Optimization.IsStrictLocalMinOn f Set.univ (WithLp.toLp 2 ![0, 2]) ∧
      (0 < σ₁ ∧ σ₁ < σ₂ ∧ σ₂ < 1) ∧ 0 < α ∧ IsDescentDirection f x d ∧
      SatisfiesArcWolfe f x d dDot σ₁ σ₂ α ∧
      (∇ f (arcStep x d dDot α) - ∇ f x).ofLp ⬝ᵥ (arcStep x d dDot α - x).ofLp = -23 / 4 ∧
      (∇ f (arcStep x d dDot α) - ∇ f x).ofLp ⬝ᵥ (arcStep x d dDot α - x).ofLp < 0 := by
  intro f x d dDot α σ₁ σ₂
  have hcd : ContDiff ℝ ⊤ f := (contDiff_const.mul ((proj2 0).contDiff.pow 2)).add
    (contDiff_const.mul ((((proj2 1).contDiff.pow 2).sub contDiff_const).pow 2))
  have hmin : Optimization.IsStrictLocalMinOn f Set.univ (WithLp.toLp 2 ![0, 2]) := by
    let xStar : R2 := WithLp.toLp 2 ![0, 2]; rw [Optimization.isStrictLocalMinOn_iff]
    refine ⟨Set.mem_univ _, Filter.eventually_of_mem (Metric.ball_mem_nhds xStar two_pos) ?_⟩
    intro z hz _ hne
    have hdist : ‖z - xStar‖ < 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
    have hnorm := norm_sq_eq2 (z - xStar)
    simp only [PiLp.sub_apply, xStar, Matrix.cons_val_zero, Matrix.cons_val_one] at hnorm
    have hz1_pos : 0 < z 1 := by
      have hsq : (z 1 - 2) ^ 2 < 4 := by nlinarith [norm_nonneg (z - xStar), sq_nonneg (z 0 - 0)]
      nlinarith
    rw [show f xStar = 0 by norm_num [f, xStar]]
    refine lt_of_le_of_ne (by dsimp only [f]; positivity) fun h0 ↦ hne ?_
    dsimp only [f] at h0
    have hz0 : z 0 = 0 := by nlinarith [sq_nonneg (z 0), sq_nonneg ((z 1) ^ 2 - 4)]
    have hz1 : z 1 = 2 := by
      rcases mul_eq_zero.mp (show (z 1 - 2) * (z 1 + 2) = 0 by
        nlinarith [sq_nonneg (z 0), sq_nonneg ((z 1) ^ 2 - 4)]) with h1 | h2 <;> linarith
    ext i; dsimp only [xStar]; fin_cases i <;> simp [hz0, hz1]
  have hgrad : ∀ z : R2, ∇ f z = WithLp.toLp 2 ![z 0, z 1 * ((z 1) ^ 2 - 4)] := fun z ↦ by
    have ht0 := (hasFDerivAt_coord_sq2 0 z).const_mul (1 / 2 : ℝ)
    have ht1 := (((hasFDerivAt_coord_sq2 1 z).sub_const 4).pow 2).const_mul (1 / 4 : ℝ)
    have hsum : HasFDerivAt f ((z 0) • proj2 0 + (z 1 * ((z 1) ^ 2 - 4)) • proj2 1) z := by
      convert ht0.add ht1 using 1; ext v; simp [proj2]; ring
    ext j; rw [grad_apply_eq_fderiv_single z j, hsum.fderiv]; fin_cases j <;> simp
  have hx' : arcStep x d dDot α = WithLp.toLp 2 ![1 / 2, -1] := by
    ext i; rw [arcStep_apply]; fin_cases i <;> simp [x, d, dDot, α] <;> ring
  have hgx : ∇ f x = WithLp.toLp 2 ![3, -3] := by rw [hgrad x]; ext i; fin_cases i <;> norm_num [x]
  have hgx' : ∇ f (arcStep x d dDot α) = WithLp.toLp 2 ![1 / 2, 3] := by
    rw [hx', hgrad]; ext i; fin_cases i <;> norm_num
  have hinner_xd : ⟪∇ f x, d⟫_ℝ = -9 := by
    rw [inner_eq_dotProduct2, hgx]; norm_num [d, dotProduct, Fin.sum_univ_two]
  have hα_pos : 0 < α := div_pos Real.pi_pos two_pos
  have hwolfe : SatisfiesArcWolfe f x d dDot σ₁ σ₂ α := by
    rw [satisfiesArcWolfe_iff, hinner_xd]; refine ⟨hα_pos, ?_, ?_⟩
    · rw [hx', show f x = 27 / 4 by norm_num [f, x],
        show f (WithLp.toLp 2 ![1 / 2, -1]) = 19 / 8 by norm_num [f]]
      dsimp only [σ₁, α]; linarith [Real.pi_le_four]
    · rw [inner_eq_dotProduct2, hgx']; norm_num [σ₂, d, dotProduct, Fin.sum_univ_two]
  have hys : (∇ f (arcStep x d dDot α) - ∇ f x).ofLp ⬝ᵥ (arcStep x d dDot α - x).ofLp =
      -23 / 4 := by
    change ((∇ f (arcStep x d dDot α)).ofLp - (∇ f x).ofLp) ⬝ᵥ
      ((arcStep x d dDot α).ofLp - x.ofLp) = -23 / 4
    rw [hgx', hgx, hx']; norm_num [x, dotProduct, Fin.sum_univ_two]
  exact ⟨hcd, ⟨0, by rintro _ ⟨z, rfl⟩; positivity⟩, hmin, by norm_num [σ₁, σ₂], hα_pos,
    by rw [isDescentDirection_iff, hinner_xd]; norm_num, hwolfe, hys, by linarith⟩

/-- Counterexamples for fixed Wolfe parameters `0 < σ₁ < σ₂ < 1`:
(1) on the unbounded linear objective `f z = -z₀`, `d = (1, 0)` is a descent direction at `x = 0`
with `dDot = 0`, yet no `α > 0` satisfies `SatisfiesArcWolfe f x d dDot σ₁ σ₂ α`;
(2) on the bounded-below strongly convex quadratic `f z = (1 / 2) * ‖z‖ ^ 2`, at `x = (1, 0)` with
`d = (-1, 0)` and `dDot = 0`, every punctured interval `(0, α₀)` contains a step violating
`SatisfiesArcWolfe f x d dDot σ₁ σ₂ α`. -/
theorem erratum_lemma_arcWolfe_fixed_sigma_fin2 :
    (let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ -z 0
     let x : EuclideanSpace ℝ (Fin 2) := 0
     let d : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
     let dDot : EuclideanSpace ℝ (Fin 2) := 0
     ContDiff ℝ ⊤ f ∧ IsDescentDirection f x d ∧
       ∀ σ₁ σ₂ : ℝ, 0 < σ₁ → σ₁ < σ₂ → σ₂ < 1 →
         ∀ α > 0, ¬ SatisfiesArcWolfe f x d dDot σ₁ σ₂ α) ∧
    (let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2
     let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
     let d : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 0]
     let dDot : EuclideanSpace ℝ (Fin 2) := 0
     ContDiff ℝ ⊤ f ∧ BddBelow (Set.range f) ∧
       (∀ z : EuclideanSpace ℝ (Fin 2), ∀ v : Fin 2 → ℝ,
         (1 / 2 : ℝ) * (v ⬝ᵥ v) ≤ v ⬝ᵥ (Optimization.hessianMatrix f z *ᵥ v) ∧
           v ⬝ᵥ (Optimization.hessianMatrix f z *ᵥ v) ≤ 2 * (v ⬝ᵥ v)) ∧
       IsDescentDirection f x d ∧
       ∀ σ₁ σ₂ : ℝ, 0 < σ₁ → σ₁ < σ₂ → σ₂ < 1 →
         ∀ α₀ > 0, ∃ α ∈ Set.Ioo 0 α₀, ¬ SatisfiesArcWolfe f x d dDot σ₁ σ₂ α) := by
  refine ⟨?_, ?_⟩
  · intro f x d dDot
    have hinner : ∀ z : R2, ⟪∇ f z, d⟫_ℝ = -1 := fun z ↦ by
      have hfd : fderiv ℝ f z = -proj2 0 := ((proj2 0).hasFDerivAt (x := z)).neg.fderiv
      have hg : ∇ f z = WithLp.toLp 2 ![-1, 0] := by
        ext j; rw [grad_apply_eq_fderiv_single z j, hfd]; fin_cases j <;> simp
      rw [inner_eq_dotProduct2, hg]; norm_num [d, dotProduct, Fin.sum_univ_two]
    refine ⟨(proj2 0).contDiff.neg, by rw [isDescentDirection_iff, hinner x]; norm_num,
      fun σ₁ σ₂ _ _ hσ₂ α _ hw ↦ ?_⟩
    have hcurv := ((satisfiesArcWolfe_iff f x d dDot σ₁ σ₂ α).mp hw).2.2
    rw [hinner x, real_inner_comm (∇ f (arcStep x d dDot α)) d, hinner _] at hcurv; linarith
  · intro f x d dDot
    have hdesc : IsDescentDirection f x d := by
      rw [isDescentDirection_iff, grad_half_norm_sq, inner_eq_dotProduct2]
      norm_num [x, d, dotProduct, Fin.sum_univ_two]
    refine ⟨contDiff_half_norm_sq, bddBelow_half_norm_sq, fun z v ↦ ?_, hdesc,
      fun σ₁ σ₂ _ _ hσ₂ α₀ hα₀ ↦ not_forall_Ioo_satisfiesArcWolfe
        ((contDiff_half_norm_sq.of_le le_top).contDiffAt) σ₁ hσ₂ hdesc hα₀⟩
    rw [hessianMatrix_half_norm_sq z, Matrix.one_mulVec]
    have hnn : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i)
    exact ⟨by linarith, by linarith⟩

section NocedalCounterexample

private noncomputable def nocedalDelta (n : ℕ) : ℝ := 1 / (2 * Real.sqrt ((n : ℝ) + 3))
private lemma nocedalDelta_pos (n : ℕ) : 0 < nocedalDelta n := by dsimp [nocedalDelta]; positivity
private lemma nocedalDelta_one : nocedalDelta 1 = 1 / 4 := by
  dsimp [nocedalDelta]; norm_num [sqrt_four]

private lemma nocedalDelta_le_quarter {m : ℕ} (hm : 1 ≤ m) : nocedalDelta m ≤ 1 / 4 := by
  dsimp only [nocedalDelta]; have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
  have hsqrt : (2 : ℝ) ≤ Real.sqrt ((m : ℝ) + 3) :=
    sqrt_four ▸ Real.sqrt_le_sqrt (by linarith)
  exact one_div_le_one_div_of_le (by norm_num) (by linarith)

private lemma nocedalDelta_sq_mul (n : ℕ) : (nocedalDelta n) ^ 2 * ((n : ℝ) + 3) = 1 / 4 := by
  dsimp only [nocedalDelta]
  have hne : Real.sqrt ((n : ℝ) + 3) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp [hne]; rw [Real.sq_sqrt (by positivity)]; ring

private lemma nocedalDelta_mul_ge {m : ℕ} (hm : 1 ≤ m) :
    Real.sqrt (m : ℝ) / 4 ≤ (m : ℝ) * nocedalDelta m := by
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
  have h1 : (1 / 16 : ℝ) ≤ (nocedalDelta m) ^ 2 * (m : ℝ) := by
    have hle := mul_le_mul_of_nonneg_left (show (m : ℝ) + 3 ≤ 4 * (m : ℝ) by linarith)
      (sq_nonneg (nocedalDelta m))
    linarith [nocedalDelta_sq_mul m]
  have h2 : (m : ℝ) / 16 ≤ ((m : ℝ) * nocedalDelta m) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg m)
    linarith [show (nocedalDelta m) ^ 2 * (m : ℝ) * (m : ℝ) = ((m : ℝ) * nocedalDelta m) ^ 2 by
      ring]
  have hmsq : (Real.sqrt (m : ℝ) / 4) ^ 2 = (m : ℝ) / 16 := by
    rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg m)]; ring
  nlinarith [Real.sqrt_nonneg (m : ℝ), mul_nonneg (Nat.cast_nonneg m) (nocedalDelta_pos m).le]

private noncomputable def nocedalR : ℕ → ℝ
  | 0 => 3 / 2
  | n + 1 => nocedalR n * (1 - nocedalDelta (n + 1)) / (1 + nocedalDelta (n + 1))

private lemma nocedalR_pos : ∀ n : ℕ, 0 < nocedalR n
  | 0 => by norm_num [nocedalR]
  | n + 1 => div_pos (mul_pos (nocedalR_pos n)
      (by linarith [nocedalDelta_le_quarter (Nat.succ_le_succ (Nat.zero_le n))]))
      (by linarith [nocedalDelta_pos (n + 1)])

private noncomputable def nocedalX : ℕ → R2
  | 0 => WithLp.toLp 2 ![2, 2]
  | 1 => WithLp.toLp 2 ![3 / 2, 3 / 2]
  | k + 2 =>
    if k % 2 = 0 then nocedalR (k / 2) • WithLp.toLp 2 ![1 - nocedalDelta (k / 2 + 1), 1]
    else nocedalR (k / 2 + 1) • WithLp.toLp 2 ![1 + nocedalDelta (k / 2 + 1), 1]

private noncomputable def nocedalGamma (k : ℕ) : ℝ := if k = 0 then 1 else 1 / 2

private noncomputable def nocedalEinv : ℕ → Matrix (Fin 2) (Fin 2) ℝ
  | 0 | 1 => 1
  | k + 2 =>
    let m : ℝ := ((k / 2 + 1 : ℕ) : ℝ)
    if k % 2 = 0 then Matrix.of ![![2 * m, -(2 * m - 1)], ![-(2 * m - 1), 2 * m - 1]]
    else Matrix.of ![![2 * m, -(2 * m)], ![-(2 * m), 2 * m + 1]]

private noncomputable def nocedalD (k : ℕ) : R2 :=
  WithLp.toLp 2 (-(nocedalEinv k *ᵥ (∇ (crossQuad 2) (nocedalX k)).ofLp))

private noncomputable def nocedalAlpha (k : ℕ) : ℝ :=
  if k = 0 then Real.arcsin (1 / 12)
  else min (Real.pi / 2) ((crossQuad 2 (nocedalX k) - crossQuad 2 (nocedalX (k + 1))) /
    (-⟪∇ (crossQuad 2) (nocedalX k), nocedalD k⟫_ℝ))

private noncomputable def nocedalDDot (k : ℕ) : R2 :=
  if k = 0 then 0
  else (1 / (1 - Real.cos (nocedalAlpha k))) •
    (Real.sin (nocedalAlpha k) • nocedalD k - (nocedalX (k + 1) - nocedalX k))

private lemma nocedalX_even_succ (n : ℕ) :
    nocedalX (2 * (n + 1)) = nocedalR n • WithLp.toLp 2 ![1 - nocedalDelta (n + 1), 1] := by
  change nocedalX (2 * n + 2) = _
  simp only [nocedalX, show (2 * n) % 2 = 0 by omega, ↓reduceIte, show (2 * n) / 2 = n by omega]

private lemma nocedalX_odd_succ (n : ℕ) :
    nocedalX (2 * (n + 1) + 1) =
      nocedalR (n + 1) • WithLp.toLp 2 ![1 + nocedalDelta (n + 1), 1] := by
  change nocedalX ((2 * n + 1) + 2) = _
  simp only [nocedalX, show ¬ ((2 * n + 1) % 2 = 0) by omega, ↓reduceIte,
    show (2 * n + 1) / 2 = n by omega]

private lemma nocedalEinv_even_succ (n : ℕ) :
    nocedalEinv (2 * (n + 1)) =
      Matrix.of ![![2 * ((n + 1 : ℕ) : ℝ), -(2 * ((n + 1 : ℕ) : ℝ) - 1)],
                  ![-(2 * ((n + 1 : ℕ) : ℝ) - 1), 2 * ((n + 1 : ℕ) : ℝ) - 1]] := by
  change nocedalEinv (2 * n + 2) = _
  simp only [nocedalEinv, show (2 * n) % 2 = 0 by omega, ↓reduceIte, show (2 * n) / 2 = n by omega]

private lemma nocedalEinv_odd_succ (n : ℕ) :
    nocedalEinv (2 * (n + 1) + 1) =
      Matrix.of ![![2 * ((n + 1 : ℕ) : ℝ), -(2 * ((n + 1 : ℕ) : ℝ))],
                  ![-(2 * ((n + 1 : ℕ) : ℝ)), 2 * ((n + 1 : ℕ) : ℝ) + 1]] := by
  change nocedalEinv ((2 * n + 1) + 2) = _
  simp only [nocedalEinv, show ¬ ((2 * n + 1) % 2 = 0) by omega, ↓reduceIte,
    show (2 * n + 1) / 2 = n by omega]

private def NocedalStepOK (k : ℕ) : Prop :=
  let s := (nocedalX (k + 1) - nocedalX k).ofLp
  let y := (∇ (crossQuad 2) (nocedalX (k + 1)) - ∇ (crossQuad 2) (nocedalX k)).ofLp
  ∇ (crossQuad 2) (nocedalX k) ≠ 0 ∧
    nocedalX (k + 1) = arcStep (nocedalX k) (nocedalD k) (nocedalDDot k) (nocedalAlpha k) ∧
    SatisfiesArcWolfe (crossQuad 2) (nocedalX k) (nocedalD k) (nocedalDDot k)
      (1 / 100) (99 / 100) (nocedalAlpha k) ∧
    InGammaRange (1 / 2) (5 / 2) s y (nocedalGamma k) ∧
    ¬ SatisfiesSecantBounds (1 / 2) (5 / 2) s y ∧
    nocedalEinv (k + 1) =
      Optimization.bfgsInvUpdate (nocedalEinv k) s (secantVecZ (nocedalGamma k) s y)

private lemma nocedal_secant_scaled {s₀ y₀ : Fin 2 → ℝ}
    (h0 : (s₀ = ![1, 0] ∧ y₀ = ![1, 2]) ∨ (s₀ = ![0, 1] ∧ y₀ = ![2, 1])) {c : ℝ} (hc : 0 < c) :
    ¬ SatisfiesSecantBounds (1 / 2) (5 / 2) ((-c) • s₀) ((-c) • y₀) ∧
      InGammaRange (1 / 2) (5 / 2) ((-c) • s₀) ((-c) • y₀) (1 / 2) ∧
      secantVecZ (1 / 2) ((-c) • s₀) ((-c) • y₀) = (-c) • ![1, 1] := by
  have ⟨hss, hys, hyy, hnum, hden, hz0⟩ : s₀ ⬝ᵥ s₀ = 1 ∧ y₀ ⬝ᵥ s₀ = 1 ∧ y₀ ⬝ᵥ y₀ = 5 ∧
      (s₀ - y₀) ⬝ᵥ ((5 / 2 : ℝ) • s₀ - (2 : ℕ) • y₀) = 8 ∧ (s₀ - y₀) ⬝ᵥ (s₀ - y₀) = 4 ∧
      secantVecZ (1 / 2) s₀ y₀ = ![1, 1] := by
    rcases h0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      refine ⟨?_, ?_, ?_, ?_, ?_, by ext i; fin_cases i <;> norm_num [secantVecZ_apply]⟩ <;>
      norm_num [dotProduct, Fin.sum_univ_two]
  set s := (-c) • s₀; set y := (-c) • y₀
  have hss_c : s ⬝ᵥ s = c ^ 2 := by
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, hss]; ring
  have hys_c : y ⬝ᵥ s = c ^ 2 := by
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, hys]; ring
  have hyy_c : y ⬝ᵥ y = 5 * c ^ 2 := by
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, hyy]; ring
  have hden_c : (s - y) ⬝ᵥ (s - y) = 4 * c ^ 2 := by
    rw [← smul_sub (-c) s₀ y₀, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, hden]
    ring
  have hne : s ≠ y := fun heq ↦ by
    rw [heq, sub_self, zero_dotProduct] at hden_c; nlinarith [sq_pos_of_pos hc]
  have hnum_c : (s - y) ⬝ᵥ ((5 / 2 : ℝ) • s - (2 : ℕ) • y) = 8 * c ^ 2 := by
    have hsub2 : (5 / 2 : ℝ) • s - (2 : ℕ) • y = (-c) • ((5 / 2 : ℝ) • s₀ - (2 : ℕ) • y₀) := by
      ext i; simp [s, y]; ring
    rw [← smul_sub (-c) s₀ y₀, hsub2, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      hnum]; ring
  have hdisc_c : gammaQuadDiscStable (5 / 2) s y = 24 * c ^ 4 := by
    have hs_sub : s ⬝ᵥ (s - y) = 0 := by
      rw [dotProduct_sub, hss_c, dotProduct_comm s y, hys_c]; ring
    rw [gammaQuadDiscStable_def, hs_sub, hss_c, hyy_c, hys_c]; ring
  have hroot : gammaQuadRootMinus (5 / 2) s y ≤ 1 / 2 := by
    rw [gammaQuadRootMinus_of_ne hne, hnum_c, hden_c, hdisc_c]
    have hsqrt : 4 * c ^ 2 ≤ Real.sqrt (24 * c ^ 4) :=
      (Real.sqrt_sq (by positivity : 0 ≤ 4 * c ^ 2)).symm ▸
        Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (c ^ 2)])
    rw [div_le_iff₀ (by positivity : 0 < 2 * (4 * c ^ 2))]; linarith
  exact ⟨by
      rw [satisfiesSecantBounds_iff, hys_c, hyy_c]
      intro h; nlinarith [sq_pos_of_pos hc, h.2],
    (inGammaRange_iff _ _ _ _ _).mpr ⟨fun hlt ↦ by linarith [hss_c, hys_c],
      fun _ ↦ ⟨max_le (by norm_num) hroot, by norm_num⟩⟩,
    by rw [← hz0]; ext i; simp [secantVecZ_apply, s, y]; ring⟩

private lemma nocedal_mk_step {k : ℕ} {s₀ y₀ : Fin 2 → ℝ} {c : ℝ}
    (hk : k ≠ 0) (hc : 0 < c)
    (h0 : (s₀ = ![1, 0] ∧ y₀ = ![1, 2]) ∨ (s₀ = ![0, 1] ∧ y₀ = ![2, 1]))
    (hg_ne : ∇ (crossQuad 2) (nocedalX k) ≠ 0)
    (hf_dec : crossQuad 2 (nocedalX (k + 1)) < crossQuad 2 (nocedalX k))
    (hd_neg : ⟪∇ (crossQuad 2) (nocedalX k), nocedalD k⟫_ℝ < 0)
    (hcurv : (1 / 100 : ℝ) * (-⟪∇ (crossQuad 2) (nocedalX k), nocedalD k⟫_ℝ) ≤
      (nocedalD k).ofLp ⬝ᵥ
        (∇ (crossQuad 2) (nocedalX (k + 1)) - ∇ (crossQuad 2) (nocedalX k)).ofLp)
    (hs : (nocedalX (k + 1) - nocedalX k).ofLp = (-c) • s₀)
    (hy : (∇ (crossQuad 2) (nocedalX (k + 1)) - ∇ (crossQuad 2) (nocedalX k)).ofLp = (-c) • y₀)
    (hE : nocedalEinv (k + 1) = Optimization.bfgsInvUpdate (nocedalEinv k) s₀ ![1, 1]) :
    NocedalStepOK k := by
  have hsec := nocedal_secant_scaled h0 hc
  have hα_eq : nocedalAlpha k = min (Real.pi / 2)
      ((crossQuad 2 (nocedalX k) - crossQuad 2 (nocedalX (k + 1))) /
        (-⟪∇ (crossQuad 2) (nocedalX k), nocedalD k⟫_ℝ)) := by simp [nocedalAlpha, hk]
  have hdDot_eq : nocedalDDot k = (1 / (1 - Real.cos (nocedalAlpha k))) •
      (Real.sin (nocedalAlpha k) • nocedalD k - (nocedalX (k + 1) - nocedalX k)) := by
    simp [nocedalDDot, hk]
  have hγ_eq : nocedalGamma k = 1 / 2 := by simp [nocedalGamma, hk]
  have hden_pos : 0 < -⟪∇ (crossQuad 2) (nocedalX k), nocedalD k⟫_ℝ := neg_pos.mpr hd_neg
  have hα_pos : 0 < nocedalAlpha k := by
    rw [hα_eq]; exact lt_min (div_pos Real.pi_pos two_pos) (div_pos (sub_pos.mpr hf_dec) hden_pos)
  have hα_pi2 : nocedalAlpha k ≤ Real.pi / 2 := by rw [hα_eq]; exact min_le_left _ _
  have hα_q : nocedalAlpha k ≤ (crossQuad 2 (nocedalX k) - crossQuad 2 (nocedalX (k + 1))) /
      (-⟪∇ (crossQuad 2) (nocedalX k), nocedalD k⟫_ℝ) := by rw [hα_eq]; exact min_le_right _ _
  have hsin_pos : 0 < Real.sin (nocedalAlpha k) :=
    Real.sin_pos_of_pos_of_lt_pi hα_pos (hα_pi2.trans_lt (half_lt_self Real.pi_pos))
  have h1cos_ne : 1 - Real.cos (nocedalAlpha k) ≠ 0 := by
    linarith [half_sin_sq_le_one_sub_cos (nocedalAlpha k),
      show 0 < (1 / 2 : ℝ) * (Real.sin (nocedalAlpha k)) ^ 2 by positivity]
  have hstep : nocedalX (k + 1) =
      arcStep (nocedalX k) (nocedalD k) (nocedalDDot k) (nocedalAlpha k) := by
    rw [arcStep_def, hdDot_eq, smul_smul, mul_one_div_cancel h1cos_ne, one_smul]; abel
  have hw : SatisfiesArcWolfe (crossQuad 2) (nocedalX k) (nocedalD k) (nocedalDDot k)
      (1 / 100) (99 / 100) (nocedalAlpha k) := by
    rw [satisfiesArcWolfe_iff, ← hstep]; refine ⟨hα_pos, ?_, ?_⟩
    · nlinarith [(le_div_iff₀ hden_pos).mp hα_q, hα_pos, hden_pos]
    · have hid : ⟪nocedalD k, ∇ (crossQuad 2) (nocedalX (k + 1))⟫_ℝ =
          ⟪∇ (crossQuad 2) (nocedalX k), nocedalD k⟫_ℝ +
            (nocedalD k).ofLp ⬝ᵥ
              (∇ (crossQuad 2) (nocedalX (k + 1)) - ∇ (crossQuad 2) (nocedalX k)).ofLp := by
        rw [real_inner_comm, inner_eq_dotProduct2, inner_eq_dotProduct2]
        change (∇ (crossQuad 2) (nocedalX (k + 1))).ofLp ⬝ᵥ (nocedalD k).ofLp =
          (∇ (crossQuad 2) (nocedalX k)).ofLp ⬝ᵥ (nocedalD k).ofLp +
            (nocedalD k).ofLp ⬝ᵥ ((∇ (crossQuad 2) (nocedalX (k + 1))).ofLp -
              (∇ (crossQuad 2) (nocedalX k)).ofLp)
        simp [dotProduct, Fin.sum_univ_two]; ring
      rw [hid]; linarith
  refine ⟨hg_ne, hstep, hw, ?_, hs ▸ hy ▸ hsec.1, ?_⟩
  · dsimp only; rw [hs, hy, hγ_eq]; exact hsec.2.1
  · dsimp only
    rw [hs, hy, hγ_eq, hsec.2.2, bfgsInvUpdate_smul _ _ _ (neg_ne_zero.mpr hc.ne'), hE]

private lemma cosSearchAngle_le_16_div_sqrt {x d : R2} {r : ℝ} {m : ℕ}
    (hr : 0 < r) (hm : 1 ≤ m) (hgd_pos : 0 < -⟪∇ (crossQuad 2) x, d⟫_ℝ)
    (hgd_le : -⟪∇ (crossQuad 2) x, d⟫_ℝ ≤ 16 * r ^ 2)
    (hg : 2 * r ≤ ‖∇ (crossQuad 2) x‖) (hd : (r * Real.sqrt (m : ℝ)) / 2 ≤ ‖d‖) :
    0 ≤ cosSearchAngle (crossQuad 2) x d ∧
      cosSearchAngle (crossQuad 2) x d ≤ 16 / Real.sqrt (m : ℝ) := by
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
  have hsm : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr (by linarith)
  have hden : r ^ 2 * Real.sqrt (m : ℝ) ≤ ‖∇ (crossQuad 2) x‖ * ‖d‖ := by
    linarith [mul_le_mul hg hd (by positivity) (norm_nonneg (∇ (crossQuad 2) x))]
  rw [cosSearchAngle_def]; refine ⟨div_nonneg hgd_pos.le (by positivity), ?_⟩
  rw [div_le_div_iff₀ ((mul_pos (sq_pos_of_pos hr) hsm).trans_le hden) hsm]
  linarith [mul_le_mul_of_nonneg_right hgd_le hsm.le]

private lemma nocedal_even_step (n : ℕ) :
    let m := n + 1
    NocedalStepOK (2 * m) ∧
      0 ≤ cosSearchAngle (crossQuad 2) (nocedalX (2 * m)) (nocedalD (2 * m)) ∧
      cosSearchAngle (crossQuad 2) (nocedalX (2 * m)) (nocedalD (2 * m)) ≤
        16 / Real.sqrt (m : ℝ) := by
  intro m; set r := nocedalR n; set a := nocedalDelta m
  have hm : 1 ≤ m := Nat.succ_le_succ (Nat.zero_le n)
  have hr : 0 < r := nocedalR_pos n; have ha_pos : 0 < a := nocedalDelta_pos m
  have ha_q : a ≤ 1 / 4 := nocedalDelta_le_quarter hm
  have ha_sq : a ^ 2 * ((m : ℝ) + 3) = 1 / 4 := nocedalDelta_sq_mul m
  have hden : 1 + a ≠ 0 := by linarith
  have heven : nocedalX (2 * m) = r • WithLp.toLp 2 ![1 - a, 1] := nocedalX_even_succ n
  have hodd : nocedalX (2 * m + 1) =
      (r * (1 - a) / (1 + a)) • WithLp.toLp 2 ![1 + a, 1] := nocedalX_odd_succ n
  have hdec : crossQuad 2 (nocedalX (2 * m + 1)) < crossQuad 2 (nocedalX (2 * m)) := by
    rw [heven, hodd]; set u := r * (1 - a); set v := r * (1 - a) / (1 + a)
    have hu : 0 < u := mul_pos hr (by linarith); have hv : 0 < v := div_pos hu (by linarith)
    have hvr : v < r := by dsimp only [v]; rw [div_lt_iff₀ (by linarith)]; nlinarith
    have huv : v * (1 + a) = u := div_mul_cancel₀ _ hden
    have hexp2 : crossQuad 2 (v • WithLp.toLp 2 ![1 + a, 1]) =
        (1 / 2 : ℝ) * u ^ 2 + 2 * u * v + (1 / 2 : ℝ) * v ^ 2 := by
      simp only [crossQuad, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one, mul_one, huv]
    rw [show crossQuad 2 (r • WithLp.toLp 2 ![1 - a, 1]) =
      (1 / 2 : ℝ) * u ^ 2 + 2 * u * r + (1 / 2 : ℝ) * r ^ 2 by simp [crossQuad, u], hexp2]
    nlinarith
  have hg : ∇ (crossQuad 2) (nocedalX (2 * m)) =
      WithLp.toLp 2 ![r * (3 - a), r * (3 - 2 * a)] := by
    rw [grad_crossQuad, heven]; ext i; fin_cases i <;> simp <;> ring
  have hd : nocedalD (2 * m) =
      WithLp.toLp 2 ![-r * (2 * (m : ℝ) * a + 3 - 2 * a), r * (2 * (m : ℝ) - 1) * a] := by
    dsimp only [nocedalD]; rw [nocedalEinv_even_succ n, hg]
    ext i; fin_cases i <;>
      simp only [Nat.cast_add, Nat.cast_one, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Pi.neg_apply, neg_sub] <;>
      dsimp only [m] <;> push_cast <;> ring
  have hgd : -⟪∇ (crossQuad 2) (nocedalX (2 * m)), nocedalD (2 * m)⟫_ℝ =
      r ^ 2 * (19 / 2 - 6 * a - 6 * a ^ 2) := by
    rw [inner_eq_dotProduct2, hg, hd]
    simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination 2 * r ^ 2 * ha_sq
  have hgd_pos : 0 < -⟪∇ (crossQuad 2) (nocedalX (2 * m)), nocedalD (2 * m)⟫_ℝ :=
    hgd ▸ mul_pos (sq_pos_of_pos hr) (by nlinarith)
  have hgd_le : -⟪∇ (crossQuad 2) (nocedalX (2 * m)), nocedalD (2 * m)⟫_ℝ ≤ 16 * r ^ 2 := by
    rw [hgd]; nlinarith [sq_nonneg r, sq_nonneg a]
  have hdy : (nocedalD (2 * m)).ofLp ⬝ᵥ
      (∇ (crossQuad 2) (nocedalX (2 * m + 1)) - ∇ (crossQuad 2) (nocedalX (2 * m))).ofLp =
      (r ^ 2 * (1 + 12 * a - 18 * a ^ 2)) / (1 + a) := by
    rw [grad_sub_ofLp, hodd, heven, hd]
    simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      PiLp.smul_apply, smul_eq_mul]
    field_simp [hden]; linear_combination 4 * ha_sq
  have hcurv : (1 / 100 : ℝ) * (-⟪∇ (crossQuad 2) (nocedalX (2 * m)), nocedalD (2 * m)⟫_ℝ) ≤
      (nocedalD (2 * m)).ofLp ⬝ᵥ
        (∇ (crossQuad 2) (nocedalX (2 * m + 1)) - ∇ (crossQuad 2) (nocedalX (2 * m))).ofLp := by
    rw [hdy]
    have hdy_ge : (4 / 5 : ℝ) * r ^ 2 ≤ (r ^ 2 * (1 + 12 * a - 18 * a ^ 2)) / (1 + a) := by
      rw [le_div_iff₀ (by linarith : 0 < 1 + a)]
      linarith [mul_le_mul_of_nonneg_left
        (show (4 / 5 : ℝ) * (1 + a) ≤ 1 + 12 * a - 18 * a ^ 2 by nlinarith) (sq_nonneg r)]
    linarith
  set c := r * (2 * a / (1 + a))
  have hc : 0 < c := mul_pos hr (div_pos (by linarith) (by linarith))
  have hrel : nocedalR (n + 1) * (1 + a) = r * (1 - a) := div_mul_cancel₀ _ hden
  have hcrel : c * (1 + a) = 2 * r * a := by
    dsimp only [c]; rw [mul_assoc, div_mul_cancel₀ _ hden]; ring
  have hs_eq : (nocedalX (2 * m + 1) - nocedalX (2 * m)).ofLp = (-c) • ![0, 1] := by
    rw [nocedalX_odd_succ n, nocedalX_even_succ n]
    refine funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
    · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Pi.smul_apply,
        Matrix.cons_val_zero, mul_zero]
      apply mul_right_cancel₀ hden; linear_combination (1 + a) * hrel
    · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Pi.smul_apply,
        Matrix.cons_val_one, Matrix.cons_val_zero, mul_one]
      apply mul_right_cancel₀ hden; linear_combination hrel + hcrel
  have hy_eq : (∇ (crossQuad 2) (nocedalX (2 * m + 1)) -
      ∇ (crossQuad 2) (nocedalX (2 * m))).ofLp = (-c) • ![2, 1] := by
    rw [grad_sub_ofLp, nocedalX_odd_succ n, nocedalX_even_succ n]
    refine funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
    · simp only [PiLp.smul_apply, smul_eq_mul, Pi.smul_apply,
        Matrix.cons_val_one, Matrix.cons_val_zero, mul_one]
      apply mul_right_cancel₀ hden; linear_combination (3 + a) * hrel + 2 * hcrel
    · simp only [PiLp.smul_apply, smul_eq_mul, Pi.smul_apply,
        Matrix.cons_val_one, Matrix.cons_val_zero, mul_one]
      apply mul_right_cancel₀ hden; linear_combination (3 + 2 * a) * hrel + hcrel
  have hE : nocedalEinv (2 * m + 1) =
      Optimization.bfgsInvUpdate (nocedalEinv (2 * m)) ![0, 1] ![1, 1] := by
    rw [nocedalEinv_odd_succ n, nocedalEinv_even_succ n]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [Optimization.bfgsInvUpdate_apply, Matrix.mulVec, Matrix.vecMul, dotProduct,
        Fin.sum_univ_two]
  have hnorm_g : 2 * r ≤ ‖∇ (crossQuad 2) (nocedalX (2 * m))‖ := le_norm_of_sq_le <| by
    rw [hg]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [sq_pos_of_pos hr, sq_nonneg (r * (3 - 2 * a))]
  have hnorm_d : (r * Real.sqrt (m : ℝ)) / 2 ≤ ‖nocedalD (2 * m)‖ := le_norm_of_sq_le <| by
    rw [hd]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have hd0 : (r * Real.sqrt (m : ℝ)) / 2 ≤ r * (2 * (m : ℝ) * a + 3 - 2 * a) := by
      nlinarith [nocedalDelta_mul_ge hm]
    nlinarith [(by positivity : 0 ≤ (r * Real.sqrt (m : ℝ)) / 2),
      sq_nonneg (r * (2 * (m : ℝ) - 1) * a)]
  exact ⟨nocedal_mk_step (by omega) hc (Or.inr ⟨rfl, rfl⟩)
      (ne_zero_of_coord0 (by rw [hg]; simp only [Matrix.cons_val_zero]; nlinarith))
      hdec (by linarith) hcurv hs_eq hy_eq hE,
    cosSearchAngle_le_16_div_sqrt hr hm hgd_pos hgd_le hnorm_g hnorm_d⟩

private lemma nocedal_odd_step (n : ℕ) :
    let m := n + 1
    NocedalStepOK (2 * m + 1) ∧
      0 ≤ cosSearchAngle (crossQuad 2) (nocedalX (2 * m + 1)) (nocedalD (2 * m + 1)) ∧
      cosSearchAngle (crossQuad 2) (nocedalX (2 * m + 1)) (nocedalD (2 * m + 1)) ≤
        16 / Real.sqrt (m : ℝ) := by
  intro m; set r' := nocedalR m; set b := nocedalDelta m; set c' := nocedalDelta (m + 1)
  have hm : 1 ≤ m := Nat.succ_le_succ (Nat.zero_le n); have hr' : 0 < r' := nocedalR_pos m
  have hb_pos : 0 < b := nocedalDelta_pos m; have hb_q : b ≤ 1 / 4 := nocedalDelta_le_quarter hm
  have hc_pos : 0 < c' := nocedalDelta_pos (m + 1)
  have hc_q : c' ≤ 1 / 4 := nocedalDelta_le_quarter (by omega)
  have hb_sq : b ^ 2 * ((m : ℝ) + 3) = 1 / 4 := nocedalDelta_sq_mul m
  have hodd : nocedalX (2 * m + 1) = r' • WithLp.toLp 2 ![1 + b, 1] := nocedalX_odd_succ n
  have h2m2 : nocedalX (2 * m + 2) = r' • WithLp.toLp 2 ![1 - c', 1] := nocedalX_even_succ m
  have hdec : crossQuad 2 (nocedalX (2 * m + 2)) < crossQuad 2 (nocedalX (2 * m + 1)) := by
    rw [hodd, h2m2]; set u₁ := r' * (1 + b); set u₂ := r' * (1 - c')
    have hu₂ : 0 < u₂ := mul_pos hr' (by linarith)
    have hu_lt : u₂ < u₁ := by dsimp only [u₁, u₂]; nlinarith
    rw [show crossQuad 2 (r' • WithLp.toLp 2 ![1 + b, 1]) =
        (1 / 2 : ℝ) * u₁ ^ 2 + 2 * u₁ * r' + (1 / 2 : ℝ) * r' ^ 2 by simp [crossQuad, u₁],
      show crossQuad 2 (r' • WithLp.toLp 2 ![1 - c', 1]) =
        (1 / 2 : ℝ) * u₂ ^ 2 + 2 * u₂ * r' + (1 / 2 : ℝ) * r' ^ 2 by simp [crossQuad, u₂]]
    nlinarith
  have hg : ∇ (crossQuad 2) (nocedalX (2 * m + 1)) =
      WithLp.toLp 2 ![r' * (3 + b), r' * (3 + 2 * b)] := by
    rw [grad_crossQuad, hodd]; ext i; fin_cases i <;> simp <;> ring
  have hd : nocedalD (2 * m + 1) =
      WithLp.toLp 2 ![r' * (2 * (m : ℝ) * b), -r' * (2 * (m : ℝ) * b + 3 + 2 * b)] := by
    dsimp only [nocedalD]; rw [nocedalEinv_odd_succ n, hg]
    ext i; fin_cases i <;>
      simp only [Nat.cast_add, Nat.cast_one, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Pi.neg_apply, neg_mul] <;>
      dsimp only [m] <;> push_cast <;> ring
  have hgd : -⟪∇ (crossQuad 2) (nocedalX (2 * m + 1)), nocedalD (2 * m + 1)⟫_ℝ =
      r' ^ 2 * (19 / 2 + 12 * b - 2 * b ^ 2) := by
    rw [inner_eq_dotProduct2, hg, hd]
    simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination 2 * r' ^ 2 * hb_sq
  have hgd_pos : 0 < -⟪∇ (crossQuad 2) (nocedalX (2 * m + 1)), nocedalD (2 * m + 1)⟫_ℝ :=
    hgd ▸ mul_pos (sq_pos_of_pos hr') (by nlinarith)
  have hgd_le : -⟪∇ (crossQuad 2) (nocedalX (2 * m + 1)), nocedalD (2 * m + 1)⟫_ℝ ≤
      16 * r' ^ 2 := by rw [hgd]; nlinarith [sq_nonneg r', sq_nonneg b]
  have hdy : (nocedalD (2 * m + 1)).ofLp ⬝ᵥ
      (∇ (crossQuad 2) (nocedalX (2 * m + 2)) - ∇ (crossQuad 2) (nocedalX (2 * m + 1))).ofLp =
      r' ^ 2 * (b + c') * (2 * (m : ℝ) * b + 6 + 4 * b) := by
    rw [grad_sub_ofLp, h2m2, hodd, hd]
    simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      PiLp.smul_apply, smul_eq_mul]; ring
  have hcurv :
      (1 / 100 : ℝ) * (-⟪∇ (crossQuad 2) (nocedalX (2 * m + 1)), nocedalD (2 * m + 1)⟫_ℝ) ≤
        (nocedalD (2 * m + 1)).ofLp ⬝ᵥ
          (∇ (crossQuad 2) (nocedalX (2 * m + 2)) -
            ∇ (crossQuad 2) (nocedalX (2 * m + 1))).ofLp := by
    rw [hdy]
    have hfac := mul_le_mul_of_nonneg_right (show b ≤ b + c' by linarith)
      (by positivity : 0 ≤ 2 * (m : ℝ) * b + 6 + 4 * b)
    have hb_half : 1 / 2 ≤ b * (2 * (m : ℝ) * b + 6 + 4 * b) := by
      rw [show b * (2 * (m : ℝ) * b + 6 + 4 * b) = 1 / 2 + 6 * b - 2 * b ^ 2 by
        linear_combination 2 * hb_sq]; nlinarith
    nlinarith [sq_pos_of_pos hr']
  set c := r' * (b + c'); have hc : 0 < c := mul_pos hr' (by linarith)
  have hs_eq : (nocedalX (2 * m + 2) - nocedalX (2 * m + 1)).ofLp = (-c) • ![1, 0] := by
    rw [h2m2, hodd]; ext i; fin_cases i <;> simp [c, r', b, c']; ring
  have hy_eq : (∇ (crossQuad 2) (nocedalX (2 * m + 2)) -
      ∇ (crossQuad 2) (nocedalX (2 * m + 1))).ofLp = (-c) • ![1, 2] := by
    rw [grad_sub_ofLp, h2m2, hodd]; ext i; fin_cases i <;> simp [c, r', b, c'] <;> ring
  have hE : nocedalEinv (2 * m + 2) =
      Optimization.bfgsInvUpdate (nocedalEinv (2 * m + 1)) ![1, 0] ![1, 1] := by
    rw [show 2 * m + 2 = 2 * (m + 1) from rfl, nocedalEinv_even_succ m, nocedalEinv_odd_succ n,
      show ((m + 1 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) + 1 by push_cast [m]; ring]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Optimization.bfgsInvUpdate_apply, Matrix.mulVec, Matrix.vecMul, dotProduct,
        Fin.sum_univ_two] <;> ring
  have hnorm_g : 2 * r' ≤ ‖∇ (crossQuad 2) (nocedalX (2 * m + 1))‖ := le_norm_of_sq_le <| by
    rw [hg]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [sq_pos_of_pos hr', sq_nonneg (r' * (3 + 2 * b)), sq_nonneg (r' * b)]
  have hnorm_d : (r' * Real.sqrt (m : ℝ)) / 2 ≤ ‖nocedalD (2 * m + 1)‖ := le_norm_of_sq_le <| by
    rw [hd]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have hd0 : (r' * Real.sqrt (m : ℝ)) / 2 ≤ r' * (2 * (m : ℝ) * b) := by
      nlinarith [nocedalDelta_mul_ge hm]
    nlinarith [(by positivity : 0 ≤ (r' * Real.sqrt (m : ℝ)) / 2),
      sq_nonneg (-r' * (2 * (m : ℝ) * b + 3 + 2 * b))]
  exact ⟨nocedal_mk_step (by omega) hc (Or.inl ⟨rfl, rfl⟩)
      (ne_zero_of_coord0 (by rw [hg]; simp only [Matrix.cons_val_zero]; nlinarith))
      hdec (by linarith) hcurv hs_eq hy_eq hE,
    cosSearchAngle_le_16_div_sqrt hr' hm hgd_pos hgd_le hnorm_g hnorm_d⟩

private lemma nocedal_step_all : ∀ k : ℕ, NocedalStepOK k
  | 0 => by
      dsimp only [NocedalStepOK]
      have hg0 : ∇ (crossQuad 2) (nocedalX 0) = WithLp.toLp 2 ![6, 6] := by
        rw [grad_crossQuad]; ext i; fin_cases i <;> norm_num [nocedalX]
      have hg1 : ∇ (crossQuad 2) (nocedalX 1) = WithLp.toLp 2 ![9 / 2, 9 / 2] := by
        rw [grad_crossQuad]; ext i; fin_cases i <;> norm_num [nocedalX]
      have hd0 : nocedalD 0 = WithLp.toLp 2 ![-6, -6] := by
        dsimp only [nocedalD, nocedalEinv]; rw [hg0]; ext i; fin_cases i <;> norm_num
      have hsin0 : Real.sin (nocedalAlpha 0) = 1 / 12 := by
        simp only [nocedalAlpha, ↓reduceIte]; exact Real.sin_arcsin (by norm_num) (by norm_num)
      have harc0 : nocedalX 1 =
          arcStep (nocedalX 0) (nocedalD 0) (nocedalDDot 0) (nocedalAlpha 0) := by
        ext i; rw [arcStep_apply, hsin0]; fin_cases i <;> norm_num [nocedalX, hd0, nocedalDDot]
      have hs0 : (nocedalX 1 - nocedalX 0).ofLp = ![-1 / 2, -1 / 2] := by
        ext i; fin_cases i <;> norm_num [nocedalX]
      have hy0 : (∇ (crossQuad 2) (nocedalX 1) - ∇ (crossQuad 2) (nocedalX 0)).ofLp =
          ![-3 / 2, -3 / 2] := by rw [grad_sub_ofLp]; ext i; fin_cases i <;> norm_num [nocedalX]
      refine ⟨ne_zero_of_coord0 (by rw [hg0]; norm_num), harc0, ?_, ?_, ?_, ?_⟩
      · rw [satisfiesArcWolfe_iff, ← harc0]
        refine ⟨by simp only [nocedalAlpha, ↓reduceIte]; exact Real.arcsin_pos.mpr (by norm_num),
          ?_, ?_⟩
        · have hα_le : nocedalAlpha 0 ≤ 2 := by
            simp only [nocedalAlpha, ↓reduceIte]
            linarith [Real.arcsin_le_pi_div_two (1 / 12), Real.pi_le_four]
          rw [inner_eq_dotProduct2, hg0, hd0, show crossQuad 2 (nocedalX 0) = 12 by
              norm_num [crossQuad, nocedalX],
            show crossQuad 2 (nocedalX 1) = 27 / 4 by norm_num [crossQuad, nocedalX]]
          norm_num [dotProduct, Fin.sum_univ_two]; linarith
        · rw [inner_eq_dotProduct2, inner_eq_dotProduct2, hg0, hd0, hg1]
          norm_num [dotProduct, Fin.sum_univ_two]
      · rw [hs0, hy0, show nocedalGamma 0 = 1 from rfl, inGammaRange_iff]
        have hne : (![-1 / 2, -1 / 2] : Fin 2 → ℝ) ≠ ![-3 / 2, -3 / 2] := fun h ↦ by
          have hv := congr_fun h 0; norm_num at hv
        have h25_4 : Real.sqrt (25 / 4 : ℝ) = 5 / 2 := by
          rw [show (25 / 4 : ℝ) = (5 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        have hroot : gammaQuadRootMinus (5 / 2) ![-1 / 2, -1 / 2] ![-3 / 2, -3 / 2] ≤ 1 := by
          rw [gammaQuadRootMinus_of_ne hne, gammaQuadDiscStable_def]
          norm_num [dotProduct, Fin.sum_univ_two, h25_4]
        exact ⟨fun hlt ↦ by norm_num [dotProduct, Fin.sum_univ_two] at hlt,
          fun _ ↦ ⟨max_le (by norm_num) hroot, le_rfl⟩⟩
      · rw [hs0, hy0, satisfiesSecantBounds_iff]; norm_num [dotProduct, Fin.sum_univ_two]
      · rw [show nocedalEinv 1 = 1 from rfl, show nocedalEinv 0 = 1 from rfl,
          show nocedalGamma 0 = 1 from rfl, secantVecZ_one, hs0]
        exact (bfgsInvUpdate_one_self (by norm_num [dotProduct, Fin.sum_univ_two])).symm
  | 1 => by
      have hx2 : nocedalX 2 = WithLp.toLp 2 ![9 / 8, 3 / 2] := by
        have h0 := nocedalX_even_succ 0; rw [nocedalDelta_one] at h0
        rw [show nocedalX 2 = nocedalX (2 * (0 + 1)) from rfl, h0]
        ext i; fin_cases i <;> norm_num [nocedalR]
      have hg1 : ∇ (crossQuad 2) (nocedalX 1) = WithLp.toLp 2 ![9 / 2, 9 / 2] := by
        rw [grad_crossQuad]; ext i; fin_cases i <;> norm_num [nocedalX]
      have hd1 : nocedalD 1 = WithLp.toLp 2 ![-9 / 2, -9 / 2] := by
        dsimp only [nocedalD, nocedalEinv]; rw [hg1]; ext i; fin_cases i <;> norm_num
      have hE1 : nocedalEinv 2 = Optimization.bfgsInvUpdate (nocedalEinv 1) ![1, 0] ![1, 1] := by
        rw [show nocedalEinv 2 = nocedalEinv (2 * (0 + 1)) from rfl, nocedalEinv_even_succ 0,
          show nocedalEinv 1 = 1 from rfl]
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Optimization.bfgsInvUpdate_apply, Matrix.mulVec, Matrix.vecMul, dotProduct,
            Fin.sum_univ_two] <;> norm_num
      exact nocedal_mk_step one_ne_zero (c := 3 / 8) (by norm_num) (Or.inl ⟨rfl, rfl⟩)
        (ne_zero_of_coord0 (by rw [hg1]; norm_num)) (by rw [hx2]; norm_num [crossQuad, nocedalX])
        (by rw [inner_eq_dotProduct2, hg1, hd1]; norm_num [dotProduct, Fin.sum_univ_two])
        (by rw [grad_sub_ofLp, hx2, inner_eq_dotProduct2, hg1, hd1]
            norm_num [nocedalX, dotProduct, Fin.sum_univ_two])
        (by rw [hx2]; ext i; fin_cases i <;> norm_num [nocedalX])
        (by rw [grad_sub_ofLp, hx2]; ext i; fin_cases i <;> norm_num [nocedalX]) hE1
  | k + 2 => by
      by_cases hpar : k % 2 = 0
      · rw [show k + 2 = 2 * (k / 2 + 1) by omega]; exact (nocedal_even_step (k / 2)).1
      · rw [show k + 2 = 2 * (k / 2 + 1) + 1 by omega]; exact (nocedal_odd_step (k / 2)).1

private noncomputable def nocedalRun : IsArcBFGSRun (crossQuad 2) := {
  m := 1 / 2, M := 5 / 2, σ₁ := 1 / 100, σ₂ := 99 / 100
  hm := by norm_num, hm1 := by norm_num, h1M := by norm_num, hσ := by norm_num
  x₀ := WithLp.toLp 2 ![2, 2], x := nocedalX, d := nocedalD, dDot := nocedalDDot
  Einv := nocedalEinv, α := nocedalAlpha, γ := nocedalGamma
  x_zero := rfl, Einv_zero := rfl, dDot_zero := rfl
  grad_ne_zero := fun k ↦ (nocedal_step_all k).1, d_eq := fun _ ↦ rfl
  wolfe := fun k ↦ (nocedal_step_all k).2.2.1, x_succ := fun k ↦ (nocedal_step_all k).2.1
  gamma_in_range := fun k ↦ (nocedal_step_all k).2.2.2.1
  gamma_zero_of_secant := fun k hsb ↦ ((nocedal_step_all k).2.2.2.2.1 hsb).elim
  Einv_succ := fun k ↦ (nocedal_step_all k).2.2.2.2.2
  dDot_succ_of_gamma_zero := by intro k h0; cases k <;> norm_num [nocedalGamma] at h0 }

end NocedalCounterexample

/-- On the smooth globally Lipschitz-gradient quadratic
`f z = (1 / 2) * z₀² + 2 z₀ z₁ + (1 / 2) * z₁²` on `EuclideanSpace ℝ (Fin 2)`, there exists a
valid execution trace `r : IsArcBFGSRun f` along which `cosSearchAngle f (r.x k) (r.d k) → 0` as
`k → ∞`, so no strictly increasing subsequence can satisfy `cosSearchAngle ≥ δ > 0`. -/
theorem erratum_thm_nocedal_cosSearchAngle_tendsto_zero_fin2 :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun z ↦ (1 / 2 : ℝ) * (z 0) ^ 2 + 2 * (z 0) * (z 1) + (1 / 2 : ℝ) * (z 1) ^ 2
    ContDiff ℝ ⊤ f ∧
      (∀ u v : EuclideanSpace ℝ (Fin 2), ‖∇ f u - ∇ f v‖ ≤ 3 * ‖u - v‖) ∧
      ∃ r : IsArcBFGSRun f,
        Filter.Tendsto (fun k ↦ cosSearchAngle f (r.x k) (r.d k)) Filter.atTop (nhds 0) ∧
        ¬ ∃ δ > 0, ∃ φ : ℕ → ℕ, StrictMono φ ∧
            ∀ k, δ ≤ cosSearchAngle f (r.x (φ k)) (r.d (φ k)) := by
  intro f; have hf_eq : f = crossQuad 2 := rfl
  have hlip : ∀ u v : R2, ‖∇ f u - ∇ f v‖ ≤ 3 * ‖u - v‖ := fun u v ↦ by
    have hsq : ‖∇ (crossQuad 2) u - ∇ (crossQuad 2) v‖ ^ 2 ≤ (3 * ‖u - v‖) ^ 2 := by
      rw [norm_sq_eq2 (∇ (crossQuad 2) u - ∇ (crossQuad 2) v), mul_pow, norm_sq_eq2 (u - v),
        grad_crossQuad, grad_crossQuad]
      simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      nlinarith [sq_nonneg ((u 0 - v 0) - (u 1 - v 1))]
    rw [hf_eq]; nlinarith [norm_nonneg (∇ (crossQuad 2) u - ∇ (crossQuad 2) v), norm_nonneg (u - v)]
  have hbound : ∀ k : ℕ, 2 ≤ k →
      0 ≤ cosSearchAngle (crossQuad 2) (nocedalRun.x k) (nocedalRun.d k) ∧
        cosSearchAngle (crossQuad 2) (nocedalRun.x k) (nocedalRun.d k) ≤
          32 / Real.sqrt (k : ℝ) := by
    intro k hk; dsimp only [nocedalRun]; set n := k / 2 - 1; set m := n + 1
    have hsqrt_le : Real.sqrt (k : ℝ) ≤ 2 * Real.sqrt (m : ℝ) := by
      rw [show (2 : ℝ) * Real.sqrt (m : ℝ) = Real.sqrt (4 * (m : ℝ)) by
        rw [Real.sqrt_mul (by norm_num), sqrt_four]]
      exact Real.sqrt_le_sqrt (by exact_mod_cast (show k ≤ 4 * m by omega))
    have h16_le : 16 / Real.sqrt (m : ℝ) ≤ 32 / Real.sqrt (k : ℝ) := by
      rw [div_le_div_iff₀ (Real.sqrt_pos.mpr (by positivity))
        (Real.sqrt_pos.mpr (by positivity))]; linarith
    by_cases hpar : k % 2 = 0
    · have hk_eq : k = 2 * m := by omega
      exact ⟨hk_eq ▸ (nocedal_even_step n).2.1, (hk_eq ▸ (nocedal_even_step n).2.2).trans h16_le⟩
    · have hk_eq : k = 2 * m + 1 := by omega
      exact ⟨hk_eq ▸ (nocedal_odd_step n).2.1, (hk_eq ▸ (nocedal_odd_step n).2.2).trans h16_le⟩
  have htend_rhs : Filter.Tendsto (fun k : ℕ ↦ 32 / Real.sqrt (k : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have htend : Filter.Tendsto
      (fun k ↦ cosSearchAngle (crossQuad 2) (nocedalRun.x k) (nocedalRun.d k))
      Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_rhs
      (Filter.eventually_atTop.mpr ⟨2, fun k hk ↦ (hbound k hk).1⟩)
      (Filter.eventually_atTop.mpr ⟨2, fun k hk ↦ (hbound k hk).2⟩)
  refine ⟨hf_eq ▸ contDiff_crossQuad 2, hlip, ?_⟩
  rw [hf_eq]; refine ⟨nocedalRun, htend, fun ⟨δ, hδ, φ, hφ, hge⟩ ↦ ?_⟩
  linarith [ge_of_tendsto (htend.comp hφ.tendsto_atTop) (Filter.Eventually.of_forall hge)]

private lemma half_pow_succ_isLittleO_inv_rpow {ε : ℝ} :
    (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1)) =o[Filter.atTop]
      (fun k : ℕ ↦ 1 / (k : ℝ) ^ (1 + ε)) := by
  have hbigO : (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1)) =O[Filter.atTop]
      (fun k : ℕ ↦ Real.exp (-Real.log 2 * (k : ℝ))) := by
    refine Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun k ↦ ?_)
    have hexp : Real.exp (-Real.log 2 * (k : ℝ)) = (1 / 2 : ℝ) ^ k := by
      rw [show -Real.log 2 * (k : ℝ) = (k : ℝ) * (-Real.log 2) by ring, Real.exp_nat_mul,
        Real.exp_neg, Real.exp_log two_pos, one_div]
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Real.exp_pos _).le, one_mul,
      hexp, pow_succ]
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) k]
  have hlit_exp : (fun k : ℕ ↦ Real.exp (-Real.log 2 * (k : ℝ))) =o[Filter.atTop]
      (fun k : ℕ ↦ (k : ℝ) ^ (-(1 + ε))) :=
    (isLittleO_exp_neg_mul_rpow_atTop (Real.log_pos one_lt_two) (-(1 + ε))).comp_tendsto
      tendsto_natCast_atTop_atTop
  refine (hbigO.trans_isLittleO hlit_exp).congr' Filter.EventuallyEq.rfl ?_
  refine Filter.eventually_atTop.mpr ⟨1, fun k _ ↦ ?_⟩
  change (k : ℝ) ^ (-(1 + ε)) = 1 / (k : ℝ) ^ (1 + ε)
  rw [Real.rpow_neg (Nat.cast_nonneg k), one_div]

/-- On `f z = (1 / 2) * ‖z‖ ^ 2` on `EuclideanSpace ℝ (Fin 2)`, the constant-angle execution trace
`r : IsArcBFGSRun f` with `α k = π / 6` (`sin (α k) = 1 / 2`), `Einv k = 1`, `d k = -x k`,
`dDot k = 0`, `γ k = 0`, and `x k = (1 / 2) ^ k • (1, 0)` satisfies boundedness below, global
$C^\infty$ smoothness, global `1`-Lipschitz gradient, uniform Hessian bounds and `1`-Lipschitz
Hessian around `0`, `Summable (fun k ↦ ‖r.x k - 0‖)`, and
`‖r.x (k + 1) - r.x k‖ = o(1 / k^{1 + ε})` for every `ε > 0`, yet converges only linearly with
constant ratio `‖r.x (k + 1) - 0‖ / ‖r.x k - 0‖ = 1 / 2 ↛ 0`. -/
theorem erratum_thm_superlinear_without_sin_alpha_one_fin2 :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2
    ContDiff ℝ ⊤ f ∧ BddBelow (Set.range f) ∧ ∇ f 0 = 0 ∧
      ∃ r : IsArcBFGSRun f,
        r.m = 1 / 2 ∧ r.M = 2 ∧
        (∀ u v : EuclideanSpace ℝ (Fin 2), ‖∇ f u - ∇ f v‖ ≤ 1 * ‖u - v‖) ∧
        (∀ z : EuclideanSpace ℝ (Fin 2), f z - f 0 ≤ 1 → ∀ v : Fin 2 → ℝ,
          r.m * (v ⬝ᵥ v) ≤ v ⬝ᵥ (Optimization.hessianMatrix f z *ᵥ v) ∧
            v ⬝ᵥ (Optimization.hessianMatrix f z *ᵥ v) ≤ r.M * (v ⬝ᵥ v)) ∧
        (∀ z : EuclideanSpace ℝ (Fin 2), f z - f 0 ≤ 1 → ∀ v : Fin 2 → ℝ,
          ‖WithLp.toLp 2 ((Optimization.hessianMatrix f z -
              Optimization.hessianMatrix f 0) *ᵥ v)‖ ≤
            1 * ‖z - 0‖ * ‖WithLp.toLp 2 v‖) ∧
        Summable (fun k ↦ ‖r.x k - 0‖) ∧
        (∀ ε : ℝ, 0 < ε →
          (fun k : ℕ ↦ ‖r.x (k + 1) - r.x k‖) =o[Filter.atTop]
            (fun k : ℕ ↦ 1 / (k : ℝ) ^ (1 + ε))) ∧
        (∀ k, r.α k * ‖r.dDot k‖ ≤ ‖r.d k‖) ∧
        (∀ k, ‖r.x (k + 1) - 0‖ / ‖r.x k - 0‖ = 1 / 2) ∧
        ¬ Filter.Tendsto (fun k ↦ ‖r.x (k + 1) - 0‖ / ‖r.x k - 0‖) Filter.atTop (nhds 0) := by
  intro f
  let x₀ : R2 := WithLp.toLp 2 ![1, 0]; let xSeq : ℕ → R2 := fun k ↦ ((1 / 2 : ℝ) ^ k) • x₀
  have hx₀_norm : ‖x₀‖ = 1 := by
    have hsq : ‖x₀‖ ^ 2 = 1 := by rw [norm_sq_eq2]; norm_num [x₀]
    nlinarith [norm_nonneg x₀]
  have hx_norm : ∀ k, ‖xSeq k‖ = (1 / 2 : ℝ) ^ k := fun k ↦ by
    dsimp only [xSeq]; rw [norm_smul, Real.norm_of_nonneg (by positivity), hx₀_norm, mul_one]
  have hx_step : ∀ k, arcStep (xSeq k) (-xSeq k) 0 (Real.pi / 6) = xSeq (k + 1) := fun k ↦ by
    ext i; rw [arcStep_apply, Real.sin_pi_div_six]; dsimp only [xSeq]
    simp only [PiLp.neg_apply, PiLp.zero_apply, PiLp.smul_apply, smul_eq_mul, pow_succ]; ring
  have hs_ne : ∀ k, (xSeq (k + 1) - xSeq k).ofLp ⬝ᵥ (xSeq (k + 1) - xSeq k).ofLp ≠ 0 := fun k ↦ by
    have hs_eq : (xSeq (k + 1) - xSeq k).ofLp = ![-(1 / 2 : ℝ) ^ (k + 1), 0] := by
      ext i; fin_cases i <;> simp [xSeq, x₀, pow_succ]; ring
    rw [hs_eq]; simp [dotProduct, Fin.sum_univ_two]
  have hsb_self : ∀ k, SatisfiesSecantBounds (1 / 2) 2
      (xSeq (k + 1) - xSeq k).ofLp (xSeq (k + 1) - xSeq k).ofLp := fun k ↦ by
    rw [satisfiesSecantBounds_iff]
    have hnn : 0 ≤ (xSeq (k + 1) - xSeq k).ofLp ⬝ᵥ (xSeq (k + 1) - xSeq k).ofLp :=
      Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
    exact ⟨by linarith, by linarith⟩
  let r : IsArcBFGSRun f := {
    m := 1 / 2, M := 2, σ₁ := 1 / 10, σ₂ := 3 / 4
    hm := by norm_num, hm1 := by norm_num, h1M := by norm_num, hσ := by norm_num
    x₀ := x₀, x := xSeq, d := fun k ↦ -xSeq k, dDot := fun _ ↦ 0
    Einv := fun _ ↦ 1, α := fun _ ↦ Real.pi / 6, γ := fun _ ↦ 0
    x_zero := by simp [xSeq], Einv_zero := rfl, dDot_zero := rfl
    grad_ne_zero := fun k h0 ↦ by
      rw [grad_half_norm_sq] at h0; have hn := congrArg norm h0
      rw [hx_norm k, norm_zero] at hn; exact pow_ne_zero k (by norm_num : (1 / 2 : ℝ) ≠ 0) hn
    d_eq := fun k ↦ by rw [grad_half_norm_sq, Matrix.one_mulVec]; rfl
    wolfe := fun k ↦ by
      rw [satisfiesArcWolfe_iff, hx_step k, grad_half_norm_sq, grad_half_norm_sq]
      set c := (1 / 2 : ℝ) ^ k
      have hfx : f (xSeq k) = (1 / 2 : ℝ) * c ^ 2 := by dsimp only [f]; rw [hx_norm k]
      have hfx1 : f (xSeq (k + 1)) = (1 / 8 : ℝ) * c ^ 2 := by
        dsimp only [f]; rw [hx_norm (k + 1), pow_succ]; ring
      have hinner_k : ⟪xSeq k, -xSeq k⟫_ℝ = -c ^ 2 := by
        rw [inner_neg_right, real_inner_self_eq_norm_sq, hx_norm k]
      have hinner_k1 : ⟪-xSeq k, xSeq (k + 1)⟫_ℝ = -(1 / 2 : ℝ) * c ^ 2 := by
        rw [show xSeq (k + 1) = (1 / 2 : ℝ) • xSeq k by
          ext i; dsimp only [xSeq]; simp only [PiLp.smul_apply, smul_eq_mul, pow_succ]; ring,
          inner_neg_left, inner_smul_right, real_inner_self_eq_norm_sq, hx_norm k]; ring
      refine ⟨div_pos Real.pi_pos (by norm_num), ?_, ?_⟩
      · rw [hfx1, hfx, hinner_k]; nlinarith [Real.pi_le_four, sq_nonneg c]
      · rw [hinner_k, hinner_k1]; nlinarith [sq_nonneg c]
    x_succ := fun k ↦ (hx_step k).symm
    gamma_in_range := fun k ↦ by
      change InGammaRange (1 / 2) 2 (xSeq (k + 1) - xSeq k).ofLp
        (∇ f (xSeq (k + 1)) - ∇ f (xSeq k)).ofLp 0
      rw [grad_half_norm_sq, grad_half_norm_sq]
      exact (inGammaRange_iff_Icc_of_satisfiesSecantBounds (by norm_num) (hsb_self k)).mpr
        (by norm_num)
    gamma_zero_of_secant := fun _ _ ↦ rfl
    Einv_succ := fun k ↦ by
      change (1 : Matrix (Fin 2) (Fin 2) ℝ) = Optimization.bfgsInvUpdate 1
        (xSeq (k + 1) - xSeq k).ofLp
        (secantVecZ 0 (xSeq (k + 1) - xSeq k).ofLp (∇ f (xSeq (k + 1)) - ∇ f (xSeq k)).ofLp)
      rw [secantVecZ_zero, grad_half_norm_sq, grad_half_norm_sq, bfgsInvUpdate_one_self (hs_ne k)]
    dDot_succ_of_gamma_zero := fun _ _ ↦ rfl }
  have hstep_norm : ∀ k, ‖r.x (k + 1) - r.x k‖ = (1 / 2 : ℝ) ^ (k + 1) := fun k ↦ by
    have hdiff : r.x (k + 1) - r.x k = (-(1 / 2 : ℝ) ^ (k + 1)) • x₀ := by
      ext i; dsimp only [r, xSeq]
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, pow_succ]; ring
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity), hx₀_norm,
      mul_one]
  have hratio : ∀ k, ‖r.x (k + 1) - 0‖ / ‖r.x k - 0‖ = 1 / 2 := fun k ↦ by
    dsimp only [r]; rw [sub_zero, sub_zero, hx_norm (k + 1), hx_norm k, pow_succ]
    exact mul_div_cancel_left₀ (1 / 2 : ℝ) (pow_ne_zero k (by norm_num))
  refine ⟨contDiff_half_norm_sq, bddBelow_half_norm_sq, grad_half_norm_sq 0, r, rfl, rfl,
    fun u v ↦ by rw [grad_half_norm_sq, grad_half_norm_sq, one_mul], ?_, ?_, ?_,
    fun ε _ ↦ by simpa only [hstep_norm] using half_pow_succ_isLittleO_inv_rpow (ε := ε),
    fun k ↦ by dsimp only [r]; rw [norm_zero, mul_zero]; exact norm_nonneg _, hratio, ?_⟩
  · intro z _ v; rw [hessianMatrix_half_norm_sq z, Matrix.one_mulVec]
    have hnn : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i)
    exact ⟨by dsimp only [r]; linarith, by dsimp only [r]; linarith⟩
  · intro z _ v
    rw [hessianMatrix_half_norm_sq z, hessianMatrix_half_norm_sq 0, sub_self, Matrix.zero_mulVec]
    rw [show WithLp.toLp 2 (0 : Fin 2 → ℝ) = 0 from rfl, norm_zero]; positivity
  · rw [show (fun k ↦ ‖r.x k - 0‖) = fun k ↦ (1 / 2 : ℝ) ^ k by
      ext k; dsimp only [r]; rw [sub_zero, hx_norm k]]
    exact summable_geometric_two
  · intro htend
    have hconst : Filter.Tendsto (fun k ↦ ‖r.x (k + 1) - 0‖ / ‖r.x k - 0‖)
        Filter.atTop (nhds (1 / 2 : ℝ)) := by
      simpa only [hratio] using (tendsto_const_nhds (x := (1 / 2 : ℝ)))
    have heq : (1 / 2 : ℝ) = 0 := tendsto_nhds_unique hconst htend
    norm_num at heq

end Papers.arxiv_2606_01506
