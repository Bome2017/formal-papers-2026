module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Overman, "Planning Against Learning
   in Rank-1 Games", arXiv:2608.18067, https://arxiv.org/abs/2608.18067. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_18067.Defs

import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Strategic Curvature and Adjacent Swaps

Formalizes Appendix A.1 (`app:curvature`, `main.tex:722-776`) of William Overman,
*"Planning Against Learning in Rank-1 Games"* (`arXiv:2608.18067`):

- Gradient `∇g(z)` (`eq:gradg`) and strategic curvature `Ω(z) = ∇g(z) uᵀ - u ∇g(z)ᵀ`
  (`eq:omegaij`, `eq:curvature-matrix`).
- **Proposition `prop:curvature`**: exact Fréchet derivative of `g(z) = vᵀ y(z)` and
  `rank (Ω(z)) ≤ 2`.
- **Proposition `prop:swap`**: adjacent-swap identity `Δ_{ij}^{a,b}(z) = ∫_0^a ∫_0^b Ω_{ij} dt ds`
  for both isolated two-block segments and full `[0, T]` admissible schedules with arbitrary
  prefix and continuation.
-/

public section

open Finset Matrix MeasureTheory Set
open Cslib.GameTheory Cslib.GameTheory.PredictionMarket

namespace Papers.arxiv_2608_18067

section StrategicCurvature

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Gradient `∇g(z)` of the rank-one scalar observable `g(z) = vᵀ y(z)` (`eq:gradg`,
`main.tex:742-745`). -/
noncomputable def gradRankOneField (η : ℝ) (B : Matrix ι κ ℝ) (h₀ : κ → ℝ) (v : κ → ℝ)
    (z : ι → ℝ) : ι → ℝ :=
  let y := stateStrategy η B h₀ z
  fun i ↦ η * ∑ j : κ, B i j * (y j * v j - y j * (y ⬝ᵥ v))

/-- Strategic curvature matrix `Ω(z) = ∇g(z) uᵀ - u ∇g(z)ᵀ` (`eq:omegaij`, `eq:curvature-matrix`,
`main.tex:729-736`). -/
noncomputable def strategicCurvature (η : ℝ) (B : Matrix ι κ ℝ) (h₀ : κ → ℝ)
    (u : ι → ℝ) (v : κ → ℝ) (z : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.vecMulVec (gradRankOneField η B h₀ v z) u -
    Matrix.vecMulVec u (gradRankOneField η B h₀ v z)

/-- Coordinate formula for `gradRankOneField`. -/
theorem gradRankOneField_apply (η : ℝ) (B : Matrix ι κ ℝ) (h₀ : κ → ℝ) (v : κ → ℝ)
    (z : ι → ℝ) (i : ι) :
    gradRankOneField η B h₀ v z i =
      η * ∑ j : κ, B i j *
        (stateStrategy η B h₀ z j * v j -
          stateStrategy η B h₀ z j * (stateStrategy η B h₀ z ⬝ᵥ v)) := by
  rw [gradRankOneField]

/-- Matrix formula `∇g(z) = η B (diag(y) - y yᵀ) v` (`eq:gradg`, `main.tex:742-745`). -/
theorem gradRankOneField_eq_matrix [DecidableEq κ] (η : ℝ) (B : Matrix ι κ ℝ) (h₀ : κ → ℝ)
    (v : κ → ℝ) (z : ι → ℝ) :
    gradRankOneField η B h₀ v z =
      let y := stateStrategy η B h₀ z
      η • (B *ᵥ ((Matrix.diagonal y - Matrix.vecMulVec y y) *ᵥ v)) := by
  funext i
  simp only [gradRankOneField, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    Matrix.sub_apply, Matrix.diagonal_apply, Matrix.vecMulVec_apply]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  simp only [sub_mul, ite_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte, mul_assoc, ← Finset.mul_sum]

/-- Entry formula `Ω_{ij}(z) = u_j ∂_i g(z) - u_i ∂_j g(z)` (`eq:omegaij`, `main.tex:729`). -/
theorem strategicCurvature_apply (η : ℝ) (B : Matrix ι κ ℝ) (h₀ : κ → ℝ)
    (u : ι → ℝ) (v : κ → ℝ) (z : ι → ℝ) (i j : ι) :
    strategicCurvature η B h₀ u v z i j =
      u j * gradRankOneField η B h₀ v z i - u i * gradRankOneField η B h₀ v z j := by
  simp only [strategicCurvature, Matrix.sub_apply, Matrix.vecMulVec_apply]
  ring

/-- `Ω(z)` is skew-symmetric. -/
theorem strategicCurvature_skew (η : ℝ) (B : Matrix ι κ ℝ) (h₀ : κ → ℝ)
    (u : ι → ℝ) (v : κ → ℝ) (z : ι → ℝ) (i j : ι) :
    strategicCurvature η B h₀ u v z j i = -strategicCurvature η B h₀ u v z i j := by
  rw [strategicCurvature_apply, strategicCurvature_apply]
  ring

/-- Diagonal entries of `Ω(z)` vanish. -/
@[simp]
theorem strategicCurvature_diag (η : ℝ) (B : Matrix ι κ ℝ) (h₀ : κ → ℝ)
    (u : ι → ℝ) (v : κ → ℝ) (z : ι → ℝ) (i : ι) :
    strategicCurvature η B h₀ u v z i i = 0 := by
  rw [strategicCurvature_apply]
  ring

private theorem continuous_sum_fn' {α β : Type*} [TopologicalSpace α] (s : Finset β)
    (f : β → α → ℝ) (hf : ∀ b ∈ s, Continuous (f b)) :
    Continuous (fun a ↦ ∑ b ∈ s, f b a) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuous_const
  | insert b s hbs ih =>
    have h1 : Continuous (f b) := hf b (Finset.mem_insert_self b s)
    have h2 : Continuous (fun a ↦ ∑ c ∈ s, f c a) :=
      ih fun c hc ↦ hf c (Finset.mem_insert_of_mem hc)
    have h12 : Continuous (fun a ↦ f b a + ∑ c ∈ s, f c a) := h1.add h2
    simpa [Finset.sum_insert hbs] using h12

/-- Continuity of `gradRankOneField`. -/
@[fun_prop]
theorem continuous_gradRankOneField [Nonempty κ] (η : ℝ) (B : Matrix ι κ ℝ) (h₀ : κ → ℝ)
    (v : κ → ℝ) : Continuous (gradRankOneField η B h₀ v) := by
  rw [continuous_pi_iff]
  intro i
  have hdot : Continuous (fun z : ι → ℝ ↦ stateStrategy η B h₀ z ⬝ᵥ v) := by
    simp only [dotProduct]
    exact continuous_sum_fn' Finset.univ _ fun k _ ↦
      ((continuous_apply k).comp (continuous_stateStrategy η B h₀)).mul continuous_const
  have hcoord : (fun z ↦ gradRankOneField η B h₀ v z i) =
      fun z ↦ η * ∑ j : κ, B i j *
        (stateStrategy η B h₀ z j * v j -
          stateStrategy η B h₀ z j * (stateStrategy η B h₀ z ⬝ᵥ v)) := rfl
  rw [hcoord]
  refine continuous_const.mul (continuous_sum_fn' Finset.univ _ fun j _ ↦ ?_)
  have hyj : Continuous (fun z ↦ stateStrategy η B h₀ z j) :=
    (continuous_apply j).comp (continuous_stateStrategy η B h₀)
  exact continuous_const.mul ((hyj.mul continuous_const).sub (hyj.mul hdot))

/-- Continuity of each entry `z ↦ Ω_{ij}(z)`. -/
@[fun_prop]
theorem continuous_strategicCurvature_entry [Nonempty κ] (η : ℝ) (B : Matrix ι κ ℝ) (h₀ : κ → ℝ)
    (u : ι → ℝ) (v : κ → ℝ) (i j : ι) :
    Continuous (fun z : ι → ℝ ↦ strategicCurvature η B h₀ u v z i j) := by
  have heq : (fun z : ι → ℝ ↦ strategicCurvature η B h₀ u v z i j) =
      fun z ↦ u j * gradRankOneField η B h₀ v z i - u i * gradRankOneField η B h₀ v z j :=
    funext fun z ↦ strategicCurvature_apply η B h₀ u v z i j
  rw [heq]
  exact (continuous_const.mul
      ((continuous_apply i).comp (continuous_gradRankOneField η B h₀ v))).sub
    (continuous_const.mul
      ((continuous_apply j).comp (continuous_gradRankOneField η B h₀ v)))

/-- **Proposition `prop:curvature`, Part 1** (`main.tex:738-755`):
the Fréchet derivative of `g(z) = vᵀ y(z)` is `w ↦ w ⬝ᵥ ∇g(z)`. -/
theorem hasFDerivAt_rankOneField [Nonempty κ] (η : ℝ) (B : Matrix ι κ ℝ) (h₀ : κ → ℝ)
    (v : κ → ℝ) (z : ι → ℝ) :
    HasFDerivAt (rankOneField η B h₀ v) (dotCLM (gradRankOneField η B h₀ v z)) z := by
  let L : (ι → ℝ) →L[ℝ] (κ → ℝ) := LinearMap.toContinuousLinearMap (Matrix.mulVecLin Bᵀ)
  have haff : HasFDerivAt (fun x : ι → ℝ ↦ h₀ + Bᵀ *ᵥ x) L z := by
    simpa only [L, LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply]
      using L.hasFDerivAt.const_add h₀
  have hcoord (j : κ) : HasFDerivAt (fun x : ι → ℝ ↦ v j * stateStrategy η B h₀ x j)
      (v j • ((η • (stateStrategy η B h₀ z j • ContinuousLinearMap.proj (R := ℝ) j -
        stateStrategy η B h₀ z j • dotCLM (stateStrategy η B h₀ z))).comp L)) z := by
    have hfun : (fun x : ι → ℝ ↦ v j * stateStrategy η B h₀ x j) =
        fun x ↦ v j * ((fun h : κ → ℝ ↦ softmax η h j) ∘ fun x ↦ h₀ + Bᵀ *ᵥ x) x :=
      funext fun x ↦ by rw [stateStrategy_eq]; rfl
    rw [hfun, stateStrategy_eq]
    exact ((hasFDerivAt_softmax_coord η (h₀ + Bᵀ *ᵥ z) j).comp z haff).const_mul (v j)
  have hsum : HasFDerivAt (rankOneField η B h₀ v)
      (∑ j : κ, v j • ((η • (stateStrategy η B h₀ z j • ContinuousLinearMap.proj (R := ℝ) j -
        stateStrategy η B h₀ z j • dotCLM (stateStrategy η B h₀ z))).comp L)) z := by
    have hfun : rankOneField η B h₀ v =
        fun x ↦ ∑ j : κ, v j * stateStrategy η B h₀ x j := by
      funext x
      rw [rankOneField_eq, dotProduct]
    rw [hfun]
    simpa only [Finset.sum_fn] using HasFDerivAt.fun_sum fun j _ ↦ hcoord j
  refine hsum.congr_fderiv ?_
  ext w
  simp only [sum_apply, smul_apply, ContinuousLinearMap.comp_apply, sub_apply,
    ContinuousLinearMap.proj_apply, dotCLM_apply, smul_eq_mul, L,
    LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply, gradRankOneField, dotProduct,
    Matrix.mulVec, Matrix.transpose_apply]
  set y := stateStrategy η B h₀ z
  have h1 : ∀ j : κ,
      v j * (η * (y j * ∑ i : ι, B i j * w i - y j * ∑ k : κ, (∑ i : ι, B i k * w i) * y k)) =
        η * (v j * y j * ∑ i : ι, B i j * w i -
          v j * y j * ∑ i : ι, w i * ∑ k : κ, B i k * y k) := fun j ↦ by
    have hswap : ∑ k : κ, (∑ i : ι, B i k * w i) * y k =
        ∑ i : ι, w i * ∑ k : κ, B i k * y k := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hswap]
    ring
  simp_rw [h1, ← Finset.mul_sum, Finset.sum_sub_distrib]
  have hA : ∑ j : κ, v j * y j * ∑ i : ι, B i j * w i =
      ∑ i : ι, w i * ∑ j : κ, B i j * (y j * v j) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hB : ∑ j : κ, v j * y j * ∑ i : ι, w i * ∑ k : κ, B i k * y k =
      ∑ i : ι, w i * ∑ j : κ, B i j * (y j * ∑ k : κ, y k * v k) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hA, hB, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  ring

/-- Directional derivative of `rankOneField` along any line `s ↦ z + s • w`. -/
theorem hasDerivAt_rankOneField_line [Nonempty κ] (η : ℝ) (B : Matrix ι κ ℝ) (h₀ : κ → ℝ)
    (v : κ → ℝ) (z w : ι → ℝ) (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ rankOneField η B h₀ v (z + t • w))
      (w ⬝ᵥ gradRankOneField η B h₀ v (z + s • w)) s := by
  have hline : HasDerivAt (fun t : ℝ ↦ z + t • w) w s := by
    simpa only [one_smul] using ((hasDerivAt_id' s).smul_const w).const_add z
  simpa only [Function.comp_def, dotCLM_apply] using
    (hasFDerivAt_rankOneField η B h₀ v (z + s • w)).comp_hasDerivAt s hline

/-- Coordinate partial derivative of `rankOneField` along `e_i`. -/
theorem hasDerivAt_rankOneField_coord [Nonempty κ] [DecidableEq ι] (η : ℝ) (B : Matrix ι κ ℝ)
    (h₀ : κ → ℝ) (v : κ → ℝ) (z : ι → ℝ) (i : ι) (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ rankOneField η B h₀ v (z + t • Pi.single i (1 : ℝ)))
      (gradRankOneField η B h₀ v (z + s • Pi.single i (1 : ℝ)) i) s := by
  simpa only [single_dotProduct, one_mul] using
    hasDerivAt_rankOneField_line η B h₀ v z (Pi.single i (1 : ℝ)) s

/-- **Proposition `prop:curvature`, Part 2** (`main.tex:746`):
for every cumulative state `z`, `rank (Ω(z)) ≤ 2`. -/
theorem strategicCurvature_rank_le_two (η : ℝ) (B : Matrix ι κ ℝ) (h₀ : κ → ℝ)
    (u : ι → ℝ) (v : κ → ℝ) (z : ι → ℝ) :
    (strategicCurvature η B h₀ u v z).rank ≤ 2 := by
  calc (strategicCurvature η B h₀ u v z).rank
      = (Matrix.vecMulVec (gradRankOneField η B h₀ v z) u -
          Matrix.vecMulVec u (gradRankOneField η B h₀ v z)).rank := rfl
    _ ≤ (Matrix.vecMulVec (gradRankOneField η B h₀ v z) u).rank +
          (Matrix.vecMulVec u (gradRankOneField η B h₀ v z)).rank := Matrix.rank_sub_le _ _
    _ ≤ 1 + 1 := Nat.add_le_add (Matrix.rank_vecMulVec_le _ _) (Matrix.rank_vecMulVec_le _ _)
    _ = 2 := rfl

end StrategicCurvature

section AdjacentSwap

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]

/-- Cumulative reward accrued by playing pure action `i` for duration `a` starting from
cumulative play state `z`. -/
noncomputable def pureBlockReward (η : ℝ) (A B : Matrix ι κ ℝ) (h₀ : κ → ℝ) (z : ι → ℝ)
    (i : ι) (a : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..a, (A *ᵥ stateStrategy η B h₀ (z + s • Pi.single i 1)) i

/-- Adjacent-swap reward difference `Δ_{ij}^{a,b}(z)` (`prop:swap`, `main.tex:760-769`):
playing `i` for `a` then `j` for `b`, minus playing `j` for `b` then `i` for `a`, from state `z`. -/
noncomputable def swapDiff (η : ℝ) (A B : Matrix ι κ ℝ) (h₀ : κ → ℝ) (z : ι → ℝ)
    (i j : ι) (a b : ℝ) : ℝ :=
  (pureBlockReward η A B h₀ z i a + pureBlockReward η A B h₀ (z + a • Pi.single i 1) j b) -
    (pureBlockReward η A B h₀ z j b + pureBlockReward η A B h₀ (z + b • Pi.single j 1) i a)

/-- Equation lemma for `pureBlockReward`. -/
theorem pureBlockReward_eq (η : ℝ) (A B : Matrix ι κ ℝ) (h₀ : κ → ℝ) (z : ι → ℝ)
    (i : ι) (a : ℝ) :
    pureBlockReward η A B h₀ z i a =
      ∫ s in (0 : ℝ)..a, (A *ᵥ stateStrategy η B h₀ (z + s • Pi.single i 1)) i := by
  rw [pureBlockReward]

/-- Equation lemma for `swapDiff`. -/
theorem swapDiff_eq (η : ℝ) (A B : Matrix ι κ ℝ) (h₀ : κ → ℝ) (z : ι → ℝ)
    (i j : ι) (a b : ℝ) :
    swapDiff η A B h₀ z i j a b =
      (pureBlockReward η A B h₀ z i a + pureBlockReward η A B h₀ (z + a • Pi.single i 1) j b) -
        (pureBlockReward η A B h₀ z j b +
          pureBlockReward η A B h₀ (z + b • Pi.single j 1) i a) := by
  rw [swapDiff]

/-- Rank-one decomposition of a single pure block from arbitrary state `z`. -/
theorem pureBlockReward_rankOne [Nonempty κ] {η : ℝ} (hη : 0 < η) {A B : Matrix ι κ ℝ}
    {u : ι → ℝ} {v : κ → ℝ} (hAB : IsRankOneFactorization A B u v) (h₀ : κ → ℝ)
    (z : ι → ℝ) (i : ι) (a : ℝ) :
    pureBlockReward η A B h₀ z i a =
      logPartition η (h₀ + Bᵀ *ᵥ z) - logPartition η (h₀ + Bᵀ *ᵥ (z + a • Pi.single i 1)) +
        u i * ∫ s in (0 : ℝ)..a, rankOneField η B h₀ v (z + s • Pi.single i 1) := by
  have hA : A = Matrix.vecMulVec u v - B := eq_sub_of_add_eq (isRankOneFactorization_iff.1 hAB)
  have hpt (s : ℝ) :
      (A *ᵥ stateStrategy η B h₀ (z + s • Pi.single i 1)) i =
        -(B *ᵥ stateStrategy η B h₀ (z + s • Pi.single i 1)) i +
          u i * rankOneField η B h₀ v (z + s • Pi.single i 1) := by
    have hmul : (Pi.single i (1 : ℝ)) ⬝ᵥ (A *ᵥ stateStrategy η B h₀ (z + s • Pi.single i 1)) =
        -(Pi.single i (1 : ℝ) ⬝ᵥ (B *ᵥ stateStrategy η B h₀ (z + s • Pi.single i 1))) +
          (u ⬝ᵥ Pi.single i 1) * rankOneField η B h₀ v (z + s • Pi.single i 1) := by
      rw [hA, Matrix.sub_mulVec, dotProduct_sub, dotProduct_vecMulVec_mulVec, rankOneField_eq]
      ring
    simpa only [single_dotProduct, dotProduct_single, one_mul, mul_one] using hmul
  have hcont_g : Continuous (fun s : ℝ ↦ rankOneField η B h₀ v (z + s • Pi.single i 1)) :=
    (continuous_rankOneField η B h₀ v).comp
      (continuous_const.add (continuous_id.smul continuous_const))
  have hcont_B :
      Continuous (fun s : ℝ ↦ (B *ᵥ stateStrategy η B h₀ (z + s • Pi.single i 1)) i) := by
    have hlin : Continuous (fun y : κ → ℝ ↦ (B *ᵥ y) i) := by
      simp only [Matrix.mulVec, dotProduct]
      exact continuous_sum_fn' Finset.univ _ fun k _ ↦ continuous_const.mul (continuous_apply k)
    exact hlin.comp ((continuous_stateStrategy η B h₀).comp
      (continuous_const.add (continuous_id.smul continuous_const)))
  let L : (ι → ℝ) →L[ℝ] (κ → ℝ) := LinearMap.toContinuousLinearMap (Matrix.mulVecLin Bᵀ)
  have hderiv (s : ℝ) :
      HasDerivAt (fun t : ℝ ↦ logPartition η (h₀ + Bᵀ *ᵥ (z + t • Pi.single i 1)))
        ((B *ᵥ stateStrategy η B h₀ (z + s • Pi.single i 1)) i) s := by
    have hline : HasDerivAt (fun t : ℝ ↦ z + t • Pi.single i (1 : ℝ)) (Pi.single i 1) s := by
      simpa only [one_smul] using ((hasDerivAt_id' s).smul_const (Pi.single i (1 : ℝ))).const_add z
    have haff : HasFDerivAt (fun x : ι → ℝ ↦ h₀ + Bᵀ *ᵥ x) L (z + s • Pi.single i 1) := by
      simpa only [L, LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply]
        using L.hasFDerivAt.const_add h₀
    have hstate : HasDerivAt (fun t : ℝ ↦ h₀ + Bᵀ *ᵥ (z + t • Pi.single i 1))
        (Bᵀ *ᵥ Pi.single i 1) s := by
      simpa only [Function.comp_def, L, LinearMap.coe_toContinuousLinearMap',
        Matrix.mulVecLin_apply] using haff.comp_hasDerivAt s hline
    have hcomp :=
      (hasFDerivAt_logPartition hη (h₀ + Bᵀ *ᵥ (z + s • Pi.single i 1))).comp_hasDerivAt s hstate
    have hdot : (Bᵀ *ᵥ Pi.single i (1 : ℝ)) ⬝ᵥ softmax η (h₀ + Bᵀ *ᵥ (z + s • Pi.single i 1)) =
        (B *ᵥ stateStrategy η B h₀ (z + s • Pi.single i 1)) i := by
      rw [← stateStrategy_eq, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec,
        single_dotProduct, one_mul]
    simpa only [Function.comp_def, dotCLM_apply, hdot] using hcomp
  have hint_B :
      (∫ s in (0 : ℝ)..a, (B *ᵥ stateStrategy η B h₀ (z + s • Pi.single i 1)) i) =
        logPartition η (h₀ + Bᵀ *ᵥ (z + a • Pi.single i 1)) - logPartition η (h₀ + Bᵀ *ᵥ z) := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hderiv s)
      (hcont_B.intervalIntegrable 0 a)
    simpa only [zero_smul, add_zero] using h
  rw [pureBlockReward_eq]
  simp_rw [hpt]
  have hneg_int : IntervalIntegrable
      (fun s ↦ -(B *ᵥ stateStrategy η B h₀ (z + s • Pi.single i 1)) i) volume 0 a :=
    (continuous_neg.comp hcont_B).intervalIntegrable 0 a
  have hmul_int : IntervalIntegrable
      (fun s ↦ u i * rankOneField η B h₀ v (z + s • Pi.single i 1)) volume 0 a :=
    (continuous_const.mul hcont_g).intervalIntegrable 0 a
  rw [intervalIntegral.integral_add hneg_int hmul_int,
    intervalIntegral.integral_neg, intervalIntegral.integral_const_mul, hint_B]
  ring

private theorem intervalIntegral_swap_continuous {f : ℝ → ℝ → ℝ}
    (hf : Continuous (Function.uncurry f)) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (∫ s in (0 : ℝ)..a, ∫ t in (0 : ℝ)..b, f s t) =
      ∫ t in (0 : ℝ)..b, ∫ s in (0 : ℝ)..a, f s t := by
  simp_rw [intervalIntegral.integral_of_le ha, intervalIntegral.integral_of_le hb]
  refine MeasureTheory.integral_integral_swap ?_
  have hcomp : IsCompact (Icc (0 : ℝ) a ×ˢ Icc (0 : ℝ) b) := isCompact_Icc.prod isCompact_Icc
  have hint : IntegrableOn (Function.uncurry f) (Icc (0 : ℝ) a ×ˢ Icc (0 : ℝ) b)
      (volume.prod volume) := hf.continuousOn.integrableOn_compact hcomp
  rw [IntegrableOn, ← Measure.prod_restrict] at hint
  exact hint.mono_measure (Measure.prod_mono
    (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl)
    (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl))

/-- **Proposition `prop:swap` (Adjacent-swap identity)** (`eq:swap`, `main.tex:760-776`):
for any cumulative state `z` and durations `a, b ≥ 0`,
`Δ_{ij}^{a,b}(z) = ∫_0^a ∫_0^b Ω_{ij}(z + s e_i + t e_j) dt ds`. -/
theorem adjacent_swap_identity [Nonempty κ] {η : ℝ} (hη : 0 < η) {A B : Matrix ι κ ℝ}
    {u : ι → ℝ} {v : κ → ℝ} (hAB : IsRankOneFactorization A B u v) (h₀ : κ → ℝ)
    (z : ι → ℝ) (i j : ι) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    swapDiff η A B h₀ z i j a b =
      ∫ s in (0 : ℝ)..a, ∫ t in (0 : ℝ)..b,
        strategicCurvature η B h₀ u v (z + s • Pi.single i 1 + t • Pi.single j 1) i j := by
  set ei : ι → ℝ := Pi.single i 1
  set ej : ι → ℝ := Pi.single j 1
  have hcomm : z + a • ei + b • ej = z + b • ej + a • ei := by abel
  have h1 := pureBlockReward_rankOne hη hAB h₀ z i a
  have h2 := pureBlockReward_rankOne hη hAB h₀ (z + a • ei) j b
  have h3 := pureBlockReward_rankOne hη hAB h₀ z j b
  have h4 := pureBlockReward_rankOne hη hAB h₀ (z + b • ej) i a
  have hcancel : swapDiff η A B h₀ z i j a b =
      u j * ((∫ t in (0 : ℝ)..b, rankOneField η B h₀ v (z + a • ei + t • ej)) -
          (∫ t in (0 : ℝ)..b, rankOneField η B h₀ v (z + t • ej))) -
      u i * ((∫ s in (0 : ℝ)..a, rankOneField η B h₀ v (z + b • ej + s • ei)) -
          (∫ s in (0 : ℝ)..a, rankOneField η B h₀ v (z + s • ei))) := by
    rw [swapDiff_eq, h1, h2, h3, h4, hcomm]
    ring
  rw [hcancel]
  have hcont_g1 : Continuous (fun t : ℝ ↦ rankOneField η B h₀ v (z + a • ei + t • ej)) :=
    (continuous_rankOneField η B h₀ v).comp
      (continuous_const.add (continuous_id.smul continuous_const))
  have hcont_g2 : Continuous (fun t : ℝ ↦ rankOneField η B h₀ v (z + t • ej)) :=
    (continuous_rankOneField η B h₀ v).comp
      (continuous_const.add (continuous_id.smul continuous_const))
  have hcont_g3 : Continuous (fun s : ℝ ↦ rankOneField η B h₀ v (z + b • ej + s • ei)) :=
    (continuous_rankOneField η B h₀ v).comp
      (continuous_const.add (continuous_id.smul continuous_const))
  have hcont_g4 : Continuous (fun s : ℝ ↦ rankOneField η B h₀ v (z + s • ei)) :=
    (continuous_rankOneField η B h₀ v).comp
      (continuous_const.add (continuous_id.smul continuous_const))
  rw [← intervalIntegral.integral_sub (hcont_g1.intervalIntegrable 0 b)
      (hcont_g2.intervalIntegrable 0 b),
    ← intervalIntegral.integral_sub (hcont_g3.intervalIntegrable 0 a)
      (hcont_g4.intervalIntegrable 0 a)]
  have hftc_i (t : ℝ) :
      rankOneField η B h₀ v (z + a • ei + t • ej) - rankOneField η B h₀ v (z + t • ej) =
        ∫ s in (0 : ℝ)..a, gradRankOneField η B h₀ v (z + s • ei + t • ej) i := by
    have hcont_di : Continuous (fun s : ℝ ↦
        gradRankOneField η B h₀ v (z + t • ej + s • ei) i) :=
      ((continuous_apply i).comp (continuous_gradRankOneField η B h₀ v)).comp
        (continuous_const.add (continuous_id.smul continuous_const))
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ hasDerivAt_rankOneField_coord η B h₀ v (z + t • ej) i s)
      (hcont_di.intervalIntegrable 0 a)
    have ha1 : z + t • ej + a • Pi.single i (1 : ℝ) = z + a • ei + t • ej := by
      dsimp only [ei]; abel
    have hs1 : ∀ s : ℝ, z + t • ej + s • Pi.single i (1 : ℝ) = z + s • ei + t • ej := fun s ↦ by
      dsimp only [ei]; abel
    simp_rw [zero_smul, add_zero, ha1, hs1] at h
    exact h.symm
  have hftc_j (s : ℝ) :
      rankOneField η B h₀ v (z + b • ej + s • ei) - rankOneField η B h₀ v (z + s • ei) =
        ∫ t in (0 : ℝ)..b, gradRankOneField η B h₀ v (z + s • ei + t • ej) j := by
    have hcont_dj : Continuous (fun t : ℝ ↦
        gradRankOneField η B h₀ v (z + s • ei + t • ej) j) :=
      ((continuous_apply j).comp (continuous_gradRankOneField η B h₀ v)).comp
        (continuous_const.add (continuous_id.smul continuous_const))
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ hasDerivAt_rankOneField_coord η B h₀ v (z + s • ei) j t)
      (hcont_dj.intervalIntegrable 0 b)
    have hb1 : z + s • ei + b • Pi.single j (1 : ℝ) = z + b • ej + s • ei := by
      dsimp only [ej]; abel
    simp_rw [zero_smul, add_zero, hb1] at h
    exact h.symm
  simp_rw [hftc_i, hftc_j]
  have hcont_prod_i : Continuous (Function.uncurry fun s t : ℝ ↦
      gradRankOneField η B h₀ v (z + s • ei + t • ej) i) :=
    ((continuous_apply i).comp (continuous_gradRankOneField η B h₀ v)).comp
      ((continuous_const.add (continuous_fst.smul continuous_const)).add
        (continuous_snd.smul continuous_const))
  have hcont_prod_j : Continuous (Function.uncurry fun s t : ℝ ↦
      gradRankOneField η B h₀ v (z + s • ei + t • ej) j) :=
    ((continuous_apply j).comp (continuous_gradRankOneField η B h₀ v)).comp
      ((continuous_const.add (continuous_fst.smul continuous_const)).add
        (continuous_snd.smul continuous_const))
  rw [← intervalIntegral_swap_continuous hcont_prod_i ha hb]
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  have hinner_i : Continuous (fun s : ℝ ↦
      u j * ∫ t in (0 : ℝ)..b, gradRankOneField η B h₀ v (z + s • ei + t • ej) i) :=
    continuous_const.mul
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcont_prod_i 0 b)
  have hinner_j : Continuous (fun s : ℝ ↦
      u i * ∫ t in (0 : ℝ)..b, gradRankOneField η B h₀ v (z + s • ei + t • ej) j) :=
    continuous_const.mul
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcont_prod_j 0 b)
  rw [← intervalIntegral.integral_sub (hinner_i.intervalIntegrable 0 a)
      (hinner_j.intervalIntegrable 0 a)]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  have hi_s : Continuous (fun t : ℝ ↦
      u j * gradRankOneField η B h₀ v (z + s • ei + t • ej) i) :=
    continuous_const.mul (((continuous_apply i).comp (continuous_gradRankOneField η B h₀ v)).comp
      (continuous_const.add (continuous_id.smul continuous_const)))
  have hj_s : Continuous (fun t : ℝ ↦
      u i * gradRankOneField η B h₀ v (z + s • ei + t • ej) j) :=
    continuous_const.mul (((continuous_apply j).comp (continuous_gradRankOneField η B h₀ v)).comp
      (continuous_const.add (continuous_id.smul continuous_const)))
  rw [← intervalIntegral.integral_sub (hi_s.intervalIntegrable 0 b) (hj_s.intervalIntegrable 0 b)]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [strategicCurvature_apply]

/-- Helper: cumulative play increment over a pure block `[t₀, t₀ + d]` inside `[0, T]`. -/
private theorem cumPlay_pure_segment {T t₀ d : ℝ} {x : ℝ → ι → ℝ} (hx : IsAdmissibleStrategy T x)
    (ht₀ : 0 ≤ t₀) (hd : 0 ≤ d) (hsum : t₀ + d ≤ T) (i : ι)
    (hseg : ∀ t ∈ Ioo t₀ (t₀ + d), x t = Pi.single i 1) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) d) :
    cumPlay x (t₀ + s) = cumPlay x t₀ + s • Pi.single i 1 := by
  have hT : 0 ≤ T := by linarith
  funext k
  have h1 := intervalIntegrable_coord_of_subset (a := 0) (b := t₀) hx
    ⟨le_refl 0, hT⟩ ⟨ht₀, by linarith⟩ k
  have h2 := intervalIntegrable_coord_of_subset (a := t₀) (b := t₀ + s) hx
    ⟨ht₀, by linarith⟩ ⟨by linarith [hs.1], by linarith [hs.2]⟩ k
  have hsplit : cumPlay x (t₀ + s) k = cumPlay x t₀ k + ∫ r in t₀..(t₀ + s), x r k := by
    simp only [cumPlay_apply]
    rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  rw [hsplit]
  have hconst : ∫ r in t₀..(t₀ + s), x r k =
      ∫ _ in t₀..(t₀ + s), (Pi.single i (1 : ℝ) : ι → ℝ) k := by
    refine intervalIntegral.integral_congr_ae ?_
    have hae : ∀ᵐ r ∂volume, r ≠ t₀ + d := ae_iff.2 (by simp [measure_singleton])
    filter_upwards [hae] with r hr hmem
    rw [uIoc_of_le (by linarith [hs.1])] at hmem
    exact congrFun (hseg r ⟨hmem.1, lt_of_le_of_ne (by linarith [hmem.2, hs.2]) hr⟩) k
  rw [hconst, intervalIntegral.integral_const]
  simp [smul_eq_mul]

/-- Helper: payoff integral over a pure block `[t₀, t₀ + d]` equals `pureBlockReward`. -/
private theorem integral_pure_segment (η : ℝ) {T t₀ d : ℝ} (A B : Matrix ι κ ℝ)
    (h₀ : κ → ℝ) {x : ℝ → ι → ℝ} (hx : IsAdmissibleStrategy T x)
    (ht₀ : 0 ≤ t₀) (hd : 0 ≤ d) (hsum : t₀ + d ≤ T) (i : ι)
    (hseg : ∀ t ∈ Ioo t₀ (t₀ + d), x t = Pi.single i 1) :
    (∫ t in t₀..(t₀ + d), (x t) ⬝ᵥ (A *ᵥ learnerStrategy η B h₀ x t)) =
      pureBlockReward η A B h₀ (cumPlay x t₀) i d := by
  have hshift := intervalIntegral.integral_comp_add_left
    (fun t ↦ (x t) ⬝ᵥ (A *ᵥ learnerStrategy η B h₀ x t)) t₀ (a := 0) (b := d)
  rw [add_zero] at hshift
  rw [← hshift, pureBlockReward_eq]
  refine intervalIntegral.integral_congr_ae ?_
  have hae : ∀ᵐ s ∂volume, s ≠ d := ae_iff.2 (by simp [measure_singleton])
  filter_upwards [hae] with s hs hmem
  rw [uIoc_of_le hd] at hmem
  have hcum := cumPlay_pure_segment hx ht₀ hd hsum i hseg ⟨hmem.1.le, hmem.2⟩
  have hx_eq := hseg (t₀ + s) ⟨by linarith [hmem.1], by linarith [lt_of_le_of_ne hmem.2 hs]⟩
  simp only [learnerStrategy_eq_stateStrategy, hx_eq, hcum, single_dotProduct, one_mul]

/-- Operational form of **Proposition `prop:swap`** (`main.tex:760-770`) for full `[0, T]`
admissible schedules sharing an arbitrary prefix on `[0, t₀)` and an arbitrary continuation on
`(t₀ + a + b, T]`. -/
theorem contReward_adjacent_swap [Nonempty κ] {η T t₀ a b : ℝ} (hη : 0 < η)
    (ht₀ : 0 ≤ t₀) (ha : 0 ≤ a) (hb : 0 ≤ b) (hsum : t₀ + a + b ≤ T)
    {A B : Matrix ι κ ℝ} {u : ι → ℝ} {v : κ → ℝ} (hAB : IsRankOneFactorization A B u v)
    (h₀ : κ → ℝ) {x₁ x₂ : ℝ → ι → ℝ} (hx₁ : IsAdmissibleStrategy T x₁)
    (hx₂ : IsAdmissibleStrategy T x₂) (i j : ι)
    (hpre : ∀ t ∈ Ico (0 : ℝ) t₀, x₁ t = x₂ t)
    (h1a : ∀ t ∈ Ioo t₀ (t₀ + a), x₁ t = Pi.single i 1)
    (h1b : ∀ t ∈ Ioo (t₀ + a) (t₀ + a + b), x₁ t = Pi.single j 1)
    (h2b : ∀ t ∈ Ioo t₀ (t₀ + b), x₂ t = Pi.single j 1)
    (h2a : ∀ t ∈ Ioo (t₀ + b) (t₀ + a + b), x₂ t = Pi.single i 1)
    (hpost : ∀ t ∈ Ioc (t₀ + a + b) T, x₁ t = x₂ t) :
    contReward η h₀ T A B x₁ - contReward η h₀ T A B x₂ =
      ∫ s in (0 : ℝ)..a, ∫ t in (0 : ℝ)..b,
        strategicCurvature η B h₀ u v
          (cumPlay x₁ t₀ + s • Pi.single i 1 + t • Pi.single j 1) i j := by
  have hT : 0 ≤ T := by linarith
  have ht₀T : t₀ ≤ T := by linarith
  have htab0 : 0 ≤ t₀ + a + b := by linarith
  have hcum_pre : ∀ t ∈ Icc (0 : ℝ) t₀, cumPlay x₁ t = cumPlay x₂ t := by
    intro t ht
    funext k
    rw [cumPlay_apply, cumPlay_apply]
    refine intervalIntegral.integral_congr_ae ?_
    have hae : ∀ᵐ s ∂volume, s ≠ t₀ := ae_iff.2 (by simp [measure_singleton])
    filter_upwards [hae] with s hs hmem
    rw [uIoc_of_le ht.1] at hmem
    exact congrFun (hpre s ⟨hmem.1.le, lt_of_le_of_ne (hmem.2.trans ht.2) hs⟩) k
  set z₀ := cumPlay x₁ t₀
  have hz₂ : cumPlay x₂ t₀ = z₀ := (hcum_pre t₀ ⟨ht₀, le_refl t₀⟩).symm
  have hcum1_a : cumPlay x₁ (t₀ + a) = z₀ + a • Pi.single i 1 :=
    cumPlay_pure_segment hx₁ ht₀ ha (by linarith) i h1a ⟨ha, le_refl a⟩
  have hcum1_ab : cumPlay x₁ (t₀ + a + b) = z₀ + a • Pi.single i 1 + b • Pi.single j 1 := by
    rw [cumPlay_pure_segment hx₁ (by linarith) hb hsum j h1b ⟨hb, le_refl b⟩, hcum1_a]
  have hcum2_b : cumPlay x₂ (t₀ + b) = z₀ + b • Pi.single j 1 := by
    rw [cumPlay_pure_segment hx₂ ht₀ hb (by linarith) j h2b ⟨hb, le_refl b⟩, hz₂]
  have hcum2_ba : cumPlay x₂ (t₀ + a + b) = z₀ + b • Pi.single j 1 + a • Pi.single i 1 := by
    have heq : t₀ + b + a = t₀ + a + b := by ring
    have h2a' : ∀ t ∈ Ioo (t₀ + b) (t₀ + b + a), x₂ t = Pi.single i 1 := fun t ht ↦
      h2a t ⟨ht.1, heq ▸ ht.2⟩
    have h := cumPlay_pure_segment hx₂ (by linarith) ha (by linarith) i h2a' ⟨ha, le_refl a⟩
    rw [heq, hcum2_b] at h
    exact h
  have hcum_post : ∀ t ∈ Icc (t₀ + a + b) T, cumPlay x₁ t = cumPlay x₂ t := by
    intro t ht
    funext k
    have h1 := intervalIntegrable_coord_of_subset (a := 0) (b := t₀ + a + b) hx₁
      ⟨le_refl 0, hT⟩ ⟨htab0, hsum⟩ k
    have h2 := intervalIntegrable_coord_of_subset (a := t₀ + a + b) (b := t) hx₁
      ⟨htab0, hsum⟩ ⟨by linarith [ht.1], ht.2⟩ k
    have h1' := intervalIntegrable_coord_of_subset (a := 0) (b := t₀ + a + b) hx₂
      ⟨le_refl 0, hT⟩ ⟨htab0, hsum⟩ k
    have h2' := intervalIntegrable_coord_of_subset (a := t₀ + a + b) (b := t) hx₂
      ⟨htab0, hsum⟩ ⟨by linarith [ht.1], ht.2⟩ k
    have hs1 : cumPlay x₁ t k = cumPlay x₁ (t₀ + a + b) k + ∫ r in (t₀ + a + b)..t, x₁ r k := by
      simp only [cumPlay_apply]; rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
    have hs2 : cumPlay x₂ t k = cumPlay x₂ (t₀ + a + b) k + ∫ r in (t₀ + a + b)..t, x₂ r k := by
      simp only [cumPlay_apply]; rw [← intervalIntegral.integral_add_adjacent_intervals h1' h2']
    have hend : cumPlay x₁ (t₀ + a + b) = cumPlay x₂ (t₀ + a + b) := by
      rw [hcum1_ab, hcum2_ba]; abel
    have hint : ∫ r in (t₀ + a + b)..t, x₁ r k = ∫ r in (t₀ + a + b)..t, x₂ r k := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with r hmem
      rw [uIoc_of_le ht.1] at hmem
      exact congrFun (hpost r ⟨hmem.1, hmem.2.trans ht.2⟩) k
    rw [hs1, hs2, hend, hint]
  set f₁ := fun t ↦ (x₁ t) ⬝ᵥ (A *ᵥ learnerStrategy η B h₀ x₁ t)
  set f₂ := fun t ↦ (x₂ t) ⬝ᵥ (A *ᵥ learnerStrategy η B h₀ x₂ t)
  have hint1 (p q : ℝ) (hp : p ∈ Icc (0 : ℝ) T) (hq : q ∈ Icc (0 : ℝ) T) :
      IntervalIntegrable f₁ volume p q :=
    intervalIntegrable_payoff_of_subset η A B h₀ hx₁ hp hq
  have hint2 (p q : ℝ) (hp : p ∈ Icc (0 : ℝ) T) (hq : q ∈ Icc (0 : ℝ) T) :
      IntervalIntegrable f₂ volume p q :=
    intervalIntegrable_payoff_of_subset η A B h₀ hx₂ hp hq
  have hsplit1 : contReward η h₀ T A B x₁ =
      (∫ t in (0 : ℝ)..t₀, f₁ t) +
      ((∫ t in t₀..(t₀ + a), f₁ t) + (∫ t in (t₀ + a)..(t₀ + a + b), f₁ t)) +
      (∫ t in (t₀ + a + b)..T, f₁ t) := by
    rw [contReward_eq]
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hint1 0 t₀ ⟨le_refl 0, hT⟩ ⟨ht₀, ht₀T⟩)
      (hint1 t₀ (t₀ + a) ⟨ht₀, ht₀T⟩ ⟨by linarith, by linarith⟩)
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hint1 0 (t₀ + a) ⟨le_refl 0, hT⟩ ⟨by linarith, by linarith⟩)
      (hint1 (t₀ + a) (t₀ + a + b) ⟨by linarith, by linarith⟩ ⟨htab0, hsum⟩)
    have h3 := intervalIntegral.integral_add_adjacent_intervals
      (hint1 0 (t₀ + a + b) ⟨le_refl 0, hT⟩ ⟨htab0, hsum⟩)
      (hint1 (t₀ + a + b) T ⟨htab0, hsum⟩ ⟨hT, le_refl T⟩)
    linarith
  have hsplit2 : contReward η h₀ T A B x₂ =
      (∫ t in (0 : ℝ)..t₀, f₂ t) +
      ((∫ t in t₀..(t₀ + b), f₂ t) + (∫ t in (t₀ + b)..(t₀ + a + b), f₂ t)) +
      (∫ t in (t₀ + a + b)..T, f₂ t) := by
    rw [contReward_eq]
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hint2 0 t₀ ⟨le_refl 0, hT⟩ ⟨ht₀, ht₀T⟩)
      (hint2 t₀ (t₀ + b) ⟨ht₀, ht₀T⟩ ⟨by linarith, by linarith⟩)
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hint2 0 (t₀ + b) ⟨le_refl 0, hT⟩ ⟨by linarith, by linarith⟩)
      (hint2 (t₀ + b) (t₀ + a + b) ⟨by linarith, by linarith⟩ ⟨htab0, hsum⟩)
    have h3 := intervalIntegral.integral_add_adjacent_intervals
      (hint2 0 (t₀ + a + b) ⟨le_refl 0, hT⟩ ⟨htab0, hsum⟩)
      (hint2 (t₀ + a + b) T ⟨htab0, hsum⟩ ⟨hT, le_refl T⟩)
    linarith
  have hpre_eq : ∫ t in (0 : ℝ)..t₀, f₁ t = ∫ t in (0 : ℝ)..t₀, f₂ t := by
    refine intervalIntegral.integral_congr_ae ?_
    have hae : ∀ᵐ t ∂volume, t ≠ t₀ := ae_iff.2 (by simp [measure_singleton])
    filter_upwards [hae] with t ht hmem
    rw [uIoc_of_le ht₀] at hmem
    simp only [f₁, f₂, learnerStrategy_eq_stateStrategy,
      hpre t ⟨hmem.1.le, lt_of_le_of_ne hmem.2 ht⟩, hcum_pre t ⟨hmem.1.le, hmem.2⟩]
  have hpost_eq : ∫ t in (t₀ + a + b)..T, f₁ t = ∫ t in (t₀ + a + b)..T, f₂ t := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with t hmem
    rw [uIoc_of_le hsum] at hmem
    simp only [f₁, f₂, learnerStrategy_eq_stateStrategy,
      hpost t ⟨hmem.1, hmem.2⟩, hcum_post t ⟨hmem.1.le, hmem.2⟩]
  have hblk1a : ∫ t in t₀..(t₀ + a), f₁ t = pureBlockReward η A B h₀ z₀ i a :=
    integral_pure_segment η A B h₀ hx₁ ht₀ ha (by linarith) i h1a
  have hblk1b : ∫ t in (t₀ + a)..(t₀ + a + b), f₁ t =
      pureBlockReward η A B h₀ (z₀ + a • Pi.single i 1) j b := by
    rw [integral_pure_segment η A B h₀ hx₁ (by linarith) hb hsum j h1b, hcum1_a]
  have hblk2b : ∫ t in t₀..(t₀ + b), f₂ t = pureBlockReward η A B h₀ z₀ j b := by
    rw [integral_pure_segment η A B h₀ hx₂ ht₀ hb (by linarith) j h2b, hz₂]
  have hblk2a : ∫ t in (t₀ + b)..(t₀ + a + b), f₂ t =
      pureBlockReward η A B h₀ (z₀ + b • Pi.single j 1) i a := by
    have heq : t₀ + b + a = t₀ + a + b := by ring
    have h2a' : ∀ t ∈ Ioo (t₀ + b) (t₀ + b + a), x₂ t = Pi.single i 1 := fun t ht ↦
      h2a t ⟨ht.1, heq ▸ ht.2⟩
    have h := integral_pure_segment η A B h₀ hx₂ (by linarith) ha (by linarith) i h2a'
    rw [heq, hcum2_b] at h
    exact h
  rw [hsplit1, hsplit2, hpre_eq, hpost_eq, hblk1a, hblk1b, hblk2b, hblk2a]
  have hdiff :
      ((∫ t in (0 : ℝ)..t₀, f₂ t) +
          (pureBlockReward η A B h₀ z₀ i a +
            pureBlockReward η A B h₀ (z₀ + a • Pi.single i 1) j b) +
          ∫ t in (t₀ + a + b)..T, f₂ t) -
      ((∫ t in (0 : ℝ)..t₀, f₂ t) +
          (pureBlockReward η A B h₀ z₀ j b +
            pureBlockReward η A B h₀ (z₀ + b • Pi.single j 1) i a) +
          ∫ t in (t₀ + a + b)..T, f₂ t) =
      swapDiff η A B h₀ z₀ i j a b := by
    rw [swapDiff_eq]; ring
  rw [hdiff]
  exact adjacent_swap_identity hη hAB h₀ z₀ i j ha hb

end AdjacentSwap

end Papers.arxiv_2608_18067
