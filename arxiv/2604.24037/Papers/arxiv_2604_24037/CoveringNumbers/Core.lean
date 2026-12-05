module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Shu, Junxiong Jia, Deyu Meng, Zongben
   Xu, "A Limit Theory of Foundation Models: A Mathematical Approach to Understanding Emergent
   Intelligence and Scaling Laws", arXiv:2604.24037 (v1), https://arxiv.org/abs/2604.24037.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Papers.arxiv_2604_24037.Defs

import PaperLib.Probability.GenericChaining.DualSudakov
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Linear $(2,1)$ Covering Bounds and General Foundation Model Covering Theorems

This module provides matrix $(2,1)$ and spectral norm primitives, batch activations with
$\|Z^\top\|_{2,\infty}$ norm, the unconditional $(2,1)$-norm linear covering bound via dual
Sudakov minoration, recurrent layer stability, exact Hölder/Lagrangian radius allocation, and
finite-depth and infinite-depth foundation model covering theorems in Lean with standard Lean
axioms.

## Main declarations

- `Papers.«arxiv-2604.24037».BatchAct`, `Papers.«arxiv-2604.24037».matrixTwoOneNorm`,
  `Papers.«arxiv-2604.24037».matrixSpectralNorm`, `Papers.«arxiv-2604.24037».mulRightAct`,
  `Papers.«arxiv-2604.24037».batchElemAct`: batch activation and matrix norm primitives.
- `Papers.«arxiv-2604.24037».exists_linear_twoOneNorm_external_cover`,
  `Papers.«arxiv-2604.24037».exists_linear_twoOneNorm_cover`,
  `Papers.«arxiv-2604.24037».exists_batch_linear_twoOneNorm_cover`:
  unconditional $(2,1)$-norm linear predictor covering bounds via dual Sudakov minoration.
- `Papers.«arxiv-2604.24037».LayerStability`,
  `Papers.«arxiv-2604.24037».cubed_sum_rpow_le_mul_sum_sq_div`,
  `Papers.«arxiv-2604.24037».lagrangian_optimal_allocation`,
  `Papers.«arxiv-2604.24037».exists_step_tree_cover`,
  `Papers.«arxiv-2604.24037».foundation_model_finite_depth_covering`,
  `Papers.«arxiv-2604.24037».foundation_model_limit_covering`,
  `Papers.«arxiv-2604.24037».foundation_model_union_covering`:
  recurrent stability, Hölder/Lagrangian allocation, and foundation model covering theorems.

## Source correspondence

- Appendix C.2.2 (`LLMlimit.tex`, lines 3633–3845):
  `\label{stability-ScalingLawOfDataSize}`, `\label{stabilityW-ScalingLawOfDataSize}`,
  `\label{stabilityZ-ScalingLawOfDataSize}`, `\label{theorem-coveringNumber}`,
  `\label{iterativeFormula-Step1}`, `\label{cover-estimate-Pk}`, `\label{optim-coverNumber}`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Real Set
open scoped BigOperators Matrix NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2604_24037

/-! ### 1. Matrix Norms, Batch Activations, and Linear $(2,1)$ Covering Bound -/

/-- Batch activation matrix of `s` rows in `EuclideanSpace ℝ (Fin n)` with norm
$\|Z^\top\|_{2,\infty}$. -/
abbrev BatchAct (s n : ℕ) : Type := Fin s → EuclideanSpace ℝ (Fin n)

/-- Matrix $(2,1)$ norm $\|W\|_{2,1} = \sum_{j=1}^m \|W_{\cdot, j}\|_2$. -/
def matrixTwoOneNorm {n m : ℕ} (W : Matrix (Fin n) (Fin m) ℝ) : ℝ :=
  ∑ j : Fin m, ‖WithLp.toLp 2 (fun i : Fin n ↦ W i j)‖

theorem matrixTwoOneNorm_def {n m : ℕ} (W : Matrix (Fin n) (Fin m) ℝ) :
    matrixTwoOneNorm W = ∑ j : Fin m, ‖WithLp.toLp 2 (fun i : Fin n ↦ W i j)‖ := rfl

theorem matrixTwoOneNorm_nonneg {n m : ℕ} (W : Matrix (Fin n) (Fin m) ℝ) :
    0 ≤ matrixTwoOneNorm W := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

@[simp, grind =]
theorem matrixTwoOneNorm_zero {n m : ℕ} : matrixTwoOneNorm (0 : Matrix (Fin n) (Fin m) ℝ) = 0 := by
  change ∑ _ : Fin m, ‖(0 : EuclideanSpace ℝ (Fin n))‖ = 0; simp

@[simp, grind =]
theorem matrixTwoOneNorm_neg {n m : ℕ} (W : Matrix (Fin n) (Fin m) ℝ) :
    matrixTwoOneNorm (-W) = matrixTwoOneNorm W := by
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change ‖-WithLp.toLp 2 (fun i : Fin n ↦ W i j)‖ = _; exact norm_neg _

/-- Euclidean operator (spectral) norm $\|W\|_2$ of an $n \times m$ real matrix. -/
def matrixSpectralNorm {n m : ℕ} (W : Matrix (Fin n) (Fin m) ℝ) : ℝ :=
  ‖(Matrix.toEuclideanLin W).toContinuousLinearMap‖

theorem matrixSpectralNorm_def {n m : ℕ} (W : Matrix (Fin n) (Fin m) ℝ) :
    matrixSpectralNorm W = ‖(Matrix.toEuclideanLin W).toContinuousLinearMap‖ := rfl

theorem matrixSpectralNorm_nonneg {n m : ℕ} (W : Matrix (Fin n) (Fin m) ℝ) :
    0 ≤ matrixSpectralNorm W := norm_nonneg _

@[simp, grind =]
theorem matrixSpectralNorm_zero {n m : ℕ} :
    matrixSpectralNorm (0 : Matrix (Fin n) (Fin m) ℝ) = 0 := by simp [matrixSpectralNorm]

section SpectralL2Op
open scoped Matrix.Norms.L2Operator

@[simp, grind =]
theorem matrixSpectralNorm_transpose {n m : ℕ} (W : Matrix (Fin n) (Fin m) ℝ) :
    matrixSpectralNorm Wᵀ = matrixSpectralNorm W := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_def,
    matrixSpectralNorm] using Matrix.l2_opNorm_conjTranspose W

theorem norm_toLp_mulVec_le_spectralNorm {n m : ℕ} (W : Matrix (Fin n) (Fin m) ℝ)
    (v : EuclideanSpace ℝ (Fin m)) :
    ‖WithLp.toLp 2 (W.mulVec v.ofLp)‖ ≤ matrixSpectralNorm W * ‖v‖ := by
  simpa [Matrix.l2_opNorm_def, matrixSpectralNorm] using Matrix.l2_opNorm_mulVec W v

end SpectralL2Op

private lemma sum_sq_le_sq_sum_of_nonneg {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) : ∑ i ∈ s, (f i) ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha0 := hf a (Finset.mem_insert_self a s)
    have hs0 := Finset.sum_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hih := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha]; nlinarith

/-- Cauchy–Schwarz bound $\|W^\top v\|_2 \le \|W\|_{2,1} \|v\|_2$. -/
theorem norm_transpose_mulVec_le_twoOneNorm {n m : ℕ} (W : Matrix (Fin n) (Fin m) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    ‖WithLp.toLp 2 (Wᵀ.mulVec v.ofLp)‖ ≤ matrixTwoOneNorm W * ‖v‖ := by
  let col : Fin m → EuclideanSpace ℝ (Fin n) := fun j ↦ WithLp.toLp 2 (fun i ↦ W i j)
  have hinner : ∀ j : Fin m, (Wᵀ.mulVec v.ofLp) j = ⟪col j, v⟫ := fun j ↦ by
    simp [col, Matrix.mulVec, dotProduct, PiLp.inner_apply, mul_comm]
  have hsq : ‖WithLp.toLp 2 (Wᵀ.mulVec v.ofLp)‖ ^ 2 ≤ (matrixTwoOneNorm W * ‖v‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ j : Fin m, ‖(Wᵀ.mulVec v.ofLp) j‖ ^ 2
        = ∑ j : Fin m, |⟪col j, v⟫| ^ 2 :=
          Finset.sum_congr rfl fun j _ ↦ by rw [hinner j, Real.norm_eq_abs]
      _ ≤ (∑ j : Fin m, |⟪col j, v⟫|) ^ 2 :=
          sum_sq_le_sq_sum_of_nonneg Finset.univ fun _ _ ↦ abs_nonneg _
      _ ≤ (∑ j : Fin m, ‖col j‖ * ‖v‖) ^ 2 := by
          gcongr with j; exact abs_real_inner_le_norm (col j) v
      _ = (matrixTwoOneNorm W * ‖v‖) ^ 2 := by rw [← Finset.sum_mul, matrixTwoOneNorm]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (matrixTwoOneNorm_nonneg W) (norm_nonneg v))).mp hsq

/-- Spectral norm vs. $(2,1)$ norm: $\|W\|_2 \le \|W\|_{2,1}$. -/
theorem matrixSpectralNorm_le_twoOneNorm {n m : ℕ} (W : Matrix (Fin n) (Fin m) ℝ) :
    matrixSpectralNorm W ≤ matrixTwoOneNorm W := by
  rw [← matrixSpectralNorm_transpose]
  exact ContinuousLinearMap.opNorm_le_bound _ (matrixTwoOneNorm_nonneg W)
    (norm_transpose_mulVec_le_twoOneNorm W)

/-- Right multiplication $Z W$ sending row $Z_i$ to $W^\top Z_i$. -/
def mulRightAct {s n m : ℕ} (Z : BatchAct s n) (W : Matrix (Fin n) (Fin m) ℝ) : BatchAct s m :=
  fun i ↦ WithLp.toLp 2 (Wᵀ.mulVec (Z i).ofLp)

theorem mulRightAct_def {s n m : ℕ} (Z : BatchAct s n) (W : Matrix (Fin n) (Fin m) ℝ) :
    mulRightAct Z W = fun i ↦ WithLp.toLp 2 (Wᵀ.mulVec (Z i).ofLp) := rfl

@[simp, grind =]
theorem mulRightAct_apply {s n m : ℕ} (Z : BatchAct s n) (W : Matrix (Fin n) (Fin m) ℝ)
    (i : Fin s) : mulRightAct Z W i = WithLp.toLp 2 (Wᵀ.mulVec (Z i).ofLp) := rfl

@[simp, grind =]
theorem mulRightAct_zero_right {s n m : ℕ} (Z : BatchAct s n) :
    mulRightAct Z (0 : Matrix (Fin n) (Fin m) ℝ) = 0 := by ext i j; simp [mulRightAct]

@[simp, grind =]
theorem mulRightAct_zero_left {s n m : ℕ} (W : Matrix (Fin n) (Fin m) ℝ) :
    mulRightAct (0 : BatchAct s n) W = 0 := by ext i j; simp [mulRightAct]

theorem mulRightAct_sub_left {s n m : ℕ} (Z₁ Z₂ : BatchAct s n) (W : Matrix (Fin n) (Fin m) ℝ) :
    mulRightAct (Z₁ - Z₂) W = mulRightAct Z₁ W - mulRightAct Z₂ W := by
  ext i j; simp [mulRightAct, Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib]

theorem mulRightAct_sub_right {s n m : ℕ} (Z : BatchAct s n) (W₁ W₂ : Matrix (Fin n) (Fin m) ℝ) :
    mulRightAct Z (W₁ - W₂) = mulRightAct Z W₁ - mulRightAct Z W₂ := by
  ext i j; simp [mulRightAct, Matrix.mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib]

theorem norm_mulRightAct_le_spectralNorm {s n m : ℕ} (Z : BatchAct s n)
    (W : Matrix (Fin n) (Fin m) ℝ) : ‖mulRightAct Z W‖ ≤ matrixSpectralNorm W * ‖Z‖ := by
  rw [← matrixSpectralNorm_transpose]
  exact (pi_norm_le_iff_of_nonneg (mul_nonneg (matrixSpectralNorm_nonneg _) (norm_nonneg _))).mpr
    fun i ↦ (norm_toLp_mulVec_le_spectralNorm Wᵀ (Z i)).trans
      (mul_le_mul_of_nonneg_left (norm_le_pi_norm Z i) (matrixSpectralNorm_nonneg _))

theorem norm_mulRightAct_le_twoOneNorm {s n m : ℕ} (Z : BatchAct s n)
    (W : Matrix (Fin n) (Fin m) ℝ) : ‖mulRightAct Z W‖ ≤ matrixTwoOneNorm W * ‖Z‖ :=
  (norm_mulRightAct_le_spectralNorm Z W).trans
    (mul_le_mul_of_nonneg_right (matrixSpectralNorm_le_twoOneNorm W) (norm_nonneg Z))

/-- Coordinate-wise scalar activation $\sigma : \mathbb{R} \to \mathbb{R}$ on `BatchAct s n`. -/
def batchElemAct {s n : ℕ} (σ : ℝ → ℝ) (Z : BatchAct s n) : BatchAct s n :=
  fun i ↦ elemAct σ (Z i)

theorem batchElemAct_def {s n : ℕ} (σ : ℝ → ℝ) (Z : BatchAct s n) :
    batchElemAct σ Z = fun i ↦ elemAct σ (Z i) := rfl

@[simp, grind =]
theorem batchElemAct_apply {s n : ℕ} (σ : ℝ → ℝ) (Z : BatchAct s n) (i : Fin s) (j : Fin n) :
    (batchElemAct σ Z i).ofLp j = σ ((Z i).ofLp j) := rfl

@[simp, grind =]
theorem batchElemAct_zero {s n : ℕ} {σ : ℝ → ℝ} (h0 : σ 0 = 0) :
    batchElemAct σ (0 : BatchAct s n) = 0 := by ext i j; simp [batchElemAct, h0]

theorem norm_batchElemAct_sub_le {s n : ℕ} {σ : ℝ → ℝ} {L : ℝ≥0} (hL : LipschitzWith L σ)
    (Z₁ Z₂ : BatchAct s n) : ‖batchElemAct σ Z₁ - batchElemAct σ Z₂‖ ≤ (L : ℝ) * ‖Z₁ - Z₂‖ :=
  (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ by
    have hrow : ‖elemAct σ (Z₁ i) - elemAct σ (Z₂ i)‖ ≤ (L : ℝ) * ‖Z₁ i - Z₂ i‖ := by
      simpa [dist_eq_norm] using (lipschitzWith_elemAct (n := n) hL).dist_le_mul (Z₁ i) (Z₂ i)
    exact hrow.trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm (Z₁ - Z₂) i) L.coe_nonneg)

theorem norm_batchElemAct_le {s n : ℕ} {σ : ℝ → ℝ} {L : ℝ≥0} (hL : LipschitzWith L σ) (h0 : σ 0 = 0)
    (Z : BatchAct s n) : ‖batchElemAct σ Z‖ ≤ (L : ℝ) * ‖Z‖ := by
  have hz : batchElemAct σ (0 : BatchAct s n) = 0 := by ext i j; simp [batchElemAct, h0]
  simpa [hz] using norm_batchElemAct_sub_le hL Z 0

private lemma exists_internal_net_of_half {α ι Y : Type*} [SeminormedAddCommGroup Y]
    {S : Set α} (hS : S.Nonempty) (eval : α → ι → Y) {ε : ℝ} {C : Finset α}
    (hC : ∀ x ∈ S, ∃ c ∈ C, ∀ i : ι, ‖eval x i - eval c i‖ ≤ ε / 2) :
    ∃ C' : Finset α, C'.Nonempty ∧ C'.card ≤ C.card ∧ (∀ y ∈ C', y ∈ S) ∧
      ∀ x ∈ S, ∃ y ∈ C', ∀ i : ι, ‖eval x i - eval y i‖ ≤ ε := by
  classical
  let hit : α → Prop := fun c ↦ ∃ x ∈ S, ∀ i : ι, ‖eval x i - eval c i‖ ≤ ε / 2
  obtain ⟨x₀, hx₀⟩ := hS; obtain ⟨c₀, hc₀C, hc₀⟩ := hC x₀ hx₀
  let rep : α → α := fun c ↦ if h : hit c then Classical.choose h else x₀
  let C' : Finset α := (C.filter hit).image rep
  refine ⟨C', ⟨rep c₀, Finset.mem_image_of_mem rep (Finset.mem_filter.mpr ⟨hc₀C, x₀, hx₀, hc₀⟩)⟩,
    Finset.card_image_le.trans (Finset.card_filter_le _ _), fun y hy ↦ ?_, fun x hx ↦ ?_⟩
  · rcases Finset.mem_image.mp hy with ⟨c, hc, rfl⟩
    have hh : hit c := (Finset.mem_filter.mp hc).2
    simpa [rep, hh] using (Classical.choose_spec hh).1
  · obtain ⟨c, hcC, hxc⟩ := hC x hx; have hh : hit c := ⟨x, hx, hxc⟩
    refine ⟨rep c, Finset.mem_image_of_mem rep (Finset.mem_filter.mpr ⟨hcC, hh⟩), fun i ↦ ?_⟩
    have hrep : ‖eval (rep c) i - eval c i‖ ≤ ε / 2 := by
      simpa [rep, hh] using (Classical.choose_spec hh).2 i
    have htri : ‖eval x i - eval (rep c) i‖ ≤
        ‖eval x i - eval c i‖ + ‖eval (rep c) i - eval c i‖ := by
      simpa [sub_sub_sub_cancel_right] using
        norm_sub_le (eval x i - eval c i) (eval (rep c) i - eval c i)
    linarith [hxc i]

private def countOpt {m K : ℕ} (f : Fin K → Option (Fin m)) (c : Fin m) : ℕ :=
  ∑ i : Fin K, if f i = some c then 1 else 0

private lemma exists_countOpt_eq {m : ℕ} :
    ∀ {K : ℕ} (k : Fin m → ℕ), ∑ c : Fin m, k c ≤ K → ∃ f : Fin K → Option (Fin m), countOpt f = k
  | 0, k, hk => ⟨Fin.elim0, funext fun c ↦ (Nat.eq_zero_of_le_zero
      ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ c)).trans hk)).symm⟩
  | K + 1, k, hk => by
    classical
    by_cases hall : ∀ c : Fin m, k c = 0
    · exact ⟨fun _ ↦ none, funext fun c ↦ by simp [countOpt, hall c]⟩
    · push Not at hall; obtain ⟨c₀, hc₀⟩ := hall
      let k' : Fin m → ℕ := Function.update k c₀ (k c₀ - 1)
      have hsum' : ∑ c : Fin m, k' c ≤ K := by
        have hsplit : ∑ c : Fin m, k c = (∑ c : Fin m, k' c) + 1 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c₀),
            ← Finset.add_sum_erase _ _ (Finset.mem_univ c₀)]
          have her : ∑ x ∈ Finset.univ.erase c₀, k' x = ∑ x ∈ Finset.univ.erase c₀, k x :=
            Finset.sum_congr rfl fun x hx ↦ Function.update_of_ne (Finset.ne_of_mem_erase hx) _ _
          have hself : k' c₀ = k c₀ - 1 := Function.update_self c₀ (k c₀ - 1) k
          rw [her, hself]; omega
        omega
      obtain ⟨f', hf'⟩ := exists_countOpt_eq k' hsum'
      refine ⟨Fin.cases (some c₀) f', funext fun c ↦ ?_⟩
      have hstep : countOpt (Fin.cases (some c₀) f') c =
          (if c = c₀ then 1 else 0) + countOpt f' c := by
        simp only [countOpt, Fin.sum_univ_succ, Fin.cases_zero, Fin.cases_succ, Option.some.injEq,
          eq_comm]
      rw [hstep, hf']
      by_cases hcc : c = c₀
      · subst hcc; simp [k']; omega
      · simp [k', hcc]

private def bucketTuples (m K : ℕ) : Finset (Fin m → ℕ) :=
  (Fintype.piFinset fun _ : Fin m ↦ Finset.range (K + 1)).filter fun k ↦ ∑ c, k c ≤ K

private lemma mem_bucketTuples_iff {m K : ℕ} {k : Fin m → ℕ} :
    k ∈ bucketTuples m K ↔ ∑ c : Fin m, k c ≤ K := by
  simp only [bucketTuples, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun c ↦ Nat.lt_succ_of_le
    ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ c)).trans h), h⟩⟩

private lemma card_bucketTuples_le_pow (m K : ℕ) : (bucketTuples m K).card ≤ (m + 1) ^ K := by
  classical
  have hsub : bucketTuples m K ⊆ Finset.univ.image countOpt := fun k hk ↦ by
    obtain ⟨f, rfl⟩ := exists_countOpt_eq k (mem_bucketTuples_iff.mp hk)
    exact Finset.mem_image_of_mem _ (Finset.mem_univ f)
  exact (Finset.card_le_card hsub).trans
    (Finset.card_image_le.trans_eq (by simp [Fintype.card_option]))

private lemma prod_ite_zero_one_two_le_two_pow {m K : ℕ} {k : Fin m → ℕ}
    (hk : ∑ c : Fin m, k c ≤ K) :
    (∏ c : Fin m, if k c = 0 then (1 : ℝ) else 2) ≤ (2 : ℝ) ^ K := by
  have hind : ∑ c : Fin m, (if k c = 0 then 0 else 1) ≤ K :=
    (Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> omega).trans hk
  calc (∏ c : Fin m, if k c = 0 then (1 : ℝ) else 2)
      = ∏ c : Fin m, (2 : ℝ) ^ (if k c = 0 then 0 else 1) :=
        Finset.prod_congr rfl fun _ _ ↦ by split_ifs <;> norm_num
    _ = (2 : ℝ) ^ (∑ c : Fin m, if k c = 0 then 0 else 1) := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ (2 : ℝ) ^ K := pow_le_pow_right₀ (by norm_num) hind

private def maxAbsInnerSeminorm {n M : ℕ} (hM : 0 < M)
    (v : Fin M → EuclideanSpace ℝ (Fin n)) : Seminorm ℝ (EuclideanSpace ℝ (Fin n)) where
  toFun u := (Finset.univ : Finset (Fin M)).sup' ⟨⟨0, hM⟩, Finset.mem_univ _⟩ fun r ↦ |⟪v r, u⟫|
  map_zero' := le_antisymm (Finset.sup'_le _ _ fun _ _ ↦ by simp)
    (by
      have h0 := Finset.le_sup' (f := fun r : Fin M ↦ |⟪v r, (0 : EuclideanSpace ℝ (Fin n))⟫|)
        (Finset.mem_univ ⟨0, hM⟩)
      simpa using h0)
  add_le' u₁ u₂ := Finset.sup'_le _ _ fun r _ ↦ by
    calc |⟪v r, u₁ + u₂⟫| = |⟪v r, u₁⟫ + ⟪v r, u₂⟫| := by rw [inner_add_right]
      _ ≤ |⟪v r, u₁⟫| + |⟪v r, u₂⟫| := abs_add_le _ _
      _ ≤ _ := add_le_add (Finset.le_sup' (fun i ↦ |⟪v i, u₁⟫|) (Finset.mem_univ r))
          (Finset.le_sup' (fun i ↦ |⟪v i, u₂⟫|) (Finset.mem_univ r))
  neg' _ := by simp [inner_neg_right]
  smul' c u := by
    simp only [Real.norm_eq_abs, inner_smul_right, abs_mul]
    rcases eq_or_ne c 0 with rfl | hc
    · simp only [abs_zero, zero_mul]
      exact le_antisymm (Finset.sup'_le _ _ fun _ _ ↦ le_rfl)
        (Finset.le_sup' (fun _ : Fin M ↦ (0 : ℝ)) (Finset.mem_univ ⟨0, hM⟩))
    · have hpos : 0 < |c| := abs_pos.mpr hc
      refine le_antisymm (Finset.sup'_le _ _ fun r _ ↦ mul_le_mul_of_nonneg_left
        (Finset.le_sup' (fun i ↦ |⟪v i, u⟫|) (Finset.mem_univ r)) hpos.le) ?_
      rw [← le_div_iff₀' hpos]
      exact Finset.sup'_le _ _ fun r _ ↦ (le_div_iff₀' hpos).mpr
        (Finset.le_sup' (fun i ↦ |c| * |⟪v i, u⟫|) (Finset.mem_univ r))

private def colsToMatrix {n m : ℕ} (cols : Fin m → EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin m) ℝ := Matrix.of fun i j ↦ (cols j).ofLp i

/-- Non-negativity of $\log(2(m+1)M)$ whenever $M > 0$. -/
theorem log_two_add_one_mul_nonneg (m M : ℕ) (hM : 0 < M) :
    0 ≤ Real.log (2 * ((m : ℝ) + 1) * (M : ℝ)) :=
  Real.log_nonneg (by
    have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith)

/-- **External $(2,1)$-norm linear predictor covering bound.** -/
theorem exists_linear_twoOneNorm_external_cover {n m M : ℕ} (hM : 0 < M)
    (v : Fin M → EuclideanSpace ℝ (Fin n)) {B_Z B_W ε : ℝ} (hBZ : 0 ≤ B_Z) (hBW : 0 ≤ B_W)
    (hv : ∀ r : Fin M, ‖v r‖ ≤ B_Z) (hε : 0 < ε) :
    ∃ Ŵs : Finset (Matrix (Fin n) (Fin m) ℝ),
      Ŵs.Nonempty ∧ (∀ Ŵ ∈ Ŵs, matrixTwoOneNorm Ŵ ≤ 2 * B_W) ∧
      (∀ W : Matrix (Fin n) (Fin m) ℝ, matrixTwoOneNorm W ≤ B_W →
        ∃ Ŵ ∈ Ŵs, ∀ r : Fin M, ‖WithLp.toLp 2 ((W - Ŵ)ᵀ.mulVec (v r).ofLp)‖ ≤ ε) ∧
      Real.log (Ŵs.card : ℝ) ≤
        96 * (B_Z * B_W / ε) ^ 2 * Real.log (2 * ((m : ℝ) + 1) * (M : ℝ)) := by
  classical
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hlog_nn := log_two_add_one_mul_nonneg m M hM
  by_cases hsmall : B_Z * B_W ≤ ε
  · refine ⟨{0}, Finset.singleton_nonempty 0, fun Ŵ hŴ ↦ ?_,
      fun W hW ↦ ⟨0, Finset.mem_singleton_self 0, fun r ↦ ?_⟩, ?_⟩
    · rw [Finset.mem_singleton.mp hŴ, matrixTwoOneNorm_zero]; positivity
    · rw [sub_zero]; exact (norm_transpose_mulVec_le_twoOneNorm W (v r)).trans
        ((mul_le_mul hW (hv r) (norm_nonneg _) hBW).trans (by linarith))
    · simp only [Finset.card_singleton, Nat.cast_one, Real.log_one]; positivity
  push Not at hsmall
  have hBZ_pos : 0 < B_Z := lt_of_le_of_ne hBZ fun h ↦ by subst h; linarith
  have hBW_pos : 0 < B_W := lt_of_le_of_ne hBW fun h ↦ by subst h; linarith
  set x : ℝ := (B_Z * B_W / ε) ^ 2
  have hx_gt_one : 1 < x := by
    have hgt : 1 < B_Z * B_W / ε := (one_lt_div hε).mpr hsmall; dsimp only [x]; nlinarith
  set K : ℕ := Nat.ceil (4 * x)
  have h4x_le_K : 4 * x ≤ (K : ℝ) := Nat.le_ceil (4 * x)
  have hK_pos_real : (0 : ℝ) < K := by linarith
  have hK_le_5x : (K : ℝ) ≤ 5 * x := by
    linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ 4 * x)]
  let q := maxAbsInnerSeminorm hM v
  have hμq : ∫ g, q g ∂ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n)) ≤
      Real.sqrt (2 * Real.log (2 * (M : ℝ))) * B_Z := by
    have hraw := ProbabilityTheory.integral_sup'_abs_inner_indexed_le
      ⟨⟨0, hM⟩, Finset.mem_univ _⟩ v (fun r _ ↦ hv r)
    exact hraw.trans_eq (by simp)
  have hμq_nn : 0 ≤ ∫ g, q g ∂ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n)) :=
    integral_nonneg fun g ↦ apply_nonneg q g
  let δ : ℕ → ℝ := fun k ↦ Real.sqrt 3 * ε * Real.sqrt (K : ℝ) / (8 * B_W * Real.sqrt (k : ℝ))
  have hδ_pos : ∀ {k : ℕ}, 1 ≤ k → 0 < δ k := fun {k} hk ↦ by
    have : (0 : ℝ) < k := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
    dsimp only [δ]; positivity
  let R : ℕ → ℝ := fun k ↦ 2 * (k : ℝ) * B_W / (K : ℝ)
  let colNet : ℕ → Finset (EuclideanSpace ℝ (Fin n)) := fun k ↦
    if hk : 1 ≤ k then
      (Classical.choose
        (ProbabilityTheory.dual_sudakov_exists_finset_cover_of_pos q (hδ_pos hk))).image (R k • ·)
    else {0}
  have hcolNet_zero : colNet 0 = {0} := by simp [colNet]
  have hcolNet_norm : ∀ (k : ℕ) (w : EuclideanSpace ℝ (Fin n)), w ∈ colNet k → ‖w‖ ≤ R k := by
    intro k w hw
    by_cases hk : 1 ≤ k
    · simp only [colNet, hk, dite_true, Finset.mem_image] at hw; obtain ⟨u, hu, rfl⟩ := hw
      have hRk : 0 ≤ R k := by dsimp only [R]; positivity
      rw [norm_smul, Real.norm_of_nonneg hRk]
      exact (mul_le_mul_of_nonneg_left ((Classical.choose_spec
        (ProbabilityTheory.dual_sudakov_exists_finset_cover_of_pos q (hδ_pos hk))).2.1 u hu)
        hRk).trans_eq (mul_one _)
    · have hk0 : k = 0 := by omega
      subst hk0; rw [hcolNet_zero, Finset.mem_singleton] at hw; subst hw; simp [R]
  set C_exp : ℝ := 256 / 3 * x * Real.log (2 * (M : ℝ))
  have hcolNet_card : ∀ k : ℕ, ((colNet k).card : ℝ) ≤
      (if k = 0 then (1 : ℝ) else 2) * Real.exp (C_exp * ((k : ℝ) / (K : ℝ))) := fun k ↦ by
    by_cases hk : 1 ≤ k
    · have hk0 : k ≠ 0 := by omega
      have hk_pos : (0 : ℝ) < k := by exact_mod_cast (Nat.pos_of_ne_zero hk0)
      have hspec := Classical.choose_spec
        (ProbabilityTheory.dual_sudakov_exists_finset_cover_of_pos q (hδ_pos hk))
      have hcard_img : ((colNet k).card : ℝ) ≤ ((Classical.choose
          (ProbabilityTheory.dual_sudakov_exists_finset_cover_of_pos q (hδ_pos hk))).card : ℝ) := by
        simp only [colNet, hk, dite_true]; exact_mod_cast Finset.card_image_le
      simp only [hk0, ↓reduceIte]; refine hcard_img.trans (hspec.2.2.1.trans ?_)
      gcongr 2 * Real.exp ?_
      have hlog2M : 0 ≤ Real.log (2 * (M : ℝ)) := Real.log_nonneg (by linarith)
      have hdiv_le : ((∫ g, q g ∂ProbabilityTheory.stdGaussian _) / δ k) ^ 2 ≤
          (Real.sqrt (2 * Real.log (2 * (M : ℝ))) * B_Z / δ k) ^ 2 := by gcongr
      refine (mul_le_mul_of_nonneg_left hdiv_le zero_le_two).trans_eq ?_
      have hsk := Real.sq_sqrt hk_pos.le; have hsK := Real.sq_sqrt hK_pos_real.le
      have hs3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have hs2M := Real.sq_sqrt (by positivity : 0 ≤ 2 * Real.log (2 * (M : ℝ)))
      dsimp only [δ, C_exp, x]
      field_simp [hε.ne', hBW_pos.ne', hK_pos_real.ne', hk_pos.ne',
        (Real.sqrt_pos.mpr hK_pos_real).ne', (Real.sqrt_pos.mpr hk_pos).ne',
        (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne']
      rw [hs2M, hsk, hsK, hs3]; ring
    · have hk0 : k = 0 := by omega
      subst hk0; simp [hcolNet_zero]
  let matNet : (Fin m → ℕ) → Finset (Matrix (Fin n) (Fin m) ℝ) := fun k ↦
    (Fintype.piFinset fun c : Fin m ↦ colNet (k c)).image colsToMatrix
  let Ŵs : Finset (Matrix (Fin n) (Fin m) ℝ) := (bucketTuples m K).biUnion matNet
  have hzero_mem : (0 : Matrix (Fin n) (Fin m) ℝ) ∈ Ŵs := Finset.mem_biUnion.mpr
    ⟨fun _ ↦ 0, mem_bucketTuples_iff.mpr (by simp), Finset.mem_image.mpr
      ⟨fun _ ↦ 0, Fintype.mem_piFinset.mpr fun _ ↦ by simp [hcolNet_zero],
        by ext i j; simp [colsToMatrix]⟩⟩
  refine ⟨Ŵs, ⟨0, hzero_mem⟩, ?_, ?_, ?_⟩
  · intro Ŵ hŴ
    rcases Finset.mem_biUnion.mp hŴ with ⟨k, hk, hŴm⟩
    rcases Finset.mem_image.mp hŴm with ⟨cols, hcols, rfl⟩
    rw [Fintype.mem_piFinset] at hcols
    have hsum_k : (∑ c : Fin m, (k c : ℝ)) ≤ (K : ℝ) := by exact_mod_cast mem_bucketTuples_iff.mp hk
    calc matrixTwoOneNorm (colsToMatrix cols)
        = ∑ c : Fin m, ‖cols c‖ := Finset.sum_congr rfl fun _ _ ↦ rfl
      _ ≤ ∑ c : Fin m, R (k c) := Finset.sum_le_sum fun c _ ↦ hcolNet_norm (k c) (cols c) (hcols c)
      _ = 2 * B_W / (K : ℝ) * ∑ c : Fin m, (k c : ℝ) := by
          simp only [R, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ 2 * B_W := (mul_le_mul_of_nonneg_left hsum_k (by positivity)).trans_eq
          (div_mul_cancel₀ _ hK_pos_real.ne')
  · intro W hW
    let w : Fin m → EuclideanSpace ℝ (Fin n) := fun c ↦ WithLp.toLp 2 (fun i ↦ W i c)
    let k : Fin m → ℕ := fun c ↦ Nat.floor ((K : ℝ) * ‖w c‖ / B_W)
    have hk_sum_real : ∑ c : Fin m, (k c : ℝ) ≤ (K : ℝ) := by
      calc ∑ c : Fin m, (k c : ℝ)
          ≤ ∑ c : Fin m, (K : ℝ) * ‖w c‖ / B_W :=
            Finset.sum_le_sum fun _ _ ↦ Nat.floor_le (by positivity)
        _ = (K : ℝ) / B_W * matrixTwoOneNorm W := by
            simp only [matrixTwoOneNorm, w, Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ ≤ (K : ℝ) := (mul_le_mul_of_nonneg_left hW (by positivity)).trans_eq
            (div_mul_cancel₀ _ hBW_pos.ne')
    have hk_sum : ∑ c : Fin m, k c ≤ K := by exact_mod_cast hk_sum_real
    have hcol_approx : ∀ c : Fin m, ∃ wc ∈ colNet (k c), (k c = 0 → wc = 0) ∧
        (1 ≤ k c → q (w c - wc) ≤ Real.sqrt 3 / 2 * ε * Real.sqrt ((k c : ℝ) / (K : ℝ))) := by
      intro c; by_cases hkc : 1 ≤ k c
      · have hkc0 : k c ≠ 0 := by omega
        have hkc_pos : (0 : ℝ) < k c := by exact_mod_cast (Nat.pos_of_ne_zero hkc0)
        have hlt_succ : (K : ℝ) * ‖w c‖ / B_W < (k c : ℝ) + 1 := Nat.lt_floor_add_one _
        have h1_le_kc : (1 : ℝ) ≤ k c := by exact_mod_cast hkc
        have hR_pos : 0 < R (k c) := by dsimp only [R]; positivity
        have hnorm_wc : ‖w c‖ ≤ R (k c) := by
          rw [show R (k c) = 2 * (k c : ℝ) * B_W / (K : ℝ) from rfl, le_div_iff₀ hK_pos_real]
          have h1 := (div_lt_iff₀ hBW_pos).mp hlt_succ
          nlinarith
        let u : EuclideanSpace ℝ (Fin n) := (R (k c))⁻¹ • w c
        have hu_norm : ‖u‖ ≤ 1 := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR_pos.le)]
          exact (inv_mul_le_iff₀ hR_pos).mpr (by simpa using hnorm_wc)
        obtain ⟨û, hû_mem, hq_lt⟩ := (Classical.choose_spec
          (ProbabilityTheory.dual_sudakov_exists_finset_cover_of_pos q (hδ_pos hkc))).2.2.2
          u hu_norm
        refine ⟨R (k c) • û, ?_, fun h0 ↦ absurd h0 hkc0, fun _ ↦ ?_⟩
        · simp only [colNet, hkc, dite_true]; exact Finset.mem_image_of_mem _ hû_mem
        · have hw_eq : w c - R (k c) • û = R (k c) • (u - û) := by
            simp [u, smul_sub, smul_smul, hR_pos.ne']
          rw [hw_eq, map_smul_eq_mul, Real.norm_of_nonneg hR_pos.le]
          refine (mul_le_mul_of_nonneg_left hq_lt.le hR_pos.le).trans_eq ?_
          rw [Real.sqrt_div hkc_pos.le]
          have hsk := Real.sq_sqrt hkc_pos.le; have hsK := Real.sq_sqrt hK_pos_real.le
          dsimp only [R, δ]
          field_simp [hBW_pos.ne', hK_pos_real.ne',
            (Real.sqrt_pos.mpr hK_pos_real).ne', (Real.sqrt_pos.mpr hkc_pos).ne']
          nlinarith [hsk, hsK]
      · have hkc0 : k c = 0 := by omega
        exact ⟨0, by simp [hkc0, hcolNet_zero], fun _ ↦ rfl, fun _ ↦ by omega⟩
    choose cols hcols_mem hcols_zero hcols_pos using hcol_approx
    refine ⟨colsToMatrix cols, Finset.mem_biUnion.mpr ⟨k, mem_bucketTuples_iff.mpr hk_sum,
      Finset.mem_image.mpr ⟨cols, Fintype.mem_piFinset.mpr hcols_mem, rfl⟩⟩, fun r ↦ ?_⟩
    have hentry : ∀ c : Fin m, ((W - colsToMatrix cols)ᵀ.mulVec (v r).ofLp) c =
        ⟪v r, w c - cols c⟫ := fun c ↦ by
      simp [colsToMatrix, w, Matrix.mulVec, dotProduct, PiLp.inner_apply, mul_comm]
    have hsq_sum : ‖WithLp.toLp 2 ((W - colsToMatrix cols)ᵀ.mulVec (v r).ofLp)‖ ^ 2 ≤ ε ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp_rw [hentry, Real.norm_eq_abs, sq_abs]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun c : Fin m ↦ k c = 0)]
      have hzero_part : ∑ c ∈ Finset.univ.filter (fun c ↦ k c = 0), ⟪v r, w c - cols c⟫ ^ 2 ≤
          ε ^ 2 / 4 := by
        have hterm : ∀ c ∈ Finset.univ.filter (fun c ↦ k c = 0),
            ⟪v r, w c - cols c⟫ ^ 2 ≤ B_Z ^ 2 * (B_W / (K : ℝ)) * ‖w c‖ := fun c hc ↦ by
          have hkc0 : k c = 0 := (Finset.mem_filter.mp hc).2; rw [hcols_zero c hkc0, sub_zero]
          have hlt1 : (K : ℝ) * ‖w c‖ / B_W < 1 := by
            simpa [k, hkc0] using Nat.lt_floor_add_one ((K : ℝ) * ‖w c‖ / B_W)
          have hwc_le : ‖w c‖ ≤ B_W / (K : ℝ) := by
            rw [le_div_iff₀ hK_pos_real, mul_comm]
            simpa using ((div_lt_iff₀ hBW_pos).mp hlt1).le
          have hcs := (abs_real_inner_le_norm (v r) (w c)).trans
            (mul_le_mul_of_nonneg_right (hv r) (norm_nonneg _))
          have hsq1 : ⟪v r, w c⟫ ^ 2 ≤ (B_Z * ‖w c‖) ^ 2 := by
            rw [← sq_abs]; exact sq_le_sq₀ (abs_nonneg _) (by positivity) |>.mpr hcs
          nlinarith [mul_le_mul_of_nonneg_right hwc_le (norm_nonneg (w c)), sq_nonneg B_Z]
        calc ∑ c ∈ Finset.univ.filter (fun c ↦ k c = 0), ⟪v r, w c - cols c⟫ ^ 2
            ≤ B_Z ^ 2 * (B_W / (K : ℝ)) * matrixTwoOneNorm W := by
              rw [matrixTwoOneNorm, Finset.mul_sum]; exact (Finset.sum_le_sum hterm).trans
                (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ by positivity)
          _ ≤ B_Z ^ 2 * (B_W / (K : ℝ)) * B_W := mul_le_mul_of_nonneg_left hW (by positivity)
          _ = x * ε ^ 2 / (K : ℝ) := by dsimp only [x]; field_simp [hε.ne', hK_pos_real.ne']
          _ ≤ ε ^ 2 / 4 := by rw [div_le_div_iff₀ hK_pos_real (by norm_num)]; nlinarith [h4x_le_K]
      have hpos_part : ∑ c ∈ Finset.univ.filter (fun c ↦ ¬k c = 0), ⟪v r, w c - cols c⟫ ^ 2 ≤
          3 / 4 * ε ^ 2 := by
        have hterm : ∀ c ∈ Finset.univ.filter (fun c : Fin m ↦ ¬k c = 0),
            ⟪v r, w c - cols c⟫ ^ 2 ≤ 3 / 4 * ε ^ 2 * ((k c : ℝ) / (K : ℝ)) := fun c hc ↦ by
          have hkc1 : 1 ≤ k c := by have := (Finset.mem_filter.mp hc).2; omega
          have habs := (Finset.le_sup' (fun i ↦ |⟪v i, w c - cols c⟫|) (Finset.mem_univ r)).trans
            (hcols_pos c hkc1)
          have hsq1 : ⟪v r, w c - cols c⟫ ^ 2 ≤
              (Real.sqrt 3 / 2 * ε * Real.sqrt ((k c : ℝ) / (K : ℝ))) ^ 2 := by
            rw [← sq_abs]; exact sq_le_sq₀ (abs_nonneg _) (by positivity) |>.mpr habs
          refine hsq1.trans_eq ?_
          rw [mul_pow, mul_pow, div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by positivity)]
          ring
        calc ∑ c ∈ Finset.univ.filter (fun c ↦ ¬k c = 0), ⟪v r, w c - cols c⟫ ^ 2
            ≤ 3 / 4 * ε ^ 2 * ((∑ c : Fin m, (k c : ℝ)) / (K : ℝ)) := by
              rw [Finset.sum_div, Finset.mul_sum]; exact (Finset.sum_le_sum hterm).trans
                (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ by positivity)
          _ ≤ 3 / 4 * ε ^ 2 := (mul_le_mul_of_nonneg_left
              ((div_le_one hK_pos_real).mpr hk_sum_real) (by positivity)).trans_eq (mul_one _)
      linarith
    exact (sq_le_sq₀ (norm_nonneg _) hε.le).mp hsq_sum
  · have hC_exp_nn : 0 ≤ C_exp := by
      have : 0 ≤ Real.log (2 * (M : ℝ)) := Real.log_nonneg (by linarith)
      dsimp only [C_exp]; positivity
    have hmatNet_le : ∀ k ∈ bucketTuples m K,
        ((matNet k).card : ℝ) ≤ (2 : ℝ) ^ K * Real.exp C_exp := fun k hk ↦ by
      have hk_sum := mem_bucketTuples_iff.mp hk
      have hk_sum_r : (∑ c : Fin m, (k c : ℝ)) ≤ (K : ℝ) := by exact_mod_cast hk_sum
      have himg : ((matNet k).card : ℝ) ≤ ∏ c : Fin m, ((colNet (k c)).card : ℝ) := by
        have h := Finset.card_image_le (f := colsToMatrix)
          (s := Fintype.piFinset fun c : Fin m ↦ colNet (k c))
        rw [Fintype.card_piFinset] at h; exact_mod_cast h
      calc ((matNet k).card : ℝ)
          ≤ (∏ c : Fin m, if k c = 0 then (1 : ℝ) else 2) *
              Real.exp (∑ c : Fin m, C_exp * ((k c : ℝ) / (K : ℝ))) := by
            rw [Real.exp_sum, ← Finset.prod_mul_distrib]
            refine himg.trans ?_
            gcongr with c
            exact hcolNet_card (k c)
        _ ≤ (2 : ℝ) ^ K * Real.exp C_exp := by
            gcongr
            · exact prod_ite_zero_one_two_le_two_pow hk_sum
            · rw [← Finset.mul_sum, ← Finset.sum_div]; exact (mul_le_mul_of_nonneg_left
                ((div_le_one hK_pos_real).mpr hk_sum_r) hC_exp_nn).trans_eq (mul_one _)
    have hcard_total : (Ŵs.card : ℝ) ≤ (2 * ((m : ℝ) + 1)) ^ K * Real.exp C_exp := by
      have hbi : (Ŵs.card : ℝ) ≤ ∑ k ∈ bucketTuples m K, ((matNet k).card : ℝ) := by
        exact_mod_cast (Finset.card_biUnion_le : Ŵs.card ≤ _)
      calc (Ŵs.card : ℝ)
          ≤ ((bucketTuples m K).card : ℝ) * ((2 : ℝ) ^ K * Real.exp C_exp) := by
            simpa using hbi.trans (Finset.sum_le_sum hmatNet_le)
        _ ≤ (((m : ℝ) + 1) ^ K) * ((2 : ℝ) ^ K * Real.exp C_exp) := by
            gcongr; exact_mod_cast card_bucketTuples_le_pow m K
        _ = (2 * ((m : ℝ) + 1)) ^ K * Real.exp C_exp := by
            rw [← mul_assoc, ← mul_pow, mul_comm ((m : ℝ) + 1) 2]
    have hcard_pos : (0 : ℝ) < Ŵs.card := by
      exact_mod_cast Finset.Nonempty.card_pos ⟨0, hzero_mem⟩
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hlog1 := Real.log_le_log (by positivity)
      (by nlinarith : 2 * ((m : ℝ) + 1) ≤ 2 * ((m : ℝ) + 1) * (M : ℝ))
    have hlog2 := Real.log_le_log (by positivity)
      (by nlinarith : 2 * (M : ℝ) ≤ 2 * ((m : ℝ) + 1) * (M : ℝ))
    calc Real.log (Ŵs.card : ℝ)
        ≤ (K : ℝ) * Real.log (2 * ((m : ℝ) + 1)) + C_exp :=
          (Real.log_le_log hcard_pos hcard_total).trans_eq
            (by rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_pow, Real.log_exp])
      _ ≤ (5 * x + 256 / 3 * x) * Real.log (2 * ((m : ℝ) + 1) * (M : ℝ)) := by
          have h1 := mul_le_mul hK_le_5x hlog1 (Real.log_nonneg (by linarith)) (by positivity)
          have h2 : C_exp ≤ (256 / 3 * x) * Real.log (2 * ((m : ℝ) + 1) * (M : ℝ)) :=
            mul_le_mul_of_nonneg_left hlog2 (by positivity)
          linarith
      _ ≤ 96 * x * Real.log (2 * ((m : ℝ) + 1) * (M : ℝ)) := by
          nlinarith [hlog_nn, show (0 : ℝ) ≤ x by positivity]

/-- **Internal $(2,1)$-norm linear predictor covering bound.** -/
theorem exists_linear_twoOneNorm_cover {n m M : ℕ} (hM : 0 < M)
    (v : Fin M → EuclideanSpace ℝ (Fin n)) {B_Z B_W ε : ℝ} (hBZ : 0 ≤ B_Z) (hBW : 0 ≤ B_W)
    (hv : ∀ r : Fin M, ‖v r‖ ≤ B_Z) (hε : 0 < ε) :
    ∃ Ŵs : Finset (Matrix (Fin n) (Fin m) ℝ),
      Ŵs.Nonempty ∧ (∀ Ŵ ∈ Ŵs, matrixTwoOneNorm Ŵ ≤ B_W) ∧
      (∀ W : Matrix (Fin n) (Fin m) ℝ, matrixTwoOneNorm W ≤ B_W →
        ∃ Ŵ ∈ Ŵs, ∀ r : Fin M, ‖WithLp.toLp 2 ((W - Ŵ)ᵀ.mulVec (v r).ofLp)‖ ≤ ε) ∧
      Real.log (Ŵs.card : ℝ) ≤
        384 * (B_Z * B_W / ε) ^ 2 * Real.log (2 * ((m : ℝ) + 1) * (M : ℝ)) := by
  obtain ⟨Ŵext, _, _, hext_cov, hext_log⟩ :=
    exists_linear_twoOneNorm_external_cover hM v hBZ hBW hv (half_pos hε)
  let evalW : Matrix (Fin n) (Fin m) ℝ → Fin M → EuclideanSpace ℝ (Fin m) :=
    fun W r ↦ WithLp.toLp 2 (Wᵀ.mulVec (v r).ofLp)
  have hsub : ∀ W₁ W₂ r, evalW W₁ r - evalW W₂ r =
      WithLp.toLp 2 ((W₁ - W₂)ᵀ.mulVec (v r).ofLp) := fun W₁ W₂ r ↦ by
    ext j; simp [evalW, Matrix.mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib]
  obtain ⟨Ŵs, hne, hcard, hmem, hcov⟩ := exists_internal_net_of_half
    (S := {W | matrixTwoOneNorm W ≤ B_W}) ⟨0, by simpa using hBW⟩ evalW (ε := ε) (C := Ŵext)
    fun W hW ↦ by simpa only [hsub] using hext_cov W hW
  refine ⟨Ŵs, hne, hmem, fun W hW ↦ by simpa only [hsub] using hcov W hW, ?_⟩
  have hpos : (0 : ℝ) < Ŵs.card := by exact_mod_cast hne.card_pos
  exact (Real.log_le_log hpos (by exact_mod_cast hcard)).trans (hext_log.trans_eq (by ring))

/-- Batch-feature $(2,1)$-norm linear covering bound on `Fin N → BatchAct s n`. -/
theorem exists_batch_linear_twoOneNorm_cover {s n m N : ℕ} (hs : 0 < s) (hN : 0 < N)
    (G : Fin N → BatchAct s n) {B_Z B_W ε : ℝ} (hBZ : 0 ≤ B_Z) (hBW : 0 ≤ B_W)
    (hG : ∀ j : Fin N, ‖G j‖ ≤ B_Z) (hε : 0 < ε) :
    ∃ Ŵs : Finset (Matrix (Fin n) (Fin m) ℝ),
      Ŵs.Nonempty ∧ (∀ Ŵ ∈ Ŵs, matrixTwoOneNorm Ŵ ≤ B_W) ∧
      (∀ W : Matrix (Fin n) (Fin m) ℝ, matrixTwoOneNorm W ≤ B_W →
        ∃ Ŵ ∈ Ŵs, ∀ j : Fin N, ‖mulRightAct (G j) (W - Ŵ)‖ ≤ ε) ∧
      Real.log (Ŵs.card : ℝ) ≤
        384 * (B_Z * B_W / ε) ^ 2 * Real.log (2 * ((m : ℝ) + 1) * ((s : ℝ) * (N : ℝ))) := by
  let eqv : Fin (s * N) ≃ Fin s × Fin N := finProdFinEquiv.symm
  let v : Fin (s * N) → EuclideanSpace ℝ (Fin n) := fun r ↦ G (eqv r).2 (eqv r).1
  obtain ⟨Ŵs, hne, hnorm, hcov, hlog⟩ := exists_linear_twoOneNorm_cover (Nat.mul_pos hs hN) v
    hBZ hBW (fun r ↦ (norm_le_pi_norm (G (eqv r).2) (eqv r).1).trans (hG (eqv r).2)) hε
  refine ⟨Ŵs, hne, hnorm, fun W hW ↦ ?_, by simpa [Nat.cast_mul] using hlog⟩
  obtain ⟨Ŵ, hŴ, herr⟩ := hcov W hW
  refine ⟨Ŵ, hŴ, fun j ↦ (pi_norm_le_iff_of_nonneg hε.le).mpr fun i ↦ ?_⟩
  have hpair : eqv (finProdFinEquiv (i, j)) = (i, j) := finProdFinEquiv.symm_apply_apply (i, j)
  simpa [mulRightAct, v, hpair] using herr (finProdFinEquiv (i, j))

/-! ### 2. General Foundation Model Stability, Allocation, and Covering Bounds -/

/-- Layer-block parameter tuple of `B` weight matrices in $\mathbb{R}^{n \times m}$. -/
abbrev LayerBlocks (B n m : ℕ) : Type := Fin B → Matrix (Fin n) (Fin m) ℝ

/-- Layer-wise parameter and input stability structure for foundation model layers. -/
structure LayerStability (s n m B : ℕ) where
  /-- Layer mapping $T_k(Z; W_k)$ at layer index `k : ℕ`. -/
  T : ℕ → BatchAct s n → LayerBlocks B n m → BatchAct s n
  /-- Feature mappings $g_b : \mathbb{R}^{s \times n} \to \mathbb{R}^{s \times n}$. -/
  g : Fin B → BatchAct s n → BatchAct s n
  /-- Outer parameter stability coefficient $M_1(W_k, \hat{W}_k)$. -/
  M₁ : ℕ → LayerBlocks B n m → LayerBlocks B n m → ℝ
  /-- Block parameter stability coefficients $M_{2,b}(W_k, \hat{W}_k)$. -/
  M₂ : ℕ → Fin B → LayerBlocks B n m → LayerBlocks B n m → ℝ
  /-- Input Lipschitz stability coefficient $M_3(W_k)$. -/
  M₃ : ℕ → LayerBlocks B n m → ℝ
  /-- Parameter perturbation inequality. -/
  param_stab : ∀ (k : ℕ) (Z : BatchAct s n) (W Ŵ : LayerBlocks B n m),
    ‖T k Z W - T k Z Ŵ‖ ≤
      M₁ k W Ŵ * ∑ b : Fin B, M₂ k b W Ŵ * ‖mulRightAct (g b Z) (W b - Ŵ b)‖
  /-- Input perturbation inequality. -/
  input_stab : ∀ (k : ℕ) (Z Z' : BatchAct s n) (W : LayerBlocks B n m),
    ‖T k Z W - T k Z' W‖ ≤ M₃ k W * ‖Z - Z'‖

/-- Iterated composition $f_K(Z; W_{0:K-1}) = T_{K-1}(\cdots T_0(Z; W_0)\cdots; W_{K-1})$. -/
def evalLayers {s n : ℕ} {Param : Type*} (T : ℕ → BatchAct s n → Param → BatchAct s n) :
    ℕ → BatchAct s n → (ℕ → Param) → BatchAct s n
  | 0, Z, _ => Z
  | K + 1, Z, W => T K (evalLayers T K Z W) (W K)

@[simp, grind =]
theorem evalLayers_zero {s n : ℕ} {Param : Type*} (T : ℕ → BatchAct s n → Param → BatchAct s n)
    (Z : BatchAct s n) (W : ℕ → Param) : evalLayers T 0 Z W = Z := rfl

@[simp, grind =]
theorem evalLayers_succ {s n : ℕ} {Param : Type*} (T : ℕ → BatchAct s n → Param → BatchAct s n)
    (K : ℕ) (Z : BatchAct s n) (W : ℕ → Param) :
    evalLayers T (K + 1) Z W = T K (evalLayers T K Z W) (W K) := rfl

theorem evalLayers_congr_lt {s n : ℕ} {Param : Type*} (T : ℕ → BatchAct s n → Param → BatchAct s n)
    {K : ℕ} (Z : BatchAct s n) {W₁ W₂ : ℕ → Param} (h : ∀ k < K, W₁ k = W₂ k) :
    evalLayers T K Z W₁ = evalLayers T K Z W₂ := by
  induction K with
  | zero => rfl
  | succ K ih =>
    simp only [evalLayers_succ, ih fun k hk ↦ h k (Nat.lt_succ_of_lt hk), h K (Nat.lt_succ_self K)]

/-- Finite-depth function class $\mathcal{F}_K$. -/
def finiteDepthClass {s n m B : ℕ} (T : ℕ → BatchAct s n → LayerBlocks B n m → BatchAct s n)
    (B_W : ℕ → Fin B → ℝ) (K : ℕ) : Set (BatchAct s n → BatchAct s n) :=
  {f | ∃ W : ℕ → LayerBlocks B n m,
    (∀ k < K, ∀ b : Fin B, matrixTwoOneNorm (W k b) ≤ B_W k b) ∧ f = fun Z ↦ evalLayers T K Z W}

/-- Infinite-depth union function class $\mathcal{F} = \bigcup_{K \ge 1} \mathcal{F}_K$. -/
def infiniteDepthUnionClass {s n m B : ℕ} (T : ℕ → BatchAct s n → LayerBlocks B n m → BatchAct s n)
    (B_W : ℕ → Fin B → ℝ) : Set (BatchAct s n → BatchAct s n) :=
  ⋃ K ≥ 1, finiteDepthClass T B_W K

/-- Pointwise limit architecture class $\mathcal{F}_\infty$ on sample `Z_sample`. -/
def infiniteDepthLimitClass {s n m B N : ℕ}
    (T : ℕ → BatchAct s n → LayerBlocks B n m → BatchAct s n)
    (B_W : ℕ → Fin B → ℝ) (Z_sample : Fin N → BatchAct s n) :
    Set (BatchAct s n → BatchAct s n) :=
  {f | ∃ W : ℕ → LayerBlocks B n m, (∀ k b, matrixTwoOneNorm (W k b) ≤ B_W k b) ∧
    ∀ j : Fin N, Tendsto (fun K ↦ evalLayers T K (Z_sample j) W) atTop (𝓝 (f (Z_sample j)))}

/-- Single-layer recurrent perturbation inequality for $f_{K+1}(Z; W) - f_{K+1}(Z; \hat{W})$. -/
theorem evalLayers_succ_sub_norm_le {s n m B : ℕ} (spec : LayerStability s n m B)
    {M₁b : ℕ → ℝ} {M₂b : ℕ → Fin B → ℝ} {M₃b : ℕ → ℝ} (K : ℕ) (Z : BatchAct s n)
    (W Ŵ : ℕ → LayerBlocks B n m)
    (hM₁ : spec.M₁ K (W K) (Ŵ K) ≤ M₁b K) (hM₂ : ∀ b, spec.M₂ K b (W K) (Ŵ K) ≤ M₂b K b)
    (hM₃ : spec.M₃ K (W K) ≤ M₃b K) (hM₁_nn : 0 ≤ M₁b K)
    (hM₂_nn : ∀ b, 0 ≤ spec.M₂ K b (W K) (Ŵ K)) :
    ‖evalLayers spec.T (K + 1) Z W - evalLayers spec.T (K + 1) Z Ŵ‖ ≤
      M₃b K * ‖evalLayers spec.T K Z W - evalLayers spec.T K Z Ŵ‖ +
      M₁b K * ∑ b : Fin B, M₂b K b *
        ‖mulRightAct (spec.g b (evalLayers spec.T K Z Ŵ)) (W K b - Ŵ K b)‖ := by
  set Z_W := evalLayers spec.T K Z W; set Z_Ŵ := evalLayers spec.T K Z Ŵ
  have hI₁ := (spec.input_stab K Z_W Z_Ŵ (W K)).trans
    (mul_le_mul_of_nonneg_right hM₃ (norm_nonneg _))
  have hsum_nn := Finset.sum_nonneg fun b (_ : b ∈ Finset.univ) ↦
    mul_nonneg (hM₂_nn b) (norm_nonneg (mulRightAct (spec.g b Z_Ŵ) (W K b - Ŵ K b)))
  have hI₂ := (spec.param_stab K Z_Ŵ (W K) (Ŵ K)).trans
    ((mul_le_mul_of_nonneg_right hM₁ hsum_nn).trans
      (mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_right (hM₂ b) (norm_nonneg _)) hM₁_nn))
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hI₁ hI₂)

/-- Iterated multi-layer stability inequality expanding $f_K(Z; W) - f_K(Z; \hat{W})$. -/
theorem evalLayers_sub_norm_le_sum {s n m B : ℕ} (spec : LayerStability s n m B)
    {M₁b : ℕ → ℝ} {M₂b : ℕ → Fin B → ℝ} {M₃b : ℕ → ℝ} (K : ℕ) (Z : BatchAct s n)
    (W Ŵ : ℕ → LayerBlocks B n m) (hM₁ : ∀ k < K, spec.M₁ k (W k) (Ŵ k) ≤ M₁b k)
    (hM₂ : ∀ k < K, ∀ b, spec.M₂ k b (W k) (Ŵ k) ≤ M₂b k b)
    (hM₃ : ∀ k < K, spec.M₃ k (W k) ≤ M₃b k) (hM₁_nn : ∀ k < K, 0 ≤ M₁b k)
    (hM₂_nn : ∀ k < K, ∀ b, 0 ≤ spec.M₂ k b (W k) (Ŵ k)) (hM₃_nn : ∀ k < K, 0 ≤ M₃b k) :
    ‖evalLayers spec.T K Z W - evalLayers spec.T K Z Ŵ‖ ≤
      ∑ k ∈ Finset.range K, (M₁b k * ∏ j ∈ Finset.Ico (k + 1) K, M₃b j) *
        ∑ b : Fin B, M₂b k b *
          ‖mulRightAct (spec.g b (evalLayers spec.T k Z Ŵ)) (W k b - Ŵ k b)‖ := by
  induction K with
  | zero => simp
  | succ K ih =>
    have hstep := evalLayers_succ_sub_norm_le spec K Z W Ŵ
      (hM₁ K (Nat.lt_succ_self K)) (hM₂ K (Nat.lt_succ_self K)) (hM₃ K (Nat.lt_succ_self K))
      (hM₁_nn K (Nat.lt_succ_self K)) (hM₂_nn K (Nat.lt_succ_self K))
    have hprev := ih (fun k hk ↦ hM₁ k (Nat.lt_succ_of_lt hk))
      (fun k hk ↦ hM₂ k (Nat.lt_succ_of_lt hk)) (fun k hk ↦ hM₃ k (Nat.lt_succ_of_lt hk))
      (fun k hk ↦ hM₁_nn k (Nat.lt_succ_of_lt hk)) (fun k hk ↦ hM₂_nn k (Nat.lt_succ_of_lt hk))
      (fun k hk ↦ hM₃_nn k (Nat.lt_succ_of_lt hk))
    rw [Finset.sum_range_succ, Finset.Ico_self, Finset.prod_empty, mul_one]
    refine hstep.trans (add_le_add_left ((mul_le_mul_of_nonneg_left hprev
      (hM₃_nn K (Nat.lt_succ_self K))).trans_eq ?_) _)
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.prod_Ico_succ_top (Nat.succ_le_of_lt (Finset.mem_range.mp hk))]; ring

/-- **Hölder lower bound for all positive radius allocations.** -/
theorem cubed_sum_rpow_le_mul_sum_sq_div {ι : Type*} (S : Finset ι) {A c δ : ι → ℝ} {ε : ℝ}
    (hA : ∀ i ∈ S, 0 ≤ A i) (hc : ∀ i ∈ S, 0 ≤ c i) (hδ : ∀ i ∈ S, 0 < δ i)
    (_hε : 0 ≤ ε) (hsum : ∑ i ∈ S, c i * δ i ≤ ε) :
    (∑ i ∈ S, (A i * c i) ^ (2 / 3 : ℝ)) ^ 3 ≤ ε ^ 2 * ∑ i ∈ S, (A i / δ i) ^ 2 := by
  set X : ℝ := ∑ i ∈ S, (A i / δ i) ^ 2; set Y : ℝ := ∑ i ∈ S, c i * δ i
  have hX_nn : 0 ≤ X := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hY_nn : 0 ≤ Y := Finset.sum_nonneg fun i hi ↦ mul_nonneg (hc i hi) (hδ i hi).le
  have hcube : ∀ z : ℝ, 0 ≤ z → (z ^ (1 / 3 : ℝ)) ^ 3 = z := fun z hz ↦ by
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hz]; norm_num
  rcases eq_or_lt_of_le hX_nn with hX0 | hX_pos
  · have hall0 : ∀ i ∈ S, (A i * c i) ^ (2 / 3 : ℝ) = 0 := fun i hi ↦ by
      have hsq0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg (A j / δ j)).mp
        hX0.symm i hi
      rw [(div_eq_zero_iff.mp (sq_eq_zero_iff.mp hsq0)).resolve_right (hδ i hi).ne',
        zero_mul, Real.zero_rpow (by norm_num)]
    rw [Finset.sum_eq_zero hall0, zero_pow (by norm_num)]; exact mul_nonneg (sq_nonneg _) hX_nn
  rcases eq_or_lt_of_le hY_nn with hY0 | hY_pos
  · have hall0 : ∀ i ∈ S, (A i * c i) ^ (2 / 3 : ℝ) = 0 := fun i hi ↦ by
      have hcd0 := (Finset.sum_eq_zero_iff_of_nonneg fun j hj ↦
        mul_nonneg (hc j hj) (hδ j hj).le).mp hY0.symm i hi
      rw [(mul_eq_zero.mp hcd0).resolve_right (hδ i hi).ne', mul_zero, Real.zero_rpow (by norm_num)]
    rw [Finset.sum_eq_zero hall0, zero_pow (by norm_num)]; exact mul_nonneg (sq_nonneg _) hX_nn
  set Xr : ℝ := X ^ (1 / 3 : ℝ); set Yr : ℝ := Y ^ (1 / 3 : ℝ)
  have hXr_pos : 0 < Xr := Real.rpow_pos_of_pos hX_pos _
  have hYr_pos : 0 < Yr := Real.rpow_pos_of_pos hY_pos _
  have hterm : ∀ i ∈ S, 3 * ((A i * c i) ^ (2 / 3 : ℝ) / (Xr * Yr ^ 2)) ≤
      (A i / δ i) ^ 2 / X + 2 * ((c i * δ i) / Y) := fun i hi ↦ by
    have hxi_nn : 0 ≤ (A i / δ i) ^ 2 := sq_nonneg _
    have hyi_nn : 0 ≤ c i * δ i := mul_nonneg (hc i hi) (hδ i hi).le
    let u : ℝ := ((A i / δ i) ^ 2) ^ (1 / 3 : ℝ) / Xr
    let v : ℝ := (c i * δ i) ^ (1 / 3 : ℝ) / Yr
    have hu3 : u ^ 3 = (A i / δ i) ^ 2 / X := by
      dsimp only [u]; rw [div_pow, hcube _ hxi_nn, hcube _ hX_pos.le]
    have hv3 : v ^ 3 = c i * δ i / Y := by
      dsimp only [v]; rw [div_pow, hcube _ hyi_nn, hcube _ hY_pos.le]
    have huv2 : u * v ^ 2 = (A i * c i) ^ (2 / 3 : ℝ) / (Xr * Yr ^ 2) := by
      dsimp only [u, v]
      rw [div_pow ((c i * δ i) ^ (1 / 3 : ℝ)), div_mul_div_comm]; congr 1
      have hprod_eq : (A i / δ i) ^ 2 * (c i * δ i) ^ 2 = (A i * c i) ^ 2 := by
        field_simp [(hδ i hi).ne']
      calc ((A i / δ i) ^ 2) ^ (1 / 3 : ℝ) * ((c i * δ i) ^ (1 / 3 : ℝ)) ^ 2
          = ((A i / δ i) ^ 2) ^ (1 / 3 : ℝ) * ((c i * δ i) ^ 2) ^ (1 / 3 : ℝ) := by
            rw [← Real.rpow_natCast ((c i * δ i) ^ (1 / 3 : ℝ)) 2, ← Real.rpow_mul hyi_nn,
              mul_comm (1 / 3 : ℝ), Real.rpow_mul hyi_nn, Real.rpow_natCast]
        _ = ((A i * c i) ^ 2) ^ (1 / 3 : ℝ) := by
            rw [← Real.mul_rpow hxi_nn (sq_nonneg _), hprod_eq]
        _ = (A i * c i) ^ (2 / 3 : ℝ) := by
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (mul_nonneg (hA i hi) (hc i hi))]; norm_num
    have hu_nn : 0 ≤ u := by positivity
    have hv_nn : 0 ≤ v := by positivity
    linarith [show 0 ≤ (u - v) ^ 2 * (u + 2 * v) by positivity]
  have hsum_amgm : 3 * ((∑ i ∈ S, (A i * c i) ^ (2 / 3 : ℝ)) / (Xr * Yr ^ 2)) ≤ 3 := by
    calc 3 * ((∑ i ∈ S, (A i * c i) ^ (2 / 3 : ℝ)) / (Xr * Yr ^ 2))
        = ∑ i ∈ S, 3 * ((A i * c i) ^ (2 / 3 : ℝ) / (Xr * Yr ^ 2)) := by
          rw [Finset.sum_div, Finset.mul_sum]
      _ ≤ ∑ i ∈ S, ((A i / δ i) ^ 2 / X + 2 * ((c i * δ i) / Y)) := Finset.sum_le_sum hterm
      _ = X / X + 2 * (Y / Y) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum, ← Finset.sum_div]
      _ = 3 := by rw [div_self hX_pos.ne', div_self hY_pos.ne']; norm_num
  have hle1 : ∑ i ∈ S, (A i * c i) ^ (2 / 3 : ℝ) ≤ Xr * Yr ^ 2 :=
    (div_le_one (by positivity)).mp (by linarith)
  calc (∑ i ∈ S, (A i * c i) ^ (2 / 3 : ℝ)) ^ 3
      ≤ (Xr * Yr ^ 2) ^ 3 := pow_le_pow_left₀
        (Finset.sum_nonneg fun i hi ↦ Real.rpow_nonneg (mul_nonneg (hA i hi) (hc i hi)) _) hle1 3
    _ = X * Y ^ 2 := by
        rw [mul_pow, hcube X hX_pos.le, show (Yr ^ 2) ^ 3 = (Yr ^ 3) ^ 2 by ring, hcube Y hY_pos.le]
    _ ≤ ε ^ 2 * X := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hY_nn hsum 2) hX_pos.le

/-- **Exact Lagrangian optimal radius allocation.** -/
theorem lagrangian_optimal_allocation {ι : Type*} {S : Finset ι} (hS : S.Nonempty)
    {A c : ι → ℝ} {ε : ℝ} (hA : ∀ i ∈ S, 0 < A i) (hc : ∀ i ∈ S, 0 < c i) (hε : 0 < ε) :
    let S_opt := ∑ i ∈ S, (A i * c i) ^ (2 / 3 : ℝ)
    let δ : ι → ℝ := fun i ↦ ε / S_opt * (A i) ^ (2 / 3 : ℝ) * (c i) ^ (-1 / 3 : ℝ)
    (∀ i ∈ S, 0 < δ i) ∧ (∑ i ∈ S, c i * δ i = ε) ∧
      (∑ i ∈ S, (A i / δ i) ^ 2 = S_opt ^ 3 / ε ^ 2) := by
  intro S_opt δ; obtain ⟨i₀, hi₀⟩ := hS
  have hS_pos : 0 < S_opt := Finset.sum_pos
    (fun i hi ↦ Real.rpow_pos_of_pos (mul_pos (hA i hi) (hc i hi)) _) ⟨i₀, hi₀⟩
  have hδ_pos : ∀ i ∈ S, 0 < δ i := fun i hi ↦ by
    have := Real.rpow_pos_of_pos (hA i hi) (2 / 3 : ℝ)
    have := Real.rpow_pos_of_pos (hc i hi) (-1 / 3 : ℝ)
    dsimp only [δ]; positivity
  have hcδ : ∀ i ∈ S, c i * δ i = ε / S_opt * (A i * c i) ^ (2 / 3 : ℝ) := fun i hi ↦ by
    have hc1 : c i * (c i) ^ (-1 / 3 : ℝ) = (c i) ^ (2 / 3 : ℝ) := by
      calc c i * (c i) ^ (-1 / 3 : ℝ) = (c i) ^ (1 : ℝ) * (c i) ^ (-1 / 3 : ℝ) := by
            rw [Real.rpow_one]
        _ = (c i) ^ ((1 : ℝ) + (-1 / 3)) := (Real.rpow_add (hc i hi) _ _).symm
        _ = (c i) ^ (2 / 3 : ℝ) := by norm_num
    calc c i * (ε / S_opt * (A i) ^ (2 / 3 : ℝ) * (c i) ^ (-1 / 3 : ℝ))
        = ε / S_opt * ((A i) ^ (2 / 3 : ℝ) * (c i * (c i) ^ (-1 / 3 : ℝ))) := by ring
      _ = ε / S_opt * (A i * c i) ^ (2 / 3 : ℝ) := by
          rw [hc1, Real.mul_rpow (hA i hi).le (hc i hi).le]
  have hAδ : ∀ i ∈ S, (A i / δ i) ^ 2 = S_opt ^ 2 / ε ^ 2 * (A i * c i) ^ (2 / 3 : ℝ) := by
    intro i hi; have hAi := hA i hi; have hci := hc i hi
    have ha1 : A i / (A i) ^ (2 / 3 : ℝ) = (A i) ^ (1 / 3 : ℝ) := by
      calc A i / (A i) ^ (2 / 3 : ℝ) = (A i) ^ (1 : ℝ) * (A i) ^ (-(2 / 3 : ℝ)) := by
            rw [Real.rpow_one, div_eq_mul_inv, Real.rpow_neg hAi.le]
        _ = (A i) ^ ((1 : ℝ) + -(2 / 3 : ℝ)) := (Real.rpow_add hAi _ _).symm
        _ = (A i) ^ (1 / 3 : ℝ) := by norm_num
    have hcinv : ((c i) ^ (-1 / 3 : ℝ))⁻¹ = (c i) ^ (1 / 3 : ℝ) := by
      rw [← Real.rpow_neg hci.le]; norm_num
    have hquot : A i / δ i = S_opt / ε * (A i * c i) ^ (1 / 3 : ℝ) := by
      dsimp only [δ]
      calc A i / (ε / S_opt * (A i) ^ (2 / 3 : ℝ) * (c i) ^ (-1 / 3 : ℝ))
          = (S_opt / ε) * (A i / (A i) ^ (2 / 3 : ℝ)) * ((c i) ^ (-1 / 3 : ℝ))⁻¹ := by
            field_simp [hε.ne', hS_pos.ne', (Real.rpow_pos_of_pos hAi _).ne',
              (Real.rpow_pos_of_pos hci _).ne']
        _ = S_opt / ε * (A i * c i) ^ (1 / 3 : ℝ) := by
            rw [ha1, hcinv, mul_assoc, Real.mul_rpow hAi.le hci.le]
    rw [hquot, mul_pow, div_pow, ← Real.rpow_natCast ((A i * c i) ^ (1 / 3 : ℝ)) 2,
      ← Real.rpow_mul (mul_nonneg hAi.le hci.le)]; norm_num
  exact ⟨hδ_pos, by rw [Finset.sum_congr rfl hcδ, ← Finset.mul_sum, div_mul_cancel₀ _ hS_pos.ne'],
    by rw [Finset.sum_congr rfl hAδ, ← Finset.mul_sum]; dsimp only [S_opt]; ring⟩

/-- Finite-depth complexity constant
$C_{\mathcal{F}, K} = \Bigl(\sum_{k < K} M_{1k}^{2/3} \bigl(\prod_{j=k+1}^{K-1} M_{3j}\bigr)^{2/3}
\sum_b (\mathcal{B}_{kb}^Z \mathcal{B}_{kb}^W M_{2bk})^{2/3}\Bigr)^3$. -/
def finiteDepthComplexity (B : ℕ) (B_Z B_W : ℕ → Fin B → ℝ) (M₁ : ℕ → ℝ)
    (M₂ : ℕ → Fin B → ℝ) (M₃ : ℕ → ℝ) (K : ℕ) : ℝ :=
  (∑ k ∈ Finset.range K,
    (M₁ k) ^ (2 / 3 : ℝ) * (∏ j ∈ Finset.Ico (k + 1) K, M₃ j) ^ (2 / 3 : ℝ) *
      ∑ b : Fin B, (B_Z k b * B_W k b * M₂ k b) ^ (2 / 3 : ℝ)) ^ 3

theorem finiteDepthComplexity_def (B : ℕ) (B_Z B_W : ℕ → Fin B → ℝ) (M₁ : ℕ → ℝ)
    (M₂ : ℕ → Fin B → ℝ) (M₃ : ℕ → ℝ) (K : ℕ) :
    finiteDepthComplexity B B_Z B_W M₁ M₂ M₃ K =
      (∑ k ∈ Finset.range K,
        (M₁ k) ^ (2 / 3 : ℝ) * (∏ j ∈ Finset.Ico (k + 1) K, M₃ j) ^ (2 / 3 : ℝ) *
          ∑ b : Fin B, (B_Z k b * B_W k b * M₂ k b) ^ (2 / 3 : ℝ)) ^ 3 := rfl

/-- Sequential single-matrix-per-step tree covering engine with Lagrangian optimal radii. -/
theorem exists_step_tree_cover {s N S mMax : ℕ} (hs : 0 < s) (hN : 0 < N)
    {nRow nCol : ℕ → ℕ} (hmMax : ∀ t < S, nCol t ≤ mMax)
    (feat : (t : ℕ) → (∀ r : ℕ, Matrix (Fin (nRow r)) (Fin (nCol r)) ℝ) → Fin N →
      BatchAct s (nRow t))
    (hfeat_lt : ∀ t < S, ∀ (W₁ W₂ : ∀ r : ℕ, Matrix (Fin (nRow r)) (Fin (nCol r)) ℝ),
      (∀ r < t, W₁ r = W₂ r) → ∀ j, feat t W₁ j = feat t W₂ j)
    {B_Z B_W c : ℕ → ℝ} (hBZ : ∀ t < S, 0 ≤ B_Z t) (hBW : ∀ t < S, 0 ≤ B_W t)
    (hc : ∀ t < S, 0 ≤ c t)
    (hfeat_norm : ∀ t < S, ∀ (Ŵ : ∀ r : ℕ, Matrix (Fin (nRow r)) (Fin (nCol r)) ℝ),
      (∀ r < t, matrixTwoOneNorm (Ŵ r) ≤ B_W r) → ∀ j, ‖feat t Ŵ j‖ ≤ B_Z t)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ Net : Finset (∀ r : ℕ, Matrix (Fin (nRow r)) (Fin (nCol r)) ℝ),
      Net.Nonempty ∧
      (∀ Ŵ ∈ Net, (∀ t < S, matrixTwoOneNorm (Ŵ t) ≤ B_W t) ∧ (∀ t ≥ S, Ŵ t = 0)) ∧
      (∀ W : ∀ r : ℕ, Matrix (Fin (nRow r)) (Fin (nCol r)) ℝ,
        (∀ t < S, matrixTwoOneNorm (W t) ≤ B_W t) →
        ∃ Ŵ ∈ Net, ∀ j : Fin N,
          ∑ t ∈ Finset.range S, c t * ‖mulRightAct (feat t Ŵ j) (W t - Ŵ t)‖ ≤ ε) ∧
      Real.log (Net.card : ℝ) ≤
        384 * ((∑ t ∈ Finset.range S, (B_Z t * B_W t * c t) ^ (2 / 3 : ℝ)) ^ 3 / ε ^ 2) *
          Real.log (2 * ((mMax : ℝ) + 1) * ((s : ℝ) * (N : ℝ))) := by
  classical
  let Traj := ∀ r : ℕ, Matrix (Fin (nRow r)) (Fin (nCol r)) ℝ
  set L_log : ℝ := Real.log (2 * ((mMax : ℝ) + 1) * ((s : ℝ) * (N : ℝ)))
  have hL_nn : 0 ≤ L_log := by
    simpa [L_log, Nat.cast_mul] using log_two_add_one_mul_nonneg mMax (s * N) (Nat.mul_pos hs hN)
  let A : ℕ → ℝ := fun t ↦ B_Z t * B_W t
  let posS : Finset ℕ := (Finset.range S).filter fun t ↦ 0 < A t ∧ 0 < c t
  let S_opt : ℝ := ∑ t ∈ posS, (A t * c t) ^ (2 / 3 : ℝ)
  let δ : ℕ → ℝ := fun t ↦ if posS.Nonempty then
    ε / S_opt * (A t) ^ (2 / 3 : ℝ) * (c t) ^ (-1 / 3 : ℝ) else 1
  have hδ_pos : ∀ t ∈ posS, 0 < δ t := fun t ht ↦ by
    have hne : posS.Nonempty := ⟨t, ht⟩; simp only [δ, hne, ↓reduceIte]
    exact (lagrangian_optimal_allocation hne (fun i hi ↦ (Finset.mem_filter.mp hi).2.1)
      (fun i hi ↦ (Finset.mem_filter.mp hi).2.2) hε).1 t ht
  have hStepInd : ∀ (t₀ : ℕ) (ht₀ : t₀ ≤ S),
      ∃ TNet : Finset Traj, TNet.Nonempty ∧
        (∀ Ŵ ∈ TNet, (∀ r < t₀, matrixTwoOneNorm (Ŵ r) ≤ B_W r) ∧ (∀ r ≥ t₀, Ŵ r = 0)) ∧
        (∀ W : Traj, (∀ r < S, matrixTwoOneNorm (W r) ≤ B_W r) →
          ∃ Ŵ ∈ TNet, ∀ r < t₀, ∀ j : Fin N,
            c r * ‖mulRightAct (feat r Ŵ j) (W r - Ŵ r)‖ ≤
              if r ∈ posS then c r * δ r else 0) ∧
        (TNet.card : ℝ) ≤ Real.exp (∑ r ∈ (Finset.range t₀).filter (· ∈ posS),
          384 * (A r / δ r) ^ 2 * L_log) := by
    intro t₀ ht₀; induction t₀ with
    | zero =>
      exact ⟨{0}, Finset.singleton_nonempty 0, fun Ŵ h0 ↦ by
        rw [Finset.mem_singleton.mp h0]; exact ⟨fun _ h ↦ by omega, fun _ _ ↦ rfl⟩,
        fun _ _ ↦ ⟨0, Finset.mem_singleton_self 0, fun _ h ↦ by omega⟩, by simp⟩
    | succ t ih =>
      have ht_lt : t < S := ht₀
      obtain ⟨Prev, hPne, hPval, hPcov, hPcard⟩ := ih (Nat.le_of_succ_le ht₀)
      by_cases hpos : t ∈ posS
      · have hδt := hδ_pos t hpos
        have hG_bd : ∀ Ŵpre ∈ Prev, ∀ j, ‖feat t Ŵpre j‖ ≤ B_Z t := fun Ŵpre hmem ↦
          hfeat_norm t ht_lt Ŵpre (hPval Ŵpre hmem).1
        let covOf : (Ŵpre : Traj) → Ŵpre ∈ Prev → Finset (Matrix (Fin (nRow t)) (Fin (nCol t)) ℝ) :=
          fun Ŵpre hmem ↦ Classical.choose (exists_batch_linear_twoOneNorm_cover (m := nCol t)
            hs hN (feat t Ŵpre) (hBZ t ht_lt) (hBW t ht_lt) (hG_bd Ŵpre hmem) hδt)
        have hcovSpec : ∀ Ŵpre (hmem : Ŵpre ∈ Prev), (covOf Ŵpre hmem).Nonempty ∧
            (∀ M ∈ covOf Ŵpre hmem, matrixTwoOneNorm M ≤ B_W t) ∧
            (∀ W : Matrix (Fin (nRow t)) (Fin (nCol t)) ℝ, matrixTwoOneNorm W ≤ B_W t →
              ∃ M ∈ covOf Ŵpre hmem, ∀ j, ‖mulRightAct (feat t Ŵpre j) (W - M)‖ ≤ δ t) ∧
            Real.log ((covOf Ŵpre hmem).card : ℝ) ≤ 384 * (B_Z t * B_W t / δ t) ^ 2 *
              Real.log (2 * ((nCol t : ℝ) + 1) * ((s : ℝ) * (N : ℝ))) := fun Ŵpre hmem ↦
          Classical.choose_spec (exists_batch_linear_twoOneNorm_cover (m := nCol t)
            hs hN (feat t Ŵpre) (hBZ t ht_lt) (hBW t ht_lt) (hG_bd Ŵpre hmem) hδt)
        let fib : Traj → Finset Traj := fun Ŵpre ↦
          if hmem : Ŵpre ∈ Prev then (covOf Ŵpre hmem).image (Function.update Ŵpre t) else {0}
        let Next := Prev.biUnion fib
        obtain ⟨p₀, hp₀⟩ := hPne; obtain ⟨m₀, hm₀⟩ := (hcovSpec p₀ hp₀).1
        refine ⟨Next, ⟨Function.update p₀ t m₀, Finset.mem_biUnion.mpr ⟨p₀, hp₀, by
          simp only [fib, hp₀, dite_true]; exact Finset.mem_image_of_mem _ hm₀⟩⟩, ?_, ?_, ?_⟩
        · intro Ŵ hŴ
          rcases Finset.mem_biUnion.mp hŴ with ⟨Ŵpre, hpre, hfib⟩
          simp only [fib, hpre, dite_true, Finset.mem_image] at hfib
          obtain ⟨M, hM, rfl⟩ := hfib
          refine ⟨fun r hr ↦ ?_, fun r hr ↦ ?_⟩
          · rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | heq
            · simpa [hlt.ne] using (hPval Ŵpre hpre).1 r hlt
            · subst heq; simpa using (hcovSpec Ŵpre hpre).2.1 M hM
          · rw [Function.update_of_ne (by omega)]
            exact (hPval Ŵpre hpre).2 r (Nat.le_of_succ_le hr)
        · intro W hW
          obtain ⟨Ŵpre, hpre, herr_pre⟩ := hPcov W hW
          obtain ⟨M, hM, hM_err⟩ := (hcovSpec Ŵpre hpre).2.2.1 (W t) (hW t ht_lt)
          refine ⟨Function.update Ŵpre t M, Finset.mem_biUnion.mpr ⟨Ŵpre, hpre, by
            simp only [fib, hpre, dite_true]; exact Finset.mem_image_of_mem _ hM⟩,
            fun r hr j ↦ ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | heq
          · have hf_eq := hfeat_lt r (lt_trans hlt ht_lt) (Function.update Ŵpre t M) Ŵpre
              (fun q hq ↦ Function.update_of_ne (lt_trans hq hlt).ne M Ŵpre) j
            rw [hf_eq, Function.update_of_ne hlt.ne]; exact herr_pre r hlt j
          · subst heq
            have hf_eq := hfeat_lt r ht_lt (Function.update Ŵpre r M) Ŵpre
              (fun q hq ↦ Function.update_of_ne hq.ne M Ŵpre) j
            rw [hf_eq, Function.update_self, ite_eq_left_iff.mpr fun hn ↦ absurd hpos hn]
            exact mul_le_mul_of_nonneg_left (hM_err j) (hc r ht_lt)
        · set E_t : ℝ := 384 * (A t / δ t) ^ 2 * L_log
          have hfib_le : ∀ Ŵpre ∈ Prev, ((fib Ŵpre).card : ℝ) ≤ Real.exp E_t := fun Ŵpre hpre ↦ by
            have hspec := hcovSpec Ŵpre hpre
            have himg : ((fib Ŵpre).card : ℝ) ≤ ((covOf Ŵpre hpre).card : ℝ) := by
              simp only [fib, hpre, dite_true]; exact_mod_cast Finset.card_image_le
            have hCpos : (0 : ℝ) < (covOf Ŵpre hpre).card := by exact_mod_cast hspec.1.card_pos
            have hlog_col : Real.log (2 * ((nCol t : ℝ) + 1) * ((s : ℝ) * (N : ℝ))) ≤ L_log :=
              Real.log_le_log (by positivity) (by
                have hcol : (nCol t : ℝ) ≤ mMax := by exact_mod_cast hmMax t ht_lt
                have hsN : (0 : ℝ) ≤ (s : ℝ) * (N : ℝ) := by positivity
                nlinarith)
            have hlog_le : Real.log ((covOf Ŵpre hpre).card : ℝ) ≤ E_t :=
              hspec.2.2.2.trans (mul_le_mul_of_nonneg_left hlog_col (by positivity))
            calc ((fib Ŵpre).card : ℝ) ≤ ((covOf Ŵpre hpre).card : ℝ) := himg
              _ = Real.exp (Real.log ((covOf Ŵpre hpre).card : ℝ)) := (Real.exp_log hCpos).symm
              _ ≤ Real.exp E_t := Real.exp_le_exp.mpr hlog_le
          have hbi : (Next.card : ℝ) ≤ ∑ Ŵpre ∈ Prev, ((fib Ŵpre).card : ℝ) := by
            exact_mod_cast (Finset.card_biUnion_le : Next.card ≤ _)
          rw [Finset.range_add_one, Finset.filter_insert,
            ite_eq_left_iff.mpr fun hn ↦ absurd hpos hn, Finset.sum_insert (by simp),
            add_comm, Real.exp_add]
          calc (Next.card : ℝ) ≤ (Prev.card : ℝ) * Real.exp E_t := by
                simpa using hbi.trans (Finset.sum_le_sum hfib_le)
            _ ≤ _ := mul_le_mul_of_nonneg_right hPcard (Real.exp_nonneg _)
      · refine ⟨Prev, hPne, fun Ŵ hm ↦ ⟨fun r hr ↦ ?_,
          fun r hr ↦ (hPval Ŵ hm).2 r (Nat.le_of_succ_le hr)⟩, fun W hW ↦ ?_, ?_⟩
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | heq
          · exact (hPval Ŵ hm).1 r hlt
          · subst heq; rw [(hPval Ŵ hm).2 r le_rfl, matrixTwoOneNorm_zero]; exact hBW r ht_lt
        · obtain ⟨Ŵ, hm, herr⟩ := hPcov W hW; refine ⟨Ŵ, hm, fun r hr j ↦ ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | heq
          · exact herr r hlt j
          · subst heq
            rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp hpos, (hPval Ŵ hm).2 r le_rfl, sub_zero]
            have ht_mem : r ∈ Finset.range S := Finset.mem_range.mpr ht_lt
            simp only [posS, Finset.mem_filter, ht_mem, true_and, not_and_or, not_lt] at hpos
            rcases hpos with hA0 | hc0
            · have hAB0 : B_Z r * B_W r = 0 :=
                le_antisymm hA0 (mul_nonneg (hBZ r ht_lt) (hBW r ht_lt))
              have hmul0 : ‖mulRightAct (feat r Ŵ j) (W r)‖ = 0 := le_antisymm
                ((norm_mulRightAct_le_twoOneNorm _ _).trans
                  ((mul_le_mul (hW r ht_lt) (hfeat_norm r ht_lt Ŵ (hPval Ŵ hm).1 j)
                    (norm_nonneg _) (hBW r ht_lt)).trans (by linarith))) (norm_nonneg _)
              rw [hmul0, mul_zero]
            · rw [le_antisymm hc0 (hc r ht_lt), zero_mul]
        · rw [Finset.range_add_one, Finset.filter_insert,
            ite_eq_right_iff.mpr fun hp ↦ absurd hp hpos]; exact hPcard
  obtain ⟨Net, hNe, hVal, hCov, hCard⟩ := hStepInd S le_rfl
  have hfilt_posS : (Finset.range S).filter (· ∈ posS) = posS := by ext t; simp [posS]
  rw [hfilt_posS] at hCard
  have hSopt_eq : S_opt = ∑ t ∈ Finset.range S, (B_Z t * B_W t * c t) ^ (2 / 3 : ℝ) := by
    refine Finset.sum_subset (Finset.filter_subset _ _) fun t ht hnot ↦ ?_
    have ht_lt := Finset.mem_range.mp ht
    simp only [posS, Finset.mem_filter, ht, true_and, not_and_or, not_lt] at hnot
    have h0 : B_Z t * B_W t * c t = 0 := by
      rcases hnot with hA0 | hc0
      · have hAB0 : B_Z t * B_W t = 0 := le_antisymm hA0 (mul_nonneg (hBZ t ht_lt) (hBW t ht_lt))
        rw [hAB0, zero_mul]
      · rw [le_antisymm hc0 (hc t ht_lt), mul_zero]
    rw [h0, Real.zero_rpow (by norm_num)]
  refine ⟨Net, hNe, hVal, fun W hW ↦ ?_, ?_⟩
  · obtain ⟨Ŵ, hm, herr⟩ := hCov W hW; refine ⟨Ŵ, hm, fun j ↦ ?_⟩
    calc ∑ t ∈ Finset.range S, c t * ‖mulRightAct (feat t Ŵ j) (W t - Ŵ t)‖
        ≤ ∑ t ∈ posS, c t * δ t := by
          rw [← hfilt_posS, Finset.sum_filter]
          exact Finset.sum_le_sum fun t ht ↦ herr t (Finset.mem_range.mp ht) j
      _ ≤ ε := by
          by_cases hne : posS.Nonempty
          · simp only [δ, hne, ↓reduceIte]
            exact (lagrangian_optimal_allocation hne (fun i hi ↦ (Finset.mem_filter.mp hi).2.1)
              (fun i hi ↦ (Finset.mem_filter.mp hi).2.2) hε).2.1.le
          · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]; exact hε.le
  · have hpos_card : (0 : ℝ) < Net.card := by exact_mod_cast hNe.card_pos
    refine ((Real.log_le_log hpos_card hCard).trans_eq (Real.log_exp _)).trans ?_
    by_cases hne : posS.Nonempty
    · simp only [δ, hne, ↓reduceIte]
      have hopt := (lagrangian_optimal_allocation hne (fun i hi ↦ (Finset.mem_filter.mp hi).2.1)
        (fun i hi ↦ (Finset.mem_filter.mp hi).2.2) hε).2.2
      rw [← Finset.sum_mul, ← Finset.mul_sum, hopt]
      dsimp only [S_opt] at hSopt_eq; rw [hSopt_eq]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty, ← hSopt_eq]
      have hS0 : S_opt = 0 := by simp [S_opt, Finset.not_nonempty_iff_eq_empty.mp hne]
      rw [hS0]; positivity

private lemma div_mod_mul_add {B : ℕ} (hB : 0 < B) (k : ℕ) (b : Fin B) :
    (k * B + b.val) / B = k ∧ (⟨(k * B + b.val) % B, Nat.mod_lt _ hB⟩ : Fin B) = b :=
  ⟨by rw [mul_comm, Nat.mul_add_div hB, Nat.div_eq_of_lt b.isLt, add_zero],
    Fin.ext (by dsimp; rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt b.isLt])⟩

private lemma sum_range_mul_eq_sum_product {B : ℕ} (hB : 0 < B) (K : ℕ) (f : ℕ → Fin B → ℝ) :
    ∑ t ∈ Finset.range (K * B), f (t / B) ⟨t % B, Nat.mod_lt t hB⟩ =
      ∑ k ∈ Finset.range K, ∑ b : Fin B, f k b := by
  rw [← Finset.sum_product']
  refine Finset.sum_bij (fun t _ ↦ (t / B, ⟨t % B, Nat.mod_lt t hB⟩))
    (fun t ht ↦ Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul hB).mpr (Finset.mem_range.mp ht)),
        Finset.mem_univ _⟩)
    (fun t₁ _ t₂ _ heq ↦ by
      have h1 := congr_arg Prod.fst heq
      have h2 := congr_arg (fun p : ℕ × Fin B ↦ p.2.val) heq; dsimp at h1 h2
      calc t₁ = B * (t₁ / B) + t₁ % B := (Nat.div_add_mod t₁ B).symm
        _ = B * (t₂ / B) + t₂ % B := by rw [h1, h2]
        _ = t₂ := Nat.div_add_mod t₂ B)
    (fun ⟨k, b⟩ hkb ↦ ⟨k * B + b.val, Finset.mem_range.mpr (by
      have hk := Finset.mem_range.mp (Finset.mem_product.mp hkb).1; nlinarith [b.isLt]), by
      obtain ⟨h1, h2⟩ := div_mod_mul_add hB k b; exact Prod.ext h1 h2⟩)
    (fun _ _ ↦ rfl)

/-- **Finite-depth foundation model covering theorem.** -/
theorem foundation_model_finite_depth_covering {s n m B N : ℕ} (hs : 0 < s) (hN : 0 < N)
    (spec : LayerStability s n m B) (K : ℕ)
    {B_Z B_W : ℕ → Fin B → ℝ} {M₁ : ℕ → ℝ} {M₂ : ℕ → Fin B → ℝ} {M₃ : ℕ → ℝ}
    (hBZ : ∀ k < K, ∀ b, 0 ≤ B_Z k b) (hBW : ∀ k < K, ∀ b, 0 ≤ B_W k b)
    (hM₁_nn : ∀ k < K, 0 ≤ M₁ k) (hM₂_nn : ∀ k < K, ∀ b, 0 ≤ M₂ k b)
    (hM₃_nn : ∀ k < K, 0 ≤ M₃ k) (Z_sample : Fin N → BatchAct s n)
    (hA1 : ∀ k < K, ∀ b : Fin B, ∀ W : ℕ → LayerBlocks B n m,
      (∀ r < k, ∀ b', matrixTwoOneNorm (W r b') ≤ B_W r b') →
      ∀ j : Fin N, ‖spec.g b (evalLayers spec.T k (Z_sample j) W)‖ ≤ B_Z k b)
    (hA2 : ∀ k < K, ∀ W Ŵ : LayerBlocks B n m,
      (∀ b, matrixTwoOneNorm (W b) ≤ B_W k b) → (∀ b, matrixTwoOneNorm (Ŵ b) ≤ B_W k b) →
      spec.M₁ k W Ŵ ≤ M₁ k ∧ (∀ b, 0 ≤ spec.M₂ k b W Ŵ ∧ spec.M₂ k b W Ŵ ≤ M₂ k b) ∧
      spec.M₃ k W ≤ M₃ k) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : Finset (BatchAct s n → BatchAct s n),
      C.Nonempty ∧ IsEmpiricalNet (finiteDepthClass spec.T B_W K) ε Z_sample C ∧
      Real.log (C.card : ℝ) ≤
        384 * (finiteDepthComplexity B B_Z B_W M₁ M₂ M₃ K / ε ^ 2) *
          Real.log (2 * ((m : ℝ) + 1) * ((s : ℝ) * (N : ℝ))) := by
  classical
  have hlog_nn : 0 ≤ Real.log (2 * ((m : ℝ) + 1) * ((s : ℝ) * (N : ℝ))) := by
    simpa [Nat.cast_mul] using log_two_add_one_mul_nonneg m (s * N) (Nat.mul_pos hs hN)
  rcases Nat.eq_zero_or_pos B with rfl | hB
  · let f₀ : BatchAct s n → BatchAct s n := fun Z ↦ evalLayers spec.T K Z 0
    refine ⟨{f₀}, Finset.singleton_nonempty f₀, ⟨fun g hg ↦ ?_, fun f hf ↦ ?_⟩, ?_⟩
    · rw [Finset.mem_singleton.mp (Finset.mem_coe.mp hg)]; exact ⟨0, fun _ _ b ↦ Fin.elim0 b, rfl⟩
    · obtain ⟨W, hW, rfl⟩ := hf; refine ⟨f₀, Finset.mem_singleton_self f₀, fun j ↦ ?_⟩
      have h0 : ‖evalLayers spec.T K (Z_sample j) W - evalLayers spec.T K (Z_sample j) 0‖ ≤ 0 := by
        simpa using evalLayers_sub_norm_le_sum spec K (Z_sample j) W 0 (M₂b := fun _ _ ↦ 0)
          (fun k hk ↦ (hA2 k hk (W k) 0 (hW k hk) (fun b ↦ Fin.elim0 b)).1)
          (fun _ _ b ↦ Fin.elim0 b)
          (fun k hk ↦ (hA2 k hk (W k) 0 (hW k hk) (fun b ↦ Fin.elim0 b)).2.2)
          hM₁_nn (fun _ _ b ↦ Fin.elim0 b) hM₃_nn
      exact h0.trans hε.le
    · simp only [Finset.card_singleton, Nat.cast_one, Real.log_one, finiteDepthComplexity,
        Finset.univ_eq_empty, Finset.sum_empty, mul_zero]; positivity
  let decode : (ℕ → Matrix (Fin n) (Fin m) ℝ) → (ℕ → LayerBlocks B n m) :=
    fun X k b ↦ X (k * B + b.val)
  let bOf : ℕ → Fin B := fun t ↦ ⟨t % B, Nat.mod_lt t hB⟩
  let encode : (ℕ → LayerBlocks B n m) → (ℕ → Matrix (Fin n) (Fin m) ℝ) :=
    fun W t ↦ W (t / B) (bOf t)
  let α : ℕ → ℝ := fun k ↦ M₁ k * ∏ j ∈ Finset.Ico (k + 1) K, M₃ j
  let feat : ℕ → (ℕ → Matrix (Fin n) (Fin m) ℝ) → Fin N → BatchAct s n :=
    fun t X j ↦ spec.g (bOf t) (evalLayers spec.T (t / B) (Z_sample j) (decode X))
  have hfeat_lt : ∀ t < K * B, ∀ X₁ X₂ : ℕ → Matrix (Fin n) (Fin m) ℝ,
      (∀ r < t, X₁ r = X₂ r) → ∀ j, feat t X₁ j = feat t X₂ j := fun t _ X₁ X₂ h j ↦ by
    dsimp only [feat]; congr 1
    refine evalLayers_congr_lt spec.T _ fun k hk ↦ funext fun b ↦ h (k * B + b.val) ?_
    have : (k + 1) * B ≤ (t / B) * B := Nat.mul_le_mul_right B (Nat.succ_le_of_lt hk)
    linarith [b.isLt, Nat.div_mul_le_self t B]
  obtain ⟨Net, hNe, hVal, hCov, hLog⟩ := exists_step_tree_cover hs hN (mMax := m)
    (nRow := fun _ ↦ n) (nCol := fun _ ↦ m) (fun _ _ ↦ le_rfl) feat hfeat_lt
    (B_Z := fun t ↦ B_Z (t / B) (bOf t)) (B_W := fun t ↦ B_W (t / B) (bOf t))
    (c := fun t ↦ α (t / B) * M₂ (t / B) (bOf t))
    (fun t ht ↦ hBZ _ ((Nat.div_lt_iff_lt_mul hB).mpr ht) _)
    (fun t ht ↦ hBW _ ((Nat.div_lt_iff_lt_mul hB).mpr ht) _)
    (fun t ht ↦ by
      have hk := (Nat.div_lt_iff_lt_mul hB).mpr ht
      exact mul_nonneg (mul_nonneg (hM₁_nn _ hk)
        (Finset.prod_nonneg fun j hj ↦ hM₃_nn j (Finset.mem_Ico.mp hj).2)) (hM₂_nn _ hk _))
    (fun t ht X hX j ↦ hA1 _ ((Nat.div_lt_iff_lt_mul hB).mpr ht) _ (decode X)
      (fun r hr b' ↦ by
        have hlt : r * B + b'.val < t := by
          have : (r + 1) * B ≤ (t / B) * B := Nat.mul_le_mul_right B (Nat.succ_le_of_lt hr)
          linarith [b'.isLt, Nat.div_mul_le_self t B]
        obtain ⟨hd, hm⟩ := div_mod_mul_add hB r b'
        simpa [decode, bOf, hd, hm] using hX (r * B + b'.val) hlt) j) hε
  have hdec_val : ∀ X ∈ Net, ∀ k < K, ∀ b, matrixTwoOneNorm (decode X k b) ≤ B_W k b :=
    fun X hX k hk b ↦ by
      obtain ⟨hd, hm⟩ := div_mod_mul_add hB k b
      simpa [decode, bOf, hd, hm] using (hVal X hX).1 (k * B + b.val) (by nlinarith [b.isLt])
  let C := Net.image fun X Z ↦ evalLayers spec.T K Z (decode X)
  refine ⟨C, hNe.image _, ⟨fun g hg ↦ ?_, fun f hf ↦ ?_⟩, ?_⟩
  · rcases Finset.mem_image.mp (Finset.mem_coe.mp hg) with ⟨X, hX, rfl⟩
    exact ⟨decode X, hdec_val X hX, rfl⟩
  · obtain ⟨W, hW, rfl⟩ := hf
    obtain ⟨X, hX, herr⟩ := hCov (encode W) fun t ht ↦
      hW _ ((Nat.div_lt_iff_lt_mul hB).mpr ht) _
    refine ⟨_, Finset.mem_image_of_mem _ hX, fun j ↦ ?_⟩
    have hrec := evalLayers_sub_norm_le_sum spec K (Z_sample j) W (decode X)
      (fun k hk ↦ (hA2 k hk (W k) (decode X k) (hW k hk) (hdec_val X hX k hk)).1)
      (fun k hk b ↦ ((hA2 k hk (W k) (decode X k) (hW k hk) (hdec_val X hX k hk)).2.1 b).2)
      (fun k hk ↦ (hA2 k hk (W k) (decode X k) (hW k hk) (hdec_val X hX k hk)).2.2)
      hM₁_nn (fun k hk b ↦ ((hA2 k hk (W k) (decode X k) (hW k hk) (hdec_val X hX k hk)).2.1 b).1)
      hM₃_nn
    refine hrec.trans ((le_of_eq ?_).trans (herr j))
    symm
    have hrew : ∀ t : ℕ, α (t / B) * M₂ (t / B) (bOf t) *
        ‖mulRightAct (feat t X j) (encode W t - X t)‖ =
        α (t / B) * M₂ (t / B) (bOf t) *
          ‖mulRightAct (spec.g (bOf t) (evalLayers spec.T (t / B) (Z_sample j) (decode X)))
            (W (t / B) (bOf t) - decode X (t / B) (bOf t))‖ := fun t ↦ by
      have hdivmod : t / B * B + (bOf t).val = t := by
        dsimp [bOf]; rw [mul_comm, Nat.div_add_mod]
      simp only [feat, encode, decode, hdivmod]
    simp_rw [hrew]
    rw [sum_range_mul_eq_sum_product hB K (fun k b ↦
      α k * M₂ k b * ‖mulRightAct (spec.g b (evalLayers spec.T k (Z_sample j) (decode X)))
        (W k b - decode X k b)‖)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_
    dsimp only [α]; ring
  · have hpos : (0 : ℝ) < C.card := by exact_mod_cast (hNe.image _).card_pos
    have hcard : (C.card : ℝ) ≤ Net.card := by
      exact_mod_cast (Finset.card_image_le : C.card ≤ Net.card)
    have hSumEq : ∑ t ∈ Finset.range (K * B),
        (B_Z (t / B) (bOf t) * B_W (t / B) (bOf t) * (α (t / B) * M₂ (t / B) (bOf t))) ^
          (2 / 3 : ℝ) =
        ∑ k ∈ Finset.range K, (M₁ k) ^ (2 / 3 : ℝ) *
          (∏ j ∈ Finset.Ico (k + 1) K, M₃ j) ^ (2 / 3 : ℝ) *
          ∑ b : Fin B, (B_Z k b * B_W k b * M₂ k b) ^ (2 / 3 : ℝ) := by
      rw [sum_range_mul_eq_sum_product hB K
        (fun k b ↦ (B_Z k b * B_W k b * (α k * M₂ k b)) ^ (2 / 3 : ℝ))]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_lt := Finset.mem_range.mp hk
      have hp_nn : 0 ≤ ∏ j ∈ Finset.Ico (k + 1) K, M₃ j :=
        Finset.prod_nonneg fun j hj ↦ hM₃_nn j (Finset.mem_Ico.mp hj).2
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_
      have hBZW := mul_nonneg (mul_nonneg (hBZ k hk_lt b) (hBW k hk_lt b)) (hM₂_nn k hk_lt b)
      rw [← Real.mul_rpow (hM₁_nn k hk_lt) hp_nn,
        ← Real.mul_rpow (mul_nonneg (hM₁_nn k hk_lt) hp_nn) hBZW]
      congr 1; dsimp [α]; ring
    exact (Real.log_le_log hpos hcard).trans (by simpa [hSumEq, finiteDepthComplexity] using hLog)

/-- Telescoping bound on layer increments over `Finset.Ico K L`. -/
theorem norm_evalLayers_sub_le_Ico {s n : ℕ} {Param : Type*}
    (T : ℕ → BatchAct s n → Param → BatchAct s n) {Z : BatchAct s n} {W : ℕ → Param}
    {δ : ℕ → ℝ} {K L : ℕ} (hKL : K ≤ L)
    (hstep : ∀ k, K ≤ k → k < L → ‖evalLayers T (k + 1) Z W - evalLayers T k Z W‖ ≤ δ k) :
    ‖evalLayers T L Z W - evalLayers T K Z W‖ ≤ ∑ k ∈ Finset.Ico K L, δ k := by
  induction L, hKL using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.sum_Ico_succ_top hm]
    linarith [ih fun k h1 h2 ↦ hstep k h1 (Nat.lt_succ_of_lt h2),
      hstep m hm (Nat.lt_succ_self m), norm_sub_le_norm_sub_add_norm_sub
        (evalLayers T (m + 1) Z W) (evalLayers T m Z W) (evalLayers T K Z W)]

/-- **Infinite-depth limit architecture covering theorem.** -/
theorem foundation_model_limit_covering {s n m B N : ℕ} (hs : 0 < s) (hN : 0 < N)
    (spec : LayerStability s n m B)
    {B_Z B_W : ℕ → Fin B → ℝ} {M₁ : ℕ → ℝ} {M₂ : ℕ → Fin B → ℝ} {M₃ : ℕ → ℝ} {C_F : ℝ}
    (hBZ : ∀ k b, 0 ≤ B_Z k b) (hBW : ∀ k b, 0 ≤ B_W k b) (hM₁_nn : ∀ k, 0 ≤ M₁ k)
    (hM₂_nn : ∀ k b, 0 ≤ M₂ k b) (hM₃_nn : ∀ k, 0 ≤ M₃ k) (Z_sample : Fin N → BatchAct s n)
    (hA1 : ∀ k b (W : ℕ → LayerBlocks B n m),
      (∀ r < k, ∀ b', matrixTwoOneNorm (W r b') ≤ B_W r b') →
      ∀ j : Fin N, ‖spec.g b (evalLayers spec.T k (Z_sample j) W)‖ ≤ B_Z k b)
    (hA2 : ∀ k (W Ŵ : LayerBlocks B n m),
      (∀ b, matrixTwoOneNorm (W b) ≤ B_W k b) → (∀ b, matrixTwoOneNorm (Ŵ b) ≤ B_W k b) →
      spec.M₁ k W Ŵ ≤ M₁ k ∧ (∀ b, 0 ≤ spec.M₂ k b W Ŵ ∧ spec.M₂ k b W Ŵ ≤ M₂ k b) ∧
      spec.M₃ k W ≤ M₃ k)
    (hCF : ∀ K, finiteDepthComplexity B B_Z B_W M₁ M₂ M₃ K ≤ C_F)
    {δ : ℕ → ℝ} (hδ_sum : Summable δ) (hδ_nn : ∀ k, 0 ≤ δ k)
    (htail : ∀ (W : ℕ → LayerBlocks B n m),
      (∀ k b, matrixTwoOneNorm (W k b) ≤ B_W k b) → ∀ k (j : Fin N),
      ‖evalLayers spec.T (k + 1) (Z_sample j) W - evalLayers spec.T k (Z_sample j) W‖ ≤ δ k)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : Finset (BatchAct s n → BatchAct s n),
      C.Nonempty ∧
      IsExternalEmpiricalNet (infiniteDepthLimitClass spec.T B_W Z_sample) ε Z_sample C ∧
      Real.log (C.card : ℝ) ≤
        1536 * (C_F / ε ^ 2) * Real.log (2 * ((m : ℝ) + 1) * ((s : ℝ) * (N : ℝ))) := by
  have hev : ∀ᶠ K in atTop, (∑' k, δ k) - ∑ k ∈ Finset.range K, δ k < ε / 2 := by
    have hmem : Iio (ε / 2) ∈ 𝓝 ((∑' k, δ k) - ∑' k, δ k) := by
      rw [sub_self]; exact Iio_mem_nhds (half_pos hε)
    exact (tendsto_const_nhds.sub hδ_sum.hasSum.tendsto_sum_nat) hmem
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp hev
  obtain ⟨C, hCne, hCcov, hClog⟩ := foundation_model_finite_depth_covering hs hN spec K₀
    (fun k _ ↦ hBZ k) (fun k _ ↦ hBW k) (fun k _ ↦ hM₁_nn k) (fun k _ ↦ hM₂_nn k)
    (fun k _ ↦ hM₃_nn k) Z_sample (fun k _ ↦ hA1 k) (fun k _ ↦ hA2 k) (half_pos hε)
  refine ⟨C, hCne, fun f hf ↦ ?_, ?_⟩
  · obtain ⟨W, hW, hlim⟩ := hf
    obtain ⟨g, hgC, hg_err⟩ := hCcov.2 (fun Z ↦ evalLayers spec.T K₀ Z W) ⟨W, fun k _ ↦ hW k, rfl⟩
    refine ⟨g, hgC, fun j ↦ ?_⟩
    have htail_lim : ‖f (Z_sample j) - evalLayers spec.T K₀ (Z_sample j) W‖ ≤ ε / 2 :=
      le_of_tendsto ((hlim j).sub tendsto_const_nhds).norm (eventually_atTop.mpr ⟨K₀, fun L hL ↦ by
        have h1 := norm_evalLayers_sub_le_Ico spec.T hL fun k _ _ ↦ htail W hW k j
        have h2 := Finset.sum_range_add_sum_Ico δ hL
        have h3 := hδ_sum.sum_le_tsum (Finset.range L) fun k _ ↦ hδ_nn k
        linarith [hK₀ K₀ le_rfl]⟩)
    linarith [norm_sub_le_norm_sub_add_norm_sub (f (Z_sample j))
      (evalLayers spec.T K₀ (Z_sample j) W) (g (Z_sample j)), hg_err j]
  · have hlog_nn : 0 ≤ Real.log (2 * ((m : ℝ) + 1) * ((s : ℝ) * (N : ℝ))) := by
      simpa [Nat.cast_mul] using log_two_add_one_mul_nonneg m (s * N) (Nat.mul_pos hs hN)
    exact hClog.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (hCF K₀) (by positivity)) (by norm_num)) hlog_nn).trans_eq
      (by ring))

/-- **Infinite-depth union covering theorem** for $\bigcup_{K \ge 1} \mathcal{F}_K$. -/
theorem foundation_model_union_covering {s n m B N : ℕ} (hs : 0 < s) (hN : 0 < N)
    (spec : LayerStability s n m B)
    {B_Z B_W : ℕ → Fin B → ℝ} {M₁ : ℕ → ℝ} {M₂ : ℕ → Fin B → ℝ} {M₃ : ℕ → ℝ} {C_F : ℝ}
    (hBZ : ∀ k b, 0 ≤ B_Z k b) (hBW : ∀ k b, 0 ≤ B_W k b) (hM₁_nn : ∀ k, 0 ≤ M₁ k)
    (hM₂_nn : ∀ k b, 0 ≤ M₂ k b) (hM₃_nn : ∀ k, 0 ≤ M₃ k) (Z_sample : Fin N → BatchAct s n)
    (hA1 : ∀ k b (W : ℕ → LayerBlocks B n m),
      (∀ r < k, ∀ b', matrixTwoOneNorm (W r b') ≤ B_W r b') →
      ∀ j : Fin N, ‖spec.g b (evalLayers spec.T k (Z_sample j) W)‖ ≤ B_Z k b)
    (hA2 : ∀ k (W Ŵ : LayerBlocks B n m),
      (∀ b, matrixTwoOneNorm (W b) ≤ B_W k b) → (∀ b, matrixTwoOneNorm (Ŵ b) ≤ B_W k b) →
      spec.M₁ k W Ŵ ≤ M₁ k ∧ (∀ b, 0 ≤ spec.M₂ k b W Ŵ ∧ spec.M₂ k b W Ŵ ≤ M₂ k b) ∧
      spec.M₃ k W ≤ M₃ k)
    (hCF : ∀ K, finiteDepthComplexity B B_Z B_W M₁ M₂ M₃ K ≤ C_F)
    {δ : ℕ → ℝ} (hδ_sum : Summable δ) (hδ_nn : ∀ k, 0 ≤ δ k)
    (htail : ∀ (W : ℕ → LayerBlocks B n m) (K : ℕ),
      (∀ k < K, ∀ b, matrixTwoOneNorm (W k b) ≤ B_W k b) → ∀ k < K, ∀ (j : Fin N),
      ‖evalLayers spec.T (k + 1) (Z_sample j) W - evalLayers spec.T k (Z_sample j) W‖ ≤ δ k)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (K_ε : ℕ) (C : Finset (BatchAct s n → BatchAct s n)),
      1 ≤ K_ε ∧ C.Nonempty ∧
      IsEmpiricalNet (infiniteDepthUnionClass spec.T B_W) ε Z_sample C ∧
      Real.log (C.card : ℝ) ≤ Real.log (K_ε : ℝ) +
        1536 * (C_F / ε ^ 2) * Real.log (2 * ((m : ℝ) + 1) * ((s : ℝ) * (N : ℝ))) := by
  classical
  have hlog_nn : 0 ≤ Real.log (2 * ((m : ℝ) + 1) * ((s : ℝ) * (N : ℝ))) := by
    simpa [Nat.cast_mul] using log_two_add_one_mul_nonneg m (s * N) (Nat.mul_pos hs hN)
  have hev : ∀ᶠ K in atTop, (∑' k, δ k) - ∑ k ∈ Finset.range K, δ k < ε / 2 := by
    have hmem : Iio (ε / 2) ∈ 𝓝 ((∑' k, δ k) - ∑' k, δ k) := by
      rw [sub_self]; exact Iio_mem_nhds (half_pos hε)
    exact (tendsto_const_nhds.sub hδ_sum.hasSum.tendsto_sum_nat) hmem
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp hev
  let K_ε := max 1 K₀; have hK1 : 1 ≤ K_ε := le_max_left 1 K₀
  have htail_Kε := (hK₀ K_ε (le_max_right 1 K₀)).le
  set B_exp : ℝ := 1536 * (C_F / ε ^ 2) * Real.log (2 * ((m : ℝ) + 1) * ((s : ℝ) * (N : ℝ)))
  have hcov_each : ∀ K : ℕ, ∃ CK : Finset (BatchAct s n → BatchAct s n),
      CK.Nonempty ∧ IsEmpiricalNet (finiteDepthClass spec.T B_W K) (ε / 2) Z_sample CK ∧
      (CK.card : ℝ) ≤ Real.exp B_exp := fun K ↦ by
    obtain ⟨CK, hne, hcov, hlog⟩ := foundation_model_finite_depth_covering hs hN spec K
      (fun k _ ↦ hBZ k) (fun k _ ↦ hBW k) (fun k _ ↦ hM₁_nn k) (fun k _ ↦ hM₂_nn k)
      (fun k _ ↦ hM₃_nn k) Z_sample (fun k _ ↦ hA1 k) (fun k _ ↦ hA2 k) (half_pos hε)
    have hpos : (0 : ℝ) < CK.card := by exact_mod_cast hne.card_pos
    have hle : Real.log (CK.card : ℝ) ≤ B_exp :=
      hlog.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (hCF K) (by positivity)) (by norm_num)) hlog_nn).trans_eq
        (by dsimp only [B_exp]; ring))
    exact ⟨CK, hne, hcov, (Real.exp_log hpos).symm ▸ Real.exp_le_exp.mpr hle⟩
  choose CK hCK_ne hCK_cov hCK_card using hcov_each
  let C := (Finset.Icc 1 K_ε).biUnion CK
  obtain ⟨g₁, hg₁⟩ := hCK_ne 1
  have hCne : C.Nonempty := ⟨g₁, Finset.mem_biUnion.mpr ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hK1⟩, hg₁⟩⟩
  refine ⟨K_ε, C, hK1, hCne, ⟨fun g hg ↦ ?_, fun f hf ↦ ?_⟩, ?_⟩
  · rcases Finset.mem_biUnion.mp (Finset.mem_coe.mp hg) with ⟨K, hKm, hgK⟩
    exact Set.mem_iUnion₂.mpr ⟨K, (Finset.mem_Icc.mp hKm).1, (hCK_cov K).1 hgK⟩
  · rcases Set.mem_iUnion₂.mp hf with ⟨K, hK_ge1, hfK⟩
    by_cases hle : K ≤ K_ε
    · obtain ⟨g, hg, herr⟩ := (hCK_cov K).2 f hfK
      exact ⟨g, Finset.mem_biUnion.mpr ⟨K, Finset.mem_Icc.mpr ⟨hK_ge1, hle⟩, hg⟩,
        fun j ↦ (herr j).trans (by linarith)⟩
    · push Not at hle; obtain ⟨W, hW, rfl⟩ := hfK
      obtain ⟨g, hg, herr⟩ := (hCK_cov K_ε).2 (fun Z ↦ evalLayers spec.T K_ε Z W)
        ⟨W, fun k hk ↦ hW k (lt_trans hk hle), rfl⟩
      refine ⟨g, Finset.mem_biUnion.mpr ⟨K_ε, Finset.mem_Icc.mpr ⟨hK1, le_rfl⟩, hg⟩, fun j ↦ ?_⟩
      have h1 := norm_evalLayers_sub_le_Ico spec.T hle.le fun k _ hk ↦ htail W K hW k hk j
      have h2 := Finset.sum_range_add_sum_Ico δ hle.le
      have h3 := hδ_sum.sum_le_tsum (Finset.range K) fun k _ ↦ hδ_nn k
      linarith [norm_sub_le_norm_sub_add_norm_sub (evalLayers spec.T K (Z_sample j) W)
        (evalLayers spec.T K_ε (Z_sample j) W) (g (Z_sample j)), herr j]
  · have hpos : (0 : ℝ) < C.card := by exact_mod_cast hCne.card_pos
    have hKpos : (0 : ℝ) < K_ε := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
    have hbi : (C.card : ℝ) ≤ (K_ε : ℝ) * Real.exp B_exp := by
      have h1 : (C.card : ℝ) ≤ ∑ K ∈ Finset.Icc 1 K_ε, ((CK K).card : ℝ) := by
        exact_mod_cast (Finset.card_biUnion_le : C.card ≤ _)
      have hcard_Icc : (Finset.Icc 1 K_ε).card = K_ε := by simp
      calc (C.card : ℝ) ≤ ∑ _K ∈ Finset.Icc 1 K_ε, Real.exp B_exp :=
            h1.trans (Finset.sum_le_sum fun K _ ↦ hCK_card K)
        _ = (K_ε : ℝ) * Real.exp B_exp := by rw [Finset.sum_const, nsmul_eq_mul, hcard_Icc]
    exact (Real.log_le_log hpos hbi).trans_eq
      (by rw [Real.log_mul hKpos.ne' (Real.exp_pos _).ne', Real.log_exp])

end Papers.arxiv_2604_24037
