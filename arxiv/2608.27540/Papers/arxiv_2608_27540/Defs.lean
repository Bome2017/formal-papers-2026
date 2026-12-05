module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael I. Ivanitskiy, John Jasper, Emily
   J. King, Dustin G. Mixon, "Towards a mathematical theory of superposition", arXiv:2608.27540
   (v1), https://arxiv.org/abs/2608.27540v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.BarronRidge
public import PaperLib.Analysis.EquiangularTightFrame.Basic
public import PaperLib.Analysis.OperatorSpace.Defs
public import PaperLib.LinearAlgebra.Matrix.DiagDominant

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Finset.Powerset

/-!
# Core Definitions and Elementary Properties for Superposition

Foundational definitions and elementary properties for the support-recovery model of
superposition in `arXiv:2608.27540v1` ("Towards a mathematical theory of superposition"):
vector ReLU, sparsity, dictionary coherence, centeredness, tight-frame painless reconstruction,
the Welch–Rankin lower bound, top-`k` entry sums `\Sigma^{(k)}`, Tropp's Babel function, and
the worst-case sparsity thresholds `k(W)` and `k'(W)`.

## Main declarations

- `Papers.arxiv_2608_27540.reluVec`, `relu_superposition_smul`: componentwise ReLU and positive
  homogeneity under weight/bias rescaling (Sections 1.2 & 2.2).
- `Papers.arxiv_2608_27540.sparsity`, `coherence`, `minSqNorm`, `IsCentered`: sparsity,
  coherence, minimum squared column norm, and centeredness (Sections 1.2 & 3).
- `Papers.arxiv_2608_27540.painless_reconstruction`, `welch_rankin_bound`: tight-frame
  reconstruction and the Welch–Rankin lower bound (Section 1.2).
- `Papers.arxiv_2608_27540.topKSum`, `babelFun`, `kSuperpos`, `kDiagDom`: top-`k` sum
  `\Sigma^{(k)}`, Babel function `\mu_1^{(k)}`, and worst-case superposition / diagonal-dominance
  thresholds `k(W)` and `k'(W)` (Section 4).

## Source correspondence

From `superposition.tex` (`arXiv:2608.27540v1`):
- Section 1.2 (lines 188–235): tight frames, painless reconstruction, coherence, Welch–Rankin
  bound, sparsity, ReLU.
- Section 2.2 & Figure captions (lines 270–378): support recovery and positive homogeneity of ReLU.
- Section 4 (lines 491–618): `k(W)`, `\Sigma^{(k)}`, strict diagonal dominance, `k'(W)`,
  Tropp's Babel function `\mu_1^{(k)}(W)`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_27540

open Matrix Real
open scoped InnerProductSpace

/-! ### Componentwise ReLU, Sparsity, Coherence, and Centeredness -/

section BasicDefs

/-- Componentwise ReLU map `v ↦ (max 0 (v i))_i` on `Fin n → ℝ`. -/
def reluVec {n : ℕ} (v : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ Real.relu (v i)

/-- Definitional unfolding of `reluVec`. -/
theorem reluVec_def {n : ℕ} (v : Fin n → ℝ) : reluVec v = fun i ↦ Real.relu (v i) := by rfl

@[simp]
theorem reluVec_apply {n : ℕ} (v : Fin n → ℝ) (i : Fin n) :
    reluVec v i = Real.relu (v i) := by rfl

/-- Every coordinate of `reluVec v` is nonnegative. -/
theorem reluVec_nonneg {n : ℕ} (v : Fin n → ℝ) (i : Fin n) : 0 ≤ reluVec v i :=
  Real.relu_nonneg (v i)

/-- Positive homogeneity of `reluVec`. -/
theorem reluVec_smul_of_nonneg {n : ℕ} {c : ℝ} (hc : 0 ≤ c) (v : Fin n → ℝ) :
    reluVec (c • v) = c • reluVec v := by
  ext i
  exact Real.relu_smul_of_nonneg hc (v i)

/-- Support of `reluVec v` consists of indices with strictly positive entry. -/
theorem support_reluVec {n : ℕ} (v : Fin n → ℝ) :
    Function.support (reluVec v) = {i : Fin n | 0 < v i} := by
  ext i
  simp only [Function.mem_support, reluVec_apply, Set.mem_ofPred_eq]
  constructor
  · intro h
    by_contra hle
    exact h (Real.relu_of_nonpos (not_lt.mp hle))
  · intro h
    rw [Real.relu_of_nonneg h.le]
    exact h.ne'

/-- Positive homogeneity in the superposition model: rescaling `(W, b)` to `(√α • W, α • b)`
for `α ≥ 0` scales `ReLU(Wᵀ W x + b)` by `α` and preserves its support when `0 < α`. -/
theorem relu_superposition_smul {d n : ℕ} {α : ℝ} (hα : 0 ≤ α) (W : Matrix (Fin d) (Fin n) ℝ)
    (b x : Fin n → ℝ) :
    reluVec (((√α • W)ᵀ * (√α • W)) *ᵥ x + α • b) = α • reluVec ((Wᵀ * W) *ᵥ x + b) := by
  have hsq : (√α • W)ᵀ * (√α • W) = α • (Wᵀ * W) := by
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Real.mul_self_sqrt hα]
  rw [hsq, Matrix.smul_mulVec, ← smul_add, reluVec_smul_of_nonneg hα]

/-- Sparsity `‖x‖₀` of `x : Fin n → ℝ`, defined as the cardinality of its support. -/
noncomputable def sparsity {n : ℕ} (x : Fin n → ℝ) : ℕ :=
  (Finset.univ.filter fun i ↦ x i ≠ 0).card

/-- Definitional unfolding of `sparsity`. -/
theorem sparsity_def {n : ℕ} (x : Fin n → ℝ) :
    sparsity x = (Finset.univ.filter fun i ↦ x i ≠ 0).card := by rfl

/-- `sparsity x` equals `ncard (Function.support x)`. -/
theorem sparsity_eq_ncard {n : ℕ} (x : Fin n → ℝ) :
    sparsity x = (Function.support x).ncard := by
  rw [sparsity_def, ← Set.ncard_coe_finset]
  congr 1
  ext i
  simp [Function.mem_support]

/-- Every `x : Fin n → ℝ` has sparsity at most `n`. -/
theorem sparsity_le {n : ℕ} (x : Fin n → ℝ) : sparsity x ≤ n := by
  simpa [sparsity_def] using
    Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun i ↦ x i ≠ 0)

/-- The zero vector has sparsity `0`. -/
@[simp]
theorem sparsity_zero {n : ℕ} : sparsity (0 : Fin n → ℝ) = 0 := by
  simp [sparsity_def]

/-- Binary `{0, 1}`-valued vector supported on a finite subset `S : Finset (Fin n)`. -/
def indicatorVec {n : ℕ} (S : Finset (Fin n)) : Fin n → ℝ :=
  fun i ↦ if i ∈ S then 1 else 0

/-- Definitional unfolding of `indicatorVec`. -/
theorem indicatorVec_def {n : ℕ} (S : Finset (Fin n)) :
    indicatorVec S = fun i ↦ if i ∈ S then 1 else 0 := by rfl

@[simp]
theorem indicatorVec_apply {n : ℕ} (S : Finset (Fin n)) (i : Fin n) :
    indicatorVec S i = if i ∈ S then 1 else 0 := by rfl

theorem indicatorVec_mem_zero_one {n : ℕ} (S : Finset (Fin n)) (i : Fin n) :
    indicatorVec S i = 0 ∨ indicatorVec S i = 1 := by
  by_cases hi : i ∈ S <;> simp [indicatorVec, hi]

@[simp]
theorem support_indicatorVec {n : ℕ} (S : Finset (Fin n)) :
    Function.support (indicatorVec S) = (S : Set (Fin n)) := by
  ext i
  simp [Function.mem_support, indicatorVec]

@[simp]
theorem sparsity_indicatorVec {n : ℕ} (S : Finset (Fin n)) :
    sparsity (indicatorVec S) = S.card := by
  rw [sparsity_def]
  congr 1
  ext i
  simp [indicatorVec]

/-- Coherence `μ(W) = max_{i ≠ j} |⟨w_i, w_j⟩|` of a matrix `W : Matrix (Fin d) (Fin n) ℝ`,
returning `0` when `n ≤ 1`. -/
noncomputable def coherence {d n : ℕ} (W : Matrix (Fin d) (Fin n) ℝ) : ℝ :=
  if h : (Finset.offDiag (Finset.univ : Finset (Fin n))).Nonempty then
    (Finset.offDiag (Finset.univ : Finset (Fin n))).sup' h
      fun p ↦ |⟪Matrix.frameCol W p.1, Matrix.frameCol W p.2⟫_ℝ|
  else 0

theorem coherence_def {d n : ℕ} (W : Matrix (Fin d) (Fin n) ℝ) :
    coherence W = if h : (Finset.offDiag (Finset.univ : Finset (Fin n))).Nonempty then
      (Finset.offDiag (Finset.univ : Finset (Fin n))).sup' h
        fun p ↦ |⟪Matrix.frameCol W p.1, Matrix.frameCol W p.2⟫_ℝ|
    else 0 := by rfl

/-- Coherence is nonnegative. -/
theorem coherence_nonneg {d n : ℕ} (W : Matrix (Fin d) (Fin n) ℝ) : 0 ≤ coherence W := by
  rw [coherence_def]
  split_ifs with h
  · obtain ⟨p, hp⟩ := h
    exact (abs_nonneg _).trans
      (Finset.le_sup'
        (fun q : Fin n × Fin n ↦ |⟪Matrix.frameCol W q.1, Matrix.frameCol W q.2⟫_ℝ|) hp)
  · exact le_rfl

/-- Every off-diagonal inner-product magnitude is bounded by `coherence W`. -/
theorem abs_inner_frameCol_le_coherence {d n : ℕ} (W : Matrix (Fin d) (Fin n) ℝ)
    {i j : Fin n} (hij : i ≠ j) :
    |⟪Matrix.frameCol W i, Matrix.frameCol W j⟫_ℝ| ≤ coherence W := by
  have hp : (i, j) ∈ Finset.offDiag (Finset.univ : Finset (Fin n)) := by
    simp [Finset.mem_offDiag, hij]
  have hne : (Finset.offDiag (Finset.univ : Finset (Fin n))).Nonempty := ⟨(i, j), hp⟩
  rw [coherence_def, dite_eq_left hne]
  exact Finset.le_sup'
    (fun p : Fin n × Fin n ↦ |⟪Matrix.frameCol W p.1, Matrix.frameCol W p.2⟫_ℝ|) hp

/-- When `1 < n`, there exists a distinct column pair `(i, j)` attaining `coherence W`. -/
theorem exists_ne_abs_inner_eq_coherence {d n : ℕ} (W : Matrix (Fin d) (Fin n) ℝ) (hn : 1 < n) :
    ∃ i j : Fin n, i ≠ j ∧ |⟪Matrix.frameCol W i, Matrix.frameCol W j⟫_ℝ| = coherence W := by
  have hp0 : ((⟨0, by omega⟩ : Fin n), (⟨1, hn⟩ : Fin n)) ∈
      Finset.offDiag (Finset.univ : Finset (Fin n)) := by
    simp [Finset.mem_offDiag, Fin.ext_iff]
  have hne : (Finset.offDiag (Finset.univ : Finset (Fin n))).Nonempty := ⟨_, hp0⟩
  obtain ⟨⟨i, j⟩, hij, hmax⟩ := Finset.exists_mem_eq_sup' hne
    (fun p : Fin n × Fin n ↦ |⟪Matrix.frameCol W p.1, Matrix.frameCol W p.2⟫_ℝ|)
  refine ⟨i, j, (Finset.mem_offDiag.mp hij).2.2, ?_⟩
  rw [coherence_def, dite_eq_left hne, ← hmax]

/-- For a `(b, μ)`-equiangular matrix with `1 < n`, `coherence W = μ`. -/
theorem coherence_eq_of_isEquiangular {d n : ℕ} {W : Matrix (Fin d) (Fin n) ℝ} {b μ : ℝ}
    (h : Matrix.IsEquiangular W b μ) (hn : 1 < n) : coherence W = μ := by
  obtain ⟨i, j, hij, heq⟩ := exists_ne_abs_inner_eq_coherence W hn
  rw [← heq]
  simpa [Real.norm_eq_abs] using h.norm_inner_frameCol_of_ne hij

/-- Minimum squared column norm `α = min_i ‖w_i‖²` of `W : Matrix (Fin d) (Fin n) ℝ`
(returning `0` when `n = 0`). -/
noncomputable def minSqNorm {d n : ℕ} (W : Matrix (Fin d) (Fin n) ℝ) : ℝ :=
  if h : 0 < n then
    (Finset.univ : Finset (Fin n)).inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, h⟩⟩)
      fun i ↦ ‖Matrix.frameCol W i‖ ^ 2
  else 0

theorem minSqNorm_def {d n : ℕ} (W : Matrix (Fin d) (Fin n) ℝ) :
    minSqNorm W = if h : 0 < n then
      (Finset.univ : Finset (Fin n)).inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, h⟩⟩)
        fun i ↦ ‖Matrix.frameCol W i‖ ^ 2
    else 0 := by rfl

/-- `minSqNorm W` is nonnegative. -/
theorem minSqNorm_nonneg {d n : ℕ} (W : Matrix (Fin d) (Fin n) ℝ) : 0 ≤ minSqNorm W := by
  rw [minSqNorm_def]
  split_ifs with h
  · rw [Finset.le_inf'_iff]
    intro i _
    exact sq_nonneg _
  · exact le_rfl

/-- Every column squared norm is at least `minSqNorm W`. -/
theorem minSqNorm_le_norm_sq {d n : ℕ} (W : Matrix (Fin d) (Fin n) ℝ) (i : Fin n) :
    minSqNorm W ≤ ‖Matrix.frameCol W i‖ ^ 2 := by
  have hn : 0 < n := Fin.pos i
  rw [minSqNorm_def, dite_eq_left hn]
  exact Finset.inf'_le _ (Finset.mem_univ i)

/-- A dictionary `W` is centered if its columns sum to zero. -/
def IsCentered {d n : ℕ} (W : Matrix (Fin d) (Fin n) ℝ) : Prop :=
  ∑ j : Fin n, Matrix.frameCol W j = 0

theorem isCentered_def {d n : ℕ} (W : Matrix (Fin d) (Fin n) ℝ) :
    IsCentered W = (∑ j : Fin n, Matrix.frameCol W j = 0) := by rfl

@[simp]
theorem isCentered_iff {d n : ℕ} {W : Matrix (Fin d) (Fin n) ℝ} :
    IsCentered W ↔ ∑ j : Fin n, Matrix.frameCol W j = 0 := by rfl

/-- Centeredness is equivalent to the all-ones vector lying in `ker (Wᵀ * W)`. -/
theorem isCentered_iff_gram_mulVec_one {d n : ℕ} {W : Matrix (Fin d) (Fin n) ℝ} :
    IsCentered W ↔ (Wᵀ * W) *ᵥ (fun _ ↦ (1 : ℝ)) = 0 := by
  rw [isCentered_iff]
  constructor
  · intro h
    ext i
    have hi : ⟪Matrix.frameCol W i, ∑ j : Fin n, Matrix.frameCol W j⟫_ℝ = 0 := by
      rw [h, inner_zero_right]
    rw [inner_sum] at hi
    simpa [Matrix.mulVec, dotProduct, Matrix.inner_frameCol_eq_conjTranspose_mul] using hi
  · intro h
    refine (inner_self_eq_zero (𝕜 := ℝ)).mp ?_
    rw [sum_inner]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [inner_sum]
    have hi := congrFun h i
    simpa [Matrix.mulVec, dotProduct, Matrix.inner_frameCol_eq_conjTranspose_mul] using hi

end BasicDefs

/-! ### Painless Reconstruction, Welch–Rankin Bound, and Color ETF Witness -/

section TightFrameAndWelch

/-- Painless reconstruction for tight frames: if `W * Wᵀ = A • 1` with `0 < A`, then
`(1 / A) • ∑ i, ⟪x, w_i⟫ w_i = x` for every `x : EuclideanSpace ℝ (Fin d)`. -/
theorem painless_reconstruction {d n : ℕ} {W : Matrix (Fin d) (Fin n) ℝ} {A : ℝ}
    (hW : Matrix.IsTightFrameMatrix W A) (x : EuclideanSpace ℝ (Fin d)) :
    (1 / A) • ∑ i : Fin n, ⟪x, Matrix.frameCol W i⟫_ℝ • Matrix.frameCol W i = x := by
  ext r
  have hsum : (∑ i : Fin n, ⟪x, Matrix.frameCol W i⟫_ℝ • Matrix.frameCol W i).ofLp r =
      ((W * Wᵀ) *ᵥ x.ofLp) r := by
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.frameCol_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    ring
  rw [PiLp.smul_apply, smul_eq_mul, hsum]
  have hWWT : W * Wᵀ = A • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hW.2
  rw [hWWT, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul, one_div,
    inv_mul_cancel_left₀ hW.1.ne']

/-- Frobenius-norm identity `∑ i j, ⟨w_i, w_j⟩² = ∑ r s, (W * Wᵀ)_{r,s}²` (Hilbert–Schmidt
duality between Gram and frame operators). -/
private lemma sum_sq_inner_frameCol_eq {d n : ℕ} (W : Matrix (Fin d) (Fin n) ℝ) :
    ∑ i : Fin n, ∑ j : Fin n, ⟪Matrix.frameCol W i, Matrix.frameCol W j⟫_ℝ ^ 2 =
      ∑ r : Fin d, ∑ s : Fin d, (W * Wᵀ) r s ^ 2 := by
  have hlhs : ∑ i : Fin n, ∑ j : Fin n, ⟪Matrix.frameCol W i, Matrix.frameCol W j⟫_ℝ ^ 2 =
      ((Wᵀ * W) * (Wᵀ * W)).trace := by
    have hterm (i j : Fin n) :
        ⟪Matrix.frameCol W i, Matrix.frameCol W j⟫_ℝ ^ 2 = (Wᵀ * W) i j * (Wᵀ * W) j i := by
      have hij := Matrix.inner_frameCol_eq_conjTranspose_mul W i j
      have hji := Matrix.inner_frameCol_eq_conjTranspose_mul W j i
      rw [real_inner_comm] at hji
      simp only [Matrix.conjTranspose_eq_transpose_of_trivial] at hij hji
      rw [← hij, ← hji, sq]
    simp_rw [hterm, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  have hrhs : ∑ r : Fin d, ∑ s : Fin d, (W * Wᵀ) r s ^ 2 =
      ((W * Wᵀ) * (W * Wᵀ)).trace := by
    have hterm (r s : Fin d) : (W * Wᵀ) r s ^ 2 = (W * Wᵀ) r s * (W * Wᵀ) s r := by
      have hsym : (W * Wᵀ) s r = (W * Wᵀ) r s := by simp [Matrix.mul_apply, mul_comm]
      rw [hsym, sq]
    simp_rw [hterm, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  have htr : ((Wᵀ * W) * (Wᵀ * W)).trace = ((W * Wᵀ) * (W * Wᵀ)).trace := by
    calc ((Wᵀ * W) * (Wᵀ * W)).trace
        = (Wᵀ * (W * Wᵀ * W)).trace := by simp [Matrix.mul_assoc]
      _ = ((W * Wᵀ * W) * Wᵀ).trace := Matrix.trace_mul_comm _ _
      _ = ((W * Wᵀ) * (W * Wᵀ)).trace := by simp [Matrix.mul_assoc]
  rw [hlhs, hrhs, htr]

/-- **Welch–Rankin lower bound**: if every column of `W : Matrix (Fin d) (Fin n) ℝ` has unit
norm (`0 < d`, `1 < n`), then `coherence W ^ 2 ≥ (n - d) / (d * (n - 1))` and
`coherence W ≥ √((n - d) / (d * (n - 1)))`. -/
theorem welch_rankin_bound {d n : ℕ} {W : Matrix (Fin d) (Fin n) ℝ} (hd : 0 < d) (hn : 1 < n)
    (hunit : ∀ i : Fin n, ‖Matrix.frameCol W i‖ = 1) :
    ((n : ℝ) - d) / ((d : ℝ) * ((n : ℝ) - 1)) ≤ coherence W ^ 2 ∧
      √(((n : ℝ) - d) / ((d : ℝ) * ((n : ℝ) - 1))) ≤ coherence W := by
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (1 : ℝ) < n := by exact_mod_cast hn
    linarith
  have hgram_sum : ∑ i : Fin n, ∑ j : Fin n, ⟪Matrix.frameCol W i, Matrix.frameCol W j⟫_ℝ ^ 2 ≤
      (n : ℝ) + (n : ℝ) * ((n : ℝ) - 1) * coherence W ^ 2 := by
    have hrow (i : Fin n) :
        ∑ j : Fin n, ⟪Matrix.frameCol W i, Matrix.frameCol W j⟫_ℝ ^ 2 ≤
          1 + ((n : ℝ) - 1) * coherence W ^ 2 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      have hdiag : ⟪Matrix.frameCol W i, Matrix.frameCol W i⟫_ℝ ^ 2 = 1 := by
        rw [real_inner_self_eq_norm_sq, hunit i]; norm_num
      have hoff : ∑ j ∈ Finset.univ.erase i, ⟪Matrix.frameCol W i, Matrix.frameCol W j⟫_ℝ ^ 2 ≤
          ((n : ℝ) - 1) * coherence W ^ 2 := by
        calc ∑ j ∈ Finset.univ.erase i, ⟪Matrix.frameCol W i, Matrix.frameCol W j⟫_ℝ ^ 2
            ≤ ∑ _j ∈ Finset.univ.erase i, coherence W ^ 2 := by
              refine Finset.sum_le_sum fun j hj ↦ ?_
              have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
              rw [← sq_abs]
              exact (sq_le_sq₀ (abs_nonneg _) (coherence_nonneg W)).mpr
                (abs_inner_frameCol_le_coherence W hij)
          _ = ((n : ℝ) - 1) * coherence W ^ 2 := by
              rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
                Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      linarith
    calc ∑ i : Fin n, ∑ j : Fin n, ⟪Matrix.frameCol W i, Matrix.frameCol W j⟫_ℝ ^ 2
        ≤ ∑ _i : Fin n, (1 + ((n : ℝ) - 1) * coherence W ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ hrow i
      _ = (n : ℝ) + (n : ℝ) * ((n : ℝ) - 1) * coherence W ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hdiag_tr : ∑ r : Fin d, (W * Wᵀ) r r = n := by
    have htr : (W * Wᵀ).trace = (Wᵀ * W).trace := Matrix.trace_mul_comm W Wᵀ
    have hWWT : (Wᵀ * W).trace = (n : ℝ) := by
      simp only [Matrix.trace, Matrix.diag_apply]
      have hcol (i : Fin n) : (Wᵀ * W) i i = 1 := by
        have hij := Matrix.inner_frameCol_eq_conjTranspose_mul W i i
        simp only [Matrix.conjTranspose_eq_transpose_of_trivial] at hij
        rw [← hij, real_inner_self_eq_norm_sq, hunit i, one_pow]
      simp [hcol]
    simpa [Matrix.trace, Matrix.diag_apply] using htr.trans hWWT
  have hcs : ((n : ℝ) ^ 2) / d ≤ ∑ r : Fin d, ∑ s : Fin d, (W * Wᵀ) r s ^ 2 := by
    have hdiag_le : ∑ r : Fin d, (W * Wᵀ) r r ^ 2 ≤
        ∑ r : Fin d, ∑ s : Fin d, (W * Wᵀ) r s ^ 2 :=
      Finset.sum_le_sum fun r _ ↦
        Finset.single_le_sum (f := fun s ↦ (W * Wᵀ) r s ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ r)
    have hsq := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin d)))
      (f := fun r ↦ (W * Wᵀ) r r)
    rw [Finset.card_univ, Fintype.card_fin, hdiag_tr] at hsq
    rw [div_le_iff₀ hd0]
    nlinarith
  have hn0 : (0 : ℝ) < n := by linarith
  have hsq_bound : ((n : ℝ) - d) / ((d : ℝ) * ((n : ℝ) - 1)) ≤ coherence W ^ 2 := by
    rw [sum_sq_inner_frameCol_eq] at hgram_sum
    have hcomb : (n : ℝ) ^ 2 / d ≤ (n : ℝ) + (n : ℝ) * ((n : ℝ) - 1) * coherence W ^ 2 :=
      hcs.trans hgram_sum
    rw [div_le_iff₀ (mul_pos hd0 hn1)]
    have hcomb' := mul_le_mul_of_nonneg_left hcomb hd0.le
    rw [mul_div_cancel₀ _ hd0.ne'] at hcomb'
    nlinarith [mul_pos hn0 (one_pos : (0 : ℝ) < 1)]
  refine ⟨hsq_bound, ?_⟩
  rw [Real.sqrt_le_iff]
  exact ⟨coherence_nonneg W, hsq_bound⟩

end TightFrameAndWelch

/-! ### Top-k Sum `Σ^(k)`, Babel Function, `k(W)`, and `k'(W)` -/

section WorstCaseDefs

/-- The sum `Σ^(k) v` of the `min k (card ι)` greatest entries of `v : ι → ℝ`. -/
noncomputable def topKSum {ι : Type*} [Fintype ι] (k : ℕ) (v : ι → ℝ) : ℝ :=
  ((Finset.univ : Finset ι).powersetCard (min k (Fintype.card ι))).sup'
    (Finset.powersetCard_nonempty.mpr (by simp)) (fun S ↦ ∑ i ∈ S, v i)

/-- Definitional unfolding of `topKSum`. -/
theorem topKSum_def {ι : Type*} [Fintype ι] (k : ℕ) (v : ι → ℝ) :
    topKSum k v =
      ((Finset.univ : Finset ι).powersetCard (min k (Fintype.card ι))).sup'
        (Finset.powersetCard_nonempty.mpr (by simp)) (fun S ↦ ∑ i ∈ S, v i) := by rfl

/-- `Σ^(0) v = 0`. -/
@[simp]
theorem topKSum_zero {ι : Type*} [Fintype ι] (v : ι → ℝ) : topKSum 0 v = 0 := by
  unfold topKSum
  simp [Finset.powersetCard_zero]

/-- There exists a subset `S` of size `min k (card ι)` attaining `topKSum k v`. -/
theorem exists_finset_card_eq_topKSum {ι : Type*} [Fintype ι] (k : ℕ) (v : ι → ℝ) :
    ∃ S : Finset ι, S.card = min k (Fintype.card ι) ∧ ∑ i ∈ S, v i = topKSum k v := by
  unfold topKSum
  obtain ⟨S, hS, hmax⟩ := Finset.exists_mem_eq_sup'
    (s := (Finset.univ : Finset ι).powersetCard (min k (Fintype.card ι)))
    (Finset.powersetCard_nonempty.mpr (by rw [Finset.card_univ]; exact Nat.min_le_right _ _))
    (fun S : Finset ι ↦ ∑ i ∈ S, v i)
  exact ⟨S, (Finset.mem_powersetCard.mp hS).2, hmax.symm⟩

/-- For any subset `S` of cardinality `min k (card ι)`, `∑ i ∈ S, v i ≤ topKSum k v`. -/
theorem sum_le_topKSum_of_card_eq {ι : Type*} [Fintype ι] {k : ℕ} (v : ι → ℝ)
    {S : Finset ι} (hS : S.card = min k (Fintype.card ι)) :
    ∑ i ∈ S, v i ≤ topKSum k v := by
  unfold topKSum
  exact Finset.le_sup' (fun T : Finset ι ↦ ∑ i ∈ T, v i)
    (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hS⟩)

/-- For nonnegative `v` and any subset `S` with `S.card ≤ k`, `∑ i ∈ S, v i ≤ topKSum k v`. -/
theorem sum_le_topKSum_of_card_le {ι : Type*} [Fintype ι] {k : ℕ} {v : ι → ℝ}
    (hv : ∀ i, 0 ≤ v i) {S : Finset ι} (hS : S.card ≤ k) :
    ∑ i ∈ S, v i ≤ topKSum k v := by
  have hSc : S.card ≤ min k (Fintype.card ι) :=
    le_min hS (by simpa using Finset.card_le_univ S)
  obtain ⟨T, hST, hTc⟩ := Finset.exists_superset_card_eq hSc (Nat.min_le_right k (Fintype.card ι))
  calc ∑ i ∈ S, v i ≤ ∑ i ∈ T, v i := Finset.sum_le_sum_of_subset_of_nonneg hST fun i _ _ ↦ hv i
    _ ≤ topKSum k v := sum_le_topKSum_of_card_eq v hTc

/-- `topKSum k v` is nonnegative when `v` is nonnegative. -/
theorem topKSum_nonneg_of_nonneg {ι : Type*} [Fintype ι] (k : ℕ) {v : ι → ℝ}
    (hv : ∀ i, 0 ≤ v i) : 0 ≤ topKSum k v := by
  simpa using sum_le_topKSum_of_card_le hv (S := ∅) (by simp)

/-- `topKSum` is monotone in `k` for nonnegative functions. -/
theorem topKSum_mono_right {ι : Type*} [Fintype ι] {v : ι → ℝ} (hv : ∀ i, 0 ≤ v i)
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) : topKSum k₁ v ≤ topKSum k₂ v := by
  obtain ⟨S, hSc, hSeq⟩ := exists_finset_card_eq_topKSum k₁ v
  rw [← hSeq]
  exact sum_le_topKSum_of_card_le hv (hSc ▸ (min_le_left _ _).trans hk)

/-- `topKSum` is monotone in the vector `v`. -/
theorem topKSum_mono_fun {ι : Type*} [Fintype ι] (k : ℕ) {u v : ι → ℝ}
    (huv : ∀ i, u i ≤ v i) : topKSum k u ≤ topKSum k v := by
  obtain ⟨S, hSc, hSeq⟩ := exists_finset_card_eq_topKSum k u
  rw [← hSeq]
  exact (Finset.sum_le_sum fun i _ ↦ huv i).trans (sum_le_topKSum_of_card_eq v hSc)

/-- Reindexing `topKSum` along an equivalence `e : ι' ≃ ι` preserves its value. -/
theorem topKSum_comp_equiv {ι ι' : Type*} [Fintype ι] [Fintype ι'] (e : ι' ≃ ι) (k : ℕ)
    (v : ι → ℝ) : topKSum k (v ∘ e) = topKSum k v := by
  have hcard : Fintype.card ι' = Fintype.card ι := Fintype.card_congr e
  refine le_antisymm ?_ ?_
  · obtain ⟨S', hS'c, hS'eq⟩ := exists_finset_card_eq_topKSum k (v ∘ e)
    rw [← hS'eq]
    have hsum : ∑ i ∈ S', (v ∘ e) i = ∑ j ∈ S'.map e.toEmbedding, v j := by simp
    rw [hsum]
    refine sum_le_topKSum_of_card_eq v ?_
    rw [Finset.card_map, hS'c, hcard]
  · obtain ⟨S, hSc, hSeq⟩ := exists_finset_card_eq_topKSum k v
    rw [← hSeq]
    let S' := S.map e.symm.toEmbedding
    have hsum : ∑ i ∈ S, v i = ∑ j ∈ S', (v ∘ e) j := by simp [S']
    rw [hsum]
    refine sum_le_topKSum_of_card_eq (v ∘ e) ?_
    simp [S', hSc, hcard]

/-- Scalar homogeneity of `topKSum` for `0 ≤ c`. -/
theorem topKSum_smul_of_nonneg {ι : Type*} [Fintype ι] (k : ℕ) {c : ℝ} (hc : 0 ≤ c)
    (v : ι → ℝ) : topKSum k (fun i ↦ c * v i) = c * topKSum k v := by
  refine le_antisymm ?_ ?_
  · obtain ⟨S, hSc, hSeq⟩ := exists_finset_card_eq_topKSum k (fun i ↦ c * v i)
    rw [← hSeq, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_le_topKSum_of_card_eq v hSc) hc
  · obtain ⟨S, hSc, hSeq⟩ := exists_finset_card_eq_topKSum k v
    rw [← hSeq, Finset.mul_sum]
    exact sum_le_topKSum_of_card_eq (fun i ↦ c * v i) hSc

/-- If `0 ≤ M` and `v i ≤ M` for all `i`, then `topKSum k v ≤ k * M`. -/
theorem topKSum_le_mul_of_le {ι : Type*} [Fintype ι] (k : ℕ) {v : ι → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hvM : ∀ i, v i ≤ M) : topKSum k v ≤ (k : ℝ) * M := by
  obtain ⟨S, hSc, hSeq⟩ := exists_finset_card_eq_topKSum k v
  rw [← hSeq]
  calc ∑ i ∈ S, v i ≤ ∑ _i ∈ S, M := Finset.sum_le_sum fun i _ ↦ hvM i
    _ = (S.card : ℝ) * M := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (k : ℝ) * M := by
        gcongr
        exact_mod_cast hSc.le.trans (Nat.min_le_left _ _)

/-- For `k ≤ card ι`, `topKSum k` of a constant function `c` equals `k * c`. -/
theorem topKSum_const_of_le {ι : Type*} [Fintype ι] {k : ℕ} (hk : k ≤ Fintype.card ι) (c : ℝ) :
    topKSum k (fun _ : ι ↦ c) = (k : ℝ) * c := by
  obtain ⟨S, hSc, hSeq⟩ := exists_finset_card_eq_topKSum k (fun _ : ι ↦ c)
  rw [← hSeq, Finset.sum_const, hSc, min_eq_left hk, nsmul_eq_mul]

/-- Key split inequality for `prop:kk'`:
`Σ^(k) (v_+) + Σ^(k-1) (v_-) ≤ Σ^(2k-1) |v|` whenever `1 ≤ k`. -/
theorem topKSum_posPart_add_negPart_le {ι : Type*} [Fintype ι] {k : ℕ} (hk : 1 ≤ k)
    (v : ι → ℝ) :
    topKSum k (fun i ↦ Real.relu (v i)) + topKSum (k - 1) (fun i ↦ Real.relu (-v i)) ≤
      topKSum (2 * k - 1) (fun i ↦ |v i|) := by
  classical
  obtain ⟨S₁, hS₁c, hS₁eq⟩ := exists_finset_card_eq_topKSum k (fun i ↦ Real.relu (v i))
  obtain ⟨S₂, hS₂c, hS₂eq⟩ := exists_finset_card_eq_topKSum (k - 1) (fun i ↦ Real.relu (-v i))
  let P := S₁.filter fun i ↦ 0 < v i
  let Q := S₂.filter fun i ↦ v i < 0
  have hdisj : Disjoint P Q := by
    rw [Finset.disjoint_left]
    intro i hiP hiQ
    linarith [(Finset.mem_filter.mp hiP).2, (Finset.mem_filter.mp hiQ).2]
  have hsumP : ∑ i ∈ S₁, Real.relu (v i) = ∑ i ∈ P, |v i| := by
    rw [← Finset.sum_filter_add_sum_filter_not S₁ (fun i ↦ 0 < v i)]
    have h0 : ∑ i ∈ S₁.filter (fun i ↦ ¬ 0 < v i), Real.relu (v i) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ Real.relu_of_nonpos (not_lt.mp (Finset.mem_filter.mp hi).2)
    have h1 : ∑ i ∈ P, Real.relu (v i) = ∑ i ∈ P, |v i| :=
      Finset.sum_congr rfl fun i hi ↦ by
        have hv : 0 < v i := (Finset.mem_filter.mp hi).2
        rw [Real.relu_of_nonneg hv.le, abs_of_pos hv]
    rw [h0, add_zero, h1]
  have hsumQ : ∑ i ∈ S₂, Real.relu (-v i) = ∑ i ∈ Q, |v i| := by
    rw [← Finset.sum_filter_add_sum_filter_not S₂ (fun i ↦ v i < 0)]
    have h0 : ∑ i ∈ S₂.filter (fun i ↦ ¬ v i < 0), Real.relu (-v i) = 0 :=
      Finset.sum_eq_zero fun i hi ↦
        Real.relu_of_nonpos (neg_nonpos.mpr (not_lt.mp (Finset.mem_filter.mp hi).2))
    have h1 : ∑ i ∈ Q, Real.relu (-v i) = ∑ i ∈ Q, |v i| :=
      Finset.sum_congr rfl fun i hi ↦ by
        have hv : v i < 0 := (Finset.mem_filter.mp hi).2
        rw [Real.relu_of_nonneg (neg_nonneg.mpr hv.le), abs_of_neg hv]
    rw [h0, add_zero, h1]
  have hcard : (P ∪ Q).card ≤ 2 * k - 1 := by
    rw [Finset.card_union_of_disjoint hdisj]
    have hPc : P.card ≤ k := (Finset.card_filter_le _ _).trans (hS₁c ▸ Nat.min_le_left _ _)
    have hQc : Q.card ≤ k - 1 := (Finset.card_filter_le _ _).trans (hS₂c ▸ Nat.min_le_left _ _)
    omega
  rw [← hS₁eq, ← hS₂eq, hsumP, hsumQ, ← Finset.sum_union hdisj]
  exact sum_le_topKSum_of_card_le (fun i ↦ abs_nonneg (v i)) hcard

/-- Pigeonhole threshold: if `topKSum k v ≤ k * m` (`1 ≤ k ≤ card ι`), then at least
`card ι - k + 1` coordinates satisfy `v i ≤ m`. -/
theorem card_filter_le_of_topKSum_le {ι : Type*} [Fintype ι] {k : ℕ} (hk0 : 0 < k)
    (hk : k ≤ Fintype.card ι) {v : ι → ℝ} {m : ℝ} (hle : topKSum k v ≤ (k : ℝ) * m) :
    Fintype.card ι - k + 1 ≤ (Finset.univ.filter fun i ↦ v i ≤ m).card := by
  by_contra hlt
  have hbig : k ≤ (Finset.univ.filter fun i ↦ m < v i).card := by
    have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset ι))
      (fun i ↦ v i ≤ m)
    simp only [not_le, Finset.card_univ] at hpart
    omega
  obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hbig
  have hsum_gt : (k : ℝ) * m < ∑ i ∈ S, v i := by
    have hlt_all : ∀ i ∈ S, m < v i := fun i hi ↦ (Finset.mem_filter.mp (hSsub hi)).2
    have hneS : S.Nonempty := Finset.card_pos.mp (hScard ▸ hk0)
    calc (k : ℝ) * m = ∑ _i ∈ S, m := by rw [Finset.sum_const, hScard, nsmul_eq_mul]
      _ < ∑ i ∈ S, v i := Finset.sum_lt_sum_of_nonempty hneS hlt_all
  have htop_ge : ∑ i ∈ S, v i ≤ topKSum k v :=
    sum_le_topKSum_of_card_eq v (by rw [hScard, min_eq_left hk])
  linarith

/-- Tropp's Babel function `μ₁^(k)(W) = max_i max_{|S| ≤ k, i ∉ S} ∑_{j ∈ S} |⟨w_i, w_j⟩|`. -/
noncomputable def babelFun {d n : ℕ} (W : Matrix (Fin d) (Fin n) ℝ) (k : ℕ) : ℝ :=
  if h : 0 < n then
    (Finset.univ : Finset (Fin n)).sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, h⟩⟩)
      fun i ↦ topKSum k (fun j : {j : Fin n // j ≠ i} ↦
        |⟪Matrix.frameCol W i, Matrix.frameCol W j.1⟫_ℝ|)
  else 0

theorem babelFun_def {d n : ℕ} (W : Matrix (Fin d) (Fin n) ℝ) (k : ℕ) :
    babelFun W k = if h : 0 < n then
      (Finset.univ : Finset (Fin n)).sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, h⟩⟩)
        fun i ↦ topKSum k (fun j : {j : Fin n // j ≠ i} ↦
          |⟪Matrix.frameCol W i, Matrix.frameCol W j.1⟫_ℝ|)
    else 0 := by rfl

theorem babelFun_lt_one_iff {d n : ℕ} {W : Matrix (Fin d) (Fin n) ℝ} (hn : 0 < n) (k : ℕ) :
    babelFun W k < 1 ↔
      ∀ i : Fin n, topKSum k (fun j : {j : Fin n // j ≠ i} ↦
        |⟪Matrix.frameCol W i, Matrix.frameCol W j.1⟫_ℝ|) < 1 := by
  rw [babelFun_def, dite_eq_left hn, Finset.sup'_lt_iff]
  simp

/-- Maximum worst-case sparsity `k(W)` allowing support recovery via `ReLU(Wᵀ W x + b)` for
some bias `b : Fin n → ℝ`, bounded by `n`. -/
noncomputable def kSuperpos {d n : ℕ} (W : Matrix (Fin d) (Fin n) ℝ) : ℕ :=
  sSup {k : ℕ | k ≤ n ∧ ∃ b : Fin n → ℝ, ∀ x : Fin n → ℝ,
    (∀ i, x i = 0 ∨ x i = 1) → sparsity x ≤ k →
    Function.support (reluVec ((Wᵀ * W) *ᵥ x + b)) = Function.support x}

theorem kSuperpos_def {d n : ℕ} (W : Matrix (Fin d) (Fin n) ℝ) :
    kSuperpos W = sSup {k : ℕ | k ≤ n ∧ ∃ b : Fin n → ℝ, ∀ x : Fin n → ℝ,
      (∀ i, x i = 0 ∨ x i = 1) → sparsity x ≤ k →
      Function.support (reluVec ((Wᵀ * W) *ᵥ x + b)) = Function.support x} := by rfl

/-- `0` always belongs to the admissible sparsity set of `kSuperpos W` (take `b = 0`). -/
private lemma zero_mem_kSuperpos_set {d n : ℕ} (W : Matrix (Fin d) (Fin n) ℝ) :
    (0 : ℕ) ∈ {k : ℕ | k ≤ n ∧ ∃ b : Fin n → ℝ, ∀ x : Fin n → ℝ,
      (∀ i, x i = 0 ∨ x i = 1) → sparsity x ≤ k →
      Function.support (reluVec ((Wᵀ * W) *ᵥ x + b)) = Function.support x} := by
  refine ⟨Nat.zero_le n, 0, fun x _ hx0 ↦ ?_⟩
  have hx : x = 0 := by
    ext i
    by_contra hi
    have hpos : 0 < sparsity x :=
      Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    omega
  subst hx
  simp [reluVec_def]

private lemma bddAbove_kSuperpos_set {d n : ℕ} (W : Matrix (Fin d) (Fin n) ℝ) :
    BddAbove {k : ℕ | k ≤ n ∧ ∃ b : Fin n → ℝ, ∀ x : Fin n → ℝ,
      (∀ i, x i = 0 ∨ x i = 1) → sparsity x ≤ k →
      Function.support (reluVec ((Wᵀ * W) *ᵥ x + b)) = Function.support x} :=
  ⟨n, fun _ hk ↦ hk.1⟩

/-- `kSuperpos W ≤ n`. -/
theorem kSuperpos_le {d n : ℕ} (W : Matrix (Fin d) (Fin n) ℝ) : kSuperpos W ≤ n :=
  csSup_le ⟨0, zero_mem_kSuperpos_set W⟩ fun _ hk ↦ hk.1

/-- Characterization of `k ≤ kSuperpos W`. -/
theorem le_kSuperpos_iff {d n : ℕ} {W : Matrix (Fin d) (Fin n) ℝ} {k : ℕ} :
    k ≤ kSuperpos W ↔
      k ≤ n ∧ ∃ b : Fin n → ℝ, ∀ x : Fin n → ℝ,
        (∀ i, x i = 0 ∨ x i = 1) → sparsity x ≤ k →
        Function.support (reluVec ((Wᵀ * W) *ᵥ x + b)) = Function.support x := by
  constructor
  · intro hk
    have hmem : kSuperpos W ∈ {m : ℕ | m ≤ n ∧ ∃ b : Fin n → ℝ, ∀ x : Fin n → ℝ,
        (∀ i, x i = 0 ∨ x i = 1) → sparsity x ≤ m →
        Function.support (reluVec ((Wᵀ * W) *ᵥ x + b)) = Function.support x} :=
      Nat.sSup_mem ⟨0, zero_mem_kSuperpos_set W⟩ (bddAbove_kSuperpos_set W)
    exact ⟨hk.trans hmem.1, let ⟨b, hb⟩ := hmem.2; ⟨b, fun x hx0 hsp ↦ hb x hx0 (hsp.trans hk)⟩⟩
  · intro hk
    exact le_csSup (bddAbove_kSuperpos_set W) hk

/-- Maximum `k ≤ n` such that every `k × k` principal submatrix of `Wᵀ * W` is strictly
row diagonally dominant. -/
noncomputable def kDiagDom {d n : ℕ} (W : Matrix (Fin d) (Fin n) ℝ) : ℕ :=
  sSup {k : ℕ | k ≤ n ∧ ∀ S : Finset (Fin n), S.card = k →
    ((Wᵀ * W).submatrix (fun i : S ↦ i.1) (fun i : S ↦ i.1)).IsStrictlyRowDiagDominant}

theorem kDiagDom_def {d n : ℕ} (W : Matrix (Fin d) (Fin n) ℝ) :
    kDiagDom W = sSup {k : ℕ | k ≤ n ∧ ∀ S : Finset (Fin n), S.card = k →
      ((Wᵀ * W).submatrix (fun i : S ↦ i.1) (fun i : S ↦ i.1)).IsStrictlyRowDiagDominant} := by rfl

private lemma zero_mem_kDiagDom_set {d n : ℕ} (W : Matrix (Fin d) (Fin n) ℝ) :
    (0 : ℕ) ∈ {k : ℕ | k ≤ n ∧ ∀ S : Finset (Fin n), S.card = k →
      ((Wᵀ * W).submatrix (fun i : S ↦ i.1) (fun i : S ↦ i.1)).IsStrictlyRowDiagDominant} := by
  refine ⟨Nat.zero_le n, fun S hS i ↦ ?_⟩
  have hSe : S = ∅ := Finset.card_eq_zero.mp hS
  exact absurd i.2 (by simp [hSe])

private lemma bddAbove_kDiagDom_set {d n : ℕ} (W : Matrix (Fin d) (Fin n) ℝ) :
    BddAbove {k : ℕ | k ≤ n ∧ ∀ S : Finset (Fin n), S.card = k →
      ((Wᵀ * W).submatrix (fun i : S ↦ i.1) (fun i : S ↦ i.1)).IsStrictlyRowDiagDominant} :=
  ⟨n, fun _ hk ↦ hk.1⟩

/-- `kDiagDom W ≤ n`. -/
theorem kDiagDom_le {d n : ℕ} (W : Matrix (Fin d) (Fin n) ℝ) : kDiagDom W ≤ n :=
  csSup_le ⟨0, zero_mem_kDiagDom_set W⟩ fun _ hk ↦ hk.1

/-- Characterization of `k ≤ kDiagDom W`. -/
theorem le_kDiagDom_iff {d n : ℕ} {W : Matrix (Fin d) (Fin n) ℝ} {k : ℕ} :
    k ≤ kDiagDom W ↔
      k ≤ n ∧ ∀ S : Finset (Fin n), S.card = k →
        ((Wᵀ * W).submatrix (fun i : S ↦ i.1) (fun i : S ↦ i.1)).IsStrictlyRowDiagDominant := by
  constructor
  · intro hk
    have hmem : kDiagDom W ∈ {m : ℕ | m ≤ n ∧ ∀ S : Finset (Fin n), S.card = m →
        ((Wᵀ * W).submatrix (fun i : S ↦ i.1) (fun i : S ↦ i.1)).IsStrictlyRowDiagDominant} :=
      Nat.sSup_mem ⟨0, zero_mem_kDiagDom_set W⟩ (bddAbove_kDiagDom_set W)
    refine ⟨hk.trans hmem.1, fun S hSc ↦ ?_⟩
    obtain ⟨T, hST, hTc⟩ := Finset.exists_superset_card_eq (hSc ▸ hk) (by simpa using hmem.1)
    have hTdom := hmem.2 T hTc
    intro i
    have hTdom_i := hTdom ⟨i.1, hST i.2⟩
    rw [Matrix.offDiagRowSum_def] at hTdom_i ⊢
    simp only [Matrix.submatrix_apply] at hTdom_i ⊢
    refine lt_of_le_of_lt ?_ hTdom_i
    have h1 : (∑ x ∈ Finset.univ.erase i, ‖(Wᵀ * W) i.1 x.1‖) =
        ∑ a ∈ S.erase i.1, ‖(Wᵀ * W) i.1 a‖ := by
      refine Finset.sum_bij (fun x _ ↦ x.1)
        (fun x hx ↦ Finset.mem_erase.mpr
          ⟨fun h ↦ (Finset.mem_erase.mp hx).1 (Subtype.ext h), x.2⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun a ha ↦ ⟨⟨a, (Finset.mem_erase.mp ha).2⟩,
          Finset.mem_erase.mpr
            ⟨fun h ↦ (Finset.mem_erase.mp ha).1 (congrArg Subtype.val h), Finset.mem_univ _⟩,
          rfl⟩)
        (fun _ _ ↦ rfl)
    have h2 : (∑ y ∈ Finset.univ.erase (⟨i.1, hST i.2⟩ : T), ‖(Wᵀ * W) i.1 y.1‖) =
        ∑ a ∈ T.erase i.1, ‖(Wᵀ * W) i.1 a‖ := by
      refine Finset.sum_bij (fun (y : T) _ ↦ y.1)
        (fun y hy ↦ Finset.mem_erase.mpr
          ⟨fun h ↦ (Finset.mem_erase.mp hy).1 (Subtype.ext h), y.2⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun a ha ↦ ⟨⟨a, (Finset.mem_erase.mp ha).2⟩,
          Finset.mem_erase.mpr
            ⟨fun h ↦ (Finset.mem_erase.mp ha).1 (congrArg Subtype.val h), Finset.mem_univ _⟩,
          rfl⟩)
        (fun _ _ ↦ rfl)
    rw [h1, h2]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset_erase i.1 hST)
      fun _ _ _ ↦ norm_nonneg _
  · intro hk
    exact le_csSup (bddAbove_kDiagDom_set W) hk

/-- Equivalence `kDiagDom W < k ↔ ¬ (k ≤ kDiagDom W)`. -/
theorem lt_iff_not_le_kDiagDom {d n : ℕ} {W : Matrix (Fin d) (Fin n) ℝ} {k : ℕ} :
    kDiagDom W < k ↔ ¬ (k ≤ kDiagDom W) := Nat.not_le.symm

end WorstCaseDefs

end Papers.arxiv_2608_27540
