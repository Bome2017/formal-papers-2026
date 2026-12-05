module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Farhad Pourkamali-Anaraki, "Low-Rank
   Compression of Pretrained Models via Randomized Subspace Iteration", arXiv:2604.02659 (v1),
   https://arxiv.org/abs/2604.02659v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import Papers.arxiv_2604_02659.SoftmaxJacobian

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Softmax Perturbation Bounds under Low-Rank Weight Approximation

This module formalizes the main theoretical guarantee of `arXiv:2604.02659v1` relating the
spectral approximation error $\|W - \widetilde{W}\|_2$ of a compressed linear classification
layer to the $\ell^\infty$ deviation in predicted softmax class probabilities:

1. **Logit perturbation bound (`norm_linearLogits_sub_le_spectralNorm_mul`)**:
   For $z(x) = W h(x) + b$ and $\widetilde{z}(x) = \widetilde{W} h(x) + b$ with
   $\|h(x)\|_2 \le R$,
   $$\|\widetilde{z}(x) - z(x)\|_\infty \le \|\widetilde{z}(x) - z(x)\|_2
     \le R \, \|W - \widetilde{W}\|_2.$$
2. **Main theorem (`norm_softmax_linearLogits_sub_le_on`, `norm_softmax_linearLogits_sub_le`,
   `abs_softmax_linearLogits_sub_le`)**:
   With $p(x) = \mathrm{softmax}(z(x))$ and $\widetilde{p}(x) = \mathrm{softmax}(\widetilde{z}(x))$,
   for every $x \in \mathcal{X}$,
   $$\|\widetilde{p}(x) - p(x)\|_\infty \le \frac{1}{2} \, R \, \|W - \widetilde{W}\|_2,$$
   and in particular $|\widetilde{p}_c(x) - p_c(x)| \le \frac{1}{2} R \|W - \widetilde{W}\|_2$
   for every class $c$.
3. **Truncated SVD specialization and RSI spectral decay interpretation**:
   Specializing $\widetilde{W}$ to `W.truncatedSVD k` yields
   $\|\widetilde{p}(x) - p(x)\|_\infty \le \frac{1}{2} R s_{k+1}$ (`W.singularValue k`),
   and exponentiating the logarithmic error bound
   $\log(\mathbb{E}\|W - \widetilde{W}\|_2^2 / s_{k+1}^2) \le \frac{1}{m - 1} \log H$
   gives $\mathbb{E}\|W - \widetilde{W}\|_2^2 \le s_{k+1}^2 H^{1/(m - 1)} \to s_{k+1}^2$ as
   $m \to \infty$.

## Main declarations

* `Papers.arxiv_2604_02659.linearLogits`, `linearLogits_def`, `linearLogits_apply`:
  affine classifier logits $W h(x) + b$.
* `Papers.arxiv_2604_02659.norm_linearLogits_sub_le_euclideanNorm`,
  `norm_linearLogits_sub_le_spectralNorm_mul`: $\ell^\infty$ and Euclidean bounds on
  $\widetilde{z}(x) - z(x)$.
* `Papers.arxiv_2604_02659.norm_softmax_linearLogits_sub_le_on`,
  `norm_softmax_linearLogits_sub_le`, `abs_softmax_linearLogits_sub_le`:
  main $\ell^\infty$ and per-class softmax perturbation bounds.
* `Papers.arxiv_2604_02659.spectralNorm_sub_truncatedSVD`,
  `norm_softmax_truncatedSVD_sub_le`: specialization to truncated SVD (`W.singularValue k`).
* `Papers.arxiv_2604_02659.rpow_bound_of_log_div_le`, `tendsto_rpow_inv_sub_one_atTop`,
  `TroppWebberRsiExpectedErrorBound`, `expected_softmax_bound_of_troppWebber`:
  exponential decay rate of RSI expected spectral error and conditional softmax consequence.
* `Papers.arxiv_2604_02659.exists_softmaxPerturbation_fin2_witness`: non-degenerate concrete
  witness verifying joint satisfiability and nontrivial perturbation.

## Source correspondence

Formalizes Section 3.2 (`Theoretical Guarantees`) of `arXiv:2604.02659v1`
(`example_doublecolumn.tex`):

* Theorem (Softmax perturbation under low-rank approximation, lines 319–348) and Proof
  (`\label{eq:bound1}`, lines 350–448) ->
  `linearLogits`, `norm_linearLogits_sub_le_euclideanNorm`,
  `norm_linearLogits_sub_le_spectralNorm_mul`, `norm_softmax_linearLogits_sub_le_on`,
  `norm_softmax_linearLogits_sub_le`, `abs_softmax_linearLogits_sub_le`.
* Remark (Interpretation of the spectral error term, lines 452–479) ->
  `spectralNorm_sub_truncatedSVD`, `norm_softmax_truncatedSVD_sub_le`,
  `rpow_bound_of_log_div_le`, `tendsto_rpow_inv_sub_one_atTop`,
  `TroppWebberRsiExpectedErrorBound`, `expected_softmax_bound_of_troppWebber`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2604_02659

open scoped Matrix

public section

section LogitsAndPerturbation

variable {X m n : Type*} [Fintype m] [Fintype n]

/-- Linear classifier logits $z(x) = W h(x) + b \in \mathbb{R}^m$ for a weight matrix
`W : Matrix m n ℝ`, bias `b : m → ℝ`, and feature map `h : X → EuclideanSpace ℝ n`. -/
@[expose] noncomputable def linearLogits [DecidableEq n] (W : Matrix m n ℝ) (b : m → ℝ)
    (h : X → EuclideanSpace ℝ n) (x : X) : m → ℝ :=
  fun i ↦ (W.toEuclideanLin (h x)).ofLp i + b i

omit [Fintype m] in
/-- Definitional expansion of `linearLogits`. -/
theorem linearLogits_def [DecidableEq n] (W : Matrix m n ℝ) (b : m → ℝ)
    (h : X → EuclideanSpace ℝ n) (x : X) :
    linearLogits W b h x = fun i ↦ (W.toEuclideanLin (h x)).ofLp i + b i :=
  rfl

omit [Fintype m] in
/-- Coordinate evaluation formula for `linearLogits`. -/
@[simp, grind =]
theorem linearLogits_apply [DecidableEq n] (W : Matrix m n ℝ) (b : m → ℝ)
    (h : X → EuclideanSpace ℝ n) (x : X) (i : m) :
    linearLogits W b h x i = (W.toEuclideanLin (h x)).ofLp i + b i :=
  rfl

/-- The $\ell^\infty$ logit perturbation $\|\widetilde{z}(x) - z(x)\|_\infty$ is bounded above
by the Euclidean norm $\|(\widetilde{W} - W) h(x)\|_2$. -/
theorem norm_linearLogits_sub_le_euclideanNorm [DecidableEq n]
    (W Wtilde : Matrix m n ℝ) (b : m → ℝ) (h : X → EuclideanSpace ℝ n) (x : X) :
    ‖linearLogits Wtilde b h x - linearLogits W b h x‖ ≤
      ‖(Wtilde - W).toEuclideanLin (h x)‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro i
  have hdiff : linearLogits Wtilde b h x i - linearLogits W b h x i =
      ((Wtilde - W).toEuclideanLin (h x)).ofLp i := by
    change ((Wtilde *ᵥ (h x).ofLp) i + b i) - ((W *ᵥ (h x).ofLp) i + b i) =
      ((Wtilde - W) *ᵥ (h x).ofLp) i
    rw [Matrix.sub_mulVec, Pi.sub_apply]
    ring
  rw [Pi.sub_apply, hdiff]
  exact PiLp.norm_apply_le ((Wtilde - W).toEuclideanLin (h x)) i

/-- Logit perturbation bound in terms of the spectral norm $\|W - \widetilde{W}\|_2$:
if $\|h(x)\|_2 \le R$, then
$$\|\widetilde{z}(x) - z(x)\|_\infty \le R \, \|W - \widetilde{W}\|_2.$$ -/
theorem norm_linearLogits_sub_le_spectralNorm_mul [DecidableEq n]
    {W Wtilde : Matrix m n ℝ} {b : m → ℝ} {h : X → EuclideanSpace ℝ n} {R : ℝ} {x : X}
    (hx : ‖h x‖ ≤ R) :
    ‖linearLogits Wtilde b h x - linearLogits W b h x‖ ≤
      R * Matrix.spectralNorm (W - Wtilde) := by
  calc ‖linearLogits Wtilde b h x - linearLogits W b h x‖
      ≤ ‖(Wtilde - W).toEuclideanLin (h x)‖ :=
        norm_linearLogits_sub_le_euclideanNorm W Wtilde b h x
    _ ≤ Matrix.spectralNorm (Wtilde - W) * ‖h x‖ :=
        Matrix.norm_toEuclideanLin_le_spectralNorm (Wtilde - W) (h x)
    _ = Matrix.spectralNorm (W - Wtilde) * ‖h x‖ := by
        rw [Matrix.spectralNorm_sub_rev]
    _ ≤ Matrix.spectralNorm (W - Wtilde) * R :=
        mul_le_mul_of_nonneg_left hx (Matrix.spectralNorm_nonneg _)
    _ = R * Matrix.spectralNorm (W - Wtilde) :=
        mul_comm _ _

/-- **Main Theorem (Softmax perturbation under low-rank approximation, subset domain form).**
Let $h : X \to \mathbb{R}^n$ satisfy $\|h(x)\|_2 \le R$ for all $x \in S$. For
$p(x) = \mathrm{softmax}(W h(x) + b)$ and
$\widetilde{p}(x) = \mathrm{softmax}(\widetilde{W} h(x) + b)$,
every $x \in S$ satisfies
$$\|\widetilde{p}(x) - p(x)\|_\infty \le \frac{1}{2} \, R \, \|W - \widetilde{W}\|_2.$$ -/
theorem norm_softmax_linearLogits_sub_le_on [Nonempty m] [DecidableEq n]
    {S : Set X} {W Wtilde : Matrix m n ℝ} {b : m → ℝ} {h : X → EuclideanSpace ℝ n} {R : ℝ}
    (hR : ∀ x ∈ S, ‖h x‖ ≤ R) {x : X} (hx : x ∈ S) :
    ‖Finset.univ.softmax (linearLogits Wtilde b h x) -
        Finset.univ.softmax (linearLogits W b h x)‖ ≤
      1 / 2 * R * Matrix.spectralNorm (W - Wtilde) := by
  calc ‖Finset.univ.softmax (linearLogits Wtilde b h x) -
          Finset.univ.softmax (linearLogits W b h x)‖
      ≤ 1 / 2 * ‖linearLogits Wtilde b h x - linearLogits W b h x‖ :=
        norm_softmax_sub_le_half_norm_sub (linearLogits W b h x) (linearLogits Wtilde b h x)
    _ ≤ 1 / 2 * (R * Matrix.spectralNorm (W - Wtilde)) :=
        mul_le_mul_of_nonneg_left (norm_linearLogits_sub_le_spectralNorm_mul (hR x hx))
          (by positivity)
    _ = 1 / 2 * R * Matrix.spectralNorm (W - Wtilde) := by ring

/-- **Main Theorem (Softmax perturbation under low-rank approximation, global domain form).**
If $\|h(x)\|_2 \le R$ for all $x : X$, then for every $x : X$,
$$\|\widetilde{p}(x) - p(x)\|_\infty \le \frac{1}{2} \, R \, \|W - \widetilde{W}\|_2.$$ -/
theorem norm_softmax_linearLogits_sub_le [Nonempty m] [DecidableEq n]
    {W Wtilde : Matrix m n ℝ} {b : m → ℝ} {h : X → EuclideanSpace ℝ n} {R : ℝ}
    (hR : ∀ x : X, ‖h x‖ ≤ R) (x : X) :
    ‖Finset.univ.softmax (linearLogits Wtilde b h x) -
        Finset.univ.softmax (linearLogits W b h x)‖ ≤
      1 / 2 * R * Matrix.spectralNorm (W - Wtilde) :=
  norm_softmax_linearLogits_sub_le_on (S := Set.univ) (fun y _ ↦ hR y) (Set.mem_univ x)

/-- **Per-class softmax perturbation bound.** Under the hypotheses of
`norm_softmax_linearLogits_sub_le_on`, for every $x \in S$ and every class $c : m$,
$$|\widetilde{p}_c(x) - p_c(x)| \le \frac{1}{2} \, R \, \|W - \widetilde{W}\|_2.$$ -/
theorem abs_softmax_linearLogits_sub_le [Nonempty m] [DecidableEq n]
    {S : Set X} {W Wtilde : Matrix m n ℝ} {b : m → ℝ} {h : X → EuclideanSpace ℝ n} {R : ℝ}
    (hR : ∀ x ∈ S, ‖h x‖ ≤ R) {x : X} (hx : x ∈ S) (c : m) :
    |Finset.univ.softmax (linearLogits Wtilde b h x) c -
        Finset.univ.softmax (linearLogits W b h x) c| ≤
      1 / 2 * R * Matrix.spectralNorm (W - Wtilde) := by
  have hpi := norm_le_pi_norm
    (Finset.univ.softmax (linearLogits Wtilde b h x) -
      Finset.univ.softmax (linearLogits W b h x)) c
  rw [Pi.sub_apply, Real.norm_eq_abs] at hpi
  exact hpi.trans (norm_softmax_linearLogits_sub_le_on hR hx)

end LogitsAndPerturbation

section RemarkInterpretation

variable {X m n : Type*} [Fintype m] [Fintype n]

/-- Spectral approximation error of the rank-`k` truncated SVD equals the `(k + 1)`-st singular
value (0-indexed `W.singularValue k`): $\|W - W_k\|_2 = s_{k+1}$. -/
theorem spectralNorm_sub_truncatedSVD [DecidableEq n] (W : Matrix m n ℝ) (k : ℕ) :
    Matrix.spectralNorm (W - W.truncatedSVD k) = W.singularValue k := by
  rw [Matrix.spectralNorm_eq_l2OpNorm, Matrix.l2_opNorm_sub_truncatedSVD, Matrix.singularValue_def]

/-- **Truncated SVD softmax perturbation bound.** When $\widetilde{W} = W_k$ is the rank-`k`
truncated SVD of $W$, for every $x \in S$,
$$\|\widetilde{p}(x) - p(x)\|_\infty \le \frac{1}{2} \, R \, s_{k+1}.$$ -/
theorem norm_softmax_truncatedSVD_sub_le [Nonempty m] [DecidableEq n]
    {S : Set X} {W : Matrix m n ℝ} {b : m → ℝ} {h : X → EuclideanSpace ℝ n} {R : ℝ}
    (hR : ∀ x ∈ S, ‖h x‖ ≤ R) (k : ℕ) {x : X} (hx : x ∈ S) :
    ‖Finset.univ.softmax (linearLogits (W.truncatedSVD k) b h x) -
        Finset.univ.softmax (linearLogits W b h x)‖ ≤
      1 / 2 * R * W.singularValue k := by
  have hmain := norm_softmax_linearLogits_sub_le_on
    (W := W) (Wtilde := W.truncatedSVD k) (b := b) hR hx
  rwa [spectralNorm_sub_truncatedSVD] at hmain

/-- Exponentiating the logarithmic RSI spectral error decay bound
$\log(E / s^2) \le \frac{1}{m - 1} \log H$ yields $E \le s^2 H^{1 / (m - 1)}$. -/
theorem rpow_bound_of_log_div_le {E s m H : ℝ}
    (hE : 0 < E) (hs : 0 < s) (hH : 0 < H)
    (hlog : Real.log (E / s ^ 2) ≤ (1 / (m - 1)) * Real.log H) :
    E ≤ s ^ 2 * H ^ (1 / (m - 1)) := by
  have hs2 : 0 < s ^ 2 := sq_pos_of_pos hs
  have hexp : Real.exp (Real.log (E / s ^ 2)) ≤ Real.exp ((1 / (m - 1)) * Real.log H) :=
    Real.exp_le_exp.mpr hlog
  rw [Real.exp_log (div_pos hE hs2), mul_comm, ← Real.rpow_def_of_pos hH] at hexp
  exact ((div_le_iff₀ hs2).mp hexp).trans_eq (mul_comm _ _)

/-- As the number of matrix multiplications $m \to \infty$, the amplification factor
$H^{1 / (m - 1)}$ converges to $1$ for every $H > 0$. -/
theorem tendsto_rpow_inv_sub_one_atTop {H : ℝ} (hH : 0 < H) :
    Filter.Tendsto (fun m : ℝ ↦ H ^ (1 / (m - 1))) Filter.atTop (nhds 1) := by
  have h1 : Filter.Tendsto (fun m : ℝ ↦ 1 / (m - 1)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (Filter.tendsto_id.atTop_add tendsto_const_nhds)
  simpa using Filter.Tendsto.rpow tendsto_const_nhds h1 (Or.inl hH.ne')

/-- Statement predicate for the logarithmic expected spectral error decay bound of
randomized subspace iteration cited from Tropp and Webber (`arXiv:2306.12418`, Theorem 9.1):
for expected squared spectral error `expErrSq`, `(k + 1)`-st singular value `s`, matrix-vector
multiplication count `m > 1`, and spectral constant `H > 1`,
$\log(\mathrm{expErrSq} / s^2) \le \frac{1}{m - 1} \log H$. -/
def TroppWebberRsiExpectedErrorBound (expErrSq s m H : ℝ) : Prop :=
  0 < expErrSq ∧ 0 < s ∧ 1 < m ∧ 1 < H ∧
    Real.log (expErrSq / s ^ 2) ≤ (1 / (m - 1)) * Real.log H

/-- Definitional expansion of `TroppWebberRsiExpectedErrorBound`. -/
theorem troppWebberRsiExpectedErrorBound_def (expErrSq s m H : ℝ) :
    TroppWebberRsiExpectedErrorBound expErrSq s m H ↔
      0 < expErrSq ∧ 0 < s ∧ 1 < m ∧ 1 < H ∧
        Real.log (expErrSq / s ^ 2) ≤ (1 / (m - 1)) * Real.log H :=
  Iff.rfl

/-- Conditional consequence combining `TroppWebberRsiExpectedErrorBound` (`arXiv:2306.12418`,
Theorem 9.1) with the deterministic softmax perturbation theorem: if
`expProbSq ≤ (1 / 4) * R ^ 2 * expErrSq`, then
$\mathrm{expProbSq} \le \frac{1}{4} R^2 s^2 H^{1 / (m - 1)}$. -/
theorem expected_softmax_bound_of_troppWebber {expProbSq expErrSq R s m H : ℝ}
    (hTW : TroppWebberRsiExpectedErrorBound expErrSq s m H)
    (hlink : expProbSq ≤ 1 / 4 * R ^ 2 * expErrSq) :
    expProbSq ≤ 1 / 4 * R ^ 2 * (s ^ 2 * H ^ (1 / (m - 1))) := by
  rcases hTW with ⟨hE, hs, _, hH, hlog⟩
  have hspec := rpow_bound_of_log_div_le hE hs (zero_lt_one.trans hH) hlog
  exact hlink.trans (mul_le_mul_of_nonneg_left hspec (by positivity))

end RemarkInterpretation

section SanityWitness

/-- Non-degenerate `2 × 2` intended-domain witness verifying joint satisfiability of the main
theorem hypotheses (`W ≠ W̃`, `‖h ()‖ ≤ 1`, `‖W - W̃‖₂ = 1`) and strict positivity of the
softmax perturbation bounded by `1 / 2`. -/
theorem exists_softmaxPerturbation_fin2_witness :
    ∃ (W Wtilde : Matrix (Fin 2) (Fin 2) ℝ) (h : Unit → EuclideanSpace ℝ (Fin 2)),
      W ≠ Wtilde ∧
      ‖h ()‖ ≤ 1 ∧
      Matrix.spectralNorm (W - Wtilde) = 1 ∧
      0 < ‖Finset.univ.softmax (linearLogits Wtilde 0 h ()) -
          Finset.univ.softmax (linearLogits W 0 h ())‖ ∧
      ‖Finset.univ.softmax (linearLogits Wtilde 0 h ()) -
          Finset.univ.softmax (linearLogits W 0 h ())‖ ≤
        1 / 2 * 1 * Matrix.spectralNorm (W - Wtilde) := by
  let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![3, 1]
  let Wtilde : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![3, 0]
  let h : Unit → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![0, 1]
  have hne : W ≠ Wtilde := by
    intro heq
    have h11 := congrFun (congrFun heq 1) 1
    simp [W, Wtilde] at h11
  have hfeat : ‖h ()‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [h, Fin.sum_univ_two]
  have hdiffMat : W - Wtilde = Matrix.diagonal ![0, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [W, Wtilde, Matrix.diagonal]
  have hspec : Matrix.spectralNorm (W - Wtilde) = 1 := by
    rw [hdiffMat]
    refine le_antisymm ?_ ?_
    · rw [Matrix.spectralNorm_le_iff zero_le_one]
      intro x
      rw [one_mul, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      refine Real.sqrt_le_sqrt ?_
      change ∑ i : Fin 2, ‖(Matrix.diagonal (![0, 1] : Fin 2 → ℝ) *ᵥ x.ofLp) i‖ ^ 2 ≤
        ∑ i : Fin 2, ‖x.ofLp i‖ ^ 2
      simp [Fin.sum_univ_two, Matrix.mulVec, dotProduct]
      nlinarith [sq_nonneg (x.ofLp 0)]
    · have h1 := Matrix.norm_toEuclideanLin_le_spectralNorm
        (Matrix.diagonal (![0, 1] : Fin 2 → ℝ)) (h ())
      have happly : ‖(Matrix.diagonal (![0, 1] : Fin 2 → ℝ)).toEuclideanLin (h ())‖ = 1 := by
        rw [EuclideanSpace.norm_eq]
        change Real.sqrt
          (∑ i : Fin 2, ‖(Matrix.diagonal (![0, 1] : Fin 2 → ℝ) *ᵥ (h ()).ofLp) i‖ ^ 2) = 1
        simp [h, Fin.sum_univ_two, Matrix.mulVec, dotProduct]
      rw [happly, hfeat, mul_one] at h1
      exact h1
  have hbound := norm_softmax_linearLogits_sub_le
    (W := W) (Wtilde := Wtilde) (b := 0) (h := h) (R := 1) (fun _ ↦ hfeat.le) ()
  have hpos : 0 < ‖Finset.univ.softmax (linearLogits Wtilde 0 h ()) -
      Finset.univ.softmax (linearLogits W 0 h ())‖ := by
    rw [norm_pos_iff]
    intro heq
    have h0 := congrFun heq 0
    simp only [Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at h0
    have hval1 : linearLogits Wtilde 0 h () = ![0, 0] := by
      ext i
      change (Wtilde *ᵥ (h ()).ofLp) i + 0 = ![0, 0] i
      fin_cases i <;> simp [Wtilde, h, Matrix.mulVec, dotProduct]
    have hval2 : linearLogits W 0 h () = ![0, 1] := by
      ext i
      change (W *ᵥ (h ()).ofLp) i + 0 = ![0, 1] i
      fin_cases i <;> simp [W, h, Matrix.mulVec, dotProduct]
    rw [hval1, hval2] at h0
    simp only [Finset.softmax_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.exp_zero] at h0
    have hexp1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
    have hdenom1 : (1 + 1 : ℝ) ≠ 0 := by norm_num
    have hdenom2 : (1 + Real.exp 1 : ℝ) ≠ 0 := by linarith
    rw [div_eq_div_iff hdenom1 hdenom2] at h0
    linarith
  exact ⟨W, Wtilde, h, hne, hfeat.le, hspec, hpos, hbound⟩

end SanityWitness

end

end Papers.arxiv_2604_02659
