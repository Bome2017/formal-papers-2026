module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heike Faßbender, Serkan Gugercin, Till
   Peters, "Bilinear Systems with Quadratic Outputs: $\mathcal{H}_2$ Analysis, Optimality
   Conditions for Model Reduction, and Algorithmic Solutions", arXiv:2607.19507v1,
   https://arxiv.org/abs/2607.19507v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_19507.Reachability

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Volterra Kernels and $\mathcal{H}_2$ Inner Product and Norm for BQO Systems

Formalization of the Volterra kernels, $\mathcal{H}_2$ inner product and norm, trace
characterizations, error-system $\mathcal{H}_2$ formulas, and bilinear/LQO specializations from
Section 4 (`\label{sec:4}`) of `arXiv:2607.19507` (*Bilinear Systems with Quadratic Outputs:
$\mathcal{H}_2$ Analysis, Optimality Conditions for Model Reduction, and Algorithmic Solutions* by
Heike Faßbender, Serkan Gugercin, and Till Peters).

## Main declarations

* `voltLinearKernel`, `voltQuadKernel`, `h2Inner`, `h2NormSq`: linear and quadratic Volterra
  kernels, the BQO $\mathcal{H}_2$ inner product, and the squared $\mathcal{H}_2$ norm.
* `h2Inner_eq_trace`, `h2Inner_eq_neg_trace_obs`, `h2NormSq_eq_trace`, `h2NormSq_eq_trace_obs`:
  explicit trace representations in terms of `crossReachGramian`, `crossObsSylvSol`, `reachGramian`,
  and `obsLyapSol`.
* `h2NormSq_err_eq_bilin`, `h2NormSq_err_eq`, `h2NormSq_err_eq_obs`: bilinear expansion and exact
  trace formulas for `\Vert \mathcal{S} - \widehat{\mathcal{S}} \Vert_{\mathcal{H}_2}^2`.
* Bilinear (`M = 0`) and LQO (`N = 0`) special-case reductions.

## Source correspondence

* Section 4 (`\label{sec:4}`): `voltLinearKernel` and `voltQuadKernel` (`\eqref{eq:volt_kern}`),
  `h2Inner` and `h2NormSq` (`\label{def:H2skp}`), `h2Inner_eq_trace`, `h2Inner_eq_neg_trace_obs`,
  `h2NormSq_eq_trace`, `h2NormSq_eq_trace_obs` (`\label{theo:normS}`), `h2NormSq_err_eq`,
  `h2NormSq_err_eq_obs`, `h2NormSq_err_eq_bilin` (`\label{cor:H2err}`), and the bilinear/LQO
  special-case reductions from the remark on `M = 0` and `N = 0`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2607_19507

open Filter MeasureTheory Topology
open scoped Kronecker Matrix

/-! ### 1. Volterra Kernels, $\mathcal{H}_2$ Inner Product, and $\mathcal{H}_2$ Norm -/

section VolterraAndH2Def

private lemma trace_mul_transpose_comm {a b : Type*} [Fintype a] [Fintype b]
    (A B : Matrix a b ℝ) : (A * Bᵀ).trace = (B * Aᵀ).trace := by
  rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]

variable {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- Linear-output Volterra kernel `h_{C,i+1}(t) = C * \bar{P}_{i+1}(t)`. -/
def voltLinearKernel (S : BqoRealization n m p) (i : ℕ) (t : Fin (i + 1) → ℝ) :
    Matrix p (ReachCol m i) ℝ := S.C * reachMap S i t

theorem voltLinearKernel_def (S : BqoRealization n m p) (i : ℕ) (t : Fin (i + 1) → ℝ) :
    voltLinearKernel S i t = S.C * reachMap S i t := rfl

/-- Quadratic-output Volterra kernel
`h_{M,i+1,j+1}(t, \bar{t}) = \mathfrak{M} * (\bar{P}_{i+1}(t) \otimes \bar{P}_{j+1}(\bar{t}))`.
-/
def voltQuadKernel (S : BqoRealization n m p) (i j : ℕ)
    (t : Fin (i + 1) → ℝ) (tbar : Fin (j + 1) → ℝ) :
    Matrix p (ReachCol m i × ReachCol m j) ℝ :=
  S.Mfrak * (reachMap S i t ⊗ₖ reachMap S j tbar)

theorem voltQuadKernel_def (S : BqoRealization n m p) (i j : ℕ)
    (t : Fin (i + 1) → ℝ) (tbar : Fin (j + 1) → ℝ) :
    voltQuadKernel S i j t tbar = S.Mfrak * (reachMap S i t ⊗ₖ reachMap S j tbar) := rfl

theorem voltLinearKernel_err {r : Type*} [Fintype r] [DecidableEq r]
    (S : BqoRealization n m p) (Shat : BqoRealization r m p) (i : ℕ) (t : Fin (i + 1) → ℝ) :
    voltLinearKernel (S.err Shat) i t = voltLinearKernel S i t - voltLinearKernel Shat i t := by
  rw [voltLinearKernel_def, BqoRealization.err_C, reachMap_err, concatCols_mul_stackRows,
    Matrix.neg_mul, ← sub_eq_add_neg, voltLinearKernel_def, voltLinearKernel_def]

theorem voltQuadKernel_err {r : Type*} [Fintype r] [DecidableEq r]
    (S : BqoRealization n m p) (Shat : BqoRealization r m p)
    (i j : ℕ) (t : Fin (i + 1) → ℝ) (tbar : Fin (j + 1) → ℝ) :
    voltQuadKernel (S.err Shat) i j t tbar =
      voltQuadKernel S i j t tbar - voltQuadKernel Shat i j t tbar := by
  rw [voltQuadKernel_def, reachMap_err, reachMap_err, voltQuadKernel_def, voltQuadKernel_def]
  ext j_out ⟨c₁, c₂⟩
  simp only [Matrix.mul_apply, BqoRealization.Mfrak_apply, BqoRealization.err_M,
    Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Fintype.sum_sum_type,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
    Matrix.fromBlocks_apply₂₂, Matrix.neg_apply, Matrix.zero_apply, stackRows_apply_inl,
    stackRows_apply_inr, zero_mul, Finset.sum_const_zero, add_zero, Matrix.sub_apply,
    neg_mul, Finset.sum_neg_distrib, zero_sub, ← sub_eq_add_neg]

/-- $\mathcal{H}_2$ inner product of BQO realizations `S` and `Shat`, defined via the linear and
quadratic Volterra kernels. -/
def h2Inner {r : Type*} [Fintype p] [Fintype r] [DecidableEq r]
    (S : BqoRealization n m p) (Shat : BqoRealization r m p) : ℝ :=
  (∑' i : ℕ, ∫ t in Set.pi Set.univ (fun _ : Fin (i + 1) ↦ Set.Ici (0 : ℝ)),
      (voltLinearKernel S i t * (voltLinearKernel Shat i t)ᵀ).trace) +
    (∑' ij : ℕ × ℕ, ∫ tt in
        (Set.pi Set.univ fun _ : Fin (ij.1 + 1) ↦ Set.Ici (0 : ℝ)) ×ˢ
        (Set.pi Set.univ fun _ : Fin (ij.2 + 1) ↦ Set.Ici (0 : ℝ)),
      (voltQuadKernel S ij.1 ij.2 tt.1 tt.2 *
        (voltQuadKernel Shat ij.1 ij.2 tt.1 tt.2)ᵀ).trace)

theorem h2Inner_def {r : Type*} [Fintype p] [Fintype r] [DecidableEq r]
    (S : BqoRealization n m p) (Shat : BqoRealization r m p) :
    h2Inner S Shat =
      (∑' i : ℕ, ∫ t in Set.pi Set.univ (fun _ : Fin (i + 1) ↦ Set.Ici (0 : ℝ)),
          (voltLinearKernel S i t * (voltLinearKernel Shat i t)ᵀ).trace) +
        (∑' ij : ℕ × ℕ, ∫ tt in
            (Set.pi Set.univ fun _ : Fin (ij.1 + 1) ↦ Set.Ici (0 : ℝ)) ×ˢ
            (Set.pi Set.univ fun _ : Fin (ij.2 + 1) ↦ Set.Ici (0 : ℝ)),
          (voltQuadKernel S ij.1 ij.2 tt.1 tt.2 *
            (voltQuadKernel Shat ij.1 ij.2 tt.1 tt.2)ᵀ).trace) := rfl

/-- Squared $\mathcal{H}_2$ norm `\Vert \mathcal{S} \Vert_{\mathcal{H}_2}^2` of a BQO realization
`S`. -/
def h2NormSq [Fintype p] (S : BqoRealization n m p) : ℝ := h2Inner S S

theorem h2NormSq_def [Fintype p] (S : BqoRealization n m p) : h2NormSq S = h2Inner S S := rfl

theorem h2Inner_symm {r : Type*} [Fintype p] [Fintype r] [DecidableEq r]
    (S : BqoRealization n m p) (Shat : BqoRealization r m p) :
    h2Inner S Shat = h2Inner Shat S := by
  simp only [h2Inner_def]; congr 1
  · exact tsum_congr fun i ↦ integral_congr_ae (Eventually.of_forall fun t ↦
      trace_mul_transpose_comm _ _)
  · exact tsum_congr fun ij ↦ integral_congr_ae (Eventually.of_forall fun tt ↦
      trace_mul_transpose_comm _ _)

theorem h2Inner_self_eq_frobNormSq_sum [Fintype p] (S : BqoRealization n m p) :
    h2NormSq S =
      (∑' i : ℕ, ∫ t in Set.pi Set.univ (fun _ : Fin (i + 1) ↦ Set.Ici (0 : ℝ)),
          frobNormSq (voltLinearKernel S i t)) +
        (∑' ij : ℕ × ℕ, ∫ tt in
            (Set.pi Set.univ fun _ : Fin (ij.1 + 1) ↦ Set.Ici (0 : ℝ)) ×ˢ
            (Set.pi Set.univ fun _ : Fin (ij.2 + 1) ↦ Set.Ici (0 : ℝ)),
          frobNormSq (voltQuadKernel S ij.1 ij.2 tt.1 tt.2)) := by
  simp only [h2NormSq_def, h2Inner_def, frobNormSq_eq_trace_mul_transpose]

theorem h2NormSq_nonneg [Fintype p] (S : BqoRealization n m p) : 0 ≤ h2NormSq S := by
  rw [h2Inner_self_eq_frobNormSq_sum]
  refine add_nonneg (tsum_nonneg fun i ↦ setIntegral_nonneg
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ici) fun t _ ↦ frobNormSq_nonneg _)
    (tsum_nonneg fun ij ↦ setIntegral_nonneg
      ((MeasurableSet.univ_pi fun _ ↦ measurableSet_Ici).prod
        (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ici)) fun tt _ ↦ frobNormSq_nonneg _)

end VolterraAndH2Def

/-! ### 4. Volterra-to-Trace Theorems, Error-System Formulas, and Special Cases -/

section H2TraceAndError

section IntegrabilityAndEvaluation

private def linTraceCLM {n p r : Type*} [Fintype n] [Fintype p] [Fintype r]
    (C : Matrix p n ℝ) (Chat : Matrix p r ℝ) : Matrix n r ℝ →L[ℝ] ℝ where
  toFun Z := (C * Z * Chatᵀ).trace
  map_add' Z₁ Z₂ := by rw [Matrix.mul_add, Matrix.add_mul, Matrix.trace_add]
  map_smul' c Z := by rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, RingHom.id_apply]
  cont := ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).matrix_trace

private lemma continuous_kronecker_right {l m n p : Type*} (A : Matrix l m ℝ) :
    Continuous fun B : Matrix n p ℝ ↦ A ⊗ₖ B := by
  refine continuous_pi fun ik ↦ continuous_pi fun jl ↦ ?_
  change Continuous fun B : Matrix n p ℝ ↦ A ik.1 jl.1 * B ik.2 jl.2
  exact continuous_const.mul ((continuous_apply jl.2).comp (continuous_apply ik.2))

private lemma continuous_kronecker_left {l m n p : Type*} (B : Matrix n p ℝ) :
    Continuous fun A : Matrix l m ℝ ↦ A ⊗ₖ B := by
  refine continuous_pi fun ik ↦ continuous_pi fun jl ↦ ?_
  change Continuous fun A : Matrix l m ℝ ↦ A ik.1 jl.1 * B ik.2 jl.2
  exact ((continuous_apply jl.1).comp
    (continuous_apply ik.1 : Continuous fun A : Matrix l m ℝ ↦ A ik.1)).mul continuous_const

private def quadTraceRightCLM {n p r : Type*} [Fintype n] [Fintype p] [Fintype r]
    (Mfrak : Matrix p (n × n) ℝ) (MhatFrak : Matrix p (r × r) ℝ) (U : Matrix n r ℝ) :
    Matrix n r ℝ →L[ℝ] ℝ where
  toFun V := (Mfrak * (U ⊗ₖ V) * MhatFrakᵀ).trace
  map_add' V₁ V₂ := by rw [Matrix.kronecker_add, Matrix.mul_add, Matrix.add_mul, Matrix.trace_add]
  map_smul' c V := by
    rw [Matrix.kronecker_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul,
      RingHom.id_apply]
  cont := ((continuous_const.matrix_mul (continuous_kronecker_right U)).matrix_mul
    continuous_const).matrix_trace

private def quadTraceLeftCLM {n p r : Type*} [Fintype n] [Fintype p] [Fintype r]
    (Mfrak : Matrix p (n × n) ℝ) (MhatFrak : Matrix p (r × r) ℝ) (V : Matrix n r ℝ) :
    Matrix n r ℝ →L[ℝ] ℝ where
  toFun U := (Mfrak * (U ⊗ₖ V) * MhatFrakᵀ).trace
  map_add' U₁ U₂ := by rw [Matrix.add_kronecker, Matrix.mul_add, Matrix.add_mul, Matrix.trace_add]
  map_smul' c U := by
    rw [Matrix.smul_kronecker, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul,
      RingHom.id_apply]
  cont := ((continuous_const.matrix_mul (continuous_kronecker_left V)).matrix_mul
    continuous_const).matrix_trace

open scoped Matrix.Norms.L2Operator in
private lemma abs_trace_Mfrak_kronecker_le {n p r : Type*}
    [Fintype n] [Fintype p] [Fintype r] [DecidableEq r]
    (Mfrak : Matrix p (n × n) ℝ) (MhatFrak : Matrix p (r × r) ℝ) (U V : Matrix n r ℝ) :
    |(Mfrak * (U ⊗ₖ V) * MhatFrakᵀ).trace| ≤
      (∑ j : p, ∑ ab₁ : n × n, ∑ ab₂ : r × r, |Mfrak j ab₁| * |MhatFrak j ab₂|) *
        l2OpNorm U * l2OpNorm V := by
  have hexp : (Mfrak * (U ⊗ₖ V) * MhatFrakᵀ).trace =
      ∑ j : p, ∑ ab₁ : n × n, ∑ ab₂ : r × r,
        Mfrak j ab₁ * MhatFrak j ab₂ * (U ab₁.1 ab₂.1 * V ab₁.2 ab₂.2) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.kroneckerMap_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun ab₁ _ ↦ ?_
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun ab₂ _ ↦ by ring
  rw [hexp, Finset.sum_mul, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [Finset.sum_mul, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ab₁ _ ↦ ?_)
  rw [Finset.sum_mul, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ab₂ _ ↦ ?_)
  rw [abs_mul, abs_mul, abs_mul, mul_assoc (|Mfrak j ab₁| * |MhatFrak j ab₂|)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (norm_apply_le_l2OpNorm U ab₁.1 ab₂.1)
    (norm_apply_le_l2OpNorm V ab₁.2 ab₂.2) (abs_nonneg _) (l2OpNorm_nonneg U))
    (mul_nonneg (abs_nonneg _) (abs_nonneg _))

variable {n m p r : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
  [Fintype p] [Fintype r] [DecidableEq r]

private lemma voltLinearKernel_trace_eq (S : BqoRealization n m p) (Shat : BqoRealization r m p)
    (i : ℕ) (t : Fin (i + 1) → ℝ) :
    (voltLinearKernel S i t * (voltLinearKernel Shat i t)ᵀ).trace =
      linTraceCLM S.C Shat.C (reachMap S i t * (reachMap Shat i t)ᵀ) := by
  change (S.C * reachMap S i t * (Shat.C * reachMap Shat i t)ᵀ).trace =
    (S.C * (reachMap S i t * (reachMap Shat i t)ᵀ) * Shat.Cᵀ).trace
  rw [Matrix.transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]

private lemma voltQuadKernel_trace_eq (S : BqoRealization n m p) (Shat : BqoRealization r m p)
    (i j : ℕ) (t : Fin (i + 1) → ℝ) (tbar : Fin (j + 1) → ℝ) :
    (voltQuadKernel S i j t tbar * (voltQuadKernel Shat i j t tbar)ᵀ).trace =
      (S.Mfrak * ((reachMap S i t * (reachMap Shat i t)ᵀ) ⊗ₖ
        (reachMap S j tbar * (reachMap Shat j tbar)ᵀ)) * Shat.Mfrakᵀ).trace := by
  change (S.Mfrak * (reachMap S i t ⊗ₖ reachMap S j tbar) *
      (Shat.Mfrak * (reachMap Shat i t ⊗ₖ reachMap Shat j tbar))ᵀ).trace = _
  have htr : (reachMap Shat i t ⊗ₖ reachMap Shat j tbar)ᵀ =
      (reachMap Shat i t)ᵀ ⊗ₖ (reachMap Shat j tbar)ᵀ :=
    (Matrix.kroneckerMap_transpose (· * ·) (reachMap Shat i t) (reachMap Shat j tbar)).symm
  rw [Matrix.transpose_mul, htr, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ Shat.Mfrakᵀ,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_assoc]

theorem integrableOn_trace_voltLinearKernel
    {S : BqoRealization n m p} {Shat : BqoRealization r m p} {α β αhat βhat : ℝ}
    (hA : IsExpDecay S.A α β) (hAhat : IsExpDecay Shat.A αhat βhat) (i : ℕ) :
    IntegrableOn
      (fun t : Fin (i + 1) → ℝ ↦ (voltLinearKernel S i t * (voltLinearKernel Shat i t)ᵀ).trace)
      (Set.pi Set.univ fun _ : Fin (i + 1) ↦ Set.Ici (0 : ℝ)) := by
  open scoped Matrix.Norms.L2Operator in
  exact ((linTraceCLM S.C Shat.C).integrable_comp
    (integrableOn_crossReachIntegrand hA hAhat i)).congr
    (Eventually.of_forall fun t ↦ (voltLinearKernel_trace_eq S Shat i t).symm)

theorem integral_trace_voltLinearKernel
    {S : BqoRealization n m p} {Shat : BqoRealization r m p} {α β αhat βhat : ℝ}
    (hA : IsExpDecay S.A α β) (hAhat : IsExpDecay Shat.A αhat βhat) (i : ℕ) :
    (∫ t in Set.pi Set.univ (fun _ : Fin (i + 1) ↦ Set.Ici (0 : ℝ)),
        (voltLinearKernel S i t * (voltLinearKernel Shat i t)ᵀ).trace) =
      (S.C * crossReachTerm S Shat i * Shat.Cᵀ).trace := by
  open scoped Matrix.Norms.L2Operator in
  simp_rw [voltLinearKernel_trace_eq]
  exact (linTraceCLM S.C Shat.C).integral_comp_comm (integrableOn_crossReachIntegrand hA hAhat i)

theorem summable_integral_trace_voltLinearKernel
    {S : BqoRealization n m p} {Shat : BqoRealization r m p} {α β αhat βhat : ℝ}
    (hA : IsExpDecay S.A α β) (hAhat : IsExpDecay Shat.A αhat βhat)
    (hN : l2OpNorm S.Nmat ^ 2 < 2 * α / β ^ 2)
    (hNhat : l2OpNorm Shat.Nmat ^ 2 < 2 * αhat / βhat ^ 2) :
    Summable fun i : ℕ ↦
      ∫ t in Set.pi Set.univ (fun _ : Fin (i + 1) ↦ Set.Ici (0 : ℝ)),
        (voltLinearKernel S i t * (voltLinearKernel Shat i t)ᵀ).trace := by
  simp_rw [integral_trace_voltLinearKernel hA hAhat]
  exact (linTraceCLM S.C Shat.C).summable (summable_crossReachTerm hA hAhat hN hNhat)

theorem tsum_integral_trace_voltLinearKernel
    {S : BqoRealization n m p} {Shat : BqoRealization r m p} {α β αhat βhat : ℝ}
    (hA : IsExpDecay S.A α β) (hAhat : IsExpDecay Shat.A αhat βhat)
    (hN : l2OpNorm S.Nmat ^ 2 < 2 * α / β ^ 2)
    (hNhat : l2OpNorm Shat.Nmat ^ 2 < 2 * αhat / βhat ^ 2) :
    (∑' i : ℕ, ∫ t in Set.pi Set.univ (fun _ : Fin (i + 1) ↦ Set.Ici (0 : ℝ)),
        (voltLinearKernel S i t * (voltLinearKernel Shat i t)ᵀ).trace) =
      (S.C * crossReachGramian S Shat * Shat.Cᵀ).trace := by
  simp_rw [integral_trace_voltLinearKernel hA hAhat]
  simpa [linTraceCLM, tsum_crossReachTerm_eq hA hAhat hN hNhat] using
    ((linTraceCLM S.C Shat.C).map_tsum (summable_crossReachTerm hA hAhat hN hNhat)).symm

theorem integrableOn_trace_voltQuadKernel
    {S : BqoRealization n m p} {Shat : BqoRealization r m p} {α β αhat βhat : ℝ}
    (hA : IsExpDecay S.A α β) (hAhat : IsExpDecay Shat.A αhat βhat) (i j : ℕ) :
    IntegrableOn
      (fun tt : (Fin (i + 1) → ℝ) × (Fin (j + 1) → ℝ) ↦
        (voltQuadKernel S i j tt.1 tt.2 * (voltQuadKernel Shat i j tt.1 tt.2)ᵀ).trace)
      ((Set.pi Set.univ fun _ : Fin (i + 1) ↦ Set.Ici (0 : ℝ)) ×ˢ
        (Set.pi Set.univ fun _ : Fin (j + 1) ↦ Set.Ici (0 : ℝ))) := by
  have h1 : Continuous fun tt : (Fin (i + 1) → ℝ) × (Fin (j + 1) → ℝ) ↦
      reachMap S i tt.1 * (reachMap Shat i tt.1)ᵀ :=
    ((continuous_reachMap S i).comp continuous_fst).matrix_mul
      ((continuous_reachMap Shat i).comp continuous_fst).matrix_transpose
  have h2 : Continuous fun tt : (Fin (i + 1) → ℝ) × (Fin (j + 1) → ℝ) ↦
      reachMap S j tt.2 * (reachMap Shat j tt.2)ᵀ :=
    ((continuous_reachMap S j).comp continuous_snd).matrix_mul
      ((continuous_reachMap Shat j).comp continuous_snd).matrix_transpose
  have hk : Continuous fun tt : (Fin (i + 1) → ℝ) × (Fin (j + 1) → ℝ) ↦
      (reachMap S i tt.1 * (reachMap Shat i tt.1)ᵀ) ⊗ₖ
        (reachMap S j tt.2 * (reachMap Shat j tt.2)ᵀ) := by
    refine continuous_pi fun ik ↦ continuous_pi fun jl ↦ ?_
    change Continuous fun tt : (Fin (i + 1) → ℝ) × (Fin (j + 1) → ℝ) ↦
      (reachMap S i tt.1 * (reachMap Shat i tt.1)ᵀ) ik.1 jl.1 *
        (reachMap S j tt.2 * (reachMap Shat j tt.2)ᵀ) ik.2 jl.2
    exact ((continuous_apply jl.1).comp ((continuous_apply ik.1).comp h1)).mul
      ((continuous_apply jl.2).comp ((continuous_apply ik.2).comp h2))
  have hcont : Continuous fun tt : (Fin (i + 1) → ℝ) × (Fin (j + 1) → ℝ) ↦
      (voltQuadKernel S i j tt.1 tt.2 * (voltQuadKernel Shat i j tt.1 tt.2)ᵀ).trace := by
    simpa only [voltQuadKernel_trace_eq] using
      ((continuous_const.matrix_mul hk).matrix_mul continuous_const).matrix_trace
  have hprod : IntegrableOn
      (fun tt : (Fin (i + 1) → ℝ) × (Fin (j + 1) → ℝ) ↦
        (∏ k : Fin (i + 1), Real.exp (-(α + αhat) * tt.1 k)) *
          (∏ l : Fin (j + 1), Real.exp (-(α + αhat) * tt.2 l)))
      ((Set.pi Set.univ fun _ : Fin (i + 1) ↦ Set.Ici (0 : ℝ)) ×ˢ
        (Set.pi Set.univ fun _ : Fin (j + 1) ↦ Set.Ici (0 : ℝ))) := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact (integrableOn_prod_exp_neg_nonneg (k := i + 1)
      (add_pos hA.alpha_pos hAhat.alpha_pos)).mul_prod
      (integrableOn_prod_exp_neg_nonneg (k := j + 1) (add_pos hA.alpha_pos hAhat.alpha_pos))
  let C_M := ∑ j_p : p, ∑ ab₁ : n × n, ∑ ab₂ : r × r, |S.Mfrak j_p ab₁| * |Shat.Mfrak j_p ab₂|
  let K_i := (β * βhat * l2OpNorm S.B * l2OpNorm Shat.B) *
    (β * βhat * l2OpNorm S.Nmat * l2OpNorm Shat.Nmat) ^ i
  let K_j := (β * βhat * l2OpNorm S.B * l2OpNorm Shat.B) *
    (β * βhat * l2OpNorm S.Nmat * l2OpNorm Shat.Nmat) ^ j
  have hC_M : 0 ≤ C_M := by positivity
  have hK_i : 0 ≤ K_i := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hA.beta_pos.le
    hAhat.beta_pos.le) (l2OpNorm_nonneg _)) (l2OpNorm_nonneg _)) (pow_nonneg (mul_nonneg
    (mul_nonneg (mul_nonneg hA.beta_pos.le hAhat.beta_pos.le) (l2OpNorm_nonneg _))
    (l2OpNorm_nonneg _)) _)
  refine (hprod.const_mul (C_M * K_i * K_j)).mono' hcont.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem ((MeasurableSet.univ_pi fun _ ↦ measurableSet_Ici).prod
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ici))] with tt htt
  rw [voltQuadKernel_trace_eq, Real.norm_eq_abs]
  calc |(S.Mfrak * ((reachMap S i tt.1 * (reachMap Shat i tt.1)ᵀ) ⊗ₖ
          (reachMap S j tt.2 * (reachMap Shat j tt.2)ᵀ)) * Shat.Mfrakᵀ).trace|
      ≤ C_M * l2OpNorm (reachMap S i tt.1 * (reachMap Shat i tt.1)ᵀ) *
          l2OpNorm (reachMap S j tt.2 * (reachMap Shat j tt.2)ᵀ) :=
        abs_trace_Mfrak_kronecker_le S.Mfrak Shat.Mfrak _ _
    _ ≤ C_M * (K_i * ∏ k : Fin (i + 1), Real.exp (-(α + αhat) * tt.1 k)) *
          (K_j * ∏ l : Fin (j + 1), Real.exp (-(α + αhat) * tt.2 l)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (l2OpNorm_reachMap_mul_transpose_le hA hAhat i
          fun k ↦ htt.1 k (Set.mem_univ k)) hC_M) (l2OpNorm_reachMap_mul_transpose_le hA hAhat j
          fun l ↦ htt.2 l (Set.mem_univ l)) (l2OpNorm_nonneg _)
          (mul_nonneg hC_M (mul_nonneg hK_i (Finset.prod_nonneg fun _ _ ↦ Real.exp_nonneg _)))
    _ = _ := by ring

theorem integral_trace_voltQuadKernel
    {S : BqoRealization n m p} {Shat : BqoRealization r m p} {α β αhat βhat : ℝ}
    (hA : IsExpDecay S.A α β) (hAhat : IsExpDecay Shat.A αhat βhat) (i j : ℕ) :
    (∫ tt in
        (Set.pi Set.univ fun _ : Fin (i + 1) ↦ Set.Ici (0 : ℝ)) ×ˢ
        (Set.pi Set.univ fun _ : Fin (j + 1) ↦ Set.Ici (0 : ℝ)),
        (voltQuadKernel S i j tt.1 tt.2 * (voltQuadKernel Shat i j tt.1 tt.2)ᵀ).trace) =
      (S.Mfrak * (crossReachTerm S Shat i ⊗ₖ crossReachTerm S Shat j) * Shat.Mfrakᵀ).trace := by
  open scoped Matrix.Norms.L2Operator in
  rw [Measure.volume_eq_prod, setIntegral_prod _ (integrableOn_trace_voltQuadKernel hA hAhat i j)]
  simp_rw [voltQuadKernel_trace_eq]
  have hinner (t : Fin (i + 1) → ℝ) := (quadTraceRightCLM S.Mfrak Shat.Mfrak
    (reachMap S i t * (reachMap Shat i t)ᵀ)).integral_comp_comm
    (integrableOn_crossReachIntegrand hA hAhat j)
  change (∫ t in _, ∫ tbar in _, _) = _
  simp_rw [show ∀ t : Fin (i + 1) → ℝ,
      (∫ tbar in Set.pi Set.univ (fun _ : Fin (j + 1) ↦ Set.Ici (0 : ℝ)),
        (S.Mfrak * ((reachMap S i t * (reachMap Shat i t)ᵀ) ⊗ₖ
          (reachMap S j tbar * (reachMap Shat j tbar)ᵀ)) * Shat.Mfrakᵀ).trace) =
      (S.Mfrak * ((reachMap S i t * (reachMap Shat i t)ᵀ) ⊗ₖ crossReachTerm S Shat j) *
        Shat.Mfrakᵀ).trace from hinner]
  exact (quadTraceLeftCLM S.Mfrak Shat.Mfrak (crossReachTerm S Shat j)).integral_comp_comm
    (integrableOn_crossReachIntegrand hA hAhat i)

theorem summable_integral_trace_voltQuadKernel
    {S : BqoRealization n m p} {Shat : BqoRealization r m p} {α β αhat βhat : ℝ}
    (hA : IsExpDecay S.A α β) (hAhat : IsExpDecay Shat.A αhat βhat)
    (hN : l2OpNorm S.Nmat ^ 2 < 2 * α / β ^ 2)
    (hNhat : l2OpNorm Shat.Nmat ^ 2 < 2 * αhat / βhat ^ 2) :
    Summable fun ij : ℕ × ℕ ↦
      ∫ tt in
        (Set.pi Set.univ fun _ : Fin (ij.1 + 1) ↦ Set.Ici (0 : ℝ)) ×ˢ
        (Set.pi Set.univ fun _ : Fin (ij.2 + 1) ↦ Set.Ici (0 : ℝ)),
        (voltQuadKernel S ij.1 ij.2 tt.1 tt.2 *
          (voltQuadKernel Shat ij.1 ij.2 tt.1 tt.2)ᵀ).trace := by
  simp_rw [fun ij : ℕ × ℕ ↦ integral_trace_voltQuadKernel hA hAhat ij.1 ij.2]
  let C_M := ∑ j_p : p, ∑ ab₁ : n × n, ∑ ab₂ : r × r, |S.Mfrak j_p ab₁| * |Shat.Mfrak j_p ab₂|
  let c := biquadContractionRate α β αhat βhat (l2OpNorm S.Nmat) (l2OpNorm Shat.Nmat)
  have hc0 : 0 ≤ c := biquadContractionRate_nonneg hA.alpha_pos hA.beta_pos hAhat.alpha_pos
    hAhat.beta_pos (l2OpNorm_nonneg _) (l2OpNorm_nonneg _)
  have hc1 : c < 1 := biquadContractionRate_lt_one hA.alpha_pos hA.beta_pos hAhat.alpha_pos
    hAhat.beta_pos (l2OpNorm_nonneg _) (l2OpNorm_nonneg _) hN hNhat
  have hC_M : 0 ≤ C_M := by positivity
  let K := C_M * l2OpNorm (crossReachTerm S Shat 0) * l2OpNorm (crossReachTerm S Shat 0)
  have hK : 0 ≤ K := mul_nonneg (mul_nonneg hC_M (l2OpNorm_nonneg _)) (l2OpNorm_nonneg _)
  have hdom : Summable fun ij : ℕ × ℕ ↦ K * c ^ ij.1 * c ^ ij.2 := by
    refine (summable_prod_of_nonneg (f := fun ij : ℕ × ℕ ↦ K * c ^ ij.1 * c ^ ij.2)
      fun ij ↦ mul_nonneg (mul_nonneg hK (pow_nonneg hc0 _)) (pow_nonneg hc0 _)).mpr ⟨?_, ?_⟩
    · exact fun i ↦ by
        simpa [mul_assoc] using (summable_geometric_of_lt_one hc0 hc1).mul_left (K * c ^ i)
    · have hinner : (fun i : ℕ ↦ ∑' j : ℕ, K * c ^ i * c ^ j) =
          fun i : ℕ ↦ (K * ∑' j : ℕ, c ^ j) * c ^ i := by
        ext i; simp only [mul_assoc, tsum_mul_left]; ring
      rw [hinner]; exact (summable_geometric_of_lt_one hc0 hc1).mul_left _
  refine Summable.of_norm_bounded hdom fun ij ↦ ?_
  rw [Real.norm_eq_abs]
  calc |(S.Mfrak * (crossReachTerm S Shat ij.1 ⊗ₖ crossReachTerm S Shat ij.2) *
          Shat.Mfrakᵀ).trace|
      ≤ C_M * l2OpNorm (crossReachTerm S Shat ij.1) * l2OpNorm (crossReachTerm S Shat ij.2) :=
        abs_trace_Mfrak_kronecker_le S.Mfrak Shat.Mfrak _ _
    _ ≤ C_M * (c ^ ij.1 * l2OpNorm (crossReachTerm S Shat 0)) *
          (c ^ ij.2 * l2OpNorm (crossReachTerm S Shat 0)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (l2OpNorm_crossReachTerm_le hA hAhat ij.1) hC_M)
          (l2OpNorm_crossReachTerm_le hA hAhat ij.2) (l2OpNorm_nonneg _)
          (mul_nonneg hC_M (mul_nonneg (pow_nonneg hc0 _) (l2OpNorm_nonneg _)))
    _ = K * c ^ ij.1 * c ^ ij.2 := by dsimp [K]; ring

theorem tsum_integral_trace_voltQuadKernel
    {S : BqoRealization n m p} {Shat : BqoRealization r m p} {α β αhat βhat : ℝ}
    (hA : IsExpDecay S.A α β) (hAhat : IsExpDecay Shat.A αhat βhat)
    (hN : l2OpNorm S.Nmat ^ 2 < 2 * α / β ^ 2)
    (hNhat : l2OpNorm Shat.Nmat ^ 2 < 2 * αhat / βhat ^ 2) :
    (∑' ij : ℕ × ℕ, ∫ tt in
        (Set.pi Set.univ fun _ : Fin (ij.1 + 1) ↦ Set.Ici (0 : ℝ)) ×ˢ
        (Set.pi Set.univ fun _ : Fin (ij.2 + 1) ↦ Set.Ici (0 : ℝ)),
        (voltQuadKernel S ij.1 ij.2 tt.1 tt.2 *
          (voltQuadKernel Shat ij.1 ij.2 tt.1 tt.2)ᵀ).trace) =
      (S.Mfrak * (crossReachGramian S Shat ⊗ₖ crossReachGramian S Shat) * Shat.Mfrakᵀ).trace := by
  have hs := summable_integral_trace_voltQuadKernel hA hAhat hN hNhat
  have hsX := summable_crossReachTerm hA hAhat hN hNhat
  have hX := tsum_crossReachTerm_eq hA hAhat hN hNhat
  rw [hs.tsum_prod' (fun i ↦ hs.comp_injective (Prod.mk_right_injective i))]
  simp_rw [integral_trace_voltQuadKernel hA hAhat]
  have hinner (i : ℕ) :
      (∑' j : ℕ, (S.Mfrak * (crossReachTerm S Shat i ⊗ₖ crossReachTerm S Shat j) *
        Shat.Mfrakᵀ).trace) =
      (S.Mfrak * (crossReachTerm S Shat i ⊗ₖ crossReachGramian S Shat) * Shat.Mfrakᵀ).trace := by
    simpa [quadTraceRightCLM, hX] using
      ((quadTraceRightCLM S.Mfrak Shat.Mfrak (crossReachTerm S Shat i)).map_tsum hsX).symm
  simp_rw [hinner]
  simpa [quadTraceLeftCLM, hX] using
    ((quadTraceLeftCLM S.Mfrak Shat.Mfrak (crossReachGramian S Shat)).map_tsum hsX).symm

theorem h2Inner_eq_iterated
    {S : BqoRealization n m p} {Shat : BqoRealization r m p} {α β αhat βhat : ℝ}
    (hA : IsExpDecay S.A α β) (hAhat : IsExpDecay Shat.A αhat βhat)
    (hN : l2OpNorm S.Nmat ^ 2 < 2 * α / β ^ 2)
    (hNhat : l2OpNorm Shat.Nmat ^ 2 < 2 * αhat / βhat ^ 2) :
    h2Inner S Shat =
      (∑' i : ℕ, ∫ t in Set.pi Set.univ (fun _ : Fin (i + 1) ↦ Set.Ici (0 : ℝ)),
          (voltLinearKernel S i t * (voltLinearKernel Shat i t)ᵀ).trace) +
        (∑' i : ℕ, ∑' j : ℕ, ∫ tt in
            (Set.pi Set.univ fun _ : Fin (i + 1) ↦ Set.Ici (0 : ℝ)) ×ˢ
            (Set.pi Set.univ fun _ : Fin (j + 1) ↦ Set.Ici (0 : ℝ)),
          (voltQuadKernel S i j tt.1 tt.2 *
            (voltQuadKernel Shat i j tt.1 tt.2)ᵀ).trace) := by
  have hs := summable_integral_trace_voltQuadKernel hA hAhat hN hNhat
  rw [h2Inner_def, hs.tsum_prod' (fun i ↦ hs.comp_injective (Prod.mk_right_injective i))]

end IntegrabilityAndEvaluation

section NormTheorems

variable {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype p]

/-- Explicit trace formula for the $\mathcal{H}_2$ inner product in terms of the cross-Gramian
`X = crossReachGramian S Shat`. -/
theorem h2Inner_eq_trace {r : Type*} [Fintype r] [DecidableEq r]
    {S : BqoRealization n m p} {Shat : BqoRealization r m p} {α β αhat βhat : ℝ}
    (hA : IsExpDecay S.A α β) (hAhat : IsExpDecay Shat.A αhat βhat)
    (hM : ∀ j, (S.M j).IsSymm)
    (hN : l2OpNorm S.Nmat ^ 2 < 2 * α / β ^ 2)
    (hNhat : l2OpNorm Shat.Nmat ^ 2 < 2 * αhat / βhat ^ 2) :
    h2Inner S Shat =
      (S.C * crossReachGramian S Shat * Shat.Cᵀ).trace +
        ∑ j : p, ((crossReachGramian S Shat)ᵀ * S.M j * crossReachGramian S Shat *
          Shat.M j).trace := by
  rw [h2Inner_def, tsum_integral_trace_voltLinearKernel hA hAhat hN hNhat,
    tsum_integral_trace_voltQuadKernel hA hAhat hN hNhat,
    trace_Mfrak_kronecker_MhatFrak_of_isSymm hM]

/-- Dual trace formula for the $\mathcal{H}_2$ inner product in terms of `crossObsSylvSol S Shat`.
-/
theorem h2Inner_eq_neg_trace_obs {r : Type*} [Fintype r] [DecidableEq r]
    {S : BqoRealization n m p} {Shat : BqoRealization r m p} {α β αhat βhat : ℝ}
    (hA : IsExpDecay S.A α β) (hAhat : IsExpDecay Shat.A αhat βhat)
    (hM : ∀ j, (S.M j).IsSymm) (hMhat : ∀ j, (Shat.M j).IsSymm)
    (hN : l2OpNorm S.Nmat ^ 2 < 2 * α / β ^ 2)
    (hNhat : l2OpNorm Shat.Nmat ^ 2 < 2 * αhat / βhat ^ 2)
    (hNT : l2OpNorm S.NTmat ^ 2 < 2 * α / β ^ 2)
    (hNThat : l2OpNorm Shat.NTmat ^ 2 < 2 * αhat / βhat ^ 2) :
    h2Inner S Shat = -(S.Bᵀ * crossObsSylvSol S Shat * Shat.B).trace := by
  rw [h2Inner_eq_trace hA hAhat hM hN hNhat]
  let X := crossReachGramian S Shat; let Y := crossObsSylvSol S Shat
  have hY : S.Aᵀ * Y + Y * (Shat.Aᵀ)ᵀ + ∑ k : m, (S.N k)ᵀ * Y * Shat.N k +
      (-(∑ j : p, S.M j * X * Shat.M j + S.Cᵀ * Shat.C)) = 0 := by
    rw [Matrix.transpose_transpose]
    dsimp only [X, Y]
    rw [← crossObsSylvSol_eq hA hAhat hNT hNThat]; abel
  have hadj := trace_transpose_mul_eq_of_biquadSylv (crossReachGramian_eq hA hAhat hN hNhat) hY
  have hlhs : ((S.B * Shat.Bᵀ)ᵀ * Y).trace = (S.Bᵀ * Y * Shat.B).trace := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc, Matrix.trace_mul_comm]
  have hrhs : ((-(∑ j : p, S.M j * X * Shat.M j + S.Cᵀ * Shat.C))ᵀ * X).trace =
      -((S.C * X * Shat.Cᵀ).trace + ∑ j : p, (Xᵀ * S.M j * X * Shat.M j).trace) := by
    rw [Matrix.transpose_neg, Matrix.neg_mul, Matrix.trace_neg, Matrix.transpose_add,
      Matrix.transpose_sum, Matrix.add_mul, Matrix.sum_mul, Matrix.trace_add, Matrix.trace_sum]
    have hC : ((S.Cᵀ * Shat.C)ᵀ * X).trace = (S.C * X * Shat.Cᵀ).trace := by
      rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc, Matrix.trace_mul_comm]
    have hMsum : (∑ j : p, ((S.M j * X * Shat.M j)ᵀ * X).trace) =
        ∑ j : p, (Xᵀ * S.M j * X * Shat.M j).trace := Finset.sum_congr rfl fun j _ ↦ by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, (hM j).eq, (hMhat j).eq, Matrix.mul_assoc,
        Matrix.mul_assoc, Matrix.trace_mul_comm (Shat.M j)]
    rw [hC, hMsum, add_comm]
  rw [hlhs, hrhs] at hadj; linarith

/-- Explicit trace formula for the squared $\mathcal{H}_2$ norm in terms of `reachGramian S`. -/
theorem h2NormSq_eq_trace {S : BqoRealization n m p} {α β : ℝ}
    (hA : IsExpDecay S.A α β) (hM : ∀ j, (S.M j).IsSymm)
    (hN : l2OpNorm S.Nmat ^ 2 < 2 * α / β ^ 2) :
    h2NormSq S =
      (S.C * reachGramian S * S.Cᵀ).trace +
        ∑ j : p, (reachGramian S * S.M j * reachGramian S * S.M j).trace := by
  rw [h2NormSq_def, h2Inner_eq_trace hA hA hM hN hN, crossReachGramian_self,
    (isSymm_reachGramian hA hN).eq]

/-- Dual trace formula for the squared $\mathcal{H}_2$ norm in terms of `obsLyapSol S`. -/
theorem h2NormSq_eq_trace_obs {S : BqoRealization n m p} {α β : ℝ}
    (hA : IsExpDecay S.A α β) (hM : ∀ j, (S.M j).IsSymm)
    (hN : l2OpNorm S.Nmat ^ 2 < 2 * α / β ^ 2)
    (hNT : l2OpNorm S.NTmat ^ 2 < 2 * α / β ^ 2) :
    h2NormSq S = (S.Bᵀ * obsLyapSol S * S.B).trace := by
  rw [h2NormSq_def, h2Inner_eq_neg_trace_obs hA hA hM hM hN hN hNT hNT, crossObsSylvSol_self,
    Matrix.mul_neg, Matrix.neg_mul, Matrix.trace_neg, neg_neg]

end NormTheorems

section ErrorNormTheorems

private lemma trace_sub_mul_transpose_sub {a b : Type*} [Fintype a] [Fintype b]
    (A B : Matrix a b ℝ) :
    ((A - B) * (A - B)ᵀ).trace = (A * Aᵀ).trace - 2 * (A * Bᵀ).trace + (B * Bᵀ).trace := by
  rw [Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.trace_sub,
    Matrix.trace_sub, Matrix.trace_sub, trace_mul_transpose_comm B A]
  ring

private lemma setIntegral_sub_two_mul_add {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} {f₁ f₂ f₃ : α → ℝ}
    (h₁ : IntegrableOn f₁ s μ) (h₂ : IntegrableOn f₂ s μ) (h₃ : IntegrableOn f₃ s μ) :
    (∫ x in s, (f₁ x - 2 * f₂ x + f₃ x) ∂μ) =
      (∫ x in s, f₁ x ∂μ) - 2 * (∫ x in s, f₂ x ∂μ) + (∫ x in s, f₃ x ∂μ) := by
  have h12 : (∫ x in s, (f₁ x - 2 * f₂ x) ∂μ) =
      (∫ x in s, f₁ x ∂μ) - 2 * (∫ x in s, f₂ x ∂μ) := by
    rw [← integral_const_mul, ← integral_sub h₁ (h₂.const_mul 2)]
  simpa only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, h12] using
    integral_add (h₁.sub (h₂.const_mul 2)) h₃

private lemma tsum_sub_two_mul_add {ι : Type*} {f₁ f₂ f₃ : ι → ℝ}
    (h₁ : Summable f₁) (h₂ : Summable f₂) (h₃ : Summable f₃) :
    (∑' i : ι, (f₁ i - 2 * f₂ i + f₃ i)) =
      (∑' i : ι, f₁ i) - 2 * (∑' i : ι, f₂ i) + ∑' i : ι, f₃ i := by
  rw [Summable.tsum_add (h₁.sub (h₂.mul_left 2)) h₃, Summable.tsum_sub h₁ (h₂.mul_left 2),
    tsum_mul_left]

private lemma trace_fromBlocks {a b : Type*} [Fintype a] [Fintype b]
    (A : Matrix a a ℝ) (B : Matrix a b ℝ) (C : Matrix b a ℝ) (D : Matrix b b ℝ) :
    (Matrix.fromBlocks A B C D).trace = A.trace + D.trace := by
  simp [Matrix.trace, Matrix.diag, Fintype.sum_sum_type]

private lemma trace_err_C_fromBlocks_mul_C_transpose {n m p r : Type*}
    [Fintype n] [Fintype p] [Fintype r]
    (S : BqoRealization n m p) (Shat : BqoRealization r m p)
    (P : Matrix n n ℝ) (X : Matrix n r ℝ) (Phat : Matrix r r ℝ) :
    ((S.err Shat).C * Matrix.fromBlocks P X Xᵀ Phat * (S.err Shat).Cᵀ).trace =
      (S.C * P * S.Cᵀ).trace - 2 * (S.C * X * Shat.Cᵀ).trace +
        (Shat.C * Phat * Shat.Cᵀ).trace := by
  have h1 : (S.err Shat).C * Matrix.fromBlocks P X Xᵀ Phat =
      concatCols (S.C * P - Shat.C * Xᵀ) (S.C * X - Shat.C * Phat) := by
    ext i j
    cases j <;> simp [BqoRealization.err_C, Matrix.mul_apply, Fintype.sum_sum_type, sub_eq_add_neg]
  have h2 : (S.err Shat).Cᵀ = stackRows S.Cᵀ (-Shat.Cᵀ) := by
    ext i j; cases i <;> simp [BqoRealization.err_C]
  rw [h1, h2, concatCols_mul_stackRows, Matrix.trace_add]
  have hcr : (Shat.C * Xᵀ * S.Cᵀ).trace = (S.C * X * Shat.Cᵀ).trace := by
    rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.transpose_transpose, Matrix.mul_assoc]
  simp only [Matrix.sub_mul, Matrix.mul_neg, Matrix.trace_sub, Matrix.trace_neg, hcr]; ring

private lemma trace_err_fromBlocks_M {n m p r : Type*} [Fintype n] [Fintype r]
    (S : BqoRealization n m p) (Shat : BqoRealization r m p)
    (P : Matrix n n ℝ) (X : Matrix n r ℝ) (Phat : Matrix r r ℝ) (j : p) :
    (Matrix.fromBlocks P X Xᵀ Phat * (S.err Shat).M j *
        Matrix.fromBlocks P X Xᵀ Phat * (S.err Shat).M j).trace =
      (P * S.M j * P * S.M j).trace - 2 * (Xᵀ * S.M j * X * Shat.M j).trace +
        (Phat * Shat.M j * Phat * Shat.M j).trace := by
  rw [BqoRealization.err_M]
  have hmul : Matrix.fromBlocks P X Xᵀ Phat * Matrix.fromBlocks (S.M j) 0 0 (-Shat.M j) =
      Matrix.fromBlocks (P * S.M j) (-(X * Shat.M j)) (Xᵀ * S.M j) (-(Phat * Shat.M j)) := by
    simp [Matrix.fromBlocks_multiply]
  rw [hmul, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, trace_fromBlocks]
  have hcr : (Xᵀ * S.M j * X * Shat.M j).trace = (X * Shat.M j * Xᵀ * S.M j).trace := by
    calc (Xᵀ * S.M j * X * Shat.M j).trace
        = (Shat.M j * (Xᵀ * S.M j * X)).trace := Matrix.trace_mul_comm _ _
      _ = (Shat.M j * Xᵀ * (S.M j * X)).trace := by simp only [Matrix.mul_assoc]
      _ = (S.M j * X * (Shat.M j * Xᵀ)).trace := Matrix.trace_mul_comm _ _
      _ = (S.M j * (X * Shat.M j * Xᵀ)).trace := by simp only [Matrix.mul_assoc]
      _ = (X * Shat.M j * Xᵀ * S.M j).trace := Matrix.trace_mul_comm _ _
  simp only [Matrix.add_mul, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_zero,
    Matrix.trace_add, Matrix.trace_neg, Matrix.trace_zero, Matrix.mul_assoc] at *
  linarith

private lemma trace_err_B_transpose_fromBlocks_mul_B {n m p r : Type*}
    [Fintype n] [Fintype m] [Fintype r]
    (S : BqoRealization n m p) (Shat : BqoRealization r m p)
    (Q : Matrix n n ℝ) (Y : Matrix n r ℝ) (Qhat : Matrix r r ℝ) :
    ((S.err Shat).Bᵀ * Matrix.fromBlocks Q Y Yᵀ Qhat * (S.err Shat).B).trace =
      (S.Bᵀ * Q * S.B).trace + 2 * (S.Bᵀ * Y * Shat.B).trace + (Shat.Bᵀ * Qhat * Shat.B).trace := by
  have h1 : (S.err Shat).Bᵀ = concatCols S.Bᵀ Shat.Bᵀ := by
    rw [BqoRealization.err_B, transpose_stackRows]
  have h2 : Matrix.fromBlocks Q Y Yᵀ Qhat * (S.err Shat).B =
      stackRows (Q * S.B + Y * Shat.B) (Yᵀ * S.B + Qhat * Shat.B) := by
    ext i j; cases i <;> simp [BqoRealization.err_B, Matrix.mul_apply, Fintype.sum_sum_type]
  rw [Matrix.mul_assoc, h1, h2, concatCols_mul_stackRows, Matrix.trace_add]
  have hcr : (Shat.Bᵀ * (Yᵀ * S.B)).trace = (S.Bᵀ * Y * Shat.B).trace := by
    rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.transpose_transpose, Matrix.mul_assoc]
  simp only [Matrix.mul_add, Matrix.trace_add, hcr, Matrix.mul_assoc]; ring

variable {n m p r : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
  [Fintype p] [Fintype r] [DecidableEq r]

/-- Bilinear expansion of the error-system $\mathcal{H}_2$ norm squared, proved directly from the
Volterra kernel difference identities without extra joint error-norm contraction bounds. -/
theorem h2NormSq_err_eq_bilin
    {S : BqoRealization n m p} {Shat : BqoRealization r m p} {α β αhat βhat : ℝ}
    (hA : IsExpDecay S.A α β) (hAhat : IsExpDecay Shat.A αhat βhat)
    (hN : l2OpNorm S.Nmat ^ 2 < 2 * α / β ^ 2)
    (hNhat : l2OpNorm Shat.Nmat ^ 2 < 2 * αhat / βhat ^ 2) :
    h2NormSq (S.err Shat) = h2NormSq S - 2 * h2Inner S Shat + h2NormSq Shat := by
  have hlin_int (i : ℕ) :=
    setIntegral_sub_two_mul_add (integrableOn_trace_voltLinearKernel hA hA i)
      (integrableOn_trace_voltLinearKernel hA hAhat i)
      (integrableOn_trace_voltLinearKernel hAhat hAhat i)
  simp_rw [← trace_sub_mul_transpose_sub, ← voltLinearKernel_err] at hlin_int
  have hquad_int (ij : ℕ × ℕ) :=
    setIntegral_sub_two_mul_add (integrableOn_trace_voltQuadKernel hA hA ij.1 ij.2)
      (integrableOn_trace_voltQuadKernel hA hAhat ij.1 ij.2)
      (integrableOn_trace_voltQuadKernel hAhat hAhat ij.1 ij.2)
  simp_rw [← trace_sub_mul_transpose_sub, ← voltQuadKernel_err] at hquad_int
  have hlin_sum := tsum_sub_two_mul_add (summable_integral_trace_voltLinearKernel hA hA hN hN)
    (summable_integral_trace_voltLinearKernel hA hAhat hN hNhat)
    (summable_integral_trace_voltLinearKernel hAhat hAhat hNhat hNhat)
  have hquad_sum := tsum_sub_two_mul_add (summable_integral_trace_voltQuadKernel hA hA hN hN)
    (summable_integral_trace_voltQuadKernel hA hAhat hN hNhat)
    (summable_integral_trace_voltQuadKernel hAhat hAhat hNhat hNhat)
  simp_rw [← hlin_int] at hlin_sum; simp_rw [← hquad_int] at hquad_sum
  rw [h2NormSq_def, h2Inner_def, hlin_sum, hquad_sum, h2NormSq_def, h2NormSq_def, h2Inner_def,
    h2Inner_def, h2Inner_def]
  ring

/-- Error-system squared $\mathcal{H}_2$ norm in terms of `reachGramian S`, `reachGramian Shat`,
and `crossReachGramian S Shat`. -/
theorem h2NormSq_err_eq
    {S : BqoRealization n m p} {Shat : BqoRealization r m p} {α β αhat βhat : ℝ}
    (hA : IsExpDecay S.A α β) (hAhat : IsExpDecay Shat.A αhat βhat)
    (hM : ∀ j, (S.M j).IsSymm) (hMhat : ∀ j, (Shat.M j).IsSymm)
    (hN : l2OpNorm S.Nmat ^ 2 < 2 * α / β ^ 2)
    (hNhat : l2OpNorm Shat.Nmat ^ 2 < 2 * αhat / βhat ^ 2) :
    let P := reachGramian S; let Phat := reachGramian Shat; let X := crossReachGramian S Shat
    h2NormSq (S.err Shat) =
      (S.C * P * S.Cᵀ).trace - 2 * (S.C * X * Shat.Cᵀ).trace + (Shat.C * Phat * Shat.Cᵀ).trace +
        ∑ j : p, ((P * S.M j * P * S.M j).trace -
          2 * (Xᵀ * S.M j * X * Shat.M j).trace + (Phat * Shat.M j * Phat * Shat.M j).trace) := by
  intro P Phat X
  have hsum : (∑ j : p, ((P * S.M j * P * S.M j).trace -
      2 * (Xᵀ * S.M j * X * Shat.M j).trace + (Phat * Shat.M j * Phat * Shat.M j).trace)) =
      (∑ j : p, (P * S.M j * P * S.M j).trace) - 2 * (∑ j : p, (Xᵀ * S.M j * X * Shat.M j).trace) +
        ∑ j : p, (Phat * Shat.M j * Phat * Shat.M j).trace := by
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
  rw [h2NormSq_err_eq_bilin hA hAhat hN hNhat, h2NormSq_eq_trace hA hM hN,
    h2Inner_eq_trace hA hAhat hM hN hNhat, h2NormSq_eq_trace hAhat hMhat hNhat, hsum]
  change _ = _; ring

/-- Dual trace formula for the error-system squared $\mathcal{H}_2$ norm in terms of `obsLyapSol S`,
`obsLyapSol Shat`, and `crossObsSylvSol S Shat`. -/
theorem h2NormSq_err_eq_obs
    {S : BqoRealization n m p} {Shat : BqoRealization r m p} {α β αhat βhat : ℝ}
    (hA : IsExpDecay S.A α β) (hAhat : IsExpDecay Shat.A αhat βhat)
    (hM : ∀ j, (S.M j).IsSymm) (hMhat : ∀ j, (Shat.M j).IsSymm)
    (hN : l2OpNorm S.Nmat ^ 2 < 2 * α / β ^ 2)
    (hNhat : l2OpNorm Shat.Nmat ^ 2 < 2 * αhat / βhat ^ 2)
    (hNT : l2OpNorm S.NTmat ^ 2 < 2 * α / β ^ 2)
    (hNThat : l2OpNorm Shat.NTmat ^ 2 < 2 * αhat / βhat ^ 2) :
    let Q := obsLyapSol S; let Qhat := obsLyapSol Shat; let Y := crossObsSylvSol S Shat
    h2NormSq (S.err Shat) =
      (S.Bᵀ * Q * S.B).trace + 2 * (S.Bᵀ * Y * Shat.B).trace + (Shat.Bᵀ * Qhat * Shat.B).trace := by
  intro Q Qhat Y
  rw [h2NormSq_err_eq_bilin hA hAhat hN hNhat, h2NormSq_eq_trace_obs hA hM hN hNT,
    h2Inner_eq_neg_trace_obs hA hAhat hM hMhat hN hNhat hNT hNThat,
    h2NormSq_eq_trace_obs hAhat hMhat hNhat hNThat]
  ring

/-- Consistency with the block error-system reachability Gramian `reachGramian (S.err Shat)`. -/
theorem h2NormSq_err_eq_reachGramian_err
    {S : BqoRealization n m p} {Shat : BqoRealization r m p} {α β αhat βhat : ℝ}
    (hA : IsExpDecay S.A α β) (hAhat : IsExpDecay Shat.A αhat βhat)
    (hM : ∀ j, (S.M j).IsSymm) (hMhat : ∀ j, (Shat.M j).IsSymm)
    (hN : l2OpNorm S.Nmat ^ 2 < 2 * α / β ^ 2)
    (hNhat : l2OpNorm Shat.Nmat ^ 2 < 2 * αhat / βhat ^ 2) :
    h2NormSq (S.err Shat) =
      ((S.err Shat).C * reachGramian (S.err Shat) * (S.err Shat).Cᵀ).trace +
        ∑ j : p, (reachGramian (S.err Shat) * (S.err Shat).M j *
          reachGramian (S.err Shat) * (S.err Shat).M j).trace := by
  rw [reachGramian_err hA hAhat hN hNhat, trace_err_C_fromBlocks_mul_C_transpose,
    h2NormSq_err_eq hA hAhat hM hMhat hN hNhat]
  congr 1; exact Finset.sum_congr rfl fun j _ ↦ (trace_err_fromBlocks_M _ _ _ _ _ j).symm

/-- Consistency with the block error-system dual Lyapunov solution `obsLyapSol (S.err Shat)`. -/
theorem h2NormSq_err_eq_obsLyapSol_err
    {S : BqoRealization n m p} {Shat : BqoRealization r m p} {α β αhat βhat : ℝ}
    (hA : IsExpDecay S.A α β) (hAhat : IsExpDecay Shat.A αhat βhat)
    (hM : ∀ j, (S.M j).IsSymm) (hMhat : ∀ j, (Shat.M j).IsSymm)
    (hN : l2OpNorm S.Nmat ^ 2 < 2 * α / β ^ 2)
    (hNhat : l2OpNorm Shat.Nmat ^ 2 < 2 * αhat / βhat ^ 2)
    (hNT : l2OpNorm S.NTmat ^ 2 < 2 * α / β ^ 2)
    (hNThat : l2OpNorm Shat.NTmat ^ 2 < 2 * αhat / βhat ^ 2) :
    h2NormSq (S.err Shat) =
      ((S.err Shat).Bᵀ * obsLyapSol (S.err Shat) * (S.err Shat).B).trace := by
  rw [obsLyapSol_err hA hAhat hM hMhat hN hNhat hNT hNThat,
    trace_err_B_transpose_fromBlocks_mul_B,
    h2NormSq_err_eq_obs hA hAhat hM hMhat hN hNhat hNT hNThat]

end ErrorNormTheorems

section SpecialCases

/-! #### Bilinear (`M = 0`) and LQO (`N = 0`) Specializations -/

private lemma Mfrak_eq_zero_of_M_eq_zero {n m p : Type*} {S : BqoRealization n m p}
    (hM : ∀ j, S.M j = 0) : S.Mfrak = 0 := by
  ext j ⟨a, b⟩; simp [BqoRealization.Mfrak_apply, hM j]

private lemma isSymm_of_M_eq_zero {n m p : Type*} {S : BqoRealization n m p}
    (hM : ∀ j, S.M j = 0) (j : p) : (S.M j).IsSymm := by
  rw [hM j]; exact Matrix.isSymm_zero

theorem Nmat_eq_zero_of_N_eq_zero {n m p : Type*} {S : BqoRealization n m p}
    (hN : ∀ k, S.N k = 0) : S.Nmat = 0 := by
  ext i ⟨k, j⟩; simp [BqoRealization.Nmat_apply, hN k]

theorem NTmat_eq_zero_of_N_eq_zero {n m p : Type*} {S : BqoRealization n m p}
    (hN : ∀ k, S.N k = 0) : S.NTmat = 0 := by
  ext i ⟨k, j⟩; simp [BqoRealization.NTmat_apply, hN k]

section BilinearAndLqo

variable {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m]

theorem l2OpNorm_Nmat_sq_lt_of_N_eq_zero [DecidableEq m]
    {S : BqoRealization n m p} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hN : ∀ k, S.N k = 0) :
    l2OpNorm S.Nmat ^ 2 < 2 * α / β ^ 2 := by
  rw [Nmat_eq_zero_of_N_eq_zero hN, l2OpNorm_zero, zero_pow (by norm_num)]; positivity

theorem l2OpNorm_NTmat_sq_lt_of_N_eq_zero [DecidableEq m]
    {S : BqoRealization n m p} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hN : ∀ k, S.N k = 0) :
    l2OpNorm S.NTmat ^ 2 < 2 * α / β ^ 2 := by
  rw [NTmat_eq_zero_of_N_eq_zero hN, l2OpNorm_zero, zero_pow (by norm_num)]; positivity

theorem reachMap_succ_of_N_eq_zero [DecidableEq m]
    {S : BqoRealization n m p} (hN : ∀ k, S.N k = 0) (i : ℕ) (t : Fin (i + 2) → ℝ) :
    reachMap S (i + 1) t = 0 := by
  rw [reachMap_succ, Nmat_eq_zero_of_N_eq_zero hN, Matrix.mul_zero, Matrix.zero_mul]; rfl

theorem crossReachGramian_of_N_eq_zero {r : Type*} [Fintype r] [DecidableEq r]
    {S : BqoRealization n m p} {Shat : BqoRealization r m p} {α β αhat βhat : ℝ}
    (hA : IsExpDecay S.A α β) (hAhat : IsExpDecay Shat.A αhat βhat)
    (hN : ∀ k, S.N k = 0) (hNhat : ∀ k, Shat.N k = 0) :
    crossReachGramian S Shat = biquadSylvBase S.A Shat.A (S.B * Shat.Bᵀ) := by
  classical
  have h1 := l2OpNorm_Nmat_sq_lt_of_N_eq_zero hA.alpha_pos hA.beta_pos hN
  have h2 := l2OpNorm_Nmat_sq_lt_of_N_eq_zero hAhat.alpha_pos hAhat.beta_pos hNhat
  refine biquadSylvSolve_eq_of_eq_of_isUnit (isUnit_biquadSylvOp_of_bounds hA hAhat h1 h2) ?_
  rw [biquadSylvOp_apply, mul_biquadSylvBase_add_mul_transpose hA hAhat]; simp [hN]

theorem reachGramian_of_N_eq_zero {S : BqoRealization n m p} {α β : ℝ}
    (hA : IsExpDecay S.A α β) (hN : ∀ k, S.N k = 0) :
    reachGramian S = biquadSylvBase S.A S.A (S.B * S.Bᵀ) :=
  crossReachGramian_of_N_eq_zero hA hA hN hN

section WithOutputAndDecidableM

variable [DecidableEq m] [Fintype p]

theorem h2Inner_eq_of_M_eq_zero {r : Type*} [Fintype r] [DecidableEq r]
    {S : BqoRealization n m p} (Shat : BqoRealization r m p) (hM : ∀ j, S.M j = 0) :
    h2Inner S Shat =
      ∑' i : ℕ, ∫ t in Set.pi Set.univ (fun _ : Fin (i + 1) ↦ Set.Ici (0 : ℝ)),
        (voltLinearKernel S i t * (voltLinearKernel Shat i t)ᵀ).trace := by
  simp [h2Inner_def, voltQuadKernel_def, Mfrak_eq_zero_of_M_eq_zero hM]

theorem h2NormSq_eq_of_M_eq_zero {S : BqoRealization n m p} (hM : ∀ j, S.M j = 0) :
    h2NormSq S =
      ∑' i : ℕ, ∫ t in Set.pi Set.univ (fun _ : Fin (i + 1) ↦ Set.Ici (0 : ℝ)),
        frobNormSq (voltLinearKernel S i t) := by
  simp [h2Inner_self_eq_frobNormSq_sum, voltQuadKernel_def, Mfrak_eq_zero_of_M_eq_zero hM,
    frobNormSq_def]

theorem h2Inner_eq_trace_of_M_eq_zero {r : Type*} [Fintype r] [DecidableEq r]
    {S : BqoRealization n m p} {Shat : BqoRealization r m p} {α β αhat βhat : ℝ}
    (hA : IsExpDecay S.A α β) (hAhat : IsExpDecay Shat.A αhat βhat)
    (hM : ∀ j, S.M j = 0) (hN : l2OpNorm S.Nmat ^ 2 < 2 * α / β ^ 2)
    (hNhat : l2OpNorm Shat.Nmat ^ 2 < 2 * αhat / βhat ^ 2) :
    h2Inner S Shat = (S.C * crossReachGramian S Shat * Shat.Cᵀ).trace := by
  rw [h2Inner_eq_trace hA hAhat (isSymm_of_M_eq_zero hM) hN hNhat]; simp [hM]

theorem h2NormSq_eq_trace_of_M_eq_zero {S : BqoRealization n m p} {α β : ℝ}
    (hA : IsExpDecay S.A α β) (hM : ∀ j, S.M j = 0)
    (hN : l2OpNorm S.Nmat ^ 2 < 2 * α / β ^ 2) :
    h2NormSq S = (S.C * reachGramian S * S.Cᵀ).trace := by
  rw [h2NormSq_eq_trace hA (isSymm_of_M_eq_zero hM) hN]; simp [hM]

theorem h2NormSq_eq_trace_obs_of_M_eq_zero {S : BqoRealization n m p} {α β : ℝ}
    (hA : IsExpDecay S.A α β) (hM : ∀ j, S.M j = 0)
    (hN : l2OpNorm S.Nmat ^ 2 < 2 * α / β ^ 2) (hNT : l2OpNorm S.NTmat ^ 2 < 2 * α / β ^ 2) :
    h2NormSq S = (S.Bᵀ * obsLyapSol S * S.B).trace :=
  h2NormSq_eq_trace_obs hA (isSymm_of_M_eq_zero hM) hN hNT

theorem h2Inner_eq_of_N_eq_zero {r : Type*} [Fintype r] [DecidableEq r]
    {S : BqoRealization n m p} (Shat : BqoRealization r m p) (hN : ∀ k, S.N k = 0) :
    h2Inner S Shat =
      (∫ t : ℝ in Set.Ici 0,
        ((S.C * expMat (t • S.A) * S.B) * (Shat.C * expMat (t • Shat.A) * Shat.B)ᵀ).trace) +
      ∫ tt : ℝ × ℝ in Set.Ici 0 ×ˢ Set.Ici 0,
        ((S.Mfrak * ((expMat (tt.1 • S.A) * S.B) ⊗ₖ (expMat (tt.2 • S.A) * S.B))) *
          (Shat.Mfrak * ((expMat (tt.1 • Shat.A) * Shat.B) ⊗ₖ
            (expMat (tt.2 • Shat.A) * Shat.B)))ᵀ).trace := by
  have hlin0 (i : ℕ) (hi : i ≠ 0) :
      (∫ t in Set.pi Set.univ (fun _ : Fin (i + 1) ↦ Set.Ici (0 : ℝ)),
        (voltLinearKernel S i t * (voltLinearKernel Shat i t)ᵀ).trace) = 0 := by
    rcases Nat.exists_eq_succ_of_ne_zero hi with ⟨k, rfl⟩
    simp_rw [voltLinearKernel_def, reachMap_succ_of_N_eq_zero hN]; simp
  have hquad0 (ij : ℕ × ℕ) (hij : ij ≠ (0, 0)) :
      (∫ tt in (Set.pi Set.univ fun _ : Fin (ij.1 + 1) ↦ Set.Ici (0 : ℝ)) ×ˢ
        (Set.pi Set.univ fun _ : Fin (ij.2 + 1) ↦ Set.Ici (0 : ℝ)),
        (voltQuadKernel S ij.1 ij.2 tt.1 tt.2 *
          (voltQuadKernel Shat ij.1 ij.2 tt.1 tt.2)ᵀ).trace) = 0 := by
    rcases ij with ⟨i, j⟩
    have hnot : i ≠ 0 ∨ j ≠ 0 := by
      by_contra h; push Not at h; exact hij (Prod.ext h.1 h.2)
    rcases hnot with hi | hj
    · rcases Nat.exists_eq_succ_of_ne_zero hi with ⟨k, rfl⟩
      simp_rw [voltQuadKernel_def, reachMap_succ_of_N_eq_zero hN, Matrix.zero_kronecker]; simp
    · rcases Nat.exists_eq_succ_of_ne_zero hj with ⟨k, rfl⟩
      simp_rw [voltQuadKernel_def, reachMap_succ_of_N_eq_zero hN, Matrix.kronecker_zero]; simp
  rw [h2Inner_def, tsum_eq_single 0 hlin0, tsum_eq_single (0, 0) hquad0]
  let e1 : ℝ ≃ᵐ (Fin 1 → ℝ) := (MeasurableEquiv.funUnique (Fin 1) ℝ).symm
  have he1 : MeasurePreserving e1 := (volume_preserving_funUnique (Fin 1) ℝ).symm _
  have hpre1 : e1 ⁻¹' (Set.pi Set.univ fun _ : Fin 1 ↦ Set.Ici (0 : ℝ)) = Set.Ici (0 : ℝ) := by
    ext s; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_Ici]
    exact ⟨fun h ↦ h 0, fun h _ ↦ h⟩
  let e2 : ℝ × ℝ ≃ᵐ (Fin 1 → ℝ) × (Fin 1 → ℝ) := e1.prodCongr e1
  have hpre2 : e2 ⁻¹' ((Set.pi Set.univ fun _ : Fin 1 ↦ Set.Ici (0 : ℝ)) ×ˢ
      (Set.pi Set.univ fun _ : Fin 1 ↦ Set.Ici (0 : ℝ))) = Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ) := by
    ext ⟨s₁, s₂⟩
    change (e1 s₁ ∈ (Set.pi Set.univ fun _ : Fin 1 ↦ Set.Ici (0 : ℝ)) ∧
        e1 s₂ ∈ (Set.pi Set.univ fun _ : Fin 1 ↦ Set.Ici (0 : ℝ))) ↔
      (s₁ ∈ Set.Ici (0 : ℝ) ∧ s₂ ∈ Set.Ici (0 : ℝ))
    rw [← Set.mem_preimage, ← Set.mem_preimage, hpre1]
  congr 1
  · rw [← he1.setIntegral_preimage_emb e1.measurableEmbedding, hpre1]
    refine setIntegral_congr_fun measurableSet_Ici fun s _ ↦ ?_
    change ((S.C * (expMat (s • S.A) * S.B)) *
      (Shat.C * (expMat (s • Shat.A) * Shat.B))ᵀ).trace = _
    simp only [Matrix.mul_assoc]
  · rw [Measure.volume_eq_prod, Measure.volume_eq_prod,
      ← (he1.prod he1).setIntegral_preimage_emb e2.measurableEmbedding,
      show Prod.map (⇑e1) (⇑e1) = ⇑e2 from rfl, hpre2]
    refine setIntegral_congr_fun (measurableSet_Ici.prod measurableSet_Ici) fun ss _ ↦ ?_; rfl

theorem h2NormSq_eq_of_N_eq_zero {S : BqoRealization n m p} (hN : ∀ k, S.N k = 0) :
    h2NormSq S =
      (∫ t : ℝ in Set.Ici 0, frobNormSq (S.C * expMat (t • S.A) * S.B)) +
      ∫ tt : ℝ × ℝ in Set.Ici 0 ×ˢ Set.Ici 0,
        frobNormSq (S.Mfrak * ((expMat (tt.1 • S.A) * S.B) ⊗ₖ (expMat (tt.2 • S.A) * S.B))) := by
  rw [h2NormSq_def, h2Inner_eq_of_N_eq_zero S hN]; simp only [frobNormSq_eq_trace_mul_transpose]

theorem h2Inner_eq_trace_of_N_eq_zero {r : Type*} [Fintype r] [DecidableEq r]
    {S : BqoRealization n m p} {Shat : BqoRealization r m p} {α β αhat βhat : ℝ}
    (hA : IsExpDecay S.A α β) (hAhat : IsExpDecay Shat.A αhat βhat)
    (hM : ∀ j, (S.M j).IsSymm) (hN : ∀ k, S.N k = 0) (hNhat : ∀ k, Shat.N k = 0) :
    let X := biquadSylvBase S.A Shat.A (S.B * Shat.Bᵀ)
    h2Inner S Shat =
      (S.C * X * Shat.Cᵀ).trace + ∑ j : p, (Xᵀ * S.M j * X * Shat.M j).trace := by
  have h1 := l2OpNorm_Nmat_sq_lt_of_N_eq_zero hA.alpha_pos hA.beta_pos hN
  have h2 := l2OpNorm_Nmat_sq_lt_of_N_eq_zero hAhat.alpha_pos hAhat.beta_pos hNhat
  simpa [crossReachGramian_of_N_eq_zero hA hAhat hN hNhat] using h2Inner_eq_trace hA hAhat hM h1 h2

theorem h2NormSq_eq_trace_of_N_eq_zero {S : BqoRealization n m p} {α β : ℝ}
    (hA : IsExpDecay S.A α β) (hM : ∀ j, (S.M j).IsSymm) (hN : ∀ k, S.N k = 0) :
    let P := biquadSylvBase S.A S.A (S.B * S.Bᵀ)
    h2NormSq S =
      (S.C * P * S.Cᵀ).trace + ∑ j : p, (P * S.M j * P * S.M j).trace := by
  have h1 := l2OpNorm_Nmat_sq_lt_of_N_eq_zero hA.alpha_pos hA.beta_pos hN
  simpa [reachGramian_of_N_eq_zero hA hN] using h2NormSq_eq_trace hA hM h1

theorem h2NormSq_eq_trace_obs_of_N_eq_zero {S : BqoRealization n m p} {α β : ℝ}
    (hA : IsExpDecay S.A α β) (hM : ∀ j, (S.M j).IsSymm) (hN : ∀ k, S.N k = 0) :
    h2NormSq S = (S.Bᵀ * obsLyapSol S * S.B).trace :=
  h2NormSq_eq_trace_obs hA hM
    (l2OpNorm_Nmat_sq_lt_of_N_eq_zero hA.alpha_pos hA.beta_pos hN)
    (l2OpNorm_NTmat_sq_lt_of_N_eq_zero hA.alpha_pos hA.beta_pos hN)

end WithOutputAndDecidableM

end BilinearAndLqo

end SpecialCases

end H2TraceAndError

end Papers.arxiv_2607_19507
