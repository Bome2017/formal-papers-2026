/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chenhan Jin, Shengze Xu, Binghui Xie,
   Kaiwen Zhou, Fan Jia, James Cheng, Tieyong Zeng, "Adaptive Bregman Proximal Stochastic
   Gradient with a Stabilized Barzilai--Borwein Step Size", arXiv:2608.12009,
   https://arxiv.org/abs/2608.12009. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_12009.Basic
public import Papers.arxiv_2608_12009.Sampling

import PaperLib.Analysis.FormalizedPaper.BregmanDivergence
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Ada-BPSG Algorithm, Invariants, Measurability, and $O(n)$ Scalar-Table Equivalence

Formalizes Algorithm 1 (`alg:stc_schm`, Ada-BPSG), its deterministic step-size and gradient-table
invariants, $\mathcal{F}_k$-measurability along the finite-horizon sampling filtration, the
Euclidean SAGA-BB specialization, and Algorithm 2 (`alg:impt`, $O(n)$ scalar-table method for
linear-prediction losses) together with its exact trajectory equivalence theorem.

## Main declarations

- Algorithm 1 state & transitions: `AdaBpsgIterate`, `adaBpsgRefreshStep`, `adaBpsgStepSize`,
  `adaBpsgInit`, `adaBpsgStep`, `adaBpsgGradEst`, `extendBatchSeq`, `adaBpsgRun`,
  `adaBpsgStepSizeRun`, `adaBpsgGradEstRun`.
- Algorithm 1 invariants & measurability: `adaBpsgRun_gradTable_eq_fderiv`,
  `adaBpsgRun_mu_eq_avg_gradTable`, `adaBpsgStepSizeRun_mem_Icc`, `adaBpsgStepSizeRun_mono`,
  `adaBpsgRun_xi_nonneg`, `adaBpsgRun_delta_nonneg`, `adaBpsgRun_prefix`,
  `adaBpsgStepSizeRun_prefix`, `adaBpsgGradEstRun_le_prefix`, `adaBpsgRun_update_succ`,
  `stronglyMeasurable_adaBpsgRun_x`, `stronglyMeasurable_adaBpsgStepSizeRun`.
- Euclidean SAGA-BB specialization (`\eqref{SGD_update}`): `compositeBregmanProxObj_euclid`.
- Algorithm 2 (`alg:impt`) & exact equivalence: `AdaBpsgScalarIterate`, `adaBpsgScalarInit`,
  `adaBpsgScalarStep`, `adaBpsgScalarRun`, `adaBpsgScalarGradEstRun`, `adaBpsgScalarRun_equiv`.

## Source correspondence

- `sections/02_algorithm.tex` (, lines 97–159): Ada-BPSG, Euclidean
  specialization SAGA-BB, gradient-table update, and safeguarded step-size refresh.
- `sections/03_theory.tex` (lines 47–54): $\mathcal{F}_k$-measurability of $\eta_k$ and the
  deterministic invariants $\eta_{\min} \le \eta_k \le \eta_{\max}$, $\eta_k \ge \eta_{k-1}$.
- `sections/10_appendix.tex` (, lines 35–123): $O(n)$ scalar-table implementation
  for linear-prediction losses $f_i(x) = \Psi_i(\langle a_i, x\rangle)$.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators

namespace Papers.arxiv_2608_12009

/-! ### Algorithm 1 (`alg:stc_schm`): Ada-BPSG iterate, refresh, and step -/

section AdaBpsgDef

/-- Iterate state of Ada-BPSG before executing iteration `k`: current primal iterate `x`, SAGA
table points `phi`, stored component derivatives `gradTable`, maintained average gradient `mu`,
previous step size `eta`, and secant window accumulators `xi` and `delta`. -/
@[ext]
structure AdaBpsgIterate (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ) :
    Type _ where
  /-- Current primal iterate `x_k`. -/
  x : E
  /-- Stored SAGA table points `φ_i^k`. -/
  phi : Fin n → E
  /-- Stored SAGA gradient table `∇f_i(φ_i^k)`. -/
  gradTable : Fin n → StrongDual ℝ E
  /-- Maintained table average `μ_k = n⁻¹ ∑ i, gradTable i`. -/
  mu : StrongDual ℝ E
  /-- Most recent step size (`η₀` at `k = 0`, `η_{k-1}` for `k ≥ 1`). -/
  eta : ℝ
  /-- Accumulated numerator sum `ξ_k`. -/
  xi : ℝ
  /-- Accumulated denominator sum `δ_k`. -/
  delta : ℝ

/-- Step-size refresh and accumulator reset (`sections/02_algorithm.tex:114-127`): returns the
triplet `(η_k, ξ̃_k, δ̃_k)` used at iteration `k`. -/
def adaBpsgRefreshStep (ηMin ηMax α θ : ℝ) (m k : ℕ) (ηPrev ξ δ : ℝ) : ℝ × ℝ × ℝ :=
  if 0 < k ∧ k % m = 0 then
    (safeguardStep ηMin ηMax α θ ηPrev ξ δ, 0, 0)
  else
    (ηPrev, ξ, δ)

/-- Definitional formula for `adaBpsgRefreshStep`. -/
theorem adaBpsgRefreshStep_def (ηMin ηMax α θ : ℝ) (m k : ℕ) (ηPrev ξ δ : ℝ) :
    adaBpsgRefreshStep ηMin ηMax α θ m k ηPrev ξ δ =
      if 0 < k ∧ k % m = 0 then (safeguardStep ηMin ηMax α θ ηPrev ξ δ, 0, 0)
      else (ηPrev, ξ, δ) :=
  (rfl)

/-- Step size `η_k` selected at the start of iteration `k`. -/
def adaBpsgStepSize (ηMin ηMax α θ : ℝ) (m k : ℕ) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {n : ℕ} (st : AdaBpsgIterate E n) : ℝ :=
  (adaBpsgRefreshStep ηMin ηMax α θ m k st.eta st.xi st.delta).1

/-- Definitional unfolding of `adaBpsgStepSize`. -/
theorem adaBpsgStepSize_def (ηMin ηMax α θ : ℝ) (m k : ℕ) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {n : ℕ} (st : AdaBpsgIterate E n) :
    adaBpsgStepSize ηMin ηMax α θ m k st =
      (adaBpsgRefreshStep ηMin ηMax α θ m k st.eta st.xi st.delta).1 :=
  (rfl)

@[simp]
theorem adaBpsgStepSize_zero (ηMin ηMax α θ : ℝ) (m : ℕ) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {n : ℕ} (st : AdaBpsgIterate E n) :
    adaBpsgStepSize ηMin ηMax α θ m 0 st = st.eta := by
  simp [adaBpsgStepSize_def, adaBpsgRefreshStep_def]

theorem adaBpsgStepSize_succ (ηMin ηMax α θ : ℝ) (m k : ℕ) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {n : ℕ} (st : AdaBpsgIterate E n) :
    adaBpsgStepSize ηMin ηMax α θ m (k + 1) st =
      if (k + 1) % m = 0 then safeguardStep ηMin ηMax α θ st.eta st.xi st.delta else st.eta := by
  simp only [adaBpsgStepSize_def, adaBpsgRefreshStep_def, Nat.succ_pos, true_and]
  split_ifs <;> rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Initial state of Algorithm 1 (`sections/02_algorithm.tex:109-110`). -/
def adaBpsgInit (n : ℕ) (f : Fin n → E → ℝ) (x₀ : E) (η₀ : ℝ) : AdaBpsgIterate E n where
  x := x₀
  phi := fun _ ↦ x₀
  gradTable := fun i ↦ fderiv ℝ (f i) x₀
  mu := (n : ℝ)⁻¹ • ∑ i : Fin n, fderiv ℝ (f i) x₀
  eta := η₀
  xi := 0
  delta := 0

@[simp]
theorem adaBpsgInit_x (n : ℕ) (f : Fin n → E → ℝ) (x₀ : E) (η₀ : ℝ) :
    (adaBpsgInit n f x₀ η₀).x = x₀ := (rfl)

@[simp]
theorem adaBpsgInit_phi (n : ℕ) (f : Fin n → E → ℝ) (x₀ : E) (η₀ : ℝ) (i : Fin n) :
    (adaBpsgInit n f x₀ η₀).phi i = x₀ := (rfl)

@[simp]
theorem adaBpsgInit_gradTable (n : ℕ) (f : Fin n → E → ℝ) (x₀ : E) (η₀ : ℝ) (i : Fin n) :
    (adaBpsgInit n f x₀ η₀).gradTable i = fderiv ℝ (f i) x₀ := (rfl)

@[simp]
theorem adaBpsgInit_mu (n : ℕ) (f : Fin n → E → ℝ) (x₀ : E) (η₀ : ℝ) :
    (adaBpsgInit n f x₀ η₀).mu = (n : ℝ)⁻¹ • ∑ i : Fin n, fderiv ℝ (f i) x₀ := (rfl)

@[simp]
theorem adaBpsgInit_eta (n : ℕ) (f : Fin n → E → ℝ) (x₀ : E) (η₀ : ℝ) :
    (adaBpsgInit n f x₀ η₀).eta = η₀ := (rfl)

@[simp]
theorem adaBpsgInit_xi (n : ℕ) (f : Fin n → E → ℝ) (x₀ : E) (η₀ : ℝ) :
    (adaBpsgInit n f x₀ η₀).xi = 0 := (rfl)

@[simp]
theorem adaBpsgInit_delta (n : ℕ) (f : Fin n → E → ℝ) (x₀ : E) (η₀ : ℝ) :
    (adaBpsgInit n f x₀ η₀).delta = 0 := (rfl)

/-- SAGA variance-reduced gradient estimator `\widetilde{∇}_k` at iteration `k`
(`sections/02_algorithm.tex:133-136`). -/
def adaBpsgGradEst {n b : ℕ} (f : Fin n → E → ℝ) (B : BatchIdx n b)
    (st : AdaBpsgIterate E n) : StrongDual ℝ E :=
  (b : ℝ)⁻¹ • ∑ i ∈ B.val, (fderiv ℝ (f i) st.x - st.gradTable i) + st.mu

/-- Definitional unfolding of `adaBpsgGradEst`. -/
theorem adaBpsgGradEst_def {n b : ℕ} (f : Fin n → E → ℝ) (B : BatchIdx n b)
    (st : AdaBpsgIterate E n) :
    adaBpsgGradEst f B st =
      (b : ℝ)⁻¹ • ∑ i ∈ B.val, (fderiv ℝ (f i) st.x - st.gradTable i) + st.mu :=
  (rfl)

/-- Single Ada-BPSG iteration (`sections/02_algorithm.tex:114-153`). -/
def adaBpsgStep {n b : ℕ} (f : Fin n → E → ℝ) (h : E → EReal) (ψ : E → ℝ)
    (ηMin ηMax α θ : ℝ) (m k : ℕ) (B : BatchIdx n b) (st : AdaBpsgIterate E n) :
    AdaBpsgIterate E n :=
  let ref := adaBpsgRefreshStep ηMin ηMax α θ m k st.eta st.xi st.delta
  let ηk := ref.1
  let ξk := ref.2.1
  let δk := ref.2.2
  let phiNext : Fin n → E := fun i ↦ if i ∈ B.val then st.x else st.phi i
  let gradNext : Fin n → StrongDual ℝ E :=
    fun i ↦ if i ∈ B.val then fderiv ℝ (f i) st.x else st.gradTable i
  let gEst := adaBpsgGradEst f B st
  let xNext := bregmanProx ψ h gEst ηk st.x
  let yDiff : Fin n → StrongDual ℝ E := fun i ↦ fderiv ℝ (f i) st.x - st.gradTable i
  let sDiff : Fin n → E := fun i ↦ st.x - st.phi i
  { x := xNext
    phi := phiNext
    gradTable := gradNext
    mu := st.mu + (n : ℝ)⁻¹ • ∑ i ∈ B.val, yDiff i
    eta := ηk
    xi := ξk + ∑ i ∈ B.val, |yDiff i (sDiff i)|
    delta := δk + ∑ i ∈ B.val, ‖yDiff i‖ ^ 2 }

@[simp]
theorem adaBpsgStep_x {n b : ℕ} (f : Fin n → E → ℝ) (h : E → EReal) (ψ : E → ℝ)
    (ηMin ηMax α θ : ℝ) (m k : ℕ) (B : BatchIdx n b) (st : AdaBpsgIterate E n) :
    (adaBpsgStep f h ψ ηMin ηMax α θ m k B st).x =
      bregmanProx ψ h (adaBpsgGradEst f B st)
        (adaBpsgStepSize ηMin ηMax α θ m k st) st.x := (rfl)

@[simp]
theorem adaBpsgStep_phi {n b : ℕ} (f : Fin n → E → ℝ) (h : E → EReal) (ψ : E → ℝ)
    (ηMin ηMax α θ : ℝ) (m k : ℕ) (B : BatchIdx n b) (st : AdaBpsgIterate E n) (i : Fin n) :
    (adaBpsgStep f h ψ ηMin ηMax α θ m k B st).phi i =
      if i ∈ B.val then st.x else st.phi i := (rfl)

@[simp]
theorem adaBpsgStep_gradTable {n b : ℕ} (f : Fin n → E → ℝ) (h : E → EReal) (ψ : E → ℝ)
    (ηMin ηMax α θ : ℝ) (m k : ℕ) (B : BatchIdx n b) (st : AdaBpsgIterate E n) (i : Fin n) :
    (adaBpsgStep f h ψ ηMin ηMax α θ m k B st).gradTable i =
      if i ∈ B.val then fderiv ℝ (f i) st.x else st.gradTable i := (rfl)

@[simp]
theorem adaBpsgStep_mu {n b : ℕ} (f : Fin n → E → ℝ) (h : E → EReal) (ψ : E → ℝ)
    (ηMin ηMax α θ : ℝ) (m k : ℕ) (B : BatchIdx n b) (st : AdaBpsgIterate E n) :
    (adaBpsgStep f h ψ ηMin ηMax α θ m k B st).mu =
      st.mu + (n : ℝ)⁻¹ • ∑ i ∈ B.val, (fderiv ℝ (f i) st.x - st.gradTable i) := (rfl)

@[simp]
theorem adaBpsgStep_eta {n b : ℕ} (f : Fin n → E → ℝ) (h : E → EReal) (ψ : E → ℝ)
    (ηMin ηMax α θ : ℝ) (m k : ℕ) (B : BatchIdx n b) (st : AdaBpsgIterate E n) :
    (adaBpsgStep f h ψ ηMin ηMax α θ m k B st).eta =
      adaBpsgStepSize ηMin ηMax α θ m k st := (rfl)

@[simp]
theorem adaBpsgStep_xi {n b : ℕ} (f : Fin n → E → ℝ) (h : E → EReal) (ψ : E → ℝ)
    (ηMin ηMax α θ : ℝ) (m k : ℕ) (B : BatchIdx n b) (st : AdaBpsgIterate E n) :
    (adaBpsgStep f h ψ ηMin ηMax α θ m k B st).xi =
      (adaBpsgRefreshStep ηMin ηMax α θ m k st.eta st.xi st.delta).2.1 +
        ∑ i ∈ B.val, |(fderiv ℝ (f i) st.x - st.gradTable i) (st.x - st.phi i)| := (rfl)

@[simp]
theorem adaBpsgStep_delta {n b : ℕ} (f : Fin n → E → ℝ) (h : E → EReal) (ψ : E → ℝ)
    (ηMin ηMax α θ : ℝ) (m k : ℕ) (B : BatchIdx n b) (st : AdaBpsgIterate E n) :
    (adaBpsgStep f h ψ ηMin ηMax α θ m k B st).delta =
      (adaBpsgRefreshStep ηMin ηMax α θ m k st.eta st.xi st.delta).2.2 +
        ∑ i ∈ B.val, ‖fderiv ℝ (f i) st.x - st.gradTable i‖ ^ 2 := (rfl)

/-- Ada-BPSG trajectory driven by an infinite batch sequence `seq : ℕ → BatchIdx n b`. -/
def adaBpsgSeq {n b : ℕ} (f : Fin n → E → ℝ) (h : E → EReal) (ψ : E → ℝ) (x₀ : E)
    (η₀ ηMin ηMax α θ : ℝ) (m : ℕ) (seq : ℕ → BatchIdx n b) : ℕ → AdaBpsgIterate E n
  | 0 => adaBpsgInit n f x₀ η₀
  | k + 1 => adaBpsgStep f h ψ ηMin ηMax α θ m k (seq k)
      (adaBpsgSeq f h ψ x₀ η₀ ηMin ηMax α θ m seq k)

@[simp]
theorem adaBpsgSeq_zero {n b : ℕ} (f : Fin n → E → ℝ) (h : E → EReal) (ψ : E → ℝ) (x₀ : E)
    (η₀ ηMin ηMax α θ : ℝ) (m : ℕ) (seq : ℕ → BatchIdx n b) :
    adaBpsgSeq f h ψ x₀ η₀ ηMin ηMax α θ m seq 0 = adaBpsgInit n f x₀ η₀ := (rfl)

@[simp]
theorem adaBpsgSeq_succ {n b : ℕ} (f : Fin n → E → ℝ) (h : E → EReal) (ψ : E → ℝ) (x₀ : E)
    (η₀ ηMin ηMax α θ : ℝ) (m : ℕ) (seq : ℕ → BatchIdx n b) (k : ℕ) :
    adaBpsgSeq f h ψ x₀ η₀ ηMin ηMax α θ m seq (k + 1) =
      adaBpsgStep f h ψ ηMin ηMax α θ m k (seq k)
        (adaBpsgSeq f h ψ x₀ η₀ ηMin ηMax α θ m seq k) := (rfl)

/-- Deterministic extension of a finite-horizon tape `ω : BatchSeq K n b` to `ℕ → BatchIdx n b`
using the canonical prefix batch for `k ≥ K`. -/
def extendBatchSeq {K n b : ℕ} (hbn : b ≤ n) (ω : BatchSeq K n b) (k : ℕ) : BatchIdx n b :=
  if hk : k < K then ω ⟨k, hk⟩ else Classical.choice (nonempty_batchIdx hbn)

@[simp]
theorem extendBatchSeq_of_lt {K n b : ℕ} (hbn : b ≤ n) (ω : BatchSeq K n b) {k : ℕ}
    (hk : k < K) :
    extendBatchSeq hbn ω k = ω ⟨k, hk⟩ := by
  simp [extendBatchSeq, hk]

/-- Ada-BPSG iterate trajectory driven by a finite-horizon tape `ω : BatchSeq K n b`. -/
def adaBpsgRun {K n b : ℕ} (hbn : b ≤ n) (f : Fin n → E → ℝ) (h : E → EReal) (ψ : E → ℝ)
    (x₀ : E) (η₀ ηMin ηMax α θ : ℝ) (m : ℕ) (ω : BatchSeq K n b) : ℕ → AdaBpsgIterate E n :=
  adaBpsgSeq f h ψ x₀ η₀ ηMin ηMax α θ m (extendBatchSeq hbn ω)

/-- Definitional unfolding of `adaBpsgRun`. -/
theorem adaBpsgRun_def {K n b : ℕ} (hbn : b ≤ n) (f : Fin n → E → ℝ) (h : E → EReal)
    (ψ : E → ℝ) (x₀ : E) (η₀ ηMin ηMax α θ : ℝ) (m : ℕ) (ω : BatchSeq K n b) (k : ℕ) :
    adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k =
      adaBpsgSeq f h ψ x₀ η₀ ηMin ηMax α θ m (extendBatchSeq hbn ω) k := (rfl)

/-- Step size `η_k(ω)` used at step `k` of Ada-BPSG on trajectory `ω`. -/
def adaBpsgStepSizeRun {K n b : ℕ} (hbn : b ≤ n) (f : Fin n → E → ℝ) (h : E → EReal)
    (ψ : E → ℝ) (x₀ : E) (η₀ ηMin ηMax α θ : ℝ) (m : ℕ) (ω : BatchSeq K n b) (k : ℕ) : ℝ :=
  adaBpsgStepSize ηMin ηMax α θ m k (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k)

/-- Definitional unfolding of `adaBpsgStepSizeRun`. -/
theorem adaBpsgStepSizeRun_def {K n b : ℕ} (hbn : b ≤ n) (f : Fin n → E → ℝ) (h : E → EReal)
    (ψ : E → ℝ) (x₀ : E) (η₀ ηMin ηMax α θ : ℝ) (m : ℕ) (ω : BatchSeq K n b) (k : ℕ) :
    adaBpsgStepSizeRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k =
      adaBpsgStepSize ηMin ηMax α θ m k (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k) :=
  (rfl)

/-- SAGA stochastic gradient estimator `\widetilde{∇}_k(ω)` at step `k : Fin K`. -/
def adaBpsgGradEstRun {K n b : ℕ} (hbn : b ≤ n) (f : Fin n → E → ℝ) (h : E → EReal)
    (ψ : E → ℝ) (x₀ : E) (η₀ ηMin ηMax α θ : ℝ) (m : ℕ) (ω : BatchSeq K n b) (k : Fin K) :
    StrongDual ℝ E :=
  adaBpsgGradEst f (ω k) (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k.val)

/-- Definitional unfolding of `adaBpsgGradEstRun`. -/
theorem adaBpsgGradEstRun_def {K n b : ℕ} (hbn : b ≤ n) (f : Fin n → E → ℝ) (h : E → EReal)
    (ψ : E → ℝ) (x₀ : E) (η₀ ηMin ηMax α θ : ℝ) (m : ℕ) (ω : BatchSeq K n b) (k : Fin K) :
    adaBpsgGradEstRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k =
      adaBpsgGradEst f (ω k) (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k.val) :=
  (rfl)

end AdaBpsgDef

/-! ### Deterministic invariants, measurability, and Euclidean specialization -/

section AdaBpsgInvariants

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Gradient-table invariant: `gradTable i = ∇f_i(φ_i^k)` at every iteration `k`. -/
theorem adaBpsgSeq_gradTable_eq_fderiv {n b : ℕ} (f : Fin n → E → ℝ) (h : E → EReal)
    (ψ : E → ℝ) (x₀ : E) (η₀ ηMin ηMax α θ : ℝ) (m : ℕ) (seq : ℕ → BatchIdx n b)
    (k : ℕ) (i : Fin n) :
    (adaBpsgSeq f h ψ x₀ η₀ ηMin ηMax α θ m seq k).gradTable i =
      fderiv ℝ (f i) ((adaBpsgSeq f h ψ x₀ η₀ ηMin ηMax α θ m seq k).phi i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [adaBpsgSeq_succ, adaBpsgStep_gradTable, adaBpsgStep_phi]
    split_ifs <;> simp [ih]

/-- Gradient-table invariant for finite-horizon Ada-BPSG trajectories. -/
theorem adaBpsgRun_gradTable_eq_fderiv {K n b : ℕ} (hbn : b ≤ n) (f : Fin n → E → ℝ)
    (h : E → EReal) (ψ : E → ℝ) (x₀ : E) (η₀ ηMin ηMax α θ : ℝ) (m : ℕ)
    (ω : BatchSeq K n b) (k : ℕ) (i : Fin n) :
    (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k).gradTable i =
      fderiv ℝ (f i) ((adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k).phi i) :=
  adaBpsgSeq_gradTable_eq_fderiv f h ψ x₀ η₀ ηMin ηMax α θ m (extendBatchSeq hbn ω) k i

/-- SAGA average invariant: `μ_k = n⁻¹ ∑ i, gradTable_k i` at every iteration `k`. -/
theorem adaBpsgSeq_mu_eq_avg_gradTable {n b : ℕ} (f : Fin n → E → ℝ) (h : E → EReal)
    (ψ : E → ℝ) (x₀ : E) (η₀ ηMin ηMax α θ : ℝ) (m : ℕ) (seq : ℕ → BatchIdx n b)
    (k : ℕ) :
    (adaBpsgSeq f h ψ x₀ η₀ ηMin ηMax α θ m seq k).mu =
      (n : ℝ)⁻¹ • ∑ i : Fin n, (adaBpsgSeq f h ψ x₀ η₀ ηMin ηMax α θ m seq k).gradTable i := by
  induction k with
  | zero => simp
  | succ k ih =>
    let st := adaBpsgSeq f h ψ x₀ η₀ ηMin ηMax α θ m seq k
    let B := seq k
    change st.mu + (n : ℝ)⁻¹ • ∑ i ∈ B.val, (fderiv ℝ (f i) st.x - st.gradTable i) =
      (n : ℝ)⁻¹ • ∑ i : Fin n, (if i ∈ B.val then fderiv ℝ (f i) st.x else st.gradTable i)
    have hsplit : ∑ i : Fin n, (if i ∈ B.val then fderiv ℝ (f i) st.x else st.gradTable i) =
        (∑ i : Fin n, st.gradTable i) +
          ∑ i ∈ B.val, (fderiv ℝ (f i) st.x - st.gradTable i) := by
      have hterm : ∀ i : Fin n,
          (if i ∈ B.val then fderiv ℝ (f i) st.x else st.gradTable i) =
            st.gradTable i + if i ∈ B.val then fderiv ℝ (f i) st.x - st.gradTable i else 0 := by
        intro i
        split_ifs <;> abel
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_filter]
      congr 2
      ext i
      simp
    rw [ih, hsplit, smul_add]

/-- SAGA average invariant `μ_k = n⁻¹ ∑ i, ∇f_i(φ_i^k)` on `adaBpsgRun`. -/
theorem adaBpsgRun_mu_eq_avg_gradTable {K n b : ℕ} (hbn : b ≤ n) (f : Fin n → E → ℝ)
    (h : E → EReal) (ψ : E → ℝ) (x₀ : E) (η₀ ηMin ηMax α θ : ℝ) (m : ℕ)
    (ω : BatchSeq K n b) (k : ℕ) :
    (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k).mu =
      (n : ℝ)⁻¹ • ∑ i : Fin n,
        fderiv ℝ (f i) ((adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k).phi i) := by
  rw [adaBpsgRun_def, adaBpsgSeq_mu_eq_avg_gradTable]
  congr 2
  ext i v
  exact congrArg (fun g : StrongDual ℝ E ↦ g v)
    (adaBpsgSeq_gradTable_eq_fderiv f h ψ x₀ η₀ ηMin ηMax α θ m (extendBatchSeq hbn ω) k i)

/-- Step-size invariant: `adaBpsgStepSizeRun ... k ∈ Set.Icc ηMin ηMax` whenever
`η₀ ∈ Set.Icc ηMin ηMax` (`sections/03_theory.tex:49`). -/
theorem adaBpsgStepSizeRun_mem_Icc {K n b : ℕ} (hbn : b ≤ n) (f : Fin n → E → ℝ)
    (h : E → EReal) (ψ : E → ℝ) (x₀ : E) {η₀ ηMin ηMax α θ : ℝ}
    (h0 : η₀ ∈ Set.Icc ηMin ηMax) (m : ℕ) (ω : BatchSeq K n b) (k : ℕ) :
    adaBpsgStepSizeRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k ∈ Set.Icc ηMin ηMax := by
  have heta : ∀ j, (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω j).eta ∈ Set.Icc ηMin ηMax ∧
      adaBpsgStepSizeRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω j ∈ Set.Icc ηMin ηMax := by
    intro j
    induction j with
    | zero =>
      have h1 : (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω 0).eta = η₀ := by
        simp [adaBpsgRun_def]
      have h2 : adaBpsgStepSizeRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω 0 = η₀ := by
        simp [adaBpsgStepSizeRun_def, adaBpsgRun_def]
      exact ⟨h1 ▸ h0, h2 ▸ h0⟩
    | succ j ih =>
      have h1 : (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω (j + 1)).eta =
          adaBpsgStepSizeRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω j := by
        simp [adaBpsgStepSizeRun_def, adaBpsgRun_def]
      have hmem1 : (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω (j + 1)).eta ∈
          Set.Icc ηMin ηMax := h1 ▸ ih.2
      refine ⟨hmem1, ?_⟩
      rw [adaBpsgStepSizeRun_def, adaBpsgStepSize_succ]
      split_ifs
      · exact safeguardStep_mem_Icc (h0.1.trans h0.2) hmem1
      · exact hmem1
  exact (heta k).2

/-- Monotonicity invariant: `k ↦ adaBpsgStepSizeRun ... k` is monotone nondecreasing
(`sections/03_theory.tex:51`). -/
theorem adaBpsgStepSizeRun_mono {K n b : ℕ} (hbn : b ≤ n) (f : Fin n → E → ℝ)
    (h : E → EReal) (ψ : E → ℝ) (x₀ : E) (η₀ ηMin ηMax α θ : ℝ) (m : ℕ)
    (ω : BatchSeq K n b) :
    Monotone (adaBpsgStepSizeRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω) := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  have heta : (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω (k + 1)).eta =
      adaBpsgStepSizeRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k := by
    simp [adaBpsgStepSizeRun_def, adaBpsgRun_def]
  conv_rhs => rw [adaBpsgStepSizeRun_def, adaBpsgStepSize_succ, heta]
  split_ifs
  · exact le_safeguardStep _ _ _ _ _ _ _
  · exact le_rfl

/-- Exact equality between `adaBpsgStepSizeRun` and `Sampling.stepSchedule` driven by the
trajectory's secant accumulators `xi` and `delta`. -/
theorem adaBpsgStepSizeRun_eq_stepSchedule {K n b : ℕ} (hbn : b ≤ n) (f : Fin n → E → ℝ)
    (h : E → EReal) (ψ : E → ℝ) (x₀ : E) (η₀ ηMin ηMax α θ : ℝ) (m : ℕ)
    (ω : BatchSeq K n b) (k : ℕ) :
    adaBpsgStepSizeRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k =
      stepSchedule η₀ ηMin ηMax α θ m
        (fun j ↦ (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω j).xi)
        (fun j ↦ (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω j).delta) k := by
  induction k with
  | zero =>
    simp [adaBpsgStepSizeRun_def, adaBpsgRun_def]
  | succ k ih =>
    have heta : (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω (k + 1)).eta =
        adaBpsgStepSizeRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k := by
      simp [adaBpsgStepSizeRun_def, adaBpsgRun_def]
    rw [adaBpsgStepSizeRun_def, adaBpsgStepSize_succ, heta, ih, stepSchedule_succ]

/-- Accumulators `xi` and `delta` remain nonnegative along `adaBpsgRun`. -/
theorem adaBpsgRun_xi_delta_nonneg {K n b : ℕ} (hbn : b ≤ n) (f : Fin n → E → ℝ)
    (h : E → EReal) (ψ : E → ℝ) (x₀ : E) (η₀ ηMin ηMax α θ : ℝ) (m : ℕ)
    (ω : BatchSeq K n b) (k : ℕ) :
    0 ≤ (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k).xi ∧
      0 ≤ (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k).delta := by
  induction k with
  | zero => simp [adaBpsgRun_def]
  | succ k ih =>
    simp only [adaBpsgRun_def, adaBpsgSeq_succ, adaBpsgStep_xi, adaBpsgStep_delta,
      adaBpsgRefreshStep_def]
    split_ifs
    · exact ⟨add_nonneg le_rfl (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _),
        add_nonneg le_rfl (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)⟩
    · exact ⟨add_nonneg ih.1 (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _),
        add_nonneg ih.2 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)⟩

/-- Prefix measurability of the entire Ada-BPSG state at iteration `k`: `adaBpsgRun ... ω k`
depends only on coordinates `j.val < k` (`sections/03_theory.tex:11,47`). -/
theorem adaBpsgRun_prefix {K n b : ℕ} (hbn : b ≤ n) (f : Fin n → E → ℝ) (h : E → EReal)
    (ψ : E → ℝ) (x₀ : E) (η₀ ηMin ηMax α θ : ℝ) (m : ℕ) {k : ℕ}
    {ω₁ ω₂ : BatchSeq K n b} (hpref : ∀ j : Fin K, j.val < k → ω₁ j = ω₂ j) :
    adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω₁ k =
      adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω₂ k := by
  induction k with
  | zero => simp [adaBpsgRun_def]
  | succ k ih =>
    have ihk : adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω₁ k =
        adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω₂ k :=
      ih fun j hj ↦ hpref j (Nat.lt_succ_of_lt hj)
    have hbatch : extendBatchSeq hbn ω₁ k = extendBatchSeq hbn ω₂ k := by
      by_cases hk : k < K
      · rw [extendBatchSeq_of_lt hbn ω₁ hk, extendBatchSeq_of_lt hbn ω₂ hk]
        exact hpref ⟨k, hk⟩ (Nat.lt_succ_self k)
      · simp [extendBatchSeq, hk]
    simp only [adaBpsgRun_def, adaBpsgSeq_succ] at ihk ⊢
    rw [ihk, hbatch]

/-- Prefix measurability of the step size `η_k(ω)`: depends only on `j.val < k`
(`sections/03_theory.tex:47`). -/
theorem adaBpsgStepSizeRun_prefix {K n b : ℕ} (hbn : b ≤ n) (f : Fin n → E → ℝ) (h : E → EReal)
    (ψ : E → ℝ) (x₀ : E) (η₀ ηMin ηMax α θ : ℝ) (m : ℕ) {k : ℕ}
    {ω₁ ω₂ : BatchSeq K n b} (hpref : ∀ j : Fin K, j.val < k → ω₁ j = ω₂ j) :
    adaBpsgStepSizeRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω₁ k =
      adaBpsgStepSizeRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω₂ k := by
  rw [adaBpsgStepSizeRun_def, adaBpsgStepSizeRun_def, adaBpsgRun_prefix hbn f h ψ x₀ η₀ ηMin ηMax
    α θ m hpref]

/-- Prefix measurability of the SAGA stochastic gradient estimator at step `k : Fin K`:
depends only on coordinates `j.val ≤ k.val`. -/
theorem adaBpsgGradEstRun_le_prefix {K n b : ℕ} (hbn : b ≤ n) (f : Fin n → E → ℝ)
    (h : E → EReal) (ψ : E → ℝ) (x₀ : E) (η₀ ηMin ηMax α θ : ℝ) (m : ℕ) {k : Fin K}
    {ω₁ ω₂ : BatchSeq K n b} (hpref : ∀ j : Fin K, j.val ≤ k.val → ω₁ j = ω₂ j) :
    adaBpsgGradEstRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω₁ k =
      adaBpsgGradEstRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω₂ k := by
  rw [adaBpsgGradEstRun_def, adaBpsgGradEstRun_def,
    hpref k le_rfl,
    adaBpsgRun_prefix hbn f h ψ x₀ η₀ ηMin ηMax α θ m fun j hj ↦ hpref j hj.le]

/-- Single-coordinate update reduction: replacing `ω k` by `B` preserves `adaBpsgRun ... k.val`
and evaluates `adaBpsgRun ... (k.val + 1)` directly via `adaBpsgStep ... k.val B`. -/
theorem adaBpsgRun_update_lt {K n b : ℕ} (hbn : b ≤ n) (f : Fin n → E → ℝ) (h : E → EReal)
    (ψ : E → ℝ) (x₀ : E) (η₀ ηMin ηMax α θ : ℝ) (m : ℕ) (ω : BatchSeq K n b)
    (k : Fin K) (B : BatchIdx n b) :
    adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m (Function.update ω k B) k.val =
      adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k.val := by
  refine adaBpsgRun_prefix hbn f h ψ x₀ η₀ ηMin ηMax α θ m fun j hj ↦ ?_
  exact Function.update_of_ne (Fin.ne_of_lt hj) B ω

/-- Single-coordinate update evaluation at `k.val + 1`. -/
theorem adaBpsgRun_update_succ {K n b : ℕ} (hbn : b ≤ n) (f : Fin n → E → ℝ) (h : E → EReal)
    (ψ : E → ℝ) (x₀ : E) (η₀ ηMin ηMax α θ : ℝ) (m : ℕ) (ω : BatchSeq K n b)
    (k : Fin K) (B : BatchIdx n b) :
    adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m (Function.update ω k B) (k.val + 1) =
      adaBpsgStep f h ψ ηMin ηMax α θ m k.val B
        (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k.val) := by
  simp only [adaBpsgRun_def, adaBpsgSeq_succ]
  rw [extendBatchSeq_of_lt hbn _ k.isLt, Function.update_self,
    ← adaBpsgRun_def, adaBpsgRun_update_lt]
  rfl

/-- `x_k` is `StronglyMeasurable[batchFiltration K n b k]` (`sections/03_theory.tex:11`). -/
theorem stronglyMeasurable_adaBpsgRun_x {K n b : ℕ} (hbn : b ≤ n) (f : Fin n → E → ℝ)
    (h : E → EReal) (ψ : E → ℝ) (x₀ : E) (η₀ ηMin ηMax α θ : ℝ) (m k : ℕ) :
    StronglyMeasurable[batchFiltration K n b k]
      (fun ω : BatchSeq K n b ↦ (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k).x) :=
  stronglyMeasurable_of_prefix fun _ _ hp ↦
    congrArg AdaBpsgIterate.x (adaBpsgRun_prefix hbn f h ψ x₀ η₀ ηMin ηMax α θ m hp)

/-- `η_k` is `StronglyMeasurable[batchFiltration K n b k]` (`sections/03_theory.tex:47`). -/
theorem stronglyMeasurable_adaBpsgStepSizeRun {K n b : ℕ} (hbn : b ≤ n) (f : Fin n → E → ℝ)
    (h : E → EReal) (ψ : E → ℝ) (x₀ : E) (η₀ ηMin ηMax α θ : ℝ) (m k : ℕ) :
    StronglyMeasurable[batchFiltration K n b k]
      (fun ω : BatchSeq K n b ↦ adaBpsgStepSizeRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k) :=
  stronglyMeasurable_of_prefix fun _ _ hp ↦
    adaBpsgStepSizeRun_prefix hbn f h ψ x₀ η₀ ηMin ηMax α θ m hp

/-- **Euclidean SAGA-BB specialization** (`\eqref{SGD_update}`, `sections/02_algorithm.tex:97`):
on a real inner product space `H` with quadratic kernel `ψ(x) = 2⁻¹ * ‖x‖ ^ 2`,
`compositeBregmanProxObj ψ h g η xk u` equals `h u + g u + (2 * η)⁻¹ * ‖u - xk‖ ^ 2`. -/
theorem compositeBregmanProxObj_euclid {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (h : H → EReal) (g : StrongDual ℝ H) {η : ℝ} (xk u : H) :
    compositeBregmanProxObj (fun z : H ↦ (2 : ℝ)⁻¹ * ‖z‖ ^ 2) h g η xk u =
      h u + (g u : EReal) + (((2 * η)⁻¹ * ‖u - xk‖ ^ 2 : ℝ) : EReal) := by
  rw [compositeBregmanProxObj_def, bregmanDivergence_inv_two_mul_norm_sq]
  congr 2
  ring

end AdaBpsgInvariants

/-! ### Algorithm 2 (`alg:impt`): $O(n)$ scalar-table implementation & exact equivalence -/

section ScalarTableImplementation

/-- Iterate state of Algorithm 2 (, `sections/10_appendix.tex:38-123`) storing
only scalar predictions `Φ_i^k = ⟨a_i, φ_i^k⟩` in place of vector points `φ_i^k` and full
gradient table vectors. -/
@[ext]
structure AdaBpsgScalarIterate (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ) :
    Type _ where
  /-- Current primal iterate `x_k`. -/
  x : E
  /-- Scalar SAGA prediction table `Φ_i^k = ⟨a_i, φ_i^k⟩`. -/
  phiScalar : Fin n → ℝ
  /-- Maintained aggregate table gradient `μ_k`. -/
  mu : StrongDual ℝ E
  /-- Previous step size `η_{k-1}` (or `η₀` at `k = 0`). -/
  eta : ℝ
  /-- Accumulated numerator sum `ξ_k`. -/
  xi : ℝ
  /-- Accumulated denominator sum `δ_k`. -/
  delta : ℝ

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Initialization of Algorithm 2 (`sections/10_appendix.tex:47-48`). -/
def adaBpsgScalarInit (n : ℕ) (a : Fin n → StrongDual ℝ E) (Ψ : Fin n → ℝ → ℝ)
    (x₀ : E) (η₀ : ℝ) : AdaBpsgScalarIterate E n where
  x := x₀
  phiScalar := fun i ↦ a i x₀
  mu := (n : ℝ)⁻¹ • ∑ i : Fin n, (deriv (Ψ i) (a i x₀)) • a i
  eta := η₀
  xi := 0
  delta := 0

/-- SAGA estimator in Algorithm 2 (`sections/10_appendix.tex:71-78`). -/
def adaBpsgScalarGradEst {n b : ℕ} (a : Fin n → StrongDual ℝ E) (Ψ : Fin n → ℝ → ℝ)
    (B : BatchIdx n b) (st : AdaBpsgScalarIterate E n) : StrongDual ℝ E :=
  (b : ℝ)⁻¹ •
      ∑ i ∈ B.val, (deriv (Ψ i) (a i st.x) - deriv (Ψ i) (st.phiScalar i)) • a i +
    st.mu

/-- Single iteration of Algorithm 2 (`sections/10_appendix.tex:50-118`). -/
def adaBpsgScalarStep {n b : ℕ} (a : Fin n → StrongDual ℝ E) (Ψ : Fin n → ℝ → ℝ)
    (h : E → EReal) (ψ : E → ℝ) (ηMin ηMax α θ : ℝ) (m k : ℕ) (B : BatchIdx n b)
    (st : AdaBpsgScalarIterate E n) : AdaBpsgScalarIterate E n :=
  let ref := adaBpsgRefreshStep ηMin ηMax α θ m k st.eta st.xi st.delta
  let ηk := ref.1
  let ξk := ref.2.1
  let δk := ref.2.2
  let phiNext : Fin n → ℝ := fun i ↦ if i ∈ B.val then a i st.x else st.phiScalar i
  let dΨ : Fin n → ℝ := fun i ↦ deriv (Ψ i) (phiNext i) - deriv (Ψ i) (st.phiScalar i)
  let gEst := adaBpsgScalarGradEst a Ψ B st
  let xNext := bregmanProx ψ h gEst ηk st.x
  { x := xNext
    phiScalar := phiNext
    mu := st.mu + (n : ℝ)⁻¹ • ∑ i ∈ B.val, dΨ i • a i
    eta := ηk
    xi := ξk + ∑ i ∈ B.val, |(phiNext i - st.phiScalar i) * dΨ i|
    delta := δk + ∑ i ∈ B.val, dΨ i ^ 2 * ‖a i‖ ^ 2 }

/-- Sequence of Algorithm 2 iterates along an infinite batch sequence `seq`. -/
def adaBpsgScalarSeq {n b : ℕ} (a : Fin n → StrongDual ℝ E) (Ψ : Fin n → ℝ → ℝ)
    (h : E → EReal) (ψ : E → ℝ) (x₀ : E) (η₀ ηMin ηMax α θ : ℝ) (m : ℕ)
    (seq : ℕ → BatchIdx n b) : ℕ → AdaBpsgScalarIterate E n
  | 0 => adaBpsgScalarInit n a Ψ x₀ η₀
  | k + 1 => adaBpsgScalarStep a Ψ h ψ ηMin ηMax α θ m k (seq k)
      (adaBpsgScalarSeq a Ψ h ψ x₀ η₀ ηMin ηMax α θ m seq k)

/-- Finite-horizon Algorithm 2 trajectory along `ω : BatchSeq K n b`. -/
def adaBpsgScalarRun {K n b : ℕ} (hbn : b ≤ n) (a : Fin n → StrongDual ℝ E)
    (Ψ : Fin n → ℝ → ℝ) (h : E → EReal) (ψ : E → ℝ) (x₀ : E) (η₀ ηMin ηMax α θ : ℝ)
    (m : ℕ) (ω : BatchSeq K n b) : ℕ → AdaBpsgScalarIterate E n :=
  adaBpsgScalarSeq a Ψ h ψ x₀ η₀ ηMin ηMax α θ m (extendBatchSeq hbn ω)

/-- Algorithm 2 stochastic gradient estimator at step `k : Fin K`. -/
def adaBpsgScalarGradEstRun {K n b : ℕ} (hbn : b ≤ n) (a : Fin n → StrongDual ℝ E)
    (Ψ : Fin n → ℝ → ℝ) (h : E → EReal) (ψ : E → ℝ) (x₀ : E) (η₀ ηMin ηMax α θ : ℝ)
    (m : ℕ) (ω : BatchSeq K n b) (k : Fin K) : StrongDual ℝ E :=
  adaBpsgScalarGradEst a Ψ (ω k)
    (adaBpsgScalarRun hbn a Ψ h ψ x₀ η₀ ηMin ηMax α θ m ω k.val)

private lemma fderiv_comp_strongDual {Ψ : ℝ → ℝ} (hΨ : Differentiable ℝ Ψ)
    (a : StrongDual ℝ E) (x : E) :
    fderiv ℝ (fun z : E ↦ Ψ (a z)) x = deriv Ψ (a x) • a := by
  have hcomp : HasFDerivAt (fun z : E ↦ Ψ (a z)) (deriv Ψ (a x) • a) x := by
    have h1 := ((hΨ (a x)).hasDerivAt).comp_hasFDerivAt x a.hasFDerivAt
    convert h1 using 1
    ext v
    simp
  exact hcomp.fderiv

/-- **Exact equivalence between Algorithm 1 (`alg:stc_schm`) and Algorithm 2 (`alg:impt`)**
(`sections/02_algorithm.tex:162-172`, `sections/10_appendix.tex:35-123`): for linear-prediction
losses `f_i(x) = Ψ_i(⟨a_i, x⟩)` with differentiable scalar losses `Ψ_i`, Algorithm 2 reproduces
the exact same primal iterates `x_k`, step sizes `η_k`, average table gradients `μ_k`, secant
accumulators `(ξ_k, δ_k)`, scalar predictions `Φ_i^k = ⟨a_i, φ_i^k⟩`, and stochastic gradient
estimators at every iteration `k`. -/
theorem adaBpsgScalarRun_equiv {K n b : ℕ} (hbn : b ≤ n) (f : Fin n → E → ℝ)
    (a : Fin n → StrongDual ℝ E) (Ψ : Fin n → ℝ → ℝ)
    (hf : ∀ i x, f i x = Ψ i (a i x)) (hΨ : ∀ i, Differentiable ℝ (Ψ i))
    (h : E → EReal) (ψ : E → ℝ) (x₀ : E) (η₀ ηMin ηMax α θ : ℝ) (m : ℕ)
    (ω : BatchSeq K n b) :
    (∀ k : ℕ,
      let s1 := adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k
      let s2 := adaBpsgScalarRun hbn a Ψ h ψ x₀ η₀ ηMin ηMax α θ m ω k
      s2.x = s1.x ∧ s2.eta = s1.eta ∧ s2.xi = s1.xi ∧ s2.delta = s1.delta ∧
        s2.mu = s1.mu ∧ (∀ i : Fin n, s2.phiScalar i = a i (s1.phi i))) ∧
      (∀ k : Fin K,
        adaBpsgScalarGradEstRun hbn a Ψ h ψ x₀ η₀ ηMin ηMax α θ m ω k =
          adaBpsgGradEstRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k) := by
  have hderiv_f : ∀ i (z : E), fderiv ℝ (f i) z = deriv (Ψ i) (a i z) • a i := by
    intro i z
    have hfun : f i = fun u ↦ Ψ i (a i u) := funext (hf i)
    rw [hfun]
    exact fderiv_comp_strongDual (hΨ i) (a i) z
  have hmain : ∀ k : ℕ,
      let s1 := adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k
      let s2 := adaBpsgScalarRun hbn a Ψ h ψ x₀ η₀ ηMin ηMax α θ m ω k
      s2.x = s1.x ∧ s2.eta = s1.eta ∧ s2.xi = s1.xi ∧ s2.delta = s1.delta ∧
        s2.mu = s1.mu ∧ (∀ i : Fin n, s2.phiScalar i = a i (s1.phi i)) := by
    intro k
    induction k with
    | zero =>
      simp [adaBpsgRun, adaBpsgScalarRun, adaBpsgSeq_zero, adaBpsgScalarSeq,
        adaBpsgInit, adaBpsgScalarInit, hderiv_f]
    | succ k ih =>
      rcases ih with ⟨hx, heta, hxi, hdelta, hmu, hphi⟩
      set s1 := adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k
      set s2 := adaBpsgScalarRun hbn a Ψ h ψ x₀ η₀ ηMin ηMax α θ m ω k
      have hgt : ∀ i : Fin n, s1.gradTable i = deriv (Ψ i) (a i (s1.phi i)) • a i := by
        intro i
        rw [adaBpsgRun_gradTable_eq_fderiv, hderiv_f]
      have hy_eq : ∀ i ∈ (extendBatchSeq hbn ω k).val,
          (deriv (Ψ i) (if i ∈ (extendBatchSeq hbn ω k).val then a i s2.x else s2.phiScalar i) -
            deriv (Ψ i) (s2.phiScalar i)) • a i =
            fderiv ℝ (f i) s1.x - s1.gradTable i := by
        intro i hi
        simp only [hi, ↓reduceIte, hx, hphi i, hgt i, hderiv_f, sub_smul]
      have hgEst_eq : adaBpsgScalarGradEst a Ψ (extendBatchSeq hbn ω k) s2 =
          adaBpsgGradEst f (extendBatchSeq hbn ω k) s1 := by
        rw [adaBpsgScalarGradEst, adaBpsgGradEst_def, hmu]
        congr 2
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [hx, hphi i, hgt i, hderiv_f, sub_smul]
      have href_eq : adaBpsgRefreshStep ηMin ηMax α θ m k s2.eta s2.xi s2.delta =
          adaBpsgRefreshStep ηMin ηMax α θ m k s1.eta s1.xi s1.delta := by
        rw [heta, hxi, hdelta]
      have hx_next : (adaBpsgScalarRun hbn a Ψ h ψ x₀ η₀ ηMin ηMax α θ m ω (k + 1)).x =
          (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω (k + 1)).x := by
        change bregmanProx ψ h (adaBpsgScalarGradEst a Ψ (extendBatchSeq hbn ω k) s2)
            (adaBpsgRefreshStep ηMin ηMax α θ m k s2.eta s2.xi s2.delta).1 s2.x =
          bregmanProx ψ h (adaBpsgGradEst f (extendBatchSeq hbn ω k) s1)
            (adaBpsgRefreshStep ηMin ηMax α θ m k s1.eta s1.xi s1.delta).1 s1.x
        rw [hgEst_eq, href_eq, hx]
      have heta_next : (adaBpsgScalarRun hbn a Ψ h ψ x₀ η₀ ηMin ηMax α θ m ω (k + 1)).eta =
          (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω (k + 1)).eta :=
        congrArg Prod.fst href_eq
      have hxi_next : (adaBpsgScalarRun hbn a Ψ h ψ x₀ η₀ ηMin ηMax α θ m ω (k + 1)).xi =
          (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω (k + 1)).xi := by
        let B := extendBatchSeq hbn ω k
        change (adaBpsgRefreshStep ηMin ηMax α θ m k s2.eta s2.xi s2.delta).2.1 +
            ∑ i ∈ B.val,
              |((if i ∈ B.val then a i s2.x else s2.phiScalar i) - s2.phiScalar i) *
                (deriv (Ψ i) (if i ∈ B.val then a i s2.x else s2.phiScalar i) -
                  deriv (Ψ i) (s2.phiScalar i))| =
          (adaBpsgRefreshStep ηMin ηMax α θ m k s1.eta s1.xi s1.delta).2.1 +
            ∑ i ∈ B.val, |(fderiv ℝ (f i) s1.x - s1.gradTable i) (s1.x - s1.phi i)|
        rw [href_eq]
        congr 1
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        simp only [hi, ↓reduceIte, hx, hphi i, hgt i, hderiv_f]
        rw [sub_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, map_sub,
          mul_comm (a i s1.x - a i (s1.phi i)) _, ← sub_mul]
      have hdelta_next : (adaBpsgScalarRun hbn a Ψ h ψ x₀ η₀ ηMin ηMax α θ m ω (k + 1)).delta =
          (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω (k + 1)).delta := by
        let B := extendBatchSeq hbn ω k
        change (adaBpsgRefreshStep ηMin ηMax α θ m k s2.eta s2.xi s2.delta).2.2 +
            ∑ i ∈ B.val,
              (deriv (Ψ i) (if i ∈ B.val then a i s2.x else s2.phiScalar i) -
                deriv (Ψ i) (s2.phiScalar i)) ^ 2 * ‖a i‖ ^ 2 =
          (adaBpsgRefreshStep ηMin ηMax α θ m k s1.eta s1.xi s1.delta).2.2 +
            ∑ i ∈ B.val, ‖fderiv ℝ (f i) s1.x - s1.gradTable i‖ ^ 2
        rw [href_eq]
        congr 1
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        simp only [hi, ↓reduceIte, hx, hphi i, hgt i, hderiv_f]
        rw [← sub_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      have hmu_next : (adaBpsgScalarRun hbn a Ψ h ψ x₀ η₀ ηMin ηMax α θ m ω (k + 1)).mu =
          (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω (k + 1)).mu := by
        change s2.mu + (n : ℝ)⁻¹ • ∑ i ∈ (extendBatchSeq hbn ω k).val,
            (deriv (Ψ i) (if i ∈ (extendBatchSeq hbn ω k).val then a i s2.x else s2.phiScalar i) -
              deriv (Ψ i) (s2.phiScalar i)) • a i =
          s1.mu + (n : ℝ)⁻¹ • ∑ i ∈ (extendBatchSeq hbn ω k).val,
            (fderiv ℝ (f i) s1.x - s1.gradTable i)
        rw [hmu]
        congr 2
        exact Finset.sum_congr rfl hy_eq
      have hphi_next : ∀ i : Fin n,
          (adaBpsgScalarRun hbn a Ψ h ψ x₀ η₀ ηMin ηMax α θ m ω (k + 1)).phiScalar i =
            a i ((adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω (k + 1)).phi i) := by
        intro i
        change (if i ∈ (extendBatchSeq hbn ω k).val then a i s2.x else s2.phiScalar i) =
          a i (if i ∈ (extendBatchSeq hbn ω k).val then s1.x else s1.phi i)
        split_ifs
        · rw [hx]
        · exact hphi i
      exact ⟨hx_next, heta_next, hxi_next, hdelta_next, hmu_next, hphi_next⟩
  refine ⟨hmain, fun k ↦ ?_⟩
  obtain ⟨hx, _, _, _, hmu, hphi⟩ := hmain k.val
  rw [adaBpsgScalarGradEstRun, adaBpsgGradEstRun_def, adaBpsgScalarGradEst, adaBpsgGradEst_def, hmu]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hx, hphi i, adaBpsgRun_gradTable_eq_fderiv, hderiv_f, hderiv_f, sub_smul]

end ScalarTableImplementation

end Papers.arxiv_2608_12009
