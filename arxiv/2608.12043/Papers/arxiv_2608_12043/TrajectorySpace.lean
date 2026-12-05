module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
TaeHo Yoon and Nicolas Loizou, "Direct Acceleration of Stochastic Root-Finding Without Variance
Reduction and Regularization", arXiv:2608.12043, https://arxiv.org/abs/2608.12043. Original paper
copyright (c) 2026 TaeHo Yoon and Nicolas Loizou, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2608_12043.StochasticOracle

import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic

/-!
# S-Dual-OHM Trajectory Space, Leave-One-Out Coupling, and Disintegrations (`arXiv:2608.12043`)

Canonical product-measure trajectory space, leave-one-out coupling, causal invariance, and
product disintegrations for S-Dual-OHM from Yoon and Loizou (`arXiv:2608.12043`):

- Trajectory operators and iterates (`Papers.arxiv_2608_12043.sDualOHMStepT`,
  `Papers.arxiv_2608_12043.sDualOHMStepF`, `Papers.arxiv_2608_12043.sDualOHM`,
  `Papers.arxiv_2608_12043.sDualOHMError`, `Papers.arxiv_2608_12043.sDualOHMLoo`).
- Causal invariance and `insertNth` independence lemmas
  (`Papers.arxiv_2608_12043.sDualOHM_congr_lt`,
  `Papers.arxiv_2608_12043.sDualOHMLoo_eq_of_le`,
  `Papers.arxiv_2608_12043.sDualOHM_insertNth_indep`,
  `Papers.arxiv_2608_12043.sDualOHMLoo_insertNth_indep`,
  `Papers.arxiv_2608_12043.sDualOHMLoo_insertNth_indep_ge`).
- Canonical product probability spaces `Papers.arxiv_2608_12043.sDualOHMMeasure` and
  `Papers.arxiv_2608_12043.sDualOHMLooMeasure`, product disintegrations
  (`Papers.arxiv_2608_12043.integral_sDualOHMMeasure_split_coord`,
  `Papers.arxiv_2608_12043.integral_sDualOHMLoo_split`,
  `Papers.arxiv_2608_12043.integral_sDualOHMLoo_split_coord`), and conditional independence
  orthogonality (`Papers.arxiv_2608_12043.integral_inner_eq_zero_of_coord_indep`,
  `Papers.arxiv_2608_12043.integral_loo_inner_eq_zero_of_indep`).

## Main declarations

- `Papers.arxiv_2608_12043.sDualOHMStepT`, `Papers.arxiv_2608_12043.sDualOHMStepT_def`,
  `Papers.arxiv_2608_12043.sDualOHMStepT_of_lt`,
  `Papers.arxiv_2608_12043.sDualOHMStepF`, `Papers.arxiv_2608_12043.sDualOHMStepF_def`,
  `Papers.arxiv_2608_12043.sDualOHMStepF_of_lt`, `Papers.arxiv_2608_12043.sDualOHMStepT_eq`
- `Papers.arxiv_2608_12043.sDualOHM`, `Papers.arxiv_2608_12043.sDualOHM_def`,
  `Papers.arxiv_2608_12043.sDualOHM_zero`,
  `Papers.arxiv_2608_12043.sDualOHMError`, `Papers.arxiv_2608_12043.sDualOHMError_def`
- `Papers.arxiv_2608_12043.replaceBatch`, `Papers.arxiv_2608_12043.replaceBatch_def`,
  `Papers.arxiv_2608_12043.replaceBatch_apply_same`,
  `Papers.arxiv_2608_12043.replaceBatch_apply_ne`,
  `Papers.arxiv_2608_12043.sDualOHMLoo`, `Papers.arxiv_2608_12043.sDualOHMLoo_def`
- `Papers.arxiv_2608_12043.sDualOHM_congr_lt`,
  `Papers.arxiv_2608_12043.sDualOHMLoo_eq_of_le`,
  `Papers.arxiv_2608_12043.sDualOHM_insertNth_indep`,
  `Papers.arxiv_2608_12043.sDualOHMLoo_insertNth_indep`,
  `Papers.arxiv_2608_12043.sDualOHMLoo_insertNth_indep_ge`
- `Papers.arxiv_2608_12043.sDualOHMMeasure`, `Papers.arxiv_2608_12043.sDualOHMMeasure_def`,
  `Papers.arxiv_2608_12043.sDualOHMLooMeasure`,
  `Papers.arxiv_2608_12043.sDualOHMLooMeasure_def`,
  `Papers.arxiv_2608_12043.integral_sDualOHMMeasure_split_coord`,
  `Papers.arxiv_2608_12043.integral_sDualOHMLoo_split`,
  `Papers.arxiv_2608_12043.integral_sDualOHMLoo_split_coord`,
  `Papers.arxiv_2608_12043.integral_inner_eq_zero_of_coord_indep`,
  `Papers.arxiv_2608_12043.integral_loo_inner_eq_zero_of_indep`

## Source correspondence

- Equation `eqn:stochastic-Dual-OHM` & leave-one-out trajectory (`arxiv.tex`, lines 342–348 &
  868–900): `Papers.arxiv_2608_12043.sDualOHM`, `Papers.arxiv_2608_12043.sDualOHMError`,
  `Papers.arxiv_2608_12043.sDualOHMLoo`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_12043

open Finset MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace BigOperators ENNReal NNReal

/-! ### S-Dual-OHM Trajectory Definitions (Pure Vector Space) -/

section SDualOHMPure

variable {E Ξ : Type*} [AddCommGroup E] [Module ℝ E]

/-- Step-$k$ stochastic fixed-point operator $\mathbb{T}_{\mathcal{B}_k}$ extracted from a
realization $\omega : \mathrm{Fin}\,N \to \mathrm{Fin}\,B \to \Xi$ (defaulting to the deterministic
operator outside $k < N$). -/
noncomputable def sDualOHMStepT {N B : ℕ} (α : ℝ) (F : E → E) (Fhat : E → Ξ → E)
    (ω : Fin N → Fin B → Ξ) (k : ℕ) (x : E) : E :=
  if h : k < N then miniBatchT α Fhat x (ω ⟨k, h⟩) else nonexpansiveOp α F x

/-- Definitional expansion of `sDualOHMStepT`. -/
theorem sDualOHMStepT_def {N B : ℕ} (α : ℝ) (F : E → E) (Fhat : E → Ξ → E)
    (ω : Fin N → Fin B → Ξ) (k : ℕ) (x : E) :
    sDualOHMStepT α F Fhat ω k x =
      if h : k < N then miniBatchT α Fhat x (ω ⟨k, h⟩) else nonexpansiveOp α F x :=
  rfl

/-- Evaluation of `sDualOHMStepT` at an in-range iteration $k < N$. -/
@[simp]
theorem sDualOHMStepT_of_lt {N B : ℕ} (α : ℝ) (F : E → E) (Fhat : E → Ξ → E)
    (ω : Fin N → Fin B → Ξ) {k : ℕ} (hk : k < N) (x : E) :
    sDualOHMStepT α F Fhat ω k x = miniBatchT α Fhat x (ω ⟨k, hk⟩) := by
  simp only [sDualOHMStepT, hk, ↓reduceDIte]

/-- Step-$k$ stochastic operator $\mathbb{F}_{\mathcal{B}_k}$ extracted from $\omega$
(defaulting to $F$ outside $k < N$). -/
noncomputable def sDualOHMStepF {N B : ℕ} (F : E → E) (Fhat : E → Ξ → E)
    (ω : Fin N → Fin B → Ξ) (k : ℕ) (x : E) : E :=
  if h : k < N then miniBatchOp Fhat x (ω ⟨k, h⟩) else F x

/-- Definitional expansion of `sDualOHMStepF`. -/
theorem sDualOHMStepF_def {N B : ℕ} (F : E → E) (Fhat : E → Ξ → E)
    (ω : Fin N → Fin B → Ξ) (k : ℕ) (x : E) :
    sDualOHMStepF F Fhat ω k x =
      if h : k < N then miniBatchOp Fhat x (ω ⟨k, h⟩) else F x :=
  rfl

/-- Evaluation of `sDualOHMStepF` at an in-range iteration $k < N$. -/
@[simp]
theorem sDualOHMStepF_of_lt {N B : ℕ} (F : E → E) (Fhat : E → Ξ → E)
    (ω : Fin N → Fin B → Ξ) {k : ℕ} (hk : k < N) (x : E) :
    sDualOHMStepF F Fhat ω k x = miniBatchOp Fhat x (ω ⟨k, hk⟩) := by
  simp only [sDualOHMStepF, hk, ↓reduceDIte]

/-- Relation $\mathbb{T}_{\mathcal{B}_k}(x) = x - \alpha \mathbb{F}_{\mathcal{B}_k}(x)$. -/
theorem sDualOHMStepT_eq {N B : ℕ} (α : ℝ) (F : E → E) (Fhat : E → Ξ → E)
    (ω : Fin N → Fin B → Ξ) (k : ℕ) (x : E) :
    sDualOHMStepT α F Fhat ω k x = x - α • sDualOHMStepF F Fhat ω k x := by
  unfold sDualOHMStepT sDualOHMStepF
  split_ifs <;> rfl

/-- The **S-Dual-OHM** iterate $x_k(\omega)$ (`eqn:stochastic-Dual-OHM`, `arxiv.tex`, line 346)
for horizon $N$, batch size $B$, step-size $\alpha$, oracle $\widehat{F}$, and initial point
$x_0$. -/
noncomputable def sDualOHM {N B : ℕ} (α : ℝ) (F : E → E) (Fhat : E → Ξ → E) (x₀ : E)
    (k : ℕ) (ω : Fin N → Fin B → Ξ) : E :=
  dualOHMSeq N (sDualOHMStepT α F Fhat ω) x₀ k

/-- Definitional expansion of `sDualOHM`. -/
theorem sDualOHM_def {N B : ℕ} (α : ℝ) (F : E → E) (Fhat : E → Ξ → E) (x₀ : E)
    (k : ℕ) (ω : Fin N → Fin B → Ξ) :
    sDualOHM α F Fhat x₀ k ω = dualOHMSeq N (sDualOHMStepT α F Fhat ω) x₀ k :=
  rfl

/-- Initial iterate of `sDualOHM` at $k = 0$. -/
@[simp, grind =]
theorem sDualOHM_zero {N B : ℕ} (α : ℝ) (F : E → E) (Fhat : E → Ξ → E) (x₀ : E)
    (ω : Fin N → Fin B → Ξ) :
    sDualOHM α F Fhat x₀ 0 ω = x₀ :=
  rfl

/-- Stochastic oracle error
$e_k(\omega) = \mathbb{F}_{\mathcal{B}_k}(x_k(\omega)) - \mathbb{F}(x_k(\omega))$
at iteration $k$ (`arxiv.tex`, line 395). -/
noncomputable def sDualOHMError {N B : ℕ} (α : ℝ) (F : E → E) (Fhat : E → Ξ → E) (x₀ : E)
    (k : ℕ) (ω : Fin N → Fin B → Ξ) : E :=
  sDualOHMStepF F Fhat ω k (sDualOHM α F Fhat x₀ k ω) - F (sDualOHM α F Fhat x₀ k ω)

/-- Definitional expansion of `sDualOHMError`. -/
theorem sDualOHMError_def {N B : ℕ} (α : ℝ) (F : E → E) (Fhat : E → Ξ → E) (x₀ : E)
    (k : ℕ) (ω : Fin N → Fin B → Ξ) :
    sDualOHMError α F Fhat x₀ k ω =
      sDualOHMStepF F Fhat ω k (sDualOHM α F Fhat x₀ k ω) - F (sDualOHM α F Fhat x₀ k ω) :=
  rfl

/-- Leave-one-out batch realization replacing coordinate $s$ of $\omega$ with $\mathcal{B}_s'$. -/
def replaceBatch {N B : ℕ} (s : Fin N) (ω : Fin N → Fin B → Ξ) (b' : Fin B → Ξ) :
    Fin N → Fin B → Ξ :=
  Function.update ω s b'

/-- Definitional expansion of `replaceBatch`. -/
theorem replaceBatch_def {N B : ℕ} (s : Fin N) (ω : Fin N → Fin B → Ξ) (b' : Fin B → Ξ) :
    replaceBatch s ω b' = Function.update ω s b' :=
  rfl

/-- Evaluating `replaceBatch` at the replaced coordinate returns `b'`. -/
@[simp]
theorem replaceBatch_apply_same {N B : ℕ} (s : Fin N) (ω : Fin N → Fin B → Ξ) (b' : Fin B → Ξ) :
    replaceBatch s ω b' s = b' := by
  simp [replaceBatch]

/-- Evaluating `replaceBatch` at a coordinate `j ≠ s` leaves `ω j` unchanged. -/
@[simp]
theorem replaceBatch_apply_ne {N B : ℕ} (s : Fin N) (ω : Fin N → Fin B → Ξ) (b' : Fin B → Ξ)
    {j : Fin N} (hjs : j ≠ s) :
    replaceBatch s ω b' j = ω j := by
  simp [replaceBatch, Function.update_of_ne hjs]

/-- Leave-one-out trajectory $x_k^{(s)}(\omega, \mathcal{B}_s')$ (`lemma:loo-stability`,
`arxiv.tex`, line 870) obtained from S-Dual-OHM by replacing only mini-batch $\mathcal{B}_s$ by
an independent copy $\mathcal{B}_s'$. -/
noncomputable def sDualOHMLoo {N B : ℕ} (α : ℝ) (F : E → E) (Fhat : E → Ξ → E) (x₀ : E)
    (s : Fin N) (k : ℕ) (p : (Fin N → Fin B → Ξ) × (Fin B → Ξ)) : E :=
  sDualOHM α F Fhat x₀ k (replaceBatch s p.1 p.2)

/-- Definitional expansion of `sDualOHMLoo`. -/
theorem sDualOHMLoo_def {N B : ℕ} (α : ℝ) (F : E → E) (Fhat : E → Ξ → E) (x₀ : E)
    (s : Fin N) (k : ℕ) (p : (Fin N → Fin B → Ξ) × (Fin B → Ξ)) :
    sDualOHMLoo α F Fhat x₀ s k p = sDualOHM α F Fhat x₀ k (replaceBatch s p.1 p.2) :=
  rfl

/-- Causal invariance of `sDualOHM`: $x_k(\omega)$ depends only on coordinates $t < k$ of
$\omega$. -/
theorem sDualOHM_congr_lt {N B : ℕ} (α : ℝ) (F : E → E) (Fhat : E → Ξ → E) (x₀ : E)
    {k : ℕ} {ω₁ ω₂ : Fin N → Fin B → Ξ}
    (h : ∀ i : Fin N, i.val < k → ω₁ i = ω₂ i) :
    sDualOHM α F Fhat x₀ k ω₁ = sDualOHM α F Fhat x₀ k ω₂ := by
  refine dualOHMSeq_congr fun t ht x ↦ ?_
  rw [sDualOHMStepT_def, sDualOHMStepT_def]
  split_ifs with htN
  · rw [h ⟨t, htN⟩ ht]
  · rfl

/-- Before or at index $s$, the leave-one-out iterate coincides with the original iterate:
$x_t^{(s)} = x_t$ for $t \le s$. -/
theorem sDualOHMLoo_eq_of_le {N B : ℕ} (α : ℝ) (F : E → E) (Fhat : E → Ξ → E) (x₀ : E)
    (s : Fin N) {t : ℕ} (ht : t ≤ s.val) (p : (Fin N → Fin B → Ξ) × (Fin B → Ξ)) :
    sDualOHMLoo α F Fhat x₀ s t p = sDualOHM α F Fhat x₀ t p.1 := by
  refine sDualOHM_congr_lt α F Fhat x₀ fun i hi ↦ ?_
  have hne : i ≠ s := fun heq ↦ by subst heq; omega
  exact Function.update_of_ne hne p.2 p.1

/-- Pointwise invariance of `sDualOHM` when modifying coordinate `i ≥ k`:
$x_k(i.\mathrm{insertNth}\,b_1\,\omega_{\mathrm{rest}})
= x_k(i.\mathrm{insertNth}\,b_2\,\omega_{\mathrm{rest}})$ for $k \le i$. -/
theorem sDualOHM_insertNth_indep {n B : ℕ} (α : ℝ) (F : E → E) (Fhat : E → Ξ → E) (x₀ : E)
    (i : Fin (n + 1)) {k : ℕ} (hki : k ≤ i.val)
    (ω_rest : Fin n → Fin B → Ξ) (b₁ b₂ : Fin B → Ξ) :
    sDualOHM α F Fhat x₀ k (i.insertNth b₁ ω_rest) =
      sDualOHM α F Fhat x₀ k (i.insertNth b₂ ω_rest) := by
  refine sDualOHM_congr_lt α F Fhat x₀ fun j hj ↦ ?_
  have hne : j ≠ i := fun h ↦ by subst h; omega
  obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hne
  simp only [Fin.insertNth_apply_succAbove]

/-- Pointwise invariance of `sDualOHMLoo` at coordinate `s`: replacing coordinate `s` of
`s.insertNth b ω_rest` by `b'` erases `b`. -/
theorem sDualOHMLoo_insertNth_indep {n B : ℕ} (α : ℝ) (F : E → E) (Fhat : E → Ξ → E) (x₀ : E)
    (s : Fin (n + 1)) (k : ℕ) (ω_rest : Fin n → Fin B → Ξ) (b' b₁ b₂ : Fin B → Ξ) :
    sDualOHMLoo α F Fhat x₀ s k (s.insertNth b₁ ω_rest, b') =
      sDualOHMLoo α F Fhat x₀ s k (s.insertNth b₂ ω_rest, b') := by
  simp only [sDualOHMLoo_def, replaceBatch]
  congr 1
  ext j
  by_cases hjs : j = s
  · subst hjs
    simp
  · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hjs
    simp

/-- Pointwise invariance of `sDualOHMLoo` when modifying a later coordinate `t ≥ k`:
$x_k^{(s)}(t.\mathrm{insertNth}\,b_1\,\omega_{\mathrm{rest}}, b')
= x_k^{(s)}(t.\mathrm{insertNth}\,b_2\,\omega_{\mathrm{rest}}, b')$ for $k \le t$. -/
theorem sDualOHMLoo_insertNth_indep_ge {n B : ℕ} (α : ℝ) (F : E → E) (Fhat : E → Ξ → E) (x₀ : E)
    (s t : Fin (n + 1)) {k : ℕ} (hkt : k ≤ t.val)
    (ω_rest : Fin n → Fin B → Ξ) (b' b₁ b₂ : Fin B → Ξ) :
    sDualOHMLoo α F Fhat x₀ s k (t.insertNth b₁ ω_rest, b') =
      sDualOHMLoo α F Fhat x₀ s k (t.insertNth b₂ ω_rest, b') := by
  refine sDualOHM_congr_lt α F Fhat x₀ fun j hj ↦ ?_
  by_cases hjs : j = s
  · subst hjs
    simp [replaceBatch]
  · have hne : j ≠ t := fun h ↦ by subst h; omega
    obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hne
    simp [replaceBatch, Function.update_of_ne hjs]

end SDualOHMPure

/-! ### S-Dual-OHM Probability Space and Product Disintegrations -/

section SDualOHMSpace

variable {E Ξ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace Ξ]

/-- Canonical probability measure for $N$ independent mini-batches of size $B$:
$\mathbb{P}_{N, B} = (\nu^{\otimes B})^{\otimes N}$ on `Fin N → Fin B → Ξ`. -/
noncomputable def sDualOHMMeasure (N B : ℕ) (ν : Measure Ξ) : Measure (Fin N → Fin B → Ξ) :=
  Measure.pi fun _ : Fin N ↦ miniBatchMeasure B ν

/-- Definitional expansion of `sDualOHMMeasure`. -/
theorem sDualOHMMeasure_def (N B : ℕ) (ν : Measure Ξ) :
    sDualOHMMeasure N B ν = Measure.pi fun _ : Fin N ↦ miniBatchMeasure B ν :=
  rfl

/-- `sDualOHMMeasure N B ν` is a probability measure whenever `ν` is a probability measure. -/
instance isProbabilityMeasure_sDualOHMMeasure (N B : ℕ) (ν : Measure Ξ)
    [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (sDualOHMMeasure N B ν) := by
  unfold sDualOHMMeasure
  infer_instance

/-- Joint probability measure on `(Fin N → Fin B → Ξ) × (Fin B → Ξ)` coupling the original
trajectory batches $\omega$ with an independent replacement batch $\mathcal{B}'$ for the
leave-one-out analysis (`lemma:loo-stability`, `arxiv.tex`, line 870). -/
noncomputable def sDualOHMLooMeasure (N B : ℕ) (ν : Measure Ξ) :
    Measure ((Fin N → Fin B → Ξ) × (Fin B → Ξ)) :=
  (sDualOHMMeasure N B ν).prod (miniBatchMeasure B ν)

/-- Definitional expansion of `sDualOHMLooMeasure`. -/
theorem sDualOHMLooMeasure_def (N B : ℕ) (ν : Measure Ξ) :
    sDualOHMLooMeasure N B ν = (sDualOHMMeasure N B ν).prod (miniBatchMeasure B ν) :=
  rfl

/-- `sDualOHMLooMeasure N B ν` is a probability measure whenever `ν` is a probability measure. -/
instance isProbabilityMeasure_sDualOHMLooMeasure (N B : ℕ) (ν : Measure Ξ)
    [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (sDualOHMLooMeasure N B ν) := by
  unfold sDualOHMLooMeasure
  infer_instance

/-- Splitting an integral over `sDualOHMMeasure N B ν` along a single coordinate `i : Fin N`:
for $N = n + 1$, integrating over `ω` equals integrating over `ω_i` inside the integral over the
remaining coordinates `ω_{-i}`. -/
theorem integral_sDualOHMMeasure_split_coord {n B : ℕ} (ν : Measure Ξ) [IsProbabilityMeasure ν]
    (i : Fin (n + 1)) {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {φ : (Fin (n + 1) → Fin B → Ξ) → G} (hφ : Integrable φ (sDualOHMMeasure (n + 1) B ν)) :
    ∫ ω, φ ω ∂(sDualOHMMeasure (n + 1) B ν) =
      ∫ ω_rest : Fin n → Fin B → Ξ,
        ∫ b : Fin B → Ξ, φ (i.insertNth b ω_rest) ∂(miniBatchMeasure B ν)
        ∂(sDualOHMMeasure n B ν) := by
  let μB := miniBatchMeasure B ν
  have hmp : MeasurePreserving
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ Fin B → Ξ) i)
      (sDualOHMMeasure (n + 1) B ν) (μB.prod (sDualOHMMeasure n B ν)) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ μB) i
  have hmp_symm := hmp.symm
  have hcomp : Integrable
      (fun p : (Fin B → Ξ) × (Fin n → Fin B → Ξ) ↦ φ (i.insertNth p.1 p.2))
      (μB.prod (sDualOHMMeasure n B ν)) :=
    (hmp_symm.integrable_comp_emb (MeasurableEquiv.piFinSuccAbove _ i).symm.measurableEmbedding).mpr
      hφ
  rw [← hmp_symm.integral_comp']
  exact integral_prod_symm _ hcomp

/-- Splitting a leave-one-out integral over `sDualOHMLooMeasure (n + 1) B ν` along coordinate
`s : Fin (n + 1)`: isolates `(b_s, b_s')` as an inner integral over `μB.prod μB` and the remaining
coordinates `ω_{-s}` as an outer integral over `sDualOHMMeasure n B ν`. -/
theorem integral_sDualOHMLoo_split {n B : ℕ} (ν : Measure Ξ) [IsProbabilityMeasure ν]
    (s : Fin (n + 1)) {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {φ : (Fin (n + 1) → Fin B → Ξ) × (Fin B → Ξ) → G}
    (hφ : Integrable φ (sDualOHMLooMeasure (n + 1) B ν)) :
    ∫ p, φ p ∂(sDualOHMLooMeasure (n + 1) B ν) =
      ∫ ω_rest : Fin n → Fin B → Ξ,
        ∫ q : (Fin B → Ξ) × (Fin B → Ξ),
          φ (s.insertNth q.1 ω_rest, q.2) ∂((miniBatchMeasure B ν).prod (miniBatchMeasure B ν))
        ∂(sDualOHMMeasure n B ν) := by
  let μB := miniBatchMeasure B ν
  let e1 : ((Fin B → Ξ) × (Fin n → Fin B → Ξ)) ≃ᵐ (Fin (n + 1) → Fin B → Ξ) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ Fin B → Ξ) s).symm
  let eProd : (((Fin B → Ξ) × (Fin n → Fin B → Ξ)) × (Fin B → Ξ)) ≃ᵐ
      ((Fin (n + 1) → Fin B → Ξ) × (Fin B → Ξ)) :=
    e1.prodCongr (MeasurableEquiv.refl (Fin B → Ξ))
  have hmp : MeasurePreserving e1 (μB.prod (sDualOHMMeasure n B ν))
      (sDualOHMMeasure (n + 1) B ν) :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ μB) s).symm
  have hmp_prod : MeasurePreserving eProd
      ((μB.prod (sDualOHMMeasure n B ν)).prod μB) (sDualOHMLooMeasure (n + 1) B ν) :=
    hmp.prod (MeasurePreserving.id μB)
  have hφ_tr : Integrable (fun p ↦ φ (eProd p))
      ((μB.prod (sDualOHMMeasure n B ν)).prod μB) :=
    (hmp_prod.integrable_comp_emb eProd.measurableEmbedding).mpr hφ
  let assocEquiv :
      (((Fin B → Ξ) × (Fin n → Fin B → Ξ)) × (Fin B → Ξ)) ≃ᵐ
      ((Fin n → Fin B → Ξ) × ((Fin B → Ξ) × (Fin B → Ξ))) :=
    ((MeasurableEquiv.prodComm).prodCongr (MeasurableEquiv.refl _)).trans
      (MeasurableEquiv.prodAssoc)
  have hmp_assoc : MeasurePreserving assocEquiv
      ((μB.prod (sDualOHMMeasure n B ν)).prod μB)
      ((sDualOHMMeasure n B ν).prod (μB.prod μB)) := by
    have h1 : MeasurePreserving (MeasurableEquiv.prodComm (α := Fin B → Ξ)
        (β := Fin n → Fin B → Ξ))
        (μB.prod (sDualOHMMeasure n B ν)) ((sDualOHMMeasure n B ν).prod μB) :=
      Measure.measurePreserving_swap
    have h2 := h1.prod (MeasurePreserving.id μB)
    have h3 : MeasurePreserving (MeasurableEquiv.prodAssoc)
        (((sDualOHMMeasure n B ν).prod μB).prod μB)
        ((sDualOHMMeasure n B ν).prod (μB.prod μB)) :=
      MeasureTheory.measurePreserving_prodAssoc _ _ _
    exact h3.comp h2
  have hφ_reassoc : Integrable (fun r ↦ φ (eProd (assocEquiv.symm r)))
      ((sDualOHMMeasure n B ν).prod (μB.prod μB)) :=
    (hmp_assoc.symm.integrable_comp_emb assocEquiv.symm.measurableEmbedding).mpr hφ_tr
  rw [← hmp_prod.integral_comp', ← hmp_assoc.symm.integral_comp']
  exact integral_prod _ hφ_reassoc

/-- Splitting an integral over `sDualOHMLooMeasure (n + 1) B ν` along any coordinate
`t : Fin (n + 1)` (holding both the remaining coordinates `ω_{-t}` and the independent copy `b'`
in the outer integral): isolates coordinate `t` of `ω` as the inner integral over `μB`. -/
theorem integral_sDualOHMLoo_split_coord {n B : ℕ} (ν : Measure Ξ) [IsProbabilityMeasure ν]
    (t : Fin (n + 1)) {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {φ : (Fin (n + 1) → Fin B → Ξ) × (Fin B → Ξ) → G}
    (hφ : Integrable φ (sDualOHMLooMeasure (n + 1) B ν)) :
    ∫ p, φ p ∂(sDualOHMLooMeasure (n + 1) B ν) =
      ∫ b' : Fin B → Ξ, ∫ ω_rest : Fin n → Fin B → Ξ,
        ∫ b : Fin B → Ξ, φ (t.insertNth b ω_rest, b') ∂(miniBatchMeasure B ν)
        ∂(sDualOHMMeasure n B ν) ∂(miniBatchMeasure B ν) := by
  rw [sDualOHMLooMeasure_def] at hφ ⊢
  rw [integral_prod_symm φ hφ]
  refine integral_congr_ae (hφ.prod_left_ae.mono fun b' hb' ↦ ?_)
  exact integral_sDualOHMMeasure_split_coord ν t hb'

/-- Independence orthogonality on a coordinate split: if $X(\omega)$ does not depend on coordinate
`i` (i.e. $X(i.\mathrm{insertNth}\,b\,\omega_{\mathrm{rest}})$ is independent of $b$) and
$Y(\omega)$ has zero conditional mean given $\omega_{-i}$ (i.e.
$\int_b Y(i.\mathrm{insertNth}\,b\,\omega_{\mathrm{rest}})\,d\mu_B = 0$), then
$\mathbb{E}[\langle X, Y \rangle] = 0$. -/
theorem integral_inner_eq_zero_of_coord_indep {n B : ℕ} (ν : Measure Ξ) [IsProbabilityMeasure ν]
    [CompleteSpace E] (i : Fin (n + 1))
    {X Y : (Fin (n + 1) → Fin B → Ξ) → E}
    (hXY : Integrable (fun ω ↦ ⟪X ω, Y ω⟫_ℝ) (sDualOHMMeasure (n + 1) B ν))
    (hX_indep : ∀ ω_rest b₁ b₂, X (i.insertNth b₁ ω_rest) = X (i.insertNth b₂ ω_rest))
    (hY_int : ∀ ω_rest, Integrable (fun b ↦ Y (i.insertNth b ω_rest)) (miniBatchMeasure B ν))
    (hY_zero : ∀ ω_rest, ∫ b, Y (i.insertNth b ω_rest) ∂(miniBatchMeasure B ν) = 0) :
    ∫ ω, ⟪X ω, Y ω⟫_ℝ ∂(sDualOHMMeasure (n + 1) B ν) = 0 := by
  rw [integral_sDualOHMMeasure_split_coord ν i hXY]
  have hpt : ∀ ω_rest : Fin n → Fin B → Ξ,
      ∫ b : Fin B → Ξ, ⟪X (i.insertNth b ω_rest), Y (i.insertNth b ω_rest)⟫_ℝ
        ∂(miniBatchMeasure B ν) = 0 := by
    intro ω_rest
    have hnonempty : Nonempty (Fin B → Ξ) := by
      by_contra hempty
      rw [not_nonempty_iff] at hempty
      exact IsProbabilityMeasure.ne_zero (miniBatchMeasure B ν) (Measure.eq_zero_of_isEmpty _)
    obtain ⟨b₀⟩ := hnonempty
    have hconst : ∀ b, X (i.insertNth b ω_rest) = X (i.insertNth b₀ ω_rest) := fun b ↦
      hX_indep ω_rest b b₀
    simp_rw [hconst]
    rw [integral_inner_const_left _ (hY_int ω_rest), hY_zero ω_rest, inner_zero_right]
  simp_rw [hpt, integral_zero]

/-- Conditional independence orthogonality on `sDualOHMLooMeasure`: for any $V(\omega, b')$
depending only on `(ω_{-s}, b')` (not on `ω_s`) and $U(\omega, b')$ having zero mean over `ω_s`,
$\mathbb{E}[\langle U(\omega, b'), V(\omega, b') \rangle] = 0$
(used in Lemma 4.4, `arxiv.tex`, line 955). -/
theorem integral_loo_inner_eq_zero_of_indep {n B : ℕ} (ν : Measure Ξ) [IsProbabilityMeasure ν]
    [CompleteSpace E] (s : Fin (n + 1))
    {U V : (Fin (n + 1) → Fin B → Ξ) × (Fin B → Ξ) → E}
    (hUV : Integrable (fun p ↦ ⟪U p, V p⟫_ℝ) (sDualOHMLooMeasure (n + 1) B ν))
    (hV_indep : ∀ ω_rest b' b₁ b₂, V (s.insertNth b₁ ω_rest, b') = V (s.insertNth b₂ ω_rest, b'))
    (hU_int : ∀ ω_rest b', Integrable (fun b ↦ U (s.insertNth b ω_rest, b'))
      (miniBatchMeasure B ν))
    (hU_zero : ∀ ω_rest b', ∫ b, U (s.insertNth b ω_rest, b') ∂(miniBatchMeasure B ν) = 0) :
    ∫ p, ⟪U p, V p⟫_ℝ ∂(sDualOHMLooMeasure (n + 1) B ν) = 0 := by
  rw [integral_sDualOHMLoo_split_coord ν s hUV]
  have hpt : ∀ (b' : Fin B → Ξ) (ω_rest : Fin n → Fin B → Ξ),
      ∫ b : Fin B → Ξ, ⟪U (s.insertNth b ω_rest, b'), V (s.insertNth b ω_rest, b')⟫_ℝ
        ∂(miniBatchMeasure B ν) = 0 := by
    intro b' ω_rest
    have hnonempty : Nonempty (Fin B → Ξ) := by
      by_contra hempty
      rw [not_nonempty_iff] at hempty
      exact IsProbabilityMeasure.ne_zero (miniBatchMeasure B ν) (Measure.eq_zero_of_isEmpty _)
    obtain ⟨b₀⟩ := hnonempty
    have hconst : ∀ b, V (s.insertNth b ω_rest, b') = V (s.insertNth b₀ ω_rest, b') := fun b ↦
      hV_indep ω_rest b' b b₀
    simp_rw [hconst]
    rw [integral_inner_const_right _ (hU_int ω_rest b'), hU_zero ω_rest b', inner_zero_left]
  simp_rw [hpt, integral_zero]

end SDualOHMSpace

end Papers.arxiv_2608_12043
