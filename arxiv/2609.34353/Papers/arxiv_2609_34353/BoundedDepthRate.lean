module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hu Xu, Chun Li, Siyuan Qiu, Zeyan Li,
   Jianfeng Xu, "SemRD-V2X: Closure-Guided Communication with Bounded Inference for Cooperative
   Perception", arXiv:2609.34353 (v1), https://arxiv.org/abs/2609.34353. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_34353.CoreRateDistortion

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Bounded-Depth Rate-Distortion Characterization and Depth Monotonicity

This module formalizes the bounded-inference rate-distortion characterization and
receiver-vocabulary corollaries for ego-conditioned V2X cooperative perception:

1. **Finite-step derivation operator and depth-$\delta$ core (`depthStepOp`, `depthCore`)**:
   iterates an extensive, monotone single-step operator $T_{\mathrm{PS}}$ for $\delta$ steps,
   defines the depth-$\delta$ irredundant core
   $A_\delta = \{s \in \mathcal{S} :
   s \notin T_{\mathrm{PS}}^\delta(\mathcal{S} \setminus \{s\})\}$,
   and proves $A_0 = \mathcal{S}$ and antitonicity $A_{\delta_2} \subseteq A_{\delta_1}$ for
   $\delta_1 \le \delta_2$.
2. **Depth-$\delta$ closure distortion (`depthClosureDistortion`)**: defines
   $d_{\mathrm{V2X}}^{(\delta)}(s_0, \hat{s} \mid \mathcal{S}) = 0$ iff
   $\mathcal{S} \subseteq T_{\mathrm{PS}}^\delta(\mathcal{S}_{s_0 \to \hat{s}})$ (and $1$
   otherwise), proving distortion-freeness off $A_\delta$ and reduction to Hamming distortion at
   $\delta = 0$.
3. **Rate--depth--distortion decomposition (`depth_rate_decomposition`,
   `depth_zero_distortion_rate`)**: proves
   $$R_{\mathrm{V2X}}(D, \delta) = P_\delta R^{(A_\delta, \delta)}(D / P_\delta)$$
   (with value $0$ when $P_\delta = 0$) and $R_{\mathrm{V2X}}(0, \delta) = P_\delta H(\pi_\delta)$
   under representability and disjointness of depth-$\delta$ zero-distortion reconstruction sets.
4. **Depth monotonicity, stabilization, and restricted receiver vocabulary
   (`coreScaledEntropy_mono`, `depth_zero_distortion_rate_anti`, `depth_zero_distortion_rate_zero`,
   `depthCore_eq_irredundantCore_of_ge`, `restricted_vocab_zero_distortion_rate`)**: proves that
   $R_{\mathrm{V2X}}(0, \delta)$ is non-increasing in $\delta$, equals $H(P_S)$ at $\delta = 0$,
   stabilizes to $R_{\mathrm{V2X}}(0)$ beyond the intrinsic derivation depth $D_{\mathcal{S}}$
   under order-robustness, and extends to restricted receiver vocabularies
   $V \subseteq \mathrm{cn}(\mathcal{S})$.

## Main declarations

- `Papers.«arxiv-2609.34353».depthStepOp`, `Papers.«arxiv-2609.34353».subset_depthStepOp`,
  `Papers.«arxiv-2609.34353».depthStepOp_monotone`,
  `Papers.«arxiv-2609.34353».depthStepOp_mono_depth`
- `Papers.«arxiv-2609.34353».depthCore`, `Papers.«arxiv-2609.34353».depthCore_subset`,
  `Papers.«arxiv-2609.34353».depthCore_anti`, `Papers.«arxiv-2609.34353».depthCore_zero`
- `Papers.«arxiv-2609.34353».depthClosureDistortion`,
  `Papers.«arxiv-2609.34353».depthClosureDistortion_eq_zero_of_notMem_depthCore`,
  `Papers.«arxiv-2609.34353».depthClosureDistortion_zero_eq_ite`
- `Papers.«arxiv-2609.34353».depthRateDistortionBits`,
  `Papers.«arxiv-2609.34353».depthScaledRateDistortionBits`,
  `Papers.«arxiv-2609.34353».depth_rate_decomposition_of_pos`,
  `Papers.«arxiv-2609.34353».depth_rate_decomposition`,
  `Papers.«arxiv-2609.34353».depthZeroDistortionSet`,
  `Papers.«arxiv-2609.34353».depth_zero_distortion_rate`
- `Papers.«arxiv-2609.34353».coreScaledEntropy`,
  `Papers.«arxiv-2609.34353».coreScaledEntropy_mono`,
  `Papers.«arxiv-2609.34353».depth_zero_distortion_rate_anti`,
  `Papers.«arxiv-2609.34353».depth_zero_distortion_rate_zero`,
  `Papers.«arxiv-2609.34353».depthCore_eq_irredundantCore_of_ge`,
  `Papers.«arxiv-2609.34353».restricted_vocab_zero_distortion_rate`,
  `Papers.«arxiv-2609.34353».bestIterateEnvelope`,
  `Papers.«arxiv-2609.34353».bestIterateEnvelope_mono`

## Source correspondence

In `paper.tex` (`arXiv:2609.34353v1`, Sections 3.1 and 4.3):
- `\label{eq:depth-rate}` (bounded-depth rate decomposition, zero-distortion rate, depth
  monotonicity, stabilization under order-robustness, and restricted receiver vocabulary):
  `depthStepOp`, `depthCore`, `depthClosureDistortion`, `depthRateDistortionBits`,
  `depthScaledRateDistortionBits`, `depth_rate_decomposition`, `depth_zero_distortion_rate`,
  `depth_zero_distortion_rate_anti`, `depth_zero_distortion_rate_zero`,
  `depthCore_eq_irredundantCore_of_ge`, `restricted_vocab_zero_distortion_rate`.
- Best-iterate depth envelope (Section 4.3, `\label{sec:exp-depth}`): `bestIterateEnvelope`,
  `bestIterateEnvelope_mono`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open InformationTheory

namespace Papers.arxiv_2609_34353

section DepthOperatorAndCore

variable {𝕊 : Type*}

/-- $\delta$-fold iteration $T_{\mathrm{PS}}^\delta(B)$ of a single-step derivation operator
`T_step : Finset 𝕊 → Finset 𝕊`. -/
def depthStepOp (T_step : Finset 𝕊 → Finset 𝕊) (δ : ℕ) (B : Finset 𝕊) : Finset 𝕊 :=
  T_step^[δ] B

/-- Definitional unfolding of `depthStepOp`. -/
lemma depthStepOp_def (T_step : Finset 𝕊 → Finset 𝕊) (δ : ℕ) (B : Finset 𝕊) :
    depthStepOp T_step δ B = T_step^[δ] B := rfl

@[simp]
lemma depthStepOp_zero (T_step : Finset 𝕊 → Finset 𝕊) (B : Finset 𝕊) :
    depthStepOp T_step 0 B = B := rfl

lemma depthStepOp_succ (T_step : Finset 𝕊 → Finset 𝕊) (δ : ℕ) (B : Finset 𝕊) :
    depthStepOp T_step (δ + 1) B = T_step (depthStepOp T_step δ B) :=
  Function.iterate_succ_apply' T_step δ B

/-- Any iterate of an extensive operator contains the input set `B`. -/
theorem subset_depthStepOp {T_step : Finset 𝕊 → Finset 𝕊} (hext : ∀ B, B ⊆ T_step B) :
    ∀ (δ : ℕ) (B : Finset 𝕊), B ⊆ depthStepOp T_step δ B
  | 0, _ => Finset.Subset.rfl
  | δ + 1, B => by
    rw [depthStepOp_succ]
    exact (subset_depthStepOp hext δ B).trans (hext _)

/-- Every iterate of a monotone operator is monotone. -/
theorem depthStepOp_monotone {T_step : Finset 𝕊 → Finset 𝕊} (hmono : Monotone T_step) :
    ∀ (δ : ℕ), Monotone (depthStepOp T_step δ)
  | 0, _, _, h => h
  | δ + 1, _, _, h => by
    rw [depthStepOp_succ, depthStepOp_succ]
    exact hmono (depthStepOp_monotone hmono δ h)

/-- For an extensive operator, `depthStepOp T_step δ B` grows monotonically with `δ`. -/
theorem depthStepOp_mono_depth {T_step : Finset 𝕊 → Finset 𝕊} (hext : ∀ B, B ⊆ T_step B)
    {δ₁ δ₂ : ℕ} (hδ : δ₁ ≤ δ₂) (B : Finset 𝕊) :
    depthStepOp T_step δ₁ B ⊆ depthStepOp T_step δ₂ B := by
  induction hδ with
  | refl => exact Finset.Subset.rfl
  | step _ ih =>
    rw [depthStepOp_succ]
    exact ih.trans (hext _)

variable [DecidableEq 𝕊]

/-- Depth-$\delta$ irredundant core
$A_\delta = \{s \in \mathcal{S} :
s \notin T_{\mathrm{PS}}^\delta(\mathcal{S} \setminus \{s\})\}$. -/
def depthCore (T_step : Finset 𝕊 → Finset 𝕊) (S : Finset 𝕊) (δ : ℕ) : Finset 𝕊 :=
  S.filter (fun s ↦ s ∉ depthStepOp T_step δ (S.erase s))

/-- Definitional unfolding of `depthCore`. -/
lemma depthCore_def (T_step : Finset 𝕊 → Finset 𝕊) (S : Finset 𝕊) (δ : ℕ) :
    depthCore T_step S δ = S.filter (fun s ↦ s ∉ depthStepOp T_step δ (S.erase s)) := rfl

/-- The depth-$\delta$ core is always a subset of `S`. -/
theorem depthCore_subset (T_step : Finset 𝕊 → Finset 𝕊) (S : Finset 𝕊) (δ : ℕ) :
    depthCore T_step S δ ⊆ S :=
  Finset.filter_subset _ S

@[simp, grind =]
lemma mem_depthCore_iff (T_step : Finset 𝕊 → Finset 𝕊) (S : Finset 𝕊) (δ : ℕ) (s : 𝕊) :
    s ∈ depthCore T_step S δ ↔ s ∈ S ∧ s ∉ depthStepOp T_step δ (S.erase s) :=
  Finset.mem_filter

/-- The depth-$\delta$ core shrinks monotonically as allowed inference depth increases:
$A_{\delta_2} \subseteq A_{\delta_1}$ for $\delta_1 \le \delta_2$. -/
theorem depthCore_anti {T_step : Finset 𝕊 → Finset 𝕊} (hext : ∀ B, B ⊆ T_step B)
    (S : Finset 𝕊) {δ₁ δ₂ : ℕ} (hδ : δ₁ ≤ δ₂) :
    depthCore T_step S δ₂ ⊆ depthCore T_step S δ₁ := by
  intro s hs
  rw [mem_depthCore_iff] at hs ⊢
  exact ⟨hs.1, fun h1 ↦ hs.2 (depthStepOp_mono_depth hext hδ (S.erase s) h1)⟩

/-- At zero inference depth $\delta = 0$, every statement in `S` belongs to $A_0$. -/
@[simp]
theorem depthCore_zero (T_step : Finset 𝕊 → Finset 𝕊) (S : Finset 𝕊) :
    depthCore T_step S 0 = S := by
  ext s
  simp

end DepthOperatorAndCore

section DepthDistortionAndRate

variable {𝕊 : Type*} [DecidableEq 𝕊]

/-- Bounded-depth closure distortion $d_{\mathrm{V2X}}^{(\delta)}(s_0, \hat{s} \mid \mathcal{S})$:
equals `0` when all of `S` is derived within `δ` steps from `(S \ {s₀}) ∪ {sHat}`, and `1`
otherwise. -/
noncomputable def depthClosureDistortion (T_step : Finset 𝕊 → Finset 𝕊)
    (S : Finset 𝕊) (δ : ℕ) (s₀ sHat : 𝕊) : ℝ :=
  if S ⊆ depthStepOp T_step δ (replaceStmt S s₀ sHat) then 0 else 1

/-- Definitional unfolding of `depthClosureDistortion`. -/
lemma depthClosureDistortion_def (T_step : Finset 𝕊 → Finset 𝕊)
    (S : Finset 𝕊) (δ : ℕ) (s₀ sHat : 𝕊) :
    depthClosureDistortion T_step S δ s₀ sHat =
      if S ⊆ depthStepOp T_step δ (replaceStmt S s₀ sHat) then 0 else 1 := rfl

theorem depthClosureDistortion_nonneg (T_step : Finset 𝕊 → Finset 𝕊)
    (S : Finset 𝕊) (δ : ℕ) (s₀ sHat : 𝕊) :
    0 ≤ depthClosureDistortion T_step S δ s₀ sHat := by
  rw [depthClosureDistortion_def]
  split_ifs <;> norm_num

theorem depthClosureDistortion_le_one (T_step : Finset 𝕊 → Finset 𝕊)
    (S : Finset 𝕊) (δ : ℕ) (s₀ sHat : 𝕊) :
    depthClosureDistortion T_step S δ s₀ sHat ≤ 1 := by
  rw [depthClosureDistortion_def]
  split_ifs <;> norm_num

theorem depthClosureDistortion_eq_zero_iff (T_step : Finset 𝕊 → Finset 𝕊)
    (S : Finset 𝕊) (δ : ℕ) (s₀ sHat : 𝕊) :
    depthClosureDistortion T_step S δ s₀ sHat = 0 ↔
      S ⊆ depthStepOp T_step δ (replaceStmt S s₀ sHat) := by
  rw [depthClosureDistortion_def]
  split_ifs with h <;> simp [h]

/-- Exact self-reconstruction incurs zero depth-$\delta$ distortion for any `s₀ ∈ S`. -/
@[simp]
theorem depthClosureDistortion_self {T_step : Finset 𝕊 → Finset 𝕊}
    (hext : ∀ B, B ⊆ T_step B) (S : Finset 𝕊) (δ : ℕ) {s₀ : 𝕊} (hs₀ : s₀ ∈ S) :
    depthClosureDistortion T_step S δ s₀ s₀ = 0 := by
  rw [depthClosureDistortion_eq_zero_iff, replaceStmt_self S hs₀]
  exact subset_depthStepOp hext δ S

/-- Statements outside $A_\delta$ incur zero depth-$\delta$ distortion under any reconstruction
$\hat{s}$. -/
theorem depthClosureDistortion_eq_zero_of_notMem_depthCore {T_step : Finset 𝕊 → Finset 𝕊}
    (hext : ∀ B, B ⊆ T_step B) (hmono : Monotone T_step) (S : Finset 𝕊) (δ : ℕ)
    {j : 𝕊} (hjS : j ∈ S) (hjA : j ∉ depthCore T_step S δ) (sHat : 𝕊) :
    depthClosureDistortion T_step S δ j sHat = 0 := by
  rw [depthClosureDistortion_eq_zero_iff]
  have hj_der : j ∈ depthStepOp T_step δ (S.erase j) := by
    by_contra hnot
    exact hjA ((mem_depthCore_iff T_step S δ j).2 ⟨hjS, hnot⟩)
  have hS_sub : S ⊆ depthStepOp T_step δ (S.erase j) := by
    intro x hx
    by_cases hxj : x = j
    · subst hxj; exact hj_der
    · exact subset_depthStepOp hext δ (S.erase j) (Finset.mem_erase.2 ⟨hxj, hx⟩)
  have herase_sub : S.erase j ⊆ replaceStmt S j sHat := by
    rw [replaceStmt_def]
    exact Finset.subset_insert sHat (S.erase j)
  exact hS_sub.trans (depthStepOp_monotone hmono δ herase_sub)

/-- At $\delta = 0$, `depthClosureDistortion` reduces to the Hamming indicator $\mathbb{I}[s_0 \ne
\hat{s}]$ for every `s₀ ∈ S`. -/
theorem depthClosureDistortion_zero_eq_ite (T_step : Finset 𝕊 → Finset 𝕊)
    (S : Finset 𝕊) {s₀ : 𝕊} (hs₀ : s₀ ∈ S) (sHat : 𝕊) :
    depthClosureDistortion T_step S 0 s₀ sHat = if s₀ = sHat then 0 else 1 := by
  rw [depthClosureDistortion_def, depthStepOp_zero]
  by_cases heq : s₀ = sHat
  · subst heq
    rw [replaceStmt_self S hs₀, ite_eq_left Finset.Subset.rfl, ite_eq_left rfl]
  · have hnot_sub : ¬ S ⊆ replaceStmt S s₀ sHat := by
      intro hsub
      have hmem := hsub hs₀
      rw [mem_replaceStmt] at hmem
      rcases hmem with rfl | ⟨hne, _⟩
      · exact heq rfl
      · exact hne rfl
    rw [ite_eq_right hnot_sub, ite_eq_right heq]

/-- Single-letter depth-$\delta$ distortion restricted to `S` and `SHat`. -/
def depthDistortion (T_step : Finset 𝕊 → Finset 𝕊) (S SHat : Finset 𝕊) (δ : ℕ)
    (s : S) (sHat : SHat) : ℝ :=
  depthClosureDistortion T_step S δ s.1 sHat.1

/-- Base-2 depth-$\delta$ rate-distortion function $R_{\mathrm{V2X}}(D, \delta)$ (in bits). -/
def depthRateDistortionBits (T_step : Finset 𝕊 → Finset 𝕊) (S : Finset 𝕊) (pS : PMF S)
    (SHat : Finset 𝕊) (δ : ℕ) (D : ℝ) : ℝ :=
  rateDistortionBits pS (depthDistortion T_step S SHat δ) D

/-- Definitional unfolding of `depthRateDistortionBits`. -/
lemma depthRateDistortionBits_def (T_step : Finset 𝕊 → Finset 𝕊) (S : Finset 𝕊) (pS : PMF S)
    (SHat : Finset 𝕊) (δ : ℕ) (D : ℝ) :
    depthRateDistortionBits T_step S pS SHat δ D =
      rateDistortionBits pS (depthDistortion T_step S SHat δ) D := rfl

/-- Base-2 depth-$\delta$ core rate-distortion function $R^{(A_\delta, \delta)}(D')$ (in bits)
when $P_\delta > 0$. -/
def depthCoreRateDistortionBits (T_step : Finset 𝕊 → Finset 𝕊) (S : Finset 𝕊) (pS : PMF S)
    (δ : ℕ) (hPδ : 0 < coreMass S pS (depthCore T_step S δ) (depthCore_subset T_step S δ))
    (SHat : Finset 𝕊) (D : ℝ) : ℝ :=
  rateDistortionBits
    (coreCondPMF S pS (depthCore T_step S δ) (depthCore_subset T_step S δ) hPδ)
    (fun (a : depthCore T_step S δ) (y : SHat) ↦
      depthClosureDistortion T_step S δ a.1 y.1)
    D

/-- Scaled depth-$\delta$ core rate-distortion term
$P_\delta R^{(A_\delta, \delta)}(D / P_\delta)$, defined as `0` when $P_\delta = 0$. -/
def depthScaledRateDistortionBits (T_step : Finset 𝕊 → Finset 𝕊) (S : Finset 𝕊) (pS : PMF S)
    (δ : ℕ) (SHat : Finset 𝕊) (D : ℝ) : ℝ :=
  if hPδ : 0 < coreMass S pS (depthCore T_step S δ) (depthCore_subset T_step S δ) then
    coreMass S pS (depthCore T_step S δ) (depthCore_subset T_step S δ) *
      depthCoreRateDistortionBits T_step S pS δ hPδ SHat
        (D / coreMass S pS (depthCore T_step S δ) (depthCore_subset T_step S δ))
  else 0

/-- **Bounded-depth rate-distortion decomposition (`P_δ > 0` case)**:
$R_{\mathrm{V2X}}(D, \delta) = P_\delta R^{(A_\delta, \delta)}(D / P_\delta)$. -/
theorem depth_rate_decomposition_of_pos {T_step : Finset 𝕊 → Finset 𝕊}
    (hext : ∀ B, B ⊆ T_step B) (hmono : Monotone T_step) (S : Finset 𝕊) (pS : PMF S)
    (SHat : Finset 𝕊) (δ : ℕ) (D : ℝ)
    (hPδ : 0 < coreMass S pS (depthCore T_step S δ) (depthCore_subset T_step S δ)) :
    depthRateDistortionBits T_step S pS SHat δ D =
      coreMass S pS (depthCore T_step S δ) (depthCore_subset T_step S δ) *
        depthCoreRateDistortionBits T_step S pS δ hPδ SHat
          (D / coreMass S pS (depthCore T_step S δ) (depthCore_subset T_step S δ)) := by
  have hoff : ∀ (s : S) (y : SHat), s.1 ∉ depthCore T_step S δ →
      depthDistortion T_step S SHat δ s y = 0 := fun s y hs ↦
    depthClosureDistortion_eq_zero_of_notMem_depthCore hext hmono S δ s.2 hs y.1
  rw [depthRateDistortionBits_def, rateDistortionBits_def,
    rateDistortionNat_eq_of_off_core_zero_of_pos S pS (depthCore T_step S δ)
      (depthCore_subset T_step S δ) SHat hoff D hPδ, mul_div_assoc]
  rfl

/-- **Rate--depth--distortion characterization (`\label{eq:depth-rate}`)**:
for every depth $\delta \ge 0$ and distortion $D \ge 0$,
$R_{\mathrm{V2X}}(D, \delta) = P_\delta R^{(A_\delta, \delta)}(D / P_\delta)$, with value `0`
when $P_\delta = 0$. -/
theorem depth_rate_decomposition {T_step : Finset 𝕊 → Finset 𝕊}
    (hext : ∀ B, B ⊆ T_step B) (hmono : Monotone T_step) (S : Finset 𝕊) (pS : PMF S)
    (SHat : Finset 𝕊) (δ : ℕ) {D : ℝ} (hD : 0 ≤ D) :
    depthRateDistortionBits T_step S pS SHat δ D =
      depthScaledRateDistortionBits T_step S pS δ SHat D := by
  have hoff : ∀ (s : S) (y : SHat), s.1 ∉ depthCore T_step S δ →
      depthDistortion T_step S SHat δ s y = 0 := fun s y hs ↦
    depthClosureDistortion_eq_zero_of_notMem_depthCore hext hmono S δ s.2 hs y.1
  rw [depthRateDistortionBits_def,
    rateDistortionBits_eq_scaled_of_off_core_zero S pS (depthCore T_step S δ)
      (depthCore_subset T_step S δ) SHat hoff hD]
  rfl

/-- Depth-$\delta$ zero-distortion reconstruction set
$\mathcal{R}_0^{(\delta)}(s) = \{\hat{s} \in \widehat{\mathcal{S}} :
d_{\mathrm{V2X}}^{(\delta)}(s, \hat{s} \mid \mathcal{S}) = 0\}$. -/
def depthZeroDistortionSet (T_step : Finset 𝕊 → Finset 𝕊) (S SHat : Finset 𝕊)
    (δ : ℕ) (s : 𝕊) : Finset 𝕊 :=
  SHat.filter (fun sHat ↦ depthClosureDistortion T_step S δ s sHat = 0)

@[simp, grind =]
lemma mem_depthZeroDistortionSet (T_step : Finset 𝕊 → Finset 𝕊) (S SHat : Finset 𝕊)
    (δ : ℕ) (s sHat : 𝕊) :
    sHat ∈ depthZeroDistortionSet T_step S SHat δ s ↔
      sHat ∈ SHat ∧ depthClosureDistortion T_step S δ s sHat = 0 :=
  Finset.mem_filter

/-- **Zero-distortion bounded-depth rate**: under $P_\delta > 0$, representability of $A_\delta$
in $\widehat{\mathcal{S}}$, and pairwise disjointness of depth-$\delta$ zero-distortion sets on
$A_\delta$, $R_{\mathrm{V2X}}(0, \delta) = P_\delta H(\pi_\delta)$ (in bits). -/
theorem depth_zero_distortion_rate {T_step : Finset 𝕊 → Finset 𝕊}
    (hext : ∀ B, B ⊆ T_step B) (hmono : Monotone T_step) (S : Finset 𝕊) (pS : PMF S)
    (SHat : Finset 𝕊) (δ : ℕ)
    (hPδ : 0 < coreMass S pS (depthCore T_step S δ) (depthCore_subset T_step S δ))
    (hrep : ∀ a ∈ depthCore T_step S δ, (depthZeroDistortionSet T_step S SHat δ a).Nonempty)
    (hdisj : ∀ a₁ ∈ depthCore T_step S δ, ∀ a₂ ∈ depthCore T_step S δ, a₁ ≠ a₂ →
      Disjoint (depthZeroDistortionSet T_step S SHat δ a₁)
        (depthZeroDistortionSet T_step S SHat δ a₂)) :
    depthRateDistortionBits T_step S pS SHat δ 0 =
      coreMass S pS (depthCore T_step S δ) (depthCore_subset T_step S δ) *
        pmfEntropyBase 2
          (coreCondPMF S pS (depthCore T_step S δ) (depthCore_subset T_step S δ) hPδ) := by
  rw [depthRateDistortionBits_def, rateDistortionBits_def,
    rateDistortionNat_zero_eq_of_off_core_zero S pS (depthCore T_step S δ)
      (depthCore_subset T_step S δ) SHat (d := depthDistortion T_step S SHat δ)
      (fun s y ↦ depthClosureDistortion_nonneg T_step S δ s.1 y.1)
      (fun s y hs ↦ depthClosureDistortion_eq_zero_of_notMem_depthCore hext hmono S δ s.2 hs y.1)
      hPδ
      (depthZeroDistortionSet T_step S SHat δ)
      (fun _ _ _ hy ↦ ((mem_depthZeroDistortionSet T_step S SHat δ _ _).1 hy).1)
      (fun _ _ _ hy _ _ ↦ ((mem_depthZeroDistortionSet T_step S SHat δ _ _).1 hy).2)
      (fun a y hd ↦ (mem_depthZeroDistortionSet T_step S SHat δ a.1 y.1).2 ⟨y.2, hd⟩)
      hrep hdisj,
    pmfEntropyBase_def, Nat.cast_ofNat, ← pmfShannonEntropyReal_def, mul_div_assoc]

end DepthDistortionAndRate

section SubsetEntropyMonotonicity

variable {𝕊 : Type*}

/-- Scaled subset entropy $F(U) = P_S(U) H(P_S(\cdot \mid U))$ (in bits), set to `0` when
$P_S(U) = 0$. -/
noncomputable def coreScaledEntropy (S : Finset 𝕊) (pS : PMF S) (U : Finset 𝕊)
    (hUS : U ⊆ S) : ℝ :=
  if hPU : 0 < coreMass S pS U hUS then
    coreMass S pS U hUS * pmfEntropyBase 2 (coreCondPMF S pS U hUS hPU)
  else 0

theorem coreScaledEntropy_nonneg (S : Finset 𝕊) (pS : PMF S) (U : Finset 𝕊) (hUS : U ⊆ S) :
    0 ≤ coreScaledEntropy S pS U hUS := by
  rw [coreScaledEntropy]
  split_ifs with hPU
  · exact mul_nonneg hPU.le (pmfEntropyBase_nonneg _ _)
  · exact le_rfl

/-- **Subset entropy monotonicity**: for any $U_1 \subseteq U_2 \subseteq \mathcal{S}$,
$P_S(U_1) H(P_S(\cdot \mid U_1)) \le P_S(U_2) H(P_S(\cdot \mid U_2))$. -/
theorem coreScaledEntropy_mono (S : Finset 𝕊) (pS : PMF S) {U₁ U₂ : Finset 𝕊}
    (hU₁₂ : U₁ ⊆ U₂) (hU₂S : U₂ ⊆ S) :
    coreScaledEntropy S pS U₁ (hU₁₂.trans hU₂S) ≤ coreScaledEntropy S pS U₂ hU₂S := by
  classical
  have hU₁S : U₁ ⊆ S := hU₁₂.trans hU₂S
  by_cases hP₁ : 0 < coreMass S pS U₁ hU₁S
  · have hmass_le : coreMass S pS U₁ hU₁S ≤ coreMass S pS U₂ hU₂S := by
      rw [coreMass_def, coreMass_def]
      let emb : U₁ ↪ U₂ := ⟨fun a ↦ ⟨a.1, hU₁₂ a.2⟩, fun a b h ↦ Subtype.ext (Subtype.mk.inj h)⟩
      calc ∑ a : U₁, (pS ⟨a.1, hU₁S a.2⟩).toReal
          = ∑ a ∈ Finset.univ.map emb, (pS ⟨a.1, hU₂S a.2⟩).toReal := by
            rw [Finset.sum_map]
            rfl
        _ ≤ ∑ a : U₂, (pS ⟨a.1, hU₂S a.2⟩).toReal :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              (fun _ _ _ ↦ ENNReal.toReal_nonneg)
    have hP₂ : 0 < coreMass S pS U₂ hU₂S := hP₁.trans_le hmass_le
    rw [coreScaledEntropy, dite_eq_left hP₁, coreScaledEntropy, dite_eq_left hP₂,
      pmfEntropyBase_def, pmfEntropyBase_def, Nat.cast_ofNat, ← pmfShannonEntropyReal_def,
      ← pmfShannonEntropyReal_def, ← mul_div_assoc, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (Real.log_pos (by norm_num)).le
    let π₁ := coreCondPMF S pS U₁ hU₁S hP₁
    let π₂ := coreCondPMF S pS U₂ hU₂S hP₂
    let g : U₂ → Bool := fun x ↦ decide (x.1 ∈ U₁)
    have hmap_true : ((π₂.map g) true).toReal =
        coreMass S pS U₁ hU₁S / coreMass S pS U₂ hU₂S := by
      rw [PMF.map_apply, tsum_fintype,
        ENNReal.toReal_sum (fun x _ ↦ by split_ifs <;> simp [π₂.apply_ne_top x])]
      let e : U₁ ≃ (Finset.univ.filter (fun x : U₂ ↦ x.1 ∈ U₁)) :=
        { toFun := fun a ↦ ⟨⟨a.1, hU₁₂ a.2⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, a.2⟩⟩
          invFun := fun x ↦ ⟨x.1.1, (Finset.mem_filter.1 x.2).2⟩
          left_inv := fun _ ↦ Subtype.ext rfl
          right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl) }
      calc _
          = ∑ x : U₂ with x.1 ∈ U₁, (π₂ x).toReal := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            split_ifs with h1 h2 h2
            · rfl
            · simp [g, h2] at h1
            · simp [g, h2] at h1
            · exact ENNReal.toReal_zero
        _ = ∑ x : (Finset.univ.filter (fun x : U₂ ↦ x.1 ∈ U₁)), (π₂ x.1).toReal :=
            (Finset.sum_coe_sort (Finset.univ.filter (fun x : U₂ ↦ x.1 ∈ U₁))
              (fun x ↦ (π₂ x).toReal)).symm
        _ = ∑ a : U₁, (π₂ ⟨a.1, hU₁₂ a.2⟩).toReal :=
            (Fintype.sum_equiv e (fun a : U₁ ↦ (π₂ ⟨a.1, hU₁₂ a.2⟩).toReal)
              (fun x ↦ (π₂ x.1).toReal) (fun _ ↦ rfl)).symm
        _ = coreMass S pS U₁ hU₁S / coreMass S pS U₂ hU₂S := by
            dsimp only [π₂]
            simp_rw [toReal_coreCondPMF_apply]
            rw [← Finset.sum_div]
            rfl
    have htrue_ne : (π₂.map g) true ≠ 0 := by
      intro h0
      rw [h0, ENNReal.toReal_zero] at hmap_true
      exact (div_pos hP₁ hP₂).ne' hmap_true.symm
    let f₁ : U₁ → U₂ := fun a ↦ ⟨a.1, hU₁₂ a.2⟩
    have hf₁_inj : Function.Injective f₁ := fun a b h ↦ Subtype.ext (Subtype.mk.inj h)
    have hfib_eq : π₂.fiberCond g true htrue_ne = π₁.map f₁ := by
      ext x
      rw [← ENNReal.toReal_eq_toReal_iff' ((π₂.fiberCond g true htrue_ne).apply_ne_top x)
        ((π₁.map f₁).apply_ne_top x), PMF.fiberCond_apply, ENNReal.toReal_mul, ENNReal.toReal_inv,
        hmap_true]
      by_cases hx : x.1 ∈ U₁
      · have hmem : x ∈ g ⁻¹' {true} := by simp [g, hx]
        rw [Set.indicator_of_mem hmem, toReal_coreCondPMF_apply, PMF.map_apply, tsum_fintype,
          ENNReal.toReal_sum (fun a _ ↦ by split_ifs <;> simp [π₁.apply_ne_top a]),
          Finset.sum_eq_single (⟨x.1, hx⟩ : U₁)]
        · have heq : x = f₁ ⟨x.1, hx⟩ := Subtype.ext rfl
          rw [ite_eq_left heq, toReal_coreCondPMF_apply]
          field_simp [hP₁.ne', hP₂.ne']
        · intro a _ ha
          have hne : x ≠ f₁ a := fun h ↦ ha (Subtype.ext (Subtype.mk.inj h).symm)
          rw [ite_eq_right hne, ENNReal.toReal_zero]
        · intro hmem'
          exact False.elim (hmem' (Finset.mem_univ _))
      · have hnotMem : x ∉ g ⁻¹' {true} := by simp [g, hx]
        rw [Set.indicator_of_notMem hnotMem, ENNReal.toReal_zero, zero_mul, PMF.map_apply,
          tsum_fintype,
          ENNReal.toReal_sum (fun a _ ↦ by split_ifs <;> simp [π₁.apply_ne_top a])]
        symm
        refine Finset.sum_eq_zero fun a _ ↦ ?_
        have hne : x ≠ f₁ a := fun h ↦ hx (h ▸ a.2)
        rw [ite_eq_right hne, ENNReal.toReal_zero]
    have hgroup := pmfShannonEntropyReal_grouping π₂ g
    have hterm_true :
        (if ha : (π₂.map g) true ≠ 0 then
          ((π₂.map g) true).toReal * pmfShannonEntropyReal (π₂.fiberCond g true ha) else 0) =
        (coreMass S pS U₁ hU₁S / coreMass S pS U₂ hU₂S) * pmfShannonEntropyReal π₁ := by
      rw [dite_eq_left htrue_ne, hmap_true, hfib_eq,
        pmfShannonEntropyReal_map_of_injective π₁ hf₁_inj]
    have hterm_false_nn :
        0 ≤ (if ha : (π₂.map g) false ≠ 0 then
          ((π₂.map g) false).toReal * pmfShannonEntropyReal (π₂.fiberCond g false ha) else 0) := by
      split_ifs with hfalse
      · exact mul_nonneg ENNReal.toReal_nonneg (pmfShannonEntropyReal_nonneg _)
      · exact le_rfl
    have hsum_bool :
        (∑ b : Bool, if ha : (π₂.map g) b ≠ 0 then
          ((π₂.map g) b).toReal * pmfShannonEntropyReal (π₂.fiberCond g b ha) else 0) =
        (if ha : (π₂.map g) true ≠ 0 then
          ((π₂.map g) true).toReal * pmfShannonEntropyReal (π₂.fiberCond g true ha) else 0) +
        (if ha : (π₂.map g) false ≠ 0 then
          ((π₂.map g) false).toReal * pmfShannonEntropyReal (π₂.fiberCond g false ha) else 0) :=
      Fintype.sum_bool _
    have hle_ent :
        (coreMass S pS U₁ hU₁S / coreMass S pS U₂ hU₂S) * pmfShannonEntropyReal π₁ ≤
          pmfShannonEntropyReal π₂ := by
      have hmap_nn : 0 ≤ pmfShannonEntropyReal (π₂.map g) := pmfShannonEntropyReal_nonneg _
      linarith
    have hmul := mul_le_mul_of_nonneg_left hle_ent hP₂.le
    rwa [← mul_assoc, mul_div_cancel₀ _ hP₂.ne'] at hmul
  · rw [coreScaledEntropy, dite_eq_right hP₁]
    exact coreScaledEntropy_nonneg S pS U₂ hU₂S

end SubsetEntropyMonotonicity

section MonotonicityAndStabilization

variable {𝕊 : Type*} [DecidableEq 𝕊]

/-- **Depth monotonicity of zero-distortion rate**: under the zero-distortion representability
and disjointness conditions at depths $\delta_1 \le \delta_2$,
$R_{\mathrm{V2X}}(0, \delta_2) \le R_{\mathrm{V2X}}(0, \delta_1)$. -/
theorem depth_zero_distortion_rate_anti {T_step : Finset 𝕊 → Finset 𝕊}
    (hext : ∀ B, B ⊆ T_step B) (hmono : Monotone T_step) (S : Finset 𝕊) (pS : PMF S)
    (SHat : Finset 𝕊) {δ₁ δ₂ : ℕ} (hδ : δ₁ ≤ δ₂)
    (hP₁ : 0 < coreMass S pS (depthCore T_step S δ₁) (depthCore_subset T_step S δ₁))
    (hP₂ : 0 < coreMass S pS (depthCore T_step S δ₂) (depthCore_subset T_step S δ₂))
    (hrep₁ : ∀ a ∈ depthCore T_step S δ₁, (depthZeroDistortionSet T_step S SHat δ₁ a).Nonempty)
    (hdisj₁ : ∀ a₁ ∈ depthCore T_step S δ₁, ∀ a₂ ∈ depthCore T_step S δ₁, a₁ ≠ a₂ →
      Disjoint (depthZeroDistortionSet T_step S SHat δ₁ a₁)
        (depthZeroDistortionSet T_step S SHat δ₁ a₂))
    (hrep₂ : ∀ a ∈ depthCore T_step S δ₂, (depthZeroDistortionSet T_step S SHat δ₂ a).Nonempty)
    (hdisj₂ : ∀ a₁ ∈ depthCore T_step S δ₂, ∀ a₂ ∈ depthCore T_step S δ₂, a₁ ≠ a₂ →
      Disjoint (depthZeroDistortionSet T_step S SHat δ₂ a₁)
        (depthZeroDistortionSet T_step S SHat δ₂ a₂)) :
    depthRateDistortionBits T_step S pS SHat δ₂ 0 ≤
      depthRateDistortionBits T_step S pS SHat δ₁ 0 := by
  rw [depth_zero_distortion_rate hext hmono S pS SHat δ₂ hP₂ hrep₂ hdisj₂,
    depth_zero_distortion_rate hext hmono S pS SHat δ₁ hP₁ hrep₁ hdisj₁]
  have h1 : coreMass S pS (depthCore T_step S δ₁) (depthCore_subset T_step S δ₁) *
      pmfEntropyBase 2
        (coreCondPMF S pS (depthCore T_step S δ₁) (depthCore_subset T_step S δ₁) hP₁) =
      coreScaledEntropy S pS (depthCore T_step S δ₁) (depthCore_subset T_step S δ₁) := by
    rw [coreScaledEntropy, dite_eq_left hP₁]
  have h2 : coreMass S pS (depthCore T_step S δ₂) (depthCore_subset T_step S δ₂) *
      pmfEntropyBase 2
        (coreCondPMF S pS (depthCore T_step S δ₂) (depthCore_subset T_step S δ₂) hP₂) =
      coreScaledEntropy S pS (depthCore T_step S δ₂) (depthCore_subset T_step S δ₂) := by
    rw [coreScaledEntropy, dite_eq_left hP₂]
  rw [h1, h2]
  exact coreScaledEntropy_mono S pS (depthCore_anti hext S hδ) (depthCore_subset T_step S δ₁)

/-- **Zero-depth endpoint**: at $\delta = 0$ with $\mathcal{S} \subseteq \widehat{\mathcal{S}}$,
the zero-distortion rate equals the full source entropy $H(P_S)$ (in bits). -/
theorem depth_zero_distortion_rate_zero {T_step : Finset 𝕊 → Finset 𝕊}
    (hext : ∀ B, B ⊆ T_step B) (hmono : Monotone T_step) (S : Finset 𝕊) (pS : PMF S)
    (SHat : Finset 𝕊) (hSSHat : S ⊆ SHat) :
    depthRateDistortionBits T_step S pS SHat 0 0 = pmfEntropyBase 2 pS := by
  have hmass : coreMass S pS (depthCore T_step S 0) (depthCore_subset T_step S 0) = 1 := by
    rw [coreMass_def]
    have heq : (∑ a : depthCore T_step S 0,
        (pS ⟨a.1, depthCore_subset T_step S 0 a.2⟩).toReal) = ∑ s : S, (pS s).toReal := by
      let e : depthCore T_step S 0 ≃ S :=
        { toFun := fun a ↦ ⟨a.1, depthCore_subset T_step S 0 a.2⟩
          invFun := fun s ↦ ⟨s.1, (depthCore_zero T_step S).symm ▸ s.2⟩
          left_inv := fun _ ↦ Subtype.ext rfl
          right_inv := fun _ ↦ Subtype.ext rfl }
      exact Fintype.sum_equiv e _ _ (fun _ ↦ rfl)
    rw [heq, pS.sum_toReal_eq_one]
  have hP0 : 0 < coreMass S pS (depthCore T_step S 0) (depthCore_subset T_step S 0) := by
    linarith
  have hset : ∀ a ∈ depthCore T_step S 0,
      depthZeroDistortionSet T_step S SHat 0 a = {a} := by
    intro a ha
    have haS : a ∈ S := depthCore_subset T_step S 0 ha
    ext sHat
    rw [mem_depthZeroDistortionSet, depthClosureDistortion_zero_eq_ite T_step S haS sHat,
      Finset.mem_singleton]
    constructor
    · rintro ⟨_, hite⟩
      by_cases heq : a = sHat
      · exact heq.symm
      · rw [ite_eq_right heq] at hite
        norm_num at hite
    · rintro rfl
      exact ⟨hSSHat haS, by simp⟩
  have hrep : ∀ a ∈ depthCore T_step S 0, (depthZeroDistortionSet T_step S SHat 0 a).Nonempty :=
    fun a ha ↦ ⟨a, by rw [hset a ha]; exact Finset.mem_singleton_self a⟩
  have hdisj : ∀ a₁ ∈ depthCore T_step S 0, ∀ a₂ ∈ depthCore T_step S 0, a₁ ≠ a₂ →
      Disjoint (depthZeroDistortionSet T_step S SHat 0 a₁)
        (depthZeroDistortionSet T_step S SHat 0 a₂) := by
    intro a₁ ha₁ a₂ ha₂ hne
    rw [hset a₁ ha₁, hset a₂ ha₂]
    exact Finset.disjoint_singleton.2 hne
  rw [depth_zero_distortion_rate hext hmono S pS SHat 0 hP0 hrep hdisj, hmass, one_mul,
    pmfEntropyBase_def, pmfEntropyBase_def, Nat.cast_ofNat, ← pmfShannonEntropyReal_def,
    ← pmfShannonEntropyReal_def]
  congr 1
  let e : depthCore T_step S 0 ≃ S :=
    { toFun := fun a ↦ ⟨a.1, depthCore_subset T_step S 0 a.2⟩
      invFun := fun s ↦ ⟨s.1, (depthCore_zero T_step S).symm ▸ s.2⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl }
  have hmap : (coreCondPMF S pS (depthCore T_step S 0) (depthCore_subset T_step S 0) hP0).map e =
      pS := by
    ext s
    rw [← ENNReal.toReal_eq_toReal_iff'
      (((coreCondPMF S pS (depthCore T_step S 0)
        (depthCore_subset T_step S 0) hP0).map e).apply_ne_top s)
      (pS.apply_ne_top s), PMF.map_apply, tsum_fintype,
      ENNReal.toReal_sum (fun a _ ↦ by split_ifs <;> simp [PMF.apply_ne_top]),
      Finset.sum_eq_single (e.symm s)]
    · have heq : s = e (e.symm s) := (e.apply_symm_apply s).symm
      rw [ite_eq_left heq, toReal_coreCondPMF_apply, hmass, div_one]
      rfl
    · intro a _ ha
      have hne : s ≠ e a := fun h ↦ ha (e.injective (h.symm.trans (e.apply_symm_apply s).symm))
      rw [ite_eq_right hne, ENNReal.toReal_zero]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ _))
  calc pmfShannonEntropyReal
        (coreCondPMF S pS (depthCore T_step S 0) (depthCore_subset T_step S 0) hP0)
      = pmfShannonEntropyReal
          ((coreCondPMF S pS (depthCore T_step S 0) (depthCore_subset T_step S 0) hP0).map e) :=
        (pmfShannonEntropyReal_map_of_injective _ e.injective).symm
    _ = pmfShannonEntropyReal pS := by rw [hmap]

/-- **Stabilization at intrinsic derivation depth**: when `cn` is the union of iterates of an
extensive operator `T_step` and `irredundantCore cn S` satisfies order-robustness
$\mathrm{Atom}(\mathcal{S}) = \{s \in \mathcal{S} : s \notin \mathrm{Cn}_{\mathcal{E}}
(\mathcal{S} \setminus \{s\})\}$, there exists an intrinsic derivation depth $D_{\mathcal{S}}$
such that $A_\delta = \mathrm{Atom}(\mathcal{S})$ for all $\delta \ge D_{\mathcal{S}}$. -/
theorem depthCore_eq_irredundantCore_of_ge [LinearOrder 𝕊]
    (cn : ClosureOperator (Finset 𝕊)) {T_step : Finset 𝕊 → Finset 𝕊}
    (hext : ∀ B, B ⊆ T_step B)
    (hlim : ∀ (B : Finset 𝕊) (s : 𝕊), s ∈ cn B ↔ ∃ n : ℕ, s ∈ depthStepOp T_step n B)
    (S : Finset 𝕊)
    (hrob : irredundantCore cn S = S.filter (fun s ↦ s ∉ cn (S.erase s))) :
    ∃ D_S : ℕ, ∀ δ : ℕ, D_S ≤ δ → depthCore T_step S δ = irredundantCore cn S := by
  have hex_depth : ∀ s ∈ S \ irredundantCore cn S,
      ∃ n : ℕ, s ∈ depthStepOp T_step n (S.erase s) := by
    intro s hs
    rw [Finset.mem_sdiff, hrob, Finset.mem_filter, not_and_or, not_not] at hs
    rcases hs with ⟨hsS, hnot | hder⟩
    · exact False.elim (hnot hsS)
    · exact (hlim (S.erase s) s).1 hder
  let depthOf : 𝕊 → ℕ := fun s ↦
    if hs : s ∈ S \ irredundantCore cn S then Nat.find (hex_depth s hs) else 0
  refine ⟨(S \ irredundantCore cn S).sup depthOf, fun δ hδ ↦ ?_⟩
  ext s
  rw [mem_depthCore_iff, hrob, Finset.mem_filter]
  refine ⟨fun ⟨hsS, hnot⟩ ↦ ⟨hsS, fun hder ↦ ?_⟩, fun ⟨hsS, hnot⟩ ↦ ⟨hsS, fun hder ↦ ?_⟩⟩
  · have hs_sdiff : s ∈ S \ irredundantCore cn S := by
      rw [Finset.mem_sdiff, hrob, Finset.mem_filter]
      exact ⟨hsS, fun h ↦ h.2 hder⟩
    have hle_sup : depthOf s ≤ (S \ irredundantCore cn S).sup depthOf :=
      Finset.le_sup (f := depthOf) hs_sdiff
    have hspec : s ∈ depthStepOp T_step (depthOf s) (S.erase s) := by
      dsimp only [depthOf]
      rw [dite_eq_left hs_sdiff]
      exact Nat.find_spec (hex_depth s hs_sdiff)
    exact hnot (depthStepOp_mono_depth hext (hle_sup.trans hδ) (S.erase s) hspec)
  · exact hnot ((hlim (S.erase s) s).2 ⟨δ, hder⟩)

/-- **Heterogeneous-receiver zero-distortion rate**: for any restricted receiver vocabulary
$V \subseteq \mathrm{Cn}_{\mathcal{E}}(\mathcal{S})$, under $P_A > 0$, nonemptiness of
$\mathcal{R}_0^{(V)}(a)$ for every $a \in A$, and pairwise disjointness of
$\mathcal{R}_0^{(V)}(a)$ on $A$, $R_{\mathrm{V2X}}^{(V)}(0) = P_A H(\pi_A)$. -/
theorem restricted_vocab_zero_distortion_rate (cn : ClosureOperator (Finset 𝕊))
    (S : Finset 𝕊) (pS : PMF S) (A : Finset 𝕊) (hAS : A ⊆ S) (hcnA : cn A = cn S)
    (V : Finset 𝕊) (hV : V ⊆ cn S) (hPA : 0 < coreMass S pS A hAS)
    (hrep : ∀ a ∈ A, (zeroDistortionSet cn S V a).Nonempty)
    (hdisj : ∀ a₁ ∈ A, ∀ a₂ ∈ A, a₁ ≠ a₂ →
      Disjoint (zeroDistortionSet cn S V a₁) (zeroDistortionSet cn S V a₂)) :
    v2xRateDistortionBits cn S pS V 0 =
      coreMass S pS A hAS * pmfEntropyBase 2 (coreCondPMF S pS A hAS hPA) :=
  core_only_zero_distortion_rate cn S pS A hAS hcnA V hV hPA hrep hdisj

omit [DecidableEq 𝕊] in
/-- Running best-iterate envelope $\max_{0 \le t \le \delta} f(t)$ over bounded depth $\delta$. -/
def bestIterateEnvelope (f : ℕ → ℝ) (δ : ℕ) : ℝ :=
  (Finset.range (δ + 1)).sup' Finset.nonempty_range_add_one f

omit [DecidableEq 𝕊] in
/-- Choosing the best iterate $t \le \delta$ produces a non-decreasing performance envelope in
$\delta$. -/
theorem bestIterateEnvelope_mono (f : ℕ → ℝ) : Monotone (bestIterateEnvelope f) := by
  intro δ₁ δ₂ hδ
  rw [bestIterateEnvelope, bestIterateEnvelope]
  exact Finset.sup'_mono f (Finset.range_mono (Nat.succ_le_succ hδ)) _

end MonotonicityAndStabilization

end Papers.arxiv_2609_34353

end
