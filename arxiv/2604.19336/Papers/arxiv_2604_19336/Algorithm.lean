module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harekrushna Sahu, Pratik Jawanpuria, Pranay
   Sharma, "FedSEA: Achieving Benefit of Parallelization in Federated Online Learning",
   arXiv:2604.19336 (v1), https://arxiv.org/abs/2604.19336v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.Process.Filtration
public import Mathlib.Probability.ProductMeasure

public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import TauCeti.Probability.Independence.DisjointBlocks

import Mathlib.Analysis.Convex.Function
import TauCeti.Probability.Independence.InfinitePi

/-!
# FedSEA Algorithm, SEA Problem Definitions, and Trajectory Construction

Formalizes the Online Federated Learning with a Stochastically Extended Adversary (OFL-SEA)
problem setup, the `FedSEA` (Federated Averaging for Online Learning) algorithm, virtual global
iterates, consensus error, spatial and temporal heterogeneity metrics, expected cumulative regret,
and the canonical infinite-product probability space realizing any sequence of client data
distributions.

## Main declarations

* `Papers.arxiv_2604_19336.fedSeaClientIter`, `Papers.arxiv_2604_19336.fedSeaVirtualIter`:
  client iterates $x_{t,m}$ and virtual average iterates $x_t = \frac{1}{M}\sum_{m=1}^M x_{t,m}$
  of the unprojected `FedSEA` algorithm with synchronization period $\tau \ge 1$.
* `Papers.arxiv_2604_19336.consensusError`: consensus error
  $V_t = \frac{1}{M}\sum_{m=1}^M \|x_{t,m} - x_t\|^2$, with synchronization-step vanishing
  (`consensusError_succ_of_mod_eq_zero`) and block-window telescoping
  (`fedSeaClientIter_sub_virtualIter_eq_sum`).
* `Papers.arxiv_2604_19336.expectedLocalLoss`, `Papers.arxiv_2604_19336.expectedLocalGrad`,
  `Papers.arxiv_2604_19336.expectedGlobalLoss`, `Papers.arxiv_2604_19336.expectedGlobalGrad`,
  `Papers.arxiv_2604_19336.expectedRegret`: expected local/global losses, gradients, and
  cumulative network regret $\mathbb{E}[R_T]$.
* `Papers.arxiv_2604_19336.spatialHeterogeneitySq`,
  `Papers.arxiv_2604_19336.temporalHeterogeneitySq`,
  `Papers.arxiv_2604_19336.avgSpatialHeterogeneitySq`,
  `Papers.arxiv_2604_19336.avgTemporalHeterogeneitySq`,
  `Papers.arxiv_2604_19336.avgGradVarianceSq`,
  `Papers.arxiv_2604_19336.maxSpatialHeterogeneitySq`,
  `Papers.arxiv_2604_19336.maxTemporalHeterogeneitySq`,
  `Papers.arxiv_2604_19336.maxGradVarianceSq`: spatial heterogeneity $\zeta_t^2$, temporal
  heterogeneity $K_t^2$, time-averaged and worst-case heterogeneity and variance quantities.
* `Papers.arxiv_2604_19336.seaProductMeasure`, `Papers.arxiv_2604_19336.seaFiltration`:
  canonical infinite-product probability measure and natural filtration realizing arbitrary
  client data distributions $\{D_{t,m}\}_{t,m}$ with roundwise independence from history and
  cross-client independence.

## Source correspondence

Corresponds to Sections 2 and 3.1 (Equations `(1)`–`(8)` and Algorithm 1 `\label{O_FedAvg}`) and
Section 4 (Equations `(12)`–`(13)`) of `main.tex`
(`arXiv:2604.19336v1`).

## Formalization Notes

None in this module; see `README.md#formalization-notes` for compiled-paper errata.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2604_19336

section FedSeaDynamics

section Iterates

variable {E Ω Ξ : Type*} [NormedAddCommGroup E] [Module ℝ E]

/-- Client iterates `x_{t, m}` of the unprojected `FedSEA` algorithm (0-indexed round `t : ℕ`,
client `m : Fin M`), initialized at `x₁` and synchronized whenever `t % τ = 0`. -/
def fedSeaClientIter {M : ℕ} (gradF : E → Ξ → E) (η : ℕ → ℝ) (τ : ℕ) (x₁ : E)
    (ξ : ℕ → Fin M → Ω → Ξ) : ℕ → Fin M → Ω → E
  | 0 => fun _ _ ↦ x₁
  | t + 1 => fun m ω ↦
      if t % τ = 0 then
        (M : ℝ)⁻¹ • ∑ j : Fin M,
          (fedSeaClientIter gradF η τ x₁ ξ t j ω -
            η t • gradF (fedSeaClientIter gradF η τ x₁ ξ t j ω) (ξ t j ω))
      else
        fedSeaClientIter gradF η τ x₁ ξ t m ω -
          η t • gradF (fedSeaClientIter gradF η τ x₁ ξ t m ω) (ξ t m ω)

@[simp]
theorem fedSeaClientIter_zero {M : ℕ} (gradF : E → Ξ → E) (η : ℕ → ℝ) (τ : ℕ) (x₁ : E)
    (ξ : ℕ → Fin M → Ω → Ξ) (m : Fin M) (ω : Ω) :
    fedSeaClientIter gradF η τ x₁ ξ 0 m ω = x₁ := rfl

theorem fedSeaClientIter_succ {M : ℕ} (gradF : E → Ξ → E) (η : ℕ → ℝ) (τ : ℕ) (x₁ : E)
    (ξ : ℕ → Fin M → Ω → Ξ) (t : ℕ) (m : Fin M) (ω : Ω) :
    fedSeaClientIter gradF η τ x₁ ξ (t + 1) m ω =
      if t % τ = 0 then
        (M : ℝ)⁻¹ • ∑ j : Fin M,
          (fedSeaClientIter gradF η τ x₁ ξ t j ω -
            η t • gradF (fedSeaClientIter gradF η τ x₁ ξ t j ω) (ξ t j ω))
      else
        fedSeaClientIter gradF η τ x₁ ξ t m ω -
          η t • gradF (fedSeaClientIter gradF η τ x₁ ξ t m ω) (ξ t m ω) := rfl

/-- Virtual global average iterate `x_t = (1 / M) ∑_{m=1}^M x_{t, m}` at round `t`. -/
def fedSeaVirtualIter {E Ω : Type*} [AddCommMonoid E] [SMul ℝ E] {M : ℕ}
    (x : ℕ → Fin M → Ω → E) (t : ℕ) (ω : Ω) : E :=
  (M : ℝ)⁻¹ • ∑ m : Fin M, x t m ω

theorem fedSeaVirtualIter_def {E Ω : Type*} [AddCommMonoid E] [SMul ℝ E] {M : ℕ}
    (x : ℕ → Fin M → Ω → E) (t : ℕ) (ω : Ω) :
    fedSeaVirtualIter x t ω = (M : ℝ)⁻¹ • ∑ m : Fin M, x t m ω := rfl

@[simp]
theorem fedSeaVirtualIter_client_zero {M : ℕ} [NeZero M] (gradF : E → Ξ → E) (η : ℕ → ℝ)
    (τ : ℕ) (x₁ : E) (ξ : ℕ → Fin M → Ω → Ξ) (ω : Ω) :
    fedSeaVirtualIter (fedSeaClientIter gradF η τ x₁ ξ) 0 ω = x₁ := by
  have hM : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  simp only [fedSeaVirtualIter, fedSeaClientIter_zero, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hM, one_smul]

/-- Virtual global average recursion: independent of synchronization,
`x_{t+1} = x_t - (η_t / M) • ∑_m ∇f(x_{t,m}, ξ_{t,m})`. -/
theorem fedSeaVirtualIter_succ {M : ℕ} [NeZero M] (gradF : E → Ξ → E) (η : ℕ → ℝ)
    (τ : ℕ) (x₁ : E) (ξ : ℕ → Fin M → Ω → Ξ) (t : ℕ) (ω : Ω) :
    fedSeaVirtualIter (fedSeaClientIter gradF η τ x₁ ξ) (t + 1) ω =
      fedSeaVirtualIter (fedSeaClientIter gradF η τ x₁ ξ) t ω -
        (η t / M) • ∑ m : Fin M,
          gradF (fedSeaClientIter gradF η τ x₁ ξ t m ω) (ξ t m ω) := by
  have hM : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  by_cases hmod : t % τ = 0
  · simp only [fedSeaVirtualIter, fedSeaClientIter_succ, hmod, ↓reduceIte,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hM, one_smul]
    simp only [Finset.sum_sub_distrib, smul_sub, ← Finset.smul_sum, ← mul_smul,
      div_eq_mul_inv, mul_comm (η t)]
  · simp only [fedSeaVirtualIter, fedSeaClientIter_succ, hmod, ↓reduceIte,
      Finset.sum_sub_distrib, smul_sub, ← Finset.smul_sum, ← mul_smul,
      div_eq_mul_inv, mul_comm (η t)]

/-- At every synchronization step `t % τ = 0`, all client models equal the virtual average at
round `t + 1`. -/
theorem fedSeaClientIter_eq_virtualIter_of_mod_eq_zero {M : ℕ} [NeZero M]
    (gradF : E → Ξ → E) (η : ℕ → ℝ) (τ : ℕ) (x₁ : E) (ξ : ℕ → Fin M → Ω → Ξ)
    {t : ℕ} (hmod : t % τ = 0) (m : Fin M) (ω : Ω) :
    fedSeaClientIter gradF η τ x₁ ξ (t + 1) m ω =
      fedSeaVirtualIter (fedSeaClientIter gradF η τ x₁ ξ) (t + 1) ω := by
  have hM : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  simp only [fedSeaVirtualIter, fedSeaClientIter_succ, hmod, ↓reduceIte,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hM, one_smul]

/-- Between synchronization steps (`t % τ ≠ 0`), the client-to-virtual deviation evolves by
`x_{t+1, m} - x_{t+1} = (x_{t, m} - x_t) + η_t • ((1 / M) ∑_j g_{t,j} - g_{t,m})`. -/
theorem fedSeaClientIter_sub_virtualIter_succ_of_mod_ne_zero {M : ℕ} [NeZero M]
    (gradF : E → Ξ → E) (η : ℕ → ℝ) (τ : ℕ) (x₁ : E) (ξ : ℕ → Fin M → Ω → Ξ)
    {t : ℕ} (hmod : t % τ ≠ 0) (m : Fin M) (ω : Ω) :
    fedSeaClientIter gradF η τ x₁ ξ (t + 1) m ω -
        fedSeaVirtualIter (fedSeaClientIter gradF η τ x₁ ξ) (t + 1) ω =
      (fedSeaClientIter gradF η τ x₁ ξ t m ω -
        fedSeaVirtualIter (fedSeaClientIter gradF η τ x₁ ξ) t ω) +
        η t • ((M : ℝ)⁻¹ • ∑ j : Fin M,
          gradF (fedSeaClientIter gradF η τ x₁ ξ t j ω) (ξ t j ω) -
          gradF (fedSeaClientIter gradF η τ x₁ ξ t m ω) (ξ t m ω)) := by
  simp only [fedSeaClientIter_succ, hmod, ↓reduceIte, fedSeaVirtualIter_succ]
  simp only [div_eq_mul_inv, mul_comm (η t) (M : ℝ)⁻¹, mul_smul]
  module

end Iterates

section Consensus

variable {E Ω Ξ : Type*} [NormedAddCommGroup E]

/-- Consensus error `V_t = (1 / M) ∑_{m=1}^M ‖x_{t,m} - x_t‖ ^ 2`. -/
def consensusError {M : ℕ} (x : ℕ → Fin M → Ω → E) (xBar : ℕ → Ω → E)
    (t : ℕ) (ω : Ω) : ℝ :=
  (M : ℝ)⁻¹ * ∑ m : Fin M, ‖x t m ω - xBar t ω‖ ^ 2

theorem consensusError_def {M : ℕ} (x : ℕ → Fin M → Ω → E) (xBar : ℕ → Ω → E)
    (t : ℕ) (ω : Ω) :
    consensusError x xBar t ω = (M : ℝ)⁻¹ * ∑ m : Fin M, ‖x t m ω - xBar t ω‖ ^ 2 := rfl

theorem consensusError_nonneg {M : ℕ} (x : ℕ → Fin M → Ω → E) (xBar : ℕ → Ω → E)
    (t : ℕ) (ω : Ω) : 0 ≤ consensusError x xBar t ω :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg M)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

@[simp]
theorem consensusError_client_zero {M : ℕ} [NeZero M] [Module ℝ E]
    (gradF : E → Ξ → E) (η : ℕ → ℝ) (τ : ℕ) (x₁ : E) (ξ : ℕ → Fin M → Ω → Ξ) (ω : Ω) :
    consensusError (fedSeaClientIter gradF η τ x₁ ξ)
      (fedSeaVirtualIter (fedSeaClientIter gradF η τ x₁ ξ)) 0 ω = 0 := by
  simp [consensusError]

@[simp]
theorem consensusError_succ_of_mod_eq_zero {M : ℕ} [NeZero M] [Module ℝ E]
    (gradF : E → Ξ → E) (η : ℕ → ℝ) (τ : ℕ) (x₁ : E) (ξ : ℕ → Fin M → Ω → Ξ)
    {t : ℕ} (hmod : t % τ = 0) (ω : Ω) :
    consensusError (fedSeaClientIter gradF η τ x₁ ξ)
      (fedSeaVirtualIter (fedSeaClientIter gradF η τ x₁ ξ)) (t + 1) ω = 0 := by
  simp [consensusError, fedSeaClientIter_eq_virtualIter_of_mod_eq_zero gradF η τ x₁ ξ hmod]

end Consensus

section SyncWindow

/-- Predicate characterizing whether step `i` lies in the active unsynchronized window
contributing to client drift at round `t`. -/
def inSyncWindow (τ i t : ℕ) : Prop :=
  1 ≤ t ∧ (t - 1) % τ ≠ 0 ∧ (t - 1) / τ * τ + 1 ≤ i ∧ i < t

theorem inSyncWindow_def (τ i t : ℕ) :
    inSyncWindow τ i t =
      (1 ≤ t ∧ (t - 1) % τ ≠ 0 ∧ (t - 1) / τ * τ + 1 ≤ i ∧ i < t) := rfl

instance instDecidableInSyncWindow (τ i t : ℕ) : Decidable (inSyncWindow τ i t) :=
  inferInstanceAs (Decidable (1 ≤ t ∧ (t - 1) % τ ≠ 0 ∧ (t - 1) / τ * τ + 1 ≤ i ∧ i < t))

private lemma inSyncWindow_succ_iff {τ i t : ℕ} (hmod : t % τ ≠ 0) :
    inSyncWindow τ i (t + 1) ↔ inSyncWindow τ i t ∨ i = t := by
  have ht0 : t ≠ 0 := by rintro rfl; exact hmod (Nat.zero_mod τ)
  have hndvd : ¬ τ ∣ ((t - 1) + 1) := by
    rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr ht0), Nat.dvd_iff_mod_eq_zero]
    exact hmod
  have hdiv_eq : t / τ = (t - 1) / τ := by
    conv_lhs => rw [← Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr ht0)]
    exact Nat.succ_div_of_not_dvd hndvd
  have hdm : (t - 1) / τ * τ + (t - 1) % τ = t - 1 := by
    rw [mul_comm]; exact Nat.div_add_mod (t - 1) τ
  have h1 : 1 ≤ t := Nat.one_le_iff_ne_zero.mpr ht0
  unfold inSyncWindow
  by_cases hp : (t - 1) % τ = 0
  · have hdm0 : (t - 1) / τ * τ = t - 1 := by omega
    rw [Nat.add_sub_cancel t 1, hdiv_eq, hdm0]
    constructor
    · rintro ⟨_, _, hle, _⟩
      exact Or.inr (by omega)
    · rintro (⟨_, hp', _⟩ | rfl)
      · exact False.elim (hp' hp)
      · exact ⟨Nat.succ_pos _, hmod, by omega, Nat.lt_succ_self _⟩
  · rw [Nat.add_sub_cancel t 1, hdiv_eq]
    constructor
    · rintro ⟨_, _, hle, hlt⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | rfl
      · exact Or.inl ⟨h1, hp, hle, hlt'⟩
      · exact Or.inr rfl
    · rintro (⟨_, _, hle, hlt⟩ | rfl)
      · exact ⟨Nat.succ_pos _, hmod, hle, Nat.lt_succ_of_lt hlt⟩
      · exact ⟨Nat.succ_pos _, hmod, by omega, Nat.lt_succ_self _⟩

/-- Exact block-window telescoping representation of client-to-virtual deviation: for any `t < T`,
`x_{t,m} - x_t = ∑_{i < T, inSyncWindow τ i t} η_i • ((1/M) ∑_j g_{i,j} - g_{i,m})`. -/
theorem fedSeaClientIter_sub_virtualIter_eq_sum {E Ω Ξ : Type*} [NormedAddCommGroup E] [Module ℝ E]
    {M : ℕ} [NeZero M] (gradF : E → Ξ → E) (η : ℕ → ℝ) (τ : ℕ) (x₁ : E)
    (ξ : ℕ → Fin M → Ω → Ξ) {T t : ℕ} (ht : t < T) (m : Fin M) (ω : Ω) :
    fedSeaClientIter gradF η τ x₁ ξ t m ω -
        fedSeaVirtualIter (fedSeaClientIter gradF η τ x₁ ξ) t ω =
      ∑ i ∈ (Finset.range T).filter (fun i ↦ inSyncWindow τ i t),
        η i • ((M : ℝ)⁻¹ • ∑ j : Fin M,
          gradF (fedSeaClientIter gradF η τ x₁ ξ i j ω) (ξ i j ω) -
          gradF (fedSeaClientIter gradF η τ x₁ ξ i m ω) (ξ i m ω)) := by
  induction t with
  | zero =>
    simp [inSyncWindow]
  | succ t ih =>
    have ht' : t < T := Nat.lt_of_succ_lt ht
    by_cases hmod : t % τ = 0
    · rw [fedSeaClientIter_eq_virtualIter_of_mod_eq_zero gradF η τ x₁ ξ hmod m ω, sub_self]
      have hempty : (Finset.range T).filter (fun i ↦ inSyncWindow τ i (t + 1)) = ∅ := by
        ext i
        simp [inSyncWindow, hmod]
      rw [hempty, Finset.sum_empty]
    · rw [fedSeaClientIter_sub_virtualIter_succ_of_mod_ne_zero gradF η τ x₁ ξ hmod m ω, ih ht']
      have hset : (Finset.range T).filter (fun i ↦ inSyncWindow τ i (t + 1)) =
          insert t ((Finset.range T).filter (fun i ↦ inSyncWindow τ i t)) := by
        ext i
        rw [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_filter,
          Finset.mem_range, inSyncWindow_succ_iff hmod, and_or_left, or_comm,
          and_iff_right_of_imp fun h ↦ h ▸ ht']
      have ht_not_mem : t ∉ (Finset.range T).filter (fun i ↦ inSyncWindow τ i t) := by
        simp [inSyncWindow]
      rw [hset, Finset.sum_insert ht_not_mem, add_comm]

private lemma div_eq_of_mul_le_lt {n q τ : ℕ} (hτ : 0 < τ) (h1 : q * τ ≤ n)
    (h2 : n < (q + 1) * τ) : n / τ = q := by
  obtain ⟨r, rfl⟩ : ∃ r, n = q * τ + r := ⟨n - q * τ, (Nat.add_sub_cancel' h1).symm⟩
  have hr : r < τ := by
    have hq1 : (q + 1) * τ = q * τ + τ := Nat.add_one_mul q τ
    omega
  rw [Nat.mul_comm q τ, Nat.mul_add_div hτ, Nat.div_eq_of_lt hr, add_zero]

/-- Each step `i` belongs to `inSyncWindow τ i t` for at most `τ - 1` rounds `t < T` when
`1 ≤ τ`. -/
theorem card_filter_inSyncWindow_le (τ i T : ℕ) (hτ : 1 ≤ τ) :
    ((Finset.range T).filter (fun t ↦ inSyncWindow τ i t)).card ≤ τ - 1 := by
  by_cases hi : i = 0
  · subst hi
    have hempty : (Finset.range T).filter (fun t ↦ inSyncWindow τ 0 t) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro t _
      simp only [inSyncWindow]
      rintro ⟨_, _, hle, _⟩
      exact Nat.not_succ_le_zero _ hle
    simp [hempty]
  · set q := (i - 1) / τ
    have hsub : (Finset.range T).filter (fun t ↦ inSyncWindow τ i t) ⊆
        Finset.Ico (q * τ + 2) ((q + 1) * τ + 1) := by
      intro t ht
      rw [Finset.mem_filter, Finset.mem_range] at ht
      rcases ht with ⟨_, ht1, hmod, hle, hlt⟩
      set d := (t - 1) / τ
      have hdm1 : d * τ + (t - 1) % τ = t - 1 := by
        rw [mul_comm]
        exact Nat.div_add_mod (t - 1) τ
      have hlt1 : (t - 1) % τ < τ := Nat.mod_lt (t - 1) hτ
      have hpos1 : 0 < (t - 1) % τ := Nat.pos_of_ne_zero hmod
      have hq_eq : d = q := by
        refine (div_eq_of_mul_le_lt hτ (by omega) ?_).symm
        rw [Nat.add_one_mul]
        omega
      rw [hq_eq] at hdm1
      simp only [Finset.mem_Ico]
      rw [Nat.add_one_mul]
      omega
    calc ((Finset.range T).filter (fun t ↦ inSyncWindow τ i t)).card
        ≤ (Finset.Ico (q * τ + 2) ((q + 1) * τ + 1)).card := Finset.card_le_card hsub
      _ = (q + 1) * τ + 1 - (q * τ + 2) := Nat.card_Ico _ _
      _ ≤ τ - 1 := by
        rw [Nat.add_one_mul]
        omega

/-- Convexity preserves membership of the virtual global average iterate `x_t ∈ X`. -/
theorem fedSeaVirtualIter_mem_of_mem {E Ω : Type*} [AddCommGroup E] [Module ℝ E]
    {M : ℕ} [NeZero M] {X : Set E} (hX : Convex ℝ X)
    {x : ℕ → Fin M → Ω → E} {t : ℕ} {ω : Ω} (hx : ∀ m : Fin M, x t m ω ∈ X) :
    fedSeaVirtualIter x t ω ∈ X := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  have hw0 : ∀ m ∈ (Finset.univ : Finset (Fin M)), (0 : ℝ) ≤ (M : ℝ)⁻¹ :=
    fun _ _ ↦ inv_nonneg.mpr hM_pos.le
  have hw1 : ∑ _m ∈ (Finset.univ : Finset (Fin M)), (M : ℝ)⁻¹ = 1 := by
    simp [Finset.sum_const, nsmul_eq_mul]
  have hcm := hX.centerMass_mem (fun m _ ↦ hw0 m (Finset.mem_univ m))
    (by rw [hw1]; exact zero_lt_one) (fun m _ ↦ hx m)
  rw [Finset.centerMass_eq_of_sum_1 _ _ hw1, ← Finset.smul_sum] at hcm
  exact hcm

end SyncWindow

end FedSeaDynamics

section SeaObjectivesAndMetrics

section ExpectationOperators

/-- Expected local loss `f_{t,m}(x) = ∫ ξ, f x ξ ∂D_{t,m}`. -/
def expectedLocalLoss {E Ξ : Type*} [MeasurableSpace Ξ] (f : E → Ξ → ℝ) (D : Measure Ξ)
    (x : E) : ℝ :=
  ∫ ξ, f x ξ ∂D

/-- Defining formula for `Papers.arxiv_2604_19336.expectedLocalLoss`. -/
theorem expectedLocalLoss_def {E Ξ : Type*} [MeasurableSpace Ξ] (f : E → Ξ → ℝ) (D : Measure Ξ)
    (x : E) : expectedLocalLoss f D x = ∫ ξ, f x ξ ∂D := rfl

/-- Expected local gradient `∇f_{t,m}(x) = ∫ ξ, ∇f(x, ξ) ∂D_{t,m}`. -/
def expectedLocalGrad {E Ξ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace Ξ] (gradF : E → Ξ → E) (D : Measure Ξ) (x : E) : E :=
  ∫ ξ, gradF x ξ ∂D

/-- Defining formula for `Papers.arxiv_2604_19336.expectedLocalGrad`. -/
theorem expectedLocalGrad_def {E Ξ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace Ξ] (gradF : E → Ξ → E) (D : Measure Ξ) (x : E) :
    expectedLocalGrad gradF D x = ∫ ξ, gradF x ξ ∂D := rfl

/-- Expected global loss `f_t(x) = (1 / M) ∑_{m=1}^M f_{t,m}(x)`. -/
def expectedGlobalLoss {E : Type*} {M : ℕ} (fLocal : Fin M → E → ℝ) (x : E) : ℝ :=
  (M : ℝ)⁻¹ * ∑ m : Fin M, fLocal m x

/-- Expected global gradient `∇f_t(x) = (1 / M) ∑_{m=1}^M ∇f_{t,m}(x)`. -/
def expectedGlobalGrad {E : Type*} [AddCommMonoid E] [SMul ℝ E] {M : ℕ}
    (gradLocal : Fin M → E → E) (x : E) : E :=
  (M : ℝ)⁻¹ • ∑ m : Fin M, gradLocal m x

theorem expectedGlobalLoss_def {E : Type*} {M : ℕ} (fLocal : Fin M → E → ℝ) (x : E) :
    expectedGlobalLoss fLocal x = (M : ℝ)⁻¹ * ∑ m : Fin M, fLocal m x := rfl

theorem expectedGlobalGrad_def {E : Type*} [AddCommMonoid E] [SMul ℝ E] {M : ℕ}
    (gradLocal : Fin M → E → E) (x : E) :
    expectedGlobalGrad gradLocal x = (M : ℝ)⁻¹ • ∑ m : Fin M, gradLocal m x := rfl

/-- Expected cumulative network regret over horizon `T` against competitor `xStar`:
`E[R_T] = (1 / M) ∑_{t < T} ∑_{m=1}^M (E[f_t(x_{t,m})] - f_t(x^*))`. -/
def expectedRegret {E Ω : Type*} {M : ℕ} [MeasurableSpace Ω] (P : Measure Ω)
    (fGlobal : ℕ → E → ℝ) (x : ℕ → Fin M → Ω → E) (xStar : E) (T : ℕ) : ℝ :=
  (M : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∑ m : Fin M,
    (∫ ω, fGlobal t (x t m ω) ∂P - fGlobal t xStar)

theorem expectedRegret_def {E Ω : Type*} {M : ℕ} [MeasurableSpace Ω] (P : Measure Ω)
    (fGlobal : ℕ → E → ℝ) (x : ℕ → Fin M → Ω → E) (xStar : E) (T : ℕ) :
    expectedRegret P fGlobal x xStar T =
      (M : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∑ m : Fin M,
        (∫ ω, fGlobal t (x t m ω) ∂P - fGlobal t xStar) := rfl

end ExpectationOperators

section ConvexityAndSmoothness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- If each local loss `fLocal m` is convex on `s`, then `expectedGlobalLoss fLocal` is convex
on `s`. -/
theorem convexOn_expectedGlobalLoss {M : ℕ} [NeZero M] {fLocal : Fin M → E → ℝ} {s : Set E}
    (hf : ∀ m : Fin M, ConvexOn ℝ s (fLocal m)) :
    ConvexOn ℝ s (expectedGlobalLoss fLocal) := by
  refine ⟨(hf 0).1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [expectedGlobalLoss, smul_eq_mul]
  have hsum : ∑ m : Fin M, fLocal m (a • x + b • y) ≤
      ∑ m : Fin M, (a * fLocal m x + b * fLocal m y) :=
    Finset.sum_le_sum fun m _ ↦ by
      simpa only [smul_eq_mul] using (hf m).2 hx hy ha hb hab
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hinv : (0 : ℝ) ≤ (M : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg M)
  calc (M : ℝ)⁻¹ * ∑ m : Fin M, fLocal m (a • x + b • y)
      ≤ (M : ℝ)⁻¹ * (a * ∑ m : Fin M, fLocal m x + b * ∑ m : Fin M, fLocal m y) :=
        mul_le_mul_of_nonneg_left hsum hinv
    _ = a * ((M : ℝ)⁻¹ * ∑ m : Fin M, fLocal m x) +
          b * ((M : ℝ)⁻¹ * ∑ m : Fin M, fLocal m y) := by ring

/-- If each local loss `fLocal m` is `μ`-strongly convex on `s`, then `expectedGlobalLoss fLocal`
is `μ`-strongly convex on `s`. -/
theorem strongConvexOn_expectedGlobalLoss {M : ℕ} [NeZero M] {μ : ℝ} {fLocal : Fin M → E → ℝ}
    {s : Set E} (hf : ∀ m : Fin M, StrongConvexOn s μ (fLocal m)) :
    StrongConvexOn s μ (expectedGlobalLoss fLocal) := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  refine ⟨(hf 0).1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [expectedGlobalLoss, smul_eq_mul]
  have hsum : ∑ m : Fin M, fLocal m (a • x + b • y) ≤
      ∑ m : Fin M, (a * fLocal m x + b * fLocal m y - a * b * (μ / 2 * ‖x - y‖ ^ 2)) :=
    Finset.sum_le_sum fun m _ ↦ by
      simpa only [smul_eq_mul] using (hf m).2 hx hy ha hb hab
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hle : (M : ℝ)⁻¹ * ∑ m : Fin M, fLocal m (a • x + b • y) ≤
      (M : ℝ)⁻¹ * (a * ∑ m : Fin M, fLocal m x + b * ∑ m : Fin M, fLocal m y -
        M * (a * b * (μ / 2 * ‖x - y‖ ^ 2))) := by
    convert mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hM_pos.le) using 2
    ring
  have hM : (M : ℝ) ≠ 0 := hM_pos.ne'
  calc (M : ℝ)⁻¹ * ∑ m : Fin M, fLocal m (a • x + b • y)
      ≤ (M : ℝ)⁻¹ * (a * ∑ m : Fin M, fLocal m x + b * ∑ m : Fin M, fLocal m y -
          M * (a * b * (μ / 2 * ‖x - y‖ ^ 2))) := hle
    _ = a * ((M : ℝ)⁻¹ * ∑ m : Fin M, fLocal m x) +
          b * ((M : ℝ)⁻¹ * ∑ m : Fin M, fLocal m y) - a * b * (μ / 2 * ‖x - y‖ ^ 2) := by
        field_simp [hM]

/-- If each local pair `(fLocal m, gradLocal m)` is `L`-smooth, then
`(expectedGlobalLoss fLocal, expectedGlobalGrad gradLocal)` is `L`-smooth. -/
theorem hasLipschitzGrad_expectedGlobalLoss {M : ℕ} [NeZero M] {L : ℝ}
    {fLocal : Fin M → E → ℝ} {gradLocal : Fin M → E → E}
    (hf : ∀ m : Fin M, TauCeti.HasLipschitzGrad L (fLocal m) (gradLocal m)) :
    TauCeti.HasLipschitzGrad L (expectedGlobalLoss fLocal) (expectedGlobalGrad gradLocal) := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  refine ⟨(hf 0).nonneg, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hfd : HasFDerivAt (fun z ↦ (M : ℝ)⁻¹ * ∑ m : Fin M, fLocal m z)
        ((M : ℝ)⁻¹ • ∑ m : Fin M, innerSL ℝ (gradLocal m x)) x :=
      (HasFDerivAt.fun_sum fun m _ ↦ (hf m).hasFDerivAt x).const_mul (M : ℝ)⁻¹
    refine hfd.congr_fderiv ?_
    ext v
    simp [expectedGlobalGrad, Finset.mul_sum]
  · simp only [expectedGlobalGrad, ← smul_sub, norm_smul, Real.norm_of_nonneg
      (inv_nonneg.mpr hM_pos.le), ← Finset.sum_sub_distrib]
    calc (M : ℝ)⁻¹ * ‖∑ m : Fin M, (gradLocal m x - gradLocal m y)‖
        ≤ (M : ℝ)⁻¹ * ∑ m : Fin M, ‖gradLocal m x - gradLocal m y‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hM_pos.le)
      _ ≤ (M : ℝ)⁻¹ * ∑ _m : Fin M, L * ‖x - y‖ :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ ↦ (hf m).lipschitz x y)
            (inv_nonneg.mpr hM_pos.le)
      _ = L * ‖x - y‖ := by
          simp [Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hM_pos.ne']

end ConvexityAndSmoothness

section HeterogeneityAndVariance

section Spatial

variable {E : Type*} [NormedAddCommGroup E]

/-- Spatial heterogeneity at round `t`:
`ζ_t^2 = sup_{x ∈ X} (1 / M) ∑_{m=1}^M ‖∇f_{t,m}(x) - ∇f_t(x)‖^2`. -/
def spatialHeterogeneitySq {M : ℕ} (gradLocal : ℕ → Fin M → E → E)
    (gradGlobal : ℕ → E → E) (X : Set E) (t : ℕ) : ℝ :=
  sSup ((fun x ↦ (M : ℝ)⁻¹ * ∑ m : Fin M, ‖gradLocal t m x - gradGlobal t x‖ ^ 2) '' X)

theorem spatialHeterogeneitySq_def {M : ℕ} (gradLocal : ℕ → Fin M → E → E)
    (gradGlobal : ℕ → E → E) (X : Set E) (t : ℕ) :
    spatialHeterogeneitySq gradLocal gradGlobal X t =
      sSup ((fun x ↦ (M : ℝ)⁻¹ * ∑ m : Fin M, ‖gradLocal t m x - gradGlobal t x‖ ^ 2) '' X) :=
  rfl

/-- Time-averaged spatial heterogeneity `ζ̄^2 = (1 / T) ∑_{t < T} ζ_t^2`. -/
def avgSpatialHeterogeneitySq {M : ℕ} (gradLocal : ℕ → Fin M → E → E)
    (gradGlobal : ℕ → E → E) (X : Set E) (T : ℕ) : ℝ :=
  (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, spatialHeterogeneitySq gradLocal gradGlobal X t

/-- Defining formula for `Papers.arxiv_2604_19336.avgSpatialHeterogeneitySq`. -/
theorem avgSpatialHeterogeneitySq_def {M : ℕ} (gradLocal : ℕ → Fin M → E → E)
    (gradGlobal : ℕ → E → E) (X : Set E) (T : ℕ) :
    avgSpatialHeterogeneitySq gradLocal gradGlobal X T =
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, spatialHeterogeneitySq gradLocal gradGlobal X t := rfl

/-- Worst-case spatial heterogeneity `ζ_max^2 = max_{t < T} ζ_t^2` (floored at `0`). -/
def maxSpatialHeterogeneitySq {M : ℕ} (gradLocal : ℕ → Fin M → E → E)
    (gradGlobal : ℕ → E → E) (X : Set E) (T : ℕ) : ℝ :=
  (insert (0 : ℝ) ((Finset.range T).image (spatialHeterogeneitySq gradLocal gradGlobal X))).max'
    (Finset.insert_nonempty 0 _)

theorem spatialHeterogeneitySq_bddAbove {M : ℕ} [NormedSpace ℝ E] {L : ℝ} (hL : 0 ≤ L)
    (gradLocal : ℕ → Fin M → E → E) {X : Set E} (hX_bdd : Bornology.IsBounded X) (t : ℕ)
    (hlip : ∀ m : Fin M, LipschitzWith (Real.toNNReal L) (gradLocal t m)) :
    BddAbove ((fun x ↦ (M : ℝ)⁻¹ * ∑ m : Fin M,
      ‖gradLocal t m x - expectedGlobalGrad (gradLocal t) x‖ ^ 2) '' X) := by
  obtain ⟨R₀, hR₀⟩ := hX_bdd.subset_closedBall 0
  set R : ℝ := max 0 R₀
  have hR : X ⊆ Metric.closedBall 0 R :=
    hR₀.trans (Metric.closedBall_subset_closedBall (le_max_right 0 R₀))
  have hR_nn : 0 ≤ R := le_max_left 0 R₀
  let B : ℝ := (2 * (∑ m : Fin M, (‖gradLocal t m 0‖ + L * R))) ^ 2
  refine ⟨B, ?_⟩
  rintro y ⟨x, hx, rfl⟩
  have hx_norm : ‖x‖ ≤ R := by simpa [dist_zero_right] using hR hx
  have hbound : ∀ m : Fin M, ‖gradLocal t m x‖ ≤ ‖gradLocal t m 0‖ + L * R := by
    intro m
    have h1 := (hlip m).norm_sub_le x 0
    rw [sub_zero, Real.coe_toNNReal _ hL] at h1
    have h2 : ‖gradLocal t m x‖ - ‖gradLocal t m 0‖ ≤ ‖gradLocal t m x - gradLocal t m 0‖ :=
      norm_sub_norm_le _ _
    have h3 : L * ‖x‖ ≤ L * R := mul_le_mul_of_nonneg_left hx_norm hL
    linarith
  have hglob : ‖expectedGlobalGrad (gradLocal t) x‖ ≤
      ∑ m : Fin M, (‖gradLocal t m 0‖ + L * R) := by
    rcases Nat.eq_zero_or_pos M with rfl | hM
    · simp [expectedGlobalGrad]
    · have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
      calc ‖(M : ℝ)⁻¹ • ∑ m : Fin M, gradLocal t m x‖
          = (M : ℝ)⁻¹ * ‖∑ m : Fin M, gradLocal t m x‖ := by
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hM_pos.le)]
        _ ≤ (M : ℝ)⁻¹ * ∑ m : Fin M, ‖gradLocal t m x‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hM_pos.le)
        _ ≤ 1 * ∑ m : Fin M, (‖gradLocal t m 0‖ + L * R) := by
            refine mul_le_mul ?_ (Finset.sum_le_sum fun m _ ↦ hbound m)
              (Finset.sum_nonneg fun m _ ↦ norm_nonneg _) zero_le_one
            exact inv_le_one_of_one_le₀ (by exact_mod_cast hM)
        _ = ∑ m : Fin M, (‖gradLocal t m 0‖ + L * R) := one_mul _
  have hdiff_sq : ∀ m : Fin M,
      ‖gradLocal t m x - expectedGlobalGrad (gradLocal t) x‖ ^ 2 ≤ B := by
    intro m
    have hm_le : ‖gradLocal t m 0‖ + L * R ≤ ∑ j : Fin M, (‖gradLocal t j 0‖ + L * R) :=
      Finset.single_le_sum (f := fun j : Fin M ↦ ‖gradLocal t j 0‖ + L * R)
        (fun j _ ↦ add_nonneg (norm_nonneg _) (mul_nonneg hL hR_nn)) (Finset.mem_univ m)
    have hn : ‖gradLocal t m x - expectedGlobalGrad (gradLocal t) x‖ ≤
        2 * ∑ j : Fin M, (‖gradLocal t j 0‖ + L * R) := by
      calc ‖gradLocal t m x - expectedGlobalGrad (gradLocal t) x‖
          ≤ ‖gradLocal t m x‖ + ‖expectedGlobalGrad (gradLocal t) x‖ := norm_sub_le _ _
        _ ≤ (‖gradLocal t m 0‖ + L * R) + ∑ j : Fin M, (‖gradLocal t j 0‖ + L * R) :=
            add_le_add (hbound m) hglob
        _ ≤ 2 * ∑ j : Fin M, (‖gradLocal t j 0‖ + L * R) := by linarith
    exact sq_le_sq'
      (by linarith [norm_nonneg (gradLocal t m x - expectedGlobalGrad (gradLocal t) x)]) hn
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp only [Nat.cast_zero, inv_zero, zero_mul]
    exact sq_nonneg _
  · have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
    calc (M : ℝ)⁻¹ * ∑ m : Fin M,
          ‖gradLocal t m x - expectedGlobalGrad (gradLocal t) x‖ ^ 2
        ≤ (M : ℝ)⁻¹ * ∑ _m : Fin M, B :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ ↦ hdiff_sq m)
            (inv_nonneg.mpr hM_pos.le)
      _ = B := by simp [Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hM_pos.ne']

theorem spatialHeterogeneitySq_nonneg {M : ℕ} (gradLocal : ℕ → Fin M → E → E)
    (gradGlobal : ℕ → E → E) {X : Set E} (hX_ne : X.Nonempty) (t : ℕ) :
    0 ≤ spatialHeterogeneitySq gradLocal gradGlobal X t := by
  obtain ⟨x, hx⟩ := hX_ne
  by_cases hbdd : BddAbove
      ((fun z ↦ (M : ℝ)⁻¹ * ∑ m : Fin M, ‖gradLocal t m z - gradGlobal t z‖ ^ 2) '' X)
  · exact le_trans
      (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg M)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      (le_csSup hbdd ⟨x, hx, rfl⟩)
  · simp [spatialHeterogeneitySq, Real.sSup_of_not_bddAbove hbdd]

theorem average_norm_grad_sub_sq_le_spatialHeterogeneitySq {M : ℕ}
    (gradLocal : ℕ → Fin M → E → E) (gradGlobal : ℕ → E → E) {X : Set E} (t : ℕ)
    (hbdd : BddAbove
      ((fun z ↦ (M : ℝ)⁻¹ * ∑ m : Fin M, ‖gradLocal t m z - gradGlobal t z‖ ^ 2) '' X))
    {x : E} (hx : x ∈ X) :
    (M : ℝ)⁻¹ * ∑ m : Fin M, ‖gradLocal t m x - gradGlobal t x‖ ^ 2 ≤
      spatialHeterogeneitySq gradLocal gradGlobal X t :=
  le_csSup hbdd ⟨x, hx, rfl⟩

theorem spatialHeterogeneitySq_le_max {M : ℕ} (gradLocal : ℕ → Fin M → E → E)
    (gradGlobal : ℕ → E → E) (X : Set E) {T t : ℕ} (ht : t ∈ Finset.range T) :
    spatialHeterogeneitySq gradLocal gradGlobal X t ≤
      maxSpatialHeterogeneitySq gradLocal gradGlobal X T := by
  let g := spatialHeterogeneitySq gradLocal gradGlobal X
  exact (insert (0 : ℝ) ((Finset.range T).image g)).le_max' (g t)
    (Finset.mem_insert_of_mem (Finset.mem_image_of_mem g ht))

theorem maxSpatialHeterogeneitySq_nonneg {M : ℕ} (gradLocal : ℕ → Fin M → E → E)
    (gradGlobal : ℕ → E → E) (X : Set E) (T : ℕ) :
    0 ≤ maxSpatialHeterogeneitySq gradLocal gradGlobal X T :=
  Finset.le_max' _ 0 (Finset.mem_insert_self 0 _)

end Spatial

section Temporal

variable {E : Type*}

/-- Temporal heterogeneity at round `t`: `K_t^2 = f_t(x^*) - f_t(x_t^*)`. -/
def temporalHeterogeneitySq (fGlobal : ℕ → E → ℝ) (xStar : E) (xTimeStar : ℕ → E)
    (t : ℕ) : ℝ :=
  fGlobal t xStar - fGlobal t (xTimeStar t)

theorem temporalHeterogeneitySq_def (fGlobal : ℕ → E → ℝ) (xStar : E)
    (xTimeStar : ℕ → E) (t : ℕ) :
    temporalHeterogeneitySq fGlobal xStar xTimeStar t =
      fGlobal t xStar - fGlobal t (xTimeStar t) := rfl

/-- Time-averaged temporal heterogeneity `K̄^2 = (1 / T) ∑_{t < T} K_t^2`. -/
def avgTemporalHeterogeneitySq (fGlobal : ℕ → E → ℝ) (xStar : E)
    (xTimeStar : ℕ → E) (T : ℕ) : ℝ :=
  (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, temporalHeterogeneitySq fGlobal xStar xTimeStar t

/-- Defining formula for `Papers.arxiv_2604_19336.avgTemporalHeterogeneitySq`. -/
theorem avgTemporalHeterogeneitySq_def (fGlobal : ℕ → E → ℝ) (xStar : E)
    (xTimeStar : ℕ → E) (T : ℕ) :
    avgTemporalHeterogeneitySq fGlobal xStar xTimeStar T =
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, temporalHeterogeneitySq fGlobal xStar xTimeStar t := rfl

/-- Worst-case temporal heterogeneity `K_max^2 = max_{t < T} K_t^2` (floored at `0`). -/
def maxTemporalHeterogeneitySq (fGlobal : ℕ → E → ℝ) (xStar : E)
    (xTimeStar : ℕ → E) (T : ℕ) : ℝ :=
  (insert (0 : ℝ) ((Finset.range T).image (temporalHeterogeneitySq fGlobal xStar xTimeStar))).max'
    (Finset.insert_nonempty 0 _)

theorem temporalHeterogeneitySq_nonneg (fGlobal : ℕ → E → ℝ) {X : Set E} {xStar : E}
    (hxStar : xStar ∈ X) {xTimeStar : ℕ → E}
    (hmin : ∀ t, IsMinOn (fGlobal t) X (xTimeStar t)) (t : ℕ) :
    0 ≤ temporalHeterogeneitySq fGlobal xStar xTimeStar t :=
  sub_nonneg.mpr ((hmin t) hxStar)

theorem temporalHeterogeneitySq_le_max (fGlobal : ℕ → E → ℝ) (xStar : E)
    (xTimeStar : ℕ → E) {T t : ℕ} (ht : t ∈ Finset.range T) :
    temporalHeterogeneitySq fGlobal xStar xTimeStar t ≤
      maxTemporalHeterogeneitySq fGlobal xStar xTimeStar T := by
  let g := temporalHeterogeneitySq fGlobal xStar xTimeStar
  exact (insert (0 : ℝ) ((Finset.range T).image g)).le_max' (g t)
    (Finset.mem_insert_of_mem (Finset.mem_image_of_mem g ht))

theorem maxTemporalHeterogeneitySq_nonneg (fGlobal : ℕ → E → ℝ) (xStar : E)
    (xTimeStar : ℕ → E) (T : ℕ) :
    0 ≤ maxTemporalHeterogeneitySq fGlobal xStar xTimeStar T :=
  Finset.le_max' _ 0 (Finset.mem_insert_self 0 _)

end Temporal

/-- Time-averaged gradient variance `σ̄^2 = (1 / T) ∑_{t < T} (1 / M) ∑_m σ_{t,m}^2`. -/
def avgGradVarianceSq {M : ℕ} (σ : ℕ → Fin M → ℝ) (T : ℕ) : ℝ :=
  (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, (M : ℝ)⁻¹ * ∑ m : Fin M, (σ t m) ^ 2

/-- Defining formula for `Papers.arxiv_2604_19336.avgGradVarianceSq`. -/
theorem avgGradVarianceSq_def {M : ℕ} (σ : ℕ → Fin M → ℝ) (T : ℕ) :
    avgGradVarianceSq σ T =
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, (M : ℝ)⁻¹ * ∑ m : Fin M, (σ t m) ^ 2 := rfl

/-- Worst-case gradient variance `σ_max^2 = max_{t < T} σ_t^2`. -/
def maxGradVarianceSq {M : ℕ} (σ : ℕ → Fin M → ℝ) (T : ℕ) : ℝ :=
  (insert (0 : ℝ) ((Finset.range T).image
    (fun t ↦ (M : ℝ)⁻¹ * ∑ m : Fin M, (σ t m) ^ 2))).max' (Finset.insert_nonempty 0 _)

theorem gradVarianceSq_le_max {M : ℕ} (σ : ℕ → Fin M → ℝ) {T t : ℕ}
    (ht : t ∈ Finset.range T) :
    (M : ℝ)⁻¹ * ∑ m : Fin M, (σ t m) ^ 2 ≤ maxGradVarianceSq σ T := by
  let g : ℕ → ℝ := fun s ↦ (M : ℝ)⁻¹ * ∑ m : Fin M, (σ s m) ^ 2
  exact (insert (0 : ℝ) ((Finset.range T).image g)).le_max' (g t)
    (Finset.mem_insert_of_mem (Finset.mem_image_of_mem g ht))

theorem maxGradVarianceSq_nonneg {M : ℕ} (σ : ℕ → Fin M → ℝ) (T : ℕ) :
    0 ≤ maxGradVarianceSq σ T :=
  Finset.le_max' _ 0 (Finset.mem_insert_self 0 _)

end HeterogeneityAndVariance

end SeaObjectivesAndMetrics

section CanonicalSeaProbabilitySpace

variable {Ξ : Type*} [MeasurableSpace Ξ]

/-- Canonical infinite-product probability measure on `ℕ × Fin M → Ξ` realizing a sequence of
client probability distributions `D : ℕ → Fin M → ProbabilityMeasure Ξ`. -/
def seaProductMeasure (M : ℕ) (D : ℕ → Fin M → ProbabilityMeasure Ξ) :
    Measure (ℕ × Fin M → Ξ) :=
  Measure.infinitePi fun p : ℕ × Fin M ↦ (D p.1 p.2 : Measure Ξ)

instance instIsProbabilityMeasureSeaProductMeasure (M : ℕ)
    (D : ℕ → Fin M → ProbabilityMeasure Ξ) :
    IsProbabilityMeasure (seaProductMeasure M D) := by
  unfold seaProductMeasure
  infer_instance

/-- Natural filtration `ℱ_t` generated by all client samples strictly before round `t`. -/
def seaFiltration (M : ℕ) : Filtration ℕ (inferInstance : MeasurableSpace (ℕ × Fin M → Ξ)) where
  seq t := TauCeti.Probability.blockSigma
    (fun (p : ℕ × Fin M) (ω : ℕ × Fin M → Ξ) ↦ ω p) {q : ℕ × Fin M | q.1 < t}
  mono' _ _ hst := TauCeti.Probability.blockSigma_mono fun _ hq ↦ Nat.lt_of_lt_of_le hq hst
  le' _ := TauCeti.Probability.blockSigma_le _ fun p _ ↦ measurable_pi_apply p

theorem seaSample_measurable_succ (M t : ℕ) (m : Fin M) :
    Measurable[seaFiltration (Ξ := Ξ) M (t + 1)] (fun ω : ℕ × Fin M → Ξ ↦ ω (t, m)) :=
  TauCeti.Probability.measurable_blockSigma_of_mem
    (Z := fun (p : ℕ × Fin M) (ω : ℕ × Fin M → Ξ) ↦ ω p)
    (S := {q : ℕ × Fin M | q.1 < t + 1}) (i := (t, m)) (Nat.lt_succ_self t)

theorem seaSample_indep_past (M : ℕ) (D : ℕ → Fin M → ProbabilityMeasure Ξ) (t : ℕ) :
    Indep
      ((MeasurableSpace.pi (X := fun _ : Fin M ↦ Ξ)).comap
        (fun (ω : ℕ × Fin M → Ξ) (m : Fin M) ↦ ω (t, m)))
      (seaFiltration (Ξ := Ξ) M t)
      (seaProductMeasure M D) := by
  let Z : ℕ × Fin M → (ℕ × Fin M → Ξ) → Ξ := fun p ω ↦ ω p
  have hdisj : Disjoint {q : ℕ × Fin M | q.1 = t} {q : ℕ × Fin M | q.1 < t} := by
    rw [Set.disjoint_left]
    intro q h1 h2
    exact Nat.ne_of_gt h2 h1.symm
  have hind : Indep
      (TauCeti.Probability.blockSigma Z {q : ℕ × Fin M | q.1 = t})
      (seaFiltration (Ξ := Ξ) M t)
      (seaProductMeasure M D) :=
    TauCeti.Probability.indep_blockSigma_of_disjoint
      (TauCeti.Probability.iIndepFun_eval_infinitePi
        (fun p : ℕ × Fin M ↦ (D p.1 p.2 : Measure Ξ)))
      (fun p ↦ measurable_pi_apply p) hdisj
  have hpi : (MeasurableSpace.pi (X := fun _ : Fin M ↦ Ξ)).comap
        (fun (ω : ℕ × Fin M → Ξ) (m : Fin M) ↦ ω (t, m)) ≤
      TauCeti.Probability.blockSigma Z {q : ℕ × Fin M | q.1 = t} := by
    rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
    refine iSup_le fun m ↦ ?_
    rw [MeasurableSpace.comap_comp]
    exact TauCeti.Probability.blockSigma_def Z {q : ℕ × Fin M | q.1 = t} ▸
      le_iSup_of_le (t, m) (le_iSup_of_le (rfl : ((t, m) : ℕ × Fin M).1 = t) le_rfl)
  exact indep_of_indep_of_le_left hind hpi

theorem seaSample_iIndepFun_clients (M : ℕ) (D : ℕ → Fin M → ProbabilityMeasure Ξ) (t : ℕ) :
    iIndepFun (fun (m : Fin M) (ω : ℕ × Fin M → Ξ) ↦ ω (t, m)) (seaProductMeasure M D) := by
  have hi := TauCeti.Probability.iIndepFun_eval_infinitePi
    (fun p : ℕ × Fin M ↦ (D p.1 p.2 : Measure Ξ))
  exact hi.precomp (g := fun m : Fin M ↦ (t, m)) fun m₁ m₂ h ↦ (Prod.ext_iff.mp h).2

theorem seaSample_map_eq (M : ℕ) (D : ℕ → Fin M → ProbabilityMeasure Ξ) (t : ℕ) (m : Fin M) :
    (seaProductMeasure M D).map (fun ω : ℕ × Fin M → Ξ ↦ ω (t, m)) = (D t m : Measure Ξ) := by
  simpa [seaProductMeasure] using
    Measure.infinitePi_map_eval (μ := fun p : ℕ × Fin M ↦ (D p.1 p.2 : Measure Ξ)) (t, m)

end CanonicalSeaProbabilitySpace

end Papers.arxiv_2604_19336
