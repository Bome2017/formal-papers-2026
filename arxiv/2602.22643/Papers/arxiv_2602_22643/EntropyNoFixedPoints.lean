module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lei Jin, Yixiao Qiao, "Topological entropy,
   mean dimension, and weakly equivalent flows", arXiv:2602.22643 (v1),
   https://arxiv.org/abs/2602.22643. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_22643.TimeReparameterization
public import Papers.arxiv_2602_22643.FlowPartitionEntropy
public import Papers.arxiv_2602_22643.CountingBounds
public import Mathlib.Data.Nat.Choose.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Topological Entropy Relation for Weakly Equivalent Flows Without Fixed Points

This module formalizes Sections 5.2–5.3 and Theorem 5.1 of Lei Jin and Yixiao Qiao,
*Topological entropy, mean dimension, and weakly equivalent flows* (`arXiv:2602.22643v1`), proving
Ohno's topological entropy relation for weakly equivalent continuous $\mathbb{R}$-flows without
fixed points (building on the counting lemma in `CountingBounds`), under standard Lean axioms:

* Section 5.2: the unit-cocycle factor flow $(S, \sigma)$ (`ReparamFactorSpace`,
  `reparamFactorShift`) equipped with the compatible dyadic uniform-on-compacts metric
  `dyadicContinuousDist`, the diagonal graph factor $(H, \varphi \times \sigma)$
  (`ReparamGraphH`, `reparamGraphFlow`), Lemma 5.3 comparing $\mathrm{part}_\varepsilon$ of $\psi$
  and $\varphi \times \sigma$, and the lower bound
  $m \cdot \mathrm{h}_{\mathsf{top}}(Y, \psi) \le \mathrm{h}_{\mathsf{top}}(X, \varphi)$.
* Section 5.3 & Theorem 5.1: application to the inverse reparameterization $\tau$ along
  $\pi^{-1} : Y \to X$ and the rescaled flow $\psi^M$ yielding
  $\mathrm{h}_{\mathsf{top}}(X, \varphi) \le M \cdot \mathrm{h}_{\mathsf{top}}(Y, \psi)$, the
  proportionality corollary $\mathrm{h}_{\mathsf{top}}(X, \varphi) = C \cdot
  \mathrm{h}_{\mathsf{top}}(Y, \psi)$ with $0 < C < \infty$, and a concrete non-vacuity witness on
  `AddCircle (1 : ℝ)`.

## Main declarations

* `Papers.«arxiv-2602.22643».reparamCocycleFn`,
  `Papers.«arxiv-2602.22643».ReparamFactorSpace`,
  `Papers.«arxiv-2602.22643».dyadicContinuousDist`,
  `Papers.«arxiv-2602.22643».metricSpaceReparamFactorSpace`,
  `Papers.«arxiv-2602.22643».reparamFactorShift`,
  `Papers.«arxiv-2602.22643».ReparamGraphH`,
  `Papers.«arxiv-2602.22643».reparamGraphFlow`,
  `Papers.«arxiv-2602.22643».topEntropyFlow_reparamGraphFlow_le`:
  the shift factor $(S, \sigma)$ and graph extension $(H, \varphi \times \sigma)$.
* `Papers.«arxiv-2602.22643».log_partEps_psi_le_reparamGraphFlow_add_log_countingSet`,
  `Papers.«arxiv-2602.22643».ofReal_reparamMin_mul_topEntropyFlow_le`:
  Lemma 5.3 and the lower bound $m \cdot \mathrm{h}_{\mathsf{top}}(Y, \psi) \le
  \mathrm{h}_{\mathsf{top}}(X, \varphi)$.
* `Papers.«arxiv-2602.22643».topEntropyFlow_le_ofReal_reparamMax_mul`,
  `Papers.«arxiv-2602.22643».topEntropyFlow_weaklyEquivalent_bounds`,
  `Papers.«arxiv-2602.22643».exists_pos_topEntropyFlow_eq_mul_of_areWeaklyEquivalent`,
  `Papers.«arxiv-2602.22643».unitAddCircle_topEntropyFlow_weaklyEquivalent_witness`:
  estimate for $M$, Theorem 5.1, proportionality corollary, and non-vacuity on `AddCircle (1 : ℝ)`.

## Source correspondence

Corresponds to Sections 5.2–5.3 and Theorem 5.1 of `arXiv:2602.22643v1` (with Section 5.1
formalized in `CountingBounds`):
* Section 5.2: `ReparamFactorSpace`, `dyadicContinuousDist`, `reparamFactorShift`,
  `ReparamGraphH`, `reparamGraphFlow`,
  `log_partEps_psi_le_reparamGraphFlow_add_log_countingSet`,
  `ofReal_reparamMin_mul_topEntropyFlow_le`.
* Section 5.3 & Theorem 5.1: `topEntropyFlow_le_ofReal_reparamMax_mul`,
  `topEntropyFlow_weaklyEquivalent_bounds`,
  `exists_pos_topEntropyFlow_eq_mul_of_areWeaklyEquivalent`,
  `unitAddCircle_topEntropyFlow_weaklyEquivalent_witness`.

-/

public section

open Filter Function Set Topology
open scoped BigOperators ENNReal

namespace Papers.arxiv_2602_22643

/-! ### Section 5.2: The shift factor $(S, \sigma)$ and graph extension $(H, \varphi \times \sigma)$
-/

section ReparamFactorAndGraph

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {π : X ≃ₜ Y} {ϕ : Flow ℝ X} {ψ : Flow ℝ Y}

/-- Unit-time cocycle trajectory $t \mapsto \theta(1, \varphi_t(x))$ attached to $x \in X$. -/
noncomputable def reparamCocycleFn (hπ : Flow.IsFlowEquivalence π ϕ ψ) (x : X) : ℝ → ℝ :=
  fun t ↦ timeReparam hπ 1 (ϕ t x)

/-- Definitional formula for `reparamCocycleFn`. -/
theorem reparamCocycleFn_def (hπ : Flow.IsFlowEquivalence π ϕ ψ) (x : X) :
    reparamCocycleFn hπ x = fun t ↦ timeReparam hπ 1 (ϕ t x) := by rfl

/-- Pointwise evaluation of `reparamCocycleFn`. -/
@[simp, grind =]
theorem reparamCocycleFn_apply (hπ : Flow.IsFlowEquivalence π ϕ ψ) (x : X) (t : ℝ) :
    reparamCocycleFn hπ x t = timeReparam hπ 1 (ϕ t x) := by rfl

/-- The shift-invariant cocycle factor space $S = \{(\theta(1, \varphi_t(x)))_{t \in \mathbb{R}} :
x \in X\} \subseteq \mathbb{R}^{\mathbb{R}}$. -/
abbrev ReparamFactorSpace (hπ : Flow.IsFlowEquivalence π ϕ ψ) : Type _ :=
  Set.range (reparamCocycleFn hπ)

/-- Canonical factor map $X \to S$, $x \mapsto (\theta(1, \varphi_t(x)))_{t \in \mathbb{R}}$. -/
noncomputable def reparamFactorMap (hπ : Flow.IsFlowEquivalence π ϕ ψ) (x : X) :
    ReparamFactorSpace hπ :=
  ⟨reparamCocycleFn hπ x, mem_range_self x⟩

/-- Definitional formula for `reparamFactorMap`. -/
theorem reparamFactorMap_def (hπ : Flow.IsFlowEquivalence π ϕ ψ) (x : X) :
    reparamFactorMap hπ x = ⟨reparamCocycleFn hπ x, mem_range_self x⟩ := by rfl

/-- Underlying function of `reparamFactorMap hπ x`. -/
@[simp, grind =]
theorem coe_reparamFactorMap (hπ : Flow.IsFlowEquivalence π ϕ ψ) (x : X) :
    (reparamFactorMap hπ x).1 = reparamCocycleFn hπ x := by rfl

/-- Surjectivity of `reparamFactorMap hπ`. -/
theorem surjective_reparamFactorMap (hπ : Flow.IsFlowEquivalence π ϕ ψ) :
    Surjective (reparamFactorMap hπ) := fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩

/-- Dyadic uniform-on-compacts metric on $S$:
$\mathsf{D}(z, z') = \sum_{k=0}^\infty 2^{-k} \sup_{t \in [-k, k]} |z(t) - z'(t)|$. -/
noncomputable def dyadicContinuousDist (hπ : Flow.IsFlowEquivalence π ϕ ψ)
    (z z' : ReparamFactorSpace hπ) : ℝ :=
  ∑' k : ℕ, sSup ((fun t : ℝ ↦ |z.1 t - z'.1 t|) '' Icc (-(k : ℝ)) (k : ℝ)) / (2 : ℝ) ^ k

/-- Definitional formula for `dyadicContinuousDist`. -/
theorem dyadicContinuousDist_def (hπ : Flow.IsFlowEquivalence π ϕ ψ)
    (z z' : ReparamFactorSpace hπ) :
    dyadicContinuousDist hπ z z' =
      ∑' k : ℕ, sSup ((fun t : ℝ ↦ |z.1 t - z'.1 t|) '' Icc (-(k : ℝ)) (k : ℝ)) / (2 : ℝ) ^ k :=
  by rfl

private lemma reparamCocycleFn_mem_Icc [CompactSpace X] [T2Space Y]
    (hπ : Flow.IsFlowEquivalence π ϕ ψ) (hfix : HasNoFixedPoints ϕ)
    (z : ReparamFactorSpace hπ) (t : ℝ) : 0 ≤ z.1 t ∧ z.1 t ≤ reparamMax hπ := by
  obtain ⟨x, hx⟩ := z.2
  rw [← hx, reparamCocycleFn_apply]
  exact ⟨((timeReparam_pos_iff hπ 1 (ϕ t x)).mpr zero_lt_one).le,
    timeReparam_one_le_reparamMax hπ hfix (ϕ t x)⟩

private lemma dyadicTerm_nonneg_le [CompactSpace X] [T2Space Y]
    (hπ : Flow.IsFlowEquivalence π ϕ ψ) (hfix : HasNoFixedPoints ϕ)
    (z z' : ReparamFactorSpace hπ) (k : ℕ) :
    0 ≤ sSup ((fun t : ℝ ↦ |z.1 t - z'.1 t|) '' Icc (-(k : ℝ)) (k : ℝ)) ∧
    sSup ((fun t : ℝ ↦ |z.1 t - z'.1 t|) '' Icc (-(k : ℝ)) (k : ℝ)) ≤ reparamMax hπ ∧
    BddAbove ((fun t : ℝ ↦ |z.1 t - z'.1 t|) '' Icc (-(k : ℝ)) (k : ℝ)) := by
  have hne : ((fun t : ℝ ↦ |z.1 t - z'.1 t|) '' Icc (-(k : ℝ)) (k : ℝ)).Nonempty :=
    ⟨|z.1 0 - z'.1 0|, mem_image_of_mem (fun t : ℝ ↦ |z.1 t - z'.1 t|)
      (⟨by linarith, by positivity⟩ : (0 : ℝ) ∈ Icc (-(k : ℝ)) (k : ℝ))⟩
  have hbdd : BddAbove ((fun t : ℝ ↦ |z.1 t - z'.1 t|) '' Icc (-(k : ℝ)) (k : ℝ)) := by
    refine ⟨reparamMax hπ, ?_⟩
    rintro _ ⟨t, _, rfl⟩
    have hz := reparamCocycleFn_mem_Icc hπ hfix z t
    have hz' := reparamCocycleFn_mem_Icc hπ hfix z' t
    rw [abs_le]; constructor <;> linarith
  have h0mem : |z.1 0 - z'.1 0| ∈
      (fun t : ℝ ↦ |z.1 t - z'.1 t|) '' Icc (-(k : ℝ)) (k : ℝ) :=
    mem_image_of_mem (fun t : ℝ ↦ |z.1 t - z'.1 t|)
      (⟨by linarith, by positivity⟩ : (0 : ℝ) ∈ Icc (-(k : ℝ)) (k : ℝ))
  have hnn : 0 ≤ sSup ((fun t : ℝ ↦ |z.1 t - z'.1 t|) '' Icc (-(k : ℝ)) (k : ℝ)) :=
    (abs_nonneg (z.1 0 - z'.1 0)).trans (le_csSup hbdd h0mem)
  have hle : sSup ((fun t : ℝ ↦ |z.1 t - z'.1 t|) '' Icc (-(k : ℝ)) (k : ℝ)) ≤ reparamMax hπ := by
    refine csSup_le hne ?_
    rintro _ ⟨t, _, rfl⟩
    have hz := reparamCocycleFn_mem_Icc hπ hfix z t
    have hz' := reparamCocycleFn_mem_Icc hπ hfix z' t
    rw [abs_le]; constructor <;> linarith
  exact ⟨hnn, hle, hbdd⟩

private lemma summable_dyadicContinuousTerm [CompactSpace X] [T2Space Y]
    (hπ : Flow.IsFlowEquivalence π ϕ ψ) (hfix : HasNoFixedPoints ϕ)
    (z z' : ReparamFactorSpace hπ) :
    Summable fun k : ℕ ↦
      sSup ((fun t : ℝ ↦ |z.1 t - z'.1 t|) '' Icc (-(k : ℝ)) (k : ℝ)) / (2 : ℝ) ^ k :=
  Summable.of_nonneg_of_le
    (fun k ↦ div_nonneg (dyadicTerm_nonneg_le hπ hfix z z' k).1 (by positivity))
    (fun k ↦ div_le_div_of_nonneg_right (dyadicTerm_nonneg_le hπ hfix z z' k).2.1 (by positivity))
    (by simpa [div_eq_mul_inv] using
      (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹)
        (by norm_num : (2⁻¹ : ℝ) < 1)).mul_left (reparamMax hπ))

private lemma abs_sub_le_two_pow_mul_dyadicContinuousDist [CompactSpace X] [T2Space Y]
    (hπ : Flow.IsFlowEquivalence π ϕ ψ) (hfix : HasNoFixedPoints ϕ)
    (z z' : ReparamFactorSpace hπ) {k : ℕ} {t : ℝ} (ht : t ∈ Icc (-(k : ℝ)) (k : ℝ)) :
    |z.1 t - z'.1 t| / (2 : ℝ) ^ k ≤ dyadicContinuousDist hπ z z' :=
  (div_le_div_of_nonneg_right
    (le_csSup (dyadicTerm_nonneg_le hπ hfix z z' k).2.2 (mem_image_of_mem _ ht))
    (by positivity)).trans
    ((summable_dyadicContinuousTerm hπ hfix z z').le_tsum k fun m _ ↦
      div_nonneg (dyadicTerm_nonneg_le hπ hfix z z' m).1 (by positivity))

private lemma abs_sub_zero_le_dyadicContinuousDist [CompactSpace X] [T2Space Y]
    (hπ : Flow.IsFlowEquivalence π ϕ ψ) (hfix : HasNoFixedPoints ϕ)
    (z z' : ReparamFactorSpace hπ) :
    |z.1 0 - z'.1 0| ≤ dyadicContinuousDist hπ z z' := by
  simpa using abs_sub_le_two_pow_mul_dyadicContinuousDist hπ hfix z z' (k := 0) (t := 0)
    ⟨by norm_num, by norm_num⟩

private lemma dyadicContinuousDist_lt_of_bound [CompactSpace X] [T2Space Y]
    (hπ : Flow.IsFlowEquivalence π ϕ ψ) (hfix : HasNoFixedPoints ϕ)
    (z₁ z₂ : ReparamFactorSpace hπ) {N : ℕ} {ε : ℝ} (hε : 0 < ε)
    (hN : reparamMax hπ / (2 : ℝ) ^ N < ε / 2)
    (hhead : ∀ t ∈ Icc (-(N : ℝ)) (N : ℝ), |z₁.1 t - z₂.1 t| ≤ ε / 4) :
    dyadicContinuousDist hπ z₁ z₂ < ε := by
  have hsum := summable_dyadicContinuousTerm hπ hfix z₁ z₂
  rw [dyadicContinuousDist_def, ← hsum.sum_add_tsum_nat_add (N + 1)]
  have hhead_le : (∑ k ∈ Finset.range (N + 1), sSup ((fun t : ℝ ↦ |z₁.1 t - z₂.1 t|) ''
      Icc (-(k : ℝ)) (k : ℝ)) / (2 : ℝ) ^ k) ≤ ε / 2 := by
    have hterm : ∀ k ∈ Finset.range (N + 1), sSup ((fun t : ℝ ↦ |z₁.1 t - z₂.1 t|) ''
        Icc (-(k : ℝ)) (k : ℝ)) / (2 : ℝ) ^ k ≤ (ε / 4) / (2 : ℝ) ^ k := fun k hk ↦ by
      rw [Finset.mem_range] at hk
      refine div_le_div_of_nonneg_right
        (csSup_le ⟨|z₁.1 0 - z₂.1 0|, ⟨0, ⟨by linarith, by positivity⟩, rfl⟩⟩ ?_) (by positivity)
      rintro _ ⟨t, ht, rfl⟩
      exact hhead t ⟨by linarith [ht.1, show (k : ℝ) ≤ N by exact_mod_cast (by omega : k ≤ N)],
        by linarith [ht.2, show (k : ℝ) ≤ N by exact_mod_cast (by omega : k ≤ N)]⟩
    have hgeom : (∑ k ∈ Finset.range (N + 1), (ε / 4) / (2 : ℝ) ^ k) ≤ ε / 2 := by
      have heq : (∑ k ∈ Finset.range (N + 1), (ε / 4) / (2 : ℝ) ^ k) =
          (ε / 4) * ∑ k ∈ Finset.range (N + 1), (2⁻¹ : ℝ) ^ k := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [div_eq_mul_inv, inv_pow]
      rw [heq, geom_sum_eq (by norm_num : (2⁻¹ : ℝ) ≠ 1)]
      have hnn : (0 : ℝ) ≤ (2⁻¹ : ℝ) ^ (N + 1) := by positivity
      have hle2 : ((2⁻¹ : ℝ) ^ (N + 1) - 1) / ((2⁻¹ : ℝ) - 1) ≤ 2 :=
        (div_le_iff_of_neg (by norm_num)).mpr (by linarith)
      nlinarith
    exact (Finset.sum_le_sum hterm).trans hgeom
  have htail_le : (∑' k : ℕ, sSup ((fun t : ℝ ↦ |z₁.1 t - z₂.1 t|) ''
      Icc (-((k + (N + 1) : ℕ) : ℝ)) ((k + (N + 1) : ℕ) : ℝ)) /
        (2 : ℝ) ^ (k + (N + 1))) ≤ reparamMax hπ / (2 : ℝ) ^ N := by
    have hterm_eq : ∀ k : ℕ, reparamMax hπ / (2 : ℝ) ^ (k + (N + 1)) =
        (reparamMax hπ / (2 : ℝ) ^ (N + 1)) * (2⁻¹ : ℝ) ^ k := fun k ↦ by
      rw [pow_add, inv_pow, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
      ring
    have hmax : Summable fun k : ℕ ↦ reparamMax hπ / (2 : ℝ) ^ (k + (N + 1)) :=
      ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹)
        (by norm_num : (2⁻¹ : ℝ) < 1)).mul_left
        (reparamMax hπ / (2 : ℝ) ^ (N + 1))).congr fun k ↦ (hterm_eq k).symm
    have hle := (hsum.comp_injective (add_left_injective (N + 1))).tsum_le_tsum
      (fun k ↦ div_le_div_of_nonneg_right
        (dyadicTerm_nonneg_le hπ hfix z₁ z₂ (k + (N + 1))).2.1 (by positivity))
      hmax
    refine hle.trans_eq ?_
    rw [funext hterm_eq, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num),
      pow_succ]
    field_simp
    ring
  linarith

private lemma exists_nat_reparamMax_div_pow_lt
    (hπ : Flow.IsFlowEquivalence π ϕ ψ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, reparamMax hπ / (2 : ℝ) ^ N < ε / 2 := by
  have hpow_lim : Tendsto (fun N : ℕ ↦ reparamMax hπ / (2 : ℝ) ^ N) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
        (by norm_num : (2⁻¹ : ℝ) < 1)).const_mul (reparamMax hπ)
  exact (hpow_lim.eventually (gt_mem_nhds (half_pos hε))).exists

private lemma reparamFactorMap_continuous_dyadic [CompactSpace X] [T2Space Y]
    (hπ : Flow.IsFlowEquivalence π ϕ ψ) (hfix : HasNoFixedPoints ϕ) (x₀ : X) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ U ∈ 𝓝 x₀, ∀ x ∈ U,
      dyadicContinuousDist hπ (reparamFactorMap hπ x) (reparamFactorMap hπ x₀) < ε := by
  have _ : Nonempty X := ⟨x₀⟩
  obtain ⟨N, hN⟩ := exists_nat_reparamMax_div_pow_lt hπ hε
  have hcont_diff : Continuous fun q : ℝ × X ↦
      |timeReparam hπ 1 (ϕ q.1 q.2) - timeReparam hπ 1 (ϕ q.1 x₀)| :=
    continuous_abs.comp
      (((continuous_timeReparam_right hπ hfix 1).comp
        (ϕ.continuous continuous_fst continuous_snd)).sub
        ((continuous_timeReparam_right hπ hfix 1).comp
          (ϕ.continuous continuous_fst continuous_const)))
  let Wset : Set (ℝ × X) :=
    {q : ℝ × X | |timeReparam hπ 1 (ϕ q.1 q.2) - timeReparam hπ 1 (ϕ q.1 x₀)| < ε / 4}
  obtain ⟨V, U, _, hUo, hV, hx₀U, hVU⟩ :=
    generalized_tube_lemma (isCompact_Icc (a := -(N : ℝ)) (b := (N : ℝ)))
      (isCompact_singleton (x := x₀)) (isOpen_lt hcont_diff continuous_const)
      fun ⟨t, y⟩ ⟨_, hy⟩ ↦ by
        rw [mem_singleton_iff] at hy; subst hy
        change |timeReparam hπ 1 (ϕ t y) - timeReparam hπ 1 (ϕ t y)| < ε / 4
        rw [sub_self, abs_zero]; positivity
  refine ⟨U, hUo.mem_nhds (hx₀U (mem_singleton x₀)), fun x hxU ↦
    dyadicContinuousDist_lt_of_bound hπ hfix _ _ hε hN fun t ht ↦ ?_⟩
  exact (hVU (show (t, x) ∈ V ×ˢ U from ⟨hV ht, hxU⟩)).le

/-- Continuity of `reparamFactorMap hπ : X → ReparamFactorSpace hπ`. -/
theorem continuous_reparamFactorMap [T2Space Y] (hπ : Flow.IsFlowEquivalence π ϕ ψ)
    (hfix : HasNoFixedPoints ϕ) : Continuous (reparamFactorMap hπ) :=
  (continuous_pi fun t ↦
    (continuous_timeReparam_right hπ hfix 1).comp (ϕ.continuous_toFun t)).subtype_mk _

/-- The metric `dyadicContinuousDist hπ` is compatible with the topology of
`ReparamFactorSpace hπ`. -/
theorem isCompatibleMetric_dyadicContinuousDist [CompactSpace X] [T2Space Y]
    (hπ : Flow.IsFlowEquivalence π ϕ ψ) (hfix : HasNoFixedPoints ϕ) :
    TopologicalSpace.IsCompatibleMetric (dyadicContinuousDist hπ) where
  nonneg z z' :=
    tsum_nonneg fun k ↦ div_nonneg (dyadicTerm_nonneg_le hπ hfix z z' k).1 (by positivity)
  dist_self z := by
    rw [dyadicContinuousDist_def]
    have h0 : ∀ k : ℕ, sSup ((fun t : ℝ ↦ |z.1 t - z.1 t|) ''
        Icc (-(k : ℝ)) (k : ℝ)) / (2 : ℝ) ^ k = 0 := fun k ↦ by
      have hs : sSup ((fun t : ℝ ↦ |z.1 t - z.1 t|) '' Icc (-(k : ℝ)) (k : ℝ)) = 0 := by
        refine le_antisymm
          (csSup_le ⟨|z.1 0 - z.1 0|, mem_image_of_mem (fun t : ℝ ↦ |z.1 t - z.1 t|)
            (⟨by linarith, by positivity⟩ : (0 : ℝ) ∈ Icc (-(k : ℝ)) (k : ℝ))⟩ ?_)
          (dyadicTerm_nonneg_le hπ hfix z z k).1
        rintro _ ⟨t, _, rfl⟩
        simp
      rw [hs, zero_div]
    simp_rw [h0, tsum_zero]
  dist_comm z z' := by
    rw [dyadicContinuousDist_def, dyadicContinuousDist_def]
    congr 1; ext k; congr 2; exact congrArg (· '' _) (funext fun t ↦ abs_sub_comm (z.1 t) (z'.1 t))
  dist_triangle z₁ z₂ z₃ := by
    have htri : ∀ k : ℕ,
        sSup ((fun t : ℝ ↦ |z₁.1 t - z₃.1 t|) '' Icc (-(k : ℝ)) (k : ℝ)) / (2 : ℝ) ^ k ≤
        sSup ((fun t : ℝ ↦ |z₁.1 t - z₂.1 t|) '' Icc (-(k : ℝ)) (k : ℝ)) / (2 : ℝ) ^ k +
        sSup ((fun t : ℝ ↦ |z₂.1 t - z₃.1 t|) '' Icc (-(k : ℝ)) (k : ℝ)) / (2 : ℝ) ^ k := fun k ↦ by
      rw [← add_div]
      refine div_le_div_of_nonneg_right
        (csSup_le ⟨_, 0, ⟨by linarith, by positivity⟩, rfl⟩ ?_) (by positivity)
      rintro _ ⟨t, ht, rfl⟩
      exact (abs_sub_le (z₁.1 t) (z₂.1 t) (z₃.1 t)).trans (add_le_add
        (le_csSup (dyadicTerm_nonneg_le hπ hfix z₁ z₂ k).2.2 (mem_image_of_mem _ ht))
        (le_csSup (dyadicTerm_nonneg_le hπ hfix z₂ z₃ k).2.2 (mem_image_of_mem _ ht)))
    exact ((summable_dyadicContinuousTerm hπ hfix z₁ z₃).tsum_le_tsum htri
      ((summable_dyadicContinuousTerm hπ hfix z₁ z₂).add
        (summable_dyadicContinuousTerm hπ hfix z₂ z₃))).trans_eq
      ((summable_dyadicContinuousTerm hπ hfix z₁ z₂).tsum_add
        (summable_dyadicContinuousTerm hπ hfix z₂ z₃))
  eq_of_dist_eq_zero {z z'} h0 := Subtype.ext <| funext fun t ↦ by
    let k : ℕ := Nat.ceil |t|
    have hle :=
      abs_sub_le_two_pow_mul_dyadicContinuousDist hπ hfix z z' (abs_le.mp (Nat.le_ceil |t|))
    rw [h0] at hle
    have habs : |z.1 t - z'.1 t| ≤ 0 := by
      linarith [(div_le_iff₀ (show (0 : ℝ) < (2 : ℝ) ^ k by positivity)).mp hle]
    exact sub_eq_zero.mp (abs_nonpos_iff.mp habs)
  isOpen_iff U := ⟨fun hU z hzU ↦ by
    rw [isOpen_induced_iff] at hU
    rcases hU with ⟨V, hVo, rfl⟩
    rw [isOpen_pi_iff] at hVo
    obtain ⟨I, W, hW, hsub⟩ := hVo z.1 hzU
    by_cases hI : I.Nonempty
    · choose r hr_pos hr_sub using fun t : I ↦
        Metric.isOpen_iff.mp (hW t.1 t.2).1 (z.1 t.1) (hW t.1 t.2).2
      let _ : Nonempty I := hI.to_subtype
      let r_min : ℝ := Finset.univ.inf' Finset.univ_nonempty r
      have hr_min : 0 < r_min := (Finset.lt_inf'_iff _).mpr fun t _ ↦ hr_pos t
      let K : ℕ := I.sup fun t ↦ Nat.ceil |t|
      refine ⟨r_min / (2 : ℝ) ^ K, div_pos hr_min (by positivity), fun z' hz' ↦ hsub fun t ht ↦ ?_⟩
      have htK : t ∈ Icc (-(K : ℝ)) (K : ℝ) := abs_le.mp ((Nat.le_ceil |t|).trans
        (by exact_mod_cast Finset.le_sup (f := fun s : ℝ ↦ Nat.ceil |s|) ht))
      have hterm := abs_sub_le_two_pow_mul_dyadicContinuousDist hπ hfix z' z htK
      have hlt : |z'.1 t - z.1 t| < r_min := by
        rw [div_le_iff₀ (by positivity)] at hterm
        calc |z'.1 t - z.1 t| ≤ dyadicContinuousDist hπ z' z * (2 : ℝ) ^ K := hterm
          _ < (r_min / (2 : ℝ) ^ K) * (2 : ℝ) ^ K := mul_lt_mul_of_pos_right hz' (by positivity)
          _ = r_min := div_mul_cancel₀ _ (by positivity)
      exact hr_sub ⟨t, ht⟩ (Metric.mem_ball.mpr (by
        rw [Real.dist_eq]
        exact hlt.trans_le (Finset.inf'_le r (Finset.mem_univ ⟨t, ht⟩))))
    · rw [Finset.not_nonempty_iff_eq_empty] at hI
      subst hI
      exact ⟨1, zero_lt_one, fun z' _ ↦ hsub fun _ ht ↦ by simp at ht⟩,
    fun h ↦ by
      have hpre_open : IsOpen (reparamFactorMap hπ ⁻¹' U) :=
        isOpen_iff_mem_nhds.mpr fun x hx ↦ by
          obtain ⟨ε, hε, hball⟩ := h (reparamFactorMap hπ x) hx
          obtain ⟨V, hVx, hVball⟩ := reparamFactorMap_continuous_dyadic hπ hfix x hε
          exact mem_of_superset hVx fun x' hx' ↦ hball _ (hVball x' hx')
      have hcompl_comp : IsCompact (reparamFactorMap hπ '' (reparamFactorMap hπ ⁻¹' U)ᶜ) :=
        hpre_open.isClosed_compl.isCompact.image (continuous_reparamFactorMap hπ hfix)
      have himg : reparamFactorMap hπ '' (reparamFactorMap hπ ⁻¹' U)ᶜ = Uᶜ := by
        ext z; constructor
        · rintro ⟨x, hx, rfl⟩; exact hx
        · intro hz; obtain ⟨x, rfl⟩ := surjective_reparamFactorMap hπ z; exact ⟨x, hz, rfl⟩
      rw [himg] at hcompl_comp
      simpa only [compl_compl] using hcompl_comp.isClosed.isOpen_compl⟩

/-- `MetricSpace` structure on `ReparamFactorSpace hπ` induced by `dyadicContinuousDist hπ`. -/
@[instance_reducible]
noncomputable def metricSpaceReparamFactorSpace [CompactSpace X] [T2Space Y]
    (hπ : Flow.IsFlowEquivalence π ϕ ψ) (hfix : HasNoFixedPoints ϕ) :
    MetricSpace (ReparamFactorSpace hπ) :=
  let hc := isCompatibleMetric_dyadicContinuousDist hπ hfix
  MetricSpace.ofDistTopology (dyadicContinuousDist hπ) hc.dist_self hc.dist_comm hc.dist_triangle
    (fun s ↦ (hc.isOpen_iff s).trans <| forall₂_congr fun z _ ↦ exists_congr fun r ↦
      and_congr_right fun _ ↦ forall_congr' fun z' ↦ by rw [hc.dist_comm])
    (fun _ _ h ↦ hc.eq_of_dist_eq_zero h)

/-- Compactness of `ReparamFactorSpace hπ`. -/
theorem compactSpace_reparamFactorSpace [CompactSpace X] [T2Space Y]
    (hπ : Flow.IsFlowEquivalence π ϕ ψ) (hfix : HasNoFixedPoints ϕ) :
    CompactSpace (ReparamFactorSpace hπ) where
  isCompact_univ := by
    have huniv : (univ : Set (ReparamFactorSpace hπ)) =
        reparamFactorMap hπ '' (univ : Set X) := by
      ext z; simp [surjective_reparamFactorMap hπ z]
    rw [huniv]
    exact isCompact_univ.image (continuous_reparamFactorMap hπ hfix)

/-- Metrizability of `ReparamFactorSpace hπ`. -/
theorem metrizableSpace_reparamFactorSpace [CompactSpace X] [T2Space Y]
    (hπ : Flow.IsFlowEquivalence π ϕ ψ) (hfix : HasNoFixedPoints ϕ) :
    TopologicalSpace.MetrizableSpace (ReparamFactorSpace hπ) :=
  (isCompatibleMetric_dyadicContinuousDist hπ hfix).metrizableSpace

/-- The continuous shift flow $\sigma_r(z)(t) = z(t + r)$ on `ReparamFactorSpace hπ`. -/
noncomputable def reparamFactorShift [CompactSpace X] [T2Space Y]
    (hπ : Flow.IsFlowEquivalence π ϕ ψ) (hfix : HasNoFixedPoints ϕ) :
    Flow ℝ (ReparamFactorSpace hπ) where
  toFun r z := ⟨fun t ↦ z.1 (t + r), by
    obtain ⟨x, hx⟩ := z.2; refine ⟨ϕ r x, funext fun t ↦ ?_⟩
    rw [← hx]; simp [reparamCocycleFn, ϕ.map_add]⟩
  cont' := by
    let _ : MetricSpace (ReparamFactorSpace hπ) := metricSpaceReparamFactorSpace hπ hfix
    rw [Metric.continuous_iff]
    rintro ⟨r₀, z₀⟩ ε hε
    obtain ⟨x₀, hx₀⟩ := z₀.2
    have _ : Nonempty X := ⟨x₀⟩
    obtain ⟨N, hN⟩ := exists_nat_reparamMax_div_pow_lt hπ hε
    have hz₀_cont : Continuous z₀.1 := by
      rw [← hx₀]
      exact (continuous_timeReparam_right hπ hfix 1).comp
        (ϕ.continuous continuous_id continuous_const)
    let B : ℝ := (N : ℝ) + |r₀| + 1
    have huc := isCompact_Icc.uniformContinuousOn_of_continuous
      (hz₀_cont.continuousOn (s := Icc (-B) B))
    rw [Metric.uniformContinuousOn_iff] at huc
    obtain ⟨η₀, hη₀_pos, hη₀⟩ := huc (ε / 8) (by positivity)
    let K : ℕ := Nat.ceil B
    let δ₂ : ℝ := (ε / 8) / (2 : ℝ) ^ K
    refine ⟨min (min η₀ 1) δ₂, lt_min (lt_min hη₀_pos zero_lt_one) (div_pos (by positivity)
      (by positivity)), fun ⟨r, z⟩ hrz ↦ ?_⟩
    have hdist_r : |r - r₀| < min η₀ 1 := by
      have h := (le_max_left (dist r r₀) (dist z z₀)).trans_lt hrz
      rw [Real.dist_eq] at h; exact h.trans_le (min_le_left _ _)
    have hdist_z : dyadicContinuousDist hπ z z₀ < δ₂ :=
      ((le_max_right (dist r r₀) (dist z z₀)).trans_lt hrz).trans_le (min_le_right _ _)
    refine dyadicContinuousDist_lt_of_bound hπ hfix _ _ hε hN fun t ht ↦ ?_
    have htN : |t| ≤ (N : ℝ) := abs_le.mpr ht
    have htr_abs : |t + r| ≤ B := by
      have hr : |r| ≤ |r - r₀| + |r₀| := by simpa [sub_add_cancel] using abs_add_le (r - r₀) r₀
      have htr_le : |t + r| ≤ |t| + |r| := abs_add_le t r
      have hr_diff : |r - r₀| ≤ 1 := hdist_r.le.trans (min_le_right η₀ 1)
      dsimp [B]
      linarith
    have hpart1 : |z.1 (t + r) - z₀.1 (t + r)| ≤ ε / 8 := by
      have hle := abs_sub_le_two_pow_mul_dyadicContinuousDist hπ hfix z z₀
        (abs_le.mp (htr_abs.trans (Nat.le_ceil B)))
      rw [div_le_iff₀ (by positivity)] at hle
      calc |z.1 (t + r) - z₀.1 (t + r)|
          ≤ dyadicContinuousDist hπ z z₀ * (2 : ℝ) ^ K := hle
        _ ≤ δ₂ * (2 : ℝ) ^ K := mul_le_mul_of_nonneg_right hdist_z.le (by positivity)
        _ = ε / 8 := div_mul_cancel₀ _ (by positivity)
    have hpart2 : |z₀.1 (t + r) - z₀.1 (t + r₀)| ≤ ε / 8 := by
      have hdist_diff : dist (t + r) (t + r₀) < η₀ := by
        rw [Real.dist_eq, add_sub_add_left_eq_sub]
        exact hdist_r.trans_le (min_le_left _ _)
      have htr0_abs : |t + r₀| ≤ B := by
        calc |t + r₀| ≤ |t| + |r₀| := abs_add_le t r₀
          _ ≤ B := by dsimp [B]; linarith
      have hlt : dist (z₀.1 (t + r)) (z₀.1 (t + r₀)) < ε / 8 :=
        hη₀ (t + r) (abs_le.mp htr_abs) (t + r₀) (abs_le.mp htr0_abs) hdist_diff
      rw [Real.dist_eq] at hlt
      exact hlt.le
    calc |z.1 (t + r) - z₀.1 (t + r₀)|
        ≤ |z.1 (t + r) - z₀.1 (t + r)| + |z₀.1 (t + r) - z₀.1 (t + r₀)| := abs_sub_le ..
      _ ≤ ε / 8 + ε / 8 := add_le_add hpart1 hpart2
      _ = ε / 4 := by ring
  map_add' r₁ r₂ z := Subtype.ext <| funext fun t ↦ congrArg z.1 (add_assoc t r₁ r₂).symm
  map_zero' z := Subtype.ext <| funext fun t ↦ congrArg z.1 (add_zero t)

/-- Evaluation of `reparamFactorShift`. -/
@[simp, grind =]
theorem reparamFactorShift_apply [CompactSpace X] [T2Space Y]
    (hπ : Flow.IsFlowEquivalence π ϕ ψ) (hfix : HasNoFixedPoints ϕ)
    (r : ℝ) (z : ReparamFactorSpace hπ) (t : ℝ) :
    (reparamFactorShift hπ hfix r z).1 t = z.1 (t + r) := by rfl

/-- Graph map $h : X \to X \times S$, $x \mapsto (x, (\theta(1, \varphi_t(x)))_{t \in \mathbb{R}})$.
-/
noncomputable def reparamGraphMap (hπ : Flow.IsFlowEquivalence π ϕ ψ) (x : X) :
    X × ReparamFactorSpace hπ :=
  (x, reparamFactorMap hπ x)

/-- Definitional formula for `reparamGraphMap`. -/
theorem reparamGraphMap_def (hπ : Flow.IsFlowEquivalence π ϕ ψ) (x : X) :
    reparamGraphMap hπ x = (x, reparamFactorMap hπ x) := by rfl

/-- Pointwise evaluation of `reparamGraphMap`. -/
@[simp, grind =]
theorem reparamGraphMap_apply (hπ : Flow.IsFlowEquivalence π ϕ ψ) (x : X) :
    reparamGraphMap hπ x = (x, reparamFactorMap hπ x) := by rfl

/-- Diagonal graph factor space $H = h(X) \subseteq X \times S$. -/
abbrev ReparamGraphH (hπ : Flow.IsFlowEquivalence π ϕ ψ) : Type _ :=
  Set.range (reparamGraphMap hπ)

/-- Factor map $X \to H$ induced by `reparamGraphMap hπ`. -/
noncomputable def reparamGraphFactorMap (hπ : Flow.IsFlowEquivalence π ϕ ψ) (x : X) :
    ReparamGraphH hπ :=
  ⟨reparamGraphMap hπ x, mem_range_self x⟩

/-- Definitional formula for `reparamGraphFactorMap`. -/
theorem reparamGraphFactorMap_def (hπ : Flow.IsFlowEquivalence π ϕ ψ) (x : X) :
    reparamGraphFactorMap hπ x = ⟨reparamGraphMap hπ x, mem_range_self x⟩ := by rfl

/-- Underlying pair of `reparamGraphFactorMap hπ x`. -/
@[simp, grind =]
theorem coe_reparamGraphFactorMap (hπ : Flow.IsFlowEquivalence π ϕ ψ) (x : X) :
    (reparamGraphFactorMap hπ x).1 = (x, reparamFactorMap hπ x) := by rfl

/-- Continuity of `reparamGraphFactorMap hπ`. -/
theorem continuous_reparamGraphFactorMap [T2Space Y] (hπ : Flow.IsFlowEquivalence π ϕ ψ)
    (hfix : HasNoFixedPoints ϕ) : Continuous (reparamGraphFactorMap hπ) :=
  (continuous_id.prodMk (continuous_reparamFactorMap hπ hfix)).subtype_mk _

/-- Surjectivity of `reparamGraphFactorMap hπ`. -/
theorem surjective_reparamGraphFactorMap (hπ : Flow.IsFlowEquivalence π ϕ ψ) :
    Surjective (reparamGraphFactorMap hπ) := fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩

/-- Compactness of `ReparamGraphH hπ`. -/
theorem compactSpace_reparamGraphH [CompactSpace X] [T2Space Y]
    (hπ : Flow.IsFlowEquivalence π ϕ ψ) (hfix : HasNoFixedPoints ϕ) :
    CompactSpace (ReparamGraphH hπ) where
  isCompact_univ := by
    have huniv : (univ : Set (ReparamGraphH hπ)) =
        reparamGraphFactorMap hπ '' (univ : Set X) := by
      ext z; simp [surjective_reparamGraphFactorMap hπ z]
    rw [huniv]
    exact isCompact_univ.image (continuous_reparamGraphFactorMap hπ hfix)

/-- Metrizability of `ReparamGraphH hπ`. -/
theorem metrizableSpace_reparamGraphH [CompactSpace X] [TopologicalSpace.MetrizableSpace X]
    [T2Space Y] (hπ : Flow.IsFlowEquivalence π ϕ ψ) (hfix : HasNoFixedPoints ϕ) :
    TopologicalSpace.MetrizableSpace (ReparamGraphH hπ) := by
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_isCompatibleMetric X
  exact ((hd.prod (isCompatibleMetric_dyadicContinuousDist hπ hfix)).comap
    Topology.IsEmbedding.subtypeVal).metrizableSpace

/-- Induced product flow $(\varphi \times \sigma)_r(x, z) = (\varphi_r(x), \sigma_r(z))$ on
`ReparamGraphH hπ`. -/
noncomputable def reparamGraphFlow [CompactSpace X] [T2Space Y]
    (hπ : Flow.IsFlowEquivalence π ϕ ψ) (hfix : HasNoFixedPoints ϕ) :
    Flow ℝ (ReparamGraphH hπ) where
  toFun r p := ⟨(ϕ r p.1.1, reparamFactorShift hπ hfix r p.1.2), by
    obtain ⟨x, hx⟩ := p.2; refine ⟨ϕ r x, ?_⟩; rw [← hx]
    refine Prod.ext rfl (Subtype.ext <| funext fun t ↦ ?_)
    simp [reparamCocycleFn, ϕ.map_add]⟩
  cont' := Continuous.subtype_mk
    ((ϕ.continuous continuous_fst
      (continuous_fst.comp (continuous_subtype_val.comp continuous_snd))).prodMk
      ((reparamFactorShift hπ hfix).continuous continuous_fst
        (continuous_snd.comp (continuous_subtype_val.comp continuous_snd)))) _
  map_add' r₁ r₂ p := Subtype.ext <| Prod.ext (ϕ.map_add r₁ r₂ p.1.1)
    ((reparamFactorShift hπ hfix).map_add r₁ r₂ p.1.2)
  map_zero' p := Subtype.ext <| Prod.ext (ϕ.map_zero_apply p.1.1)
    ((reparamFactorShift hπ hfix).map_zero_apply p.1.2)

/-- Evaluation of `reparamGraphFlow`. -/
@[simp, grind =]
theorem reparamGraphFlow_apply [CompactSpace X] [T2Space Y]
    (hπ : Flow.IsFlowEquivalence π ϕ ψ) (hfix : HasNoFixedPoints ϕ)
    (r : ℝ) (p : ReparamGraphH hπ) :
    (reparamGraphFlow hπ hfix r p).1 = (ϕ r p.1.1, reparamFactorShift hπ hfix r p.1.2) := by rfl

/-- Equivariance of `reparamGraphFactorMap hπ` between $\varphi$ and `reparamGraphFlow hπ hfix`. -/
theorem reparamGraphFactorMap_semiconj [CompactSpace X] [T2Space Y]
    (hπ : Flow.IsFlowEquivalence π ϕ ψ) (hfix : HasNoFixedPoints ϕ) (r : ℝ) :
    Semiconj (reparamGraphFactorMap hπ) (ϕ r) (reparamGraphFlow hπ hfix r) := fun x ↦
  Subtype.ext <| Prod.ext rfl (Subtype.ext <| funext fun t ↦ by simp [reparamCocycleFn, ϕ.map_add])

/-- Entropy monotonicity $\mathrm{h}_{\mathsf{top}}(H, \varphi \times \sigma) \le
\mathrm{h}_{\mathsf{top}}(X, \varphi)$ via the factor map `reparamGraphFactorMap`. -/
theorem topEntropyFlow_reparamGraphFlow_le [CompactSpace X] [TopologicalSpace.MetrizableSpace X]
    [T2Space Y] (hπ : Flow.IsFlowEquivalence π ϕ ψ) (hfix : HasNoFixedPoints ϕ) :
    topEntropyFlow (reparamGraphFlow hπ hfix) ≤ topEntropyFlow ϕ := by
  let _ : CompactSpace (ReparamGraphH hπ) := compactSpace_reparamGraphH hπ hfix
  exact topEntropyFlow_le_of_semiconj_surjective
    (continuous_reparamGraphFactorMap hπ hfix) (surjective_reparamGraphFactorMap hπ)
    (reparamGraphFactorMap_semiconj hπ hfix)

end ReparamFactorAndGraph

/-! ### Section 5.2 (cont.): Lemma 5.3 and Estimate for $m$ -/

section EstimateForMin

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {π : X ≃ₜ Y} {ϕ : Flow ℝ X} {ψ : Flow ℝ Y}

private lemma exists_pos_forall_Icc_abs_timeReparam_sub_le [CompactSpace X] [T2Space Y]
    (hπ : Flow.IsFlowEquivalence π ϕ ψ) (hfix : HasNoFixedPoints ϕ)
    {d : X → X → ℝ} (hd : TopologicalSpace.IsCompatibleMetric d) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ x x' : X, d x x' ≤ δ → ∀ r ∈ Icc (0 : ℝ) 1,
      |timeReparam hπ r x - timeReparam hπ r x'| ≤ η := by
  let C : Set (ℝ × X × X) :=
    {q : ℝ × X × X |
      q.1 ∈ Icc (0 : ℝ) 1 ∧ η ≤ |timeReparam hπ q.1 q.2.1 - timeReparam hπ q.1 q.2.2|}
  have hcont_diff : Continuous fun q : ℝ × X × X ↦
      |timeReparam hπ q.1 q.2.1 - timeReparam hπ q.1 q.2.2| :=
    continuous_abs.comp
      (((continuous_timeReparam hπ hfix).comp
        (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).sub
        ((continuous_timeReparam hπ hfix).comp
          (continuous_fst.prodMk (continuous_snd.comp continuous_snd))))
  have hC_eq : C = (Icc (0 : ℝ) 1 ×ˢ (univ ×ˢ univ)) ∩
      {q : ℝ × X × X | η ≤ |timeReparam hπ q.1 q.2.1 - timeReparam hπ q.1 q.2.2|} := by
    ext ⟨r, x, x'⟩; simp [C]
  have hC_comp : IsCompact C := by
    rw [hC_eq]
    exact ((isCompact_Icc (a := (0 : ℝ)) (b := (1 : ℝ))).prod
      (isCompact_univ.prod isCompact_univ)).inter_right (isClosed_le continuous_const hcont_diff)
  rcases C.eq_empty_or_nonempty with hC_emp | hC_ne
  · refine ⟨1, zero_lt_one, fun x x' _ r hr ↦ le_of_lt (lt_of_not_ge fun hge ↦ ?_)⟩
    have hmem : (r, x, x') ∈ C := ⟨hr, hge⟩
    rw [hC_emp] at hmem; exact hmem.elim
  · obtain ⟨q₀, hq₀C, hmin⟩ := hC_comp.exists_isMinOn hC_ne
      (hd.continuous.comp continuous_snd).continuousOn
    have hq₀_pos : 0 < d q₀.2.1 q₀.2.2 := hd.dist_pos.mpr fun heq ↦ by
      have hge := hq₀C.2; rw [heq, sub_self, abs_zero] at hge; linarith
    refine ⟨d q₀.2.1 q₀.2.2 / 2, half_pos hq₀_pos, fun x x' hle r hr ↦
      le_of_lt (lt_of_not_ge fun hge ↦ ?_)⟩
    linarith [show d q₀.2.1 q₀.2.2 ≤ d x x' from isMinOn_iff.mp hmin (r, x, x') ⟨hr, hge⟩]

private lemma exists_eta_delta_L_for_m [CompactSpace X]
    [CompactSpace Y] [T2Space Y]
    (hπ : Flow.IsFlowEquivalence π ϕ ψ) (hfix : HasNoFixedPoints ϕ)
    {d : X → X → ℝ} (hd : TopologicalSpace.IsCompatibleMetric d)
    {ρ : Y → Y → ℝ} (hρ : TopologicalSpace.IsCompatibleMetric ρ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (K L : ℕ) (η δ : ℝ), 0 < K ∧ 0 < L ∧ η = 1 / (K : ℝ) ∧ 0 < η ∧ η < ε ∧
      0 < δ ∧ δ < η ∧
      (∀ s s' : ℝ, |s - s'| ≤ 3 * η → ∀ y : Y, ρ (ψ s y) (ψ s' y) ≤ ε / 2) ∧
      (∀ x x' : X, d x x' ≤ δ → ρ (π x) (π x') ≤ ε / 2) ∧
      (∀ x x' : X, d x x' ≤ δ → ∀ r ∈ Icc (0 : ℝ) 1,
        |timeReparam hπ r x - timeReparam hπ r x'| ≤ η) ∧
      (K : ℝ) * reparamMax hπ ≤ (L : ℝ) := by
  obtain ⟨η₀, hη₀_pos, _, hη₀⟩ := exists_pos_forall_flow_dist_le hρ ψ (half_pos hε)
  obtain ⟨K, hK⟩ := exists_nat_gt (max (3 / η₀) (1 / ε))
  have hK_pos_nat : 0 < K := by
    by_contra h0; have hK0 : K = 0 := by omega
    rw [hK0, Nat.cast_zero] at hK
    linarith [lt_of_lt_of_le (div_pos (by norm_num : (0 : ℝ) < 3) hη₀_pos)
      (le_max_left (3 / η₀) (1 / ε))]
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK_pos_nat
  let η : ℝ := 1 / (K : ℝ)
  have hη_pos : 0 < η := one_div_pos.mpr hK_pos
  have hη_lt_eps : η < ε := by
    have h1 := (div_lt_iff₀ hε).mp ((le_max_right _ _).trans_lt hK)
    dsimp [η]; rw [div_lt_iff₀ hK_pos]; linarith
  have h3η_le : 3 * η ≤ η₀ := by
    have h1 := (div_lt_iff₀ hη₀_pos).mp ((le_max_left _ _).trans_lt hK)
    dsimp [η]; rw [show 3 * (1 / (K : ℝ)) = 3 / (K : ℝ) by ring, div_le_iff₀ hK_pos]; linarith
  have hρπ_cont : Continuous fun p : X × X ↦ ρ (π p.1) (π p.2) :=
    hρ.continuous.comp
      ((π.continuous.comp continuous_fst).prodMk (π.continuous.comp continuous_snd))
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := exists_pos_forall_lt_of_compact_continuous
    (f := fun x x' ↦ ρ (π x) (π x')) (g := d) (ε := ε / 2)
    hρπ_cont hd.continuous fun x x' hge ↦ hd.dist_pos.mpr fun heq ↦ by
      rw [heq, hρ.dist_self] at hge; linarith
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := exists_pos_forall_Icc_abs_timeReparam_sub_le hπ hfix hd hη_pos
  let δ : ℝ := min (min (δ₁ / 2) δ₂) (η / 2)
  have hδ_pos : 0 < δ := lt_min (lt_min (half_pos hδ₁_pos) hδ₂_pos) (half_pos hη_pos)
  let L : ℕ := max 1 (Nat.ceil ((K : ℝ) * reparamMax hπ))
  refine ⟨K, L, η, δ, hK_pos_nat, lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _), rfl, hη_pos,
    hη_lt_eps, hδ_pos, (min_le_right _ _).trans_lt (half_lt_self hη_pos),
    fun s s' hss' y ↦ hη₀ s s' (hss'.trans h3η_le) y,
    fun x x' hle ↦ (hδ₁ x x' (hle.trans_lt ((min_le_left _ _).trans_lt
      ((min_le_left _ _).trans_lt (half_lt_self hδ₁_pos))))).le,
    fun x x' hle r hr ↦ hδ₂ x x' (hle.trans ((min_le_left _ _).trans (min_le_right _ _))) r hr,
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)⟩

/-- **Lemma 5.3** of `arXiv:2602.22643v1`: for chosen $\eta = 1/K < \varepsilon$, $\delta < \eta$,
and $L \ge K M$, every $N, n \ge 1$ satisfies
$$\log \mathrm{part}_\varepsilon(Y, \rho^\psi_{[0, m N n]}) \le
\log \mathrm{part}_{\delta / N}(H, (d \times_{\ell^\infty} \mathsf{D})^{\varphi \times \sigma}_{[0,
N n]}) + \log \#A_{n, N}.$$ -/
theorem log_partEps_psi_le_reparamGraphFlow_add_log_countingSet
    [CompactSpace X] [Nonempty X] [CompactSpace Y] [T2Space Y]
    {d : X → X → ℝ} (hd : TopologicalSpace.IsCompatibleMetric d)
    {ρ : Y → Y → ℝ} (hρ : TopologicalSpace.IsCompatibleMetric ρ)
    (hπ : Flow.IsFlowEquivalence π ϕ ψ) (hfix : HasNoFixedPoints ϕ)
    {K L : ℕ} {η δ ε : ℝ} (hε : 0 < ε) (hη_eq : η = 1 / (K : ℝ))
    (hη_pos : 0 < η) (hδ_pos : 0 < δ) (hδ_lt : δ < η)
    (hψ_unif : ∀ s s' : ℝ, |s - s'| ≤ 3 * η → ∀ y : Y, ρ (ψ s y) (ψ s' y) ≤ ε / 2)
    (hπ_unif : ∀ x x' : X, d x x' ≤ δ → ρ (π x) (π x') ≤ ε / 2)
    (hθ_unif : ∀ x x' : X, d x x' ≤ δ → ∀ r ∈ Icc (0 : ℝ) 1,
      |timeReparam hπ r x - timeReparam hπ r x'| ≤ η)
    (hKL : (K : ℝ) * reparamMax hπ ≤ (L : ℝ))
    {N n : ℕ} (hN : 0 < N) (hn : 0 < n) :
    Real.log (partEps (flowBowenDistIcc ψ ρ (reparamMin hπ * (N : ℝ) * (n : ℝ))) ε : ℝ) ≤
      Real.log (partEps (flowBowenDistIcc (reparamGraphFlow hπ hfix)
        (fun p q : ReparamGraphH hπ ↦
          max (d p.1.1 q.1.1) (dyadicContinuousDist hπ p.1.2 q.1.2))
        ((N : ℝ) * (n : ℝ))) (δ / (N : ℝ)) : ℝ) +
      Real.log ((countingSet L n N).card : ℝ) := by
  let _ : Nonempty Y := Nonempty.map π ‹Nonempty X›
  let _ : CompactSpace (ReparamGraphH hπ) := compactSpace_reparamGraphH hπ hfix
  let dH : ReparamGraphH hπ → ReparamGraphH hπ → ℝ := fun p q ↦
    max (d p.1.1 q.1.1) (dyadicContinuousDist hπ p.1.2 q.1.2)
  have hdH : TopologicalSpace.IsCompatibleMetric dH :=
    (hd.prod (isCompatibleMetric_dyadicContinuousDist hπ hfix)).comap
      Topology.IsEmbedding.subtypeVal
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hδN_pos : 0 < δ / (N : ℝ) := div_pos hδ_pos hN_pos
  obtain ⟨f, hf⟩ := exists_isEpsPartition_fin_partEps
    (isCompatibleMetric_flowBowenDistIcc (reparamGraphFlow hπ hfix) hdH ((N : ℝ) * (n : ℝ))) hδN_pos
  let θidx (x : X) (j : Fin n) : ℕ :=
    Nat.floor (timeReparam hπ ((N * (j.1 + 1) : ℕ) : ℝ) x / η)
  have hθidx_mem : ∀ x : X, θidx x ∈ countingSet L n N := fun x ↦ by
    rw [mem_countingSet]
    refine ⟨fun i j hij ↦ Nat.floor_mono (div_le_div_of_nonneg_right ?_ hη_pos.le), fun j ↦ ?_⟩
    · exact (strictMono_timeReparam hπ x).monotone
        (by exact_mod_cast Nat.mul_le_mul_left N (Nat.add_le_add_right hij 1))
    · have hle_max := timeReparam_natCast_le_reparamMax_mul hπ hfix (N * (j.1 + 1)) x
      refine Nat.floor_le_of_le ?_
      calc timeReparam hπ ((N * (j.1 + 1) : ℕ) : ℝ) x / η
          ≤ (reparamMax hπ * ((N * (j.1 + 1) : ℕ) : ℝ)) * (K : ℝ) := by
            rw [hη_eq, div_div_eq_mul_div, div_one]
            exact mul_le_mul_of_nonneg_right hle_max (Nat.cast_nonneg K)
        _ = ((K : ℝ) * reparamMax hπ) * (N : ℝ) * ((j.1 + 1 : ℕ) : ℝ) := by push_cast; ring
        _ ≤ (L : ℝ) * (N : ℝ) * (n : ℝ) := mul_le_mul (mul_le_mul_of_nonneg_right hKL hN_pos.le)
            (by exact_mod_cast Nat.succ_le_of_lt j.2) (by positivity) (by positivity)
        _ = ((L * N * n : ℕ) : ℝ) := by push_cast; ring
  let g : Y → Fin (partEps (flowBowenDistIcc (reparamGraphFlow hπ hfix) dH ((N : ℝ) * (n : ℝ)))
      (δ / (N : ℝ))) × countingSet L n N := fun y ↦
    (f (reparamGraphFactorMap hπ (π.symm y)), ⟨θidx (π.symm y), hθidx_mem (π.symm y)⟩)
  have hg : IsEpsPartition (flowBowenDistIcc ψ ρ (reparamMin hπ * (N : ℝ) * (n : ℝ))) ε g := by
    intro y y' hgy
    have hf_eq := congrArg Prod.fst hgy
    have hθ_eq := congrArg (Subtype.val ∘ Prod.snd) hgy
    let x := π.symm y; let x' := π.symm y'
    have hblock : ∀ i : ℕ, i ≤ n →
        |timeReparam hπ ((N * i : ℕ) : ℝ) x - timeReparam hπ ((N * i : ℕ) : ℝ) x'| ≤ η := by
      intro i hi
      rcases Nat.eq_zero_or_pos i with rfl | hi_pos
      · simp [hη_pos.le]
      · have hfl := congrFun hθ_eq ⟨i - 1, by omega⟩
        change θidx x ⟨i - 1, _⟩ = θidx x' ⟨i - 1, _⟩ at hfl
        dsimp only [θidx] at hfl
        rw [show N * (i - 1 + 1) = N * i by rw [Nat.sub_add_cancel hi_pos]] at hfl
        have hnn_x : 0 ≤ timeReparam hπ ((N * i : ℕ) : ℝ) x / η :=
          div_nonneg ((timeReparam_nonneg_iff hπ _ x).mpr (Nat.cast_nonneg _)) hη_pos.le
        have hnn_x' : 0 ≤ timeReparam hπ ((N * i : ℕ) : ℝ) x' / η :=
          div_nonneg ((timeReparam_nonneg_iff hπ _ x').mpr (Nat.cast_nonneg _)) hη_pos.le
        have hx1 := Nat.floor_le hnn_x
        have hx2 := Nat.lt_floor_add_one (timeReparam hπ ((N * i : ℕ) : ℝ) x / η)
        have hx'1 := Nat.floor_le hnn_x'
        have hx'2 := Nat.lt_floor_add_one (timeReparam hπ ((N * i : ℕ) : ℝ) x' / η)
        rw [hfl] at hx1 hx2
        have hdiv_abs : |timeReparam hπ ((N * i : ℕ) : ℝ) x / η -
            timeReparam hπ ((N * i : ℕ) : ℝ) x' / η| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
        rwa [← sub_div, abs_div, abs_of_pos hη_pos, div_le_one hη_pos] at hdiv_abs
    have hgraph_le : ∀ s ∈ Icc (0 : ℝ) ((N : ℝ) * (n : ℝ)),
        d (ϕ s x) (ϕ s x') ≤ δ / (N : ℝ) ∧
        dyadicContinuousDist hπ (reparamFactorMap hπ (ϕ s x))
          (reparamFactorMap hπ (ϕ s x')) ≤ δ / (N : ℝ) := fun s hs ↦ by
      have hbow := (flowBowenDistIcc_le_iff (reparamGraphFlow hπ hfix) hdH).mp
        (hf _ _ hf_eq) s ⟨hs.1, hs.2.trans (le_max_left _ _)⟩
      have hsh : ∀ z : X,
          reparamFactorShift hπ hfix s (reparamFactorMap hπ z) =
            reparamFactorMap hπ (ϕ s z) := fun z ↦
        Subtype.ext <| funext fun t ↦ by simp [reparamCocycleFn, ϕ.map_add]
      simp only [reparamGraphFlow_apply, coe_reparamGraphFactorMap, hsh, dH] at hbow
      exact max_le_iff.mp hbow
    have hd_le : ∀ s ∈ Icc (0 : ℝ) ((N : ℝ) * (n : ℝ)), d (ϕ s x) (ϕ s x') ≤ δ := fun s hs ↦
      (hgraph_le s hs).1.trans (div_le_self hδ_pos.le (by exact_mod_cast hN))
    have hunit_le : ∀ l : ℕ, l ≤ N * n →
        |timeReparam hπ 1 (ϕ (l : ℝ) x) - timeReparam hπ 1 (ϕ (l : ℝ) x')| ≤ η / (N : ℝ) := by
      intro l hl
      have hdyad := (hgraph_le (l : ℝ) ⟨Nat.cast_nonneg l, by exact_mod_cast hl⟩).2
      have hzero := abs_sub_zero_le_dyadicContinuousDist hπ hfix
        (reparamFactorMap hπ (ϕ (l : ℝ) x)) (reparamFactorMap hπ (ϕ (l : ℝ) x'))
      simp only [coe_reparamFactorMap, reparamCocycleFn_apply, Flow.map_zero_apply] at hzero
      exact hzero.trans (hdyad.trans (div_le_div_of_nonneg_right hδ_lt.le hN_pos.le))
    have hint_le : ∀ i : ℕ, i ≤ N * n →
        |timeReparam hπ (i : ℝ) x - timeReparam hπ (i : ℝ) x'| ≤ 2 * η := fun i hi ↦ by
      let q := i / N; let r := i % N
      have hq_le : q ≤ n := Nat.div_le_of_le_mul (Nat.le_trans hi (by rw [mul_comm]))
      have hr_lt : r < N := Nat.mod_lt i hN
      have hi_eq : i = r + N * q := by rw [add_comm, Nat.div_add_mod i N]
      have hdec : ∀ z : X, timeReparam hπ (i : ℝ) z =
          (∑ l ∈ Finset.range r, timeReparam hπ 1 (ϕ ((N * q + l : ℕ) : ℝ) z)) +
            timeReparam hπ ((N * q : ℕ) : ℝ) z := fun z ↦ by
        rw [hi_eq, Nat.cast_add, timeReparam_add hπ hfix (r : ℝ) ((N * q : ℕ) : ℝ) z,
          timeReparam_natCast_eq_sum hπ hfix r (ϕ ((N * q : ℕ) : ℝ) z)]
        congr 1; refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [← ϕ.map_add, ← Nat.cast_add, add_comm l (N * q)]
      rw [hdec x, hdec x', add_sub_add_comm]
      have hsum_le : (∑ l ∈ Finset.range r, |timeReparam hπ 1 (ϕ ((N * q + l : ℕ) : ℝ) x) -
          timeReparam hπ 1 (ϕ ((N * q + l : ℕ) : ℝ) x')|) ≤ η := by
        calc (∑ l ∈ Finset.range r, |timeReparam hπ 1 (ϕ ((N * q + l : ℕ) : ℝ) x) -
              timeReparam hπ 1 (ϕ ((N * q + l : ℕ) : ℝ) x')|)
            ≤ ∑ _ ∈ Finset.range r, η / (N : ℝ) := Finset.sum_le_sum fun l hl ↦
              hunit_le (N * q + l) (by rw [Finset.mem_range] at hl; omega)
          _ = (r : ℝ) * (η / (N : ℝ)) := by simp
          _ ≤ (N : ℝ) * (η / (N : ℝ)) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hr_lt.le) (by positivity)
          _ = η := mul_div_cancel₀ η hN_pos.ne'
      calc |∑ l ∈ Finset.range r, timeReparam hπ 1 (ϕ ((N * q + l : ℕ) : ℝ) x) -
            ∑ l ∈ Finset.range r, timeReparam hπ 1 (ϕ ((N * q + l : ℕ) : ℝ) x') +
            (timeReparam hπ ((N * q : ℕ) : ℝ) x - timeReparam hπ ((N * q : ℕ) : ℝ) x')|
          ≤ |∑ l ∈ Finset.range r, (timeReparam hπ 1 (ϕ ((N * q + l : ℕ) : ℝ) x) -
              timeReparam hπ 1 (ϕ ((N * q + l : ℕ) : ℝ) x'))| +
              |timeReparam hπ ((N * q : ℕ) : ℝ) x - timeReparam hπ ((N * q : ℕ) : ℝ) x'| := by
            rw [Finset.sum_sub_distrib]; exact abs_add_le _ _
        _ ≤ η + η := add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans hsum_le) (hblock q hq_le)
        _ = 2 * η := by ring
    have hcont_le : ∀ t ∈ Icc (0 : ℝ) ((N : ℝ) * (n : ℝ)),
        |timeReparam hπ t x - timeReparam hπ t x'| ≤ 3 * η := fun t ht ↦ by
      let i := Nat.floor t; let u := t - (i : ℝ)
      have hi_le : i ≤ N * n := Nat.floor_le_of_le (by exact_mod_cast ht.2)
      have hu_mem : u ∈ Icc (0 : ℝ) 1 :=
        ⟨sub_nonneg.mpr (Nat.floor_le ht.1), sub_le_iff_le_add'.mpr (Nat.lt_floor_add_one t).le⟩
      have hx_t :
          timeReparam hπ t x = timeReparam hπ u (ϕ (i : ℝ) x) + timeReparam hπ (i : ℝ) x := by
        simpa [u, sub_add_cancel] using timeReparam_add hπ hfix u (i : ℝ) x
      have hx'_t : timeReparam hπ t x' =
          timeReparam hπ u (ϕ (i : ℝ) x') + timeReparam hπ (i : ℝ) x' := by
        simpa [u, sub_add_cancel] using timeReparam_add hπ hfix u (i : ℝ) x'
      rw [hx_t, hx'_t, add_sub_add_comm]
      exact (abs_add_le _ _).trans (by
        linarith [hθ_unif (ϕ (i : ℝ) x) (ϕ (i : ℝ) x')
          (hd_le (i : ℝ) ⟨Nat.cast_nonneg i, by exact_mod_cast hi_le⟩) u hu_mem, hint_le i hi_le])
    refine (flowBowenDistIcc_le_iff ψ hρ).mpr fun s hs ↦ ?_
    have hm_pos : 0 < reparamMin hπ := reparamMin_pos hπ hfix
    rw [max_eq_left (by positivity)] at hs
    let e := StrictMono.orderIsoOfSurjective (fun u : ℝ ↦ timeReparam hπ u x)
      (strictMono_timeReparam hπ x) (surjective_timeReparam hπ x)
    let t := e.symm s
    have hθt : timeReparam hπ t x = s := e.apply_symm_apply s
    have ht_nonneg : 0 ≤ t := (timeReparam_nonneg_iff hπ t x).mp (hθt.symm ▸ hs.1)
    have ht_le : t ≤ (N : ℝ) * (n : ℝ) := by
      have hθ_Nn : timeReparam hπ t x ≤ timeReparam hπ ((N * n : ℕ) : ℝ) x :=
        hθt.symm ▸ (hs.2.trans_eq (by push_cast; ring) |>.trans
          (reparamMin_mul_le_timeReparam_natCast hπ hfix (N * n) x))
      have hmono := (strictMono_timeReparam hπ x).le_iff_le.mp hθ_Nn
      push_cast at hmono; exact hmono
    have ht_mem : t ∈ Icc (0 : ℝ) ((N : ℝ) * (n : ℝ)) := ⟨ht_nonneg, ht_le⟩
    have hy_eq : ψ s y = π (ϕ t x) := by
      rw [← hθt, show y = π x from (π.apply_symm_apply y).symm, psi_timeReparam]
    have hy'_eq : ψ (timeReparam hπ t x') y' = π (ϕ t x') := by
      rw [show y' = π x' from (π.apply_symm_apply y').symm, psi_timeReparam]
    calc ρ (ψ s y) (ψ s y')
        ≤ ρ (ψ s y) (ψ (timeReparam hπ t x') y') + ρ (ψ (timeReparam hπ t x') y') (ψ s y') :=
          hρ.dist_triangle _ _ _
      _ = ρ (π (ϕ t x)) (π (ϕ t x')) +
            ρ (ψ (timeReparam hπ t x') y') (ψ (timeReparam hπ t x) y') := by
          rw [hy_eq, hy'_eq, hθt]
      _ ≤ ε / 2 + ε / 2 := add_le_add (hπ_unif (ϕ t x) (ϕ t x') (hd_le t ht_mem))
          (hψ_unif (timeReparam hπ t x') (timeReparam hπ t x)
            (by rw [abs_sub_comm]; exact hcont_le t ht_mem) y')
      _ = ε := by ring
  have hpart_le : partEps (flowBowenDistIcc ψ ρ (reparamMin hπ * (N : ℝ) * (n : ℝ))) ε ≤
      partEps (flowBowenDistIcc (reparamGraphFlow hπ hfix) dH ((N : ℝ) * (n : ℝ))) (δ / (N : ℝ)) *
        (countingSet L n N).card := by
    simpa [Fintype.card_coe] using (partEps_le_card_of_isEpsPartition hg)
  have hpos_lhs : (0 : ℝ) <
      (partEps (flowBowenDistIcc ψ ρ (reparamMin hπ * (N : ℝ) * (n : ℝ))) ε : ℝ) :=
    Nat.cast_pos.mpr (partEps_pos (isCompatibleMetric_flowBowenDistIcc ψ hρ _) hε)
  have hpos_rhs1 : (0 : ℝ) < (partEps (flowBowenDistIcc (reparamGraphFlow hπ hfix) dH
      ((N : ℝ) * (n : ℝ))) (δ / (N : ℝ)) : ℝ) :=
    Nat.cast_pos.mpr (partEps_pos (isCompatibleMetric_flowBowenDistIcc _ hdH _) hδN_pos)
  have hpos_rhs2 : (0 : ℝ) < ((countingSet L n N).card : ℝ) := Nat.cast_pos.mpr
    (Finset.card_pos.mpr
      ⟨fun _ ↦ 0, mem_countingSet.mpr ⟨fun _ _ _ ↦ le_rfl, fun _ ↦ Nat.zero_le _⟩⟩)
  rw [← Real.log_mul hpos_rhs1.ne' hpos_rhs2.ne']
  exact Real.log_le_log hpos_lhs (by exact_mod_cast hpart_le)

/-- **Estimate for $m$ (Section 5.2)**:
$m \cdot \mathrm{h}_{\mathsf{top}}(Y, \psi) \le \mathrm{h}_{\mathsf{top}}(X, \varphi)$
for weakly equivalent fixed-point-free flows on compact metrizable spaces. -/
theorem ofReal_reparamMin_mul_topEntropyFlow_le
    [CompactSpace X] [TopologicalSpace.MetrizableSpace X] [Nonempty X]
    [CompactSpace Y] [TopologicalSpace.MetrizableSpace Y]
    (hπ : Flow.IsFlowEquivalence π ϕ ψ) (hfix : HasNoFixedPoints ϕ) :
    ENNReal.ofReal (reparamMin hπ) * topEntropyFlow ψ ≤ topEntropyFlow ϕ := by
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_isCompatibleMetric X
  obtain ⟨ρ, hρ⟩ := TopologicalSpace.exists_isCompatibleMetric Y
  let _ : T2Space Y := hρ.t2Space
  let _ : Nonempty Y := Nonempty.map π ‹Nonempty X›
  let _ : CompactSpace (ReparamGraphH hπ) := compactSpace_reparamGraphH hπ hfix
  let dH : ReparamGraphH hπ → ReparamGraphH hπ → ℝ := fun p q ↦
    max (d p.1.1 q.1.1) (dyadicContinuousDist hπ p.1.2 q.1.2)
  have hdH : TopologicalSpace.IsCompatibleMetric dH :=
    (hd.prod (isCompatibleMetric_dyadicContinuousDist hπ hfix)).comap
      Topology.IsEmbedding.subtypeVal
  have hm_pos : 0 < reparamMin hπ := reparamMin_pos hπ hfix
  rw [topEntropyFlow_eq_sSup_flowPartScaleEntropy ψ hρ, ENNReal.mul_sSup]
  refine iSup₂_le ?_
  rintro _ ⟨ε, hε, rfl⟩
  rw [← ENNReal.ofReal_mul hm_pos.le]
  obtain ⟨K, L, η, δ, hK, hL, hη_eq, hη_pos, _, hδ_pos, hδ_lt,
    hψ_unif, hπ_unif, hθ_unif, hKL⟩ := exists_eta_delta_L_for_m hπ hfix hd hρ hε
  have hN_bound : ∀ N : ℕ, 0 < N →
      ENNReal.ofReal (reparamMin hπ * flowPartScaleEntropy ψ ρ ε) ≤
        topEntropyFlow ϕ + ENNReal.ofReal ((1 / (N : ℝ)) * countingLimit L N) := by
    intro N hN
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hδN_pos : 0 < δ / (N : ℝ) := div_pos hδ_pos hN_pos
    have hmN_pos : 0 < reparamMin hπ * (N : ℝ) := mul_pos hm_pos hN_pos
    have hlim_lhs : Tendsto (fun n : ℕ ↦
        Real.log (partEps (flowBowenDistIcc ψ ρ (reparamMin hπ * (N : ℝ) * (n : ℝ))) ε : ℝ) /
          (n : ℝ)) atTop (𝓝 ((reparamMin hπ * (N : ℝ)) * flowPartScaleEntropy ψ ρ ε)) := by
      have hcomp := (tendsto_log_partEps_flowBowenDistIcc_div_atTop ψ hρ hε).comp
        (Tendsto.const_mul_atTop hmN_pos tendsto_natCast_atTop_atTop)
      refine (hcomp.const_mul (reparamMin hπ * (N : ℝ))).congr' ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      dsimp only [Function.comp_apply]
      field_simp [hmN_pos.ne', hn_pos.ne']
    have hlim_rhs1 : Tendsto (fun n : ℕ ↦
        Real.log (partEps (flowBowenDistIcc (reparamGraphFlow hπ hfix) dH ((N : ℝ) * (n : ℝ)))
          (δ / (N : ℝ)) : ℝ) / (n : ℝ)) atTop
        (𝓝 ((N : ℝ) * flowPartScaleEntropy (reparamGraphFlow hπ hfix) dH (δ / (N : ℝ)))) := by
      have hcomp := (tendsto_log_partEps_flowBowenDistIcc_div_atTop
        (reparamGraphFlow hπ hfix) hdH hδN_pos).comp
        (Tendsto.const_mul_atTop hN_pos tendsto_natCast_atTop_atTop)
      refine (hcomp.const_mul (N : ℝ)).congr' ?_
      filter_upwards [eventually_gt_atTop 0] with n _
      dsimp only [Function.comp_apply]
      rw [mul_div_assoc', mul_div_mul_left _ _ hN_pos.ne']
    have hle_mul : (reparamMin hπ * (N : ℝ)) * flowPartScaleEntropy ψ ρ ε ≤
        (N : ℝ) * flowPartScaleEntropy (reparamGraphFlow hπ hfix) dH (δ / (N : ℝ)) +
          countingLimit L N := by
      refine le_of_tendsto_of_tendsto hlim_lhs
        (hlim_rhs1.add (tendsto_log_card_countingSet_div_atTop hL hN)) ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      rw [← add_div]
      exact div_le_div_of_nonneg_right
        (log_partEps_psi_le_reparamGraphFlow_add_log_countingSet hd hρ hπ hfix hε
          hη_eq hη_pos hδ_pos hδ_lt hψ_unif hπ_unif hθ_unif hKL hN hn) hn_pos.le
    have hle_div : reparamMin hπ * flowPartScaleEntropy ψ ρ ε ≤
        flowPartScaleEntropy (reparamGraphFlow hπ hfix) dH (δ / (N : ℝ)) +
          (1 / (N : ℝ)) * countingLimit L N := by
      have := div_le_div_of_nonneg_right hle_mul hN_pos.le
      calc reparamMin hπ * flowPartScaleEntropy ψ ρ ε
          = ((reparamMin hπ * (N : ℝ)) * flowPartScaleEntropy ψ ρ ε) / (N : ℝ) := by
            field_simp [hN_pos.ne']
        _ ≤ ((N : ℝ) * flowPartScaleEntropy (reparamGraphFlow hπ hfix) dH (δ / (N : ℝ)) +
              countingLimit L N) / (N : ℝ) := this
        _ = flowPartScaleEntropy (reparamGraphFlow hπ hfix) dH (δ / (N : ℝ)) +
              (1 / (N : ℝ)) * countingLimit L N := by field_simp [hN_pos.ne']
    have hH_le : ENNReal.ofReal (flowPartScaleEntropy (reparamGraphFlow hπ hfix) dH (δ / (N : ℝ))) ≤
        topEntropyFlow ϕ := by
      refine le_trans ?_ (topEntropyFlow_reparamGraphFlow_le hπ hfix)
      rw [topEntropyFlow_def]
      exact le_sSup ⟨dH, hdH, δ / (N : ℝ), hδN_pos, rfl⟩
    exact (ENNReal.ofReal_le_ofReal hle_div).trans
      (ENNReal.ofReal_add_le.trans (add_le_add hH_le le_rfl))
  have hlim_zero : Tendsto (fun N : ℕ ↦
      topEntropyFlow ϕ + ENNReal.ofReal ((1 / (N : ℝ)) * countingLimit L N)) atTop
      (𝓝 (topEntropyFlow ϕ)) := by
    have h := (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_inv_mul_countingSet_limit_atTop hL)).const_add (topEntropyFlow ϕ)
    simpa only [Function.comp_apply, ENNReal.ofReal_zero, add_zero] using h
  exact ge_of_tendsto hlim_zero ((eventually_gt_atTop 0).mono fun N hN ↦ hN_bound N hN)

end EstimateForMin

/-! ### Section 5.3: Estimate for $M$, Theorem 5.1, and Non-Vacuity on `AddCircle (1 : ℝ)` -/

section EstimateForMaxAndTheorem

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {π : X ≃ₜ Y} {ϕ : Flow ℝ X} {ψ : Flow ℝ Y}

/-- **Estimate for $M$ (Section 5.3)**:
$\mathrm{h}_{\mathsf{top}}(X, \varphi) \le M \cdot \mathrm{h}_{\mathsf{top}}(Y, \psi)$. -/
theorem topEntropyFlow_le_ofReal_reparamMax_mul
    [CompactSpace X] [TopologicalSpace.MetrizableSpace X] [Nonempty X]
    [CompactSpace Y] [TopologicalSpace.MetrizableSpace Y]
    (hπ : Flow.IsFlowEquivalence π ϕ ψ) (hfix : HasNoFixedPoints ϕ) :
    topEntropyFlow ϕ ≤ ENNReal.ofReal (reparamMax hπ) * topEntropyFlow ψ := by
  obtain ⟨_, hρ⟩ := TopologicalSpace.exists_isCompatibleMetric Y
  let _ : T2Space Y := hρ.t2Space
  let _ : Nonempty Y := Nonempty.map π ‹Nonempty X›
  have hM_pos : 0 < reparamMax hπ := reparamMax_pos hπ hfix
  let ψM := rescaledFlow ψ (reparamMax hπ)
  have hψϕ : Flow.IsFlowEquivalence π.symm ψM ϕ :=
    isFlowEquivalence_rescaledFlow_left hπ.symm hM_pos
  have hfix_ψM : HasNoFixedPoints ψM := (hfix.of_isFlowEquivalence hπ).rescaledFlow hM_pos.ne'
  have hm_est := ofReal_reparamMin_mul_topEntropyFlow_le hψϕ hfix_ψM
  rw [reparamMin_symm_rescaledFlow_reparamMax_eq_one hπ hfix hψϕ, ENNReal.ofReal_one, one_mul]
    at hm_est
  have hresc : topEntropyFlow ψM = ENNReal.ofReal (reparamMax hπ) * topEntropyFlow ψ := by
    simpa [abs_of_pos hM_pos] using topEntropyFlow_rescaled_eq ψ ψM (rescaledFlow_apply ψ _)
  exact hm_est.trans_eq hresc

/-- **Theorem 5.1 of `arXiv:2602.22643v1` (Ohno's topological entropy relation)**:
For weakly equivalent continuous $\mathbb{R}$-flows $(X, \varphi)$ and $(Y, \psi)$ without fixed
points on compact metrizable spaces,
$$m \cdot \mathrm{h}_{\mathsf{top}}(Y, \psi) \le \mathrm{h}_{\mathsf{top}}(X, \varphi) \le
M \cdot \mathrm{h}_{\mathsf{top}}(Y, \psi).$$ -/
theorem topEntropyFlow_weaklyEquivalent_bounds
    [CompactSpace X] [TopologicalSpace.MetrizableSpace X] [Nonempty X]
    [CompactSpace Y] [TopologicalSpace.MetrizableSpace Y]
    (hπ : Flow.IsFlowEquivalence π ϕ ψ) (hfix : HasNoFixedPoints ϕ) :
    ENNReal.ofReal (reparamMin hπ) * topEntropyFlow ψ ≤ topEntropyFlow ϕ ∧
      topEntropyFlow ϕ ≤ ENNReal.ofReal (reparamMax hπ) * topEntropyFlow ψ :=
  ⟨ofReal_reparamMin_mul_topEntropyFlow_le hπ hfix, topEntropyFlow_le_ofReal_reparamMax_mul hπ hfix⟩

/-- **Theorem 5.1 proportionality corollary**: if $(X, \varphi)$ and $(Y, \psi)$ are weakly
equivalent fixed-point-free flows on compact metrizable spaces, then there exists $0 < C < \infty$
such that $\mathrm{h}_{\mathsf{top}}(X, \varphi) = C \cdot \mathrm{h}_{\mathsf{top}}(Y, \psi)$.
-/
theorem exists_pos_topEntropyFlow_eq_mul_of_areWeaklyEquivalent
    [CompactSpace X] [TopologicalSpace.MetrizableSpace X] [Nonempty X]
    [CompactSpace Y] [TopologicalSpace.MetrizableSpace Y]
    (hweq : AreWeaklyEquivalent ϕ ψ) (hfix : HasNoFixedPoints ϕ) :
    ∃ C : ℝ, 0 < C ∧ topEntropyFlow ϕ = ENNReal.ofReal C * topEntropyFlow ψ := by
  obtain ⟨_, hρ⟩ := TopologicalSpace.exists_isCompatibleMetric Y
  let _ : T2Space Y := hρ.t2Space
  obtain ⟨π, hπ⟩ := hweq
  obtain ⟨hlo, hhi⟩ := topEntropyFlow_weaklyEquivalent_bounds hπ hfix
  have hm_pos : 0 < reparamMin hπ := reparamMin_pos hπ hfix
  rcases eq_or_ne (topEntropyFlow ψ) 0 with h0 | hne0
  · refine ⟨reparamMin hπ, hm_pos, ?_⟩
    rw [h0, mul_zero] at hhi ⊢; exact le_antisymm hhi bot_le
  · rcases eq_or_ne (topEntropyFlow ψ) ⊤ with htop | hne_top
    · refine ⟨reparamMin hπ, hm_pos, ?_⟩
      have hm0 : ENNReal.ofReal (reparamMin hπ) ≠ 0 := (ENNReal.ofReal_pos.mpr hm_pos).ne'
      rw [htop, ENNReal.mul_top hm0] at hlo ⊢; exact top_le_iff.mp hlo
    · have hψ_pos : 0 < (topEntropyFlow ψ).toReal := ENNReal.toReal_pos hne0 hne_top
      have hϕ_ne0 : topEntropyFlow ϕ ≠ 0 := by
        intro hϕ0; rw [hϕ0, nonpos_iff_eq_zero, mul_eq_zero] at hlo
        rcases hlo with hm0 | hψ0
        · exact (ENNReal.ofReal_pos.mpr hm_pos).ne' hm0
        · exact hne0 hψ0
      have hϕ_ne_top : topEntropyFlow ϕ ≠ ⊤ := by
        intro hϕtop; rw [hϕtop, top_le_iff, ENNReal.mul_eq_top] at hhi
        rcases hhi with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact hne_top h2
        · exact ENNReal.ofReal_ne_top h1
      have hϕ_pos : 0 < (topEntropyFlow ϕ).toReal := ENNReal.toReal_pos hϕ_ne0 hϕ_ne_top
      let C : ℝ := (topEntropyFlow ϕ).toReal / (topEntropyFlow ψ).toReal
      refine ⟨C, div_pos hϕ_pos hψ_pos, ?_⟩
      calc topEntropyFlow ϕ = ENNReal.ofReal (topEntropyFlow ϕ).toReal :=
            (ENNReal.ofReal_toReal hϕ_ne_top).symm
        _ = ENNReal.ofReal (C * (topEntropyFlow ψ).toReal) := by
            dsimp [C]; rw [div_mul_cancel₀ _ hψ_pos.ne']
        _ = ENNReal.ofReal C * ENNReal.ofReal (topEntropyFlow ψ).toReal :=
            ENNReal.ofReal_mul (div_pos hϕ_pos hψ_pos).le
        _ = ENNReal.ofReal C * topEntropyFlow ψ := by rw [ENNReal.ofReal_toReal hne_top]

/-- **Non-vacuity witness on `AddCircle (1 : ℝ)`**: the unit-speed rotation flow and its
speed-$2$ rescaling satisfy the hypotheses of Theorem 5.1 with $m = M = 1 / 2 > 0$. -/
theorem unitAddCircle_topEntropyFlow_weaklyEquivalent_witness :
    let ϕ := Flow.unitAddCircleRotFlow
    let ψ := rescaledFlow Flow.unitAddCircleRotFlow 2
    let hπ := isFlowEquivalence_rescaledFlow_right (Flow.IsFlowEquivalence.refl ϕ) zero_lt_two
    HasNoFixedPoints ϕ ∧
      AreWeaklyEquivalent ϕ ψ ∧
      reparamMin hπ = 1 / 2 ∧
      reparamMax hπ = 1 / 2 ∧
      (ENNReal.ofReal (reparamMin hπ) * topEntropyFlow ψ ≤ topEntropyFlow ϕ ∧
        topEntropyFlow ϕ ≤ ENNReal.ofReal (reparamMax hπ) * topEntropyFlow ψ) := by
  dsimp only
  let ϕ := Flow.unitAddCircleRotFlow
  let ψ := rescaledFlow Flow.unitAddCircleRotFlow 2
  let hπ := isFlowEquivalence_rescaledFlow_right (Flow.IsFlowEquivalence.refl ϕ) zero_lt_two
  obtain ⟨_, _, _, hfix, _, hweq⟩ := hasNoFixedPoints_and_areWeaklyEquivalent_unitAddCircle
  have hθ_eq : ∀ x : AddCircle (1 : ℝ), timeReparam hπ 1 x = 1 / 2 := fun x ↦ by
    have heq := eq_timeReparam_of_properties hπ hfix (x := x) (f := fun t : ℝ ↦ t / 2)
      (fun t ↦ by simp [ϕ, mul_div_cancel₀]) (by simp)
      (fun _ _ hab ↦ div_lt_div_of_pos_right hab zero_lt_two) (continuous_id.div_const 2) 1
    simpa using heq.symm
  have hm_eq : reparamMin hπ = 1 / 2 := by
    rw [reparamMin_def, show Set.range (fun x : AddCircle (1 : ℝ) ↦ timeReparam hπ 1 x) = {1 / 2}
      from Set.ext fun y ↦ by simp [hθ_eq], csInf_singleton]
  have hM_eq : reparamMax hπ = 1 / 2 := by
    rw [reparamMax_def, show Set.range (fun x : AddCircle (1 : ℝ) ↦ timeReparam hπ 1 x) = {1 / 2}
      from Set.ext fun y ↦ by simp [hθ_eq], csSup_singleton]
  exact ⟨hfix, hweq, hm_eq, hM_eq, topEntropyFlow_weaklyEquivalent_bounds hπ hfix⟩

end EstimateForMaxAndTheorem

end Papers.arxiv_2602_22643
