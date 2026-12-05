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

public import Papers.arxiv_2602_22643.FixedPointExampleRoof

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Zero Topological Entropy of the Unbounded-Roof Compactified Flow $(X, \phi)$

This module completes Section 6.3 of Lei Jin and Yixiao Qiao, *Topological entropy, mean dimension,
and weakly equivalent flows* (`arXiv:2602.22643v1`), under standard Lean axioms. Building on the
unbounded roof $\gamma_0$, the compactified flow `(ExampleSpaceX, exampleFlowX)`, and the finite
candidate sets `spanningG` and `spanningV` from `FixedPointExampleRoof`, we prove that
$\{\infty\} \cup G \cup V$ forms a $(2\varepsilon)$-spanning set for
`Dynamics.dynDist (⇑(exampleFlowX.toHomeomorph 1)) distX (n * 4 * 3 ^ n)` for all sufficiently
large $n$, and deduce `topEntropyHomeo (exampleFlowX.toHomeomorph 1) = 0` and
`topEntropyFlow exampleFlowX = 0`.

## Main declarations

- `Papers.«arxiv-2602.22643».exists_params_isSpanningSet_exampleFlowX`: explicit construction of
  parameters $N, K, L, \eta$ such that $\{\infty\} \cup G \cup V$ is $(2\varepsilon)$-spanning
  along horizons $n \cdot 4 \cdot 3^n$ for all $n > N$.
- `Papers.«arxiv-2602.22643».topEntropyHomeo_exampleFlowX_one_eq_zero`: vanishing discrete
  topological entropy `topEntropyHomeo (exampleFlowX.toHomeomorph 1) = 0`.
- `Papers.«arxiv-2602.22643».topEntropyFlow_exampleFlowX_eq_zero`: vanishing flow topological
  entropy `topEntropyFlow exampleFlowX = 0`.

## Source correspondence

Corresponds to the spanning-set verification and zero-entropy conclusion of Section 6.3 of
`arXiv:2602.22643v1`.

-/

public section

open Filter Function Set Topology
open scoped BigOperators ENNReal OnePoint

namespace Papers.arxiv_2602_22643

/-! ### Section 6.3: Spanning Property of $\{\infty\} \cup G \cup V$ and Zero Entropy -/

section FlowXZeroEntropy

private lemma exists_uniform_delta_embedBaseTimeX {distX : ExampleSpaceX → ExampleSpaceX → ℝ}
    (hdX : TopologicalSpace.IsCompatibleMetric distX) (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ q₁ q₂ : BaseSubshift,
      ∀ t₁ ∈ Set.Icc (0 : ℝ) ((N * 4 * 3 ^ N : ℕ) : ℝ),
      ∀ t₂ ∈ Set.Icc (0 : ℝ) ((N * 4 * 3 ^ N : ℕ) : ℝ),
      max (baseDist q₁ q₂) |t₁ - t₂| < δ →
      distX (embedBaseTimeX q₁ t₁) (embedBaseTimeX q₂ t₂) < ε := by
  let T : ℝ := ((N * 4 * 3 ^ N : ℕ) : ℝ)
  let Z := BaseSubshift × Set.Icc (0 : ℝ) T
  have _ : CompactSpace (Set.Icc (0 : ℝ) T) := isCompact_iff_compactSpace.mp isCompact_Icc
  let f : Z → Z → ℝ := fun z₁ z₂ ↦ distX (embedBaseTimeX z₁.1 z₁.2.1) (embedBaseTimeX z₂.1 z₂.2.1)
  let g : Z → Z → ℝ := fun z₁ z₂ ↦ max (baseDist z₁.1 z₂.1) |z₁.2.1 - z₂.2.1|
  have hf_cont : Continuous fun p : Z × Z ↦ f p.1 p.2 :=
    hdX.continuous.comp
      ((continuous_embedBaseTimeX.comp
        (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).comp continuous_fst
        |>.prodMk
      ((continuous_embedBaseTimeX.comp
        (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).comp continuous_snd))
  have hg_cont : Continuous fun p : Z × Z ↦ g p.1 p.2 :=
    (isCompatibleMetric_baseDist.continuous.comp
      ((continuous_fst.comp continuous_fst).prodMk (continuous_fst.comp continuous_snd))).max
      ((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).sub
        (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))).abs
  obtain ⟨δ, hδ, himp⟩ :=
    exists_pos_forall_lt_of_compact_continuous hf_cont hg_cont fun z₁ z₂ hge ↦ by
      have hf_pos : 0 < f z₁ z₂ := hε.trans_le hge
      have hne : z₁ ≠ z₂ := fun heq ↦ by
        rw [heq] at hf_pos
        dsimp [f] at hf_pos
        rw [hdX.dist_self] at hf_pos
        linarith
      by_cases hq : z₁.1 = z₂.1
      · have ht : z₁.2.1 ≠ z₂.2.1 := fun ht_eq ↦ hne (Prod.ext hq (Subtype.ext ht_eq))
        exact lt_of_lt_of_le (abs_pos.mpr (sub_ne_zero.mpr ht)) (le_max_right _ _)
      · exact lt_of_lt_of_le (isCompatibleMetric_baseDist.dist_pos.mpr hq) (le_max_left _ _)
  exact ⟨δ, hδ, fun q₁ q₂ t₁ ht₁ t₂ ht₂ hlt ↦ himp (q₁, ⟨t₁, ht₁⟩) (q₂, ⟨t₂, ht₂⟩) hlt⟩

private lemma baseDist_lt_of_Icc_lt {δ : ℝ} (hδ : 0 < δ) {L : ℕ}
    (hL : (2 : ℝ) / (2 : ℝ) ^ L < δ / 2) {q₁ q₂ : BaseSubshift}
    (hcoord : ∀ i : ℤ, -(L : ℤ) ≤ i → i ≤ (L : ℤ) → dist (q₁.1 i) (q₂.1 i) ≤ δ / 4) :
    baseDist q₁ q₂ < δ := by
  let w : ℕ → ℝ := fun k ↦
    (Finset.Icc (-(k : ℤ)) (k : ℤ)).sup' (Finset.nonempty_Icc.mpr (by omega))
      fun i ↦ dist (q₁.1 i) (q₂.1 i)
  let term : ℕ → ℝ := fun k ↦ w k / (2 : ℝ) ^ k
  have hnn : ∀ k : ℕ, 0 ≤ term k := fun k ↦
    div_nonneg ((dist_nonneg : 0 ≤ dist (q₁.1 0) (q₂.1 0)).trans
      (Finset.le_sup' (fun i ↦ dist (q₁.1 i) (q₂.1 i)) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)))
      (by positivity)
  have hle2 : ∀ k : ℕ, term k ≤ 2 / (2 : ℝ) ^ k := fun k ↦
    div_le_div_of_nonneg_right (Finset.sup'_le _ _ fun i _ ↦ dist_alphabet_le_two _ _)
      (by positivity)
  have hgeom : Summable (fun k : ℕ ↦ (2⁻¹ : ℝ) ^ k) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hsum : Summable term :=
    Summable.of_nonneg_of_le hnn hle2 (by simpa [div_eq_mul_inv] using hgeom.mul_left (2 : ℝ))
  have hsplit : baseDist q₁ q₂ =
      (∑ k ∈ Finset.range (L + 1), term k) + ∑' k : ℕ, term (k + (L + 1)) := by
    rw [baseDist_apply, dyadicShiftDist_def]
    exact (Summable.sum_add_tsum_nat_add (L + 1) hsum).symm
  have hhead : ∑ k ∈ Finset.range (L + 1), term k ≤ δ / 2 := by
    have hterm_le : ∀ k ∈ Finset.range (L + 1), term k ≤ (δ / 4) * (2⁻¹ : ℝ) ^ k := by
      intro k hk
      have hk_le : k ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hwk : w k ≤ δ / 4 := Finset.sup'_le _ _ fun i hi ↦ by
        rw [Finset.mem_Icc] at hi
        exact hcoord i (by omega) (by omega)
      calc term k = w k * (2⁻¹ : ℝ) ^ k := by simp [term, div_eq_mul_inv]
        _ ≤ (δ / 4) * (2⁻¹ : ℝ) ^ k :=
            mul_le_mul_of_nonneg_right hwk (by positivity)
    calc ∑ k ∈ Finset.range (L + 1), term k
        ≤ ∑ k ∈ Finset.range (L + 1), (δ / 4) * (2⁻¹ : ℝ) ^ k := Finset.sum_le_sum hterm_le
      _ = (δ / 4) * ∑ k ∈ Finset.range (L + 1), (2⁻¹ : ℝ) ^ k := by rw [← Finset.mul_sum]
      _ ≤ (δ / 4) * ∑' k : ℕ, (2⁻¹ : ℝ) ^ k :=
          mul_le_mul_of_nonneg_left
            (Summable.sum_le_tsum (Finset.range (L + 1)) (fun k _ ↦ by positivity) hgeom)
            (by linarith)
      _ = δ / 2 := by
          rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
          norm_num
          ring
  have htail : ∑' k : ℕ, term (k + (L + 1)) ≤ (2 : ℝ) / (2 : ℝ) ^ L := by
    have htail_le : ∀ k : ℕ, term (k + (L + 1)) ≤ ((1 : ℝ) / (2 : ℝ) ^ L) * (2⁻¹ : ℝ) ^ k := by
      intro k
      calc term (k + (L + 1)) ≤ 2 / (2 : ℝ) ^ (k + (L + 1)) := hle2 (k + (L + 1))
        _ = ((1 : ℝ) / (2 : ℝ) ^ L) * (2⁻¹ : ℝ) ^ k := by
            rw [pow_add, pow_succ, inv_pow]
            ring
    calc ∑' k : ℕ, term (k + (L + 1))
        ≤ ∑' k : ℕ, ((1 : ℝ) / (2 : ℝ) ^ L) * (2⁻¹ : ℝ) ^ k :=
          Summable.tsum_le_tsum htail_le (hsum.comp_injective (add_left_injective (L + 1)))
            (hgeom.mul_left _)
      _ = ((1 : ℝ) / (2 : ℝ) ^ L) * ∑' k : ℕ, (2⁻¹ : ℝ) ^ k := tsum_mul_left
      _ = (2 : ℝ) / (2 : ℝ) ^ L := by
          rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
          ring
  linarith

private lemma exists_grid_approx_unit {η : ℝ} (hη : 0 < η) (K : ℕ)
    (hK : 1 / η < (K : ℝ) + 1) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    ∃ j ∈ Finset.range (K + 1), |u - min ((j : ℝ) * η) 1| < η := by
  let j : ℕ := ⌊u / η⌋₊
  have hj_le_K : j ≤ K := by
    have hj_real : (j : ℝ) ≤ u / η := Nat.floor_le (div_nonneg hu0 hη.le)
    have hdiv_le : u / η ≤ 1 / η := div_le_div_of_nonneg_right hu1 hη.le
    have hlt : (j : ℝ) < (K : ℝ) + 1 := hj_real.trans_lt (hdiv_le.trans_lt hK)
    exact Nat.lt_succ_iff.mp (by exact_mod_cast hlt)
  have hj_mul_le : (j : ℝ) * η ≤ u := (le_div_iff₀ hη).mp (Nat.floor_le (div_nonneg hu0 hη.le))
  have hj_mul_lt : u < ((j : ℝ) + 1) * η := (div_lt_iff₀ hη).mp (Nat.lt_floor_add_one (u / η))
  refine ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hj_le_K), ?_⟩
  rw [min_eq_left (hj_mul_le.trans hu1), abs_lt]
  constructor <;> linarith

private lemma exampleFlowX_one_iterate_infty (l : ℕ) :
    (⇑(exampleFlowX.toHomeomorph 1))^[l] (∞ : ExampleSpaceX) = (∞ : ExampleSpaceX) := by
  induction l with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, Flow.toHomeomorph_apply, exampleFlowX_def,
      compactifiedFlow_infty]

private lemma exampleFlowX_one_iterate_roofMk (l : ℕ) (x : PuncturedBase) (t : ℝ) :
    (⇑(exampleFlowX.toHomeomorph 1))^[l] (roofMk roofZero x t : ExampleSpaceX) =
      (roofMk roofZero x (t + (l : ℝ)) : ExampleSpaceX) := by
  induction l with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, Flow.toHomeomorph_apply, exampleFlowX_def,
      compactifiedFlow_coe, puncturedFlow_roofMk]
    congr 2
    push_cast
    ring

private lemma roofCocycle_roofZero_int (x : PuncturedBase) (k : ℤ) :
    ∃ m : ℤ, roofCocycle roofZero x k = (m : ℝ) := by
  have hval : ∀ y : PuncturedBase, ∃ c : ℤ, roofZero y = (c : ℝ) := fun y ↦ by
    by_cases hd : roofDepth y = 0
    · exact ⟨1, by simp [hd]⟩
    · exact ⟨((roofDepth y * 4 * 3 ^ roofDepth y : ℕ) : ℤ), by simp [hd]⟩
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ m ih =>
    obtain ⟨c₂, hc₂⟩ := ih
    obtain ⟨c₁, hc₁⟩ := hval ((puncturedShift ^ (m : ℤ)) x)
    refine ⟨c₂ + c₁, ?_⟩
    rw [roofCocycle_add_one, hc₂, hc₁]
    push_cast
    ring
  | pred m ih =>
    obtain ⟨c₂, hc₂⟩ := ih
    obtain ⟨c₁, hc₁⟩ := hval ((puncturedShift ^ (-(m : ℤ) - 1)) x)
    refine ⟨c₂ - c₁, ?_⟩
    have hstep := roofCocycle_add_one roofZero x (-(m : ℤ) - 1)
    rw [show -(m : ℤ) - 1 + 1 = -(m : ℤ) by omega, hc₂, hc₁] at hstep
    push_cast
    linarith

/-- **Section 6.3 spanning set theorem**: for any compatible metric `distX` on `ExampleSpaceX`
and $0 < \varepsilon < 1$, there exist $N, K, L \in \mathbb{N}$ and $\eta > 0$ (independent of $n$)
such that for every $n > N$, the finite set $\{\infty\} \cup G \cup V$ is $(2\varepsilon)$-spanning
for `Dynamics.dynDist (⇑(exampleFlowX.toHomeomorph 1)) distX (n * 4 * 3 ^ n)`. -/
theorem exists_params_isSpanningSet_exampleFlowX
    {distX : ExampleSpaceX → ExampleSpaceX → ℝ}
    (hdX : TopologicalSpace.IsCompatibleMetric distX) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ (N K L : ℕ) (η : ℝ) (hη : 0 ≤ η),
      ∀ n : ℕ, N < n →
        IsEpsSpanningSet
          (Dynamics.dynDist (⇑(exampleFlowX.toHomeomorph 1)) distX (n * 4 * 3 ^ n))
          (2 * ε)
          (({(∞ : ExampleSpaceX)} ∪ (spanningG η hη K L n : Set ExampleSpaceX)) ∪
            (spanningV η K n : Set ExampleSpaceX)) := by
  have hW_open : IsOpen {z : ExampleSpaceX | distX ∞ z < ε} :=
    isOpen_lt (hdX.continuous.comp (continuous_const.prodMk continuous_id)) continuous_const
  have hW_nhds : {z : ExampleSpaceX | distX ∞ z < ε} ∈ 𝓝 (∞ : ExampleSpaceX) :=
    hW_open.mem_nhds (by change distX ∞ ∞ < ε; rw [hdX.dist_self]; exact hε)
  obtain ⟨M, hM⟩ :=
    exists_cylQ_mapsTo_nhds_infty continuous_roofZero zero_lt_one one_le_roofZero hW_nhds
  let N : ℕ := M + 2
  have hN_pos : 1 ≤ N := by dsimp [N]; omega
  have hN_dist : ∀ (x : PuncturedBase) (t : ℝ), 0 ≤ t → t < roofZero x →
      ((N * 4 * 3 ^ N : ℕ) : ℝ) - 1 ≤ t →
      distX ∞ (roofMk roofZero x t : ExampleSpaceX) < ε := by
    intro x t ht0 htγ ht_lb
    have hxN : x.1 ∈ cylQ N := by
      by_contra hx_not
      have hx_not_succ : x.1 ∉ cylQ ((N - 1) + 1) := by
        rwa [Nat.sub_add_cancel hN_pos]
      have hle := roofZero_le_mul_pow_of_notMem_cylQ_succ (by omega : 1 ≤ N - 1) hx_not_succ
      have hstep : (N - 1) * 4 * 3 ^ (N - 1) + 1 ≤ N * 4 * 3 ^ N := by
        have hN_eq : N = (N - 1) + 1 := by omega
        have hpow_ge : 1 ≤ 3 ^ (N - 1) := Nat.one_le_pow _ _ (by decide)
        conv_rhs => rw [hN_eq, pow_succ]
        nlinarith
      have hreal : (((N - 1) * 4 * 3 ^ (N - 1) : ℕ) : ℝ) ≤
          ((N * 4 * 3 ^ N : ℕ) : ℝ) - 1 := by
        have hcast : (((N - 1) * 4 * 3 ^ (N - 1) + 1 : ℕ) : ℝ) ≤ ((N * 4 * 3 ^ N : ℕ) : ℝ) := by
          exact_mod_cast hstep
        rw [Nat.cast_add, Nat.cast_one] at hcast
        linarith
      linarith
    exact hM x (cylQ_anti (by omega : M ≤ N) hxN) t ht0 htγ
  obtain ⟨δ, hδ, hunif⟩ := exists_uniform_delta_embedBaseTimeX hdX N hε
  let L : ℕ := max (N + 2) (⌈4 / δ⌉₊ + 2)
  have hL_tail : (2 : ℝ) / (2 : ℝ) ^ L < δ / 2 := by
    have hL_gt : 4 / δ < (L : ℝ) := by
      have h1 : 4 / δ ≤ (⌈4 / δ⌉₊ : ℝ) := Nat.le_ceil (4 / δ)
      have h2 : (⌈4 / δ⌉₊ + 2 : ℕ) ≤ L := le_max_right _ _
      have h3 : ((⌈4 / δ⌉₊ + 2 : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast h2
      push_cast at h3
      linarith
    have hpow_gt : (L : ℝ) < (2 : ℝ) ^ L := by exact_mod_cast Nat.lt_two_pow_self (n := L)
    have h4_lt : 4 / δ < (2 : ℝ) ^ L := hL_gt.trans hpow_gt
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    have hmul := (div_lt_iff₀ hδ).mp h4_lt
    linarith
  let η : ℝ := min ε (δ / 4)
  have hη_pos : 0 < η := lt_min hε (by linarith)
  have hη_le_ε : η ≤ ε := min_le_left _ _
  have hη_le_δ4 : η ≤ δ / 4 := min_le_right _ _
  have hη_le_δ : η ≤ δ := hη_le_δ4.trans (by linarith)
  have hη_lt_one : η < 1 := hη_le_ε.trans_lt hε1
  let K : ℕ := ⌊1 / η⌋₊
  have hK_spec : 1 / η < (K : ℝ) + 1 := Nat.lt_floor_add_one (1 / η)
  refine ⟨N, K, L, η, hη_pos.le, fun n hn ↦ ?_⟩
  let Tn : ℕ := n * 4 * 3 ^ n
  have hTn_pos : 0 < Tn := by
    have hn_pos : 0 < n := by omega
    have hpow : 0 < 3 ^ n := Nat.pow_pos (by decide)
    dsimp [Tn]
    positivity
  have hTn_gt_TN : ((N * 4 * 3 ^ N : ℕ) : ℝ) < (Tn : ℝ) := by
    have hnat : N * 4 * 3 ^ N < Tn := by
      dsimp [Tn]
      exact Nat.mul_lt_mul_of_lt_of_le
        (Nat.mul_lt_mul_of_lt_of_le hn le_rfl (by decide))
        (Nat.pow_le_pow_right (by decide) hn.le) (by positivity)
    exact_mod_cast hnat
  have h2Tn_lt_roof_succ : 2 * (Tn : ℝ) < (((n + 1) * 4 * 3 ^ (n + 1) : ℕ) : ℝ) := by
    have hnat : 2 * Tn < (n + 1) * 4 * 3 ^ (n + 1) := by
      dsimp [Tn]
      rw [pow_succ]
      nlinarith [Nat.one_le_pow n 3 (by decide)]
    exact_mod_cast hnat
  intro z
  induction z using OnePoint.rec with
  | infty =>
    refine ⟨(∞ : ExampleSpaceX), Or.inl (Or.inl (mem_singleton _)),
      (Dynamics.dynDist_lt_iff hTn_pos).mpr fun l _ ↦ ?_⟩
    rw [exampleFlowX_one_iterate_infty, hdX.dist_self]
    exact mul_pos two_pos hε
  | coe w₀ =>
    obtain ⟨⟨x, t⟩, ⟨ht0, htγ, rfl⟩, _⟩ :=
      existsUnique_rep_roof roofZero zero_lt_one one_le_roofZero w₀
    by_cases ht_le : t ≤ (Tn : ℝ)
    · -- Case 2: `0 ≤ t ≤ Tn`
      obtain ⟨s, hs0, hs_end, hs_run⟩ := exists_negOne_run_of_mem_baseSetB x.1.2 0 (n + 1)
      let m_stop : ℕ := (s + (n + 1 : ℤ)).toNat
      have hm_stop_coe : (m_stop : ℤ) = s + (n + 1 : ℤ) := by dsimp [m_stop]; omega
      have hm_stop_le : m_stop ≤ 4 * 3 ^ (n + 1) := by
        have h1 : (m_stop : ℤ) ≤ ((4 * 3 ^ (n + 1) : ℕ) : ℤ) := by push_cast; omega
        exact_mod_cast h1
      have hstop_cyl : ((puncturedShift ^ (m_stop : ℤ)) x).1 ∈ cylQ (n + 1) := by
        rw [mem_cylQ_iff]
        intro j hj1 hj2
        rw [puncturedShift_zpow_apply, baseShift_zpow_apply, hm_stop_coe]
        let r : ℕ := (j + (n + 1 : ℤ)).toNat
        have hr_lt : r < 2 * (n + 1) + 1 := by dsimp [r]; omega
        have hidx : j + (s + (n + 1 : ℤ)) = s + (r : ℤ) := by dsimp [r]; omega
        rw [hidx]
        exact hs_run r hr_lt
      have hstop_roof : (((n + 1) * 4 * 3 ^ (n + 1) : ℕ) : ℝ) ≤
          roofZero ((puncturedShift ^ (m_stop : ℤ)) x) :=
        mul_pow_le_roofZero_of_mem_cylQ (by omega : 1 ≤ n + 1) hstop_cyl
      have hcoc_stop : ∀ l : ℕ, l ≤ Tn →
          t + (l : ℝ) < roofCocycle roofZero x ((m_stop : ℤ) + 1) := by
        intro l hl
        rw [roofCocycle_add_one]
        have h1 := mul_le_roofCocycle_of_nonneg one_le_roofZero x (k := (m_stop : ℤ)) (by omega)
        have hm_real : (n + 1 : ℝ) ≤ ((m_stop : ℤ) : ℝ) := by
          exact_mod_cast (by omega : (n + 1 : ℤ) ≤ (m_stop : ℤ))
        have h2 : (l : ℝ) ≤ (Tn : ℝ) := by exact_mod_cast hl
        linarith
      let i₀ : ℕ := ⌊t⌋₊
      have hi₀_le_Tn : i₀ ≤ Tn := by
        have h1 : (i₀ : ℝ) ≤ t := Nat.floor_le ht0
        have h2 : (i₀ : ℝ) ≤ (Tn : ℝ) := h1.trans ht_le
        exact_mod_cast h2
      let r₀ : ℝ := t - (i₀ : ℝ)
      have hr₀_0 : 0 ≤ r₀ := sub_nonneg.mpr (Nat.floor_le ht0)
      have hr₀_1 : r₀ < 1 := sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one t)
      obtain ⟨j₀, hj₀_mem, hj₀_lt⟩ :=
        exists_grid_approx_unit hη_pos K hK_spec hr₀_0 hr₀_1.le
      let t' : ℝ := (i₀ : ℝ) + min ((j₀ : ℝ) * η) 1
      have ht'_diff : |t - t'| < η := by
        have heq : t - t' = r₀ - min ((j₀ : ℝ) * η) 1 := by dsimp [r₀, t']; ring
        rw [heq]
        exact hj₀_lt
      have hcoord_approx : ∀ idx : ℤ,
          ∃ a ∈ approxAlphabet η hη_pos.le K,
            dist a ((x.1 : FullShiftSpace) idx) < η ∧
            (a = negOneLetter ↔ (x.1 : FullShiftSpace) idx = negOneLetter) := by
        intro idx
        by_cases hneg : (x.1 : FullShiftSpace) idx = negOneLetter
        · refine ⟨negOneLetter, ?_, ?_, by simp [hneg]⟩
          · rw [approxAlphabet_def]
            convert Finset.mem_insert_self _ _
          · rw [hneg, dist_self]
            exact hη_pos
        · rcases ((x.1 : FullShiftSpace) idx).2 with ⟨hu0, hu1⟩ | hneg1
          · obtain ⟨ja, hja_mem, hja_lt⟩ :=
              exists_grid_approx_unit hη_pos K hK_spec hu0 hu1
            let a : Alphabet := ofUnitInterval (approxUnit η hη_pos.le ja)
            have ha_mem : a ∈ approxAlphabet η hη_pos.le K := by
              rw [approxAlphabet_def]
              convert Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨ja, hja_mem, rfl⟩)
            have ha_ne : a ≠ negOneLetter := by
              intro ha_eq
              have hval := congrArg Subtype.val ha_eq
              rw [coe_ofUnitInterval, coe_negOneLetter] at hval
              have h0 : 0 ≤ (approxUnit η hη_pos.le ja : ℝ) := (approxUnit η hη_pos.le ja).2.1
              linarith
            refine ⟨a, ha_mem, ?_, by simp [ha_ne, hneg]⟩
            rw [Subtype.dist_eq, Real.dist_eq, coe_ofUnitInterval, coe_approxUnit, abs_sub_comm]
            exact hja_lt
          · rw [mem_singleton_iff] at hneg1
            exact False.elim (hneg (Subtype.ext hneg1))
      choose a_fn ha_mem ha_dist ha_neg using hcoord_approx
      let w_win : windowFinset L n → Alphabet := fun m ↦ a_fn m.1
      have hw_win_mem :
          w_win ∈ Fintype.piFinset fun _ : windowFinset L n ↦ approxAlphabet η hη_pos.le K :=
        Fintype.mem_piFinset.mpr fun m ↦ ha_mem m.1
      obtain ⟨q_a, hq_a_eq, hq_a_spec⟩ :
          ∃ q : BaseSubshift, q = chooseBaseOfWindow w_win ∧
            ∀ m : windowFinset L n, (q : FullShiftSpace) m.1 = a_fn m.1 :=
        ⟨chooseBaseOfWindow w_win, rfl, fun m ↦
          chooseBaseOfWindow_apply_of_exists (exists_baseSubshift_agree_window x.1 w_win fun m' ↦
            ha_neg m'.1) m⟩
      let g_cand : ExampleSpaceX := embedBaseTimeX q_a t'
      have hg_cand_mem : g_cand ∈ spanningG η hη_pos.le K L n := by
        dsimp [g_cand]
        rw [hq_a_eq]
        exact mem_spanningG_of_params (Finset.mem_range.mp hj₀_mem) (Nat.lt_succ_of_le hi₀_le_Tn)
          (fun m ↦ ha_mem m.1)
      refine ⟨g_cand, Or.inl (Or.inr hg_cand_mem), ?_⟩
      rw [Dynamics.dynDist_lt_iff hTn_pos]
      intro l hl
      rw [exampleFlowX_one_iterate_roofMk]
      obtain ⟨k_x, ⟨hkx_lo, hkx_hi⟩, _⟩ :=
        existsUnique_roofCocycle_interval zero_lt_one one_le_roofZero x (t + (l : ℝ))
      have hkx_nonneg : 0 ≤ k_x := by
        by_contra! hneg
        have hle := roofCocycle_le_mul_of_nonpos one_le_roofZero x (by omega : k_x + 1 ≤ 0)
        rw [one_mul, Int.cast_add, Int.cast_one] at hle
        have hpos : 0 ≤ t + (l : ℝ) := by positivity
        have hneg_real : (k_x : ℝ) + 1 ≤ 0 := by exact_mod_cast (by omega : k_x + 1 ≤ 0)
        linarith only [hkx_hi, hle, hpos, hneg_real]
      have hkx_le_stop : k_x ≤ (m_stop : ℤ) := by
        by_contra! hgt
        have hmono :=
          (strictMono_roofCocycle (fun y ↦ zero_lt_one.trans_le (one_le_roofZero y)) x).monotone
            (by omega : (m_stop : ℤ) + 1 ≤ k_x)
        linarith [hcoc_stop l hl.le]
      have hkx_bound : k_x ≤ (4 * 3 ^ (n + 1) : ℕ) := by
        have h1 : (m_stop : ℤ) ≤ ((4 * 3 ^ (n + 1) : ℕ) : ℤ) := by exact_mod_cast hm_stop_le
        linarith
      let x_l : PuncturedBase := (puncturedShift ^ k_x) x
      let u_l : ℝ := t + (l : ℝ) - roofCocycle roofZero x k_x
      have hu_l_0 : 0 ≤ u_l := sub_nonneg.mpr hkx_lo
      have hu_l_γ : u_l < roofZero x_l := by
        dsimp [u_l, x_l]
        rw [roofCocycle_add_one] at hkx_hi
        linarith
      have hxl_eq : (roofMk roofZero x (t + (l : ℝ)) : ExampleSpaceX) =
          (roofMk roofZero x_l u_l : ExampleSpaceX) := by
        congr 1
        dsimp [x_l, u_l]
        rw [← roofMk_add_roofCocycle roofZero x (t + (l : ℝ) - roofCocycle roofZero x k_x) k_x,
          sub_add_cancel]
      rw [hxl_eq]
      by_cases hqa_all : q_a = baseAllNegOne
      · have hgc_eq : (⇑(exampleFlowX.toHomeomorph 1))^[l] g_cand = (∞ : ExampleSpaceX) := by
          dsimp [g_cand]
          rw [hqa_all, embedBaseTimeX_baseAllNegOne, exampleFlowX_one_iterate_infty]
        rw [hgc_eq]
        have hxl_cyl : x_l.1 ∈ cylQ (n + 1) := by
          rw [mem_cylQ_iff]
          intro j hj1 hj2
          dsimp [x_l]
          rw [puncturedShift_zpow_apply, baseShift_zpow_apply]
          have hmem_win : j + k_x ∈ windowFinset L n := by
            rw [mem_windowFinset_iff]
            push_cast
            have hkx_b' : k_x ≤ 4 * (3 : ℤ) ^ (n + 1) := by
              have hc : ((4 * 3 ^ (n + 1) : ℕ) : ℤ) = 4 * (3 : ℤ) ^ (n + 1) := by push_cast; ring
              linarith only [hkx_bound, hc]
            constructor <;> omega
          have hqa_j := hq_a_spec ⟨j + k_x, hmem_win⟩
          rw [hqa_all, coe_baseAllNegOne_apply] at hqa_j
          exact (ha_neg (j + k_x)).mp hqa_j.symm
        have hdx := hM x_l (cylQ_anti (by omega : M ≤ n + 1) hxl_cyl) u_l hu_l_0 hu_l_γ
        change distX (∞ : ExampleSpaceX) (roofMk roofZero x_l u_l : ExampleSpaceX) < ε at hdx
        linarith only [hdx, hε]
      · let y : PuncturedBase := ⟨q_a, hqa_all⟩
        have hgc_eq : (⇑(exampleFlowX.toHomeomorph 1))^[l] g_cand =
            (roofMk roofZero y (t' + (l : ℝ)) : ExampleSpaceX) := by
          dsimp [g_cand]
          rw [embedBaseTimeX_of_ne hqa_all, exampleFlowX_one_iterate_roofMk]
        rw [hgc_eq]
        let H_thresh : ℕ := max L (n + 1)
        have hwin_slab : ∀ k : ℤ, 0 ≤ k → k ≤ ((4 * 3 ^ (n + 1) : ℕ) : ℤ) + 1 →
            baseDist ((puncturedShift ^ k) y) ((puncturedShift ^ k) x) < δ ∧
            (roofDepth ((puncturedShift ^ k) x) < H_thresh →
              roofZero ((puncturedShift ^ k) y) = roofZero ((puncturedShift ^ k) x)) := by
          intro k hk0 hk_ub
          have hk_ub' : k ≤ 4 * (3 : ℤ) ^ (n + 1) + 1 := by
            have hc : ((4 * 3 ^ (n + 1) : ℕ) : ℤ) = 4 * (3 : ℤ) ^ (n + 1) := by push_cast; ring
            linarith only [hk_ub, hc]
          have hmem_L : ∀ j : ℤ, -(L : ℤ) ≤ j → j ≤ (L : ℤ) → k + j ∈ windowFinset L n := by
            intro j hj1 hj2
            rw [mem_windowFinset_iff]
            push_cast
            constructor <;> omega
          have hbd : baseDist ((puncturedShift ^ k) y) ((puncturedShift ^ k) x) < δ := by
            refine baseDist_lt_of_Icc_lt hδ hL_tail fun j hj1 hj2 ↦ ?_
            have hidx_mem := hmem_L j hj1 hj2
            have hy_j : (((puncturedShift ^ k) y).1 : FullShiftSpace) j = a_fn (k + j) := by
              rw [puncturedShift_zpow_apply, baseShift_zpow_apply, add_comm j k]
              exact hq_a_spec ⟨k + j, hidx_mem⟩
            have hx_j : (((puncturedShift ^ k) x).1 : FullShiftSpace) j =
                (x.1 : FullShiftSpace) (k + j) := by
              rw [puncturedShift_zpow_apply, baseShift_zpow_apply, add_comm j k]
            rw [hy_j, hx_j]
            exact (ha_dist (k + j)).le.trans hη_le_δ4
          refine ⟨hbd, fun hd_lt ↦ ?_⟩
          have hmem_H : ∀ j : ℤ, -(H_thresh : ℤ) ≤ j → j ≤ (H_thresh : ℤ) →
              k + j ∈ windowFinset L n := by
            intro j hj1 hj2
            rw [mem_windowFinset_iff]
            push_cast
            dsimp [H_thresh] at hj1 hj2
            push_cast at hj1 hj2
            constructor <;> omega
          have hsame_cyl : ∀ m : ℕ, m ≤ H_thresh →
              (((puncturedShift ^ k) y).1 ∈ cylQ m ↔ ((puncturedShift ^ k) x).1 ∈ cylQ m) := by
            intro m hm
            simp only [mem_cylQ_iff]
            refine forall_congr' fun j ↦ imp_congr_right fun hj1 ↦ imp_congr_right fun hj2 ↦ ?_
            have hidx_mem := hmem_H j (by omega) (by omega)
            have hy_j : (((puncturedShift ^ k) y).1 : FullShiftSpace) j = a_fn (k + j) := by
              rw [puncturedShift_zpow_apply, baseShift_zpow_apply, add_comm j k]
              exact hq_a_spec ⟨k + j, hidx_mem⟩
            have hx_j : (((puncturedShift ^ k) x).1 : FullShiftSpace) j =
                (x.1 : FullShiftSpace) (k + j) := by
              rw [puncturedShift_zpow_apply, baseShift_zpow_apply, add_comm j k]
            rw [hy_j, hx_j]
            exact ha_neg (k + j)
          have hd_y : roofDepth ((puncturedShift ^ k) y) = roofDepth ((puncturedShift ^ k) x) :=
            roofDepth_eq_of_mem_cylQ
              ((hsame_cyl _ hd_lt.le).mpr (mem_cylQ_roofDepth _))
              (fun hmem ↦ notMem_cylQ_roofDepth_succ _ ((hsame_cyl _ hd_lt).mp hmem))
          by_cases hd0 : roofDepth ((puncturedShift ^ k) x) = 0
          · rw [roofZero_of_roofDepth_eq_zero (hd_y.trans hd0), roofZero_of_roofDepth_eq_zero hd0]
          · rw [roofZero_of_roofDepth_ne_zero (hd_y ▸ hd0), roofZero_of_roofDepth_ne_zero hd0,
              hd_y]
        by_cases hex_large :
            ∃ k : ℤ, 0 ≤ k ∧ k ≤ k_x ∧ H_thresh ≤ roofDepth ((puncturedShift ^ k) x)
        · classical
          have hex_nat :
              ∃ m : ℕ, m ≤ k_x.toNat ∧ H_thresh ≤ roofDepth ((puncturedShift ^ (m : ℤ)) x) := by
            obtain ⟨k, hk0, hkx, hdk⟩ := hex_large
            refine ⟨k.toNat, by omega, ?_⟩
            have heq : ((k.toNat : ℕ) : ℤ) = k := Int.toNat_of_nonneg hk0
            rwa [heq]
          let m₀ : ℕ := Nat.find hex_nat
          have hm₀_spec := Nat.find_spec hex_nat
          have hm₀_le_kx : (m₀ : ℤ) ≤ k_x := by omega
          have hcoc_prefix : ∀ r : ℕ, r ≤ m₀ →
              roofCocycle roofZero y (r : ℤ) = roofCocycle roofZero x (r : ℤ) := by
            intro r hr
            induction r with
            | zero => simp
            | succ j ih =>
              have hj : j < m₀ := by omega
              have hnot :
                  ¬ (j ≤ k_x.toNat ∧ H_thresh ≤ roofDepth ((puncturedShift ^ (j : ℤ)) x)) :=
                Nat.find_min hex_nat hj
              have hd_lt : roofDepth ((puncturedShift ^ (j : ℤ)) x) < H_thresh := by omega
              have hstep := (hwin_slab j (by omega) (by omega)).2 hd_lt
              rw [Nat.cast_add, Nat.cast_one, roofCocycle_add_one, roofCocycle_add_one,
                ih (by omega), hstep]
          have hcoc_eq : roofCocycle roofZero y (m₀ : ℤ) = roofCocycle roofZero x (m₀ : ℤ) :=
            hcoc_prefix m₀ le_rfl
          have hL_roof_gt : t + (l : ℝ) <
              roofCocycle roofZero x (m₀ : ℤ) + roofZero ((puncturedShift ^ (m₀ : ℤ)) x) ∧
              t' + (l : ℝ) <
              roofCocycle roofZero y (m₀ : ℤ) + roofZero ((puncturedShift ^ (m₀ : ℤ)) y) := by
            have hcoc_le : roofCocycle roofZero x (m₀ : ℤ) ≤ t + (l : ℝ) :=
              ((strictMono_roofCocycle
                (fun w ↦ zero_lt_one.trans_le (one_le_roofZero w)) x).monotone
                hm₀_le_kx).trans hkx_lo
            have hcoc_nonneg : 0 ≤ roofCocycle roofZero x (m₀ : ℤ) := by
              have h0 := mul_le_roofCocycle_of_nonneg one_le_roofZero x (k := (m₀ : ℤ)) (by omega)
              rw [one_mul] at h0
              exact (Nat.cast_nonneg m₀).trans h0
            have hx_cylH : ((puncturedShift ^ (m₀ : ℤ)) x).1 ∈ cylQ H_thresh :=
              cylQ_anti hm₀_spec.2 (mem_cylQ_roofDepth _)
            have hy_cylH : ((puncturedShift ^ (m₀ : ℤ)) y).1 ∈ cylQ H_thresh := by
              have hx_copy := hx_cylH
              rw [mem_cylQ_iff] at hx_copy ⊢
              intro j hj1 hj2
              have hidx_mem : (m₀ : ℤ) + j ∈ windowFinset L n := by
                rw [mem_windowFinset_iff]
                push_cast
                have hm₀_bound : (m₀ : ℤ) ≤ 4 * (3 : ℤ) ^ (n + 1) := by
                  have hb : (m₀ : ℤ) ≤ ((4 * 3 ^ (n + 1) : ℕ) : ℤ) := hm₀_le_kx.trans hkx_bound
                  have hc : ((4 * 3 ^ (n + 1) : ℕ) : ℤ) = 4 * (3 : ℤ) ^ (n + 1) := by
                    push_cast; ring
                  linarith only [hb, hc]
                dsimp [H_thresh] at hj1 hj2
                push_cast at hj1 hj2
                constructor <;> omega
              have hy_j : (((puncturedShift ^ (m₀ : ℤ)) y).1 : FullShiftSpace) j =
                  a_fn ((m₀ : ℤ) + j) := by
                rw [puncturedShift_zpow_apply, baseShift_zpow_apply, add_comm j (m₀ : ℤ)]
                exact hq_a_spec ⟨(m₀ : ℤ) + j, hidx_mem⟩
              rw [hy_j]
              have hx_j := hx_copy j hj1 hj2
              rw [puncturedShift_zpow_apply, baseShift_zpow_apply, add_comm j (m₀ : ℤ)] at hx_j
              exact (ha_neg ((m₀ : ℤ) + j)).mpr hx_j
            have hrx := mul_pow_le_roofZero_of_mem_cylQ (by omega : 1 ≤ n + 1)
              (cylQ_anti (le_max_right L (n + 1)) hx_cylH)
            have hry := mul_pow_le_roofZero_of_mem_cylQ (by omega : 1 ≤ n + 1)
              (cylQ_anti (le_max_right L (n + 1)) hy_cylH)
            have hl_le : (l : ℝ) ≤ (Tn : ℝ) := by exact_mod_cast hl.le
            have ht'_le : t' ≤ (Tn : ℝ) + 1 := by
              dsimp [t']
              have : (i₀ : ℝ) ≤ (Tn : ℝ) := by exact_mod_cast hi₀_le_Tn
              linarith [min_le_right ((j₀ : ℝ) * η) 1]
            have h2Tn1_lt : 2 * (Tn : ℝ) + 1 < (((n + 1) * 4 * 3 ^ (n + 1) : ℕ) : ℝ) := by
              have hnat : 2 * Tn + 1 < (n + 1) * 4 * 3 ^ (n + 1) := by
                have hpow : 1 ≤ 3 ^ n := Nat.one_le_pow _ _ (by decide)
                dsimp [Tn]
                rw [pow_succ]
                nlinarith
              exact_mod_cast hnat
            rw [hcoc_eq]
            constructor
            · linarith only [hcoc_nonneg, hrx, ht_le, hl_le, h2Tn_lt_roof_succ]
            · linarith only [hcoc_nonneg, hry, ht'_le, hl_le, h2Tn1_lt]
          have hkx_eq_m₀ : k_x = (m₀ : ℤ) := by
            refine
              (existsUnique_roofCocycle_interval zero_lt_one one_le_roofZero x (t + (l : ℝ))).unique
                ⟨hkx_lo, hkx_hi⟩ ⟨?_, ?_⟩
            · exact
                ((strictMono_roofCocycle
                  (fun w ↦ zero_lt_one.trans_le (one_le_roofZero w)) x).monotone
                  hm₀_le_kx).trans hkx_lo
            · rw [roofCocycle_add_one]
              exact hL_roof_gt.1
          have hxl_is_m₀ : x_l = (puncturedShift ^ (m₀ : ℤ)) x := by dsimp [x_l]; rw [hkx_eq_m₀]
          have hM_le_H : M ≤ H_thresh := by
            have h1 : M ≤ N := by dsimp [N]; omega
            have h2 : N ≤ L := by dsimp [L]; omega
            have h3 : L ≤ H_thresh := le_max_left _ _
            omega
          have hm₀_depth : H_thresh ≤ roofDepth ((puncturedShift ^ (m₀ : ℤ)) x) := hm₀_spec.2
          have h_dist_x : distX ∞ (roofMk roofZero x_l u_l : ExampleSpaceX) < ε := by
            rw [hxl_is_m₀]
            exact hM ((puncturedShift ^ (m₀ : ℤ)) x)
              (cylQ_anti (by omega : M ≤ roofDepth ((puncturedShift ^ (m₀ : ℤ)) x))
                (mem_cylQ_roofDepth _))
              u_l hu_l_0 (by rwa [← hxl_is_m₀])
          let v_l : ℝ := t' + (l : ℝ) - roofCocycle roofZero y (m₀ : ℤ)
          have hvl_0 : 0 ≤ v_l := by
            dsimp [v_l]
            rw [hcoc_eq]
            obtain ⟨C, hC⟩ := roofCocycle_roofZero_int x (m₀ : ℤ)
            have hC_le : (C : ℝ) ≤ (i₀ : ℝ) + (l : ℝ) := by
              have h1 : (C : ℝ) ≤ t + (l : ℝ) := by
                rw [← hC]
                exact
                  ((strictMono_roofCocycle
                    (fun w ↦ zero_lt_one.trans_le (one_le_roofZero w)) x).monotone
                    hm₀_le_kx).trans hkx_lo
              have h2 : t < (i₀ : ℝ) + 1 := Nat.lt_floor_add_one t
              have h3 : C ≤ (i₀ : ℤ) + (l : ℤ) := by
                have hlt : (C : ℝ) < ((i₀ : ℤ) + (l : ℤ) : ℤ) + 1 := by push_cast; linarith
                exact Int.lt_add_one_iff.mp (by exact_mod_cast hlt)
              exact_mod_cast h3
            dsimp [t']
            linarith [le_min (mul_nonneg (Nat.cast_nonneg j₀) hη_pos.le) zero_le_one]
          have hvl_γ : v_l < roofZero ((puncturedShift ^ (m₀ : ℤ)) y) := by
            dsimp [v_l]
            linarith [hL_roof_gt.2]
          have hyl_eq : (roofMk roofZero y (t' + (l : ℝ)) : ExampleSpaceX) =
              (roofMk roofZero ((puncturedShift ^ (m₀ : ℤ)) y) v_l : ExampleSpaceX) := by
            congr 1
            dsimp [v_l]
            rw [← roofMk_add_roofCocycle roofZero y
              (t' + (l : ℝ) - roofCocycle roofZero y (m₀ : ℤ)) (m₀ : ℤ), sub_add_cancel]
          have hy_cylN : ((puncturedShift ^ (m₀ : ℤ)) y).1 ∈ cylQ N := by
            rw [mem_cylQ_iff]
            intro j hj1 hj2
            have hidx_mem : (m₀ : ℤ) + j ∈ windowFinset L n := by
              rw [mem_windowFinset_iff]
              have hm₀_bound : (m₀ : ℤ) ≤ ((4 * 3 ^ (n + 1) : ℕ) : ℤ) :=
                hm₀_le_kx.trans hkx_bound
              constructor <;> omega
            have hy_j : (((puncturedShift ^ (m₀ : ℤ)) y).1 : FullShiftSpace) j =
                a_fn ((m₀ : ℤ) + j) := by
              rw [puncturedShift_zpow_apply, baseShift_zpow_apply, add_comm j (m₀ : ℤ)]
              exact hq_a_spec ⟨(m₀ : ℤ) + j, hidx_mem⟩
            rw [hy_j]
            have hx_cylN : ((puncturedShift ^ (m₀ : ℤ)) x).1 ∈ cylQ N :=
              cylQ_anti (by omega : N ≤ roofDepth ((puncturedShift ^ (m₀ : ℤ)) x))
                (mem_cylQ_roofDepth _)
            rw [mem_cylQ_iff] at hx_cylN
            have hx_j := hx_cylN j hj1 hj2
            rw [puncturedShift_zpow_apply, baseShift_zpow_apply, add_comm j (m₀ : ℤ)] at hx_j
            exact (ha_neg ((m₀ : ℤ) + j)).mpr hx_j
          have h_dist_y : distX ∞ (roofMk roofZero y (t' + (l : ℝ)) : ExampleSpaceX) < ε := by
            rw [hyl_eq]
            exact hM ((puncturedShift ^ (m₀ : ℤ)) y) (cylQ_anti (by omega : M ≤ N) hy_cylN)
              v_l hvl_0 hvl_γ
          calc distX (roofMk roofZero y (t' + (l : ℝ)) : ExampleSpaceX)
                (roofMk roofZero x_l u_l : ExampleSpaceX)
              ≤ distX (roofMk roofZero y (t' + (l : ℝ)) : ExampleSpaceX) ∞ +
                distX ∞ (roofMk roofZero x_l u_l : ExampleSpaceX) := hdX.dist_triangle _ _ _
            _ = distX ∞ (roofMk roofZero y (t' + (l : ℝ)) : ExampleSpaceX) +
                distX ∞ (roofMk roofZero x_l u_l : ExampleSpaceX) := by rw [hdX.dist_comm]
            _ < ε + ε := add_lt_add h_dist_y h_dist_x
            _ = 2 * ε := by ring
        · push Not at hex_large
          have hcoc_prefix : ∀ r : ℕ, r ≤ k_x.toNat →
              roofCocycle roofZero y (r : ℤ) = roofCocycle roofZero x (r : ℤ) := by
            intro r hr
            induction r with
            | zero => simp
            | succ j ih =>
              have hj_lt : (j : ℤ) ≤ k_x := by omega
              have hstep := (hwin_slab j (by omega) (by omega)).2 (hex_large j (by omega) hj_lt)
              rw [Nat.cast_add, Nat.cast_one, roofCocycle_add_one, roofCocycle_add_one,
                ih (by omega), hstep]
          have hcoc_eq_kx : roofCocycle roofZero y k_x = roofCocycle roofZero x k_x := by
            have hk_eq : k_x = (k_x.toNat : ℤ) := (Int.toNat_of_nonneg hkx_nonneg).symm
            rw [hk_eq]
            exact hcoc_prefix k_x.toNat le_rfl
          have hroof_kx_eq : roofZero ((puncturedShift ^ k_x) y) = roofZero x_l :=
            (hwin_slab k_x hkx_nonneg (by omega)).2 (hex_large k_x hkx_nonneg le_rfl)
          let v_l : ℝ := t' + (l : ℝ) - roofCocycle roofZero y k_x
          have hyl_eq : (roofMk roofZero y (t' + (l : ℝ)) : ExampleSpaceX) =
              (roofMk roofZero ((puncturedShift ^ k_x) y) v_l : ExampleSpaceX) := by
            congr 1
            dsimp [v_l]
            rw [← roofMk_add_roofCocycle roofZero y (t' + (l : ℝ) - roofCocycle roofZero y k_x) k_x,
              sub_add_cancel]
          rw [hyl_eq]
          have hvl_nonneg : 0 ≤ v_l := by
            obtain ⟨C, hC⟩ := roofCocycle_roofZero_int x k_x
            have hC_le_il : (C : ℝ) ≤ (i₀ : ℝ) + (l : ℝ) := by
              have h1 : (C : ℝ) ≤ t + (l : ℝ) := hC ▸ hkx_lo
              have h2 : t < (i₀ : ℝ) + 1 := Nat.lt_floor_add_one t
              have h3 : C ≤ (i₀ : ℤ) + (l : ℤ) := by
                have hlt : (C : ℝ) < ((i₀ : ℤ) + (l : ℤ) : ℤ) + 1 := by push_cast; linarith
                exact Int.lt_add_one_iff.mp (by exact_mod_cast hlt)
              exact_mod_cast h3
            dsimp [v_l, t']
            rw [hcoc_eq_kx, hC]
            linarith [le_min (mul_nonneg (Nat.cast_nonneg j₀) hη_pos.le) zero_le_one]
          have hvl_le_roof : v_l ≤ roofZero x_l := by
            obtain ⟨C, hC⟩ := roofCocycle_roofZero_int x k_x
            obtain ⟨R, hR⟩ := roofCocycle_roofZero_int x (k_x + 1)
            have hil_lt_R : (i₀ : ℝ) + (l : ℝ) + 1 ≤ (R : ℝ) := by
              have h1 : t + (l : ℝ) < (R : ℝ) := hR ▸ hkx_hi
              have h2 : (i₀ : ℝ) ≤ t := Nat.floor_le ht0
              have h3 : (i₀ : ℤ) + (l : ℤ) < R := by
                have hlt : (((i₀ : ℤ) + (l : ℤ) : ℤ) : ℝ) < (R : ℝ) := by push_cast; linarith
                exact_mod_cast hlt
              have h4 : ((i₀ : ℤ) + (l : ℤ) + 1 : ℤ) ≤ R := by omega
              exact_mod_cast h4
            have hR_eq : (R : ℝ) = (C : ℝ) + roofZero x_l := by
              rw [← hR, ← hC, roofCocycle_add_one]
            dsimp [v_l, t']
            rw [hcoc_eq_kx, hC]
            linarith [min_le_right ((j₀ : ℝ) * η) 1]
          have huv_diff : |v_l - u_l| < η := by
            have heq : v_l - u_l = -(t - t') := by
              dsimp [v_l, u_l]
              rw [hcoc_eq_kx]
              ring
            rw [heq, abs_neg]
            exact ht'_diff
          have hbd_l : baseDist ((puncturedShift ^ k_x) y) x_l < δ :=
            (hwin_slab k_x hkx_nonneg (by omega)).1
          by_cases hu_small : u_l ≤ ((N * 4 * 3 ^ N : ℕ) : ℝ) ∧ v_l ≤ ((N * 4 * 3 ^ N : ℕ) : ℝ)
          · have h1 := hunif ((puncturedShift ^ k_x) y).1 x_l.1 v_l ⟨hvl_nonneg, hu_small.2⟩
              u_l ⟨hu_l_0, hu_small.1⟩ (max_lt hbd_l (huv_diff.trans_le hη_le_δ))
            rw [embedBaseTimeX_of_ne ((puncturedShift ^ k_x) y).2,
              embedBaseTimeX_of_ne x_l.2] at h1
            exact h1.trans (by linarith)
          · push Not at hu_small
            have hdiff_lt1 : |v_l - u_l| < 1 := huv_diff.trans hη_lt_one
            have hboth_large : ((N * 4 * 3 ^ N : ℕ) : ℝ) - 1 < u_l ∧
                ((N * 4 * 3 ^ N : ℕ) : ℝ) - 1 < v_l := by
              by_cases huN : u_l ≤ ((N * 4 * 3 ^ N : ℕ) : ℝ)
              · have hvN := hu_small huN
                exact ⟨by linarith [(abs_lt.mp hdiff_lt1).2], by linarith⟩
              · push Not at huN
                exact ⟨by linarith, by linarith [(abs_lt.mp hdiff_lt1).1]⟩
            have hdx := hN_dist x_l u_l hu_l_0 hu_l_γ hboth_large.1.le
            have hdy : distX ∞
                (roofMk roofZero ((puncturedShift ^ k_x) y) v_l : ExampleSpaceX) < ε := by
              by_cases hvl_lt : v_l < roofZero ((puncturedShift ^ k_x) y)
              · exact hN_dist ((puncturedShift ^ k_x) y) v_l hvl_nonneg hvl_lt hboth_large.2.le
              · have hvl_eq : v_l = roofZero ((puncturedShift ^ k_x) y) := by
                  linarith only [hvl_lt, hvl_le_roof, hroof_kx_eq]
                rw [hvl_eq, ← zero_add (roofZero _), roofMk_add_roof]
                have hcyl_y : ((puncturedShift ^ k_x) y).1 ∈ cylQ N := by
                  by_contra hnot
                  have hnot_succ : ((puncturedShift ^ k_x) y).1 ∉ cylQ ((N - 1) + 1) := by
                    rwa [Nat.sub_add_cancel (by omega : 1 ≤ N)]
                  have hle :=
                    roofZero_le_mul_pow_of_notMem_cylQ_succ (by omega : 1 ≤ N - 1) hnot_succ
                  have hstep : (N - 1) * 4 * 3 ^ (N - 1) + 1 ≤ N * 4 * 3 ^ N := by
                    have hN_eq : N = (N - 1) + 1 := by omega
                    have hpow_ge : 1 ≤ 3 ^ (N - 1) := Nat.one_le_pow _ _ (by decide)
                    conv_rhs => rw [hN_eq, pow_succ]
                    nlinarith only [hN_eq, hpow_ge]
                  have hreal : (((N - 1) * 4 * 3 ^ (N - 1) : ℕ) : ℝ) ≤
                      ((N * 4 * 3 ^ N : ℕ) : ℝ) - 1 := by
                    have hcast : (((N - 1) * 4 * 3 ^ (N - 1) + 1 : ℕ) : ℝ) ≤
                        ((N * 4 * 3 ^ N : ℕ) : ℝ) := by
                      exact_mod_cast hstep
                    rw [Nat.cast_add, Nat.cast_one] at hcast
                    linarith only [hcast]
                  have hb2 := hboth_large.2
                  linarith only [hle, hreal, hb2, hvl_eq]
                have hcyl_y_shift :
                    (puncturedShift ((puncturedShift ^ k_x) y)).1 ∈ cylQ (N - 1) := by
                  rw [puncturedShift_apply]
                  have hcyl_sub : ((puncturedShift ^ k_x) y).1 ∈ cylQ ((N - 1) + 1) :=
                    cylQ_anti (by omega : (N - 1) + 1 ≤ N) hcyl_y
                  exact puncturedShift_mapsTo_cylQ hcyl_sub
                exact hM (puncturedShift ((puncturedShift ^ k_x) y))
                  (cylQ_anti (by omega : M ≤ N - 1) hcyl_y_shift)
                  0 le_rfl (zero_lt_one.trans_le (one_le_roofZero _))
            calc distX (roofMk roofZero ((puncturedShift ^ k_x) y) v_l : ExampleSpaceX)
                  (roofMk roofZero x_l u_l : ExampleSpaceX)
                ≤ distX (roofMk roofZero ((puncturedShift ^ k_x) y) v_l : ExampleSpaceX) ∞ +
                  distX ∞ (roofMk roofZero x_l u_l : ExampleSpaceX) := hdX.dist_triangle _ _ _
              _ = distX ∞ (roofMk roofZero ((puncturedShift ^ k_x) y) v_l : ExampleSpaceX) +
                  distX ∞ (roofMk roofZero x_l u_l : ExampleSpaceX) := by rw [hdX.dist_comm]
              _ < ε + ε := add_lt_add hdy hdx
              _ = 2 * ε := by ring
    · -- Case 3: `(Tn : ℝ) < t < roofZero x`
      push Not at ht_le
      have hx_cyl_n1 : x.1 ∈ cylQ (n + 1) := by
        by_contra hnot
        have hle := roofZero_le_mul_pow_of_notMem_cylQ_succ (by omega : 1 ≤ n) hnot
        linarith
      by_cases hno_jump : t + ((Tn - 1 : ℕ) : ℝ) < roofZero x
      · -- Case 3(i): traveller never jumps down during `l < Tn`
        refine ⟨(∞ : ExampleSpaceX), Or.inl (Or.inl (mem_singleton _)), ?_⟩
        rw [Dynamics.dynDist_lt_iff hTn_pos]
        intro l hl
        rw [exampleFlowX_one_iterate_infty, exampleFlowX_one_iterate_roofMk]
        have hl_le : (l : ℝ) ≤ ((Tn - 1 : ℕ) : ℝ) := by
          have : l ≤ Tn - 1 := by omega
          exact_mod_cast this
        have htl_lt : t + (l : ℝ) < roofZero x := by linarith
        have htl_ge : ((N * 4 * 3 ^ N : ℕ) : ℝ) - 1 ≤ t + (l : ℝ) := by
          have : (0 : ℝ) ≤ (l : ℝ) := Nat.cast_nonneg l
          linarith
        exact (hN_dist x (t + (l : ℝ)) (by positivity) htl_lt htl_ge).trans (by linarith)
      · -- Case 3(ii): traveller jumps down during `l < Tn`
        push Not at hno_jump
        let S_jump : Finset ℕ := (Finset.range Tn).filter fun l ↦ roofZero x ≤ t + (l : ℝ)
        have hS_ne : S_jump.Nonempty :=
          ⟨Tn - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hno_jump⟩⟩
        let i_jump : ℕ := S_jump.min' hS_ne
        have hi_mem := Finset.min'_mem S_jump hS_ne
        rw [Finset.mem_filter, Finset.mem_range] at hi_mem
        have hi_pos : 1 ≤ i_jump := by
          by_contra h0
          have hi0 : i_jump = 0 := Nat.eq_zero_of_not_pos h0
          have h0_ge : roofZero x ≤ t + (i_jump : ℝ) := hi_mem.2
          rw [hi0, Nat.cast_zero, add_zero] at h0_ge
          linarith
        have hbefore : ∀ l : ℕ, l < i_jump → t + (l : ℝ) < roofZero x := by
          intro l hl
          by_contra! hge
          have hmem : l ∈ S_jump :=
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hl.trans hi_mem.1), hge⟩
          exact hl.not_ge (Finset.min'_le S_jump l hmem)
        let u_jump : ℝ := t + (i_jump : ℝ) - roofZero x
        have huj_0 : 0 ≤ u_jump := sub_nonneg.mpr hi_mem.2
        have huj_1 : u_jump < 1 := by
          have hprev := hbefore (i_jump - 1) (by omega)
          have hcast : ((i_jump - 1 : ℕ) : ℝ) = (i_jump : ℝ) - 1 := by
            rw [Nat.cast_sub hi_pos, Nat.cast_one]
          rw [hcast] at hprev
          dsimp [u_jump]
          linarith
        obtain ⟨v_pt, hv_pt_eq⟩ : ∃ v : PuncturedBase, v.1 = expertBaseV n :=
          ⟨⟨expertBaseV n, expertBaseV_ne_baseAllNegOne n⟩, rfl⟩
        have hv_pt_sub : v_pt = ⟨expertBaseV n, expertBaseV_ne_baseAllNegOne n⟩ :=
          Subtype.ext hv_pt_eq
        have hv_roof : roofZero v_pt = (((n + 1) * 4 * 3 ^ (n + 1) : ℕ) : ℝ) := by
          rw [hv_pt_sub]
          exact roofZero_expertBaseV n
        let u_exp : ℝ := (((n + 1) * 4 * 3 ^ (n + 1) - i_jump : ℕ) : ℝ) + min ((0 : ℕ) * η) 1
        let v_cand : ExampleSpaceX := (roofMk roofZero v_pt u_exp : ExampleSpaceX)
        have hv_cand_mem : v_cand ∈ spanningV η K n := by
          dsimp [v_cand, u_exp]
          rw [hv_pt_sub]
          exact mem_spanningV_of_params (η := η) (Nat.succ_pos K)
            (hi_mem.1.trans (Nat.lt_succ_self Tn))
        refine ⟨v_cand, Or.inr hv_cand_mem, ?_⟩
        rw [Dynamics.dynDist_lt_iff hTn_pos]
        intro l hl
        dsimp [v_cand]
        rw [exampleFlowX_one_iterate_roofMk, exampleFlowX_one_iterate_roofMk]
        have hi_le_roof_v : i_jump ≤ (n + 1) * 4 * 3 ^ (n + 1) := by
          have h1 : i_jump < Tn := hi_mem.1
          have h2 : Tn ≤ (n + 1) * 4 * 3 ^ (n + 1) := by
            dsimp [Tn]
            exact Nat.mul_le_mul (Nat.mul_le_mul_right 4 (by omega))
              (Nat.pow_le_pow_right (by decide) (by omega))
          omega
        have hu_exp_eq : u_exp = roofZero v_pt - (i_jump : ℝ) := by
          dsimp [u_exp]
          rw [hv_roof, Nat.cast_sub hi_le_roof_v, Nat.cast_zero, zero_mul, min_eq_left zero_le_one,
            add_zero]
        by_cases hl_lt : l < i_jump
        · have htl_lt : t + (l : ℝ) < roofZero x := hbefore l hl_lt
          have htl_ge : ((N * 4 * 3 ^ N : ℕ) : ℝ) - 1 ≤ t + (l : ℝ) := by
            have : (0 : ℝ) ≤ (l : ℝ) := Nat.cast_nonneg l
            linarith
          have hdx := hN_dist x (t + (l : ℝ)) (by positivity) htl_lt htl_ge
          have hexp_lt : u_exp + (l : ℝ) < roofZero v_pt := by
            have : (l : ℝ) < (i_jump : ℝ) := by exact_mod_cast hl_lt
            linarith
          have hexp_ge : ((N * 4 * 3 ^ N : ℕ) : ℝ) - 1 ≤ u_exp + (l : ℝ) := by
            have hi_lt_Tn : (i_jump : ℝ) < (Tn : ℝ) := by exact_mod_cast hi_mem.1
            have hl_nonneg : (0 : ℝ) ≤ (l : ℝ) := Nat.cast_nonneg l
            have h2Tn_eq : (Tn : ℝ) + (Tn : ℝ) = 2 * (Tn : ℝ) := by ring
            linarith
          have hexp_nonneg : 0 ≤ u_exp + (l : ℝ) := by
            have hN_pos : 1 ≤ N := by dsimp [N]; omega
            have hpow : 1 ≤ 3 ^ N := Nat.one_le_pow _ _ (by decide)
            have h1 : 1 ≤ N * 4 * 3 ^ N := by nlinarith
            have h1r : (1 : ℝ) ≤ ((N * 4 * 3 ^ N : ℕ) : ℝ) := by exact_mod_cast h1
            linarith
          have hdy := hN_dist v_pt (u_exp + (l : ℝ)) hexp_nonneg hexp_lt hexp_ge
          calc distX (roofMk roofZero v_pt (u_exp + (l : ℝ)) : ExampleSpaceX)
                (roofMk roofZero x (t + (l : ℝ)) : ExampleSpaceX)
              ≤ distX (roofMk roofZero v_pt (u_exp + (l : ℝ)) : ExampleSpaceX) ∞ +
                distX ∞ (roofMk roofZero x (t + (l : ℝ)) : ExampleSpaceX) := hdX.dist_triangle _ _ _
            _ = distX ∞ (roofMk roofZero v_pt (u_exp + (l : ℝ)) : ExampleSpaceX) +
                distX ∞ (roofMk roofZero x (t + (l : ℝ)) : ExampleSpaceX) := by rw [hdX.dist_comm]
            _ < ε + ε := add_lt_add hdy hdx
            _ = 2 * ε := by ring
        · push Not at hl_lt
          have hxl_eq : (roofMk roofZero x (t + (l : ℝ)) : ExampleSpaceX) =
              (roofMk roofZero (puncturedShift x) (u_jump + ((l - i_jump : ℕ) : ℝ)) :
                ExampleSpaceX) := by
            congr 1
            have hsum : t + (l : ℝ) = (u_jump + ((l - i_jump : ℕ) : ℝ)) + roofZero x := by
              dsimp [u_jump]
              rw [Nat.cast_sub hl_lt]
              ring
            rw [hsum, roofMk_add_roof]
          have hvl_eq : (roofMk roofZero v_pt (u_exp + (l : ℝ)) : ExampleSpaceX) =
              (roofMk roofZero (puncturedShift v_pt) ((l - i_jump : ℕ) : ℝ) :
                ExampleSpaceX) := by
            congr 1
            have hsum : u_exp + (l : ℝ) = ((l - i_jump : ℕ) : ℝ) + roofZero v_pt := by
              rw [hu_exp_eq, Nat.cast_sub hl_lt]
              ring
            rw [hsum, roofMk_add_roof]
          rw [hxl_eq, hvl_eq]
          have hsh_x_cyl : (puncturedShift x).1 ∈ cylQ n := by
            rw [puncturedShift_apply]
            exact puncturedShift_mapsTo_cylQ hx_cyl_n1
          have hsh_v_cyl : (puncturedShift v_pt).1 ∈ cylQ n := by
            rw [puncturedShift_apply, hv_pt_eq]
            exact puncturedShift_mapsTo_cylQ (expertBaseV_mem_cylQ n)
          have hsh_x_roof : (Tn : ℝ) ≤ roofZero (puncturedShift x) :=
            mul_pow_le_roofZero_of_mem_cylQ (by omega : 1 ≤ n) hsh_x_cyl
          have hsh_v_roof : (Tn : ℝ) ≤ roofZero (puncturedShift v_pt) :=
            mul_pow_le_roofZero_of_mem_cylQ (by omega : 1 ≤ n) hsh_v_cyl
          have hli_lt : ((l - i_jump : ℕ) : ℝ) + 1 ≤ (Tn : ℝ) := by
            have : (l - i_jump) + 1 ≤ Tn := by omega
            exact_mod_cast this
          have hx_lt_roof : u_jump + ((l - i_jump : ℕ) : ℝ) < roofZero (puncturedShift x) := by
            linarith only [hli_lt, hsh_x_roof, huj_1]
          have hv_lt_roof : ((l - i_jump : ℕ) : ℝ) < roofZero (puncturedShift v_pt) := by
            linarith only [hli_lt, hsh_v_roof]
          have hdx := hM (puncturedShift x) (cylQ_anti (by omega : M ≤ n) hsh_x_cyl)
            (u_jump + ((l - i_jump : ℕ) : ℝ)) (by positivity) hx_lt_roof
          have hdy := hM (puncturedShift v_pt) (cylQ_anti (by omega : M ≤ n) hsh_v_cyl)
            ((l - i_jump : ℕ) : ℝ) (Nat.cast_nonneg _) hv_lt_roof
          calc distX (roofMk roofZero (puncturedShift v_pt) ((l - i_jump : ℕ) : ℝ) : ExampleSpaceX)
                (roofMk roofZero (puncturedShift x) (u_jump + ((l - i_jump : ℕ) : ℝ)) :
                  ExampleSpaceX)
              ≤ distX (roofMk roofZero (puncturedShift v_pt) ((l - i_jump : ℕ) : ℝ) : ExampleSpaceX)
                  ∞ +
                distX ∞
                  (roofMk roofZero (puncturedShift x) (u_jump + ((l - i_jump : ℕ) : ℝ)) :
                    ExampleSpaceX) := hdX.dist_triangle _ _ _
            _ = distX ∞
                  (roofMk roofZero (puncturedShift v_pt) ((l - i_jump : ℕ) : ℝ) : ExampleSpaceX) +
                distX ∞
                  (roofMk roofZero (puncturedShift x) (u_jump + ((l - i_jump : ℕ) : ℝ)) :
                    ExampleSpaceX) := by rw [hdX.dist_comm]
            _ < ε + ε := add_lt_add hdy hdx
            _ = 2 * ε := by ring

private lemma tendsto_log_spanning_bound_div_atTop (K L : ℕ) :
    Tendsto (fun n : ℕ ↦
      Real.log ((1 + (K + 1) * (n * 4 * 3 ^ n + 1) *
        (K + 2) ^ (2 * 4 * 3 ^ (n + 1) + 2 * max L (n + 1) + 3) +
        (K + 1) * (n * 4 * 3 ^ n + 1) : ℕ) : ℝ) / ((n * 4 * 3 ^ n : ℕ) : ℝ))
      atTop (𝓝 0) := by
  let b : ℕ → ℕ := fun n ↦ n * 4 * 3 ^ n
  let a : ℕ → ℝ := fun n ↦
    (Real.log ((3 * (K + 1) : ℕ) : ℝ) + (((n + 1 : ℕ) : ℝ) * Real.log 9 +
      (((2 * 4 * 3 ^ (n + 1) + 2 * max L (n + 1) + 3 : ℕ) : ℝ) * Real.log (K + 2)))) / (b n : ℝ)
  have hb_atTop : Tendsto (fun n : ℕ ↦ (b n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp <| tendsto_atTop_atTop.mpr fun M ↦ ⟨M + 1, fun n hn ↦ by
      have hpow : 1 ≤ 3 ^ n := Nat.one_le_pow _ _ (by decide)
      dsimp [b]
      nlinarith⟩
  have ha_tendsto : Tendsto a atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ Real.log ((3 * (K + 1) : ℕ) : ℝ) / (b n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hb_atTop
    have h2 : Tendsto (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) * Real.log 9) / (b n : ℝ)) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ((eventually_gt_atTop 0).mono fun n hn ↦ ?_)
        ((tendsto_const_nhds (x := Real.log 9)).div_atTop tendsto_natCast_atTop_atTop)
      have h9_nn : 0 ≤ Real.log 9 := Real.log_nonneg (by norm_num)
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hb_pos : (0 : ℝ) < (b n : ℝ) := by
        have hpow : 0 < 3 ^ n := Nat.pow_pos (by decide)
        have : 0 < b n := by dsimp [b]; positivity
        exact_mod_cast this
      rw [Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg _) h9_nn) hb_pos.le)]
      have hpow : n + 1 ≤ 3 ^ n := by
        clear hn hn_pos hb_pos
        induction n with
        | zero => simp
        | succ m ih =>
          have h1 : 1 ≤ 3 ^ m := Nat.one_le_pow _ _ (by decide)
          rw [pow_succ]
          nlinarith
      have hcast_le : ((n + 1 : ℕ) : ℝ) ≤ 4 * (3 : ℝ) ^ n := by
        have h1 : ((n + 1 : ℕ) : ℝ) ≤ (3 : ℝ) ^ n := by exact_mod_cast hpow
        have h2' : (0 : ℝ) ≤ (3 : ℝ) ^ n := by positivity
        linarith
      have hb_eq : (b n : ℝ) = (n : ℝ) * (4 * (3 : ℝ) ^ n) := by
        dsimp [b]
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow]
        push_cast
        ring
      have h3n_pos : (0 : ℝ) < 4 * (3 : ℝ) ^ n := by positivity
      calc (((n + 1 : ℕ) : ℝ) * Real.log 9) / (b n : ℝ)
          ≤ ((4 * (3 : ℝ) ^ n) * Real.log 9) / (b n : ℝ) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcast_le h9_nn) hb_pos.le
        _ = (Real.log 9 * (4 * (3 : ℝ) ^ n)) / ((n : ℝ) * (4 * (3 : ℝ) ^ n)) := by
            rw [hb_eq, mul_comm]
        _ = Real.log 9 / (n : ℝ) := mul_div_mul_right _ _ h3n_pos.ne'
    have h3 : Tendsto (fun n : ℕ ↦
        (((2 * 4 * 3 ^ (n + 1) + 2 * max L (n + 1) + 3 : ℕ) : ℝ) * Real.log (K + 2)) / (b n : ℝ))
        atTop (𝓝 0) := by
      have h3a : Tendsto (fun n : ℕ ↦ (8 * Real.log (K + 2)) / (n : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have h3b : Tendsto (fun n : ℕ ↦
          (((2 * L + 3 : ℕ) : ℝ) * Real.log (K + 2)) / (b n : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hb_atTop
      refine squeeze_zero_norm' ((eventually_gt_atTop 0).mono fun n hn ↦ ?_)
        (by simpa only [Pi.add_apply, add_zero] using h3a.add h3b)
      have hK2 : 0 ≤ Real.log (K + 2) :=
        Real.log_nonneg (by linarith [show (0 : ℝ) ≤ K by exact_mod_cast Nat.zero_le K])
      have hb_pos : (0 : ℝ) < (b n : ℝ) := by
        have hpow : 0 < 3 ^ n := Nat.pow_pos (by decide)
        have : 0 < b n := by dsimp [b]; positivity
        exact_mod_cast this
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      rw [Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg _) hK2) hb_pos.le)]
      have hpow_le : n + 1 ≤ 3 ^ n := by
        clear hn hn_pos hb_pos
        induction n with
        | zero => simp
        | succ m ih =>
          have h1 : 1 ≤ 3 ^ m := Nat.one_le_pow _ _ (by decide)
          rw [pow_succ]
          nlinarith
      have hnat_le : 2 * 4 * 3 ^ (n + 1) + 2 * max L (n + 1) + 3 ≤
          8 * (4 * 3 ^ n) + (2 * L + 3) := by
        have hmax : max L (n + 1) ≤ L + (n + 1) := by omega
        rw [pow_succ]
        omega
      have hsplit : ((2 * 4 * 3 ^ (n + 1) + 2 * max L (n + 1) + 3 : ℕ) : ℝ) ≤
          8 * (4 * (3 : ℝ) ^ n) + ((2 * L + 3 : ℕ) : ℝ) := by
        have hc : ((2 * 4 * 3 ^ (n + 1) + 2 * max L (n + 1) + 3 : ℕ) : ℝ) ≤
            ((8 * (4 * 3 ^ n) + (2 * L + 3) : ℕ) : ℝ) := by exact_mod_cast hnat_le
        push_cast at hc ⊢
        linarith only [hc]
      have hb_eq : (b n : ℝ) = (n : ℝ) * (4 * (3 : ℝ) ^ n) := by
        dsimp [b]
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow]
        push_cast
        ring
      have h3n_pos : (0 : ℝ) < 4 * (3 : ℝ) ^ n := by positivity
      calc (((2 * 4 * 3 ^ (n + 1) + 2 * max L (n + 1) + 3 : ℕ) : ℝ) * Real.log (K + 2)) / (b n : ℝ)
          ≤ ((8 * (4 * (3 : ℝ) ^ n) + ((2 * L + 3 : ℕ) : ℝ)) * Real.log (K + 2)) / (b n : ℝ) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hsplit hK2) hb_pos.le
        _ = (8 * (4 * (3 : ℝ) ^ n) * Real.log (K + 2)) / ((n : ℝ) * (4 * (3 : ℝ) ^ n)) +
              (((2 * L + 3 : ℕ) : ℝ) * Real.log (K + 2)) / (b n : ℝ) := by
            rw [add_mul, add_div]
            congr 1
            rw [hb_eq]
        _ = 8 * Real.log (K + 2) / (n : ℝ) +
              (((2 * L + 3 : ℕ) : ℝ) * Real.log (K + 2)) / (b n : ℝ) := by
            congr 1
            rw [show 8 * (4 * (3 : ℝ) ^ n) * Real.log (K + 2) =
                (8 * Real.log (K + 2)) * (4 * (3 : ℝ) ^ n) by ring,
              mul_div_mul_right _ _ h3n_pos.ne']
    have hsum_tendsto : Tendsto (fun n : ℕ ↦
        Real.log ((3 * (K + 1) : ℕ) : ℝ) / (b n : ℝ) +
          ((((n + 1 : ℕ) : ℝ) * Real.log 9) / (b n : ℝ) +
            (((2 * 4 * 3 ^ (n + 1) + 2 * max L (n + 1) + 3 : ℕ) : ℝ) * Real.log (K + 2)) /
              (b n : ℝ)))
        atTop (𝓝 (0 + (0 + 0))) :=
      h1.add (h2.add h3)
    rw [add_zero, add_zero] at hsum_tendsto
    refine hsum_tendsto.congr fun n ↦ ?_
    dsimp [a]
    ring
  refine squeeze_zero_norm' ((eventually_gt_atTop 0).mono fun n hn ↦ ?_) ha_tendsto
  have hb_pos : (0 : ℝ) < (b n : ℝ) := by
    have hpow : 0 < 3 ^ n := Nat.pow_pos (by decide)
    have : 0 < b n := by dsimp [b]; positivity
    exact_mod_cast this
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Real.log_natCast_nonneg _) hb_pos.le)]
  refine div_le_div_of_nonneg_right ?_ hb_pos.le
  have h1_le : 1 ≤ (K + 1) * (b n + 1) := by
    have : 1 ≤ b n + 1 := by omega
    nlinarith
  have hV_le : (K + 1) * (b n + 1) ≤
      (K + 1) * (b n + 1) * (K + 2) ^ (2 * 4 * 3 ^ (n + 1) + 2 * max L (n + 1) + 3) :=
    Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))
  have hb1_le_9 : b n + 1 ≤ 9 ^ (n + 1) := by
    have hpow : 1 ≤ 3 ^ n := Nat.one_le_pow _ _ (by decide)
    have hn_le : n ≤ 3 ^ n := (Nat.lt_pow_self (by decide : 1 < 3)).le
    have hbn_le : b n ≤ 4 * 9 ^ n := by
      dsimp [b]
      have h39 : 3 ^ n * 3 ^ n = 9 ^ n := by rw [← Nat.mul_pow]
      nlinarith
    rw [pow_succ]
    have h9_pos : 1 ≤ 9 ^ n := Nat.one_le_pow _ _ (by decide)
    omega
  have hnat_bound :
      1 + (K + 1) * (b n + 1) * (K + 2) ^ (2 * 4 * 3 ^ (n + 1) + 2 * max L (n + 1) + 3) +
        (K + 1) * (b n + 1) ≤
      (3 * (K + 1)) * 9 ^ (n + 1) *
        (K + 2) ^ (2 * 4 * 3 ^ (n + 1) + 2 * max L (n + 1) + 3) := by
    calc 1 + (K + 1) * (b n + 1) * (K + 2) ^ (2 * 4 * 3 ^ (n + 1) + 2 * max L (n + 1) + 3) +
          (K + 1) * (b n + 1)
        ≤ 3 * ((K + 1) * (b n + 1) *
            (K + 2) ^ (2 * 4 * 3 ^ (n + 1) + 2 * max L (n + 1) + 3)) := by omega
      _ = (3 * (K + 1)) * (b n + 1) *
            (K + 2) ^ (2 * 4 * 3 ^ (n + 1) + 2 * max L (n + 1) + 3) := by ring
      _ ≤ (3 * (K + 1)) * 9 ^ (n + 1) *
            (K + 2) ^ (2 * 4 * 3 ^ (n + 1) + 2 * max L (n + 1) + 3) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hb1_le_9)
  have hcast_bound :
      ((1 + (K + 1) * (b n + 1) * (K + 2) ^ (2 * 4 * 3 ^ (n + 1) + 2 * max L (n + 1) + 3) +
        (K + 1) * (b n + 1) : ℕ) : ℝ) ≤
      ((3 * (K + 1) : ℕ) : ℝ) *
        ((9 : ℝ) ^ (n + 1) * ((K + 2 : ℝ) ^ (2 * 4 * 3 ^ (n + 1) + 2 * max L (n + 1) + 3))) := by
    have hc :
        ((1 + (K + 1) * (b n + 1) * (K + 2) ^ (2 * 4 * 3 ^ (n + 1) + 2 * max L (n + 1) + 3) +
          (K + 1) * (b n + 1) : ℕ) : ℝ) ≤
        (((3 * (K + 1)) * 9 ^ (n + 1) *
          (K + 2) ^ (2 * 4 * 3 ^ (n + 1) + 2 * max L (n + 1) + 3) : ℕ) : ℝ) := by
      exact_mod_cast hnat_bound
    push_cast at hc ⊢
    linarith
  have hlog_le := Real.log_le_log (by positivity) hcast_bound
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow] at hlog_le
  exact hlog_le

/-- **Section 6.3 zero topological entropy**: the time-$1$ map of $(X, \phi)$ has topological
entropy zero. -/
theorem topEntropyHomeo_exampleFlowX_one_eq_zero :
    topEntropyHomeo (exampleFlowX.toHomeomorph 1) = 0 := by
  let _ : TopologicalSpace.MetrizableSpace ExampleSpaceX :=
    metrizableSpace_compactifiedSuspension continuous_roofZero zero_lt_one one_le_roofZero
  obtain ⟨distX, hdX⟩ := TopologicalSpace.exists_isCompatibleMetric ExampleSpaceX
  rw [topEntropyHomeo_eq_sSup_partScaleEntropy (exampleFlowX.toHomeomorph 1) hdX]
  refine nonpos_iff_eq_zero.mp (sSup_le ?_)
  rintro _ ⟨ε, hε, rfl⟩
  dsimp only
  refine le_of_eq (ENNReal.ofReal_eq_zero.mpr ?_)
  have hε_pos : 0 < ε := Set.mem_Ioi.mp hε
  let ε' : ℝ := min (ε / 4) (1 / 2)
  have hε'_pos : 0 < ε' := lt_min (by positivity) (by norm_num)
  have hε'_lt1 : ε' < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have h2ε'_le : 2 * ε' ≤ ε / 2 := by
    have : ε' ≤ ε / 4 := min_le_left _ _
    linarith
  obtain ⟨N, K, L, η, hη, hspan⟩ := exists_params_isSpanningSet_exampleFlowX hdX hε'_pos hε'_lt1
  let b : ℕ → ℕ := fun n ↦ n * 4 * 3 ^ n
  have hb_atTop : Tendsto b atTop atTop := tendsto_atTop_atTop.mpr fun M ↦ ⟨M + 1, fun n hn ↦ by
    have hpow : 1 ≤ 3 ^ n := Nat.one_le_pow _ _ (by decide)
    dsimp [b]
    nlinarith⟩
  have hlim_subseq : Tendsto (fun n : ℕ ↦
      Real.log (partEps (Dynamics.dynDist (⇑(exampleFlowX.toHomeomorph 1)) distX (b n)) ε : ℝ) /
        (b n : ℝ))
      atTop (𝓝 (partScaleEntropy (⇑(exampleFlowX.toHomeomorph 1)) distX ε)) :=
    (tendsto_log_partEps_dynDist_div_atTop (exampleFlowX.toHomeomorph 1).continuous hdX hε).comp
      hb_atTop
  refine le_of_tendsto_of_tendsto hlim_subseq (tendsto_log_spanning_bound_div_atTop K L) ?_
  filter_upwards [eventually_gt_atTop N] with n hn
  have hbn_pos : 0 < b n := by
    have hn_pos : 0 < n := by omega
    have hpow : 0 < 3 ^ n := Nat.pow_pos (by decide)
    dsimp [b]
    positivity
  let _ := Classical.decEq ExampleSpaceX
  let F : Finset ExampleSpaceX :=
    (({(∞ : ExampleSpaceX)} : Finset ExampleSpaceX) ∪ spanningG η hη K L n) ∪ spanningV η K n
  have hF_span : IsEpsSpanningSet
      (Dynamics.dynDist (⇑(exampleFlowX.toHomeomorph 1)) distX (b n)) (ε / 2)
      (F : Set ExampleSpaceX) := by
    intro z
    obtain ⟨a, haF, hlt⟩ := hspan n hn z
    refine ⟨a, ?_, hlt.trans_le h2ε'_le⟩
    simpa [F, Finset.coe_union, or_assoc] using haF
  have hF_card : F.card ≤
      1 + (K + 1) * (b n + 1) * (K + 2) ^ (2 * 4 * 3 ^ (n + 1) + 2 * max L (n + 1) + 3) +
        (K + 1) * (b n + 1) := by
    dsimp [F]
    calc ((({(∞ : ExampleSpaceX)} : Finset ExampleSpaceX) ∪ spanningG η hη K L n) ∪
            spanningV η K n).card
        ≤ (({(∞ : ExampleSpaceX)} : Finset ExampleSpaceX) ∪ spanningG η hη K L n).card +
            (spanningV η K n).card :=
          Finset.card_union_le _ _
      _ ≤ (({(∞ : ExampleSpaceX)} : Finset ExampleSpaceX).card + (spanningG η hη K L n).card) +
            (spanningV η K n).card :=
          Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ = 1 + (spanningG η hη K L n).card + (spanningV η K n).card := by simp
      _ ≤ 1 + (K + 1) * (b n + 1) *
            (K + 2) ^ (2 * 4 * 3 ^ (n + 1) + 2 * max L (n + 1) + 3) +
            (K + 1) * (b n + 1) :=
          Nat.add_le_add (Nat.add_le_add_left (card_spanningG_le η hη K L n) 1)
            (card_spanningV_le η K n)
  have hpart_le :
      partEps (Dynamics.dynDist (⇑(exampleFlowX.toHomeomorph 1)) distX (b n)) ε ≤ F.card :=
    (partEps_le_spanEps_half
      (hdX.dynDist (exampleFlowX.toHomeomorph 1).continuous hbn_pos) hε).trans
      (spanEps_le_card_of_isEpsSpanningSet hF_span)
  refine div_le_div_of_nonneg_right (Real.log_le_log (Nat.cast_pos.mpr
    (partEps_pos ((hdX.dynDist (exampleFlowX.toHomeomorph 1).continuous hbn_pos)) hε)) ?_)
    (Nat.cast_nonneg (b n))
  exact_mod_cast hpart_le.trans hF_card

/-- **Section 6.3 flow topological entropy**: the compactified flow $(X, \phi)$ has topological
entropy zero. -/
theorem topEntropyFlow_exampleFlowX_eq_zero :
    topEntropyFlow exampleFlowX = 0 := by
  let _ : TopologicalSpace.MetrizableSpace ExampleSpaceX :=
    metrizableSpace_compactifiedSuspension continuous_roofZero zero_lt_one one_le_roofZero
  rw [topEntropyFlow_eq_topEntropyHomeo_one exampleFlowX]
  exact topEntropyHomeo_exampleFlowX_one_eq_zero

end FlowXZeroEntropy

end Papers.arxiv_2602_22643
