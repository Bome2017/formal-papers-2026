module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Fryzlewicz, "LABS: Extending the
   scope of binary segmentation via a look-ahead device", arXiv:2608.21122 (v1),
   https://arxiv.org/abs/2608.21122. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Sort
public import Papers.arxiv_2608_21122.Algorithm
public import Papers.arxiv_2608_21122.Consistency
public import Papers.arxiv_2608_21122.ContinuumKernel
public import Papers.arxiv_2608_21122.Contrast
public import Papers.arxiv_2608_21122.DiscreteToolkit
public import Papers.arxiv_2608_21122.GridConstants
public import Papers.arxiv_2608_21122.GridPopulation
public import Papers.arxiv_2608_21122.GridProfile
public import Papers.arxiv_2608_21122.GridTransfer
public import Papers.arxiv_2608_21122.NonVacuity
public import Papers.arxiv_2608_21122.PopulationConstants
public import Papers.arxiv_2608_21122.SampleTransfer
public import Papers.arxiv_2608_21122.WindowLocalization

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Consistency of LABS-Grid

This module formalizes the recursive grid tracking radii $K_v$ and overall localization scale
$C_\star$ (`def:gradii`), deterministic recursion tracking across the admissible threshold band
(`prop:gtrack`), asymptotic consistency of LABS-Grid for all $R \ge 2$ (`thm:grid`, `rem:noR`,
`rem:thresholdM`, `rem:gridchanges`), exact two-point recovery at $M = R = 2$ (`rem:M2`), and
joint intended-domain non-vacuity on the symmetric two-kink trap signal with i.i.d. Gaussian noise.

## Main declarations

- `gridNodeTrackingConst`, `gridNodeTrackingConst_root`, `gridNodeTrackingConst_nonneg`,
  `gridNodeTrackingConst_children`, `gridTrackingStarConst`, `gridTrackingStarConst_def`,
  `le_gridTrackingStarConst`: grid node tracking constants (`\ref{def:gradii}`).
- `labsGrid_tracks_recursion_uniform`, `labsGrid_tracks_recursion`,
  `labsGrid_uniform_threshold_band`, `labsGrid_uniform_threshold_band_null`: deterministic
  recursion tracking (`\ref{prop:gtrack}`).
- `labsGrid_consistency_trackingStarConst`, `labsGrid_consistency`,
  `labsGrid_consistency_null`, `labsGrid_consistency_of_any`: asymptotic consistency
  (`\ref{thm:grid}`).
- `labsGrid_two_two_recovers_labs_consistency`: exact $M = R = 2$ reduction (`\ref{rem:M2}`).
- `trap_gridPop_two_two`, `trap_gaussian_grid_nonvacuity`: joint non-vacuity witness.

## Source correspondence

Formalizes Supplement Sections S4.3--S4.4 (Definition `\ref{def:gradii}`, Proposition
`\ref{prop:gtrack}`, Theorem `\ref{thm:grid}`, Remarks `\ref{rem:noR}`, `\ref{rem:thresholdM}`,
`\ref{rem:gridchanges}`, `\ref{rem:M2}`) of Piotr Fryzlewicz, *"LABS: Extending the scope of
binary segmentation via a look-ahead device"*, `arXiv:2608.21122v1`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2608_21122

open scoped Topology

section GridTrackingConstants

private def ValidGridTree {N : ℕ} (q d : Fin N → ℝ) (M R : ℕ) : Prop :=
  GridPopTerminates q d M R ∧ 2 ≤ M ∧ StrictMono q ∧ ∀ j, d j ≠ 0

private def gridParents {N : ℕ} (q d : Fin N → ℝ) (M R : ℕ) (α β : ℝ) : Finset (ℝ × ℝ) :=
  (gridPopTree q d M R).filter fun p ↦
    (popLiveKinks q p.1 p.2).Nonempty ∧
      ((α = p.1 ∧ β = pooledArgmax q d M p.1 p.2) ∨
        (α = pooledArgmax q d M p.1 p.2 ∧ β = p.2))

private def gridAncCard {N : ℕ} (q d : Fin N → ℝ) (M R : ℕ) (α β : ℝ) : ℕ :=
  ((gridPopTree q d M R).filter fun p ↦ p.1 ≤ α ∧ β ≤ p.2).card

private lemma gridAncCard_le_treeCard {N : ℕ} (q d : Fin N → ℝ) (M R : ℕ) (α β : ℝ) :
    gridAncCard q d M R α β ≤ (gridPopTree q d M R).card :=
  Finset.card_le_card (Finset.filter_subset _ _)

private lemma gridAncCard_parent_lt {N : ℕ} {q d : Fin N → ℝ} {M R : ℕ}
    (h : ValidGridTree q d M R) {α β : ℝ} (hmem : (α, β) ∈ gridPopTree q d M R)
    {p : ℝ × ℝ} (hp : p ∈ gridParents q d M R α β) :
    gridAncCard q d M R p.1 p.2 < gridAncCard q d M R α β := by
  rw [gridParents, Finset.mem_filter] at hp; rcases hp with ⟨hp_tree, hpV, hchild⟩
  have hpb := gridPopTree_bounds h.2.1 h.1 h.2.2.1 h.2.2.2 p hp_tree
  have hc := (pooledArgmax_mem h.2.1 hpb.2.1 h.2.2.1 h.2.2.2 hpV).1
  have hsub : p.1 ≤ α ∧ β ≤ p.2 ∧ β - α < p.2 - p.1 := by
    rcases hchild with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨le_rfl, hc.2.le, by linarith [hc.2]⟩
    · exact ⟨hc.1.le, le_rfl, by linarith [hc.1]⟩
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun x hx ↦ ?_, fun heq ↦ ?_⟩)
  · rw [Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, hx.2.1.trans hsub.1, hsub.2.1.trans hx.2.2⟩
  · have h1 : (α, β) ∈ (gridPopTree q d M R).filter fun x ↦ x.1 ≤ α ∧ β ≤ x.2 :=
      Finset.mem_filter.mpr ⟨hmem, le_rfl, le_rfl⟩
    rw [← heq, Finset.mem_filter] at h1; linarith [h1.2.1, h1.2.2, hsub.2.2]

private def gridTrackRadiusAux {N : ℕ} (q d : Fin N → ℝ) (M R : ℕ)
    (C₁ : ℝ → ℝ → ℝ) (C₀ CL : ℝ) : ℕ → ℝ → ℝ → ℝ
  | 0, _, _ => 0
  | k + 1, α, β =>
    if (α, β) ∈ gridPopTree q d M R then
      let P := gridParents q d M R α β
      if hP : P.Nonempty then
        P.sup' hP fun p ↦
          let Kp := gridTrackRadiusAux q d M R C₁ C₀ CL k p.1 p.2
          max Kp (C₁ p.1 p.2 + C₀ + CL * Kp)
      else 0
    else 0

private lemma gridTrackRadiusAux_nonneg {N : ℕ} (q d : Fin N → ℝ) (M R : ℕ)
    (C₁ : ℝ → ℝ → ℝ) (C₀ CL : ℝ) :
    ∀ (k : ℕ) (α β : ℝ), 0 ≤ gridTrackRadiusAux q d M R C₁ C₀ CL k α β
  | 0, _, _ => le_rfl
  | k + 1, α, β => by
    rw [gridTrackRadiusAux]; by_cases hmem : (α, β) ∈ gridPopTree q d M R
    · rw [ite_eq_left hmem]; dsimp only
      by_cases hP : (gridParents q d M R α β).Nonempty
      · rw [dite_eq_left hP]; obtain ⟨p, hp⟩ := hP
        refine (gridTrackRadiusAux_nonneg q d M R C₁ C₀ CL k p.1 p.2).trans
          ((le_max_left _ _).trans (Finset.le_sup' (fun x : ℝ × ℝ ↦
            let Kx := gridTrackRadiusAux q d M R C₁ C₀ CL k x.1 x.2
            max Kx (C₁ x.1 x.2 + C₀ + CL * Kx)) hp))
      · rw [dite_eq_right hP]
    · rw [ite_eq_right hmem]

private lemma gridTrackRadiusAux_congr_of_le {N : ℕ} {q d : Fin N → ℝ} {M R : ℕ}
    (C₁ : ℝ → ℝ → ℝ) (C₀ CL : ℝ) (h : ValidGridTree q d M R) :
    ∀ {k₁ k₂ : ℕ} {α β : ℝ}, (α, β) ∈ gridPopTree q d M R →
      gridAncCard q d M R α β ≤ k₁ → k₁ ≤ k₂ →
      gridTrackRadiusAux q d M R C₁ C₀ CL k₁ α β =
        gridTrackRadiusAux q d M R C₁ C₀ CL k₂ α β
  | 0, _, α, β, hmem, hk₁, _ => by
    have h1 : 0 < gridAncCard q d M R α β :=
      Finset.card_pos.mpr ⟨(α, β), Finset.mem_filter.mpr ⟨hmem, le_rfl, le_rfl⟩⟩
    omega
  | m + 1, k₂, α, β, hmem, hk₁, hk₁₂ => by
    obtain ⟨m₂, rfl⟩ : ∃ m₂, k₂ = m₂ + 1 := ⟨k₂ - 1, by omega⟩
    rw [gridTrackRadiusAux, gridTrackRadiusAux, ite_eq_left hmem, ite_eq_left hmem]
    dsimp only; by_cases hP : (gridParents q d M R α β).Nonempty
    · rw [dite_eq_left hP, dite_eq_left hP]
      refine Finset.sup'_congr hP rfl fun p hp ↦ ?_
      have hp_tree : (p.1, p.2) ∈ gridPopTree q d M R := by simpa using (Finset.mem_filter.mp hp).1
      have hp_lt := gridAncCard_parent_lt h hmem hp
      have heq := gridTrackRadiusAux_congr_of_le C₁ C₀ CL h (k₁ := m) (k₂ := m₂)
        hp_tree (by omega) (by omega)
      rw [heq]
    · rw [dite_eq_right hP, dite_eq_right hP]

/-- Dimensionless grid node tracking constant $K_v$ at population window $v = (\alpha, \beta)$,
initialized at $K_{(0, 1)} = 0$ and updated recursively along $\mathcal{T}_{M,R}(g)$
(`def:gradii`). -/
def gridNodeTrackingConst {N : ℕ} (q d : Fin N → ℝ) (M R : ℕ) (σ : NNReal)
    (α β : ℝ) : ℝ :=
  have := Classical.propDecidable
  if ValidGridTree q d M R then
    gridTrackRadiusAux q d M R (gridNodeLocConst q d M R σ) (gridTreeTransferZero q d M R)
      (gridTreeTransferLip q d M R) (gridPopTree q d M R).card α β
  else 0

private lemma gridNodeTrackingConst_eq_aux {N : ℕ} {q d : Fin N → ℝ} {M R : ℕ}
    (h : ValidGridTree q d M R) (σ : NNReal) (α β : ℝ) :
    gridNodeTrackingConst q d M R σ α β =
      gridTrackRadiusAux q d M R (gridNodeLocConst q d M R σ) (gridTreeTransferZero q d M R)
        (gridTreeTransferLip q d M R) (gridPopTree q d M R).card α β := by
  classical
  unfold gridNodeTrackingConst; exact ite_eq_left h

/-- At the root window $(0, 1)$, the dimensionless grid tracking constant vanishes. -/
@[simp]
theorem gridNodeTrackingConst_root {N : ℕ} (q d : Fin N → ℝ) (M R : ℕ) (σ : NNReal) :
    gridNodeTrackingConst q d M R σ 0 1 = 0 := by
  classical
  unfold gridNodeTrackingConst; by_cases h : ValidGridTree q d M R
  · rw [ite_eq_left h]
    have hcard_pos : 0 < (gridPopTree q d M R).card :=
      Finset.card_pos.mpr ⟨(0, 1), gridPopTree_mem_root h.1⟩
    obtain ⟨k, hk⟩ : ∃ k, (gridPopTree q d M R).card = k + 1 :=
      ⟨(gridPopTree q d M R).card - 1, by omega⟩
    rw [hk, gridTrackRadiusAux, ite_eq_left (gridPopTree_mem_root h.1)]
    have hP_empty : gridParents q d M R 0 1 = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun p hp ↦ ?_
      rw [gridParents, Finset.mem_filter] at hp; rcases hp with ⟨hp_tree, hpV, hchild⟩
      have hpb := gridPopTree_bounds h.2.1 h.1 h.2.2.1 h.2.2.2 p hp_tree
      have hc := (pooledArgmax_mem h.2.1 hpb.2.1 h.2.2.1 h.2.2.2 hpV).1
      rcases hchild with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> linarith [hpb.1, hpb.2.2, hc.1, hc.2]
    dsimp only; rw [dite_eq_right (by rw [hP_empty]; exact Finset.not_nonempty_empty)]
  · rw [ite_eq_right h]

/-- Non-negativity $K_v \ge 0$ of every grid node tracking constant. -/
theorem gridNodeTrackingConst_nonneg {N : ℕ} (q d : Fin N → ℝ) (M R : ℕ) (σ : NNReal)
    (α β : ℝ) : 0 ≤ gridNodeTrackingConst q d M R σ α β := by
  classical
  unfold gridNodeTrackingConst; split_ifs
  · exact gridTrackRadiusAux_nonneg _ _ _ _ _ _ _ _ _ _
  · exact le_rfl

/-- Parent-to-child update bound for `gridNodeTrackingConst` at every non-empty node
$(\alpha, \beta) \in \mathcal{T}_{M,R}(g)$ (`def:gradii`). -/
theorem gridNodeTrackingConst_children {N : ℕ} {q d : Fin N → ℝ} {M R : ℕ}
    (hM : 2 ≤ M) (hterm : GridPopTerminates q d M R) (hq : StrictMono q) (hd : ∀ j, d j ≠ 0)
    (σ : NNReal) {α β : ℝ} (hmem : (α, β) ∈ gridPopTree q d M R)
    (hV : (popLiveKinks q α β).Nonempty) :
    let c := pooledArgmax q d M α β
    let K_next := max (gridNodeTrackingConst q d M R σ α β)
      (gridNodeLocConst q d M R σ α β + gridTreeTransferZero q d M R +
        gridTreeTransferLip q d M R * gridNodeTrackingConst q d M R σ α β)
    K_next ≤ gridNodeTrackingConst q d M R σ α c ∧
      K_next ≤ gridNodeTrackingConst q d M R σ c β := by
  classical
  have h : ValidGridTree q d M R := ⟨hterm, hM, hq, hd⟩
  have hcl := gridPopTree_closed hM hterm hq hd (α, β) hmem hV
  set c := pooledArgmax q d M α β
  have hcard_pos : 0 < (gridPopTree q d M R).card := Finset.card_pos.mpr ⟨(α, β), hmem⟩
  obtain ⟨k, hk⟩ : ∃ k, (gridPopTree q d M R).card = k + 1 :=
    ⟨(gridPopTree q d M R).card - 1, by omega⟩
  have hstep : ∀ {u v : ℝ}, (u, v) ∈ gridPopTree q d M R →
      (α, β) ∈ gridParents q d M R u v →
      max (gridNodeTrackingConst q d M R σ α β)
        (gridNodeLocConst q d M R σ α β + gridTreeTransferZero q d M R +
          gridTreeTransferLip q d M R * gridNodeTrackingConst q d M R σ α β) ≤
        gridNodeTrackingConst q d M R σ u v := fun {u v} huv hp ↦ by
    have hk_anc : gridAncCard q d M R α β ≤ k := by
      have hlt : gridAncCard q d M R α β < gridAncCard q d M R u v :=
        gridAncCard_parent_lt h huv hp
      have := gridAncCard_le_treeCard q d M R u v; omega
    have hcongr := gridTrackRadiusAux_congr_of_le (gridNodeLocConst q d M R σ)
      (gridTreeTransferZero q d M R) (gridTreeTransferLip q d M R) h hmem hk_anc
      (Nat.le_succ k)
    have hK_eq : gridNodeTrackingConst q d M R σ α β =
        gridTrackRadiusAux q d M R (gridNodeLocConst q d M R σ) (gridTreeTransferZero q d M R)
          (gridTreeTransferLip q d M R) k α β := by
      rw [gridNodeTrackingConst_eq_aux h σ α β, hk, ← hcongr]
    rw [hK_eq, gridNodeTrackingConst_eq_aux h σ u v, hk, gridTrackRadiusAux, ite_eq_left huv]
    dsimp only; rw [dite_eq_left ⟨(α, β), hp⟩]
    exact Finset.le_sup' (fun p : ℝ × ℝ ↦
      let Kp := gridTrackRadiusAux q d M R (gridNodeLocConst q d M R σ)
        (gridTreeTransferZero q d M R) (gridTreeTransferLip q d M R) k p.1 p.2
      max Kp (gridNodeLocConst q d M R σ p.1 p.2 + gridTreeTransferZero q d M R +
        gridTreeTransferLip q d M R * Kp)) hp
  exact ⟨hstep hcl.1 (Finset.mem_filter.mpr ⟨hmem, hV, Or.inl ⟨rfl, rfl⟩⟩),
    hstep hcl.2 (Finset.mem_filter.mpr ⟨hmem, hV, Or.inr ⟨rfl, rfl⟩⟩)⟩

/-- Overall dimensionless localization constant
$C_\star = \max\{\max_{v \in \mathcal{T}_{M,R}(g)} K_v, C^{M,R}_{\mathrm{rt}}\}$
for LABS-Grid (`def:gradii`). -/
def gridTrackingStarConst {N : ℕ} (q d : Fin N → ℝ) (M R : ℕ) (σ : NNReal) : ℝ :=
  if h : (gridPopTree q d M R).Nonempty then
    max ((gridPopTree q d M R).sup' h fun p ↦ gridNodeTrackingConst q d M R σ p.1 p.2)
      (gridRetestLocConst q d M R σ)
  else gridRetestLocConst q d M R σ

/-- Definitional unfolding lemma for `gridTrackingStarConst`. -/
theorem gridTrackingStarConst_def {N : ℕ} (q d : Fin N → ℝ) (M R : ℕ) (σ : NNReal) :
    gridTrackingStarConst q d M R σ =
      if h : (gridPopTree q d M R).Nonempty then
        max ((gridPopTree q d M R).sup' h fun p ↦ gridNodeTrackingConst q d M R σ p.1 p.2)
          (gridRetestLocConst q d M R σ)
      else gridRetestLocConst q d M R σ := by rfl

/-- Simultaneous dominance bounds $K_v \le C_\star$ (for all $v \in \mathcal{T}_{M,R}(g)$),
$C^{M,R}_{\mathrm{rt}} \le C_\star$, and $0 \le C_\star$. -/
theorem le_gridTrackingStarConst {N : ℕ} (q d : Fin N → ℝ) (M R : ℕ) (σ : NNReal) :
    (∀ p ∈ gridPopTree q d M R,
      gridNodeTrackingConst q d M R σ p.1 p.2 ≤ gridTrackingStarConst q d M R σ) ∧
      gridRetestLocConst q d M R σ ≤ gridTrackingStarConst q d M R σ ∧
      0 ≤ gridTrackingStarConst q d M R σ := by
  have hrt : gridRetestLocConst q d M R σ ≤ gridTrackingStarConst q d M R σ := by
    rw [gridTrackingStarConst_def]; by_cases h : (gridPopTree q d M R).Nonempty
    · rw [dite_eq_left h]; exact le_max_right _ _
    · rw [dite_eq_right h]
  refine ⟨fun p hp ↦ ?_, hrt, (gridRetestLocConst_nonneg q d M R σ).trans hrt⟩
  rw [gridTrackingStarConst_def, dite_eq_left ⟨p, hp⟩]
  exact (Finset.le_sup' (fun x : ℝ × ℝ ↦ gridNodeTrackingConst q d M R σ x.1 x.2) hp).trans
    (le_max_left _ _)

end GridTrackingConstants

section GridRecursionTracking

private lemma unit_mem_noiseGoodEvent_gc {Ω : Type*} {n : ℕ} {σ : NNReal} {ε : ℕ → Ω → ℝ}
    {ω : Ω} (hω : ω ∈ noiseGoodEvent n σ ε) :
    () ∈ noiseGoodEvent n σ (fun t (_ : Unit) ↦ ε t ω) := by
  rw [noiseGoodEvent_def, Set.mem_inter_iff] at hω ⊢
  simp only [Set.mem_iInter, Set.mem_ofPred_eq] at hω ⊢; exact hω

private lemma exists_nat_rBar_le_mul_gc (A B c : ℝ) (hc : 0 < c) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, 4 ≤ n ∧ A * rBar n + B ≤ c * (n : ℝ) := by
  obtain ⟨M, hM⟩ := exists_nat_ge ((2 * max A 0 + max B 0) / c + 1)
  refine ⟨max 4 (M ^ 4), fun n hn ↦ ⟨(le_max_left _ _).trans hn, ?_⟩⟩
  have hn4 : 4 ≤ n := (le_max_left _ _).trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hrBar : rBar n ≤ 2 * (n : ℝ) ^ (3 / 4 : ℝ) := by
    rw [rBar_def]; refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have hlog : Real.log (n : ℝ) ≤ 4 * (n : ℝ) ^ (1 / 4 : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos (1 / 4 : ℝ))
      rw [Real.log_rpow hn_pos] at h1; linarith
    have h1 := mul_le_mul_of_nonneg_left hlog hn_pos.le
    have h2 : (2 * (n : ℝ) ^ (3 / 4 : ℝ)) ^ 2 = 4 * (n : ℝ) ^ (3 / 2 : ℝ) := by
      rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (3 / 4 : ℝ)) 2, ← Real.rpow_mul hn_pos.le]
      norm_num
    have hpow : (n : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) = (n : ℝ) ^ (5 / 4 : ℝ) := by
      rw [show (n : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) by
        rw [Real.rpow_one], ← Real.rpow_add hn_pos]; norm_num
    have hle := Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num : (5 / 4 : ℝ) ≤ 3 / 2)
    linarith [show (n : ℝ) * (4 * (n : ℝ) ^ (1 / 4 : ℝ)) =
      4 * ((n : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ)) by ring]
  have hq : (M : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
    refine le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (by positivity) ?_
    rw [← Real.rpow_natCast ((n : ℝ) ^ (1 / 4 : ℝ)) 4, ← Real.rpow_mul hn_pos.le]; norm_num
    exact_mod_cast (le_max_right 4 (M ^ 4)).trans hn
  have hc_bound : 2 * max A 0 + max B 0 ≤ c * (n : ℝ) ^ (1 / 4 : ℝ) := by
    linarith [(div_le_iff₀ hc).mp
      (show (2 * max A 0 + max B 0) / c ≤ (n : ℝ) ^ (1 / 4 : ℝ) by linarith)]
  have hA := (mul_le_mul_of_nonneg_right (le_max_left A 0) (rBar_nonneg n)).trans
    (mul_le_mul_of_nonneg_left hrBar (le_max_right A 0))
  have hB : B ≤ max B 0 * (n : ℝ) ^ (3 / 4 : ℝ) :=
    (le_max_left B 0).trans (le_mul_of_one_le_right (le_max_right B 0)
      (Real.one_le_rpow hn1 (by norm_num)))
  have hmul : (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (3 / 4 : ℝ) = (n : ℝ) := by
    rw [← Real.rpow_add hn_pos]; norm_num
  calc A * rBar n + B ≤ (2 * max A 0 + max B 0) * (n : ℝ) ^ (3 / 4 : ℝ) := by linarith
    _ ≤ (c * (n : ℝ) ^ (1 / 4 : ℝ)) * (n : ℝ) ^ (3 / 4 : ℝ) :=
        mul_le_mul_of_nonneg_right hc_bound (by positivity)
    _ = c * (n : ℝ) := by rw [mul_assoc, hmul]

private lemma exists_nat_sqrt_log_lt_sqrt_gc (C ε : ℝ) (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, C * Real.sqrt (Real.log (n : ℝ)) < ε * Real.sqrt (n : ℝ) := by
  obtain ⟨n₀, hn₀⟩ := exists_nat_rBar_le_mul_gc (max C 0) 0 (ε / 2) (by positivity)
  refine ⟨max n₀ 4, fun n hn ↦ ?_⟩
  have hn4 : 4 ≤ n := (le_max_right _ _).trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hbound := (hn₀ n ((le_max_left _ _).trans hn)).2
  rw [add_zero, rBar_def, Real.sqrt_mul hn_pos.le] at hbound
  have hC := mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.sqrt_nonneg (Real.log (n : ℝ)))
  have hsn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hmul : max C 0 * Real.sqrt (Real.log (n : ℝ)) * Real.sqrt (n : ℝ) ≤
      (ε / 2) * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by
    rw [Real.mul_self_sqrt hn_pos.le]; linarith
  nlinarith [mul_pos (half_pos hε) hsn]

private lemma image_max'_eq_of_strictMono_gc {N : ℕ} {q : Fin N → ℝ} (hq : StrictMono q)
    {U : Finset (Fin N)} (hU : U.Nonempty) (hUi : (U.image q).Nonempty) :
    (U.image q).max' hUi = q (U.max' hU) :=
  le_antisymm (Finset.max'_le _ _ _ fun _ hy ↦ by
      obtain ⟨_, hj, rfl⟩ := Finset.mem_image.mp hy; exact hq.monotone (Finset.le_max' U _ hj))
    (Finset.le_max' _ _ (Finset.mem_image_of_mem q (Finset.max'_mem U hU)))

private lemma image_min'_eq_of_strictMono_gc {N : ℕ} {q : Fin N → ℝ} (hq : StrictMono q)
    {U : Finset (Fin N)} (hU : U.Nonempty) (hUi : (U.image q).Nonempty) :
    (U.image q).min' hUi = q (U.min' hU) :=
  le_antisymm (Finset.min'_le _ _ (Finset.mem_image_of_mem q (Finset.min'_mem U hU)))
    (Finset.le_min' _ _ _ fun _ hy ↦ by
      obtain ⟨_, hj, rfl⟩ := Finset.mem_image.mp hy; exact hq.monotone (Finset.min'_le U _ hj))

private lemma abs_est_sub_mul_q_le_gc {N n : ℕ} {q : Fin N → ℝ} {Cstar : ℝ}
    (hq01 : ∀ j, q j ∈ Set.Ioo 0 1) (hr1 : (1 : ℝ) ≤ rBar n) {m : ℕ} {j : Fin N}
    (hm : |(m : ℝ) - (triangularKink q n j : ℝ)| ≤ Cstar * rBar n) :
    |(m : ℝ) - (n : ℝ) * q j| ≤ (Cstar + 1) * rBar n := by
  have hle : (triangularKink q n j : ℝ) ≤ q j * (n : ℝ) := by
    rw [triangularKink_def]; exact Nat.floor_le (mul_nonneg (hq01 j).1.le (Nat.cast_nonneg n))
  have hgt : q j * (n : ℝ) - 1 < (triangularKink q n j : ℝ) := by
    rw [triangularKink_def]; exact Nat.sub_one_lt_floor (q j * (n : ℝ))
  have hfl : |(triangularKink q n j : ℝ) - (n : ℝ) * q j| ≤ 1 := by
    rw [mul_comm]; exact abs_le.mpr ⟨by linarith, by linarith⟩
  have htri := abs_add_le ((m : ℝ) - (triangularKink q n j : ℝ))
    ((triangularKink q n j : ℝ) - (n : ℝ) * q j)
  rw [sub_add_sub_cancel] at htri
  linarith [show (Cstar + 1) * rBar n = Cstar * rBar n + rBar n by ring]

private lemma retest_window_tracks_grid {N n M : ℕ} {q d : Fin N → ℝ} {Kv Cstar α β : ℝ}
    {s e : ℕ} {L Rset : Finset ℕ}
    (hq : StrictMono q) (hq01 : ∀ j, q j ∈ Set.Ioo 0 1)
    (hn4 : 4 ≤ n) (hKv_le : Kv ≤ Cstar) (htr : TracksWindow n Kv α β s e)
    (ihL : ∃ hcardL : L.card = (popLiveKinks q α (pooledArgmax q d M α β)).card,
      ∀ i : Fin (popLiveKinks q α (pooledArgmax q d M α β)).card,
        |(L.orderEmbOfFin hcardL i : ℝ) -
          (triangularKink q n
            ((popLiveKinks q α (pooledArgmax q d M α β)).orderEmbOfFin rfl i) : ℝ)| ≤
          Cstar * rBar n)
    (ihR : ∃ hcardR : Rset.card = (popLiveKinks q (pooledArgmax q d M α β) β).card,
      ∀ i : Fin (popLiveKinks q (pooledArgmax q d M α β) β).card,
        |(Rset.orderEmbOfFin hcardR i : ℝ) -
          (triangularKink q n
            ((popLiveKinks q (pooledArgmax q d M α β) β).orderEmbOfFin rfl i) : ℝ)| ≤
          Cstar * rBar n) :
    TracksWindow n (Cstar + 1) (gridPopRetestLeft q d M α β) (gridPopRetestRight q d M α β)
      (if hL : L.Nonempty then L.max' hL else s)
      (if hR : Rset.Nonempty then Rset.min' hR else e) := by
  have hr1 : (1 : ℝ) ≤ rBar n :=
    (Real.one_le_sqrt.mpr (by exact_mod_cast (by omega : 1 ≤ n))).trans (sqrt_le_rBar (by omega))
  have hKv_c1 : Kv ≤ Cstar + 1 := by linarith
  have htr_u := (TracksWindow_def n Kv α β s e).mp htr
  set VL := popLiveKinks q α (pooledArgmax q d M α β)
  set VR := popLiveKinks q (pooledArgmax q d M α β) β
  obtain ⟨hcardL, hlocL⟩ := ihL; obtain ⟨hcardR, hlocR⟩ := ihR
  rw [TracksWindow_def]
  have hleft : |((if hL : L.Nonempty then L.max' hL else s : ℕ) : ℝ) -
        (n : ℝ) * gridPopRetestLeft q d M α β| ≤ (Cstar + 1) * rBar n ∧
      (gridPopRetestLeft q d M α β = 0 → (if hL : L.Nonempty then L.max' hL else s) = 0) := by
    by_cases hL : L.Nonempty
    · have hVL : VL.Nonempty := Finset.card_pos.mp (hcardL ▸ Finset.card_pos.mpr hL)
      have hVLi : (VL.image q).Nonempty := hVL.image q
      rw [dite_eq_left hL, gridPopRetestLeft_def, dite_eq_left hVLi,
        image_max'_eq_of_strictMono_gc hq hVL hVLi]
      exact ⟨abs_est_sub_mul_q_le_gc hq01 hr1
        (min'_max'_of_orderEmbOfFin_localized hcardL hlocL hL hVL).2,
        fun h0 ↦ absurd h0 (hq01 (VL.max' hVL)).1.ne'⟩
    · have hVL_e : VL = ∅ :=
        Finset.card_eq_zero.mp (hcardL.symm.trans (Finset.not_nonempty_iff_eq_empty.mp hL ▸ rfl))
      have hVLi : ¬ (VL.image q).Nonempty := by rw [hVL_e]; simp
      rw [dite_eq_right hL, gridPopRetestLeft_def, dite_eq_right hVLi]
      exact ⟨htr_u.1.trans (mul_le_mul_of_nonneg_right hKv_c1 (rBar_nonneg n)), htr_u.2.2.1⟩
  have hright : |((if hR : Rset.Nonempty then Rset.min' hR else e : ℕ) : ℝ) -
        (n : ℝ) * gridPopRetestRight q d M α β| ≤ (Cstar + 1) * rBar n ∧
      (gridPopRetestRight q d M α β = 1 →
        (if hR : Rset.Nonempty then Rset.min' hR else e) = n) := by
    by_cases hR : Rset.Nonempty
    · have hVR : VR.Nonempty := Finset.card_pos.mp (hcardR ▸ Finset.card_pos.mpr hR)
      have hVRi : (VR.image q).Nonempty := hVR.image q
      rw [dite_eq_left hR, gridPopRetestRight_def, dite_eq_left hVRi,
        image_min'_eq_of_strictMono_gc hq hVR hVRi]
      exact ⟨abs_est_sub_mul_q_le_gc hq01 hr1
        (min'_max'_of_orderEmbOfFin_localized hcardR hlocR hR hVR).1,
        fun h1 ↦ absurd h1 (hq01 (VR.min' hVR)).2.ne⟩
    · have hVR_e : VR = ∅ :=
        Finset.card_eq_zero.mp (hcardR.symm.trans (Finset.not_nonempty_iff_eq_empty.mp hR ▸ rfl))
      have hVRi : ¬ (VR.image q).Nonempty := by rw [hVR_e]; simp
      rw [dite_eq_right hR, gridPopRetestRight_def, dite_eq_right hVRi]
      exact ⟨htr_u.2.1.trans (mul_le_mul_of_nonneg_right hKv_c1 (rBar_nonneg n)), htr_u.2.2.2⟩
  exact ⟨hleft.1, hright.1, hleft.2, hright.2⟩

private lemma plCandidateSet_ioo : ∀ u v b, b ∈ plCandidateSet u v → u < b ∧ b < v :=
  fun u v _ hb ↦ Finset.mem_Ioo.mp (plCandidateSet_subset_Ioo u v hb)

private lemma gridSearch_exists_some (C : ℕ → ℕ → ℕ → ℝ) (M s e : ℕ)
    (hne : (gridCandidateSet plCandidateSet M s e).Nonempty) :
    ∃ bHat : ℕ, gridSearch plCandidateSet C M s e =
        some (bHat, gridContrast plCandidateSet C M s e bHat) ∧
      bHat ∈ gridCandidateSet plCandidateSet M s e ∧
      ∀ b ∈ gridCandidateSet plCandidateSet M s e,
        gridContrast plCandidateSet C M s e b ≤ gridContrast plCandidateSet C M s e bHat := by
  by_cases hnone : gridSearch plCandidateSet C M s e = none
  · exact absurd ((gridSearch_eq_none_iff plCandidateSet C M s e).mp hnone)
      (Finset.nonempty_iff_ne_empty.mp hne)
  · obtain ⟨⟨bHat, W⟩, hgs⟩ := Option.ne_none_iff_exists'.mp hnone
    obtain ⟨hmem, rfl⟩ := gridSearch_some_mem plCandidateSet C M s e bHat W hgs
    exact ⟨bHat, hgs, hmem, le_of_gridSearch_some plCandidateSet C M s e bHat _ hgs⟩

private lemma labsGrid_of_empty_children (C : ℕ → ℕ → ℕ → ℝ) (s e : ℕ) (lam : ℝ) (M R : ℕ)
    {bHat : ℕ}
    (hgs : gridSearch plCandidateSet C M s e =
      some (bHat, gridContrast plCandidateSet C M s e bHat))
    (hgt : gridContrast plCandidateSet C M s e bHat > lam)
    (hL : labsGrid plCandidateSet C s bHat lam M R = ∅)
    (hR : labsGrid plCandidateSet C bHat e lam M R = ∅) :
    labsGrid plCandidateSet C s e lam M R = {bHat} := by
  rw [labsGrid_eq plCandidateSet C plCandidateSet_ioo, hgs]
  dsimp only; rw [ite_eq_left hgt, hL, hR]
  rw [ite_eq_right (by simp), Finset.empty_union, Finset.union_empty]

private lemma labsGrid_retest_accept (C : ℕ → ℕ → ℕ → ℝ) (s e : ℕ) (lam : ℝ) (M R : ℕ)
    {bHat s' e' bHat' : ℕ}
    (hgs : gridSearch plCandidateSet C M s e =
      some (bHat, gridContrast plCandidateSet C M s e bHat))
    (hgt : gridContrast plCandidateSet C M s e bHat > lam)
    (hLR : (labsGrid plCandidateSet C s bHat lam M R).Nonempty ∨
      (labsGrid plCandidateSet C bHat e lam M R).Nonempty)
    (hs' : s' = if hL : (labsGrid plCandidateSet C s bHat lam M R).Nonempty
      then (labsGrid plCandidateSet C s bHat lam M R).max' hL else s)
    (he' : e' = if hR : (labsGrid plCandidateSet C bHat e lam M R).Nonempty
      then (labsGrid plCandidateSet C bHat e lam M R).min' hR else e)
    (hgs' : gridSearch plCandidateSet C R s' e' =
      some (bHat', gridContrast plCandidateSet C R s' e' bHat'))
    (hgt' : gridContrast plCandidateSet C R s' e' bHat' > lam) :
    labsGrid plCandidateSet C s e lam M R =
      labsGrid plCandidateSet C s bHat lam M R ∪ {bHat'} ∪
        labsGrid plCandidateSet C bHat e lam M R := by
  rw [labsGrid_eq plCandidateSet C plCandidateSet_ioo, hgs]
  dsimp only; rw [ite_eq_left hgt, ite_eq_left hLR, ← hs', ← he', hgs']
  dsimp only; rw [ite_eq_left hgt']

private lemma labsGrid_retest_reject (C : ℕ → ℕ → ℕ → ℝ) (s e : ℕ) (lam : ℝ) (M R : ℕ)
    {bHat s' e' : ℕ}
    (hgs : gridSearch plCandidateSet C M s e =
      some (bHat, gridContrast plCandidateSet C M s e bHat))
    (hgt : gridContrast plCandidateSet C M s e bHat > lam)
    (hLR : (labsGrid plCandidateSet C s bHat lam M R).Nonempty ∨
      (labsGrid plCandidateSet C bHat e lam M R).Nonempty)
    (hs' : s' = if hL : (labsGrid plCandidateSet C s bHat lam M R).Nonempty
      then (labsGrid plCandidateSet C s bHat lam M R).max' hL else s)
    (he' : e' = if hR : (labsGrid plCandidateSet C bHat e lam M R).Nonempty
      then (labsGrid plCandidateSet C bHat e lam M R).min' hR else e)
    (hle' : ∀ b' W', gridSearch plCandidateSet C R s' e' = some (b', W') → W' ≤ lam) :
    labsGrid plCandidateSet C s e lam M R =
      labsGrid plCandidateSet C s bHat lam M R ∪ labsGrid plCandidateSet C bHat e lam M R := by
  rw [labsGrid_eq plCandidateSet C plCandidateSet_ioo, hgs]
  dsimp only; rw [ite_eq_left hgt, ite_eq_left hLR, ← hs', ← he']
  rcases hgs' : gridSearch plCandidateSet C R s' e' with _ | ⟨b', W'⟩
  · rfl
  · exact ite_eq_right (not_lt.mpr (hle' b' W' hgs'))

private def MaxGridContrastDetLoc {N : ℕ} (q d : Fin N → ℝ) (M R n : ℕ) (σ : NNReal)
    (G s e : ℕ) (P : ℕ → Prop) : Prop :=
  ∀ {z f : ℕ → ℝ} {θ₁ θ₂ : Fin (N + 1) → ℝ},
    () ∈ noiseGoodEvent n σ (fun t (_ : Unit) ↦ z t) →
    IsContinuousPiecewiseLinear f n N (triangularKink q n) θ₁ θ₂ →
    (∀ j, θ₂ j.succ - θ₂ j.castSucc = d j / (n : ℝ)) →
    ∀ bHat ∈ gridCandidateSet plCandidateSet G s e,
      (∀ b ∈ gridCandidateSet plCandidateSet G s e,
        gridContrast plCandidateSet (linContrast (fun t ↦ f t + z t)) G s e b ≤
          gridContrast plCandidateSet (linContrast (fun t ↦ f t + z t)) G s e bHat) →
      (3 / 4) * gridLambdaDet q d M R * Real.sqrt (n : ℝ) ≤
          gridContrast plCandidateSet (linContrast (fun t ↦ f t + z t)) G s e bHat ∧ P bHat

private lemma exists_grid_node_step_n0 {N : ℕ} {q d : Fin N → ℝ} {M R : ℕ} {σ : NNReal}
    (hN : 0 < N) (hM : 2 ≤ M) (hR : 2 ≤ R) (hterm : GridPopTerminates q d M R)
    (hnondeg : GridPopNonDegenerate q d M R) (hq : StrictMono q) (hq01 : ∀ j, q j ∈ Set.Ioo 0 1)
    (hd : ∀ j, d j ≠ 0) (hσ : 0 < (σ : ℝ)) {α β : ℝ}
    (hmem : (α, β) ∈ gridPopTree q d M R) :
    ∃ n_p : ℕ, ∀ n ≥ n_p,
      (popLiveKinks q α β = ∅ →
        ∀ s e : ℕ, TracksWindow n (gridNodeTrackingConst q d M R σ α β) α β s e →
          e ≤ n ∧ ∀ j, (edgeDist s e (triangularKink q n j) : ℝ) ≤
            (gridTrackingStarConst q d M R σ + 1) * rBar n + 2) ∧
      ((popLiveKinks q α β).Nonempty →
        (∀ s e : ℕ, TracksWindow n (gridNodeTrackingConst q d M R σ α β) α β s e →
          s < e ∧ e ≤ n ∧ (gridCandidateSet plCandidateSet M s e).Nonempty ∧
          MaxGridContrastDetLoc q d M R n σ M s e (fun bHat ↦
            |(bHat : ℝ) - (n : ℝ) * pooledArgmax q d M α β| ≤
                (gridNodeLocConst q d M R σ α β + gridTreeTransferZero q d M R +
                  gridTreeTransferLip q d M R * gridNodeTrackingConst q d M R σ α β) * rBar n ∧
              ∀ jstar : Fin N, popLiveKinks q α β = {jstar} →
                |(bHat : ℝ) - (triangularKink q n jstar : ℝ)| ≤
                  gridRetestLocConst q d M R σ * rBar n)) ∧
        (∀ s' e' : ℕ, TracksWindow n (gridTrackingStarConst q d M R σ + 1)
            (gridPopRetestLeft q d M α β) (gridPopRetestRight q d M α β) s' e' →
          (popLiveKinks q (gridPopRetestLeft q d M α β) (gridPopRetestRight q d M α β) = ∅ →
            e' ≤ n ∧ ∀ j, (edgeDist s' e' (triangularKink q n j) : ℝ) ≤
              (gridTrackingStarConst q d M R σ + 1) * rBar n + 2) ∧
          ((((popLiveKinks q α (pooledArgmax q d M α β)).image q).Nonempty ∨
              ((popLiveKinks q (pooledArgmax q d M α β) β).image q).Nonempty) →
            ∀ jstar ∈ popLiveKinks q α β, q jstar = pooledArgmax q d M α β →
              (gridCandidateSet plCandidateSet R s' e').Nonempty ∧
              MaxGridContrastDetLoc q d M R n σ R s' e' (fun bHat' ↦
                |(bHat' : ℝ) - (triangularKink q n jstar : ℝ)| ≤
                  gridRetestLocConst q d M R σ * rBar n)))) := by
  classical
  obtain ⟨hα0, hαβ, hβ1⟩ := gridPopTree_bounds hM hterm hq hd (α, β) hmem
  have hγ0_mem := rescaledGridPoint_mem_gridPopPoints_of_node (R := R) hmem ⟨0, by omega⟩
  have hγ1_mem := rescaledGridPoint_mem_gridPopPoints_of_node (R := R) hmem ⟨M - 1, by omega⟩
  rw [rescaledGridPoint_zero α β (by omega)] at hγ0_mem
  rw [rescaledGridPoint_last α β hM] at hγ1_mem
  obtain ⟨hInt, hExt⟩ := gridKappa_sep_of_mem_gridPopPoints hγ0_mem hγ1_mem
  have hκ := gridKappa_pos (q := q) (d := d) (M := M) (R := R) hq hq01
  have hKv_nn := gridNodeTrackingConst_nonneg q d M R σ α β
  have hKv_le := (le_gridTrackingStarConst q d M R σ).1 (α, β) hmem
  have hCstar_nn := (le_gridTrackingStarConst q d M R σ).2.2
  obtain ⟨n_rt_node, hn_rt_node⟩ :=
    tracksWindow_right_le (Cstar := gridNodeTrackingConst q d M R σ α β) (α := α) hβ1
  obtain ⟨n_trk_node, hn_trk_node⟩ := tracking_separates_kinks q d hαβ hκ (dMin_le_abs d)
    (abs_le_dMax d) hKv_nn hα0 hβ1 hInt hExt
  by_cases hV : (popLiveKinks q α β).Nonempty
  · obtain ⟨n_prop, hn_prop⟩ := grid_detection_and_localization hN hM hterm hnondeg hq hq01 hd hσ
      hmem hV hKv_nn
    obtain ⟨⟨hα'0, hα'β', hβ'1⟩, hInt_rt, hExt_rt⟩ :=
      gridKappa_sep_retest hM hR hterm hq hd hmem hV
    set α' := gridPopRetestLeft q d M α β; set β' := gridPopRetestRight q d M α β
    obtain ⟨n_rt_win, hn_rt_win⟩ :=
      tracksWindow_right_le (Cstar := gridTrackingStarConst q d M R σ + 1) (α := α') hβ'1
    obtain ⟨n_trk_rt, hn_trk_rt⟩ := tracking_separates_kinks q d hα'β' hκ (dMin_le_abs d)
      (abs_le_dMax d) (by linarith : 0 ≤ gridTrackingStarConst q d M R σ + 1) hα'0 hβ'1
      hInt_rt hExt_rt
    have hcaseB_ex : ∃ n_b : ℕ, ∀ n ≥ n_b,
        (((popLiveKinks q α (pooledArgmax q d M α β)).image q).Nonempty ∨
          ((popLiveKinks q (pooledArgmax q d M α β) β).image q).Nonempty) →
        ∀ jstar ∈ popLiveKinks q α β, q jstar = pooledArgmax q d M α β →
        ∀ s' e' : ℕ, TracksWindow n (gridTrackingStarConst q d M R σ + 1) α' β' s' e' →
          (gridCandidateSet plCandidateSet R s' e').Nonempty ∧
          MaxGridContrastDetLoc q d M R n σ R s' e' (fun bHat' ↦
            |(bHat' : ℝ) - (triangularKink q n jstar : ℝ)| ≤
              gridRetestLocConst q d M R σ * rBar n) := by
      by_cases hcb : (((popLiveKinks q α (pooledArgmax q d M α β)).image q).Nonempty ∨
          ((popLiveKinks q (pooledArgmax q d M α β) β).image q).Nonempty) ∧
          ∃ jstar ∈ popLiveKinks q α β, q jstar = pooledArgmax q d M α β
      · obtain ⟨hLR_i, j₀, hj₀, hqj₀⟩ := hcb
        have hLR_k : (popLiveKinks q α (pooledArgmax q d M α β)).Nonempty ∨
            (popLiveKinks q (pooledArgmax q d M α β) β).Nonempty := by
          rcases hLR_i with ⟨x, hx⟩ | ⟨x, hx⟩
          · obtain ⟨j, hj, _⟩ := Finset.mem_image.mp hx; exact Or.inl ⟨j, hj⟩
          · obtain ⟨j, hj, _⟩ := Finset.mem_image.mp hx; exact Or.inr ⟨j, hj⟩
        have hw_all : (α', β') ∈ gridPopAllRetestWindows q d M R :=
          mem_gridPopAllRetestWindows.mpr ⟨(α, β), hmem, hV, hLR_k, rfl⟩
        have hretest := gridPopRetest_liveKinks_iff (q := q) (d := d) (M := M)
          (pooledArgmax_mem hM hαβ hq hd hV).1
        have hw_rt : (α', β') ∈ gridPopRetestWindows q d M R :=
          mem_gridPopRetestWindows.mpr ⟨hw_all, ⟨j₀, (hretest.2.2 j₀).mpr hqj₀⟩⟩
        obtain ⟨n_b, hn_b⟩ := grid_retest_localization hN hM hR hterm hq hq01 hd hσ hw_rt
          (K := gridTrackingStarConst q d M R σ + 1) (by linarith)
        refine ⟨n_b, fun n hn _ jstar _ hqjstar s' e' htr' ↦ ?_⟩
        obtain ⟨_, _, hcand', hdet'⟩ := hn_b n hn s' e' htr'
        refine ⟨hcand', fun {z f θ₁ θ₂} hz hf hd_eq bHat' hbHat' hmax' ↦ ?_⟩
        obtain ⟨h34', hloc'⟩ := hdet' hz hf hd_eq bHat' hbHat' hmax'
        have hsing_rt : popLiveKinks q α' β' = {jstar} := by
          ext j; rw [hretest.2.2 j, Finset.mem_singleton, ← hqjstar]; exact hq.injective.eq_iff
        exact ⟨h34', hloc' jstar hsing_rt⟩
      · exact ⟨0, fun _ _ hLR_i jstar hjstar hqjstar ↦
          absurd ⟨hLR_i, jstar, hjstar, hqjstar⟩ hcb⟩
    obtain ⟨n_caseB, hn_caseB⟩ := hcaseB_ex
    refine ⟨max (max n_rt_node n_trk_node) (max (max n_prop n_rt_win) (max n_trk_rt n_caseB)),
      fun n hn ↦ ?_⟩
    have hml := (le_max_left _ _).trans hn; have hmr := (le_max_right _ _).trans hn
    refine ⟨fun hV0 ↦ absurd hV0 (Finset.nonempty_iff_ne_empty.mp hV), fun _ ↦ ⟨?_, ?_⟩⟩
    · intro s e htr
      have hp_res := hn_prop n ((le_max_left _ _).trans ((le_max_left _ _).trans hmr)) s e htr
      exact ⟨hp_res.1, hp_res.2.1, hp_res.2.2.1,
        fun {z f θ₁ θ₂} hz hf hd_eq bHat hbHat hmax ↦ hp_res.2.2.2 hz hf hd_eq bHat hbHat hmax⟩
    · intro s' e' htr'
      refine ⟨fun hV_rt_empty ↦ ?_, fun hLR_i jstar hjstar hqjstar ↦
        hn_caseB n ((le_max_right _ _).trans ((le_max_right _ _).trans hmr))
          hLR_i jstar hjstar hqjstar s' e' htr'⟩
      exact ⟨hn_rt_win n ((le_max_right _ _).trans ((le_max_left _ _).trans hmr)) s' e' htr',
        fun j ↦ (hn_trk_rt n ((le_max_left _ _).trans ((le_max_right _ _).trans hmr))
          s' e' htr').2.2.2.1 j (by rw [hV_rt_empty]; simp)⟩
  · refine ⟨max n_rt_node n_trk_node,
      fun n hn ↦ ⟨fun hV0 s e htr ↦ ?_, fun hVne ↦ absurd hVne hV⟩⟩
    refine ⟨hn_rt_node n ((le_max_left _ _).trans hn) s e htr, fun j ↦ ?_⟩
    have h1 := (hn_trk_node n ((le_max_right _ _).trans hn) s e htr).2.2.2.1 j (by rw [hV0]; simp)
    have h2 : gridNodeTrackingConst q d M R σ α β * rBar n ≤
        (gridTrackingStarConst q d M R σ + 1) * rBar n :=
      mul_le_mul_of_nonneg_right (by linarith [hKv_le]) (rBar_nonneg n)
    linarith

/-- Proposition S4.1 (`prop:gtrack`): Node-level recursion tracking on the uniform noise event
$E_n$, uniformly across all thresholds $\lambda \in [(1 + \eta)\sigma\sqrt{8\log n},
\varsigma n^{1/2}]$ for fixed $\eta > 0$ and $0 < \varsigma < \frac{1}{2}
\Lambda^{M,R}_{\mathrm{det}}$: at every node $(\alpha, \beta) \in \mathcal{T}_{M,R}(g)$ and
every window $(s, e]$ tracking it at scale $K_v$, `labsGrid` returns $|V(\alpha, \beta)|$
change-points localized within $C_\star \bar r_n$ of the ordered live kinks. -/
theorem labsGrid_tracks_recursion_uniform {N M R : ℕ} {q d : Fin N → ℝ} {σ : NNReal} {η ς : ℝ}
    (hN : 0 < N) (hM : 2 ≤ M) (hR : 2 ≤ R) (hterm : GridPopTerminates q d M R)
    (hnondeg : GridPopNonDegenerate q d M R) (hq : StrictMono q) (hq01 : ∀ j, q j ∈ Set.Ioo 0 1)
    (hd : ∀ j, d j ≠ 0) (hσ : 0 < (σ : ℝ)) (hη : 0 < η) (hς0 : 0 < ς)
    (hς : ς < (1 / 2) * gridLambdaDet q d M R) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ {Ω : Type*} {ε : ℕ → Ω → ℝ} {ω : Ω} {f : ℕ → ℝ}
      {θ₁ θ₂ : Fin (N + 1) → ℝ}, ω ∈ noiseGoodEvent n σ ε →
      IsContinuousPiecewiseLinear f n N (triangularKink q n) θ₁ θ₂ →
      (∀ j, θ₂ j.succ - θ₂ j.castSucc = d j / (n : ℝ)) →
      ∀ lam : ℝ, (1 + η) * (σ : ℝ) * Real.sqrt (8 * Real.log (n : ℝ)) ≤ lam →
      lam ≤ ς * Real.sqrt (n : ℝ) → ∀ α β : ℝ, (α, β) ∈ gridPopTree q d M R →
      ∀ s e : ℕ, TracksWindow n (gridNodeTrackingConst q d M R σ α β) α β s e →
        let T_hat := labsGrid plCandidateSet (linContrast (fun t ↦ f t + ε t ω)) s e lam M R
        ∃ hcard : T_hat.card = (popLiveKinks q α β).card, ∀ i : Fin (popLiveKinks q α β).card,
          |(T_hat.orderEmbOfFin hcard i : ℝ) -
            (triangularKink q n ((popLiveKinks q α β).orderEmbOfFin rfl i) : ℝ)| ≤
            gridTrackingStarConst q d M R σ * rBar n := by
  classical
  set Cstar := gridTrackingStarConst q d M R σ
  obtain ⟨hKv_le_all, hrt_le, hCstar_nn⟩ := le_gridTrackingStarConst q d M R σ
  have hnode_all : ∀ p : {p // p ∈ gridPopTree q d M R}, _ :=
    fun p ↦ exists_grid_node_step_n0 hN hM hR hterm hnondeg hq hq01 hd hσ p.2
  choose f_node hf_node using hnode_all
  let n_tree : ℕ := (gridPopTree q d M R).attach.sup f_node
  obtain ⟨n_sep, hn_sep⟩ := exists_nat_rBar_le_mul_gc (2 * Cstar) 2 (deltaMin q)
    (deltaMin_pos hq hq01)
  obtain ⟨n_nodet, hn_nodet⟩ := grid_no_detection d (dBar := dMax d) (Cstar := Cstar + 1)
    (σ := σ) (abs_le_dMax d) (by linarith) hη hσ
  refine ⟨max (max n_tree n_sep) n_nodet,
    fun n hn {Ω ε ω f θ₁ θ₂} hω hf hd_eq lam hlam_lo hlam_hi ↦ ?_⟩
  have hz : () ∈ noiseGoodEvent n σ (fun t (_ : Unit) ↦ ε t ω) := unit_mem_noiseGoodEvent_gc hω
  have hn_tree_le : n_tree ≤ n := ((le_max_left _ _).trans (le_max_left _ _)).trans hn
  have hn_nodet_le : n_nodet ≤ n := (le_max_right _ _).trans hn
  obtain ⟨hn4, hsep_raw⟩ := hn_sep n (((le_max_right _ _).trans (le_max_left _ _)).trans hn)
  have hsep : 2 * Cstar * rBar n + 1 < deltaMin q * (n : ℝ) := by linarith
  have hsn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < n))
  have hlam_lt_34 : lam < (3 / 4) * gridLambdaDet q d M R * Real.sqrt (n : ℝ) :=
    hlam_hi.trans_lt (mul_lt_mul_of_pos_right (by linarith [hς0, hς]) hsn_pos)
  refine gridPopTree_induction hterm
    (fun α β ↦ ∀ s e : ℕ, TracksWindow n (gridNodeTrackingConst q d M R σ α β) α β s e →
      let T_hat := labsGrid plCandidateSet (linContrast (fun t ↦ f t + ε t ω)) s e lam M R
      ∃ hcard : T_hat.card = (popLiveKinks q α β).card, ∀ i : Fin (popLiveKinks q α β).card,
        |(T_hat.orderEmbOfFin hcard i : ℝ) -
          (triangularKink q n ((popLiveKinks q α β).orderEmbOfFin rfl i) : ℝ)| ≤
          Cstar * rBar n)
    (fun α β hmem hV0 s e htr ↦ ?_) (fun α β hmem hV ihL ihR s e htr ↦ ?_)
  · have hnp : f_node ⟨(α, β), hmem⟩ ≤ n :=
      (Finset.le_sup (f := f_node) (Finset.mem_attach _ ⟨(α, β), hmem⟩)).trans hn_tree_le
    obtain ⟨he_le, hedge⟩ := (hf_node ⟨(α, β), hmem⟩ n hnp).1 hV0 s e htr
    have h_empty := (hn_nodet n hn_nodet_le hz hf hd_eq M R s e he_le hedge lam hlam_lo).2
    dsimp only; have h0 : (popLiveKinks q α β).card = 0 := by simp [hV0]
    have hT0 : (labsGrid plCandidateSet (linContrast (fun t ↦ f t + ε t ω))
        s e lam M R).card = 0 := by
      change (labsGrid plCandidateSet
        (linContrast (fun t ↦ f t + (fun t (_ : Unit) ↦ ε t ω) t ())) s e lam M R).card = 0
      simp [h_empty]
    exact ⟨hT0.trans h0.symm, fun i ↦ absurd i.2 (by omega)⟩
  · have hnp : f_node ⟨(α, β), hmem⟩ ≤ n :=
      (Finset.le_sup (f := f_node) (Finset.mem_attach _ ⟨(α, β), hmem⟩)).trans hn_tree_le
    obtain ⟨hprop_step, hrt_step⟩ := (hf_node ⟨(α, β), hmem⟩ n hnp).2 hV
    obtain ⟨_, _, hcand_ne, hprop_max⟩ := hprop_step s e htr
    set C_obs := linContrast (fun t ↦ f t + ε t ω)
    obtain ⟨bHat, hgs, hbHat_mem, hbHat_max⟩ := gridSearch_exists_some C_obs M s e hcand_ne
    obtain ⟨h34, hdist_c, hsing_loc⟩ := hprop_max hz hf hd_eq bHat hbHat_mem hbHat_max
    have hgt : gridContrast plCandidateSet C_obs M s e bHat > lam := hlam_lt_34.trans_le h34
    set c := pooledArgmax q d M α β
    obtain ⟨hα0, hαβ, hβ1⟩ := gridPopTree_bounds hM hterm hq hd (α, β) hmem
    have hc_ioo := (pooledArgmax_mem hM hαβ hq hd hV).1
    obtain ⟨hK_left, hK_right⟩ := gridNodeTrackingConst_children hM hterm hq hd σ hmem hV
    have hdist_K : |(bHat : ℝ) - (n : ℝ) * c| ≤
        max (gridNodeTrackingConst q d M R σ α β)
          (gridNodeLocConst q d M R σ α β + gridTreeTransferZero q d M R +
            gridTreeTransferLip q d M R * gridNodeTrackingConst q d M R σ α β) * rBar n :=
      hdist_c.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (rBar_nonneg n))
    have hdist_le_left :
        |(bHat : ℝ) - (n : ℝ) * c| ≤ gridNodeTrackingConst q d M R σ α c * rBar n :=
      hdist_K.trans (mul_le_mul_of_nonneg_right hK_left (rBar_nonneg n))
    have hdist_le_right :
        |(bHat : ℝ) - (n : ℝ) * c| ≤ gridNodeTrackingConst q d M R σ c β * rBar n :=
      hdist_K.trans (mul_le_mul_of_nonneg_right hK_right (rBar_nonneg n))
    have htr_u := (TracksWindow_def n (gridNodeTrackingConst q d M R σ α β) α β s e).mp htr
    have htr_L : TracksWindow n (gridNodeTrackingConst q d M R σ α c) α c s bHat := by
      rw [TracksWindow_def]
      exact ⟨htr_u.1.trans (mul_le_mul_of_nonneg_right
        ((le_max_left _ _).trans hK_left) (rBar_nonneg n)), hdist_le_left, htr_u.2.2.1,
        fun hc1 ↦ absurd hc1 (hc_ioo.2.trans_le hβ1).ne⟩
    have htr_R : TracksWindow n (gridNodeTrackingConst q d M R σ c β) c β bHat e := by
      rw [TracksWindow_def]
      exact ⟨hdist_le_right, htr_u.2.1.trans (mul_le_mul_of_nonneg_right
        ((le_max_left _ _).trans hK_right) (rBar_nonneg n)),
        fun hc0 ↦ absurd hc0 (hα0.trans_lt hc_ioo.1).ne', htr_u.2.2.2⟩
    have hL_ind := ihL s bHat htr_L; have hR_ind := ihR bHat e htr_R
    set L := labsGrid plCandidateSet C_obs s bHat lam M R
    set Rset := labsGrid plCandidateSet C_obs bHat e lam M R
    set VL := popLiveKinks q α c; set VR := popLiveKinks q c β
    by_cases hLR : L.Nonempty ∨ Rset.Nonempty
    · set s' := if hL : L.Nonempty then L.max' hL else s
      set e' := if hR : Rset.Nonempty then Rset.min' hR else e
      obtain ⟨hrt_caseA, hrt_caseB⟩ := hrt_step s' e'
        (retest_window_tracks_grid hq hq01 hn4 (hKv_le_all (α, β) hmem) htr hL_ind hR_ind)
      by_cases hcaseB : ∃ jstar ∈ popLiveKinks q α β, q jstar = c
      · obtain ⟨jstar, hjstar, hqjstar⟩ := hcaseB
        have hLR_img : (VL.image q).Nonempty ∨ (VR.image q).Nonempty := by
          rcases hLR with hLne | hRne
          · exact Or.inl ((Finset.card_pos.mp (hL_ind.1 ▸ Finset.card_pos.mpr hLne)).image q)
          · exact Or.inr ((Finset.card_pos.mp (hR_ind.1 ▸ Finset.card_pos.mpr hRne)).image q)
        obtain ⟨hne', hrt_det⟩ := hrt_caseB hLR_img jstar hjstar hqjstar
        obtain ⟨bHat', hgs', hbHat'_mem, hbHat'_max⟩ := gridSearch_exists_some C_obs R s' e' hne'
        obtain ⟨h34', hdist'⟩ := hrt_det hz hf hd_eq bHat' hbHat'_mem hbHat'_max
        have hlabs_eq := labsGrid_retest_accept C_obs s e lam M R hgs hgt hLR rfl rfl hgs'
          (hlam_lt_34.trans_le h34')
        have hb'_cstar : |(bHat' : ℝ) - (triangularKink q n jstar : ℝ)| ≤ Cstar * rBar n :=
          hdist'.trans (mul_le_mul_of_nonneg_right hrt_le (rBar_nonneg n))
        have hV_eq : popLiveKinks q α β = (VL ∪ {jstar}) ∪ VR := by
          ext j; simp only [VL, VR, Finset.mem_union, Finset.mem_singleton, mem_popLiveKinks]
          refine ⟨fun ⟨h1, h2⟩ ↦ ?_, ?_⟩
          · rcases lt_trichotomy (q j) c with hlt | heq | hgt_q
            · exact Or.inl (Or.inl ⟨h1, hlt⟩)
            · exact Or.inl (Or.inr (hq.injective (heq.trans hqjstar.symm)))
            · exact Or.inr ⟨hgt_q, h2⟩
          · rintro ((⟨h1, h2⟩ | rfl) | ⟨h1, h2⟩)
            · exact ⟨h1, h2.trans hc_ioo.2⟩
            · exact mem_popLiveKinks.mp hjstar
            · exact ⟨hc_ioo.1.trans h1, h2⟩
        have hord1 : ∀ j₁ ∈ VL, ∀ j₂ ∈ ({jstar} : Finset (Fin N)), j₁ < j₂ :=
          fun j₁ hj₁ j₂ hj₂ ↦ Finset.mem_singleton.mp hj₂ ▸
            hq.lt_iff_lt.mp (hqjstar.symm ▸ (mem_popLiveKinks.mp hj₁).2)
        have hord2 : ∀ j₁ ∈ VL ∪ {jstar}, ∀ j₂ ∈ VR, j₁ < j₂ := fun j₁ hj₁ j₂ hj₂ ↦ by
          have hqj₁_le : q j₁ ≤ c := by
            rcases Finset.mem_union.mp hj₁ with hjL | hjs
            · exact (mem_popLiveKinks.mp hjL).2.le
            · rw [Finset.mem_singleton.mp hjs, hqjstar]
          exact hq.lt_iff_lt.mp (hqj₁_le.trans_lt (mem_popLiveKinks.mp hj₂).1)
        have hu1 := localized_union hq hsep hord1 hL_ind (localized_singleton hb'_cstar)
        dsimp only; rw [hlabs_eq, hV_eq]; exact localized_union hq hsep hord2 hu1 hR_ind
      · have hcaseA : ∀ j ∈ popLiveKinks q α β, q j ≠ c := fun j hj heq ↦ hcaseB ⟨j, hj, heq⟩
        have hrt_empty : popLiveKinks q (gridPopRetestLeft q d M α β)
            (gridPopRetestRight q d M α β) = ∅ := by
          refine Finset.eq_empty_of_forall_notMem fun j hj ↦ ?_
          obtain ⟨_, _, hiff⟩ := gridPopRetest_liveKinks_iff (q := q) (d := d) (M := M) hc_ioo
          have hqc := (hiff j).mp hj
          exact hcaseA j (mem_popLiveKinks.mpr ⟨hqc.symm ▸ hc_ioo.1, hqc.symm ▸ hc_ioo.2⟩) hqc
        obtain ⟨he'_le, hedge'⟩ := hrt_caseA hrt_empty
        have hlt_all' := (hn_nodet n hn_nodet_le hz hf hd_eq R 1 s' e' he'_le hedge' lam
          hlam_lo).1
        have hlabs_eq := labsGrid_retest_reject C_obs s e lam M R hgs hgt hLR rfl rfl
          fun b' W' hgs' ↦ by
            obtain ⟨hb'_mem, rfl⟩ := gridSearch_some_mem plCandidateSet C_obs R s' e' b' W' hgs'
            exact (hlt_all' b' hb'_mem).le
        have hV_eq : popLiveKinks q α β = VL ∪ VR := by
          ext j; simp only [VL, VR, Finset.mem_union, mem_popLiveKinks]
          refine ⟨fun ⟨h1, h2⟩ ↦ ?_, ?_⟩
          · rcases lt_trichotomy (q j) c with hlt | heq | hgt_q
            · exact Or.inl ⟨h1, hlt⟩
            · exact absurd heq (hcaseA j (mem_popLiveKinks.mpr ⟨h1, h2⟩))
            · exact Or.inr ⟨hgt_q, h2⟩
          · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
            · exact ⟨h1, h2.trans hc_ioo.2⟩
            · exact ⟨hc_ioo.1.trans h1, h2⟩
        have hord : ∀ j₁ ∈ VL, ∀ j₂ ∈ VR, j₁ < j₂ := fun j₁ hj₁ j₂ hj₂ ↦
          hq.lt_iff_lt.mp ((mem_popLiveKinks.mp hj₁).2.trans (mem_popLiveKinks.mp hj₂).1)
        dsimp only; rw [hlabs_eq, hV_eq]; exact localized_union hq hsep hord hL_ind hR_ind
    · obtain ⟨hnL, hnR⟩ := not_or.mp hLR
      have hL_empty : L = ∅ := Finset.not_nonempty_iff_eq_empty.mp hnL
      have hR_empty : Rset = ∅ := Finset.not_nonempty_iff_eq_empty.mp hnR
      have hVL_empty : VL = ∅ := Finset.card_eq_zero.mp (hL_ind.1.symm.trans (by simp [hL_empty]))
      have hVR_empty : VR = ∅ := Finset.card_eq_zero.mp (hR_ind.1.symm.trans (by simp [hR_empty]))
      obtain ⟨jstar, hjstar⟩ := hV
      have hV_eq_c : ∀ j ∈ popLiveKinks q α β, q j = c := fun j hj ↦ by
        obtain ⟨h1, h2⟩ := mem_popLiveKinks.mp hj
        rcases lt_trichotomy (q j) c with hlt | heq | hgt_q
        · have hm : j ∈ VL := mem_popLiveKinks.mpr ⟨h1, hlt⟩; rw [hVL_empty] at hm; simp at hm
        · exact heq
        · have hm : j ∈ VR := mem_popLiveKinks.mpr ⟨hgt_q, h2⟩; rw [hVR_empty] at hm; simp at hm
      have hV_sing : popLiveKinks q α β = {jstar} := by
        ext j; rw [Finset.mem_singleton]
        exact ⟨fun hj ↦ hq.injective ((hV_eq_c j hj).trans (hV_eq_c jstar hjstar).symm),
          fun heq ↦ heq ▸ hjstar⟩
      have hlabs_eq := labsGrid_of_empty_children C_obs s e lam M R hgs hgt hL_empty hR_empty
      have hb_cstar : |(bHat : ℝ) - (triangularKink q n jstar : ℝ)| ≤ Cstar * rBar n :=
        (hsing_loc jstar hV_sing).trans (mul_le_mul_of_nonneg_right hrt_le (rBar_nonneg n))
      dsimp only; rw [hlabs_eq, hV_sing]; exact localized_singleton hb_cstar

/-- Fixed-threshold node-level recursion tracking on the uniform noise event $E_n$ for
LABS-Grid with $\lambda_n = \Theta \sigma \sqrt{8 \log n}$ ($\Theta > 1$, independent of $M$
and $R$, `rem:thresholdM`). -/
theorem labsGrid_tracks_recursion {N M R : ℕ} {q d : Fin N → ℝ} {σ : NNReal} {Θ : ℝ}
    (hN : 0 < N) (hM : 2 ≤ M) (hR : 2 ≤ R) (hterm : GridPopTerminates q d M R)
    (hnondeg : GridPopNonDegenerate q d M R) (hq : StrictMono q) (hq01 : ∀ j, q j ∈ Set.Ioo 0 1)
    (hd : ∀ j, d j ≠ 0) (hσ : 0 < (σ : ℝ)) (hΘ : 1 < Θ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ {Ω : Type*} {ε : ℕ → Ω → ℝ} {ω : Ω} {f : ℕ → ℝ}
      {θ₁ θ₂ : Fin (N + 1) → ℝ}, ω ∈ noiseGoodEvent n σ ε →
      IsContinuousPiecewiseLinear f n N (triangularKink q n) θ₁ θ₂ →
      (∀ j, θ₂ j.succ - θ₂ j.castSucc = d j / (n : ℝ)) →
      ∀ α β : ℝ, (α, β) ∈ gridPopTree q d M R →
      ∀ s e : ℕ, TracksWindow n (gridNodeTrackingConst q d M R σ α β) α β s e →
        let T_hat := labsGrid plCandidateSet (linContrast (fun t ↦ f t + ε t ω)) s e
          (labsThreshold Θ σ n) M R
        ∃ hcard : T_hat.card = (popLiveKinks q α β).card, ∀ i : Fin (popLiveKinks q α β).card,
          |(T_hat.orderEmbOfFin hcard i : ℝ) -
            (triangularKink q n ((popLiveKinks q α β).orderEmbOfFin rfl i) : ℝ)| ≤
            gridTrackingStarConst q d M R σ * rBar n := by
  have hΛdet_pos := gridLambdaDet_pos hN hM hterm hq hq01 hd
  set η : ℝ := Θ - 1; set ς : ℝ := (1 / 4) * gridLambdaDet q d M R
  obtain ⟨n₁, hn₁⟩ := labsGrid_tracks_recursion_uniform (η := η) (ς := ς) hN hM hR hterm hnondeg
    hq hq01 hd hσ (by dsimp [η]; linarith) (by positivity) (by dsimp [ς]; linarith)
  obtain ⟨n₂, hn₂⟩ := exists_nat_sqrt_log_lt_sqrt_gc (Θ * (σ : ℝ) * Real.sqrt 8) ς (by positivity)
  refine ⟨max n₁ n₂, fun n hn {Ω ε ω f θ₁ θ₂} hω hf hd_eq α β hmem s e htr ↦ ?_⟩
  have hlo : (1 + η) * (σ : ℝ) * Real.sqrt (8 * Real.log (n : ℝ)) ≤ labsThreshold Θ σ n := by
    rw [labsThreshold_def]; dsimp [η]; linarith
  have hhi : labsThreshold Θ σ n ≤ ς * Real.sqrt (n : ℝ) := by
    rw [labsThreshold_def, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 8), ← mul_assoc]
    exact (hn₂ n ((le_max_right _ _).trans hn)).le
  exact hn₁ n ((le_max_left _ _).trans hn) hω hf hd_eq (labsThreshold Θ σ n) hlo hhi α β hmem s e
    htr

/-- Root-window uniform threshold-band consistency on $E_n$ for LABS-Grid ($N \ge 1$): for all
large $n$, every threshold $\lambda \in [(1 + \eta)\sigma\sqrt{8\log n}, \varsigma n^{1/2}]$
simultaneously recovers all $N$ change-points within $C_\star \bar r_n$. -/
theorem labsGrid_uniform_threshold_band {N M R : ℕ} {q d : Fin N → ℝ} {σ : NNReal} {η ς : ℝ}
    (hN : 0 < N) (hM : 2 ≤ M) (hR : 2 ≤ R) (hterm : GridPopTerminates q d M R)
    (hnondeg : GridPopNonDegenerate q d M R) (hq : StrictMono q) (hq01 : ∀ j, q j ∈ Set.Ioo 0 1)
    (hd : ∀ j, d j ≠ 0) (hσ : 0 < (σ : ℝ)) (hη : 0 < η) (hς0 : 0 < ς)
    (hς : ς < (1 / 2) * gridLambdaDet q d M R) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ {Ω : Type*} {ε : ℕ → Ω → ℝ} {ω : Ω} {f : ℕ → ℝ}
      {θ₁ θ₂ : Fin (N + 1) → ℝ}, ω ∈ noiseGoodEvent n σ ε →
      IsContinuousPiecewiseLinear f n N (triangularKink q n) θ₁ θ₂ →
      (∀ j, θ₂ j.succ - θ₂ j.castSucc = d j / (n : ℝ)) →
      ∀ lam : ℝ, (1 + η) * (σ : ℝ) * Real.sqrt (8 * Real.log (n : ℝ)) ≤ lam →
      lam ≤ ς * Real.sqrt (n : ℝ) →
        let T_hat := labsGrid plCandidateSet (linContrast (fun t ↦ f t + ε t ω)) 0 n lam M R
        ∃ hcard : T_hat.card = N, ∀ j : Fin N,
          |(T_hat.orderEmbOfFin hcard j : ℝ) - (triangularKink q n j : ℝ)| ≤
            gridTrackingStarConst q d M R σ * rBar n := by
  obtain ⟨n₀, hn₀⟩ :=
    labsGrid_tracks_recursion_uniform hN hM hR hterm hnondeg hq hq01 hd hσ hη hς0 hς
  have hV_univ : popLiveKinks q 0 1 = Finset.univ := by
    ext j; simp only [mem_popLiveKinks, Finset.mem_univ, iff_true]; exact hq01 j
  have hV_card : (popLiveKinks q 0 1).card = N := by
    rw [hV_univ, Finset.card_univ, Fintype.card_fin]
  have hV_ord : ∀ j : Fin N,
      (popLiveKinks q 0 1).orderEmbOfFin rfl (Fin.cast hV_card.symm j) = j := fun j ↦ by
    have hcast_eq : (popLiveKinks q 0 1).orderEmbOfFin rfl (Fin.cast hV_card.symm j) =
        (Finset.univ : Finset (Fin N)).orderEmbOfFin (Finset.card_fin N) j := by
      simp [Finset.orderEmbOfFin_apply, hV_univ]
    rw [hcast_eq, orderEmbOfFin_univ_fin N _ j]
  refine ⟨n₀, fun n hn {Ω ε ω f θ₁ θ₂} hω hf hd_eq lam hlo hhi ↦ ?_⟩
  have htr0 : TracksWindow n (gridNodeTrackingConst q d M R σ 0 1) 0 1 0 n := by
    rw [gridNodeTrackingConst_root]; exact TracksWindow_root n
  obtain ⟨hcard₀, hloc₀⟩ :=
    hn₀ n hn hω hf hd_eq lam hlo hhi 0 1 (gridPopTree_mem_root hterm) 0 n htr0
  dsimp only at hcard₀ hloc₀ ⊢; refine ⟨hcard₀.trans hV_card, fun j ↦ ?_⟩
  have hT_eq :
      (labsGrid plCandidateSet (linContrast (fun t ↦ f t + ε t ω)) 0 n lam M R).orderEmbOfFin
          (hcard₀.trans hV_card) j =
        (labsGrid plCandidateSet (linContrast (fun t ↦ f t + ε t ω)) 0 n lam M R).orderEmbOfFin
          hcard₀ (Fin.cast hV_card.symm j) := by simp [Finset.orderEmbOfFin_apply]
  have hloc_j := hloc₀ (Fin.cast hV_card.symm j)
  rw [hV_ord j] at hloc_j; rw [hT_eq]; exact hloc_j

/-- Root-window uniform threshold-band consistency on $E_n$ for LABS-Grid in the null
($N = 0$, affine) model: for all large $n$, every threshold
$\lambda \ge (1 + \eta)\sigma\sqrt{8\log n}$ simultaneously returns $\emptyset$. -/
theorem labsGrid_uniform_threshold_band_null {η : ℝ} {σ : NNReal}
    (hη : 0 < η) (hσ : 0 < (σ : ℝ)) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ {Ω : Type*} {ε : ℕ → Ω → ℝ} {ω : Ω} {f : ℕ → ℝ} {θ₁ θ₂ : Fin 1 → ℝ},
      ω ∈ noiseGoodEvent n σ ε → IsContinuousPiecewiseLinear f n 0 Fin.elim0 θ₁ θ₂ →
      ∀ M R : ℕ, ∀ lam : ℝ, (1 + η) * (σ : ℝ) * Real.sqrt (8 * Real.log (n : ℝ)) ≤ lam →
      labsGrid plCandidateSet (linContrast (fun t ↦ f t + ε t ω)) 0 n lam M R = ∅ := by
  obtain ⟨n₀, hn₀⟩ := grid_no_detection_of_affine hη hσ
  exact ⟨n₀, fun n hn {Ω ε ω f θ₁ θ₂} hω hf M R lam hlam ↦
    (hn₀ n hn (unit_mem_noiseGoodEvent_gc hω) hf M R 0 n le_rfl lam hlam).2⟩

end GridRecursionTracking

section GridAsymptoticConsistencyAndRecovery

private lemma measureReal_le_one_gc {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ] (S : Set Ω) :
    μ.real S ≤ 1 :=
  (MeasureTheory.measureReal_mono (Set.subset_univ S) (MeasureTheory.measure_ne_top μ _)).trans_eq
    MeasureTheory.probReal_univ

/-- Asymptotic consistency of LABS-Grid for $N \ge 1$ with explicit localization constant
`gridTrackingStarConst q d M R σ` (`thm:grid`). -/
theorem labsGrid_consistency_trackingStarConst {N M R : ℕ} {q d : Fin N → ℝ} {σ : NNReal}
    (hN : 0 < N) (hM : 2 ≤ M) (hR : 2 ≤ R) (hterm : GridPopTerminates q d M R)
    (hnondeg : GridPopNonDegenerate q d M R) (hq : StrictMono q) (hq01 : ∀ j, q j ∈ Set.Ioo 0 1)
    (hd : ∀ j, d j ≠ 0) (hσ : 0 < (σ : ℝ)) {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ] (ε : ℕ → Ω → ℝ)
    (hindep : ProbabilityTheory.iIndepFun ε μ)
    (hsubG : ∀ t : ℕ, ProbabilityTheory.HasSubgaussianMGF (ε t) (σ ^ 2) μ)
    {Θ : ℝ} (hΘ : 1 < Θ) (f : ℕ → ℕ → ℝ) (θ₁ θ₂ : ℕ → Fin (N + 1) → ℝ)
    (hf : ∀ᶠ n in Filter.atTop,
      IsContinuousPiecewiseLinear (f n) n N (triangularKink q n) (θ₁ n) (θ₂ n) ∧
        ∀ j, θ₂ n j.succ - θ₂ n j.castSucc = d j / (n : ℝ)) :
    Filter.Tendsto (fun n ↦ μ.real {ω |
      let T_hat := labsGrid plCandidateSet (linContrast (fun t ↦ f n t + ε t ω)) 0 n
        (labsThreshold Θ σ n) M R
      ∃ hcard : T_hat.card = N, ∀ j : Fin N,
        |(T_hat.orderEmbOfFin hcard j : ℝ) - (triangularKink q n j : ℝ)| ≤
          gridTrackingStarConst q d M R σ * rBar n}) Filter.atTop (𝓝 1) := by
  have hΛdet_pos := gridLambdaDet_pos hN hM hterm hq hq01 hd
  set η : ℝ := Θ - 1; set ς : ℝ := (1 / 4) * gridLambdaDet q d M R
  obtain ⟨n₁, hn₁⟩ := labsGrid_uniform_threshold_band (η := η) (ς := ς) hN hM hR hterm hnondeg
    hq hq01 hd hσ (by dsimp [η]; linarith) (by positivity) (by dsimp [ς]; linarith)
  obtain ⟨n₂, hn₂⟩ := exists_nat_sqrt_log_lt_sqrt_gc (Θ * (σ : ℝ) * Real.sqrt 8) ς (by positivity)
  have hev_le : ∀ᶠ n in Filter.atTop, μ.real (noiseGoodEvent n σ ε) ≤ μ.real {ω |
      let T_hat := labsGrid plCandidateSet (linContrast (fun t ↦ f n t + ε t ω)) 0 n
        (labsThreshold Θ σ n) M R
      ∃ hcard : T_hat.card = N, ∀ j : Fin N,
        |(T_hat.orderEmbOfFin hcard j : ℝ) - (triangularKink q n j : ℝ)| ≤
          gridTrackingStarConst q d M R σ * rBar n} := by
    filter_upwards [hf, Filter.eventually_ge_atTop (max n₁ n₂)] with n ⟨hf_n, hd_n⟩ hn
    refine MeasureTheory.measureReal_mono (fun ω hω ↦ ?_) (MeasureTheory.measure_ne_top μ _)
    have hlo : (1 + η) * (σ : ℝ) * Real.sqrt (8 * Real.log (n : ℝ)) ≤ labsThreshold Θ σ n := by
      rw [labsThreshold_def]; dsimp [η]; linarith
    have hhi : labsThreshold Θ σ n ≤ ς * Real.sqrt (n : ℝ) := by
      rw [labsThreshold_def, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 8), ← mul_assoc]
      exact (hn₂ n ((le_max_right _ _).trans hn)).le
    exact hn₁ n ((le_max_left _ _).trans hn) hω hf_n hd_n (labsThreshold Θ σ n) hlo hhi
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_prob_noiseGoodEvent hindep hsubG)
    tendsto_const_nhds hev_le (Filter.Eventually.of_forall fun _ ↦ measureReal_le_one_gc μ _)

/-- Asymptotic change-point consistency of LABS-Grid for $N \ge 1$ (`thm:grid`, `rem:noR`):
for any $M \ge 2$ and any $R \ge 2$, under `GridPopTerminates q d M R` and
`GridPopNonDegenerate q d M R` (which constrain $M$ only), there exists $C \ge 0$ depending
only on $(q, d, M, R, \sigma)$ such that the probability of exact model-size recovery and uniform
$C \bar r_n$ localization converges to $1$. -/
theorem labsGrid_consistency {N M R : ℕ} {q d : Fin N → ℝ} {σ : NNReal}
    (hN : 0 < N) (hM : 2 ≤ M) (hR : 2 ≤ R) (hterm : GridPopTerminates q d M R)
    (hnondeg : GridPopNonDegenerate q d M R) (hq : StrictMono q) (hq01 : ∀ j, q j ∈ Set.Ioo 0 1)
    (hd : ∀ j, d j ≠ 0) (hσ : 0 < (σ : ℝ)) :
    ∃ C ≥ 0, ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
      [MeasureTheory.IsProbabilityMeasure μ] (ε : ℕ → Ω → ℝ), ProbabilityTheory.iIndepFun ε μ →
      (∀ t : ℕ, ProbabilityTheory.HasSubgaussianMGF (ε t) (σ ^ 2) μ) → ∀ {Θ : ℝ}, 1 < Θ →
      ∀ (f : ℕ → ℕ → ℝ) (θ₁ θ₂ : ℕ → Fin (N + 1) → ℝ),
        (∀ᶠ n in Filter.atTop,
          IsContinuousPiecewiseLinear (f n) n N (triangularKink q n) (θ₁ n) (θ₂ n) ∧
            ∀ j, θ₂ n j.succ - θ₂ n j.castSucc = d j / (n : ℝ)) →
        Filter.Tendsto (fun n ↦ μ.real {ω |
          let T_hat := labsGrid plCandidateSet (linContrast (fun t ↦ f n t + ε t ω)) 0 n
            (labsThreshold Θ σ n) M R
          ∃ hcard : T_hat.card = N, ∀ j : Fin N,
            |(T_hat.orderEmbOfFin hcard j : ℝ) - (triangularKink q n j : ℝ)| ≤ C * rBar n})
          Filter.atTop (𝓝 1) := by
  refine ⟨gridTrackingStarConst q d M R σ, (le_gridTrackingStarConst q d M R σ).2.2, ?_⟩
  intro Ω instM μ instP ε hindep hsubG Θ hΘ f θ₁ θ₂ hf
  exact labsGrid_consistency_trackingStarConst hN hM hR hterm hnondeg hq hq01 hd hσ μ ε hindep
    hsubG hΘ f θ₁ θ₂ hf

/-- Asymptotic null consistency of LABS-Grid when $N = 0$ (affine signal): for independent
$\sigma$-sub-Gaussian errors, any $M, R$, and universal threshold $\lambda_n =
\Theta\sigma\sqrt{8\log n}$ ($\Theta > 1$), $\mathbb{P}(\hat N = 0) \to 1$. -/
theorem labsGrid_consistency_null {M R : ℕ} {σ : NNReal} (hσ : 0 < (σ : ℝ))
    {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ] (ε : ℕ → Ω → ℝ)
    (hindep : ProbabilityTheory.iIndepFun ε μ)
    (hsubG : ∀ t : ℕ, ProbabilityTheory.HasSubgaussianMGF (ε t) (σ ^ 2) μ)
    {Θ : ℝ} (hΘ : 1 < Θ) (f : ℕ → ℕ → ℝ) (θ₁ θ₂ : ℕ → Fin 1 → ℝ)
    (hf : ∀ᶠ n in Filter.atTop, IsContinuousPiecewiseLinear (f n) n 0 Fin.elim0 (θ₁ n) (θ₂ n)) :
    Filter.Tendsto (fun n ↦ μ.real {ω |
      (labsGrid plCandidateSet (linContrast (fun t ↦ f n t + ε t ω)) 0 n
        (labsThreshold Θ σ n) M R).card = 0}) Filter.atTop (𝓝 1) := by
  set η : ℝ := Θ - 1
  obtain ⟨n₀, hn₀⟩ := labsGrid_uniform_threshold_band_null (η := η) (σ := σ)
    (by dsimp [η]; linarith) hσ
  have hev_le : ∀ᶠ n in Filter.atTop, μ.real (noiseGoodEvent n σ ε) ≤ μ.real {ω |
      (labsGrid plCandidateSet (linContrast (fun t ↦ f n t + ε t ω)) 0 n
        (labsThreshold Θ σ n) M R).card = 0} := by
    filter_upwards [hf, Filter.eventually_ge_atTop n₀] with n hf_n hn
    refine MeasureTheory.measureReal_mono (fun ω hω ↦ ?_) (MeasureTheory.measure_ne_top μ _)
    have hlo : (1 + η) * (σ : ℝ) * Real.sqrt (8 * Real.log (n : ℝ)) ≤ labsThreshold Θ σ n := by
      rw [labsThreshold_def]; dsimp [η]; linarith
    have hempty := hn₀ n hn hω hf_n M R (labsThreshold Θ σ n) hlo
    change (labsGrid plCandidateSet (linContrast (fun t ↦ f n t + ε t ω)) 0 n
      (labsThreshold Θ σ n) M R).card = 0
    rw [hempty, Finset.card_empty]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_prob_noiseGoodEvent hindep hsubG)
    tendsto_const_nhds hev_le (Filter.Eventually.of_forall fun _ ↦ measureReal_le_one_gc μ _)

/-- Theorem S4.1 (`thm:grid`), unified across all $N \in \mathbb{N}$ (covering both $N \ge 1$ and
the null model $N = 0$) and all grid sizes $M \ge 2$, $R \ge 2$. -/
theorem labsGrid_consistency_of_any {N M R : ℕ} {q d : Fin N → ℝ} {σ : NNReal}
    (hM : 2 ≤ M) (hR : 2 ≤ R) (hterm : GridPopTerminates q d M R)
    (hnondeg : GridPopNonDegenerate q d M R) (hq : StrictMono q) (hq01 : ∀ j, q j ∈ Set.Ioo 0 1)
    (hd : ∀ j, d j ≠ 0) (hσ : 0 < (σ : ℝ)) :
    ∃ C ≥ 0, ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
      [MeasureTheory.IsProbabilityMeasure μ] (ε : ℕ → Ω → ℝ), ProbabilityTheory.iIndepFun ε μ →
      (∀ t : ℕ, ProbabilityTheory.HasSubgaussianMGF (ε t) (σ ^ 2) μ) → ∀ {Θ : ℝ}, 1 < Θ →
      ∀ (f : ℕ → ℕ → ℝ) (θ₁ θ₂ : ℕ → Fin (N + 1) → ℝ),
        (∀ᶠ n in Filter.atTop,
          IsContinuousPiecewiseLinear (f n) n N (triangularKink q n) (θ₁ n) (θ₂ n) ∧
            ∀ j, θ₂ n j.succ - θ₂ n j.castSucc = d j / (n : ℝ)) →
        Filter.Tendsto (fun n ↦ μ.real {ω |
          let T_hat := labsGrid plCandidateSet (linContrast (fun t ↦ f n t + ε t ω)) 0 n
            (labsThreshold Θ σ n) M R
          ∃ hcard : T_hat.card = N, ∀ j : Fin N,
            |(T_hat.orderEmbOfFin hcard j : ℝ) - (triangularKink q n j : ℝ)| ≤ C * rBar n})
          Filter.atTop (𝓝 1) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · refine ⟨gridTrackingStarConst q d M R σ, (le_gridTrackingStarConst q d M R σ).2.2, ?_⟩
    intro Ω instM μ instP ε hindep hsubG Θ hΘ f θ₁ θ₂ hf
    have hτ_eq : triangularKink q = fun _ ↦ Fin.elim0 := by ext n j; exact j.elim0
    have hf0 : ∀ᶠ n in Filter.atTop,
        IsContinuousPiecewiseLinear (f n) n 0 Fin.elim0 (θ₁ n) (θ₂ n) := by
      filter_upwards [hf] with n ⟨hn, _⟩; rwa [← congr_fun hτ_eq n]
    refine (labsGrid_consistency_null (M := M) (R := R) hσ μ ε hindep hsubG hΘ f θ₁ θ₂
      hf0).congr fun n ↦ ?_
    congr 1; ext ω; simp only [Set.mem_ofPred_eq]
    exact ⟨fun h0 ↦ ⟨h0, fun j ↦ j.elim0⟩, fun ⟨h0, _⟩ ↦ h0⟩
  · exact labsGrid_consistency hN hM hR hterm hnondeg hq hq01 hd hσ

/-- Remark S4.4 (`rem:M2`): At $M = R = 2$, LABS-Grid termination, non-degeneracy, population
tree/output, and the sample-level algorithm coincide identically with standard LABS, recovering
Theorem 4.1 (`labs_consistency_of_any`) directly. -/
theorem labsGrid_two_two_recovers_labs_consistency {N : ℕ} (q d : Fin N → ℝ) :
    (GridPopTerminates q d 2 2 ∧ GridPopNonDegenerate q d 2 2 ↔
      PopTerminates q d ∧ PopNonDegenerate q d) ∧
      gridPopTree q d 2 2 = popTree q d ∧
      (∀ α β : ℝ, gridPop q d 2 2 α β = pop q d α β) ∧
      (∀ (C : ℕ → ℕ → ℕ → ℝ) (s e : ℕ) (lam : ℝ),
        labsGrid plCandidateSet C s e lam 2 2 = labs plCandidateSet C s e lam) := by
  refine ⟨⟨fun ⟨ht, hn⟩ ↦ ⟨(GridPopTerminates_two_two_iff q d).mp ht,
      (GridPopNonDegenerate_two_two_iff q d).mp hn⟩,
    fun ⟨ht, hn⟩ ↦ ⟨(GridPopTerminates_two_two_iff q d).mpr ht,
      (GridPopNonDegenerate_two_two_iff q d).mpr hn⟩⟩,
    gridPopTree_two_two_eq q d, fun α β ↦ gridPop_two_two_eq q d α β, fun C s e lam ↦ ?_⟩
  exact labsGrid_two_two_eq_labs plCandidateSet C
    (fun u₁ u₂ v₂ v₁ h1 h2 b hb ↦ by rw [mem_plCandidateSet] at hb ⊢; omega)
    (fun u v ⟨b, hb⟩ ↦ by rw [mem_plCandidateSet] at hb; omega) s e lam

/-- Concrete two-kink population witness at $M = R = 2$ on the symmetric trap signal
`(trapKinks, trapJumps)`. -/
theorem trap_gridPop_two_two :
    GridPopTerminates trapKinks trapJumps 2 2 ∧
      GridPopNonDegenerate trapKinks trapJumps 2 2 ∧
      gridPop trapKinks trapJumps 2 2 0 1 = {1 / 3, 2 / 3} :=
  ⟨(GridPopTerminates_two_two_iff trapKinks trapJumps).mpr trap_popTerminates,
    (GridPopNonDegenerate_two_two_iff trapKinks trapJumps).mpr trap_popNonDegenerate,
    (gridPop_two_two_eq trapKinks trapJumps 0 1).trans trap_pop_eq⟩

/-- Combined intended-domain non-vacuity witness for Theorem S4.1 (`thm:grid`) at $M = R = 2$:
for every $n \ge 6$ and $\sigma > 0$, `(trapKinks, trapJumps)` and the i.i.d. Gaussian noise
sequence on `gaussianNoiseSpace` jointly satisfy all deterministic, grid-population, and
probabilistic hypotheses of `labsGrid_consistency_of_any`. -/
theorem trap_gaussian_grid_nonvacuity {n : ℕ} (hn : 6 ≤ n) {σ : NNReal} (hσ : 0 < (σ : ℝ)) :
    (2 ≤ (2 : ℕ)) ∧
      StrictMono trapKinks ∧
      (∀ j, trapKinks j ∈ Set.Ioo 0 1) ∧
      (∀ j, trapJumps j ≠ 0) ∧
      GridPopTerminates trapKinks trapJumps 2 2 ∧
      GridPopNonDegenerate trapKinks trapJumps 2 2 ∧
      gridPop trapKinks trapJumps 2 2 0 1 = {1 / 3, 2 / 3} ∧
      (∃ (f : ℕ → ℝ) (θ₁ θ₂ : Fin 3 → ℝ),
        IsContinuousPiecewiseLinear f n 2 (triangularKink trapKinks n) θ₁ θ₂ ∧
          ∀ j : Fin 2, θ₂ j.succ - θ₂ j.castSucc = trapJumps j / (n : ℝ)) ∧
      MeasureTheory.IsProbabilityMeasure (gaussianNoiseMeasure σ) ∧
      ProbabilityTheory.iIndepFun gaussianNoiseSeq (gaussianNoiseMeasure σ) ∧
      (∀ t : ℕ, ProbabilityTheory.IdentDistrib (gaussianNoiseSeq t) (gaussianNoiseSeq 0)
        (gaussianNoiseMeasure σ) (gaussianNoiseMeasure σ)) ∧
      (∀ t : ℕ, ProbabilityTheory.HasSubgaussianMGF (gaussianNoiseSeq t) (σ ^ 2)
        (gaussianNoiseMeasure σ)) ∧
      (∀ t : ℕ, 0 < ∫ ω, gaussianNoiseSeq t ω ^ 2 ∂(gaussianNoiseMeasure σ)) := by
  obtain ⟨hmono, h01, hd, _, _, _, hpl, hprob, hind, hid, hsubG, _, hvar_pos⟩ :=
    trap_gaussian_joint_nonvacuity hn hσ
  obtain ⟨hterm, hnondeg, hpop⟩ := trap_gridPop_two_two
  exact ⟨le_rfl, hmono, h01, hd, hterm, hnondeg, hpop, hpl, hprob, hind, hid, hsubG, hvar_pos⟩

end GridAsymptoticConsistencyAndRecovery

end Papers.arxiv_2608_21122

end

end
