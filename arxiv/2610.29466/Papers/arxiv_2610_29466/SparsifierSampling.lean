module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neophytos Charalambides, Mert Pilanci,
   Alfred O. Hero, "Approximate Matrix Multiplication through Joint Leverage Score Sampling",
   arXiv:2610.29466 (v1), https://arxiv.org/abs/2610.29466. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_29466.IntersectionNetwork

import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Tactic.FinCases

/-!
# Sparsified Networks and Shortcut Counterexample to Intersection Sparsification

This module formalizes the edge-sampling network estimator (`sparsifiedNetwork`), its sketched
Laplacian identity (`sparsifiedNetwork_laplacianMatrix`), deterministic and expected edge-sparsity
bounds (`card_activeEdges_sparsifiedNetwork_le`,
`expected_card_activeEdges_sparsifiedNetwork_le`), and a five-vertex counterexample
(`main_thm_shortcut_counterexample`) showing that unguarded sampling by joint effective resistances
in Corollary 19 (`\label{main_thm}`, Section 3.3 of `arXiv:2610.29466v1`) can miss bridge edges of
the intersection network when external shortcuts are present. All results in this module are proved
under standard Lean axioms.

## Main declarations

- **Sparsified networks and edge-sparsity bounds (Section 3.3, lines 903–912)**:
  `Papers.arxiv_2610_29466.sparsifiedNetwork`,
  `Papers.arxiv_2610_29466.sparsifiedNetwork_conductance_edge`,
  `Papers.arxiv_2610_29466.sparsifiedNetwork_conductance_eq_zero_of_eq_zero`,
  `Papers.arxiv_2610_29466.sparsifiedNetwork_laplacianMatrix`,
  `Papers.arxiv_2610_29466.card_activeEdges_sparsifiedNetwork_le`,
  `Papers.arxiv_2610_29466.expected_card_activeEdges_sparsifiedNetwork_le`.
- **Shortcut counterexample to Corollary 19 (`\label{main_thm}`, lines 910–917)**:
  `Papers.arxiv_2610_29466.unitStar5`,
  `Papers.arxiv_2610_29466.shortcutNet₁`,
  `Papers.arxiv_2610_29466.shortcutNet₂`,
  `Papers.arxiv_2610_29466.shortcut_failure_prob_ge`,
  `Papers.arxiv_2610_29466.main_thm_shortcut_counterexample`.

## Source correspondence

- `latex_version.tex`, Subsection `\label{graph_spars_subsec}`,
  sketched network construction (`\eqref{sampling_distr_ER}`, lines 903–908) and Corollary 19
  (`\label{main_thm}`, `arXiv:2610.29466v1`, lines 910–917).

## Formalization Notes

In Corollary 19 (`\label{main_thm}`, `arXiv:2610.29466v1`, Section 3.3, lines 910–917), sampling
`r = O(N log N / ε²)` edges of `H = G₁ ∩ G₂` according to `p_e ∝ w_e^H r_e^H` does not in general
yield an `ε`-spectral sparsifier of `H` with high probability: disjoint high-conductance paths in
`G₁ \ E_H` and `G₂ \ E_H` can shortcut a bridge edge of `H`, driving `r_e^1`, `r_e^2`, and `p_e`
arbitrarily close to `0` while `H` remains fixed (`main_thm_shortcut_counterexample`). The sharp
repair under resistance domination is proved in `GraphSparsification.lean`.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_29466

open ElectricalNetwork Finset Matrix MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator

/-! ### 1. Sparsified Resistor Networks and Sketched Laplacian Identity -/

section SparsifiedNetwork

private def edgeEndpointsMatch {n : ℕ} (e : Fin (Nat.choose n 2)) (u v : Fin n) : Prop :=
  (u = (edgeEquiv n e).1.1 ∧ v = (edgeEquiv n e).1.2) ∨
    (u = (edgeEquiv n e).1.2 ∧ v = (edgeEquiv n e).1.1)

private instance instDecidableEdgeEndpointsMatch {n : ℕ} (e : Fin (Nat.choose n 2))
    (u v : Fin n) : Decidable (edgeEndpointsMatch e u v) := by
  unfold edgeEndpointsMatch
  infer_instance

private lemma edgeEndpointsMatch_symm {n : ℕ} (e : Fin (Nat.choose n 2)) (u v : Fin n) :
    edgeEndpointsMatch e u v ↔ edgeEndpointsMatch e v u := by
  unfold edgeEndpointsMatch
  tauto

private lemma not_edgeEndpointsMatch_self {n : ℕ} (e : Fin (Nat.choose n 2)) (u : Fin n) :
    ¬ edgeEndpointsMatch e u u := by
  rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
  · exact (ne_of_lt (edgeEquiv n e).2) (h1.symm.trans h2)
  · exact (ne_of_lt (edgeEquiv n e).2) (h2.symm.trans h1)

private lemma edgeEndpointsMatch_edgeEquiv_iff {n : ℕ} (e' e : Fin (Nat.choose n 2)) :
    edgeEndpointsMatch e' (edgeEquiv n e).1.1 (edgeEquiv n e).1.2 ↔ e' = e := by
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact (edgeEquiv n).injective (Subtype.ext (Prod.ext h1.symm h2.symm))
    · exfalso
      have hlt1 := (edgeEquiv n e).2
      have hlt2 := (edgeEquiv n e').2
      rw [h1, h2] at hlt1
      exact lt_asymm hlt1 hlt2
  · rintro rfl
    exact Or.inl ⟨rfl, rfl⟩

/-- **Sparsified resistor network** `H̃` produced by `r` edge-sampling trials `ω` under probability
weights `p`: each trial `t` adds `w_{ω t}^H / (r * p (ω t))` to the conductance of edge `ω t` when
`0 ≤ p (ω t)`. -/
def sparsifiedNetwork {n r : ℕ} (H : ResistorNetwork (Fin n)) (p : Fin (Nat.choose n 2) → ℝ)
    (ω : Fin r → Fin (Nat.choose n 2)) : ResistorNetwork (Fin n) where
  conductance u v :=
    ∑ t : Fin r,
      if edgeEndpointsMatch (ω t) u v ∧ 0 ≤ p (ω t) then
        H.conductance u v / ((r : ℝ) * p (ω t))
      else 0
  conductance_nonneg u v := Finset.sum_nonneg fun t _ ↦ by
    split_ifs with h
    · exact div_nonneg (H.conductance_nonneg u v) (mul_nonneg (Nat.cast_nonneg r) h.2)
    · exact le_rfl
  conductance_symm u v := Finset.sum_congr rfl fun t _ ↦ by
    simp only [edgeEndpointsMatch_symm (ω t) u v, H.conductance_symm u v]
  conductance_self u := Finset.sum_eq_zero fun t _ ↦ by
    simp [not_edgeEndpointsMatch_self (ω t) u]

/-- On edge `e` with `(u, v) = (edgeEquiv n e).1`, `(sparsifiedNetwork H p ω).conductance u v`
sums `H.conductance u v / (r * p e)` over all trials `t` with `ω t = e` (when `0 ≤ p`). -/
theorem sparsifiedNetwork_conductance_edge {n r : ℕ} (H : ResistorNetwork (Fin n))
    {p : Fin (Nat.choose n 2) → ℝ} (hp : ∀ e, 0 ≤ p e) (ω : Fin r → Fin (Nat.choose n 2))
    (e : Fin (Nat.choose n 2)) :
    (sparsifiedNetwork H p ω).conductance (edgeEquiv n e).1.1 (edgeEquiv n e).1.2 =
      ∑ t : Fin r,
        if ω t = e then
          H.conductance (edgeEquiv n e).1.1 (edgeEquiv n e).1.2 / ((r : ℝ) * p e)
        else 0 := by
  change (∑ t : Fin r, _) = _
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  simp only [edgeEndpointsMatch_edgeEquiv_iff, hp (ω t), and_true]
  split_ifs with h
  · subst h; rfl
  · rfl

/-- If `H.conductance u v = 0`, then `(sparsifiedNetwork H p ω).conductance u v = 0`. -/
theorem sparsifiedNetwork_conductance_eq_zero_of_eq_zero {n r : ℕ}
    (H : ResistorNetwork (Fin n)) (p : Fin (Nat.choose n 2) → ℝ)
    (ω : Fin r → Fin (Nat.choose n 2)) {u v : Fin n} (h0 : H.conductance u v = 0) :
    (sparsifiedNetwork H p ω).conductance u v = 0 := by
  change (∑ t : Fin r, _) = 0
  exact Finset.sum_eq_zero fun t _ ↦ by simp [h0]

/-- **Sketched Laplacian identity**: for nonnegative probability weights `p`,
`(sparsifiedNetwork H p ω).laplacianMatrix = (jlsSketch p ω * boundaryMatrix H)ᵀ *
(jlsSketch p ω * boundaryMatrix H)`. -/
theorem sparsifiedNetwork_laplacianMatrix {n r : ℕ} (H : ResistorNetwork (Fin n))
    {p : Fin (Nat.choose n 2) → ℝ} (hp : ∀ e, 0 ≤ p e) (ω : Fin r → Fin (Nat.choose n 2)) :
    (sparsifiedNetwork H p ω).laplacianMatrix =
      (jlsSketch p ω * boundaryMatrix H)ᵀ * (jlsSketch p ω * boundaryMatrix H) := by
  have hlhs : (sparsifiedNetwork H p ω).laplacianMatrix =
      ∑ t : Fin r,
        (H.conductance (edgeEquiv n (ω t)).1.1 (edgeEquiv n (ω t)).1.2 /
          ((r : ℝ) * p (ω t))) •
          rankOnePair (edgeEquiv n (ω t)).1.1 (edgeEquiv n (ω t)).1.2 := by
    rw [(sparsifiedNetwork H p ω).laplacianMatrix_eq_sum_rankOnePair]
    have hexpand :
        (∑ u : Fin n, ∑ v : Fin n,
          (sparsifiedNetwork H p ω).conductance u v • rankOnePair u v) =
          ∑ t : Fin r,
            2 • ((H.conductance (edgeEquiv n (ω t)).1.1 (edgeEquiv n (ω t)).1.2 /
              ((r : ℝ) * p (ω t))) •
              rankOnePair (edgeEquiv n (ω t)).1.1 (edgeEquiv n (ω t)).1.2) := by
      have hstep1 :
          (∑ u : Fin n, ∑ v : Fin n,
            (sparsifiedNetwork H p ω).conductance u v • rankOnePair u v) =
            ∑ p_uv : Fin n × Fin n, ∑ t : Fin r,
              (if edgeEndpointsMatch (ω t) p_uv.1 p_uv.2 then
                (H.conductance p_uv.1 p_uv.2 / ((r : ℝ) * p (ω t))) •
                  rankOnePair p_uv.1 p_uv.2
              else 0) := by
        rw [← Fintype.sum_prod_type']
        refine Finset.sum_congr rfl fun ⟨u, v⟩ _ ↦ ?_
        change (∑ t : Fin r, _) • rankOnePair u v = _
        rw [Finset.sum_smul]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        simp only [hp (ω t), and_true]
        split_ifs <;> simp
      rw [hstep1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      set a := (edgeEquiv n (ω t)).1.1
      set b := (edgeEquiv n (ω t)).1.2
      have hab : (a, b) ≠ (b, a) := fun h ↦
        (ne_of_lt (edgeEquiv n (ω t)).2) (Prod.mk.inj h).1
      rw [← Finset.sum_filter]
      have hfilt : Finset.univ.filter
          (fun p_uv : Fin n × Fin n ↦ edgeEndpointsMatch (ω t) p_uv.1 p_uv.2) =
          {(a, b), (b, a)} := by
        ext ⟨u, v⟩
        rw [Finset.mem_filter]
        simp [edgeEndpointsMatch, a, b, Prod.ext_iff]
      rw [hfilt, Finset.sum_pair hab, H.conductance_symm b a, rankOnePair_symm b a, two_smul]
    rw [hexpand, Finset.smul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    norm_num
  ext i j
  rw [hlhs, Matrix.sum_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  set u := (edgeEquiv n (ω t)).1.1
  set v := (edgeEquiv n (ω t)).1.2
  have hrow (k : Fin n) : (jlsSketch p ω * boundaryMatrix H) t k =
      (1 / Real.sqrt ((r : ℝ) * p (ω t))) * boundaryMatrix H (ω t) k := by
    rw [Matrix.mul_apply]
    simp [jlsSketch_apply]
  rw [Matrix.transpose_apply, hrow i, hrow j, boundaryMatrix_apply, boundaryMatrix_apply,
    Matrix.smul_apply, smul_eq_mul, rankOnePair_eq_vecMulVec_unitDemand, Matrix.vecMulVec_apply]
  have hz : 0 ≤ (r : ℝ) * p (ω t) := mul_nonneg (Nat.cast_nonneg r) (hp (ω t))
  have hsq : (1 / Real.sqrt ((r : ℝ) * p (ω t))) * (1 / Real.sqrt ((r : ℝ) * p (ω t))) *
      (Real.sqrt (H.conductance u v) * Real.sqrt (H.conductance u v)) =
      H.conductance u v / ((r : ℝ) * p (ω t)) := by
    rw [Real.mul_self_sqrt (H.conductance_nonneg u v), ← sq, div_pow, one_pow, Real.sq_sqrt hz,
      one_div_mul_eq_div]
  symm
  calc (1 / Real.sqrt ((r : ℝ) * p (ω t)) *
          (Real.sqrt (H.conductance u v) * unitDemand u v i)) *
        (1 / Real.sqrt ((r : ℝ) * p (ω t)) *
          (Real.sqrt (H.conductance u v) * unitDemand u v j))
      = ((1 / Real.sqrt ((r : ℝ) * p (ω t))) * (1 / Real.sqrt ((r : ℝ) * p (ω t))) *
          (Real.sqrt (H.conductance u v) * Real.sqrt (H.conductance u v))) *
          (unitDemand u v i * unitDemand u v j) := by ring
    _ = H.conductance u v / ((r : ℝ) * p (ω t)) * (unitDemand u v i * unitDemand u v j) := by
          rw [hsq]

/-- Deterministic edge-sparsity bound: for every sample sequence `ω : Fin r → Fin (Nat.choose n 2)`,
at most `r` undirected edges have positive conductance in `sparsifiedNetwork H p ω`. -/
theorem card_activeEdges_sparsifiedNetwork_le {n r : ℕ} (H : ResistorNetwork (Fin n))
    (p : Fin (Nat.choose n 2) → ℝ) (ω : Fin r → Fin (Nat.choose n 2)) :
    (Finset.univ.filter fun e : Fin (Nat.choose n 2) ↦
        0 < (sparsifiedNetwork H p ω).conductance
          (edgeEquiv n e).1.1 (edgeEquiv n e).1.2).card ≤ r := by
  have hsub : (Finset.univ.filter fun e : Fin (Nat.choose n 2) ↦
      0 < (sparsifiedNetwork H p ω).conductance (edgeEquiv n e).1.1 (edgeEquiv n e).1.2) ⊆
      Finset.univ.image ω := by
    intro e he
    have hpos : 0 < (sparsifiedNetwork H p ω).conductance
        (edgeEquiv n e).1.1 (edgeEquiv n e).1.2 := (Finset.mem_filter.mp he).2
    by_contra hnot
    have hne : ∀ t : Fin r, ω t ≠ e := fun t ht ↦
      hnot (Finset.mem_image.mpr ⟨t, Finset.mem_univ t, ht⟩)
    have hzero : (sparsifiedNetwork H p ω).conductance
        (edgeEquiv n e).1.1 (edgeEquiv n e).1.2 = 0 := by
      change (∑ t : Fin r, _) = 0
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      simp [edgeEndpointsMatch_edgeEquiv_iff, hne t]
    linarith
  exact (Finset.card_le_card hsub).trans
    (Finset.card_image_le.trans (by simp))

/-- Expected edge-sparsity bound (`𝔼[|E_{H̃}|] ≤ r`): under any probability measure `μ` on
`Fin r → Fin (Nat.choose n 2)`, the expected number of active undirected edges in
`sparsifiedNetwork H p ω` is at most `r`. -/
theorem expected_card_activeEdges_sparsifiedNetwork_le {n r : ℕ} (H : ResistorNetwork (Fin n))
    (p : Fin (Nat.choose n 2) → ℝ) (μ : Measure (Fin r → Fin (Nat.choose n 2)))
    [IsProbabilityMeasure μ] :
    ∫ ω, ((Finset.univ.filter fun e : Fin (Nat.choose n 2) ↦
        0 < (sparsifiedNetwork H p ω).conductance
          (edgeEquiv n e).1.1 (edgeEquiv n e).1.2).card : ℝ) ∂μ ≤ (r : ℝ) := by
  calc ∫ ω, ((Finset.univ.filter fun e : Fin (Nat.choose n 2) ↦
          0 < (sparsifiedNetwork H p ω).conductance
            (edgeEquiv n e).1.1 (edgeEquiv n e).1.2).card : ℝ) ∂μ
      ≤ ∫ _, (r : ℝ) ∂μ := by
        refine integral_mono Integrable.of_finite (integrable_const (r : ℝ)) fun ω ↦ ?_
        exact_mod_cast card_activeEdges_sparsifiedNetwork_le H p ω
    _ = (r : ℝ) := by simp

end SparsifiedNetwork

/-! ### 2. Five-Vertex Shortcut Counterexample to Unguarded Intersection Sparsification -/

section ShortcutCounterexample

/-- Fixed connected 5-vertex unit-conductance star centered at vertex `0`. -/
def unitStar5 : ResistorNetwork (Fin 5) where
  conductance u v := if (u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0) then 1 else 0
  conductance_nonneg u v := by split_ifs <;> positivity
  conductance_symm u v := by
    by_cases h : (u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0)
    · have h' : (v = 0 ∧ u ≠ 0) ∨ (u = 0 ∧ v ≠ 0) := h.symm
      simp [h, h']
    · have h' : ¬ ((v = 0 ∧ u ≠ 0) ∨ (u = 0 ∧ v ≠ 0)) := fun hc ↦ h hc.symm
      simp [h, h']
  conductance_self u := by simp

/-- Conductance of `unitStar5` on `(u, v)`. -/
@[simp, grind =]
theorem unitStar5_conductance (u v : Fin 5) :
    unitStar5.conductance u v = if (u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0) then 1 else 0 := by
  rfl

private lemma connected_of_hub_zero {N : ResistorNetwork (Fin 5)}
    (hhub : ∀ v : Fin 5, v ≠ 0 → 0 < N.conductance 0 v) : N.Connected := by
  refine SimpleGraph.Connected.mk fun u v ↦ ?_
  have h0 : ∀ w : Fin 5, N.supportGraph.Reachable 0 w := fun w ↦ by
    by_cases hw : w = 0
    · subst hw; exact SimpleGraph.Reachable.rfl
    · exact SimpleGraph.Adj.reachable (hhub w hw)
  exact (h0 u).symm.trans (h0 v)

/-- `unitStar5` is connected. -/
theorem unitStar5_connected : unitStar5.Connected :=
  connected_of_hub_zero fun v hv ↦ by simp [hv]

/-- First 5-vertex shortcut network `N₁(W)` (`W > 0`): unit conductances on `{0, 1}` and `{0, 4}`,
conductance `W` along the shortcut path `0 — 2 — 1`, and conductance `W⁻¹` on `{0, 3}`. -/
def shortcutNet₁ (W : ℝ) (hW : 0 < W) : ResistorNetwork (Fin 5) where
  conductance u v :=
    if (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) then 1
    else if (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) then W
    else if (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 0) then W⁻¹
    else if (u = 0 ∧ v = 4) ∨ (u = 4 ∧ v = 0) then 1
    else if (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) then W
    else 0
  conductance_nonneg u v := by
    fin_cases u <;> fin_cases v <;> simp [hW.le]
  conductance_symm u v := by
    fin_cases u <;> fin_cases v <;> simp
  conductance_self u := by
    fin_cases u <;> simp

/-- Second 5-vertex shortcut network `N₂(W)` (`W > 0`), obtained from `shortcutNet₁ W hW` by
swapping vertices `2` and `3` so the `W`-conductance shortcut runs along `0 — 3 — 1`. -/
def shortcutNet₂ (W : ℝ) (hW : 0 < W) : ResistorNetwork (Fin 5) :=
  (shortcutNet₁ W hW).map (Equiv.swap 2 3)

/-- `shortcutNet₁ W hW` is connected for every `W > 0`. -/
theorem shortcutNet₁_connected {W : ℝ} (hW : 0 < W) : (shortcutNet₁ W hW).Connected := by
  refine connected_of_hub_zero fun v hv ↦ ?_
  fin_cases v
  · exact absurd rfl hv
  all_goals simp [shortcutNet₁, hW]

/-- `shortcutNet₂ W hW` is connected for every `W > 0`. -/
theorem shortcutNet₂_connected {W : ℝ} (hW : 0 < W) : (shortcutNet₂ W hW).Connected := by
  refine connected_of_hub_zero fun v hv ↦ ?_
  fin_cases v
  · exact absurd rfl hv
  all_goals simp [shortcutNet₂, shortcutNet₁, Equiv.swap_apply_def, hW]

/-- The intersection of `shortcutNet₁ W hW` and `shortcutNet₂ W hW` is the fixed star `unitStar5`
(completely independent of `W`). -/
theorem intersectNetwork_shortcutNet {W : ℝ} (hW : 0 < W) :
    intersectNetwork (shortcutNet₁ W hW) (shortcutNet₂ W hW) = unitStar5 := by
  ext u v
  have h1 : W * W⁻¹ = 1 := mul_inv_cancel₀ hW.ne'
  have h2 : W⁻¹ * W = 1 := inv_mul_cancel₀ hW.ne'
  fin_cases u <;> fin_cases v <;>
    simp [shortcutNet₂, shortcutNet₁, Equiv.swap_apply_def, h1, h2]

/-- In `shortcutNet₁ W hW`, the two-edge path `0 —(W)— 2 —(W)— 1` upper-bounds the effective
resistance between `0` and `1` by `2 / W`. -/
theorem mpEffectiveResistance_shortcutNet₁_zero_one_le {W : ℝ} (hW : 0 < W) :
    (shortcutNet₁ W hW).mpEffectiveResistance 0 1 ≤ 2 / W := by
  rw [ResistorNetwork.mpEffectiveResistance_eq_effectiveResistance_of_connected
    (shortcutNet₁_connected hW)]
  let θ : Fin 5 → Fin 5 → ℝ := fun x y ↦
    if x = 0 ∧ y = 2 then 1
    else if x = 2 ∧ y = 0 then -1
    else if x = 2 ∧ y = 1 then 1
    else if x = 1 ∧ y = 2 then -1
    else 0
  have hflow : (shortcutNet₁ W hW).IsUnitFlow 0 1 θ := by
    refine ⟨⟨fun x y ↦ ?_, fun x y hc ↦ ?_⟩, fun x ↦ ?_⟩
    · fin_cases x <;> fin_cases y <;> simp [θ]
    · fin_cases x <;> fin_cases y <;> simp [θ, shortcutNet₁, hW.ne'] at hc ⊢
    · rw [flowDivergence_apply, Fin.sum_univ_five]
      fin_cases x <;> simp [θ, unitDemand_def]
  have henergy : (shortcutNet₁ W hW).flowEnergy θ = 2 / W := by
    rw [ResistorNetwork.flowEnergy_def]
    simp only [Fin.sum_univ_five, ResistorNetwork.resistance_def, shortcutNet₁, θ]
    norm_num
    ring
  exact henergy ▸ ResistorNetwork.effectiveResistance_le_flowEnergy hflow

/-- By `2 ↔ 3` symmetry, `(shortcutNet₂ W hW).mpEffectiveResistance 0 1 ≤ 2 / W`. -/
theorem mpEffectiveResistance_shortcutNet₂_zero_one_le {W : ℝ} (hW : 0 < W) :
    (shortcutNet₂ W hW).mpEffectiveResistance 0 1 ≤ 2 / W := by
  rw [ResistorNetwork.mpEffectiveResistance_eq_effectiveResistance_of_connected
    (shortcutNet₂_connected hW)]
  have hmap := ResistorNetwork.effectiveResistance_map (Equiv.swap (2 : Fin 5) 3)
    (shortcutNet₁ W hW) 0 1
  have hswap0 : Equiv.swap (2 : Fin 5) 3 0 = 0 := by decide
  have hswap1 : Equiv.swap (2 : Fin 5) 3 1 = 1 := by decide
  rw [hswap0, hswap1] at hmap
  change ((shortcutNet₁ W hW).map (Equiv.swap 2 3)).effectiveResistance 0 1 ≤ 2 / W
  rw [hmap, ← ResistorNetwork.mpEffectiveResistance_eq_effectiveResistance_of_connected
    (shortcutNet₁_connected hW)]
  exact mpEffectiveResistance_shortcutNet₁_zero_one_le hW

/-- Pendant bridge edge `{0, 4}` has effective resistance `1` in `shortcutNet₁ W hW`. -/
theorem mpEffectiveResistance_shortcutNet₁_zero_four {W : ℝ} (hW : 0 < W) :
    (shortcutNet₁ W hW).mpEffectiveResistance 0 4 = 1 := by
  rw [ResistorNetwork.mpEffectiveResistance_eq_effectiveResistance_of_connected
    (shortcutNet₁_connected hW)]
  let φ : Fin 5 → ℝ := fun x ↦ if x = 4 then -1 else 0
  have hpot : (shortcutNet₁ W hW).IsUnitPotential 0 4 φ := fun x ↦ by
    rw [ResistorNetwork.netCurrent_apply, Fin.sum_univ_five]
    fin_cases x <;> simp [φ, shortcutNet₁, unitDemand_def]
  rw [ResistorNetwork.effectiveResistance_eq_of_isUnitPotential hpot]
  simp [φ]

/-- Pendant bridge edge `{0, 4}` has effective resistance `1` in `shortcutNet₂ W hW`. -/
theorem mpEffectiveResistance_shortcutNet₂_zero_four {W : ℝ} (hW : 0 < W) :
    (shortcutNet₂ W hW).mpEffectiveResistance 0 4 = 1 := by
  rw [ResistorNetwork.mpEffectiveResistance_eq_effectiveResistance_of_connected
    (shortcutNet₂_connected hW)]
  have hmap := ResistorNetwork.effectiveResistance_map (Equiv.swap (2 : Fin 5) 3)
    (shortcutNet₁ W hW) 0 4
  have hswap0 : Equiv.swap (2 : Fin 5) 3 0 = 0 := by decide
  have hswap4 : Equiv.swap (2 : Fin 5) 3 4 = 4 := by decide
  rw [hswap0, hswap4] at hmap
  change ((shortcutNet₁ W hW).map (Equiv.swap 2 3)).effectiveResistance 0 4 = 1
  rw [hmap, ← ResistorNetwork.mpEffectiveResistance_eq_effectiveResistance_of_connected
    (shortcutNet₁_connected hW)]
  exact mpEffectiveResistance_shortcutNet₁_zero_four hW

private lemma one_sub_mul_le_pow {p : ℝ} (hp1 : p ≤ 1) (r : ℕ) :
    1 - (r : ℝ) * p ≤ (1 - p) ^ r := by
  induction r with
  | zero => simp
  | succ k ih =>
    push_cast
    calc 1 - ((k : ℝ) + 1) * p
        ≤ (1 - (k : ℝ) * p) * (1 - p) := by nlinarith [sq_nonneg p]
      _ ≤ (1 - p) ^ k * (1 - p) := mul_le_mul_of_nonneg_right ih (by linarith)
      _ = (1 - p) ^ (k + 1) := (pow_succ (1 - p) k).symm

private lemma not_isSpectralSparsifier_unitStar5_of_miss {r : ℕ}
    {p : Fin (Nat.choose 5 2) → ℝ} {ω : Fin r → Fin (Nat.choose 5 2)}
    (hmiss : ∀ t : Fin r, ω t ≠ (edgeEquiv 5).symm ⟨(0, 1), by decide⟩) (ε : ℝ) :
    ¬ IsSpectralSparsifier unitStar5 (sparsifiedNetwork unitStar5 p ω) ε := by
  intro hsp
  set e₀₁ : Fin (Nat.choose 5 2) := (edgeEquiv 5).symm ⟨(0, 1), by decide⟩
  have he₀₁ : (edgeEquiv 5 e₀₁).1 = (0, 1) := by simp [e₀₁]
  have hcond1 : ∀ v : Fin 5, (sparsifiedNetwork unitStar5 p ω).conductance 1 v = 0 := fun v ↦ by
    fin_cases v
    · rw [(sparsifiedNetwork unitStar5 p ω).conductance_symm]
      change (∑ t : Fin r, _) = 0
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      have hne : ¬ edgeEndpointsMatch (ω t) 0 1 := by
        have hiff := edgeEndpointsMatch_edgeEquiv_iff (ω t) e₀₁
        rw [he₀₁] at hiff
        exact mt hiff.mp (hmiss t)
      simp [hne]
    all_goals
      exact sparsifiedNetwork_conductance_eq_zero_of_eq_zero unitStar5 p ω (by simp [unitStar5])
  let x : Fin 5 → ℝ := Pi.single 1 1
  have hq_tilde : x ⬝ᵥ (sparsifiedNetwork unitStar5 p ω).laplacianMatrix.mulVec x = 0 := by
    rw [(sparsifiedNetwork unitStar5 p ω).dotProduct_laplacianMatrix_mulVec_eq_half_sum_sq]
    have hsum0 : ∑ i : Fin 5, ∑ j : Fin 5,
        (sparsifiedNetwork unitStar5 p ω).conductance i j * (x i - x j) ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hi1 : i = 1
      · subst hi1; simp [hcond1 j]
      · by_cases hj1 : j = 1
        · subst hj1
          rw [(sparsifiedNetwork unitStar5 p ω).conductance_symm, hcond1 i, zero_mul]
        · simp [x, Pi.single_eq_of_ne hi1, Pi.single_eq_of_ne hj1]
    rw [hsum0, mul_zero]
  have hq_star : x ⬝ᵥ unitStar5.laplacianMatrix.mulVec x = 1 := by
    rw [unitStar5.dotProduct_laplacianMatrix_mulVec_eq_half_sum_sq]
    simp only [Fin.sum_univ_five, unitStar5_conductance, x]
    norm_num
  have hhi := (isSpectralSparsifier_iff.mp hsp x).2
  rw [hq_star, hq_tilde, mul_zero] at hhi
  linarith

/-- Positive normalizing total joint-effective-resistance weight for `(shortcutNet₁, shortcutNet₂)`
at any `W > 0` (lower-bounded by `1` via pendant bridge `{0, 4}`). -/
theorem sum_jointERWeight_shortcutNet_ge_one {W : ℝ} (hW : 0 < W) :
    1 ≤ ∑ e' : Fin (Nat.choose 5 2),
      jointERWeight (shortcutNet₁ W hW) (shortcutNet₂ W hW) e' := by
  let e₀₄ : Fin (Nat.choose 5 2) := (edgeEquiv 5).symm ⟨(0, 4), by decide⟩
  have he₀₄ : (edgeEquiv 5 e₀₄).1 = (0, 4) := by simp [e₀₄]
  have hw₀₄ : jointERWeight (shortcutNet₁ W hW) (shortcutNet₂ W hW) e₀₄ = 1 := by
    rw [jointERWeight_def, intersectNetwork_shortcutNet hW, jointEffectiveResistance_def,
      he₀₄]
    simp [mpEffectiveResistance_shortcutNet₁_zero_four hW,
      mpEffectiveResistance_shortcutNet₂_zero_four hW]
  rw [← hw₀₄]
  exact Finset.single_le_sum (fun e' _ ↦ jointERWeight_nonneg _ _ e') (Finset.mem_univ e₀₄)

/-- **Quantitative failure probability bound** for `(shortcutNet₁ W hW, shortcutNet₂ W hW)`: for
every `W > 0`, sample count `r : ℕ`, and distortion parameter `ε : ℝ`, `sparsifiedNetwork` fails to
be an `ε`-spectral sparsifier of `H = intersectNetwork N₁ N₂ = unitStar5` with probability at least
`1 - 2 * r / W`. -/
theorem shortcut_failure_prob_ge {W : ℝ} (hW : 0 < W) (r : ℕ) (ε : ℝ) :
    let N₁ := shortcutNet₁ W hW
    let N₂ := shortcutNet₂ W hW
    let H := intersectNetwork N₁ N₂
    let hZ : 0 < ∑ e' : Fin (Nat.choose 5 2), jointERWeight N₁ N₂ e' :=
      lt_of_lt_of_le zero_lt_one (sum_jointERWeight_shortcutNet_ge_one hW)
    1 - (r : ℝ) * (2 / W) ≤
      (jointERMeasure hZ r).real
        {ω : Fin r → Fin (Nat.choose 5 2) |
          ¬ IsSpectralSparsifier H (sparsifiedNetwork H (jointERProb N₁ N₂) ω) ε} := by
  intro N₁ N₂ H hZ
  let e₀₁ : Fin (Nat.choose 5 2) := (edgeEquiv 5).symm ⟨(0, 1), by decide⟩
  have he₀₁ : (edgeEquiv 5 e₀₁).1 = (0, 1) := by simp [e₀₁]
  have hp_le : jointERProb N₁ N₂ e₀₁ ≤ 2 / W := by
    have hZ1 : 1 ≤ ∑ e' : Fin (Nat.choose 5 2), jointERWeight N₁ N₂ e' :=
      sum_jointERWeight_shortcutNet_ge_one hW
    have hr_le : jointEffectiveResistance N₁ N₂ 0 1 ≤ 2 / W := by
      rw [jointEffectiveResistance_def]
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      have h1 := mpEffectiveResistance_shortcutNet₁_zero_one_le hW
      have h2 := mpEffectiveResistance_shortcutNet₂_zero_one_le hW
      have hnn := N₂.mpEffectiveResistance_nonneg 0 1
      calc N₁.mpEffectiveResistance 0 1 * N₂.mpEffectiveResistance 0 1
          ≤ (2 / W) * (2 / W) := mul_le_mul h1 h2 hnn (by positivity)
        _ = (2 / W) ^ 2 := (sq (2 / W)).symm
    have hw_le : jointERWeight N₁ N₂ e₀₁ ≤ 2 / W := by
      rw [jointERWeight_def, intersectNetwork_shortcutNet hW, he₀₁]
      simpa using hr_le
    rw [jointERProb_def]
    exact (div_le_self (jointERWeight_nonneg N₁ N₂ e₀₁) hZ1).trans hw_le
  have hp1 : jointERProb N₁ N₂ e₀₁ ≤ 1 := by
    rw [jointERProb_def]
    exact div_le_one_of_le₀
      (Finset.single_le_sum (fun e' _ ↦ jointERWeight_nonneg N₁ N₂ e') (Finset.mem_univ e₀₁))
      hZ.le
  let μ₀ := (jointERPMF hZ).toMeasure
  let miss : Set (Fin r → Fin (Nat.choose 5 2)) :=
    Set.univ.pi fun _ : Fin r ↦ ({e₀₁}ᶜ : Set (Fin (Nat.choose 5 2)))
  have hsub : miss ⊆ {ω : Fin r → Fin (Nat.choose 5 2) |
      ¬ IsSpectralSparsifier H (sparsifiedNetwork H (jointERProb N₁ N₂) ω) ε} := by
    intro ω hω
    have hH : H = unitStar5 := intersectNetwork_shortcutNet hW
    rw [Set.mem_ofPred_eq, hH]
    exact not_isSpectralSparsifier_unitStar5_of_miss (fun t ↦ hω t (Set.mem_univ t)) ε
  have hmiss_prob : (jointERMeasure hZ r).real miss = (1 - jointERProb N₁ N₂ e₀₁) ^ r := by
    rw [Measure.real, jointERMeasure_def, Measure.pi_pi, ENNReal.toReal_prod, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    congr 1
    have hcompl : (μ₀ ({e₀₁}ᶜ)).toReal = 1 - (μ₀ {e₀₁}).toReal := by
      have hc := measureReal_compl (μ := μ₀) (MeasurableSet.singleton e₀₁)
      rw [probReal_univ] at hc
      exact hc
    have hsing : (μ₀ {e₀₁}).toReal = jointERProb N₁ N₂ e₀₁ := by
      rw [PMF.toMeasure_apply_singleton _ e₀₁ (MeasurableSet.singleton e₀₁), jointERPMF_toReal]
    rw [hcompl, hsing]
  calc 1 - (r : ℝ) * (2 / W)
      ≤ 1 - (r : ℝ) * jointERProb N₁ N₂ e₀₁ := by
        nlinarith [Nat.cast_nonneg (α := ℝ) r]
    _ ≤ (1 - jointERProb N₁ N₂ e₀₁) ^ r :=
        one_sub_mul_le_pow hp1 r
    _ = (jointERMeasure hZ r).real miss := hmiss_prob.symm
    _ ≤ (jointERMeasure hZ r).real
          {ω : Fin r → Fin (Nat.choose 5 2) |
            ¬ IsSpectralSparsifier H (sparsifiedNetwork H (jointERProb N₁ N₂) ω) ε} :=
        measureReal_mono hsub

/-- **Shortcut counterexample to unguarded joint-effective-resistance intersection sparsification**:
on `5` vertices (where `ε₀ = 3 / 4` satisfies `1 / √5 < ε₀ < 1`), for every sample budget `r : ℕ`
there exist connected 5-vertex networks `N₁, N₂` whose intersection `H = intersectNetwork N₁ N₂` is
connected (`H = unitStar5`) and has positive normalizing weight `hZ`, yet for every `ε : ℝ` (in
particular `ε = 3 / 4`) `IsSpectralSparsifier H (sparsifiedNetwork H (jointERProb N₁ N₂) ω) ε` fails
with probability strictly greater than `1 / 2`. -/
theorem main_thm_shortcut_counterexample (r : ℕ) :
    (1 / Real.sqrt 5 < (3 / 4 : ℝ) ∧ (3 / 4 : ℝ) < 1) ∧
      ∃ (N₁ N₂ : ResistorNetwork (Fin 5))
        (hZ : 0 < ∑ e' : Fin (Nat.choose 5 2), jointERWeight N₁ N₂ e'),
        N₁.Connected ∧ N₂.Connected ∧ (intersectNetwork N₁ N₂).Connected ∧
          ∀ ε : ℝ,
            (1 / 2 : ℝ) <
              (jointERMeasure hZ r).real
                {ω : Fin r → Fin (Nat.choose 5 2) |
                  ¬ IsSpectralSparsifier (intersectNetwork N₁ N₂)
                      (sparsifiedNetwork (intersectNetwork N₁ N₂) (jointERProb N₁ N₂) ω) ε} := by
  have hε_range : 1 / Real.sqrt 5 < (3 / 4 : ℝ) ∧ (3 / 4 : ℝ) < 1 := by
    refine ⟨?_, by norm_num⟩
    have h5 : (0 : ℝ) < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
    rw [div_lt_iff₀ h5]
    have hlt : (4 / 3 : ℝ) < Real.sqrt 5 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4 / 3)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  let W : ℝ := 4 * (r : ℝ) + 5
  have hW : 0 < W := by positivity
  refine ⟨hε_range, shortcutNet₁ W hW, shortcutNet₂ W hW,
    lt_of_lt_of_le zero_lt_one (sum_jointERWeight_shortcutNet_ge_one hW),
    shortcutNet₁_connected hW, shortcutNet₂_connected hW,
    (intersectNetwork_shortcutNet hW).symm ▸ unitStar5_connected, fun ε ↦ ?_⟩
  have hge := shortcut_failure_prob_ge hW r ε
  have hgt : (1 / 2 : ℝ) < 1 - (r : ℝ) * (2 / W) := by
    have hWne : W ≠ 0 := hW.ne'
    rw [show 1 - (r : ℝ) * (2 / W) = (W - 2 * (r : ℝ)) / W by field_simp [hWne]]
    rw [lt_div_iff₀ hW]
    dsimp only [W]
    linarith [Nat.cast_nonneg (α := ℝ) r]
  exact lt_of_lt_of_le hgt hge

end ShortcutCounterexample

end Papers.arxiv_2610_29466

end
