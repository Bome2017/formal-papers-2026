module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiting Wang, "On the hitting time of
   Hamiltonicity in bipartite Dirac graphs", arXiv:2606.11992v1, https://arxiv.org/abs/2606.11992.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_11992.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Combinatorics.SimpleGraph.Paths
import Papers.arxiv_2606_11992.HittingTimeWindow
import Papers.arxiv_2606_11992.Inequalities
import Papers.arxiv_2606_11992.RandomModels
import Papers.arxiv_2606_11992.HypergeometricTail
import Papers.arxiv_2606_11992.SmallPropertiesWindow
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Typical Structural Properties of the Hitting-Time Graph `G_τ`

This module formalizes Lemma 3.3 of arXiv:2606.11992v1 (*On the
hitting time of Hamiltonicity in bipartite Dirac graphs*, Yiting Wang):

For a balanced bipartite graph `G` on `2n` vertices with `δ(G) ≥ (1/2 + ε)n` (`0 < ε`) and
sufficiently small `ξ > 0`, with high probability the hitting-time graph `G_τ` (`τ = τ_2(G)`)
satisfies:
1. `Δ(G_τ) ≤ 20 log n`,
2. `|SMALL(G_τ)| ≤ n^{(1 - ε)/2}`, where `SMALL(H) = {v ∈ V : deg_H(v) ≤ ξ log n}`,
3. No vertex `u ∈ SMALL(G_τ)` lies on a cycle of length at most `4` in `G_τ`, and
4. No two distinct vertices `u, v ∈ SMALL(G_τ)` are joined by a path of length at most `4` in `G_τ`.

## Main declarations

* `Papers.«arxiv-2606.11992».HasSmallProperties`: conjunction of the four typical properties of
  Lemma 3.3.
* `Papers.«arxiv-2606.11992».small_property`: Lemma 3.3.

## Source correspondence

* `arxiv__1_.tex` (Section 3.2, lines 411–483).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_11992

open Filter Finset MeasureTheory ProbabilityTheory Real SimpleGraph
open scoped ENNReal NNReal ProbabilityTheory Topology

/-! ### 1. Definition of the Four Typical Properties of `G_τ` -/

section DefsSmall

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The four typical structural properties of `H = G_τ` from Lemma 3.3:
1. `Δ(H) ≤ 20 log n`,
2. `|SMALL(H)| ≤ n^{(1 - ε)/2}`,
3. No vertex `u ∈ SMALL(H)` lies on a cycle of length at most `4` in `H`,
4. No two distinct vertices `u, v ∈ SMALL(H)` are joined by a path of length at most `4` in `H`. -/
def HasSmallProperties (H : SimpleGraph V) (n : ℕ) (ε ξ : ℝ) : Prop :=
  (maxDeg H : ℝ) ≤ 20 * Real.log (n : ℝ) ∧
  (#(smallVertices H ξ n) : ℝ) ≤ (n : ℝ) ^ ((1 - ε) / 2) ∧
  (∀ u ∈ smallVertices H ξ n, ∀ (c : H.Walk u u), c.IsCycle → ¬ c.length ≤ 4) ∧
  (∀ u ∈ smallVertices H ξ n, ∀ v ∈ smallVertices H ξ n, u ≠ v →
    ∀ (p : H.Walk u v), p.IsPath → ¬ p.length ≤ 4)

end DefsSmall

/-! ### 2. Properties 3 and 4: Bounded-Length Cycles and Paths Through `SMALL(G_τ)` -/

/-- Discrete measurable space on permutations of `edgeFin G`. -/
local instance instMeasurableSpacePermEdgeFinSmall {V : Type*} [Fintype V] (G : SimpleGraph V) :
    MeasurableSpace (Equiv.Perm (edgeFin G)) := ⊤

section BoundedCyclesAndPaths

private lemma single_term_one_vertex_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {n : ℕ} {ε ξ : ℝ} (W : HittingWindowBounds G n ε ξ)
    (u : V) {s₁ s₂ i : ℕ} (hs : s₁ + s₂ ≤ 4) (hsi : s₁ ≤ i) (hit : i ≤ W.t) :
    ((deg G u - s₁).choose (i - s₁) : ℝ) *
        ((edgeCount G - deg G u - s₂).choose (W.mMinus - i - s₂) : ℝ) /
        ((edgeCount G).choose W.mMinus : ℝ) ≤
      Real.exp 2 * (6 * Real.log (n : ℝ) / (n : ℝ)) ^ (s₁ + s₂) *
        ((deg G u).choose i : ℝ) * (W.pMinus : ℝ) ^ i *
        (1 - (W.pMinus : ℝ)) ^ (deg G u - i) := by
  obtain ⟨M, hM_def⟩ : ∃ M : ℕ, edgeCount G = M := ⟨_, rfl⟩
  obtain ⟨m₁, hm₁_def⟩ : ∃ m₁ : ℕ, W.mMinus = m₁ := ⟨_, rfl⟩
  obtain ⟨p₁, hp₁_def⟩ : ∃ p₁ : ℝ, (W.pMinus : ℝ) = p₁ := ⟨_, rfl⟩
  obtain ⟨d_u, hdu_def⟩ : ∃ d_u : ℕ, deg G u = d_u := ⟨_, rfl⟩
  have hn10_r : (10 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr W.hn10
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hp0 : 0 ≤ p₁ := hp₁_def ▸ W.pMinus.2.1
  have hq0 : 0 ≤ 1 - p₁ := hp₁_def ▸ sub_nonneg.mpr W.pMinus.2.2
  have hr_nn : 0 ≤ 6 * Real.log (n : ℝ) / (n : ℝ) := by have := W.hlog_ge2; positivity
  obtain ⟨hdu_pos, hdu_lb, hdu_ub⟩ := W.hdeg_bounds u
  have hG_pos : 1 ≤ M := hM_def ▸ W.hG_pos
  have hec_lb : (1 / 2) * (n : ℝ) ^ 2 ≤ (M : ℝ) := hM_def ▸ W.hec_lb
  have hm1_M : m₁ ≤ M := hm₁_def ▸ hM_def ▸ (W.hm12.trans W.hm2M)
  have hm1_le_halfM : (m₁ : ℝ) ≤ (M : ℝ) / 2 := hm₁_def ▸ hM_def ▸ W.hm1_le_halfM
  have hpMinus_eq : p₁ = (m₁ : ℝ) / (M : ℝ) := by
    rw [← hp₁_def, ← hm₁_def, ← hM_def, W.hpMinus_def]
  have hp_half : p₁ ≤ 1 / 2 := hp₁_def ▸ W.hp_half
  have hp_ub : p₁ ≤ Real.log (n : ℝ) / (n : ℝ) := hp₁_def ▸ W.hp_ub
  have hquad_n : 2 * p₁ ^ 2 * (n : ℝ) ≤ 1 := hp₁_def ▸ W.hquad_n
  have hexp_rem1 : 2 * (n : ℝ) * ((W.t : ℝ) / (M : ℝ)) ≤ 1 := hM_def ▸ W.hexp_rem1
  have hi_m1 : i + 10 ≤ m₁ := by have := W.ht_le_m1; omega
  have hexp2_helper : ∀ k : ℕ, (k : ℝ) ≤ (n : ℝ) →
      Real.exp (-p₁ * (k : ℝ)) ≤ Real.exp 1 * (1 - p₁) ^ k := by
    intro k hk
    have hsq : 0 ≤ p₁ ^ 2 := sq_nonneg p₁
    have h := exp_neg_mul_le_exp_mul_one_sub_pow W.hp_half k
      (by rw [hp₁_def]; nlinarith only [hk, hquad_n, hsq])
    rwa [hp₁_def] at h
  rw [hM_def, hm₁_def, hp₁_def, hdu_def] at *
  have hdu_ge4 : 4 ≤ d_u := by
    by_contra hlt
    have hle3 : (d_u : ℝ) ≤ 3 := by exact_mod_cast (by omega : d_u ≤ 3)
    linarith only [hdu_lb, hn10_r, hle3]
  by_cases hdu_lt : d_u < i
  · rw [Nat.choose_eq_zero_of_lt (by omega : d_u - s₁ < i - s₁), Nat.cast_zero,
      zero_mul, zero_div]; positivity
  · push Not at hdu_lt
    have hdu_le_n_r : (d_u : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hdu_ub
    have hM_ge_5n : 5 * (n : ℝ) ≤ (M : ℝ) := by nlinarith only [hec_lb, hn10_r]
    have hdu_le_M : d_u ≤ M := (Nat.cast_le (α := ℝ)).mp
      (by linarith only [hdu_le_n_r, hM_ge_5n, hn10_r])
    have hM'_ge_half : (M : ℝ) / 2 ≤ ((M - d_u : ℕ) : ℝ) := by
      rw [Nat.cast_sub hdu_le_M]; linarith only [hdu_le_n_r, hM_ge_5n, hn10_r]
    have hM'_pos : 1 ≤ M - d_u := by
      by_contra h0
      have hle0 : ((M - d_u : ℕ) : ℝ) = 0 := by exact_mod_cast (by omega : M - d_u = 0)
      linarith only [hM'_ge_half, hM_ge_5n, hn10_r, hle0]
    have hm'_M' : m₁ - i ≤ M - d_u := by
      refine (Nat.cast_le (α := ℝ)).mp ?_
      rw [Nat.cast_sub (by omega)]
      have hi_nn : (0 : ℝ) ≤ (i : ℝ) := by positivity
      linarith only [hm1_le_halfM, hM'_ge_half, hi_nn]
    have hs₂_m' : s₂ ≤ m₁ - i := by omega
    have hf1 : ((d_u - s₁).choose (i - s₁) : ℝ) ≤
        (d_u.choose i : ℝ) * (6 * Real.log (n : ℝ) / (n : ℝ)) ^ s₁ := by
      refine (choose_sub_both_le_choose_mul_pow hdu_pos hsi hdu_lt).trans ?_
      refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ s₁) (by positivity)
      rw [div_le_div_iff₀ (by positivity) hn_pos]
      have hi_r : (i : ℝ) ≤ (W.t : ℝ) := Nat.cast_le.mpr hit
      nlinarith only [hi_r, W.ht_le_log, W.hlog_ge2, hdu_lb, hn_pos]
    have hf2 : ((M - d_u - s₂).choose (m₁ - i - s₂) : ℝ) ≤
        ((M - d_u).choose (m₁ - i) : ℝ) * (6 * Real.log (n : ℝ) / (n : ℝ)) ^ s₂ := by
      refine (choose_sub_both_le_choose_mul_pow hM'_pos hs₂_m' hm'_M').trans ?_
      refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ s₂) (by positivity)
      have hm'_le : ((m₁ - i : ℕ) : ℝ) ≤ (Real.log (n : ℝ) / (n : ℝ)) * (M : ℝ) := by
        rw [Nat.cast_sub (by omega)]
        have hM_ne : (M : ℝ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
        have h1 : (m₁ : ℝ) = p₁ * (M : ℝ) := by rw [hpMinus_eq, div_mul_cancel₀ _ hM_ne]
        have hM_nn : (0 : ℝ) ≤ (M : ℝ) := by positivity
        have hi_nn : (0 : ℝ) ≤ (i : ℝ) := by positivity
        nlinarith only [h1, hp_ub, hM_nn, hi_nn]
      calc
        ((m₁ - i : ℕ) : ℝ) / ((M - d_u : ℕ) : ℝ)
            ≤ ((Real.log (n : ℝ) / (n : ℝ)) * (M : ℝ)) / ((M : ℝ) / 2) :=
              div_le_div₀ (by positivity) hm'_le (by linarith only [hM_ge_5n, hn10_r]) hM'_ge_half
        _ = 2 * Real.log (n : ℝ) / (n : ℝ) := by
              rw [div_mul_eq_mul_div, div_div,
                div_eq_div_iff (mul_ne_zero hn_pos.ne' (by linarith only [hM_ge_5n, hn10_r]))
                  hn_pos.ne']; ring
        _ ≤ 6 * Real.log (n : ℝ) / (n : ℝ) := by have := W.hlog_ge2; gcongr; norm_num
    have hMi_pos : 1 ≤ M - i := by omega
    have hsum_Mi : (d_u - i) + (m₁ - i) ≤ M - i := by
      have h1 : m₁ ≤ M - d_u := (Nat.cast_le (α := ℝ)).mp (hm1_le_halfM.trans hM'_ge_half); omega
    have hf3 : ((M - d_u).choose (m₁ - i) : ℝ) ≤
        (M.choose m₁ : ℝ) * (Real.exp 2 * p₁ ^ i * (1 - p₁) ^ (d_u - i)) := by
      have hc1 : ((M - d_u).choose (m₁ - i) : ℝ) ≤
          ((M - i).choose (m₁ - i) : ℝ) *
            Real.exp (-((d_u - i : ℕ) : ℝ) * ((m₁ - i : ℕ) : ℝ) / ((M - i : ℕ) : ℝ)) := by
        rw [show M - d_u = (M - i) - (d_u - i) by omega]
        exact choose_sub_left_le_choose_mul_exp hMi_pos hsum_Mi
      have hc2 : ((M - i).choose (m₁ - i) : ℝ) ≤ (M.choose m₁ : ℝ) * p₁ ^ i := by
        have := choose_sub_both_le_choose_mul_pow hG_pos (by omega : i ≤ m₁) hm1_M
        rwa [← hpMinus_eq] at this
      have hexp1 : Real.exp (-((d_u - i : ℕ) : ℝ) * ((m₁ - i : ℕ) : ℝ) /
          ((M - i : ℕ) : ℝ)) ≤
          Real.exp 1 * Real.exp (-p₁ * ((d_u - i : ℕ) : ℝ)) := by
        rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
        have hMi_le_M : ((M - i : ℕ) : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr (Nat.sub_le M i)
        have hMi_rpos : (0 : ℝ) < ((M - i : ℕ) : ℝ) := Nat.cast_pos.mpr hMi_pos
        have hratio_ge : ((m₁ - i : ℕ) : ℝ) / (M : ℝ) ≤
            ((m₁ - i : ℕ) : ℝ) / ((M - i : ℕ) : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) hMi_rpos hMi_le_M
        have hdiff_eq : ((m₁ - i : ℕ) : ℝ) / (M : ℝ) = p₁ - (i : ℝ) / (M : ℝ) := by
          rw [Nat.cast_sub (by omega), sub_div, ← hpMinus_eq]
        have hprod_le : ((d_u - i : ℕ) : ℝ) * (((m₁ - i : ℕ) : ℝ) / (M : ℝ)) ≤
            ((d_u - i : ℕ) : ℝ) * (((m₁ - i : ℕ) : ℝ) / ((M - i : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hratio_ge (by positivity)
        have hrem : ((d_u - i : ℕ) : ℝ) * ((i : ℝ) / (M : ℝ)) ≤ 1 := by
          have hd_le : ((d_u - i : ℕ) : ℝ) ≤ (n : ℝ) :=
            (Nat.cast_le.mpr (Nat.sub_le _ _)).trans hdu_le_n_r
          have hi_le : (i : ℝ) / (M : ℝ) ≤ (W.t : ℝ) / (M : ℝ) :=
            div_le_div_of_nonneg_right (Nat.cast_le.mpr hit) (by positivity)
          have hiM_nn : 0 ≤ (i : ℝ) / (M : ℝ) := by positivity
          have hd_nn : 0 ≤ ((d_u - i : ℕ) : ℝ) := by positivity
          nlinarith only [hd_le, hi_le, hexp_rem1, hiM_nn, hd_nn, hn_pos]
        have hneg_div : -((d_u - i : ℕ) : ℝ) * ((m₁ - i : ℕ) : ℝ) / ((M - i : ℕ) : ℝ) =
            -(((d_u - i : ℕ) : ℝ) * (((m₁ - i : ℕ) : ℝ) / ((M - i : ℕ) : ℝ))) := by ring
        rw [hneg_div]
        rw [hdiff_eq, mul_sub] at hprod_le
        linarith only [hprod_le, hrem]
      have hexp2 : Real.exp (-p₁ * ((d_u - i : ℕ) : ℝ)) ≤
          Real.exp 1 * (1 - p₁) ^ (d_u - i) :=
        hexp2_helper (d_u - i) ((Nat.cast_le.mpr (Nat.sub_le _ _)).trans hdu_le_n_r)
      have hexp_comb : Real.exp 1 * Real.exp 1 = Real.exp 2 := by rw [← Real.exp_add]; norm_num
      calc
        ((M - d_u).choose (m₁ - i) : ℝ)
            ≤ ((M - i).choose (m₁ - i) : ℝ) *
                Real.exp (-((d_u - i : ℕ) : ℝ) * ((m₁ - i : ℕ) : ℝ) /
                  ((M - i : ℕ) : ℝ)) := hc1
        _ ≤ ((M.choose m₁ : ℝ) * p₁ ^ i) *
              (Real.exp 1 * (Real.exp 1 * (1 - p₁) ^ (d_u - i))) := by
              refine mul_le_mul hc2 (hexp1.trans ?_) (Real.exp_pos _).le (by positivity)
              exact mul_le_mul_of_nonneg_left hexp2 (Real.exp_pos 1).le
        _ = (M.choose m₁ : ℝ) *
              ((Real.exp 1 * Real.exp 1) * p₁ ^ i * (1 - p₁) ^ (d_u - i)) := by ring
        _ = (M.choose m₁ : ℝ) * (Real.exp 2 * p₁ ^ i * (1 - p₁) ^ (d_u - i)) := by
              rw [hexp_comb]
    rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.choose_pos hm1_M))]
    calc
      ((d_u - s₁).choose (i - s₁) : ℝ) * ((M - d_u - s₂).choose (m₁ - i - s₂) : ℝ)
          ≤ ((d_u.choose i : ℝ) * (6 * Real.log (n : ℝ) / (n : ℝ)) ^ s₁) *
              (((M - d_u).choose (m₁ - i) : ℝ) *
                (6 * Real.log (n : ℝ) / (n : ℝ)) ^ s₂) :=
            mul_le_mul hf1 hf2 (by positivity) (by positivity)
      _ = ((d_u.choose i : ℝ) * (6 * Real.log (n : ℝ) / (n : ℝ)) ^ (s₁ + s₂)) *
            ((M - d_u).choose (m₁ - i) : ℝ) := by rw [pow_add]; ring
      _ ≤ ((d_u.choose i : ℝ) * (6 * Real.log (n : ℝ) / (n : ℝ)) ^ (s₁ + s₂)) *
            ((M.choose m₁ : ℝ) * (Real.exp 2 * p₁ ^ i * (1 - p₁) ^ (d_u - i))) :=
            mul_le_mul_of_nonneg_left hf3 (by positivity)
      _ = Real.exp 2 * (6 * Real.log (n : ℝ) / (n : ℝ)) ^ (s₁ + s₂) *
            (d_u.choose i : ℝ) * p₁ ^ i * (1 - p₁) ^ (d_u - i) *
            (M.choose m₁ : ℝ) := by ring

private lemma single_term_two_vertices_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {n : ℕ} {ε ξ : ℝ} (W : HittingWindowBounds G n ε ξ)
    {u v : V} (huv : u ≠ v) {s₁ s₂ s₃ i j : ℕ}
    (hs : s₁ + s₂ + s₃ ≤ 4) (hsi : s₁ ≤ i) (hit : i ≤ W.t) (hsj : s₂ ≤ j) (hjt : j ≤ W.t) :
    let Iu := (edgeFin G).filter fun e ↦ u ∈ e
    let Iv := (edgeFin G).filter fun e ↦ v ∈ e
    let Iv' := Iv \ Iu
    ((deg G u - s₁).choose (i - s₁) : ℝ) * ((#Iv' - s₂).choose (j - s₂) : ℝ) *
        ((edgeCount G - deg G u - #Iv' - s₃).choose (W.mMinus - i - j - s₃) : ℝ) /
        ((edgeCount G).choose W.mMinus : ℝ) ≤
      Real.exp 4 * (6 * Real.log (n : ℝ) / (n : ℝ)) ^ (s₁ + s₂ + s₃) *
        (((deg G u).choose i : ℝ) * (W.pMinus : ℝ) ^ i *
          (1 - (W.pMinus : ℝ)) ^ (deg G u - i)) *
        (((#Iv').choose j : ℝ) * (W.pMinus : ℝ) ^ j *
          (1 - (W.pMinus : ℝ)) ^ (#Iv' - j)) := by
  intro Iu Iv Iv'
  have hIv'_b := W.hIv'_bounds u v huv
  dsimp only at hIv'_b
  obtain ⟨M, hM_def⟩ : ∃ M : ℕ, edgeCount G = M := ⟨_, rfl⟩
  obtain ⟨m₁, hm₁_def⟩ : ∃ m₁ : ℕ, W.mMinus = m₁ := ⟨_, rfl⟩
  obtain ⟨p₁, hp₁_def⟩ : ∃ p₁ : ℝ, (W.pMinus : ℝ) = p₁ := ⟨_, rfl⟩
  obtain ⟨d_u, hdu_def⟩ : ∃ d_u : ℕ, deg G u = d_u := ⟨_, rfl⟩
  obtain ⟨k_v, hkv_def⟩ : ∃ k_v : ℕ, #Iv' = k_v := ⟨_, rfl⟩
  have hn10_r : (10 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr W.hn10
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hp0 : 0 ≤ p₁ := hp₁_def ▸ W.pMinus.2.1
  have hq0 : 0 ≤ 1 - p₁ := hp₁_def ▸ sub_nonneg.mpr W.pMinus.2.2
  have hr_nn : 0 ≤ 6 * Real.log (n : ℝ) / (n : ℝ) := by have := W.hlog_ge2; positivity
  obtain ⟨hdu_pos, hdu_lb, hdu_ub⟩ := W.hdeg_bounds u
  have hIv'_lb : (1 / 3) * (n : ℝ) ≤ (k_v : ℝ) := hkv_def ▸ hIv'_b.2.1
  have hIv'_ub : k_v ≤ n := hkv_def ▸ hIv'_b.2.2
  have hG_pos : 1 ≤ M := hM_def ▸ W.hG_pos
  have hec_lb : (1 / 2) * (n : ℝ) ^ 2 ≤ (M : ℝ) := hM_def ▸ W.hec_lb
  have hm1_M : m₁ ≤ M := hm₁_def ▸ hM_def ▸ (W.hm12.trans W.hm2M)
  have hm1_le_halfM : (m₁ : ℝ) ≤ (M : ℝ) / 2 := hm₁_def ▸ hM_def ▸ W.hm1_le_halfM
  have hpMinus_eq : p₁ = (m₁ : ℝ) / (M : ℝ) := by
    rw [← hp₁_def, ← hm₁_def, ← hM_def, W.hpMinus_def]
  have hp_half : p₁ ≤ 1 / 2 := hp₁_def ▸ W.hp_half
  have hp_ub : p₁ ≤ Real.log (n : ℝ) / (n : ℝ) := hp₁_def ▸ W.hp_ub
  have hquad_n : 2 * p₁ ^ 2 * (n : ℝ) ≤ 1 := hp₁_def ▸ W.hquad_n
  have hexp_rem1 : 2 * (n : ℝ) * ((W.t : ℝ) / (M : ℝ)) ≤ 1 := hM_def ▸ W.hexp_rem1
  have ht_m1 : W.t + 10 ≤ m₁ := hm₁_def ▸ W.ht_le_m1
  have hm1_ge100 : 100 ≤ m₁ := hm₁_def ▸ W.hm1_ge_100
  have hm1_floor_eq : m₁ = Nat.floor ((Real.log (n : ℝ) / (n : ℝ)) * (M : ℝ)) := by
    rw [← hm₁_def, ← hM_def, W.hmMinus_def]
  have hexp2_helper : ∀ k : ℕ, (k : ℝ) ≤ (n : ℝ) →
      Real.exp (-p₁ * (k : ℝ)) ≤ Real.exp 1 * (1 - p₁) ^ k := by
    intro k hk
    have hsq : 0 ≤ p₁ ^ 2 := sq_nonneg p₁
    have h := exp_neg_mul_le_exp_mul_one_sub_pow W.hp_half k
      (by rw [hp₁_def]; nlinarith only [hk, hquad_n, hsq])
    rwa [hp₁_def] at h
  clear hIv'_b
  rw [hM_def, hm₁_def, hp₁_def, hdu_def, hkv_def] at *
  have hdu_ge4 : 4 ≤ d_u := by
    by_contra hlt
    have hle3 : (d_u : ℝ) ≤ 3 := by exact_mod_cast (by omega : d_u ≤ 3)
    linarith only [hdu_lb, hn10_r, hle3]
  have hIv'_ge4 : 4 ≤ k_v := by
    by_contra hlt
    have hle3 : (k_v : ℝ) ≤ 3 := by exact_mod_cast (by omega : k_v ≤ 3)
    linarith only [hIv'_lb, hn10_r, hle3]
  by_cases hlt_deg : d_u < i ∨ k_v < j
  · rcases hlt_deg with h1 | h2
    · rw [Nat.choose_eq_zero_of_lt (by omega : d_u - s₁ < i - s₁), Nat.cast_zero,
        zero_mul, zero_mul, zero_div]; positivity
    · rw [Nat.choose_eq_zero_of_lt (by omega : k_v - s₂ < j - s₂), Nat.cast_zero,
        mul_zero, zero_mul, zero_div]; positivity
  · push Not at hlt_deg
    obtain ⟨hi_du, hj_Iv'⟩ := hlt_deg
    have hdu_le_n_r : (d_u : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hdu_ub
    have hIv'_le_n_r : (k_v : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hIv'_ub
    have hIv'_pos : 1 ≤ k_v := by omega
    have hM_ge_5n : 5 * (n : ℝ) ≤ (M : ℝ) := by nlinarith only [hec_lb, hn10_r]
    have hM''_ge_half : (M : ℝ) / 2 ≤ ((M - d_u - k_v : ℕ) : ℝ) := by
      have hle : d_u + k_v ≤ M := (Nat.cast_le (α := ℝ)).mp
        (by push_cast; linarith only [hdu_le_n_r, hIv'_le_n_r, hM_ge_5n, hn10_r])
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      linarith only [hdu_le_n_r, hIv'_le_n_r, hM_ge_5n, hn10_r]
    have hM''_pos : 1 ≤ M - d_u - k_v := by
      by_contra h0
      have hle0 : ((M - d_u - k_v : ℕ) : ℝ) = 0 := by
        exact_mod_cast (by omega : M - d_u - k_v = 0)
      linarith only [hM''_ge_half, hM_ge_5n, hn10_r, hle0]
    have hij_m1_gap : i + j + 4 ≤ m₁ := by
      have hi_r : (i : ℝ) ≤ (W.t : ℝ) := Nat.cast_le.mpr hit
      have hj_r : (j : ℝ) ≤ (W.t : ℝ) := Nat.cast_le.mpr hjt
      have ht_r : (W.t : ℝ) ≤ Real.log (n : ℝ) := W.ht_le_log
      have hm1_lb : (1 / 2) * (n : ℝ) * Real.log (n : ℝ) - 1 ≤ (m₁ : ℝ) := by
        have hfl := hm1_floor_eq ▸
          Nat.sub_one_lt_floor ((Real.log (n : ℝ) / (n : ℝ)) * (M : ℝ))
        have hprod : (1 / 2) * (n : ℝ) * Real.log (n : ℝ) ≤
            (Real.log (n : ℝ) / (n : ℝ)) * (M : ℝ) := by
          have h1 : (Real.log (n : ℝ) / (n : ℝ)) * ((1 / 2) * (n : ℝ) ^ 2) =
              (1 / 2) * (n : ℝ) * Real.log (n : ℝ) := by
            rw [div_mul_eq_mul_div, div_eq_iff hn_pos.ne']; ring
          have hdiv_nn : 0 ≤ Real.log (n : ℝ) / (n : ℝ) := by have := W.hlog_ge2; positivity
          nlinarith only [h1, hec_lb, hdiv_nn]
        linarith only [hfl, hprod]
      exact (Nat.cast_le (α := ℝ)).mp
        (by push_cast; nlinarith only [hi_r, hj_r, ht_r, hm1_lb, hn10_r, W.hlog_ge2])
    have hm''_M'' : m₁ - i - j ≤ M - d_u - k_v := by
      refine (Nat.cast_le (α := ℝ)).mp ?_
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      have hi_nn : (0 : ℝ) ≤ (i : ℝ) := by positivity
      have hj_nn : (0 : ℝ) ≤ (j : ℝ) := by positivity
      linarith only [hm1_le_halfM, hM''_ge_half, hi_nn, hj_nn]
    have hs₃_m'' : s₃ ≤ m₁ - i - j := by omega
    have hf1 : ((d_u - s₁).choose (i - s₁) : ℝ) ≤
        (d_u.choose i : ℝ) * (6 * Real.log (n : ℝ) / (n : ℝ)) ^ s₁ := by
      refine (choose_sub_both_le_choose_mul_pow hdu_pos hsi hi_du).trans ?_
      refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ s₁) (by positivity)
      rw [div_le_div_iff₀ (by positivity) hn_pos]
      have hi_r : (i : ℝ) ≤ (W.t : ℝ) := Nat.cast_le.mpr hit
      nlinarith only [hi_r, W.ht_le_log, W.hlog_ge2, hdu_lb, hn_pos]
    have hf2 : ((k_v - s₂).choose (j - s₂) : ℝ) ≤
        (k_v.choose j : ℝ) * (6 * Real.log (n : ℝ) / (n : ℝ)) ^ s₂ := by
      refine (choose_sub_both_le_choose_mul_pow hIv'_pos hsj hj_Iv').trans ?_
      refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ s₂) (by positivity)
      rw [div_le_div_iff₀ (by positivity) hn_pos]
      have hj_r : (j : ℝ) ≤ (W.t : ℝ) := Nat.cast_le.mpr hjt
      nlinarith only [hj_r, W.ht_le_log, W.hlog_ge2, hIv'_lb, hn_pos]
    have hf3 : ((M - d_u - k_v - s₃).choose (m₁ - i - j - s₃) : ℝ) ≤
        ((M - d_u - k_v).choose (m₁ - i - j) : ℝ) *
          (6 * Real.log (n : ℝ) / (n : ℝ)) ^ s₃ := by
      refine (choose_sub_both_le_choose_mul_pow hM''_pos hs₃_m'' hm''_M'').trans ?_
      refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ s₃) (by positivity)
      have hm''_le : ((m₁ - i - j : ℕ) : ℝ) ≤ (Real.log (n : ℝ) / (n : ℝ)) * (M : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
        have hM_ne : (M : ℝ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
        have h1 : (m₁ : ℝ) = p₁ * (M : ℝ) := by rw [hpMinus_eq, div_mul_cancel₀ _ hM_ne]
        have hM_nn : (0 : ℝ) ≤ (M : ℝ) := by positivity
        have hi_nn : (0 : ℝ) ≤ (i : ℝ) := by positivity
        have hj_nn : (0 : ℝ) ≤ (j : ℝ) := by positivity
        nlinarith only [h1, hp_ub, hM_nn, hi_nn, hj_nn]
      calc
        ((m₁ - i - j : ℕ) : ℝ) / ((M - d_u - k_v : ℕ) : ℝ)
            ≤ ((Real.log (n : ℝ) / (n : ℝ)) * (M : ℝ)) / ((M : ℝ) / 2) :=
              div_le_div₀ (by positivity) hm''_le (by linarith only [hM_ge_5n, hn10_r]) hM''_ge_half
        _ = 2 * Real.log (n : ℝ) / (n : ℝ) := by
              rw [div_mul_eq_mul_div, div_div,
                div_eq_div_iff (mul_ne_zero hn_pos.ne' (by linarith only [hM_ge_5n, hn10_r]))
                  hn_pos.ne']; ring
        _ ≤ 6 * Real.log (n : ℝ) / (n : ℝ) := by have := W.hlog_ge2; gcongr; norm_num
    have hij_m1 : i + j ≤ m₁ := by omega
    have hMij_pos : 1 ≤ M - (i + j) := by omega
    have hsum_Mij : ((d_u - i) + (k_v - j)) + (m₁ - (i + j)) ≤ M - (i + j) := by
      have h1 : m₁ ≤ M - d_u - k_v :=
        (Nat.cast_le (α := ℝ)).mp (hm1_le_halfM.trans hM''_ge_half); omega
    have hf4 : ((M - d_u - k_v).choose (m₁ - i - j) : ℝ) ≤
        (M.choose m₁ : ℝ) *
          (Real.exp 4 * (p₁ ^ i * (1 - p₁) ^ (d_u - i)) *
            (p₁ ^ j * (1 - p₁) ^ (k_v - j))) := by
      have hc1 : ((M - d_u - k_v).choose (m₁ - i - j) : ℝ) ≤
          ((M - (i + j)).choose (m₁ - (i + j)) : ℝ) *
            Real.exp (-(((d_u - i) + (k_v - j) : ℕ) : ℝ) *
              ((m₁ - (i + j) : ℕ) : ℝ) / ((M - (i + j) : ℕ) : ℝ)) := by
        rw [show M - d_u - k_v = (M - (i + j)) - ((d_u - i) + (k_v - j)) by omega,
          show m₁ - i - j = m₁ - (i + j) by omega]
        exact choose_sub_left_le_choose_mul_exp hMij_pos hsum_Mij
      have hc2 : ((M - (i + j)).choose (m₁ - (i + j)) : ℝ) ≤
          (M.choose m₁ : ℝ) * p₁ ^ (i + j) := by
        have := choose_sub_both_le_choose_mul_pow hG_pos hij_m1 hm1_M
        rwa [← hpMinus_eq] at this
      have hexp1 : Real.exp (-(((d_u - i) + (k_v - j) : ℕ) : ℝ) *
          ((m₁ - (i + j) : ℕ) : ℝ) / ((M - (i + j) : ℕ) : ℝ)) ≤
          Real.exp 2 *
            (Real.exp (-p₁ * ((d_u - i : ℕ) : ℝ)) *
              Real.exp (-p₁ * ((k_v - j : ℕ) : ℝ))) := by
        rw [← Real.exp_add, ← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
        have hMij_le_M : ((M - (i + j) : ℕ) : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr (Nat.sub_le _ _)
        have hMij_rpos : (0 : ℝ) < ((M - (i + j) : ℕ) : ℝ) := Nat.cast_pos.mpr hMij_pos
        have hratio_ge : ((m₁ - (i + j) : ℕ) : ℝ) / (M : ℝ) ≤
            ((m₁ - (i + j) : ℕ) : ℝ) / ((M - (i + j) : ℕ) : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) hMij_rpos hMij_le_M
        have hdiff_eq : ((m₁ - (i + j) : ℕ) : ℝ) / (M : ℝ) = p₁ - ((i + j : ℕ) : ℝ) / (M : ℝ) := by
          rw [Nat.cast_sub hij_m1, sub_div, ← hpMinus_eq]
        have hprod_le : (((d_u - i) + (k_v - j) : ℕ) : ℝ) *
            (((m₁ - (i + j) : ℕ) : ℝ) / (M : ℝ)) ≤
            (((d_u - i) + (k_v - j) : ℕ) : ℝ) *
              (((m₁ - (i + j) : ℕ) : ℝ) / ((M - (i + j) : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hratio_ge (by positivity)
        have hrem : (((d_u - i) + (k_v - j) : ℕ) : ℝ) *
            (((i + j : ℕ) : ℝ) / (M : ℝ)) ≤ 2 := by
          have hs_le : (((d_u - i) + (k_v - j) : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
            push_cast
            have h1 : ((d_u - i : ℕ) : ℝ) ≤ (n : ℝ) :=
              (Nat.cast_le.mpr (Nat.sub_le _ _)).trans hdu_le_n_r
            have h2 : ((k_v - j : ℕ) : ℝ) ≤ (n : ℝ) :=
              (Nat.cast_le.mpr (Nat.sub_le _ _)).trans hIv'_le_n_r
            linarith only [h1, h2]
          have hij_le : ((i + j : ℕ) : ℝ) / (M : ℝ) ≤ 2 * ((W.t : ℝ) / (M : ℝ)) := by
            rw [← mul_div_assoc]; refine div_le_div_of_nonneg_right ?_ (by positivity)
            push_cast
            have h1 : (i : ℝ) ≤ (W.t : ℝ) := Nat.cast_le.mpr hit
            have h2 : (j : ℝ) ≤ (W.t : ℝ) := Nat.cast_le.mpr hjt
            linarith only [h1, h2]
          have hijM_nn : 0 ≤ ((i + j : ℕ) : ℝ) / (M : ℝ) := by positivity
          have hs_nn : 0 ≤ (((d_u - i) + (k_v - j) : ℕ) : ℝ) := by positivity
          nlinarith only [hs_le, hij_le, hexp_rem1, hijM_nn, hs_nn, hn_pos]
        have hneg_div : -(((d_u - i) + (k_v - j) : ℕ) : ℝ) *
            ((m₁ - (i + j) : ℕ) : ℝ) / ((M - (i + j) : ℕ) : ℝ) =
            -((((d_u - i) + (k_v - j) : ℕ) : ℝ) *
              (((m₁ - (i + j) : ℕ) : ℝ) / ((M - (i + j) : ℕ) : ℝ))) := by ring
        rw [hneg_div]
        rw [hdiff_eq, mul_sub] at hprod_le
        push_cast at hprod_le hrem ⊢
        rw [add_mul] at hprod_le hrem
        linarith only [hprod_le, hrem]
      have hexp2a : Real.exp (-p₁ * ((d_u - i : ℕ) : ℝ)) ≤
          Real.exp 1 * (1 - p₁) ^ (d_u - i) :=
        hexp2_helper (d_u - i) ((Nat.cast_le.mpr (Nat.sub_le _ _)).trans hdu_le_n_r)
      have hexp2b : Real.exp (-p₁ * ((k_v - j : ℕ) : ℝ)) ≤
          Real.exp 1 * (1 - p₁) ^ (k_v - j) :=
        hexp2_helper (k_v - j) ((Nat.cast_le.mpr (Nat.sub_le _ _)).trans hIv'_le_n_r)
      have hexp_comb : Real.exp 2 * (Real.exp 1 * Real.exp 1) = Real.exp 4 := by
        rw [← Real.exp_add, ← Real.exp_add]; norm_num
      calc
        ((M - d_u - k_v).choose (m₁ - i - j) : ℝ)
            ≤ ((M - (i + j)).choose (m₁ - (i + j)) : ℝ) *
                Real.exp (-(((d_u - i) + (k_v - j) : ℕ) : ℝ) *
                  ((m₁ - (i + j) : ℕ) : ℝ) / ((M - (i + j) : ℕ) : ℝ)) := hc1
        _ ≤ ((M.choose m₁ : ℝ) * p₁ ^ (i + j)) *
              (Real.exp 2 * ((Real.exp 1 * (1 - p₁) ^ (d_u - i)) *
                (Real.exp 1 * (1 - p₁) ^ (k_v - j)))) := by
              refine mul_le_mul hc2 (hexp1.trans ?_) (Real.exp_pos _).le (by positivity)
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul hexp2a hexp2b (Real.exp_pos _).le (by positivity)) (Real.exp_pos 2).le
        _ = (M.choose m₁ : ℝ) *
              ((Real.exp 2 * (Real.exp 1 * Real.exp 1)) *
                (p₁ ^ (i + j) * (1 - p₁) ^ (d_u - i)) * (1 - p₁) ^ (k_v - j)) := by ring
        _ = (M.choose m₁ : ℝ) *
              (Real.exp 4 * (p₁ ^ i * (1 - p₁) ^ (d_u - i)) *
                (p₁ ^ j * (1 - p₁) ^ (k_v - j))) := by rw [hexp_comb, pow_add]; ring
    rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.choose_pos hm1_M))]
    calc
      ((d_u - s₁).choose (i - s₁) : ℝ) * ((k_v - s₂).choose (j - s₂) : ℝ) *
          ((M - d_u - k_v - s₃).choose (m₁ - i - j - s₃) : ℝ)
          ≤ ((d_u.choose i : ℝ) * (6 * Real.log (n : ℝ) / (n : ℝ)) ^ s₁) *
              ((k_v.choose j : ℝ) * (6 * Real.log (n : ℝ) / (n : ℝ)) ^ s₂) *
              (((M - d_u - k_v).choose (m₁ - i - j) : ℝ) *
                (6 * Real.log (n : ℝ) / (n : ℝ)) ^ s₃) :=
            mul_le_mul (mul_le_mul hf1 hf2 (by positivity) (by positivity)) hf3
              (by positivity) (by positivity)
      _ = ((d_u.choose i : ℝ) * (k_v.choose j : ℝ) *
            (6 * Real.log (n : ℝ) / (n : ℝ)) ^ (s₁ + s₂ + s₃)) *
            ((M - d_u - k_v).choose (m₁ - i - j) : ℝ) := by rw [pow_add, pow_add]; ring
      _ ≤ ((d_u.choose i : ℝ) * (k_v.choose j : ℝ) *
            (6 * Real.log (n : ℝ) / (n : ℝ)) ^ (s₁ + s₂ + s₃)) *
            ((M.choose m₁ : ℝ) *
              (Real.exp 4 * (p₁ ^ i * (1 - p₁) ^ (d_u - i)) *
                (p₁ ^ j * (1 - p₁) ^ (k_v - j)))) :=
            mul_le_mul_of_nonneg_left hf4 (by positivity)
      _ = Real.exp 4 * (6 * Real.log (n : ℝ) / (n : ℝ)) ^ (s₁ + s₂ + s₃) *
            ((d_u.choose i : ℝ) * p₁ ^ i * (1 - p₁) ^ (d_u - i)) *
            ((k_v.choose j : ℝ) * p₁ ^ j * (1 - p₁) ^ (k_v - j)) *
            (M.choose m₁ : ℝ) := by ring

private lemma edgeOrderMeasure_one_vertex_event_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {n : ℕ} {ε ξ : ℝ} (W : HittingWindowBounds G n ε ξ)
    {E₀ : Finset (Sym2 V)} (hE₀G : E₀ ⊆ edgeFin G) {r : ℕ} (hE₀_card : #E₀ = r)
    (hr4 : r ≤ 4) (u : V) :
    (edgeOrderMeasure G).real
        {σ : Equiv.Perm (edgeFin G) |
          E₀ ⊆ edgeFin (processGraph G σ W.mPlus) ∧
          u ∈ smallVertices (processGraph G σ W.mMinus) ξ n} ≤
      16 * Real.exp 2 * (6 * Real.log (n : ℝ) / (n : ℝ)) ^ r *
        (n : ℝ) ^ (-1 / 2 - 3 * ε / 4) := by
  have _ := isProbabilityMeasure_edgeOrderMeasure G
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by have := W.hn10; omega)
  have hr_nn : 0 ≤ 6 * Real.log (n : ℝ) / (n : ℝ) := by have := W.hlog_ge2; positivity
  let Q : SimpleGraph V → Prop := fun H ↦ deg H u ≤ W.t
  have hsub : {σ : Equiv.Perm (edgeFin G) |
      E₀ ⊆ edgeFin (processGraph G σ W.mPlus) ∧
      u ∈ smallVertices (processGraph G σ W.mMinus) ξ n} ⊆
      ⋃ S₀ ∈ E₀.powerset, splitOrderEvent G W.mMinus W.mPlus E₀ S₀ Q := by
    intro σ ⟨hE₀_plus, hu_small⟩
    let S₀ : Finset (Sym2 V) := E₀ ∩ edgeFin (processGraph G σ W.mMinus)
    refine Set.mem_biUnion (Finset.mem_powerset.mpr Finset.inter_subset_left)
      ⟨Finset.inter_subset_right, ?_, Finset.sdiff_subset.trans hE₀_plus, ?_⟩
    · rw [Finset.disjoint_left]; intro e he
      exact (Finset.mem_sdiff.mp he).2 |> fun hnot hmem ↦ hnot (Finset.mem_inter.mpr
        ⟨(Finset.mem_sdiff.mp he).1, hmem⟩)
    · simp only [Q, W.ht_def, mem_smallVertices_iff] at hu_small ⊢
      exact Nat.le_floor hu_small
  have hterm_le : ∀ S₀ ∈ E₀.powerset,
      (edgeOrderMeasure G).real (splitOrderEvent G W.mMinus W.mPlus E₀ S₀ Q) ≤
        Real.exp 2 * (6 * Real.log (n : ℝ) / (n : ℝ)) ^ r *
          (n : ℝ) ^ (-1 / 2 - 3 * ε / 4) := by
    intro S₀ hS₀_pow
    have hS₀E₀ : S₀ ⊆ E₀ := Finset.mem_powerset.mp hS₀_pow
    have hsplit := edgeOrderMeasure_splitOrderEvent_le G W.hm12 W.hm2M (S₀ := S₀) hE₀G Q
    split_ifs at hsplit with hd_le
    · let Iu := (edgeFin G).filter fun e ↦ u ∈ e
      let s₁ := #(S₀ ∩ Iu)
      let s₂ := #(S₀ \ Iu)
      have hs_eq : s₁ + s₂ = #S₀ := Finset.card_inter_add_card_sdiff S₀ Iu
      have hS₀_le_r : #S₀ ≤ r := (Finset.card_le_card hS₀E₀).trans_eq hE₀_card
      have hd_eq : #(E₀ \ S₀) = r - #S₀ := by
        rw [Finset.card_sdiff_of_subset hS₀E₀, hE₀_card]
      have hgood_card : (#(goodSubsetsM G W.mMinus E₀ S₀ Q) : ℝ) ≤
          ∑ i ∈ Finset.Icc s₁ W.t,
            ((deg G u - s₁).choose (i - s₁) : ℝ) *
              ((edgeCount G - deg G u - s₂).choose (W.mMinus - i - s₂) : ℝ) := by
        exact_mod_cast card_goodSubsetsM_one_le G W.mMinus W.t hE₀G hS₀E₀ u
      have hch_pos : (0 : ℝ) < ((edgeCount G).choose W.mMinus : ℝ) :=
        Nat.cast_pos.mpr (Nat.choose_pos (W.hm12.trans W.hm2M))
      have hfirst : (#(goodSubsetsM G W.mMinus E₀ S₀ Q) : ℝ) /
          ((edgeCount G).choose W.mMinus : ℝ) ≤
          Real.exp 2 * (6 * Real.log (n : ℝ) / (n : ℝ)) ^ #S₀ *
            (n : ℝ) ^ (-1 / 2 - 3 * ε / 4) := by
        calc
          (#(goodSubsetsM G W.mMinus E₀ S₀ Q) : ℝ) / ((edgeCount G).choose W.mMinus : ℝ)
              ≤ (∑ i ∈ Finset.Icc s₁ W.t,
                  ((deg G u - s₁).choose (i - s₁) : ℝ) *
                    ((edgeCount G - deg G u - s₂).choose (W.mMinus - i - s₂) : ℝ)) /
                  ((edgeCount G).choose W.mMinus : ℝ) :=
                div_le_div_of_nonneg_right hgood_card hch_pos.le
          _ = ∑ i ∈ Finset.Icc s₁ W.t,
                ((deg G u - s₁).choose (i - s₁) : ℝ) *
                  ((edgeCount G - deg G u - s₂).choose (W.mMinus - i - s₂) : ℝ) /
                  ((edgeCount G).choose W.mMinus : ℝ) := Finset.sum_div ..
          _ ≤ ∑ i ∈ Finset.Icc s₁ W.t,
                Real.exp 2 * (6 * Real.log (n : ℝ) / (n : ℝ)) ^ (s₁ + s₂) *
                  ((deg G u).choose i : ℝ) * (W.pMinus : ℝ) ^ i *
                  (1 - (W.pMinus : ℝ)) ^ (deg G u - i) := by
                refine Finset.sum_le_sum fun i hi ↦ ?_
                obtain ⟨hsi, hit⟩ := Finset.mem_Icc.mp hi
                exact single_term_one_vertex_le W u (by omega) hsi hit
          _ = Real.exp 2 * (6 * Real.log (n : ℝ) / (n : ℝ)) ^ #S₀ *
                ∑ i ∈ Finset.Icc s₁ W.t,
                  ((deg G u).choose i : ℝ) * (W.pMinus : ℝ) ^ i *
                    (1 - (W.pMinus : ℝ)) ^ (deg G u - i) := by
                rw [hs_eq, Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ ↦ by ring
          _ ≤ Real.exp 2 * (6 * Real.log (n : ℝ) / (n : ℝ)) ^ #S₀ *
                (Bin(deg G u, W.pMinus)).real (Set.Iic W.t) := by
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                rw [binomial_real_Iic_eq_sum (deg G u), Nat.range_succ_eq_Iic]
                refine Finset.sum_le_sum_of_subset_of_nonneg
                  (fun i hi ↦ Finset.mem_Iic.mpr (Finset.mem_Icc.mp hi).2)
                  (fun i _ _ ↦ ?_)
                have hp0 := W.pMinus.2.1
                have hq0 := sub_nonneg.mpr W.pMinus.2.2
                positivity
          _ ≤ Real.exp 2 * (6 * Real.log (n : ℝ) / (n : ℝ)) ^ #S₀ *
                (n : ℝ) ^ (-1 / 2 - 3 * ε / 4) :=
                mul_le_mul_of_nonneg_left (W.hbinom_one u) (by positivity)
      have hsecond : (((W.mPlus - W.mMinus).choose #(E₀ \ S₀) : ℝ) /
          ((edgeCount G - W.mMinus).choose #(E₀ \ S₀) : ℝ)) ≤
          (6 * Real.log (n : ℝ) / (n : ℝ)) ^ (r - #S₀) := by
        rw [hd_eq] at hd_le ⊢; exact W.hgap_ratio (r - #S₀) (by omega) hd_le
      calc
        (edgeOrderMeasure G).real (splitOrderEvent G W.mMinus W.mPlus E₀ S₀ Q)
            ≤ (Real.exp 2 * (6 * Real.log (n : ℝ) / (n : ℝ)) ^ #S₀ *
                (n : ℝ) ^ (-1 / 2 - 3 * ε / 4)) *
                (6 * Real.log (n : ℝ) / (n : ℝ)) ^ (r - #S₀) :=
              hsplit.trans (mul_le_mul hfirst hsecond (by positivity) (by positivity))
        _ = Real.exp 2 *
              ((6 * Real.log (n : ℝ) / (n : ℝ)) ^ #S₀ *
                (6 * Real.log (n : ℝ) / (n : ℝ)) ^ (r - #S₀)) *
              (n : ℝ) ^ (-1 / 2 - 3 * ε / 4) := by ring
        _ = Real.exp 2 * (6 * Real.log (n : ℝ) / (n : ℝ)) ^ r *
              (n : ℝ) ^ (-1 / 2 - 3 * ε / 4) := by
              rw [← pow_add, Nat.add_sub_of_le hS₀_le_r]
    · exact hsplit.trans (by positivity)
  calc
    (edgeOrderMeasure G).real
        {σ | E₀ ⊆ edgeFin (processGraph G σ W.mPlus) ∧
          u ∈ smallVertices (processGraph G σ W.mMinus) ξ n}
        ≤ (edgeOrderMeasure G).real
            (⋃ S₀ ∈ E₀.powerset, splitOrderEvent G W.mMinus W.mPlus E₀ S₀ Q) :=
          measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ S₀ ∈ E₀.powerset,
          (edgeOrderMeasure G).real (splitOrderEvent G W.mMinus W.mPlus E₀ S₀ Q) :=
          measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _S₀ ∈ E₀.powerset,
          Real.exp 2 * (6 * Real.log (n : ℝ) / (n : ℝ)) ^ r *
            (n : ℝ) ^ (-1 / 2 - 3 * ε / 4) :=
          Finset.sum_le_sum hterm_le
    _ = ((2 ^ r : ℕ) : ℝ) *
          (Real.exp 2 * (6 * Real.log (n : ℝ) / (n : ℝ)) ^ r *
            (n : ℝ) ^ (-1 / 2 - 3 * ε / 4)) := by
          rw [Finset.sum_const, Finset.card_powerset, hE₀_card, nsmul_eq_mul]
    _ ≤ 16 * Real.exp 2 * (6 * Real.log (n : ℝ) / (n : ℝ)) ^ r *
          (n : ℝ) ^ (-1 / 2 - 3 * ε / 4) := by
          have hpow16 : ((2 ^ r : ℕ) : ℝ) ≤ 16 := by
            exact_mod_cast Nat.pow_le_pow_right (by norm_num) hr4
          nlinarith [show 0 ≤ Real.exp 2 * (6 * Real.log (n : ℝ) / (n : ℝ)) ^ r *
            (n : ℝ) ^ (-1 / 2 - 3 * ε / 4) by positivity]

private lemma edgeOrderMeasure_two_vertices_event_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {n : ℕ} {ε ξ : ℝ} (W : HittingWindowBounds G n ε ξ)
    {E₀ : Finset (Sym2 V)} (hE₀G : E₀ ⊆ edgeFin G) {r : ℕ} (hE₀_card : #E₀ = r)
    (hr4 : r ≤ 4) {u v : V} (huv : u ≠ v) :
    (edgeOrderMeasure G).real
        {σ : Equiv.Perm (edgeFin G) |
          E₀ ⊆ edgeFin (processGraph G σ W.mPlus) ∧
          u ∈ smallVertices (processGraph G σ W.mMinus) ξ n ∧
          v ∈ smallVertices (processGraph G σ W.mMinus) ξ n} ≤
      32 * Real.exp 4 * (6 * Real.log (n : ℝ) / (n : ℝ)) ^ r *
        (n : ℝ) ^ (-1 - 3 * ε / 2) := by
  have _ := isProbabilityMeasure_edgeOrderMeasure G
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by have := W.hn10; omega)
  have hr_nn : 0 ≤ 6 * Real.log (n : ℝ) / (n : ℝ) := by have := W.hlog_ge2; positivity
  let Q : SimpleGraph V → Prop := fun H ↦ deg H u ≤ W.t ∧ deg H v ≤ W.t
  have hsub : {σ : Equiv.Perm (edgeFin G) |
      E₀ ⊆ edgeFin (processGraph G σ W.mPlus) ∧
      u ∈ smallVertices (processGraph G σ W.mMinus) ξ n ∧
      v ∈ smallVertices (processGraph G σ W.mMinus) ξ n} ⊆
      ⋃ S₀ ∈ E₀.powerset, splitOrderEvent G W.mMinus W.mPlus E₀ S₀ Q := by
    intro σ ⟨hE₀_plus, hu_small, hv_small⟩
    let S₀ : Finset (Sym2 V) := E₀ ∩ edgeFin (processGraph G σ W.mMinus)
    refine Set.mem_biUnion (Finset.mem_powerset.mpr Finset.inter_subset_left)
      ⟨Finset.inter_subset_right, ?_, Finset.sdiff_subset.trans hE₀_plus, ?_⟩
    · rw [Finset.disjoint_left]; intro e he
      exact (Finset.mem_sdiff.mp he).2 |> fun hnot hmem ↦ hnot (Finset.mem_inter.mpr
        ⟨(Finset.mem_sdiff.mp he).1, hmem⟩)
    · simp only [Q, W.ht_def, mem_smallVertices_iff] at hu_small hv_small ⊢
      exact ⟨Nat.le_floor hu_small, Nat.le_floor hv_small⟩
  have hterm_le : ∀ S₀ ∈ E₀.powerset,
      (edgeOrderMeasure G).real (splitOrderEvent G W.mMinus W.mPlus E₀ S₀ Q) ≤
        2 * Real.exp 4 * (6 * Real.log (n : ℝ) / (n : ℝ)) ^ r *
          (n : ℝ) ^ (-1 - 3 * ε / 2) := by
    intro S₀ hS₀_pow
    have hS₀E₀ : S₀ ⊆ E₀ := Finset.mem_powerset.mp hS₀_pow
    have hsplit := edgeOrderMeasure_splitOrderEvent_le G W.hm12 W.hm2M (S₀ := S₀) hE₀G Q
    split_ifs at hsplit with hd_le
    · let Iu := (edgeFin G).filter fun e ↦ u ∈ e
      let Iv := (edgeFin G).filter fun e ↦ v ∈ e
      let Iv' := Iv \ Iu
      let s₁ := #(S₀ ∩ Iu)
      let s₂ := #(S₀ ∩ Iv')
      let s₃ := #(S₀ \ (Iu ∪ Iv'))
      have hs_eq : s₁ + s₂ + s₃ = #S₀ := by
        have hdisj : Disjoint (S₀ ∩ Iu) (S₀ ∩ Iv') :=
          Finset.disjoint_sdiff.mono Finset.inter_subset_right Finset.inter_subset_right
        have hunion : (S₀ ∩ Iu) ∪ (S₀ ∩ Iv') = S₀ ∩ (Iu ∪ Iv') :=
          (Finset.inter_union_distrib_left ..).symm
        dsimp only [s₁, s₂, s₃]
        rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_inter_add_card_sdiff]
      have hS₀_le_r : #S₀ ≤ r := (Finset.card_le_card hS₀E₀).trans_eq hE₀_card
      have hd_eq : #(E₀ \ S₀) = r - #S₀ := by
        rw [Finset.card_sdiff_of_subset hS₀E₀, hE₀_card]
      have hgood_card : (#(goodSubsetsM G W.mMinus E₀ S₀ Q) : ℝ) ≤
          ∑ i ∈ Finset.Icc s₁ W.t, ∑ j ∈ Finset.Icc s₂ W.t,
            ((deg G u - s₁).choose (i - s₁) : ℝ) * ((#Iv' - s₂).choose (j - s₂) : ℝ) *
              ((edgeCount G - deg G u - #Iv' - s₃).choose (W.mMinus - i - j - s₃) : ℝ) := by
        exact_mod_cast card_goodSubsetsM_two_le G W.mMinus W.t hE₀G hS₀E₀
      have hch_pos : (0 : ℝ) < ((edgeCount G).choose W.mMinus : ℝ) :=
        Nat.cast_pos.mpr (Nat.choose_pos (W.hm12.trans W.hm2M))
      have hp0 := W.pMinus.2.1
      have hq0 := sub_nonneg.mpr W.pMinus.2.2
      have hfirst : (#(goodSubsetsM G W.mMinus E₀ S₀ Q) : ℝ) /
          ((edgeCount G).choose W.mMinus : ℝ) ≤
          2 * Real.exp 4 * (6 * Real.log (n : ℝ) / (n : ℝ)) ^ #S₀ *
            (n : ℝ) ^ (-1 - 3 * ε / 2) := by
        calc
          (#(goodSubsetsM G W.mMinus E₀ S₀ Q) : ℝ) / ((edgeCount G).choose W.mMinus : ℝ)
              ≤ (∑ i ∈ Finset.Icc s₁ W.t, ∑ j ∈ Finset.Icc s₂ W.t,
                  ((deg G u - s₁).choose (i - s₁) : ℝ) * ((#Iv' - s₂).choose (j - s₂) : ℝ) *
                    ((edgeCount G - deg G u - #Iv' - s₃).choose (W.mMinus - i - j - s₃) : ℝ)) /
                  ((edgeCount G).choose W.mMinus : ℝ) :=
                div_le_div_of_nonneg_right hgood_card hch_pos.le
          _ = ∑ i ∈ Finset.Icc s₁ W.t, ∑ j ∈ Finset.Icc s₂ W.t,
                ((deg G u - s₁).choose (i - s₁) : ℝ) * ((#Iv' - s₂).choose (j - s₂) : ℝ) *
                  ((edgeCount G - deg G u - #Iv' - s₃).choose (W.mMinus - i - j - s₃) : ℝ) /
                  ((edgeCount G).choose W.mMinus : ℝ) := by simp_rw [Finset.sum_div]
          _ ≤ ∑ i ∈ Finset.Icc s₁ W.t, ∑ j ∈ Finset.Icc s₂ W.t,
                Real.exp 4 * (6 * Real.log (n : ℝ) / (n : ℝ)) ^ (s₁ + s₂ + s₃) *
                  (((deg G u).choose i : ℝ) * (W.pMinus : ℝ) ^ i *
                    (1 - (W.pMinus : ℝ)) ^ (deg G u - i)) *
                  (((#Iv').choose j : ℝ) * (W.pMinus : ℝ) ^ j *
                    (1 - (W.pMinus : ℝ)) ^ (#Iv' - j)) := by
                refine Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j hj ↦ ?_
                exact single_term_two_vertices_le W huv (by omega)
                  (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2
                  (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2
          _ = Real.exp 4 * (6 * Real.log (n : ℝ) / (n : ℝ)) ^ #S₀ *
                ((∑ i ∈ Finset.Icc s₁ W.t,
                    ((deg G u).choose i : ℝ) * (W.pMinus : ℝ) ^ i *
                      (1 - (W.pMinus : ℝ)) ^ (deg G u - i)) *
                  (∑ j ∈ Finset.Icc s₂ W.t,
                    ((#Iv').choose j : ℝ) * (W.pMinus : ℝ) ^ j *
                      (1 - (W.pMinus : ℝ)) ^ (#Iv' - j))) := by
                rw [hs_eq, Finset.sum_mul, Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [Finset.mul_sum, Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ ↦ by ring
          _ ≤ Real.exp 4 * (6 * Real.log (n : ℝ) / (n : ℝ)) ^ #S₀ *
                ((Bin(deg G u, W.pMinus)).real (Set.Iic W.t) *
                  (Bin(#Iv', W.pMinus)).real (Set.Iic W.t)) := by
                refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ ?_ (by positivity) (by positivity))
                  (by positivity)
                · rw [binomial_real_Iic_eq_sum (deg G u), Nat.range_succ_eq_Iic]
                  exact Finset.sum_le_sum_of_subset_of_nonneg
                    (fun i hi ↦ Finset.mem_Iic.mpr (Finset.mem_Icc.mp hi).2)
                    (fun _ _ _ ↦ by positivity)
                · rw [binomial_real_Iic_eq_sum (#Iv'), Nat.range_succ_eq_Iic]
                  exact Finset.sum_le_sum_of_subset_of_nonneg
                    (fun j hj ↦ Finset.mem_Iic.mpr (Finset.mem_Icc.mp hj).2)
                    (fun _ _ _ ↦ by positivity)
          _ ≤ Real.exp 4 * (6 * Real.log (n : ℝ) / (n : ℝ)) ^ #S₀ *
                ((n : ℝ) ^ (-1 / 2 - 3 * ε / 4) * (2 * (n : ℝ) ^ (-1 / 2 - 3 * ε / 4))) := by
                refine mul_le_mul_of_nonneg_left (mul_le_mul (W.hbinom_one u)
                  (W.hbinom_two u v huv) measureReal_nonneg (by positivity)) (by positivity)
          _ = 2 * Real.exp 4 * (6 * Real.log (n : ℝ) / (n : ℝ)) ^ #S₀ *
                (n : ℝ) ^ (-1 - 3 * ε / 2) := by
                have hpow : (n : ℝ) ^ (-1 / 2 - 3 * ε / 4) * (n : ℝ) ^ (-1 / 2 - 3 * ε / 4) =
                    (n : ℝ) ^ (-1 - 3 * ε / 2) := by
                  rw [← Real.rpow_add hn_pos]; congr 1; ring
                calc
                  Real.exp 4 * (6 * Real.log (n : ℝ) / (n : ℝ)) ^ #S₀ *
                      ((n : ℝ) ^ (-1 / 2 - 3 * ε / 4) * (2 * (n : ℝ) ^ (-1 / 2 - 3 * ε / 4)))
                      = 2 * Real.exp 4 * (6 * Real.log (n : ℝ) / (n : ℝ)) ^ #S₀ *
                          ((n : ℝ) ^ (-1 / 2 - 3 * ε / 4) *
                            (n : ℝ) ^ (-1 / 2 - 3 * ε / 4)) := by ring
                  _ = 2 * Real.exp 4 * (6 * Real.log (n : ℝ) / (n : ℝ)) ^ #S₀ *
                        (n : ℝ) ^ (-1 - 3 * ε / 2) := by rw [hpow]
      have hsecond : (((W.mPlus - W.mMinus).choose #(E₀ \ S₀) : ℝ) /
          ((edgeCount G - W.mMinus).choose #(E₀ \ S₀) : ℝ)) ≤
          (6 * Real.log (n : ℝ) / (n : ℝ)) ^ (r - #S₀) := by
        rw [hd_eq] at hd_le ⊢; exact W.hgap_ratio (r - #S₀) (by omega) hd_le
      calc
        (edgeOrderMeasure G).real (splitOrderEvent G W.mMinus W.mPlus E₀ S₀ Q)
            ≤ (2 * Real.exp 4 * (6 * Real.log (n : ℝ) / (n : ℝ)) ^ #S₀ *
                (n : ℝ) ^ (-1 - 3 * ε / 2)) *
                (6 * Real.log (n : ℝ) / (n : ℝ)) ^ (r - #S₀) :=
              hsplit.trans (mul_le_mul hfirst hsecond (by positivity) (by positivity))
        _ = 2 * Real.exp 4 *
              ((6 * Real.log (n : ℝ) / (n : ℝ)) ^ #S₀ *
                (6 * Real.log (n : ℝ) / (n : ℝ)) ^ (r - #S₀)) *
              (n : ℝ) ^ (-1 - 3 * ε / 2) := by ring
        _ = 2 * Real.exp 4 * (6 * Real.log (n : ℝ) / (n : ℝ)) ^ r *
              (n : ℝ) ^ (-1 - 3 * ε / 2) := by
              rw [← pow_add, Nat.add_sub_of_le hS₀_le_r]
    · exact hsplit.trans (by positivity)
  calc
    (edgeOrderMeasure G).real
        {σ | E₀ ⊆ edgeFin (processGraph G σ W.mPlus) ∧
          u ∈ smallVertices (processGraph G σ W.mMinus) ξ n ∧
          v ∈ smallVertices (processGraph G σ W.mMinus) ξ n}
        ≤ (edgeOrderMeasure G).real
            (⋃ S₀ ∈ E₀.powerset, splitOrderEvent G W.mMinus W.mPlus E₀ S₀ Q) :=
          measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ S₀ ∈ E₀.powerset,
          (edgeOrderMeasure G).real (splitOrderEvent G W.mMinus W.mPlus E₀ S₀ Q) :=
          measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _S₀ ∈ E₀.powerset,
          2 * Real.exp 4 * (6 * Real.log (n : ℝ) / (n : ℝ)) ^ r *
            (n : ℝ) ^ (-1 - 3 * ε / 2) :=
          Finset.sum_le_sum hterm_le
    _ = ((2 ^ r : ℕ) : ℝ) *
          (2 * Real.exp 4 * (6 * Real.log (n : ℝ) / (n : ℝ)) ^ r *
            (n : ℝ) ^ (-1 - 3 * ε / 2)) := by
          rw [Finset.sum_const, Finset.card_powerset, hE₀_card, nsmul_eq_mul]
    _ ≤ 32 * Real.exp 4 * (6 * Real.log (n : ℝ) / (n : ℝ)) ^ r *
          (n : ℝ) ^ (-1 - 3 * ε / 2) := by
          have hpow16 : ((2 ^ r : ℕ) : ℝ) ≤ 16 := by
            exact_mod_cast Nat.pow_le_pow_right (by norm_num) hr4
          nlinarith [show 0 ≤ 2 * Real.exp 4 * (6 * Real.log (n : ℝ) / (n : ℝ)) ^ r *
            (n : ℝ) ^ (-1 - 3 * ε / 2) by positivity]

private lemma whp_of_window_bad_zero {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {winEv goodEv : ∀ n, Set (Ω n)}
    (hwin : Whp μ winEv)
    (hbad : Tendsto (fun n ↦ (μ n).real (winEv n ∩ {ω | ω ∉ goodEv n})) atTop (nhds 0)) :
    Whp μ goodEv := by
  have hlim : Tendsto (fun n ↦
      (μ n).real (winEv n) - (μ n).real (winEv n ∩ {ω | ω ∉ goodEv n}))
      atTop (nhds (1 - 0)) := hwin.sub hbad
  rw [sub_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds ?_
    (Eventually.of_forall fun _ ↦
      (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans_eq probReal_univ)
  filter_upwards with n
  have hcov : winEv n ⊆ goodEv n ∪ (winEv n ∩ {ω | ω ∉ goodEv n}) := fun ω hω ↦ by
    by_cases h : ω ∈ goodEv n
    · exact Or.inl h
    · exact Or.inr ⟨hω, h⟩
  have hunion := (measureReal_mono hcov (measure_ne_top _ _)).trans
    (measureReal_union_le (μ := μ n) (goodEv n) (winEv n ∩ {ω | ω ∉ goodEv n}))
  linarith

/-- **Lemma 3.3 (Property 3)**: With high probability, no `u ∈ SMALL(G_τ)` lies on a cycle of
length at most `4` in `G_τ`. -/
private lemma whp_no_small_cycle_le_four {V : ℕ → Type*} [∀ n, Fintype (V n)]
    [∀ n, DecidableEq (V n)] (G : ∀ n, SimpleGraph (V n)) (A B : ∀ n, Finset (V n))
    {ε ξ : ℝ} (hε0 : 0 < ε) (hξ_pos : 0 < ξ) (hξ_quarter : ξ ≤ 1 / 4)
    (hξ_log : ξ * Real.log (2 * Real.exp 1 / ξ) ≤ ε / 8)
    (hbal : ∀ᶠ n in atTop, IsBalancedBipartite (G n) (A n) (B n) n)
    (hdirac : ∀ᶠ n in atTop, HasBipartiteDiracMargin (G n) n ε) :
    Whp (fun n ↦ edgeOrderMeasure (G n))
      (fun n ↦ {σ : Equiv.Perm (edgeFin (G n)) |
        ∀ u ∈ smallVertices (processGraph (G n) σ (tauTwo (G n) σ)) ξ n,
          ∀ (c : (processGraph (G n) σ (tauTwo (G n) σ)).Walk u u),
            c.IsCycle → ¬ c.length ≤ 4}) := by
  let winEv : ∀ n, Set (Equiv.Perm (edgeFin (G n))) := fun n ↦
    {σ | Nat.floor ((Real.log (n : ℝ) / (n : ℝ)) * (edgeCount (G n) : ℝ)) ≤ tauTwo (G n) σ ∧
      tauTwo (G n) σ ≤ Nat.ceil ((2 * Real.log (n : ℝ) / (n : ℝ)) * (edgeCount (G n) : ℝ))}
  have _ := fun n ↦ isProbabilityMeasure_edgeOrderMeasure (G n)
  refine whp_of_window_bad_zero
    (hitting_time_window_nat G A B hε0 hbal hdirac) ?_
  have hdom : Tendsto (fun n : ℕ ↦
      (256 * Real.exp 2 * (6 : ℝ) ^ 4) *
        ((Real.log (n : ℝ)) ^ 4 * (n : ℝ) ^ (-(1 / 2 + 3 * ε / 4)))) atTop (nhds 0) := by
    have h := (tendsto_log_pow_mul_rpow_neg_zero 4
      (by positivity : (0 : ℝ) < 1 / 2 + 3 * ε / 4)).const_mul (256 * Real.exp 2 * (6 : ℝ) ^ 4)
    rwa [mul_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [hbal, eventually_windowSetup G A B hε0 hξ_pos hξ_quarter hξ_log hbal hdirac]
    with n hbn ⟨W⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by have := W.hn10; omega)
  let cand : Finset (V n × V n × V n × V n) :=
    Finset.univ.filter fun t ↦ cycle4Edges t ⊆ edgeFin (G n) ∧ #(cycle4Edges t) = 4
  have hsub : winEv n ∩ {σ | σ ∉ {σ : Equiv.Perm (edgeFin (G n)) |
      ∀ u ∈ smallVertices (processGraph (G n) σ (tauTwo (G n) σ)) ξ n,
      ∀ (c : (processGraph (G n) σ (tauTwo (G n) σ)).Walk u u), c.IsCycle → ¬ c.length ≤ 4}} ⊆
      ⋃ t ∈ cand,
        {σ : Equiv.Perm (edgeFin (G n)) |
          cycle4Edges t ⊆ edgeFin (processGraph (G n) σ W.mPlus) ∧
          t.1 ∈ smallVertices (processGraph (G n) σ W.mMinus) ξ n} := by
    intro σ ⟨⟨hlo, hhi⟩, hbad⟩
    simp only [Set.mem_ofPred_eq, not_forall, not_not] at hbad
    obtain ⟨u, hu_s, c, hc_cyc, hc_len⟩ := hbad
    have hlo' : W.mMinus ≤ tauTwo (G n) σ := W.hmMinus_def.trans_le hlo
    have hhi' : tauTwo (G n) σ ≤ W.mPlus := hhi.trans_eq W.hmPlus_def.symm
    have hu_m1 : u ∈ smallVertices (processGraph (G n) σ W.mMinus) ξ n :=
      smallVertices_anti (processGraph_mono (G n) σ hlo') ξ n hu_s
    have hle2 : processGraph (G n) σ (tauTwo (G n) σ) ≤ processGraph (G n) σ W.mPlus :=
      processGraph_mono (G n) σ hhi'
    obtain ⟨hc'_cyc, hc'_len⟩ := cycle_mapLe_isCycle hle2 hc_cyc
    obtain ⟨t, ht1, ht_card, ht_sub2⟩ := exists_cycle4Tuple_of_isCycle_le_four hbn
      (processGraph_le (G n) σ W.mPlus) (c.mapLe hle2) hc'_cyc (hc'_len ▸ hc_len)
    exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ t,
      ht_sub2.trans (edgeFin_mono (processGraph_le (G n) σ W.mPlus)), ht_card⟩)
      ⟨ht_sub2, ht1 ▸ hu_m1⟩
  calc
    (edgeOrderMeasure (G n)).real _
        ≤ (edgeOrderMeasure (G n)).real
            (⋃ t ∈ cand,
              {σ | cycle4Edges t ⊆ edgeFin (processGraph (G n) σ W.mPlus) ∧
                t.1 ∈ smallVertices (processGraph (G n) σ W.mMinus) ξ n}) :=
          measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ t ∈ cand,
          (edgeOrderMeasure (G n)).real
            {σ | cycle4Edges t ⊆ edgeFin (processGraph (G n) σ W.mPlus) ∧
              t.1 ∈ smallVertices (processGraph (G n) σ W.mMinus) ξ n} :=
          measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _t ∈ cand, 16 * Real.exp 2 * (6 * Real.log (n : ℝ) / (n : ℝ)) ^ 4 *
          (n : ℝ) ^ (-1 / 2 - 3 * ε / 4) := by
          refine Finset.sum_le_sum fun t ht ↦ ?_
          obtain ⟨_, ht_subG, ht_card⟩ := Finset.mem_filter.mp ht
          exact edgeOrderMeasure_one_vertex_event_le W ht_subG ht_card le_rfl t.1
    _ ≤ ((2 * (n : ℝ)) ^ 4) *
          (16 * Real.exp 2 * (6 * Real.log (n : ℝ) / (n : ℝ)) ^ 4 *
            (n : ℝ) ^ (-1 / 2 - 3 * ε / 4)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast ((Finset.card_le_univ _).trans_eq
            (by simp only [Fintype.card_prod, hbn.card_eq]; ring) : #cand ≤ (2 * n) ^ 4)
    _ = (256 * Real.exp 2 * (6 : ℝ) ^ 4) *
          ((Real.log (n : ℝ)) ^ 4 * (n : ℝ) ^ (-(1 / 2 + 3 * ε / 4))) := by
          have hneg : -(1 / 2 + 3 * ε / 4) = -1 / 2 - 3 * ε / 4 := by ring
          rw [hneg, div_pow, mul_pow, mul_pow]; field_simp [hn_pos.ne']; ring

/-- **Lemma 3.3 (Property 4)**: With high probability, no two distinct `u, v ∈ SMALL(G_τ)` are
joined by a path of length at most `4` in `G_τ`. -/
private lemma whp_no_small_path_le_four {V : ℕ → Type*} [∀ n, Fintype (V n)]
    [∀ n, DecidableEq (V n)] (G : ∀ n, SimpleGraph (V n)) (A B : ∀ n, Finset (V n))
    {ε ξ : ℝ} (hε0 : 0 < ε) (hξ_pos : 0 < ξ) (hξ_quarter : ξ ≤ 1 / 4)
    (hξ_log : ξ * Real.log (2 * Real.exp 1 / ξ) ≤ ε / 8)
    (hbal : ∀ᶠ n in atTop, IsBalancedBipartite (G n) (A n) (B n) n)
    (hdirac : ∀ᶠ n in atTop, HasBipartiteDiracMargin (G n) n ε) :
    Whp (fun n ↦ edgeOrderMeasure (G n))
      (fun n ↦ {σ : Equiv.Perm (edgeFin (G n)) |
        ∀ u ∈ smallVertices (processGraph (G n) σ (tauTwo (G n) σ)) ξ n,
          ∀ v ∈ smallVertices (processGraph (G n) σ (tauTwo (G n) σ)) ξ n, u ≠ v →
            ∀ (p : (processGraph (G n) σ (tauTwo (G n) σ)).Walk u v),
              p.IsPath → ¬ p.length ≤ 4}) := by
  classical
  let winEv : ∀ n, Set (Equiv.Perm (edgeFin (G n))) := fun n ↦
    {σ | Nat.floor ((Real.log (n : ℝ) / (n : ℝ)) * (edgeCount (G n) : ℝ)) ≤ tauTwo (G n) σ ∧
      tauTwo (G n) σ ≤ Nat.ceil ((2 * Real.log (n : ℝ) / (n : ℝ)) * (edgeCount (G n) : ℝ))}
  have _ := fun n ↦ isProbabilityMeasure_edgeOrderMeasure (G n)
  refine whp_of_window_bad_zero
    (hitting_time_window_nat G A B hε0 hbal hdirac) ?_
  let term : ℕ → ℕ → ℝ := fun r n ↦
    ((2 : ℝ) ^ (r + 1) * 32 * Real.exp 4 * (6 : ℝ) ^ r) *
      ((Real.log (n : ℝ)) ^ r * (n : ℝ) ^ (-(3 * ε / 2)))
  have hdom : Tendsto (fun n : ℕ ↦ term 1 n + term 2 n + term 3 n + term 4 n)
      atTop (nhds 0) := by
    have hterm_lim : ∀ r : ℕ, Tendsto (term r) atTop (nhds 0) := fun r ↦ by
      have h :=
        (tendsto_log_pow_mul_rpow_neg_zero r (by positivity : (0 : ℝ) < 3 * ε / 2)).const_mul
          ((2 : ℝ) ^ (r + 1) * 32 * Real.exp 4 * (6 : ℝ) ^ r)
      rwa [mul_zero] at h
    simpa using (((hterm_lim 1).add (hterm_lim 2)).add (hterm_lim 3)).add (hterm_lim 4)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [hbal, eventually_windowSetup G A B hε0 hξ_pos hξ_quarter hξ_log hbal hdirac]
    with n hbn ⟨W⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by have := W.hn10; omega)
  let ev2 : V n → V n → Finset (Sym2 (V n)) → Set (Equiv.Perm (edgeFin (G n))) :=
    fun u v E₀ ↦ {σ | E₀ ⊆ edgeFin (processGraph (G n) σ W.mPlus) ∧
      u ∈ smallVertices (processGraph (G n) σ W.mMinus) ξ n ∧
      v ∈ smallVertices (processGraph (G n) σ W.mMinus) ξ n}
  have hU_bound : ∀ {α : Type _} [DecidableEq α] (r : ℕ) (hr4 : r ≤ 4) (C : Finset α)
      (hC : #C ≤ (2 * n) ^ (r + 1)) (u v : α → V n) (E : α → Finset (Sym2 (V n)))
      (hE : ∀ t ∈ C, u t ≠ v t ∧ E t ⊆ edgeFin (G n) ∧ #(E t) = r),
      (edgeOrderMeasure (G n)).real (⋃ t ∈ C, ev2 (u t) (v t) (E t)) ≤ term r n := by
    intro α _ r hr4 C hC u v E hE
    calc
      (edgeOrderMeasure (G n)).real (⋃ t ∈ C, ev2 (u t) (v t) (E t))
          ≤ ∑ t ∈ C, (edgeOrderMeasure (G n)).real (ev2 (u t) (v t) (E t)) :=
            measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _t ∈ C, 32 * Real.exp 4 * (6 * Real.log (n : ℝ) / (n : ℝ)) ^ r *
            (n : ℝ) ^ (-1 - 3 * ε / 2) := by
            refine Finset.sum_le_sum fun t ht ↦ ?_
            obtain ⟨huv, hsubG, hcard⟩ := hE t ht
            dsimp only [ev2]
            exact edgeOrderMeasure_two_vertices_event_le W hsubG hcard hr4 huv
      _ ≤ ((2 * (n : ℝ)) ^ (r + 1)) *
            (32 * Real.exp 4 * (6 * Real.log (n : ℝ) / (n : ℝ)) ^ r *
              (n : ℝ) ^ (-1 - 3 * ε / 2)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hC) (by positivity)
      _ = term r n := by
            dsimp only [term]
            have hneg : -(3 * ε / 2) = 1 + (-1 - 3 * ε / 2) := by ring
            rw [hneg, Real.rpow_add hn_pos, Real.rpow_one, pow_succ, div_pow, mul_pow, mul_pow]
            field_simp [hn_pos.ne']; ring
  let C₁ : Finset (V n × V n) := Finset.univ.filter fun t ↦
    t.1 ≠ t.2 ∧ path1Edges t.1 t.2 ⊆ edgeFin (G n) ∧ #(path1Edges t.1 t.2) = 1
  let C₂ : Finset (V n × V n × V n) := Finset.univ.filter fun t ↦
    t.1 ≠ t.2.2 ∧ path2Edges t.1 t.2.1 t.2.2 ⊆ edgeFin (G n) ∧
      #(path2Edges t.1 t.2.1 t.2.2) = 2
  let C₃ : Finset (V n × V n × V n × V n) := Finset.univ.filter fun t ↦
    t.1 ≠ t.2.2.2 ∧ path3Edges t.1 t.2.1 t.2.2.1 t.2.2.2 ⊆ edgeFin (G n) ∧
      #(path3Edges t.1 t.2.1 t.2.2.1 t.2.2.2) = 3
  let C₄ : Finset (V n × V n × V n × V n × V n) := Finset.univ.filter fun t ↦
    t.1 ≠ t.2.2.2.2 ∧ path4Edges t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 ⊆ edgeFin (G n) ∧
      #(path4Edges t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2) = 4
  let U₁ := ⋃ t ∈ C₁, ev2 t.1 t.2 (path1Edges t.1 t.2)
  let U₂ := ⋃ t ∈ C₂, ev2 t.1 t.2.2 (path2Edges t.1 t.2.1 t.2.2)
  let U₃ := ⋃ t ∈ C₃, ev2 t.1 t.2.2.2 (path3Edges t.1 t.2.1 t.2.2.1 t.2.2.2)
  let U₄ := ⋃ t ∈ C₄, ev2 t.1 t.2.2.2.2 (path4Edges t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2)
  have hsub : winEv n ∩ {σ | σ ∉ {σ : Equiv.Perm (edgeFin (G n)) |
      ∀ u ∈ smallVertices (processGraph (G n) σ (tauTwo (G n) σ)) ξ n,
      ∀ v ∈ smallVertices (processGraph (G n) σ (tauTwo (G n) σ)) ξ n, u ≠ v →
        ∀ (p : (processGraph (G n) σ (tauTwo (G n) σ)).Walk u v), p.IsPath → ¬ p.length ≤ 4}} ⊆
      U₁ ∪ U₂ ∪ U₃ ∪ U₄ := by
    intro σ ⟨⟨hlo, hhi⟩, hbad⟩
    simp only [Set.mem_ofPred_eq, not_forall, not_not] at hbad
    obtain ⟨u, hu_s, v, hv_s, huv, p, hp_path, hp_len⟩ := hbad
    have hlo' : W.mMinus ≤ tauTwo (G n) σ := W.hmMinus_def.trans_le hlo
    have hhi' : tauTwo (G n) σ ≤ W.mPlus := hhi.trans_eq W.hmPlus_def.symm
    have hu_m1 : u ∈ smallVertices (processGraph (G n) σ W.mMinus) ξ n :=
      smallVertices_anti (processGraph_mono (G n) σ hlo') ξ n hu_s
    have hv_m1 : v ∈ smallVertices (processGraph (G n) σ W.mMinus) ξ n :=
      smallVertices_anti (processGraph_mono (G n) σ hlo') ξ n hv_s
    have hle2 : processGraph (G n) σ (tauTwo (G n) σ) ≤ processGraph (G n) σ W.mPlus :=
      processGraph_mono (G n) σ hhi'
    obtain ⟨hp'_path, hp'_len⟩ := path_mapLe_isPath hle2 hp_path
    have hG2 := edgeFin_mono (processGraph_le (G n) σ W.mPlus)
    rcases exists_pathTuple_of_isPath_le_four huv (p.mapLe hle2) hp'_path
      (hp'_len ▸ hp_len) with ⟨hc, hs⟩ | ⟨x₁, hc, hs⟩ | ⟨x₁, x₂, hc, hs⟩ | ⟨x₁, x₂, x₃, hc, hs⟩
    · left; left; left
      exact Set.mem_biUnion (Finset.mem_filter.mpr
        ⟨Finset.mem_univ (u, v), huv, hs.trans hG2, hc⟩) ⟨hs, hu_m1, hv_m1⟩
    · left; left; right
      exact Set.mem_biUnion (Finset.mem_filter.mpr
        ⟨Finset.mem_univ (u, x₁, v), huv, hs.trans hG2, hc⟩) ⟨hs, hu_m1, hv_m1⟩
    · left; right
      exact Set.mem_biUnion (Finset.mem_filter.mpr
        ⟨Finset.mem_univ (u, x₁, x₂, v), huv, hs.trans hG2, hc⟩) ⟨hs, hu_m1, hv_m1⟩
    · right
      exact Set.mem_biUnion (Finset.mem_filter.mpr
        ⟨Finset.mem_univ (u, x₁, x₂, x₃, v), huv, hs.trans hG2, hc⟩) ⟨hs, hu_m1, hv_m1⟩
  have hU₁_le : (edgeOrderMeasure (G n)).real U₁ ≤ term 1 n :=
    hU_bound (α := V n × V n) 1 (by norm_num) C₁
      ((Finset.card_le_univ _).trans_eq (by simp only [Fintype.card_prod, hbn.card_eq]; ring))
      (fun t ↦ t.1) (fun t ↦ t.2) (fun t ↦ path1Edges t.1 t.2)
      (fun t ht ↦ (Finset.mem_filter.mp ht).2)
  have hU₂_le : (edgeOrderMeasure (G n)).real U₂ ≤ term 2 n :=
    hU_bound (α := V n × V n × V n) 2 (by norm_num) C₂
      ((Finset.card_le_univ _).trans_eq (by simp only [Fintype.card_prod, hbn.card_eq]; ring))
      (fun t ↦ t.1) (fun t ↦ t.2.2) (fun t ↦ path2Edges t.1 t.2.1 t.2.2)
      (fun t ht ↦ (Finset.mem_filter.mp ht).2)
  have hU₃_le : (edgeOrderMeasure (G n)).real U₃ ≤ term 3 n :=
    hU_bound (α := V n × V n × V n × V n) 3 (by norm_num) C₃
      ((Finset.card_le_univ _).trans_eq (by simp only [Fintype.card_prod, hbn.card_eq]; ring))
      (fun t ↦ t.1) (fun t ↦ t.2.2.2) (fun t ↦ path3Edges t.1 t.2.1 t.2.2.1 t.2.2.2)
      (fun t ht ↦ (Finset.mem_filter.mp ht).2)
  have hU₄_le : (edgeOrderMeasure (G n)).real U₄ ≤ term 4 n :=
    hU_bound (α := V n × V n × V n × V n × V n) 4 le_rfl C₄
      ((Finset.card_le_univ _).trans_eq (by simp only [Fintype.card_prod, hbn.card_eq]; ring))
      (fun t ↦ t.1) (fun t ↦ t.2.2.2.2) (fun t ↦ path4Edges t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2)
      (fun t ht ↦ (Finset.mem_filter.mp ht).2)
  have h1 := measureReal_union_le (μ := edgeOrderMeasure (G n)) (U₁ ∪ U₂ ∪ U₃) U₄
  have h2 := measureReal_union_le (μ := edgeOrderMeasure (G n)) (U₁ ∪ U₂) U₃
  have h3 := measureReal_union_le (μ := edgeOrderMeasure (G n)) U₁ U₂
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans (by linarith)

end BoundedCyclesAndPaths

/-! ### 4. Main Theorem: Typical Properties of `G_τ` (Lemma 3.3) -/

section MainTheorem

/-- **Lemma 3.3**: For any balanced bipartite graph `G` on `2n`
vertices with `δ(G) ≥ (1/2 + ε)n` (`0 < ε`), there exists `ξ₀ > 0` such that for all
`ξ ∈ (0, ξ₀)`, with high probability `G_{τ_2}` satisfies all four structural properties of
`HasSmallProperties`: maximum degree `≤ 20 log n`, at most `n^{(1 - ε)/2}` vertices of degree
`≤ ξ log n`, no cycle of length at most `4` through a low-degree vertex, and no path of length at
most `4` between distinct low-degree vertices. -/
theorem small_property {V : ℕ → Type*} [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)]
    (G : ∀ n, SimpleGraph (V n)) (A B : ∀ n, Finset (V n))
    {ε : ℝ} (hε0 : 0 < ε)
    (hbal : ∀ᶠ n in atTop, IsBalancedBipartite (G n) (A n) (B n) n)
    (hdirac : ∀ᶠ n in atTop, HasBipartiteDiracMargin (G n) n ε) :
    ∃ ξ₀ > 0, ∀ ξ ∈ Set.Ioo (0 : ℝ) ξ₀,
      Whp (fun n ↦ edgeOrderMeasure (G n))
        (fun n ↦ {σ : Equiv.Perm (edgeFin (G n)) |
          HasSmallProperties (processGraph (G n) σ (tauTwo (G n) σ)) n ε ξ}) := by
  obtain ⟨ξ₀, hξ₀_pos, hξ₀⟩ := exists_xi_bound hε0
  refine ⟨ξ₀, hξ₀_pos, fun ξ hξ ↦ ?_⟩
  obtain ⟨hξ_quarter, hξ_log⟩ := hξ₀ ξ hξ
  have _ := fun n ↦ isProbabilityMeasure_edgeOrderMeasure (G n)
  have h1 := whp_maxDeg_bound G A B hε0 hbal hdirac
  have h2 := whp_smallVertices_card_bound G A B hε0 hξ.1 hξ_quarter hξ_log hbal hdirac
  have h3 := whp_no_small_cycle_le_four G A B hε0 hξ.1 hξ_quarter hξ_log hbal hdirac
  have h4 := whp_no_small_path_le_four G A B hε0 hξ.1 hξ_quarter hξ_log hbal hdirac
  have h12 := whp_and (fun _ ↦ (Set.toFinite _).measurableSet) h1 h2
  have h123 := whp_and (fun _ ↦ (Set.toFinite _).measurableSet) h12 h3
  have h1234 := whp_and (fun _ ↦ (Set.toFinite _).measurableSet) h123 h4
  refine h1234.congr' (Eventually.of_forall fun n ↦ ?_)
  congr 1; ext σ
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, HasSmallProperties]
  tauto

end MainTheorem

end Papers.arxiv_2606_11992
