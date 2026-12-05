module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Nugent, Carmen Calatayud Fernandez,
   Susana N. Gomes, "Emergent structures in coupled opinion and network dynamics",
   arXiv:2602.03738 (v1), https://arxiv.org/abs/2602.03738v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_03738.FullSupportLogistic

import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Logistic Corollaries, Bridge Invariance, and Memory Re-Derivation

Formalizes Section 3.2 follow-ups (`main.tex:308-338, 350`) of Nugent, Calatayud Fernández,
and Gomes (`arXiv:2602.03738v1`); see `FullSupportBridge.lean` for the explicit `fig:diagram`
construction.

- **Logistic edge-weight invariance and asymptotic limits**: `logistic_zero_weight_invariant`,
  `logistic_one_weight_invariant`, `logistic_weight_pos_of_pos`, `logistic_weight_lt_one_of_lt_one`.
- **Directed strongly connected consensus**: `consensus_of_edge_lower_bound` (requires no edge
  symmetry).
- **Corollary 3.2** (`consensus_of_logistic_ge_half`, `main.tex:308-313`): unconditional consensus
  and $w_{ij}(t) \to \mathbf{1}\{w_{ij}(0) > 0\}$ when $\phi > c \ge 1/2$.
- **Corollary 3.3** (`logistic_weight_limit_of_cases`, `main.tex:315-326`): characterization of
  $\lim_{t \to \infty} w_{ij}(t)$ under symmetric logistic trajectories, separating boundary cases
  $w_{ij}(0) = 1$ and $2\phi(0) = 1$ (see `README.md#formalization-notes`).
- **Corollary 3.4** (`same_cluster_of_unit_weight`, `main.tex:328-333`): $w_{ij}(0) = 1$ forces
  $x_j(t) - x_i(t) \to 0$ under weight symmetry.
- **Remark 3.2** (`logistic_bridge_zero_weight`, `main.tex:335-338`): clusters connected only via
  a distant individual remain without cross-cluster edges for all $t \ge 0$.
- **Memory re-derivation note** (`consensus_of_memory_via_theorem_3_1`, `main.tex:350`): consensus
  for memory dynamics with symmetric $w(0)$ via Theorem 3.1.

## Source correspondence

- `main.tex`: lines 308–338 and line 350.
-/

open Filter MeasureTheory Topology
open scoped BigOperators

namespace Papers.arxiv_2602_03738

public section

/-! ### Invariance and convergence of edge weights under logistic dynamics -/

private lemma logistic_deriv_eq {N : ℕ} {φ : ℝ → ℝ}
    {x : ℝ → Fin N → ℝ} {w : ℝ → Matrix (Fin N) (Fin N) ℝ}
    (hlog : IsLogisticWeightDynamics N φ x w)
    {t : ℝ} (ht : 0 ≤ t) {i j : Fin N} (hij : i ≠ j) :
    HasDerivAt (fun s ↦ w s i j)
      (w t i j * (1 - w t i j) * (2 * φ (x t j - x t i) - 1)) t := by
  have hd := (isLogisticWeightDynamics_iff.mp hlog).hasDerivAt_weight t ht i j hij
  simp only [logisticF_apply] at hd
  convert hd using 1
  ring

/-- Zero edge weights remain identically zero for all $t \ge 0$ under logistic weight dynamics. -/
theorem logistic_zero_weight_invariant {N : ℕ} {φ : ℝ → ℝ}
    {x₀ : Fin N → ℝ} {w₀ : Matrix (Fin N) (Fin N) ℝ}
    {x : ℝ → Fin N → ℝ} {w : ℝ → Matrix (Fin N) (Fin N) ℝ}
    (hstd : StandardAssumptions N φ x₀ w₀)
    (hlog : IsLogisticWeightDynamics N φ x w)
    {i j : Fin N} (hw0 : w 0 i j = 0) :
    ∀ t ≥ 0, w t i j = 0 := by
  have hlog' := isLogisticWeightDynamics_iff.mp hlog
  by_cases hij : i = j
  · subst hij
    intro t _
    have h1 := hlog'.diag_eq_one 0 le_rfl i
    linarith
  · intro t ht
    have hbd := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul
      (V := fun s ↦ w s i j)
      (V' := fun s ↦ w s i j * (1 - w s i j) * (2 * φ (x s j - x s i) - 1))
      (a := 0) (lam := -1)
      (hlog'.continuousOn_weight i j)
      (fun s hs ↦ (logistic_deriv_eq hlog hs hij).hasDerivWithinAt)
      (fun s hs ↦ by
        have hw := hlog'.weight_mem_box s hs i j
        have hφ := hstd.phi_range _ (hlog'.opinion_diff_mem_Icc hs i j)
        have h1 : (1 - w s i j) * (2 * φ (x s j - x s i) - 1) ≤ 1 := by
          have ha : 0 ≤ 1 - w s i j := sub_nonneg.mpr hw.2
          have hb : 1 - w s i j ≤ 1 := by linarith [hw.1]
          have hc : 2 * φ (x s j - x s i) - 1 ≤ 1 := by linarith [hφ.2]
          nlinarith
        calc w s i j * (1 - w s i j) * (2 * φ (x s j - x s i) - 1)
            = w s i j * ((1 - w s i j) * (2 * φ (x s j - x s i) - 1)) := by ring
          _ ≤ w s i j * 1 := mul_le_mul_of_nonneg_left h1 hw.1
          _ = -(-1) * w s i j := by ring)
      ht
    rw [hw0, zero_mul] at hbd
    exact le_antisymm hbd (hlog'.weight_mem_box t ht i j).1

/-- Unit edge weights remain identically one for all $t \ge 0$ under logistic weight dynamics. -/
theorem logistic_one_weight_invariant {N : ℕ} {φ : ℝ → ℝ}
    {x₀ : Fin N → ℝ} {w₀ : Matrix (Fin N) (Fin N) ℝ}
    {x : ℝ → Fin N → ℝ} {w : ℝ → Matrix (Fin N) (Fin N) ℝ}
    (hstd : StandardAssumptions N φ x₀ w₀)
    (hlog : IsLogisticWeightDynamics N φ x w)
    {i j : Fin N} (hw1 : w 0 i j = 1) :
    ∀ t ≥ 0, w t i j = 1 := by
  have hlog' := isLogisticWeightDynamics_iff.mp hlog
  by_cases hij : i = j
  · subst hij
    intro t ht
    exact hlog'.diag_eq_one t ht i
  · intro t ht
    have hbd := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul
      (V := fun s ↦ 1 - w s i j)
      (V' := fun s ↦ -(w s i j * (1 - w s i j) * (2 * φ (x s j - x s i) - 1)))
      (a := 0) (lam := -1)
      (continuousOn_const.sub (hlog'.continuousOn_weight i j))
      (fun s hs ↦ ((logistic_deriv_eq hlog hs hij).const_sub 1).hasDerivWithinAt)
      (fun s hs ↦ by
        have hw := hlog'.weight_mem_box s hs i j
        have hφ := hstd.phi_range _ (hlog'.opinion_diff_mem_Icc hs i j)
        have h1 : w s i j * (1 - 2 * φ (x s j - x s i)) ≤ 1 := by
          have hlo : -1 ≤ 1 - 2 * φ (x s j - x s i) := by linarith [hφ.2]
          have hhi : 1 - 2 * φ (x s j - x s i) ≤ 1 := by linarith [hφ.1]
          nlinarith [hw.1, hw.2]
        calc -(w s i j * (1 - w s i j) * (2 * φ (x s j - x s i) - 1))
            = (1 - w s i j) * (w s i j * (1 - 2 * φ (x s j - x s i))) := by ring
          _ ≤ (1 - w s i j) * 1 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hw.2)
          _ = -(-1) * (1 - w s i j) := by ring)
      ht
    rw [hw1, sub_self, zero_mul] at hbd
    linarith [(hlog'.weight_mem_box t ht i j).2]

/-- Strictly positive initial edge weights remain strictly positive with an explicit exponential
lower bound $w_{ij}(t) \ge w_{ij}(0) e^{-t}$ for all $t \ge 0$. -/
theorem logistic_weight_pos_of_pos {N : ℕ} {φ : ℝ → ℝ}
    {x₀ : Fin N → ℝ} {w₀ : Matrix (Fin N) (Fin N) ℝ}
    {x : ℝ → Fin N → ℝ} {w : ℝ → Matrix (Fin N) (Fin N) ℝ}
    (hstd : StandardAssumptions N φ x₀ w₀)
    (hlog : IsLogisticWeightDynamics N φ x w)
    {i j : Fin N} (hw0 : 0 < w 0 i j) :
    ∀ t ≥ 0, w 0 i j * Real.exp (-t) ≤ w t i j := by
  have hlog' := isLogisticWeightDynamics_iff.mp hlog
  by_cases hij : i = j
  · subst hij
    intro t ht
    rw [hlog'.diag_eq_one t ht i, hlog'.diag_eq_one 0 le_rfl i, one_mul]
    exact Real.exp_le_one_iff.mpr (by linarith)
  · intro t ht
    have hbd := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul
      (V := fun s ↦ -w s i j)
      (V' := fun s ↦ -(w s i j * (1 - w s i j) * (2 * φ (x s j - x s i) - 1)))
      (a := 0) (lam := 1)
      (hlog'.continuousOn_weight i j).neg
      (fun s hs ↦ (logistic_deriv_eq hlog hs hij).neg.hasDerivWithinAt)
      (fun s hs ↦ by
        have hw := hlog'.weight_mem_box s hs i j
        have hφ := hstd.phi_range _ (hlog'.opinion_diff_mem_Icc hs i j)
        have h1 : (1 - w s i j) * (1 - 2 * φ (x s j - x s i)) ≤ 1 := by
          have ha : 0 ≤ 1 - w s i j := sub_nonneg.mpr hw.2
          have hb : 1 - w s i j ≤ 1 := by linarith [hw.1]
          have hc : 1 - 2 * φ (x s j - x s i) ≤ 1 := by linarith [hφ.1]
          nlinarith
        calc -(w s i j * (1 - w s i j) * (2 * φ (x s j - x s i) - 1))
            = w s i j * ((1 - w s i j) * (1 - 2 * φ (x s j - x s i))) := by ring
          _ ≤ w s i j * 1 := mul_le_mul_of_nonneg_left h1 hw.1
          _ = -1 * (-w s i j) := by ring)
      ht
    have heq : -1 * (t - 0) = -t := by ring
    rw [heq] at hbd
    linarith

/-- Edge weights strictly below $1$ remain strictly below $1$ with
$1 - w_{ij}(t) \ge (1 - w_{ij}(0)) e^{-t}$ for all $t \ge 0$. -/
theorem logistic_weight_lt_one_of_lt_one {N : ℕ} {φ : ℝ → ℝ}
    {x₀ : Fin N → ℝ} {w₀ : Matrix (Fin N) (Fin N) ℝ}
    {x : ℝ → Fin N → ℝ} {w : ℝ → Matrix (Fin N) (Fin N) ℝ}
    (hstd : StandardAssumptions N φ x₀ w₀)
    (hlog : IsLogisticWeightDynamics N φ x w)
    {i j : Fin N} (hw1 : w 0 i j < 1) :
    ∀ t ≥ 0, (1 - w 0 i j) * Real.exp (-t) ≤ 1 - w t i j := by
  have hlog' := isLogisticWeightDynamics_iff.mp hlog
  have hij : i ≠ j := by
    intro h; subst h; linarith [hlog'.diag_eq_one 0 le_rfl i]
  intro t ht
  have hbd := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul
    (V := fun s ↦ -(1 - w s i j))
    (V' := fun s ↦ w s i j * (1 - w s i j) * (2 * φ (x s j - x s i) - 1))
    (a := 0) (lam := 1)
    ((continuousOn_const.sub (hlog'.continuousOn_weight i j)).neg)
    (fun s hs ↦ by
      convert ((logistic_deriv_eq hlog hs hij).const_sub 1).neg.hasDerivWithinAt using 1
      ring)
    (fun s hs ↦ by
      have hw := hlog'.weight_mem_box s hs i j
      have hφ := hstd.phi_range _ (hlog'.opinion_diff_mem_Icc hs i j)
      have h1 : w s i j * (2 * φ (x s j - x s i) - 1) ≤ 1 := by
        have hc : 2 * φ (x s j - x s i) - 1 ≤ 1 := by linarith [hφ.2]
        nlinarith [hw.1, hw.2]
      calc w s i j * (1 - w s i j) * (2 * φ (x s j - x s i) - 1)
          = (1 - w s i j) * (w s i j * (2 * φ (x s j - x s i) - 1)) := by ring
        _ ≤ (1 - w s i j) * 1 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hw.2)
        _ = -1 * (-(1 - w s i j)) := by ring)
    ht
  have heq : -1 * (t - 0) = -t := by ring
  rw [heq] at hbd
  linarith

private lemma logistic_tendsto_one_of_pos_of_ge {N : ℕ} {φ : ℝ → ℝ}
    {x : ℝ → Fin N → ℝ} {w : ℝ → Matrix (Fin N) (Fin N) ℝ}
    (hlog : IsLogisticWeightDynamics N φ x w)
    {i j : Fin N} (hij : i ≠ j) {a η : ℝ} (ha : 0 ≤ a) (hη : 0 < η)
    (hwa : 0 < w a i j)
    (hge : ∀ t ≥ a, η ≤ 2 * φ (x t j - x t i) - 1) :
    Tendsto (fun t ↦ w t i j) atTop (𝓝 1) := by
  have hlog' := isLogisticWeightDynamics_iff.mp hlog
  have hw_mono : ∀ s ≥ a, w a i j ≤ w s i j := fun s hs ↦ by
    have hbd := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul
      (V := fun r ↦ -w r i j)
      (V' := fun r ↦ -(w r i j * (1 - w r i j) * (2 * φ (x r j - x r i) - 1)))
      (a := a) (lam := 0)
      ((hlog'.continuousOn_weight i j).mono (Set.Ici_subset_Ici.mpr ha)).neg
      (fun r hr ↦ (logistic_deriv_eq hlog (ha.trans hr) hij).neg.hasDerivWithinAt)
      (fun r hr ↦ by
        have hw := hlog'.weight_mem_box r (ha.trans hr) i j
        have hpos : 0 ≤ w r i j * (1 - w r i j) * (2 * φ (x r j - x r i) - 1) :=
          mul_nonneg (mul_nonneg hw.1 (sub_nonneg.mpr hw.2)) (le_trans hη.le (hge r hr))
        linarith)
      hs
    simp only [neg_zero, zero_mul, Real.exp_zero, mul_one] at hbd
    linarith
  have hdecay : ∀ t ≥ a, 1 - w t i j ≤ (1 - w a i j) * Real.exp (-(w a i j * η) * (t - a)) :=
    fun t ht ↦ by
      exact ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul
        (V := fun r ↦ 1 - w r i j)
        (V' := fun r ↦ -(w r i j * (1 - w r i j) * (2 * φ (x r j - x r i) - 1)))
        (a := a) (lam := w a i j * η)
        (continuousOn_const.sub ((hlog'.continuousOn_weight i j).mono (Set.Ici_subset_Ici.mpr ha)))
        (fun r hr ↦ ((logistic_deriv_eq hlog (ha.trans hr) hij).const_sub 1).hasDerivWithinAt)
        (fun r hr ↦ by
          have hw := hlog'.weight_mem_box r (ha.trans hr) i j
          have hprod : w a i j * η ≤ w r i j * (2 * φ (x r j - x r i) - 1) :=
            mul_le_mul (hw_mono r hr) (hge r hr) hη.le hw.1
          have hmul : (w a i j * η) * (1 - w r i j) ≤
              (w r i j * (2 * φ (x r j - x r i) - 1)) * (1 - w r i j) :=
            mul_le_mul_of_nonneg_right hprod (sub_nonneg.mpr hw.2)
          linarith)
        ht
  have hlim : Tendsto (fun t ↦ 1 - (1 - w a i j) * Real.exp (-(w a i j * η) * (t - a)))
      atTop (𝓝 1) := by
    have hlin : Tendsto (fun t : ℝ ↦ -(w a i j * η) * (t - a)) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr (mul_pos hwa hη))
        (tendsto_id.atTop_add (tendsto_const_nhds (x := -a)))
    have hexp0 : Tendsto (fun t ↦ (1 - w a i j) * Real.exp (-(w a i j * η) * (t - a)))
        atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp hlin).const_mul (1 - w a i j)
    simpa using tendsto_const_nhds.sub hexp0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop a] with t ht
    linarith [hdecay t ht]
  · filter_upwards [eventually_ge_atTop a] with t ht
    exact (hlog'.weight_mem_box t (ha.trans ht) i j).2

private lemma logistic_tendsto_zero_of_lt_one_of_le {N : ℕ} {φ : ℝ → ℝ}
    {x : ℝ → Fin N → ℝ} {w : ℝ → Matrix (Fin N) (Fin N) ℝ}
    (hlog : IsLogisticWeightDynamics N φ x w)
    {i j : Fin N} (hij : i ≠ j) {a η : ℝ} (ha : 0 ≤ a) (hη : 0 < η)
    (hwa : w a i j < 1)
    (hle : ∀ t ≥ a, 2 * φ (x t j - x t i) - 1 ≤ -η) :
    Tendsto (fun t ↦ w t i j) atTop (𝓝 0) := by
  have hlog' := isLogisticWeightDynamics_iff.mp hlog
  have hw_anti : ∀ s ≥ a, w s i j ≤ w a i j := fun s hs ↦ by
    have hbd := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul
      (V := fun r ↦ w r i j)
      (V' := fun r ↦ w r i j * (1 - w r i j) * (2 * φ (x r j - x r i) - 1))
      (a := a) (lam := 0)
      ((hlog'.continuousOn_weight i j).mono (Set.Ici_subset_Ici.mpr ha))
      (fun r hr ↦ (logistic_deriv_eq hlog (ha.trans hr) hij).hasDerivWithinAt)
      (fun r hr ↦ by
        have hw := hlog'.weight_mem_box r (ha.trans hr) i j
        have hneg : 2 * φ (x r j - x r i) - 1 ≤ 0 := (hle r hr).trans (neg_nonpos.mpr hη.le)
        have hnonpos : w r i j * (1 - w r i j) * (2 * φ (x r j - x r i) - 1) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hw.1 (sub_nonneg.mpr hw.2)) hneg
        linarith)
      hs
    simp only [neg_zero, zero_mul, Real.exp_zero, mul_one] at hbd
    exact hbd
  have h1a : 0 < 1 - w a i j := sub_pos.mpr hwa
  have hdecay : ∀ t ≥ a, w t i j ≤ w a i j * Real.exp (-((1 - w a i j) * η) * (t - a)) :=
    fun t ht ↦ by
      exact ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul
        (V := fun r ↦ w r i j)
        (V' := fun r ↦ w r i j * (1 - w r i j) * (2 * φ (x r j - x r i) - 1))
        (a := a) (lam := (1 - w a i j) * η)
        ((hlog'.continuousOn_weight i j).mono (Set.Ici_subset_Ici.mpr ha))
        (fun r hr ↦ (logistic_deriv_eq hlog (ha.trans hr) hij).hasDerivWithinAt)
        (fun r hr ↦ by
          have hw := hlog'.weight_mem_box r (ha.trans hr) i j
          have h1r : 1 - w a i j ≤ 1 - w r i j := sub_le_sub_left (hw_anti r hr) 1
          have hneg : (1 - w r i j) * (2 * φ (x r j - x r i) - 1) ≤ -((1 - w a i j) * η) := by
            nlinarith [hle r hr]
          calc w r i j * (1 - w r i j) * (2 * φ (x r j - x r i) - 1)
              = w r i j * ((1 - w r i j) * (2 * φ (x r j - x r i) - 1)) := by ring
            _ ≤ w r i j * (-((1 - w a i j) * η)) := mul_le_mul_of_nonneg_left hneg hw.1
            _ = -((1 - w a i j) * η) * w r i j := by ring)
        ht
  have hlim : Tendsto (fun t ↦ w a i j * Real.exp (-((1 - w a i j) * η) * (t - a)))
      atTop (𝓝 0) := by
    have hlin : Tendsto (fun t : ℝ ↦ -((1 - w a i j) * η) * (t - a)) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr (mul_pos h1a hη))
        (tendsto_id.atTop_add (tendsto_const_nhds (x := -a)))
    simpa using (Real.tendsto_exp_atBot.comp hlin).const_mul (w a i j)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [eventually_ge_atTop a] with t ht
    exact (hlog'.weight_mem_box t (ha.trans ht) i j).1
  · filter_upwards [eventually_ge_atTop a] with t ht
    exact hdecay t ht

/-! ### Unconditional consensus under uniform lower bounds on initial edges -/

private def ReachWithin {N : ℕ} (r : Fin N → Fin N → Prop) : ℕ → Fin N → Fin N → Prop
  | 0, u, v => u = v
  | k + 1, u, v => ReachWithin r k u v ∨ ∃ p, ReachWithin r k u p ∧ r p v

private lemma reachWithin_succ_of {N : ℕ} {r : Fin N → Fin N → Prop} {k : ℕ} {u v : Fin N}
    (h : ReachWithin r k u v) : ReachWithin r (k + 1) u v :=
  Or.inl h

private lemma reachWithin_mono {N : ℕ} {r : Fin N → Fin N → Prop} {k l : ℕ} (hkl : k ≤ l)
    {u v : Fin N} (h : ReachWithin r k u v) : ReachWithin r l u v := by
  induction hkl with
  | refl => exact h
  | step _ ih => exact reachWithin_succ_of ih

private lemma exists_reachWithin_of_reflTransGen {N : ℕ} {r : Fin N → Fin N → Prop}
    {u v : Fin N} (h : Relation.ReflTransGen r u v) : ∃ k : ℕ, ReachWithin r k u v := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | tail _ hp ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨k + 1, Or.inr ⟨_, hk, hp⟩⟩

private lemma exists_uniform_reachWithin {N : ℕ} {r : Fin N → Fin N → Prop}
    (hconn : ∀ u v : Fin N, Relation.ReflTransGen r u v) :
    ∃ K₀ : ℕ, ∀ u v : Fin N, ReachWithin r K₀ u v := by
  choose f hf using fun p : Fin N × Fin N ↦ exists_reachWithin_of_reflTransGen (hconn p.1 p.2)
  refine ⟨Finset.univ.sup f, fun u v ↦ ?_⟩
  exact reachWithin_mono (Finset.le_sup (Finset.mem_univ (u, v))) (hf (u, v))

private lemma exp_diff_min_step {N : ℕ} [NeZero N] {φ : ℝ → ℝ}
    {fPlus fMinus : Matrix (Fin N) (Fin N) ℝ → Matrix (Fin N) (Fin N) ℝ}
    {x : ℝ → Fin N → ℝ} {w : ℝ → Matrix (Fin N) (Fin N) ℝ}
    (hstd : StandardAssumptions N φ (x 0) (w 0))
    (htraj : IsCoupledTrajectory N φ fPlus fMinus x w)
    (hφ_nonneg : ∀ r ∈ Set.Icc (-2 : ℝ) 2, 0 ≤ φ r)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (i : Fin N) {a b : ℝ} (ha : t₀ ≤ a) (hab : a ≤ b) :
    x a i - minOpinion (x t₀) ≤ Real.exp (b - a) * (x b i - minOpinion (x t₀)) := by
  set m₀ := minOpinion (x t₀)
  have hm_mono := minOpinion_monotoneOn htraj hφ_nonneg
  have hle := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul
    (V := fun s ↦ -(Real.exp s * (x s i - m₀)))
    (V' := fun s ↦ -(Real.exp s * ((x s i - m₀) + opinionRhs φ x w i s)))
    (a := a) (lam := 0)
    (((Real.continuous_exp.continuousOn).mul
      (((htraj.continuousOn_opinion i).sub continuousOn_const).mono
        (Set.Ici_subset_Ici.mpr (ht₀.trans ha)))).neg)
    (fun s hs ↦ by
      have hs0 : 0 ≤ s := ht₀.trans (ha.trans hs)
      have hmul := (Real.hasDerivAt_exp s).mul
        ((htraj.hasDerivAt_opinion_sum_univ hs0 i).sub_const m₀)
      convert hmul.neg.hasDerivWithinAt using 1
      rw [opinionRhs_def]; ring)
    (fun s hs ↦ by
      have hs0 : 0 ≤ s := ht₀.trans (ha.trans hs)
      have hdeg := degree_pos (htraj.weight_mem_box s hs0) (htraj.diag_eq_one s hs0) i
      have hsum_nn : 0 ≤ ∑ j : Fin N, w s i j * φ (x s j - x s i) * (x s j - m₀) := by
        refine Finset.sum_nonneg fun j _ ↦ mul_nonneg (mul_nonneg
          (htraj.weight_mem_box s hs0 i j).1
          (hφ_nonneg _ (htraj.opinion_diff_mem_Icc hs0 i j))) ?_
        have hmj := minOpinion_le (x s) j
        have hms := hm_mono ht₀ hs0 (ha.trans hs)
        linarith
      have hcoef : ∑ j : Fin N, w s i j * φ (x s j - x s i) ≤ degree (w s) i := by
        rw [degree_eq_sum]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hw := (htraj.weight_mem_box s hs0 i j).1
        have hφ := (hstd.phi_range _ (htraj.opinion_diff_mem_Icc hs0 i j)).2
        calc w s i j * φ (x s j - x s i) ≤ w s i j * 1 := mul_le_mul_of_nonneg_left hφ hw
          _ = w s i j := mul_one _
      have hyi : 0 ≤ x s i - m₀ := by
        have hmi := minOpinion_le (x s) i
        have hms := hm_mono ht₀ hs0 (ha.trans hs)
        linarith
      have hid : (x s i - m₀) + opinionRhs φ x w i s =
          (1 / degree (w s) i) * (∑ j : Fin N, w s i j * φ (x s j - x s i) * (x s j - m₀)) +
          (1 - (1 / degree (w s) i) * ∑ j : Fin N, w s i j * φ (x s j - x s i)) *
            (x s i - m₀) := by
        rw [opinionRhs_def]
        have hsum_split : ∑ j : Fin N, w s i j * φ (x s j - x s i) * (x s j - x s i) =
            (∑ j : Fin N, w s i j * φ (x s j - x s i) * (x s j - m₀)) -
            (∑ j : Fin N, w s i j * φ (x s j - x s i)) * (x s i - m₀) := by
          rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hsum_split]
        ring
      have hnonneg : 0 ≤ (x s i - m₀) + opinionRhs φ x w i s := by
        rw [hid]
        have h1 : 0 ≤ (1 / degree (w s) i) *
            ∑ j : Fin N, w s i j * φ (x s j - x s i) * (x s j - m₀) :=
          mul_nonneg (by positivity) hsum_nn
        have h2 : (1 / degree (w s) i) * ∑ j : Fin N, w s i j * φ (x s j - x s i) ≤ 1 := by
          rw [one_div_mul_eq_div, div_le_one hdeg]
          exact hcoef
        nlinarith
      have hprod : 0 ≤ Real.exp s * ((x s i - m₀) + opinionRhs φ x w i s) :=
        mul_nonneg (Real.exp_pos s).le hnonneg
      linarith)
    hab
  simp only [neg_zero, zero_mul, Real.exp_zero, mul_one] at hle
  have hmul : Real.exp a * (x a i - m₀) ≤ Real.exp b * (x b i - m₀) := by linarith
  have hexp_pos : 0 < Real.exp a := Real.exp_pos a
  have hdiv := div_le_div_of_nonneg_right hmul hexp_pos.le
  rw [mul_div_cancel_left₀ _ hexp_pos.ne'] at hdiv
  calc x a i - m₀ ≤ (Real.exp b * (x b i - m₀)) / Real.exp a := hdiv
    _ = Real.exp (b - a) * (x b i - m₀) := by rw [Real.exp_sub]; ring

private lemma exp_diff_min_edge_step {N : ℕ} [NeZero N] {φ : ℝ → ℝ} {c δ₀ : ℝ}
    {fPlus fMinus : Matrix (Fin N) (Fin N) ℝ → Matrix (Fin N) (Fin N) ℝ}
    {x : ℝ → Fin N → ℝ} {w : ℝ → Matrix (Fin N) (Fin N) ℝ}
    (hstd : StandardAssumptions N φ (x 0) (w 0))
    (htraj : IsCoupledTrajectory N φ fPlus fMinus x w)
    (hc : 0 < c) (hφ : ∀ r ∈ Set.Icc (-2 : ℝ) 2, c < φ r)
    (hδ₀ : 0 < δ₀) (hw_edge : ∀ i j : Fin N, 0 < w 0 i j → ∀ t ≥ 0, δ₀ ≤ w t i j)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) {p v : Fin N} (hpv : 0 < w 0 p v)
    {a : ℝ} (ha : t₀ ≤ a) :
    x a v - minOpinion (x t₀) ≤
      (Real.exp 2 / (δ₀ * c / (N : ℝ))) * (x (a + 1) p - minOpinion (x t₀)) := by
  set m₀ := minOpinion (x t₀)
  set μ : ℝ := δ₀ * c / (N : ℝ)
  have hφ_nonneg : ∀ r ∈ Set.Icc (-2 : ℝ) 2, 0 ≤ φ r := fun r hr ↦ (hstd.phi_range r hr).1
  have hm_mono := minOpinion_monotoneOn htraj hφ_nonneg
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hμ_pos : 0 < μ := by positivity
  have hya_nn : 0 ≤ x a v - m₀ := by
    have h1 := minOpinion_le (x a) v
    have h2 := hm_mono ht₀ (ht₀.trans ha) ha
    linarith
  have hlb_y : ∀ s ∈ Set.Icc a (a + 1), Real.exp (-1) * (x a v - m₀) ≤ x s v - m₀ := by
    intro s hs
    have hstep := exp_diff_min_step hstd htraj hφ_nonneg ht₀ v ha hs.1
    have hle1 : Real.exp (s - a) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith [hs.2])
    have hys_nn : 0 ≤ x s v - m₀ := by
      have h1 := minOpinion_le (x s) v
      have h2 := hm_mono ht₀ (ht₀.trans (ha.trans hs.1)) (ha.trans hs.1)
      linarith
    have h1 : x a v - m₀ ≤ Real.exp 1 * (x s v - m₀) :=
      hstep.trans (mul_le_mul_of_nonneg_right hle1 hys_nn)
    have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-1)).le
    have hcancel : Real.exp (-1) * (Real.exp 1 * (x s v - m₀)) = x s v - m₀ := by
      rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    linarith
  have hderiv_p : ∀ s ∈ Set.Icc a (a + 1),
      HasDerivAt (fun r ↦ Real.exp r * (x r p - m₀))
        (Real.exp s * ((x s p - m₀) + opinionRhs φ x w p s)) s := fun s hs ↦ by
    have hs0 : 0 ≤ s := ht₀.trans (ha.trans hs.1)
    have hmul := (Real.hasDerivAt_exp s).mul
      ((htraj.hasDerivAt_opinion_sum_univ hs0 p).sub_const m₀)
    convert hmul using 1
    rw [opinionRhs_def]; ring
  have hderiv_lb : ∀ s ∈ Set.Icc a (a + 1),
      μ * Real.exp (-1) * (x a v - m₀) * Real.exp s ≤
        Real.exp s * ((x s p - m₀) + opinionRhs φ x w p s) := by
    intro s hs
    have hs0 : 0 ≤ s := ht₀.trans (ha.trans hs.1)
    have hdeg_pos := degree_pos (htraj.weight_mem_box s hs0) (htraj.diag_eq_one s hs0) p
    have hdeg_le := degree_le_card (htraj.weight_mem_box s hs0) p
    have hterm_ge : μ * (x s v - m₀) ≤
        (1 / degree (w s) p) * ∑ j : Fin N, w s p j * φ (x s j - x s p) * (x s j - m₀) := by
      have hw_ge := hw_edge p v hpv s hs0
      have hφ_ge := (hφ _ (htraj.opinion_diff_mem_Icc hs0 p v)).le
      have hys_nn : 0 ≤ x s v - m₀ := by
        have h1 := minOpinion_le (x s) v
        have h2 := hm_mono ht₀ hs0 (ha.trans hs.1)
        linarith
      have hsingle : w s p v * φ (x s v - x s p) * (x s v - m₀) ≤
          ∑ j : Fin N, w s p j * φ (x s j - x s p) * (x s j - m₀) :=
        Finset.single_le_sum (f := fun j ↦ w s p j * φ (x s j - x s p) * (x s j - m₀))
          (fun j _ ↦ by
            have hj1 := (htraj.weight_mem_box s hs0 p j).1
            have hj2 := hφ_nonneg _ (htraj.opinion_diff_mem_Icc hs0 p j)
            have hj3 : 0 ≤ x s j - m₀ := by
              have h1 := minOpinion_le (x s) j
              have h2 := hm_mono ht₀ hs0 (ha.trans hs.1)
              linarith
            exact mul_nonneg (mul_nonneg hj1 hj2) hj3)
          (Finset.mem_univ v)
      have hcoef : μ ≤ (1 / degree (w s) p) * (w s p v * φ (x s v - x s p)) := by
        have h1 : 1 / (N : ℝ) ≤ 1 / degree (w s) p := one_div_le_one_div_of_le hdeg_pos hdeg_le
        have h2 : δ₀ * c ≤ w s p v * φ (x s v - x s p) :=
          mul_le_mul hw_ge hφ_ge hc.le (htraj.weight_mem_box s hs0 p v).1
        calc μ = (1 / (N : ℝ)) * (δ₀ * c) := by dsimp [μ]; ring
          _ ≤ (1 / degree (w s) p) * (w s p v * φ (x s v - x s p)) :=
              mul_le_mul h1 h2 (by positivity) (by positivity)
      calc μ * (x s v - m₀)
          ≤ ((1 / degree (w s) p) * (w s p v * φ (x s v - x s p))) * (x s v - m₀) :=
            mul_le_mul_of_nonneg_right hcoef hys_nn
        _ = (1 / degree (w s) p) * (w s p v * φ (x s v - x s p) * (x s v - m₀)) := by ring
        _ ≤ (1 / degree (w s) p) * ∑ j : Fin N, w s p j * φ (x s j - x s p) * (x s j - m₀) :=
            mul_le_mul_of_nonneg_left hsingle (by positivity)
    have hrem_nn : 0 ≤ (1 - (1 / degree (w s) p) * ∑ j : Fin N, w s p j * φ (x s j - x s p)) *
        (x s p - m₀) := by
      have hcoef : ∑ j : Fin N, w s p j * φ (x s j - x s p) ≤ degree (w s) p := by
        rw [degree_eq_sum]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hw := (htraj.weight_mem_box s hs0 p j).1
        have hφ2 := (hstd.phi_range _ (htraj.opinion_diff_mem_Icc hs0 p j)).2
        calc w s p j * φ (x s j - x s p) ≤ w s p j * 1 := mul_le_mul_of_nonneg_left hφ2 hw
          _ = w s p j := mul_one _
      have h2 : (1 / degree (w s) p) * ∑ j : Fin N, w s p j * φ (x s j - x s p) ≤ 1 := by
        rw [one_div_mul_eq_div, div_le_one hdeg_pos]; exact hcoef
      have hyp_nn : 0 ≤ x s p - m₀ := by
        have h1 := minOpinion_le (x s) p
        have h2 := hm_mono ht₀ hs0 (ha.trans hs.1)
        linarith
      exact mul_nonneg (sub_nonneg.mpr h2) hyp_nn
    have hid : (x s p - m₀) + opinionRhs φ x w p s =
        (1 / degree (w s) p) * (∑ j : Fin N, w s p j * φ (x s j - x s p) * (x s j - m₀)) +
        (1 - (1 / degree (w s) p) * ∑ j : Fin N, w s p j * φ (x s j - x s p)) *
          (x s p - m₀) := by
      rw [opinionRhs_def]
      have hsum_split : ∑ j : Fin N, w s p j * φ (x s j - x s p) * (x s j - x s p) =
          (∑ j : Fin N, w s p j * φ (x s j - x s p) * (x s j - m₀)) -
          (∑ j : Fin N, w s p j * φ (x s j - x s p)) * (x s p - m₀) := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hsum_split]
      ring
    have hlb := hlb_y s hs
    have hmain : μ * (Real.exp (-1) * (x a v - m₀)) ≤ (x s p - m₀) + opinionRhs φ x w p s := by
      calc μ * (Real.exp (-1) * (x a v - m₀)) ≤ μ * (x s v - m₀) :=
            mul_le_mul_of_nonneg_left hlb hμ_pos.le
        _ ≤ (1 / degree (w s) p) *
              ∑ j : Fin N, w s p j * φ (x s j - x s p) * (x s j - m₀) := hterm_ge
        _ ≤ (x s p - m₀) + opinionRhs φ x w p s := by rw [hid]; linarith
    calc μ * Real.exp (-1) * (x a v - m₀) * Real.exp s
        = Real.exp s * (μ * (Real.exp (-1) * (x a v - m₀))) := by ring
      _ ≤ Real.exp s * ((x s p - m₀) + opinionRhs φ x w p s) :=
          mul_le_mul_of_nonneg_left hmain (Real.exp_pos s).le
  have hcont_rhs : ContinuousOn (fun s ↦ Real.exp s * ((x s p - m₀) + opinionRhs φ x w p s))
      (Set.Icc a (a + 1)) := by
    obtain ⟨Lφ, hLφ⟩ := hstd.phi_lipschitz
    have hφ_cont : ContinuousOn φ (Set.Icc (-2 : ℝ) 2) := hLφ.continuousOn
    have hsub : Set.Icc a (a + 1) ⊆ Set.Ici 0 := fun s hs ↦ ht₀.trans (ha.trans hs.1)
    have hdeg_cont : ContinuousOn (fun s ↦ degree (w s) p) (Set.Icc a (a + 1)) := by
      have heq : (fun s ↦ degree (w s) p) = fun s ↦ ∑ j : Fin N, w s p j := by
        ext s; exact degree_eq_sum (w s) p
      rw [heq]
      exact continuousOn_sum Finset.univ _ _ fun j _ ↦ (htraj.continuousOn_weight p j).mono hsub
    have hdeg_ne : ∀ s ∈ Set.Icc a (a + 1), degree (w s) p ≠ 0 := fun s hs ↦
      ne_of_gt (degree_pos (htraj.weight_mem_box s (hsub hs)) (htraj.diag_eq_one s (hsub hs)) p)
    have hrhs_cont : ContinuousOn (opinionRhs φ x w p) (Set.Icc a (a + 1)) := by
      have heq : opinionRhs φ x w p = fun s ↦ (1 / degree (w s) p) *
          ∑ j : Fin N, w s p j * φ (x s j - x s p) * (x s j - x s p) :=
        funext fun s ↦ opinionRhs_def φ x w p s
      rw [heq]
      refine (continuousOn_const.div hdeg_cont hdeg_ne).mul (continuousOn_sum Finset.univ _ _
        fun j _ ↦ ?_)
      have hxj := (htraj.continuousOn_opinion j).mono hsub
      have hxp := (htraj.continuousOn_opinion p).mono hsub
      exact ((htraj.continuousOn_weight p j).mono hsub |>.mul
        (hφ_cont.comp (hxj.sub hxp) fun s hs ↦ htraj.opinion_diff_mem_Icc (hsub hs) p j)).mul
        (hxj.sub hxp)
    exact (Real.continuous_exp.continuousOn).mul
      ((((htraj.continuousOn_opinion p).mono hsub).sub continuousOn_const).add hrhs_cont)
  have hcont_lhs : ContinuousOn (fun s ↦ μ * Real.exp (-1) * (x a v - m₀) * Real.exp s)
      (Set.Icc a (a + 1)) :=
    continuousOn_const.mul Real.continuous_exp.continuousOn
  have hmono_int := intervalIntegral.integral_mono_on (by linarith)
    (hcont_lhs.intervalIntegrable_of_Icc (μ := volume) (by linarith))
    (hcont_rhs.intervalIntegrable_of_Icc (μ := volume) (by linarith)) hderiv_lb
  have hlhs_val : ∫ s in a..(a + 1), μ * Real.exp (-1) * (x a v - m₀) * Real.exp s =
      μ * Real.exp (-1) * (x a v - m₀) * (Real.exp (a + 1) - Real.exp a) := by
    rw [intervalIntegral.integral_const_mul, integral_exp]
  have hrhs_val : ∫ s in a..(a + 1), Real.exp s * ((x s p - m₀) + opinionRhs φ x w p s) =
      Real.exp (a + 1) * (x (a + 1) p - m₀) - Real.exp a * (x a p - m₀) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun r ↦ Real.exp r * (x r p - m₀)) (fun s hs ↦ ?_)
      (hcont_rhs.intervalIntegrable_of_Icc (by linarith))
    rw [Set.uIcc_of_le (by linarith)] at hs
    exact hderiv_p s hs
  have hya_p : 0 ≤ Real.exp a * (x a p - m₀) := by
    have h1 := minOpinion_le (x a) p
    have h2 := hm_mono ht₀ (ht₀.trans ha) ha
    exact mul_nonneg (Real.exp_pos a).le (by linarith)
  have hexp_gap : Real.exp (-1) * Real.exp (a + 1) ≤ Real.exp (a + 1) - Real.exp a := by
    have h2e : 2 ≤ Real.exp 1 := by linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
    have heq1 : Real.exp (a + 1) = Real.exp a * Real.exp 1 := Real.exp_add a 1
    have heq2 : Real.exp (-1) * Real.exp (a + 1) = Real.exp a := by
      rw [← Real.exp_add]; ring_nf
    linarith [mul_le_mul_of_nonneg_left (show 1 ≤ Real.exp 1 - 1 by linarith) (Real.exp_pos a).le]
  have hcombined : μ * Real.exp (-1) * (x a v - m₀) * (Real.exp (-1) * Real.exp (a + 1)) ≤
      Real.exp (a + 1) * (x (a + 1) p - m₀) := by
    have h1 : μ * Real.exp (-1) * (x a v - m₀) * (Real.exp (-1) * Real.exp (a + 1)) ≤
        μ * Real.exp (-1) * (x a v - m₀) * (Real.exp (a + 1) - Real.exp a) :=
      mul_le_mul_of_nonneg_left hexp_gap (mul_nonneg (mul_nonneg hμ_pos.le (Real.exp_pos _).le)
        hya_nn)
    linarith
  have hdiv := div_le_div_of_nonneg_right hcombined (Real.exp_pos (a + 1)).le
  rw [mul_div_cancel_left₀ _ (Real.exp_pos (a + 1)).ne'] at hdiv
  have hcancel : μ * Real.exp (-1) * (x a v - m₀) * (Real.exp (-1) * Real.exp (a + 1)) /
      Real.exp (a + 1) = μ * Real.exp (-2) * (x a v - m₀) := by
    have he2 : Real.exp (-1) * Real.exp (-1) = Real.exp (-2) := by
      rw [← Real.exp_add]; norm_num
    rw [← he2]
    field_simp [(Real.exp_pos (a + 1)).ne']
  rw [hcancel] at hdiv
  have he2_pos : 0 < μ * Real.exp (-2) := mul_pos hμ_pos (Real.exp_pos _)
  have hres := div_le_div_of_nonneg_right hdiv he2_pos.le
  rw [mul_div_cancel_left₀ _ he2_pos.ne'] at hres
  have hrhs_eq : (x (a + 1) p - m₀) / (μ * Real.exp (-2)) =
      (Real.exp 2 / μ) * (x (a + 1) p - m₀) := by
    rw [Real.exp_neg]
    field_simp [hμ_pos.ne', (Real.exp_pos 2).ne']
  rw [hrhs_eq] at hres
  exact hres

/-- Unconditional consensus under full-support interactions $\phi > c > 0$ whenever every initial
nonzero edge weight remains bounded away from $0$ by a uniform constant $\delta_0 > 0$ (no weight
symmetry required). -/
theorem consensus_of_edge_lower_bound {N : ℕ} {φ : ℝ → ℝ} {c δ₀ : ℝ}
    {fPlus fMinus : Matrix (Fin N) (Fin N) ℝ → Matrix (Fin N) (Fin N) ℝ}
    {x : ℝ → Fin N → ℝ} {w : ℝ → Matrix (Fin N) (Fin N) ℝ}
    (hstd : StandardAssumptions N φ (x 0) (w 0))
    (htraj : IsCoupledTrajectory N φ fPlus fMinus x w)
    (hc : 0 < c) (hφ : ∀ r ∈ Set.Icc (-2 : ℝ) 2, c < φ r)
    (hδ₀ : 0 < δ₀) (hw_edge : ∀ i j : Fin N, 0 < w 0 i j → ∀ t ≥ 0, δ₀ ≤ w t i j) :
    ReachesConsensus x := by
  by_cases hN : N = 0
  · subst hN
    rw [reachesConsensus_iff]
    exact ⟨0, by norm_num, fun i ↦ Fin.elim0 i⟩
  · have : NeZero N := ⟨hN⟩
    have hφ_nonneg : ∀ r ∈ Set.Icc (-2 : ℝ) 2, 0 ≤ φ r := fun r hr ↦ (hstd.phi_range r hr).1
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
    set μ : ℝ := δ₀ * c / (N : ℝ)
    have hμ_pos : 0 < μ := by positivity
    set C : ℝ := max (Real.exp 1) (Real.exp 2 / μ)
    have hC_ge_one : 1 ≤ C := (Real.one_le_exp zero_le_one).trans (le_max_left _ _)
    obtain ⟨K₀, hK₀⟩ := exists_uniform_reachWithin (N := N)
      (r := fun u v ↦ (w 0).supportDigraph.Adj u v) hstd.w₀_stronglyConnected
    have hchain : ∀ (k : ℕ) (u v : Fin N),
        ReachWithin (fun p q ↦ (w 0).supportDigraph.Adj p q) k u v →
        ∀ t₀ a : ℝ, 0 ≤ t₀ → t₀ ≤ a →
          x a v - minOpinion (x t₀) ≤ C ^ k * (x (a + k) u - minOpinion (x t₀)) := by
      intro k
      induction k with
      | zero =>
        intro u v huv t₀ a _ _
        change u = v at huv
        subst huv
        simp
      | succ k ih =>
        intro u v huv t₀ a ht₀ ha
        rcases huv with hleft | ⟨p, hup, hpv⟩
        · have h1 := ih u v hleft t₀ a ht₀ ha
          have h2 := exp_diff_min_step hstd htraj hφ_nonneg ht₀ u
            (show t₀ ≤ a + (k : ℝ) by linarith) (show a + (k : ℝ) ≤ a + (k : ℝ) + 1 by linarith)
          have h3 : (a + (k : ℝ)) + 1 = a + ((k + 1 : ℕ) : ℝ) := by push_cast; ring
          rw [add_sub_cancel_left, h3] at h2
          have hy_nn : 0 ≤ x (a + ((k + 1 : ℕ) : ℝ)) u - minOpinion (x t₀) := by
            have hmin := minOpinion_le (x (a + ((k + 1 : ℕ) : ℝ))) u
            have hm := minOpinion_monotoneOn htraj hφ_nonneg ht₀
              (show 0 ≤ a + ((k + 1 : ℕ) : ℝ) by linarith [Nat.cast_nonneg (α := ℝ) (k + 1)])
              (show t₀ ≤ a + ((k + 1 : ℕ) : ℝ) by linarith [Nat.cast_nonneg (α := ℝ) (k + 1)])
            linarith
          have h2' : x (a + (k : ℝ)) u - minOpinion (x t₀) ≤
              C * (x (a + ((k + 1 : ℕ) : ℝ)) u - minOpinion (x t₀)) :=
            h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hy_nn)
          have hmul := mul_le_mul_of_nonneg_left h2' (pow_nonneg (zero_le_one.trans hC_ge_one) k)
          calc x a v - minOpinion (x t₀)
              ≤ C ^ k * (x (a + (k : ℝ)) u - minOpinion (x t₀)) := h1
            _ ≤ C ^ k * (C * (x (a + ((k + 1 : ℕ) : ℝ)) u - minOpinion (x t₀))) := hmul
            _ = C ^ (k + 1) * (x (a + ((k + 1 : ℕ) : ℝ)) u - minOpinion (x t₀)) := by ring
        · have hpv_pos : 0 < w 0 p v := (Matrix.supportDigraph_adj (w 0) p v).mp hpv
          have h1 := exp_diff_min_edge_step hstd htraj hc hφ hδ₀ hw_edge ht₀ hpv_pos ha
          have h2 := ih u p hup t₀ (a + 1) ht₀ (by linarith)
          have h3 : (a + 1) + (k : ℝ) = a + ((k + 1 : ℕ) : ℝ) := by push_cast; ring
          rw [h3] at h2
          have hy_nn : 0 ≤ x (a + 1) p - minOpinion (x t₀) := by
            have hmin := minOpinion_le (x (a + 1)) p
            have hm := minOpinion_monotoneOn htraj hφ_nonneg ht₀
              (show 0 ≤ a + 1 by linarith) (show t₀ ≤ a + 1 by linarith)
            linarith
          have h1' : x a v - minOpinion (x t₀) ≤ C * (x (a + 1) p - minOpinion (x t₀)) :=
            h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hy_nn)
          have hmul := mul_le_mul_of_nonneg_left h2 (zero_le_one.trans hC_ge_one)
          calc x a v - minOpinion (x t₀)
              ≤ C * (x (a + 1) p - minOpinion (x t₀)) := h1'
            _ ≤ C * (C ^ k * (x (a + ((k + 1 : ℕ) : ℝ)) u - minOpinion (x t₀))) := hmul
            _ = C ^ (k + 1) * (x (a + ((k + 1 : ℕ) : ℝ)) u - minOpinion (x t₀)) := by ring
    have hdiam_le : ∀ t₀ ≥ 0, opinionDiameter (x t₀) ≤
        C ^ K₀ * (minOpinion (x (t₀ + K₀)) - minOpinion (x t₀)) := by
      intro t₀ ht₀
      obtain ⟨iMax, hiMax⟩ := exists_maxOpinion (x t₀)
      obtain ⟨iMin_fut, hiMin_fut⟩ := exists_minOpinion (x (t₀ + K₀))
      have hch := hchain K₀ iMin_fut iMax (hK₀ iMin_fut iMax) t₀ t₀ ht₀ le_rfl
      rw [hiMax, hiMin_fut, ← opinionDiameter_def] at hch
      exact hch
    have hm_mono := minOpinion_monotoneOn htraj hφ_nonneg
    let Fmin : ℝ → ℝ := fun t ↦ minOpinion (x (max t 0))
    have hFmin_mono : Monotone Fmin := fun a b hab ↦ by
      dsimp [Fmin]
      exact hm_mono (le_max_right a 0) (le_max_right b 0) (max_le_max_right 0 hab)
    have hFmin_bdd : BddAbove (Set.range Fmin) := by
      refine ⟨1, ?_⟩
      rintro _ ⟨t, rfl⟩
      exact (minOpinion_le (x (max t 0)) 0).trans
        (htraj.opinion_mem_Icc (max t 0) (le_max_right t 0) 0).2
    have hm_tendsto : Tendsto (fun t ↦ minOpinion (x t)) atTop (𝓝 (⨆ t : ℝ, Fmin t)) :=
      (tendsto_atTop_ciSup hFmin_mono hFmin_bdd).congr'
        (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; simp [Fmin, max_eq_left ht])
    have hshift : Tendsto (fun t ↦ minOpinion (x (t + K₀))) atTop (𝓝 (⨆ t : ℝ, Fmin t)) :=
      hm_tendsto.comp (tendsto_atTop_add_const_right atTop (K₀ : ℝ) tendsto_id)
    have hdiff0 : Tendsto (fun t ↦ C ^ K₀ * (minOpinion (x (t + K₀)) - minOpinion (x t)))
        atTop (𝓝 0) := by
      simpa using (hshift.sub hm_tendsto).const_mul (C ^ K₀)
    refine (reachesConsensus_iff_diameter_tendsto_zero htraj hφ_nonneg).mpr ?_
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdiff0
      (Eventually.of_forall fun t ↦ opinionDiameter_nonneg (x t)) ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact hdiam_le t ht

/-! ### Corollaries 3.2–3.4, Remark 3.2 (`fig:diagram`), and Memory Re-Derivation -/

/-- **Corollary 3.2** (`main.tex:308-313`): under full-support interactions $\phi > c \ge 1/2$ and
logistic weight dynamics, the population reaches consensus unconditionally (without symmetry) and
every edge weight converges to $\mathbf{1}\{w_{ij}(0) > 0\}$. -/
theorem consensus_of_logistic_ge_half {N : ℕ} {φ : ℝ → ℝ} {c : ℝ}
    {x : ℝ → Fin N → ℝ} {w : ℝ → Matrix (Fin N) (Fin N) ℝ}
    (hstd : StandardAssumptions N φ (x 0) (w 0))
    (hlog : IsLogisticWeightDynamics N φ x w)
    (hc : 1 / 2 ≤ c) (hφ : ∀ r ∈ Set.Icc (-2 : ℝ) 2, c < φ r) :
    ReachesConsensus x ∧
      ∀ i j : Fin N, Tendsto (fun t ↦ w t i j) atTop (𝓝 (if 0 < w 0 i j then 1 else 0)) := by
  have hlog' := isLogisticWeightDynamics_iff.mp hlog
  obtain ⟨_, hLφ⟩ := hstd.phi_lipschitz
  obtain ⟨r₀, hr₀_mem, hr₀_min⟩ :=
    isCompact_Icc.exists_isMinOn ⟨0, by norm_num⟩ hLφ.continuousOn
  have hc_pos : 0 < c := lt_of_lt_of_le (by norm_num) hc
  have hφ_r₀ : 1 / 2 < φ r₀ := lt_of_le_of_lt hc (hφ r₀ hr₀_mem)
  set η : ℝ := 2 * φ r₀ - 1
  have hη_pos : 0 < η := by linarith
  have hge_all : ∀ t ≥ 0, ∀ i j : Fin N, η ≤ 2 * φ (x t j - x t i) - 1 := fun t ht i j ↦ by
    have h1 : φ r₀ ≤ φ (x t j - x t i) := hr₀_min (hlog'.opinion_diff_mem_Icc ht i j)
    linarith
  have hw_mono : ∀ i j : Fin N, ∀ t ≥ 0, w 0 i j ≤ w t i j := by
    intro i j t ht
    by_cases hij : i = j
    · subst hij
      rw [hlog'.diag_eq_one 0 le_rfl i, hlog'.diag_eq_one t ht i]
    · have hbd := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul
        (V := fun r ↦ -w r i j)
        (V' := fun r ↦ -(w r i j * (1 - w r i j) * (2 * φ (x r j - x r i) - 1)))
        (a := 0) (lam := 0)
        (hlog'.continuousOn_weight i j).neg
        (fun r hr ↦ (logistic_deriv_eq hlog hr hij).neg.hasDerivWithinAt)
        (fun r hr ↦ by
          have hw := hlog'.weight_mem_box r hr i j
          have hpos : 0 ≤ w r i j * (1 - w r i j) * (2 * φ (x r j - x r i) - 1) :=
            mul_nonneg (mul_nonneg hw.1 (sub_nonneg.mpr hw.2))
              (le_trans hη_pos.le (hge_all r hr i j))
          linarith)
        ht
      simp only [neg_zero, zero_mul, Real.exp_zero, mul_one] at hbd
      linarith
  have hcons : ReachesConsensus x := by
    by_cases hN : N = 0
    · subst hN
      rw [reachesConsensus_iff]
      exact ⟨0, by norm_num, fun i ↦ Fin.elim0 i⟩
    · have : NeZero N := ⟨hN⟩
      let g : Fin N × Fin N → ℝ := fun p ↦ if 0 < w 0 p.1 p.2 then w 0 p.1 p.2 else 1
      let δ₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty g
      have hδ₀_pos : 0 < δ₀ := by
        rw [Finset.lt_inf'_iff]
        intro p _
        dsimp [g]
        split_ifs with h
        · exact h
        · exact zero_lt_one
      have hw_lb : ∀ i j : Fin N, 0 < w 0 i j → ∀ t ≥ 0, δ₀ ≤ w t i j := fun i j hij t ht ↦ by
        have h1 : δ₀ ≤ g (i, j) := Finset.inf'_le g (Finset.mem_univ (i, j))
        dsimp [g] at h1
        simp only [hij, ↓reduceIte] at h1
        exact h1.trans (hw_mono i j t ht)
      exact consensus_of_edge_lower_bound hstd hlog' hc_pos hφ hδ₀_pos hw_lb
  refine ⟨hcons, fun i j ↦ ?_⟩
  by_cases hpos : 0 < w 0 i j
  · simp only [hpos, ↓reduceIte]
    by_cases hij : i = j
    · subst hij
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact (hlog'.diag_eq_one t ht i).symm
    · exact logistic_tendsto_one_of_pos_of_ge hlog hij le_rfl hη_pos hpos
        (fun t ht ↦ hge_all t ht i j)
  · simp only [hpos, ↓reduceIte]
    have hw0 : w 0 i j = 0 := le_antisymm (not_lt.mp hpos) (hlog'.weight_mem_box 0 le_rfl i j).1
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (logistic_zero_weight_invariant hstd hlog hw0 t ht).symm

/-- **Corollary 3.3** (`Corollary: limit of w_ij (exp,logistic)`, `main.tex:315-326`):
complete classification of $\lim_{t \to \infty} w_{ij}(t)$ under full-support interactions,
logistic weight dynamics, and symmetric edge weights $w_{ij}(t) = w_{ji}(t)$ (recording the
boundary regimes $w_{ij}(0) = 1$ and $2\phi(0) = 1$ omitted in the paper; see
`README.md#formalization-notes`). -/
theorem logistic_weight_limit_of_cases {N : ℕ} {φ : ℝ → ℝ} {c : ℝ}
    {x : ℝ → Fin N → ℝ} {w : ℝ → Matrix (Fin N) (Fin N) ℝ}
    (hstd : StandardAssumptions N φ (x 0) (w 0))
    (hlog : IsLogisticWeightDynamics N φ x w)
    (hc : 0 < c) (hφ : ∀ r ∈ Set.Icc (-2 : ℝ) 2, c < φ r)
    (hw_symm : ∀ t ≥ 0, ∀ i j, w t i j = w t j i) (i j : Fin N) :
    (w 0 i j = 0 → Tendsto (fun t ↦ w t i j) atTop (𝓝 0)) ∧
    (w 0 i j = 1 → Tendsto (fun t ↦ w t i j) atTop (𝓝 1)) ∧
    (0 < w 0 i j → w 0 i j < 1 →
      Tendsto (fun t ↦ x t j - x t i) atTop (𝓝 0) → 1 < 2 * φ 0 →
      Tendsto (fun t ↦ w t i j) atTop (𝓝 1)) ∧
    (w 0 i j < 1 →
      (2 * φ 0 < 1 ∨ ¬ Tendsto (fun t ↦ x t j - x t i) atTop (𝓝 0)) →
      Tendsto (fun t ↦ w t i j) atTop (𝓝 0)) := by
  have hlog' := isLogisticWeightDynamics_iff.mp hlog
  have hsep := cluster_separation_of_fullSupport hstd
    (weightDynamicsAssumptions_logistic N) hlog' hc hφ hw_symm
  obtain ⟨_, hLφ⟩ := hstd.phi_lipschitz
  have hφ_cont : ContinuousOn φ (Set.Icc (-2 : ℝ) 2) := hLφ.continuousOn
  refine ⟨fun hw0 ↦ ?_, fun hw1 ↦ ?_, fun hw0 hw1 hdiff hφ0 ↦ ?_, fun hw1 hcond ↦ ?_⟩
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (logistic_zero_weight_invariant hstd hlog hw0 t ht).symm
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (logistic_one_weight_invariant hstd hlog hw1 t ht).symm
  · have hij : i ≠ j := by intro h; subst h; linarith [hlog'.diag_eq_one 0 le_rfl i]
    have hφ_lim : Tendsto (fun t ↦ φ (x t j - x t i)) atTop (𝓝 (φ 0)) := by
      refine (hφ_cont.continuousWithinAt (by norm_num : (0 : ℝ) ∈ Set.Icc (-2 : ℝ) 2)).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hdiff ?_)
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact hlog'.opinion_diff_mem_Icc ht i j
    set η : ℝ := (2 * φ 0 - 1) / 2
    have hη_pos : 0 < η := by dsimp [η]; linarith
    obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp hφ_lim (η / 2) (by positivity)
    set a : ℝ := max T 0
    have ha0 : 0 ≤ a := le_max_right T 0
    have hwa_pos : 0 < w a i j :=
      lt_of_lt_of_le (mul_pos hw0 (Real.exp_pos (-a)))
        (logistic_weight_pos_of_pos hstd hlog hw0 a ha0)
    have hge : ∀ t ≥ a, η ≤ 2 * φ (x t j - x t i) - 1 := fun t ht ↦ by
      have h1 := hT t ((le_max_left T 0).trans ht)
      rw [Real.dist_eq, abs_lt] at h1
      dsimp [η] at h1 ⊢
      linarith
    exact logistic_tendsto_one_of_pos_of_ge hlog hij ha0 hη_pos hwa_pos hge
  · rcases hcond with hφ0 | hnot_diff
    · by_cases hw0 : w 0 i j = 0
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        exact (logistic_zero_weight_invariant hstd hlog hw0 t ht).symm
      · by_cases hdiff : Tendsto (fun t ↦ x t j - x t i) atTop (𝓝 0)
        · have hij : i ≠ j := by intro h; subst h; linarith [hlog'.diag_eq_one 0 le_rfl i]
          have hφ_lim : Tendsto (fun t ↦ φ (x t j - x t i)) atTop (𝓝 (φ 0)) := by
            refine (hφ_cont.continuousWithinAt
              (by norm_num : (0 : ℝ) ∈ Set.Icc (-2 : ℝ) 2)).tendsto.comp
              (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hdiff ?_)
            filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
            exact hlog'.opinion_diff_mem_Icc ht i j
          set η : ℝ := (1 - 2 * φ 0) / 2
          have hη_pos : 0 < η := by dsimp [η]; linarith
          obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp hφ_lim (η / 2) (by positivity)
          set a : ℝ := max T 0
          have ha0 : 0 ≤ a := le_max_right T 0
          have hwa_lt : w a i j < 1 := by
            have h1 := logistic_weight_lt_one_of_lt_one hstd hlog hw1 a ha0
            have h2 : 0 < (1 - w 0 i j) * Real.exp (-a) :=
              mul_pos (sub_pos.mpr hw1) (Real.exp_pos (-a))
            linarith
          have hle : ∀ t ≥ a, 2 * φ (x t j - x t i) - 1 ≤ -η := fun t ht ↦ by
            have h1 := hT t ((le_max_left T 0).trans ht)
            rw [Real.dist_eq, abs_lt] at h1
            dsimp [η] at h1 ⊢
            linarith
          exact logistic_tendsto_zero_of_lt_one_of_le hlog hij ha0 hη_pos hwa_lt hle
        · exact (hsep.2 i j).resolve_left hdiff
    · exact (hsep.2 i j).resolve_left hnot_diff

/-- **Corollary 3.4** (`main.tex:328-333`): under full-support interactions, logistic weight
dynamics, and weight symmetry $w_{ij}(t) = w_{ji}(t)$, any pair with $w_{ij}(0) = 1$ converges to
the same opinion cluster ($x_j(t) - x_i(t) \to 0$). -/
theorem same_cluster_of_unit_weight {N : ℕ} {φ : ℝ → ℝ} {c : ℝ}
    {x : ℝ → Fin N → ℝ} {w : ℝ → Matrix (Fin N) (Fin N) ℝ}
    (hstd : StandardAssumptions N φ (x 0) (w 0))
    (hlog : IsLogisticWeightDynamics N φ x w)
    (hc : 0 < c) (hφ : ∀ r ∈ Set.Icc (-2 : ℝ) 2, c < φ r)
    (hw_symm : ∀ t ≥ 0, ∀ i j, w t i j = w t j i)
    {i j : Fin N} (hw1 : w 0 i j = 1) :
    Tendsto (fun t ↦ x t j - x t i) atTop (𝓝 0) := by
  have hlog' := isLogisticWeightDynamics_iff.mp hlog
  have hsep := cluster_separation_of_fullSupport hstd
    (weightDynamicsAssumptions_logistic N) hlog' hc hφ hw_symm
  rcases hsep.2 i j with hdiff | hw_zero
  · exact hdiff
  · exfalso
    have heq : (fun t ↦ w t i j) =ᶠ[atTop] (fun _ ↦ (1 : ℝ)) := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact logistic_one_weight_invariant hstd hlog hw1 t ht
    have h1 := tendsto_nhds_unique (hw_zero.congr' heq) tendsto_const_nhds
    norm_num at h1

/-- **Memory weight re-derivation note** (`main.tex:350`): under memory weight dynamics with
symmetric initial weights $w(0)^T = w(0)$ and $\phi > c > 0$, consensus also follows from
Theorem 3.1 (`cluster_separation_of_fullSupport`) since $w_{ij}(t) \ge c(1 - e^{-1}) > 0$ for
all $t \ge 1$. -/
theorem consensus_of_memory_via_theorem_3_1 {N : ℕ} {φ : ℝ → ℝ} {c : ℝ}
    {x : ℝ → Fin N → ℝ} {w : ℝ → Matrix (Fin N) (Fin N) ℝ}
    (hstd : StandardAssumptions N φ (x 0) (w 0))
    (hmem : IsMemoryWeightDynamics N φ x w)
    (hw₀_symm : (w 0).IsSymm)
    (hc : 0 < c) (hφ : ∀ r ∈ Set.Icc (-2 : ℝ) 2, c < φ r) :
    ReachesConsensus x := by
  have hmem' := isMemoryWeightDynamics_iff.mp hmem
  obtain ⟨_, hLφ⟩ := hstd.phi_lipschitz
  have hφ_cont : ContinuousOn φ (Set.Icc (-2 : ℝ) 2) := hLφ.continuousOn
  have hw_symm : ∀ t ≥ 0, ∀ i j, w t i j = w t j i := by
    intro t ht i j
    by_cases hij : i = j
    · subst hij; rfl
    · have hji : j ≠ i := Ne.symm hij
      have h1 := memory_weight_duhamel hmem hφ_cont hij ht
      have h2 := memory_weight_duhamel hmem hφ_cont hji ht
      have hw0_eq : w 0 i j = w 0 j i := (hw₀_symm.apply i j).symm
      have hint_eq : ∫ s in (0 : ℝ)..t, Real.exp (s - t) * φ (x s j - x s i) =
          ∫ s in (0 : ℝ)..t, Real.exp (s - t) * φ (x s i - x s j) := by
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [Set.uIcc_of_le ht] at hs
        have hdiff := hmem'.opinion_diff_mem_Icc hs.1 i j
        have heven : φ (x s j - x s i) = φ (x s i - x s j) := by
          rw [← hstd.phi_symm _ hdiff, neg_sub]
        rw [heven]
      rw [h1, h2, hw0_eq, hint_eq]
  have hsep := cluster_separation_of_fullSupport hstd
    (weightDynamicsAssumptions_memory N) hmem' hc hφ hw_symm
  have hdiff0 : ∀ i j : Fin N, Tendsto (fun t ↦ x t j - x t i) atTop (𝓝 0) := by
    intro i j
    by_cases hij : i = j
    · subst hij; simp
    · rcases hsep.2 i j with hdiff | hw_zero
      · exact hdiff
      · exfalso
        have hlb : ∀ t ≥ 1, c * (1 - Real.exp (-1)) ≤ w t i j := fun t ht ↦ by
          have ht0 : 0 ≤ t := zero_le_one.trans ht
          have hduh := memory_weight_duhamel hmem hφ_cont hij ht0
          have hw0_nn : 0 ≤ Real.exp (-t) * w 0 i j :=
            mul_nonneg (Real.exp_pos _).le (hmem'.weight_mem_box 0 le_rfl i j).1
          have hconst_int : ∫ s in (0 : ℝ)..t, Real.exp (s - t) * c = c * (1 - Real.exp (-t)) := by
            have hftc : ∀ s ∈ Set.uIcc (0 : ℝ) t,
                HasDerivAt (fun u ↦ Real.exp (u - t) * c) (Real.exp (s - t) * c) s := fun s _ ↦ by
              simpa using ((Real.hasDerivAt_exp (s - t)).scomp s
                ((hasDerivAt_id s).sub_const t)).mul_const c
            have hint : IntervalIntegrable (fun s ↦ Real.exp (s - t) * c) volume 0 t :=
              (((Real.continuous_exp.comp (continuous_id.sub continuous_const)).mul
                continuous_const).continuousOn).intervalIntegrable_of_Icc ht0
            rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hftc hint]
            simp only [sub_self, Real.exp_zero, zero_sub]; ring
          have hint_le : ∫ s in (0 : ℝ)..t, Real.exp (s - t) * c ≤
              ∫ s in (0 : ℝ)..t, Real.exp (s - t) * φ (x s j - x s i) := by
            have h1 : IntervalIntegrable (fun s ↦ Real.exp (s - t) * c) volume 0 t :=
              (((Real.continuous_exp.comp (continuous_id.sub continuous_const)).mul
                continuous_const).continuousOn).intervalIntegrable_of_Icc ht0
            have h2 : IntervalIntegrable
                (fun s ↦ Real.exp (s - t) * φ (x s j - x s i)) volume 0 t :=
              (((Real.continuous_exp.comp (continuous_id.sub continuous_const)).continuousOn).mul
                (hφ_cont.comp
                  (((hmem'.continuousOn_opinion j).sub (hmem'.continuousOn_opinion i)).mono
                    Set.Icc_subset_Ici_self)
                  (fun s hs ↦ hmem'.opinion_diff_mem_Icc hs.1 i j))).intervalIntegrable_of_Icc ht0
            exact intervalIntegral.integral_mono_on ht0 h1 h2 fun s hs ↦
              mul_le_mul_of_nonneg_left (hφ _ (hmem'.opinion_diff_mem_Icc hs.1 i j)).le
                (Real.exp_pos _).le
          have hexp_le : Real.exp (-t) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
          have h1e : c * (1 - Real.exp (-1)) ≤ c * (1 - Real.exp (-t)) :=
            mul_le_mul_of_nonneg_left (by linarith) hc.le
          linarith
        have hcpos : 0 < c * (1 - Real.exp (-1)) :=
          mul_pos hc (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num)))
        have hev : ∀ᶠ t in atTop, c * (1 - Real.exp (-1)) ≤ w t i j := by
          filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
          exact hlb t ht
        have hle := ge_of_tendsto hw_zero hev
        linarith
  obtain ⟨xStar, hxStar_mem, hxStar_lim⟩ := hsep.1
  by_cases hN : N = 0
  · subst hN
    rw [reachesConsensus_iff]
    exact ⟨0, by norm_num, fun i ↦ Fin.elim0 i⟩
  · have : NeZero N := ⟨hN⟩
    rw [reachesConsensus_iff]
    refine ⟨xStar 0, hxStar_mem 0, fun i ↦ ?_⟩
    have h0i := hdiff0 i 0
    have hsub : Tendsto (fun t ↦ x t 0 - x t i) atTop (𝓝 (xStar 0 - xStar i)) :=
      (hxStar_lim 0).sub (hxStar_lim i)
    have heq : xStar 0 - xStar i = 0 := tendsto_nhds_unique hsub h0i
    have hxi : xStar i = xStar 0 := by linarith
    simpa [hxi] using hxStar_lim i

/-- **Remark 3.2 (bridge separation under logistic dynamics)** (`main.tex:335-338`): if initial
subsets $\mathcal{C}_1, \mathcal{C}_2$ have no direct edges between them in $w(0)$, they remain
disconnected for all $t \ge 0$ under logistic weight dynamics. -/
theorem logistic_bridge_zero_weight {N : ℕ} {φ : ℝ → ℝ}
    {x₀ : Fin N → ℝ} {w₀ : Matrix (Fin N) (Fin N) ℝ}
    {x : ℝ → Fin N → ℝ} {w : ℝ → Matrix (Fin N) (Fin N) ℝ}
    (hstd : StandardAssumptions N φ x₀ w₀)
    (hlog : IsLogisticWeightDynamics N φ x w)
    {C₁ C₂ : Finset (Fin N)}
    (hzero : ∀ i ∈ C₁, ∀ j ∈ C₂, w 0 i j = 0 ∧ w 0 j i = 0) :
    ∀ t ≥ 0, ∀ i ∈ C₁, ∀ j ∈ C₂, w t i j = 0 ∧ w t j i = 0 := fun t ht i hi j hj ↦
  ⟨logistic_zero_weight_invariant hstd hlog (hzero i hi j hj).1 t ht,
    logistic_zero_weight_invariant hstd hlog (hzero i hi j hj).2 t ht⟩

end

end Papers.arxiv_2602_03738
