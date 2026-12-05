module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adeel Mahmood, "Weighted Unequal Error
   Protection over a Rayleigh Fading Channel", arXiv:2602.24225 (v2),
   https://arxiv.org/abs/2602.24225v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2602_24225.PDSOptimization

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Algebra.Order.Field

/-!
# Dynamic Programming Reduction and Two-Layer Reparameterization for PDS

Formalizes the dynamic-programming / Bellman value-function reduction for general $K$, the
two-layer objective $w(\alpha)$ and smooth extension $\tilde{w}(\alpha)$, the order-preserving
bijection $q(\alpha) : (\alpha^\prime, 1) \to (0, \infty)$, and the auxiliary functions $L(q)$ and
$h(q)$ with their boundary limits and exact derivatives from Section III and Appendix I of Adeel
Mahmood, *"Weighted Unequal Error Protection over a Rayleigh Fading Channel"*
(`arXiv:2602.24225v2`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2602_24225.pdsBudgetThreshold`, `pdsStepReward`, `pdsSuffixBudget`,
  `pdsSuffixFeasible`, `pdsSuffixObj`, `pdsBellmanValue`, `pdsBellmanValue_zero_one`,
  `pdsBellmanValue_last`, `pdsBellmanValue_bellman`: Bellman recursion and optimal-value reduction
  for general $K$.
* `Papers.arxiv_2602_24225.pdsTwoLayerObj`, `pdsTwoLayerCutoff`, `pdsTwoLayerSmoothObj`,
  `pdsTwoLayerSmoothDeriv`, `pdsAlphaToQ`, `pdsQToAlpha`, `bijOn_pdsAlphaToQ`: two-layer reduction
  and $q$-reparameterization.
* `Papers.arxiv_2602_24225.pdsTwoLayerEqLHS`, `pdsTwoLayerH`, `hasDerivAt_pdsTwoLayerEqLHS`,
  `hasDerivAt_pdsTwoLayerH`, `tendsto_pdsTwoLayerEqLHS_nhdsGT_zero`,
  `tendsto_pdsTwoLayerEqLHS_atTop`: derivatives and endpoint limits of $L(q)$ and $h(q)$.

## Source correspondence

* `main.tex` (`arXiv:2602.24225v2`): Section III and Appendix I.

## Formalization Notes

None.
-/

public section
noncomputable section
namespace Papers.arxiv_2602_24225

open Filter Real Set
open scoped BigOperators Topology

/-! ### 1. Dynamic-programming / Bellman formulation -/

section BellmanFormulation

/-- Remaining-budget outage threshold $\tau(s, \alpha)$ (`main.tex:2867`). -/
def pdsBudgetThreshold (P R s α : ℝ) : EReal :=
  if 0 < (2 : ℝ) ^ R * (α - s) + s then
    ((((2 : ℝ) ^ R - 1) / (P * ((2 : ℝ) ^ R * (α - s) + s)) : ℝ) : EReal)
  else ⊤

theorem pdsBudgetThreshold_def (P R s α : ℝ) :
    pdsBudgetThreshold P R s α =
      if 0 < (2 : ℝ) ^ R * (α - s) + s then
        ((((2 : ℝ) ^ R - 1) / (P * ((2 : ℝ) ^ R * (α - s) + s)) : ℝ) : EReal)
      else ⊤ := by rfl

/-- Single-step dynamic-programming reward $r_i(s, \alpha) = \exp(-\tau(s, \alpha)/\sigma^2) d_i$
(`main.tex:2874`). -/
def pdsStepReward {K : ℕ} (P R σSq : ℝ) (d : Fin K → ℝ) (i : Fin K) (s α : ℝ) : ℝ :=
  erealExpNegDiv (pdsBudgetThreshold P R s α) σSq * d i

@[simp]
theorem pdsStepReward_apply {K : ℕ} (P R σSq : ℝ) (d : Fin K → ℝ) (i : Fin K) (s α : ℝ) :
    pdsStepReward P R σSq d i s α = erealExpNegDiv (pdsBudgetThreshold P R s α) σSq * d i := by rfl

theorem pdsStepReward_eq_pdsLayerGain {K : ℕ} {P R σSq : ℝ} (hP : 0 < P) (hσ : 0 < σSq)
    (d : Fin K → ℝ) (i : Fin K) (s α : ℝ) :
    pdsStepReward P R σSq d i s α =
      pdsLayerGain (snrRatio R P σSq) ((2 : ℝ) ^ R * (α - s) + s) * d i := by
  dsimp [pdsStepReward, pdsBudgetThreshold]; split_ifs with h
  · rw [erealExpNegDiv_coe, pdsLayerGain_of_pos h, snrRatio_def]
    congr 2; field_simp [hP.ne', hσ.ne', h.ne']
  · rw [erealExpNegDiv_top, pdsLayerGain_of_nonpos (not_lt.mp h)]

/-- Remaining power budget $s_j = s - \sum_{t \le k < j} \alpha_k$ at stage $j \ge t$. -/
def pdsSuffixBudget {K : ℕ} (t : Fin K) (s : ℝ) (α : Fin K → ℝ) (j : Fin K) : ℝ :=
  s - ∑ k ∈ Finset.univ.filter (fun k : Fin K ↦ t ≤ k ∧ k < j), α k

theorem pdsSuffixBudget_def {K : ℕ} (t : Fin K) (s : ℝ) (α : Fin K → ℝ) (j : Fin K) :
    pdsSuffixBudget t s α j =
      s - ∑ k ∈ Finset.univ.filter (fun k : Fin K ↦ t ≤ k ∧ k < j), α k := by rfl

/-- Feasible suffix allocations on stages $j \ge t$ summing to $s$ (`main.tex:2878`). -/
def pdsSuffixFeasible {K : ℕ} (t : Fin K) (s : ℝ) : Set (Fin K → ℝ) :=
  {α | (∀ j, t ≤ j → 0 ≤ α j) ∧ ∑ j ∈ Finset.univ.filter (t ≤ ·), α j = s}

/-- Suffix reward sum $\sum_{j \ge t} r_j(s_j, \alpha_j)$ (`main.tex:2879`). -/
def pdsSuffixObj {K : ℕ} (P R σSq : ℝ) (d : Fin K → ℝ) (t : Fin K) (s : ℝ) (α : Fin K → ℝ) : ℝ :=
  ∑ j ∈ Finset.univ.filter (t ≤ ·), pdsStepReward P R σSq d j (pdsSuffixBudget t s α j) (α j)

/-- Dynamic-programming value function $V_t(s)$ (`main.tex:2878`). -/
def pdsBellmanValue {K : ℕ} (P R σSq : ℝ) (d : Fin K → ℝ) (t : Fin K) (s : ℝ) : ℝ :=
  sSup (pdsSuffixObj P R σSq d t s '' pdsSuffixFeasible t s)

theorem pdsBellmanValue_def {K : ℕ} (P R σSq : ℝ) (d : Fin K → ℝ) (t : Fin K) (s : ℝ) :
    pdsBellmanValue P R σSq d t s =
      sSup (pdsSuffixObj P R σSq d t s '' pdsSuffixFeasible t s) := by rfl

private lemma pdsLayerGain_le_one {θ : ℝ} (hθ : 0 < θ) (x : ℝ) : pdsLayerGain θ x ≤ 1 := by
  rw [pdsLayerGain_def]; split_ifs with hx
  · exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hθ.le) hx.le)
  · exact zero_le_one

private lemma pdsSuffixBudget_eq_add_residual {K : ℕ} {t : Fin K} {s : ℝ} {α : Fin K → ℝ}
    (hsum : ∑ j ∈ Finset.univ.filter (t ≤ ·), α j = s) {j : Fin K} (hj : t ≤ j) :
    pdsSuffixBudget t s α j = α j + residualPower α j := by
  have hpart : Finset.univ.filter (t ≤ ·) =
      Finset.univ.filter (fun k : Fin K ↦ t ≤ k ∧ k < j) ∪
        insert j (Finset.univ.filter (j < ·)) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_insert, Fin.le_def, Fin.lt_def, Fin.ext_iff]; omega
  have hdisj : Disjoint (Finset.univ.filter (fun k : Fin K ↦ t ≤ k ∧ k < j))
      (insert j (Finset.univ.filter (j < ·))) :=
    Finset.disjoint_left.mpr fun k hk1 hk2 ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.lt_def, Fin.ext_iff] at hk1 hk2; omega
  rw [pdsSuffixBudget, ← hsum, hpart, Finset.sum_union hdisj,
    Finset.sum_insert (by simp : j ∉ Finset.univ.filter (j < ·)), ← residualPower_def]; ring

private lemma pdsSuffixObj_eq_sum_pdsLayerGain {K : ℕ} {P R σSq : ℝ} (hP : 0 < P) (hσ : 0 < σSq)
    (d : Fin K → ℝ) {t : Fin K} {s : ℝ} {α : Fin K → ℝ} (hα : α ∈ pdsSuffixFeasible t s) :
    pdsSuffixObj P R σSq d t s α =
      ∑ j ∈ Finset.univ.filter (t ≤ ·),
        pdsLayerGain (snrRatio R P σSq) (pdsToTransformed R α j) * d j :=
  Finset.sum_congr rfl fun j hj ↦ by
    rw [pdsStepReward_eq_pdsLayerGain hP hσ,
      pdsSuffixBudget_eq_add_residual hα.2 (Finset.mem_filter.mp hj).2, pdsToTransformed_def]
    congr 2; ring

private lemma pdsSuffixFeasible_nonempty {K : ℕ} (t : Fin K) {s : ℝ} (hs : 0 ≤ s) :
    (pdsSuffixFeasible t s).Nonempty :=
  ⟨Pi.single t s, fun j _ ↦ by by_cases h : j = t <;> simp [h, hs], by
    rw [Finset.sum_eq_single t (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj])
      (fun h ↦ absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ t, le_rfl⟩) h)]; simp⟩

private lemma pdsSuffixObj_bddAbove {K : ℕ} {P R σSq : ℝ} (hP : 0 < P) (hR : 0 < R) (hσ : 0 < σSq)
    {d : Fin K → ℝ} (hd : ∀ i, 0 ≤ d i) (t : Fin K) (s : ℝ) :
    BddAbove (pdsSuffixObj P R σSq d t s '' pdsSuffixFeasible t s) :=
  ⟨∑ j : Fin K, d j, by
    rintro _ ⟨α, hα, rfl⟩; rw [pdsSuffixObj_eq_sum_pdsLayerGain hP hσ d hα]
    exact (Finset.sum_le_sum fun j _ ↦
      mul_le_of_le_one_left (hd j) (pdsLayerGain_le_one (snrRatio_pos hR hP hσ) _)).trans
      (Finset.sum_le_univ_sum_of_nonneg hd)⟩

/-- Optimal-value identity $V_1(1) = \sup_{\vec{\alpha} \in \Delta^{K-1}} \sum_i
\exp(-\tau_i/\sigma^2) d_i$ (`main.tex:2883`). -/
theorem pdsBellmanValue_zero_one {K : ℕ} (hK : 0 < K) {P R σSq : ℝ} (hP : 0 < P) (hσ : 0 < σSq)
    (d : Fin K → ℝ) :
    pdsBellmanValue P R σSq d ⟨0, hK⟩ 1 = sSup (pdsAsympObj P R σSq d '' probSimplex K) := by
  have hfilt : Finset.univ.filter ((⟨0, hK⟩ : Fin K) ≤ ·) = Finset.univ := by
    ext j; simp [Fin.le_def]
  have hfeas : pdsSuffixFeasible (⟨0, hK⟩ : Fin K) 1 = probSimplex K := by
    ext α; rw [mem_probSimplex_iff]; simp [pdsSuffixFeasible, Fin.le_def]
  rw [pdsBellmanValue, hfeas]; congr 1; ext y; simp only [mem_image]
  exact exists_congr fun α ↦ and_congr_right fun hα ↦ by
    rw [pdsSuffixObj_eq_sum_pdsLayerGain hP hσ d (hfeas.symm ▸ hα), hfilt,
      pdsAsympObj_eq_pdsTransformedObj hP hσ, pdsTransformedObj_def]

/-- Terminal Bellman value $V_K(s) = g_\theta(s) d_K$ for $s \ge 0$. -/
theorem pdsBellmanValue_last {K : ℕ} {P R σSq : ℝ} (hP : 0 < P) (hσ : 0 < σSq)
    (d : Fin (K + 1) → ℝ) {s : ℝ} (hs : 0 ≤ s) :
    pdsBellmanValue P R σSq d (Fin.last K) s =
      pdsLayerGain (snrRatio R P σSq) s * d (Fin.last K) := by
  have hfilt : Finset.univ.filter (Fin.last K ≤ ·) = {Fin.last K} := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h ↦ le_antisymm (Fin.le_last j) h, (· ▸ le_rfl)⟩
  rw [pdsBellmanValue, show pdsSuffixObj P R σSq d (Fin.last K) s ''
      pdsSuffixFeasible (Fin.last K) s = {pdsLayerGain (snrRatio R P σSq) s * d (Fin.last K)} from
    Set.ext fun y ↦ ⟨by
      rintro ⟨α, hα, rfl⟩
      have hα_last : α (Fin.last K) = s := by
        have h := hα.2; rwa [hfilt, Finset.sum_singleton] at h
      rw [pdsSuffixObj_eq_sum_pdsLayerGain hP hσ d hα, hfilt, Finset.sum_singleton,
        pdsToTransformed_def, residualPower_last, mul_zero, sub_zero, hα_last, mem_singleton_iff],
      by
      rintro rfl
      have hmem : Pi.single (Fin.last K) s ∈ pdsSuffixFeasible (Fin.last K) s :=
        ⟨fun j _ ↦ by by_cases h : j = Fin.last K <;> simp [h, hs],
          by rw [hfilt, Finset.sum_singleton]; simp⟩
      refine ⟨Pi.single (Fin.last K) s, hmem, ?_⟩
      rw [pdsSuffixObj_eq_sum_pdsLayerGain hP hσ d hmem, hfilt, Finset.sum_singleton,
        pdsToTransformed_def, residualPower_last, mul_zero, sub_zero]; simp⟩,
    csSup_singleton]

/-- Bellman recursion $V_t(s) = \sup_{\alpha \in [0, s]} (r_t(s, \alpha) + V_{t+1}(s - \alpha))$
for $t + 1 < K$ and $s \ge 0$. -/
theorem pdsBellmanValue_bellman {K : ℕ} {P R σSq : ℝ} (hP : 0 < P) (hR : 0 < R) (hσ : 0 < σSq)
    {d : Fin K → ℝ} (hd : ∀ i, 0 ≤ d i) {t t' : Fin K} (htt' : t'.1 = t.1 + 1)
    {s : ℝ} (hs : 0 ≤ s) :
    pdsBellmanValue P R σSq d t s =
      sSup ((fun α : ℝ ↦ pdsStepReward P R σSq d t s α + pdsBellmanValue P R σSq d t' (s - α)) ''
        Icc 0 s) := by
  have hlt : t < t' := Fin.lt_def.mpr (by omega)
  have hfilt_split : Finset.univ.filter (t ≤ ·) = insert t (Finset.univ.filter (t' ≤ ·)) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.le_def, Fin.ext_iff]; omega
  have ht_not : t ∉ Finset.univ.filter (t' ≤ ·) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]; omega
  have hobj_split : ∀ α ∈ pdsSuffixFeasible t s,
      pdsSuffixObj P R σSq d t s α =
        pdsStepReward P R σSq d t s (α t) + pdsSuffixObj P R σSq d t' (s - α t) α := fun α hα ↦ by
    have hsum' : ∑ j ∈ Finset.univ.filter (t' ≤ ·), α j = s - α t := by
      have h := hα.2; rw [hfilt_split, Finset.sum_insert ht_not] at h; linarith
    have hα' : α ∈ pdsSuffixFeasible t' (s - α t) := ⟨fun j hj ↦ hα.1 j (hlt.le.trans hj), hsum'⟩
    rw [pdsSuffixObj_eq_sum_pdsLayerGain hP hσ d hα, hfilt_split, Finset.sum_insert ht_not,
      ← pdsSuffixObj_eq_sum_pdsLayerGain hP hσ d hα', pdsStepReward_eq_pdsLayerGain hP hσ]
    have hbud : pdsSuffixBudget t s α t = s := by
      rw [pdsSuffixBudget, Finset.sum_eq_zero, sub_zero]
      intro k hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      exact absurd (hk.1.trans_lt hk.2) (lt_irrefl t)
    have hres : residualPower α t = s - α t := by
      have h := pdsSuffixBudget_eq_add_residual hα.2 le_rfl; rw [hbud] at h; linarith
    rw [pdsToTransformed_def, hres]; congr 3; ring
  have hrhs_bdd : BddAbove ((fun α : ℝ ↦ pdsStepReward P R σSq d t s α +
      pdsBellmanValue P R σSq d t' (s - α)) '' Icc 0 s) := by
    refine ⟨d t + ∑ j : Fin K, d j, ?_⟩; rintro _ ⟨α, hα, rfl⟩
    have h1 : pdsStepReward P R σSq d t s α ≤ d t := by
      rw [pdsStepReward_eq_pdsLayerGain hP hσ]
      exact mul_le_of_le_one_left (hd t) (pdsLayerGain_le_one (snrRatio_pos hR hP hσ) _)
    have h2 : pdsBellmanValue P R σSq d t' (s - α) ≤ ∑ j : Fin K, d j :=
      csSup_le ((pdsSuffixFeasible_nonempty t' (sub_nonneg.mpr hα.2)).image _) fun _ ⟨β, hβ, e⟩ ↦ by
        rw [← e, pdsSuffixObj_eq_sum_pdsLayerGain hP hσ d hβ]
        exact (Finset.sum_le_sum fun j _ ↦
          mul_le_of_le_one_left (hd j) (pdsLayerGain_le_one (snrRatio_pos hR hP hσ) _)).trans
          (Finset.sum_le_univ_sum_of_nonneg hd)
    linarith
  refine le_antisymm (csSup_le ((pdsSuffixFeasible_nonempty t hs).image _) ?_)
    (csSup_le ⟨_, 0, ⟨le_rfl, hs⟩, rfl⟩ ?_)
  · rintro _ ⟨α, hα, rfl⟩
    have hsum' : ∑ j ∈ Finset.univ.filter (t' ≤ ·), α j = s - α t := by
      have h := hα.2; rw [hfilt_split, Finset.sum_insert ht_not] at h; linarith
    have hnn' : 0 ≤ ∑ j ∈ Finset.univ.filter (t' ≤ ·), α j :=
      Finset.sum_nonneg fun j hj ↦ hα.1 j (hlt.le.trans (Finset.mem_filter.mp hj).2)
    have hle_val : pdsSuffixObj P R σSq d t' (s - α t) α ≤
        pdsBellmanValue P R σSq d t' (s - α t) :=
      le_csSup (pdsSuffixObj_bddAbove hP hR hσ hd t' (s - α t))
        ⟨α, ⟨fun j hj ↦ hα.1 j (hlt.le.trans hj), hsum'⟩, rfl⟩
    have hle_rhs := le_csSup hrhs_bdd ⟨α t, ⟨hα.1 t le_rfl, by linarith⟩, rfl⟩
    rw [hobj_split α hα]; linarith
  · rintro _ ⟨a, ha, rfl⟩
    suffices pdsBellmanValue P R σSq d t' (s - a) ≤
        pdsBellmanValue P R σSq d t s - pdsStepReward P R σSq d t s a by linarith
    refine csSup_le ((pdsSuffixFeasible_nonempty t' (sub_nonneg.mpr ha.2)).image _) ?_
    rintro _ ⟨β, hβ, rfl⟩
    let γ : Fin K → ℝ := fun j ↦ if j = t then a else β j
    have hrest : ∑ j ∈ Finset.univ.filter (t' ≤ ·), γ j = s - a := by
      rw [← hβ.2]; refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hne : j ≠ t := fun e ↦ ht_not (e ▸ hj); simp [γ, hne]
    have hγ_feas : γ ∈ pdsSuffixFeasible t s :=
      ⟨fun j hj ↦ by
        dsimp [γ]; split_ifs with hjt; · exact ha.1
        exact hβ.1 j (Fin.le_def.mpr (by
          have : t.1 ≤ j.1 := hj; have : j.1 ≠ t.1 := fun e ↦ hjt (Fin.ext e); omega)),
      by rw [hfilt_split, Finset.sum_insert ht_not]; simp [γ, hrest]⟩
    have hγ' : γ ∈ pdsSuffixFeasible t' (s - a) :=
      ⟨fun j hj ↦ by
        have hne : j ≠ t := fun e ↦ ht_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e ▸ hj⟩)
        simp [γ, hne, hβ.1 j hj], hrest⟩
    have hγ_eq : pdsSuffixObj P R σSq d t' (s - a) γ = pdsSuffixObj P R σSq d t' (s - a) β := by
      rw [pdsSuffixObj_eq_sum_pdsLayerGain hP hσ d hγ', pdsSuffixObj_eq_sum_pdsLayerGain hP hσ d hβ]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hne : j ≠ t := fun e ↦ ht_not (e ▸ hj)
      have hres_eq : residualPower γ j = residualPower β j := Finset.sum_congr rfl fun k hk ↦ by
        have hkt : k ≠ t := fun e ↦ absurd ((hlt.trans_le (Finset.mem_filter.mp hj).2).trans
          (Finset.mem_filter.mp hk).2) (e ▸ lt_irrefl t)
        simp [γ, hkt]
      simp [pdsToTransformed_def, γ, hne, hres_eq]
    have hle_V : pdsSuffixObj P R σSq d t s γ ≤ pdsBellmanValue P R σSq d t s :=
      le_csSup (pdsSuffixObj_bddAbove hP hR hσ hd t s) ⟨γ, hγ_feas, rfl⟩
    rw [hobj_split γ hγ_feas, show γ t = a by simp [γ], hγ_eq] at hle_V; linarith

end BellmanFormulation

/-! ### 2. Two-layer objective, $q$-reparameterization, and auxiliary function $h(q)$ -/

section TwoLayerSetup

/-- Two-layer PDS objective $w(\alpha) = \mathrm{pdsAsympObj}\, P\, R\, \sigma^2\, d\,
![\alpha, 1 - \alpha]$ (`main.tex:2915`). -/
def pdsTwoLayerObj (P R σSq : ℝ) (d : Fin 2 → ℝ) (α : ℝ) : ℝ :=
  pdsAsympObj P R σSq d ![α, 1 - α]

@[simp] theorem pdsTwoLayerObj_apply (P R σSq : ℝ) (d : Fin 2 → ℝ) (α : ℝ) :
    pdsTwoLayerObj P R σSq d α = pdsAsympObj P R σSq d ![α, 1 - α] := by rfl

/-- Activation threshold $\alpha' = (2^R - 1)/2^R$ (`main.tex:2923`). -/
def pdsTwoLayerCutoff (R : ℝ) : ℝ := ((2 : ℝ) ^ R - 1) / (2 : ℝ) ^ R

theorem pdsTwoLayerCutoff_def (R : ℝ) :
    pdsTwoLayerCutoff R = ((2 : ℝ) ^ R - 1) / (2 : ℝ) ^ R := by rfl

theorem pdsTwoLayerCutoff_mem_Ioo {R : ℝ} (hR : 0 < R) :
    pdsTwoLayerCutoff R ∈ Ioo (0 : ℝ) 1 := by
  have h2R : (1 : ℝ) < (2 : ℝ) ^ R := Real.one_lt_rpow (by norm_num) hR
  exact ⟨div_pos (sub_pos.mpr h2R) (zero_lt_one.trans h2R),
    (div_lt_one (zero_lt_one.trans h2R)).mpr (by linarith)⟩

/-- Smooth two-layer objective $\tilde{w}(\alpha) = e^{-\theta/(2^R(\alpha-1)+1)} d_1 +
e^{-\theta/(1-\alpha)} d_2$ on $(\alpha', 1)$ (`main.tex:2940`). -/
def pdsTwoLayerSmoothObj (R θ : ℝ) (d : Fin 2 → ℝ) (α : ℝ) : ℝ :=
  Real.exp (-θ / ((2 : ℝ) ^ R * (α - 1) + 1)) * d 0 + Real.exp (-θ / (1 - α)) * d 1

@[simp] theorem pdsTwoLayerSmoothObj_apply (R θ : ℝ) (d : Fin 2 → ℝ) (α : ℝ) :
    pdsTwoLayerSmoothObj R θ d α =
      Real.exp (-θ / ((2 : ℝ) ^ R * (α - 1) + 1)) * d 0 + Real.exp (-θ / (1 - α)) * d 1 := by rfl

/-- Explicit derivative $\tilde{w}'(\alpha)$ on $(\alpha', 1)$ (`main.tex:2948`). -/
def pdsTwoLayerSmoothDeriv (R θ : ℝ) (d : Fin 2 → ℝ) (α : ℝ) : ℝ :=
  θ * (((2 : ℝ) ^ R / ((2 : ℝ) ^ R * (α - 1) + 1) ^ 2) *
      Real.exp (-θ / ((2 : ℝ) ^ R * (α - 1) + 1)) * d 0 -
    (1 / (1 - α) ^ 2) * Real.exp (-θ / (1 - α)) * d 1)

theorem pdsTwoLayerSmoothDeriv_def (R θ : ℝ) (d : Fin 2 → ℝ) (α : ℝ) :
    pdsTwoLayerSmoothDeriv R θ d α =
      θ * (((2 : ℝ) ^ R / ((2 : ℝ) ^ R * (α - 1) + 1) ^ 2) *
          Real.exp (-θ / ((2 : ℝ) ^ R * (α - 1) + 1)) * d 0 -
        (1 / (1 - α) ^ 2) * Real.exp (-θ / (1 - α)) * d 1) := by rfl

theorem pdsTwoLayerObj_eq_pdsLayerGain {P R σSq : ℝ} (hP : 0 < P) (hσ : 0 < σSq)
    (d : Fin 2 → ℝ) (α : ℝ) :
    pdsTwoLayerObj P R σSq d α =
      pdsLayerGain (snrRatio R P σSq) ((2 : ℝ) ^ R * (α - 1) + 1) * d 0 +
        pdsLayerGain (snrRatio R P σSq) (1 - α) * d 1 := by
  rw [pdsTwoLayerObj, pdsAsympObj_eq_pdsTransformedObj hP hσ, pdsTransformedObj_def,
    Fin.sum_univ_two]
  have hres0 : residualPower (![α, 1 - α] : Fin 2 → ℝ) 0 = 1 - α := by
    rw [residualPower_def, show Finset.univ.filter ((0 : Fin 2) < ·) = {1} by decide]; simp
  have hres1 : residualPower (![α, 1 - α] : Fin 2 → ℝ) 1 = 0 := residualPower_last (K := 1) _
  simp only [pdsToTransformed_def, hres0, hres1, Matrix.cons_val_zero, Matrix.cons_val_one,
    mul_zero, sub_zero]; congr 3; ring

theorem pdsTwoLayerObj_eq_smoothObj {P R σSq : ℝ} (hP : 0 < P) (hσ : 0 < σSq)
    (d : Fin 2 → ℝ) {α : ℝ} (hα : α ∈ Ioo (pdsTwoLayerCutoff R) 1) :
    pdsTwoLayerObj P R σSq d α = pdsTwoLayerSmoothObj R (snrRatio R P σSq) d α := by
  have hlin : 0 < (2 : ℝ) ^ R * (α - 1) + 1 := by
    have := (div_lt_iff₀ (Real.rpow_pos_of_pos two_pos R)).mp hα.1; linarith
  rw [pdsTwoLayerObj_eq_pdsLayerGain hP hσ, pdsLayerGain_of_pos hlin,
    pdsLayerGain_of_pos (sub_pos.mpr hα.2), pdsTwoLayerSmoothObj]

theorem pdsTwoLayerObj_one {P R σSq : ℝ} (hP : 0 < P) (hσ : 0 < σSq) (d : Fin 2 → ℝ) :
    pdsTwoLayerObj P R σSq d 1 = Real.exp (-snrRatio R P σSq) * d 0 := by
  rw [pdsTwoLayerObj_eq_pdsLayerGain hP hσ]; simp [pdsLayerGain_of_pos zero_lt_one]

theorem pdsTwoLayerObj_zero {P R σSq : ℝ} (hP : 0 < P) (hR : 0 < R) (hσ : 0 < σSq)
    (d : Fin 2 → ℝ) : pdsTwoLayerObj P R σSq d 0 = Real.exp (-snrRatio R P σSq) * d 1 := by
  have h2R : (1 : ℝ) < (2 : ℝ) ^ R := Real.one_lt_rpow (by norm_num) hR
  rw [pdsTwoLayerObj_eq_pdsLayerGain hP hσ,
    pdsLayerGain_of_nonpos (by linarith : (2 : ℝ) ^ R * (0 - 1) + 1 ≤ 0)]
  simp [pdsLayerGain_of_pos zero_lt_one]

theorem continuous_pdsTwoLayerObj {P R σSq : ℝ} (hP : 0 < P) (hR : 0 < R) (hσ : 0 < σSq)
    (d : Fin 2 → ℝ) : Continuous (pdsTwoLayerObj P R σSq d) := by
  have hθ := snrRatio_pos hR hP hσ
  rw [funext (pdsTwoLayerObj_eq_pdsLayerGain hP hσ d)]
  exact (((continuous_pdsLayerGain hθ).comp
      ((continuous_const.mul (continuous_id.sub continuous_const)).add continuous_const)).mul
      continuous_const).add
    (((continuous_pdsLayerGain hθ).comp (continuous_const.sub continuous_id)).mul continuous_const)

/-- $w$ is antitone on $[0, \alpha']$ and strictly dominated by $w(1)$ (`main.tex:2925--2932`). -/
theorem antitoneOn_pdsTwoLayerObj_Icc_cutoff {P R σSq : ℝ} (hP : 0 < P) (hR : 0 < R) (hσ : 0 < σSq)
    {d : Fin 2 → ℝ} (hd : IsImportanceVec d) :
    AntitoneOn (pdsTwoLayerObj P R σSq d) (Icc 0 (pdsTwoLayerCutoff R)) := by
  have hpos2R : (0 : ℝ) < (2 : ℝ) ^ R := Real.rpow_pos_of_pos two_pos R
  intro a ha b hb hab
  have ha_le : (2 : ℝ) ^ R * (a - 1) + 1 ≤ 0 := by have := (le_div_iff₀ hpos2R).mp ha.2; linarith
  have hb_le : (2 : ℝ) ^ R * (b - 1) + 1 ≤ 0 := by have := (le_div_iff₀ hpos2R).mp hb.2; linarith
  have h1b : 0 < 1 - b := sub_pos.mpr (hb.2.trans_lt (pdsTwoLayerCutoff_mem_Ioo hR).2)
  rw [pdsTwoLayerObj_eq_pdsLayerGain hP hσ, pdsTwoLayerObj_eq_pdsLayerGain hP hσ,
    pdsLayerGain_of_nonpos ha_le, pdsLayerGain_of_nonpos hb_le, zero_mul, zero_add, zero_add,
    pdsLayerGain_of_pos h1b, pdsLayerGain_of_pos (by linarith : 0 < 1 - a)]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (hd.nonneg 1)
  rw [neg_div, neg_div, neg_le_neg_iff]
  exact div_le_div_of_nonneg_left (snrRatio_pos hR hP hσ).le h1b (by linarith)

theorem pdsTwoLayerObj_lt_one_of_le_cutoff {P R σSq : ℝ} (hP : 0 < P) (hR : 0 < R) (hσ : 0 < σSq)
    {d : Fin 2 → ℝ} (hd : IsImportanceVec d) {α : ℝ} (hα : α ∈ Icc 0 (pdsTwoLayerCutoff R)) :
    pdsTwoLayerObj P R σSq d α < pdsTwoLayerObj P R σSq d 1 := by
  have hle0 := antitoneOn_pdsTwoLayerObj_Icc_cutoff hP hR hσ hd
    ⟨le_rfl, (pdsTwoLayerCutoff_mem_Ioo hR).1.le⟩ hα hα.1
  rw [pdsTwoLayerObj_zero hP hR hσ] at hle0; rw [pdsTwoLayerObj_one hP hσ]
  exact hle0.trans_lt (mul_lt_mul_of_pos_left (hd.strictAnti (by decide : (0 : Fin 2) < 1))
    (Real.exp_pos _))

/-- Every vector in $\Delta^1$ has the form $![\alpha, 1 - \alpha]$ with $\alpha \in [0, 1]$. -/
theorem eq_vec_two_of_mem_probSimplex {α : Fin 2 → ℝ} (hα : α ∈ probSimplex 2) :
    α = ![α 0, 1 - α 0] ∧ α 0 ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨hnn, hsum⟩ := mem_probSimplex_iff.mp hα; rw [Fin.sum_univ_two] at hsum
  exact ⟨funext fun i ↦ by fin_cases i <;> simp; linarith, ⟨hnn 0, by linarith [hnn 1]⟩⟩

theorem vec_two_mem_probSimplex_iff (a : ℝ) :
    (![a, 1 - a] : Fin 2 → ℝ) ∈ probSimplex 2 ↔ a ∈ Icc (0 : ℝ) 1 := by
  rw [mem_probSimplex_iff, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, add_sub_cancel, and_true,
    Fin.forall_fin_two]
  exact ⟨fun ⟨h0, h1⟩ ↦ ⟨h0, by linarith⟩, fun ⟨h0, h1⟩ ↦ ⟨h0, by linarith⟩⟩

theorem isOptPDSUnmaxedSplit_twoLayer_iff {P R σSq : ℝ} (d : Fin 2 → ℝ) (a : ℝ) :
    IsOptPDSUnmaxedSplit P R σSq d ![a, 1 - a] ↔
      a ∈ Icc (0 : ℝ) 1 ∧ IsMaxOn (pdsTwoLayerObj P R σSq d) (Icc 0 1) a := by
  rw [isOptPDSUnmaxedSplit_iff, vec_two_mem_probSimplex_iff]
  exact and_congr_right fun _ ↦
    ⟨fun hmax b hb ↦ isMaxOn_iff.mp hmax ![b, 1 - b] ((vec_two_mem_probSimplex_iff b).mpr hb),
      fun hmax β hβ ↦ by
        obtain ⟨hβ_eq, hβ0⟩ := eq_vec_two_of_mem_probSimplex hβ
        rw [hβ_eq]; exact isMaxOn_iff.mp hmax (β 0) hβ0⟩

theorem hasDerivAt_pdsTwoLayerSmoothObj {R θ : ℝ} (d : Fin 2 → ℝ) {α : ℝ}
    (hα : α ∈ Ioo (pdsTwoLayerCutoff R) 1) :
    HasDerivAt (pdsTwoLayerSmoothObj R θ d) (pdsTwoLayerSmoothDeriv R θ d α) α := by
  have hlin : 0 < (2 : ℝ) ^ R * (α - 1) + 1 := by
    have := (div_lt_iff₀ (Real.rpow_pos_of_pos two_pos R)).mp hα.1; linarith
  have h1a : 0 < 1 - α := sub_pos.mpr hα.2
  have hd1 : HasDerivAt (fun t : ℝ ↦ Real.exp (-θ / ((2 : ℝ) ^ R * (t - 1) + 1)))
      ((θ * (2 : ℝ) ^ R / ((2 : ℝ) ^ R * (α - 1) + 1) ^ 2) *
        Real.exp (-θ / ((2 : ℝ) ^ R * (α - 1) + 1))) α := by
    have hinner : HasDerivAt (fun t : ℝ ↦ (2 : ℝ) ^ R * (t - 1) + 1) ((2 : ℝ) ^ R) α := by
      convert ((((hasDerivAt_id' α).sub_const 1).const_mul ((2 : ℝ) ^ R)).add_const 1) using 1; ring
    have hdiv : HasDerivAt (fun t : ℝ ↦ -θ * ((2 : ℝ) ^ R * (t - 1) + 1)⁻¹)
        (θ * (2 : ℝ) ^ R / ((2 : ℝ) ^ R * (α - 1) + 1) ^ 2) α := by
      convert (hinner.inv hlin.ne').const_mul (-θ) using 1; ring
    convert hdiv.exp using 1
    · ext t; simp [div_eq_mul_inv]
    · simp [div_eq_mul_inv]; ring
  have hd2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-θ / (1 - t)))
      ((-θ / (1 - α) ^ 2) * Real.exp (-θ / (1 - α))) α := by
    have hinner : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) α := by
      convert (hasDerivAt_const α (1 : ℝ)).sub (hasDerivAt_id' α) using 1; norm_num
    have hdiv : HasDerivAt (fun t : ℝ ↦ -θ * (1 - t)⁻¹) (-θ / (1 - α) ^ 2) α := by
      convert (hinner.inv h1a.ne').const_mul (-θ) using 1; ring
    convert hdiv.exp using 1
    · ext t; simp [div_eq_mul_inv]
    · simp [div_eq_mul_inv]; ring
  exact ((hd1.mul_const (d 0)).add (hd2.mul_const (d 1))).congr_deriv
    (by dsimp [pdsTwoLayerSmoothDeriv]; ring)

/-- Order-preserving bijection $q(\alpha) = \frac{2^R(\alpha - 1) + 1}{1 - \alpha}$ on
$(\alpha', 1) \to (0, \infty)$. -/
def pdsAlphaToQ (R α : ℝ) : ℝ := ((2 : ℝ) ^ R * (α - 1) + 1) / (1 - α)

@[simp] theorem pdsAlphaToQ_apply (R α : ℝ) :
    pdsAlphaToQ R α = ((2 : ℝ) ^ R * (α - 1) + 1) / (1 - α) := by rfl

/-- Inverse bijection $\alpha(q) = \frac{q + 2^R - 1}{q + 2^R}$ (`main.tex:2971`). -/
def pdsQToAlpha (R q : ℝ) : ℝ := (q + (2 : ℝ) ^ R - 1) / (q + (2 : ℝ) ^ R)

@[simp] theorem pdsQToAlpha_apply (R q : ℝ) :
    pdsQToAlpha R q = (q + (2 : ℝ) ^ R - 1) / (q + (2 : ℝ) ^ R) := by rfl

theorem pdsAlphaToQ_pos {R α : ℝ} (hα : α ∈ Ioo (pdsTwoLayerCutoff R) 1) :
    0 < pdsAlphaToQ R α := by
  have hlin : 0 < (2 : ℝ) ^ R * (α - 1) + 1 := by
    have := (div_lt_iff₀ (Real.rpow_pos_of_pos two_pos R)).mp hα.1; linarith
  exact div_pos hlin (sub_pos.mpr hα.2)

theorem pdsQToAlpha_mem_Ioo {R q : ℝ} (hq : 0 < q) :
    pdsQToAlpha R q ∈ Ioo (pdsTwoLayerCutoff R) 1 := by
  have hpos2R : (0 : ℝ) < (2 : ℝ) ^ R := Real.rpow_pos_of_pos two_pos R
  have hden : 0 < q + (2 : ℝ) ^ R := add_pos hq hpos2R
  exact ⟨(div_lt_div_iff₀ hpos2R hden).mpr (by nlinarith), (div_lt_one hden).mpr (by linarith)⟩

theorem pdsAlphaToQ_pdsQToAlpha {R q : ℝ} (hq : 0 < q) : pdsAlphaToQ R (pdsQToAlpha R q) = q := by
  have hden : q + (2 : ℝ) ^ R ≠ 0 := (add_pos hq (Real.rpow_pos_of_pos two_pos R)).ne'
  dsimp [pdsAlphaToQ, pdsQToAlpha]; field_simp [hden]; ring

theorem pdsQToAlpha_pdsAlphaToQ {R α : ℝ} (hα : α < 1) : pdsQToAlpha R (pdsAlphaToQ R α) = α := by
  have h1a : 1 - α ≠ 0 := (sub_pos.mpr hα).ne'
  dsimp [pdsQToAlpha, pdsAlphaToQ]; field_simp [h1a]; ring

theorem strictMonoOn_pdsAlphaToQ (R : ℝ) :
    StrictMonoOn (pdsAlphaToQ R) (Ioo (pdsTwoLayerCutoff R) 1) := fun a ha b hb hab ↦ by
  have heq : ∀ x < 1, pdsAlphaToQ R x = 1 / (1 - x) - (2 : ℝ) ^ R := fun x hx ↦ by
    have h1x : 1 - x ≠ 0 := (sub_pos.mpr hx).ne'; dsimp [pdsAlphaToQ]; field_simp [h1x]; ring
  rw [heq a ha.2, heq b hb.2]
  exact sub_lt_sub_right (one_div_lt_one_div_of_lt (sub_pos.mpr hb.2) (by linarith)) _

theorem strictMonoOn_pdsQToAlpha (R : ℝ) : StrictMonoOn (pdsQToAlpha R) (Ioi 0) := by
  have hpos2R : (0 : ℝ) < (2 : ℝ) ^ R := Real.rpow_pos_of_pos two_pos R
  refine fun a ha b hb hab ↦ ?_
  have heq : ∀ x > 0, pdsQToAlpha R x = 1 - 1 / (x + (2 : ℝ) ^ R) := fun x hx ↦ by
    have hden : x + (2 : ℝ) ^ R ≠ 0 := (add_pos hx hpos2R).ne'
    dsimp [pdsQToAlpha]; field_simp [hden]
  rw [heq a ha, heq b hb]
  exact sub_lt_sub_left (one_div_lt_one_div_of_lt (add_pos ha hpos2R) (by linarith)) 1

theorem bijOn_pdsAlphaToQ (R : ℝ) :
    BijOn (pdsAlphaToQ R) (Ioo (pdsTwoLayerCutoff R) 1) (Ioi 0) :=
  ⟨fun _ hα ↦ pdsAlphaToQ_pos hα, (strictMonoOn_pdsAlphaToQ R).injOn,
    fun q hq ↦ ⟨pdsQToAlpha R q, pdsQToAlpha_mem_Ioo hq, pdsAlphaToQ_pdsQToAlpha hq⟩⟩

/-- Left-hand side of Equation `(35)`:
$L(q) = \frac{2^R}{q^2} \exp(\theta(q + 2^R - 1 - 2^R / q))$. -/
def pdsTwoLayerEqLHS (R θ q : ℝ) : ℝ :=
  ((2 : ℝ) ^ R / q ^ 2) * Real.exp (θ * (q + (2 : ℝ) ^ R - 1 - (2 : ℝ) ^ R / q))

@[simp] theorem pdsTwoLayerEqLHS_apply (R θ q : ℝ) :
    pdsTwoLayerEqLHS R θ q =
      ((2 : ℝ) ^ R / q ^ 2) * Real.exp (θ * (q + (2 : ℝ) ^ R - 1 - (2 : ℝ) ^ R / q)) := by rfl

theorem pdsTwoLayerEqLHS_pos {R θ q : ℝ} (hq : 0 < q) : 0 < pdsTwoLayerEqLHS R θ q :=
  mul_pos (div_pos (Real.rpow_pos_of_pos two_pos R) (sq_pos_of_pos hq)) (Real.exp_pos _)

/-- Auxiliary function $h(q) = L(q) / r$. -/
@[expose] def pdsTwoLayerH (R θ r q : ℝ) : ℝ := pdsTwoLayerEqLHS R θ q / r

@[simp] theorem pdsTwoLayerH_apply (R θ r q : ℝ) :
    pdsTwoLayerH R θ r q = pdsTwoLayerEqLHS R θ q / r := by rfl

theorem pdsTwoLayerH_pos {R θ r q : ℝ} (hr : 0 < r) (hq : 0 < q) : 0 < pdsTwoLayerH R θ r q :=
  div_pos (pdsTwoLayerEqLHS_pos hq) hr

/-- Exact sign-preserving relation between $\tilde{w}'(\alpha)$ and $h(q(\alpha)) - 1$
(`main.tex:2961--2980`). -/
theorem pdsTwoLayerSmoothDeriv_eq_mul_sub_one {R θ : ℝ} (d : Fin 2 → ℝ) (hd1 : d 1 ≠ 0)
    {α : ℝ} (hα : α ∈ Ioo (pdsTwoLayerCutoff R) 1) :
    pdsTwoLayerSmoothDeriv R θ d α =
      (θ * d 1 / (1 - α) ^ 2) * Real.exp (-θ / (1 - α)) *
        (pdsTwoLayerH R θ (d 1 / d 0) (pdsAlphaToQ R α) - 1) := by
  have hpos2R : (0 : ℝ) < (2 : ℝ) ^ R := Real.rpow_pos_of_pos two_pos R
  have hlin : 0 < (2 : ℝ) ^ R * (α - 1) + 1 := by have := (div_lt_iff₀ hpos2R).mp hα.1; linarith
  have h1a : 0 < 1 - α := sub_pos.mpr hα.2
  set q := pdsAlphaToQ R α; have hq : 0 < q := pdsAlphaToQ_pos hα
  have hden : q + (2 : ℝ) ^ R ≠ 0 := (add_pos hq hpos2R).ne'
  have h1a_q : 1 - α = 1 / (q + (2 : ℝ) ^ R) := by
    have := pdsQToAlpha_pdsAlphaToQ (R := R) hα.2
    have hsub : 1 - α = 1 - (q + (2 : ℝ) ^ R - 1) / (q + (2 : ℝ) ^ R) := by
      rw [← pdsQToAlpha_apply, this]
    rw [hsub]; field_simp [hden]; ring
  have hlin_q : (2 : ℝ) ^ R * (α - 1) + 1 = q / (q + (2 : ℝ) ^ R) := by
    have h1 := (eq_div_iff h1a.ne').mp (rfl : q = ((2 : ℝ) ^ R * (α - 1) + 1) / (1 - α))
    rw [h1a_q] at h1; rw [← h1]; ring
  have hexp_eq : Real.exp (-θ / (1 - α)) *
      Real.exp (θ * (q + (2 : ℝ) ^ R - 1 - (2 : ℝ) ^ R / q)) =
      Real.exp (-θ / ((2 : ℝ) ^ R * (α - 1) + 1)) := by
    rw [← Real.exp_add]; congr 1; rw [h1a_q, hlin_q]; field_simp [hden, hq.ne']; ring
  have hq_sq : (2 : ℝ) ^ R / ((2 : ℝ) ^ R * (α - 1) + 1) ^ 2 =
      ((2 : ℝ) ^ R / q ^ 2) / (1 - α) ^ 2 := by
    change (2 : ℝ) ^ R / ((2 : ℝ) ^ R * (α - 1) + 1) ^ 2 =
      ((2 : ℝ) ^ R / (((2 : ℝ) ^ R * (α - 1) + 1) / (1 - α)) ^ 2) / (1 - α) ^ 2
    field_simp [h1a.ne', hlin.ne']
  rw [pdsTwoLayerSmoothDeriv, pdsTwoLayerH, pdsTwoLayerEqLHS, hq_sq, ← hexp_eq]
  field_simp [hd1, h1a.ne', hq.ne']

theorem pdsTwoLayerSmoothDeriv_eq_zero_iff {R θ : ℝ} (hθ : 0 < θ) {d : Fin 2 → ℝ}
    (hd : IsImportanceVec d) {α : ℝ} (hα : α ∈ Ioo (pdsTwoLayerCutoff R) 1) :
    pdsTwoLayerSmoothDeriv R θ d α = 0 ↔ pdsTwoLayerH R θ (d 1 / d 0) (pdsAlphaToQ R α) = 1 := by
  rw [pdsTwoLayerSmoothDeriv_eq_mul_sub_one d (hd.pos 1).ne' hα]
  have hfac : 0 < (θ * d 1 / (1 - α) ^ 2) * Real.exp (-θ / (1 - α)) :=
    mul_pos (div_pos (mul_pos hθ (hd.pos 1)) (sq_pos_of_pos (sub_pos.mpr hα.2))) (Real.exp_pos _)
  exact ⟨fun h ↦ sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hfac.ne'),
    fun h ↦ by rw [h, sub_self, mul_zero]⟩

theorem pdsTwoLayerSmoothDeriv_pos_iff {R θ : ℝ} (hθ : 0 < θ) {d : Fin 2 → ℝ}
    (hd : IsImportanceVec d) {α : ℝ} (hα : α ∈ Ioo (pdsTwoLayerCutoff R) 1) :
    0 < pdsTwoLayerSmoothDeriv R θ d α ↔ 1 < pdsTwoLayerH R θ (d 1 / d 0) (pdsAlphaToQ R α) := by
  rw [pdsTwoLayerSmoothDeriv_eq_mul_sub_one d (hd.pos 1).ne' hα]
  have hfac : 0 < (θ * d 1 / (1 - α) ^ 2) * Real.exp (-θ / (1 - α)) :=
    mul_pos (div_pos (mul_pos hθ (hd.pos 1)) (sq_pos_of_pos (sub_pos.mpr hα.2))) (Real.exp_pos _)
  rw [mul_pos_iff_of_pos_left hfac, sub_pos]

theorem pdsTwoLayerSmoothDeriv_neg_iff {R θ : ℝ} (hθ : 0 < θ) {d : Fin 2 → ℝ}
    (hd : IsImportanceVec d) {α : ℝ} (hα : α ∈ Ioo (pdsTwoLayerCutoff R) 1) :
    pdsTwoLayerSmoothDeriv R θ d α < 0 ↔ pdsTwoLayerH R θ (d 1 / d 0) (pdsAlphaToQ R α) < 1 := by
  rw [pdsTwoLayerSmoothDeriv_eq_mul_sub_one d (hd.pos 1).ne' hα]
  have hfac : 0 < (θ * d 1 / (1 - α) ^ 2) * Real.exp (-θ / (1 - α)) :=
    mul_pos (div_pos (mul_pos hθ (hd.pos 1)) (sq_pos_of_pos (sub_pos.mpr hα.2))) (Real.exp_pos _)
  exact ⟨fun h ↦ sub_neg.mp ((mul_neg_iff.mp h).elim (fun ⟨_, h2⟩ ↦ h2)
      (fun ⟨h1, _⟩ ↦ by linarith)), fun h ↦ mul_neg_of_pos_of_neg hfac (sub_neg.mpr h)⟩

/-- Derivative identity for $L(q)$ and $h(q)$. -/
theorem hasDerivAt_pdsTwoLayerEqLHS {R θ q : ℝ} (hθ : 0 < θ) (hq : 0 < q) :
    HasDerivAt (pdsTwoLayerEqLHS R θ)
      (pdsTwoLayerEqLHS R θ q * θ * ((q ^ 2 - (2 / θ) * q + (2 : ℝ) ^ R) / q ^ 2)) q := by
  have hq0 : q ≠ 0 := hq.ne'
  have h1 : HasDerivAt (fun t : ℝ ↦ (2 : ℝ) ^ R / t ^ 2) (-2 * (2 : ℝ) ^ R / q ^ 3) q := by
    have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * q) q := by
      convert (hasDerivAt_id' q).pow 2 using 1; ring
    convert (hsq.inv (pow_ne_zero 2 hq0)).const_mul ((2 : ℝ) ^ R) using 1
    · ext t; simp [div_eq_mul_inv]
    · field_simp [hq0]
  have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (θ * (t + (2 : ℝ) ^ R - 1 - (2 : ℝ) ^ R / t)))
      (θ * (1 + (2 : ℝ) ^ R / q ^ 2) *
        Real.exp (θ * (q + (2 : ℝ) ^ R - 1 - (2 : ℝ) ^ R / q))) q := by
    have hinv : HasDerivAt (fun t : ℝ ↦ (2 : ℝ) ^ R / t) (-(2 : ℝ) ^ R / q ^ 2) q := by
      convert ((hasDerivAt_id' q).inv hq0).const_mul ((2 : ℝ) ^ R) using 1
      · ext t; simp [div_eq_mul_inv]
      · ring
    have hexp_arg : HasDerivAt (fun t : ℝ ↦ θ * (t + (2 : ℝ) ^ R - 1 - (2 : ℝ) ^ R / t))
        (θ * (1 + (2 : ℝ) ^ R / q ^ 2)) q := by
      convert (((((hasDerivAt_id' q).add_const ((2 : ℝ) ^ R)).sub_const 1).sub hinv).const_mul θ)
        using 1; ring
    simpa [mul_comm] using hexp_arg.exp
  exact (h1.mul h2).congr_deriv (by dsimp [pdsTwoLayerEqLHS]; field_simp [hq0, hθ.ne']; ring)

theorem hasDerivAt_pdsTwoLayerH {R θ r q : ℝ} (hθ : 0 < θ) (hq : 0 < q) :
    HasDerivAt (pdsTwoLayerH R θ r)
      (pdsTwoLayerH R θ r q * θ * ((q ^ 2 - (2 / θ) * q + (2 : ℝ) ^ R) / q ^ 2)) q :=
  ((hasDerivAt_pdsTwoLayerEqLHS (R := R) hθ hq).div_const r).congr_deriv
    (by dsimp [pdsTwoLayerH]; ring)

theorem continuousOn_pdsTwoLayerEqLHS {R θ : ℝ} (hθ : 0 < θ) :
    ContinuousOn (pdsTwoLayerEqLHS R θ) (Ioi 0) :=
  fun _ hq ↦ (hasDerivAt_pdsTwoLayerEqLHS hθ hq).continuousAt.continuousWithinAt

theorem continuousOn_pdsTwoLayerH {R θ : ℝ} (hθ : 0 < θ) (r : ℝ) :
    ContinuousOn (pdsTwoLayerH R θ r) (Ioi 0) := (continuousOn_pdsTwoLayerEqLHS hθ).div_const r

/-- Limits $L(0^+) = 0$ and $L(+\infty) = +\infty$ (`main.tex:2980`). -/
theorem tendsto_pdsTwoLayerEqLHS_nhdsGT_zero {R θ : ℝ} (hθ : 0 < θ) :
    Tendsto (pdsTwoLayerEqLHS R θ) (𝓝[>] 0) (𝓝 0) := by
  have hc : (0 : ℝ) < θ * (2 : ℝ) ^ R := mul_pos hθ (Real.rpow_pos_of_pos two_pos R)
  have hmain : Tendsto (fun q : ℝ ↦ ((θ * (2 : ℝ) ^ R) * q⁻¹) ^ 2 *
      Real.exp (-((θ * (2 : ℝ) ^ R) * q⁻¹))) (𝓝[>] 0) (𝓝 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
      ((tendsto_const_mul_atTop_iff_pos tendsto_inv_nhdsGT_zero).mpr hc)
  have hc1 : Continuous (fun q : ℝ ↦ ((2 : ℝ) ^ R / (θ * (2 : ℝ) ^ R) ^ 2) *
      Real.exp (θ * (q + (2 : ℝ) ^ R - 1))) := by fun_prop
  have hprod := (hc1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).mul hmain
  rw [mul_zero] at hprod; refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with q hq
  have hq0 : q ≠ 0 := (mem_Ioi.mp hq).ne'
  rw [pdsTwoLayerEqLHS]
  have hexp : Real.exp (θ * (q + (2 : ℝ) ^ R - 1)) * Real.exp (-((θ * (2 : ℝ) ^ R) * q⁻¹)) =
      Real.exp (θ * (q + (2 : ℝ) ^ R - 1 - (2 : ℝ) ^ R / q)) := by
    rw [← Real.exp_add]; congr 1; field_simp [hq0]; ring
  calc ((2 : ℝ) ^ R / (θ * (2 : ℝ) ^ R) ^ 2) * Real.exp (θ * (q + (2 : ℝ) ^ R - 1)) *
        (((θ * (2 : ℝ) ^ R) * q⁻¹) ^ 2 * Real.exp (-((θ * (2 : ℝ) ^ R) * q⁻¹)))
      = (((2 : ℝ) ^ R / (θ * (2 : ℝ) ^ R) ^ 2) * ((θ * (2 : ℝ) ^ R) * q⁻¹) ^ 2) *
          (Real.exp (θ * (q + (2 : ℝ) ^ R - 1)) * Real.exp (-((θ * (2 : ℝ) ^ R) * q⁻¹))) := by ring
    _ = ((2 : ℝ) ^ R / q ^ 2) * Real.exp (θ * (q + (2 : ℝ) ^ R - 1 - (2 : ℝ) ^ R / q)) := by
        rw [hexp]; congr 1; field_simp [hc.ne', hq0]

theorem tendsto_pdsTwoLayerEqLHS_atTop {R θ : ℝ} (hθ : 0 < θ) :
    Tendsto (pdsTwoLayerEqLHS R θ) atTop atTop := by
  have h2R : (0 : ℝ) < (2 : ℝ) ^ R := Real.rpow_pos_of_pos two_pos R
  have hcore : Tendsto (fun q : ℝ ↦ Real.exp (θ * q) / (θ * q) ^ 2) atTop atTop :=
    (Real.tendsto_exp_div_pow_atTop 2).comp ((tendsto_const_mul_atTop_iff_pos tendsto_id).mpr hθ)
  have htail : Tendsto (fun q : ℝ ↦ θ ^ 2 * (2 : ℝ) ^ R *
      Real.exp (θ * ((2 : ℝ) ^ R - 1 - (2 : ℝ) ^ R / q))) atTop
      (𝓝 (θ ^ 2 * (2 : ℝ) ^ R * Real.exp (θ * ((2 : ℝ) ^ R - 1 - 0)))) :=
    tendsto_const_nhds.mul (Real.continuous_exp.continuousAt.tendsto.comp
      (tendsto_const_nhds.mul (tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_id))))
  refine (hcore.atTop_mul_pos
    (mul_pos (mul_pos (sq_pos_of_pos hθ) h2R) (Real.exp_pos _)) htail).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with q hq
  rw [pdsTwoLayerEqLHS]
  have hexp : Real.exp (θ * q) * Real.exp (θ * ((2 : ℝ) ^ R - 1 - (2 : ℝ) ^ R / q)) =
      Real.exp (θ * (q + (2 : ℝ) ^ R - 1 - (2 : ℝ) ^ R / q)) := by
    rw [← Real.exp_add]; congr 1; ring
  calc (Real.exp (θ * q) / (θ * q) ^ 2) *
        (θ ^ 2 * (2 : ℝ) ^ R * Real.exp (θ * ((2 : ℝ) ^ R - 1 - (2 : ℝ) ^ R / q)))
      = ((2 : ℝ) ^ R * θ ^ 2 / (θ * q) ^ 2) *
          (Real.exp (θ * q) * Real.exp (θ * ((2 : ℝ) ^ R - 1 - (2 : ℝ) ^ R / q))) := by ring
    _ = ((2 : ℝ) ^ R / q ^ 2) * Real.exp (θ * (q + (2 : ℝ) ^ R - 1 - (2 : ℝ) ^ R / q)) := by
        rw [hexp]; congr 1; field_simp [hθ.ne', hq.ne']

theorem tendsto_pdsTwoLayerH_nhdsGT_zero {R θ r : ℝ} (hθ : 0 < θ) :
    Tendsto (pdsTwoLayerH R θ r) (𝓝[>] 0) (𝓝 0) := by
  have h := (tendsto_pdsTwoLayerEqLHS_nhdsGT_zero (R := R) hθ).div_const r; rwa [zero_div] at h

theorem tendsto_pdsTwoLayerH_atTop {R θ r : ℝ} (hθ : 0 < θ) (hr : 0 < r) :
    Tendsto (pdsTwoLayerH R θ r) atTop atTop :=
  (tendsto_pdsTwoLayerEqLHS_atTop (R := R) hθ).atTop_div_const hr

end TwoLayerSetup

end Papers.arxiv_2602_24225
