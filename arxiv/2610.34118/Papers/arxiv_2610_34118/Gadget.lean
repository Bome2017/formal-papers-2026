module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lujia Wang, Huan Zhou, "A planar signed
   graph with circular chromatic number five", arXiv:2610.34118,
   https://arxiv.org/abs/2610.34118. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_34118.Defs
public import Papers.arxiv_2610_34118.Fillings
public import Papers.arxiv_2610_34118.Graphs

/-!
# The Marked Edge Lemma for $\widehat{H}$ (Lemma 2.2)

This module formalizes Subsection 2.3 (Lemma 2.2 / `\label{circ:S}`) of Wang and Zhou:
in every circular $r$-coloring of the $30$-vertex gadget $\widehat{H}$ with $4 \le r < 5$,
the marked boundary edge $w_1 w_2$ is short. The proof follows the dual-region circular-order
case analysis of Figure 2(b) via the central obstruction at $P, M$, Case 1 ($EF$ long), and
Case 2 ($EF$ short).

## Main declarations

* `Papers.arxiv_2610_34118.HHat_marked_edge_short`: Lemma 2.2.
* `Papers.arxiv_2610_34118.G85_frame_outer_edges_short`: consequence for the three outer edges
  $uv, vx, xu$ of $G_{85}$.
-/

public section

namespace Papers.arxiv_2610_34118

/-! ### 1. Local Adjacency, Negative-Triangle, and Filling Helpers for $\widehat{H}$ -/

private lemma hh_adj {u v : Fin 30} (h : hhSignFn u v ≠ 0) : HHat.ground.Adj u v :=
  HHat_adj.mpr h

private lemma hh_neg_tri {u v w : Fin 30} (huv : HHat.ground.Adj u v) (hvw : HHat.ground.Adj v w)
    (hwu : HHat.ground.Adj w u)
    (hprod : intToUnit (hhSignFn u v) * intToUnit (hhSignFn v w) * intToUnit (hhSignFn w u) = -1) :
    HHat.edgeSign huv * HHat.edgeSign hvw * HHat.edgeSign hwu = -1 := by
  rw [HHat_edgeSign, HHat_edgeSign, HHat_edgeSign]
  exact hprod

private lemma long_of_not_short {r : ℝ} {φ : Fin 30 → AddCircle r} {u v : Fin 30}
    {h : HHat.ground.Adj u v} (hn : ¬ IsShortEdge HHat r φ h) : IsLongEdge HHat r φ h :=
  (isLongEdge_def HHat r φ h).mpr hn

private lemma not_short_of_long {r : ℝ} {φ : Fin 30 → AddCircle r} {u v : Fin 30}
    {h : HHat.ground.Adj u v} (hl : IsLongEdge HHat r φ h) : ¬ IsShortEdge HHat r φ h :=
  (isLongEdge_def HHat r φ h).mp hl

private lemma short_of_not_long {r : ℝ} {φ : Fin 30 → AddCircle r} {u v : Fin 30}
    {h : HHat.ground.Adj u v} (hnl : ¬ IsLongEdge HHat r φ h) : IsShortEdge HHat r φ h := by
  by_contra hns
  exact hnl (long_of_not_short hns)

private lemma short_of_long_in_neg_tri {r : ℝ} {φ : Fin 30 → AddCircle r}
    (hφ : IsCircularColoring HHat r φ) (hr5 : r < 5)
    {u v w : Fin 30} (huv : HHat.ground.Adj u v) (hvw : HHat.ground.Adj v w)
    (hwu : HHat.ground.Adj w u)
    (hneg : HHat.edgeSign huv * HHat.edgeSign hvw * HHat.edgeSign hwu = -1)
    (hl : IsLongEdge HHat r φ huv) :
    IsShortEdge HHat r φ hvw ∧ IsShortEdge HHat r φ hwu := by
  have h1 : IsShortEdge HHat r φ hvw := by
    by_contra hs
    exact negTriangle_not_both_long hφ hr5 huv hvw hwu hneg ⟨hl, long_of_not_short hs⟩
  have h2 : IsShortEdge HHat r φ hwu := by
    by_contra hs
    have hneg' : HHat.edgeSign hwu * HHat.edgeSign huv * HHat.edgeSign hvw = -1 := by
      rw [← hneg]; ac_rfl
    exact negTriangle_not_both_long hφ hr5 hwu huv hvw hneg' ⟨long_of_not_short hs, hl⟩
  exact ⟨h1, h2⟩

private lemma red_rule {r : ℝ} {φ : Fin 30 → AddCircle r}
    (hφ : IsCircularColoring HHat r φ) (hr4 : 4 ≤ r) (hr5 : r < 5) (k : Fin 7)
    (h12 : HHat.ground.Adj (embedRed k tmU) (embedRed k tmV))
    (h23 : HHat.ground.Adj (embedRed k tmV) (embedRed k tmW))
    (h31 : HHat.ground.Adj (embedRed k tmW) (embedRed k tmU)) :
    (IsLongEdge HHat r φ h12 ∧ IsShortEdge HHat r φ h23 ∧ IsShortEdge HHat r φ h31) ∨
    (IsShortEdge HHat r φ h12 ∧ IsLongEdge HHat r φ h23 ∧ IsShortEdge HHat r φ h31) ∨
    (IsShortEdge HHat r φ h12 ∧ IsShortEdge HHat r φ h23 ∧ IsLongEdge HHat r φ h31) :=
  TMinus_embed_exactly_one_long hφ hr4 hr5 (embedRed k)
    (fun _ _ h ↦ embedRed_adj k h) (fun _ _ h ↦ embedRed_edgeSign k h) h12 h23 h31

private lemma long_of_two_short_red {r : ℝ} {φ : Fin 30 → AddCircle r}
    (hφ : IsCircularColoring HHat r φ) (hr4 : 4 ≤ r) (hr5 : r < 5) (k : Fin 7)
    (h12 : HHat.ground.Adj (embedRed k tmU) (embedRed k tmV))
    (h23 : HHat.ground.Adj (embedRed k tmV) (embedRed k tmW))
    (h31 : HHat.ground.Adj (embedRed k tmW) (embedRed k tmU)) :
    (IsShortEdge HHat r φ h12 → IsShortEdge HHat r φ h23 → IsLongEdge HHat r φ h31) ∧
    (IsShortEdge HHat r φ h23 → IsShortEdge HHat r φ h31 → IsLongEdge HHat r φ h12) ∧
    (IsShortEdge HHat r φ h31 → IsShortEdge HHat r φ h12 → IsLongEdge HHat r φ h23) := by
  have hr := red_rule hφ hr4 hr5 k h12 h23 h31
  refine ⟨fun s1 s2 ↦ ?_, fun s2 s3 ↦ ?_, fun s3 s1 ↦ ?_⟩
  · rcases hr with ⟨l1, _, _⟩ | ⟨_, l2, _⟩ | ⟨_, _, l3⟩
    · exact absurd s1 (not_short_of_long l1)
    · exact absurd s2 (not_short_of_long l2)
    · exact l3
  · rcases hr with ⟨l1, _, _⟩ | ⟨_, l2, _⟩ | ⟨_, _, l3⟩
    · exact l1
    · exact absurd s2 (not_short_of_long l2)
    · exact absurd s3 (not_short_of_long l3)
  · rcases hr with ⟨l1, _, _⟩ | ⟨_, l2, _⟩ | ⟨_, _, l3⟩
    · exact absurd s1 (not_short_of_long l1)
    · exact l2
    · exact absurd s3 (not_short_of_long l3)

private lemma short_of_long_red {r : ℝ} {φ : Fin 30 → AddCircle r}
    (hφ : IsCircularColoring HHat r φ) (hr4 : 4 ≤ r) (hr5 : r < 5) (k : Fin 7)
    (h12 : HHat.ground.Adj (embedRed k tmU) (embedRed k tmV))
    (h23 : HHat.ground.Adj (embedRed k tmV) (embedRed k tmW))
    (h31 : HHat.ground.Adj (embedRed k tmW) (embedRed k tmU)) :
    (IsLongEdge HHat r φ h12 → IsShortEdge HHat r φ h23 ∧ IsShortEdge HHat r φ h31) ∧
    (IsLongEdge HHat r φ h23 → IsShortEdge HHat r φ h12 ∧ IsShortEdge HHat r φ h31) ∧
    (IsLongEdge HHat r φ h31 → IsShortEdge HHat r φ h12 ∧ IsShortEdge HHat r φ h23) := by
  have hr := red_rule hφ hr4 hr5 k h12 h23 h31
  refine ⟨fun l1 ↦ ?_, fun l2 ↦ ?_, fun l3 ↦ ?_⟩
  · rcases hr with ⟨_, s2, s3⟩ | ⟨s1, _, _⟩ | ⟨s1, _, _⟩
    · exact ⟨s2, s3⟩
    · exact absurd s1 (not_short_of_long l1)
    · exact absurd s1 (not_short_of_long l1)
  · rcases hr with ⟨_, s2, _⟩ | ⟨s1, _, s3⟩ | ⟨_, s2, _⟩
    · exact absurd s2 (not_short_of_long l2)
    · exact ⟨s1, s3⟩
    · exact absurd s2 (not_short_of_long l2)
  · rcases hr with ⟨_, _, s3⟩ | ⟨_, _, s3⟩ | ⟨s1, s2, _⟩
    · exact absurd s3 (not_short_of_long l3)
    · exact absurd s3 (not_short_of_long l3)
    · exact ⟨s1, s2⟩

private lemma eq_of_ne_ne {o₁ o₂ o₃ : CircularOrder} (h₁ : o₁ ≠ o₂) (h₂ : o₃ ≠ o₂) : o₁ = o₃ := by
  cases o₁ <;> cases o₂ <;> cases o₃ <;> first | rfl | exact absurd rfl h₁ | exact absurd rfl h₂

private lemma triOrder_cycle₂ {r : ℝ} {φ : Fin 30 → AddCircle r}
    (hφ : IsCircularColoring HHat r φ)
    {u v w : Fin 30} (huv : HHat.ground.Adj u v) (hvw : HHat.ground.Adj v w)
    (hwu : HHat.ground.Adj w u)
    (hneg : HHat.edgeSign huv * HHat.edgeSign hvw * HHat.edgeSign hwu = -1) :
    triOrder HHat hφ.pos φ hwu hvw = triOrder HHat hφ.pos φ huv hwu := by
  have h1 := triOrder_cycle hφ huv hvw hwu hneg
  have hneg' : HHat.edgeSign hvw * HHat.edgeSign hwu * HHat.edgeSign huv = -1 := by
    rw [← hneg]; ac_rfl
  have h2 := triOrder_cycle hφ hvw hwu huv hneg'
  exact h2.trans h1

private lemma embedP_switch_adj {a b : Fin 9} (h : (TPlus.switchBy tpSwitchU).ground.Adj a b) :
    HHat.ground.Adj (embedP a) (embedP b) :=
  embedP_adj (TPlusSwitched_def ▸ h)

private lemma embedP_switch_edgeSign {a b : Fin 9} (h : (TPlus.switchBy tpSwitchU).ground.Adj a b) :
    HHat.edgeSign (embedP_switch_adj h) = (TPlus.switchBy tpSwitchU).edgeSign h := by
  have h1 := embedP_edgeSign (TPlusSwitched_def ▸ h)
  simpa only [TPlusSwitched_def] using h1

private lemma embedQ_switch_adj {a b : Fin 9} (h : (TPlus.switchBy tpSwitchU).ground.Adj a b) :
    HHat.ground.Adj (embedQ a) (embedQ b) :=
  embedQ_adj (TPlusSwitched_def ▸ h)

private lemma embedQ_switch_edgeSign {a b : Fin 9} (h : (TPlus.switchBy tpSwitchU).ground.Adj a b) :
    HHat.edgeSign (embedQ_switch_adj h) = (TPlus.switchBy tpSwitchU).edgeSign h := by
  have h1 := embedQ_edgeSign (TPlusSwitched_def ▸ h)
  simpa only [TPlusSwitched_def] using h1

/-! ### 2. Proof of Lemma 2.2 -/

/-- **Lemma 2.2**: In every circular $r$-coloring of $\widehat{H}$ with
$4 \le r < 5$, the marked boundary edge $w_1 w_2$ is short. -/
theorem HHat_marked_edge_short {r : ℝ} {φ : Fin 30 → AddCircle r}
    (hφ : IsCircularColoring HHat r φ) (hr4 : 4 ≤ r) (hr5 : r < 5)
    (hw12 : HHat.ground.Adj hhW1 hhW2) :
    IsShortEdge HHat r φ hw12 := by
  -- Base adjacencies of `HBase` inside `HHat`
  have e_w1w3 : HHat.ground.Adj hhW1 hhW3 := hh_adj (by decide)
  have e_w3w2 : HHat.ground.Adj hhW3 hhW2 := hh_adj (by decide)
  have e_w1s1 : HHat.ground.Adj hhW1 hhS1 := hh_adj (by decide)
  have e_s1w3 : HHat.ground.Adj hhS1 hhW3 := hh_adj (by decide)
  have e_w1t : HHat.ground.Adj hhW1 hhT := hh_adj (by decide)
  have e_ts1 : HHat.ground.Adj hhT hhS1 := hh_adj (by decide)
  have e_w1t1 : HHat.ground.Adj hhW1 hhT1 := hh_adj (by decide)
  have e_t1t : HHat.ground.Adj hhT1 hhT := hh_adj (by decide)
  have e_w1t3 : HHat.ground.Adj hhW1 hhT3 := hh_adj (by decide)
  have e_t3t1 : HHat.ground.Adj hhT3 hhT1 := hh_adj (by decide)
  have e_w2t3 : HHat.ground.Adj hhW2 hhT3 := hh_adj (by decide)
  have e_w3z : HHat.ground.Adj hhW3 hhZ := hh_adj (by decide)
  have e_zw2 : HHat.ground.Adj hhZ hhW2 := hh_adj (by decide)
  have e_w3s2 : HHat.ground.Adj hhW3 hhS2 := hh_adj (by decide)
  have e_s1s2 : HHat.ground.Adj hhS1 hhS2 := hh_adj (by decide)
  have e_s2z : HHat.ground.Adj hhS2 hhZ := hh_adj (by decide)
  have e_zt3 : HHat.ground.Adj hhZ hhT3 := hh_adj (by decide)
  have e_s1s : HHat.ground.Adj hhS1 hhS := hh_adj (by decide)
  have e_ss2 : HHat.ground.Adj hhS hhS2 := hh_adj (by decide)
  have e_s2t2 : HHat.ground.Adj hhS2 hhT2 := hh_adj (by decide)
  have e_t2z : HHat.ground.Adj hhT2 hhZ := hh_adj (by decide)
  have e_t3t2 : HHat.ground.Adj hhT3 hhT2 := hh_adj (by decide)
  have e_t2t1 : HHat.ground.Adj hhT2 hhT1 := hh_adj (by decide)
  have e_t1s : HHat.ground.Adj hhT1 hhS := hh_adj (by decide)
  have e_st : HHat.ground.Adj hhS hhT := hh_adj (by decide)
  have e_t2s : HHat.ground.Adj hhT2 hhS := hh_adj (by decide)
  -- Negative triangle sign products for the 16 negative regions
  have nO : HHat.edgeSign e_w1w3 * HHat.edgeSign e_w3w2 * HHat.edgeSign hw12.symm = -1 :=
    hh_neg_tri _ _ _ (by decide)
  have nV : HHat.edgeSign hw12 * HHat.edgeSign e_w2t3 * HHat.edgeSign e_w1t3.symm = -1 :=
    hh_neg_tri _ _ _ (by decide)
  have nR : HHat.edgeSign e_w1s1 * HHat.edgeSign e_s1w3 * HHat.edgeSign e_w1w3.symm = -1 :=
    hh_neg_tri _ _ _ (by decide)
  have nE : HHat.edgeSign e_w3z * HHat.edgeSign e_zw2 * HHat.edgeSign e_w3w2.symm = -1 :=
    hh_neg_tri _ _ _ (by decide)
  have nH : HHat.edgeSign e_w3s2 * HHat.edgeSign e_s2z * HHat.edgeSign e_w3z.symm = -1 :=
    hh_neg_tri _ _ _ (by decide)
  have nU : HHat.edgeSign e_s2t2 * HHat.edgeSign e_t2z * HHat.edgeSign e_s2z.symm = -1 :=
    hh_neg_tri _ _ _ (by decide)
  have nK : HHat.edgeSign e_zt3.symm * HHat.edgeSign e_t2z.symm * HHat.edgeSign e_t3t2.symm = -1 :=
    hh_neg_tri _ _ _ (by decide)
  have nF : HHat.edgeSign e_zw2.symm * HHat.edgeSign e_zt3 * HHat.edgeSign e_w2t3.symm = -1 :=
    hh_neg_tri _ _ _ (by decide)
  have nL : HHat.edgeSign e_w1t3 * HHat.edgeSign e_t3t1 * HHat.edgeSign e_w1t1.symm = -1 :=
    hh_neg_tri _ _ _ (by decide)
  have nX : HHat.edgeSign e_s1w3.symm * HHat.edgeSign e_s1s2 * HHat.edgeSign e_w3s2.symm = -1 :=
    hh_neg_tri _ _ _ (by decide)
  have nY : HHat.edgeSign e_t3t2 * HHat.edgeSign e_t2t1 * HHat.edgeSign e_t3t1.symm = -1 :=
    hh_neg_tri _ _ _ (by decide)
  have nA : HHat.edgeSign e_s1s * HHat.edgeSign e_ss2 * HHat.edgeSign e_s1s2.symm = -1 :=
    hh_neg_tri _ _ _ (by decide)
  have nB : HHat.edgeSign e_t2t1.symm * HHat.edgeSign e_t2s * HHat.edgeSign e_t1s.symm = -1 :=
    hh_neg_tri _ _ _ (by decide)
  have nC : HHat.edgeSign e_w1t * HHat.edgeSign e_ts1 * HHat.edgeSign e_w1s1.symm = -1 :=
    hh_neg_tri _ _ _ (by decide)
  have nD : HHat.edgeSign e_w1t1 * HHat.edgeSign e_t1t * HHat.edgeSign e_w1t.symm = -1 :=
    hh_neg_tri _ _ _ (by decide)
  have nM : HHat.edgeSign e_t1t.symm * HHat.edgeSign e_t1s * HHat.edgeSign e_st = -1 :=
    hh_neg_tri _ _ _ (by decide)
  -- Circular orders of the 16 negative regions
  let hr0 := hφ.pos
  set oO := triOrder HHat hr0 φ e_w1w3 hw12.symm
  set oV := triOrder HHat hr0 φ hw12 e_w1t3.symm
  set oR := triOrder HHat hr0 φ e_w1s1 e_w1w3.symm
  set oE := triOrder HHat hr0 φ e_w3z e_w3w2.symm
  set oH := triOrder HHat hr0 φ e_w3s2 e_w3z.symm
  set oU := triOrder HHat hr0 φ e_s2t2 e_s2z.symm
  set oK := triOrder HHat hr0 φ e_zt3.symm e_t3t2.symm
  set oF := triOrder HHat hr0 φ e_zw2.symm e_w2t3.symm
  set oL := triOrder HHat hr0 φ e_w1t3 e_w1t1.symm
  set oX := triOrder HHat hr0 φ e_s1w3.symm e_w3s2.symm
  set oY := triOrder HHat hr0 φ e_t3t2 e_t3t1.symm
  set oA := triOrder HHat hr0 φ e_s1s e_s1s2.symm
  set oB := triOrder HHat hr0 φ e_t2t1.symm e_t1s.symm
  set oC := triOrder HHat hr0 φ e_w1t e_w1s1.symm
  set oD := triOrder HHat hr0 φ e_w1t1 e_w1t.symm
  set oM := triOrder HHat hr0 φ e_t1t.symm e_st
  -- Cyclic shift identities needed to apply Claim 1 on shared edges
  have cO1 : triOrder HHat hr0 φ e_w3w2 e_w1w3 = oO := triOrder_cycle hφ _ _ _ nO
  have cV1 : triOrder HHat hr0 φ e_w2t3 hw12 = oV := triOrder_cycle hφ _ _ _ nV
  have cV2 : triOrder HHat hr0 φ e_w1t3.symm e_w2t3 = oV := triOrder_cycle₂ hφ _ _ _ nV
  have cR1 : triOrder HHat hr0 φ e_s1w3 e_w1s1 = oR := triOrder_cycle hφ _ _ _ nR
  have cR2 : triOrder HHat hr0 φ e_w1w3.symm e_s1w3 = oR := triOrder_cycle₂ hφ _ _ _ nR
  have cE1 : triOrder HHat hr0 φ e_zw2 e_w3z = oE := triOrder_cycle hφ _ _ _ nE
  have cE2 : triOrder HHat hr0 φ e_w3w2.symm e_zw2 = oE := triOrder_cycle₂ hφ _ _ _ nE
  have cH1 : triOrder HHat hr0 φ e_s2z e_w3s2 = oH := triOrder_cycle hφ _ _ _ nH
  have cH2 : triOrder HHat hr0 φ e_w3z.symm e_s2z = oH := triOrder_cycle₂ hφ _ _ _ nH
  have cU1 : triOrder HHat hr0 φ e_t2z e_s2t2 = oU := triOrder_cycle hφ _ _ _ nU
  have cU2 : triOrder HHat hr0 φ e_s2z.symm e_t2z = oU := triOrder_cycle₂ hφ _ _ _ nU
  have cK1 : triOrder HHat hr0 φ e_t2z.symm e_zt3.symm = oK := triOrder_cycle hφ _ _ _ nK
  have cK2 : triOrder HHat hr0 φ e_t3t2.symm e_t2z.symm = oK := triOrder_cycle₂ hφ _ _ _ nK
  have cF1 : triOrder HHat hr0 φ e_zt3 e_zw2.symm = oF := triOrder_cycle hφ _ _ _ nF
  have cF2 : triOrder HHat hr0 φ e_w2t3.symm e_zt3 = oF := triOrder_cycle₂ hφ _ _ _ nF
  have cL1 : triOrder HHat hr0 φ e_t3t1 e_w1t3 = oL := triOrder_cycle hφ _ _ _ nL
  have cL2 : triOrder HHat hr0 φ e_w1t1.symm e_t3t1 = oL := triOrder_cycle₂ hφ _ _ _ nL
  have cX1 : triOrder HHat hr0 φ e_s1s2 e_s1w3.symm = oX := triOrder_cycle hφ _ _ _ nX
  have cX2 : triOrder HHat hr0 φ e_w3s2.symm e_s1s2 = oX := triOrder_cycle₂ hφ _ _ _ nX
  have cY1 : triOrder HHat hr0 φ e_t2t1 e_t3t2 = oY := triOrder_cycle hφ _ _ _ nY
  have cY2 : triOrder HHat hr0 φ e_t3t1.symm e_t2t1 = oY := triOrder_cycle₂ hφ _ _ _ nY
  have cA1 : triOrder HHat hr0 φ e_ss2 e_s1s = oA := triOrder_cycle hφ _ _ _ nA
  have cA2 : triOrder HHat hr0 φ e_s1s2.symm e_ss2 = oA := triOrder_cycle₂ hφ _ _ _ nA
  have cB1 : triOrder HHat hr0 φ e_t2s e_t2t1.symm = oB := triOrder_cycle hφ _ _ _ nB
  have cB2 : triOrder HHat hr0 φ e_t1s.symm e_t2s = oB := triOrder_cycle₂ hφ _ _ _ nB
  have cC1 : triOrder HHat hr0 φ e_ts1 e_w1t = oC := triOrder_cycle hφ _ _ _ nC
  have cC2 : triOrder HHat hr0 φ e_w1s1.symm e_ts1 = oC := triOrder_cycle₂ hφ _ _ _ nC
  have cD1 : triOrder HHat hr0 φ e_t1t e_w1t1 = oD := triOrder_cycle hφ _ _ _ nD
  have cD2 : triOrder HHat hr0 φ e_w1t.symm e_t1t = oD := triOrder_cycle₂ hφ _ _ _ nD
  have cM1 : triOrder HHat hr0 φ e_t1s e_t1t.symm = oM := triOrder_cycle hφ _ _ _ nM
  have cM2 : triOrder HHat hr0 φ e_st e_t1s = oM := triOrder_cycle₂ hφ _ _ _ nM
  -- Claim 1(i) helpers on all needed dual edges
  have adj_OR : IsShortEdge HHat r φ e_w1w3 → oO ≠ oR := fun hs ↦ by
    rw [← cR2]; exact claim1_adjacent_short_opposite_order hφ e_w1w3 e_w3w2 hw12.symm
      e_w1s1 e_s1w3 nO (hh_neg_tri _ _ _ (by decide)) hs
  have adj_OE : IsShortEdge HHat r φ e_w3w2 → oO ≠ oE := fun hs ↦ by
    rw [← cO1, ← cE2]; exact claim1_adjacent_short_opposite_order hφ e_w3w2 hw12.symm e_w1w3
      e_w3z e_zw2 (hh_neg_tri _ _ _ (by decide)) (hh_neg_tri _ _ _ (by decide)) hs
  have adj_VL : IsShortEdge HHat r φ e_w1t3 → oL ≠ oV := fun hs ↦ by
    rw [← cV2]; exact claim1_adjacent_short_opposite_order hφ e_w1t3 e_t3t1 e_w1t1.symm
      hw12 e_w2t3 nL (hh_neg_tri _ _ _ (by decide)) hs
  have adj_VF : IsShortEdge HHat r φ e_w2t3 → oV ≠ oF := fun hs ↦ by
    rw [← cV1, ← cF2]; exact claim1_adjacent_short_opposite_order hφ e_w2t3 e_w1t3.symm hw12
      e_zw2.symm e_zt3 (hh_neg_tri _ _ _ (by decide)) (hh_neg_tri _ _ _ (by decide)) hs
  have adj_EF : IsShortEdge HHat r φ e_zw2 → oE ≠ oF := fun hs ↦ by
    rw [← cE1]; exact claim1_adjacent_short_opposite_order hφ e_zw2 e_w3w2.symm e_w3z
      e_zt3 e_w2t3.symm (hh_neg_tri _ _ _ (by decide)) nF hs
  have adj_EH : IsShortEdge HHat r φ e_w3z → oE ≠ oH := fun hs ↦ by
    rw [← cH2]; exact claim1_adjacent_short_opposite_order hφ e_w3z e_zw2 e_w3w2.symm
      e_w3s2 e_s2z nE (hh_neg_tri _ _ _ (by decide)) hs
  have adj_FK : IsShortEdge HHat r φ e_zt3 → oF ≠ oK := fun hs ↦ by
    rw [← cF1]; exact claim1_adjacent_short_opposite_order hφ e_zt3 e_w2t3.symm e_zw2.symm
      e_t2z.symm e_t3t2.symm (hh_neg_tri _ _ _ (by decide)) nK hs
  have adj_RX : IsShortEdge HHat r φ e_s1w3 → oR ≠ oX := fun hs ↦ by
    rw [← cR1]; exact claim1_adjacent_short_opposite_order hφ e_s1w3 e_w1w3.symm e_w1s1
      e_s1s2 e_w3s2.symm (hh_neg_tri _ _ _ (by decide)) nX hs
  have adj_HX : IsShortEdge HHat r φ e_w3s2 → oH ≠ oX := fun hs ↦ by
    rw [← cX2]; exact claim1_adjacent_short_opposite_order hφ e_w3s2 e_s2z e_w3z.symm
      e_s1w3.symm e_s1s2 nH (hh_neg_tri _ _ _ (by decide)) hs
  have adj_RC : IsShortEdge HHat r φ e_w1s1 → oR ≠ oC := fun hs ↦ by
    rw [← cC2]; exact claim1_adjacent_short_opposite_order hφ e_w1s1 e_s1w3 e_w1w3.symm
      e_w1t e_ts1 nR (hh_neg_tri _ _ _ (by decide)) hs
  have adj_XA : IsShortEdge HHat r φ e_s1s2 → oX ≠ oA := fun hs ↦ by
    rw [← cX1, ← cA2]; exact claim1_adjacent_short_opposite_order hφ e_s1s2 e_w3s2.symm
      e_s1w3.symm e_s1s e_ss2 (hh_neg_tri _ _ _ (by decide)) (hh_neg_tri _ _ _ (by decide)) hs
  have adj_HU : IsShortEdge HHat r φ e_s2z → oH ≠ oU := fun hs ↦ by
    rw [← cH1, ← cU2]; exact claim1_adjacent_short_opposite_order hφ e_s2z e_w3z.symm e_w3s2
      e_s2t2 e_t2z (hh_neg_tri _ _ _ (by decide)) (hh_neg_tri _ _ _ (by decide)) hs
  have adj_KU : IsShortEdge HHat r φ e_t2z → oU ≠ oK := fun hs ↦ by
    rw [← cU1, ← cK1]; exact claim1_adjacent_short_opposite_order hφ e_t2z e_s2z.symm e_s2t2
      e_t3t2.symm e_zt3.symm (hh_neg_tri _ _ _ (by decide)) (hh_neg_tri _ _ _ (by decide)) hs
  have adj_KY : IsShortEdge HHat r φ e_t3t2 → oY ≠ oK := fun hs ↦ by
    rw [← cK2]; exact claim1_adjacent_short_opposite_order hφ e_t3t2 e_t2t1 e_t3t1.symm
      e_zt3.symm e_t2z.symm nY (hh_neg_tri _ _ _ (by decide)) hs
  have adj_LY : IsShortEdge HHat r φ e_t3t1 → oL ≠ oY := fun hs ↦ by
    rw [← cL1, ← cY2]; exact claim1_adjacent_short_opposite_order hφ e_t3t1 e_w1t1.symm e_w1t3
      e_t3t2 e_t2t1 (hh_neg_tri _ _ _ (by decide)) (hh_neg_tri _ _ _ (by decide)) hs
  have adj_LD : IsShortEdge HHat r φ e_w1t1 → oD ≠ oL := fun hs ↦ by
    rw [← cL2]; exact claim1_adjacent_short_opposite_order hφ e_w1t1 e_t1t e_w1t.symm
      e_w1t3 e_t3t1 nD (hh_neg_tri _ _ _ (by decide)) hs
  have adj_YB : IsShortEdge HHat r φ e_t2t1 → oY ≠ oB := fun hs ↦ by
    rw [← cY1]; exact claim1_adjacent_short_opposite_order hφ e_t2t1 e_t3t1.symm e_t3t2
      e_t2s e_t1s.symm (hh_neg_tri _ _ _ (by decide)) nB hs
  have adj_CD : IsShortEdge HHat r φ e_w1t → oC ≠ oD := fun hs ↦ by
    rw [← cD2]; exact claim1_adjacent_short_opposite_order hφ e_w1t e_ts1 e_w1s1.symm
      e_w1t1 e_t1t nC (hh_neg_tri _ _ _ (by decide)) hs
  -- Contrapositives for shared edges where we deduce longness from equal orders
  have long_MD : oD = oM → IsLongEdge HHat r φ e_t1t := fun heq ↦
    claim1_same_order_implies_long hφ e_t1t e_w1t.symm e_w1t1 e_t1s e_st
      (hh_neg_tri _ _ _ (by decide)) nM (by rw [cD1]; exact heq)
  have long_MB : oM = oB → IsLongEdge HHat r φ e_t1s := fun heq ↦
    claim1_same_order_implies_long hφ e_t1s e_st e_t1t.symm e_t2t1.symm e_t2s
      (hh_neg_tri _ _ _ (by decide)) (hh_neg_tri _ _ _ (by decide)) (by rw [cM1, cB2]; exact heq)
  -- Claim 1(ii) at P (exterior triangles C, M, A around reversed embedP)
  have hP_not_all : ¬ (oC = oM ∧ oM = oA) := by
    have h := claim1_TPlus_not_all_same_order_rev hφ hr4 hr5 tpSwitchU embedP
      (fun _ _ hadj ↦ embedP_switch_adj hadj) (fun _ _ hadj ↦ embedP_switch_edgeSign hadj)
      e_ts1 e_st e_s1s
      e_w1s1.symm e_w1t (hh_neg_tri _ _ _ (by decide))
      e_t1t.symm e_t1s (hh_neg_tri _ _ _ (by decide))
      e_ss2 e_s1s2.symm (hh_neg_tri _ _ _ (by decide))
    change ¬ (triOrder HHat hr0 φ e_ts1 e_w1t = triOrder HHat hr0 φ e_st e_t1s ∧
      triOrder HHat hr0 φ e_st e_t1s = oA) at h
    rwa [cC1, cM2] at h
  -- Claim 1(ii) & (iii) at Q (exterior triangles U, B, A around embedQ)
  have hQ_not_all : ¬ (oU = oB ∧ oB = oA) := by
    have h := claim1_TPlus_not_all_same_order hφ hr4 hr5 tpSwitchU embedQ
      (fun _ _ hadj ↦ embedQ_switch_adj hadj) (fun _ _ hadj ↦ embedQ_switch_edgeSign hadj)
      e_s2t2 e_t2s e_ss2
      e_t2z e_s2z.symm (hh_neg_tri _ _ _ (by decide))
      e_t1s.symm e_t2t1.symm (hh_neg_tri _ _ _ (by decide))
      e_s1s2.symm e_s1s (hh_neg_tri _ _ _ (by decide))
    change ¬ (oU = triOrder HHat hr0 φ e_t2s e_t2t1.symm ∧
      triOrder HHat hr0 φ e_t2s e_t2t1.symm = triOrder HHat hr0 φ e_ss2 e_s1s) at h
    rwa [cB1, cA1] at h
  have hQ_long_UQ : IsLongEdge HHat r φ e_s2t2 → oB ≠ oA := by
    have h := (claim1_TPlus_long_implies_opposite hφ hr4 hr5 tpSwitchU embedQ
      (fun _ _ hadj ↦ embedQ_switch_adj hadj) (fun _ _ hadj ↦ embedQ_switch_edgeSign hadj)
      e_s2t2 e_t2s e_ss2
      e_t2z e_s2z.symm (hh_neg_tri _ _ _ (by decide))
      e_t1s.symm e_t2t1.symm (hh_neg_tri _ _ _ (by decide))
      e_s1s2.symm e_s1s (hh_neg_tri _ _ _ (by decide))).1
    change IsLongEdge HHat r φ e_s2t2 →
      triOrder HHat hr0 φ e_t2s e_t2t1.symm ≠ triOrder HHat hr0 φ e_ss2 e_s1s at h
    rwa [cB1, cA1] at h
  -- Central obstruction: A = C ∧ B = D → A = B
  have hCentral : oA = oC → oB = oD → oA = oB := by
    intro hAC hBD
    by_contra hAB
    have hMA : oM ≠ oA := fun h ↦ hP_not_all ⟨hAC.symm.trans h.symm, h⟩
    have hMB : oM = oB := eq_of_ne_ne hMA (Ne.symm hAB)
    have hDM : oD = oM := hBD.symm.trans hMB.symm
    have hl_MD : IsLongEdge HHat r φ e_t1t.symm := (isLongEdge_symm e_t1t).mpr (long_MD hDM)
    have hl_MB : IsLongEdge HHat r φ e_t1s := long_MB hMB
    exact negTriangle_not_both_long hφ hr5 e_t1t.symm e_t1s e_st nM ⟨hl_MD, hl_MB⟩
  -- Suppose for contradiction that w1 w2 (OV) is long
  by_contra hnot_short
  have hl_OV : IsLongEdge HHat r φ hw12 := long_of_not_short hnot_short
  -- In O: OR and OE are short → R = E
  have hO_short := short_of_long_in_neg_tri hφ hr5 hw12.symm e_w1w3 e_w3w2
    (hh_neg_tri _ _ _ (by decide)) ((isLongEdge_symm hw12).mpr hl_OV)
  have hs_OR : IsShortEdge HHat r φ e_w1w3 := hO_short.1
  have hs_OE : IsShortEdge HHat r φ e_w3w2 := hO_short.2
  have hRE : oR = oE := eq_of_ne_ne (adj_OR hs_OR).symm (adj_OE hs_OE).symm
  -- In V: VL and VF are short → L = F
  have hV_short := short_of_long_in_neg_tri hφ hr5 hw12 e_w2t3 e_w1t3.symm nV hl_OV
  have hs_VF : IsShortEdge HHat r φ e_w2t3 := hV_short.1
  have hs_VL : IsShortEdge HHat r φ e_w1t3 := (isShortEdge_symm e_w1t3).mp hV_short.2
  have hLF : oL = oF := eq_of_ne_ne (adj_VL hs_VL) (adj_VF hs_VF).symm
  -- Red filling rules for R (0), E (1), H (2), U (3), K (4), F (5), L (6)
  have sR := short_of_long_red hφ hr4 hr5 0 e_w1s1 e_s1w3 e_w1w3.symm
  have lR := long_of_two_short_red hφ hr4 hr5 0 e_w1s1 e_s1w3 e_w1w3.symm
  have sE := short_of_long_red hφ hr4 hr5 1 e_w3z e_zw2 e_w3w2.symm
  have lE := long_of_two_short_red hφ hr4 hr5 1 e_w3z e_zw2 e_w3w2.symm
  have sH := short_of_long_red hφ hr4 hr5 2 e_w3s2 e_s2z e_w3z.symm
  have lH := long_of_two_short_red hφ hr4 hr5 2 e_w3s2 e_s2z e_w3z.symm
  have sU := short_of_long_red hφ hr4 hr5 3 e_s2t2 e_t2z e_s2z.symm
  have lU := long_of_two_short_red hφ hr4 hr5 3 e_s2t2 e_t2z e_s2z.symm
  have sK := short_of_long_red hφ hr4 hr5 4 e_zt3.symm e_t2z.symm e_t3t2.symm
  have lK := long_of_two_short_red hφ hr4 hr5 4 e_zt3.symm e_t2z.symm e_t3t2.symm
  have sF := short_of_long_red hφ hr4 hr5 5 e_zw2.symm e_zt3 e_w2t3.symm
  have lF := long_of_two_short_red hφ hr4 hr5 5 e_zw2.symm e_zt3 e_w2t3.symm
  have sL := short_of_long_red hφ hr4 hr5 6 e_w1t3 e_t3t1 e_w1t1.symm
  have lL := long_of_two_short_red hφ hr4 hr5 6 e_w1t3 e_t3t1 e_w1t1.symm
  -- Split on Case 1 (EF long) vs Case 2 (EF short)
  by_cases hEF : IsLongEdge HHat r φ e_zw2
  · -- CASE 1: EF is long
    have hs_EH : IsShortEdge HHat r φ e_w3z := (sE.2.1 hEF).1
    have hs_FK : IsShortEdge HHat r φ e_zt3 := (sF.1 ((isLongEdge_symm e_zw2).mpr hEF)).1
    have hRH : oR ≠ oH := by rw [hRE]; exact adj_EH hs_EH
    have hLK : oL ≠ oK := by rw [hLF]; exact adj_FK hs_FK
    -- XA is short (since X agrees with R or H)
    have hs_XA : IsShortEdge HHat r φ e_s1s2 := by
      by_cases hXR : oX = oR
      · have hl_RX : IsLongEdge HHat r φ e_s1w3 := long_of_not_short fun hs ↦ adj_RX hs hXR.symm
        exact (short_of_long_in_neg_tri hφ hr5 e_s1w3.symm e_s1s2 e_w3s2.symm nX
          ((isLongEdge_symm e_s1w3).mpr hl_RX)).1
      · have hXH : oX = oH := eq_of_ne_ne hXR hRH.symm
        have hl_HX : IsLongEdge HHat r φ e_w3s2 := long_of_not_short fun hs ↦ adj_HX hs hXH.symm
        exact (short_of_long_in_neg_tri hφ hr5 e_w3s2.symm e_s1w3.symm e_s1s2
          (hh_neg_tri _ _ _ (by decide)) ((isLongEdge_symm e_w3s2).mpr hl_HX)).2
    have hXA : oX ≠ oA := adj_XA hs_XA
    -- YB is short (since Y agrees with L or K)
    have hs_YB : IsShortEdge HHat r φ e_t2t1 := by
      by_cases hYL : oY = oL
      · have hl_LY : IsLongEdge HHat r φ e_t3t1 := long_of_not_short fun hs ↦ adj_LY hs hYL.symm
        exact (short_of_long_in_neg_tri hφ hr5 e_t3t1.symm e_t3t2 e_t2t1
          (hh_neg_tri _ _ _ (by decide)) ((isLongEdge_symm e_t3t1).mpr hl_LY)).2
      · have hYK : oY = oK := eq_of_ne_ne hYL hLK.symm
        have hl_KY : IsLongEdge HHat r φ e_t3t2 := long_of_not_short fun hs ↦ adj_KY hs hYK
        exact (short_of_long_in_neg_tri hφ hr5 e_t3t2 e_t2t1 e_t3t1.symm nY hl_KY).1
    have hYB : oY ≠ oB := adj_YB hs_YB
    -- Upper arm analysis
    have hUpper_short : IsShortEdge HHat r φ e_s2z →
        oA = oU ∧ IsLongEdge HHat r φ e_w1s1 := fun hs_HU ↦ by
      have hl_HX : IsLongEdge HHat r φ e_w3s2 :=
        lH.2.1 hs_HU ((isShortEdge_symm e_w3z).mpr hs_EH)
      have hs_RX : IsShortEdge HHat r φ e_s1w3 := (isShortEdge_symm e_s1w3).mp
        (short_of_long_in_neg_tri hφ hr5 e_w3s2.symm e_s1w3.symm e_s1s2
          (hh_neg_tri _ _ _ (by decide)) ((isLongEdge_symm e_w3s2).mpr hl_HX)).1
      have hl_RC : IsLongEdge HHat r φ e_w1s1 :=
        lR.2.1 hs_RX ((isShortEdge_symm e_w1w3).mpr hs_OR)
      have hXH : oX = oH := eq_of_ne_ne (adj_RX hs_RX).symm hRH.symm
      have hAU : oA = oU := eq_of_ne_ne (hXH ▸ hXA.symm) (adj_HU hs_HU).symm
      exact ⟨hAU, hl_RC⟩
    have hUpper_long : IsLongEdge HHat r φ e_s2z → oA = oC := fun hl_HU ↦ by
      have hs_HX : IsShortEdge HHat r φ e_w3s2 := (sH.2.1 hl_HU).1
      have hXR : oX = oR := eq_of_ne_ne (adj_HX hs_HX).symm hRH
      have hl_RX : IsLongEdge HHat r φ e_s1w3 := long_of_not_short fun hs ↦ adj_RX hs hXR.symm
      have hs_RC : IsShortEdge HHat r φ e_w1s1 := (sR.2.1 hl_RX).1
      exact eq_of_ne_ne (hXR ▸ hXA.symm) (adj_RC hs_RC).symm
    -- Lower arm analysis
    have hLower_short : IsShortEdge HHat r φ e_t2z →
        oB = oU ∧ IsLongEdge HHat r φ e_w1t1 := fun hs_KU ↦ by
      have hl_KY : IsLongEdge HHat r φ e_t3t2 := (isLongEdge_symm e_t3t2).mp
        (lK.1 ((isShortEdge_symm e_zt3).mpr hs_FK) ((isShortEdge_symm e_t2z).mpr hs_KU))
      have hs_LY : IsShortEdge HHat r φ e_t3t1 := (isShortEdge_symm e_t3t1).mp
        (short_of_long_in_neg_tri hφ hr5 e_t3t2 e_t2t1 e_t3t1.symm nY hl_KY).2
      have hl_LD : IsLongEdge HHat r φ e_w1t1 := (isLongEdge_symm e_w1t1).mp
        (lL.1 hs_VL hs_LY)
      have hYK : oY = oK := eq_of_ne_ne (adj_LY hs_LY).symm hLK.symm
      have hBU : oB = oU := eq_of_ne_ne (hYK ▸ hYB.symm) (adj_KU hs_KU)
      exact ⟨hBU, hl_LD⟩
    have hLower_long : IsLongEdge HHat r φ e_t2z → oB = oD := fun hl_KU ↦ by
      have hs_KY : IsShortEdge HHat r φ e_t3t2 := (isShortEdge_symm e_t3t2).mp
        (sK.2.1 ((isLongEdge_symm e_t2z).mpr hl_KU)).2
      have hYL : oY = oL := eq_of_ne_ne (adj_KY hs_KY) hLK
      have hl_LY : IsLongEdge HHat r φ e_t3t1 := long_of_not_short fun hs ↦ adj_LY hs hYL.symm
      have hs_LD : IsShortEdge HHat r φ e_w1t1 := (isShortEdge_symm e_w1t1).mp (sL.2.1 hl_LY).2
      exact eq_of_ne_ne (hYL ▸ hYB.symm) (adj_LD hs_LD)
    -- At least one of HU, KU is short (from U being red)
    have hNotBothLong : ¬ (IsLongEdge HHat r φ e_s2z ∧ IsLongEdge HHat r φ e_t2z) := by
      rintro ⟨hl_HU, hl_KU⟩
      exact not_short_of_long ((isLongEdge_symm e_s2z).mpr hl_HU) (sU.2.1 hl_KU).2
    -- Split on HU short vs long
    by_cases hs_HU : IsShortEdge HHat r φ e_s2z
    · obtain ⟨hAU, hl_RC⟩ := hUpper_short hs_HU
      -- CD is short (from RC long in C), so C ≠ D
      have hs_CD : IsShortEdge HHat r φ e_w1t :=
        (short_of_long_in_neg_tri hφ hr5 e_w1s1.symm e_w1t e_ts1 (hh_neg_tri _ _ _ (by decide))
          ((isLongEdge_symm e_w1s1).mpr hl_RC)).1
      have hCD : oC ≠ oD := adj_CD hs_CD
      -- KU cannot also be short (else A = B = U, contradicting Q)
      have hl_KU : IsLongEdge HHat r φ e_t2z := long_of_not_short fun hs_KU ↦
        hQ_not_all ⟨(hLower_short hs_KU).1.symm, (hLower_short hs_KU).1.trans hAU.symm⟩
      have hBD : oB = oD := hLower_long hl_KU
      have hAB : oA ≠ oB := fun h ↦ hQ_not_all ⟨hAU.symm.trans h, h.symm⟩
      have hAC : oA = oC := eq_of_ne_ne (hBD ▸ hAB) hCD
      exact hAB (hCentral hAC hBD)
    · have hl_HU : IsLongEdge HHat r φ e_s2z := long_of_not_short hs_HU
      have hs_KU : IsShortEdge HHat r φ e_t2z := by
        by_contra hns_KU; exact hNotBothLong ⟨hl_HU, long_of_not_short hns_KU⟩
      have hAC : oA = oC := hUpper_long hl_HU
      obtain ⟨hBU, hl_LD⟩ := hLower_short hs_KU
      -- CD is short (from LD long in D), so C ≠ D
      have hs_CD : IsShortEdge HHat r φ e_w1t := (isShortEdge_symm e_w1t).mp
        (short_of_long_in_neg_tri hφ hr5 e_w1t1 e_t1t e_w1t.symm nD hl_LD).2
      have hCD : oC ≠ oD := adj_CD hs_CD
      have hAB : oA ≠ oB := fun h ↦ hQ_not_all ⟨hBU.symm, h.symm⟩
      have hBD : oB = oD := eq_of_ne_ne (hAC ▸ hAB.symm) hCD.symm
      exact hAB (hCentral hAC hBD)
  · -- CASE 2: EF is short
    have hs_EF : IsShortEdge HHat r φ e_zw2 := short_of_not_long hEF
    have hRL : oR ≠ oL := by rw [hRE, hLF]; exact adj_EF hs_EF
    -- EH and FK are long (from E and F)
    have hl_EH : IsLongEdge HHat r φ e_w3z :=
      lE.2.1 hs_EF ((isShortEdge_symm e_w3w2).mpr hs_OE)
    have hl_FK : IsLongEdge HHat r φ e_zt3 :=
      lF.2.2 ((isShortEdge_symm e_w2t3).mpr hs_VF) ((isShortEdge_symm e_zw2).mpr hs_EF)
    -- From H: HX and HU are short, so X = U
    have hH_s := sH.2.2 ((isLongEdge_symm e_w3z).mpr hl_EH)
    have hs_HX : IsShortEdge HHat r φ e_w3s2 := hH_s.1
    have hs_HU : IsShortEdge HHat r φ e_s2z := hH_s.2
    have hXU : oX = oU := eq_of_ne_ne (adj_HX hs_HX).symm (adj_HU hs_HU).symm
    -- From K: KU and KY are short, so Y = U
    have hK_s := sK.1 ((isLongEdge_symm e_zt3).mpr hl_FK)
    have hs_KU : IsShortEdge HHat r φ e_t2z := (isShortEdge_symm e_t2z).mp hK_s.1
    have hs_KY : IsShortEdge HHat r φ e_t3t2 := (isShortEdge_symm e_t3t2).mp hK_s.2
    have hYU : oY = oU := eq_of_ne_ne (adj_KY hs_KY) (adj_KU hs_KU)
    -- From U: UQ is long → Claim 1(iii) gives B ≠ A
    have hl_UQ : IsLongEdge HHat r φ e_s2t2 :=
      lU.2.1 hs_KU ((isShortEdge_symm e_s2z).mpr hs_HU)
    have hBA : oB ≠ oA := hQ_long_UQ hl_UQ
    -- Exactly one of R, L equals U (since R ≠ L)
    by_cases hRU : oR = oU
    · -- R = U = X → RX long
      have hl_RX : IsLongEdge HHat r φ e_s1w3 :=
        long_of_not_short fun hs ↦ adj_RX hs (hRU.trans hXU.symm)
      have hs_RC : IsShortEdge HHat r φ e_w1s1 := (sR.2.1 hl_RX).1
      have hs_XA : IsShortEdge HHat r φ e_s1s2 :=
        (short_of_long_in_neg_tri hφ hr5 e_s1w3.symm e_s1s2 e_w3s2.symm nX
          ((isLongEdge_symm e_s1w3).mpr hl_RX)).1
      have hCU : oC ≠ oU := by rw [← hRU]; exact (adj_RC hs_RC).symm
      have hAU : oA ≠ oU := by rw [← hXU]; exact (adj_XA hs_XA).symm
      have hAC : oA = oC := eq_of_ne_ne hAU hCU
      have hBU : oB = oU := eq_of_ne_ne hBA hAU.symm
      -- B = U = Y → YB long → LY short → LD long → CD short → B = D
      have hl_YB : IsLongEdge HHat r φ e_t2t1 :=
        long_of_not_short fun hs ↦ adj_YB hs (hYU.trans hBU.symm)
      have hs_LY : IsShortEdge HHat r φ e_t3t1 := (isShortEdge_symm e_t3t1).mp
        (short_of_long_in_neg_tri hφ hr5 e_t2t1 e_t3t1.symm e_t3t2
          (hh_neg_tri _ _ _ (by decide)) hl_YB).1
      have hl_LD : IsLongEdge HHat r φ e_w1t1 := (isLongEdge_symm e_w1t1).mp (lL.1 hs_VL hs_LY)
      have hs_CD : IsShortEdge HHat r φ e_w1t := (isShortEdge_symm e_w1t).mp
        (short_of_long_in_neg_tri hφ hr5 e_w1t1 e_t1t e_w1t.symm nD hl_LD).2
      have hBD : oB = oD := eq_of_ne_ne (hAC ▸ hBA) (adj_CD hs_CD).symm
      exact hBA.symm (hCentral hAC hBD)
    · -- L = U = Y (mirror arm) → LY long
      have hLU : oL = oU := eq_of_ne_ne hRL.symm (Ne.symm hRU)
      have hl_LY : IsLongEdge HHat r φ e_t3t1 :=
        long_of_not_short fun hs ↦ adj_LY hs (hLU.trans hYU.symm)
      have hs_LD : IsShortEdge HHat r φ e_w1t1 := (isShortEdge_symm e_w1t1).mp (sL.2.1 hl_LY).2
      have hs_YB : IsShortEdge HHat r φ e_t2t1 :=
        (short_of_long_in_neg_tri hφ hr5 e_t3t1.symm e_t3t2 e_t2t1
          (hh_neg_tri _ _ _ (by decide)) ((isLongEdge_symm e_t3t1).mpr hl_LY)).2
      have hDU : oD ≠ oU := by rw [← hLU]; exact adj_LD hs_LD
      have hBU : oB ≠ oU := by rw [← hYU]; exact (adj_YB hs_YB).symm
      have hBD : oB = oD := eq_of_ne_ne hBU hDU
      have hAU : oA = oU := eq_of_ne_ne hBA.symm hBU.symm
      -- A = U = X → XA long → RX short → RC long → CD short → A = C
      have hl_XA : IsLongEdge HHat r φ e_s1s2 :=
        long_of_not_short fun hs ↦ adj_XA hs (hXU.trans hAU.symm)
      have hs_RX : IsShortEdge HHat r φ e_s1w3 := (isShortEdge_symm e_s1w3).mp
        (short_of_long_in_neg_tri hφ hr5 e_s1s2 e_w3s2.symm e_s1w3.symm
          (hh_neg_tri _ _ _ (by decide)) hl_XA).2
      have hl_RC : IsLongEdge HHat r φ e_w1s1 :=
        lR.2.1 hs_RX ((isShortEdge_symm e_w1w3).mpr hs_OR)
      have hs_CD : IsShortEdge HHat r φ e_w1t :=
        (short_of_long_in_neg_tri hφ hr5 e_w1s1.symm e_w1t e_ts1 (hh_neg_tri _ _ _ (by decide))
          ((isLongEdge_symm e_w1s1).mpr hl_RC)).1
      have hAC : oA = oC := eq_of_ne_ne (hBD ▸ hBA.symm) (adj_CD hs_CD)
      exact hBA.symm (hCentral hAC hBD)

/-- Applying Lemma 2.2 to the three copies $\widehat{H}_1, \widehat{H}_2, \widehat{H}_3$ in
$G_{85}$ shows that all three outer frame edges $uv, vx, xu$ are short in every circular
$r$-coloring of $G_{85}$ with $4 \le r < 5$. -/
theorem G85_frame_outer_edges_short {r : ℝ} {φ : Fin 85 → AddCircle r}
    (hφ : IsCircularColoring G85 r φ) (hr4 : 4 ≤ r) (hr5 : r < 5)
    (huv : G85.ground.Adj gU gV) (hvx : G85.ground.Adj gV gX) (hxu : G85.ground.Adj gX gU) :
    IsShortEdge G85 r φ huv ∧ IsShortEdge G85 r φ hvx ∧ IsShortEdge G85 r φ hxu := by
  have hw12 : HHat.ground.Adj hhW1 hhW2 := hh_adj (by decide)
  have hcopy : ∀ c : Fin 3,
      IsShortEdge G85 r φ (embedHHat_adj c hw12) := fun c ↦ by
    have hφc : IsCircularColoring HHat r (φ ∘ embedHHat c) :=
      hφ.comp (embedHHat c) (fun _ _ h ↦ embedHHat_adj c h) (fun _ _ h ↦ embedHHat_edgeSign c h)
    have hs := HHat_marked_edge_short hφc hr4 hr5 hw12
    exact (isShortEdge_comp (embedHHat c) hw12 (embedHHat_adj c hw12)
      (embedHHat_edgeSign c hw12)).mp hs
  exact ⟨hcopy 0, hcopy 1, hcopy 2⟩

end Papers.arxiv_2610_34118
