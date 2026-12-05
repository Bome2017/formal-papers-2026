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
public import Papers.arxiv_2610_34118.Graphs

/-!
# Properties of the Triangular Fillings $T^-$, $T^+$ and Circular-Order Rules

This module proves Lemma 2.1 (boundary long-edge constraints for the triangular fillings $T^-$
and $T^+$) and Claim 1 (circular-order constraints across shared short edges and around copies
of $T^+$) from Wang and Zhou, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_34118.TMinus_exactly_one_long_boundary`,
  `Papers.arxiv_2610_34118.TMinus_embed_exactly_one_long`: Lemma 2.1(i) for $T^-$ and its
  signed embeddings.
* `Papers.arxiv_2610_34118.TPlus_at_most_one_long_boundary`,
  `Papers.arxiv_2610_34118.TPlus_switchBy_at_most_one_long_boundary`,
  `Papers.arxiv_2610_34118.TPlusSwitched_at_most_one_long_boundary`: Lemma 2.1(ii) for $T^+$
  and its switched copies.
* `Papers.arxiv_2610_34118.claim1_adjacent_short_opposite_order`,
  `Papers.arxiv_2610_34118.claim1_same_order_implies_long`: Claim 1(i).
* `Papers.arxiv_2610_34118.claim1_TPlus_not_all_same_order`,
  `Papers.arxiv_2610_34118.claim1_TPlus_long_implies_opposite`,
  `Papers.arxiv_2610_34118.claim1_TPlus_not_all_same_order_rev`,
  `Papers.arxiv_2610_34118.claim1_TPlus_long_implies_opposite_rev`: Claim 1(ii) and 1(iii)
  in both boundary orientations.
-/

public section

namespace Papers.arxiv_2610_34118

/-! ### Private API Helpers for Non-Exposed Definitions from `Defs` -/

/-- Any circumference `r` admitting a circular $r$-coloring is strictly positive. -/
theorem IsCircularColoring.pos {V : Type*} {S : SimpleGraph.SignedGraph V} {r : ℝ}
    {φ : V → AddCircle r} (hφ : IsCircularColoring S r φ) : 0 < r := by
  linarith [((isCircularColoring_def S r φ).mp hφ).1]

private lemma coloring_neg_dist {V : Type*} {S : SimpleGraph.SignedGraph V} {r : ℝ}
    {φ : V → AddCircle r} (hφ : IsCircularColoring S r φ) {u v : V}
    (h : S.ground.Adj u v) (hs : S.edgeSign h = -1) : 1 ≤ dist (φ u) (φ v) :=
  (((isCircularColoring_def S r φ).mp hφ).2 h).1 hs

private lemma coloring_pos_dist {V : Type*} {S : SimpleGraph.SignedGraph V} {r : ℝ}
    {φ : V → AddCircle r} (hφ : IsCircularColoring S r φ) {u v : V}
    (h : S.ground.Adj u v) (hs : S.edgeSign h = 1) : dist (φ u) (φ v) ≤ r / 2 - 1 :=
  (((isCircularColoring_def S r φ).mp hφ).2 h).2 hs

private lemma isLongEdge_comp {V W : Type*} {S₁ : SimpleGraph.SignedGraph V}
    {S₂ : SimpleGraph.SignedGraph W} {r : ℝ} {φ : W → AddCircle r} (f : V → W)
    {u v : V} (h : S₁.ground.Adj u v) (h2 : S₂.ground.Adj (f u) (f v))
    (hsign : S₂.edgeSign h2 = S₁.edgeSign h) :
    IsLongEdge S₁ r (φ ∘ f) h ↔ IsLongEdge S₂ r φ h2 := by
  rw [isLongEdge_def, isLongEdge_def]
  exact not_congr (isShortEdge_comp f h h2 hsign)

private lemma isLongEdge_neg_iff {V : Type*} {S : SimpleGraph.SignedGraph V} {r : ℝ}
    {φ : V → AddCircle r} {u v : V} (h : S.ground.Adj u v) :
    IsLongEdge S r (fun x ↦ -φ x) h ↔ IsLongEdge S r φ h := by
  rw [isLongEdge_def, isLongEdge_def]
  exact not_congr (isShortEdge_neg_iff h)

/-! ### 1. Lemma 2.1(i): The Negative Filling $T^-$ -/

section TMinusFilling

private lemma dist_ccw_ge_one_gap {r : ℝ} (hr : 0 < r) {a x y : AddCircle r}
    (hxy : 1 ≤ dist x y) :
    (ccwArcLen hr a x ≤ ccwArcLen hr a y → ccwArcLen hr a x + 1 ≤ ccwArcLen hr a y) ∧
    (ccwArcLen hr a y ≤ ccwArcLen hr a x → ccwArcLen hr a y + 1 ≤ ccwArcLen hr a x) := by
  constructor
  · intro hle
    have h1 := ccwArcLen_split_of_le hr hle
    have h2 : 1 ≤ ccwArcLen hr x y := hxy.trans (dist_le_ccwArcLen hr x y)
    linarith
  · intro hle
    have h1 := ccwArcLen_split_of_le hr hle
    have h2 : 1 ≤ ccwArcLen hr y x := by
      rw [dist_comm] at hxy; exact hxy.trans (dist_le_ccwArcLen hr y x)
    linarith

private lemma dist_between_of_ccw_le {r : ℝ} (hr : 0 < r) {a b c : AddCircle r}
    (hle : ccwArcLen hr a b ≤ ccwArcLen hr a c) :
    dist b c = min (ccwArcLen hr a c - ccwArcLen hr a b)
      (r - (ccwArcLen hr a c - ccwArcLen hr a b)) := by
  rw [dist_eq_min_ccwArcLen hr b c, ccwArcLen_split_of_le hr hle]

/-- **Lemma 2.1(i)**: In every circular $r$-coloring of $T^- = (K_4, -)$ with $4 \le r < 5$,
exactly one of the three outer boundary edges `tmU~tmV`, `tmV~tmW`, `tmW~tmU` is long. -/
theorem TMinus_exactly_one_long_boundary {r : ℝ} {φ : Fin 4 → AddCircle r}
    (hφ : IsCircularColoring TMinus r φ) (hr4 : 4 ≤ r) (hr5 : r < 5)
    (h_uv : TMinus.ground.Adj tmU tmV)
    (h_vw : TMinus.ground.Adj tmV tmW)
    (h_wu : TMinus.ground.Adj tmW tmU) :
    (IsLongEdge TMinus r φ h_uv ∧ IsShortEdge TMinus r φ h_vw ∧ IsShortEdge TMinus r φ h_wu) ∨
    (IsShortEdge TMinus r φ h_uv ∧ IsLongEdge TMinus r φ h_vw ∧ IsShortEdge TMinus r φ h_wu) ∨
    (IsShortEdge TMinus r φ h_uv ∧ IsShortEdge TMinus r φ h_vw ∧ IsLongEdge TMinus r φ h_wu) := by
  have hr0 : 0 < r := by linarith
  have h_ut : TMinus.ground.Adj tmU tmT := by decide
  have h_vt : TMinus.ground.Adj tmV tmT := by decide
  have h_wt : TMinus.ground.Adj tmW tmT := by decide
  have duv : 1 ≤ dist (φ tmU) (φ tmV) := coloring_neg_dist hφ h_uv (TMinus_edgeSign h_uv)
  have dvw : 1 ≤ dist (φ tmV) (φ tmW) := coloring_neg_dist hφ h_vw (TMinus_edgeSign h_vw)
  have dwu : 1 ≤ dist (φ tmW) (φ tmU) := coloring_neg_dist hφ h_wu (TMinus_edgeSign h_wu)
  have dut : 1 ≤ dist (φ tmU) (φ tmT) := coloring_neg_dist hφ h_ut (TMinus_edgeSign h_ut)
  have dvt : 1 ≤ dist (φ tmV) (φ tmT) := coloring_neg_dist hφ h_vt (TMinus_edgeSign h_vt)
  have dwt : 1 ≤ dist (φ tmW) (φ tmT) := coloring_neg_dist hφ h_wt (TMinus_edgeSign h_wt)
  have duw : 1 ≤ dist (φ tmU) (φ tmW) := by rwa [dist_comm]
  set xb := ccwArcLen hr0 (φ tmU) (φ tmV)
  set xc := ccwArcLen hr0 (φ tmU) (φ tmW)
  set xt := ccwArcLen hr0 (φ tmU) (φ tmT)
  have hb1 : 1 ≤ xb := duv.trans (dist_le_ccwArcLen hr0 _ _)
  have hb2 : xb ≤ r - 1 := by linarith [ccwArcLen_le_sub_dist hr0 (φ tmU) (φ tmV)]
  have hc1 : 1 ≤ xc := duw.trans (dist_le_ccwArcLen hr0 _ _)
  have hc2 : xc ≤ r - 1 := by linarith [ccwArcLen_le_sub_dist hr0 (φ tmU) (φ tmW)]
  have ht1 : 1 ≤ xt := dut.trans (dist_le_ccwArcLen hr0 _ _)
  have ht2 : xt ≤ r - 1 := by linarith [ccwArcLen_le_sub_dist hr0 (φ tmU) (φ tmT)]
  have g_bc := dist_ccw_ge_one_gap hr0 dvw (a := φ tmU)
  have g_bt := dist_ccw_ge_one_gap hr0 dvt (a := φ tmU)
  have g_ct := dist_ccw_ge_one_gap hr0 dwt (a := φ tmU)
  have hd_uv : dist (φ tmU) (φ tmV) = min xb (r - xb) := dist_eq_min_ccwArcLen hr0 _ _
  have hd_wu : dist (φ tmW) (φ tmU) = min xc (r - xc) := by
    rw [dist_comm]; exact dist_eq_min_ccwArcLen hr0 _ _
  rw [isLongEdge_of_neg_iff _ _ _ h_uv (TMinus_edgeSign h_uv),
    isShortEdge_of_neg_iff _ _ _ h_uv (TMinus_edgeSign h_uv),
    isLongEdge_of_neg_iff _ _ _ h_vw (TMinus_edgeSign h_vw),
    isShortEdge_of_neg_iff _ _ _ h_vw (TMinus_edgeSign h_vw),
    isLongEdge_of_neg_iff _ _ _ h_wu (TMinus_edgeSign h_wu),
    isShortEdge_of_neg_iff _ _ _ h_wu (TMinus_edgeSign h_wu), hd_uv, hd_wu]
  rcases le_total xb xc with hbc | hcb
  · have hbc1 : xb + 1 ≤ xc := g_bc.1 hbc
    have hd_vw : dist (φ tmV) (φ tmW) = min (xc - xb) (r - (xc - xb)) :=
      dist_between_of_ccw_le hr0 hbc
    rw [hd_vw]
    rcases le_total xt xb with htb | hbt
    · have htb1 : xt + 1 ≤ xb := g_bt.2 htb
      left
      refine ⟨le_min (by linarith) (by linarith), min_lt_of_left_lt (by linarith),
        min_lt_of_right_lt (by linarith)⟩
    · have hbt1 : xb + 1 ≤ xt := g_bt.1 hbt
      rcases le_total xt xc with htc | hct
      · have htc1 : xt + 1 ≤ xc := g_ct.2 htc
        right; left
        refine ⟨min_lt_of_left_lt (by linarith), le_min (by linarith) (by linarith),
          min_lt_of_right_lt (by linarith)⟩
      · have hct1 : xc + 1 ≤ xt := g_ct.1 hct
        right; right
        refine ⟨min_lt_of_left_lt (by linarith), min_lt_of_left_lt (by linarith),
          le_min (by linarith) (by linarith)⟩
  · have hcb1 : xc + 1 ≤ xb := g_bc.2 hcb
    have hd_vw : dist (φ tmV) (φ tmW) = min (xb - xc) (r - (xb - xc)) := by
      rw [dist_comm]; exact dist_between_of_ccw_le hr0 hcb
    rw [hd_vw]
    rcases le_total xt xc with htc | hct
    · have htc1 : xt + 1 ≤ xc := g_ct.2 htc
      right; right
      refine ⟨min_lt_of_right_lt (by linarith), min_lt_of_left_lt (by linarith),
        le_min (by linarith) (by linarith)⟩
    · have hct1 : xc + 1 ≤ xt := g_ct.1 hct
      rcases le_total xt xb with htb | hbt
      · have htb1 : xt + 1 ≤ xb := g_bt.2 htb
        right; left
        refine ⟨min_lt_of_right_lt (by linarith), le_min (by linarith) (by linarith),
          min_lt_of_left_lt (by linarith)⟩
      · have hbt1 : xb + 1 ≤ xt := g_bt.1 hbt
        left
        refine ⟨le_min (by linarith) (by linarith), min_lt_of_left_lt (by linarith),
          min_lt_of_left_lt (by linarith)⟩

/-- Corollary of Lemma 2.1(i): for any signed embedding `f : Fin 4 → V` of $T^-$ into a signed
graph `S` with a circular $r$-coloring ($4 \le r < 5$), exactly one of the three outer boundary
edges `f tmU ~ f tmV`, `f tmV ~ f tmW`, `f tmW ~ f tmU` is long. -/
theorem TMinus_embed_exactly_one_long {V : Type*} {S : SimpleGraph.SignedGraph V} {r : ℝ}
    {φ : V → AddCircle r} (hφ : IsCircularColoring S r φ) (hr4 : 4 ≤ r) (hr5 : r < 5)
    (f : Fin 4 → V)
    (hadj : ∀ ⦃a b : Fin 4⦄, TMinus.ground.Adj a b → S.ground.Adj (f a) (f b))
    (hsign : ∀ ⦃a b : Fin 4⦄ (h : TMinus.ground.Adj a b), S.edgeSign (hadj h) = TMinus.edgeSign h)
    (h_uv : S.ground.Adj (f tmU) (f tmV))
    (h_vw : S.ground.Adj (f tmV) (f tmW))
    (h_wu : S.ground.Adj (f tmW) (f tmU)) :
    (IsLongEdge S r φ h_uv ∧ IsShortEdge S r φ h_vw ∧ IsShortEdge S r φ h_wu) ∨
    (IsShortEdge S r φ h_uv ∧ IsLongEdge S r φ h_vw ∧ IsShortEdge S r φ h_wu) ∨
    (IsShortEdge S r φ h_uv ∧ IsShortEdge S r φ h_vw ∧ IsLongEdge S r φ h_wu) := by
  have hφ' : IsCircularColoring TMinus r (φ ∘ f) := hφ.comp f hadj hsign
  have huv0 : TMinus.ground.Adj tmU tmV := by decide
  have hvw0 : TMinus.ground.Adj tmV tmW := by decide
  have hwu0 : TMinus.ground.Adj tmW tmU := by decide
  have h1 := TMinus_exactly_one_long_boundary hφ' hr4 hr5 huv0 hvw0 hwu0
  have s_uv : IsShortEdge TMinus r (φ ∘ f) huv0 ↔ IsShortEdge S r φ h_uv :=
    isShortEdge_comp f huv0 h_uv (hsign huv0)
  have s_vw : IsShortEdge TMinus r (φ ∘ f) hvw0 ↔ IsShortEdge S r φ h_vw :=
    isShortEdge_comp f hvw0 h_vw (hsign hvw0)
  have s_wu : IsShortEdge TMinus r (φ ∘ f) hwu0 ↔ IsShortEdge S r φ h_wu :=
    isShortEdge_comp f hwu0 h_wu (hsign hwu0)
  have l_uv : IsLongEdge TMinus r (φ ∘ f) huv0 ↔ IsLongEdge S r φ h_uv :=
    isLongEdge_comp f huv0 h_uv (hsign huv0)
  have l_vw : IsLongEdge TMinus r (φ ∘ f) hvw0 ↔ IsLongEdge S r φ h_vw :=
    isLongEdge_comp f hvw0 h_vw (hsign hvw0)
  have l_wu : IsLongEdge TMinus r (φ ∘ f) hwu0 ↔ IsLongEdge S r φ h_wu :=
    isLongEdge_comp f hwu0 h_wu (hsign hwu0)
  simpa only [s_uv, s_vw, s_wu, l_uv, l_vw, l_wu] using h1

end TMinusFilling

/-! ### 2. Lemma 2.1(ii): The Positive Filling $T^+$ -/

section TPlusFilling

/-- Symmetric representative of `c : AddCircle r` in `[-r / 2, r / 2)`. -/
private noncomputable def repSym {r : ℝ} (hr : 0 < r) (c : AddCircle r) : ℝ :=
  if AddCircle.repIco r hr c < r / 2 then AddCircle.repIco r hr c
  else AddCircle.repIco r hr c - r

private lemma repSym_ge {r : ℝ} (hr : 0 < r) (c : AddCircle r) : -(r / 2) ≤ repSym hr c := by
  unfold repSym
  split_ifs with h
  · linarith [AddCircle.repIco_nonneg r hr c]
  · linarith

private lemma repSym_lt {r : ℝ} (hr : 0 < r) (c : AddCircle r) : repSym hr c < r / 2 := by
  unfold repSym
  split_ifs with h
  · exact h
  · linarith [AddCircle.repIco_lt r hr c]

private lemma coe_repSym {r : ℝ} (hr : 0 < r) (c : AddCircle r) :
    (repSym hr c : AddCircle r) = c := by
  unfold repSym
  split_ifs with h
  · exact AddCircle.coe_repIco r hr c
  · rw [AddCircle.coe_sub, AddCircle.coe_repIco, AddCircle.coe_period, sub_zero]

private lemma repSym_zero {r : ℝ} (hr : 0 < r) : repSym hr (0 : AddCircle r) = 0 := by
  have h0 : AddCircle.repIco r hr (0 : AddCircle r) = 0 := by
    rw [show (0 : AddCircle r) = ((0 : ℝ) : AddCircle r) from rfl]
    exact AddCircle.repIco_coe_of_mem hr le_rfl hr
  unfold repSym
  rw [h0]
  have : (0 : ℝ) < r / 2 := by linarith
  simp [this]

private lemma repSym_neg_of_pos {r : ℝ} (hr : 0 < r) {c : AddCircle r} (hpos : 0 < repSym hr c) :
    repSym hr (-c) = -repSym hr c := by
  have hlt : repSym hr c < r / 2 := repSym_lt hr c
  have hcoe : ((r - repSym hr c : ℝ) : AddCircle r) = -c := by
    rw [AddCircle.coe_sub, AddCircle.coe_period, zero_sub, coe_repSym]
  have hico : AddCircle.repIco r hr (-c) = r - repSym hr c := by
    rw [← hcoe]
    exact AddCircle.repIco_coe_of_mem hr (by linarith) (by linarith)
  have hnot : ¬ (r - repSym hr c < r / 2) := by linarith
  calc
    repSym hr (-c) = if AddCircle.repIco r hr (-c) < r / 2 then AddCircle.repIco r hr (-c)
        else AddCircle.repIco r hr (-c) - r := rfl
    _ = (r - repSym hr c) - r := by rw [hico, ite_eq_right_iff.mpr (fun h ↦ absurd h hnot)]
    _ = -repSym hr c := by ring

private lemma dist_zero_eq_abs_repSym {r : ℝ} (hr : 0 < r) (c : AddCircle r) :
    dist (0 : AddCircle r) c = |repSym hr c| := by
  have hge := repSym_ge hr c
  have hlt := repSym_lt hr c
  have habs : |repSym hr c| ≤ r / 2 := abs_le.mpr ⟨hge, hlt.le⟩
  calc
    dist (0 : AddCircle r) c = ‖c‖ := dist_zero_left c
    _ = ‖(repSym hr c : AddCircle r)‖ := by rw [coe_repSym hr c]
    _ = min |repSym hr c| (r - |repSym hr c|) :=
      AddCircle.norm_coe_eq_min_of_abs_le hr (by linarith)
    _ = |repSym hr c| := min_eq_left (by linarith)

private lemma dist_eq_min_abs_repSym {r : ℝ} (hr : 0 < r) (a b : AddCircle r) :
    dist a b = min |repSym hr a - repSym hr b| (r - |repSym hr a - repSym hr b|) := by
  have ha1 := repSym_ge hr a
  have ha2 := repSym_lt hr a
  have hb1 := repSym_ge hr b
  have hb2 := repSym_lt hr b
  have habs : |repSym hr a - repSym hr b| ≤ r := abs_le.mpr ⟨by linarith, by linarith⟩
  calc
    dist a b = ‖a - b‖ := dist_eq_norm a b
    _ = ‖((repSym hr a - repSym hr b : ℝ) : AddCircle r)‖ := by
      rw [AddCircle.coe_sub, coe_repSym hr a, coe_repSym hr b]
    _ = min |repSym hr a - repSym hr b| (r - |repSym hr a - repSym hr b|) :=
      AddCircle.norm_coe_eq_min_of_abs_le hr habs

/-- Core contradiction for Lemma 2.1(ii): with `φ tpU = 0` and `repSym hr (φ tpX) < 0`,
boundary edges `uv` and `uw` of `TPlus` cannot both be long. -/
private lemma TPlus_not_uv_uw_of_normalized {r : ℝ} {φ : Fin 9 → AddCircle r}
    (hφ : IsCircularColoring TPlus r φ) (hr4 : 4 ≤ r) (hr5 : r < 5)
    (hu0 : φ tpU = 0)
    (hx_neg : repSym (by linarith : 0 < r) (φ tpX) < 0)
    (hluv : IsLongEdge TPlus r φ (by decide : TPlus.ground.Adj tpU tpV))
    (hluw : IsLongEdge TPlus r φ (by decide : TPlus.ground.Adj tpU tpW)) : False := by
  have hr0 : 0 < r := by linarith
  set δ : ℝ := r / 2 - 2
  set ℓ : ℝ := r / 2 - 1
  have hδ0 : 0 ≤ δ := by dsimp [δ]; linarith
  have hδhalf : δ < 1 / 2 := by dsimp [δ]; linarith
  have hℓ_eq : ℓ = 1 + δ := by dsimp [δ, ℓ]; ring
  have hr_eq : r = 2 * ℓ + 2 := by dsimp [ℓ]; ring
  set v : ℝ := repSym hr0 (φ tpV)
  set w : ℝ := repSym hr0 (φ tpW)
  set x : ℝ := repSym hr0 (φ tpX)
  set y : ℝ := repSym hr0 (φ tpY)
  set z : ℝ := repSym hr0 (φ tpZ)
  set t : ℝ := repSym hr0 (φ tpTu)
  have hx_ge : -(r / 2) ≤ x := repSym_ge hr0 (φ tpX)
  have hy_ge : -(r / 2) ≤ y := repSym_ge hr0 (φ tpY)
  have hy_lt : y < r / 2 := repSym_lt hr0 (φ tpY)
  have hz_lt : z < r / 2 := repSym_lt hr0 (φ tpZ)
  -- Helper to extract distance bounds from TPlus edges
  have hpos_dist : ∀ (a b : Fin 9) (h : TPlus.ground.Adj a b),
      TPlus.edgeSign h = 1 →
      |repSym hr0 (φ a) - repSym hr0 (φ b)| ≤ ℓ ∨
        r - ℓ ≤ |repSym hr0 (φ a) - repSym hr0 (φ b)| := by
    intro a b h hs
    have hd := coloring_pos_dist hφ h hs
    rw [dist_eq_min_abs_repSym hr0] at hd
    exact (min_le_iff.mp hd).imp id (fun h ↦ by linarith)
  have hneg_dist : ∀ (a b : Fin 9) (h : TPlus.ground.Adj a b),
      TPlus.edgeSign h = -1 → 1 ≤ |repSym hr0 (φ a) - repSym hr0 (φ b)| := by
    intro a b h hs
    have hd := coloring_neg_dist hφ h hs
    rw [dist_eq_min_abs_repSym hr0] at hd
    exact (le_min_iff.mp hd).1
  -- Bounds on v, w ∈ [-δ, δ]
  have hv_abs : |v| ≤ δ := by
    have h1 : TPlus.edgeSign (by decide : TPlus.ground.Adj tpU tpV) = 1 := by
      rw [TPlus_edgeSign]; decide
    rw [isLongEdge_of_pos_iff _ _ _ _ h1, hu0, dist_zero_eq_abs_repSym hr0] at hluv
    exact hluv
  have hw_abs : |w| ≤ δ := by
    have h1 : TPlus.edgeSign (by decide : TPlus.ground.Adj tpU tpW) = 1 := by
      rw [TPlus_edgeSign]; decide
    rw [isLongEdge_of_pos_iff _ _ _ _ h1, hu0, dist_zero_eq_abs_repSym hr0] at hluw
    exact hluw
  have hv1 : -δ ≤ v := (abs_le.mp hv_abs).1
  have hv2 : v ≤ δ := (abs_le.mp hv_abs).2
  have hw1 : -δ ≤ w := (abs_le.mp hw_abs).1
  have hw2 : w ≤ δ := (abs_le.mp hw_abs).2
  -- w - ℓ ≤ x ≤ v - 1 from edges wx (+) and vx (-)
  have hwx : w - ℓ ≤ x := by
    have h := hpos_dist tpW tpX (by decide) (by rw [TPlus_edgeSign]; decide)
    rcases h with hle | hge
    · linarith [(abs_le.mp hle).2]
    · have habs : |w - x| < r - ℓ := abs_lt.mpr ⟨by linarith, by linarith⟩
      linarith
  have hvx : x ≤ v - 1 := by
    have h := hneg_dist tpV tpX (by decide) (by rw [TPlus_edgeSign]; decide)
    rcases le_abs.mp h with h1 | h2
    · linarith
    · linarith [abs_of_nonneg (by linarith : 0 ≤ v - x)]
  -- Show y > 0 (since y = 0 violates uy, and y < 0 violates xy)
  have huy : 1 ≤ |y| := by
    have h := hneg_dist tpU tpY (by decide) (by rw [TPlus_edgeSign]; decide)
    simpa only [hu0, repSym_zero hr0, zero_sub, abs_neg] using h
  have hy_pos : 0 < y := by
    by_contra hy_le
    push Not at hy_le
    have hy_neg1 : y ≤ -1 := by
      rw [abs_of_nonpos hy_le] at huy; linarith
    have hvy : v - ℓ ≤ y := by
      have h := hpos_dist tpV tpY (by decide) (by rw [TPlus_edgeSign]; decide)
      rcases h with hle | hge
      · linarith [(abs_le.mp hle).2]
      · have habs : |v - y| < r - ℓ := abs_lt.mpr ⟨by linarith, by linarith⟩
        linarith
    have hxy := hneg_dist tpX tpY (by decide) (by rw [TPlus_edgeSign]; decide)
    have hxy_lt : |x - y| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
    linarith
  -- Show z > 0 (since z = 0 violates wz, and z < 0 violates xz)
  have huz : |z| ≤ ℓ := by
    have hd := coloring_pos_dist hφ (by decide : TPlus.ground.Adj tpU tpZ)
      (by rw [TPlus_edgeSign]; decide)
    rw [hu0, dist_zero_eq_abs_repSym hr0] at hd
    exact hd
  have hwz := hneg_dist tpW tpZ (by decide) (by rw [TPlus_edgeSign]; decide)
  have hz_pos : 0 < z := by
    by_contra hz_le
    push Not at hz_le
    have hz1 : -ℓ ≤ z := (abs_le.mp huz).1
    have hz2 : z ≤ w - 1 := by
      rcases le_or_gt 0 (w - z) with h0 | h0
      · rw [abs_of_nonneg h0] at hwz; linarith
      · rw [abs_of_neg h0] at hwz; linarith
    have hxz := hneg_dist tpX tpZ (by decide) (by rw [TPlus_edgeSign]; decide)
    have hxz_lt : |x - z| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
    linarith
  -- Bounds on y, z > 0
  have hy_ge1 : 1 ≤ y := by rwa [abs_of_pos hy_pos] at huy
  have hy_le : y ≤ v + ℓ := by
    have h := hpos_dist tpV tpY (by decide) (by rw [TPlus_edgeSign]; decide)
    rcases h with hle | hge
    · linarith [(abs_le.mp hle).1]
    · have habs : |v - y| < r - ℓ := abs_lt.mpr ⟨by linarith, by linarith⟩
      linarith
  have hy_lt2 : y < 2 := by linarith
  have hz_le : z ≤ ℓ := (abs_le.mp huz).2
  have hz_ge : w + 1 ≤ z := by
    rcases le_or_gt 0 (z - w) with h0 | h0
    · rw [abs_sub_comm, abs_of_nonneg h0] at hwz; linarith
    · rw [abs_sub_comm, abs_of_neg h0] at hwz; linarith
  -- Negative edge yz forces y ≥ z + 1
  have hyz : z + 1 ≤ y := by
    have h := hneg_dist tpY tpZ (by decide) (by rw [TPlus_edgeSign]; decide)
    rcases le_or_gt 0 (y - z) with h0 | h0
    · rw [abs_of_nonneg h0] at h; linarith
    · rw [abs_of_neg h0] at h; linarith
  -- Positive edges u-t_u and y-t_u restrict t to [y - ℓ, ℓ]
  have hut : |t| ≤ ℓ := by
    have hd := coloring_pos_dist hφ (by decide : TPlus.ground.Adj tpU tpTu)
      (by rw [TPlus_edgeSign]; decide)
    rw [hu0, dist_zero_eq_abs_repSym hr0] at hd
    exact hd
  have ht1 : -ℓ ≤ t := (abs_le.mp hut).1
  have ht2 : t ≤ ℓ := (abs_le.mp hut).2
  have hyt : y - ℓ ≤ t := by
    have h := hpos_dist tpY tpTu (by decide) (by rw [TPlus_edgeSign]; decide)
    rcases h with hle | hge
    · linarith [(abs_le.mp hle).2]
    · have habs : |y - t| < r - ℓ := abs_lt.mpr ⟨by linarith, by linarith⟩
      linarith
  -- Contradict negative edge z-t_u
  have hzt := hneg_dist tpZ tpTu (by decide) (by rw [TPlus_edgeSign]; decide)
  have hzt_lt : |z - t| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  linarith

private lemma TPlus_not_uv_uw {r : ℝ} {φ : Fin 9 → AddCircle r}
    (hφ : IsCircularColoring TPlus r φ) (hr4 : 4 ≤ r) (hr5 : r < 5) :
    ¬ (IsLongEdge TPlus r φ (by decide : TPlus.ground.Adj tpU tpV) ∧
       IsLongEdge TPlus r φ (by decide : TPlus.ground.Adj tpU tpW)) := by
  rintro ⟨hluv, hluw⟩
  have hr0 : 0 < r := by linarith
  let ψ : Fin 9 → AddCircle r := fun p ↦ φ p + (-φ tpU)
  have hψ : IsCircularColoring TPlus r ψ := hφ.add_const (-φ tpU)
  have hu0 : ψ tpU = 0 := by simp [ψ]
  have hdist_eq : ∀ a b, dist (ψ a) (ψ b) = dist (φ a) (φ b) := fun a b ↦ by
    simp only [ψ, dist_eq_norm, add_sub_add_right_eq_sub]
  have hluv' : IsLongEdge TPlus r ψ (by decide : TPlus.ground.Adj tpU tpV) := by
    simpa only [isLongEdge_def, isShortEdge_def, hdist_eq] using hluv
  have hluw' : IsLongEdge TPlus r ψ (by decide : TPlus.ground.Adj tpU tpW) := by
    simpa only [isLongEdge_def, isShortEdge_def, hdist_eq] using hluw
  rcases lt_trichotomy (repSym hr0 (ψ tpX)) 0 with hxlt | hxeq | hxgt
  · exact TPlus_not_uv_uw_of_normalized hψ hr4 hr5 hu0 hxlt hluv' hluw'
  · -- repSym hr0 (ψ tpX) = 0 implies ψ tpX = 0, contradicting vx (-) and uv long
    have hx0 : ψ tpX = 0 := by rw [← coe_repSym hr0 (ψ tpX), hxeq]; rfl
    have hv_abs : dist (0 : AddCircle r) (ψ tpV) ≤ r / 2 - 2 := by
      have h1 : TPlus.edgeSign (by decide : TPlus.ground.Adj tpU tpV) = 1 := by
        rw [TPlus_edgeSign]; decide
      rw [isLongEdge_of_pos_iff _ _ _ _ h1, hu0] at hluv'
      exact hluv'
    have hvx : 1 ≤ dist (ψ tpV) (ψ tpX) :=
      coloring_neg_dist hψ (by decide : TPlus.ground.Adj tpV tpX) (by rw [TPlus_edgeSign]; decide)
    rw [hx0, dist_comm] at hvx
    linarith
  · -- Reflect ψ ↦ -ψ
    have hψ_neg : IsCircularColoring TPlus r (fun p ↦ -ψ p) := hψ.neg
    have hu0' : -ψ tpU = 0 := by rw [hu0, neg_zero]
    have hxlt' : repSym hr0 (-ψ tpX) < 0 := by rw [repSym_neg_of_pos hr0 hxgt]; linarith
    have hluv'' : IsLongEdge TPlus r (fun p ↦ -ψ p) (by decide : TPlus.ground.Adj tpU tpV) :=
      (isLongEdge_neg_iff _).mpr hluv'
    have hluw'' : IsLongEdge TPlus r (fun p ↦ -ψ p) (by decide : TPlus.ground.Adj tpU tpW) :=
      (isLongEdge_neg_iff _).mpr hluw'
    exact TPlus_not_uv_uw_of_normalized hψ_neg hr4 hr5 hu0' hxlt' hluv'' hluw''

/-- **Lemma 2.1(ii)**: In every circular $r$-coloring of $T^+$ with $4 \le r < 5$, at most one
of the three outer boundary edges `tpU~tpV`, `tpV~tpW`, `tpW~tpU` is long. -/
theorem TPlus_at_most_one_long_boundary {r : ℝ} {φ : Fin 9 → AddCircle r}
    (hφ : IsCircularColoring TPlus r φ) (hr4 : 4 ≤ r) (hr5 : r < 5)
    (h_uv : TPlus.ground.Adj tpU tpV)
    (h_vw : TPlus.ground.Adj tpV tpW)
    (h_wu : TPlus.ground.Adj tpW tpU) :
    ¬ (IsLongEdge TPlus r φ h_uv ∧ IsLongEdge TPlus r φ h_vw) ∧
    ¬ (IsLongEdge TPlus r φ h_vw ∧ IsLongEdge TPlus r φ h_wu) ∧
    ¬ (IsLongEdge TPlus r φ h_wu ∧ IsLongEdge TPlus r φ h_uv) := by
  have h1 : ¬ (IsLongEdge TPlus r φ h_wu ∧ IsLongEdge TPlus r φ h_uv) := by
    rintro ⟨hlwu, hluv⟩
    exact TPlus_not_uv_uw hφ hr4 hr5 ⟨hluv, (isLongEdge_symm h_wu).mpr hlwu⟩
  have hφ1 : IsCircularColoring TPlus r (φ ∘ tpRot) :=
    hφ.comp tpRot (fun _ _ h ↦ tpRot_adj h) (fun _ _ h ↦ tpRot_edgeSign h)
  have h2 : ¬ (IsLongEdge TPlus r φ h_uv ∧ IsLongEdge TPlus r φ h_vw) := by
    rintro ⟨hluv, hlvw⟩
    have ha : IsLongEdge TPlus r (φ ∘ tpRot) (by decide : TPlus.ground.Adj tpU tpV) :=
      (isLongEdge_comp tpRot _ h_vw (tpRot_edgeSign _)).mpr hlvw
    have hb : IsLongEdge TPlus r (φ ∘ tpRot) (by decide : TPlus.ground.Adj tpU tpW) :=
      (isLongEdge_comp tpRot _ h_uv.symm (tpRot_edgeSign _)).mpr
        ((isLongEdge_symm h_uv).mpr hluv)
    exact TPlus_not_uv_uw hφ1 hr4 hr5 ⟨ha, hb⟩
  have hφ2 : IsCircularColoring TPlus r ((φ ∘ tpRot) ∘ tpRot) :=
    hφ1.comp tpRot (fun _ _ h ↦ tpRot_adj h) (fun _ _ h ↦ tpRot_edgeSign h)
  have h3 : ¬ (IsLongEdge TPlus r φ h_vw ∧ IsLongEdge TPlus r φ h_wu) := by
    rintro ⟨hlvw, hlwu⟩
    have ha :
        IsLongEdge TPlus r ((φ ∘ tpRot) ∘ tpRot) (by decide : TPlus.ground.Adj tpU tpV) := by
      have e1 := isLongEdge_comp (φ := φ ∘ tpRot) tpRot (by decide : TPlus.ground.Adj tpU tpV)
        (by decide : TPlus.ground.Adj tpV tpW) (tpRot_edgeSign _)
      have e2 := isLongEdge_comp (φ := φ) tpRot (by decide : TPlus.ground.Adj tpV tpW)
        h_wu (tpRot_edgeSign _)
      exact e1.mpr (e2.mpr hlwu)
    have hb :
        IsLongEdge TPlus r ((φ ∘ tpRot) ∘ tpRot) (by decide : TPlus.ground.Adj tpU tpW) := by
      have e1 := isLongEdge_comp (φ := φ ∘ tpRot) tpRot (by decide : TPlus.ground.Adj tpU tpW)
        (by decide : TPlus.ground.Adj tpV tpU) (tpRot_edgeSign _)
      have e2 := isLongEdge_comp (φ := φ) tpRot (by decide : TPlus.ground.Adj tpV tpU)
        h_vw.symm (tpRot_edgeSign _)
      exact e1.mpr (e2.mpr ((isLongEdge_symm h_vw).mpr hlvw))
    exact TPlus_not_uv_uw hφ2 hr4 hr5 ⟨ha, hb⟩
  exact ⟨h2, h3, h1⟩

/-- Lemma 2.1(ii) for any vertex switching `TPlus.switchBy η` of $T^+$. -/
theorem TPlus_switchBy_at_most_one_long_boundary {r : ℝ} {φ : Fin 9 → AddCircle r}
    (η : Fin 9 → ℤˣ) (hφ : IsCircularColoring (TPlus.switchBy η) r φ)
    (hr4 : 4 ≤ r) (hr5 : r < 5)
    (h_uv : (TPlus.switchBy η).ground.Adj tpU tpV)
    (h_vw : (TPlus.switchBy η).ground.Adj tpV tpW)
    (h_wu : (TPlus.switchBy η).ground.Adj tpW tpU) :
    ¬ (IsLongEdge (TPlus.switchBy η) r φ h_uv ∧ IsLongEdge (TPlus.switchBy η) r φ h_vw) ∧
    ¬ (IsLongEdge (TPlus.switchBy η) r φ h_vw ∧ IsLongEdge (TPlus.switchBy η) r φ h_wu) ∧
    ¬ (IsLongEdge (TPlus.switchBy η) r φ h_wu ∧ IsLongEdge (TPlus.switchBy η) r φ h_uv) := by
  have hr0 : 0 < r := by linarith
  let φ' : Fin 9 → AddCircle r := fun x ↦ switchColor r (η x) (φ x)
  have hφ' : IsCircularColoring TPlus r φ' := by
    have h := hφ.switchBy η
    rwa [SimpleGraph.SignedGraph.switchBy_self_eq] at h
  have h_uv0 : TPlus.ground.Adj tpU tpV := by
    rwa [SimpleGraph.SignedGraph.ground_switchBy] at h_uv
  have h_vw0 : TPlus.ground.Adj tpV tpW := by
    rwa [SimpleGraph.SignedGraph.ground_switchBy] at h_vw
  have h_wu0 : TPlus.ground.Adj tpW tpU := by
    rwa [SimpleGraph.SignedGraph.ground_switchBy] at h_wu
  have hbase := TPlus_at_most_one_long_boundary hφ' hr4 hr5 h_uv0 h_vw0 h_wu0
  have hsw_inv : ∀ x, switchColor r (η x) (φ' x) = φ x := fun x ↦ switchColor_self r (η x) (φ x)
  have e_uv : IsLongEdge (TPlus.switchBy η) r φ h_uv ↔ IsLongEdge TPlus r φ' h_uv0 := by
    have h1 := isLongEdge_switchBy_iff (S := TPlus) hr0 φ' η h_uv0
    simpa only [hsw_inv] using h1
  have e_vw : IsLongEdge (TPlus.switchBy η) r φ h_vw ↔ IsLongEdge TPlus r φ' h_vw0 := by
    have h1 := isLongEdge_switchBy_iff (S := TPlus) hr0 φ' η h_vw0
    simpa only [hsw_inv] using h1
  have e_wu : IsLongEdge (TPlus.switchBy η) r φ h_wu ↔ IsLongEdge TPlus r φ' h_wu0 := by
    have h1 := isLongEdge_switchBy_iff (S := TPlus) hr0 φ' η h_wu0
    simpa only [hsw_inv] using h1
  simpa only [e_uv, e_vw, e_wu] using hbase

/-- Lemma 2.1(ii) specialized to `TPlusSwitched = TPlus.switchBy tpSwitchU` (the filling used for
regions $P$ and $Q$ in $\widehat{H}$). -/
theorem TPlusSwitched_at_most_one_long_boundary {r : ℝ} {φ : Fin 9 → AddCircle r}
    (hφ : IsCircularColoring TPlusSwitched r φ) (hr4 : 4 ≤ r) (hr5 : r < 5)
    (h_uv : TPlusSwitched.ground.Adj tpU tpV)
    (h_vw : TPlusSwitched.ground.Adj tpV tpW)
    (h_wu : TPlusSwitched.ground.Adj tpW tpU) :
    ¬ (IsLongEdge TPlusSwitched r φ h_uv ∧ IsLongEdge TPlusSwitched r φ h_vw) ∧
    ¬ (IsLongEdge TPlusSwitched r φ h_vw ∧ IsLongEdge TPlusSwitched r φ h_wu) ∧
    ¬ (IsLongEdge TPlusSwitched r φ h_wu ∧ IsLongEdge TPlusSwitched r φ h_uv) := by
  revert hφ h_uv h_vw h_wu
  rw [TPlusSwitched_def]
  intro hφ h_uv h_vw h_wu
  exact TPlus_switchBy_at_most_one_long_boundary tpSwitchU hφ hr4 hr5 h_uv h_vw h_wu

end TPlusFilling

/-! ### 3. Claim 1(i): Adjacent Negative Triangles Sharing a Short Edge -/

section Claim1Part1

/-- If `a, b, c : AddCircle r` are pairwise at distance at least $1$ and the counterclockwise arc
from `a` to `b` has length `< 2`, then `tripleOrder hr a b c = .ccw`. -/
private lemma tripleOrder_eq_ccw_of_ccwArcLen_lt_two {r : ℝ} (hr : 0 < r)
    {a b c : AddCircle r} (hbc : 1 ≤ dist b c) (hca : 1 ≤ dist c a)
    (hlt : ccwArcLen hr a b < 2) : tripleOrder hr a b c = .ccw := by
  rw [tripleOrder_def]
  have hlt_ac : ccwArcLen hr a b < ccwArcLen hr a c := by
    by_contra hle
    push Not at hle
    have hsplit := ccwArcLen_split_of_le hr hle
    have h1 : 1 ≤ ccwArcLen hr a c := by
      rw [dist_comm] at hca; exact hca.trans (dist_le_ccwArcLen hr a c)
    have h2 : 1 ≤ ccwArcLen hr c b := by
      rw [dist_comm] at hbc; exact hbc.trans (dist_le_ccwArcLen hr c b)
    linarith
  simp [hlt_ac]

/-- If `a, b, c : AddCircle r` are pairwise at distance at least $1$ and the counterclockwise arc
from `b` to `a` has length `< 2`, then `tripleOrder hr a b c = .cw`. -/
private lemma tripleOrder_eq_cw_of_ccwArcLen_rev_lt_two {r : ℝ} (hr : 0 < r)
    {a b c : AddCircle r} (hab : 1 ≤ dist a b) (hbc : 1 ≤ dist b c) (hca : 1 ≤ dist c a)
    (hlt : ccwArcLen hr b a < 2) : tripleOrder hr a b c = .cw := by
  have h1 : tripleOrder hr b a c = .ccw :=
    tripleOrder_eq_ccw_of_ccwArcLen_lt_two hr (by rwa [dist_comm]) (by rwa [dist_comm]) hlt
  have hne_ab : a ≠ b := fun h ↦ by rw [h, dist_self] at hab; linarith
  have hne_bc : b ≠ c := fun h ↦ by rw [h, dist_self] at hbc; linarith
  have hne_ca : c ≠ a := fun h ↦ by rw [h, dist_self] at hca; linarith
  have hswap := tripleOrder_swap hr hne_ab hne_bc hne_ca
  rw [h1] at hswap
  cases ho : tripleOrder hr a b c
  · rw [ho, CircularOrder.flip_ccw] at hswap; exact absurd hswap (by decide)
  · rfl

/-- **Claim 1(i)**: Two negative triangles `(u, v, a)` and `(v, u, b)` sharing a short edge
`u ~ v` in a circular $r$-coloring have opposite circular orders. -/
theorem claim1_adjacent_short_opposite_order {V : Type*} {S : SimpleGraph.SignedGraph V} {r : ℝ}
    {φ : V → AddCircle r} (hφ : IsCircularColoring S r φ)
    {u v a b : V}
    (huv : S.ground.Adj u v)
    (hva : S.ground.Adj v a) (hau : S.ground.Adj a u)
    (hub : S.ground.Adj u b) (hbv : S.ground.Adj b v)
    (hneg₁ : S.edgeSign huv * S.edgeSign hva * S.edgeSign hau = -1)
    (hneg₂ : S.edgeSign huv.symm * S.edgeSign hub * S.edgeSign hbv = -1)
    (hshort : IsShortEdge S r φ huv) :
    triOrder S (hφ.pos) φ huv hau ≠
      triOrder S (hφ.pos) φ huv.symm hbv := by
  have hr0 : 0 < r := hφ.pos
  set A : AddCircle r := φ u
  set B : AddCircle r := switchColor r (-S.edgeSign huv) (φ v)
  set C₁ : AddCircle r := switchColor r (-S.edgeSign hau) (φ a)
  set C₂ : AddCircle r := switchColor r (S.edgeSign huv * S.edgeSign hbv) (φ b)
  obtain ⟨dAB, dBC₁, dC₁A⟩ := negTriangle_switched_dist_ge_one hφ huv hva hau hneg₁
  change 1 ≤ dist A B at dAB
  change 1 ≤ dist B C₁ at dBC₁
  change 1 ≤ dist C₁ A at dC₁A
  -- Express triOrder of (v, u, b) in terms of B, A, C₂
  have hs1 : (-S.edgeSign huv) * S.edgeSign huv.symm * (1 : ℤˣ) = -1 := by
    rw [S.edgeSign_symm huv, mul_one, neg_mul, Int.units_mul_self]
  have hs2 : (S.edgeSign huv * S.edgeSign hbv) * S.edgeSign hbv * (-S.edgeSign huv) = -1 := by
    rcases Int.units_eq_one_or (S.edgeSign huv) with h1 | h1 <;>
      rcases Int.units_eq_one_or (S.edgeSign hbv) with h2 | h2 <;> simp [h1, h2]
  have ho₁ : triOrder S hr0 φ huv hau = tripleOrder hr0 A B C₁ := triOrder_def S hr0 φ huv hau
  have ho₂ : triOrder S hr0 φ huv.symm hbv = tripleOrder hr0 B A C₂ := by
    rw [triOrder_eq_tripleOrder_of_switch S hr0 φ huv.symm hbv hs1 hs2, switchColor_one]
  -- Pairwise distances ≥ 1 for (B, A, C₂)
  obtain ⟨_, dAC₂', dC₂B'⟩ := negTriangle_switched_dist_ge_one hφ huv.symm hub hbv hneg₂
  have hsw_iso : ∀ (η : ℤˣ) (x y : AddCircle r),
      dist (switchColor r η x) (switchColor r η y) = dist x y := by
    intro η x y
    rw [dist_switchColor hr0, Int.units_mul_self]; simp
  have dAC₂ : 1 ≤ dist A C₂ := by
    have h1 :
        switchColor r (-S.edgeSign huv) (switchColor r (-S.edgeSign huv.symm) (φ u)) = A := by
      rw [S.edgeSign_symm huv, switchColor_self]
    have h2 : switchColor r (-S.edgeSign huv) (switchColor r (-S.edgeSign hbv) (φ b)) = C₂ := by
      rw [← switchColor_mul, neg_mul_neg]
    rw [← h1, ← h2, hsw_iso]
    exact dAC₂'
  have dC₂B : 1 ≤ dist C₂ B := by
    have h2 : switchColor r (-S.edgeSign huv) (switchColor r (-S.edgeSign hbv) (φ b)) = C₂ := by
      rw [← switchColor_mul, neg_mul_neg]
    rw [← h2, hsw_iso]
    exact dC₂B'
  -- Shortness of uv gives dist A B < 2
  have hAB_lt : dist A B < 2 := by
    rcases Int.units_eq_one_or (S.edgeSign huv) with hs | hs
    · have hp := (isShortEdge_of_pos_iff S r φ huv hs).mp hshort
      have hB : B = AddCircle.antipode r (φ v) := by simp [B, hs]
      rw [hB, AddCircle.dist_antipode_right hr0]
      linarith
    · have hn := (isShortEdge_of_neg_iff S r φ huv hs).mp hshort
      have hB : B = φ v := by simp [B, hs]
      rwa [hB]
  have hne_AB : A ≠ B := fun h ↦ by rw [h, dist_self] at dAB; linarith
  have hsum : ccwArcLen hr0 A B + ccwArcLen hr0 B A = r := ccwArcLen_add_symm hr0 hne_AB
  rw [dist_eq_min_ccwArcLen hr0 A B, min_lt_iff] at hAB_lt
  rw [ho₁, ho₂]
  rcases hAB_lt with h1 | h2
  · have t1 : tripleOrder hr0 A B C₁ = .ccw :=
      tripleOrder_eq_ccw_of_ccwArcLen_lt_two hr0 dBC₁ dC₁A h1
    have t2 : tripleOrder hr0 B A C₂ = .cw :=
      tripleOrder_eq_cw_of_ccwArcLen_rev_lt_two hr0 (by rwa [dist_comm]) dAC₂ dC₂B h1
    rw [t1, t2]; decide
  · have hBA : ccwArcLen hr0 B A < 2 := by linarith
    have t1 : tripleOrder hr0 A B C₁ = .cw :=
      tripleOrder_eq_cw_of_ccwArcLen_rev_lt_two hr0 dAB dBC₁ dC₁A hBA
    have t2 : tripleOrder hr0 B A C₂ = .ccw :=
      tripleOrder_eq_ccw_of_ccwArcLen_lt_two hr0 dAC₂ dC₂B hBA
    rw [t1, t2]; decide

/-- Contrapositive of Claim 1(i): if two negative triangles `(u, v, a)` and `(v, u, b)` sharing
an edge `u ~ v` have the same circular order, then `u ~ v` is long. -/
theorem claim1_same_order_implies_long {V : Type*} {S : SimpleGraph.SignedGraph V} {r : ℝ}
    {φ : V → AddCircle r} (hφ : IsCircularColoring S r φ)
    {u v a b : V}
    (huv : S.ground.Adj u v)
    (hva : S.ground.Adj v a) (hau : S.ground.Adj a u)
    (hub : S.ground.Adj u b) (hbv : S.ground.Adj b v)
    (hneg₁ : S.edgeSign huv * S.edgeSign hva * S.edgeSign hau = -1)
    (hneg₂ : S.edgeSign huv.symm * S.edgeSign hub * S.edgeSign hbv = -1)
    (heq : triOrder S (hφ.pos) φ huv hau =
      triOrder S (hφ.pos) φ huv.symm hbv) :
    IsLongEdge S r φ huv := by
  rw [isLongEdge_def]
  intro hshort
  exact claim1_adjacent_short_opposite_order hφ huv hva hau hub hbv hneg₁ hneg₂ hshort heq

end Claim1Part1

/-! ### 4. Claim 1(ii) and 1(iii): Exterior Negative Triangles around $T^+$ -/

section Claim1Part2

/-- Combined conclusion of Claim 1(ii) and Claim 1(iii) for three exterior negative triangles
with circular orders `o₁, o₂, o₃` across boundary edges `h₁, h₂, h₃`. -/
private def Claim1Result {V : Type*} (S : SimpleGraph.SignedGraph V) (r : ℝ)
    (φ : V → AddCircle r) {u₁ v₁ u₂ v₂ u₃ v₃ : V}
    (h₁ : S.ground.Adj u₁ v₁) (h₂ : S.ground.Adj u₂ v₂) (h₃ : S.ground.Adj u₃ v₃)
    (o₁ o₂ o₃ : CircularOrder) : Prop :=
  ¬ (o₁ = o₂ ∧ o₂ = o₃) ∧
  (IsLongEdge S r φ h₁ → o₂ ≠ o₃) ∧
  (IsLongEdge S r φ h₂ → o₁ ≠ o₃) ∧
  (IsLongEdge S r φ h₃ → o₁ ≠ o₂)

/-- For a short positive edge `x ~ y` with `ccwArcLen hr (φ x) (φ y) ≤ r / 2 - 1`:
an exterior negative triangle `(x, y, z)` traversing `x → y` (earlier to later) has clockwise
order `.cw`, while `(y, x, z)` traversing `y → x` (later to earlier) has counterclockwise order
`.ccw`. -/
private lemma short_pos_edge_exterior_orders {V : Type*} {S : SimpleGraph.SignedGraph V} {r : ℝ}
    {φ : V → AddCircle r} (hφ : IsCircularColoring S r φ) (hr4 : 4 ≤ r)
    {x y : V} (hxy : S.ground.Adj x y) (hpos : S.edgeSign hxy = 1)
    (hshort : IsShortEdge S r φ hxy)
    (harc : ccwArcLen (hφ.pos) (φ x) (φ y) ≤ r / 2 - 1) :
    (∀ {z : V} (hyz : S.ground.Adj y z) (hzx : S.ground.Adj z x),
      S.edgeSign hxy * S.edgeSign hyz * S.edgeSign hzx = -1 →
      triOrder S (hφ.pos) φ hxy hzx = .cw) ∧
    (∀ {z : V} (hxz : S.ground.Adj x z) (hzy : S.ground.Adj z y),
      S.edgeSign hxy.symm * S.edgeSign hxz * S.edgeSign hzy = -1 →
      triOrder S (hφ.pos) φ hxy.symm hzy = .ccw) := by
  have hr0 : 0 < r := hφ.pos
  set d := ccwArcLen hr0 (φ x) (φ y)
  have hd_gt : r / 2 - 2 < d := by
    have hs := (isShortEdge_of_pos_iff S r φ hxy hpos).mp hshort
    rw [dist_eq_min_ccwArcLen hr0] at hs
    exact lt_of_lt_of_le hs (min_le_left _ _)
  have hd_nonneg : 0 ≤ d := ccwArcLen_nonneg hr0 (φ x) (φ y)
  -- Arc length from antipode (φ y) to φ x is r / 2 - d < 2
  have harc_rev : ccwArcLen hr0 (AddCircle.antipode r (φ y)) (φ x) = r / 2 - d := by
    have hcoe : ((r / 2 - d : ℝ) : AddCircle r) = φ x - AddCircle.antipode r (φ y) := by
      rw [AddCircle.coe_sub, AddCircle.antipode_def, coe_ccwArcLen]
      have hhalf := AddCircle.neg_half_period_coe r
      calc
        ((r / 2 : ℝ) : AddCircle r) - (φ y - φ x)
            = φ x - φ y + ((r / 2 : ℝ) : AddCircle r) := by abel
        _ = φ x - φ y + -((r / 2 : ℝ) : AddCircle r) := by rw [hhalf]
        _ = φ x - (φ y + ((r / 2 : ℝ) : AddCircle r)) := by abel
    rw [ccwArcLen_def, ← hcoe]
    exact AddCircle.repIco_coe_of_mem hr0 (by linarith) (by linarith)
  have harc_fwd : ccwArcLen hr0 (φ y) (AddCircle.antipode r (φ x)) = r / 2 - d := by
    have hcoe : ((r / 2 - d : ℝ) : AddCircle r) = AddCircle.antipode r (φ x) - φ y := by
      rw [AddCircle.coe_sub, AddCircle.antipode_def, coe_ccwArcLen]
      abel
    rw [ccwArcLen_def, ← hcoe]
    exact AddCircle.repIco_coe_of_mem hr0 (by linarith) (by linarith)
  constructor
  · intro z hyz hzx hneg
    obtain ⟨d1, d2, d3⟩ := negTriangle_switched_dist_ge_one hφ hxy hyz hzx hneg
    rw [triOrder_def, hpos, switchColor_neg_one]
    simp only [hpos, switchColor_neg_one] at d1 d2 d3
    exact tripleOrder_eq_cw_of_ccwArcLen_rev_lt_two hr0 d1 d2 d3 (by linarith)
  · intro z hxz hzy hneg
    obtain ⟨_, d2, d3⟩ := negTriangle_switched_dist_ge_one hφ hxy.symm hxz hzy hneg
    have hpos' : S.edgeSign hxy.symm = 1 := by rw [S.edgeSign_symm hxy, hpos]
    rw [triOrder_def, hpos', switchColor_neg_one]
    simp only [hpos', switchColor_neg_one] at d2 d3
    exact tripleOrder_eq_ccw_of_ccwArcLen_lt_two hr0 d2 d3 (by linarith)

/-- Core of Claim 1(ii)–(iii) when the all-positive boundary `(u, v, w)` is ordered
`φ u ≤ φ v ≤ φ w` along a counterclockwise arc of length at most `r / 2 - 1`. -/
private lemma claim1_posTri_of_ccw_arc {V : Type*} {S : SimpleGraph.SignedGraph V} {r : ℝ}
    {φ : V → AddCircle r} (hφ : IsCircularColoring S r φ) (hr4 : 4 ≤ r)
    {u v w a₁ a₂ a₃ : V}
    (hvu : S.ground.Adj v u) (huw : S.ground.Adj u w) (hwv : S.ground.Adj w v)
    (hp_vu : S.edgeSign hvu = 1) (hp_uw : S.edgeSign huw = 1) (hp_wv : S.edgeSign hwv = 1)
    (hno_long : ¬ (IsLongEdge S r φ hvu ∧ IsLongEdge S r φ hwv) ∧
                ¬ (IsLongEdge S r φ hwv ∧ IsLongEdge S r φ huw) ∧
                ¬ (IsLongEdge S r φ huw ∧ IsLongEdge S r φ hvu))
    (hua₁ : S.ground.Adj u a₁) (ha₁v : S.ground.Adj a₁ v)
    (hneg₁ : S.edgeSign hvu * S.edgeSign hua₁ * S.edgeSign ha₁v = -1)
    (hwa₂ : S.ground.Adj w a₂) (ha₂u : S.ground.Adj a₂ u)
    (hneg₂ : S.edgeSign huw * S.edgeSign hwa₂ * S.edgeSign ha₂u = -1)
    (hva₃ : S.ground.Adj v a₃) (ha₃w : S.ground.Adj a₃ w)
    (hneg₃ : S.edgeSign hwv * S.edgeSign hva₃ * S.edgeSign ha₃w = -1)
    (hsum : ccwArcLen (hφ.pos) (φ u) (φ v) +
        ccwArcLen (hφ.pos) (φ v) (φ w) =
        ccwArcLen (hφ.pos) (φ u) (φ w))
    (hle : ccwArcLen (hφ.pos) (φ u) (φ w) ≤ r / 2 - 1) :
    Claim1Result S r φ hvu huw hwv
      (triOrder S (hφ.pos) φ hvu ha₁v)
      (triOrder S (hφ.pos) φ huw ha₂u)
      (triOrder S (hφ.pos) φ hwv ha₃w) := by
  have hr0 : 0 < r := hφ.pos
  have h1_nn : 0 ≤ ccwArcLen hr0 (φ u) (φ v) := ccwArcLen_nonneg hr0 _ _
  have h2_nn : 0 ≤ ccwArcLen hr0 (φ v) (φ w) := ccwArcLen_nonneg hr0 _ _
  have h1_le : ccwArcLen hr0 (φ u) (φ v) ≤ r / 2 - 1 := by linarith
  have h2_le : ccwArcLen hr0 (φ v) (φ w) ≤ r / 2 - 1 := by linarith
  have hd_uv : dist (φ u) (φ v) = ccwArcLen hr0 (φ u) (φ v) := by
    rw [dist_eq_min_ccwArcLen hr0]; exact min_eq_left (by linarith)
  have hd_uw : dist (φ u) (φ w) = ccwArcLen hr0 (φ u) (φ w) := by
    rw [dist_eq_min_ccwArcLen hr0]; exact min_eq_left (by linarith)
  -- uw cannot be long (else all three boundary edges would be long)
  have huw_short : IsShortEdge S r φ huw := by
    by_contra huw_nshort
    have huw_long : IsLongEdge S r φ huw := (isLongEdge_def S r φ huw).mpr huw_nshort
    have hduw : dist (φ u) (φ w) ≤ r / 2 - 2 :=
      (isLongEdge_of_pos_iff S r φ huw hp_uw).mp huw_long
    have hvu_long : IsLongEdge S r φ hvu := by
      rw [isLongEdge_of_pos_iff S r φ hvu hp_vu, dist_comm, hd_uv]
      linarith
    exact hno_long.2.2 ⟨huw_long, hvu_long⟩
  have ho₂ : triOrder S hr0 φ huw ha₂u = .cw :=
    (short_pos_edge_exterior_orders hφ hr4 huw hp_uw huw_short hle).1 hwa₂ ha₂u hneg₂
  have ho₁_of_short : IsShortEdge S r φ hvu → triOrder S hr0 φ hvu ha₁v = .ccw := by
    intro hs
    have hpos_uv : S.edgeSign hvu.symm = 1 := by rw [S.edgeSign_symm hvu, hp_vu]
    have hs' : IsShortEdge S r φ hvu.symm := (isShortEdge_symm hvu).mpr hs
    have hneg₁' : S.edgeSign hvu.symm.symm * S.edgeSign hua₁ * S.edgeSign ha₁v = -1 := hneg₁
    exact (short_pos_edge_exterior_orders hφ hr4 hvu.symm hpos_uv hs' h1_le).2 hua₁ ha₁v hneg₁'
  have ho₃_of_short : IsShortEdge S r φ hwv → triOrder S hr0 φ hwv ha₃w = .ccw := by
    intro hs
    have hpos_vw : S.edgeSign hwv.symm = 1 := by rw [S.edgeSign_symm hwv, hp_wv]
    have hs' : IsShortEdge S r φ hwv.symm := (isShortEdge_symm hwv).mpr hs
    have hneg₃' : S.edgeSign hwv.symm.symm * S.edgeSign hva₃ * S.edgeSign ha₃w = -1 := hneg₃
    exact (short_pos_edge_exterior_orders hφ hr4 hwv.symm hpos_vw hs' h2_le).2 hva₃ ha₃w hneg₃'
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨h12, h23⟩
    by_cases hs1 : IsShortEdge S r φ hvu
    · have := ho₁_of_short hs1; rw [this, ho₂] at h12; exact absurd h12 (by decide)
    · have hl1 : IsLongEdge S r φ hvu := (isLongEdge_def S r φ hvu).mpr hs1
      have hs3 : IsShortEdge S r φ hwv := by
        by_contra hns3
        exact hno_long.1 ⟨hl1, (isLongEdge_def S r φ hwv).mpr hns3⟩
      have := ho₃_of_short hs3; rw [ho₂, this] at h23; exact absurd h23 (by decide)
  · intro hl1
    have hs3 : IsShortEdge S r φ hwv := by
      by_contra hns3; exact hno_long.1 ⟨hl1, (isLongEdge_def S r φ hwv).mpr hns3⟩
    rw [ho₂, ho₃_of_short hs3]; decide
  · intro hl2; exact absurd huw_short ((isLongEdge_def S r φ huw).mp hl2)
  · intro hl3
    have hs1 : IsShortEdge S r φ hvu := by
      by_contra hns1; exact hno_long.1 ⟨(isLongEdge_def S r φ hvu).mpr hns1, hl3⟩
    rw [ho₁_of_short hs1, ho₂]; decide

/-- Three points on `AddCircle r` ($4 \le r < 5$) with all pairwise distances at most `r / 2 - 1`
lie in an arc of length at most `r / 2 - 1` in one of the 6 permutations. -/
private lemma three_points_on_short_arc {r : ℝ} (hr4 : 4 ≤ r) (hr5 : r < 5)
    (a b c : AddCircle r)
    (hab : dist a b ≤ r / 2 - 1) (hbc : dist b c ≤ r / 2 - 1) (hca : dist c a ≤ r / 2 - 1) :
    let hr0 : 0 < r := by linarith
    let P (x y z : AddCircle r) :=
      ccwArcLen hr0 x y + ccwArcLen hr0 y z = ccwArcLen hr0 x z ∧ ccwArcLen hr0 x z ≤ r / 2 - 1
    P a b c ∨ P b c a ∨ P c a b ∨ P a c b ∨ P c b a ∨ P b a c := by
  have hr0 : 0 < r := by linarith
  set xb := ccwArcLen hr0 a b
  set xc := ccwArcLen hr0 a c
  have hxb0 : 0 ≤ xb := ccwArcLen_nonneg hr0 a b
  have hxc0 : 0 ≤ xc := ccwArcLen_nonneg hr0 a c
  have hxb_lt : xb < r := ccwArcLen_lt hr0 a b
  have hxc_lt : xc < r := ccwArcLen_lt hr0 a c
  have hxb_cases : xb ≤ r / 2 - 1 ∨ r / 2 + 1 ≤ xb := by
    rw [dist_eq_min_ccwArcLen hr0, min_le_iff] at hab
    rcases hab with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  have hxc_cases : xc ≤ r / 2 - 1 ∨ r / 2 + 1 ≤ xc := by
    rw [dist_comm, dist_eq_min_ccwArcLen hr0, min_le_iff] at hca
    rcases hca with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  rcases hxb_cases with hxb1 | hxb2 <;> rcases hxc_cases with hxc1 | hxc2
  · rcases le_total xb xc with hle | hle
    · left
      exact ⟨by rw [ccwArcLen_split_of_le hr0 hle]; ring, hxc1⟩
    · right; right; right; left
      exact ⟨by rw [ccwArcLen_split_of_le hr0 hle]; ring, hxb1⟩
  · -- c ≤ a ≤ b (cyclic)
    have hca_eq : ccwArcLen hr0 c a = r - xc := by
      have hne : c ≠ a := fun h ↦ by
        have hz : xc = 0 := by dsimp [xc]; rw [h, ccwArcLen_self]
        linarith
      linarith [ccwArcLen_add_symm hr0 hne]
    have hcb_eq : ccwArcLen hr0 c b = (r - xc) + xb := by
      have hcoe : (((r - xc) + xb : ℝ) : AddCircle r) = b - c := by
        rw [AddCircle.coe_add, AddCircle.coe_sub, AddCircle.coe_period, zero_sub,
          coe_ccwArcLen, coe_ccwArcLen]
        abel
      rw [ccwArcLen_def, ← hcoe]
      exact AddCircle.repIco_coe_of_mem hr0 (by linarith) (by linarith)
    have hcb_le : ccwArcLen hr0 c b ≤ r / 2 - 1 := by
      rw [dist_comm, dist_eq_min_ccwArcLen hr0, hcb_eq, min_le_iff] at hbc
      rcases hbc with h | h
      · linarith
      · linarith
    right; right; left
    exact ⟨by linarith, hcb_le⟩
  · -- b ≤ a ≤ c (anti-cyclic)
    have hba_eq : ccwArcLen hr0 b a = r - xb := by
      have hne : b ≠ a := fun h ↦ by
        have hz : xb = 0 := by dsimp [xb]; rw [h, ccwArcLen_self]
        linarith
      linarith [ccwArcLen_add_symm hr0 hne]
    have hbc_eq : ccwArcLen hr0 b c = (r - xb) + xc := by
      have hcoe : (((r - xb) + xc : ℝ) : AddCircle r) = c - b := by
        rw [AddCircle.coe_add, AddCircle.coe_sub, AddCircle.coe_period, zero_sub,
          coe_ccwArcLen, coe_ccwArcLen]
        abel
      rw [ccwArcLen_def, ← hcoe]
      exact AddCircle.repIco_coe_of_mem hr0 (by linarith) (by linarith)
    have hbc_le : ccwArcLen hr0 b c ≤ r / 2 - 1 := by
      rw [dist_eq_min_ccwArcLen hr0, hbc_eq, min_le_iff] at hbc
      rcases hbc with h | h
      · linarith
      · linarith
    right; right; right; right; right
    exact ⟨by linarith, hbc_le⟩
  · rcases le_total xb xc with hle | hle
    · -- b ≤ c ≤ a (cyclic)
      have hba_eq : ccwArcLen hr0 b a = r - xb := by
        have hne : b ≠ a := fun h ↦ by
          have hz : xb = 0 := by dsimp [xb]; rw [h, ccwArcLen_self]
          linarith
        linarith [ccwArcLen_add_symm hr0 hne]
      have hca_eq : ccwArcLen hr0 c a = r - xc := by
        have hne : c ≠ a := fun h ↦ by
          have hz : xc = 0 := by dsimp [xc]; rw [h, ccwArcLen_self]
          linarith
        linarith [ccwArcLen_add_symm hr0 hne]
      have hbc_eq : ccwArcLen hr0 b c = xc - xb := ccwArcLen_split_of_le hr0 hle
      right; left
      exact ⟨by linarith, by linarith⟩
    · -- c ≤ b ≤ a (anti-cyclic)
      have hba_eq : ccwArcLen hr0 b a = r - xb := by
        have hne : b ≠ a := fun h ↦ by
          have hz : xb = 0 := by dsimp [xb]; rw [h, ccwArcLen_self]
          linarith
        linarith [ccwArcLen_add_symm hr0 hne]
      have hca_eq : ccwArcLen hr0 c a = r - xc := by
        have hne : c ≠ a := fun h ↦ by
          have hz : xc = 0 := by dsimp [xc]; rw [h, ccwArcLen_self]
          linarith
        linarith [ccwArcLen_add_symm hr0 hne]
      have hcb_eq : ccwArcLen hr0 c b = xb - xc := ccwArcLen_split_of_le hr0 hle
      right; right; right; right; left
      exact ⟨by linarith, by linarith⟩

/-- Combined Claim 1(ii)–(iii) for any all-positive triangle `(u, v, w)` with at most one long
edge and three exterior negative triangles across `v → u`, `u → w`, `w → v`. -/
private lemma claim1_posTri_all {V : Type*} {S : SimpleGraph.SignedGraph V} {r : ℝ}
    {φ : V → AddCircle r} (hφ : IsCircularColoring S r φ) (hr4 : 4 ≤ r) (hr5 : r < 5)
    {u v w a₁ a₂ a₃ : V}
    (hvu : S.ground.Adj v u) (huw : S.ground.Adj u w) (hwv : S.ground.Adj w v)
    (hp_vu : S.edgeSign hvu = 1) (hp_uw : S.edgeSign huw = 1) (hp_wv : S.edgeSign hwv = 1)
    (hno_long : ¬ (IsLongEdge S r φ hvu ∧ IsLongEdge S r φ hwv) ∧
                ¬ (IsLongEdge S r φ hwv ∧ IsLongEdge S r φ huw) ∧
                ¬ (IsLongEdge S r φ huw ∧ IsLongEdge S r φ hvu))
    (hua₁ : S.ground.Adj u a₁) (ha₁v : S.ground.Adj a₁ v)
    (hneg₁ : S.edgeSign hvu * S.edgeSign hua₁ * S.edgeSign ha₁v = -1)
    (hwa₂ : S.ground.Adj w a₂) (ha₂u : S.ground.Adj a₂ u)
    (hneg₂ : S.edgeSign huw * S.edgeSign hwa₂ * S.edgeSign ha₂u = -1)
    (hva₃ : S.ground.Adj v a₃) (ha₃w : S.ground.Adj a₃ w)
    (hneg₃ : S.edgeSign hwv * S.edgeSign hva₃ * S.edgeSign ha₃w = -1) :
    Claim1Result S r φ hvu huw hwv
      (triOrder S (hφ.pos) φ hvu ha₁v)
      (triOrder S (hφ.pos) φ huw ha₂u)
      (triOrder S (hφ.pos) φ hwv ha₃w) := by
  have hr0 : 0 < r := hφ.pos
  have duv : dist (φ u) (φ v) ≤ r / 2 - 1 := by
    rw [dist_comm]; exact coloring_pos_dist hφ hvu hp_vu
  have dvw : dist (φ v) (φ w) ≤ r / 2 - 1 := by
    rw [dist_comm]; exact coloring_pos_dist hφ hwv hp_wv
  have dwu : dist (φ w) (φ u) ≤ r / 2 - 1 := by
    rw [dist_comm]; exact coloring_pos_dist hφ huw hp_uw
  -- Helper for reflecting φ ↦ -φ to reduce anti-cyclic cases to cyclic cases
  have reflect_goal :
      Claim1Result S r (fun x ↦ -φ x) hvu huw hwv
        (triOrder S hr0 (fun x ↦ -φ x) hvu ha₁v)
        (triOrder S hr0 (fun x ↦ -φ x) huw ha₂u)
        (triOrder S hr0 (fun x ↦ -φ x) hwv ha₃w) →
      Claim1Result S r φ hvu huw hwv
        (triOrder S hr0 φ hvu ha₁v)
        (triOrder S hr0 φ huw ha₂u)
        (triOrder S hr0 φ hwv ha₃w) := by
    unfold Claim1Result
    rw [triOrder_neg hφ hvu hua₁ ha₁v hneg₁,
      triOrder_neg hφ huw hwa₂ ha₂u hneg₂,
      triOrder_neg hφ hwv hva₃ ha₃w hneg₃,
      isLongEdge_neg_iff hvu, isLongEdge_neg_iff huw, isLongEdge_neg_iff hwv]
    rintro ⟨hnot, h1, h2, h3⟩
    refine ⟨fun ⟨e1, e2⟩ ↦ hnot ⟨congrArg CircularOrder.flip e1, congrArg CircularOrder.flip e2⟩,
      fun hl heq ↦ h1 hl (congrArg CircularOrder.flip heq),
      fun hl heq ↦ h2 hl (congrArg CircularOrder.flip heq),
      fun hl heq ↦ h3 hl (congrArg CircularOrder.flip heq)⟩
  have hno_neg :
      ¬ (IsLongEdge S r (fun x ↦ -φ x) hvu ∧ IsLongEdge S r (fun x ↦ -φ x) hwv) ∧
      ¬ (IsLongEdge S r (fun x ↦ -φ x) hwv ∧ IsLongEdge S r (fun x ↦ -φ x) huw) ∧
      ¬ (IsLongEdge S r (fun x ↦ -φ x) huw ∧ IsLongEdge S r (fun x ↦ -φ x) hvu) := by
    simpa only [isLongEdge_neg_iff] using hno_long
  rcases three_points_on_short_arc hr4 hr5 (φ u) (φ v) (φ w) duv dvw dwu with
    ⟨hsum, hle⟩ | ⟨hsum, hle⟩ | ⟨hsum, hle⟩ | ⟨hsum, hle⟩ | ⟨hsum, hle⟩ | ⟨hsum, hle⟩
  · -- (u, v, w)
    exact claim1_posTri_of_ccw_arc hφ hr4 hvu huw hwv hp_vu hp_uw hp_wv hno_long
      hua₁ ha₁v hneg₁ hwa₂ ha₂u hneg₂ hva₃ ha₃w hneg₃ hsum hle
  · -- (v, w, u): shift (hvu, huw, hwv) ↦ (hwv, hvu, huw)
    have hno' : ¬ (IsLongEdge S r φ hwv ∧ IsLongEdge S r φ huw) ∧
        ¬ (IsLongEdge S r φ huw ∧ IsLongEdge S r φ hvu) ∧
        ¬ (IsLongEdge S r φ hvu ∧ IsLongEdge S r φ hwv) :=
      ⟨hno_long.2.1, hno_long.2.2, hno_long.1⟩
    have h := claim1_posTri_of_ccw_arc hφ hr4 hwv hvu huw hp_wv hp_vu hp_uw hno'
      hva₃ ha₃w hneg₃ hua₁ ha₁v hneg₁ hwa₂ ha₂u hneg₂ hsum hle
    exact ⟨fun ⟨e1, e2⟩ ↦ h.1 ⟨e2.symm.trans e1.symm, e1⟩,
      fun hl ↦ (h.2.2.1 hl).symm, fun hl ↦ (h.2.2.2 hl).symm, h.2.1⟩
  · -- (w, u, v): shift (hvu, huw, hwv) ↦ (huw, hwv, hvu)
    have hno' : ¬ (IsLongEdge S r φ huw ∧ IsLongEdge S r φ hvu) ∧
        ¬ (IsLongEdge S r φ hvu ∧ IsLongEdge S r φ hwv) ∧
        ¬ (IsLongEdge S r φ hwv ∧ IsLongEdge S r φ huw) :=
      ⟨hno_long.2.2, hno_long.1, hno_long.2.1⟩
    have h := claim1_posTri_of_ccw_arc hφ hr4 huw hwv hvu hp_uw hp_wv hp_vu hno'
      hwa₂ ha₂u hneg₂ hva₃ ha₃w hneg₃ hua₁ ha₁v hneg₁ hsum hle
    exact ⟨fun ⟨e1, e2⟩ ↦ h.1 ⟨e2, e2.symm.trans e1.symm⟩,
      h.2.2.2, fun hl ↦ (h.2.1 hl).symm, fun hl ↦ (h.2.2.1 hl).symm⟩
  · -- (u, w, v) ↦ under -φ, (v, w, u)
    apply reflect_goal
    have hsum' : ccwArcLen hr0 (-φ v) (-φ w) + ccwArcLen hr0 (-φ w) (-φ u) =
        ccwArcLen hr0 (-φ v) (-φ u) := by
      simp only [ccwArcLen_neg]; linarith
    have hle' : ccwArcLen hr0 (-φ v) (-φ u) ≤ r / 2 - 1 := by
      simp only [ccwArcLen_neg]; exact hle
    have hno' : ¬ (IsLongEdge S r (fun x ↦ -φ x) hwv ∧ IsLongEdge S r (fun x ↦ -φ x) huw) ∧
        ¬ (IsLongEdge S r (fun x ↦ -φ x) huw ∧ IsLongEdge S r (fun x ↦ -φ x) hvu) ∧
        ¬ (IsLongEdge S r (fun x ↦ -φ x) hvu ∧ IsLongEdge S r (fun x ↦ -φ x) hwv) :=
      ⟨hno_neg.2.1, hno_neg.2.2, hno_neg.1⟩
    have h := claim1_posTri_of_ccw_arc hφ.neg hr4 hwv hvu huw hp_wv hp_vu hp_uw hno'
      hva₃ ha₃w hneg₃ hua₁ ha₁v hneg₁ hwa₂ ha₂u hneg₂ hsum' hle'
    exact ⟨fun ⟨e1, e2⟩ ↦ h.1 ⟨e2.symm.trans e1.symm, e1⟩,
      fun hl ↦ (h.2.2.1 hl).symm, fun hl ↦ (h.2.2.2 hl).symm, h.2.1⟩
  · -- (w, v, u) ↦ under -φ, (u, v, w)
    apply reflect_goal
    have hsum' : ccwArcLen hr0 (-φ u) (-φ v) + ccwArcLen hr0 (-φ v) (-φ w) =
        ccwArcLen hr0 (-φ u) (-φ w) := by
      simp only [ccwArcLen_neg]; linarith
    have hle' : ccwArcLen hr0 (-φ u) (-φ w) ≤ r / 2 - 1 := by
      simp only [ccwArcLen_neg]; exact hle
    exact claim1_posTri_of_ccw_arc hφ.neg hr4 hvu huw hwv hp_vu hp_uw hp_wv hno_neg
      hua₁ ha₁v hneg₁ hwa₂ ha₂u hneg₂ hva₃ ha₃w hneg₃ hsum' hle'
  · -- (v, u, w) ↦ under -φ, (w, u, v)
    apply reflect_goal
    have hsum' : ccwArcLen hr0 (-φ w) (-φ u) + ccwArcLen hr0 (-φ u) (-φ v) =
        ccwArcLen hr0 (-φ w) (-φ v) := by
      simp only [ccwArcLen_neg]; linarith
    have hle' : ccwArcLen hr0 (-φ w) (-φ v) ≤ r / 2 - 1 := by
      simp only [ccwArcLen_neg]; exact hle
    have hno' : ¬ (IsLongEdge S r (fun x ↦ -φ x) huw ∧ IsLongEdge S r (fun x ↦ -φ x) hvu) ∧
        ¬ (IsLongEdge S r (fun x ↦ -φ x) hvu ∧ IsLongEdge S r (fun x ↦ -φ x) hwv) ∧
        ¬ (IsLongEdge S r (fun x ↦ -φ x) hwv ∧ IsLongEdge S r (fun x ↦ -φ x) huw) :=
      ⟨hno_neg.2.2, hno_neg.1, hno_neg.2.1⟩
    have h := claim1_posTri_of_ccw_arc hφ.neg hr4 huw hwv hvu hp_uw hp_wv hp_vu hno'
      hwa₂ ha₂u hneg₂ hva₃ ha₃w hneg₃ hua₁ ha₁v hneg₁ hsum' hle'
    exact ⟨fun ⟨e1, e2⟩ ↦ h.1 ⟨e2, e2.symm.trans e1.symm⟩,
      h.2.2.2, fun hl ↦ (h.2.1 hl).symm, fun hl ↦ (h.2.2.1 hl).symm⟩

/-- Combined Claim 1(ii)–(iii) for any signed embedding `f : Fin 9 → V` of `TPlus.switchBy η_tp`
into `S`, with exterior negative triangles `(v, u, a₁)`, `(u, w, a₂)`, `(w, v, a₃)`. -/
private lemma claim1_TPlus_combined {V : Type*} {S : SimpleGraph.SignedGraph V} {r : ℝ}
    {φ : V → AddCircle r} (hφ : IsCircularColoring S r φ) (hr4 : 4 ≤ r) (hr5 : r < 5)
    (η_tp : Fin 9 → ℤˣ) (f : Fin 9 → V)
    (hadj : ∀ ⦃a b : Fin 9⦄, (TPlus.switchBy η_tp).ground.Adj a b → S.ground.Adj (f a) (f b))
    (hsign : ∀ ⦃a b : Fin 9⦄ (h : (TPlus.switchBy η_tp).ground.Adj a b),
      S.edgeSign (hadj h) = (TPlus.switchBy η_tp).edgeSign h)
    {a₁ a₂ a₃ : V}
    (hvu : S.ground.Adj (f tpV) (f tpU))
    (huw : S.ground.Adj (f tpU) (f tpW))
    (hwv : S.ground.Adj (f tpW) (f tpV))
    (hua₁ : S.ground.Adj (f tpU) a₁) (ha₁v : S.ground.Adj a₁ (f tpV))
    (hneg₁ : S.edgeSign hvu * S.edgeSign hua₁ * S.edgeSign ha₁v = -1)
    (hwa₂ : S.ground.Adj (f tpW) a₂) (ha₂u : S.ground.Adj a₂ (f tpU))
    (hneg₂ : S.edgeSign huw * S.edgeSign hwa₂ * S.edgeSign ha₂u = -1)
    (hva₃ : S.ground.Adj (f tpV) a₃) (ha₃w : S.ground.Adj a₃ (f tpW))
    (hneg₃ : S.edgeSign hwv * S.edgeSign hva₃ * S.edgeSign ha₃w = -1) :
    Claim1Result S r φ hvu huw hwv
      (triOrder S (hφ.pos) φ hvu ha₁v)
      (triOrder S (hφ.pos) φ huw ha₂u)
      (triOrder S (hφ.pos) φ hwv ha₃w) := by
  have hr0 : 0 < r := hφ.pos
  -- At most one of the three boundary edges is long (via Lemma 2.1(ii))
  have hφ_tp : IsCircularColoring (TPlus.switchBy η_tp) r (φ ∘ f) := hφ.comp f hadj hsign
  have htp_uv0 : TPlus.ground.Adj tpU tpV := by decide
  have htp_vw0 : TPlus.ground.Adj tpV tpW := by decide
  have htp_wu0 : TPlus.ground.Adj tpW tpU := by decide
  have htp_uv : (TPlus.switchBy η_tp).ground.Adj tpU tpV := by
    rwa [SimpleGraph.SignedGraph.ground_switchBy]
  have htp_vw : (TPlus.switchBy η_tp).ground.Adj tpV tpW := by
    rwa [SimpleGraph.SignedGraph.ground_switchBy]
  have htp_wu : (TPlus.switchBy η_tp).ground.Adj tpW tpU := by
    rwa [SimpleGraph.SignedGraph.ground_switchBy]
  have hno_tp := TPlus_switchBy_at_most_one_long_boundary η_tp hφ_tp hr4 hr5 htp_uv htp_vw htp_wu
  have l_vu : IsLongEdge (TPlus.switchBy η_tp) r (φ ∘ f) htp_uv ↔ IsLongEdge S r φ hvu :=
    (isLongEdge_comp f htp_uv hvu.symm (hsign htp_uv)).trans (isLongEdge_symm hvu)
  have l_wv : IsLongEdge (TPlus.switchBy η_tp) r (φ ∘ f) htp_vw ↔ IsLongEdge S r φ hwv :=
    (isLongEdge_comp f htp_vw hwv.symm (hsign htp_vw)).trans (isLongEdge_symm hwv)
  have l_uw : IsLongEdge (TPlus.switchBy η_tp) r (φ ∘ f) htp_wu ↔ IsLongEdge S r φ huw :=
    (isLongEdge_comp f htp_wu huw.symm (hsign htp_wu)).trans (isLongEdge_symm huw)
  have hno_S : ¬ (IsLongEdge S r φ hvu ∧ IsLongEdge S r φ hwv) ∧
      ¬ (IsLongEdge S r φ hwv ∧ IsLongEdge S r φ huw) ∧
      ¬ (IsLongEdge S r φ huw ∧ IsLongEdge S r φ hvu) := by
    simpa only [l_vu, l_wv, l_uw] using hno_tp
  -- Switch S on {f tpU, f tpV, f tpW} by η_tp to make the boundary all-positive
  let η_S : V → ℤˣ := fun x ↦ by
    classical
    exact if x = f tpU then η_tp tpU
      else if x = f tpV then η_tp tpV
      else if x = f tpW then η_tp tpW else 1
  have hne_uv : f tpU ≠ f tpV := hvu.ne.symm
  have hne_vw : f tpV ≠ f tpW := hwv.ne.symm
  have hne_wu : f tpW ≠ f tpU := huw.ne.symm
  have hηu : η_S (f tpU) = η_tp tpU := by simp [η_S]
  have hηv : η_S (f tpV) = η_tp tpV := by simp [η_S, hne_uv.symm]
  have hηw : η_S (f tpW) = η_tp tpW := by simp [η_S, hne_wu, hne_vw.symm]
  set S' := S.switchBy η_S
  set φ' : V → AddCircle r := fun x ↦ switchColor r (η_S x) (φ x)
  have hφ' : IsCircularColoring S' r φ' := hφ.switchBy η_S
  have hp_vu : S'.edgeSign hvu = 1 := by
    have hs := hsign htp_uv
    have hsw := TPlus.edgeSign_switchBy η_tp htp_uv0
    have h1 : TPlus.edgeSign htp_uv0 = 1 := by rw [TPlus_edgeSign]; decide
    rw [SimpleGraph.SignedGraph.edgeSign_switchBy, hηv, hηu, ← S.edgeSign_symm hvu, hs, hsw, h1]
    rcases Int.units_eq_one_or (η_tp tpU) with h | h <;>
      rcases Int.units_eq_one_or (η_tp tpV) with h' | h' <;> simp [h, h']
  have hp_uw : S'.edgeSign huw = 1 := by
    have hs := hsign htp_wu
    have hsw := TPlus.edgeSign_switchBy η_tp htp_wu0
    have h1 : TPlus.edgeSign htp_wu0 = 1 := by rw [TPlus_edgeSign]; decide
    rw [SimpleGraph.SignedGraph.edgeSign_switchBy, hηu, hηw, ← S.edgeSign_symm huw, hs, hsw, h1]
    rcases Int.units_eq_one_or (η_tp tpU) with h | h <;>
      rcases Int.units_eq_one_or (η_tp tpW) with h' | h' <;> simp [h, h']
  have hp_wv : S'.edgeSign hwv = 1 := by
    have hs := hsign htp_vw
    have hsw := TPlus.edgeSign_switchBy η_tp htp_vw0
    have h1 : TPlus.edgeSign htp_vw0 = 1 := by rw [TPlus_edgeSign]; decide
    rw [SimpleGraph.SignedGraph.edgeSign_switchBy, hηw, hηv, ← S.edgeSign_symm hwv, hs, hsw, h1]
    rcases Int.units_eq_one_or (η_tp tpV) with h | h <;>
      rcases Int.units_eq_one_or (η_tp tpW) with h' | h' <;> simp [h, h']
  have htri_switch : ∀ {x y z : V} (h1 : S.ground.Adj x y) (h2 : S.ground.Adj y z)
      (h3 : S.ground.Adj z x),
      S.edgeSign h1 * S.edgeSign h2 * S.edgeSign h3 = -1 →
      S'.edgeSign h1 * S'.edgeSign h2 * S'.edgeSign h3 = -1 := by
    intro x y z h1 h2 h3 hn
    rw [S.edgeSign_switchBy η_S h1, S.edgeSign_switchBy η_S h2, S.edgeSign_switchBy η_S h3]
    rcases Int.units_eq_one_or (η_S x) with hx | hx <;>
      rcases Int.units_eq_one_or (η_S y) with hy | hy <;>
      rcases Int.units_eq_one_or (η_S z) with hz | hz <;>
      simp [hx, hy, hz, hn]
  have hno_S' : ¬ (IsLongEdge S' r φ' hvu ∧ IsLongEdge S' r φ' hwv) ∧
      ¬ (IsLongEdge S' r φ' hwv ∧ IsLongEdge S' r φ' huw) ∧
      ¬ (IsLongEdge S' r φ' huw ∧ IsLongEdge S' r φ' hvu) := by
    simpa only [S', φ', isLongEdge_switchBy_iff hr0 φ η_S] using hno_S
  have hres := claim1_posTri_all hφ' hr4 hr5 hvu huw hwv hp_vu hp_uw hp_wv hno_S'
    hua₁ ha₁v (htri_switch hvu hua₁ ha₁v hneg₁)
    hwa₂ ha₂u (htri_switch huw hwa₂ ha₂u hneg₂)
    hva₃ ha₃w (htri_switch hwv hva₃ ha₃w hneg₃)
  unfold Claim1Result at hres ⊢
  simpa only [S', φ', triOrder_switchBy, isLongEdge_switchBy_iff hr0 φ η_S] using hres

/-- **Claim 1(ii)**: Around a switched copy of $T^+$ in a circular $r$-coloring ($4 \le r < 5$),
the three exterior negative triangles across `v → u`, `u → w`, `w → v` cannot all have the same
circular order. -/
theorem claim1_TPlus_not_all_same_order {V : Type*} {S : SimpleGraph.SignedGraph V} {r : ℝ}
    {φ : V → AddCircle r} (hφ : IsCircularColoring S r φ) (hr4 : 4 ≤ r) (hr5 : r < 5)
    (η_tp : Fin 9 → ℤˣ) (f : Fin 9 → V)
    (hadj : ∀ ⦃a b : Fin 9⦄, (TPlus.switchBy η_tp).ground.Adj a b → S.ground.Adj (f a) (f b))
    (hsign : ∀ ⦃a b : Fin 9⦄ (h : (TPlus.switchBy η_tp).ground.Adj a b),
      S.edgeSign (hadj h) = (TPlus.switchBy η_tp).edgeSign h)
    {a₁ a₂ a₃ : V}
    (hvu : S.ground.Adj (f tpV) (f tpU))
    (huw : S.ground.Adj (f tpU) (f tpW))
    (hwv : S.ground.Adj (f tpW) (f tpV))
    (hua₁ : S.ground.Adj (f tpU) a₁) (ha₁v : S.ground.Adj a₁ (f tpV))
    (hneg₁ : S.edgeSign hvu * S.edgeSign hua₁ * S.edgeSign ha₁v = -1)
    (hwa₂ : S.ground.Adj (f tpW) a₂) (ha₂u : S.ground.Adj a₂ (f tpU))
    (hneg₂ : S.edgeSign huw * S.edgeSign hwa₂ * S.edgeSign ha₂u = -1)
    (hva₃ : S.ground.Adj (f tpV) a₃) (ha₃w : S.ground.Adj a₃ (f tpW))
    (hneg₃ : S.edgeSign hwv * S.edgeSign hva₃ * S.edgeSign ha₃w = -1) :
    ¬ (triOrder S (hφ.pos) φ hvu ha₁v =
          triOrder S (hφ.pos) φ huw ha₂u ∧
       triOrder S (hφ.pos) φ huw ha₂u =
          triOrder S (hφ.pos) φ hwv ha₃w) :=
  (claim1_TPlus_combined hφ hr4 hr5 η_tp f hadj hsign hvu huw hwv
    hua₁ ha₁v hneg₁ hwa₂ ha₂u hneg₂ hva₃ ha₃w hneg₃).1

/-- **Claim 1(iii)**: Around a switched copy of $T^+$ in a circular $r$-coloring ($4 \le r < 5$),
if one boundary edge is long, the exterior negative triangles across the other two boundary
edges have opposite circular orders. -/
theorem claim1_TPlus_long_implies_opposite {V : Type*} {S : SimpleGraph.SignedGraph V} {r : ℝ}
    {φ : V → AddCircle r} (hφ : IsCircularColoring S r φ) (hr4 : 4 ≤ r) (hr5 : r < 5)
    (η_tp : Fin 9 → ℤˣ) (f : Fin 9 → V)
    (hadj : ∀ ⦃a b : Fin 9⦄, (TPlus.switchBy η_tp).ground.Adj a b → S.ground.Adj (f a) (f b))
    (hsign : ∀ ⦃a b : Fin 9⦄ (h : (TPlus.switchBy η_tp).ground.Adj a b),
      S.edgeSign (hadj h) = (TPlus.switchBy η_tp).edgeSign h)
    {a₁ a₂ a₃ : V}
    (hvu : S.ground.Adj (f tpV) (f tpU))
    (huw : S.ground.Adj (f tpU) (f tpW))
    (hwv : S.ground.Adj (f tpW) (f tpV))
    (hua₁ : S.ground.Adj (f tpU) a₁) (ha₁v : S.ground.Adj a₁ (f tpV))
    (hneg₁ : S.edgeSign hvu * S.edgeSign hua₁ * S.edgeSign ha₁v = -1)
    (hwa₂ : S.ground.Adj (f tpW) a₂) (ha₂u : S.ground.Adj a₂ (f tpU))
    (hneg₂ : S.edgeSign huw * S.edgeSign hwa₂ * S.edgeSign ha₂u = -1)
    (hva₃ : S.ground.Adj (f tpV) a₃) (ha₃w : S.ground.Adj a₃ (f tpW))
    (hneg₃ : S.edgeSign hwv * S.edgeSign hva₃ * S.edgeSign ha₃w = -1) :
    (IsLongEdge S r φ hvu →
      triOrder S (hφ.pos) φ huw ha₂u ≠
        triOrder S (hφ.pos) φ hwv ha₃w) ∧
    (IsLongEdge S r φ huw →
      triOrder S (hφ.pos) φ hvu ha₁v ≠
        triOrder S (hφ.pos) φ hwv ha₃w) ∧
    (IsLongEdge S r φ hwv →
      triOrder S (hφ.pos) φ hvu ha₁v ≠
        triOrder S (hφ.pos) φ huw ha₂u) :=
  (claim1_TPlus_combined hφ hr4 hr5 η_tp f hadj hsign hvu huw hwv
    hua₁ ha₁v hneg₁ hwa₂ ha₂u hneg₂ hva₃ ha₃w hneg₃).2

private lemma neg_tri_rev {V : Type*} {S : SimpleGraph.SignedGraph V} {u v w : V}
    (huv : S.ground.Adj u v) (hvw : S.ground.Adj v w) (hwu : S.ground.Adj w u)
    (hneg : S.edgeSign huv * S.edgeSign hvw * S.edgeSign hwu = -1) :
    S.edgeSign huv.symm * S.edgeSign hwu.symm * S.edgeSign hvw.symm = -1 := by
  rw [S.edgeSign_symm huv, S.edgeSign_symm hwu, S.edgeSign_symm hvw,
    mul_assoc, mul_comm (S.edgeSign hwu), ← mul_assoc]
  exact hneg

/-- Reversed-orientation corollary of Claim 1(ii): exterior negative triangles traversing
`u → v`, `w → u`, `v → w` (as around region $P$ in $\widehat{H}$) cannot all have the same
circular order. -/
theorem claim1_TPlus_not_all_same_order_rev {V : Type*} {S : SimpleGraph.SignedGraph V} {r : ℝ}
    {φ : V → AddCircle r} (hφ : IsCircularColoring S r φ) (hr4 : 4 ≤ r) (hr5 : r < 5)
    (η_tp : Fin 9 → ℤˣ) (f : Fin 9 → V)
    (hadj : ∀ ⦃a b : Fin 9⦄, (TPlus.switchBy η_tp).ground.Adj a b → S.ground.Adj (f a) (f b))
    (hsign : ∀ ⦃a b : Fin 9⦄ (h : (TPlus.switchBy η_tp).ground.Adj a b),
      S.edgeSign (hadj h) = (TPlus.switchBy η_tp).edgeSign h)
    {a₁ a₂ a₃ : V}
    (huv : S.ground.Adj (f tpU) (f tpV))
    (hwu : S.ground.Adj (f tpW) (f tpU))
    (hvw : S.ground.Adj (f tpV) (f tpW))
    (hva₁ : S.ground.Adj (f tpV) a₁) (ha₁u : S.ground.Adj a₁ (f tpU))
    (hneg₁ : S.edgeSign huv * S.edgeSign hva₁ * S.edgeSign ha₁u = -1)
    (hua₂ : S.ground.Adj (f tpU) a₂) (ha₂w : S.ground.Adj a₂ (f tpW))
    (hneg₂ : S.edgeSign hwu * S.edgeSign hua₂ * S.edgeSign ha₂w = -1)
    (hwa₃ : S.ground.Adj (f tpW) a₃) (ha₃v : S.ground.Adj a₃ (f tpV))
    (hneg₃ : S.edgeSign hvw * S.edgeSign hwa₃ * S.edgeSign ha₃v = -1) :
    ¬ (triOrder S (hφ.pos) φ huv ha₁u =
          triOrder S (hφ.pos) φ hwu ha₂w ∧
       triOrder S (hφ.pos) φ hwu ha₂w =
          triOrder S (hφ.pos) φ hvw ha₃v) := by
  have h := claim1_TPlus_not_all_same_order hφ hr4 hr5 η_tp f hadj hsign
    huv.symm hwu.symm hvw.symm
    ha₁u.symm hva₁.symm (neg_tri_rev huv hva₁ ha₁u hneg₁)
    ha₂w.symm hua₂.symm (neg_tri_rev hwu hua₂ ha₂w hneg₂)
    ha₃v.symm hwa₃.symm (neg_tri_rev hvw hwa₃ ha₃v hneg₃)
  rw [triOrder_swap hφ huv hva₁ ha₁u hneg₁,
    triOrder_swap hφ hwu hua₂ ha₂w hneg₂,
    triOrder_swap hφ hvw hwa₃ ha₃v hneg₃] at h
  rintro ⟨e1, e2⟩
  exact h ⟨congrArg CircularOrder.flip e1, congrArg CircularOrder.flip e2⟩

/-- Reversed-orientation corollary of Claim 1(iii): for exterior negative triangles traversing
`u → v`, `w → u`, `v → w` (as around region $P$ in $\widehat{H}$), if one boundary edge is long,
the exterior negative triangles across the other two boundary edges have opposite circular
orders. -/
theorem claim1_TPlus_long_implies_opposite_rev {V : Type*} {S : SimpleGraph.SignedGraph V} {r : ℝ}
    {φ : V → AddCircle r} (hφ : IsCircularColoring S r φ) (hr4 : 4 ≤ r) (hr5 : r < 5)
    (η_tp : Fin 9 → ℤˣ) (f : Fin 9 → V)
    (hadj : ∀ ⦃a b : Fin 9⦄, (TPlus.switchBy η_tp).ground.Adj a b → S.ground.Adj (f a) (f b))
    (hsign : ∀ ⦃a b : Fin 9⦄ (h : (TPlus.switchBy η_tp).ground.Adj a b),
      S.edgeSign (hadj h) = (TPlus.switchBy η_tp).edgeSign h)
    {a₁ a₂ a₃ : V}
    (huv : S.ground.Adj (f tpU) (f tpV))
    (hwu : S.ground.Adj (f tpW) (f tpU))
    (hvw : S.ground.Adj (f tpV) (f tpW))
    (hva₁ : S.ground.Adj (f tpV) a₁) (ha₁u : S.ground.Adj a₁ (f tpU))
    (hneg₁ : S.edgeSign huv * S.edgeSign hva₁ * S.edgeSign ha₁u = -1)
    (hua₂ : S.ground.Adj (f tpU) a₂) (ha₂w : S.ground.Adj a₂ (f tpW))
    (hneg₂ : S.edgeSign hwu * S.edgeSign hua₂ * S.edgeSign ha₂w = -1)
    (hwa₃ : S.ground.Adj (f tpW) a₃) (ha₃v : S.ground.Adj a₃ (f tpV))
    (hneg₃ : S.edgeSign hvw * S.edgeSign hwa₃ * S.edgeSign ha₃v = -1) :
    (IsLongEdge S r φ huv →
      triOrder S (hφ.pos) φ hwu ha₂w ≠
        triOrder S (hφ.pos) φ hvw ha₃v) ∧
    (IsLongEdge S r φ hwu →
      triOrder S (hφ.pos) φ huv ha₁u ≠
        triOrder S (hφ.pos) φ hvw ha₃v) ∧
    (IsLongEdge S r φ hvw →
      triOrder S (hφ.pos) φ huv ha₁u ≠
        triOrder S (hφ.pos) φ hwu ha₂w) := by
  have h := claim1_TPlus_long_implies_opposite hφ hr4 hr5 η_tp f hadj hsign
    huv.symm hwu.symm hvw.symm
    ha₁u.symm hva₁.symm (neg_tri_rev huv hva₁ ha₁u hneg₁)
    ha₂w.symm hua₂.symm (neg_tri_rev hwu hua₂ ha₂w hneg₂)
    ha₃v.symm hwa₃.symm (neg_tri_rev hvw hwa₃ ha₃v hneg₃)
  rw [triOrder_swap hφ huv hva₁ ha₁u hneg₁,
    triOrder_swap hφ hwu hua₂ ha₂w hneg₂,
    triOrder_swap hφ hvw hwa₃ ha₃v hneg₃,
    isLongEdge_symm huv, isLongEdge_symm hwu, isLongEdge_symm hvw] at h
  exact ⟨fun hl heq ↦ h.1 hl (congrArg CircularOrder.flip heq),
    fun hl heq ↦ h.2.1 hl (congrArg CircularOrder.flip heq),
    fun hl heq ↦ h.2.2 hl (congrArg CircularOrder.flip heq)⟩

end Claim1Part2

end Papers.arxiv_2610_34118
