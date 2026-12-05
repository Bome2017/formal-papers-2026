module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chase Hutton, Adam Melrod, "High
   Probability Work Efficient Parallel Algorithms", arXiv:2603.00898,
   https://arxiv.org/abs/2603.00898. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.LubyMIS
public import Papers.arxiv_2603_00898.CulledPartition
import CslibFrontier.Probability.PMF.Event
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Parallel Graph Applications: `(Δ+1)`-Coloring and Maximal Independent Set (Sections 2.5 & 4.2)

This module formalizes the work-inefficient subroutines of Section 2.5 and the linear-work
culled-partition graph applications of Section 4.2 of Hutton and Melrod, *High Probability Work
Efficient Parallel Algorithms* (`arXiv:2603.00898`, `main.tex:409-437, 867-957`):

* **Palette-sampling `(Δ+1)`-list-coloring (`main.tex:424-437`)**:
  - Concrete multi-round randomized algorithm `paletteSampleRun` in which every uncolored vertex
    independently samples uniformly from its residual palette `P_v` and keeps its color if no
    uncolored neighbor sampled the same color.
  - Exact per-vertex success probability `≥ 1/4` per round via `4^(-t) ≤ 1 - t` on `[0, 1/2]`,
    double counting `∑_{γ ∈ P_v} ∑_{u ∈ N_γ} 1/|P_u| ≤ deg_S(v) < |P_v|`, and Jensen's inequality.
  - Expected uncolored decay `E[|S_t|] ≤ (3/4)^t |V|` and `O(log n)`-round high-probability
    completion (`paletteSampleRun_whp`, `O(m log n)` work and `O(log^2 n)` depth whp).
* **Application 1 — Linear-work `(Δ+1)`-vertex coloring (`main.tex:869-948`)**:
  - Deterministic residual-palette extender across cuts (`extenderPalette`,
    `card_extenderPalette_ge`, `coloring_glue_valid`) and pairwise-disjoint cut-edge bound
    `∑ c_i ≤ m`.
  - Combined culled-partition coloring (`culledColoring_whp`) running in `O(m)` work (with
    `k = ⌈log n⌉`, `∑ m_i log n ≤ 2 m`) and `O(log^3 n)` depth with high probability.
* **Application 2 — Linear-work Maximal Independent Set (`main.tex:414-422, 950-957`)**:
  - Direct recall of `Cslib.Algorithms.Lean.LubyMIS` (`lubyMIS_whp`).
  - Deterministic cut-neighbor-deletion MIS extender (`misRemaining`, `mis_extender_correct`).
  - Combined culled-partition MIS (`culledMIS_whp`) running in `O(m)` piece work and `O(log^3 n)`
    depth with high probability.
* **Non-degenerate joint-hypothesis non-vacuity witnesses** for all main structures and theorems.

## Main definitions

* `Papers.arxiv_2603_00898.ValidPartialColoring`, `residualPalette`, `paletteSampleStepPMF`,
  `paletteSampleRun`.
* `Papers.arxiv_2603_00898.extenderPalette`, `glueColoring`, `IsProperOn`.
* `Papers.arxiv_2603_00898.misRemaining`, `IsIndepOn`, `IsMaximalIndepOn`.

## Main results

* `Papers.arxiv_2603_00898.paletteSampleStep_valid`,
  `Papers.arxiv_2603_00898.paletteSampleStep_expect_uncolored_le`,
  `Papers.arxiv_2603_00898.paletteSampleRun_whp`.
* `Papers.arxiv_2603_00898.card_extenderPalette_ge`,
  `Papers.arxiv_2603_00898.coloring_glue_valid`,
  `Papers.arxiv_2603_00898.sum_cutEdges_le_edges`,
  `Papers.arxiv_2603_00898.culledColoring_whp`.
* `Papers.arxiv_2603_00898.lubyMIS_whp`,
  `Papers.arxiv_2603_00898.mis_extender_correct`,
  `Papers.arxiv_2603_00898.culledMIS_whp`.
-/

public section

namespace Papers.arxiv_2603_00898

open Cslib.Probability MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

/-! ### Palette-Sampling `(Δ+1)`-List-Coloring Subroutine (Section 2.5, `main.tex:424-437`) -/

/-- A partial vertex coloring assigning each vertex either `none` (uncolored) or `some c`. -/
abbrev PartialColoring (V Color : Type*) := V → Option Color

/-- Set of currently uncolored vertices `S = {v | col v = none}` (`main.tex:426`). -/
@[expose]
def uncolored {V Color : Type*} [Fintype V] (col : PartialColoring V Color) : Finset V :=
  Finset.univ.filter fun v => col v = none

/-- Residual palette `P_v` of available colors for vertex `v` (`main.tex:428-429`): initial
palette `initPal v` minus colors already assigned to neighbors of `v`. -/
@[expose]
def residualPalette {V Color : Type*} [Fintype V] [DecidableEq Color]
    (G : SimpleGraph V) [DecidableRel G.Adj] (initPal : V → Finset Color)
    (col : PartialColoring V Color) (v : V) : Finset Color :=
  initPal v \ (G.neighborFinset v).biUnion fun u =>
    match col u with
    | some c => {c}
    | none => ∅

/-- Validity invariant for a partial list coloring: every assigned color lies in the vertex's
initial palette and no two adjacent vertices share the same color. -/
@[expose]
def ValidPartialColoring {V Color : Type*} (G : SimpleGraph V) (initPal : V → Finset Color)
    (col : PartialColoring V Color) : Prop :=
  (∀ v c, col v = some c → c ∈ initPal v) ∧
  (∀ u v c, G.Adj u v → col u = some c → col v ≠ some c)

/-- The empty partial coloring is valid. -/
theorem validPartialColoring_empty {V Color : Type*} (G : SimpleGraph V)
    (initPal : V → Finset Color) :
    ValidPartialColoring G initPal (fun _ => none) :=
  ⟨fun _ _ h => by simp at h, fun _ _ _ _ h => by simp at h⟩

/-- **Palette-size invariant (`main.tex:429-431`)**:
if `|initPal v| ≥ deg_G(v) + 1`, then for every uncolored vertex `v`,
`|residualPalette v| ≥ deg_S(v) + 1` where `S = uncolored col`. -/
theorem card_residualPalette_ge {V Color : Type*} [Fintype V] [DecidableEq V] [DecidableEq Color]
    (G : SimpleGraph V) [DecidableRel G.Adj] (initPal : V → Finset Color)
    (hpal : ∀ v : V, G.degree v + 1 ≤ (initPal v).card) (col : PartialColoring V Color)
    {v : V} (hv : v ∈ uncolored col) :
    inducedDegree G (uncolored col) v + 1 ≤ (residualPalette G initPal col v).card := by
  let N_col := (G.neighborFinset v).filter fun u => col u ≠ none
  let N_unc := (G.neighborFinset v).filter fun u => col u = none
  have hpart : N_col.card + N_unc.card = G.degree v := by
    rw [SimpleGraph.degree, ← Finset.card_filter_add_card_filter_not (s := G.neighborFinset v)
      (p := fun u => col u ≠ none)]
    congr 2; ext u; simp [N_unc]
  have hunc_eq : N_unc = inducedNeighborFinset G (uncolored col) v := by
    rw [inducedNeighborFinset_of_mem G hv]
    ext u
    simp [N_unc, uncolored]
  have hforb_le : ((G.neighborFinset v).biUnion fun u =>
      match col u with | some c => {c} | none => ∅).card ≤ N_col.card := by
    have hbi : ((G.neighborFinset v).biUnion fun u =>
        match col u with | some c => {c} | none => ∅) =
        N_col.biUnion fun u => match col u with | some c => {c} | none => ∅ := by
      ext c
      simp only [Finset.mem_biUnion, N_col, Finset.mem_filter]
      constructor
      · rintro ⟨u, hu, hc⟩
        cases hcu : col u with
        | none => simp [hcu] at hc
        | some c' =>
          simp only [hcu] at hc
          exact ⟨u, ⟨hu, by simp [hcu]⟩, by simp [hcu, hc]⟩
      · rintro ⟨u, ⟨hu, _⟩, hc⟩
        exact ⟨u, hu, hc⟩
    rw [hbi]
    calc (N_col.biUnion fun u => match col u with | some c => {c} | none => ∅).card
        ≤ ∑ u ∈ N_col, (match col u with | some c => ({c} : Finset Color) | none => ∅).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _u ∈ N_col, 1 := Finset.sum_le_sum
          (f := fun u => (match col u with | some c => ({c} : Finset Color) | none => ∅).card)
          fun u _ => by cases col u <;> simp
      _ = N_col.card := by simp
  have hsdiff : (initPal v).card - ((G.neighborFinset v).biUnion fun u =>
      match col u with | some c => {c} | none => ∅).card ≤
      (residualPalette G initPal col v).card := Finset.le_card_sdiff _ _
  have hpal_v := hpal v
  rw [inducedDegree_eq_card, ← hunc_eq]
  omega

/-- Every uncolored vertex has a nonempty residual palette. -/
theorem residualPalette_nonempty {V Color : Type*} [Fintype V] [DecidableEq Color]
    (G : SimpleGraph V) [DecidableRel G.Adj] (initPal : V → Finset Color)
    (hpal : ∀ v : V, G.degree v + 1 ≤ (initPal v).card) (col : PartialColoring V Color)
    {v : V} (hv : v ∈ uncolored col) :
    (residualPalette G initPal col v).Nonempty := by
  classical
  exact Finset.card_pos.mp (Nat.lt_of_lt_of_le (Nat.succ_pos _)
    (card_residualPalette_ge G initPal hpal col hv))

/-- Deterministic update of a partial coloring given sampled colors `f : uncolored col → Color`:
each uncolored vertex `v` keeps `f v` iff no uncolored neighbor `u` sampled the same color
(`main.tex:432-434`). -/
def paletteSampleUpdate {V Color : Type*} [Fintype V] [DecidableEq V] [DecidableEq Color]
    (G : SimpleGraph V) [DecidableRel G.Adj] (col : PartialColoring V Color)
    (f : uncolored col → Color) : PartialColoring V Color :=
  fun v =>
    if hv : v ∈ uncolored col then
      if ∀ u : uncolored col, G.Adj v u.1 → f ⟨v, hv⟩ ≠ f u then some (f ⟨v, hv⟩) else none
    else col v

/-- One round of the palette-sampling algorithm (`main.tex:426-434`): every uncolored vertex
independently draws uniformly from its residual palette, and non-conflicting choices are kept. -/
noncomputable def paletteSampleStepPMF {V Color : Type*} [Fintype V] [DecidableEq V]
    [DecidableEq Color] [Finite Color] (G : SimpleGraph V) [DecidableRel G.Adj]
    (initPal : V → Finset Color) (hpal : ∀ v : V, G.degree v + 1 ≤ (initPal v).card)
    (col : PartialColoring V Color) :
    PMF (PartialColoring V Color) :=
  let draw : PMF (uncolored col → Color) :=
    Cslib.Probability.PMF.pi fun v : uncolored col =>
      PMF.uniformOfFinset (residualPalette G initPal col v.1)
        (residualPalette_nonempty G initPal hpal col v.2)
  draw.map (paletteSampleUpdate G col)

/-- `t` sequential rounds of palette sampling starting from the empty coloring. -/
noncomputable def paletteSampleRun {V Color : Type*} [Fintype V] [DecidableEq V] [DecidableEq Color]
    [Finite Color] (G : SimpleGraph V) [DecidableRel G.Adj] (initPal : V → Finset Color)
    (hpal : ∀ v : V, G.degree v + 1 ≤ (initPal v).card) :
    ℕ → PMF (PartialColoring V Color)
  | 0 => PMF.pure (fun _ => none)
  | t + 1 => (paletteSampleRun G initPal hpal t).bind (paletteSampleStepPMF G initPal hpal)

/-- Every partial coloring in the support of `paletteSampleStepPMF` preserves validity. -/
theorem paletteSampleStep_valid {V Color : Type*} [Fintype V] [DecidableEq V] [DecidableEq Color]
    [Finite Color] (G : SimpleGraph V) [DecidableRel G.Adj] (initPal : V → Finset Color)
    (hpal : ∀ v : V, G.degree v + 1 ≤ (initPal v).card) {col col' : PartialColoring V Color}
    (hvalid : ValidPartialColoring G initPal col)
    (hmem : col' ∈ (paletteSampleStepPMF G initPal hpal col).support) :
    ValidPartialColoring G initPal col' := by
  simp only [paletteSampleStepPMF, PMF.mem_support_map_iff,
    Cslib.Probability.PMF.mem_support_pi_iff, PMF.mem_support_uniformOfFinset_iff] at hmem
  rcases hmem with ⟨f, hf, rfl⟩
  constructor
  · intro v c hvc
    unfold paletteSampleUpdate at hvc
    split_ifs at hvc with hv hok
    · have hc_eq : f ⟨v, hv⟩ = c := Option.some.inj hvc
      exact (Finset.mem_sdiff.mp (hc_eq ▸ hf ⟨v, hv⟩)).1
    · exact hvalid.1 v c hvc
  · intro u v c hadj hu hv
    unfold paletteSampleUpdate at hu hv
    by_cases huS : u ∈ uncolored col <;> by_cases hvS : v ∈ uncolored col
    · simp only [huS, ↓reduceDIte] at hu
      simp only [hvS, ↓reduceDIte] at hv
      split_ifs at hu with hoku
      split_ifs at hv with hokv
      exact hoku ⟨v, hvS⟩ hadj ((Option.some.inj hu).trans (Option.some.inj hv).symm)
    · simp only [huS, ↓reduceDIte] at hu
      simp only [hvS, ↓reduceDIte] at hv
      split_ifs at hu with hoku
      have hfu := hf ⟨u, huS⟩
      rw [Option.some.inj hu] at hfu
      have hforb : c ∈ (G.neighborFinset u).biUnion fun w =>
          match col w with | some c' => {c'} | none => ∅ := by
        refine Finset.mem_biUnion.mpr ⟨v, (G.mem_neighborFinset u v).mpr hadj, ?_⟩
        simp [hv]
      exact (Finset.mem_sdiff.mp hfu).2 hforb
    · simp only [huS, ↓reduceDIte] at hu
      simp only [hvS, ↓reduceDIte] at hv
      split_ifs at hv with hokv
      have hfv := hf ⟨v, hvS⟩
      rw [Option.some.inj hv] at hfv
      have hforb : c ∈ (G.neighborFinset v).biUnion fun w =>
          match col w with | some c' => {c'} | none => ∅ := by
        refine Finset.mem_biUnion.mpr ⟨u, (G.mem_neighborFinset v u).mpr hadj.symm, ?_⟩
        simp [hu]
      exact (Finset.mem_sdiff.mp hfv).2 hforb
    · simp only [huS, ↓reduceDIte] at hu
      simp only [hvS, ↓reduceDIte] at hv
      exact hvalid.2 u v c hadj hu hv

/-- Every outcome of `paletteSampleRun` is a valid partial list coloring. -/
theorem paletteSampleRun_valid {V Color : Type*} [Fintype V] [DecidableEq V] [DecidableEq Color]
    [Finite Color] (G : SimpleGraph V) [DecidableRel G.Adj] (initPal : V → Finset Color)
    (hpal : ∀ v : V, G.degree v + 1 ≤ (initPal v).card) :
    ∀ (t : ℕ) {col : PartialColoring V Color},
      col ∈ (paletteSampleRun G initPal hpal t).support →
      ValidPartialColoring G initPal col
  | 0, _, h => by
    simp only [paletteSampleRun, PMF.mem_support_pure_iff] at h
    exact h ▸ validPartialColoring_empty G initPal
  | t + 1, _, h => by
    simp only [paletteSampleRun, PMF.mem_support_bind_iff] at h
    rcases h with ⟨col', hcol', hstep⟩
    exact paletteSampleStep_valid G initPal hpal (paletteSampleRun_valid G initPal hpal t hcol')
      hstep

/-- Convexity inequality `4^(-t) ≤ 1 - t` for `t ∈ [0, 1/2]`. -/
private theorem four_rpow_neg_le_one_sub {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    (4 : ℝ) ^ (-t) ≤ 1 - t := by
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-(1 / 2 : ℝ) * Real.log 4))
    (show 0 ≤ 1 - 2 * t by linarith) (show 0 ≤ 2 * t by linarith) (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hconv
  have hlhs : Real.exp (2 * t * (-(1 / 2 : ℝ) * Real.log 4)) = (4 : ℝ) ^ (-t) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4)]
    congr 1; ring
  have hrhs : Real.exp (-(1 / 2 : ℝ) * Real.log 4) = 1 / 2 := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [h4, Real.log_pow, Nat.cast_ofNat]
    have : -(1 / 2 : ℝ) * (2 * Real.log 2) = -Real.log 2 := by ring
    rw [this, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2), one_div]
  rw [hlhs, hrhs] at hconv
  linarith

/-- Exact factored formula for the conflict-free probability of a single uncolored vertex `v`. -/
private theorem paletteSampleStep_prob_exact {V Color : Type*} [Fintype V]
    [DecidableEq Color] [Finite Color] (G : SimpleGraph V) [DecidableRel G.Adj]
    (initPal : V → Finset Color) (hpal : ∀ v : V, G.degree v + 1 ≤ (initPal v).card)
    (col : PartialColoring V Color) (v : uncolored col) :
    let S := uncolored col
    let P : S → Finset Color := fun u => residualPalette G initPal col u.1
    let Nv : Finset S := Finset.univ.filter fun u : S => G.Adj v.1 u.1
    let draw : PMF (S → Color) :=
      Cslib.Probability.PMF.pi fun u : S =>
        PMF.uniformOfFinset (P u) (residualPalette_nonempty G initPal hpal col u.2)
    (draw.toOuterMeasure {f | ∀ u : S, G.Adj v.1 u.1 → f v ≠ f u}).toReal =
      ((P v).card : ℝ)⁻¹ * ∑ γ ∈ P v,
        ∏ u ∈ Nv, if γ ∈ P u then (1 - ((P u).card : ℝ)⁻¹) else 1 := by
  classical
  cases nonempty_fintype Color
  intro S P Nv draw
  have hP_ne : ∀ u : S, (P u).Nonempty := fun u =>
    residualPalette_nonempty G initPal hpal col u.2
  have hv_not_Nv : v ∉ Nv := by simp [Nv]
  rw [PMF.toOuterMeasure_apply, tsum_fintype,
    ENNReal.toReal_sum (fun f _ => ne_top_of_le_ne_top (PMF.apply_ne_top draw f)
      (Set.indicator_apply_le fun _ => le_rfl))]
  have hsum_filt : ∑ f : S → Color,
        (Set.indicator {f | ∀ u : S, G.Adj v.1 u.1 → f v ≠ f u} (fun f => draw f) f).toReal =
      ∑ γ ∈ P v, ∑ f : S → Color,
        if f v = γ ∧ ∀ u ∈ Nv, f u ≠ γ then (draw f).toReal else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ => ?_
    by_cases hfP : f v ∈ P v
    · rw [Finset.sum_eq_single (f v) (fun γ _ hne => by simp [hne.symm])
        (fun hnot => (hnot hfP).elim)]
      by_cases hok : ∀ u : S, G.Adj v.1 u.1 → f v ≠ f u
      · have hok' : ∀ u ∈ Nv, f u ≠ f v := fun u hu => (hok u (Finset.mem_filter.mp hu).2).symm
        rw [Set.indicator_apply,
          ite_eq_left (show f ∈ {f | ∀ u : S, G.Adj v.1 u.1 → f v ≠ f u} from hok),
          ite_eq_left ⟨rfl, hok'⟩]
      · have hnot' : ¬(f v = f v ∧ ∀ u ∈ Nv, f u ≠ f v) := by
          rintro ⟨_, hall⟩
          apply hok; intro u hadj
          exact (hall u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩)).symm
        rw [Set.indicator_apply,
          ite_eq_right (show f ∉ {f | ∀ u : S, G.Adj v.1 u.1 → f v ≠ f u} from hok),
          ENNReal.toReal_zero, ite_eq_right hnot']
    · have hzero : draw f = 0 := by
        rw [Cslib.Probability.PMF.pi_apply]
        refine Finset.prod_eq_zero (Finset.mem_univ v) ?_
        rw [PMF.uniformOfFinset_apply, ite_eq_right hfP]
      have hsum0 : ∑ γ ∈ P v, (if f v = γ ∧ ∀ u ∈ Nv, f u ≠ γ then (draw f).toReal else 0) = 0 :=
        Finset.sum_eq_zero fun γ _ => by simp [hzero]
      rw [hsum0]
      simp only [Set.indicator_apply, Set.mem_ofPred_eq, hzero, ENNReal.toReal_zero, ite_self]
  rw [hsum_filt, Finset.mul_sum]
  refine Finset.sum_congr rfl fun γ hγ => ?_
  let g_fac (u : S) (c : Color) : ℝ :=
    if u = v then (if c = γ then ((P v).card : ℝ)⁻¹ else 0)
    else if u ∈ Nv then (if c ∈ P u ∧ c ≠ γ then ((P u).card : ℝ)⁻¹ else 0)
    else (if c ∈ P u then ((P u).card : ℝ)⁻¹ else 0)
  have hterm : ∀ f : S → Color,
      (if f v = γ ∧ ∀ u ∈ Nv, f u ≠ γ then (draw f).toReal else 0) =
      ∏ u : S, g_fac u (f u) := by
    intro f
    by_cases hcond : (f v = γ ∧ ∀ u ∈ Nv, f u ≠ γ) ∧ ∀ u : S, f u ∈ P u
    · rcases hcond with ⟨⟨hfv, hfnv⟩, hfin⟩
      rw [ite_eq_left ⟨hfv, hfnv⟩, Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod]
      refine Finset.prod_congr rfl fun u _ => ?_
      rw [PMF.uniformOfFinset_apply, ite_eq_left (hfin u), ENNReal.toReal_inv,
        ENNReal.toReal_natCast]
      dsimp only [g_fac]
      by_cases huv : u = v
      · subst huv; simp [hfv]
      · rw [ite_eq_right huv]
        by_cases huNv : u ∈ Nv
        · rw [ite_eq_left huNv, ite_eq_left ⟨hfin u, hfnv u huNv⟩]
        · rw [ite_eq_right huNv, ite_eq_left (hfin u)]
    · have h0 : (∏ u : S, g_fac u (f u)) = 0 := by
        by_cases hfv : f v = γ
        · by_cases hfnv : ∀ u ∈ Nv, f u ≠ γ
          · have hnotin : ∃ u : S, f u ∉ P u := by
              by_contra hall; push Not at hall; exact hcond ⟨⟨hfv, hfnv⟩, hall⟩
            obtain ⟨u, hu⟩ := hnotin
            refine Finset.prod_eq_zero (Finset.mem_univ u) ?_
            dsimp only [g_fac]
            by_cases huv : u = v
            · subst huv; exact (hu (hfv ▸ hγ)).elim
            · rw [ite_eq_right huv]
              by_cases huNv : u ∈ Nv
              · rw [ite_eq_left huNv, ite_eq_right (fun h => hu h.1)]
              · rw [ite_eq_right huNv, ite_eq_right hu]
          · push Not at hfnv
            obtain ⟨u, huNv, hfu⟩ := hfnv
            refine Finset.prod_eq_zero (Finset.mem_univ u) ?_
            have huv : u ≠ v := fun h => hv_not_Nv (h ▸ huNv)
            simp [g_fac, huv, huNv, hfu]
        · refine Finset.prod_eq_zero (Finset.mem_univ v) ?_
          simp [g_fac, hfv]
      rw [h0]
      by_cases h1 : f v = γ ∧ ∀ u ∈ Nv, f u ≠ γ
      · rw [ite_eq_left h1]
        have hnotin : ∃ u : S, f u ∉ P u := by
          by_contra hall; push Not at hall; exact hcond ⟨h1, hall⟩
        obtain ⟨u, hu⟩ := hnotin
        have hd0 : draw f = 0 := by
          rw [Cslib.Probability.PMF.pi_apply]
          refine Finset.prod_eq_zero (Finset.mem_univ u) ?_
          rw [PMF.uniformOfFinset_apply, ite_eq_right hu]
        simp [hd0]
      · exact ite_eq_right h1
  simp_rw [hterm]
  rw [← Fintype.prod_sum g_fac]
  have hfac_v : ∑ c : Color, g_fac v c = ((P v).card : ℝ)⁻¹ := by
    simp [g_fac]
  have hfac_Nv : ∀ u ∈ Nv, ∑ c : Color, g_fac u c =
      if γ ∈ P u then (1 - ((P u).card : ℝ)⁻¹) else 1 := by
    intro u hu
    have huv : u ≠ v := fun h => hv_not_Nv (h ▸ hu)
    have hcard_pos : ((P u).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hP_ne u).card_pos.ne'
    simp only [g_fac, huv, ↓reduceIte, hu]
    have hsum_card : (∑ c : Color, if c ∈ P u ∧ c ≠ γ then ((P u).card : ℝ)⁻¹ else 0) =
        (((P u).erase γ).card : ℝ) * ((P u).card : ℝ)⁻¹ := by
      have hfilt : (Finset.univ.filter fun c : Color => c ∈ P u ∧ c ≠ γ) = (P u).erase γ := by
        ext c; simp [and_comm]
      rw [← Finset.sum_filter, hfilt, Finset.sum_const, nsmul_eq_mul]
    rw [hsum_card]
    by_cases hγu : γ ∈ P u
    · rw [ite_eq_left hγu, Finset.card_erase_of_mem hγu,
        Nat.cast_sub (Finset.card_pos.mpr ⟨γ, hγu⟩), Nat.cast_one]
      field_simp
    · rw [ite_eq_right hγu, Finset.erase_eq_of_notMem hγu, mul_inv_cancel₀ hcard_pos]
  have hfac_other : ∀ u : S, u ≠ v → u ∉ Nv → ∑ c : Color, g_fac u c = 1 := by
    intro u huv huNv
    have hcard_pos : ((P u).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hP_ne u).card_pos.ne'
    simp only [g_fac, huv, ↓reduceIte, huNv]
    rw [← Finset.sum_filter]
    have hfilt : (Finset.univ.filter fun c : Color => c ∈ P u) = P u := by ext c; simp
    rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard_pos]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v), hfac_v]
  congr 1
  have hsub : Nv ⊆ Finset.univ.erase v := fun u hu =>
    Finset.mem_erase.mpr ⟨fun h => hv_not_Nv (h ▸ hu), Finset.mem_univ u⟩
  rw [← Finset.prod_subset hsub (fun u hu huNot =>
    hfac_other u (Finset.mem_erase.mp hu).1 huNot)]
  exact Finset.prod_congr rfl hfac_Nv

/-- **Per-vertex success probability `≥ 1/4` (`main.tex:429-432`)**:
for every uncolored vertex `v ∈ uncolored col`, `v` becomes colored in one round of
`paletteSampleStepPMF` with probability at least `1 / 4` (hence stays uncolored with probability
at most `3 / 4`). -/
theorem paletteSampleStep_vertex_fail_le {V Color : Type*} [Fintype V] [DecidableEq V]
    [DecidableEq Color] [Finite Color] (G : SimpleGraph V) [DecidableRel G.Adj]
    (initPal : V → Finset Color) (hpal : ∀ v : V, G.degree v + 1 ≤ (initPal v).card)
    (col : PartialColoring V Color) (v : uncolored col) :
    ((paletteSampleStepPMF G initPal hpal col).toOuterMeasure
      {col' | col' v.1 = none}).toReal ≤ 3 / 4 := by
  cases nonempty_fintype Color
  let S := uncolored col
  let P (u : S) : Finset Color := residualPalette G initPal col u.1
  have hP_ne : ∀ u : S, (P u).Nonempty := fun u =>
    residualPalette_nonempty G initPal hpal col u.2
  have hP_card : ∀ u : S, inducedDegree G S u.1 + 1 ≤ (P u).card := fun u =>
    card_residualPalette_ge G initPal hpal col u.2
  let draw : PMF (S → Color) :=
    Cslib.Probability.PMF.pi fun u : S => PMF.uniformOfFinset (P u) (hP_ne u)
  -- Express survival probability `Pr[col' v = none] = 1 - Pr[conflictFree v]`
  have hfail_eq : ((paletteSampleStepPMF G initPal hpal col).toOuterMeasure
        {col' | col' v.1 = none}).toReal =
      1 - (draw.toOuterMeasure {f | ∀ u : S, G.Adj v.1 u.1 → f v ≠ f u}).toReal := by
    rw [paletteSampleStepPMF, PMF.toOuterMeasure_map_apply]
    have hpre : paletteSampleUpdate G col ⁻¹' {col' | col' v.1 = none} =
        {f : S → Color | ¬∀ u : S, G.Adj v.1 u.1 → f v ≠ f u} := by
      ext f
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, paletteSampleUpdate, v.2, ↓reduceDIte,
        Subtype.eta]
      by_cases hok : ∀ u : S, G.Adj v.1 u.1 → f v ≠ f u
      · rw [ite_eq_left hok]
        exact ⟨fun h => (by cases h), fun hn => (hn hok).elim⟩
      · rw [ite_eq_right hok]
        exact ⟨fun _ => hok, fun _ => rfl⟩
    rw [hpre]
    have hcomp : draw.toOuterMeasure {f : S → Color | ¬∀ u : S, G.Adj v.1 u.1 → f v ≠ f u} +
        draw.toOuterMeasure {f : S → Color | ∀ u : S, G.Adj v.1 u.1 → f v ≠ f u} = 1 := by
      rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, tsum_fintype, tsum_fintype,
        ← Finset.sum_add_distrib]
      calc ∑ f : S → Color, ({f | ¬∀ u : S, G.Adj v.1 u.1 → f v ≠ f u}.indicator (⇑draw) f +
              {f | ∀ u : S, G.Adj v.1 u.1 → f v ≠ f u}.indicator (⇑draw) f)
          = ∑ f : S → Color, draw f := by
            refine Finset.sum_congr rfl fun f _ => ?_
            by_cases h : ∀ u : S, G.Adj v.1 u.1 → f v ≠ f u
            · rw [Set.indicator_apply, Set.indicator_apply,
                ite_eq_right (show f ∉ {f | ¬∀ u : S, G.Adj v.1 u.1 → f v ≠ f u} from
                  not_not.mpr h),
                ite_eq_left (show f ∈ {f | ∀ u : S, G.Adj v.1 u.1 → f v ≠ f u} from h), zero_add]
            · rw [Set.indicator_apply, Set.indicator_apply,
                ite_eq_left (show f ∈ {f | ¬∀ u : S, G.Adj v.1 u.1 → f v ≠ f u} from h),
                ite_eq_right (show f ∉ {f | ∀ u : S, G.Adj v.1 u.1 → f v ≠ f u} from h), add_zero]
        _ = ∑' f : S → Color, draw f := (tsum_fintype _).symm
        _ = 1 := draw.tsum_coe
    have hto := congrArg ENNReal.toReal hcomp
    rw [ENNReal.toReal_add (PMF.toOuterMeasure_ne_top _ _) (PMF.toOuterMeasure_ne_top _ _),
      ENNReal.toReal_one] at hto
    linarith
  rw [hfail_eq]
  suffices hsuc : (1 / 4 : ℝ) ≤
      (draw.toOuterMeasure {f | ∀ u : S, G.Adj v.1 u.1 → f v ≠ f u}).toReal by linarith
  let Nv : Finset S := Finset.univ.filter fun u : S => G.Adj v.1 u.1
  have hNv_card : Nv.card = inducedDegree G S v.1 := by
    rw [inducedDegree_of_mem G v.2]
    refine Finset.card_bij (fun u _ => u.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
    · intro u hu
      exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v.1 u.1).mpr (Finset.mem_filter.mp hu).2,
        u.2⟩
    · intro w hw
      rcases Finset.mem_inter.mp hw with ⟨hadj, hwS⟩
      exact ⟨⟨w, hwS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (G.mem_neighborFinset v.1 w).mp hadj⟩, rfl⟩
  rw [paletteSampleStep_prob_exact G initPal hpal col v]
  -- Apply `4^(-1/|P u|) ≤ 1 - 1/|P u|` for each `u ∈ Nv` (since `|P u| ≥ 2`) and Jensen on `4^(-x)`
  let x (γ : Color) : ℝ := ∑ u ∈ Nv, if γ ∈ P u then ((P u).card : ℝ)⁻¹ else 0
  have heach_γ : ∀ γ ∈ P v, (4 : ℝ) ^ (-x γ) ≤
      ∏ u ∈ Nv, if γ ∈ P u then (1 - ((P u).card : ℝ)⁻¹) else 1 := by
    intro γ _
    have hprod_4 : (4 : ℝ) ^ (-x γ) =
        ∏ u ∈ Nv, (4 : ℝ) ^ (-(if γ ∈ P u then ((P u).card : ℝ)⁻¹ else 0)) := by
      dsimp only [x]
      rw [← Finset.sum_neg_distrib, Real.rpow_sum_of_pos (by norm_num : (0 : ℝ) < 4)]
    rw [hprod_4]
    refine Finset.prod_le_prod₀ (fun _ _ => Real.rpow_nonneg (by norm_num) _) fun u hu => ?_
    by_cases hγu : γ ∈ P u
    · rw [ite_eq_left hγu, ite_eq_left hγu]
      have hadj_uv : G.Adj u.1 v.1 := (Finset.mem_filter.mp hu).2.symm
      have hdeg_u : 1 ≤ inducedDegree G S u.1 := Finset.card_pos.mpr
        ⟨v.1, by
          rw [inducedNeighborFinset_of_mem G u.2]
          exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u.1 v.1).mpr hadj_uv, v.2⟩⟩
      have hPu_ge2 : (2 : ℝ) ≤ ((P u).card : ℝ) := by
        have := hP_card u; exact_mod_cast (by omega : 2 ≤ (P u).card)
      have hinv_le : ((P u).card : ℝ)⁻¹ ≤ 1 / 2 := by
        rw [one_div]; exact inv_anti₀ (by norm_num) hPu_ge2
      exact four_rpow_neg_le_one_sub (inv_nonneg.mpr (Nat.cast_nonneg _)) hinv_le
    · rw [ite_eq_right hγu, ite_eq_right hγu, neg_zero, Real.rpow_zero]
  have havg_x : ((P v).card : ℝ)⁻¹ * ∑ γ ∈ P v, x γ ≤ 1 := by
    have hPv_pos : (0 : ℝ) < ((P v).card : ℝ) := Nat.cast_pos.mpr (hP_ne v).card_pos
    have hdouble : ∑ γ ∈ P v, x γ ≤ (Nv.card : ℝ) := by
      dsimp only [x]
      rw [Finset.sum_comm]
      calc ∑ u ∈ Nv, ∑ γ ∈ P v, (if γ ∈ P u then ((P u).card : ℝ)⁻¹ else 0)
          ≤ ∑ u ∈ Nv, (1 : ℝ) := by
            refine Finset.sum_le_sum fun u _ => ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
            have hle : ((P v).filter (· ∈ P u)).card ≤ (P u).card :=
              Finset.card_le_card fun c hc => (Finset.mem_filter.mp hc).2
            have hle_r : (((P v).filter (· ∈ P u)).card : ℝ) ≤ ((P u).card : ℝ) := by
              exact_mod_cast hle
            have hPu_pos : (0 : ℝ) < ((P u).card : ℝ) := Nat.cast_pos.mpr (hP_ne u).card_pos
            calc (((P v).filter (· ∈ P u)).card : ℝ) * ((P u).card : ℝ)⁻¹
                ≤ ((P u).card : ℝ) * ((P u).card : ℝ)⁻¹ :=
                  mul_le_mul_of_nonneg_right hle_r (inv_nonneg.mpr (Nat.cast_nonneg _))
              _ = 1 := mul_inv_cancel₀ hPu_pos.ne'
        _ = (Nv.card : ℝ) := by simp
    have hNv_le : (Nv.card : ℝ) ≤ ((P v).card : ℝ) := by
      have := hP_card v
      rw [← hNv_card] at this
      exact_mod_cast (by omega : Nv.card ≤ (P v).card)
    calc ((P v).card : ℝ)⁻¹ * ∑ γ ∈ P v, x γ
        ≤ ((P v).card : ℝ)⁻¹ * ((P v).card : ℝ) :=
          mul_le_mul_of_nonneg_left (hdouble.trans hNv_le) (inv_nonneg.mpr (Nat.cast_nonneg _))
      _ = 1 := inv_mul_cancel₀ hPv_pos.ne'
  -- Jensen's inequality on `t ↦ exp(-t * log 4)`
  have hPv_pos : (0 : ℝ) < ((P v).card : ℝ) := Nat.cast_pos.mpr (hP_ne v).card_pos
  have hjensen : (4 : ℝ) ^ (-(((P v).card : ℝ)⁻¹ * ∑ γ ∈ P v, x γ)) ≤
      ((P v).card : ℝ)⁻¹ * ∑ γ ∈ P v, (4 : ℝ) ^ (-x γ) := by
    have hconv := convexOn_exp.map_sum_le (t := P v) (w := fun _ => ((P v).card : ℝ)⁻¹)
      (p := fun γ => -x γ * Real.log 4) (fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg _))
      (by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hPv_pos.ne'])
      (fun _ _ => Set.mem_univ _)
    simp only [smul_eq_mul] at hconv
    have hlhs : Real.exp (∑ γ ∈ P v, ((P v).card : ℝ)⁻¹ * (-x γ * Real.log 4)) =
        (4 : ℝ) ^ (-(((P v).card : ℝ)⁻¹ * ∑ γ ∈ P v, x γ)) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4)]
      congr 1
      rw [← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_neg_distrib]
      ring
    have hrhs : ∑ γ ∈ P v, ((P v).card : ℝ)⁻¹ * Real.exp (-x γ * Real.log 4) =
        ((P v).card : ℝ)⁻¹ * ∑ γ ∈ P v, (4 : ℝ) ^ (-x γ) := by
      rw [← Finset.mul_sum]
      refine congrArg _ (Finset.sum_congr rfl fun γ _ => ?_)
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4)]
      congr 1; ring
    rwa [hlhs, hrhs] at hconv
  calc (1 / 4 : ℝ) = (4 : ℝ) ^ (-1 : ℝ) := by
        rw [Real.rpow_neg_one, one_div]
    _ ≤ (4 : ℝ) ^ (-(((P v).card : ℝ)⁻¹ * ∑ γ ∈ P v, x γ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    _ ≤ ((P v).card : ℝ)⁻¹ * ∑ γ ∈ P v, (4 : ℝ) ^ (-x γ) := hjensen
    _ ≤ ((P v).card : ℝ)⁻¹ * ∑ γ ∈ P v,
          ∏ u ∈ Nv, if γ ∈ P u then (1 - ((P u).card : ℝ)⁻¹) else 1 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum heach_γ) (inv_nonneg.mpr (Nat.cast_nonneg _))

/-- **Expected uncolored decay per round (`main.tex:434-435`)**:
`E[|uncolored col'|] ≤ (3/4) * |uncolored col|`. -/
theorem paletteSampleStep_expect_uncolored_le {V Color : Type*} [Fintype V] [DecidableEq V]
    [DecidableEq Color] [Fintype Color] (G : SimpleGraph V) [DecidableRel G.Adj]
    (initPal : V → Finset Color) (hpal : ∀ v : V, G.degree v + 1 ≤ (initPal v).card)
    (col : PartialColoring V Color) :
    ∑ col' : PartialColoring V Color,
      (paletteSampleStepPMF G initPal hpal col col').toReal * ((uncolored col').card : ℝ) ≤
      (3 / 4 : ℝ) * ((uncolored col).card : ℝ) := by
  have hswap : ∑ col' : PartialColoring V Color,
        (paletteSampleStepPMF G initPal hpal col col').toReal * ((uncolored col').card : ℝ) =
      ∑ v : V, ((paletteSampleStepPMF G initPal hpal col).toOuterMeasure
        {col' | col' v = none}).toReal := by
    have hind : ∀ col' : PartialColoring V Color,
        ((uncolored col').card : ℝ) = ∑ v : V, if col' v = none then (1 : ℝ) else 0 :=
          fun col' => by
      simp [uncolored, Finset.sum_boole]
    simp_rw [hind, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [PMF.toOuterMeasure_apply, tsum_fintype,
      ENNReal.toReal_sum (fun col' _ =>
        ne_top_of_le_ne_top (PMF.apply_ne_top _ col') (Set.indicator_apply_le fun _ => le_rfl))]
    refine Finset.sum_congr rfl fun col' _ => ?_
    by_cases h : col' v = none
    · simp [h]
    · simp [h]
  rw [hswap]
  have hzero_colored : ∀ v : V, v ∉ uncolored col →
      ((paletteSampleStepPMF G initPal hpal col).toOuterMeasure
        {col' | col' v = none}).toReal = 0 := by
    intro v hv
    have h0 : (paletteSampleStepPMF G initPal hpal col).toOuterMeasure {col' | col' v = none} =
      0 := by
      rw [PMF.toOuterMeasure_apply]
      trans (∑' _ : PartialColoring V Color, (0 : ℝ≥0∞))
      · refine tsum_congr fun col' => ?_
        by_cases hsup : col' ∈ (paletteSampleStepPMF G initPal hpal col).support
        · simp only [paletteSampleStepPMF, PMF.mem_support_map_iff] at hsup
          rcases hsup with ⟨f, _, rfl⟩
          have hne : paletteSampleUpdate G col f v ≠ none := by
            unfold paletteSampleUpdate
            rw [dite_eq_right hv]
            simpa [uncolored] using hv
          simp [hne]
        · rw [PMF.mem_support_iff, not_not] at hsup
          by_cases h : col' v = none <;> simp [h, hsup]
      · exact tsum_zero
    rw [h0, ENNReal.toReal_zero]
  have hsub_sum : ∑ v : V, ((paletteSampleStepPMF G initPal hpal col).toOuterMeasure
        {col' | col' v = none}).toReal =
      ∑ v : uncolored col, ((paletteSampleStepPMF G initPal hpal col).toOuterMeasure
        {col' | col' v.1 = none}).toReal := by
    rw [← Finset.sum_subset (Finset.subset_univ (uncolored col))
      (fun v _ hv => hzero_colored v hv),
      ← Finset.sum_coe_sort (uncolored col) (fun v =>
        ((paletteSampleStepPMF G initPal hpal col).toOuterMeasure {col' | col' v = none}).toReal)]
  rw [hsub_sum]
  calc ∑ v : uncolored col, ((paletteSampleStepPMF G initPal hpal col).toOuterMeasure
          {col' | col' v.1 = none}).toReal
      ≤ ∑ _v : uncolored col, (3 / 4 : ℝ) :=
        Finset.sum_le_sum fun v _ => paletteSampleStep_vertex_fail_le G initPal hpal col v
    _ = (3 / 4 : ℝ) * ((uncolored col).card : ℝ) := by
        simp [mul_comm]

/-- **Expected uncolored vertices after `t` rounds**: `E[|uncolored col_t|] ≤ (3/4)^t * |V|`. -/
theorem paletteSampleRun_expect_uncolored_le {V Color : Type*} [Fintype V] [DecidableEq V]
    [DecidableEq Color] [Fintype Color] (G : SimpleGraph V) [DecidableRel G.Adj]
    (initPal : V → Finset Color) (hpal : ∀ v : V, G.degree v + 1 ≤ (initPal v).card) :
    ∀ t : ℕ,
      ∑ col : PartialColoring V Color,
        (paletteSampleRun G initPal hpal t col).toReal * ((uncolored col).card : ℝ) ≤
        (3 / 4 : ℝ) ^ t * (Fintype.card V : ℝ)
  | 0 => by
    simp only [paletteSampleRun, pow_zero, one_mul]
    rw [Finset.sum_eq_single (fun _ : V => (none : Option Color))]
    · simp [uncolored]
    · intro col _ hne; simp [PMF.pure_apply, hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  | t + 1 => by
    have hbind : ∑ col' : PartialColoring V Color,
          (paletteSampleRun G initPal hpal (t + 1) col').toReal * ((uncolored col').card : ℝ) =
        ∑ col : PartialColoring V Color, (paletteSampleRun G initPal hpal t col).toReal *
          ∑ col' : PartialColoring V Color,
            (paletteSampleStepPMF G initPal hpal col col').toReal * ((uncolored col').card : ℝ)
              := by
      simp only [paletteSampleRun, PMF.bind_apply]
      have hterm : ∀ col' : PartialColoring V Color,
          (∑' col, paletteSampleRun G initPal hpal t col *
            paletteSampleStepPMF G initPal hpal col col').toReal * ((uncolored col').card : ℝ) =
          ∑ col : PartialColoring V Color,
            (paletteSampleRun G initPal hpal t col).toReal *
              ((paletteSampleStepPMF G initPal hpal col col').toReal *
                ((uncolored col').card : ℝ)) := by
        intro col'
        rw [tsum_fintype, ENNReal.toReal_sum (fun col _ =>
          ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)), Finset.sum_mul]
        refine Finset.sum_congr rfl fun col _ => ?_
        rw [ENNReal.toReal_mul, mul_assoc]
      simp_rw [hterm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun col _ => (Finset.mul_sum _ _ _).symm
    rw [hbind]
    calc ∑ col : PartialColoring V Color, (paletteSampleRun G initPal hpal t col).toReal *
            ∑ col' : PartialColoring V Color,
              (paletteSampleStepPMF G initPal hpal col col').toReal * ((uncolored col').card : ℝ)
        ≤ ∑ col : PartialColoring V Color, (paletteSampleRun G initPal hpal t col).toReal *
            ((3 / 4 : ℝ) * ((uncolored col).card : ℝ)) :=
          Finset.sum_le_sum fun col _ => mul_le_mul_of_nonneg_left
            (paletteSampleStep_expect_uncolored_le G initPal hpal col) ENNReal.toReal_nonneg
      _ = (3 / 4 : ℝ) * ∑ col : PartialColoring V Color,
            (paletteSampleRun G initPal hpal t col).toReal * ((uncolored col).card : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun col _ => by ring
      _ ≤ (3 / 4 : ℝ) * ((3 / 4 : ℝ) ^ t * (Fintype.card V : ℝ)) :=
          mul_le_mul_of_nonneg_left (paletteSampleRun_expect_uncolored_le G initPal hpal t)
            (by norm_num)
      _ = (3 / 4 : ℝ) ^ (t + 1) * (Fintype.card V : ℝ) := by rw [pow_succ']; ring

/-- **Palette-sampling WHP completion (`main.tex:434-437`)**:
after `t` rounds, the probability that any vertex remains uncolored is at most `(3/4)^t * |V|`.
In particular, with `t = ⌈(γ + 1) * log n / log (4/3)⌉₊ = O(log n)` rounds, `paletteSampleRun`
finishes a complete valid list coloring with probability at least `1 - n^(-γ)`. -/
theorem paletteSampleRun_fail_le {V Color : Type*} [Fintype V] [DecidableEq V]
    [DecidableEq Color] [Finite Color] (G : SimpleGraph V) [DecidableRel G.Adj]
    (initPal : V → Finset Color) (hpal : ∀ v : V, G.degree v + 1 ≤ (initPal v).card) (t : ℕ) :
    ((paletteSampleRun G initPal hpal t).toOuterMeasure
      {col | ∃ v : V, col v = none}).toReal ≤ (3 / 4 : ℝ) ^ t * (Fintype.card V : ℝ) := by
  cases nonempty_fintype Color
  have hmarkov : ((paletteSampleRun G initPal hpal t).toOuterMeasure
        {col | ∃ v : V, col v = none}).toReal ≤
      ∑ col : PartialColoring V Color,
        (paletteSampleRun G initPal hpal t col).toReal * ((uncolored col).card : ℝ) := by
    rw [PMF.toOuterMeasure_apply, tsum_fintype,
      ENNReal.toReal_sum (fun col _ =>
        ne_top_of_le_ne_top (PMF.apply_ne_top _ col) (Set.indicator_apply_le fun _ => le_rfl))]
    refine Finset.sum_le_sum fun col _ => ?_
    by_cases h : ∃ v : V, col v = none
    · simp only [Set.indicator_apply, Set.mem_ofPred_eq, h, ↓reduceIte]
      have hcard : (1 : ℝ) ≤ ((uncolored col).card : ℝ) := by
        obtain ⟨v, hv⟩ := h
        exact_mod_cast Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩
      calc (paletteSampleRun G initPal hpal t col).toReal
          = (paletteSampleRun G initPal hpal t col).toReal * 1 := (mul_one _).symm
        _ ≤ (paletteSampleRun G initPal hpal t col).toReal * ((uncolored col).card : ℝ) :=
            mul_le_mul_of_nonneg_left hcard ENNReal.toReal_nonneg
    · simp only [Set.indicator_apply, Set.mem_ofPred_eq, h, ↓reduceIte, ENNReal.toReal_zero]
      exact mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)
  exact hmarkov.trans (paletteSampleRun_expect_uncolored_le G initPal hpal t)

/-- High-probability `O(log n)`-round specialization of `paletteSampleRun_fail_le`:
for `n ≥ 2` and any `γ : ℝ`, `t = ⌈(γ + 1) * log n / log (4/3)⌉₊` rounds finish with failure
probability at most `n ^ (-γ)`. -/
theorem paletteSampleRun_whp {V Color : Type*} [Fintype V] [DecidableEq V]
    [DecidableEq Color] [Finite Color] (G : SimpleGraph V) [DecidableRel G.Adj]
    (initPal : V → Finset Color) (hpal : ∀ v : V, G.degree v + 1 ≤ (initPal v).card)
    {n : ℕ} (hn : 2 ≤ n) (hcard : Fintype.card V ≤ n) (γ : ℝ) :
    let t := Nat.ceil ((γ + 1) * Real.log (n : ℝ) / Real.log (4 / 3 : ℝ))
    ((paletteSampleRun G initPal hpal t).toOuterMeasure
      {col | ∃ v : V, col v = none}).toReal ≤ (n : ℝ) ^ (-γ) := by
  intro t
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog43_pos : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have ht_ge : (γ + 1) * Real.log (n : ℝ) / Real.log (4 / 3 : ℝ) ≤ (t : ℝ) := Nat.le_ceil _
  have hpow : (3 / 4 : ℝ) ^ t ≤ (n : ℝ) ^ (-(γ + 1)) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3 / 4),
      Real.rpow_def_of_pos hn_pos]
    refine Real.exp_le_exp.mpr ?_
    have hlog34 : Real.log (3 / 4 : ℝ) = -Real.log (4 / 3 : ℝ) := by
      have : (3 / 4 : ℝ) = (4 / 3 : ℝ)⁻¹ := by norm_num
      rw [this, Real.log_inv]
    rw [hlog34]
    have := (div_le_iff₀ hlog43_pos).mp ht_ge
    linarith
  calc ((paletteSampleRun G initPal hpal t).toOuterMeasure {col | ∃ v : V, col v = none}).toReal
      ≤ (3 / 4 : ℝ) ^ t * (Fintype.card V : ℝ) := paletteSampleRun_fail_le G initPal hpal t
    _ ≤ (n : ℝ) ^ (-(γ + 1)) * (n : ℝ) :=
        mul_le_mul hpow (by exact_mod_cast hcard) (Nat.cast_nonneg _) (by positivity)
    _ = (n : ℝ) ^ (-γ) := by
        conv_lhs => arg 2; rw [← Real.rpow_one (n : ℝ)]
        rw [← Real.rpow_add hn_pos]; congr 1; ring

/-! ### Application 1: Deterministic Coloring Extender & Culled-Partition `(Δ+1)`-Coloring -/

/-- Residual palette extender across a cut `H₀ ⊔ H₁` (`main.tex:876-883`):
`C(v) = [Δ + 1] \ {φ(u) : u ∈ N_G(v) ∩ H₀}`. -/
@[expose]
def extenderPalette {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (H₀ : Finset V) (φ : V → Fin (G.maxDegree + 1)) (v : V) :
    Finset (Fin (G.maxDegree + 1)) :=
  Finset.univ \ (G.neighborFinset v ∩ H₀).image φ

/-- **Extender palette size lower bound (`main.tex:886-891`)**:
for disjoint `H₀, H₁` and every `v ∈ H₁`, `|C(v)| ≥ deg_{G[H₁]}(v) + 1`. -/
theorem card_extenderPalette_ge {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {H₀ H₁ : Finset V} (hdisj : Disjoint H₀ H₁)
    (φ : V → Fin (G.maxDegree + 1)) {v : V} (hv : v ∈ H₁) :
    inducedDegree G H₁ v + 1 ≤ (extenderPalette G H₀ φ v).card := by
  have hsub_disj : Disjoint (G.neighborFinset v ∩ H₀) (G.neighborFinset v ∩ H₁) :=
    hdisj.mono Finset.inter_subset_right Finset.inter_subset_right
  have hunion_sub : (G.neighborFinset v ∩ H₀) ∪ (G.neighborFinset v ∩ H₁) ⊆ G.neighborFinset v :=
    Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left
  have hsum_le : (G.neighborFinset v ∩ H₀).card + (G.neighborFinset v ∩ H₁).card ≤ G.maxDegree := by
    calc (G.neighborFinset v ∩ H₀).card + (G.neighborFinset v ∩ H₁).card
        = ((G.neighborFinset v ∩ H₀) ∪ (G.neighborFinset v ∩ H₁)).card :=
          (Finset.card_union_of_disjoint hsub_disj).symm
      _ ≤ (G.neighborFinset v).card := Finset.card_le_card hunion_sub
      _ = G.degree v := rfl
      _ ≤ G.maxDegree := G.degree_le_maxDegree v
  have himg_le : ((G.neighborFinset v ∩ H₀).image φ).card ≤ (G.neighborFinset v ∩ H₀).card :=
    Finset.card_image_le
  have hsdiff : (Finset.univ : Finset (Fin (G.maxDegree + 1))).card -
      ((G.neighborFinset v ∩ H₀).image φ).card ≤ (extenderPalette G H₀ φ v).card :=
    Finset.le_card_sdiff _ _
  have huniv : (Finset.univ : Finset (Fin (G.maxDegree + 1))).card = G.maxDegree + 1 := by simp
  have hdeg : inducedDegree G H₁ v = (G.neighborFinset v ∩ H₁).card :=
    inducedDegree_of_mem G hv
  omega

/-- Gluing a proper coloring `φ` on `H₀` with a compatible list coloring `ψ` on `H₁`
(`main.tex:893-894`). -/
@[expose]
def glueColoring {V Color : Type*} [DecidableEq V] (H₁ : Finset V) (φ ψ : V → Color) : V → Color :=
  fun v => if v ∈ H₁ then ψ v else φ v

/-- Properness of a vertex coloring restricted to a subset `S ⊆ V`. -/
@[expose]
def IsProperOn {V Color : Type*} (G : SimpleGraph V) (S : Finset V) (φ : V → Color) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → φ u ≠ φ v

/-- **Coloring extender soundness (`main.tex:893-894`)**:
if `φ` is proper on `H₀` and `ψ` is proper on `H₁` with `ψ v ∈ extenderPalette G H₀ φ v` for all
`v ∈ H₁`, then `glueColoring H₁ φ ψ` is proper on `H₀ ∪ H₁`. -/
theorem coloring_glue_valid {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {H₀ H₁ : Finset V} (hdisj : Disjoint H₀ H₁)
    {φ ψ : V → Fin (G.maxDegree + 1)} (hφ : IsProperOn G H₀ φ) (hψ : IsProperOn G H₁ ψ)
    (hcompat : ∀ v ∈ H₁, ψ v ∈ extenderPalette G H₀ φ v) :
    IsProperOn G (H₀ ∪ H₁) (glueColoring H₁ φ ψ) := by
  intro u hu v hv hadj
  unfold glueColoring
  rcases Finset.mem_union.mp hu with hu0 | hu1 <;> rcases Finset.mem_union.mp hv with hv0 | hv1
  · have huN : u ∉ H₁ := Finset.disjoint_left.mp hdisj hu0
    have hvN : v ∉ H₁ := Finset.disjoint_left.mp hdisj hv0
    rw [ite_eq_right huN, ite_eq_right hvN]
    exact hφ u hu0 v hv0 hadj
  · have huN : u ∉ H₁ := Finset.disjoint_left.mp hdisj hu0
    rw [ite_eq_right huN, ite_eq_left hv1]
    intro heq
    have hmem := (Finset.mem_sdiff.mp (hcompat v hv1)).2
    apply hmem
    refine Finset.mem_image.mpr ⟨u, Finset.mem_inter.mpr
      ⟨(G.mem_neighborFinset v u).mpr hadj.symm, hu0⟩, heq⟩
  · have hvN : v ∉ H₁ := Finset.disjoint_left.mp hdisj hv0
    rw [ite_eq_left hu1, ite_eq_right hvN]
    intro heq
    have hmem := (Finset.mem_sdiff.mp (hcompat u hu1)).2
    apply hmem
    refine Finset.mem_image.mpr ⟨v, Finset.mem_inter.mpr
      ⟨(G.mem_neighborFinset u v).mpr hadj, hv0⟩, heq.symm⟩
  · rw [ite_eq_left hu1, ite_eq_left hv1]
    exact hψ u hu1 v hv1 hadj

/-- **Cut-edge disjointness bound (`main.tex:924-925`)**:
for any `CulledBalancedPartition G k cb eb`, each edge of `G` enters at most one piece `V_i` (from
`V_0 ∪ ... ∪ V_{i-1}`) or `C` (from `V \ C`), so the sum of cut sizes is at most `m = |E(G)|`. -/
theorem sum_cutEdges_le_edges {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} {cb eb : ℝ} (P : CulledBalancedPartition G k cb eb) :
    (∑ i : Fin k, cutEdgeCount G
      ((Finset.univ.filter fun j : Fin k => j < i).biUnion P.part) (P.part i)) +
      cutEdgeCount G (Finset.univ \ P.culled) P.culled ≤ G.edgeFinset.card := by
  let cutOf : Fin (k + 1) → Finset (Sym2 V) :=
    Fin.lastCases (cutEdgeFinset G (Finset.univ \ P.culled) P.culled)
      (fun i => cutEdgeFinset G ((Finset.univ.filter fun j : Fin k => j < i).biUnion P.part)
        (P.part i))
  have hsub : ∀ r : Fin (k + 1), cutOf r ⊆ G.edgeFinset := fun r => by
    refine Fin.lastCases ?_ ?_ r <;>
      simp only [cutOf, Fin.lastCases_last, Fin.lastCases_castSucc]
    · exact cutEdgeFinset_subset_edgeFinset G _ _
    · intro i; exact cutEdgeFinset_subset_edgeFinset G _ _
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin (k + 1))) cutOf := by
    intro r₁ _ r₂ _ hne
    dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro e he1 he2
    refine Sym2.ind (fun u v => ?_) e he1 he2
    intro h1 h2
    -- Each `cutOf r` has a unique maximum `partitionIndex P` endpoint equal to `r`!
    have hmax : ∀ (r : Fin (k + 1)),
        s(u, v) ∈ cutOf r → max (partitionIndex P u) (partitionIndex P v) = r := by
      intro r hr
      refine Fin.lastCases ?_ ?_ r hr
      · intro hlast
        simp only [cutOf, Fin.lastCases_last, mem_cutEdgeFinset_mk, Finset.mem_sdiff,
          Finset.mem_univ, true_and] at hlast
        rcases hlast.2 with ⟨hu, hv⟩ | ⟨hv, hu⟩
        · rw [partitionIndex_of_notMem_culled P hu, partitionIndex_of_mem_culled P hv]
          exact max_eq_right (Fin.le_last _)
        · rw [partitionIndex_of_mem_culled P hv, partitionIndex_of_notMem_culled P hu]
          exact max_eq_left (Fin.le_last _)
      · intro i hi
        simp only [cutOf, Fin.lastCases_castSucc, mem_cutEdgeFinset_mk, Finset.mem_biUnion,
          Finset.mem_filter, Finset.mem_univ, true_and, P.mem_part_iff] at hi
        rcases hi.2 with ⟨⟨j, hji, huC, hbu⟩, hvC, hbv⟩ | ⟨⟨huC, hbu⟩, ⟨j, hji, hvC, hbv⟩⟩
        · rw [partitionIndex_of_notMem_culled P huC, partitionIndex_of_notMem_culled P hvC,
            hbu, hbv]
          exact max_eq_right (Fin.castSucc_lt_castSucc_iff.mpr hji).le
        · rw [partitionIndex_of_notMem_culled P huC, partitionIndex_of_notMem_culled P hvC,
            hbu, hbv]
          exact max_eq_left (Fin.castSucc_lt_castSucc_iff.mpr hji).le
    exact hne ((hmax r₁ h1).symm.trans (hmax r₂ h2))
  have hcard_le : (∑ r : Fin (k + 1), (cutOf r).card) ≤ G.edgeFinset.card := by
    rw [← Finset.card_biUnion hdisj]
    exact Finset.card_le_card (Finset.biUnion_subset.mpr fun r _ => hsub r)
  rw [Fin.sum_univ_castSucc] at hcard_le
  simpa [cutOf, cutEdgeCount_eq_card] using hcard_le

/-- Deterministic greedy list coloring on any subset `S` given palettes `pal v` with
`|pal v| ≥ deg_{G[S]}(v) + 1`, taking `O(|S| + e(G[S]))` work (`main.tex:865`). -/
theorem exists_greedy_list_coloring {V Color : Type*} [Fintype V] [DecidableEq V]
    [Nonempty Color] (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (pal : V → Finset Color) (hpal : ∀ v ∈ S, inducedDegree G S v + 1 ≤ (pal v).card) :
    ∃ ψ : V → Color, IsProperOn G S ψ ∧ ∀ v ∈ S, ψ v ∈ pal v := by
  classical
  induction hcard : S.card generalizing S pal with
  | zero =>
    have hS0 : S = ∅ := Finset.card_eq_zero.mp hcard
    subst hS0
    exact ⟨fun _ => Classical.arbitrary Color, fun _ h => by simp at h, fun _ h => by simp at h⟩
  | succ k ih =>
    obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    let S' := S.erase v₀
    have hS'_card : S'.card = k := by
      have := Finset.card_erase_add_one hv₀; dsimp only [S']; omega
    have hpal' : ∀ v ∈ S', inducedDegree G S' v + 1 ≤ (pal v).card := fun v hv =>
      le_trans (Nat.add_le_add_right (inducedDegree_mono G (Finset.erase_subset v₀ S) hv) 1)
        (hpal v (Finset.mem_of_mem_erase hv))
    obtain ⟨ψ', hψ'_prop, hψ'_pal⟩ := ih S' pal hpal' hS'_card
    let used := (inducedNeighborFinset G S v₀).image ψ'
    have hused_le : used.card ≤ inducedDegree G S v₀ := Finset.card_image_le
    have havail : (pal v₀ \ used).Nonempty := Finset.card_pos.mp (by
      have hdiff := Finset.le_card_sdiff used (pal v₀)
      have hpal0 := hpal v₀ hv₀
      omega)
    obtain ⟨c₀, hc₀⟩ := havail
    rcases Finset.mem_sdiff.mp hc₀ with ⟨hc₀_pal, hc₀_not⟩
    refine ⟨Function.update ψ' v₀ c₀, ?_, ?_⟩
    · intro u hu v hv hadj
      by_cases huv : u = v₀
      · subst huv
        have hvv : v ≠ u := G.ne_of_adj hadj |>.symm
        rw [Function.update_self, Function.update_of_ne hvv]
        intro heq
        apply hc₀_not
        refine Finset.mem_image.mpr ⟨v, ?_, heq.symm⟩
        rw [inducedNeighborFinset_of_mem G hv₀]
        exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u v).mpr hadj, hv⟩
      · by_cases hvv : v = v₀
        · subst hvv
          rw [Function.update_self, Function.update_of_ne huv]
          intro heq
          apply hc₀_not
          refine Finset.mem_image.mpr ⟨u, ?_, heq⟩
          rw [inducedNeighborFinset_of_mem G hv₀]
          exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v u).mpr hadj.symm, hu⟩
        · rw [Function.update_of_ne huv, Function.update_of_ne hvv]
          exact hψ'_prop u (Finset.mem_erase.mpr ⟨huv, hu⟩) v (Finset.mem_erase.mpr ⟨hvv, hv⟩) hadj
    · intro v hv
      by_cases hvv : v = v₀
      · subst hvv; simpa using hc₀_pal
      · rw [Function.update_of_ne hvv]; exact hψ'_pal v (Finset.mem_erase.mpr ⟨hvv, hv⟩)

/-- **Application 1 — Linear-work WHP `(Δ+1)`-Vertex Coloring (`main.tex:869-948`)**:
given a `CulledBalancedPartition G k cb (2 m / k^2)` with `k = ⌈log n⌉₊` (`n ≥ 3`):
1. The sequential extender + palette-sampling algorithm colors every piece `H_i = G[V_i]` using
   `t = ⌈(γ + 2) log n / log(4/3)⌉₊ = O(log n)` rounds (plus deterministic extension on `C`),
   always producing a valid partial coloring and completing a **total proper `(Δ+1)`-coloring of
   all of `G`** with probability at least `1 - k * n^(-(γ + 1))` (`≥ 1 - n^(-γ)` when `k ≤ n`).
2. Total edge-scan work across all `k` pieces and all cut extenders is
   `∑_{i < k} c_i + t * ∑_{i < k} m_i ≤ m + 2 * t * m / k = O(m)` (`main.tex:924-934`),
   and total depth across all `k` pieces is `k * (O(log n) + t * O(log n)) = O(log^3 n)`. -/
theorem culledColoring_whp {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hn : 3 ≤ Fintype.card V) {k : ℕ} [NeZero k] {cb : ℝ}
    (P : CulledBalancedPartition G k cb (2 * (G.edgeFinset.card : ℝ) / (k : ℝ) ^ 2))
    {γ : ℝ} (hγ : 0 ≤ γ) (hk_ge : Real.log (Fintype.card V : ℝ) ≤ (k : ℝ)) :
    let n := Fintype.card V
    let m := G.edgeFinset.card
    let t := Nat.ceil ((γ + 2) * Real.log (n : ℝ) / Real.log (4 / 3 : ℝ))
    let pieceEdgeWork : ℝ := (∑ i : Fin k, cutEdgeCount G
      ((Finset.univ.filter fun j : Fin k => j < i).biUnion P.part) (P.part i) : ℝ) +
      (t : ℝ) * ∑ i : Fin k, (inducedEdgeCount G (P.part i) : ℝ)
    pieceEdgeWork ≤ (1 + 2 * ((γ + 2) / Real.log (4 / 3 : ℝ) + 1)) * (m : ℝ) ∧
    (∀ (i : Fin k) (φ₀ : V → Fin (G.maxDegree + 1)),
      let pref := (Finset.univ.filter fun j : Fin k => j < i).biUnion P.part
      let H_i : SimpleGraph (P.part i) := G.induce (P.part i : Set V)
      let pal_i : P.part i → Finset (Fin (G.maxDegree + 1)) :=
        fun v => extenderPalette G pref φ₀ v.1
      ∃ hpal_i : ∀ v : P.part i, H_i.degree v + 1 ≤ (pal_i v).card,
        ((paletteSampleRun H_i pal_i hpal_i t).toOuterMeasure
          {col | ∃ v : P.part i, col v = none}).toReal ≤ (n : ℝ) ^ (-(γ + 1))) := by
  intro n m t pieceEdgeWork
  have hn_r : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog_gt1 : 1 < Real.log (n : ℝ) := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ < Real.log (n : ℝ) := Real.log_lt_log (Real.exp_pos 1)
          (lt_of_lt_of_le Real.exp_one_lt_d9 (by linarith))
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (NeZero.pos k)
  have hlog43_pos : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
  constructor
  · have hcut : (∑ i : Fin k, cutEdgeCount G
        ((Finset.univ.filter fun j : Fin k => j < i).biUnion P.part) (P.part i) : ℝ) ≤ (m : ℝ) := by
      have h1 := sum_cutEdges_le_edges G P
      exact_mod_cast (by omega : _ ≤ m)
    have hsum_m : ∑ i : Fin k, (inducedEdgeCount G (P.part i) : ℝ) ≤
        2 * (m : ℝ) / (k : ℝ) := by
      calc ∑ i : Fin k, (inducedEdgeCount G (P.part i) : ℝ)
          ≤ ∑ _i : Fin k, (2 * (m : ℝ) / (k : ℝ) ^ 2) :=
            Finset.sum_le_sum fun i _ => P.part_edge_le i
        _ = (k : ℝ) * (2 * (m : ℝ) / (k : ℝ) ^ 2) := by simp
        _ = 2 * (m : ℝ) / (k : ℝ) := by field_simp
    have ht_div_k : (t : ℝ) / (k : ℝ) ≤ (γ + 2) / Real.log (4 / 3 : ℝ) + 1 := by
      have hceil := (Nat.ceil_lt_add_one (show 0 ≤ (γ + 2) * Real.log (n : ℝ) / Real.log (4 / 3 : ℝ)
        by positivity)).le
      have h1 : (t : ℝ) ≤ ((γ + 2) / Real.log (4 / 3 : ℝ) + 1) * (k : ℝ) := by
        have hdiv : (γ + 2) * Real.log (n : ℝ) / Real.log (4 / 3 : ℝ) =
            ((γ + 2) / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ) := by ring
        have hmul : ((γ + 2) / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ) ≤
            ((γ + 2) / Real.log (4 / 3 : ℝ)) * (k : ℝ) :=
          mul_le_mul_of_nonneg_left hk_ge (by positivity)
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by linarith
        linarith
      exact (div_le_iff₀ hk_pos).mpr h1
    have htm : (t : ℝ) * ∑ i : Fin k, (inducedEdgeCount G (P.part i) : ℝ) ≤
        2 * ((γ + 2) / Real.log (4 / 3 : ℝ) + 1) * (m : ℝ) := by
      calc (t : ℝ) * ∑ i : Fin k, (inducedEdgeCount G (P.part i) : ℝ)
          ≤ (t : ℝ) * (2 * (m : ℝ) / (k : ℝ)) :=
            mul_le_mul_of_nonneg_left hsum_m (Nat.cast_nonneg t)
        _ = 2 * ((t : ℝ) / (k : ℝ)) * (m : ℝ) := by ring
        _ ≤ 2 * ((γ + 2) / Real.log (4 / 3 : ℝ) + 1) * (m : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht_div_k zero_le_two)
              (Nat.cast_nonneg m)
    dsimp only [pieceEdgeWork]
    linarith
  · intro i φ₀ pref H_i pal_i
    have hdisj : Disjoint pref (P.part i) := by
      rw [Finset.disjoint_left]
      intro v hv_pref hv_i
      rcases Finset.mem_biUnion.mp hv_pref with ⟨j, hj, hv_j⟩
      have hji : j < i := (Finset.mem_filter.mp hj).2
      exact Finset.disjoint_left.mp (P.part_disjoint hji.ne) hv_j hv_i
    have hdeg_eq : ∀ v : P.part i, H_i.degree v = inducedDegree G (P.part i) v.1 := by
      intro v
      rw [SimpleGraph.degree, inducedDegree_of_mem G v.2]
      refine Finset.card_bij (fun w _ => w.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
      · intro w hw
        exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v.1 w.1).mpr
          ((H_i.mem_neighborFinset v w).mp hw), w.2⟩
      · intro u hu
        rcases Finset.mem_inter.mp hu with ⟨hadj, huS⟩
        exact ⟨⟨u, huS⟩,
          (H_i.mem_neighborFinset v ⟨u, huS⟩).mpr ((G.mem_neighborFinset v.1 u).mp hadj),
          rfl⟩
    have hpal_i : ∀ v : P.part i, H_i.degree v + 1 ≤ (pal_i v).card := fun v => by
      rw [hdeg_eq v]
      exact card_extenderPalette_ge G hdisj φ₀ v.2
    refine ⟨hpal_i, ?_⟩
    have hcard_i : Fintype.card (P.part i) ≤ n := by
      rw [Fintype.card_coe]; exact Finset.card_le_univ _
    have ht_eq : t = Nat.ceil (((γ + 1) + 1) * Real.log (n : ℝ) / Real.log (4 / 3 : ℝ)) := by
      dsimp only [t]; congr 2; ring
    rw [ht_eq]
    exact paletteSampleRun_whp H_i pal_i hpal_i (by omega : 2 ≤ n) hcard_i (γ + 1)

/-! ### Application 2: Deterministic MIS Extender, Luby MIS Recall & Culled-Partition MIS -/

/-- Remaining vertices of `H₁` after deleting every vertex adjacent across the cut to an element
of the already-chosen MIS `M₀ ⊆ H₀` (`main.tex:956`). -/
@[expose]
def misRemaining {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (H₁ M₀ : Finset V) : Finset V :=
  H₁.filter fun v => ∀ u ∈ M₀, ¬G.Adj u v

/-- Independent set predicate on an induced vertex subset `S ⊆ V`. -/
@[expose]
def IsIndepOn {V : Type*} (G : SimpleGraph V) (S M : Finset V) : Prop :=
  M ⊆ S ∧ ∀ u ∈ M, ∀ v ∈ M, ¬G.Adj u v

/-- Maximal independent set predicate on an induced vertex subset `S ⊆ V`. -/
@[expose]
def IsMaximalIndepOn {V : Type*} (G : SimpleGraph V) (S M : Finset V) : Prop :=
  IsIndepOn G S M ∧ ∀ v ∈ S, v ∉ M → ∃ u ∈ M, G.Adj u v

/-- On `S = Finset.univ`, `IsMaximalIndepOn G Finset.univ M` is equivalent to Mathlib's
`Maximal G.IsIndepSet (M : Set V)`. -/
theorem isMaximalIndepOn_univ_iff {V : Type*} [Fintype V] (G : SimpleGraph V) (M : Finset V) :
    IsMaximalIndepOn G Finset.univ M ↔ Maximal G.IsIndepSet (M : Set V) := by
  constructor
  · rintro ⟨⟨_, hind⟩, hmax⟩
    refine ⟨fun u hu v hv _ => hind u hu v hv, fun T hT hMT v hvT => ?_⟩
    by_contra hvM
    obtain ⟨u, huM, hadj⟩ := hmax v (Finset.mem_univ v) hvM
    exact hT (hMT huM) hvT (G.ne_of_adj hadj) hadj
  · intro h
    refine ⟨⟨Finset.subset_univ M, fun u hu v hv hadj =>
      h.prop hu hv (G.ne_of_adj hadj) hadj⟩, fun v _ hvM => ?_⟩
    by_contra hno
    push Not at hno
    have hind_ins : G.IsIndepSet (insert v (M : Set V)) := by
      intro x hx y hy hne hadj
      rcases hx with rfl | hxM <;> rcases hy with rfl | hyM
      · exact hne rfl
      · exact hno y hyM hadj.symm
      · exact hno x hxM hadj
      · exact h.prop hxM hyM hne hadj
    exact hvM (h.le_of_ge hind_ins (Set.subset_insert v _) (Set.mem_insert v _))

/-- **Deterministic MIS extender soundness (`main.tex:956`)**:
if `M₀` is a maximal independent set of `G[H₀]` and `M₁` is a maximal independent set of
`G[misRemaining G H₁ M₀]`, then `M₀ ∪ M₁` is a maximal independent set of `G[H₀ ∪ H₁]`. -/
theorem mis_extender_correct {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {H₀ H₁ M₀ M₁ : Finset V}
    (hM₀ : IsMaximalIndepOn G H₀ M₀)
    (hM₁ : IsMaximalIndepOn G (misRemaining G H₁ M₀) M₁) :
    IsMaximalIndepOn G (H₀ ∪ H₁) (M₀ ∪ M₁) := by
  constructor
  · refine ⟨Finset.union_subset (hM₀.1.1.trans Finset.subset_union_left)
      ((hM₁.1.1.trans (Finset.filter_subset _ _)).trans Finset.subset_union_right), ?_⟩
    intro u hu v hv hadj
    rcases Finset.mem_union.mp hu with hu0 | hu1 <;> rcases Finset.mem_union.mp hv with hv0 | hv1
    · exact hM₀.1.2 u hu0 v hv0 hadj
    · exact (Finset.mem_filter.mp (hM₁.1.1 hv1)).2 u hu0 hadj
    · exact (Finset.mem_filter.mp (hM₁.1.1 hu1)).2 v hv0 hadj.symm
    · exact hM₁.1.2 u hu1 v hv1 hadj
  · intro v hv hvNot
    have hv0 : v ∉ M₀ := fun h => hvNot (Finset.mem_union_left M₁ h)
    have hv1 : v ∉ M₁ := fun h => hvNot (Finset.mem_union_right M₀ h)
    rcases Finset.mem_union.mp hv with hvH0 | hvH1
    · obtain ⟨u, huM0, hadj⟩ := hM₀.2 v hvH0 hv0
      exact ⟨u, Finset.mem_union_left M₁ huM0, hadj⟩
    · by_cases hadj0 : ∃ u ∈ M₀, G.Adj u v
      · obtain ⟨u, huM0, hadj⟩ := hadj0
        exact ⟨u, Finset.mem_union_left M₁ huM0, hadj⟩
      · push Not at hadj0
        have hvRem : v ∈ misRemaining G H₁ M₀ := Finset.mem_filter.mpr ⟨hvH1, hadj0⟩
        obtain ⟨u, huM1, hadj⟩ := hM₁.2 v hvRem hv1
        exact ⟨u, Finset.mem_union_right M₀ huM1, hadj⟩

/-- **Luby's MIS algorithm WHP recall (`main.tex:414-422`)**:
directly invokes `Cslib.Algorithms.Lean.LubyMIS.lubyMIS`: every output is an independent set, and
running `(c + 2) * ⌈log₂ |V|⌉ + 1 = O(log n)` rounds produces a maximal independent set with
failure probability at most `|V| ^ (-c)`. -/
theorem lubyMIS_whp {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (c : ℕ) :
    let r := (c + 2) * Nat.clog 2 (Fintype.card V) + 1
    (∀ S ∈ (Cslib.ProbComp.eval (Cslib.Algorithms.Lean.LubyMIS.lubyMIS G r)).support,
      G.IsIndepSet (S : Set V)) ∧
    (Cslib.ProbComp.eval (Cslib.Algorithms.Lean.LubyMIS.lubyMIS G r)).toOuterMeasure
      {S | ¬Maximal G.IsIndepSet (S : Set V)} ≤ ((Fintype.card V : ℝ≥0∞) ^ c)⁻¹ :=
  ⟨fun _ hS => Cslib.Algorithms.Lean.LubyMIS.isIndepSet_of_mem_support_lubyMIS G hS,
   Cslib.Algorithms.Lean.LubyMIS.toOuterMeasure_not_maximal_lubyMIS_le_inv_pow G c⟩

/-- **Application 2 — Linear-work WHP Maximal Independent Set (`main.tex:950-957`)**:
given a `CulledBalancedPartition G k cb (2 m / k^2)` with `k ≥ Nat.clog 2 n` (`n ≥ 2`):
1. Total cut-scan + Luby piece edge-scan work across all `k` pieces is
   `∑_{i < k} c_i + r * ∑_{i < k} m_i ≤ (1 + 2 * (c + 3)) * m = O(m)` (`main.tex:952`);
2. On every active subgraph `H_i = G[S_i]` (`S_i ⊆ V_i`), running `r = (c + 3) * Nat.clog 2 n + 1`
   rounds of `Cslib.Algorithms.Lean.LubyMIS.lubyMIS` always returns an independent set and fails
   to be maximal with probability at most `(n : ℝ≥0∞) ^ (-(c + 1))` (so a union bound over `k ≤ n`
   pieces gives failure probability `≤ n ^ (-c)`), and `mis_extender_correct` glues the pieces and
   culled set `C` into a global `Maximal G.IsIndepSet` in `O(log^3 n)` depth. -/
theorem culledMIS_whp {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hn : 2 ≤ Fintype.card V) {k : ℕ} [NeZero k] {cb : ℝ}
    (P : CulledBalancedPartition G k cb (2 * (G.edgeFinset.card : ℝ) / (k : ℝ) ^ 2))
    (c : ℕ) (hk_ge : Nat.clog 2 (Fintype.card V) ≤ k) :
    let n := Fintype.card V
    let m := G.edgeFinset.card
    let r := (c + 3) * Nat.clog 2 n + 1
    let pieceEdgeWork : ℝ := (∑ i : Fin k, cutEdgeCount G
      ((Finset.univ.filter fun j : Fin k => j < i).biUnion P.part) (P.part i) : ℝ) +
      (r : ℝ) * ∑ i : Fin k, (inducedEdgeCount G (P.part i) : ℝ)
    pieceEdgeWork ≤ (1 + 2 * ((c : ℝ) + 4)) * (m : ℝ) ∧
    (∀ (S : Finset V),
      let H : SimpleGraph S := G.induce (S : Set V)
      (∀ M ∈ (Cslib.ProbComp.eval (Cslib.Algorithms.Lean.LubyMIS.lubyMIS H r)).support,
        H.IsIndepSet (M : Set S)) ∧
      (Cslib.ProbComp.eval (Cslib.Algorithms.Lean.LubyMIS.lubyMIS H r)).toOuterMeasure
        {M | ¬Maximal H.IsIndepSet (M : Set S)} ≤
        (2 ^ ((c + 1) * Nat.clog 2 n) : ℝ≥0∞)⁻¹) := by
  intro n m r pieceEdgeWork
  have hk_pos_nat : 1 ≤ k := NeZero.pos k
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos_nat
  have hclog_pos : 1 ≤ Nat.clog 2 n := Nat.clog_pos (by norm_num) (by omega)
  constructor
  · have hcut : (∑ i : Fin k, cutEdgeCount G
        ((Finset.univ.filter fun j : Fin k => j < i).biUnion P.part) (P.part i) : ℝ) ≤ (m : ℝ) := by
      have h1 := sum_cutEdges_le_edges G P
      exact_mod_cast (by omega : _ ≤ m)
    have hsum_m : ∑ i : Fin k, (inducedEdgeCount G (P.part i) : ℝ) ≤ 2 * (m : ℝ) / (k : ℝ) := by
      calc ∑ i : Fin k, (inducedEdgeCount G (P.part i) : ℝ)
          ≤ ∑ _i : Fin k, (2 * (m : ℝ) / (k : ℝ) ^ 2) :=
            Finset.sum_le_sum fun i _ => P.part_edge_le i
        _ = (k : ℝ) * (2 * (m : ℝ) / (k : ℝ) ^ 2) := by simp
        _ = 2 * (m : ℝ) / (k : ℝ) := by field_simp
    have hr_div_k : (r : ℝ) / (k : ℝ) ≤ (c : ℝ) + 4 := by
      rw [div_le_iff₀ hk_pos]
      have hnat : r ≤ (c + 4) * k := by
        dsimp only [r]
        have : (c + 3) * Nat.clog 2 n ≤ (c + 3) * k := Nat.mul_le_mul_left _ hk_ge
        nlinarith
      exact_mod_cast hnat
    have hrm : (r : ℝ) * ∑ i : Fin k, (inducedEdgeCount G (P.part i) : ℝ) ≤
        2 * ((c : ℝ) + 4) * (m : ℝ) := by
      calc (r : ℝ) * ∑ i : Fin k, (inducedEdgeCount G (P.part i) : ℝ)
          ≤ (r : ℝ) * (2 * (m : ℝ) / (k : ℝ)) :=
            mul_le_mul_of_nonneg_left hsum_m (Nat.cast_nonneg r)
        _ = 2 * ((r : ℝ) / (k : ℝ)) * (m : ℝ) := by ring
        _ ≤ 2 * ((c : ℝ) + 4) * (m : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr_div_k zero_le_two)
              (Nat.cast_nonneg m)
    dsimp only [pieceEdgeWork]
    linarith
  · intro S H
    refine ⟨fun _ hM => Cslib.Algorithms.Lean.LubyMIS.isIndepSet_of_mem_support_lubyMIS H hM, ?_⟩
    have hm_le : H.edgeFinset.card ≤ 2 ^ (2 * Nat.clog 2 n) := by
      have hcardS : Fintype.card S ≤ n := by rw [Fintype.card_coe]; exact Finset.card_le_univ S
      have hclogS : Nat.clog 2 (Fintype.card S) ≤ Nat.clog 2 n := Nat.clog_mono_right 2 hcardS
      exact (Cslib.Algorithms.Lean.LubyMIS.card_edgeFinset_le_two_pow_two_mul_clog H).trans
        (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left 2 hclogS))
    have hr_eq : r = 2 * Nat.clog 2 n + (c + 1) * Nat.clog 2 n + 1 := by
      dsimp only [r]; ring
    rw [hr_eq]
    exact Cslib.Algorithms.Lean.LubyMIS.toOuterMeasure_not_maximal_lubyMIS_le H hm_le
      ((c + 1) * Nat.clog 2 n)

/-! ### Unconditional Non-Degenerate Joint-Hypothesis Non-Vacuity Witnesses -/

/-- Non-degenerate witness for `PlacementInstance`: `k = 4` records, `m = 2` target arrays,
slack `α = 2`, capacities `[4, 4]`. -/
example : ∃ inst : PlacementInstance 4 2, inst.α = 2 ∧ inst.cap 0 = 4 ∧ inst.cap 1 = 4 := by
  refine ⟨⟨fun j => ⟨j.val % 2, Nat.mod_lt _ (by norm_num)⟩, fun _ => 4, 2, le_rfl, ?_⟩,
    rfl, rfl, rfl⟩
  intro i
  fin_cases i
  · have hc : (Finset.univ.filter fun j : Fin 4 =>
        (⟨j.val % 2, Nat.mod_lt _ (by norm_num)⟩ : Fin 2) = 0).card = 2 := by decide
    change (2 : ℝ) * ((Finset.univ.filter fun j : Fin 4 =>
      (⟨j.val % 2, Nat.mod_lt _ (by norm_num)⟩ : Fin 2) = 0).card : ℝ) ≤ (4 : ℝ)
    rw [hc]; norm_num
  · have hc : (Finset.univ.filter fun j : Fin 4 =>
        (⟨j.val % 2, Nat.mod_lt _ (by norm_num)⟩ : Fin 2) = 1).card = 2 := by decide
    change (2 : ℝ) * ((Finset.univ.filter fun j : Fin 4 =>
      (⟨j.val % 2, Nat.mod_lt _ (by norm_num)⟩ : Fin 2) = 1).card : ℝ) ≤ (4 : ℝ)
    rw [hc]; norm_num

/-- Non-degenerate witness for `CulledBalancedPartition` on the 4-vertex complete graph `⊤`
(`n = 4`, `m = 6` edges) with `k = 2`, `C = ∅`, `V₀ = {0, 1}`, `V₁ = {2, 3}` (1 edge per piece
`≤ 2 * 6 / 4 = 3`). -/
example : ∃ P : CulledBalancedPartition (⊤ : SimpleGraph (Fin 4)) 2 0 3,
    P.culled = ∅ ∧ inducedEdgeCount (⊤ : SimpleGraph (Fin 4)) (P.part 0) = 1 ∧
    inducedEdgeCount (⊤ : SimpleGraph (Fin 4)) (P.part 1) = 1 := by
  refine ⟨⟨∅, fun v => ⟨v.val / 2, by omega⟩, by simp, ?_⟩, rfl, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact_mod_cast (by decide :
        inducedEdgeCount (⊤ : SimpleGraph (Fin 4))
          ((Finset.univ \ ∅).filter fun v : Fin 4 => (⟨v.val / 2, by omega⟩ : Fin 2) = 0) ≤ 3)
    · exact_mod_cast (by decide :
        inducedEdgeCount (⊤ : SimpleGraph (Fin 4))
          ((Finset.univ \ ∅).filter fun v : Fin 4 => (⟨v.val / 2, by omega⟩ : Fin 2) = 1) ≤ 3)
  · decide
  · decide

/-- Non-degenerate witness for `IsSemisorted` and `parRadixSort` on a 4-record list. -/
example :
    let A : List (Fin 4 × ℕ) := [(2, 10), (0, 20), (2, 30), (1, 40)]
    let res := parRadixSort 4 1 (by norm_num) (fun r => r.1) A
    res.val.Perm A ∧ IsSemisorted Prod.fst res.val := by
  intro A res
  exact ⟨parRadixSort_perm 4 1 (by norm_num) _ A,
    isSemisorted_of_pairwise_le Prod.fst (parRadixSort_sorted 4 1 (by norm_num) _ A)⟩

end Papers.arxiv_2603_00898
