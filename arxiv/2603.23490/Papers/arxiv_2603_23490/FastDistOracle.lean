module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sujoy Bhore, Jonathan Conroy, Arnold
   Filtser, "Dynamic Light Spanners in Doubling Metrics", arXiv:2603.23490,
   https://arxiv.org/abs/2603.23490. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_23490.Recourse

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4 Distance Oracle, Sketch Shortest-Path Solver, Observation 4.6, and Lemma 4.7

This module formalizes the core distance-estimation primitives of Section 4 of Sujoy Bhore,
Jonathan Conroy, and Arnold Filtser, *Dynamic Light Spanners in Doubling Metrics*
(`arXiv:2603.23490`):

* **Definition 4.2**: `IsApprox` (`α`-approximation) and `IsCoarseApprox` (coarse
  `α`-approximation).
* `sketchShortestPath`: explicit Bellman–Ford relaxation over a finite sketch vertex set `V` in
  `|V|^3 + 1` steps, proved equal to `graphDist` on the induced sketch graph.
* **Observation 4.6 (`obs:small-L`)**: `obs_small_L` (if Invariant 2.7 holds below scale `i`,
  then any pair with `dist a b ≤ 2^j` and `j + 2 ≤ i` satisfies `δ_L(a, b) ≤ (1 + 3ε) · dist a b`
  and `δ_L(a, b) = δ_{L[j+2]}(a, b) = δ_{L[i]}(a, b)`).
* Parameters `kappaConst := 5000`, `epsSmall k ε := ε / (3 * kappaConst * (k + 1))`,
  `sketchLevel k ε i`, sketch vertex set `sketchVerts`, sketch weights `sketchWeight`, and
  explicit `estimate` (`fig:update-dists`) with vertex-count and step-count bounds.
* **Lemma 4.7 (`lem:estimate-correct`)**: `lemma_estimate_correct` (adds `i ≤ edgeScale u v + 2`
  to repair `main.tex` Lemma 4.7, whose prose stated `scale ≤ i` while its proof and callers in
  `UpdateDistEstimates` only hold for scales in `{i - 2, i - 1, i}`).
-/

public section

open scoped BigOperators ENNReal

namespace Papers.arxiv_2603_23490

section ApproxDefs

/-- **Definition 4.2 (part 1)**: `dTilde` is an `α`-approximation for `d` if
`d ≤ dTilde ≤ α · d` (`main.tex`, line 506). -/
@[expose] def IsApprox (α : ℝ) (d dTilde : ℝ≥0∞) : Prop :=
  d ≤ dTilde ∧ dTilde ≤ ENNReal.ofReal α * d

/-- **Definition 4.2 (part 2)**: `dTilde` is a *coarse* `α`-approximation for `d` relative to
metric distance `dist_uv` if `d ≤ 2 · dist_uv → d ≤ dTilde ≤ α · d`, and
`2 · dist_uv < d → 2 · dist_uv ≤ dTilde` (`main.tex`, lines 507–513). -/
@[expose] def IsCoarseApprox (α dist_uv : ℝ) (d dTilde : ℝ≥0∞) : Prop :=
  (d ≤ ENNReal.ofReal (2 * dist_uv) → IsApprox α d dTilde) ∧
    (ENNReal.ofReal (2 * dist_uv) < d → ENNReal.ofReal (2 * dist_uv) ≤ dTilde)

theorem isCoarseApprox_mono {α₁ α₂ dist_uv : ℝ} {d dTilde : ℝ≥0∞}
    (hα : α₁ ≤ α₂) (h : IsCoarseApprox α₁ dist_uv d dTilde) :
    IsCoarseApprox α₂ dist_uv d dTilde := by
  refine ⟨fun hle ↦ ⟨(h.1 hle).1, (h.1 hle).2.trans ?_⟩, h.2⟩
  gcongr

theorem isApprox_of_isCoarseApprox {α dist_uv : ℝ} {d dTilde : ℝ≥0∞}
    (h : IsCoarseApprox α dist_uv d dTilde) (hle : d ≤ ENNReal.ofReal (2 * dist_uv)) :
    IsApprox α d dTilde :=
  h.1 hle

theorem isCoarseApprox_of_unchanged {α dist_uv : ℝ} {d₁ d₂ dTilde : ℝ≥0∞}
    (h1 : IsCoarseApprox α dist_uv d₁ dTilde)
    (hunch : d₂ = d₁ ∨ (ENNReal.ofReal (2 * dist_uv) < d₂ ∧ ENNReal.ofReal (2 * dist_uv) < d₁)) :
    IsCoarseApprox α dist_uv d₂ dTilde := by
  rcases hunch with rfl | ⟨hgt2, hgt1⟩
  · exact h1
  · exact ⟨fun hle ↦ (not_lt_of_ge hle hgt2).elim, fun _ ↦ h1.2 hgt1⟩

end ApproxDefs

/-! ### Explicit Finite Sketch Shortest-Path Solver -/

section SketchShortestPath

variable {X : Type*}

/-- Graph induced on a finite vertex set `V` by all finite-weight edges (`w a b < ⊤`). -/
@[expose] def sketchGraph (V : Finset X) (w : X → X → ℝ≥0∞)
    (hw_symm : ∀ a b, w a b = w b a) : SimpleGraph X where
  Adj a b := a ∈ V ∧ b ∈ V ∧ a ≠ b ∧ w a b < ⊤
  symm := ⟨fun _ _ ⟨ha, hb, hne, hlt⟩ ↦ ⟨hb, ha, hne.symm, by rwa [hw_symm]⟩⟩
  loopless := ⟨fun _ ⟨_, _, hne, _⟩ ↦ hne rfl⟩

/-- `Sym2`-lifted edge weight on `sketchGraph`. -/
def sym2Weight (w : X → X → ℝ≥0∞) (hw_symm : ∀ a b, w a b = w b a) : Sym2 X → ℝ≥0∞ :=
  Sym2.lift ⟨w, hw_symm⟩

@[simp]
theorem sym2Weight_mk (w : X → X → ℝ≥0∞) (hw_symm : ∀ a b, w a b = w b a) (a b : X) :
    sym2Weight w hw_symm s(a, b) = w a b := by
  rfl

/-- `m`-round Bellman–Ford shortest-path distance table from source `s` over `V`. -/
noncomputable def bellmanFord [DecidableEq X] (V : Finset X) (w : X → X → ℝ≥0∞) (s : X) :
    ℕ → X → ℝ≥0∞
  | 0, v => if v = s then 0 else ⊤
  | m + 1, v =>
    min (bellmanFord V w s m v) (V.inf fun u ↦ bellmanFord V w s m u + w u v)

/-- Explicit shortest-path computation returning `(distance, stepCount)` with exact cost
`|V|^3 + 1`. -/
noncomputable def sketchShortestPath [DecidableEq X] (V : Finset X) (w : X → X → ℝ≥0∞)
    (s t : X) : ℝ≥0∞ × ℕ :=
  (bellmanFord V w s V.card t, V.card * V.card * V.card + 1)

theorem bellmanFord_le_walkWeightENN [DecidableEq X] (V : Finset X) (w : X → X → ℝ≥0∞)
    (hw_symm : ∀ a b, w a b = w b a) {s v : X} (m : ℕ)
    (p : (sketchGraph V w hw_symm).Walk s v) (hlen : p.length ≤ m) :
    bellmanFord V w s m v ≤ walkWeightENN (sym2Weight w hw_symm) p := by
  induction m generalizing v with
  | zero =>
    have h0 : p.length = 0 := Nat.eq_zero_of_le_zero hlen
    have hsv : s = v := SimpleGraph.Walk.eq_of_length_eq_zero h0
    subst hsv
    simp [bellmanFord]
  | succ m ih =>
    cases hp : p with
    | nil =>
      have h0 : bellmanFord V w s (m + 1) s ≤ bellmanFord V w s m s := min_le_left _ _
      exact h0.trans (ih SimpleGraph.Walk.nil (by simp))
    | cons _ _ =>
      -- Decompose `p` from the back by reversing `p`? Even cleaner: take `p.reverse`!
      -- Actually split off the LAST edge via `p.reverse`!
      generalize hr : p.reverse = r
      cases r with
      | nil =>
        have hlen0 : p.length = 0 := by
          have := congrArg SimpleGraph.Walk.length hr
          rw [SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.length_nil] at this
          exact this
        rw [hp] at hlen0; simp at hlen0
      | @cons _ u _ huv rest =>
        have hp_eq : p = rest.reverse.append huv.symm.toWalk := by
          have hrev := congrArg SimpleGraph.Walk.reverse hr
          simp only [SimpleGraph.Walk.reverse_reverse, SimpleGraph.Walk.reverse_cons] at hrev
          exact hrev
        have hrest_len : rest.reverse.length ≤ m := by
          have hl := congrArg SimpleGraph.Walk.length hp_eq
          simp only [SimpleGraph.Walk.length_append, SimpleGraph.Adj.toWalk,
            SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at hl
          omega
        have huV : u ∈ V := huv.2.1
        have hih := ih rest.reverse hrest_len
        have hstep : bellmanFord V w s (m + 1) v ≤ bellmanFord V w s m u + w u v :=
          (min_le_right _ _).trans (Finset.inf_le huV)
        have hwt : walkWeightENN (sym2Weight w hw_symm) p =
            walkWeightENN (sym2Weight w hw_symm) rest.reverse + w u v := by
          rw [hp_eq, walkWeightENN_append, walkWeightENN_toWalk, sym2Weight_mk]
        rw [← hp, hwt]
        exact hstep.trans (add_le_add hih le_rfl)

theorem graphDist_le_bellmanFord [DecidableEq X] (V : Finset X) (w : X → X → ℝ≥0∞)
    (hw_symm : ∀ a b, w a b = w b a) (hw_self : ∀ a, w a a = 0)
    (s : X) (m : ℕ) :
    ∀ v ∈ V, graphDist (sketchGraph V w hw_symm) (sym2Weight w hw_symm) s v ≤
      bellmanFord V w s m v := by
  induction m with
  | zero =>
    intro v _
    unfold bellmanFord
    split_ifs with h
    · subst h; simp
    · exact le_top
  | succ m ih =>
    intro v hv
    unfold bellmanFord
    refine le_min (ih v hv) (Finset.le_inf fun u hu ↦ ?_)
    by_cases huv : u = v
    · subst huv; rw [hw_self, add_zero]; exact ih u hu
    · by_cases hlt : w u v < ⊤
      · have hadj : (sketchGraph V w hw_symm).Adj u v := ⟨hu, hv, huv, hlt⟩
        have hstep := graphDist_adj_le (sym2Weight w hw_symm) hadj
        rw [sym2Weight_mk] at hstep
        exact (graphDist_triangle _ _ s u v).trans (add_le_add (ih u hu) hstep)
      · have htop : w u v = ⊤ := top_le_iff.mp (le_of_not_gt hlt)
        rw [htop, add_top]; exact le_top

/-- Exactness of `sketchShortestPath`: for `t ∈ V`, `(sketchShortestPath V w s t).1` equals
`graphDist (sketchGraph V w hw_symm) (sym2Weight w hw_symm) s t`. -/
theorem sketchShortestPath_eq_graphDist [DecidableEq X] (V : Finset X) (w : X → X → ℝ≥0∞)
    (hw_symm : ∀ a b, w a b = w b a) (hw_self : ∀ a, w a a = 0)
    {s t : X} (ht : t ∈ V) :
    (sketchShortestPath V w s t).1 =
      graphDist (sketchGraph V w hw_symm) (sym2Weight w hw_symm) s t := by
  refine le_antisymm ?_ (graphDist_le_bellmanFord V w hw_symm hw_self s V.card t ht)
  by_cases hreach : (sketchGraph V w hw_symm).Reachable s t
  · let wReal : Sym2 X → ℝ := fun e ↦ (sym2Weight w hw_symm e).toReal
    have hw_eq : ∀ {a b : X} (q : (sketchGraph V w hw_symm).Walk a b),
        walkWeightENN (fun e ↦ ENNReal.ofReal (wReal e)) q =
          walkWeightENN (sym2Weight w hw_symm) q := by
      intro a b q
      induction q with
      | nil => simp
      | @cons u v z huv rest ih =>
        rw [walkWeightENN_cons, walkWeightENN_cons, ih]
        congr 1
        dsimp [wReal]
        rw [sym2Weight_mk, ENNReal.ofReal_toReal huv.2.2.2.ne]
    obtain ⟨p, hp_path, hp_eq⟩ := exists_isPath_walkWeightENN_eq_graphDist
      (G := sketchGraph V w hw_symm) (P := V) (fun _ _ h ↦ ⟨h.1, h.2.1⟩)
      (w := wReal) (fun _ _ _ ↦ ENNReal.toReal_nonneg) hreach
    have hdist_eq : graphDist (sketchGraph V w hw_symm) (fun e ↦ ENNReal.ofReal (wReal e)) s t =
        graphDist (sketchGraph V w hw_symm) (sym2Weight w hw_symm) s t := by
      refine le_antisymm ?_ ?_
      · exact graphDist_mono_weight _ (fun e he ↦ by
          induction e using Sym2.ind with
          | _ a b =>
            have hab := (sketchGraph V w hw_symm).mem_edgeSet.mp he
            dsimp [wReal]; rw [sym2Weight_mk, ENNReal.ofReal_toReal hab.2.2.2.ne]) s t
      · exact graphDist_mono_weight _ (fun e he ↦ by
          induction e using Sym2.ind with
          | _ a b =>
            have hab := (sketchGraph V w hw_symm).mem_edgeSet.mp he
            dsimp [wReal]; rw [sym2Weight_mk, ENNReal.ofReal_toReal hab.2.2.2.ne]) s t
    have hsupp_sub : p.support.toFinset ⊆ V := by
      have hwalk_sub : ∀ {a b : X} (q : (sketchGraph V w hw_symm).Walk a b),
          b ∈ V → ∀ z ∈ q.support, z ∈ V := by
        intro a b q hb z hz
        induction q with
        | @nil a₀ =>
          have hza : z = a₀ := by simpa using hz
          rwa [hza]
        | @cons u v c huv rest ih =>
          rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
          rcases hz with rfl | hrest
          · exact huv.1
          · exact ih hb hrest
      intro z hz
      exact hwalk_sub p ht z (List.mem_toFinset.mp hz)
    have hp_len : p.length ≤ V.card := by
      have h1 : p.length + 1 = p.support.length := (SimpleGraph.Walk.length_support p).symm
      have h2 : p.support.length = p.support.toFinset.card :=
        (List.toFinset_card_of_nodup hp_path.support_nodup).symm
      have h3 : p.support.toFinset.card ≤ V.card := Finset.card_le_card hsupp_sub
      omega
    rw [← hdist_eq, ← hp_eq, hw_eq p]
    exact bellmanFord_le_walkWeightENN V w hw_symm V.card p hp_len
  · rw [graphDist_eq_top_of_not_reachable _ hreach]
    exact le_top

end SketchShortestPath

/-! ### Observation 4.6 (`obs:small-L`) -/

section ObsSmallL

variable {X : Type*} [MetricSpace X]

/-- **Observation 4.6 (`obs:small-L`)**: suppose `0 < ε ≤ 1 / 4`, `L ≤ netTreeSpanner N ε`,
and Invariant 2.7 (`InvStretchBelow`) holds for all edges of `netTreeSpanner N ε` of scale `< i`.
Then for any `a, b ∈ N.points` and `j : ℕ` with `j + 2 ≤ i` and `dist a b ≤ 2 ^ j`:
1. `geoDist L a b ≤ (1 + 3 * ε) * dist a b` (hence `≤ 2 * dist a b`), and
2. `geoDist L a b = geoDist (edgesBelowScale L (j + 2)) a b = geoDist (edgesBelowScale L i) a b`. -/
theorem obs_small_L {k : ℕ} (N : NetHierarchy X k) {ε : ℝ} (hε0 : 0 < ε) (hε4 : ε ≤ 1 / 4)
    (hbnd : IsBoundedPointSet N.points 1 ((2 : ℝ) ^ k))
    {L : SimpleGraph X} (hLS : L ≤ netTreeSpanner N ε) {i : ℕ}
    (hstretch : InvStretchBelow (netTreeSpanner N ε) L ε i)
    {j : ℕ} (hji : j + 2 ≤ i) {a b : X} (ha : a ∈ N.points) (hb : b ∈ N.points)
    (hdist : dist a b ≤ (2 : ℝ) ^ j) :
    geoDist L a b ≤ ENNReal.ofReal ((1 + 3 * ε) * dist a b) ∧
      geoDist L a b = geoDist (edgesBelowScale L (j + 2)) a b ∧
      geoDist L a b = geoDist (edgesBelowScale L i) a b := by
  let S := netTreeSpanner N ε
  -- Construct `L⁺ := L ⊔ {e ∈ S | i ≤ edgeScale e}` as in `main.tex`, line 654.
  let Lplus : SimpleGraph X :=
    { Adj := fun u v ↦ L.Adj u v ∨ (S.Adj u v ∧ i ≤ edgeScale u v)
      symm := ⟨fun _ _ h ↦ h.elim (fun h1 ↦ Or.inl h1.symm)
        (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h1.symm, by rwa [edgeScale_comm]⟩)⟩
      loopless := ⟨fun _ h ↦ h.elim (fun h1 ↦ h1.ne rfl) (fun h1 ↦ h1.1.ne rfl)⟩ }
  have hL_le_Lp : L ≤ Lplus := fun _ _ h ↦ Or.inl h
  have hLp_le_S : Lplus ≤ S := fun _ _ h ↦ h.elim (fun h1 ↦ hLS h1) And.left
  have hbelow_eq : ∀ m ≤ i, edgesBelowScale Lplus m = edgesBelowScale L m := by
    intro m hm
    ext u v
    simp only [edgesBelowScale_adj_iff, Lplus]
    constructor
    · rintro ⟨hL | ⟨_, hge⟩, hlt⟩
      · exact ⟨hL, hlt⟩
      · omega
    · rintro ⟨hL, hlt⟩; exact ⟨Or.inl hL, hlt⟩
  have hLp_stretch : InvStretch S Lplus ε := by
    intro u v hS hnot
    by_cases hlt : edgeScale u v < i
    · have hnotL : ¬ L.Adj u v := fun h ↦ hnot (Or.inl h)
      have heq : distStar Lplus u v = distStar L u v := by
        rw [distStar_eq_geoDist, distStar_eq_geoDist, hbelow_eq _ hlt.le]
      rw [heq]
      exact hstretch hS hlt hnotL
    · exact (hnot (Or.inr ⟨hS, not_lt.mp hlt⟩)).elim
  have hLp_sp : IsMetricSpanner N.points (1 + 3 * ε) Lplus :=
    invStretch_implies_spanner N hε0 (by linarith) hbnd hLp_le_S hLp_stretch
  have hLp_ab : geoDist Lplus a b ≤ ENNReal.ofReal ((1 + 3 * ε) * dist a b) :=
    hLp_sp.2 a ha b hb
  -- Every edge on a shortest path `p` in `Lplus` has length `≤ (1 + 3ε) · dist a b < 2^(j+1)`,
  -- hence scale `≤ j + 1 < j + 2 ≤ i`, so `p` lies completely inside `edgesBelowScale L (j + 2)`.
  have hreach : Lplus.Reachable a b := by
    rw [← graphDist_lt_top_iff_reachable (w := fun e ↦ ENNReal.ofReal (distWeight e))
      (fun _ _ ↦ ENNReal.ofReal_ne_top)]
    exact lt_of_le_of_lt hLp_ab ENNReal.ofReal_lt_top
  obtain ⟨p, -, hp_eq⟩ := exists_isPath_walkWeightENN_eq_graphDist hLp_sp.1
    (fun _ _ _ ↦ distWeight_nonneg _) hreach
  have hp_len : SimpleGraph.walkLength distWeight p ≤ (1 + 3 * ε) * dist a b := by
    have h1 := walkWeightENN_ofReal_eq (w := distWeight) (fun _ _ _ ↦ distWeight_nonneg _) p
    rw [hp_eq] at h1
    have h2 : ENNReal.ofReal (SimpleGraph.walkLength distWeight p) ≤
        ENNReal.ofReal ((1 + 3 * ε) * dist a b) := h1.symm ▸ hLp_ab
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h2
  have hlift : ∀ {u v : X} (q : Lplus.Walk u v),
      SimpleGraph.walkLength distWeight q ≤ (1 + 3 * ε) * dist a b →
      ∃ q' : (edgesBelowScale L (j + 2)).Walk u v,
        walkWeightENN (fun e ↦ ENNReal.ofReal (distWeight e)) q' =
          walkWeightENN (fun e ↦ ENNReal.ofReal (distWeight e)) q := by
    intro u v q
    induction q with
    | nil => intro _; exact ⟨SimpleGraph.Walk.nil, by simp⟩
    | @cons x y z hxy rest ih =>
      intro hq_le
      rw [SimpleGraph.walkLength_cons, distWeight_mk] at hq_le
      have hrest_nn := SimpleGraph.walkLength_nonneg distWeight
        (fun _ _ _ ↦ distWeight_nonneg _) rest
      have hxy_le : dist x y ≤ (2 : ℝ) ^ (j + 1) := by
        have hpow : (2 : ℝ) ^ (j + 1) = 2 * (2 : ℝ) ^ j := by rw [pow_succ]; ring
        have h2p : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
        nlinarith [dist_nonneg (x := a) (y := b)]
      have hsc_lt : edgeScale x y < j + 2 := by
        have hle := edgeScale_le_iff.mpr hxy_le; omega
      have hxy_L : L.Adj x y := by
        rcases hxy with hL | ⟨_, hge⟩
        · exact hL
        · omega
      obtain ⟨q', hq'⟩ := ih (by linarith [dist_nonneg (x := x) (y := y)])
      have hxy_eb : (edgesBelowScale L (j + 2)).Adj x y := ⟨hxy_L, hsc_lt⟩
      exact ⟨SimpleGraph.Walk.cons hxy_eb q', by
        rw [walkWeightENN_cons, walkWeightENN_cons, hq']⟩
  obtain ⟨p', hp'⟩ := hlift p hp_len
  have hj2_le_Lp : geoDist (edgesBelowScale L (j + 2)) a b ≤ geoDist Lplus a b := by
    change graphDist (edgesBelowScale L (j + 2)) (fun e ↦ ENNReal.ofReal (distWeight e)) a b ≤
      graphDist Lplus (fun e ↦ ENNReal.ofReal (distWeight e)) a b
    rw [← hp_eq, ← hp']
    exact graphDist_le_walkWeightENN _ p'
  have hLp_le_L : geoDist Lplus a b ≤ geoDist L a b := graphDist_anti hL_le_Lp _ a b
  have hL_le_i : geoDist L a b ≤ geoDist (edgesBelowScale L i) a b :=
    graphDist_anti (edgesBelowScale_le L i) _ a b
  have hi_le_j2 : geoDist (edgesBelowScale L i) a b ≤ geoDist (edgesBelowScale L (j + 2)) a b :=
    graphDist_anti (edgesBelowScale_mono hji) _ a b
  have heq1 : geoDist L a b = geoDist (edgesBelowScale L (j + 2)) a b :=
    le_antisymm (hL_le_i.trans hi_le_j2) (hj2_le_Lp.trans hLp_le_L)
  have heq2 : geoDist L a b = geoDist (edgesBelowScale L i) a b :=
    le_antisymm hL_le_i (hi_le_j2.trans (hj2_le_Lp.trans hLp_le_L))
  exact ⟨(heq1 ▸ hj2_le_Lp).trans hLp_ab, heq1, heq2⟩

end ObsSmallL

/-! ### Sketch Parameters, `estimate`, and Lemma 4.7 (`lem:estimate-correct`) -/

section EstimateAndLemma47

variable {X : Type*} [MetricSpace X]

/-- Accumulation constant `κ = 5000 ≥ 1024 / 3` (`main.tex`, line 519). -/
@[expose] def kappaConst : ℝ := 5000

theorem kappaConst_eq : kappaConst = 5000 :=
  rfl

/-- Fine net-tree spanner parameter `ε_small := ε / (3 · κ · (k + 1))` (`main.tex`, line 519). -/
@[expose] noncomputable def epsSmall (k : ℕ) (ε : ℝ) : ℝ :=
  ε / (3 * kappaConst * ((k + 1 : ℕ) : ℝ))

theorem epsSmall_eq (k : ℕ) (ε : ℝ) :
    epsSmall k ε = ε / (3 * kappaConst * ((k + 1 : ℕ) : ℝ)) :=
  rfl

theorem epsSmall_pos (k : ℕ) {ε : ℝ} (hε : 0 < ε) : 0 < epsSmall k ε := by
  unfold epsSmall kappaConst; positivity

theorem epsSmall_le_eps (k : ℕ) {ε : ℝ} (hε : 0 < ε) : epsSmall k ε ≤ ε := by
  unfold epsSmall kappaConst
  have hden : (1 : ℝ) ≤ 3 * 5000 * ((k + 1 : ℕ) : ℝ) := by
    have : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    linarith
  exact div_le_self hε.le hden

theorem kappa_mul_le_eps_div_three (k : ℕ) {ε : ℝ} (hε : 0 < ε) {i : ℕ} (hi : i ≤ k) :
    kappaConst * (i : ℝ) * epsSmall k ε ≤ ε / 3 := by
  unfold epsSmall kappaConst
  have h1 : (i : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : i ≤ k + 1)
  have hden : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hrew : 5000 * (i : ℝ) * (ε / (3 * 5000 * ((k + 1 : ℕ) : ℝ))) =
      (ε / 3) * ((i : ℝ) / ((k + 1 : ℕ) : ℝ)) := by field_simp
  rw [hrew]
  have hfrac : (i : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ 1 := (div_le_one hden).mpr h1
  nlinarith

/-- Scale offset `gap_small := ⌈log₂ ⌈8 · c_{ε_small}⌉⌉` used to select the sketch net level
`i' = i - gap_small`. -/
noncomputable def sketchGap (k : ℕ) (ε : ℝ) : ℕ :=
  Nat.clog 2 ⌈8 * netSpannerConst (epsSmall k ε)⌉₊

/-- Sketch net level `i' = i - sketchGap k ε` (`≤ i ≤ k`), matching `max(0, log(ε_small · 2^i))`
in `fig:update-dists` up to the constant factor `8 · c_{ε_small}`. -/
noncomputable def sketchLevel (k : ℕ) (ε : ℝ) (i : ℕ) : ℕ :=
  i - sketchGap k ε

private theorem two_pow_sketchGap_bounds (k : ℕ) {ε : ℝ} (hε0 : 0 < ε) (hε4 : ε ≤ 1 / 4) :
    8 * netSpannerConst (epsSmall k ε) ≤ (2 : ℝ) ^ sketchGap k ε ∧
      (2 : ℝ) ^ sketchGap k ε < 16 * netSpannerConst (epsSmall k ε) ∧
      8 ≤ sketchGap k ε := by
  set c := netSpannerConst (epsSmall k ε)
  have heps_pos : 0 < epsSmall k ε := epsSmall_pos k hε0
  have heps_small : epsSmall k ε ≤ 1 / 60000 := by
    unfold epsSmall kappaConst
    have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    have hden : (15000 : ℝ) ≤ 3 * 5000 * ((k + 1 : ℕ) : ℝ) := by nlinarith
    have h1 : ε / (3 * 5000 * ((k + 1 : ℕ) : ℝ)) ≤ (1 / 4) / 15000 :=
      div_le_div₀ (by norm_num) hε4 (by norm_num) hden
    linarith
  have hc_ge : (960000 : ℝ) ≤ c := by
    dsimp [c]; rw [netSpannerConst_eq]
    have h1 : (960000 : ℝ) ≤ 16 / epsSmall k ε := by
      rw [le_div_iff₀ heps_pos]; linarith
    linarith
  have hlo : 8 * c ≤ (2 : ℝ) ^ sketchGap k ε := by
    have h1 : 8 * c ≤ (⌈8 * c⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈8 * c⌉₊ : ℝ) ≤ (2 : ℝ) ^ sketchGap k ε := by
      exact_mod_cast Nat.le_pow_clog (by norm_num : 1 < 2) ⌈8 * c⌉₊
    linarith
  have hceil_gt256 : 256 < ⌈8 * c⌉₊ := by
    have h1 : (256 : ℝ) < (⌈8 * c⌉₊ : ℝ) := lt_of_lt_of_le (by linarith) (Nat.le_ceil _)
    exact_mod_cast h1
  have hgap8 : 8 ≤ sketchGap k ε := by
    by_contra hlt; push Not at hlt
    have hpow : 2 ^ sketchGap k ε ≤ 2 ^ 8 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hle := Nat.le_pow_clog (by norm_num : 1 < 2) ⌈8 * c⌉₊
    change ⌈8 * c⌉₊ ≤ 2 ^ sketchGap k ε at hle
    norm_num at hpow; omega
  have hhi : (2 : ℝ) ^ sketchGap k ε < 16 * c := by
    have hpred := Nat.pow_pred_clog_lt_self (b := 2) (by omega : 1 < ⌈8 * c⌉₊)
    have hle_p : 2 ^ (sketchGap k ε - 1) ≤ ⌈8 * c⌉₊ - 1 := Nat.le_sub_one_of_lt hpred
    have h1 : ((⌈8 * c⌉₊ - 1 : ℕ) : ℝ) < 8 * c := by
      rw [Nat.cast_sub (by omega : 1 ≤ ⌈8 * c⌉₊), Nat.cast_one]
      linarith [Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ 8 * c)]
    have h2 : (2 : ℝ) ^ (sketchGap k ε - 1) < 8 * c :=
      lt_of_le_of_lt (by exact_mod_cast hle_p) h1
    have heq : sketchGap k ε = (sketchGap k ε - 1) + 1 := by omega
    conv_lhs => rw [heq, pow_succ]
    linarith
  exact ⟨hlo, hhi, hgap8⟩

/-- Sketch vertex set `V(H) = N_{i'} ∩ B(x, 7 · 2^i)` (`fig:update-dists`, line 614). -/
noncomputable def sketchVerts {k : ℕ} (N : NetHierarchy X k) (ε : ℝ) (x : X)
    (i : Fin (k + 1)) : Finset X := by
  classical
  let i' : Fin (k + 1) := ⟨sketchLevel k ε i.1, by unfold sketchLevel; omega⟩
  exact (N.level i').filter fun y ↦ dist y x ≤ 7 * (2 : ℝ) ^ i.1

/-- Packing bound on the sketch vertex count `|V(H)| ≤ (896 · c_{ε_small})^d`. -/
theorem card_sketchVerts_le {d k : ℕ} (hd : HasDoublingDim X d) (N : NetHierarchy X k)
    {ε : ℝ} (hε0 : 0 < ε) (hε4 : ε ≤ 1 / 4)
    (hbnd : IsBoundedPointSet N.points 1 ((2 : ℝ) ^ k)) (x : X) (i : Fin (k + 1)) :
    ((sketchVerts N ε x i).card : ℝ) ≤ (896 * netSpannerConst (epsSmall k ε)) ^ d := by
  classical
  unfold sketchVerts
  dsimp only
  let i' : Fin (k + 1) := ⟨sketchLevel k ε i.1, by unfold sketchLevel; omega⟩
  have hsub_le : i.1 - i'.1 ≤ sketchGap k ε := by dsimp [i', sketchLevel]; omega
  have hrad : 7 * (2 : ℝ) ^ i.1 = (7 * (2 : ℝ) ^ (i.1 - i'.1)) * (2 : ℝ) ^ i'.1 := by
    rw [mul_assoc, ← pow_add, Nat.sub_add_cancel (by dsimp [i', sketchLevel]; omega)]
  rw [hrad]
  have hα : 1 ≤ 7 * (2 : ℝ) ^ (i.1 - i'.1) := by
    have : (1 : ℝ) ≤ (2 : ℝ) ^ (i.1 - i'.1) := one_le_pow₀ (by norm_num)
    linarith
  have hpack := packing_bound hd (N.level i') (by positivity : (0 : ℝ) < (2 : ℝ) ^ i'.1)
    hα (N.level_sep hbnd i') x
  refine hpack.trans (pow_le_pow_left₀ (by positivity) ?_ d)
  have hgap := (two_pow_sketchGap_bounds k hε0 hε4).2.1
  have hpow : (2 : ℝ) ^ (i.1 - i'.1) ≤ (2 : ℝ) ^ sketchGap k ε :=
    pow_le_pow_right₀ (by norm_num) hsub_le
  linarith

/-- Symmetric weight matrix `w_H(a, b)` of the sketch graph `H` (`fig:update-dists`, lines 615–620):
- `0` on the diagonal `a = b`,
- `dist a b` for `L`-edges of scale `i - 1` or `i - 2`,
- `est_L a b` for `S_small`-edges of scale `≤ i - 3` (`edgeScale a b + 3 ≤ i`),
- `⊤` otherwise. -/
noncomputable def sketchWeight {k : ℕ} (N : NetHierarchy X k) (L : SimpleGraph X)
    (ε : ℝ) (est_L : X → X → ℝ≥0∞) (i : ℕ) (a b : X) : ℝ≥0∞ := by
  classical
  exact if a = b then 0
    else if edgeScale a b < i ∧ i ≤ edgeScale a b + 2 then
      if L.Adj a b then ENNReal.ofReal (dist a b) else ⊤
    else if edgeScale a b + 3 ≤ i then
      if (netTreeSpanner N (epsSmall k ε)).Adj a b then est_L a b else ⊤
    else ⊤

theorem sketchWeight_self {k : ℕ} (N : NetHierarchy X k) (L : SimpleGraph X)
    (ε : ℝ) (est_L : X → X → ℝ≥0∞) (i : ℕ) (a : X) :
    sketchWeight N L ε est_L i a a = 0 := by
  classical
  simp [sketchWeight]

theorem sketchWeight_comm {k : ℕ} (N : NetHierarchy X k) (L : SimpleGraph X)
    (ε : ℝ) {est_L : X → X → ℝ≥0∞} (hest : ∀ a b, est_L a b = est_L b a)
    (i : ℕ) (a b : X) :
    sketchWeight N L ε est_L i a b = sketchWeight N L ε est_L i b a := by
  classical
  unfold sketchWeight
  by_cases hab : a = b
  · subst hab; simp
  · have hba : b ≠ a := Ne.symm hab
    simp only [hab, hba, ↓reduceIte, edgeScale_comm a b, L.adj_comm a b, dist_comm a b,
      (netTreeSpanner N (epsSmall k ε)).adj_comm a b, hest a b]

/-- **Explicit `DS.Estimate(u, v, i)` subroutine** (`fig:update-dists`): builds the sketch vertex
set `V(H) = N_{i'} ∩ B(x, 7 · 2^i)` and runs `sketchShortestPath` on `(V(H), sketchWeight)`,
returning `(estimatedDist, stepCount)` with cost `|V(H)|^3 + 1`. -/
noncomputable def estimate [DecidableEq X] {k : ℕ} (N : NetHierarchy X k) (L : SimpleGraph X)
    (ε : ℝ) (est_L : X → X → ℝ≥0∞) (x : X) (u v : X) (i : Fin (k + 1)) : ℝ≥0∞ × ℕ :=
  let V := sketchVerts N ε x i
  let w := sketchWeight N L ε est_L i.1
  sketchShortestPath V w u v

theorem estimate_cost_le [DecidableEq X] {d k : ℕ} (hd : HasDoublingDim X d)
    (N : NetHierarchy X k) (L : SimpleGraph X) {ε : ℝ} (hε0 : 0 < ε) (hε4 : ε ≤ 1 / 4)
    (hbnd : IsBoundedPointSet N.points 1 ((2 : ℝ) ^ k))
    (est_L : X → X → ℝ≥0∞) (x u v : X) (i : Fin (k + 1)) :
    ((estimate N L ε est_L x u v i).2 : ℝ) ≤
      (896 * netSpannerConst (epsSmall k ε)) ^ (3 * d) + 1 := by
  unfold estimate sketchShortestPath
  dsimp only
  push_cast
  have hcard := card_sketchVerts_le hd N hε0 hε4 hbnd x i
  have hnn : (0 : ℝ) ≤ (sketchVerts N ε x i).card := Nat.cast_nonneg _
  have hc0 : (0 : ℝ) ≤ 896 * netSpannerConst (epsSmall k ε) := by
    linarith [four_lt_netSpannerConst (epsSmall_pos k hε0)]
  have h3 : ((sketchVerts N ε x i).card : ℝ) * ((sketchVerts N ε x i).card : ℝ) *
      ((sketchVerts N ε x i).card : ℝ) ≤
      (896 * netSpannerConst (epsSmall k ε)) ^ (3 * d) := by
    have hpow : (896 * netSpannerConst (epsSmall k ε)) ^ d *
        (896 * netSpannerConst (epsSmall k ε)) ^ d *
        (896 * netSpannerConst (epsSmall k ε)) ^ d =
        (896 * netSpannerConst (epsSmall k ε)) ^ (3 * d) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    rw [← hpow]
    exact mul_le_mul (mul_le_mul hcard hcard hnn (by positivity)) hcard hnn (by positivity)
  linarith

theorem estimate_comm [DecidableEq X] {k : ℕ} (N : NetHierarchy X k) (L : SimpleGraph X)
    (ε : ℝ) {est_L : X → X → ℝ≥0∞} (hest_symm : ∀ a b, est_L a b = est_L b a)
    (x : X) (i : Fin (k + 1)) {u v : X}
    (hu : u ∈ sketchVerts N ε x i) (hv : v ∈ sketchVerts N ε x i) :
    (estimate N L ε est_L x u v i).1 = (estimate N L ε est_L x v u i).1 := by
  unfold estimate
  dsimp only
  rw [sketchShortestPath_eq_graphDist _ _ (sketchWeight_comm N L ε hest_symm i.1)
    (sketchWeight_self N L ε est_L i.1) hv,
    sketchShortestPath_eq_graphDist _ _ (sketchWeight_comm N L ε hest_symm i.1)
    (sketchWeight_self N L ε est_L i.1) hu, graphDist_comm]

theorem mem_sketchVerts_of_sparseSmall_adj {k : ℕ} (N : NetHierarchy X k) {ε : ℝ}
    (hε0 : 0 < ε) (hε4 : ε ≤ 1 / 4) (hbnd : IsBoundedPointSet N.points 1 ((2 : ℝ) ^ k))
    (x : X) (i : Fin (k + 1)) {u v : X}
    (huv : (netTreeSpanner N (epsSmall k ε)).Adj u v) (hsc_lo : i.1 ≤ edgeScale u v + 2)
    (hux : dist u x ≤ 4 * (2 : ℝ) ^ i.1) (hvx : dist v x ≤ 4 * (2 : ℝ) ^ i.1) :
    u ∈ sketchVerts N ε x i ∧ v ∈ sketchVerts N ε x i := by
  classical
  let i' : Fin (k + 1) := ⟨sketchLevel k ε i.1, by unfold sketchLevel; omega⟩
  have hgap := two_pow_sketchGap_bounds k hε0 hε4
  have hlvl : u ∈ N.level i' ∧ v ∈ N.level i' := by
    refine netTreeSpanner_adj_mem_level_of_mul_lt N huv ?_
    by_cases hi'0 : i'.1 = 0
    · exact Or.inl hi'0
    · right
      have h1 : 1 ≤ dist u v := hbnd.1 u (netTreeSpanner_adj_mem_points N huv).1
        v (netTreeSpanner_adj_mem_points N huv).2 huv.1
      have hdist_gt : (2 : ℝ) ^ edgeScale u v / 2 < dist u v := half_two_pow_edgeScale_lt_dist h1
      have hpow_ab : (2 : ℝ) ^ i.1 / 8 ≤ (2 : ℝ) ^ edgeScale u v / 2 := by
        have h1' : (2 : ℝ) ^ i.1 ≤ (2 : ℝ) ^ (edgeScale u v + 2) :=
          pow_le_pow_right₀ (by norm_num) hsc_lo
        have h2' : (2 : ℝ) ^ (edgeScale u v + 2) = 4 * (2 : ℝ) ^ edgeScale u v := by
          rw [pow_add]; norm_num; ring
        linarith
      have hpow_gap : (2 : ℝ) ^ sketchGap k ε * (2 : ℝ) ^ (i'.1 - 1) = (2 : ℝ) ^ i.1 / 2 := by
        have hexp : sketchGap k ε + (i'.1 - 1) + 1 = i.1 := by
          dsimp only [i'] at hi'0 ⊢; unfold sketchLevel at hi'0 ⊢; omega
        rw [← pow_add]
        have : (2 : ℝ) ^ i.1 = (2 : ℝ) ^ (sketchGap k ε + (i'.1 - 1)) * 2 := by
          rw [← hexp, pow_succ]
        linarith
      have hmul : netSpannerConst (epsSmall k ε) * (2 : ℝ) ^ (i'.1 - 1) ≤ (2 : ℝ) ^ i.1 / 16 := by
        have hle := mul_le_mul_of_nonneg_right hgap.1
          (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (i'.1 - 1))
        linarith
      have h2i_pos : (0 : ℝ) < (2 : ℝ) ^ i.1 := by positivity
      linarith
  have h2i_pos : (0 : ℝ) < (2 : ℝ) ^ i.1 := by positivity
  exact ⟨Finset.mem_filter.mpr ⟨hlvl.1, by linarith⟩, Finset.mem_filter.mpr ⟨hlvl.2, by linarith⟩⟩

/-- Generic walk decomposition into short (`< τ`) subpaths and long (`≥ τ`) single edges, with
every pair of consecutive segments having combined weight `≥ τ`. -/
private theorem exists_walk_decomp {G : SimpleGraph X} (τ : ℝ)
    {u v : X} (p : G.Walk u v) :
    ∃ segs : List (X × X × ℝ),
      (∀ s ∈ segs, s.1 ∈ p.support ∧ s.2.1 ∈ p.support ∧ 0 ≤ s.2.2 ∧
        geoDist G s.1 s.2.1 ≤ ENNReal.ofReal s.2.2 ∧
        ((G.Adj s.1 s.2.1 ∧ s.2.2 = dist s.1 s.2.1 ∧ τ ≤ s.2.2) ∨ s.2.2 < τ)) ∧
      (segs.map fun s ↦ s.2.2).sum = SimpleGraph.walkLength distWeight p ∧
      (segs = [] → u = v) ∧
      (∀ s rest, segs = s :: rest → s.1 = u) ∧
      (∀ (i : ℕ) (hi : i + 1 < segs.length),
        segs[i].2.1 = segs[i + 1].1 ∧ τ ≤ segs[i].2.2 + segs[i + 1].2.2) ∧
      (∀ hne : segs ≠ [], (segs.getLast hne).2.1 = v) := by
  suffices hstrong : ∀ n : ℕ, ∀ {u v : X} (p : G.Walk u v), p.length ≤ n →
      ∃ segs : List (X × X × ℝ),
        (∀ s ∈ segs, s.1 ∈ p.support ∧ s.2.1 ∈ p.support ∧ 0 ≤ s.2.2 ∧
          geoDist G s.1 s.2.1 ≤ ENNReal.ofReal s.2.2 ∧
          ((G.Adj s.1 s.2.1 ∧ s.2.2 = dist s.1 s.2.1 ∧ τ ≤ s.2.2) ∨ s.2.2 < τ)) ∧
        (segs.map fun s ↦ s.2.2).sum = SimpleGraph.walkLength distWeight p ∧
        (segs = [] → u = v) ∧
        (∀ s rest, segs = s :: rest → s.1 = u) ∧
        (∀ (i : ℕ) (hi : i + 1 < segs.length),
          segs[i].2.1 = segs[i + 1].1 ∧ τ ≤ segs[i].2.2 + segs[i + 1].2.2) ∧
        (∀ hne : segs ≠ [], (segs.getLast hne).2.1 = v) ∧
        (∀ {w : X} (h : G.Adj u w) (r : G.Walk w v), p = SimpleGraph.Walk.cons h r →
          ∃ s rest, segs = s :: rest ∧ dist u w ≤ s.2.2) by
    obtain ⟨segs, h1, h2, h3, h4, h5, h6, _⟩ := hstrong p.length p le_rfl
    exact ⟨segs, h1, h2, h3, h4, h5, h6⟩
  intro n
  induction n with
  | zero =>
    intro u v p hlen
    have h0 : p.length = 0 := Nat.eq_zero_of_le_zero hlen
    have huv : u = v := SimpleGraph.Walk.eq_of_length_eq_zero h0
    subst huv
    cases p with
    | nil =>
      exact ⟨[], by simp, by simp, fun _ ↦ rfl, by simp, by simp, by simp,
        fun _ _ h ↦ by cases h⟩
    | cons _ _ => simp at h0
  | succ n ih =>
    intro u v p hlen
    cases p with
    | nil =>
      exact ⟨[], by simp, by simp, fun _ ↦ rfl, by simp, by simp, by simp,
        fun _ _ h ↦ by cases h⟩
    | @cons _ w _ huw rest =>
      by_cases hlt_all : SimpleGraph.walkLength distWeight (SimpleGraph.Walk.cons huw rest) < τ
      · refine ⟨[(u, v, SimpleGraph.walkLength distWeight (SimpleGraph.Walk.cons huw rest))],
          ?_, by simp, by simp, by intro s _ h; cases h; rfl, by simp, by simp, ?_⟩
        · intro s hs
          rw [List.mem_singleton] at hs; subst hs
          refine ⟨by simp, SimpleGraph.Walk.end_mem_support _,
            SimpleGraph.walkLength_nonneg distWeight (fun _ _ _ ↦ distWeight_nonneg _) _, ?_,
            Or.inr hlt_all⟩
          rw [← walkWeightENN_ofReal_eq (fun _ _ _ ↦ distWeight_nonneg _)]
          exact graphDist_le_walkWeightENN _ _
        · intro w' h' r' heq
          cases heq
          refine ⟨_, [], rfl, ?_⟩
          rw [SimpleGraph.walkLength_cons, distWeight_mk]
          have hnn := SimpleGraph.walkLength_nonneg distWeight
            (fun _ _ _ ↦ distWeight_nonneg _) rest
          linarith
      · push Not at hlt_all
        by_cases hfirst : τ ≤ dist u w
        · obtain ⟨segs', hs'_mem, hs'_sum, hs'_nil, hs'_head, hs'_adj, hs'_last, _⟩ :=
            ih rest (by rw [SimpleGraph.Walk.length_cons] at hlen; omega)
          refine ⟨(u, w, dist u w) :: segs', ?_, ?_, by simp, by intro s _ h; cases h; rfl,
            ?_, ?_, ?_⟩
          · intro s hs
            rw [List.mem_cons] at hs
            rcases hs with rfl | hmem
            · refine ⟨by simp, by simp, dist_nonneg, geoDist_adj_le huw, Or.inl ⟨huw, rfl, hfirst⟩⟩
            · obtain ⟨h1, h2, h3, h4, h5⟩ := hs'_mem s hmem
              exact ⟨List.mem_cons_of_mem _ h1, List.mem_cons_of_mem _ h2, h3, h4, h5⟩
          · rw [List.map_cons, List.sum_cons, hs'_sum, SimpleGraph.walkLength_cons, distWeight_mk]
          · intro j hj
            cases j with
            | zero =>
              have hne_s : segs' ≠ [] := by intro h; simp [h] at hj
              obtain ⟨s₁, r₁, hsc⟩ := List.exists_cons_of_ne_nil hne_s
              have hs₁_u := hs'_head s₁ r₁ hsc
              have hs₁_nn := (hs'_mem s₁ (by simp [hsc])).2.2.1
              subst hsc
              simp only [List.getElem_cons_zero, List.getElem_cons_succ]
              exact ⟨hs₁_u.symm, by linarith⟩
            | succ j' =>
              simp only [List.getElem_cons_succ]
              exact hs'_adj j' (by simp at hj; omega)
          · intro _
            by_cases hnil : segs' = []
            · have hne : w = v := hs'_nil hnil
              subst hnil; simp [hne]
            · rw [List.getLast_cons hnil]
              exact hs'_last hnil
          · intro w' h' r' heq
            cases heq
            exact ⟨(u, w, dist u w), segs', rfl, le_rfl⟩
        · push Not at hfirst
          have hex_cut : ∀ {a b : X} (q : G.Walk a b) (acc : ℝ),
              acc < τ → τ ≤ acc + SimpleGraph.walkLength distWeight q →
              ∃ (z w' : X) (p₁ : G.Walk a z) (hzw : G.Adj z w') (p₂ : G.Walk w' b),
                q = p₁.append (SimpleGraph.Walk.cons hzw p₂) ∧
                acc + SimpleGraph.walkLength distWeight p₁ < τ ∧
                τ ≤ acc + SimpleGraph.walkLength distWeight p₁ + dist z w' := by
            intro a b q
            induction q with
            | nil => intro acc hlt hge; simp at hge; linarith
            | @cons x y c hxy qrest ihq =>
              intro acc hlt hge
              rw [SimpleGraph.walkLength_cons, distWeight_mk] at hge
              by_cases hstep : acc + dist x y < τ
              · obtain ⟨z, w', p₁, hzw, p₂, hqeq, hlt1, hge1⟩ :=
                  ihq (acc + dist x y) hstep (by linarith)
                refine ⟨z, w', SimpleGraph.Walk.cons hxy p₁, hzw, p₂, by rw [hqeq]; rfl, ?_, ?_⟩
                · rw [SimpleGraph.walkLength_cons, distWeight_mk]; linarith
                · rw [SimpleGraph.walkLength_cons, distWeight_mk]; linarith
              · push Not at hstep
                exact ⟨x, y, SimpleGraph.Walk.nil, hxy, qrest, rfl, by simpa using hlt,
                  by simpa using hstep⟩
          have hge_rest : τ ≤ dist u w + SimpleGraph.walkLength distWeight rest := by
            rwa [SimpleGraph.walkLength_cons, distWeight_mk] at hlt_all
          obtain ⟨z, w', p₁, hzw, p₂, hrest_eq, hlt1, hge1⟩ :=
            hex_cut rest (dist u w) hfirst hge_rest
          let p_pre : G.Walk u z := SimpleGraph.Walk.cons huw p₁
          let p_suf : G.Walk z v := SimpleGraph.Walk.cons hzw p₂
          have hp_eq : SimpleGraph.Walk.cons huw rest = p_pre.append p_suf := by
            rw [hrest_eq]; rfl
          have hsuf_len : p_suf.length ≤ n := by
            have hl := congrArg SimpleGraph.Walk.length hp_eq
            rw [SimpleGraph.Walk.length_append] at hl
            have hpre_pos : 1 ≤ p_pre.length := by simp [p_pre]
            omega
          obtain ⟨segs', hs'_mem, hs'_sum, hs'_nil, hs'_head, hs'_adj, hs'_last, hs'_first⟩ :=
            ih p_suf hsuf_len
          have hpre_len_lt : SimpleGraph.walkLength distWeight p_pre < τ := by
            dsimp [p_pre]; rw [SimpleGraph.walkLength_cons, distWeight_mk]; exact hlt1
          have hpre_nn : 0 ≤ SimpleGraph.walkLength distWeight p_pre :=
            SimpleGraph.walkLength_nonneg distWeight (fun _ _ _ ↦ distWeight_nonneg _) p_pre
          obtain ⟨s₁, r₁, hsegs'_eq, hs₁_ge⟩ := hs'_first hzw p₂ rfl
          refine ⟨(u, z, SimpleGraph.walkLength distWeight p_pre) :: segs', ?_, ?_, by simp,
            by intro s _ h; cases h; rfl, ?_, ?_, ?_⟩
          · intro s hs
            rw [List.mem_cons] at hs
            rcases hs with rfl | hmem
            · refine ⟨by simp, ?_, hpre_nn, ?_, Or.inr hpre_len_lt⟩
              · rw [hp_eq, SimpleGraph.Walk.support_append, List.mem_append]
                exact Or.inl p_pre.end_mem_support
              · rw [← walkWeightENN_ofReal_eq (fun _ _ _ ↦ distWeight_nonneg _)]
                exact graphDist_le_walkWeightENN _ p_pre
            · obtain ⟨h1, h2, h3, h4, h5⟩ := hs'_mem s hmem
              have hsub_supp : ∀ a ∈ p_suf.support,
                  a ∈ (SimpleGraph.Walk.cons huw rest).support := by
                intro a ha
                rw [hp_eq, SimpleGraph.Walk.support_append, List.mem_append]
                dsimp [p_suf] at ha ⊢
                rw [List.mem_cons] at ha
                rcases ha with rfl | htl
                · exact Or.inl p_pre.end_mem_support
                · exact Or.inr htl
              exact ⟨hsub_supp _ h1, hsub_supp _ h2, h3, h4, h5⟩
          · rw [List.map_cons, List.sum_cons, hs'_sum, hp_eq, SimpleGraph.walkLength_append]
          · intro j hj
            cases j with
            | zero =>
              have hs₁_u := hs'_head s₁ r₁ hsegs'_eq
              simp only [List.getElem_cons_zero, List.getElem_cons_succ, hsegs'_eq]
              refine ⟨hs₁_u.symm, ?_⟩
              dsimp [p_pre]
              rw [SimpleGraph.walkLength_cons, distWeight_mk]
              linarith
            | succ j' =>
              simp only [List.getElem_cons_succ]
              exact hs'_adj j' (by simp at hj; omega)
          · intro _
            rw [List.getLast_cons (by simp [hsegs'_eq])]
            exact hs'_last (by simp [hsegs'_eq])
          · intro w'' h'' r'' heq
            cases heq
            refine ⟨_, segs', rfl, ?_⟩
            dsimp [p_pre]
            rw [SimpleGraph.walkLength_cons, distWeight_mk]
            have hnn1 := SimpleGraph.walkLength_nonneg distWeight
              (fun _ _ _ ↦ distWeight_nonneg _) p₁
            linarith

/-- Length bound for nonnegative lists whose adjacent pairs each sum to at least `τ`. -/
private theorem list_half_len_mul_le_sum {τ : ℝ} (l : List ℝ)
    (hnn : ∀ a ∈ l, 0 ≤ a)
    (hadj : ∀ (i : ℕ) (hi : i + 1 < l.length), τ ≤ l[i] + l[i + 1]) :
    ((l.length / 2 : ℕ) : ℝ) * τ ≤ l.sum := by
  suffices hstrong : ∀ n : ℕ, ∀ l : List ℝ, l.length ≤ n →
      (∀ a ∈ l, 0 ≤ a) →
      (∀ (i : ℕ) (hi : i + 1 < l.length), τ ≤ l[i] + l[i + 1]) →
      ((l.length / 2 : ℕ) : ℝ) * τ ≤ l.sum by
    exact hstrong l.length l le_rfl hnn hadj
  intro n
  induction n with
  | zero =>
    intro l hlen _ _
    have h0 : l.length = 0 := Nat.eq_zero_of_le_zero hlen
    rw [List.eq_nil_of_length_eq_zero h0]; simp
  | succ n ih =>
    intro l hlen hnn hadj
    match l with
    | [] => simp
    | [a] => simp [hnn a (by simp)]
    | a :: b :: rest =>
      have h0 := hadj 0 (by simp)
      simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h0
      have hih := ih rest (by simp at hlen; omega)
        (fun x hx ↦ hnn x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)))
        (fun i hi ↦ by
          have := hadj (i + 2) (by simp; omega)
          simpa using this)
      have hdiv : (rest.length + 2) / 2 = rest.length / 2 + 1 := by omega
      simp only [List.length_cons, List.sum_cons]
      rw [show rest.length + 1 + 1 = rest.length + 2 by omega, hdiv, Nat.cast_add, Nat.cast_one,
        add_mul, one_mul]
      linarith

/-- Part 1 of Lemma 4.7: every walk in the sketch graph `H` has weight at least the true
`geoDist (edgesBelowScale L i)` distance. -/
private theorem sketch_lower_bound {k : ℕ} (N : NetHierarchy X k) {ε : ℝ}
    (hε0 : 0 < ε) (hε4 : ε ≤ 1 / 4) (hbnd : IsBoundedPointSet N.points 1 ((2 : ℝ) ^ k))
    {L : SimpleGraph X} (hLS : L ≤ netTreeSpanner N ε)
    {i : Fin (k + 1)} (hstretch : InvStretchBelow (netTreeSpanner N ε) L ε i.1)
    {est_L : X → X → ℝ≥0∞} (hest_symm : ∀ a b, est_L a b = est_L b a)
    (hest_ok : ∀ ⦃a b : X⦄, (netTreeSpanner N (epsSmall k ε)).Adj a b →
      edgeScale a b + 3 ≤ i.1 →
      IsApprox (1 + kappaConst * ((i.1 - 1 : ℕ) : ℝ) * epsSmall k ε) (geoDist L a b) (est_L a b))
    (x u v : X) :
    let V := sketchVerts N ε x i
    let w := sketchWeight N L ε est_L i.1
    let H := sketchGraph V w (sketchWeight_comm N L ε hest_symm i.1)
    geoDist (edgesBelowScale L i.1) u v ≤
      graphDist H (sym2Weight w (sketchWeight_comm N L ε hest_symm i.1)) u v := by
  classical
  intro V w H
  by_cases hreachH : H.Reachable u v
  · let wReal : Sym2 X → ℝ :=
      fun e ↦ (sym2Weight w (sketchWeight_comm N L ε hest_symm i.1) e).toReal
    obtain ⟨pH, -, hpH_eq⟩ := exists_isPath_walkWeightENN_eq_graphDist
      (G := H) (P := V) (fun _ _ h ↦ ⟨h.1, h.2.1⟩) (w := wReal)
      (fun _ _ _ ↦ ENNReal.toReal_nonneg) hreachH
    have hdistH_eq : graphDist H (fun e ↦ ENNReal.ofReal (wReal e)) u v =
        graphDist H (sym2Weight w (sketchWeight_comm N L ε hest_symm i.1)) u v := by
      refine le_antisymm ?_ ?_ <;>
      exact graphDist_mono_weight H (fun e he ↦ by
        induction e using Sym2.ind with
        | _ a b =>
          have hab := H.mem_edgeSet.mp he
          dsimp [wReal]; rw [sym2Weight_mk, ENNReal.ofReal_toReal hab.2.2.2.ne]) u v
    have hstep : ∀ {a b : X}, H.Adj a b →
        geoDist (edgesBelowScale L i.1) a b ≤ ENNReal.ofReal (wReal s(a, b)) := by
      intro a b hab
      have hlt_top := hab.2.2.2
      have hne := hab.2.2.1
      have hw_eq : ENNReal.ofReal (wReal s(a, b)) = w a b := by
        dsimp [wReal]; rw [sym2Weight_mk, ENNReal.ofReal_toReal hlt_top.ne]
      rw [hw_eq]
      dsimp [w] at hlt_top ⊢; unfold sketchWeight at hlt_top ⊢
      simp only [hne, ↓reduceIte] at hlt_top ⊢
      split_ifs at hlt_top ⊢ with h1 h2 h3 h4
      · refine (graphDist_adj_le (G := edgesBelowScale L i.1)
          (w := fun e ↦ ENNReal.ofReal (distWeight e)) ⟨h2, h1.1⟩).trans ?_
        rw [distWeight_mk]
      · exact (lt_irrefl ⊤ hlt_top).elim
      · have hobs := obs_small_L N hε0 hε4 hbnd hLS hstretch (j := edgeScale a b) (by omega)
          (netTreeSpanner_adj_mem_points N h4).1 (netTreeSpanner_adj_mem_points N h4).2
          (dist_le_two_pow_edgeScale a b)
        rw [← hobs.2.2]
        exact (hest_ok h4 h3).1
      · exact (lt_irrefl ⊤ hlt_top).elim
      · exact (lt_irrefl ⊤ hlt_top).elim
    have hwalk_lb : ∀ {a b : X} (q : H.Walk a b),
        geoDist (edgesBelowScale L i.1) a b ≤
          walkWeightENN (fun e ↦ ENNReal.ofReal (wReal e)) q := by
      intro a b q
      induction q with
      | nil => simp
      | @cons c d e hcd rest ih =>
        rw [walkWeightENN_cons]
        exact (graphDist_triangle _ _ c d e).trans (add_le_add (hstep hcd) ih)
    rw [← hdistH_eq, ← hpH_eq]
    exact hwalk_lb pH
  · rw [graphDist_eq_top_of_not_reachable _ hreachH]; exact le_top

omit [MetricSpace X] in
/-- Triangle-inequality telescope along a snapped segment chain in a weighted graph. -/
private theorem chain_graphDist_sum {G : SimpleGraph X} (w : Sym2 X → ℝ≥0∞)
    (snap : X → X) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    ∀ (l : List (X × X × ℝ)) (a b : X),
      (∀ s ∈ l, graphDist G w (snap s.1) (snap s.2.1) ≤ ENNReal.ofReal (α * s.2.2 + β)) →
      (∀ s ∈ l, 0 ≤ s.2.2) →
      (l = [] → a = b) →
      (∀ s rest, l = s :: rest → s.1 = a) →
      (∀ (j : ℕ) (hj : j + 1 < l.length), l[j].2.1 = l[j + 1].1) →
      (∀ hne : l ≠ [], (l.getLast hne).2.1 = b) →
      graphDist G w (snap a) (snap b) ≤
        ENNReal.ofReal (α * (l.map fun s ↦ s.2.2).sum + (l.length : ℝ) * β) := by
  intro l
  induction l with
  | nil =>
    intro a b _ _ hnil _ _ _
    rw [hnil rfl, graphDist_self]; exact zero_le
  | cons s rest ih =>
    intro a b hbnd_l hnn_l _ hhead hadj_l hlast
    have hsa : s.1 = a := hhead s rest rfl
    subst hsa
    have h1 := hbnd_l s List.mem_cons_self
    have hrest_bnd : graphDist G w (snap s.2.1) (snap b) ≤
        ENNReal.ofReal (α * (rest.map fun s ↦ s.2.2).sum + (rest.length : ℝ) * β) := by
      by_cases hrc : rest = []
      · have hsb : s.2.1 = b := by simpa [hrc] using hlast (by simp)
        rw [hsb, graphDist_self]; exact zero_le
      · refine ih s.2.1 b (fun t ht ↦ hbnd_l t (List.mem_cons_of_mem _ ht))
          (fun t ht ↦ hnn_l t (List.mem_cons_of_mem _ ht))
          (fun h ↦ (hrc h).elim)
          (fun t _ hteq ↦ by
            have h0 := hadj_l 0 (by simp [hteq])
            simp only [List.getElem_cons_zero, List.getElem_cons_succ, hteq] at h0
            exact h0.symm)
          (fun j hj ↦ by
            have h := hadj_l (j + 1) (by simp only [List.length_cons]; omega)
            simp only [List.getElem_cons_succ] at h
            exact h)
          (fun _ ↦ by
            have hgl := hlast (by simp)
            rwa [List.getLast_cons hrc] at hgl)
    have hs_nn : 0 ≤ s.2.2 := hnn_l s List.mem_cons_self
    have hrest_nn : 0 ≤ (rest.map fun s ↦ s.2.2).sum :=
      List.sum_nonneg fun r hr ↦ by
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
        exact hnn_l t (List.mem_cons_of_mem _ ht)
    refine (graphDist_triangle G w (snap s.1) (snap s.2.1) (snap b)).trans
      ((add_le_add h1 hrest_bnd).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    ring_nf; rfl

/-- **Lemma 4.7 (`lem:estimate-correct`)**: under the inductive hypotheses at scale `i`
(`0 < ε ≤ 1 / 4`, `L ≤ S`, Invariant 2.7 holds for scales `< i`, and `est_L` is a symmetric
`(1 + κ · (i - 1) · ε_small)`-approximation of `geoDist L` for all `S_small`-edges of scale
`≤ i - 3`), for any edge `(u, v)` of `S_small` with `i ≤ edgeScale u v + 2`,
`edgeScale u v ≤ i`, and `u, v ∈ B(x, 4 · 2^i)`, `(estimate N L ε est_L x u v i).1` is a
coarse `(1 + κ · i · ε_small)`-approximation for `geoDist (edgesBelowScale L i) u v`.

Note on source repair: `main.tex` Lemma 4.7 states `scale ≤ i` in prose, but its proof and
callers in `UpdateDistEstimates` only hold for scales in `{i - 2, i - 1, i}` (since `u, v ∈ N_{i'}`
and `dist u v = Ω(2^i)` are required). The hypothesis `huv_sc_lo : i.1 ≤ edgeScale u v + 2`
makes this lower scale condition explicit without weakening downstream Lemma 4.4 or Theorem 1.2. -/
theorem lemma_estimate_correct [DecidableEq X] {k : ℕ} (N : NetHierarchy X k) {ε : ℝ}
    (hε0 : 0 < ε) (hε4 : ε ≤ 1 / 4) (hbnd : IsBoundedPointSet N.points 1 ((2 : ℝ) ^ k))
    {L : SimpleGraph X} (hLS : L ≤ netTreeSpanner N ε)
    {i : Fin (k + 1)} (hstretch : InvStretchBelow (netTreeSpanner N ε) L ε i.1)
    {est_L : X → X → ℝ≥0∞} (hest_symm : ∀ a b, est_L a b = est_L b a)
    (hest_ok : ∀ ⦃a b : X⦄, (netTreeSpanner N (epsSmall k ε)).Adj a b →
      edgeScale a b + 3 ≤ i.1 →
      IsApprox (1 + kappaConst * ((i.1 - 1 : ℕ) : ℝ) * epsSmall k ε) (geoDist L a b) (est_L a b))
    {x u v : X} (huv_Ssmall : (netTreeSpanner N (epsSmall k ε)).Adj u v)
    (huv_sc_lo : i.1 ≤ edgeScale u v + 2) (huv_sc_hi : edgeScale u v ≤ i.1)
    (hux : dist u x ≤ 4 * (2 : ℝ) ^ i.1) (hvx : dist v x ≤ 4 * (2 : ℝ) ^ i.1) :
    IsCoarseApprox (1 + kappaConst * (i.1 : ℝ) * epsSmall k ε) (dist u v)
      (geoDist (edgesBelowScale L i.1) u v) (estimate N L ε est_L x u v i).1 := by
  classical
  let V := sketchVerts N ε x i
  let w := sketchWeight N L ε est_L i.1
  let H := sketchGraph V w (sketchWeight_comm N L ε hest_symm i.1)
  let i' : Fin (k + 1) := ⟨sketchLevel k ε i.1, by unfold sketchLevel; omega⟩
  have hgap := two_pow_sketchGap_bounds k hε0 hε4
  have heps_pos : 0 < epsSmall k ε := epsSmall_pos k hε0
  have heps_le : epsSmall k ε ≤ ε := epsSmall_le_eps k hε0
  have hS_le_Ssmall : netTreeSpanner N ε ≤ netTreeSpanner N (epsSmall k ε) :=
    netTreeSpanner_mono_eps N heps_pos heps_le
  obtain ⟨huV, hvV⟩ := mem_sketchVerts_of_sparseSmall_adj N hε0 hε4 hbnd x i huv_Ssmall
    huv_sc_lo hux hvx
  have hu_lvl : u ∈ N.level i' := (Finset.mem_filter.mp huV).1
  have hv_lvl : v ∈ N.level i' := (Finset.mem_filter.mp hvV).1
  have hest_eq : (estimate N L ε est_L x u v i).1 =
      graphDist H (sym2Weight w (sketchWeight_comm N L ε hest_symm i.1)) u v :=
    sketchShortestPath_eq_graphDist V w (sketchWeight_comm N L ε hest_symm i.1)
      (sketchWeight_self N L ε est_L i.1) hvV
  rw [hest_eq]
  have hlower := sketch_lower_bound N hε0 hε4 hbnd hLS hstretch hest_symm hest_ok x u v
  refine ⟨fun hshort ↦ ⟨hlower, ?_⟩, fun hgt ↦ hgt.le.trans hlower⟩
  -- **Part 2: Upper bound** when `geoDist (edgesBelowScale L i.1) u v ≤ 2 * dist u v`.
  have hreachL : (edgesBelowScale L i.1).Reachable u v := by
    rw [← graphDist_lt_top_iff_reachable (w := fun e ↦ ENNReal.ofReal (distWeight e))
      (fun _ _ ↦ ENNReal.ofReal_ne_top)]
    exact lt_of_le_of_lt hshort ENNReal.ofReal_lt_top
  obtain ⟨p, -, hp_eq⟩ := exists_isPath_walkWeightENN_eq_graphDist
    (G := edgesBelowScale L i.1) (P := N.points)
    (fun _ _ h ↦ netTreeSpanner_adj_mem_points N (hLS h.1))
    (fun _ _ _ ↦ distWeight_nonneg _) hreachL
  have hp_len_le : SimpleGraph.walkLength distWeight p ≤ 2 * dist u v := by
    have h1 := walkWeightENN_ofReal_eq (w := distWeight) (fun _ _ _ ↦ distWeight_nonneg _) p
    rw [hp_eq] at h1
    have h2 : ENNReal.ofReal (SimpleGraph.walkLength distWeight p) ≤
        ENNReal.ofReal (2 * dist u v) := h1.symm ▸ hshort
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h2
  have hduv_le_2i : dist u v ≤ (2 : ℝ) ^ i.1 := edgeScale_le_iff.mp huv_sc_hi
  have hp_len_le_2i : SimpleGraph.walkLength distWeight p ≤ 2 * (2 : ℝ) ^ i.1 := by linarith
  have hp_supp_props : ∀ z ∈ p.support, z ∈ N.points ∧ dist z x ≤ 6 * (2 : ℝ) ^ i.1 := by
    have hsupp : ∀ {a b : X} (q : (edgesBelowScale L i.1).Walk a b),
        a ∈ N.points → ∀ z ∈ q.support, z ∈ N.points ∧
          dist a z ≤ SimpleGraph.walkLength distWeight q := by
      intro a b q ha z hz
      induction q with
      | @nil a₀ =>
        have hza : z = a₀ := by simpa using hz
        subst hza; exact ⟨ha, by simp⟩
      | @cons c d e hcd rest ih =>
        rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
        rw [SimpleGraph.walkLength_cons, distWeight_mk]
        have hnn := SimpleGraph.walkLength_nonneg distWeight
          (fun _ _ _ ↦ distWeight_nonneg _) rest
        rcases hz with rfl | hrest
        · exact ⟨ha, by rw [dist_self]; positivity⟩
        · obtain ⟨hzP, hdz⟩ := ih (netTreeSpanner_adj_mem_points N (hLS hcd.1)).2 hrest
          exact ⟨hzP, (dist_triangle c d z).trans (by linarith)⟩
    intro z hz
    obtain ⟨hzP, huz⟩ := hsupp p (netTreeSpanner_adj_mem_points N huv_Ssmall).1 z hz
    have htri := dist_triangle z u x
    rw [dist_comm z u] at htri
    exact ⟨hzP, by linarith⟩
  -- Handle `i.1 ≤ 2` directly (since `i' = 0` and every edge of `L[i]` is exact in `H`).
  by_cases hi_small : i.1 ≤ 2
  · have hi'0 : i'.1 = 0 := by dsimp [i', sketchLevel]; omega
    have hH_le_p : ∀ {a b : X} (q : (edgesBelowScale L i.1).Walk a b),
        (∀ z ∈ q.support, z ∈ N.points ∧ dist z x ≤ 6 * (2 : ℝ) ^ i.1) →
        graphDist H (sym2Weight w (sketchWeight_comm N L ε hest_symm i.1)) a b ≤
          walkWeightENN (fun e ↦ ENNReal.ofReal (distWeight e)) q := by
      intro a b q hq
      induction q with
      | nil => simp
      | @cons c d e hcd rest ih =>
        have hi'_eq : (⟨sketchLevel k ε i.1, by unfold sketchLevel; omega⟩ : Fin (k + 1)) = 0 :=
          Fin.ext hi'0
        have hcV : c ∈ V := Finset.mem_filter.mpr ⟨by
          rw [hi'_eq, N.level_zero]; exact (hq c (by simp)).1,
          by linarith [(hq c (by simp)).2, pow_pos (by norm_num : (0 : ℝ) < 2) i.1]⟩
        have hdV : d ∈ V := Finset.mem_filter.mpr ⟨by
          rw [hi'_eq, N.level_zero]; exact (hq d (by simp)).1,
          by linarith [(hq d (by simp)).2, pow_pos (by norm_num : (0 : ℝ) < 2) i.1]⟩
        have hw_cd : w c d = ENNReal.ofReal (dist c d) := by
          dsimp [w]; unfold sketchWeight
          have hne : c ≠ d := hcd.1.ne
          have hsc : edgeScale c d < i.1 ∧ i.1 ≤ edgeScale c d + 2 := ⟨hcd.2, by omega⟩
          simp only [hne, hsc, and_self, hcd.1, ↓reduceIte]
        have hadjH : H.Adj c d := ⟨hcV, hdV, hcd.1.ne, by rw [hw_cd]; exact ENNReal.ofReal_lt_top⟩
        have hstep := graphDist_adj_le (sym2Weight w (sketchWeight_comm N L ε hest_symm i.1)) hadjH
        rw [sym2Weight_mk, hw_cd] at hstep
        rw [walkWeightENN_cons, distWeight_mk]
        exact (graphDist_triangle _ _ c d e).trans
          (add_le_add hstep (ih fun z hz ↦ hq z (List.mem_cons_of_mem _ hz)))
    have h1 := (hH_le_p p hp_supp_props).trans_eq hp_eq
    have hge1 : (1 : ℝ) ≤ 1 + kappaConst * (i.1 : ℝ) * epsSmall k ε := by
      unfold kappaConst; linarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 5000)
        (Nat.cast_nonneg i.1)) heps_pos.le]
    calc
      graphDist H (sym2Weight w (sketchWeight_comm N L ε hest_symm i.1)) u v
        ≤ geoDist (edgesBelowScale L i.1) u v := h1
      _ = 1 * geoDist (edgesBelowScale L i.1) u v := (one_mul _).symm
      _ ≤ ENNReal.ofReal (1 + kappaConst * (i.1 : ℝ) * epsSmall k ε) *
            geoDist (edgesBelowScale L i.1) u v := by
          gcongr; exact ENNReal.one_le_ofReal.mpr hge1
  -- Main case: `3 ≤ i.1`.
  have hi3 : 3 ≤ i.1 := by omega
  let τ : ℝ := (2 : ℝ) ^ i.1 / 32
  have hτ_pos : 0 < τ := by positivity
  obtain ⟨segs, hsegs_mem, hsegs_sum, hsegs_nil, hsegs_head, hsegs_adj, hsegs_last⟩ :=
    exists_walk_decomp τ p
  -- Bound `segs.length ≤ 129`.
  have hsegs_len : segs.length ≤ 129 := by
    have hhalf := list_half_len_mul_le_sum (segs.map fun s ↦ s.2.2)
      (fun r hr ↦ by
        obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
        exact (hsegs_mem s hs).2.2.1)
      (fun j hj ↦ by
        simp only [List.length_map] at hj
        simp only [List.getElem_map]
        exact (hsegs_adj j hj).2)
    rw [List.length_map, hsegs_sum] at hhalf
    have hle64 : ((segs.length / 2 : ℕ) : ℝ) ≤ 64 := by
      have h2i_pos : (0 : ℝ) < (2 : ℝ) ^ i.1 := by positivity
      dsimp [τ] at hhalf
      nlinarith
    have hle64_nat : segs.length / 2 ≤ 64 := by exact_mod_cast hle64
    omega
  -- Define snapping map `snap : X → X` into `N_{i'}` (identity on `N_{i'}`).
  have hsnap_ex : ∀ z : X, ∃ z' : X,
      (z ∈ N.level i' → z' = z) ∧
      (z ∈ N.points → z' ∈ N.level i' ∧
        dist z z' ≤ (epsSmall k ε / 64) * (2 : ℝ) ^ i.1 ∧
        (i'.1 = 0 → z' = z) ∧
        (0 < i'.1 → 5 ≤ i.1 ∧ dist z z' ≤ (2 : ℝ) ^ (i.1 - 5))) := by
    intro z
    by_cases hz_lvl : z ∈ N.level i'
    · refine ⟨z, fun _ ↦ rfl, fun _ ↦ ⟨hz_lvl, by rw [dist_self]; positivity,
        fun _ ↦ rfl, fun hi'pos ↦ ⟨by dsimp [i', sketchLevel] at hi'pos; omega,
          by rw [dist_self]; positivity⟩⟩⟩
    · by_cases hz_pts : z ∈ N.points
      · have hi'pos : 0 < i'.1 := by
          by_contra h0; push Not at h0
          have hzero : i' = 0 := Fin.ext (Nat.eq_zero_of_le_zero h0)
          rw [hzero, N.level_zero] at hz_lvl
          exact hz_lvl hz_pts
        have hi_ge8 : 8 ≤ i.1 := by dsimp [i', sketchLevel] at hi'pos; omega
        obtain ⟨z', hz'_lvl, hzz'⟩ := N.exists_mem_level_dist_le i' hz_pts
        have hpow_i' : (2 : ℝ) ^ (i'.1 + 1) ≤ (epsSmall k ε / 64) * (2 : ℝ) ^ i.1 := by
          have hexp : sketchGap k ε + i'.1 = i.1 := by
            dsimp only [i'] at hi'pos ⊢; unfold sketchLevel at hi'pos ⊢; omega
          have hmul : (2 : ℝ) ^ sketchGap k ε * (2 : ℝ) ^ (i'.1 + 1) = 2 * (2 : ℝ) ^ i.1 := by
            rw [pow_succ, ← mul_assoc, ← pow_add, hexp]; ring
          have hc_gt : 16 / epsSmall k ε ≤ netSpannerConst (epsSmall k ε) := by
            rw [netSpannerConst_eq]; linarith
          have h128 : 128 / epsSmall k ε ≤ (2 : ℝ) ^ sketchGap k ε := by
            have h8 : 8 * (16 / epsSmall k ε) = 128 / epsSmall k ε := by ring
            have := hgap.1; linarith
          have h1 := mul_le_mul_of_nonneg_right h128
            (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (i'.1 + 1))
          have h2 : (128 / epsSmall k ε) * (2 : ℝ) ^ (i'.1 + 1) ≤ 2 * (2 : ℝ) ^ i.1 := by linarith
          have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ epsSmall k ε / 128)
          have hL : epsSmall k ε / 128 * (128 / epsSmall k ε * (2 : ℝ) ^ (i'.1 + 1)) =
              (2 : ℝ) ^ (i'.1 + 1) := by field_simp
          have hR : epsSmall k ε / 128 * (2 * (2 : ℝ) ^ i.1) =
              (epsSmall k ε / 64) * (2 : ℝ) ^ i.1 := by ring
          linarith
        have hle_i5 : (epsSmall k ε / 64) * (2 : ℝ) ^ i.1 ≤ (2 : ℝ) ^ (i.1 - 5) := by
          have hpow5 : (2 : ℝ) ^ (i.1 - 5) * 32 = (2 : ℝ) ^ i.1 := by
            have heq : (i.1 - 5) + 5 = i.1 := by omega
            rw [← heq, pow_add]; norm_num
          have h2i_pos : (0 : ℝ) < (2 : ℝ) ^ i.1 := by positivity
          have heps1 : epsSmall k ε ≤ 1 := by linarith
          nlinarith
        exact ⟨z', fun h ↦ (hz_lvl h).elim,
          fun _ ↦ ⟨hz'_lvl, by linarith, fun h0 ↦ by omega, fun _ ↦ ⟨by omega, by linarith⟩⟩⟩
      · exact ⟨z, fun h ↦ (hz_lvl h).elim, fun h ↦ (hz_pts h).elim⟩
  choose snap hsnap_id hsnap_pts using hsnap_ex
  have hsnap_u : snap u = u := hsnap_id u hu_lvl
  have hsnap_v : snap v = v := hsnap_id v hv_lvl
  have hsnap_in_V : ∀ z ∈ p.support, snap z ∈ V := by
    intro z hz
    obtain ⟨hzP, hzx⟩ := hp_supp_props z hz
    obtain ⟨hz'_lvl, hzz', _, _⟩ := hsnap_pts z hzP
    refine Finset.mem_filter.mpr ⟨hz'_lvl, ?_⟩
    have htri := dist_triangle (snap z) z x
    rw [dist_comm (snap z) z] at htri
    have h2i_pos : (0 : ℝ) < (2 : ℝ) ^ i.1 := by positivity
    nlinarith
  -- Per-segment bound in `H`: for every `(a, b, ℓ) ∈ segs`,
  -- `dist_H(snap a, snap b) ≤ (1 + κ · (i - 3) · ε_small) · ℓ + (ε_small / 8) · 2^i`.
  let αPrev : ℝ := 1 + kappaConst * ((i.1 - 1 : ℕ) : ℝ) * epsSmall k ε
  have hαPrev_pos : 0 ≤ αPrev := by dsimp [αPrev, kappaConst]; positivity
  have hαPrev_le2 : αPrev ≤ 2 := by
    dsimp [αPrev]
    have h1 := kappa_mul_le_eps_div_three k hε0 (i := i.1 - 1) (by omega)
    linarith
  have hseg_bound : ∀ s ∈ segs,
      graphDist H (sym2Weight w (sketchWeight_comm N L ε hest_symm i.1)) (snap s.1) (snap s.2.1) ≤
        ENNReal.ofReal (αPrev * s.2.2 + (epsSmall k ε / 8) * (2 : ℝ) ^ i.1) := by
    intro s hs
    obtain ⟨ha_supp, hb_supp, hℓ_nn, hgeo_ab, hcase⟩ := hsegs_mem s hs
    obtain ⟨haP, _⟩ := hp_supp_props s.1 ha_supp
    obtain ⟨hbP, _⟩ := hp_supp_props s.2.1 hb_supp
    have haV : snap s.1 ∈ V := hsnap_in_V s.1 ha_supp
    have hbV : snap s.2.1 ∈ V := hsnap_in_V s.2.1 hb_supp
    have h2i_pos : (0 : ℝ) < (2 : ℝ) ^ i.1 := by positivity
    rcases hcase with ⟨hadj_Li, hℓ_eq, hτ_le⟩ | hℓ_lt
    · -- Long single edge of `L[i]`: `dist s.1 s.2.1 ≥ 2^i / 32`, so both endpoints lie in `N_{i'}`!
      have hab_S : (netTreeSpanner N ε).Adj s.1 s.2.1 := hLS hadj_Li.1
      have hab_in_lvl : s.1 ∈ N.level i' ∧ s.2.1 ∈ N.level i' := by
        refine netTreeSpanner_adj_mem_level_of_mul_lt N hab_S ?_
        by_cases hi'0 : i'.1 = 0
        · exact Or.inl hi'0
        · right
          have hc_ratio : netSpannerConst ε * 4000 ≤ netSpannerConst (epsSmall k ε) := by
            rw [netSpannerConst_eq, netSpannerConst_eq]; unfold epsSmall kappaConst
            have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
            have hinv : (1 : ℝ) ≤ 1 / ε := (one_le_div hε0).mpr (by linarith)
            have h1 : (4 + 16 / ε) * 4000 = 16000 + 64000 / ε := by ring
            have h2 : 16 / (ε / (3 * 5000 * ((k + 1 : ℕ) : ℝ))) =
                240000 * ((k + 1 : ℕ) : ℝ) / ε := by field_simp; ring
            have h3 : 240000 / ε ≤ 240000 * ((k + 1 : ℕ) : ℝ) / ε := by
              have : 240000 ≤ 240000 * ((k + 1 : ℕ) : ℝ) := by linarith
              exact div_le_div_of_nonneg_right this hε0.le
            have h4 : (16000 : ℝ) ≤ 16000 / ε := by
              have := mul_le_mul_of_nonneg_left hinv (by norm_num : (0 : ℝ) ≤ 16000)
              have : 16000 * (1 / ε) = 16000 / ε := by ring
              linarith
            have h5 : 16000 / ε + 64000 / ε ≤ 240000 / ε := by
              have h1e : 0 ≤ 1 / ε := by positivity
              have e1 : 16000 / ε = 16000 * (1 / ε) := by ring
              have e2 : 64000 / ε = 64000 * (1 / ε) := by ring
              have e3 : 240000 / ε = 240000 * (1 / ε) := by ring
              linarith
            linarith
          have hpow_gap : (2 : ℝ) ^ sketchGap k ε * (2 : ℝ) ^ (i'.1 - 1) = (2 : ℝ) ^ i.1 / 2 := by
            have hexp : sketchGap k ε + (i'.1 - 1) + 1 = i.1 := by
              dsimp only [i'] at hi'0 ⊢; unfold sketchLevel at hi'0 ⊢; omega
            rw [← pow_add]
            have : (2 : ℝ) ^ i.1 = (2 : ℝ) ^ (sketchGap k ε + (i'.1 - 1)) * 2 := by
              rw [← hexp, pow_succ]
            linarith
          have hle1 :
              netSpannerConst (epsSmall k ε) * (2 : ℝ) ^ (i'.1 - 1) ≤ (2 : ℝ) ^ i.1 / 16 := by
            have := mul_le_mul_of_nonneg_right hgap.1
              (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (i'.1 - 1))
            linarith
          have hle2 : netSpannerConst ε * (2 : ℝ) ^ (i'.1 - 1) * 4000 ≤ (2 : ℝ) ^ i.1 / 16 := by
            have := mul_le_mul_of_nonneg_right hc_ratio
              (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (i'.1 - 1))
            linarith
          dsimp [τ] at hτ_le; linarith
      rw [hsnap_id s.1 hab_in_lvl.1, hsnap_id s.2.1 hab_in_lvl.2]
      rw [hsnap_id s.1 hab_in_lvl.1] at haV
      rw [hsnap_id s.2.1 hab_in_lvl.2] at hbV
      by_cases hhigh : i.1 ≤ edgeScale s.1 s.2.1 + 2
      · have hw_eq : w s.1 s.2.1 = ENNReal.ofReal s.2.2 := by
          dsimp [w]; unfold sketchWeight
          have hsc : edgeScale s.1 s.2.1 < i.1 ∧ i.1 ≤ edgeScale s.1 s.2.1 + 2 := ⟨hadj_Li.2, hhigh⟩
          simp only [hadj_Li.1.ne, hsc, and_self, hadj_Li.1, hℓ_eq, ↓reduceIte]
        have hadjH : H.Adj s.1 s.2.1 :=
          ⟨haV, hbV, hadj_Li.1.ne, by rw [hw_eq]; exact ENNReal.ofReal_lt_top⟩
        refine (graphDist_adj_le _ hadjH).trans ?_
        rw [sym2Weight_mk, hw_eq]
        have h1_le_α : 1 ≤ αPrev := by
          dsimp [αPrev, kappaConst]
          linarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 5000)
            (Nat.cast_nonneg (i.1 - 1))) heps_pos.le]
        exact ENNReal.ofReal_le_ofReal (by nlinarith)
      · have hsc3 : edgeScale s.1 s.2.1 + 3 ≤ i.1 := by omega
        have hab_Ssmall : (netTreeSpanner N (epsSmall k ε)).Adj s.1 s.2.1 := hS_le_Ssmall hab_S
        have hw_eq : w s.1 s.2.1 = est_L s.1 s.2.1 := by
          dsimp [w]; unfold sketchWeight
          have hnot_hi : ¬ (edgeScale s.1 s.2.1 < i.1 ∧ i.1 ≤ edgeScale s.1 s.2.1 + 2) :=
            fun h ↦ hhigh h.2
          simp only [hadj_Li.1.ne, hnot_hi, hsc3, hab_Ssmall, ↓reduceIte]
        have hest_ab := hest_ok hab_Ssmall hsc3
        have hgeo_le' : geoDist L s.1 s.2.1 ≤ ENNReal.ofReal s.2.2 := by
          rw [hℓ_eq]; exact geoDist_adj_le hadj_Li.1
        have hmul_le : ENNReal.ofReal αPrev * geoDist L s.1 s.2.1 ≤
            ENNReal.ofReal αPrev * ENNReal.ofReal s.2.2 :=
          mul_le_mul_of_nonneg_left hgeo_le' zero_le
        have hlt_top : w s.1 s.2.1 < ⊤ := by
          rw [hw_eq]
          refine lt_of_le_of_lt (hest_ab.2.trans hmul_le) ?_
          rw [← ENNReal.ofReal_mul hαPrev_pos]
          exact ENNReal.ofReal_lt_top
        have hadjH : H.Adj s.1 s.2.1 := ⟨haV, hbV, hadj_Li.1.ne, hlt_top⟩
        refine (graphDist_adj_le _ hadjH).trans ?_
        rw [sym2Weight_mk, hw_eq]
        refine (hest_ab.2.trans hmul_le).trans ?_
        rw [← ENNReal.ofReal_mul hαPrev_pos]
        have hterm : 0 ≤ (epsSmall k ε / 16) * (2 : ℝ) ^ i.1 := by positivity
        exact ENNReal.ofReal_le_ofReal (by nlinarith)
    · -- Short subpath (`s.2.2 < τ = 2^i / 32`).
      by_cases hsame : snap s.1 = snap s.2.1
      · rw [hsame, graphDist_self]; exact zero_le
      · obtain ⟨ha'_lvl, ha_snap, ha_i0, ha_ipos⟩ := hsnap_pts s.1 haP
        obtain ⟨hb'_lvl, hb_snap, hb_i0, hb_ipos⟩ := hsnap_pts s.2.1 hbP
        have hdist_ab : dist s.1 s.2.1 ≤ s.2.2 := by
          have h1 := (ofReal_dist_le_geoDist (edgesBelowScale L i.1) s.1 s.2.1).trans hgeo_ab
          exact (ENNReal.ofReal_le_ofReal_iff hℓ_nn).mp h1
        have hdist_snaps : dist (snap s.1) (snap s.2.1) < (2 : ℝ) ^ i.1 / 16 := by
          have htr1 := dist_triangle (snap s.1) s.1 (snap s.2.1)
          have htr2 := dist_triangle s.1 s.2.1 (snap s.2.1)
          rw [dist_comm (snap s.1) s.1] at htr1
          dsimp [τ] at hℓ_lt
          nlinarith
        -- `edgeScale (snap s.1) (snap s.2.1) + 3 ≤ i.1` because `dist < 2^i / 16 < 2^(i - 3)`.
        have hsc3 : edgeScale (snap s.1) (snap s.2.1) + 3 ≤ i.1 := by
          have hpow3 : (2 : ℝ) ^ (i.1 - 3) * 8 = (2 : ℝ) ^ i.1 := by
            have heq : (i.1 - 3) + 3 = i.1 := by omega
            rw [← heq, pow_add]; norm_num
          have hle3 : dist (snap s.1) (snap s.2.1) ≤ (2 : ℝ) ^ (i.1 - 3) := by linarith
          have h := edgeScale_le_iff.mpr hle3
          omega
        -- `(snap s.1, snap s.2.1) ∈ S_small` witnessed by level `i'`.
        have hSsmall_snap : (netTreeSpanner N (epsSmall k ε)).Adj (snap s.1) (snap s.2.1) := by
          refine ⟨hsame, i', ha'_lvl, hb'_lvl, ?_⟩
          have hpow_le : (2 : ℝ) ^ i.1 ≤ (2 : ℝ) ^ sketchGap k ε * (2 : ℝ) ^ i'.1 := by
            have hexp : i.1 ≤ sketchGap k ε + i'.1 := by dsimp [i', sketchLevel]; omega
            rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) hexp
          have hmul := mul_lt_mul_of_pos_right hgap.2.1 (by positivity : (0 : ℝ) < (2 : ℝ) ^ i'.1)
          linarith
        have hw_eq : w (snap s.1) (snap s.2.1) = est_L (snap s.1) (snap s.2.1) := by
          dsimp [w]; unfold sketchWeight
          have hnot_hi : ¬ (edgeScale (snap s.1) (snap s.2.1) < i.1 ∧
              i.1 ≤ edgeScale (snap s.1) (snap s.2.1) + 2) := fun h ↦ by omega
          simp only [hsame, hnot_hi, hsc3, hSsmall_snap, ↓reduceIte]
        -- Bound `geoDist L (snap s.1) s.1` and `geoDist L s.2.1 (snap s.2.1)` via `obs_small_L`.
        have hgeo_snap : ∀ (z : X) (hzP : z ∈ N.points),
            geoDist L z (snap z) ≤ ENNReal.ofReal ((epsSmall k ε / 32) * (2 : ℝ) ^ i.1) := by
          intro z hzP
          obtain ⟨hz'_lvl, hz_dist, hz_i0, hz_ipos⟩ := hsnap_pts z hzP
          by_cases hi'0 : i'.1 = 0
          · rw [hz_i0 hi'0, geoDist_self]; exact zero_le
          · obtain ⟨hi5, hle_i5⟩ := hz_ipos (Nat.pos_of_ne_zero hi'0)
            have hobs := obs_small_L N hε0 hε4 hbnd hLS hstretch (j := i.1 - 5) (by omega)
              hzP (N.level_subset_points i' hz'_lvl) hle_i5
            refine hobs.1.trans (ENNReal.ofReal_le_ofReal ?_)
            have h13 : 1 + 3 * ε ≤ 2 := by linarith
            have hd0 : 0 ≤ dist z (snap z) := dist_nonneg
            nlinarith
        have hgeo_snaps : geoDist L (snap s.1) (snap s.2.1) ≤
            ENNReal.ofReal (s.2.2 + (epsSmall k ε / 16) * (2 : ℝ) ^ i.1) := by
          have h1 : geoDist L (snap s.1) s.1 ≤
              ENNReal.ofReal ((epsSmall k ε / 32) * (2 : ℝ) ^ i.1) := by
            rw [geoDist_comm]; exact hgeo_snap s.1 haP
          have h2 : geoDist L s.1 s.2.1 ≤ ENNReal.ofReal s.2.2 :=
            (graphDist_anti (edgesBelowScale_le L i.1) _ s.1 s.2.1).trans hgeo_ab
          have h3 := hgeo_snap s.2.1 hbP
          have htri : geoDist L (snap s.1) (snap s.2.1) ≤
              geoDist L (snap s.1) s.1 + (geoDist L s.1 s.2.1 + geoDist L s.2.1 (snap s.2.1)) :=
            (graphDist_triangle _ _ _ s.1 _).trans
              (add_le_add le_rfl (graphDist_triangle _ _ _ s.2.1 _))
          refine htri.trans ((add_le_add h1 (add_le_add h2 h3)).trans ?_)
          rw [← ENNReal.ofReal_add hℓ_nn (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          exact ENNReal.ofReal_le_ofReal (by linarith)
        have hest_ab := hest_ok hSsmall_snap hsc3
        have hmul_le : ENNReal.ofReal αPrev * geoDist L (snap s.1) (snap s.2.1) ≤
            ENNReal.ofReal αPrev * ENNReal.ofReal (s.2.2 + (epsSmall k ε / 16) * (2 : ℝ) ^ i.1) :=
          mul_le_mul_of_nonneg_left hgeo_snaps zero_le
        have hlt_top : w (snap s.1) (snap s.2.1) < ⊤ := by
          rw [hw_eq]
          refine lt_of_le_of_lt (hest_ab.2.trans hmul_le) ?_
          rw [← ENNReal.ofReal_mul hαPrev_pos]
          exact ENNReal.ofReal_lt_top
        have hadjH : H.Adj (snap s.1) (snap s.2.1) := ⟨haV, hbV, hsame, hlt_top⟩
        refine (graphDist_adj_le _ hadjH).trans ?_
        rw [sym2Weight_mk, hw_eq]
        refine (hest_ab.2.trans hmul_le).trans ?_
        rw [← ENNReal.ofReal_mul hαPrev_pos]
        have hterm : 0 ≤ (epsSmall k ε / 16) * (2 : ℝ) ^ i.1 := by positivity
        exact ENNReal.ofReal_le_ofReal (by nlinarith)
  -- Sum the per-segment bounds along the chain `segs`.
  have hsum_H := chain_graphDist_sum (G := H)
    (sym2Weight w (sketchWeight_comm N L ε hest_symm i.1)) snap hαPrev_pos
    (by positivity : 0 ≤ (epsSmall k ε / 8) * (2 : ℝ) ^ i.1)
    segs u v hseg_bound (fun s hs ↦ (hsegs_mem s hs).2.2.1)
    hsegs_nil hsegs_head (fun j hj ↦ (hsegs_adj j hj).1) hsegs_last
  rw [hsnap_u, hsnap_v, hsegs_sum] at hsum_H
  -- Combine with `dist u v > 2^i / 8` and `κ = 5000`!
  have h1_uv : 1 ≤ dist u v := hbnd.1 u (netTreeSpanner_adj_mem_points N huv_Ssmall).1
    v (netTreeSpanner_adj_mem_points N huv_Ssmall).2 huv_Ssmall.1
  have hdist_lb : (2 : ℝ) ^ i.1 / 8 < dist u v := by
    have h1 := half_two_pow_edgeScale_lt_dist h1_uv
    have h2 : (2 : ℝ) ^ i.1 ≤ (2 : ℝ) ^ (edgeScale u v + 2) :=
      pow_le_pow_right₀ (by norm_num) huv_sc_lo
    have h3 : (2 : ℝ) ^ (edgeScale u v + 2) = 4 * (2 : ℝ) ^ edgeScale u v := by
      rw [pow_add]; norm_num; ring
    linarith
  have hwalk_ge_uv : dist u v ≤ SimpleGraph.walkLength distWeight p :=
    dist_le_walkLength_distWeight p
  have hwalk_nn : 0 ≤ SimpleGraph.walkLength distWeight p :=
    SimpleGraph.walkLength_nonneg distWeight (fun _ _ _ ↦ distWeight_nonneg _) p
  have hwalk_eq_geo : ENNReal.ofReal (SimpleGraph.walkLength distWeight p) =
      geoDist (edgesBelowScale L i.1) u v := by
    rw [← walkWeightENN_ofReal_eq (fun _ _ _ ↦ distWeight_nonneg _), hp_eq]; rfl
  refine hsum_H.trans ?_
  rw [← hwalk_eq_geo, ← ENNReal.ofReal_mul (by unfold kappaConst; positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hcast_i1 : ((i.1 - 1 : ℕ) : ℝ) = (i.1 : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ i.1)]; norm_num
  have hlen_r : (segs.length : ℝ) ≤ 129 := by exact_mod_cast hsegs_len
  have h2i_le_8w : (2 : ℝ) ^ i.1 ≤ 8 * SimpleGraph.walkLength distWeight p := by linarith
  have hadd_le : (segs.length : ℝ) * ((epsSmall k ε / 8) * (2 : ℝ) ^ i.1) ≤
      (kappaConst * epsSmall k ε) * SimpleGraph.walkLength distWeight p := by
    have h1 : (segs.length : ℝ) * ((epsSmall k ε / 8) * (2 : ℝ) ^ i.1) ≤
        129 * ((epsSmall k ε / 8) * (8 * SimpleGraph.walkLength distWeight p)) := by
      have h2 : (epsSmall k ε / 8) * (2 : ℝ) ^ i.1 ≤
          (epsSmall k ε / 8) * (8 * SimpleGraph.walkLength distWeight p) :=
        mul_le_mul_of_nonneg_left h2i_le_8w (by positivity)
      exact mul_le_mul hlen_r h2 (by positivity) (by norm_num)
    have h2 : 129 * ((epsSmall k ε / 8) * (8 * SimpleGraph.walkLength distWeight p)) =
        129 * (epsSmall k ε * SimpleGraph.walkLength distWeight p) := by ring
    have h3 : 129 * (epsSmall k ε * SimpleGraph.walkLength distWeight p) ≤
        5000 * (epsSmall k ε * SimpleGraph.walkLength distWeight p) :=
      mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg heps_pos.le hwalk_nn)
    rw [h2] at h1
    exact h1.trans (h3.trans_eq (by unfold kappaConst; ring))
  have halg : αPrev * SimpleGraph.walkLength distWeight p +
      (kappaConst * epsSmall k ε) * SimpleGraph.walkLength distWeight p =
      (1 + kappaConst * (i.1 : ℝ) * epsSmall k ε) * SimpleGraph.walkLength distWeight p := by
    dsimp [αPrev]; rw [hcast_i1]; ring
  exact (add_le_add le_rfl hadd_le).trans_eq halg

end EstimateAndLemma47

end Papers.arxiv_2603_23490
