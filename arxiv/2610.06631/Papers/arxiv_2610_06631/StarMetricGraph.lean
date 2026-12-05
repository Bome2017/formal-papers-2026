module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Anis Bel Hadj Hassin and Matthias Ehrhardt, "Transparent Boundary Conditions for the
Time-Fractional Heat Equation on Metric Graphs", arXiv:2610.06631 (2026-10-05),
https://arxiv.org/abs/2610.06631. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2610.06631/README.md. -/

public import PaperLib.Analysis.MetricGraph.Metric

/-!
# Metric Star Graphs, Intrinsic Vertex Continuity, and Bond Assembly

Constructs the canonical one-vertex ray-star metric multigraphs for Section 4 (`\label{sec:graph}`)
of Anis Bel Hadj Hassin and Matthias Ehrhardt, *"Transparent Boundary Conditions for the
Time-Fractional Heat Equation on Metric Graphs"* (`arXiv:2610.06631`, 2026-10-05):

1. **Star metric multigraphs and shortest-path metric** (`Papers.«arxiv-2610.06631».starNBondGraph`,
   `Papers.«arxiv-2610.06631».starThreeGraph`): canonical one-vertex ray stars in
   `MetricGraph Unit Empty (Fin n)` equipped with `MetricGraph`'s intrinsic shortest-path
   `MetricSpace`, central vertex degree `n` (and `3`), membership in `MetricGraph.IsFiniteGraph`
   for `0 < n`, and exact vertex-to-ray distance `dist (.vertex ()) (rayMap j r) = r`.
2. **Three-bond and `n`-bond global state assembly** (`Papers.«arxiv-2610.06631».starThreeAssembly`,
   `Papers.«arxiv-2610.06631».starNBondAssembly`): piecewise assembly on `starThreeGraph.Point` and
   `(starNBondGraph (m + 1)).Point` mapping incoming ray `0` (`x ≤ 0` via `-x ≥ 0`) and outgoing
   rays (`x ≥ 0`), exact topological vertex continuity characterizations
   `Papers.«arxiv-2610.06631».continuousAt_starThreeAssembly_vertex_iff` and
   `Papers.«arxiv-2610.06631».continuousAt_starNBondAssembly_vertex_iff` encoding vertex temperature
   continuity intrinsically on `G.Point`, and global state equality
   `Papers.«arxiv-2610.06631».starThreeAssembly_eq_iff`.

## Main declarations

- `Papers.«arxiv-2610.06631».starNBondGraph`, `Papers.«arxiv-2610.06631».starNBondGraph_def`,
  `Papers.«arxiv-2610.06631».isPreconnected_starNBondGraph`,
  `Papers.«arxiv-2610.06631».isConnected_starNBondGraph`,
  `Papers.«arxiv-2610.06631».instFactIsConnectedStarNBondGraph`,
  `Papers.«arxiv-2610.06631».isFiniteGraph_starNBondGraph`,
  `Papers.«arxiv-2610.06631».dist_starNBondGraph_vertex_rayMap`,
  `Papers.«arxiv-2610.06631».starThreeGraph`,
  `Papers.«arxiv-2610.06631».starNBondGraph_vertexDegree`,
  `Papers.«arxiv-2610.06631».starThreeGraph_vertexDegree`.
- `Papers.«arxiv-2610.06631».starThreeAssembly`, `Papers.«arxiv-2610.06631».starThreeAssembly_def`,
  `Papers.«arxiv-2610.06631».starThreeAssembly_vertex`,
  `Papers.«arxiv-2610.06631».starThreeAssembly_incoming`,
  `Papers.«arxiv-2610.06631».starThreeAssembly_outgoing₁`,
  `Papers.«arxiv-2610.06631».starThreeAssembly_outgoing₂`,
  `Papers.«arxiv-2610.06631».continuousAt_starThreeAssembly_vertex_iff`,
  `Papers.«arxiv-2610.06631».starThreeAssembly_eq_iff`.
- `Papers.«arxiv-2610.06631».starNBondAssembly`, `Papers.«arxiv-2610.06631».starNBondAssembly_def`,
  `Papers.«arxiv-2610.06631».starNBondAssembly_vertex`,
  `Papers.«arxiv-2610.06631».starNBondAssembly_incoming`,
  `Papers.«arxiv-2610.06631».starNBondAssembly_outgoing`,
  `Papers.«arxiv-2610.06631».continuousAt_starNBondAssembly_vertex_iff`.

## Source correspondence

* `paper-6.tex`, Section 4 (`\label{sec:graph}`):
  - `\eqref{eq:fracheatgraph}`--`\eqref{eq:vertexconds}` and `\label{thm:nbond}`:
    `Papers.«arxiv-2610.06631».starThreeGraph`, `Papers.«arxiv-2610.06631».starNBondGraph`,
    `Papers.«arxiv-2610.06631».starThreeAssembly`,
    `Papers.«arxiv-2610.06631».continuousAt_starThreeAssembly_vertex_iff`,
    `Papers.«arxiv-2610.06631».starNBondAssembly`,
    `Papers.«arxiv-2610.06631».continuousAt_starNBondAssembly_vertex_iff`.
-/

@[expose] public section

open Filter MetricGraph Set
open scoped Topology

namespace Papers.arxiv_2610_06631

/-- Canonical `n`-bond star metric graph (`1` incoming half-line + `n - 1` outgoing half-lines)
as a one-vertex ray star in `MetricGraph Unit Empty (Fin n)`. -/
def starNBondGraph (n : ℕ) : MetricGraph Unit Empty (Fin n) :=
  ofEdgeLen Empty.elim Empty.elim Empty.elim (fun e ↦ e.elim) (fun _ ↦ ())

/-- Definitional unfolding of `Papers.«arxiv-2610.06631».starNBondGraph`. -/
lemma starNBondGraph_def (n : ℕ) :
    starNBondGraph n =
      ofEdgeLen Empty.elim Empty.elim Empty.elim (fun e ↦ e.elim) (fun _ ↦ ()) := rfl

/-- Every `starNBondGraph n` is walk-preconnected. -/
theorem isPreconnected_starNBondGraph (n : ℕ) : (starNBondGraph n).IsPreconnected := fun u v ↦ by
  cases u; cases v; exact ⟨.nil ()⟩

/-- Every `starNBondGraph n` is connected, equipping `(starNBondGraph n).Point` with its intrinsic
shortest-path `MetricSpace`. -/
theorem isConnected_starNBondGraph (n : ℕ) : (starNBondGraph n).IsConnected :=
  ⟨⟨()⟩, isPreconnected_starNBondGraph n⟩

/-- `Fact` instance witnessing connectedness of `starNBondGraph n` (providing automatic
`Fact IsPreconnected` and `MetricSpace (starNBondGraph n).Point`). -/
scoped instance instFactIsConnectedStarNBondGraph (n : ℕ) :
    Fact (starNBondGraph n).IsConnected :=
  ⟨isConnected_starNBondGraph n⟩

/-- For `0 < n`, `starNBondGraph n` belongs to `MetricGraph.IsFiniteGraph`. -/
theorem isFiniteGraph_starNBondGraph {n : ℕ} (hn : 0 < n) : (starNBondGraph n).IsFiniteGraph := by
  rw [isFiniteGraph_iff]
  refine ⟨⟨isConnected_starNBondGraph n, ⟨.inr ⟨0, hn⟩⟩, inferInstance, inferInstance, ?_,
    (starNBondGraph n).hasPosInfEdgeLen_of_finite⟩, inferInstance, inferInstance, inferInstance⟩
  intro v
  exact Finite.of_equiv _ ((starNBondGraph n).incidHalfEdgeEquivSum v).symm

/-- Shortest-path distance from `.vertex ()` to `rayMap j r` (`r ≥ 0`) on `starNBondGraph n`
equals `r`. -/
@[simp, grind =] theorem dist_starNBondGraph_vertex_rayMap (n : ℕ) (j : Fin n) {r : ℝ}
    (hr : 0 ≤ r) :
    dist (Point.vertex () : (starNBondGraph n).Point) ((starNBondGraph n).rayMap j r) = r := by
  have h0 : (starNBondGraph n).rayMap j 0 = .vertex () := (starNBondGraph n).rayMap_zero j
  rw [← h0, (starNBondGraph n).dist_rayMap_eq_abs_sub j le_rfl hr, sub_zero, abs_of_nonneg hr]

/-- Canonical three-bond star metric graph `starNBondGraph 3` modeling incoming bond `b₁`
(`0 : Fin 3`, parameterized on `(-∞, 0]` via `x ↦ -x`) and two outgoing bonds `b₂, b₃`
(`1, 2 : Fin 3`, parameterized on `[0, ∞)`). -/
abbrev starThreeGraph : MetricGraph Unit Empty (Fin 3) :=
  starNBondGraph 3

/-- The central vertex of `starNBondGraph n` has degree `n`. -/
theorem starNBondGraph_vertexDegree (n : ℕ) :
    (starNBondGraph n).vertexDegree () = n := by
  rw [vertexDegree_eq_card_filter_add]
  simp [starNBondGraph_def]

/-- The central vertex of `starThreeGraph` has degree `3`. -/
theorem starThreeGraph_vertexDegree : starThreeGraph.vertexDegree () = 3 :=
  starNBondGraph_vertexDegree 3

private lemma tendsto_neg_Ioi_zero_iff_continuousWithinAt_Iic (g : ℝ → ℝ) :
    Tendsto (fun r : ℝ ↦ g (-r)) (𝓝[>] 0) (𝓝 (g 0)) ↔ ContinuousWithinAt g (Iic 0) 0 := by
  rw [Metric.tendsto_nhdsWithin_nhds, Metric.continuousWithinAt_iff]
  constructor
  · intro h ε hε
    obtain ⟨δ, hδ, hlt⟩ := h ε hε
    refine ⟨δ, hδ, fun x (hx : x ≤ 0) hdist ↦ ?_⟩
    rcases hx.eq_or_lt with rfl | hx_neg
    · simpa using hε
    · have hr_pos : 0 < -x := neg_pos.mpr hx_neg
      have hr_dist : dist (-x) 0 < δ := by simpa [Real.dist_eq] using hdist
      simpa [neg_neg] using hlt hr_pos hr_dist
  · intro h ε hε
    obtain ⟨δ, hδ, hlt⟩ := h ε hε
    refine ⟨δ, hδ, fun r (hr : 0 < r) hr_dist ↦ ?_⟩
    have hx_le : -r ≤ 0 := neg_nonpos.mpr hr.le
    have hx_dist : dist (-r) 0 < δ := by simpa [Real.dist_eq] using hr_dist
    exact hlt hx_le hx_dist

private lemma continuousAt_mkFun_starNBondGraph_vertex_iff {n : ℕ} (c : ℝ)
    (uR : Fin n → ℝ → ℝ) :
    ContinuousAt ((starNBondGraph n).mkFun (fun _ ↦ c) (fun e _ ↦ e.elim) uR) (.vertex ()) ↔
      ∀ j : Fin n, Tendsto (uR j) (𝓝[>] 0) (𝓝 c) := by
  let G := starNBondGraph n
  let F : G.Point → ℝ := G.mkFun (fun _ ↦ c) (fun e _ ↦ e.elim) uR
  rw [Metric.continuousAt_iff]
  constructor
  · intro h j
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨δ, hδ, hball⟩ := h ε hε
    refine ⟨δ, hδ, fun r (hr_pos : 0 < r) hr_dist ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos hr_pos] at hr_dist
    have hd : dist (G.rayMap j r) (.vertex ()) < δ := by
      rw [dist_comm, dist_starNBondGraph_vertex_rayMap n j hr_pos.le]
      exact hr_dist
    have hb := hball hd
    rw [(starNBondGraph n).rayMap_of_pos j hr_pos] at hb
    exact hb
  · intro h ε hε
    have hall : ∀ j : Fin n, ∃ δ > 0, ∀ r : ℝ, 0 < r → r < δ → dist (uR j r) c < ε := by
      intro j
      obtain ⟨δ, hδ, hj⟩ := Metric.tendsto_nhdsWithin_nhds.mp (h j) ε hε
      refine ⟨δ, hδ, fun r hr hlt ↦ hj hr ?_⟩
      rwa [Real.dist_eq, sub_zero, abs_of_pos hr]
    choose δ hδ_pos hδ_lt using hall
    let δ₀ : ℝ := Finset.inf' (insert (1 : ℝ) (Finset.univ.image δ)) (Finset.insert_nonempty _ _) id
    have hδ₀_pos : 0 < δ₀ := by
      rw [Finset.lt_inf'_iff]
      intro d hd
      rcases Finset.mem_insert.mp hd with rfl | hd'
      · exact one_pos
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hd'
        exact hδ_pos j
    refine ⟨δ₀, hδ₀_pos, fun p hp ↦ ?_⟩
    cases p with
    | vertex v =>
      cases v
      simpa [F] using hε
    | edge e _ => exact e.elim
    | ray j r =>
      have hr_dist : r.1 < δ₀ := by
        have hd : dist (Point.ray j r : G.Point) (.vertex ()) = r.1 := by
          rw [dist_comm, ← G.rayMap_coe_Ioi j r]
          exact dist_starNBondGraph_vertex_rayMap n j r.2.le
        rwa [hd] at hp
      have hle_j : δ₀ ≤ δ j :=
        Finset.inf'_le id (Finset.mem_insert_of_mem (Finset.mem_image_of_mem δ (Finset.mem_univ j)))
      exact hδ_lt j r.1 r.2 (hr_dist.trans_le hle_j)

/-- Assemble a time-dependent state on `starThreeGraph` from incoming profile `u₁` on `(-∞, 0]`
and outgoing profiles `u₂, u₃` on `[0, ∞)` when all three agree at the vertex `x = 0`. -/
noncomputable def starThreeAssembly (u₁ u₂ u₃ : ℝ → ℝ → ℝ) (t : ℝ) :
    starThreeGraph.Point → ℝ :=
  starThreeGraph.mkFun (fun _ ↦ u₁ 0 t) (fun e _ ↦ e.elim)
    fun j r ↦ match j with
      | ⟨0, _⟩ => u₁ (-r) t
      | ⟨1, _⟩ => u₂ r t
      | ⟨2, _⟩ => u₃ r t

/-- Definitional unfolding of `Papers.«arxiv-2610.06631».starThreeAssembly`. -/
lemma starThreeAssembly_def (u₁ u₂ u₃ : ℝ → ℝ → ℝ) (t : ℝ) :
    starThreeAssembly u₁ u₂ u₃ t =
      starThreeGraph.mkFun (fun _ ↦ u₁ 0 t) (fun e _ ↦ e.elim)
        fun j r ↦ match j with
          | ⟨0, _⟩ => u₁ (-r) t
          | ⟨1, _⟩ => u₂ r t
          | ⟨2, _⟩ => u₃ r t := rfl

/-- Evaluation of `starThreeAssembly` at the central vertex `.vertex ()` equals `u₁ 0 t`. -/
@[simp, grind =] theorem starThreeAssembly_vertex (u₁ u₂ u₃ : ℝ → ℝ → ℝ) (t : ℝ) :
    starThreeAssembly u₁ u₂ u₃ t (.vertex ()) = u₁ 0 t := rfl

/-- Along incoming bond `0` (`x ≤ 0`, coordinate `-x ≥ 0`), `starThreeAssembly` recovers
`u₁ x t`. -/
@[simp, grind =] theorem starThreeAssembly_incoming (u₁ u₂ u₃ : ℝ → ℝ → ℝ) {x t : ℝ} (hx : x ≤ 0) :
    starThreeAssembly u₁ u₂ u₃ t (starThreeGraph.rayMap 0 (-x)) = u₁ x t := by
  let uR : Fin 3 → ℝ → ℝ := fun j r ↦
    match j with | ⟨0, _⟩ => u₁ (-r) t | ⟨1, _⟩ => u₂ r t | ⟨2, _⟩ => u₃ r t
  have h0 : uR 0 0 = u₁ 0 t := by simp [uR]
  have hmk := starThreeGraph.mkFun_rayMap
    (uV := fun _ ↦ u₁ 0 t) (uE := fun e _ ↦ e.elim) (uR := uR) 0 h0 (neg_nonneg.mpr hx)
  simpa [starThreeAssembly_def, uR] using hmk

/-- Along outgoing bond `1` (`x ≥ 0`), `starThreeAssembly` recovers `u₂ x t` when
`u₂ 0 t = u₁ 0 t`. -/
@[simp, grind =] theorem starThreeAssembly_outgoing₁ {u₁ u₂ u₃ : ℝ → ℝ → ℝ} {t : ℝ}
    (h12 : u₂ 0 t = u₁ 0 t) {x : ℝ} (hx : 0 ≤ x) :
    starThreeAssembly u₁ u₂ u₃ t (starThreeGraph.rayMap 1 x) = u₂ x t := by
  have hmk := starThreeGraph.mkFun_rayMap
    (uV := fun _ ↦ u₁ 0 t) (uE := fun e _ ↦ e.elim)
    (uR := fun j r ↦ match j with | ⟨0, _⟩ => u₁ (-r) t | ⟨1, _⟩ => u₂ r t | ⟨2, _⟩ => u₃ r t)
    1 h12 hx
  simpa [starThreeAssembly_def] using hmk

/-- Along outgoing bond `2` (`x ≥ 0`), `starThreeAssembly` recovers `u₃ x t` when
`u₃ 0 t = u₁ 0 t`. -/
@[simp, grind =] theorem starThreeAssembly_outgoing₂ {u₁ u₂ u₃ : ℝ → ℝ → ℝ} {t : ℝ}
    (h13 : u₃ 0 t = u₁ 0 t) {x : ℝ} (hx : 0 ≤ x) :
    starThreeAssembly u₁ u₂ u₃ t (starThreeGraph.rayMap 2 x) = u₃ x t := by
  have hmk := starThreeGraph.mkFun_rayMap
    (uV := fun _ ↦ u₁ 0 t) (uE := fun e _ ↦ e.elim)
    (uR := fun j r ↦ match j with | ⟨0, _⟩ => u₁ (-r) t | ⟨1, _⟩ => u₂ r t | ⟨2, _⟩ => u₃ r t)
    2 h13 hx
  simpa [starThreeAssembly_def] using hmk

/-- On `starThreeGraph.Point`, `starThreeAssembly u₁ u₂ u₃ t` is continuous at `.vertex ()` if and
only if `u₁(·, t)` is continuous within `(-∞, 0]` at `0` and `u₂(·, t), u₃(·, t)` approach
`u₁ 0 t` as `x → 0⁺` (capturing the vertex continuity condition `u₁(0, t) = u₂(0, t) = u₃(0, t)`
topologically on `starThreeGraph.Point`). -/
theorem continuousAt_starThreeAssembly_vertex_iff (u₁ u₂ u₃ : ℝ → ℝ → ℝ) (t : ℝ) :
    ContinuousAt (starThreeAssembly u₁ u₂ u₃ t) (.vertex ()) ↔
      ContinuousWithinAt (fun x ↦ u₁ x t) (Iic 0) 0 ∧
      Tendsto (fun x ↦ u₂ x t) (𝓝[>] 0) (𝓝 (u₁ 0 t)) ∧
      Tendsto (fun x ↦ u₃ x t) (𝓝[>] 0) (𝓝 (u₁ 0 t)) := by
  rw [starThreeAssembly_def, continuousAt_mkFun_starNBondGraph_vertex_iff]
  have hneg_iff := tendsto_neg_Ioi_zero_iff_continuousWithinAt_Iic (fun x ↦ u₁ x t)
  constructor
  · intro hall
    exact ⟨hneg_iff.mp (hall 0), hall 1, hall 2⟩
  · rintro ⟨h0, h1, h2⟩ ⟨j, hj⟩
    rcases j with _ | _ | _ | j
    · exact hneg_iff.mpr h0
    · exact h1
    · exact h2
    · omega

/-- Two assembled states on `starThreeGraph.Point` at time `t` coincide globally if and only if
their incoming profiles agree on `(-∞, 0]` and their outgoing profiles agree on `(0, ∞)`. -/
theorem starThreeAssembly_eq_iff (u₁ u₂ u₃ v₁ v₂ v₃ : ℝ → ℝ → ℝ) (t : ℝ) :
    starThreeAssembly u₁ u₂ u₃ t = starThreeAssembly v₁ v₂ v₃ t ↔
      (∀ x ≤ 0, u₁ x t = v₁ x t) ∧
      (∀ x > 0, u₂ x t = v₂ x t) ∧
      (∀ x > 0, u₃ x t = v₃ x t) := by
  constructor
  · intro h
    refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · have hpt := congrFun h (starThreeGraph.rayMap 0 (-x))
      rwa [starThreeAssembly_incoming u₁ u₂ u₃ hx, starThreeAssembly_incoming v₁ v₂ v₃ hx] at hpt
    · have hpt := congrFun h (.ray 1 ⟨x, hx⟩)
      simpa [starThreeAssembly_def] using hpt
    · have hpt := congrFun h (.ray 2 ⟨x, hx⟩)
      simpa [starThreeAssembly_def] using hpt
  · rintro ⟨h1, h2, h3⟩
    ext p
    cases p with
    | vertex v =>
      cases v
      exact h1 0 le_rfl
    | edge e _ => exact e.elim
    | ray j r =>
      rcases j with ⟨j, hj⟩
      rcases j with _ | _ | _ | j
      · simpa [starThreeAssembly_def] using h1 (-r.1) (neg_nonpos.mpr r.2.le)
      · simpa [starThreeAssembly_def] using h2 r.1 r.2
      · simpa [starThreeAssembly_def] using h3 r.1 r.2
      · omega

/-- Assemble a time-dependent state on `(starNBondGraph (m + 1)).Point` from incoming profile `u₁`
along ray `0` (`x ≤ 0`, coordinate `-x ≥ 0`) and `m` outgoing profiles `u j` (`j : Fin m`) along
rays `j.succ` (`x ≥ 0`). -/
noncomputable def starNBondAssembly {m : ℕ} (u₁ : ℝ → ℝ → ℝ) (u : Fin m → ℝ → ℝ → ℝ) (t : ℝ) :
    (starNBondGraph (m + 1)).Point → ℝ :=
  (starNBondGraph (m + 1)).mkFun (fun _ ↦ u₁ 0 t) (fun e _ ↦ e.elim)
    (Fin.cases (fun r ↦ u₁ (-r) t) (fun j r ↦ u j r t))

/-- Definitional unfolding of `MetricGraph.starNBondAssembly`. -/
lemma starNBondAssembly_def {m : ℕ} (u₁ : ℝ → ℝ → ℝ) (u : Fin m → ℝ → ℝ → ℝ) (t : ℝ) :
    starNBondAssembly u₁ u t =
      (starNBondGraph (m + 1)).mkFun (fun _ ↦ u₁ 0 t) (fun e _ ↦ e.elim)
        (Fin.cases (fun r ↦ u₁ (-r) t) (fun j r ↦ u j r t)) := rfl

/-- Evaluation of `starNBondAssembly` at `.vertex ()` equals `u₁ 0 t`. -/
@[simp, grind =] theorem starNBondAssembly_vertex {m : ℕ} (u₁ : ℝ → ℝ → ℝ)
    (u : Fin m → ℝ → ℝ → ℝ) (t : ℝ) :
    starNBondAssembly u₁ u t (.vertex ()) = u₁ 0 t := rfl

/-- Along incoming ray `0` (`x ≤ 0`, coordinate `-x ≥ 0`), `starNBondAssembly` recovers `u₁ x t`. -/
@[simp, grind =] theorem starNBondAssembly_incoming {m : ℕ} (u₁ : ℝ → ℝ → ℝ)
    (u : Fin m → ℝ → ℝ → ℝ) {x t : ℝ} (hx : x ≤ 0) :
    starNBondAssembly u₁ u t ((starNBondGraph (m + 1)).rayMap 0 (-x)) = u₁ x t := by
  have hmk := (starNBondGraph (m + 1)).mkFun_rayMap
    (uV := fun _ ↦ u₁ 0 t) (uE := fun e _ ↦ e.elim)
    (uR := Fin.cases (fun r ↦ u₁ (-r) t) (fun j r ↦ u j r t))
    0 (by simp) (neg_nonneg.mpr hx)
  simpa [starNBondAssembly_def] using hmk

/-- Along outgoing ray `j.succ` (`x ≥ 0`), `starNBondAssembly` recovers `u j x t` when
`u j 0 t = u₁ 0 t`. -/
@[simp, grind =] theorem starNBondAssembly_outgoing {m : ℕ} {u₁ : ℝ → ℝ → ℝ}
    {u : Fin m → ℝ → ℝ → ℝ} {t : ℝ} (j : Fin m) (hj : u j 0 t = u₁ 0 t) {x : ℝ} (hx : 0 ≤ x) :
    starNBondAssembly u₁ u t ((starNBondGraph (m + 1)).rayMap j.succ x) = u j x t := by
  have hmk := (starNBondGraph (m + 1)).mkFun_rayMap
    (uV := fun _ ↦ u₁ 0 t) (uE := fun e _ ↦ e.elim)
    (uR := Fin.cases (fun r ↦ u₁ (-r) t) (fun i r ↦ u i r t))
    j.succ (by simpa using hj) hx
  simpa [starNBondAssembly_def] using hmk

/-- Vertex continuity of `starNBondAssembly u₁ u t` at `.vertex ()` on
`(starNBondGraph (m + 1)).Point`. -/
theorem continuousAt_starNBondAssembly_vertex_iff {m : ℕ} (u₁ : ℝ → ℝ → ℝ)
    (u : Fin m → ℝ → ℝ → ℝ) (t : ℝ) :
    ContinuousAt (starNBondAssembly u₁ u t) (.vertex ()) ↔
      ContinuousWithinAt (fun x ↦ u₁ x t) (Iic 0) 0 ∧
      ∀ j : Fin m, Tendsto (fun x ↦ u j x t) (𝓝[>] 0) (𝓝 (u₁ 0 t)) := by
  rw [starNBondAssembly_def, continuousAt_mkFun_starNBondGraph_vertex_iff, Fin.forall_fin_succ]
  simp only [Fin.cases_zero, Fin.cases_succ]
  rw [tendsto_neg_Ioi_zero_iff_continuousWithinAt_Iic (fun x ↦ u₁ x t)]

end Papers.arxiv_2610_06631
