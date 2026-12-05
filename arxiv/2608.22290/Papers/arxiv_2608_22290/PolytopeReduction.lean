module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heng Guo, Mark Jerrum, "Approximate
   counting of vertices of 0/1 polytopes: a stronger hardness result", arXiv:2608.22290,
   https://arxiv.org/abs/2608.22290. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.Complexity.ApproximateCounting.Basic
public import Papers.arxiv_2608_22290.Defs

import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Polytope Extreme-Point Integrality and Reduction from `#Hom(H_4)` (Lemma 2)

Formalizes the perturbation argument and parsimonious / `AP`-reduction of Section 2 of Guo and
Jerrum (`arXiv:2608.22290`):

1. **Semantic inequality characterization (`mem_retPolytope_iff`)**: characterizes membership in
   $(Q(G, \mathbf{S})).\mathrm{polyhedron}$ by the box bounds $0 \le y_j \le 1$, edge lower bounds
   $s_u + s_v \ge 2$, and singleton-pin equalities.
2. **Integrality of extreme points** (`retPolytopeInput_mem_promise`,
   `homPolytopeInput_mem_promise`):
   * No extreme point has two fractional coordinates in the same block (`not_both_frac_of_extreme`),
     so every fractional block is unpinned and has block sum $s_v \notin \{0, 1, 2\}$.
   * Along the tight-edge subgraph $T$, connected components of fractional blocks admit a canonical
     bipartition $C = C^+ \sqcup C^-$ (`s_w = s_{v_0}` vs. `s_w = 2 - s_{v_0}`, disjoint since
     $s_{v_0} \ne 1$), and $\pm \delta$ perturbation along $C^\pm$ preserves all box, tight-edge,
     slack-edge, and pin constraints, forcing $F = \emptyset$.
3. **Exact vertex-to-retraction / homomorphism counting (`polytopeVertexCount_retPolytopeInput`,
   `polytopeVertexCount_homPolytopeInput`)** and **Lemma 2 (`hom_h4_parsimoniousReducible`,
   `hom_h4_apReducible`)**: `#Hom(H_4)` reduces parsimoniously (and hence via an `AP`-reduction)
   to `#Vertices of a 0/1 Polytope`.
-/

public section

namespace Papers.arxiv_2608_22290

open Cslib.Complexity PaperLib PaperLib.Computability Turing.MultiTapeTM
open scoped BigOperators

section Coordinates

/-- First block coordinate `2 * u` of vertex index `u : Fin k` in `Fin (2 * k)`. -/
def blockCoord0 {k : ℕ} (u : Fin k) : Fin (2 * k) :=
  ⟨2 * u.1, by omega⟩

/-- Second block coordinate `2 * u + 1` of vertex index `u : Fin k` in `Fin (2 * k)`. -/
def blockCoord1 {k : ℕ} (u : Fin k) : Fin (2 * k) :=
  ⟨2 * u.1 + 1, by omega⟩

theorem blockCoord0_ne_blockCoord1 {k : ℕ} (u : Fin k) :
    blockCoord0 u ≠ blockCoord1 u := by
  intro h
  have := congrArg Fin.val h
  dsimp [blockCoord0, blockCoord1] at this
  omega

/-- Auxiliary block sum $s_u = y_{u, 1} + y_{u, 2}$ (`arXiv:2608.22290`, Section 2). -/
def blockSum {k : ℕ} (y : Fin (2 * k) → ℝ) (u : Fin k) : ℝ :=
  y (blockCoord0 u) + y (blockCoord1 u)

/-- Semantic characterization of membership in `(retPolytopeInput I).polyhedron`. -/
theorem mem_retPolytope_iff (I : PinnedGraph H4Vertex)
    (y : Fin (2 * I.graph.distinctVertices.length) → ℝ) :
    y ∈ (retPolytopeInput I).polyhedron ↔
      (∀ j : Fin (2 * I.graph.distinctVertices.length), 0 ≤ y j ∧ y j ≤ 1) ∧
      (∀ u v : Fin I.graph.distinctVertices.length,
        I.graph.induced.Adj (I.graph.vertexEquiv u) (I.graph.vertexEquiv v) →
          2 ≤ blockSum y u + blockSum y v) ∧
      (∀ (u : Fin I.graph.distinctVertices.length) (c : H4Vertex),
        I.pinAt u = some c →
          y (blockCoord0 u) = (if c 0 then 1 else 0) ∧
          y (blockCoord1 u) = (if c 1 then 1 else 0)) :=
  mem_retPolytopeInput_polyhedron_iff I y

end Coordinates

/-! ### 2. Perturbation Proof that Every Vertex of $Q(G, \mathbf{S})$ Lies in $\{0,
  1\}^{2|V(G)|}$ -/

section ExtremePointIntegrality

private def IsFrac (r : ℝ) : Prop :=
  0 < r ∧ r < 1

private lemma zero_or_one_or_isFrac {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    (r = 0 ∨ r = 1) ∨ IsFrac r := by
  by_cases h : r = 0 ∨ r = 1
  · exact Or.inl h
  · push Not at h
    exact Or.inr ⟨lt_of_le_of_ne h0 h.1.symm, lt_of_le_of_ne h1 h.2⟩

private lemma not_isFrac_of_zero_or_one {r : ℝ} (h : r = 0 ∨ r = 1) : ¬ IsFrac r := by
  rintro ⟨h0, h1⟩
  rcases h with rfl | rfl <;> linarith

private lemma not_both_frac_of_extreme (I : PinnedGraph H4Vertex)
    {y : Fin (2 * I.graph.distinctVertices.length) → ℝ}
    (hy_ext : y ∈ (retPolytopeInput I).polyhedron.extremePoints ℝ)
    (v : Fin I.graph.distinctVertices.length) :
    ¬ (IsFrac (y (blockCoord0 v)) ∧ IsFrac (y (blockCoord1 v))) := by
  rintro ⟨⟨h0_lo, h0_hi⟩, ⟨h1_lo, h1_hi⟩⟩
  have hy_mem : y ∈ (retPolytopeInput I).polyhedron := (mem_extremePoints.1 hy_ext).1
  obtain ⟨hbox, hedge, hpin⟩ := (mem_retPolytope_iff I y).1 hy_mem
  have hv_unpinned : I.pinAt v = none := by
    cases hp : I.pinAt v with
    | none => rfl
    | some c =>
      obtain ⟨hc0, _⟩ := hpin v c hp
      rcases hc0_b : c 0 <;> simp [hc0_b] at hc0 <;> linarith
  let δ : ℝ :=
    min (min (y (blockCoord0 v)) (1 - y (blockCoord0 v)))
        (min (y (blockCoord1 v)) (1 - y (blockCoord1 v))) / 2
  have hδ_pos : 0 < δ := by
    dsimp only [δ]
    have hm1 : 0 < min (y (blockCoord0 v)) (1 - y (blockCoord0 v)) := lt_min h0_lo (by linarith)
    have hm2 : 0 < min (y (blockCoord1 v)) (1 - y (blockCoord1 v)) := lt_min h1_lo (by linarith)
    exact half_pos (lt_min hm1 hm2)
  have hδ0 : δ ≤ y (blockCoord0 v) ∧ δ ≤ 1 - y (blockCoord0 v) := by
    have hle : 2 * δ ≤ min (y (blockCoord0 v)) (1 - y (blockCoord0 v)) := by
      dsimp only [δ]
      linarith [min_le_left (min (y (blockCoord0 v)) (1 - y (blockCoord0 v)))
        (min (y (blockCoord1 v)) (1 - y (blockCoord1 v)))]
    exact ⟨by linarith [min_le_left (y (blockCoord0 v)) (1 - y (blockCoord0 v))],
      by linarith [min_le_right (y (blockCoord0 v)) (1 - y (blockCoord0 v))]⟩
  have hδ1 : δ ≤ y (blockCoord1 v) ∧ δ ≤ 1 - y (blockCoord1 v) := by
    have hle : 2 * δ ≤ min (y (blockCoord1 v)) (1 - y (blockCoord1 v)) := by
      dsimp only [δ]
      linarith [min_le_right (min (y (blockCoord0 v)) (1 - y (blockCoord0 v)))
        (min (y (blockCoord1 v)) (1 - y (blockCoord1 v)))]
    exact ⟨by linarith [min_le_left (y (blockCoord1 v)) (1 - y (blockCoord1 v))],
      by linarith [min_le_right (y (blockCoord1 v)) (1 - y (blockCoord1 v))]⟩
  have hne01 := blockCoord0_ne_blockCoord1 v
  let perturb (s : ℝ) (j : Fin (2 * I.graph.distinctVertices.length)) : ℝ :=
    if j = blockCoord0 v then y j + s
    else if j = blockCoord1 v then y j - s
    else y j
  have hsum_eq : ∀ (s : ℝ) (w : Fin I.graph.distinctVertices.length),
      blockSum (perturb s) w = blockSum y w := by
    intro s w
    by_cases hw : w = v
    · subst hw
      dsimp only [blockSum, perturb]
      simp only [↓reduceIte, hne01.symm]
      ring
    · have h0 : blockCoord0 w ≠ blockCoord0 v := fun h =>
        hw (Fin.ext (by have := congrArg Fin.val h; dsimp [blockCoord0] at this; omega))
      have h1 : blockCoord0 w ≠ blockCoord1 v := fun h => by
        have := congrArg Fin.val h; dsimp [blockCoord0, blockCoord1] at this; omega
      have h2 : blockCoord1 w ≠ blockCoord0 v := fun h => by
        have := congrArg Fin.val h; dsimp [blockCoord0, blockCoord1] at this; omega
      have h3 : blockCoord1 w ≠ blockCoord1 v := fun h =>
        hw (Fin.ext (by have := congrArg Fin.val h; dsimp [blockCoord1] at this; omega))
      dsimp only [blockSum, perturb]
      simp [h0, h1, h2, h3]
  have hfeas : ∀ s : ℝ, |s| ≤ δ → perturb s ∈ (retPolytopeInput I).polyhedron := by
    intro s hs
    have hs_abs := abs_le.1 hs
    rw [mem_retPolytope_iff]
    refine ⟨fun j => ?_, fun u w hadj => ?_, fun u c hpu => ?_⟩
    · dsimp only [perturb]
      by_cases hj0 : j = blockCoord0 v
      · subst hj0; simp only [↓reduceIte]; exact ⟨by linarith, by linarith⟩
      · simp only [hj0, ↓reduceIte]
        by_cases hj1 : j = blockCoord1 v
        · subst hj1; simp only [↓reduceIte]; exact ⟨by linarith, by linarith⟩
        · simp only [hj1, ↓reduceIte]; exact hbox j
    · rw [hsum_eq, hsum_eq]; exact hedge u w hadj
    · have huv : u ≠ v := fun heq => by subst heq; simp [hv_unpinned] at hpu
      have h0 : blockCoord0 u ≠ blockCoord0 v := fun h =>
        huv (Fin.ext (by have := congrArg Fin.val h; dsimp [blockCoord0] at this; omega))
      have h1 : blockCoord0 u ≠ blockCoord1 v := fun h => by
        have := congrArg Fin.val h; dsimp [blockCoord0, blockCoord1] at this; omega
      have h2 : blockCoord1 u ≠ blockCoord0 v := fun h => by
        have := congrArg Fin.val h; dsimp [blockCoord0, blockCoord1] at this; omega
      have h3 : blockCoord1 u ≠ blockCoord1 v := fun h =>
        huv (Fin.ext (by have := congrArg Fin.val h; dsimp [blockCoord1] at this; omega))
      dsimp only [perturb]
      simp only [h0, h1, h2, h3, ↓reduceIte]
      exact hpin u c hpu
  have hy_plus := hfeas δ (by rw [abs_of_pos hδ_pos])
  have hy_minus := hfeas (-δ) (by rw [abs_neg, abs_of_pos hδ_pos])
  have hmid : y ∈ openSegment ℝ (perturb δ) (perturb (-δ)) := by
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    funext j
    dsimp only [perturb, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> ring
  have heq := (mem_extremePoints_iff_left.1 hy_ext).2 _ hy_plus _ hy_minus hmid
  have hc := congrFun heq (blockCoord0 v)
  dsimp only [perturb] at hc
  simp only [↓reduceIte] at hc
  linarith

private lemma walk_blockSum_alt {k : ℕ} {T : SimpleGraph (Fin k)} {y : Fin (2 * k) → ℝ}
    (htight : ∀ {a b : Fin k}, T.Adj a b → blockSum y a + blockSum y b = 2)
    {u w : Fin k} (p : T.Walk u w) :
    blockSum y w = blockSum y u ∨ blockSum y w = 2 - blockSum y u := by
  induction p with
  | nil => exact Or.inl rfl
  | @cons a b c hab _ ih =>
    have hsum := htight hab
    rcases ih with h1 | h2
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith)

/-- **Promise validity of $Q(G, \mathbf{S})$**: for every pinned graph instance `I`,
`retPolytopeInput I` defines a bounded 0/1 polytope. -/
theorem retPolytopeInput_mem_promise (I : PinnedGraph H4Vertex) :
    retPolytopeInput I ∈ ZeroOnePolytopePromise := by
  classical
  let k := I.graph.distinctVertices.length
  rw [mem_zeroOnePolytopePromise_iff]
  change Bornology.IsBounded (retPolytopeInput I).polyhedron ∧
    ∀ y ∈ (retPolytopeInput I).polyhedron.extremePoints ℝ, ∀ j₀ : Fin (2 * k), y j₀ = 0 ∨ y j₀ = 1
  have hsub_cube : (retPolytopeInput I).polyhedron ⊆ unitCube (Fin (2 * k)) :=
    fun y hy j => ((mem_retPolytope_iff I y).1 hy).1 j
  refine ⟨isBounded_unitCube.subset hsub_cube, fun y hy_ext j₀ => ?_⟩
  have hy_mem : y ∈ (retPolytopeInput I).polyhedron := (mem_extremePoints.1 hy_ext).1
  obtain ⟨hbox, hedge, hpin⟩ := (mem_retPolytope_iff I y).1 hy_mem
  by_contra hj₀_frac
  have hj₀_f : IsFrac (y j₀) := by
    rcases zero_or_one_or_isFrac (hbox j₀).1 (hbox j₀).2 with h01 | hf
    · exact False.elim (hj₀_frac h01)
    · exact hf
  let IsFracBlock (v : Fin k) : Prop :=
    IsFrac (y (blockCoord0 v)) ∨ IsFrac (y (blockCoord1 v))
  let v₀ : Fin k := ⟨j₀.1 / 2, by omega⟩
  have hv₀_frac : IsFracBlock v₀ := by
    rcases Nat.mod_two_eq_zero_or_one j₀.1 with hmod0 | hmod1
    · left
      have hj_eq : j₀ = blockCoord0 v₀ := Fin.ext (by dsimp [blockCoord0, v₀]; omega)
      rwa [← hj_eq]
    · right
      have hj_eq : j₀ = blockCoord1 v₀ := Fin.ext (by dsimp [blockCoord1, v₀]; omega)
      rwa [← hj_eq]
  have hsum_nonint : ∀ v : Fin k,
      IsFracBlock v ↔
        (blockSum y v ≠ 0 ∧ blockSum y v ≠ 1 ∧ blockSum y v ≠ 2) := by
    intro v
    have hnot_both := not_both_frac_of_extreme I hy_ext v
    rcases zero_or_one_or_isFrac (hbox (blockCoord0 v)).1 (hbox (blockCoord0 v)).2 with h0 | hf0 <;>
    rcases zero_or_one_or_isFrac (hbox (blockCoord1 v)).1 (hbox (blockCoord1 v)).2 with h1 | hf1
    · refine ⟨fun h => False.elim (h.elim (not_isFrac_of_zero_or_one h0)
        (not_isFrac_of_zero_or_one h1)), fun hne => False.elim ?_⟩
      dsimp only [blockSum] at hne
      rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
      · exact hne.1 (by linarith)
      · exact hne.2.1 (by linarith)
      · exact hne.2.1 (by linarith)
      · exact hne.2.2 (by linarith)
    · refine ⟨fun _ => ?_, fun _ => Or.inr hf1⟩
      dsimp only [blockSum]
      rcases h0 with h0 | h0 <;>
        exact ⟨fun h => by linarith [hf1.1, hf1.2], fun h => by linarith [hf1.1, hf1.2],
          fun h => by linarith [hf1.1, hf1.2]⟩
    · refine ⟨fun _ => ?_, fun _ => Or.inl hf0⟩
      dsimp only [blockSum]
      rcases h1 with h1 | h1 <;>
        exact ⟨fun h => by linarith [hf0.1, hf0.2], fun h => by linarith [hf0.1, hf0.2],
          fun h => by linarith [hf0.1, hf0.2]⟩
    · exact False.elim (hnot_both ⟨hf0, hf1⟩)
  have hunpinned_of_frac : ∀ v : Fin k, IsFracBlock v → I.pinAt v = none := by
    intro v hv
    cases hp : I.pinAt v with
    | none => rfl
    | some c =>
      obtain ⟨hc0, hc1⟩ := hpin v c hp
      rcases hv with ⟨h0a, h0b⟩ | ⟨h1a, h1b⟩
      · rcases hc0_b : c 0 <;> simp [hc0_b] at hc0 <;> linarith
      · rcases hc1_b : c 1 <;> simp [hc1_b] at hc1 <;> linarith
  let T : SimpleGraph (Fin k) :=
    { Adj := fun u w =>
        I.graph.induced.Adj (I.graph.vertexEquiv u) (I.graph.vertexEquiv w) ∧
        blockSum y u + blockSum y w = 2
      symm := ⟨fun u w ⟨hadj, hsum⟩ => ⟨hadj.symm, by linarith⟩⟩
      loopless := ⟨fun u ⟨hadj, _⟩ => I.graph.induced.loopless.irrefl _ hadj⟩ }
  set s₀ := blockSum y v₀
  have hs₀_ne : s₀ ≠ 0 ∧ s₀ ≠ 1 ∧ s₀ ≠ 2 := (hsum_nonint v₀).1 hv₀_frac
  let Cfin : Finset (Fin k) := Finset.univ.filter fun w => T.Reachable v₀ w
  have hv₀_mem : v₀ ∈ Cfin := by simp [Cfin]
  have hC_ne : Cfin.Nonempty := ⟨v₀, hv₀_mem⟩
  have hC_alt : ∀ w ∈ Cfin, blockSum y w = s₀ ∨ blockSum y w = 2 - s₀ := by
    intro w hw
    simp only [Cfin, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    obtain ⟨p⟩ := hw
    exact walk_blockSum_alt (T := T) (fun h => h.2) p
  have hC_frac : ∀ w ∈ Cfin, IsFracBlock w := by
    intro w hw
    rw [hsum_nonint]
    rcases hC_alt w hw with heq | heq
    · rw [heq]; exact hs₀_ne
    · exact ⟨fun h => hs₀_ne.2.2 (by linarith),
        fun h => hs₀_ne.2.1 (by linarith),
        fun h => hs₀_ne.1 (by linarith)⟩
  -- Pick unique fractional coordinate in each fractional block:
  let fCoord (w : Fin k) : Fin (2 * k) :=
    if IsFrac (y (blockCoord0 w)) then blockCoord0 w else blockCoord1 w
  let blkOf (j : Fin (2 * k)) : Fin k := ⟨j.1 / 2, by omega⟩
  have hblk_fCoord : ∀ w : Fin k, blkOf (fCoord w) = w := by
    intro w
    dsimp only [fCoord, blkOf]
    split_ifs <;> (ext; dsimp [blockCoord0, blockCoord1]; omega)
  have hfCoord_frac : ∀ w ∈ Cfin, IsFrac (y (fCoord w)) := by
    intro w hw
    dsimp only [fCoord]
    split_ifs with h0
    · exact h0
    · exact (hC_frac w hw).resolve_left h0
  let boxMargin (w : Fin k) : ℝ := min (y (fCoord w)) (1 - y (fCoord w))
  let δ_box : ℝ := Cfin.inf' hC_ne boxMargin
  have hδ_box_pos : 0 < δ_box := by
    dsimp only [δ_box]
    rw [Finset.lt_inf'_iff]
    intro w hw
    obtain ⟨hlo, hhi⟩ := hfCoord_frac w hw
    exact lt_min hlo (by linarith)
  let SlackPairs : Finset (Fin k × Fin k) :=
    Finset.univ.filter fun uv =>
      I.graph.induced.Adj (I.graph.vertexEquiv uv.1) (I.graph.vertexEquiv uv.2) ∧
      2 < blockSum y uv.1 + blockSum y uv.2
  let δ_edge : ℝ :=
    if hs : SlackPairs.Nonempty then
      SlackPairs.inf' hs (fun uv => (blockSum y uv.1 + blockSum y uv.2 - 2) / 3)
    else 1
  have hδ_edge_pos : 0 < δ_edge := by
    dsimp only [δ_edge]
    split_ifs with hs
    · rw [Finset.lt_inf'_iff]
      intro uv huv
      simp only [SlackPairs, Finset.mem_filter, Finset.mem_univ, true_and] at huv
      linarith
    · exact zero_lt_one
  let δ : ℝ := min δ_box δ_edge / 2
  have hδ_pos : 0 < δ := half_pos (lt_min hδ_box_pos hδ_edge_pos)
  let signC (w : Fin k) : ℝ :=
    if w ∈ Cfin then (if blockSum y w = s₀ then 1 else -1) else 0
  let perturbC (s : ℝ) (j : Fin (2 * k)) : ℝ :=
    if j = fCoord (blkOf j) then y j + s * signC (blkOf j) else y j
  have hblk0 : ∀ w : Fin k, blkOf (blockCoord0 w) = w := fun w =>
    Fin.ext (by dsimp [blkOf, blockCoord0]; omega)
  have hblk1 : ∀ w : Fin k, blkOf (blockCoord1 w) = w := fun w =>
    Fin.ext (by dsimp [blkOf, blockCoord1]; omega)
  have hsum_perturb : ∀ (s : ℝ) (w : Fin k),
      blockSum (perturbC s) w = blockSum y w + s * signC w := by
    intro s w
    have hne := blockCoord0_ne_blockCoord1 w
    dsimp only [blockSum, perturbC]
    rw [hblk0, hblk1]
    dsimp only [fCoord]
    by_cases hf0 : IsFrac (y (blockCoord0 w))
    · simp only [hf0, ↓reduceIte, hne.symm]; ring
    · simp only [hf0, ↓reduceIte, hne]; ring
  have hfeasC : ∀ s : ℝ, |s| ≤ δ → perturbC s ∈ (retPolytopeInput I).polyhedron := by
    intro s hs
    have hs_abs := abs_le.1 hs
    rw [mem_retPolytope_iff]
    refine ⟨fun j => ?_, fun u w hadj => ?_, fun u c hpu => ?_⟩
    · dsimp only [perturbC]
      split_ifs with hfc
      · by_cases hw : blkOf j ∈ Cfin
        · have hle_box : δ ≤ boxMargin (blkOf j) := by
            have h1 : 2 * δ ≤ δ_box := by dsimp [δ]; linarith [min_le_left δ_box δ_edge]
            have h2 : δ_box ≤ boxMargin (blkOf j) := Finset.inf'_le boxMargin hw
            linarith [hδ_pos]
          have hm0 : δ ≤ y (fCoord (blkOf j)) :=
            hle_box.trans (min_le_left _ _)
          have hm1 : δ ≤ 1 - y (fCoord (blkOf j)) :=
            hle_box.trans (min_le_right _ _)
          rw [← hfc] at hm0 hm1
          have hstep_abs : |s * signC (blkOf j)| ≤ δ := by
            rw [abs_mul]
            have hsc : |signC (blkOf j)| = 1 := by
              dsimp only [signC]; simp only [hw, ↓reduceIte]; split_ifs <;> norm_num
            rw [hsc, mul_one]; exact hs
          have hstep := abs_le.1 hstep_abs
          exact ⟨by linarith, by linarith⟩
        · have hsc0 : signC (blkOf j) = 0 := by simp [signC, hw]
          rw [hsc0, mul_zero, add_zero]
          exact hbox j
      · exact hbox j
    · rw [hsum_perturb, hsum_perturb]
      have hge2 := hedge u w hadj
      rcases eq_or_lt_of_le hge2 with htight_eq | hslack_lt
      · have hadjT : T.Adj u w := ⟨hadj, htight_eq.symm⟩
        by_cases huC : u ∈ Cfin
        · have hu_reach : T.Reachable v₀ u := by
            simpa [Cfin] using huC
          have hw_reach : T.Reachable v₀ w :=
            hu_reach.trans ⟨SimpleGraph.Walk.cons hadjT .nil⟩
          have hwC : w ∈ Cfin := by simpa [Cfin] using hw_reach
          have hcancel : signC u + signC w = 0 := by
            dsimp only [signC]
            simp only [huC, hwC, ↓reduceIte]
            rcases hC_alt u huC with hu_s0 | hu_2s0
            · have hw_ne : blockSum y w ≠ s₀ := fun hw_s0 => hs₀_ne.2.1 (by linarith)
              simp only [hu_s0, hw_ne, ↓reduceIte]; ring
            · have hu_ne : blockSum y u ≠ s₀ := fun hu_s0 => hs₀_ne.2.1 (by linarith)
              have hw_s0 : blockSum y w = s₀ := by linarith
              simp only [hu_ne, hw_s0, ↓reduceIte]; ring
          have hsc0 : s * signC u + s * signC w = 0 := by
            calc s * signC u + s * signC w = s * (signC u + signC w) := by ring
              _ = s * 0 := by rw [hcancel]
              _ = 0 := mul_zero s
          linarith
        · have hw_notC : w ∉ Cfin := by
            intro hwC
            have hw_reach : T.Reachable v₀ w := by simpa [Cfin] using hwC
            have hu_reach : T.Reachable v₀ u :=
              hw_reach.trans ⟨SimpleGraph.Walk.cons hadjT.symm .nil⟩
            exact huC (by simpa [Cfin] using hu_reach)
          have hsu0 : signC u = 0 := by simp [signC, huC]
          have hsw0 : signC w = 0 := by simp [signC, hw_notC]
          rw [hsu0, hsw0]; linarith
      · have huv_mem : (u, w) ∈ SlackPairs := by
          simp only [SlackPairs, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hadj, hslack_lt⟩
        have hsne : SlackPairs.Nonempty := ⟨(u, w), huv_mem⟩
        have hδ_sl : 2 * δ ≤ (blockSum y u + blockSum y w - 2) / 3 := by
          have h1 : 2 * δ ≤ δ_edge := by dsimp [δ]; linarith [min_le_right δ_box δ_edge]
          have h2 : δ_edge ≤ (blockSum y u + blockSum y w - 2) / 3 := by
            dsimp only [δ_edge]; simp only [hsne, ↓reduceDIte]
            exact Finset.inf'_le _ huv_mem
          exact h1.trans h2
        have hsu_bd : |s * signC u| ≤ δ := by
          rw [abs_mul]
          have h1 : |signC u| ≤ 1 := by
            dsimp [signC]; split_ifs <;> norm_num
          nlinarith [abs_nonneg s]
        have hsw_bd : |s * signC w| ≤ δ := by
          rw [abs_mul]
          have h1 : |signC w| ≤ 1 := by
            dsimp [signC]; split_ifs <;> norm_num
          nlinarith [abs_nonneg s]
        linarith [(abs_le.1 hsu_bd).1, (abs_le.1 hsw_bd).1, hδ_pos]
    · have hu_notC : u ∉ Cfin := by
        intro huC
        have hnone := hunpinned_of_frac u (hC_frac u huC)
        simp [hnone] at hpu
      have hsu0 : signC u = 0 := by simp [signC, hu_notC]
      dsimp only [perturbC]
      simp_rw [hblk0, hblk1, hsu0, mul_zero, add_zero, ite_self]
      exact hpin u c hpu
  have hy_plus := hfeasC δ (by rw [abs_of_pos hδ_pos])
  have hy_minus := hfeasC (-δ) (by rw [abs_neg, abs_of_pos hδ_pos])
  have hmid : y ∈ openSegment ℝ (perturbC δ) (perturbC (-δ)) := by
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    funext j
    dsimp only [perturbC, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> ring
  have heq := (mem_extremePoints_iff_left.1 hy_ext).2 _ hy_plus _ hy_minus hmid
  have hc := congrFun heq (fCoord v₀)
  dsimp only [perturbC] at hc
  rw [hblk_fCoord v₀] at hc
  simp only [↓reduceIte] at hc
  have hsv₀ : signC v₀ = 1 := by
    dsimp only [signC, s₀]
    simp only [hv₀_mem, ↓reduceIte]
  rw [hsv₀, mul_one] at hc
  linarith

/-- Every instance $Q(G)$ defines a bounded 0/1 polytope (`homPolytopeInput G ∈
ZeroOnePolytopePromise`). -/
theorem homPolytopeInput_mem_promise (G : Graph) :
    homPolytopeInput G ∈ ZeroOnePolytopePromise :=
  retPolytopeInput_mem_promise ⟨G, []⟩

end ExtremePointIntegrality

/-! ### 3. Exact Vertex Count and Lemma 2 (`#Hom(H_4) ≤_AP #Vertices of a 0/1 Polytope`) -/

section VertexBijection

/-- Exact parsimony of $Q(G, \mathbf{S})$: the number of vertices of `retPolytopeInput I` equals
`h4Graph.retCount I`. -/
theorem polytopeVertexCount_retPolytopeInput (I : PinnedGraph H4Vertex) :
    polytopeVertexCount (retPolytopeInput I) = h4Graph.retCount I := by
  classical
  let k := I.graph.distinctVertices.length
  have h01 : (retPolytopeInput I) ∈ ZeroOnePolytopePromise := retPolytopeInput_mem_promise I
  rw [polytopeVertexCount_eq_card_filter h01, h4Graph.retCount_eq_card_filter]
  change (Finset.univ.filter fun b : Fin (2 * k) → Bool =>
      zeroOnePoint b ∈ (retPolytopeInput I).polyhedron).card =
    (Finset.univ.filter fun c : Fin k → H4Vertex => _).card
  -- Explicit bijection `(Fin (2 * k) → Bool) ≃ (Fin k → H4Vertex)`:
  let toColoring (b : Fin (2 * k) → Bool) (u : Fin k) : H4Vertex :=
    fun i => if i.1 = 0 then b (blockCoord0 u) else b (blockCoord1 u)
  let fromColoring (c : Fin k → H4Vertex) (j : Fin (2 * k)) : Bool :=
    c ⟨j.1 / 2, by omega⟩ ⟨j.1 % 2, Nat.mod_lt _ (by omega)⟩
  have hleft : ∀ b : Fin (2 * k) → Bool, fromColoring (toColoring b) = b := by
    intro b
    funext j
    dsimp only [fromColoring, toColoring]
    rcases Nat.mod_two_eq_zero_or_one j.1 with h0 | h1
    · simp only [h0, ↓reduceIte]
      congr 1; ext; dsimp [blockCoord0]; omega
    · simp only [h1, one_ne_zero, ↓reduceIte]
      congr 1; ext; dsimp [blockCoord1]; omega
  have hright : ∀ c : Fin k → H4Vertex, toColoring (fromColoring c) = c := by
    intro c
    funext u i
    dsimp only [toColoring, fromColoring, blockCoord0, blockCoord1]
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte]
      congr 1 <;> (ext; dsimp; omega)
    · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte]
      congr 1 <;> (ext; dsimp; omega)
  have hsum_wt : ∀ (b : Fin (2 * k) → Bool) (u : Fin k),
      blockSum (zeroOnePoint b) u = (h4Weight (toColoring b u) : ℝ) := by
    intro b u
    rw [h4Weight_eq]
    rcases hb0 : b (blockCoord0 u) <;> rcases hb1 : b (blockCoord1 u) <;>
      · simp only [blockSum, zeroOnePoint_apply, toColoring, hb0, hb1, Fin.isValue, Fin.val_zero,
          Fin.val_one, one_ne_zero, ↓reduceIte]
        norm_num
  refine Finset.card_bij (fun b _ => toColoring b) ?_ ?_ ?_
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
    obtain ⟨_, hedge, hpin⟩ := (mem_retPolytope_iff I (zeroOnePoint b)).1 hb
    refine ⟨fun u v hadj => ?_, fun u w hpu => ?_⟩
    · have h2 := hedge u v hadj
      rw [hsum_wt, hsum_wt] at h2
      rw [h4Graph_adj_iff]
      exact_mod_cast h2
    · obtain ⟨hp0, hp1⟩ := hpin u w hpu
      funext i
      fin_cases i
      · dsimp only [toColoring, Fin.zero_eta, Fin.isValue, ↓reduceIte]
        rw [zeroOnePoint_apply] at hp0
        rcases hb0 : b (blockCoord0 u) <;> rcases hw0 : w 0 <;> simp [hb0, hw0] at hp0 ⊢
      · dsimp only [toColoring, Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte]
        rw [zeroOnePoint_apply] at hp1
        rcases hb1 : b (blockCoord1 u) <;> rcases hw1 : w 1 <;> simp [hb1, hw1] at hp1 ⊢
  · intro b₁ _ b₂ _ heq
    rw [← hleft b₁, ← hleft b₂, heq]
  · intro c hc
    refine ⟨fromColoring c, ?_, hright c⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    rw [mem_retPolytope_iff]
    refine ⟨fun j => zeroOnePoint_mem_unitCube _ j, fun u v hadj => ?_, fun u w hpu => ?_⟩
    · have hadj_h4 := hc.1 u v hadj
      rw [h4Graph_adj_iff] at hadj_h4
      rw [hsum_wt, hsum_wt, hright]
      exact_mod_cast hadj_h4
    · have hcu : c u = w := hc.2 u w hpu
      have htc : toColoring (fromColoring c) u = w := by rw [hright, hcu]
      have h0 : fromColoring c (blockCoord0 u) = w 0 := by
        simpa [toColoring] using congrFun htc 0
      have h1 : fromColoring c (blockCoord1 u) = w 1 := by
        simpa [toColoring] using congrFun htc 1
      simp [zeroOnePoint_apply, h0, h1]

/-- Exact parsimony of $Q(G)$: the number of vertices of `homPolytopeInput G` equals
`h4Graph.homCount G`. -/
theorem polytopeVertexCount_homPolytopeInput (G : Graph) :
    polytopeVertexCount (homPolytopeInput G) = h4Graph.homCount G := by
  rw [polytopeVertexCount_homPolytopeInput_eq, polytopeVertexCount_retPolytopeInput,
    LoopedGraph.retCount_of_nil_eq_homCount]

/-- **Deterministic parsimonious reduction from `#Hom(H_4)` to `#Vertices of a 0/1 Polytope`**
(`arXiv:2608.22290`, proof of Lemma 2). -/
theorem hom_h4_parsimoniousReducible :
    PromiseParsimoniousReducible encGraph encZeroOnePolytopeInput
      Set.univ ZeroOnePolytopePromise h4Graph.homCount polytopeVertexCount :=
  ⟨homPolytopeInput, computableInPolyTime_homPolytopeInput,
    fun G _ => ⟨homPolytopeInput_mem_promise G, (polytopeVertexCount_homPolytopeInput G).symm⟩⟩

/-- **Lemma 2 (`\label{lem:reduction}` of `arXiv:2608.22290`)**: `#Hom(H_4)` is `AP`-reducible to
`#Vertices of a 0/1 Polytope`. -/
theorem hom_h4_apReducible :
    PromiseAPReducible encGraph encZeroOnePolytopeInput
      Set.univ ZeroOnePolytopePromise h4Graph.homCount polytopeVertexCount :=
  hom_h4_parsimoniousReducible.promiseAPReducible

end VertexBijection

end Papers.arxiv_2608_22290
