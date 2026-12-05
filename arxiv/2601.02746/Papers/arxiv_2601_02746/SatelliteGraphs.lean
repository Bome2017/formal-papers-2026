module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Akansha, K. C. Sivakumar,
   "Affirmative Results on a Conjecture on the Column Space of the Adjacency Matrix",
   arXiv:2601.02746, https://arxiv.org/abs/2601.02746. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2601_02746/README.md. -/

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Papers.arxiv_2601_02746.Defs
public import Papers.arxiv_2601_02746.Reformulation

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 4.1: Satellite Graphs in `𝒞` Satisfying the ACK Conjecture

Formalization of Section 4.1 (`sec:graphsinC`, lines 396–592) of Akansha–Sivakumar
(`arXiv:2601.02746v1`), inside `namespace Papers.arxiv_2601_02746` under standard Lean axioms.
- Def 4.1 & Fig. 3: `SatelliteVertex`, `satelliteGraph`, `IsSatelliteGraph`.
- Thm 3 (`sat_nut`): `satelliteNullVec`, `isNutGraph_of_isSatelliteGraph`,
  `satelliteGraph_isNutGraph`, `satelliteGraph_adjNullity`.
- Thms 4–5 (`thm:ackholdsforsn`): `diam_eq_two_of_isSatelliteGraph`,
  `satisfiesCounterexampleConds_of_isSatelliteGraph`, `hasAckRowSpaceVec_of_isSatelliteGraph`.
- Remark 4.1 (`comparison1`) & `S_7` Corollary 3.1 converse counterexample:
  `isSatelliteGraph_remark_comparison`, `satelliteGraph_remark_comparison`,
  `satelliteGraph_three_counterexample_converse_cor31`.
-/

public section

namespace Papers.arxiv_2601_02746

open Matrix SimpleGraph

/-! ### 1. Canonical Satellite Vertices and Cyclic Satellite Graphs -/

/-- Canonical `2 * k + 1` vertex type: `vdom`, cycle vertices `u i`, degree-2 vertices `w i`. -/
inductive SatelliteVertex (k : ℕ) : Type
  | vdom : SatelliteVertex k
  | u : Fin k → SatelliteVertex k
  | w : Fin k → SatelliteVertex k
  deriving DecidableEq

/-- Injectivity of `SatelliteVertex.u`. -/
theorem satelliteVertex_u_injective (k : ℕ) : Function.Injective (@SatelliteVertex.u k) :=
  fun _ _ h ↦ SatelliteVertex.u.inj h

/-- Injectivity of `SatelliteVertex.w`. -/
theorem satelliteVertex_w_injective (k : ℕ) : Function.Injective (@SatelliteVertex.w k) :=
  fun _ _ h ↦ SatelliteVertex.w.inj h

private lemma disjoint_map_u_w (k : ℕ) :
    Disjoint (Finset.univ.map ⟨SatelliteVertex.u, satelliteVertex_u_injective k⟩)
      (Finset.univ.map ⟨SatelliteVertex.w, satelliteVertex_w_injective k⟩) :=
  Finset.disjoint_left.mpr fun _ ha hb ↦ by
    rcases Finset.mem_map.mp ha with ⟨_, _, rfl⟩
    rcases Finset.mem_map.mp hb with ⟨_, _, h⟩; cases h

/-- Canonical `Fintype` instance on `SatelliteVertex k`. -/
instance instFintypeSatelliteVertex (k : ℕ) : Fintype (SatelliteVertex k) :=
  Fintype.ofEquiv (Unit ⊕ Fin k ⊕ Fin k)
    { toFun := fun s ↦ match s with
        | Sum.inl () => .vdom | Sum.inr (Sum.inl i) => .u i | Sum.inr (Sum.inr i) => .w i
      invFun := fun v ↦ match v with
        | .vdom => Sum.inl () | .u i => Sum.inr (Sum.inl i) | .w i => Sum.inr (Sum.inr i)
      left_inv := fun s ↦ by rcases s with ⟨⟩ | i | i <;> rfl
      right_inv := fun v ↦ by cases v <;> rfl }

/-- `SatelliteVertex k` has cardinality `2 * k + 1`. -/
@[simp] theorem card_satelliteVertex (k : ℕ) :
    Fintype.card (SatelliteVertex k) = 2 * k + 1 := by
  have hu : (Finset.univ : Finset (SatelliteVertex k)) = insert .vdom
      (Finset.univ.map ⟨SatelliteVertex.u, satelliteVertex_u_injective k⟩ ∪
        Finset.univ.map ⟨SatelliteVertex.w, satelliteVertex_w_injective k⟩) := by
    ext x; rcases x with _ | i | i <;> simp
  rw [← Finset.card_univ, hu, Finset.card_insert_of_notMem (by simp),
    Finset.card_union_of_disjoint (disjoint_map_u_w k)]; simp; omega

/-- Canonical cyclic satellite graph on `SatelliteVertex k`: `vdom` is universal, `u` induces
`cycleGraph k`, `u i` matches `w i`, and `w` is independent. -/
def satelliteGraph (k : ℕ) : SimpleGraph (SatelliteVertex k) where
  Adj a b := match a, b with
    | .vdom, .vdom => False | .vdom, .u _ => True | .vdom, .w _ => True
    | .u _, .vdom => True | .u i, .u j => (cycleGraph k).Adj i j | .u i, .w j => i = j
    | .w _, .vdom => True | .w i, .u j => i = j | .w _, .w _ => False
  symm := ⟨by rintro (_ | i | i) (_ | j | j) h <;> first | exact h | exact h.symm⟩
  loopless := ⟨by rintro (_ | i | i) h; exacts [h, (cycleGraph k).loopless.irrefl i h, h]⟩

/-- Definitional expansion of adjacency in `satelliteGraph k`. -/
theorem satelliteGraph_def (k : ℕ) (a b : SatelliteVertex k) :
    (satelliteGraph k).Adj a b = match a, b with
      | .vdom, .vdom => False | .vdom, .u _ => True | .vdom, .w _ => True
      | .u _, .vdom => True | .u i, .u j => (cycleGraph k).Adj i j | .u i, .w j => i = j
      | .w _, .vdom => True | .w i, .u j => i = j | .w _, .w _ => False := by rfl

theorem not_satelliteGraph_adj_vdom_vdom (k : ℕ) :
    ¬ (satelliteGraph k).Adj .vdom .vdom := by rw [satelliteGraph_def]; exact not_false
@[simp] theorem satelliteGraph_adj_vdom_u (k : ℕ) (i : Fin k) :
    (satelliteGraph k).Adj .vdom (.u i) := by rw [satelliteGraph_def]; trivial
@[simp] theorem satelliteGraph_adj_u_vdom (k : ℕ) (i : Fin k) :
    (satelliteGraph k).Adj (.u i) .vdom := by rw [satelliteGraph_def]; trivial
@[simp] theorem satelliteGraph_adj_vdom_w (k : ℕ) (i : Fin k) :
    (satelliteGraph k).Adj .vdom (.w i) := by rw [satelliteGraph_def]; trivial
@[simp] theorem satelliteGraph_adj_w_vdom (k : ℕ) (i : Fin k) :
    (satelliteGraph k).Adj (.w i) .vdom := by rw [satelliteGraph_def]; trivial
@[simp] theorem satelliteGraph_adj_u_u (k : ℕ) (i j : Fin k) :
    (satelliteGraph k).Adj (.u i) (.u j) ↔ (cycleGraph k).Adj i j := by rw [satelliteGraph_def]
@[simp] theorem satelliteGraph_adj_u_w (k : ℕ) (i j : Fin k) :
    (satelliteGraph k).Adj (.u i) (.w j) ↔ i = j := by rw [satelliteGraph_def]
@[simp] theorem satelliteGraph_adj_w_u (k : ℕ) (i j : Fin k) :
    (satelliteGraph k).Adj (.w i) (.u j) ↔ i = j := by rw [satelliteGraph_def]
@[simp] theorem not_satelliteGraph_adj_w_w (k : ℕ) (i j : Fin k) :
    ¬ (satelliteGraph k).Adj (.w i) (.w j) := by rw [satelliteGraph_def]; exact not_false

/-- Decidable adjacency instance for `satelliteGraph k`. -/
instance instDecidableRelSatelliteGraphAdj (k : ℕ) : DecidableRel (satelliteGraph k).Adj
  | .vdom, .vdom => isFalse (not_satelliteGraph_adj_vdom_vdom k)
  | .vdom, .u i => isTrue (satelliteGraph_adj_vdom_u k i)
  | .vdom, .w i => isTrue (satelliteGraph_adj_vdom_w k i)
  | .u i, .vdom => isTrue (satelliteGraph_adj_u_vdom k i)
  | .u i, .u j => decidable_of_iff ((cycleGraph k).Adj i j) (satelliteGraph_adj_u_u k i j).symm
  | .u i, .w j => decidable_of_iff (i = j) (satelliteGraph_adj_u_w k i j).symm
  | .w i, .vdom => isTrue (satelliteGraph_adj_w_vdom k i)
  | .w i, .u j => decidable_of_iff (i = j) (satelliteGraph_adj_w_u k i j).symm
  | .w i, .w j => isFalse (not_satelliteGraph_adj_w_w k i j)

/-- `vdom` is universal in `satelliteGraph k`. -/
theorem satelliteGraph_isUniversal_vdom (k : ℕ) : (satelliteGraph k).IsUniversal .vdom := by
  rintro (_ | i | i) hne
  exacts [absurd rfl hne, satelliteGraph_adj_vdom_u k i, satelliteGraph_adj_vdom_w k i]

/-- Neighbor finset of `vdom` in `satelliteGraph k`. -/
theorem satelliteGraph_neighborFinset_vdom (k : ℕ) :
    (satelliteGraph k).neighborFinset .vdom =
      Finset.univ.map ⟨.u, satelliteVertex_u_injective k⟩ ∪
        Finset.univ.map ⟨.w, satelliteVertex_w_injective k⟩ := by
  ext a; rcases a with _ | i | i <;> simp [mem_neighborFinset]

/-- `vdom` has degree `2 * k` in `satelliteGraph k`. -/
@[simp] theorem satelliteGraph_degree_vdom (k : ℕ) :
    (satelliteGraph k).degree .vdom = 2 * k := by
  rw [← card_neighborFinset_eq_degree, satelliteGraph_neighborFinset_vdom,
    Finset.card_union_of_disjoint (disjoint_map_u_w k)]; simp; omega

/-- Neighbor finset of `w i` in `satelliteGraph k`. -/
theorem satelliteGraph_neighborFinset_w (k : ℕ) (i : Fin k) :
    (satelliteGraph k).neighborFinset (.w i) = {.vdom, .u i} := by
  ext a; rcases a with _ | j | j <;> simp [mem_neighborFinset, eq_comm]

/-- Every `w i` has degree `2` in `satelliteGraph k`. -/
@[simp] theorem satelliteGraph_degree_w (k : ℕ) (i : Fin k) :
    (satelliteGraph k).degree (.w i) = 2 := by
  rw [← card_neighborFinset_eq_degree, satelliteGraph_neighborFinset_w]
  exact Finset.card_pair (by intro h; cases h)

/-- Neighbor finset of `u i` in `satelliteGraph (n + 3)`. -/
theorem satelliteGraph_neighborFinset_u (n : ℕ) (i : Fin (n + 3)) :
    (satelliteGraph (n + 3)).neighborFinset (.u i) =
      {.vdom, .w i, .u (i - 1), .u (i + 1)} := by
  ext a; rcases a with _ | j | j
  · simp [mem_neighborFinset]
  · rw [mem_neighborFinset, satelliteGraph_adj_u_u, ← mem_neighborFinset,
      cycleGraph_neighborFinset]; simp
  · simp [mem_neighborFinset, eq_comm]

private lemma fin_sub_one_ne_add_one (n : ℕ) (i : Fin (n + 3)) : i - 1 ≠ i + 1 := by
  have hdeg : (cycleGraph (n + 3)).degree i = 2 := cycleGraph_degree_three_le
  rw [← card_neighborFinset_eq_degree, cycleGraph_neighborFinset] at hdeg
  intro heq; rw [heq, Finset.pair_eq_singleton, Finset.card_singleton] at hdeg; omega

/-- Every `u i` has degree `4` in `satelliteGraph k` when `3 ≤ k`. -/
@[simp] theorem satelliteGraph_degree_u {k : ℕ} (hk : 3 ≤ k) (i : Fin k) :
    (satelliteGraph k).degree (.u i) = 4 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [← card_neighborFinset_eq_degree, satelliteGraph_neighborFinset_u n i,
    Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp),
    Finset.card_pair (fun h ↦ fin_sub_one_ne_add_one n i (SatelliteVertex.u.inj h))]

/-! ### 2. Structural Characterization `IsSatelliteGraph` -/

/-- Structural satellite-graph predicate: `3 ≤ k` and `V` partitions into universal `vdom`,
`k`-set `V₄` (each with `2` neighbors in `V₄`, `1` in `V₂`), and `k`-set `V₂` (`1` in `V₄`,
`0` in `V₂`). -/
def IsSatelliteGraph {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) : Prop :=
  3 ≤ k ∧ ∃ (vdom : V) (V₄ V₂ : Finset V), vdom ∉ V₄ ∧ vdom ∉ V₂ ∧ Disjoint V₄ V₂ ∧
    (∀ v : V, v = vdom ∨ v ∈ V₄ ∨ v ∈ V₂) ∧ V₄.card = k ∧ V₂.card = k ∧ G.IsUniversal vdom ∧
    by classical exact
      (∀ u ∈ V₄, (G.neighborFinset u ∩ V₄).card = 2 ∧ (G.neighborFinset u ∩ V₂).card = 1) ∧
      (∀ w ∈ V₂, (G.neighborFinset w ∩ V₄).card = 1 ∧ (G.neighborFinset w ∩ V₂).card = 0)

/-- Definitional expansion of `IsSatelliteGraph`. -/
theorem isSatelliteGraph_def {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    IsSatelliteGraph G k = (3 ≤ k ∧ ∃ (vdom : V) (V₄ V₂ : Finset V), vdom ∉ V₄ ∧ vdom ∉ V₂ ∧
      Disjoint V₄ V₂ ∧ (∀ v : V, v = vdom ∨ v ∈ V₄ ∨ v ∈ V₂) ∧ V₄.card = k ∧ V₂.card = k ∧
      G.IsUniversal vdom ∧ by classical exact
        (∀ u ∈ V₄, (G.neighborFinset u ∩ V₄).card = 2 ∧ (G.neighborFinset u ∩ V₂).card = 1) ∧
        (∀ w ∈ V₂, (G.neighborFinset w ∩ V₄).card = 1 ∧
          (G.neighborFinset w ∩ V₂).card = 0)) := by rfl

/-- Characterization of `IsSatelliteGraph` for any decidable equality and adjacency instances. -/
@[simp] theorem isSatelliteGraph_iff {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) :
    IsSatelliteGraph G k ↔ 3 ≤ k ∧ ∃ (vdom : V) (V₄ V₂ : Finset V), vdom ∉ V₄ ∧ vdom ∉ V₂ ∧
      Disjoint V₄ V₂ ∧ (∀ v : V, v = vdom ∨ v ∈ V₄ ∨ v ∈ V₂) ∧ V₄.card = k ∧ V₂.card = k ∧
      G.IsUniversal vdom ∧
      (∀ u ∈ V₄, (G.neighborFinset u ∩ V₄).card = 2 ∧ (G.neighborFinset u ∩ V₂).card = 1) ∧
      (∀ w ∈ V₂, (G.neighborFinset w ∩ V₄).card = 1 ∧
        (G.neighborFinset w ∩ V₂).card = 0) := by rw [isSatelliteGraph_def]; convert Iff.rfl

private lemma sum_univ_split {V : Type*} [Fintype V] {M : Type*} [AddCommMonoid M]
    {vdom : V} {V₄ V₂ : Finset V} (hv4 : vdom ∉ V₄) (hv2 : vdom ∉ V₂) (hdisj : Disjoint V₄ V₂)
    (huniv : ∀ v : V, v = vdom ∨ v ∈ V₄ ∨ v ∈ V₂) (f : V → M) :
    ∑ v : V, f v = f vdom + ∑ u ∈ V₄, f u + ∑ w ∈ V₂, f w := by
  classical
  have heq : insert vdom (V₄ ∪ V₂) = Finset.univ := by
    ext v; simpa [Finset.mem_insert, Finset.mem_union] using huniv v
  rw [← heq, Finset.sum_insert (by simp [hv4, hv2]), Finset.sum_union hdisj]; abel

private lemma nf_vdom_sat {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {vdom : V} {V₄ V₂ : Finset V} (hv4 : vdom ∉ V₄) (hv2 : vdom ∉ V₂)
    (huniv : ∀ v : V, v = vdom ∨ v ∈ V₄ ∨ v ∈ V₂) (hu : G.IsUniversal vdom) :
    G.neighborFinset vdom = V₄ ∪ V₂ := by
  ext v; rw [mem_neighborFinset, Finset.mem_union]
  refine ⟨fun h ↦ ?_, fun hv ↦ hu (by rintro rfl; exact hv.elim hv4 hv2)⟩
  rcases huniv v with h0 | hv | hv
  exacts [absurd (h0 ▸ h) (G.loopless.irrefl vdom), Or.inl hv, Or.inr hv]

private lemma nf_w_sat {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {vdom : V} {V₄ V₂ : Finset V} (hv4 : vdom ∉ V₄) (hv2 : vdom ∉ V₂)
    (huniv : ∀ v : V, v = vdom ∨ v ∈ V₄ ∨ v ∈ V₂) (huniv_v : G.IsUniversal vdom)
    {w : V} (hw : w ∈ V₂) (hw4 : (G.neighborFinset w ∩ V₄).card = 1)
    (hw2 : (G.neighborFinset w ∩ V₂).card = 0) :
    ∃ u ∈ V₄, vdom ≠ u ∧ G.neighborFinset w = {vdom, u} := by
  obtain ⟨u, hue⟩ := Finset.card_eq_one.mp hw4
  have ⟨h1, h2⟩ := Finset.mem_inter.mp (hue ▸ Finset.mem_singleton_self u)
  refine ⟨u, h2, fun h ↦ hv4 (h ▸ h2), ?_⟩
  ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; refine ⟨fun hz ↦ ?_, ?_⟩
  · rcases huniv z with h | hz4 | hz2
    exacts [Or.inl h, Or.inr (by simpa [hue] using Finset.mem_inter.mpr ⟨hz, hz4⟩),
      absurd (Finset.mem_inter.mpr ⟨hz, hz2⟩) (by simp [Finset.card_eq_zero.mp hw2])]
  · rintro (rfl | rfl)
    exacts [(mem_neighborFinset G w _).mpr (huniv_v (fun h ↦ hv2 (h ▸ hw))).symm, h1]

private lemma nf_u_sat {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {vdom : V} {V₄ V₂ : Finset V} (hv4 : vdom ∉ V₄) (hv2 : vdom ∉ V₂)
    (hdisj : Disjoint V₄ V₂) (huniv : ∀ v : V, v = vdom ∨ v ∈ V₄ ∨ v ∈ V₂)
    (huniv_v : G.IsUniversal vdom) {u : V} (hu : u ∈ V₄)
    (hu4 : (G.neighborFinset u ∩ V₄).card = 2) (hu2 : (G.neighborFinset u ∩ V₂).card = 1) :
    ∃ w ∈ V₂, ∃ u₁ ∈ V₄, ∃ u₂ ∈ V₄, u₁ ≠ u₂ ∧ vdom ∉ ({w, u₁, u₂} : Finset V) ∧
      w ∉ ({u₁, u₂} : Finset V) ∧ G.neighborFinset u = {vdom, w, u₁, u₂} := by
  obtain ⟨w, hwe⟩ := Finset.card_eq_one.mp hu2
  obtain ⟨u₁, u₂, h12, hue⟩ := Finset.card_eq_two.mp hu4
  have ⟨hw1, hw'⟩ := Finset.mem_inter.mp (hwe ▸ Finset.mem_singleton_self w)
  have ⟨h1a, h1b⟩ := Finset.mem_inter.mp (by rw [hue]; simp : u₁ ∈ G.neighborFinset u ∩ V₄)
  have ⟨h2a, h2b⟩ := Finset.mem_inter.mp (by rw [hue]; simp : u₂ ∈ G.neighborFinset u ∩ V₄)
  have hw4 := Finset.disjoint_right.mp hdisj hw'
  refine ⟨w, hw', u₁, h1b, u₂, h2b, h12,
    by simp [show vdom ≠ w from fun h ↦ hv2 (h ▸ hw'),
      show vdom ≠ u₁ from fun h ↦ hv4 (h ▸ h1b), show vdom ≠ u₂ from fun h ↦ hv4 (h ▸ h2b)],
    by simp [show w ≠ u₁ from fun h ↦ hw4 (h ▸ h1b), show w ≠ u₂ from fun h ↦ hw4 (h ▸ h2b)],
    ?_⟩
  ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; refine ⟨fun hz ↦ ?_, ?_⟩
  · rcases huniv z with h | hz4 | hz2
    exacts [Or.inl h, Or.inr (Or.inr (by simpa [hue] using Finset.mem_inter.mpr ⟨hz, hz4⟩)),
      Or.inr (Or.inl (by simpa [hwe] using Finset.mem_inter.mpr ⟨hz, hz2⟩))]
  · rintro (rfl | rfl | rfl | rfl)
    exacts [(mem_neighborFinset G u _).mpr (huniv_v (fun h ↦ hv4 (h ▸ hu))).symm, hw1, h1a, h2a]

private lemma deg_vdom_sat {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} {vdom : V} {V₄ V₂ : Finset V} (hv4 : vdom ∉ V₄) (hv2 : vdom ∉ V₂)
    (hdisj : Disjoint V₄ V₂) (huniv : ∀ v : V, v = vdom ∨ v ∈ V₄ ∨ v ∈ V₂)
    (hc4 : V₄.card = k) (hc2 : V₂.card = k) (hu : G.IsUniversal vdom) : G.degree vdom = 2 * k := by
  classical
  rw [← card_neighborFinset_eq_degree, nf_vdom_sat hv4 hv2 huniv hu,
    Finset.card_union_of_disjoint hdisj, hc4, hc2]; omega

/-- Any graph satisfying `IsSatelliteGraph G k` has `2 * k + 1` vertices. -/
theorem card_eq_of_isSatelliteGraph {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (hG : IsSatelliteGraph G k) : Fintype.card V = 2 * k + 1 := by
  classical
  rcases (isSatelliteGraph_iff G k).mp hG with ⟨_, v, V₄, V₂, hv4, hv2, hd, hu, hc4, hc2, _⟩
  have h := sum_univ_split hv4 hv2 hd hu (fun _ : V ↦ (1 : ℕ))
  simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, hc4, hc2] at h; omega

/-- Any graph satisfying `IsSatelliteGraph G k` contains a universal vertex. -/
theorem exists_isUniversal_of_isSatelliteGraph {V : Type*} [Fintype V] {G : SimpleGraph V}
    {k : ℕ} (hG : IsSatelliteGraph G k) : ∃ v : V, G.IsUniversal v := by
  classical
  rcases (isSatelliteGraph_iff G k).mp hG with ⟨_, v, _, _, _, _, _, _, _, _, hu, _⟩
  exact ⟨v, hu⟩

/-- For every `k ≥ 3`, `satelliteGraph k` satisfies `IsSatelliteGraph (satelliteGraph k) k`. -/
theorem isSatelliteGraph_satelliteGraph {k : ℕ} (hk : 3 ≤ k) :
    IsSatelliteGraph (satelliteGraph k) k := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk; rw [isSatelliteGraph_iff]
  let V₄ := Finset.univ.map ⟨SatelliteVertex.u, satelliteVertex_u_injective (n + 3)⟩
  let V₂ := Finset.univ.map ⟨SatelliteVertex.w, satelliteVertex_w_injective (n + 3)⟩
  refine ⟨hk, .vdom, V₄, V₂, by simp [V₄], by simp [V₂], disjoint_map_u_w (n + 3), ?_,
    by simp [V₄], by simp [V₂], satelliteGraph_isUniversal_vdom (n + 3), ?_, ?_⟩
  · rintro (_ | i | i)
    exacts [Or.inl rfl, Or.inr (Or.inl (by simp [V₄])), Or.inr (Or.inr (by simp [V₂]))]
  · intro x hx; rcases Finset.mem_map.mp hx with ⟨i, _, rfl⟩
    change ((satelliteGraph (n + 3)).neighborFinset (.u i) ∩ V₄).card = 2 ∧
      ((satelliteGraph (n + 3)).neighborFinset (.u i) ∩ V₂).card = 1
    have hnf := satelliteGraph_neighborFinset_u n i
    exact ⟨by rw [show (satelliteGraph (n + 3)).neighborFinset (.u i) ∩ V₄ =
          {.u (i - 1), .u (i + 1)} from by
          ext z; rw [Finset.mem_inter, hnf]; rcases z with _ | j | j <;> simp [V₄, eq_comm],
        Finset.card_pair (fun h ↦ fin_sub_one_ne_add_one n i (SatelliteVertex.u.inj h))],
      by rw [show (satelliteGraph (n + 3)).neighborFinset (.u i) ∩ V₂ = {.w i} from by
        ext z; rw [Finset.mem_inter, hnf]; rcases z with _ | j | j <;> simp [V₂, eq_comm],
        Finset.card_singleton]⟩
  · intro x hx; rcases Finset.mem_map.mp hx with ⟨i, _, rfl⟩
    change ((satelliteGraph (n + 3)).neighborFinset (.w i) ∩ V₄).card = 1 ∧
      ((satelliteGraph (n + 3)).neighborFinset (.w i) ∩ V₂).card = 0
    have hnf := satelliteGraph_neighborFinset_w (n + 3) i
    exact ⟨by rw [show (satelliteGraph (n + 3)).neighborFinset (.w i) ∩ V₄ = {.u i} from by
        ext z; rw [Finset.mem_inter, hnf]; rcases z with _ | j | j <;> simp [V₄, eq_comm],
        Finset.card_singleton],
      by rw [show (satelliteGraph (n + 3)).neighborFinset (.w i) ∩ V₂ = ∅ from by
        ext z; rw [Finset.mem_inter, hnf]; rcases z with _ | j | j <;> simp [V₂],
        Finset.card_empty]⟩

/-! ### 3. Nut-Graph Theorem for Satellite Graphs -/

/-- Canonical null vector `x` of `satelliteGraph k`: `+1` on `u`, `-1` on `vdom` and `w`. -/
def satelliteNullVec (k : ℕ) (v : SatelliteVertex k) : ℝ :=
  match v with | .vdom => -1 | .u _ => 1 | .w _ => -1

/-- Definitional expansion of `satelliteNullVec`. -/
theorem satelliteNullVec_def (k : ℕ) :
    satelliteNullVec k = fun v ↦ match v with | .vdom => -1 | .u _ => 1 | .w _ => -1 := by rfl

@[simp] theorem satelliteNullVec_vdom (k : ℕ) : satelliteNullVec k .vdom = -1 := by
  rw [satelliteNullVec_def]
@[simp] theorem satelliteNullVec_u (k : ℕ) (i : Fin k) : satelliteNullVec k (.u i) = 1 := by
  rw [satelliteNullVec_def]
@[simp] theorem satelliteNullVec_w (k : ℕ) (i : Fin k) : satelliteNullVec k (.w i) = -1 := by
  rw [satelliteNullVec_def]

private lemma ker_iff_sat {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} {vdom : V} {V₄ V₂ : Finset V} (hv4 : vdom ∉ V₄)
    (hv2 : vdom ∉ V₂) (hdisj : Disjoint V₄ V₂) (huniv : ∀ v : V, v = vdom ∨ v ∈ V₄ ∨ v ∈ V₂)
    (hc4 : V₄.card = k) (hc2 : V₂.card = k) (huniv_v : G.IsUniversal vdom)
    (hV4 : ∀ u ∈ V₄, (G.neighborFinset u ∩ V₄).card = 2 ∧ (G.neighborFinset u ∩ V₂).card = 1)
    (hV2 : ∀ w ∈ V₂, (G.neighborFinset w ∩ V₄).card = 1 ∧ (G.neighborFinset w ∩ V₂).card = 0) :
    let x : V → ℝ := fun v ↦ if v ∈ V₄ then 1 else -1
    x ≠ 0 ∧ G.adjMatrix ℝ *ᵥ x = 0 ∧ ∀ y : V → ℝ, G.adjMatrix ℝ *ᵥ y = 0 → y = (-y vdom) • x := by
  intro x
  have hx4 : ∀ u ∈ V₄, x u = 1 := fun u hu ↦ by simp [x, hu]
  have hx2 : ∀ w ∈ V₂, x w = -1 := fun w hw ↦ by simp [x, Finset.disjoint_right.mp hdisj hw]
  have hxv : x vdom = -1 := by simp [x, hv4]
  have hx_ker : G.adjMatrix ℝ *ᵥ x = 0 := by
    ext v; rw [adjMatrix_mulVec_apply, Pi.zero_apply]; rcases huniv v with rfl | hv | hv
    · rw [nf_vdom_sat hv4 hv2 huniv huniv_v, Finset.sum_union hdisj,
        Finset.sum_congr rfl hx4, Finset.sum_congr rfl hx2]; simp [hc4, hc2]
    · obtain ⟨w, hw, u₁, hu1, u₂, hu2, hu12, hnv, hwu, hnf⟩ :=
        nf_u_sat hv4 hv2 hdisj huniv huniv_v hv (hV4 v hv).1 (hV4 v hv).2
      rw [hnf, Finset.sum_insert hnv, Finset.sum_insert hwu, Finset.sum_pair hu12,
        hxv, hx2 w hw, hx4 u₁ hu1, hx4 u₂ hu2]; norm_num
    · obtain ⟨u, hu, hvu, hnf⟩ := nf_w_sat hv4 hv2 huniv huniv_v hv (hV2 v hv).1 (hV2 v hv).2
      rw [hnf, Finset.sum_pair hvu, hxv, hx4 u hu]; norm_num
  refine ⟨fun h0 ↦ by have hv := congrFun h0 vdom; simp [hxv] at hv, hx_ker, fun y hy ↦ ?_⟩
  have hrow : ∀ v : V, ∑ z ∈ G.neighborFinset v, y z = 0 := fun v ↦ by
    simpa [adjMatrix_mulVec_apply] using congrFun hy v
  have hy4 : ∀ u ∈ V₄, y u = -y vdom := fun u hu ↦ by
    obtain ⟨w, hwe⟩ := Finset.card_eq_one.mp (hV4 u hu).2
    have ⟨hadj, hw⟩ := Finset.mem_inter.mp (hwe ▸ Finset.mem_singleton_self w)
    obtain ⟨u', _, hvu', hnfw⟩ := nf_w_sat hv4 hv2 huniv huniv_v hw (hV2 w hw).1 (hV2 w hw).2
    have hm : u ∈ G.neighborFinset w := by rwa [mem_neighborFinset, adj_comm, ← mem_neighborFinset]
    rw [hnfw, Finset.mem_insert, Finset.mem_singleton] at hm
    have hrw := hrow w
    rw [hnfw, Finset.sum_pair hvu', ← hm.resolve_left fun h ↦ hv4 (h ▸ hu)] at hrw; linarith
  have hy2 : ∀ w ∈ V₂, y w = y vdom := fun w hw ↦ by
    obtain ⟨u, hu, _, hnfw⟩ := nf_w_sat hv4 hv2 huniv huniv_v hw (hV2 w hw).1 (hV2 w hw).2
    obtain ⟨w', _, u₁, hu1, u₂, hu2, hu12, hnv, hwu, hnfu⟩ :=
      nf_u_sat hv4 hv2 hdisj huniv huniv_v hu (hV4 u hu).1 (hV4 u hu).2
    have hm : w ∈ G.neighborFinset u := by
      rw [mem_neighborFinset, adj_comm, ← mem_neighborFinset, hnfw]; simp
    have hweq : w = w' := by
      rcases (by simpa [hnfu] using hm : w = vdom ∨ w = w' ∨ w = u₁ ∨ w = u₂) with
        rfl | rfl | rfl | rfl
      exacts [absurd hw hv2, rfl, absurd hw (Finset.disjoint_left.mp hdisj hu1),
        absurd hw (Finset.disjoint_left.mp hdisj hu2)]
    have hru := hrow u; rw [hnfu, Finset.sum_insert hnv, Finset.sum_insert hwu,
      Finset.sum_pair hu12, ← hweq, hy4 u₁ hu1, hy4 u₂ hu2] at hru; linarith
  ext v; simp only [x, Pi.smul_apply, smul_eq_mul]; rcases huniv v with rfl | hv | hv
  · simp [hv4]
  · simp [hv, hy4 v hv]
  · simp [Finset.disjoint_right.mp hdisj hv, hy2 v hv]

/-- Every graph satisfying `IsSatelliteGraph G k` is a nut graph. -/
theorem isNutGraph_of_isSatelliteGraph {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (hG : IsSatelliteGraph G k) : G.IsNutGraph := by
  classical
  rcases (isSatelliteGraph_iff G k).mp hG with
    ⟨_, vdom, V₄, V₂, hv4, hv2, hd, hu, hc4, hc2, huv, h4, h2⟩
  obtain ⟨hx_ne, hx_ker, hspan⟩ := ker_iff_sat hv4 hv2 hd hu hc4 hc2 huv h4 h2
  have hsing := (G.adjNullity_pos_iff).mp
    ((G.adjNullity_pos_iff_exists_mulVec_eq_zero).mpr ⟨_, hx_ne, hx_ker⟩)
  have hfull : ∀ y : V → ℝ, G.adjMatrix ℝ *ᵥ y = 0 → y ≠ 0 → ∀ v : V, y v ≠ 0 := fun y hy hne v ↦ by
    have hyd : y vdom ≠ 0 := fun hd0 ↦ hne (by rw [hspan y hy, hd0, neg_zero, zero_smul])
    rw [hspan y hy, Pi.smul_apply, smul_eq_mul]
    exact mul_ne_zero (neg_ne_zero.mpr hyd) (by by_cases hv4' : v ∈ V₄ <;> simp [hv4'])
  exact (isNutGraph_iff G).mpr ⟨Fintype.one_lt_card_iff_nontrivial.mp
    (by have := card_eq_of_isSatelliteGraph hG; omega),
    adjNullity_eq_one_of_full_ker G hsing hfull, hfull⟩

/-- `satelliteNullVec k` lies in `ker ((satelliteGraph k).adjMatrix ℝ)` for `3 ≤ k`. -/
theorem satelliteGraph_mulVec_nullVec {k : ℕ} (hk : 3 ≤ k) :
    (satelliteGraph k).adjMatrix ℝ *ᵥ satelliteNullVec k = 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
  ext v; rw [adjMatrix_mulVec_apply, Pi.zero_apply]; rcases v with _ | i | i
  · rw [satelliteGraph_neighborFinset_vdom, Finset.sum_union (disjoint_map_u_w (n + 3))]; simp
  · rw [satelliteGraph_neighborFinset_u n i, Finset.sum_insert (by simp),
      Finset.sum_insert (by simp),
      Finset.sum_pair (fun h ↦ fin_sub_one_ne_add_one n i (SatelliteVertex.u.inj h))]; simp
  · rw [satelliteGraph_neighborFinset_w, Finset.sum_pair (by intro h; cases h)]; simp

/-- Every cyclic satellite graph `satelliteGraph k` (`3 ≤ k`) is a nut graph. -/
theorem satelliteGraph_isNutGraph {k : ℕ} (hk : 3 ≤ k) : (satelliteGraph k).IsNutGraph :=
  isNutGraph_of_isSatelliteGraph (isSatelliteGraph_satelliteGraph hk)

/-- `satelliteGraph k` has real adjacency nullity `1` for every `k ≥ 3`. -/
theorem satelliteGraph_adjNullity {k : ℕ} (hk : 3 ≤ k) : (satelliteGraph k).adjNullity = 1 :=
  ((isNutGraph_iff (satelliteGraph k)).mp (satelliteGraph_isNutGraph hk)).2.1

/-- For `3 ≤ k`, `ker ((satelliteGraph k).adjMatrix ℝ)` is spanned by `satelliteNullVec k`. -/
theorem satelliteGraph_adjMatrix_mulVec_eq_zero_iff {k : ℕ} (hk : 3 ≤ k)
    (y : SatelliteVertex k → ℝ) :
    (satelliteGraph k).adjMatrix ℝ *ᵥ y = 0 ↔ ∃ c : ℝ, y = c • satelliteNullVec k := by
  have hnull := satelliteGraph_adjNullity hk
  have hne : satelliteNullVec k ≠ 0 := fun h0 ↦ by have h := congrFun h0 .vdom; simp at h
  refine ⟨fun hy ↦ exists_smul_eq_of_adjNullity_eq_one hnull hne
    (satelliteGraph_mulVec_nullVec hk) y hy, ?_⟩
  rintro ⟨c, rfl⟩; rw [mulVec_smul, satelliteGraph_mulVec_nullVec hk, smul_zero]

/-! ### 4. Membership in `𝒞` and the ACK Property -/

private lemma connected_of_sat {V : Type*} {G : SimpleGraph V} {vdom : V}
    (huniv : G.IsUniversal vdom) : G.Connected := by
  classical
  have : Nonempty V := ⟨vdom⟩
  exact ⟨fun a b ↦ Reachable.trans (v := vdom)
    (if h : a = vdom then h ▸ Reachable.refl _ else (huniv (Ne.symm h)).symm.reachable)
    (if h : vdom = b then h ▸ Reachable.refl _ else (huniv h).reachable)⟩

/-- Every graph satisfying `IsSatelliteGraph G k` has diameter `2`. -/
theorem diam_eq_two_of_isSatelliteGraph {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (hG : IsSatelliteGraph G k) : G.diam = 2 := by
  classical
  rcases (isSatelliteGraph_iff G k).mp hG with
    ⟨hk, vdom, _, V₂, _, _, _, _, _, hc2, huv, _, hV2⟩
  have hconn := connected_of_sat huv
  have hed_le : G.ediam ≤ 2 := G.ediam_le_iff.mpr fun a b ↦ by
    rcases eq_or_ne a vdom with ha | ha <;> rcases eq_or_ne b vdom with hb | hb
    · rw [ha, hb]; simp
    · rw [ha]; exact (edist_le (Walk.cons (huv hb.symm) Walk.nil)).trans (by norm_num)
    · rw [hb]; exact (edist_le (Walk.cons (huv ha.symm).symm Walk.nil)).trans (by norm_num)
    · exact edist_le (Walk.cons (huv ha.symm).symm (Walk.cons (huv hb.symm) Walk.nil))
  have hed_ne : G.ediam ≠ ⊤ := have := hconn.nonempty; G.connected_iff_ediam_ne_top.mp hconn
  have hle : G.diam ≤ 2 :=
    (Nat.cast_le (α := ℕ∞)).mp (by rwa [SimpleGraph.natCast_diam_eq_ediam_iff.mpr hed_ne])
  obtain ⟨w₁, hw1, w₂, hw2, hw12⟩ := Finset.one_lt_card.mp (by omega : 1 < V₂.card)
  have hnadj : ¬ G.Adj w₁ w₂ := fun hadj ↦ by
    have hmem := Finset.mem_inter.mpr ⟨(mem_neighborFinset G w₁ w₂).mpr hadj, hw2⟩
    simp [Finset.card_eq_zero.mp (hV2 w₁ hw1).2] at hmem
  have := (hconn.one_lt_dist_of_ne_of_not_adj hw12 hnadj).trans_le (G.dist_le_diam hed_ne); omega

/-- For `k ≥ 3`, `satelliteGraph k` has diameter `2`. -/
theorem satelliteGraph_diam {k : ℕ} (hk : 3 ≤ k) : (satelliteGraph k).diam = 2 :=
  diam_eq_two_of_isSatelliteGraph (isSatelliteGraph_satelliteGraph hk)

/-- Every graph satisfying `IsSatelliteGraph G k` satisfies all eight conditions of
`SatisfiesCounterexampleConds`. -/
theorem satisfiesCounterexampleConds_of_isSatelliteGraph {V : Type*} [Fintype V]
    {G : SimpleGraph V} {k : ℕ} (hG : IsSatelliteGraph G k) :
    SatisfiesCounterexampleConds G := by
  classical
  rcases (isSatelliteGraph_iff G k).mp hG with
    ⟨hk, vdom, V₄, V₂, hv4, hv2, hd, hu, hc4, hc2, huv, h4, h2⟩
  have hnut := isNutGraph_of_isSatelliteGraph hG
  obtain ⟨_, hx_ker, _⟩ := ker_iff_sat hv4 hv2 hd hu hc4 hc2 huv h4 h2
  let x : V → ℝ := fun v ↦ if v ∈ V₄ then 1 else -1
  have hmain : G.IsMainEigenvalue 0 := by
    rw [isMainEigenvalue_zero_iff]; refine ⟨x, hx_ker, ?_⟩
    rw [sum_univ_split hv4 hv2 hd hu x,
      Finset.sum_congr rfl (fun u h ↦ show x u = 1 by simp [x, h]),
      Finset.sum_congr rfl (fun w hw ↦ show x w = -1 by simp [x, Finset.disjoint_right.mp hd hw])]
    simp [x, hv4, hc4, hc2]
  have htri_e : ∀ a b : V, G.Adj a b → ∃ c : V, G.Adj a c ∧ G.Adj b c := by
    have hv : ∀ {b : V}, G.Adj vdom b → ∃ c : V, G.Adj vdom c ∧ G.Adj b c := fun {b} hab ↦ by
      rcases hu b with h | hb | hb
      · exact absurd (h ▸ hab) (G.loopless.irrefl vdom)
      · obtain ⟨w, hw⟩ := Finset.card_eq_one.mp (h4 b hb).2
        have hm := Finset.mem_inter.mp (hw ▸ Finset.mem_singleton_self w)
        exact ⟨w, huv (fun h ↦ hv2 (h ▸ hm.2)), (mem_neighborFinset G b w).mp hm.1⟩
      · obtain ⟨u, hu'⟩ := Finset.card_eq_one.mp (h2 b hb).1
        have hm := Finset.mem_inter.mp (hu' ▸ Finset.mem_singleton_self u)
        exact ⟨u, huv (fun h ↦ hv4 (h ▸ hm.2)), (mem_neighborFinset G b u).mp hm.1⟩
    intro a b hab
    exact if ha : a = vdom then ha ▸ hv (ha ▸ hab)
      else if hb : b = vdom then let ⟨c, h1, h3⟩ := hv (hb ▸ hab.symm); ⟨c, h3, hb ▸ h1⟩
      else ⟨vdom, (huv (Ne.symm ha)).symm, (huv (Ne.symm hb)).symm⟩
  have htri_v : ∀ v : V, ∃ a b : V, G.Adj v a ∧ G.Adj a b ∧ G.Adj b v := fun v ↦ by
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < V₂.card)
    have ⟨a, ha⟩ : ∃ a : V, G.Adj v a := if hv : v = vdom
      then ⟨w, hv ▸ huv (fun h ↦ hv2 (h ▸ hw))⟩ else ⟨vdom, (huv (Ne.symm hv)).symm⟩
    obtain ⟨b, hvb, hab⟩ := htri_e v a ha; exact ⟨a, b, ha, hab, hvb.symm⟩
  have hnot_reg : ¬ ∃ d : ℕ, G.IsRegularOfDegree d := fun ⟨d, hreg⟩ ↦ by
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < V₂.card)
    obtain ⟨_, _, hvu, hnfw⟩ := nf_w_sat hv4 hv2 hu huv hw (h2 w hw).1 (h2 w hw).2
    have hdw : G.degree w = 2 := by rw [← card_neighborFinset_eq_degree, hnfw, Finset.card_pair hvu]
    have hdv := deg_vdom_sat hv4 hv2 hd hu hc4 hc2 huv; have := hreg w; have := hreg vdom; omega
  exact (satisfiesCounterexampleConds_iff G).mpr ⟨hnut.isCoreGraph, hmain, htri_v, htri_e,
    hnot_reg, connected_of_sat huv, hnut.not_isBipartite,
    Or.inl (diam_eq_two_of_isSatelliteGraph hG)⟩

/-- For every `k ≥ 3`, `satelliteGraph k` lies in `SatisfiesCounterexampleConds`. -/
theorem satelliteGraph_satisfiesCounterexampleConds {k : ℕ} (hk : 3 ≤ k) :
    SatisfiesCounterexampleConds (satelliteGraph k) :=
  satisfiesCounterexampleConds_of_isSatelliteGraph (isSatelliteGraph_satelliteGraph hk)

/-- General ACK property (`thm:ackholdsforsn`): every graph satisfying `IsSatelliteGraph G k`
admits a `{0, 1}` row-space vector not equal to any row of its adjacency matrix. -/
theorem hasAckRowSpaceVec_of_isSatelliteGraph {V : Type*} [Fintype V] {G : SimpleGraph V}
    {k : ℕ} (hG : IsSatelliteGraph G k) : G.HasAckRowSpaceVec := by
  classical
  rcases (isSatelliteGraph_iff G k).mp hG with
    ⟨hk, vdom, V₄, V₂, hv4, hv2, hd, hu, hc4, hc2, huv, h4, h2⟩
  have hnull := ((isNutGraph_iff G).mp (isNutGraph_of_isSatelliteGraph hG)).2.1
  obtain ⟨hx_ne, hx_ker, _⟩ := ker_iff_sat hv4 hv2 hd hu hc4 hc2 huv h4 h2
  let x : V → ℝ := fun v ↦ if v ∈ V₄ then 1 else -1
  obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < V₂.card)
  obtain ⟨u, hu', _, _⟩ := nf_w_sat hv4 hv2 hu huv hw (h2 w hw).1 (h2 w hw).2
  have huw : u ≠ w := fun h ↦ Finset.disjoint_left.mp hd hu' (h ▸ hw)
  have hS_zss : IsZeroSumSubset x {u, w} := by
    rw [isZeroSumSubset_iff]; refine ⟨⟨u, by simp⟩, ?_⟩
    rw [Finset.sum_pair huw]; simp [x, hu', Finset.disjoint_right.mp hd hw]
  have hS_nondup : IsNonDuplicateSubset G {u, w} := by
    rw [isNonDuplicateSubset_iff_ne_neighborFinset]; intro v heq; by_cases hv : v = vdom
    · subst hv; have hN := deg_vdom_sat hv4 hv2 hd hu hc4 hc2 huv
      rw [← card_neighborFinset_eq_degree, ← heq, Finset.card_pair huw] at hN; omega
    · have hm : vdom ∈ G.neighborFinset v :=
        (mem_neighborFinset G v vdom).mpr (huv (Ne.symm hv)).symm
      rw [← heq] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      exact hm.elim (fun h ↦ hv4 (h ▸ hu')) (fun h ↦ hv2 (h ▸ hw))
  exact (hasAckRowSpaceVec_iff_exists_isZeroSumSubset_of_adjNullity_eq_one
    hnull hx_ne hx_ker).mpr ⟨{u, w}, hS_zss, hS_nondup⟩

/-- Cyclic satellite graphs `satelliteGraph k` (`3 ≤ k`) satisfy `HasAckRowSpaceVec`. -/
theorem satelliteGraph_hasAckRowSpaceVec {k : ℕ} (hk : 3 ≤ k) :
    (satelliteGraph k).HasAckRowSpaceVec :=
  hasAckRowSpaceVec_of_isSatelliteGraph (isSatelliteGraph_satelliteGraph hk)

/-! ### 5. Comparison Invariants (`comparison1`) and `S_7` Counterexample -/

/-- Any graph satisfying `IsSatelliteGraph G k` has exactly `4 * k` edges. -/
theorem card_edgeFinset_of_isSatelliteGraph {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hG : IsSatelliteGraph G k) : G.edgeFinset.card = 4 * k := by
  classical
  rcases (isSatelliteGraph_iff G k).mp hG with
    ⟨_, vdom, V₄, V₂, hv4, hv2, hd, hu, hc4, hc2, huv, h4, h2⟩
  have hsum := G.sum_degrees_eq_twice_card_edges
  rw [sum_univ_split hv4 hv2 hd hu (fun v ↦ G.degree v)] at hsum
  have hdu : ∀ u ∈ V₄, G.degree u = 4 := fun u h ↦ by
    obtain ⟨_, _, _, _, _, _, hu12, hnv, hwu, hnfu⟩ :=
      nf_u_sat hv4 hv2 hd hu huv h (h4 u h).1 (h4 u h).2
    rw [← card_neighborFinset_eq_degree, hnfu, Finset.card_insert_of_notMem hnv,
      Finset.card_insert_of_notMem hwu, Finset.card_pair hu12]
  have hdw : ∀ w ∈ V₂, G.degree w = 2 := fun w hw ↦ by
    obtain ⟨_, _, hvu, hnfw⟩ := nf_w_sat hv4 hv2 hu huv hw (h2 w hw).1 (h2 w hw).2
    rw [← card_neighborFinset_eq_degree, hnfw, Finset.card_pair hvu]
  rw [deg_vdom_sat hv4 hv2 hd hu hc4 hc2 huv, Finset.sum_congr rfl hdu,
    Finset.sum_congr rfl hdw] at hsum
  simp only [Finset.sum_const, smul_eq_mul, hc4, hc2] at hsum; omega

/-- For `k ≥ 3`, `satelliteGraph k` has `4 * k` edges. -/
theorem satelliteGraph_card_edgeFinset {k : ℕ} (hk : 3 ≤ k) :
    (satelliteGraph k).edgeFinset.card = 4 * k :=
  card_edgeFinset_of_isSatelliteGraph (isSatelliteGraph_satelliteGraph hk)

/-- Any graph satisfying `IsSatelliteGraph G k` has adjacency rank `2 * k > 5`. -/
theorem rank_adjMatrix_of_isSatelliteGraph {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hG : IsSatelliteGraph G k) :
    (G.adjMatrix ℝ).rank = 2 * k ∧ 5 < (G.adjMatrix ℝ).rank := by
  classical
  have hk := ((isSatelliteGraph_iff G k).mp hG).1; have hc := card_eq_of_isSatelliteGraph hG
  have hn := ((isNutGraph_iff G).mp (isNutGraph_of_isSatelliteGraph hG)).2.1
  have hrn := G.rank_adjMatrix_add_adjNullity; omega

/-- Remark 4.1 (`comparison1`) invariants for general satellite graphs. -/
theorem isSatelliteGraph_remark_comparison {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hG : IsSatelliteGraph G k) :
    Fintype.card V = 2 * k + 1 ∧ (∃ v : V, G.IsUniversal v) ∧ G.diam = 2 ∧
      G.edgeFinset.card = 4 * k ∧ G.edgeFinset.card ≠ 2 * Fintype.card V - 5 ∧
      G.adjNullity = 1 ∧ (G.adjMatrix ℝ).rank = 2 * k ∧ 5 < (G.adjMatrix ℝ).rank ∧
      SatisfiesCounterexampleConds G ∧ G.HasAckRowSpaceVec := by
  have hcard := card_eq_of_isSatelliteGraph hG; have hedge := card_edgeFinset_of_isSatelliteGraph hG
  have hrk := rank_adjMatrix_of_isSatelliteGraph hG
  have hnull := ((isNutGraph_iff G).mp (isNutGraph_of_isSatelliteGraph hG)).2.1
  refine ⟨hcard, exists_isUniversal_of_isSatelliteGraph hG, diam_eq_two_of_isSatelliteGraph hG,
    hedge, by omega, hnull, hrk.1, hrk.2, satisfiesCounterexampleConds_of_isSatelliteGraph hG,
    hasAckRowSpaceVec_of_isSatelliteGraph hG⟩

/-- Remark 4.1 (`comparison1`) invariants specialized to `satelliteGraph k` (`3 ≤ k`). -/
theorem satelliteGraph_remark_comparison {k : ℕ} (hk : 3 ≤ k) :
    Fintype.card (SatelliteVertex k) = 2 * k + 1 ∧
      (satelliteGraph k).IsUniversal .vdom ∧ (satelliteGraph k).diam = 2 ∧
      (satelliteGraph k).edgeFinset.card = 4 * k ∧
      (satelliteGraph k).edgeFinset.card ≠ 2 * Fintype.card (SatelliteVertex k) - 5 ∧
      (satelliteGraph k).adjNullity = 1 ∧ ((satelliteGraph k).adjMatrix ℝ).rank = 2 * k ∧
      5 < ((satelliteGraph k).adjMatrix ℝ).rank ∧
      SatisfiesCounterexampleConds (satelliteGraph k) ∧ (satelliteGraph k).HasAckRowSpaceVec := by
  have h := isSatelliteGraph_remark_comparison (isSatelliteGraph_satelliteGraph hk)
  exact ⟨h.1, satelliteGraph_isUniversal_vdom k, h.2.2⟩

/-- The vertex degrees of `satelliteGraph 3` are precisely `{2, 4, 6}`. -/
theorem satelliteGraph_three_degrees (d : ℕ) :
    (∃ v : SatelliteVertex 3, (satelliteGraph 3).degree v = d) ↔ d = 2 ∨ d = 4 ∨ d = 6 := by
  refine ⟨?_, ?_⟩
  · rintro ⟨_ | i | i, rfl⟩
    · exact Or.inr (Or.inr (by simp))
    · exact Or.inr (Or.inl (by simp [satelliteGraph_degree_u (k := 3) (by omega)]))
    · exact Or.inl (by simp)
  · rintro (rfl | rfl | rfl)
    exacts [⟨.w 0, satelliteGraph_degree_w 3 0⟩,
      ⟨.u 0, satelliteGraph_degree_u (k := 3) (by omega) 0⟩, ⟨.vdom, satelliteGraph_degree_vdom 3⟩]

/-- Counterexample to the converse of Corollary 3.1 (`satelliteGraph 3`). -/
theorem satelliteGraph_three_counterexample_converse_cor31 :
    (satelliteGraph 3).adjNullity = 1 ∧ (satelliteGraph 3).HasAckRowSpaceVec ∧
      (∀ d : ℕ, (∃ v : SatelliteVertex 3, (satelliteGraph 3).degree v = d) ↔
        d = 2 ∨ d = 4 ∨ d = 6) ∧
      ∀ (x : SatelliteVertex 3 → ℝ), x ≠ 0 → (satelliteGraph 3).adjMatrix ℝ *ᵥ x = 0 →
        ∀ (S : Finset (SatelliteVertex 3)), IsZeroSumSubset x S →
          Even S.card ∧ ∃ v : SatelliteVertex 3, S.card = (satelliteGraph 3).degree v := by
  classical
  refine ⟨satelliteGraph_adjNullity (by omega), satelliteGraph_hasAckRowSpaceVec (by omega),
    satelliteGraph_three_degrees, fun x hx_ne hx_ker S hS ↦ ?_⟩
  obtain ⟨c, rfl⟩ := (satelliteGraph_adjMatrix_mulVec_eq_zero_iff (by omega) x).mp hx_ker
  have hc : c ≠ 0 := fun h0 ↦ hx_ne (by rw [h0, zero_smul])
  let p : SatelliteVertex 3 → Prop := fun v ↦ match v with | .u _ => True | _ => False
  have hpv : ∀ v : SatelliteVertex 3, satelliteNullVec 3 v = (if p v then 2 else 0) - 1 := by
    rintro (_ | i | i) <;> simp [p]; norm_num
  obtain ⟨hSne, hSsum⟩ := (isZeroSumSubset_iff _ S).mp hS
  have hsum : (∑ v ∈ S, (c • satelliteNullVec 3) v) =
      c * (2 * ((S.filter p).card : ℝ) - (S.card : ℝ)) := by
    simp_rw [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hpv, Finset.sum_sub_distrib,
      Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.sum_filter]
    simp only [Finset.sum_const, nsmul_eq_mul]; ring
  rw [hsum] at hSsum
  have hcard : S.card = 2 * (S.filter p).card := Nat.cast_injective (R := ℝ)
    (by push_cast; linarith [(mul_eq_zero.mp hSsum).resolve_left hc])
  have hle3 : (S.filter p).card ≤ 3 := by
    simpa using Finset.card_le_card (fun v (hv : v ∈ S.filter p) ↦ by
      rcases v with _ | i | i <;> simp [p] at hv ⊢ :
      S.filter p ⊆ Finset.univ.map ⟨.u, satelliteVertex_u_injective 3⟩)
  have hpos : 0 < S.card := Finset.card_pos.mpr hSne
  obtain ⟨v, hv⟩ := (satelliteGraph_three_degrees S.card).mpr
    (by omega : S.card = 2 ∨ S.card = 4 ∨ S.card = 6)
  exact ⟨⟨(S.filter p).card, by omega⟩, v, hv.symm⟩

end Papers.arxiv_2601_02746
