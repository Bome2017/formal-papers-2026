module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajinkya Gaikwad, Soumen Maity, Leeja R,
   "Hardness and Tractability of T_{h+1}-Free Edge Deletion", arXiv:2602.00644,
   https://arxiv.org/abs/2602.00644, DOI: https://doi.org/10.1016/j.tcs.2026.116312. Original
   paper copyright (c) 2027 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_00644.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Section 6: `4k^2` FPT Bicriteria Approximation & W[2]-Hardness of DAG Arc Deletion

This file formalizes Section 6 (`sec8`) of Gaikwad, Maity, and Leeja R,
*"Hardness and Tractability of `T_{h+1}`-Free Edge Deletion"* (arXiv:2602.00644):

1. **Self-contained `2kh`-vertex kernel** (`kernelVertices`, `kernel_equiv`, `kernel_card_le`,
   `kernel_edge_card_le`): deleting connected components of size `≤ h` preserves
   `HasTFreeEdgeDeletion G k h`, and on every yes-instance the remaining vertex set `K` satisfies
   `|K| ≤ 2 k h` and `|E(G[K])| ≤ 2 k h^2 + k` (also reused in Section 8, Theorem 16).
2. **Theorem 10 (`4k^2` FPT bicriteria approximation algorithm)**:
   * `exists_balanced_cut_of_yes`: every giant component (`> h` vertices) of a yes-instance
     contains a subset `A` of size `⌈h / 2⌉ ≤ |A| ≤ h` separated from the rest by `≤ k` edges.
   * `approxPruneLoop` / `approxAlgo`: iterative pruning parameterized by any valid balanced-cut
     oracle `IsValidCutOracle`, making at most `4 k` oracle calls.
   * `theorem10_sound` & `theorem10_complete`: if `approxAlgo` returns `some F'`, then `F'` is a
     feasible `T_{h+1}`-Free Edge Deletion set with `|F'| ≤ 4 k^2`; if `(G, k, h)` is a
     yes-instance, `approxAlgo` always returns `some F'` (never `none`).
   * `exactCutOracle` & `exactCutOracle_valid`: concrete finite-graph instantiation of
     `IsValidCutOracle` ensuring unconditional non-vacuity.
3. **Theorem 11 (`theorem-W[2]`: W[2]-hardness of `T_{h+1}`-Free Arc Deletion on DAGs)**:
   * Explicit reduction `dagRedGraph` from `HittingSetInstance` to a directed graph with
     `h = n^4` and `k' = k`.
   * `dagRedGraph_acyclic`: `dagRedGraph I` is a DAG (`DigraphIsAcyclic`).
   * `dagRedGraph_card_le`: polynomial vertex-count bound.
   * `theorem11_hittingSet_iff_dagArcDeletion`: exact parameterized reduction equivalence
     `HasHittingSet I ↔ HasTFreeArcDeletion (dagRedGraph I) I.k (I.n ^ 4)` for `2 ≤ I.n` and
     nonempty sets.
-/

@[expose] public section

namespace Papers.arxiv_2602_00644

open SimpleGraph Finset

section Kernel2kh

variable {V : Type*}

/-- The kernel vertex set `K(G, h)`: all vertices lying in connected components of `G` of size
strictly greater than `h`. -/
noncomputable def kernelVertices [Fintype V] (G : SimpleGraph V) (h : ℕ) : Finset V :=
  let _ : DecidableRel G.Reachable := Classical.decRel G.Reachable
  Finset.univ.filter fun v : V ↦ h < (Finset.univ.filter fun w : V ↦ G.Reachable v w).card

/-- No edge of `G` crosses between `kernelVertices G h` and its complement. -/
theorem mem_kernelVertices_iff_of_adj [Fintype V] {G : SimpleGraph V} {h : ℕ} {u v : V}
    (hadj : G.Adj u v) : u ∈ kernelVertices G h ↔ v ∈ kernelVertices G h := by
  classical
  have hcomp : (Finset.univ.filter fun w : V ↦ G.Reachable u w) =
      (Finset.univ.filter fun w : V ↦ G.Reachable v w) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hr ↦ hadj.symm.reachable.trans hr, fun hr ↦ hadj.reachable.trans hr⟩
  simp only [kernelVertices, Finset.mem_filter, Finset.mem_univ, true_and, hcomp]

/-- Reachability preserves membership in `kernelVertices G h`. -/
theorem mem_kernelVertices_iff_of_reachable [Fintype V] {G : SimpleGraph V} {h : ℕ} {u v : V}
    (hr : G.Reachable u v) : u ∈ kernelVertices G h ↔ v ∈ kernelVertices G h := by
  obtain ⟨p⟩ := hr
  induction p with
  | nil => exact Iff.rfl
  | cons hadj _ ih => exact (mem_kernelVertices_iff_of_adj hadj).trans ih

/-- **Kernelization equivalence**: removing all connected components of size `≤ h` preserves
`HasTFreeEdgeDeletion G k h`. -/
theorem kernel_equiv [Fintype V] (G : SimpleGraph V) (k h : ℕ) :
    HasTFreeEdgeDeletion G k h ↔
      HasTFreeEdgeDeletion (G.induce (kernelVertices G h : Set V)) k h := by
  classical
  set K := kernelVertices G h
  constructor
  · rintro ⟨F, ⟨hFsub, hFbnd⟩, hFcard⟩
    let liftEdge (e : Sym2 (K : Set V)) : Sym2 V := Sym2.map Subtype.val e
    have hlift_inj : Function.Injective liftEdge := Sym2.map.injective Subtype.val_injective
    let F' : Finset (Sym2 (K : Set V)) := Finset.univ.filter fun e ↦ liftEdge e ∈ F
    refine ⟨F', ⟨?_, ?_⟩, ?_⟩
    · intro e he
      have heF : liftEdge e ∈ F := (Finset.mem_filter.mp (Finset.mem_coe.mp he)).2
      have heG := hFsub (Finset.mem_coe.mpr heF)
      induction e using Sym2.ind with | _ a b => exact heG
    · have hle : (G.induce (K : Set V)).deleteEdges (F' : Set (Sym2 (K : Set V))) ≤
          (G.deleteEdges (F : Set (Sym2 V))).induce (K : Set V) := by
        intro a b hab
        obtain ⟨hadj, hnot⟩ := deleteEdges_adj.mp hab
        refine deleteEdges_adj.mpr ⟨hadj, fun hm ↦ hnot ?_⟩
        rw [Finset.mem_coe]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_coe.mp hm⟩
      exact (hFbnd.induce (K : Set V)).anti hle
    · have h1 : F'.card = (F'.image liftEdge).card :=
        (Finset.card_image_of_injective _ hlift_inj).symm
      have h2 : F'.image liftEdge ⊆ F := fun e he ↦ by
        obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_image.mp he
        exact (Finset.mem_filter.mp he₀).2
      exact (h1 ▸ Finset.card_le_card h2).trans hFcard
  · rintro ⟨F', ⟨hF'sub, hF'bnd⟩, hF'card⟩
    let liftEdge (e : Sym2 (K : Set V)) : Sym2 V := Sym2.map Subtype.val e
    let F : Finset (Sym2 V) := F'.image liftEdge
    refine ⟨F, ⟨?_, ?_⟩, Finset.card_image_le.trans hF'card⟩
    · intro e he
      obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he)
      have he₀G := hF'sub (Finset.mem_coe.mpr he₀)
      induction e₀ using Sym2.ind with | _ a b => exact he₀G
    · let Gdel := G.deleteEdges (F : Set (Sym2 V))
      let GKdel := (G.induce (K : Set V)).deleteEdges (F' : Set (Sym2 (K : Set V)))
      have hwalk_K : ∀ {u v : V} (p : Gdel.Walk u v) (hu : u ∈ K) (hv : v ∈ K),
          GKdel.Reachable ⟨u, hu⟩ ⟨v, hv⟩ := by
        intro u v p
        induction p with
        | nil => intro hu hv; exact Reachable.refl _
        | @cons a b c hab _ ih =>
          intro ha hc
          have habG : G.Adj a b := (deleteEdges_adj.mp hab).1
          have hb : b ∈ K := (mem_kernelVertices_iff_of_adj habG).mp ha
          have hstep : GKdel.Adj ⟨a, ha⟩ ⟨b, hb⟩ := by
            obtain ⟨hadj, hnotF⟩ := deleteEdges_adj.mp hab
            refine deleteEdges_adj.mpr ⟨hadj, fun hm ↦ hnotF ?_⟩
            rw [Finset.mem_coe]
            exact Finset.mem_image.mpr ⟨s(⟨a, ha⟩, ⟨b, hb⟩), Finset.mem_coe.mp hm, rfl⟩
          exact hstep.reachable.trans (ih hb hc)
      rw [hasBoundedComponents_iff_card_filter]
      intro v
      by_cases hv : v ∈ K
      · have hsub : (Finset.univ.filter fun w : V ↦ Gdel.Reachable v w) ⊆
            (Finset.univ.filter fun w : (K : Set V) ↦ GKdel.Reachable ⟨v, hv⟩ w).image
              Subtype.val := by
          intro w hw
          obtain ⟨p⟩ := (Finset.mem_filter.mp hw).2
          have hwK : w ∈ K := (mem_kernelVertices_iff_of_reachable
            (Reachable.mono (deleteEdges_le _) ⟨p⟩)).mp hv
          exact Finset.mem_image.mpr ⟨⟨w, hwK⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwalk_K p hv hwK⟩, rfl⟩
        calc
          (Finset.univ.filter fun w : V ↦ Gdel.Reachable v w).card
            ≤ ((Finset.univ.filter fun w : (K : Set V) ↦ GKdel.Reachable ⟨v, hv⟩ w).image
                Subtype.val).card := Finset.card_le_card hsub
          _ ≤ (Finset.univ.filter fun w : (K : Set V) ↦ GKdel.Reachable ⟨v, hv⟩ w).card :=
              Finset.card_image_le
          _ ≤ h := (hasBoundedComponents_iff_card_filter.mp hF'bnd) ⟨v, hv⟩
      · have hsub : (Finset.univ.filter fun w : V ↦ Gdel.Reachable v w) ⊆
            (Finset.univ.filter fun w : V ↦ G.Reachable v w) := fun w hw ↦
          Finset.mem_filter.mpr ⟨Finset.mem_univ w,
            Reachable.mono (deleteEdges_le _) (Finset.mem_filter.mp hw).2⟩
        have hle_G : (Finset.univ.filter fun w : V ↦ G.Reachable v w).card ≤ h := by
          simp only [K, kernelVertices, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hv
          exact hv
        exact (Finset.card_le_card hsub).trans hle_G

/-- **Kernel vertex bound (`2kh` kernel)**: On any yes-instance `HasTFreeEdgeDeletion G k h`, the
kernel vertex set satisfies `|(kernelVertices G h)| ≤ 2 * k * h`. -/
theorem kernel_card_le [Fintype V] {G : SimpleGraph V} {k h : ℕ}
    (hYes : HasTFreeEdgeDeletion G k h) :
    (kernelVertices G h).card ≤ 2 * k * h := by
  classical
  obtain ⟨F, ⟨_, hFbnd⟩, hFcard⟩ := hYes
  let G' := G.deleteEdges (F : Set (Sym2 V))
  let endpts (e : Sym2 V) : Finset V := Finset.univ.filter fun x : V ↦ x ∈ e
  have hendpts_le : ∀ e : Sym2 V, (endpts e).card ≤ 2 := by
    intro e
    induction e using Sym2.ind with
    | _ u v =>
      have hsub : endpts s(u, v) ⊆ ({u, v} : Finset V) := fun w hw ↦ by
        rcases Sym2.mem_iff.mp (Finset.mem_filter.mp hw).2 with rfl | rfl
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
  let hit : Finset V := F.biUnion endpts
  have hhit_le : hit.card ≤ 2 * k := by
    calc
      hit.card ≤ ∑ e ∈ F, (endpts e).card := Finset.card_biUnion_le
      _ ≤ ∑ _e ∈ F, 2 := Finset.sum_le_sum fun e _ ↦ hendpts_le e
      _ = F.card * 2 := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ 2 * k := by omega
  -- Every vertex `v ∈ kernelVertices G h` is reachable in `G'` from some `x ∈ hit`
  have hcover : kernelVertices G h ⊆
      hit.biUnion fun x ↦ Finset.univ.filter fun w : V ↦ G'.Reachable x w := by
    intro v hv
    have hbig : h < (Finset.univ.filter fun w : V ↦ G.Reachable v w).card :=
      (Finset.mem_filter.mp hv).2
    have hsmall : (Finset.univ.filter fun w : V ↦ G'.Reachable v w).card ≤ h :=
      (hasBoundedComponents_iff_card_filter.mp hFbnd) v
    -- There exists `w` reachable from `v` in `G` but not in `G'`
    have hex_sep : ∃ w : V, G.Reachable v w ∧ ¬ G'.Reachable v w := by
      by_contra hall; push Not at hall
      have hsub : (Finset.univ.filter fun w : V ↦ G.Reachable v w) ⊆
          (Finset.univ.filter fun w : V ↦ G'.Reachable v w) := fun w hw ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ w, hall w (Finset.mem_filter.mp hw).2⟩
      have := Finset.card_le_card hsub
      omega
    obtain ⟨w, ⟨p⟩, hnot⟩ := hex_sep
    -- Walk along `p` to find the first edge in `F`
    have hfind : ∀ {a b : V}, G.Walk a b → G'.Reachable v a → ¬ G'.Reachable v b →
        ∃ x ∈ hit, G'.Reachable x v := by
      intro a b q
      induction q with
      | nil => intro ha hna; exact (hna ha).elim
      | @cons a₁ a₂ a₃ ha₁₂ rest ih =>
        intro ha₁ hna₃
        by_cases hmemF : s(a₁, a₂) ∈ F
        · refine ⟨a₁, Finset.mem_biUnion.mpr ⟨s(a₁, a₂), hmemF,
            Finset.mem_filter.mpr ⟨Finset.mem_univ a₁, Sym2.mem_mk_left a₁ a₂⟩⟩, ha₁.symm⟩
        · have hadj' : G'.Adj a₁ a₂ :=
            deleteEdges_adj.mpr ⟨ha₁₂, fun hm ↦ hmemF (Finset.mem_coe.mp hm)⟩
          exact ih (ha₁.trans hadj'.reachable) hna₃
    obtain ⟨x, hxhit, hr⟩ := hfind p (Reachable.refl v) hnot
    exact Finset.mem_biUnion.mpr ⟨x, hxhit, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hr⟩⟩
  calc
    (kernelVertices G h).card
      ≤ (hit.biUnion fun x ↦ Finset.univ.filter fun w : V ↦ G'.Reachable x w).card :=
        Finset.card_le_card hcover
    _ ≤ ∑ x ∈ hit, (Finset.univ.filter fun w : V ↦ G'.Reachable x w).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _x ∈ hit, h :=
        Finset.sum_le_sum fun x _ ↦ (hasBoundedComponents_iff_card_filter.mp hFbnd) x
    _ = hit.card * h := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ (2 * k) * h := Nat.mul_le_mul_right h hhit_le

/-- **Kernel edge bound (`2kh^2 + k` edges)**: On any yes-instance `HasTFreeEdgeDeletion G k h`,
the induced subgraph on `kernelVertices G h` has at most `2 * k * h ^ 2 + k` edges. -/
theorem kernel_edge_card_le [Fintype V] {G : SimpleGraph V} {k h : ℕ}
    (hYes : HasTFreeEdgeDeletion G k h) :
    let _ := Classical.decEq V
    let _ : DecidableRel G.Adj := Classical.decRel G.Adj
    (G.induce (kernelVertices G h : Set V)).edgeFinset.card ≤ 2 * k * h ^ 2 + k := by
  classical
  have hKcard : (kernelVertices G h).card ≤ 2 * k * h := kernel_card_le hYes
  have hYesK : HasTFreeEdgeDeletion (G.induce (kernelVertices G h : Set V)) k h :=
    (kernel_equiv G k h).mp hYes
  obtain ⟨F, ⟨_, hFbnd⟩, hFcard⟩ := hYesK
  let GK := G.induce (kernelVertices G h : Set V)
  let GK' := GK.deleteEdges (F : Set (Sym2 (kernelVertices G h : Set V)))
  have hsub : GK.edgeFinset ⊆ F ∪ GK'.edgeFinset := by
    intro e he
    by_cases hmem : e ∈ F
    · exact Finset.mem_union_left _ hmem
    · refine Finset.mem_union_right _ ?_
      induction e using Sym2.ind with
      | _ u v =>
        exact mem_edgeFinset.mpr (deleteEdges_adj.mpr
          ⟨mem_edgeFinset.mp he, fun hm ↦ hmem (Finset.mem_coe.mp hm)⟩)
  -- Bound `GK'.edgeFinset.card ≤ |K| * h` via directed adjacency pairs `(u, v)`
  have hGK'_le : GK'.edgeFinset.card ≤ (kernelVertices G h).card * h := by
    let pairs := Finset.univ.biUnion fun u : (kernelVertices G h : Set V) ↦
      (Finset.univ.filter fun v ↦ GK'.Reachable u v).image fun v ↦ s(u, v)
    have hsub' : GK'.edgeFinset ⊆ pairs := by
      intro e he
      induction e using Sym2.ind with
      | _ u v =>
        have hadj : GK'.Adj u v := mem_edgeFinset.mp he
        exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ u, Finset.mem_image.mpr
          ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hadj.reachable⟩, rfl⟩⟩
    calc
      GK'.edgeFinset.card ≤ pairs.card := Finset.card_le_card hsub'
      _ ≤ ∑ u : (kernelVertices G h : Set V),
            ((Finset.univ.filter fun v ↦ GK'.Reachable u v).image fun v ↦ s(u, v)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ u : (kernelVertices G h : Set V),
            (Finset.univ.filter fun v ↦ GK'.Reachable u v).card :=
          Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le
      _ ≤ ∑ _u : (kernelVertices G h : Set V), h :=
          Finset.sum_le_sum fun u _ ↦ (hasBoundedComponents_iff_card_filter.mp hFbnd) u
      _ = (kernelVertices G h).card * h := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
          simp
  calc
    GK.edgeFinset.card ≤ (F ∪ GK'.edgeFinset).card := Finset.card_le_card hsub
    _ ≤ F.card + GK'.edgeFinset.card := Finset.card_union_le _ _
    _ ≤ k + (kernelVertices G h).card * h := Nat.add_le_add hFcard hGK'_le
    _ ≤ k + (2 * k * h) * h := Nat.add_le_add_left (Nat.mul_le_mul_right h hKcard) k
    _ = 2 * k * h ^ 2 + k := by ring

end Kernel2kh

section Theorem10Approx

variable {V : Type*}

/-- Cut edges in `G` between `A ⊆ U` and `U \ A`. -/
noncomputable def cutEdgesIn [Fintype V] (G : SimpleGraph V) (U A : Finset V) :
    Finset (Sym2 V) :=
  let _ := Classical.decEq V
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  G.edgeFinset.filter fun e ↦ ∃ u ∈ A, ∃ v ∈ U \ A, e = s(u, v)

/-- Existence of a balanced small cut inside a giant component of a yes-instance (core structural
lemma of Theorem 10): if `1 ≤ h`, `U` admits a `T_{h+1}`-Free Edge Deletion of size `≤ k`, and
`G[U]` has a connected component of size `> h`, then there exists `A ⊆ U` with
`⌈h / 2⌉ ≤ |A| ≤ h` and `|cutEdgesIn G U A| ≤ k`. -/
theorem exists_balanced_cut_of_yes [Fintype V] {G : SimpleGraph V} {U : Finset V} {k h : ℕ}
    (hh : 1 ≤ h) (hYes : HasTFreeEdgeDeletion (G.induce (U : Set V)) k h)
    (hGiant : ¬ HasBoundedComponents (G.induce (U : Set V)) h) :
    ∃ A : Finset V, A ⊆ U ∧ (h + 1) / 2 ≤ A.card ∧ A.card ≤ h ∧
      (cutEdgesIn G U A).card ≤ k := by
  classical
  obtain ⟨F, ⟨hFsub, hFbnd⟩, hFcard⟩ := hYes
  let GU := G.induce (U : Set V)
  let GU' := GU.deleteEdges (F : Set (Sym2 (U : Set V)))
  -- Find a giant component `C ⊆ U` of `GU` with `h < C.card`
  rw [hasBoundedComponents_iff_card_filter] at hGiant
  push Not at hGiant
  obtain ⟨u₀, hu₀_big⟩ := hGiant
  set C : Finset (U : Set V) := Finset.univ.filter fun w ↦ GU.Reachable u₀ w
  let compOf (x : (U : Set V)) : Finset (U : Set V) := Finset.univ.filter fun w ↦ GU'.Reachable x w
  let Comps : Finset (Finset (U : Set V)) := C.image compOf
  have hC_sub : ∀ B ∈ Comps, B ⊆ C ∧ 1 ≤ B.card ∧ B.card ≤ h := by
    intro B hB
    obtain ⟨x, hxC, rfl⟩ := Finset.mem_image.mp hB
    refine ⟨fun w hw ↦ ?_, Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr
      ⟨Finset.mem_univ x, Reachable.refl x⟩⟩, (hasBoundedComponents_iff_card_filter.mp hFbnd) x⟩
    have hx_r : GU.Reachable u₀ x := (Finset.mem_filter.mp hxC).2
    have hxw_r : GU.Reachable x w :=
      Reachable.mono (deleteEdges_le _) (Finset.mem_filter.mp hw).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, hx_r.trans hxw_r⟩
  have hComps_disj : Set.PairwiseDisjoint (Comps : Set (Finset (U : Set V))) id := by
    intro B₁ h1 B₂ h2 hne
    change Disjoint B₁ B₂
    obtain ⟨x₁, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨x₂, _, rfl⟩ := Finset.mem_image.mp h2
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    have hr12 : GU'.Reachable x₁ x₂ :=
      (Finset.mem_filter.mp hw1).2.trans (Finset.mem_filter.mp hw2).2.symm
    apply hne
    ext z
    simp only [compOf, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hr ↦ hr12.symm.trans hr, fun hr ↦ hr12.trans hr⟩
  have hComps_union : Comps.biUnion id = C := by
    ext w
    simp only [Finset.mem_biUnion, id_eq]
    constructor
    · rintro ⟨B, hB, hwB⟩; exact (hC_sub B hB).1 hwB
    · intro hwC
      exact ⟨compOf w, Finset.mem_image.mpr ⟨w, hwC, rfl⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ w, Reachable.refl w⟩⟩
  -- Build a subcollection `𝒮 ⊆ Comps` whose union `A_sub` has `(h + 1) / 2 ≤ |A_sub| ≤ h`
  have hex_sub : ∃ S : Finset (Finset (U : Set V)), S ⊆ Comps ∧
      (h + 1) / 2 ≤ (S.biUnion id).card ∧ (S.biUnion id).card ≤ h := by
    by_cases hlarge : ∃ B ∈ Comps, (h + 1) / 2 ≤ B.card
    · obtain ⟨B, hB, hBge⟩ := hlarge
      refine ⟨{B}, Finset.singleton_subset_iff.mpr hB, ?_, ?_⟩
      · simpa using hBge
      · simpa using (hC_sub B hB).2.2
    · push Not at hlarge
      -- Every `B ∈ Comps` has `B.card < (h + 1) / 2`, i.e., `B.card ≤ h / 2`.
      -- By induction on `T ⊆ Comps`, if `(h + 1) / 2 ≤ (T.biUnion id).card`, find `S ⊆ T`
      -- with `(h + 1) / 2 ≤ (S.biUnion id).card ≤ h`.
      have hind : ∀ T : Finset (Finset (U : Set V)), T ⊆ Comps →
          (h + 1) / 2 ≤ (T.biUnion id).card →
          ∃ S : Finset (Finset (U : Set V)), S ⊆ T ∧
            (h + 1) / 2 ≤ (S.biUnion id).card ∧ (S.biUnion id).card ≤ h := by
        intro T
        induction T using Finset.induction_on with
        | empty => intro _ hge; simp at hge; omega
        | @insert B T hBT ih =>
          intro hTsub hge
          by_cases hTge : (h + 1) / 2 ≤ (T.biUnion id).card
          · obtain ⟨S, hST, h1, h2⟩ :=
              ih (Finset.Subset.trans (Finset.subset_insert _ _) hTsub) hTge
            exact ⟨S, hST.trans (Finset.subset_insert _ _), h1, h2⟩
          · push Not at hTge
            refine ⟨insert B T, Subset.rfl, hge, ?_⟩
            have hB_lt : B.card < (h + 1) / 2 := hlarge B (hTsub (Finset.mem_insert_self _ _))
            have hcard_le : ((insert B T).biUnion id).card ≤ B.card + (T.biUnion id).card := by
              rw [Finset.biUnion_insert, id_eq]
              exact Finset.card_union_le _ _
            omega
      have hCbig : h < C.card := hu₀_big
      exact hind Comps Subset.rfl (by rw [hComps_union]; omega)
  obtain ⟨S, hSsub, hAge, hAle⟩ := hex_sub
  let A_sub : Finset (U : Set V) := S.biUnion id
  let A : Finset V := A_sub.image Subtype.val
  have hAcard : A.card = A_sub.card := Finset.card_image_of_injective _ Subtype.val_injective
  have hAsubU : A ⊆ U := by
    intro v hv
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hv
    exact x.2
  -- Every edge in `cutEdgesIn G U A` lifts to an edge of `F`
  let liftEdge (e : Sym2 (U : Set V)) : Sym2 V := Sym2.map Subtype.val e
  have hcut_sub : cutEdgesIn G U A ⊆ F.image liftEdge := by
    intro e he
    obtain ⟨heG, u, huA, v, hvUA, rfl⟩ := Finset.mem_filter.mp he
    obtain ⟨hvU, hvnotA⟩ := Finset.mem_sdiff.mp hvUA
    have huU : u ∈ U := hAsubU huA
    have hu_sub : (⟨u, huU⟩ : (U : Set V)) ∈ A_sub := by
      obtain ⟨x, hx, hxu⟩ := Finset.mem_image.mp huA
      have : x = ⟨u, huU⟩ := Subtype.ext hxu
      exact this ▸ hx
    have hv_not_sub : (⟨v, hvU⟩ : (U : Set V)) ∉ A_sub := fun hm ↦
      hvnotA (Finset.mem_image.mpr ⟨⟨v, hvU⟩, hm, rfl⟩)
    refine Finset.mem_image.mpr ⟨s(⟨u, huU⟩, ⟨v, hvU⟩), ?_, rfl⟩
    by_contra hnotF
    have hadj' : GU'.Adj ⟨u, huU⟩ ⟨v, hvU⟩ := deleteEdges_adj.mpr
      ⟨mem_edgeFinset.mp heG, fun hm ↦ hnotF (Finset.mem_coe.mp hm)⟩
    obtain ⟨B, hBS, huB⟩ := Finset.mem_biUnion.mp hu_sub
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp (hSsub hBS)
    have hvB : (⟨v, hvU⟩ : (U : Set V)) ∈ compOf x :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp huB).2.trans hadj'.reachable⟩
    exact hv_not_sub (Finset.mem_biUnion.mpr ⟨compOf x, hBS, hvB⟩)
  refine ⟨A, hAsubU, hAcard ▸ hAge, hAcard ▸ hAle, ?_⟩
  exact (Finset.card_le_card hcut_sub).trans (Finset.card_image_le.trans hFcard)

/-- Specification of an exact balanced-cut oracle (representing Cygan et al.'s Minimum Bisection
subroutine in Theorem 10): given `U : Finset V`, returns `some A` with `A ⊆ U`,
`⌈h / 2⌉ ≤ |A| ≤ h`, and `|cutEdgesIn G U A| ≤ k` whenever such a subset `A` exists, and `none`
otherwise. -/
def IsValidCutOracle [Fintype V] (G : SimpleGraph V) (k h : ℕ)
    (oracle : Finset V → Option (Finset V)) : Prop :=
  (∀ U A : Finset V, oracle U = some A →
    A ⊆ U ∧ (h + 1) / 2 ≤ A.card ∧ A.card ≤ h ∧ (cutEdgesIn G U A).card ≤ k) ∧
  (∀ U : Finset V, oracle U = none →
    ∀ A : Finset V, A ⊆ U → (h + 1) / 2 ≤ A.card → A.card ≤ h → k < (cutEdgesIn G U A).card)

/-- Concrete instantiation of `IsValidCutOracle` on any finite graph (ensuring unconditional
non-vacuity of the Theorem 10 oracle interface). -/
noncomputable def exactCutOracle [Fintype V] (G : SimpleGraph V) (k h : ℕ)
    (U : Finset V) : Option (Finset V) :=
  let _ := Classical.propDecidable
    (∃ A : Finset V, A ⊆ U ∧ (h + 1) / 2 ≤ A.card ∧ A.card ≤ h ∧ (cutEdgesIn G U A).card ≤ k)
  if hex : ∃ A : Finset V, A ⊆ U ∧ (h + 1) / 2 ≤ A.card ∧ A.card ≤ h ∧
      (cutEdgesIn G U A).card ≤ k then
    some hex.choose
  else
    none

/-- The concrete oracle `exactCutOracle` satisfies `IsValidCutOracle`. -/
theorem exactCutOracle_valid [Fintype V] (G : SimpleGraph V) (k h : ℕ) :
    IsValidCutOracle G k h (exactCutOracle G k h) := by
  classical
  constructor
  · intro U A hEq
    unfold exactCutOracle at hEq
    split_ifs at hEq with hex
    · injection hEq with hA
      exact hA ▸ hex.choose_spec
  · intro U hNone A hAU hge hle
    unfold exactCutOracle at hNone
    split_ifs at hNone with hex
    · by_contra hle'
      exact hex ⟨A, hAU, hge, hle, Nat.not_lt.mp hle'⟩

/-- Iterative pruning loop of Theorem 10, parameterized by a cut oracle and a remaining-iterations
budget `fuel`. -/
noncomputable def approxPruneLoop [Fintype V] (G : SimpleGraph V) (h : ℕ)
    (oracle : Finset V → Option (Finset V)) :
    ℕ → Finset V → Finset (Sym2 V) → Option (Finset (Sym2 V))
  | fuel, U, F_acc =>
    let _ := Classical.decEq V
    let _ := Classical.propDecidable (HasBoundedComponents (G.induce (U : Set V)) h)
    if HasBoundedComponents (G.induce (U : Set V)) h then
      some F_acc
    else
      match fuel with
      | 0 => none
      | fuel' + 1 =>
        match oracle U with
        | none => none
        | some A => approxPruneLoop G h oracle fuel' (U \ A) (F_acc ∪ cutEdgesIn G U A)

/-- Full Theorem 10 bicriteria approximation algorithm: compute the `2kh` kernel `U₀`; if
`|U₀| > 2 k h`, reject immediately; otherwise run `approxPruneLoop` for at most `4 k` rounds. -/
noncomputable def theorem10ApproxAlgo [Fintype V] (G : SimpleGraph V) (k h : ℕ)
    (oracle : Finset V → Option (Finset V)) : Option (Finset (Sym2 V)) :=
  let U₀ := kernelVertices G h
  if U₀.card ≤ 2 * k * h then
    approxPruneLoop G h oracle (4 * k) U₀ ∅
  else
    none

/-- Loop invariant for soundness of `approxPruneLoop`. -/
private lemma approxPruneLoop_sound [Fintype V] {G : SimpleGraph V} {k h : ℕ}
    {oracle : Finset V → Option (Finset V)} (hor : IsValidCutOracle G k h oracle) :
    ∀ (fuel : ℕ) (U : Finset V) (F_acc F_out : Finset (Sym2 V)),
      (F_acc : Set (Sym2 V)) ⊆ G.edgeSet →
      (∀ u v : V, (G.deleteEdges (F_acc : Set (Sym2 V))).Adj u v → (u ∈ U ↔ v ∈ U)) →
      (∀ v : V, v ∉ U →
        let _ : DecidableRel (G.deleteEdges (F_acc : Set (Sym2 V))).Reachable := Classical.decRel _
        (Finset.univ.filter fun w : V ↦
          (G.deleteEdges (F_acc : Set (Sym2 V))).Reachable v w).card ≤ h) →
      approxPruneLoop G h oracle fuel U F_acc = some F_out →
      IsTFreeEdgeDeletionSet G h F_out ∧ F_out.card ≤ F_acc.card + fuel * k := by
  classical
  intro fuel
  induction fuel with
  | zero =>
    intro U F_acc F_out hFsub hno_cross hout hEq
    unfold approxPruneLoop at hEq
    split_ifs at hEq with hbnd
    · injection hEq with hF
      subst hF
      refine ⟨⟨hFsub, ?_⟩, by simp⟩
      let Gdel := G.deleteEdges (F_acc : Set (Sym2 V))
      have hwalk_U : ∀ {u v : V}, Gdel.Walk u v → (u ∈ U ↔ v ∈ U) := by
        intro u v p
        induction p with
        | nil => exact Iff.rfl
        | cons hadj _ ih => exact (hno_cross _ _ hadj).trans ih
      rw [hasBoundedComponents_iff_card_filter]
      intro v
      by_cases hv : v ∈ U
      · have hsub : (Finset.univ.filter fun w : V ↦ Gdel.Reachable v w) ⊆
            (Finset.univ.filter fun w : (U : Set V) ↦
              (G.induce (U : Set V)).Reachable ⟨v, hv⟩ w).image Subtype.val := by
          intro w hw
          obtain ⟨p⟩ := (Finset.mem_filter.mp hw).2
          have hwU : w ∈ U := (hwalk_U p).mp hv
          have hwalk_in : ∀ {a b : V} (q : Gdel.Walk a b) (ha : a ∈ U) (hb : b ∈ U),
              (G.induce (U : Set V)).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
            intro a b q
            induction q with
            | nil => intro ha hb; exact Reachable.refl _
            | @cons x y z hxy _ ih =>
              intro hx hz
              have hy : y ∈ U := (hno_cross x y hxy).mp hx
              have hstep : (G.induce (U : Set V)).Adj ⟨x, hx⟩ ⟨y, hy⟩ := (deleteEdges_adj.mp hxy).1
              exact hstep.reachable.trans (ih hy hz)
          exact Finset.mem_image.mpr ⟨⟨w, hwU⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwalk_in p hv hwU⟩, rfl⟩
        calc
          (Finset.univ.filter fun w : V ↦ Gdel.Reachable v w).card
            ≤ ((Finset.univ.filter fun w : (U : Set V) ↦
                (G.induce (U : Set V)).Reachable ⟨v, hv⟩ w).image Subtype.val).card :=
              Finset.card_le_card hsub
          _ ≤ (Finset.univ.filter fun w : (U : Set V) ↦
                (G.induce (U : Set V)).Reachable ⟨v, hv⟩ w).card := Finset.card_image_le
          _ ≤ h := (hasBoundedComponents_iff_card_filter.mp hbnd) ⟨v, hv⟩
      · exact hout v hv
  | succ fuel ih =>
    intro U F_acc F_out hFsub hno_cross hout hEq
    unfold approxPruneLoop at hEq
    split_ifs at hEq with hbnd
    · injection hEq with hF
      subst hF
      -- Reuse the exact base-case argument
      have h0 : approxPruneLoop G h oracle 0 U F_acc = some F_acc := by
        unfold approxPruneLoop; simp [hbnd]
      have ⟨hfeas, hle⟩ := ih U F_acc F_acc hFsub hno_cross hout (by
        unfold approxPruneLoop; simp [hbnd])
      refine ⟨hfeas, hle.trans ?_⟩
      have : fuel * k ≤ (fuel + 1) * k := Nat.mul_le_mul_right k (Nat.le_succ fuel)
      omega
    · cases hOr : oracle U with
      | none => rw [hOr] at hEq; simp at hEq
      | some A =>
        rw [hOr] at hEq
        obtain ⟨hAU, _, hAle, hcut_le⟩ := hor.1 U A hOr
        let F₁ := F_acc ∪ cutEdgesIn G U A
        have hF₁_sub : (F₁ : Set (Sym2 V)) ⊆ G.edgeSet := by
          intro e he
          rcases Finset.mem_union.mp (Finset.mem_coe.mp he) with h1 | h2
          · exact hFsub (Finset.mem_coe.mpr h1)
          · exact mem_edgeFinset.mp (Finset.mem_filter.mp h2).1
        have hno_cross₁ : ∀ u v : V,
            (G.deleteEdges (F₁ : Set (Sym2 V))).Adj u v → (u ∈ U \ A ↔ v ∈ U \ A) := by
          intro u v huv
          obtain ⟨hadjG, hnotF₁⟩ := deleteEdges_adj.mp huv
          have huv0 : (G.deleteEdges (F_acc : Set (Sym2 V))).Adj u v :=
            deleteEdges_adj.mpr ⟨hadjG, fun hm ↦ hnotF₁ (Finset.mem_coe.mpr
              (Finset.mem_union_left _ (Finset.mem_coe.mp hm)))⟩
          have hUiff := hno_cross u v huv0
          have hnoA : ¬ (u ∈ A ∧ v ∈ U \ A) ∧ ¬ (v ∈ A ∧ u ∈ U \ A) := by
            constructor
            · rintro ⟨huA, hvUA⟩
              exact hnotF₁ (Finset.mem_coe.mpr (Finset.mem_union_right _
                (Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr hadjG, u, huA, v, hvUA, rfl⟩)))
            · rintro ⟨hvA, huUA⟩
              exact hnotF₁ (Finset.mem_coe.mpr (Finset.mem_union_right _
                (Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr hadjG, v, hvA, u, huUA, Sym2.eq_swap⟩)))
          simp only [Finset.mem_sdiff] at hnoA ⊢
          tauto
        have hout₁ : ∀ v : V, v ∉ U \ A →
            (Finset.univ.filter fun w : V ↦
              (G.deleteEdges (F₁ : Set (Sym2 V))).Reachable v w).card ≤ h := by
          intro v hv
          let Gdel₁ := G.deleteEdges (F₁ : Set (Sym2 V))
          have hleG : Gdel₁ ≤ G.deleteEdges (F_acc : Set (Sym2 V)) := by
            refine deleteEdges_anti fun e he ↦ ?_
            exact Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_coe.mp he))
          by_cases hvU : v ∈ U
          · have hvA : v ∈ A := by
              by_contra hnot; exact hv (Finset.mem_sdiff.mpr ⟨hvU, hnot⟩)
            have hwalk_A : ∀ {x y : V}, Gdel₁.Walk x y → x ∈ A → y ∈ A := by
              intro x y p
              induction p with
              | nil => exact id
              | @cons a b c hab _ ih =>
                intro haA
                have haU : a ∈ U := hAU haA
                have hbU : b ∈ U := (hno_cross a b (hleG hab)).mp haU
                have hbA : b ∈ A := by
                  by_contra hbnotA
                  have hbUA : b ∈ U \ A := Finset.mem_sdiff.mpr ⟨hbU, hbnotA⟩
                  have haUA : a ∈ U \ A := (hno_cross₁ a b hab).mpr hbUA
                  exact (Finset.mem_sdiff.mp haUA).2 haA
                exact ih hbA
            have hsub : (Finset.univ.filter fun w : V ↦ Gdel₁.Reachable v w) ⊆ A := by
              intro w hw
              obtain ⟨p⟩ := (Finset.mem_filter.mp hw).2
              exact hwalk_A p hvA
            exact (Finset.card_le_card hsub).trans hAle
          · have hsub : (Finset.univ.filter fun w : V ↦ Gdel₁.Reachable v w) ⊆
                (Finset.univ.filter fun w : V ↦
                  (G.deleteEdges (F_acc : Set (Sym2 V))).Reachable v w) := fun w hw ↦
              Finset.mem_filter.mpr ⟨Finset.mem_univ w,
                Reachable.mono hleG (Finset.mem_filter.mp hw).2⟩
            exact (Finset.card_le_card hsub).trans (hout v hvU)
        obtain ⟨hfeas, hcard⟩ := ih (U \ A) F₁ F_out hF₁_sub hno_cross₁ hout₁ hEq
        refine ⟨hfeas, ?_⟩
        have hF₁_card : F₁.card ≤ F_acc.card + k :=
          (Finset.card_union_le _ _).trans (Nat.add_le_add_left hcut_le _)
        have hmul : (fuel + 1) * k = fuel * k + k := by rw [Nat.add_mul, one_mul]
        omega

/-- Loop invariant for completeness of `approxPruneLoop`. -/
private lemma approxPruneLoop_complete [Fintype V] {G : SimpleGraph V} {k h : ℕ}
    (hh : 1 ≤ h) {oracle : Finset V → Option (Finset V)} (hor : IsValidCutOracle G k h oracle) :
    ∀ (fuel : ℕ) (U : Finset V) (F_acc : Finset (Sym2 V)),
      HasTFreeEdgeDeletion (G.induce (U : Set V)) k h →
      2 * U.card ≤ fuel * h + 2 * h →
      (approxPruneLoop G h oracle fuel U F_acc).isSome := by
  classical
  intro fuel
  induction fuel with
  | zero =>
    intro U F_acc _ hUle
    have hcard_le : U.card ≤ h := by omega
    have hbnd : HasBoundedComponents (G.induce (U : Set V)) h := by
      rw [hasBoundedComponents_iff_card_filter]
      intro v
      calc
        (Finset.univ.filter fun w : (U : Set V) ↦
            (G.induce (U : Set V)).Reachable v w).card
          ≤ Fintype.card (U : Set V) := Finset.card_le_univ _
        _ = U.card := Fintype.card_coe U
        _ ≤ h := hcard_le
    unfold approxPruneLoop
    simp [hbnd]
  | succ fuel ih =>
    intro U F_acc hYes hUle
    unfold approxPruneLoop
    by_cases hbnd : HasBoundedComponents (G.induce (U : Set V)) h
    · simp [hbnd]
    · simp only [hbnd, ↓reduceIte]
      cases hOr : oracle U with
      | none =>
        exfalso
        obtain ⟨A, hAU, hAge, hAle, hcut⟩ := exists_balanced_cut_of_yes hh hYes hbnd
        have hlt := hor.2 U hOr A hAU hAge hAle
        omega
      | some A =>
        obtain ⟨hAU, hAge, _, _⟩ := hor.1 U A hOr
        -- Hereditary: `G[U \ A]` is an induced subgraph of `G[U]`, hence also has a `≤ k` solution
        have hYes' : HasTFreeEdgeDeletion (G.induce ((U \ A : Finset V) : Set V)) k h := by
          obtain ⟨F, ⟨hFsub, hFbnd⟩, hFcard⟩ := hYes
          let incl (x : ((U \ A : Finset V) : Set V)) : (U : Set V) :=
            ⟨x.1, (Finset.mem_sdiff.mp x.2).1⟩
          have hincl_inj : Function.Injective incl := fun a b hab ↦
            Subtype.ext (congrArg (fun x : (U : Set V) ↦ x.1) hab)
          let liftE (e : Sym2 ((U \ A : Finset V) : Set V)) : Sym2 (U : Set V) := Sym2.map incl e
          have hlift_inj : Function.Injective liftE := Sym2.map.injective hincl_inj
          let F' := Finset.univ.filter fun e ↦ liftE e ∈ F
          refine ⟨F', ⟨?_, ?_⟩, ?_⟩
          · intro e he
            have heF : liftE e ∈ F := (Finset.mem_filter.mp (Finset.mem_coe.mp he)).2
            have heG := hFsub (Finset.mem_coe.mpr heF)
            induction e using Sym2.ind with | _ a b => exact heG
          · rw [hasBoundedComponents_iff_card_filter]
            intro v
            let G1 := (G.induce ((U \ A : Finset V) : Set V)).deleteEdges
              (F' : Set (Sym2 ((U \ A : Finset V) : Set V)))
            let G2 := (G.induce (U : Set V)).deleteEdges (F : Set (Sym2 (U : Set V)))
            have hmap_adj : ∀ a b, G1.Adj a b → G2.Adj (incl a) (incl b) := by
              intro a b hab
              obtain ⟨hadj, hnot⟩ := deleteEdges_adj.mp hab
              refine deleteEdges_adj.mpr ⟨hadj, fun hm ↦ hnot ?_⟩
              rw [Finset.mem_coe]
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_coe.mp hm⟩
            have hmap_reach : ∀ {a b}, G1.Reachable a b → G2.Reachable (incl a) (incl b) := by
              intro a b ⟨p⟩
              induction p with
              | nil => exact Reachable.refl _
              | cons h _ ih => exact (hmap_adj _ _ h).reachable.trans ih
            have hsub : (Finset.univ.filter fun w ↦ G1.Reachable v w).image incl ⊆
                Finset.univ.filter fun w ↦ G2.Reachable (incl v) w := by
              intro y hy
              obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hy
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                hmap_reach (Finset.mem_filter.mp hw).2⟩
            calc
              (Finset.univ.filter fun w ↦ G1.Reachable v w).card
                = ((Finset.univ.filter fun w ↦ G1.Reachable v w).image incl).card :=
                  (Finset.card_image_of_injective _ hincl_inj).symm
              _ ≤ (Finset.univ.filter fun w ↦ G2.Reachable (incl v) w).card :=
                  Finset.card_le_card hsub
              _ ≤ h := (hasBoundedComponents_iff_card_filter.mp hFbnd) (incl v)
          · have h1 : F'.card = (F'.image liftE).card :=
              (Finset.card_image_of_injective _ hlift_inj).symm
            have h2 : F'.image liftE ⊆ F := fun e he ↦ by
              obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_image.mp he
              exact (Finset.mem_filter.mp he₀).2
            exact (h1 ▸ Finset.card_le_card h2).trans hFcard
        have hU'_le : 2 * (U \ A).card ≤ fuel * h + 2 * h := by
          have hsdiff : (U \ A).card = U.card - A.card := Finset.card_sdiff_of_subset hAU
          have hA_le_U : A.card ≤ U.card := Finset.card_le_card hAU
          have h2A : h ≤ 2 * A.card := by omega
          have hstep : (fuel + 1) * h = fuel * h + h := by rw [Nat.add_mul, one_mul]
          omega
        exact ih (U \ A) (F_acc ∪ cutEdgesIn G U A) hYes' hU'_le

/-- **Theorem 10 (Soundness & `4k^2` approximation guarantee)**: Whenever `theorem10ApproxAlgo`
returns `some F'`, `F'` is a feasible `T_{h+1}`-Free Edge Deletion set of `G` with
`|F'| ≤ 4 * k ^ 2`. -/
theorem theorem10_sound [Fintype V] {G : SimpleGraph V} {k h : ℕ}
    {oracle : Finset V → Option (Finset V)} (hor : IsValidCutOracle G k h oracle)
    {F' : Finset (Sym2 V)} (hOut : theorem10ApproxAlgo G k h oracle = some F') :
    IsTFreeEdgeDeletionSet G h F' ∧ F'.card ≤ 4 * k ^ 2 := by
  classical
  unfold theorem10ApproxAlgo at hOut
  dsimp only at hOut
  split_ifs at hOut with hK
  have hno_cross : ∀ u v : V,
      (G.deleteEdges ((∅ : Finset (Sym2 V)) : Set (Sym2 V))).Adj u v →
        (u ∈ kernelVertices G h ↔ v ∈ kernelVertices G h) := fun u v huv ↦
    mem_kernelVertices_iff_of_adj (deleteEdges_adj.mp huv).1
  have hout : ∀ v : V, v ∉ kernelVertices G h →
      (Finset.univ.filter fun w : V ↦
        (G.deleteEdges ((∅ : Finset (Sym2 V)) : Set (Sym2 V))).Reachable v w).card ≤ h := by
    intro v hv
    simp only [Finset.coe_empty, deleteEdges_empty]
    simp only [kernelVertices, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hv
    exact hv
  obtain ⟨hfeas, hcard⟩ := approxPruneLoop_sound hor (4 * k) (kernelVertices G h) ∅ F'
    (by simp) hno_cross hout hOut
  refine ⟨hfeas, ?_⟩
  simp only [Finset.card_empty, zero_add] at hcard
  calc
    F'.card ≤ 4 * k * k := hcard
    _ = 4 * k ^ 2 := by ring

/-- **Theorem 10 (Completeness on yes-instances)**: If `1 ≤ h` and `HasTFreeEdgeDeletion G k h`,
then `theorem10ApproxAlgo G k h oracle` succeeds and returns a feasible solution `F'` with
`|F'| ≤ 4 * k ^ 2`. -/
theorem theorem10_complete [Fintype V] {G : SimpleGraph V} {k h : ℕ} (hh : 1 ≤ h)
    {oracle : Finset V → Option (Finset V)} (hor : IsValidCutOracle G k h oracle)
    (hYes : HasTFreeEdgeDeletion G k h) :
    ∃ F' : Finset (Sym2 V), theorem10ApproxAlgo G k h oracle = some F' ∧
      IsTFreeEdgeDeletionSet G h F' ∧ F'.card ≤ 4 * k ^ 2 := by
  have hKcard : (kernelVertices G h).card ≤ 2 * k * h := kernel_card_le hYes
  have hYesK : HasTFreeEdgeDeletion (G.induce (kernelVertices G h : Set V)) k h :=
    (kernel_equiv G k h).mp hYes
  have hUle : 2 * (kernelVertices G h).card ≤ (4 * k) * h + 2 * h := by
    have : 2 * (2 * k * h) = (4 * k) * h := by ring
    omega
  have hsome := approxPruneLoop_complete hh hor (4 * k) (kernelVertices G h) ∅ hYesK hUle
  obtain ⟨F', hF'⟩ := Option.isSome_iff_exists.mp hsome
  have hOut : theorem10ApproxAlgo G k h oracle = some F' := by
    unfold theorem10ApproxAlgo
    simp [hKcard, hF']
  obtain ⟨hfeas, hcard⟩ := theorem10_sound hor hOut
  exact ⟨F', hOut, hfeas, hcard⟩

end Theorem10Approx

section Theorem11DAG

/-- Vertex type of the DAG constructed in Theorem 11 (`theorem-W[2]`) from a `HittingSetInstance`
with `h = n^4`, `|V_x| = n^3`, and `|V_F| = n^4 + 1 - |F| * n^3`. -/
inductive DAGRedVertex (I : HittingSetInstance) : Type
  /-- Element entry vertex `v_x` for `x ∈ U`. -/
  | elem (x : Fin I.n)
  /-- Element exit vertex `v'_x` for `x ∈ U`. -/
  | elem' (x : Fin I.n)
  /-- Element leaf `V_x` of size `n^3 = h / n` attached to `v'_x`. -/
  | elemLeaf (x : Fin I.n) (r : Fin (I.n ^ 3))
  /-- Set vertex `v_F` for `F ∈ ℱ`. -/
  | setV (j : Fin I.m)
  /-- Set leaf `V_F` of size `(n^4 + 1) - |F| * n^3` attached to `v_F`. -/
  | setLeaf (j : Fin I.m) (r : Fin ((I.n ^ 4 + 1) - (I.sets j).card * I.n ^ 3))
  deriving DecidableEq

/-- `Fintype` instance for `DAGRedVertex I`. -/
instance instFintypeDAGRedVertex (I : HittingSetInstance) : Fintype (DAGRedVertex I) := by
  let e : DAGRedVertex I ≃
      Fin I.n ⊕ Fin I.n ⊕ (Fin I.n × Fin (I.n ^ 3)) ⊕ Fin I.m ⊕
        (Σ j : Fin I.m, Fin ((I.n ^ 4 + 1) - (I.sets j).card * I.n ^ 3)) :=
    { toFun := fun v ↦ match v with
        | .elem x => Sum.inl x
        | .elem' x => Sum.inr (Sum.inl x)
        | .elemLeaf x r => Sum.inr (Sum.inr (Sum.inl (x, r)))
        | .setV j => Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))
        | .setLeaf j r => Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨j, r⟩)))
      invFun := fun s ↦ match s with
        | Sum.inl x => .elem x
        | Sum.inr (Sum.inl x) => .elem' x
        | Sum.inr (Sum.inr (Sum.inl (x, r))) => .elemLeaf x r
        | Sum.inr (Sum.inr (Sum.inr (Sum.inl j))) => .setV j
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨j, r⟩))) => .setLeaf j r
      left_inv := fun v ↦ by cases v <;> rfl
      right_inv := fun s ↦ by
        rcases s with x | x | ⟨x, r⟩ | j | ⟨j, r⟩ <;> rfl }
  exact Fintype.ofEquiv _ e.symm

/-- Directed graph `G'` of the Theorem 11 reduction:
* `(v_F, v_x)` iff `x ∈ F`,
* `(v_F, u)` for every `u ∈ V_F`,
* `(v_x, v'_x)` for every `x ∈ U`,
* `(v'_x, u)` for every `u ∈ V_x`. -/
def dagRedGraph (I : HittingSetInstance) : Digraph (DAGRedVertex I) where
  Adj u v :=
    match u, v with
    | .setV j, .elem x => x ∈ I.sets j
    | .setV j, .setLeaf j' _ => j = j'
    | .elem x, .elem' x' => x = x'
    | .elem' x, .elemLeaf x' _ => x = x'
    | _, _ => False

/-- Topological layer function `0 < 1 < 2 < 3` certifying acyclicity of `dagRedGraph I`. -/
def dagRedLayer {I : HittingSetInstance} : DAGRedVertex I → ℕ
  | .setV _ => 0
  | .elem _ => 1
  | .elem' _ => 2
  | .elemLeaf _ _ => 3
  | .setLeaf _ _ => 3

/-- Every arc of `dagRedGraph I` strictly increases `dagRedLayer`. -/
theorem dagRedLayer_lt_of_arc {I : HittingSetInstance} {u v : DAGRedVertex I}
    (h : (dagRedGraph I).Adj u v) : dagRedLayer u < dagRedLayer v := by
  cases u <;> cases v <;> simp [dagRedGraph, dagRedLayer] at h ⊢

/-- **Theorem 11, DAG property**: `dagRedGraph I` is a directed acyclic graph. -/
theorem dagRedGraph_acyclic (I : HittingSetInstance) : DigraphIsAcyclic (dagRedGraph I) := by
  intro v hpath
  have hlt : ∀ {a b : DAGRedVertex I},
      Relation.TransGen (dagRedGraph I).Adj a b → dagRedLayer a < dagRedLayer b := by
    intro a b hab
    induction hab with
    | single h => exact dagRedLayer_lt_of_arc h
    | tail _ h ih => exact ih.trans (dagRedLayer_lt_of_arc h)
  exact lt_irrefl _ (hlt hpath)

/-- **Theorem 11, polynomial vertex-count bound**:
`|V(G')| ≤ 2 n + m + n^4 + m (n^4 + 1)`. -/
theorem dagRedGraph_card_le (I : HittingSetInstance) :
    Fintype.card (DAGRedVertex I) ≤ 2 * I.n + I.m + I.n ^ 4 + I.m * (I.n ^ 4 + 1) := by
  let e : DAGRedVertex I ≃
      Fin I.n ⊕ Fin I.n ⊕ (Fin I.n × Fin (I.n ^ 3)) ⊕ Fin I.m ⊕
        (Σ j : Fin I.m, Fin ((I.n ^ 4 + 1) - (I.sets j).card * I.n ^ 3)) :=
    { toFun := fun v ↦ match v with
        | .elem x => Sum.inl x
        | .elem' x => Sum.inr (Sum.inl x)
        | .elemLeaf x r => Sum.inr (Sum.inr (Sum.inl (x, r)))
        | .setV j => Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))
        | .setLeaf j r => Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨j, r⟩)))
      invFun := fun s ↦ match s with
        | Sum.inl x => .elem x
        | Sum.inr (Sum.inl x) => .elem' x
        | Sum.inr (Sum.inr (Sum.inl (x, r))) => .elemLeaf x r
        | Sum.inr (Sum.inr (Sum.inr (Sum.inl j))) => .setV j
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨j, r⟩))) => .setLeaf j r
      left_inv := fun v ↦ by cases v <;> rfl
      right_inv := fun s ↦ by
        rcases s with x | x | ⟨x, r⟩ | j | ⟨j, r⟩ <;> rfl }
  rw [Fintype.card_congr e]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_sigma, Fintype.card_fin]
  have hsig : ∑ j : Fin I.m, ((I.n ^ 4 + 1) - (I.sets j).card * I.n ^ 3) ≤
      I.m * (I.n ^ 4 + 1) := by
    calc
      ∑ j : Fin I.m, ((I.n ^ 4 + 1) - (I.sets j).card * I.n ^ 3)
        ≤ ∑ _j : Fin I.m, (I.n ^ 4 + 1) := Finset.sum_le_sum fun _ _ ↦ Nat.sub_le _ _
      _ = I.m * (I.n ^ 4 + 1) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hpow : I.n * I.n ^ 3 = I.n ^ 4 := by ring
  omega

/-- Helper bridging `Nat.card (reachableSet D u)` and the finite filtered cardinality. -/
private lemma natCard_reachableSet_eq {V : Type*} [Fintype V] (D : Digraph V) (u : V) :
    let _ : DecidablePred (fun w : V ↦ Relation.ReflTransGen D.Adj u w) := Classical.decPred _
    Nat.card (reachableSet D u) =
      (Finset.univ.filter fun w : V ↦ Relation.ReflTransGen D.Adj u w).card := by
  classical
  have hcoe : ((Finset.univ.filter fun w : V ↦ Relation.ReflTransGen D.Adj u w : Finset V) :
      Set V) = reachableSet D u := by
    ext w; simp [mem_reachableSet]
  rw [← hcoe, Nat.card_coe_set_eq, Set.ncard_coe_finset]

/-- **Theorem 11 (`theorem-W[2]`)**: For any `HittingSetInstance` with `2 ≤ I.n` and every set
nonempty, `HasHittingSet I ↔ HasTFreeArcDeletion (dagRedGraph I) I.k (I.n ^ 4)`. -/
theorem theorem11_hittingSet_iff_dagArcDeletion (I : HittingSetInstance)
    (hn : 2 ≤ I.n) (hnonempty : ∀ j : Fin I.m, (I.sets j).Nonempty) :
    HasHittingSet I ↔ HasTFreeArcDeletion (dagRedGraph I) I.k (I.n ^ 4) := by
  classical
  have hn3_ge : 2 * I.n + 1 ≤ I.n ^ 3 := by
    have hsq : 4 ≤ I.n ^ 2 := by nlinarith
    have h1 : 4 * I.n ≤ I.n ^ 3 := by nlinarith
    omega
  have hn4_ge : I.n ^ 3 + 2 ≤ I.n ^ 4 := by
    have h1 : 8 ≤ I.n ^ 3 := by
      have : 2 ^ 3 ≤ I.n ^ 3 := Nat.pow_le_pow_left hn 3
      omega
    have h2 : 2 * I.n ^ 3 ≤ I.n ^ 4 := by
      calc 2 * I.n ^ 3 ≤ I.n * I.n ^ 3 := Nat.mul_le_mul_right _ hn
        _ = I.n ^ 4 := by ring
    omega
  constructor
  · -- Forward: hitting set `S` → delete arcs `{(v_x, v'_x) | x ∈ S}`
    rintro ⟨S, hScard, hShit⟩
    let E' : Finset (DAGRedVertex I × DAGRedVertex I) :=
      S.image fun x ↦ (.elem x, .elem' x)
    refine ⟨E', ⟨?_, ?_⟩, Finset.card_image_le.trans hScard⟩
    · intro p hp
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hp)
      simp [mem_digraphArcSet, dagRedGraph]
    · intro u
      let G' := deleteArcs (dagRedGraph I) (E' : Set (DAGRedVertex I × DAGRedVertex I))
      rw [natCard_reachableSet_eq]
      cases u with
      | elemLeaf x r =>
        have hno_out : ∀ w, ¬ G'.Adj (.elemLeaf x r) w := fun w h ↦ by
          cases w <;> simp [G', deleteArcs_adj, dagRedGraph] at h
        have hsub' : (Finset.univ.filter fun w ↦ Relation.ReflTransGen G'.Adj (.elemLeaf x r) w) ⊆
            {.elemLeaf x r} := by
          intro w hw
          cases (Finset.mem_filter.mp hw).2 using Relation.ReflTransGen.head_induction_on with
          | refl => exact Finset.mem_singleton_self _
          | head h _ _ => exact (hno_out _ h).elim
        exact (Finset.card_le_card hsub').trans (by simp; omega)
      | setLeaf j r =>
        have hno_out : ∀ w, ¬ G'.Adj (.setLeaf j r) w := fun w h ↦ by
          cases w <;> simp [G', deleteArcs_adj, dagRedGraph] at h
        have hsub' : (Finset.univ.filter fun w ↦ Relation.ReflTransGen G'.Adj (.setLeaf j r) w) ⊆
            {.setLeaf j r} := by
          intro w hw
          cases (Finset.mem_filter.mp hw).2 using Relation.ReflTransGen.head_induction_on with
          | refl => exact Finset.mem_singleton_self _
          | head h _ _ => exact (hno_out _ h).elim
        exact (Finset.card_le_card hsub').trans (by simp; omega)
      | elem' x =>
        let target : Finset (DAGRedVertex I) :=
          insert (.elem' x) (Finset.univ.image fun r : Fin (I.n ^ 3) ↦ .elemLeaf x r)
        have hsub : (Finset.univ.filter fun w ↦ Relation.ReflTransGen G'.Adj (.elem' x) w) ⊆
            target := by
          intro w hw
          cases (Finset.mem_filter.mp hw).2 using Relation.ReflTransGen.head_induction_on with
          | refl => exact Finset.mem_insert_self _ _
          | @head a b hab hbc _ =>
            have h1 : ∃ r, b = .elemLeaf x r := by
              cases b with
              | elemLeaf x' r =>
                have hx : x = x' := hab.1
                subst hx; exact ⟨r, rfl⟩
              | _ => simp [G', deleteArcs_adj, dagRedGraph] at hab
            obtain ⟨r, rfl⟩ := h1
            have hno_out : ∀ z, ¬ G'.Adj (.elemLeaf x r) z := fun z h ↦ by
              cases z <;> simp [G', deleteArcs_adj, dagRedGraph] at h
            cases hbc using Relation.ReflTransGen.head_induction_on with
            | refl =>
              exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, rfl⟩)
            | head h _ _ => exact (hno_out _ h).elim
        calc
          (Finset.univ.filter fun w ↦ Relation.ReflTransGen G'.Adj (.elem' x) w).card
            ≤ target.card := Finset.card_le_card hsub
          _ ≤ 1 + (Finset.univ.image fun r : Fin (I.n ^ 3) ↦ DAGRedVertex.elemLeaf x r).card := by
              dsimp only [target]
              have hle := Finset.card_insert_le (DAGRedVertex.elem' x)
                (Finset.univ.image fun r : Fin (I.n ^ 3) ↦ DAGRedVertex.elemLeaf x r)
              omega
          _ ≤ 1 + I.n ^ 3 := Nat.add_le_add_left (Finset.card_image_le.trans (by simp)) 1
          _ ≤ I.n ^ 4 := by omega
      | elem x =>
        let target : Finset (DAGRedVertex I) :=
          insert (.elem x) (insert (.elem' x)
            (Finset.univ.image fun r : Fin (I.n ^ 3) ↦ .elemLeaf x r))
        have hsub : (Finset.univ.filter fun w ↦ Relation.ReflTransGen G'.Adj (.elem x) w) ⊆
            target := by
          intro w hw
          cases (Finset.mem_filter.mp hw).2 using Relation.ReflTransGen.head_induction_on with
          | refl => exact Finset.mem_insert_self _ _
          | @head a b hab hbc _ =>
            have hb : b = .elem' x := by
              cases b with
              | elem' x' =>
                have hx : x = x' := hab.1
                subst hx; rfl
              | _ => simp [G', deleteArcs_adj, dagRedGraph] at hab
            subst hb
            cases hbc using Relation.ReflTransGen.head_induction_on with
            | refl => exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
            | @head a' b' hab' hbc' _ =>
              have hb' : ∃ r, b' = .elemLeaf x r := by
                cases b' with
                | elemLeaf x' r =>
                  have hx : x = x' := hab'.1
                  subst hx; exact ⟨r, rfl⟩
                | _ => simp [G', deleteArcs_adj, dagRedGraph] at hab'
              obtain ⟨r, rfl⟩ := hb'
              have hno_out : ∀ z, ¬ G'.Adj (.elemLeaf x r) z := fun z h ↦ by
                cases z <;> simp [G', deleteArcs_adj, dagRedGraph] at h
              cases hbc' using Relation.ReflTransGen.head_induction_on with
              | refl =>
                exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                  (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, rfl⟩))
              | head h _ _ => exact (hno_out _ h).elim
        calc
          (Finset.univ.filter fun w ↦ Relation.ReflTransGen G'.Adj (.elem x) w).card
            ≤ target.card := Finset.card_le_card hsub
          _ ≤ 1 + (1 + I.n ^ 3) := by
              dsimp only [target]
              have h1 := Finset.card_insert_le (.elem x)
                (insert (.elem' x) (Finset.univ.image fun r : Fin (I.n ^ 3) ↦
                  DAGRedVertex.elemLeaf x r))
              have h2 := Finset.card_insert_le (.elem' x)
                (Finset.univ.image fun r : Fin (I.n ^ 3) ↦ DAGRedVertex.elemLeaf x r)
              have h3 : (Finset.univ.image fun r : Fin (I.n ^ 3) ↦
                  DAGRedVertex.elemLeaf x r).card ≤ I.n ^ 3 :=
                Finset.card_image_le.trans (by simp)
              omega
          _ ≤ I.n ^ 4 := by omega
      | setV j =>
        obtain ⟨x₁, hx₁⟩ := hShit j
        obtain ⟨hx₁S, hx₁F⟩ := Finset.mem_inter.mp hx₁
        let Fset := I.sets j
        let remF := Fset.erase x₁
        let sSelf : Finset (DAGRedVertex I) := {.setV j}
        let sLeaves : Finset (DAGRedVertex I) :=
          Finset.univ.image fun r ↦ DAGRedVertex.setLeaf j r
        let sElems : Finset (DAGRedVertex I) := Fset.image fun x ↦ DAGRedVertex.elem x
        let sElems' : Finset (DAGRedVertex I) := remF.image fun x ↦ DAGRedVertex.elem' x
        let sElemLeaves : Finset (DAGRedVertex I) :=
          remF.biUnion fun x ↦ Finset.univ.image fun r : Fin (I.n ^ 3) ↦
            DAGRedVertex.elemLeaf x r
        let target := sSelf ∪ sLeaves ∪ sElems ∪ sElems' ∪ sElemLeaves
        have hno_x₁ : ∀ z, ¬ G'.Adj (.elem x₁) z := by
          intro z hz
          cases z with
          | elem' x' =>
            have hx : x₁ = x' := hz.1
            subst hx
            exact hz.2 (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨x₁, hx₁S, rfl⟩))
          | _ => simp [G', deleteArcs_adj, dagRedGraph] at hz
        have hsub : (Finset.univ.filter fun w ↦ Relation.ReflTransGen G'.Adj (.setV j) w) ⊆
            target := by
          intro w hw
          cases (Finset.mem_filter.mp hw).2 using Relation.ReflTransGen.head_induction_on with
          | refl =>
            exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_union_left _ (Finset.mem_singleton_self _))))
          | @head a b hab hbc _ =>
            cases b with
            | setLeaf j' r =>
              have hjj' : j = j' := by simpa [G', deleteArcs_adj, dagRedGraph] using hab.1
              subst hjj'
              have hno_out : ∀ z, ¬ G'.Adj (.setLeaf j r) z := fun z h ↦ by
                cases z <;> simp [G', deleteArcs_adj, dagRedGraph] at h
              cases hbc using Relation.ReflTransGen.head_induction_on with
              | refl =>
                exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
                  (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, rfl⟩))))
              | head h _ _ => exact (hno_out _ h).elim
            | elem x =>
              have hxF : x ∈ Fset := by simpa [G', deleteArcs_adj, dagRedGraph] using hab.1
              cases hbc using Relation.ReflTransGen.head_induction_on with
              | refl =>
                exact Finset.mem_union_left _ (Finset.mem_union_left _
                  (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, hxF, rfl⟩)))
              | @head a' b' hab' hbc' _ =>
                have hxne : x ≠ x₁ := fun heq ↦ hno_x₁ b' (heq ▸ hab')
                have hxrem : x ∈ remF := Finset.mem_erase.mpr ⟨hxne, hxF⟩
                have hb' : b' = .elem' x := by
                  cases b' with
                  | elem' x' =>
                    have hx : x = x' := hab'.1
                    subst hx; rfl
                  | _ => simp [G', deleteArcs_adj, dagRedGraph] at hab'
                subst hb'
                cases hbc' using Relation.ReflTransGen.head_induction_on with
                | refl =>
                  exact Finset.mem_union_left _
                    (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, hxrem, rfl⟩))
                | @head a'' b'' hab'' hbc'' _ =>
                  have hb'' : ∃ r, b'' = .elemLeaf x r := by
                    cases b'' with
                    | elemLeaf x' r =>
                      have hx : x = x' := hab''.1
                      subst hx; exact ⟨r, rfl⟩
                    | _ => simp [G', deleteArcs_adj, dagRedGraph] at hab''
                  obtain ⟨r, rfl⟩ := hb''
                  have hno_out : ∀ z, ¬ G'.Adj (.elemLeaf x r) z := fun z h ↦ by
                    cases z <;> simp [G', deleteArcs_adj, dagRedGraph] at h
                  cases hbc'' using Relation.ReflTransGen.head_induction_on with
                  | refl =>
                    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
                      ⟨x, hxrem, Finset.mem_image.mpr ⟨r, Finset.mem_univ r, rfl⟩⟩)
                  | head h _ _ => exact (hno_out _ h).elim
            | elem' _ | elemLeaf _ _ | setV _ =>
              simp [G', deleteArcs_adj, dagRedGraph] at hab
        have hFset_le_n : Fset.card ≤ I.n := by
          calc Fset.card ≤ Fintype.card (Fin I.n) := Finset.card_le_univ _
            _ = I.n := Fintype.card_fin _
        have hFset_pos : 1 ≤ Fset.card := Finset.card_pos.mpr ⟨x₁, hx₁F⟩
        have hrem_card : remF.card = Fset.card - 1 := Finset.card_erase_of_mem hx₁F
        have hleaves_le : sLeaves.card ≤ (I.n ^ 4 + 1) - Fset.card * I.n ^ 3 :=
          Finset.card_image_le.trans (by simp [Fset])
        have helems_le : sElems.card ≤ Fset.card := Finset.card_image_le
        have helems'_le : sElems'.card ≤ Fset.card - 1 := hrem_card ▸ Finset.card_image_le
        have helemLeaves_le : sElemLeaves.card ≤ (Fset.card - 1) * I.n ^ 3 := by
          calc
            sElemLeaves.card
              ≤ ∑ x ∈ remF, (Finset.univ.image fun r : Fin (I.n ^ 3) ↦
                  DAGRedVertex.elemLeaf x r).card := Finset.card_biUnion_le
            _ ≤ ∑ _x ∈ remF, I.n ^ 3 :=
                Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le.trans (by simp)
            _ = (Fset.card - 1) * I.n ^ 3 := by
                rw [Finset.sum_const, smul_eq_mul, hrem_card]
        have hFmul_le : Fset.card * I.n ^ 3 ≤ I.n ^ 4 := by
          calc Fset.card * I.n ^ 3 ≤ I.n * I.n ^ 3 := Nat.mul_le_mul_right _ hFset_le_n
            _ = I.n ^ 4 := by ring
        have hFsub_mul : (Fset.card - 1) * I.n ^ 3 + I.n ^ 3 = Fset.card * I.n ^ 3 := by
          cases hF : Fset.card with
          | zero => omega
          | succ c => simp [Nat.add_mul]
        have htarget_le : target.card ≤
            1 + ((I.n ^ 4 + 1) - Fset.card * I.n ^ 3) + Fset.card + (Fset.card - 1) +
              (Fset.card - 1) * I.n ^ 3 := by
          dsimp only [target]
          have h1 := Finset.card_union_le (sSelf ∪ sLeaves ∪ sElems ∪ sElems') sElemLeaves
          have h2 := Finset.card_union_le (sSelf ∪ sLeaves ∪ sElems) sElems'
          have h3 := Finset.card_union_le (sSelf ∪ sLeaves) sElems
          have h4 := Finset.card_union_le sSelf sLeaves
          have h5 : sSelf.card = 1 := Finset.card_singleton _
          omega
        calc
          (Finset.univ.filter fun w ↦ Relation.ReflTransGen G'.Adj (.setV j) w).card
            ≤ target.card := Finset.card_le_card hsub
          _ ≤ I.n ^ 4 := by omega
  · -- Backward: arc deletion set `E'` of size `≤ k` → hitting set `S := E'.image mapArc`
    rintro ⟨E', ⟨hE'sub, hE'bnd⟩, hE'card⟩
    let pickElem (j : Fin I.m) : Fin I.n := (hnonempty j).choose
    have hpick_mem : ∀ j : Fin I.m, pickElem j ∈ I.sets j := fun j ↦ (hnonempty j).choose_spec
    -- Map every arc of `dagRedGraph I` to an element of `Fin I.n`
    let mapArc : DAGRedVertex I × DAGRedVertex I → Fin I.n
      | (.elem x, _) => x
      | (.elem' x, _) => x
      | (.setV _, .elem x) => x
      | (.setV j, _) => pickElem j
      | (.elemLeaf x _, _) => x
      | (.setLeaf j _, _) => pickElem j
    let S : Finset (Fin I.n) := E'.image mapArc
    refine ⟨S, Finset.card_image_le.trans hE'card, fun j ↦ ?_⟩
    by_contra hmiss
    rw [Finset.not_nonempty_iff_eq_empty, Finset.eq_empty_iff_forall_notMem] at hmiss
    -- If `S` misses `I.sets j`, then `v_{F_j}` still reaches `> n^4` vertices in `G' \ E'`!
    let G' := deleteArcs (dagRedGraph I) (E' : Set (DAGRedVertex I × DAGRedVertex I))
    have hno_setLeaf : ∀ r, G'.Adj (.setV j) (.setLeaf j r) := fun r ↦ by
      refine ⟨rfl, fun hmem ↦ ?_⟩
      exact hmiss (pickElem j) (Finset.mem_inter.mpr ⟨Finset.mem_image.mpr
        ⟨(.setV j, .setLeaf j r), Finset.mem_coe.mp hmem, rfl⟩, hpick_mem j⟩)
    have hno_setElem : ∀ x ∈ I.sets j, G'.Adj (.setV j) (.elem x) := fun x hx ↦ by
      refine ⟨hx, fun hmem ↦ ?_⟩
      exact hmiss x (Finset.mem_inter.mpr ⟨Finset.mem_image.mpr
        ⟨(.setV j, .elem x), Finset.mem_coe.mp hmem, rfl⟩, hx⟩)
    have hno_elem : ∀ x ∈ I.sets j, G'.Adj (.elem x) (.elem' x) := fun x hx ↦ by
      refine ⟨rfl, fun hmem ↦ ?_⟩
      exact hmiss x (Finset.mem_inter.mpr ⟨Finset.mem_image.mpr
        ⟨(.elem x, .elem' x), Finset.mem_coe.mp hmem, rfl⟩, hx⟩)
    have hno_elemLeaf : ∀ x ∈ I.sets j, ∀ r, G'.Adj (.elem' x) (.elemLeaf x r) := fun x hx r ↦ by
      refine ⟨rfl, fun hmem ↦ ?_⟩
      exact hmiss x (Finset.mem_inter.mpr ⟨Finset.mem_image.mpr
        ⟨(.elem' x, .elemLeaf x r), Finset.mem_coe.mp hmem, rfl⟩, hx⟩)
    let sLeaves : Finset (DAGRedVertex I) :=
      Finset.univ.image fun r ↦ DAGRedVertex.setLeaf j r
    let sElemLeaves : Finset (DAGRedVertex I) :=
      (I.sets j).biUnion fun x ↦ Finset.univ.image fun r : Fin (I.n ^ 3) ↦
        DAGRedVertex.elemLeaf x r
    have hdisj : Disjoint sLeaves sElemLeaves := by
      rw [Finset.disjoint_left]
      intro v h1 h2
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨x, _, hv2⟩ := Finset.mem_biUnion.mp h2
      obtain ⟨r', _, heq⟩ := Finset.mem_image.mp hv2
      cases heq
    have hsub : sLeaves ∪ sElemLeaves ⊆
        Finset.univ.filter fun w ↦ Relation.ReflTransGen G'.Adj (.setV j) w := by
      intro v hv
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ v, ?_⟩
      rcases Finset.mem_union.mp hv with h1 | h2
      · obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp h1
        exact Relation.ReflTransGen.single (hno_setLeaf r)
      · obtain ⟨x, hx, hv2⟩ := Finset.mem_biUnion.mp h2
        obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hv2
        exact (Relation.ReflTransGen.single (hno_setElem x hx)).trans
          ((Relation.ReflTransGen.single (hno_elem x hx)).trans
            (Relation.ReflTransGen.single (hno_elemLeaf x hx r)))
    have hcard_leaves : sLeaves.card = (I.n ^ 4 + 1) - (I.sets j).card * I.n ^ 3 := by
      rw [Finset.card_image_of_injective _ (fun r₁ r₂ h ↦ by cases h; rfl)]
      simp
    have hcard_elemLeaves : sElemLeaves.card = (I.sets j).card * I.n ^ 3 := by
      have hpd : Set.PairwiseDisjoint ((I.sets j : Finset (Fin I.n)) : Set (Fin I.n))
          (fun x ↦ Finset.univ.image fun r : Fin (I.n ^ 3) ↦ DAGRedVertex.elemLeaf x r) := by
        intro x₁ _ x₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro v h1 h2
        obtain ⟨r₁, _, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨r₂, _, heq⟩ := Finset.mem_image.mp h2
        cases heq
        exact hne rfl
      rw [Finset.card_biUnion hpd]
      have hterm : ∀ x ∈ I.sets j,
          (Finset.univ.image fun r : Fin (I.n ^ 3) ↦ DAGRedVertex.elemLeaf x r).card =
            I.n ^ 3 := fun x _ ↦ by
        rw [Finset.card_image_of_injective _ (fun r₁ r₂ h ↦ by cases h; rfl)]
        simp
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
    have hFset_le_n : (I.sets j).card ≤ I.n := by
      calc (I.sets j).card ≤ Fintype.card (Fin I.n) := Finset.card_le_univ _
        _ = I.n := Fintype.card_fin _
    have hFmul_le : (I.sets j).card * I.n ^ 3 ≤ I.n ^ 4 := by
      calc (I.sets j).card * I.n ^ 3 ≤ I.n * I.n ^ 3 := Nat.mul_le_mul_right _ hFset_le_n
        _ = I.n ^ 4 := by ring
    have hcard_big : (sLeaves ∪ sElemLeaves).card = I.n ^ 4 + 1 := by
      rw [Finset.card_union_of_disjoint hdisj, hcard_leaves, hcard_elemLeaves]
      omega
    have hreach_le : (Finset.univ.filter fun w ↦ Relation.ReflTransGen G'.Adj (.setV j) w).card ≤
        I.n ^ 4 := by
      rw [← natCard_reachableSet_eq]
      exact hE'bnd (.setV j)
    have hle := Finset.card_le_card hsub
    omega

end Theorem11DAG

end Papers.arxiv_2602_00644
