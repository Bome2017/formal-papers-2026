module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryoma Aoshima, Takashi Horiyama, Atsuki
   Nagao, Fumiya Sakamoto, Hibiki Sato, Kazuhisa Seto, Karin Umebayashi, "Hardness of Forcing
   Unique Perfect Matchings in Bipartite Graphs of Maximum Degree 3", arXiv:2608.18617,
   https://arxiv.org/abs/2608.18617. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_18617.Defs
import CslibFrontier.Computability.Complexity.Problems.Graph.Matching.Positions
import CslibFrontier.Computability.Complexity.Problems.Graph.PerfectMatchingPolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import Mathlib.Data.List.GetD

/-!
# Section 4 Vertex-Splitting Transformation ($5 \to 3$) and Lemma 7 (`arXiv:2608.18617`)

Formalizes the Section 4 degree-reduction graph transformation $G \mapsto G'$ (`arXiv.tex:382-420`,
Figures 4 and 5) of `arXiv:2608.18617`, which replaces each vertex $v_i$ of degree $4$ or $5$ by
$d \in \{4, 5\}$ copy vertices $v_{i, 1}, \dots, v_{i, d}$ connected to the neighbors of $v_i$ and
linked by $d - 1$ degree-2 connector vertices $v_{i, (1, 2)}, \dots, v_{i, (d-1, d)}$.

## Main definitions and results

* `Papers.arxiv_2608_18617.deg5To3Graph`: polynomial-time graph transformation $G \mapsto G'$.
* `Papers.arxiv_2608_18617.computableInPolyTime_deg5To3Graph`: `deg5To3Graph` is computable in
  polynomial time.
* `Papers.arxiv_2608_18617.deg5To3Graph_isBipartite_iff`: $G'$ is bipartite if and only if $G$
  is bipartite.
* `Papers.arxiv_2608_18617.deg5To3Graph_maxDegree_le_three`: if $G$ has maximum degree at most
  $5$, then $G'$ has maximum degree at most $3$.
* `Papers.arxiv_2608_18617.lem_5to3_bipartite` (`\label{lem:5to3_bipartite}`,
  `arXiv.tex:406-408`): **Lemma 7** — if $G$ is bipartite of maximum degree at most $5$, then $G'$
  is bipartite of maximum degree at most $3$.
-/

public section

namespace Papers.arxiv_2608_18617

open _root_.SimpleGraph PaperLib Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

namespace Deg5To3

/-- Encoded label `10 * v` for a vertex `v` of degree at most `3` (not split). -/
abbrev unsplitV (v : ℕ) : ℕ := 10 * v

/-- Encoded label `10 * v + (s + 1)` (`0 ≤ s < d`) for copy vertex $v_{i, s+1}$
(`arXiv.tex:399`). -/
abbrev copyV (v s : ℕ) : ℕ := 10 * v + (s + 1)

/-- Encoded label `10 * v + (t + 6)` (`0 ≤ t < d - 1`) for connector vertex $v_{i, (t+1, t+2)}$
(`arXiv.tex:400`). -/
abbrev connV (v t : ℕ) : ℕ := 10 * v + (t + 6)

/-- Duplicate-free ordered list of neighbors of `v` in `G.induced`. -/
abbrev nbrs (G : Graph) (v : ℕ) : List ℕ :=
  G.distinctVertices.filter fun w ↦ G.adjBool v w

/-- Boolean test selecting vertices of degree `4` or `5` for the Figures 4–5 transformation
(`arXiv.tex:383, 396-402`). -/
abbrev isSplitVert (G : Graph) (v : ℕ) : Bool :=
  decide (4 ≤ (nbrs G v).length ∧ (nbrs G v).length ≤ 5)

/-- Endpoint in $G'$ corresponding to endpoint `u` of an edge `{u, w}` of $G$. -/
abbrev portV (G : Graph) (u w : ℕ) : ℕ :=
  if isSplitVert G u then copyV u ((nbrs G u).idxOf w) else unsplitV u

/-! ### Elementary `List.idxOf` / `List.getD` lemmas on duplicate-free `ℕ` lists -/

theorem list_idxOf_lt_length_of_mem {l : List ℕ} {v : ℕ} (hv : v ∈ l) :
    l.idxOf v < l.length := by
  induction l with
  | nil => nomatch hv
  | cons a l ih =>
    by_cases ha : a = v
    · simp [ha]
    · rcases List.mem_cons.mp hv with rfl | hmem
      · exact (ha rfl).elim
      · have hlt := ih hmem
        simp [ha]
        omega

theorem list_getD_idxOf {l : List ℕ} {v : ℕ} (hv : v ∈ l) (d : ℕ) :
    l.getD (l.idxOf v) d = v := by
  induction l with
  | nil => nomatch hv
  | cons a l ih =>
    by_cases ha : a = v
    · subst ha; simp
    · rcases List.mem_cons.mp hv with rfl | hmem
      · exact (ha rfl).elim
      · have hidx : (a :: l).idxOf v = l.idxOf v + 1 := by simp [ha]
        rw [hidx, List.getD_cons_succ, ih hmem]

theorem list_getD_mem {l : List ℕ} {s : ℕ} (hs : s < l.length) (d : ℕ) :
    l.getD s d ∈ l := by
  rw [List.getD_eq_getElem _ _ hs]
  exact List.getElem_mem hs

theorem list_idxOf_getD {l : List ℕ} (hl : l.Nodup) {s : ℕ} (hs : s < l.length) (d : ℕ) :
    l.idxOf (l.getD s d) = s := by
  induction l generalizing s with
  | nil => simp at hs
  | cons a l ih =>
    obtain ⟨ha_not_mem, hl'⟩ := List.nodup_cons.mp hl
    cases s with
    | zero => simp
    | succ s' =>
      have hs' : s' < l.length := by simp at hs; omega
      let w := l.getD s' d
      have hmem : w ∈ l := list_getD_mem hs' d
      have hne : a ≠ w := fun heq ↦ ha_not_mem (heq ▸ hmem)
      rw [List.getD_cons_succ]
      change (a :: l).idxOf w = s' + 1
      have hidx : (a :: l).idxOf w = l.idxOf w + 1 := by simp [hne]
      rw [hidx]
      exact congrArg (· + 1) (ih hl' hs')

/-! ### Properties of `nbrs` and `isSplitVert` -/

theorem nodup_nbrs (G : Graph) (v : ℕ) : (nbrs G v).Nodup :=
  (Graph.nodup_distinctVertices G).filter _

theorem mem_nbrs {G : Graph} {v w : ℕ} :
    w ∈ nbrs G v ↔ w ∈ G.vertices ∧ G.adjBool v w = true := by
  simp [nbrs, Graph.mem_distinctVertices]

theorem mem_nbrs_iff_adj {G : Graph} {v w : ℕ} (hv : v ∈ G.vertices) :
    w ∈ nbrs G v ↔ ∃ hw : w ∈ G.vertices, G.induced.Adj ⟨v, hv⟩ ⟨w, hw⟩ := by
  rw [mem_nbrs, Graph.adjBool_eq_true_iff]
  exact ⟨fun ⟨hw, hadj⟩ ↦ ⟨hw, Graph.induced_adj.mpr hadj⟩,
    fun ⟨hw, hadj⟩ ↦ ⟨hw, Graph.induced_adj.mp hadj⟩⟩

theorem mem_nbrs_symm {G : Graph} {v w : ℕ} (hv : v ∈ G.vertices) (hw : w ∈ nbrs G v) :
    v ∈ nbrs G w := by
  obtain ⟨hwV, hadj⟩ := (mem_nbrs_iff_adj hv).mp hw
  exact (mem_nbrs_iff_adj hwV).mpr ⟨hv, hadj.symm⟩

theorem ne_of_mem_nbrs {G : Graph} {v w : ℕ} (hv : v ∈ G.vertices) (hw : w ∈ nbrs G v) :
    v ≠ w := by
  obtain ⟨hwV, hadj⟩ := (mem_nbrs_iff_adj hv).mp hw
  exact fun heq ↦ (G.induced.ne_of_adj hadj) (Subtype.ext heq)

theorem length_nbrs_eq_degree {G : Graph} (u : { v // v ∈ G.vertices }) :
    (nbrs G u.val).length = G.induced.degree u := by
  rw [← List.toFinset_card_of_nodup (nodup_nbrs G u.val), ← card_neighborFinset_eq_degree]
  let f : { w // w ∈ G.vertices } ↪ ℕ := ⟨Subtype.val, Subtype.val_injective⟩
  have himg : (G.induced.neighborFinset u).map f = (nbrs G u.val).toFinset := by
    ext w
    simp only [Finset.mem_map, mem_neighborFinset, Graph.induced_adj, List.mem_toFinset,
      mem_nbrs, Graph.adjBool_eq_true_iff, f, Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨z, hadj, hz⟩ ↦ hz ▸ ⟨z.2, hadj⟩, fun ⟨hw, hadj⟩ ↦ ⟨⟨w, hw⟩, hadj, rfl⟩⟩
  rw [← himg, Finset.card_map]

theorem isSplitVert_eq_true_iff {G : Graph} {v : ℕ} :
    isSplitVert G v = true ↔ 4 ≤ (nbrs G v).length ∧ (nbrs G v).length ≤ 5 :=
  decide_eq_true_iff

theorem isSplitVert_of_maxDegree_le_five {G : Graph} (hdeg : G.induced.maxDegree ≤ 5)
    (u : { v // v ∈ G.vertices }) :
    isSplitVert G u.val = true ↔ 4 ≤ G.induced.degree u := by
  rw [isSplitVert_eq_true_iff, length_nbrs_eq_degree]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, (G.induced.degree_le_maxDegree u).trans hdeg⟩⟩

end Deg5To3

open Deg5To3

/-- Section 4 degree-reduction graph transformation $G \mapsto G'$ (`arXiv.tex:396-402`,
Figures 4 and 5): each vertex $v$ of degree $d \in \{4, 5\}$ is replaced by $d$ copy vertices
`copyV v s` ($0 \le s < d$) attached to its neighbors in `nbrs G v` and joined by $d - 1$ degree-2
connector vertices `connV v t` ($0 \le t < d - 1$), while vertices of degree at most $3$ become
`unsplitV v`. -/
def deg5To3Graph (G : Graph) : Graph where
  vertices :=
    G.distinctVertices.flatMap fun v ↦
      if isSplitVert G v then
        let d := (nbrs G v).length
        let dm1 := (List.range d).tail.length
        ((List.range d).map fun s ↦ copyV v s) ++
          ((List.range dm1).map fun t ↦ connV v t)
      else
        [unsplitV v]
  edges :=
    (G.edgeList.map fun e ↦ (portV G e.1 e.2, portV G e.2 e.1)) ++
      (G.distinctVertices.flatMap fun v ↦
        if isSplitVert G v then
          let dm1 := (List.range (nbrs G v).length).tail.length
          (List.range dm1).flatMap fun t ↦
            [(copyV v t, connV v t), (connV v t, copyV v (t + 1))]
        else
          [])

/-! ### Polynomial-time computability of `deg5To3Graph` -/

private theorem bool_ite_eq_ite {α : Type*} (b : Bool) (t e : α)
    (i₁ i₂ : Decidable (b = true)) :
    @ite α (b = true) i₁ t e = @ite α (b = true) i₂ t e := by
  cases b <;> simp

private theorem computableInPolyTime_nbrs :
    ComputableInPolyTime (fun p : Graph × ℕ ↦ nbrs p.1 p.2)
      (encPair encGraph encNat) (encList encNat) :=
  filterWithInput (Graph.computableInPolyTime_distinctVertices.comp (fst _ _))
    (Graph.computableInPolyTime_adjBool_comp (by fun_prop) (by fun_prop) (by fun_prop))

private theorem computableInPolyTime_isSplitVert :
    ComputableInPolyTime (fun p : Graph × ℕ ↦ isSplitVert p.1 p.2)
      (encPair encGraph encNat) encBool := by
  have hlen_u : ComputableInPolyTime (fun p : Graph × ℕ ↦ (nbrs p.1 p.2).length)
      (encPair encGraph encNat) encUnary :=
    ComputableInPolyTime.comp' (f := List.length) (g := fun p : Graph × ℕ ↦ nbrs p.1 p.2)
      (length_list encNat) computableInPolyTime_nbrs
  have hlen_b : ComputableInPolyTime (fun p : Graph × ℕ ↦ (nbrs p.1 p.2).length)
      (encPair encGraph encNat) encNat :=
    ComputableInPolyTime.comp' (f := id) (g := fun p : Graph × ℕ ↦ (nbrs p.1 p.2).length)
      unary_to_binary hlen_u
  exact decide_and (binary_le' (const 4) hlen_b) (binary_le' hlen_b (const 5))

private theorem computableInPolyTime_portV :
    ComputableInPolyTime (fun q : Graph × (ℕ × ℕ) ↦ portV q.1 q.2.1 q.2.2)
      (encPair encGraph (encPair encNat encNat)) encNat := by
  let encQ := encPair encGraph (encPair encNat encNat)
  have hg : ComputableInPolyTime Prod.fst encQ encGraph := fst _ _
  have hu : ComputableInPolyTime (fun q : Graph × (ℕ × ℕ) ↦ q.2.1) encQ encNat :=
    (fst encNat encNat).comp (snd _ _)
  have hw : ComputableInPolyTime (fun q : Graph × (ℕ × ℕ) ↦ q.2.2) encQ encNat :=
    (snd encNat encNat).comp (snd _ _)
  have hgu : ComputableInPolyTime (fun q : Graph × (ℕ × ℕ) ↦ (q.1, q.2.1))
      encQ (encPair encGraph encNat) := hg.prod hu
  have hnbrs_u : ComputableInPolyTime (fun q : Graph × (ℕ × ℕ) ↦ nbrs q.1 q.2.1)
      encQ (encList encNat) :=
    ComputableInPolyTime.comp' (f := fun p : Graph × ℕ ↦ nbrs p.1 p.2)
      (g := fun q : Graph × (ℕ × ℕ) ↦ (q.1, q.2.1))
      computableInPolyTime_nbrs hgu
  have hsplit_u : ComputableInPolyTime (fun q : Graph × (ℕ × ℕ) ↦ isSplitVert q.1 q.2.1)
      encQ encBool :=
    ComputableInPolyTime.comp' (f := fun p : Graph × ℕ ↦ isSplitVert p.1 p.2)
      (g := fun q : Graph × (ℕ × ℕ) ↦ (q.1, q.2.1))
      computableInPolyTime_isSplitVert hgu
  have hidx_u : ComputableInPolyTime (fun q : Graph × (ℕ × ℕ) ↦ (nbrs q.1 q.2.1).idxOf q.2.2)
      encQ encUnary :=
    idxOfWithInput hnbrs_u hw
  have hidx_b : ComputableInPolyTime (fun q : Graph × (ℕ × ℕ) ↦ (nbrs q.1 q.2.1).idxOf q.2.2)
      encQ encNat :=
    ComputableInPolyTime.comp' (f := id)
      (g := fun q : Graph × (ℕ × ℕ) ↦ (nbrs q.1 q.2.1).idxOf q.2.2)
      unary_to_binary hidx_u
  have hcopy : ComputableInPolyTime
      (fun q : Graph × (ℕ × ℕ) ↦ copyV q.2.1 ((nbrs q.1 q.2.1).idxOf q.2.2)) encQ encNat :=
    binary_add' (binary_mul' (const 10) hu) (binary_add' hidx_b (const 1))
  have hunsplit : ComputableInPolyTime (fun q : Graph × (ℕ × ℕ) ↦ unsplitV q.2.1) encQ encNat :=
    binary_mul' (const 10) hu
  exact of_enc_eq (ite' hsplit_u hcopy hunsplit) fun q ↦
    congrArg encNat (bool_ite_eq_ite (isSplitVert q.1 q.2.1) _ _ _ _)

/-- `deg5To3Graph` is computable in polynomial time. -/
theorem computableInPolyTime_deg5To3Graph :
    ComputableInPolyTime deg5To3Graph encGraph encGraph := by
  let encGV := encPair encGraph encNat
  have hd_u : ComputableInPolyTime (fun p : Graph × ℕ ↦ (nbrs p.1 p.2).length) encGV encUnary :=
    ComputableInPolyTime.comp' (f := List.length) (g := fun p : Graph × ℕ ↦ nbrs p.1 p.2)
      (length_list encNat) computableInPolyTime_nbrs
  have hdm1_u : ComputableInPolyTime
      (fun p : Graph × ℕ ↦ (List.range (nbrs p.1 p.2).length).tail.length) encGV encUnary :=
    (length_list encUnary).comp ((listTail encUnary).comp (range.comp hd_u))
  have hcopies : ComputableInPolyTime
      (fun p : Graph × ℕ ↦ (List.range (nbrs p.1 p.2).length).map fun s ↦ copyV p.2 s)
      encGV (encList encNat) :=
    mapWithInput (range.comp hd_u)
      (binary_add'
        (binary_mul' (const 10) ((snd _ _).comp (fst _ _)))
        (binary_add' (unary_to_binary.comp (snd _ _)) (const 1)))
  have hconns : ComputableInPolyTime
      (fun p : Graph × ℕ ↦
        (List.range (List.range (nbrs p.1 p.2).length).tail.length).map fun t ↦ connV p.2 t)
      encGV (encList encNat) :=
    mapWithInput (range.comp hdm1_u)
      (binary_add'
        (binary_mul' (const 10) ((snd _ _).comp (fst _ _)))
        (binary_add' (unary_to_binary.comp (snd _ _)) (const 6)))
  have hv_split : ComputableInPolyTime
      (fun p : Graph × ℕ ↦
        ((List.range (nbrs p.1 p.2).length).map fun s ↦ copyV p.2 s) ++
          ((List.range (List.range (nbrs p.1 p.2).length).tail.length).map fun t ↦ connV p.2 t))
      encGV (encList encNat) :=
    (listAppend encNat).comp (hcopies.prod hconns)
  have hv_unsplit : ComputableInPolyTime (fun p : Graph × ℕ ↦ [unsplitV p.2])
      encGV (encList encNat) :=
    (binary_mul' (const 10) (snd _ _)).cons' (const [])
  have hv_body : ComputableInPolyTime
      (fun p : Graph × ℕ ↦
        if isSplitVert p.1 p.2 then
          ((List.range (nbrs p.1 p.2).length).map fun s ↦ copyV p.2 s) ++
            ((List.range (List.range (nbrs p.1 p.2).length).tail.length).map fun t ↦ connV p.2 t)
        else
          [unsplitV p.2])
      encGV (encList encNat) :=
    of_enc_eq (ite' computableInPolyTime_isSplitVert hv_split hv_unsplit) fun p ↦
      congrArg (encList encNat) (bool_ite_eq_ite (isSplitVert p.1 p.2) _ _ _ _)
  have hverts : ComputableInPolyTime (fun G : Graph ↦ (deg5To3Graph G).vertices)
      encGraph (encList encNat) := by
    dsimp only [deg5To3Graph]
    exact flatMapWithInput Graph.computableInPolyTime_distinctVertices hv_body
  have hext_edges : ComputableInPolyTime
      (fun G : Graph ↦ G.edgeList.map fun e ↦ (portV G e.1 e.2, portV G e.2 e.1))
      encGraph (encList (encPair encNat encNat)) := by
    let encGE := encPair encGraph (encPair encNat encNat)
    have hp1 : ComputableInPolyTime (fun q : Graph × (ℕ × ℕ) ↦ portV q.1 q.2.1 q.2.2)
        encGE encNat := computableInPolyTime_portV
    have hswap : ComputableInPolyTime (fun q : Graph × (ℕ × ℕ) ↦ (q.1, (q.2.2, q.2.1)))
        encGE encGE :=
      (fst _ _).prod (((snd encNat encNat).comp (snd _ _)).prod
        ((fst encNat encNat).comp (snd _ _)))
    have hp2 : ComputableInPolyTime (fun q : Graph × (ℕ × ℕ) ↦ portV q.1 q.2.2 q.2.1)
        encGE encNat :=
      ComputableInPolyTime.comp' (f := fun q : Graph × (ℕ × ℕ) ↦ portV q.1 q.2.1 q.2.2)
        (g := fun q : Graph × (ℕ × ℕ) ↦ (q.1, (q.2.2, q.2.1)))
        computableInPolyTime_portV hswap
    exact mapWithInput Graph.computableInPolyTime_edgeList (hp1.prod hp2)
  have hint_pair : ComputableInPolyTime
      (fun r : (Graph × ℕ) × ℕ ↦
        [(copyV r.1.2 r.2, connV r.1.2 r.2), (connV r.1.2 r.2, copyV r.1.2 (r.2 + 1))])
      (encPair encGV encUnary) (encList (encPair encNat encNat)) := by
    let encR := encPair encGV encUnary
    have hv : ComputableInPolyTime (fun r : (Graph × ℕ) × ℕ ↦ r.1.2) encR encNat :=
      (snd _ _).comp (fst _ _)
    have ht : ComputableInPolyTime (fun r : (Graph × ℕ) × ℕ ↦ r.2) encR encNat :=
      unary_to_binary.comp (snd _ _)
    have hc_t : ComputableInPolyTime (fun r : (Graph × ℕ) × ℕ ↦ copyV r.1.2 r.2) encR encNat :=
      binary_add' (binary_mul' (const 10) hv) (binary_add' ht (const 1))
    have hc_t1 : ComputableInPolyTime
        (fun r : (Graph × ℕ) × ℕ ↦ copyV r.1.2 (r.2 + 1)) encR encNat :=
      binary_add' (binary_mul' (const 10) hv) (binary_add' (binary_add' ht (const 1)) (const 1))
    have hconn_t : ComputableInPolyTime (fun r : (Graph × ℕ) × ℕ ↦ connV r.1.2 r.2) encR encNat :=
      binary_add' (binary_mul' (const 10) hv) (binary_add' ht (const 6))
    exact (hc_t.prod hconn_t).cons' ((hconn_t.prod hc_t1).cons' (const []))
  have hint_split : ComputableInPolyTime
      (fun p : Graph × ℕ ↦
        (List.range (List.range (nbrs p.1 p.2).length).tail.length).flatMap fun t ↦
          [(copyV p.2 t, connV p.2 t), (connV p.2 t, copyV p.2 (t + 1))])
      encGV (encList (encPair encNat encNat)) :=
    flatMapWithInput (range.comp hdm1_u) hint_pair
  have hint_body : ComputableInPolyTime
      (fun p : Graph × ℕ ↦
        if isSplitVert p.1 p.2 then
          (List.range (List.range (nbrs p.1 p.2).length).tail.length).flatMap fun t ↦
            [(copyV p.2 t, connV p.2 t), (connV p.2 t, copyV p.2 (t + 1))]
        else
          [])
      encGV (encList (encPair encNat encNat)) :=
    of_enc_eq (ite' computableInPolyTime_isSplitVert hint_split (const [])) fun p ↦
      congrArg (encList (encPair encNat encNat)) (bool_ite_eq_ite (isSplitVert p.1 p.2) _ _ _ _)
  have hint_edges : ComputableInPolyTime
      (fun G : Graph ↦
        G.distinctVertices.flatMap fun v ↦
          if isSplitVert G v then
            (List.range (List.range (nbrs G v).length).tail.length).flatMap fun t ↦
              [(copyV v t, connV v t), (connV v t, copyV v (t + 1))]
          else
            [])
      encGraph (encList (encPair encNat encNat)) :=
    flatMapWithInput Graph.computableInPolyTime_distinctVertices hint_body
  have hedges : ComputableInPolyTime (fun G : Graph ↦ (deg5To3Graph G).edges)
      encGraph (encList (encPair encNat encNat)) := by
    dsimp only [deg5To3Graph]
    exact (listAppend (encPair encNat encNat)).comp (hext_edges.prod hint_edges)
  exact encGraph_mk_polyTime hverts hedges

/-! ### Structural vertex, edge, and adjacency characterizations of `deg5To3Graph` -/

namespace Deg5To3

private theorem tail_range_length (n : ℕ) : (List.range n).tail.length = n - 1 := by
  simp

theorem mem_deg5To3Graph_vertices {G : Graph} {x : ℕ} :
    x ∈ (deg5To3Graph G).vertices ↔
      (∃ v ∈ G.vertices, isSplitVert G v = false ∧ x = unsplitV v) ∨
      (∃ v ∈ G.vertices, isSplitVert G v = true ∧
        ((∃ s < (nbrs G v).length, x = copyV v s) ∨
          (∃ t < (nbrs G v).length - 1, x = connV v t))) := by
  dsimp [deg5To3Graph]
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨v, hv, hx⟩
    have hvV : v ∈ G.vertices := Graph.mem_distinctVertices.mp hv
    cases hs : isSplitVert G v
    · rw [hs] at hx
      simp only [Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hx
      exact Or.inl ⟨v, hvV, hs, hx⟩
    · rw [hs] at hx
      simp only [↓reduceIte, List.mem_append, List.mem_map, List.mem_range,
        tail_range_length] at hx
      rcases hx with ⟨s, hlt, rfl⟩ | ⟨t, hlt, rfl⟩
      · exact Or.inr ⟨v, hvV, hs, Or.inl ⟨s, hlt, rfl⟩⟩
      · exact Or.inr ⟨v, hvV, hs, Or.inr ⟨t, hlt, rfl⟩⟩
  · rintro (⟨v, hvV, hs, rfl⟩ | ⟨v, hvV, hs, ⟨s, hlt, rfl⟩ | ⟨t, hlt, rfl⟩⟩)
    · refine ⟨v, Graph.mem_distinctVertices.mpr hvV, ?_⟩
      rw [hs]; simp
    · refine ⟨v, Graph.mem_distinctVertices.mpr hvV, ?_⟩
      rw [hs]
      simp only [↓reduceIte, List.mem_append, List.mem_map, List.mem_range]
      exact Or.inl ⟨s, hlt, rfl⟩
    · refine ⟨v, Graph.mem_distinctVertices.mpr hvV, ?_⟩
      rw [hs]
      simp only [↓reduceIte, List.mem_append, List.mem_map, List.mem_range, tail_range_length]
      exact Or.inr ⟨t, hlt, rfl⟩

theorem div_ten_mem_vertices {G : Graph} {x : ℕ} (hx : x ∈ (deg5To3Graph G).vertices) :
    x / 10 ∈ G.vertices := by
  rcases mem_deg5To3Graph_vertices.mp hx with
      ⟨v, hv, _, rfl⟩ | ⟨v, hv, hs, ⟨s, hlt, rfl⟩ | ⟨t, hlt, rfl⟩⟩
  · have : unsplitV v / 10 = v := by dsimp [unsplitV]; omega
    rwa [this]
  · have hd := (isSplitVert_eq_true_iff.mp hs).2
    have : copyV v s / 10 = v := by dsimp [copyV]; omega
    rwa [this]
  · have hd := (isSplitVert_eq_true_iff.mp hs).2
    have : connV v t / 10 = v := by dsimp [connV]; omega
    rwa [this]

theorem portV_div_ten {G : Graph} {u w : ℕ} (huw : w ∈ nbrs G u) :
    portV G u w / 10 = u := by
  dsimp [portV]
  cases hs : isSplitVert G u
  · simp only [Bool.false_eq_true, ↓reduceIte, unsplitV]; omega
  · simp only [↓reduceIte, copyV]
    have hd := (isSplitVert_eq_true_iff.mp hs).2
    have hidx := list_idxOf_lt_length_of_mem huw
    omega

theorem portV_mod_ten_le_five {G : Graph} {u w : ℕ} (huw : w ∈ nbrs G u) :
    portV G u w % 10 ≤ 5 := by
  dsimp [portV]
  cases hs : isSplitVert G u
  · simp only [Bool.false_eq_true, ↓reduceIte, unsplitV]; omega
  · simp only [↓reduceIte, copyV]
    have hd := (isSplitVert_eq_true_iff.mp hs).2
    have hidx := list_idxOf_lt_length_of_mem huw
    omega

theorem portV_mem_vertices {G : Graph} {u w : ℕ} (hu : u ∈ G.vertices) (huw : w ∈ nbrs G u) :
    portV G u w ∈ (deg5To3Graph G).vertices := by
  dsimp [portV]
  cases hs : isSplitVert G u
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact mem_deg5To3Graph_vertices.mpr (Or.inl ⟨u, hu, hs, rfl⟩)
  · simp only [↓reduceIte]
    exact mem_deg5To3Graph_vertices.mpr
      (Or.inr ⟨u, hu, hs, Or.inl ⟨(nbrs G u).idxOf w, list_idxOf_lt_length_of_mem huw, rfl⟩⟩)

theorem mem_deg5To3Graph_edges {G : Graph} {p : ℕ × ℕ} :
    p ∈ (deg5To3Graph G).edges ↔
      (∃ e ∈ G.edgeList, p = (portV G e.1 e.2, portV G e.2 e.1)) ∨
      (∃ v ∈ G.vertices, isSplitVert G v = true ∧
        ∃ t < (nbrs G v).length - 1,
          p = (copyV v t, connV v t) ∨ p = (connV v t, copyV v (t + 1))) := by
  dsimp [deg5To3Graph]
  rw [List.mem_append, List.mem_map, List.mem_flatMap]
  refine or_congr ⟨fun ⟨e, he, hp⟩ ↦ ⟨e, he, hp.symm⟩, fun ⟨e, he, hp⟩ ↦ ⟨e, he, hp.symm⟩⟩ ?_
  constructor
  · rintro ⟨v, hv, hp⟩
    have hvV : v ∈ G.vertices := Graph.mem_distinctVertices.mp hv
    cases hs : isSplitVert G v
    · rw [hs] at hp; simp at hp
    · rw [hs] at hp
      simp only [↓reduceIte, List.mem_flatMap, List.mem_range, tail_range_length,
        List.mem_cons, List.not_mem_nil, or_false] at hp
      obtain ⟨t, ht, hpair⟩ := hp
      exact ⟨v, hvV, hs, t, ht, hpair⟩
  · rintro ⟨v, hvV, hs, t, ht, hpair⟩
    refine ⟨v, Graph.mem_distinctVertices.mpr hvV, ?_⟩
    rw [hs]
    simp only [↓reduceIte, List.mem_flatMap, List.mem_range, tail_range_length,
      List.mem_cons, List.not_mem_nil, or_false]
    exact ⟨t, ht, hpair⟩

theorem edgeList_mem_nbrs {G : Graph} {e : ℕ × ℕ} (he : e ∈ G.edgeList) :
    e.1 ∈ G.vertices ∧ e.2 ∈ G.vertices ∧ e.1 ≠ e.2 ∧ e.2 ∈ nbrs G e.1 ∧ e.1 ∈ nbrs G e.2 := by
  obtain ⟨hem, hne, he1, he2⟩ := Graph.of_mem_edgeList he
  have hadj : G.induced.Adj ⟨e.1, he1⟩ ⟨e.2, he2⟩ :=
    Graph.induced_adj.mpr (Graph.toSimpleGraph_adj.mpr ⟨hne, Or.inl hem⟩)
  exact ⟨he1, he2, hne, (mem_nbrs_iff_adj he1).mpr ⟨he2, hadj⟩,
    (mem_nbrs_iff_adj he2).mpr ⟨he1, hadj.symm⟩⟩

theorem exists_edgeList_of_mem_nbrs {G : Graph} {u w : ℕ} (hu : u ∈ G.vertices)
    (huw : w ∈ nbrs G u) :
    ∃ e ∈ G.edgeList, e = (u, w) ∨ e = (w, u) := by
  obtain ⟨hw, hadj⟩ := (mem_nbrs_iff_adj hu).mp huw
  obtain ⟨i, hi, hp⟩ := Graph.exists_getD_edgeList_of_adj hadj
  exact ⟨G.edgeList.getD i (0, 0), Graph.getD_edgeList_mem hi, hp⟩

theorem deg5To3Graph_adj_portV {G : Graph} {u w : ℕ} (hu : u ∈ G.vertices)
    (huw : w ∈ nbrs G u) :
    (deg5To3Graph G).induced.Adj ⟨portV G u w, portV_mem_vertices hu huw⟩
      ⟨portV G w u, portV_mem_vertices ((mem_nbrs.mp huw).1) (mem_nbrs_symm hu huw)⟩ := by
  have hne_uw : u ≠ w := ne_of_mem_nbrs hu huw
  have hwu : u ∈ nbrs G w := mem_nbrs_symm hu huw
  have hne_port : portV G u w ≠ portV G w u := by
    intro heq
    have hd := congrArg (· / 10) heq
    rw [portV_div_ten huw, portV_div_ten hwu] at hd
    exact hne_uw hd
  obtain ⟨e, he, rfl | rfl⟩ := exists_edgeList_of_mem_nbrs hu huw
  · exact Graph.induced_adj.mpr (Graph.toSimpleGraph_adj.mpr
      ⟨hne_port, Or.inl (mem_deg5To3Graph_edges.mpr (Or.inl ⟨(u, w), he, rfl⟩))⟩)
  · exact Graph.induced_adj.mpr (Graph.toSimpleGraph_adj.mpr
      ⟨hne_port, Or.inr (mem_deg5To3Graph_edges.mpr (Or.inl ⟨(w, u), he, rfl⟩))⟩)

theorem deg5To3Graph_adj_unsplitV {G : Graph} {v : ℕ} (hv : v ∈ G.vertices)
    (hs : isSplitVert G v = false) {y : { z // z ∈ (deg5To3Graph G).vertices }} :
    (deg5To3Graph G).induced.Adj
        ⟨unsplitV v, mem_deg5To3Graph_vertices.mpr (Or.inl ⟨v, hv, hs, rfl⟩)⟩ y ↔
      ∃ w ∈ nbrs G v, y.val = portV G w v := by
  constructor
  · intro hadj
    obtain ⟨_, hed | hed⟩ := (Graph.induced_adj.trans Graph.toSimpleGraph_adj).mp hadj
    · rcases mem_deg5To3Graph_edges.mp hed with ⟨e, he, hp⟩ | ⟨v', _, hs', t, ht, hp | hp⟩
      · obtain ⟨h1, h2⟩ := Prod.mk.inj hp
        obtain ⟨_, _, _, he12, he21⟩ := edgeList_mem_nbrs he
        have hd1 := congrArg (· / 10) h1
        rw [portV_div_ten he12] at hd1
        have hve1 : v = e.1 := by dsimp [unsplitV] at hd1; omega
        exact ⟨e.2, hve1 ▸ he12, h2.trans (hve1 ▸ rfl)⟩
      · obtain ⟨h1, _⟩ := Prod.mk.inj hp
        have hd := (isSplitVert_eq_true_iff.mp hs').2
        dsimp [unsplitV, copyV] at h1; omega
      · obtain ⟨h1, _⟩ := Prod.mk.inj hp
        have hd := (isSplitVert_eq_true_iff.mp hs').2
        dsimp [unsplitV, connV] at h1; omega
    · rcases mem_deg5To3Graph_edges.mp hed with ⟨e, he, hp⟩ | ⟨v', _, hs', t, ht, hp | hp⟩
      · obtain ⟨h1, h2⟩ := Prod.mk.inj hp
        obtain ⟨_, _, _, he12, he21⟩ := edgeList_mem_nbrs he
        have hd2 := congrArg (· / 10) h2
        rw [portV_div_ten he21] at hd2
        have hve2 : v = e.2 := by dsimp [unsplitV] at hd2; omega
        exact ⟨e.1, hve2 ▸ he21, h1.trans (hve2 ▸ rfl)⟩
      · obtain ⟨_, h2⟩ := Prod.mk.inj hp
        have hd := (isSplitVert_eq_true_iff.mp hs').2
        dsimp [unsplitV, connV] at h2; omega
      · obtain ⟨_, h2⟩ := Prod.mk.inj hp
        have hd := (isSplitVert_eq_true_iff.mp hs').2
        dsimp [unsplitV, copyV] at h2; omega
  · rintro ⟨w, hvw, hy⟩
    have hport := deg5To3Graph_adj_portV hv hvw
    convert hport using 2
    dsimp [portV]; rw [hs]; rfl

theorem deg5To3Graph_adj_copyV {G : Graph} {v s : ℕ} (hv : v ∈ G.vertices)
    (hs : isSplitVert G v = true) (hlt : s < (nbrs G v).length)
    {y : { z // z ∈ (deg5To3Graph G).vertices }} :
    (deg5To3Graph G).induced.Adj
        ⟨copyV v s, mem_deg5To3Graph_vertices.mpr (Or.inr ⟨v, hv, hs, Or.inl ⟨s, hlt, rfl⟩⟩)⟩ y ↔
      y.val = portV G ((nbrs G v).getD s 0) v ∨
        (0 < s ∧ y.val = connV v (s - 1)) ∨
        (s + 1 < (nbrs G v).length ∧ y.val = connV v s) := by
  have hd_le := (isSplitVert_eq_true_iff.mp hs).2
  constructor
  · intro hadj
    obtain ⟨_, hed | hed⟩ := (Graph.induced_adj.trans Graph.toSimpleGraph_adj).mp hadj
    · rcases mem_deg5To3Graph_edges.mp hed with ⟨e, he, hp⟩ | ⟨v', _, hs', t, ht, hp | hp⟩
      · obtain ⟨h1, h2⟩ := Prod.mk.inj hp
        obtain ⟨_, _, _, he12, _⟩ := edgeList_mem_nbrs he
        have hd1 := congrArg (· / 10) h1
        rw [portV_div_ten he12] at hd1
        have hve1 : e.1 = v := by dsimp [copyV] at hd1; omega
        rw [hve1] at h1 he12
        dsimp [portV] at h1
        rw [hs] at h1
        simp only [↓reduceIte, copyV] at h1
        have hs_eq : s = (nbrs G v).idxOf e.2 := by omega
        have he2_eq : (nbrs G v).getD s 0 = e.2 := by
          rw [hs_eq]
          exact list_getD_idxOf he12 0
        exact Or.inl (h2.trans (by rw [he2_eq, hve1]))
      · obtain ⟨h1, h2⟩ := Prod.mk.inj hp
        have hd' := (isSplitVert_eq_true_iff.mp hs').2
        have hvv : v' = v := by dsimp [copyV] at h1; omega
        subst hvv
        have hts : t = s := by dsimp [copyV] at h1; omega
        subst hts
        exact Or.inr (Or.inr ⟨by omega, h2⟩)
      · obtain ⟨h1, _⟩ := Prod.mk.inj hp
        have hd' := (isSplitVert_eq_true_iff.mp hs').2
        dsimp [copyV, connV] at h1; omega
    · rcases mem_deg5To3Graph_edges.mp hed with ⟨e, he, hp⟩ | ⟨v', _, hs', t, ht, hp | hp⟩
      · obtain ⟨h1, h2⟩ := Prod.mk.inj hp
        obtain ⟨_, _, _, _, he21⟩ := edgeList_mem_nbrs he
        have hd2 := congrArg (· / 10) h2
        rw [portV_div_ten he21] at hd2
        have hve2 : e.2 = v := by dsimp [copyV] at hd2; omega
        rw [hve2] at h2 he21
        dsimp [portV] at h2
        rw [hs] at h2
        simp only [↓reduceIte, copyV] at h2
        have hs_eq : s = (nbrs G v).idxOf e.1 := by omega
        have he1_eq : (nbrs G v).getD s 0 = e.1 := by
          rw [hs_eq]
          exact list_getD_idxOf he21 0
        exact Or.inl (h1.trans (by rw [he1_eq, hve2]))
      · obtain ⟨_, h2⟩ := Prod.mk.inj hp
        have hd' := (isSplitVert_eq_true_iff.mp hs').2
        dsimp [copyV, connV] at h2; omega
      · obtain ⟨h1, h2⟩ := Prod.mk.inj hp
        have hd' := (isSplitVert_eq_true_iff.mp hs').2
        have hvv : v' = v := by dsimp [copyV] at h2; omega
        subst hvv
        have hs_pos : 0 < s := by dsimp [copyV] at h2; omega
        have hts : t = s - 1 := by dsimp [copyV] at h2; omega
        subst hts
        exact Or.inr (Or.inl ⟨hs_pos, h1⟩)
  · rintro (hy | ⟨hpos, hy⟩ | ⟨hlt', hy⟩)
    · have hw_mem : (nbrs G v).getD s 0 ∈ nbrs G v := list_getD_mem hlt 0
      have hidx : (nbrs G v).idxOf ((nbrs G v).getD s 0) = s :=
        list_idxOf_getD (nodup_nbrs G v) hlt 0
      have hport := deg5To3Graph_adj_portV hv hw_mem
      convert hport using 2
      dsimp [portV]; rw [hs]; simp only [↓reduceIte, hidx]
    · have ht : s - 1 < (nbrs G v).length - 1 := by omega
      have hne : copyV v s ≠ y.val := by
        rw [hy]; dsimp [copyV, connV]; omega
      refine Graph.induced_adj.mpr (Graph.toSimpleGraph_adj.mpr ⟨hne, Or.inr ?_⟩)
      refine mem_deg5To3Graph_edges.mpr (Or.inr ⟨v, hv, hs, s - 1, ht, Or.inr ?_⟩)
      exact Prod.ext hy (by dsimp [copyV]; omega)
    · have ht : s < (nbrs G v).length - 1 := by omega
      have hne : copyV v s ≠ y.val := by
        rw [hy]; dsimp [copyV, connV]; omega
      refine Graph.induced_adj.mpr (Graph.toSimpleGraph_adj.mpr ⟨hne, Or.inl ?_⟩)
      refine mem_deg5To3Graph_edges.mpr (Or.inr ⟨v, hv, hs, s, ht, Or.inl ?_⟩)
      exact Prod.ext rfl hy

theorem deg5To3Graph_adj_connV {G : Graph} {v t : ℕ} (hv : v ∈ G.vertices)
    (hs : isSplitVert G v = true) (hlt : t < (nbrs G v).length - 1)
    {y : { z // z ∈ (deg5To3Graph G).vertices }} :
    (deg5To3Graph G).induced.Adj
        ⟨connV v t, mem_deg5To3Graph_vertices.mpr (Or.inr ⟨v, hv, hs, Or.inr ⟨t, hlt, rfl⟩⟩)⟩ y ↔
      y.val = copyV v t ∨ y.val = copyV v (t + 1) := by
  have hd_le := (isSplitVert_eq_true_iff.mp hs).2
  constructor
  · intro hadj
    obtain ⟨_, hed | hed⟩ := (Graph.induced_adj.trans Graph.toSimpleGraph_adj).mp hadj
    · rcases mem_deg5To3Graph_edges.mp hed with ⟨e, he, hp⟩ | ⟨v', _, hs', t', ht', hp | hp⟩
      · obtain ⟨h1, _⟩ := Prod.mk.inj hp
        obtain ⟨_, _, _, he12, _⟩ := edgeList_mem_nbrs he
        have hm := portV_mod_ten_le_five he12
        rw [← h1] at hm
        dsimp [connV] at hm; omega
      · obtain ⟨h1, _⟩ := Prod.mk.inj hp
        have hd' := (isSplitVert_eq_true_iff.mp hs').2
        dsimp [connV, copyV] at h1; omega
      · obtain ⟨h1, h2⟩ := Prod.mk.inj hp
        have hd' := (isSplitVert_eq_true_iff.mp hs').2
        have hvv : v' = v := by dsimp [connV] at h1; omega
        subst hvv
        have htt : t' = t := by dsimp [connV] at h1; omega
        subst htt
        exact Or.inr h2
    · rcases mem_deg5To3Graph_edges.mp hed with ⟨e, he, hp⟩ | ⟨v', _, hs', t', ht', hp | hp⟩
      · obtain ⟨_, h2⟩ := Prod.mk.inj hp
        obtain ⟨_, _, _, _, he21⟩ := edgeList_mem_nbrs he
        have hm := portV_mod_ten_le_five he21
        rw [← h2] at hm
        dsimp [connV] at hm; omega
      · obtain ⟨h1, h2⟩ := Prod.mk.inj hp
        have hd' := (isSplitVert_eq_true_iff.mp hs').2
        have hvv : v' = v := by dsimp [connV] at h2; omega
        subst hvv
        have htt : t' = t := by dsimp [connV] at h2; omega
        subst htt
        exact Or.inl h1
      · obtain ⟨_, h2⟩ := Prod.mk.inj hp
        have hd' := (isSplitVert_eq_true_iff.mp hs').2
        dsimp [connV, copyV] at h2; omega
  · rintro (hy | hy)
    · have hne : connV v t ≠ y.val := by rw [hy]; dsimp [connV, copyV]; omega
      refine Graph.induced_adj.mpr (Graph.toSimpleGraph_adj.mpr ⟨hne, Or.inr ?_⟩)
      exact mem_deg5To3Graph_edges.mpr (Or.inr ⟨v, hv, hs, t, hlt, Or.inl (Prod.ext hy rfl)⟩)
    · have hne : connV v t ≠ y.val := by rw [hy]; dsimp [connV, copyV]; omega
      refine Graph.induced_adj.mpr (Graph.toSimpleGraph_adj.mpr ⟨hne, Or.inl ?_⟩)
      exact mem_deg5To3Graph_edges.mpr (Or.inr ⟨v, hv, hs, t, hlt, Or.inr (Prod.ext rfl hy)⟩)

end Deg5To3

/-! ### Lemma 7: Bipartiteness and maximum degree at most 3 (`arXiv.tex:406-419`) -/

/-- `deg5To3Graph G` is bipartite if and only if `G` is bipartite (`arXiv.tex:414-419`). -/
theorem deg5To3Graph_isBipartite_iff {G : Graph} :
    (deg5To3Graph G).induced.IsBipartite ↔ G.induced.IsBipartite := by
  constructor
  · rintro ⟨C'⟩
    let colF : Fin 2 ≃ Bool :=
      { toFun := fun i ↦ i.val == 1
        invFun := fun b ↦ if b then 1 else 0
        left_inv := fun ⟨i, hi⟩ ↦ by interval_cases i <;> rfl
        right_inv := fun b ↦ by cases b <;> rfl }
    have hcopy_col : ∀ {v : ℕ} (hv : v ∈ G.vertices) (hs : isSplitVert G v = true)
        (s : ℕ) (hlt : s < (nbrs G v).length),
        C' ⟨copyV v s, mem_deg5To3Graph_vertices.mpr (Or.inr ⟨v, hv, hs, Or.inl ⟨s, hlt, rfl⟩⟩)⟩ =
          C' ⟨copyV v 0, mem_deg5To3Graph_vertices.mpr
            (Or.inr ⟨v, hv, hs, Or.inl ⟨0, by omega, rfl⟩⟩)⟩ := by
      intro v hv hs s hlt
      induction s with
      | zero => rfl
      | succ t ih =>
        have ht_lt : t < (nbrs G v).length := by omega
        have ht_dm1 : t < (nbrs G v).length - 1 := by omega
        let vc_t : { z // z ∈ (deg5To3Graph G).vertices } :=
          ⟨copyV v t, mem_deg5To3Graph_vertices.mpr (Or.inr ⟨v, hv, hs, Or.inl ⟨t, ht_lt, rfl⟩⟩)⟩
        let vconn : { z // z ∈ (deg5To3Graph G).vertices } :=
          ⟨connV v t, mem_deg5To3Graph_vertices.mpr
            (Or.inr ⟨v, hv, hs, Or.inr ⟨t, ht_dm1, rfl⟩⟩)⟩
        let vc_t1 : { z // z ∈ (deg5To3Graph G).vertices } :=
          ⟨copyV v (t + 1), mem_deg5To3Graph_vertices.mpr
            (Or.inr ⟨v, hv, hs, Or.inl ⟨t + 1, hlt, rfl⟩⟩)⟩
        have hadj1 : (deg5To3Graph G).induced.Adj vconn vc_t :=
          (deg5To3Graph_adj_connV hv hs ht_dm1).mpr (Or.inl rfl)
        have hadj2 : (deg5To3Graph G).induced.Adj vconn vc_t1 :=
          (deg5To3Graph_adj_connV hv hs ht_dm1).mpr (Or.inr rfl)
        have hne1 := C'.valid hadj1
        have hne2 := C'.valid hadj2
        have heq_t : C' vc_t1 = C' vc_t := by
          rcases hc0 : C' vconn with ⟨c0, hc0_lt⟩
          rcases hc1 : C' vc_t with ⟨c1, hc1_lt⟩
          rcases hc2 : C' vc_t1 with ⟨c2, hc2_lt⟩
          rw [hc0, hc1] at hne1
          rw [hc0, hc2] at hne2
          apply Fin.ext
          have : c0 ≠ c1 := fun h ↦ hne1 (Fin.ext h)
          have : c0 ≠ c2 := fun h ↦ hne2 (Fin.ext h)
          omega
        exact heq_t.trans (ih ht_lt)
    let baseVert : { v // v ∈ G.vertices } → { z // z ∈ (deg5To3Graph G).vertices } := fun u ↦
      if hs : isSplitVert G u.val = true then
        have hd4 := (isSplitVert_eq_true_iff.mp hs).1
        ⟨copyV u.val 0, mem_deg5To3Graph_vertices.mpr
          (Or.inr ⟨u.val, u.2, hs, Or.inl ⟨0, by omega, rfl⟩⟩)⟩
      else
        have hsf : isSplitVert G u.val = false := Bool.eq_false_iff.mpr hs
        ⟨unsplitV u.val, mem_deg5To3Graph_vertices.mpr (Or.inl ⟨u.val, u.2, hsf, rfl⟩)⟩
    have hport_col : ∀ (u w : { v // v ∈ G.vertices }) (huw : w.val ∈ nbrs G u.val),
        C' ⟨portV G u.val w.val, portV_mem_vertices u.2 huw⟩ = C' (baseVert u) := by
      intro u w huw
      dsimp only [baseVert]
      by_cases hs : isSplitVert G u.val = true
      · rw [dite_eq_left hs]
        have hlt := list_idxOf_lt_length_of_mem huw
        have heq : (⟨portV G u.val w.val, portV_mem_vertices u.2 huw⟩ :
            { z // z ∈ (deg5To3Graph G).vertices }) =
            ⟨copyV u.val ((nbrs G u.val).idxOf w.val), mem_deg5To3Graph_vertices.mpr
              (Or.inr ⟨u.val, u.2, hs, Or.inl ⟨_, hlt, rfl⟩⟩)⟩ :=
          Subtype.ext (by dsimp [portV]; rw [hs]; simp)
        rw [heq]
        exact hcopy_col u.2 hs _ hlt
      · rw [dite_eq_right hs]
        have hsf : isSplitVert G u.val = false := Bool.eq_false_iff.mpr hs
        congr 1
        exact Subtype.ext (by dsimp [portV]; rw [hsf]; simp)
    refine ⟨Coloring.mk (fun u ↦ C' (baseVert u)) ?_⟩
    intro u w hadj
    have huw : w.val ∈ nbrs G u.val := (mem_nbrs_iff_adj u.2).mpr ⟨w.2, hadj⟩
    have hwu : u.val ∈ nbrs G w.val := mem_nbrs_symm u.2 huw
    rw [← hport_col u w huw, ← hport_col w u hwu]
    have hp_adj := deg5To3Graph_adj_portV u.2 huw
    convert C'.valid hp_adj using 2
  · rintro ⟨C⟩
    let toBool : Fin 2 → Bool := fun i ↦ i.val == 1
    let ofBool : Bool → Fin 2 := fun b ↦ if b then 1 else 0
    have hofBool_inj : ∀ {b₁ b₂ : Bool}, ofBool b₁ = ofBool b₂ → b₁ = b₂ := by
      intro b₁ b₂ h; cases b₁ <;> cases b₂ <;> first | rfl | cases h
    have ktoBool_inj : ∀ {i₁ i₂ : Fin 2}, toBool i₁ = toBool i₂ → i₁ = i₂ := by
      rintro ⟨i₁, h₁⟩ ⟨i₂, h₂⟩ h
      interval_cases i₁ <;> interval_cases i₂ <;> first | rfl | cases h
    have hne_not : ∀ b : Bool, b ≠ !b := fun b ↦ by cases b <;> decide
    let col : { z // z ∈ (deg5To3Graph G).vertices } → Fin 2 := fun x ↦
      let b := toBool (C ⟨x.val / 10, div_ten_mem_vertices x.2⟩)
      ofBool (if x.val % 10 ≤ 5 then b else !b)
    refine ⟨Coloring.mk col ?_⟩
    intro x y hxy heq
    have hb_eq := hofBool_inj heq
    obtain ⟨_, hed | hed⟩ := (Graph.induced_adj.trans Graph.toSimpleGraph_adj).mp hxy
    · rcases mem_deg5To3Graph_edges.mp hed with ⟨e, he, hp⟩ | ⟨v, hv, hs, t, ht, hp | hp⟩
      · obtain ⟨h1, h2⟩ := Prod.mk.inj hp
        obtain ⟨he1, he2, _, he12, he21⟩ := edgeList_mem_nbrs he
        have hm1 : x.val % 10 ≤ 5 := h1 ▸ portV_mod_ten_le_five he12
        have hm2 : y.val % 10 ≤ 5 := h2 ▸ portV_mod_ten_le_five he21
        rw [ite_eq_left hm1, ite_eq_left hm2] at hb_eq
        have hd1 : (⟨x.val / 10, div_ten_mem_vertices x.2⟩ : { v // v ∈ G.vertices }) =
            ⟨e.1, he1⟩ := Subtype.ext (by dsimp only; rw [h1, portV_div_ten he12])
        have hd2 : (⟨y.val / 10, div_ten_mem_vertices y.2⟩ : { v // v ∈ G.vertices }) =
            ⟨e.2, he2⟩ := Subtype.ext (by dsimp only; rw [h2, portV_div_ten he21])
        rw [hd1, hd2] at hb_eq
        have hadj_e : G.induced.Adj ⟨e.1, he1⟩ ⟨e.2, he2⟩ :=
          ((mem_nbrs_iff_adj he1).mp he12).2
        exact C.valid hadj_e (ktoBool_inj hb_eq)
      · obtain ⟨h1, h2⟩ := Prod.mk.inj hp
        have hd := (isSplitVert_eq_true_iff.mp hs).2
        have hm1 : x.val % 10 ≤ 5 := by rw [h1]; dsimp [copyV]; omega
        have hm2 : ¬ y.val % 10 ≤ 5 := by rw [h2]; dsimp [connV]; omega
        rw [ite_eq_left hm1, ite_eq_right hm2] at hb_eq
        have hd_xy : (⟨x.val / 10, div_ten_mem_vertices x.2⟩ : { v // v ∈ G.vertices }) =
            ⟨y.val / 10, div_ten_mem_vertices y.2⟩ :=
          Subtype.ext (by dsimp only; rw [h1, h2]; dsimp [copyV, connV]; omega)
        rw [hd_xy] at hb_eq
        exact hne_not _ hb_eq
      · obtain ⟨h1, h2⟩ := Prod.mk.inj hp
        have hd := (isSplitVert_eq_true_iff.mp hs).2
        have hm1 : ¬ x.val % 10 ≤ 5 := by rw [h1]; dsimp [connV]; omega
        have hm2 : y.val % 10 ≤ 5 := by rw [h2]; dsimp [copyV]; omega
        rw [ite_eq_right hm1, ite_eq_left hm2] at hb_eq
        have hd_xy : (⟨x.val / 10, div_ten_mem_vertices x.2⟩ : { v // v ∈ G.vertices }) =
            ⟨y.val / 10, div_ten_mem_vertices y.2⟩ :=
          Subtype.ext (by dsimp only; rw [h1, h2]; dsimp [connV, copyV]; omega)
        rw [hd_xy] at hb_eq
        exact hne_not _ hb_eq.symm
    · rcases mem_deg5To3Graph_edges.mp hed with ⟨e, he, hp⟩ | ⟨v, hv, hs, t, ht, hp | hp⟩
      · obtain ⟨h1, h2⟩ := Prod.mk.inj hp
        obtain ⟨he1, he2, _, he12, he21⟩ := edgeList_mem_nbrs he
        have hm1 : y.val % 10 ≤ 5 := h1 ▸ portV_mod_ten_le_five he12
        have hm2 : x.val % 10 ≤ 5 := h2 ▸ portV_mod_ten_le_five he21
        rw [ite_eq_left hm2, ite_eq_left hm1] at hb_eq
        have hd1 : (⟨y.val / 10, div_ten_mem_vertices y.2⟩ : { v // v ∈ G.vertices }) =
            ⟨e.1, he1⟩ := Subtype.ext (by dsimp only; rw [h1, portV_div_ten he12])
        have hd2 : (⟨x.val / 10, div_ten_mem_vertices x.2⟩ : { v // v ∈ G.vertices }) =
            ⟨e.2, he2⟩ := Subtype.ext (by dsimp only; rw [h2, portV_div_ten he21])
        rw [hd1, hd2] at hb_eq
        have hadj_e : G.induced.Adj ⟨e.2, he2⟩ ⟨e.1, he1⟩ :=
          (((mem_nbrs_iff_adj he1).mp he12).2).symm
        exact C.valid hadj_e (ktoBool_inj hb_eq)
      · obtain ⟨h1, h2⟩ := Prod.mk.inj hp
        have hd := (isSplitVert_eq_true_iff.mp hs).2
        have hm1 : y.val % 10 ≤ 5 := by rw [h1]; dsimp [copyV]; omega
        have hm2 : ¬ x.val % 10 ≤ 5 := by rw [h2]; dsimp [connV]; omega
        rw [ite_eq_right hm2, ite_eq_left hm1] at hb_eq
        have hd_xy : (⟨x.val / 10, div_ten_mem_vertices x.2⟩ : { v // v ∈ G.vertices }) =
            ⟨y.val / 10, div_ten_mem_vertices y.2⟩ :=
          Subtype.ext (by dsimp only; rw [h1, h2]; dsimp [copyV, connV]; omega)
        rw [hd_xy] at hb_eq
        exact hne_not _ hb_eq.symm
      · obtain ⟨h1, h2⟩ := Prod.mk.inj hp
        have hd := (isSplitVert_eq_true_iff.mp hs).2
        have hm1 : ¬ y.val % 10 ≤ 5 := by rw [h1]; dsimp [connV]; omega
        have hm2 : x.val % 10 ≤ 5 := by rw [h2]; dsimp [copyV]; omega
        rw [ite_eq_left hm2, ite_eq_right hm1] at hb_eq
        have hd_xy : (⟨x.val / 10, div_ten_mem_vertices x.2⟩ : { v // v ∈ G.vertices }) =
            ⟨y.val / 10, div_ten_mem_vertices y.2⟩ :=
          Subtype.ext (by dsimp only; rw [h1, h2]; dsimp [connV, copyV]; omega)
        rw [hd_xy] at hb_eq
        exact hne_not _ hb_eq

private theorem degree_le_of_adj_mem_list {H : Graph} (x : { z // z ∈ H.vertices }) (L : List ℕ)
    (hsub : ∀ y : { z // z ∈ H.vertices }, H.induced.Adj x y → y.val ∈ L) :
    H.induced.degree x ≤ L.length := by
  rw [← card_neighborFinset_eq_degree]
  let f : { z // z ∈ H.vertices } ↪ ℕ := ⟨Subtype.val, Subtype.val_injective⟩
  have himg : (H.induced.neighborFinset x).map f ⊆ L.toFinset := by
    intro a ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp ha
    rw [mem_neighborFinset] at hy
    exact List.mem_toFinset.mpr (hsub y hy)
  calc
    (H.induced.neighborFinset x).card
      = ((H.induced.neighborFinset x).map f).card := (Finset.card_map f).symm
    _ ≤ L.toFinset.card := Finset.card_le_card himg
    _ ≤ L.length := List.toFinset_card_le L

/-- If `G.induced.maxDegree ≤ 5`, then `(deg5To3Graph G).induced.maxDegree ≤ 3`
(`arXiv.tex:410-413`). -/
theorem deg5To3Graph_maxDegree_le_three {G : Graph} (hdeg : G.induced.maxDegree ≤ 5) :
    (deg5To3Graph G).induced.maxDegree ≤ 3 := by
  apply (deg5To3Graph G).induced.maxDegree_le_of_forall_degree_le
  intro x
  rcases mem_deg5To3Graph_vertices.mp x.2 with
      ⟨v, hv, hs, hx⟩ | ⟨v, hv, hs, ⟨s, hlt, hx⟩ | ⟨t, hlt, hx⟩⟩
  · have hx_eq : x = ⟨unsplitV v, mem_deg5To3Graph_vertices.mpr (Or.inl ⟨v, hv, hs, rfl⟩)⟩ :=
      Subtype.ext hx
    rw [hx_eq]
    have hdeg_v : (nbrs G v).length ≤ 3 := by
      have hle5 : (nbrs G v).length ≤ 5 :=
        (length_nbrs_eq_degree ⟨v, hv⟩).trans_le ((G.induced.degree_le_maxDegree ⟨v,
          hv⟩).trans hdeg)
      have hnot4 : ¬ (4 ≤ (nbrs G v).length ∧ (nbrs G v).length ≤ 5) :=
        decide_eq_false_iff_not.mp hs
      omega
    have hle := degree_le_of_adj_mem_list
      (⟨unsplitV v, mem_deg5To3Graph_vertices.mpr (Or.inl ⟨v, hv, hs, rfl⟩)⟩ :
        { z // z ∈ (deg5To3Graph G).vertices })
      ((nbrs G v).map fun w ↦ portV G w v)
      (fun y hadj ↦ by
        obtain ⟨w, hw, hy⟩ := (deg5To3Graph_adj_unsplitV hv hs).mp hadj
        rw [hy]
        exact List.mem_map.mpr ⟨w, hw, rfl⟩)
    rw [List.length_map] at hle
    exact hle.trans hdeg_v
  · have hx_eq : x = ⟨copyV v s,
        mem_deg5To3Graph_vertices.mpr (Or.inr ⟨v, hv, hs, Or.inl ⟨s, hlt, rfl⟩⟩)⟩ :=
      Subtype.ext hx
    rw [hx_eq]
    exact degree_le_of_adj_mem_list _ [portV G ((nbrs G v).getD s 0) v, connV v (s - 1), connV v s]
      (fun y hadj ↦ by
        rcases (deg5To3Graph_adj_copyV hv hs hlt).mp hadj with hy | ⟨_, hy⟩ | ⟨_, hy⟩ <;>
          simp [hy])
  · have hx_eq : x = ⟨connV v t,
        mem_deg5To3Graph_vertices.mpr (Or.inr ⟨v, hv, hs, Or.inr ⟨t, hlt, rfl⟩⟩)⟩ :=
      Subtype.ext hx
    rw [hx_eq]
    have hle := degree_le_of_adj_mem_list _ [copyV v t, copyV v (t + 1)]
      (fun y hadj ↦ by
        rcases (deg5To3Graph_adj_connV hv hs hlt).mp hadj with hy | hy <;> simp [hy])
    simp only [List.length_cons, List.length_nil] at hle
    omega

/-- **Lemma 7** (`\label{lem:5to3_bipartite}`, `arXiv.tex:406-408`): if `G` is a bipartite graph
of maximum degree at most `5`, then `G' = deg5To3Graph G` is a bipartite graph of maximum degree
at most `3`. -/
theorem lem_5to3_bipartite {G : Graph} (hbip : G.induced.IsBipartite)
    (hdeg : G.induced.maxDegree ≤ 5) :
    (deg5To3Graph G).induced.IsBipartite ∧ (deg5To3Graph G).induced.maxDegree ≤ 3 :=
  ⟨deg5To3Graph_isBipartite_iff.mpr hbip, deg5To3Graph_maxDegree_le_three hdeg⟩

end Papers.arxiv_2608_18617
