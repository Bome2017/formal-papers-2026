module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinni Lin, Fernando Antoneli, Yangyang
   Wang, "Automated Classification of Homeostasis Structure in Input-Output Networks",
   arXiv:2603.08882 (v1), https://arxiv.org/abs/2603.08882v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Homeostasis.BlockIrreducibility
public import PaperLib.Dynamics.Homeostasis.CycleSeparation
public import Papers.arxiv_2603_08882.InputEqOutput

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.FinCases

/-!
# 12-Node Benchmark Network, Cholesterol Network, and Conservation-Law Reduction

Formalizes Section 3 (12-node workflow benchmark network), Subsection 4.1,
Remark `\label{rm:conservation}`, and Appendix A of
Xinni Lin, Fernando Antoneli, and Yangyang Wang, *Automated Classification of Homeostasis Structure
in Input-Output Networks* (`arXiv:2603.08882v1`), under standard Lean axioms. -/

public section
namespace Papers.arxiv_2603_08882
open Dynamics Finset Function Matrix Relation

section PrivateHelpers
private abbrev neSub {n : ℕ} {ι : Fin n} (x : Fin n) (h : x ≠ ι := by decide) :
    {v : Fin n // v ≠ ι} := ⟨x, h⟩
private noncomputable def equivOfInj {α β : Type*} [Fintype α] [Fintype β] (f : α → β)
    (hi : Injective f := by decide) (hc : Fintype.card α = Fintype.card β := by decide) : α ≃ β :=
  Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hi, hc⟩)
private def enumPathsAux (adj : Fin 12 → Fin 12 → Bool) (o : Fin 12) :
    ℕ → Fin 12 → List (Fin 12) → List (List (Fin 12))
  | 0, u, _ => if u == o then [[o]] else []
  | k + 1, u, vis => if u == o then [[o]] else (List.finRange 12).flatMap fun w ↦
      if adj u w && !vis.contains w && w != u then
        (enumPathsAux adj o k w (u :: vis)).map (u :: ·) else []
private lemma enumPathsAux_sound {adj : Fin 12 → Fin 12 → Bool} {D : Digraph (Fin 12)}
    (hadj : ∀ a b, D.Adj a b ↔ adj a b = true) (o : Fin 12) : ∀ k u vis {P}, u ∉ vis →
      P ∈ enumPathsAux adj o k u vis → D.IsDirectedPathFromTo P u o ∧ ∀ x ∈ P, x ∉ vis
  | k, u, vis, _, hu, hm => by
    have hbase : ∀ {P}, P = [o] → u = o →
        D.IsDirectedPathFromTo P u o ∧ ∀ x ∈ P, x ∉ vis := fun h1 h2 ↦
      h1 ▸ h2 ▸ ⟨⟨Digraph.isDirectedPath_singleton D u, rfl, rfl⟩, by simp [hu]⟩
    cases k with
    | zero =>
      simp only [enumPathsAux, beq_iff_eq] at hm; split_ifs at hm with huo
      · exact hbase (List.mem_singleton.mp hm) huo
      · simp at hm
    | succ k =>
      simp only [enumPathsAux, beq_iff_eq] at hm; split_ifs at hm with huo
      · exact hbase (List.mem_singleton.mp hm) huo
      · rw [List.mem_flatMap] at hm; obtain ⟨w, _, hw⟩ := hm; split_ifs at hw with hc
        · simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
            decide_eq_false_iff_not, bne_iff_ne, ← hadj] at hc
          obtain ⟨Q, hQ, rfl⟩ := List.mem_map.mp hw
          obtain ⟨hQp, hQd⟩ := enumPathsAux_sound hadj o k w (u :: vis) (by simp [hc.1.2, hc.2]) hQ
          rcases Q with _ | ⟨y, qs⟩; · exact absurd rfl hQp.1.1
          obtain rfl : y = w := Option.some.inj hQp.2.1
          exact ⟨⟨⟨by simp, List.nodup_cons.mpr ⟨fun h ↦ hQd u h List.mem_cons_self, hQp.1.2.1⟩,
            List.isChain_cons_cons.mpr ⟨hc.1.1, hQp.1.2.2⟩⟩, rfl, hQp.2.2⟩, fun x hx ↦
              (List.mem_cons.mp hx).elim (· ▸ hu) fun hxQ ↦ hQd x hxQ ∘ List.mem_cons_of_mem u⟩
        · simp at hw
private lemma enumPathsAux_complete {adj : Fin 12 → Fin 12 → Bool} {D : Digraph (Fin 12)}
    (hadj : ∀ a b, D.Adj a b ↔ adj a b = true) (o : Fin 12) : ∀ k u vis {P},
      D.IsDirectedPathFromTo P u o → (∀ x ∈ P, x ∉ vis) → P.length ≤ k + 1 →
      P ∈ enumPathsAux adj o k u vis
  | k, u, vis, P, hP, hdisj, hlen => by
    rcases P with _ | ⟨x, tail⟩; · exact absurd rfl hP.1.1
    obtain rfl : x = u := Option.some.inj hP.2.1; by_cases huo : x = o
    · subst o; rcases tail with _ | ⟨w, rest⟩
      · cases k <;> simp [enumPathsAux]
      · have hl : (x :: w :: rest).getLast (by simp) = x :=
          Option.some.inj ((List.getLast?_eq_some_getLast (by simp)).symm.trans hP.2.2)
        have hc := List.getLast_cons (l := w :: rest) (a := x) (by simp)
        exact absurd (hl.symm ▸ hc ▸ List.getLast_mem (by simp)) (List.nodup_cons.mp hP.1.2.1).1
    · rcases tail with _ | ⟨w, rest⟩; · exact absurd (Option.some.inj hP.2.2) huo
      rcases k with _ | k; · simp at hlen
      simp only [enumPathsAux, beq_iff_eq]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h huo]
      rw [List.mem_flatMap]; have hnd := List.nodup_cons.mp hP.1.2.1
      have hch := List.isChain_cons_cons.mp hP.1.2.2
      have hc : (adj x w && !vis.contains w && w != x) = true := by
        simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
          decide_eq_false_iff_not, bne_iff_ne, ← hadj]
        exact ⟨⟨hch.1, hdisj w (List.mem_cons_of_mem x List.mem_cons_self)⟩,
          fun hwx ↦ hnd.1 (hwx ▸ List.mem_cons_self)⟩
      refine ⟨w, List.mem_finRange w, ?_⟩; rw [hc]; simp only [↓reduceIte, List.mem_map]
      exact ⟨w :: rest, enumPathsAux_complete hadj o k w (x :: vis) ⟨⟨by simp, hnd.2, hch.2⟩,
        rfl, hP.2.2⟩ (fun z hz ↦ List.not_mem_cons_of_ne_of_not_mem (fun hzx ↦ hnd.1 (hzx ▸ hz))
          (hdisj z (List.mem_cons_of_mem x hz))) (by simpa using hlen), rfl⟩
private lemma isIOPath_iff_mem_enumPaths {adj : Fin 12 → Fin 12 → Bool} {D : Digraph (Fin 12)}
    (hadj : ∀ a b, D.Adj a b ↔ adj a b = true) {ι o : Fin 12} (hne : ι ≠ o) {P : List (Fin 12)} :
    IsIOPath D ι o P ↔ P ∈ enumPathsAux adj o 12 ι [] := by
  refine ⟨fun h ↦ enumPathsAux_complete hadj o 12 ι [] h.1 (by simp)
    (h.1.1.2.1.length_le_card.trans (by decide)), fun hm ↦ ?_⟩
  have hP := (enumPathsAux_sound hadj o 12 ι [] (by simp) hm).1; refine ⟨hP, ?_⟩
  rcases P with _ | ⟨_, _ | ⟨_, _⟩⟩
  · exact absurd rfl hP.1.1
  · exact absurd ((Option.some.inj hP.2.1).symm.trans (Option.some.inj hP.2.2)) hne
  · simp
private lemma isCore_of_mem_ioPath {V : Type*} {G : Digraph V} {ι o v : V} {P : List V}
    (hP : IsIOPath G ι o P) (hv : v ∈ P) : IsDownstream G ι v ∧ IsUpstream G o v := by
  by_contra h; exact isAppendageNode_of_not_isDownstream_or_not_isUpstream (not_and_or.mp h)
    ⟨P, hP, hv⟩
private lemma reflTransGen_of_walk {W : Type*} {G : Digraph W} :
    ∀ u L v, (u :: (L ++ [v])).IsChain G.Adj → ReflTransGen G.Adj u v
  | _, [], _, h => .single (List.isChain_cons_cons.mp h).1
  | _, w :: tl, v, h => .head (List.isChain_cons_cons.mp h).1
      (reflTransGen_of_walk w tl v (List.isChain_cons_cons.mp h).2)
private abbrev walk12 {G : Digraph (Fin 12)} (u : Fin 12) (L : List (Fin 12)) (v : Fin 12)
    (h : (u :: (L ++ [v])).IsChain G.Adj := by decide) : ReflTransGen G.Adj u v :=
  reflTransGen_of_walk u L v h
private lemma reflTransGen_induce_of_walk {W : Type*} {G : Digraph W} {S : Set W} :
    ∀ u (hu : u ∈ S) L v (hv : v ∈ S), (u :: (L ++ [v])).IsChain G.Adj → (∀ z ∈ L, z ∈ S) →
      ReflTransGen (G.induce S).Adj ⟨u, hu⟩ ⟨v, hv⟩
  | _, _, [], _, _, hch, _ => .single (Digraph.induce_adj.mpr (List.isChain_cons_cons.mp hch).1)
  | _, _, w :: tl, v, hv, hch, hm => .head (Digraph.induce_adj.mpr
      (List.isChain_cons_cons.mp hch).1) (reflTransGen_induce_of_walk w (hm w List.mem_cons_self)
        tl v hv (List.isChain_cons_cons.mp hch).2 fun z hz ↦ hm z (List.mem_cons_of_mem w hz))
private lemma rtg_fwd {G : Digraph (Fin 12)} {ι o : Fin 12} {A S : Finset (Fin 12)}
    (hA : ∀ x : appendageVertexSet G ι o, x.1 ∈ A)
    (hcl : ∀ a ∈ S, ∀ b ∈ A, G.Adj a b → b ∈ S) {u x : appendageVertexSet G ι o}
    (hu : u.1 ∈ S) (h : ReflTransGen (appendageSubnetwork G ι o).Adj u x) : x.1 ∈ S := by
  induction h with
  | refl => exact hu
  | tail _ hs ih => exact hcl _ ih _ (hA _) (Digraph.induce_adj.mp hs)
private lemma scc_sub_fwd {G : Digraph (Fin 12)} {ι o : Fin 12} (u : appendageVertexSet G ι o)
    {A S : Finset (Fin 12)} (hA : ∀ x : appendageVertexSet G ι o, x.1 ∈ A)
    (hcl : ∀ a ∈ S, ∀ b ∈ A, G.Adj a b → b ∈ S := by decide) (hu : u.1 ∈ S := by decide) :
    AppendageComponent.vertexSet ((appendageSubnetwork G ι o).toSCC u) ⊆
      (S : Set (Fin 12)) := fun _ ⟨_, hcar⟩ ↦
  rtg_fwd hA hcl hu (Digraph.toSCC_eq_iff.mp (Digraph.SCC.mem_carrier.mp hcar)).2
private lemma rtg_bwd {G : Digraph (Fin 12)} {ι o : Fin 12} {A S : Finset (Fin 12)}
    (hA : ∀ x : appendageVertexSet G ι o, x.1 ∈ A)
    (hcl : ∀ a ∈ A, ∀ b ∈ S, G.Adj a b → a ∈ S) {x u : appendageVertexSet G ι o}
    (hu : u.1 ∈ S) (h : ReflTransGen (appendageSubnetwork G ι o).Adj x u) : x.1 ∈ S := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact hu
  | head hs _ ih => exact hcl _ (hA _) _ ih (Digraph.induce_adj.mp hs)
private lemma scc_sub_bwd {G : Digraph (Fin 12)} {ι o : Fin 12} (u : appendageVertexSet G ι o)
    {A S : Finset (Fin 12)} (hA : ∀ x : appendageVertexSet G ι o, x.1 ∈ A)
    (hcl : ∀ a ∈ A, ∀ b ∈ S, G.Adj a b → a ∈ S := by decide) (hu : u.1 ∈ S := by decide) :
    AppendageComponent.vertexSet ((appendageSubnetwork G ι o).toSCC u) ⊆
      (S : Set (Fin 12)) := fun _ ⟨_, hcar⟩ ↦
  rtg_bwd hA hcl hu (Digraph.toSCC_eq_iff.mp (Digraph.SCC.mem_carrier.mp hcar)).1
private lemma scc_eq_singleton_of_sub {G : Digraph (Fin 12)} {ι o : Fin 12}
    {u : appendageVertexSet G ι o}
    (hsub : AppendageComponent.vertexSet ((appendageSubnetwork G ι o).toSCC u) ⊆
      (({u.1} : Finset (Fin 12)) : Set (Fin 12))) :
    AppendageComponent.vertexSet ((appendageSubnetwork G ι o).toSCC u) = {u.1} :=
  Set.Subset.antisymm (by simpa using hsub)
    (Set.singleton_subset_iff.mpr ⟨u.2, Digraph.SCC.mem_carrier_self _ _⟩)
private lemma det_siso_blockTriangular {R : Type*} [CommRing R] {D : Digraph (Fin 12)}
    {ι : Fin 12} (o : Fin 12) {J : Matrix (Fin 12) (Fin 12) R} (hComp : IsMatrixCompatible D J)
    (e : Fin 11 ≃ {v : Fin 12 // v ≠ ι}) (σ : Equiv.Perm (Fin 11)) {m : ℕ} (blk : Fin 11 → Fin m)
    (hz : ∀ a b, blk b < blk a → Equiv.swap ι o (e (σ b)).1 ≠ (e a).1 ∧
      ¬ D.Adj (Equiv.swap ι o (e (σ b)).1) (e a).1) :
    (Equiv.Perm.sign σ : R) * (sisoHomeostasisMatrix J ι o).det =
      ∏ b, ((((sisoHomeostasisMatrix J ι o).submatrix e e).submatrix id σ).toSquareBlock
        blk b).det := by
  have hBT : (((sisoHomeostasisMatrix J ι o).submatrix e e).submatrix id σ).BlockTriangular blk :=
    fun a b hab ↦ hComp _ _ (hz a b hab).1 (hz a b hab).2
  rw [← Matrix.BlockTriangular.det_fintype hBT, Matrix.det_permute' σ,
    Matrix.det_submatrix_equiv_self]
private lemma subblock_det_fin1 {R α : Type*} [CommRing R] [DecidableEq α]
    (M : Matrix (Fin 11) (Fin 11) R) (blk : Fin 11 → α) (b : α) (i₀ : Fin 11) (hi₀ : blk i₀ = b)
    (hc : Fintype.card {i : Fin 11 // blk i = b} = 1 := by decide) :
    (M.toSquareBlock blk b).det = M i₀ i₀ := by
  let e := equivOfInj (fun _ : Fin 1 ↦ (⟨i₀, hi₀⟩ : {i // blk i = b}))
    (injective_of_subsingleton _) (by simp [hc])
  rw [Matrix.toSquareBlock_def, ← Matrix.det_submatrix_equiv_self e, Matrix.det_fin_one]; rfl
private lemma subblock_det_fin2 {R α : Type*} [CommRing R] [DecidableEq α]
    (M : Matrix (Fin 11) (Fin 11) R) (blk : Fin 11 → α) (b : α) (i₀ i₁ : Fin 11) (h0 : blk i₀ = b)
    (h1 : blk i₁ = b) (hne : i₀ ≠ i₁ := by decide)
    (hc : Fintype.card {i : Fin 11 // blk i = b} = 2 := by decide) :
    (M.toSquareBlock blk b).det = M i₀ i₀ * M i₁ i₁ - M i₀ i₁ * M i₁ i₀ := by
  let emb : Fin 2 → {i : Fin 11 // blk i = b} := ![⟨i₀, h0⟩, ⟨i₁, h1⟩]
  let e := equivOfInj emb (fun a c hac ↦ by fin_cases a <;> fin_cases c <;> simp_all [emb])
    (by simp [hc])
  rw [Matrix.toSquareBlock_def, ← Matrix.det_submatrix_equiv_self e, Matrix.det_fin_two]; rfl
private lemma irreducible_formalJacobian_entry {D : Digraph (Fin 12)} {r c : Fin 12}
    (hrc : r = c ∨ D.Adj c r) : Irreducible (formalJacobian D r c) := by
  have h1 : ((formalJacobian D).submatrix (fun _ : Fin 1 ↦ r) (fun _ : Fin 1 ↦ c)).det =
      formalJacobian D r c := Matrix.det_fin_one _
  rw [← h1]; exact irreducible_det_submatrix_formalJacobian D (injective_of_subsingleton _)
    (injective_of_subsingleton _) (isFullyIndecomposable_fintype_iff.mpr
      ⟨inferInstance, fun _ _ ↦ hrc, fun h2 ↦ absurd h2 (by decide)⟩)
private lemma isCycle_pair {W : Type*} {H : Digraph W} (a b : W) (hne : a ≠ b := by decide)
    (hab : H.Adj a b := by exact Digraph.induce_adj.mpr (by decide))
    (hba : H.Adj b a := by exact Digraph.induce_adj.mpr (by decide)) : H.IsDirectedCycle [a, b] :=
  Digraph.isDirectedCycle_iff.mpr ⟨by simp, by simpa using hne,
    List.isChain_cons_cons.mpr ⟨hab, List.isChain_singleton _⟩, hba⟩
private lemma cycle_has_in_and_out {W : Type*} {H : Digraph W} {C : List W}
    (hC : H.IsDirectedCycle C) {x : W} (hx : x ∈ C) :
    (∃ u ∈ C, H.Adj u x) ∧ (∃ v ∈ C, H.Adj x v) := by
  obtain ⟨hne, _, hchain, hlast⟩ := Digraph.isDirectedCycle_iff.mp hC
  obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hx; refine ⟨?_, ?_⟩
  · by_cases h0 : idx = 0
    · subst idx; exact ⟨C.getLast hne, List.getLast_mem hne,
        ((List.head_eq_getElem_zero hne).trans hget) ▸ hlast⟩
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
      exact ⟨C[k], List.getElem_mem _, hget ▸ List.isChain_iff_getElem.mp hchain k (by omega)⟩
  · by_cases hlt : idx + 1 < C.length
    · exact ⟨C[idx + 1], List.getElem_mem _, hget ▸ List.isChain_iff_getElem.mp hchain idx hlt⟩
    · have hgl := (List.getLast_eq_getElem hne).trans
        (by simpa [show idx = C.length - 1 by omega] using hget)
      exact ⟨C.head hne, List.head_mem hne, hgl ▸ hlast⟩
private lemma chain_all_of_head {α : Type*} {R : α → α → Prop} {Q : α → Prop} :
    ∀ {L : List α} (hL : L ≠ []), L.IsChain R → (∀ a ∈ L, ∀ b ∈ L, R a b → Q a → Q b) →
      Q (L.head hL) → ∀ z ∈ L, Q z
  | [], hL, _, _, _, _, _ => absurd rfl hL
  | [_], _, _, _, ha, _, hz => (List.mem_singleton.mp hz) ▸ ha
  | a :: b :: tl, _, hch, hstep, ha, z, hz => (List.mem_cons.mp hz).elim (· ▸ ha)
      (chain_all_of_head (List.cons_ne_nil b tl) (List.isChain_cons_cons.mp hch).2
        (fun p hp q hq ↦ hstep p (List.mem_cons_of_mem a hp) q (List.mem_cons_of_mem a hq))
        (hstep a List.mem_cons_self b (List.mem_cons_of_mem a List.mem_cons_self)
          (List.isChain_cons_cons.mp hch).1 ha) z)
private lemma chain_last_of_mem {α : Type*} {R : α → α → Prop} {Q : α → Prop} :
    ∀ {L : List α} (hL : L ≠ []), L.IsChain R → (∀ a ∈ L, ∀ b ∈ L, R a b → Q a → Q b) →
      ∀ {x : α}, x ∈ L → Q x → Q (L.getLast hL)
  | [], hL, _, _, _, _, _ => absurd rfl hL
  | [_], _, _, _, _, hx, hQ => (List.mem_singleton.mp hx) ▸ hQ
  | a :: b :: tl, _, hch, hstep, _, hx, hQ =>
    let hs := fun p hp q hq ↦ hstep p (List.mem_cons_of_mem a hp) q (List.mem_cons_of_mem a hq)
    (List.mem_cons.mp hx).elim (fun h ↦ chain_all_of_head (List.cons_ne_nil b tl)
      (List.isChain_cons_cons.mp hch).2 hs (hstep a List.mem_cons_self b
        (List.mem_cons_of_mem a List.mem_cons_self) (List.isChain_cons_cons.mp hch).1 (h ▸ hQ)) _
      (List.getLast_mem _)) (chain_last_of_mem (List.cons_ne_nil b tl)
        (List.isChain_cons_cons.mp hch).2 hs · hQ)
private lemma cycle_closed_prop {W : Type*} {G : Digraph W} {Q : W → Prop} {C : List W}
    (hC : G.IsDirectedCycle C) (hstep : ∀ p ∈ C, ∀ q ∈ C, G.Adj p q → Q p → Q q)
    {x : W} (hxC : x ∈ C) (hxQ : Q x) : ∀ y ∈ C, Q y := by
  obtain ⟨hne, _, hchain, hlast⟩ := Digraph.isDirectedCycle_iff.mp hC
  exact chain_all_of_head hne hchain hstep (hstep _ (List.getLast_mem hne) _ (List.head_mem hne)
    hlast (chain_last_of_mem hne hchain hstep hxC hxQ))
end PrivateHelpers

/-! ### Section 1: The 12-Node Workflow Benchmark Network (Paper Section 3) -/
section Benchmark12
/-- Decidable edge table for the 25 directed edges of the 12-node benchmark network (`Fig. 2`). -/
@[expose] def benchmark12AdjBool (u v : Fin 12) : Bool := match u.val, v.val with
  | 0, 1 | 1, 2 | 1, 3 | 1, 7 | 2, 3 | 3, 1 | 3, 4 | 4, 5 | 4, 6 | 4, 9 | 5, 2 | 5, 11 | 6, 4
  | 6, 10 | 6, 11 | 7, 0 | 7, 1 | 8, 3 | 8, 4 | 8, 7 | 8, 9 | 9, 8 | 10, 6 | 10, 9 | 11, 10 => true
  | _, _ => false
/-- The 12-node benchmark input-output digraph on `Fin 12` with input `0` and output `11`. -/
@[expose] def benchmark12Digraph : Digraph (Fin 12) := ⟨fun u v ↦ benchmark12AdjBool u v = true⟩
private abbrev B12 : Digraph (Fin 12) := benchmark12Digraph
instance instDecidableRelBenchmark12Adj : DecidableRel benchmark12Digraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (benchmark12AdjBool u v = true))
@[simp] theorem benchmark12Digraph_adj (u v : Fin 12) :
    benchmark12Digraph.Adj u v ↔ benchmark12AdjBool u v = true := .rfl
/-- The 4 `ιo`-simple paths from `0` to `11` in `benchmark12Digraph` (`Fig. 4`, top). -/
@[expose] def benchmark12IOPaths : List (List (Fin 12)) :=
  [[0, 1, 2, 3, 4, 5, 11], [0, 1, 2, 3, 4, 6, 11], [0, 1, 3, 4, 5, 11], [0, 1, 3, 4, 6, 11]]
/-- Exhaustive characterization of `IsIOPath benchmark12Digraph 0 11` (`Fig. 4`, Section 3.2). -/
theorem isIOPath_benchmark12Digraph_iff {P : List (Fin 12)} :
    IsIOPath benchmark12Digraph 0 11 P ↔ P ∈ benchmark12IOPaths :=
  (isIOPath_iff_mem_enumPaths benchmark12Digraph_adj (by decide)).trans
    (Iff.of_eq (congrArg (P ∈ ·) (by decide)))
/-- Output `11` is downstream of input `0` in `benchmark12Digraph`. -/
theorem isDownstream_benchmark12Digraph : IsDownstream benchmark12Digraph 0 11 :=
  walk12 0 [1, 3, 4, 5] 11
/-- Simple nodes of `(benchmark12Digraph, 0, 11)`: `{0, 1, 2, 3, 4, 5, 6, 11}`. -/
theorem isSimpleNode_benchmark12Digraph_iff {v : Fin 12} :
    IsSimpleNode benchmark12Digraph 0 11 v ↔ v ∈ ({0, 1, 2, 3, 4, 5, 6, 11} : Finset (Fin 12)) := by
  simp only [isSimpleNode_iff, isIOPath_benchmark12Digraph_iff]; fin_cases v <;> decide
/-- Super-simple nodes of `benchmark12Digraph`: `{0, 1, 3, 4, 11}`. -/
theorem isSuperSimpleNode_benchmark12Digraph_iff {v : Fin 12} :
    IsSuperSimpleNode benchmark12Digraph 0 11 v ↔ v ∈ ({0, 1, 3, 4, 11} : Finset (Fin 12)) := by
  simp only [isSuperSimpleNode_iff, isSimpleNode_benchmark12Digraph_iff,
    isIOPath_benchmark12Digraph_iff]; fin_cases v <;> decide
/-- Appendage nodes of `benchmark12Digraph`: `{7, 8, 9, 10}`. -/
theorem isAppendageNode_benchmark12Digraph_iff {v : Fin 12} :
    IsAppendageNode benchmark12Digraph 0 11 v ↔ v ∈ ({7, 8, 9, 10} : Finset (Fin 12)) := by
  rw [isAppendageNode_iff, isSimpleNode_benchmark12Digraph_iff]; fin_cases v <;> decide
/-- `benchmark12Digraph` is its own SISO core network (`Fig. 3`, Section 3.1). -/
theorem isCoreSISO_benchmark12Digraph : IsCoreSISO benchmark12Digraph 0 11 := by
  rw [isCoreSISO_iff]; intro v; by_cases hv : v ∈ ({0, 1, 2, 3, 4, 5, 6, 11} : Finset (Fin 12))
  · obtain ⟨P, hP, hvP⟩ := isSimpleNode_benchmark12Digraph_iff.mpr hv
    exact isCore_of_mem_ioPath hP hvP
  · fin_cases v <;> simp at hv; exacts [⟨walk12 0 [1] 7, walk12 7 [0, 1, 3, 4, 5] 11⟩,
      ⟨walk12 0 [1, 3, 4, 9] 8, walk12 8 [3, 4, 5] 11⟩,
      ⟨walk12 0 [1, 3, 4] 9, walk12 9 [8, 3, 4, 5] 11⟩,
      ⟨walk12 0 [1, 3, 4, 6] 10, walk12 10 [6] 11⟩]
/-- `benchmark12Digraph` has `5` super-simple nodes, so `superSimpleOrderCount = 4`. -/
theorem superSimpleOrderCount_benchmark12Digraph :
    superSimpleOrderCount benchmark12Digraph 0 11 = 4 := by
  classical rw [superSimpleOrderCount_def, Nat.card_eq_fintype_card, Fintype.card_of_subtype
    ({0, 1, 3, 4, 11} : Finset (Fin 12)) fun _ ↦ isSuperSimpleNode_benchmark12Digraph_iff.symm]
  decide
/-- Downstream order on super-simple nodes of `benchmark12Digraph`: `0 < 1 < 3 < 4 < 11`. -/
theorem superSimpleSeq_benchmark12Digraph
    (i : Fin (superSimpleOrderCount benchmark12Digraph 0 11 + 1)) :
    superSimpleSeq benchmark12Digraph 0 11 i = (![0, 1, 3, 4, 11] : Fin 5 → Fin 12)
      (i.cast (by rw [superSimpleOrderCount_benchmark12Digraph])) := by
  have hne : (0 : Fin 12) ≠ 11 := by decide
  have hc : superSimpleOrderCount B12 0 11 + 1 = 5 :=
    congrArg (· + 1) superSimpleOrderCount_benchmark12Digraph
  let f : Fin 5 → Fin 12 := fun k ↦ superSimpleSeq B12 0 11 (k.cast hc.symm)
  have hP0 := isIOPath_benchmark12Digraph_iff.mpr
    (by decide : ([0, 1, 3, 4, 5, 11] : List (Fin 12)) ∈ benchmark12IOPaths)
  have hidx : ∀ u v : Fin 12, u ∈ ({0, 1, 3, 4, 11} : Finset _) →
      v ∈ ({0, 1, 3, 4, 11} : Finset _) → v < u →
      ([0, 1, 3, 4, 5, 11] : List _).idxOf v < ([0, 1, 3, 4, 5, 11] : List _).idxOf u := by decide
  have hf_lt {a b : Fin 5} (hab : a < b) : (f a).1 < (f b).1 := by
    have huv : superSimplePrecedes B12 0 11 (f a) (f b) := (superSimplePrecedes_superSimpleSeq_iff
      (i := a.cast hc.symm) (j := b.cast hc.symm) hne isDownstream_benchmark12Digraph).mpr hab
    rcases lt_trichotomy (f a) (f b) with hlt | heq | hgt; · exact hlt
    · rw [heq] at huv; exact absurd huv superSimplePrecedes_irrefl
    · refine absurd (superSimplePrecedes_iff_idxOf.mpr ⟨huv.2.1, huv.1, _, hP0, hidx _ _ ?_ ?_ hgt⟩)
        (superSimplePrecedes_asymm huv)
      exacts [isSuperSimpleNode_benchmark12Digraph_iff.mp huv.1,
        isSuperSimpleNode_benchmark12Digraph_iff.mp huv.2.1]
  have hmem (k : Fin 5) : (f k).1 = 0 ∨ (f k).1 = 1 ∨ (f k).1 = 3 ∨ (f k).1 = 4 ∨ (f k).1 = 11 := by
    have hv := isSuperSimpleNode_benchmark12Digraph_iff.mp ((mem_range_superSimpleSeq_iff hne
      isDownstream_benchmark12Digraph).mp ⟨k.cast hc.symm, rfl⟩)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with h | h | h | h | h <;> simp [f, h]
  have := hmem 0; have := hmem 1; have := hmem 2; have := hmem 3; have := hmem 4
  have : (f 0).1 < (f 1).1 ∧ (f 1).1 < (f 2).1 ∧ (f 2).1 < (f 3).1 ∧ (f 3).1 < (f 4).1 :=
    ⟨hf_lt (by decide), hf_lt (by decide), hf_lt (by decide), hf_lt (by decide)⟩
  have h5 : ∀ m : Fin 5, f m = (![0, 1, 3, 4, 11] : Fin 5 → Fin 12) m := fun m ↦ by
    fin_cases m <;> (ext; dsimp; omega)
  exact h5 (i.cast hc)
private abbrev mkBenchAV (x : Fin 12) (hx : x ∈ ({7, 8, 9, 10} : Finset (Fin 12)) := by decide) :
    appendageVertexSet B12 0 11 :=
  ⟨x, mem_appendageVertexSet_iff.mpr (isAppendageNode_benchmark12Digraph_iff.mpr hx)⟩
/-- Appendage component `{7}` of `benchmark12Digraph`. -/
def benchComp7 : AppendageComponent benchmark12Digraph 0 11 :=
  (appendageSubnetwork B12 0 11).toSCC (mkBenchAV 7)
/-- Appendage component `{8, 9}` of `benchmark12Digraph`. -/
def benchComp89 : AppendageComponent benchmark12Digraph 0 11 :=
  (appendageSubnetwork B12 0 11).toSCC (mkBenchAV 8)
/-- Appendage component `{10}` of `benchmark12Digraph`. -/
def benchComp10 : AppendageComponent benchmark12Digraph 0 11 :=
  (appendageSubnetwork B12 0 11).toSCC (mkBenchAV 10)
/-- Exact vertex-set decomposition of the 3 appendage path components `{7}`, `{8, 9}`, `{10}`. -/
theorem appendageComponents_benchmark12Digraph :
    benchComp7.vertexSet = {7} ∧ benchComp89.vertexSet = {8, 9} ∧ benchComp10.vertexSet = {10} ∧
      ∀ K : AppendageComponent benchmark12Digraph 0 11,
        K = benchComp7 ∨ K = benchComp89 ∨ K = benchComp10 := by
  have hA (x : appendageVertexSet B12 0 11) : x.1 ∈ ({7, 8, 9, 10} : Finset (Fin 12)) :=
    isAppendageNode_benchmark12Digraph_iff.mp (mem_appendageVertexSet_iff.mp x.2)
  have h89_eq : (appendageSubnetwork B12 0 11).toSCC (mkBenchAV 9) = benchComp89 :=
    Digraph.toSCC_eq_iff.mpr
      ⟨.single (Digraph.induce_adj.mpr (by decide)), .single (Digraph.induce_adj.mpr (by decide))⟩
  have hs89a := scc_sub_fwd (mkBenchAV 8) hA (S := {7, 8, 9})
  have hs89b := scc_sub_bwd (mkBenchAV 8) hA (S := {8, 9, 10})
  refine ⟨scc_eq_singleton_of_sub (scc_sub_fwd (mkBenchAV 7) hA (S := {7})),
    Set.Subset.antisymm (fun x hx ↦ ?_) (Set.pair_subset ⟨_, Digraph.SCC.mem_carrier_self _ _⟩
      ⟨(mkBenchAV 9).2, h89_eq ▸ Digraph.SCC.mem_carrier_self _ _⟩),
    scc_eq_singleton_of_sub (scc_sub_bwd (mkBenchAV 10) hA (S := {10})), fun K ↦ ?_⟩
  · have ha := hs89a hx; have hb := hs89b hx; fin_cases x <;> simp at ha hb ⊢
  · obtain ⟨⟨w, hw⟩, rfl⟩ := (appendageSubnetwork B12 0 11).toSCC_surjective K
    have hwA := hA ⟨w, hw⟩; fin_cases w <;> simp at hwA
    exacts [.inl rfl, .inr (.inl rfl), .inr (.inl h89_eq), .inr (.inr rfl)]
/-- No-cycle classification on `benchmark12Digraph` (Section 3.3). -/
theorem noCycleClassification_benchmark12Digraph :
    SatisfiesNoCycleCondition benchmark12Digraph 0 11 benchComp7 ∧
      SatisfiesNoCycleCondition benchmark12Digraph 0 11 benchComp89 ∧
      ¬ SatisfiesNoCycleCondition benchmark12Digraph 0 11 benchComp10 := by
  obtain ⟨hV7, hV89, hV10, _⟩ := appendageComponents_benchmark12Digraph
  have hsuper {P} (hP : IsIOPath B12 0 11 P) (s : Fin 12) (hs : s ∈ ({0, 1, 3, 4} : Finset _)) :
      s ∈ P := (isSuperSimpleNode_benchmark12Digraph_iff.mpr (by fin_cases s <;> simp_all)).2 _ hP
  have h7_out : ∀ u, B12.Adj 7 u → u ∈ ({0, 1, 3, 4} : Finset (Fin 12)) := by decide
  have h89_out : ∀ p q : Fin 12, p ∈ ({8, 9} : Finset (Fin 12)) → q ≠ 7 → B12.Adj p q →
      q ∈ ({0, 1, 3, 4} : Finset (Fin 12)) ∨ q ∈ ({8, 9} : Finset (Fin 12)) := by decide
  refine ⟨fun P hP C hC ⟨x, hxC, hx7⟩ _ ↦ ?_, fun P hP C hC ⟨x, hxC, hx89⟩ ⟨y, hyC, hy_not⟩ ↦ ?_,
    fun hsat10 ↦ ?_⟩
  · obtain ⟨_, v, _, hv⟩ := cycle_has_in_and_out hC hxC
    exact v.2 (hsuper hP v.1 (h7_out v.1 ((by simpa [hV7] using hx7 : x.1 = 7) ▸
      Digraph.induce_adj.mp hv)))
  · rw [hV89] at hx89 hy_not
    refine hy_not (cycle_closed_prop (Q := fun z : {v // v ∉ P} ↦ z.1 ∈ ({8, 9} : Set (Fin 12)))
      hC (fun p _ q hqC hpq hp89 ↦ ?_) hxC hx89 y hyC)
    have hq7 : q.1 ≠ 7 := fun hq7 ↦ by
      obtain ⟨_, v, _, hv⟩ := cycle_has_in_and_out hC hqC
      exact v.2 (hsuper hP v.1 (h7_out v.1 (hq7 ▸ Digraph.induce_adj.mp hv)))
    rcases h89_out p.1 q.1 (by simpa using hp89) hq7 (Digraph.induce_adj.mp hpq) with hqP | hq89
    · exact absurd (hsuper hP q.1 hqP) q.2
    · simpa using hq89
  · exact hsat10 [0, 1, 3, 4, 5, 11] (isIOPath_benchmark12Digraph_iff.mpr (by decide))
      [⟨6, by decide⟩, ⟨10, by decide⟩] (isCycle_pair _ _)
      ⟨⟨10, by decide⟩, by simp, hV10 ▸ Set.mem_singleton 10⟩
      ⟨⟨6, by decide⟩, by simp, by rw [hV10]; decide⟩
/-- The 4 super-simple structural subnetworks of `benchmark12Digraph` (Section 3.4). -/
theorem superSimpleStructuralVertexSets_benchmark12Digraph :
    let hcnt := superSimpleOrderCount_benchmark12Digraph
    superSimpleStructuralVertexSet benchmark12Digraph 0 11 ⟨0, by omega⟩ = {0, 1} ∧
      superSimpleStructuralVertexSet benchmark12Digraph 0 11 ⟨1, by omega⟩ = {1, 2, 3} ∧
      superSimpleStructuralVertexSet benchmark12Digraph 0 11 ⟨2, by omega⟩ = {3, 4} ∧
      superSimpleStructuralVertexSet benchmark12Digraph 0 11 ⟨3, by omega⟩ = {4, 5, 6, 10, 11} := by
  have hne : (0 : Fin 12) ≠ 11 := by decide
  obtain ⟨_, _, hV10, hKall⟩ := appendageComponents_benchmark12Digraph
  obtain ⟨hs7, hs89, hns10⟩ := noCycleClassification_benchmark12Digraph
  let j1 : Fin (superSimpleOrderCount B12 0 11) :=
    ⟨1, by rw [superSimpleOrderCount_benchmark12Digraph]; omega⟩
  let j3 : Fin (superSimpleOrderCount B12 0 11) :=
    ⟨3, by rw [superSimpleOrderCount_benchmark12Digraph]; omega⟩
  have hP2 := isIOPath_benchmark12Digraph_iff.mpr
    (by decide : ([0, 1, 2, 3, 4, 5, 11] : List (Fin 12)) ∈ benchmark12IOPaths)
  have hP6 := isIOPath_benchmark12Digraph_iff.mpr
    (by decide : ([0, 1, 3, 4, 6, 11] : List (Fin 12)) ∈ benchmark12IOPaths)
  have mI {v j P} (hP : IsIOPath B12 0 11 P) (L R) (hE : P = L ++ superSimpleSeq B12 0 11
      j.castSucc :: ([v] ++ superSimpleSeq B12 0 11 j.succ :: R) := by
        rw [superSimpleSeq_benchmark12Digraph, superSimpleSeq_benchmark12Digraph]; decide) :
      v ∈ simpleInterval B12 0 11 j :=
    mem_simpleInterval_of_isIOPath_between hne isDownstream_benchmark12Digraph j hP hE (by simp)
  have h2_mem := mI (v := 2) (j := j1) hP2 [0] [4, 5, 11]
  have h5_mem := mI (v := 5) (j := j3) hP2 [0, 1, 2, 3] []
  have h6_mem := mI (v := 6) (j := j3) hP6 [0, 1, 3] []
  have hdisj := pairwise_disjoint_simpleInterval hne isDownstream_benchmark12Digraph
  have hI_eq {v k} (hvk : v ∈ simpleInterval B12 0 11 k) (j) :
      v ∈ simpleInterval B12 0 11 j ↔ j.1 = k.1 :=
    ⟨fun h ↦ congrArg Fin.val (by_contra fun hne ↦ Set.disjoint_left.mp (hdisj hne) h hvk),
      fun h ↦ (Fin.ext h : j = k) ▸ hvk⟩
  have hint (j : Fin (superSimpleOrderCount B12 0 11)) (v : Fin 12) :
      v ∈ simpleInterval B12 0 11 j ↔ (j.1 = 1 ∧ v = 2) ∨ (j.1 = 3 ∧ (v = 5 ∨ v = 6)) := by
    by_cases hv : v = 2 ∨ v = 5 ∨ v = 6
    · rcases hv with rfl | rfl | rfl <;> simp [hI_eq h2_mem, hI_eq h5_mem, hI_eq h6_mem, j1, j3]
    · refine iff_of_false (fun h ↦ hv ?_) (by rintro (⟨_, rfl⟩ | ⟨_, rfl | rfl⟩) <;> simp at hv)
      have hS := isSimpleNode_benchmark12Digraph_iff.mp (isSimpleNode_of_mem_simpleInterval h)
      have hNS := mt isSuperSimpleNode_benchmark12Digraph_iff.mpr
        (not_isSuperSimpleNode_of_mem_simpleInterval h); revert hS hNS; fin_cases v <;> decide
  have hatt10 : attachedStructuralIdx B12 0 11 benchComp10 = some j3 := by
    rw [attachedStructuralIdx_eq_some_iff hne isDownstream_benchmark12Digraph]
    let w6 : {x : Fin 12 // ¬ IsSuperSimpleNode B12 0 11 x} :=
      ⟨6, by rw [isSuperSimpleNode_benchmark12Digraph_iff]; decide⟩
    let w10 : {x : Fin 12 // ¬ IsSuperSimpleNode B12 0 11 x} :=
      ⟨10, by rw [isSuperSimpleNode_benchmark12Digraph_iff]; decide⟩
    exact ⟨hns10, [w6, w10], isCycle_pair w6 w10, ⟨w10, by simp, hV10 ▸ Set.mem_singleton 10⟩,
      ⟨w6, by simp, h6_mem⟩⟩
  have hmem (j : Fin (superSimpleOrderCount B12 0 11)) (v : Fin 12) :
      v ∈ superSimpleStructuralVertexSet B12 0 11 j ↔ v = superSimpleSeq B12 0 11 j.castSucc ∨
        v = superSimpleSeq B12 0 11 j.succ ∨ (j.1 = 1 ∧ v = 2) ∨
        (j.1 = 3 ∧ (v = 5 ∨ v = 6)) ∨ (j.1 = 3 ∧ v = 10) := by
    rw [mem_superSimpleStructuralVertexSet_iff, hint, or_assoc]
    refine or_congr_right (or_congr_right (or_congr_right (or_congr_right ⟨?_, ?_⟩)))
    · rintro ⟨K, hKatt, hvK⟩; rcases hKall K with rfl | rfl | rfl
      · simp [attachedStructuralIdx_eq_none_of_satisfies hs7] at hKatt
      · simp [attachedStructuralIdx_eq_none_of_satisfies hs89] at hKatt
      · rw [hatt10] at hKatt; rw [hV10] at hvK
        exact ⟨congrArg Fin.val (Option.some.inj hKatt).symm, hvK⟩
    · exact fun ⟨hj, hv⟩ ↦ ⟨benchComp10, (Fin.ext hj.symm : j3 = j) ▸ hatt10, hv ▸ hV10 ▸ rfl⟩
  refine ⟨?_, ?_, ?_, ?_⟩ <;> { ext v; rw [hmem, superSimpleSeq_benchmark12Digraph,
    superSimpleSeq_benchmark12Digraph]; fin_cases v <;> decide }
/-- The `4 × 4` homeostasis block for `L'(4, 11)` on rows `[5, 6, 10, 11]`, cols `[4, 5, 6, 10]`. -/
@[expose] def benchmark12Block4 {R : Type*} (J : Matrix (Fin 12) (Fin 12) R) :
    Matrix (Fin 4) (Fin 4) R := J.submatrix ![5, 6, 10, 11] ![4, 5, 6, 10]
/-- **Exact 6-block determinant factorization on `benchmark12Digraph`** (Section 3.4). -/
theorem det_sisoHomeostasisMatrix_benchmark12 {R : Type*} [CommRing R]
    {J : Matrix (Fin 12) (Fin 12) R} (hComp : IsMatrixCompatible benchmark12Digraph J) :
    (sisoHomeostasisMatrix J 0 11).det = -(J 7 7 * (J 8 8 * J 9 9 - J 8 9 * J 9 8) * J 1 0 *
      (J 2 1 * J 3 2 - J 2 2 * J 3 1) * J 4 3 * (benchmark12Block4 J).det) := by
  let e := equivOfInj (![neSub 1, neSub 7, neSub 2, neSub 3, neSub 4, neSub 8, neSub 9, neSub 5,
    neSub 6, neSub 10, neSub 11] : Fin 11 → {v : Fin 12 // v ≠ 0})
  let σ : Equiv.Perm (Fin 11) := ⟨![10, 1, 0, 2, 3, 5, 6, 4, 7, 8, 9],
    ![2, 1, 3, 4, 7, 5, 6, 8, 9, 10, 0], by decide, by decide⟩
  let blk : Fin 11 → Fin 6 := ![0, 1, 2, 2, 3, 4, 4, 5, 5, 5, 5]
  have hdet := det_siso_blockTriangular 11 hComp e σ blk (by decide)
  have hsign : Equiv.Perm.sign σ = -1 := by decide
  let M := ((sisoHomeostasisMatrix J 0 11).submatrix e e).submatrix id σ
  have hb5 : (M.toSquareBlock blk 5).det = (benchmark12Block4 J).det := by
    let eq5 := equivOfInj (![⟨7, rfl⟩, ⟨8, rfl⟩, ⟨9, rfl⟩, ⟨10, rfl⟩] : Fin 4 → {i // blk i = 5})
    rw [Matrix.toSquareBlock_def, ← Matrix.det_submatrix_equiv_self eq5]; congr 1
    ext a b; fin_cases a <;> fin_cases b <;> rfl
  rw [hsign, Fin.prod_univ_six, subblock_det_fin1 M blk 0 0 rfl, subblock_det_fin1 M blk 1 1 rfl,
    subblock_det_fin2 M blk 2 2 3 rfl rfl, subblock_det_fin1 M blk 3 4 rfl,
    subblock_det_fin2 M blk 4 5 6 rfl rfl, hb5] at hdet
  simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] at hdet
  change -(sisoHomeostasisMatrix J 0 11).det = J 1 0 * J 7 7 * (J 2 1 * J 3 2 - J 2 2 * J 3 1) *
    J 4 3 * (J 8 8 * J 9 9 - J 8 9 * J 9 8) * (benchmark12Block4 J).det at hdet
  rw [← neg_eq_iff_eq_neg, hdet]; ring
/-- Multivariate polynomial irreducibility of all 6 formal blocks of `benchmark12Digraph`. -/
theorem irreducible_formalBlocks_benchmark12 : let JF := formalJacobian benchmark12Digraph
    Irreducible (JF 7 7) ∧ Irreducible ((JF.submatrix ![8, 9] ![8, 9]).det) ∧
      Irreducible (JF 1 0) ∧ Irreducible ((JF.submatrix ![2, 3] ![1, 2]).det) ∧
      Irreducible (JF 4 3) ∧ Irreducible ((benchmark12Block4 JF).det) :=
  ⟨irreducible_formalJacobian_entry (.inl rfl),
    irreducible_det_submatrix_formalJacobian B12 (by decide) (by decide)
      (isFullyIndecomposable_top_fin2.mono fun i j _ ↦ by fin_cases i <;> fin_cases j <;> decide),
    irreducible_formalJacobian_entry (.inr (by decide)),
    irreducible_det_submatrix_formalJacobian B12 (by decide) (by decide)
      (isFullyIndecomposable_top_fin2.mono fun i j _ ↦ by fin_cases i <;> fin_cases j <;> decide),
    irreducible_formalJacobian_entry (.inr (by decide)),
    irreducible_det_submatrix_formalJacobian B12 (by decide) (by decide)
      (isFullyIndecomposable_fintype_iff.mpr ⟨inferInstance, fun h1 ↦ absurd h1 (by decide), by
        simp only [Finset.nonempty_iff_ne_empty]; decide⟩)⟩
end Benchmark12

/-! ### Section 2: Intracellular Cholesterol Network (Subsection 4.1 & Appendix A) -/
section CholesterolNetwork
/-- HMGCR mRNA (`m_h`, node 1 in Table 2). -/ abbrev chol_mh : Fin 12 := 0
/-- LDLR mRNA (`m_r`, node 2). -/ abbrev chol_mr : Fin 12 := 1
/-- HMGCR enzyme (`h`, node 3). -/ abbrev chol_h : Fin 12 := 2
/-- Free LDL (`l_E`, node 4). -/ abbrev chol_lE : Fin 12 := 3
/-- Receptor-bound LDL (`l_RB`, node 5). -/ abbrev chol_lRB : Fin 12 := 4
/-- Internalised LDL (`l_I`, node 6). -/ abbrev chol_lI : Fin 12 := 5
/-- Free VLDL (`v_E`, node 7, designated input). -/ abbrev chol_vE : Fin 12 := 6
/-- Receptor-bound VLDL (`v_RB`, node 8). -/ abbrev chol_vRB : Fin 12 := 7
/-- Internalised VLDL (`v_I`, node 9). -/ abbrev chol_vI : Fin 12 := 8
/-- Free unbound receptors (`r_f`, node 10). -/ abbrev chol_rf : Fin 12 := 9
/-- Internalised receptors (`r_I`, node 11). -/ abbrev chol_rI : Fin 12 := 10
/-- Intracellular cholesterol (`c`, node 12, designated output). -/ abbrev chol_c : Fin 12 := 11
/-- Decidable edge table for the 26 directed edges of `\label{eq:cholesterol}` (`Fig. 8`). -/
@[expose] def cholesterolAdjBool (u v : Fin 12) : Bool := match u.val, v.val with
  | 11, 0 | 11, 1 | 0, 2 | 4, 3 | 6, 3 | 9, 3 | 3, 4 | 9, 4 | 4, 5 | 7, 6 | 9, 6 | 6, 7 | 9, 7
  | 7, 8 | 3, 9 | 4, 9 | 6, 9 | 7, 9 | 10, 9 | 1, 10 | 4, 10 | 7, 10 | 9, 10 | 2, 11 | 5, 11
  | 8, 11 => true | _, _ => false
/-- The 12-node cholesterol digraph on `Fin 12` with input `chol_vE` and output `chol_c`. -/
@[expose] def cholesterolDigraph : Digraph (Fin 12) := ⟨fun u v ↦ cholesterolAdjBool u v = true⟩
private abbrev C12 : Digraph (Fin 12) := cholesterolDigraph
instance instDecidableRelCholesterolAdj : DecidableRel cholesterolDigraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (cholesterolAdjBool u v = true))
@[simp] theorem cholesterolDigraph_adj (u v : Fin 12) :
    cholesterolDigraph.Adj u v ↔ cholesterolAdjBool u v = true := .rfl
/-- Component rate functions specifying an ODE system `\label{eq:cholesterol}`. -/
structure CholesterolKineticRates where
  /-- Rate `f₁(x_mh, x_c)`. -/ f_mh : ℝ → ℝ → ℝ
  /-- Rate `f₂(x_mr, x_c)`. -/ f_mr : ℝ → ℝ → ℝ
  /-- Rate `f₃(x_mh, x_h)`. -/ f_h : ℝ → ℝ → ℝ
  /-- Rate `f₄(x_lE, x_lRB, x_vE, x_rf)`. -/ f_lE : ℝ → ℝ → ℝ → ℝ → ℝ
  /-- Rate `f₅(x_lE, x_lRB, x_rf)`. -/ f_lRB : ℝ → ℝ → ℝ → ℝ
  /-- Rate `f₆(x_lRB, x_lI)`. -/ f_lI : ℝ → ℝ → ℝ
  /-- Input-coupled rate `f₇(x_vE, x_vRB, x_rf, I)`. -/ f_vE : ℝ → ℝ → ℝ → ℝ → ℝ
  /-- Rate `f₈(x_vE, x_vRB, x_rf)`. -/ f_vRB : ℝ → ℝ → ℝ → ℝ
  /-- Rate `f₉(x_vRB, x_vI)`. -/ f_vI : ℝ → ℝ → ℝ
  /-- Rate `f₁₀(x_lE, x_lRB, x_vE, x_vRB, x_rf, x_rI)`. -/ f_rf : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ
  /-- Rate `f₁₁(x_mr, x_lRB, x_vRB, x_rf, x_rI)`. -/ f_rI : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ
  /-- Rate `f₁₂(x_h, x_lI, x_vI, x_c)`. -/ f_c : ℝ → ℝ → ℝ → ℝ → ℝ
private def cholesterolODEVec (K : CholesterolKineticRates) (x : Fin 12 → ℝ) (I : ℝ)
    (i : Fin 12) : ℝ := match i.val with
  | 0 => K.f_mh (x 0) (x 11) | 1 => K.f_mr (x 1) (x 11) | 2 => K.f_h (x 0) (x 2)
  | 3 => K.f_lE (x 3) (x 4) (x 6) (x 9) | 4 => K.f_lRB (x 3) (x 4) (x 9)
  | 5 => K.f_lI (x 4) (x 5) | 6 => K.f_vE (x 6) (x 7) (x 9) I
  | 7 => K.f_vRB (x 6) (x 7) (x 9) | 8 => K.f_vI (x 7) (x 8)
  | 9 => K.f_rf (x 3) (x 4) (x 6) (x 7) (x 9) (x 10)
  | 10 => K.f_rI (x 1) (x 4) (x 7) (x 9) (x 10) | _ => K.f_c (x 2) (x 5) (x 8) (x 11)
/-- The ODE vector field on `EuclideanSpace ℝ (Fin 12) × ℝ` from `\label{eq:cholesterol}`. -/
def cholesterolODEField (K : CholesterolKineticRates) :
    EuclideanSpace ℝ (Fin 12) × ℝ → EuclideanSpace ℝ (Fin 12) := fun ⟨x, I⟩ ↦
  WithLp.toLp 2 (cholesterolODEVec K x I)
private lemma cholesterolODEVec_congr (K : CholesterolKineticRates) (y x : Fin 12 → ℝ) (I : ℝ)
    (i : Fin 12) (h : ∀ m : Fin 12, (m = i ∨ cholesterolAdjBool m i = true) → y m = x m) :
    cholesterolODEVec K y I i = cholesterolODEVec K x I i := by
  fin_cases i <;> dsimp [cholesterolODEVec]
  exacts [by rw [h 0 (by decide), h 11 (by decide)]; rfl,
    by rw [h 1 (by decide), h 11 (by decide)]; rfl, by rw [h 0 (by decide), h 2 (by decide)]; rfl,
    by rw [h 3 (by decide), h 4 (by decide), h 6 (by decide), h 9 (by decide)]; rfl,
    by rw [h 3 (by decide), h 4 (by decide), h 9 (by decide)]; rfl,
    by rw [h 4 (by decide), h 5 (by decide)]; rfl,
    by rw [h 6 (by decide), h 7 (by decide), h 9 (by decide)]; rfl,
    by rw [h 6 (by decide), h 7 (by decide), h 9 (by decide)]; rfl,
    by rw [h 7 (by decide), h 8 (by decide)]; rfl,
    by rw [h 3 (by decide), h 4 (by decide), h 6 (by decide), h 7 (by decide), h 9 (by decide),
      h 10 (by decide)]; rfl, by rw [h 1 (by decide), h 4 (by decide), h 7 (by decide),
      h 9 (by decide), h 10 (by decide)]; rfl,
    by rw [h 2 (by decide), h 5 (by decide), h 8 (by decide), h 11 (by decide)]; rfl]
private lemma fderiv_basisFun_eq_zero_of_const {V : Type*} [Fintype V]
    {g : EuclideanSpace ℝ V → ℝ} {X₀ : EuclideanSpace ℝ V} {j : V}
    (hconst : ∀ t : ℝ, g (X₀ + t • EuclideanSpace.basisFun V ℝ j) = g X₀) :
    (fderiv ℝ g X₀) (EuclideanSpace.basisFun V ℝ j) = 0 := by
  classical by_cases hg : DifferentiableAt ℝ g X₀
  · let L : ℝ →L[ℝ] EuclideanSpace ℝ V := (1 : ℝ →L[ℝ] ℝ).smulRight (EuclideanSpace.basisFun V ℝ j)
    have hL : HasFDerivAt (fun t : ℝ ↦ X₀ + L t) L 0 :=
      (hasFDerivAt_const_add_iff X₀).mpr L.hasFDerivAt
    have hg' : HasFDerivAt g (fderiv ℝ g X₀) (X₀ + L 0) := by
      rw [show X₀ + L 0 = X₀ by simp [L]]; exact hg.hasFDerivAt
    have hzero : HasFDerivAt (fun t : ℝ ↦ g (X₀ + L t)) (0 : ℝ →L[ℝ] ℝ) 0 :=
      (funext fun t ↦ by simpa [L] using hconst t : (fun t ↦ g (X₀ + L t)) = fun _ ↦ g X₀) ▸
        hasFDerivAt_const (g X₀) (0 : ℝ)
    simpa [L] using ContinuousLinearMap.ext_iff.mp ((hg'.comp 0 hL).unique hzero) 1
  · simp [fderiv_zero_of_not_differentiableAt hg]
/-- Admissibility and matrix compatibility of `\label{eq:cholesterol}` on `cholesterolDigraph`. -/
theorem isMatrixCompatible_and_admissible_cholesterolODEField (K : CholesterolKineticRates)
    (X₀ : EuclideanSpace ℝ (Fin 12)) (I₀ : ℝ) :
    IsMatrixCompatible cholesterolDigraph (spatialJacobian (cholesterolODEField K) X₀ I₀) ∧
      (∀ j ≠ chol_vE, inputSensitivity (cholesterolODEField K) X₀ I₀ j = 0) ∧
      (cholesterolODEField K (X₀, I₀) = 0 →
        (∃ F' : EuclideanSpace ℝ (Fin 12) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 12),
          HasStrictFDerivAt (cholesterolODEField K) F' (X₀, I₀)) →
        IsAdmissibleSISO cholesterolDigraph chol_vE (cholesterolODEField K) X₀ I₀) := by
  have hcomp : IsMatrixCompatible C12 (spatialJacobian (cholesterolODEField K) X₀ I₀) :=
    fun i j hji hnadj ↦ by
      rw [spatialJacobian_apply]; refine fderiv_basisFun_eq_zero_of_const fun t ↦
        cholesterolODEVec_congr K _ _ I₀ i fun m hm ↦ ?_
      have hmj : m ≠ j := hm.elim (fun hmi hmj ↦ hji (hmj.symm.trans hmi))
        (fun hadj hmj ↦ hnadj (hmj ▸ hadj)); simp [EuclideanSpace.basisFun_apply, hmj]
  have hsens : ∀ j ≠ chol_vE, inputSensitivity (cholesterolODEField K) X₀ I₀ j = 0 := fun j hj ↦ by
    rw [inputSensitivity_apply, show (fun I ↦ cholesterolODEField K (X₀, I) j) =
      fun _ ↦ cholesterolODEField K (X₀, I₀) j from
        funext fun _ ↦ by fin_cases j <;> first | exact absurd rfl hj | rfl, deriv_const]
  exact ⟨hcomp, hsens, fun heq hstrict ↦ ⟨heq, hstrict, hcomp, hsens⟩⟩
/-- All 13 `ιo`-simple paths from `chol_vE` (`6`) to `chol_c` (`11`) in `cholesterolDigraph`. -/
@[expose] def cholesterolIOPaths : List (List (Fin 12)) :=
  [[6, 3, 4, 5, 11], [6, 3, 4, 9, 7, 8, 11], [6, 3, 4, 10, 9, 7, 8, 11], [6, 3, 9, 4, 5, 11],
   [6, 3, 9, 7, 8, 11], [6, 7, 8, 11], [6, 7, 9, 3, 4, 5, 11], [6, 7, 9, 4, 5, 11],
   [6, 7, 10, 9, 3, 4, 5, 11], [6, 7, 10, 9, 4, 5, 11], [6, 9, 3, 4, 5, 11], [6, 9, 4, 5, 11],
   [6, 9, 7, 8, 11]]
/-- Exhaustive characterization of `IsIOPath cholesterolDigraph chol_vE chol_c` (`Fig. 9`). -/
theorem isIOPath_cholesterolDigraph_iff {P : List (Fin 12)} :
    IsIOPath cholesterolDigraph chol_vE chol_c P ↔ P ∈ cholesterolIOPaths :=
  (isIOPath_iff_mem_enumPaths cholesterolDigraph_adj (by decide)).trans
    (Iff.of_eq (congrArg (P ∈ ·) (by decide)))
/-- Output `chol_c` is downstream of input `chol_vE` in `cholesterolDigraph`. -/
theorem isDownstream_cholesterolDigraph : IsDownstream cholesterolDigraph chol_vE chol_c :=
  walk12 6 [7, 8] 11
/-- Node category classifications on `(cholesterolDigraph, chol_vE, chol_c)` (`Fig. 9`). -/
theorem nodeCategories_cholesterolDigraph (v : Fin 12) :
    (IsSimpleNode cholesterolDigraph chol_vE chol_c v ↔
      v ∈ ({3, 4, 5, 6, 7, 8, 9, 10, 11} : Finset (Fin 12))) ∧
    (IsSuperSimpleNode cholesterolDigraph chol_vE chol_c v ↔
      v ∈ ({chol_vE, chol_c} : Finset (Fin 12))) ∧
    (IsAppendageNode cholesterolDigraph chol_vE chol_c v ↔
      v ∈ ({chol_mh, chol_mr, chol_h} : Finset (Fin 12))) := by
  refine ⟨?_, ?_, ?_⟩ <;> { simp only [isSuperSimpleNode_iff, isAppendageNode_iff, isSimpleNode_iff,
    isIOPath_cholesterolDigraph_iff]; fin_cases v <;> decide }
/-- `superSimpleOrderCount cholesterolDigraph chol_vE chol_c = 1` (`2` super-simple nodes). -/
theorem superSimpleOrderCount_cholesterolDigraph :
    superSimpleOrderCount cholesterolDigraph chol_vE chol_c = 1 := by
  classical rw [superSimpleOrderCount_def, Nat.card_eq_fintype_card, Fintype.card_of_subtype
    ({chol_vE, chol_c} : Finset (Fin 12)) fun v ↦ (nodeCategories_cholesterolDigraph v).2.1.symm]
  decide
/-- `cholesterolDigraph` is its own SISO core network. -/
theorem isCoreSISO_cholesterolDigraph : IsCoreSISO cholesterolDigraph chol_vE chol_c := by
  rw [isCoreSISO_iff]; intro v; by_cases hv : v ∈ ({3, 4, 5, 6, 7, 8, 9, 10, 11} : Finset (Fin 12))
  · obtain ⟨P, hP, hvP⟩ := (nodeCategories_cholesterolDigraph v).1.mpr hv
    exact isCore_of_mem_ioPath hP hvP
  · fin_cases v <;> simp at hv; exacts [⟨walk12 6 [7, 8, 11] 0, walk12 0 [2] 11⟩,
      ⟨walk12 6 [7, 8, 11] 1, walk12 1 [10, 9, 7, 8] 11⟩,
      ⟨walk12 6 [7, 8, 11, 0] 2, walk12 2 [] 11⟩]
private abbrev mkCholAV (x : Fin 12)
    (hx : x ∈ ({chol_mh, chol_mr, chol_h} : Finset (Fin 12)) := by decide) :
    appendageVertexSet C12 chol_vE chol_c :=
  ⟨x, mem_appendageVertexSet_iff.mpr ((nodeCategories_cholesterolDigraph x).2.2.mpr hx)⟩
/-- Singleton appendage component `{m_h}` (`{0}`) of `cholesterolDigraph`. -/
def cholCompMh : AppendageComponent cholesterolDigraph chol_vE chol_c :=
  (appendageSubnetwork C12 chol_vE chol_c).toSCC (mkCholAV chol_mh)
/-- Singleton appendage component `{m_r}` (`{1}`) of `cholesterolDigraph`. -/
def cholCompMr : AppendageComponent cholesterolDigraph chol_vE chol_c :=
  (appendageSubnetwork C12 chol_vE chol_c).toSCC (mkCholAV chol_mr)
/-- Singleton appendage component `{h}` (`{2}`) of `cholesterolDigraph`. -/
def cholCompH : AppendageComponent cholesterolDigraph chol_vE chol_c :=
  (appendageSubnetwork C12 chol_vE chol_c).toSCC (mkCholAV chol_h)
/-- Classification of the 3 singleton appendage subnetworks and `L'(v_E, c)` (`Fig. 9`). -/
theorem appendage_and_structural_cholesterolDigraph :
    let hcnt := superSimpleOrderCount_cholesterolDigraph
    cholCompMh.vertexSet = {chol_mh} ∧ cholCompMr.vertexSet = {chol_mr} ∧
      cholCompH.vertexSet = {chol_h} ∧ (∀ K : AppendageComponent cholesterolDigraph chol_vE chol_c,
        (K = cholCompMh ∨ K = cholCompMr ∨ K = cholCompH) ∧
          SatisfiesNoCycleCondition cholesterolDigraph chol_vE chol_c K) ∧
      superSimpleStructuralVertexSet cholesterolDigraph chol_vE chol_c ⟨0, by omega⟩ =
        {chol_lE, chol_lRB, chol_lI, chol_vE, chol_vRB, chol_vI, chol_rf, chol_rI, chol_c} := by
  have hA (x : appendageVertexSet C12 chol_vE chol_c) :
      x.1 ∈ ({chol_mh, chol_mr, chol_h} : Finset (Fin 12)) :=
    (nodeCategories_cholesterolDigraph x.1).2.2.mp (mem_appendageVertexSet_iff.mp x.2)
  have hin01 : ∀ z u : Fin 12, (z = 0 ∨ z = 1) → u ≠ chol_c → ¬ C12.Adj u z := by decide
  have hout2 : ∀ u : Fin 12, u ≠ chol_c → ¬ C12.Adj 2 u := by decide
  have hsat_all (K : AppendageComponent C12 chol_vE chol_c) :
      SatisfiesNoCycleCondition C12 chol_vE chol_c K := fun P hP C hC ⟨x, hxC, hxK⟩ _ ↦ by
    have hcP : chol_c ∈ P := ((nodeCategories_cholesterolDigraph chol_c).2.1.mpr (by decide)).2 P hP
    obtain ⟨⟨u, _, hu⟩, ⟨v, _, hv⟩⟩ := cycle_has_in_and_out hC hxC
    rcases Finset.mem_insert.mp (hA ⟨x.1, K.vertexSet_subset hxK⟩) with hx0 | hx12
    · exact hin01 x.1 u.1 (.inl hx0) (fun h ↦ u.2 (h ▸ hcP)) (Digraph.induce_adj.mp hu)
    · rcases Finset.mem_insert.mp hx12 with hx1 | hx2
      · exact hin01 x.1 u.1 (.inr hx1) (fun h ↦ u.2 (h ▸ hcP)) (Digraph.induce_adj.mp hu)
      · have hadj : C12.Adj x.1 v.1 := Digraph.induce_adj.mp hv
        rw [Finset.mem_singleton.mp hx2] at hadj; exact hout2 v.1 (fun h ↦ v.2 (h ▸ hcP)) hadj
  have hK_ex (K : AppendageComponent C12 chol_vE chol_c) :
      K = cholCompMh ∨ K = cholCompMr ∨ K = cholCompH := by
    obtain ⟨⟨w, hw⟩, rfl⟩ := (appendageSubnetwork C12 chol_vE chol_c).toSCC_surjective K
    have hwA := hA ⟨w, hw⟩; fin_cases w <;> simp [chol_mh, chol_mr, chol_h] at hwA
    exacts [.inl rfl, .inr (.inl rfl), .inr (.inr rfl)]
  refine ⟨scc_eq_singleton_of_sub (scc_sub_bwd (mkCholAV chol_mh) hA (S := {chol_mh})),
    scc_eq_singleton_of_sub (scc_sub_fwd (mkCholAV chol_mr) hA (S := {chol_mr})),
    scc_eq_singleton_of_sub (scc_sub_fwd (mkCholAV chol_h) hA (S := {chol_h})),
    fun K ↦ ⟨hK_ex K, hsat_all K⟩, ?_⟩; have hne_io : chol_vE ≠ chol_c := by decide
  let j0 : Fin (superSimpleOrderCount C12 chol_vE chol_c) :=
    ⟨0, by rw [superSimpleOrderCount_cholesterolDigraph]; omega⟩
  have hsub_fin : Subsingleton (Fin (superSimpleOrderCount C12 chol_vE chol_c)) :=
    Fin.subsingleton_iff_le_one.mpr (by rw [superSimpleOrderCount_cholesterolDigraph])
  have hint_eq : simpleInterval C12 chol_vE chol_c j0 = {v : Fin 12 |
      IsSimpleNode C12 chol_vE chol_c v ∧ ¬ IsSuperSimpleNode C12 chol_vE chol_c v} := by
    rw [← iUnion_simpleInterval_eq hne_io isDownstream_cholesterolDigraph]; ext v
    simp only [Set.mem_iUnion]; exact ⟨(⟨j0, ·⟩), fun ⟨j, hj⟩ ↦ Subsingleton.elim j j0 ▸ hj⟩
  have hseq0 : superSimpleSeq C12 chol_vE chol_c j0.castSucc = chol_vE := by
    convert superSimpleSeq_zero hne_io isDownstream_cholesterolDigraph using 2; ext; simp [j0]
  have hseq1 : superSimpleSeq C12 chol_vE chol_c j0.succ = chol_c := by
    convert superSimpleSeq_last hne_io isDownstream_cholesterolDigraph using 2
    ext; simp [j0, superSimpleOrderCount_cholesterolDigraph]
  ext v; change v ∈ superSimpleStructuralVertexSet C12 chol_vE chol_c j0 ↔ _
  rw [mem_superSimpleStructuralVertexSet_iff, hseq0, hseq1, hint_eq]
  have hno_att : ¬ ∃ K, attachedStructuralIdx C12 chol_vE chol_c K = some j0 ∧ v ∈ K.vertexSet :=
    fun ⟨K, hK, _⟩ ↦ by
      rw [attachedStructuralIdx_eq_none_of_satisfies (hsat_all K)] at hK; simp at hK
  simp only [hno_att, or_false, Set.mem_ofPred_eq, (nodeCategories_cholesterolDigraph v).1,
    (nodeCategories_cholesterolDigraph v).2.1]; fin_cases v <;> decide
/-- The `8 × 8` structural homeostasis block for `L'(v_E, c)` (`Fig. 19`, Appendix A). -/
@[expose] def cholesterolStructuralBlock {R : Type*} (J : Matrix (Fin 12) (Fin 12) R) :
    Matrix (Fin 8) (Fin 8) R := J.submatrix ![3, 4, 5, 7, 8, 9, 10, 11] ![3, 4, 5, 6, 7, 8, 9, 10]
/-- **Exact 4-block determinant factorization on `cholesterolDigraph`** (Subsection 4.1). -/
theorem det_sisoHomeostasisMatrix_cholesterol {R : Type*} [CommRing R]
    {J : Matrix (Fin 12) (Fin 12) R} (hComp : IsMatrixCompatible cholesterolDigraph J) :
    (sisoHomeostasisMatrix J chol_vE chol_c).det =
      J chol_mh chol_mh * J chol_mr chol_mr * J chol_h chol_h *
        (cholesterolStructuralBlock J).det := by
  let e := equivOfInj (![neSub 3, neSub 4, neSub 5, neSub 7, neSub 8, neSub 9, neSub 10, neSub 11,
    neSub 1, neSub 2, neSub 0] : Fin 11 → {v : Fin 12 // v ≠ chol_vE})
  let σ : Equiv.Perm (Fin 11) := ⟨![0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 10],
    ![0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 10], by decide, by decide⟩
  let blk : Fin 11 → Fin 4 := ![0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 3]
  have hdet := det_siso_blockTriangular chol_c hComp e σ blk (by decide)
  have hsign : Equiv.Perm.sign σ = 1 := by decide
  let M := ((sisoHomeostasisMatrix J chol_vE chol_c).submatrix e e).submatrix id σ
  have hb0 : (M.toSquareBlock blk 0).det = (cholesterolStructuralBlock J).det := by
    let eq8 := equivOfInj (![⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩, ⟨4, rfl⟩, ⟨5, rfl⟩, ⟨6, rfl⟩,
      ⟨7, rfl⟩] : Fin 8 → {i : Fin 11 // blk i = 0})
    rw [Matrix.toSquareBlock_def, ← Matrix.det_submatrix_equiv_self eq8]; congr 1
    ext a b; fin_cases a <;> fin_cases b <;> rfl
  rw [hsign, Fin.prod_univ_four, hb0, subblock_det_fin1 M blk 1 8 rfl,
    subblock_det_fin1 M blk 2 9 rfl, subblock_det_fin1 M blk 3 10 rfl] at hdet
  simp only [Units.val_one, Int.cast_one, one_mul] at hdet
  change (sisoHomeostasisMatrix J chol_vE chol_c).det = (cholesterolStructuralBlock J).det *
    J chol_mr chol_mr * J chol_h chol_h * J chol_mh chol_mh at hdet; rw [hdet]; ring
private abbrev cholEmb9 : Fin 9 → Fin 12 := ![3, 4, 5, 6, 7, 8, 9, 10, 11]
private def cholStruct9Digraph : Digraph (Fin 9) :=
  ⟨fun a b ↦ cholesterolAdjBool (cholEmb9 a) (cholEmb9 b) = true⟩
private instance instDecCholStruct9Adj : DecidableRel cholStruct9Digraph.Adj :=
  fun a b ↦ inferInstanceAs (Decidable (cholesterolAdjBool (cholEmb9 a) (cholEmb9 b) = true))
private lemma isFullyIndecomposable_chol8 : IsFullyIndecomposable (fun i j : Fin 8 ↦
    ![3, 4, 5, 7, 8, 9, 10, 11] i = (![3, 4, 5, 6, 7, 8, 9, 10] : Fin 8 → Fin 12) j ∨
    C12.Adj (![3, 4, 5, 6, 7, 8, 9, 10] j) (![3, 4, 5, 7, 8, 9, 10, 11] i)) := by
  let rEq : Fin 8 ≃ {w : Fin 9 // w ≠ 3} :=
    ⟨![neSub 0, neSub 1, neSub 2, neSub 4, neSub 5, neSub 6, neSub 7, neSub 8], fun ⟨w, hw⟩ ↦
      if h : w.1 < 3 then ⟨w.1, by omega⟩ else ⟨w.1 - 1, by
        have : w.1 ≠ 3 := fun e ↦ hw (Fin.ext e); omega⟩, by decide, by decide⟩
  let cEq : Fin 8 ≃ {w : Fin 9 // w ≠ 8} :=
    ⟨![neSub 0, neSub 1, neSub 2, neSub 3, neSub 4, neSub 5, neSub 6, neSub 7], fun ⟨w, hw⟩ ↦
      ⟨w.1, by have : w.1 ≠ 8 := fun e ↦ hw (Fin.ext e); omega⟩, by decide, by decide⟩
  let wF (u : Fin 9) (hu : u ≠ 3) (L : List (Fin 9))
      (h1 : (u :: (L ++ [8])).IsChain cholStruct9Digraph.Adj := by decide)
      (h2 : ∀ z ∈ L, z ≠ (3 : Fin 9) := by decide) := reflTransGen_induce_of_walk
    (G := cholStruct9Digraph) (S := {x | x ≠ 3}) u hu L 8 (by decide) h1 h2
  let wB (v : Fin 9) (hv : v ≠ 8) (L : List (Fin 9))
      (h1 : (3 :: (L ++ [v])).IsChain cholStruct9Digraph.Adj := by decide)
      (h2 : ∀ z ∈ L, z ≠ (8 : Fin 9) := by decide) := reflTransGen_induce_of_walk
    (G := cholStruct9Digraph) (S := {x | x ≠ 8}) 3 (by decide) L v hv h1 h2
  have hFI9 : IsFullyIndecomposable
      (fun r c : {w : Fin 9 // w ≠ 3} ↦ r.1 = (rEq.symm.trans cEq c).1 ∨
        cholStruct9Digraph.Adj (rEq.symm.trans cEq c).1 r.1) := by
    refine isFullyIndecomposable_io_of_no_internal_superSimple (D := cholStruct9Digraph)
      (ρ₁ := 3) (ρ₂ := 8) (by decide) (reflTransGen_of_walk 3 [4, 5] 8 (by decide))
      (fun w hw ↦ ?_) (fun w hw ↦ ?_) (fun z hz ↦ ?_) (rEq.symm.trans cEq)
    · fin_cases w; exacts [wF 0 hw [1, 2], wF 1 hw [2], wF 2 hw [], absurd rfl hw,
        wF 4 hw [5], wF 5 hw [], wF 6 hw [4, 5], wF 7 hw [6, 4, 5], .refl]
    · fin_cases w; exacts [wB 0 hw [], wB 1 hw [0], wB 2 hw [0, 1], .refl,
        wB 4 hw [], wB 5 hw [4], wB 6 hw [], wB 7 hw [4], absurd rfl hw]
    · have hPA : IsIOPath cholStruct9Digraph 3 8 [3, 4, 5, 8] :=
        ⟨⟨⟨by simp, by decide, by decide⟩, rfl, rfl⟩, by simp⟩
      have hPB : IsIOPath cholStruct9Digraph 3 8 [3, 0, 1, 2, 8] :=
        ⟨⟨⟨by simp, by decide, by decide⟩, rfl, rfl⟩, by simp⟩
      have hzA := hz.2 _ hPA; have hzB := hz.2 _ hPB; fin_cases z <;> simp_all
  refine (hFI9.comp_equiv rEq rEq).mono fun i j hij ↦ ?_
  revert hij; fin_cases i <;> fin_cases j <;> decide
/-- Multivariate polynomial irreducibility of all 4 formal blocks of `cholesterolDigraph`. -/
theorem irreducible_formalBlocks_cholesterol : let JF := formalJacobian cholesterolDigraph
    Irreducible (JF chol_mh chol_mh) ∧ Irreducible (JF chol_mr chol_mr) ∧
      Irreducible (JF chol_h chol_h) ∧ Irreducible ((cholesterolStructuralBlock JF).det) :=
  ⟨irreducible_formalJacobian_entry (.inl rfl), irreducible_formalJacobian_entry (.inl rfl),
    irreducible_formalJacobian_entry (.inl rfl),
    irreducible_det_submatrix_formalJacobian C12 (by decide) (by decide)
      isFullyIndecomposable_chol8⟩
end CholesterolNetwork

/-! ### Section 3: Conservation-Law Variable Elimination (Remark `\label{rm:conservation}`) -/
section ConservationLaw
/-- Embedding of `y` into `{x | x 0 + x 1 = C}` via `x 0 = C - y 0`, `x j.succ = y j`. -/
def conservationLift {n : ℕ} (C : ℝ) (y : EuclideanSpace ℝ (Fin (n + 1))) :
    EuclideanSpace ℝ (Fin (n + 2)) := WithLp.toLp 2 (Fin.cons (C - y 0) fun j ↦ y j)
@[simp] theorem conservationLift_zero {n : ℕ} (C : ℝ) (y : EuclideanSpace ℝ (Fin (n + 1))) :
    conservationLift C y 0 = C - y 0 := by rfl
@[simp] theorem conservationLift_succ {n : ℕ} (C : ℝ) (y : EuclideanSpace ℝ (Fin (n + 1)))
    (j : Fin (n + 1)) : conservationLift C y j.succ = y j := by rfl
/-- Reduced ODE field obtained by substituting `x 0 = C - x 1` into `F`. -/
def reducedConservationField {n : ℕ} (C : ℝ)
    (F : EuclideanSpace ℝ (Fin (n + 2)) × ℝ → EuclideanSpace ℝ (Fin (n + 2))) :
    EuclideanSpace ℝ (Fin (n + 1)) × ℝ → EuclideanSpace ℝ (Fin (n + 1)) := fun ⟨y, I⟩ ↦
  WithLp.toLp 2 fun j ↦ F (conservationLift C y, I) j.succ
/-- **Conservation-law variable elimination** (Remark `\label{rm:conservation}`). -/
theorem conservation_law_elimination {n : ℕ} (C : ℝ)
    (F : EuclideanSpace ℝ (Fin (n + 2)) × ℝ → EuclideanSpace ℝ (Fin (n + 2)))
    (hCons : ∀ x I, x 0 + x 1 = C → F (x, I) 0 + F (x, I) 1 = 0) :
    (∀ x : EuclideanSpace ℝ (Fin (n + 2)),
      x 0 + x 1 = C ↔ ∃! y : EuclideanSpace ℝ (Fin (n + 1)), conservationLift C y = x) ∧
    (∀ y I, F (conservationLift C y, I) = 0 ↔ reducedConservationField C F (y, I) = 0) ∧
    (∀ (Y : ℝ → EuclideanSpace ℝ (Fin (n + 1))) (o : Fin (n + 1)) (U : Set ℝ) (I₀ : ℝ),
      (∀ I ∈ U, reducedConservationField C F (Y I, I) = 0) →
      (∀ I ∈ U, (conservationLift C (Y I)) 0 + (conservationLift C (Y I)) 1 = C ∧
        F (conservationLift C (Y I), I) = 0) ∧
      (ExhibitsInfinitesimalHomeostasis (fun I ↦ conservationLift C (Y I) o.succ) I₀ ↔
        ExhibitsInfinitesimalHomeostasis (fun I ↦ Y I o) I₀) ∧
      (ExhibitsPerfectHomeostasis (fun I ↦ conservationLift C (Y I) o.succ) U ↔
        ExhibitsPerfectHomeostasis (fun I ↦ Y I o) U)) := by
  have hsum (y : EuclideanSpace ℝ (Fin (n + 1))) :
      conservationLift C y 0 + conservationLift C y 1 = C := by change (C - y 0) + y 0 = C; ring
  have heq (y : EuclideanSpace ℝ (Fin (n + 1))) (I : ℝ) :
      F (conservationLift C y, I) = 0 ↔ reducedConservationField C F (y, I) = 0 := by
    refine ⟨fun h0 ↦ by ext j; exact congrArg (fun v ↦ v j.succ) h0, fun hred ↦ ?_⟩
    have hsucc (j : Fin (n + 1)) : F (conservationLift C y, I) j.succ = 0 :=
      congrArg (fun v ↦ v j) hred
    have h1 : F (conservationLift C y, I) 1 = 0 := hsucc 0
    have h0 : F (conservationLift C y, I) 0 = 0 := by
      have := hCons (conservationLift C y) I (hsum y); linarith
    ext i; exact Fin.cases h0 hsucc i
  refine ⟨fun x ↦ ⟨fun hxC ↦ ⟨WithLp.toLp 2 fun j ↦ x j.succ, ?_, fun y hy ↦ ?_⟩,
      fun ⟨y, hy, _⟩ ↦ hy ▸ hsum y⟩, heq,
    fun Y _ U _ hYU ↦ ⟨fun I hI ↦ ⟨hsum (Y I), (heq (Y I) I).mpr (hYU I hI)⟩, .rfl, .rfl⟩⟩
  · ext i; refine Fin.cases ?_ (fun _ ↦ rfl) i; change C - x 1 = x 0; linarith
  · ext j; exact congrArg (fun v ↦ v j.succ) hy
end ConservationLaw
end Papers.arxiv_2603_08882
