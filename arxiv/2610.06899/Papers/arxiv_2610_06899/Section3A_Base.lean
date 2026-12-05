module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaxin Guo, Tao Hu, Quanyu Tang, "The
   number of Laplacian eigenvalues of trees less than one", arXiv:2610.06899,
   https://arxiv.org/abs/2610.06899v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Domination.Contraction
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Papers.arxiv_2610_06899.Defs
public import Papers.arxiv_2610_06899.Preliminaries
import PaperLib.Combinatorics.SimpleGraph.RootedTree
import PaperLib.Combinatorics.SpectralGraph.LaplacianZero
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Self-Contained Section 3 Lemmas for `arXiv:2610.06899v1`

Formalization of the self-contained Section 3 results of Guo, Hu, and Tang, *"The number of
Laplacian eigenvalues of trees less than one"* (`arXiv:2610.06899v1`), under standard Lean axioms:

1. **Pendant & subtree monotonicity (Lemma 3.1)**: `ascLapEigenvalue_adjoinLeaf_le`,
   `lapCountLtOne_le_adjoinLeaf`, `lapCountLtOne_deleteVertex_le_of_isPendant`,
   `lapCountLtOne_deleteVertex_le_of_degree_eq_one`, `lapCountLtOne_le_of_embedding_isTree`.
2. **Nonzero eigenvalue-`1` path endpoints & isomorphism invariance (Lemma 3.2)**:
   `Iso.isNonzeroEigenvalueOneVertex_iff`, `pathGraphReverseIso`,
   `isNonzeroEigenvalueOneVertex_pathGraph_zero`, `isNonzeroEigenvalueOneVertex_pathGraph_last`
   (the path spectral count `lapCountLtOne_pathGraph` is provided by `Section2_Spectral.lean`).
3. **Nonzero tail vertices on caterpillars (Lemma 3.4)**:
   `isNonzeroEigenvalueOneVertex_attachPendants_last`,
   `isNonzeroEigenvalueOneVertex_attachPendants_zero`.
4. **$T_6$ characteristic polynomial & spectral count**: `charpoly_lapMatrix_treeT6`,
   `lapCountLtOne_treeT6`.
5. **Forbidden subtree characterization for $d = 3k + 1$ (Lemma 3.6)**: `ContainsSubtreeOverPath`,
   `ContainsForbiddenF`, `IsAdmissibleD1CaterpillarOverPath`,
   `isAdmissibleD1CaterpillarOverPath_iff_not_containsForbiddenF`,
   `isClassOneExtremalTree_of_isAdmissibleD1CaterpillarOverPath`.
-/

public section

namespace Papers.arxiv_2610_06899

open SimpleGraph Matrix Finset Polynomial

variable {V W : Type*} [Fintype V] [Fintype W]

/-! ### 1. Pendant Vertex Monotonicity (Lemma 3.1) and Subtree Monotonicity -/

private def isolatedOptionGraph (G : SimpleGraph V) : SimpleGraph (Option V) where
  Adj x y := match x, y with | some a, some b => G.Adj a b | _, _ => False
  symm := ⟨fun x y h ↦ by cases x <;> cases y <;> first | exact h.symm | exact h⟩
  loopless := ⟨fun x h ↦ by cases x with | none => exact h | some a => exact G.loopless.irrefl a h⟩

private lemma isolatedOptionGraph_degree_none (G : SimpleGraph V)
    [DecidableRel (isolatedOptionGraph G).Adj] : (isolatedOptionGraph G).degree none = 0 := by
  rw [SimpleGraph.degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro x hx; rw [mem_neighborFinset] at hx; cases x <;> exact hx

private def isolatedOptionInduceIso (G : SimpleGraph V) :
    (isolatedOptionGraph G).induce {w : Option V | w ≠ none} ≃g G where
  toEquiv :=
    { toFun := fun ⟨x, hx⟩ ↦ Option.get x (Option.isSome_iff_ne_none.mpr hx)
      invFun := fun a ↦ ⟨some a, Option.some_ne_none a⟩
      left_inv := fun ⟨x, hx⟩ ↦ by cases x with | none => exact absurd rfl hx | some _ => rfl
      right_inv := fun _ ↦ rfl }
  map_rel_iff' := fun {x y} ↦ by
    rcases x with ⟨_ | a, hx⟩; · exact absurd rfl hx
    rcases y with ⟨_ | b, hy⟩; · exact absurd rfl hy
    rfl

private lemma lapMatrix_entry [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) :
    G.lapMatrix ℝ x y =
      (if x = y then (G.degree x : ℝ) else 0) - (if G.Adj x y then 1 else 0) := by
  simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix, Matrix.diagonal_apply]

private lemma lapMatrix_adjoinLeaf_sub_isolatedOption [DecidableEq V] (G : SimpleGraph V)
    (u : V) [DecidableRel (G.adjoinLeaf u).Adj] [DecidableRel (isolatedOptionGraph G).Adj] :
    (G.adjoinLeaf u).lapMatrix ℝ - (isolatedOptionGraph G).lapMatrix ℝ =
      Matrix.vecMulVec
        (fun x : Option V ↦ if x = none then (1 : ℝ) else if x = some u then -1 else 0)
        (fun x : Option V ↦ if x = none then (1 : ℝ) else if x = some u then -1 else 0) := by
  classical
  have hdeg_some : ∀ a : V, (G.adjoinLeaf u).degree (some a) =
      (isolatedOptionGraph G).degree (some a) + if a = u then 1 else 0 := fun a ↦ by
    let S := (G.neighborFinset a).map ⟨some, Option.some_injective V⟩
    have hnb_iso : (isolatedOptionGraph G).neighborFinset (some a) = S := by
      ext x; rw [mem_neighborFinset, Finset.mem_map]; cases x <;> simp [isolatedOptionGraph]
    have hnb_adj : (G.adjoinLeaf u).neighborFinset (some a) = if a =
      u then insert none S else S := by
      ext x; by_cases hau : a = u
      · subst hau; cases x <;>
          simp [S, SimpleGraph.attachLeaf_adj_some_none, SimpleGraph.attachLeaf_adj_some_some]
      · cases x <;>
          simp [S, hau, SimpleGraph.attachLeaf_adj_some_none, SimpleGraph.attachLeaf_adj_some_some]
    rw [SimpleGraph.degree, SimpleGraph.degree, hnb_iso, hnb_adj]
    split_ifs with hau
    · rw [Finset.card_insert_of_notMem]; simp [S]
    · simp
  have hdeg_none : (G.adjoinLeaf u).degree none = 1 := by
    have hnb : (G.adjoinLeaf u).neighborFinset none = {some u} := by
      ext z; cases z <;> simp [SimpleGraph.attachLeaf_adj_none_some]
    rw [SimpleGraph.degree, hnb, Finset.card_singleton]
  ext x y; simp only [Matrix.sub_apply, lapMatrix_entry, Matrix.vecMulVec_apply]
  cases x with
  | none => cases y with
    | none => simp [hdeg_none, isolatedOptionGraph_degree_none G]
    | some b => by_cases hbu : b =
      u <;> simp [SimpleGraph.attachLeaf_adj_none_some, hbu, isolatedOptionGraph]
  | some a => cases y with
    | none => by_cases hau : a =
      u <;> simp [SimpleGraph.attachLeaf_adj_some_none, hau, isolatedOptionGraph]
    | some b =>
      by_cases hab : a = b
      · subst hab; rw [hdeg_some a]; by_cases hau : a = u <;> simp [hau]
      · have hiff : (G.adjoinLeaf u).Adj (some a) (some b) ↔
            (isolatedOptionGraph G).Adj (some a) (some b) := by
          simp [SimpleGraph.attachLeaf_adj_some_some, isolatedOptionGraph]
        simp only [Option.some.injEq, hab, ↓reduceIte, zero_sub, hiff, sub_self,
          Option.some_ne_none]
        by_cases hau : a = u <;> by_cases hbu : b = u
        · exact absurd (hau.trans hbu.symm) hab
        all_goals simp [hau, hbu]

private lemma rank_vecMulVec_le_one {n : Type*} [Fintype n] (b : n → ℝ) :
    (Matrix.vecMulVec b b).rank ≤ 1 := by
  let C : Matrix n (Fin 1) ℝ := Matrix.of fun i _ ↦ b i
  let R : Matrix (Fin 1) n ℝ := Matrix.of fun _ j ↦ b j
  have hfac : Matrix.vecMulVec b b = C * R := by
    ext i j; simp [C, R, Matrix.vecMulVec_apply, Matrix.mul_apply]
  rw [hfac]
  exact (Matrix.rank_mul_le_left C R).trans (by simpa using Matrix.rank_le_card_width C)

/-- Adjoining a pendant leaf at any vertex `u` does not increase the `i`-th ascending Laplacian
eigenvalue (for every `i < |V|`). -/
theorem ascLapEigenvalue_adjoinLeaf_le (G : SimpleGraph V) (u : V) (i : Fin (Fintype.card V)) :
    ascLapEigenvalue (G.adjoinLeaf u) ⟨i.val, by rw [Fintype.card_option]; omega⟩ ≤
      ascLapEigenvalue G i := by
  classical
  let G₁ := G.adjoinLeaf u; let G₀ := isolatedOptionGraph G
  have hcard : Fintype.card (Option V) = Fintype.card V + 1 := Fintype.card_option
  have hrank : (G₁.lapMatrix ℝ - G₀.lapMatrix ℝ).rank ≤ 1 := by
    rw [lapMatrix_adjoinLeaf_sub_isolatedOption G u]; exact rank_vecMulVec_le_one _
  have hstep1 :
      ascLapEigenvalue G₁ ⟨i.val, by omega⟩ ≤ ascLapEigenvalue G₀ ⟨i.val + 1, by omega⟩ := by
    rw [ascLapEigenvalue_eq_eigenvaluesInc, ascLapEigenvalue_eq_eigenvaluesInc,
      Matrix.IsHermitian.eigenvaluesInc_def, Matrix.IsHermitian.eigenvaluesInc_def]
    exact (G₁.isHermitian_lapMatrix ℝ).eigenvalues₀_le_of_rank_sub_le
      (G₀.isHermitian_lapMatrix ℝ) hrank (by simp only [Fin.val_rev]; omega)
  have hcv : Fintype.card {w : Option V | w ≠ none} = Fintype.card (Option V) - 1 := by
    change Fintype.card {x : Option V // ¬ x = none} = Fintype.card (Option V) - 1
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq none]
  have hstep2 : ascLapEigenvalue G₀ ⟨i.val + 1, by omega⟩ ≤
      ascLapEigenvalue (G₀.induce {w : Option V | w ≠ none}) ⟨i.val, by omega⟩ := by
    simpa only [Nat.add_sub_cancel] using
      ascLapEigenvalue_erase_isolated G₀ none (isolatedOptionGraph_degree_none G)
        (k := i.val + 1) (by omega) (by omega)
  have hstep3 : ascLapEigenvalue (G₀.induce {w : Option V | w ≠ none}) ⟨i.val, by omega⟩ =
      ascLapEigenvalue G i := by
    rw [ascLapEigenvalue_reindex (isolatedOptionInduceIso G) i]; congr 1
  exact le_trans hstep1 (hstep2.trans_eq hstep3)

/-- **Lemma 3.1 (adjoin form)**: Adding a pendant vertex to any finite simple graph `G` cannot
decrease the number of Laplacian eigenvalues strictly less than `1`. -/
theorem lapCountLtOne_le_adjoinLeaf (G : SimpleGraph V) (u : V) :
    lapCountLtOne G ≤ lapCountLtOne (G.adjoinLeaf u) := by
  classical
  rw [lapCountLtOne_def, lapCountLtOne_def]
  refine Finset.card_le_card_of_injOn
    (fun i : Fin (Fintype.card V) ↦
      (⟨i.val, by rw [Fintype.card_option]; omega⟩ : Fin (Fintype.card (Option V))))
    (fun i hi ↦ ?_) (fun _ _ _ _ hij ↦ Fin.ext (by simpa using congrArg Fin.val hij))
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact lt_of_le_of_lt (ascLapEigenvalue_adjoinLeaf_le G u i) hi

private lemma isPendant_existsUnique_adj {G : SimpleGraph V} [DecidableRel G.Adj] {l : V}
    (hl : IsPendant G l) : ∃! u : V, G.Adj l u := by
  rw [isPendant_iff, ← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_one] at hl
  obtain ⟨u, hu⟩ := hl
  refine ⟨u, (G.mem_neighborFinset l u).mp (by rw [hu]; exact Finset.mem_singleton_self u),
    fun w hw ↦ ?_⟩
  have hmem : w ∈ G.neighborFinset l := (G.mem_neighborFinset l w).mpr hw
  rw [hu, Finset.mem_singleton] at hmem
  exact hmem

private noncomputable def isoAdjoinLeafDeleteVertexOfAdj [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {l u : V} (hl : IsPendant G l) (hlu : G.Adj l u) :
    G ≃g (G.deleteVertex l).adjoinLeaf ⟨u, hlu.ne.symm⟩ where
  toEquiv :=
    { toFun := fun x ↦ if hx : x = l then none else some ⟨x, hx⟩
      invFun := fun | none => l | some ⟨x, _⟩ => x
      left_inv := fun x ↦ by by_cases hx : x = l <;> simp [hx]
      right_inv := fun | none => by simp | some ⟨x, hx⟩ => by simp [hx] }
  map_rel_iff' {x y} := by
    have huniq : ∀ z : V, G.Adj l z ↔ z = u := fun z ↦
      ⟨fun h ↦ by
        obtain ⟨_, _, hwu⟩ := isPendant_existsUnique_adj hl
        exact (hwu z h).trans (hwu u hlu).symm,
       fun h ↦ h ▸ hlu⟩
    by_cases hx : x = l <;> by_cases hy : y = l
    · subst hx; subst hy; simp
    · subst hx; simp [hy, SimpleGraph.attachLeaf_adj_none_some, (huniq y).symm]
    · subst hy; simp [hx, SimpleGraph.attachLeaf_adj_some_none, G.adj_comm, (huniq x).symm]
    · simp [hx, hy, SimpleGraph.attachLeaf_adj_some_some, SimpleGraph.deleteVertex_adj]

/-- **Lemma 3.1 (`lem:pendant-monotonicity`)**: Let `G'` be obtained from a finite simple graph `G`
by deleting a pendant vertex `l`. Then $m_{G'}[0,1) \le m_G[0,1)$. -/
theorem lapCountLtOne_deleteVertex_le_of_isPendant [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {l : V} (hl : IsPendant G l) :
    lapCountLtOne (G.deleteVertex l) ≤ lapCountLtOne G := by
  obtain ⟨u, hlu, _⟩ := isPendant_existsUnique_adj hl
  rw [Iso.lapCountLtOne_eq (isoAdjoinLeafDeleteVertexOfAdj hl hlu)]
  exact lapCountLtOne_le_adjoinLeaf (G.deleteVertex l) ⟨u, hlu.ne.symm⟩

/-- **Lemma 3.1** stated directly via `G.degree l = 1`. -/
theorem lapCountLtOne_deleteVertex_le_of_degree_eq_one [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {l : V} (hl : G.degree l = 1) :
    lapCountLtOne (G.deleteVertex l) ≤ lapCountLtOne G :=
  lapCountLtOne_deleteVertex_le_of_isPendant (isPendant_iff G l |>.mpr hl)

private lemma penultimate_mem_support_dropLast {U : Type*} {G : SimpleGraph U} {a b : U}
    {p : G.Walk a b} (hp : ¬ p.Nil) : p.penultimate ∈ p.support.dropLast := by
  induction p with
  | nil => exact absurd Walk.Nil.nil hp
  | @cons x y z hxy q ih => cases q with
    | nil => simp [Walk.penultimate, Walk.support_cons]
    | cons h1 q1 =>
      rw [show (Walk.cons hxy (Walk.cons h1 q1)).penultimate = (Walk.cons h1 q1).penultimate from
        rfl, Walk.support_cons, List.dropLast_cons_of_ne_nil (Walk.support_ne_nil _), List.mem_cons]
      exact Or.inr (ih (by simp))

private lemma isTree_deleteVertex_of_isPendant {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) {l : V} (hl : IsPendant T l) : (T.deleteVertex l).IsTree := by
  classical
  obtain ⟨u, hlu, huniq⟩ := isPendant_existsUnique_adj hl
  have : Nonempty {v : V // v ≠ l} := ⟨⟨u, hlu.ne.symm⟩⟩
  have hconn : (T.deleteVertex l).Connected :=
    ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ by
      let p := hT.uniquePath x y
      have hlnot : l ∉ p.support := fun hmem ↦ by
        let p1 := p.takeUntil l hmem; let p2 := p.dropUntil l hmem
        have hp1 : ¬ p1.Nil := fun h ↦ hx h.eq; have hp2 : ¬ p2.Nil := fun h ↦ hy h.eq.symm
        have h1 : u ∈ p1.support.dropLast :=
          (huniq _ (p1.adj_penultimate hp1).symm) ▸ penultimate_mem_support_dropLast hp1
        have h2 : u ∈ p2.support.tail := (huniq _ (p2.adj_snd hp2)) ▸
          (by cases hq : p2 with
            | nil => exact absurd (hq ▸ Walk.Nil.nil) hp2 | cons _ _ => simp [Walk.snd])
        have hnodup : p.support.Nodup := (hT.uniquePath_isPath x y).support_nodup
        rw [← Walk.take_spec p hmem, Walk.support_append] at hnodup
        exact (List.nodup_append.mp hnodup).2.2 u (List.mem_of_mem_dropLast h1) u h2 rfl
      exact ⟨p.induce {v : V | v ≠ l} fun z hz hzl ↦ hlnot (hzl ▸ hz)⟩⟩
  refine ⟨hconn, fun _ c hc ↦ ?_⟩
  let emb : T.deleteVertex l ↪g T := Embedding.induce {v : V | v ≠ l}
  exact hT.isAcyclic (c.map emb.toHom) (hc.map emb.injective)

/-- **Subtree pendant-restoration monotonicity**: If a finite tree `G` embeds as an induced
subgraph of a finite tree `T`, then $m_G[0,1) \le m_T[0,1)$. -/
theorem lapCountLtOne_le_of_embedding_isTree :
    ∀ {n : ℕ} {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph W} {T : SimpleGraph V},
      Fintype.card V = n → G.IsTree → T.IsTree → (G ↪g T) →
      lapCountLtOne G ≤ lapCountLtOne T
  | 0, V, _, _, _, G, _, hcard, hG, _, f =>
    False.elim ((Fintype.card_eq_zero_iff.mp hcard).false (f hG.connected.nonempty.some))
  | n + 1, V, _, _, _, G, T, hcard, hG, hT, f => by
    classical
    by_cases hsurj : Function.Surjective f
    · exact le_of_eq (Iso.lapCountLtOne_eq
        { Equiv.ofBijective f ⟨f.injective, hsurj⟩ with map_rel_iff' := f.map_rel_iff })
    · have hout : (Finset.univ.filter fun v : V ↦ v ∉ Set.range f).Nonempty := by
        rw [Function.Surjective] at hsurj; push Not at hsurj; obtain ⟨v, hv⟩ := hsurj
        exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, fun ⟨w, hw⟩ ↦ hv w hw⟩⟩
      obtain ⟨w₀⟩ := hG.connected.nonempty; let r : V := f w₀
      obtain ⟨x, hxmem, hxmax⟩ := Finset.exists_max_image
        (Finset.univ.filter fun v : V ↦ v ∉ Set.range f) (fun v ↦ T.dist r v) hout
      have hxnot : x ∉ Set.range f := (Finset.mem_filter.mp hxmem).2
      have hxr : x ≠ r := fun h ↦ hxnot ⟨w₀, h.symm⟩
      have hxpend : IsPendant T x := by
        rw [isPendant_iff, SimpleGraph.degree]
        have hnb : T.neighborFinset x = {hT.treeParent r x} := by
          ext z; simp only [mem_neighborFinset, Finset.mem_singleton]
          refine ⟨fun hxz ↦ ?_, fun h ↦ h ▸ (hT.adj_treeParent hxr).symm⟩
          rcases (hT.adj_iff_isChild_or_isChild (o := r)).mp hxz with hchild | hpar
          · exfalso; have hz_dist := (hT.isChild_iff_adj_and_dist_eq.mp hchild).2
            by_cases hzrange : z ∈ Set.range f
            · obtain ⟨wz, rfl⟩ := hzrange
              have huniq : (hG.uniquePath w₀ wz).map f.toHom = hT.uniquePath r (f wz) :=
                hT.uniquePath_eq_of_isPath
                  ((hG.uniquePath_isPath w₀ wz).map (f := f.toHom) f.injective)
              have hxanc := (hT.isAncestor_def r x (f wz)).mp hchild.isAncestor
              rw [← huniq, Walk.support_map, List.mem_map] at hxanc
              obtain ⟨wx, _, hwx⟩ := hxanc; exact hxnot ⟨wx, hwx⟩
            · have := hxmax z (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hzrange⟩); omega
          · exact (hT.isAncestor_treeParent_of_isChild hpar).symm
        rw [hnb, Finset.card_singleton]
      have hcard' : Fintype.card {v : V // v ≠ x} = n := by
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq x, hcard]; omega
      let f' : G ↪g T.deleteVertex x :=
        { toFun := fun w ↦ ⟨f w, fun h ↦ hxnot ⟨w, h⟩⟩
          inj' := fun _ _ h ↦ f.injective (congrArg Subtype.val h)
          map_rel_iff' := fun {_ _} ↦ f.map_rel_iff }
      exact le_trans (lapCountLtOne_le_of_embedding_isTree hcard' hG
        (isTree_deleteVertex_of_isPendant hT hxpend) f')
        (lapCountLtOne_deleteVertex_le_of_isPendant hxpend)

/-! ### 2. Path Laplacian Spectrum and Spectral Count (Lemma 3.2) -/

private lemma pathGraph_neighborFinset_zero {n : ℕ} (hn : 2 ≤ n) (x : Fin n) (hx : x.val = 0) :
    (pathGraph n).neighborFinset x = {⟨1, by omega⟩} := by
  ext j; simp only [mem_neighborFinset, pathGraph_adj, Finset.mem_singleton, Fin.ext_iff]; omega

private lemma pathGraph_neighborFinset_last {n : ℕ} (hn : 2 ≤ n) (x : Fin n) (hx : x.val = n - 1) :
    (pathGraph n).neighborFinset x = {⟨n - 2, by omega⟩} := by
  ext j; simp only [mem_neighborFinset, pathGraph_adj, Finset.mem_singleton, Fin.ext_iff]; omega

private lemma pathGraph_neighborFinset_inner {n : ℕ} (x : Fin n) (h0 : x.val ≠ 0)
    (hl : x.val ≠ n - 1) :
    (pathGraph n).neighborFinset x = {⟨x.val - 1, by omega⟩, ⟨x.val + 1, by omega⟩} := by
  ext j; simp only [mem_neighborFinset, pathGraph_adj, Finset.mem_insert, Finset.mem_singleton,
    Fin.ext_iff]; omega

private lemma lapMatrix_mulVec_comp_symm [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (φ : G ≃g H) {z : V → ℝ} (hz : G.lapMatrix ℝ *ᵥ z = z) :
    H.lapMatrix ℝ *ᵥ (z ∘ φ.symm) = z ∘ φ.symm := by
  ext b; rw [← neg_inj, neg_lapMatrix_mulVec_apply]
  have h1' := congrArg Neg.neg (congrFun hz (φ.symm b))
  rw [neg_lapMatrix_mulVec_apply] at h1'
  have hnb : H.neighborFinset b = (G.neighborFinset (φ.symm b)).map φ.toEquiv.toEmbedding := by
    ext y; simp only [mem_neighborFinset, Finset.mem_map, Equiv.coe_toEmbedding]
    refine ⟨fun h ↦ ⟨φ.symm y, ?_, φ.apply_symm_apply y⟩, ?_⟩
    · rwa [← φ.map_rel_iff, φ.apply_symm_apply, φ.apply_symm_apply]
    · rintro ⟨x, hx, rfl⟩; have := φ.map_rel_iff.mpr hx; rwa [φ.apply_symm_apply] at this
  rw [hnb, Finset.sum_map]
  simpa [Function.comp, Equiv.coe_toEmbedding, φ.symm_apply_apply] using h1'

/-- `IsNonzeroEigenvalueOneVertex` is preserved under graph isomorphism. -/
theorem Iso.isNonzeroEigenvalueOneVertex_iff [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (v : V) :
    IsNonzeroEigenvalueOneVertex G v ↔ IsNonzeroEigenvalueOneVertex H (e v) := by
  rw [_root_.Papers.arxiv_2610_06899.isNonzeroEigenvalueOneVertex_iff,
    _root_.Papers.arxiv_2610_06899.isNonzeroEigenvalueOneVertex_iff]
  exact ⟨fun ⟨z, hz, hzv⟩ ↦
           ⟨z ∘ e.symm, lapMatrix_mulVec_comp_symm e hz, by simpa [Function.comp] using hzv⟩,
         fun ⟨z, hz, hzv⟩ ↦
           ⟨z ∘ e, by simpa [Function.comp] using lapMatrix_mulVec_comp_symm e.symm hz, hzv⟩⟩

/-- Reversal automorphism of `pathGraph n` sending `i` to `n - 1 - i`. -/
def pathGraphReverseIso (n : ℕ) : pathGraph n ≃g pathGraph n where
  toEquiv :=
    { toFun := fun i ↦ ⟨n - 1 - i.val, by omega⟩
      invFun := fun i ↦ ⟨n - 1 - i.val, by omega⟩
      left_inv := fun ⟨_, _⟩ ↦ by ext; dsimp only; omega
      right_inv := fun ⟨_, _⟩ ↦ by ext; dsimp only; omega }
  map_rel_iff' {_ _} := by simp only [Equiv.coe_fn_mk, pathGraph_adj]; omega

/-- **Lemma 3.2 (second part, left end)**: If $n \ge 1$ and $3 \mid n$, then vertex `0` of $P_n$
is a nonzero vertex for the eigenvalue `1`. -/
theorem isNonzeroEigenvalueOneVertex_pathGraph_zero {n : ℕ} (hn : 1 ≤ n) (h3 : 3 ∣ n) :
    IsNonzeroEigenvalueOneVertex (pathGraph n) ⟨0, by omega⟩ := by
  obtain ⟨k, rfl⟩ := h3; exact isNonzeroEigenvalueOneVertex_pathGraph_three_mul_zero (by omega)

/-- **Lemma 3.2 (second part, right end)**: If $n \ge 1$ and $3 \mid n$, then vertex `n - 1` of
$P_n$ is a nonzero vertex for the eigenvalue `1`. -/
theorem isNonzeroEigenvalueOneVertex_pathGraph_last {n : ℕ} (hn : 1 ≤ n) (h3 : 3 ∣ n) :
    IsNonzeroEigenvalueOneVertex (pathGraph n) ⟨n - 1, by omega⟩ := by
  obtain ⟨k, rfl⟩ := h3; exact isNonzeroEigenvalueOneVertex_pathGraph_three_mul_last (by omega)

/-! ### 3. Nonzero Tail Vertices on Caterpillars (Lemma 3.4) -/

private def tailSeq (m : ℕ) : ℝ :=
  if m % 6 = 0 then 1 else if m % 6 = 1 then 0 else if m % 6 = 2 then -1
  else if m % 6 = 3 then -1 else if m % 6 = 4 then 0 else 1

private lemma tailSeq_rec (m : ℕ) : tailSeq (m + 2) = tailSeq (m + 1) - tailSeq m := by
  have hmod : m % 6 = 0 ∨ m % 6 = 1 ∨ m % 6 = 2 ∨ m % 6 = 3 ∨ m % 6 = 4 ∨ m % 6 = 5 := by omega
  rcases hmod with h | h | h | h | h | h <;>
  · have h1 : (m + 1) % 6 = (m % 6 + 1) % 6 := by omega
    have h2 : (m + 2) % 6 = (m % 6 + 2) % 6 := by omega
    rw [h] at h1 h2; dsimp [tailSeq]; rw [h, h1, h2]; norm_num

private lemma tailSeq_eq_zero_of_mod_three_eq_one {m : ℕ} (hm : m % 3 = 1) : tailSeq m = 0 := by
  have h6 : m % 6 = 1 ∨ m % 6 = 4 := by omega
  dsimp [tailSeq]; rcases h6 with h | h <;> rw [h] <;> norm_num

/-- **Lemma 3.4 (first assertion, `lem:nonzero-tail`)**: In a caterpillar
`attachPendants (pathGraph (d + 1)) mult`, if `p` is the largest path index with `1 ≤ mult p` and
`d - p ≡ 1 (mod 3)`, then the right endpoint `v_d` is a nonzero vertex for the eigenvalue `1`. -/
theorem isNonzeroEigenvalueOneVertex_attachPendants_last {d : ℕ}
    (mult : Fin (d + 1) → ℕ) {p : Fin (d + 1)} (hp_pos : 1 ≤ mult p)
    (hp_max : ∀ j : Fin (d + 1), p.val < j.val → mult j = 0) (hmod : (d - p.val) % 3 = 1) :
    IsNonzeroEigenvalueOneVertex (attachPendants (pathGraph (d + 1)) mult)
      (Sum.inl ⟨d, Nat.lt_succ_self d⟩) := by
  classical
  have hp_lt_d : p.val < d := by omega
  let W := Fin (d + 1) ⊕ Σ i : Fin (d + 1), Fin (mult i)
  let T := attachPendants (pathGraph (d + 1)) mult
  let z : W → ℝ := fun
    | .inl i => if p.val ≤ i.val then tailSeq (d - i.val) else 0
    | .inr ⟨i, k⟩ => if i = p ∧ k.val = 0 then -tailSeq (d - (p.val + 1)) else 0
  have hzp : z (.inl p) = 0 := by
    simp only [z, le_refl, ↓reduceIte]; exact tailSeq_eq_zero_of_mod_three_eq_one hmod
  have hz_le : ∀ j : Fin (d + 1), j.val ≤ p.val → z (.inl j) = 0 := fun j hj ↦ by
    by_cases hjp : j = p
    · rw [hjp]; exact hzp
    · simp only [z, show ¬ p.val ≤ j.val from fun h ↦ hjp (Fin.ext (by omega)), ↓reduceIte]
  rw [isNonzeroEigenvalueOneVertex_iff]
  refine ⟨z, ?_, by simp only [z, show p.val ≤ d by omega, ↓reduceIte, Nat.sub_self]
                    dsimp [tailSeq]; norm_num⟩
  ext v; rw [← neg_inj, neg_lapMatrix_mulVec_apply]
  cases v with
  | inr pk =>
    rcases pk with ⟨i, k⟩
    have hnb : T.neighborFinset (.inr ⟨i, k⟩) = {.inl i} := by
      ext w; cases w <;> simp [T, attachPendants_adj_inr_inl,
        attachPendants_adj_inr_inr, eq_comm]
    rw [hnb, Finset.sum_singleton, hz_le i (by
      by_contra hgt; exact absurd k.isLt (by have := hp_max i (by omega); omega)), zero_sub]
  | inl i =>
    have hsplit : ∑ w ∈ T.neighborFinset (.inl i), (z w - z (.inl i)) =
        (∑ j ∈ (pathGraph (d + 1)).neighborFinset i, (z (.inl j) - z (.inl i))) +
          ∑ k : Fin (mult i), (z (.inr ⟨i, k⟩) - z (.inl i)) := by
      let fP : Fin (d + 1) ↪ W := ⟨Sum.inl, Sum.inl_injective⟩
      let fL : Fin (mult i) ↪ W := ⟨fun k ↦ Sum.inr ⟨i, k⟩, fun _ _ h ↦ by cases h; rfl⟩
      have hnb : T.neighborFinset (.inl i) =
          ((pathGraph (d + 1)).neighborFinset i).map fP ∪ (Finset.univ.map fL) := by
        ext w; cases w with
        | inl _ => simp [T, fP, fL, attachPendants_adj_inl_inl]
        | inr q =>
          rcases q with ⟨j, k⟩
          simp only [T, fP, fL, mem_neighborFinset, attachPendants_adj_inl_inr,
            Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk, reduceCtorEq, and_false,
            exists_false, false_or, Finset.mem_univ, true_and]
          exact ⟨fun h ↦ by subst h; exact ⟨k, rfl⟩, fun ⟨_, h⟩ ↦ by cases h; rfl⟩
      have hdisj : Disjoint (((pathGraph (d + 1)).neighborFinset i).map fP) (Finset.univ.map fL) :=
        Finset.disjoint_left.mpr fun w h1 h2 ↦ by
          simp only [fP, fL, Finset.mem_map, Function.Embedding.coeFn_mk] at h1 h2
          rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, h⟩; cases h
      rw [hnb, Finset.sum_union hdisj, Finset.sum_map, Finset.sum_map]; rfl
    rw [hsplit]
    by_cases hilt : i.val < p.val
    · have hzi := hz_le i (by omega)
      have hsumP : ∑ j ∈ (pathGraph (d + 1)).neighborFinset i, (z (.inl j) - z (.inl i)) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          rw [mem_neighborFinset, pathGraph_adj] at hj; rw [hz_le j (by omega), hzi, sub_self]
      have hsumL : ∑ k : Fin (mult i), (z (.inr ⟨i, k⟩) - z (.inl i)) = 0 :=
        Finset.sum_eq_zero fun _ _ ↦ by
          simp only [z, show i ≠ p from fun h ↦ by rw [h] at hilt; omega, false_and, ↓reduceIte,
            hzi, sub_self]
      rw [hsumP, hsumL, hzi]; norm_num
    · by_cases hip : i = p
      · subst i; rw [hzp]
        let k0 : Fin (mult p) := ⟨0, by omega⟩
        have hsumL : ∑ k : Fin (mult p), (z (.inr ⟨p, k⟩) - 0) = -tailSeq (d - (p.val + 1)) := by
          have hrew : (∑ k : Fin (mult p), (z (.inr ⟨p, k⟩) - 0)) =
              ∑ k : Fin (mult p), if k = k0 then -tailSeq (d - (p.val + 1)) else 0 :=
            Finset.sum_congr rfl fun k _ ↦ by
              simp only [sub_zero, z, true_and,
                show k.val = 0 ↔ k = k0 from by simp [Fin.ext_iff, k0]]
          rw [hrew, Finset.sum_ite_eq' Finset.univ k0]; simp
        have hsumP : ∑ j ∈ (pathGraph (d + 1)).neighborFinset p, (z (.inl j) - 0) =
            tailSeq (d - (p.val + 1)) := by
          by_cases hp0 : p.val = 0
          · rw [pathGraph_neighborFinset_zero (by omega) p hp0, Finset.sum_singleton, sub_zero]
            simp only [z, show p.val ≤ 1 by omega, ↓reduceIte, show p.val + 1 = 1 by omega]
          · have hne : (⟨p.val - 1, by omega⟩ : Fin (d + 1)) ≠ ⟨p.val + 1, by omega⟩ :=
              fun h ↦ by have := congrArg Fin.val h; dsimp only at this; omega
            rw [pathGraph_neighborFinset_inner p hp0 (by omega), Finset.sum_pair hne,
              hz_le ⟨p.val - 1, by omega⟩ (by dsimp only; omega)]
            simp only [z, show p.val ≤ p.val + 1 by omega, ↓reduceIte]; ring
        rw [hsumP, hsumL]; ring
      · have hgt : p.val < i.val := by have : i.val ≠ p.val := fun h ↦ hip (Fin.ext h); omega
        have hsumL : ∑ k : Fin (mult i), (z (.inr ⟨i, k⟩) - z (.inl i)) = 0 := by
          have : IsEmpty (Fin (mult i)) := by rw [hp_max i hgt]; infer_instance
          exact Finset.sum_of_isEmpty _
        rw [hsumL, add_zero]
        by_cases hid : i.val = d
        · rw [pathGraph_neighborFinset_last (by omega) i (by omega), Finset.sum_singleton]
          simp only [z, show p.val ≤ d + 1 - 2 by omega, ↓reduceIte, hid, Nat.sub_self,
            show d - (d + 1 - 2) = 1 by omega]; dsimp [tailSeq]; norm_num
        · have hne : (⟨i.val - 1, by omega⟩ : Fin (d + 1)) ≠ ⟨i.val + 1, by omega⟩ :=
            fun h ↦ by have := congrArg Fin.val h; dsimp only at this; omega
          rw [pathGraph_neighborFinset_inner i (by omega) (by omega), Finset.sum_pair hne]
          simp only [z, show p.val ≤ i.val by omega, show p.val ≤ i.val - 1 by omega,
            show p.val ≤ i.val + 1 by omega, ↓reduceIte]
          have hrec := tailSeq_rec (d - (i.val + 1))
          rw [show d - (i.val + 1) + 1 = d - i.val by omega,
            show d - (i.val + 1) + 2 = d - (i.val - 1) by omega] at hrec; linarith

/-- **Lemma 3.4 (second assertion, `lem:nonzero-tail`)**: In a caterpillar
`attachPendants (pathGraph (d + 1)) mult`, if `p` is the smallest path index with `1 ≤ mult p` and
`p ≡ 1 (mod 3)`, then the left endpoint `v_0` is a nonzero vertex for the eigenvalue `1`. -/
theorem isNonzeroEigenvalueOneVertex_attachPendants_zero {d : ℕ}
    (mult : Fin (d + 1) → ℕ) {p : Fin (d + 1)} (hp_pos : 1 ≤ mult p)
    (hp_min : ∀ j : Fin (d + 1), j.val < p.val → mult j = 0) (hmod : p.val % 3 = 1) :
    IsNonzeroEigenvalueOneVertex (attachPendants (pathGraph (d + 1)) mult)
      (Sum.inl ⟨0, Nat.succ_pos d⟩) := by
  classical
  let rev := pathGraphReverseIso (d + 1)
  have hrev_inv : ∀ i : Fin (d + 1), rev (rev i) = i := fun i ↦ by
    ext; change d + 1 - 1 - (d + 1 - 1 - i.val) = i.val; omega
  have hp'_val : (rev p).val = d - p.val := by change d + 1 - 1 - p.val = d - p.val; omega
  let e : attachPendants (pathGraph (d + 1)) mult ≃g
      attachPendants (pathGraph (d + 1)) (fun i ↦ mult (rev i)) :=
    { toEquiv := Equiv.sumCongr rev.toEquiv
        (Equiv.sigmaCongr rev.toEquiv fun i ↦
          finCongr (by change mult i = mult (rev (rev i)); rw [hrev_inv]))
      map_rel_iff' := fun {x y} ↦ by
        cases x with
        | inl u => cases y with
          | inl v => simp [rev.map_rel_iff]
          | inr q => change rev u = rev q.1 ↔ u = q.1; exact rev.injective.eq_iff
        | inr q => cases y with
          | inl v => change rev v = rev q.1 ↔ v = q.1; exact rev.injective.eq_iff
          | inr _ => simp }
  rw [Iso.isNonzeroEigenvalueOneVertex_iff e,
    show e (Sum.inl ⟨0, Nat.succ_pos d⟩) = Sum.inl ⟨d, Nat.lt_succ_self d⟩ from rfl]
  refine isNonzeroEigenvalueOneVertex_attachPendants_last (fun i ↦ mult (rev i)) (p := rev p)
    (by rwa [hrev_inv])
    (fun j hj ↦ hp_min (rev j) (by change d + 1 - 1 - j.val < p.val; omega)) ?_
  have := Nat.lt_succ_iff.mp p.isLt; omega

/-! ### 4. Characteristic Polynomial and Spectral Count of $T_6$ -/

private lemma treeT6_lapMatrix_eq :
    treeT6.lapMatrix ℝ =
      !![ (1 : ℝ), -1,  0,  0,  0,  0; -1,  2, -1,  0,  0,  0;
           0, -1,  3, -1,  0, -1;  0,  0, -1,  2, -1,  0;
           0,  0,  0, -1,  1,  0;  0,  0, -1,  0,  0,  1 ] := by
  have hdeg : ∀ i : Fin 6, treeT6.degree i = ![1, 2, 3, 2, 1, 1] i := by decide
  have hadj : ∀ i j : Fin 6, treeT6.Adj i j ↔
      (i = 0 ∧ j = 1) ∨ (i = 1 ∧ (j = 0 ∨ j = 2)) ∨ (i = 2 ∧ (j = 1 ∨ j = 3 ∨ j = 5)) ∨
      (i = 3 ∧ (j = 2 ∨ j = 4)) ∨ (i = 4 ∧ j = 3) ∨ (i = 5 ∧ j = 2) := by decide
  ext i j; rw [lapMatrix_entry, hdeg i]; fin_cases i <;> fin_cases j <;> simp [hadj]

private lemma det_four_of_row0 {R : Type*} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R) :
    M.det = M 0 0 * (M.submatrix (0 : Fin 4).succAbove (0 : Fin 4).succAbove).det -
      M 0 1 * (M.submatrix (0 : Fin 4).succAbove (1 : Fin 4).succAbove).det +
      M 0 2 * (M.submatrix (0 : Fin 4).succAbove (2 : Fin 4).succAbove).det -
      M 0 3 * (M.submatrix (0 : Fin 4).succAbove (3 : Fin 4).succAbove).det := by
  rw [Matrix.det_succ_row M 0, Fin.sum_univ_four]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl, Fin.isValue]
  ring

private lemma det_four_diag_block {R : Type*} [CommRing R] (a b : R) :
    (!![a, (1 : R), 0, 0; 1, b, 0, 0; 0, 0, b, 1; 0, 0, 1, a] : Matrix (Fin 4) (Fin 4) R).det =
      (a * b - 1) ^ 2 := by
  let M : Matrix (Fin 4) (Fin 4) R := !![a, (1 : R), 0, 0; 1, b, 0, 0; 0, 0, b, 1; 0, 0, 1, a]
  change M.det = _; rw [det_four_of_row0]
  have h0 : M.submatrix (0 : Fin 4).succAbove (0 : Fin 4).succAbove =
      !![b, 0, 0; 0, b, 1; 0, 1, a] := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have h1 : M.submatrix (0 : Fin 4).succAbove (1 : Fin 4).succAbove =
      !![1, 0, 0; 0, b, 1; 0, 1, a] := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [h0, h1, Matrix.det_fin_three, Matrix.det_fin_three]; simp [M]; ring

private lemma det_five_tridiag {R : Type*} [CommRing R] (a b c : R) :
    (!![a, (1 : R), 0, 0, 0; 1, b, 1, 0, 0; 0, 1, c, 1, 0; 0, 0, 1, b, 1; 0, 0, 0, 1, a] :
      Matrix (Fin 5) (Fin 5) R).det = (a * b - 1) * (c * (a * b - 1) - 2 * a) := by
  let M : Matrix (Fin 5) (Fin 5) R :=
    !![a, (1 : R), 0, 0, 0; 1, b, 1, 0, 0; 0, 1, c, 1, 0; 0, 0, 1, b, 1; 0, 0, 0, 1, a]
  let M0 : Matrix (Fin 4) (Fin 4) R := !![b, 1, 0, 0; 1, c, 1, 0; 0, 1, b, 1; 0, 0, 1, a]
  let M1 : Matrix (Fin 4) (Fin 4) R := !![1, 1, 0, 0; 0, c, 1, 0; 0, 1, b, 1; 0, 0, 1, a]
  have h1 : M.det = a * M0.det - M1.det := by
    rw [Matrix.det_succ_row M 0, Fin.sum_univ_five]
    rw [show M.submatrix (0 : Fin 5).succAbove (0 : Fin 5).succAbove = M0 by
          ext i j; fin_cases i <;> fin_cases j <;> rfl,
        show M.submatrix (0 : Fin 5).succAbove (1 : Fin 5).succAbove = M1 by
          ext i j; fin_cases i <;> fin_cases j <;> rfl]
    simp [M]; ring
  have hd0 : M0.det = b * (c * (b * a - 1) - a) - (b * a - 1) := by
    rw [det_four_of_row0,
      show M0.submatrix (0 : Fin 4).succAbove (0 : Fin 4).succAbove =
        !![c, 1, 0; 1, b, 1; 0, 1, a] by ext i j; fin_cases i <;> fin_cases j <;> rfl,
      show M0.submatrix (0 : Fin 4).succAbove (1 : Fin 4).succAbove =
        !![1, 1, 0; 0, b, 1; 0, 1, a] by ext i j; fin_cases i <;> fin_cases j <;> rfl,
      Matrix.det_fin_three, Matrix.det_fin_three]
    simp [M0]; ring
  have hd1 : M1.det = c * (b * a - 1) - a := by
    rw [Matrix.det_succ_column M1 0, Fin.sum_univ_four,
      show M1.submatrix (0 : Fin 4).succAbove (0 : Fin 4).succAbove =
        !![c, 1, 0; 1, b, 1; 0, 1, a] by ext i j; fin_cases i <;> fin_cases j <;> rfl,
      Matrix.det_fin_three]
    simp [M1]; ring
  change M.det = _; rw [h1, hd0, hd1]; ring

private lemma det_six_treeT6 {R : Type*} [CommRing R] (a b c : R) :
    (!![a, (1 : R), 0, 0, 0, 0; 1, b, 1, 0, 0, 0; 0, 1, c, 1, 0, 1;
        0, 0, 1, b, 1, 0; 0, 0, 0, 1, a, 0; 0, 0, 1, 0, 0, a] : Matrix (Fin 6) (Fin 6) R).det =
      (a * b - 1) * (a * (c * (a * b - 1) - 2 * a) - (a * b - 1)) := by
  let M : Matrix (Fin 6) (Fin 6) R :=
    !![a, (1 : R), 0, 0, 0, 0; 1, b, 1, 0, 0, 0; 0, 1, c, 1, 0, 1;
       0, 0, 1, b, 1, 0; 0, 0, 0, 1, a, 0; 0, 0, 1, 0, 0, a]
  let B := M.submatrix (5 : Fin 6).succAbove (2 : Fin 6).succAbove
  have h1 : M.det = -B.det + a * (M.submatrix (5 : Fin 6).succAbove (5 : Fin 6).succAbove).det := by
    rw [Matrix.det_succ_row M 5, Fin.sum_univ_six]; simp [M, B]; ring
  have hB : B.det = (!![a, (1 : R), 0, 0; 1, b, 0, 0; 0, 0, b, 1; 0, 0, 1, a] :
      Matrix (Fin 4) (Fin 4) R).det := by
    have h0 : B 0 4 = 0 := rfl; have h1' : B 1 4 = 0 := rfl; have h2 : B 2 4 = 1 := rfl
    have h3 : B 3 4 = 0 := rfl; have h4 : B 4 4 = 0 := rfl
    rw [Matrix.det_succ_column B 4, Fin.sum_univ_five,
      show B.submatrix (2 : Fin 5).succAbove (4 : Fin 5).succAbove =
        !![a, (1 : R), 0, 0; 1, b, 0, 0; 0, 0, b, 1; 0, 0, 1, a] by
        ext i j; fin_cases i <;> fin_cases j <;> rfl]
    simp [h0, h1', h2, h3, h4]; ring
  change M.det = _
  rw [h1, hB, show M.submatrix (5 : Fin 6).succAbove (5 : Fin 6).succAbove =
      !![a, (1 : R), 0, 0, 0; 1, b, 1, 0, 0; 0, 1, c, 1, 0; 0, 0, 1, b, 1; 0, 0, 0, 1, a] by
      ext i j; fin_cases i <;> fin_cases j <;> rfl,
    det_five_tridiag, det_four_diag_block]
  ring

/-- The characteristic polynomial of the Laplacian matrix of $T_6$ (Section 3, line 475):
$\det(\lambda I - L(T_6)) = \lambda(\lambda - 2)(\lambda^2 - 3\lambda + 1)(\lambda^2 - 5\lambda +
3)$.
-/
theorem charpoly_lapMatrix_treeT6 :
    (treeT6.lapMatrix ℝ).charpoly =
      X * (X - 2) * (X ^ 2 - 3 * X + 1) * (X ^ 2 - 5 * X + 3) := by
  rw [treeT6_lapMatrix_eq, Matrix.charpoly, show Matrix.charmatrix
      (!![ (1 : ℝ), -1,  0,  0,  0,  0; -1,  2, -1,  0,  0,  0;
            0, -1,  3, -1,  0, -1;  0,  0, -1,  2, -1,  0;
            0,  0,  0, -1,  1,  0;  0,  0, -1,  0,  0,  1 ] : Matrix (Fin 6) (Fin 6) ℝ) =
      !![X - 1, (1 : ℝ[X]), 0, 0, 0, 0; 1, X - 2, 1, 0, 0, 0;
         0, 1, X - 3, 1, 0, 1; 0, 0, 1, X - 2, 1, 0;
         0, 0, 0, 1, X - 1, 0; 0, 0, 1, 0, 0, X - 1] by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.charmatrix, Matrix.scalar_apply, map_ofNat],
    det_six_treeT6]
  ring

private lemma roots_prod_X_sub_C_comp {ι : Type*} [Fintype ι] (g : ι → ℝ) :
    (∏ i : ι, (X - C (g i))).roots = Multiset.map g Finset.univ.val := by
  have hp : (∏ i, (X - C (g i))) =
      ((Multiset.map g Finset.univ.val).map (fun a ↦ X - C a)).prod := by
    rw [Multiset.map_map]; rfl
  rw [hp, Polynomial.roots_multiset_prod_X_sub_C]

/-- The six-vertex tree $T_6$ has exactly $3$ Laplacian eigenvalues strictly less than `1`:
$m_{T_6}[0,1) = 3$ (Section 3, line 477). -/
theorem lapCountLtOne_treeT6 : lapCountLtOne treeT6 = 3 := by
  classical
  have hH := treeT6.isHermitian_lapMatrix ℝ
  have hchar_eig : (treeT6.lapMatrix ℝ).charpoly =
      ∏ i : Fin (Fintype.card (Fin 6)), (X - C (ascLapEigenvalue treeT6 i)) := by
    rw [hH.charpoly_eq]
    let eCard : Fin (Fintype.card (Fin 6)) ≃ Fin 6 :=
      Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 6)))
    refine Fintype.prod_equiv (eCard.symm.trans Fin.revPerm) _ _ fun i ↦ ?_
    congr 2
    rw [ascLapEigenvalue_eq_eigenvaluesInc, Matrix.IsHermitian.eigenvaluesInc_def,
      Equiv.trans_apply, Fin.revPerm_apply, Fin.rev_rev]
    have h2 := hH.eigenvalues_apply_equivOfCardEq (eCard.symm i)
    have he2 : eCard (eCard.symm i) = i := eCard.apply_symm_apply i
    dsimp only [eCard] at h2 he2; rw [he2] at h2; exact h2
  let rs : Fin 6 → ℝ := ![0, 2, (3 - Real.sqrt 5) / 2, (3 + Real.sqrt 5) / 2,
    (5 - Real.sqrt 13) / 2, (5 + Real.sqrt 13) / 2]
  have hquad : ∀ a b : ℝ, (X - C a) * (X - C b) = X ^ 2 - C (a + b) * X + C (a * b) := fun a b ↦ by
    rw [map_add, map_mul]; ring
  have hchar_roots : (treeT6.lapMatrix ℝ).charpoly = ∏ i : Fin 6, (X - C (rs i)) := by
    have hsq5 := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
    have hsq13 := Real.sq_sqrt (show (0 : ℝ) ≤ 13 by norm_num)
    have hf1 : (X ^ 2 - 3 * X + 1 : ℝ[X]) =
        (X - C ((3 - Real.sqrt 5) / 2)) * (X - C ((3 + Real.sqrt 5) / 2)) := by
      rw [hquad, show (3 - Real.sqrt 5) / 2 + (3 + Real.sqrt 5) / 2 = 3 by ring,
        show (3 - Real.sqrt 5) / 2 * ((3 + Real.sqrt 5) / 2) = 1 by nlinarith, map_ofNat, map_one]
    have hf2 : (X ^ 2 - 5 * X + 3 : ℝ[X]) =
        (X - C ((5 - Real.sqrt 13) / 2)) * (X - C ((5 + Real.sqrt 13) / 2)) := by
      rw [hquad, show (5 - Real.sqrt 13) / 2 + (5 + Real.sqrt 13) / 2 = 5 by ring,
        show (5 - Real.sqrt 13) / 2 * ((5 + Real.sqrt 13) / 2) = 3 by nlinarith, map_ofNat,
        map_ofNat]
    rw [charpoly_lapMatrix_treeT6, hf1, hf2, Fin.prod_univ_six]
    simp only [rs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      map_zero, sub_zero, map_ofNat]; ring
  have hroots_eq :
      Multiset.map (ascLapEigenvalue treeT6) Finset.univ.val =
        Multiset.map rs Finset.univ.val := by
    have h1 := congrArg Polynomial.roots (hchar_eig.symm.trans hchar_roots)
    rwa [roots_prod_X_sub_C_comp, roots_prod_X_sub_C_comp] at h1
  have hsqrt5 : 1 < Real.sqrt 5 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsqrt13 : 3 < Real.sqrt 13 := by
    rw [show (3 : ℝ) = Real.sqrt (3 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)
  rw [lapCountLtOne_def]
  have h1 : (Finset.univ.filter fun i : Fin (Fintype.card (Fin 6)) ↦
      ascLapEigenvalue treeT6 i < 1).card =
      (Multiset.filter (· < 1) (Multiset.map (ascLapEigenvalue treeT6) Finset.univ.val)).card := by
    rw [Multiset.filter_map, Multiset.card_map]; rfl
  have h2 : (Multiset.filter (· < 1) (Multiset.map rs Finset.univ.val)).card =
      (Finset.univ.filter fun x : Fin 6 ↦ rs x < 1).card := by
    rw [Multiset.filter_map, Multiset.card_map]; rfl
  rw [h1, hroots_eq, h2, show (Finset.univ.filter fun x : Fin 6 ↦ rs x < 1) = {0, 2, 4} by
    ext x; fin_cases x <;> simp [rs] <;> linarith]
  decide

/-! ### 5. Forbidden Subtree Characterization for $d = 3k + 1$ (Lemma 3.6) -/

/-- `ContainsSubtreeOverPath T p H ι` asserts that `H` embeds as an induced subgraph of `T`
mapping the path vertices `ι i` onto the vertices `p.getVert i.val` of `p`. -/
def ContainsSubtreeOverPath {U Z : Type*} {d : ℕ} (T : SimpleGraph U) {u v : U}
    (p : T.Walk u v) (H : SimpleGraph Z) (ι : Fin (d + 1) → Z) : Prop :=
  ∃ f : H ↪g T, ∀ i : Fin (d + 1), f (ι i) = p.getVert i.val

/-- Characterization of `ContainsSubtreeOverPath`. -/
@[simp]
theorem containsSubtreeOverPath_iff {U Z : Type*} {d : ℕ} (T : SimpleGraph U) {u v : U}
    (p : T.Walk u v) (H : SimpleGraph Z) (ι : Fin (d + 1) → Z) :
    ContainsSubtreeOverPath T p H ι ↔
      ∃ f : H ↪g T, ∀ i : Fin (d + 1), f (ι i) = p.getVert i.val := Iff.rfl

/-- `ContainsForbiddenF k T p` holds when `T` contains one of (F1)–(F4) containing `p` of length
`3 * k + 1` (Section 3.1, lines 491–495). -/
def ContainsForbiddenF {U : Type*} (k : ℕ) (T : SimpleGraph U) {u v : U} (p : T.Walk u v) : Prop :=
  (∃ (a : ℕ) (_ha1 : 1 ≤ a) (_hak : a ≤ k),
    ContainsSubtreeOverPath T p (forbiddenF1 k a (by omega)) some) ∨
  (∃ (a b : ℕ) (_ha1 : 1 ≤ a) (_hab : a ≤ b) (_hbk : b ≤ k - 1),
    ContainsSubtreeOverPath T p (forbiddenF2 k a b (by omega) (by omega)) (some ∘ some)) ∨
  (∃ (a : ℕ) (_ha1 : 1 ≤ a) (_hak : a ≤ k - 1),
    ContainsSubtreeOverPath T p (forbiddenF3 k a (by omega)) Sum.inl) ∨
  (∃ (a : ℕ) (_ha1 : 1 ≤ a) (_hak : a ≤ k - 1),
    ContainsSubtreeOverPath T p (forbiddenF4 k a (by omega)) Sum.inl)

/-- Characterization of `ContainsForbiddenF`. -/
@[simp]
theorem containsForbiddenF_iff {U : Type*} (k : ℕ) (T : SimpleGraph U) {u v : U}
    (p : T.Walk u v) :
    ContainsForbiddenF k T p ↔
      (∃ (a : ℕ) (_ha1 : 1 ≤ a) (_hak : a ≤ k),
        ContainsSubtreeOverPath T p (forbiddenF1 k a (by omega)) some) ∨
      (∃ (a b : ℕ) (_ha1 : 1 ≤ a) (_hab : a ≤ b) (_hbk : b ≤ k - 1),
        ContainsSubtreeOverPath T p (forbiddenF2 k a b (by omega) (by omega)) (some ∘ some)) ∨
      (∃ (a : ℕ) (_ha1 : 1 ≤ a) (_hak : a ≤ k - 1),
        ContainsSubtreeOverPath T p (forbiddenF3 k a (by omega)) Sum.inl) ∨
      (∃ (a : ℕ) (_ha1 : 1 ≤ a) (_hak : a ≤ k - 1),
        ContainsSubtreeOverPath T p (forbiddenF4 k a (by omega)) Sum.inl) := Iff.rfl

/-- `IsAdmissibleD1CaterpillarOverPath k T p` asserts that `T` is a caterpillar obtained from
the path `p` of length `3 * k + 1` by attaching pendant vertices only at vertices belonging to
some admissible minimum dominating set $V_s$ (`admissibleSetD1 k s`, $1 \le s \le k$). -/
def IsAdmissibleD1CaterpillarOverPath {U : Type*} (k : ℕ) (T : SimpleGraph U) {u v : U}
    (p : T.Walk u v) : Prop :=
  ∃ (s : ℕ), 1 ≤ s ∧ s ≤ k ∧
    ∃ (mult : Fin (3 * k + 2) → ℕ),
      (∀ i : Fin (3 * k + 2), mult i ≠ 0 → i ∈ admissibleSetD1 k s) ∧
      ∃ e : attachPendants (pathGraph (3 * k + 2)) mult ≃g T,
        ∀ i : Fin (3 * k + 2), e (.inl i) = p.getVert i.val

/-- Characterization of `IsAdmissibleD1CaterpillarOverPath`. -/
@[simp]
theorem isAdmissibleD1CaterpillarOverPath_iff {U : Type*} (k : ℕ) (T : SimpleGraph U) {u v : U}
    (p : T.Walk u v) :
    IsAdmissibleD1CaterpillarOverPath k T p ↔
      ∃ (s : ℕ), 1 ≤ s ∧ s ≤ k ∧
        ∃ (mult : Fin (3 * k + 2) → ℕ),
          (∀ i : Fin (3 * k + 2), mult i ≠ 0 → i ∈ admissibleSetD1 k s) ∧
          ∃ e : attachPendants (pathGraph (3 * k + 2)) mult ≃g T,
            ∀ i : Fin (3 * k + 2), e (.inl i) = p.getVert i.val := Iff.rfl

private def treeEmbeddingOfHomInj {U Z : Type*} {H : SimpleGraph Z} {T : SimpleGraph U}
    (hH : H.Connected) (hT : T.IsTree) (f : H →g T) (hf : Function.Injective f) : H ↪g T where
  toFun := f
  inj' := hf
  map_rel_iff' {x y} := by
    classical
    refine ⟨fun hadj ↦ ?_, f.map_rel⟩
    change T.Adj (f x) (f y) at hadj
    obtain ⟨w⟩ := hH x y; let q := w.toPath
    have hedge : (Walk.cons hadj (.nil : T.Walk (f y) (f y))).IsPath := by
      rw [Walk.isPath_def]; simp [hadj.ne]
    have heq : q.1.map f = Walk.cons hadj .nil := by
      rw [hT.uniquePath_eq_of_isPath (q.2.map hf), hT.uniquePath_eq_of_isPath hedge]
    have hlen : q.1.length = 1 := by simpa using congrArg Walk.length heq
    cases hq1 : q.1 with
    | nil => simp [hq1] at hlen
    | cons hxy q' => cases q' with | nil => exact hxy | cons _ _ => simp [hq1] at hlen

private lemma path_getVert_injective {U : Type*} {T : SimpleGraph U} {u v : U} {d : ℕ}
    {p : T.Walk u v} (hp : p.IsPath) (hlen : p.length = d) :
    Function.Injective (fun i : Fin (d + 1) ↦ p.getVert i.val) := by
  intro i j hij
  have hi : i.val < p.support.length := by rw [Walk.length_support, hlen]; exact i.isLt
  have hj : j.val < p.support.length := by rw [Walk.length_support, hlen]; exact j.isLt
  have hget : p.support[i.val]'hi = p.support[j.val]'hj := by
    rw [← Walk.getVert_eq_support_getElem p (by omega),
      ← Walk.getVert_eq_support_getElem p (by omega)]; exact hij
  exact Fin.ext ((List.Nodup.getElem_inj_iff hp.support_nodup).mp hget)

private lemma mem_support_iff_exists_getVert {U : Type*} {T : SimpleGraph U} {u v : U} {d : ℕ}
    {p : T.Walk u v} (hlen : p.length = d) (x : U) :
    x ∈ p.support ↔ ∃ i : Fin (d + 1), p.getVert i.val = x := by
  rw [List.mem_iff_getElem]
  exact ⟨fun ⟨n, hn, h⟩ ↦ ⟨⟨n, by rw [Walk.length_support, hlen] at hn; exact hn⟩,
           (Walk.getVert_eq_support_getElem p (by rw [Walk.length_support] at hn; omega)).trans h⟩,
         fun ⟨i, hi⟩ ↦ ⟨i.val, by rw [Walk.length_support, hlen]; exact i.isLt,
           (Walk.getVert_eq_support_getElem p (by omega)).symm.trans hi⟩⟩

private lemma path_adj_getVert_succ {U : Type*} {T : SimpleGraph U} {u v : U} {d : ℕ}
    {p : T.Walk u v} (hlen : p.length = d) {i j : Fin (d + 1)}
    (hadj : (pathGraph (d + 1)).Adj i j) : T.Adj (p.getVert i.val) (p.getVert j.val) := by
  rw [pathGraph_adj] at hadj
  rcases hadj with h | h
  · rw [← h]; exact p.adj_getVert_succ (by omega)
  · rw [← h]; exact (p.adj_getVert_succ (by omega)).symm

private lemma path_dist_getVert {U : Type*} {T : SimpleGraph U} {u v : U} {d : ℕ}
    (hT : T.IsTree) {p : T.Walk u v} (hp : p.IsPath) (hlen : p.length = d)
    {i j : Fin (d + 1)} (hij : i.val ≤ j.val) :
    T.dist (p.getVert i.val) (p.getVert j.val) = j.val - i.val := by
  classical
  have hdist0 : ∀ m : Fin (d + 1), T.dist u (p.getVert m.val) = m.val := fun m ↦ by
    have hm : p.getVert m.val ∈ p.support := (mem_support_iff_exists_getVert hlen _).mpr ⟨m, rfl⟩
    have hlen_le := Walk.length_takeUntil_le_length p hm
    have hget : p.getVert (p.takeUntil (p.getVert m.val) hm).length = p.getVert m.val := by
      rw [← Walk.getVert_takeUntil hm (le_refl _), Walk.getVert_length]
    have hlen_eq : (p.takeUntil (p.getVert m.val) hm).length = m.val :=
      congrArg Fin.val (path_getVert_injective hp hlen (a₁ := ⟨_, by omega⟩) (a₂ := m) hget)
    rw [← hT.uniquePath_length_eq_dist, ← hT.uniquePath_eq_of_isPath (hp.takeUntil hm), hlen_eq]
  have hj : p.getVert j.val ∈ p.support := (mem_support_iff_exists_getVert hlen _).mpr ⟨j, rfl⟩
  have hmem_ij : p.getVert i.val ∈ (hT.uniquePath u (p.getVert j.val)).support := by
    rw [← hT.uniquePath_eq_of_isPath (hp.takeUntil hj)]
    have hlt : i.val ≤ (p.takeUntil (p.getVert j.val) hj).length := by
      rw [hT.uniquePath_eq_of_isPath (hp.takeUntil hj), hT.uniquePath_length_eq_dist, hdist0 j]
      exact hij
    rw [← Walk.getVert_takeUntil hj hlt]; exact Walk.getVert_mem_support _ _
  have hadd := hT.dist_add_dist_eq_of_mem_uniquePath_support hmem_ij
  rw [hdist0 i, hdist0 j] at hadd; omega

private lemma uniquePath_support_subset_path {U : Type*} {T : SimpleGraph U} {u v : U} {d : ℕ}
    (hT : T.IsTree) {p : T.Walk u v} (hp : p.IsPath) (hlen : p.length = d) (i j : Fin (d + 1)) :
    ∀ x ∈ (hT.uniquePath (p.getVert i.val) (p.getVert j.val)).support, x ∈ p.support := by
  classical
  have hsub : ∀ {a : U} (ha : a ∈ p.support), ∀ z ∈ (hT.uniquePath u a).support, z ∈ p.support := by
    intro a ha; rw [← hT.uniquePath_eq_of_isPath (hp.takeUntil ha)]
    exact fun z hz ↦ Walk.support_takeUntil_subset_support p ha hz
  have hi : p.getVert i.val ∈ p.support := (mem_support_iff_exists_getVert hlen _).mpr ⟨i, rfl⟩
  have hj : p.getVert j.val ∈ p.support := (mem_support_iff_exists_getVert hlen _).mpr ⟨j, rfl⟩
  intro x hx
  have hwalk := hT.uniquePath_eq_of_isPath
    (((hT.uniquePath u (p.getVert i.val)).reverse.append
      (hT.uniquePath u (p.getVert j.val))).toPath.2)
  rw [← hwalk] at hx; have hx' := Walk.support_toPath_subset_support _ hx
  rw [Walk.support_append, List.mem_append] at hx'
  rcases hx' with hxa | hxb
  · rw [Walk.support_reverse, List.mem_reverse] at hxa; exact hsub hi x hxa
  · exact hsub hj x (List.mem_of_mem_tail hxb)

private lemma exists_unique_projection_onto_path {U : Type*} {T : SimpleGraph U}
    {u v : U} {d : ℕ} (hT : T.IsTree) {p : T.Walk u v} (hp : p.IsPath) (hlen : p.length = d)
    (w : U) :
    ∃ i₀ : Fin (d + 1),
      (∀ j : Fin (d + 1), T.dist (p.getVert j.val) w =
        T.dist (p.getVert j.val) (p.getVert i₀.val) + T.dist (p.getVert i₀.val) w) ∧
      (∀ z ∈ (hT.uniquePath (p.getVert i₀.val) w).support,
        z ∈ p.support → z = p.getVert i₀.val) := by
  obtain ⟨i₀, _, himin⟩ :=
    Finset.exists_min_image (Finset.univ : Finset (Fin (d + 1)))
      (fun i ↦ T.dist (p.getVert i.val) w) Finset.univ_nonempty
  have hinter : ∀ z ∈ (hT.uniquePath (p.getVert i₀.val) w).support,
      z ∈ p.support → z = p.getVert i₀.val := fun z hz hzp ↦ by
    by_contra hne; obtain ⟨j, rfl⟩ := (mem_support_iff_exists_getVert hlen z).mp hzp
    have hadd := hT.dist_add_dist_eq_of_mem_uniquePath_support hz
    have h0 : T.dist (p.getVert i₀.val) (p.getVert j.val) ≠ 0 :=
      fun h ↦ hne ((hT.connected _ _).dist_eq_zero_iff.mp h).symm
    have := himin j (Finset.mem_univ j); omega
  refine ⟨i₀, fun j ↦ ?_, hinter⟩
  let q1 := hT.uniquePath (p.getVert j.val) (p.getVert i₀.val)
  let q2 := hT.uniquePath (p.getVert i₀.val) w
  have hpath : (q1.append q2).IsPath := by
    rw [Walk.isPath_def, Walk.support_append, List.nodup_append]
    refine ⟨(hT.uniquePath_isPath _ _).support_nodup,
      (hT.uniquePath_isPath _ _).support_nodup.tail, fun a ha b hb hab ↦ ?_⟩
    subst hab
    have heq := hinter a (List.mem_of_mem_tail hb)
      (uniquePath_support_subset_path hT hp hlen j i₀ a ha)
    subst heq
    have hnodup := (hT.uniquePath_isPath (p.getVert i₀.val) w).support_nodup
    have hcons : q2.support = p.getVert i₀.val :: q2.support.tail := by
      cases q2 <;> simp [Walk.support_cons, Walk.support_nil]
    rw [hcons, List.nodup_cons] at hnodup; exact hnodup.1 hb
  have hlen_eq := congrArg Walk.length (hT.uniquePath_eq_of_isPath hpath)
  rw [Walk.length_append, hT.uniquePath_length_eq_dist, hT.uniquePath_length_eq_dist,
    hT.uniquePath_length_eq_dist] at hlen_eq
  exact hlen_eq.symm

private lemma containsSubtreeOverPath_adjoinLeaf {U : Type*} {T : SimpleGraph U} {u v : U} {d : ℕ}
    (hT : T.IsTree) {p : T.Walk u v} (hp : p.IsPath) (hlen : p.length = d)
    (i₀ : Fin (d + 1)) {w : U} (hw : w ∉ p.support) (hadj : T.Adj (p.getVert i₀.val) w) :
    ContainsSubtreeOverPath T p ((pathGraph (d + 1)).adjoinLeaf i₀) some := by
  let g : (pathGraph (d + 1)).adjoinLeaf i₀ →g T :=
    { toFun := fun | none => w | some i => p.getVert i.val
      map_rel' := by
        intro x y hxy; rcases x with _ | i <;> rcases y with _ | j
        all_goals simp only [SimpleGraph.attachLeaf_adj_none_none,
          SimpleGraph.attachLeaf_adj_none_some, SimpleGraph.attachLeaf_adj_some_none,
          SimpleGraph.attachLeaf_adj_some_some] at hxy
        · subst hxy; exact hadj.symm
        · subst hxy; exact hadj
        · exact path_adj_getVert_succ hlen hxy }
  have hinj : Function.Injective g := fun x y hxy ↦ by
    rcases x with _ | i <;> rcases y with _ | j
    · rfl
    · exact absurd ((mem_support_iff_exists_getVert hlen _).mpr ⟨j, hxy.symm⟩) hw
    · exact absurd ((mem_support_iff_exists_getVert hlen _).mpr ⟨i, hxy⟩) hw
    · exact congrArg some (path_getVert_injective hp hlen hxy)
  exact ⟨treeEmbeddingOfHomInj
    (isTree_attachLeaf (isTree_pathGraph.mpr (Nat.succ_ne_zero d)) i₀).connected hT g hinj,
    fun _ ↦ rfl⟩

private lemma containsSubtreeOverPath_adjoinTwoLeaves {U : Type*} {T : SimpleGraph U} {u v : U}
    {d : ℕ} (hT : T.IsTree) {p : T.Walk u v} (hp : p.IsPath) (hlen : p.length = d)
    (i₁ i₂ : Fin (d + 1)) {w₁ w₂ : U} (hw1 : w₁ ∉ p.support) (hw2 : w₂ ∉ p.support)
    (hwne : w₁ ≠ w₂) (hadj1 : T.Adj (p.getVert i₁.val) w₁) (hadj2 : T.Adj (p.getVert i₂.val) w₂) :
    ContainsSubtreeOverPath T p (((pathGraph (d + 1)).adjoinLeaf i₁).adjoinLeaf (some i₂))
      (some ∘ some) := by
  let g : ((pathGraph (d + 1)).adjoinLeaf i₁).adjoinLeaf (some i₂) →g T :=
    { toFun := fun | none => w₂ | some none => w₁ | some (some i) => p.getVert i.val
      map_rel' := by
        intro x y hxy; rcases x with _ | _ | i <;> rcases y with _ | _ | j
        all_goals simp only [SimpleGraph.attachLeaf_adj_none_none,
          SimpleGraph.attachLeaf_adj_none_some, SimpleGraph.attachLeaf_adj_some_none,
          SimpleGraph.attachLeaf_adj_some_some, Option.some.injEq, reduceCtorEq] at hxy
        · subst hxy; exact hadj2.symm
        · subst hxy; exact hadj1.symm
        · subst hxy; exact hadj2
        · subst hxy; exact hadj1
        · exact path_adj_getVert_succ hlen hxy }
  have hinj : Function.Injective g := fun x y hxy ↦ by
    rcases x with _ | _ | i <;> rcases y with _ | _ | j
    · rfl
    · exact absurd hxy.symm hwne
    · exact absurd ((mem_support_iff_exists_getVert hlen _).mpr ⟨j, hxy.symm⟩) hw2
    · exact absurd hxy hwne
    · rfl
    · exact absurd ((mem_support_iff_exists_getVert hlen _).mpr ⟨j, hxy.symm⟩) hw1
    · exact absurd ((mem_support_iff_exists_getVert hlen _).mpr ⟨i, hxy⟩) hw2
    · exact absurd ((mem_support_iff_exists_getVert hlen _).mpr ⟨i, hxy⟩) hw1
    · exact congrArg (some ∘ some) (path_getVert_injective hp hlen hxy)
  exact ⟨treeEmbeddingOfHomInj (isTree_attachLeaf (isTree_attachLeaf
    (isTree_pathGraph.mpr (Nat.succ_ne_zero d)) i₁) (some i₂)).connected hT g hinj, fun _ ↦ rfl⟩

private lemma containsSubtreeOverPath_bridgeJoin_pathTwo {U : Type*} {T : SimpleGraph U} {u v : U}
    {d : ℕ} (hT : T.IsTree) {p : T.Walk u v} (hp : p.IsPath) (hlen : p.length = d)
    (i₀ : Fin (d + 1)) {w₁ w₂ : U} (hw1 : w₁ ∉ p.support) (hw2 : w₂ ∉ p.support)
    (hwne : w₁ ≠ w₂) (hadj1 : T.Adj (p.getVert i₀.val) w₁) (hadj2 : T.Adj w₁ w₂) :
    ContainsSubtreeOverPath T p (bridgeJoin (pathGraph (d + 1)) (pathGraph 2) i₀ 0) Sum.inl := by
  let g : bridgeJoin (pathGraph (d + 1)) (pathGraph 2) i₀ 0 →g T :=
    { toFun := fun | .inl i => p.getVert i.val | .inr j => if j.val = 0 then w₁ else w₂
      map_rel' := by
        intro x y hxy; rcases x with i | j <;> rcases y with i' | j'
        · rw [bridgeJoin_adj_inl_inl] at hxy; exact path_adj_getVert_succ hlen hxy
        · rw [bridgeJoin_adj_inl_inr] at hxy; rcases hxy with ⟨rfl, rfl⟩; exact hadj1
        · rw [bridgeJoin_adj_inr_inl] at hxy
          rcases hxy with ⟨rfl, rfl⟩; exact hadj1.symm
        · rw [bridgeJoin_adj_inr_inr] at hxy
          fin_cases j <;> fin_cases j'
          · exact absurd hxy (by simp)
          · exact hadj2
          · exact hadj2.symm
          · exact absurd hxy (by simp) }
  have hinj : Function.Injective g := fun x y hxy ↦ by
    rcases x with i | j <;> rcases y with i' | j'
    · exact congrArg Sum.inl (path_getVert_injective hp hlen hxy)
    · fin_cases j'
      · exact absurd ((mem_support_iff_exists_getVert hlen _).mpr ⟨i, hxy⟩) hw1
      · exact absurd ((mem_support_iff_exists_getVert hlen _).mpr ⟨i, hxy⟩) hw2
    · fin_cases j
      · exact absurd ((mem_support_iff_exists_getVert hlen _).mpr ⟨i', hxy.symm⟩) hw1
      · exact absurd ((mem_support_iff_exists_getVert hlen _).mpr ⟨i', hxy.symm⟩) hw2
    · fin_cases j <;> fin_cases j'
      · rfl
      · exact absurd hxy hwne
      · exact absurd hxy.symm hwne
      · rfl
  exact ⟨treeEmbeddingOfHomInj (bridgeJoin_isTree
    (isTree_pathGraph.mpr (Nat.succ_ne_zero d)) (isTree_pathGraph.mpr (by decide)) i₀ 0).connected
    hT g hinj, fun _ ↦ rfl⟩

private lemma notMem_support_of_embedding {U Z : Type*} {T : SimpleGraph U} {H : SimpleGraph Z}
    {u v : U} {d : ℕ} {p : T.Walk u v} (hp_len : p.length = d) {ι : Fin (d + 1) → Z}
    (f : H ↪g T) (hf : ∀ j, f (ι j) = p.getVert j.val) {z : Z} (hz : ∀ j, z ≠ ι j) :
    f z ∉ p.support := fun hmem ↦ by
  obtain ⟨j, hj⟩ := (mem_support_iff_exists_getVert hp_len _).mp hmem
  exact hz j (f.injective (hj.symm.trans (hf j).symm))

private lemma not_containsForbiddenF_of_isAdmissibleD1Caterpillar {U : Type*}
    {T : SimpleGraph U} {k : ℕ} {u v : U} {p : T.Walk u v} (hp_len : p.length = 3 * k + 1)
    (hcat : IsAdmissibleD1CaterpillarOverPath k T p) : ¬ ContainsForbiddenF k T p := by
  intro hforb; obtain ⟨s, hs1, hsk, mult, hmult, e, he⟩ := hcat
  have hsymm_inr : ∀ w : U, w ∉ p.support → ∃ q, e.symm w = .inr q := fun w hw ↦ by
    cases hpre : e.symm w with
    | inl j =>
      exfalso; apply hw
      have := congrArg e hpre; rw [e.apply_symm_apply, he j] at this
      exact (mem_support_iff_exists_getVert hp_len w).mpr ⟨j, this.symm⟩
    | inr q => exact ⟨q, rfl⟩
  have hne_P : ∀ (w : U) (i : Fin (3 * k + 2)),
      w ∉ p.support → T.Adj (p.getVert i.val) w → mult i ≠ 0 := fun w i hwnot hadj ↦ by
    obtain ⟨⟨j, m⟩, hpre⟩ := hsymm_inr w hwnot
    have hadj' : (attachPendants (pathGraph (3 * k + 2)) mult).Adj (.inl i) (.inr ⟨j, m⟩) := by
      rw [← e.map_rel_iff, he i, show e (.inr ⟨j, m⟩) = w by rw [← hpre, e.apply_symm_apply]]
      exact hadj
    rw [attachPendants_adj_inl_inr] at hadj'
    subst hadj'; exact Nat.ne_of_gt (Nat.zero_lt_of_lt m.isLt)
  have hno_adj_out : ∀ a b : U, a ∉ p.support → b ∉ p.support → ¬ T.Adj a b :=
    fun a b ha hb hadj ↦ by
      obtain ⟨qa, hpa⟩ := hsymm_inr a ha; obtain ⟨qb, hpb⟩ := hsymm_inr b hb
      have hadj' : (attachPendants (pathGraph (3 * k + 2)) mult).Adj (.inr qa) (.inr qb) := by
        rw [← e.map_rel_iff, show e (.inr qa) = a by rw [← hpa, e.apply_symm_apply],
          show e (.inr qb) = b by rw [← hpb, e.apply_symm_apply]]; exact hadj
      exact attachPendants_adj_inr_inr _ _ _ _ hadj'
  rcases hforb with
    ⟨a, ha1, hak, f, hf⟩ | ⟨a, b, ha1, hab, hbk, f, hf⟩ |
    ⟨a, ha1, hak, f, hf⟩ | ⟨a, ha1, hak, f, hf⟩
  · have hadj : T.Adj (p.getVert (3 * a - 1)) (f none) := by
      rw [← hf ⟨3 * a - 1, by omega⟩]
      exact f.map_rel_iff.mpr ((SimpleGraph.attachLeaf_adj_some_none _ _ _).mpr rfl)
    have hmem := hmult ⟨3 * a - 1, by omega⟩ (hne_P _ ⟨3 * a - 1, by omega⟩
      (notMem_support_of_embedding hp_len f hf (z := none) fun _ h ↦ by cases h) hadj)
    rw [mem_admissibleSetD1] at hmem; dsimp only at hmem; omega
  · have hadj1 : T.Adj (p.getVert (3 * a)) (f (some none)) := by
      rw [← hf ⟨3 * a, by omega⟩]
      exact f.map_rel_iff.mpr ((SimpleGraph.attachLeaf_adj_some_some _ _ _ _).mpr
        ((SimpleGraph.attachLeaf_adj_some_none _ _ _).mpr rfl))
    have hadj2 : T.Adj (p.getVert (3 * b + 1)) (f none) := by
      rw [← hf ⟨3 * b + 1, by omega⟩]
      exact f.map_rel_iff.mpr ((SimpleGraph.attachLeaf_adj_some_none _ _ _).mpr rfl)
    have hmem1 := hmult ⟨3 * a, by omega⟩ (hne_P _ ⟨3 * a, by omega⟩
      (notMem_support_of_embedding hp_len f hf (z := some none) fun _ h ↦ by cases h) hadj1)
    have hmem2 := hmult ⟨3 * b + 1, by omega⟩ (hne_P _ ⟨3 * b + 1, by omega⟩
      (notMem_support_of_embedding hp_len f hf (z := none) fun _ h ↦ by cases h) hadj2)
    rw [mem_admissibleSetD1] at hmem1 hmem2; dsimp only at hmem1 hmem2; omega
  · exact hno_adj_out _ _
      (notMem_support_of_embedding hp_len f hf (z := .inr 0) fun _ h ↦ by cases h)
      (notMem_support_of_embedding hp_len f hf (z := .inr 1) fun _ h ↦ by cases h)
      (f.map_rel_iff.mpr ((bridgeJoin_adj_inr_inr _ _ _ _ _ _).mpr (by decide)))
  · exact hno_adj_out _ _
      (notMem_support_of_embedding hp_len f hf (z := .inr 0) fun _ h ↦ by cases h)
      (notMem_support_of_embedding hp_len f hf (z := .inr 1) fun _ h ↦ by cases h)
      (f.map_rel_iff.mpr ((bridgeJoin_adj_inr_inr _ _ _ _ _ _).mpr (by decide)))

private lemma proj_eq_of_adj {U : Type*} {T : SimpleGraph U} {u v : U} {d : ℕ}
    (hT : T.IsTree) {p : T.Walk u v} (hp : p.IsPath) (hlen : p.length = d)
    {w : U} (hwnot : w ∉ p.support) {i₀ j : Fin (d + 1)}
    (hdist : T.dist (p.getVert j.val) w =
      T.dist (p.getVert j.val) (p.getVert i₀.val) + T.dist (p.getVert i₀.val) w)
    (hadj : T.Adj (p.getVert j.val) w) : j = i₀ := by
  have hdj := SimpleGraph.dist_eq_one_iff_adj.mpr hadj
  have h0 : T.dist (p.getVert i₀.val) w ≠ 0 := fun h ↦
    hwnot ((mem_support_iff_exists_getVert hlen _).mpr ⟨i₀,
      (hT.connected _ _).dist_eq_zero_iff.mp h⟩)
  have hd0 : T.dist (p.getVert j.val) (p.getVert i₀.val) = 0 := by omega
  exact path_getVert_injective hp hlen ((hT.connected _ _).dist_eq_zero_iff.mp hd0)

private lemma no_adj_outside_path_of_dist1 {U : Type*} {T : SimpleGraph U}
    {u v : U} {d : ℕ} (hT : T.IsTree) {p : T.Walk u v} (hp : p.IsPath) (hlen : p.length = d)
    (hout : ∀ w : U, w ∉ p.support → ∃! i₀ : Fin (d + 1), T.Adj (p.getVert i₀.val) w)
    {a b : U} (ha : a ∉ p.support) (hb : b ∉ p.support) : ¬ T.Adj a b := by
  intro hadj
  obtain ⟨ia, hia, _⟩ := hout a ha; obtain ⟨ib, hib, _⟩ := hout b hb
  have hpa : (Walk.cons hia (Walk.cons hadj .nil)).IsPath := by
    rw [Walk.isPath_def]; simp only [Walk.support_cons, Walk.support_nil, List.nodup_cons,
      List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil,
      and_true]
    exact ⟨⟨hia.ne, fun h ↦ hb ((mem_support_iff_exists_getVert hlen _).mpr ⟨ia, h⟩)⟩, hadj.ne⟩
  have hd_ab : T.dist (p.getVert ia.val) b = 2 := by
    rw [← hT.uniquePath_length_eq_dist, ← hT.uniquePath_eq_of_isPath hpa]; rfl
  obtain ⟨i₀, hdist_i₀, _⟩ := exists_unique_projection_onto_path hT hp hlen b
  have hi0_eq : i₀ = ib := (proj_eq_of_adj hT hp hlen hb (hdist_i₀ ib) hib).symm
  subst hi0_eq
  have h2 := hdist_i₀ ia; rw [hd_ab, SimpleGraph.dist_eq_one_iff_adj.mpr hib] at h2
  have hadj_ab' : T.Adj (p.getVert ia.val) (p.getVert i₀.val) :=
    SimpleGraph.dist_eq_one_iff_adj.mp (by omega)
  have hpb : (Walk.cons hadj_ab' (Walk.cons hib .nil)).IsPath := by
    rw [Walk.isPath_def]; simp only [Walk.support_cons, Walk.support_nil, List.nodup_cons,
      List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil,
      and_true]
    exact ⟨⟨hadj_ab'.ne, fun h ↦ hb ((mem_support_iff_exists_getVert hlen _).mpr ⟨ia, h⟩)⟩, hib.ne⟩
  have heq : Walk.cons hia (Walk.cons hadj .nil) = Walk.cons hadj_ab' (Walk.cons hib .nil) := by
    rw [hT.uniquePath_eq_of_isPath hpa, hT.uniquePath_eq_of_isPath hpb]
  exact ha ((mem_support_iff_exists_getVert hlen _).mpr ⟨i₀,
    (by simpa [Walk.snd] using congrArg Walk.snd heq : a = p.getVert i₀.val).symm⟩)

private lemma path_proj_bounds_of_dist {U : Type*} [Finite U] {T : SimpleGraph U} (hT : T.IsTree)
    {u v : U} {d : ℕ} {p : T.Walk u v} (hp : p.IsPath) (hlen : p.length = d) (hdiam : T.diam = d)
    {w : U} {i₀ : Fin (d + 1)} (hdist_i₀ : ∀ j : Fin (d + 1),
      T.dist (p.getVert j.val) w =
        T.dist (p.getVert j.val) (p.getVert i₀.val) + T.dist (p.getVert i₀.val) w) :
    T.dist (p.getVert i₀.val) w ≤ i₀.val ∧ i₀.val + T.dist (p.getVert i₀.val) w ≤ d := by
  have : Nonempty U := hT.connected.nonempty
  have hle_diam : ∀ a b : U, T.dist a b ≤ d := fun a b ↦
    hdiam ▸ SimpleGraph.dist_le_diam (SimpleGraph.connected_iff_ediam_ne_top.mp hT.connected)
  have hd0 := hdist_i₀ ⟨0, by omega⟩; have hdd := hdist_i₀ ⟨d, by omega⟩
  have h0i := path_dist_getVert hT hp hlen (i := ⟨0, by omega⟩) (j := i₀) (by dsimp; omega)
  have hid := path_dist_getVert hT hp hlen (i := i₀) (j := ⟨d, by omega⟩) (by dsimp; omega)
  dsimp only at hd0 hdd h0i hid
  rw [h0i] at hd0; rw [T.dist_comm (u := p.getVert d) (v := p.getVert i₀.val), hid] at hdd
  have := hle_diam (p.getVert 0) w; have := hle_diam (p.getVert d) w; omega

private lemma dist_one_outside_path_of_not_containsForbiddenF {U : Type*} [Finite U]
    {T : SimpleGraph U} (hT : T.IsTree) {k : ℕ} {u v : U} {p : T.Walk u v}
    (hp : IsDiametralPath T p) (hdiam : T.diam = 3 * k + 1)
    (hdist2 : HasMaxDistFromPathTwo T p) (hnotforb : ¬ ContainsForbiddenF k T p) :
    ∀ w : U, w ∉ p.support → ∃! i₀ : Fin (3 * k + 2), T.Adj (p.getVert i₀.val) w := by
  rw [isDiametralPath_iff] at hp; rw [hasMaxDistFromPathTwo_iff] at hdist2
  have hp_path := hp.1; have hp_len : p.length = 3 * k + 1 := hp.2.1.trans hdiam
  intro w hwnot
  obtain ⟨i₀, hdist_i₀, hinter⟩ := exists_unique_projection_onto_path hT hp_path hp_len w
  have hdw_le2 : T.dist (p.getVert i₀.val) w ≤ 2 := by
    obtain ⟨x, hxp, hdx⟩ := hdist2 w
    obtain ⟨j, rfl⟩ := (mem_support_iff_exists_getVert hp_len x).mp hxp
    have := hdist_i₀ j; rw [T.dist_comm] at hdx; omega
  have hdw_pos : 1 ≤ T.dist (p.getVert i₀.val) w := by
    have h0 : T.dist (p.getVert i₀.val) w ≠ 0 := fun h ↦
      hwnot ((mem_support_iff_exists_getVert hp_len _).mpr ⟨i₀,
        (hT.connected _ _).dist_eq_zero_iff.mp h⟩)
    omega
  have hdw_eq1 : T.dist (p.getVert i₀.val) w = 1 := by
    by_contra hne1; have hdw2 : T.dist (p.getVert i₀.val) w = 2 := by omega
    have hb := path_proj_bounds_of_dist hT hp_path hp_len hdiam hdist_i₀
    let q := hT.uniquePath (p.getVert i₀.val) w
    have hqlen : q.length = 2 := (hT.uniquePath_length_eq_dist _ _).trans hdw2
    cases hq : q with
    | nil => simp [hq] at hqlen
    | cons hadj1 q1 => cases hq1 : q1 with
      | nil => simp [hq, hq1] at hqlen
      | cons hadj2 q2 => cases q2 with
        | nil =>
          rename_i w₁
          have hw1_notP : w₁ ∉ p.support := fun hw1P ↦
            hadj1.ne (hinter w₁ (by change w₁ ∈ q.support; rw [hq]; simp) hw1P).symm
          have hmod3 : i₀.val % 3 = 0 ∨ i₀.val % 3 = 1 ∨ i₀.val % 3 = 2 := by omega
          rcases hmod3 with hm0 | hm1 | hm2
          · let a := i₀.val / 3
            have ha_eq : (⟨3 * a, by omega⟩ : Fin (3 * k + 2)) = i₀ := Fin.ext (by dsimp; omega)
            exact hnotforb (Or.inr (Or.inr (Or.inr ⟨a, by omega, by omega,
              containsSubtreeOverPath_bridgeJoin_pathTwo hT hp_path hp_len ⟨3 * a, by omega⟩
                hw1_notP hwnot hadj2.ne (ha_eq.symm ▸ hadj1) hadj2⟩)))
          · let a := i₀.val / 3
            have ha_eq : (⟨3 * a + 1, by omega⟩ : Fin (3 * k + 2)) = i₀ := Fin.ext (by dsimp; omega)
            exact hnotforb (Or.inr (Or.inr (Or.inl ⟨a, by omega, by omega,
              containsSubtreeOverPath_bridgeJoin_pathTwo hT hp_path hp_len ⟨3 * a + 1, by omega⟩
                hw1_notP hwnot hadj2.ne (ha_eq.symm ▸ hadj1) hadj2⟩)))
          · let a := (i₀.val + 1) / 3
            have ha_eq : (⟨3 * a - 1, by omega⟩ : Fin (3 * k + 2)) = i₀ := Fin.ext (by dsimp; omega)
            exact hnotforb (Or.inl ⟨a, by omega, by omega,
              containsSubtreeOverPath_adjoinLeaf hT hp_path hp_len ⟨3 * a - 1, by omega⟩
                hw1_notP (ha_eq.symm ▸ hadj1)⟩)
        | cons _ _ => simp [hq, hq1] at hqlen
  exact ⟨i₀, SimpleGraph.dist_eq_one_iff_adj.mp hdw_eq1,
    fun j hadj ↦ proj_eq_of_adj hT hp_path hp_len hwnot (hdist_i₀ j) hadj⟩

/-- **Lemma 3.6 (`lem:F-structure`)**: Let $T$ be a finite tree of diameter $d = 3k + 1$ ($k \ge 1$)
with diametral path $P$ such that every vertex of $T$ has distance at most $2$ from $P$. Then $T$ is
a caterpillar whose pendant vertices are attached only at vertices of some admissible set $V_s$
($1 \le s \le k$) if and only if $T$ contains none of (F1)–(F4) as a subtree containing $P$. -/
theorem isAdmissibleD1CaterpillarOverPath_iff_not_containsForbiddenF {U : Type*} [Finite U]
    {T : SimpleGraph U} (hT : T.IsTree) {k : ℕ} (hk : 1 ≤ k)
    {u v : U} {p : T.Walk u v} (hp : IsDiametralPath T p)
    (hdiam : T.diam = 3 * k + 1) (hdist2 : HasMaxDistFromPathTwo T p) :
    IsAdmissibleD1CaterpillarOverPath k T p ↔ ¬ ContainsForbiddenF k T p := by
  classical
  have : Fintype U := Fintype.ofFinite U
  have hp' := (isDiametralPath_iff T p).mp hp
  have hp_path := hp'.1; have hp_len : p.length = 3 * k + 1 := hp'.2.1.trans hdiam
  have hv_inj := path_getVert_injective hp_path hp_len
  refine ⟨not_containsForbiddenF_of_isAdmissibleD1Caterpillar hp_len, fun hnotforb ↦ ?_⟩
  have hout_dist1 := dist_one_outside_path_of_not_containsForbiddenF hT hp hdiam hdist2 hnotforb
  let I : Finset (Fin (3 * k + 2)) :=
    Finset.univ.filter fun i ↦ ∃ w : U, w ∉ p.support ∧ T.Adj (p.getVert i.val) w
  have hI_bounds : ∀ i ∈ I, 1 ≤ i.val ∧ i.val ≤ 3 * k := fun i hi ↦ by
    obtain ⟨w, hwnot, hadj⟩ := (Finset.mem_filter.mp hi).2
    obtain ⟨i₀, hdist_i₀, _⟩ := exists_unique_projection_onto_path hT hp_path hp_len w
    have hi0 : i₀ = i := (proj_eq_of_adj hT hp_path hp_len hwnot (hdist_i₀ i) hadj).symm
    subst hi0
    have hb := path_proj_bounds_of_dist hT hp_path hp_len hdiam hdist_i₀
    rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj] at hb; omega
  have hI_no2 : ∀ i ∈ I, i.val % 3 ≠ 2 := fun i hi hmod2 ↦ by
    have := hI_bounds i hi; obtain ⟨w, hwnot, hadj⟩ := (Finset.mem_filter.mp hi).2
    let a := (i.val + 1) / 3
    have ha_eq : (⟨3 * a - 1, by omega⟩ : Fin (3 * k + 2)) = i := Fin.ext (by dsimp; omega)
    exact hnotforb (Or.inl ⟨a, by omega, by omega,
      containsSubtreeOverPath_adjoinLeaf hT hp_path hp_len ⟨3 * a - 1, by omega⟩
        hwnot (ha_eq.symm ▸ hadj)⟩)
  have hI_ord : ∀ i ∈ I, ∀ j ∈ I, i.val % 3 = 0 → j.val % 3 = 1 → j.val < i.val := by
    intro i hi j hj hm0 hm1; by_contra hle
    have := hI_bounds i hi; have := hI_bounds j hj
    obtain ⟨w₁, hw1, hadj1⟩ := (Finset.mem_filter.mp hi).2
    obtain ⟨w₂, hw2, hadj2⟩ := (Finset.mem_filter.mp hj).2
    have hwne : w₁ ≠ w₂ := fun heq ↦ by
      subst heq; obtain ⟨_, _, huniq⟩ := hout_dist1 w₁ hw1
      have := congrArg Fin.val ((huniq i hadj1).trans (huniq j hadj2).symm); omega
    let a := i.val / 3; let b := j.val / 3
    have ha_eq : (⟨3 * a, by omega⟩ : Fin (3 * k + 2)) = i := Fin.ext (by dsimp; omega)
    have hb_eq : (⟨3 * b + 1, by omega⟩ : Fin (3 * k + 2)) = j := Fin.ext (by dsimp; omega)
    exact hnotforb (Or.inr (Or.inl ⟨a, b, by omega, by omega, by omega,
      containsSubtreeOverPath_adjoinTwoLeaves hT hp_path hp_len
        ⟨3 * a, by omega⟩ ⟨3 * b + 1, by omega⟩ hw1 hw2 hwne
        (ha_eq.symm ▸ hadj1) (hb_eq.symm ▸ hadj2)⟩))
  let I₁ : Finset (Fin (3 * k + 2)) := I.filter fun i ↦ i.val % 3 = 1
  have hexists_s : ∃ s : ℕ, 1 ≤ s ∧ s ≤ k ∧ ∀ i ∈ I, i ∈ admissibleSetD1 k s := by
    by_cases hI1 : I₁.Nonempty
    · obtain ⟨m, hmI1, hmmax⟩ := Finset.exists_max_image I₁ Fin.val hI1
      have hmI := (Finset.mem_filter.mp hmI1).1; have hm1 := (Finset.mem_filter.mp hmI1).2
      have := hI_bounds m hmI
      refine ⟨(m.val + 2) / 3, by omega, by omega, fun i hi ↦ ?_⟩
      have := hI_bounds i hi; have := hI_no2 i hi; rw [mem_admissibleSetD1]
      by_cases hi1 : i.val % 3 = 1
      · left; have := hmmax i (Finset.mem_filter.mpr ⟨hi, hi1⟩); omega
      · right; have := hI_ord i hi m hmI (by omega) hm1; omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hI1
      refine ⟨1, le_refl 1, hk, fun i hi ↦ ?_⟩
      have := hI_bounds i hi; have := hI_no2 i hi
      have hi1 : i.val % 3 ≠ 1 := fun h1 ↦ by
        have : i ∈ I₁ := Finset.mem_filter.mpr ⟨hi, h1⟩
        rw [hI1] at this; exact Finset.notMem_empty i this
      rw [mem_admissibleSetD1]; right; omega
  obtain ⟨s, hs1, hsk, hI_sub⟩ := hexists_s
  let leafFinset (i : Fin (3 * k + 2)) : Finset U :=
    Finset.univ.filter fun w ↦ w ∉ p.support ∧ T.Adj (p.getVert i.val) w
  let mult : Fin (3 * k + 2) → ℕ := fun i ↦ (leafFinset i).card
  have hmult_sub : ∀ i : Fin (3 * k + 2), mult i ≠ 0 → i ∈ admissibleSetD1 k s := fun i hne ↦ by
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne)
    exact hI_sub i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, w, (Finset.mem_filter.mp hw).2⟩)
  let leafEquiv (i : Fin (3 * k + 2)) : Fin (mult i) ≃ {w : U // w ∈ leafFinset i} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe (leafFinset i))).symm
  let toFun : (Fin (3 * k + 2) ⊕ Σ i : Fin (3 * k + 2), Fin (mult i)) → U
    | .inl i => p.getVert i.val
    | .inr ⟨i, m⟩ => (leafEquiv i m).1
  have htoFun_inj : Function.Injective toFun := fun x y hxy ↦ by
    cases x with
    | inl i => cases y with
      | inl _ => exact congrArg Sum.inl (hv_inj hxy)
      | inr q => rcases q with ⟨j, m⟩
                 exact absurd ((mem_support_iff_exists_getVert hp_len _).mpr ⟨i, hxy⟩)
                   (Finset.mem_filter.mp (leafEquiv j m).2).2.1
    | inr q => rcases q with ⟨i, m⟩; cases y with
      | inl j => exact absurd ((mem_support_iff_exists_getVert hp_len _).mpr ⟨j, hxy.symm⟩)
                   (Finset.mem_filter.mp (leafEquiv i m).2).2.1
      | inr q' => rcases q' with ⟨j, m'⟩
                  have h1 := (Finset.mem_filter.mp (leafEquiv i m).2).2
                  have h2 := (Finset.mem_filter.mp (leafEquiv j m').2).2
                  obtain ⟨_, _, huniq⟩ := hout_dist1 (leafEquiv i m).1 h1.1
                  have hij : i = j :=
                    (huniq i h1.2).trans (huniq j (by simpa [toFun, hxy] using h2.2)).symm
                  subst hij; have hm := (leafEquiv i).injective (Subtype.ext hxy); subst hm; rfl
  have htoFun_surj : Function.Surjective toFun := fun w ↦ by
    by_cases hwP : w ∈ p.support
    · obtain ⟨i, hi⟩ := (mem_support_iff_exists_getVert hp_len w).mp hwP; exact ⟨.inl i, hi⟩
    · obtain ⟨i, hadj, _⟩ := hout_dist1 w hwP
      exact ⟨.inr ⟨i, (leafEquiv i).symm ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwP,
        hadj⟩⟩⟩, by simp [toFun]⟩
  let e : attachPendants (pathGraph (3 * k + 2)) mult ≃g T :=
    { Equiv.ofBijective toFun ⟨htoFun_inj, htoFun_surj⟩ with
      map_rel_iff' := by
        intro x y
        change T.Adj (toFun x) (toFun y) ↔ (attachPendants (pathGraph (3 * k + 2)) mult).Adj x y
        cases x with
        | inl i => cases y with
          | inl j =>
            rw [attachPendants_adj_inl_inl]
            refine ⟨fun hadj ↦ ?_, path_adj_getVert_succ hp_len⟩
            have hdist := SimpleGraph.dist_eq_one_iff_adj.mpr hadj
            by_cases hij : i.val ≤ j.val
            · have hd := path_dist_getVert hT hp_path hp_len hij
              rw [hdist] at hd; rw [pathGraph_adj]; left; omega
            · have hd := path_dist_getVert hT hp_path hp_len (i := j) (j := i) (by omega)
              rw [T.dist_comm, hdist] at hd; rw [pathGraph_adj]; right; omega
          | inr q =>
            rcases q with ⟨j, m⟩; rw [attachPendants_adj_inl_inr]
            have hmem := (Finset.mem_filter.mp (leafEquiv j m).2).2
            exact ⟨fun hadj ↦ by obtain ⟨_, _, huniq⟩ := hout_dist1 _ hmem.1
                                 exact (huniq i hadj).trans (huniq j hmem.2).symm,
                   fun h ↦ h ▸ hmem.2⟩
        | inr q => rcases q with ⟨i, m⟩; cases y with
          | inl j =>
            rw [attachPendants_adj_inr_inl]
            have hmem := (Finset.mem_filter.mp (leafEquiv i m).2).2
            exact ⟨fun hadj ↦ by obtain ⟨_, _, huniq⟩ := hout_dist1 _ hmem.1
                                 exact (huniq j hadj.symm).trans (huniq i hmem.2).symm,
                   fun h ↦ h ▸ hmem.2.symm⟩
          | inr q' =>
            rcases q' with ⟨j, m'⟩; simp only [attachPendants_adj_inr_inr, iff_false]
            exact no_adj_outside_path_of_dist1 hT hp_path hp_len hout_dist1
              (Finset.mem_filter.mp (leafEquiv i m).2).2.1
              (Finset.mem_filter.mp (leafEquiv j m').2).2.1 }
  exact ⟨s, hs1, hsk, mult, hmult_sub, e, fun _ ↦ rfl⟩

/-- Any tree satisfying `IsAdmissibleD1CaterpillarOverPath k T p` with diameter `3 * k + 1`
belongs to `IsClassOneExtremalTree T` (bridge for Corollary 3.8). -/
theorem isClassOneExtremalTree_of_isAdmissibleD1CaterpillarOverPath {U : Type*}
    {T : SimpleGraph U} {k : ℕ} {u v : U} {p : T.Walk u v}
    (hdiam : T.diam = 3 * k + 1) (hcat : IsAdmissibleD1CaterpillarOverPath k T p) :
    IsClassOneExtremalTree T := by
  obtain ⟨s, hs1, hsk, mult, hmult, e, _⟩ := hcat
  rw [isClassOneExtremalTree_def]
  let φ : Fin (T.diam + 1) ≃ Fin (3 * k + 2) := finCongr (by omega)
  let D : Finset (Fin (T.diam + 1)) := (admissibleSetD1 k s).map φ.symm.toEmbedding
  let hpathIso : pathGraph (T.diam + 1) ≃g pathGraph (3 * k + 2) :=
    { toEquiv := φ, map_rel_iff' := by intro i j; simp [pathGraph_adj, φ] }
  have hD_min : (pathGraph (T.diam + 1)).IsMinDominatingSet D := by
    have hmin := isMinDominatingSet_admissibleSetD1 (k := k) (s := s) hs1 hsk
    rw [SimpleGraph.isMinDominatingSet_iff, SimpleGraph.isDominatingSet_iff] at hmin ⊢
    refine ⟨fun x hx ↦ ?_, by rw [Finset.card_map, hmin.2, dominationNumber_pathGraph,
      dominationNumber_pathGraph]; omega⟩
    obtain ⟨y, hy, hadj⟩ := hmin.1 (φ x) fun hm ↦ hx (by
      simp only [D, Finset.coe_map, Set.mem_image, Finset.mem_coe, Equiv.coe_toEmbedding]
      exact ⟨φ x, hm, φ.symm_apply_apply x⟩)
    exact ⟨φ.symm y, by simp [D, hy], by rw [← hpathIso.map_rel_iff]; simpa [hpathIso] using hadj⟩
  refine ⟨D, fun i ↦ mult (φ i), hD_min, fun i hi ↦ ?_,
    ⟨e.symm.trans (attachPendantsCongr hpathIso (fun _ ↦ rfl)).symm⟩⟩
  have hmem := hmult (φ i) hi
  have hmemD : i ∈ D := by
    simp only [D, Finset.mem_map, Equiv.coe_toEmbedding]; exact ⟨φ i, hmem, φ.symm_apply_apply i⟩
  rw [mem_admissibleSetD1] at hmem; have hval : (φ i).val = i.val := rfl
  exact ⟨hmemD, by omega, by omega⟩

end Papers.arxiv_2610_06899
