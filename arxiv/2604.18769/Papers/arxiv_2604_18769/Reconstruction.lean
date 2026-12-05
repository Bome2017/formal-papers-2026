module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marc Troyanov, "The Isoperimetric Problem
   in Regular Trees", arXiv:2604.18769, https://arxiv.org/abs/2604.18769. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_18769.FullDomains
public import Papers.arxiv_2604_18769.GluingAndExamples
public import Papers.arxiv_2604_18769.ReconstructionGraph

import Mathlib.Tactic.FinCases

/-!
# Reconstruction Theorem, Literal-ARD Counterexample, and Figure 2 Stems

Section 7.4 (second part) and Section 7.2 Figure 2 stem examples of Marc Troyanov, *The
Isoperimetric Problem in Regular Trees* (`arXiv:2604.18769`, `RegularTrees.tex:1346-1417`,
`1792-1796`, and `1882-1975`), proved under standard Lean axioms on canonical `SimpleGraph`
carriers.

## Main declarations

- **Reconstruction theorem — forward direction and commutative diagram
  (`\label{th.reconstruction}`, `RegularTrees.tex:1882-1975`)**:
  `ReconstructionDatum.two_le_card_reconVertex`,
  `ReconstructionDatum.reconStemProj_comp_reconProj`, `reconstruction_forward`.
- **Reconstruction theorem — converse direction (`RegularTrees.tex:1898, 1957-1960`)**:
  `canonicalReconstructionDatum`, `canonicalReconstructionDatum_iso`, `reconstruction_converse`.
- **Counterexample to literal `\label{def.ARD}` (`RegularTrees.tex:1765-1788`)**:
  `LiteralReconstructionDatum`, `counterexample_literal_ARD`.
- **Remark (`RegularTrees.tex:1792-1796`) and Figure 2 stem examples
  (`RegularTrees.tex:1346-1417`)**:
  `fig2a_reconstruction_remark`, `fig2bStemGraph`, `fig2b_stem_example`.

## Source correspondence

- Figure 2 stems (`RegularTrees.tex:1346-1417`): `fig2a_reconstruction_remark`,
  `fig2bStemGraph`, `fig2b_stem_example`.
- Remark (`RegularTrees.tex:1792-1796`): `fig2a_reconstruction_remark`.
- Theorem (`\label{th.reconstruction}`, `RegularTrees.tex:1882-1961`): `reconstruction_forward`,
  `canonicalReconstructionDatum`, `canonicalReconstructionDatum_iso`, `reconstruction_converse`.
- Commutative diagram (`RegularTrees.tex:1965-1975`): `reconStemProj_comp_reconProj` and the
  commutativity/surjectivity clauses in `reconstruction_forward`.

## Formalization Notes

In Definition `\label{def.ARD}` (`RegularTrees.tex:1765-1788`), omitting the two-vertex
admissibility condition `|F_b| = 2 → deg_{G*}(b) ≤ 1` allows gluing two red neighbors onto the
two vertices of a two-vertex full component, producing an empty core `F_b' = ∅`, a spurious
red--red edge, and a domain whose stem is not isomorphic to `G*`; see
`counterexample_literal_ARD` and `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2604_18769

open SimpleGraph

/-! ### 1. Theorem `\label{th.reconstruction}` — Forward Direction and Commutative Diagram -/

section ForwardReconstruction

variable {W V : Type*} {Gstar : SimpleGraph W} {R B : Set W} {T : SimpleGraph V} {d : ℕ}

/-- Every admissible reconstruction graph has at least two vertices. -/
theorem ReconstructionDatum.two_le_card_reconVertex (D : ReconstructionDatum Gstar R B T d) :
    2 ≤ Nat.card D.ReconVertex := by
  classical
  have _ : Finite D.ReconVertex := D.finite_reconVertex
  by_cases hR : R.Nonempty
  · obtain ⟨x, hxR⟩ := hR
    obtain ⟨b, hbB⟩ := D.isStemDiagram.nonempty_blue
    obtain ⟨v, hvB⟩ := D.reconBranch_nonempty ⟨b, hbB⟩
    have hne : D.reconProj (Sum.inl ⟨x, hxR⟩) ≠ v := fun heq ↦
      Set.disjoint_left.mp (D.reconVertex_partition.2.1 ⟨b, hbB⟩)
        (D.mem_reconRedSet_iff.mpr ⟨⟨x, hxR⟩, rfl⟩) (heq ▸ hvB)
    have hnt : Nontrivial D.ReconVertex := ⟨⟨_, _, hne⟩⟩
    exact Finite.one_lt_card_iff_nontrivial.mpr hnt
  · rw [Set.not_nonempty_iff_eq_empty] at hR
    obtain ⟨b, hbB⟩ := D.isStemDiagram.nonempty_blue
    have hcore_eq : D.coreSet ⟨b, hbB⟩ = D.fullComp ⟨b, hbB⟩ := by
      ext z
      simp only [D.mem_coreSet_iff, Set.mem_range, not_exists, and_iff_left_iff_imp]
      intro _ u _
      have huR : u.1 ∈ R := D.mem_red_of_adj_blue (b := ⟨b, hbB⟩) u.2
      rw [hR] at huR
      exact huR
    have h2 : 2 ≤ (D.coreSet ⟨b, hbB⟩).ncard := hcore_eq ▸ (D.isFullDomain ⟨b, hbB⟩).two_le_ncard
    let _ : Fintype (D.coreSet ⟨b, hbB⟩) := (D.coreSet_isDomain ⟨b, hbB⟩).finite.fintype
    let _ : Fintype D.ReconVertex := Fintype.ofFinite D.ReconVertex
    have hle : Fintype.card (D.coreSet ⟨b, hbB⟩) ≤ Fintype.card D.ReconVertex :=
      Fintype.card_le_of_injective _ (D.reconProj_inj_core ⟨b, hbB⟩)
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] at hle
    rw [Nat.card_eq_fintype_card]
    omega

/-- Explicit formula for the composite projection `π ∘ ω : X → G*` in the commutative diagram
(`RegularTrees.tex:1968-1975`). -/
theorem ReconstructionDatum.reconStemProj_comp_reconProj (D : ReconstructionDatum Gstar R B T d) :
    (∀ x : R, D.reconStemProj (D.reconProj (Sum.inl x)) = x.1) ∧
      (∀ (b : B) (z : D.fullComp b),
        (z.1 ∈ D.coreSet b → D.reconStemProj (D.reconProj (Sum.inr ⟨b, z⟩)) = b.1) ∧
          (∀ (x : W) (h : Gstar.Adj b.1 x), (D.attach b ⟨x, h⟩).1 = z.1 →
            D.reconStemProj (D.reconProj (Sum.inr ⟨b, z⟩)) = x)) := by
  refine ⟨fun x ↦ D.reconStemProj_reconProj_red x, fun b z ↦ ⟨fun hzC ↦ ?_, fun x h hzx ↦ ?_⟩⟩
  · exact D.reconStemProj_of_mem_branch (D.mem_reconBranch_iff.mpr ⟨z, hzC, rfl⟩)
  · have hxR : x ∈ R := D.mem_red_of_adj_blue h
    have heq : D.reconProj (Sum.inr ⟨b, z⟩) = D.reconProj (Sum.inl ⟨x, hxR⟩) :=
      D.reconProj_eq_iff.mpr ((D.reconSetoid_rel_inr_inl b z ⟨x, hxR⟩).mpr ⟨h, hzx⟩)
    rw [heq, D.reconStemProj_reconProj_red ⟨x, hxR⟩]

private def isoConnectedComponentEquiv {A C : Type*} {G : SimpleGraph A} {H : SimpleGraph C}
    (e : G ≃g H) : G.ConnectedComponent ≃ H.ConnectedComponent where
  toFun := Quot.lift (fun a ↦ H.connectedComponentMk (e a))
    (fun _ _ hr ↦ ConnectedComponent.eq.mpr (hr.map e.toHom))
  invFun := Quot.lift (fun c ↦ G.connectedComponentMk (e.symm c))
    (fun _ _ hr ↦ ConnectedComponent.eq.mpr (hr.map e.symm.toHom))
  left_inv c := by
    induction c using ConnectedComponent.ind with
    | h a =>
      change G.connectedComponentMk (e.symm (e a)) = G.connectedComponentMk a
      simp
  right_inv c := by
    induction c using ConnectedComponent.ind with
    | h a =>
      change H.connectedComponentMk (e (e.symm a)) = H.connectedComponentMk a
      simp

private theorem reconProj_fullComp_inj (D : ReconstructionDatum Gstar R B T d) (b : B) :
    Function.Injective (fun z : D.fullComp b ↦ D.reconProj (Sum.inr ⟨b, z⟩)) := by
  intro z₁ z₂ h
  rcases (D.reconSetoid_rel_inr_inr b b z₁ z₂).mp (D.reconProj_eq_iff.mp h) with
    ⟨_, hz⟩ | ⟨_, _, _, hz₁, hz₂⟩
  · exact Subtype.ext hz
  · exact Subtype.ext (hz₁.symm.trans hz₂)

private theorem reconGraph_adj_fullComp_iff (D : ReconstructionDatum Gstar R B T d) (b : B)
    (z₁ z₂ : D.fullComp b) :
    D.reconGraph.Adj (D.reconProj (Sum.inr ⟨b, z₁⟩)) (D.reconProj (Sum.inr ⟨b, z₂⟩)) ↔
      T.Adj z₁.1 z₂.1 := by
  by_cases h₁ : z₁.1 ∈ D.coreSet b <;> by_cases h₂ : z₂.1 ∈ D.coreSet b
  · rw [D.reconGraph_adj_branch_branch h₁ h₂]; simp
  · have h₂' : z₂.1 ∈ Set.range (fun u ↦ (D.attach b u).1) := by
      by_contra hnot; exact h₂ (D.mem_coreSet_iff.mpr ⟨z₂.2, hnot⟩)
    rcases h₂' with ⟨⟨x, hbx⟩, hzx⟩
    dsimp only at hzx
    have hbx' : Gstar.Adj b.1 x := hbx
    have hxR : x ∈ R := D.mem_red_of_adj_blue hbx'
    have heq : D.reconProj (Sum.inr ⟨b, z₂⟩) = D.reconProj (Sum.inl ⟨x, hxR⟩) :=
      D.reconProj_eq_iff.mpr ((D.reconSetoid_rel_inr_inl b z₂ ⟨x, hxR⟩).mpr ⟨hbx', hzx⟩)
    rw [heq, D.reconGraph.adj_comm, D.reconGraph_adj_red_branch ⟨x, hxR⟩ b h₁]
    exact ⟨fun ⟨_, hadj⟩ ↦ (hzx ▸ hadj).symm, fun hadj ↦ ⟨hbx', hzx.symm ▸ hadj.symm⟩⟩
  · have h₁' : z₁.1 ∈ Set.range (fun u ↦ (D.attach b u).1) := by
      by_contra hnot; exact h₁ (D.mem_coreSet_iff.mpr ⟨z₁.2, hnot⟩)
    rcases h₁' with ⟨⟨x, hbx⟩, hzx⟩
    dsimp only at hzx
    have hbx' : Gstar.Adj b.1 x := hbx
    have hxR : x ∈ R := D.mem_red_of_adj_blue hbx'
    have heq : D.reconProj (Sum.inr ⟨b, z₁⟩) = D.reconProj (Sum.inl ⟨x, hxR⟩) :=
      D.reconProj_eq_iff.mpr ((D.reconSetoid_rel_inr_inl b z₁ ⟨x, hxR⟩).mpr ⟨hbx', hzx⟩)
    rw [heq, D.reconGraph_adj_red_branch ⟨x, hxR⟩ b h₂]
    exact ⟨fun ⟨_, hadj⟩ ↦ hzx ▸ hadj, fun hadj ↦ ⟨hbx', hzx.symm ▸ hadj⟩⟩
  · have h₁' : z₁.1 ∈ Set.range (fun u ↦ (D.attach b u).1) := by
      by_contra hnot; exact h₁ (D.mem_coreSet_iff.mpr ⟨z₁.2, hnot⟩)
    have h₂' : z₂.1 ∈ Set.range (fun u ↦ (D.attach b u).1) := by
      by_contra hnot; exact h₂ (D.mem_coreSet_iff.mpr ⟨z₂.2, hnot⟩)
    rcases h₁' with ⟨⟨x₁, hbx₁⟩, hzx₁⟩
    rcases h₂' with ⟨⟨x₂, hbx₂⟩, hzx₂⟩
    dsimp only at hzx₁ hzx₂
    have hbx₁' : Gstar.Adj b.1 x₁ := hbx₁
    have hbx₂' : Gstar.Adj b.1 x₂ := hbx₂
    have hx₁R : x₁ ∈ R := D.mem_red_of_adj_blue hbx₁'
    have hx₂R : x₂ ∈ R := D.mem_red_of_adj_blue hbx₂'
    have heq₁ : D.reconProj (Sum.inr ⟨b, z₁⟩) = D.reconProj (Sum.inl ⟨x₁, hx₁R⟩) :=
      D.reconProj_eq_iff.mpr ((D.reconSetoid_rel_inr_inl b z₁ ⟨x₁, hx₁R⟩).mpr ⟨hbx₁', hzx₁⟩)
    have heq₂ : D.reconProj (Sum.inr ⟨b, z₂⟩) = D.reconProj (Sum.inl ⟨x₂, hx₂R⟩) :=
      D.reconProj_eq_iff.mpr ((D.reconSetoid_rel_inr_inl b z₂ ⟨x₂, hx₂R⟩).mpr ⟨hbx₂', hzx₂⟩)
    rw [heq₁, heq₂, D.reconGraph_adj_red_red ⟨x₁, hx₁R⟩ ⟨x₂, hx₂R⟩]
    constructor
    · intro hx₁₂
      have hx₁₂' : Gstar.Adj x₁ x₂ := hx₁₂
      have hp1 : (Walk.cons hx₁₂' Walk.nil).IsPath :=
        Walk.IsPath.cons Walk.IsPath.nil (by simp [hx₁₂'.ne])
      have hp2 : (Walk.cons hbx₁'.symm (Walk.cons hbx₂' Walk.nil)).IsPath :=
        Walk.IsPath.cons (Walk.IsPath.cons Walk.IsPath.nil (by simp [hbx₂'.ne]))
          (by simp [hbx₁'.ne.symm, hx₁₂'.ne])
      have heqp := (D.isStemDiagram.isTree.isAcyclic.subsingleton_path x₁ x₂).elim
        ⟨Walk.cons hx₁₂' Walk.nil, hp1⟩
        ⟨Walk.cons hbx₁'.symm (Walk.cons hbx₂' Walk.nil), hp2⟩
      have hlen := congrArg (fun q : Gstar.Path x₁ x₂ ↦ q.1.length) heqp
      simp at hlen
    · intro hTadj
      exact absurd hTadj
        (D.attach_image_isIndepSet b ⟨⟨x₁, hbx₁⟩, hzx₁⟩ ⟨⟨x₂, hbx₂⟩, hzx₂⟩ (T.ne_of_adj hTadj))

/-- **Theorem (`\label{th.reconstruction}`, forward direction and commutative diagram,
`RegularTrees.tex:1882-1975`)**:
Given an admissible reconstruction datum `D = (G*, (F_b), (g_b))` in a locally finite `d`-regular
tree `T` (`2 ≤ d`), the reconstructed tree `G = X / ~` embeds via a graph isomorphism `φ` onto a
domain `Ω ⊆ V` with `|Ω| ≥ 2` such that:
- (i) `φ(ω(R)) = R(Ω)`;
- (ii) the components `B_b` and full components `F_b` of `D` map onto `compSet T Ω (eB b)` and
  `fullComp T Ω (eB b)`, with `T[F_b] ≃g T[fullComp T Ω (eB b)]`;
- (iii) `φ` induces a color-preserving stem isomorphism `φstar : G* ≃g Ω*` making the diagram
  `ρ ∘ φ = φ* ∘ π` commute;
- `τ(Ω) = τ*(G*)`, `τ(Ω) + 1 = |B| + |E(G*[R])|`, and `Ω` is optimal iff
  `|B| + |E(G*[R])| ≤ d - 1`. -/
theorem reconstruction_forward [T.LocallyFinite] (hT : T.IsTree) (hreg : T.IsRegularOfDegree d)
    (hd : 2 ≤ d) (D : ReconstructionDatum Gstar R B T d) :
    ∃ (Ω : Set V) (φ : D.reconGraph ≃g T.induce Ω) (eB : B ≃ CompIdx T Ω)
      (φstar : Gstar ≃g stemGraph T Ω),
      IsDomain T Ω ∧ 2 ≤ Ω.ncard ∧
      Subtype.val '' (φ '' D.reconRedSet) = residualBoundary T Ω ∧
      (∀ b : B, compSet T Ω (eB b) = Subtype.val '' (φ '' D.reconBranch b)) ∧
      (∀ b : B, fullComp T Ω (eB b) =
        Subtype.val '' (φ '' {v | ∃ z : D.fullComp b, D.reconProj (Sum.inr ⟨b, z⟩) = v})) ∧
      (∀ b : B, Nonempty (T.induce (D.fullComp b) ≃g T.induce (fullComp T Ω (eB b)))) ∧
      φstar '' R = stemRed T Ω ∧ φstar '' B = stemBlue T Ω ∧
      (∀ v : D.ReconVertex, stemProj T Ω (φ v) = φstar (D.reconStemProj v)) ∧
      tau T Ω = tauStar Gstar R ∧
      tau T Ω + 1 = B.ncard + (Gstar.induce R).edgeSet.ncard ∧
      (IsOptimalDomain T Ω ↔ B.ncard + (Gstar.induce R).edgeSet.ncard ≤ d - 1) := by
  classical
  have _ : Finite D.ReconVertex := D.finite_reconVertex
  let _ : Fintype D.ReconVertex := Fintype.ofFinite D.ReconVertex
  obtain ⟨v₀⟩ := D.reconGraph_connected.nonempty
  obtain ⟨x₀⟩ := hT.connected.nonempty
  obtain ⟨Ω, φ, hΩ, _⟩ := exists_domain_iso_of_isTree (D.reconGraph_isTree hT)
    (D.reconGraph_degree_le hreg) hT hreg v₀ x₀
  have h2 : 2 ≤ Ω.ncard := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_congr φ.toEquiv]
    exact D.two_le_card_reconVertex
  have hdeg_eq : ∀ v : D.ReconVertex, degIn T Ω (φ v).1 = D.reconGraph.degree v := fun v ↦ by
    let _ : Fintype Ω := hΩ.finite.fintype
    rw [degIn_eq_induce_degree (φ v).2, ← φ.degree_eq v]
  -- (i) Residual boundary
  have hmem_res : ∀ v : D.ReconVertex, (φ v).1 ∈ residualBoundary T Ω ↔ v ∈ D.reconRedSet := by
    intro v
    constructor
    · intro hvR
      have hlt : D.reconGraph.degree v < d := by
        rw [← hdeg_eq v]
        exact degIn_lt_of_mem_innerBoundary_of_isRegularOfDegree hreg
          (residualBoundary_subset_innerBoundary T Ω hvR)
      have hge2 : 2 ≤ D.reconGraph.degree v := by
        rw [← hdeg_eq v]
        exact (mem_residualBoundary_iff.mp hvR).2
      rcases D.eq_reconProj_inl_or_inr v with ⟨x, rfl⟩ | ⟨b, z, rfl⟩
      · exact D.mem_reconRedSet_iff.mpr ⟨x, rfl⟩
      · rw [D.reconGraph_degree_branch b z.2] at hlt hge2
        have hzBd : z.1 ∈ T.innerBoundary (D.fullComp b) :=
          (mem_innerBoundary_iff_degIn_lt T (D.coreSet_subset b z.2)).mpr
            (by rw [hreg z.1]; exact hlt)
        have hzRes : z.1 ∈ residualBoundary T (D.fullComp b) :=
          mem_residualBoundary_iff.mpr ⟨hzBd, hge2⟩
        rw [(D.isFullDomain b).residualBoundary_empty] at hzRes
        exact hzRes.elim
    · intro hvR
      rcases D.mem_reconRedSet_iff.mp hvR with ⟨x, rfl⟩
      have hbounds := D.reconGraph_degree_red_bounds x
      have hlt : degIn T Ω (φ (D.reconProj (Sum.inl x))).1 <
          T.degree (φ (D.reconProj (Sum.inl x))).1 := by
        rw [hdeg_eq, hreg]; omega
      exact mem_residualBoundary_iff.mpr
        ⟨(mem_innerBoundary_iff_degIn_lt T (φ _).2).mpr hlt, by rw [hdeg_eq]; exact hbounds.1⟩
  have hred_eq : Subtype.val '' (φ '' D.reconRedSet) = residualBoundary T Ω := by
    ext y
    simp only [Set.mem_image]
    constructor
    · rintro ⟨_, ⟨v, hvR, rfl⟩, rfl⟩
      exact (hmem_res v).mpr hvR
    · intro hyR
      let v := φ.symm ⟨y, residualBoundary_subset T Ω hyR⟩
      have hφv : φ v = ⟨y, residualBoundary_subset T Ω hyR⟩ := φ.apply_symm_apply _
      exact ⟨φ v, ⟨v, (hmem_res v).mp (by rw [hφv]; exact hyR), rfl⟩, congrArg Subtype.val hφv⟩
  -- Equivalence on non-residual components
  have hmem_nr : ∀ v : D.ReconVertex,
      (φ v).1 ∈ nonResidualSet T Ω ↔ v ∈ D.reconRedSetᶜ := fun v ↦ by
    rw [mem_nonResidualSet_iff, Set.mem_compl_iff, hmem_res v]
    exact and_iff_right (φ v).2
  let φ_nr : D.reconGraph.induce D.reconRedSetᶜ ≃g T.induce (nonResidualSet T Ω) :=
    { toEquiv :=
        { toFun := fun v ↦ ⟨(φ v.1).1, (hmem_nr v.1).mpr v.2⟩
          invFun := fun y ↦
            ⟨φ.symm ⟨y.1, nonResidualSet_subset T Ω y.2⟩,
              (hmem_nr _).mp (by simp)⟩
          left_inv := fun v ↦ Subtype.ext (by simp)
          right_inv := fun y ↦ Subtype.ext (by simp) }
      map_rel_iff' := fun {a b} ↦ φ.map_rel_iff }
  let eB : B ≃ CompIdx T Ω := D.reconBranchCompEquiv.trans (isoConnectedComponentEquiv φ_nr)
  -- (ii) Components and full components
  have hcomp_eq : ∀ b : B, compSet T Ω (eB b) = Subtype.val '' (φ '' D.reconBranch b) := by
    intro b
    ext y
    simp only [mem_compSet_iff, Set.mem_image]
    constructor
    · rintro ⟨hyNR, hmk⟩
      let v := φ.symm ⟨y, nonResidualSet_subset T Ω hyNR⟩
      have hφv : φ v = ⟨y, nonResidualSet_subset T Ω hyNR⟩ := φ.apply_symm_apply _
      have hvC : v ∈ D.reconRedSetᶜ := (hmem_nr v).mp (by rw [hφv]; exact hyNR)
      have hmk' : (D.reconGraph.induce D.reconRedSetᶜ).connectedComponentMk ⟨v, hvC⟩ =
          D.reconBranchCompEquiv b := by
        apply (isoConnectedComponentEquiv φ_nr).injective
        change (T.induce (nonResidualSet T Ω)).connectedComponentMk
            ⟨(φ v).1, (hmem_nr v).mpr hvC⟩ = eB b
        have hsub : (⟨(φ v).1, (hmem_nr v).mpr hvC⟩ : nonResidualSet T Ω) = ⟨y, hyNR⟩ :=
          Subtype.ext (congrArg (Subtype.val : Ω → V) hφv)
        rw [hsub, hmk]
      have hvB : v ∈ D.reconBranch b := by
        rw [D.reconBranch_eq_connectedComponents b]
        exact ⟨hvC, hmk'⟩
      exact ⟨φ v, ⟨v, hvB, rfl⟩, congrArg (Subtype.val : Ω → V) hφv⟩
    · rintro ⟨_, ⟨v, hvB, rfl⟩, rfl⟩
      rw [D.reconBranch_eq_connectedComponents b] at hvB
      rcases hvB with ⟨hvC, hmk⟩
      refine ⟨(hmem_nr v).mpr hvC, ?_⟩
      change (isoConnectedComponentEquiv φ_nr)
          ((D.reconGraph.induce D.reconRedSetᶜ).connectedComponentMk ⟨v, hvC⟩) = eB b
      rw [hmk]; rfl
  have hfull_eq : ∀ b : B, fullComp T Ω (eB b) =
      Subtype.val '' (φ '' {v | ∃ z : D.fullComp b, D.reconProj (Sum.inr ⟨b, z⟩) = v}) := by
    intro b
    ext y
    simp only [mem_fullComp_iff, hcomp_eq b, Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro (⟨_, ⟨v, hvB, rfl⟩, rfl⟩ | ⟨hyR, hyOut⟩)
      · rcases D.mem_reconBranch_iff.mp hvB with ⟨z, _, rfl⟩
        exact ⟨φ (D.reconProj (Sum.inr ⟨b, z⟩)), ⟨_, ⟨z, rfl⟩, rfl⟩, rfl⟩
      · rw [← hred_eq] at hyR
        rcases hyR with ⟨_, ⟨v, hvR, rfl⟩, rfl⟩
        rcases D.mem_reconRedSet_iff.mp hvR with ⟨x, rfl⟩
        rcases mem_outerBoundary_iff.mp hyOut with ⟨_, w, hwC, hwy⟩
        rcases hwC with ⟨_, ⟨u, huB, rfl⟩, rfl⟩
        rcases D.mem_reconBranch_iff.mp huB with ⟨z, hzC, rfl⟩
        have hadjG : D.reconGraph.Adj (D.reconProj (Sum.inl x))
            (D.reconProj (Sum.inr ⟨b, z⟩)) := φ.map_rel_iff.mp hwy.symm
        obtain ⟨hbx, _⟩ := (D.reconGraph_adj_red_branch x b hzC).mp hadjG
        let z₀ : D.fullComp b := ⟨(D.attach b ⟨x.1, hbx⟩).1,
          T.innerBoundary_subset _ (D.attach b ⟨x.1, hbx⟩).2⟩
        exact ⟨φ (D.reconProj (Sum.inl x)),
          ⟨_, ⟨z₀, D.reconProj_eq_iff.mpr ((D.reconSetoid_rel_inr_inl b z₀ x).mpr ⟨hbx, rfl⟩)⟩,
            rfl⟩, rfl⟩
    · rintro ⟨_, ⟨v, ⟨z, rfl⟩, rfl⟩, rfl⟩
      by_cases hzC : z.1 ∈ D.coreSet b
      · exact Or.inl ⟨_, ⟨_, D.mem_reconBranch_iff.mpr ⟨z, hzC, rfl⟩, rfl⟩, rfl⟩
      · have hzImg : z.1 ∈ Set.range (fun u ↦ (D.attach b u).1) := by
          by_contra hnot; exact hzC (D.mem_coreSet_iff.mpr ⟨z.2, hnot⟩)
        rcases hzImg with ⟨⟨x, hbx⟩, hzx⟩
        dsimp only at hzx
        have hbx' : Gstar.Adj b.1 x := hbx
        have hxR : x ∈ R := D.mem_red_of_adj_blue hbx'
        have heq : D.reconProj (Sum.inr ⟨b, z⟩) = D.reconProj (Sum.inl ⟨x, hxR⟩) :=
          D.reconProj_eq_iff.mpr ((D.reconSetoid_rel_inr_inl b z ⟨x, hxR⟩).mpr ⟨hbx', hzx⟩)
        have hres_z : (φ (D.reconProj (Sum.inr ⟨b, z⟩))).1 ∈ residualBoundary T Ω :=
          (hmem_res _).mpr (D.mem_reconRedSet_iff.mpr ⟨⟨x, hxR⟩, heq.symm⟩)
        refine Or.inr ⟨hres_z, ?_⟩
        rw [mem_outerBoundary_iff]
        refine ⟨fun hyB ↦ Set.disjoint_left.mp (compSet_disjoint_residualBoundary T Ω (eB b))
          ((hcomp_eq b).symm ▸ hyB) hres_z, ?_⟩
        obtain ⟨w, ⟨hwC, hadjT⟩, _⟩ := D.attach_unique_neighbor_in_core b ⟨x, hbx⟩
        refine ⟨(φ (D.reconProj (Sum.inr ⟨b, ⟨w, D.coreSet_subset b hwC⟩⟩))).1, ?_, ?_⟩
        · exact ⟨_, ⟨_, D.mem_reconBranch_iff.mpr
            ⟨⟨w, D.coreSet_subset b hwC⟩, hwC, rfl⟩, rfl⟩, rfl⟩
        · have hadjG : D.reconGraph.Adj (D.reconProj (Sum.inr ⟨b, ⟨w, D.coreSet_subset b hwC⟩⟩))
              (D.reconProj (Sum.inr ⟨b, z⟩)) := by
            rw [heq, D.reconGraph.adj_comm, D.reconGraph_adj_red_branch ⟨x, hxR⟩ b hwC]
            exact ⟨hbx', hadjT⟩
          exact φ.map_rel_iff.mpr hadjG
  have hfull_iso : ∀ b : B,
      Nonempty (T.induce (D.fullComp b) ≃g T.induce (fullComp T Ω (eB b))) := by
    intro b
    let toF : D.fullComp b → fullComp T Ω (eB b) := fun z ↦
      ⟨(φ (D.reconProj (Sum.inr ⟨b, z⟩))).1, by
        rw [hfull_eq b]; exact ⟨_, ⟨_, ⟨z, rfl⟩, rfl⟩, rfl⟩⟩
    have hbij : Function.Bijective toF := by
      constructor
      · intro z₁ z₂ h
        have hv : (φ (D.reconProj (Sum.inr ⟨b, z₁⟩))).1 = (φ (D.reconProj (Sum.inr ⟨b, z₂⟩))).1 :=
          congrArg (Subtype.val : fullComp T Ω (eB b) → V) h
        exact reconProj_fullComp_inj D b (φ.injective (Subtype.ext hv))
      · rintro ⟨y, hy⟩
        rw [hfull_eq b] at hy
        rcases hy with ⟨_, ⟨_, ⟨z, rfl⟩, rfl⟩, rfl⟩
        exact ⟨z, Subtype.ext rfl⟩
    refine ⟨{ toEquiv := Equiv.ofBijective toF hbij, map_rel_iff' := fun {z₁ z₂} ↦ ?_ }⟩
    change T.Adj (φ (D.reconProj (Sum.inr ⟨b, z₁⟩))).1 (φ (D.reconProj (Sum.inr ⟨b, z₂⟩))).1 ↔
      T.Adj z₁.1 z₂.1
    have hφ_adj : T.Adj (φ (D.reconProj (Sum.inr ⟨b, z₁⟩))).1
        (φ (D.reconProj (Sum.inr ⟨b, z₂⟩))).1 ↔
        D.reconGraph.Adj (D.reconProj (Sum.inr ⟨b, z₁⟩)) (D.reconProj (Sum.inr ⟨b, z₂⟩)) :=
      φ.map_rel_iff
    rw [hφ_adj, reconGraph_adj_fullComp_iff D b z₁ z₂]
  -- (iii) Stem isomorphism `φstar : G* ≃g Ω*`
  let eR : R ≃ residualBoundary T Ω :=
    Equiv.ofBijective
      (fun x : R ↦ ⟨(φ (D.reconProj (Sum.inl x))).1,
        (hmem_res _).mpr (D.mem_reconRedSet_iff.mpr ⟨x, rfl⟩)⟩) <| by
        constructor
        · intro x₁ x₂ h
          have hv : (φ (D.reconProj (Sum.inl x₁))).1 = (φ (D.reconProj (Sum.inl x₂))).1 :=
            congrArg (Subtype.val : residualBoundary T Ω → V) h
          exact D.reconProj_inj_red (φ.injective (Subtype.ext hv))
        · rintro ⟨y, hy⟩
          rw [← hred_eq] at hy
          rcases hy with ⟨_, ⟨v, hvR, rfl⟩, rfl⟩
          rcases D.mem_reconRedSet_iff.mp hvR with ⟨x, rfl⟩
          exact ⟨x, Subtype.ext rfl⟩
  let eRB : R ⊕ B ≃ W :=
    Equiv.ofBijective (Sum.elim Subtype.val Subtype.val) <| by
      constructor
      · intro a b hab
        cases a with
        | inl x =>
          cases b with
          | inl y => exact congrArg Sum.inl (Subtype.ext hab)
          | inr y =>
            change x.1 = y.1 at hab
            exact absurd (hab ▸ y.2) (D.isStemDiagram.notMem_blue_of_mem_red x.2)
        | inr x =>
          cases b with
          | inl y =>
            change x.1 = y.1 at hab
            exact absurd (hab.symm ▸ x.2) (D.isStemDiagram.notMem_blue_of_mem_red y.2)
          | inr y => exact congrArg Sum.inr (Subtype.ext hab)
      · intro w
        rcases D.isStemDiagram.mem_red_or_mem_blue w with hwR | hwB
        · exact ⟨Sum.inl ⟨w, hwR⟩, rfl⟩
        · exact ⟨Sum.inr ⟨w, hwB⟩, rfl⟩
  let φstar_e : W ≃ stemVertex T Ω :=
    eRB.symm.trans ((Equiv.sumCongr eR eB).trans (stemVertexEquiv T Ω).symm)
  have hφstar_red : ∀ x : R, φstar_e x.1 = stemRedEmb T Ω (eR x) := fun x ↦ by
    have hinv : eRB.symm x.1 = Sum.inl x := by
      apply eRB.injective; rw [Equiv.apply_symm_apply]; rfl
    simp [φstar_e, hinv]
  have hφstar_blue : ∀ b : B, φstar_e b.1 = stemBlueEmb T Ω (eB b) := fun b ↦ by
    have hinv : eRB.symm b.1 = Sum.inr b := by
      apply eRB.injective; rw [Equiv.apply_symm_apply]; rfl
    simp [φstar_e, hinv]
  have hrb_adj : ∀ (x : R) (b : B),
      (stemGraph T Ω).Adj (stemRedEmb T Ω (eR x)) (stemBlueEmb T Ω (eB b)) ↔
        Gstar.Adj x.1 b.1 := by
    intro x b
    rw [stemGraph_adj_red_blue]
    constructor
    · rintro ⟨y, hyC, huy⟩
      rw [hcomp_eq b] at hyC
      rcases hyC with ⟨_, ⟨u, huB, rfl⟩, rfl⟩
      rcases D.mem_reconBranch_iff.mp huB with ⟨z, hzC, rfl⟩
      have hadjG : D.reconGraph.Adj (D.reconProj (Sum.inl x)) (D.reconProj (Sum.inr ⟨b, z⟩)) :=
        φ.map_rel_iff.mp huy
      exact ((D.reconGraph_adj_red_branch x b hzC).mp hadjG).choose.symm
    · intro hxb
      obtain ⟨z, ⟨hzC, hadjT⟩, _⟩ := D.attach_unique_neighbor_in_core b ⟨x.1, hxb.symm⟩
      refine ⟨(φ (D.reconProj (Sum.inr ⟨b, ⟨z, D.coreSet_subset b hzC⟩⟩))).1, ?_, ?_⟩
      · rw [hcomp_eq b]
        exact ⟨_, ⟨_, D.mem_reconBranch_iff.mpr
          ⟨⟨z, D.coreSet_subset b hzC⟩, hzC, rfl⟩, rfl⟩, rfl⟩
      · exact φ.map_rel_iff.mpr
          ((D.reconGraph_adj_red_branch x b hzC).mpr ⟨hxb.symm, hadjT⟩)
  let φstar : Gstar ≃g stemGraph T Ω :=
    { toEquiv := φstar_e
      map_rel_iff' := fun {u w} ↦ by
        rcases D.isStemDiagram.mem_red_or_mem_blue u with huR | huB <;>
          rcases D.isStemDiagram.mem_red_or_mem_blue w with hwR | hwB
        · change (stemGraph T Ω).Adj (φstar_e (⟨u, huR⟩ : R).1) (φstar_e (⟨w, hwR⟩ : R).1) ↔ _
          rw [hφstar_red, hφstar_red, stemGraph_adj_red_red]
          change T.Adj (φ (D.reconProj (Sum.inl ⟨u, huR⟩))).1
            (φ (D.reconProj (Sum.inl ⟨w, hwR⟩))).1 ↔ Gstar.Adj u w
          have hφ_adj : T.Adj (φ (D.reconProj (Sum.inl ⟨u, huR⟩))).1
              (φ (D.reconProj (Sum.inl ⟨w, hwR⟩))).1 ↔
              D.reconGraph.Adj (D.reconProj (Sum.inl ⟨u, huR⟩))
                (D.reconProj (Sum.inl ⟨w, hwR⟩)) := φ.map_rel_iff
          rw [hφ_adj, D.reconGraph_adj_red_red]
        · change (stemGraph T Ω).Adj (φstar_e (⟨u, huR⟩ : R).1) (φstar_e (⟨w, hwB⟩ : B).1) ↔ _
          rw [hφstar_red, hφstar_blue, hrb_adj]
        · change (stemGraph T Ω).Adj (φstar_e (⟨u, huB⟩ : B).1) (φstar_e (⟨w, hwR⟩ : R).1) ↔ _
          rw [hφstar_blue, hφstar_red, (stemGraph T Ω).adj_comm, Gstar.adj_comm, hrb_adj]
        · change (stemGraph T Ω).Adj (φstar_e (⟨u, huB⟩ : B).1) (φstar_e (⟨w, hwB⟩ : B).1) ↔ _
          rw [hφstar_blue, hφstar_blue]
          exact ⟨fun h ↦ absurd h (stemGraph_not_adj_blue_blue T Ω _ _),
            fun h ↦ absurd h (D.isStemDiagram.isIndepSet_blue huB hwB (Gstar.ne_of_adj h))⟩ }
  have himgR : φstar '' R = stemRed T Ω := by
    ext s
    rw [← range_stemRedEmb_eq_stemRed]
    simp only [Set.mem_image, Set.mem_range]
    constructor
    · rintro ⟨u, huR, rfl⟩
      exact ⟨eR ⟨u, huR⟩, (hφstar_red ⟨u, huR⟩).symm⟩
    · rintro ⟨y, rfl⟩
      exact ⟨(eR.symm y).1, (eR.symm y).2, by
        change φstar_e (eR.symm y).1 = stemRedEmb T Ω y
        rw [hφstar_red, Equiv.apply_symm_apply]⟩
  have himgB : φstar '' B = stemBlue T Ω := by
    ext s
    rw [← range_stemBlueEmb_eq_stemBlue]
    simp only [Set.mem_image, Set.mem_range]
    constructor
    · rintro ⟨u, huB, rfl⟩
      exact ⟨eB ⟨u, huB⟩, (hφstar_blue ⟨u, huB⟩).symm⟩
    · rintro ⟨c, rfl⟩
      exact ⟨(eB.symm c).1, (eB.symm c).2, by
        change φstar_e (eB.symm c).1 = stemBlueEmb T Ω c
        rw [hφstar_blue, Equiv.apply_symm_apply]⟩
  have hcomm : ∀ v : D.ReconVertex, stemProj T Ω (φ v) = φstar (D.reconStemProj v) := by
    intro v
    rcases D.eq_reconProj_inl_or_inr v with ⟨x, rfl⟩ | ⟨b, z, rfl⟩
    · rw [D.reconStemProj_reconProj_red x]
      change stemProj T Ω (φ (D.reconProj (Sum.inl x))) = φstar_e x.1
      rw [hφstar_red x, stemRedEmb_apply]
      rfl
    · rw [D.reconStemProj_reconProj_core b z]
      change stemProj T Ω (φ (D.reconProj (Sum.inr ⟨b, ⟨z.1, D.coreSet_subset b z.2⟩⟩))) =
        φstar_e b.1
      rw [hφstar_blue b, stemProj_eq_stemBlueEmb_iff, hcomp_eq b]
      exact ⟨_, ⟨_, D.mem_reconBranch_iff.mpr
        ⟨⟨z.1, D.coreSet_subset b z.2⟩, z.2, rfl⟩, rfl⟩, rfl⟩
  have htau : tau T Ω = tauStar Gstar R := by
    rw [← tauStar_stemGraph_eq_tau hT hΩ h2, ← himgR, Iso.tauStar_image φstar R]
  have hgc : tau T Ω + 1 = B.ncard + (Gstar.induce R).edgeSet.ncard := by
    rw [htau, lem_graphcount D.isStemDiagram]
  have hopt : IsOptimalDomain T Ω ↔ B.ncard + (Gstar.induce R).edgeSet.ncard ≤ d - 1 := by
    rw [isOptimalDomain_iff_tau_le hT hreg hd hΩ h2]
    omega
  exact ⟨Ω, φ, eB, φstar, hΩ, h2, hred_eq, hcomp_eq, hfull_eq, hfull_iso, himgR, himgB, hcomm,
    htau, hgc, hopt⟩

end ForwardReconstruction

/-! ### 2. Theorem `\label{th.reconstruction}` — Converse Direction -/

section ConverseReconstruction

variable {V : Type*}

private noncomputable def stemBlueToComp (T : SimpleGraph V) (Ω : Set V) :
    stemBlue T Ω ≃ CompIdx T Ω :=
  (Equiv.ofBijective
    (fun c : CompIdx T Ω ↦ ⟨stemBlueEmb T Ω c, stemBlueEmb_mem_stemBlue T Ω c⟩) <| by
      constructor
      · intro c₁ c₂ h
        exact stemBlueEmb_injective T Ω (congrArg Subtype.val h)
      · rintro ⟨w, hw⟩
        rw [← range_stemBlueEmb_eq_stemBlue] at hw
        rcases hw with ⟨c, rfl⟩
        exact ⟨c, rfl⟩).symm

private theorem stemBlueEmb_stemBlueToComp (T : SimpleGraph V) (Ω : Set V) (b : stemBlue T Ω) :
    stemBlueEmb T Ω (stemBlueToComp T Ω b) = b.1 :=
  congrArg Subtype.val ((stemBlueToComp T Ω).symm_apply_apply b)

private noncomputable def stemRedToRes (T : SimpleGraph V) (Ω : Set V) :
    stemRed T Ω ≃ residualBoundary T Ω :=
  (Equiv.ofBijective
    (fun x : residualBoundary T Ω ↦ ⟨stemRedEmb T Ω x, stemRedEmb_mem_stemRed T Ω x⟩) <| by
      constructor
      · intro x₁ x₂ h
        exact stemRedEmb_injective T Ω (congrArg Subtype.val h)
      · rintro ⟨w, hw⟩
        rw [← range_stemRedEmb_eq_stemRed] at hw
        rcases hw with ⟨x, rfl⟩
        exact ⟨x, rfl⟩).symm

private theorem stemRedEmb_stemRedToRes (T : SimpleGraph V) (Ω : Set V) (r : stemRed T Ω) :
    stemRedEmb T Ω (stemRedToRes T Ω r) = r.1 :=
  congrArg Subtype.val ((stemRedToRes T Ω).symm_apply_apply r)

/-- The canonical admissible reconstruction datum associated to any domain `Ω` (`|Ω| ≥ 2`) in a
locally finite `d`-regular tree `T` (`2 ≤ d`), using its stem `Ω*`, its full components `F_c`, and
the natural boundary inclusions (`RegularTrees.tex:1898, 1957-1960`). -/
noncomputable def canonicalReconstructionDatum {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) {d : ℕ} (hreg : T.IsRegularOfDegree d) (hd : 2 ≤ d)
    {Ω : Set V} (hΩ : IsDomain T Ω) (h2 : 2 ≤ Ω.ncard) :
    ReconstructionDatum (stemGraph T Ω) (stemRed T Ω) (stemBlue T Ω) T d where
  isStemDiagram := stemGraph_isStemDiagram hT hreg hd hΩ h2
  red_degree_le w hw := by
    rw [← range_stemRedEmb_eq_stemRed] at hw
    rcases hw with ⟨x, rfl⟩
    rw [stemGraph_ncard_neighborSet_red hT hΩ x.2]
    have hlt := degIn_lt_of_mem_innerBoundary_of_isRegularOfDegree hreg
      (residualBoundary_subset_innerBoundary T Ω x.2)
    omega
  fullComp b := fullComp T Ω (stemBlueToComp T Ω b)
  isFullDomain b := fullComp_isFullDomain hT hΩ h2 (stemBlueToComp T Ω b)
  attach b u :=
    let hstem := stemGraph_isStemDiagram hT hreg hd hΩ h2
    have huR : u.1 ∈ stemRed T Ω :=
      (hstem.mem_red_or_mem_blue u.1).resolve_right fun huB ↦
        hstem.isIndepSet_blue b.2 huB ((stemGraph T Ω).ne_of_adj u.2) u.2
    let x := stemRedToRes T Ω ⟨u.1, huR⟩
    have hadj :
        (stemGraph T Ω).Adj (stemRedEmb T Ω x) (stemBlueEmb T Ω (stemBlueToComp T Ω b)) := by
      rw [stemRedEmb_stemRedToRes, stemBlueEmb_stemBlueToComp]
      exact u.2.symm
    have hxOut : x.1 ∈ T.outerBoundary (compSet T Ω (stemBlueToComp T Ω b)) :=
      (stemGraph_adj_red_blue_iff_mem_outerBoundary x (stemBlueToComp T Ω b)).mp hadj
    ⟨x.1, leafBoundary_subset_innerBoundary T _
      (mem_leafBoundary_fullComp_of_mem_residual hT hreg hd hΩ (stemBlueToComp T Ω b)
        ⟨x.2, hxOut⟩)⟩
  attach_injective b u₁ u₂ heq := by
    have hstem := stemGraph_isStemDiagram hT hreg hd hΩ h2
    have h1R : u₁.1 ∈ stemRed T Ω :=
      (hstem.mem_red_or_mem_blue u₁.1).resolve_right fun hB ↦
        hstem.isIndepSet_blue b.2 hB ((stemGraph T Ω).ne_of_adj u₁.2) u₁.2
    have h2R : u₂.1 ∈ stemRed T Ω :=
      (hstem.mem_red_or_mem_blue u₂.1).resolve_right fun hB ↦
        hstem.isIndepSet_blue b.2 hB ((stemGraph T Ω).ne_of_adj u₂.2) u₂.2
    have hval : (stemRedToRes T Ω ⟨u₁.1, h1R⟩).1 = (stemRedToRes T Ω ⟨u₂.1, h2R⟩).1 :=
      congrArg (Subtype.val : T.innerBoundary (fullComp T Ω (stemBlueToComp T Ω b)) → V) heq
    have hred : (⟨u₁.1, h1R⟩ : stemRed T Ω) = ⟨u₂.1, h2R⟩ :=
      (stemRedToRes T Ω).injective (Subtype.ext hval)
    exact Subtype.ext (congrArg (Subtype.val : stemRed T Ω → stemVertex T Ω) hred)
  two_vertex_deg_le_one b hcard2 := by
    let c := stemBlueToComp T Ω b
    have hcard2' : (fullComp T Ω c).ncard = 2 := hcard2
    have hdisj :
        Disjoint (compSet T Ω c) (residualBoundary T Ω ∩ T.outerBoundary (compSet T Ω c)) :=
      (compSet_disjoint_residualBoundary T Ω c).mono_right Set.inter_subset_left
    have hsum : (compSet T Ω c).ncard +
        (residualBoundary T Ω ∩ T.outerBoundary (compSet T Ω c)).ncard =
        (fullComp T Ω c).ncard := by
      rw [← Set.ncard_union_eq hdisj (compSet_finite hΩ c)
        ((finite_residualBoundary hΩ).inter_of_left _), fullComp_def]
    have hpos : 1 ≤ (compSet T Ω c).ncard :=
      (compSet_nonempty T Ω c).ncard_pos (compSet_finite hΩ c)
    have hdeg : ((stemGraph T Ω).neighborSet b.1).ncard =
        (residualBoundary T Ω ∩ T.outerBoundary (compSet T Ω c)).ncard := by
      rw [← stemBlueEmb_stemBlueToComp T Ω b]
      exact stemGraph_ncard_neighborSet_blue T Ω c
    omega

/-- **Theorem (`\label{th.reconstruction}`, converse isomorphism, `RegularTrees.tex:1957-1960`)**:
Applying the quotient construction to `canonicalReconstructionDatum` recovers `T.induce Ω` up to
graph isomorphism. -/
theorem canonicalReconstructionDatum_iso {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) {d : ℕ} (hreg : T.IsRegularOfDegree d) (hd : 2 ≤ d)
    {Ω : Set V} (hΩ : IsDomain T Ω) (h2 : 2 ≤ Ω.ncard) :
    Nonempty ((canonicalReconstructionDatum hT hreg hd hΩ h2).reconGraph ≃g T.induce Ω) := by
  let D := canonicalReconstructionDatum hT hreg hd hΩ h2
  have hatt_val : ∀ (b : stemBlue T Ω) (r : stemRed T Ω) (h : (stemGraph T Ω).Adj b.1 r.1),
      (D.attach b ⟨r.1, h⟩).1 = (stemRedToRes T Ω r).1 := fun _ _ _ ↦ rfl
  have hcore_eq : ∀ b : stemBlue T Ω, D.coreSet b = compSet T Ω (stemBlueToComp T Ω b) := by
    intro b
    let c := stemBlueToComp T Ω b
    ext z
    simp only [D.mem_coreSet_iff, Set.mem_range, not_exists]
    change z ∈ fullComp T Ω c ∧ (∀ u : (stemGraph T Ω).neighborSet b.1, (D.attach b u).1 ≠ z) ↔
      z ∈ compSet T Ω c
    constructor
    · rintro ⟨hzF, hnot⟩
      rcases mem_fullComp_iff.mp hzF with hzB | ⟨hzR, hzOut⟩
      · exact hzB
      · have hadj : (stemGraph T Ω).Adj b.1 (stemRedEmb T Ω ⟨z, hzR⟩) := by
          rw [← stemBlueEmb_stemBlueToComp T Ω b, (stemGraph T Ω).adj_comm]
          exact (stemGraph_adj_red_blue_iff_mem_outerBoundary ⟨z, hzR⟩ c).mpr hzOut
        have heq : (D.attach b ⟨stemRedEmb T Ω ⟨z, hzR⟩, hadj⟩).1 = z := by
          have hr : stemRedToRes T Ω ⟨stemRedEmb T Ω ⟨z, hzR⟩, stemRedEmb_mem_stemRed T Ω _⟩ =
              ⟨z, hzR⟩ := by
            apply (stemRedToRes T Ω).symm.injective
            rw [Equiv.symm_apply_apply]; rfl
          exact congrArg Subtype.val hr
        exact absurd heq (hnot ⟨stemRedEmb T Ω ⟨z, hzR⟩, hadj⟩)
    · intro hzB
      refine ⟨mem_fullComp_iff.mpr (Or.inl hzB), fun u heq ↦ ?_⟩
      have huR : u.1 ∈ stemRed T Ω := D.mem_red_of_adj_blue u.2
      have hxR : (D.attach b u).1 ∈ residualBoundary T Ω := (stemRedToRes T Ω ⟨u.1, huR⟩).2
      exact Set.disjoint_left.mp (compSet_disjoint_residualBoundary T Ω c) hzB (heq ▸ hxR)
  let raw : D.ReconDisjointVertex → Ω := fun u ↦
    match u with
    | Sum.inl r => ⟨(stemRedToRes T Ω r).1, residualBoundary_subset T Ω (stemRedToRes T Ω r).2⟩
    | Sum.inr ⟨b, z⟩ => ⟨z.1, fullComp_subset T Ω (stemBlueToComp T Ω b) z.2⟩
  let f : D.ReconVertex → Ω :=
    Quotient.lift raw fun u v hr ↦ by
      cases u with
      | inl r₁ =>
        cases v with
        | inl r₂ =>
          have h := (D.reconSetoid_rel_inl_inl r₁ r₂).mp hr
          subst h; rfl
        | inr q =>
          rcases q with ⟨b, z⟩
          rcases (D.reconSetoid_rel_inl_inr r₁ b z).mp hr with ⟨hbr, hzr⟩
          exact Subtype.ext ((hatt_val b r₁ hbr).symm.trans hzr)
      | inr p =>
        rcases p with ⟨b₁, z₁⟩
        cases v with
        | inl r₂ =>
          rcases (D.reconSetoid_rel_inr_inl b₁ z₁ r₂).mp hr with ⟨hbr, hzr⟩
          exact Subtype.ext (hzr.symm.trans (hatt_val b₁ r₂ hbr))
        | inr q =>
          rcases q with ⟨b₂, z₂⟩
          rcases (D.reconSetoid_rel_inr_inr b₁ b₂ z₁ z₂).mp hr with
            ⟨_, hz⟩ | ⟨w, h₁, h₂, hz₁, hz₂⟩
          · exact Subtype.ext hz
          · have hwR : w ∈ stemRed T Ω := D.mem_red_of_adj_blue h₁
            have h1' : (D.attach b₁ ⟨w, h₁⟩).1 = (stemRedToRes T Ω ⟨w, hwR⟩).1 :=
              hatt_val b₁ ⟨w, hwR⟩ h₁
            have h2' : (D.attach b₂ ⟨w, h₂⟩).1 = (stemRedToRes T Ω ⟨w, hwR⟩).1 :=
              hatt_val b₂ ⟨w, hwR⟩ h₂
            exact Subtype.ext (hz₁.symm.trans (h1'.trans (h2'.symm.trans hz₂)))
  have hf_mk : ∀ u : D.ReconDisjointVertex, f (D.reconProj u) = raw u := fun u ↦ by
    rw [D.reconProj_def]; rfl
  have hf_bij : Function.Bijective f := by
    constructor
    · intro u v heq
      have hval : (f u).1 = (f v).1 := congrArg Subtype.val heq
      rcases D.eq_reconProj_inl_or_inr u with ⟨r₁, rfl⟩ | ⟨b₁, z₁, rfl⟩ <;>
        rcases D.eq_reconProj_inl_or_inr v with ⟨r₂, rfl⟩ | ⟨b₂, z₂, rfl⟩
      · rw [hf_mk, hf_mk] at hval; dsimp only [raw] at hval
        rw [(stemRedToRes T Ω).injective (Subtype.ext hval)]
      · rw [hf_mk, hf_mk] at hval; dsimp only [raw] at hval
        have hz₂C : z₂.1 ∈ compSet T Ω (stemBlueToComp T Ω b₂) := by
          rw [← hcore_eq b₂]; exact z₂.2
        exact absurd (hval ▸ (stemRedToRes T Ω r₁).2)
          (Set.disjoint_left.mp (compSet_disjoint_residualBoundary T Ω _) hz₂C)
      · rw [hf_mk, hf_mk] at hval; dsimp only [raw] at hval
        have hz₁C : z₁.1 ∈ compSet T Ω (stemBlueToComp T Ω b₁) := by
          rw [← hcore_eq b₁]; exact z₁.2
        exact absurd (hval.symm ▸ (stemRedToRes T Ω r₂).2)
          (Set.disjoint_left.mp (compSet_disjoint_residualBoundary T Ω _) hz₁C)
      · rw [hf_mk, hf_mk] at hval; dsimp only [raw] at hval
        have hz₁C : z₁.1 ∈ compSet T Ω (stemBlueToComp T Ω b₁) := by
          rw [← hcore_eq b₁]; exact z₁.2
        have hz₂C : z₂.1 ∈ compSet T Ω (stemBlueToComp T Ω b₂) := by
          rw [← hcore_eq b₂]; exact z₂.2
        have hb : b₁ = b₂ := by
          by_contra hne
          have hcne : stemBlueToComp T Ω b₁ ≠ stemBlueToComp T Ω b₂ :=
            (stemBlueToComp T Ω).injective.ne hne
          exact Set.disjoint_left.mp (compSet_pairwiseDisjoint T Ω hcne) hz₁C (hval ▸ hz₂C)
        subst hb
        have hz : (⟨z₁.1, D.coreSet_subset b₁ z₁.2⟩ : D.fullComp b₁) =
            ⟨z₂.1, D.coreSet_subset b₁ z₂.2⟩ := Subtype.ext hval
        rw [hz]
    · rintro ⟨x, hxΩ⟩
      have hxU : x ∈ residualBoundary T Ω ∪ ⋃ c : CompIdx T Ω, compSet T Ω c :=
        (domain_eq_residual_union_compSet T Ω) ▸ hxΩ
      rcases hxU with hxR | hxC
      · refine ⟨D.reconProj (Sum.inl ((stemRedToRes T Ω).symm ⟨x, hxR⟩)), Subtype.ext ?_⟩
        rw [hf_mk]
        change (stemRedToRes T Ω ((stemRedToRes T Ω).symm ⟨x, hxR⟩)).1 = x
        simp
      · rcases Set.mem_iUnion.mp hxC with ⟨c, hxc⟩
        let b := (stemBlueToComp T Ω).symm c
        have hxB : x ∈ compSet T Ω (stemBlueToComp T Ω b) := by simpa [b] using hxc
        refine ⟨D.reconProj (Sum.inr ⟨b, ⟨x, mem_fullComp_iff.mpr (Or.inl hxB)⟩⟩), Subtype.ext ?_⟩
        rw [hf_mk]
  refine ⟨{ toEquiv := Equiv.ofBijective f hf_bij, map_rel_iff' := fun {u v} ↦ ?_ }⟩
  rcases D.eq_reconProj_inl_or_inr u with ⟨r₁, rfl⟩ | ⟨b₁, z₁, rfl⟩ <;>
    rcases D.eq_reconProj_inl_or_inr v with ⟨r₂, rfl⟩ | ⟨b₂, z₂, rfl⟩
  · change T.Adj (f (D.reconProj (Sum.inl r₁))).1 (f (D.reconProj (Sum.inl r₂))).1 ↔ _
    rw [hf_mk, hf_mk, D.reconGraph_adj_red_red r₁ r₂, ← stemRedEmb_stemRedToRes T Ω r₁,
      ← stemRedEmb_stemRedToRes T Ω r₂, stemGraph_adj_red_red]
  · change T.Adj (f (D.reconProj (Sum.inl r₁))).1
      (f (D.reconProj (Sum.inr ⟨b₂, ⟨z₂.1, D.coreSet_subset b₂ z₂.2⟩⟩))).1 ↔ _
    rw [hf_mk, hf_mk, D.reconGraph_adj_red_branch r₁ b₂ z₂.2]
    constructor
    · intro hadjT
      have hadjS : (stemGraph T Ω).Adj r₁.1 b₂.1 := by
        rw [← stemRedEmb_stemRedToRes T Ω r₁, ← stemBlueEmb_stemBlueToComp T Ω b₂,
          stemGraph_adj_red_blue]
        exact ⟨z₂.1, by rw [← hcore_eq b₂]; exact z₂.2, hadjT⟩
      exact ⟨hadjS.symm, by rw [hatt_val b₂ r₁ hadjS.symm]; exact hadjT⟩
    · rintro ⟨hbr, hadjT⟩
      rwa [hatt_val b₂ r₁ hbr] at hadjT
  · change T.Adj (f (D.reconProj (Sum.inr ⟨b₁, ⟨z₁.1, D.coreSet_subset b₁ z₁.2⟩⟩))).1
      (f (D.reconProj (Sum.inl r₂))).1 ↔ _
    rw [hf_mk, hf_mk, D.reconGraph.adj_comm, D.reconGraph_adj_red_branch r₂ b₁ z₁.2, T.adj_comm]
    constructor
    · intro hadjT
      have hadjS : (stemGraph T Ω).Adj r₂.1 b₁.1 := by
        rw [← stemRedEmb_stemRedToRes T Ω r₂, ← stemBlueEmb_stemBlueToComp T Ω b₁,
          stemGraph_adj_red_blue]
        exact ⟨z₁.1, by rw [← hcore_eq b₁]; exact z₁.2, hadjT⟩
      exact ⟨hadjS.symm, by rw [hatt_val b₁ r₂ hadjS.symm]; exact hadjT⟩
    · rintro ⟨hbr, hadjT⟩
      rwa [hatt_val b₁ r₂ hbr] at hadjT
  · change T.Adj (f (D.reconProj (Sum.inr ⟨b₁, ⟨z₁.1, D.coreSet_subset b₁ z₁.2⟩⟩))).1
      (f (D.reconProj (Sum.inr ⟨b₂, ⟨z₂.1, D.coreSet_subset b₂ z₂.2⟩⟩))).1 ↔ _
    rw [hf_mk, hf_mk, D.reconGraph_adj_branch_branch z₁.2 z₂.2]
    refine ⟨fun hadjT ↦ ⟨?_, hadjT⟩, fun h ↦ h.2⟩
    have hz₁C : z₁.1 ∈ compSet T Ω (stemBlueToComp T Ω b₁) := by rw [← hcore_eq b₁]; exact z₁.2
    have hz₂C : z₂.1 ∈ compSet T Ω (stemBlueToComp T Ω b₂) := by rw [← hcore_eq b₂]; exact z₂.2
    rcases mem_compSet_iff.mp hz₁C with ⟨hz₁NR, hc₁⟩
    rcases mem_compSet_iff.mp hz₂C with ⟨hz₂NR, hc₂⟩
    have hadjNR : (T.induce (nonResidualSet T Ω)).Adj ⟨z₁.1, hz₁NR⟩ ⟨z₂.1, hz₂NR⟩ := hadjT
    have hc : stemBlueToComp T Ω b₁ = stemBlueToComp T Ω b₂ :=
      hc₁.symm.trans ((ConnectedComponent.eq.mpr hadjNR.reachable).trans hc₂)
    exact (stemBlueToComp T Ω).injective hc

/-- **Theorem (`\label{th.reconstruction}`, converse, `RegularTrees.tex:1898, 1957-1960`)**:
Every domain `Ω` (`|Ω| ≥ 2`) in a locally finite `d`-regular tree `T` (`2 ≤ d`) arises up to
graph isomorphism from an admissible reconstruction datum over its stem `(Ω*, R(Ω), B(Ω))`. -/
theorem reconstruction_converse {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) {d : ℕ} (hreg : T.IsRegularOfDegree d) (hd : 2 ≤ d)
    {Ω : Set V} (hΩ : IsDomain T Ω) (h2 : 2 ≤ Ω.ncard) :
    ∃ D : ReconstructionDatum (stemGraph T Ω) (stemRed T Ω) (stemBlue T Ω) T d,
      Nonempty (D.reconGraph ≃g T.induce Ω) :=
  ⟨canonicalReconstructionDatum hT hreg hd hΩ h2,
    canonicalReconstructionDatum_iso hT hreg hd hΩ h2⟩

end ConverseReconstruction

/-! ### 3. Counterexample to Literal `\label{def.ARD}` (`RegularTrees.tex:1765-1788`) -/

section LiteralARDCounterexample

/-- The **literal** reconstruction datum of Definition `\label{def.ARD}`
(`RegularTrees.tex:1765-1788`), omitting the two-vertex admissibility guard
`two_vertex_deg_le_one`. -/
structure LiteralReconstructionDatum {W V : Type*} (Gstar : SimpleGraph W) (R B : Set W)
    (T : SimpleGraph V) (d : ℕ) where
  /-- The underlying abstract stem diagram `G*` with red/blue partition `(R, B)`. -/
  isStemDiagram : IsStemDiagram Gstar R B
  /-- Every red vertex has degree at most `d - 1` in `G*`. -/
  red_degree_le : ∀ x ∈ R, (Gstar.neighborSet x).ncard ≤ d - 1
  /-- The full domain `F_b ⊆ V` assigned to each blue vertex `b ∈ B`. -/
  fullComp : B → Set V
  /-- Each `F_b` is a full domain in `T`. -/
  isFullDomain : ∀ b : B, IsFullDomain T (fullComp b)
  /-- The gluing map `g_b : N_{G*}(b) → ∂ F_b` for each blue vertex `b ∈ B`. -/
  attach : ∀ b : B, Gstar.neighborSet b.1 → T.innerBoundary (fullComp b)
  /-- Each gluing map `g_b` is injective (hence `deg_{G*}(b) ≤ |∂ F_b|`). -/
  attach_injective : ∀ b : B, Function.Injective (attach b)

namespace LiteralReconstructionDatum

variable {W V : Type*} {Gstar : SimpleGraph W} {R B : Set W} {T : SimpleGraph V} {d : ℕ}
variable (D : LiteralReconstructionDatum Gstar R B T d)

/-- The literal core set `F_b' = F_b \ g_b(N_{G*}(b))`. -/
def coreSet (b : B) : Set V :=
  D.fullComp b \ Set.range (fun u ↦ (D.attach b u).1)

/-- The disjoint union vertex set `X = R ⊔ ⨆_b F_b` for a literal reconstruction datum. -/
abbrev ReconDisjointVertex : Type _ :=
  R ⊕ (Σ b : B, D.fullComp b)

/-- The disjoint union graph on `X = R ⊔ ⨆_b F_b` for a literal reconstruction datum. -/
def reconDisjointGraph : SimpleGraph D.ReconDisjointVertex where
  Adj u v :=
    match u, v with
    | Sum.inl x, Sum.inl y => Gstar.Adj x.1 y.1
    | Sum.inr ⟨b₁, z₁⟩, Sum.inr ⟨b₂, z₂⟩ => b₁ = b₂ ∧ T.Adj z₁.1 z₂.1
    | _, _ => False
  symm := ⟨fun u v h ↦ by
    cases u <;> cases v
    · exact h.symm
    · exact h
    · exact h
    · exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun u h ↦ by
    cases u with
    | inl x => exact Gstar.loopless.irrefl x.1 h
    | inr p => exact T.loopless.irrefl p.2.1 h.2⟩

/-- The literal gluing equivalence relation `~` on `X`. -/
def reconSetoid : Setoid D.ReconDisjointVertex where
  r u v :=
    match u, v with
    | Sum.inl x, Sum.inl y => x = y
    | Sum.inl x, Sum.inr ⟨b, z⟩ =>
        ∃ h : Gstar.Adj b.1 x.1, (D.attach b ⟨x.1, h⟩).1 = z.1
    | Sum.inr ⟨b, z⟩, Sum.inl x =>
        ∃ h : Gstar.Adj b.1 x.1, (D.attach b ⟨x.1, h⟩).1 = z.1
    | Sum.inr ⟨b₁, z₁⟩, Sum.inr ⟨b₂, z₂⟩ =>
        (b₁ = b₂ ∧ z₁.1 = z₂.1) ∨
          ∃ (x : W) (h₁ : Gstar.Adj b₁.1 x) (h₂ : Gstar.Adj b₂.1 x),
            (D.attach b₁ ⟨x, h₁⟩).1 = z₁.1 ∧ (D.attach b₂ ⟨x, h₂⟩).1 = z₂.1
  iseqv :=
    ⟨fun u ↦ by cases u <;> [rfl; exact Or.inl ⟨rfl, rfl⟩],
     fun {u v} h ↦ by
      cases u <;> cases v
      · exact h.symm
      · exact h
      · exact h
      · rcases h with ⟨hb, hz⟩ | ⟨x, h₁, h₂, hz₁, hz₂⟩
        · exact Or.inl ⟨hb.symm, hz.symm⟩
        · exact Or.inr ⟨x, h₂, h₁, hz₂, hz₁⟩,
     fun {u v w} h₁ h₂ ↦ by
      cases u with
      | inl x =>
        cases v with
        | inl y => subst h₁; exact h₂
        | inr p =>
          rcases p with ⟨b, z⟩; rcases h₁ with ⟨hbx, hzx⟩
          cases w with
          | inl y =>
            rcases h₂ with ⟨hby, hzy⟩
            exact Subtype.ext (congrArg (Subtype.val : Gstar.neighborSet b.1 → W)
              (D.attach_injective b (Subtype.ext (hzx.trans hzy.symm))))
          | inr q =>
            rcases q with ⟨b₂, z₂⟩
            rcases h₂ with ⟨rfl, hz⟩ | ⟨x', _, h₂', hz₁, hz₂⟩
            · exact ⟨hbx, hzx.trans hz⟩
            · have hx_eq : x.1 = x' := congrArg (Subtype.val : Gstar.neighborSet b.1 → W)
                (D.attach_injective b (Subtype.ext (hzx.trans hz₁.symm)))
              subst hx_eq; exact ⟨h₂', hz₂⟩
      | inr p =>
        rcases p with ⟨b₁, z₁⟩
        cases v with
        | inl x =>
          rcases h₁ with ⟨hb₁x, hz₁x⟩
          cases w with
          | inl y => subst h₂; exact ⟨hb₁x, hz₁x⟩
          | inr q =>
            rcases q with ⟨b₂, z₂⟩; rcases h₂ with ⟨hb₂x, hz₂x⟩
            exact Or.inr ⟨x.1, hb₁x, hb₂x, hz₁x, hz₂x⟩
        | inr q =>
          rcases q with ⟨b₂, z₂⟩
          cases w with
          | inl y =>
            rcases h₂ with ⟨hb₂y, hz₂y⟩
            rcases h₁ with ⟨rfl, hz⟩ | ⟨x', h₁', _, hz₁, hz₂⟩
            · exact ⟨hb₂y, hz₂y.trans hz.symm⟩
            · have hx_eq : x' = y.1 := congrArg (Subtype.val : Gstar.neighborSet b₂.1 → W)
                (D.attach_injective b₂ (Subtype.ext (hz₂.trans hz₂y.symm)))
              subst hx_eq; exact ⟨h₁', hz₁⟩
          | inr r =>
            rcases r with ⟨b₃, z₃⟩
            rcases h₁ with ⟨rfl, hz₁₂⟩ | ⟨x₁, ha₁, ha₂, hz₁, hz₂⟩
            · rcases h₂ with ⟨rfl, hz₂₃⟩ | ⟨x₂, hb₂, hb₃, hz₂', hz₃⟩
              · exact Or.inl ⟨rfl, hz₁₂.trans hz₂₃⟩
              · exact Or.inr ⟨x₂, hb₂, hb₃, hz₂'.trans hz₁₂.symm, hz₃⟩
            · rcases h₂ with ⟨rfl, hz₂₃⟩ | ⟨x₂, _, hb₃, hz₂', hz₃⟩
              · exact Or.inr ⟨x₁, ha₁, ha₂, hz₁, hz₂.trans hz₂₃⟩
              · have hx_eq : x₁ = x₂ := congrArg (Subtype.val : Gstar.neighborSet b₂.1 → W)
                  (D.attach_injective b₂ (Subtype.ext (hz₂.trans hz₂'.symm)))
                subst hx_eq; exact Or.inr ⟨x₁, ha₁, hb₃, hz₁, hz₃⟩⟩

/-- The quotient vertex set `V(G_lit) = X / ~`. -/
abbrev ReconVertex : Type _ :=
  Quotient D.reconSetoid

/-- The canonical projection `ω_lit : X → V(G_lit)`. -/
def reconProj : D.ReconDisjointVertex → D.ReconVertex :=
  Quotient.mk D.reconSetoid

/-- The literal quotient graph `G_lit = X / ~`. -/
def reconGraph : SimpleGraph D.ReconVertex :=
  D.reconDisjointGraph.quotientGraph D.reconSetoid

/-- The literal branch `B_b = ω_lit(F_b')`. -/
def reconBranch (b : B) : Set D.ReconVertex :=
  {v | ∃ z : D.fullComp b, z.1 ∈ D.coreSet b ∧ D.reconProj (Sum.inr ⟨b, z⟩) = v}

end LiteralReconstructionDatum

private theorem isDomain_pair_of_adj {V : Type*} {G : SimpleGraph V} {u v : V} (huv : G.Adj u v) :
    IsDomain G ({u, v} : Set V) := by
  rw [isDomain_iff]
  refine ⟨Set.toFinite _, ?_⟩
  have _ : Nonempty ({u, v} : Set V) := ⟨⟨u, Or.inl rfl⟩⟩
  refine ⟨fun a b ↦ ?_⟩
  have hadj : (G.induce ({u, v} : Set V)).Adj ⟨u, Or.inl rfl⟩ ⟨v, Or.inr rfl⟩ := huv
  rcases a with ⟨a, rfl | rfl⟩ <;> rcases b with ⟨b, rfl | rfl⟩
  · exact Reachable.refl _
  · exact hadj.reachable
  · exact hadj.symm.reachable
  · exact Reachable.refl _

private theorem root_mem_innerBoundary_pair (d : ℕ) (hd : 2 ≤ d) :
    let c : ReducedTreeWord d := reducedTreeRoot d
    let p : ReducedTreeWord d := ⟨[⟨0, by omega⟩], List.isChain_singleton _⟩
    c ∈ (regularTree d).innerBoundary ({c, p} : Set (ReducedTreeWord d)) ∧
      p ∈ (regularTree d).innerBoundary ({c, p} : Set (ReducedTreeWord d)) := by
  let c : ReducedTreeWord d := reducedTreeRoot d
  let a0 : Fin d := ⟨0, by omega⟩
  let a1 : Fin d := ⟨1, by omega⟩
  let p : ReducedTreeWord d := ⟨[a0], List.isChain_singleton _⟩
  let q₁ : ReducedTreeWord d := ⟨[a1], List.isChain_singleton _⟩
  let q₂ : ReducedTreeWord d := ⟨[a1, a0], by
    simp only [List.isChain_cons_cons, ne_eq, List.isChain_singleton, and_true]
    intro h; have := congrArg Fin.val h; dsimp [a0, a1] at this; omega⟩
  constructor
  · refine ⟨Or.inl rfl, q₁, ?_, (regularTree_adj d c q₁).mpr (Or.inl ⟨a1, rfl⟩)⟩
    rintro (h | h)
    · have hw := congrArg ReducedTreeWord.word h; simp [q₁] at hw
    · have hw := congrArg ReducedTreeWord.word h
      have h10 : a1 = a0 := by simpa [q₁, p] using hw
      have := congrArg Fin.val h10; dsimp [a0, a1] at this; omega
  · refine ⟨Or.inr rfl, q₂, ?_, (regularTree_adj d p q₂).mpr (Or.inl ⟨a1, rfl⟩)⟩
    rintro (h | h)
    · have hw := congrArg ReducedTreeWord.word h; simp [q₂] at hw
    · have hw := congrArg ReducedTreeWord.word h; simp [q₂] at hw

/-- **Counterexample to literal Definition `\label{def.ARD}` (`RegularTrees.tex:1765-1788`)**:
On `regularTree 3` with `G* = stemTau2_alt` (`Fin 5`, `R = {1, 3}`, `B = {0, 2, 4}`), choosing a
two-vertex full domain `F_b = {c, p}` at every `b ∈ B` satisfies every literal condition of
`\label{def.ARD}`, yet `F_2' = ∅` (so `B_2 = ∅`, refuting `\label{lem:G-is-tree}` (d)), the
reconstructed graph `G_lit` acquires a spurious red--red edge `ω(1) ~ ω(3)` absent in
`stemTau2_alt`, and `G_lit` embeds as a 4-vertex domain `Ω` in `regularTree 3` whose stem is not
isomorphic to `stemTau2_alt` (refuting `\label{th.reconstruction}` (iii)). -/
theorem counterexample_literal_ARD :
    let R : Set (Fin 5) := (({1, 3} : Finset (Fin 5)) : Set (Fin 5))
    let B : Set (Fin 5) := (({0, 2, 4} : Finset (Fin 5)) : Set (Fin 5))
    ∃ (D : LiteralReconstructionDatum stemTau2_alt R B (regularTree 3) 3)
      (h1R : (1 : Fin 5) ∈ R) (h3R : (3 : Fin 5) ∈ R) (h2B : (2 : Fin 5) ∈ B)
      (Ω : Set (ReducedTreeWord 3)),
      D.coreSet ⟨2, h2B⟩ = ∅ ∧
      D.reconBranch ⟨2, h2B⟩ = ∅ ∧
      ¬ stemTau2_alt.Adj 1 3 ∧
      D.reconGraph.Adj (D.reconProj (Sum.inl ⟨1, h1R⟩)) (D.reconProj (Sum.inl ⟨3, h3R⟩)) ∧
      IsDomain (regularTree 3) Ω ∧
      Nonempty (D.reconGraph ≃g (regularTree 3).induce Ω) ∧
      ¬ Nonempty (stemTau2_alt ≃g stemGraph (regularTree 3) Ω) := by
  let T := regularTree 3
  let R : Set (Fin 5) := (({1, 3} : Finset (Fin 5)) : Set (Fin 5))
  let B : Set (Fin 5) := (({0, 2, 4} : Finset (Fin 5)) : Set (Fin 5))
  let c : ReducedTreeWord 3 := reducedTreeRoot 3
  let p : ReducedTreeWord 3 := ⟨[0], List.isChain_singleton 0⟩
  have hcp : T.Adj c p := (regularTree_adj 3 c p).mpr (Or.inl ⟨0, rfl⟩)
  have hne : c ≠ p := hcp.ne
  let F : Set (ReducedTreeWord 3) := {c, p}
  have hF_dom : IsDomain T F := isDomain_pair_of_adj hcp
  have hF_card : F.ncard = 2 := Set.ncard_pair hne
  have hF_full : IsFullDomain T F := isFullDomain_of_ncard_eq_two hF_dom hF_card
  have hc_bd : c ∈ T.innerBoundary F := (root_mem_innerBoundary_pair 3 (by omega)).1
  have hp_bd : p ∈ T.innerBoundary F := (root_mem_innerBoundary_pair 3 (by omega)).2
  let _ : DecidableRel stemTau2_alt.Adj := instDecidableRelAdjParentTree _ _
  have huniq_att : ∀ b ∈ ({0, 2, 4} : Finset (Fin 5)), ∀ u₁ u₂ : Fin 5,
      stemTau2_alt.Adj b u₁ → stemTau2_alt.Adj b u₂ →
      ((b = 2 ∧ u₁ = 3) ↔ (b = 2 ∧ u₂ = 3)) → u₁ = u₂ := by
    decide
  let D : LiteralReconstructionDatum stemTau2_alt R B T 3 :=
    { isStemDiagram := stemTau2_alt_isStemDiagram.1
      red_degree_le := fun x hx ↦ by
        rw [ncard_neighborSet]
        have hle : ∀ y : Fin 5, y ∈ ({1, 3} : Finset (Fin 5)) → stemTau2_alt.degree y ≤ 2 := by
          decide
        exact hle x hx
      fullComp := fun _ ↦ F
      isFullDomain := fun _ ↦ hF_full
      attach := fun b u ↦ if b.1 = 2 ∧ u.1 = 3 then ⟨p, hp_bd⟩ else ⟨c, hc_bd⟩
      attach_injective := fun b u₁ u₂ heq ↦ by
        have hval := congrArg (Subtype.val : T.innerBoundary F → ReducedTreeWord 3) heq
        have hiff : (b.1 = 2 ∧ u₁.1 = 3) ↔ (b.1 = 2 ∧ u₂.1 = 3) := by
          dsimp only at hval
          split_ifs at hval with h1 h2 h2
          · exact ⟨fun _ ↦ h2, fun _ ↦ h1⟩
          · exact absurd hval hne.symm
          · exact absurd hval hne
          · exact ⟨fun h ↦ absurd h h1, fun h ↦ absurd h h2⟩
        exact Subtype.ext (huniq_att b.1 b.2 u₁.1 u₂.1 u₁.2 u₂.2 hiff) }
  have h1R : (1 : Fin 5) ∈ R := by decide
  have h3R : (3 : Fin 5) ∈ R := by decide
  have h0B : (0 : Fin 5) ∈ B := by decide
  have h2B : (2 : Fin 5) ∈ B := by decide
  have h4B : (4 : Fin 5) ∈ B := by decide
  have h21 : stemTau2_alt.Adj 2 1 := by decide
  have h23 : stemTau2_alt.Adj 2 3 := by decide
  have h01 : stemTau2_alt.Adj 0 1 := by decide
  have h43 : stemTau2_alt.Adj 4 3 := by decide
  have hnot21 : ¬ ((2 : Fin 5) = 2 ∧ (1 : Fin 5) = 3) := by decide
  have hnot02 : (0 : Fin 5) ≠ 2 := by decide
  have hnot42 : (4 : Fin 5) ≠ 2 := by decide
  have hnot04 : (0 : Fin 5) ≠ 4 := by decide
  have hatt_c : ∀ (b : B) (u : stemTau2_alt.neighborSet b.1),
      ¬ (b.1 = 2 ∧ u.1 = 3) → (D.attach b u).1 = c := fun b u h ↦ by
    change (if b.1 = 2 ∧ u.1 = 3 then (⟨p, hp_bd⟩ : T.innerBoundary F) else ⟨c, hc_bd⟩).1 = c
    split_ifs; rfl
  have hatt_p : ∀ (b : B) (u : stemTau2_alt.neighborSet b.1),
      (b.1 = 2 ∧ u.1 = 3) → (D.attach b u).1 = p := fun b u h ↦ by
    change (if b.1 = 2 ∧ u.1 = 3 then (⟨p, hp_bd⟩ : T.innerBoundary F) else ⟨c, hc_bd⟩).1 = p
    split_ifs; rfl
  have hcore2 : D.coreSet ⟨2, h2B⟩ = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro z ⟨rfl | rfl, hnot⟩
    · exact hnot ⟨⟨1, h21⟩, hatt_c ⟨2, h2B⟩ ⟨1, h21⟩ hnot21⟩
    · exact hnot ⟨⟨3, h23⟩, hatt_p ⟨2, h2B⟩ ⟨3, h23⟩ ⟨rfl, rfl⟩⟩
  have hbranch2 : D.reconBranch ⟨2, h2B⟩ = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨_, hzC, _⟩ ↦ by rwa [hcore2] at hzC
  have hnot13 : ¬ stemTau2_alt.Adj 1 3 := by decide
  have h1_ne_3 : D.reconProj (Sum.inl ⟨1, h1R⟩) ≠ D.reconProj (Sum.inl ⟨3, h3R⟩) := fun h ↦ by
    have h13 : (1 : Fin 5) = 3 := congrArg Subtype.val (Quotient.exact h)
    exact absurd h13 (by decide)
  have hadj13 : D.reconGraph.Adj (D.reconProj (Sum.inl ⟨1, h1R⟩))
      (D.reconProj (Sum.inl ⟨3, h3R⟩)) := by
    rw [LiteralReconstructionDatum.reconGraph, quotientGraph_adj_iff]
    refine ⟨h1_ne_3, Sum.inr ⟨⟨2, h2B⟩, ⟨c, Or.inl rfl⟩⟩, Sum.inr ⟨⟨2, h2B⟩, ⟨p, Or.inr rfl⟩⟩,
      ⟨rfl, hcp⟩, Quotient.sound ⟨h21, hatt_c ⟨2, h2B⟩ ⟨1, h21⟩ hnot21⟩,
      Quotient.sound ⟨h23, hatt_p ⟨2, h2B⟩ ⟨3, h23⟩ ⟨rfl, rfl⟩⟩⟩
  let v0 : D.ReconVertex := D.reconProj (Sum.inr ⟨⟨0, h0B⟩, ⟨p, Or.inr rfl⟩⟩)
  let v1 : D.ReconVertex := D.reconProj (Sum.inl ⟨1, h1R⟩)
  let v2 : D.ReconVertex := D.reconProj (Sum.inl ⟨3, h3R⟩)
  let v3 : D.ReconVertex := D.reconProj (Sum.inr ⟨⟨4, h4B⟩, ⟨p, Or.inr rfl⟩⟩)
  let eFun : Fin 4 → D.ReconVertex := ![v0, v1, v2, v3]
  have hnot_att_0p : ∀ (x : Fin 5) (hx : stemTau2_alt.Adj 0 x),
      (D.attach ⟨0, h0B⟩ ⟨x, hx⟩).1 ≠ p := fun x hx h ↦
    hne ((hatt_c ⟨0, h0B⟩ ⟨x, hx⟩ (fun h02 ↦ hnot02 h02.1)).symm.trans h)
  have hnot_att_4p : ∀ (x : Fin 5) (hx : stemTau2_alt.Adj 4 x),
      (D.attach ⟨4, h4B⟩ ⟨x, hx⟩).1 ≠ p := fun x hx h ↦
    hne ((hatt_c ⟨4, h4B⟩ ⟨x, hx⟩ (fun h42 ↦ hnot42 h42.1)).symm.trans h)
  have he_inj : Function.Injective eFun := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp only [eFun, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] at hij ⊢
    all_goals try first
      | exact absurd hij h1_ne_3 | exact absurd hij.symm h1_ne_3
    · rcases Quotient.exact hij with ⟨hx, hv⟩; exact absurd hv (hnot_att_0p 1 hx)
    · rcases Quotient.exact hij with ⟨hx, hv⟩; exact absurd hv (hnot_att_0p 3 hx)
    · rcases Quotient.exact hij with ⟨hb, _⟩ | ⟨x, hx, _, hv, _⟩
      · exact absurd (congrArg Subtype.val hb) hnot04
      · exact absurd hv (hnot_att_0p x hx)
    · rcases Quotient.exact hij with ⟨hx, hv⟩; exact absurd hv (hnot_att_0p 1 hx)
    · rcases Quotient.exact hij with ⟨hx, hv⟩; exact absurd hv (hnot_att_4p 1 hx)
    · rcases Quotient.exact hij with ⟨hx, hv⟩; exact absurd hv (hnot_att_0p 3 hx)
    · rcases Quotient.exact hij with ⟨hx, hv⟩; exact absurd hv (hnot_att_4p 3 hx)
    · rcases Quotient.exact hij with ⟨hb, _⟩ | ⟨x, hx, _, hv, _⟩
      · exact absurd (congrArg Subtype.val hb).symm hnot04
      · exact absurd hv (hnot_att_4p x hx)
    · rcases Quotient.exact hij with ⟨hx, hv⟩; exact absurd hv (hnot_att_4p 1 hx)
    · rcases Quotient.exact hij with ⟨hx, hv⟩; exact absurd hv (hnot_att_4p 3 hx)
  have he_surj : Function.Surjective eFun := by
    intro v
    obtain ⟨u, rfl⟩ := Quotient.exists_rep v
    cases u with
    | inl x =>
      rcases x with ⟨x, hx⟩
      have hx' : x ∈ ({1, 3} : Finset (Fin 5)) := hx
      fin_cases x <;> simp at hx'
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
    | inr q =>
      rcases q with ⟨⟨b, hb⟩, ⟨z, hz⟩⟩
      have hb' : b ∈ ({0, 2, 4} : Finset (Fin 5)) := hb
      fin_cases b <;> simp at hb' <;> rcases hz with rfl | rfl
      · exact ⟨1, Quotient.sound ⟨h01, hatt_c ⟨0, h0B⟩ ⟨1, h01⟩ (fun h ↦ hnot02 h.1)⟩⟩
      · exact ⟨0, rfl⟩
      · exact ⟨1, Quotient.sound ⟨h21, hatt_c ⟨2, h2B⟩ ⟨1, h21⟩ hnot21⟩⟩
      · exact ⟨2, Quotient.sound ⟨h23, hatt_p ⟨2, h2B⟩ ⟨3, h23⟩ ⟨rfl, rfl⟩⟩⟩
      · exact ⟨2, Quotient.sound ⟨h43, hatt_c ⟨4, h4B⟩ ⟨3, h43⟩ (fun h ↦ hnot42 h.1)⟩⟩
      · exact ⟨3, rfl⟩
  have hrel_only : ∀ (i j : Fin 4),
      D.reconGraph.Adj (eFun i) (eFun j) ↔ stemTau2_redEdge.Adj i j := by
    let _ : DecidableRel stemTau2_redEdge.Adj := instDecidableRelAdjParentTree _ _
    have hred_iff : ∀ i j : Fin 4, stemTau2_redEdge.Adj i j ↔
        (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨
        (i = 2 ∧ j = 1) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) := by decide
    have h01G : D.reconGraph.Adj v0 v1 := by
      rw [LiteralReconstructionDatum.reconGraph, quotientGraph_adj_iff]
      exact ⟨fun h ↦ absurd (he_inj (a₁ := 0) (a₂ := 1) h) (by decide),
        Sum.inr ⟨⟨0, h0B⟩, ⟨p, Or.inr rfl⟩⟩, Sum.inr ⟨⟨0, h0B⟩, ⟨c, Or.inl rfl⟩⟩,
        ⟨rfl, hcp.symm⟩, rfl,
        Quotient.sound ⟨h01, hatt_c ⟨0, h0B⟩ ⟨1, h01⟩ (fun h ↦ hnot02 h.1)⟩⟩
    have h23G : D.reconGraph.Adj v2 v3 := by
      rw [LiteralReconstructionDatum.reconGraph, quotientGraph_adj_iff]
      exact ⟨fun h ↦ absurd (he_inj (a₁ := 2) (a₂ := 3) h) (by decide),
        Sum.inr ⟨⟨4, h4B⟩, ⟨c, Or.inl rfl⟩⟩, Sum.inr ⟨⟨4, h4B⟩, ⟨p, Or.inr rfl⟩⟩,
        ⟨rfl, hcp⟩,
        Quotient.sound ⟨h43, hatt_c ⟨4, h4B⟩ ⟨3, h43⟩ (fun h ↦ hnot42 h.1)⟩, rfl⟩
    have hnot_v0 : ∀ w : D.ReconVertex, D.reconGraph.Adj v0 w → w = v1 := by
      rintro w ⟨_, u₁, u₂, hadj, hu₁, rfl⟩
      have hu₁_eq : u₁ = Sum.inr ⟨⟨0, h0B⟩, ⟨p, Or.inr rfl⟩⟩ := by
        have hr := Quotient.exact hu₁
        cases u₁ with
        | inl x => rcases hr with ⟨hx, hv⟩; exact absurd hv (hnot_att_0p x.1 hx)
        | inr q =>
          rcases q with ⟨⟨b, hb⟩, ⟨z, hz⟩⟩
          rcases hr with ⟨hb0, hzp⟩ | ⟨x, _, hx, _, hv⟩
          · have hb0' : b = 0 := congrArg Subtype.val hb0; subst hb0'; subst hzp; rfl
          · exact absurd hv (hnot_att_0p x hx)
      subst hu₁_eq
      cases u₂ with
      | inl _ => exact hadj.elim
      | inr q =>
        rcases q with ⟨⟨b, hb⟩, ⟨z, hz⟩⟩
        rcases hadj with ⟨hb0, hpz⟩
        have hb0' : b = 0 := (congrArg Subtype.val hb0).symm; subst hb0'
        rcases hz with rfl | rfl
        · exact Quotient.sound ⟨h01, hatt_c ⟨0, h0B⟩ ⟨1, h01⟩ (fun h ↦ hnot02 h.1)⟩
        · exact absurd hpz (T.loopless.irrefl p)
    have hnot_v3 : ∀ w : D.ReconVertex, D.reconGraph.Adj v3 w → w = v2 := by
      rintro w ⟨_, u₁, u₂, hadj, hu₁, rfl⟩
      have hu₁_eq : u₁ = Sum.inr ⟨⟨4, h4B⟩, ⟨p, Or.inr rfl⟩⟩ := by
        have hr := Quotient.exact hu₁
        cases u₁ with
        | inl x => rcases hr with ⟨hx, hv⟩; exact absurd hv (hnot_att_4p x.1 hx)
        | inr q =>
          rcases q with ⟨⟨b, hb⟩, ⟨z, hz⟩⟩
          rcases hr with ⟨hb4, hzp⟩ | ⟨x, _, hx, _, hv⟩
          · have hb4' : b = 4 := congrArg Subtype.val hb4; subst hb4'; subst hzp; rfl
          · exact absurd hv (hnot_att_4p x hx)
      subst hu₁_eq
      cases u₂ with
      | inl _ => exact hadj.elim
      | inr q =>
        rcases q with ⟨⟨b, hb⟩, ⟨z, hz⟩⟩
        rcases hadj with ⟨hb4, hpz⟩
        have hb4' : b = 4 := (congrArg Subtype.val hb4).symm; subst hb4'
        rcases hz with rfl | rfl
        · exact Quotient.sound ⟨h43, hatt_c ⟨4, h4B⟩ ⟨3, h43⟩ (fun h ↦ hnot42 h.1)⟩
        · exact absurd hpz (T.loopless.irrefl p)
    intro i j; rw [hred_iff i j]
    constructor
    · intro hG
      fin_cases i
      · have hj : j = 1 := he_inj (a₁ := j) (a₂ := 1) (hnot_v0 (eFun j) hG); subst hj; simp
      · fin_cases j <;> first
          | (simp; done)
          | exact absurd hG (D.reconGraph.loopless.irrefl _)
          | exact absurd (he_inj (a₁ := 1) (a₂ := 2) (hnot_v3 v1 hG.symm)) (by decide)
      · fin_cases j <;> first
          | (simp; done)
          | exact absurd hG (D.reconGraph.loopless.irrefl _)
          | exact absurd (he_inj (a₁ := 2) (a₂ := 1) (hnot_v0 v2 hG.symm)) (by decide)
      · have hj : j = 2 := he_inj (a₁ := j) (a₂ := 2) (hnot_v3 (eFun j) hG); subst hj; simp
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      all_goals first
        | exact h01G | exact h01G.symm | exact hadj13 | exact hadj13.symm
        | exact h23G | exact h23G.symm
  let iso4 : stemTau2_redEdge ≃g D.reconGraph :=
    { toEquiv := Equiv.ofBijective eFun ⟨he_inj, he_surj⟩
      map_rel_iff' := fun {i j} ↦ hrel_only i j }
  classical
  have _ : Finite D.ReconVertex := Finite.of_equiv (Fin 4) iso4.toEquiv
  let _ : Fintype D.ReconVertex := Fintype.ofEquiv (Fin 4) iso4.toEquiv
  have htreeG : D.reconGraph.IsTree := iso4.isTree_iff.mp stemTau2_redEdge_isStemDiagram.1.isTree
  have hdegG : ∀ v : D.ReconVertex, D.reconGraph.degree v ≤ 3 := by
    let _ : DecidableRel stemTau2_redEdge.Adj := instDecidableRelAdjParentTree _ _
    intro v
    have hle : ∀ i : Fin 4, stemTau2_redEdge.degree i ≤ 3 := by decide
    have hdeg_eq : stemTau2_redEdge.degree (iso4.symm v) = D.reconGraph.degree v := by
      rw [← iso4.degree_eq (iso4.symm v), iso4.apply_symm_apply]
    rw [← hdeg_eq]
    exact hle (iso4.symm v)
  obtain ⟨Ω, φ, hΩ, _⟩ := exists_domain_iso_of_isTree htreeG hdegG
    (isTree_regularTree 3) (isRegularOfDegree_regularTree 3) v0 (reducedTreeRoot 3)
  have hno_iso : ¬ Nonempty (stemTau2_alt ≃g stemGraph T Ω) := by
    rintro ⟨e⟩
    have _ : Finite Ω := hΩ.finite.to_subtype
    let _ : Fintype Ω := hΩ.finite.fintype
    have _ : Finite (stemVertex T Ω) := Quotient.finite _
    let _ : Fintype (stemVertex T Ω) := Fintype.ofFinite _
    have hle : Fintype.card (stemVertex T Ω) ≤ Fintype.card Ω :=
      Fintype.card_le_of_surjective (stemProj T Ω) (stemProj_surjective T Ω)
    have hcardΩ : Fintype.card Ω = 4 := by
      rw [Fintype.card_congr φ.toEquiv.symm, Fintype.card_congr iso4.toEquiv.symm,
        Fintype.card_fin]
    have hcardS : Fintype.card (stemVertex T Ω) = 5 := by
      rw [Fintype.card_congr e.toEquiv.symm, Fintype.card_fin]
    omega
  exact ⟨D, h1R, h3R, h2B, Ω, hcore2, hbranch2, hnot13, hadj13, hΩ, ⟨φ⟩, hno_iso⟩

end LiteralARDCounterexample

/-! ### 4. Remark and Figure 2 Stems (`RegularTrees.tex:1346-1417, 1792-1796`) -/

section FigureTwoStems

private theorem metricBall_one_isFullDomain (d : ℕ) (hd : 2 ≤ d) :
    IsFullDomain (regularTree d) ((regularTree d).metricBall (reducedTreeRoot d) 1) := by
  have hT := isTree_regularTree d
  have hreg := isRegularOfDegree_regularTree d
  have hdom : IsDomain (regularTree d) ((regularTree d).metricBall (reducedTreeRoot d) 1) :=
    metricBall_isDomain hT (reducedTreeRoot d) 1
  have hcard : ((regularTree d).metricBall (reducedTreeRoot d) 1).ncard = d + 1 := by
    rw [hT.ncard_metricBall_of_isRegularOfDegree hreg (reducedTreeRoot d) 1]
    simp; omega
  rw [isFullDomain_iff_ncard_innerBoundary_mul_eq hT hreg hd hdom (by omega)]
  exact (ncard_innerBoundary_metricBall_mul_eq hT hreg hd (reducedTreeRoot d) le_rfl).symm

/-- **Remark (`RegularTrees.tex:1792-1796`) and Figure 2a stem
(`RegularTrees.tex:1347, 1354-1377`)**:
Gluing three radius-1 balls of `T_5` according to the star stem diagram `stemTau2_star` via
`reconstruction_forward` yields an optimal 16-vertex domain `Ω` in `regularTree 5` with
`|∂Ω| = 13`, `τ(Ω) = 2`, and `stemTau2_star ≃g Ω*`. -/
theorem fig2a_reconstruction_remark :
    ∃ Ω : Set (ReducedTreeWord 5),
      IsDomain (regularTree 5) Ω ∧
      Ω.ncard = 16 ∧
      ((regularTree 5).innerBoundary Ω).ncard = 13 ∧
      tau (regularTree 5) Ω = 2 ∧
      IsOptimalDomain (regularTree 5) Ω ∧
      Nonempty (stemTau2_star ≃g stemGraph (regularTree 5) Ω) := by
  let T := regularTree 5
  let R : Set (Fin 4) := (({0} : Finset (Fin 4)) : Set (Fin 4))
  let B : Set (Fin 4) := (({1, 2, 3} : Finset (Fin 4)) : Set (Fin 4))
  let F : Set (ReducedTreeWord 5) := T.metricBall (reducedTreeRoot 5) 1
  have hF_full : IsFullDomain T F := metricBall_one_isFullDomain 5 (by omega)
  have hF_card : F.ncard = 6 := by
    rw [(isTree_regularTree 5).ncard_metricBall_of_isRegularOfDegree
      (isRegularOfDegree_regularTree 5) (reducedTreeRoot 5) 1]
    simp
  let p : ReducedTreeWord 5 := ⟨[0], List.isChain_singleton 0⟩
  have hp_adj : T.Adj (reducedTreeRoot 5) p := (regularTree_adj 5 _ _).mpr (Or.inl ⟨0, rfl⟩)
  have hp_bd : p ∈ T.innerBoundary F := by
    rw [(isTree_regularTree 5).innerBoundary_metricBall_eq_metricSphere
      (isRegularOfDegree_regularTree 5) (by omega) (reducedTreeRoot 5) 1, mem_metricSphere_iff]
    exact edist_eq_one_iff_adj.mpr hp_adj
  let _ : DecidableRel stemTau2_star.Adj := instDecidableRelAdjParentTree _ _
  have hred_le : ∀ x : Fin 4, x ∈ ({0} : Finset (Fin 4)) → stemTau2_star.degree x ≤ 4 := by decide
  have hblue_deg1 :
      ∀ b : Fin 4, b ∈ ({1, 2, 3} : Finset (Fin 4)) → stemTau2_star.degree b = 1 := by
    decide
  have hblue_uniq : ∀ b ∈ ({1, 2, 3} : Finset (Fin 4)), ∀ u₁ u₂ : Fin 4,
      stemTau2_star.Adj b u₁ → stemTau2_star.Adj b u₂ → u₁ = u₂ := by
    decide
  let D : ReconstructionDatum stemTau2_star R B T 5 :=
    { isStemDiagram := stemTau2_star_isStemDiagram.1
      red_degree_le := fun x hx ↦ by rw [ncard_neighborSet]; exact hred_le x hx
      fullComp := fun _ ↦ F
      isFullDomain := fun _ ↦ hF_full
      attach := fun _ _ ↦ ⟨p, hp_bd⟩
      attach_injective := fun b u₁ u₂ _ ↦ Subtype.ext (hblue_uniq b.1 b.2 u₁.1 u₂.1 u₁.2 u₂.2)
      two_vertex_deg_le_one := fun _ h2 ↦ by omega }
  obtain ⟨Ω, φ, _, φstar, hΩ, _, _, _, _, _, _, _, _, htau, _, hopt_iff⟩ :=
    reconstruction_forward (isTree_regularTree 5) (isRegularOfDegree_regularTree 5) (by omega) D
  have htau2 : tau T Ω = 2 := htau.trans stemTau2_star_isStemDiagram.2.2.2.2
  have hopt : IsOptimalDomain T Ω := hopt_iff.mpr (by
    rw [stemTau2_star_isStemDiagram.2.2.1, stemTau2_star_isStemDiagram.2.2.2.1]; omega)
  have hcardΩ : Ω.ncard = 16 := by
    classical
    let _ : Fintype R := Fintype.ofFinite R
    let _ : Fintype B := Fintype.ofFinite B
    let _ : ∀ b : B, Fintype (D.coreSet b) := fun b ↦ (D.coreSet_isDomain b).finite.fintype
    have hcore5 : ∀ b : B, Fintype.card (D.coreSet b) = 5 := fun b ↦ by
      have hadd := D.ncard_coreSet_add_deg b
      have hdeg1 : (stemTau2_star.neighborSet b.1).ncard = 1 := by
        rw [ncard_neighborSet]; exact hblue_deg1 b.1 b.2
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
      change (D.coreSet b).ncard = 5
      change (D.coreSet b).ncard + (stemTau2_star.neighborSet b.1).ncard = F.ncard at hadd
      omega
    have hcardR : Fintype.card R = 1 := by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]; exact stemTau2_star_isStemDiagram.2.1
    have hcardB : Fintype.card B = 3 := by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
      exact stemTau2_star_isStemDiagram.2.2.1
    rw [← Nat.card_coe_set_eq, ← Nat.card_congr φ.toEquiv, Nat.card_congr D.reconVertexEquiv,
      Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_sigma, hcardR]
    simp [hcore5, hcardB]
  have hbd13 : (T.innerBoundary Ω).ncard = 13 := by
    rw [hopt.ncard_innerBoundary_eq, hcardΩ, innerIsoperimetricProfile_regularTree_five_sixteen]
  exact ⟨Ω, hΩ, hcardΩ, hbd13, htau2, hopt, ⟨φstar⟩⟩

/-- The 8-vertex stem diagram of Figure 2b (`RegularTrees.tex:1351, 1379-1416`): two adjacent red
vertices `0` (`p`) and `1` (`q`), with three blue leaves `2, 3, 4` attached to `0` and three blue
leaves `5, 6, 7` attached to `1`. -/
@[expose]
def fig2bStemGraph : SimpleGraph (Fin 8) :=
  parentTree ![0, 0, 0, 0, 0, 1, 1, 1] (by decide)

private theorem fig2bStemGraph_isTree : fig2bStemGraph.IsTree := by
  let _ : DecidableRel fig2bStemGraph.Adj := instDecidableRelAdjParentTree _ _
  have hreach0 : ∀ v : Fin 8, fig2bStemGraph.Reachable v 0 := fun v ↦ by
    fin_cases v <;> first
      | exact Reachable.refl 0
      | exact (show fig2bStemGraph.Adj _ 0 by decide).reachable
      | exact (show fig2bStemGraph.Adj _ 1 by decide).reachable.trans
          (show fig2bStemGraph.Adj 1 0 by decide).reachable
  rw [isTree_iff_connected_and_card]
  refine ⟨⟨fun u v ↦ (hreach0 u).trans (hreach0 v).symm⟩, ?_⟩
  rw [Nat.card_coe_set_eq, ← fig2bStemGraph.coe_edgeFinset, Set.ncard_coe_finset, Nat.card_fin]
  decide

/-- **Figure 2b stem example (`RegularTrees.tex:1351, 1379-1416`)**:
Reconstructing from `fig2bStemGraph` (two radius-1 balls at `2, 3` and four two-vertex domains at
`4, 5, 6, 7`) produces a non-optimal 16-vertex domain `Ω` in `regularTree 5` with `|∂Ω| = 14`,
`τ(Ω) = 6`, and stem `Ω* ≃g fig2bStemGraph` satisfying `|R(Ω*)| = 2`, `|B(Ω*)| = 6`,
`|E(Ω*[R])| = 1`, and `τ*(Ω*) = 6`. -/
theorem fig2b_stem_example :
    ∃ Ω : Set (ReducedTreeWord 5),
      IsDomain (regularTree 5) Ω ∧
      Ω.ncard = 16 ∧
      ((regularTree 5).innerBoundary Ω).ncard = 14 ∧
      tau (regularTree 5) Ω = 6 ∧
      ¬ IsOptimalDomain (regularTree 5) Ω ∧
      (stemRed (regularTree 5) Ω).ncard = 2 ∧
      (stemBlue (regularTree 5) Ω).ncard = 6 ∧
      ((stemGraph (regularTree 5) Ω).induce (stemRed (regularTree 5) Ω)).edgeSet.ncard = 1 ∧
      tauStar (stemGraph (regularTree 5) Ω) (stemRed (regularTree 5) Ω) = 6 ∧
      Nonempty (fig2bStemGraph ≃g stemGraph (regularTree 5) Ω) := by
  let T := regularTree 5
  let Rf : Finset (Fin 8) := {0, 1}
  let Bf : Finset (Fin 8) := {2, 3, 4, 5, 6, 7}
  let R : Set (Fin 8) := (Rf : Set (Fin 8))
  let B : Set (Fin 8) := (Bf : Set (Fin 8))
  let _ : DecidableRel fig2bStemGraph.Adj := instDecidableRelAdjParentTree _ _
  have hred_le : ∀ x ∈ Rf, fig2bStemGraph.degree x ≤ 4 := by decide
  have hblue_deg1 : ∀ b ∈ Bf, fig2bStemGraph.degree b = 1 := by decide
  have hblue_uniq : ∀ b ∈ Bf, ∀ u₁ u₂ : Fin 8,
      fig2bStemGraph.Adj b u₁ → fig2bStemGraph.Adj b u₂ → u₁ = u₂ := by decide
  have hleaf_blue : ∀ v : Fin 8, fig2bStemGraph.degree v = 1 → v ∈ Bf := by decide
  have hindep_blue : ∀ u ∈ Bf, ∀ v ∈ Bf, ¬ fig2bStemGraph.Adj u v := by decide
  have hstem : IsStemDiagram fig2bStemGraph R B := by
    rw [isStemDiagram_iff]
    refine ⟨inferInstance, ?_, Finset.disjoint_coe.mpr (by decide), fig2bStemGraph_isTree,
      fun u hu v hv _ ↦ hindep_blue u hu v hv,
      fun v hv ↦ hleaf_blue v (isLeaf_iff_degree_eq_one.mp hv), ⟨2, by decide⟩⟩
    rw [← Finset.coe_union, show Rf ∪ Bf = Finset.univ by decide, Finset.coe_univ]
  let c : ReducedTreeWord 5 := reducedTreeRoot 5
  let p : ReducedTreeWord 5 := ⟨[0], List.isChain_singleton 0⟩
  have hcp : T.Adj c p := (regularTree_adj 5 c p).mpr (Or.inl ⟨0, rfl⟩)
  let F6 : Set (ReducedTreeWord 5) := T.metricBall c 1
  let F2 : Set (ReducedTreeWord 5) := {c, p}
  have hF6_full : IsFullDomain T F6 := metricBall_one_isFullDomain 5 (by omega)
  have hF6_card : F6.ncard = 6 := by
    rw [(isTree_regularTree 5).ncard_metricBall_of_isRegularOfDegree
      (isRegularOfDegree_regularTree 5) c 1]; simp
  have hF2_card : F2.ncard = 2 := Set.ncard_pair hcp.ne
  have hF2_full : IsFullDomain T F2 :=
    isFullDomain_of_ncard_eq_two (isDomain_pair_of_adj hcp) hF2_card
  have hp_bd6 : p ∈ T.innerBoundary F6 := by
    rw [(isTree_regularTree 5).innerBoundary_metricBall_eq_metricSphere
      (isRegularOfDegree_regularTree 5) (by omega) c 1, mem_metricSphere_iff]
    exact edist_eq_one_iff_adj.mpr hcp
  have hp_bd2 : p ∈ T.innerBoundary F2 := (root_mem_innerBoundary_pair 5 (by omega)).2
  let D : ReconstructionDatum fig2bStemGraph R B T 5 :=
    { isStemDiagram := hstem
      red_degree_le := fun x hx ↦ by rw [ncard_neighborSet]; exact hred_le x hx
      fullComp := fun b ↦ if b.1 = 2 ∨ b.1 = 3 then F6 else F2
      isFullDomain := fun b ↦ by split_ifs <;> assumption
      attach := fun b _ ↦ if h : b.1 = 2 ∨ b.1 = 3 then
          ⟨p, by simp [h, hp_bd6]⟩
        else ⟨p, by simp [h, hp_bd2]⟩
      attach_injective := fun b u₁ u₂ _ ↦ Subtype.ext (hblue_uniq b.1 b.2 u₁.1 u₂.1 u₁.2 u₂.2)
      two_vertex_deg_le_one := fun b _ ↦ by
        rw [ncard_neighborSet]; exact le_of_eq (hblue_deg1 b.1 b.2) }
  obtain ⟨Ω, φ, _, φstar, hΩ, h2Ω, _, _, _, _, himgR, himgB, _, htau, hgc, hopt_iff⟩ :=
    reconstruction_forward (isTree_regularTree 5) (isRegularOfDegree_regularTree 5) (by omega) D
  have htauStar : tauStar fig2bStemGraph R = 6 := by rw [tauStar_eq_sum_finset]; decide
  have htau6 : tau T Ω = 6 := htau.trans htauStar
  have hR2 : R.ncard = 2 := by rw [Set.ncard_coe_finset]; decide
  have hB6 : B.ncard = 6 := by rw [Set.ncard_coe_finset]; decide
  have hl1 : (fig2bStemGraph.induce R).edgeSet.ncard = 1 := by omega
  have hnot_opt : ¬ IsOptimalDomain T Ω := by rw [hopt_iff, hB6, hl1]; omega
  have hcardΩ : Ω.ncard = 16 := by
    classical
    let _ : Fintype R := Fintype.ofFinite R
    let _ : Fintype B := Finset.Subtype.fintype Bf
    let _ : ∀ b : B, Fintype (D.coreSet b) := fun b ↦ (D.coreSet_isDomain b).finite.fintype
    have hcore_card : ∀ b : B,
        Fintype.card (D.coreSet b) = if b.1 = 2 ∨ b.1 = 3 then 5 else 1 := by
      intro b
      have hadd := D.ncard_coreSet_add_deg b
      have hdeg1 : (fig2bStemGraph.neighborSet b.1).ncard = 1 := by
        rw [ncard_neighborSet]; exact hblue_deg1 b.1 b.2
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
      change (D.coreSet b).ncard = _
      change (D.coreSet b).ncard + (fig2bStemGraph.neighborSet b.1).ncard =
        (if b.1 = 2 ∨ b.1 = 3 then F6 else F2).ncard at hadd
      split_ifs at hadd ⊢ <;> omega
    have hsumB : ∑ b : B, Fintype.card (D.coreSet b) = 14 := by
      simp_rw [hcore_card]
      change ∑ b : Bf, (if b.1 = 2 ∨ b.1 = 3 then (5 : ℕ) else 1) = 14
      rw [Finset.sum_coe_sort Bf (fun b ↦ if b = 2 ∨ b = 3 then (5 : ℕ) else 1)]
      decide
    have hcardR : Fintype.card R = 2 := by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]; exact hR2
    rw [← Nat.card_coe_set_eq, ← Nat.card_congr φ.toEquiv, Nat.card_congr D.reconVertexEquiv,
      Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_sigma, hcardR, hsumB]
  have hbd14 : (T.innerBoundary Ω).ncard = 14 := by
    have hf : tau T Ω + (5 - 2) * Ω.ncard + 2 = (5 - 1) * (T.innerBoundary Ω).ncard :=
      tau_formula_nat (isTree_regularTree 5) (isRegularOfDegree_regularTree 5) (by omega) hΩ h2Ω
    omega
  have hstemR2 : (stemRed T Ω).ncard = 2 := by
    rw [← himgR, Set.ncard_image_of_injective _ φstar.injective, hR2]
  have hstemB6 : (stemBlue T Ω).ncard = 6 := by
    rw [← himgB, Set.ncard_image_of_injective _ φstar.injective, hB6]
  have hstemTau : tauStar (stemGraph T Ω) (stemRed T Ω) = 6 := by
    rw [tauStar_stemGraph_eq_tau (isTree_regularTree 5) hΩ h2Ω, htau6]
  have hstemL1 : ((stemGraph T Ω).induce (stemRed T Ω)).edgeSet.ncard = 1 := by
    have hgcS : (stemBlue T Ω).ncard +
        ((stemGraph T Ω).induce (stemRed T Ω)).edgeSet.ncard =
        tauStar (stemGraph T Ω) (stemRed T Ω) + 1 :=
      lem_graphcount (stemGraph_isStemDiagram (isTree_regularTree 5)
        (isRegularOfDegree_regularTree 5) (by omega) hΩ h2Ω)
    omega
  exact ⟨Ω, hΩ, hcardΩ, hbd14, htau6, hnot_opt, hstemR2, hstemB6, hstemL1, hstemTau, ⟨φstar⟩⟩

end FigureTwoStems

end Papers.arxiv_2604_18769
