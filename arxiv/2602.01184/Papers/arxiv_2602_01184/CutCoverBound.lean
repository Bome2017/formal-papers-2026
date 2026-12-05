/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zsuzsanna Jankó, Attila Joó, "Well-order
   a flame", arXiv:2602.01184v1, https://arxiv.org/abs/2602.01184. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_01184.BoundedCover
public import Papers.arxiv_2602_01184.TightCharacterization

import Mathlib.Tactic.FinCases

/-!
# Cut-Bounded Cover Extension and Tightness Deficit Bound

Proves the cut-bounded cover extension across an `r`-fillable vertex set `U` containing `v ≠ r`
(`exists_cover_inEdgesAt_cut_at_most_n_more_le`, `exists_cover_inEdgesAt_cut_at_most_n_more`), a
concrete 4-vertex counterexample showing that the coverability hypothesis
`IsCoverable G r v (inEdgesAt G Set.univ v)` cannot be omitted
(`not_fillable_cut_cover_without_isCoverable`), and the resulting upper bound on the number of
unused in-cut edges of a `v`-tight set (`ncard_inCut_sdiff_lastInCutEdges_le`).

## Main declarations

- **Cut-bounded cover extension and tightness deficit bound**:
  `exists_cover_inEdgesAt_cut_at_most_n_more_le`, `exists_cover_inEdgesAt_cut_at_most_n_more`,
  `ncard_inCut_sdiff_lastInCutEdges_le`.
- **Counterexample for omitted coverability hypothesis**: `fillableErratumGraph`,
  `fillableErratumGraph_src`, `fillableErratumGraph_tgt`,
  `not_fillable_cut_cover_without_isCoverable`.

## Source correspondence

`Well-order_a_flame.tex` (`arXiv:2602.01184v1`, Section 3,
lines 436–462):
- Corollary `\label{cor: n more max extra}` (lines 436–448):
  `exists_cover_inEdgesAt_cut_at_most_n_more_le`, `exists_cover_inEdgesAt_cut_at_most_n_more`.
- Corollary `\label{cor: at most n}` (lines 450–462):
  `ncard_inCut_sdiff_lastInCutEdges_le`.

## Formalization Notes

In `arXiv:2602.01184v1` (Section 3, lines 436–442), Corollary `\label{cor: n more max extra}`
carries over the setup of Corollary `\label{cor: n more max}` without repeating the hypothesis
$\delta_D(v) \in \mathcal{G}_D(v)$, while concluding that there exists a path system witnessing
$\delta_D(v) \in \mathcal{G}_D(v)$ (and invoking Corollary `\label{cor: n more max}` in the
contracted digraph $D'$). On the 4-vertex loopless $0$-rooted digraph `fillableErratumGraph`
(`0 → 1`, `1 → 2`, `1 → 3`, `2 → 3`) with $v = 3$ and $U = \{1, 2, 3\}$, the set $U$ is
$0$-fillable and $\{0 \to 1 \to 3\}$ covers all but $n = 1$ edge of $\delta_D(3)$, yet
$\delta_D(3) \notin \mathcal{G}_D(3)$ (`not_fillable_cut_cover_without_isCoverable`). Both
`exists_cover_inEdgesAt_cut_at_most_n_more` and `ncard_inCut_sdiff_lastInCutEdges_le` include the
intended hypothesis `IsCoverable G r v (inEdgesAt G Set.univ v)` explicitly.
-/

public section

namespace Papers.arxiv_2602_01184

open DirectedMultigraph TauCeti TauCeti.ArrowWalk

/-! ### 1. Cut-Bounded Cover Extension and Tightness Deficit Bound -/

section CutBoundedExtension

universe u v

/-- In an `r`-rooted directed multigraph `G` with `v ≠ r`, if `inEdgesAt G Set.univ v` is coverable
from `r`, `U` is `r`-fillable with `v ∈ U`, and `Ps` is a pairwise edge-disjoint system of simple
`r`–`v` paths missing at most `n` edges of `inEdgesAt G Set.univ v`, then there exists a pairwise
edge-disjoint system `Qs` of simple `r`–`v` paths covering `inEdgesAt G Set.univ v` that uses all
edges in `lastInCutEdges G U Ps` and at most `n` additional edges of `inCut G Set.univ U`. -/
theorem exists_cover_inEdgesAt_cut_at_most_n_more_le {V : Type u} {E : Type v}
    (G : DirectedMultigraph V E) {r v : V} (hv : v ≠ r)
    (hcov : IsCoverable G r v (inEdgesAt G Set.univ v))
    {U : Set V} (hU : IsFillable G r U) (hvU : v ∈ U)
    {n : ℕ} {Ps : Set (ArrowWalk G.ArrowHom r v)}
    (hP : ∀ p ∈ Ps, p.IsPath) (hdisj : Ps.Pairwise (fun p q ↦ Disjoint (edgeSet p) (edgeSet q)))
    (hfin : (inEdgesAt G Set.univ v \ (⋃ p ∈ Ps, edgeSet p)).Finite)
    (hn : (inEdgesAt G Set.univ v \ (⋃ p ∈ Ps, edgeSet p)).ncard ≤ n) :
    ∃ Qs : Set (ArrowWalk G.ArrowHom r v),
      (∀ q ∈ Qs, q.IsPath) ∧
      Qs.Pairwise (fun q₁ q₂ ↦ Disjoint (edgeSet q₁) (edgeSet q₂)) ∧
      inEdgesAt G Set.univ v ⊆ (⋃ q ∈ Qs, edgeSet q) ∧
      lastInCutEdges G U Ps ⊆ (⋃ q ∈ Qs, edgeSet q) ∩ inCut G Set.univ U ∧
      (((⋃ q ∈ Qs, edgeSet q) ∩ inCut G Set.univ U) \ lastInCutEdges G U Ps).Finite ∧
      (((⋃ q ∈ Qs, edgeSet q) ∩ inCut G Set.univ U) \ lastInCutEdges G U Ps).ncard ≤ n := by
  classical
  let G' := contractToRoot G Uᶜ r
  let r' : ContractVert Uᶜ r := ⟨r, Or.inr rfl⟩
  let v' : ContractVert Uᶜ r := ⟨v, Or.inl (not_not.mpr hvU)⟩
  have hv' : v' ≠ r' := fun h ↦ hv (congrArg Subtype.val h)
  have hr' : G'.IsRooted r' := isRooted_contractToRoot G hU.root_notMem
  have hcov' := isCoverable_contractToRoot_of_isCoverable hU.root_notMem hvU hcov
  obtain ⟨Ps', hP', hdisj', hcov_Ps', hlast_Ps'⟩ :=
    liftTerminalSystemToContractToRoot hU.root_notMem hvU hP hdisj
  have him_sub : Subtype.val '' (inEdgesAt G' Set.univ v' \ (⋃ p' ∈ Ps', edgeSet p')) ⊆
      inEdgesAt G Set.univ v \ (⋃ p ∈ Ps, edgeSet p) := by
    rintro _ ⟨e', ⟨⟨_, het⟩, heP'⟩, rfl⟩
    have het_v : G.tgt e'.1 = v := congrArg Subtype.val het
    exact ⟨⟨Set.mem_univ _, het_v⟩, fun heP ↦ heP' ((hcov_Ps' e' het_v).mpr heP)⟩
  have hfin' : (inEdgesAt G' Set.univ v' \ (⋃ p' ∈ Ps', edgeSet p')).Finite :=
    Set.Finite.of_finite_image (hfin.subset him_sub) Subtype.val_injective.injOn
  have hn' : (inEdgesAt G' Set.univ v' \ (⋃ p' ∈ Ps', edgeSet p')).ncard ≤ n := by
    have hcard_im := Set.ncard_image_of_injective
      (inEdgesAt G' Set.univ v' \ (⋃ p' ∈ Ps', edgeSet p')) Subtype.val_injective
    exact hcard_im ▸ (Set.ncard_le_ncard him_sub hfin).trans hn
  obtain ⟨Qs', hQ', hQ'disj, hQ'cov, hQ'r_sub, hQ'r_fin, hQ'r_card⟩ :=
    exists_cover_inEdgesAt_at_most_n_more_le G' hr' hv' hcov' n hP' hdisj' hfin' hn'
  obtain ⟨Qs, hQ, hQdisj, hQcov_iff, hQcut_eq⟩ :=
    backwardExtendContractToRoot hv hvU hU hQ' hQ'disj
  have hlast_eq : lastInCutEdges G U Ps =
      Subtype.val '' {e' : {e : E // G.tgt e ∉ Uᶜ} |
        G'.src e' = r' ∧ e' ∈ (⋃ p' ∈ Ps', edgeSet p')} :=
    (lastInCutEdges_eq_iUnion_terminalSegment U hU.root_notMem hvU hP).trans hlast_Ps'.symm
  have hsdiff_eq : ((⋃ q ∈ Qs, edgeSet q) ∩ inCut G Set.univ U) \ lastInCutEdges G U Ps =
      Subtype.val '' ({e' : {e : E // G.tgt e ∉ Uᶜ} |
        G'.src e' = r' ∧ e' ∈ (⋃ q' ∈ Qs', edgeSet q')} \
          {e' : {e : E // G.tgt e ∉ Uᶜ} |
            G'.src e' = r' ∧ e' ∈ (⋃ p' ∈ Ps', edgeSet p')}) := by
    rw [hQcut_eq, hlast_eq, Set.image_sdiff Subtype.val_injective]
  refine ⟨Qs, hQ, hQdisj, fun e he ↦ ?_, ?_, ?_, ?_⟩
  · have het_U : G.tgt e ∉ Uᶜ := not_not.mpr (he.2 ▸ hvU)
    have he' : (⟨e, het_U⟩ : {e : E // G.tgt e ∉ Uᶜ}) ∈ inEdgesAt G' Set.univ v' :=
      ⟨Set.mem_univ _, Subtype.ext he.2⟩
    exact (hQcov_iff ⟨e, het_U⟩ he.2).mpr (hQ'cov he')
  · rw [hQcut_eq, hlast_eq]; exact Set.image_mono hQ'r_sub
  · rw [hsdiff_eq]; exact hQ'r_fin.image Subtype.val
  · rw [hsdiff_eq, Set.ncard_image_of_injective _ Subtype.val_injective]; exact hQ'r_card

/-- If `v ≠ r`, `inEdgesAt G Set.univ v` is coverable from `r`, `U` is `r`-fillable with `v ∈ U`,
and `Ps` is a pairwise edge-disjoint system of simple `r`–`v` paths covering all but `n` edges of
`inEdgesAt G Set.univ v`, then there exists a pairwise edge-disjoint system `Qs` of simple `r`–`v`
paths covering `inEdgesAt G Set.univ v` that uses all edges in `lastInCutEdges G U Ps` and at most
`n` additional edges of `inCut G Set.univ U`. -/
theorem exists_cover_inEdgesAt_cut_at_most_n_more {V : Type u} {E : Type v}
    (G : DirectedMultigraph V E) {r v : V} (hv : v ≠ r)
    (hcov : IsCoverable G r v (inEdgesAt G Set.univ v))
    {U : Set V} (hU : IsFillable G r U) (hvU : v ∈ U)
    {Ps : Set (ArrowWalk G.ArrowHom r v)}
    (hP : ∀ p ∈ Ps, p.IsPath) (hdisj : Ps.Pairwise (fun p q ↦ Disjoint (edgeSet p) (edgeSet q)))
    (hfin : (inEdgesAt G Set.univ v \ (⋃ p ∈ Ps, edgeSet p)).Finite) {n : ℕ}
    (hn : (inEdgesAt G Set.univ v \ (⋃ p ∈ Ps, edgeSet p)).ncard = n) :
    ∃ Qs : Set (ArrowWalk G.ArrowHom r v),
      (∀ q ∈ Qs, q.IsPath) ∧
      Qs.Pairwise (fun q₁ q₂ ↦ Disjoint (edgeSet q₁) (edgeSet q₂)) ∧
      inEdgesAt G Set.univ v ⊆ (⋃ q ∈ Qs, edgeSet q) ∧
      lastInCutEdges G U Ps ⊆ (⋃ q ∈ Qs, edgeSet q) ∩ inCut G Set.univ U ∧
      (((⋃ q ∈ Qs, edgeSet q) ∩ inCut G Set.univ U) \ lastInCutEdges G U Ps).Finite ∧
      (((⋃ q ∈ Qs, edgeSet q) ∩ inCut G Set.univ U) \ lastInCutEdges G U Ps).ncard ≤ n :=
  exists_cover_inEdgesAt_cut_at_most_n_more_le G hv hcov hU hvU hP hdisj hfin hn.le

/-- If `T` is `v`-tight in `G` with `v ≠ r`, `inEdgesAt G Set.univ v` is coverable from `r`, and
`Ps` is a pairwise edge-disjoint system of simple `r`–`v` paths covering all but `n` edges of
`inEdgesAt G Set.univ v`, then at most `n` edges of `inCut G Set.univ T` lie outside
`lastInCutEdges G T Ps`. -/
theorem ncard_inCut_sdiff_lastInCutEdges_le {V : Type u} {E : Type v}
    (G : DirectedMultigraph V E) {r v : V} (hv : v ≠ r)
    (hcov : IsCoverable G r v (inEdgesAt G Set.univ v))
    {T : Set V} (hT : IsTight G r v T) {Ps : Set (ArrowWalk G.ArrowHom r v)}
    (hP : ∀ p ∈ Ps, p.IsPath) (hdisj : Ps.Pairwise (fun p q ↦ Disjoint (edgeSet p) (edgeSet q)))
    (hfin : (inEdgesAt G Set.univ v \ (⋃ p ∈ Ps, edgeSet p)).Finite) {n : ℕ}
    (hn : (inEdgesAt G Set.univ v \ (⋃ p ∈ Ps, edgeSet p)).ncard = n) :
    (inCut G Set.univ T \ lastInCutEdges G T Ps).Finite ∧
      (inCut G Set.univ T \ lastInCutEdges G T Ps).ncard ≤ n := by
  obtain ⟨Qs, hQ, hQdisj, hQcov, -, hQfin, hQcard⟩ :=
    exists_cover_inEdgesAt_cut_at_most_n_more G hv hcov (hT.isFillable hcov) hT.mem
      hP hdisj hfin hn
  have hTcov := (isTransversal_iff.mp (hT.isTransversal hQ hQdisj hQcov)).1
  have hsub : inCut G Set.univ T \ lastInCutEdges G T Ps ⊆
      ((⋃ q ∈ Qs, edgeSet q) ∩ inCut G Set.univ T) \ lastInCutEdges G T Ps :=
    fun _ ⟨heT, hel⟩ ↦ ⟨⟨hTcov heT, heT⟩, hel⟩
  exact ⟨hQfin.subset hsub, (Set.ncard_le_ncard hsub hQfin).trans hQcard⟩

end CutBoundedExtension

/-! ### 2. Counterexample for Omitted Coverability Hypothesis -/

section ErratumCounterexample

/-- Four-vertex loopless `0`-rooted digraph with edges `0 → 1`, `1 → 2`, `1 → 3`, and `2 → 3`. -/
def fillableErratumGraph : DirectedMultigraph (Fin 4) (Fin 4) where
  src e := match e.1 with | 0 => 0 | 1 => 1 | 2 => 1 | _ => 2
  tgt e := match e.1 with | 0 => 1 | 1 => 2 | 2 => 3 | _ => 3

/-- Source vertex formula for `fillableErratumGraph`. -/
@[simp]
theorem fillableErratumGraph_src (e : Fin 4) :
    fillableErratumGraph.src e = match e.1 with | 0 => 0 | 1 => 1 | 2 => 1 | _ => 2 := by rfl

/-- Target vertex formula for `fillableErratumGraph`. -/
@[simp]
theorem fillableErratumGraph_tgt (e : Fin 4) :
    fillableErratumGraph.tgt e = match e.1 with | 0 => 1 | 1 => 2 | 2 => 3 | _ => 3 := by rfl

/-- Concrete 4-vertex loopless `0`-rooted digraph (`fillableErratumGraph`, `v = 3`) in which
`U = {1, 2, 3}` is `0`-fillable and `Ps = {0 → 1 → 3}` covers all but `1` incoming edge at `3`, yet
`inEdgesAt G Set.univ 3` is not coverable from `0`. -/
theorem not_fillable_cut_cover_without_isCoverable :
    ∃ (V E : Type) (G : DirectedMultigraph V E) (r v : V) (U : Set V)
      (Ps : Set (ArrowWalk G.ArrowHom r v)),
      G.IsLoopless ∧ G.IsRooted r ∧ v ≠ r ∧ IsFillable G r U ∧ v ∈ U ∧
      (∀ p ∈ Ps, p.IsPath) ∧ Ps.Pairwise (fun p q ↦ Disjoint (edgeSet p) (edgeSet q)) ∧
      (inEdgesAt G Set.univ v \ (⋃ p ∈ Ps, edgeSet p)).Finite ∧
      (inEdgesAt G Set.univ v \ (⋃ p ∈ Ps, edgeSet p)).ncard = 1 ∧
      ¬ IsCoverable G r v (inEdgesAt G Set.univ v) := by
  let G := fillableErratumGraph
  let U : Set (Fin 4) := {1, 2, 3}
  let p₀ : ArrowWalk G.ArrowHom (0 : Fin 4) 3 :=
    ((nil 0).cons ⟨0, rfl, rfl⟩).cons ⟨2, rfl, rfl⟩
  let q₀ : ArrowWalk G.ArrowHom (0 : Fin 4) 1 :=
    (nil 0).cons ⟨0, rfl, rfl⟩
  have hcutU : inCut G Set.univ U = {0} := by
    ext e; fin_cases e <;> simp [G, U]
  have hfillU : IsFillable G (0 : Fin 4) U := by
    refine ⟨by decide, fun e ↦ castEnd (by
      have he0 : e.1 = 0 := Set.mem_singleton_iff.mp (hcutU ▸ e.2)
      simp [he0, G]) q₀, fun e ↦ ?_, fun e₁ e₂ hne ↦ ?_, fun e ↦ ?_⟩
    · have he0 : e.1 = 0 := Set.mem_singleton_iff.mp (hcutU ▸ e.2)
      refine (isSetPath_root_iff (by decide) e.2.2.2 _).mpr ⟨?_, fun w hw hwt hwU ↦ ?_⟩
      · rw [isPath_castEnd, isPath_def, vertices_cons, vertices_nil]; decide
      · rw [vertices_castEnd, vertices_cons, vertices_nil,
          List.concat_eq_append, List.mem_append, List.mem_singleton, List.mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact absurd hwU (by decide)
        · exact absurd (by simp [he0, G] : (1 : Fin 4) = G.tgt e.1) hwt
    · have h1 : e₁.1 = 0 := Set.mem_singleton_iff.mp (hcutU ▸ e₁.2)
      have h2 : e₂.1 = 0 := Set.mem_singleton_iff.mp (hcutU ▸ e₂.2)
      exact (hne (Subtype.ext (h1.trans h2.symm))).elim
    · have he0 : e.1 = 0 := Set.mem_singleton_iff.mp (hcutU ▸ e.2)
      rw [edgeSet_castEnd]; simp [he0, q₀]
  have hp₀_edges : edgeSet p₀ = {0, 2} := by
    ext a
    change a ∈ edgeSet (((nil (0 : Fin 4)).cons ⟨0, rfl, rfl⟩).cons ⟨2, rfl, rfl⟩) ↔
      a ∈ ({0, 2} : Set (Fin 4))
    rw [edgeSet_cons, edgeSet_cons, edgeSet_nil]
    fin_cases a <;> decide
  have hmiss : inEdgesAt G Set.univ (3 : Fin 4) \ (⋃ p ∈ ({p₀} : Set _), edgeSet p) = {3} := by
    ext e
    rw [Set.mem_sdiff, Set.mem_iUnion₂]
    simp only [Set.mem_singleton_iff, exists_prop, exists_eq_left, hp₀_edges]
    fin_cases e <;> simp [G]
  refine ⟨Fin 4, Fin 4, G, 0, 3, U, {p₀}, ?_, ?_, by decide, hfillU, by decide, ?_,
    Set.pairwise_singleton _ _, hmiss ▸ Set.finite_singleton _,
    by rw [hmiss, Set.ncard_singleton], ?_⟩
  · rw [isLoopless_def]; intro e; fin_cases e <;> decide
  · rw [isRooted_iff]; intro e; fin_cases e <;> decide
  · rintro p rfl
    rw [isPath_def, vertices_cons, vertices_cons, vertices_nil]; decide
  · rintro ⟨-, Qs, hQ, hQdisj, hQcov⟩
    obtain ⟨q₂, hq₂, h2m⟩ := Set.mem_iUnion₂.mp
      (hQcov (show (2 : Fin 4) ∈ inEdgesAt G Set.univ 3 by simp [G]))
    obtain ⟨q₃, hq₃, h3m⟩ := Set.mem_iUnion₂.mp
      (hQcov (show (3 : Fin 4) ∈ inEdgesAt G Set.univ 3 by simp [G]))
    have hne : q₂ ≠ q₃ := by
      rintro rfl
      have h2 := (isPath_mem_edgeSet_tgt_eq_iff_eq_lastEdge (by decide) (hQ q₂ hq₂) h2m).mp
        (by decide : G.tgt 2 = 3)
      have h3 := (isPath_mem_edgeSet_tgt_eq_iff_eq_lastEdge (by decide) (hQ q₂ hq₂) h3m).mp
        (by decide : G.tgt 3 = 3)
      exact absurd (h2.trans h3.symm) (by decide)
    have h0_mem : ∀ q : ArrowWalk G.ArrowHom (0 : Fin 4) 3, (0 : Fin 4) ∈ edgeSet q :=
      fun q ↦ by
        obtain ⟨a, ha, hacut, -⟩ :=
          exists_last_inCut_edge q (by decide : (0 : Fin 4) ∉ U) (by decide : (3 : Fin 4) ∈ U)
        have ha0 : a = 0 := Set.mem_singleton_iff.mp (hcutU ▸ hacut)
        exact ha0 ▸ ha
    exact Set.disjoint_left.mp (hQdisj hq₂ hq₃ hne) (h0_mem q₂) (h0_mem q₃)

end ErratumCounterexample

end Papers.arxiv_2602_01184
