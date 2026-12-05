module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mauro Lucci, Diego Delle Donne, Mariana
   Escalante, "Capacitated power dominating set problem: a solution approach based on forbidden
   propagation sets", arXiv:2605.18533, https://arxiv.org/abs/2605.18533v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_18533.Basic
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-!
# Forbidden Propagation Sets, Minimality Characterizations, Two-Cycle Classification, and EFPS

Formalization under standard Lean axioms of the structural theory of forbidden propagation sets
(FPSs), minimal FPSs, minimum-cardinality FPSs, and extended forbidden propagation sets (EFPSs):

1. **Forbidden propagation sets and acyclicity**: `isAcyclic_precDigraph_appliedPropagations`,
   `cycles_precDigraph_appliedPropagations_eq_empty`, `IsFPS`, `IsFPS.mono`,
   `two_le_ncard_of_isFPS`, `ncard_appliedPropagations_inter_le_sub_one`, `MinimallyImposes`,
   `IsMinimalFPS`, `exists_isMinimalFPS_subset`, and the counterexample separating minimal
   imposition from minimal FPSs on `exampleGraph`.
2. **Minimality characterizations**: `exists_mem_cycle_phi_inter_eq_singleton`,
   `MinimallyImposes.noRedundantIncoming`, `IsMinimalFPS.noRedundantIncoming`,
   `minimallyImposes_iff_exists_choice`, `minimallyImposes_iff_exists_fin_choice`,
   `MinimallyImposes.finite`, `MinimallyImposes.ncard_eq`, `IsMinimalFPS.finite`,
   `ncard_minimallyImposes_subsets`, `isMinimalFPS_of_isChordlessCycle_of_minimallyImposes`,
   `IsMinimalFPS.existsUnique_mem_cycles`, `IsMinimalFPS.ncard_cycles_eq_one`,
   `uniqueCycleOfMinimalFPS`, `isChordlessCycle_uniqueCycleOfMinimalFPS`, and
   `characterization_minimalFPS`, together with concrete witness evaluations on `exampleGraph` and
   `SimpleGraph.cycleGraph 6`.
3. **Minimum-cardinality FPSs and repaired two-cycle characterization**: `minFPS2`,
   `mem_minFPS2_iff_isFPS_and_ncard_eq_two`, `IsDirectPrecedence`, `IsIndirectPrecedence`,
   `LiteralProp3Case4`, `not_literalProp3Case4`, `counterexample_literal_prop3_exampleGraph`,
   `mem_minFPS2_case1`–`mem_minFPS2_case4`, and `mem_minFPS2_iff`.
4. **Extended forbidden propagation sets**: `efps`, `phiCycle`, `efps_eq_phiCycle`,
   `isFPS_phiCycle`, `ncard_phiCycle_eq_sum`, `le_ncard_phiCycle`,
   `ncard_appliedPropagations_inter_phiCycle_le`, and `IsMinimalFPS.subset_phiCycle_uniqueCycle`.

## Source correspondence
- `main.tex` (`\label{sec.fps}`, lines 489–1203):
  - `\label{lemma.DAG}` (line 494): `isAcyclic_precDigraph_appliedPropagations`,
    `cycles_precDigraph_appliedPropagations_eq_empty`.
  - `\label{def.FPS}` (line 511): `IsFPS`, `IsFPS.mono`, `not_isFPS_empty`,
    `not_isFPS_singleton`, `two_le_ncard_of_isFPS`.
  - `\label{remark.fps}` (line 517): `ncard_appliedPropagations_inter_le_sub_one`,
    `ncard_appliedPropagations_inter_le_sub_one_of_finite`.
  - `\label{def.minimal.FPS}` (line 526) & `\label{fig.fps}` (lines 535–538):
    `MinimallyImposes`, `IsMinimalFPS`, `MinimallyImposes.isFPS`,
    `IsMinimalFPS.minimallyImposes`, `exists_isMinimalFPS_subset`,
    `fig3_counterexample_minimallyImposes_not_isMinimalFPS`.
  - `\label{remark.FPS.minimally.impose.cycle}` (line 651),
    `\label{lemma.minimally.impose.implies.no.redundancy}` (line 658),
    `\label{corollary.minimal.implies.no.redundancy}` (line 674):
    `exists_mem_cycle_phi_inter_eq_singleton`, `MinimallyImposes.noRedundantIncoming`,
    `IsMinimalFPS.noRedundantIncoming`.
  - `\label{prop.minimally.impose}` (line 680), Corollary 2 (lines 818–821), & `\label{fig.efps}`
    (lines 709–713): `minimallyImposes_iff_exists_choice`,
    `minimallyImposes_iff_exists_fin_choice`, `MinimallyImposes.finite`,
    `MinimallyImposes.ncard_eq`, `IsMinimalFPS.finite`, `ncard_minimallyImposes_subsets`,
    `ncard_minimallyImposes_subsets_eq_prod_cycle`, `fig4_ncard_minimallyImposes_exampleGraph`.
  - `\label{lemma.chordless.implies.minimal}` (line 826),
    `\label{lemma.minimal.implies.exactly.one.cycle}` (line 856), `\label{fig.chord}`
    (lines 880–884), `\label{lemma.minimal.implies.chordless}` (line 993), &
    `\label{prop.characterization.minimal.FPS}` (line 1025):
    `isMinimalFPS_of_isChordlessCycle_of_minimallyImposes`, `IsMinimalFPS.existsUnique_mem_cycles`,
    `IsMinimalFPS.ncard_cycles_eq_one`, `uniqueCycleOfMinimalFPS`,
    `isChordlessCycle_uniqueCycleOfMinimalFPS_self`, `fig5_chord_cycleGraph6`,
    `isChordlessCycle_uniqueCycleOfMinimalFPS`, `characterization_minimalFPS`.
  - `\label{prop.fps.2-cycles}` & `\label{fig.fps.length.2}` (lines 1035–1165): `minFPS2`,
    `mem_minFPS2_iff_isFPS_and_ncard_eq_two`, `IsDirectPrecedence`, `IsIndirectPrecedence`,
    `LiteralProp3Case4`, `not_literalProp3Case4`, `counterexample_literal_prop3_exampleGraph`,
    `mem_minFPS2_case1`–`mem_minFPS2_case4`, `mem_minFPS2_iff`.
  - `\label{subsec.efps}` (`\label{def.efps}`, lines 1166–1203): `efps`, `phiCycle`,
    `efps_eq_phiCycle`, `isFPS_phiCycle`, `ncard_phiCycle_eq_sum`, `le_ncard_phiCycle`,
    `ncard_appliedPropagations_inter_phiCycle_le`, `IsMinimalFPS.subset_phiCycle_uniqueCycle`.

## Formalization Notes
- Proposition 3 item 4 (`\label{prop.fps.2-cycles}`, `main.tex`
  line 1136) has a typographical slip writing $u, v \in N(u) \cap N(v)$ instead of
  $u, v \in N(x) \cap N(w)$ (equivalently $x, w \in N(u) \cap N(v)$, as in Figure 6(iv) and line
  1159 of the paper's proof). Since simple graphs are loopless, `LiteralProp3Case4` is
  identically false (`not_literalProp3Case4`), while the running example `exampleGraph` exhibits
  `F = {(2, 1), (0, 3)} ∈ minFPS2 exampleGraph exampleVP` outside Cases 1–3 and `LiteralProp3Case4`
  (`counterexample_literal_prop3_exampleGraph`). The repaired characterization `mem_minFPS2_iff`
  replaces the neighborhood condition with `u, v ∈ G.neighborSet x ∩ G.neighborSet w`.
-/

@[expose] public section

namespace Papers.arxiv_2605_18533

/-! ### 1. Forbidden Propagation Sets and Acyclicity -/

section ForbiddenSets
variable {V : Type*}

private lemma eq_of_mem_cycles_snd {D : Digraph V} {C : Set (V × V)} (hC : C ∈ cycles D)
    {e₁ e₂ : V × V} (h₁ : e₁ ∈ C) (h₂ : e₂ ∈ C) (hs : e₁.2 = e₂.2) : e₁ = e₂ := by
  rcases e₁ with ⟨u₁, v₁⟩
  rcases e₂ with ⟨u₂, v₂⟩
  obtain rfl : v₁ = v₂ := hs
  exact Prod.ext (eq_of_mem_cycles_snd_eq hC h₁ h₂) rfl

private lemma ncard_image_of_injOn_finite {α β : Type*} {f : α → β} {s : Set α}
    (hs : s.Finite) (hinj : Set.InjOn f s) : (f '' s).ncard = s.ncard := by
  classical
  have hcoe : f '' s = ((hs.toFinset.image f : Finset β) : Set β) := by ext; simp
  rw [hcoe, Set.ncard_coe_finset, Finset.card_image_of_injOn (by simpa using hinj),
    ← Set.ncard_coe_finset, Set.Finite.coe_toFinset]

/-- Positive-length reachability in `precDigraph G (appliedPropagations steps)` strictly increases
step index in any proper calculation. -/
private lemma exists_step_lt_of_transGen_precDigraph {G : SimpleGraph V} {V_P : Set V}
    {ρ : DomAssignment G} {steps : List (RuleStep V)} (hprop : IsProperCalculation G V_P ρ steps)
    {u v : V} (huv : Relation.TransGen (precDigraph G (appliedPropagations steps)).Adj u v) :
    ∃ i j : Fin steps.length, i < j ∧ steps[i].target = u ∧ steps[j].target = v := by
  induction huv with
  | single hadj =>
    obtain ⟨p, hp, he⟩ := mem_psi.mp hadj
    exact exists_step_lt_of_mem_appliedPropagations_of_mem_psiSingle hprop hp he
  | @tail w v _ hwv ih =>
    obtain ⟨i, j, hij, hi, hj⟩ := ih
    obtain ⟨p, hp, he⟩ := mem_psi.mp hwv
    obtain ⟨a, b, hab, ha, hb⟩ :=
      exists_step_lt_of_mem_appliedPropagations_of_mem_psiSingle hprop hp he
    have hja : j = a := hprop.eq_of_target_eq (hj.trans ha.symm)
    exact ⟨i, b, lt_trans hij (hja ▸ hab), hi, hb⟩

/-- For any assignment `ρ` and proper calculation `steps` of `ρ.monitoredSet V_P`, the precedence
digraph of the applied propagations is acyclic. -/
theorem isAcyclic_precDigraph_appliedPropagations {G : SimpleGraph V} {V_P : Set V}
    {ρ : DomAssignment G} {steps : List (RuleStep V)}
    (hprop : IsProperCalculation G V_P ρ steps) :
    (precDigraph G (appliedPropagations steps)).IsAcyclic := by
  intro v hv
  obtain ⟨i, j, hij, hi, hj⟩ := exists_step_lt_of_transGen_precDigraph hprop hv
  exact hij.ne (hprop.eq_of_target_eq (hi.trans hj.symm))

/-- For any assignment `ρ` and proper calculation `steps` of `ρ.monitoredSet V_P`, the precedence
digraph of the applied propagations contains no simple directed cycles. -/
theorem cycles_precDigraph_appliedPropagations_eq_empty {G : SimpleGraph V} {V_P : Set V}
    {ρ : DomAssignment G} {steps : List (RuleStep V)}
    (hprop : IsProperCalculation G V_P ρ steps) :
    cycles (precDigraph G (appliedPropagations steps)) = ∅ :=
  cycles_eq_empty_iff_isAcyclic.mpr (isAcyclic_precDigraph_appliedPropagations hprop)

/-- A subset `F ⊆ potProp G V_P` is a forbidden propagation set (FPS) if its precedence digraph
`precDigraph G F` contains at least one simple directed cycle. -/
def IsFPS (G : SimpleGraph V) (V_P : Set V) (F : Set (V × V)) : Prop :=
  F ⊆ potProp G V_P ∧ (cycles (precDigraph G F)).Nonempty

theorem isFPS_def (G : SimpleGraph V) (V_P : Set V) (F : Set (V × V)) :
    IsFPS G V_P F = (F ⊆ potProp G V_P ∧ (cycles (precDigraph G F)).Nonempty) := rfl

@[grind =] theorem isFPS_iff {G : SimpleGraph V} {V_P : Set V} {F : Set (V × V)} :
    IsFPS G V_P F ↔ F ⊆ potProp G V_P ∧ (cycles (precDigraph G F)).Nonempty := .rfl

theorem IsFPS.subset_potProp {G : SimpleGraph V} {V_P : Set V} {F : Set (V × V)}
    (hF : IsFPS G V_P F) : F ⊆ potProp G V_P := hF.1

theorem IsFPS.nonempty_cycles {G : SimpleGraph V} {V_P : Set V} {F : Set (V × V)}
    (hF : IsFPS G V_P F) : (cycles (precDigraph G F)).Nonempty := hF.2

theorem isFPS_iff_subset_potProp_and_not_isAcyclic {G : SimpleGraph V} {V_P : Set V}
    {F : Set (V × V)} :
    IsFPS G V_P F ↔ F ⊆ potProp G V_P ∧ ¬ (precDigraph G F).IsAcyclic := by
  rw [isFPS_iff, cycles_nonempty_iff_not_isAcyclic]

/-- Upward closure of FPSs inside `potProp G V_P`: any superset `F₂ ⊆ potProp G V_P` of an FPS
`F₁` is again an FPS. -/
theorem IsFPS.mono {G : SimpleGraph V} {V_P : Set V} {F₁ F₂ : Set (V × V)}
    (hF₁ : IsFPS G V_P F₁) (h₁₂ : F₁ ⊆ F₂) (h₂ : F₂ ⊆ potProp G V_P) : IsFPS G V_P F₂ :=
  ⟨h₂, hF₁.2.mono (cycles_mono (precDigraph_mono h₁₂))⟩

/-- Any finite FPS has cardinality at least `2`. -/
theorem two_le_ncard_of_isFPS {G : SimpleGraph V} {V_P : Set V} {F : Set (V × V)}
    (hF : IsFPS G V_P F) (hfin : F.Finite) : 2 ≤ F.ncard := by
  obtain ⟨C, hC⟩ := hF.2
  have hC2 : 2 ≤ C.ncard :=
    two_le_ncard_of_mem_cycles_of_isLoopless (isLoopless_precDigraph G F) hC
  have hinj : Set.InjOn (phiUnique G V_P F) C := fun e₁ he₁ e₂ he₂ heq ↦
    eq_of_mem_cycles_snd hC he₁ he₂ (by simpa only [phiUnique_snd] using congrArg Prod.snd heq)
  have himg_sub : phiUnique G V_P F '' C ⊆ F := by
    rintro _ ⟨e, he, rfl⟩
    exact (phiUnique_mem hF.1 (adj_of_mem_cycles hC he)).2
  rw [← ncard_image_of_injOn_finite (finite_of_mem_cycles hC) hinj] at hC2
  exact hC2.trans (Set.ncard_le_ncard himg_sub hfin)

/-- The empty set is never an FPS. -/
theorem not_isFPS_empty {G : SimpleGraph V} {V_P : Set V} : ¬ IsFPS G V_P ∅ := by
  intro hF
  have h2 := two_le_ncard_of_isFPS hF Set.finite_empty
  simp at h2

/-- No singleton propagation set is an FPS. -/
theorem not_isFPS_singleton {G : SimpleGraph V} {V_P : Set V} (p : V × V) :
    ¬ IsFPS G V_P {p} := by
  intro hF
  have h2 := two_le_ncard_of_isFPS hF (Set.finite_singleton p)
  simp at h2

/-- Any proper calculation applies at most `F.ncard - 1` propagations from a finite FPS `F`. -/
theorem ncard_appliedPropagations_inter_le_sub_one {G : SimpleGraph V} {V_P : Set V}
    {ρ : DomAssignment G} {steps : List (RuleStep V)}
    (hprop : IsProperCalculation G V_P ρ steps) {F : Set (V × V)} (hF : IsFPS G V_P F)
    (hfin : F.Finite) :
    (appliedPropagations steps ∩ F).ncard ≤ F.ncard - 1 := by
  have hnot_sub : ¬ F ⊆ appliedPropagations steps := by
    intro hsub
    obtain ⟨C, hC⟩ := hF.2
    have hmem : C ∈ cycles (precDigraph G (appliedPropagations steps)) :=
      cycles_mono (precDigraph_mono hsub) hC
    rw [cycles_precDigraph_appliedPropagations_eq_empty hprop] at hmem
    exact hmem
  obtain ⟨p, hpF, hpnot⟩ := Set.not_subset.mp hnot_sub
  have hsub_diff : appliedPropagations steps ∩ F ⊆ F \ {p} := fun q ⟨hqR, hqF⟩ ↦
    ⟨hqF, fun hqp ↦ hpnot (Set.mem_singleton_iff.mp hqp ▸ hqR)⟩
  have hle : (appliedPropagations steps ∩ F).ncard ≤ (F \ {p}).ncard :=
    Set.ncard_le_ncard hsub_diff (hfin.subset Set.sdiff_subset)
  have hadd : (F \ {p}).ncard + 1 = F.ncard := Set.ncard_sdiff_singleton_add_one hpF hfin
  omega

/-- Finite-vertex specialization of `ncard_appliedPropagations_inter_le_sub_one`. -/
theorem ncard_appliedPropagations_inter_le_sub_one_of_finite [Finite V] {G : SimpleGraph V}
    {V_P : Set V} {ρ : DomAssignment G} {steps : List (RuleStep V)}
    (hprop : IsProperCalculation G V_P ρ steps) {F : Set (V × V)} (hF : IsFPS G V_P F) :
    (appliedPropagations steps ∩ F).ncard ≤ F.ncard - 1 :=
  ncard_appliedPropagations_inter_le_sub_one hprop hF (Set.toFinite F)

/-- `F` is an FPS that minimally imposes the cycle `C` if `F ⊆ potProp G V_P`, `C` is a cycle of
`precDigraph G F`, and deleting any propagation from `F` destroys the cycle `C`. -/
def MinimallyImposes (G : SimpleGraph V) (V_P : Set V) (C F : Set (V × V)) : Prop :=
  F ⊆ potProp G V_P ∧ C ∈ cycles (precDigraph G F) ∧
    ∀ p ∈ F, C ∉ cycles (precDigraph G (F \ {p}))

theorem minimallyImposes_def (G : SimpleGraph V) (V_P : Set V) (C F : Set (V × V)) :
    MinimallyImposes G V_P C F =
      (F ⊆ potProp G V_P ∧ C ∈ cycles (precDigraph G F) ∧
        ∀ p ∈ F, C ∉ cycles (precDigraph G (F \ {p}))) := rfl

@[simp, grind =] theorem minimallyImposes_iff {G : SimpleGraph V} {V_P : Set V}
    {C F : Set (V × V)} :
    MinimallyImposes G V_P C F ↔
      F ⊆ potProp G V_P ∧ C ∈ cycles (precDigraph G F) ∧
        ∀ p ∈ F, C ∉ cycles (precDigraph G (F \ {p})) := .rfl

/-- Every propagation set minimally imposing a cycle is a forbidden propagation set. -/
theorem MinimallyImposes.isFPS {G : SimpleGraph V} {V_P : Set V} {C F : Set (V × V)}
    (h : MinimallyImposes G V_P C F) : IsFPS G V_P F :=
  ⟨h.1, ⟨C, h.2.1⟩⟩

/-- A propagation set `F` is a minimal FPS if `F` is an FPS and no proper subset `F \ {p}`
(`p ∈ F`) is an FPS. -/
def IsMinimalFPS (G : SimpleGraph V) (V_P : Set V) (F : Set (V × V)) : Prop :=
  IsFPS G V_P F ∧ ∀ p ∈ F, ¬ IsFPS G V_P (F \ {p})

theorem isMinimalFPS_def (G : SimpleGraph V) (V_P : Set V) (F : Set (V × V)) :
    IsMinimalFPS G V_P F = (IsFPS G V_P F ∧ ∀ p ∈ F, ¬ IsFPS G V_P (F \ {p})) := rfl

@[simp, grind =] theorem isMinimalFPS_iff {G : SimpleGraph V} {V_P : Set V} {F : Set (V × V)} :
    IsMinimalFPS G V_P F ↔ IsFPS G V_P F ∧ ∀ p ∈ F, ¬ IsFPS G V_P (F \ {p}) := .rfl

/-- Every minimal FPS minimally imposes every cycle in its precedence digraph. -/
theorem IsMinimalFPS.minimallyImposes {G : SimpleGraph V} {V_P : Set V} {C F : Set (V × V)}
    (hF : IsMinimalFPS G V_P F) (hC : C ∈ cycles (precDigraph G F)) :
    MinimallyImposes G V_P C F :=
  ⟨hF.1.1, hC, fun p hp hC' ↦
    hF.2 p hp ⟨Set.sdiff_subset.trans hF.1.1, ⟨C, hC'⟩⟩⟩

/-- Every finite FPS contains a minimal FPS. -/
theorem exists_isMinimalFPS_subset {G : SimpleGraph V} {V_P : Set V} {F : Set (V × V)}
    (hF : IsFPS G V_P F) (hfin : F.Finite) :
    ∃ F' ⊆ F, IsMinimalFPS G V_P F' := by
  classical
  let P : ℕ → Prop := fun n ↦ ∃ F' ⊆ F, IsFPS G V_P F' ∧ F'.ncard = n
  have hex : ∃ n, P n := ⟨F.ncard, F, Set.Subset.rfl, hF, rfl⟩
  obtain ⟨F', hF'sub, hF'fps, hF'card⟩ := Nat.find_spec hex
  have hF'fin : F'.Finite := hfin.subset hF'sub
  refine ⟨F', hF'sub, hF'fps, fun p hp hsub_fps ↦ ?_⟩
  have hadd : (F' \ {p}).ncard + 1 = F'.ncard := Set.ncard_sdiff_singleton_add_one hp hF'fin
  have hlt : (F' \ {p}).ncard < Nat.find hex := by omega
  exact Nat.find_min hex hlt ⟨F' \ {p}, Set.sdiff_subset.trans hF'sub, hsub_fps, rfl⟩

/-- Concrete running-example witness showing that minimally imposing a cycle does not imply being
a minimal FPS. -/
theorem fig3_counterexample_minimallyImposes_not_isMinimalFPS :
    let F₁ : Set (Fin 7 × Fin 7) := {(0, 1), (1, 2), (2, 3)}
    let F₂ : Set (Fin 7 × Fin 7) := {(0, 1), (2, 3)}
    MinimallyImposes exampleGraph exampleVP (cycleArcSet [3, 1, 2]) F₁ ∧
      ¬ IsMinimalFPS exampleGraph exampleVP F₁ ∧
      F₂ ⊂ F₁ ∧ IsMinimalFPS exampleGraph exampleVP F₂ := by
  intro F₁ F₂
  have h0vp : (0 : Fin 7) ∈ exampleVP := Or.inl rfl
  have h1vp : (1 : Fin 7) ∈ exampleVP := Or.inr (Or.inl rfl)
  have h2vp : (2 : Fin 7) ∈ exampleVP := Or.inr (Or.inr (Or.inl rfl))
  have hF₁pot : F₁ ⊆ potProp exampleGraph exampleVP := by
    rintro p (rfl | rfl | rfl)
    · exact ⟨h0vp, by decide⟩
    · exact ⟨h1vp, by decide⟩
    · exact ⟨h2vp, by decide⟩
  have hC₁ : cycleArcSet [3, 1, 2] ∈ cycles (precDigraph exampleGraph F₁) := by
    refine ⟨[3, 1, 2], isDirectedCycle_iff_cycleArcList.mpr ⟨by simp, by decide, fun e he ↦ ?_⟩,
      rfl⟩
    simp only [cycleArcList_cons, List.cons_append, List.nil_append] at he
    have he' : e = (3, 1) ∨ e = (1, 2) ∨ e = (2, 3) := by simpa using he
    rcases he' with rfl | rfl | rfl
    · exact mem_psi.mpr ⟨(0, 1), by simp [F₁], rfl, Or.inr (by decide), by decide⟩
    · exact mem_psi.mpr ⟨(1, 2), by simp [F₁], rfl, Or.inl rfl, by decide⟩
    · exact mem_psi.mpr ⟨(2, 3), by simp [F₁], rfl, Or.inl rfl, by decide⟩
  have hmin₁ : MinimallyImposes exampleGraph exampleVP (cycleArcSet [3, 1, 2]) F₁ := by
    refine ⟨hF₁pot, hC₁, fun p hp hC' ↦ ?_⟩
    rcases hp with rfl | rfl | rfl <;>
      [obtain ⟨q, ⟨rfl | rfl | rfl, hne⟩, hpsi⟩ :=
          mem_psi.mp (adj_of_mem_cycles hC' (e := (3, 1)) (by simp));
       obtain ⟨q, ⟨rfl | rfl | rfl, hne⟩, hpsi⟩ :=
          mem_psi.mp (adj_of_mem_cycles hC' (e := (1, 2)) (by simp));
       obtain ⟨q, ⟨rfl | rfl | rfl, hne⟩, hpsi⟩ :=
          mem_psi.mp (adj_of_mem_cycles hC' (e := (2, 3)) (by simp))] <;>
      first | exact hne rfl | exact absurd (mem_psiSingle.mp hpsi).1 (by decide)
  have hF₂sub : F₂ ⊂ F₁ := ⟨by intro p hp; rcases hp with rfl | rfl <;> simp [F₁], fun hsub ↦ by
    have : ((1 : Fin 7), (2 : Fin 7)) ∈ F₂ := hsub (by simp [F₁])
    simp [F₂] at this⟩
  have hF₂fps : IsFPS exampleGraph exampleVP F₂ := by
    refine ⟨hF₂sub.1.trans hF₁pot, cycleArcSet [3, 1], [3, 1],
      isDirectedCycle_iff_cycleArcList.mpr ⟨by simp, by decide, fun e he ↦ ?_⟩, rfl⟩
    rcases (by simpa using he : e = (3, 1) ∨ e = (1, 3)) with rfl | rfl
    · exact mem_psi.mpr ⟨(0, 1), by simp [F₂], rfl, Or.inr (by decide), by decide⟩
    · exact mem_psi.mpr ⟨(2, 3), by simp [F₂], rfl, Or.inr (by decide), by decide⟩
  have hF₂min : IsMinimalFPS exampleGraph exampleVP F₂ := by
    refine ⟨hF₂fps, fun p hp hsub_fps ↦ ?_⟩
    have h2 := two_le_ncard_of_isFPS hsub_fps (Set.toFinite _)
    have hcard₂ : F₂.ncard = 2 := Set.ncard_pair (by decide)
    have hadd := Set.ncard_sdiff_singleton_add_one hp (Set.toFinite F₂)
    omega
  have hnot_min₁ : ¬ IsMinimalFPS exampleGraph exampleVP F₁ := fun h ↦ by
    have hdiff : F₁ \ {(1, 2)} = F₂ := by
      ext p
      simp only [Set.mem_sdiff, Set.mem_singleton_iff, F₁, F₂, Set.mem_insert_iff]
      exact ⟨fun ⟨hp, hne⟩ ↦ by rcases hp with rfl | rfl | rfl <;> simp_all,
        fun hp ↦ by rcases hp with rfl | rfl <;> simp⟩
    exact h.2 (1, 2) (by simp [F₁]) (hdiff ▸ hF₂fps)
  exact ⟨hmin₁, hnot_min₁, hF₂sub, hF₂min⟩

end ForbiddenSets

/-! ### 2. Minimality Characterizations -/

section MinimalityCharacterizations
variable {V : Type*}

/-- For every `p ∈ F` in a set `F` minimally imposing `C`, some arc `e ∈ C` has
`phi G V_P e ∩ F = {p}`. -/
theorem exists_mem_cycle_phi_inter_eq_singleton {G : SimpleGraph V} {V_P : Set V}
    {C F : Set (V × V)} (hC : C ∈ cycles (fullPrecDigraph G V_P))
    (hMin : MinimallyImposes G V_P C F) :
    ∀ p ∈ F, ∃ e ∈ C, phi G V_P e ∩ F = {p} := by
  intro p hp
  have hnot_all : ¬ ∀ e ∈ C, (precDigraph G (F \ {p})).Adj e.1 e.2 := fun hall ↦
    hMin.2.2 p hp (mem_cycles_of_forall_adj hC hall)
  push Not at hnot_all
  obtain ⟨e, heC, henot⟩ := hnot_all
  refine ⟨e, heC, Set.Subset.antisymm ?_ ?_⟩
  · intro q ⟨hqphi, hqF⟩
    by_contra hqp
    exact henot (mem_psi.mpr ⟨q, ⟨hqF, Set.mem_singleton_iff.not.mpr hqp⟩,
      (mem_psiSingle_iff_mem_phi (hMin.1 hqF)).mpr hqphi⟩)
  · obtain ⟨q, hqphi, hqF⟩ :=
      nonempty_phi_inter_of_adj_precDigraph hMin.1 (adj_of_mem_cycles hMin.2.1 heC)
    have hqp : q = p := by
      by_contra hne
      exact henot (mem_psi.mpr
        ⟨q, ⟨hqF, Set.mem_singleton_iff.not.mpr hne⟩,
          (mem_psiSingle_iff_mem_phi (hMin.1 hqF)).mpr hqphi⟩)
    exact Set.singleton_subset_iff.mpr ⟨hqp ▸ hqphi, hp⟩

private lemma exists_mem_cycle_phi_inter_eq_singleton_aux {G : SimpleGraph V} {V_P : Set V}
    {C F : Set (V × V)} (hMin : MinimallyImposes G V_P C F) :
    ∀ p ∈ F, ∃ e ∈ C, phi G V_P e ∩ F = {p} :=
  exists_mem_cycle_phi_inter_eq_singleton (cycles_mono (precDigraph_mono hMin.1) hMin.2.1) hMin

/-- Any propagation set `F` that minimally imposes a cycle `C` has no redundant incoming
propagations. -/
theorem MinimallyImposes.noRedundantIncoming {G : SimpleGraph V} {V_P : Set V}
    {C F : Set (V × V)} (hC : C ∈ cycles (fullPrecDigraph G V_P))
    (hMin : MinimallyImposes G V_P C F) :
    NoRedundantIncoming F := by
  intro p p' hp hp' hsnd
  obtain ⟨e, he, hpe⟩ := exists_mem_cycle_phi_inter_eq_singleton hC hMin p hp
  obtain ⟨e', he', hp'e'⟩ := exists_mem_cycle_phi_inter_eq_singleton hC hMin p' hp'
  have hp_in : p ∈ phi G V_P e := (hpe ▸ Set.mem_singleton p).1
  have hp'_in : p' ∈ phi G V_P e' := (hp'e' ▸ Set.mem_singleton p').1
  have hesnd : e.2 = e'.2 := (snd_eq_of_mem_phi hp_in).symm.trans
    (hsnd.trans (snd_eq_of_mem_phi hp'_in))
  have heeq : e = e' := eq_of_mem_cycles_snd hC he he' hesnd
  have hsingle : ({p} : Set (V × V)) = {p'} := hpe.symm.trans (heeq ▸ hp'e')
  exact Set.singleton_eq_singleton_iff.mp hsingle

/-- Every minimal FPS has no redundant incoming propagations. -/
theorem IsMinimalFPS.noRedundantIncoming {G : SimpleGraph V} {V_P : Set V} {F : Set (V × V)}
    (hF : IsMinimalFPS G V_P F) : NoRedundantIncoming F := by
  obtain ⟨C, hC⟩ := hF.1.2
  exact (hF.minimallyImposes hC).noRedundantIncoming
    (cycles_mono (precDigraph_mono hF.1.1) hC)

/-- Setwise characterization of `MinimallyImposes`: `F'` minimally imposes `C` iff `F'` chooses
exactly one propagation from `phi G V_P e` for each arc `e ∈ C`. -/
theorem minimallyImposes_iff_exists_choice {G : SimpleGraph V} {V_P : Set V}
    {F C F' : Set (V × V)} (hF : IsFPS G V_P F) (hC : C ∈ cycles (precDigraph G F))
    (hsub : F' ⊆ F) :
    MinimallyImposes G V_P C F' ↔
      ∃ f : C → V × V, (∀ e : C, f e ∈ phi G V_P e.1) ∧ F' = Set.range f := by
  refine ⟨fun hMin ↦ ?_, fun ⟨f, hf, hrange⟩ ↦ ?_⟩
  · refine ⟨fun e ↦ phiUnique G V_P F' e.1, fun e ↦
      (phiUnique_mem hMin.1 (adj_of_mem_cycles hMin.2.1 e.2)).1, Set.Subset.antisymm ?_ ?_⟩
    · intro p hp
      obtain ⟨e, he, hpe⟩ := exists_mem_cycle_phi_inter_eq_singleton_aux hMin p hp
      have huniq := phiUnique_mem hMin.1 (adj_of_mem_cycles hMin.2.1 he)
      rw [hpe, Set.mem_singleton_iff] at huniq
      exact ⟨⟨e, he⟩, huniq⟩
    · rintro _ ⟨e, rfl⟩
      exact (phiUnique_mem hMin.1 (adj_of_mem_cycles hMin.2.1 e.2)).2
  · have hF'pot : F' ⊆ potProp G V_P := hsub.trans hF.1
    have hCF' : C ∈ cycles (precDigraph G F') := by
      refine mem_cycles_of_forall_adj hC fun e he ↦ ?_
      exact mem_psi.mpr ⟨f ⟨e, he⟩, by rw [hrange]; exact Set.mem_range_self _,
        (mem_psiSingle_iff_mem_phi (hf ⟨e, he⟩).1).mpr (hf ⟨e, he⟩)⟩
    refine ⟨hF'pot, hCF', fun p hp hC' ↦ ?_⟩
    rw [hrange] at hp
    obtain ⟨e, rfl⟩ := hp
    obtain ⟨q, hqdiff, hqpsi⟩ := mem_psi.mp (adj_of_mem_cycles hC' e.2)
    have hqF' : q ∈ F' := hqdiff.1
    have hqphi : q ∈ phi G V_P e.1 := (mem_psiSingle_iff_mem_phi (hF'pot hqF')).mp hqpsi
    rw [hrange] at hqF'
    obtain ⟨e', rfl⟩ := hqF'
    have hsnd : e.1.2 = e'.1.2 := (snd_eq_of_mem_phi hqphi).symm.trans (snd_eq_of_mem_phi (hf e'))
    have heq : e = e' := Subtype.ext (eq_of_mem_cycles_snd hC e.2 e'.2 hsnd)
    exact hqdiff.2 (heq ▸ rfl)

private lemma eq_of_cycleArcList_snd_eq {L : List V} (hnd : L.Nodup)
    {i j : Fin (cycleArcList L).length}
    (hsnd : ((cycleArcList L)[i]).2 = ((cycleArcList L)[j]).2) : i = j := by
  have hnd_snd : ((cycleArcList L).map Prod.snd).Nodup := by
    rw [map_snd_cycleArcList]
    exact List.nodup_rotate.mpr hnd
  have hinj := List.nodup_iff_injective_getElem.mp hnd_snd
  have hi : i.1 < ((cycleArcList L).map Prod.snd).length := by rw [List.length_map]; exact i.2
  have hj : j.1 < ((cycleArcList L).map Prod.snd).length := by rw [List.length_map]; exact j.2
  have hmap : ((cycleArcList L).map Prod.snd)[i.1]'hi =
      ((cycleArcList L).map Prod.snd)[j.1]'hj := by
    simpa only [List.getElem_map, Fin.getElem_fin] using hsnd
  exact Fin.ext (Fin.mk.inj (hinj (a₁ := ⟨i.1, hi⟩) (a₂ := ⟨j.1, hj⟩) hmap))

/-- List-indexed characterization of `MinimallyImposes` matching `C = (e₁, ..., eᵣ)`. -/
theorem minimallyImposes_iff_exists_fin_choice {G : SimpleGraph V} {V_P : Set V}
    {F C F' : Set (V × V)} {L : List V} (hL : (precDigraph G F).IsDirectedCycle L)
    (hC : C = cycleArcSet L) :
    MinimallyImposes G V_P C F' ↔
      ∃ p : Fin (cycleArcList L).length → V × V,
        (∀ i, p i ∈ phi G V_P ((cycleArcList L)[i])) ∧ F' = Set.range p := by
  have hCmem : C ∈ cycles (precDigraph G F) := ⟨L, hL, hC.symm⟩
  refine ⟨fun hMin ↦ ?_, fun ⟨p, hp, hrange⟩ ↦ ?_⟩
  · refine ⟨fun i ↦ phiUnique G V_P F' (cycleArcList L)[i], fun i ↦ ?_, Set.Subset.antisymm ?_ ?_⟩
    · have heC : (cycleArcList L)[i] ∈ C := hC ▸ List.getElem_mem i.2
      exact (phiUnique_mem hMin.1 (adj_of_mem_cycles hMin.2.1 heC)).1
    · intro q hq
      obtain ⟨e, heC, hqe⟩ := exists_mem_cycle_phi_inter_eq_singleton_aux hMin q hq
      have heL : e ∈ cycleArcList L := by simpa [hC] using heC
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem heL
      have huniq := phiUnique_mem hMin.1 (adj_of_mem_cycles hMin.2.1 heC)
      rw [hqe, Set.mem_singleton_iff] at huniq
      exact ⟨⟨i, hi⟩, huniq⟩
    · rintro _ ⟨i, rfl⟩
      have heC : (cycleArcList L)[i] ∈ C := hC ▸ List.getElem_mem i.2
      exact (phiUnique_mem hMin.1 (adj_of_mem_cycles hMin.2.1 heC)).2
  · have hF'pot : F' ⊆ potProp G V_P := by
      rw [hrange]
      rintro _ ⟨i, rfl⟩
      exact (hp i).1
    have hCF' : C ∈ cycles (precDigraph G F') := by
      refine mem_cycles_of_forall_adj hCmem fun e he ↦ ?_
      have heL : e ∈ cycleArcList L := by simpa [hC] using he
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem heL
      exact mem_psi.mpr ⟨p ⟨i, hi⟩, by rw [hrange]; exact Set.mem_range_self _,
        (mem_psiSingle_iff_mem_phi (hp ⟨i, hi⟩).1).mpr (hp ⟨i, hi⟩)⟩
    refine ⟨hF'pot, hCF', fun q hq hC' ↦ ?_⟩
    rw [hrange] at hq
    obtain ⟨i, rfl⟩ := hq
    have heC : (cycleArcList L)[i] ∈ C := hC ▸ List.getElem_mem i.2
    obtain ⟨r, hrdiff, hrpsi⟩ := mem_psi.mp (adj_of_mem_cycles hC' heC)
    have hrF' : r ∈ F' := hrdiff.1
    have hrphi : r ∈ phi G V_P (cycleArcList L)[i] :=
      (mem_psiSingle_iff_mem_phi (hF'pot hrF')).mp hrpsi
    rw [hrange] at hrF'
    obtain ⟨j, rfl⟩ := hrF'
    have hsnd : ((cycleArcList L)[i]).2 = ((cycleArcList L)[j]).2 :=
      (snd_eq_of_mem_phi hrphi).symm.trans (snd_eq_of_mem_phi (hp j))
    have hij : i = j := eq_of_cycleArcList_snd_eq hL.nodup hsnd
    exact hrdiff.2 (hij ▸ rfl)

private lemma phiUnique_image_eq {G : SimpleGraph V} {V_P : Set V} {C F : Set (V × V)}
    (hMin : MinimallyImposes G V_P C F) : phiUnique G V_P F '' C = F := by
  refine Set.Subset.antisymm (by rintro _ ⟨e, he, rfl⟩; exact
    (phiUnique_mem hMin.1 (adj_of_mem_cycles hMin.2.1 he)).2) fun p hp ↦ ?_
  obtain ⟨e, he, hpe⟩ := exists_mem_cycle_phi_inter_eq_singleton_aux hMin p hp
  have huniq := phiUnique_mem hMin.1 (adj_of_mem_cycles hMin.2.1 he)
  rw [hpe, Set.mem_singleton_iff] at huniq
  exact ⟨e, he, huniq⟩

/-- Any set `F` minimally imposing a cycle `C` satisfies `F.ncard = C.ncard`. -/
theorem MinimallyImposes.ncard_eq {G : SimpleGraph V} {V_P : Set V} {C F : Set (V × V)}
    (hMin : MinimallyImposes G V_P C F) : F.ncard = C.ncard := by
  have hinj : Set.InjOn (phiUnique G V_P F) C := fun e₁ he₁ e₂ he₂ heq ↦ eq_of_mem_cycles_snd
    hMin.2.1 he₁ he₂ (by simpa only [phiUnique_snd] using congrArg Prod.snd heq)
  rw [← phiUnique_image_eq hMin, ncard_image_of_injOn_finite (finite_of_mem_cycles hMin.2.1) hinj]

/-- Any set `F` minimally imposing a cycle `C` is unconditionally finite. -/
theorem MinimallyImposes.finite {G : SimpleGraph V} {V_P : Set V} {C F : Set (V × V)}
    (hMin : MinimallyImposes G V_P C F) : F.Finite := by
  rw [← phiUnique_image_eq hMin]
  exact (finite_of_mem_cycles hMin.2.1).image _

/-- Every minimal FPS is unconditionally finite (even on infinite vertex types). -/
theorem IsMinimalFPS.finite {G : SimpleGraph V} {V_P : Set V} {F : Set (V × V)}
    (hF : IsMinimalFPS G V_P F) : F.Finite := by
  obtain ⟨C, hC⟩ := hF.1.2
  exact (hF.minimallyImposes hC).finite

/-- Exact count of subsets `F' ⊆ F` minimally imposing `C = cycleArcSet L` (indexed along `L`). -/
theorem ncard_minimallyImposes_subsets [Finite V] {G : SimpleGraph V} {V_P : Set V}
    {F C : Set (V × V)} {L : List V} (hF : IsFPS G V_P F)
    (hL : (precDigraph G F).IsDirectedCycle L) (hC : C = cycleArcSet L) :
    {F' : Set (V × V) | F' ⊆ F ∧ MinimallyImposes G V_P C F'}.ncard =
      ∏ i : Fin (cycleArcList L).length, (phi G V_P ((cycleArcList L)[i]) ∩ F).ncard := by
  classical
  let S := {F' : Set (V × V) | F' ⊆ F ∧ MinimallyImposes G V_P C F'}
  let P := (i : Fin (cycleArcList L).length) → ↥(phi G V_P ((cycleArcList L)[i]) ∩ F)
  have heq_equiv : S ≃ P :=
    { toFun := fun ⟨F', hsub, hMin⟩ i ↦ ⟨phiUnique G V_P F' (cycleArcList L)[i], by
        have heC : (cycleArcList L)[i] ∈ C := hC ▸ List.getElem_mem i.2
        have hmem := phiUnique_mem hMin.1 (adj_of_mem_cycles hMin.2.1 heC)
        exact ⟨hmem.1, hsub hmem.2⟩⟩
      invFun := fun p ↦
        let hsub : Set.range (fun i ↦ (p i).1) ⊆ F := by
          rintro _ ⟨i, rfl⟩
          exact (p i).2.2
        ⟨Set.range (fun i ↦ (p i).1), hsub,
          ⟨hsub.trans hF.1,
            ((minimallyImposes_iff_exists_fin_choice hL hC).mpr
              ⟨fun i ↦ (p i).1, fun i ↦ (p i).2.1, rfl⟩).2⟩⟩
      left_inv := fun ⟨F', hsub, hMin⟩ ↦ Subtype.ext <| Set.Subset.antisymm
        (by
          rintro _ ⟨i, rfl⟩
          have heC : (cycleArcList L)[i] ∈ C := hC ▸ List.getElem_mem i.2
          exact (phiUnique_mem hMin.1 (adj_of_mem_cycles hMin.2.1 heC)).2)
        (fun q hq ↦ by
          obtain ⟨e, heC, hqe⟩ := exists_mem_cycle_phi_inter_eq_singleton_aux hMin q hq
          have heL : e ∈ cycleArcList L := by simpa [hC] using heC
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem heL
          have huniq := phiUnique_mem hMin.1 (adj_of_mem_cycles hMin.2.1 heC)
          rw [hqe, Set.mem_singleton_iff] at huniq
          exact ⟨⟨i, hi⟩, huniq⟩)
      right_inv := fun p ↦ funext fun i ↦ Subtype.ext <| by
        dsimp only
        set F' := Set.range (fun j ↦ (p j).1)
        have hMin : MinimallyImposes G V_P C F' :=
          (minimallyImposes_iff_exists_fin_choice hL hC).mpr
            ⟨fun j ↦ (p j).1, fun j ↦ (p j).2.1, rfl⟩
        have heC : (cycleArcList L)[i] ∈ C := hC ▸ List.getElem_mem i.2
        have hmem := phiUnique_mem hMin.1 (adj_of_mem_cycles hMin.2.1 heC)
        obtain ⟨j, hj⟩ := hmem.2
        have hsnd : ((cycleArcList L)[i]).2 = ((cycleArcList L)[j]).2 := by
          rw [← snd_eq_of_mem_phi hmem.1, ← hj, snd_eq_of_mem_phi (p j).2.1]
        have hij : i = j := eq_of_cycleArcList_snd_eq hL.nodup hsnd
        rw [← hj, hij] }
  change S.ncard = _
  rw [← Nat.card_coe_set_eq S, Nat.card_congr heq_equiv]
  have : ∀ i : Fin (cycleArcList L).length,
      Fintype ↥(phi G V_P ((cycleArcList L)[i]) ∩ F) := fun _ ↦ Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Fintype.card_pi]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]

/-- Order-independent product formula for `ncard_minimallyImposes_subsets` over the arc set `C`.
-/
theorem ncard_minimallyImposes_subsets_eq_prod_cycle [Finite V] {G : SimpleGraph V} {V_P : Set V}
    {F C : Set (V × V)} {L : List V} (hF : IsFPS G V_P F)
    (hL : (precDigraph G F).IsDirectedCycle L) (hC : C = cycleArcSet L) :
    {F' : Set (V × V) | F' ⊆ F ∧ MinimallyImposes G V_P C F'}.ncard =
      ∏ e ∈ (Set.toFinite C).toFinset, (phi G V_P e ∩ F).ncard := by
  classical
  rw [ncard_minimallyImposes_subsets hF hL hC]
  have hnd := nodup_cycleArcList_of_nodup hL.nodup
  refine Finset.prod_bij (fun (i : Fin (cycleArcList L).length) _ ↦ (cycleArcList L)[i])
    (fun i _ ↦ ?_) (fun i₁ _ i₂ _ h ↦ ?_) (fun e he ↦ ?_) (fun _ _ ↦ rfl)
  · simp [hC]
  · exact Fin.ext (Fin.mk.inj ((List.nodup_iff_injective_getElem.mp hnd) h))
  · have heL : e ∈ cycleArcList L := by simpa [hC] using he
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem heL
    exact ⟨⟨i, hi⟩, Finset.mem_univ _, rfl⟩

/-- Verification of the four minimally-imposing subsets for the two-cycle `{(1, 3), (3, 1)}` on
`exampleGraph`. -/
theorem fig4_ncard_minimallyImposes_exampleGraph :
    let F : Set (Fin 7 × Fin 7) := {(0, 1), (2, 1), (2, 3), (0, 3)}
    let C : Set (Fin 7 × Fin 7) := {(1, 3), (3, 1)}
    {F' : Set (Fin 7 × Fin 7) | F' ⊆ F ∧ MinimallyImposes exampleGraph exampleVP C F'}.ncard =
      4 := by
  intro F C
  have h0vp : (0 : Fin 7) ∈ exampleVP := Or.inl rfl
  have h2vp : (2 : Fin 7) ∈ exampleVP := Or.inr (Or.inr (Or.inl rfl))
  have hFpot : F ⊆ potProp exampleGraph exampleVP := by
    rintro p (rfl | rfl | rfl | rfl) <;> first | exact ⟨h0vp, by decide⟩ | exact ⟨h2vp, by decide⟩
  have hL : (precDigraph exampleGraph F).IsDirectedCycle [1, 3] := by
    refine isDirectedCycle_iff_cycleArcList.mpr ⟨by simp, by decide, fun e he ↦ ?_⟩
    rcases (by simpa using he : e = (1, 3) ∨ e = (3, 1)) with rfl | rfl
    · exact mem_psi.mpr ⟨(2, 3), by simp [F], rfl, Or.inr (by decide), by decide⟩
    · exact mem_psi.mpr ⟨(0, 1), by simp [F], rfl, Or.inr (by decide), by decide⟩
  have hC : C = cycleArcSet [1, 3] := by
    ext e
    simp only [C, mem_cycleArcSet, cycleArcList_pair, List.mem_cons, List.not_mem_nil, false_or,
      Set.mem_insert_iff, Set.mem_singleton_iff, or_comm]
  rw [ncard_minimallyImposes_subsets ⟨hFpot, C, [1, 3], hL, hC.symm⟩ hL hC]
  have h13 : phi exampleGraph exampleVP (1, 3) ∩ F = {(2, 3), (0, 3)} := by
    ext p; constructor
    · rintro ⟨_, rfl | rfl | rfl | rfl⟩ <;> simp_all [mem_phi]
    · rintro (rfl | rfl) <;>
        first | exact ⟨⟨⟨h2vp, by decide⟩, rfl, Or.inr (by decide), by decide⟩, by simp [F]⟩
              | exact ⟨⟨⟨h0vp, by decide⟩, rfl, Or.inr (by decide), by decide⟩, by simp [F]⟩
  have h31 : phi exampleGraph exampleVP (3, 1) ∩ F = {(0, 1), (2, 1)} := by
    ext p; constructor
    · rintro ⟨_, rfl | rfl | rfl | rfl⟩ <;> simp_all [mem_phi]
    · rintro (rfl | rfl) <;>
        first | exact ⟨⟨⟨h0vp, by decide⟩, rfl, Or.inr (by decide), by decide⟩, by simp [F]⟩
              | exact ⟨⟨⟨h2vp, by decide⟩, rfl, Or.inr (by decide), by decide⟩, by simp [F]⟩
  change (∏ i : Fin 2,
      (phi exampleGraph exampleVP ([(1, 3), (3, 1)] : List (Fin 7 × Fin 7))[i] ∩ F).ncard) = 4
  rw [Fin.prod_univ_two]
  change (phi exampleGraph exampleVP (1, 3) ∩ F).ncard *
      (phi exampleGraph exampleVP (3, 1) ∩ F).ncard = 4
  rw [h13, h31, Set.ncard_pair (by decide), Set.ncard_pair (by decide)]

/-- If `C` is a chordless cycle of `precDigraph G F`, then every `F' ⊆ F` minimally imposing `C`
is a minimal FPS. -/
theorem isMinimalFPS_of_isChordlessCycle_of_minimallyImposes {G : SimpleGraph V} {V_P : Set V}
    {F C F' : Set (V × V)} (hF : IsFPS G V_P F) (hchord : IsChordlessCycle (precDigraph G F) C)
    (hsub : F' ⊆ F) (hMin : MinimallyImposes G V_P C F') :
    IsMinimalFPS G V_P F' := by
  refine ⟨⟨hsub.trans hF.1, ⟨C, hMin.2.1⟩⟩, fun p hp hsub_fps ↦ ?_⟩
  obtain ⟨F'', hF''sub, hF''min⟩ :=
    exists_isMinimalFPS_subset hsub_fps (hMin.finite.subset Set.sdiff_subset)
  obtain ⟨C', hC'⟩ := hF''min.1.2
  have hMin' := hF''min.minimallyImposes hC'
  have hcard_lt : C'.ncard < C.ncard := by
    rw [← hMin'.ncard_eq, ← hMin.ncard_eq]
    have hle : F''.ncard ≤ (F' \ {p}).ncard :=
      Set.ncard_le_ncard hF''sub (hMin.finite.subset Set.sdiff_subset)
    have hadd : (F' \ {p}).ncard + 1 = F'.ncard :=
      Set.ncard_sdiff_singleton_add_one hp hMin.finite
    omega
  have hverts : cycleVerts C' ⊆ cycleVerts C := by
    intro v hv
    obtain ⟨w, hwv⟩ := (mem_cycleVerts_iff_exists_in hC').mp hv
    obtain ⟨q, hqphi, hqF''⟩ :=
      nonempty_phi_inter_of_adj_precDigraph hMin'.1 (adj_of_mem_cycles hC' hwv)
    have hqF' : q ∈ F' := (hF''sub.trans Set.sdiff_subset) hqF''
    obtain ⟨e', he'C, he'eq⟩ := exists_mem_cycle_phi_inter_eq_singleton_aux hMin q hqF'
    have hq_in_e' : q ∈ phi G V_P e' := (he'eq ▸ Set.mem_singleton q).1
    have hve' : e'.2 = v := (snd_eq_of_mem_phi hq_in_e').symm.trans (snd_eq_of_mem_phi hqphi)
    exact (mem_cycleVerts_iff_exists_in hchord.1).mpr ⟨e'.1, hve' ▸ he'C⟩
  have hC'F : C' ∈ cycles (precDigraph G F) :=
    cycles_mono (precDigraph_mono (hF''sub.trans (Set.sdiff_subset.trans hsub))) hC'
  have hnot_sub : ¬ C' ⊆ C := fun hCC' ↦
    hcard_lt.ne (congrArg Set.ncard (eq_of_mem_cycles_subset hC'F hchord.1 hCC'))
  obtain ⟨e, heC', henotC⟩ := Set.not_subset.mp hnot_sub
  exact hchord.2 e ⟨adj_of_mem_cycles hC'F heC', henotC,
    hverts (mem_cycleVerts_iff.mpr ⟨e.2, heC'⟩),
    hverts ((mem_cycleVerts_iff_exists_in hC').mpr ⟨e.1, heC'⟩)⟩

/-- The precedence digraph of any minimal FPS contains a unique simple directed cycle. -/
theorem IsMinimalFPS.existsUnique_mem_cycles {G : SimpleGraph V} {V_P : Set V}
    {F : Set (V × V)} (hF : IsMinimalFPS G V_P F) :
    ∃! C : Set (V × V), C ∈ cycles (precDigraph G F) := by
  obtain ⟨C₁, hC₁⟩ := hF.1.2
  refine ⟨C₁, hC₁, fun C₂ hC₂ ↦ ?_⟩
  by_contra hne
  have hMin₁ := hF.minimallyImposes hC₁
  have hverts : cycleVerts C₁ = cycleVerts C₂ := by
    have hsub : ∀ {A B : Set (V × V)},
        A ∈ cycles (precDigraph G F) → B ∈ cycles (precDigraph G F) →
        cycleVerts A ⊆ cycleVerts B := fun hA hB v hv ↦ by
      obtain ⟨w, hwv⟩ := (mem_cycleVerts_iff_exists_in hA).mp hv
      let p := phiUnique G V_P F (w, v)
      have hp := phiUnique_mem hF.1.1 (adj_of_mem_cycles hA hwv)
      obtain ⟨e, heB, hpe⟩ := exists_mem_cycle_phi_inter_eq_singleton_aux (hF.minimallyImposes hB) p
        hp.2
      have hpe' : p ∈ phi G V_P e := (hpe ▸ Set.mem_singleton p).1
      have hev : e.2 = v := (snd_eq_of_mem_phi hpe').symm.trans (snd_eq_of_mem_phi hp.1)
      exact (mem_cycleVerts_iff_exists_in hB).mpr ⟨e.1, hev ▸ heB⟩
    exact Set.Subset.antisymm (hsub hC₁ hC₂) (hsub hC₂ hC₁)
  have hnot_sub : ¬ C₂ ⊆ C₁ := fun hsub ↦ hne (eq_of_mem_cycles_subset hC₂ hC₁ hsub)
  obtain ⟨e, heC₂, henotC₁⟩ := Set.not_subset.mp hnot_sub
  have hchord : IsChord (precDigraph G F) C₁ e :=
    ⟨adj_of_mem_cycles hC₂ heC₂, henotC₁,
      hverts ▸ mem_cycleVerts_iff.mpr ⟨e.2, heC₂⟩,
      hverts ▸ (mem_cycleVerts_iff_exists_in hC₂).mpr ⟨e.1, heC₂⟩⟩
  obtain ⟨C', hC', -, -, -, hlt⟩ :=
    exists_shorter_cycle_of_isChord (isLoopless_precDigraph G F) hC₁ hchord
  have hMin' := hF.minimallyImposes hC'
  have heq₁ : F.ncard = C₁.ncard := hMin₁.ncard_eq
  have heq' : F.ncard = C'.ncard := hMin'.ncard_eq
  omega

/-- Every minimal FPS `F'` has `(cycles (precDigraph G F')).ncard = 1`. -/
theorem IsMinimalFPS.ncard_cycles_eq_one {G : SimpleGraph V} {V_P : Set V}
    {F' : Set (V × V)} (hF' : IsMinimalFPS G V_P F') :
    (cycles (precDigraph G F')).ncard = 1 := by
  obtain ⟨C, hC, huniq⟩ := hF'.existsUnique_mem_cycles
  have hset : cycles (precDigraph G F') = {C} :=
    Set.ext fun C' ↦ ⟨fun h ↦ huniq C' h, fun h ↦ h ▸ hC⟩
  rw [hset, Set.ncard_singleton]

/-- The unique cycle $C_{\tilde F}$ of the precedence digraph of a minimal FPS $\tilde F$
(defaulting to `∅` when `F` is not an FPS of `(G, V_P)`). -/
noncomputable def uniqueCycleOfMinimalFPS (G : SimpleGraph V) (V_P : Set V)
    (F : Set (V × V)) : Set (V × V) :=
  @dite _ (F ⊆ potProp G V_P ∧ (cycles (precDigraph G F)).Nonempty)
    (Classical.propDecidable _) (fun h ↦ h.2.some) (fun _ ↦ ∅)

theorem uniqueCycleOfMinimalFPS_mem_cycles {G : SimpleGraph V} {V_P : Set V}
    {F : Set (V × V)} (hF : IsMinimalFPS G V_P F) :
    uniqueCycleOfMinimalFPS G V_P F ∈ cycles (precDigraph G F) := by
  have hne : F ⊆ potProp G V_P ∧ (cycles (precDigraph G F)).Nonempty := hF.1
  change (@dite _ (F ⊆ potProp G V_P ∧ (cycles (precDigraph G F)).Nonempty)
    (Classical.propDecidable _) (fun h ↦ h.2.some) (fun _ ↦ ∅)) ∈ _
  split_ifs
  exact hne.2.some_mem

theorem uniqueCycleOfMinimalFPS_spec {G : SimpleGraph V} {V_P : Set V}
    {F : Set (V × V)} (hF : IsMinimalFPS G V_P F) :
    uniqueCycleOfMinimalFPS G V_P F ∈ cycles (precDigraph G F) ∧
      cycles (precDigraph G F) = {uniqueCycleOfMinimalFPS G V_P F} := by
  have hmem := uniqueCycleOfMinimalFPS_mem_cycles hF
  obtain ⟨C, _, huniq⟩ := hF.existsUnique_mem_cycles
  have heq : C = uniqueCycleOfMinimalFPS G V_P F := (huniq _ hmem).symm
  refine ⟨hmem, Set.ext fun C' ↦ ⟨fun h ↦ ?_, fun h ↦ h ▸ hmem⟩⟩
  rw [Set.mem_singleton_iff, huniq C' h, heq]

theorem eq_uniqueCycleOfMinimalFPS {G : SimpleGraph V} {V_P : Set V}
    {F C : Set (V × V)} (hF : IsMinimalFPS G V_P F) (hC : C ∈ cycles (precDigraph G F)) :
    C = uniqueCycleOfMinimalFPS G V_P F := by
  have hset := (uniqueCycleOfMinimalFPS_spec hF).2
  simpa [hset] using hC

/-- The unique cycle of a minimal FPS `F` is chordless in its own precedence digraph
`precDigraph G F`. -/
theorem isChordlessCycle_uniqueCycleOfMinimalFPS_self {G : SimpleGraph V} {V_P : Set V}
    {F : Set (V × V)} (hF : IsMinimalFPS G V_P F) :
    IsChordlessCycle (precDigraph G F) (uniqueCycleOfMinimalFPS G V_P F) := by
  have hC := uniqueCycleOfMinimalFPS_mem_cycles hF
  refine ⟨hC, fun e hchord ↦ ?_⟩
  obtain ⟨C', hC', -, -, -, hlt⟩ :=
    exists_shorter_cycle_of_isChord (isLoopless_precDigraph G F) hC hchord
  rw [eq_uniqueCycleOfMinimalFPS hF hC'] at hlt
  exact lt_irrefl _ hlt

private lemma not_cycles_of_common_vertex {D : Digraph (Fin 6)} (hloop : D.IsLoopless)
    {x : Fin 6} (hx : ∀ v : Fin 6, (∃ u, D.Adj u v) → (∃ w, D.Adj v w) → v = x) :
    cycles D = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro C hC
  have h2 := two_le_ncard_of_mem_cycles_of_isLoopless hloop hC
  have hsub : cycleVerts C ⊆ {x} := fun v hv ↦ by
    obtain ⟨w, hvw⟩ := mem_cycleVerts_iff.mp hv
    obtain ⟨u, huv⟩ := (mem_cycleVerts_iff_exists_in hC).mp hv
    exact hx v ⟨u, adj_of_mem_cycles hC huv⟩ ⟨w, adj_of_mem_cycles hC hvw⟩
  have hle : (cycleVerts C).ncard ≤ ({x} : Set (Fin 6)).ncard :=
    Set.ncard_le_ncard hsub (Set.finite_singleton x)
  rw [ncard_cycleVerts_eq_ncard_of_mem_cycles hC, Set.ncard_singleton] at hle
  omega

/-- Verification on `SimpleGraph.cycleGraph 6` with `V_P = {0, 2, 4}`,
`F₀ = {(0, 1), (2, 3), (4, 5)}`, and `F = F₀ ∪ {(0, 5)}`: `F₀` is a minimal FPS whose unique cycle
is chordless in `precDigraph _ F₀`, yet `(1, 5)` is a chord of that cycle in `precDigraph _ F`. -/
theorem fig5_chord_cycleGraph6 :
    let G := SimpleGraph.cycleGraph 6
    let V_P : Set (Fin 6) := {0, 2, 4}
    let F₀ : Set (Fin 6 × Fin 6) := {(0, 1), (2, 3), (4, 5)}
    let F : Set (Fin 6 × Fin 6) := insert (0, 5) F₀
    IsMinimalFPS G V_P F₀ ∧
      IsChordlessCycle (precDigraph G F₀) (uniqueCycleOfMinimalFPS G V_P F₀) ∧
      IsChord (precDigraph G F) (uniqueCycleOfMinimalFPS G V_P F₀) (1, 5) := by
  intro G V_P F₀ F
  have hF₀pot : F₀ ⊆ potProp G V_P := by
    rintro p (rfl | rfl | rfl) <;> exact ⟨by simp [V_P], by decide⟩
  have hCmem : cycleArcSet [1, 3, 5] ∈ cycles (precDigraph G F₀) := by
    refine ⟨[1, 3, 5], isDirectedCycle_iff_cycleArcList.mpr ⟨by simp, by decide, fun e he ↦ ?_⟩,
      rfl⟩
    have he' : e = (1, 3) ∨ e = (3, 5) ∨ e = (5, 1) := by simpa using he
    rcases he' with rfl | rfl | rfl
    · exact mem_psi.mpr ⟨(2, 3), by simp [F₀], rfl, Or.inr (by decide), by decide⟩
    · exact mem_psi.mpr ⟨(4, 5), by simp [F₀], rfl, Or.inr (by decide), by decide⟩
    · exact mem_psi.mpr ⟨(0, 1), by simp [F₀], rfl, Or.inr (by decide), by decide⟩
  have hF₀min : IsMinimalFPS G V_P F₀ := by
    refine ⟨⟨hF₀pot, cycleArcSet [1, 3, 5], hCmem⟩, fun p hp ⟨_, C, hC⟩ ↦ ?_⟩
    have hkill : ∀ {x : Fin 6},
        (∀ v : Fin 6, (∃ u, (precDigraph G (F₀ \ {p})).Adj u v) →
          (∃ w, (precDigraph G (F₀ \ {p})).Adj v w) → v = x) → False := fun hx ↦ by
      have hemp := not_cycles_of_common_vertex (isLoopless_precDigraph G (F₀ \ {p})) hx
      rw [hemp] at hC
      exact hC
    rcases hp with rfl | rfl | rfl
    · refine hkill (x := 3) fun v ⟨u, hu⟩ ⟨w, hw⟩ ↦ ?_
      obtain ⟨q₁, ⟨rfl | rfl | rfl, hne₁⟩, hpsi₁⟩ := mem_psi.mp hu
      · exact (hne₁ rfl).elim
      · exact (mem_psiSingle.mp hpsi₁).1
      · obtain rfl : v = 5 := (mem_psiSingle.mp hpsi₁).1
        obtain ⟨q₂, ⟨rfl | rfl | rfl, hne₂⟩, hpsi₂⟩ := mem_psi.mp hw
        · exact (hne₂ rfl).elim
        · rcases mem_psiSingle.mp hpsi₂ with ⟨rfl, h | h, -⟩ <;>
            (dsimp only at h; exact absurd h (by decide))
        · rcases mem_psiSingle.mp hpsi₂ with ⟨rfl, h | h, hne⟩
          · dsimp only at h; exact absurd h (by decide)
          · exact absurd rfl hne
    · refine hkill (x := 5) fun v ⟨u, hu⟩ ⟨w, hw⟩ ↦ ?_
      obtain ⟨q₁, ⟨rfl | rfl | rfl, hne₁⟩, hpsi₁⟩ := mem_psi.mp hu
      · obtain rfl : v = 1 := (mem_psiSingle.mp hpsi₁).1
        obtain ⟨q₂, ⟨rfl | rfl | rfl, hne₂⟩, hpsi₂⟩ := mem_psi.mp hw
        · rcases mem_psiSingle.mp hpsi₂ with ⟨rfl, h | h, hne⟩
          · dsimp only at h; exact absurd h (by decide)
          · exact absurd rfl hne
        · exact (hne₂ rfl).elim
        · rcases mem_psiSingle.mp hpsi₂ with ⟨rfl, h | h, -⟩ <;>
            (dsimp only at h; exact absurd h (by decide))
      · exact (hne₁ rfl).elim
      · exact (mem_psiSingle.mp hpsi₁).1
    · refine hkill (x := 1) fun v ⟨u, hu⟩ ⟨w, hw⟩ ↦ ?_
      obtain ⟨q₁, ⟨rfl | rfl | rfl, hne₁⟩, hpsi₁⟩ := mem_psi.mp hu
      · exact (mem_psiSingle.mp hpsi₁).1
      · obtain rfl : v = 3 := (mem_psiSingle.mp hpsi₁).1
        obtain ⟨q₂, ⟨rfl | rfl | rfl, hne₂⟩, hpsi₂⟩ := mem_psi.mp hw
        · rcases mem_psiSingle.mp hpsi₂ with ⟨rfl, h | h, -⟩ <;>
            (dsimp only at h; exact absurd h (by decide))
        · rcases mem_psiSingle.mp hpsi₂ with ⟨rfl, h | h, hne⟩
          · dsimp only at h; exact absurd h (by decide)
          · exact absurd rfl hne
        · exact (hne₂ rfl).elim
      · exact (hne₁ rfl).elim
  have hCeq : uniqueCycleOfMinimalFPS G V_P F₀ = cycleArcSet [1, 3, 5] :=
    (eq_uniqueCycleOfMinimalFPS hF₀min hCmem).symm
  refine ⟨hF₀min, isChordlessCycle_uniqueCycleOfMinimalFPS_self hF₀min, ?_⟩
  rw [hCeq]
  refine ⟨mem_psi.mpr ⟨(0, 5), by simp [F], rfl, Or.inr (by decide), by decide⟩,
    by simp [mem_cycleArcSet],
    mem_cycleVerts_iff.mpr ⟨3, by simp⟩, mem_cycleVerts_iff.mpr ⟨1, by simp⟩⟩

/-- When `F` is an FPS without redundant incoming propagations, the unique cycle of every minimal
FPS `F' ⊆ F` is chordless in `precDigraph G F`. -/
theorem isChordlessCycle_uniqueCycleOfMinimalFPS {G : SimpleGraph V} {V_P : Set V}
    {F F' : Set (V × V)} (hF : IsFPS G V_P F) (hnr : NoRedundantIncoming F) (hsub : F' ⊆ F)
    (hF' : IsMinimalFPS G V_P F') :
    IsChordlessCycle (precDigraph G F) (uniqueCycleOfMinimalFPS G V_P F') := by
  let C := uniqueCycleOfMinimalFPS G V_P F'
  have hCF' : C ∈ cycles (precDigraph G F') := uniqueCycleOfMinimalFPS_mem_cycles hF'
  have hCF : C ∈ cycles (precDigraph G F) := cycles_mono (precDigraph_mono hsub) hCF'
  refine ⟨hCF, fun e hchord ↦ ?_⟩
  obtain ⟨C', hC', -, -, hverts, hlt⟩ :=
    exists_shorter_cycle_of_isChord (isLoopless_precDigraph G F) hCF hchord
  let f : C' → V × V := fun a ↦ phiUnique G V_P F a.1
  let F'' := Set.range f
  have hf : ∀ a : C', f a ∈ phi G V_P a.1 := fun a ↦
    (phiUnique_mem hF.1 (adj_of_mem_cycles hC' a.2)).1
  have hF''sub_F : F'' ⊆ F := by
    rintro _ ⟨a, rfl⟩
    exact (phiUnique_mem hF.1 (adj_of_mem_cycles hC' a.2)).2
  have hMin'' : MinimallyImposes G V_P C' F'' :=
    (minimallyImposes_iff_exists_choice hF hC' hF''sub_F).mpr ⟨f, hf, rfl⟩
  have hF''sub_F' : F'' ⊆ F' := by
    rintro _ ⟨a, rfl⟩
    have ha_vert : a.1.2 ∈ cycleVerts C :=
      hverts ((mem_cycleVerts_iff_exists_in hC').mpr ⟨a.1.1, a.2⟩)
    obtain ⟨u, huC⟩ := (mem_cycleVerts_iff_exists_in hCF').mp ha_vert
    obtain ⟨p, hpphi, hpF'⟩ :=
      nonempty_phi_inter_of_adj_precDigraph hF'.1.1 (adj_of_mem_cycles hCF' huC)
    have hsnd : (f a).2 = p.2 := (phiUnique_snd G V_P F a.1).trans (snd_eq_of_mem_phi hpphi).symm
    have hfa_F : f a ∈ F := (phiUnique_mem hF.1 (adj_of_mem_cycles hC' a.2)).2
    have heq : f a = p := hnr hfa_F (hsub hpF') hsnd
    exact heq ▸ hpF'
  have hlt_card : F''.ncard < F'.ncard := by
    rw [hMin''.ncard_eq, (hF'.minimallyImposes hCF').ncard_eq]
    exact hlt
  have hnot_sub : ¬ F' ⊆ F'' := fun hle ↦
    absurd (Set.ncard_le_ncard hle hMin''.finite) (not_le_of_gt hlt_card)
  obtain ⟨x, hxF', hxnot⟩ := Set.not_subset.mp hnot_sub
  have hsub_diff : F'' ⊆ F' \ {x} := fun q hq ↦
    ⟨hF''sub_F' hq, fun hqx ↦ hxnot (Set.mem_singleton_iff.mp hqx ▸ hq)⟩
  exact hF'.2 x hxF' (hMin''.isFPS.mono hsub_diff (Set.sdiff_subset.trans hF'.1.1))

/-- Characterization of minimal FPSs via chordless cycles. -/
theorem characterization_minimalFPS {G : SimpleGraph V} {V_P : Set V} {F : Set (V × V)}
    (hF : IsFPS G V_P F) :
    (∀ C : Set (V × V), IsChordlessCycle (precDigraph G F) C →
      ∀ F' ⊆ F, MinimallyImposes G V_P C F' → IsMinimalFPS G V_P F') ∧
    (NoRedundantIncoming F → ∀ F' ⊆ F, IsMinimalFPS G V_P F' →
      IsChordlessCycle (precDigraph G F) (uniqueCycleOfMinimalFPS G V_P F')) := by
  exact ⟨fun _ hchord _ hsub hMin ↦
    isMinimalFPS_of_isChordlessCycle_of_minimallyImposes hF hchord hsub hMin,
    fun hnr _ hsub hF' ↦ isChordlessCycle_uniqueCycleOfMinimalFPS hF hnr hsub hF'⟩

end MinimalityCharacterizations

/-! ### 3. Minimum-Cardinality FPSs and Repaired Two-Cycle Characterization -/

section MinimumCardinalityFPS
variable {V : Type*}

/-- The family $\mathscr{F}_2(G, V_P)$ of minimal FPSs whose precedence digraph contains a
`2`-cycle. -/
def minFPS2 (G : SimpleGraph V) (V_P : Set V) : Set (Set (V × V)) :=
  {F | IsMinimalFPS G V_P F ∧ ∃ C ∈ cycles (precDigraph G F), C.ncard = 2}

theorem minFPS2_def (G : SimpleGraph V) (V_P : Set V) :
    minFPS2 G V_P = {F | IsMinimalFPS G V_P F ∧ ∃ C ∈ cycles (precDigraph G F), C.ncard = 2} :=
  rfl

@[grind =] theorem mem_minFPS2_iff_def {G : SimpleGraph V} {V_P : Set V} {F : Set (V × V)} :
    F ∈ minFPS2 G V_P ↔ IsMinimalFPS G V_P F ∧ ∃ C ∈ cycles (precDigraph G F), C.ncard = 2 :=
  .rfl

/-- Membership in `minFPS2 G V_P` is equivalent to being an FPS of cardinality `2`. -/
theorem mem_minFPS2_iff_isFPS_and_ncard_eq_two {G : SimpleGraph V} {V_P : Set V}
    {F : Set (V × V)} :
    F ∈ minFPS2 G V_P ↔ IsFPS G V_P F ∧ F.ncard = 2 := by
  refine ⟨fun ⟨hmin, C, hC, hC2⟩ ↦ ⟨hmin.1, ?_⟩, fun ⟨hF, hF2⟩ ↦ ?_⟩
  · rw [(hmin.minimallyImposes hC).ncard_eq, hC2]
  · have hfin : F.Finite := Set.finite_of_ncard_pos (by omega)
    have hmin : IsMinimalFPS G V_P F := by
      refine ⟨hF, fun p hp hsub_fps ↦ ?_⟩
      have h2 := two_le_ncard_of_isFPS hsub_fps (hfin.subset Set.sdiff_subset)
      have hadd := Set.ncard_sdiff_singleton_add_one hp hfin
      omega
    obtain ⟨C, hC⟩ := hF.2
    exact ⟨hmin, C, hC, by rw [← (hmin.minimallyImposes hC).ncard_eq, hF2]⟩

/-- A precedence arc `e` is direct for `p` if `p ∈ phi G V_P e` and `p = e`. -/
def IsDirectPrecedence (G : SimpleGraph V) (V_P : Set V) (e p : V × V) : Prop :=
  p ∈ phi G V_P e ∧ p = e

theorem isDirectPrecedence_def (G : SimpleGraph V) (V_P : Set V) (e p : V × V) :
    IsDirectPrecedence G V_P e p = (p ∈ phi G V_P e ∧ p = e) := rfl

@[simp, grind =] theorem isDirectPrecedence_iff {G : SimpleGraph V} {V_P : Set V}
    {e p : V × V} : IsDirectPrecedence G V_P e p ↔ p ∈ phi G V_P e ∧ p = e := .rfl

/-- A precedence arc `e` is indirect for `p` if `p ∈ phi G V_P e` and `p ≠ e`. -/
def IsIndirectPrecedence (G : SimpleGraph V) (V_P : Set V) (e p : V × V) : Prop :=
  p ∈ phi G V_P e ∧ p ≠ e

theorem isIndirectPrecedence_def (G : SimpleGraph V) (V_P : Set V) (e p : V × V) :
    IsIndirectPrecedence G V_P e p = (p ∈ phi G V_P e ∧ p ≠ e) := rfl

@[simp, grind =] theorem isIndirectPrecedence_iff {G : SimpleGraph V} {V_P : Set V}
    {e p : V × V} : IsIndirectPrecedence G V_P e p ↔ p ∈ phi G V_P e ∧ p ≠ e := .rfl

theorem isDirectPrecedence_or_isIndirectPrecedence {G : SimpleGraph V} {V_P : Set V}
    {e p : V × V} (hp : p ∈ phi G V_P e) :
    IsDirectPrecedence G V_P e p ∨ IsIndirectPrecedence G V_P e p := by
  by_cases heq : p = e
  · exact Or.inl ⟨hp, heq⟩
  · exact Or.inr ⟨hp, heq⟩

theorem IsDirectPrecedence.mem_vp_and_adj {G : SimpleGraph V} {V_P : Set V} {e p : V × V}
    (h : IsDirectPrecedence G V_P e p) : e.1 ∈ V_P ∧ G.Adj e.1 e.2 := by
  rcases h with ⟨hp, rfl⟩
  exact ⟨hp.1.1, hp.1.2⟩

theorem IsIndirectPrecedence.mem_vp_and_common_neighbor {G : SimpleGraph V} {V_P : Set V}
    {e p : V × V} (h : IsIndirectPrecedence G V_P e p) :
    p.1 ∈ V_P ∧ p.2 = e.2 ∧ p.1 ∈ G.neighborSet e.1 ∩ G.neighborSet e.2 := by
  rcases h with ⟨hp, hne⟩
  have h1 : p.1 ∈ V_P := hp.1.1
  have h2 : p.2 = e.2 := hp.2.1.symm
  have hadj_fst : G.Adj p.1 e.1 := by
    rcases hp.2.2.1 with he1 | hadj
    · exact (hne (Prod.ext he1.symm h2)).elim
    · exact hadj
  exact ⟨h1, h2, hadj_fst.symm, (h2 ▸ hp.1.2).symm⟩

/-- Literal statement of the fourth case as printed in the source preprint, requiring
`u, v ∈ G.neighborSet u ∩ G.neighborSet v`. -/
def LiteralProp3Case4 (G : SimpleGraph V) (V_P : Set V) (F : Set (V × V)) : Prop :=
  ∃ x w u v : V, x ∈ V_P ∧ w ∈ V_P ∧
    u ∈ G.neighborSet u ∩ G.neighborSet v ∧ v ∈ G.neighborSet u ∩ G.neighborSet v ∧
    x ≠ w ∧ u ≠ v ∧ F = {(x, u), (w, v)}

theorem literalProp3Case4_def (G : SimpleGraph V) (V_P : Set V) (F : Set (V × V)) :
    LiteralProp3Case4 G V_P F =
      (∃ x w u v : V, x ∈ V_P ∧ w ∈ V_P ∧
        u ∈ G.neighborSet u ∩ G.neighborSet v ∧ v ∈ G.neighborSet u ∩ G.neighborSet v ∧
        x ≠ w ∧ u ≠ v ∧ F = {(x, u), (w, v)}) := rfl

@[simp, grind =] theorem literalProp3Case4_iff {G : SimpleGraph V} {V_P : Set V}
    {F : Set (V × V)} :
    LiteralProp3Case4 G V_P F ↔
      ∃ x w u v : V, x ∈ V_P ∧ w ∈ V_P ∧
        u ∈ G.neighborSet u ∩ G.neighborSet v ∧ v ∈ G.neighborSet u ∩ G.neighborSet v ∧
        x ≠ w ∧ u ≠ v ∧ F = {(x, u), (w, v)} := .rfl

/-- `LiteralProp3Case4` is identically false on every simple graph because simple graphs are
loopless. -/
theorem not_literalProp3Case4 (G : SimpleGraph V) (V_P : Set V) (F : Set (V × V)) :
    ¬ LiteralProp3Case4 G V_P F := by
  rintro ⟨_, _, u, _, _, _, ⟨huu, _⟩, _⟩
  exact G.loopless.irrefl u huu

/-- First pattern of `minFPS2 G V_P`: `{(u, v), (v, u)}` for adjacent `u, v ∈ V_P`. -/
theorem mem_minFPS2_case1 {G : SimpleGraph V} {V_P : Set V} {u v : V} (hu : u ∈ V_P)
    (hv : v ∈ V_P) (huv : G.Adj u v) : ({(u, v), (v, u)} : Set (V × V)) ∈ minFPS2 G V_P :=
  mem_minFPS2_iff_isFPS_and_ncard_eq_two.mpr
    ⟨⟨fun _ h ↦ h.elim (fun h ↦ h ▸ ⟨hu, huv⟩) (fun h ↦ h ▸ ⟨hv, huv.symm⟩),
      {(u, v), (v, u)}, (mem_cycles_pair_iff huv.ne).mpr
        ⟨mem_psi.mpr ⟨(u, v), by simp, self_mem_psiSingle_of_ne G huv.ne⟩,
         mem_psi.mpr ⟨(v, u), by simp, self_mem_psiSingle_of_ne G huv.ne.symm⟩⟩⟩,
     Set.ncard_pair fun h ↦ huv.ne (Prod.mk.inj h).1⟩

/-- Second pattern of `minFPS2 G V_P`: `{(x, u), (u, v)}` with `x, u ∈ V_P`, `G.Adj x u`, and
common neighbor `v ∈ N(x) ∩ N(u)`. -/
theorem mem_minFPS2_case2 {G : SimpleGraph V} {V_P : Set V} {x u v : V} (hx : x ∈ V_P)
    (hu : u ∈ V_P) (hxu : G.Adj x u) (hv : v ∈ G.neighborSet x ∩ G.neighborSet u) :
    ({(x, u), (u, v)} : Set (V × V)) ∈ minFPS2 G V_P :=
  mem_minFPS2_iff_isFPS_and_ncard_eq_two.mpr
    ⟨⟨fun _ h ↦ h.elim (fun h ↦ h ▸ ⟨hx, hxu⟩) (fun h ↦ h ▸ ⟨hu, hv.2⟩),
      {(u, v), (v, u)}, (mem_cycles_pair_iff hv.2.ne).mpr
        ⟨mem_psi.mpr ⟨(u, v), by simp, self_mem_psiSingle_of_ne G hv.2.ne⟩,
         mem_psi.mpr ⟨(x, u), by simp, rfl, Or.inr hv.1, hv.2.ne.symm⟩⟩⟩,
     Set.ncard_pair fun h ↦ hxu.ne (Prod.mk.inj h).1⟩

/-- Third pattern of `minFPS2 G V_P`: `{(x, u), (x, v)}` with `x ∈ V_P` and distinct neighbors
`u, v ∈ N(x)`. -/
theorem mem_minFPS2_case3 {G : SimpleGraph V} {V_P : Set V} {x u v : V} (hx : x ∈ V_P)
    (hu : u ∈ G.neighborSet x) (hv : v ∈ G.neighborSet x) (hne : u ≠ v) :
    ({(x, u), (x, v)} : Set (V × V)) ∈ minFPS2 G V_P :=
  mem_minFPS2_iff_isFPS_and_ncard_eq_two.mpr
    ⟨⟨fun _ h ↦ h.elim (fun h ↦ h ▸ ⟨hx, hu⟩) (fun h ↦ h ▸ ⟨hx, hv⟩),
      {(u, v), (v, u)}, (mem_cycles_pair_iff hne).mpr
        ⟨mem_psi.mpr ⟨(x, v), by simp, rfl, Or.inr hu, hne⟩,
         mem_psi.mpr ⟨(x, u), by simp, rfl, Or.inr hv, hne.symm⟩⟩⟩,
     Set.ncard_pair fun h ↦ hne (Prod.mk.inj h).2⟩

/-- Repaired fourth pattern of `minFPS2 G V_P`: `{(x, u), (w, v)}` with distinct `x, w ∈ V_P` and
distinct common neighbors `u, v ∈ N(x) ∩ N(w)`. -/
theorem mem_minFPS2_case4 {G : SimpleGraph V} {V_P : Set V} {x w u v : V} (hx : x ∈ V_P)
    (hw : w ∈ V_P) (hu : u ∈ G.neighborSet x ∩ G.neighborSet w)
    (hv : v ∈ G.neighborSet x ∩ G.neighborSet w) (hxw : x ≠ w) (huv : u ≠ v) :
    ({(x, u), (w, v)} : Set (V × V)) ∈ minFPS2 G V_P :=
  mem_minFPS2_iff_isFPS_and_ncard_eq_two.mpr
    ⟨⟨fun _ h ↦ h.elim (fun h ↦ h ▸ ⟨hx, hu.1⟩) (fun h ↦ h ▸ ⟨hw, hv.2⟩),
      {(u, v), (v, u)}, (mem_cycles_pair_iff huv).mpr
        ⟨mem_psi.mpr ⟨(w, v), by simp, rfl, Or.inr hu.2, huv⟩,
         mem_psi.mpr ⟨(x, u), by simp, rfl, Or.inr hv.1, huv.symm⟩⟩⟩,
     Set.ncard_pair fun h ↦ hxw (Prod.mk.inj h).1⟩

/-- Connected running-example counterexample showing that `{(2, 1), (0, 3)} ∈ minFPS2` violates
the first three structural patterns as well as `LiteralProp3Case4`. -/
theorem counterexample_literal_prop3_exampleGraph :
    let F : Set (Fin 7 × Fin 7) := {(2, 1), (0, 3)}
    F ∈ minFPS2 exampleGraph exampleVP ∧
      ¬ (∃ u v : Fin 7, u ∈ exampleVP ∧ v ∈ exampleVP ∧ exampleGraph.Adj u v ∧
        F = {(u, v), (v, u)}) ∧
      ¬ (∃ x u v : Fin 7, x ∈ exampleVP ∧ u ∈ exampleVP ∧ exampleGraph.Adj x u ∧
        v ∈ exampleGraph.neighborSet x ∩ exampleGraph.neighborSet u ∧ F = {(x, u), (u, v)}) ∧
      ¬ (∃ x u v : Fin 7, x ∈ exampleVP ∧ u ∈ exampleGraph.neighborSet x ∧
        v ∈ exampleGraph.neighborSet x ∧ u ≠ v ∧ F = {(x, u), (x, v)}) ∧
      ¬ LiteralProp3Case4 exampleGraph exampleVP F := by
  intro F
  refine ⟨mem_minFPS2_case4 (Or.inr (Or.inr (Or.inl rfl))) (Or.inl rfl)
    ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ (by decide) (by decide),
    ?_, ?_, ?_, not_literalProp3Case4 _ _ _⟩
  · rintro ⟨u, v, _, _, _, heq⟩
    have h1 : (u, v) ∈ F := heq ▸ by simp
    have h2 : (v, u) ∈ F := heq ▸ by simp
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp_all [F]
  · rintro ⟨x, u, v, _, _, _, _, heq⟩
    have h1 : (x, u) ∈ F := heq ▸ by simp
    have h2 : (u, v) ∈ F := heq ▸ by simp
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1 <;> simp_all
  · rintro ⟨x, u, v, _, _, _, huv, heq⟩
    have h1 : (x, u) ∈ F := heq ▸ by simp
    have h2 : (x, v) ∈ F := heq ▸ by simp
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1 <;> simp_all

/-- Sharp characterization of `minFPS2 G V_P` in four exact patterns (with the fourth pattern
repaired to common neighbors `u, v ∈ G.neighborSet x ∩ G.neighborSet w`). -/
theorem mem_minFPS2_iff {G : SimpleGraph V} {V_P : Set V} {F : Set (V × V)} :
    F ∈ minFPS2 G V_P ↔
      (∃ u v : V, u ∈ V_P ∧ v ∈ V_P ∧ G.Adj u v ∧ F = {(u, v), (v, u)}) ∨
      (∃ x u v : V, x ∈ V_P ∧ u ∈ V_P ∧ G.Adj x u ∧
        v ∈ G.neighborSet x ∩ G.neighborSet u ∧ F = {(x, u), (u, v)}) ∨
      (∃ x u v : V, x ∈ V_P ∧ u ∈ G.neighborSet x ∧ v ∈ G.neighborSet x ∧
        u ≠ v ∧ F = {(x, u), (x, v)}) ∨
      (∃ x w u v : V, x ∈ V_P ∧ w ∈ V_P ∧
        u ∈ G.neighborSet x ∩ G.neighborSet w ∧ v ∈ G.neighborSet x ∩ G.neighborSet w ∧
        x ≠ w ∧ u ≠ v ∧ F = {(x, u), (w, v)}) := by
  refine ⟨fun ⟨hmin, C, hC, hC2⟩ ↦ ?_, ?_⟩
  · obtain ⟨u, v, huv_ne, _, _, hCeq⟩ := mem_cycles_and_ncard_eq_two_iff.mp ⟨hC, hC2⟩
    have hMin := hmin.minimallyImposes hC
    obtain ⟨f, hf, hrange⟩ := (minimallyImposes_iff_exists_choice hmin.1 hC Set.Subset.rfl).mp hMin
    let p₁ := f ⟨(u, v), hCeq ▸ by simp⟩
    let p₂ := f ⟨(v, u), hCeq ▸ by simp⟩
    have hp₁_phi : p₁ ∈ phi G V_P (u, v) := hf _
    have hp₂_phi : p₂ ∈ phi G V_P (v, u) := hf _
    have hF_eq : F = {p₁, p₂} := by
      rw [hrange]; ext q
      simp only [Set.mem_range, Subtype.exists, hCeq, Set.mem_insert_iff, Set.mem_singleton_iff]
      exact ⟨fun ⟨e, he, hq⟩ ↦ he.imp (fun h ↦ by subst h; exact hq.symm)
          (fun h ↦ by subst h; exact hq.symm),
        fun h ↦ h.elim (fun h ↦ ⟨(u, v), Or.inl rfl, h.symm⟩)
          (fun h ↦ ⟨(v, u), Or.inr rfl, h.symm⟩)⟩
    rcases isDirectPrecedence_or_isIndirectPrecedence hp₁_phi with h1d | h1i <;>
      rcases isDirectPrecedence_or_isIndirectPrecedence hp₂_phi with h2d | h2i
    · exact Or.inl ⟨u, v, h1d.mem_vp_and_adj.1, h2d.mem_vp_and_adj.1, h1d.mem_vp_and_adj.2,
        by rw [hF_eq, h1d.2, h2d.2]⟩
    · obtain ⟨hxP, hp2_2, hx_nb⟩ := h2i.mem_vp_and_common_neighbor
      dsimp only at hp2_2 hx_nb
      have hp2_eq : p₂ = (p₂.1, u) := Prod.ext rfl hp2_2
      refine Or.inr (Or.inl ⟨p₂.1, u, v, hxP, h1d.mem_vp_and_adj.1, hp2_2 ▸ h2i.1.1.2,
        ⟨hx_nb.1.symm, h1d.mem_vp_and_adj.2⟩, by rw [hF_eq, h1d.2, hp2_eq, Set.pair_comm]⟩)
    · obtain ⟨hwP, hp1_2, hw_nb⟩ := h1i.mem_vp_and_common_neighbor
      dsimp only at hp1_2 hw_nb
      have hp1_eq : p₁ = (p₁.1, v) := Prod.ext rfl hp1_2
      refine Or.inr (Or.inl ⟨p₁.1, v, u, hwP, h2d.mem_vp_and_adj.1, hp1_2 ▸ h1i.1.1.2,
        ⟨hw_nb.1.symm, h2d.mem_vp_and_adj.2⟩, by rw [hF_eq, h2d.2, hp1_eq]⟩)
    · obtain ⟨hwP, hp1_2, hw_nb⟩ := h1i.mem_vp_and_common_neighbor
      obtain ⟨hxP, hp2_2, hx_nb⟩ := h2i.mem_vp_and_common_neighbor
      dsimp only at hp1_2 hw_nb hp2_2 hx_nb
      have hp1_eq : p₁ = (p₁.1, v) := Prod.ext rfl hp1_2
      have hp2_eq : p₂ = (p₂.1, u) := Prod.ext rfl hp2_2
      by_cases hxw : p₂.1 = p₁.1
      · refine Or.inr (Or.inr (Or.inl ⟨p₁.1, u, v, hwP, hw_nb.1.symm, hw_nb.2.symm, huv_ne,
          by rw [hF_eq, hp1_eq, hp2_eq, hxw, Set.pair_comm]⟩))
      · refine Or.inr (Or.inr (Or.inr ⟨p₂.1, p₁.1, u, v, hxP, hwP, ⟨hx_nb.2.symm, hw_nb.1.symm⟩,
          ⟨hx_nb.1.symm, hw_nb.2.symm⟩, hxw, huv_ne,
          by rw [hF_eq, hp1_eq, hp2_eq, Set.pair_comm]⟩))
  · rintro (⟨u, v, hu, hv, huv, rfl⟩ | ⟨x, u, v, hx, hu, hxu, hv, rfl⟩ |
      ⟨x, u, v, hx, hu, hv, hne, rfl⟩ | ⟨x, w, u, v, hx, hw, hu, hv, hxw, huv, rfl⟩)
    · exact mem_minFPS2_case1 hu hv huv
    · exact mem_minFPS2_case2 hx hu hxu hv
    · exact mem_minFPS2_case3 hx hu hv hne
    · exact mem_minFPS2_case4 hx hw hu hv hxw huv

end MinimumCardinalityFPS

/-! ### 4. Extended Forbidden Propagation Sets -/

section ExtendedForbiddenPropagationSets
variable {V : Type*}

/-- The extended forbidden propagation set (EFPS) defined by `C`, i.e., the union of all FPSs
that minimally impose `C`. -/
def efps (G : SimpleGraph V) (V_P : Set V) (C : Set (V × V)) : Set (V × V) :=
  ⋃₀ {F | MinimallyImposes G V_P C F}

theorem efps_def (G : SimpleGraph V) (V_P : Set V) (C : Set (V × V)) :
    efps G V_P C = ⋃₀ {F | MinimallyImposes G V_P C F} := rfl

@[simp, grind =] theorem mem_efps {G : SimpleGraph V} {V_P : Set V} {C : Set (V × V)}
    {p : V × V} : p ∈ efps G V_P C ↔ ∃ F, MinimallyImposes G V_P C F ∧ p ∈ F := by
  simp only [efps, Set.mem_sUnion, Set.mem_ofPred_eq]

/-- The union $\varphi(C) = \bigcup_{e \in C} \varphi(e)$ of all propagations imposing arcs of `C`.
-/
def phiCycle (G : SimpleGraph V) (V_P : Set V) (C : Set (V × V)) : Set (V × V) :=
  ⋃ e ∈ C, phi G V_P e

theorem phiCycle_def (G : SimpleGraph V) (V_P : Set V) (C : Set (V × V)) :
    phiCycle G V_P C = ⋃ e ∈ C, phi G V_P e := rfl

@[simp, grind =] theorem mem_phiCycle {G : SimpleGraph V} {V_P : Set V} {C : Set (V × V)}
    {p : V × V} : p ∈ phiCycle G V_P C ↔ ∃ e ∈ C, p ∈ phi G V_P e := by
  simp only [phiCycle, Set.mem_iUnion, exists_prop]

/-- For every cycle `C` of `fullPrecDigraph G V_P`, `efps G V_P C = phiCycle G V_P C`. -/
theorem efps_eq_phiCycle {G : SimpleGraph V} {V_P : Set V} {C : Set (V × V)}
    (hC : C ∈ cycles (fullPrecDigraph G V_P)) : efps G V_P C = phiCycle G V_P C := by
  classical
  ext p
  simp only [mem_efps, mem_phiCycle]
  refine ⟨fun ⟨F, hMin, hpF⟩ ↦ ?_, fun ⟨e₀, he₀C, hp⟩ ↦ ?_⟩
  · obtain ⟨e, heC, hpe⟩ := exists_mem_cycle_phi_inter_eq_singleton hC hMin p hpF
    exact ⟨e, heC, (hpe ▸ Set.mem_singleton p).1⟩
  · have hne_e : ∀ e : C, (phi G V_P e.1).Nonempty := fun e ↦
      let ⟨q, hq, _⟩ :=
        nonempty_phi_inter_of_adj_precDigraph Set.Subset.rfl (adj_of_mem_cycles hC e.2)
      ⟨q, hq⟩
    let f : C → V × V := fun e ↦ if e.1 = e₀ then p else (hne_e e).some
    have hf : ∀ e : C, f e ∈ phi G V_P e.1 := fun e ↦ by
      change (if e.1 = e₀ then p else (hne_e e).some) ∈ _
      split_ifs with heq
      · exact heq ▸ hp
      · exact (hne_e e).some_mem
    have hMin := (minimallyImposes_iff_exists_choice ⟨Set.Subset.rfl, ⟨C, hC⟩⟩ hC
      (by rintro _ ⟨e, rfl⟩; exact (hf e).1)).mpr ⟨f, hf, rfl⟩
    refine ⟨Set.range f, hMin, ⟨e₀, he₀C⟩, ?_⟩
    change (if e₀ = e₀ then p else (hne_e ⟨e₀, he₀C⟩).some) = p
    simp

/-- For every cycle `C` of `fullPrecDigraph G V_P`, `phiCycle G V_P C` is an FPS. -/
theorem isFPS_phiCycle {G : SimpleGraph V} {V_P : Set V} {C : Set (V × V)}
    (hC : C ∈ cycles (fullPrecDigraph G V_P)) : IsFPS G V_P (phiCycle G V_P C) := by
  refine ⟨fun p hp ↦ (mem_phiCycle.mp hp).choose_spec.2.1, C,
    mem_cycles_of_forall_adj hC fun e he ↦ ?_⟩
  obtain ⟨p, hp, _⟩ :=
    nonempty_phi_inter_of_adj_precDigraph Set.Subset.rfl (adj_of_mem_cycles hC he)
  exact mem_psi.mpr ⟨p, mem_phiCycle.mpr ⟨e, he, hp⟩, (mem_psiSingle_iff_mem_phi hp.1).mpr hp⟩

/-- Exact cardinality decomposition of `phiCycle G V_P C` on finite vertex types. -/
theorem ncard_phiCycle_eq_sum [Finite V] {G : SimpleGraph V} {V_P : Set V} {C : Set (V × V)}
    (hC : C ∈ cycles (fullPrecDigraph G V_P)) :
    (phiCycle G V_P C).ncard = ∑ e ∈ (Set.toFinite C).toFinset, (phi G V_P e).ncard := by
  classical
  have hcoe : phiCycle G V_P C =
      (((Set.toFinite C).toFinset.biUnion fun e ↦
        (Set.toFinite (phi G V_P e)).toFinset) : Set (V × V)) := by
    ext p
    simp only [mem_phiCycle, Finset.coe_biUnion, Set.mem_iUnion, Finset.mem_coe,
      Set.Finite.mem_toFinset, exists_prop]
  rw [hcoe, Set.ncard_coe_finset, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
  · intro e₁ he₁ e₂ he₂ hne
    rw [Finset.mem_coe, Set.Finite.mem_toFinset] at he₁ he₂
    have hsnd : e₁.2 ≠ e₂.2 := fun hs ↦ hne (eq_of_mem_cycles_snd hC he₁ he₂ hs)
    exact Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦
      Set.disjoint_left.mp (disjoint_phi_of_snd_ne V_P hsnd)
        ((Set.Finite.mem_toFinset _).mp hp₁) ((Set.Finite.mem_toFinset _).mp hp₂)

/-- On finite vertex types, `phiCycle G V_P C` has cardinality at least `C.ncard`. -/
theorem le_ncard_phiCycle [Finite V] {G : SimpleGraph V} {V_P : Set V} {C : Set (V × V)}
    (hC : C ∈ cycles (fullPrecDigraph G V_P)) : C.ncard ≤ (phiCycle G V_P C).ncard := by
  rw [ncard_phiCycle_eq_sum hC]
  have hle : ∑ _e ∈ (Set.toFinite C).toFinset, 1 ≤
      ∑ e ∈ (Set.toFinite C).toFinset, (phi G V_P e).ncard := by
    refine Finset.sum_le_sum fun e he ↦ ?_
    obtain ⟨p, hp, _⟩ := nonempty_phi_inter_of_adj_precDigraph Set.Subset.rfl
      (adj_of_mem_cycles hC ((Set.Finite.mem_toFinset _).mp he))
    exact Nat.pos_of_ne_zero fun h0 ↦ by
      have hemp := (Set.ncard_eq_zero (Set.toFinite _)).mp h0
      rw [hemp] at hp
      exact hp
  simpa only [Finset.sum_const, smul_eq_mul, mul_one, ← Set.ncard_coe_finset,
    Set.Finite.coe_toFinset] using hle

private lemma finite_appliedPropagations (steps : List (RuleStep V)) :
    (appliedPropagations steps).Finite := by
  classical
  refine (Finset.finite_toSet
    (steps.map fun | .dom u v => (u, v) | .prop u v => (u, v)).toFinset).subset fun p hp ↦ ?_
  exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨.prop p.1 p.2, hp, rfl⟩)

/-- In any proper calculation of `ρ.monitoredSet V_P`, at most `C.ncard - 1` propagations from
`phiCycle G V_P C` are applied. -/
theorem ncard_appliedPropagations_inter_phiCycle_le {G : SimpleGraph V} {V_P : Set V}
    {ρ : DomAssignment G} {C : Set (V × V)}
    (hC : C ∈ cycles (fullPrecDigraph G V_P)) {steps : List (RuleStep V)}
    (hprop : IsProperCalculation G V_P ρ steps) :
    (appliedPropagations steps ∩ phiCycle G V_P C).ncard ≤ C.ncard - 1 := by
  classical
  have hex_empty : ∃ e₀ ∈ C, appliedPropagations steps ∩ phi G V_P e₀ = ∅ := by
    by_contra hnone
    push Not at hnone
    have hchoice : ∀ e : C, ∃ p, p ∈ appliedPropagations steps ∩ phi G V_P e.1 :=
      fun e ↦ hnone e.1 e.2
    let f : C → V × V := fun e ↦ (hchoice e).choose
    have hf : ∀ e : C, f e ∈ phi G V_P e.1 := fun e ↦ (hchoice e).choose_spec.2
    have hMin := (minimallyImposes_iff_exists_choice ⟨Set.Subset.rfl, ⟨C, hC⟩⟩ hC
      (by rintro _ ⟨e, rfl⟩; exact (hf e).1)).mpr ⟨f, hf, rfl⟩
    have hC_R := cycles_mono
      (precDigraph_mono (by rintro _ ⟨e, rfl⟩; exact (hchoice e).choose_spec.1)) hMin.2.1
    rw [cycles_precDigraph_appliedPropagations_eq_empty hprop] at hC_R
    exact hC_R
  obtain ⟨e₀, he₀, he₀_empty⟩ := hex_empty
  have hwitness : ∀ p ∈ appliedPropagations steps ∩ phiCycle G V_P C,
      ∃ e ∈ C \ {e₀}, p ∈ phi G V_P e := fun p ⟨hpR, hpC⟩ ↦ by
    obtain ⟨e, heC, hpe⟩ := mem_phiCycle.mp hpC
    refine ⟨e, ⟨heC, fun he_eq ↦ ?_⟩, hpe⟩
    have hp_empty : p ∈ appliedPropagations steps ∩ phi G V_P e₀ :=
      ⟨hpR, Set.mem_singleton_iff.mp he_eq ▸ hpe⟩
    rw [he₀_empty] at hp_empty
    exact hp_empty
  let g : V × V → V × V := fun p ↦
    if hp : p ∈ appliedPropagations steps ∩ phiCycle G V_P C then (hwitness p hp).choose else e₀
  have himg_sub : g '' (appliedPropagations steps ∩ phiCycle G V_P C) ⊆ C \ {e₀} := by
    rintro _ ⟨p, hp, rfl⟩
    simp only [g, hp, ↓reduceDIte]
    exact (hwitness p hp).choose_spec.1
  have hinj : Set.InjOn g (appliedPropagations steps ∩ phiCycle G V_P C) :=
    fun p₁ hp₁ p₂ hp₂ heq ↦ by
      simp only [g, hp₁, hp₂, ↓reduceDIte] at heq
      have h1s := snd_eq_of_mem_phi (hwitness p₁ hp₁).choose_spec.2
      have h2s := snd_eq_of_mem_phi (hwitness p₂ hp₂).choose_spec.2
      exact noRedundantIncoming_appliedPropagations hprop hp₁.1 hp₂.1
        (h1s.trans ((congrArg Prod.snd heq).trans h2s.symm))
  have hSfin := (finite_appliedPropagations steps).inter_of_left (phiCycle G V_P C)
  have hCfin := finite_of_mem_cycles hC
  have hle : (appliedPropagations steps ∩ phiCycle G V_P C).ncard ≤ (C \ {e₀}).ncard := by
    rw [← ncard_image_of_injOn_finite hSfin hinj]
    exact Set.ncard_le_ncard himg_sub (hCfin.subset Set.sdiff_subset)
  have hadd := Set.ncard_sdiff_singleton_add_one he₀ hCfin
  omega

/-- Every minimal FPS `F` lies inside `phiCycle G V_P (uniqueCycleOfMinimalFPS G V_P F)` with
equal cardinality. -/
theorem IsMinimalFPS.subset_phiCycle_uniqueCycle {G : SimpleGraph V} {V_P : Set V}
    {F : Set (V × V)} (hF : IsMinimalFPS G V_P F) :
    uniqueCycleOfMinimalFPS G V_P F ∈ cycles (fullPrecDigraph G V_P) ∧
      MinimallyImposes G V_P (uniqueCycleOfMinimalFPS G V_P F) F ∧
      F ⊆ phiCycle G V_P (uniqueCycleOfMinimalFPS G V_P F) ∧
      F.ncard = (uniqueCycleOfMinimalFPS G V_P F).ncard := by
  have hC := uniqueCycleOfMinimalFPS_mem_cycles hF
  have hCfull : uniqueCycleOfMinimalFPS G V_P F ∈ cycles (fullPrecDigraph G V_P) :=
    cycles_mono (precDigraph_mono hF.1.1) hC
  have hMin : MinimallyImposes G V_P (uniqueCycleOfMinimalFPS G V_P F) F :=
    hF.minimallyImposes hC
  have hsub : F ⊆ phiCycle G V_P (uniqueCycleOfMinimalFPS G V_P F) := fun p hp ↦ by
    obtain ⟨e, he, hpe⟩ := exists_mem_cycle_phi_inter_eq_singleton hCfull hMin p hp
    exact mem_phiCycle.mpr ⟨e, he, (hpe ▸ Set.mem_singleton p).1⟩
  exact ⟨hCfull, hMin, hsub, hMin.ncard_eq⟩

end ExtendedForbiddenPropagationSets

end Papers.arxiv_2605_18533
