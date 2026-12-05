module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddharth Namachivayam, "Topological
   Semantics for Common Inductive Knowledge", arXiv:2602.06927 (v3),
   https://arxiv.org/abs/2602.06927v3. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_06927.Semantics

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Tauto

/-!
# Soundness and Refutation of Backward $\mathbf{Ax}_{\mathsf{R}}$ (`arXiv:2602.06927v3`)

This module formalizes Section 6 (`example.tex:689–859`) and the soundness restriction and finite
counterexample for backward $\mathbf{Ax}_{\mathsf{R}}$ (`example.tex:632, 693–697`,
`arXiv:2602.06927v3`) from Siddharth Namachivayam, *Topological Semantics for Common Inductive
Knowledge* (`arXiv:2602.06927v3`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2602_06927.InductiveFrame.reasonOp_subset_reasonOp_reasonOp`,
  `Papers.arxiv_2602_06927.InductiveFrame.reasonOp_reasonOp_subset_of_tolerance_zero`,
  `Papers.arxiv_2602_06927.InductiveFrame.indicatesOp_indicatesOp_subset`,
  `Papers.arxiv_2602_06927.InductiveFrame.indicatesOp_reasonOp_subset`,
  `Papers.arxiv_2602_06927.InductiveFrame.indicatesOp_subset_indicatesOp_reasonOp_inter`,
  `Papers.arxiv_2602_06927.InductiveFrame.indicatesOp_inter_indicatesOp_subset`,
  `Papers.arxiv_2602_06927.InductiveFrame.indicatesOp_inter_indicatesOp_imp_subset`,
  `Papers.arxiv_2602_06927.InductiveFrame.hasReasonOp_subset_reasonOp_inter`,
  `Papers.arxiv_2602_06927.InductiveFrame.inter_hasReasonOp_subset_someTrueReasonOp`,
  `Papers.arxiv_2602_06927.InductiveFrame.generatesCIKOp_subset_hasReasonOp`,
  `Papers.arxiv_2602_06927.InductiveFrame.generatesCIKOp_subset_hasReasonOp_generatesCIKOp`,
  `Papers.arxiv_2602_06927.InductiveFrame.cikOp_subset`,
  `Papers.arxiv_2602_06927.InductiveFrame.cikOp_subset_someTrueReasonOp_cikOp`: semantic
  set-operator inclusions for all axioms.
- `Papers.arxiv_2602_06927.InductiveFrame.gfpGenStep`,
  `Papers.arxiv_2602_06927.InductiveFrame.gfpGenStep_mono`,
  `Papers.arxiv_2602_06927.InductiveFrame.gfpGenStep_iInter`,
  `Papers.arxiv_2602_06927.InductiveFrame.gfpGenStep_gfp_eq_iInter_iterate`,
  `Papers.arxiv_2602_06927.InductiveFrame.gfpGenStep_iterate_univ_eq`,
  `Papers.arxiv_2602_06927.InductiveFrame.gfpGenStep_gfp_eq_generatesCIKOp`,
  `Papers.arxiv_2602_06927.InductiveFrame.subset_generatesCIKOp_of_gfpGenStep`:
  Tarski and Kleene greatest-fixed-point characterization of $\mathbf{G}_W(P)$.
- `Papers.arxiv_2602_06927.repairedDerives_sound`,
  `Papers.arxiv_2602_06927.originalDerives_sound_of_deductive`: soundness of `RepairedDerives`
  over all inductive frames and soundness of `OriginalDerives` over deductive frames ($n_i = 0$).
- `Papers.arxiv_2602_06927.axRCounterBasis`, `Papers.arxiv_2602_06927.axRCounterFrame`,
  `Papers.arxiv_2602_06927.axR_backward_counterexample`,
  `Papers.arxiv_2602_06927.originalAxiom_axR_not_valid`,
  `Papers.arxiv_2602_06927.originalDerives_not_sound`,
  `Papers.arxiv_2602_06927.originalAxiom_axR_not_valid_univ`,
  `Papers.arxiv_2602_06927.originalDerives_not_sound_univ`: finite counterexamples refuting the
  backward direction of $\mathbf{Ax}_{\mathsf{R}}$ whenever $n_i \ge 1$ across arbitrary universes.

## Formalization notes

- **Backward direction of $\mathbf{Ax}_{\mathsf{R}}$ (`example.tex:632, 693–697`,
  `arXiv:2602.06927v3`)**: The backward direction
  $\mathbb{R}_i \mathbb{R}_i \varphi \to \mathbb{R}_i \varphi$ of $\mathbf{Ax}_{\mathsf{R}}$
  holds for deductive frames ($n_i = 0$, `reasonOp_reasonOp_subset_of_tolerance_zero`) but
  fails whenever $n_i \ge 1$: a $1$-open set $\mathbf{R}_i(W)$ can be non-empty and properly
  contained in $E^*$ while still being $1$-closed in $E^*$. Replacing $\mathbf{Ax}_{\mathsf{R}}$
  with `axRImp` restores full soundness (`repairedDerives_sound`).
-/

public section

namespace Papers.arxiv_2602_06927

open Set TopologicalSpace PaperLib

universe u v w

namespace InductiveFrame

variable {Ω : Type u} {Agent : Type v}

/-! ### Semantic Set-Operator Soundness Lemmas (`example.tex:693–812`) -/

/-- Forward $\mathbf{Ax}_{\mathsf{R}}^{\to}$ (`example.tex:693–697`): $\mathbf{R}_i(W)$ is
contained in $\mathbf{R}_i(\mathbf{R}_i(W))$. -/
theorem reasonOp_subset_reasonOp_reasonOp (F : InductiveFrame Ω Agent) (i : Agent) (W : Set Ω) :
    F.reasonOp i W ⊆ F.reasonOp i (F.reasonOp i W) := by
  let _ := (F.basis i).topology
  have h1 : Topology.IsDiffOpen 1 (F.reasonOp i W) :=
    Topology.isDiffOpen_one_iff.mpr (F.isOpen_reasonOp i W)
  have hsucc : Topology.IsDiffOpen (F.tolerance i + 1) (F.reasonOp i W) :=
    h1.mono (Nat.succ_le_succ (Nat.zero_le (F.tolerance i)))
  exact (F.isDiffOpen_succ_iff_subset_reasonOp i (F.reasonOp i W)).mp hsucc

/-- Zero-tolerance backward $\mathbf{Ax}_{\mathsf{R}}$ (`example.tex:697` for $n_i = 0$):
when agent $i$ has switching tolerance $0$,
$\mathbf{R}_i(\mathbf{R}_i(W)) \subseteq \mathbf{R}_i(W)$. -/
theorem reasonOp_reasonOp_subset_of_tolerance_zero (F : InductiveFrame Ω Agent) (i : Agent)
    (hi : F.tolerance i = 0) (W : Set Ω) :
    F.reasonOp i (F.reasonOp i W) ⊆ F.reasonOp i W := by
  intro w hw
  obtain ⟨Estar, hEstar, hYes⟩ := (F.mem_reasonOp_iff i (F.reasonOp i W) w).mp hw
  rw [hi, givesReasonYes_zero_iff] at hYes
  exact hYes (((F.basis i).mem_setsAt_iff w Estar).mp hEstar).2

/-- Operator inclusion for $\mathbf{Ax}_{\mathsf{I2}}$ (`example.tex:707–711`):
$\mathbf{I}_{i@W}(\mathbf{I}_{i@W}(P)) \subseteq \mathbf{I}_{i@W}(P)$. -/
theorem indicatesOp_indicatesOp_subset (F : InductiveFrame Ω Agent) (i : Agent) (W P : Set Ω) :
    F.indicatesOp i W (F.indicatesOp i W P) ⊆ F.indicatesOp i W P := by
  intro w hw
  rw [mem_indicatesOp_iff] at hw ⊢
  intro Estar hEstar hYes w' hw'
  have hw'I : w' ∈ F.indicatesOp i W P := hw Estar hEstar hYes hw'
  have hEstar' : Estar ∈ (F.basis i).setsAt w' :=
    ((F.basis i).mem_setsAt_iff w' Estar).mpr
      ⟨((F.basis i).mem_setsAt_iff w Estar).mp hEstar |>.1, hw'.2⟩
  exact (F.mem_indicatesOp_iff i W P w').mp hw'I Estar hEstar' hYes hw'

/-- Operator inclusion for $\mathbf{Ax}_{\mathsf{I3}}$ (`example.tex:714–718`):
$\mathbf{I}_{i@\mathbf{R}_i(W)}(P) \subseteq \mathbf{I}_{i@W}(P)$. -/
theorem indicatesOp_reasonOp_subset (F : InductiveFrame Ω Agent) (i : Agent) (W P : Set Ω) :
    F.indicatesOp i (F.reasonOp i W) P ⊆ F.indicatesOp i W P := by
  intro w hw
  rw [mem_indicatesOp_iff] at hw ⊢
  intro Estar hEstar hYes
  have hEstar_basis : Estar ∈ (F.basis i).sets :=
    ((F.basis i).mem_setsAt_iff w Estar).mp hEstar |>.1
  have hE_sub_R : Estar ⊆ F.reasonOp i W := fun x hxE ↦
    (F.mem_reasonOp_iff i W x).mpr
      ⟨Estar, ((F.basis i).mem_setsAt_iff x Estar).mpr ⟨hEstar_basis, hxE⟩, hYes⟩
  have hYesR : GivesReasonYes (F.basis i) (F.tolerance i) (F.reasonOp i W) Estar :=
    givesReasonYes_of_subset (F.basis i) (F.tolerance i) hE_sub_R
  have hRE_sub_P : F.reasonOp i W ∩ Estar ⊆ P := hw Estar hEstar hYesR
  exact fun x ⟨_, hxE⟩ ↦ hRE_sub_P ⟨hE_sub_R hxE, hxE⟩

private lemma givesReasonYes_inter_of_subset {ℰ : InfoBasis Ω} {n_tol : ℕ}
    {W P E : Set Ω} (hsub : W ∩ E ⊆ P) (h : GivesReasonYes ℰ n_tol W E) :
    GivesReasonYes ℰ n_tol (W ∩ P) E := by
  have hinter_eq : W ∩ E = (W ∩ P) ∩ E := by
    ext x
    exact ⟨fun ⟨hxW, hxE⟩ ↦ ⟨⟨hxW, hsub ⟨hxW, hxE⟩⟩, hxE⟩,
      fun ⟨⟨hxW, _⟩, hxE⟩ ↦ ⟨hxW, hxE⟩⟩
  exact (givesReasonYes_of_inter_eq ℰ n_tol hinter_eq).mp h

/-- Operator inclusion for $\mathbf{Ax}_{\mathsf{I4}}$ (`example.tex:721–725`):
$\mathbf{I}_{i@W}(P) \subseteq \mathbf{I}_{i@W}(\mathbf{R}_i(W \cap P))$. -/
theorem indicatesOp_subset_indicatesOp_reasonOp_inter (F : InductiveFrame Ω Agent)
    (i : Agent) (W P : Set Ω) :
    F.indicatesOp i W P ⊆ F.indicatesOp i W (F.reasonOp i (W ∩ P)) := by
  intro w hw
  rw [mem_indicatesOp_iff] at hw ⊢
  intro Estar hEstar hYes
  have hYesWP := givesReasonYes_inter_of_subset (hw Estar hEstar hYes) hYes
  have hEstar_basis : Estar ∈ (F.basis i).sets :=
    ((F.basis i).mem_setsAt_iff w Estar).mp hEstar |>.1
  intro w' ⟨_, hw'E⟩
  exact (F.mem_reasonOp_iff i (W ∩ P) w').mpr
    ⟨Estar, ((F.basis i).mem_setsAt_iff w' Estar).mpr ⟨hEstar_basis, hw'E⟩, hYesWP⟩

/-- Operator inclusion for $\mathbf{Ax}_{\mathsf{I5}}$ (`example.tex:728–733`):
$\mathbf{I}_{i@W}(P) \cap \mathbf{I}_{i@(W \cap P)}(Q) \subseteq \mathbf{I}_{i@W}(Q)$. -/
theorem indicatesOp_inter_indicatesOp_subset (F : InductiveFrame Ω Agent) (i : Agent)
    (W P Q : Set Ω) :
    F.indicatesOp i W P ∩ F.indicatesOp i (W ∩ P) Q ⊆ F.indicatesOp i W Q := by
  rintro w ⟨hwP, hwQ⟩
  rw [mem_indicatesOp_iff] at hwP hwQ ⊢
  intro Estar hEstar hYes
  have hWE_sub_P : W ∩ Estar ⊆ P := hwP Estar hEstar hYes
  have hYesWP := givesReasonYes_inter_of_subset hWE_sub_P hYes
  have hWPE_sub_Q : (W ∩ P) ∩ Estar ⊆ Q := hwQ Estar hEstar hYesWP
  exact fun x ⟨hxW, hxE⟩ ↦ hWPE_sub_Q ⟨⟨hxW, hWE_sub_P ⟨hxW, hxE⟩⟩, hxE⟩

/-- Operator inclusion for $\mathbf{Ax}_{\mathsf{I6}}$ (`example.tex:736–742`):
$\mathbf{I}_{i@W}(P) \cap \mathbf{I}_{i@W}(P^c \cup Q) \subseteq \mathbf{I}_{i@W}(Q)$. -/
theorem indicatesOp_inter_indicatesOp_imp_subset (F : InductiveFrame Ω Agent) (i : Agent)
    (W P Q : Set Ω) :
    F.indicatesOp i W P ∩ F.indicatesOp i W (Pᶜ ∪ Q) ⊆ F.indicatesOp i W Q := by
  rintro w ⟨hwP, hwPQ⟩
  rw [mem_indicatesOp_iff] at hwP hwPQ ⊢
  intro Estar hEstar hYes x hx
  have hxP : x ∈ P := hwP Estar hEstar hYes hx
  have hxPQ : x ∈ Pᶜ ∪ Q := hwPQ Estar hEstar hYes hx
  rcases hxPQ with hnotP | hxQ
  · exact absurd hxP hnotP
  · exact hxQ

/-- Operator inclusion for $\mathbf{Ax}_{\mathsf{B2}}$ (`example.tex:752–756`):
$\mathbf{B}_{i@W}(P) \subseteq \mathbf{R}_i(W \cap P)$. -/
theorem hasReasonOp_subset_reasonOp_inter (F : InductiveFrame Ω Agent) (i : Agent)
    (W P : Set Ω) :
    F.hasReasonOp i W P ⊆ F.reasonOp i (W ∩ P) := by
  intro w hw
  obtain ⟨hwR, hwI⟩ := (F.mem_hasReasonOp_iff i W P w).mp hw
  obtain ⟨Estar, hEstar, hYes⟩ := (F.mem_reasonOp_iff i W w).mp hwR
  have hYesWP :=
    givesReasonYes_inter_of_subset ((F.mem_indicatesOp_iff i W P w).mp hwI Estar hEstar hYes) hYes
  exact (F.mem_reasonOp_iff i (W ∩ P) w).mpr ⟨Estar, hEstar, hYesWP⟩

/-- Operator inclusion for $\mathbf{Ax}_{\mathsf{S1}}$ (`example.tex:759–763`):
$W \cap \mathbf{B}_{i@W}(P) \subseteq \mathbf{S}_i(P)$. -/
theorem inter_hasReasonOp_subset_someTrueReasonOp (F : InductiveFrame Ω Agent) (i : Agent)
    (W P : Set Ω) :
    W ∩ F.hasReasonOp i W P ⊆ F.someTrueReasonOp i P :=
  fun w ⟨hwW, hwB⟩ ↦ (F.mem_someTrueReasonOp_iff i P w).mpr ⟨W, hwW, hwB⟩

/-- Operator inclusion for $\mathbf{Ax}_{\mathsf{G1}}$ (`example.tex:787–791`):
$\mathbf{G}_W(P) \subseteq \mathbf{B}_{i@W}(P)$. -/
theorem generatesCIKOp_subset_hasReasonOp (F : InductiveFrame Ω Agent) (i : Agent)
    (W P : Set Ω) :
    F.generatesCIKOp W P ⊆ F.hasReasonOp i W P := by
  intro w hw
  have hw1 : w ∈ (F.everyoneHasReasonStep W)^[1] P :=
    (F.mem_generatesCIKOp_iff W P w).mp hw 0
  rw [Function.iterate_one, F.mem_everyoneHasReasonStep_iff] at hw1
  exact hw1 i

/-- Operator inclusion for $\mathbf{Ax}_{\mathsf{G2}}$ (`example.tex:794–798`):
$\mathbf{G}_W(P) \subseteq \mathbf{B}_{i@W}(\mathbf{G}_W(P))$. -/
theorem generatesCIKOp_subset_hasReasonOp_generatesCIKOp (F : InductiveFrame Ω Agent)
    (i : Agent) (W P : Set Ω) :
    F.generatesCIKOp W P ⊆ F.hasReasonOp i W (F.generatesCIKOp W P) := by
  intro w hw
  refine (F.mem_hasReasonOp_iff i W (F.generatesCIKOp W P) w).mpr ⟨?_, ?_⟩
  · exact F.hasReasonOp_subset_reasonOp i W P (F.generatesCIKOp_subset_hasReasonOp i W P hw)
  · rw [F.generatesCIKOp_def W P, F.indicatesOp_iInter, mem_iInter]
    intro k
    have hwk : w ∈ (F.everyoneHasReasonStep W)^[k + 2] P :=
      (F.mem_generatesCIKOp_iff W P w).mp hw (k + 1)
    rw [Function.iterate_succ_apply', F.mem_everyoneHasReasonStep_iff] at hwk
    exact ((F.mem_hasReasonOp_iff i W ((F.everyoneHasReasonStep W)^[k + 1] P) w).mp
      (hwk i)).2

/-- Operator inclusion for $\mathbf{Ax}_{\mathsf{C1}}$ (`example.tex:801–805`):
$\mathbf{C}(P) \subseteq P$. -/
theorem cikOp_subset (F : InductiveFrame Ω Agent) (P : Set Ω) :
    F.cikOp P ⊆ P := by
  rw [F.cikOp_eq_cikStep P]
  exact inter_subset_left

/-- Operator inclusion for $\mathbf{Ax}_{\mathsf{C2}}$ (`example.tex:808–812`):
$\mathbf{C}(P) \subseteq \mathbf{S}_i(\mathbf{C}(P))$. -/
theorem cikOp_subset_someTrueReasonOp_cikOp (F : InductiveFrame Ω Agent) (i : Agent)
    (P : Set Ω) :
    F.cikOp P ⊆ F.someTrueReasonOp i (F.cikOp P) :=
  (F.cikOp_eq_cikStep P).subset.trans (inter_subset_right.trans (iInter_subset _ i))

/-! ### Lemma 6.0, Lemma 6.1, Kleene Iteration for $\mathbf{R}_{\mathsf{G}}$, and
$\mathbf{R}_{\mathsf{C}}$ (`example.tex:832–859`) -/

/-- The monotone operator
$X \mapsto \bigcap_{i \in N} (\mathbf{B}_{i@W}(P) \cap \mathbf{B}_{i@W}(X))$ on
$\mathcal{P}(\Omega)$ (`example.tex:834–852`). -/
def gfpGenStep (F : InductiveFrame Ω Agent) (W P : Set Ω) : Set Ω →o Set Ω where
  toFun X := ⋂ i : Agent, (F.hasReasonOp i W P ∩ F.hasReasonOp i W X)
  monotone' _ _ hX :=
    iInter_mono fun i ↦ inter_subset_inter_right _ (F.hasReasonOp_mono i W hX)

/-- Definitional equality for `InductiveFrame.gfpGenStep`. -/
theorem gfpGenStep_def (F : InductiveFrame Ω Agent) (W P : Set Ω) :
    (F.gfpGenStep W P : Set Ω → Set Ω) =
      fun X ↦ ⋂ i : Agent, (F.hasReasonOp i W P ∩ F.hasReasonOp i W X) := by rfl

/-- Evaluation of `InductiveFrame.gfpGenStep`. -/
@[simp, grind =]
theorem gfpGenStep_apply (F : InductiveFrame Ω Agent) (W P X : Set Ω) :
    F.gfpGenStep W P X = ⋂ i : Agent, (F.hasReasonOp i W P ∩ F.hasReasonOp i W X) := by rfl

/-- Monotonicity of `F.gfpGenStep W P` (Lemma 6.0, `example.tex:834–838`). -/
theorem gfpGenStep_mono (F : InductiveFrame Ω Agent) (W P : Set Ω) :
    Monotone (F.gfpGenStep W P) :=
  (F.gfpGenStep W P).monotone

/-- Non-empty intersection preservation of `F.gfpGenStep W P` (Lemma 6.1,
`example.tex:841–845`). -/
theorem gfpGenStep_iInter {J : Sort*} [Nonempty J] (F : InductiveFrame Ω Agent)
    (W P : Set Ω) (X : J → Set Ω) :
    F.gfpGenStep W P (⋂ j : J, X j) = ⋂ j : J, F.gfpGenStep W P (X j) := by
  obtain ⟨j₀⟩ := ‹Nonempty J›
  ext w
  simp only [gfpGenStep_apply, hasReasonOp_def, indicatesOp_iInter, mem_iInter, mem_inter_iff]
  exact ⟨fun h j i ↦ ⟨(h i).1, (h i).2.1, (h i).2.2 j⟩,
    fun h i ↦ ⟨(h j₀ i).1, (h j₀ i).2.1, fun j ↦ (h j i).2.2⟩⟩

private lemma gfpGenStep_iterate_univ_antitone (F : InductiveFrame Ω Agent) (W P : Set Ω) :
    Antitone (fun k : ℕ ↦ (F.gfpGenStep W P)^[k + 1] Set.univ) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
  exact (F.gfpGenStep_mono W P).iterate (k + 1) (subset_univ _)

/-- Kleene fixed-point theorem for `F.gfpGenStep W P` (`example.tex:852`): the greatest fixed
point of `F.gfpGenStep W P` equals $\bigcap_{k \in \mathbb{N}^+} \mathbf{e}_W^k(P)$. -/
theorem gfpGenStep_gfp_eq_iInter_iterate (F : InductiveFrame Ω Agent) (W P : Set Ω) :
    (F.gfpGenStep W P).gfp = ⋂ k : ℕ, (F.gfpGenStep W P)^[k + 1] Set.univ := by
  let T := F.gfpGenStep W P
  refine Subset.antisymm (subset_iInter fun k ↦ ?_) (T.le_gfp ?_)
  · induction k with
    | zero =>
      rw [Function.iterate_one, ← T.map_gfp]
      exact T.monotone (subset_univ _)
    | succ k ih =>
      rw [Function.iterate_succ_apply', ← T.map_gfp]
      exact T.monotone ih
  · rw [F.gfpGenStep_iInter W P]
    refine subset_iInter fun k ↦ ?_
    rw [← Function.iterate_succ_apply' T (k + 1) Set.univ]
    exact iInter_subset (fun m ↦ T^[m + 1] Set.univ) (k + 1)

private lemma gfpGenStep_iterate_univ_zero (F : InductiveFrame Ω Agent) (W P : Set Ω) :
    (F.gfpGenStep W P)^[1] Set.univ = (F.everyoneHasReasonStep W)^[1] P := by
  rw [Function.iterate_one, Function.iterate_one, gfpGenStep_apply, everyoneHasReasonStep_def]
  congr 1
  funext i
  rw [hasReasonOp_univ]
  exact inter_eq_left.mpr (F.hasReasonOp_subset_reasonOp i W P)

/-- Iteration identity $\mathbf{e}_W^k(P) = \mathbf{E}_W^k(P)$ for all $k \ge 1$
(`example.tex:852`). -/
theorem gfpGenStep_iterate_univ_eq (F : InductiveFrame Ω Agent) (W P : Set Ω) (k : ℕ) :
    (F.gfpGenStep W P)^[k + 1] Set.univ = (F.everyoneHasReasonStep W)^[k + 1] P := by
  induction k with
  | zero => exact F.gfpGenStep_iterate_univ_zero W P
  | succ k ih =>
    have hEk_sub_E1 : (F.everyoneHasReasonStep W)^[k + 1] P ⊆ F.everyoneHasReasonStep W P := by
      have hdesc := F.gfpGenStep_iterate_univ_antitone W P (Nat.zero_le k)
      dsimp only at hdesc
      rw [ih, F.gfpGenStep_iterate_univ_zero, Function.iterate_one] at hdesc
      exact hdesc
    have hEsucc_sub_E1 :
        (F.everyoneHasReasonStep W)^[k + 2] P ⊆ F.everyoneHasReasonStep W P := by
      intro w hw
      rw [Function.iterate_succ_apply', mem_everyoneHasReasonStep_iff] at hw
      rw [mem_everyoneHasReasonStep_iff]
      intro i
      obtain ⟨hwR, hwI⟩ := (F.mem_hasReasonOp_iff i W _ w).mp (hw i)
      refine (F.mem_hasReasonOp_iff i W P w).mpr ⟨hwR, ?_⟩
      have hsub_ind : (F.everyoneHasReasonStep W)^[k + 1] P ⊆ F.indicatesOp i W P :=
        hEk_sub_E1.trans fun _ hx ↦
          ((F.mem_hasReasonOp_iff i W P _).mp
            ((F.mem_everyoneHasReasonStep_iff W P _).mp hx i)).2
      exact F.indicatesOp_indicatesOp_subset i W P (F.indicatesOp_mono i W hsub_ind hwI)
    rw [Function.iterate_succ_apply', ih, gfpGenStep_apply]
    ext w
    simp only [mem_iInter, mem_inter_iff]
    constructor
    · intro hw
      rw [Function.iterate_succ_apply', mem_everyoneHasReasonStep_iff]
      exact fun i ↦ (hw i).2
    · intro hw i
      have hwE : w ∈ (F.everyoneHasReasonStep W)^[k + 2] P := hw
      have hwE1 : w ∈ F.everyoneHasReasonStep W P := hEsucc_sub_E1 hwE
      rw [Function.iterate_succ_apply', mem_everyoneHasReasonStep_iff] at hwE
      exact ⟨(F.mem_everyoneHasReasonStep_iff W P w).mp hwE1 i, hwE i⟩

/-- Coincidence of $\mathbf{G}_W(P)$ with the greatest fixed point of `F.gfpGenStep W P`
(`example.tex:852`). -/
theorem gfpGenStep_gfp_eq_generatesCIKOp (F : InductiveFrame Ω Agent) (W P : Set Ω) :
    (F.gfpGenStep W P).gfp = F.generatesCIKOp W P := by
  rw [F.gfpGenStep_gfp_eq_iInter_iterate W P, F.generatesCIKOp_def W P]
  simp only [F.gfpGenStep_iterate_univ_eq W P]

/-- Soundness of the $\mathbf{R}_{\mathsf{G}}$ fixed-point rule via `F.gfpGenStep W P`
(`example.tex:852`). -/
theorem subset_generatesCIKOp_of_gfpGenStep (F : InductiveFrame Ω Agent) {W P Q : Set Ω}
    (hQ : Q ⊆ F.everyoneHasReasonStep W Q) (hP : Q ⊆ F.everyoneHasReasonStep W P) :
    Q ⊆ F.generatesCIKOp W P := by
  rw [← F.gfpGenStep_gfp_eq_generatesCIKOp W P]
  refine (F.gfpGenStep W P).le_gfp fun w hw ↦ ?_
  simp only [gfpGenStep_apply, mem_iInter, mem_inter_iff]
  intro i
  exact ⟨(F.mem_everyoneHasReasonStep_iff W P w).mp (hP hw) i,
    (F.mem_everyoneHasReasonStep_iff W Q w).mp (hQ hw) i⟩

/-- Soundness of the $\mathbf{R}_{\mathsf{C}}$ fixed-point rule (`example.tex:855–859`): if
$W \subseteq \bigcap_{i \in N} \mathbf{S}_i(W)$ and $W \subseteq P$, then
$W \subseteq \mathbf{C}(P)$. -/
theorem subset_cikOp_of_subset (F : InductiveFrame Ω Agent) {W P : Set Ω}
    (hS : W ⊆ ⋂ i : Agent, F.someTrueReasonOp i W) (hP : W ⊆ P) :
    W ⊆ F.cikOp P :=
  F.le_cikOp (subset_inter hP hS)

end InductiveFrame

/-! ### Axiom Validity, Rule Soundness, and System Soundness (`example.tex:693–859`) -/

section Soundness

variable {PropVar : Type u} {Agent : Type v}

private lemma valid_of_eval_subset {φ ψ : Formula PropVar Agent}
    (h : ∀ {Ω : Type w} (M : InductiveModel PropVar Ω Agent), M.eval φ ⊆ M.eval ψ) :
    Valid.{u, v, w} (φ.imp ψ) := by
  rw [valid_def]
  intro Ω F
  rw [validInFrame_iff_eval_eq_univ]
  intro v
  let M : InductiveModel PropVar Ω Agent := ⟨F, v⟩
  rw [InductiveModel.eval_imp, eq_univ_iff_forall]
  intro x
  by_cases hx : x ∈ M.eval φ
  · exact Or.inr (h M hx)
  · exact Or.inl hx

private lemma valid_of_eval_eq {φ ψ : Formula PropVar Agent}
    (h : ∀ {Ω : Type w} (M : InductiveModel PropVar Ω Agent), M.eval φ = M.eval ψ) :
    Valid.{u, v, w} (φ.iff ψ) := by
  rw [valid_def]
  intro Ω F
  rw [validInFrame_iff_eval_eq_univ]
  intro v
  let M : InductiveModel PropVar Ω Agent := ⟨F, v⟩
  rw [InductiveModel.eval_iff, eq_univ_iff_forall]
  intro x
  have heq : M.eval φ = M.eval ψ := h M
  rw [heq]
  exact ⟨em' _, em' _⟩

/-- Validity of $\mathbf{Ax}_{\mathsf{R}}^{\to}$ across all inductive frames. -/
theorem valid_axRImp (i : Agent) (φ : Formula PropVar Agent) :
    Valid.{u, v, w} ((Formula.reason i φ).imp (Formula.reason i (Formula.reason i φ))) :=
  valid_of_eval_subset fun M ↦ by
    simpa only [InductiveModel.eval_reason] using
      M.frame.reasonOp_subset_reasonOp_reasonOp i (M.eval φ)

/-- Validity of $\mathbf{Ax}_{\mathsf{I1}}$ across all inductive frames. -/
theorem valid_axI1 (i : Agent) (φ : Formula PropVar Agent) :
    Valid.{u, v, w} (Formula.indicates i φ φ) := by
  rw [valid_def]
  intro Ω F
  rw [validInFrame_iff_eval_eq_univ]
  intro v
  simp only [InductiveModel.eval_indicates, InductiveFrame.indicatesOp_self]

/-- Validity of $\mathbf{Ax}_{\mathsf{I2}}$ across all inductive frames. -/
theorem valid_axI2 (i : Agent) (φ₁ φ₂ : Formula PropVar Agent) :
    Valid.{u, v, w}
      ((Formula.indicates i φ₁ (Formula.indicates i φ₁ φ₂)).imp
        (Formula.indicates i φ₁ φ₂)) :=
  valid_of_eval_subset fun M ↦ by
    simpa only [InductiveModel.eval_indicates] using
      M.frame.indicatesOp_indicatesOp_subset i (M.eval φ₁) (M.eval φ₂)

/-- Validity of $\mathbf{Ax}_{\mathsf{I3}}$ across all inductive frames. -/
theorem valid_axI3 (i : Agent) (φ₁ φ₂ : Formula PropVar Agent) :
    Valid.{u, v, w}
      ((Formula.indicates i (Formula.reason i φ₁) φ₂).imp (Formula.indicates i φ₁ φ₂)) :=
  valid_of_eval_subset fun M ↦ by
    simpa only [InductiveModel.eval_indicates, InductiveModel.eval_reason] using
      M.frame.indicatesOp_reasonOp_subset i (M.eval φ₁) (M.eval φ₂)

/-- Validity of $\mathbf{Ax}_{\mathsf{I4}}$ across all inductive frames. -/
theorem valid_axI4 (i : Agent) (φ₁ φ₂ : Formula PropVar Agent) :
    Valid.{u, v, w}
      ((Formula.indicates i φ₁ φ₂).imp
        (Formula.indicates i φ₁ (Formula.reason i (φ₁.and φ₂)))) :=
  valid_of_eval_subset fun M ↦ by
    simpa only [InductiveModel.eval_indicates, InductiveModel.eval_reason,
      InductiveModel.eval_and] using
      M.frame.indicatesOp_subset_indicatesOp_reasonOp_inter i (M.eval φ₁) (M.eval φ₂)

/-- Validity of $\mathbf{Ax}_{\mathsf{I5}}$ across all inductive frames. -/
theorem valid_axI5 (i : Agent) (φ₁ φ₂ φ₃ : Formula PropVar Agent) :
    Valid.{u, v, w}
      (((Formula.indicates i φ₁ φ₂).and (Formula.indicates i (φ₁.and φ₂) φ₃)).imp
        (Formula.indicates i φ₁ φ₃)) :=
  valid_of_eval_subset fun M ↦ by
    simpa only [InductiveModel.eval_and, InductiveModel.eval_indicates] using
      M.frame.indicatesOp_inter_indicatesOp_subset i (M.eval φ₁) (M.eval φ₂) (M.eval φ₃)

/-- Validity of $\mathbf{Ax}_{\mathsf{I6}}$ across all inductive frames. -/
theorem valid_axI6 (i : Agent) (φ₁ φ₂ φ₃ : Formula PropVar Agent) :
    Valid.{u, v, w}
      (((Formula.indicates i φ₁ φ₂).and (Formula.indicates i φ₁ (φ₂.imp φ₃))).imp
        (Formula.indicates i φ₁ φ₃)) :=
  valid_of_eval_subset fun M ↦ by
    simpa only [InductiveModel.eval_and, InductiveModel.eval_indicates,
      InductiveModel.eval_imp] using
      M.frame.indicatesOp_inter_indicatesOp_imp_subset i (M.eval φ₁) (M.eval φ₂) (M.eval φ₃)

/-- Validity of $\mathbf{Ax}_{\mathsf{B1}}$ across all inductive frames. -/
theorem valid_axB1 (i : Agent) (φ₁ φ₂ : Formula PropVar Agent) :
    Valid.{u, v, w}
      ((Formula.hasReason i φ₁ φ₂).iff
        ((Formula.reason i φ₁).and (Formula.indicates i φ₁ φ₂))) :=
  valid_of_eval_eq fun M ↦ by
    simp only [InductiveModel.eval_hasReason, InductiveModel.eval_and, InductiveModel.eval_reason,
      InductiveModel.eval_indicates, InductiveFrame.hasReasonOp_def]

/-- Validity of $\mathbf{Ax}_{\mathsf{B2}}$ across all inductive frames. -/
theorem valid_axB2 (i : Agent) (φ₁ φ₂ : Formula PropVar Agent) :
    Valid.{u, v, w} ((Formula.hasReason i φ₁ φ₂).imp (Formula.reason i (φ₁.and φ₂))) :=
  valid_of_eval_subset fun M ↦ by
    simpa only [InductiveModel.eval_hasReason, InductiveModel.eval_reason,
      InductiveModel.eval_and] using
      M.frame.hasReasonOp_subset_reasonOp_inter i (M.eval φ₁) (M.eval φ₂)

/-- Validity of $\mathbf{Ax}_{\mathsf{S1}}$ across all inductive frames. -/
theorem valid_axS1 (i : Agent) (φ₁ φ₂ : Formula PropVar Agent) :
    Valid.{u, v, w} ((φ₁.and (Formula.hasReason i φ₁ φ₂)).imp (Formula.someTrueReason i φ₂)) :=
  valid_of_eval_subset fun M ↦ by
    simpa only [InductiveModel.eval_and, InductiveModel.eval_hasReason,
      InductiveModel.eval_someTrueReason] using
      M.frame.inter_hasReasonOp_subset_someTrueReasonOp i (M.eval φ₁) (M.eval φ₂)

/-- Validity of $\mathbf{Ax}_{\mathsf{S2}}$ across all inductive frames. -/
theorem valid_axS2 (i : Agent) (φ : Formula PropVar Agent) :
    Valid.{u, v, w} ((Formula.someTrueReason i φ).imp φ) :=
  valid_of_eval_subset fun M ↦ by
    simpa only [InductiveModel.eval_someTrueReason] using
      M.frame.someTrueReasonOp_subset i (M.eval φ)

/-- Validity of $\mathbf{Ax}_{\mathsf{S3}}$ across all inductive frames. -/
theorem valid_axS3 (i : Agent) (φ : Formula PropVar Agent) :
    Valid.{u, v, w}
      ((Formula.someTrueReason i φ).iff
        (Formula.someTrueReason i (Formula.someTrueReason i φ))) :=
  valid_of_eval_eq fun M ↦ by
    simp only [InductiveModel.eval_someTrueReason, InductiveFrame.someTrueReasonOp_idem]

/-- Validity of $\mathbf{Ax}_{\mathsf{S4}}$ across all inductive frames. -/
theorem valid_axS4 (i : Agent) (φ₁ φ₂ : Formula PropVar Agent) :
    Valid.{u, v, w}
      (((Formula.someTrueReason i φ₁).and (Formula.someTrueReason i φ₂)).iff
        (Formula.someTrueReason i (φ₁.and φ₂))) :=
  valid_of_eval_eq fun M ↦ by
    simp only [InductiveModel.eval_and, InductiveModel.eval_someTrueReason,
      InductiveFrame.someTrueReasonOp_inter]

/-- Validity of $\mathbf{Ax}_{\mathsf{G1}}$ across all inductive frames. -/
theorem valid_axG1 (i : Agent) (φ₁ φ₂ : Formula PropVar Agent) :
    Valid.{u, v, w} ((Formula.generatesCIK φ₁ φ₂).imp (Formula.hasReason i φ₁ φ₂)) :=
  valid_of_eval_subset fun M ↦ by
    simpa only [InductiveModel.eval_generatesCIK, InductiveModel.eval_hasReason] using
      M.frame.generatesCIKOp_subset_hasReasonOp i (M.eval φ₁) (M.eval φ₂)

/-- Validity of $\mathbf{Ax}_{\mathsf{G2}}$ across all inductive frames. -/
theorem valid_axG2 (i : Agent) (φ₁ φ₂ : Formula PropVar Agent) :
    Valid.{u, v, w}
      ((Formula.generatesCIK φ₁ φ₂).imp (Formula.hasReason i φ₁ (Formula.generatesCIK φ₁ φ₂))) :=
  valid_of_eval_subset fun M ↦ by
    simpa only [InductiveModel.eval_generatesCIK, InductiveModel.eval_hasReason] using
      M.frame.generatesCIKOp_subset_hasReasonOp_generatesCIKOp i (M.eval φ₁) (M.eval φ₂)

/-- Validity of $\mathbf{Ax}_{\mathsf{C1}}$ across all inductive frames. -/
theorem valid_axC1 (φ : Formula PropVar Agent) :
    Valid.{u, v, w} ((Formula.commonIK φ).imp φ) :=
  valid_of_eval_subset fun M ↦ by
    simpa only [InductiveModel.eval_commonIK] using M.frame.cikOp_subset (M.eval φ)

/-- Validity of $\mathbf{Ax}_{\mathsf{C2}}$ across all inductive frames. -/
theorem valid_axC2 (i : Agent) (φ : Formula PropVar Agent) :
    Valid.{u, v, w} ((Formula.commonIK φ).imp (Formula.someTrueReason i (Formula.commonIK φ))) :=
  valid_of_eval_subset fun M ↦ by
    simpa only [InductiveModel.eval_commonIK, InductiveModel.eval_someTrueReason] using
      M.frame.cikOp_subset_someTrueReasonOp_cikOp i (M.eval φ)

/-- Classical propositional tautologies are valid in every inductive frame. -/
theorem validInFrame_propTaut {Ω : Type w} (F : InductiveFrame Ω Agent)
    {φ : Formula PropVar Agent} (h : φ.IsPropTautology) : ValidInFrame F φ := by
  rw [validInFrame_def]
  intro v x
  rw [InductiveModel.satisfies_iff, InductiveModel.mem_eval_iff_propEval]
  exact (Formula.isPropTautology_iff.mp h) _

/-- Modus ponens preserves validity in any inductive frame. -/
theorem validInFrame_mp {Ω : Type w} (F : InductiveFrame Ω Agent)
    {φ ψ : Formula PropVar Agent}
    (himp : ValidInFrame F (φ.imp ψ)) (hφ : ValidInFrame F φ) :
    ValidInFrame F ψ := by
  rw [validInFrame_def] at himp hφ ⊢
  intro v x
  have h1 := (InductiveModel.satisfies_iff _ _ _).mp (himp v x)
  have h2 := (InductiveModel.satisfies_iff _ _ _).mp (hφ v x)
  rw [InductiveModel.eval_imp, mem_union, mem_compl_iff] at h1
  exact (InductiveModel.satisfies_iff _ _ _).mpr (h1.resolve_left (not_not.mpr h2))

/-- Rule $\mathbf{R}_{\mathsf{R}}$ preserves validity in any inductive frame. -/
theorem validInFrame_rR {Ω : Type w} (F : InductiveFrame Ω Agent) (i : Agent)
    {φ : Formula PropVar Agent} (hφ : ValidInFrame F φ) :
    ValidInFrame F (.reason i φ) := by
  rw [validInFrame_iff_eval_eq_univ] at hφ ⊢
  intro v
  rw [InductiveModel.eval_reason, hφ v, InductiveFrame.reasonOp_univ]

/-- Rule $\mathbf{R}_{\mathsf{I}}$ preserves validity in any inductive frame. -/
theorem validInFrame_rI {Ω : Type w} (F : InductiveFrame Ω Agent) (i : Agent)
    (φ₁ : Formula PropVar Agent) {φ₂ : Formula PropVar Agent} (hφ₂ : ValidInFrame F φ₂) :
    ValidInFrame F (.indicates i φ₁ φ₂) := by
  rw [validInFrame_iff_eval_eq_univ] at hφ₂ ⊢
  intro v
  rw [InductiveModel.eval_indicates, hφ₂ v, InductiveFrame.indicatesOp_univ]

private lemma eval_imp_conjAgents_subset {Ω : Type w} {F : InductiveFrame Ω Agent}
    (agents : List Agent) (hcov : ∀ i : Agent, i ∈ agents)
    {φ : Formula PropVar Agent} {f : Agent → Formula PropVar Agent}
    (h : ValidInFrame F (φ.imp (Formula.conjAgents agents f)))
    (v : PropVar → Set Ω) (i : Agent) :
    ({frame := F, val := v} : InductiveModel PropVar Ω Agent).eval φ ⊆
      ({frame := F, val := v} : InductiveModel PropVar Ω Agent).eval (f i) := by
  intro y hy
  have hy' := (InductiveModel.satisfies_iff _ _ _).mp ((validInFrame_def F _ ▸ h) v y)
  rw [InductiveModel.eval_imp, mem_union, mem_compl_iff] at hy'
  have hyConj := hy'.resolve_left (not_not.mpr hy)
  rw [InductiveModel.mem_eval_conjAgents] at hyConj
  exact hyConj i (hcov i)

/-- Rule $\mathbf{R}_{\mathsf{G}}$ preserves validity in any inductive frame. -/
theorem validInFrame_rG {Ω : Type w} (F : InductiveFrame Ω Agent)
    (agents : List Agent) (hcov : ∀ i : Agent, i ∈ agents)
    {φ₁ φ₂ φ₃ : Formula PropVar Agent}
    (hQ : ValidInFrame F (φ₃.imp (Formula.conjAgents agents (fun i ↦ .hasReason i φ₁ φ₃))))
    (hP : ValidInFrame F (φ₃.imp (Formula.conjAgents agents (fun i ↦ .hasReason i φ₁ φ₂)))) :
    ValidInFrame F (φ₃.imp (.generatesCIK φ₁ φ₂)) := by
  rw [validInFrame_def]
  intro v x
  let M : InductiveModel PropVar Ω Agent := ⟨F, v⟩
  rw [InductiveModel.satisfies_iff, InductiveModel.eval_imp, mem_union, mem_compl_iff]
  by_cases hx : x ∈ M.eval φ₃
  · refine Or.inr ?_
    have hsubQ : M.eval φ₃ ⊆ F.everyoneHasReasonStep (M.eval φ₁) (M.eval φ₃) := by
      intro y hy
      rw [InductiveFrame.mem_everyoneHasReasonStep_iff]
      intro i
      simpa only [InductiveModel.eval_hasReason] using
        eval_imp_conjAgents_subset agents hcov hQ v i hy
    have hsubP : M.eval φ₃ ⊆ F.everyoneHasReasonStep (M.eval φ₁) (M.eval φ₂) := by
      intro y hy
      rw [InductiveFrame.mem_everyoneHasReasonStep_iff]
      intro i
      simpa only [InductiveModel.eval_hasReason] using
        eval_imp_conjAgents_subset agents hcov hP v i hy
    rw [InductiveModel.eval_generatesCIK]
    exact F.subset_generatesCIKOp_of_gfpGenStep hsubQ hsubP hx
  · exact Or.inl hx

/-- Rule $\mathbf{R}_{\mathsf{C}}$ preserves validity in any inductive frame. -/
theorem validInFrame_rC {Ω : Type w} (F : InductiveFrame Ω Agent)
    (agents : List Agent) (hcov : ∀ i : Agent, i ∈ agents)
    {φ₁ φ₂ : Formula PropVar Agent}
    (hS : ValidInFrame F (φ₁.imp (Formula.conjAgents agents (fun i ↦ .someTrueReason i φ₁))))
    (hP : ValidInFrame F (φ₁.imp φ₂)) :
    ValidInFrame F (φ₁.imp (.commonIK φ₂)) := by
  rw [validInFrame_def]
  intro v x
  let M : InductiveModel PropVar Ω Agent := ⟨F, v⟩
  rw [InductiveModel.satisfies_iff, InductiveModel.eval_imp, mem_union, mem_compl_iff]
  by_cases hx : x ∈ M.eval φ₁
  · refine Or.inr ?_
    have hsubS : M.eval φ₁ ⊆ ⋂ i : Agent, F.someTrueReasonOp i (M.eval φ₁) := by
      intro y hy
      rw [mem_iInter]
      intro i
      simpa only [InductiveModel.eval_someTrueReason] using
        eval_imp_conjAgents_subset agents hcov hS v i hy
    have hsubP : M.eval φ₁ ⊆ M.eval φ₂ := by
      intro y hy
      have hyP := (InductiveModel.satisfies_iff _ _ _).mp ((validInFrame_def F _ ▸ hP) v y)
      rw [InductiveModel.eval_imp, mem_union, mem_compl_iff] at hyP
      exact hyP.resolve_left (not_not.mpr hy)
    rw [InductiveModel.eval_commonIK]
    exact F.subset_cikOp_of_subset hsubS hsubP hx
  · exact Or.inl hx

/-- Every instance of `RepairedAxiom` is valid across all inductive frames. -/
theorem repairedAxiom_valid {φ : Formula PropVar Agent} (h : RepairedAxiom φ) :
    Valid.{u, v, w} φ := by
  cases h with
  | axRImp i ψ => exact valid_axRImp i ψ
  | axI1 i ψ => exact valid_axI1 i ψ
  | axI2 i ψ₁ ψ₂ => exact valid_axI2 i ψ₁ ψ₂
  | axI3 i ψ₁ ψ₂ => exact valid_axI3 i ψ₁ ψ₂
  | axI4 i ψ₁ ψ₂ => exact valid_axI4 i ψ₁ ψ₂
  | axI5 i ψ₁ ψ₂ ψ₃ => exact valid_axI5 i ψ₁ ψ₂ ψ₃
  | axI6 i ψ₁ ψ₂ ψ₃ => exact valid_axI6 i ψ₁ ψ₂ ψ₃
  | axB1 i ψ₁ ψ₂ => exact valid_axB1 i ψ₁ ψ₂
  | axB2 i ψ₁ ψ₂ => exact valid_axB2 i ψ₁ ψ₂
  | axS1 i ψ₁ ψ₂ => exact valid_axS1 i ψ₁ ψ₂
  | axS2 i ψ => exact valid_axS2 i ψ
  | axS3 i ψ => exact valid_axS3 i ψ
  | axS4 i ψ₁ ψ₂ => exact valid_axS4 i ψ₁ ψ₂
  | axG1 i ψ₁ ψ₂ => exact valid_axG1 i ψ₁ ψ₂
  | axG2 i ψ₁ ψ₂ => exact valid_axG2 i ψ₁ ψ₂
  | axC1 ψ => exact valid_axC1 ψ
  | axC2 i ψ => exact valid_axC2 i ψ

/-- Soundness of the repaired proof system (`example.tex:689–859`): every formula derivable in
`RepairedDerives` is valid across all inductive frames. -/
theorem repairedDerives_sound {φ : Formula PropVar Agent} (h : RepairedDerives.{u, v} φ) :
    Valid.{u, v, w} φ := by
  induction h with
  | propTaut ht =>
    rw [valid_def]
    exact fun _ F ↦ validInFrame_propTaut F ht
  | ax ha => exact repairedAxiom_valid ha
  | mp _ _ ih₁ ih₂ =>
    rw [valid_def] at ih₁ ih₂ ⊢
    exact fun Ω F ↦ validInFrame_mp F (ih₁ Ω F) (ih₂ Ω F)
  | rR i _ ih =>
    rw [valid_def] at ih ⊢
    exact fun Ω F ↦ validInFrame_rR F i (ih Ω F)
  | rI i φ₁ _ ih =>
    rw [valid_def] at ih ⊢
    exact fun Ω F ↦ validInFrame_rI F i φ₁ (ih Ω F)
  | rG agents hcov _ _ ih₁ ih₂ =>
    rw [valid_def] at ih₁ ih₂ ⊢
    exact fun Ω F ↦ validInFrame_rG F agents hcov (ih₁ Ω F) (ih₂ Ω F)
  | rC agents hcov _ _ ih₁ ih₂ =>
    rw [valid_def] at ih₁ ih₂ ⊢
    exact fun Ω F ↦ validInFrame_rC F agents hcov (ih₁ Ω F) (ih₂ Ω F)

/-- Every instance of `OriginalAxiom` is valid in all deductive frames ($n_i = 0$ for all
agents $i$). -/
theorem originalAxiom_validInDeductiveFrames {φ : Formula PropVar Agent} (h : OriginalAxiom φ) :
    ValidInDeductiveFrames.{u, v, w} φ := by
  rw [validInDeductiveFrames_def]
  cases h with
  | axR i ψ =>
    intro Ω F htol
    rw [validInFrame_iff_eval_eq_univ]
    intro v
    let M : InductiveModel PropVar Ω Agent := ⟨F, v⟩
    have heq : M.eval (.reason i ψ) = M.eval (.reason i (.reason i ψ)) := by
      simp only [InductiveModel.eval_reason]
      exact Subset.antisymm
        (F.reasonOp_subset_reasonOp_reasonOp i (M.eval ψ))
        (F.reasonOp_reasonOp_subset_of_tolerance_zero i (htol i) (M.eval ψ))
    rw [InductiveModel.eval_iff, heq, eq_univ_iff_forall]
    intro _
    exact ⟨em' _, em' _⟩
  | axI1 i ψ => exact fun Ω F _ ↦ (valid_def _ ▸ valid_axI1 i ψ) Ω F
  | axI2 i ψ₁ ψ₂ => exact fun Ω F _ ↦ (valid_def _ ▸ valid_axI2 i ψ₁ ψ₂) Ω F
  | axI3 i ψ₁ ψ₂ => exact fun Ω F _ ↦ (valid_def _ ▸ valid_axI3 i ψ₁ ψ₂) Ω F
  | axI4 i ψ₁ ψ₂ => exact fun Ω F _ ↦ (valid_def _ ▸ valid_axI4 i ψ₁ ψ₂) Ω F
  | axI5 i ψ₁ ψ₂ ψ₃ => exact fun Ω F _ ↦ (valid_def _ ▸ valid_axI5 i ψ₁ ψ₂ ψ₃) Ω F
  | axI6 i ψ₁ ψ₂ ψ₃ => exact fun Ω F _ ↦ (valid_def _ ▸ valid_axI6 i ψ₁ ψ₂ ψ₃) Ω F
  | axB1 i ψ₁ ψ₂ => exact fun Ω F _ ↦ (valid_def _ ▸ valid_axB1 i ψ₁ ψ₂) Ω F
  | axB2 i ψ₁ ψ₂ => exact fun Ω F _ ↦ (valid_def _ ▸ valid_axB2 i ψ₁ ψ₂) Ω F
  | axS1 i ψ₁ ψ₂ => exact fun Ω F _ ↦ (valid_def _ ▸ valid_axS1 i ψ₁ ψ₂) Ω F
  | axS2 i ψ => exact fun Ω F _ ↦ (valid_def _ ▸ valid_axS2 i ψ) Ω F
  | axS3 i ψ => exact fun Ω F _ ↦ (valid_def _ ▸ valid_axS3 i ψ) Ω F
  | axS4 i ψ₁ ψ₂ => exact fun Ω F _ ↦ (valid_def _ ▸ valid_axS4 i ψ₁ ψ₂) Ω F
  | axG1 i ψ₁ ψ₂ => exact fun Ω F _ ↦ (valid_def _ ▸ valid_axG1 i ψ₁ ψ₂) Ω F
  | axG2 i ψ₁ ψ₂ => exact fun Ω F _ ↦ (valid_def _ ▸ valid_axG2 i ψ₁ ψ₂) Ω F
  | axC1 ψ => exact fun Ω F _ ↦ (valid_def _ ▸ valid_axC1 ψ) Ω F
  | axC2 i ψ => exact fun Ω F _ ↦ (valid_def _ ▸ valid_axC2 i ψ) Ω F

/-- Every formula derivable in `OriginalDerives` is valid in all deductive frames ($n_i = 0$
for all agents $i$). -/
theorem originalDerives_sound_of_deductive {φ : Formula PropVar Agent}
    (h : OriginalDerives.{u, v} φ) : ValidInDeductiveFrames.{u, v, w} φ := by
  induction h with
  | propTaut ht =>
    rw [validInDeductiveFrames_def]
    exact fun _ F _ ↦ validInFrame_propTaut F ht
  | ax ha => exact originalAxiom_validInDeductiveFrames ha
  | mp _ _ ih₁ ih₂ =>
    rw [validInDeductiveFrames_def] at ih₁ ih₂ ⊢
    exact fun Ω F htol ↦ validInFrame_mp F (ih₁ Ω F htol) (ih₂ Ω F htol)
  | rR i _ ih =>
    rw [validInDeductiveFrames_def] at ih ⊢
    exact fun Ω F htol ↦ validInFrame_rR F i (ih Ω F htol)
  | rI i φ₁ _ ih =>
    rw [validInDeductiveFrames_def] at ih ⊢
    exact fun Ω F htol ↦ validInFrame_rI F i φ₁ (ih Ω F htol)
  | rG agents hcov _ _ ih₁ ih₂ =>
    rw [validInDeductiveFrames_def] at ih₁ ih₂ ⊢
    exact fun Ω F htol ↦ validInFrame_rG F agents hcov (ih₁ Ω F htol) (ih₂ Ω F htol)
  | rC agents hcov _ _ ih₁ ih₂ =>
    rw [validInDeductiveFrames_def] at ih₁ ih₂ ⊢
    exact fun Ω F htol ↦ validInFrame_rC F agents hcov (ih₁ Ω F htol) (ih₂ Ω F htol)

end Soundness

/-! ### Soundness Restriction and Refutation of Backward $\mathbf{Ax}_{\mathsf{R}}$
(`example.tex:632, 693–697`) -/

section AxRCounterexample

private def axRCounterSets : Set (Set (Fin 3)) :=
  {({0} : Set (Fin 3)), {1, 2}, Set.univ}

/-- A three-world information basis on `Fin 3` with clopen partition `{{0}, {1, 2}, univ}`
refuting the backward direction of $\mathbf{Ax}_{\mathsf{R}}$ at every tolerance $n \ge 1$. -/
def axRCounterBasis : InfoBasis (Fin 3) where
  sets := axRCounterSets
  nonempty_of_mem E hE := by
    rcases hE with rfl | rfl | rfl
    · exact ⟨0, mem_singleton 0⟩
    · exact ⟨1, by simp⟩
    · exact ⟨0, mem_univ 0⟩
  cover w := ⟨Set.univ, Or.inr (Or.inr rfl), mem_univ w⟩
  inter_subset w E₁ h₁ E₂ h₂ hw₁ hw₂ := by
    rcases h₁ with rfl | rfl | rfl <;> rcases h₂ with rfl | rfl | rfl
    · exact ⟨{0}, Or.inl rfl, hw₁, subset_inter Subset.rfl Subset.rfl⟩
    · exfalso
      have : w = 0 := mem_singleton_iff.mp hw₁
      subst this
      simp at hw₂
    · exact ⟨{0}, Or.inl rfl, hw₁, subset_inter Subset.rfl (subset_univ _)⟩
    · exfalso
      have : w = 0 := mem_singleton_iff.mp hw₂
      subst this
      simp at hw₁
    · exact ⟨{1, 2}, Or.inr (Or.inl rfl), hw₁, subset_inter Subset.rfl Subset.rfl⟩
    · exact ⟨{1, 2}, Or.inr (Or.inl rfl), hw₁, subset_inter Subset.rfl (subset_univ _)⟩
    · exact ⟨{0}, Or.inl rfl, hw₂, subset_inter (subset_univ _) Subset.rfl⟩
    · exact ⟨{1, 2}, Or.inr (Or.inl rfl), hw₂, subset_inter (subset_univ _) Subset.rfl⟩
    · exact ⟨Set.univ, Or.inr (Or.inr rfl), hw₁, subset_inter Subset.rfl Subset.rfl⟩

/-- Single-agent inductive frame over `axRCounterBasis` with switching tolerance `n`. -/
def axRCounterFrame (n : ℕ) : InductiveFrame (Fin 3) Unit where
  nonempty := ⟨0⟩
  basis := fun _ ↦ axRCounterBasis
  tolerance := fun _ ↦ n

private lemma axRCounterBasis_isOpen_iff (S : Set (Fin 3)) :
    @IsOpen (Fin 3) axRCounterBasis.topology S ↔
      S = ∅ ∨ S = {0} ∨ S = {1, 2} ∨ S = Set.univ := by
  rw [axRCounterBasis.isOpen_iff]
  constructor
  · intro h
    have h12_sub : ∀ x ∈ ({1, 2} : Set (Fin 3)), x ∈ S → ({1, 2} : Set (Fin 3)) ⊆ S := by
      intro x hx12 hxS
      obtain ⟨E, hE, hES⟩ := h x hxS
      rcases (axRCounterBasis.mem_setsAt_iff x E).mp hE with ⟨rfl | rfl | rfl, hmem⟩
      · fin_cases x <;> simp at hx12 hmem
      · exact hES
      · exact (subset_univ _).trans hES
    by_cases h0 : (0 : Fin 3) ∈ S
    · obtain ⟨E, hE0, hES⟩ := h 0 h0
      rcases (axRCounterBasis.mem_setsAt_iff 0 E).mp hE0 with ⟨rfl | rfl | rfl, h0E⟩
      · by_cases h12 : (1 : Fin 3) ∈ S ∨ (2 : Fin 3) ∈ S
        · have hsub12 : ({1, 2} : Set (Fin 3)) ⊆ S :=
            h12.elim (h12_sub 1 (by simp)) (h12_sub 2 (by simp))
          refine Or.inr (Or.inr (Or.inr (eq_univ_iff_forall.mpr fun x ↦ ?_)))
          fin_cases x
          · exact h0
          · exact hsub12 (by simp)
          · exact hsub12 (by simp)
        · push Not at h12
          exact Or.inr (Or.inl (by ext x; fin_cases x <;> simp [h0, h12.1, h12.2]))
      · exact absurd h0E (by decide)
      · exact Or.inr (Or.inr (Or.inr (eq_univ_of_univ_subset hES)))
    · by_cases h12 : (1 : Fin 3) ∈ S ∨ (2 : Fin 3) ∈ S
      · have hsub12 : ({1, 2} : Set (Fin 3)) ⊆ S :=
          h12.elim (h12_sub 1 (by simp)) (h12_sub 2 (by simp))
        refine Or.inr (Or.inr (Or.inl ?_))
        ext x
        fin_cases x
        · simp [h0]
        · simp [hsub12 (by simp : (1 : Fin 3) ∈ ({1, 2} : Set (Fin 3)))]
        · simp [hsub12 (by simp : (2 : Fin 3) ∈ ({1, 2} : Set (Fin 3)))]
      · push Not at h12
        exact Or.inl (by ext x; fin_cases x <;> simp [h0, h12.1, h12.2])
  · rintro (rfl | rfl | rfl | rfl) w hw
    · exact absurd hw (notMem_empty w)
    · exact ⟨{0}, (axRCounterBasis.mem_setsAt_iff w {0}).mpr ⟨Or.inl rfl, hw⟩, Subset.rfl⟩
    · exact ⟨{1, 2}, (axRCounterBasis.mem_setsAt_iff w {1, 2}).mpr ⟨Or.inr (Or.inl rfl), hw⟩,
        Subset.rfl⟩
    · exact ⟨Set.univ, (axRCounterBasis.mem_setsAt_iff w Set.univ).mpr
        ⟨Or.inr (Or.inr rfl), mem_univ w⟩, Subset.rfl⟩

private lemma axRCounterBasis_not_givesReasonYes_of_mem (n : ℕ) {E : Set (Fin 3)}
    (h1E : (1 : Fin 3) ∈ E) (h2E : (2 : Fin 3) ∈ E) :
    ¬ GivesReasonYes axRCounterBasis n {0, 1} E := by
  let t : TopologicalSpace E :=
    @instTopologicalSpaceSubtype (Fin 3) (· ∈ E) axRCounterBasis.topology
  have hopen_iff : ∀ U : Set E, @IsOpen E t U →
      ((⟨1, h1E⟩ : E) ∈ U ↔ (⟨2, h2E⟩ : E) ∈ U) := by
    intro U hU
    rcases (@isOpen_induced_iff E (Fin 3) axRCounterBasis.topology _ Subtype.val).mp hU with
      ⟨V, hV, rfl⟩
    rw [axRCounterBasis_isOpen_iff] at hV
    rcases hV with rfl | rfl | rfl | rfl <;> simp
  have hdiff_iff : ∀ (k : ℕ) (O : Fin k → Set E), (∀ j, @IsOpen E t (O j)) →
      ((⟨1, h1E⟩ : E) ∈ Topology.nestedDiff k O ↔
        (⟨2, h2E⟩ : E) ∈ Topology.nestedDiff k O) := by
    intro k
    induction k with
    | zero => intro O _; rw [Topology.nestedDiff_zero]; simp
    | succ k ih =>
      intro O hO
      simp only [Topology.nestedDiff_succ, mem_sdiff]
      have h0 := hopen_iff (O 0) (hO 0)
      have htail := ih (fun j ↦ O j.succ) (fun j ↦ hO j.succ)
      tauto
  rw [givesReasonYes_iff]
  rintro ⟨k, _, hclosed, _⟩
  rw [@Topology.isDiffClosed_iff E t k _, @Topology.isDiffOpen_iff E t k _] at hclosed
  rcases hclosed with ⟨O, hO, _, hOeq⟩
  have hmem1 : (⟨1, h1E⟩ : E) ∉ (((↑) : E → Fin 3) ⁻¹' {0, 1})ᶜ := by simp
  have hmem2 : (⟨2, h2E⟩ : E) ∈ (((↑) : E → Fin 3) ⁻¹' {0, 1})ᶜ := by simp
  have heqv := hdiff_iff k O hO
  rw [← hOeq] at heqv
  exact hmem1 (heqv.mpr hmem2)

/-- Refutation of backward $\mathbf{Ax}_{\mathsf{R}}$ (`example.tex:632, 693–697`): for every
$n \ge 1$, the single-agent frame `axRCounterFrame n` satisfies
$\mathbf{R}_i(\{0, 1\}) = \{0\}$ and $\mathbf{R}_i(\mathbf{R}_i(\{0, 1\})) = \Omega$,
invalidating both $\mathbb{R}_i \mathbb{R}_i p \to \mathbb{R}_i p$ and
$\mathbb{R}_i p \leftrightarrow \mathbb{R}_i \mathbb{R}_i p$ at world $1$ under $v(p) = \{0, 1\}$.
-/
theorem axR_backward_counterexample (n : ℕ) (hn : 1 ≤ n) :
    (axRCounterFrame n).reasonOp () {0, 1} = {0} ∧
    (axRCounterFrame n).reasonOp () ((axRCounterFrame n).reasonOp () {0, 1}) = Set.univ ∧
    ¬ ({frame := axRCounterFrame n, val := fun _ ↦ ({0, 1} : Set (Fin 3))} :
        InductiveModel Unit (Fin 3) Unit).Satisfies (1 : Fin 3)
        ((Formula.reason () (.reason () (.var ()))).imp (Formula.reason () (.var ()))) ∧
    ¬ ({frame := axRCounterFrame n, val := fun _ ↦ ({0, 1} : Set (Fin 3))} :
        InductiveModel Unit (Fin 3) Unit).Satisfies (1 : Fin 3)
        ((Formula.reason () (.var ())).iff (Formula.reason () (Formula.reason () (.var ())))) ∧
    ¬ ValidInFrame (axRCounterFrame n)
        ((Formula.reason () (.reason () (.var ()))).imp (Formula.reason () (.var ()))) ∧
    ¬ ValidInFrame (axRCounterFrame n)
        ((Formula.reason () (.var ())).iff
          (Formula.reason () (Formula.reason () (.var ())))) := by
  have hR1 : (axRCounterFrame n).reasonOp () {0, 1} = {0} := by
    ext w
    rw [InductiveFrame.mem_reasonOp_iff, mem_singleton_iff]
    constructor
    · rintro ⟨E, hEw, hYes⟩
      have hE_parts := (axRCounterBasis.mem_setsAt_iff w E).mp hEw
      rcases hE_parts.1 with rfl | rfl | rfl
      · exact mem_singleton_iff.mp hE_parts.2
      · exact absurd hYes (axRCounterBasis_not_givesReasonYes_of_mem n (by simp) (by simp))
      · exact absurd hYes
          (axRCounterBasis_not_givesReasonYes_of_mem n (mem_univ 1) (mem_univ 2))
    · rintro rfl
      refine ⟨{0}, (axRCounterBasis.mem_setsAt_iff 0 {0}).mpr ⟨Or.inl rfl, mem_singleton 0⟩, ?_⟩
      exact givesReasonYes_of_subset axRCounterBasis n (fun x hx ↦ by
        rw [mem_singleton_iff] at hx
        simp [hx])
  have hYes0 : GivesReasonYes axRCounterBasis n {0} Set.univ := by
    let t : TopologicalSpace (↥(Set.univ : Set (Fin 3))) :=
      @instTopologicalSpaceSubtype (Fin 3) (· ∈ Set.univ) axRCounterBasis.topology
    rw [givesReasonYes_iff]
    refine ⟨1, hn, ?_, Or.inr ?_⟩
    · rw [@Topology.isDiffClosed_one_iff _ t, ← @isOpen_compl_iff _ _ t]
      refine (@isOpen_induced_iff (↥(Set.univ : Set (Fin 3))) (Fin 3)
        axRCounterBasis.topology _ Subtype.val).mpr
        ⟨{1, 2}, (axRCounterBasis_isOpen_iff {1, 2}).mpr (Or.inr (Or.inr (Or.inl rfl))), ?_⟩
      ext ⟨x, _⟩
      fin_cases x <;> simp
    · rw [Nat.sub_self, @Topology.isDiffOpen_zero_iff _ t]
      intro heq
      have hmem : (⟨0, mem_univ 0⟩ : ↥(Set.univ : Set (Fin 3))) ∈
          ((↑) : ↥(Set.univ : Set (Fin 3)) → Fin 3) ⁻¹' ({0} : Set (Fin 3)) := mem_singleton 0
      rw [heq] at hmem
      exact hmem
  have hR2 : (axRCounterFrame n).reasonOp () ((axRCounterFrame n).reasonOp () {0, 1}) =
      Set.univ := by
    rw [hR1, eq_univ_iff_forall]
    intro w
    rw [InductiveFrame.mem_reasonOp_iff]
    exact ⟨Set.univ, (axRCounterBasis.mem_setsAt_iff w Set.univ).mpr
      ⟨Or.inr (Or.inr rfl), mem_univ w⟩, hYes0⟩
  let M : InductiveModel Unit (Fin 3) Unit := ⟨axRCounterFrame n, fun _ ↦ ({0, 1} : Set (Fin 3))⟩
  have hsat_imp : ¬ M.Satisfies (1 : Fin 3)
      ((Formula.reason () (.reason () (.var ()))).imp (Formula.reason () (.var ()))) := by
    intro hsat
    rw [InductiveModel.satisfies_iff, InductiveModel.eval_imp, InductiveModel.eval_reason,
      InductiveModel.eval_reason, InductiveModel.eval_var, hR2, hR1, mem_union, mem_compl_iff]
      at hsat
    rcases hsat with hnot | h0
    · exact hnot (mem_univ 1)
    · simp at h0
  have hsat_iff : ¬ M.Satisfies (1 : Fin 3)
      ((Formula.reason () (.var ())).iff (Formula.reason () (Formula.reason () (.var ())))) := by
    intro hsat
    simp only [InductiveModel.satisfies_iff, InductiveModel.eval_iff, InductiveModel.eval_reason,
      InductiveModel.eval_var] at hsat
    rw [hR2, hR1, mem_inter_iff, mem_union, mem_union, mem_compl_iff, mem_compl_iff] at hsat
    rcases hsat.2 with hnot | h0
    · exact hnot (mem_univ 1)
    · simp at h0
  exact ⟨hR1, hR2, hsat_imp, hsat_iff,
    fun hv ↦ hsat_imp ((validInFrame_def _ _ ▸ hv) (fun _ ↦ {0, 1}) 1),
    fun hv ↦ hsat_iff ((validInFrame_def _ _ ▸ hv) (fun _ ↦ {0, 1}) 1)⟩

/-- The literal biconditional schema $\mathbf{Ax}_{\mathsf{R}}$ is not valid across all
inductive frames. -/
theorem originalAxiom_axR_not_valid :
    ¬ Valid.{0, 0, 0}
      ((Formula.reason () (.var () : Formula Unit Unit)).iff
        (Formula.reason () (Formula.reason () (.var ())))) := by
  intro hv
  rw [valid_def] at hv
  exact (axR_backward_counterexample 1 le_rfl).2.2.2.2.2 (hv (Fin 3) (axRCounterFrame 1))

/-- The original Hilbert-style proof system `OriginalDerives` is not sound over arbitrary
inductive frames (`example.tex:632, 693–697`). -/
theorem originalDerives_not_sound :
    ¬ (∀ φ : Formula Unit Unit, OriginalDerives φ → Valid.{0, 0, 0} φ) := by
  intro hsound
  have hax : OriginalAxiom
      ((Formula.reason () (.var () : Formula Unit Unit)).iff
        (Formula.reason () (Formula.reason () (.var ())))) :=
    OriginalAxiom.axR () (.var ())
  exact originalAxiom_axR_not_valid (hsound _ (OriginalDerives.ax hax))

private def axRCounterBasisULift : InfoBasis (ULift.{w} (Fin 3)) where
  sets := (Set.preimage ULift.down) '' axRCounterBasis.sets
  nonempty_of_mem := by
    rintro _ ⟨E, hE, rfl⟩
    obtain ⟨x, hx⟩ := axRCounterBasis.nonempty_of_mem E hE
    exact ⟨ULift.up x, hx⟩
  cover x := by
    obtain ⟨E, hE, hx⟩ := axRCounterBasis.cover x.down
    exact ⟨ULift.down ⁻¹' E, ⟨E, hE, rfl⟩, hx⟩
  inter_subset := by
    rintro x _ ⟨E₁, h₁, rfl⟩ _ ⟨E₂, h₂, rfl⟩ hx₁ hx₂
    obtain ⟨E₃, h₃, hx₃, hsub⟩ := axRCounterBasis.inter_subset x.down E₁ h₁ E₂ h₂ hx₁ hx₂
    exact ⟨ULift.down ⁻¹' E₃, ⟨E₃, h₃, rfl⟩, hx₃, Set.preimage_mono hsub⟩

private def axRCounterFrameULift (n : ℕ) :
    InductiveFrame (ULift.{w} (Fin 3)) (ULift.{v} Unit) where
  nonempty := ⟨ULift.up 0⟩
  basis := fun _ ↦ axRCounterBasisULift.{w}
  tolerance := fun _ ↦ n

private lemma axRCounterBasisULift_isOpen_preimage (S : Set (Fin 3)) :
    @IsOpen (ULift.{w} (Fin 3)) axRCounterBasisULift.{w}.topology (ULift.down ⁻¹' S) ↔
      @IsOpen (Fin 3) axRCounterBasis.topology S := by
  rw [axRCounterBasisULift.{w}.isOpen_iff, axRCounterBasis.isOpen_iff]
  constructor
  · intro h x hx
    obtain ⟨E', hE', hsub⟩ := h (ULift.up.{w} x) hx
    rcases (axRCounterBasisULift.{w}.mem_setsAt_iff (ULift.up.{w} x) E').mp hE' with
      ⟨⟨E, hE, rfl⟩, hxE⟩
    refine ⟨E, (axRCounterBasis.mem_setsAt_iff x E).mpr ⟨hE, hxE⟩, fun z hz ↦ ?_⟩
    exact hsub (show ULift.up.{w} z ∈ ULift.down ⁻¹' E from hz)
  · intro h y hy
    obtain ⟨E, hE, hsub⟩ := h y.down hy
    rcases (axRCounterBasis.mem_setsAt_iff y.down E).mp hE with ⟨hEsets, hyE⟩
    refine ⟨ULift.down ⁻¹' E,
      (axRCounterBasisULift.{w}.mem_setsAt_iff y (ULift.down ⁻¹' E)).mpr ⟨⟨E, hEsets, rfl⟩, hyE⟩,
      Set.preimage_mono hsub⟩

private lemma axRCounterBasisULift_givesReasonYes_iff (n : ℕ) (W E : Set (Fin 3)) :
    GivesReasonYes axRCounterBasisULift.{w} n (ULift.down ⁻¹' W) (ULift.down ⁻¹' E) ↔
      GivesReasonYes axRCounterBasis n W E := by
  let t : TopologicalSpace E :=
    @instTopologicalSpaceSubtype (Fin 3) (· ∈ E) axRCounterBasis.topology
  let t' : TopologicalSpace (↥(ULift.down ⁻¹' E : Set (ULift.{w} (Fin 3)))) :=
    @instTopologicalSpaceSubtype (ULift.{w} (Fin 3)) (· ∈ ULift.down ⁻¹' E)
      axRCounterBasisULift.{w}.topology
  have hdown_cont : @Continuous (ULift.{w} (Fin 3)) (Fin 3)
      axRCounterBasisULift.{w}.topology axRCounterBasis.topology ULift.down :=
    continuous_def.mpr fun S hS ↦ (axRCounterBasisULift_isOpen_preimage.{w} S).mpr hS
  have hup_cont : @Continuous (Fin 3) (ULift.{w} (Fin 3))
      axRCounterBasis.topology axRCounterBasisULift.{w}.topology ULift.up :=
    continuous_def.mpr fun U hU ↦
      (axRCounterBasisULift_isOpen_preimage.{w} (ULift.up ⁻¹' U)).mp (by
        have heq : ULift.down ⁻¹' (ULift.up ⁻¹' U) = U := by
          ext y
          simp
        rwa [heq])
  let fdown : ↥(ULift.down ⁻¹' E : Set (ULift.{w} (Fin 3))) → ↥E :=
    fun y ↦ ⟨y.1.down, y.2⟩
  let fup : ↥E → ↥(ULift.down ⁻¹' E : Set (ULift.{w} (Fin 3))) :=
    fun x ↦ ⟨ULift.up x.1, x.2⟩
  have hfdown_cont : @Continuous _ _ t' t fdown :=
    continuous_induced_rng.mpr
      (@Continuous.comp _ _ _ t' axRCounterBasisULift.{w}.topology axRCounterBasis.topology _ _
        hdown_cont
        (@continuous_induced_dom (↥(ULift.down ⁻¹' E : Set (ULift.{w} (Fin 3))))
          (ULift.{w} (Fin 3)) Subtype.val axRCounterBasisULift.{w}.topology))
  have hfup_cont : @Continuous _ _ t t' fup :=
    continuous_induced_rng.mpr
      (@Continuous.comp _ _ _ t axRCounterBasis.topology axRCounterBasisULift.{w}.topology _ _
        hup_cont
        (@continuous_induced_dom ↥E (Fin 3) Subtype.val axRCounterBasis.topology))
  have hpre1 : fdown ⁻¹' (((↑) : E → Fin 3) ⁻¹' W) =
      ((↑) : ↥(ULift.down ⁻¹' E : Set (ULift.{w} (Fin 3))) → ULift.{w} (Fin 3)) ⁻¹'
        (ULift.down ⁻¹' W) := by
    ext y
    rfl
  have hpre2 : fup ⁻¹'
      (((↑) : ↥(ULift.down ⁻¹' E : Set (ULift.{w} (Fin 3))) → ULift.{w} (Fin 3)) ⁻¹'
        (ULift.down ⁻¹' W)) =
      ((↑) : E → Fin 3) ⁻¹' W := by
    ext x
    rfl
  rw [givesReasonYes_iff, givesReasonYes_iff]
  constructor
  · rintro ⟨k, hk, hcl, hopen⟩
    refine ⟨k, hk, ?_, ?_⟩
    · rw [← hpre2]
      exact hcl.preimage hfup_cont
    · rcases hopen with rfl | hno
      · exact Or.inl rfl
      · refine Or.inr fun ho ↦ hno ?_
        rw [← hpre1]
        exact ho.preimage hfdown_cont
  · rintro ⟨k, hk, hcl, hopen⟩
    refine ⟨k, hk, ?_, ?_⟩
    · rw [← hpre1]
      exact hcl.preimage hfdown_cont
    · rcases hopen with rfl | hno
      · exact Or.inl rfl
      · refine Or.inr fun ho ↦ hno ?_
        rw [← hpre2]
        exact ho.preimage hfup_cont

private lemma axRCounterFrameULift_reasonOp (n : ℕ) (i : ULift.{v} Unit) (W : Set (Fin 3)) :
    (axRCounterFrameULift.{v, w} n).reasonOp i (ULift.down ⁻¹' W) =
      ULift.down ⁻¹' ((axRCounterFrame n).reasonOp () W) := by
  ext y
  rw [InductiveFrame.mem_reasonOp_iff, mem_preimage, InductiveFrame.mem_reasonOp_iff]
  constructor
  · rintro ⟨E', hE', hYes⟩
    rcases (axRCounterBasisULift.{w}.mem_setsAt_iff y E').mp hE' with ⟨⟨E, hE, rfl⟩, hyE⟩
    exact ⟨E, (axRCounterBasis.mem_setsAt_iff y.down E).mpr ⟨hE, hyE⟩,
      (axRCounterBasisULift_givesReasonYes_iff.{w} n W E).mp hYes⟩
  · rintro ⟨E, hE, hYes⟩
    rcases (axRCounterBasis.mem_setsAt_iff y.down E).mp hE with ⟨hEsets, hyE⟩
    exact ⟨ULift.down ⁻¹' E,
      (axRCounterBasisULift.{w}.mem_setsAt_iff y (ULift.down ⁻¹' E)).mpr ⟨⟨E, hEsets, rfl⟩, hyE⟩,
      (axRCounterBasisULift_givesReasonYes_iff.{w} n W E).mpr hYes⟩

/-- Universe-polymorphic refutation of the literal biconditional schema $\mathbf{Ax}_{\mathsf{R}}$
across inductive frames in arbitrary universes (`example.tex:632, 693–697`). -/
theorem originalAxiom_axR_not_valid_univ :
    ¬ Valid.{u, v, w}
      ((Formula.reason (ULift.up ())
          (.var (ULift.up ()) : Formula (ULift.{u} Unit) (ULift.{v} Unit))).iff
        (Formula.reason (ULift.up ())
          (Formula.reason (ULift.up ()) (.var (ULift.up ()))))) := by
  intro hv
  rw [valid_def] at hv
  have hbase := axR_backward_counterexample 1 le_rfl
  have hR1 : (axRCounterFrameULift.{v, w} 1).reasonOp (ULift.up ())
      (ULift.down ⁻¹' ({0, 1} : Set (Fin 3))) =
      ULift.down ⁻¹' ({0} : Set (Fin 3)) := by
    rw [axRCounterFrameULift_reasonOp, hbase.1]
  have hR2 : (axRCounterFrameULift.{v, w} 1).reasonOp (ULift.up ())
      ((axRCounterFrameULift.{v, w} 1).reasonOp (ULift.up ())
        (ULift.down ⁻¹' ({0, 1} : Set (Fin 3)))) = Set.univ := by
    rw [hR1, axRCounterFrameULift_reasonOp, ← hbase.1, hbase.2.1, Set.preimage_univ]
  have hsat := (validInFrame_def _ _ ▸ hv (ULift.{w} (Fin 3)) (axRCounterFrameULift.{v, w} 1))
    (fun _ ↦ ULift.down ⁻¹' ({0, 1} : Set (Fin 3))) (ULift.up (1 : Fin 3))
  simp only [InductiveModel.satisfies_iff, InductiveModel.eval_iff, InductiveModel.eval_reason,
    InductiveModel.eval_var] at hsat
  rw [hR2, hR1, mem_inter_iff, mem_union, mem_union, mem_compl_iff, mem_compl_iff] at hsat
  rcases hsat.2 with hnot | h0
  · exact hnot (mem_univ _)
  · simp at h0

/-- Universe-polymorphic refutation of the soundness of `OriginalDerives` across arbitrary
universes (`example.tex:632, 693–697`). -/
theorem originalDerives_not_sound_univ :
    ¬ (∀ φ : Formula (ULift.{u} Unit) (ULift.{v} Unit),
      OriginalDerives.{u, v} φ → Valid.{u, v, w} φ) := by
  intro hsound
  have hax : OriginalAxiom.{u, v}
      ((Formula.reason (ULift.up ())
          (.var (ULift.up ()) : Formula (ULift.{u} Unit) (ULift.{v} Unit))).iff
        (Formula.reason (ULift.up ())
          (Formula.reason (ULift.up ()) (.var (ULift.up ()))))) :=
    OriginalAxiom.axR (ULift.up ()) (.var (ULift.up ()))
  exact originalAxiom_axR_not_valid_univ.{u, v, w} (hsound _ (OriginalDerives.ax hax))

end AxRCounterexample

end Papers.arxiv_2602_06927
