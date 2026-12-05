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

public import Papers.arxiv_2602_06927.Learning
public import Papers.arxiv_2602_06927.Syntax
public import PaperLib.Topology.Sets.KuratowskiInterior
public import Mathlib.Order.FixedPoints
public import Mathlib.Topology.Order

import Mathlib.Tactic.Tauto

/-!
# Topological Semantics for Common Inductive Knowledge (`arXiv:2602.06927v3`)

This module formalizes Lewis's **L1**/**L2** hierarchy equivalence (`example.tex:163–182`),
Section 4 (`example.tex:425–565`), and Section 5 (`example.tex:611–625`) from Siddharth
Namachivayam, *Topological Semantics for Common Inductive Knowledge* (`arXiv:2602.06927v3`),
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2602_06927.InductiveFrame`: epistemic frames
  $\mathcal{F} = (\Omega, (\mathcal{E}_i, n_i)_{i \in N})$ with non-empty world set $\Omega$.
- `Papers.arxiv_2602_06927.InductiveFrame.reasonOp`,
  `Papers.arxiv_2602_06927.InductiveFrame.indicatesOp`,
  `Papers.arxiv_2602_06927.InductiveFrame.hasReasonOp`,
  `Papers.arxiv_2602_06927.InductiveFrame.someTrueReasonOp`,
  `Papers.arxiv_2602_06927.InductiveFrame.everyoneHasReasonStep`,
  `Papers.arxiv_2602_06927.InductiveFrame.generatesCIKOp`,
  `Papers.arxiv_2602_06927.InductiveFrame.lewisL1Step`,
  `Papers.arxiv_2602_06927.InductiveFrame.iInter_lewisL1Step_eq_generatesCIKOp`,
  `Papers.arxiv_2602_06927.InductiveFrame.cikStep`,
  `Papers.arxiv_2602_06927.InductiveFrame.cikOp`: semantic modal operators $\mathbf{R}_i$,
  $\mathbf{I}_{i@W}$, $\mathbf{B}_{i@W}$, $\mathbf{S}_i$, $\mathbf{G}_W$ (with Lewis **L1**
  hierarchy equivalence), and $\mathbf{C}$.
- `Papers.arxiv_2602_06927.InductiveFrame.someTrueReasonOp_mono`,
  `Papers.arxiv_2602_06927.InductiveFrame.cikStep_isGreatest_gfp`,
  `Papers.arxiv_2602_06927.InductiveFrame.someTrueReasonOp_eq_interior_of_tolerance_zero`,
  `Papers.arxiv_2602_06927.InductiveFrame.someTrueReasonOp_univ`,
  `Papers.arxiv_2602_06927.InductiveFrame.someTrueReasonOp_subset`,
  `Papers.arxiv_2602_06927.InductiveFrame.someTrueReasonOp_idem`,
  `Papers.arxiv_2602_06927.InductiveFrame.someTrueReasonOp_eq_sUnion_isDiffOpen`,
  `Papers.arxiv_2602_06927.InductiveFrame.someTrueReasonOp_eq_sUnion_isDiffOpen_two`,
  `Papers.arxiv_2602_06927.InductiveFrame.someTrueReasonOp_inter`: Lemma 4.0, Theorem 4.0,
  Lemma 4.1, Theorems 4.1–4.4, and Lemmas 4.2–4.5.
- `Papers.arxiv_2602_06927.InductiveFrame.agentTopology`,
  `Papers.arxiv_2602_06927.InductiveFrame.cikTopology`,
  `Papers.arxiv_2602_06927.InductiveFrame.cikOp_eq_interior`,
  `Papers.arxiv_2602_06927.InductiveFrame.cikOp_eq_of_pos_tolerance`: Kuratowski topologies
  $\mathcal{T}_{\mathbf{S}_i}$, intersection topology
  $\bigcap_{i \in N} \mathcal{T}_{\mathbf{S}_i}$, Theorem 4.5, and tolerance invariance for
  truly inductive agents.
- `Papers.arxiv_2602_06927.InductiveModel`, `Papers.arxiv_2602_06927.InductiveModel.eval`,
  `Papers.arxiv_2602_06927.InductiveModel.Satisfies`,
  `Papers.arxiv_2602_06927.ValidInFrame`, `Papers.arxiv_2602_06927.Valid`,
  `Papers.arxiv_2602_06927.ValidInDeductiveFrames`: models, truth evaluation, and validity.
-/

public section

namespace Papers.arxiv_2602_06927

open Set TopologicalSpace PaperLib

universe u v w

/-! ### Helper properties of `GivesReasonYes` -/

section ReasonAux

/-- If evidence $E \in \mathcal{E}$ gives reason simpliciter to believe $W$, then
$W \cap E$ is non-empty. -/
theorem givesReasonYes_inter_nonempty {Ω : Type*} {ℰ : InfoBasis Ω} (n_tol : ℕ)
    {W E : Set Ω} (hE : E ∈ ℰ.sets) (h : GivesReasonYes ℰ n_tol W E) :
    (W ∩ E).Nonempty := by
  let _ : TopologicalSpace E := @instTopologicalSpaceSubtype Ω (· ∈ E) ℰ.topology
  rcases (givesReasonYes_iff ℰ n_tol W E).mp h with ⟨k, _, hclosed, hnot⟩
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty] at hempty
  have hpre : (((↑) : E → Ω) ⁻¹' W) = ∅ := by
    ext ⟨x, hx⟩
    simp only [mem_preimage, mem_empty_iff_false, iff_false]
    intro hxW
    have hxmem : x ∈ W ∩ E := ⟨hxW, hx⟩
    rw [hempty] at hxmem
    exact hxmem
  cases k with
  | zero =>
    rw [hpre, Topology.isDiffClosed_zero_iff] at hclosed
    obtain ⟨x, hx⟩ := ℰ.nonempty_of_mem E hE
    have hmem : (⟨x, hx⟩ : E) ∈ (∅ : Set E) := hclosed ▸ mem_univ _
    exact hmem
  | succ m =>
    have hnot' := hnot.resolve_left (Nat.succ_ne_zero m)
    rw [Nat.succ_sub_one, hpre] at hnot'
    exact hnot' (Topology.isDiffOpen_empty m)

end ReasonAux

/-! ### Frames and epistemic set operators (`example.tex:426–450`) -/

/-- An **inductive frame** $\mathcal{F} = (\Omega, (\mathcal{E}_i, n_i)_{i \in N})$ consisting of
a non-empty set of possible worlds $\Omega$, an information basis $\mathcal{E}_i$, and a finite
switching tolerance $n_i \in \mathbb{N}$ for every agent $i$ (`example.tex:426`). -/
structure InductiveFrame (Ω : Type u) (Agent : Type v) where
  /-- Non-emptiness of the world space $\Omega$. -/
  nonempty : Nonempty Ω
  /-- Information basis $\mathcal{E}_i$ for each agent $i$. -/
  basis : Agent → InfoBasis Ω
  /-- Finite switching tolerance $n_i$ for each agent $i$. -/
  tolerance : Agent → ℕ

namespace InductiveFrame

variable {Ω : Type u} {Agent : Type v}

/-- Extensionality for inductive frames. -/
@[ext]
theorem ext {F₁ F₂ : InductiveFrame Ω Agent} (hb : F₁.basis = F₂.basis)
    (ht : F₁.tolerance = F₂.tolerance) : F₁ = F₂ := by
  cases F₁
  cases F₂
  simp only [mk.injEq]
  exact ⟨hb, ht⟩

/-- Replace the tolerance profile of an inductive frame while keeping its worlds and bases. -/
def withTolerance (F : InductiveFrame Ω Agent) (tol : Agent → ℕ) : InductiveFrame Ω Agent where
  nonempty := F.nonempty
  basis := F.basis
  tolerance := tol

/-- Definitional equality for `InductiveFrame.withTolerance`. -/
theorem withTolerance_def (F : InductiveFrame Ω Agent) (tol : Agent → ℕ) :
    F.withTolerance tol = ⟨F.nonempty, F.basis, tol⟩ := by rfl

/-- The basis of `F.withTolerance tol` equals `F.basis`. -/
@[simp, grind =]
theorem withTolerance_basis (F : InductiveFrame Ω Agent) (tol : Agent → ℕ) :
    (F.withTolerance tol).basis = F.basis := by rfl

/-- The tolerance of `F.withTolerance tol` equals `tol`. -/
@[simp, grind =]
theorem withTolerance_tolerance (F : InductiveFrame Ω Agent) (tol : Agent → ℕ) :
    (F.withTolerance tol).tolerance = tol := by rfl

/-- Operator $\mathbf{R}_i(W)$ (`example.tex:430`): worlds where agent $i$ has reason simpliciter
to believe $W$. -/
def reasonOp (F : InductiveFrame Ω Agent) (i : Agent) (W : Set Ω) : Set Ω :=
  {w : Ω | ∃ E ∈ (F.basis i).setsAt w, GivesReasonYes (F.basis i) (F.tolerance i) W E}

/-- Definitional equality for `InductiveFrame.reasonOp`. -/
theorem reasonOp_def (F : InductiveFrame Ω Agent) (i : Agent) (W : Set Ω) :
    F.reasonOp i W =
      {w : Ω | ∃ E ∈ (F.basis i).setsAt w, GivesReasonYes (F.basis i) (F.tolerance i) W E} := by
  rfl

/-- Membership characterization for `InductiveFrame.reasonOp`. -/
@[grind =]
theorem mem_reasonOp_iff (F : InductiveFrame Ω Agent) (i : Agent) (W : Set Ω) (w : Ω) :
    w ∈ F.reasonOp i W ↔
      ∃ E ∈ (F.basis i).setsAt w, GivesReasonYes (F.basis i) (F.tolerance i) W E := by
  rfl

/-- Operator $\mathbf{I}_{i@W}(P)$ (`example.tex:435`): worlds where $W$ indicates $P$ to $i$. -/
def indicatesOp (F : InductiveFrame Ω Agent) (i : Agent) (W P : Set Ω) : Set Ω :=
  {w : Ω | ∀ E ∈ (F.basis i).setsAt w,
    GivesReasonYes (F.basis i) (F.tolerance i) W E → W ∩ E ⊆ P}

/-- Definitional equality for `InductiveFrame.indicatesOp`. -/
theorem indicatesOp_def (F : InductiveFrame Ω Agent) (i : Agent) (W P : Set Ω) :
    F.indicatesOp i W P =
      {w : Ω | ∀ E ∈ (F.basis i).setsAt w,
        GivesReasonYes (F.basis i) (F.tolerance i) W E → W ∩ E ⊆ P} := by
  rfl

/-- Membership characterization for `InductiveFrame.indicatesOp`. -/
@[grind =]
theorem mem_indicatesOp_iff (F : InductiveFrame Ω Agent) (i : Agent) (W P : Set Ω) (w : Ω) :
    w ∈ F.indicatesOp i W P ↔
      ∀ E ∈ (F.basis i).setsAt w,
        GivesReasonYes (F.basis i) (F.tolerance i) W E → W ∩ E ⊆ P := by
  rfl

/-- Operator $\mathbf{B}_{i@W}(P)$ (`example.tex:435`): worlds where $i$ has $W$ as reason to
believe $P$. -/
def hasReasonOp (F : InductiveFrame Ω Agent) (i : Agent) (W P : Set Ω) : Set Ω :=
  F.reasonOp i W ∩ F.indicatesOp i W P

/-- Definitional equality for `InductiveFrame.hasReasonOp`. -/
theorem hasReasonOp_def (F : InductiveFrame Ω Agent) (i : Agent) (W P : Set Ω) :
    F.hasReasonOp i W P = F.reasonOp i W ∩ F.indicatesOp i W P := by rfl

/-- Membership characterization for `InductiveFrame.hasReasonOp`. -/
@[grind =]
theorem mem_hasReasonOp_iff (F : InductiveFrame Ω Agent) (i : Agent) (W P : Set Ω) (w : Ω) :
    w ∈ F.hasReasonOp i W P ↔ w ∈ F.reasonOp i W ∧ w ∈ F.indicatesOp i W P := by rfl

/-- Operator $\mathbf{S}_i(P)$ (`example.tex:440`): worlds where $i$ has some true reason to
believe $P$. -/
def someTrueReasonOp (F : InductiveFrame Ω Agent) (i : Agent) (P : Set Ω) : Set Ω :=
  {w : Ω | ∃ W : Set Ω, w ∈ W ∩ F.hasReasonOp i W P}

/-- Definitional equality for `InductiveFrame.someTrueReasonOp`. -/
theorem someTrueReasonOp_def (F : InductiveFrame Ω Agent) (i : Agent) (P : Set Ω) :
    F.someTrueReasonOp i P = {w : Ω | ∃ W : Set Ω, w ∈ W ∩ F.hasReasonOp i W P} := by rfl

/-- Membership characterization for `InductiveFrame.someTrueReasonOp`. -/
@[grind =]
theorem mem_someTrueReasonOp_iff (F : InductiveFrame Ω Agent) (i : Agent) (P : Set Ω) (w : Ω) :
    w ∈ F.someTrueReasonOp i P ↔ ∃ W : Set Ω, w ∈ W ∧ w ∈ F.hasReasonOp i W P := by rfl

/-- Single mutual-reason step $X \mapsto \bigcap_{i \in N} \mathbf{B}_{i@W}(X)$
(`example.tex:444`). -/
def everyoneHasReasonStep (F : InductiveFrame Ω Agent) (W X : Set Ω) : Set Ω :=
  ⋂ i : Agent, F.hasReasonOp i W X

/-- Definitional equality for `InductiveFrame.everyoneHasReasonStep`. -/
theorem everyoneHasReasonStep_def (F : InductiveFrame Ω Agent) (W X : Set Ω) :
    F.everyoneHasReasonStep W X = ⋂ i : Agent, F.hasReasonOp i W X := by rfl

/-- Membership characterization for `InductiveFrame.everyoneHasReasonStep`. -/
@[grind =]
theorem mem_everyoneHasReasonStep_iff (F : InductiveFrame Ω Agent) (W X : Set Ω) (w : Ω) :
    w ∈ F.everyoneHasReasonStep W X ↔ ∀ i : Agent, w ∈ F.hasReasonOp i W X := by
  simp [everyoneHasReasonStep]

/-- Operator $\mathbf{G}_W(P) = \bigcap_{k \in \mathbb{N}^+} \mathbf{E}_W^k(P)$
(`example.tex:444–445`), where $\mathbf{E}_W^k(P)$ iterates `everyoneHasReasonStep F W`
$k \ge 1$ times on $P$. -/
def generatesCIKOp (F : InductiveFrame Ω Agent) (W P : Set Ω) : Set Ω :=
  ⋂ k : ℕ, (F.everyoneHasReasonStep W)^[k + 1] P

/-- Definitional equality for `InductiveFrame.generatesCIKOp`. -/
theorem generatesCIKOp_def (F : InductiveFrame Ω Agent) (W P : Set Ω) :
    F.generatesCIKOp W P = ⋂ k : ℕ, (F.everyoneHasReasonStep W)^[k + 1] P := by rfl

/-- Membership characterization for `InductiveFrame.generatesCIKOp`. -/
@[grind =]
theorem mem_generatesCIKOp_iff (F : InductiveFrame Ω Agent) (W P : Set Ω) (w : Ω) :
    w ∈ F.generatesCIKOp W P ↔ ∀ k : ℕ, w ∈ (F.everyoneHasReasonStep W)^[k + 1] P := by
  simp [generatesCIKOp]

/-- Condition $k + 1$ of Lewis's hierarchy **L1** (`example.tex:163–170`): condition $1$
(`k = 0`) is $\bigcap_{i \in N} \mathbf{R}_i(W)$, condition $2$ (`k = 1`) is
$\bigcap_{i \in N} \mathbf{I}_{i@W}(P)$, and condition $k + 3$ is
$\bigcap_{i \in N} \mathbf{I}_{i@W}(\mathrm{cond}_1 \cap \mathrm{cond}_{k + 2})$. -/
def lewisL1Step (F : InductiveFrame Ω Agent) (W P : Set Ω) : ℕ → Set Ω
  | 0 => ⋂ i : Agent, F.reasonOp i W
  | 1 => ⋂ i : Agent, F.indicatesOp i W P
  | k + 2 => ⋂ i : Agent, F.indicatesOp i W (lewisL1Step F W P 0 ∩ lewisL1Step F W P (k + 1))

/-- Condition 1 of Lewis's hierarchy **L1**: everyone has reason simpliciter to believe $W$. -/
@[simp]
theorem lewisL1Step_zero (F : InductiveFrame Ω Agent) (W P : Set Ω) :
    F.lewisL1Step W P 0 = ⋂ i : Agent, F.reasonOp i W := by
  simp [lewisL1Step]

/-- Condition 2 of Lewis's hierarchy **L1**: $W$ indicates to everyone that $P$. -/
@[simp]
theorem lewisL1Step_one (F : InductiveFrame Ω Agent) (W P : Set Ω) :
    F.lewisL1Step W P 1 = ⋂ i : Agent, F.indicatesOp i W P := by
  simp [lewisL1Step]

/-- Condition $k + 3$ of Lewis's hierarchy **L1**: $W$ indicates to everyone that condition 1 and
condition $k + 2$ hold. -/
@[simp]
theorem lewisL1Step_add_two (F : InductiveFrame Ω Agent) (W P : Set Ω) (k : ℕ) :
    F.lewisL1Step W P (k + 2) =
      ⋂ i : Agent, F.indicatesOp i W (F.lewisL1Step W P 0 ∩ F.lewisL1Step W P (k + 1)) := by
  simp [lewisL1Step]

/-- Inductive correspondence between Lewis's hierarchy **L1** and **L2** (`example.tex:174–182`):
for every $k \in \mathbb{N}$, the conjunction of condition $1$ and condition $k + 2$ of **L1**
coincides with the $(k + 1)$-st iterate $\mathbf{E}_W^{k + 1}(P)$ in **L2**. -/
theorem lewisL1Step_zero_inter_succ (F : InductiveFrame Ω Agent) (W P : Set Ω) (k : ℕ) :
    F.lewisL1Step W P 0 ∩ F.lewisL1Step W P (k + 1) = (F.everyoneHasReasonStep W)^[k + 1] P := by
  induction k with
  | zero =>
    rw [lewisL1Step_zero, lewisL1Step_one, ← iInter_inter_distrib, Function.iterate_one]
    rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ← ih, lewisL1Step_add_two]
    nth_rw 1 [lewisL1Step_zero]
    rw [← iInter_inter_distrib]
    rfl

/-- Semantic equivalence of Lewis's hierarchies **L1** and **L2** (`example.tex:163–182`):
$\bigcap_{k \in \mathbb{N}} \mathrm{L1}_k(W, P) = \mathbf{G}_W(P)$. -/
theorem iInter_lewisL1Step_eq_generatesCIKOp (F : InductiveFrame Ω Agent) (W P : Set Ω) :
    (⋂ k : ℕ, F.lewisL1Step W P k) = F.generatesCIKOp W P := by
  ext w
  simp only [mem_iInter, mem_generatesCIKOp_iff]
  constructor
  · intro h k
    rw [← F.lewisL1Step_zero_inter_succ W P k]
    exact ⟨h 0, h (k + 1)⟩
  · intro h k
    cases k with
    | zero =>
      have h0 := h 0
      rw [← F.lewisL1Step_zero_inter_succ W P 0] at h0
      exact h0.1
    | succ m =>
      have hm := h m
      rw [← F.lewisL1Step_zero_inter_succ W P m] at hm
      exact hm.2

/-! ### Basic properties of $\mathbf{R}_i$, $\mathbf{I}_{i@W}$, $\mathbf{B}_{i@W}$, and
$\mathbf{G}_W$ -/

/-- $\mathbf{R}_i(\Omega) = \Omega$. -/
@[simp]
theorem reasonOp_univ (F : InductiveFrame Ω Agent) (i : Agent) :
    F.reasonOp i Set.univ = Set.univ := by
  ext w
  simp only [mem_reasonOp_iff, mem_univ, iff_true]
  obtain ⟨E, hE⟩ := (F.basis i).setsAt_nonempty w
  exact ⟨E, hE, givesReasonYes_univ (F.basis i) (F.tolerance i) E⟩

/-- $\mathbf{R}_i(W)$ is open in $\mathcal{T}_i$ (hence $1$-open). -/
theorem isOpen_reasonOp (F : InductiveFrame Ω Agent) (i : Agent) (W : Set Ω) :
    @IsOpen Ω (F.basis i).topology (F.reasonOp i W) := by
  rw [(F.basis i).isOpen_iff]
  intro w hw
  obtain ⟨E, hEw, hYes⟩ := (F.mem_reasonOp_iff i W w).mp hw
  refine ⟨E, hEw, fun w' hw' ↦ (F.mem_reasonOp_iff i W w').mpr ?_⟩
  exact ⟨E, ((F.basis i).mem_setsAt_iff w' E).mpr
    ⟨((F.basis i).mem_setsAt_iff w E).mp hEw |>.1, hw'⟩, hYes⟩

/-- Theorem 3.2 restated via $\mathbf{R}_i$ (`example.tex:431`): $W$ is $(n_i + 1)$-open in
$\mathcal{T}_i$ iff $W \subseteq \mathbf{R}_i(W)$. -/
theorem isDiffOpen_succ_iff_subset_reasonOp (F : InductiveFrame Ω Agent) (i : Agent) (W : Set Ω) :
    @Topology.IsDiffOpen Ω (F.basis i).topology (F.tolerance i + 1) W ↔
      W ⊆ F.reasonOp i W :=
  isDiffOpen_succ_iff_forall_givesReasonYes (F.basis i) (F.tolerance i) W

/-- Under zero tolerance, $\mathbf{R}_i(W) = \mathrm{int}_i(W)$. -/
theorem reasonOp_eq_interior_of_tolerance_zero (F : InductiveFrame Ω Agent) (i : Agent)
    (hi : F.tolerance i = 0) (W : Set Ω) :
    F.reasonOp i W = @interior Ω (F.basis i).topology W := by
  let _ := (F.basis i).topology
  ext w
  rw [mem_reasonOp_iff, mem_interior_iff_mem_nhds, (F.basis i).isTopologicalBasis.mem_nhds_iff]
  simp only [hi, givesReasonYes_zero_iff, InfoBasis.mem_setsAt_iff, and_assoc]

/-- Monotonicity of $\mathbf{I}_{i@W}$ in the second argument. -/
theorem indicatesOp_mono (F : InductiveFrame Ω Agent) (i : Agent) (W : Set Ω) :
    Monotone (F.indicatesOp i W) := by
  intro P₁ P₂ hP w hw E hE hYes
  exact (hw E hE hYes).trans hP

/-- $\mathbf{I}_{i@W}(W) = \Omega$. -/
@[simp]
theorem indicatesOp_self (F : InductiveFrame Ω Agent) (i : Agent) (W : Set Ω) :
    F.indicatesOp i W W = Set.univ := by
  ext w
  simp only [mem_indicatesOp_iff, mem_univ, iff_true]
  exact fun _ _ _ ↦ inter_subset_left

/-- $\mathbf{I}_{i@W}(\Omega) = \Omega$. -/
@[simp]
theorem indicatesOp_univ (F : InductiveFrame Ω Agent) (i : Agent) (W : Set Ω) :
    F.indicatesOp i W Set.univ = Set.univ := by
  ext w
  simp [mem_indicatesOp_iff]

/-- $\mathbf{I}_{i@W}$ commutes with arbitrary intersections. -/
theorem indicatesOp_iInter {J : Sort*} (F : InductiveFrame Ω Agent) (i : Agent) (W : Set Ω)
    (X : J → Set Ω) :
    F.indicatesOp i W (⋂ j, X j) = ⋂ j, F.indicatesOp i W (X j) := by
  ext w
  simp only [mem_indicatesOp_iff, mem_iInter, subset_iInter_iff]
  exact ⟨fun h j E hE hYes ↦ h E hE hYes j, fun h E hE hYes j ↦ h j E hE hYes⟩

/-- Monotonicity of $\mathbf{B}_{i@W}$ in the second argument. -/
theorem hasReasonOp_mono (F : InductiveFrame Ω Agent) (i : Agent) (W : Set Ω) :
    Monotone (F.hasReasonOp i W) :=
  fun _ _ hP ↦ inter_subset_inter_right _ (F.indicatesOp_mono i W hP)

/-- $\mathbf{B}_{i@W}(P) \subseteq \mathbf{R}_i(W)$. -/
theorem hasReasonOp_subset_reasonOp (F : InductiveFrame Ω Agent) (i : Agent) (W P : Set Ω) :
    F.hasReasonOp i W P ⊆ F.reasonOp i W :=
  inter_subset_left

/-- $\mathbf{B}_{i@W}(\Omega) = \mathbf{R}_i(W)$. -/
@[simp]
theorem hasReasonOp_univ (F : InductiveFrame Ω Agent) (i : Agent) (W : Set Ω) :
    F.hasReasonOp i W Set.univ = F.reasonOp i W := by
  rw [hasReasonOp_def, indicatesOp_univ, inter_univ]

/-- Monotonicity of `everyoneHasReasonStep F W`. -/
theorem everyoneHasReasonStep_mono (F : InductiveFrame Ω Agent) (W : Set Ω) :
    Monotone (F.everyoneHasReasonStep W) := by
  intro X₁ X₂ hX
  exact iInter_mono fun i ↦ F.hasReasonOp_mono i W hX

/-- Monotonicity of $\mathbf{G}_W$ in its argument. -/
theorem generatesCIKOp_mono (F : InductiveFrame Ω Agent) (W : Set Ω) :
    Monotone (F.generatesCIKOp W) := by
  intro P₁ P₂ hP
  refine iInter_mono fun k ↦ ?_
  exact (F.everyoneHasReasonStep_mono W).iterate (k + 1) hP

/-- Coinductive soundness for $\mathbf{G}_W$: if $Q \subseteq \bigcap_i \mathbf{B}_{i@W}(Q)$ and
$Q \subseteq \bigcap_i \mathbf{B}_{i@W}(P)$, then $Q \subseteq \mathbf{G}_W(P)$. -/
theorem subset_generatesCIKOp_of_subset (F : InductiveFrame Ω Agent) {W P Q : Set Ω}
    (hQ : Q ⊆ F.everyoneHasReasonStep W Q) (hP : Q ⊆ F.everyoneHasReasonStep W P) :
    Q ⊆ F.generatesCIKOp W P := by
  refine subset_iInter fun k ↦ ?_
  induction k with
  | zero => exact hP
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact hQ.trans (F.everyoneHasReasonStep_mono W ih)

/-! ### Lemma 4.0, Theorem 4.0, Lemma 4.1, Theorems 4.1–4.4, Lemmas 4.2–4.5 -/

/-- **Lemma 4.0** (`example.tex:452–456`): $\mathbf{S}_i$ is monotone. -/
theorem someTrueReasonOp_mono (F : InductiveFrame Ω Agent) (i : Agent) :
    Monotone (F.someTrueReasonOp i) := by
  intro P₁ P₂ hP w ⟨W, hwW, hwR, hwI⟩
  exact ⟨W, hwW, hwR, F.indicatesOp_mono i W hP hwI⟩

/-- The monotone operator $X \mapsto P \cap \bigcap_{i \in N} \mathbf{S}_i(X)$ on
$\mathcal{P}(\Omega)$ (`example.tex:449, 459`). -/
def cikStep (F : InductiveFrame Ω Agent) (P : Set Ω) : Set Ω →o Set Ω where
  toFun X := P ∩ ⋂ i : Agent, F.someTrueReasonOp i X
  monotone' _ _ hX :=
    inter_subset_inter_right P (iInter_mono fun i ↦ F.someTrueReasonOp_mono i hX)

/-- Definitional equality for `InductiveFrame.cikStep`. -/
theorem cikStep_def (F : InductiveFrame Ω Agent) (P : Set Ω) :
    (F.cikStep P : Set Ω → Set Ω) = fun X ↦ P ∩ ⋂ i : Agent, F.someTrueReasonOp i X := by
  rfl

/-- Evaluation of `InductiveFrame.cikStep`. -/
@[simp, grind =]
theorem cikStep_apply (F : InductiveFrame Ω Agent) (P X : Set Ω) :
    F.cikStep P X = P ∩ ⋂ i : Agent, F.someTrueReasonOp i X := by rfl

/-- The common inductive knowledge operator $\mathbf{C}(P)$ (`example.tex:449, 562–563`), defined
as the greatest fixed point of `F.cikStep P`. -/
def cikOp (F : InductiveFrame Ω Agent) (P : Set Ω) : Set Ω :=
  (F.cikStep P).gfp

/-- Definitional equality for `InductiveFrame.cikOp`. -/
theorem cikOp_def (F : InductiveFrame Ω Agent) (P : Set Ω) :
    F.cikOp P = (F.cikStep P).gfp := by rfl

/-- **Theorem 4.0** (`example.tex:459–463`): `F.cikOp P` is the greatest fixed point of
$X \mapsto P \cap \bigcap_{i \in N} \mathbf{S}_i(X)$. -/
theorem cikStep_isGreatest_gfp (F : InductiveFrame Ω Agent) (P : Set Ω) :
    IsGreatest (Function.fixedPoints (F.cikStep P)) (F.cikOp P) :=
  (F.cikStep P).isGreatest_gfp

/-- **Theorem 4.0** (prefixed-point form, `example.tex:459–463`): `F.cikOp P` is the greatest
prefixed point $\{X \mid X \subseteq P \cap \bigcap_{i \in N} \mathbf{S}_i(X)\}$. -/
theorem cikStep_isGreatest_gfp_le (F : InductiveFrame Ω Agent) (P : Set Ω) :
    IsGreatest {X : Set Ω | X ≤ F.cikStep P X} (F.cikOp P) :=
  (F.cikStep P).isGreatest_gfp_le

/-- Fixed-point equation $\mathbf{C}(P) = P \cap \bigcap_{i \in N} \mathbf{S}_i(\mathbf{C}(P))$. -/
theorem cikOp_eq_cikStep (F : InductiveFrame Ω Agent) (P : Set Ω) :
    F.cikOp P = P ∩ ⋂ i : Agent, F.someTrueReasonOp i (F.cikOp P) := by
  simpa only [cikOp_def, cikStep_apply] using (F.cikStep P).map_gfp.symm

/-- Coinductive soundness for $\mathbf{C}$: any set
$X \subseteq P \cap \bigcap_{i \in N} \mathbf{S}_i(X)$ is contained in $\mathbf{C}(P)$. -/
theorem le_cikOp (F : InductiveFrame Ω Agent) {P X : Set Ω}
    (hX : X ⊆ P ∩ ⋂ i : Agent, F.someTrueReasonOp i X) : X ⊆ F.cikOp P :=
  (F.cikStep P).le_gfp hX

/-- Monotonicity of $\mathbf{C}$. -/
theorem cikOp_mono (F : InductiveFrame Ω Agent) : Monotone F.cikOp := by
  intro P₁ P₂ hP
  refine (F.cikStep P₂).le_gfp ?_
  calc
    F.cikOp P₁ = P₁ ∩ ⋂ i : Agent, F.someTrueReasonOp i (F.cikOp P₁) := F.cikOp_eq_cikStep P₁
    _ ⊆ P₂ ∩ ⋂ i : Agent, F.someTrueReasonOp i (F.cikOp P₁) := inter_subset_inter_left _ hP

/-- **Lemma 4.1** (`example.tex:469–473`): if $n_i = 0$, then $\mathbf{S}_i(P) = \mathrm{int}_i(P)$
with respect to $\mathcal{T}_i$. -/
theorem someTrueReasonOp_eq_interior_of_tolerance_zero (F : InductiveFrame Ω Agent) (i : Agent)
    (hi : F.tolerance i = 0) (P : Set Ω) :
    F.someTrueReasonOp i P = @interior Ω (F.basis i).topology P := by
  let _ := (F.basis i).topology
  ext w
  rw [mem_someTrueReasonOp_iff, mem_interior_iff_mem_nhds,
    (F.basis i).isTopologicalBasis.mem_nhds_iff]
  constructor
  · rintro ⟨W, hwW, hwR, hwI⟩
    obtain ⟨Estar, hEstar, hYes⟩ := (F.mem_reasonOp_iff i W w).mp hwR
    have hEstar_sub_W : Estar ⊆ W := (givesReasonYes_zero_iff (F.basis i) W Estar).mp
      (hi ▸ hYes)
    have hWE_sub_P : W ∩ Estar ⊆ P := (F.mem_indicatesOp_iff i W P w).mp hwI Estar hEstar hYes
    have hEstar_parts := ((F.basis i).mem_setsAt_iff w Estar).mp hEstar
    exact ⟨Estar, hEstar_parts.1, hEstar_parts.2,
      (inter_eq_self_of_subset_right hEstar_sub_W).symm.subset.trans hWE_sub_P⟩
  · rintro ⟨W, hW, hwW, hWP⟩
    refine ⟨W, hwW, ?_, ?_⟩
    · refine (F.mem_reasonOp_iff i W w).mpr ⟨W, ((F.basis i).mem_setsAt_iff w W).mpr ⟨hW, hwW⟩,
        ?_⟩
      rw [hi, givesReasonYes_zero_iff]
    · refine (F.mem_indicatesOp_iff i W P w).mpr fun E _ _ ↦ inter_subset_left.trans hWP

/-- **Theorem 4.1** (`example.tex:486–490`): $\mathbf{S}_i(\Omega) = \Omega$. -/
@[simp]
theorem someTrueReasonOp_univ (F : InductiveFrame Ω Agent) (i : Agent) :
    F.someTrueReasonOp i Set.univ = Set.univ := by
  ext w
  simp only [mem_someTrueReasonOp_iff, mem_univ, iff_true]
  refine ⟨Set.univ, mem_univ w, ?_, ?_⟩
  · rw [reasonOp_univ]
    exact mem_univ w
  · rw [indicatesOp_univ]
    exact mem_univ w

/-- **Theorem 4.2** (`example.tex:493–497`): $\mathbf{S}_i$ is intensive
($\mathbf{S}_i(P) \subseteq P$). -/
theorem someTrueReasonOp_subset (F : InductiveFrame Ω Agent) (i : Agent) (P : Set Ω) :
    F.someTrueReasonOp i P ⊆ P := by
  rintro w ⟨W, hwW, hwR, hwI⟩
  obtain ⟨Estar, hEstar, hYes⟩ := (F.mem_reasonOp_iff i W w).mp hwR
  have hsub : W ∩ Estar ⊆ P := (F.mem_indicatesOp_iff i W P w).mp hwI Estar hEstar hYes
  exact hsub ⟨hwW, ((F.basis i).mem_setsAt_iff w Estar).mp hEstar |>.2⟩

/-- **Theorem 4.3** (`example.tex:500–504`): $\mathbf{S}_i$ is idempotent. -/
@[simp]
theorem someTrueReasonOp_idem (F : InductiveFrame Ω Agent) (i : Agent) (P : Set Ω) :
    F.someTrueReasonOp i (F.someTrueReasonOp i P) = F.someTrueReasonOp i P := by
  refine Subset.antisymm (F.someTrueReasonOp_subset i (F.someTrueReasonOp i P)) ?_
  rintro w ⟨W, hwW, hwR, hwI⟩
  obtain ⟨Estar, hEstar, hYes⟩ := (F.mem_reasonOp_iff i W w).mp hwR
  refine (F.mem_someTrueReasonOp_iff i (F.someTrueReasonOp i P) w).mpr
    ⟨W, hwW, hwR, (F.mem_indicatesOp_iff i W (F.someTrueReasonOp i P) w).mpr ?_⟩
  intro E' hE'w hYes' w' ⟨hw'W, hw'E'⟩
  have hWE'_sub_P : W ∩ E' ⊆ P := (F.mem_indicatesOp_iff i W P w).mp hwI E' hE'w hYes'
  have hE'_mem : E' ∈ (F.basis i).setsAt w' :=
    ((F.basis i).mem_setsAt_iff w' E').mpr
      ⟨((F.basis i).mem_setsAt_iff w E').mp hE'w |>.1, hw'E'⟩
  have hYes_inter : GivesReasonYes (F.basis i) (F.tolerance i) (W ∩ E') E' :=
    (givesReasonYes_inter_right (F.basis i) (F.tolerance i) W E').mpr hYes'
  refine (F.mem_someTrueReasonOp_iff i P w').mpr ⟨W ∩ E', ⟨hw'W, hw'E'⟩, ?_, ?_⟩
  · exact (F.mem_reasonOp_iff i (W ∩ E') w').mpr ⟨E', hE'_mem, hYes_inter⟩
  · exact (F.mem_indicatesOp_iff i (W ∩ E') P w').mpr fun E'' _ _ ↦
      inter_subset_left.trans hWE'_sub_P

/-- **Lemma 4.2** (`example.tex:510–514`): $\mathbf{S}_i(P)$ is the union of all
$(n_i + 1)$-open sets in $\mathcal{T}_i$ entailing $P$. -/
theorem someTrueReasonOp_eq_sUnion_isDiffOpen (F : InductiveFrame Ω Agent) (i : Agent)
    (P : Set Ω) :
    F.someTrueReasonOp i P =
      ⋃₀ {W : Set Ω | @Topology.IsDiffOpen Ω (F.basis i).topology (F.tolerance i + 1) W ∧
        W ⊆ P} := by
  let _ := (F.basis i).topology
  ext w
  rw [mem_sUnion, mem_someTrueReasonOp_iff]
  constructor
  · rintro ⟨W', hwW', hwR, hwI⟩
    obtain ⟨Estar, hEstar, hYes⟩ := (F.mem_reasonOp_iff i W' w).mp hwR
    have hEstar_parts := ((F.basis i).mem_setsAt_iff w Estar).mp hEstar
    have hopen : Topology.IsDiffOpen (F.tolerance i + 1) (W' ∩ Estar) :=
      givesReasonYes_isDiffOpen_inter (F.basis i) (F.tolerance i) hEstar_parts.1 hYes
    have hsub : W' ∩ Estar ⊆ P := (F.mem_indicatesOp_iff i W' P w).mp hwI Estar hEstar hYes
    exact ⟨W' ∩ Estar, ⟨hopen, hsub⟩, hwW', hEstar_parts.2⟩
  · rintro ⟨W, ⟨hW_open, hWP⟩, hwW⟩
    obtain ⟨Estar, hEstar, hYes⟩ :=
      (isDiffOpen_succ_iff_forall_givesReasonYes (F.basis i) (F.tolerance i) W).mp hW_open w hwW
    refine ⟨W, hwW, (F.mem_reasonOp_iff i W w).mpr ⟨Estar, hEstar, hYes⟩, ?_⟩
    exact (F.mem_indicatesOp_iff i W P w).mpr fun E _ _ ↦ inter_subset_left.trans hWP

/-- **Lemma 4.3** (`example.tex:517–521`): for $n > 0$, $P$ is a union of $(n + 1)$-open sets in
$\mathcal{T}_i$ iff $P$ is a union of $2$-open sets in $\mathcal{T}_i$. -/
theorem infoBasis_exists_sUnion_isDiffOpen_two_iff (F : InductiveFrame Ω Agent) (i : Agent)
    {n : ℕ} (hn : 0 < n) (P : Set Ω) :
    (∃ ℱ : Set (Set Ω),
      (∀ S ∈ ℱ, @Topology.IsDiffOpen Ω (F.basis i).topology (n + 1) S) ∧ P = ⋃₀ ℱ) ↔
    (∃ ℱ : Set (Set Ω),
      (∀ S ∈ ℱ, @Topology.IsDiffOpen Ω (F.basis i).topology 2 S) ∧ P = ⋃₀ ℱ) := by
  let _ := (F.basis i).topology
  exact (Topology.exists_sUnion_isDiffOpen_two_iff hn (P := P)).symm

/-- **Lemma 4.4** (`example.tex:524–528`): if $n_i > 0$, then $\mathbf{S}_i(P)$ is the union of
all $2$-open sets in $\mathcal{T}_i$ entailing $P$. -/
theorem someTrueReasonOp_eq_sUnion_isDiffOpen_two (F : InductiveFrame Ω Agent) (i : Agent)
    (hi : 0 < F.tolerance i) (P : Set Ω) :
    F.someTrueReasonOp i P =
      ⋃₀ {W : Set Ω | @Topology.IsDiffOpen Ω (F.basis i).topology 2 W ∧ W ⊆ P} := by
  let _ := (F.basis i).topology
  ext w
  rw [someTrueReasonOp_eq_sUnion_isDiffOpen, mem_sUnion, mem_sUnion]
  constructor
  · rintro ⟨W', ⟨hW'open, hW'P⟩, hwW'⟩
    obtain ⟨U, hU2, hW'eq⟩ := Topology.isDiffOpen_eq_biUnion_two hW'open
    rw [hW'eq, mem_iUnion₂] at hwW'
    rcases hwW' with ⟨k, hk, hwUk⟩
    have hUk_sub : U k ⊆ P := (subset_iUnion₂_of_subset k hk Subset.rfl).trans (hW'eq ▸ hW'P)
    exact ⟨U k, ⟨hU2 k, hUk_sub⟩, hwUk⟩
  · rintro ⟨W, ⟨hW2, hWP⟩, hwW⟩
    exact ⟨W, ⟨hW2.mono (Nat.succ_le_succ hi), hWP⟩, hwW⟩

/-- **Lemma 4.5** (`example.tex:533–539`): if $W_1$ and $W_2$ are $2$-open in $\mathcal{T}_i$,
then so is $W_1 \cap W_2$. -/
theorem infoBasis_isDiffOpen_two_inter (F : InductiveFrame Ω Agent) (i : Agent) {W₁ W₂ : Set Ω}
    (h₁ : @Topology.IsDiffOpen Ω (F.basis i).topology 2 W₁)
    (h₂ : @Topology.IsDiffOpen Ω (F.basis i).topology 2 W₂) :
    @Topology.IsDiffOpen Ω (F.basis i).topology 2 (W₁ ∩ W₂) := by
  let _ := (F.basis i).topology
  exact h₁.inter_two h₂

/-- **Theorem 4.4** (`example.tex:545–549`): $\mathbf{S}_i$ preserves binary intersections. -/
theorem someTrueReasonOp_inter (F : InductiveFrame Ω Agent) (i : Agent) (P₁ P₂ : Set Ω) :
    F.someTrueReasonOp i (P₁ ∩ P₂) = F.someTrueReasonOp i P₁ ∩ F.someTrueReasonOp i P₂ := by
  refine Subset.antisymm
    (subset_inter (F.someTrueReasonOp_mono i inter_subset_left)
      (F.someTrueReasonOp_mono i inter_subset_right)) ?_
  by_cases hi : F.tolerance i = 0
  · simp only [someTrueReasonOp_eq_interior_of_tolerance_zero F i hi]
    let _ := (F.basis i).topology
    exact (interior_inter (s := P₁) (t := P₂)).ge
  · have hpos : 0 < F.tolerance i := Nat.pos_of_ne_zero hi
    intro w ⟨hw₁, hw₂⟩
    rw [someTrueReasonOp_eq_sUnion_isDiffOpen_two F i hpos P₁, mem_sUnion] at hw₁
    rw [someTrueReasonOp_eq_sUnion_isDiffOpen_two F i hpos P₂, mem_sUnion] at hw₂
    rcases hw₁ with ⟨W₁, ⟨hW₁, hW₁P₁⟩, hwW₁⟩
    rcases hw₂ with ⟨W₂, ⟨hW₂, hW₂P₂⟩, hwW₂⟩
    rw [someTrueReasonOp_eq_sUnion_isDiffOpen_two F i hpos (P₁ ∩ P₂), mem_sUnion]
    exact ⟨W₁ ∩ W₂,
      ⟨F.infoBasis_isDiffOpen_two_inter i hW₁ hW₂, inter_subset_inter hW₁P₁ hW₂P₂⟩,
      ⟨hwW₁, hwW₂⟩⟩

/-! ### Induced topologies $\mathcal{T}_{\mathbf{S}_i}$ and Theorem 4.5 (`example.tex:552–564`) -/

/-- $\mathbf{S}_i$ satisfies Kuratowski's four interior axioms (Theorems 4.1–4.4). -/
theorem isKuratowskiInteriorOp_someTrueReasonOp (F : InductiveFrame Ω Agent) (i : Agent) :
    TopologicalSpace.IsKuratowskiInteriorOp (F.someTrueReasonOp i) :=
  TopologicalSpace.isKuratowskiInteriorOp_iff.mpr
    ⟨F.someTrueReasonOp_univ i, F.someTrueReasonOp_subset i, F.someTrueReasonOp_idem i,
      F.someTrueReasonOp_inter i⟩

/-- The topology $\mathcal{T}_{\mathbf{S}_i}$ induced by the Kuratowski interior operator
$\mathbf{S}_i$ (`example.tex:552`). -/
@[instance_reducible]
def agentTopology (F : InductiveFrame Ω Agent) (i : Agent) : TopologicalSpace Ω :=
  TopologicalSpace.kuratowskiInteriorTopology (F.someTrueReasonOp i)
    (F.isKuratowskiInteriorOp_someTrueReasonOp i)

/-- Definitional equality for `InductiveFrame.agentTopology`. -/
theorem agentTopology_def (F : InductiveFrame Ω Agent) (i : Agent) :
    F.agentTopology i =
      TopologicalSpace.kuratowskiInteriorTopology (F.someTrueReasonOp i)
        (F.isKuratowskiInteriorOp_someTrueReasonOp i) := by rfl

/-- Openness characterization in $\mathcal{T}_{\mathbf{S}_i}$. -/
theorem isOpen_agentTopology_iff (F : InductiveFrame Ω Agent) (i : Agent) (U : Set Ω) :
    @IsOpen Ω (F.agentTopology i) U ↔ F.someTrueReasonOp i U = U :=
  TopologicalSpace.isOpen_kuratowskiInteriorTopology_iff
    (F.isKuratowskiInteriorOp_someTrueReasonOp i) U

/-- Interior in $\mathcal{T}_{\mathbf{S}_i}$ coincides with $\mathbf{S}_i$. -/
theorem interior_agentTopology_eq (F : InductiveFrame Ω Agent) (i : Agent) (P : Set Ω) :
    @interior Ω (F.agentTopology i) P = F.someTrueReasonOp i P :=
  TopologicalSpace.interior_kuratowskiInteriorTopology_eq
    (F.isKuratowskiInteriorOp_someTrueReasonOp i) P

/-- When $n_i = 0$, $\mathcal{T}_{\mathbf{S}_i} = \mathcal{T}_i$ (`example.tex:552`). -/
theorem agentTopology_eq_of_tolerance_zero (F : InductiveFrame Ω Agent) (i : Agent)
    (hi : F.tolerance i = 0) : F.agentTopology i = (F.basis i).topology := by
  rw [TopologicalSpace.ext_iff]
  intro U
  rw [isOpen_agentTopology_iff, someTrueReasonOp_eq_interior_of_tolerance_zero F i hi]
  exact @interior_eq_iff_isOpen Ω (F.basis i).topology U

/-- When $n_i > 0$, $\mathcal{T}_{\mathbf{S}_i}$ is generated by the $2$-open sets of
$\mathcal{T}_i$ (`example.tex:552`). -/
theorem agentTopology_eq_generateFrom_isDiffOpen_two (F : InductiveFrame Ω Agent) (i : Agent)
    (hi : 0 < F.tolerance i) :
    F.agentTopology i =
      TopologicalSpace.generateFrom
        {W : Set Ω | @Topology.IsDiffOpen Ω (F.basis i).topology 2 W} := by
  let B : Set (Set Ω) := {W : Set Ω | @Topology.IsDiffOpen Ω (F.basis i).topology 2 W}
  have hbasis : @TopologicalSpace.IsTopologicalBasis Ω (F.agentTopology i) B := by
    let _ := F.agentTopology i
    refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · intro W hW
      rw [isOpen_agentTopology_iff]
      refine Subset.antisymm (F.someTrueReasonOp_subset i W) ?_
      rw [someTrueReasonOp_eq_sUnion_isDiffOpen_two F i hi W]
      exact subset_sUnion_of_mem ⟨hW, Subset.rfl⟩
    · intro w U hwU hU
      rw [isOpen_agentTopology_iff] at hU
      rw [← hU, someTrueReasonOp_eq_sUnion_isDiffOpen_two F i hi U, mem_sUnion] at hwU
      rcases hwU with ⟨W, ⟨hW2, hWU⟩, hwW⟩
      exact ⟨W, hW2, hwW, hWU⟩
  exact @TopologicalSpace.IsTopologicalBasis.eq_generateFrom Ω (F.agentTopology i) B hbasis

/-- For $n_i > 0$, $\mathcal{T}_{\mathbf{S}_i}$ is invariant under changing the positive
tolerance $n_i$ (`example.tex:552`). -/
theorem agentTopology_eq_of_pos_tolerance {F₁ F₂ : InductiveFrame Ω Agent} {i : Agent}
    (hb : F₁.basis i = F₂.basis i) (h₁ : 0 < F₁.tolerance i) (h₂ : 0 < F₂.tolerance i) :
    F₁.agentTopology i = F₂.agentTopology i := by
  rw [agentTopology_eq_generateFrom_isDiffOpen_two F₁ i h₁,
    agentTopology_eq_generateFrom_isDiffOpen_two F₂ i h₂, hb]

/-- For $n_i > 0$, $\mathbf{S}_i(P)$ is invariant under changing the positive tolerance $n_i$. -/
theorem someTrueReasonOp_eq_of_pos_tolerance {F₁ F₂ : InductiveFrame Ω Agent} {i : Agent}
    (hb : F₁.basis i = F₂.basis i) (h₁ : 0 < F₁.tolerance i) (h₂ : 0 < F₂.tolerance i)
    (P : Set Ω) :
    F₁.someTrueReasonOp i P = F₂.someTrueReasonOp i P := by
  rw [← interior_agentTopology_eq, ← interior_agentTopology_eq,
    agentTopology_eq_of_pos_tolerance hb h₁ h₂]

/-- The intersection topology $\bigcap_{i \in N} \mathcal{T}_{\mathbf{S}_i}$ (`example.tex:555`),
modeled in Mathlib's refinement lattice as `⨆ i : Agent, F.agentTopology i` (the coarsest topology
whose open sets are open in every $\mathcal{T}_{\mathbf{S}_i}$). -/
@[instance_reducible]
def cikTopology (F : InductiveFrame Ω Agent) : TopologicalSpace Ω :=
  ⨆ i : Agent, F.agentTopology i

/-- Definitional equality for `InductiveFrame.cikTopology`. -/
theorem cikTopology_def (F : InductiveFrame Ω Agent) :
    F.cikTopology = ⨆ i : Agent, F.agentTopology i := by rfl

/-- A set is open in $\bigcap_{i \in N} \mathcal{T}_{\mathbf{S}_i}$ iff it is open in each
$\mathcal{T}_{\mathbf{S}_i}$. -/
theorem isOpen_cikTopology_iff (F : InductiveFrame Ω Agent) (U : Set Ω) :
    @IsOpen Ω F.cikTopology U ↔ ∀ i : Agent, @IsOpen Ω (F.agentTopology i) U := by
  rw [cikTopology_def, isOpen_iSup_iff]

/-- **Theorem 4.5** (`example.tex:555–559`): the greatest fixed point $\mathbf{C}(P)$ of
$X \mapsto P \cap \bigcap_{i \in N} \mathbf{S}_i(X)$ equals the interior $\mathrm{int}_N(P)$
with respect to the intersection topology $\bigcap_{i \in N} \mathcal{T}_{\mathbf{S}_i}$. -/
theorem cikOp_eq_interior (F : InductiveFrame Ω Agent) (P : Set Ω) :
    F.cikOp P = @interior Ω F.cikTopology P := by
  let _ := F.cikTopology
  have hC_fix : F.cikOp P = P ∩ ⋂ i : Agent, F.someTrueReasonOp i (F.cikOp P) :=
    F.cikOp_eq_cikStep P
  have hC_sub_P : F.cikOp P ⊆ P := hC_fix.subset.trans inter_subset_left
  have hC_open : IsOpen (F.cikOp P) := by
    rw [isOpen_cikTopology_iff]
    intro i
    rw [isOpen_agentTopology_iff]
    exact Subset.antisymm (F.someTrueReasonOp_subset i (F.cikOp P))
      (hC_fix.subset.trans (inter_subset_right.trans (iInter_subset _ i)))
  refine Subset.antisymm (interior_maximal hC_sub_P hC_open) ((F.cikStep P).le_gfp ?_)
  refine subset_inter interior_subset (subset_iInter fun i ↦ ?_)
  have hi_open := (isOpen_cikTopology_iff F (interior P)).mp isOpen_interior i
  rw [isOpen_agentTopology_iff] at hi_open
  exact hi_open.symm.subset

/-- Tolerance invariance of $\mathbf{C}$ (`example.tex:564`): when all agents are truly
inductive ($n_i > 0$), both $\bigcap_{i \in N} \mathcal{T}_{\mathbf{S}_i}$ and $\mathbf{C}(P)$
are invariant under changing agents' positive switching tolerances. -/
theorem cikOp_eq_of_pos_tolerance {F₁ F₂ : InductiveFrame Ω Agent}
    (hb : F₁.basis = F₂.basis) (h₁ : ∀ i : Agent, 0 < F₁.tolerance i)
    (h₂ : ∀ i : Agent, 0 < F₂.tolerance i) (P : Set Ω) :
    F₁.cikOp P = F₂.cikOp P := by
  have htop : F₁.cikTopology = F₂.cikTopology := by
    rw [cikTopology_def, cikTopology_def]
    congr 1
    funext i
    exact agentTopology_eq_of_pos_tolerance (congrFun hb i) (h₁ i) (h₂ i)
  rw [cikOp_eq_interior, cikOp_eq_interior, htop]

end InductiveFrame

/-! ### Models, Satisfaction, and Validity (Section 5, `example.tex:611–625`) -/

/-- A semantic model $\mathcal{M} = (\mathcal{F}, v)$ equipping an inductive frame $\mathcal{F}$
with a valuation $v : \mathrm{PROP} \to \mathcal{P}(\Omega)$ (`example.tex:611`). -/
structure InductiveModel (PropVar : Type u) (Ω : Type w) (Agent : Type v) where
  /-- Underlying inductive frame $\mathcal{F}$. -/
  frame : InductiveFrame Ω Agent
  /-- Valuation of primitive propositions. -/
  val : PropVar → Set Ω

namespace InductiveModel

variable {PropVar : Type u} {Ω : Type w} {Agent : Type v}

/-- Extensionality for inductive models. -/
@[ext]
theorem ext {M₁ M₂ : InductiveModel PropVar Ω Agent}
    (hf : M₁.frame = M₂.frame) (hv : M₁.val = M₂.val) : M₁ = M₂ := by
  cases M₁
  cases M₂
  simp only [mk.injEq]
  exact ⟨hf, hv⟩

/-- Truth set $v(\varphi) \subseteq \Omega$ of a formula $\varphi$ in model $\mathcal{M}$
(`example.tex:612–625`). -/
def eval (M : InductiveModel PropVar Ω Agent) : Formula PropVar Agent → Set Ω
  | .var p => M.val p
  | .top => Set.univ
  | .bot => ∅
  | .neg φ => (eval M φ)ᶜ
  | .and φ₁ φ₂ => eval M φ₁ ∩ eval M φ₂
  | .or φ₁ φ₂ => eval M φ₁ ∪ eval M φ₂
  | .imp φ₁ φ₂ => (eval M φ₁)ᶜ ∪ eval M φ₂
  | .iff φ₁ φ₂ => ((eval M φ₁)ᶜ ∪ eval M φ₂) ∩ ((eval M φ₂)ᶜ ∪ eval M φ₁)
  | .reason i φ => M.frame.reasonOp i (eval M φ)
  | .indicates i φ₁ φ₂ => M.frame.indicatesOp i (eval M φ₁) (eval M φ₂)
  | .hasReason i φ₁ φ₂ => M.frame.hasReasonOp i (eval M φ₁) (eval M φ₂)
  | .someTrueReason i φ => M.frame.someTrueReasonOp i (eval M φ)
  | .generatesCIK φ₁ φ₂ => M.frame.generatesCIKOp (eval M φ₁) (eval M φ₂)
  | .commonIK φ => M.frame.cikOp (eval M φ)

/-- Evaluation of a propositional variable. -/
@[simp, grind =] theorem eval_var (M : InductiveModel PropVar Ω Agent) (p : PropVar) :
    M.eval (.var p) = M.val p := by rfl

/-- Evaluation of $\top$. -/
@[simp, grind =] theorem eval_top (M : InductiveModel PropVar Ω Agent) :
    M.eval .top = Set.univ := by rfl

/-- Evaluation of $\bot$. -/
@[simp, grind =] theorem eval_bot (M : InductiveModel PropVar Ω Agent) :
    M.eval .bot = ∅ := by rfl

/-- Evaluation of $\neg \varphi$. -/
@[simp, grind =] theorem eval_neg (M : InductiveModel PropVar Ω Agent)
    (φ : Formula PropVar Agent) : M.eval φ.neg = (M.eval φ)ᶜ := by rfl

/-- Evaluation of $\varphi_1 \land \varphi_2$. -/
@[simp, grind =] theorem eval_and (M : InductiveModel PropVar Ω Agent)
    (φ₁ φ₂ : Formula PropVar Agent) :
    M.eval (φ₁.and φ₂) = M.eval φ₁ ∩ M.eval φ₂ := by rfl

/-- Evaluation of $\varphi_1 \lor \varphi_2$. -/
@[simp, grind =] theorem eval_or (M : InductiveModel PropVar Ω Agent)
    (φ₁ φ₂ : Formula PropVar Agent) :
    M.eval (φ₁.or φ₂) = M.eval φ₁ ∪ M.eval φ₂ := by rfl

/-- Evaluation of $\varphi_1 \to \varphi_2$. -/
@[simp, grind =] theorem eval_imp (M : InductiveModel PropVar Ω Agent)
    (φ₁ φ₂ : Formula PropVar Agent) :
    M.eval (φ₁.imp φ₂) = (M.eval φ₁)ᶜ ∪ M.eval φ₂ := by rfl

/-- Evaluation of $\varphi_1 \leftrightarrow \varphi_2$. -/
@[simp, grind =] theorem eval_iff (M : InductiveModel PropVar Ω Agent)
    (φ₁ φ₂ : Formula PropVar Agent) :
    M.eval (φ₁.iff φ₂) =
      ((M.eval φ₁)ᶜ ∪ M.eval φ₂) ∩ ((M.eval φ₂)ᶜ ∪ M.eval φ₁) := by rfl

/-- Evaluation of $\mathbb{R}_i \varphi$. -/
@[simp, grind =] theorem eval_reason (M : InductiveModel PropVar Ω Agent) (i : Agent)
    (φ : Formula PropVar Agent) :
    M.eval (.reason i φ) = M.frame.reasonOp i (M.eval φ) := by rfl

/-- Evaluation of $\mathbb{I}_{i@\varphi_1} \varphi_2$. -/
@[simp, grind =] theorem eval_indicates (M : InductiveModel PropVar Ω Agent) (i : Agent)
    (φ₁ φ₂ : Formula PropVar Agent) :
    M.eval (.indicates i φ₁ φ₂) = M.frame.indicatesOp i (M.eval φ₁) (M.eval φ₂) := by rfl

/-- Evaluation of $\mathbb{B}_{i@\varphi_1} \varphi_2$. -/
@[simp, grind =] theorem eval_hasReason (M : InductiveModel PropVar Ω Agent) (i : Agent)
    (φ₁ φ₂ : Formula PropVar Agent) :
    M.eval (.hasReason i φ₁ φ₂) = M.frame.hasReasonOp i (M.eval φ₁) (M.eval φ₂) := by rfl

/-- Evaluation of $\mathbb{S}_i \varphi$. -/
@[simp, grind =] theorem eval_someTrueReason (M : InductiveModel PropVar Ω Agent) (i : Agent)
    (φ : Formula PropVar Agent) :
    M.eval (.someTrueReason i φ) = M.frame.someTrueReasonOp i (M.eval φ) := by rfl

/-- Evaluation of $\mathbb{G}_{\varphi_1} \varphi_2$. -/
@[simp, grind =] theorem eval_generatesCIK (M : InductiveModel PropVar Ω Agent)
    (φ₁ φ₂ : Formula PropVar Agent) :
    M.eval (.generatesCIK φ₁ φ₂) = M.frame.generatesCIKOp (M.eval φ₁) (M.eval φ₂) := by rfl

/-- Evaluation of $\mathbb{C}\varphi$. -/
@[simp, grind =] theorem eval_commonIK (M : InductiveModel PropVar Ω Agent)
    (φ : Formula PropVar Agent) :
    M.eval (.commonIK φ) = M.frame.cikOp (M.eval φ) := by rfl

/-- Membership in the evaluation of a conjunction list. -/
theorem mem_eval_conjList (M : InductiveModel PropVar Ω Agent) (l : List (Formula PropVar Agent))
    (w : Ω) : w ∈ M.eval (Formula.conjList l) ↔ ∀ φ ∈ l, w ∈ M.eval φ := by
  induction l with
  | nil => simp
  | cons φ tl ih => simp [ih]

/-- Membership in the evaluation of an agent-indexed conjunction. -/
theorem mem_eval_conjAgents (M : InductiveModel PropVar Ω Agent) (agents : List Agent)
    (f : Agent → Formula PropVar Agent) (w : Ω) :
    w ∈ M.eval (Formula.conjAgents agents f) ↔ ∀ i ∈ agents, w ∈ M.eval (f i) := by
  rw [Formula.conjAgents_apply, mem_eval_conjList]
  simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]

/-- Model satisfaction $(\mathcal{M}, w) \vDash \varphi$ (`example.tex:611–625`). -/
def Satisfies (M : InductiveModel PropVar Ω Agent) (w : Ω) (φ : Formula PropVar Agent) : Prop :=
  w ∈ M.eval φ

/-- Definitional equality for `InductiveModel.Satisfies`. -/
theorem satisfies_def (M : InductiveModel PropVar Ω Agent) (w : Ω) (φ : Formula PropVar Agent) :
    M.Satisfies w φ = (w ∈ M.eval φ) := by rfl

/-- Characterization of `InductiveModel.Satisfies`. -/
@[simp, grind =]
theorem satisfies_iff (M : InductiveModel PropVar Ω Agent) (w : Ω) (φ : Formula PropVar Agent) :
    M.Satisfies w φ ↔ w ∈ M.eval φ := by rfl

/-- World-wise satisfaction agrees with classical propositional evaluation of modal components. -/
theorem mem_eval_iff_propEval (M : InductiveModel PropVar Ω Agent) (w : Ω)
    (φ : Formula PropVar Agent) :
    w ∈ M.eval φ ↔ φ.propEval (fun ψ ↦ w ∈ M.eval ψ) := by
  induction φ with
  | var p => simp
  | top => simp
  | bot => simp
  | neg φ ih => simp [ih]
  | and φ₁ φ₂ ih₁ ih₂ => simp [ih₁, ih₂]
  | or φ₁ φ₂ ih₁ ih₂ => simp [ih₁, ih₂]
  | imp φ₁ φ₂ ih₁ ih₂ =>
    simp only [eval_imp, mem_union, mem_compl_iff, Formula.propEval_imp, ih₁, ih₂]
    exact imp_iff_not_or.symm
  | iff φ₁ φ₂ ih₁ ih₂ =>
    simp only [eval_iff, mem_inter_iff, mem_union, mem_compl_iff, Formula.propEval_iff, ih₁, ih₂]
    tauto
  | reason _ _ => simp
  | indicates _ _ _ => simp
  | hasReason _ _ _ => simp
  | someTrueReason _ _ => simp
  | generatesCIK _ _ => simp
  | commonIK _ => simp

end InductiveModel

section Validity

variable {PropVar : Type u} {Agent : Type v}

/-- A formula $\varphi$ is **valid in a frame** $\mathcal{F}$ if $(\mathcal{F}, v) \vDash \varphi$
at every world under every valuation $v : \mathrm{PROP} \to \mathcal{P}(\Omega)$. -/
def ValidInFrame {Ω : Type w} (F : InductiveFrame Ω Agent) (φ : Formula PropVar Agent) : Prop :=
  ∀ (v : PropVar → Set Ω) (w : Ω), (⟨F, v⟩ : InductiveModel PropVar Ω Agent).Satisfies w φ

/-- Definitional equality for `ValidInFrame`. -/
theorem validInFrame_def {Ω : Type w} (F : InductiveFrame Ω Agent) (φ : Formula PropVar Agent) :
    ValidInFrame F φ =
      (∀ (v : PropVar → Set Ω) (w : Ω),
        (⟨F, v⟩ : InductiveModel PropVar Ω Agent).Satisfies w φ) := by rfl

/-- Characterization of `ValidInFrame` via full truth sets. -/
theorem validInFrame_iff_eval_eq_univ {Ω : Type w} (F : InductiveFrame Ω Agent)
    (φ : Formula PropVar Agent) :
    ValidInFrame F φ ↔
      ∀ v : PropVar → Set Ω, ({frame := F, val := v} : InductiveModel PropVar Ω Agent).eval φ =
        Set.univ := by
  simp only [ValidInFrame, InductiveModel.satisfies_iff, eq_univ_iff_forall]

/-- Validity of $\varphi$ across all inductive frames with worlds in `Type w`. -/
def Valid (φ : Formula PropVar Agent) : Prop :=
  ∀ (Ω : Type w) (F : InductiveFrame Ω Agent), ValidInFrame F φ

/-- Definitional equality for `Valid`. -/
theorem valid_def (φ : Formula PropVar Agent) :
    Valid.{u, v, w} φ = ∀ (Ω : Type w) (F : InductiveFrame Ω Agent), ValidInFrame F φ := by rfl

/-- Validity of $\varphi$ across all deductive inductive frames ($n_i = 0$ for every agent $i$)
with worlds in `Type w`. -/
def ValidInDeductiveFrames (φ : Formula PropVar Agent) : Prop :=
  ∀ (Ω : Type w) (F : InductiveFrame Ω Agent), (∀ i : Agent, F.tolerance i = 0) →
    ValidInFrame F φ

/-- Definitional equality for `ValidInDeductiveFrames`. -/
theorem validInDeductiveFrames_def (φ : Formula PropVar Agent) :
    ValidInDeductiveFrames.{u, v, w} φ =
      (∀ (Ω : Type w) (F : InductiveFrame Ω Agent), (∀ i : Agent, F.tolerance i = 0) →
        ValidInFrame F φ) := by rfl

end Validity

end Papers.arxiv_2602_06927
