module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yılmaz Arslanoğlu, "A Structural Equivalence of Symmetric TSP to a Constrained Group Steiner Tree
Problem", arXiv:2602.05773 (v1), https://arxiv.org/abs/2602.05773v1. Original paper copyright (c)
2026 Yılmaz Arslanoğlu, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Papers.arxiv_2602_05773.Completeness
public import Papers.arxiv_2602_05773.Soundness

/-!
# Structural Equivalence of Symmetric TSP and Constrained Group Steiner Tree

This module formalizes Theorem 3 (Equivalence, `OPT_TSP = -OPT_cGSTP`) and the Section 4 discussion
on candidate triangle complex restrictions of `arXiv:2602.05773v1`, combining the combinatorial
boundary identity (Lemma 1), soundness (Lemma 2), and fan triangulation completeness to establish
the structural equivalence between the symmetric Traveling Salesman Problem (TSP) and the
Constrained Group Steiner Tree Problem (cGSTP) on the simplicial incidence graph.

## Main declarations

- `Papers.arxiv_2602_05773.hamiltonianCycles`, `Papers.arxiv_2602_05773.admissibleSelections`:
  the finite nonempty sets of Hamiltonian cycles on $V$ and admissible binary selections satisfying
  (C1)--(C5).
- `Papers.arxiv_2602_05773.image_boundaryEdges_admissibleSelections`,
  `Papers.arxiv_2602_05773.isHamiltonianCycle_iff_exists_isAdmissible_boundaryEdges`,
  `Papers.arxiv_2602_05773.image_neg_netWeight_admissibleSelections`: the exact surjection
  $S \mapsto \partial K$ from admissible cGSTP selections onto Hamiltonian cycles and equality of
  objective value sets.
- `Papers.arxiv_2602_05773.optTsp`, `Papers.arxiv_2602_05773.optCgstp`: the optimal symmetric
  TSP tour length $\mathrm{OPT}_{\mathrm{TSP}}$ and optimal cGSTP net weight
  $\mathrm{OPT}_{\mathrm{cGSTP}}$.
- `Papers.arxiv_2602_05773.optTsp_eq_neg_optCgstp`,
  `Papers.arxiv_2602_05773.optCgstp_eq_neg_optTsp`: equivalence of optima
  $\mathrm{OPT}_{\mathrm{TSP}} = -\mathrm{OPT}_{\mathrm{cGSTP}}$.
- `Papers.arxiv_2602_05773.isOptimalCgstp_iff_boundaryEdges_isOptimalTsp`: an admissible
  selection maximizes the cGSTP net weight if and only if its boundary $\partial K$ is a
  minimum-length TSP tour.
- `Papers.arxiv_2602_05773.Selection.IsRestrictedAdmissible`,
  `Papers.arxiv_2602_05773.restrictedAdmissibleSelections`,
  `Papers.arxiv_2602_05773.optRestrictedCgstp`,
  `Papers.arxiv_2602_05773.optTsp_le_neg_optRestrictedCgstp`,
  `Papers.arxiv_2602_05773.neg_optRestrictedCgstp_eq_optTsp_of_exists_optimal`: restricted
  candidate triangle complex formulation and preservation of exactness when an optimal tour admits
  a triangulation in the candidate complex.
- `Papers.arxiv_2602_05773.exists_fin3_admissible_witness`,
  `Papers.arxiv_2602_05773.exists_fin4_admissible_with_internalEdge`,
  `Papers.arxiv_2602_05773.exists_fin4_nonconstant_optimization_witness`: concrete
  intended-domain witnesses on `Fin 3` and `Fin 4` with strictly positive (including non-constant)
  edge lengths, nontrivial internal-edge cancellation, and strict suboptimality separation.

## Source correspondence

- Section 3, Theorem 3 (`note.tex`, lines 3268--3284):
  `optTsp`, `optCgstp`, `optTsp_le_neg_optCgstp`, `neg_optTsp_le_optCgstp`,
  `optTsp_eq_neg_optCgstp`, `optCgstp_eq_neg_optTsp`,
  `isOptimalCgstp_iff_boundaryEdges_isOptimalTsp`.
- Section 4, Discussion (`note.tex`, lines 3287--3293):
  `Selection.IsRestrictedAdmissible`, `restrictedAdmissibleSelections`, `optRestrictedCgstp`,
  `optTsp_le_neg_optRestrictedCgstp`, `neg_optRestrictedCgstp_eq_optTsp_of_exists_optimal`,
  `neg_optRestrictedCgstp_eq_optTsp_of_fanTriangles_subset`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_05773

/-! ### 1. Finite Nonempty Feasible Sets for Symmetric TSP and cGSTP -/

/-- The finite set of all Hamiltonian cycle edge sets $C \subseteq \binom{V}{2}$ on $V$. -/
noncomputable def hamiltonianCycles (V : Type*) [Fintype V] [DecidableEq V] :
    Finset (Finset (EdgeNode V)) := by
  classical
  exact Finset.univ.filter IsHamiltonianCycle

/-- The finite set of all admissible cGSTP selections $S$ on $V$ satisfying (C1)--(C5). -/
noncomputable def admissibleSelections (V : Type*) [Fintype V] [DecidableEq V] :
    Finset (Selection V) := by
  classical
  exact Finset.univ.filter Selection.IsAdmissible

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Membership in `hamiltonianCycles V` is equivalent to `IsHamiltonianCycle`. -/
@[simp, grind =]
theorem mem_hamiltonianCycles {C : Finset (EdgeNode V)} :
    C ∈ hamiltonianCycles V ↔ IsHamiltonianCycle C := by
  classical
  simp [hamiltonianCycles]

/-- Membership in `admissibleSelections V` is equivalent to `Selection.IsAdmissible`. -/
@[simp, grind =]
theorem mem_admissibleSelections {S : Selection V} :
    S ∈ admissibleSelections V ↔ S.IsAdmissible := by
  classical
  simp [admissibleSelections]

/-- Every Hamiltonian cycle $C$ on a vertex set $V$ with $|V| \ge 3$ has $|C| = |V|$ edges. -/
theorem IsHamiltonianCycle.card_eq {C : Finset (EdgeNode V)} (hn : 3 ≤ Fintype.card V)
    (hC : IsHamiltonianCycle C) :
    C.card = Fintype.card V := by
  rcases exists_isAdmissible_of_isHamiltonianCycle hn hC with ⟨S, hS, rfl, _⟩
  rcases (Selection.isAdmissible_def S).mp hS with ⟨h1, h2, h3, _, _⟩
  exact card_boundaryEdges_of_satisfiesC1_C2_C3 hn h1 h2 h3

/-- Every Hamiltonian cycle $C$ on a vertex set $V$ with $|V| \ge 3$ is nonempty. -/
theorem IsHamiltonianCycle.nonempty {C : Finset (EdgeNode V)} (hn : 3 ≤ Fintype.card V)
    (hC : IsHamiltonianCycle C) :
    C.Nonempty := by
  rw [← Finset.card_pos, hC.card_eq hn]
  omega

/-- For $|V| \ge 3$, the finite set `hamiltonianCycles V` of Hamiltonian cycles on $V$ is
nonempty. -/
theorem hamiltonianCycles_nonempty (hn : 3 ≤ Fintype.card V) :
    (hamiltonianCycles V).Nonempty := by
  let σ : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  refine ⟨cycleEdgesOfInj hn σ σ.injective, ?_⟩
  rw [mem_hamiltonianCycles, isHamiltonianCycle_iff_exists_equiv hn]
  exact ⟨σ, rfl⟩

/-- For $|V| \ge 3$, the finite set `admissibleSelections V` of admissible cGSTP selections on $V$
is nonempty. -/
theorem admissibleSelections_nonempty (hn : 3 ≤ Fintype.card V) :
    (admissibleSelections V).Nonempty := by
  let σ : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  exact ⟨fanSelection hn σ, mem_admissibleSelections.mpr (fanSelection_isAdmissible hn σ)⟩

/-! ### 2. Structural Surjection Between Admissible Selections and Hamiltonian Cycles -/

/-- For any admissible selection $S$, its net weight equals the negated tour length of its boundary
$\partial K$: $W(B') = -L(\partial K)$. -/
theorem netWeight_eq_neg_tourLength_boundaryEdges {S : Selection V} (hS : S.IsAdmissible)
    (L : EdgeNode V → ℝ) :
    S.netWeight L = -tourLength L S.boundaryEdges := by
  have h := neg_netWeight_eq_sum_boundaryEdges_of_isAdmissible L hS
  rw [tourLength_def, ← h, neg_neg]

/-- For any admissible selection $S$, its negated net weight equals the tour length of its boundary
$\partial K$: $-W(B') = L(\partial K)$. -/
theorem neg_netWeight_eq_tourLength_boundaryEdges {S : Selection V} (hS : S.IsAdmissible)
    (L : EdgeNode V → ℝ) :
    -S.netWeight L = tourLength L S.boundaryEdges := by
  rw [tourLength_def]
  exact neg_netWeight_eq_sum_boundaryEdges_of_isAdmissible L hS

/-- For $|V| \ge 3$, an edge set $C \subseteq \binom{V}{2}$ is a Hamiltonian cycle on $V$ if and
only if it is the boundary $\partial K = S.\mathrm{boundaryEdges}$ of some admissible selection $S$
satisfying (C1)--(C5). -/
theorem isHamiltonianCycle_iff_exists_isAdmissible_boundaryEdges (hn : 3 ≤ Fintype.card V)
    (C : Finset (EdgeNode V)) :
    IsHamiltonianCycle C ↔ ∃ S : Selection V, S.IsAdmissible ∧ S.boundaryEdges = C := by
  constructor
  · intro hC
    rcases exists_isAdmissible_of_isHamiltonianCycle hn hC with ⟨S, hS, hbd, _⟩
    exact ⟨S, hS, hbd⟩
  · rintro ⟨S, hS, rfl⟩
    exact isHamiltonianCycle_boundaryEdges_of_isAdmissible hn hS

/-- The boundary operator $S \mapsto \partial K$ maps `admissibleSelections V` surjectively onto
`hamiltonianCycles V`. -/
theorem image_boundaryEdges_admissibleSelections (hn : 3 ≤ Fintype.card V) :
    (admissibleSelections V).image Selection.boundaryEdges = hamiltonianCycles V := by
  ext C
  simp only [Finset.mem_image, mem_admissibleSelections, mem_hamiltonianCycles,
    isHamiltonianCycle_iff_exists_isAdmissible_boundaryEdges hn]

/-- The set of negated net weights $\{-W(B') : S \in \mathrm{admissibleSelections}\ V\}$ coincides
with the set of Hamiltonian tour lengths $\{L(C) : C \in \mathrm{hamiltonianCycles}\ V\}$. -/
theorem image_neg_netWeight_admissibleSelections (hn : 3 ≤ Fintype.card V)
    (L : EdgeNode V → ℝ) :
    (admissibleSelections V).image (fun S ↦ -S.netWeight L) =
      (hamiltonianCycles V).image (tourLength L) := by
  rw [← image_boundaryEdges_admissibleSelections hn, Finset.image_image]
  refine Finset.image_congr fun S hS ↦ ?_
  exact neg_netWeight_eq_tourLength_boundaryEdges (mem_admissibleSelections.mp hS) L

/-! ### 3. Equivalence of Optima ($\mathrm{OPT}_{\mathrm{TSP}} = -\mathrm{OPT}_{\mathrm{cGSTP}}$) -/

/-- The optimal symmetric TSP tour length
$\mathrm{OPT}_{\mathrm{TSP}}(L) = \min_{C \in \mathcal{H}(V)} L(C)$ over all Hamiltonian cycles $C$
on $V$. -/
noncomputable def optTsp (hn : 3 ≤ Fintype.card V) (L : EdgeNode V → ℝ) : ℝ :=
  (hamiltonianCycles V).inf' (hamiltonianCycles_nonempty hn) (tourLength L)

/-- Definitional equation for `optTsp`. -/
theorem optTsp_def (hn : 3 ≤ Fintype.card V) (L : EdgeNode V → ℝ) :
    optTsp hn L = (hamiltonianCycles V).inf' (hamiltonianCycles_nonempty hn) (tourLength L) := by
  rfl

/-- The optimal Constrained Group Steiner Tree net weight
$\mathrm{OPT}_{\mathrm{cGSTP}}(L) = \max_{S \in \mathcal{A}(V)} W(B')$ over all admissible
selections $S$ on $V$. -/
noncomputable def optCgstp (hn : 3 ≤ Fintype.card V) (L : EdgeNode V → ℝ) : ℝ :=
  (admissibleSelections V).sup' (admissibleSelections_nonempty hn) (fun S ↦ S.netWeight L)

/-- Definitional equation for `optCgstp`. -/
theorem optCgstp_def (hn : 3 ≤ Fintype.card V) (L : EdgeNode V → ℝ) :
    optCgstp hn L =
      (admissibleSelections V).sup' (admissibleSelections_nonempty hn) (fun S ↦ S.netWeight L) := by
  rfl

/-- Every Hamiltonian cycle $C$ on $V$ has tour length at least $\mathrm{OPT}_{\mathrm{TSP}}(L)$. -/
theorem optTsp_le_tourLength {C : Finset (EdgeNode V)} (hn : 3 ≤ Fintype.card V)
    (hC : IsHamiltonianCycle C) (L : EdgeNode V → ℝ) :
    optTsp hn L ≤ tourLength L C := by
  rw [optTsp_def]
  exact Finset.inf'_le (tourLength L) (mem_hamiltonianCycles.mpr hC)

/-- A real number $c$ is a lower bound for $\mathrm{OPT}_{\mathrm{TSP}}(L)$ if and only if
$c \le L(C)$ for every Hamiltonian cycle $C$. -/
theorem le_optTsp_iff (hn : 3 ≤ Fintype.card V) (L : EdgeNode V → ℝ) (c : ℝ) :
    c ≤ optTsp hn L ↔ ∀ C : Finset (EdgeNode V), IsHamiltonianCycle C → c ≤ tourLength L C := by
  simp [optTsp_def]

/-- There exists a Hamiltonian cycle $C$ on $V$ attaining the optimal tour length
$L(C) = \mathrm{OPT}_{\mathrm{TSP}}(L)$. -/
theorem exists_isHamiltonianCycle_tourLength_eq_optTsp (hn : 3 ≤ Fintype.card V)
    (L : EdgeNode V → ℝ) :
    ∃ C : Finset (EdgeNode V), IsHamiltonianCycle C ∧ tourLength L C = optTsp hn L := by
  rcases Finset.exists_mem_eq_inf' (hamiltonianCycles_nonempty hn) (tourLength L) with ⟨C, hC, h⟩
  exact ⟨C, mem_hamiltonianCycles.mp hC, h.symm⟩

/-- Every admissible cGSTP selection $S$ on $V$ has net weight at most
$\mathrm{OPT}_{\mathrm{cGSTP}}(L)$. -/
theorem netWeight_le_optCgstp {S : Selection V} (hn : 3 ≤ Fintype.card V)
    (hS : S.IsAdmissible) (L : EdgeNode V → ℝ) :
    S.netWeight L ≤ optCgstp hn L := by
  rw [optCgstp_def]
  exact Finset.le_sup' (fun S : Selection V ↦ S.netWeight L) (mem_admissibleSelections.mpr hS)

/-- A real number $c$ is an upper bound for $\mathrm{OPT}_{\mathrm{cGSTP}}(L)$ if and only if
$W(B') \le c$ for every admissible selection $S$. -/
theorem optCgstp_le_iff (hn : 3 ≤ Fintype.card V) (L : EdgeNode V → ℝ) (c : ℝ) :
    optCgstp hn L ≤ c ↔ ∀ S : Selection V, S.IsAdmissible → S.netWeight L ≤ c := by
  simp [optCgstp_def]

/-- There exists an admissible cGSTP selection $S$ on $V$ attaining the optimal net weight
$W(B') = \mathrm{OPT}_{\mathrm{cGSTP}}(L)$. -/
theorem exists_isAdmissible_netWeight_eq_optCgstp (hn : 3 ≤ Fintype.card V)
    (L : EdgeNode V → ℝ) :
    ∃ S : Selection V, S.IsAdmissible ∧ S.netWeight L = optCgstp hn L := by
  rcases Finset.exists_mem_eq_sup' (admissibleSelections_nonempty hn)
    (fun S : Selection V ↦ S.netWeight L) with ⟨S, hS, h⟩
  exact ⟨S, mem_admissibleSelections.mp hS, h.symm⟩

/-- Characterization of $\mathrm{OPT}_{\mathrm{TSP}}(L)$ as the infimum `sInf` of tour lengths over
the set of all Hamiltonian cycles on $V$. -/
theorem optTsp_eq_sInf (hn : 3 ≤ Fintype.card V) (L : EdgeNode V → ℝ) :
    optTsp hn L = sInf (tourLength L '' {C | IsHamiltonianCycle C}) := by
  rw [optTsp_def, Finset.inf'_eq_csInf_image]
  congr 2
  ext C
  simp

/-- Characterization of $\mathrm{OPT}_{\mathrm{cGSTP}}(L)$ as the supremum `sSup` of net weights
over the set of all admissible selections on $V$. -/
theorem optCgstp_eq_sSup (hn : 3 ≤ Fintype.card V) (L : EdgeNode V → ℝ) :
    optCgstp hn L = sSup ((fun S : Selection V ↦ S.netWeight L) '' {S | S.IsAdmissible}) := by
  rw [optCgstp_def, Finset.sup'_eq_csSup_image]
  congr 2
  ext S
  simp

/-- Soundness bound for individual admissible selections: for every admissible selection $S$,
$\mathrm{OPT}_{\mathrm{TSP}}(L) \le -W(B')$. -/
theorem optTsp_le_neg_netWeight {S : Selection V} (hn : 3 ≤ Fintype.card V)
    (hS : S.IsAdmissible) (L : EdgeNode V → ℝ) :
    optTsp hn L ≤ -S.netWeight L := by
  rw [neg_netWeight_eq_tourLength_boundaryEdges hS L]
  exact optTsp_le_tourLength hn (isHamiltonianCycle_boundaryEdges_of_isAdmissible hn hS) L

/-- Soundness inequality between optimal values:
$\mathrm{OPT}_{\mathrm{TSP}}(L) \le -\mathrm{OPT}_{\mathrm{cGSTP}}(L)$. -/
theorem optTsp_le_neg_optCgstp (hn : 3 ≤ Fintype.card V) (L : EdgeNode V → ℝ) :
    optTsp hn L ≤ -optCgstp hn L := by
  rcases exists_isAdmissible_netWeight_eq_optCgstp hn L with ⟨S, hS, hopt⟩
  rw [← hopt]
  exact optTsp_le_neg_netWeight hn hS L

/-- Completeness inequality between optimal values:
$-\mathrm{OPT}_{\mathrm{TSP}}(L) \le \mathrm{OPT}_{\mathrm{cGSTP}}(L)$. -/
theorem neg_optTsp_le_optCgstp (hn : 3 ≤ Fintype.card V) (L : EdgeNode V → ℝ) :
    -optTsp hn L ≤ optCgstp hn L := by
  rcases exists_isHamiltonianCycle_tourLength_eq_optTsp hn L with ⟨C, hC, hopt⟩
  rcases exists_isAdmissible_of_isHamiltonianCycle hn hC with ⟨S, hS, _, hnet⟩
  rw [← hopt, ← hnet L]
  exact netWeight_le_optCgstp hn hS L

/-- Equivalence of optimal values between symmetric TSP and the Constrained Group Steiner Tree
Problem (Section 3, Theorem 3):
$\mathrm{OPT}_{\mathrm{TSP}}(L) = -\mathrm{OPT}_{\mathrm{cGSTP}}(L)$. -/
theorem optTsp_eq_neg_optCgstp (hn : 3 ≤ Fintype.card V) (L : EdgeNode V → ℝ) :
    optTsp hn L = -optCgstp hn L := by
  have h1 := optTsp_le_neg_optCgstp hn L
  have h2 := neg_optTsp_le_optCgstp hn L
  linarith

/-- Equivalence of optimal values expressed for $\mathrm{OPT}_{\mathrm{cGSTP}}$:
$\mathrm{OPT}_{\mathrm{cGSTP}}(L) = -\mathrm{OPT}_{\mathrm{TSP}}(L)$. -/
theorem optCgstp_eq_neg_optTsp (hn : 3 ≤ Fintype.card V) (L : EdgeNode V → ℝ) :
    optCgstp hn L = -optTsp hn L := by
  rw [optTsp_eq_neg_optCgstp hn L, neg_neg]

/-- When all primal edge lengths are strictly positive ($L_e > 0$), the optimal TSP tour length is
strictly positive ($\mathrm{OPT}_{\mathrm{TSP}}(L) > 0$). -/
theorem optTsp_pos (hn : 3 ≤ Fintype.card V) {L : EdgeNode V → ℝ} (hL : ∀ e, 0 < L e) :
    0 < optTsp hn L := by
  rcases exists_isHamiltonianCycle_tourLength_eq_optTsp hn L with ⟨C, hC, hopt⟩
  rw [← hopt, tourLength_def]
  exact Finset.sum_pos (fun e _ ↦ hL e) (hC.nonempty hn)

/-- When all primal edge lengths are strictly positive ($L_e > 0$), the optimal cGSTP net weight is
strictly negative ($\mathrm{OPT}_{\mathrm{cGSTP}}(L) < 0$). -/
theorem optCgstp_neg (hn : 3 ≤ Fintype.card V) {L : EdgeNode V → ℝ} (hL : ∀ e, 0 < L e) :
    optCgstp hn L < 0 := by
  rw [optCgstp_eq_neg_optTsp hn L, neg_lt_zero]
  exact optTsp_pos hn hL

/-- Optimal solution correspondence: an admissible cGSTP selection $S$ attains the maximum net
weight $\mathrm{OPT}_{\mathrm{cGSTP}}(L)$ if and only if its boundary $\partial K$ is a Hamiltonian
cycle attaining the minimum TSP tour length $\mathrm{OPT}_{\mathrm{TSP}}(L)$. -/
theorem isOptimalCgstp_iff_boundaryEdges_isOptimalTsp {S : Selection V}
    (hn : 3 ≤ Fintype.card V) (hS : S.IsAdmissible) (L : EdgeNode V → ℝ) :
    S.netWeight L = optCgstp hn L ↔ tourLength L S.boundaryEdges = optTsp hn L := by
  rw [netWeight_eq_neg_tourLength_boundaryEdges hS L, optCgstp_eq_neg_optTsp hn L, neg_inj]

/-- Every optimal TSP tour $C$ is the boundary $\partial K = S.\mathrm{boundaryEdges}$ of an
optimal admissible cGSTP selection $S$. -/
theorem exists_isAdmissible_optimal_of_isOptimalTsp {C : Finset (EdgeNode V)}
    (hn : 3 ≤ Fintype.card V) (hC : IsHamiltonianCycle C) (L : EdgeNode V → ℝ)
    (hopt : tourLength L C = optTsp hn L) :
    ∃ S : Selection V,
      S.IsAdmissible ∧ S.boundaryEdges = C ∧ S.netWeight L = optCgstp hn L := by
  rcases exists_isAdmissible_of_isHamiltonianCycle hn hC with ⟨S, hS, hbd, _⟩
  refine ⟨S, hS, hbd, ?_⟩
  rw [isOptimalCgstp_iff_boundaryEdges_isOptimalTsp hn hS L, hbd, hopt]

/-- For uniform edge lengths $L_e = c$, every Hamiltonian cycle $C$ on $V$ has tour length
$|V| \cdot c$. -/
theorem IsHamiltonianCycle.tourLength_const {C : Finset (EdgeNode V)} (hn : 3 ≤ Fintype.card V)
    (hC : IsHamiltonianCycle C) (c : ℝ) :
    tourLength (fun _ ↦ c) C = (Fintype.card V : ℝ) * c := by
  rw [tourLength_def, Finset.sum_const, hC.card_eq hn, nsmul_eq_mul]

/-- For uniform edge lengths $L_e = c$, the optimal TSP tour length is $|V| \cdot c$. -/
@[simp]
theorem optTsp_const (hn : 3 ≤ Fintype.card V) (c : ℝ) :
    optTsp hn (fun _ ↦ c) = (Fintype.card V : ℝ) * c := by
  rcases exists_isHamiltonianCycle_tourLength_eq_optTsp hn (fun _ ↦ c) with ⟨C, hC, hopt⟩
  rw [← hopt, hC.tourLength_const hn c]

/-- For uniform edge lengths $L_e = c$, the optimal cGSTP net weight is $-|V| \cdot c$. -/
@[simp]
theorem optCgstp_const (hn : 3 ≤ Fintype.card V) (c : ℝ) :
    optCgstp hn (fun _ ↦ c) = -((Fintype.card V : ℝ) * c) := by
  rw [optCgstp_eq_neg_optTsp, optTsp_const]

/-! ### 4. Restricted Candidate Triangle Complex Formulation (Section 4 Discussion) -/

/-- A selection $S$ is admissible with respect to a candidate triangle subset
$\mathcal{T} \subseteq U$ if $S$ satisfies constraints (C1)--(C5) and all selected triangles of $S$
belong to $\mathcal{T}$ ($K \subseteq \mathcal{T}$). -/
def Selection.IsRestrictedAdmissible (𝒯 : Finset (TriangleNode V)) (S : Selection V) : Prop :=
  S.IsAdmissible ∧ S.selectedTriangles ⊆ 𝒯

/-- Definitional characterization of `Selection.IsRestrictedAdmissible`. -/
theorem Selection.isRestrictedAdmissible_def (𝒯 : Finset (TriangleNode V)) (S : Selection V) :
    S.IsRestrictedAdmissible 𝒯 ↔ S.IsAdmissible ∧ S.selectedTriangles ⊆ 𝒯 := by
  rfl

/-- When the candidate complex is the full triangle set `Finset.univ`, restricted admissibility
coincides with full admissibility. -/
@[simp, grind =]
theorem Selection.isRestrictedAdmissible_univ (S : Selection V) :
    S.IsRestrictedAdmissible Finset.univ ↔ S.IsAdmissible := by
  simp [Selection.isRestrictedAdmissible_def, Finset.subset_univ]

/-- The finite set of all $\mathcal{T}$-restricted admissible cGSTP selections. -/
noncomputable def restrictedAdmissibleSelections (𝒯 : Finset (TriangleNode V)) :
    Finset (Selection V) := by
  classical
  exact Finset.univ.filter (Selection.IsRestrictedAdmissible 𝒯)

/-- Membership in `restrictedAdmissibleSelections 𝒯` is equivalent to
`S.IsRestrictedAdmissible 𝒯`. -/
@[simp, grind =]
theorem mem_restrictedAdmissibleSelections {𝒯 : Finset (TriangleNode V)} {S : Selection V} :
    S ∈ restrictedAdmissibleSelections 𝒯 ↔ S.IsRestrictedAdmissible 𝒯 := by
  classical
  simp [restrictedAdmissibleSelections]

/-- Restricting to the full triangle complex `Finset.univ` recovers `admissibleSelections V`. -/
@[simp]
theorem restrictedAdmissibleSelections_univ :
    restrictedAdmissibleSelections (Finset.univ : Finset (TriangleNode V)) =
      admissibleSelections V := by
  ext S
  simp

/-- Every $\mathcal{T}$-restricted admissible selection belongs to `admissibleSelections V`. -/
theorem restrictedAdmissibleSelections_subset (𝒯 : Finset (TriangleNode V)) :
    restrictedAdmissibleSelections 𝒯 ⊆ admissibleSelections V := by
  intro S hS
  rw [mem_restrictedAdmissibleSelections, Selection.isRestrictedAdmissible_def] at hS
  exact mem_admissibleSelections.mpr hS.1

/-- The optimal cGSTP net weight $\mathrm{OPT}_{\mathrm{cGSTP}}(\mathcal{T}, L)$ when the search
space is restricted to a prescribed candidate triangle complex $\mathcal{T} \subseteq U$. -/
noncomputable def optRestrictedCgstp (𝒯 : Finset (TriangleNode V))
    (h𝒯 : (restrictedAdmissibleSelections 𝒯).Nonempty) (L : EdgeNode V → ℝ) : ℝ :=
  (restrictedAdmissibleSelections 𝒯).sup' h𝒯 (fun S ↦ S.netWeight L)

/-- Definitional equation for `optRestrictedCgstp`. -/
theorem optRestrictedCgstp_def (𝒯 : Finset (TriangleNode V))
    (h𝒯 : (restrictedAdmissibleSelections 𝒯).Nonempty) (L : EdgeNode V → ℝ) :
    optRestrictedCgstp 𝒯 h𝒯 L =
      (restrictedAdmissibleSelections 𝒯).sup' h𝒯 (fun S ↦ S.netWeight L) := by
  rfl

/-- Restricting the candidate triangle complex to $\mathcal{T} \subseteq U$ yields a net weight at
most the unrestricted optimum:
$\mathrm{OPT}_{\mathrm{cGSTP}}(\mathcal{T}, L) \le \mathrm{OPT}_{\mathrm{cGSTP}}(L)$. -/
theorem optRestrictedCgstp_le_optCgstp (hn : 3 ≤ Fintype.card V) (𝒯 : Finset (TriangleNode V))
    (h𝒯 : (restrictedAdmissibleSelections 𝒯).Nonempty) (L : EdgeNode V → ℝ) :
    optRestrictedCgstp 𝒯 h𝒯 L ≤ optCgstp hn L := by
  rw [optRestrictedCgstp_def, Finset.sup'_le_iff]
  intro S hS
  have hS' := (Selection.isRestrictedAdmissible_def 𝒯 S).mp
    (mem_restrictedAdmissibleSelections.mp hS)
  exact netWeight_le_optCgstp hn hS'.1 L

/-- Heuristic primal bound under candidate triangle restriction: for any candidate triangle complex
$\mathcal{T} \subseteq U$ admitting a feasible selection, the negated restricted optimum
upper-bounds the optimal TSP tour length:
$\mathrm{OPT}_{\mathrm{TSP}}(L) \le -\mathrm{OPT}_{\mathrm{cGSTP}}(\mathcal{T}, L)$. -/
theorem optTsp_le_neg_optRestrictedCgstp (hn : 3 ≤ Fintype.card V) (𝒯 : Finset (TriangleNode V))
    (h𝒯 : (restrictedAdmissibleSelections 𝒯).Nonempty) (L : EdgeNode V → ℝ) :
    optTsp hn L ≤ -optRestrictedCgstp 𝒯 h𝒯 L := by
  rw [optTsp_eq_neg_optCgstp hn L, neg_le_neg_iff]
  exact optRestrictedCgstp_le_optCgstp hn 𝒯 h𝒯 L

/-- Exactness preservation under candidate triangle restriction: if some $\mathcal{T}$-restricted
admissible selection has a boundary tour of optimal TSP length $\mathrm{OPT}_{\mathrm{TSP}}(L)$,
then $-\mathrm{OPT}_{\mathrm{cGSTP}}(\mathcal{T}, L) = \mathrm{OPT}_{\mathrm{TSP}}(L)$. -/
theorem neg_optRestrictedCgstp_eq_optTsp_of_exists_optimal (hn : 3 ≤ Fintype.card V)
    (𝒯 : Finset (TriangleNode V)) (h𝒯 : (restrictedAdmissibleSelections 𝒯).Nonempty)
    (L : EdgeNode V → ℝ)
    (hex : ∃ S : Selection V,
      S.IsRestrictedAdmissible 𝒯 ∧ tourLength L S.boundaryEdges = optTsp hn L) :
    -optRestrictedCgstp 𝒯 h𝒯 L = optTsp hn L := by
  rcases hex with ⟨S, hS, hopt⟩
  have hS' := (Selection.isRestrictedAdmissible_def 𝒯 S).mp hS
  have hle : optTsp hn L ≤ -optRestrictedCgstp 𝒯 h𝒯 L :=
    optTsp_le_neg_optRestrictedCgstp hn 𝒯 h𝒯 L
  have hge : -optTsp hn L ≤ optRestrictedCgstp 𝒯 h𝒯 L := by
    rw [optRestrictedCgstp_def, ← hopt, ← netWeight_eq_neg_tourLength_boundaryEdges hS'.1 L]
    exact Finset.le_sup' (fun S : Selection V ↦ S.netWeight L)
      (mem_restrictedAdmissibleSelections.mpr hS)
  linarith

/-- If an ordering $\sigma : \mathrm{Fin}\ |V| \simeq V$ of an optimal TSP tour has its fan
triangles `fanTriangles hn σ` contained in the candidate complex $\mathcal{T}$, then
`restrictedAdmissibleSelections 𝒯` is nonempty and the $\mathcal{T}$-restricted cGSTP formulation is
exact: $-\mathrm{OPT}_{\mathrm{cGSTP}}(\mathcal{T}, L) = \mathrm{OPT}_{\mathrm{TSP}}(L)$. -/
theorem neg_optRestrictedCgstp_eq_optTsp_of_fanTriangles_subset (hn : 3 ≤ Fintype.card V)
    (𝒯 : Finset (TriangleNode V)) (L : EdgeNode V → ℝ) (σ : Fin (Fintype.card V) ≃ V)
    (hsub : fanTriangles hn σ ⊆ 𝒯)
    (hopt : tourLength L (cycleEdgesOfInj hn σ σ.injective) = optTsp hn L) :
    ∃ h𝒯 : (restrictedAdmissibleSelections 𝒯).Nonempty,
      -optRestrictedCgstp 𝒯 h𝒯 L = optTsp hn L := by
  have hres : (fanSelection hn σ).IsRestrictedAdmissible 𝒯 := by
    rw [Selection.isRestrictedAdmissible_def]
    refine ⟨fanSelection_isAdmissible hn σ, ?_⟩
    rwa [fanSelection_selectedTriangles]
  have h𝒯 : (restrictedAdmissibleSelections 𝒯).Nonempty :=
    ⟨fanSelection hn σ, mem_restrictedAdmissibleSelections.mpr hres⟩
  refine ⟨h𝒯, neg_optRestrictedCgstp_eq_optTsp_of_exists_optimal hn 𝒯 h𝒯 L ?_⟩
  refine ⟨fanSelection hn σ, hres, ?_⟩
  rwa [fanSelection_boundaryEdges]

/-! ### 5. Concrete Intended-Domain Non-Vacuity Witnesses (`Fin 3` and `Fin 4`) -/

private theorem three_le_card_fin3 : 3 ≤ Fintype.card (Fin 3) := by
  decide

private theorem three_le_card_fin4 : 3 ≤ Fintype.card (Fin 4) := by
  decide

/-- Concrete intended-domain witness on `V = Fin 3` ($n = 3$) with strictly positive edge lengths:
exhibits an admissible selection $S$ with $1$ triangle, $3$ selected edges, $3$ boundary edges, $0$
internal edges, Hamiltonian boundary cycle, and $\mathrm{OPT}_{\mathrm{TSP}}(L) =
-\mathrm{OPT}_{\mathrm{cGSTP}}(L) = 3$. -/
theorem exists_fin3_admissible_witness :
    ∃ (S : Selection (Fin 3)) (L : EdgeNode (Fin 3) → ℝ),
      (∀ e, 0 < L e) ∧
      S.IsAdmissible ∧
      S.selectedTriangles.card = 1 ∧
      S.selectedEdges.card = 3 ∧
      S.boundaryEdges.card = 3 ∧
      S.internalEdges.card = 0 ∧
      IsHamiltonianCycle S.boundaryEdges ∧
      -S.netWeight L = tourLength L S.boundaryEdges ∧
      optTsp (by decide : 3 ≤ Fintype.card (Fin 3)) L = 3 ∧
      optCgstp (by decide : 3 ≤ Fintype.card (Fin 3)) L = -3 ∧
      optTsp (by decide : 3 ≤ Fintype.card (Fin 3)) L =
        -optCgstp (by decide : 3 ≤ Fintype.card (Fin 3)) L := by
  let hn := three_le_card_fin3
  let σ : Fin (Fintype.card (Fin 3)) ≃ Fin 3 := (Fintype.equivFin (Fin 3)).symm
  let S := fanSelection hn σ
  let L : EdgeNode (Fin 3) → ℝ := fun _ ↦ 1
  have hS : S.IsAdmissible := fanSelection_isAdmissible hn σ
  rcases (Selection.isAdmissible_def S).mp hS with ⟨h1, h2, h3, _, _⟩
  have hC : IsHamiltonianCycle S.boundaryEdges :=
    isHamiltonianCycle_boundaryEdges_of_isAdmissible hn hS
  refine ⟨S, L, fun _ ↦ zero_lt_one, hS, ?_, ?_, ?_, ?_, hC,
    neg_netWeight_eq_tourLength_boundaryEdges hS L, ?_, ?_,
    optTsp_eq_neg_optCgstp hn L⟩
  · rw [card_selectedTriangles_of_satisfiesC3 h3]; decide
  · rw [card_selectedEdges_of_satisfiesC3 h3]; decide
  · rw [card_boundaryEdges_of_satisfiesC1_C2_C3 hn h1 h2 h3]; decide
  · rw [card_internalEdges_of_satisfiesC1_C2_C3 hn h1 h2 h3]; decide
  · rw [optTsp_const hn 1, Fintype.card_fin]; norm_num
  · rw [optCgstp_const hn 1, Fintype.card_fin]; norm_num

/-- Concrete non-degenerate intended-domain witness on `V = Fin 4` ($n = 4$) with strictly positive
edge lengths: exhibits an admissible selection $S$ with $n - 2 = 2$ selected triangles, $2n - 3 = 5$
selected edges, $n = 4$ boundary edges, and $n - 3 = 1$ internal edge (witnessing internal edge
cancellation), whose boundary is a 4-city Hamiltonian cycle and for which
$\mathrm{OPT}_{\mathrm{TSP}}(L) = -\mathrm{OPT}_{\mathrm{cGSTP}}(L) = 4$. -/
theorem exists_fin4_admissible_with_internalEdge :
    ∃ (S : Selection (Fin 4)) (L : EdgeNode (Fin 4) → ℝ),
      (∀ e, 0 < L e) ∧
      S.IsAdmissible ∧
      S.selectedTriangles.card = 2 ∧
      S.selectedEdges.card = 5 ∧
      S.boundaryEdges.card = 4 ∧
      S.internalEdges.card = 1 ∧
      S.internalEdges.Nonempty ∧
      IsHamiltonianCycle S.boundaryEdges ∧
      -S.netWeight L = tourLength L S.boundaryEdges ∧
      optTsp (by decide : 3 ≤ Fintype.card (Fin 4)) L = 4 ∧
      optCgstp (by decide : 3 ≤ Fintype.card (Fin 4)) L = -4 ∧
      optTsp (by decide : 3 ≤ Fintype.card (Fin 4)) L =
        -optCgstp (by decide : 3 ≤ Fintype.card (Fin 4)) L := by
  let hn := three_le_card_fin4
  let σ : Fin (Fintype.card (Fin 4)) ≃ Fin 4 := (Fintype.equivFin (Fin 4)).symm
  let S := fanSelection hn σ
  let L : EdgeNode (Fin 4) → ℝ := fun _ ↦ 1
  have hS : S.IsAdmissible := fanSelection_isAdmissible hn σ
  rcases (Selection.isAdmissible_def S).mp hS with ⟨h1, h2, h3, _, _⟩
  have hC : IsHamiltonianCycle S.boundaryEdges :=
    isHamiltonianCycle_boundaryEdges_of_isAdmissible hn hS
  have hint_card : S.internalEdges.card = 1 := by
    rw [card_internalEdges_of_satisfiesC1_C2_C3 hn h1 h2 h3]; decide
  refine ⟨S, L, fun _ ↦ zero_lt_one, hS, ?_, ?_, ?_, hint_card,
    Finset.card_pos.mp (by omega), hC,
    neg_netWeight_eq_tourLength_boundaryEdges hS L, ?_, ?_,
    optTsp_eq_neg_optCgstp hn L⟩
  · rw [card_selectedTriangles_of_satisfiesC3 h3]; decide
  · rw [card_selectedEdges_of_satisfiesC3 h3]; decide
  · rw [card_boundaryEdges_of_satisfiesC1_C2_C3 hn h1 h2 h3]; decide
  · rw [optTsp_const hn 1, Fintype.card_fin]; norm_num
  · rw [optCgstp_const hn 1, Fintype.card_fin]; norm_num

/-- Non-constant optimization witness on `V = Fin 4` ($n = 4$): perimeter edges have length $1$ and
both diagonals $\{0, 2\}$ and $\{1, 3\}$ have length $10$. Exhibits an optimal admissible selection
$S_{\mathrm{opt}}$ whose single internal edge is the heavy diagonal $\{0, 2\}$ of length $10$
(cancelling completely in $W(B') = -4$), whose simplicial complex is a combinatorial 2-ball with
realization homeomorphic to the closed Euclidean 2-disk and Euler characteristic $1$, together with
a strictly suboptimal admissible selection $S_{\mathrm{sub}}$ having strictly larger tour length
and strictly smaller net weight ($W(B'_{\mathrm{sub}}) < W(B'_{\mathrm{opt}}) =
\mathrm{OPT}_{\mathrm{cGSTP}} = -4 = -\mathrm{OPT}_{\mathrm{TSP}}$). -/
theorem exists_fin4_nonconstant_optimization_witness :
    ∃ (L : EdgeNode (Fin 4) → ℝ) (Sopt Ssub : Selection (Fin 4)) (d : EdgeNode (Fin 4)),
      (∀ e, 0 < L e) ∧
      Sopt.IsAdmissible ∧
      Ssub.IsAdmissible ∧
      d ∈ Sopt.internalEdges ∧
      L d = 10 ∧
      Sopt.netWeight L = -4 ∧
      optTsp (by decide : 3 ≤ Fintype.card (Fin 4)) L = 4 ∧
      optCgstp (by decide : 3 ≤ Fintype.card (Fin 4)) L = -4 ∧
      Ssub.netWeight L < Sopt.netWeight L ∧
      optTsp (by decide : 3 ≤ Fintype.card (Fin 4)) L < tourLength L Ssub.boundaryEdges ∧
      Nonempty (Sopt.boundaryGraph ≃g SimpleGraph.cycleGraph 4) ∧
      ∃ hcov : ∀ v : Fin 4, ∃ t ∈ Sopt.selectedTriangles, v ∈ t.1,
        PreAbstractSimplicialComplex.IsCombinatorialBall
          (Sopt.toSimplicialComplex hcov).toPreAbstractSimplicialComplex 2 ∧
        Nonempty ((Sopt.toSimplicialComplex hcov).Realization ≃ₜ
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  let hn := three_le_card_fin4
  let d₁ : EdgeNode (Fin 4) := mkEdgeNode 0 2 (by decide)
  let d₂ : EdgeNode (Fin 4) := mkEdgeNode 1 3 (by decide)
  let L : EdgeNode (Fin 4) → ℝ := fun e ↦ if e = d₁ ∨ e = d₂ then 10 else 1
  let σopt : Fin (Fintype.card (Fin 4)) ≃ Fin 4 := finCongr (Fintype.card_fin 4)
  let σsub : Fin (Fintype.card (Fin 4)) ≃ Fin 4 := σopt.trans (Equiv.swap (1 : Fin 4) 2)
  let Sopt := fanSelection hn σopt
  let Ssub := fanSelection hn σsub
  have hSopt : Sopt.IsAdmissible := fanSelection_isAdmissible hn σopt
  have hSsub : Ssub.IsAdmissible := fanSelection_isAdmissible hn σsub
  have hσopt_val : ∀ i : Fin (Fintype.card (Fin 4)), (σopt i).1 = i.1 := fun _ ↦ rfl
  have hL_ge_one : ∀ e : EdgeNode (Fin 4), 1 ≤ L e := by
    intro e
    dsimp only [L]
    split_ifs <;> norm_num
  have hL_pos : ∀ e : EdgeNode (Fin 4), 0 < L e := fun e ↦ lt_of_lt_of_le zero_lt_one (hL_ge_one e)
  have hd₁_val : L d₁ = 10 := by
    simp [L]
  have hSopt_bd_len : ∀ e ∈ Sopt.boundaryEdges, L e = 1 := by
    intro e he
    rw [fanSelection_boundaryEdges, cycleEdgesOfInj_def] at he
    rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
    dsimp only [L]
    have hcard4 : Fintype.card (Fin 4) = 4 := Fintype.card_fin 4
    have hi : i.1 < 4 := by have := i.2; omega
    have hstep_val : (σopt (cycleStep hn i)).1 = (i.1 + 1) % 4 := by
      rw [hσopt_val, cycleStep_val]
      exact congrArg ((i.1 + 1) % ·) hcard4
    have hnot :
        ¬(mkEdgeNode (σopt i) (σopt (cycleStep hn i))
            (σopt.injective.ne (cycleStep_ne_self hn i).symm) = d₁ ∨
          mkEdgeNode (σopt i) (σopt (cycleStep hn i))
            (σopt.injective.ne (cycleStep_ne_self hn i).symm) = d₂) := by
      rintro (h | h)
      · have hval := congrArg Subtype.val h
        simp only [mkEdgeNode_val, d₁] at hval
        have h0 : (0 : Fin 4) ∈ ({σopt i, σopt (cycleStep hn i)} : Finset (Fin 4)) := by
          rw [hval]; simp
        have h2 : (2 : Fin 4) ∈ ({σopt i, σopt (cycleStep hn i)} : Finset (Fin 4)) := by
          rw [hval]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, hstep_val,
          hσopt_val] at h0 h2
        change (0 : ℕ) = i.1 ∨ (0 : ℕ) = (i.1 + 1) % 4 at h0
        change (2 : ℕ) = i.1 ∨ (2 : ℕ) = (i.1 + 1) % 4 at h2
        omega
      · have hval := congrArg Subtype.val h
        simp only [mkEdgeNode_val, d₂] at hval
        have h1 : (1 : Fin 4) ∈ ({σopt i, σopt (cycleStep hn i)} : Finset (Fin 4)) := by
          rw [hval]; simp
        have h3 : (3 : Fin 4) ∈ ({σopt i, σopt (cycleStep hn i)} : Finset (Fin 4)) := by
          rw [hval]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, hstep_val,
          hσopt_val] at h1 h3
        change (1 : ℕ) = i.1 ∨ (1 : ℕ) = (i.1 + 1) % 4 at h1
        change (3 : ℕ) = i.1 ∨ (3 : ℕ) = (i.1 + 1) % 4 at h3
        omega
    simp [hnot]
  have hSopt_tour : tourLength L Sopt.boundaryEdges = 4 := by
    rcases (Selection.isAdmissible_def Sopt).mp hSopt with ⟨h1, h2, h3, _, _⟩
    rw [tourLength_def, Finset.sum_congr rfl hSopt_bd_len, Finset.sum_const, nsmul_eq_mul,
      card_boundaryEdges_of_satisfiesC1_C2_C3 hn h1 h2 h3, Fintype.card_fin]
    norm_num
  have hSopt_net : Sopt.netWeight L = -4 := by
    rw [netWeight_eq_neg_tourLength_boundaryEdges hSopt L, hSopt_tour]
  have hopt_le : optTsp hn L ≤ 4 := by
    rw [← hSopt_tour]
    exact optTsp_le_tourLength hn (isHamiltonianCycle_boundaryEdges_of_isAdmissible hn hSopt) L
  have hopt_ge : 4 ≤ optTsp hn L := by
    rw [le_optTsp_iff]
    intro C hC
    rw [tourLength_def]
    calc (4 : ℝ) = ∑ _e ∈ C, (1 : ℝ) := by
          rw [Finset.sum_const, hC.card_eq hn, Fintype.card_fin]; norm_num
      _ ≤ ∑ e ∈ C, L e := Finset.sum_le_sum fun e _ ↦ hL_ge_one e
  have hopt_tsp : optTsp hn L = 4 := le_antisymm hopt_le hopt_ge
  have hopt_cgstp : optCgstp hn L = -4 := by
    rw [optCgstp_eq_neg_optTsp hn L, hopt_tsp]
  have hd₁_in_sub : d₁ ∈ Ssub.boundaryEdges := by
    rw [fanSelection_boundaryEdges, cycleEdgesOfInj_def]
    let i₀ : Fin (Fintype.card (Fin 4)) := ⟨0, by rw [Fintype.card_fin]; omega⟩
    refine Finset.mem_image.mpr ⟨i₀, Finset.mem_univ _, ?_⟩
    have h0 : σsub i₀ = 0 := by
      change Equiv.swap (1 : Fin 4) 2 (σopt i₀) = 0
      have : σopt i₀ = 0 := Fin.ext rfl
      rw [this]
      decide
    have h1 : σsub (cycleStep hn i₀) = 2 := by
      change Equiv.swap (1 : Fin 4) 2 (σopt (cycleStep hn i₀)) = 2
      have hcard4 : Fintype.card (Fin 4) = 4 := Fintype.card_fin 4
      have : σopt (cycleStep hn i₀) = 1 := by
        apply Fin.ext
        rw [hσopt_val, cycleStep_val]
        exact (congrArg ((i₀.1 + 1) % ·) hcard4).trans rfl
      rw [this]
      decide
    apply Subtype.ext
    rw [mkEdgeNode_val, h0, h1, mkEdgeNode_val]
  have hSsub_tour_gt : 4 < tourLength L Ssub.boundaryEdges := by
    rw [tourLength_def, ← Finset.add_sum_erase _ _ hd₁_in_sub, hd₁_val]
    have her_nonneg : 0 ≤ ∑ e ∈ Ssub.boundaryEdges.erase d₁, L e :=
      Finset.sum_nonneg fun e _ ↦ (hL_pos e).le
    linarith
  have hSsub_net_lt : Ssub.netWeight L < Sopt.netWeight L := by
    rw [netWeight_eq_neg_tourLength_boundaryEdges hSsub L, hSopt_net]
    linarith
  have hd₁_int : d₁ ∈ Sopt.internalEdges := by
    rw [Selection.mem_internalEdges]
    have h1 := ((Selection.isAdmissible_def Sopt).mp hSopt).1
    rw [h1.incidentTriangleSum_eq_card, fanSelection_selectedTriangles]
    have hfilt :
        (fanTriangles hn σopt).filter (fun t ↦ IsIncident t d₁) = fanTriangles hn σopt := by
      rw [Finset.filter_eq_self]
      intro t ht
      rcases mem_fanTriangles.mp ht with ⟨i, rfl⟩
      rw [isIncident_iff]
      intro x hx
      have hcard4 : Fintype.card (Fin 4) = 4 := Fintype.card_fin 4
      have hi : i.1 < 2 := by have := i.2; omega
      simp only [d₁, mkEdgeNode_val, Finset.mem_insert, Finset.mem_singleton] at hx
      rw [fanTriangleNode_val]
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, hσopt_val]
      rcases hx with rfl | rfl <;> omega
    rw [hfilt, card_fanTriangles]
    decide
  exact ⟨L, Sopt, Ssub, d₁, hL_pos, hSopt, hSsub, hd₁_int, hd₁_val, hSopt_net, hopt_tsp,
    hopt_cgstp, hSsub_net_lt, hopt_tsp ▸ hSsub_tour_gt,
    boundaryGraph_iso_cycleGraph_of_isAdmissible hn hSopt,
    coversVertices_of_isAdmissible hSopt,
    isCombinatorialBall_toSimplicialComplex_of_isAdmissible hn hSopt,
    nonempty_homeomorph_closedBall_of_isAdmissible hn hSopt⟩

end Papers.arxiv_2602_05773
end
