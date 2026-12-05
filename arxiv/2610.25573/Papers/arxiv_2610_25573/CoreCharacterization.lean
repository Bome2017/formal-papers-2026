module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lourival Lima and Jorge Vielma,
   "Goldbach and Alexandroff Shake Hands", arXiv:2610.25573 (v1, 2026-10-18),
   https://arxiv.org/abs/2610.25573v1. Original paper copyright (c) 2026 Lourival Lima and Jorge
   Vielma, licensed under Creative Commons Attribution 4.0 International (CC BY 4.0,
   https://creativecommons.org/licenses/by/4.0/), provided without warranties of any kind (see
   Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical definitions, statements, and proofs translated and formalized in Lean 4; no
   endorsement by or affiliation with the original authors is implied.
   See README.md. -/

public import Papers.arxiv_2610_25573.GoldbachTopology

import Mathlib.Topology.Connected.Clopen

/-!
# Core, $wR_0$, and Connectedness Characterizations of the Goldbach Conjecture

This module formalizes the first part of Section 5 of Lourival Lima and Jorge Vielma,
*Goldbach and Alexandroff Shake Hands* (`arXiv:2610.25573v1`), under standard Lean axioms on top
of `Papers.arxiv_2610_25573.GoldbachTopology`.

Working on the Goldbach relational Alexandroff space $(E_6, \tau_G)$
(`GoldbachAlexandroff.EvenGeSix` equipped with `Topology.relational goldbachRel`), we establish:

1. **Unconditional structure of the singleton-closure core**: because $6 \in E_6$ satisfies
   $\overline{\{6\}} = \{6\}$, the common intersection of singleton closures
   $K_{\mathcal{R}_G}(E_6) = \bigcap_{m \in E_6} \overline{\{m\}}$ is unconditionally contained in
   $\{6\}$, hence equals either $\emptyset$ or $\{6\}$, and contains a point $a \in E_6$ if and only
   if $a = 6$ and `GoldbachConjecture` holds.
2. **Main $wR_0$ characterization**: the four-way equivalence (`List.TFAE` and pairwise `↔`
   theorems) between `GoldbachConjecture`, $\bigcap_{m \in E_6} \overline{\{m\}} \neq \emptyset$
   (and `.Nonempty`), $\bigcap_{m \in E_6} \overline{\{m\}} = \{6\}$, and failure of Di Maio's
   $wR_0$ separation axiom `¬ TopologicalSpace.WR0Space EvenGeSix`.
3. **Global relational core and two-step reachability paths**: equivalence of `GoldbachConjecture`
   with nonemptiness of `globalCore EvenGeSix`, with `globalCore EvenGeSix = {EvenGeSix.six}`, and
   with universal reachability to `EvenGeSix.six` (in at most two `goldbachRel` steps, via the
   explicit chain $m \,\mathcal{R}_G\, (p + 3) \,\mathcal{R}_G\, 6$ for each $p \in S(m)$).
4. **Connectedness characterization**: equivalence of `GoldbachConjecture` with
   `ConnectedSpace EvenGeSix`, proved via the clopen dichotomy under `GoldbachConjecture` and the
   nontrivial proper clopen singleton $\{m_0\}$ produced by any hypothetical counterexample
   $m_0 \in E_6$ with $S(m_0) = \emptyset$, culminating in the five-way topological `List.TFAE`
   theorem `GoldbachAlexandroff.goldbachConjecture_topological_tfae`.

## Main declarations

- **Unconditional singleton-closure intersection and core dichotomy**:
  - `GoldbachAlexandroff.iInter_closure_singleton_evenGeSix_subset_six`,
    `GoldbachAlexandroff.iInter_closure_singleton_evenGeSix_eq_empty_or_six`,
    `GoldbachAlexandroff.globalCore_evenGeSix_subset_six`,
    `GoldbachAlexandroff.globalCore_evenGeSix_eq_empty_or_six`,
    `GoldbachAlexandroff.six_mem_iInter_closure_singleton_iff_goldbachConjecture`,
    `GoldbachAlexandroff.six_mem_globalCore_evenGeSix_iff`,
    `GoldbachAlexandroff.mem_iInter_closure_singleton_evenGeSix_iff`,
    `GoldbachAlexandroff.mem_globalCore_evenGeSix_iff`.
- **Main $wR_0$ characterization**:
  - `GoldbachAlexandroff.goldbachConjecture_main_tfae`,
    `GoldbachAlexandroff.goldbachConjecture_main_nonempty_tfae`,
    `GoldbachAlexandroff.goldbachConjecture_iff_iInter_closure_singleton_ne_empty`,
    `GoldbachAlexandroff.goldbachConjecture_iff_iInter_closure_singleton_nonempty`,
    `GoldbachAlexandroff.goldbachConjecture_iff_iInter_closure_singleton_eq_six`,
    `GoldbachAlexandroff.goldbachConjecture_iff_not_wr0Space_evenGeSix`,
    `GoldbachAlexandroff.wr0Space_evenGeSix_iff_not_goldbachConjecture`,
    `GoldbachAlexandroff.not_goldbachConjecture_iff_iInter_closure_singleton_eq_empty`,
    `GoldbachAlexandroff.not_goldbachConjecture_iff_globalCore_evenGeSix_eq_empty`.
- **Global relational core and two-step path characterizations**:
  - `GoldbachAlexandroff.goldbachConjecture_iff_globalCore_evenGeSix_nonempty`,
    `GoldbachAlexandroff.goldbachConjecture_iff_globalCore_evenGeSix_ne_empty`,
    `GoldbachAlexandroff.goldbachConjecture_iff_globalCore_evenGeSix_eq_six`,
    `GoldbachAlexandroff.goldbachConjecture_iff_exists_mem_closure_singleton`,
    `GoldbachAlexandroff.goldbachConjecture_iff_exists_forall_reachable`,
    `GoldbachAlexandroff.goldbachConjecture_iff_forall_reachable_six`,
    `GoldbachAlexandroff.three_mem_primeSet_shiftThree`,
    `GoldbachAlexandroff.goldbachRel_shiftThree_and_six`,
    `GoldbachAlexandroff.reachableInAtMost_two_six_of_mem_primeSet`,
    `GoldbachAlexandroff.goldbachConjecture_iff_forall_reachableInAtMost_two_six`.
- **Connectedness characterization**:
  - `GoldbachAlexandroff.six_mem_of_isClosed_nonempty_of_goldbachConjecture`,
    `GoldbachAlexandroff.isClopen_eq_empty_or_univ_of_goldbachConjecture`,
    `GoldbachAlexandroff.exists_nonempty_ne_univ_isClopen_of_not_goldbachConjecture`,
    `GoldbachAlexandroff.goldbachConjecture_iff_connectedSpace_evenGeSix`,
    `GoldbachAlexandroff.not_goldbachConjecture_iff_not_connectedSpace_evenGeSix`,
    `GoldbachAlexandroff.connectedSpace_evenGeSix_iff_not_wr0Space_evenGeSix`,
    `GoldbachAlexandroff.wr0Space_evenGeSix_iff_not_connectedSpace_evenGeSix`,
    `GoldbachAlexandroff.goldbachConjecture_topological_tfae`.

## Source correspondence

Source file: `paper.tex` (`arXiv:2610.25573v1`).

- Section 5, Theorem 5.1 (`\label{thm:main-goldbach}`, main $wR_0$ characterization theorem):
  `GoldbachAlexandroff.iInter_closure_singleton_evenGeSix_subset_six`,
  `GoldbachAlexandroff.iInter_closure_singleton_evenGeSix_eq_empty_or_six`,
  `GoldbachAlexandroff.six_mem_iInter_closure_singleton_iff_goldbachConjecture`,
  `GoldbachAlexandroff.mem_iInter_closure_singleton_evenGeSix_iff`,
  `GoldbachAlexandroff.goldbachConjecture_main_tfae`,
  `GoldbachAlexandroff.goldbachConjecture_main_nonempty_tfae`,
  `GoldbachAlexandroff.goldbachConjecture_iff_iInter_closure_singleton_ne_empty`,
  `GoldbachAlexandroff.goldbachConjecture_iff_iInter_closure_singleton_nonempty`,
  `GoldbachAlexandroff.goldbachConjecture_iff_iInter_closure_singleton_eq_six`,
  `GoldbachAlexandroff.goldbachConjecture_iff_not_wr0Space_evenGeSix`,
  `GoldbachAlexandroff.wr0Space_evenGeSix_iff_not_goldbachConjecture`,
  `GoldbachAlexandroff.not_goldbachConjecture_iff_iInter_closure_singleton_eq_empty`.
- Section 5, Corollary 5.2 (`\label{cor:global-core-goldbach}`, global relational core
  characterization):
  `GoldbachAlexandroff.globalCore_evenGeSix_subset_six`,
  `GoldbachAlexandroff.globalCore_evenGeSix_eq_empty_or_six`,
  `GoldbachAlexandroff.six_mem_globalCore_evenGeSix_iff`,
  `GoldbachAlexandroff.mem_globalCore_evenGeSix_iff`,
  `GoldbachAlexandroff.goldbachConjecture_iff_globalCore_evenGeSix_nonempty`,
  `GoldbachAlexandroff.goldbachConjecture_iff_globalCore_evenGeSix_ne_empty`,
  `GoldbachAlexandroff.goldbachConjecture_iff_globalCore_evenGeSix_eq_six`,
  `GoldbachAlexandroff.not_goldbachConjecture_iff_globalCore_evenGeSix_eq_empty`.
- Section 5, Remarks 5.3 and 5.4 (topological reformulation via common points of singleton closures
  and intrinsic two-step paths $m \,\mathcal{R}_G\, (p + 3) \,\mathcal{R}_G\, 6$):
  `GoldbachAlexandroff.goldbachConjecture_iff_exists_mem_closure_singleton`,
  `GoldbachAlexandroff.goldbachConjecture_iff_exists_forall_reachable`,
  `GoldbachAlexandroff.goldbachConjecture_iff_forall_reachable_six`,
  `GoldbachAlexandroff.three_mem_primeSet_shiftThree`,
  `GoldbachAlexandroff.goldbachRel_shiftThree_and_six`,
  `GoldbachAlexandroff.reachableInAtMost_two_six_of_mem_primeSet`,
  `GoldbachAlexandroff.goldbachConjecture_iff_forall_reachableInAtMost_two_six`.
- Section 5, Theorem 5.5 (`\label{thm:goldbach-connected}`, connectedness characterization):
  `GoldbachAlexandroff.six_mem_of_isClosed_nonempty_of_goldbachConjecture`,
  `GoldbachAlexandroff.isClopen_eq_empty_or_univ_of_goldbachConjecture`,
  `GoldbachAlexandroff.exists_nonempty_ne_univ_isClopen_of_not_goldbachConjecture`,
  `GoldbachAlexandroff.goldbachConjecture_iff_connectedSpace_evenGeSix`,
  `GoldbachAlexandroff.not_goldbachConjecture_iff_not_connectedSpace_evenGeSix`,
  `GoldbachAlexandroff.connectedSpace_evenGeSix_iff_not_wr0Space_evenGeSix`,
  `GoldbachAlexandroff.wr0Space_evenGeSix_iff_not_connectedSpace_evenGeSix`,
  `GoldbachAlexandroff.goldbachConjecture_topological_tfae`.

## Formalization Notes

None.
-/

@[expose] public section

open PaperLib Set

namespace GoldbachAlexandroff

/-! ### 1. Unconditional structure of singleton-closure intersections on $(E_6, \tau_G)$ -/

/-- Because `EvenGeSix.six` is an element of `EvenGeSix` whose singleton closure equals
`{EvenGeSix.six}`, the intersection $\bigcap_{m \in E_6} \overline{\{m\}}$ is unconditionally
contained in `{EvenGeSix.six}`. -/
theorem iInter_closure_singleton_evenGeSix_subset_six :
    (⋂ m : EvenGeSix, closure ({m} : Set EvenGeSix)) ⊆ {EvenGeSix.six} :=
  calc
    (⋂ m : EvenGeSix, closure ({m} : Set EvenGeSix)) ⊆
        closure ({EvenGeSix.six} : Set EvenGeSix) := iInter_subset _ EvenGeSix.six
    _ = {EvenGeSix.six} := closure_singleton_six

/-- Unconditional dichotomy for $\bigcap_{m \in E_6} \overline{\{m\}}$ on `(EvenGeSix, τ_G)`: the
intersection of all singleton closures is either `∅` or `{EvenGeSix.six}`. -/
theorem iInter_closure_singleton_evenGeSix_eq_empty_or_six :
    (⋂ m : EvenGeSix, closure ({m} : Set EvenGeSix)) = ∅ ∨
      (⋂ m : EvenGeSix, closure ({m} : Set EvenGeSix)) = {EvenGeSix.six} :=
  subset_singleton_iff_eq.mp iInter_closure_singleton_evenGeSix_subset_six

/-- Unconditionally, the global relational core `globalCore EvenGeSix` is contained in
`{EvenGeSix.six}`. -/
theorem globalCore_evenGeSix_subset_six :
    globalCore EvenGeSix ⊆ {EvenGeSix.six} := by
  rw [globalCore_def]
  exact iInter_closure_singleton_evenGeSix_subset_six

/-- Unconditional dichotomy for `globalCore EvenGeSix`: the global relational core of
`(EvenGeSix, τ_G)` is either `∅` or `{EvenGeSix.six}`. -/
theorem globalCore_evenGeSix_eq_empty_or_six :
    globalCore EvenGeSix = ∅ ∨ globalCore EvenGeSix = {EvenGeSix.six} :=
  subset_singleton_iff_eq.mp globalCore_evenGeSix_subset_six

/-- The base point `EvenGeSix.six` lies in $\bigcap_{m \in E_6} \overline{\{m\}}$ if and only if
`GoldbachConjecture` holds. -/
theorem six_mem_iInter_closure_singleton_iff_goldbachConjecture :
    EvenGeSix.six ∈ (⋂ m : EvenGeSix, closure ({m} : Set EvenGeSix)) ↔ GoldbachConjecture := by
  rw [mem_iInter, goldbachConjecture_iff_forall_primeSet_nonempty]
  refine ⟨fun h m ↦ ?_, fun h m ↦ six_mem_closure_singleton_of_primeSet_nonempty (h m)⟩
  by_contra hm
  have hm_empty : m.primeSet = ∅ := not_nonempty_iff_eq_empty.mp hm
  have hmem : EvenGeSix.six ∈ ({m} : Set EvenGeSix) := by
    have h6 := h m
    rwa [closure_singleton_eq_self_of_primeSet_eq_empty hm_empty] at h6
  exact six_ne_of_primeSet_eq_empty hm_empty (mem_singleton_iff.mp hmem).symm

/-- The base point `EvenGeSix.six` lies in `globalCore EvenGeSix` if and only if
`GoldbachConjecture` holds. -/
theorem six_mem_globalCore_evenGeSix_iff :
    EvenGeSix.six ∈ globalCore EvenGeSix ↔ GoldbachConjecture := by
  rw [globalCore_def]
  exact six_mem_iInter_closure_singleton_iff_goldbachConjecture

/-- Membership characterization for $\bigcap_{m \in E_6} \overline{\{m\}}$ on `(EvenGeSix, τ_G)`: a
point `a : EvenGeSix` belongs to every singleton closure if and only if `a = EvenGeSix.six` and
`GoldbachConjecture` holds. -/
theorem mem_iInter_closure_singleton_evenGeSix_iff {a : EvenGeSix} :
    a ∈ (⋂ m : EvenGeSix, closure ({m} : Set EvenGeSix)) ↔
      a = EvenGeSix.six ∧ GoldbachConjecture := by
  constructor
  · intro ha
    have ha6 : a = EvenGeSix.six :=
      mem_singleton_iff.mp (iInter_closure_singleton_evenGeSix_subset_six ha)
    exact ⟨ha6, six_mem_iInter_closure_singleton_iff_goldbachConjecture.mp (ha6 ▸ ha)⟩
  · rintro ⟨rfl, hG⟩
    exact six_mem_iInter_closure_singleton_iff_goldbachConjecture.mpr hG

/-- Membership characterization for `globalCore EvenGeSix`: a point `a : EvenGeSix` belongs to the
global relational core of `(EvenGeSix, τ_G)` if and only if `a = EvenGeSix.six` and
`GoldbachConjecture` holds. -/
theorem mem_globalCore_evenGeSix_iff {a : EvenGeSix} :
    a ∈ globalCore EvenGeSix ↔ a = EvenGeSix.six ∧ GoldbachConjecture := by
  rw [globalCore_def]
  exact mem_iInter_closure_singleton_evenGeSix_iff

/-! ### 2. Main $wR_0$ characterization of the strong Goldbach conjecture -/

/-- Main characterization of `GoldbachConjecture` on the Goldbach relational space
`(EvenGeSix, τ_G)`: the strong Goldbach conjecture, non-vanishing of
$\bigcap_{m \in E_6} \overline{\{m\}}$, the exact identity
$\bigcap_{m \in E_6} \overline{\{m\}} = \{6\}$, and failure of Di Maio's $wR_0$ separation axiom
`TopologicalSpace.WR0Space EvenGeSix` are all equivalent. -/
theorem goldbachConjecture_main_tfae :
    List.TFAE
      [GoldbachConjecture,
        (⋂ m : EvenGeSix, closure ({m} : Set EvenGeSix)) ≠ ∅,
        (⋂ m : EvenGeSix, closure ({m} : Set EvenGeSix)) = {EvenGeSix.six},
        ¬ TopologicalSpace.WR0Space EvenGeSix] := by
  tfae_have 1 → 3 := fun hG ↦
    Subset.antisymm iInter_closure_singleton_evenGeSix_subset_six
      (singleton_subset_iff.mpr
        (six_mem_iInter_closure_singleton_iff_goldbachConjecture.mpr hG))
  tfae_have 3 → 2 := fun h3 ↦ by
    rw [h3]
    exact singleton_ne_empty EvenGeSix.six
  tfae_have 2 → 1 := fun h2 ↦ by
    rcases iInter_closure_singleton_evenGeSix_eq_empty_or_six with h_empty | h_six
    · exact absurd h_empty h2
    · exact six_mem_iInter_closure_singleton_iff_goldbachConjecture.mp
        (h_six ▸ mem_singleton EvenGeSix.six)
  tfae_have 2 ↔ 4 := by
    rw [wr0Space_iff_iInter_closure_singleton_eq_empty]
  tfae_finish

/-- Companion four-way `List.TFAE` characterization of `GoldbachConjecture` using `Set.Nonempty` on
$\bigcap_{m \in E_6} \overline{\{m\}}$. -/
theorem goldbachConjecture_main_nonempty_tfae :
    List.TFAE
      [GoldbachConjecture,
        (⋂ m : EvenGeSix, closure ({m} : Set EvenGeSix)).Nonempty,
        (⋂ m : EvenGeSix, closure ({m} : Set EvenGeSix)) = {EvenGeSix.six},
        ¬ TopologicalSpace.WR0Space EvenGeSix] := by
  tfae_have 1 ↔ 2 := by
    rw [nonempty_iff_ne_empty]
    exact goldbachConjecture_main_tfae.out 1 2
  tfae_have 1 ↔ 3 := goldbachConjecture_main_tfae.out 1 3
  tfae_have 1 ↔ 4 := goldbachConjecture_main_tfae.out 1 4
  tfae_finish

/-- `GoldbachConjecture` holds if and only if $\bigcap_{m \in E_6} \overline{\{m\}} \neq \emptyset$
in `(EvenGeSix, τ_G)`. -/
theorem goldbachConjecture_iff_iInter_closure_singleton_ne_empty :
    GoldbachConjecture ↔ (⋂ m : EvenGeSix, closure ({m} : Set EvenGeSix)) ≠ ∅ :=
  goldbachConjecture_main_tfae.out 1 2

/-- `GoldbachConjecture` holds if and only if $\bigcap_{m \in E_6} \overline{\{m\}}$ is nonempty in
`(EvenGeSix, τ_G)`. -/
theorem goldbachConjecture_iff_iInter_closure_singleton_nonempty :
    GoldbachConjecture ↔ (⋂ m : EvenGeSix, closure ({m} : Set EvenGeSix)).Nonempty :=
  goldbachConjecture_main_nonempty_tfae.out 1 2

/-- `GoldbachConjecture` holds if and only if
$\bigcap_{m \in E_6} \overline{\{m\}} = \{6\}$ in `(EvenGeSix, τ_G)`. -/
theorem goldbachConjecture_iff_iInter_closure_singleton_eq_six :
    GoldbachConjecture ↔
      (⋂ m : EvenGeSix, closure ({m} : Set EvenGeSix)) = {EvenGeSix.six} :=
  goldbachConjecture_main_tfae.out 1 3

/-- `GoldbachConjecture` holds if and only if the Goldbach relational space `(EvenGeSix, τ_G)` is
not a $wR_0$ space (`¬ TopologicalSpace.WR0Space EvenGeSix`). -/
theorem goldbachConjecture_iff_not_wr0Space_evenGeSix :
    GoldbachConjecture ↔ ¬ TopologicalSpace.WR0Space EvenGeSix :=
  goldbachConjecture_main_tfae.out 1 4

/-- The Goldbach relational space `(EvenGeSix, τ_G)` satisfies Di Maio's $wR_0$ axiom
(`TopologicalSpace.WR0Space EvenGeSix`) if and only if `GoldbachConjecture` is false. -/
theorem wr0Space_evenGeSix_iff_not_goldbachConjecture :
    TopologicalSpace.WR0Space EvenGeSix ↔ ¬ GoldbachConjecture := by
  rw [goldbachConjecture_iff_not_wr0Space_evenGeSix, not_not]

/-- `GoldbachConjecture` is false if and only if
$\bigcap_{m \in E_6} \overline{\{m\}} = \emptyset$ in `(EvenGeSix, τ_G)`. -/
theorem not_goldbachConjecture_iff_iInter_closure_singleton_eq_empty :
    ¬ GoldbachConjecture ↔ (⋂ m : EvenGeSix, closure ({m} : Set EvenGeSix)) = ∅ := by
  rw [← wr0Space_evenGeSix_iff_not_goldbachConjecture,
    wr0Space_iff_iInter_closure_singleton_eq_empty]

/-- `GoldbachConjecture` is false if and only if `globalCore EvenGeSix = ∅`. -/
theorem not_goldbachConjecture_iff_globalCore_evenGeSix_eq_empty :
    ¬ GoldbachConjecture ↔ globalCore EvenGeSix = ∅ := by
  rw [globalCore_def]
  exact not_goldbachConjecture_iff_iInter_closure_singleton_eq_empty

/-! ### 3. Global relational core and two-step path characterizations -/

/-- Global relational core characterization of `GoldbachConjecture`: the strong Goldbach conjecture
holds if and only if `globalCore EvenGeSix` is nonempty. -/
theorem goldbachConjecture_iff_globalCore_evenGeSix_nonempty :
    GoldbachConjecture ↔ (globalCore EvenGeSix).Nonempty := by
  rw [globalCore_def]
  exact goldbachConjecture_iff_iInter_closure_singleton_nonempty

/-- `GoldbachConjecture` holds if and only if `globalCore EvenGeSix ≠ ∅`. -/
theorem goldbachConjecture_iff_globalCore_evenGeSix_ne_empty :
    GoldbachConjecture ↔ globalCore EvenGeSix ≠ ∅ := by
  rw [globalCore_def]
  exact goldbachConjecture_iff_iInter_closure_singleton_ne_empty

/-- `GoldbachConjecture` holds if and only if `globalCore EvenGeSix = {EvenGeSix.six}`. -/
theorem goldbachConjecture_iff_globalCore_evenGeSix_eq_six :
    GoldbachConjecture ↔ globalCore EvenGeSix = {EvenGeSix.six} := by
  rw [globalCore_def]
  exact goldbachConjecture_iff_iInter_closure_singleton_eq_six

/-- `GoldbachConjecture` holds if and only if there exists a common point belonging to every
singleton closure in `(EvenGeSix, τ_G)`. -/
theorem goldbachConjecture_iff_exists_mem_closure_singleton :
    GoldbachConjecture ↔
      ∃ a : EvenGeSix, ∀ m : EvenGeSix, a ∈ closure ({m} : Set EvenGeSix) := by
  rw [goldbachConjecture_iff_globalCore_evenGeSix_nonempty]
  simp only [Set.Nonempty, mem_globalCore_iff]

/-- `GoldbachConjecture` holds if and only if there exists a globally `goldbachRel`-reachable point
in `EvenGeSix`. -/
theorem goldbachConjecture_iff_exists_forall_reachable :
    GoldbachConjecture ↔ ∃ a : EvenGeSix, ∀ m : EvenGeSix, Reachable goldbachRel m a := by
  rw [goldbachConjecture_iff_not_wr0Space_evenGeSix]
  exact ((globalCore_nonempty_tfae goldbachRel (X := EvenGeSix)).out 3 2)

/-- `GoldbachConjecture` holds if and only if `EvenGeSix.six` is reachable under `goldbachRel` from
every `m : EvenGeSix`. -/
theorem goldbachConjecture_iff_forall_reachable_six :
    GoldbachConjecture ↔ ∀ m : EvenGeSix, Reachable goldbachRel m EvenGeSix.six := by
  rw [← six_mem_globalCore_evenGeSix_iff, mem_globalCore_iff_forall_reachable goldbachRel]

/-- For every `m : EvenGeSix` and every Goldbach prime `p ∈ m.primeSet`, the shifted even integer
`m.shiftThree hp` ($p + 3 \in E_6$) satisfies `3 ∈ (m.shiftThree hp).primeSet`. -/
theorem three_mem_primeSet_shiftThree {m : EvenGeSix} {p : ℕ} (hp : p ∈ m.primeSet) :
    3 ∈ (m.shiftThree hp).primeSet :=
  three_mem_primeSet_of_goldbachRel_right
    (goldbachRel_iff_exists_prime.mpr ⟨p, hp, m.shiftThree_val hp⟩)

/-- Explicit two-step transition chain associated with any Goldbach prime `p ∈ m.primeSet` of
`m : EvenGeSix`: $m \,\mathcal{R}_G\, (p + 3)$ and $(p + 3) \,\mathcal{R}_G\, 6$. -/
theorem goldbachRel_shiftThree_and_six {m : EvenGeSix} {p : ℕ} (hp : p ∈ m.primeSet) :
    goldbachRel m (m.shiftThree hp) ∧ goldbachRel (m.shiftThree hp) EvenGeSix.six :=
  ⟨goldbachRel_iff_exists_prime.mpr ⟨p, hp, m.shiftThree_val hp⟩,
    goldbachRel_six_of_three_mem_primeSet (three_mem_primeSet_shiftThree hp)⟩

/-- Every Goldbach prime `p ∈ m.primeSet` of `m : EvenGeSix` generates a `goldbachRel` path of
length at most `2` from `m` to `EvenGeSix.six` (via `m.shiftThree hp`). -/
theorem reachableInAtMost_two_six_of_mem_primeSet {m : EvenGeSix} {p : ℕ} (hp : p ∈ m.primeSet) :
    ReachableInAtMost goldbachRel 2 m EvenGeSix.six := by
  have h := goldbachRel_shiftThree_and_six hp
  exact ReachableInAtMost.two_steps le_rfl h.1 h.2

/-- `GoldbachConjecture` holds if and only if every `m : EvenGeSix` reaches `EvenGeSix.six` in at
most two `goldbachRel` transitions. -/
theorem goldbachConjecture_iff_forall_reachableInAtMost_two_six :
    GoldbachConjecture ↔ ∀ m : EvenGeSix, ReachableInAtMost goldbachRel 2 m EvenGeSix.six := by
  constructor
  · intro hG m
    exact reachableInAtMost_two_six (goldbachConjecture_iff_forall_primeSet_nonempty.mp hG m)
  · intro h
    exact goldbachConjecture_iff_forall_reachable_six.mpr fun m ↦ (h m).reachable

/-! ### 4. Connectedness characterization of the strong Goldbach conjecture -/

/-- Under `GoldbachConjecture`, every nonempty closed subset `C` of `(EvenGeSix, τ_G)` contains
`EvenGeSix.six`. -/
theorem six_mem_of_isClosed_nonempty_of_goldbachConjecture (hG : GoldbachConjecture)
    {C : Set EvenGeSix} (hC : IsClosed C) (hne : C.Nonempty) :
    EvenGeSix.six ∈ C := by
  rcases hne with ⟨m, hm⟩
  have hm_prime : m.primeSet.Nonempty := goldbachConjecture_iff_forall_primeSet_nonempty.mp hG m
  exact IsClosed.mem_of_reachable goldbachRel hC hm (reachable_six_of_primeSet_nonempty hm_prime)

/-- Under `GoldbachConjecture`, the only clopen subsets of `(EvenGeSix, τ_G)` are `∅` and
`Set.univ`. -/
theorem isClopen_eq_empty_or_univ_of_goldbachConjecture (hG : GoldbachConjecture)
    {A : Set EvenGeSix} (hA : IsClopen A) :
    A = ∅ ∨ A = Set.univ := by
  rcases A.eq_empty_or_nonempty with rfl | hne
  · exact Or.inl rfl
  · refine Or.inr ?_
    by_contra hne_univ
    have h6A : EvenGeSix.six ∈ A :=
      six_mem_of_isClosed_nonempty_of_goldbachConjecture hG hA.isClosed hne
    have h6Ac : EvenGeSix.six ∈ Aᶜ :=
      six_mem_of_isClosed_nonempty_of_goldbachConjecture hG hA.isOpen.isClosed_compl
        (nonempty_compl.mpr hne_univ)
    exact h6Ac h6A

/-- If `GoldbachConjecture` fails, there exists an exception `m₀ : EvenGeSix` with
`m₀.primeSet = ∅` whose singleton `{m₀}` is a nonempty proper clopen subset of
`(EvenGeSix, τ_G)`. -/
theorem exists_nonempty_ne_univ_isClopen_of_not_goldbachConjecture
    (hnotG : ¬ GoldbachConjecture) :
    ∃ m₀ : EvenGeSix,
      m₀.primeSet = ∅ ∧
        IsClopen ({m₀} : Set EvenGeSix) ∧
        ({m₀} : Set EvenGeSix).Nonempty ∧
        ({m₀} : Set EvenGeSix) ≠ Set.univ := by
  rw [goldbachConjecture_iff_forall_primeSet_nonempty] at hnotG
  push Not at hnotG
  rcases hnotG with ⟨m₀, hm₀⟩
  refine ⟨m₀, hm₀, isClopen_singleton_of_primeSet_eq_empty hm₀,
    singleton_nonempty m₀, ?_⟩
  intro huniv
  have h6 : EvenGeSix.six ∈ ({m₀} : Set EvenGeSix) := huniv ▸ mem_univ EvenGeSix.six
  exact six_ne_of_primeSet_eq_empty hm₀ (mem_singleton_iff.mp h6).symm

/-- Connectedness characterization of `GoldbachConjecture`: the strong Goldbach conjecture holds if
and only if the Goldbach relational space `(EvenGeSix, τ_G)` is connected. -/
theorem goldbachConjecture_iff_connectedSpace_evenGeSix :
    GoldbachConjecture ↔ ConnectedSpace EvenGeSix := by
  constructor
  · intro hG
    rw [connectedSpace_iff_clopen]
    exact ⟨⟨EvenGeSix.six⟩, fun _ hA ↦ isClopen_eq_empty_or_univ_of_goldbachConjecture hG hA⟩
  · intro hconn
    by_contra hnotG
    rcases exists_nonempty_ne_univ_isClopen_of_not_goldbachConjecture hnotG with
      ⟨m₀, -, hclopen, hne, hne_univ⟩
    rcases isClopen_iff.mp hclopen with h_empty | h_univ
    · exact hne.ne_empty h_empty
    · exact hne_univ h_univ

/-- `GoldbachConjecture` fails if and only if the Goldbach relational space `(EvenGeSix, τ_G)` is
disconnected (`¬ ConnectedSpace EvenGeSix`). -/
theorem not_goldbachConjecture_iff_not_connectedSpace_evenGeSix :
    ¬ GoldbachConjecture ↔ ¬ ConnectedSpace EvenGeSix :=
  not_congr goldbachConjecture_iff_connectedSpace_evenGeSix

/-- On the Goldbach relational space `(EvenGeSix, τ_G)`, connectedness is equivalent to failure of
Di Maio's $wR_0$ separation axiom (`¬ TopologicalSpace.WR0Space EvenGeSix`). -/
theorem connectedSpace_evenGeSix_iff_not_wr0Space_evenGeSix :
    ConnectedSpace EvenGeSix ↔ ¬ TopologicalSpace.WR0Space EvenGeSix :=
  goldbachConjecture_iff_connectedSpace_evenGeSix.symm.trans
    goldbachConjecture_iff_not_wr0Space_evenGeSix

/-- On the Goldbach relational space `(EvenGeSix, τ_G)`, Di Maio's $wR_0$ separation axiom holds if
and only if `EvenGeSix` is disconnected. -/
theorem wr0Space_evenGeSix_iff_not_connectedSpace_evenGeSix :
    TopologicalSpace.WR0Space EvenGeSix ↔ ¬ ConnectedSpace EvenGeSix :=
  wr0Space_evenGeSix_iff_not_goldbachConjecture.trans
    not_goldbachConjecture_iff_not_connectedSpace_evenGeSix

/-- Combined five-way topological `List.TFAE` characterization of `GoldbachConjecture` on
`(EvenGeSix, τ_G)` uniting the strong Goldbach conjecture, non-emptiness and `{6}`-evaluation of
$\bigcap_{m \in E_6} \overline{\{m\}}$, failure of `TopologicalSpace.WR0Space EvenGeSix`, and
`ConnectedSpace EvenGeSix`. -/
theorem goldbachConjecture_topological_tfae :
    List.TFAE
      [GoldbachConjecture,
        (⋂ m : EvenGeSix, closure ({m} : Set EvenGeSix)) ≠ ∅,
        (⋂ m : EvenGeSix, closure ({m} : Set EvenGeSix)) = {EvenGeSix.six},
        ¬ TopologicalSpace.WR0Space EvenGeSix,
        ConnectedSpace EvenGeSix] := by
  tfae_have 1 ↔ 2 := goldbachConjecture_iff_iInter_closure_singleton_ne_empty
  tfae_have 1 ↔ 3 := goldbachConjecture_iff_iInter_closure_singleton_eq_six
  tfae_have 1 ↔ 4 := goldbachConjecture_iff_not_wr0Space_evenGeSix
  tfae_have 1 ↔ 5 := goldbachConjecture_iff_connectedSpace_evenGeSix
  tfae_finish

end GoldbachAlexandroff
