module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gábor Kusper, "Subsumption-Free
   Private-Pivot Learning in Resolvable Network-Based SAT Solving", arXiv:2609.34880,
   https://arxiv.org/abs/2609.34880, DOI: https://doi.org/10.4204/EPTCS.452.3. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_34880.ResolvableNetwork
public import PaperLib.Combinatorics.Hypergraph.SpernerDuality

/-!
# Token Distributions, Monotone DNF Dualization, and $C$-Falsified Reaches

This module formalizes token distributions (minimal hitting sets of white tails via monotone
CNF--DNF dualization, bridged to `Finset.transversalDual`), the classification of token
distributions into black-blocked, terminal, and active cases, $C$-falsified reaches, and the
Mixed Witness Lemma from Sections 3–4 of `arXiv:2609.34880`.

## Main declarations

- `Papers.arxiv_2609_34880.dnf`, `Papers.arxiv_2609_34880.dnf_eq_transversalDual`,
  `Papers.arxiv_2609_34880.private_witness_of_mem_dnf`: monotone DNF dualization and the
  private-element property.
- `Papers.arxiv_2609_34880.ResolvableNetwork.dnf`,
  `Papers.arxiv_2609_34880.ResolvableNetwork.IsBlackBlocked`,
  `Papers.arxiv_2609_34880.ResolvableNetwork.IsTerminal`,
  `Papers.arxiv_2609_34880.ResolvableNetwork.IsActive`: token distributions and their
  trichotomy.
- `Papers.arxiv_2609_34880.valOfSet`, `Papers.arxiv_2609_34880.Reach.IsCFalsified`:
  set-induced Boolean valuation and $C$-falsified reaches (Definition 1).
- `Papers.arxiv_2609_34880.ResolvableNetwork.isSatisfiable_of_isTerminal`,
  `Papers.arxiv_2609_34880.ResolvableNetwork.not_isSatisfiable_of_forall_isBlackBlocked`:
  soundness of terminal SAT witnesses and all-black-blocked UNSAT refutations.
- `Papers.arxiv_2609_34880.ResolvableNetwork.no_white_isCFalsified`,
  `Papers.arxiv_2609_34880.ResolvableNetwork.exists_mixed_isCFalsified_of_isActive`:
  Section 4 lemmas on non-falsified old white reaches and active mixed witnesses.

## Source correspondence

- `rn_subsumption_free_draft_v4.0.tex`, Section 3: $\mathrm{DNF}(B_1, \dots, B_k)$,
  private-element property,
  black-blocked / terminal / active token distributions, and Definition of $C$-falsified reaches.
- Section 4: Lemma "No old white reach is $C$-falsified" and Lemma
  "Mixed witness".

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_34880

/-! ### 1. Monotone CNF--DNF Dualization and Private Witnesses -/

section DNF

variable {V : Type*} [DecidableEq V]

/-- The monotone DNF of a family `W` of white tails over universe `U`: all inclusion-minimal
hitting sets `C ⊆ U` intersecting every `B ∈ W`. -/
noncomputable def dnf (U : Finset V) (W : Finset (Finset V)) : Finset (Finset V) :=
  @Finset.filter (Finset V) (fun C ↦ W.IsMinimalTransversal C) (Classical.decPred _) U.powerset

lemma dnf_def (U : Finset V) (W : Finset (Finset V)) :
    dnf U W =
      @Finset.filter (Finset V) (fun C ↦ W.IsMinimalTransversal C)
        (Classical.decPred _) U.powerset := rfl

@[simp, grind =]
theorem mem_dnf_iff {U : Finset V} {W : Finset (Finset V)} {C : Finset V} :
    C ∈ dnf U W ↔ C ⊆ U ∧ W.IsMinimalTransversal C := by
  simp [dnf_def, @Finset.mem_filter _ _ (Classical.decPred _), Finset.mem_powerset]

/-- Every minimal transversal of `W` is contained in `⋃ B ∈ W, B`. -/
theorem subset_sup_of_isMinimalTransversal {W : Finset (Finset V)} {C : Finset V}
    (hC : W.IsMinimalTransversal C) : C ⊆ W.sup id := by
  intro c hc
  by_contra hcU
  have htr : W.IsTransversal (C.erase c) := by
    intro B hB
    obtain ⟨x, hx⟩ := hC.1 B hB
    rw [Finset.mem_inter] at hx
    refine ⟨x, Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨?_, hx.1⟩, hx.2⟩⟩
    intro hxc
    subst hxc
    exact hcU (Finset.mem_sup.mpr ⟨B, hB, hx.2⟩)
  exact hC.2 (C.erase c) (Finset.erase_ssubset hc) htr

/-- When every tail in `W` is a subset of `U`, membership in `dnf U W` coincides with
`W.IsMinimalTransversal`. -/
theorem mem_dnf_iff_of_subset {U : Finset V} {W : Finset (Finset V)}
    (hW : ∀ B ∈ W, B ⊆ U) {C : Finset V} :
    C ∈ dnf U W ↔ W.IsMinimalTransversal C := by
  rw [mem_dnf_iff]
  refine ⟨fun h ↦ h.2, fun hC ↦ ⟨?_, hC⟩⟩
  exact (subset_sup_of_isMinimalTransversal hC).trans (Finset.sup_le fun B hB ↦ hW B hB)

/-- Over a finite variable type `[Fintype V]`, `dnf U W` equals `W.transversalDual` whenever
every member of `W` is contained in `U`. -/
theorem dnf_eq_transversalDual [Fintype V] {U : Finset V} {W : Finset (Finset V)}
    (hW : ∀ B ∈ W, B ⊆ U) : dnf U W = W.transversalDual := by
  ext C
  rw [mem_dnf_iff_of_subset hW, Finset.mem_transversalDual_iff]

/-- **Private-element property**: for any `C ∈ dnf U W` and `c ∈ C`, there exists a witness
`B ∈ W` whose intersection with `C` is `{c}`. -/
theorem private_witness_of_mem_dnf {U : Finset V} {W : Finset (Finset V)} {C : Finset V}
    (hC : C ∈ dnf U W) {c : V} (hc : c ∈ C) :
    ∃ B ∈ W, B ∩ C = {c} := by
  have hmin := (mem_dnf_iff.mp hC).2
  have hnot : ¬ W.IsTransversal (C.erase c) :=
    hmin.2 (C.erase c) (Finset.erase_ssubset hc)
  rw [Finset.isTransversal_iff] at hnot
  push Not at hnot
  obtain ⟨B, hBW, hBempty⟩ := hnot
  obtain ⟨x, hx⟩ := hmin.1 B hBW
  rw [Finset.mem_inter] at hx
  refine ⟨B, hBW, Finset.Subset.antisymm ?_ ?_⟩
  · intro y hy
    rw [Finset.mem_inter] at hy
    rw [Finset.mem_singleton]
    by_contra hyc
    have hy_mem : y ∈ (C.erase c) ∩ B :=
      Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨hyc, hy.2⟩, hy.1⟩
    rw [hBempty] at hy_mem
    exact Finset.notMem_empty _ hy_mem
  · intro y hy
    rw [Finset.mem_singleton] at hy
    rw [hy]
    have hxc : x = c := by
      by_contra hne
      have hx_mem : x ∈ (C.erase c) ∩ B :=
        Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨hne, hx.1⟩, hx.2⟩
      rw [hBempty] at hx_mem
      exact Finset.notMem_empty _ hx_mem
    subst hxc
    exact Finset.mem_inter.mpr ⟨hx.2, hx.1⟩

/-- Every `C ∈ dnf U W` is a transversal of `W`. -/
theorem isTransversal_of_mem_dnf {U : Finset V} {W : Finset (Finset V)} {C : Finset V}
    (hC : C ∈ dnf U W) : W.IsTransversal C :=
  (mem_dnf_iff.mp hC).2.1

/-- `dnf U ∅ = {∅}`. -/
@[simp]
theorem dnf_empty (U : Finset V) : dnf U ∅ = {∅} := by
  ext C
  rw [mem_dnf_iff_of_subset (fun _ h ↦ False.elim (Finset.notMem_empty _ h)),
    Finset.mem_singleton, Finset.isMinimalTransversal_iff]
  have hall : ∀ X : Finset V, (∅ : Finset (Finset V)).IsTransversal X := fun _ _ hE ↦
    False.elim (Finset.notMem_empty _ hE)
  refine ⟨fun ⟨_, hmin⟩ ↦ ?_, fun hC ↦ ⟨hall C, fun C' hssub _ ↦ ?_⟩⟩
  · by_contra hne
    exact hmin ∅ (Finset.empty_ssubset.mpr (Finset.nonempty_iff_ne_empty.mpr hne)) (hall ∅)
  · subst hC
    exact Finset.not_ssubset_empty C' hssub

/-- If `∅ ∈ W`, then `dnf U W = ∅`. -/
theorem dnf_eq_empty_of_empty_mem {U : Finset V} {W : Finset (Finset V)} (hem : ∅ ∈ W) :
    dnf U W = ∅ := by
  ext C
  simp only [mem_dnf_iff, Finset.isMinimalTransversal_iff, Finset.isTransversal_iff,
    Finset.notMem_empty, iff_false, not_and]
  intro _ htr
  obtain ⟨x, hx⟩ := htr ∅ hem
  simp at hx

end DNF

/-! ### 2. Valuations, $C$-Falsified Reaches, and Token-Distribution Trichotomy -/

section Valuations

variable {V : Type*} [DecidableEq V]

/-- The Boolean valuation induced by `C : Finset V`, making exactly the variables in `C` true. -/
def valOfSet (C : Finset V) (v : V) : Bool :=
  decide (v ∈ C)

lemma valOfSet_def (C : Finset V) (v : V) : valOfSet C v = decide (v ∈ C) := rfl

@[simp, grind =]
theorem valOfSet_eq_true_iff {C : Finset V} {v : V} : valOfSet C v = true ↔ v ∈ C :=
  decide_eq_true_iff

@[simp, grind =]
theorem valOfSet_eq_false_iff {C : Finset V} {v : V} : valOfSet C v = false ↔ v ∉ C :=
  decide_eq_false_iff_not

/-- A reach `r` is *`C`-falsified* if its corresponding clause evaluates to `false` under the
valuation `valOfSet C`. -/
def Reach.IsCFalsified (C : Finset V) (r : Reach V) : Prop :=
  r.eval (valOfSet C) = false

lemma Reach.isCFalsified_def (C : Finset V) (r : Reach V) :
    r.IsCFalsified C = (r.eval (valOfSet C) = false) := rfl

@[simp, grind =]
theorem Reach.isCFalsified_iff {C : Finset V} {r : Reach V} :
    r.IsCFalsified C ↔ r.negLits ⊆ C ∧ Disjoint r.posLits C := by
  rw [isCFalsified_def, Reach.eval_eq_false_iff]
  simp only [valOfSet_eq_true_iff, valOfSet_eq_false_iff, Finset.subset_iff, Finset.disjoint_left]

/-- Characterization of `C`-falsification for a mixed reach `(G, H)`: `G ⊆ C` and `H ∩ C = ∅`. -/
theorem Reach.isCFalsified_mixed_iff {C G H : Finset V} :
    (Reach.mixed G H).IsCFalsified C ↔ G ⊆ C ∧ H ∩ C = ∅ := by
  rw [Reach.isCFalsified_iff, Reach.negLits_mixed, Reach.posLits_mixed,
    Finset.disjoint_iff_inter_eq_empty]

/-- Characterization of `C`-falsification for a white reach `(Source, H)`: `H ∩ C = ∅`. -/
theorem Reach.isCFalsified_white_iff {C H : Finset V} :
    (Reach.white H).IsCFalsified C ↔ H ∩ C = ∅ := by
  rw [Reach.isCFalsified_iff, Reach.negLits_white, Reach.posLits_white,
    Finset.disjoint_iff_inter_eq_empty]
  simp

/-- Characterization of `C`-falsification for a black reach `(G, Sink)`: `G ⊆ C`. -/
theorem Reach.isCFalsified_black_iff {C G : Finset V} :
    (Reach.black G).IsCFalsified C ↔ G ⊆ C := by
  rw [Reach.isCFalsified_iff, Reach.negLits_black, Reach.posLits_black]
  simp

/-- The empty reach `(Source, Sink)` is `C`-falsified for every `C`. -/
theorem Reach.isCFalsified_empty (C : Finset V) :
    (Reach.empty : Reach V).IsCFalsified C := by
  simp [Reach.isCFalsified_iff]

/-- A reach whose literals lie in `U` subsumes the valuation clause `(C, U \ C)` if and only if
it is `C`-falsified. -/
theorem Reach.subsumesClause_valuation_iff_isCFalsified {C U : Finset V} {r : Reach V}
    (hr_pos : r.posLits ⊆ U) :
    r.SubsumesClause C (U \ C) ↔ r.IsCFalsified C := by
  rw [Reach.subsumesClause_iff, Reach.isCFalsified_iff]
  refine and_congr_right fun _ ↦ ?_
  rw [Finset.subset_sdiff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hr_pos, h⟩⟩

end Valuations

namespace ResolvableNetwork

section TokenDistributions

variable {V : Type*}

/-- A token distribution `C` is *black-blocked* in `N` if some black reach `(G, Sink)` in `N`
satisfies `G ⊆ C`. -/
def IsBlackBlocked (N : ResolvableNetwork V) (C : Finset V) : Prop :=
  ∃ G ∈ N.blackHeads, G ⊆ C

lemma isBlackBlocked_def (N : ResolvableNetwork V) (C : Finset V) :
    N.IsBlackBlocked C = ∃ G ∈ N.blackHeads, G ⊆ C := rfl

@[simp, grind =]
theorem isBlackBlocked_iff {N : ResolvableNetwork V} {C : Finset V} :
    N.IsBlackBlocked C ↔ ∃ G ∈ N.blackHeads, G ⊆ C := Iff.rfl

variable [DecidableEq V]

/-- The token distributions `T = DNF(W)` of a resolvable network `N`. -/
noncomputable def dnf (N : ResolvableNetwork V) : Finset (Finset V) :=
  Papers.arxiv_2609_34880.dnf N.varUniverse N.whiteTails

lemma dnf_def (N : ResolvableNetwork V) :
    N.dnf = Papers.arxiv_2609_34880.dnf N.varUniverse N.whiteTails := rfl

@[simp, grind =]
theorem mem_dnf_iff {N : ResolvableNetwork V} {C : Finset V} :
    C ∈ N.dnf ↔ N.whiteTails.IsMinimalTransversal C :=
  mem_dnf_iff_of_subset fun _ hB ↦ N.subset_varUniverse_of_mem_whiteTails hB

/-- Every token distribution `C ∈ N.dnf` is contained in `N.varUniverse`. -/
theorem subset_varUniverse_of_mem_dnf {N : ResolvableNetwork V} {C : Finset V}
    (hC : C ∈ N.dnf) : C ⊆ N.varUniverse :=
  (Papers.arxiv_2609_34880.mem_dnf_iff.mp hC).1

/-- Over a finite variable type `[Fintype V]`, `N.dnf` equals the hypergraph transversal dual
`N.whiteTails.transversalDual`. -/
theorem dnf_eq_transversalDual [Fintype V] (N : ResolvableNetwork V) :
    N.dnf = N.whiteTails.transversalDual :=
  Papers.arxiv_2609_34880.dnf_eq_transversalDual fun _ hB ↦
    N.subset_varUniverse_of_mem_whiteTails hB

/-- A token distribution `C` is *terminal* in `N` if the valuation clause `(C, U \ C)` is not
subsumed by any reach in `N`. -/
def IsTerminal (N : ResolvableNetwork V) (C : Finset V) : Prop :=
  ∀ r ∈ N.reaches, ¬ r.SubsumesClause C (N.varUniverse \ C)

lemma isTerminal_def (N : ResolvableNetwork V) (C : Finset V) :
    N.IsTerminal C = ∀ r ∈ N.reaches, ¬ r.SubsumesClause C (N.varUniverse \ C) := rfl

@[simp, grind =]
theorem isTerminal_iff {N : ResolvableNetwork V} {C : Finset V} :
    N.IsTerminal C ↔ ∀ r ∈ N.reaches, ¬ r.SubsumesClause C (N.varUniverse \ C) := Iff.rfl

/-- A token distribution `C` is *active* in `N` if it is neither terminal nor black-blocked. -/
def IsActive (N : ResolvableNetwork V) (C : Finset V) : Prop :=
  ¬ N.IsTerminal C ∧ ¬ N.IsBlackBlocked C

lemma isActive_def (N : ResolvableNetwork V) (C : Finset V) :
    N.IsActive C = (¬ N.IsTerminal C ∧ ¬ N.IsBlackBlocked C) := rfl

@[simp, grind =]
theorem isActive_iff {N : ResolvableNetwork V} {C : Finset V} :
    N.IsActive C ↔ ¬ N.IsTerminal C ∧ ¬ N.IsBlackBlocked C := Iff.rfl

private theorem posLits_subset_varUniverse {N : ResolvableNetwork V} {r : Reach V}
    (hr : r ∈ N.reaches) : r.posLits ⊆ N.varUniverse := by
  have hvalid := N.valid_of_mem_reaches r hr
  cases r with
  | mixed _ B => exact N.subset_varUniverse_of_mem_subnetworks hvalid.2.1
  | white B => exact N.subset_varUniverse_of_mem_subnetworks hvalid
  | black _ => exact Finset.empty_subset _
  | empty => exact Finset.empty_subset _

/-- `C` is terminal in `N` iff no reach in `N` is `C`-falsified. -/
theorem isTerminal_iff_forall_not_isCFalsified {N : ResolvableNetwork V} {C : Finset V} :
    N.IsTerminal C ↔ ∀ r ∈ N.reaches, ¬ r.IsCFalsified C := by
  refine forall₂_congr fun r hr ↦ ?_
  exact not_congr (Reach.subsumesClause_valuation_iff_isCFalsified
    (N.posLits_subset_varUniverse hr))

/-- If `C` is terminal in `N`, then `valOfSet C` satisfies `N`, so `N` is satisfiable. -/
theorem isSatisfiable_of_isTerminal {N : ResolvableNetwork V} {C : Finset V}
    (hC : N.IsTerminal C) : N.IsSatisfiable := by
  refine ⟨valOfSet C, eval_eq_true_iff.mpr fun r hr ↦ ?_⟩
  have hnot := (isTerminal_iff_forall_not_isCFalsified.mp hC) r hr
  rw [Reach.isCFalsified_def] at hnot
  exact Bool.eq_true_of_not_eq_false hnot

/-- A black-blocked set `C` falsifies `N` under `valOfSet C`. -/
theorem eval_valOfSet_eq_false_of_isBlackBlocked {N : ResolvableNetwork V} {C : Finset V}
    (hbb : N.IsBlackBlocked C) : N.eval (valOfSet C) = false := by
  obtain ⟨G, hG, hGC⟩ := hbb
  rw [eval_eq_false_iff]
  refine ⟨Reach.black G, mem_blackHeads_iff.mp hG, ?_⟩
  exact (Reach.isCFalsified_black_iff.mpr hGC)

/-- Terminal and black-blocked are mutually exclusive. -/
theorem not_isBlackBlocked_of_isTerminal {N : ResolvableNetwork V} {C : Finset V}
    (hterm : N.IsTerminal C) : ¬ N.IsBlackBlocked C := by
  intro hbb
  obtain ⟨G, hG, hGC⟩ := hbb
  have hnot := (isTerminal_iff_forall_not_isCFalsified.mp hterm) (.black G)
    (mem_blackHeads_iff.mp hG)
  exact hnot (Reach.isCFalsified_black_iff.mpr hGC)

/-- If every token distribution `C ∈ N.dnf` is black-blocked, then `N` is unsatisfiable. -/
theorem not_isSatisfiable_of_forall_isBlackBlocked {N : ResolvableNetwork V}
    (hall : ∀ C ∈ N.dnf, N.IsBlackBlocked C) : ¬ N.IsSatisfiable := by
  rintro ⟨α, hα⟩
  let S : Finset V := N.varUniverse.filter (fun v ↦ α v = true)
  have hStr : N.whiteTails.IsTransversal S := by
    intro B hB
    have hBeval := (eval_eq_true_iff.mp hα) (.white B) (mem_whiteTails_iff.mp hB)
    rw [Reach.eval_white_eq_true_iff] at hBeval
    obtain ⟨b, hbB, hbα⟩ := hBeval
    have hbU : b ∈ N.varUniverse := N.subset_varUniverse_of_mem_whiteTails hB hbB
    exact ⟨b, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hbU, hbα⟩, hbB⟩⟩
  obtain ⟨C, hCS, hCmin⟩ := Finset.exists_isMinimalTransversal_subset_of_isTransversal hStr
  obtain ⟨G, hG, hGC⟩ := hall C (mem_dnf_iff.mpr hCmin)
  have hGeval := (eval_eq_true_iff.mp hα) (.black G) (mem_blackHeads_iff.mp hG)
  rw [Reach.eval_black_eq_true_iff] at hGeval
  obtain ⟨a, haG, haα⟩ := hGeval
  have haS : a ∈ S := hCS (hGC haG)
  have ha_true : α a = true := (Finset.mem_filter.mp haS).2
  simp [haα] at ha_true

/-! ### 3. Section 4 Structural Lemmas -/

/-- **Lemma (No old white reach is `C`-falsified).** If `C ∈ N.dnf`, then no white reach
`(Source, B)` in `N` is `C`-falsified. -/
theorem no_white_isCFalsified {N : ResolvableNetwork V} {C : Finset V}
    (hC : C ∈ N.dnf) {B : Finset V} (hB : B ∈ N.whiteTails) :
    ¬ (Reach.white B).IsCFalsified C := by
  rw [Reach.isCFalsified_white_iff]
  have htr := isTransversal_of_mem_dnf hC B hB
  rw [Finset.inter_comm] at htr
  exact Finset.nonempty_iff_ne_empty.mp htr

/-- **Lemma (Mixed witness).** If `N` contains no empty reach `(Source, Sink)` and `C ∈ N.dnf` is
active (neither terminal nor black-blocked), then `N` contains a `C`-falsified mixed reach. -/
theorem exists_mixed_isCFalsified_of_isActive {N : ResolvableNetwork V}
    (hnoempty : Reach.empty ∉ N.reaches) {C : Finset V} (hC : C ∈ N.dnf)
    (hact : N.IsActive C) :
    ∃ G H : Finset V, Reach.mixed G H ∈ N.reaches ∧ (Reach.mixed G H).IsCFalsified C := by
  have hnot_term : ¬ N.IsTerminal C := hact.1
  rw [isTerminal_iff_forall_not_isCFalsified] at hnot_term
  push Not at hnot_term
  obtain ⟨r, hr, hrfals⟩ := hnot_term
  cases r with
  | mixed G H => exact ⟨G, H, hr, hrfals⟩
  | white B =>
    exact absurd hrfals (no_white_isCFalsified hC (mem_whiteTails_iff.mpr hr))
  | black G =>
    exfalso
    exact hact.2 ⟨G, mem_blackHeads_iff.mpr hr, Reach.isCFalsified_black_iff.mp hrfals⟩
  | empty => exact absurd hr hnoempty

end TokenDistributions

end ResolvableNetwork

end Papers.arxiv_2609_34880
