module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikoláš Janota, Joao Marques-Silva,
   "Solving QBF by Clause Selection", arXiv:2608.14274, https://arxiv.org/abs/2608.14274.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_14274.Defs
import Mathlib.Data.Finset.Powerset

/-!
# Hitting-Set Duality for MUSes, MCSes, and Two-Level QBF (`arXiv:2608.14274`)

This module formalizes Section 4.2 (`sec:others`, `main.tex:638-665`): the hitting-set duality
between minimally unsatisfiable sets (MUSes) and minimal correction sets (MCSes), and the
exact characterization of two-level PQCNF ($\forall X \exists Y.\, \phi$) as a search for a
universally selectable existential MUS / hitting set of existential MCSes.

## Main definitions

* `IsHittingSet`, `IsMinimalHittingSet`: hitting sets and minimal hitting sets of a finite
  family of finite sets.
* `IsMSS`, `IsMCS`, `IsMUS`, `allMCS`, `allMUS`: maximal satisfiable subsets, minimal
  correction sets, and minimal unsatisfiable subsets of a `ClauseSet` (`main.tex:640-644`).
* `UnivSelectable`, `ExistSat`, `IsExistMSS`, `IsExistMCS`, `IsExistMUS`: universal
  selectability and existential-part satisfiability for $\forall X \exists Y.\, \phi$.

## Main results

* `isMUS_iff_isMinimalHittingSet_mcs`, `isMCS_iff_isMinimalHittingSet_mus`: Reiter /
  Liffiton–Sakallah hitting-set duality (`main.tex:644-646`).
* `univSelectable_iff_no_complementary_univ_lits`: a subset of clauses is universally
  selectable iff no two clauses (including a clause with itself) contain complementary
  universal literals (`main.tex:656-658`).
* `twoLevel_false_tfae_hittingSet`: equivalence of falsity of $\forall X \exists Y.\, \phi$
  with existence of a universally selectable unsatisfiable subset, a universally selectable
  existential MUS, and a universally selectable hitting set of all existential MCSes
  (`main.tex:653-661`).
-/

public section

namespace Papers.arxiv_2608_14274

open Cslib.Logic.PL

section HittingSetGeneral

variable {α : Type*} [DecidableEq α]

/-- `H` is a hitting set of a finite family `F` of finite sets if `H` intersects every member. -/
def IsHittingSet (F : Finset (Finset α)) (H : Finset α) : Prop :=
  ∀ S ∈ F, (H ∩ S).Nonempty

/-- `H` is a minimal hitting set of `F` if it hits `F` and no strict subset of `H` does. -/
def IsMinimalHittingSet (F : Finset (Finset α)) (H : Finset α) : Prop :=
  IsHittingSet F H ∧ ∀ H' : Finset α, H' ⊂ H → ¬ IsHittingSet F H'

/-- Every minimal hitting set of a family of subsets of `U` is itself a subset of `U`. -/
theorem subset_of_isMinimalHittingSet {F : Finset (Finset α)} {U H : Finset α}
    (hF : ∀ S ∈ F, S ⊆ U) (hH : IsMinimalHittingSet F H) : H ⊆ U := by
  by_contra hnot
  have hsub : H ∩ U ⊂ H := Finset.ssubset_iff_subset_ne.mpr
    ⟨Finset.inter_subset_left, fun heq => hnot (heq ▸ Finset.inter_subset_right)⟩
  refine hH.2 (H ∩ U) hsub fun S hS => ?_
  obtain ⟨x, hx⟩ := hH.1 S hS
  obtain ⟨hxH, hxS⟩ := Finset.mem_inter.mp hx
  exact ⟨x, Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hxH, hF S hS hxS⟩, hxS⟩⟩

/-- Maximal subset of `U` satisfying a predicate `P`. -/
def IsMaxGood (P : Finset α → Prop) (U S : Finset α) : Prop :=
  S ⊆ U ∧ P S ∧ ∀ S' : Finset α, S' ⊆ U → S ⊂ S' → ¬ P S'

/-- Complement `K = U \ S` of a maximal good subset `S` of `U` (minimal correction set). -/
def IsMinCorr (P : Finset α → Prop) (U K : Finset α) : Prop :=
  K ⊆ U ∧ IsMaxGood P U (U \ K)

/-- Minimal subset of `U` violating `P` (minimal unsatisfiable subset). -/
def IsMinBad (P : Finset α → Prop) (U M : Finset α) : Prop :=
  M ⊆ U ∧ ¬ P M ∧ ∀ M' : Finset α, M' ⊂ M → P M'

/-- The finite family of all minimal correction sets of `P` inside `U`. -/
noncomputable def allMinCorr (P : Finset α → Prop) (U : Finset α) : Finset (Finset α) := by
  classical
  exact U.powerset.filter (IsMinCorr P U)

/-- The finite family of all minimal bad subsets of `P` inside `U`. -/
noncomputable def allMinBad (P : Finset α → Prop) (U : Finset α) : Finset (Finset α) := by
  classical
  exact U.powerset.filter (IsMinBad P U)

/-- Membership in `allMinCorr P U`. -/
theorem mem_allMinCorr {P : Finset α → Prop} {U K : Finset α} :
    K ∈ allMinCorr P U ↔ IsMinCorr P U K := by
  classical
  simp only [allMinCorr, Finset.mem_filter, Finset.mem_powerset]
  exact ⟨And.right, fun h => ⟨h.1, h⟩⟩

omit [DecidableEq α] in
/-- Membership in `allMinBad P U`. -/
theorem mem_allMinBad {P : Finset α → Prop} {U M : Finset α} :
    M ∈ allMinBad P U ↔ IsMinBad P U M := by
  classical
  simp only [allMinBad, Finset.mem_filter, Finset.mem_powerset]
  exact ⟨And.right, fun h => ⟨h.1, h⟩⟩

omit [DecidableEq α] in
/-- Every good subset `S ⊆ U` extends to a maximal good subset of `U`. -/
theorem exists_isMaxGood_superset {P : Finset α → Prop} {U S : Finset α}
    (hSU : S ⊆ U) (hS : P S) : ∃ M : Finset α, S ⊆ M ∧ IsMaxGood P U M := by
  classical
  let cands := U.powerset.filter fun T => S ⊆ T ∧ P T
  have hne : cands.Nonempty := ⟨S, Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr hSU, Finset.Subset.refl S, hS⟩⟩
  obtain ⟨M, hM, hmax⟩ := Finset.exists_max_image cands Finset.card hne
  obtain ⟨hMU, hSM, hPM⟩ := Finset.mem_filter.mp hM
  refine ⟨M, hSM, Finset.mem_powerset.mp hMU, hPM, fun M' hM'U hMM' hPM' => ?_⟩
  have hmem : M' ∈ cands := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr hM'U, hSM.trans hMM'.subset, hPM'⟩
  exact Nat.not_lt.mpr (hmax M' hmem) (Finset.card_lt_card hMM')

omit [DecidableEq α] in
/-- Every bad subset `B ⊆ U` contains a minimal bad subset of `U`. -/
theorem exists_isMinBad_subset {P : Finset α → Prop} {U B : Finset α}
    (hBU : B ⊆ U) (hB : ¬ P B) : ∃ M : Finset α, M ⊆ B ∧ IsMinBad P U M := by
  classical
  let cands := B.powerset.filter fun T => ¬ P T
  have hne : cands.Nonempty := ⟨B, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr le_rfl, hB⟩⟩
  obtain ⟨M, hM, hmin⟩ := Finset.exists_min_image cands Finset.card hne
  obtain ⟨hMB, hnotPM⟩ := Finset.mem_filter.mp hM
  have hMB' : M ⊆ B := Finset.mem_powerset.mp hMB
  refine ⟨M, hMB', hMB'.trans hBU, hnotPM, fun M' hM'M => ?_⟩
  by_contra hnotPM'
  have hmem : M' ∈ cands := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (hM'M.subset.trans hMB'), hnotPM'⟩
  exact Nat.not_lt.mpr (hmin M' hmem) (Finset.card_lt_card hM'M)

/-- Characterization of `IsMinCorr`: `K ⊆ U` is a minimal correction set iff `U \ K` is good
and no strict subset `K' ⊂ K` yields a good complement `U \ K'`. -/
theorem isMinCorr_iff {P : Finset α → Prop} {U K : Finset α} :
    IsMinCorr P U K ↔ K ⊆ U ∧ P (U \ K) ∧ ∀ K' : Finset α, K' ⊂ K → ¬ P (U \ K') := by
  constructor
  · rintro ⟨hKU, _, hP, hmax⟩
    refine ⟨hKU, hP, fun K' hK'K => hmax (U \ K') Finset.sdiff_subset ?_⟩
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.sdiff_subset_sdiff le_rfl hK'K.subset, fun heq => ?_⟩
    obtain ⟨x, hxK, hxnotK'⟩ := Finset.exists_of_ssubset hK'K
    have hxU : x ∈ U := hKU hxK
    have hx1 : x ∈ U \ K' := Finset.mem_sdiff.mpr ⟨hxU, hxnotK'⟩
    rw [← heq] at hx1
    exact (Finset.mem_sdiff.mp hx1).2 hxK
  · rintro ⟨hKU, hP, hmin⟩
    refine ⟨hKU, Finset.sdiff_subset, hP, fun S' hS'U hsub => ?_⟩
    have hK'sub : U \ S' ⊂ K := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨?_, fun heq => ?_⟩
      · intro x hx
        obtain ⟨hxU, hxnotS'⟩ := Finset.mem_sdiff.mp hx
        by_contra hxnotK
        exact hxnotS' (hsub.subset (Finset.mem_sdiff.mpr ⟨hxU, hxnotK⟩))
      · obtain ⟨x, hxS', hxnot⟩ := Finset.exists_of_ssubset hsub
        have hxK : x ∈ K := by
          by_contra hxnotK
          exact hxnot (Finset.mem_sdiff.mpr ⟨hS'U hxS', hxnotK⟩)
        rw [← heq] at hxK
        exact (Finset.mem_sdiff.mp hxK).2 hxS'
    have hS'eq : U \ (U \ S') = S' := Finset.sdiff_sdiff_eq_self hS'U
    rw [← hS'eq]
    exact hmin (U \ S') hK'sub

/-- For a hereditary predicate `P`, a subset `H ⊆ U` hits every minimal correction set iff
`H` violates `P`. -/
theorem isHittingSet_allMinCorr_iff {P : Finset α → Prop}
    (hmono : ∀ ⦃A B : Finset α⦄, A ⊆ B → P B → P A)
    {U H : Finset α} (hHU : H ⊆ U) :
    IsHittingSet (allMinCorr P U) H ↔ ¬ P H := by
  constructor
  · intro hhit hPH
    obtain ⟨M, hHM, hMax⟩ := exists_isMaxGood_superset hHU hPH
    have hKmem : U \ M ∈ allMinCorr P U := by
      rw [mem_allMinCorr]
      refine ⟨Finset.sdiff_subset, ?_⟩
      rwa [Finset.sdiff_sdiff_eq_self hMax.1]
    obtain ⟨x, hx⟩ := hhit (U \ M) hKmem
    obtain ⟨hxH, hxUM⟩ := Finset.mem_inter.mp hx
    exact (Finset.mem_sdiff.mp hxUM).2 (hHM hxH)
  · intro hnotP K hK
    rw [mem_allMinCorr] at hK
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hHsub : H ⊆ U \ K := fun x hx =>
      Finset.mem_sdiff.mpr ⟨hHU hx, fun hxK => by
        have hmem : x ∈ H ∩ K := Finset.mem_inter.mpr ⟨hx, hxK⟩
        rw [hempty] at hmem
        exact Finset.notMem_empty x hmem⟩
    exact hnotP (hmono hHsub hK.2.2.1)

/-- For a hereditary predicate `P`, a subset `K ⊆ U` hits every minimal bad set iff
`U \ K` satisfies `P`. -/
theorem isHittingSet_allMinBad_iff {P : Finset α → Prop}
    (hmono : ∀ ⦃A B : Finset α⦄, A ⊆ B → P B → P A)
    {U K : Finset α} :
    IsHittingSet (allMinBad P U) K ↔ P (U \ K) := by
  constructor
  · intro hhit
    by_contra hnotP
    obtain ⟨M, hMsub, hMin⟩ := exists_isMinBad_subset (Finset.sdiff_subset (t := K)) hnotP
    obtain ⟨x, hx⟩ := hhit M (mem_allMinBad.mpr hMin)
    obtain ⟨hxK, hxM⟩ := Finset.mem_inter.mp hx
    exact (Finset.mem_sdiff.mp (hMsub hxM)).2 hxK
  · intro hP M hM
    rw [mem_allMinBad] at hM
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hMsub : M ⊆ U \ K := fun x hx =>
      Finset.mem_sdiff.mpr ⟨hM.1 hx, fun hxK => by
        have hmem : x ∈ K ∩ M := Finset.mem_inter.mpr ⟨hxK, hx⟩
        rw [hempty] at hmem
        exact Finset.notMem_empty x hmem⟩
    exact hM.2.1 (hmono hMsub hP)

/-- Abstract hitting-set duality (direction 1): minimal bad subsets are precisely minimal
hitting sets of minimal correction sets. -/
theorem isMinBad_iff_isMinimalHittingSet_allMinCorr {P : Finset α → Prop}
    (hmono : ∀ ⦃A B : Finset α⦄, A ⊆ B → P B → P A) {U M : Finset α} :
    IsMinBad P U M ↔ IsMinimalHittingSet (allMinCorr P U) M := by
  constructor
  · rintro ⟨hMU, hnotP, hmin⟩
    refine ⟨(isHittingSet_allMinCorr_iff hmono hMU).mpr hnotP, fun M' hM'M hhit => ?_⟩
    exact (isHittingSet_allMinCorr_iff hmono (hM'M.subset.trans hMU)).mp hhit (hmin M' hM'M)
  · intro hmin
    have hMU : M ⊆ U := subset_of_isMinimalHittingSet
      (fun K hK => (mem_allMinCorr.mp hK).1) hmin
    refine ⟨hMU, (isHittingSet_allMinCorr_iff hmono hMU).mp hmin.1, fun M' hM'M => ?_⟩
    by_contra hnotP
    exact hmin.2 M' hM'M ((isHittingSet_allMinCorr_iff hmono (hM'M.subset.trans hMU)).mpr hnotP)

/-- Abstract hitting-set duality (direction 2): minimal correction sets are precisely minimal
hitting sets of minimal bad subsets. -/
theorem isMinCorr_iff_isMinimalHittingSet_allMinBad {P : Finset α → Prop}
    (hmono : ∀ ⦃A B : Finset α⦄, A ⊆ B → P B → P A) {U K : Finset α} :
    IsMinCorr P U K ↔ IsMinimalHittingSet (allMinBad P U) K := by
  rw [isMinCorr_iff]
  constructor
  · rintro ⟨_, hP, hmin⟩
    refine ⟨(isHittingSet_allMinBad_iff hmono).mpr hP, fun K' hK'K hhit => ?_⟩
    exact hmin K' hK'K ((isHittingSet_allMinBad_iff hmono).mp hhit)
  · intro hmin
    have hKU : K ⊆ U := subset_of_isMinimalHittingSet
      (fun M hM => (mem_allMinBad.mp hM).1) hmin
    refine ⟨hKU, (isHittingSet_allMinBad_iff hmono).mp hmin.1, fun K' hK'K hP => ?_⟩
    exact hmin.2 K' hK'K ((isHittingSet_allMinBad_iff hmono).mpr hP)

end HittingSetGeneral

section ClauseSetDuality

variable {V : Type*} [DecidableEq V]

omit [DecidableEq V] in
/-- Satisfiability of clause sets is hereditary (downward-closed). -/
theorem satisfiable_mono {ψ₁ ψ₂ : ClauseSet V} (h : ψ₁ ⊆ ψ₂) (hsat : ψ₂.Satisfiable) :
    ψ₁.Satisfiable := by
  obtain ⟨σ, hσ⟩ := hsat
  exact ⟨σ, fun C hC => hσ C (h hC)⟩

/-- A maximal satisfiable subset (MSS) of a CNF clause set `ψ` (`main.tex:640-642`). -/
def IsMSS (ψ S : ClauseSet V) : Prop :=
  IsMaxGood ClauseSet.Satisfiable ψ S

/-- A minimal correction set (MCS) of a CNF clause set `ψ` (`main.tex:642-643`). -/
def IsMCS (ψ K : ClauseSet V) : Prop :=
  IsMinCorr ClauseSet.Satisfiable ψ K

/-- A minimal unsatisfiable subset (MUS) of a CNF clause set `ψ` (`main.tex:643-644`). -/
def IsMUS (ψ U : ClauseSet V) : Prop :=
  IsMinBad ClauseSet.Satisfiable ψ U

/-- The finite family of all MCSes of `ψ`. -/
noncomputable def allMCS (ψ : ClauseSet V) : Finset (ClauseSet V) :=
  allMinCorr ClauseSet.Satisfiable ψ

/-- The finite family of all MUSes of `ψ`. -/
noncomputable def allMUS (ψ : ClauseSet V) : Finset (ClauseSet V) :=
  allMinBad ClauseSet.Satisfiable ψ

/-- Hitting-set duality (`main.tex:644-646`): the MUSes of `ψ` are precisely the minimal
hitting sets of the MCSes of `ψ`. -/
theorem isMUS_iff_isMinimalHittingSet_mcs (ψ U : ClauseSet V) :
    IsMUS ψ U ↔ IsMinimalHittingSet (allMCS ψ) U :=
  isMinBad_iff_isMinimalHittingSet_allMinCorr (fun _ _ h hsat => satisfiable_mono h hsat)

/-- Hitting-set duality (`main.tex:644-646`): the MCSes of `ψ` are precisely the minimal
hitting sets of the MUSes of `ψ`. -/
theorem isMCS_iff_isMinimalHittingSet_mus (ψ K : ClauseSet V) :
    IsMCS ψ K ↔ IsMinimalHittingSet (allMUS ψ) K :=
  isMinCorr_iff_isMinimalHittingSet_allMinBad (fun _ _ h hsat => satisfiable_mono h hsat)

end ClauseSetDuality

section TwoLevelHittingSet

variable {V : Type*} [DecidableEq V]

/-- A set of clauses `S` is universally selectable with respect to universal variables `X` if
some assignment to `X` falsifies every universal literal in every clause of `S`
(`main.tex:282-283`, `main.tex:655-658`). -/
def UnivSelectable (X : Finset V) (S : ClauseSet V) : Prop :=
  ∃ τ : V → Bool, ∀ C ∈ S, ∀ l ∈ C, l.1 ∈ X → τ l.1 ≠ l.2

omit [DecidableEq V] in
/-- Characterization of `UnivSelectable`. -/
theorem univSelectable_iff (X : Finset V) (S : ClauseSet V) :
    UnivSelectable X S ↔ ∃ τ : V → Bool, ∀ C ∈ S, ∀ l ∈ C, l.1 ∈ X → τ l.1 ≠ l.2 := by rfl

omit [DecidableEq V] in
/-- Universal selectability is downward-closed. -/
theorem univSelectable_mono {X : Finset V} {S₁ S₂ : ClauseSet V} (hsub : S₁ ⊆ S₂)
    (h : UnivSelectable X S₂) : UnivSelectable X S₁ := by
  obtain ⟨τ, hτ⟩ := h
  exact ⟨τ, fun C hC => hτ C (hsub hC)⟩

omit [DecidableEq V] in
/-- Universal selectability characterization (`main.tex:657-658`): a clause subset `S` is
universally selectable iff no two clauses in `S` (including a clause with itself) contain
complementary universal literals $y \in C_1, \neg y \in C_2$. -/
theorem univSelectable_iff_no_complementary_univ_lits (X : Finset V) (S : ClauseSet V) :
    UnivSelectable X S ↔
      ∀ C₁ ∈ S, ∀ C₂ ∈ S, ∀ l ∈ C₁, l.1 ∈ X → (l.1, !l.2) ∉ C₂ := by
  classical
  constructor
  · rintro ⟨τ, hτ⟩ C₁ hC₁ C₂ hC₂ l hl₁ hlX hneg
    have h1 := hτ C₁ hC₁ l hl₁ hlX
    have h2 := hτ C₂ hC₂ (l.1, !l.2) hneg hlX
    cases hval : τ l.1 <;> cases hl2 : l.2 <;> simp_all
  · intro hcompat
    let τ : V → Bool := fun v => if ∃ C ∈ S, (v, true) ∈ C then false else true
    refine ⟨τ, fun C hC l hl hlX => ?_⟩
    rcases l with ⟨v, b⟩
    cases b with
    | true =>
      have hex : ∃ D ∈ S, (v, true) ∈ D := ⟨C, hC, hl⟩
      simp [τ, hex]
    | false =>
      have hno : ¬ ∃ D ∈ S, (v, true) ∈ D := by
        rintro ⟨D, hD, hpos⟩
        exact hcompat C hC D hD (v, false) hl hlX hpos
      simp [τ, hno]

/-- A set of clauses `S` is existentially satisfiable over `Y` if some assignment to `Y`
satisfies at least one `Y`-literal in every clause of `S`. -/
def ExistSat (Y : Finset V) (S : ClauseSet V) : Prop :=
  ∃ μ : V → Bool, ∀ C ∈ S, ∃ l ∈ C, l.1 ∈ Y ∧ μ l.1 = l.2

omit [DecidableEq V] in
/-- Characterization of `ExistSat`. -/
theorem existSat_iff (Y : Finset V) (S : ClauseSet V) :
    ExistSat Y S ↔ ∃ μ : V → Bool, ∀ C ∈ S, ∃ l ∈ C, l.1 ∈ Y ∧ μ l.1 = l.2 := by rfl

omit [DecidableEq V] in
/-- `ExistSat Y` is hereditary (downward-closed). -/
theorem existSat_mono {Y : Finset V} {S₁ S₂ : ClauseSet V} (h : S₁ ⊆ S₂)
    (hsat : ExistSat Y S₂) : ExistSat Y S₁ := by
  obtain ⟨μ, hμ⟩ := hsat
  exact ⟨μ, fun C hC => hμ C (h hC)⟩

/-- `ExistSat Y S` agrees with satisfiability of the existential projection `{C|_Y | C ∈ S}`. -/
theorem existSat_iff_proj_satisfiable (Y : Finset V) (S : ClauseSet V) :
    ExistSat Y S ↔ ClauseSet.Satisfiable (S.image fun C => C.filter fun l => l.1 ∈ Y) := by
  unfold ExistSat ClauseSet.Satisfiable
  refine exists_congr fun μ => ?_
  rw [ClauseSet.sat_image_iff]
  refine forall₂_congr fun C _ => ?_
  simp only [Finset.mem_filter, and_assoc]

/-- Existential maximal satisfiable subset of `φ`. -/
def IsExistMSS (Y : Finset V) (φ S : ClauseSet V) : Prop :=
  IsMaxGood (ExistSat Y) φ S

/-- Existential minimal correction set of `φ`. -/
def IsExistMCS (Y : Finset V) (φ K : ClauseSet V) : Prop :=
  IsMinCorr (ExistSat Y) φ K

/-- Existential minimal unsatisfiable subset of `φ`. -/
def IsExistMUS (Y : Finset V) (φ U : ClauseSet V) : Prop :=
  IsMinBad (ExistSat Y) φ U

/-- Family of all existential MCSes of `φ`. -/
noncomputable def allExistMCS (Y : Finset V) (φ : ClauseSet V) : Finset (ClauseSet V) :=
  allMinCorr (ExistSat Y) φ

/-- Family of all existential MUSes of `φ`. -/
noncomputable def allExistMUS (Y : Finset V) (φ : ClauseSet V) : Finset (ClauseSet V) :=
  allMinBad (ExistSat Y) φ

/-- The two-level PQCNF $\forall X \exists Y.\, \phi$ (`main.tex:257`). -/
def twoLevelPQCNF (X Y : Finset V) (φ : ClauseSet V) : PQCNF V :=
  ⟨[⟨.forall_, X⟩, ⟨.exists_, Y⟩], φ⟩

/-- Basic 2QBF semantics (`main.tex:257-266`): $\forall X \exists Y.\, \phi$ is true iff for
every assignment $\tau$ to $X$, the restricted CNF $\phi|_\tau$ is satisfiable. -/
theorem twoLevelPQCNF_isTrue_iff_forall_restrict_sat {X Y : Finset V} {φ : ClauseSet V}
    (hdisj : Disjoint X Y) (hclosed : clauseSetVars φ ⊆ X ∪ Y) :
    (twoLevelPQCNF X Y φ).IsTrue ↔ ∀ τ : V → Bool, (restrictOn X τ φ).Satisfiable := by
  rw [PQCNF.isTrue_iff_evalBlocks]
  simp only [twoLevelPQCNF, PQCNF.evalBlocks_cons_forall, PQCNF.evalBlocks_cons_exists,
    PQCNF.evalBlocks_nil]
  constructor
  · intro h τ
    let τ' : V → Bool := fun v => if v ∈ X then τ v else false
    have hagree : ∀ x ∉ X, τ' x = false := fun x hx => by simp [τ', hx]
    obtain ⟨σ, hσagree, hσsat⟩ := h τ' hagree
    rw [satisfiable_restrictOn_iff]
    refine ⟨σ, fun v hvX => ?_, hσsat⟩
    have hvnotY : v ∉ Y := Finset.disjoint_left.mp hdisj hvX
    rw [hσagree v hvnotY]
    simp [τ', hvX]
  · intro hall τ _
    obtain ⟨σ, hσagree, hσsat⟩ := (satisfiable_restrictOn_iff X τ φ).mp (hall τ)
    let σ' : V → Bool := fun v => if v ∈ Y then σ v else τ v
    refine ⟨σ', fun v hvnotY => by simp [σ', hvnotY], ?_⟩
    refine (sat_congr fun v hv => ?_).mp hσsat
    have hmem := hclosed hv
    rcases Finset.mem_union.mp hmem with hvX | hvY
    · have hvnotY : v ∉ Y := Finset.disjoint_left.mp hdisj hvX
      simp [σ', hvnotY, hσagree v hvX]
    · simp [σ', hvY]

/-- Link between 2QBF falsity and universally selectable unsatisfiable subsets, existential
MUSes, and hitting sets of existential MCSes (`main.tex:653-661`). -/
theorem twoLevel_not_isTrue_iff_univSelectable_existMUS {X Y : Finset V} {φ : ClauseSet V}
    (hdisj : Disjoint X Y) (hclosed : clauseSetVars φ ⊆ X ∪ Y) :
    (¬ (twoLevelPQCNF X Y φ).IsTrue ↔
      ∃ S : ClauseSet V, S ⊆ φ ∧ UnivSelectable X S ∧ ¬ ExistSat Y S) ∧
    ((∃ S : ClauseSet V, S ⊆ φ ∧ UnivSelectable X S ∧ ¬ ExistSat Y S) ↔
      ∃ U : ClauseSet V, U ⊆ φ ∧ UnivSelectable X U ∧ IsExistMUS Y φ U) ∧
    ((∃ S : ClauseSet V, S ⊆ φ ∧ UnivSelectable X S ∧ ¬ ExistSat Y S) ↔
      ∃ S : ClauseSet V, S ⊆ φ ∧ UnivSelectable X S ∧ IsHittingSet (allExistMCS Y φ) S) := by
  have h1 : ¬ (twoLevelPQCNF X Y φ).IsTrue ↔
      ∃ S : ClauseSet V, S ⊆ φ ∧ UnivSelectable X S ∧ ¬ ExistSat Y S := by
    rw [twoLevelPQCNF_isTrue_iff_forall_restrict_sat hdisj hclosed]
    push Not
    constructor
    · rintro ⟨τ, hunsat⟩
      let S := φ.filter fun C => ∀ l ∈ C, l.1 ∈ X → τ l.1 ≠ l.2
      refine ⟨S, Finset.filter_subset _ φ, ⟨τ, fun C hC => (Finset.mem_filter.mp hC).2⟩, ?_⟩
      rintro ⟨μ, hμ⟩
      refine hunsat ((satisfiable_restrictOn_iff X τ φ).mpr ?_)
      refine ⟨fun v => if v ∈ X then τ v else μ v, fun v hv => by simp [hv], fun C hC => ?_⟩
      by_cases hsatX : ∃ l ∈ C, l.1 ∈ X ∧ τ l.1 = l.2
      · obtain ⟨l, hl, hlX, hτ⟩ := hsatX
        exact ⟨l, hl, by simp [hlX, hτ]⟩
      · have hCS : C ∈ S := Finset.mem_filter.mpr ⟨hC, fun l hl hlX hτ => hsatX ⟨l, hl, hlX, hτ⟩⟩
        obtain ⟨l, hl, hlY, hμl⟩ := hμ C hCS
        have hlnotX : l.1 ∉ X := Finset.disjoint_right.mp hdisj hlY
        exact ⟨l, hl, by simp [hlnotX, hμl]⟩
    · rintro ⟨S, hSsub, ⟨τ, hτ⟩, hnotSat⟩
      refine ⟨τ, fun hsat => hnotSat ?_⟩
      obtain ⟨σ, hσagree, hσsat⟩ := (satisfiable_restrictOn_iff X τ φ).mp hsat
      refine ⟨σ, fun C hCS => ?_⟩
      obtain ⟨l, hl, hσl⟩ := hσsat C (hSsub hCS)
      have hmem := hclosed (mem_clauseSetVars.mpr ⟨C, hSsub hCS, l.2, hl⟩)
      rcases Finset.mem_union.mp hmem with hlX | hlY
      · rw [hσagree l.1 hlX] at hσl
        exact absurd hσl (hτ C hCS l hl hlX)
      · exact ⟨l, hl, hlY, hσl⟩
  have h2 : (∃ S : ClauseSet V, S ⊆ φ ∧ UnivSelectable X S ∧ ¬ ExistSat Y S) ↔
      ∃ U : ClauseSet V, U ⊆ φ ∧ UnivSelectable X U ∧ IsExistMUS Y φ U := by
    constructor
    · rintro ⟨S, hSsub, hsel, hnotSat⟩
      obtain ⟨U, hUS, hMUS⟩ := exists_isMinBad_subset hSsub hnotSat
      exact ⟨U, hMUS.1, univSelectable_mono hUS hsel, hMUS⟩
    · rintro ⟨U, hUsub, hsel, hMUS⟩
      exact ⟨U, hUsub, hsel, hMUS.2.1⟩
  have h3 : (∃ S : ClauseSet V, S ⊆ φ ∧ UnivSelectable X S ∧ ¬ ExistSat Y S) ↔
      ∃ S : ClauseSet V, S ⊆ φ ∧ UnivSelectable X S ∧ IsHittingSet (allExistMCS Y φ) S := by
    refine exists_congr fun S => and_congr_right fun hSsub => and_congr_right fun _ => ?_
    exact (isHittingSet_allMinCorr_iff (fun _ _ h hs => existSat_mono h hs) hSsub).symm
  exact ⟨h1, h2, h3⟩

/-- Every blocking complement `φ \ S'` formed from an existential model `μ` in Algorithm 1
contains an existential MCS of `φ` (`main.tex:658-660`). -/
theorem exists_existMCS_subset_compl_of_model (Y : Finset V) (φ : ClauseSet V) (μ : V → Bool) :
    let S' := φ.filter fun C => ∃ l ∈ C, l.1 ∈ Y ∧ μ l.1 = l.2
    ∃ K : ClauseSet V, IsExistMCS Y φ K ∧ K ⊆ φ \ S' := by
  intro S'
  have hsub : S' ⊆ φ := Finset.filter_subset _ φ
  have hsat : ExistSat Y S' := ⟨μ, fun C hC => (Finset.mem_filter.mp hC).2⟩
  obtain ⟨M, hS'M, hMax⟩ := exists_isMaxGood_superset hsub hsat
  refine ⟨φ \ M, ⟨Finset.sdiff_subset, ?_⟩, Finset.sdiff_subset_sdiff le_rfl hS'M⟩
  rwa [Finset.sdiff_sdiff_eq_self hMax.1]

end TwoLevelHittingSet

end Papers.arxiv_2608_14274

end
