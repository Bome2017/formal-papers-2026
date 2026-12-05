module

/- Source paper attribution (adapted work):
   Adapted from: Siqiao Li, Mahnam Saeednia, Patrick Stokkink,
   "Dominance-Based Feasibility Inference for Packing-Constrained Pickup and Delivery Problems",
   arXiv:2606.25970 (2026), https://arxiv.org/abs/2606.25970.
   Copyright (c) 2026 Siqiao Li, Mahnam Saeednia, Patrick Stokkink, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5
   of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted from the source
   preprint; no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2606_25970.RouteFeasibility
public import Papers.arxiv_2606_25970.Dominance
public import Papers.arxiv_2606_25970.SearchTree

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Hierarchical Packing-Feasibility Verification Framework (`arXiv:2606.25970`)

Formalization of Algorithm 1 (`alg:feasibility_check`, Section 4.1.2) and repository admission
gating (Section 5.2) of Siqiao Li, Mahnam Saeednia, and Patrick Stokkink, *Dominance-Based
Feasibility Inference for Packing-Constrained Pickup and Delivery Problems* (`arXiv:2606.25970`,
`1main.tex`), connecting sequential SOPP route verification
(`RouteFeasibility`), sequence-aware dominance and descriptor retrieval (`Dominance`,
`Acceleration`), and the OPM search tree (`SearchTree`).

## Main declarations

- **Verified SOPP repository & updates**: `SOPPState`, `SOPPState.IsValid`, `SOPPState.totalArea`,
  `SOPPState.maxSide`, `SOPPState.maxItemArea`, `SOPPState.ofRouteSOPP`,
  `SOPPState.ofRouteSOPP_isValid`, `IsVerifiedRepo`, `insertSOPP`, `insertSOPPIfAdmitted`,
  `IsVerifiedRepo.insertSOPP`, `IsVerifiedRepo.insertSOPPIfAdmitted`, `repoRetrievedCandidates`,
  `mem_repoRetrievedCandidates_of_dominates`.
- **Search-tree-to-dominance bridge**: `exists_bimonotone_plan_of_searchTree`,
  `isDominatedBy_of_searchTree`, `isDominatedBy_comm_orders`.
- **Single-SOPP hierarchical verification & exactness**: `PassesAreaPrescreen`,
  `not_isSOPPPackingFeasible_of_not_passesAreaPrescreen`, `CertifiedByMOS`,
  `CertifiedByMOS.isSOPPPackingPlan`, `CertifiedByDominance`,
  `CertifiedByDominance.isSOPPPackingPlan`, `CertifiedByDominance.exists_isDominatedBy`,
  `CertifiedByDominance.exists_mem_repoRetrievedCandidates`, `certifiedByDominance_of_searchTree`,
  `CertifiedByExactCP`, `IsHierarchicallyCertifiedPlan`, `IsHierarchicallyVerifiedSOPP`,
  `isHierarchicallyVerifiedSOPP_sound`, `isHierarchicallyVerifiedSOPP_iff`,
  `HierarchicalSOPPOutcome`, `HierarchicalSOPPOutcome.isFeasible`, `hierarchicalVerifySOPP`,
  `hierarchicalVerifySOPPDomFirst`, `hierarchicalVerifySOPP_isFeasible_eq_domFirst`,
  `hierarchicalVerifySOPP_exact`.
- **Route-level hierarchical soundness**: `IsHierarchicalRouteTrace`, `hierarchical_route_sound`,
  `IsHierarchicalRouteTrace.isRoutePackingFeasible`, `IsMOSRouteTrace.isHierarchicalRouteTrace`,
  `IsHierarchicalDynamicTrace`, `IsHierarchicalDynamicTrace.repo_subset`,
  `IsHierarchicalDynamicTrace.isVerifiedRepo`,
  `IsHierarchicalDynamicTrace.isRoutePackingFeasible`.
- **Concrete end-to-end Stage 2 dominance & dynamic Algorithm 1 witnesses**: `witnessRefSOPPState`,
  `witnessQuerySOPPState`, `witnessVerifiedRepo`, `witnessVerifiedRepo_isVerifiedRepo`,
  `witnessVerifiedRepo_mem_retrievedCandidates`, `hierWitnessInstance`, `hierWitnessRoute`,
  `hierWitness_certifiedByDominance`, `hierWitness_verifyDomFirst_eq`,
  `hierWitness_isRoutePackingFeasible`, `hierWitness_dynamicTrace`,
  `witnessRoute_dynamicTrace_from_empty`, `witnessVerifiedRepo_insert_admitted`.

## Source correspondence

- `1main.tex` `\label{sec:alg_ver_hier}` & Algorithm 1 (`\label{alg:feasibility_check}`, lines
  182--209): `SOPPState`, `IsVerifiedRepo`, `insertSOPP`, `PassesAreaPrescreen`, `CertifiedByMOS`,
  `CertifiedByDominance`, `CertifiedByExactCP`, `IsHierarchicallyCertifiedPlan`,
  `IsHierarchicallyVerifiedSOPP`, `HierarchicalSOPPOutcome`, `hierarchicalVerifySOPP`,
  `hierarchicalVerifySOPPDomFirst`, `hierarchicalVerifySOPP_isFeasible_eq_domFirst`,
  `hierarchicalVerifySOPP_exact`, `IsHierarchicalRouteTrace`, `hierarchical_route_sound`,
  `IsHierarchicalDynamicTrace`, `IsHierarchicalDynamicTrace.isVerifiedRepo`,
  `IsHierarchicalDynamicTrace.isRoutePackingFeasible`.
- `1main.tex` `\label{sec:opm_tree}`--`\label{sec:tree_cut}` (lines 268--362):
  `exists_bimonotone_plan_of_searchTree`, `isDominatedBy_of_searchTree`,
  `certifiedByDominance_of_searchTree`.
- `1main.tex` `\label{sec:strategies_descriptor}`--`\label{sec:strategies_threshold}` (lines
  367--383): `repoRetrievedCandidates`, `mem_repoRetrievedCandidates_of_dominates`,
  `insertSOPPIfAdmitted`, `IsVerifiedRepo.insertSOPPIfAdmitted`.

## Formalization Notes

None.
-/

@[expose] public section

namespace PackingPDP

/-! ### 1. Verified SOPP Repository and Update Preservation -/

section VerifiedRepository

/-- Pure data record of a verified SOPP packing state with `n` items in `trunk`, equipped with
reverse-pickup permutation `ordIp`, delivery-order permutation `ordId`, and packing plan `plan`. -/
@[ext] structure SOPPState (n : ℕ) where
  /-- Vehicle trunk dimensions for the SOPP. -/
  trunk : RectBin
  /-- Dimensions of the `n` onboard items. -/
  item : Fin n → RectItem
  /-- Reverse-pickup indexing permutation (`0` loaded last, `n - 1` loaded first). -/
  ordIp : Equiv.Perm (Fin n)
  /-- Delivery-order indexing permutation (`0` delivered first, `n - 1` delivered last). -/
  ordId : Equiv.Perm (Fin n)
  /-- Reference packing placement for each item. -/
  plan : Fin n → Placement

/-- Packing validity of an `SOPPState`: geometric feasibility (P1)--(P2) together with pickup-side
(NR-p) and delivery-side (NR-d) rear-end accessibility. -/
def SOPPState.IsValid {n : ℕ} (s : SOPPState n) : Prop :=
  IsGeomFeasibleOn s.trunk s.item Finset.univ s.plan ∧
    SatisfiesNR s.item Finset.univ (orderRel s.ordIp) s.plan ∧
    SatisfiesNR s.item Finset.univ (orderRel s.ordId) s.plan
theorem SOPPState.isValid_def {n : ℕ} (s : SOPPState n) :
    s.IsValid = (IsGeomFeasibleOn s.trunk s.item Finset.univ s.plan ∧
      SatisfiesNR s.item Finset.univ (orderRel s.ordIp) s.plan ∧
      SatisfiesNR s.item Finset.univ (orderRel s.ordId) s.plan) := rfl
@[simp, grind =] theorem SOPPState.isValid_iff {n : ℕ} {s : SOPPState n} :
    s.IsValid ↔ IsGeomFeasibleOn s.trunk s.item Finset.univ s.plan ∧
      SatisfiesNR s.item Finset.univ (orderRel s.ordIp) s.plan ∧
      SatisfiesNR s.item Finset.univ (orderRel s.ordId) s.plan := Iff.rfl

/-- Total item area descriptor `A(s)` of an `SOPPState`. -/
noncomputable def SOPPState.totalArea {n : ℕ} (s : SOPPState n) : ℝ :=
  soppTotalArea s.item Finset.univ
theorem SOPPState.totalArea_def {n : ℕ} (s : SOPPState n) :
    s.totalArea = soppTotalArea s.item Finset.univ := rfl
@[simp, grind =] theorem SOPPState.totalArea_apply {n : ℕ} (s : SOPPState n) :
    s.totalArea = ∑ i : Fin n, (s.item i).area := by simp [SOPPState.totalArea_def]

/-- Maximum item side-length descriptor `S(s)` of an `SOPPState`. -/
noncomputable def SOPPState.maxSide {n : ℕ} (s : SOPPState n) : ℝ :=
  soppMaxSide s.item Finset.univ
theorem SOPPState.maxSide_def {n : ℕ} (s : SOPPState n) :
    s.maxSide = soppMaxSide s.item Finset.univ := rfl
@[simp, grind =] theorem SOPPState.maxSide_apply {n : ℕ} (s : SOPPState n) :
    s.maxSide = soppMaxSide s.item Finset.univ := rfl

/-- Maximum single-item area descriptor `M(s)` of an `SOPPState`. -/
noncomputable def SOPPState.maxItemArea {n : ℕ} (s : SOPPState n) : ℝ :=
  soppMaxItemArea s.item Finset.univ
theorem SOPPState.maxItemArea_def {n : ℕ} (s : SOPPState n) :
    s.maxItemArea = soppMaxItemArea s.item Finset.univ := rfl
@[simp, grind =] theorem SOPPState.maxItemArea_apply {n : ℕ} (s : SOPPState n) :
    s.maxItemArea = soppMaxItemArea s.item Finset.univ := rfl

private lemma soppTotalArea_comp_perm {n : ℕ} (item : Fin n → RectItem) (σ : Equiv.Perm (Fin n)) :
    soppTotalArea (item ∘ σ) Finset.univ = soppTotalArea item Finset.univ :=
  soppTotalArea_reindex item (σ.trans (Equiv.subtypeUnivEquiv Finset.mem_univ).symm)

private lemma soppMaxSide_comp_perm {n : ℕ} (item : Fin n → RectItem) (σ : Equiv.Perm (Fin n)) :
    soppMaxSide (item ∘ σ) Finset.univ = soppMaxSide item Finset.univ :=
  soppMaxSide_reindex item (σ.trans (Equiv.subtypeUnivEquiv Finset.mem_univ).symm)

private lemma soppMaxItemArea_comp_perm {n : ℕ} (item : Fin n → RectItem)
    (σ : Equiv.Perm (Fin n)) :
    soppMaxItemArea (item ∘ σ) Finset.univ = soppMaxItemArea item Finset.univ :=
  soppMaxItemArea_reindex item (σ.trans (Equiv.subtypeUnivEquiv Finset.mem_univ).symm)

/-- Construct an `SOPPState` representing the SOPP at route arc `ℓ` under placement plan `π`,
indexed in canonical reverse-pickup order via `soppNRPEquiv` and delivery order via
`soppNRDEquiv`. -/
noncomputable def SOPPState.ofRouteSOPP {N R : Type*} {inst : PDPInstance N R} {κ : List N}
    {S : Finset R} (hwf : inst.IsWellFormed) (hS : ServesRequestsOnce inst κ S) (ℓ : ℕ)
    (π : R → Placement) : SOPPState (soppAt inst κ S ℓ).card where
  trunk := inst.trunk
  item := fun u ↦ inst.item (soppNRPEquiv hwf hS ℓ u).1
  ordIp := Equiv.refl _
  ordId := (soppNRDEquiv hwf hS ℓ).trans (soppNRPEquiv hwf hS ℓ).symm
  plan := fun u ↦ π (soppNRPEquiv hwf hS ℓ u).1
theorem SOPPState.ofRouteSOPP_def {N R : Type*} {inst : PDPInstance N R} {κ : List N}
    {S : Finset R} (hwf : inst.IsWellFormed) (hS : ServesRequestsOnce inst κ S) (ℓ : ℕ)
    (π : R → Placement) :
    SOPPState.ofRouteSOPP hwf hS ℓ π =
      { trunk := inst.trunk
        item := fun u ↦ inst.item (soppNRPEquiv hwf hS ℓ u).1
        ordIp := Equiv.refl _
        ordId := (soppNRDEquiv hwf hS ℓ).trans (soppNRPEquiv hwf hS ℓ).symm
        plan := fun u ↦ π (soppNRPEquiv hwf hS ℓ u).1 } := rfl
@[simp, grind =] theorem SOPPState.ofRouteSOPP_trunk {N R : Type*} {inst : PDPInstance N R}
    {κ : List N} {S : Finset R} (hwf : inst.IsWellFormed) (hS : ServesRequestsOnce inst κ S)
    (ℓ : ℕ) (π : R → Placement) : (SOPPState.ofRouteSOPP hwf hS ℓ π).trunk = inst.trunk := rfl

/-- Total-area descriptor equality between `SOPPState.ofRouteSOPP` and `soppAt`. -/
theorem SOPPState.ofRouteSOPP_totalArea {N R : Type*} {inst : PDPInstance N R} {κ : List N}
    {S : Finset R} (hwf : inst.IsWellFormed) (hS : ServesRequestsOnce inst κ S) (ℓ : ℕ)
    (π : R → Placement) :
    (SOPPState.ofRouteSOPP hwf hS ℓ π).totalArea = soppTotalArea inst.item (soppAt inst κ S ℓ) :=
  soppTotalArea_reindex inst.item (soppNRPEquiv hwf hS ℓ)

/-- Maximum-side descriptor equality between `SOPPState.ofRouteSOPP` and `soppAt`. -/
theorem SOPPState.ofRouteSOPP_maxSide {N R : Type*} {inst : PDPInstance N R} {κ : List N}
    {S : Finset R} (hwf : inst.IsWellFormed) (hS : ServesRequestsOnce inst κ S) (ℓ : ℕ)
    (π : R → Placement) :
    (SOPPState.ofRouteSOPP hwf hS ℓ π).maxSide = soppMaxSide inst.item (soppAt inst κ S ℓ) :=
  soppMaxSide_reindex inst.item (soppNRPEquiv hwf hS ℓ)

/-- Maximum-item-area descriptor equality between `SOPPState.ofRouteSOPP` and `soppAt`. -/
theorem SOPPState.ofRouteSOPP_maxItemArea {N R : Type*} {inst : PDPInstance N R} {κ : List N}
    {S : Finset R} (hwf : inst.IsWellFormed) (hS : ServesRequestsOnce inst κ S) (ℓ : ℕ)
    (π : R → Placement) :
    (SOPPState.ofRouteSOPP hwf hS ℓ π).maxItemArea =
      soppMaxItemArea inst.item (soppAt inst κ S ℓ) :=
  soppMaxItemArea_reindex inst.item (soppNRPEquiv hwf hS ℓ)

/-- Any valid route SOPP packing plan yields a valid `SOPPState` via `SOPPState.ofRouteSOPP`. -/
theorem SOPPState.ofRouteSOPP_isValid {N R : Type*} {inst : PDPInstance N R} {κ : List N}
    {S : Finset R} (hwf : inst.IsWellFormed) (hS : ServesRequestsOnce inst κ S) {ℓ : ℕ}
    {π : R → Placement} (hplan : IsSOPPPackingPlan inst κ S ℓ π) :
    (SOPPState.ofRouteSOPP hwf hS ℓ π).IsValid := by
  let ordJp := soppNRPEquiv hwf hS ℓ
  let ordJd := soppNRDEquiv hwf hS ℓ
  refine ⟨⟨fun u _ ↦ hplan.1.1 (ordJp u).1 (ordJp u).2, fun u _ v _ hne ↦ ?_⟩,
    fun u _ v _ hrel ↦ ?_, fun u _ v _ hrel ↦ ?_⟩
  · exact hplan.1.2 (ordJp u).1 (ordJp u).2 (ordJp v).1 (ordJp v).2
      (fun h ↦ hne (ordJp.injective (Subtype.ext h)))
  · exact hplan.2.1 (ordJp u).1 (ordJp u).2 (ordJp v).1 (ordJp v).2
      (soppNRPEquiv_nrpRel hwf hS ℓ hrel)
  · have hlt : ordJd.symm (ordJp u) < ordJd.symm (ordJp v) := hrel
    have hnrd := soppNRDEquiv_nrdRel hwf hS ℓ hlt
    simp only [ordJd, Equiv.apply_symm_apply] at hnrd
    exact hplan.2.2 (ordJp u).1 (ordJp u).2 (ordJp v).1 (ordJp v).2 hnrd

/-- Repository soundness invariant for a verified SOPP repository `repo` in vehicle trunk `B`:
every stored entry has trunk `B` and satisfies `SOPPState.IsValid`. -/
def IsVerifiedRepo (B : RectBin) (repo : Finset (Σ n, SOPPState n)) : Prop :=
  ∀ e ∈ repo, e.2.trunk = B ∧ e.2.IsValid
theorem isVerifiedRepo_def (B : RectBin) (repo : Finset (Σ n, SOPPState n)) :
    IsVerifiedRepo B repo = (∀ e ∈ repo, e.2.trunk = B ∧ e.2.IsValid) := rfl
@[simp, grind =] theorem isVerifiedRepo_iff {B : RectBin} {repo : Finset (Σ n, SOPPState n)} :
    IsVerifiedRepo B repo ↔ ∀ e ∈ repo, e.2.trunk = B ∧ e.2.IsValid := Iff.rfl

/-- The empty repository is verified for any vehicle trunk `B`. -/
theorem isVerifiedRepo_empty (B : RectBin) : IsVerifiedRepo B ∅ := fun _ h ↦
  absurd h (Finset.notMem_empty _)

/-- Unconditional repository insertion `\bar\Psi ← \bar\Psi ∪ {e}` (Algorithm 1, line 13). -/
noncomputable def insertSOPP (repo : Finset (Σ n, SOPPState n)) (e : Σ n, SOPPState n) :
    Finset (Σ n, SOPPState n) := by
  classical exact insert e repo
theorem insertSOPP_def (repo : Finset (Σ n, SOPPState n)) (e : Σ n, SOPPState n) :
    insertSOPP repo e = (by classical exact insert e repo) := rfl
@[simp, grind =] theorem mem_insertSOPP_iff {repo : Finset (Σ n, SOPPState n)}
    {e x : Σ n, SOPPState n} : x ∈ insertSOPP repo e ↔ x = e ∨ x ∈ repo := by
  classical simp [insertSOPP_def]

/-- `insertSOPP` never removes existing repository entries. -/
theorem subset_insertSOPP (repo : Finset (Σ n, SOPPState n)) (e : Σ n, SOPPState n) :
    repo ⊆ insertSOPP repo e := fun _ hx ↦ mem_insertSOPP_iff.mpr (Or.inr hx)

/-- Repository soundness preservation under unconditional insertion (Algorithm 1, line 13). -/
theorem IsVerifiedRepo.insertSOPP {B : RectBin} {repo : Finset (Σ n, SOPPState n)}
    {e : Σ n, SOPPState n} (hrepo : IsVerifiedRepo B repo)
    (htrunk : e.2.trunk = B) (hvalid : e.2.IsValid) :
    IsVerifiedRepo B (insertSOPP repo e) := by
  intro x hx
  rcases mem_insertSOPP_iff.mp hx with rfl | hx'
  · exact ⟨htrunk, hvalid⟩
  · exact hrepo x hx'

/-- Entry-threshold-gated repository insertion (§5.2): inserts `e` into `repo` if and only if
`admittedToRepo branchCount entryThresh` holds. -/
noncomputable def insertSOPPIfAdmitted (repo : Finset (Σ n, SOPPState n))
    (e : Σ n, SOPPState n) (branchCount entryThresh : ℕ) : Finset (Σ n, SOPPState n) := by
  classical exact if admittedToRepo branchCount entryThresh then insertSOPP repo e else repo
theorem insertSOPPIfAdmitted_def (repo : Finset (Σ n, SOPPState n))
    (e : Σ n, SOPPState n) (branchCount entryThresh : ℕ) :
    insertSOPPIfAdmitted repo e branchCount entryThresh = (by
      classical exact if admittedToRepo branchCount entryThresh
        then insertSOPP repo e else repo) := rfl

/-- Evaluation of `PackingPDP.insertSOPPIfAdmitted` when `admittedToRepo` holds. -/
theorem insertSOPPIfAdmitted_of_admitted (repo : Finset (Σ n, SOPPState n))
    (e : Σ n, SOPPState n) {branchCount entryThresh : ℕ}
    (hadm : admittedToRepo branchCount entryThresh) :
    insertSOPPIfAdmitted repo e branchCount entryThresh = insertSOPP repo e := by
  rw [insertSOPPIfAdmitted_def]
  split_ifs
  rfl

/-- Evaluation of `PackingPDP.insertSOPPIfAdmitted` when `admittedToRepo` fails. -/
theorem insertSOPPIfAdmitted_of_not_admitted (repo : Finset (Σ n, SOPPState n))
    (e : Σ n, SOPPState n) {branchCount entryThresh : ℕ}
    (hnadm : ¬ admittedToRepo branchCount entryThresh) :
    insertSOPPIfAdmitted repo e branchCount entryThresh = repo := by
  rw [insertSOPPIfAdmitted_def]
  split_ifs
  rfl

/-- `insertSOPPIfAdmitted` never removes existing repository entries. -/
theorem subset_insertSOPPIfAdmitted (repo : Finset (Σ n, SOPPState n))
    (e : Σ n, SOPPState n) (branchCount entryThresh : ℕ) :
    repo ⊆ insertSOPPIfAdmitted repo e branchCount entryThresh := by
  by_cases h : admittedToRepo branchCount entryThresh
  · rw [insertSOPPIfAdmitted_of_admitted _ _ h]; exact subset_insertSOPP repo e
  · rw [insertSOPPIfAdmitted_of_not_admitted _ _ h]

/-- Repository soundness preservation under entry-threshold-gated insertion (§5.2). -/
theorem IsVerifiedRepo.insertSOPPIfAdmitted {B : RectBin} {repo : Finset (Σ n, SOPPState n)}
    {e : Σ n, SOPPState n} (hrepo : IsVerifiedRepo B repo)
    (htrunk : e.2.trunk = B) (hvalid : e.2.IsValid) (branchCount entryThresh : ℕ) :
    IsVerifiedRepo B (insertSOPPIfAdmitted repo e branchCount entryThresh) := by
  by_cases h : admittedToRepo branchCount entryThresh
  · rw [insertSOPPIfAdmitted_of_admitted _ _ h]; exact hrepo.insertSOPP htrunk hvalid
  · rw [insertSOPPIfAdmitted_of_not_admitted _ _ h]; exact hrepo

/-- Descriptor-based candidate retrieval specialized to `Finset (Σ n, SOPPState n)` using
`SOPPState.totalArea`, `SOPPState.maxSide`, and `SOPPState.maxItemArea`. -/
noncomputable def repoRetrievedCandidates (repo : Finset (Σ n, SOPPState n))
    (ΔA ΔS ΔM : ℝ) (q : Σ m, SOPPState m) : Finset (Σ n, SOPPState n) :=
  retrievedCandidates repo (fun e ↦ e.2.totalArea) (fun e ↦ e.2.maxSide)
    (fun e ↦ e.2.maxItemArea) ΔA ΔS ΔM q
theorem repoRetrievedCandidates_def (repo : Finset (Σ n, SOPPState n))
    (ΔA ΔS ΔM : ℝ) (q : Σ m, SOPPState m) :
    repoRetrievedCandidates repo ΔA ΔS ΔM q =
      retrievedCandidates repo (fun e ↦ e.2.totalArea) (fun e ↦ e.2.maxSide)
        (fun e ↦ e.2.maxItemArea) ΔA ΔS ΔM q := rfl
@[simp, grind =] theorem mem_repoRetrievedCandidates_iff {repo : Finset (Σ n, SOPPState n)}
    {ΔA ΔS ΔM : ℝ} {q e : Σ n, SOPPState n} :
    e ∈ repoRetrievedCandidates repo ΔA ΔS ΔM q ↔
      e ∈ repo ∧
      bucketIndex ΔA q.2.totalArea ≤ bucketIndex ΔA e.2.totalArea ∧
      bucketIndex ΔS q.2.maxSide ≤ bucketIndex ΔS e.2.maxSide ∧
      bucketIndex ΔM q.2.maxItemArea ≤ bucketIndex ΔM e.2.maxItemArea :=
  mem_retrievedCandidates

/-- Zero-false-negative candidate retrieval on a verified repository: any entry `e ∈ repo` that
sequence-aware dominates query `q` lies inside `repoRetrievedCandidates` whenever
`ΔA, ΔS, ΔM > 0` and all item dimensions are nonnegative. -/
theorem mem_repoRetrievedCandidates_of_dominates {repo : Finset (Σ n, SOPPState n)}
    {ΔA ΔS ΔM : ℝ} {q e : Σ n, SOPPState n}
    (he : e ∈ repo) (hΔA : 0 < ΔA) (hΔS : 0 < ΔS) (hΔM : 0 < ΔM)
    (hq : ∀ j : Fin q.1, (q.2.item j).IsNonneg) (he_nn : ∀ i : Fin e.1, (e.2.item i).IsNonneg)
    (hDom : IsDominatedBy e.2.item e.2.plan q.2.item e.2.ordIp e.2.ordId q.2.ordIp q.2.ordId) :
    e ∈ repoRetrievedCandidates repo ΔA ΔS ΔM q := by
  obtain ⟨fp, _, πp, _, hPackP, _, _⟩ := hDom
  have hA : q.2.totalArea ≤ e.2.totalArea := by
    rw [SOPPState.totalArea_def, SOPPState.totalArea_def,
      ← soppTotalArea_comp_perm q.2.item q.2.ordIp, ← soppTotalArea_comp_perm e.2.item e.2.ordIp]
    exact totalArea_le_of_withinBinGeomPacking (fun j ↦ hq _) (fun i ↦ he_nn _) hPackP.1
  have hS : q.2.maxSide ≤ e.2.maxSide := by
    rw [SOPPState.maxSide_def, SOPPState.maxSide_def,
      ← soppMaxSide_comp_perm q.2.item q.2.ordIp, ← soppMaxSide_comp_perm e.2.item e.2.ordIp]
    exact maxSide_le_of_withinBinGeomPacking (fun i ↦ he_nn _) hPackP.1
  have hM : q.2.maxItemArea ≤ e.2.maxItemArea := by
    rw [SOPPState.maxItemArea_def, SOPPState.maxItemArea_def,
      ← soppMaxItemArea_comp_perm q.2.item q.2.ordIp,
      ← soppMaxItemArea_comp_perm e.2.item e.2.ordIp]
    exact maxItemArea_le_of_withinBinGeomPacking (fun j ↦ hq _) (fun i ↦ he_nn _) hPackP.1
  exact mem_retrievedCandidates_of_le he hΔA hΔS hΔM hA hS hM

end VerifiedRepository

/-! ### 2. Bridge from OPM Search Tree to Sequence-Aware Dominance -/

section SearchTreeBridge

/-- Symmetry of `PackingPDP.IsDominatedBy` under exchanging the pickup and delivery orderings. -/
theorem isDominatedBy_comm_orders {I J : Type*} {n m : ℕ}
    {binItem : I → RectItem} {πRef : I → Placement} {pieceItem : J → RectItem}
    (ordIp ordId : Fin n ≃ I) (ordJp ordJd : Fin m ≃ J) :
    IsDominatedBy binItem πRef pieceItem ordIp ordId ordJp ordJd ↔
      IsDominatedBy binItem πRef pieceItem ordId ordIp ordJd ordJp := by
  constructor <;> rintro ⟨f₁, f₂, π₁, π₂, h₁, h₂, hEq⟩ <;>
    exact ⟨f₂, f₁, π₂, π₁, h₂, h₁, fun j ↦ (hEq j).symm⟩

/-- Gluing bin-local placements of a cross-order-monotone feasible complete OPM `f : Fin m →o Fin n`
produces a single global placement `π : J → Placement` witnessing bi-monotone within-bin NR-p and
NR-d packing while respecting all fixed inherited placements on `Jfix`. -/
theorem exists_bimonotone_plan_of_searchTree {I J : Type*} {n m : ℕ}
    {binItem : I → RectItem} {πRef : I → Placement} {pieceItem : J → RectItem}
    (ordIp ordId : Fin n ≃ I) (ordJp ordJd : Fin m ≃ J)
    {Jfix : Finset (Fin m)} {fixed : Fin m → Placement} {f : Fin m →o Fin n}
    (hCross : Monotone (fun k : Fin m ↦
      (ordIp.trans ordId.symm) (f ((ordJp.trans ordJd.symm).symm k))))
    (hFeas : IsCompleteOPMFeasible (binItem ∘ ordIp) (πRef ∘ ordIp) (pieceItem ∘ ordJp)
      (· < ·) (fun u₁ u₂ ↦ orderRel ordJd (ordJp u₁) (ordJp u₂)) Jfix fixed f) :
    ∃ π : J → Placement,
      let fp : Fin m →o Fin n := f
      let fd : Fin m →o Fin n :=
        ⟨fun k ↦ (ordIp.trans ordId.symm) (f ((ordJp.trans ordJd.symm).symm k)), hCross⟩
      IsWithinBinNRPacking (binItem ∘ ordIp) (πRef ∘ ordIp) (pieceItem ∘ ordJp) fp (π ∘ ordJp) ∧
      IsWithinBinNRPacking (binItem ∘ ordId) (πRef ∘ ordId) (pieceItem ∘ ordJd) fd (π ∘ ordJd) ∧
      (∀ u ∈ Jfix, π (ordJp u) = fixed u) := by
  classical
  let πBin : Fin n → Fin m → Placement := fun i ↦ (hFeas i).choose
  have hBinSpec : ∀ i : Fin n,
      (∀ u ∈ mappedBinPieces le_rfl f i,
        (πBin i u).FitsInRect (pieceItem (ordJp u)) (πRef (ordIp i)) (binItem (ordIp i))) ∧
      (∀ u ∈ mappedBinPieces le_rfl f i, ∀ v ∈ mappedBinPieces le_rfl f i, u ≠ v →
        (πBin i u).NonOverlapping (pieceItem (ordJp u)) (πBin i v) (pieceItem (ordJp v))) ∧
      SatisfiesNR (pieceItem ∘ ordJp) (mappedBinPieces le_rfl f i) (· < ·) (πBin i) ∧
      SatisfiesNR (pieceItem ∘ ordJp) (mappedBinPieces le_rfl f i)
        (fun u₁ u₂ ↦ orderRel ordJd (ordJp u₁) (ordJp u₂)) (πBin i) ∧
      RespectsFixed (mappedBinPieces le_rfl f i) Jfix fixed (πBin i) :=
    fun i ↦ (hFeas i).choose_spec
  let π : J → Placement := fun j ↦ πBin (f (ordJp.symm j)) (ordJp.symm j)
  have hπ_apply : ∀ u : Fin m, π (ordJp u) = πBin (f u) u := fun u ↦ by
    simp only [π, Equiv.symm_apply_apply]
  have hmem : ∀ u : Fin m, u ∈ mappedBinPieces le_rfl f (f u) := fun u ↦ by simp
  refine ⟨π, ⟨⟨?_, ?_⟩, ?_⟩, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · intro u; rw [Function.comp_apply, hπ_apply u]; exact (hBinSpec (f u)).1 u (hmem u)
  · intro u₁ u₂ hne hfeq
    simp only [Function.comp_apply, hπ_apply u₁, hπ_apply u₂]
    have hu₂ : u₂ ∈ mappedBinPieces le_rfl f (f u₁) := by simp [hfeq]
    rw [← hfeq]; exact (hBinSpec (f u₁)).2.1 u₁ (hmem u₁) u₂ hu₂ hne
  · intro u₁ u₂ hlt hfeq
    simp only [Function.comp_apply, hπ_apply u₁, hπ_apply u₂]
    have hu₂ : u₂ ∈ mappedBinPieces le_rfl f (f u₁) := by simp [hfeq]
    rw [← hfeq]; exact (hBinSpec (f u₁)).2.2.1 u₁ (hmem u₁) u₂ hu₂ hlt
  · intro k
    let u : Fin m := ordJp.symm (ordJd k)
    have hu : ordJp u = ordJd k := ordJp.apply_symm_apply (ordJd k)
    have hfd_eq : ordId ((ordIp.trans ordId.symm) (f ((ordJp.trans ordJd.symm).symm k))) =
        ordIp (f u) := by simp [u, Equiv.trans_apply]
    change (π (ordJd k)).FitsInRect (pieceItem (ordJd k))
      (πRef (ordId ((ordIp.trans ordId.symm) (f ((ordJp.trans ordJd.symm).symm k)))))
      (binItem (ordId ((ordIp.trans ordId.symm) (f ((ordJp.trans ordJd.symm).symm k)))))
    rw [hfd_eq, ← hu, hπ_apply u]; exact (hBinSpec (f u)).1 u (hmem u)
  · intro k₁ k₂ hne hfeq
    let u₁ : Fin m := ordJp.symm (ordJd k₁)
    let u₂ : Fin m := ordJp.symm (ordJd k₂)
    have hfeq' : f u₁ = f u₂ := (ordIp.trans ordId.symm).injective hfeq
    have hune : u₁ ≠ u₂ := fun h ↦ hne (ordJd.injective (ordJp.symm.injective h))
    have hu₂ : u₂ ∈ mappedBinPieces le_rfl f (f u₁) := by simp [hfeq']
    have h1 : ordJp u₁ = ordJd k₁ := ordJp.apply_symm_apply _
    have h2 : ordJp u₂ = ordJd k₂ := ordJp.apply_symm_apply _
    simp only [Function.comp_apply, ← h1, ← h2, hπ_apply u₁, hπ_apply u₂, ← hfeq']
    exact (hBinSpec (f u₁)).2.1 u₁ (hmem u₁) u₂ hu₂ hune
  · intro k₁ k₂ hlt hfeq
    let u₁ : Fin m := ordJp.symm (ordJd k₁)
    let u₂ : Fin m := ordJp.symm (ordJd k₂)
    have hfeq' : f u₁ = f u₂ := (ordIp.trans ordId.symm).injective hfeq
    have hu₂ : u₂ ∈ mappedBinPieces le_rfl f (f u₁) := by simp [hfeq']
    have h1 : ordJp u₁ = ordJd k₁ := ordJp.apply_symm_apply _
    have h2 : ordJp u₂ = ordJd k₂ := ordJp.apply_symm_apply _
    have hrel : orderRel ordJd (ordJp u₁) (ordJp u₂) := by
      rw [h1, h2, orderRel_apply_iff]; exact hlt
    simp only [Function.comp_apply, ← h1, ← h2, hπ_apply u₁, hπ_apply u₂, ← hfeq']
    exact (hBinSpec (f u₁)).2.2.2.1 u₁ (hmem u₁) u₂ hu₂ hrel
  · intro u hu; rw [hπ_apply u]; exact (hBinSpec (f u)).2.2.2.2 u (hmem u) hu

/-- **Bridge from OPM Search Tree to Sequence-Aware Dominance**: if a complete OPM
`f : Fin m →o Fin n` satisfies cross-order monotonicity and `IsCompleteOPMFeasible` across all
reference bins, then it certifies `IsDominatedBy`. -/
theorem isDominatedBy_of_searchTree {I J : Type*} {n m : ℕ}
    {binItem : I → RectItem} {πRef : I → Placement} {pieceItem : J → RectItem}
    (ordIp ordId : Fin n ≃ I) (ordJp ordJd : Fin m ≃ J)
    {Jfix : Finset (Fin m)} {fixed : Fin m → Placement} {f : Fin m →o Fin n}
    (hCross : Monotone (fun k : Fin m ↦
      (ordIp.trans ordId.symm) (f ((ordJp.trans ordJd.symm).symm k))))
    (hFeas : IsCompleteOPMFeasible (binItem ∘ ordIp) (πRef ∘ ordIp) (pieceItem ∘ ordJp)
      (· < ·) (fun u₁ u₂ ↦ orderRel ordJd (ordJp u₁) (ordJp u₂)) Jfix fixed f) :
    IsDominatedBy binItem πRef pieceItem ordIp ordId ordJp ordJd := by
  obtain ⟨π, hPackP, hPackD, _⟩ :=
    exists_bimonotone_plan_of_searchTree ordIp ordId ordJp ordJd hCross hFeas
  exact ⟨f, ⟨fun k ↦ (ordIp.trans ordId.symm) (f ((ordJp.trans ordJd.symm).symm k)), hCross⟩,
    π ∘ ordJp, π ∘ ordJd, hPackP, hPackD,
    fun j ↦ by simp only [Function.comp_apply, Equiv.apply_symm_apply]⟩

end SearchTreeBridge

/-! ### 3. Single-SOPP Hierarchical Verification Stages, Soundness, and Exactness -/

section HierarchicalSingleSOPP

/-- Stage 0 (Algorithm 1, line 4): area prescreening predicate holding when the total item area
of the SOPP at arc `ℓ` does not exceed the vehicle trunk area. -/
def PassesAreaPrescreen {N R : Type*} (inst : PDPInstance N R) (κ : List N) (S : Finset R)
    (ℓ : ℕ) : Prop :=
  soppTotalArea inst.item (soppAt inst κ S ℓ) ≤ inst.trunk.area
theorem passesAreaPrescreen_def {N R : Type*} (inst : PDPInstance N R) (κ : List N) (S : Finset R)
    (ℓ : ℕ) :
    PassesAreaPrescreen inst κ S ℓ =
      (soppTotalArea inst.item (soppAt inst κ S ℓ) ≤ inst.trunk.area) := rfl
@[simp, grind =] theorem passesAreaPrescreen_iff {N R : Type*} {inst : PDPInstance N R}
    {κ : List N} {S : Finset R} {ℓ : ℕ} :
    PassesAreaPrescreen inst κ S ℓ ↔
      soppTotalArea inst.item (soppAt inst κ S ℓ) ≤ inst.trunk.area := Iff.rfl

/-- Stage 0 rejection soundness (Algorithm 1, lines 4--5): if total item area exceeds trunk area,
the SOPP at arc `ℓ` is packing-infeasible. -/
theorem not_isSOPPPackingFeasible_of_not_passesAreaPrescreen {N R : Type*}
    {inst : PDPInstance N R} {κ : List N} {S : Finset R} {ℓ : ℕ}
    (hnonneg : ∀ r ∈ soppAt inst κ S ℓ, (inst.item r).IsNonneg)
    (htrunk : inst.trunk.IsNonneg)
    (hfail : ¬ PassesAreaPrescreen inst κ S ℓ) :
    ¬ IsSOPPPackingFeasible inst κ S ℓ := by
  rintro ⟨π, hgeom, _, _⟩
  have hle := sum_area_le_of_isGeomFeasibleOn hgeom hnonneg htrunk.1 htrunk.2
  rw [passesAreaPrescreen_iff, soppTotalArea_apply, soppAt_eq_onboardAt] at hfail
  exact hfail hle

/-- Stage 1 (Algorithm 1, line 7): certification of placement `π` for the SOPP at arc `ℓ` via a
conservative MOS heuristic trace extending inherited placements on `Jfix`. -/
def CertifiedByMOS {N R : Type*} [DecidableEq R] (inst : PDPInstance N R) (κ : List N)
    (S : Finset R) (ℓ : ℕ) (Jfix : Finset R) (fixed π : R → Placement) : Prop :=
  ∃ (rem : List R) (ms msFinal : List MOSRect) (π₀ : R → Placement),
    Jfix ∪ rem.toFinset = soppAt inst κ S ℓ ∧
    (∀ j ∈ rem, j ∉ Jfix) ∧
    IsCPFeasibleOn inst.trunk inst.item Jfix (nrpRel inst κ) (nrdRel inst κ) Jfix fixed π₀ ∧
    (∀ M ∈ ms, M.IsValidFreeSpace inst.trunk inst.item Jfix π₀) ∧
    IsMOSSOPPTrace inst.item (nrpRel inst κ) (nrdRel inst κ) Jfix rem ms π₀ msFinal π
theorem certifiedByMOS_def {N R : Type*} [DecidableEq R] (inst : PDPInstance N R) (κ : List N)
    (S : Finset R) (ℓ : ℕ) (Jfix : Finset R) (fixed π : R → Placement) :
    CertifiedByMOS inst κ S ℓ Jfix fixed π =
      (∃ (rem : List R) (ms msFinal : List MOSRect) (π₀ : R → Placement),
        Jfix ∪ rem.toFinset = soppAt inst κ S ℓ ∧
        (∀ j ∈ rem, j ∉ Jfix) ∧
        IsCPFeasibleOn inst.trunk inst.item Jfix (nrpRel inst κ) (nrdRel inst κ) Jfix fixed π₀ ∧
        (∀ M ∈ ms, M.IsValidFreeSpace inst.trunk inst.item Jfix π₀) ∧
        IsMOSSOPPTrace inst.item (nrpRel inst κ) (nrdRel inst κ) Jfix rem ms π₀ msFinal π) := rfl
@[simp, grind =] theorem certifiedByMOS_iff {N R : Type*} [DecidableEq R]
    {inst : PDPInstance N R} {κ : List N} {S : Finset R} {ℓ : ℕ}
    {Jfix : Finset R} {fixed π : R → Placement} :
    CertifiedByMOS inst κ S ℓ Jfix fixed π ↔
      ∃ (rem : List R) (ms msFinal : List MOSRect) (π₀ : R → Placement),
        Jfix ∪ rem.toFinset = soppAt inst κ S ℓ ∧
        (∀ j ∈ rem, j ∉ Jfix) ∧
        IsCPFeasibleOn inst.trunk inst.item Jfix (nrpRel inst κ) (nrdRel inst κ) Jfix fixed π₀ ∧
        (∀ M ∈ ms, M.IsValidFreeSpace inst.trunk inst.item Jfix π₀) ∧
        IsMOSSOPPTrace inst.item (nrpRel inst κ) (nrdRel inst κ) Jfix rem ms π₀ msFinal π := Iff.rfl

/-- Stage 1 soundness: any placement certified by `CertifiedByMOS` is a valid SOPP packing plan
respecting fixed inherited placements on `Jfix`. -/
theorem CertifiedByMOS.isSOPPPackingPlan {N R : Type*} [DecidableEq R]
    {inst : PDPInstance N R} {κ : List N} {S : Finset R} {ℓ : ℕ}
    {Jfix : Finset R} {fixed π : R → Placement}
    (h : CertifiedByMOS inst κ S ℓ Jfix fixed π) :
    IsSOPPPackingPlan inst κ S ℓ π ∧ RespectsFixed (soppAt inst κ S ℓ) Jfix fixed π :=
  let ⟨_, _, _, _, hcov, hdisj, hcp, hval, htr⟩ := h
  htr.isSOPPPackingPlan hcov hdisj hcp hval

/-- Stage 2 (Algorithm 1, line 9): certification of placement `π` for the SOPP at arc `ℓ` via
sequence-aware dominance against a reference entry `e ∈ repo`, with the common packing realization
agreeing with `π` on `soppAt inst κ S ℓ` and respecting inherited placements on `Jfix`. -/
def CertifiedByDominance {N R : Type*} (repo : Finset (Σ n, SOPPState n))
    (inst : PDPInstance N R) (κ : List N) (S : Finset R) (ℓ : ℕ)
    (Jfix : Finset R) (fixed π : R → Placement) : Prop :=
  ∃ e ∈ repo, ∃ (m : ℕ) (ordJp ordJd : Fin m ≃ {r // r ∈ soppAt inst κ S ℓ}),
    (∀ u v : Fin m, u < v → nrpRel inst κ (ordJp u).1 (ordJp v).1) ∧
    (∀ u v : Fin m, u < v → nrdRel inst κ (ordJd u).1 (ordJd v).1) ∧
    ∃ (fp fd : Fin m →o Fin e.1) (πp πd : Fin m → Placement),
      IsWithinBinNRPacking (e.2.item ∘ e.2.ordIp) (e.2.plan ∘ e.2.ordIp)
        (fun u ↦ inst.item (ordJp u).1) fp πp ∧
      IsWithinBinNRPacking (e.2.item ∘ e.2.ordId) (e.2.plan ∘ e.2.ordId)
        (fun u ↦ inst.item (ordJd u).1) fd πd ∧
      (∀ j : {r // r ∈ soppAt inst κ S ℓ}, πp (ordJp.symm j) = πd (ordJd.symm j)) ∧
      (∀ j : {r // r ∈ soppAt inst κ S ℓ}, π j.1 = πp (ordJp.symm j)) ∧
      RespectsFixed (soppAt inst κ S ℓ) Jfix fixed π
theorem certifiedByDominance_def {N R : Type*} (repo : Finset (Σ n, SOPPState n))
    (inst : PDPInstance N R) (κ : List N) (S : Finset R) (ℓ : ℕ)
    (Jfix : Finset R) (fixed π : R → Placement) :
    CertifiedByDominance repo inst κ S ℓ Jfix fixed π =
      (∃ e ∈ repo, ∃ (m : ℕ) (ordJp ordJd : Fin m ≃ {r // r ∈ soppAt inst κ S ℓ}),
        (∀ u v : Fin m, u < v → nrpRel inst κ (ordJp u).1 (ordJp v).1) ∧
        (∀ u v : Fin m, u < v → nrdRel inst κ (ordJd u).1 (ordJd v).1) ∧
        ∃ (fp fd : Fin m →o Fin e.1) (πp πd : Fin m → Placement),
          IsWithinBinNRPacking (e.2.item ∘ e.2.ordIp) (e.2.plan ∘ e.2.ordIp)
            (fun u ↦ inst.item (ordJp u).1) fp πp ∧
          IsWithinBinNRPacking (e.2.item ∘ e.2.ordId) (e.2.plan ∘ e.2.ordId)
            (fun u ↦ inst.item (ordJd u).1) fd πd ∧
          (∀ j : {r // r ∈ soppAt inst κ S ℓ}, πp (ordJp.symm j) = πd (ordJd.symm j)) ∧
          (∀ j : {r // r ∈ soppAt inst κ S ℓ}, π j.1 = πp (ordJp.symm j)) ∧
          RespectsFixed (soppAt inst κ S ℓ) Jfix fixed π) := rfl
@[simp, grind =] theorem certifiedByDominance_iff {N R : Type*}
    {repo : Finset (Σ n, SOPPState n)} {inst : PDPInstance N R} {κ : List N} {S : Finset R}
    {ℓ : ℕ} {Jfix : Finset R} {fixed π : R → Placement} :
    CertifiedByDominance repo inst κ S ℓ Jfix fixed π ↔
      ∃ e ∈ repo, ∃ (m : ℕ) (ordJp ordJd : Fin m ≃ {r // r ∈ soppAt inst κ S ℓ}),
        (∀ u v : Fin m, u < v → nrpRel inst κ (ordJp u).1 (ordJp v).1) ∧
        (∀ u v : Fin m, u < v → nrdRel inst κ (ordJd u).1 (ordJd v).1) ∧
        ∃ (fp fd : Fin m →o Fin e.1) (πp πd : Fin m → Placement),
          IsWithinBinNRPacking (e.2.item ∘ e.2.ordIp) (e.2.plan ∘ e.2.ordIp)
            (fun u ↦ inst.item (ordJp u).1) fp πp ∧
          IsWithinBinNRPacking (e.2.item ∘ e.2.ordId) (e.2.plan ∘ e.2.ordId)
            (fun u ↦ inst.item (ordJd u).1) fd πd ∧
          (∀ j : {r // r ∈ soppAt inst κ S ℓ}, πp (ordJp.symm j) = πd (ordJd.symm j)) ∧
          (∀ j : {r // r ∈ soppAt inst κ S ℓ}, π j.1 = πp (ordJp.symm j)) ∧
          RespectsFixed (soppAt inst κ S ℓ) Jfix fixed π := Iff.rfl

/-- Repository monotonicity of Stage 2 dominance certification. -/
theorem CertifiedByDominance.mono_repo {N R : Type*} {repo₁ repo₂ : Finset (Σ n, SOPPState n)}
    {inst : PDPInstance N R} {κ : List N} {S : Finset R} {ℓ : ℕ}
    {Jfix : Finset R} {fixed π : R → Placement}
    (hsub : repo₁ ⊆ repo₂) (h : CertifiedByDominance repo₁ inst κ S ℓ Jfix fixed π) :
    CertifiedByDominance repo₂ inst κ S ℓ Jfix fixed π :=
  let ⟨e, he, rest⟩ := h; ⟨e, hsub he, rest⟩

/-- Every `CertifiedByDominance` certificate witnesses `IsDominatedBy` against a reference entry
`e ∈ repo`. -/
theorem CertifiedByDominance.exists_isDominatedBy {N R : Type*}
    {repo : Finset (Σ n, SOPPState n)} {inst : PDPInstance N R} {κ : List N} {S : Finset R}
    {ℓ : ℕ} {Jfix : Finset R} {fixed π : R → Placement}
    (h : CertifiedByDominance repo inst κ S ℓ Jfix fixed π) :
    ∃ e ∈ repo, ∃ (m : ℕ) (ordJp ordJd : Fin m ≃ {r // r ∈ soppAt inst κ S ℓ}),
      IsDominatedBy e.2.item e.2.plan (fun j : {r // r ∈ soppAt inst κ S ℓ} ↦ inst.item j.1)
        e.2.ordIp e.2.ordId ordJp ordJd := by
  obtain ⟨e, he, m, ordJp, ordJd, _, _, fp, fd, πp, πd, hP, hD, hCom, _, _⟩ := h
  exact ⟨e, he, m, ordJp, ordJd, fp, fd, πp, πd, hP, hD, hCom⟩

/-- Zero-false-negative link for Stage 2: every repository entry witnessing `CertifiedByDominance`
is retained in `repoRetrievedCandidates` for the route SOPP query whenever `ΔA, ΔS, ΔM > 0`. -/
theorem CertifiedByDominance.exists_mem_repoRetrievedCandidates {N R : Type*}
    {repo : Finset (Σ n, SOPPState n)} {inst : PDPInstance N R} {κ : List N} {S : Finset R}
    (hwf : inst.IsWellFormed) (hS : ServesRequestsOnce inst κ S) {ℓ : ℕ}
    {Jfix : Finset R} {fixed π : R → Placement} {ΔA ΔS ΔM : ℝ}
    (hΔA : 0 < ΔA) (hΔS : 0 < ΔS) (hΔM : 0 < ΔM)
    (hPiece : ∀ r ∈ soppAt inst κ S ℓ, (inst.item r).IsNonneg)
    (hRepoNN : ∀ e ∈ repo, ∀ i : Fin e.1, (e.2.item i).IsNonneg)
    (h : CertifiedByDominance repo inst κ S ℓ Jfix fixed π) :
    ∃ e ∈ repoRetrievedCandidates repo ΔA ΔS ΔM ⟨_, SOPPState.ofRouteSOPP hwf hS ℓ π⟩,
      ∃ (m : ℕ) (ordJp ordJd : Fin m ≃ {r // r ∈ soppAt inst κ S ℓ}),
        IsDominatedBy e.2.item e.2.plan (fun j : {r // r ∈ soppAt inst κ S ℓ} ↦ inst.item j.1)
          e.2.ordIp e.2.ordId ordJp ordJd := by
  obtain ⟨e, he, m, ordJp, ordJd, _, _, fp, fd, πp, πd, hP, hD, hCom, _, _⟩ := h
  have hA : (SOPPState.ofRouteSOPP hwf hS ℓ π).totalArea ≤ e.2.totalArea := by
    rw [SOPPState.ofRouteSOPP_totalArea, ← soppTotalArea_reindex inst.item ordJp,
      SOPPState.totalArea_def, ← soppTotalArea_comp_perm e.2.item e.2.ordIp]
    exact totalArea_le_of_withinBinGeomPacking (fun u ↦ hPiece _ (ordJp u).2)
      (fun i ↦ hRepoNN e he _) hP.1
  have hS_le : (SOPPState.ofRouteSOPP hwf hS ℓ π).maxSide ≤ e.2.maxSide := by
    rw [SOPPState.ofRouteSOPP_maxSide, ← soppMaxSide_reindex inst.item ordJp,
      SOPPState.maxSide_def, ← soppMaxSide_comp_perm e.2.item e.2.ordIp]
    exact maxSide_le_of_withinBinGeomPacking (fun i ↦ hRepoNN e he _) hP.1
  have hM : (SOPPState.ofRouteSOPP hwf hS ℓ π).maxItemArea ≤ e.2.maxItemArea := by
    rw [SOPPState.ofRouteSOPP_maxItemArea, ← soppMaxItemArea_reindex inst.item ordJp,
      SOPPState.maxItemArea_def, ← soppMaxItemArea_comp_perm e.2.item e.2.ordIp]
    exact maxItemArea_le_of_withinBinGeomPacking (fun u ↦ hPiece _ (ordJp u).2)
      (fun i ↦ hRepoNN e he _) hP.1
  exact ⟨e, mem_retrievedCandidates_of_le he hΔA hΔS hΔM hA hS_le hM,
    m, ordJp, ordJd, fp, fd, πp, πd, hP, hD, hCom⟩

/-- Stage 2 soundness (Proposition 2): against any verified repository for `inst.trunk`, every
placement certified by `CertifiedByDominance` is a valid SOPP packing plan respecting `fixed` on
`Jfix`. -/
theorem CertifiedByDominance.isSOPPPackingPlan {N R : Type*}
    {repo : Finset (Σ n, SOPPState n)} {inst : PDPInstance N R} {κ : List N} {S : Finset R}
    {ℓ : ℕ} {Jfix : Finset R} {fixed π : R → Placement}
    (hrepo : IsVerifiedRepo inst.trunk repo)
    (h : CertifiedByDominance repo inst κ S ℓ Jfix fixed π) :
    IsSOPPPackingPlan inst κ S ℓ π ∧ RespectsFixed (soppAt inst κ S ℓ) Jfix fixed π := by
  obtain ⟨e, he, m, ordJp, ordJd, hJp, hJd, fp, fd, πp, πd, hP, hD, hCom, hAgree, hFix⟩ := h
  obtain ⟨hTrunk, hVal⟩ := hrepo e he
  have hDom := sequence_aware_dominance_of_opms (B := inst.trunk)
    (pieceItem := fun j : {r // r ∈ soppAt inst κ S ℓ} ↦ inst.item j.1)
    e.2.ordIp e.2.ordId ordJp ordJd (hTrunk ▸ hVal.1) hVal.2.1 hVal.2.2 hP hD hCom
  refine ⟨⟨⟨fun r hr ↦ ?_, fun r₁ hr₁ r₂ hr₂ hne ↦ ?_⟩,
    fun r₁ hr₁ r₂ hr₂ hrel ↦ ?_, fun r₁ hr₁ r₂ hr₂ hrel ↦ ?_⟩, hFix⟩
  · rw [hAgree ⟨r, hr⟩]; exact hDom.1.1 ⟨r, hr⟩ (Finset.mem_univ _)
  · rw [hAgree ⟨r₁, hr₁⟩, hAgree ⟨r₂, hr₂⟩]
    exact hDom.1.2 ⟨r₁, hr₁⟩ (Finset.mem_univ _) ⟨r₂, hr₂⟩ (Finset.mem_univ _)
      (fun heq ↦ hne (congrArg Subtype.val heq))
  · rw [hAgree ⟨r₁, hr₁⟩, hAgree ⟨r₂, hr₂⟩]
    have hord : orderRel ordJp ⟨r₁, hr₁⟩ ⟨r₂, hr₂⟩ := by
      rw [orderRel_iff]
      rcases lt_trichotomy (ordJp.symm ⟨r₁, hr₁⟩) (ordJp.symm ⟨r₂, hr₂⟩) with hlt | heq | hgt
      · exact hlt
      · have hEq : r₁ = r₂ := congrArg Subtype.val (ordJp.symm.injective heq)
        rw [hEq] at hrel
        exact absurd hrel (lt_irrefl _)
      · have hrev := hJp _ _ hgt
        simp only [Equiv.apply_symm_apply] at hrev
        exact absurd hrev (lt_asymm hrel)
    exact hDom.2.1 ⟨r₁, hr₁⟩ (Finset.mem_univ _) ⟨r₂, hr₂⟩ (Finset.mem_univ _) hord
  · rw [hAgree ⟨r₁, hr₁⟩, hAgree ⟨r₂, hr₂⟩]
    have hord : orderRel ordJd ⟨r₁, hr₁⟩ ⟨r₂, hr₂⟩ := by
      rw [orderRel_iff]
      rcases lt_trichotomy (ordJd.symm ⟨r₁, hr₁⟩) (ordJd.symm ⟨r₂, hr₂⟩) with hlt | heq | hgt
      · exact hlt
      · have hEq : r₁ = r₂ := congrArg Subtype.val (ordJd.symm.injective heq)
        rw [hEq] at hrel
        exact absurd hrel (lt_irrefl _)
      · have hrev := hJd _ _ hgt
        simp only [Equiv.apply_symm_apply] at hrev
        exact absurd hrev (lt_asymm hrel)
    exact hDom.2.2 ⟨r₁, hr₁⟩ (Finset.mem_univ _) ⟨r₂, hr₂⟩ (Finset.mem_univ _) hord

/-- Bridge from an OPM search-tree solution to Stage 2 certification `CertifiedByDominance`. -/
theorem certifiedByDominance_of_searchTree {N R : Type*} {repo : Finset (Σ n, SOPPState n)}
    {inst : PDPInstance N R} {κ : List N} {S : Finset R} {ℓ : ℕ}
    {Jfix : Finset R} {fixed : R → Placement} {e : Σ n, SOPPState n} (he : e ∈ repo)
    {m : ℕ} (ordJp ordJd : Fin m ≃ {r // r ∈ soppAt inst κ S ℓ})
    (hJp : ∀ u v : Fin m, u < v → nrpRel inst κ (ordJp u).1 (ordJp v).1)
    (hJd : ∀ u v : Fin m, u < v → nrdRel inst κ (ordJd u).1 (ordJd v).1)
    {JfixFin : Finset (Fin m)} (hJfix : ∀ u : Fin m, (ordJp u).1 ∈ Jfix → u ∈ JfixFin)
    {f : Fin m →o Fin e.1}
    (hCross : Monotone (fun k : Fin m ↦
      (e.2.ordIp.trans e.2.ordId.symm) (f ((ordJp.trans ordJd.symm).symm k))))
    (hFeas : IsCompleteOPMFeasible (e.2.item ∘ e.2.ordIp) (e.2.plan ∘ e.2.ordIp)
      (fun u ↦ inst.item (ordJp u).1) (· < ·)
      (fun u₁ u₂ ↦ orderRel ordJd (ordJp u₁) (ordJp u₂)) JfixFin
      (fun u ↦ fixed (ordJp u).1) f) :
    ∃ π : R → Placement, CertifiedByDominance repo inst κ S ℓ Jfix fixed π := by
  obtain ⟨πSub, hPackP, hPackD, hFixSub⟩ :=
    exists_bimonotone_plan_of_searchTree (binItem := e.2.item) (πRef := e.2.plan)
      (pieceItem := fun j : {r // r ∈ soppAt inst κ S ℓ} ↦ inst.item j.1)
      e.2.ordIp e.2.ordId ordJp ordJd hCross hFeas
  let π : R → Placement := extendPlacement ordJp (πSub ∘ ordJp)
  refine ⟨π, e, he, m, ordJp, ordJd, hJp, hJd, f,
    ⟨fun k ↦ (e.2.ordIp.trans e.2.ordId.symm) (f ((ordJp.trans ordJd.symm).symm k)), hCross⟩,
    πSub ∘ ordJp, πSub ∘ ordJd, hPackP, hPackD,
    fun j ↦ by simp only [Function.comp_apply, Equiv.apply_symm_apply],
    fun j ↦ by dsimp only [π]; rw [extendPlacement_of_mem ordJp _ j.2],
    fun r hr hrfix ↦ ?_⟩
  dsimp only [π]
  rw [extendPlacement_of_mem ordJp _ hr, Function.comp_apply]
  simpa only [Equiv.apply_symm_apply] using hFixSub (ordJp.symm ⟨r, hr⟩)
    (hJfix (ordJp.symm ⟨r, hr⟩) (by simpa only [Equiv.apply_symm_apply] using hrfix))

/-- Stage 3 (Algorithm 1, line 12): exact CP certification of placement `π` for the SOPP at arc
`ℓ` with fixed inherited placements on `Jfix`. -/
def CertifiedByExactCP {N R : Type*} (inst : PDPInstance N R) (κ : List N) (S : Finset R)
    (ℓ : ℕ) (Jfix : Finset R) (fixed π : R → Placement) : Prop :=
  IsCPFeasibleOn inst.trunk inst.item (soppAt inst κ S ℓ) (nrpRel inst κ) (nrdRel inst κ)
    Jfix fixed π
theorem certifiedByExactCP_def {N R : Type*} (inst : PDPInstance N R) (κ : List N) (S : Finset R)
    (ℓ : ℕ) (Jfix : Finset R) (fixed π : R → Placement) :
    CertifiedByExactCP inst κ S ℓ Jfix fixed π =
      IsCPFeasibleOn inst.trunk inst.item (soppAt inst κ S ℓ) (nrpRel inst κ) (nrdRel inst κ)
        Jfix fixed π := rfl
@[simp, grind =] theorem certifiedByExactCP_iff {N R : Type*} {inst : PDPInstance N R}
    {κ : List N} {S : Finset R} {ℓ : ℕ} {Jfix : Finset R} {fixed π : R → Placement} :
    CertifiedByExactCP inst κ S ℓ Jfix fixed π ↔
      IsSOPPPackingPlan inst κ S ℓ π ∧ RespectsFixed (soppAt inst κ S ℓ) Jfix fixed π := by
  simp only [CertifiedByExactCP, isCPFeasibleOn_iff, isSOPPPackingPlan_iff, soppAt_eq_onboardAt]
  tauto

/-- Placement-explicit hierarchical SOPP certification (Algorithm 1, lines 4--14): the SOPP passes
Stage 0 area prescreening and placement `π` is certified by Stage 1 (MOS heuristic), Stage 2
(dominance screening against `repo`), or Stage 3 (exact CP verification). -/
def IsHierarchicallyCertifiedPlan {N R : Type*} [DecidableEq R]
    (repo : Finset (Σ n, SOPPState n)) (inst : PDPInstance N R) (κ : List N) (S : Finset R)
    (ℓ : ℕ) (Jfix : Finset R) (fixed π : R → Placement) : Prop :=
  PassesAreaPrescreen inst κ S ℓ ∧
    (CertifiedByMOS inst κ S ℓ Jfix fixed π ∨
      CertifiedByDominance repo inst κ S ℓ Jfix fixed π ∨
      CertifiedByExactCP inst κ S ℓ Jfix fixed π)
theorem isHierarchicallyCertifiedPlan_def {N R : Type*} [DecidableEq R]
    (repo : Finset (Σ n, SOPPState n)) (inst : PDPInstance N R) (κ : List N) (S : Finset R)
    (ℓ : ℕ) (Jfix : Finset R) (fixed π : R → Placement) :
    IsHierarchicallyCertifiedPlan repo inst κ S ℓ Jfix fixed π =
      (PassesAreaPrescreen inst κ S ℓ ∧
        (CertifiedByMOS inst κ S ℓ Jfix fixed π ∨
          CertifiedByDominance repo inst κ S ℓ Jfix fixed π ∨
          CertifiedByExactCP inst κ S ℓ Jfix fixed π)) := rfl
@[simp, grind =] theorem isHierarchicallyCertifiedPlan_iff {N R : Type*} [DecidableEq R]
    {repo : Finset (Σ n, SOPPState n)} {inst : PDPInstance N R} {κ : List N} {S : Finset R}
    {ℓ : ℕ} {Jfix : Finset R} {fixed π : R → Placement} :
    IsHierarchicallyCertifiedPlan repo inst κ S ℓ Jfix fixed π ↔
      PassesAreaPrescreen inst κ S ℓ ∧
        (CertifiedByMOS inst κ S ℓ Jfix fixed π ∨
          CertifiedByDominance repo inst κ S ℓ Jfix fixed π ∨
          CertifiedByExactCP inst κ S ℓ Jfix fixed π) := Iff.rfl

/-- Propositional stage-ordering commutativity (`1main.tex` line 183): swapping Stage 1 (MOS
heuristic) and Stage 2 (dominance screening) yields an identical certification predicate. -/
theorem isHierarchicallyCertifiedPlan_iff_domFirst {N R : Type*} [DecidableEq R]
    {repo : Finset (Σ n, SOPPState n)} {inst : PDPInstance N R} {κ : List N} {S : Finset R}
    {ℓ : ℕ} {Jfix : Finset R} {fixed π : R → Placement} :
    IsHierarchicallyCertifiedPlan repo inst κ S ℓ Jfix fixed π ↔
      PassesAreaPrescreen inst κ S ℓ ∧
        (CertifiedByDominance repo inst κ S ℓ Jfix fixed π ∨
          CertifiedByMOS inst κ S ℓ Jfix fixed π ∨
          CertifiedByExactCP inst κ S ℓ Jfix fixed π) := by
  simp only [isHierarchicallyCertifiedPlan_iff]; tauto

/-- Soundness of placement-explicit hierarchical SOPP certification: any plan certified at Stage 1,
Stage 2 (against a verified repository), or Stage 3 is a valid SOPP packing plan respecting `fixed`
on `Jfix`. -/
theorem IsHierarchicallyCertifiedPlan.isSOPPPackingPlan {N R : Type*} [DecidableEq R]
    {repo : Finset (Σ n, SOPPState n)} {inst : PDPInstance N R} {κ : List N} {S : Finset R}
    {ℓ : ℕ} {Jfix : Finset R} {fixed π : R → Placement}
    (hrepo : IsVerifiedRepo inst.trunk repo)
    (h : IsHierarchicallyCertifiedPlan repo inst κ S ℓ Jfix fixed π) :
    IsSOPPPackingPlan inst κ S ℓ π ∧ RespectsFixed (soppAt inst κ S ℓ) Jfix fixed π := by
  rcases h.2 with hmos | hdom | hcp
  · exact hmos.isSOPPPackingPlan
  · exact hdom.isSOPPPackingPlan hrepo
  · exact certifiedByExactCP_iff.mp hcp

/-- Existential single-SOPP hierarchical verification predicate (Algorithm 1, lines 4--14). -/
def IsHierarchicallyVerifiedSOPP {N R : Type*} [DecidableEq R]
    (repo : Finset (Σ n, SOPPState n)) (inst : PDPInstance N R) (κ : List N) (S : Finset R)
    (ℓ : ℕ) (Jfix : Finset R) (fixed : R → Placement) : Prop :=
  ∃ π : R → Placement, IsHierarchicallyCertifiedPlan repo inst κ S ℓ Jfix fixed π
theorem isHierarchicallyVerifiedSOPP_def {N R : Type*} [DecidableEq R]
    (repo : Finset (Σ n, SOPPState n)) (inst : PDPInstance N R) (κ : List N) (S : Finset R)
    (ℓ : ℕ) (Jfix : Finset R) (fixed : R → Placement) :
    IsHierarchicallyVerifiedSOPP repo inst κ S ℓ Jfix fixed =
      (∃ π : R → Placement, IsHierarchicallyCertifiedPlan repo inst κ S ℓ Jfix fixed π) := rfl
@[simp, grind =] theorem isHierarchicallyVerifiedSOPP_iff_exists {N R : Type*} [DecidableEq R]
    {repo : Finset (Σ n, SOPPState n)} {inst : PDPInstance N R} {κ : List N} {S : Finset R}
    {ℓ : ℕ} {Jfix : Finset R} {fixed : R → Placement} :
    IsHierarchicallyVerifiedSOPP repo inst κ S ℓ Jfix fixed ↔
      ∃ π : R → Placement, IsHierarchicallyCertifiedPlan repo inst κ S ℓ Jfix fixed π := Iff.rfl

/-- **Soundness of single-SOPP hierarchical verification**: passing the hierarchical check against
a verified repository guarantees existence of a feasible SOPP packing plan respecting `fixed`. -/
theorem isHierarchicallyVerifiedSOPP_sound {N R : Type*} [DecidableEq R]
    {repo : Finset (Σ n, SOPPState n)} {inst : PDPInstance N R} {κ : List N} {S : Finset R}
    {ℓ : ℕ} {Jfix : Finset R} {fixed : R → Placement}
    (hrepo : IsVerifiedRepo inst.trunk repo)
    (h : IsHierarchicallyVerifiedSOPP repo inst κ S ℓ Jfix fixed) :
    ∃ π : R → Placement,
      IsSOPPPackingPlan inst κ S ℓ π ∧ RespectsFixed (soppAt inst κ S ℓ) Jfix fixed π :=
  let ⟨π, hπ⟩ := h; ⟨π, hπ.isSOPPPackingPlan hrepo⟩

/-- **Completeness of single-SOPP hierarchical verification**: any feasible SOPP packing plan
respecting `fixed` (with nonnegative item and trunk dimensions) is accepted by the hierarchical
procedure (at latest by Stage 3 exact CP). -/
theorem isHierarchicallyVerifiedSOPP_complete {N R : Type*} [DecidableEq R]
    (repo : Finset (Σ n, SOPPState n)) {inst : PDPInstance N R} {κ : List N} {S : Finset R}
    {ℓ : ℕ} {Jfix : Finset R} {fixed : R → Placement}
    (hnonneg : ∀ r ∈ soppAt inst κ S ℓ, (inst.item r).IsNonneg)
    (htrunk : inst.trunk.IsNonneg)
    (hfeas : ∃ π : R → Placement,
      IsSOPPPackingPlan inst κ S ℓ π ∧ RespectsFixed (soppAt inst κ S ℓ) Jfix fixed π) :
    IsHierarchicallyVerifiedSOPP repo inst κ S ℓ Jfix fixed := by
  obtain ⟨π, hsopp, hfix⟩ := hfeas
  have harea : PassesAreaPrescreen inst κ S ℓ := by
    rw [passesAreaPrescreen_iff, soppTotalArea_apply, soppAt_eq_onboardAt]
    exact sum_area_le_of_isGeomFeasibleOn hsopp.1 hnonneg htrunk.1 htrunk.2
  exact ⟨π, harea, Or.inr (Or.inr (certifiedByExactCP_iff.mpr ⟨hsopp, hfix⟩))⟩

/-- **Exactness of single-SOPP hierarchical verification**: under a verified repository and
nonnegative dimensions, `IsHierarchicallyVerifiedSOPP` holds if and only if the SOPP admits a
feasible packing plan respecting `fixed` on `Jfix`. -/
theorem isHierarchicallyVerifiedSOPP_iff {N R : Type*} [DecidableEq R]
    {repo : Finset (Σ n, SOPPState n)} {inst : PDPInstance N R} {κ : List N} {S : Finset R}
    {ℓ : ℕ} {Jfix : Finset R} {fixed : R → Placement}
    (hrepo : IsVerifiedRepo inst.trunk repo)
    (hnonneg : ∀ r ∈ soppAt inst κ S ℓ, (inst.item r).IsNonneg)
    (htrunk : inst.trunk.IsNonneg) :
    IsHierarchicallyVerifiedSOPP repo inst κ S ℓ Jfix fixed ↔
      ∃ π : R → Placement,
        IsSOPPPackingPlan inst κ S ℓ π ∧ RespectsFixed (soppAt inst κ S ℓ) Jfix fixed π :=
  ⟨isHierarchicallyVerifiedSOPP_sound hrepo,
    isHierarchicallyVerifiedSOPP_complete repo hnonneg htrunk⟩

/-- Outcome tag returned by one iteration of Algorithm 1 (`alg:feasibility_check`), recording
which stage resolved feasibility or infeasibility. -/
inductive HierarchicalSOPPOutcome
  /-- Rejected at Stage 0 because total item area exceeds trunk area. -/
  | rejectedArea
  /-- Certified feasible at Stage 1 by the conservative MOS heuristic. -/
  | verifiedMOS
  /-- Certified feasible at Stage 2 by sequence-aware dominance against the verified repository. -/
  | verifiedDominance
  /-- Certified feasible at Stage 3 by exact CP verification. -/
  | verifiedExactCP
  /-- Rejected after Stages 1--3 all fail to certify feasibility. -/
  | rejectedInfeasible
  deriving DecidableEq

/-- Boolean feasibility decision decoded from a `HierarchicalSOPPOutcome`. -/
def HierarchicalSOPPOutcome.isFeasible : HierarchicalSOPPOutcome → Bool
  | .rejectedArea => false
  | .verifiedMOS => true
  | .verifiedDominance => true
  | .verifiedExactCP => true
  | .rejectedInfeasible => false
theorem HierarchicalSOPPOutcome.isFeasible_def (o : HierarchicalSOPPOutcome) :
    o.isFeasible = match o with
      | .rejectedArea => false
      | .verifiedMOS => true
      | .verifiedDominance => true
      | .verifiedExactCP => true
      | .rejectedInfeasible => false := rfl
@[simp] theorem HierarchicalSOPPOutcome.isFeasible_rejectedArea :
    HierarchicalSOPPOutcome.rejectedArea.isFeasible = false := rfl
@[simp] theorem HierarchicalSOPPOutcome.isFeasible_verifiedMOS :
    HierarchicalSOPPOutcome.verifiedMOS.isFeasible = true := rfl
@[simp] theorem HierarchicalSOPPOutcome.isFeasible_verifiedDominance :
    HierarchicalSOPPOutcome.verifiedDominance.isFeasible = true := rfl
@[simp] theorem HierarchicalSOPPOutcome.isFeasible_verifiedExactCP :
    HierarchicalSOPPOutcome.verifiedExactCP.isFeasible = true := rfl
@[simp] theorem HierarchicalSOPPOutcome.isFeasible_rejectedInfeasible :
    HierarchicalSOPPOutcome.rejectedInfeasible.isFeasible = false := rfl

/-- Heuristic-first hierarchical decision function (Algorithm 1, lines 4--15:
area prescreening → MOS heuristic → dominance screening → exact CP). -/
noncomputable def hierarchicalVerifySOPP {N R : Type*} [DecidableEq R]
    (repo : Finset (Σ n, SOPPState n)) (inst : PDPInstance N R) (κ : List N) (S : Finset R)
    (ℓ : ℕ) (Jfix : Finset R) (fixed : R → Placement) : HierarchicalSOPPOutcome := by
  classical
  exact
    if ¬ PassesAreaPrescreen inst κ S ℓ then .rejectedArea
    else if ∃ π, CertifiedByMOS inst κ S ℓ Jfix fixed π then .verifiedMOS
    else if ∃ π, CertifiedByDominance repo inst κ S ℓ Jfix fixed π then .verifiedDominance
    else if ∃ π, CertifiedByExactCP inst κ S ℓ Jfix fixed π then .verifiedExactCP
    else .rejectedInfeasible
theorem hierarchicalVerifySOPP_def {N R : Type*} [DecidableEq R]
    (repo : Finset (Σ n, SOPPState n)) (inst : PDPInstance N R) (κ : List N) (S : Finset R)
    (ℓ : ℕ) (Jfix : Finset R) (fixed : R → Placement) :
    hierarchicalVerifySOPP repo inst κ S ℓ Jfix fixed = (by
      classical
      exact
        if ¬ PassesAreaPrescreen inst κ S ℓ then .rejectedArea
        else if ∃ π, CertifiedByMOS inst κ S ℓ Jfix fixed π then .verifiedMOS
        else if ∃ π, CertifiedByDominance repo inst κ S ℓ Jfix fixed π then .verifiedDominance
        else if ∃ π, CertifiedByExactCP inst κ S ℓ Jfix fixed π then .verifiedExactCP
        else .rejectedInfeasible) := rfl

/-- Dominance-first hierarchical decision function (`1main.tex` line 183:
area prescreening → dominance screening → MOS heuristic → exact CP). -/
noncomputable def hierarchicalVerifySOPPDomFirst {N R : Type*} [DecidableEq R]
    (repo : Finset (Σ n, SOPPState n)) (inst : PDPInstance N R) (κ : List N) (S : Finset R)
    (ℓ : ℕ) (Jfix : Finset R) (fixed : R → Placement) : HierarchicalSOPPOutcome := by
  classical
  exact
    if ¬ PassesAreaPrescreen inst κ S ℓ then .rejectedArea
    else if ∃ π, CertifiedByDominance repo inst κ S ℓ Jfix fixed π then .verifiedDominance
    else if ∃ π, CertifiedByMOS inst κ S ℓ Jfix fixed π then .verifiedMOS
    else if ∃ π, CertifiedByExactCP inst κ S ℓ Jfix fixed π then .verifiedExactCP
    else .rejectedInfeasible
theorem hierarchicalVerifySOPPDomFirst_def {N R : Type*} [DecidableEq R]
    (repo : Finset (Σ n, SOPPState n)) (inst : PDPInstance N R) (κ : List N) (S : Finset R)
    (ℓ : ℕ) (Jfix : Finset R) (fixed : R → Placement) :
    hierarchicalVerifySOPPDomFirst repo inst κ S ℓ Jfix fixed = (by
      classical
      exact
        if ¬ PassesAreaPrescreen inst κ S ℓ then .rejectedArea
        else if ∃ π, CertifiedByDominance repo inst κ S ℓ Jfix fixed π then .verifiedDominance
        else if ∃ π, CertifiedByMOS inst κ S ℓ Jfix fixed π then .verifiedMOS
        else if ∃ π, CertifiedByExactCP inst κ S ℓ Jfix fixed π then .verifiedExactCP
        else .rejectedInfeasible) := rfl

/-- Acceptance of `hierarchicalVerifySOPP` equals `IsHierarchicallyVerifiedSOPP`. -/
theorem hierarchicalVerifySOPP_isFeasible_iff {N R : Type*} [DecidableEq R]
    (repo : Finset (Σ n, SOPPState n)) (inst : PDPInstance N R) (κ : List N) (S : Finset R)
    (ℓ : ℕ) (Jfix : Finset R) (fixed : R → Placement) :
    (hierarchicalVerifySOPP repo inst κ S ℓ Jfix fixed).isFeasible = true ↔
      IsHierarchicallyVerifiedSOPP repo inst κ S ℓ Jfix fixed := by
  rw [hierarchicalVerifySOPP_def, isHierarchicallyVerifiedSOPP_iff_exists]
  by_cases hA : PassesAreaPrescreen inst κ S ℓ
  · by_cases hM : ∃ π, CertifiedByMOS inst κ S ℓ Jfix fixed π
    · split_ifs
      exact ⟨fun _ ↦ let ⟨π, hπ⟩ := hM; ⟨π, hA, Or.inl hπ⟩, fun _ ↦ rfl⟩
    · by_cases hD : ∃ π, CertifiedByDominance repo inst κ S ℓ Jfix fixed π
      · split_ifs
        exact ⟨fun _ ↦ let ⟨π, hπ⟩ := hD; ⟨π, hA, Or.inr (Or.inl hπ)⟩, fun _ ↦ rfl⟩
      · by_cases hC : ∃ π, CertifiedByExactCP inst κ S ℓ Jfix fixed π
        · split_ifs
          exact ⟨fun _ ↦ let ⟨π, hπ⟩ := hC; ⟨π, hA, Or.inr (Or.inr hπ)⟩, fun _ ↦ rfl⟩
        · split_ifs
          refine ⟨fun h ↦ Bool.noConfusion h, fun ⟨π, _, h⟩ ↦ ?_⟩
          rcases h with h1 | h2 | h3 <;>
            [exact absurd ⟨π, h1⟩ hM; exact absurd ⟨π, h2⟩ hD; exact absurd ⟨π, h3⟩ hC]
  · split_ifs
    exact ⟨fun h ↦ Bool.noConfusion h, fun ⟨_, hA', _⟩ ↦ absurd hA' hA⟩

/-- **Equivalence of Stage Ordering (`1main.tex` line 183)**: swapping Stage 1 (MOS heuristic) and
Stage 2 (dominance screening) produces the exact same Boolean feasibility decision. -/
theorem hierarchicalVerifySOPP_isFeasible_eq_domFirst {N R : Type*} [DecidableEq R]
    (repo : Finset (Σ n, SOPPState n)) (inst : PDPInstance N R) (κ : List N) (S : Finset R)
    (ℓ : ℕ) (Jfix : Finset R) (fixed : R → Placement) :
    (hierarchicalVerifySOPP repo inst κ S ℓ Jfix fixed).isFeasible =
      (hierarchicalVerifySOPPDomFirst repo inst κ S ℓ Jfix fixed).isFeasible := by
  rw [hierarchicalVerifySOPP_def, hierarchicalVerifySOPPDomFirst_def]
  split_ifs <;> rfl

/-- **Exactness of Algorithm 1 per SOPP**: against any verified repository under nonnegative
dimensions, `hierarchicalVerifySOPP` returns a feasible outcome if and only if the SOPP admits a
feasible packing plan respecting `fixed` on `Jfix`. -/
theorem hierarchicalVerifySOPP_exact {N R : Type*} [DecidableEq R]
    {repo : Finset (Σ n, SOPPState n)} {inst : PDPInstance N R} {κ : List N} {S : Finset R}
    {ℓ : ℕ} {Jfix : Finset R} {fixed : R → Placement}
    (hrepo : IsVerifiedRepo inst.trunk repo)
    (hnonneg : ∀ r ∈ soppAt inst κ S ℓ, (inst.item r).IsNonneg)
    (htrunk : inst.trunk.IsNonneg) :
    (hierarchicalVerifySOPP repo inst κ S ℓ Jfix fixed).isFeasible = true ↔
      ∃ π : R → Placement,
        IsSOPPPackingPlan inst κ S ℓ π ∧ RespectsFixed (soppAt inst κ S ℓ) Jfix fixed π :=
  (hierarchicalVerifySOPP_isFeasible_iff repo inst κ S ℓ Jfix fixed).trans
    (isHierarchicallyVerifiedSOPP_iff hrepo hnonneg htrunk)

end HierarchicalSingleSOPP

/-! ### 4. Hierarchical Route-Level Soundness -/

section HierarchicalRouteSoundness

/-- **Hierarchical route-level soundness (dynamic repository)**: if every NDPA `ℓ ∈ ndpaIndices`
is certified by Stage 1 (MOS), Stage 2 (dominance against a verified repository `repos ℓ`), or
Stage 3 (exact CP) while sequentially fixing shared items from all earlier NDPAs, then the entire
route is packing-feasible (`IsRoutePackingFeasible`). -/
theorem hierarchical_route_sound {N R : Type*} [DecidableEq R]
    {inst : PDPInstance N R} {κ : List N} {S : Finset R}
    (hwf : inst.IsWellFormed) (hdep : StartsAndEndsAtDepot inst κ)
    (hS : ServesRequestsOnce inst κ S)
    (repos : ℕ → Finset (Σ n, SOPPState n))
    (hrepos : ∀ ℓ ∈ ndpaIndices inst κ S, IsVerifiedRepo inst.trunk (repos ℓ))
    (π : ℕ → R → Placement)
    (hcert : ∀ ℓ ∈ ndpaIndices inst κ S,
      ∃ (Jfix : Finset R) (fixed : R → Placement),
        (∀ ℓ' ∈ ndpaIndices inst κ S, ℓ' < ℓ →
          ∀ r ∈ soppAt inst κ S ℓ', r ∈ soppAt inst κ S ℓ → r ∈ Jfix ∧ fixed r = π ℓ' r) ∧
        IsHierarchicallyCertifiedPlan (repos ℓ) inst κ S ℓ Jfix fixed (π ℓ)) :
    IsRoutePackingFeasible inst κ S := by
  rw [route_packing_feasible_iff_sopp inst κ S hwf hdep hS]
  have hlocal : ∀ ℓ ∈ ndpaIndices inst κ S,
      IsSOPPPackingPlan inst κ S ℓ (π ℓ) ∧
        ∀ ℓ' ∈ ndpaIndices inst κ S, ℓ' < ℓ →
          ∀ r ∈ soppAt inst κ S ℓ', r ∈ soppAt inst κ S ℓ → π ℓ r = π ℓ' r := by
    intro ℓ hℓ
    obtain ⟨Jfix, fixed, hinh, hplan⟩ := hcert ℓ hℓ
    have ⟨hsopp, hresp⟩ := hplan.isSOPPPackingPlan (hrepos ℓ hℓ)
    refine ⟨hsopp, fun ℓ' hℓ' hlt r hr' hr ↦ ?_⟩
    obtain ⟨hrJ, hfixr⟩ := hinh ℓ' hℓ' hlt r hr' hr
    exact (hresp r hr hrJ).trans hfixr
  refine ⟨π, fun ℓ hℓ ↦ (hlocal ℓ hℓ).1, fun ℓ₁ hℓ₁ ℓ₂ hℓ₂ r hr₁ hr₂ ↦ ?_⟩
  rcases lt_trichotomy ℓ₁ ℓ₂ with hlt | rfl | hgt
  · exact ((hlocal ℓ₂ hℓ₂).2 ℓ₁ hℓ₁ hlt r hr₁ hr₂).symm
  · rfl
  · exact (hlocal ℓ₁ hℓ₁).2 ℓ₂ hℓ₂ hgt r hr₂ hr₁

/-- A sequential hierarchical verification trace across `orderedNDPAIndices inst κ S` against a
fixed verified repository `repo`. -/
def IsHierarchicalRouteTrace {N R : Type*} [DecidableEq R]
    (repo : Finset (Σ n, SOPPState n)) (inst : PDPInstance N R) (κ : List N) (S : Finset R)
    (π : ℕ → R → Placement) : Prop :=
  ∀ ℓ ∈ orderedNDPAIndices inst κ S,
    ∃ (Jfix : Finset R) (fixed : R → Placement),
      (∀ ℓ' ∈ orderedNDPAIndices inst κ S, ℓ' < ℓ →
        ∀ r ∈ soppAt inst κ S ℓ', r ∈ soppAt inst κ S ℓ → r ∈ Jfix ∧ fixed r = π ℓ' r) ∧
      IsHierarchicallyCertifiedPlan repo inst κ S ℓ Jfix fixed (π ℓ)
theorem isHierarchicalRouteTrace_def {N R : Type*} [DecidableEq R]
    (repo : Finset (Σ n, SOPPState n)) (inst : PDPInstance N R) (κ : List N) (S : Finset R)
    (π : ℕ → R → Placement) :
    IsHierarchicalRouteTrace repo inst κ S π =
      (∀ ℓ ∈ orderedNDPAIndices inst κ S,
        ∃ (Jfix : Finset R) (fixed : R → Placement),
          (∀ ℓ' ∈ orderedNDPAIndices inst κ S, ℓ' < ℓ →
            ∀ r ∈ soppAt inst κ S ℓ', r ∈ soppAt inst κ S ℓ → r ∈ Jfix ∧ fixed r = π ℓ' r) ∧
          IsHierarchicallyCertifiedPlan repo inst κ S ℓ Jfix fixed (π ℓ)) := rfl
@[simp, grind =] theorem isHierarchicalRouteTrace_iff {N R : Type*} [DecidableEq R]
    {repo : Finset (Σ n, SOPPState n)} {inst : PDPInstance N R} {κ : List N} {S : Finset R}
    {π : ℕ → R → Placement} :
    IsHierarchicalRouteTrace repo inst κ S π ↔
      ∀ ℓ ∈ orderedNDPAIndices inst κ S,
        ∃ (Jfix : Finset R) (fixed : R → Placement),
          (∀ ℓ' ∈ orderedNDPAIndices inst κ S, ℓ' < ℓ →
            ∀ r ∈ soppAt inst κ S ℓ', r ∈ soppAt inst κ S ℓ → r ∈ Jfix ∧ fixed r = π ℓ' r) ∧
          IsHierarchicallyCertifiedPlan repo inst κ S ℓ Jfix fixed (π ℓ) := Iff.rfl

/-- Soundness of `IsHierarchicalRouteTrace`: any complete sequential hierarchical route trace
against a verified repository certifies `IsRoutePackingFeasible`. -/
theorem IsHierarchicalRouteTrace.isRoutePackingFeasible {N R : Type*} [DecidableEq R]
    {repo : Finset (Σ n, SOPPState n)} {inst : PDPInstance N R} {κ : List N} {S : Finset R}
    {π : ℕ → R → Placement} (hwf : inst.IsWellFormed) (hdep : StartsAndEndsAtDepot inst κ)
    (hS : ServesRequestsOnce inst κ S) (hrepo : IsVerifiedRepo inst.trunk repo)
    (htrace : IsHierarchicalRouteTrace repo inst κ S π) :
    IsRoutePackingFeasible inst κ S := by
  refine hierarchical_route_sound hwf hdep hS (fun _ ↦ repo) (fun _ _ ↦ hrepo) π fun ℓ hℓ ↦ ?_
  have hℓo : ℓ ∈ orderedNDPAIndices inst κ S :=
    mem_orderedNDPAIndices_iff.mpr (mem_ndpaIndices_iff.mp hℓ)
  obtain ⟨Jfix, fixed, hinh, hcert⟩ := htrace ℓ hℓo
  exact ⟨Jfix, fixed, fun ℓ' hℓ' ↦
    hinh ℓ' (mem_orderedNDPAIndices_iff.mpr (mem_ndpaIndices_iff.mp hℓ')), hcert⟩

/-- Every conservative MOS route trace embeds into Stage 1 of the hierarchical framework under
nonnegative item and trunk dimensions. -/
theorem IsMOSRouteTrace.isHierarchicalRouteTrace {N R : Type*} [DecidableEq R]
    (repo : Finset (Σ n, SOPPState n)) {inst : PDPInstance N R} {κ : List N} {S : Finset R}
    {π : ℕ → R → Placement} (hnonneg : ∀ r ∈ S, (inst.item r).IsNonneg)
    (htrunk : inst.trunk.IsNonneg) (htrace : IsMOSRouteTrace inst κ S π) :
    IsHierarchicalRouteTrace repo inst κ S π := by
  intro ℓ hℓ
  obtain ⟨Jfix, rem, ms, msFinal, π₀, hcov, hdisj, hinh, hcp0, hval0, htr⟩ := htrace ℓ hℓ
  have hmos : CertifiedByMOS inst κ S ℓ Jfix π₀ (π ℓ) :=
    ⟨rem, ms, msFinal, π₀, hcov, hdisj, hcp0, hval0, htr⟩
  have harea : PassesAreaPrescreen inst κ S ℓ := by
    rw [passesAreaPrescreen_iff, soppTotalArea_apply, soppAt_eq_onboardAt]
    exact sum_area_le_of_isGeomFeasibleOn hmos.isSOPPPackingPlan.1.1
      (fun r hr ↦ hnonneg r (onboardAt_subset inst κ S ℓ hr)) htrunk.1 htrunk.2
  exact ⟨Jfix, π₀, hinh, harea, Or.inl hmos⟩

/-- Dynamic repository-updating sequential execution trace of Algorithm 1
(`alg:feasibility_check`, lines 3--16 & §5.2) over a list of NDPA indices: Stage 1 (MOS) and
Stage 2 (dominance) leave the verified repository unchanged, while Stage 3 (exact CP) updates the
repository via unconditional `insertSOPP` or threshold-gated `insertSOPPIfAdmitted`. -/
inductive IsHierarchicalDynamicTrace {N R : Type*} [DecidableEq R]
    {inst : PDPInstance N R} {κ : List N} {S : Finset R}
    (hwf : inst.IsWellFormed) (hS : ServesRequestsOnce inst κ S)
    (π : ℕ → R → Placement) :
    List ℕ → List ℕ → Finset (Σ n, SOPPState n) → Finset (Σ n, SOPPState n) → Prop
  | nil (seen : List ℕ) (repo : Finset (Σ n, SOPPState n)) :
      IsHierarchicalDynamicTrace hwf hS π seen [] repo repo
  | cons {seen : List ℕ} {ℓ : ℕ} {rest : List ℕ}
      {repo repoMid repoFinal : Finset (Σ n, SOPPState n)}
      (Jfix : Finset R) (fixed : R → Placement)
      (hinh : ∀ ℓ' ∈ seen, ℓ' < ℓ →
        ∀ r ∈ soppAt inst κ S ℓ', r ∈ soppAt inst κ S ℓ → r ∈ Jfix ∧ fixed r = π ℓ' r)
      (harea : PassesAreaPrescreen inst κ S ℓ)
      (hstage :
        (CertifiedByMOS inst κ S ℓ Jfix fixed (π ℓ) ∧ repoMid = repo) ∨
        (CertifiedByDominance repo inst κ S ℓ Jfix fixed (π ℓ) ∧ repoMid = repo) ∨
        (CertifiedByExactCP inst κ S ℓ Jfix fixed (π ℓ) ∧
          (repoMid = insertSOPP repo ⟨_, SOPPState.ofRouteSOPP hwf hS ℓ (π ℓ)⟩ ∨
           ∃ branchCount entryThresh,
             repoMid = insertSOPPIfAdmitted repo ⟨_, SOPPState.ofRouteSOPP hwf hS ℓ (π ℓ)⟩
               branchCount entryThresh)))
      (htail : IsHierarchicalDynamicTrace hwf hS π (ℓ :: seen) rest repoMid repoFinal) :
      IsHierarchicalDynamicTrace hwf hS π seen (ℓ :: rest) repo repoFinal

private lemma isVerifiedRepo_step_of_dynamicStage {N R : Type*} [DecidableEq R]
    {inst : PDPInstance N R} {κ : List N} {S : Finset R}
    (hwf : inst.IsWellFormed) (hS : ServesRequestsOnce inst κ S)
    {repo repoMid : Finset (Σ n, SOPPState n)} {ℓ : ℕ} {Jfix : Finset R}
    {fixed πℓ : R → Placement} (hrepo : IsVerifiedRepo inst.trunk repo)
    (hstage :
      (CertifiedByMOS inst κ S ℓ Jfix fixed πℓ ∧ repoMid = repo) ∨
      (CertifiedByDominance repo inst κ S ℓ Jfix fixed πℓ ∧ repoMid = repo) ∨
      (CertifiedByExactCP inst κ S ℓ Jfix fixed πℓ ∧
        (repoMid = insertSOPP repo ⟨_, SOPPState.ofRouteSOPP hwf hS ℓ πℓ⟩ ∨
         ∃ branchCount entryThresh,
           repoMid = insertSOPPIfAdmitted repo ⟨_, SOPPState.ofRouteSOPP hwf hS ℓ πℓ⟩
             branchCount entryThresh))) :
    IsVerifiedRepo inst.trunk repoMid ∧ repo ⊆ repoMid := by
  rcases hstage with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨hcp, hupd⟩
  · exact ⟨hrepo, Finset.Subset.rfl⟩
  · exact ⟨hrepo, Finset.Subset.rfl⟩
  · have hval : (SOPPState.ofRouteSOPP hwf hS ℓ πℓ).IsValid :=
      SOPPState.ofRouteSOPP_isValid hwf hS (certifiedByExactCP_iff.mp hcp).1
    rcases hupd with rfl | ⟨bc, et, rfl⟩
    · exact ⟨hrepo.insertSOPP rfl hval, subset_insertSOPP repo _⟩
    · exact ⟨hrepo.insertSOPPIfAdmitted rfl hval bc et, subset_insertSOPPIfAdmitted repo _ bc et⟩

/-- Monotonicity of the verified SOPP repository across Algorithm 1 execution. -/
theorem IsHierarchicalDynamicTrace.repo_subset {N R : Type*} [DecidableEq R]
    {inst : PDPInstance N R} {κ : List N} {S : Finset R}
    {hwf : inst.IsWellFormed} {hS : ServesRequestsOnce inst κ S}
    {π : ℕ → R → Placement} {seen rest : List ℕ} {repo repoFinal : Finset (Σ n, SOPPState n)}
    (hrepo : IsVerifiedRepo inst.trunk repo)
    (htrace : IsHierarchicalDynamicTrace hwf hS π seen rest repo repoFinal) :
    repo ⊆ repoFinal := by
  induction htrace with
  | nil _ _ => exact Finset.Subset.rfl
  | cons _ _ _ _ hstage htail ih =>
    have ⟨hmid, hsub1⟩ := isVerifiedRepo_step_of_dynamicStage hwf hS hrepo hstage
    exact hsub1.trans (ih hmid)

/-- Preservation of `IsVerifiedRepo` across Algorithm 1 dynamic updates (`\bar\Psi ← \bar\Psi ∪ {ψ}`
and threshold-gated admission §5.2). -/
theorem IsHierarchicalDynamicTrace.isVerifiedRepo {N R : Type*} [DecidableEq R]
    {inst : PDPInstance N R} {κ : List N} {S : Finset R}
    {hwf : inst.IsWellFormed} {hS : ServesRequestsOnce inst κ S}
    {π : ℕ → R → Placement} {seen rest : List ℕ} {repo repoFinal : Finset (Σ n, SOPPState n)}
    (hrepo : IsVerifiedRepo inst.trunk repo)
    (htrace : IsHierarchicalDynamicTrace hwf hS π seen rest repo repoFinal) :
    IsVerifiedRepo inst.trunk repoFinal := by
  induction htrace with
  | nil _ _ => exact hrepo
  | cons _ _ _ _ hstage htail ih =>
    exact ih (isVerifiedRepo_step_of_dynamicStage hwf hS hrepo hstage).1

private lemma isHierarchicalDynamicTrace_exists_cert {N R : Type*} [DecidableEq R]
    {inst : PDPInstance N R} {κ : List N} {S : Finset R}
    {hwf : inst.IsWellFormed} {hS : ServesRequestsOnce inst κ S}
    {π : ℕ → R → Placement} {seen rest : List ℕ} {repo repoFinal : Finset (Σ n, SOPPState n)}
    (hpair : rest.Pairwise (· < ·)) (hrepo : IsVerifiedRepo inst.trunk repo)
    (htrace : IsHierarchicalDynamicTrace hwf hS π seen rest repo repoFinal) :
    ∀ ℓ ∈ rest,
      ∃ (repoℓ : Finset (Σ n, SOPPState n)) (Jfix : Finset R) (fixed : R → Placement),
        IsVerifiedRepo inst.trunk repoℓ ∧
        (∀ ℓ' ∈ seen, ℓ' < ℓ →
          ∀ r ∈ soppAt inst κ S ℓ', r ∈ soppAt inst κ S ℓ → r ∈ Jfix ∧ fixed r = π ℓ' r) ∧
        (∀ ℓ' ∈ rest, ℓ' < ℓ →
          ∀ r ∈ soppAt inst κ S ℓ', r ∈ soppAt inst κ S ℓ → r ∈ Jfix ∧ fixed r = π ℓ' r) ∧
        IsHierarchicallyCertifiedPlan repoℓ inst κ S ℓ Jfix fixed (π ℓ) := by
  induction htrace with
  | nil _ _ => exact fun _ hℓ ↦ absurd hℓ List.not_mem_nil
  | @cons seen ℓ₀ rest repo repoMid repoFinal Jfix fixed hinh harea hstage htail ih =>
    intro ℓ hℓ
    have hhead_lt := (List.pairwise_cons.mp hpair).1
    have htail_pair := (List.pairwise_cons.mp hpair).2
    rcases List.mem_cons.mp hℓ with rfl | hℓ_rest
    · have hcert : IsHierarchicallyCertifiedPlan repo inst κ S ℓ Jfix fixed (π ℓ) := by
        refine ⟨harea, ?_⟩
        rcases hstage with ⟨hm, _⟩ | ⟨hd, _⟩ | ⟨hc, _⟩
        · exact Or.inl hm
        · exact Or.inr (Or.inl hd)
        · exact Or.inr (Or.inr hc)
      refine ⟨repo, Jfix, fixed, hrepo, hinh, fun ℓ' hℓ' hlt ↦ ?_, hcert⟩
      rcases List.mem_cons.mp hℓ' with rfl | hℓ'_rest
      · exact absurd hlt (lt_irrefl _)
      · exact absurd (hhead_lt ℓ' hℓ'_rest) (lt_asymm hlt)
    · have hmid := (isVerifiedRepo_step_of_dynamicStage hwf hS hrepo hstage).1
      obtain ⟨repoℓ, Jfix', fixed', hrepoℓ, hinh_seen, hinh_rest, hcert⟩ :=
        ih htail_pair hmid ℓ hℓ_rest
      refine ⟨repoℓ, Jfix', fixed', hrepoℓ,
        fun ℓ' hℓ' hlt ↦ hinh_seen ℓ' (List.mem_cons_of_mem ℓ₀ hℓ') hlt,
        fun ℓ' hℓ' hlt ↦ ?_, hcert⟩
      rcases List.mem_cons.mp hℓ' with rfl | hℓ'_rest
      · exact hinh_seen ℓ' (List.mem_cons_self ..) hlt
      · exact hinh_rest ℓ' hℓ'_rest hlt

/-- **End-to-end soundness of Algorithm 1 with dynamic repository updates**: any complete trace
across `orderedNDPAIndices inst κ S` starting from a verified repository `repo` certifies
`IsRoutePackingFeasible inst κ S`. -/
theorem IsHierarchicalDynamicTrace.isRoutePackingFeasible {N R : Type*} [DecidableEq R]
    {inst : PDPInstance N R} {κ : List N} {S : Finset R}
    {hwf : inst.IsWellFormed} (hdep : StartsAndEndsAtDepot inst κ)
    {hS : ServesRequestsOnce inst κ S} {π : ℕ → R → Placement}
    {repo repoFinal : Finset (Σ n, SOPPState n)} (hrepo : IsVerifiedRepo inst.trunk repo)
    (htrace : IsHierarchicalDynamicTrace hwf hS π [] (orderedNDPAIndices inst κ S) repo repoFinal) :
    IsRoutePackingFeasible inst κ S := by
  classical
  have hcert := isHierarchicalDynamicTrace_exists_cert (orderedNDPAIndices_pairwise_lt inst κ S)
    hrepo htrace
  let repos : ℕ → Finset (Σ n, SOPPState n) := fun ℓ ↦
    if h : ℓ ∈ orderedNDPAIndices inst κ S then (hcert ℓ h).choose else repo
  refine hierarchical_route_sound hwf hdep hS repos (fun ℓ hℓ ↦ ?_) π (fun ℓ hℓ ↦ ?_)
  · have hℓo := mem_orderedNDPAIndices_iff.mpr (mem_ndpaIndices_iff.mp hℓ)
    simp only [repos, hℓo, ↓reduceDIte]
    exact (hcert ℓ hℓo).choose_spec.choose_spec.choose_spec.1
  · have hℓo := mem_orderedNDPAIndices_iff.mpr (mem_ndpaIndices_iff.mp hℓ)
    simp only [repos, hℓo, ↓reduceDIte]
    obtain ⟨Jfix, fixed, _, _, hinh, hplan⟩ := (hcert ℓ hℓo).choose_spec
    exact ⟨Jfix, fixed, fun ℓ' hℓ' ↦
      hinh ℓ' (mem_orderedNDPAIndices_iff.mpr (mem_ndpaIndices_iff.mp hℓ')), hplan⟩

end HierarchicalRouteSoundness

/-! ### 5. Concrete End-to-End Stage 2 Dominance Witness -/

section ConcreteWitness

/-- Reference SOPP state built from `witnessBinRef` in `witnessTrunk` (`40 × 20`). -/
def witnessRefSOPPState : SOPPState 3 where
  trunk := witnessTrunk
  item := witnessBinItem
  ordIp := witnessBinOrdIp
  ordId := witnessBinOrdId
  plan := witnessBinRef

/-- Query SOPP state built from `witnessPieceItem` with reverse-pickup order `witnessPieceOrdJp`
and delivery order `witnessPieceOrdJd`. -/
def witnessQuerySOPPState : SOPPState 3 where
  trunk := witnessTrunk
  item := witnessPieceItem
  ordIp := witnessPieceOrdJp
  ordId := witnessPieceOrdJd
  plan := witnessFullPlan

/-- Concrete singleton verified SOPP repository containing `witnessRefSOPPState`. -/
def witnessVerifiedRepo : Finset (Σ n, SOPPState n) := {⟨3, witnessRefSOPPState⟩}

/-- `witnessVerifiedRepo` satisfies the repository soundness invariant `IsVerifiedRepo` in the
`40 × 20` trunk. -/
theorem witnessVerifiedRepo_isVerifiedRepo :
    IsVerifiedRepo witnessTrunk witnessVerifiedRepo := by
  intro e he; rw [witnessVerifiedRepo, Finset.mem_singleton] at he
  subst he; exact ⟨rfl, witnessBinRef_feasible⟩

/-- Zero-false-negative retrieval check using the paper's baseline discretization widths
(`ΔA = 160`, `ΔS = 1`, `ΔM = 16`): `witnessRefSOPPState` is retrieved from `witnessVerifiedRepo`
for `witnessQuerySOPPState`. -/
theorem witnessVerifiedRepo_mem_retrievedCandidates :
    (⟨3, witnessRefSOPPState⟩ : Σ n, SOPPState n) ∈
      repoRetrievedCandidates witnessVerifiedRepo 160 1 16 ⟨3, witnessQuerySOPPState⟩ :=
  mem_repoRetrievedCandidates_of_dominates (Finset.mem_singleton_self _)
    (by norm_num) (by norm_num) (by norm_num)
    (fun j ↦ (witness_items_positive.2 j).isNonneg)
    (fun i ↦ (witness_items_positive.1 i).isNonneg)
    witnessFull_isDominatedBy

/-- Concrete 3-request 2P-PDP instance in the `40 × 20` trunk whose items are `witnessPieceItem`. -/
def hierWitnessInstance : PDPInstance (Fin 7) (Fin 3) where
  depot := 0
  pickupNode := fun r ↦ ⟨r.1 + 1, by omega⟩
  deliveryNode := fun r ↦ ⟨r.1 + 4, by omega⟩
  dist := fun u v ↦ if u = v then 0 else 10
  item := witnessPieceItem
  trunk := witnessTrunk
  maxDist := 300

/-- Concrete 8-node route `depot → p0 → p2 → p1 → d0 → d1 → d2 → depot`, whose unique NDPA at
`ℓ = 3` induces reverse-pickup order `witnessPieceOrdJp` and delivery order `witnessPieceOrdJd`. -/
def hierWitnessRoute : List (Fin 7) := [0, 1, 3, 2, 4, 5, 6, 0]

/-- `hierWitnessInstance` satisfies `PDPInstance.IsWellFormed`. -/
theorem hierWitnessInstance_isWellFormed : hierWitnessInstance.IsWellFormed := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro r₁ r₂ h; ext; have := congrArg Fin.val h; change r₁.1 + 1 = r₂.1 + 1 at this; omega
  · intro r₁ r₂ h; ext; have := congrArg Fin.val h; change r₁.1 + 4 = r₂.1 + 4 at this; omega
  · intro r h; have := congrArg Fin.val h; change r.1 + 1 = 0 at this; omega
  · intro r h; have := congrArg Fin.val h; change r.1 + 4 = 0 at this; omega
  · intro r₁ r₂ h; have := congrArg Fin.val h; change r₁.1 + 1 = r₂.1 + 4 at this; omega

/-- `hierWitnessRoute` satisfies routing feasibility (R1)--(R3) for `Finset.univ`. -/
theorem hierWitnessRoute_isRoutingFeasible :
    IsRoutingFeasible hierWitnessInstance hierWitnessRoute Finset.univ := by
  refine ⟨⟨by decide, rfl, rfl, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro t ht ht0 htl
    have ht7 : t < 7 := by have : t + 1 < 8 := htl; omega
    interval_cases t <;> simp [hierWitnessRoute, hierWitnessInstance]
  · intro r _
    fin_cases r <;> [refine ⟨1, 4, ?_⟩; refine ⟨3, 5, ?_⟩; refine ⟨2, 6, ?_⟩] <;>
      exact ⟨by omega, by simp [hierWitnessRoute],
        fun t ht ↦ by have ht8 : t < 8 := ht; interval_cases t <;>
          simp [hierWitnessRoute, hierWitnessInstance],
        fun t ht ↦ by have ht8 : t < 8 := ht; interval_cases t <;>
          simp [hierWitnessRoute, hierWitnessInstance]⟩
  · intro t ht ht0 htl
    have ht7 : t < 7 := by have : t + 1 < 8 := htl; omega
    interval_cases t
    · exact ⟨0, Finset.mem_univ _, Or.inl rfl⟩
    · exact ⟨2, Finset.mem_univ _, Or.inl rfl⟩
    · exact ⟨1, Finset.mem_univ _, Or.inl rfl⟩
    · exact ⟨0, Finset.mem_univ _, Or.inr rfl⟩
    · exact ⟨1, Finset.mem_univ _, Or.inr rfl⟩
    · exact ⟨2, Finset.mem_univ _, Or.inr rfl⟩
  · rw [withinDistanceLimit_iff, routeDistance_def, routeArcs_def]
    simp [hierWitnessRoute, hierWitnessInstance]; norm_num

private lemma hierWitness_pickupPos_eq (r : Fin 3) :
    pickupPos hierWitnessInstance hierWitnessRoute r =
      match r with | 0 => 1 | 1 => 3 | 2 => 2 := by
  fin_cases r <;> simp [hierWitnessRoute, hierWitnessInstance]

private lemma hierWitness_deliveryPos_eq (r : Fin 3) :
    deliveryPos hierWitnessInstance hierWitnessRoute r =
      match r with | 0 => 4 | 1 => 5 | 2 => 6 := by
  fin_cases r <;> simp [hierWitnessRoute, hierWitnessInstance]

private lemma hierWitness_soppAt_three :
    soppAt hierWitnessInstance hierWitnessRoute Finset.univ 3 = Finset.univ := by
  ext r
  rw [soppAt_eq_onboardAt, mem_onboardAt_iff, hierWitness_pickupPos_eq, hierWitness_deliveryPos_eq]
  fin_cases r <;> simp

/-- Exact NDPA index set of `hierWitnessRoute` is `{3}`. -/
theorem hierWitness_ndpaIndices_eq :
    ndpaIndices hierWitnessInstance hierWitnessRoute Finset.univ = {3} := by
  ext ℓ
  simp only [mem_ndpaIndices_iff, isNDPAIndex_iff, isPickupPos_iff, isDeliveryPos_iff,
    Finset.mem_singleton]
  constructor
  · rintro ⟨⟨ht, r₁, _, hp⟩, ⟨_, r₂, _, hd⟩⟩
    have hℓ8 : ℓ < 8 := ht
    interval_cases ℓ <;> fin_cases r₁ <;> fin_cases r₂ <;>
      simp_all [hierWitnessRoute, hierWitnessInstance]
  · rintro rfl
    exact ⟨⟨by decide, 1, Finset.mem_univ _, rfl⟩, ⟨by decide, 0, Finset.mem_univ _, rfl⟩⟩

private lemma hierWitness_passesAreaPrescreen :
    PassesAreaPrescreen hierWitnessInstance hierWitnessRoute Finset.univ 3 := by
  rw [passesAreaPrescreen_iff, hierWitness_soppAt_three, soppTotalArea_apply]
  exact sum_area_le_of_isGeomFeasibleOn witnessFull_feasible.1
    (fun j _ ↦ (witness_items_positive.2 j).isNonneg)
    (by change (0 : ℝ) ≤ 40; norm_num) (by change (0 : ℝ) ≤ 20; norm_num)

/-- End-to-end Stage 2 certification: the SOPP at NDPA `ℓ = 3` of `hierWitnessRoute` is certified
by `CertifiedByDominance` from `witnessVerifiedRepo` without falling back to Stage 3 exact CP. -/
theorem hierWitness_certifiedByDominance :
    ∃ π, CertifiedByDominance witnessVerifiedRepo hierWitnessInstance hierWitnessRoute
      Finset.univ 3 ∅ witnessFullPlan π := by
  have hmem : ∀ r : Fin 3, r ∈ soppAt hierWitnessInstance hierWitnessRoute Finset.univ 3 := by
    intro r; rw [hierWitness_soppAt_three]; exact Finset.mem_univ r
  let eSub : Fin 3 ≃ {r // r ∈ soppAt hierWitnessInstance hierWitnessRoute Finset.univ 3} :=
    (Equiv.subtypeUnivEquiv hmem).symm
  let ordJp := witnessPieceOrdJp.trans eSub
  let ordJd := witnessPieceOrdJd.trans eSub
  obtain ⟨fp, fd, πp, πd, hP, hD, hCom⟩ := witnessFull_isDominatedBy
  refine ⟨extendPlacement ordJp πp, ⟨3, witnessRefSOPPState⟩, Finset.mem_singleton_self _, 3,
    ordJp, ordJd, ?_, ?_, fp, fd, πp, πd, hP, hD,
    fun j ↦ hCom j.1, fun j ↦ extendPlacement_of_mem ordJp πp j.2,
    fun _ _ h ↦ absurd h (Finset.notMem_empty _)⟩
  · intro u v hlt
    rw [nrpRel_iff, hierWitness_pickupPos_eq, hierWitness_pickupPos_eq]
    have hval : ∀ w : Fin 3, (ordJp w).1 = witnessPieceOrdJp w := fun _ ↦ rfl
    rw [hval u, hval v]
    fin_cases u <;> fin_cases v <;> (first | (exfalso; revert hlt; decide) | decide)
  · intro u v hlt
    rw [nrdRel_iff, hierWitness_deliveryPos_eq, hierWitness_deliveryPos_eq]
    have hval : ∀ w : Fin 3, (ordJd w).1 = witnessPieceOrdJd w := fun _ ↦ rfl
    rw [hval u, hval v]
    fin_cases u <;> fin_cases v <;> (first | (exfalso; revert hlt; decide) | decide)

/-- Dominance-first hierarchical verification resolves `hierWitnessRoute` strictly at Stage 2
(`.verifiedDominance`) without falling back to Stage 3 exact CP. -/
theorem hierWitness_verifyDomFirst_eq :
    hierarchicalVerifySOPPDomFirst witnessVerifiedRepo hierWitnessInstance hierWitnessRoute
      Finset.univ 3 ∅ witnessFullPlan = .verifiedDominance := by
  rw [hierarchicalVerifySOPPDomFirst_def]
  have hA := hierWitness_passesAreaPrescreen
  have hD := hierWitness_certifiedByDominance
  split_ifs
  rfl

/-- End-to-end route-level feasibility certified purely via Stage 2 dominance against
`witnessVerifiedRepo` and `IsHierarchicalRouteTrace.isRoutePackingFeasible`. -/
theorem hierWitness_isRoutePackingFeasible :
    IsRoutePackingFeasible hierWitnessInstance hierWitnessRoute Finset.univ := by
  obtain ⟨π, hπ⟩ := hierWitness_certifiedByDominance
  refine IsHierarchicalRouteTrace.isRoutePackingFeasible
    hierWitnessInstance_isWellFormed hierWitnessRoute_isRoutingFeasible.1
    hierWitnessRoute_isRoutingFeasible.2.1 witnessVerifiedRepo_isVerifiedRepo
    (π := fun _ ↦ π) fun ℓ hℓ ↦ ?_
  have hℓ3 : ℓ = 3 := by
    have hm := mem_ndpaIndices_iff.mpr (mem_orderedNDPAIndices_iff.mp hℓ)
    rw [hierWitness_ndpaIndices_eq, Finset.mem_singleton] at hm; exact hm
  subst hℓ3
  refine ⟨∅, witnessFullPlan, fun ℓ' hℓ' _ ↦ ?_,
    hierWitness_passesAreaPrescreen, Or.inr (Or.inl hπ)⟩
  have hm' := mem_ndpaIndices_iff.mpr (mem_orderedNDPAIndices_iff.mp hℓ')
  rw [hierWitness_ndpaIndices_eq, Finset.mem_singleton] at hm'; omega

/-- Concrete single-NDPA dynamic Algorithm 1 trace for `hierWitnessRoute` resolving at Stage 2
without modifying `witnessVerifiedRepo`. -/
theorem hierWitness_dynamicTrace :
    ∃ π, IsHierarchicalDynamicTrace hierWitnessInstance_isWellFormed
      hierWitnessRoute_isRoutingFeasible.2.1 π []
      (orderedNDPAIndices hierWitnessInstance hierWitnessRoute Finset.univ)
      witnessVerifiedRepo witnessVerifiedRepo := by
  obtain ⟨π, hπ⟩ := hierWitness_certifiedByDominance
  have hord : orderedNDPAIndices hierWitnessInstance hierWitnessRoute Finset.univ = [3] := by
    rw [orderedNDPAIndices_def, hierWitness_ndpaIndices_eq, Finset.sort_singleton]
  refine ⟨fun _ ↦ π, hord ▸ IsHierarchicalDynamicTrace.cons ∅ witnessFullPlan
    (fun _ h _ ↦ absurd h List.not_mem_nil) hierWitness_passesAreaPrescreen
    (Or.inr (Or.inl ⟨hπ, rfl⟩)) (IsHierarchicalDynamicTrace.nil _ _)⟩

/-- Concrete multi-NDPA dynamic Algorithm 1 trace on `witnessRoute` starting from `∅`: Stage 3
exact CP verifies NDPA `2` and inserts its `SOPPState`, then verifies NDPA `4` (preserving shared
item `1`) and inserts its `SOPPState`, yielding a 2-entry verified repository. -/
theorem witnessRoute_dynamicTrace_from_empty :
    ∃ repoFinal,
      IsHierarchicalDynamicTrace witnessInstance_isWellFormed
        witnessRoute_isRoutingFeasible.2.1 (fun _ ↦ witnessPlacements) []
        (orderedNDPAIndices witnessInstance witnessRoute witnessReqs) ∅ repoFinal ∧
      IsVerifiedRepo witnessInstance.trunk repoFinal ∧
      (∅ : Finset (Σ n, SOPPState n)) ⊂ repoFinal := by
  have hshared : ∀ r, r ∈ soppAt witnessInstance witnessRoute witnessReqs 2 →
      r ∈ soppAt witnessInstance witnessRoute witnessReqs 4 → r = 1 := by
    intro r hr2 hr4
    rw [soppAt_eq_onboardAt, mem_onboardAt_iff] at hr2 hr4
    rcases hr2 with ⟨_, hp2, hd2⟩; rcases hr4 with ⟨_, hp4, hd4⟩
    have hp : ∀ j : Fin 3, pickupPos witnessInstance witnessRoute j =
        ([0, 1, 2, 4, 3, 5, 6, 0] : List (Fin 7)).idxOf ⟨j.1 + 1, by omega⟩ :=
      fun j ↦ pickupPos_eq_idxOf witnessInstance witnessRoute j
    have hd : ∀ j : Fin 3, deliveryPos witnessInstance witnessRoute j =
        ([0, 1, 2, 4, 3, 5, 6, 0] : List (Fin 7)).idxOf ⟨j.1 + 4, by omega⟩ :=
      fun j ↦ deliveryPos_eq_idxOf witnessInstance witnessRoute j
    rw [hp] at hp2 hp4; rw [hd] at hd2 hd4; fin_cases r <;> revert hp2 hp4 hd2 hd4 <;> decide
  have hnn : ∀ j : Fin 3, (witnessInstance.item j).IsNonneg
    | 0 => ⟨by change (0 : ℝ) ≤ 10; norm_num, by change (0 : ℝ) ≤ 8; norm_num⟩
    | 1 => ⟨by change (0 : ℝ) ≤ 12; norm_num, by change (0 : ℝ) ≤ 10; norm_num⟩
    | 2 => ⟨by change (0 : ℝ) ≤ 7; norm_num, by change (0 : ℝ) ≤ 10; norm_num⟩
  have hArea : ∀ {ℓ}, IsSOPPPackingPlan witnessInstance witnessRoute witnessReqs ℓ
      witnessPlacements → PassesAreaPrescreen witnessInstance witnessRoute witnessReqs ℓ := by
    intro ℓ hs; rw [passesAreaPrescreen_iff, soppTotalArea_apply, soppAt_eq_onboardAt]
    exact sum_area_le_of_isGeomFeasibleOn hs.1 (fun j _ ↦ hnn j)
      (by change (0 : ℝ) ≤ 40; norm_num) (by change (0 : ℝ) ≤ 20; norm_num)
  let mkE := fun ℓ ↦ (⟨_, SOPPState.ofRouteSOPP witnessInstance_isWellFormed
    witnessRoute_isRoutingFeasible.2.1 ℓ witnessPlacements⟩ : Σ n, SOPPState n)
  let r1 := insertSOPP ∅ (mkE 2); let r2 := insertSOPP r1 (mkE 4)
  have htr : IsHierarchicalDynamicTrace witnessInstance_isWellFormed
      witnessRoute_isRoutingFeasible.2.1 (fun _ ↦ witnessPlacements) []
      (orderedNDPAIndices witnessInstance witnessRoute witnessReqs) ∅ r2 := by
    rw [witness_orderedNDPAIndices_eq]
    refine IsHierarchicalDynamicTrace.cons (repoMid := r1) ∅ witnessPlacements
      (fun _ h _ ↦ absurd h List.not_mem_nil) (hArea witness_sopp_feasible_at_ndpas.1)
      (Or.inr (Or.inr ⟨certifiedByExactCP_iff.mpr ⟨witness_sopp_feasible_at_ndpas.1,
        fun _ _ h ↦ absurd h (Finset.notMem_empty _)⟩, Or.inl rfl⟩)) ?_
    refine IsHierarchicalDynamicTrace.cons (repoMid := r2) {1} witnessPlacements
      (fun ℓ' hℓ' _ r hr2 hr4 ↦
        ⟨Finset.mem_singleton.mpr (hshared r (List.mem_singleton.mp hℓ' ▸ hr2) hr4), rfl⟩)
      (hArea witness_sopp_feasible_at_ndpas.2)
      (Or.inr (Or.inr ⟨certifiedByExactCP_iff.mpr ⟨witness_sopp_feasible_at_ndpas.2,
        fun _ _ _ ↦ rfl⟩, Or.inl rfl⟩)) (IsHierarchicalDynamicTrace.nil _ _)
  have hsub : (∅ : Finset (Σ n, SOPPState n)) ⊂ r2 :=
    Finset.ssubset_iff_subset_ne.mpr ⟨Finset.empty_subset r2, fun h ↦ by
      have hmem : mkE 4 ∈ r2 := mem_insertSOPP_iff.mpr (Or.inl rfl)
      rw [← h] at hmem; exact Finset.notMem_empty _ hmem⟩
  exact ⟨r2, htr, htr.isVerifiedRepo (isVerifiedRepo_empty witnessInstance.trunk), hsub⟩

/-- Concrete repository-admission check at the paper's baseline threshold `μ^entry = 60` (§6):
inserting the verified state `witnessQuerySOPPState` with `61` explored branches admits it into
`witnessVerifiedRepo` while preserving `IsVerifiedRepo`. -/
theorem witnessVerifiedRepo_insert_admitted :
    IsVerifiedRepo witnessTrunk
        (insertSOPPIfAdmitted witnessVerifiedRepo ⟨3, witnessQuerySOPPState⟩ 61 60) ∧
      (⟨3, witnessQuerySOPPState⟩ : Σ n, SOPPState n) ∈
        insertSOPPIfAdmitted witnessVerifiedRepo ⟨3, witnessQuerySOPPState⟩ 61 60 := by
  have hadm : admittedToRepo 61 60 := by simp [admittedToRepo_iff]
  refine ⟨witnessVerifiedRepo_isVerifiedRepo.insertSOPPIfAdmitted
    (e := ⟨3, witnessQuerySOPPState⟩) rfl witnessFull_feasible 61 60, ?_⟩
  rw [insertSOPPIfAdmitted_of_admitted _ _ hadm, mem_insertSOPP_iff]; exact Or.inl rfl

end ConcreteWitness

end PackingPDP
