module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yiqi Tian and Bo Zeng, "A Primal Perspective on Distributionally Robust Optimization: An
Investigation on Modeling and Solution Strategies", arXiv:2608.04123 (2026-08-04),
https://arxiv.org/abs/2608.04123. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
at https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Optimization.ChanceConstrained.Basic
public import PaperLib.Optimization.Conic.SimplexLinearProgramming
public import Mathlib.Data.Set.Card
public import Papers.arxiv_2608_04123.AlmostSureDRO
public import Papers.arxiv_2608_04123.BiCSFramework
public import Papers.arxiv_2608_04123.SubproblemOracles

/-!
# Distributionally Robust Chance Constrained Programs (DRCCP)

Lean 4 formalization of Section 5.1 (`\label{sec:DRCCP}`) of Yiqi Tian and Bo Zeng, *A Primal
Perspective on Distributionally Robust Optimization: An Investigation on Modeling and Solution
Strategies*, `arXiv:2608.04123`.

## Main declarations

In namespace `Papers.«arxiv-2608.04123»`:
- **DRCCP models & `ChanceConstrained` bridge** (`\eqref{chanceDRO}`, `\eqref{eq:DRCCP-J}`,
  `\eqref{eq:DRCCP-I}`): `groupSatisfactionEvent`, `groupSatisfactionIndicator`,
  `measurable_groupSatisfactionIndicator`, `drccpFeasible`, `drccpOptVal`, `drccpIFeasible`,
  `drccpJFeasible`, `drccpFeasible_iff_isDRJCCFeasible`, `drccpFeasible_fin_one_eq_drccpIFeasible`.
- **Inclusion chain & DRO incomparability** (`\label{thm:RO_DRCCP_Inclusion}`):
  `asDro_subset_drccpJ`, `drccpJ_subset_drccpI`, `ro_asDro_drccpJ_drccpI_inclusions`,
  `exists_drccpI_not_dro`, `exists_dro_not_drccpI`.
- **Conic dual reformulation, remarks & witness** (`\label{prop:drccp_dual}`,
  `\eqref{chance-reformulation}`, `\label{DRCCP_remark}`): `drccpProductSupport`, `drccpSatRegion`,
  `drccpStrictVioRegion`, `drccpClosedVioRegion`, `closure_drccpStrictVioRegion_eq`,
  `sInf_drccpStrictVioRegion_eq_closed`, `drccpMomentLin`, `IsSatRegionalDualFeasible`,
  `IsVioRegionalDualFeasible`, `HasDrccpRegionalStrongDuality`, `drccpDualFeasible`,
  `prop_drccp_dual_iff`, `prop_drccp_dual_optVal_eq`, `drccp_dual_box_witness_finTwo`,
  `drccp_combinatorial_region_count`, `drccp_eps_zero_iff_asDro`.
- **BiCS primal decomposition** (`\eqref{DRCCP-master problem}`, `\eqref{SP-bilinear-DRCCP}`,
  `\eqref{Chance-PricingMasterProblem}`, `\eqref{Chance-PricingSubProblem}`):
  `drccpRestrictedFeasible`, `mpDrccpMipFeasible`, `mpDrccp_mip_iff`,
  `drccpFeasible_subset_mpDrccp`, `spO1_drccp_eq_inf`, `spO1_drccp_prob_eq_inf`,
  `drccp_row_iff_spO1_ge`, `pmpDrccpDualFeasible`, `pmpDrccpDualObj`, `pspDrccpReducedCost`,
  `pmpDrccp_weak_duality`, `pmpDrccp_strong_duality`, `pmp_psp_drccp_bounds`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal BigOperators Pointwise

namespace Papers.arxiv_2608_04123

/-! ### 1. Combinatorial, Individual, and Joint DRCCP Formulations -/

section GroupSatisfaction
variable {X Ξ ι : Type*}

/-- Group satisfaction event `{a : Ξ | h ≤ |{i : ι | f i a x ≤ b i}|}` (`\eqref{chanceDRO}`). -/
noncomputable def groupSatisfactionEvent (f : ι → Ξ → X → ℝ) (b : ι → ℝ) (h : ℕ)
    (x : X) : Set Ξ :=
  {a | h ≤ {i : ι | f i a x ≤ b i}.ncard}

lemma groupSatisfactionEvent_def (f : ι → Ξ → X → ℝ) (b : ι → ℝ) (h : ℕ) (x : X) :
    groupSatisfactionEvent f b h x = {a | h ≤ {i : ι | f i a x ≤ b i}.ncard} := rfl

@[simp, grind =] lemma mem_groupSatisfactionEvent_iff {f : ι → Ξ → X → ℝ}
    {b : ι → ℝ} {h : ℕ} {x : X} {a : Ξ} :
    a ∈ groupSatisfactionEvent f b h x ↔ h ≤ {i : ι | f i a x ≤ b i}.ncard := .rfl

/-- Subset-enumeration identity for `groupSatisfactionEvent`. -/
theorem groupSatisfactionEvent_eq_biUnion [Finite ι] (f : ι → Ξ → X → ℝ) (b : ι → ℝ) (h : ℕ)
    (x : X) :
    groupSatisfactionEvent f b h x =
      ⋃ (S : Finset ι) (_ : h ≤ S.card), ⋂ i ∈ S, {a : Ξ | f i a x ≤ b i} := by
  classical
  have := Fintype.ofFinite ι
  ext a; simp only [mem_groupSatisfactionEvent_iff, Set.mem_iUnion, Set.mem_iInter,
    Set.mem_ofPred_eq]
  constructor
  · intro hle
    refine ⟨Finset.univ.filter fun i ↦ f i a x ≤ b i, ?_, fun i hi ↦ (Finset.mem_filter.mp hi).2⟩
    have hset : ((Finset.univ.filter fun i ↦ f i a x ≤ b i : Finset ι) : Set ι) =
        {i : ι | f i a x ≤ b i} := by ext i; simp
    rwa [← Set.ncard_coe_finset, hset]
  · rintro ⟨S, hS, hsat⟩
    exact hS.trans ((Set.ncard_coe_finset S).symm.trans_le
      (Set.ncard_le_ncard (fun i hi ↦ hsat i hi) (Set.toFinite _)))

/-- Measurability of `groupSatisfactionEvent` from component sublevel measurability. -/
theorem measurableSet_groupSatisfactionEvent [MeasurableSpace Ξ] [Finite ι] {f : ι → Ξ → X → ℝ}
    {b : ι → ℝ} {h : ℕ} {x : X} (hmeas : ∀ i, MeasurableSet {a : Ξ | f i a x ≤ b i}) :
    MeasurableSet (groupSatisfactionEvent f b h x) := by
  rw [groupSatisfactionEvent_eq_biUnion]
  exact MeasurableSet.iUnion fun S ↦ MeasurableSet.iUnion fun _ ↦
    MeasurableSet.biInter S.countable_toSet fun i _ ↦ hmeas i

/-- Joint-satisfaction specialization `h = Fintype.card ι`: all component inequalities hold. -/
theorem mem_groupSatisfactionEvent_card_iff [Fintype ι] {f : ι → Ξ → X → ℝ} {b : ι → ℝ}
    {x : X} {a : Ξ} :
    a ∈ groupSatisfactionEvent f b (Fintype.card ι) x ↔ ∀ i, f i a x ≤ b i := by
  classical
  rw [mem_groupSatisfactionEvent_iff]
  have hset : ({i : ι | f i a x ≤ b i} : Set ι) =
      ((Finset.univ.filter fun i ↦ f i a x ≤ b i : Finset ι) : Set ι) := by ext i; simp
  rw [hset, Set.ncard_coe_finset]
  refine ⟨fun hle i ↦ ?_, fun hall ↦ by rw [Finset.filter_eq_self.mpr fun i _ ↦ hall i]; simp⟩
  have heq : (Finset.univ.filter fun j ↦ f j a x ≤ b j) = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by simpa using hle)
  have hmem : i ∈ Finset.univ.filter fun j ↦ f j a x ≤ b j := heq.symm ▸ Finset.mem_univ i
  exact (Finset.mem_filter.mp hmem).2

/-- `Fin n` specialization of `mem_groupSatisfactionEvent_card_iff`. -/
theorem mem_groupSatisfactionEvent_fin_iff {n : ℕ} {f : Fin n → Ξ → X → ℝ} {b : Fin n → ℝ}
    {x : X} {a : Ξ} : a ∈ groupSatisfactionEvent f b n x ↔ ∀ i, f i a x ≤ b i := by
  have h := @mem_groupSatisfactionEvent_card_iff X Ξ (Fin n) _ f b x a
  rwa [Fintype.card_fin] at h

/-- Exact satisfaction indicator `s(a, x) = 1_{groupSatisfactionEvent f b h x}(a)`
(`\eqref{chanceDRO}`). -/
noncomputable def groupSatisfactionIndicator (f : ι → Ξ → X → ℝ) (b : ι → ℝ) (h : ℕ)
    (a : Ξ) (x : X) : ℝ :=
  (groupSatisfactionEvent f b h x).indicator 1 a

lemma groupSatisfactionIndicator_def (f : ι → Ξ → X → ℝ) (b : ι → ℝ) (h : ℕ) :
    groupSatisfactionIndicator f b h = fun a x ↦ (groupSatisfactionEvent f b h x).indicator 1 a :=
  rfl

@[simp, grind =] lemma groupSatisfactionIndicator_apply (f : ι → Ξ → X → ℝ)
    (b : ι → ℝ) (h : ℕ) (a : Ξ) (x : X) :
    groupSatisfactionIndicator f b h a x = (groupSatisfactionEvent f b h x).indicator 1 a := rfl

/-- Nonnegativity of `groupSatisfactionIndicator`. -/
theorem groupSatisfactionIndicator_nonneg (f : ι → Ξ → X → ℝ) (b : ι → ℝ) (h : ℕ)
    (a : Ξ) (x : X) : 0 ≤ groupSatisfactionIndicator f b h a x :=
  Set.indicator_nonneg (fun _ _ ↦ zero_le_one) a

/-- Value characterization of `groupSatisfactionIndicator` equals `1`. -/
theorem groupSatisfactionIndicator_eq_one_iff {f : ι → Ξ → X → ℝ} {b : ι → ℝ} {h : ℕ}
    {a : Ξ} {x : X} :
    groupSatisfactionIndicator f b h a x = 1 ↔ a ∈ groupSatisfactionEvent f b h x := by
  by_cases ha : a ∈ groupSatisfactionEvent f b h x <;> simp [ha]

/-- Value characterization of `groupSatisfactionIndicator` equals `0`. -/
theorem groupSatisfactionIndicator_eq_zero_iff {f : ι → Ξ → X → ℝ} {b : ι → ℝ} {h : ℕ}
    {a : Ξ} {x : X} :
    groupSatisfactionIndicator f b h a x = 0 ↔ a ∉ groupSatisfactionEvent f b h x := by
  by_cases ha : a ∈ groupSatisfactionEvent f b h x <;> simp [ha]

/-- Measurability of `a ↦ groupSatisfactionIndicator f b h a x`. -/
theorem measurable_groupSatisfactionIndicator [MeasurableSpace Ξ] [Finite ι] {f : ι → Ξ → X → ℝ}
    {b : ι → ℝ} {h : ℕ} {x : X} (hmeas : ∀ i, MeasurableSet {a : Ξ | f i a x ≤ b i}) :
    Measurable fun a ↦ groupSatisfactionIndicator f b h a x :=
  measurable_const.indicator (measurableSet_groupSatisfactionEvent hmeas)

/-- Integrability of `a ↦ groupSatisfactionIndicator f b h a x` under any finite measure. -/
theorem integrable_groupSatisfactionIndicator [MeasurableSpace Ξ] [Finite ι] {μ : Measure Ξ}
    [IsFiniteMeasure μ] {f : ι → Ξ → X → ℝ} {b : ι → ℝ} {h : ℕ} {x : X}
    (hmeas : ∀ i, MeasurableSet {a : Ξ | f i a x ≤ b i}) :
    Integrable (fun a ↦ groupSatisfactionIndicator f b h a x) μ :=
  (integrable_const (1 : ℝ)).indicator (measurableSet_groupSatisfactionEvent hmeas)

/-- Expectation of `groupSatisfactionIndicator` equals the real measure of the satisfaction event.
-/
theorem integral_groupSatisfactionIndicator [MeasurableSpace Ξ] [Finite ι] {μ : Measure Ξ}
    {f : ι → Ξ → X → ℝ} {b : ι → ℝ} {h : ℕ} {x : X}
    (hmeas : ∀ i, MeasurableSet {a : Ξ | f i a x ≤ b i}) :
    ∫ a, groupSatisfactionIndicator f b h a x ∂μ = μ.real (groupSatisfactionEvent f b h x) :=
  integral_indicator_one (measurableSet_groupSatisfactionEvent hmeas)
end GroupSatisfaction

section DRCCPModels
section General
variable {X 𝔪 : Type*} {Ξ ι : 𝔪 → Type*} [∀ m, MeasurableSpace (Ξ m)]

/-- Feasible set of the general combinatorial DRCCP (`\eqref{chanceDRO}`). -/
def drccpFeasible (𝒳 : Set X) (P : ∀ m, Set (Measure (Ξ m))) (f : ∀ m, ι m → Ξ m → X → ℝ)
    (b : ∀ m, ι m → ℝ) (h : 𝔪 → ℕ) (ε : 𝔪 → ℝ) : Set X :=
  {x ∈ 𝒳 | ∀ m, ∀ μ ∈ P m, 1 - ε m ≤ μ.real (groupSatisfactionEvent (f m) (b m) (h m) x)}

lemma drccpFeasible_def (𝒳 : Set X) (P : ∀ m, Set (Measure (Ξ m))) (f : ∀ m, ι m → Ξ m → X → ℝ)
    (b : ∀ m, ι m → ℝ) (h : 𝔪 → ℕ) (ε : 𝔪 → ℝ) :
    drccpFeasible 𝒳 P f b h ε =
      {x ∈ 𝒳 | ∀ m, ∀ μ ∈ P m, 1 - ε m ≤ μ.real (groupSatisfactionEvent (f m) (b m) (h m) x)} :=
  rfl

@[simp, grind =] lemma mem_drccpFeasible_iff {𝒳 : Set X} {P : ∀ m, Set (Measure (Ξ m))}
    {f : ∀ m, ι m → Ξ m → X → ℝ} {b : ∀ m, ι m → ℝ} {h : 𝔪 → ℕ} {ε : 𝔪 → ℝ} {x : X} :
    x ∈ drccpFeasible 𝒳 P f b h ε ↔
      x ∈ 𝒳 ∧ ∀ m, ∀ μ ∈ P m, 1 - ε m ≤ μ.real (groupSatisfactionEvent (f m) (b m) (h m) x) :=
  .rfl

/-- Optimal objective value of the general DRCCP (`\eqref{chanceDRO}`) in `EReal`. -/
noncomputable def drccpOptVal {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (𝒳 : Set E)
    (P : ∀ m, Set (Measure (Ξ m))) (f : ∀ m, ι m → Ξ m → E → ℝ) (b : ∀ m, ι m → ℝ) (h : 𝔪 → ℕ)
    (ε : 𝔪 → ℝ) (c : E) : EReal :=
  sInf ((fun x : E ↦ (inner ℝ c x : EReal)) '' drccpFeasible 𝒳 P f b h ε)

@[simp, grind =] lemma drccpOptVal_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (𝒳 : Set E) (P : ∀ m, Set (Measure (Ξ m)))
    (f : ∀ m, ι m → Ξ m → E → ℝ) (b : ∀ m, ι m → ℝ) (h : 𝔪 → ℕ) (ε : 𝔪 → ℝ) (c : E) :
    drccpOptVal 𝒳 P f b h ε c =
      sInf ((fun x : E ↦ (inner ℝ c x : EReal)) '' drccpFeasible 𝒳 P f b h ε) := rfl
end General

/-- Bridge to canonical `ChanceConstrained.IsDRJCCFeasible` when `ι m = Fin (I m)` and `h m = I m`.
-/
theorem drccpFeasible_iff_isDRJCCFeasible {X 𝔪 : Type*} {Ξ : 𝔪 → Type*}
    [∀ m, MeasurableSpace (Ξ m)] {I : 𝔪 → ℕ} {𝒳 : Set X} {P : ∀ m, Set (Measure (Ξ m))}
    {f : ∀ m, Fin (I m) → Ξ m → X → ℝ} {b : ∀ m, Fin (I m) → ℝ} {ε : 𝔪 → ℝ} {x : X} :
    x ∈ drccpFeasible 𝒳 P f b I ε ↔
      x ∈ 𝒳 ∧ ∀ m, ChanceConstrained.IsDRJCCFeasible (P m) (fun i x a ↦ f m i a x - b m i)
        (ε m) x := by
  rw [mem_drccpFeasible_iff]
  refine and_congr_right' (forall_congr' fun m ↦ ?_)
  rw [ChanceConstrained.isDRJCCFeasible_iff]
  refine forall₂_congr fun μ _ ↦ ?_
  rw [ChanceConstrained.isMeasureJCCFeasible_iff]
  have heq : groupSatisfactionEvent (f m) (b m) (I m) x =
      ChanceConstrained.jointSatisfiedEvent (fun i x a ↦ f m i a x - b m i) x := by
    ext a; rw [mem_groupSatisfactionEvent_fin_iff, ChanceConstrained.mem_jointSatisfiedEvent_iff,
      ChanceConstrained.jointSatisfied_iff]
    exact forall_congr' fun i ↦ sub_nonpos.symm
  rw [heq]

section IndividualAndJoint
variable {X Ξ 𝔪 : Type*} [MeasurableSpace Ξ]

/-- Individual DRCCP feasible set (`\eqref{eq:DRCCP-I}`). -/
def drccpIFeasible (𝒳 : Set X) (P : 𝔪 → Set (Measure Ξ)) (f : 𝔪 → Ξ → X → ℝ) (b : 𝔪 → ℝ)
    (ε : ℝ) : Set X :=
  {x ∈ 𝒳 | ∀ m, ∀ μ ∈ P m, 1 - ε ≤ μ.real {a | f m a x ≤ b m}}

lemma drccpIFeasible_def (𝒳 : Set X) (P : 𝔪 → Set (Measure Ξ)) (f : 𝔪 → Ξ → X → ℝ) (b : 𝔪 → ℝ)
    (ε : ℝ) :
    drccpIFeasible 𝒳 P f b ε = {x ∈ 𝒳 | ∀ m, ∀ μ ∈ P m, 1 - ε ≤ μ.real {a | f m a x ≤ b m}} :=
  rfl

@[simp, grind =] lemma mem_drccpIFeasible_iff {𝒳 : Set X} {P : 𝔪 → Set (Measure Ξ)}
    {f : 𝔪 → Ξ → X → ℝ} {b : 𝔪 → ℝ} {ε : ℝ} {x : X} :
    x ∈ drccpIFeasible 𝒳 P f b ε ↔ x ∈ 𝒳 ∧ ∀ m, ∀ μ ∈ P m, 1 - ε ≤ μ.real {a | f m a x ≤ b m} :=
  .rfl

/-- Cross-row joint DRCCP feasible set (`\eqref{eq:DRCCP-J}`). -/
def drccpJFeasible (𝒳 : Set X) (P : 𝔪 → Set (Measure Ξ)) (f : 𝔪 → Ξ → X → ℝ) (b : 𝔪 → ℝ)
    (ε : ℝ) : Set X :=
  {x ∈ 𝒳 | ∀ μ ∈ jointMarginalAmbiguitySet (Ξ := fun _ : 𝔪 ↦ Ξ) P,
    1 - ε ≤ μ.real {a : 𝔪 → Ξ | ∀ m, f m (a m) x ≤ b m}}

lemma drccpJFeasible_def (𝒳 : Set X) (P : 𝔪 → Set (Measure Ξ)) (f : 𝔪 → Ξ → X → ℝ) (b : 𝔪 → ℝ)
    (ε : ℝ) :
    drccpJFeasible 𝒳 P f b ε =
      {x ∈ 𝒳 | ∀ μ ∈ jointMarginalAmbiguitySet (Ξ := fun _ : 𝔪 ↦ Ξ) P,
        1 - ε ≤ μ.real {a : 𝔪 → Ξ | ∀ m, f m (a m) x ≤ b m}} := rfl

@[simp, grind =] lemma mem_drccpJFeasible_iff {𝒳 : Set X} {P : 𝔪 → Set (Measure Ξ)}
    {f : 𝔪 → Ξ → X → ℝ} {b : 𝔪 → ℝ} {ε : ℝ} {x : X} :
    x ∈ drccpJFeasible 𝒳 P f b ε ↔
      x ∈ 𝒳 ∧ ∀ μ ∈ jointMarginalAmbiguitySet (Ξ := fun _ : 𝔪 ↦ Ξ) P,
        1 - ε ≤ μ.real {a : 𝔪 → Ξ | ∀ m, f m (a m) x ≤ b m} := .rfl

/-- Individual DRCCP specialization (`I_m = h_m = 1`): `drccpFeasible` equals `drccpIFeasible`. -/
theorem drccpFeasible_fin_one_eq_drccpIFeasible (𝒳 : Set X) (P : 𝔪 → Set (Measure Ξ))
    (f : 𝔪 → Ξ → X → ℝ) (b : 𝔪 → ℝ) (ε : ℝ) :
    drccpFeasible (Ξ := fun _ : 𝔪 ↦ Ξ) (ι := fun _ : 𝔪 ↦ Fin 1) 𝒳 P (fun m _ ↦ f m)
        (fun m _ ↦ b m) (fun _ ↦ 1) (fun _ ↦ ε) = drccpIFeasible 𝒳 P f b ε := by
  ext x; rw [mem_drccpFeasible_iff, mem_drccpIFeasible_iff]
  refine and_congr_right' (forall_congr' fun m ↦ forall₂_congr fun μ _ ↦ ?_)
  have heq : groupSatisfactionEvent (fun (_ : Fin 1) ↦ f m) (fun _ ↦ b m) 1 x =
      {a : Ξ | f m a x ≤ b m} := by
    ext a; rw [mem_groupSatisfactionEvent_fin_iff]; exact ⟨fun h ↦ h 0, fun h _ ↦ h⟩
  rw [heq]
end IndividualAndJoint
end DRCCPModels

/-! ### 2. Theorem 14 (RO–AS-DRO–DRCCP Inclusion Chain) and DRO Incomparability -/

section InclusionChain
variable {X Ξ 𝔪 : Type*} [MeasurableSpace Ξ]

/-- Second inclusion (`\label{thm:RO_DRCCP_Inclusion}`):
`asDroFeasible ⊆ drccpJFeasible` for `0 ≤ ε`. -/
theorem asDro_subset_drccpJ [Finite 𝔪] {𝒳 : Set X} {P : 𝔪 → Set (Measure Ξ)}
    (hP_ne : ∀ m, (P m).Nonempty) (hP_prob : ∀ m, ∀ μ ∈ P m, IsProbabilityMeasure μ)
    {f : 𝔪 → Ξ → X → ℝ} {b : 𝔪 → ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    (hmeas : ∀ x ∈ 𝒳, ∀ m, MeasurableSet {a : Ξ | f m a x ≤ b m}) :
    asDroFeasible 𝒳 P f b ⊆ drccpJFeasible 𝒳 P f b ε := by
  intro x hx
  have hx_joint : x ∈ asDroJointFeasible (Ξ := fun _ : 𝔪 ↦ Ξ) 𝒳 P f b := by
    rwa [asDroJointFeasible_eq_asDroFeasible hP_ne hP_prob hmeas]
  have hx𝒳 : x ∈ 𝒳 := (mem_asDroFeasible_iff.mp hx).1
  obtain ⟨_, hprob1⟩ := (mem_asDroJointFeasible_iff_prob_one (hmeas x hx𝒳)).mp hx_joint
  refine mem_drccpJFeasible_iff.mpr ⟨hx𝒳, fun μ hμ ↦ ?_⟩
  rw [Measure.real, hprob1 μ hμ, ENNReal.toReal_one]; linarith

/-- Third inclusion (`\label{thm:RO_DRCCP_Inclusion}`):
`drccpJFeasible ⊆ drccpIFeasible`. -/
theorem drccpJ_subset_drccpI [Finite 𝔪] {𝒳 : Set X} {P : 𝔪 → Set (Measure Ξ)}
    (hP_ne : ∀ m, (P m).Nonempty) (hP_prob : ∀ m, ∀ μ ∈ P m, IsProbabilityMeasure μ)
    {f : 𝔪 → Ξ → X → ℝ} {b : 𝔪 → ℝ} {ε : ℝ}
    (hmeas : ∀ x ∈ 𝒳, ∀ m, MeasurableSet {a : Ξ | f m a x ≤ b m}) :
    drccpJFeasible 𝒳 P f b ε ⊆ drccpIFeasible 𝒳 P f b ε := by
  classical
  have : Fintype 𝔪 := Fintype.ofFinite 𝔪
  intro x hx; obtain ⟨hx𝒳, hJ⟩ := mem_drccpJFeasible_iff.mp hx
  refine mem_drccpIFeasible_iff.mpr ⟨hx𝒳, fun m Q₀ hQ₀ ↦ ?_⟩
  choose R hR using hP_ne
  let Q : 𝔪 → Measure Ξ := fun j ↦ if j = m then Q₀ else R j
  have hQ_mem : ∀ j, Q j ∈ P j := fun j ↦ by
    dsimp only [Q]; split_ifs with hjm; exacts [hjm ▸ hQ₀, hR j]
  have hQ_prob : ∀ j, IsProbabilityMeasure (Q j) := fun j ↦ hP_prob j (Q j) (hQ_mem j)
  have : ∀ j, IsProbabilityMeasure (Q j) := hQ_prob
  have hle : 1 - ε ≤ (Measure.pi Q).real ((Function.eval m) ⁻¹' {y : Ξ | f m y x ≤ b m}) :=
    (hJ (Measure.pi Q) (measure_pi_mem_jointMarginalAmbiguitySet hQ_prob hQ_mem)).trans
      (measureReal_mono fun _ ha ↦ ha m)
  have hmap : (Measure.pi Q) ((Function.eval m) ⁻¹' {y : Ξ | f m y x ≤ b m}) =
      Q₀ {y : Ξ | f m y x ≤ b m} := by
    rw [← Measure.map_apply (measurable_pi_apply m) (hmeas x hx𝒳 m),
      (MeasureTheory.measurePreserving_eval (μ := Q) m).map_eq]
    simp [Q]
  rw [Measure.real, hmap] at hle; exact hle

/-- **Feasibility inclusion chain (`\label{thm:RO_DRCCP_Inclusion}`)**:
`roFeasible ⊆ asDroFeasible ⊆ drccpJFeasible ⊆ drccpIFeasible`. -/
theorem ro_asDro_drccpJ_drccpI_inclusions [Finite 𝔪] {𝒳 : Set X} {𝒜 : 𝔪 → Set Ξ}
    {P : 𝔪 → Set (Measure Ξ)} (hP_ne : ∀ m, (P m).Nonempty)
    (hsupp : ∀ m, ∀ μ ∈ P m, μ (𝒜 m)ᶜ = 0) (hP_prob : ∀ m, ∀ μ ∈ P m, IsProbabilityMeasure μ)
    {f : 𝔪 → Ξ → X → ℝ} {b : 𝔪 → ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    (hmeas : ∀ x ∈ 𝒳, ∀ m, MeasurableSet {a : Ξ | f m a x ≤ b m}) :
    roFeasible 𝒳 𝒜 f b ⊆ asDroFeasible 𝒳 P f b ∧
      asDroFeasible 𝒳 P f b ⊆ drccpJFeasible 𝒳 P f b ε ∧
      drccpJFeasible 𝒳 P f b ε ⊆ drccpIFeasible 𝒳 P f b ε :=
  ⟨ro_subset_asDro hsupp, asDro_subset_drccpJ hP_ne hP_prob hε hmeas,
    drccpJ_subset_drccpI hP_ne hP_prob hmeas⟩
end InclusionChain

section IncomparabilityRemark

private lemma twoPoint_measure_le_one {a₁ w₀ w₁ : ℝ} (ha₁ : 1 < a₁) (hw₀ : 0 ≤ w₀) :
    (MeasureTheory.finiteProbMeasure (![0, a₁] : Fin 2 → ℝ) ![w₀, w₁]).real
      {a : ℝ | a * 1 ≤ 1} = w₀ := by
  rw [Measure.real, MeasureTheory.finiteProbMeasure_apply_of_measurableSingletonClass,
    Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]
  rw [Set.indicator_of_mem (by norm_num : (0 : ℝ) ∈ {a : ℝ | a ≤ 1}),
    Set.indicator_of_notMem (show a₁ ∉ {a : ℝ | a ≤ 1} from not_le.mpr ha₁),
    Pi.one_apply, mul_one, mul_zero, add_zero, ENNReal.toReal_ofReal hw₀]

/-- Remark (DRCCP-I vs. DRO incomparability, part 1): on `![0, 100]` with weights
`![19 / 20, 1 / 20]`, `x = 1` is feasible for DRCCP-I (`ε = 1 / 10`, `b = 1`) but infeasible for
Standard DRO (`𝔼[a x] = 5 > 1`). -/
theorem exists_drccpI_not_dro :
    let μ : Measure ℝ := MeasureTheory.finiteProbMeasure (![0, 100] : Fin 2 → ℝ) ![19 / 20, 1 / 20]
    let P : Unit → Set (Measure ℝ) := fun _ ↦ {μ}
    IsProbabilityMeasure μ ∧
      (1 : ℝ) ∈ drccpIFeasible Set.univ P (fun _ a x ↦ a * x) (fun _ ↦ 1) (1 / 10) ∧
      (1 : ℝ) ∉ droFeasible Set.univ P (fun _ a x ↦ a * x) (fun _ ↦ 1) := by
  intro μ P
  have hw : MeasureTheory.IsWeightVec (![19 / 20, 1 / 20] : Fin 2 → ℝ) :=
    (MeasureTheory.isWeightVec_iff _).mpr ⟨fun i ↦ by fin_cases i <;> norm_num,
      by simp [Fin.sum_univ_two]; norm_num⟩
  refine ⟨MeasureTheory.isProbabilityMeasure_finiteProbMeasure _ hw,
    mem_drccpIFeasible_iff.mpr ⟨trivial, fun _ ν hν ↦ by
      rcases Set.mem_singleton_iff.mp hν with rfl
      rw [twoPoint_measure_le_one (by norm_num) (by norm_num)]; norm_num⟩, fun hdro ↦ ?_⟩
  have hle := ((mem_droFeasible_iff.mp hdro).2 () μ rfl).2
  rw [MeasureTheory.integral_finiteProbMeasure _ hw.nonneg] at hle
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul] at hle
  norm_num at hle

/-- Remark (DRCCP-I vs. DRO incomparability, part 2): on `![0, 2]` with weights `![3 / 4, 1 / 4]`,
`x = 1` is feasible for Standard DRO (`𝔼[a x] = 1 / 2 ≤ 1`) but infeasible for DRCCP-I
(`ε = 1 / 10`). -/
theorem exists_dro_not_drccpI :
    let μ : Measure ℝ := MeasureTheory.finiteProbMeasure (![0, 2] : Fin 2 → ℝ) ![3 / 4, 1 / 4]
    let P : Unit → Set (Measure ℝ) := fun _ ↦ {μ}
    IsProbabilityMeasure μ ∧
      (1 : ℝ) ∈ droFeasible Set.univ P (fun _ a x ↦ a * x) (fun _ ↦ 1) ∧
      (1 : ℝ) ∉ drccpIFeasible Set.univ P (fun _ a x ↦ a * x) (fun _ ↦ 1) (1 / 10) := by
  intro μ P
  have hw : MeasureTheory.IsWeightVec (![3 / 4, 1 / 4] : Fin 2 → ℝ) :=
    (MeasureTheory.isWeightVec_iff _).mpr ⟨fun i ↦ by fin_cases i <;> norm_num,
      by simp [Fin.sum_univ_two]; norm_num⟩
  refine ⟨MeasureTheory.isProbabilityMeasure_finiteProbMeasure _ hw,
    mem_droFeasible_iff.mpr ⟨trivial, fun _ ν hν ↦ by
      rcases Set.mem_singleton_iff.mp hν with rfl
      refine ⟨MeasureTheory.integrable_finiteProbMeasure _ _ _, ?_⟩
      rw [MeasureTheory.integral_finiteProbMeasure _ hw.nonneg]
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
      norm_num⟩, fun hdr ↦ ?_⟩
  have hge := (mem_drccpIFeasible_iff.mp hdr).2 () μ rfl
  rw [twoPoint_measure_le_one (by norm_num) (by norm_num)] at hge; norm_num at hge
end IncomparabilityRemark

/-! ### 3. Proposition 15 (Conic Dual Reformulation) and Remark `DRCCP_remark` -/

section DRCCPConicDual

section ProductSupportAndRegions
variable {E ι : Type*} {F : ι → Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]

/-- Every conic uncertainty set `conicUncertaintySet K D d` is convex. -/
theorem convex_conicUncertaintySet {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (K : ProperCone ℝ G) (D : E →L[ℝ] G) (d : G) : Convex ℝ (conicUncertaintySet K D d) := by
  intro a₁ ha₁ a₂ ha₂ u v hu hv huv
  rw [mem_conicUncertaintySet_iff] at ha₁ ha₂ ⊢
  have heq : d - D (u • a₁ + v • a₂) = u • (d - D a₁) + v • (d - D a₂) := by
    rw [map_add, map_smul, map_smul, smul_sub, smul_sub, ← add_sub_add_comm, ← add_smul, huv,
      one_smul]
  exact heq ▸ K.convex ha₁ ha₂ hu hv huv

/-- Product conic uncertainty set `𝒜 = ∏ i, conicUncertaintySet (K i) (D i) (d i)`
(`\label{prop:drccp_dual}`). -/
def drccpProductSupport (K : ∀ i, ProperCone ℝ (F i)) (D : ∀ i, E →L[ℝ] F i) (d : ∀ i, F i) :
    Set (ι → E) :=
  Set.univ.pi fun i ↦ conicUncertaintySet (K i) (D i) (d i)

lemma drccpProductSupport_def (K : ∀ i, ProperCone ℝ (F i)) (D : ∀ i, E →L[ℝ] F i)
    (d : ∀ i, F i) :
    drccpProductSupport K D d = Set.univ.pi fun i ↦ conicUncertaintySet (K i) (D i) (d i) := rfl

@[simp, grind =] lemma mem_drccpProductSupport_iff {K : ∀ i, ProperCone ℝ (F i)}
    {D : ∀ i, E →L[ℝ] F i} {d : ∀ i, F i} {a : ι → E} :
    a ∈ drccpProductSupport K D d ↔ ∀ i, a i ∈ conicUncertaintySet (K i) (D i) (d i) := by
  simp [drccpProductSupport_def]

/-- Every product conic uncertainty set `drccpProductSupport K D d` is convex. -/
theorem convex_drccpProductSupport (K : ∀ i, ProperCone ℝ (F i)) (D : ∀ i, E →L[ℝ] F i)
    (d : ∀ i, F i) : Convex ℝ (drccpProductSupport K D d) :=
  convex_pi fun i _ ↦ convex_conicUncertaintySet (K i) (D i) (d i)
end ProductSupportAndRegions

section RegionsAndClosure
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Satisfaction region `S(x) = {a ∈ 𝒜 | ∀ i, ⟨a i, x⟩ ≤ b i}` (`\label{prop:drccp_dual}`). -/
def drccpSatRegion (𝒜 : Set (ι → E)) (b : ι → ℝ) (x : E) : Set (ι → E) :=
  {a ∈ 𝒜 | ∀ i, inner ℝ (a i) x ≤ b i}

lemma drccpSatRegion_def (𝒜 : Set (ι → E)) (b : ι → ℝ) (x : E) :
    drccpSatRegion 𝒜 b x = {a ∈ 𝒜 | ∀ i, inner ℝ (a i) x ≤ b i} := rfl

@[simp, grind =] lemma mem_drccpSatRegion_iff {𝒜 : Set (ι → E)} {b : ι → ℝ} {x : E} {a : ι → E} :
    a ∈ drccpSatRegion 𝒜 b x ↔ a ∈ 𝒜 ∧ ∀ i, inner ℝ (a i) x ≤ b i := .rfl

/-- Strict violation region `V_k(x) = {a ∈ 𝒜 | b k < ⟨a k, x⟩}` (`\label{prop:drccp_dual}`). -/
def drccpStrictVioRegion (𝒜 : Set (ι → E)) (b : ι → ℝ) (x : E) (k : ι) : Set (ι → E) :=
  {a ∈ 𝒜 | b k < inner ℝ (a k) x}

lemma drccpStrictVioRegion_def (𝒜 : Set (ι → E)) (b : ι → ℝ) (x : E) (k : ι) :
    drccpStrictVioRegion 𝒜 b x k = {a ∈ 𝒜 | b k < inner ℝ (a k) x} := rfl

@[simp, grind =] lemma mem_drccpStrictVioRegion_iff {𝒜 : Set (ι → E)} {b : ι → ℝ} {x : E}
    {k : ι} {a : ι → E} :
    a ∈ drccpStrictVioRegion 𝒜 b x k ↔ a ∈ 𝒜 ∧ b k < inner ℝ (a k) x := .rfl

/-- Closed violation region `\overline{V}_k(x) = {a ∈ 𝒜 | b k ≤ ⟨a k, x⟩}`
(`\label{prop:drccp_dual}`). -/
def drccpClosedVioRegion (𝒜 : Set (ι → E)) (b : ι → ℝ) (x : E) (k : ι) : Set (ι → E) :=
  {a ∈ 𝒜 | b k ≤ inner ℝ (a k) x}

lemma drccpClosedVioRegion_def (𝒜 : Set (ι → E)) (b : ι → ℝ) (x : E) (k : ι) :
    drccpClosedVioRegion 𝒜 b x k = {a ∈ 𝒜 | b k ≤ inner ℝ (a k) x} := rfl

@[simp, grind =] lemma mem_drccpClosedVioRegion_iff {𝒜 : Set (ι → E)} {b : ι → ℝ} {x : E}
    {k : ι} {a : ι → E} :
    a ∈ drccpClosedVioRegion 𝒜 b x k ↔ a ∈ 𝒜 ∧ b k ≤ inner ℝ (a k) x := .rfl

/-- **Relative closure of the strict violation region** (`\label{prop:drccp_dual}`): for convex
`𝒜` and nonempty `V_k(x)`, `closure (V_k(x)) ∩ 𝒜 = \overline{V}_k(x)`. -/
theorem closure_drccpStrictVioRegion_eq {𝒜 : Set (ι → E)} (h𝒜 : Convex ℝ 𝒜) {b : ι → ℝ} {x : E}
    {k : ι} (hne : (drccpStrictVioRegion 𝒜 b x k).Nonempty) :
    closure (drccpStrictVioRegion 𝒜 b x k) ∩ 𝒜 = drccpClosedVioRegion 𝒜 b x k := by
  ext a; simp only [Set.mem_inter_iff, mem_drccpClosedVioRegion_iff]
  constructor
  · rintro ⟨ha_cl, ha𝒜⟩
    exact ⟨ha𝒜, closure_minimal (t := {y : ι → E | b k ≤ inner ℝ (y k) x})
      (fun _ hy ↦ (mem_drccpStrictVioRegion_iff.mp hy).2.le)
      (isClosed_le continuous_const ((continuous_apply k).inner continuous_const)) ha_cl⟩
  · rintro ⟨ha𝒜, hale⟩; refine ⟨?_, ha𝒜⟩
    obtain ⟨v, hv𝒜, hvlt⟩ := hne
    let u : ℕ → ι → E := fun n ↦ (1 - ((n : ℝ) + 1)⁻¹) • a + ((n : ℝ) + 1)⁻¹ • v
    have hu_mem : ∀ n, u n ∈ drccpStrictVioRegion 𝒜 b x k := fun n ↦ by
      have ht_pos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity)
      have ht_le : ((n : ℝ) + 1)⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
      refine ⟨h𝒜 ha𝒜 hv𝒜 (by linarith) ht_pos.le (by ring), ?_⟩
      simp only [u, Pi.add_apply, Pi.smul_apply, inner_add_left, inner_smul_left,
        RCLike.conj_to_real]
      nlinarith
    have ht_zero : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hu_lim : Tendsto u atTop (𝓝 a) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ)).sub ht_zero).smul_const a).add
        (ht_zero.smul_const v)
    exact mem_closure_of_tendsto hu_lim (Eventually.of_forall hu_mem)

/-- Continuity preserves the infimum between `drccpStrictVioRegion` and `drccpClosedVioRegion`
(`\label{prop:drccp_dual}`). -/
theorem sInf_drccpStrictVioRegion_eq_closed {𝒜 : Set (ι → E)} (h𝒜 : Convex ℝ 𝒜) {b : ι → ℝ}
    {x : E} {k : ι} (hne : (drccpStrictVioRegion 𝒜 b x k).Nonempty) {L : (ι → E) → ℝ}
    (hL : Continuous L) (hbdd : BddBelow (L '' drccpClosedVioRegion 𝒜 b x k)) :
    sInf (L '' drccpStrictVioRegion 𝒜 b x k) = sInf (L '' drccpClosedVioRegion 𝒜 b x k) := by
  have hsub : drccpStrictVioRegion 𝒜 b x k ⊆ drccpClosedVioRegion 𝒜 b x k :=
    fun _ ⟨ha, hlt⟩ ↦ ⟨ha, hlt.le⟩
  refine le_antisymm ?_ (csInf_le_csInf hbdd (hne.image L) (Set.image_mono hsub))
  refine le_csInf ((hne.mono hsub).image L) ?_
  rintro _ ⟨a, ha, rfl⟩
  have ha_cl : a ∈ closure (drccpStrictVioRegion 𝒜 b x k) :=
    (closure_drccpStrictVioRegion_eq h𝒜 hne ▸ ha).1
  exact closure_minimal (t := {y | sInf (L '' drccpStrictVioRegion 𝒜 b x k) ≤ L y})
    (fun y hy ↦ csInf_le (hbdd.mono (Set.image_mono hsub)) ⟨y, hy, rfl⟩)
    (isClosed_le continuous_const hL) ha_cl
end RegionsAndClosure

section RegionalDualDefs
variable {E ι τ : Type*} {F : ι → Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℝ (F i)]
  [∀ i, CompleteSpace (F i)] [Fintype τ]

/-- Dual feasibility predicate for the regional `(SAT)` conic subproblem. -/
def IsSatRegionalDualFeasible (K : ∀ i, ProperCone ℝ (F i)) (D : ∀ i, E →L[ℝ] F i)
    (e : ι → τ → E) (x : E) (β : τ → ℝ) (p₀ : ∀ i, F i) (μ₀ : ι → ℝ) : Prop :=
  (∀ i, p₀ i ∈ ProperCone.innerDual (K i : Set (F i))) ∧ (∀ i, 0 ≤ μ₀ i) ∧
    ∀ i, -(D i).adjoint (p₀ i) - μ₀ i • x = ∑ t, β t • e i t

@[simp, grind =] lemma isSatRegionalDualFeasible_iff {K : ∀ i, ProperCone ℝ (F i)}
    {D : ∀ i, E →L[ℝ] F i} {e : ι → τ → E} {x : E} {β : τ → ℝ} {p₀ : ∀ i, F i} {μ₀ : ι → ℝ} :
    IsSatRegionalDualFeasible K D e x β p₀ μ₀ ↔
      (∀ i, p₀ i ∈ ProperCone.innerDual (K i : Set (F i))) ∧ (∀ i, 0 ≤ μ₀ i) ∧
        ∀ i, -(D i).adjoint (p₀ i) - μ₀ i • x = ∑ t, β t • e i t := .rfl

/-- Dual feasibility predicate for the `k`-th regional `(VIO_k)` conic subproblem. -/
def IsVioRegionalDualFeasible (K : ∀ i, ProperCone ℝ (F i)) (D : ∀ i, E →L[ℝ] F i)
    (e : ι → τ → E) (x : E) (β : τ → ℝ) (k : ι) (pk : ∀ i, F i) (μ₁k : ℝ) : Prop :=
  (∀ i, pk i ∈ ProperCone.innerDual (K i : Set (F i))) ∧ 0 ≤ μ₁k ∧
    (∀ i, i ≠ k → -(D i).adjoint (pk i) = ∑ t, β t • e i t) ∧
    -(D k).adjoint (pk k) + μ₁k • x = ∑ t, β t • e k t

@[simp, grind =] lemma isVioRegionalDualFeasible_iff {K : ∀ i, ProperCone ℝ (F i)}
    {D : ∀ i, E →L[ℝ] F i} {e : ι → τ → E} {x : E} {β : τ → ℝ} {k : ι} {pk : ∀ i, F i}
    {μ₁k : ℝ} :
    IsVioRegionalDualFeasible K D e x β k pk μ₁k ↔
      (∀ i, pk i ∈ ProperCone.innerDual (K i : Set (F i))) ∧ 0 ≤ μ₁k ∧
        (∀ i, i ≠ k → -(D i).adjoint (pk i) = ∑ t, β t • e i t) ∧
        -(D k).adjoint (pk k) + μ₁k • x = ∑ t, β t • e k t := .rfl
end RegionalDualDefs

section DualReformulation
variable {E ι τ : Type*} {F : ι → Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype ι] [Fintype τ]

/-- Linear moment combination `L_β(a) = ∑ t, β t * ∑ i, ⟨e i t, a i⟩`. -/
def drccpMomentLin (e : ι → τ → E) (β : τ → ℝ) (a : ι → E) : ℝ :=
  ∑ t, β t * ∑ i, inner ℝ (e i t) (a i)

lemma drccpMomentLin_def (e : ι → τ → E) (β : τ → ℝ) :
    drccpMomentLin e β = fun a ↦ ∑ t, β t * ∑ i, inner ℝ (e i t) (a i) := rfl

@[simp, grind =] lemma drccpMomentLin_apply (e : ι → τ → E) (β : τ → ℝ) (a : ι → E) :
    drccpMomentLin e β a = ∑ t, β t * ∑ i, inner ℝ (e i t) (a i) := rfl

/-- `drccpMomentLin e β` is continuous on `ι → E`. -/
theorem continuous_drccpMomentLin (e : ι → τ → E) (β : τ → ℝ) : Continuous (drccpMomentLin e β) :=
  continuous_finsetSum _ fun _ _ ↦ continuous_const.mul
    (continuous_finsetSum _ fun i _ ↦ continuous_const.inner (continuous_apply i))

private lemma drccpMomentLin_eq_sum_inner (e : ι → τ → E) (β : τ → ℝ) (a : ι → E) :
    drccpMomentLin e β a = ∑ i, inner ℝ (a i) (∑ t, β t • e i t) := by
  rw [drccpMomentLin_apply]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [inner_sum]; exact Finset.sum_congr rfl fun t _ ↦ by rw [inner_smul_right, real_inner_comm]

variable [CompleteSpace E] [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℝ (F i)]
  [∀ i, CompleteSpace (F i)]

/-- Regional conic strong duality assumption (iii) (`\label{prop:drccp_dual}`): finite optimal
values, zero duality gaps, and attained dual optima for `(SAT)` and `(VIO_k)`. -/
def HasDrccpRegionalStrongDuality (K : ∀ i, ProperCone ℝ (F i)) (D : ∀ i, E →L[ℝ] F i)
    (d : ∀ i, F i) (e : ι → τ → E) (b : ι → ℝ) (x : E) (β : τ → ℝ) : Prop :=
  ((drccpSatRegion (drccpProductSupport K D d) b x).Nonempty ∧
    BddBelow (drccpMomentLin e β '' drccpSatRegion (drccpProductSupport K D d) b x) ∧
    ∃ (p₀ : ∀ i, F i) (μ₀ : ι → ℝ), IsSatRegionalDualFeasible K D e x β p₀ μ₀ ∧
      -(∑ i, inner ℝ (p₀ i) (d i)) - ∑ i, μ₀ i * b i =
        sInf (drccpMomentLin e β '' drccpSatRegion (drccpProductSupport K D d) b x)) ∧
  ∀ k : ι, BddBelow (drccpMomentLin e β ''
      drccpClosedVioRegion (drccpProductSupport K D d) b x k) ∧
    ∃ (pk : ∀ i, F i) (μ₁k : ℝ), IsVioRegionalDualFeasible K D e x β k pk μ₁k ∧
      -(∑ i, inner ℝ (pk i) (d i)) + μ₁k * b k =
        sInf (drccpMomentLin e β '' drccpClosedVioRegion (drccpProductSupport K D d) b x k)

@[simp, grind =] lemma hasDrccpRegionalStrongDuality_iff {K : ∀ i, ProperCone ℝ (F i)}
    {D : ∀ i, E →L[ℝ] F i} {d : ∀ i, F i} {e : ι → τ → E} {b : ι → ℝ} {x : E} {β : τ → ℝ} :
    HasDrccpRegionalStrongDuality K D d e b x β ↔
      ((drccpSatRegion (drccpProductSupport K D d) b x).Nonempty ∧
        BddBelow (drccpMomentLin e β '' drccpSatRegion (drccpProductSupport K D d) b x) ∧
        ∃ (p₀ : ∀ i, F i) (μ₀ : ι → ℝ), IsSatRegionalDualFeasible K D e x β p₀ μ₀ ∧
          -(∑ i, inner ℝ (p₀ i) (d i)) - ∑ i, μ₀ i * b i =
            sInf (drccpMomentLin e β '' drccpSatRegion (drccpProductSupport K D d) b x)) ∧
      ∀ k : ι, BddBelow (drccpMomentLin e β ''
          drccpClosedVioRegion (drccpProductSupport K D d) b x k) ∧
        ∃ (pk : ∀ i, F i) (μ₁k : ℝ), IsVioRegionalDualFeasible K D e x β k pk μ₁k ∧
          -(∑ i, inner ℝ (pk i) (d i)) + μ₁k * b k =
            sInf (drccpMomentLin e β ''
              drccpClosedVioRegion (drccpProductSupport K D d) b x k) := .rfl

/-- Feasible set of the finite-dimensional bilinear DRCCP dual reformulation
(`\eqref{chance-reformulation}`) in `(x, α, β, p₀, p, μ₀, μ₁)`. -/
def drccpDualFeasible (𝒳 : Set E) (K : ∀ i, ProperCone ℝ (F i)) (D : ∀ i, E →L[ℝ] F i)
    (d : ∀ i, F i) (e : ι → τ → E) (γ : τ → ℝ) (b : ι → ℝ) (ε : ℝ) :
    Set (E × ℝ × (τ → ℝ) × (∀ i, F i) × (ι → ∀ i, F i) × (ι → ℝ) × (ι → ℝ)) :=
  {z | match z with
    | (x, α, β, p₀, p, μ₀, μ₁) =>
      x ∈ 𝒳 ∧ (∀ t, 0 ≤ β t) ∧
      (∀ i, p₀ i ∈ ProperCone.innerDual (K i : Set (F i))) ∧
      (∀ k i, p k i ∈ ProperCone.innerDual (K i : Set (F i))) ∧
      (∀ i, 0 ≤ μ₀ i) ∧ (∀ k, 0 ≤ μ₁ k) ∧ 1 - ε ≤ α - ∑ t, β t * γ t ∧
      α ≤ 1 - (∑ i, inner ℝ (p₀ i) (d i)) - ∑ i, μ₀ i * b i ∧
      (∀ i, -(D i).adjoint (p₀ i) - μ₀ i • x = ∑ t, β t • e i t) ∧
      (∀ k, α ≤ -(∑ i, inner ℝ (p k i) (d i)) + μ₁ k * b k) ∧
      (∀ k i, i ≠ k → -(D i).adjoint (p k i) = ∑ t, β t • e i t) ∧
      ∀ k, -(D k).adjoint (p k k) + μ₁ k • x = ∑ t, β t • e k t}

@[simp, grind =] lemma mem_drccpDualFeasible_iff {𝒳 : Set E} {K : ∀ i, ProperCone ℝ (F i)}
    {D : ∀ i, E →L[ℝ] F i} {d : ∀ i, F i} {e : ι → τ → E} {γ : τ → ℝ} {b : ι → ℝ} {ε : ℝ}
    {x : E} {α : ℝ} {β : τ → ℝ} {p₀ : ∀ i, F i} {p : ι → ∀ i, F i} {μ₀ μ₁ : ι → ℝ} :
    (x, α, β, p₀, p, μ₀, μ₁) ∈ drccpDualFeasible 𝒳 K D d e γ b ε ↔
      x ∈ 𝒳 ∧ (∀ t, 0 ≤ β t) ∧
      (∀ i, p₀ i ∈ ProperCone.innerDual (K i : Set (F i))) ∧
      (∀ k i, p k i ∈ ProperCone.innerDual (K i : Set (F i))) ∧
      (∀ i, 0 ≤ μ₀ i) ∧ (∀ k, 0 ≤ μ₁ k) ∧ 1 - ε ≤ α - ∑ t, β t * γ t ∧
      α ≤ 1 - (∑ i, inner ℝ (p₀ i) (d i)) - ∑ i, μ₀ i * b i ∧
      (∀ i, -(D i).adjoint (p₀ i) - μ₀ i • x = ∑ t, β t • e i t) ∧
      (∀ k, α ≤ -(∑ i, inner ℝ (p k i) (d i)) + μ₁ k * b k) ∧
      (∀ k i, i ≠ k → -(D i).adjoint (p k i) = ∑ t, β t • e i t) ∧
      ∀ k, -(D k).adjoint (p k k) + μ₁ k • x = ∑ t, β t • e k t := .rfl

private lemma sat_regional_weak_duality {K : ∀ i, ProperCone ℝ (F i)} {D : ∀ i, E →L[ℝ] F i}
    {d : ∀ i, F i} {e : ι → τ → E} {b : ι → ℝ} {x : E} {β : τ → ℝ} {p₀ : ∀ i, F i}
    {μ₀ : ι → ℝ} (hdual : IsSatRegionalDualFeasible K D e x β p₀ μ₀) {a : ι → E}
    (ha : a ∈ drccpSatRegion (drccpProductSupport K D d) b x) :
    -(∑ i, inner ℝ (p₀ i) (d i)) - ∑ i, μ₀ i * b i ≤ drccpMomentLin e β a := by
  obtain ⟨hp₀, hμ₀, hstat⟩ := hdual; obtain ⟨ha𝒜, hasat⟩ := mem_drccpSatRegion_iff.mp ha
  rw [drccpMomentLin_eq_sum_inner, show -(∑ i, inner ℝ (p₀ i) (d i)) - ∑ i, μ₀ i * b i =
      ∑ i, (-inner ℝ (p₀ i) (d i) - μ₀ i * b i) by
    rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib]]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [← hstat i, inner_sub_right, inner_neg_right, inner_smul_right,
    ContinuousLinearMap.adjoint_inner_right]
  have hcone : 0 ≤ inner ℝ (d i - D i (a i)) (p₀ i) :=
    hp₀ i (mem_conicUncertaintySet_iff.mp (mem_drccpProductSupport_iff.mp ha𝒜 i))
  rw [inner_sub_left, real_inner_comm (p₀ i) (d i)] at hcone
  linarith [mul_nonneg (hμ₀ i) (sub_nonneg.mpr (hasat i))]

private lemma vio_regional_weak_duality {K : ∀ i, ProperCone ℝ (F i)} {D : ∀ i, E →L[ℝ] F i}
    {d : ∀ i, F i} {e : ι → τ → E} {b : ι → ℝ} {x : E} {β : τ → ℝ} {k : ι} {pk : ∀ i, F i}
    {μ₁k : ℝ} (hdual : IsVioRegionalDualFeasible K D e x β k pk μ₁k) {a : ι → E}
    (ha : a ∈ drccpClosedVioRegion (drccpProductSupport K D d) b x k) :
    -(∑ i, inner ℝ (pk i) (d i)) + μ₁k * b k ≤ drccpMomentLin e β a := by
  classical
  obtain ⟨hpk, hμ₁, hother, hk⟩ := hdual; obtain ⟨ha𝒜, hvio⟩ := mem_drccpClosedVioRegion_iff.mp ha
  rw [drccpMomentLin_eq_sum_inner]
  have hterm : ∀ i : ι, -inner ℝ (pk i) (d i) + (if i = k then μ₁k * b k else 0) ≤
      inner ℝ (a i) (∑ t, β t • e i t) := fun i ↦ by
    have hcone : 0 ≤ inner ℝ (d i - D i (a i)) (pk i) :=
      hpk i (mem_conicUncertaintySet_iff.mp (mem_drccpProductSupport_iff.mp ha𝒜 i))
    rw [inner_sub_left, real_inner_comm (pk i) (d i)] at hcone
    by_cases hik : i = k
    · subst hik; simp only [↓reduceIte]
      rw [← hk, inner_add_right, inner_neg_right, inner_smul_right,
        ContinuousLinearMap.adjoint_inner_right]
      linarith [mul_nonneg hμ₁ (sub_nonneg.mpr hvio)]
    · simp only [hik, ↓reduceIte, add_zero]
      rw [← hother i hik, inner_neg_right, ContinuousLinearMap.adjoint_inner_right]; linarith
  simpa [Finset.sum_add_distrib, Finset.sum_neg_distrib] using
    Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hterm i

/-- **Conic DRCCP Dual Feasibility Equivalence (`\label{prop:drccp_dual}`)** for
`M = 1`, `h₁ = |I|`, and linear component constraints over `drccpProductSupport K D d`. -/
theorem prop_drccp_dual_iff [MeasurableSpace E] [BorelSpace E] {𝒳 : Set E}
    {K : ∀ i, ProperCone ℝ (F i)} {D : ∀ i, E →L[ℝ] F i} {d : ∀ i, F i} {e : ι → τ → E}
    {γ : τ → ℝ} {b : ι → ℝ} {ε : ℝ}
    (hVioNe : ∀ x ∈ 𝒳, ∀ k : ι, (drccpStrictVioRegion (drccpProductSupport K D d) b x k).Nonempty)
    (hMomSlater : ∃ μ₀ : Measure (ι → E), Optimization.IsMomentSlaterPoint
      (drccpProductSupport K D d) (fun t a ↦ ∑ i, inner ℝ (e i t) (a i)) γ μ₀)
    (hRegDual : ∀ x ∈ 𝒳, ∀ β : τ → ℝ, (∀ t, 0 ≤ β t) →
      HasDrccpRegionalStrongDuality K D d e b x β) (x : E) :
    x ∈ drccpFeasible (Ξ := fun _ : Unit ↦ ι → E) (ι := fun _ : Unit ↦ ι) 𝒳
        (fun _ ↦ Optimization.momentAmbiguitySet (drccpProductSupport K D d)
          (fun t a ↦ ∑ i, inner ℝ (e i t) (a i)) γ)
        (fun _ i a y ↦ inner ℝ (a i) y) (fun _ ↦ b) (fun _ ↦ Fintype.card ι) (fun _ ↦ ε) ↔
      ∃ (α : ℝ) (β : τ → ℝ) (p₀ : ∀ i, F i) (p : ι → ∀ i, F i) (μ₀ μ₁ : ι → ℝ),
        (x, α, β, p₀, p, μ₀, μ₁) ∈ drccpDualFeasible 𝒳 K D d e γ b ε := by
  let 𝒜 : Set (ι → E) := drccpProductSupport K D d
  let g : τ → (ι → E) → ℝ := fun t a ↦ ∑ i, inner ℝ (e i t) (a i)
  let P : Set (Measure (ι → E)) := Optimization.momentAmbiguitySet 𝒜 g γ
  let s : (ι → E) → ℝ := fun a ↦
    groupSatisfactionIndicator (fun i a y ↦ inner ℝ (a i) y) b (Fintype.card ι) a x
  have hcomp_meas : ∀ i : ι, MeasurableSet {a : ι → E | inner ℝ (a i) x ≤ b i} := fun i ↦
    measurableSet_le
      ((continuous_id.inner continuous_const).measurable.comp (measurable_pi_apply i))
      measurable_const
  have hs_int : ∀ μ ∈ P, Integrable (fun a ↦ -s a) μ := fun μ hμ ↦ by
    have : IsProbabilityMeasure μ := (Optimization.mem_momentAmbiguitySet_iff.mp hμ).1
    exact (integrable_groupSatisfactionIndicator hcomp_meas).neg
  have hs_eval : ∀ μ ∈ P, ∫ a, (-s a) ∂μ =
      -μ.real (groupSatisfactionEvent (fun i a y ↦ inner ℝ (a i) y) b (Fintype.card ι) x) :=
    fun μ _ ↦ by
      rw [integral_neg]; exact congrArg Neg.neg (integral_groupSatisfactionIndicator hcomp_meas)
  obtain ⟨μS, hμS⟩ := hMomSlater
  have h𝒜_ne : 𝒜.Nonempty := by
    by_contra hne; rw [Set.not_nonempty_iff_eq_empty] at hne
    have h1 : μS 𝒜ᶜ = 1 := by simp [hne, hμS.1.measure_univ]
    exact zero_ne_one (hμS.2.1.symm.trans h1)
  rw [mem_drccpFeasible_iff]
  constructor
  · rintro ⟨hx𝒳, hrow⟩
    have hneg_le : ∀ μ ∈ P, ∫ a, (-s a) ∂μ ≤ -(1 - ε) := fun μ hμ ↦ by
      rw [hs_eval μ hμ]; linarith [hrow () μ hμ]
    have hbdd_P : BddAbove ((fun μ ↦ ∫ a, (-s a) ∂μ) '' P) :=
      ⟨-(1 - ε), forall_mem_image.mpr hneg_le⟩
    have hsSup_le : sSup ((fun μ ↦ ∫ a, (-s a) ∂μ) '' P) ≤ -(1 - ε) :=
      csSup_le ⟨_, ⟨μS, hμS.mem_momentAmbiguitySet, rfl⟩⟩ (forall_mem_image.mpr hneg_le)
    obtain ⟨β, hβ, hbdd_S, hdual_eq⟩ :=
      Optimization.exists_momentDualObj_eq_sSup_integral_of_slater hμS hs_int hbdd_P
    let α : ℝ := -sSup ((fun a ↦ -s a - ∑ t, β t * g t a) '' 𝒜)
    have hα_eps : 1 - ε ≤ α - ∑ t, β t * γ t := by
      have h1 := hdual_eq.trans_le hsSup_le; rw [Optimization.momentDualObj_apply] at h1
      dsimp only [α]; linarith
    have hpt : ∀ a ∈ 𝒜, α - drccpMomentLin e β a ≤ s a := fun a ha ↦ by
      have hle : -s a - ∑ t, β t * g t a ≤ -α := by
        dsimp only [α]; rw [neg_neg]; exact le_csSup hbdd_S ⟨a, ha, rfl⟩
      rw [drccpMomentLin_apply]; linarith
    obtain ⟨⟨hSatNe, _, p₀, μ₀, hp₀_feas, hp₀_eq⟩, hVio⟩ :=
      hasDrccpRegionalStrongDuality_iff.mp (hRegDual x hx𝒳 β hβ)
    have hα_sat : α ≤ 1 - (∑ i, inner ℝ (p₀ i) (d i)) - ∑ i, μ₀ i * b i := by
      have hle_inf : α - 1 ≤ sInf (drccpMomentLin e β '' drccpSatRegion 𝒜 b x) := by
        refine le_csInf (hSatNe.image _) ?_
        rintro _ ⟨a, ha, rfl⟩
        have hs1 : s a = 1 :=
          groupSatisfactionIndicator_eq_one_iff.mpr (mem_groupSatisfactionEvent_card_iff.mpr ha.2)
        linarith [hpt a ha.1]
      linarith
    have hVio_cert : ∀ k : ι, ∃ (pk : ∀ i, F i) (μ₁k : ℝ),
        IsVioRegionalDualFeasible K D e x β k pk μ₁k ∧
          α ≤ -(∑ i, inner ℝ (pk i) (d i)) + μ₁k * b k := fun k ↦ by
      obtain ⟨_, pk, μ₁k, hpk_feas, hpk_eq⟩ := hVio k
      have hstrict : drccpStrictVioRegion 𝒜 b x k ⊆ {y | α ≤ drccpMomentLin e β y} := fun a ha ↦ by
        have hs0 : s a = 0 := groupSatisfactionIndicator_eq_zero_iff.mpr fun hmem ↦
          not_lt_of_ge (mem_groupSatisfactionEvent_card_iff.mp hmem k) ha.2
        change α ≤ drccpMomentLin e β a; linarith [hpt a ha.1]
      have hcl_ne : (drccpClosedVioRegion 𝒜 b x k).Nonempty :=
        (hVioNe x hx𝒳 k).mono fun _ hy ↦
          ⟨(mem_drccpStrictVioRegion_iff.mp hy).1, (mem_drccpStrictVioRegion_iff.mp hy).2.le⟩
      have hle_inf : α ≤ sInf (drccpMomentLin e β '' drccpClosedVioRegion 𝒜 b x k) := by
        refine le_csInf (hcl_ne.image _) ?_
        rintro _ ⟨a, ha, rfl⟩
        exact closure_minimal hstrict (isClosed_le continuous_const (continuous_drccpMomentLin e β))
          (closure_drccpStrictVioRegion_eq (convex_drccpProductSupport K D d)
            (hVioNe x hx𝒳 k) ▸ ha).1
      exact ⟨pk, μ₁k, hpk_feas, by linarith⟩
    choose p μ₁ hp_feas hα_vio using hVio_cert
    refine ⟨α, β, p₀, p, μ₀, μ₁, mem_drccpDualFeasible_iff.mpr ⟨hx𝒳, hβ, hp₀_feas.1,
      fun k ↦ (hp_feas k).1, hp₀_feas.2.1, fun k ↦ (hp_feas k).2.1, hα_eps, hα_sat, hp₀_feas.2.2,
      hα_vio, fun k ↦ (hp_feas k).2.2.1, fun k ↦ (hp_feas k).2.2.2⟩⟩
  · rintro ⟨α, β, p₀, p, μ₀, μ₁, hfeas⟩
    obtain ⟨hx𝒳, hβ, hp₀K, hpK, hμ₀, hμ₁, hα_eps, hα_sat, hstat₀, hα_vio, hstat_o, hstat_k⟩ :=
      mem_drccpDualFeasible_iff.mp hfeas
    have hpt : ∀ a ∈ 𝒜, -s a - ∑ t, β t * g t a ≤ -α := fun a ha ↦ by
      by_cases hsat : ∀ i, inner ℝ (a i) x ≤ b i
      · have hs1 : s a = 1 :=
          groupSatisfactionIndicator_eq_one_iff.mpr (mem_groupSatisfactionEvent_card_iff.mpr hsat)
        have hw := sat_regional_weak_duality ⟨hp₀K, hμ₀, hstat₀⟩ ⟨ha, hsat⟩
        rw [drccpMomentLin_apply] at hw; dsimp only [g]; linarith
      · push Not at hsat; obtain ⟨k, hk⟩ := hsat
        have hs0 : s a = 0 := groupSatisfactionIndicator_eq_zero_iff.mpr fun hmem ↦
          not_lt_of_ge (mem_groupSatisfactionEvent_card_iff.mp hmem k) hk
        have hw := vio_regional_weak_duality ⟨hpK k, hμ₁ k, hstat_o k, hstat_k k⟩ ⟨ha, hk.le⟩
        rw [drccpMomentLin_apply] at hw; dsimp only [g]; linarith [hα_vio k]
    have hbdd_S : BddAbove ((fun a ↦ -s a - ∑ t, β t * g t a) '' 𝒜) :=
      ⟨-α, forall_mem_image.mpr hpt⟩
    have hsSup_le : sSup ((fun a ↦ -s a - ∑ t, β t * g t a) '' 𝒜) ≤ -α :=
      csSup_le (h𝒜_ne.image _) (forall_mem_image.mpr hpt)
    refine ⟨hx𝒳, fun _ μ hμ ↦ ?_⟩
    have hweak := Optimization.integral_le_momentDualObj hμ (hs_int μ hμ) hβ hbdd_S
    rw [Optimization.momentDualObj_apply, hs_eval μ hμ] at hweak; linarith

/-- **Conic DRCCP Optimal Value Equality (`\label{prop:drccp_dual}`)**: primal
`drccpOptVal` coincides with the infimum over `drccpDualFeasible` in `EReal`. -/
theorem prop_drccp_dual_optVal_eq [MeasurableSpace E] [BorelSpace E] (𝒳 : Set E)
    {K : ∀ i, ProperCone ℝ (F i)} {D : ∀ i, E →L[ℝ] F i} {d : ∀ i, F i} {e : ι → τ → E}
    {γ : τ → ℝ} {b : ι → ℝ} {ε : ℝ}
    (hVioNe : ∀ x ∈ 𝒳, ∀ k : ι, (drccpStrictVioRegion (drccpProductSupport K D d) b x k).Nonempty)
    (hMomSlater : ∃ μ₀ : Measure (ι → E), Optimization.IsMomentSlaterPoint
      (drccpProductSupport K D d) (fun t a ↦ ∑ i, inner ℝ (e i t) (a i)) γ μ₀)
    (hRegDual : ∀ x ∈ 𝒳, ∀ β : τ → ℝ, (∀ t, 0 ≤ β t) →
      HasDrccpRegionalStrongDuality K D d e b x β) (c : E) :
    drccpOptVal (Ξ := fun _ : Unit ↦ ι → E) (ι := fun _ : Unit ↦ ι) 𝒳
        (fun _ ↦ Optimization.momentAmbiguitySet (drccpProductSupport K D d)
          (fun t a ↦ ∑ i, inner ℝ (e i t) (a i)) γ)
        (fun _ i a y ↦ inner ℝ (a i) y) (fun _ ↦ b) (fun _ ↦ Fintype.card ι) (fun _ ↦ ε) c =
      sInf ((fun z : E × ℝ × (τ → ℝ) × (∀ i, F i) × (ι → ∀ i, F i) × (ι → ℝ) × (ι → ℝ) ↦
        (inner ℝ c z.1 : EReal)) '' drccpDualFeasible 𝒳 K D d e γ b ε) := by
  rw [drccpOptVal_apply]; congr 1; ext v; simp only [Set.mem_image, Prod.exists]
  exact ⟨fun ⟨x, hx, hv⟩ ↦
      let ⟨α, β, p₀, p, μ₀, μ₁, hf⟩ := (prop_drccp_dual_iff hVioNe hMomSlater hRegDual x).mp hx
      ⟨x, α, β, p₀, p, μ₀, μ₁, hf, hv⟩,
    fun ⟨x, α, β, p₀, p, μ₀, μ₁, hf, hv⟩ ↦
      ⟨x, (prop_drccp_dual_iff hVioNe hMomSlater hRegDual x).mpr ⟨α, β, p₀, p, μ₀, μ₁, hf⟩, hv⟩⟩
end DualReformulation

section BoxNonVacuityWitness

private lemma inner_finTwo (u v : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ u v = u.ofLp 0 * v.ofLp 0 + u.ofLp 1 * v.ofLp 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp only [RCLike.inner_apply, RCLike.conj_to_real]; ring

private lemma planarBox_mem {v : EuclideanSpace ℝ (Fin 2)} (h0l : 0 ≤ v.ofLp 0) (h0u : v.ofLp 0 ≤ 2)
    (h1l : 0 ≤ v.ofLp 1) (h1u : v.ofLp 1 ≤ 2) :
    v ∈ conicUncertaintySet (ProperCone.nonnegOrthant (Fin 4)) planarBoxMap !₂[0, 0, 2, 2] := by
  rw [mem_conicUncertaintySet_iff, ProperCone.mem_nonnegOrthant_iff]
  intro j; fin_cases j <;>
    simp only [planarBoxMap_apply, WithLp.ofLp_sub, Pi.sub_apply] <;> norm_num <;> linarith

private lemma planarBox_bounds {a : EuclideanSpace ℝ (Fin 2)}
    (ha : a ∈ conicUncertaintySet (ProperCone.nonnegOrthant (Fin 4)) planarBoxMap !₂[0, 0, 2, 2]) :
    0 ≤ a.ofLp 0 ∧ a.ofLp 0 ≤ 2 ∧ 0 ≤ a.ofLp 1 ∧ a.ofLp 1 ≤ 2 := by
  rw [mem_conicUncertaintySet_iff, ProperCone.mem_nonnegOrthant_iff] at ha
  have h0 := ha 0; have h1 := ha 1; have h2 := ha 2; have h3 := ha 3
  simp only [planarBoxMap_apply, WithLp.ofLp_sub, Pi.sub_apply] at h0 h1 h2 h3
  norm_num at h0 h1 h2 h3; exact ⟨h0, by linarith, h1, by linarith⟩

private lemma planarBoxMap_adjoint_neg_lower (u₀ u₁ : ℝ) :
    -planarBoxMap.adjoint (!₂[u₀, u₁, 0, 0] : EuclideanSpace ℝ (Fin 4)) = !₂[u₀, u₁] := by
  refine ext_inner_left ℝ fun a ↦ ?_
  rw [inner_neg_right, ContinuousLinearMap.adjoint_inner_right, PiLp.inner_apply, Fin.sum_univ_four,
    inner_finTwo]
  simp only [planarBoxMap_apply, RCLike.inner_apply, RCLike.conj_to_real]; norm_num; ring

private lemma planarBox_adjoint_eq_smul_ones (u : ℝ) :
    -planarBoxMap.adjoint (!₂[u, u, 0, 0] : EuclideanSpace ℝ (Fin 4)) =
      u • (!₂[1, 1] : EuclideanSpace ℝ (Fin 2)) :=
  (planarBoxMap_adjoint_neg_lower u u).trans (by ext j; fin_cases j <;> simp)

private lemma mem_nonnegOrthant_four_lower {u₀ u₁ : ℝ} (h₀ : 0 ≤ u₀) (h₁ : 0 ≤ u₁) :
    (!₂[u₀, u₁, 0, 0] : EuclideanSpace ℝ (Fin 4)) ∈
      ProperCone.innerDual (ProperCone.nonnegOrthant (Fin 4) : Set (EuclideanSpace ℝ (Fin 4))) := by
  rw [(ProperCone.isSelfDual_nonnegOrthant (Fin 4)).innerDual_eq, ProperCone.mem_nonnegOrthant_iff]
  intro j; fin_cases j <;> simp [h₀, h₁]

/-- Intended-domain non-vacuity witness for `prop_drccp_dual_iff` (`\label{prop:drccp_dual}`)
on the coupled two-constraint (`I = 2`) planar box product `[0, 2]² × [0, 2]²` with
`𝔼[∑ i, (a_i)₀ + (a_i)₁] ≤ 1/4`
and full-dimensional decision cone `𝒳 = {x ∈ ℝ² | 1 ≤ x₀ ∧ x₀ ≤ x₁}`: unconditionally proves
assumptions (i)–(iii), certifies DRCCP feasibility of `x = (1, 2)` at `ε = 1 / 2` via strictly
nonzero coupled dual multipliers, and proves infeasibility at `ε = 1 / 4`. -/
theorem drccp_dual_box_witness_finTwo :
    let 𝒳 : Set (EuclideanSpace ℝ (Fin 2)) := {x | 1 ≤ x.ofLp 0 ∧ x.ofLp 0 ≤ x.ofLp 1}
    let K : Fin 2 → ProperCone ℝ (EuclideanSpace ℝ (Fin 4)) :=
      fun _ ↦ ProperCone.nonnegOrthant (Fin 4)
    let D : Fin 2 → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 4) := fun _ ↦ planarBoxMap
    let d : Fin 2 → EuclideanSpace ℝ (Fin 4) := fun _ ↦ !₂[0, 0, 2, 2]
    let e : Fin 2 → Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ _ ↦ !₂[1, 1]
    let γ : Fin 1 → ℝ := fun _ ↦ 1 / 4
    let b : Fin 2 → ℝ := fun _ ↦ 1
    let x : EuclideanSpace ℝ (Fin 2) := !₂[1, 2]
    let P : Set (Measure (Fin 2 → EuclideanSpace ℝ (Fin 2))) :=
      Optimization.momentAmbiguitySet (drccpProductSupport K D d)
        (fun t a ↦ ∑ i, inner ℝ (e i t) (a i)) γ
    (∀ y ∈ 𝒳, ∀ k : Fin 2, (drccpStrictVioRegion (drccpProductSupport K D d) b y k).Nonempty) ∧
      (∃ μ₀, Optimization.IsMomentSlaterPoint (drccpProductSupport K D d)
        (fun t a ↦ ∑ i, inner ℝ (e i t) (a i)) γ μ₀) ∧
      (∀ y ∈ 𝒳, ∀ β : Fin 1 → ℝ, (∀ t, 0 ≤ β t) → HasDrccpRegionalStrongDuality K D d e b y β) ∧
      x ∈ drccpFeasible (Ξ := fun _ : Unit ↦ Fin 2 → EuclideanSpace ℝ (Fin 2))
          (ι := fun _ : Unit ↦ Fin 2) 𝒳 (fun _ ↦ P) (fun _ i a y ↦ inner ℝ (a i) y)
          (fun _ ↦ b) (fun _ ↦ 2) (fun _ ↦ 1 / 2) ∧
      x ∉ drccpFeasible (Ξ := fun _ : Unit ↦ Fin 2 → EuclideanSpace ℝ (Fin 2))
          (ι := fun _ : Unit ↦ Fin 2) 𝒳 (fun _ ↦ P) (fun _ i a y ↦ inner ℝ (a i) y)
          (fun _ ↦ b) (fun _ ↦ 2) (fun _ ↦ 1 / 4) := by
  intro 𝒳 K D d e γ b x P
  have h0box : (!₂[0, 0] : EuclideanSpace ℝ (Fin 2)) ∈
      conicUncertaintySet (ProperCone.nonnegOrthant (Fin 4)) planarBoxMap !₂[0, 0, 2, 2] :=
    planarBox_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hVioNe : ∀ y ∈ 𝒳, ∀ k : Fin 2,
      (drccpStrictVioRegion (drccpProductSupport K D d) b y k).Nonempty := fun y hy k ↦
    ⟨fun _ ↦ !₂[2, 2], mem_drccpProductSupport_iff.mpr fun _ ↦
        planarBox_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      by rw [inner_finTwo]; norm_num [b]; linarith [hy.1, hy.2]⟩
  have hMomSlater : ∃ μ₀, Optimization.IsMomentSlaterPoint (drccpProductSupport K D d)
      (fun t a ↦ ∑ i, inner ℝ (e i t) (a i)) γ μ₀ := by
    let a₀ : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ !₂[1 / 32, 1 / 32]
    have ha₀ : a₀ ∈ drccpProductSupport K D d := mem_drccpProductSupport_iff.mpr fun _ ↦
      planarBox_mem (by norm_num [a₀]) (by norm_num [a₀]) (by norm_num [a₀]) (by norm_num [a₀])
    refine ⟨Measure.dirac a₀, Optimization.isMomentSlaterPoint_iff.mpr ⟨inferInstance,
      by rw [Measure.dirac_apply, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr ha₀)],
      fun _ ↦ integrable_dirac (by simp), fun t ↦ ?_⟩⟩
    fin_cases t; rw [integral_dirac, Fin.sum_univ_two]
    simp only [inner_finTwo]; norm_num [a₀, e, γ]
  have hRegDual : ∀ y ∈ 𝒳, ∀ β : Fin 1 → ℝ, (∀ t, 0 ≤ β t) →
      HasDrccpRegionalStrongDuality K D d e b y β := by
    intro y hy β hβ; have hβ0 : 0 ≤ β 0 := hβ 0
    have hy1_ge1 : 1 ≤ y.ofLp 1 := hy.1.trans hy.2
    have hy1_pos : 0 < y.ofLp 1 := lt_of_lt_of_le zero_lt_one hy1_ge1
    have hL_eval : ∀ a : Fin 2 → EuclideanSpace ℝ (Fin 2),
        drccpMomentLin e β a =
          β 0 * (((a 0).ofLp 0 + (a 0).ofLp 1) + ((a 1).ofLp 0 + (a 1).ofLp 1)) := fun a ↦ by
      rw [drccpMomentLin_apply, Fin.sum_univ_one, Fin.sum_univ_two]
      simp only [inner_finTwo, e]; norm_num
    have hzero_sat : (fun _ : Fin 2 ↦ (!₂[0, 0] : EuclideanSpace ℝ (Fin 2))) ∈
        drccpSatRegion (drccpProductSupport K D d) b y :=
      ⟨mem_drccpProductSupport_iff.mpr fun _ ↦ h0box, fun _ ↦ by rw [inner_finTwo]; norm_num [b]⟩
    have hsat_nn : ∀ a ∈ drccpSatRegion (drccpProductSupport K D d) b y,
        0 ≤ drccpMomentLin e β a := fun a ha ↦ by
      rw [hL_eval]
      have hb0 := planarBox_bounds (mem_drccpProductSupport_iff.mp ha.1 0)
      have hb1 := planarBox_bounds (mem_drccpProductSupport_iff.mp ha.1 1)
      exact mul_nonneg hβ0 (by linarith [hb0.1, hb0.2.2.1, hb1.1, hb1.2.2.1])
    have hsat_inf : sInf (drccpMomentLin e β '' drccpSatRegion (drccpProductSupport K D d) b y) =
        0 :=
      le_antisymm ((show drccpMomentLin e β (fun _ ↦ !₂[0, 0]) = 0 by rw [hL_eval]; norm_num) ▸
          csInf_le ⟨0, forall_mem_image.mpr hsat_nn⟩ ⟨_, hzero_sat, rfl⟩)
        (le_csInf ⟨_, ⟨_, hzero_sat, rfl⟩⟩ (forall_mem_image.mpr hsat_nn))
    refine hasDrccpRegionalStrongDuality_iff.mpr ⟨⟨⟨_, hzero_sat⟩,
      ⟨0, forall_mem_image.mpr hsat_nn⟩, fun _ ↦ !₂[β 0, β 0, 0, 0], fun _ ↦ 0,
      ⟨fun _ ↦ mem_nonnegOrthant_four_lower hβ0 hβ0, fun _ ↦ le_rfl, fun _ ↦ by
        rw [zero_smul, sub_zero, Fin.sum_univ_one]; exact planarBox_adjoint_eq_smul_ones (β 0)⟩,
      by rw [hsat_inf]; simp [PiLp.inner_apply, Fin.sum_univ_four, d]⟩, fun k ↦ ?_⟩
    have hvio_lb : ∀ a ∈ drccpClosedVioRegion (drccpProductSupport K D d) b y k,
        β 0 / y.ofLp 1 ≤ drccpMomentLin e β a := fun a ha ↦ by
      have hbk := planarBox_bounds (mem_drccpProductSupport_iff.mp ha.1 k)
      have hb0 := planarBox_bounds (mem_drccpProductSupport_iff.mp ha.1 0)
      have hb1 := planarBox_bounds (mem_drccpProductSupport_iff.mp ha.1 1)
      have hge1 : 1 ≤ (a k).ofLp 0 * y.ofLp 0 + (a k).ofLp 1 * y.ofLp 1 := by
        have h1 := ha.2; rw [inner_finTwo] at h1; linarith [show b k = 1 from rfl]
      have hsum_k : 1 / y.ofLp 1 ≤ (a k).ofLp 0 + (a k).ofLp 1 := by
        rw [div_le_iff₀ hy1_pos]; linarith [mul_le_mul_of_nonneg_left hy.2 hbk.1]
      rw [hL_eval, div_eq_mul_inv, show β 0 * (y.ofLp 1)⁻¹ = β 0 * (1 / y.ofLp 1) by ring]
      refine mul_le_mul_of_nonneg_left ?_ hβ0
      fin_cases k
      · simp only [Fin.zero_eta] at hsum_k; linarith [hb1.1, hb1.2.2.1]
      · simp only [Fin.mk_one] at hsum_k; linarith [hb0.1, hb0.2.2.1]
    let aStar : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦
      if i = k then !₂[0, (y.ofLp 1)⁻¹] else !₂[0, 0]
    have haStar_mem : aStar ∈ drccpClosedVioRegion (drccpProductSupport K D d) b y k := by
      refine ⟨mem_drccpProductSupport_iff.mpr fun i ↦ by
        dsimp only [aStar]; split_ifs
        · exact planarBox_mem (by norm_num) (by norm_num) (by simpa using inv_nonneg.mpr hy1_pos.le)
            (by simpa using (inv_le_one_of_one_le₀ hy1_ge1).trans (by norm_num : (1 : ℝ) ≤ 2))
        · exact h0box, ?_⟩
      simp only [aStar, ↓reduceIte, inner_finTwo, Matrix.cons_val_zero, Matrix.cons_val_one,
        zero_mul, zero_add, b]
      rw [inv_mul_cancel₀ hy1_pos.ne']
    have hvio_inf : sInf (drccpMomentLin e β ''
        drccpClosedVioRegion (drccpProductSupport K D d) b y k) = β 0 / y.ofLp 1 :=
      le_antisymm ((show drccpMomentLin e β aStar = β 0 / y.ofLp 1 by
          rw [hL_eval]; fin_cases k <;> simp [aStar, div_eq_mul_inv]) ▸
          csInf_le ⟨β 0 / y.ofLp 1, forall_mem_image.mpr hvio_lb⟩ ⟨aStar, haStar_mem, rfl⟩)
        (le_csInf ⟨_, ⟨aStar, haStar_mem, rfl⟩⟩ (forall_mem_image.mpr hvio_lb))
    let pk : Fin 2 → EuclideanSpace ℝ (Fin 4) := fun i ↦
      if i = k then !₂[β 0 * (1 - y.ofLp 0 / y.ofLp 1), 0, 0, 0] else !₂[β 0, β 0, 0, 0]
    have hu0 : 0 ≤ β 0 * (1 - y.ofLp 0 / y.ofLp 1) :=
      mul_nonneg hβ0 (sub_nonneg.mpr ((div_le_one hy1_pos).mpr hy.2))
    refine ⟨⟨β 0 / y.ofLp 1, forall_mem_image.mpr hvio_lb⟩, pk, β 0 / y.ofLp 1,
      ⟨fun i ↦ by
          dsimp only [pk]; split_ifs
          exacts [mem_nonnegOrthant_four_lower hu0 le_rfl, mem_nonnegOrthant_four_lower hβ0 hβ0],
        div_nonneg hβ0 hy1_pos.le,
        fun i hik ↦ by
          simp only [pk, D, hik, ↓reduceIte, Fin.sum_univ_one]
          exact planarBox_adjoint_eq_smul_ones (β 0),
        by
          simp only [pk, D, ↓reduceIte, Fin.sum_univ_one]; rw [planarBoxMap_adjoint_neg_lower]
          have h0 : β 0 * (1 - y.ofLp 0 / y.ofLp 1) + β 0 / y.ofLp 1 * y.ofLp 0 = β 0 := by
            field_simp [hy1_pos.ne']; ring
          ext j; fin_cases j
          · simp [e, h0]
          · simp [e, div_mul_cancel₀ _ hy1_pos.ne']⟩, ?_⟩
    have hinner0 : ∀ i : Fin 2, inner ℝ (pk i) (d i) = 0 := fun i ↦ by
      dsimp only [pk]; split_ifs <;> simp [PiLp.inner_apply, Fin.sum_univ_four, d]
    simp [hinner0, hvio_inf, b]
  have hx_feas : x ∈ drccpFeasible (Ξ := fun _ : Unit ↦ Fin 2 → EuclideanSpace ℝ (Fin 2))
      (ι := fun _ : Unit ↦ Fin 2) 𝒳 (fun _ ↦ P) (fun _ i a y ↦ inner ℝ (a i) y)
      (fun _ ↦ b) (fun _ ↦ 2) (fun _ ↦ 1 / 2) := by
    rw [show (fun _ : Unit ↦ (2 : ℕ)) = fun _ ↦ Fintype.card (Fin 2) from rfl,
      prop_drccp_dual_iff hVioNe hMomSlater hRegDual x]
    let p : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 4) := fun k i ↦
      if i = k then !₂[1, 0, 0, 0] else !₂[2, 2, 0, 0]
    refine ⟨1, fun _ ↦ 2, fun _ ↦ !₂[2, 2, 0, 0], p, fun _ ↦ 0, fun _ ↦ 1,
      mem_drccpDualFeasible_iff.mpr ⟨⟨by norm_num [x], by norm_num [x]⟩, fun _ ↦ by norm_num,
        fun _ ↦ mem_nonnegOrthant_four_lower (by norm_num) (by norm_num),
        fun k i ↦ by
          dsimp only [p]; split_ifs <;> exact mem_nonnegOrthant_four_lower (by norm_num)
            (by norm_num),
        fun _ ↦ le_rfl, fun _ ↦ zero_le_one, by rw [Fin.sum_univ_one]; norm_num [γ],
        by simp [PiLp.inner_apply, Fin.sum_univ_four, d],
        fun _ ↦ by
          rw [zero_smul, sub_zero, Fin.sum_univ_one]; exact planarBox_adjoint_eq_smul_ones 2,
        fun k ↦ by
          have hp0 : ∀ i : Fin 2, inner ℝ (p k i) (d i) = 0 := fun i ↦ by
            dsimp only [p]; split_ifs <;> simp [PiLp.inner_apply, Fin.sum_univ_four, d]
          simp [hp0, b],
        fun k i hik ↦ by
          simp only [p, D, hik, ↓reduceIte, Fin.sum_univ_one]
          exact planarBox_adjoint_eq_smul_ones 2,
        fun k ↦ by
          simp only [p, D, ↓reduceIte, one_smul, Fin.sum_univ_one]
          rw [planarBoxMap_adjoint_neg_lower]; ext j; fin_cases j <;> norm_num [x, e]⟩⟩
  have hx_not : x ∉ drccpFeasible (Ξ := fun _ : Unit ↦ Fin 2 → EuclideanSpace ℝ (Fin 2))
      (ι := fun _ : Unit ↦ Fin 2) 𝒳 (fun _ ↦ P) (fun _ i a y ↦ inner ℝ (a i) y)
      (fun _ ↦ b) (fun _ ↦ 2) (fun _ ↦ 1 / 4) := by
    intro hfeas
    let a₀ : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ !₂[0, 0]
    let a₁ : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![!₂[0, 3 / 4], !₂[0, 0]]
    have hw : MeasureTheory.IsWeightVec (![2 / 3, 1 / 3] : Fin 2 → ℝ) :=
      (MeasureTheory.isWeightVec_iff _).mpr ⟨fun i ↦ by fin_cases i <;> norm_num,
        by simp [Fin.sum_univ_two]; norm_num⟩
    have ha_mem : ∀ r : Fin 2, (![a₀, a₁] r) ∈ drccpProductSupport K D d := fun r ↦ by
      fin_cases r
      · exact mem_drccpProductSupport_iff.mpr fun _ ↦ h0box
      · exact mem_drccpProductSupport_iff.mpr fun i ↦ by
          fin_cases i
          · exact planarBox_mem (by norm_num [a₁]) (by norm_num [a₁])
              (by norm_num [a₁]) (by norm_num [a₁])
          · exact h0box
    have hμ_mem : MeasureTheory.finiteProbMeasure (![a₀, a₁] : Fin 2 → _) ![2 / 3, 1 / 3] ∈ P := by
      rw [Optimization.finiteProbMeasure_mem_momentAmbiguitySet_iff ha_mem hw]
      intro t; fin_cases t; rw [Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_two, inner_finTwo]
      norm_num [a₀, a₁, e, γ]
    have hge := (mem_drccpFeasible_iff.mp hfeas).2 () _ hμ_mem
    have ha₀_sat : a₀ ∈ groupSatisfactionEvent (fun i a y ↦ inner ℝ (a i) y) b 2 x :=
      mem_groupSatisfactionEvent_fin_iff.mpr fun _ ↦ by rw [inner_finTwo]; norm_num [a₀, b]
    have ha₁_not : a₁ ∉ groupSatisfactionEvent (fun i a y ↦ inner ℝ (a i) y) b 2 x := fun hm ↦ by
      have h0 := (mem_groupSatisfactionEvent_fin_iff.mp hm) 0
      rw [inner_finTwo] at h0; norm_num [a₁, x, b] at h0
    rw [Measure.real, MeasureTheory.finiteProbMeasure_apply_of_measurableSingletonClass,
      Fin.sum_univ_two] at hge
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hge
    rw [Set.indicator_of_mem ha₀_sat, Set.indicator_of_notMem ha₁_not, Pi.one_apply, mul_one,
      mul_zero, add_zero, ENNReal.toReal_ofReal (by norm_num)] at hge
    norm_num at hge
  exact ⟨hVioNe, hMomSlater, hRegDual, hx_feas, hx_not⟩
end BoxNonVacuityWitness

section DRCCPRemark

/-- First remark (`\label{DRCCP_remark}`): Pascal's identity counting the regional subproblems of
an `h`-out-of-`I` combinatorial DRCCP (`1 ≤ h`). -/
theorem drccp_combinatorial_region_count {I h : ℕ} (hh : 1 ≤ h) :
    Nat.choose I h + Nat.choose I (h - 1) = Nat.choose (I + 1) h := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hh
  simpa [add_comm] using (Nat.choose_succ_succ I k).symm

/-- Limiting case `ε = 0` (`\label{DRCCP_remark}`): both individual and joint DRCCP at `ε = 0`
coincide with `asDroFeasible`. -/
theorem drccp_eps_zero_iff_asDro {X Ξ 𝔪 : Type*} [Finite 𝔪] [MeasurableSpace Ξ] {𝒳 : Set X}
    {P : 𝔪 → Set (Measure Ξ)} (hP_ne : ∀ m, (P m).Nonempty)
    (hP_prob : ∀ m, ∀ μ ∈ P m, IsProbabilityMeasure μ) {f : 𝔪 → Ξ → X → ℝ} {b : 𝔪 → ℝ}
    (hmeas : ∀ x ∈ 𝒳, ∀ m, MeasurableSet {a : Ξ | f m a x ≤ b m}) :
    drccpIFeasible 𝒳 P f b 0 = asDroFeasible 𝒳 P f b ∧
      drccpJFeasible 𝒳 P f b 0 = asDroFeasible 𝒳 P f b := by
  have hI : drccpIFeasible 𝒳 P f b 0 = asDroFeasible 𝒳 P f b := by
    ext x; by_cases hx : x ∈ 𝒳
    · rw [mem_drccpIFeasible_iff, mem_asDroFeasible_iff_prob_one hP_prob (hmeas x hx)]
      refine and_congr_right' (forall_congr' fun m ↦ forall₂_congr fun μ hμ ↦ ?_)
      have : IsProbabilityMeasure μ := hP_prob m μ hμ
      rw [sub_zero, Measure.real]
      refine ⟨fun hge ↦ ?_, fun h1 ↦ by rw [h1, ENNReal.toReal_one]⟩
      have hle1 : (μ {a : Ξ | f m a x ≤ b m}).toReal ≤ 1 := by
        simpa using ENNReal.toReal_mono (measure_ne_top μ Set.univ)
          (measure_mono (Set.subset_univ _))
      have heq1 : (μ {a : Ξ | f m a x ≤ b m}).toReal = 1 := le_antisymm hle1 hge
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ _), heq1, ENNReal.ofReal_one]
    · simp [hx]
  exact ⟨hI, le_antisymm ((drccpJ_subset_drccpI hP_ne hP_prob hmeas).trans_eq hI)
    (asDro_subset_drccpJ hP_ne hP_prob le_rfl hmeas)⟩
end DRCCPRemark

end DRCCPConicDual

/-! ### 4. Section 5.1.2: BiCS Primal Decomposition for DRCCP -/

section DRCCPBiCS

section MasterProblem
variable {X 𝔪 : Type*} {Ξ ι : 𝔪 → Type*} [∀ m, MeasurableSpace (Ξ m)]

/-- Restricted-support DRCCP feasible set over finite pools `Ahat m`
(`\eqref{DRCCP-master problem}`). -/
def drccpRestrictedFeasible (𝒳 : Set X) (P : ∀ m, Set (Measure (Ξ m))) (Ahat : ∀ m, Finset (Ξ m))
    (f : ∀ m, ι m → Ξ m → X → ℝ) (b : ∀ m, ι m → ℝ) (h : 𝔪 → ℕ) (ε : 𝔪 → ℝ) : Set X :=
  {x ∈ 𝒳 | ∀ m, ∀ μ ∈ restrictedAmbiguitySet (P m) (Ahat m),
    1 - ε m ≤ μ.real (groupSatisfactionEvent (f m) (b m) (h m) x)}

@[simp, grind =] lemma mem_drccpRestrictedFeasible_iff {𝒳 : Set X} {P : ∀ m, Set (Measure (Ξ m))}
    {Ahat : ∀ m, Finset (Ξ m)} {f : ∀ m, ι m → Ξ m → X → ℝ} {b : ∀ m, ι m → ℝ} {h : 𝔪 → ℕ}
    {ε : 𝔪 → ℝ} {x : X} :
    x ∈ drccpRestrictedFeasible 𝒳 P Ahat f b h ε ↔
      x ∈ 𝒳 ∧ ∀ m, ∀ μ ∈ restrictedAmbiguitySet (P m) (Ahat m),
        1 - ε m ≤ μ.real (groupSatisfactionEvent (f m) (b m) (h m) x) := .rfl

section MipReformulation
variable {κ : 𝔪 → Type*} [∀ m, Fintype (ι m)] [∀ m, Fintype (κ m)]

/-- Mixed-integer master problem feasible set `MP-DRCCP` (`\eqref{DRCCP-master problem}`) in
`(x, sComp, sGrp)`. -/
def mpDrccpMipFeasible (𝒳 : Set X) (P : ∀ m, Set (Measure (Ξ m))) (Ahat : ∀ m, Finset (Ξ m))
    (aHat : ∀ m, κ m → Ξ m) (f : ∀ m, ι m → Ξ m → X → ℝ) (b : ∀ m, ι m → ℝ) (h : 𝔪 → ℕ)
    (ε : 𝔪 → ℝ) : Set (X × (∀ m, κ m → ι m → ℝ) × (∀ m, κ m → ℝ)) :=
  {z | match z with
    | (x, sComp, sGrp) =>
      x ∈ 𝒳 ∧ (∀ m k i, sComp m k i = 0 ∨ sComp m k i = 1) ∧
      (∀ m k, sGrp m k = 0 ∨ sGrp m k = 1) ∧
      (∀ m k i, sComp m k i = 1 → f m i (aHat m k) x ≤ b m i) ∧
      (∀ m k, (sGrp m k - 1) * (Fintype.card (ι m) : ℝ) ≤ (∑ i, sComp m k i) - (h m : ℝ)) ∧
      ∀ m, ∀ μ ∈ restrictedAmbiguitySet (P m) (Ahat m),
        1 - ε m ≤ ∑ k, μ.real {aHat m k} * sGrp m k}

@[simp, grind =] lemma mem_mpDrccpMipFeasible_iff {𝒳 : Set X} {P : ∀ m, Set (Measure (Ξ m))}
    {Ahat : ∀ m, Finset (Ξ m)} {aHat : ∀ m, κ m → Ξ m} {f : ∀ m, ι m → Ξ m → X → ℝ}
    {b : ∀ m, ι m → ℝ} {h : 𝔪 → ℕ} {ε : 𝔪 → ℝ} {x : X} {sComp : ∀ m, κ m → ι m → ℝ}
    {sGrp : ∀ m, κ m → ℝ} :
    (x, sComp, sGrp) ∈ mpDrccpMipFeasible 𝒳 P Ahat aHat f b h ε ↔
      x ∈ 𝒳 ∧ (∀ m k i, sComp m k i = 0 ∨ sComp m k i = 1) ∧
      (∀ m k, sGrp m k = 0 ∨ sGrp m k = 1) ∧
      (∀ m k i, sComp m k i = 1 → f m i (aHat m k) x ≤ b m i) ∧
      (∀ m k, (sGrp m k - 1) * (Fintype.card (ι m) : ℝ) ≤ (∑ i, sComp m k i) - (h m : ℝ)) ∧
      ∀ m, ∀ μ ∈ restrictedAmbiguitySet (P m) (Ahat m),
        1 - ε m ≤ ∑ k, μ.real {aHat m k} * sGrp m k := .rfl

private lemma restricted_measure_real_eq_sum {Ξ₀ κ₀ : Type*} [MeasurableSpace Ξ₀]
    [MeasurableSingletonClass Ξ₀] [Fintype κ₀] {A : Finset Ξ₀} {a : κ₀ → Ξ₀}
    (hinj : Function.Injective a) (hrange : Set.range a = (A : Set Ξ₀))
    {μ : Measure Ξ₀} [IsFiniteMeasure μ] (hsupp : μ (A : Set Ξ₀)ᶜ = 0) (S : Set Ξ₀) :
    μ.real S = ∑ k, μ.real {a k} * S.indicator (1 : Ξ₀ → ℝ) (a k) := by
  classical
  have himg : Finset.univ.image a = A := by
    apply Finset.coe_injective; rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, hrange]
  have hμ_dirac : μ = ∑ ξ ∈ A, μ {ξ} • Measure.dirac ξ :=
    Measure.ae_mem_finset_iff.mp (ae_iff.mpr hsupp)
  have hμ_eq : μ = MeasureTheory.finiteProbMeasure a (fun k ↦ μ.real {a k}) := by
    rw [MeasureTheory.finiteProbMeasure_def]
    conv_lhs => rw [hμ_dirac, ← himg, Finset.sum_image (fun _ _ _ _ h ↦ hinj h)]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [ofReal_measureReal]
  have hval : μ S = ∑ k, ENNReal.ofReal (μ.real {a k}) * S.indicator 1 (a k) := by
    conv_lhs => rw [hμ_eq]
    exact MeasureTheory.finiteProbMeasure_apply_of_measurableSingletonClass a _ S
  rw [Measure.real, hval, ENNReal.toReal_sum fun k _ ↦ by
    by_cases hmem : a k ∈ S <;> simp [hmem]]
  exact Finset.sum_congr rfl fun k _ ↦ by by_cases hmem : a k ∈ S <;> simp [hmem, Measure.real]

/-- **Exact MIP equivalence for `MP-DRCCP`** (`\eqref{DRCCP-master problem}`, lines 1900–1904). -/
theorem mpDrccp_mip_iff [∀ m, MeasurableSingletonClass (Ξ m)] {𝒳 : Set X}
    {P : ∀ m, Set (Measure (Ξ m))} (hprob : ∀ m, ∀ μ ∈ P m, IsProbabilityMeasure μ)
    {Ahat : ∀ m, Finset (Ξ m)} {aHat : ∀ m, κ m → Ξ m} (hinj : ∀ m, Function.Injective (aHat m))
    (hrange : ∀ m, Set.range (aHat m) = (Ahat m : Set (Ξ m)))
    {f : ∀ m, ι m → Ξ m → X → ℝ} {b : ∀ m, ι m → ℝ} {h : 𝔪 → ℕ}
    (hh : ∀ m, h m ≤ Fintype.card (ι m)) {ε : 𝔪 → ℝ} {x : X} :
    x ∈ drccpRestrictedFeasible 𝒳 P Ahat f b h ε ↔
      ∃ sComp sGrp, (x, sComp, sGrp) ∈ mpDrccpMipFeasible 𝒳 P Ahat aHat f b h ε := by
  classical
  rw [mem_drccpRestrictedFeasible_iff]
  constructor
  · rintro ⟨hx𝒳, hrest⟩
    let sComp : ∀ m, κ m → ι m → ℝ := fun m k i ↦ if f m i (aHat m k) x ≤ b m i then 1 else 0
    let sGrp : ∀ m, κ m → ℝ := fun m k ↦
      groupSatisfactionIndicator (f m) (b m) (h m) (aHat m k) x
    refine ⟨sComp, sGrp, mem_mpDrccpMipFeasible_iff.mpr ⟨hx𝒳,
      fun m k i ↦ by dsimp only [sComp]; split_ifs <;> simp,
      fun m k ↦ by
        dsimp only [sGrp]; by_cases ha : aHat m k ∈ groupSatisfactionEvent (f m) (b m) (h m) x
        exacts [Or.inr (groupSatisfactionIndicator_eq_one_iff.mpr ha),
          Or.inl (groupSatisfactionIndicator_eq_zero_iff.mpr ha)],
      fun m k i h1 ↦ by
        dsimp only [sComp] at h1; split_ifs at h1 with hle
        · exact hle
        · norm_num at h1,
      fun m k ↦ ?_, fun m μ hμ ↦ ?_⟩⟩
    · have hsum_card : ∑ i : ι m, sComp m k i =
          ({i : ι m | f m i (aHat m k) x ≤ b m i}.ncard : ℝ) := by
        have hset : ({i : ι m | f m i (aHat m k) x ≤ b m i} : Set (ι m)) =
            ((Finset.univ.filter fun i ↦ f m i (aHat m k) x ≤ b m i : Finset (ι m)) : Set (ι m)) :=
          by ext i; simp
        rw [hset, Set.ncard_coe_finset]; simp [sComp, Finset.sum_boole]
      rw [hsum_card]; dsimp only [sGrp]
      by_cases ha : aHat m k ∈ groupSatisfactionEvent (f m) (b m) (h m) x
      · rw [groupSatisfactionIndicator_eq_one_iff.mpr ha, sub_self, zero_mul, sub_nonneg]
        exact Nat.cast_le.mpr ha
      · rw [groupSatisfactionIndicator_eq_zero_iff.mpr ha]
        linarith [Nat.cast_le (α := ℝ).mpr (hh m),
          Nat.cast_nonneg (α := ℝ) ({i : ι m | f m i (aHat m k) x ≤ b m i}.ncard)]
    · have : IsProbabilityMeasure μ := hprob m μ hμ.1
      have hsum_eq := restricted_measure_real_eq_sum (hinj m) (hrange m) hμ.2
        (groupSatisfactionEvent (f m) (b m) (h m) x)
      simpa only [sGrp, groupSatisfactionIndicator_apply, ← hsum_eq] using hrest m μ hμ
  · rintro ⟨sComp, sGrp, hfeas⟩
    obtain ⟨hx𝒳, hbinC, hbinG, himp, hcard, hrest⟩ := mem_mpDrccpMipFeasible_iff.mp hfeas
    refine ⟨hx𝒳, fun m μ hμ ↦ ?_⟩
    have : IsProbabilityMeasure μ := hprob m μ hμ.1
    rw [restricted_measure_real_eq_sum (hinj m) (hrange m) hμ.2]
    refine (hrest m μ hμ).trans (Finset.sum_le_sum fun k _ ↦
      mul_le_mul_of_nonneg_left ?_ measureReal_nonneg)
    rcases hbinG m k with h0 | h1
    · rw [h0]; exact groupSatisfactionIndicator_nonneg (f m) (b m) (h m) (aHat m k) x
    · rw [h1]; have hk := hcard m k; rw [h1, sub_self, zero_mul, sub_nonneg] at hk
      let S : Finset (ι m) := Finset.univ.filter fun i ↦ sComp m k i = 1
      have hS_sum : ∑ i : ι m, sComp m k i = (S.card : ℝ) := by
        calc ∑ i : ι m, sComp m k i
            = ∑ i : ι m, if sComp m k i = 1 then (1 : ℝ) else 0 :=
              Finset.sum_congr rfl fun i _ ↦ by rcases hbinC m k i with h | h <;> simp [h]
          _ = (S.card : ℝ) := by simp [S, Finset.sum_boole]
      rw [hS_sum] at hk
      have hmem : aHat m k ∈ groupSatisfactionEvent (f m) (b m) (h m) x := by
        rw [groupSatisfactionEvent_eq_biUnion]
        exact Set.mem_iUnion.mpr ⟨S, Set.mem_iUnion.mpr ⟨Nat.cast_le.mp hk,
          Set.mem_iInter.mpr fun i ↦ Set.mem_iInter.mpr fun hi ↦
            himp m k i (Finset.mem_filter.mp hi).2⟩⟩
      exact (groupSatisfactionIndicator_eq_one_iff.mpr hmem).ge
end MipReformulation

/-- **Master-problem relaxation** (`\eqref{DRCCP-master problem}`): `drccpFeasible ⊆ MP-DRCCP`. -/
theorem drccpFeasible_subset_mpDrccp (𝒳 : Set X) (P : ∀ m, Set (Measure (Ξ m)))
    (Ahat : ∀ m, Finset (Ξ m)) (f : ∀ m, ι m → Ξ m → X → ℝ) (b : ∀ m, ι m → ℝ) (h : 𝔪 → ℕ)
    (ε : 𝔪 → ℝ) :
    drccpFeasible 𝒳 P f b h ε ⊆ drccpRestrictedFeasible 𝒳 P Ahat f b h ε :=
  fun _ ⟨hx𝒳, hfull⟩ ↦ ⟨hx𝒳, fun m μ hμ ↦ hfull m μ (restrictedAmbiguitySet_subset _ _ hμ)⟩
end MasterProblem

section SubproblemO1
variable {X Ξ ι τ : Type*} [MeasurableSpace Ξ] [MeasurableSingletonClass Ξ]
  [Finite ι] [Fintype τ]

/-- **Oracle 1 finite-support infimum identity (`SP-O1-DRCCP`, `\eqref{SP-bilinear-DRCCP}`)**:
infimum of `∫ s_m dμ` over `momentAmbiguitySet 𝒜 g γ` equals the `(Fintype.card τ + 1)`-point
infimum. -/
theorem spO1_drccp_eq_inf {𝒜 : Set Ξ} {g : τ → Ξ → ℝ} {γ : τ → ℝ} {f : ι → Ξ → X → ℝ}
    {b : ι → ℝ} {h : ℕ} {x : X} (hmeas : ∀ i, MeasurableSet {a : Ξ | f i a x ≤ b i}) :
    sInf ((fun μ ↦ ∫ a, groupSatisfactionIndicator f b h a x ∂μ) ''
        Optimization.momentAmbiguitySet 𝒜 g γ) =
      sInf ((fun p : (Fin (Fintype.card τ + 1) → Ξ) × (Fin (Fintype.card τ + 1) → ℝ) ↦
        ∑ r, p.2 r * groupSatisfactionIndicator f b h (p.1 r) x) ''
          spO1AsDroFeasible 𝒜 g γ) := by
  let s : Ξ → ℝ := fun a ↦ groupSatisfactionIndicator f b h a x
  have hneg_int : ∀ μ ∈ Optimization.momentAmbiguitySet 𝒜 g γ, Integrable (fun a ↦ -s a) μ :=
    fun μ hμ ↦ by
      have : IsProbabilityMeasure μ := (Optimization.mem_momentAmbiguitySet_iff.mp hμ).1
      exact (integrable_groupSatisfactionIndicator hmeas).neg
  have hbdd : BddAbove ((fun μ ↦ ∫ a, (-s a) ∂μ) '' Optimization.momentAmbiguitySet 𝒜 g γ) :=
    ⟨0, forall_mem_image.mpr fun μ _ ↦ by
      rw [integral_neg, neg_nonpos]
      exact integral_nonneg fun a ↦ groupSatisfactionIndicator_nonneg ..⟩
  have hsup := Optimization.sSup_integral_momentAmbiguitySet_eq_finiteSupport hneg_int hbdd
  have hset₁ : (fun μ ↦ ∫ a, (-s a) ∂μ) '' Optimization.momentAmbiguitySet 𝒜 g γ =
      - ((fun μ ↦ ∫ a, s a ∂μ) '' Optimization.momentAmbiguitySet 𝒜 g γ) := by
    ext v; simp only [Set.mem_neg, Set.mem_image]
    exact ⟨fun ⟨μ, hμ, hv⟩ ↦ ⟨μ, hμ, by rw [integral_neg] at hv; linarith⟩,
      fun ⟨μ, hμ, hv⟩ ↦ ⟨μ, hμ, by rw [integral_neg]; linarith⟩⟩
  have hset₂ : (fun p : (Fin (Fintype.card τ + 1) → Ξ) × (Fin (Fintype.card τ + 1) → ℝ) ↦
        ∑ r, p.2 r * (-s (p.1 r))) ''
      {p | (∀ k, p.1 k ∈ 𝒜) ∧ MeasureTheory.IsWeightVec p.2 ∧
        ∀ t, ∑ k, p.2 k * g t (p.1 k) ≤ γ t} =
      - ((fun p : (Fin (Fintype.card τ + 1) → Ξ) × (Fin (Fintype.card τ + 1) → ℝ) ↦
        ∑ r, p.2 r * s (p.1 r)) '' spO1AsDroFeasible 𝒜 g γ) := by
    ext v; simp only [Set.mem_neg, Set.mem_image, spO1AsDroFeasible_def]
    exact ⟨fun ⟨p, hp, hv⟩ ↦ ⟨p, hp, by
        simp only [mul_neg, Finset.sum_neg_distrib] at hv; linarith⟩,
      fun ⟨p, hp, hv⟩ ↦ ⟨p, hp, by simp only [mul_neg, Finset.sum_neg_distrib]; linarith⟩⟩
  rw [hset₁, hset₂] at hsup; rw [Real.sInf_def, Real.sInf_def, hsup]

/-- Probability-measure form of `SP-O1-DRCCP` (`\eqref{SP-bilinear-DRCCP}`). -/
theorem spO1_drccp_prob_eq_inf {𝒜 : Set Ξ} {g : τ → Ξ → ℝ} {γ : τ → ℝ} {f : ι → Ξ → X → ℝ}
    {b : ι → ℝ} {h : ℕ} {x : X} (hmeas : ∀ i, MeasurableSet {a : Ξ | f i a x ≤ b i}) :
    sInf ((fun μ ↦ μ.real (groupSatisfactionEvent f b h x)) ''
        Optimization.momentAmbiguitySet 𝒜 g γ) =
      sInf ((fun p : (Fin (Fintype.card τ + 1) → Ξ) × (Fin (Fintype.card τ + 1) → ℝ) ↦
        ∑ r, p.2 r * groupSatisfactionIndicator f b h (p.1 r) x) ''
          spO1AsDroFeasible 𝒜 g γ) := by
  rw [show (fun μ : Measure Ξ ↦ μ.real (groupSatisfactionEvent f b h x)) =
      fun μ ↦ ∫ a, groupSatisfactionIndicator f b h a x ∂μ from
    funext fun μ ↦ (integral_groupSatisfactionIndicator hmeas).symm]
  exact spO1_drccp_eq_inf hmeas

/-- **Exact Oracle 1 row-feasibility characterization for DRCCP** (`\eqref{SP-bilinear-DRCCP}`). -/
theorem drccp_row_iff_spO1_ge {𝒜 : Set Ξ} {g : τ → Ξ → ℝ} {γ : τ → ℝ} {f : ι → Ξ → X → ℝ}
    {b : ι → ℝ} {h : ℕ} {ε : ℝ} {x : X} (hmeas : ∀ i, MeasurableSet {a : Ξ | f i a x ≤ b i}) :
    (∀ μ ∈ Optimization.momentAmbiguitySet 𝒜 g γ,
        1 - ε ≤ μ.real (groupSatisfactionEvent f b h x)) ↔
      ∀ p ∈ spO1AsDroFeasible 𝒜 g γ,
        1 - ε ≤ ∑ r, p.2 r * groupSatisfactionIndicator f b h (p.1 r) x := by
  constructor
  · rintro hrow ⟨a, w⟩ ⟨ha, hw, hmom⟩
    have hge := hrow _ ((Optimization.finiteProbMeasure_mem_momentAmbiguitySet_iff ha hw).mpr hmom)
    rw [← integral_groupSatisfactionIndicator hmeas,
      MeasureTheory.integral_finiteProbMeasure a hw.nonneg] at hge
    simpa [smul_eq_mul] using hge
  · intro hsp μ hμ
    have : IsProbabilityMeasure μ := (Optimization.mem_momentAmbiguitySet_iff.mp hμ).1
    have hneg_int : Integrable (fun a ↦ -groupSatisfactionIndicator f b h a x) μ :=
      (integrable_groupSatisfactionIndicator hmeas).neg
    obtain ⟨a, w, ha, hw, hmem, hle⟩ :=
      Optimization.exists_finiteSupport_momentAmbiguitySet_le hμ hneg_int
    have hge := hsp (a, w)
      ⟨ha, hw, (Optimization.finiteProbMeasure_mem_momentAmbiguitySet_iff ha hw).mp hmem⟩
    dsimp only at hge
    rw [integral_neg, integral_groupSatisfactionIndicator hmeas] at hle
    simp only [mul_neg, Finset.sum_neg_distrib] at hle; linarith
end SubproblemO1

section SubproblemO2
variable {Ξ τ κ : Type*} [Fintype τ]

/-- Dual feasibility predicate for `PMP-DRCCP` (`\eqref{Chance-PricingMasterProblem}`). -/
def pmpDrccpDualFeasible (a : κ → Ξ) (g : τ → Ξ → ℝ) (s : Ξ → ℝ) (α : ℝ) (β : τ → ℝ) : Prop :=
  (∀ t, 0 ≤ β t) ∧ ∀ k, α - ∑ t, β t * g t (a k) ≤ s (a k)

@[simp, grind =] lemma pmpDrccpDualFeasible_iff {a : κ → Ξ} {g : τ → Ξ → ℝ} {s : Ξ → ℝ}
    {α : ℝ} {β : τ → ℝ} :
    pmpDrccpDualFeasible a g s α β ↔
      (∀ t, 0 ≤ β t) ∧ ∀ k, α - ∑ t, β t * g t (a k) ≤ s (a k) := .rfl

/-- Dual objective of `PMP-DRCCP` (`\eqref{Chance-PricingMasterProblem}`): `α - ∑ t, β t * γ t`. -/
def pmpDrccpDualObj (α : ℝ) (β : τ → ℝ) (γ : τ → ℝ) : ℝ := α - ∑ t, β t * γ t

@[simp, grind =] lemma pmpDrccpDualObj_apply (α : ℝ) (β : τ → ℝ) (γ : τ → ℝ) :
    pmpDrccpDualObj α β γ = α - ∑ t, β t * γ t := rfl

/-- Pricing subproblem objective `PSP-DRCCP` (`\eqref{Chance-PricingSubProblem}`):
`α - (∑ t, β t * g t ξ) - s ξ`. -/
def pspDrccpReducedCost (g : τ → Ξ → ℝ) (s : Ξ → ℝ) (α : ℝ) (β : τ → ℝ) (ξ : Ξ) : ℝ :=
  α - (∑ t, β t * g t ξ) - s ξ

@[simp, grind =] lemma pspDrccpReducedCost_apply (g : τ → Ξ → ℝ) (s : Ξ → ℝ) (α : ℝ)
    (β : τ → ℝ) (ξ : Ξ) :
    pspDrccpReducedCost g s α β ξ = α - (∑ t, β t * g t ξ) - s ξ := rfl

/-- Weak LP duality for `PMP-DRCCP` (`\eqref{Chance-PricingMasterProblem}`). -/
theorem pmpDrccp_weak_duality [Fintype κ] {a : κ → Ξ} {g : τ → Ξ → ℝ} {γ : τ → ℝ} {s : Ξ → ℝ}
    {P : κ → ℝ} {α : ℝ} {β : τ → ℝ} (hP : pmpFeasible a g γ P)
    (hdual : pmpDrccpDualFeasible a g s α β) :
    pmpDrccpDualObj α β γ ≤ ∑ k, P k * s (a k) := by
  have h1 : ∑ k, P k * (α - ∑ t, β t * g t (a k)) ≤ ∑ k, P k * s (a k) :=
    Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hdual.2 k) (hP.1 k)
  have hexp : ∑ k, P k * (α - ∑ t, β t * g t (a k)) =
      (∑ k, P k) * α - ∑ t, β t * ∑ k, P k * g t (a k) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.mul_sum]
    congr 1; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  have hmom : ∑ t, β t * ∑ k, P k * g t (a k) ≤ ∑ t, β t * γ t :=
    Finset.sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_left (hP.2.2 t) (hdual.1 t)
  rw [hexp, hP.2.1, one_mul] at h1; rw [pmpDrccpDualObj_apply]; linarith

/-- **Finite LP strong duality for `PMP-DRCCP`** (`\eqref{Chance-PricingMasterProblem}`): deduced
from `Optimization.simplexLPOptVal_eq_simplexLPDualOptVal`. -/
theorem pmpDrccp_strong_duality [Fintype κ] {a : κ → Ξ} {g : τ → Ξ → ℝ} {γ : τ → ℝ} {s : Ξ → ℝ}
    (hfeas : ∃ P, pmpFeasible a g γ P) :
    sInf ((fun P ↦ ∑ k, P k * s (a k)) '' {P | pmpFeasible a g γ P}) =
      sSup ((fun p : ℝ × (τ → ℝ) ↦ pmpDrccpDualObj p.1 p.2 γ) ''
        {p | pmpDrccpDualFeasible a g s p.1 p.2}) := by
  let eK := Fintype.equivFin κ; let eT := Fintype.equivFin τ
  let c : Fin (Fintype.card κ) → ℝ := fun i ↦ -s (a (eK.symm i))
  let A : Fin (Fintype.card τ) → Fin (Fintype.card κ) → ℝ :=
    fun j i ↦ g (eT.symm j) (a (eK.symm i))
  let b : Fin (Fintype.card τ) → ℝ := fun j ↦ γ (eT.symm j)
  have hsumK : ∀ (P : κ → ℝ) (j : Fin (Fintype.card τ)),
      ∑ i, A j i * (P ∘ eK.symm) i = ∑ k, P k * g (eT.symm j) (a k) := fun P j ↦ by
    rw [← eK.symm.sum_comp fun k ↦ P k * g (eT.symm j) (a k)]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [A, mul_comm]
  have hne : (Optimization.simplexLPFeasible A b).Nonempty := by
    obtain ⟨P, hP⟩ := hfeas
    exact ⟨P ∘ eK.symm, ⟨fun i ↦ hP.1 _, by simpa using eK.symm.sum_comp P ▸ hP.2.1⟩,
      fun j ↦ (hsumK P j).symm ▸ hP.2.2 (eT.symm j)⟩
  have hstrong := Optimization.simplexLPOptVal_eq_simplexLPDualOptVal c A b hne
  have hprimal : (fun m ↦ ∑ i, m i * c i) '' Optimization.simplexLPFeasible A b =
      - ((fun P ↦ ∑ k, P k * s (a k)) '' {P | pmpFeasible a g γ P}) := by
    ext v; simp only [Set.mem_neg, Set.mem_image, Set.mem_ofPred_eq,
      Optimization.mem_simplexLPFeasible_iff, Optimization.mem_probSimplex_iff]
    constructor
    · rintro ⟨m, ⟨⟨hm_nn, hm_sum⟩, hmA⟩, rfl⟩
      refine ⟨m ∘ eK, ⟨fun k ↦ hm_nn _, by simpa using eK.sum_comp m ▸ hm_sum, fun t ↦ ?_⟩, ?_⟩
      · have hsum : ∑ k, m (eK k) * g t (a k) = ∑ i, A (eT t) i * m i := by
          rw [← eK.sum_comp fun i ↦ A (eT t) i * m i]
          exact Finset.sum_congr rfl fun k _ ↦ by simp [A, mul_comm]
        simpa [b, hsum] using hmA (eT t)
      · rw [← eK.sum_comp fun i ↦ m i * c i]; simp [c, mul_neg, Finset.sum_neg_distrib]
    · rintro ⟨P, hP, hv⟩
      refine ⟨P ∘ eK.symm, ⟨⟨fun i ↦ hP.1 _, by simpa using eK.symm.sum_comp P ▸ hP.2.1⟩,
        fun j ↦ (hsumK P j).symm ▸ hP.2.2 (eT.symm j)⟩, ?_⟩
      have hsum : ∑ i, (P ∘ eK.symm) i * c i = -∑ k, P k * s (a k) := by
        rw [← eK.symm.sum_comp fun k ↦ P k * s (a k)]; simp [c, mul_neg, Finset.sum_neg_distrib]
      linarith
  have hdual : (fun p : ℝ × (Fin (Fintype.card τ) → ℝ) ↦ p.1 + ∑ j, p.2 j * b j) ''
        Optimization.simplexLPDualFeasible c A =
      - ((fun p : ℝ × (τ → ℝ) ↦ pmpDrccpDualObj p.1 p.2 γ) ''
        {p | pmpDrccpDualFeasible a g s p.1 p.2}) := by
    ext v; simp only [Set.mem_neg, Set.mem_image, Set.mem_ofPred_eq,
      Optimization.mem_simplexLPDualFeasible_iff, pmpDrccpDualFeasible_iff, pmpDrccpDualObj_apply]
    constructor
    · rintro ⟨⟨η, lam⟩, ⟨hlam, hci⟩, rfl⟩
      refine ⟨(-η, lam ∘ eT), ⟨fun t ↦ hlam _, fun k ↦ ?_⟩, ?_⟩
      · have hk := hci (eK k)
        have hsum : ∑ j, lam j * A j (eK k) = ∑ t, lam (eT t) * g t (a k) := by
          rw [← eT.sum_comp fun j ↦ lam j * A j (eK k)]
          exact Finset.sum_congr rfl fun t _ ↦ by simp [A]
        simp only [c, Equiv.symm_apply_apply] at hk; rw [hsum] at hk
        dsimp only [Function.comp_apply]; linarith
      · have hsum : ∑ j, lam j * b j = ∑ t, lam (eT t) * γ t := by
          rw [← eT.sum_comp fun j ↦ lam j * b j]; exact Finset.sum_congr rfl fun t _ ↦ by simp [b]
        simp [hsum]; ring
    · rintro ⟨⟨α, β⟩, ⟨hβ, hα⟩, hv⟩
      refine ⟨(-α, β ∘ eT.symm), ⟨fun j ↦ hβ _, fun i ↦ ?_⟩, ?_⟩
      · have hi := hα (eK.symm i)
        have hsum : ∑ j, (β ∘ eT.symm) j * A j i = ∑ t, β t * g t (a (eK.symm i)) := by
          rw [← eT.symm.sum_comp fun t ↦ β t * g t (a (eK.symm i))]; rfl
        simp only [c, hsum]; linarith
      · have hsum : ∑ j, (β ∘ eT.symm) j * b j = ∑ t, β t * γ t := by
          rw [← eT.symm.sum_comp fun t ↦ β t * γ t]; rfl
        dsimp only; linarith
  rw [Optimization.simplexLPOptVal_def, Optimization.simplexLPDualOptVal_def,
    hprimal, hdual, Real.sInf_def, neg_neg] at hstrong
  rw [Real.sInf_def]; linarith

/-- **Primal–dual DRCCP Oracle 2 bounds** (lines 1957–1962): given a primal–dual optimal
`PMP-DRCCP` pair `(P, α, β)` with value `ω*` on `a : κ → Ξ` in `𝒜` and an upper bound `π` on
`PSP-DRCCP` over `𝒜`, the worst-case satisfaction probability `Ω_under*` satisfies
`ω* - π ≤ Ω_under* ≤ ω*` (and if `1 - ε ≤ ω*` and `π ≤ η`, then `1 - ε - η ≤ Ω_under*`). -/
theorem pmp_psp_drccp_bounds {X ι : Type*} [MeasurableSpace Ξ] [MeasurableSingletonClass Ξ]
    [Finite ι] [Fintype κ] {𝒜 : Set Ξ} {a : κ → Ξ} {g : τ → Ξ → ℝ} {γ : τ → ℝ}
    {f : ι → Ξ → X → ℝ} {b : ι → ℝ} {h : ℕ} {x : X} {P : κ → ℝ} {α : ℝ} {β : τ → ℝ} {π : ℝ}
    (ha : ∀ k, a k ∈ 𝒜) (hP : pmpFeasible a g γ P)
    (hdual : pmpDrccpDualFeasible a g (fun ξ ↦ groupSatisfactionIndicator f b h ξ x) α β)
    (hstrong : ∑ k, P k * groupSatisfactionIndicator f b h (a k) x = pmpDrccpDualObj α β γ)
    (hπ : ∀ ξ ∈ 𝒜, pspDrccpReducedCost g (fun ξ ↦ groupSatisfactionIndicator f b h ξ x) α β ξ ≤ π)
    (hmeas : ∀ i, MeasurableSet {ξ : Ξ | f i ξ x ≤ b i}) :
    let s := fun ξ ↦ groupSatisfactionIndicator f b h ξ x
    let Ω_under := sInf ((fun μ ↦ ∫ ξ, s ξ ∂μ) '' Optimization.momentAmbiguitySet 𝒜 g γ)
    let ω := ∑ k, P k * s (a k)
    BddBelow ((fun μ ↦ ∫ ξ, s ξ ∂μ) '' Optimization.momentAmbiguitySet 𝒜 g γ) ∧
      ω - π ≤ Ω_under ∧ Ω_under ≤ ω ∧
      ∀ ε η : ℝ, 1 - ε ≤ ω → π ≤ η → 1 - ε - η ≤ Ω_under := by
  intro s Ω_under ω
  have hμP := finiteProbMeasure_mem_momentAmbiguitySet_of_pmpFeasible ha hP
  have hlb : ∀ μ ∈ Optimization.momentAmbiguitySet 𝒜 g γ, ω - π ≤ ∫ ξ, s ξ ∂μ := fun μ hμ ↦ by
    obtain ⟨hprob, hsupp, hg_int, hg_le⟩ := Optimization.mem_momentAmbiguitySet_iff.mp hμ
    have : IsProbabilityMeasure μ := hprob
    have hsum_int : Integrable (fun ξ ↦ ∑ t, β t * g t ξ) μ :=
      integrable_finsetSum _ fun t _ ↦ (hg_int t).const_mul (β t)
    have hae : ∀ᵐ ξ ∂μ, (α - π) - ∑ t, β t * g t ξ ≤ s ξ := (ae_iff.mpr hsupp).mono fun ξ hξ ↦ by
      have hle := hπ ξ hξ; rw [pspDrccpReducedCost_apply] at hle; linarith
    have hmono : ∫ ξ, ((α - π) - ∑ t, β t * g t ξ) ∂μ ≤ ∫ ξ, s ξ ∂μ :=
      integral_mono_ae ((integrable_const (α - π)).sub hsum_int)
        (integrable_groupSatisfactionIndicator hmeas) hae
    have hlhs : ∫ ξ, ((α - π) - ∑ t, β t * g t ξ) ∂μ = (α - π) - ∑ t, β t * ∫ ξ, g t ξ ∂μ := by
      rw [integral_sub (integrable_const (α - π)) hsum_int, integral_const, smul_eq_mul,
        probReal_univ, one_mul, integral_finsetSum _ fun t _ ↦ (hg_int t).const_mul (β t)]
      simp_rw [integral_const_mul]
    have hmom : ∑ t, β t * ∫ ξ, g t ξ ∂μ ≤ ∑ t, β t * γ t :=
      Finset.sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_left (hg_le t) (hdual.1 t)
    rw [hlhs] at hmono; rw [pmpDrccpDualObj_apply] at hstrong; linarith
  have hbdd : BddBelow ((fun μ ↦ ∫ ξ, s ξ ∂μ) '' Optimization.momentAmbiguitySet 𝒜 g γ) :=
    ⟨ω - π, forall_mem_image.mpr hlb⟩
  have hge : ω - π ≤ Ω_under :=
    le_csInf ⟨_, ⟨MeasureTheory.finiteProbMeasure a P, hμP, rfl⟩⟩ (forall_mem_image.mpr hlb)
  have hle : Ω_under ≤ ω := by
    have hint_eq : ∫ ξ, s ξ ∂MeasureTheory.finiteProbMeasure a P = ω := by
      rw [MeasureTheory.integral_finiteProbMeasure a hP.1]; simp [ω, smul_eq_mul]
    exact hint_eq ▸ csInf_le hbdd ⟨MeasureTheory.finiteProbMeasure a P, hμP, rfl⟩
  exact ⟨hbdd, hge, hle, fun ε η hω hη ↦ by linarith⟩
end SubproblemO2

end DRCCPBiCS

end Papers.arxiv_2608_04123
