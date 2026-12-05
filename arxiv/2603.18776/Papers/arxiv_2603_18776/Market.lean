module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiguang Yu, Nicholas Brendle, Joel T.
   Johnson, David Starobinski, "Physics-grounded Mechanism Design for Spectrum Sharing between
   Passive and Active Users", arXiv:2603.18776, https://arxiv.org/abs/2603.18776v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.GameTheory.VickreyClarkeGroves
public import Papers.arxiv_2603_18776.SystemModel

/-!
# Spectrum Procurement Market and Physics-Driven Valuations (`arXiv:2603.18776v1`, Section IV-A–C)

Formalization of Section IV-A–C (*Agents and Allocation Space*, *Valuations and Costs*, and
*Social Welfare and Feasibility Assumption*, Eqs. (8)–(10) and Assumption 1) of Jiguang Yu,
Nicholas Brendle, Joel T. Johnson, and David Starobinski, *"Physics-grounded Mechanism Design
for Spectrum Sharing between Passive and Active Users"* (`arXiv:2603.18776v1`), proved under
standard Lean axioms.

## Main declarations

1. **Spectrum procurement market (`Papers.arxiv_2603_18776.SpectrumMarket`)**:
   - `SpectrumMarket`: bundles a multi-channel `RadiometerSystem`, positive utility scaling
     factor `valScale > 0`, non-negative product weights `productWeight k ≥ 0`, tile ownership
     partition `owner : Ω → I`, private seller type spaces `TypeSpace`, monotone normalized
     opportunity cost functions `sellerCost`, and Assumption 1 (`nonPivotalFeasible`).
   - `SpectrumMarket.TypeProfile`, `SpectrumMarket.sellerTiles`, `SpectrumMarket.localAlloc`,
     `SpectrumMarket.withoutSellerFeasible`, `SpectrumMarket.sellerCost_nonneg`,
     `SpectrumMarket.sellerTiles_pairwiseDisjoint`, `SpectrumMarket.biUnion_sellerTiles_eq_univ`,
     and `SpectrumMarket.localAlloc_empty_of_disjoint`.
2. **Physics-driven buyer valuation, seller costs, and social welfare**:
   - `SpectrumMarket.buyerValReal`, `SpectrumMarket.buyerVal`,
     `SpectrumMarket.buyerVal_of_feasible`, `SpectrumMarket.buyerVal_of_not_feasible`,
     `SpectrumMarket.buyerValReal_nonneg_of_feasible`, `SpectrumMarket.buyerValReal_mono`,
     `SpectrumMarket.buyerVal_mono`.
   - `SpectrumMarket.sellerVal`, `SpectrumMarket.socialWelfareReal`,
     `SpectrumMarket.socialWelfare`, `SpectrumMarket.socialWelfare_of_feasible`,
     `SpectrumMarket.socialWelfare_of_not_feasible`, `SpectrumMarket.socialWelfare_le_of_feasible`.

## Source correspondence

Corresponds to Section IV-A–C of
`techreport.tex` (`arXiv:2603.18776v1`):
- Section IV-A: `SpectrumMarket`, `SpectrumMarket.sellerTiles`, `SpectrumMarket.localAlloc`,
  `SpectrumMarket.sellerTiles_pairwiseDisjoint`, `SpectrumMarket.biUnion_sellerTiles_eq_univ`
- `\eqref{eq:buyer-val}`: `SpectrumMarket.buyerValReal`, `SpectrumMarket.buyerVal`,
  `SpectrumMarket.buyerVal_of_feasible`, `SpectrumMarket.buyerVal_of_not_feasible`
- `\eqref{eq:seller-val}`: `SpectrumMarket.sellerVal`, `SpectrumMarket.sellerCost_nonneg`
- `\eqref{eq:welfare}`: `SpectrumMarket.socialWelfareReal`, `SpectrumMarket.socialWelfare`,
  `SpectrumMarket.socialWelfare_of_feasible`, `SpectrumMarket.socialWelfare_of_not_feasible`
- Assumption 1: `SpectrumMarket.nonPivotalFeasible`, `SpectrumMarket.withoutSellerFeasible`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_18776

/-! ### 1. Spectrum Procurement Market -/

/-- Physics-grounded reverse spectrum procurement market with radiometer channels `J`, geophysical
products `K`, time–frequency tiles `Ω`, and active spectrum users (sellers) `I`. Each tile in `Ω`
is controlled by a single seller via `owner : Ω → I`. The buyer (EESS radiometer) values quiet
tile allocations according to weighted variance margins under `sys` scaled by `valScale > 0`,
while each seller `i` incurs a monotone, empty-normalized opportunity cost `sellerCost i θᵢ` on
its local quiet tiles `S ∩ Ω_i`. Non-pivotal feasibility (`nonPivotalFeasible`) ensures every
seller can be excluded without violating mission accuracy constraints. -/
@[ext]
structure SpectrumMarket (J K Ω I : Type*)
    [Fintype J] [DecidableEq J]
    [Fintype K] [DecidableEq K]
    [Fintype Ω] [DecidableEq Ω]
    [Fintype I] [DecidableEq I] where
  /-- Underlying multi-channel EESS radiometer and discretized tile system. -/
  sys : RadiometerSystem J K Ω
  /-- Positive utility scaling factor `λ_0` converting variance margins to monetary units. -/
  valScale : ℝ
  /-- Utility scaling factor `λ_0` is strictly positive. -/
  valScale_pos : 0 < valScale
  /-- Non-negative weight `w_k` for each geophysical product `k`. -/
  productWeight : K → ℝ
  /-- Product weights `w_k` are non-negative. -/
  productWeight_nonneg : ∀ k, 0 ≤ productWeight k
  /-- Partition map assigning each time–frequency tile `x` to its controlling seller `i`. -/
  owner : Ω → I
  /-- Private type space `Θ_i` for each active user (seller) `i`. -/
  TypeSpace : I → Type*
  /-- Opportunity cost function `C_i(S_i; θ_i)` for seller `i` quieting bundle `S_i`. -/
  sellerCost : ∀ i, TypeSpace i → Finset Ω → ℝ
  /-- Seller opportunity cost `C_i(·; θ_i)` is monotone non-decreasing in the tile set. -/
  sellerCost_mono : ∀ i θ, Monotone (sellerCost i θ)
  /-- Normalization: quieting the empty bundle incurs zero opportunity cost. -/
  sellerCost_empty : ∀ i θ, sellerCost i θ ∅ = 0
  /-- Non-pivotal feasibility: for every seller `i`, there exists a mission-feasible allocation
  using no tiles controlled by seller `i`. -/
  nonPivotalFeasible :
    ∀ i, (sys.feasibleAllocs.filter
      (fun S ↦ Disjoint S (Optimization.sellerItems owner i))).Nonempty

namespace SpectrumMarket

section MarketStructure

variable {J K Ω I : Type*}
  [Fintype J] [DecidableEq J]
  [Fintype K] [DecidableEq K]
  [Fintype Ω] [DecidableEq Ω]
  [Fintype I] [DecidableEq I]

/-- Profile of private seller types assigning one element of `M.TypeSpace i` to each `i : I`. -/
abbrev TypeProfile (M : SpectrumMarket J K Ω I) := ∀ i, M.TypeSpace i

/-- Definitional unfolding of `SpectrumMarket.TypeProfile`. -/
theorem typeProfile_def (M : SpectrumMarket J K Ω I) :
    M.TypeProfile = (∀ i, M.TypeSpace i) :=
  rfl

/-- Subset `Ω_i ⊆ Ω` of time–frequency tiles controlled by seller `i : I`. -/
abbrev sellerTiles (M : SpectrumMarket J K Ω I) (i : I) : Finset Ω :=
  Optimization.sellerItems M.owner i

/-- Definitional unfolding of `SpectrumMarket.sellerTiles`. -/
theorem sellerTiles_def (M : SpectrumMarket J K Ω I) (i : I) :
    M.sellerTiles i = Optimization.sellerItems M.owner i :=
  rfl

/-- Membership characterization of `SpectrumMarket.sellerTiles`. -/
@[grind =]
theorem mem_sellerTiles_iff (M : SpectrumMarket J K Ω I) {i : I} {x : Ω} :
    x ∈ M.sellerTiles i ↔ M.owner x = i :=
  Optimization.mem_sellerItems_iff

/-- Local contribution `S_i = S ∩ Ω_i` of seller `i` under global quiet-tile allocation `S`. -/
def localAlloc (M : SpectrumMarket J K Ω I) (S : Finset Ω) (i : I) : Finset Ω :=
  S ∩ M.sellerTiles i

/-- Definitional unfolding of `SpectrumMarket.localAlloc`. -/
theorem localAlloc_def (M : SpectrumMarket J K Ω I) (S : Finset Ω) (i : I) :
    M.localAlloc S i = S ∩ M.sellerTiles i :=
  rfl

/-- Membership characterization of `SpectrumMarket.localAlloc`. -/
@[simp, grind =]
theorem mem_localAlloc_iff (M : SpectrumMarket J K Ω I) {S : Finset Ω} {i : I} {x : Ω} :
    x ∈ M.localAlloc S i ↔ x ∈ S ∧ M.owner x = i := by
  rw [localAlloc_def, Finset.mem_inter, mem_sellerTiles_iff]

/-- Seller `i`'s local contribution under the empty allocation is empty. -/
@[simp, grind =]
theorem localAlloc_empty (M : SpectrumMarket J K Ω I) (i : I) :
    M.localAlloc ∅ i = ∅ := by
  simp [localAlloc_def]

/-- Seller `i`'s local contribution `M.localAlloc S i` is a subset of `S`. -/
theorem localAlloc_subset (M : SpectrumMarket J K Ω I) (S : Finset Ω) (i : I) :
    M.localAlloc S i ⊆ S :=
  Finset.inter_subset_left

/-- Seller `i`'s local contribution `M.localAlloc S i` is monotone in `S`. -/
theorem localAlloc_mono (M : SpectrumMarket J K Ω I) {S₁ S₂ : Finset Ω}
    (hS : S₁ ⊆ S₂) (i : I) :
    M.localAlloc S₁ i ⊆ M.localAlloc S₂ i :=
  Finset.inter_subset_inter_right hS

/-- Restricted feasible allocation set `mathcal{A}_{-i} = {S ∈ mathcal{A} | S ∩ Ω_i = ∅}`
excluding seller `i`. -/
noncomputable def withoutSellerFeasible (M : SpectrumMarket J K Ω I) (i : I) :
    Finset (Finset Ω) :=
  M.sys.feasibleAllocs.filter (fun S ↦ Disjoint S (M.sellerTiles i))

/-- Definitional unfolding of `SpectrumMarket.withoutSellerFeasible`. -/
theorem withoutSellerFeasible_def (M : SpectrumMarket J K Ω I) (i : I) :
    M.withoutSellerFeasible i =
      M.sys.feasibleAllocs.filter (fun S ↦ Disjoint S (M.sellerTiles i)) :=
  rfl

/-- Membership characterization of `SpectrumMarket.withoutSellerFeasible`. -/
@[simp, grind =]
theorem mem_withoutSellerFeasible_iff (M : SpectrumMarket J K Ω I) {i : I} {S : Finset Ω} :
    S ∈ M.withoutSellerFeasible i ↔
      S ∈ M.sys.feasibleAllocs ∧ Disjoint S (M.sellerTiles i) :=
  Finset.mem_filter

/-- Every allocation in `M.withoutSellerFeasible i` is mission-feasible. -/
theorem withoutSellerFeasible_subset (M : SpectrumMarket J K Ω I) (i : I) :
    M.withoutSellerFeasible i ⊆ M.sys.feasibleAllocs :=
  Finset.filter_subset _ _

/-- Under non-pivotal feasibility, `M.withoutSellerFeasible i` is non-empty for every `i`. -/
theorem withoutSellerFeasible_nonempty (M : SpectrumMarket J K Ω I) (i : I) :
    (M.withoutSellerFeasible i).Nonempty :=
  M.nonPivotalFeasible i

/-- Whenever at least one seller exists, the mission-feasible allocation set `M.sys.feasibleAllocs`
is non-empty. -/
theorem feasibleAllocs_nonempty [Nonempty I] (M : SpectrumMarket J K Ω I) :
    M.sys.feasibleAllocs.Nonempty := by
  obtain ⟨i⟩ := ‹Nonempty I›
  obtain ⟨S, hS⟩ := M.withoutSellerFeasible_nonempty i
  exact ⟨S, M.withoutSellerFeasible_subset i hS⟩

/-- Every seller's opportunity cost `M.sellerCost i θ S` is non-negative, by monotonicity and
empty-bundle normalization. -/
theorem sellerCost_nonneg (M : SpectrumMarket J K Ω I) (i : I)
    (θ : M.TypeSpace i) (S : Finset Ω) :
    0 ≤ M.sellerCost i θ S := by
  rw [← M.sellerCost_empty i θ]
  exact M.sellerCost_mono i θ (Finset.empty_subset S)

/-- Distinct sellers control pairwise disjoint subsets of tiles. -/
theorem disjoint_sellerTiles_of_ne (M : SpectrumMarket J K Ω I) {i₁ i₂ : I} (h : i₁ ≠ i₂) :
    Disjoint (M.sellerTiles i₁) (M.sellerTiles i₂) := by
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  rw [mem_sellerTiles_iff] at hx₁ hx₂
  exact h (hx₁.symm.trans hx₂)

/-- The tile subsets `M.sellerTiles i` are pairwise disjoint across `i ∈ Finset.univ`. -/
theorem sellerTiles_pairwiseDisjoint (M : SpectrumMarket J K Ω I) :
    ((Finset.univ : Finset I) : Set I).PairwiseDisjoint M.sellerTiles :=
  fun _ _ _ _ hij ↦ M.disjoint_sellerTiles_of_ne hij

/-- Pairwise disjointness of `M.sellerTiles` expressed via `Pairwise`. -/
theorem pairwise_disjoint_sellerTiles (M : SpectrumMarket J K Ω I) :
    Pairwise (fun i₁ i₂ ↦ Disjoint (M.sellerTiles i₁) (M.sellerTiles i₂)) :=
  fun _ _ hij ↦ M.disjoint_sellerTiles_of_ne hij

/-- The seller tile subsets `M.sellerTiles i` partition the entire tile grid `Finset.univ`. -/
theorem biUnion_sellerTiles_eq_univ (M : SpectrumMarket J K Ω I) :
    Finset.univ.biUnion M.sellerTiles = Finset.univ := by
  ext x
  simp

/-- If `S` is disjoint from seller `i`'s tiles, seller `i`'s local contribution `M.localAlloc S i`
is empty. -/
theorem localAlloc_empty_of_disjoint (M : SpectrumMarket J K Ω I)
    {S : Finset Ω} {i : I} (h : Disjoint S (M.sellerTiles i)) :
    M.localAlloc S i = ∅ :=
  Finset.disjoint_iff_inter_eq_empty.mp h

/-- If `S` is disjoint from seller `i`'s tiles, seller `i` incurs zero cost on
`M.localAlloc S i`. -/
@[simp, grind =]
theorem sellerCost_localAlloc_of_disjoint (M : SpectrumMarket J K Ω I)
    (i : I) (θ : M.TypeSpace i) {S : Finset Ω} (h : Disjoint S (M.sellerTiles i)) :
    M.sellerCost i θ (M.localAlloc S i) = 0 := by
  rw [M.localAlloc_empty_of_disjoint h, M.sellerCost_empty]

end MarketStructure

/-! ### 2. Buyer Valuation, Seller Costs, and Social Welfare -/

section ValuationsAndWelfare

variable {J K Ω I : Type*}
  [Fintype J] [DecidableEq J]
  [Fintype K] [DecidableEq K]
  [Fintype Ω] [DecidableEq Ω]
  [Fintype I] [DecidableEq I]

private lemma coe_sum_withBot {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, (f i : WithBot ℝ)) = ↑(∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ih, WithBot.coe_add]

/-- Real-valued physics-driven buyer valuation
`v_0(S) = λ_0 ∑_k w_k (ε_k^2 - Var[ŷ_k](S))` on mission-feasible allocations `S`. -/
noncomputable def buyerValReal (M : SpectrumMarket J K Ω I) (S : Finset Ω) : ℝ :=
  M.valScale * ∑ k : K, M.productWeight k * (M.sys.maxRmse k ^ 2 - M.sys.retrievalVar S k)

/-- Definitional unfolding of `SpectrumMarket.buyerValReal`. -/
theorem buyerValReal_def (M : SpectrumMarket J K Ω I) (S : Finset Ω) :
    M.buyerValReal S =
      M.valScale * ∑ k : K, M.productWeight k * (M.sys.maxRmse k ^ 2 - M.sys.retrievalVar S k) :=
  rfl

/-- Extended-real radiometer (buyer) valuation `v_0 : 2^Ω → ℝ ∪ {-∞}` taking `M.buyerValReal S`
on `M.sys.feasibleAllocs` and `⊥` (`-∞`) on infeasible allocations. -/
noncomputable def buyerVal (M : SpectrumMarket J K Ω I) (S : Finset Ω) : WithBot ℝ :=
  if S ∈ M.sys.feasibleAllocs then ↑(M.buyerValReal S) else ⊥

/-- Definitional unfolding of `SpectrumMarket.buyerVal`. -/
theorem buyerVal_def (M : SpectrumMarket J K Ω I) (S : Finset Ω) :
    M.buyerVal S = if S ∈ M.sys.feasibleAllocs then ↑(M.buyerValReal S) else ⊥ :=
  rfl

/-- On any mission-feasible allocation `S ∈ M.sys.feasibleAllocs`, `M.buyerVal S` coerces
`M.buyerValReal S`. -/
@[simp, grind =]
theorem buyerVal_of_feasible (M : SpectrumMarket J K Ω I) {S : Finset Ω}
    (hS : S ∈ M.sys.feasibleAllocs) :
    M.buyerVal S = ↑(M.buyerValReal S) := by
  rw [buyerVal_def, ite_eq_left_iff]
  intro hnot
  exact absurd hS hnot

/-- Outside `M.sys.feasibleAllocs`, `M.buyerVal S` equals `⊥` (`-∞`). -/
@[simp, grind =]
theorem buyerVal_of_not_feasible (M : SpectrumMarket J K Ω I) {S : Finset Ω}
    (hS : S ∉ M.sys.feasibleAllocs) :
    M.buyerVal S = ⊥ := by
  rw [buyerVal_def, ite_eq_right_iff]
  intro hmem
  exact absurd hmem hS

/-- For any mission-feasible allocation `S ∈ M.sys.feasibleAllocs`, the real buyer valuation
`M.buyerValReal S` is non-negative. -/
theorem buyerValReal_nonneg_of_feasible (M : SpectrumMarket J K Ω I) {S : Finset Ω}
    (hS : S ∈ M.sys.feasibleAllocs) :
    0 ≤ M.buyerValReal S := by
  rw [RadiometerSystem.mem_feasibleAllocs_iff, RadiometerSystem.isFeasibleAlloc_def] at hS
  rw [buyerValReal_def]
  refine mul_nonneg M.valScale_pos.le (Finset.sum_nonneg fun k _ ↦ ?_)
  exact mul_nonneg (M.productWeight_nonneg k) (sub_nonneg.mpr (hS k))

/-- Real buyer valuation `M.buyerValReal` is monotone non-decreasing in the quiet-tile set `S`. -/
theorem buyerValReal_mono (M : SpectrumMarket J K Ω I) : Monotone M.buyerValReal := by
  intro S₁ S₂ hS
  rw [buyerValReal_def, buyerValReal_def]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) M.valScale_pos.le
  refine mul_le_mul_of_nonneg_left ?_ (M.productWeight_nonneg k)
  exact sub_le_sub_left (M.sys.retrievalVar_anti hS k) (M.sys.maxRmse k ^ 2)

/-- Extended-real buyer valuation `M.buyerVal` is monotone non-decreasing in `S` on `WithBot ℝ`. -/
theorem buyerVal_mono (M : SpectrumMarket J K Ω I) : Monotone M.buyerVal := by
  intro S₁ S₂ hS
  by_cases h₁ : S₁ ∈ M.sys.feasibleAllocs
  · have h₂ : S₂ ∈ M.sys.feasibleAllocs := M.sys.feasibleAllocs_upper hS h₁
    rw [M.buyerVal_of_feasible h₁, M.buyerVal_of_feasible h₂, WithBot.coe_le_coe]
    exact M.buyerValReal_mono hS
  · rw [M.buyerVal_of_not_feasible h₁]
    exact bot_le

/-- Seller `i`'s valuation `v_i(S; θ_i) = - C_i(S ∩ Ω_i; θ_i)` for quiet-tile allocation `S`. -/
def sellerVal (M : SpectrumMarket J K Ω I) (i : I) (θᵢ : M.TypeSpace i)
    (S : Finset Ω) : ℝ :=
  - M.sellerCost i θᵢ (M.localAlloc S i)

/-- Definitional unfolding of `SpectrumMarket.sellerVal`. -/
theorem sellerVal_def (M : SpectrumMarket J K Ω I) (i : I) (θᵢ : M.TypeSpace i)
    (S : Finset Ω) :
    M.sellerVal i θᵢ S = - M.sellerCost i θᵢ (M.localAlloc S i) :=
  rfl

/-- Seller `i`'s valuation `M.sellerVal i θᵢ S` is always non-positive. -/
theorem sellerVal_nonpos (M : SpectrumMarket J K Ω I) (i : I) (θᵢ : M.TypeSpace i)
    (S : Finset Ω) :
    M.sellerVal i θᵢ S ≤ 0 := by
  rw [sellerVal_def, neg_nonpos]
  exact M.sellerCost_nonneg i θᵢ (M.localAlloc S i)

/-- Seller `i`'s valuation `M.sellerVal i θᵢ` is antitone in the quiet-tile set `S`. -/
theorem sellerVal_anti (M : SpectrumMarket J K Ω I) (i : I) (θᵢ : M.TypeSpace i) :
    Antitone (M.sellerVal i θᵢ) := by
  intro S₁ S₂ hS
  rw [sellerVal_def, sellerVal_def, neg_le_neg_iff]
  exact M.sellerCost_mono i θᵢ (M.localAlloc_mono hS i)

/-- When `S` is disjoint from seller `i`'s tiles, seller `i`'s valuation `M.sellerVal i θᵢ S`
vanishes. -/
@[simp, grind =]
theorem sellerVal_of_disjoint (M : SpectrumMarket J K Ω I) (i : I) (θᵢ : M.TypeSpace i)
    {S : Finset Ω} (h : Disjoint S (M.sellerTiles i)) :
    M.sellerVal i θᵢ S = 0 := by
  rw [sellerVal_def, M.sellerCost_localAlloc_of_disjoint i θᵢ h, neg_zero]

/-- Real-valued social welfare `W(S; θ) = v_0(S) - ∑_i C_i(S_i; θ_i)` on feasible allocations. -/
noncomputable def socialWelfareReal (M : SpectrumMarket J K Ω I)
    (θ : M.TypeProfile) (S : Finset Ω) : ℝ :=
  M.buyerValReal S - ∑ i : I, M.sellerCost i (θ i) (M.localAlloc S i)

/-- Definitional unfolding of `SpectrumMarket.socialWelfareReal`. -/
theorem socialWelfareReal_def (M : SpectrumMarket J K Ω I)
    (θ : M.TypeProfile) (S : Finset Ω) :
    M.socialWelfareReal θ S =
      M.buyerValReal S - ∑ i : I, M.sellerCost i (θ i) (M.localAlloc S i) :=
  rfl

/-- Real social welfare expressed as buyer valuation plus the sum of seller valuations. -/
theorem socialWelfareReal_eq_add_sellerVal (M : SpectrumMarket J K Ω I)
    (θ : M.TypeProfile) (S : Finset Ω) :
    M.socialWelfareReal θ S = M.buyerValReal S + ∑ i : I, M.sellerVal i (θ i) S := by
  rw [socialWelfareReal_def]
  simp only [sellerVal_def, Finset.sum_neg_distrib, sub_eq_add_neg]

/-- Extended-real social welfare `W(S; θ) = v_0(S) + ∑_i v_i(S; θ_i)` in `WithBot ℝ`, equal to
`⊥` (`-∞`) whenever `S ∉ M.sys.feasibleAllocs`. -/
noncomputable def socialWelfare (M : SpectrumMarket J K Ω I)
    (θ : M.TypeProfile) (S : Finset Ω) : WithBot ℝ :=
  M.buyerVal S + ∑ i : I, ↑(M.sellerVal i (θ i) S)

/-- Definitional unfolding of `SpectrumMarket.socialWelfare`. -/
theorem socialWelfare_def (M : SpectrumMarket J K Ω I)
    (θ : M.TypeProfile) (S : Finset Ω) :
    M.socialWelfare θ S = M.buyerVal S + ∑ i : I, ↑(M.sellerVal i (θ i) S) :=
  rfl

/-- On any mission-feasible allocation `S ∈ M.sys.feasibleAllocs`, `M.socialWelfare θ S` coerces
`M.socialWelfareReal θ S`. -/
@[simp, grind =]
theorem socialWelfare_of_feasible (M : SpectrumMarket J K Ω I)
    (θ : M.TypeProfile) {S : Finset Ω} (hS : S ∈ M.sys.feasibleAllocs) :
    M.socialWelfare θ S = ↑(M.socialWelfareReal θ S) := by
  rw [socialWelfare_def, M.buyerVal_of_feasible hS, coe_sum_withBot, ← WithBot.coe_add,
    ← M.socialWelfareReal_eq_add_sellerVal θ S]

/-- Outside `M.sys.feasibleAllocs`, `M.socialWelfare θ S` equals `⊥` (`-∞`). -/
@[simp, grind =]
theorem socialWelfare_of_not_feasible (M : SpectrumMarket J K Ω I)
    (θ : M.TypeProfile) {S : Finset Ω} (hS : S ∉ M.sys.feasibleAllocs) :
    M.socialWelfare θ S = ⊥ := by
  rw [socialWelfare_def, M.buyerVal_of_not_feasible hS, WithBot.bot_add]

/-- Order comparison of extended-real social welfare against a feasible allocation `S₂` reduces to
conditional comparison of `M.socialWelfareReal`. -/
theorem socialWelfare_le_of_feasible (M : SpectrumMarket J K Ω I)
    (θ : M.TypeProfile) {S₁ S₂ : Finset Ω} (h₂ : S₂ ∈ M.sys.feasibleAllocs) :
    M.socialWelfare θ S₁ ≤ M.socialWelfare θ S₂ ↔
      (S₁ ∈ M.sys.feasibleAllocs → M.socialWelfareReal θ S₁ ≤ M.socialWelfareReal θ S₂) := by
  rw [M.socialWelfare_of_feasible θ h₂]
  by_cases h₁ : S₁ ∈ M.sys.feasibleAllocs
  · rw [M.socialWelfare_of_feasible θ h₁, WithBot.coe_le_coe]
    exact ⟨fun h _ ↦ h, fun h ↦ h h₁⟩
  · rw [M.socialWelfare_of_not_feasible θ h₁]
    simp [h₁]

end ValuationsAndWelfare

end SpectrumMarket

end Papers.arxiv_2603_18776
