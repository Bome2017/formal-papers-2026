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

public import Papers.arxiv_2603_18776.Market
public import Papers.arxiv_2603_18776.Mechanism
public import Papers.arxiv_2603_18776.PostedPrice
public import Papers.arxiv_2603_18776.SubmodularUtility
public import Papers.arxiv_2603_18776.SystemModel

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Numerical Evaluation and AMSR-2 Interference-Trap Analysis (`arXiv:2603.18776v1`, Section VI)

Formalization of Section VI (*Numerical Evaluation*, Fixed-Band baseline comparison, marginal
market-clearing / trap-avoidance characterization, Interference-Trap cross-channel substitution
witness, and continuous shadow-price channel prioritization) of Jiguang Yu, Nicholas Brendle,
Joel T. Johnson, and David Starobinski, *"Physics-grounded Mechanism Design for Spectrum Sharing
between Passive and Active Users"* (`arXiv:2603.18776v1`), proved under standard Lean axioms.

## Main declarations

1. **Fixed-band baseline, flexible VCG dominance, and marginal market clearing**:
   - `RadiometerSystem.IsFixedBandFeasible`, `RadiometerSystem.isFixedBandFeasible_def`,
     `RadiometerSystem.isFixedBandFeasible_iff`, `RadiometerSystem.IsFixedBandFeasible.feasible`,
     `RadiometerSystem.IsFixedBandFeasible.mem_feasibleAllocs`,
     `RadiometerSystem.IsFixedBandFeasible.channel_eq`,
     `RadiometerSystem.effectiveBandwidth_of_channel_eq`: characterization of single-channel
     fixed-band feasible allocations.
   - `SpectrumMarket.fixedBand_socialWelfare_le_vcg`,
     `SpectrumMarket.fixedBand_socialWelfare_le_vcgAlloc`: proof that any VCG allocation rule
     weakly dominates every fixed-band feasible allocation across all spectrum markets.
   - `SpectrumMarket.socialWelfareReal_insert_sub`,
     `SpectrumMarket.socialWelfareReal_insert_lt_of_marginalBuyerVal_lt`,
     `SpectrumMarket.marginalSellerCost_le_marginalBuyerVal_of_vcg`: exact marginal social-welfare
     identity and necessary marginal clearing / trap-avoidance conditions for VCG procurement.
2. **AMSR-2 three-channel interference-trap cross-channel substitution witness**:
   - `Papers.arxiv_2603_18776.amsr2TrapTileCost`, `amsr2TrapTileCost_def`: per-tile opportunity
     cost field modeling the `$50` interference trap in Channel 0 (`23.8` GHz, time–frequency
     indices `65 ≤ t`) against `$1` background tiles across Channels 0, 1, and 2.
   - `Papers.arxiv_2603_18776.amsr2TrapMarket`, `amsr2TrapMarket_totalCost_eq`: four-seller
     AMSR-2 spectrum procurement market (`valScale = 100000`) satisfying monotonicity,
     empty-bundle normalization, and non-pivotal feasibility (`Var = 7 / 30 ≤ 1 / 4` without any
     single seller).
   - `Papers.arxiv_2603_18776.amsr2TrapFlexAlloc`, `amsr2TrapFlexAlloc_feasible`,
     `amsr2TrapFlexAlloc_cost_eq`, `amsr2TrapFlexAlloc_welfare_pos`: cross-channel flexible
     allocation procuring 65 low-cost tiles in Channel 0 and 80 low-cost tiles in Channel 1
     (`Var = 5839 / 23760 ≤ 1 / 4`, procurement cost `145`, strictly positive social welfare).
   - `Papers.arxiv_2603_18776.amsr2Trap_fixedBand_card_ge`,
     `Papers.arxiv_2603_18776.amsr2Trap_fixedBand_trapCard_ge`,
     `Papers.arxiv_2603_18776.amsr2Trap_fixedBand_cost_ge`,
     `Papers.arxiv_2603_18776.amsr2Trap_fixedBand_welfare_neg`,
     `Papers.arxiv_2603_18776.amsr2Trap_vcg_strictly_dominates_fixedBand`: proof that every
     Channel 0 fixed-band feasible allocation requires at least 89 Channel 0 tiles (hence at least
     24 trap tiles), incurs cost at least `1265` and strictly negative social welfare, and is
     strictly dominated by flexible VCG (`amsr2TrapMarket.vcgAlloc`).
3. **AMSR-2 continuous shadow-price channel prioritization**:
   - `Papers.arxiv_2603_18776.amsr2_shadowPrice_pos`,
     `Papers.arxiv_2603_18776.amsr2_shadowPrice_hierarchy`: strict shadow-price ordering
     `v_2(λ, b) < v_1(λ, b) < v_0(λ, b)` across `89.0` GHz, `36.5` GHz, and `23.8` GHz at equal
     channel bandwidths `0 < b` and positive dual weight `0 < λ_0`.

## Source correspondence

Corresponds to Section VI (`\label{sec:numerical}`, Figures `\ref{fig:sim_setup}`–
`\ref{fig:market_clearing}`, and Table I `\label{tab:efficiency_results}`) of
`techreport.tex` (`arXiv:2603.18776v1`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_18776

/-! ### 1. Fixed-Band Baseline vs. Flexible VCG Dominance -/

namespace RadiometerSystem

section FixedBand

variable {J K Ω : Type*}
  [Fintype J] [DecidableEq J]
  [Fintype K] [DecidableEq K]
  [Fintype Ω] [DecidableEq Ω]

/-- A quiet-tile allocation `S` is fixed-band feasible on channel `j₀` if it satisfies all
mission accuracy constraints (`sys.IsFeasibleAlloc S`) and every tile in `S` belongs to
channel `j₀`. -/
def IsFixedBandFeasible (sys : RadiometerSystem J K Ω) (j₀ : J) (S : Finset Ω) : Prop :=
  sys.IsFeasibleAlloc S ∧ ∀ x ∈ S, sys.tileChannel x = j₀

/-- Definitional unfolding of `RadiometerSystem.IsFixedBandFeasible`. -/
theorem isFixedBandFeasible_def (sys : RadiometerSystem J K Ω) (j₀ : J) (S : Finset Ω) :
    sys.IsFixedBandFeasible j₀ S =
      (sys.IsFeasibleAlloc S ∧ ∀ x ∈ S, sys.tileChannel x = j₀) :=
  rfl

/-- Logical characterization of `RadiometerSystem.IsFixedBandFeasible`. -/
@[simp, grind =]
theorem isFixedBandFeasible_iff (sys : RadiometerSystem J K Ω) (j₀ : J) (S : Finset Ω) :
    sys.IsFixedBandFeasible j₀ S ↔
      sys.IsFeasibleAlloc S ∧ ∀ x ∈ S, sys.tileChannel x = j₀ :=
  Iff.rfl

/-- Any fixed-band feasible allocation is mission-feasible. -/
theorem IsFixedBandFeasible.feasible {sys : RadiometerSystem J K Ω} {j₀ : J} {S : Finset Ω}
    (hfb : sys.IsFixedBandFeasible j₀ S) :
    sys.IsFeasibleAlloc S :=
  hfb.1

/-- Any fixed-band feasible allocation belongs to `sys.feasibleAllocs`. -/
theorem IsFixedBandFeasible.mem_feasibleAllocs {sys : RadiometerSystem J K Ω}
    {j₀ : J} {S : Finset Ω} (hfb : sys.IsFixedBandFeasible j₀ S) :
    S ∈ sys.feasibleAllocs :=
  (sys.mem_feasibleAllocs_iff S).mpr hfb.1

/-- Every tile in a fixed-band feasible allocation on channel `j₀` belongs to channel `j₀`. -/
theorem IsFixedBandFeasible.channel_eq {sys : RadiometerSystem J K Ω} {j₀ : J} {S : Finset Ω}
    (hfb : sys.IsFixedBandFeasible j₀ S) {x : Ω} (hx : x ∈ S) :
    sys.tileChannel x = j₀ :=
  hfb.2 x hx

/-- For any quiet-tile allocation `S` confined to channel `j₀`, every other channel `j ≠ j₀`
retains its baseline protected bandwidth `sys.baseBW j`. -/
theorem effectiveBandwidth_of_channel_eq (sys : RadiometerSystem J K Ω) {j₀ j : J}
    (hj : j ≠ j₀) {S : Finset Ω} (hS : ∀ x ∈ S, sys.tileChannel x = j₀) :
    sys.effectiveBandwidth S j = sys.baseBW j := by
  rw [effectiveBandwidth_def]
  have hfilt : S.filter (fun x ↦ sys.tileChannel x = j) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro x hx hxj
    exact hj (hxj.symm.trans (hS x hx))
  rw [hfilt, Finset.sum_empty, zero_div, add_zero]

end FixedBand

end RadiometerSystem

namespace SpectrumMarket

section FixedBandDominance

variable {J K Ω I : Type*}
  [Fintype J] [DecidableEq J]
  [Fintype K] [DecidableEq K]
  [Fintype Ω] [DecidableEq Ω]
  [Fintype I] [DecidableEq I]

/-- For any VCG allocation rule `alloc`, reported seller type profile `θ`, channel `j₀`, and
fixed-band feasible allocation `S_fb` on `j₀`, Flexible VCG achieves at least as much social
welfare as `S_fb`. -/
theorem fixedBand_socialWelfare_le_vcg (M : SpectrumMarket J K Ω I)
    {alloc : M.TypeProfile → Finset Ω} (halloc : M.IsVCGAllocRule alloc)
    (θ : M.TypeProfile) (j₀ : J) (S_fb : Finset Ω)
    (hfb : M.sys.IsFixedBandFeasible j₀ S_fb) :
    M.socialWelfareReal θ S_fb ≤ M.socialWelfareReal θ (alloc θ) :=
  M.vcg_allocative_efficiency halloc θ S_fb hfb.mem_feasibleAllocs

/-- Specialization of `fixedBand_socialWelfare_le_vcg` to the canonical VCG allocation rule
`M.vcgAlloc`. -/
theorem fixedBand_socialWelfare_le_vcgAlloc [Nonempty I] (M : SpectrumMarket J K Ω I)
    (θ : M.TypeProfile) (j₀ : J) (S_fb : Finset Ω)
    (hfb : M.sys.IsFixedBandFeasible j₀ S_fb) :
    M.socialWelfareReal θ S_fb ≤ M.socialWelfareReal θ (M.vcgAlloc θ) :=
  M.fixedBand_socialWelfare_le_vcg M.isVCGAllocRule_vcgAlloc θ j₀ S_fb hfb

private lemma localAlloc_insert_owner (M : SpectrumMarket J K Ω I) (S : Finset Ω) (x : Ω) :
    M.localAlloc (insert x S) (M.owner x) = insert x (M.localAlloc S (M.owner x)) := by
  ext y
  simp only [mem_localAlloc_iff, Finset.mem_insert]
  exact ⟨fun ⟨hy, hown⟩ ↦ hy.elim Or.inl fun hyS ↦ Or.inr ⟨hyS, hown⟩,
    fun h ↦ h.elim (fun hyx ↦ ⟨Or.inl hyx, hyx ▸ rfl⟩) fun ⟨hyS, hown⟩ ↦ ⟨Or.inr hyS, hown⟩⟩

private lemma localAlloc_insert_of_ne (M : SpectrumMarket J K Ω I) (S : Finset Ω)
    {x : Ω} {i : I} (hi : i ≠ M.owner x) :
    M.localAlloc (insert x S) i = M.localAlloc S i := by
  ext y
  simp only [mem_localAlloc_iff, Finset.mem_insert]
  exact ⟨fun ⟨hy, hown⟩ ↦
      ⟨hy.resolve_left fun hyx ↦ hi (hown.symm.trans (congrArg M.owner hyx)), hown⟩,
    fun ⟨hyS, hown⟩ ↦ ⟨Or.inr hyS, hown⟩⟩

/-- Adjoining a tile `x` to an allocation `S` changes social welfare by the buyer's marginal
scientific valuation of `x` minus the controlling seller's marginal opportunity cost of `x`. -/
theorem socialWelfareReal_insert_sub (M : SpectrumMarket J K Ω I)
    (θ : M.TypeProfile) (S : Finset Ω) (x : Ω) :
    M.socialWelfareReal θ (insert x S) - M.socialWelfareReal θ S =
      marginalReturn M.buyerValReal x S -
        marginalReturn (M.sellerCost (M.owner x) (θ (M.owner x))) x
          (M.localAlloc S (M.owner x)) := by
  rw [socialWelfareReal_def, socialWelfareReal_def, marginalReturn_def, marginalReturn_def]
  have hsum :
      (∑ i : I, M.sellerCost i (θ i) (M.localAlloc (insert x S) i)) -
        (∑ i : I, M.sellerCost i (θ i) (M.localAlloc S i)) =
      M.sellerCost (M.owner x) (θ (M.owner x)) (insert x (M.localAlloc S (M.owner x))) -
        M.sellerCost (M.owner x) (θ (M.owner x)) (M.localAlloc S (M.owner x)) := by
    rw [← Finset.sum_sub_distrib]
    have hite :
        (∑ i : I, (M.sellerCost i (θ i) (M.localAlloc (insert x S) i) -
            M.sellerCost i (θ i) (M.localAlloc S i))) =
          ∑ i : I, if i = M.owner x then
            M.sellerCost (M.owner x) (θ (M.owner x)) (insert x (M.localAlloc S (M.owner x))) -
              M.sellerCost (M.owner x) (θ (M.owner x)) (M.localAlloc S (M.owner x))
          else 0 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs with hi
      · subst hi
        rw [M.localAlloc_insert_owner S x]
      · rw [M.localAlloc_insert_of_ne S hi, sub_self]
    rw [hite, Finset.sum_ite_eq' Finset.univ (M.owner x)]
    simp
  linarith

/-- Adjoining a tile `x` strictly decreases social welfare whenever its controlling seller's
marginal opportunity cost strictly exceeds the buyer's marginal scientific valuation. -/
theorem socialWelfareReal_insert_lt_of_marginalBuyerVal_lt (M : SpectrumMarket J K Ω I)
    (θ : M.TypeProfile) (S : Finset Ω) (x : Ω)
    (hlt : marginalReturn M.buyerValReal x S <
      marginalReturn (M.sellerCost (M.owner x) (θ (M.owner x))) x
        (M.localAlloc S (M.owner x))) :
    M.socialWelfareReal θ (insert x S) < M.socialWelfareReal θ S := by
  linarith [M.socialWelfareReal_insert_sub θ S x]

/-- Marginal market-clearing condition for VCG procurement: for any VCG allocation rule `alloc`,
type profile `θ`, and procured tile `x ∈ alloc θ` whose removal `(alloc θ).erase x` remains
mission-feasible, the controlling seller's marginal opportunity cost of `x` on `(alloc θ).erase x`
is at most the buyer's marginal scientific valuation of `x`. -/
theorem marginalSellerCost_le_marginalBuyerVal_of_vcg (M : SpectrumMarket J K Ω I)
    {alloc : M.TypeProfile → Finset Ω} (halloc : M.IsVCGAllocRule alloc)
    (θ : M.TypeProfile) {x : Ω} (hx : x ∈ alloc θ)
    (hfeas : (alloc θ).erase x ∈ M.sys.feasibleAllocs) :
    marginalReturn (M.sellerCost (M.owner x) (θ (M.owner x))) x
        (M.localAlloc ((alloc θ).erase x) (M.owner x)) ≤
      marginalReturn M.buyerValReal x ((alloc θ).erase x) := by
  have heff : M.socialWelfareReal θ ((alloc θ).erase x) ≤ M.socialWelfareReal θ (alloc θ) :=
    M.vcg_allocative_efficiency halloc θ ((alloc θ).erase x) hfeas
  have hins : insert x ((alloc θ).erase x) = alloc θ := Finset.insert_erase hx
  have hdiff := M.socialWelfareReal_insert_sub θ ((alloc θ).erase x) x
  rw [hins] at hdiff
  linarith

end FixedBandDominance

end SpectrumMarket

/-! ### 2. AMSR-2 Three-Channel Interference-Trap Witness -/

section InterferenceTrapWitness

/-- Per-tile opportunity cost field for the AMSR-2 interference-trap scenario: tiles in Channel 0
(`23.8` GHz) with time–frequency index `65 ≤ x.2.val` incur an interference-trap cost of `$50`,
while all other tiles across Channels 0, 1, and 2 incur `$1`. -/
def amsr2TrapTileCost (x : Fin 3 × Fin 100) : ℝ :=
  if x.1 = 0 ∧ 65 ≤ x.2.val then 50 else 1

/-- Definitional unfolding of `amsr2TrapTileCost`. -/
theorem amsr2TrapTileCost_def (x : Fin 3 × Fin 100) :
    amsr2TrapTileCost x = if x.1 = 0 ∧ 65 ≤ x.2.val then 50 else 1 :=
  rfl

/-- Every tile's opportunity cost under `amsr2TrapTileCost` is non-negative. -/
theorem amsr2TrapTileCost_nonneg (x : Fin 3 × Fin 100) : 0 ≤ amsr2TrapTileCost x := by
  rw [amsr2TrapTileCost_def]
  split_ifs <;> norm_num

/-- Every interference-trap tile (`x.1 = 0 ∧ 65 ≤ x.2.val`) has cost `50`. -/
theorem amsr2TrapTileCost_of_trap {x : Fin 3 × Fin 100}
    (h1 : x.1 = 0) (h2 : 65 ≤ x.2.val) :
    amsr2TrapTileCost x = 50 := by
  rw [amsr2TrapTileCost_def, ite_eq_left_iff]
  intro hnot
  exact absurd ⟨h1, h2⟩ hnot

/-- Every non-trap tile (`¬ (x.1 = 0 ∧ 65 ≤ x.2.val)`) has cost `1`. -/
theorem amsr2TrapTileCost_of_low {x : Fin 3 × Fin 100}
    (h : ¬ (x.1 = 0 ∧ 65 ≤ x.2.val)) :
    amsr2TrapTileCost x = 1 := by
  rw [amsr2TrapTileCost_def, ite_eq_right_iff]
  intro htrap
  exact absurd htrap h

private def channelEmbed (j : Fin 3) : Fin 100 ↪ Fin 3 × Fin 100 :=
  ⟨fun t ↦ (j, t), fun _ _ h ↦ (Prod.mk.inj h).2⟩

@[simp]
private lemma channelEmbed_apply (j : Fin 3) (t : Fin 100) :
    channelEmbed j t = (j, t) :=
  rfl

private lemma amsr2System_tileSpectralVolume (x : Fin 3 × Fin 100) :
    amsr2System.tileSpectralVolume x = 3 := by
  rw [RadiometerSystem.tileSpectralVolume_def]
  change (1 : ℝ) * (1 / 20) * 60 = 3
  norm_num

private lemma amsr2System_effectiveBandwidth_eq_card (S : Finset (Fin 3 × Fin 100)) (j : Fin 3) :
    amsr2System.effectiveBandwidth S j =
      300 + 3 * ((S.filter (fun x ↦ x.1 = j)).card : ℝ) := by
  have htau : amsr2System.tau = 1 := rfl
  have hbase : amsr2System.baseBW j = 300 := rfl
  have hchan : ∀ x : Fin 3 × Fin 100, amsr2System.tileChannel x = x.1 := fun _ ↦ rfl
  rw [RadiometerSystem.effectiveBandwidth_def, hbase, htau]
  simp_rw [hchan, amsr2System_tileSpectralVolume]
  rw [Finset.sum_const, nsmul_eq_mul, div_one, mul_comm]

private lemma amsr2System_retrievalVar_formula (S : Finset (Fin 3 × Fin 100)) :
    amsr2System.retrievalVar S 0 =
      (81 / 400 : ℝ) * (500 / amsr2System.effectiveBandwidth S 0) +
        (16 / 400 : ℝ) * (500 / amsr2System.effectiveBandwidth S 1) +
        (1 / 400 : ℝ) * (500 / amsr2System.effectiveBandwidth S 2) := by
  have htau : amsr2System.tau = 1 := rfl
  have hnoise : ∀ j : Fin 3, amsr2System.noiseConst j = 500 := fun _ ↦ rfl
  have hrfi : ∀ j : Fin 3, amsr2System.rfiPenalty j = 0 := fun _ ↦ rfl
  have hsens : ∀ j : Fin 3, amsr2System.sensitivity 0 j = ![0.45, -0.20, 0.05] j :=
    fun _ ↦ rfl
  rw [RadiometerSystem.retrievalVar_def]
  simp_rw [RadiometerSystem.channelTotalVar_def, RadiometerSystem.thermalNoiseVar_def,
    hnoise, htau, hrfi, hsens]
  simp only [Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, mul_one, add_zero]
  ring

/-- Four-seller AMSR-2 spectrum procurement market for the interference-trap evaluation
(`valScale = 100000`). Each active user `i : Fin 4` controls 75 tiles per channel and incurs the
sum of `max 0 (c x)` over its owned quiet tiles `S ∩ Ω_i`. -/
noncomputable def amsr2TrapMarket :
    SpectrumMarket (Fin 3) (Fin 1) (Fin 3 × Fin 100) (Fin 4) where
  sys := amsr2System
  valScale := 100000
  valScale_pos := by norm_num
  productWeight := fun _ ↦ 1
  productWeight_nonneg := fun _ ↦ zero_le_one
  owner := fun x ↦ ⟨x.2.val % 4, Nat.mod_lt _ (by decide)⟩
  TypeSpace := fun _ ↦ (Fin 3 × Fin 100 → ℝ)
  sellerCost := fun i c S ↦
    ∑ x ∈ S ∩ Optimization.sellerItems
      (fun y : Fin 3 × Fin 100 ↦ ⟨y.2.val % 4, Nat.mod_lt _ (by decide)⟩) i, max 0 (c x)
  sellerCost_mono := fun _ c _ _ hS ↦
    Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.inter_subset_inter hS Finset.Subset.rfl) fun x _ _ ↦ le_max_left 0 (c x)
  sellerCost_empty := fun _ _ ↦ by rw [Finset.empty_inter, Finset.sum_empty]
  nonPivotalFeasible := amsr2Market.nonPivotalFeasible

/-- Seller opportunity-cost profile on `amsr2TrapMarket` assigning `amsr2TrapTileCost` to each
seller `i : Fin 4`. -/
def amsr2TrapCostProfile : amsr2TrapMarket.TypeProfile :=
  fun _ ↦ amsr2TrapTileCost

/-- For any non-negative per-tile cost schedule `c` and quiet-tile allocation `S`, total seller
opportunity cost across all four active users in `amsr2TrapMarket` equals `∑ x ∈ S, c x`. -/
theorem amsr2TrapMarket_totalCost_eq (c : Fin 3 × Fin 100 → ℝ)
    (hc : ∀ x, 0 ≤ c x) (S : Finset (Fin 3 × Fin 100)) :
    (∑ i : Fin 4,
      amsr2TrapMarket.sellerCost i c (amsr2TrapMarket.localAlloc S i)) =
      ∑ x ∈ S, c x := by
  have hterm : ∀ i : Fin 4,
      amsr2TrapMarket.sellerCost i c (amsr2TrapMarket.localAlloc S i) =
        ∑ x ∈ S ∩ amsr2TrapMarket.sellerTiles i, c x := by
    intro i
    change (∑ x ∈ (S ∩ amsr2TrapMarket.sellerTiles i) ∩ amsr2TrapMarket.sellerTiles i,
        max 0 (c x)) =
      ∑ x ∈ S ∩ amsr2TrapMarket.sellerTiles i, c x
    rw [Finset.inter_assoc, Finset.inter_self]
    exact Finset.sum_congr rfl fun x _ ↦ max_eq_right (hc x)
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i]
  have hdisj :
      ((Finset.univ : Finset (Fin 4)) : Set (Fin 4)).PairwiseDisjoint
        (fun i ↦ S ∩ amsr2TrapMarket.sellerTiles i) :=
    fun i₁ hi₁ i₂ hi₂ hij ↦
      (amsr2TrapMarket.sellerTiles_pairwiseDisjoint hi₁ hi₂ hij).mono
        Finset.inter_subset_right Finset.inter_subset_right
  rw [← Finset.sum_biUnion hdisj, ← Finset.inter_biUnion,
    amsr2TrapMarket.biUnion_sellerTiles_eq_univ, Finset.inter_univ]

/-- Cross-channel flexible quiet-tile allocation procuring the 65 low-cost background tiles in
Channel 0 (`x.1 = 0 ∧ x.2.val < 65`) and 80 low-cost tiles in Channel 1
(`x.1 = 1 ∧ x.2.val < 80`). -/
@[irreducible] def amsr2TrapFlexAlloc : Finset (Fin 3 × Fin 100) :=
  Finset.univ.filter (fun x ↦ (x.1 = 0 ∧ x.2.val < 65) ∨ (x.1 = 1 ∧ x.2.val < 80))

/-- Definitional unfolding of `amsr2TrapFlexAlloc`. -/
theorem amsr2TrapFlexAlloc_def :
    amsr2TrapFlexAlloc =
      Finset.univ.filter (fun x ↦ (x.1 = 0 ∧ x.2.val < 65) ∨ (x.1 = 1 ∧ x.2.val < 80)) := by
  unfold amsr2TrapFlexAlloc
  rfl

private lemma amsr2TrapFlexAlloc_filter_zero :
    amsr2TrapFlexAlloc.filter (fun x ↦ x.1 = 0) =
      ((Finset.univ : Finset (Fin 100)).filter (fun t ↦ t.val < 65)).map (channelEmbed 0) := by
  ext ⟨a, b⟩
  simp only [amsr2TrapFlexAlloc_def, Finset.mem_filter, Finset.mem_map, Finset.mem_univ,
    true_and, channelEmbed_apply]
  constructor
  · rintro ⟨⟨rfl, hb⟩ | ⟨rfl, _⟩, ha⟩
    · exact ⟨b, hb, rfl⟩
    · exact absurd ha (by decide)
  · rintro ⟨t, ht, hy⟩
    rcases Prod.mk.inj hy with ⟨rfl, rfl⟩
    exact ⟨Or.inl ⟨rfl, ht⟩, rfl⟩

private lemma amsr2TrapFlexAlloc_filter_one :
    amsr2TrapFlexAlloc.filter (fun x ↦ x.1 = 1) =
      ((Finset.univ : Finset (Fin 100)).filter (fun t ↦ t.val < 80)).map (channelEmbed 1) := by
  ext ⟨a, b⟩
  simp only [amsr2TrapFlexAlloc_def, Finset.mem_filter, Finset.mem_map, Finset.mem_univ,
    true_and, channelEmbed_apply]
  constructor
  · rintro ⟨⟨rfl, _⟩ | ⟨rfl, hb⟩, ha⟩
    · exact absurd ha (by decide)
    · exact ⟨b, hb, rfl⟩
  · rintro ⟨t, ht, hy⟩
    rcases Prod.mk.inj hy with ⟨rfl, rfl⟩
    exact ⟨Or.inr ⟨rfl, ht⟩, rfl⟩

private lemma amsr2TrapFlexAlloc_filter_two :
    amsr2TrapFlexAlloc.filter (fun x ↦ x.1 = 2) = ∅ := by
  rw [Finset.filter_eq_empty_iff]
  intro x hx hx2
  rw [amsr2TrapFlexAlloc_def, Finset.mem_filter] at hx
  rcases hx.2 with ⟨h0, _⟩ | ⟨h1, _⟩
  · exact absurd (h0.symm.trans hx2) (by decide)
  · exact absurd (h1.symm.trans hx2) (by decide)

private lemma amsr2TrapFlexAlloc_retrievalVar_eq :
    amsr2System.retrievalVar amsr2TrapFlexAlloc 0 = 5839 / 23760 := by
  have hcard0 :
      ((Finset.univ : Finset (Fin 100)).filter (fun t ↦ t.val < 65)).card = 65 := by
    decide
  have hcard1 :
      ((Finset.univ : Finset (Fin 100)).filter (fun t ↦ t.val < 80)).card = 80 := by
    decide
  have hbw0 : amsr2System.effectiveBandwidth amsr2TrapFlexAlloc 0 = 495 := by
    rw [amsr2System_effectiveBandwidth_eq_card, amsr2TrapFlexAlloc_filter_zero,
      Finset.card_map, hcard0]
    norm_num
  have hbw1 : amsr2System.effectiveBandwidth amsr2TrapFlexAlloc 1 = 540 := by
    rw [amsr2System_effectiveBandwidth_eq_card, amsr2TrapFlexAlloc_filter_one,
      Finset.card_map, hcard1]
    norm_num
  have hbw2 : amsr2System.effectiveBandwidth amsr2TrapFlexAlloc 2 = 300 := by
    rw [amsr2System_effectiveBandwidth_eq_card, amsr2TrapFlexAlloc_filter_two,
      Finset.card_empty]
    norm_num
  rw [amsr2System_retrievalVar_formula, hbw0, hbw1, hbw2]
  norm_num

/-- Under `amsr2System`, `amsr2TrapFlexAlloc` satisfies the IWV mission accuracy constraint
(`Var = 5839 / 23760 ≤ 1 / 4`). -/
theorem amsr2TrapFlexAlloc_feasible :
    amsr2System.IsFeasibleAlloc amsr2TrapFlexAlloc := by
  rw [RadiometerSystem.isFeasibleAlloc_def, Fin.forall_fin_one]
  have hrmse : amsr2System.maxRmse 0 = 0.5 := rfl
  rw [amsr2TrapFlexAlloc_retrievalVar_eq, hrmse]
  norm_num

/-- Under `amsr2TrapTileCost`, the total procurement cost of `amsr2TrapFlexAlloc` is `145`
(`65` Channel 0 background tiles plus `80` Channel 1 tiles at `$1` each). -/
theorem amsr2TrapFlexAlloc_cost_eq :
    ∑ x ∈ amsr2TrapFlexAlloc, amsr2TrapTileCost x = 145 := by
  have hcost : ∀ x ∈ amsr2TrapFlexAlloc, amsr2TrapTileCost x = 1 := by
    intro x hx
    rw [amsr2TrapFlexAlloc_def, Finset.mem_filter] at hx
    refine amsr2TrapTileCost_of_low ?_
    rintro ⟨h0, h65⟩
    rcases hx.2 with ⟨_, hlt⟩ | ⟨h1, _⟩
    · omega
    · exact absurd (h1.symm.trans h0) (by decide)
  have hsplit :
      amsr2TrapFlexAlloc =
        amsr2TrapFlexAlloc.filter (fun x ↦ x.1 = 0) ∪
          amsr2TrapFlexAlloc.filter (fun x ↦ x.1 = 1) := by
    ext x
    simp only [amsr2TrapFlexAlloc_def, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and]
    tauto
  have hdisj :
      Disjoint (amsr2TrapFlexAlloc.filter (fun x ↦ x.1 = 0))
        (amsr2TrapFlexAlloc.filter (fun x ↦ x.1 = 1)) := by
    rw [Finset.disjoint_left]
    intro x hx0 hx1
    rw [Finset.mem_filter] at hx0 hx1
    exact absurd (hx0.2.symm.trans hx1.2) (by decide)
  have hcard0 :
      ((Finset.univ : Finset (Fin 100)).filter (fun t ↦ t.val < 65)).card = 65 := by
    decide
  have hcard1 :
      ((Finset.univ : Finset (Fin 100)).filter (fun t ↦ t.val < 80)).card = 80 := by
    decide
  have hcard : amsr2TrapFlexAlloc.card = 145 := by
    rw [hsplit, Finset.card_union_of_disjoint hdisj, amsr2TrapFlexAlloc_filter_zero,
      amsr2TrapFlexAlloc_filter_one, Finset.card_map, Finset.card_map, hcard0, hcard1]
  rw [Finset.sum_congr rfl hcost, Finset.sum_const, nsmul_eq_mul, mul_one, hcard]
  norm_num

/-- Under `amsr2TrapMarket` and `amsr2TrapCostProfile`, the cross-channel flexible allocation
`amsr2TrapFlexAlloc` achieves strictly positive social welfare. -/
theorem amsr2TrapFlexAlloc_welfare_pos :
    0 < amsr2TrapMarket.socialWelfareReal amsr2TrapCostProfile amsr2TrapFlexAlloc := by
  have hrmse : amsr2System.maxRmse 0 = 0.5 := rfl
  have hbuyer :
      amsr2TrapMarket.buyerValReal amsr2TrapFlexAlloc = 100000 * (0.25 - 5839 / 23760) := by
    rw [SpectrumMarket.buyerValReal_def]
    change (100000 : ℝ) * ∑ k : Fin 1, (1 : ℝ) *
      (amsr2System.maxRmse k ^ 2 - amsr2System.retrievalVar amsr2TrapFlexAlloc k) = _
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
      one_mul, hrmse, amsr2TrapFlexAlloc_retrievalVar_eq]
    norm_num
  have hseller :
      (∑ i : Fin 4,
        amsr2TrapMarket.sellerCost i (amsr2TrapCostProfile i)
          (amsr2TrapMarket.localAlloc amsr2TrapFlexAlloc i)) = 145 := by
    change (∑ i : Fin 4,
        amsr2TrapMarket.sellerCost i amsr2TrapTileCost
          (amsr2TrapMarket.localAlloc amsr2TrapFlexAlloc i)) = 145
    rw [amsr2TrapMarket_totalCost_eq amsr2TrapTileCost amsr2TrapTileCost_nonneg,
      amsr2TrapFlexAlloc_cost_eq]
  rw [SpectrumMarket.socialWelfareReal_def, hbuyer, hseller]
  norm_num

/-- Every Channel 0 fixed-band feasible allocation (`amsr2System.IsFixedBandFeasible 0 S_fb`)
must procure at least `89` Channel 0 tiles. -/
theorem amsr2Trap_fixedBand_card_ge {S_fb : Finset (Fin 3 × Fin 100)}
    (hfb : amsr2System.IsFixedBandFeasible 0 S_fb) :
    89 ≤ S_fb.card := by
  have hchan0 : ∀ x ∈ S_fb, x.1 = 0 := fun x hx ↦ hfb.channel_eq hx
  have hfilt0 : S_fb.filter (fun x ↦ x.1 = 0) = S_fb :=
    Finset.filter_true_of_mem hchan0
  have hbw0 : amsr2System.effectiveBandwidth S_fb 0 = 300 + 3 * (S_fb.card : ℝ) := by
    rw [amsr2System_effectiveBandwidth_eq_card, hfilt0]
  have hbw1 : amsr2System.effectiveBandwidth S_fb 1 = 300 :=
    amsr2System.effectiveBandwidth_of_channel_eq (by decide) hfb.2
  have hbw2 : amsr2System.effectiveBandwidth S_fb 2 = 300 :=
    amsr2System.effectiveBandwidth_of_channel_eq (by decide) hfb.2
  have hvar : amsr2System.retrievalVar S_fb 0 ≤ (0.5 : ℝ) ^ 2 := hfb.feasible 0
  rw [amsr2System_retrievalVar_formula, hbw0, hbw1, hbw2] at hvar
  have h300 : (300 : ℝ) + 3 * (S_fb.card : ℝ) ≠ 0 := by positivity
  have hfrac : 135 / (4 * (100 + (S_fb.card : ℝ))) ≤ 43 / 240 := by
    have hrew :
        (81 / 400 : ℝ) * (500 / (300 + 3 * (S_fb.card : ℝ))) +
          (16 / 400 : ℝ) * (500 / 300) +
          (1 / 400 : ℝ) * (500 / 300) =
        135 / (4 * (100 + (S_fb.card : ℝ))) + 17 / 240 := by
      field_simp
      ring
    linarith
  have hmul : 135 * 240 ≤ 43 * (4 * (100 + (S_fb.card : ℝ))) := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)] at hfrac
    linarith
  have hnat_real : (3800 : ℝ) ≤ 43 * (S_fb.card : ℝ) := by linarith
  have hnat : 3800 ≤ 43 * S_fb.card := by exact_mod_cast hnat_real
  omega

/-- Every Channel 0 fixed-band feasible allocation (`amsr2System.IsFixedBandFeasible 0 S_fb`)
must procure at least `24` interference-trap tiles (`65 ≤ x.2.val`). -/
theorem amsr2Trap_fixedBand_trapCard_ge {S_fb : Finset (Fin 3 × Fin 100)}
    (hfb : amsr2System.IsFixedBandFeasible 0 S_fb) :
    24 ≤ (S_fb.filter (fun x ↦ 65 ≤ x.2.val)).card := by
  have hcard : 89 ≤ S_fb.card := amsr2Trap_fixedBand_card_ge hfb
  have hpart :
      (S_fb.filter (fun x ↦ 65 ≤ x.2.val)).card +
        (S_fb.filter (fun x ↦ ¬ 65 ≤ x.2.val)).card = S_fb.card :=
    Finset.card_filter_add_card_filter_not (s := S_fb) (fun x ↦ 65 ≤ x.2.val)
  have hlow_sub :
      S_fb.filter (fun x ↦ ¬ 65 ≤ x.2.val) ⊆
        ((Finset.univ : Finset (Fin 100)).filter (fun t ↦ t.val < 65)).map (channelEmbed 0) := by
    intro ⟨a, b⟩ hx
    rw [Finset.mem_filter] at hx
    obtain rfl : a = 0 := hfb.channel_eq hx.1
    rw [Finset.mem_map]
    exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, Nat.lt_of_not_le hx.2⟩, rfl⟩
  have h65 :
      ((Finset.univ : Finset (Fin 100)).filter (fun t ↦ t.val < 65)).card = 65 := by
    decide
  have hlow_le : (S_fb.filter (fun x ↦ ¬ 65 ≤ x.2.val)).card ≤ 65 := by
    calc
      (S_fb.filter (fun x ↦ ¬ 65 ≤ x.2.val)).card
        ≤ (((Finset.univ : Finset (Fin 100)).filter
            (fun t ↦ t.val < 65)).map (channelEmbed 0)).card :=
          Finset.card_le_card hlow_sub
      _ = 65 := by rw [Finset.card_map, h65]
  omega

/-- Every Channel 0 fixed-band feasible allocation (`amsr2System.IsFixedBandFeasible 0 S_fb`)
incurs total opportunity cost at least `1265` under `amsr2TrapTileCost`. -/
theorem amsr2Trap_fixedBand_cost_ge {S_fb : Finset (Fin 3 × Fin 100)}
    (hfb : amsr2System.IsFixedBandFeasible 0 S_fb) :
    1265 ≤ ∑ x ∈ S_fb, amsr2TrapTileCost x := by
  have hcard : 89 ≤ S_fb.card := amsr2Trap_fixedBand_card_ge hfb
  have htrap : 24 ≤ (S_fb.filter (fun x ↦ 65 ≤ x.2.val)).card :=
    amsr2Trap_fixedBand_trapCard_ge hfb
  have hpart :
      (S_fb.filter (fun x ↦ 65 ≤ x.2.val)).card +
        (S_fb.filter (fun x ↦ ¬ 65 ≤ x.2.val)).card = S_fb.card :=
    Finset.card_filter_add_card_filter_not (s := S_fb) (fun x ↦ 65 ≤ x.2.val)
  have hsum_trap :
      ∑ x ∈ S_fb.filter (fun x ↦ 65 ≤ x.2.val), amsr2TrapTileCost x =
        ((S_fb.filter (fun x ↦ 65 ≤ x.2.val)).card : ℝ) * 50 := by
    have h50 : ∀ x ∈ S_fb.filter (fun x ↦ 65 ≤ x.2.val), amsr2TrapTileCost x = 50 := by
      intro x hx
      rw [Finset.mem_filter] at hx
      exact amsr2TrapTileCost_of_trap (hfb.channel_eq hx.1) hx.2
    rw [Finset.sum_congr rfl h50, Finset.sum_const, nsmul_eq_mul]
  have hsum_low :
      ∑ x ∈ S_fb.filter (fun x ↦ ¬ 65 ≤ x.2.val), amsr2TrapTileCost x =
        ((S_fb.filter (fun x ↦ ¬ 65 ≤ x.2.val)).card : ℝ) * 1 := by
    have h1 : ∀ x ∈ S_fb.filter (fun x ↦ ¬ 65 ≤ x.2.val), amsr2TrapTileCost x = 1 := by
      intro x hx
      rw [Finset.mem_filter] at hx
      exact amsr2TrapTileCost_of_low (fun ⟨_, h65⟩ ↦ hx.2 h65)
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
  rw [← Finset.sum_filter_add_sum_filter_not S_fb (fun x ↦ 65 ≤ x.2.val) amsr2TrapTileCost,
    hsum_trap, hsum_low]
  have hcard_real : (89 : ℝ) ≤ (S_fb.card : ℝ) := by exact_mod_cast hcard
  have htrap_real : (24 : ℝ) ≤ ((S_fb.filter (fun x ↦ 65 ≤ x.2.val)).card : ℝ) := by
    exact_mod_cast htrap
  have hpart_real :
      ((S_fb.filter (fun x ↦ 65 ≤ x.2.val)).card : ℝ) +
        ((S_fb.filter (fun x ↦ ¬ 65 ≤ x.2.val)).card : ℝ) = (S_fb.card : ℝ) := by
    exact_mod_cast hpart
  linarith

/-- Every Channel 0 fixed-band feasible allocation (`amsr2System.IsFixedBandFeasible 0 S_fb`)
yields strictly negative social welfare in `amsr2TrapMarket` under `amsr2TrapCostProfile`. -/
theorem amsr2Trap_fixedBand_welfare_neg {S_fb : Finset (Fin 3 × Fin 100)}
    (hfb : amsr2System.IsFixedBandFeasible 0 S_fb) :
    amsr2TrapMarket.socialWelfareReal amsr2TrapCostProfile S_fb < 0 := by
  let ch0All : Finset (Fin 3 × Fin 100) := Finset.univ.map (channelEmbed 0)
  have hsub : S_fb ⊆ ch0All := by
    intro ⟨a, b⟩ hx
    obtain rfl : a = 0 := hfb.channel_eq hx
    exact Finset.mem_map.mpr ⟨b, Finset.mem_univ b, rfl⟩
  have hfilt0 : ch0All.filter (fun x ↦ x.1 = 0) = ch0All := by
    rw [Finset.filter_true_of_mem]
    intro x hx
    rcases Finset.mem_map.mp hx with ⟨t, _, rfl⟩
    rfl
  have hfilt1 : ch0All.filter (fun x ↦ x.1 = 1) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro x hx hx1
    rcases Finset.mem_map.mp hx with ⟨t, _, rfl⟩
    simp only [channelEmbed_apply] at hx1
    exact absurd hx1 (by decide)
  have hfilt2 : ch0All.filter (fun x ↦ x.1 = 2) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro x hx hx2
    rcases Finset.mem_map.mp hx with ⟨t, _, rfl⟩
    simp only [channelEmbed_apply] at hx2
    exact absurd hx2 (by decide)
  have hbw0 : amsr2System.effectiveBandwidth ch0All 0 = 600 := by
    rw [amsr2System_effectiveBandwidth_eq_card, hfilt0, Finset.card_map, Finset.card_fin]
    norm_num
  have hbw1 : amsr2System.effectiveBandwidth ch0All 1 = 300 := by
    rw [amsr2System_effectiveBandwidth_eq_card, hfilt1, Finset.card_empty]
    norm_num
  have hbw2 : amsr2System.effectiveBandwidth ch0All 2 = 300 := by
    rw [amsr2System_effectiveBandwidth_eq_card, hfilt2, Finset.card_empty]
    norm_num
  have hvar_ch0 : amsr2System.retrievalVar ch0All 0 = 23 / 96 := by
    rw [amsr2System_retrievalVar_formula, hbw0, hbw1, hbw2]
    norm_num
  have hrmse : amsr2System.maxRmse 0 = 0.5 := rfl
  have hbuyer_ch0 : amsr2TrapMarket.buyerValReal ch0All = 3125 / 3 := by
    rw [SpectrumMarket.buyerValReal_def]
    change (100000 : ℝ) * ∑ k : Fin 1, (1 : ℝ) *
      (amsr2System.maxRmse k ^ 2 - amsr2System.retrievalVar ch0All k) = _
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
      one_mul, hrmse, hvar_ch0]
    norm_num
  have hbuyer_le : amsr2TrapMarket.buyerValReal S_fb ≤ 3125 / 3 :=
    (amsr2TrapMarket.buyerValReal_mono hsub).trans_eq hbuyer_ch0
  have hseller_ge :
      1265 ≤ ∑ i : Fin 4,
        amsr2TrapMarket.sellerCost i (amsr2TrapCostProfile i)
          (amsr2TrapMarket.localAlloc S_fb i) := by
    change 1265 ≤ ∑ i : Fin 4,
      amsr2TrapMarket.sellerCost i amsr2TrapTileCost (amsr2TrapMarket.localAlloc S_fb i)
    rw [amsr2TrapMarket_totalCost_eq amsr2TrapTileCost amsr2TrapTileCost_nonneg]
    exact amsr2Trap_fixedBand_cost_ge hfb
  rw [SpectrumMarket.socialWelfareReal_def]
  linarith

/-- Under `amsr2TrapMarket` and `amsr2TrapCostProfile`, the canonical VCG mechanism achieves
strictly positive social welfare and strictly greater social welfare than every Channel 0 fixed-band
feasible allocation `S_fb`. -/
theorem amsr2Trap_vcg_strictly_dominates_fixedBand :
    0 < amsr2TrapMarket.socialWelfareReal amsr2TrapCostProfile
      (amsr2TrapMarket.vcgAlloc amsr2TrapCostProfile) ∧
    ∀ S_fb : Finset (Fin 3 × Fin 100), amsr2System.IsFixedBandFeasible 0 S_fb →
      amsr2TrapMarket.socialWelfareReal amsr2TrapCostProfile S_fb <
        amsr2TrapMarket.socialWelfareReal amsr2TrapCostProfile
          (amsr2TrapMarket.vcgAlloc amsr2TrapCostProfile) := by
  have hflex_mem : amsr2TrapFlexAlloc ∈ amsr2System.feasibleAllocs :=
    (amsr2System.mem_feasibleAllocs_iff amsr2TrapFlexAlloc).mpr amsr2TrapFlexAlloc_feasible
  have hvcg_ge :
      amsr2TrapMarket.socialWelfareReal amsr2TrapCostProfile amsr2TrapFlexAlloc ≤
        amsr2TrapMarket.socialWelfareReal amsr2TrapCostProfile
          (amsr2TrapMarket.vcgAlloc amsr2TrapCostProfile) :=
    amsr2TrapMarket.vcgAlloc_allocative_efficiency
      amsr2TrapCostProfile amsr2TrapFlexAlloc hflex_mem
  have hvcg_pos :
      0 < amsr2TrapMarket.socialWelfareReal amsr2TrapCostProfile
        (amsr2TrapMarket.vcgAlloc amsr2TrapCostProfile) :=
    lt_of_lt_of_le amsr2TrapFlexAlloc_welfare_pos hvcg_ge
  refine ⟨hvcg_pos, fun S_fb hfb ↦ ?_⟩
  exact (amsr2Trap_fixedBand_welfare_neg hfb).trans hvcg_pos

end InterferenceTrapWitness

/-! ### 3. AMSR-2 Continuous Shadow-Price Channel Prioritization -/

section ShadowPriceHierarchy

private lemma amsr2_shadowPrice_eq (lam : Fin 1 → ℝ) (b : ℝ) :
    amsr2System.shadowPrice lam 0 b = lam 0 * (405 / 4) / b ^ 2 ∧
    amsr2System.shadowPrice lam 1 b = lam 0 * 20 / b ^ 2 ∧
    amsr2System.shadowPrice lam 2 b = lam 0 * (5 / 4) / b ^ 2 := by
  have htau : amsr2System.tau = 1 := rfl
  have hnoise : ∀ j : Fin 3, amsr2System.noiseConst j = 500 := fun _ ↦ rfl
  have hsens : ∀ j : Fin 3, amsr2System.sensitivity 0 j = ![0.45, -0.20, 0.05] j :=
    fun _ ↦ rfl
  simp_rw [RadiometerSystem.shadowPrice_def, Fin.sum_univ_one, hnoise, htau, hsens]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, one_mul]
  refine ⟨?_, ?_, ?_⟩ <;> ring

/-- At any positive dual multiplier `0 < lam 0` and positive channel bandwidth `0 < b`, the
AMSR-2 marginal value density (shadow price) `amsr2System.shadowPrice lam j b` is strictly
positive on every channel `j : Fin 3`. -/
theorem amsr2_shadowPrice_pos {lam : Fin 1 → ℝ} (hlam : 0 < lam 0)
    (j : Fin 3) {b : ℝ} (hb : 0 < b) :
    0 < amsr2System.shadowPrice lam j b := by
  obtain ⟨h0, h1, h2⟩ := amsr2_shadowPrice_eq lam b
  fin_cases j
  · change 0 < amsr2System.shadowPrice lam 0 b; rw [h0]; positivity
  · change 0 < amsr2System.shadowPrice lam 1 b; rw [h1]; positivity
  · change 0 < amsr2System.shadowPrice lam 2 b; rw [h2]; positivity

/-- At equal positive channel bandwidths `0 < b` and positive dual multiplier `0 < lam 0`,
AMSR-2 shadow prices strictly prioritize Channel 0 (`23.8` GHz) over Channel 1 (`36.5` GHz) and
Channel 1 (`36.5` GHz) over Channel 2 (`89.0` GHz), reflecting `0.05^2 < (-0.20)^2 < 0.45^2`. -/
theorem amsr2_shadowPrice_hierarchy {lam : Fin 1 → ℝ} (hlam : 0 < lam 0)
    {b : ℝ} (hb : 0 < b) :
    amsr2System.shadowPrice lam 2 b < amsr2System.shadowPrice lam 1 b ∧
      amsr2System.shadowPrice lam 1 b < amsr2System.shadowPrice lam 0 b := by
  obtain ⟨h0, h1, h2⟩ := amsr2_shadowPrice_eq lam b
  rw [h0, h1, h2]
  have hd21 : 0 < lam 0 * 20 / b ^ 2 - lam 0 * (5 / 4) / b ^ 2 := by
    have heq :
        lam 0 * 20 / b ^ 2 - lam 0 * (5 / 4) / b ^ 2 = lam 0 * (75 / 4) / b ^ 2 := by
      ring
    rw [heq]
    positivity
  have hd10 : 0 < lam 0 * (405 / 4) / b ^ 2 - lam 0 * 20 / b ^ 2 := by
    have heq :
        lam 0 * (405 / 4) / b ^ 2 - lam 0 * 20 / b ^ 2 = lam 0 * (325 / 4) / b ^ 2 := by
      ring
    rw [heq]
    positivity
  exact ⟨sub_pos.mp hd21, sub_pos.mp hd10⟩

end ShadowPriceHierarchy

end Papers.arxiv_2603_18776
