module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Szyfelbein, Camille Richer,
   "Polylogarithmic Approximation for Covering and Connecting Multi-Interface Networks",
   arXiv:2605.06899, https://arxiv.org/abs/2605.06899. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2605_06899.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Preprocessing Analysis (`arXiv:2605.06899`, Section 2.2)

Formalizes the three components of preprocessing from Szyfelbein and Richer,
*Polylogarithmic Approximation for Covering and Connecting Multi-Interface Networks*
(`arXiv:2605.06899`, Section 2.2, `main.tex:188-231`):

1. **Cost scaling**: guessing the smallest power of `2` bounding the costliest interface
   activated in an optimal solution, discarding costlier interfaces, and normalizing by the
   maximum remaining available cost `C_b` yields costs in `[0, 1]` and scaled `OPT ≥ 1/2`.
2. **Cheap and expensive vertices**: lifting any active assignment to a fractional LP assignment
   satisfying `x_{i,v} = 1` on cheap vertices and `∑ c(i, v) x_{i,v} ≥ 1` on expensive vertices
   increases the fractional max-cost from `cost(λ_A)` to at most `max (cost(λ_A)) 1` (hence at
   most `2 · OPT` when `OPT ≥ 1/2`).
3. **Failure-probability amplification**: repeating a procedure with failure probability at most
   `1 / m` for `K = ⌈log_m(C) + 1⌉` trials per guess gives total union-bound failure probability
   at most `1 / m` across all `C` guesses.

## Main definitions

* `NetworkInstance.scaleRestrict`: discards interfaces with cost `> B` and divides remaining costs
  by `scale`.
* `NetworkInstance.liftToPreprocessedFractional`: lifts an active assignment to a fractional
  assignment satisfying the cheap/expensive constraints of Sections 3.1 and 4.1.

## Main results

* `exists_power_of_two_scaling_coverage`, `exists_power_of_two_scaling_connectivity`: existence of
  a power-of-two guess `b` yielding a preprocessed instance with `OPT' ≥ 1/2` that preserves
  approximation ratios.
* `liftToPreprocessedFractional_spec`: cost bound `≤ max (vertexCost act v) 1` and preservation of
  active indicators.
* `preprocessing_amplification_union_bound`: repetition amplification and union bound over `C`
  guesses (`main.tex:200`, `230`).
-/

public section

namespace Papers.arxiv_2605_06899

section ScaleRestrictBasic

variable {V ι τ : Type*} [DecidableEq ι]

/-- Available interfaces at `v` whose cost does not exceed `B`. -/
noncomputable def NetworkInstance.filteredAvail (inst : NetworkInstance V ι) (B : ℝ)
    (v : V) : Finset ι :=
  have : DecidablePred (fun i ↦ inst.cost i v ≤ B) := Classical.decPred _
  (inst.avail v).filter fun i ↦ inst.cost i v ≤ B

/-- Membership characterization for `filteredAvail`. -/
theorem NetworkInstance.mem_filteredAvail (inst : NetworkInstance V ι) (B : ℝ) (v : V) (i : ι) :
    i ∈ inst.filteredAvail B v ↔ i ∈ inst.avail v ∧ inst.cost i v ≤ B := by
  classical
  simp [NetworkInstance.filteredAvail]

/-- Restricted and rescaled network instance obtained by discarding interfaces of cost `> B` and
dividing remaining costs by `scale > 0` (`main.tex:193`, `209`). -/
noncomputable def NetworkInstance.scaleRestrict (inst : NetworkInstance V ι) (B scale : ℝ)
    (hscale : 0 < scale)
    (hedge : ∀ ⦃u v : V⦄, inst.graph.Adj u v →
      (inst.filteredAvail B u ∩ inst.filteredAvail B v).Nonempty) :
    NetworkInstance V ι where
  graph := inst.graph
  connected := inst.connected
  avail := inst.filteredAvail B
  edge_avail := hedge
  cost i v := inst.cost i v / scale
  cost_nonneg i v := div_nonneg (inst.cost_nonneg i v) hscale.le

/-- Any active assignment of the restricted instance is active in the original instance. -/
theorem NetworkInstance.isActiveAssignment_of_scaleRestrict (inst : NetworkInstance V ι)
    {B scale : ℝ} {hscale : 0 < scale}
    {hedge : ∀ ⦃u v : V⦄, inst.graph.Adj u v →
      (inst.filteredAvail B u ∩ inst.filteredAvail B v).Nonempty}
    {act : V → Finset ι} (hact : (inst.scaleRestrict B scale hscale hedge).IsActiveAssignment act) :
    inst.IsActiveAssignment act := by
  rw [inst.isActiveAssignment_iff]
  intro v i hi
  exact ((inst.mem_filteredAvail B v i).mp (hact.subset v hi)).1

/-- Any covering assignment of the restricted instance is a covering assignment of the original
instance. -/
theorem NetworkInstance.isCoveringAssignment_of_scaleRestrict (inst : NetworkInstance V ι)
    {B scale : ℝ} {hscale : 0 < scale}
    {hedge : ∀ ⦃u v : V⦄, inst.graph.Adj u v →
      (inst.filteredAvail B u ∩ inst.filteredAvail B v).Nonempty}
    {act : V → Finset ι}
    (hcov : (inst.scaleRestrict B scale hscale hedge).IsCoveringAssignment act) :
    inst.IsCoveringAssignment act := by
  rw [inst.isCoveringAssignment_iff]
  rw [(inst.scaleRestrict B scale hscale hedge).isCoveringAssignment_iff] at hcov
  exact ⟨inst.isActiveAssignment_of_scaleRestrict hcov.1, hcov.2⟩

/-- Vertex cost in the scaled instance equals `vertexCost / scale`. -/
theorem NetworkInstance.vertexCost_scaleRestrict (inst : NetworkInstance V ι)
    {B scale : ℝ} {hscale : 0 < scale}
    {hedge : ∀ ⦃u v : V⦄, inst.graph.Adj u v →
      (inst.filteredAvail B u ∩ inst.filteredAvail B v).Nonempty}
    (act : V → Finset ι) (v : V) :
    (inst.scaleRestrict B scale hscale hedge).vertexCost act v = inst.vertexCost act v / scale := by
  rw [NetworkInstance.vertexCost_eq_sum, NetworkInstance.vertexCost_eq_sum]
  change ∑ i ∈ act v, inst.cost i v / scale = (∑ i ∈ act v, inst.cost i v) / scale
  simp only [div_eq_mul_inv, Finset.sum_mul]

/-- Restricted and rescaled `ConnectivityInstance` obtained by discarding interfaces of cost `> B`
and dividing remaining costs by `scale > 0`. -/
noncomputable def ConnectivityInstance.scaleRestrict [DecidableEq V]
    (cinst : ConnectivityInstance V ι τ) (B scale : ℝ) (hscale : 0 < scale)
    (hedge : ∀ ⦃u v : V⦄, cinst.graph.Adj u v →
      (cinst.filteredAvail B u ∩ cinst.filteredAvail B v).Nonempty) :
    ConnectivityInstance V ι τ where
  toNetworkInstance := cinst.toNetworkInstance.scaleRestrict B scale hscale hedge
  terminals := cinst.terminals
  terminals_disjoint := cinst.terminals_disjoint

end ScaleRestrictBasic

section CostScaling

variable {V ι τ : Type*} [Fintype V] [DecidableEq ι]

/-- Max-cost in the scaled instance equals `maxCost / scale`. -/
theorem NetworkInstance.maxCost_scaleRestrict (inst : NetworkInstance V ι)
    {B scale : ℝ} {hscale : 0 < scale}
    {hedge : ∀ ⦃u v : V⦄, inst.graph.Adj u v →
      (inst.filteredAvail B u ∩ inst.filteredAvail B v).Nonempty}
    (act : V → Finset ι) :
    (inst.scaleRestrict B scale hscale hedge).maxCost act = inst.maxCost act / scale := by
  have : Nonempty V := inst.connected.nonempty
  apply le_antisymm
  · rw [(inst.scaleRestrict B scale hscale hedge).maxCost_le_iff]
    intro v
    rw [inst.vertexCost_scaleRestrict]
    exact div_le_div_of_nonneg_right (inst.vertexCost_le_maxCost act v) hscale.le
  · rw [div_le_iff₀ hscale]
    obtain ⟨v, hv⟩ := inst.exists_vertexCost_eq_maxCost act
    rw [← hv]
    have hle := (inst.scaleRestrict B scale hscale hedge).vertexCost_le_maxCost act v
    rw [inst.vertexCost_scaleRestrict, div_le_iff₀ hscale] at hle
    exact hle

/-- Smallest power of `2` bounding a positive natural number `M`: there exists `b : ℕ` such that
`M ≤ 2 ^ b` and `(2 : ℝ) ^ b / 2 ≤ M`. -/
private theorem exists_smallest_pow_two_ge {M : ℕ} (hM : 1 ≤ M) :
    ∃ b : ℕ, (M : ℝ) ≤ (2 : ℝ) ^ b ∧ (2 : ℝ) ^ b / 2 ≤ (M : ℝ) := by
  have hex : ∃ b : ℕ, M ≤ 2 ^ b := ⟨M, Nat.le_of_lt Nat.lt_two_pow_self⟩
  classical
  let b := Nat.find hex
  have hb : M ≤ 2 ^ b := Nat.find_spec hex
  refine ⟨b, by exact_mod_cast hb, ?_⟩
  rcases Nat.eq_zero_or_pos b with hb0 | hbpos
  · rw [hb0, pow_zero]
    have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
    linarith
  · have hlt : ¬ (M ≤ 2 ^ (b - 1)) := Nat.find_min hex (Nat.sub_lt hbpos zero_lt_one)
    have hgt : 2 ^ (b - 1) < M := Nat.lt_of_not_ge hlt
    have hgtR : ((2 : ℕ) ^ (b - 1) : ℝ) < (M : ℝ) := by exact_mod_cast hgt
    have hpow : (2 : ℝ) ^ b / 2 = ((2 : ℕ) ^ (b - 1) : ℝ) := by
      have h1 : b = (b - 1) + 1 := (Nat.sub_add_cancel hbpos).symm
      conv_lhs => rw [h1, pow_succ]
      push_cast
      ring
    rw [hpow]
    exact hgtR.le

/-- Shared helper for Section 2.2 power-of-two scaling given an active assignment `actOpt` of
positive max-cost. -/
private theorem exists_pow_two_scale_of_assignment (inst : NetworkInstance V ι)
    (costNat : ι → V → ℕ) (hcost : ∀ i v, inst.cost i v = (costNat i v : ℝ))
    (actOpt : V → Finset ι) (hactOpt : inst.IsActiveAssignment actOpt)
    (hpos : 0 < inst.maxCost actOpt) :
    ∃ (b : ℕ) (C_b : ℝ), 0 < C_b ∧
      (∀ v, actOpt v ⊆ inst.filteredAvail ((2 : ℝ) ^ b) v) ∧
      (∀ v, ∀ i ∈ inst.filteredAvail ((2 : ℝ) ^ b) v, inst.cost i v ≤ C_b) ∧
      C_b / 2 ≤ inst.maxCost actOpt := by
  classical
  let activePairs : Finset (Σ _ : V, ι) := Finset.univ.sigma fun v ↦ actOpt v
  have hactive_ne : activePairs.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hzero : inst.maxCost actOpt = 0 := by
      apply le_antisymm _ (inst.maxCost_nonneg actOpt)
      rw [inst.maxCost_le_iff]
      intro v
      have hv_empty : actOpt v = ∅ := by
        by_contra hne
        obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hne
        have hmem : (⟨v, i⟩ : Σ _ : V, ι) ∈ activePairs :=
          Finset.mem_sigma.mpr ⟨Finset.mem_univ v, hi⟩
        rw [hemp] at hmem
        exact Finset.notMem_empty _ hmem
      rw [inst.vertexCost_eq_zero_of_empty hv_empty]
    linarith
  let cMaxStar : ℕ := activePairs.sup' hactive_ne fun p ↦ costNat p.2 p.1
  have hcMaxStar_pos : 1 ≤ cMaxStar := by
    by_contra h0
    have hzero : inst.maxCost actOpt = 0 := by
      apply le_antisymm _ (inst.maxCost_nonneg actOpt)
      rw [inst.maxCost_le_iff]
      intro v
      rw [inst.vertexCost_eq_sum]
      have hsum0 : ∑ i ∈ actOpt v, inst.cost i v = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hmem : (⟨v, i⟩ : Σ _ : V, ι) ∈ activePairs :=
          Finset.mem_sigma.mpr ⟨Finset.mem_univ v, hi⟩
        have hle : costNat i v ≤ cMaxStar :=
          Finset.le_sup' (f := fun p : Σ _ : V, ι ↦ costNat p.2 p.1) hmem
        rw [hcost i v]
        have : costNat i v = 0 := by omega
        simp [this]
      linarith
    linarith
  obtain ⟨b, hb_ge, hb_half⟩ := exists_smallest_pow_two_ge hcMaxStar_pos
  have hactOpt_le : ∀ v, ∀ i ∈ actOpt v, inst.cost i v ≤ (2 : ℝ) ^ b := by
    intro v i hi
    have hmem : (⟨v, i⟩ : Σ _ : V, ι) ∈ activePairs :=
      Finset.mem_sigma.mpr ⟨Finset.mem_univ v, hi⟩
    have hle : costNat i v ≤ cMaxStar :=
      Finset.le_sup' (f := fun p : Σ _ : V, ι ↦ costNat p.2 p.1) hmem
    rw [hcost i v]
    exact (Nat.cast_le.mpr hle).trans hb_ge
  have hactOpt_sub : ∀ v, actOpt v ⊆ inst.filteredAvail ((2 : ℝ) ^ b) v := fun v i hi ↦
    (inst.mem_filteredAvail _ v i).mpr ⟨hactOpt.subset v hi, hactOpt_le v i hi⟩
  let filtPairs : Finset (Σ _ : V, ι) :=
    Finset.univ.sigma fun v ↦ inst.filteredAvail ((2 : ℝ) ^ b) v
  have hsub_pairs : activePairs ⊆ filtPairs := by
    intro ⟨v, i⟩ hp
    rw [Finset.mem_sigma] at hp ⊢
    exact ⟨Finset.mem_univ v, hactOpt_sub v hp.2⟩
  have hfilt_ne : filtPairs.Nonempty := hactive_ne.mono hsub_pairs
  let C_b : ℝ := filtPairs.sup' hfilt_ne fun p ↦ inst.cost p.2 p.1
  have hcMaxStar_le_Cb : (cMaxStar : ℝ) ≤ C_b := by
    obtain ⟨p, hp, hpeq⟩ := Finset.exists_mem_eq_sup' hactive_ne (fun p ↦ costNat p.2 p.1)
    have hle := Finset.le_sup' (f := fun q : Σ _ : V, ι ↦ inst.cost q.2 q.1) (hsub_pairs hp)
    rw [hcost p.2 p.1] at hle
    have hcast : (cMaxStar : ℝ) = (costNat p.2 p.1 : ℝ) := by exact_mod_cast hpeq
    linarith
  have hCb_pos : 0 < C_b := by
    have h1 : (1 : ℝ) ≤ cMaxStar := by exact_mod_cast hcMaxStar_pos
    linarith
  have hCb_le_pow : C_b ≤ (2 : ℝ) ^ b := by
    rw [Finset.sup'_le_iff]
    intro ⟨v, i⟩ hp
    exact ((inst.mem_filteredAvail _ v i).mp (Finset.mem_sigma.mp hp).2).2
  have hcMaxStar_le_max : (cMaxStar : ℝ) ≤ inst.maxCost actOpt := by
    obtain ⟨⟨v, i⟩, hp, hpeq⟩ := Finset.exists_mem_eq_sup' hactive_ne (fun p ↦ costNat p.2 p.1)
    have hi : i ∈ actOpt v := (Finset.mem_sigma.mp hp).2
    have hle1 : inst.cost i v ≤ inst.vertexCost actOpt v := inst.cost_le_vertexCost actOpt hi
    have hle2 := inst.vertexCost_le_maxCost actOpt v
    have hcast : (cMaxStar : ℝ) = (costNat i v : ℝ) := by exact_mod_cast hpeq
    rw [hcast, ← hcost i v]
    exact hle1.trans hle2
  refine ⟨b, C_b, hCb_pos, hactOpt_sub, ?_, by linarith⟩
  intro v i hi
  have hmem : (⟨v, i⟩ : Σ _ : V, ι) ∈ filtPairs := Finset.mem_sigma.mpr ⟨Finset.mem_univ v, hi⟩
  exact Finset.le_sup' (f := fun q : Σ _ : V, ι ↦ inst.cost q.2 q.1) hmem

/-- **Section 2.2 Cost Scaling for `Coverage`** (`main.tex:192-194`): for any integer-cost
`Coverage` instance with `0 < OPT`, there exists a power-of-two threshold `2^b` and scaling factor
`C_b > 0` (the maximum available cost `≤ 2^b`) such that the restricted-and-scaled instance `inst'`
is preprocessed (`cost' ∈ [0, 1]`, `OPT' = OPT / C_b ≥ 1/2`), and every `α`-approximate covering
assignment of `inst'` is an `α`-approximate covering assignment of `inst`. -/
theorem exists_power_of_two_scaling_coverage (inst : NetworkInstance V ι)
    (costNat : ι → V → ℕ) (hcost : ∀ i v, inst.cost i v = (costNat i v : ℝ))
    (hopt_pos : 0 < inst.coverageOpt) :
    ∃ (b : ℕ) (C_b : ℝ) (hCb : 0 < C_b)
      (hedge : ∀ ⦃u v : V⦄, inst.graph.Adj u v →
        (inst.filteredAvail ((2 : ℝ) ^ b) u ∩ inst.filteredAvail ((2 : ℝ) ^ b) v).Nonempty),
      let inst' := inst.scaleRestrict ((2 : ℝ) ^ b) C_b hCb hedge
      inst'.IsPreprocessedCoverage ∧
      inst'.coverageOpt = inst.coverageOpt / C_b ∧
      (∀ (act : V → Finset ι) (α : ℝ),
        inst'.IsCoveringAssignment act →
        inst'.maxCost act ≤ α * inst'.coverageOpt →
        inst.IsCoveringAssignment act ∧ inst.maxCost act ≤ α * inst.coverageOpt) := by
  obtain ⟨actOpt, hactOpt_cov, hactOpt_eq⟩ := inst.exists_optimal_coveringAssignment
  have hcov_iff := (inst.isCoveringAssignment_iff actOpt).mp hactOpt_cov
  obtain ⟨b, C_b, hCb_pos, hactOpt_sub, hCb_max, hhalf⟩ :=
    exists_pow_two_scale_of_assignment inst costNat hcost actOpt hcov_iff.1 (hactOpt_eq ▸ hopt_pos)
  have hedge : ∀ ⦃u v : V⦄, inst.graph.Adj u v →
      (inst.filteredAvail ((2 : ℝ) ^ b) u ∩ inst.filteredAvail ((2 : ℝ) ^ b) v).Nonempty :=
    fun u v huv ↦ (hcov_iff.2 huv).mono (Finset.inter_subset_inter (hactOpt_sub u) (hactOpt_sub v))
  let inst' := inst.scaleRestrict ((2 : ℝ) ^ b) C_b hCb_pos hedge
  have hactOpt_cov' : inst'.IsCoveringAssignment actOpt := by
    rw [inst'.isCoveringAssignment_iff, inst'.isActiveAssignment_iff]
    exact ⟨hactOpt_sub, hcov_iff.2⟩
  have hopt_eq : inst'.coverageOpt = inst.coverageOpt / C_b := by
    apply le_antisymm
    · calc inst'.coverageOpt ≤ inst'.maxCost actOpt := inst'.coverageOpt_le hactOpt_cov'
        _ = inst.maxCost actOpt / C_b := inst.maxCost_scaleRestrict actOpt
        _ = inst.coverageOpt / C_b := by rw [hactOpt_eq]
    · obtain ⟨act', hcov', heq'⟩ := inst'.exists_optimal_coveringAssignment
      rw [← heq', inst.maxCost_scaleRestrict act']
      exact div_le_div_of_nonneg_right
        (inst.coverageOpt_le (inst.isCoveringAssignment_of_scaleRestrict hcov')) hCb_pos.le
  have hpre : inst'.IsPreprocessedCoverage := by
    rw [inst'.isPreprocessedCoverage_iff]
    refine ⟨fun v i hi ↦ ?_, ?_⟩
    · change inst.cost i v / C_b ≤ 1
      exact (div_le_one hCb_pos).mpr (hCb_max v i hi)
    · rw [hopt_eq, le_div_iff₀ hCb_pos]
      linarith
  refine ⟨b, C_b, hCb_pos, hedge, hpre, hopt_eq, ?_⟩
  intro act α hcov' hcost'
  refine ⟨inst.isCoveringAssignment_of_scaleRestrict hcov', ?_⟩
  rw [inst.maxCost_scaleRestrict act, hopt_eq] at hcost'
  have hmul : α * (inst.coverageOpt / C_b) = (α * inst.coverageOpt) / C_b := by ring
  rw [hmul, div_le_div_iff_of_pos_right hCb_pos] at hcost'
  exact hcost'

/-- **Section 2.2 Cost Scaling for `Connectivity`** (`main.tex:192-194`): analogous scaling
guarantee for `Connectivity` instances with integer costs and `0 < connectivityOpt`, assuming the
power-of-two restriction preserves edge availability. -/
theorem exists_power_of_two_scaling_connectivity [DecidableEq V]
    (cinst : ConnectivityInstance V ι τ) (costNat : ι → V → ℕ)
    (hcost : ∀ i v, cinst.cost i v = (costNat i v : ℝ)) (hopt_pos : 0 < cinst.connectivityOpt)
    (hedge_of_opt : ∀ B : ℝ,
      (∃ act, cinst.IsConnectingAssignment act ∧
        (∀ v, ∀ i ∈ act v, cinst.cost i v ≤ B)) →
      ∀ ⦃u v : V⦄, cinst.graph.Adj u v →
        (cinst.filteredAvail B u ∩ cinst.filteredAvail B v).Nonempty) :
    ∃ (b : ℕ) (C_b : ℝ) (hCb : 0 < C_b)
      (hedge : ∀ ⦃u v : V⦄, cinst.graph.Adj u v →
        (cinst.filteredAvail ((2 : ℝ) ^ b) u ∩ cinst.filteredAvail ((2 : ℝ) ^ b) v).Nonempty),
      let cinst' := cinst.scaleRestrict ((2 : ℝ) ^ b) C_b hCb hedge
      cinst'.IsPreprocessedConnectivity ∧
      cinst'.connectivityOpt = cinst.connectivityOpt / C_b ∧
      (∀ (act : V → Finset ι) (α : ℝ),
        cinst'.IsConnectingAssignment act →
        cinst'.maxCost act ≤ α * cinst'.connectivityOpt →
        cinst.IsConnectingAssignment act ∧ cinst.maxCost act ≤ α * cinst.connectivityOpt) := by
  obtain ⟨actOpt, hactOpt_conn, hactOpt_eq⟩ := cinst.exists_optimal_connectingAssignment
  have hconn_iff := (cinst.isConnectingAssignment_iff actOpt).mp hactOpt_conn
  obtain ⟨b, C_b, hCb_pos, hactOpt_sub, hCb_max, hhalf⟩ :=
    exists_pow_two_scale_of_assignment cinst.toNetworkInstance costNat hcost actOpt hconn_iff.1
      (hactOpt_eq ▸ hopt_pos)
  have hactOpt_le : ∀ v, ∀ i ∈ actOpt v, cinst.cost i v ≤ (2 : ℝ) ^ b := fun v i hi ↦
    ((cinst.mem_filteredAvail _ v i).mp (hactOpt_sub v hi)).2
  have hedge := hedge_of_opt ((2 : ℝ) ^ b) ⟨actOpt, hactOpt_conn, hactOpt_le⟩
  let cinst' := cinst.scaleRestrict ((2 : ℝ) ^ b) C_b hCb_pos hedge
  have hactGraph_eq : ∀ act : V → Finset ι, cinst'.activeGraph act = cinst.activeGraph act := by
    intro act
    ext u v
    simp only [NetworkInstance.activeGraph_adj]
    rfl
  have hterm_eq : cinst'.terminals = cinst.terminals := rfl
  have hactOpt_conn' : cinst'.IsConnectingAssignment actOpt := by
    rw [cinst'.isConnectingAssignment_iff, cinst'.isActiveAssignment_iff, hactGraph_eq, hterm_eq]
    exact ⟨hactOpt_sub, hconn_iff.2⟩
  have hmax_eq : ∀ act : V → Finset ι, cinst'.maxCost act = cinst.maxCost act / C_b := fun act ↦
    cinst.toNetworkInstance.maxCost_scaleRestrict (hscale := hCb_pos) (hedge := hedge) act
  have hopt_eq : cinst'.connectivityOpt = cinst.connectivityOpt / C_b := by
    apply le_antisymm
    · calc cinst'.connectivityOpt ≤ cinst'.maxCost actOpt := cinst'.connectivityOpt_le hactOpt_conn'
        _ = cinst.maxCost actOpt / C_b := hmax_eq actOpt
        _ = cinst.connectivityOpt / C_b := by rw [hactOpt_eq]
    · obtain ⟨act', hconn', heq'⟩ := cinst'.exists_optimal_connectingAssignment
      rw [← heq', hmax_eq act']
      refine div_le_div_of_nonneg_right ?_ hCb_pos.le
      rw [cinst'.isConnectingAssignment_iff, hactGraph_eq, hterm_eq] at hconn'
      refine cinst.connectivityOpt_le ?_
      rw [cinst.isConnectingAssignment_iff]
      exact ⟨cinst.toNetworkInstance.isActiveAssignment_of_scaleRestrict (hscale := hCb_pos)
        (hedge := hedge) hconn'.1, hconn'.2⟩
  have hpre : cinst'.IsPreprocessedConnectivity := by
    rw [cinst'.isPreprocessedConnectivity_iff]
    refine ⟨fun v i hi ↦ ?_, ?_⟩
    · change cinst.cost i v / C_b ≤ 1
      exact (div_le_one hCb_pos).mpr (hCb_max v i hi)
    · rw [hopt_eq, le_div_iff₀ hCb_pos]
      linarith
  refine ⟨b, C_b, hCb_pos, hedge, hpre, hopt_eq, ?_⟩
  intro act α hconn' hcost'
  have hconn_iff' := (cinst'.isConnectingAssignment_iff act).mp hconn'
  rw [hactGraph_eq, hterm_eq] at hconn_iff'
  refine ⟨(cinst.isConnectingAssignment_iff act).mpr
    ⟨cinst.toNetworkInstance.isActiveAssignment_of_scaleRestrict (hscale := hCb_pos)
      (hedge := hedge) hconn_iff'.1, hconn_iff'.2⟩, ?_⟩
  have hcost_div : cinst.maxCost act / C_b ≤ α * (cinst.connectivityOpt / C_b) := by
    rw [← hmax_eq act, ← hopt_eq]
    exact hcost'
  have hmul : α * (cinst.connectivityOpt / C_b) = (α * cinst.connectivityOpt) / C_b := by ring
  rw [hmul, div_le_div_iff_of_pos_right hCb_pos] at hcost_div
  exact hcost_div

end CostScaling

section CheapExpensiveLift

variable {V ι : Type*} [DecidableEq ι]

/-- Lift an active assignment `act` to a fractional solution `x : ι → V → ℝ` satisfying the cheap
and expensive constraints of Sections 3.1 (`main.tex:248-251`) and 4.1 (`main.tex:347-350`), while
increasing every vertex's cost to at most `max (vertexCost act v) 1`. -/
noncomputable def NetworkInstance.liftToPreprocessedFractional (inst : NetworkInstance V ι)
    (act : V → Finset ι) (i : ι) (v : V) : ℝ :=
  have : Decidable (inst.IsCheap v) := Classical.dec _
  have : Decidable (inst.vertexCost act v < 1) := Classical.dec _
  if inst.IsCheap v then 1
  else if i ∈ act v then 1
  else if inst.vertexCost act v < 1 then
    (1 - inst.vertexCost act v) / (inst.vertexAvailCost v - inst.vertexCost act v)
  else 0

/-- Complete specification of `liftToPreprocessedFractional`: values in `[0, 1]`, equal to `1` on
all interfaces activated by `act`, satisfying both cheap and expensive LP constraints, and having
vertex fractional cost at most `max (vertexCost act v) 1`. -/
theorem NetworkInstance.liftToPreprocessedFractional_spec (inst : NetworkInstance V ι)
    {act : V → Finset ι} (hact : inst.IsActiveAssignment act) :
    let x := inst.liftToPreprocessedFractional act
    (∀ v, ∀ i ∈ inst.avail v, 0 ≤ x i v ∧ x i v ≤ 1) ∧
    (∀ v, ∀ i ∈ act v, x i v = 1) ∧
    (∀ v, inst.IsCheap v → ∀ i ∈ inst.avail v, x i v = 1) ∧
    (∀ v, inst.IsExpensive v → 1 ≤ ∑ i ∈ inst.avail v, inst.cost i v * x i v) ∧
    (∀ v, ∑ i ∈ inst.avail v, inst.cost i v * x i v ≤ max (inst.vertexCost act v) 1) := by
  classical
  intro x
  have hx_range : ∀ v, ∀ i ∈ inst.avail v, 0 ≤ x i v ∧ x i v ≤ 1 := by
    intro v i _
    simp only [x, NetworkInstance.liftToPreprocessedFractional]
    split_ifs with hcheap _ hlt
    · exact ⟨zero_le_one, le_rfl⟩
    · exact ⟨zero_le_one, le_rfl⟩
    · have hexp : 1 ≤ inst.vertexAvailCost v :=
        (inst.isExpensive_iff v).mp ((inst.not_isCheap_iff_isExpensive v).mp hcheap)
      have hden : 0 < inst.vertexAvailCost v - inst.vertexCost act v := by linarith
      exact ⟨div_nonneg (by linarith) hden.le, (div_le_one hden).mpr (by linarith)⟩
    · exact ⟨le_rfl, zero_le_one⟩
  have hx_act : ∀ v, ∀ i ∈ act v, x i v = 1 := by
    intro v i hi
    simp only [x, NetworkInstance.liftToPreprocessedFractional, hi, ↓reduceIte, ite_self]
  have hx_cheap : ∀ v, inst.IsCheap v → ∀ i ∈ inst.avail v, x i v = 1 := by
    intro v hcheap i _
    simp only [x, NetworkInstance.liftToPreprocessedFractional, hcheap, ↓reduceIte]
  have hx_sum_eq : ∀ v,
      ∑ i ∈ inst.avail v, inst.cost i v * x i v =
        if inst.IsCheap v then inst.vertexAvailCost v
        else max (inst.vertexCost act v) 1 := by
    intro v
    split_ifs with hcheap
    · calc ∑ i ∈ inst.avail v, inst.cost i v * x i v
          = ∑ i ∈ inst.avail v, inst.cost i v :=
            Finset.sum_congr rfl fun i hi ↦ by rw [hx_cheap v hcheap i hi, mul_one]
        _ = inst.vertexAvailCost v := (inst.vertexAvailCost_eq_sum v).symm
    · have hexp : 1 ≤ inst.vertexAvailCost v :=
        (inst.isExpensive_iff v).mp ((inst.not_isCheap_iff_isExpensive v).mp hcheap)
      have hsplit : ∑ i ∈ inst.avail v, inst.cost i v * x i v =
          ∑ i ∈ act v, inst.cost i v * x i v +
            ∑ i ∈ inst.avail v \ act v, inst.cost i v * x i v := by
        rw [← Finset.sum_union Finset.disjoint_sdiff,
          Finset.union_sdiff_of_subset (hact.subset v)]
      have hpart1 : ∑ i ∈ act v, inst.cost i v * x i v = inst.vertexCost act v := by
        calc ∑ i ∈ act v, inst.cost i v * x i v
            = ∑ i ∈ act v, inst.cost i v :=
              Finset.sum_congr rfl fun i hi ↦ by rw [hx_act v i hi, mul_one]
          _ = inst.vertexCost act v := (inst.vertexCost_eq_sum act v).symm
      have hdiff_sum : ∑ i ∈ inst.avail v \ act v, inst.cost i v =
          inst.vertexAvailCost v - inst.vertexCost act v := by
        have hadd : ∑ i ∈ act v, inst.cost i v + ∑ i ∈ inst.avail v \ act v, inst.cost i v =
            ∑ i ∈ inst.avail v, inst.cost i v := by
          rw [← Finset.sum_union Finset.disjoint_sdiff,
            Finset.union_sdiff_of_subset (hact.subset v)]
        rw [← inst.vertexCost_eq_sum act v, ← inst.vertexAvailCost_eq_sum v] at hadd
        linarith
      by_cases hlt : inst.vertexCost act v < 1
      · have hden : inst.vertexAvailCost v - inst.vertexCost act v ≠ 0 := by linarith
        have hpart2 : ∑ i ∈ inst.avail v \ act v, inst.cost i v * x i v =
            1 - inst.vertexCost act v := by
          have hval : ∀ i ∈ inst.avail v \ act v,
              x i v = (1 - inst.vertexCost act v) /
                (inst.vertexAvailCost v - inst.vertexCost act v) := by
            intro i hi
            have hni : i ∉ act v := (Finset.mem_sdiff.mp hi).2
            simp [x, NetworkInstance.liftToPreprocessedFractional, hcheap, hni, hlt]
          calc ∑ i ∈ inst.avail v \ act v, inst.cost i v * x i v
              = ∑ i ∈ inst.avail v \ act v,
                  inst.cost i v * ((1 - inst.vertexCost act v) /
                    (inst.vertexAvailCost v - inst.vertexCost act v)) :=
                Finset.sum_congr rfl fun i hi ↦ by rw [hval i hi]
            _ = (∑ i ∈ inst.avail v \ act v, inst.cost i v) *
                  ((1 - inst.vertexCost act v) /
                    (inst.vertexAvailCost v - inst.vertexCost act v)) := by
                rw [← Finset.sum_mul]
            _ = (inst.vertexAvailCost v - inst.vertexCost act v) *
                  ((1 - inst.vertexCost act v) /
                    (inst.vertexAvailCost v - inst.vertexCost act v)) := by
                rw [hdiff_sum]
            _ = 1 - inst.vertexCost act v := mul_div_cancel₀ _ hden
        rw [hsplit, hpart1, hpart2, max_eq_right hlt.le]
        ring
      · have hge : 1 ≤ inst.vertexCost act v := not_lt.mp hlt
        have hpart2 : ∑ i ∈ inst.avail v \ act v, inst.cost i v * x i v = 0 := by
          refine Finset.sum_eq_zero fun i hi ↦ ?_
          have hni : i ∉ act v := (Finset.mem_sdiff.mp hi).2
          simp [x, NetworkInstance.liftToPreprocessedFractional, hcheap, hni, hlt]
        rw [hsplit, hpart1, hpart2, add_zero, max_eq_left hge]
  refine ⟨hx_range, hx_act, hx_cheap, ?_, ?_⟩
  · intro v hexp
    have hncheap : ¬inst.IsCheap v := (inst.not_isCheap_iff_isExpensive v).mpr hexp
    rw [hx_sum_eq v, ite_eq_right hncheap]
    exact le_max_right _ _
  · intro v
    rw [hx_sum_eq v]
    split_ifs with hcheap
    · exact ((inst.isCheap_iff v).mp hcheap).le.trans (le_max_right _ _)
    · exact le_rfl

end CheapExpensiveLift

section RepetitionAmplification

/-- **Section 2.2 Failure-Probability Amplification** (`main.tex:200`, `230`): if `C ≥ 1` guesses
are each repeated `K` times with per-trial failure probability `≤ q ≤ 1 / m` and `C ≤ m ^ (K - 1)`
(which holds for `K = ⌈log_m(C) + 1⌉`), then the union bound over all `C` guesses is at most
`1 / m`. -/
theorem preprocessing_amplification_union_bound {C m K : ℕ} {q : ℝ}
    (hm : 1 ≤ m) (hK : 1 ≤ K) (hq0 : 0 ≤ q) (hq : q ≤ 1 / (m : ℝ))
    (hC_le : (C : ℝ) ≤ (m : ℝ) ^ (K - 1)) :
    (C : ℝ) * q ^ K ≤ 1 / (m : ℝ) := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hpow : q ^ K ≤ (1 / (m : ℝ)) ^ K := pow_le_pow_left₀ hq0 hq K
  have hK1 : (m : ℝ) ^ K = (m : ℝ) ^ (K - 1) * (m : ℝ) := by
    rw [← pow_succ, Nat.sub_add_cancel hK]
  calc (C : ℝ) * q ^ K ≤ (C : ℝ) * (1 / (m : ℝ)) ^ K :=
        mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg C)
    _ ≤ (m : ℝ) ^ (K - 1) * (1 / (m : ℝ)) ^ K :=
        mul_le_mul_of_nonneg_right hC_le (by positivity)
    _ = 1 / (m : ℝ) := by
        rw [one_div_pow, hK1]
        field_simp [hm_pos.ne']

/-- The explicit repetition count `K = ⌈log C / log m + 1⌉` (`main.tex:200`) satisfies
`C ≤ m ^ (K - 1)` whenever `1 ≤ C` and `2 ≤ m`. -/
theorem le_pow_ceil_log_sub_one {C m : ℕ} (hC : 1 ≤ C) (hm : 2 ≤ m) :
    (C : ℝ) ≤ (m : ℝ) ^ (Nat.ceil (Real.log (C : ℝ) / Real.log (m : ℝ) + 1) - 1) := by
  set K : ℕ := Nat.ceil (Real.log (C : ℝ) / Real.log (m : ℝ) + 1)
  have hC_pos : (0 : ℝ) < C := by exact_mod_cast hC
  have hm_gt1 : (1 : ℝ) < m := by exact_mod_cast hm
  have hlogm_pos : 0 < Real.log (m : ℝ) := Real.log_pos hm_gt1
  have hlogC_nonneg : 0 ≤ Real.log (C : ℝ) := Real.log_nonneg (by exact_mod_cast hC)
  have h1le : (1 : ℝ) ≤ Real.log (C : ℝ) / Real.log (m : ℝ) + 1 := by
    have : 0 ≤ Real.log (C : ℝ) / Real.log (m : ℝ) := div_nonneg hlogC_nonneg hlogm_pos.le
    linarith
  have hK1 : 1 ≤ K := by
    exact_mod_cast (h1le.trans (Nat.le_ceil _))
  have hceil : Real.log (C : ℝ) / Real.log (m : ℝ) ≤ ((K - 1 : ℕ) : ℝ) := by
    have hK_ge : Real.log (C : ℝ) / Real.log (m : ℝ) + 1 ≤ (K : ℝ) := Nat.le_ceil _
    rw [Nat.cast_sub hK1, Nat.cast_one]
    linarith
  have hlog_le : Real.log (C : ℝ) ≤ ((K - 1 : ℕ) : ℝ) * Real.log (m : ℝ) :=
    (div_le_iff₀ hlogm_pos).mp hceil
  have hexp := Real.exp_le_exp.mpr hlog_le
  rw [Real.exp_log hC_pos] at hexp
  have hm_pos : (0 : ℝ) < m := by linarith
  have hrhs : Real.exp (((K - 1 : ℕ) : ℝ) * Real.log (m : ℝ)) = (m : ℝ) ^ (K - 1) := by
    rw [mul_comm, Real.exp_mul, Real.exp_log hm_pos, Real.rpow_natCast]
  rw [hrhs] at hexp
  exact hexp

end RepetitionAmplification

end Papers.arxiv_2605_06899
