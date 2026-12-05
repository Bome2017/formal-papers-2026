module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sungwoo Kang, "Learning Structural Hardness
   for Combinatorial Auctions: Instance-Dependent Algorithm Selection via Graph Neural
   Networks", arXiv:2602.14772, https://arxiv.org/abs/2602.14772. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Star
public import Mathlib.Topology.Defs.Filter
public import Mathlib.Topology.Instances.Real.Lemmas
public import Papers.arxiv_2602_14772.Defs

import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_2602_14772.Equivalence

/-!
# Whale-Fish Traps and Greedy Competitive Ratio on $k$-Star Instances

Formalization of Section 4.1 (`main.tex:208-221`) and the proof of Theorem 1 (`thm:greedy_ratio`,
`main.tex:210-217`, `main.tex:713-720`) from Sungwoo Kang, *Learning Structural Hardness for
Combinatorial Auctions: Instance-Dependent Algorithm Selection via Graph Neural Networks*
(`arXiv:2602.14772`).

## Main definitions

- `whaleFishInstance`: the parameterized whale-fish trap WDP instance `(k, v_w, v_f)`
  (`main.tex:219`) with unit capacities and unit demands.
- `kStarInstance`: the specialized $k$-star instance $\mathcal{I}_k(\epsilon)$ with whale value
  $1 + \epsilon$ and fish value $1$ (`thm:greedy_ratio`, `main.tex:210-217`).

## Main results

- `conflictGraph_whaleFishInstance_eq_starGraph`: the bid conflict graph of every whale-fish trap
  equals `SimpleGraph.starGraph WhaleFishBid.whale` ($K_{1, k}$).
- `bidDensity_whaleFishInstance`: every item has constant bid density `d(e) = 2` (uniform demand,
  `main.tex:138`, `main.tex:154`, `main.tex:390`).
- `greedyRatio_whaleFishInstance`: exact greedy competitive ratio `v_w / (k * v_f)` and optimality
  gap `1 - v_w / (k * v_f)` for any decreasing-value ordering when `v_f < v_w ≤ k * v_f`.
- `greedy_competitive_ratio_kStar`: Theorem 1 (`thm:greedy_ratio`, `main.tex:210-217`) giving
  greedy selection `{b_W}` with welfare `1 + ε`, optimal selection of all `k` fish with welfare
  `k`, and competitive ratio `(1 + ε) / k` under `0 < ε` and `1 + ε ≤ k`.
- `tendsto_greedyRatio_kStar` and `tendsto_canonicalGreedyRatio_kStar`:
  $\rho_{\mathrm{greedy}}(\mathcal{I}_k(\epsilon)) \to 1/k$ as $\epsilon \to 0^+$ for all
  $k \ge 2$ (`main.tex:215`).
- `exists_kStar_greedyRatio_lt`: for every $\delta > 0$, there exists a $k$-star instance with
  greedy competitive ratio strictly below $\delta$ (`main.tex:719`).
- `kStar_large_eps_counterexample`: counterexample showing that without `1 + ε ≤ k` (specifically
  `k = 2`, `ε = 2`), the optimal allocation selects `{b_W}` with welfare `3 ≠ 2` and ratio
  `1 ≠ (1 + ε) / k`.
-/

public section

namespace Papers.arxiv_2602_14772

/-! ### Parameterized Whale-Fish Trap (`main.tex:219`) and $k$-Star Instance (`main.tex:210-217`) -/

section WhaleFishTrap

variable {E : Type*} [Fintype E] {k : ℕ}

/-- The parameterized whale-fish trap WDP instance `(k, v_w, v_f)` (`main.tex:219`) with unit
item capacities and unit bid demands: the whale bid `b_W` requests all items in `E` with value
`vw`, and each fish bid `b_{F_i}` requests `P.fishItems i` with value `vf`. -/
def whaleFishInstance (P : WhaleFishPartition E k) (vw vf : ℝ) (hvw : 0 < vw) (hvf : 0 < vf) :
    WDPInstance E (WhaleFishBid k) where
  cap _ := 1
  cap_pos _ := zero_lt_one
  items
    | .whale => Finset.univ
    | .fish i => P.fishItems i
  value
    | .whale => vw
    | .fish _ => vf
  value_pos b := by
    cases b with
    | whale => exact hvw
    | fish _ => exact hvf
  demand _ := 1
  demand_pos _ := zero_lt_one

/-- The $k$-star WDP instance $\mathcal{I}_k(\epsilon)$ of Theorem 1 (`thm:greedy_ratio`,
`main.tex:210-217`): whale value `1 + ε` and per-fish value `1`. -/
def kStarInstance (P : WhaleFishPartition E k) (ε : ℝ) (hε : 0 < ε) :
    WDPInstance E (WhaleFishBid k) :=
  whaleFishInstance P (1 + ε) 1 (by linarith) zero_lt_one

@[simp]
theorem whaleFishInstance_value_whale (P : WhaleFishPartition E k) (vw vf : ℝ)
    (hvw : 0 < vw) (hvf : 0 < vf) :
    (whaleFishInstance P vw vf hvw hvf).value WhaleFishBid.whale = vw := by
  rfl

@[simp]
theorem whaleFishInstance_value_fish (P : WhaleFishPartition E k) (vw vf : ℝ)
    (hvw : 0 < vw) (hvf : 0 < vf) (i : Fin k) :
    (whaleFishInstance P vw vf hvw hvf).value (WhaleFishBid.fish i) = vf := by
  rfl

theorem whaleFishInstance_isUnitInstance (P : WhaleFishPartition E k) (vw vf : ℝ)
    (hvw : 0 < vw) (hvf : 0 < vf) :
    (whaleFishInstance P vw vf hvw hvf).IsUnitInstance :=
  ⟨((whaleFishInstance P vw vf hvw hvf).hasUnitCapacities_iff).mpr fun _ ↦ rfl,
    ((whaleFishInstance P vw vf hvw hvf).hasUnitDemands_iff).mpr fun _ ↦ rfl⟩

/-- The bid conflict graph of any whale-fish trap is literally the $k$-star graph
`SimpleGraph.starGraph WhaleFishBid.whale` ($K_{1, k}$). -/
theorem conflictGraph_whaleFishInstance_eq_starGraph (P : WhaleFishPartition E k) (vw vf : ℝ)
    (hvw : 0 < vw) (hvf : 0 < vf) :
    (whaleFishInstance P vw vf hvw hvf).conflictGraph =
      SimpleGraph.starGraph WhaleFishBid.whale := by
  ext b₁ b₂
  rw [WDPInstance.conflictGraph_adj_iff, SimpleGraph.starGraph_adj]
  cases b₁ with
  | whale =>
    cases b₂ with
    | whale => simp
    | fish j =>
      obtain ⟨e, he⟩ := P.nonempty j
      exact ⟨fun _ ↦ ⟨WhaleFishBid.whale_ne_fish j, Or.inl rfl⟩,
        fun _ ↦ ⟨WhaleFishBid.whale_ne_fish j, e, Finset.mem_univ e, he⟩⟩
  | fish i =>
    cases b₂ with
    | whale =>
      obtain ⟨e, he⟩ := P.nonempty i
      exact ⟨fun _ ↦ ⟨(WhaleFishBid.whale_ne_fish i).symm, Or.inr rfl⟩,
        fun _ ↦ ⟨(WhaleFishBid.whale_ne_fish i).symm, e, he, Finset.mem_univ e⟩⟩
    | fish j =>
      constructor
      · rintro ⟨hne, e, hei, hej⟩
        have hij : i ≠ j := fun h ↦ hne (congrArg WhaleFishBid.fish h)
        exact absurd hej (Finset.disjoint_left.mp (P.pairwiseDisjoint hij) hei)
      · rintro ⟨_, h | h⟩
        · exact absurd h (WhaleFishBid.whale_ne_fish i).symm
        · exact absurd h (WhaleFishBid.whale_ne_fish j).symm

/-- Every item in a whale-fish trap has constant bid density `d(e) = 2` (the whale plus the
unique fish covering `e`), giving zero variance in per-item bid density (`main.tex:138`,
`main.tex:154`, `main.tex:390`). -/
theorem bidDensity_whaleFishInstance (P : WhaleFishPartition E k) (vw vf : ℝ)
    (hvw : 0 < vw) (hvf : 0 < vf) (e : E) :
    (whaleFishInstance P vw vf hvw hvf).bidDensity e = 2 := by
  classical
  rw [(whaleFishInstance P vw vf hvw hvf).bidDensity_eq_card_filter e]
  obtain ⟨i, hi, huniq⟩ := P.existsUnique_fish_of_item e
  have hfilt :
      (Finset.univ.filter fun b : WhaleFishBid k ↦
          e ∈ (whaleFishInstance P vw vf hvw hvf).items b) =
        {WhaleFishBid.whale, WhaleFishBid.fish i} := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    cases b with
    | whale =>
      simp [whaleFishInstance]
    | fish j =>
      constructor
      · intro hj
        exact Or.inr (congrArg WhaleFishBid.fish (huniq j hj))
      · rintro (h | h)
        · exact absurd h (WhaleFishBid.whale_ne_fish j).symm
        · cases h
          exact hi
  rw [hfilt, Finset.card_pair (WhaleFishBid.whale_ne_fish i)]

/-- The conflict graph of any $k$-star instance equals `SimpleGraph.starGraph .whale`. -/
theorem conflictGraph_kStarInstance_eq_starGraph (P : WhaleFishPartition E k) (ε : ℝ)
    (hε : 0 < ε) :
    (kStarInstance P ε hε).conflictGraph = SimpleGraph.starGraph WhaleFishBid.whale :=
  conflictGraph_whaleFishInstance_eq_starGraph P (1 + ε) 1 (by linarith) zero_lt_one

/-- Every item in a $k$-star instance has constant bid density `d(e) = 2`. -/
theorem bidDensity_kStarInstance (P : WhaleFishPartition E k) (ε : ℝ) (hε : 0 < ε) (e : E) :
    (kStarInstance P ε hε).bidDensity e = 2 :=
  bidDensity_whaleFishInstance P (1 + ε) 1 (by linarith) zero_lt_one e

/-- Exact characterization of feasible allocations in a whale-fish trap: a bid set `S` is feasible
iff either `S = {whale}` or `S` contains no whale bid (`whale ∉ S`). -/
theorem isFeasible_whaleFishInstance_iff (P : WhaleFishPartition E k) (vw vf : ℝ)
    (hvw : 0 < vw) (hvf : 0 < vf) (S : Finset (WhaleFishBid k)) :
    (whaleFishInstance P vw vf hvw hvf).IsFeasible S ↔
      S = {WhaleFishBid.whale} ∨ WhaleFishBid.whale ∉ S := by
  rw [(whaleFishInstance P vw vf hvw hvf).isFeasible_iff_isIndepSet_of_isUnitInstance
      (whaleFishInstance_isUnitInstance P vw vf hvw hvf),
    conflictGraph_whaleFishInstance_eq_starGraph]
  constructor
  · intro hInd
    by_cases hw : WhaleFishBid.whale ∈ S
    · left
      ext b
      simp only [Finset.mem_singleton]
      constructor
      · intro hb
        by_contra hne
        exact hInd hw hb (Ne.symm hne) (SimpleGraph.starGraph_center_adj (Ne.symm hne))
      · rintro rfl
        exact hw
    · exact Or.inr hw
  · rintro (rfl | hnot)
    · simp [SimpleGraph.IsIndepSet]
    · intro a ha b hb hne hadj
      rw [SimpleGraph.starGraph_adj] at hadj
      rcases hadj.2 with rfl | rfl
      · exact hnot ha
      · exact hnot hb

/-- Welfare of all `k` fish bids equals `k * vf`. -/
theorem welfare_allFish_whaleFishInstance (P : WhaleFishPartition E k) (vw vf : ℝ)
    (hvw : 0 < vw) (hvf : 0 < vf) :
    (whaleFishInstance P vw vf hvw hvf).welfare (WhaleFishBid.allFish k) = (k : ℝ) * vf := by
  rw [WDPInstance.welfare_eq_sum]
  have hconst :
      ∀ b ∈ WhaleFishBid.allFish k, (whaleFishInstance P vw vf hvw hvf).value b = vf := by
    intro b hb
    obtain ⟨i, rfl⟩ := WhaleFishBid.mem_allFish_iff.mp hb
    rfl
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, WhaleFishBid.card_allFish, nsmul_eq_mul]

/-- Whenever `vf < vw`, greedy-by-value selects `{whale}` (and no fish) under **every** valid
decreasing-value ordering `order` (`main.tex:714-716`). -/
theorem greedySelect_whaleFishInstance (P : WhaleFishPartition E k) {vw vf : ℝ}
    (hvw : 0 < vw) (hvf : 0 < vf) (hgt : vf < vw) {order : List (WhaleFishBid k)}
    (hord : (whaleFishInstance P vw vf hvw hvf).IsDecreasingValueOrder order) :
    (whaleFishInstance P vw vf hvw hvf).greedySelect order = {WhaleFishBid.whale} := by
  set I := whaleFishInstance P vw vf hvw hvf
  have hmax : ∀ b : WhaleFishBid k, b ≠ WhaleFishBid.whale → I.value b < I.value .whale := by
    intro b hne
    cases b with
    | whale => exact absurd rfl hne
    | fish _ => exact hgt
  obtain ⟨rest, rfl, _, hrest⟩ := hord.head_eq_of_strict_max hmax
  rw [I.greedySelect_cons]
  have hwFeas : I.IsFeasible (insert WhaleFishBid.whale ∅) := by
    exact (isFeasible_whaleFishInstance_iff P vw vf hvw hvf {WhaleFishBid.whale}).mpr (Or.inl rfl)
  rw [I.greedyStep_of_feasible hwFeas]
  change rest.foldl I.greedyStep {WhaleFishBid.whale} = {WhaleFishBid.whale}
  refine I.foldl_greedyStep_eq_of_forall_infeasible rest {WhaleFishBid.whale} fun b hb hfeas ↦ ?_
  have hne : b ≠ WhaleFishBid.whale := hrest b hb
  rcases (isFeasible_whaleFishInstance_iff P vw vf hvw hvf _).mp hfeas with heq | hnot
  · have hbmem : b ∈ ({WhaleFishBid.whale} : Finset (WhaleFishBid k)) := by
      rw [← heq]
      exact Finset.mem_insert_self b {WhaleFishBid.whale}
    exact hne (Finset.mem_singleton.mp hbmem)
  · exact hnot (Finset.mem_insert_of_mem (Finset.mem_singleton_self WhaleFishBid.whale))

/-- Exact optimal WDP welfare of any whale-fish trap for all `k : ℕ`, `vw > 0`, `vf > 0`:
`optWDP = max vw (k * vf)`. -/
theorem optWDP_whaleFishInstance_eq_max (P : WhaleFishPartition E k) (vw vf : ℝ)
    (hvw : 0 < vw) (hvf : 0 < vf) :
    (whaleFishInstance P vw vf hvw hvf).optWDP = max vw ((k : ℝ) * vf) := by
  set I := whaleFishInstance P vw vf hvw hvf
  have hwFeas : I.IsFeasible {WhaleFishBid.whale} :=
    (isFeasible_whaleFishInstance_iff P vw vf hvw hvf {WhaleFishBid.whale}).mpr (Or.inl rfl)
  have hfFeas : I.IsFeasible (WhaleFishBid.allFish k) :=
    (isFeasible_whaleFishInstance_iff P vw vf hvw hvf (WhaleFishBid.allFish k)).mpr
      (Or.inr (WhaleFishBid.whale_notMem_allFish k))
  apply le_antisymm
  · obtain ⟨S, hSopt, hSeq⟩ := I.exists_isOptimalWDP
    rw [← hSeq]
    rcases (isFeasible_whaleFishInstance_iff P vw vf hvw hvf S).mp hSopt.feasible with rfl | hnot
    · rw [I.welfare_singleton]
      exact le_max_left vw ((k : ℝ) * vf)
    · have hsub : S ⊆ WhaleFishBid.allFish k :=
        WhaleFishBid.subset_allFish_iff_whale_notMem.mpr hnot
      have hle : I.welfare S ≤ (k : ℝ) * vf := by
        simpa [I, welfare_allFish_whaleFishInstance P vw vf hvw hvf] using I.welfare_mono hsub
      exact hle.trans (le_max_right vw ((k : ℝ) * vf))
  · refine max_le ?_ ?_
    · have hle := I.welfare_le_optWDP hwFeas
      rw [I.welfare_singleton] at hle
      exact hle
    · have hle := I.welfare_le_optWDP hfFeas
      rw [welfare_allFish_whaleFishInstance P vw vf hvw hvf] at hle
      exact hle

/-- When `vw ≤ k * vf`, accepting all `k` fish bids is an optimal WDP allocation with welfare
`k * vf`. -/
theorem isOptimalWDP_allFish_whaleFishInstance (P : WhaleFishPartition E k) {vw vf : ℝ}
    (hvw : 0 < vw) (hvf : 0 < vf) (hle : vw ≤ (k : ℝ) * vf) :
    (whaleFishInstance P vw vf hvw hvf).IsOptimalWDP (WhaleFishBid.allFish k) ∧
      (whaleFishInstance P vw vf hvw hvf).optWDP = (k : ℝ) * vf := by
  have hopt : (whaleFishInstance P vw vf hvw hvf).optWDP = (k : ℝ) * vf := by
    rw [optWDP_whaleFishInstance_eq_max, max_eq_right hle]
  refine ⟨?_, hopt⟩
  rw [(whaleFishInstance P vw vf hvw hvf).isOptimalWDP_iff_isFeasible_and_welfare_eq]
  refine ⟨(isFeasible_whaleFishInstance_iff P vw vf hvw hvf _).mpr
      (Or.inr (WhaleFishBid.whale_notMem_allFish k)), ?_⟩
  rw [welfare_allFish_whaleFishInstance, hopt]

/-- Parameterized whale-fish trap competitive ratio and optimality gap (`main.tex:219`): for any
`0 < vf < vw ≤ k * vf` and any valid decreasing-value ordering `order`, greedy attains ratio
`vw / (k * vf)` and optimality gap `1 - vw / (k * vf)`. -/
theorem greedyRatio_whaleFishInstance (P : WhaleFishPartition E k) {vw vf : ℝ}
    (hvw : 0 < vw) (hvf : 0 < vf) (hgt : vf < vw) (hle : vw ≤ (k : ℝ) * vf)
    {order : List (WhaleFishBid k)}
    (hord : (whaleFishInstance P vw vf hvw hvf).IsDecreasingValueOrder order) :
    (whaleFishInstance P vw vf hvw hvf).greedyRatio order = vw / ((k : ℝ) * vf) ∧
      (whaleFishInstance P vw vf hvw hvf).greedyOptGap order = 1 - vw / ((k : ℝ) * vf) := by
  have hgr := greedySelect_whaleFishInstance P hvw hvf hgt hord
  have hopt := (isOptimalWDP_allFish_whaleFishInstance P hvw hvf hle).2
  have hratio :
      (whaleFishInstance P vw vf hvw hvf).greedyRatio order = vw / ((k : ℝ) * vf) := by
    rw [WDPInstance.greedyRatio_eq_div, hgr, WDPInstance.welfare_singleton, hopt]
    rfl
  exact ⟨hratio, by rw [WDPInstance.greedyOptGap_eq_sub, hratio]⟩

/-! ### Theorem 1: Greedy Competitive Ratio on $k$-Star Instances (`thm:greedy_ratio`) -/

/-- **Theorem 1 (Greedy Competitive Ratio on $k$-Star Instances, `thm:greedy_ratio`,
`main.tex:210-217`, `main.tex:713-718`)**: on any $k$-star WDP instance $\mathcal{I}_k(\epsilon)$
with `0 < ε` and `1 + ε ≤ k` (entailing `2 ≤ k`), under every valid decreasing-value ordering
`order`, greedy selects `{b_W}` with welfare `1 + ε`, optimal selects all `k` fish with welfare
`k`, and the greedy competitive ratio equals `(1 + ε) / k`. -/
theorem greedy_competitive_ratio_kStar (P : WhaleFishPartition E k) {ε : ℝ}
    (hε : 0 < ε) (hle : 1 + ε ≤ (k : ℝ)) {order : List (WhaleFishBid k)}
    (hord : (kStarInstance P ε hε).IsDecreasingValueOrder order) :
    (kStarInstance P ε hε).greedySelect order = {WhaleFishBid.whale} ∧
      (kStarInstance P ε hε).welfare ((kStarInstance P ε hε).greedySelect order) = 1 + ε ∧
      (kStarInstance P ε hε).IsOptimalWDP (WhaleFishBid.allFish k) ∧
      (kStarInstance P ε hε).optWDP = (k : ℝ) ∧
      (kStarInstance P ε hε).greedyRatio order = (1 + ε) / (k : ℝ) := by
  have hgt : (1 : ℝ) < 1 + ε := by linarith
  have hle' : 1 + ε ≤ (k : ℝ) * 1 := by simpa using hle
  have hgr : (kStarInstance P ε hε).greedySelect order = {WhaleFishBid.whale} :=
    greedySelect_whaleFishInstance P (by linarith) zero_lt_one hgt hord
  obtain ⟨hoptAlloc, hoptVal⟩ :=
    isOptimalWDP_allFish_whaleFishInstance P (by linarith) zero_lt_one hle'
  have hoptVal' : (kStarInstance P ε hε).optWDP = (k : ℝ) := by
    simpa [kStarInstance] using hoptVal
  have hratio : (kStarInstance P ε hε).greedyRatio order = (1 + ε) / (k : ℝ) := by
    simpa [kStarInstance] using
      (greedyRatio_whaleFishInstance P (by linarith) zero_lt_one hgt hle' hord).1
  refine ⟨hgr, ?_, hoptAlloc, hoptVal', hratio⟩
  rw [hgr, WDPInstance.welfare_singleton]
  rfl

/-- Order-independent limit $\rho_{\mathrm{greedy}}(\mathcal{I}_k(\epsilon)) \to 1/k$ as
$\epsilon \to 0^+$ for every $k \ge 2$ (`thm:greedy_ratio`, `main.tex:215`). -/
theorem tendsto_greedyRatio_kStar (hk : 2 ≤ k) (P : WhaleFishPartition E k) :
    ∀ η > 0, ∃ δ > 0, ∀ (ε : ℝ) (hε : 0 < ε), ε < δ →
      ∀ order : List (WhaleFishBid k),
        (kStarInstance P ε hε).IsDecreasingValueOrder order →
        |(kStarInstance P ε hε).greedyRatio order - 1 / (k : ℝ)| < η := by
  intro η hη
  have hk_pos : (0 : ℝ) < (k : ℝ) := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hk_ge_two : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  refine ⟨min 1 ((k : ℝ) * η), lt_min zero_lt_one (mul_pos hk_pos hη), ?_⟩
  intro ε hε hlt order hord
  have hε1 : ε < 1 := lt_of_lt_of_le hlt (min_le_left _ _)
  have hεη : ε < (k : ℝ) * η := lt_of_lt_of_le hlt (min_le_right _ _)
  have hle : 1 + ε ≤ (k : ℝ) := by linarith
  have hratio := (greedy_competitive_ratio_kStar P hε hle hord).2.2.2.2
  rw [hratio]
  have hdiff : (1 + ε) / (k : ℝ) - 1 / (k : ℝ) = ε / (k : ℝ) := by
    field_simp
    ring
  rw [hdiff, abs_of_pos (div_pos hε hk_pos)]
  exact (div_lt_iff₀ hk_pos).mpr (by linarith)

/-- Topological `Filter.Tendsto` form of $\rho_{\mathrm{greedy}}(\mathcal{I}_k(\epsilon)) \to 1/k$
as $\epsilon \to 0^+$ along canonical decreasing-value orderings (`main.tex:215`). -/
theorem tendsto_canonicalGreedyRatio_kStar (hk : 2 ≤ k) (P : WhaleFishPartition E k) :
    Filter.Tendsto
      (fun ε : Set.Ioi (0 : ℝ) ↦
        (kStarInstance P ε.1 ε.2).greedyRatio (kStarInstance P ε.1 ε.2).canonicalOrder)
      (Filter.comap Subtype.val (nhdsWithin 0 (Set.Ioi 0)))
      (nhds (1 / (k : ℝ))) := by
  rw [Metric.tendsto_nhds]
  intro η hη
  obtain ⟨δ, hδ, hclose⟩ := tendsto_greedyRatio_kStar hk P η hη
  have hmem : Metric.ball (0 : ℝ) δ ∩ Set.Ioi (0 : ℝ) ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
    Filter.inter_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 hδ)) self_mem_nhdsWithin
  refine Filter.mem_of_superset (Filter.preimage_mem_comap hmem) ?_
  rintro ⟨ε, hε⟩ ⟨hball, _⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε] at hball
  simp only [Set.mem_ofPred_eq, Real.dist_eq]
  exact hclose ε hε hball _ (kStarInstance P ε hε).isDecreasingValueOrder_canonicalOrder

/-- Unbounded greedy failure (`main.tex:719`, "For any $\delta > 0$, choose $k > 1/\delta$"):
for every $\delta > 0$, there exists a $k$-star WDP instance with $k \ge 2$ and $\epsilon > 0$
on which every valid decreasing-value greedy run achieves competitive ratio strictly below
$\delta$. -/
theorem exists_kStar_greedyRatio_lt {δ : ℝ} (hδ : 0 < δ) :
    ∃ (k : ℕ) (ε : ℝ) (hε : 0 < ε),
      2 ≤ k ∧
        ∀ order : List (WhaleFishBid k),
          (kStarInstance (WhaleFishPartition.finSingletonPartition k) ε hε).IsDecreasingValueOrder
            order →
          (kStarInstance (WhaleFishPartition.finSingletonPartition k) ε hε).greedyRatio order <
            δ := by
  obtain ⟨n, hn⟩ := exists_nat_gt (2 / δ)
  let k : ℕ := max n 2
  have hk2 : 2 ≤ k := le_max_right n 2
  have hkn : (n : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_max_left n 2
  have hkgt : 2 / δ < (k : ℝ) := lt_of_lt_of_le hn hkn
  have hkpos : (0 : ℝ) < (k : ℝ) := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    linarith
  refine ⟨k, 1 / 2, by norm_num, hk2, fun order hord ↦ ?_⟩
  have hle : 1 + (1 / 2 : ℝ) ≤ (k : ℝ) := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    linarith
  have hratio :=
    (greedy_competitive_ratio_kStar (WhaleFishPartition.finSingletonPartition k)
      (by norm_num) hle hord).2.2.2.2
  rw [hratio, div_lt_iff₀ hkpos]
  have h2lt : 2 < δ * (k : ℝ) := (div_lt_iff₀ hδ).mp hkgt |> fun h ↦ by linarith
  linarith

/-! ### Formalization Note Counterexample for `thm:greedy_ratio` (`main.tex:210-217`) -/

/-- Counterexample showing that without the parameter regime `1 + ε ≤ k` (stated at
`main.tex:219` as `k v_f > v_w > v_f`), Theorem 1's exact formula `optWDP = k` and
`greedyRatio = (1 + ε) / k` fails: for `k = 2` and `ε = 2`, the whale bid alone is optimal
(`optWDP = 3 ≠ 2`) and greedy achieves ratio `1 ≠ 3 / 2`. -/
theorem kStar_large_eps_counterexample :
    (kStarInstance (WhaleFishPartition.finSingletonPartition 2) 2 (by norm_num)).optWDP = 3 ∧
      (kStarInstance (WhaleFishPartition.finSingletonPartition 2) 2 (by norm_num)).optWDP ≠
        (2 : ℝ) ∧
      ∀ order : List (WhaleFishBid 2),
        (kStarInstance (WhaleFishPartition.finSingletonPartition 2) 2
          (by norm_num)).IsDecreasingValueOrder order →
        (kStarInstance (WhaleFishPartition.finSingletonPartition 2) 2
          (by norm_num)).greedyRatio order = 1 ∧
        (kStarInstance (WhaleFishPartition.finSingletonPartition 2) 2
          (by norm_num)).greedyRatio order ≠ (1 + 2 : ℝ) / (2 : ℝ) := by
  set I := kStarInstance (WhaleFishPartition.finSingletonPartition 2) 2 (by norm_num)
  have hopt : I.optWDP = 3 := by
    have hmax :=
      optWDP_whaleFishInstance_eq_max (WhaleFishPartition.finSingletonPartition 2) 3 1
        (by norm_num) zero_lt_one
    have hI : I = whaleFishInstance (WhaleFishPartition.finSingletonPartition 2) 3 1
        (by norm_num) zero_lt_one := by
      unfold I kStarInstance
      congr 1
      norm_num
    rw [hI, hmax]
    norm_num
  refine ⟨hopt, by rw [hopt]; norm_num, fun order hord ↦ ?_⟩
  have hgr : I.greedySelect order = {WhaleFishBid.whale} :=
    greedySelect_whaleFishInstance (WhaleFishPartition.finSingletonPartition 2)
      (by norm_num) zero_lt_one (by norm_num) hord
  have hratio : I.greedyRatio order = 1 := by
    rw [WDPInstance.greedyRatio_eq_div, hgr, WDPInstance.welfare_singleton, hopt]
    change (1 + 2 : ℝ) / 3 = 1
    norm_num
  exact ⟨hratio, by rw [hratio]; norm_num⟩

end WhaleFishTrap

end Papers.arxiv_2602_14772
