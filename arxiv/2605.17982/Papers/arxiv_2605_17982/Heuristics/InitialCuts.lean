module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bilge Varol, Tınaz Ekim, Kübra Tanınmış,
   "A Benders Decomposition Approach for the k-Defensive Domination Problem", arXiv:2605.17982,
   https://arxiv.org/abs/2605.17982. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_17982.Formulation
public import PaperLib.Combinatorics.Domination.Defensive
public import PaperLib.Combinatorics.Domination.Independent

/-!
# Initial Master Lower Bound and Algorithm 1 MIS-Based Initial Cuts

Formalization of Section 4 (zero initial master-problem lower bound) and Section 4.1 (Algorithm 1
MIS-based initial feasibility cut generation, cut count bound, validity, and strict LP bound
improvement) of Bilge Varol, Tınaz Ekim, and Kübra Tanınmış, *"A Benders Decomposition Approach for
the k-Defensive Domination Problem"* (`arXiv:2605.17982`), verified under standard Lean axioms.

## Main declarations

- **Zero initial MP lower bound**: `Papers.«arxiv-2605.17982».IsBinaryVec`,
  `Papers.«arxiv-2605.17982».IsUnitBoxVec`,
  `Papers.«arxiv-2605.17982».isLeast_kddObjective_initialMPIP`,
  `Papers.«arxiv-2605.17982».isLeast_kddObjective_initialMPLP`,
  `Papers.«arxiv-2605.17982».sInf_initialMPIP_eq_zero`,
  `Papers.«arxiv-2605.17982».sInf_initialMPLP_eq_zero`,
  `Papers.«arxiv-2605.17982».initialMP_zero_lt_kDefDomNumber`.
- **Algorithm 1 (MIS-based initial cuts)**: `Papers.«arxiv-2605.17982».greedyMIS`,
  `Papers.«arxiv-2605.17982».greedyMIS_isIndepSet`,
  `Papers.«arxiv-2605.17982».greedyMIS_isIndepDominatingSet`,
  `Papers.«arxiv-2605.17982».greedyMIS_maximal_isIndepSet`,
  `Papers.«arxiv-2605.17982».greedyMIS_nonempty`,
  `Papers.«arxiv-2605.17982».expandAttackFromSeed`,
  `Papers.«arxiv-2605.17982».expandAttackFromSeed_isIndepSet`,
  `Papers.«arxiv-2605.17982».expandAttackFromSeed_card_le`,
  `Papers.«arxiv-2605.17982».one_le_card_expandAttackFromSeed`,
  `Papers.«arxiv-2605.17982».misInitialCutAttacks`,
  `Papers.«arxiv-2605.17982».isIndepSet_of_mem_misInitialCutAttacks`,
  `Papers.«arxiv-2605.17982».card_bounds_of_mem_misInitialCutAttacks`,
  `Papers.«arxiv-2605.17982».card_misInitialCutAttacks_le`,
  `Papers.«arxiv-2605.17982».misInitialCutAttacks_nonempty`,
  `Papers.«arxiv-2605.17982».hallCut_sound_of_isKDefensiveDominatingSet`,
  `Papers.«arxiv-2605.17982».misInitialCut_valid`,
  `Papers.«arxiv-2605.17982».IsLPWithCutsFeasible`,
  `Papers.«arxiv-2605.17982».one_le_kddObjective_of_isLPWithCutsFeasible_misInitial`,
  `Papers.«arxiv-2605.17982».one_le_sInf_lpWithCuts_misInitial`,
  `Papers.«arxiv-2605.17982».isLeast_lpWithCuts_misInitial_bot`,
  `Papers.«arxiv-2605.17982».isLeast_lpWithCuts_misInitial_pathGraph_four_two`.

## Source correspondence

- `arXiv:2605.17982`, Section 4 (`\label{section:heuristics}`): zero initial master lower bound.
- `arXiv:2605.17982`, Section 4.1 (`\label{section:heuristic1}`, `\label{alg:mis-initial-cuts}`):
  MIS-based initial cut generation heuristic.
-/

@[expose] public section

namespace Papers.arxiv_2605_17982

/-! ### 1. Zero Initial Master-Problem Lower Bound -/

section InitialMPLowerBound

variable {V : Type*}

/-- Binary `{0, 1}` integrality constraint for master-problem defender variables `x : V → ℝ`. -/
def IsBinaryVec (x : V → ℝ) : Prop := ∀ i : V, x i = 0 ∨ x i = 1

lemma isBinaryVec_def (x : V → ℝ) : IsBinaryVec x = (∀ i : V, x i = 0 ∨ x i = 1) := rfl

@[simp, grind =]
lemma isBinaryVec_iff {x : V → ℝ} : IsBinaryVec x ↔ ∀ i : V, x i = 0 ∨ x i = 1 := Iff.rfl

lemma isBinaryVec_zero : IsBinaryVec (0 : V → ℝ) := fun _ ↦ Or.inl rfl

lemma isBinaryVec_defenderIndicator [DecidableEq V] (D : Finset V) :
    IsBinaryVec (defenderIndicator D) := defenderIndicator_eq_zero_or_one D

/-- Unit-box `[0, 1]` LP-relaxation bounds for master-problem defender variables `x : V → ℝ`. -/
def IsUnitBoxVec (x : V → ℝ) : Prop := ∀ i : V, 0 ≤ x i ∧ x i ≤ 1

lemma isUnitBoxVec_def (x : V → ℝ) : IsUnitBoxVec x = (∀ i : V, 0 ≤ x i ∧ x i ≤ 1) := rfl

@[simp, grind =]
lemma isUnitBoxVec_iff {x : V → ℝ} : IsUnitBoxVec x ↔ ∀ i : V, 0 ≤ x i ∧ x i ≤ 1 := Iff.rfl

lemma isUnitBoxVec_zero : IsUnitBoxVec (0 : V → ℝ) := fun _ ↦ ⟨le_rfl, zero_le_one⟩

lemma isUnitBoxVec_one : IsUnitBoxVec (fun _ : V ↦ (1 : ℝ)) := fun _ ↦ ⟨zero_le_one, le_rfl⟩

lemma IsBinaryVec.isUnitBoxVec {x : V → ℝ} (hx : IsBinaryVec x) : IsUnitBoxVec x := fun i ↦ by
  rcases hx i with h0 | h1 <;> [rw [h0]; rw [h1]] <;> norm_num

/-- Without feasibility cuts, the master-problem IP is minimized at `x = 0` with objective `0`. -/
theorem isLeast_kddObjective_initialMPIP [Fintype V] :
    IsLeast { obj : ℝ | ∃ x : V → ℝ, IsBinaryVec x ∧ kddObjective x = obj } 0 :=
  ⟨⟨0, isBinaryVec_zero, by simp⟩, fun _ ⟨_, hx, h⟩ ↦
    h ▸ (by rw [kddObjective_def]; exact Finset.sum_nonneg fun i _ ↦ (hx.isUnitBoxVec i).1)⟩

/-- Without feasibility cuts, the master-problem LP relaxation is minimized at `x = 0` with
objective `0`. -/
theorem isLeast_kddObjective_initialMPLP [Fintype V] :
    IsLeast { obj : ℝ | ∃ x : V → ℝ, IsUnitBoxVec x ∧ kddObjective x = obj } 0 :=
  ⟨⟨0, isUnitBoxVec_zero, by simp⟩, fun _ ⟨_, hx, h⟩ ↦
    h ▸ (by rw [kddObjective_def]; exact Finset.sum_nonneg fun i _ ↦ (hx i).1)⟩

/-- Infimum of the master-problem IP without feasibility cuts equals `0`. -/
theorem sInf_initialMPIP_eq_zero [Fintype V] :
    sInf { obj : ℝ | ∃ x : V → ℝ, IsBinaryVec x ∧ kddObjective x = obj } = 0 :=
  isLeast_kddObjective_initialMPIP.csInf_eq

/-- Infimum of the master-problem LP relaxation without feasibility cuts equals `0`. -/
theorem sInf_initialMPLP_eq_zero [Fintype V] :
    sInf { obj : ℝ | ∃ x : V → ℝ, IsUnitBoxVec x ∧ kddObjective x = obj } = 0 :=
  isLeast_kddObjective_initialMPLP.csInf_eq

/-- For `0 < k ≤ Fintype.card V`, `G.kDefDomNumber k ≥ k > 0`, strictly beating `0`. -/
theorem initialMP_zero_lt_kDefDomNumber [Fintype V] (G : SimpleGraph V) {k : ℕ}
    (hkpos : 0 < k) (hkcard : k ≤ Fintype.card V) :
    (k : ℝ) ≤ (G.kDefDomNumber k : ℝ) ∧ (0 : ℝ) < (G.kDefDomNumber k : ℝ) :=
  let hreal : (k : ℝ) ≤ (G.kDefDomNumber k : ℝ) :=
    Nat.cast_le.mpr (G.le_kDefDomNumber_of_le_card hkcard)
  ⟨hreal, (Nat.cast_pos (α := ℝ) |>.mpr hkpos).trans_le hreal⟩

end InitialMPLowerBound

/-! ### 2. Algorithm 1: MIS-Based Initial Cut Generation -/

section MISInitialCuts

variable {V : Type*}

lemma card_closedNeighborFinset_eq_degree_add_one [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (G.closedNeighborFinset v).card = G.degree v + 1 := by
  rw [G.closedNeighborFinset_def v, Finset.card_insert_of_notMem (G.notMem_neighborFinset_self v),
    G.card_neighborFinset_eq_degree v]

lemma filter_not_adj_eq_univ_sdiff_finsetClosedNeighborFinset [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    (Finset.univ.filter fun v ↦ v ∉ S ∧ ∀ u ∈ S, ¬ G.Adj u v) =
      Finset.univ \ G.finsetClosedNeighborFinset S := by
  ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
    SimpleGraph.mem_finsetClosedNeighborFinset, not_or, not_exists, not_and]

/-- Deterministically select a vertex in `cand` minimizing `G.degree v`, breaking ties by the
linear order on `V`. -/
def chooseMinDegVertex [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (cand : Finset V) : Option V :=
  if h : cand.Nonempty then
    let minDeg := (cand.image fun v ↦ G.degree v).min' (h.image fun v ↦ G.degree v)
    let best := cand.filter fun v ↦ G.degree v = minDeg
    have hbest : best.Nonempty := by
      obtain ⟨v, hv, hdeg⟩ := Finset.mem_image.mp (Finset.min'_mem _ (h.image fun v ↦ G.degree v))
      exact ⟨v, Finset.mem_filter.mpr ⟨hv, hdeg⟩⟩
    some (best.min' hbest)
  else none

private lemma chooseMinDegVertex_eq_none_iff [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (cand : Finset V) : chooseMinDegVertex G cand = none ↔ cand = ∅ := by
  unfold chooseMinDegVertex; split_ifs with h
  · simp [Finset.nonempty_iff_ne_empty.mp h]
  · exact iff_of_true rfl (Finset.not_nonempty_iff_eq_empty.mp h)

private lemma chooseMinDegVertex_eq_some_spec [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {cand : Finset V} {v : V} (hv : chooseMinDegVertex G cand = some v) :
    v ∈ cand ∧ (∀ w ∈ cand, G.degree v ≤ G.degree w) ∧
      (∀ w ∈ cand, (G.closedNeighborFinset v).card ≤ (G.closedNeighborFinset w).card) := by
  unfold chooseMinDegVertex at hv; split_ifs at hv with h
  let minDeg := (cand.image fun u ↦ G.degree u).min' (h.image fun u ↦ G.degree u)
  let best := cand.filter fun u ↦ G.degree u = minDeg
  have hbest : best.Nonempty := by
    obtain ⟨u, hu, hdeg⟩ := Finset.mem_image.mp (Finset.min'_mem _ (h.image fun u ↦ G.degree u))
    exact ⟨u, Finset.mem_filter.mpr ⟨hu, hdeg⟩⟩
  have hv_best : v ∈ best := Option.some.inj hv ▸ Finset.min'_mem best hbest
  have hmin : ∀ w ∈ cand, G.degree v ≤ G.degree w := fun w hw ↦ by
    rw [(Finset.mem_filter.mp hv_best).2]
    exact Finset.min'_le _ _ (Finset.mem_image_of_mem (fun u ↦ G.degree u) hw)
  refine ⟨(Finset.mem_filter.mp hv_best).1, hmin, fun w hw ↦ ?_⟩
  rw [card_closedNeighborFinset_eq_degree_add_one, card_closedNeighborFinset_eq_degree_add_one]
  exact Nat.add_le_add_right (hmin w hw) 1

/-- Bounded greedy low-degree independent-set extension loop shared by `greedyMIS` and
`expandAttackFromSeed`. -/
def greedyExpandAux [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ℕ → Finset V → Finset V
  | 0, acc => acc
  | n + 1, acc =>
    match chooseMinDegVertex G (Finset.univ.filter fun v ↦ v ∉ acc ∧ ∀ u ∈ acc, ¬ G.Adj u v) with
    | none => acc
    | some v => greedyExpandAux G n (insert v acc)

/-- Greedy minimum-degree-first maximal independent set. -/
def greedyMIS [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj] : Finset V :=
  greedyExpandAux G (Fintype.card V) ∅

/-- Greedy independent attack-scenario construction starting from seed `s` up to size `t`. -/
def expandAttackFromSeed [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : V) : ℕ → Finset V
  | 0 => ∅
  | n + 1 => greedyExpandAux G n {s}

@[simp] lemma expandAttackFromSeed_zero [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (s : V) : expandAttackFromSeed G s 0 = ∅ := rfl

@[simp] lemma expandAttackFromSeed_one [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (s : V) : expandAttackFromSeed G s 1 = {s} := rfl

private lemma isIndepSet_insert_of_notMem [DecidableEq V] (G : SimpleGraph V)
    {S : Finset V} (hS : G.IsIndepSet (S : Set V)) {v : V}
    (hv : v ∉ S ∧ ∀ u ∈ S, ¬ G.Adj u v) :
    G.IsIndepSet ((insert v S : Finset V) : Set V) := by
  rintro a ha b hb hab hadj; rw [Finset.coe_insert, Set.mem_insert_iff] at ha hb
  rcases ha with rfl | haS <;> rcases hb with rfl | hbS
  · exact hab rfl
  · exact hv.2 b hbS hadj.symm
  · exact hv.2 a haS hadj
  · exact hS haS hbS hab hadj

private lemma greedyExpandAux_spec [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    ∀ (n : ℕ) (acc : Finset V), G.IsIndepSet (acc : Set V) →
      acc ⊆ greedyExpandAux G n acc ∧ G.IsIndepSet (greedyExpandAux G n acc : Set V) ∧
        (greedyExpandAux G n acc).card ≤ acc.card + n ∧
        ((Finset.univ \ G.finsetClosedNeighborFinset acc).card ≤ n →
          G.finsetClosedNeighborFinset (greedyExpandAux G n acc) = Finset.univ)
  | 0, acc, hacc => ⟨Finset.Subset.rfl, hacc, by simp [greedyExpandAux], fun hcard ↦ by
      rw [greedyExpandAux]
      exact Finset.eq_univ_iff_forall.mpr fun x ↦
        Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard))
          (Finset.mem_univ x)⟩
  | n + 1, acc, hacc => by
    rw [greedyExpandAux]
    set cand := Finset.univ.filter fun v ↦ v ∉ acc ∧ ∀ u ∈ acc, ¬ G.Adj u v
    have hcand_eq : cand = Finset.univ \ G.finsetClosedNeighborFinset acc :=
      filter_not_adj_eq_univ_sdiff_finsetClosedNeighborFinset G acc
    cases hpick : chooseMinDegVertex G cand with
    | none =>
      dsimp only
      refine ⟨Finset.Subset.rfl, hacc, Nat.le_add_right acc.card (n + 1), fun _ ↦ ?_⟩
      have hempty := (chooseMinDegVertex_eq_none_iff G cand).mp hpick
      rw [hcand_eq] at hempty
      exact Finset.eq_univ_iff_forall.mpr fun x ↦
        (Finset.sdiff_eq_empty_iff_subset.mp hempty) (Finset.mem_univ x)
    | some v =>
      dsimp only
      have hv_cand : v ∈ cand := (chooseMinDegVertex_eq_some_spec G hpick).1
      have hv_cond : v ∉ acc ∧ ∀ u ∈ acc, ¬ G.Adj u v := (Finset.mem_filter.mp hv_cand).2
      obtain ⟨hsub, hind, hcard, hdom⟩ :=
        greedyExpandAux_spec G n (insert v acc) (isIndepSet_insert_of_notMem G hacc hv_cond)
      refine ⟨(Finset.subset_insert v acc).trans hsub, hind, ?_, fun hle ↦ hdom ?_⟩
      · rw [Finset.card_insert_of_notMem hv_cond.1] at hcard; omega
      · have hsub_erase :
            Finset.univ \ G.finsetClosedNeighborFinset (insert v acc) ⊆ cand.erase v := by
          intro w hw
          rw [Finset.mem_sdiff, SimpleGraph.mem_finsetClosedNeighborFinset,
            not_or, not_exists] at hw
          simp only [not_and] at hw
          refine Finset.mem_erase.mpr
            ⟨fun hweq ↦ hw.2.1 (hweq.symm ▸ Finset.mem_insert_self v _), ?_⟩
          rw [hcand_eq, Finset.mem_sdiff, SimpleGraph.mem_finsetClosedNeighborFinset, not_or,
            not_exists]
          simp only [not_and]
          exact ⟨Finset.mem_univ w, fun hmem ↦ hw.2.1 (Finset.mem_insert_of_mem hmem),
            fun u hu ↦ hw.2.2 u (Finset.mem_insert_of_mem hu)⟩
        have h1 := Finset.card_le_card hsub_erase
        have h2 := Finset.card_erase_of_mem hv_cand
        rw [hcand_eq] at h1 h2; omega

/-- `greedyMIS G` is an independent set of `G`. -/
theorem greedyMIS_isIndepSet [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : G.IsIndepSet (greedyMIS G : Set V) :=
  (greedyExpandAux_spec G (Fintype.card V) ∅ (by simp)).2.1

/-- `greedyMIS G` is an independent dominating set of `G`. -/
theorem greedyMIS_isIndepDominatingSet [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : G.IsIndepDominatingSet (greedyMIS G : Set V) := by
  have hspec := greedyExpandAux_spec G (Fintype.card V) ∅ (by simp)
  rw [SimpleGraph.isIndepDominatingSet_iff,
    SimpleGraph.isDominatingSet_coe_iff_finsetClosedNeighborFinset_eq_univ]
  exact ⟨hspec.2.1, hspec.2.2.2 (by simp [Finset.card_univ])⟩

/-- `greedyMIS G` is an inclusion-maximal independent set of `G`. -/
theorem greedyMIS_maximal_isIndepSet [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Maximal G.IsIndepSet (greedyMIS G : Set V) :=
  (G.isIndepDominatingSet_iff_maximal_isIndepSet (greedyMIS G : Set V)).mp
    (greedyMIS_isIndepDominatingSet G)

/-- Whenever `V` is nonempty, `greedyMIS G` is nonempty. -/
theorem greedyMIS_nonempty [Fintype V] [LinearOrder V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : (greedyMIS G).Nonempty := by
  by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
  have hid := greedyMIS_isIndepDominatingSet G
  rw [hempty, Finset.coe_empty, SimpleGraph.isIndepDominatingSet_empty_iff] at hid
  exact not_isEmpty_of_nonempty V hid

/-- Every attack set produced by `expandAttackFromSeed G s t` is an independent set of `G`. -/
theorem expandAttackFromSeed_isIndepSet [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (s : V) (t : ℕ) : G.IsIndepSet (expandAttackFromSeed G s t : Set V) := by
  cases t with
  | zero => simp [expandAttackFromSeed]
  | succ n => exact (greedyExpandAux_spec G n {s} (by simp)).2.1

/-- `expandAttackFromSeed G s t` has cardinality at most `t`. -/
theorem expandAttackFromSeed_card_le [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (s : V) (t : ℕ) : (expandAttackFromSeed G s t).card ≤ t := by
  cases t with
  | zero => simp [expandAttackFromSeed]
  | succ n => simpa [expandAttackFromSeed, Nat.add_comm] using
      (greedyExpandAux_spec G n {s} (by simp)).2.2.1

/-- When `1 ≤ t`, `expandAttackFromSeed G s t` contains the seed `s` and has cardinality at
least `1`. -/
theorem one_le_card_expandAttackFromSeed [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (s : V) {t : ℕ} (ht : 1 ≤ t) :
    s ∈ expandAttackFromSeed G s t ∧ 1 ≤ (expandAttackFromSeed G s t).card := by
  cases t with
  | zero => omega
  | succ n =>
    have hs := (greedyExpandAux_spec G n {s} (by simp)).1 (Finset.mem_singleton_self s)
    exact ⟨hs, Finset.card_pos.mpr ⟨s, hs⟩⟩

/-- Deduplicated collection of attack sets `A` of size `t ∈ {1, ..., k}` generated from seeds
`s ∈ greedyMIS G`. -/
def misInitialCutAttacks [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) : Finset (Finset V) :=
  (Finset.Icc 1 k).biUnion fun t ↦
    ((greedyMIS G).image fun s ↦ expandAttackFromSeed G s t).filter fun A ↦ A.card = t

lemma mem_misInitialCutAttacks_iff [Fintype V] [LinearOrder V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} {A : Finset V} :
    A ∈ misInitialCutAttacks G k ↔
      ∃ t ∈ Finset.Icc 1 k, ∃ s ∈ greedyMIS G, expandAttackFromSeed G s t = A ∧ A.card = t := by
  simp only [misInitialCutAttacks, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_image]
  exact ⟨fun ⟨t, ht, ⟨s, hs, hA⟩, hc⟩ ↦ ⟨t, ht, s, hs, hA, hc⟩,
    fun ⟨t, ht, s, hs, hA, hc⟩ ↦ ⟨t, ht, ⟨s, hs, hA⟩, hc⟩⟩

/-- Every attack set `A ∈ misInitialCutAttacks G k` is an independent set of `G`. -/
theorem isIndepSet_of_mem_misInitialCutAttacks [Fintype V] [LinearOrder V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} {A : Finset V} (hA : A ∈ misInitialCutAttacks G k) :
    G.IsIndepSet (A : Set V) :=
  let ⟨t, _, s, _, h, _⟩ := mem_misInitialCutAttacks_iff.mp hA
  h ▸ expandAttackFromSeed_isIndepSet G s t

/-- Every attack set `A ∈ misInitialCutAttacks G k` satisfies `1 ≤ A.card` and `A.card ≤ k`. -/
theorem card_bounds_of_mem_misInitialCutAttacks [Fintype V] [LinearOrder V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} {A : Finset V} (hA : A ∈ misInitialCutAttacks G k) :
    1 ≤ A.card ∧ A.card ≤ k := by
  obtain ⟨t, ht, _, _, _, hc⟩ := mem_misInitialCutAttacks_iff.mp hA
  rw [Finset.mem_Icc] at ht; omega

/-- The MIS-based initial cut generator produces at most `k * |greedyMIS G|` cuts. -/
theorem card_misInitialCutAttacks_le [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) : (misInitialCutAttacks G k).card ≤ k * (greedyMIS G).card := by
  rw [misInitialCutAttacks]
  calc ((Finset.Icc 1 k).biUnion _).card
      ≤ ∑ t ∈ Finset.Icc 1 k,
          (((greedyMIS G).image fun s ↦ expandAttackFromSeed G s t).filter (·.card = t)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _t ∈ Finset.Icc 1 k, (greedyMIS G).card :=
        Finset.sum_le_sum fun _ _ ↦ (Finset.card_filter_le _ _).trans Finset.card_image_le
    _ = k * (greedyMIS G).card := by simp

lemma singleton_mem_misInitialCutAttacks [Fintype V] [LinearOrder V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k) {s : V} (hs : s ∈ greedyMIS G) :
    ({s} : Finset V) ∈ misInitialCutAttacks G k :=
  mem_misInitialCutAttacks_iff.mpr
    ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hk⟩, s, hs, expandAttackFromSeed_one G s,
      Finset.card_singleton s⟩

/-- Whenever `V` is nonempty and `1 ≤ k`, `misInitialCutAttacks G k` contains at least one
initial cut attack set. -/
theorem misInitialCutAttacks_nonempty [Fintype V] [LinearOrder V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k) :
    (misInitialCutAttacks G k).Nonempty :=
  let ⟨s, hs⟩ := greedyMIS_nonempty G; ⟨{s}, singleton_mem_misInitialCutAttacks hk hs⟩

lemma card_le_inter_closedNeighborFinset_iff_cut [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (D A : Finset V) :
    A.card ≤ (G.finsetClosedNeighborFinset A ∩ D).card ↔
      (A.card : ℝ) ≤ ∑ i ∈ G.finsetClosedNeighborFinset A, defenderIndicator D i := by
  have hsum : ∑ i ∈ G.finsetClosedNeighborFinset A, defenderIndicator D i =
      ((G.finsetClosedNeighborFinset A ∩ D).card : ℝ) := by
    simp only [defenderIndicator_apply, Finset.sum_boole, Finset.filter_mem_eq_inter]
  rw [hsum, Nat.cast_le]

/-- **Valid Hall-cut soundness**: whenever `k ≤ Fintype.card V`, every `k`-defensive dominating
set `D` satisfies `|N[A] ∩ D| ≥ |A|` for every `A` with `|A| ≤ k`. -/
theorem hallCut_sound_of_isKDefensiveDominatingSet [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k : ℕ} (hk : k ≤ Fintype.card V) {D A : Finset V}
    (hD : G.IsKDefensiveDominatingSet k (D : Set V)) (hA : A.card ≤ k) :
    A.card ≤ (G.finsetClosedNeighborFinset A ∩ D).card ∧
      (A.card : ℝ) ≤ ∑ i ∈ G.finsetClosedNeighborFinset A, defenderIndicator D i :=
  let hh := (G.isKDefensiveDominatingSet_coe_iff_hall hk D).mp hD A hA
  ⟨hh, (card_le_inter_closedNeighborFinset_iff_cut G D A).mp hh⟩

/-- **MIS initial cut validity**: when `k ≤ Fintype.card V`, every `A ∈ misInitialCutAttacks G k`
induces a valid Hall feasibility cut for all `k`-defensive dominating sets `D`. -/
theorem misInitialCut_valid [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} (hk : k ≤ Fintype.card V) {D : Finset V}
    (hD : G.IsKDefensiveDominatingSet k (D : Set V))
    {A : Finset V} (hA : A ∈ misInitialCutAttacks G k) :
    A.card ≤ (G.finsetClosedNeighborFinset A ∩ D).card ∧
      (A.card : ℝ) ≤ ∑ i ∈ G.finsetClosedNeighborFinset A, defenderIndicator D i :=
  hallCut_sound_of_isKDefensiveDominatingSet hk hD (card_bounds_of_mem_misInitialCutAttacks hA).2

/-- Feasibility predicate for the master-problem LP relaxation augmented with Hall attack cuts. -/
def IsLPWithCutsFeasible [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (cuts : Finset (Finset V)) (x : V → ℝ) : Prop :=
  IsUnitBoxVec x ∧ ∀ A ∈ cuts, (A.card : ℝ) ≤ ∑ i ∈ G.finsetClosedNeighborFinset A, x i

lemma isLPWithCutsFeasible_def [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (cuts : Finset (Finset V)) (x : V → ℝ) :
    IsLPWithCutsFeasible G cuts x =
      (IsUnitBoxVec x ∧ ∀ A ∈ cuts, (A.card : ℝ) ≤ ∑ i ∈ G.finsetClosedNeighborFinset A, x i) :=
  rfl

@[simp, grind =] lemma isLPWithCutsFeasible_iff [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {cuts : Finset (Finset V)} {x : V → ℝ} :
    IsLPWithCutsFeasible G cuts x ↔
      IsUnitBoxVec x ∧ ∀ A ∈ cuts, (A.card : ℝ) ≤ ∑ i ∈ G.finsetClosedNeighborFinset A, x i :=
  Iff.rfl

lemma isLPWithCutsFeasible_one [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (cuts : Finset (Finset V)) : IsLPWithCutsFeasible G cuts (fun _ : V ↦ (1 : ℝ)) := by
  refine ⟨isUnitBoxVec_one, fun A _ ↦ ?_⟩
  rw [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.cast_le]
  exact Finset.card_le_card fun v hv ↦
    (SimpleGraph.mem_finsetClosedNeighborFinset G A v).mpr (.inl hv)

/-- Every `k`-defensive dominating set `D` yields an LP-feasible vector under the MIS initial cuts
when `k ≤ Fintype.card V`. -/
theorem isLPWithCutsFeasible_misInitial_of_isKDefensiveDominatingSet [Fintype V] [LinearOrder V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hk : k ≤ Fintype.card V) {D : Finset V}
    (hD : G.IsKDefensiveDominatingSet k (D : Set V)) :
    IsLPWithCutsFeasible G (misInitialCutAttacks G k) (defenderIndicator D) :=
  ⟨(isBinaryVec_defenderIndicator D).isUnitBoxVec, fun _ hA ↦ (misInitialCut_valid hk hD hA).2⟩

/-- **Strict initial LP lower bound improvement**: whenever `V` is nonempty and `1 ≤ k`, every
LP-feasible solution under the MIS initial cuts has objective value at least `1 > 0`. -/
theorem one_le_kddObjective_of_isLPWithCutsFeasible_misInitial [Fintype V] [LinearOrder V]
    [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k) {x : V → ℝ}
    (hx : IsLPWithCutsFeasible G (misInitialCutAttacks G k) x) :
    1 ≤ kddObjective x ∧ 0 < kddObjective x := by
  obtain ⟨A, hA⟩ := misInitialCutAttacks_nonempty G hk
  have h1 : (1 : ℝ) ≤ (A.card : ℝ) := by
    exact_mod_cast (card_bounds_of_mem_misInitialCutAttacks hA).1
  have hobj : 1 ≤ ∑ i : V, x i :=
    h1.trans ((hx.2 A hA).trans (Finset.sum_le_univ_sum_of_nonneg fun i ↦ (hx.1 i).1))
  rw [kddObjective_def]; exact ⟨hobj, zero_lt_one.trans_le hobj⟩

/-- When `V` is nonempty and `1 ≤ k`, the LP infimum under `misInitialCutAttacks G k` is at
least `1`. -/
theorem one_le_sInf_lpWithCuts_misInitial [Fintype V] [LinearOrder V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k) :
    1 ≤ sInf { obj : ℝ | ∃ x, IsLPWithCutsFeasible G (misInitialCutAttacks G k) x ∧
      kddObjective x = obj } :=
  le_csInf ⟨_, _, isLPWithCutsFeasible_one G _, rfl⟩ fun _ ⟨_, hx, hobj⟩ ↦
    hobj ▸ (one_le_kddObjective_of_isLPWithCutsFeasible_misInitial hk hx).1

/-- On the edgeless graph `⊥`, `greedyMIS` selects the entire vertex set `Finset.univ`. -/
theorem greedyMIS_bot [Fintype V] [LinearOrder V] :
    greedyMIS (⊥ : SimpleGraph V) = Finset.univ := by
  have hdom := (greedyMIS_isIndepDominatingSet (⊥ : SimpleGraph V)).isDominatingSet
  rw [SimpleGraph.isDominatingSet_coe_iff_finsetClosedNeighborFinset_eq_univ] at hdom
  have hself : (⊥ : SimpleGraph V).finsetClosedNeighborFinset
      (greedyMIS (⊥ : SimpleGraph V)) = greedyMIS (⊥ : SimpleGraph V) := by ext v; simp
  rwa [hself] at hdom

private lemma greedyExpandAux_bot_card [Fintype V] [LinearOrder V] :
    ∀ (m : ℕ) (A : Finset V), A.card + m ≤ Fintype.card V →
      (greedyExpandAux (⊥ : SimpleGraph V) m A).card = A.card + m
  | 0, _, _ => by simp [greedyExpandAux]
  | m + 1, A, hle => by
    rw [greedyExpandAux]
    set cand := Finset.univ.filter fun v ↦ v ∉ A ∧ ∀ u ∈ A, ¬ (⊥ : SimpleGraph V).Adj u v
    have hcand : cand = Finset.univ \ A := by ext v; simp [cand]
    have hne : cand.Nonempty := by
      rw [hcand, ← Finset.card_pos, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]; omega
    cases hpick : chooseMinDegVertex (⊥ : SimpleGraph V) cand with
    | none => exact False.elim (hne.ne_empty ((chooseMinDegVertex_eq_none_iff _ _).mp hpick))
    | some v =>
      dsimp only
      have hv_not : v ∉ A := (Finset.mem_filter.mp (chooseMinDegVertex_eq_some_spec _ hpick).1).2.1
      have ih_res := greedyExpandAux_bot_card m (insert v A)
        (by rw [Finset.card_insert_of_notMem hv_not]; omega)
      rw [Finset.card_insert_of_notMem hv_not] at ih_res; omega

/-- On the edgeless graph `⊥`, `expandAttackFromSeed` reaches exact size `t` whenever
`1 ≤ t ≤ Fintype.card V`. -/
theorem expandAttackFromSeed_bot_card [Fintype V] [LinearOrder V] (s : V) {t : ℕ}
    (ht1 : 1 ≤ t) (ht2 : t ≤ Fintype.card V) :
    (expandAttackFromSeed (⊥ : SimpleGraph V) s t).card = t := by
  cases t with
  | zero => omega
  | succ n =>
    have h := greedyExpandAux_bot_card n {s} (by rw [Finset.card_singleton]; omega)
    rw [Finset.card_singleton] at h; simpa [expandAttackFromSeed, Nat.add_comm] using h

/-- On the edgeless graph `⊥` with `[Nonempty V]` and `1 ≤ k`, the MIS initial cut generator
produces a cut of cardinality `min k (Fintype.card V)` and tightens the LP optimum to
`Fintype.card V`. -/
theorem isLeast_lpWithCuts_misInitial_bot [Fintype V] [LinearOrder V] [Nonempty V]
    {k : ℕ} (hk : 1 ≤ k) :
    (∃ A ∈ misInitialCutAttacks (⊥ : SimpleGraph V) k, A.card = min k (Fintype.card V)) ∧
      IsLeast { obj : ℝ | ∃ x, IsLPWithCutsFeasible (⊥ : SimpleGraph V)
        (misInitialCutAttacks (⊥ : SimpleGraph V) k) x ∧ kddObjective x = obj }
        (Fintype.card V : ℝ) ∧
      ∀ x, IsLPWithCutsFeasible (⊥ : SimpleGraph V)
        (misInitialCutAttacks (⊥ : SimpleGraph V) k) x →
        (min k (Fintype.card V) : ℝ) ≤ kddObjective x := by
  obtain ⟨s₀⟩ := ‹Nonempty V›
  let t := min k (Fintype.card V)
  have ht1 : 1 ≤ t := le_min hk Fintype.card_pos
  have hA_mem : expandAttackFromSeed (⊥ : SimpleGraph V) s₀ t ∈
      misInitialCutAttacks (⊥ : SimpleGraph V) k :=
    mem_misInitialCutAttacks_iff.mpr
      ⟨t, Finset.mem_Icc.mpr ⟨ht1, min_le_left k _⟩, s₀,
        by rw [greedyMIS_bot]; exact Finset.mem_univ s₀,
        rfl, expandAttackFromSeed_bot_card s₀ ht1 (min_le_right k _)⟩
  have hleast : IsLeast { obj : ℝ | ∃ x, IsLPWithCutsFeasible (⊥ : SimpleGraph V)
      (misInitialCutAttacks (⊥ : SimpleGraph V) k) x ∧ kddObjective x = obj }
      (Fintype.card V : ℝ) := by
    refine ⟨⟨fun _ ↦ 1, isLPWithCutsFeasible_one _ _, by simp⟩, fun _ ⟨x, hx, hobj⟩ ↦ ?_⟩
    rw [← hobj, kddObjective_def]
    calc (Fintype.card V : ℝ) = ∑ _v : V, (1 : ℝ) := by simp
      _ ≤ ∑ v : V, x v := Finset.sum_le_sum fun v _ ↦ by
        simpa using hx.2 {v} (singleton_mem_misInitialCutAttacks hk
          (by rw [greedyMIS_bot]; exact Finset.mem_univ v))
  exact ⟨⟨_, hA_mem, expandAttackFromSeed_bot_card s₀ ht1 (min_le_right k _)⟩, hleast,
    fun x hx ↦ (min_le_right (k : ℝ) (Fintype.card V : ℝ)).trans (hleast.2 ⟨x, hx, rfl⟩)⟩

/-- On `pathGraph 4`, `greedyMIS` returns the minimum-degree endpoints `{0, 3}`. -/
theorem greedyMIS_pathGraph_four :
    greedyMIS (SimpleGraph.pathGraph 4) = ({0, 3} : Finset (Fin 4)) := by decide

/-- On `pathGraph 4` with `k = 2`, `misInitialCutAttacks` returns `{{0}, {3}, {0, 3}}`. -/
theorem misInitialCutAttacks_pathGraph_four_two :
    misInitialCutAttacks (SimpleGraph.pathGraph 4) 2 =
      ({{0}, {3}, {0, 3}} : Finset (Finset (Fin 4))) := by decide

/-- On `pathGraph 4` with `k = 2`, the initial cuts from `misInitialCutAttacks` raise the LP
relaxation optimum from `0` to `2` (`x = 1/2` everywhere). -/
theorem isLeast_lpWithCuts_misInitial_pathGraph_four_two :
    IsLeast { obj : ℝ | ∃ x, IsLPWithCutsFeasible (SimpleGraph.pathGraph 4)
        (misInitialCutAttacks (SimpleGraph.pathGraph 4) 2) x ∧ kddObjective x = obj } 2 := by
  have hc0 : (SimpleGraph.pathGraph 4).finsetClosedNeighborFinset {0} = {0, 1} := by
    ext v; rw [SimpleGraph.mem_finsetClosedNeighborFinset]; revert v; decide
  have hc3 : (SimpleGraph.pathGraph 4).finsetClosedNeighborFinset {3} = {2, 3} := by
    ext v; rw [SimpleGraph.mem_finsetClosedNeighborFinset]; revert v; decide
  have hc03 : (SimpleGraph.pathGraph 4).finsetClosedNeighborFinset {0, 3} = Finset.univ := by
    ext v; rw [SimpleGraph.mem_finsetClosedNeighborFinset]; revert v; decide
  refine ⟨⟨fun _ ↦ 1 / 2, ⟨fun _ ↦ ⟨by norm_num, by norm_num⟩, fun A hA ↦ ?_⟩, by simp; norm_num⟩,
    fun _ ⟨x, hx, hobj⟩ ↦ ?_⟩
  · rw [misInitialCutAttacks_pathGraph_four_two] at hA
    simp only [Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl | rfl <;> [rw [hc0]; rw [hc3]; rw [hc03]] <;> norm_num
  · have hcut := hx.2 {0, 3} (by rw [misInitialCutAttacks_pathGraph_four_two]; simp)
    rw [hc03] at hcut; simpa [← hobj] using hcut

end MISInitialCuts

end Papers.arxiv_2605_17982
