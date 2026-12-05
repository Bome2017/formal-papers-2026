module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ning Xie, Lei Wei, Nikola Bešinović, and
   Meng Wang, "Link-Based Multimodal Traffic Dynamics Model in Continuous-Time Framework",
   arXiv:2607.07152 (v1), https://arxiv.org/abs/2607.07152. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors or copyright holders is implied. See
   Papers/arxiv_2607_07152/README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Signalized Intersection Road-Traffic Carriers, Reduction Indices, and Spillback Queues

Continuous-time road-traffic signalized intersection carriers, flow rates, demand caps, reduction
indices, and spillback indicators for `arXiv:2607.07152v1` (Sections 3.2–3.3), formalized under
standard Lean axioms.

All public declarations in this module live in `namespace Papers.arxiv_2607_07152`.

## Main declarations

* `demandFlowRate`, `supplyFlowRate`: cumulative-flow time derivatives.
* `RoadIntersection`, `linkDemandCap`, `le_linkDemandCap_iff`, `isGreatest_linkDemandCap`.
* `reductionIndex`, `spillbackReductionIndex`, `spillbackIndicator`, `spillbackDemandRate`.

## Source correspondence

*  (Eq. 14): `demandFlowRate`.
*  (Eq. 15): `supplyFlowRate`.
*  (Eq. 16): `reductionIndex`.
*  (Eq. 21): `spillbackReductionIndex`.
*  (Eq. 22): `spillbackIndicator`.
*  (Eq. 23): `spillbackDemandRate`.

## Formalization Notes

None in the carrier and index definitions of this module; discrepancies in Algorithms 1–2 and
Appendix B are formalized in `IntersectionSpillback.lean`.
-/

@[expose] public section

namespace Papers.arxiv_2607_07152

/-! ### Cumulative-flow derivatives: demand and supply flow rates -/

section FlowRates

variable {ι κ : Type*}

/-- Instantaneous road-traffic demand flow rate $\overrightarrow{q}_i^{[r]}(t)$ of incoming link $i$
at time $t$, defined as the time derivative of the cumulative sending flow `Nsend i`. -/
noncomputable def demandFlowRate (Nsend : ι → ℝ → ℝ) (i : ι) (t : ℝ) : ℝ :=
  deriv (Nsend i) t

lemma demandFlowRate_def (Nsend : ι → ℝ → ℝ) (i : ι) (t : ℝ) :
    demandFlowRate Nsend i t = deriv (Nsend i) t := rfl

/-- If `Nsend i` has derivative `q` at time `t`, then `demandFlowRate Nsend i t = q`. -/
theorem HasDerivAt.demandFlowRate_eq {Nsend : ι → ℝ → ℝ} {i : ι} {t q : ℝ}
    (h : HasDerivAt (Nsend i) q t) : demandFlowRate Nsend i t = q := h.deriv

/-- Differentiability of `Nsend i` at `t` yields `HasDerivAt` with `demandFlowRate Nsend i t`. -/
theorem DifferentiableAt.hasDerivAt_demandFlowRate {Nsend : ι → ℝ → ℝ} {i : ι} {t : ℝ}
    (h : DifferentiableAt ℝ (Nsend i) t) :
    HasDerivAt (Nsend i) (demandFlowRate Nsend i t) t := h.hasDerivAt

/-- Monotone cumulative sending flow has nonnegative demand flow rate. -/
theorem demandFlowRate_nonneg_of_monotone {Nsend : ι → ℝ → ℝ} {i : ι} (t : ℝ)
    (hmono : Monotone (Nsend i)) : 0 ≤ demandFlowRate Nsend i t := hmono.deriv_nonneg

/-- Instantaneous road-traffic supply flow rate $\overleftarrow{q}_j^{[r]}(t)$ of outgoing link $j$
at time $t$, defined as the time derivative of the cumulative receiving flow `Nrecv j`. -/
noncomputable def supplyFlowRate (Nrecv : κ → ℝ → ℝ) (j : κ) (t : ℝ) : ℝ :=
  deriv (Nrecv j) t

lemma supplyFlowRate_def (Nrecv : κ → ℝ → ℝ) (j : κ) (t : ℝ) :
    supplyFlowRate Nrecv j t = deriv (Nrecv j) t := rfl

/-- If `Nrecv j` has derivative `q` at time `t`, then `supplyFlowRate Nrecv j t = q`. -/
theorem HasDerivAt.supplyFlowRate_eq {Nrecv : κ → ℝ → ℝ} {j : κ} {t q : ℝ}
    (h : HasDerivAt (Nrecv j) q t) : supplyFlowRate Nrecv j t = q := h.deriv

/-- Differentiability of `Nrecv j` at `t` yields `HasDerivAt` with `supplyFlowRate Nrecv j t`. -/
theorem DifferentiableAt.hasDerivAt_supplyFlowRate {Nrecv : κ → ℝ → ℝ} {j : κ} {t : ℝ}
    (h : DifferentiableAt ℝ (Nrecv j) t) :
    HasDerivAt (Nrecv j) (supplyFlowRate Nrecv j t) t := h.hasDerivAt

/-- Monotone cumulative receiving flow has nonnegative supply flow rate. -/
theorem supplyFlowRate_nonneg_of_monotone {Nrecv : κ → ℝ → ℝ} {j : κ} (t : ℝ)
    (hmono : Monotone (Nrecv j)) : 0 ≤ supplyFlowRate Nrecv j t := hmono.deriv_nonneg

end FlowRates

/-! ### Signalized road intersection carrier and link demand cap -/

/-- A road-traffic signalized intersection over finite incoming links `ι` and finite outgoing
links `κ`, specifying nonnegative turning fractions `turn` summing to at most `1` on each incoming
link, movement saturation flows `sat`, incoming demand flow rates `qSend`, and outgoing supply
flow rates `qRecv`. -/
@[ext]
structure RoadIntersection (ι κ : Type*) [Fintype ι] [Fintype κ] where
  /-- Road-traffic turning fraction $e_{ij}^{[r]}$ from incoming link `i` to outgoing link `j`. -/
  turn : ι → κ → ℝ
  /-- Road-traffic saturation flow $s_{ij}^{[r]}$ from incoming link `i` to outgoing link `j`. -/
  sat : ι → κ → ℝ
  /-- Incoming link demand (sending) flow rate $\overrightarrow{q}_i^{[r]}$. -/
  qSend : ι → ℝ
  /-- Outgoing link supply (receiving) flow rate $\overleftarrow{q}_j^{[r]}$. -/
  qRecv : κ → ℝ
  /-- Turning fractions are nonnegative. -/
  turn_nonneg : ∀ i j, 0 ≤ turn i j
  /-- Movement saturation flows are nonnegative. -/
  sat_nonneg : ∀ i j, 0 ≤ sat i j
  /-- Incoming demand flow rates are nonnegative. -/
  qSend_nonneg : ∀ i, 0 ≤ qSend i
  /-- Outgoing supply flow rates are nonnegative. -/
  qRecv_nonneg : ∀ j, 0 ≤ qRecv j
  /-- Outgoing turning fractions from each incoming link sum to at most `1`. -/
  sum_turn_le_one : ∀ i, ∑ j, turn i j ≤ 1

section IntersectionCaps

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Each individual turning fraction in a `RoadIntersection` is at most `1`. -/
theorem RoadIntersection.turn_le_one (N : RoadIntersection ι κ) (i : ι) (j : κ) :
    N.turn i j ≤ 1 := by
  have hle : N.turn i j ≤ ∑ j', N.turn i j' :=
    Finset.single_le_sum (fun j' _ ↦ N.turn_nonneg i j') (Finset.mem_univ j)
  exact hle.trans (N.sum_turn_le_one i)

/-- Effective demand-and-saturation cap on the total outflow of incoming link `i` under
turning-fraction conservation, defined as the infimum `sInf` of `N.qSend i` and the movement
saturation bounds `N.sat i j / N.turn i j` over all outgoing links `j` with `0 < N.turn i j`. -/
noncomputable def linkDemandCap (N : RoadIntersection ι κ) (i : ι) : ℝ :=
  sInf (insert (N.qSend i) ((fun j ↦ N.sat i j / N.turn i j) '' {j : κ | 0 < N.turn i j}))

lemma linkDemandCap_def (N : RoadIntersection ι κ) (i : ι) :
    linkDemandCap N i =
      sInf (insert (N.qSend i) ((fun j ↦ N.sat i j / N.turn i j) '' {j : κ | 0 < N.turn i j})) :=
  rfl

private lemma linkDemandCapSet_nonempty (N : RoadIntersection ι κ) (i : ι) :
    (insert (N.qSend i)
      ((fun j ↦ N.sat i j / N.turn i j) '' {j : κ | 0 < N.turn i j})).Nonempty :=
  Set.insert_nonempty _ _

private lemma linkDemandCapSet_bddBelow (N : RoadIntersection ι κ) (i : ι) :
    BddBelow (insert (N.qSend i)
      ((fun j ↦ N.sat i j / N.turn i j) '' {j : κ | 0 < N.turn i j})) := by
  refine ⟨0, ?_⟩
  rintro x (rfl | ⟨j, hj, rfl⟩)
  · exact N.qSend_nonneg i
  · exact div_nonneg (N.sat_nonneg i j) hj.le

/-- The effective link demand cap of every incoming link is nonnegative. -/
theorem linkDemandCap_nonneg (N : RoadIntersection ι κ) (i : ι) :
    0 ≤ linkDemandCap N i := by
  refine le_csInf (linkDemandCapSet_nonempty N i) ?_
  rintro x (rfl | ⟨j, hj, rfl⟩)
  · exact N.qSend_nonneg i
  · exact div_nonneg (N.sat_nonneg i j) hj.le

/-- The effective link demand cap is bounded above by the incoming sending flow rate `N.qSend i`. -/
theorem linkDemandCap_le_qSend (N : RoadIntersection ι κ) (i : ι) :
    linkDemandCap N i ≤ N.qSend i :=
  csInf_le (linkDemandCapSet_bddBelow N i) (Set.mem_insert _ _)

/-- Scaling `linkDemandCap N i` by the turning fraction `N.turn i j` never exceeds the movement
saturation flow `N.sat i j`. -/
theorem mul_linkDemandCap_le_sat (N : RoadIntersection ι κ) (i : ι) (j : κ) :
    N.turn i j * linkDemandCap N i ≤ N.sat i j := by
  rcases (N.turn_nonneg i j).eq_or_lt with hzero | hpos
  · rw [← hzero, zero_mul]
    exact N.sat_nonneg i j
  · have hmem : N.sat i j / N.turn i j ∈
        insert (N.qSend i) ((fun j' ↦ N.sat i j' / N.turn i j') '' {j' : κ | 0 < N.turn i j'}) :=
      Set.mem_insert_of_mem _ ⟨j, hpos, rfl⟩
    have hle : linkDemandCap N i ≤ N.sat i j / N.turn i j :=
      csInf_le (linkDemandCapSet_bddBelow N i) hmem
    exact (le_div_iff₀' hpos).mp hle

/-- Exact optimality characterization of `linkDemandCap`: a scalar flow `q` is at most
`linkDemandCap N i` if and only if `q ≤ N.qSend i` and every movement flow `N.turn i j * q`
respects its saturation cap `N.sat i j`. -/
@[simp, grind =]
theorem le_linkDemandCap_iff (N : RoadIntersection ι κ) (i : ι) (q : ℝ) :
    q ≤ linkDemandCap N i ↔ q ≤ N.qSend i ∧ ∀ j, N.turn i j * q ≤ N.sat i j := by
  constructor
  · intro hq
    refine ⟨hq.trans (linkDemandCap_le_qSend N i), fun j ↦ ?_⟩
    exact (mul_le_mul_of_nonneg_left hq (N.turn_nonneg i j)).trans (mul_linkDemandCap_le_sat N i j)
  · rintro ⟨hqSend, hSat⟩
    refine le_csInf (linkDemandCapSet_nonempty N i) ?_
    rintro x (rfl | ⟨j, hj, rfl⟩)
    · exact hqSend
    · exact (le_div_iff₀' hj).mpr (hSat j)

/-- `linkDemandCap N i` is the greatest real number bounded by `N.qSend i` whose induced movement
flows respect all saturation flows `N.sat i j`. -/
theorem isGreatest_linkDemandCap (N : RoadIntersection ι κ) (i : ι) :
    IsGreatest {q : ℝ | q ≤ N.qSend i ∧ ∀ j, N.turn i j * q ≤ N.sat i j} (linkDemandCap N i) :=
  ⟨(le_linkDemandCap_iff N i (linkDemandCap N i)).mp le_rfl,
    fun q hq ↦ (le_linkDemandCap_iff N i q).mpr hq⟩

end IntersectionCaps

/-! ### Reduction indices and spillback indicators -/

section ReductionAndSpillback

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Outgoing supply reduction index $a_j^{[r]}$ without spillback, guarded to return `1` when
aggregate movement demand $\sum_i \min(e_{ij}^{[r]} \overrightarrow{q}_i^{[r]}, s_{ij}^{[r]})$
is nonpositive. -/
noncomputable def reductionIndex (N : RoadIntersection ι κ) (j : κ) : ℝ :=
  let denom := ∑ i, min (N.turn i j * N.qSend i) (N.sat i j)
  if denom ≤ 0 then 1 else min 1 (N.qRecv j / denom)

lemma reductionIndex_def (N : RoadIntersection ι κ) (j : κ) :
    reductionIndex N j =
      if ∑ i, min (N.turn i j * N.qSend i) (N.sat i j) ≤ 0 then 1
      else min 1 (N.qRecv j / ∑ i, min (N.turn i j * N.qSend i) (N.sat i j)) := rfl

/-- When aggregate movement demand to outgoing link `j` is strictly positive, `reductionIndex`
equals $\min(1, \overleftarrow{q}_j^{[r]} /
\sum_i \min(e_{ij}^{[r]}\overrightarrow{q}_i^{[r]}, s_{ij}^{[r]}))$. -/
theorem reductionIndex_of_pos (N : RoadIntersection ι κ) (j : κ)
    (hpos : 0 < ∑ i, min (N.turn i j * N.qSend i) (N.sat i j)) :
    reductionIndex N j =
      min 1 (N.qRecv j / ∑ i, min (N.turn i j * N.qSend i) (N.sat i j)) := by
  rw [reductionIndex_def]; split_ifs with hle <;> [linarith; rfl]

/-- When aggregate movement demand to outgoing link `j` is nonpositive, `reductionIndex N j = 1`. -/
theorem reductionIndex_of_nonpos (N : RoadIntersection ι κ) (j : κ)
    (hnonpos : ∑ i, min (N.turn i j * N.qSend i) (N.sat i j) ≤ 0) :
    reductionIndex N j = 1 := by
  rw [reductionIndex_def]; split_ifs; exact rfl

private lemma sum_movementDemand_nonneg (N : RoadIntersection ι κ) (j : κ) :
    0 ≤ ∑ i, min (N.turn i j * N.qSend i) (N.sat i j) :=
  Finset.sum_nonneg fun i _ ↦ le_min (mul_nonneg (N.turn_nonneg i j) (N.qSend_nonneg i))
    (N.sat_nonneg i j)

/-- The reduction index without spillback is nonnegative. -/
theorem reductionIndex_nonneg (N : RoadIntersection ι κ) (j : κ) :
    0 ≤ reductionIndex N j := by
  rw [reductionIndex_def]; split_ifs with hle
  · norm_num
  · push Not at hle; exact le_min zero_le_one (div_nonneg (N.qRecv_nonneg j) hle.le)

/-- The reduction index without spillback is at most `1`. -/
theorem reductionIndex_le_one (N : RoadIntersection ι κ) (j : κ) :
    reductionIndex N j ≤ 1 := by
  rw [reductionIndex_def]; split_ifs <;> [exact le_rfl; exact min_le_left _ _]

/-- Outgoing link `j` has `reductionIndex N j < 1` if and only if its supply flow rate `N.qRecv j`
is strictly less than aggregate movement demand. -/
@[simp, grind =]
theorem reductionIndex_lt_one_iff (N : RoadIntersection ι κ) (j : κ) :
    reductionIndex N j < 1 ↔
      N.qRecv j < ∑ i, min (N.turn i j * N.qSend i) (N.sat i j) := by
  rw [reductionIndex_def]; split_ifs with hle
  · rw [le_antisymm hle (sum_movementDemand_nonneg N j)]
    exact ⟨fun h ↦ (lt_irrefl 1 h).elim, fun h ↦ (h.not_ge (N.qRecv_nonneg j)).elim⟩
  · push Not at hle; rw [min_lt_iff, div_lt_one hle]
    exact ⟨fun h ↦ h.resolve_left (lt_irrefl 1), Or.inr⟩

/-- Outgoing supply reduction index $a_j^{[r]}$ with intersection buffer supply capacity `cBuf`,
guarded to return `1` when aggregate movement demand is nonpositive. -/
noncomputable def spillbackReductionIndex (N : RoadIntersection ι κ) (cBuf : ℝ) (j : κ) : ℝ :=
  let denom := ∑ i, min (N.turn i j * N.qSend i) (N.sat i j)
  if denom ≤ 0 then 1 else min 1 ((N.qRecv j + cBuf) / denom)

lemma spillbackReductionIndex_def (N : RoadIntersection ι κ) (cBuf : ℝ) (j : κ) :
    spillbackReductionIndex N cBuf j =
      if ∑ i, min (N.turn i j * N.qSend i) (N.sat i j) ≤ 0 then 1
      else min 1 ((N.qRecv j + cBuf) / ∑ i, min (N.turn i j * N.qSend i) (N.sat i j)) := rfl

@[simp, grind =]
theorem spillbackReductionIndex_zero (N : RoadIntersection ι κ) (j : κ) :
    spillbackReductionIndex N 0 j = reductionIndex N j := by
  simp [spillbackReductionIndex_def, reductionIndex_def]

/-- With nonnegative buffer capacity `0 ≤ cBuf`, `spillbackReductionIndex` is nonnegative. -/
theorem spillbackReductionIndex_nonneg (N : RoadIntersection ι κ) {cBuf : ℝ} (hcBuf : 0 ≤ cBuf)
    (j : κ) : 0 ≤ spillbackReductionIndex N cBuf j := by
  rw [spillbackReductionIndex_def]; split_ifs with hle
  · norm_num
  · push Not at hle
    exact le_min zero_le_one (div_nonneg (add_nonneg (N.qRecv_nonneg j) hcBuf) hle.le)

/-- `spillbackReductionIndex` never exceeds `1`. -/
theorem spillbackReductionIndex_le_one (N : RoadIntersection ι κ) (cBuf : ℝ) (j : κ) :
    spillbackReductionIndex N cBuf j ≤ 1 := by
  rw [spillbackReductionIndex_def]; split_ifs <;> [exact le_rfl; exact min_le_left _ _]

/-- Adding a nonnegative intersection buffer capacity `0 ≤ cBuf` can only relax (increase) the
outgoing reduction index. -/
theorem reductionIndex_le_spillbackReductionIndex (N : RoadIntersection ι κ) {cBuf : ℝ}
    (hcBuf : 0 ≤ cBuf) (j : κ) :
    reductionIndex N j ≤ spillbackReductionIndex N cBuf j := by
  rw [reductionIndex_def, spillbackReductionIndex_def]; split_ifs with hle
  · exact le_rfl
  · push Not at hle
    exact min_le_min_left 1 (div_le_div_of_nonneg_right (le_add_of_nonneg_right hcBuf) hle.le)

/-- With nonnegative buffer capacity `0 ≤ cBuf`, `spillbackReductionIndex N cBuf j < 1` holds if
and only if extended supply `N.qRecv j + cBuf` is strictly below aggregate movement demand. -/
@[simp, grind =]
theorem spillbackReductionIndex_lt_one_iff (N : RoadIntersection ι κ) {cBuf : ℝ}
    (hcBuf : 0 ≤ cBuf) (j : κ) :
    spillbackReductionIndex N cBuf j < 1 ↔
      N.qRecv j + cBuf < ∑ i, min (N.turn i j * N.qSend i) (N.sat i j) := by
  rw [spillbackReductionIndex_def]; split_ifs with hle
  · rw [le_antisymm hle (sum_movementDemand_nonneg N j)]
    exact ⟨fun h ↦ (lt_irrefl 1 h).elim,
      fun h ↦ (h.not_ge (add_nonneg (N.qRecv_nonneg j) hcBuf)).elim⟩
  · push Not at hle; rw [min_lt_iff, div_lt_one hle]
    exact ⟨fun h ↦ h.resolve_left (lt_irrefl 1), Or.inr⟩

end ReductionAndSpillback

section SpillbackQueue

variable {ι κ : Type*} [Fintype ι]

/-- Binary spillback indicator $\tilde{\varepsilon}_j(t) \in \{0, 1\}$ for outgoing link `j` at `t`:
`1` when cumulative traffic discharged toward `j` strictly exceeds `Nin j t`, and `0` otherwise. -/
noncomputable def spillbackIndicator (turn : ι → κ → ℝ) (Nout : ι → ℝ → ℝ) (Nin : κ → ℝ → ℝ)
    (j : κ) (t : ℝ) : ℝ :=
  if Nin j t < ∑ i, turn i j * Nout i t then 1 else 0

lemma spillbackIndicator_def (turn : ι → κ → ℝ) (Nout : ι → ℝ → ℝ) (Nin : κ → ℝ → ℝ)
    (j : κ) (t : ℝ) :
    spillbackIndicator turn Nout Nin j t =
      if Nin j t < ∑ i, turn i j * Nout i t then 1 else 0 := rfl

@[simp, grind =]
theorem spillbackIndicator_eq_one_iff (turn : ι → κ → ℝ) (Nout : ι → ℝ → ℝ) (Nin : κ → ℝ → ℝ)
    (j : κ) (t : ℝ) :
    spillbackIndicator turn Nout Nin j t = 1 ↔ Nin j t < ∑ i, turn i j * Nout i t := by
  rw [spillbackIndicator_def]; split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
  · exact ⟨fun h01 ↦ absurd h01 zero_ne_one, fun hlt ↦ (h hlt).elim⟩

@[simp, grind =]
theorem spillbackIndicator_eq_zero_iff (turn : ι → κ → ℝ) (Nout : ι → ℝ → ℝ) (Nin : κ → ℝ → ℝ)
    (j : κ) (t : ℝ) :
    spillbackIndicator turn Nout Nin j t = 0 ↔ ∑ i, turn i j * Nout i t ≤ Nin j t := by
  rw [spillbackIndicator_def, ← not_lt]; split_ifs with h
  · exact ⟨fun h10 ↦ absurd h10 one_ne_zero, fun hnot ↦ (hnot h).elim⟩
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩

/-- Instantaneous queued spillback demand flow rate at outgoing link `j` at `t`: the derivative of
$\sum_i e_{ij}^{[r]} N_i^{[r]}(L_i, t) - N_j^{[r]}(0, t)$. -/
noncomputable def spillbackDemandRate (turn : ι → κ → ℝ) (Nout : ι → ℝ → ℝ) (Nin : κ → ℝ → ℝ)
    (j : κ) (t : ℝ) : ℝ :=
  deriv (fun τ ↦ (∑ i, turn i j * Nout i τ) - Nin j τ) t

lemma spillbackDemandRate_def (turn : ι → κ → ℝ) (Nout : ι → ℝ → ℝ) (Nin : κ → ℝ → ℝ)
    (j : κ) (t : ℝ) :
    spillbackDemandRate turn Nout Nin j t =
      deriv (fun τ ↦ (∑ i, turn i j * Nout i τ) - Nin j τ) t := rfl

/-- Under `HasDerivAt` for `Nout` and `Nin j`, `spillbackDemandRate` equals
`(∑ i, turn i j * qOut i) - qIn`. -/
theorem spillbackDemandRate_eq_of_hasDerivAt {turn : ι → κ → ℝ} {Nout : ι → ℝ → ℝ}
    {Nin : κ → ℝ → ℝ} {qOut : ι → ℝ} {qIn : ℝ} {j : κ} {t : ℝ}
    (hOut : ∀ i, HasDerivAt (Nout i) (qOut i) t) (hIn : HasDerivAt (Nin j) qIn t) :
    spillbackDemandRate turn Nout Nin j t = (∑ i, turn i j * qOut i) - qIn :=
  ((HasDerivAt.fun_sum fun i _ ↦ (hOut i).const_mul (turn i j)).sub hIn).deriv

end SpillbackQueue

end Papers.arxiv_2607_07152
