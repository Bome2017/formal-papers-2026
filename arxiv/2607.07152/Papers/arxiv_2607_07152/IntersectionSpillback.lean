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

public import Papers.arxiv_2607_07152.IntersectionWaterFill

/-!
# Signalized Intersection Spillback Model and Literal Algorithm Counterexamples

Spillback-restricted active sub-intersection (`spillbackActiveOutgoing`, `spillbackActiveIncoming`,
`spillbackActiveIntersection`), single-stage and tram-priority spillback IHF guarantees, repaired
cumulative inflow update (`spillbackOutflowInflow`), and non-degenerate counterexamples to literal
Algorithms 1–2 and Appendix B Eq. (29) for `arXiv:2607.07152v1` (Sections 3.2–3.3 and Appendix B),
formalized under standard Lean axioms.

All public declarations in this module live in `namespace Papers.arxiv_2607_07152`.

## Main declarations

* `spillbackActiveOutgoing`, `spillbackActiveIncoming`, `spillbackActiveIntersection`,
  `spillbackActiveIntersection_turn_of_mem`, `sum_spillbackActiveIntersection_turn_of_mem`.
* `waterFill_spillbackActive_of_notMem`, `waterFill_spillbackActive_supply_feasible`,
  `waterFill_spillbackActive_holding_free`, `waterFill_spillbackActive_demand_invariant`,
  `waterFill_spillbackActive_supply_invariant`.
* `tramPriorityWaterFill_spillbackActive_of_notMem`,
  `tramPriorityWaterFill_spillbackActive_supply_feasible`,
  `tramPriorityWaterFill_spillbackActive_holding_free`,
  `tramPriorityWaterFill_spillbackActive_demand_invariant`,
  `tramPriorityWaterFill_spillbackActive_supply_invariant`.
* `spillbackOutflowInflow`, `spillbackOutflowInflow_le_recv`, `spillbackOutflowInflow_lt_sum_iff`.
* `twoMergeIntersection`, `asymmetricSplitIntersection`, `argminFreezeTrapIntersection`.
* Counterexamples: `alg1_literal_supply_violation`, `alg1_literal_holding_violation`,
  `alg1_literal_step2_4_holding_violation`, `alg1_literal_otram_gate_demand_invariance_violation`,
  `alg2_line413_max_exceeds_supply`, `alg2_uniform_vs_step7_buffer_mismatch`,
  `appendixB_line832_empty`.

## Source correspondence

*  (Alg. 2): `spillbackActiveOutgoing`,
  `spillbackActiveIncoming`, `spillbackActiveIntersection`, `spillbackOutflowInflow`,
  `spillbackOutflowInflow_lt_sum_iff`.
* Literal Algorithm 1–2 and Appendix B discrepancies: `alg1_literal_supply_violation`,
  `alg1_literal_holding_violation`, `alg1_literal_step2_4_holding_violation`,
  `alg1_literal_otram_gate_demand_invariance_violation`, `alg2_line413_max_exceeds_supply`,
  `alg2_uniform_vs_step7_buffer_mismatch`, `appendixB_line832_empty`.

## Formalization Notes

Documents and witnesses discrepancies in `arXiv:2607.07152v1` (`manuscript.tex`):
1. Alg. 1 Step 3 (`lines 321–326`): `qRecv j / α_{ij}` exceeds `qRecv j`
   (`alg1_literal_supply_violation`) and pre-scaling `qSend` breaks Holding-Free
   (`alg1_literal_holding_violation`).
2. Alg. 1 Steps 2–5 & `O^{[t]}` priority (`lines 258, 311–343`): freezing all `i ∈ I_{j*}` at
   `j* = argmin a_j` breaks Holding-Free (`alg1_literal_step2_4_holding_violation`), and gating
   `O^{[t]}` priority on `a_{j*} < 1` (`lines 312–318`) breaks Demand Invariance and overwrites
   first-stage flows (`alg1_literal_otram_gate_demand_invariance_violation`).
3. Alg. 2 Step 2 (`line 413`): `max` instead of `min` exceeds `Nrecv j`
   (`alg2_line413_max_exceeds_supply`).
4. Alg. 2 Steps 3–8 (`lines 362, 417–441`): asymmetric `\tilde{C}` across Steps 4 and 7
   (`alg2_uniform_vs_step7_buffer_mismatch`).
5. App. B Eq. (29) (`line 832`): `< min` gives empty set, repaired to `>`
   (`appendixB_line832_empty`).
-/

@[expose] public section

namespace Papers.arxiv_2607_07152

/-! ### Signalized intersection with spillback (Algorithm 2 active sub-intersection) -/

section SpillbackOutgoing

/-- Unblocked outgoing link set `{j | ε j = 0}` where the spillback indicator vanishes. -/
def spillbackActiveOutgoing {κ : Type*} (ε : κ → ℝ) : Set κ :=
  {j : κ | ε j = 0}

@[simp, grind =]
theorem mem_spillbackActiveOutgoing_iff {κ : Type*} (ε : κ → ℝ) (j : κ) :
    j ∈ spillbackActiveOutgoing ε ↔ ε j = 0 := Iff.rfl

@[simp, grind =]
theorem spillbackActiveOutgoing_zero {κ : Type*} :
    spillbackActiveOutgoing (0 : κ → ℝ) = Set.univ := by
  ext j; simp

/-- Under `spillbackIndicator`, an outgoing link `j` belongs to `spillbackActiveOutgoing` iff
cumulative discharged demand toward `j` does not exceed cumulative inflow `Nin j t`. -/
theorem mem_spillbackActiveOutgoing_spillbackIndicator_iff {ι κ : Type*} [Fintype ι]
    (turn : ι → κ → ℝ) (Nout : ι → ℝ → ℝ) (Nin : κ → ℝ → ℝ) (t : ℝ) (j : κ) :
    j ∈ spillbackActiveOutgoing (fun j' ↦ spillbackIndicator turn Nout Nin j' t) ↔
      ∑ i, turn i j * Nout i t ≤ Nin j t := by
  rw [mem_spillbackActiveOutgoing_iff, spillbackIndicator_eq_zero_iff]

end SpillbackOutgoing

section SpillbackActive

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Unblocked incoming link set relative to unblocked outgoing links `Oact` and movement conflict
relation `conflicts`: an incoming link `i` remains active iff for every spilled-back outgoing link
`j ∉ Oact`, `i` neither turns into `j` (`N.turn i j = 0`) nor conflicts with `j`
(`¬ conflicts i j`). -/
def spillbackActiveIncoming (N : RoadIntersection ι κ) (conflicts : ι → κ → Prop)
    (Oact : Set κ) : Set ι :=
  {i : ι | ∀ j, j ∉ Oact → N.turn i j = 0 ∧ ¬ conflicts i j}

@[simp, grind =]
theorem mem_spillbackActiveIncoming_iff (N : RoadIntersection ι κ) (conflicts : ι → κ → Prop)
    (Oact : Set κ) (i : ι) :
    i ∈ spillbackActiveIncoming N conflicts Oact ↔
      ∀ j, j ∉ Oact → N.turn i j = 0 ∧ ¬ conflicts i j := Iff.rfl

@[simp, grind =]
theorem spillbackActiveIncoming_univ (N : RoadIntersection ι κ) (conflicts : ι → κ → Prop) :
    spillbackActiveIncoming N conflicts Set.univ = Set.univ := by
  ext i; simp

/-- Spillback-restricted road intersection induced by spillback indicators `ε`, movement conflict
relation `conflicts`, and nonnegative intersection buffer supply capacity `cBuf`: active outgoing
links are `Oact := spillbackActiveOutgoing ε`, active incoming links are
`Iact := spillbackActiveIncoming N conflicts Oact`, blocked incoming links have zeroed turning
fractions and demands, and active outgoing links `j ∈ Oact` receive augmented supply
`N.qRecv j + cBuf` (with `0` outside `Oact`). -/
noncomputable def spillbackActiveIntersection (N : RoadIntersection ι κ)
    (conflicts : ι → κ → Prop) (ε : κ → ℝ) {cBuf : ℝ} (hcBuf : 0 ≤ cBuf) :
    RoadIntersection ι κ := by
  classical
  let Oact := spillbackActiveOutgoing ε
  let Iact := spillbackActiveIncoming N conflicts Oact
  exact
    { turn := fun i j ↦ if i ∈ Iact ∧ j ∈ Oact then N.turn i j else 0
      sat := N.sat
      qSend := fun i ↦ if i ∈ Iact then N.qSend i else 0
      qRecv := fun j ↦ if j ∈ Oact then N.qRecv j + cBuf else 0
      turn_nonneg := fun i j ↦ by split_ifs <;> [exact N.turn_nonneg i j; exact le_rfl]
      sat_nonneg := N.sat_nonneg
      qSend_nonneg := fun i ↦ by split_ifs <;> [exact N.qSend_nonneg i; exact le_rfl]
      qRecv_nonneg := fun j ↦ by
        split_ifs <;> [exact add_nonneg (N.qRecv_nonneg j) hcBuf; exact le_rfl]
      sum_turn_le_one := fun i ↦ (Finset.sum_le_sum fun j _ ↦ by
        split_ifs <;> [exact le_rfl; exact N.turn_nonneg i j]).trans (N.sum_turn_le_one i) }

@[simp, grind =]
theorem spillbackActiveIntersection_sat (N : RoadIntersection ι κ) (conflicts : ι → κ → Prop)
    (ε : κ → ℝ) {cBuf : ℝ} (hcBuf : 0 ≤ cBuf) :
    (spillbackActiveIntersection N conflicts ε hcBuf).sat = N.sat := rfl

/-- On every unblocked incoming link `i`, `spillbackActiveIntersection` preserves `N.turn i j`
across all outgoing links `j : κ` (since `N.turn i j = 0` already holds for every `j` outside
`spillbackActiveOutgoing ε`). -/
@[simp, grind =]
theorem spillbackActiveIntersection_turn_of_mem (N : RoadIntersection ι κ)
    (conflicts : ι → κ → Prop) (ε : κ → ℝ) {cBuf : ℝ} (hcBuf : 0 ≤ cBuf) {i : ι}
    (hi : i ∈ spillbackActiveIncoming N conflicts (spillbackActiveOutgoing ε)) (j : κ) :
    (spillbackActiveIntersection N conflicts ε hcBuf).turn i j = N.turn i j := by
  classical
  dsimp [spillbackActiveIntersection]
  by_cases hj : j ∈ spillbackActiveOutgoing ε
  · exact ite_eq_left ⟨hi, hj⟩
  · rw [ite_eq_right (fun h ↦ hj h.2), (hi j hj).1]

@[simp, grind =]
theorem spillbackActiveIntersection_turn_of_notMem (N : RoadIntersection ι κ)
    (conflicts : ι → κ → Prop) (ε : κ → ℝ) {cBuf : ℝ} (hcBuf : 0 ≤ cBuf) {i : ι}
    (hi : i ∉ spillbackActiveIncoming N conflicts (spillbackActiveOutgoing ε)) (j : κ) :
    (spillbackActiveIntersection N conflicts ε hcBuf).turn i j = 0 := by
  classical
  dsimp [spillbackActiveIntersection]
  exact ite_eq_right (fun h ↦ hi h.1)

@[simp, grind =]
theorem spillbackActiveIntersection_turn_of_notMem_outgoing (N : RoadIntersection ι κ)
    (conflicts : ι → κ → Prop) (ε : κ → ℝ) {cBuf : ℝ} (hcBuf : 0 ≤ cBuf) (i : ι) {j : κ}
    (hj : j ∉ spillbackActiveOutgoing ε) :
    (spillbackActiveIntersection N conflicts ε hcBuf).turn i j = 0 := by
  classical
  dsimp [spillbackActiveIntersection]
  exact ite_eq_right (fun h ↦ hj h.2)

/-- Exact turning-fraction conservation on unblocked incoming links: downstream spillback blocking
ensures that every active incoming link `i` retains its full outgoing turning-fraction sum
`∑ j, N.turn i j`. -/
theorem sum_spillbackActiveIntersection_turn_of_mem (N : RoadIntersection ι κ)
    (conflicts : ι → κ → Prop) (ε : κ → ℝ) {cBuf : ℝ} (hcBuf : 0 ≤ cBuf) {i : ι}
    (hi : i ∈ spillbackActiveIncoming N conflicts (spillbackActiveOutgoing ε)) :
    ∑ j, (spillbackActiveIntersection N conflicts ε hcBuf).turn i j = ∑ j, N.turn i j := by
  simp [hi]

@[simp, grind =]
theorem spillbackActiveIntersection_qSend_of_mem (N : RoadIntersection ι κ)
    (conflicts : ι → κ → Prop) (ε : κ → ℝ) {cBuf : ℝ} (hcBuf : 0 ≤ cBuf) {i : ι}
    (hi : i ∈ spillbackActiveIncoming N conflicts (spillbackActiveOutgoing ε)) :
    (spillbackActiveIntersection N conflicts ε hcBuf).qSend i = N.qSend i := by
  classical
  dsimp [spillbackActiveIntersection]
  exact ite_eq_left hi

@[simp, grind =]
theorem spillbackActiveIntersection_qSend_of_notMem (N : RoadIntersection ι κ)
    (conflicts : ι → κ → Prop) (ε : κ → ℝ) {cBuf : ℝ} (hcBuf : 0 ≤ cBuf) {i : ι}
    (hi : i ∉ spillbackActiveIncoming N conflicts (spillbackActiveOutgoing ε)) :
    (spillbackActiveIntersection N conflicts ε hcBuf).qSend i = 0 := by
  classical
  dsimp [spillbackActiveIntersection]
  exact ite_eq_right hi

@[simp, grind =]
theorem spillbackActiveIntersection_qRecv_of_mem (N : RoadIntersection ι κ)
    (conflicts : ι → κ → Prop) (ε : κ → ℝ) {cBuf : ℝ} (hcBuf : 0 ≤ cBuf) {j : κ}
    (hj : j ∈ spillbackActiveOutgoing ε) :
    (spillbackActiveIntersection N conflicts ε hcBuf).qRecv j = N.qRecv j + cBuf := by
  classical
  dsimp [spillbackActiveIntersection]
  exact ite_eq_left hj

@[simp, grind =]
theorem spillbackActiveIntersection_qRecv_of_notMem (N : RoadIntersection ι κ)
    (conflicts : ι → κ → Prop) (ε : κ → ℝ) {cBuf : ℝ} (hcBuf : 0 ≤ cBuf) {j : κ}
    (hj : j ∉ spillbackActiveOutgoing ε) :
    (spillbackActiveIntersection N conflicts ε hcBuf).qRecv j = 0 := by
  classical
  dsimp [spillbackActiveIntersection]
  exact ite_eq_right hj

@[simp, grind =]
theorem linkDemandCap_spillbackActive_of_mem (N : RoadIntersection ι κ)
    (conflicts : ι → κ → Prop) (ε : κ → ℝ) {cBuf : ℝ} (hcBuf : 0 ≤ cBuf) {i : ι}
    (hi : i ∈ spillbackActiveIncoming N conflicts (spillbackActiveOutgoing ε)) :
    linkDemandCap (spillbackActiveIntersection N conflicts ε hcBuf) i = linkDemandCap N i := by
  simp [linkDemandCap_def, hi]

@[simp, grind =]
theorem linkDemandCap_spillbackActive_of_notMem (N : RoadIntersection ι κ)
    (conflicts : ι → κ → Prop) (ε : κ → ℝ) {cBuf : ℝ} (hcBuf : 0 ≤ cBuf) {i : ι}
    (hi : i ∉ spillbackActiveIncoming N conflicts (spillbackActiveOutgoing ε)) :
    linkDemandCap (spillbackActiveIntersection N conflicts ε hcBuf) i = 0 :=
  le_antisymm ((linkDemandCap_le_qSend _ i).trans_eq
    (spillbackActiveIntersection_qSend_of_notMem N conflicts ε hcBuf hi)) (linkDemandCap_nonneg _ i)

/-- Blocked incoming links receive zero outflow under `waterFill` on
`spillbackActiveIntersection`. -/
@[simp, grind =]
theorem waterFill_spillbackActive_of_notMem (N : RoadIntersection ι κ)
    (conflicts : ι → κ → Prop) (ε : κ → ℝ) {cBuf : ℝ} (hcBuf : 0 ≤ cBuf) {i : ι}
    (hi : i ∉ spillbackActiveIncoming N conflicts (spillbackActiveOutgoing ε)) :
    waterFill (spillbackActiveIntersection N conflicts ε hcBuf) i = 0 :=
  le_antisymm ((waterFill_le_qSend _ i).trans_eq
    (spillbackActiveIntersection_qSend_of_notMem N conflicts ε hcBuf hi)) (waterFill_nonneg _ i)

/-- Unblocked outgoing links `j ∈ spillbackActiveOutgoing ε` satisfy the buffer-augmented supply
bound `∑ i, waterFillFlow (spillbackActiveIntersection N conflicts ε hcBuf) i j ≤ N.qRecv j + cBuf`.
-/
theorem waterFill_spillbackActive_supply_feasible (N : RoadIntersection ι κ)
    (conflicts : ι → κ → Prop) (ε : κ → ℝ) {cBuf : ℝ} (hcBuf : 0 ≤ cBuf) {j : κ}
    (hj : j ∈ spillbackActiveOutgoing ε) :
    ∑ i, waterFillFlow (spillbackActiveIntersection N conflicts ε hcBuf) i j ≤
      N.qRecv j + cBuf := by
  simpa [hj] using waterFill_supply_feasible (spillbackActiveIntersection N conflicts ε hcBuf) j

/-- Holding-free optimality for `spillbackActiveIntersection`: any active link strictly below its
demand-and-saturation cap saturates the buffer-augmented supply of at least one unblocked outgoing
link to which it turns. -/
theorem waterFill_spillbackActive_holding_free (N : RoadIntersection ι κ)
    (conflicts : ι → κ → Prop) (ε : κ → ℝ) {cBuf : ℝ} (hcBuf : 0 ≤ cBuf) {i : ι}
    (hlt : waterFill (spillbackActiveIntersection N conflicts ε hcBuf) i <
      linkDemandCap (spillbackActiveIntersection N conflicts ε hcBuf) i) :
    ∃ j ∈ spillbackActiveOutgoing ε, 0 < N.turn i j ∧
      ∑ i', waterFillFlow (spillbackActiveIntersection N conflicts ε hcBuf) i' j =
        N.qRecv j + cBuf := by
  obtain ⟨j, hturn, hexh⟩ :=
    waterFill_holding_free (spillbackActiveIntersection N conflicts ε hcBuf) hlt
  have hj : j ∈ spillbackActiveOutgoing ε := by
    by_contra hj
    rw [spillbackActiveIntersection_turn_of_notMem_outgoing N conflicts ε hcBuf i hj] at hturn
    exact lt_irrefl 0 hturn
  have hi : i ∈ spillbackActiveIncoming N conflicts (spillbackActiveOutgoing ε) := by
    by_contra hi
    rw [spillbackActiveIntersection_turn_of_notMem N conflicts ε hcBuf hi j] at hturn
    exact lt_irrefl 0 hturn
  rw [spillbackActiveIntersection_turn_of_mem N conflicts ε hcBuf hi j] at hturn
  exact ⟨j, hj, hturn, hexh.trans (spillbackActiveIntersection_qRecv_of_mem N conflicts ε hcBuf hj)⟩

/-- Demand invariance for `spillbackActiveIntersection` under single-stage `waterFill`. -/
theorem waterFill_spillbackActive_demand_invariant {N N' : RoadIntersection ι κ}
    {conflicts : ι → κ → Prop} {ε : κ → ℝ} {cBuf : ℝ} (hcBuf : 0 ≤ cBuf)
    (hturn : N'.turn = N.turn) (hsat : N'.sat = N.sat) (hqRecv : N'.qRecv = N.qRecv)
    (hle : ∀ i ∈ spillbackActiveIncoming N conflicts (spillbackActiveOutgoing ε),
      N.qSend i ≤ N'.qSend i)
    (hTight : ∀ i ∈ spillbackActiveIncoming N conflicts (spillbackActiveOutgoing ε),
      N'.qSend i = N.qSend i ∨
        waterFill (spillbackActiveIntersection N conflicts ε hcBuf) i < linkDemandCap N i) :
    waterFill (spillbackActiveIntersection N' conflicts ε hcBuf) =
      waterFill (spillbackActiveIntersection N conflicts ε hcBuf) := by
  have hI : spillbackActiveIncoming N' conflicts (spillbackActiveOutgoing ε) =
      spillbackActiveIncoming N conflicts (spillbackActiveOutgoing ε) := by ext i; simp [hturn]
  refine waterFill_demand_invariant ?_ hsat ?_ ?_ ?_
  · ext i j
    by_cases hi : i ∈ spillbackActiveIncoming N conflicts (spillbackActiveOutgoing ε)
    · simp [hI, hi, hturn]
    · simp [hI, hi]
  · ext j; by_cases hj : j ∈ spillbackActiveOutgoing ε <;> simp [hj, hqRecv]
  · intro i
    by_cases hi : i ∈ spillbackActiveIncoming N conflicts (spillbackActiveOutgoing ε)
    · simpa [hI, hi] using hle i hi
    · simp [hI, hi]
  · intro i
    by_cases hi : i ∈ spillbackActiveIncoming N conflicts (spillbackActiveOutgoing ε)
    · exact (hTight i hi).imp (fun heq ↦ by simp [hI, hi, heq]) (fun hlt ↦ by simpa [hi] using hlt)
    · exact Or.inl (by simp [hI, hi])

/-- Supply invariance for `spillbackActiveIntersection` under single-stage `waterFill`. -/
theorem waterFill_spillbackActive_supply_invariant {N N' : RoadIntersection ι κ}
    {conflicts : ι → κ → Prop} {ε : κ → ℝ} {cBuf : ℝ} (hcBuf : 0 ≤ cBuf)
    (hturn : N'.turn = N.turn) (hsat : N'.sat = N.sat) (hqSend : N'.qSend = N.qSend)
    (hle : ∀ j ∈ spillbackActiveOutgoing ε, N.qRecv j ≤ N'.qRecv j)
    (hSlack : ∀ j ∈ spillbackActiveOutgoing ε, N'.qRecv j = N.qRecv j ∨
      ∑ i, waterFillFlow (spillbackActiveIntersection N conflicts ε hcBuf) i j <
        N.qRecv j + cBuf) :
    waterFill (spillbackActiveIntersection N' conflicts ε hcBuf) =
      waterFill (spillbackActiveIntersection N conflicts ε hcBuf) := by
  have hI : spillbackActiveIncoming N' conflicts (spillbackActiveOutgoing ε) =
      spillbackActiveIncoming N conflicts (spillbackActiveOutgoing ε) := by ext i; simp [hturn]
  refine waterFill_supply_invariant ?_ hsat ?_ ?_ ?_
  · ext i j
    by_cases hi : i ∈ spillbackActiveIncoming N conflicts (spillbackActiveOutgoing ε)
    · simp [hI, hi, hturn]
    · simp [hI, hi]
  · ext i
    by_cases hi : i ∈ spillbackActiveIncoming N conflicts (spillbackActiveOutgoing ε)
    · simp [hI, hi, hqSend]
    · simp [hI, hi]
  · intro j
    by_cases hj : j ∈ spillbackActiveOutgoing ε
    · simpa [hj] using add_le_add_left (hle j hj) cBuf
    · simp [hj]
  · intro j
    by_cases hj : j ∈ spillbackActiveOutgoing ε
    · exact (hSlack j hj).imp (fun heq ↦ by simp [hj, heq]) (fun hlt ↦ by simpa [hj] using hlt)
    · exact Or.inl (by simp [hj])

/-- Blocked incoming links receive zero outflow under `tramPriorityWaterFill` on
`spillbackActiveIntersection` with unblocked tram-priority outgoing set
`Otram ∩ spillbackActiveOutgoing ε`. -/
@[simp, grind =]
theorem tramPriorityWaterFill_spillbackActive_of_notMem (N : RoadIntersection ι κ)
    (conflicts : ι → κ → Prop) (ε : κ → ℝ) {cBuf : ℝ} (hcBuf : 0 ≤ cBuf) (Otram : Set κ) {i : ι}
    (hi : i ∉ spillbackActiveIncoming N conflicts (spillbackActiveOutgoing ε)) :
    tramPriorityWaterFill (spillbackActiveIntersection N conflicts ε hcBuf)
      (Otram ∩ spillbackActiveOutgoing ε) i = 0 :=
  le_antisymm ((tramPriorityWaterFill_le_qSend _ _ i).trans_eq
    (spillbackActiveIntersection_qSend_of_notMem N conflicts ε hcBuf hi))
    (tramPriorityWaterFill_nonneg _ _ i)

/-- Unblocked outgoing links `j ∈ spillbackActiveOutgoing ε` satisfy the buffer-augmented supply
bound under two-stage `tramPriorityWaterFill` on `spillbackActiveIntersection`. -/
theorem tramPriorityWaterFill_spillbackActive_supply_feasible (N : RoadIntersection ι κ)
    (conflicts : ι → κ → Prop) (ε : κ → ℝ) {cBuf : ℝ} (hcBuf : 0 ≤ cBuf) (Otram : Set κ) {j : κ}
    (hj : j ∈ spillbackActiveOutgoing ε) :
    ∑ i, tramPriorityWaterFillFlow (spillbackActiveIntersection N conflicts ε hcBuf)
      (Otram ∩ spillbackActiveOutgoing ε) i j ≤ N.qRecv j + cBuf := by
  simpa [hj] using tramPriorityWaterFill_supply_feasible
    (spillbackActiveIntersection N conflicts ε hcBuf) (Otram ∩ spillbackActiveOutgoing ε) j

/-- Holding-free optimality for two-stage `tramPriorityWaterFill` on
`spillbackActiveIntersection` with priority set `Otram ∩ spillbackActiveOutgoing ε`. -/
theorem tramPriorityWaterFill_spillbackActive_holding_free (N : RoadIntersection ι κ)
    (conflicts : ι → κ → Prop) (ε : κ → ℝ) {cBuf : ℝ} (hcBuf : 0 ≤ cBuf) (Otram : Set κ) {i : ι}
    (hlt : tramPriorityWaterFill (spillbackActiveIntersection N conflicts ε hcBuf)
      (Otram ∩ spillbackActiveOutgoing ε) i <
      linkDemandCap (spillbackActiveIntersection N conflicts ε hcBuf) i) :
    ∃ j ∈ spillbackActiveOutgoing ε, 0 < N.turn i j ∧
      ∑ i', tramPriorityWaterFillFlow (spillbackActiveIntersection N conflicts ε hcBuf)
        (Otram ∩ spillbackActiveOutgoing ε) i' j = N.qRecv j + cBuf := by
  obtain ⟨j, hturn, hexh⟩ := tramPriorityWaterFill_holding_free
    (spillbackActiveIntersection N conflicts ε hcBuf) (Otram ∩ spillbackActiveOutgoing ε) hlt
  have hj : j ∈ spillbackActiveOutgoing ε := by
    by_contra hj
    rw [spillbackActiveIntersection_turn_of_notMem_outgoing N conflicts ε hcBuf i hj] at hturn
    exact lt_irrefl 0 hturn
  have hi : i ∈ spillbackActiveIncoming N conflicts (spillbackActiveOutgoing ε) := by
    by_contra hi
    rw [spillbackActiveIntersection_turn_of_notMem N conflicts ε hcBuf hi j] at hturn
    exact lt_irrefl 0 hturn
  rw [spillbackActiveIntersection_turn_of_mem N conflicts ε hcBuf hi j] at hturn
  exact ⟨j, hj, hturn, hexh.trans (spillbackActiveIntersection_qRecv_of_mem N conflicts ε hcBuf hj)⟩

/-- Demand invariance for two-stage `tramPriorityWaterFill` on `spillbackActiveIntersection` with
priority set `Otram ∩ spillbackActiveOutgoing ε`. -/
theorem tramPriorityWaterFill_spillbackActive_demand_invariant {N N' : RoadIntersection ι κ}
    {conflicts : ι → κ → Prop} {ε : κ → ℝ} {cBuf : ℝ} (hcBuf : 0 ≤ cBuf) {Otram : Set κ}
    (hturn : N'.turn = N.turn) (hsat : N'.sat = N.sat) (hqRecv : N'.qRecv = N.qRecv)
    (hle : ∀ i ∈ spillbackActiveIncoming N conflicts (spillbackActiveOutgoing ε),
      N.qSend i ≤ N'.qSend i)
    (hTight : ∀ i ∈ spillbackActiveIncoming N conflicts (spillbackActiveOutgoing ε),
      N'.qSend i = N.qSend i ∨
        tramPriorityWaterFill (spillbackActiveIntersection N conflicts ε hcBuf)
          (Otram ∩ spillbackActiveOutgoing ε) i < linkDemandCap N i) :
    tramPriorityWaterFill (spillbackActiveIntersection N' conflicts ε hcBuf)
      (Otram ∩ spillbackActiveOutgoing ε) =
      tramPriorityWaterFill (spillbackActiveIntersection N conflicts ε hcBuf)
        (Otram ∩ spillbackActiveOutgoing ε) := by
  have hI : spillbackActiveIncoming N' conflicts (spillbackActiveOutgoing ε) =
      spillbackActiveIncoming N conflicts (spillbackActiveOutgoing ε) := by ext i; simp [hturn]
  refine tramPriorityWaterFill_demand_invariant ?_ hsat ?_ ?_ ?_
  · ext i j
    by_cases hi : i ∈ spillbackActiveIncoming N conflicts (spillbackActiveOutgoing ε)
    · simp [hI, hi, hturn]
    · simp [hI, hi]
  · ext j; by_cases hj : j ∈ spillbackActiveOutgoing ε <;> simp [hj, hqRecv]
  · intro i
    by_cases hi : i ∈ spillbackActiveIncoming N conflicts (spillbackActiveOutgoing ε)
    · simpa [hI, hi] using hle i hi
    · simp [hI, hi]
  · intro i
    by_cases hi : i ∈ spillbackActiveIncoming N conflicts (spillbackActiveOutgoing ε)
    · exact (hTight i hi).imp (fun heq ↦ by simp [hI, hi, heq]) (fun hlt ↦ by simpa [hi] using hlt)
    · exact Or.inl (by simp [hI, hi])

/-- Supply invariance for two-stage `tramPriorityWaterFill` on `spillbackActiveIntersection` with
priority set `Otram ∩ spillbackActiveOutgoing ε`. -/
theorem tramPriorityWaterFill_spillbackActive_supply_invariant {N N' : RoadIntersection ι κ}
    {conflicts : ι → κ → Prop} {ε : κ → ℝ} {cBuf : ℝ} (hcBuf : 0 ≤ cBuf) {Otram : Set κ}
    (hturn : N'.turn = N.turn) (hsat : N'.sat = N.sat) (hqSend : N'.qSend = N.qSend)
    (hle : ∀ j ∈ spillbackActiveOutgoing ε, N.qRecv j ≤ N'.qRecv j)
    (hSlack : ∀ j ∈ spillbackActiveOutgoing ε, N'.qRecv j = N.qRecv j ∨
      ∑ i, tramPriorityWaterFillFlow (spillbackActiveIntersection N conflicts ε hcBuf)
        (Otram ∩ spillbackActiveOutgoing ε) i j < N.qRecv j + cBuf) :
    tramPriorityWaterFill (spillbackActiveIntersection N' conflicts ε hcBuf)
      (Otram ∩ spillbackActiveOutgoing ε) =
      tramPriorityWaterFill (spillbackActiveIntersection N conflicts ε hcBuf)
        (Otram ∩ spillbackActiveOutgoing ε) := by
  have hI : spillbackActiveIncoming N' conflicts (spillbackActiveOutgoing ε) =
      spillbackActiveIncoming N conflicts (spillbackActiveOutgoing ε) := by ext i; simp [hturn]
  refine tramPriorityWaterFill_supply_invariant ?_ hsat ?_ ?_ ?_
  · ext i j
    by_cases hi : i ∈ spillbackActiveIncoming N conflicts (spillbackActiveOutgoing ε)
    · simp [hI, hi, hturn]
    · simp [hI, hi]
  · ext i
    by_cases hi : i ∈ spillbackActiveIncoming N conflicts (spillbackActiveOutgoing ε)
    · simp [hI, hi, hqSend]
    · simp [hI, hi]
  · intro j
    by_cases hj : j ∈ spillbackActiveOutgoing ε
    · simpa [hj] using add_le_add_left (hle j hj) cBuf
    · simp [hj]
  · intro j
    by_cases hj : j ∈ spillbackActiveOutgoing ε
    · exact (hSlack j hj).imp (fun heq ↦ by simp [hj, heq]) (fun hlt ↦ by simpa [hj] using hlt)
    · exact Or.inl (by simp [hj])

end SpillbackActive

section SpillbackInflowBound

variable {ι κ : Type*} [Fintype ι]

/-- Repaired spilled-back cumulative inflow update: taking `min` rather than `max` with the
cumulative receiving bound guarantees cumulative supply feasibility `≤ Nrecv j`. -/
noncomputable def spillbackOutflowInflow (turn : ι → κ → ℝ) (Nrecv : κ → ℝ) (Nout : ι → ℝ)
    (j : κ) : ℝ := min (Nrecv j) (∑ i, turn i j * Nout i)

lemma spillbackOutflowInflow_def (turn : ι → κ → ℝ) (Nrecv : κ → ℝ) (Nout : ι → ℝ) (j : κ) :
    spillbackOutflowInflow turn Nrecv Nout j = min (Nrecv j) (∑ i, turn i j * Nout i) := rfl

/-- Repaired cumulative inflow `min (Nrecv j) (∑ i, turn i j * Nout i)` never exceeds `Nrecv j`.
-/
theorem spillbackOutflowInflow_le_recv (turn : ι → κ → ℝ) (Nrecv : κ → ℝ) (Nout : ι → ℝ) (j : κ) :
    spillbackOutflowInflow turn Nrecv Nout j ≤ Nrecv j := min_le_left _ _

end SpillbackInflowBound

/-- Under `spillbackOutflowInflow`, aggregate discharged demand strictly exceeds the updated inflow
if and only if it strictly exceeds the downstream receiving bound `Nrecv j`. -/
@[simp, grind =]
theorem spillbackOutflowInflow_lt_sum_iff {ι κ : Type*} [Fintype ι] (turn : ι → κ → ℝ)
    (Nrecv : κ → ℝ) (Nout : ι → ℝ) (j : κ) :
    spillbackOutflowInflow turn Nrecv Nout j < ∑ i, turn i j * Nout i ↔
      Nrecv j < ∑ i, turn i j * Nout i := by
  rw [spillbackOutflowInflow_def, min_lt_iff]
  exact ⟨fun h ↦ h.resolve_right (lt_irrefl _), Or.inl⟩

/-! ### Non-degenerate counterexamples to literal Algorithms 1–2 and Appendix B -/

section Counterexamples

/-- Non-degenerate `Fin 2 → Fin 1` merge intersection (`turn = 1`, `sat = 20`, `qSend = 16`,
`qRecv = 10`). -/
def twoMergeIntersection : RoadIntersection (Fin 2) (Fin 1) where
  turn _ _ := 1
  sat _ _ := 20
  qSend _ := 16
  qRecv _ := 10
  turn_nonneg _ _ := by norm_num
  sat_nonneg _ _ := by norm_num
  qSend_nonneg _ := by norm_num
  qRecv_nonneg _ := by norm_num
  sum_turn_le_one _ := by simp

/-- Every standing positivity and conservation assumption holds strictly on `twoMergeIntersection`.
-/
theorem twoMergeIntersection_strict_pos :
    (∀ i, 0 < twoMergeIntersection.qSend i) ∧ (∀ j, 0 < twoMergeIntersection.qRecv j) ∧
    (∀ i j, 0 < twoMergeIntersection.sat i j) ∧ (∀ i j, 0 ≤ twoMergeIntersection.turn i j) ∧
    (∀ i, ∑ j, twoMergeIntersection.turn i j = 1) :=
  ⟨fun _ ↦ by simp [twoMergeIntersection], fun _ ↦ by simp [twoMergeIntersection],
    fun _ _ ↦ by simp [twoMergeIntersection], fun _ _ ↦ by simp [twoMergeIntersection],
    fun _ ↦ by simp [twoMergeIntersection]⟩

/-- Counterexample showing that dividing `qRecv` by `α i j = turn i j / ∑ i', turn i' j` while
pre-scaling demands by `α i j` assigns inflows exceeding `qRecv 0`. -/
theorem alg1_literal_supply_violation :
    ∃ N : RoadIntersection (Fin 2) (Fin 1),
      (∀ i, 0 < N.qSend i) ∧ (∀ j, 0 < N.qRecv j) ∧ (∀ i j, 0 < N.sat i j) ∧
      (∀ i j, 0 ≤ N.turn i j) ∧ (∀ i, ∑ j, N.turn i j = 1) ∧
      reductionIndex N 0 < 1 ∧
      let α : Fin 2 → Fin 1 → ℝ := fun i j ↦ N.turn i j / ∑ i', N.turn i' j
      let qBar : Fin 2 → Fin 1 → ℝ := fun i j ↦ min (α i j * N.qSend i) (N.sat i j)
      let qLit : Fin 2 → ℝ := fun i ↦ min (N.qRecv 0 / α i 0) (∑ j, qBar i j)
      N.qRecv 0 < ∑ i, N.turn i 0 * qLit i :=
  ⟨twoMergeIntersection, twoMergeIntersection_strict_pos.1,
    twoMergeIntersection_strict_pos.2.1, twoMergeIntersection_strict_pos.2.2.1,
    twoMergeIntersection_strict_pos.2.2.2.1, twoMergeIntersection_strict_pos.2.2.2.2,
    by rw [reductionIndex_lt_one_iff]; simp [twoMergeIntersection]; norm_num,
    by dsimp only; simp [twoMergeIntersection]; norm_num⟩

/-- Non-degenerate `Fin 2 → Fin 2` intersection (`turn = ((1, 0), (1/2, 1/2))`, `qSend = 10`,
`qRecv = (12, 10)`, `sat = 20`). -/
noncomputable def asymmetricSplitIntersection : RoadIntersection (Fin 2) (Fin 2) where
  turn i j := if i = 0 then (if j = 0 then 1 else 0) else 1 / 2
  sat _ _ := 20
  qSend _ := 10
  qRecv j := if j = 0 then 12 else 10
  turn_nonneg i j := by fin_cases i <;> fin_cases j <;> norm_num
  sat_nonneg _ _ := by norm_num
  qSend_nonneg _ := by norm_num
  qRecv_nonneg j := by fin_cases j <;> norm_num
  sum_turn_le_one i := by fin_cases i <;> simp

/-- Counterexample on `asymmetricSplitIntersection`: pre-scaling `qSend` by
`α i j = turn i j / ∑ i', turn i' j` caps link outflows strictly below `linkDemandCap` while
leaving both outgoing links' supplies strictly unexhausted. -/
theorem alg1_literal_holding_violation :
    ∃ N : RoadIntersection (Fin 2) (Fin 2),
      (∀ i, 0 < N.qSend i) ∧ (∀ j, 0 < N.qRecv j) ∧ (∀ i j, 0 < N.sat i j) ∧
      (∀ i j, 0 ≤ N.turn i j) ∧ (∀ i, ∑ j, N.turn i j = 1) ∧
      reductionIndex N 0 < 1 ∧
      let α : Fin 2 → Fin 2 → ℝ := fun i j ↦ N.turn i j / ∑ i', N.turn i' j
      let qBar : Fin 2 → Fin 2 → ℝ := fun i j ↦ min (α i j * N.qSend i) (N.sat i j)
      let qLit : Fin 2 → ℝ := fun i ↦
        min (if i = 0 then N.qRecv 0 / α 0 0 else min (N.qRecv 0 / α 1 0) (N.qRecv 1 / α 1 1))
          (∑ j, qBar i j)
      qLit 0 < linkDemandCap N 0 ∧
      (∀ j, 0 < N.turn 0 j → ∑ i, N.turn i j * qLit i < N.qRecv j) := by
  refine ⟨asymmetricSplitIntersection,
    fun i ↦ by fin_cases i <;> simp [asymmetricSplitIntersection],
    fun j ↦ by fin_cases j <;> simp [asymmetricSplitIntersection],
    fun _ _ ↦ by simp [asymmetricSplitIntersection],
    fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [asymmetricSplitIntersection],
    fun i ↦ by fin_cases i <;> simp [asymmetricSplitIntersection],
    by rw [reductionIndex_lt_one_iff]; simp [asymmetricSplitIntersection]; norm_num, ?_⟩
  dsimp only
  have hcap0 : (10 : ℝ) ≤ linkDemandCap asymmetricSplitIntersection 0 :=
    (le_linkDemandCap_iff _ 0 10).mpr ⟨by simp [asymmetricSplitIntersection], fun j ↦ by
      fin_cases j <;> [norm_num [asymmetricSplitIntersection]; simp [asymmetricSplitIntersection]]⟩
  refine ⟨?_, fun j hj ↦ ?_⟩
  · have hq0 : min (asymmetricSplitIntersection.qRecv 0 / (asymmetricSplitIntersection.turn 0 0 /
        ∑ i', asymmetricSplitIntersection.turn i' 0))
        (∑ j, min ((asymmetricSplitIntersection.turn 0 j /
          ∑ i', asymmetricSplitIntersection.turn i' j) * asymmetricSplitIntersection.qSend 0)
          (asymmetricSplitIntersection.sat 0 j)) = 20 / 3 := by
      simp [asymmetricSplitIntersection]; norm_num
    rw [ite_eq_left rfl, hq0]; exact lt_of_lt_of_le (by norm_num) hcap0
  · fin_cases j
    · simp [asymmetricSplitIntersection]; norm_num
    · simp [asymmetricSplitIntersection] at hj

/-- Counterexample on a non-degenerate `Fin 2 → Fin 1` intersection under active spillback
(`spillbackIndicator = 1`): using `max (Nrecv j t) (∑ i, turn i j * Nout i t)` strictly exceeds
the receiving bound `Nrecv j t`. -/
theorem alg2_line413_max_exceeds_supply :
    ∃ (N : RoadIntersection (Fin 2) (Fin 1)) (Nout : Fin 2 → ℝ → ℝ) (Nrecv Nin : Fin 1 → ℝ → ℝ),
      (∀ i, 0 < N.qSend i) ∧ (∀ j, 0 < N.qRecv j) ∧ (∀ i j, 0 < N.sat i j) ∧
      (∀ i j, 0 ≤ N.turn i j) ∧ (∀ i, ∑ j, N.turn i j = 1) ∧
      0 < Nrecv 0 1 ∧ (∀ i, 0 < Nout i 1) ∧
      spillbackIndicator N.turn Nout Nin 0 1 = 1 ∧
      Nrecv 0 1 < max (Nrecv 0 1) (∑ i, N.turn i 0 * Nout i 1) :=
  ⟨twoMergeIntersection, (fun _ τ ↦ 10 * τ), (fun _ τ ↦ 10 * τ), (fun _ τ ↦ 10 * τ),
    twoMergeIntersection_strict_pos.1, twoMergeIntersection_strict_pos.2.1,
    twoMergeIntersection_strict_pos.2.2.1, twoMergeIntersection_strict_pos.2.2.2.1,
    twoMergeIntersection_strict_pos.2.2.2.2, by norm_num, fun _ ↦ by norm_num,
    by rw [spillbackIndicator_eq_one_iff]; simp [twoMergeIntersection],
    by simp [twoMergeIntersection]⟩

/-- Counterexample on a strictly positive `Fin 2 → Fin 2` intersection showing that the strict `<`
comparison against the minimum `qRecv / α` ratio defines the empty set, while reversing `<` to `>`
selects the non-bottleneck outgoing link `1`. -/
theorem appendixB_line832_empty :
    ∃ N : RoadIntersection (Fin 2) (Fin 2),
      (∀ i, 0 < N.qSend i) ∧ (∀ j, 0 < N.qRecv j) ∧ (∀ i j, 0 < N.sat i j) ∧
      (∀ i j, 0 < N.turn i j) ∧ (∀ i, ∑ j, N.turn i j = 1) ∧
      let α : Fin 2 → Fin 2 → ℝ := fun i j ↦ N.turn i j / ∑ i', N.turn i' j
      let S : Set ℝ := (fun j' : Fin 2 ↦ N.qRecv j' / α 0 j') '' {j' : Fin 2 | 0 < N.turn 0 j'}
      ({j : Fin 2 | 0 < N.turn 0 j ∧ N.qRecv j / α 0 j < sInf S} = ∅) ∧
      ({j : Fin 2 | 0 < N.turn 0 j ∧ sInf S < N.qRecv j / α 0 j}).Nonempty := by
  let N : RoadIntersection (Fin 2) (Fin 2) :=
    { turn := fun _ _ ↦ 1 / 2, sat := fun _ _ ↦ 20, qSend := fun _ ↦ 10
      qRecv := fun j ↦ if j = 0 then 4 else 8, turn_nonneg := fun _ _ ↦ by norm_num
      sat_nonneg := fun _ _ ↦ by norm_num, qSend_nonneg := fun _ ↦ by norm_num
      qRecv_nonneg := fun j ↦ by fin_cases j <;> norm_num, sum_turn_le_one := fun _ ↦ by simp }
  refine ⟨N, fun _ ↦ by simp [N], fun j ↦ by fin_cases j <;> simp [N],
    fun _ _ ↦ by simp [N], fun _ _ ↦ by simp [N], fun _ ↦ by simp [N], ?_⟩
  dsimp only
  set S : Set ℝ := (fun j' : Fin 2 ↦ N.qRecv j' / (N.turn 0 j' / ∑ i', N.turn i' j')) ''
    {j' : Fin 2 | 0 < N.turn 0 j'}
  have hbdd : BddBelow S := ⟨0, by rintro x ⟨j', _, rfl⟩; fin_cases j' <;> simp [N]⟩
  exact ⟨Set.eq_empty_iff_forall_notMem.mpr fun j ⟨hj, hlt⟩ ↦
      hlt.not_ge (csInf_le hbdd ⟨j, hj, rfl⟩), ⟨1, by simp [N],
      (csInf_le hbdd ⟨0, by simp [N], rfl⟩).trans_lt (by simp [N]; norm_num)⟩⟩

/-- Non-degenerate `Fin 2 → Fin 2` intersection (`turn = ((1/2, 1/2), (0, 1))`, `qSend = (10, 2)`,
`qRecv = (4, 6)`, `sat = 20`) witnessing sequential critical-link freezing below Holding-Free,
whereas simultaneous `waterFill` gives `(8, 2)`. -/
noncomputable def argminFreezeTrapIntersection : RoadIntersection (Fin 2) (Fin 2) where
  turn i j := if i = 0 then 1 / 2 else if j = 1 then 1 else 0
  sat _ _ := 20
  qSend i := if i = 0 then 10 else 2
  qRecv j := if j = 0 then 4 else 6
  turn_nonneg i j := by fin_cases i <;> fin_cases j <;> norm_num
  sat_nonneg _ _ := by norm_num
  qSend_nonneg i := by fin_cases i <;> norm_num
  qRecv_nonneg j := by fin_cases j <;> norm_num
  sum_turn_le_one i := by fin_cases i <;> simp

/-- Counterexample showing single-`j*` freezing (`j* = argmin a_j`, freezing all `i` turning to
`j*`, or pre-freezing a priority subset `O^{[t]}`) violates Holding-Free even with Tampère–Jabari
`stepLinkCap` capacities: freezing `I_0 = {0}` at `j* = 0` yields `q₀ = 4` and residual `q₁ = 2`
(and freezing `I_1 = {0, 1}` together also yields `(4, 2)`), whereas simultaneous `waterFill` yields
`(8, 2)` saturating `j = 0`. -/
theorem alg1_literal_step2_4_holding_violation :
    let N := argminFreezeTrapIntersection
    (∀ i, 0 < N.qSend i) ∧ (∀ j, 0 < N.qRecv j) ∧ (∀ i j, 0 < N.sat i j) ∧
      (∀ i j, 0 ≤ N.turn i j) ∧ (∀ i, ∑ j, N.turn i j = 1) ∧
      reductionIndex N 0 = 4 / 5 ∧ reductionIndex N 1 = 6 / 7 ∧
      reductionIndex N 0 < reductionIndex N 1 ∧
      let q₀ := stepLinkCap N (linkDemandCap N) Finset.univ N.qRecv 0
      let r₁ : Fin 2 → ℝ := fun j ↦ N.qRecv j - N.turn 0 j * q₀
      let q₁ := stepLinkCap N (linkDemandCap N) {1} r₁ 1
      let qStep24 : Fin 2 → ℝ := fun i ↦ if i = 0 then q₀ else q₁
      (q₀ = 4 ∧ q₁ = 2 ∧
        stepLinkCap N (linkDemandCap N) Finset.univ N.qRecv 1 = 2 ∧
        qStep24 0 < linkDemandCap N 0 ∧
        (∀ j, 0 < N.turn 0 j → ∑ i, N.turn i j * qStep24 i < N.qRecv j)) ∧
      (waterFill N 0 = 8 ∧ waterFill N 1 = 2 ∧
        ∑ i, waterFillFlow N i 0 = N.qRecv 0) := by
  intro N
  have hsInf2 : ∀ a b : ℝ, a ≤ b → sInf {a, b} = a := fun a b hab ↦ le_antisymm
    (csInf_le ⟨a, by rintro x (rfl | rfl) <;> linarith⟩ (by simp))
    (le_csInf (Set.insert_nonempty _ _) fun x hx ↦ by rcases hx with rfl | rfl <;> linarith)
  have hsInf3 : ∀ a b c : ℝ, c ≤ a → c ≤ b → sInf {a, b, c} = c := fun a b c hca hcb ↦ le_antisymm
    (csInf_le ⟨c, by rintro x (rfl | rfl | rfl) <;> linarith⟩ (by simp))
    (le_csInf (Set.insert_nonempty _ _) fun x hx ↦ by rcases hx with rfl | rfl | rfl <;> linarith)
  have hval : N.turn 0 0 = 1 / 2 ∧ N.turn 0 1 = 1 / 2 ∧ N.turn 1 0 = 0 ∧ N.turn 1 1 = 1 ∧
      N.qRecv 0 = 4 ∧ N.qRecv 1 = 6 := by simp [N, argminFreezeTrapIntersection]
  have hcap0 : linkDemandCap N 0 = 10 := le_antisymm
    (by simpa [N, argminFreezeTrapIntersection] using linkDemandCap_le_qSend N 0)
    ((le_linkDemandCap_iff N 0 10).mpr ⟨by simp [N, argminFreezeTrapIntersection], fun j ↦ by
      fin_cases j <;> simp [N, argminFreezeTrapIntersection] <;> norm_num⟩)
  have hcap1 : linkDemandCap N 1 = 2 := le_antisymm
    (by simpa [N, argminFreezeTrapIntersection] using linkDemandCap_le_qSend N 1)
    ((le_linkDemandCap_iff N 1 2).mpr ⟨by simp [N, argminFreezeTrapIntersection], fun j ↦ by
      fin_cases j <;> simp [N, argminFreezeTrapIntersection]; norm_num⟩)
  have hqr1 : N.qRecv 1 / activeTurnSum N Finset.univ 1 = 4 := by
    rw [activeTurnSum_def, Fin.sum_univ_two]; norm_num [N, argminFreezeTrapIntersection]
  have hq0_step : stepLinkCap N (linkDemandCap N) Finset.univ N.qRecv 0 = 4 := by
    have hJ0 : {j : Fin 2 | 0 < N.turn 0 j} = {0, 1} := by
      ext j; fin_cases j <;> norm_num [N, argminFreezeTrapIntersection]
    have hqr0 : N.qRecv 0 / activeTurnSum N Finset.univ 0 = 8 := by
      rw [activeTurnSum_def, Fin.sum_univ_two]; norm_num [N, argminFreezeTrapIntersection]
    rw [stepLinkCap_def, hcap0, hJ0, Set.image_pair, hqr0, hqr1]
    exact hsInf3 10 8 4 (by norm_num) (by norm_num)
  have hJ1 : {j : Fin 2 | 0 < N.turn 1 j} = {1} := by
    ext j; fin_cases j <;> norm_num [N, argminFreezeTrapIntersection]
  have hq1_univ : stepLinkCap N (linkDemandCap N) Finset.univ N.qRecv 1 = 2 := by
    rw [stepLinkCap_def, hcap1, hJ1, Set.image_singleton, hqr1]; exact hsInf2 2 4 (by norm_num)
  have hq1_res : stepLinkCap N (linkDemandCap N) {1}
      (fun j ↦ N.qRecv j - N.turn 0 j * stepLinkCap N (linkDemandCap N) Finset.univ N.qRecv 0)
      1 = 2 := by
    rw [hq0_step, stepLinkCap_def, hcap1, hJ1, Set.image_singleton,
      show (N.qRecv 1 - N.turn 0 1 * 4) / activeTurnSum N {1} 1 = 4 by
        simp [activeTurnSum_def, N, argminFreezeTrapIntersection]; norm_num]
    exact hsInf2 2 4 (by norm_num)
  have hq0_le : waterFill N 0 ≤ 8 := by
    have h0 := waterFill_supply_feasible N 0
    rw [Fin.sum_univ_two, waterFillFlow_apply, waterFillFlow_apply, hval.1, hval.2.2.1,
      hval.2.2.2.2.1] at h0; linarith
  have hq1_eq : waterFill N 1 = 2 := by
    refine le_antisymm (by simpa [N, argminFreezeTrapIntersection] using waterFill_le_qSend N 1)
      (le_of_not_gt fun hlt ↦ ?_)
    obtain ⟨j, hjpos, hexh⟩ := waterFill_holding_free N (hcap1 ▸ hlt)
    fin_cases j
    · simp [N, argminFreezeTrapIntersection] at hjpos
    · rw [Fin.sum_univ_two, waterFillFlow_apply, waterFillFlow_apply] at hexh
      change N.turn 0 1 * waterFill N 0 + N.turn 1 1 * waterFill N 1 = N.qRecv 1 at hexh
      rw [hval.2.1, hval.2.2.2.1, hval.2.2.2.2.2] at hexh; linarith [hq0_le]
  have hq0_eq : waterFill N 0 = 8 := by
    refine le_antisymm hq0_le (le_of_not_gt fun hlt ↦ ?_)
    obtain ⟨j, _, hexh⟩ :=
      waterFill_holding_free N (hcap0 ▸ (hlt.trans (by norm_num) : waterFill N 0 < 10))
    rw [Fin.sum_univ_two, waterFillFlow_apply, waterFillFlow_apply] at hexh
    fin_cases j
    · change N.turn 0 0 * waterFill N 0 + N.turn 1 0 * waterFill N 1 = N.qRecv 0 at hexh
      rw [hval.1, hval.2.2.1, hval.2.2.2.2.1] at hexh; linarith
    · change N.turn 0 1 * waterFill N 0 + N.turn 1 1 * waterFill N 1 = N.qRecv 1 at hexh
      rw [hval.2.1, hval.2.2.2.1, hval.2.2.2.2.2, hq1_eq] at hexh; linarith
  have hr0 : reductionIndex N 0 = 4 / 5 := by
    rw [reductionIndex_of_pos N 0 (by simp [N, argminFreezeTrapIntersection])]
    simp [N, argminFreezeTrapIntersection]; norm_num
  have hr1 : reductionIndex N 1 = 6 / 7 := by
    rw [reductionIndex_of_pos N 1 (by simp [N, argminFreezeTrapIntersection]; norm_num)]
    simp [N, argminFreezeTrapIntersection]; norm_num
  refine ⟨fun i ↦ by fin_cases i <;> simp [N, argminFreezeTrapIntersection],
    fun j ↦ by fin_cases j <;> simp [N, argminFreezeTrapIntersection],
    fun _ _ ↦ by simp [N, argminFreezeTrapIntersection],
    fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [N, argminFreezeTrapIntersection],
    fun i ↦ by fin_cases i <;> simp [N, argminFreezeTrapIntersection], hr0, hr1, by linarith,
    ⟨hq0_step, hq1_res, hq1_univ, by rw [hq0_step, hcap0]; norm_num, fun j _ ↦ ?_⟩,
    hq0_eq, hq1_eq, ?_⟩
  · dsimp only; rw [Fin.sum_univ_two, hq1_res, hq0_step]
    fin_cases j <;> simp [N, argminFreezeTrapIntersection] <;> norm_num
  · rw [Fin.sum_univ_two, waterFillFlow_apply, waterFillFlow_apply, hq0_eq]
    simp [N, argminFreezeTrapIntersection]; norm_num

/-- Counterexample on a strictly positive `Fin 2 → Fin 2` intersection (`Otram = {1}`) proving
both: (a) gating tram-priority allocation on `∃ j ∈ Otram, reductionIndex M j < 1` violates demand
invariance when a strictly supply-constrained incoming link increases its demand across the
`reductionIndex = 1` threshold, whereas unconditional two-stage `tramPriorityWaterFill` preserves
the allocation; and (b) after zeroing a prioritized link's turning fractions upon freezing,
re-evaluating `min (turn i j * qSend i) (sat i j)` when the updated `reductionIndex` on `Otram`
reaches `1` overwrites its positive movement flows back to `0`. -/
theorem alg1_literal_otram_gate_demand_invariance_violation :
    ∃ N N' NPost : RoadIntersection (Fin 2) (Fin 2),
      let Otram : Set (Fin 2) := {1}
      (∀ i, 0 < N.qSend i) ∧ (∀ i, 0 < N'.qSend i) ∧ (∀ j, 0 < N.qRecv j) ∧
      (∀ i j, 0 < N.sat i j) ∧ (∀ i j, 0 ≤ N.turn i j) ∧ (∀ i, ∑ j, N.turn i j = 1) ∧
      N'.turn = N.turn ∧ N'.sat = N.sat ∧ N'.qRecv = N.qRecv ∧
      (∀ i, N.qSend i ≤ N'.qSend i) ∧ N'.qSend 0 = N.qSend 0 ∧
      (¬ ∃ j ∈ Otram, reductionIndex N j < 1) ∧
      (∃ j ∈ Otram, reductionIndex N' j < 1) ∧
      (waterFill N 0 = 2 ∧ waterFill N 1 = 2 ∧ waterFill N 1 < linkDemandCap N 1) ∧
      (tramPriorityWaterFill N Otram 0 = 0 ∧ tramPriorityWaterFill N Otram 1 = 6 ∧
        tramPriorityWaterFill N Otram 1 < linkDemandCap N 1 ∧
        tramPriorityWaterFill N' Otram = tramPriorityWaterFill N Otram) ∧
      tramPriorityWaterFill N' Otram ≠ waterFill N ∧
      (NPost.turn 0 = N'.turn 0 ∧ NPost.turn 1 = 0 ∧ NPost.sat = N'.sat ∧
        (∀ j, NPost.qRecv j = N'.qRecv j - tramPriorityWaterFillFlow N' Otram 1 j) ∧
        (¬ ∃ j ∈ Otram, reductionIndex NPost j < 1) ∧
        ∀ j, min (NPost.turn 1 j * N'.qSend 1) (N'.sat 1 j) = 0 ∧
          0 < tramPriorityWaterFillFlow N' Otram 1 j) := by
  let N : RoadIntersection (Fin 2) (Fin 2) :=
    { turn := fun i j ↦ if i = 0 then (if j = 0 then 1 else 0) else 1 / 2
      sat := fun _ _ ↦ 20
      qSend := fun i ↦ if i = 0 then 4 else 8
      qRecv := fun j ↦ if j = 0 then 3 else 5
      turn_nonneg := fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num
      sat_nonneg := fun _ _ ↦ by norm_num
      qSend_nonneg := fun i ↦ by fin_cases i <;> norm_num
      qRecv_nonneg := fun j ↦ by fin_cases j <;> norm_num
      sum_turn_le_one := fun i ↦ by fin_cases i <;> simp }
  let N' : RoadIntersection (Fin 2) (Fin 2) :=
    { turn := N.turn, sat := N.sat
      qSend := fun i ↦ if i = 0 then 4 else 12
      qRecv := N.qRecv
      turn_nonneg := N.turn_nonneg, sat_nonneg := N.sat_nonneg
      qSend_nonneg := fun i ↦ by fin_cases i <;> norm_num
      qRecv_nonneg := N.qRecv_nonneg, sum_turn_le_one := N.sum_turn_le_one }
  let NPost : RoadIntersection (Fin 2) (Fin 2) :=
    { turn := fun i j ↦ if i = 0 then N'.turn 0 j else 0
      sat := N'.sat, qSend := N'.qSend
      qRecv := fun j ↦ if j = 0 then 0 else 2
      turn_nonneg := fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [N', N]
      sat_nonneg := N'.sat_nonneg, qSend_nonneg := N'.qSend_nonneg
      qRecv_nonneg := fun j ↦ by fin_cases j <;> norm_num
      sum_turn_le_one := fun i ↦ by fin_cases i <;> simp [N', N] }
  have hcap0 : linkDemandCap N 0 = 4 := le_antisymm
    (by simpa [N] using linkDemandCap_le_qSend N 0)
    ((le_linkDemandCap_iff N 0 4).mpr ⟨by simp [N], fun j ↦ by
      fin_cases j <;> simp [N]; norm_num⟩)
  have hcap1 : linkDemandCap N 1 = 8 := le_antisymm
    (by simpa [N] using linkDemandCap_le_qSend N 1)
    ((le_linkDemandCap_iff N 1 8).mpr ⟨by simp [N], fun j ↦ by
      fin_cases j <;> simp [N] <;> norm_num⟩)
  have hstepN : ∀ i, stepLinkCap N (linkDemandCap N) Finset.univ N.qRecv i = 2 := by
    have ha0 : activeTurnSum N Finset.univ 0 = 3 / 2 := by
      rw [activeTurnSum_def, Fin.sum_univ_two]; norm_num [N]
    have ha1 : activeTurnSum N Finset.univ 1 = 1 / 2 := by
      rw [activeTurnSum_def, Fin.sum_univ_two]; norm_num [N]
    intro i; rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
    · have hJ0 : {j : Fin 2 | 0 < N.turn 0 j} = {0} := by
        ext j; fin_cases j <;> norm_num [N]
      rw [stepLinkCap_def, hcap0, hJ0, Set.image_singleton, ha0]
      change sInf ({4, N.qRecv 0 / (3 / 2)} : Set ℝ) = 2
      have hqr : N.qRecv 0 / (3 / 2 : ℝ) = 2 := by norm_num [N]
      rw [hqr]
      exact le_antisymm (csInf_le ⟨2, by rintro x (rfl | rfl) <;> norm_num⟩ (by simp))
        (le_csInf (Set.insert_nonempty _ _) fun x hx ↦ by rcases hx with rfl | rfl <;> norm_num)
    · have hJ1 : {j : Fin 2 | 0 < N.turn 1 j} = {0, 1} := by
        ext j; fin_cases j <;> norm_num [N]
      rw [stepLinkCap_def, hcap1, hJ1, Set.image_pair, ha0, ha1]
      have hqr0 : N.qRecv 0 / (3 / 2 : ℝ) = 2 := by norm_num [N]
      have hqr1 : N.qRecv 1 / (1 / 2 : ℝ) = 10 := by norm_num [N]
      rw [hqr0, hqr1]
      exact le_antisymm (csInf_le ⟨2, by rintro x (rfl | rfl | rfl) <;> norm_num⟩ (by simp))
        (le_csInf (Set.insert_nonempty _ _) fun x hx ↦ by
          rcases hx with rfl | rfl | rfl <;> norm_num)
  have hwfN0 : waterFill N 0 = 2 := waterFill_eq_const_of_stepLinkCap_eq N hstepN 0
  have hwfN1 : waterFill N 1 = 2 := waterFill_eq_const_of_stepLinkCap_eq N hstepN 1
  have hP : incomingToOutgoing N ({1} : Set (Fin 2)) = {1} := by
    ext i; fin_cases i <;> simp [N]
  let N₁ := restrictIncoming N ({1} : Set (Fin 2))
  have hwf1_0 : waterFill N₁ 0 = 0 :=
    waterFill_restrictIncoming_of_notMem N ({1} : Set (Fin 2)) (by simp)
  have hwf1_le : waterFill N₁ 1 ≤ 6 := by
    have hs := waterFill_supply_feasible N₁ 0
    rw [Fin.sum_univ_two, waterFillFlow_apply, waterFillFlow_apply, hwf1_0] at hs
    change N.turn 0 0 * 0 + N.turn 1 0 * waterFill N₁ 1 ≤ N.qRecv 0 at hs
    norm_num [N] at hs; linarith
  have hwf1_1 : waterFill N₁ 1 = 6 := by
    refine le_antisymm hwf1_le (le_of_not_gt fun hlt ↦ ?_)
    have hcapN1 : linkDemandCap N₁ 1 = 8 := by
      rw [linkDemandCap_restrictIncoming_of_mem N ({1} : Set (Fin 2)) (by simp), hcap1]
    have hlt8 : waterFill N₁ 1 < linkDemandCap N₁ 1 := by linarith
    obtain ⟨j, _, hexh⟩ := waterFill_holding_free N₁ hlt8
    rw [Fin.sum_univ_two, waterFillFlow_apply, waterFillFlow_apply, hwf1_0] at hexh
    fin_cases j
    · change N.turn 0 0 * 0 + N.turn 1 0 * waterFill N₁ 1 = N.qRecv 0 at hexh
      norm_num [N] at hexh; linarith
    · change N.turn 0 1 * 0 + N.turn 1 1 * waterFill N₁ 1 = N.qRecv 1 at hexh
      norm_num [N] at hexh; linarith [hwf1_le]
  let N₂ := residualIntersection N ({1} : Set (Fin 2))
  have hwf2_0 : waterFill N₂ 0 = 0 := by
    refine le_antisymm ?_ (waterFill_nonneg N₂ 0)
    have hs := waterFill_supply_feasible N₂ 0
    have hwf2_1 : waterFill N₂ 1 = 0 :=
      waterFill_residualIntersection_of_mem N ({1} : Set (Fin 2)) (by simp)
    rw [Fin.sum_univ_two, waterFillFlow_apply, waterFillFlow_apply, hwf2_1,
      residualIntersection_qRecv, Fin.sum_univ_two, waterFillFlow_apply, waterFillFlow_apply,
      hwf1_0, hwf1_1] at hs
    change N.turn 0 0 * waterFill N₂ 0 + N.turn 1 0 * 0 ≤
      N.qRecv 0 - (N.turn 0 0 * 0 + N.turn 1 0 * 6) at hs
    norm_num [N] at hs; linarith
  have htpN0 : tramPriorityWaterFill N ({1} : Set (Fin 2)) 0 = 0 := by
    rw [tramPriorityWaterFill_def, hP, priorityWaterFill_of_notMem N {1} (by simp), hwf2_0]
  have htpN1 : tramPriorityWaterFill N ({1} : Set (Fin 2)) 1 = 6 := by
    rw [tramPriorityWaterFill_def, hP, priorityWaterFill_of_mem N {1} (by simp), hwf1_1]
  have htpEq : tramPriorityWaterFill N' ({1} : Set (Fin 2)) =
      tramPriorityWaterFill N ({1} : Set (Fin 2)) := by
    refine tramPriorityWaterFill_demand_invariant rfl rfl rfl
      (fun i ↦ by fin_cases i <;> simp [N', N]; norm_num) fun i ↦ ?_
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
    · exact Or.inl (by simp [N', N])
    · exact Or.inr (by rw [htpN1, hcap1]; norm_num)
  refine ⟨N, N', NPost,
    fun i ↦ by fin_cases i <;> simp [N],
    fun i ↦ by fin_cases i <;> simp [N'],
    fun j ↦ by fin_cases j <;> simp [N],
    fun _ _ ↦ by simp [N],
    fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [N],
    fun i ↦ by fin_cases i <;> simp [N],
    rfl, rfl, rfl,
    fun i ↦ by fin_cases i <;> simp [N', N]; norm_num,
    by simp [N', N],
    ?_, ?_, ⟨hwfN0, hwfN1, by rw [hwfN1, hcap1]; norm_num⟩,
    ⟨htpN0, htpN1, by rw [htpN1, hcap1]; norm_num, htpEq⟩,
    fun h ↦ by have h1 := congr_fun h 1; rw [htpEq, htpN1, hwfN1] at h1; norm_num at h1,
    ⟨by ext j; simp [NPost], by ext j; simp [NPost], rfl, fun j ↦ ?_, ?_, fun j ↦ ?_⟩⟩
  · rintro ⟨j, hj, hlt⟩
    rw [Set.mem_singleton_iff.mp hj, reductionIndex_lt_one_iff, Fin.sum_univ_two] at hlt
    norm_num [N] at hlt
  · refine ⟨1, Set.mem_singleton 1, ?_⟩
    rw [reductionIndex_lt_one_iff, Fin.sum_univ_two]; norm_num [N', N]
  · rw [tramPriorityWaterFillFlow_apply, htpEq, htpN1]
    fin_cases j <;> norm_num [NPost, N', N]
  · rintro ⟨j, hj, hlt⟩
    rw [Set.mem_singleton_iff.mp hj, reductionIndex_lt_one_iff, Fin.sum_univ_two] at hlt
    norm_num [NPost, N', N] at hlt
  · rw [tramPriorityWaterFillFlow_apply, htpEq, htpN1]
    fin_cases j <;> norm_num [NPost, N', N]

/-- Concrete buffer-asymmetry witness on `argminFreezeTrapIntersection` (`cBuf = 2`, outgoing link
`j = 1`): aggregate movement demand `7` strictly exceeds unbuffered supply `N.qRecv 1 = 6` while
remaining within buffered supply `N.qRecv 1 + 2 = 8`, so unbuffered `reductionIndex N 1 = 6 / 7 < 1`
flags `j = 1` as supply-constrained while buffered `spillbackReductionIndex N 2 1 = 1` is unbinding,
and subtracting the buffered inflow `∑ i, waterFillFlow ... i 1 = 7` from unbuffered `N.qRecv 1 = 6`
yields `-1 < 0`. -/
theorem alg2_uniform_vs_step7_buffer_mismatch :
    let N := argminFreezeTrapIntersection
    let Nsp := spillbackActiveIntersection N (fun _ _ ↦ False) 0 (by norm_num : (0 : ℝ) ≤ 2)
    N.qRecv 1 < ∑ i, min (N.turn i 1 * N.qSend i) (N.sat i 1) ∧
      ∑ i, min (N.turn i 1 * N.qSend i) (N.sat i 1) ≤ N.qRecv 1 + 2 ∧
      reductionIndex N 1 = 6 / 7 ∧
      spillbackReductionIndex N 2 1 = 1 ∧
      ∑ i, waterFillFlow Nsp i 1 = 7 ∧
      N.qRecv 1 - ∑ i, waterFillFlow Nsp i 1 = -1 := by
  intro N Nsp
  have hmem : ∀ i : Fin 2, i ∈ spillbackActiveIncoming N (fun _ _ ↦ False)
      (spillbackActiveOutgoing (0 : Fin 2 → ℝ)) := by simp
  have hcap0 : linkDemandCap N 0 = 10 := le_antisymm
    (by simpa [N, argminFreezeTrapIntersection] using linkDemandCap_le_qSend N 0)
    ((le_linkDemandCap_iff N 0 10).mpr ⟨by simp [N, argminFreezeTrapIntersection], fun j ↦ by
      fin_cases j <;> simp [N, argminFreezeTrapIntersection] <;> norm_num⟩)
  have hcap1 : linkDemandCap N 1 = 2 := le_antisymm
    (by simpa [N, argminFreezeTrapIntersection] using linkDemandCap_le_qSend N 1)
    ((le_linkDemandCap_iff N 1 2).mpr ⟨by simp [N, argminFreezeTrapIntersection], fun j ↦ by
      fin_cases j <;> simp [N, argminFreezeTrapIntersection]; norm_num⟩)
  have hwf : ∀ i : Fin 2, waterFill Nsp i = linkDemandCap Nsp i := by
    refine waterFill_eq_linkDemandCap_of_sum_le Nsp fun j ↦ ?_
    have hj : j ∈ spillbackActiveOutgoing (0 : Fin 2 → ℝ) := by simp
    rw [Fin.sum_univ_two, spillbackActiveIntersection_qRecv_of_mem N _ _ _ hj,
      spillbackActiveIntersection_turn_of_mem N _ _ _ (hmem 0),
      spillbackActiveIntersection_turn_of_mem N _ _ _ (hmem 1),
      linkDemandCap_spillbackActive_of_mem N _ _ _ (hmem 0),
      linkDemandCap_spillbackActive_of_mem N _ _ _ (hmem 1), hcap0, hcap1]
    fin_cases j <;> norm_num [N, argminFreezeTrapIntersection]
  have hflow : ∑ i, waterFillFlow Nsp i 1 = 7 := by
    rw [Fin.sum_univ_two, waterFillFlow_apply, waterFillFlow_apply, hwf 0, hwf 1,
      spillbackActiveIntersection_turn_of_mem N _ _ _ (hmem 0),
      spillbackActiveIntersection_turn_of_mem N _ _ _ (hmem 1),
      linkDemandCap_spillbackActive_of_mem N _ _ _ (hmem 0),
      linkDemandCap_spillbackActive_of_mem N _ _ _ (hmem 1), hcap0, hcap1]
    norm_num [N, argminFreezeTrapIntersection]
  refine ⟨by rw [Fin.sum_univ_two]; norm_num [N, argminFreezeTrapIntersection],
    by rw [Fin.sum_univ_two]; norm_num [N, argminFreezeTrapIntersection],
    by rw [reductionIndex_of_pos N 1 (by simp [N, argminFreezeTrapIntersection]; norm_num)]
       simp [N, argminFreezeTrapIntersection]; norm_num,
    by rw [spillbackReductionIndex_def]; simp [N, argminFreezeTrapIntersection]; norm_num,
    hflow, by rw [hflow]; norm_num [N, argminFreezeTrapIntersection]⟩

end Counterexamples

end Papers.arxiv_2607_07152
