module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Royi Jacobovic, Daniel Stiebel, "When does
   admission control reduce congestion? A stochastic ordering approach", arXiv:2607.29439,
   https://arxiv.org/abs/2607.29439. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.SkorokhodSpace.StochasticOrder
public import PaperLib.Probability.SkorokhodSpace.TimeReversal

/-!
# Skorokhod-Reflected Workload Paths, Lindley Recursion, and Zero-Hitting Absorption

Single-server unit-rate Skorokhod-reflected workload trajectories for `arXiv:2607.29439` on the
canonical half-line Skorokhod space `ProbabilityTheory.SkorokhodSpace ℝ` under standard Lean
axioms, covering netput $L^x_t$, Skorokhod reflection $W^x_t$, Lindley recursion,
càdlàg regularity, cylindrical Borel measurability, strict-prefix truncation `truncateBefore`,
joint Borel measurability of left limits, the zero-hitting time $\tau_x$, the stopped path
$V^x_t = W^x_{t \wedge \tau_x}$ (`stopAtZeroMap`), and positive occupation time.

## Main declarations

- `IsValidArrivalSeq`, `measurableSet_isValidArrivalSeq`, `arrivalCountSeq`,
  `lt_arrivalCountSeq_iff`, `measurable_arrivalCountSeq`.
- `rawNetput`, `rawNetput_eq_sum_range`, `rawWorkload`, `rawWorkload_zero`,
  `rawWorkload_eq_sub_sInf_Ico`.
- `preJumpWorkload`, `postJumpWorkload`, `rawWorkload_of_lt_first`, `rawWorkload_of_mem_Ico`,
  `rawWorkload_at_arrival`, `isCadlag_rawWorkload`,
  `exists_strictMono_pos_not_isCadlag_rawWorkload`.
- `workloadPath`, `measurable_workloadPath`, `workloadPath_le_of_jump_le`, `truncateBefore`,
  `measurable_uncurry_truncateBefore`, `comap_truncateBefore_const_eq_iSup_lt`,
  `prefixTruncatedWorkload`, `truncateBefore_workloadPath_congr`, `measurable_uncurry_leftLim`,
  `truncateBefore_workloadPath_jump_at_arrival`.
- `zeroHitTime`, `rationalZeroHit`, `measurable_rationalZeroHit`, `monotone_rationalZeroHit`,
  `rationalZeroHit_workloadPath_eq`, `stopAtZeroMap`, `measurable_stopAtZeroMap`,
  `monotone_stopAtZeroMap`, `stopAtZeroMap_workloadPath_apply`,
  `preJumpWorkload_eq_netput_of_le_zeroHitTime`, `posOccupationTime_stopAtZeroMap_workloadPath`.

## Source correspondence

References point to `SyS.tex` (`arXiv:2607.29439`):
- Arrival sequence primitives (`SyS.tex`, lines 500–503): `IsValidArrivalSeq`, `arrivalCountSeq`.
- Netput $L^x_t$ and Skorokhod reflection $W^x_t$ (`SyS.tex`, lines 511–531): `rawNetput`,
  `rawWorkload`, `rawWorkload_zero`, `rawWorkload_eq_sub_sInf_Ico`.
- Càdlàg Skorokhod paths in $\mathcal{D}([0, \infty))$ (`SyS.tex`, lines 740–747):
  `isCadlag_rawWorkload`, `workloadPath`, `measurable_workloadPath`.
- Pre-arrival workload history $W^x_{[0, T_n)}$ and $W^x_{T_n-}$ (`SyS.tex`, lines 551, 560,
  668–688): `preJumpWorkload`, `truncateBefore`, `prefixTruncatedWorkload`,
  `leftLim_workloadPath_at_arrival`, `measurable_uncurry_leftLim`.
- Zero-hitting time $\tau_x$ and stopped workload $V^x_t = W^x_{t \wedge \tau_x}$ (`SyS.tex`,
  lines 1308–1321): `zeroHitTime`, `stopAtZeroMap`, `stopAtZeroMap_workloadPath_apply`,
  `posOccupationTime_stopAtZeroMap_workloadPath`.

## Formalization Notes

In `SyS.tex` (line 502), arrival epochs are specified only by $0 < T_1 < T_2 < \cdots$ almost
surely while Section 3.1 (line 740) asserts càdlàg paths in $\mathcal{D}([0, \infty))$. Without
$T_n \to \infty$ (`Tendsto τ atTop atTop`), $T_n = 1 - 2^{-(n+1)}$ with $u_n = 1$ yields an
unbounded path on $[0, 1)$ failing `IsCadlag` (`exists_strictMono_pos_not_isCadlag_rawWorkload`).
-/

public section

namespace Papers.arxiv_2607_29439

open Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal Topology

/-! ### Part 1: Valid Arrival Sequences and Arrival Counting -/

/-- A deterministic arrival-epoch sequence $\tau : \mathbb{N} \to \mathbb{R}_{\ge 0}$ is valid if
every arrival time is positive, $\tau$ is strictly increasing, and $\tau_n \to \infty$. -/
def IsValidArrivalSeq (τ : ℕ → ℝ≥0) : Prop :=
  (∀ n, 0 < τ n) ∧ StrictMono τ ∧ Tendsto τ atTop atTop

theorem isValidArrivalSeq_def :
    IsValidArrivalSeq = fun τ : ℕ → ℝ≥0 ↦
      (∀ n, 0 < τ n) ∧ StrictMono τ ∧ Tendsto τ atTop atTop := by rfl

@[simp, grind =] theorem isValidArrivalSeq_iff {τ : ℕ → ℝ≥0} :
    IsValidArrivalSeq τ ↔ (∀ n, 0 < τ n) ∧ StrictMono τ ∧ Tendsto τ atTop atTop := by rfl

/-- Positivity of the $n$-th arrival epoch of a valid arrival sequence. -/
theorem IsValidArrivalSeq.pos {τ : ℕ → ℝ≥0} (hτ : IsValidArrivalSeq τ) (n : ℕ) : 0 < τ n := hτ.1 n
/-- Strict monotonicity of a valid arrival sequence. -/
theorem IsValidArrivalSeq.strictMono {τ : ℕ → ℝ≥0} (hτ : IsValidArrivalSeq τ) : StrictMono τ :=
  hτ.2.1
/-- Non-explosion ($\tau_n \to \infty$) of a valid arrival sequence. -/
theorem IsValidArrivalSeq.tendsto_atTop {τ : ℕ → ℝ≥0} (hτ : IsValidArrivalSeq τ) :
    Tendsto τ atTop atTop := hτ.2.2

/-- Every valid arrival sequence eventually exceeds any horizon $t \in \mathbb{R}_{\ge 0}$. -/
theorem IsValidArrivalSeq.exists_gt {τ : ℕ → ℝ≥0} (hτ : IsValidArrivalSeq τ) (t : ℝ≥0) :
    ∃ n, t < τ n := by
  rcases tendsto_atTop_atTop.mp hτ.tendsto_atTop (t + 1) with ⟨N, hN⟩
  exact ⟨N, (lt_add_one t).trans_le (hN N le_rfl)⟩

/-- Borel measurability of `{τ : ℕ → ℝ≥0 | IsValidArrivalSeq τ}`. -/
theorem measurableSet_isValidArrivalSeq : MeasurableSet {τ : ℕ → ℝ≥0 | IsValidArrivalSeq τ} := by
  have h_mono : ∀ τ : ℕ → ℝ≥0, StrictMono τ ↔ ∀ n : ℕ, τ n < τ (n + 1) :=
    fun _ ↦ ⟨fun h n ↦ h (lt_add_one n), strictMono_nat_of_lt_succ⟩
  have h_tendsto : ∀ τ : ℕ → ℝ≥0,
      Tendsto τ atTop atTop ↔ ∀ M : ℕ, ∃ N : ℕ, ∀ n : {n : ℕ // N ≤ n}, (M : ℝ≥0) ≤ τ n.1 := by
    intro τ; refine ⟨fun h M ↦ ?_, fun h ↦ tendsto_atTop_atTop.mpr fun b ↦ ?_⟩
    · rcases tendsto_atTop_atTop.mp h (M : ℝ≥0) with ⟨N, hN⟩; exact ⟨N, fun n ↦ hN n.1 n.2⟩
    · rcases exists_nat_ge b with ⟨M, hM⟩
      rcases h M with ⟨N, hN⟩; exact ⟨N, fun n hn ↦ hM.trans (hN ⟨n, hn⟩)⟩
  rw [show {τ : ℕ → ℝ≥0 | IsValidArrivalSeq τ} =
      (⋂ n : ℕ, {τ | 0 < τ n}) ∩ ((⋂ n : ℕ, {τ | τ n < τ (n + 1)}) ∩
      (⋂ M : ℕ, ⋃ N : ℕ, ⋂ n : {n : ℕ // N ≤ n}, {τ | (M : ℝ≥0) ≤ τ n.1})) by
    ext τ; simp only [Set.mem_ofPred_eq, isValidArrivalSeq_iff, h_mono, h_tendsto,
      Set.mem_inter_iff, Set.mem_iInter, Set.mem_iUnion]]
  exact (MeasurableSet.iInter fun n ↦
    measurableSet_lt measurable_const (measurable_pi_apply n)).inter
    ((MeasurableSet.iInter fun n ↦
      measurableSet_lt (measurable_pi_apply n) (measurable_pi_apply (n + 1))).inter
      (MeasurableSet.iInter fun M ↦ MeasurableSet.iUnion fun N ↦ MeasurableSet.iInter fun n ↦
        measurableSet_le measurable_const (measurable_pi_apply n.1)))

/-- Number of arrivals up to and including time $t$, defined via `sInf {n : ℕ | t < τ n}` (which
equals the least index $n$ with $t < \tau_n$ when one exists, and $0$ otherwise). -/
noncomputable def arrivalCountSeq (τ : ℕ → ℝ≥0) (t : ℝ≥0) : ℕ := sInf {n : ℕ | t < τ n}
theorem arrivalCountSeq_def :
    arrivalCountSeq = fun (τ : ℕ → ℝ≥0) (t : ℝ≥0) ↦ sInf {n : ℕ | t < τ n} := by rfl
theorem arrivalCountSeq_apply (τ : ℕ → ℝ≥0) (t : ℝ≥0) :
    arrivalCountSeq τ t = sInf {n : ℕ | t < τ n} := by rfl

/-- For a valid arrival sequence $\tau$, arrival `arrivalCountSeq τ t` is strictly after $t$. -/
theorem lt_tau_arrivalCountSeq {τ : ℕ → ℝ≥0} (hτ : IsValidArrivalSeq τ) (t : ℝ≥0) :
    t < τ (arrivalCountSeq τ t) := by
  rcases hτ.exists_gt t with ⟨n, hn⟩
  rw [arrivalCountSeq_apply]; exact Nat.sInf_mem (s := {m : ℕ | t < τ m}) ⟨n, hn⟩

/-- For valid $\tau$, $k < \mathrm{arrivalCountSeq}(\tau, t)$ holds iff $\tau_k \le t$. -/
theorem lt_arrivalCountSeq_iff {τ : ℕ → ℝ≥0} (hτ : IsValidArrivalSeq τ) {k : ℕ} {t : ℝ≥0} :
    k < arrivalCountSeq τ t ↔ τ k ≤ t := by
  refine ⟨fun hk ↦ ?_, fun hle ↦ ?_⟩
  · rw [arrivalCountSeq_apply] at hk
    by_contra! hlt; exact not_le_of_gt hk (Nat.sInf_le hlt)
  · by_contra! hge
    exact not_le_of_gt (lt_tau_arrivalCountSeq hτ t) ((hτ.strictMono.monotone hge).trans hle)
/-- Complementary upper-bound characterization of `arrivalCountSeq`. -/
theorem arrivalCountSeq_le_iff {τ : ℕ → ℝ≥0} (hτ : IsValidArrivalSeq τ) {k : ℕ} {t : ℝ≥0} :
    arrivalCountSeq τ t ≤ k ↔ t < τ k := by rw [← not_lt, lt_arrivalCountSeq_iff hτ, not_le]
/-- Prior to the first arrival $\tau_0$, the arrival count is $0$. -/
theorem arrivalCountSeq_eq_zero_of_lt {τ : ℕ → ℝ≥0} (hτ : IsValidArrivalSeq τ) {t : ℝ≥0}
    (ht : t < τ 0) : arrivalCountSeq τ t = 0 :=
  Nat.le_zero.mp ((arrivalCountSeq_le_iff hτ).mpr ht)
/-- For a valid arrival sequence $\tau$, `arrivalCountSeq τ t = 0` holds iff $t < \tau_0$. -/
theorem arrivalCountSeq_eq_zero_iff {τ : ℕ → ℝ≥0} (hτ : IsValidArrivalSeq τ) {t : ℝ≥0} :
    arrivalCountSeq τ t = 0 ↔ t < τ 0 := by rw [← Nat.le_zero, arrivalCountSeq_le_iff hτ]
/-- At $t = 0$, a valid arrival sequence has zero arrivals because $0 < \tau_0$. -/
theorem arrivalCountSeq_zero {τ : ℕ → ℝ≥0} (hτ : IsValidArrivalSeq τ) :
    arrivalCountSeq τ 0 = 0 := arrivalCountSeq_eq_zero_of_lt hτ (hτ.pos 0)
/-- On $[\tau_n, \tau_{n+1})$, the arrival count equals $n + 1$. -/
theorem arrivalCountSeq_eq_succ_of_mem_Ico {τ : ℕ → ℝ≥0} (hτ : IsValidArrivalSeq τ) {n : ℕ}
    {t : ℝ≥0} (h1 : τ n ≤ t) (h2 : t < τ (n + 1)) : arrivalCountSeq τ t = n + 1 :=
  le_antisymm ((arrivalCountSeq_le_iff hτ).mpr h2)
    (Nat.succ_le_of_lt ((lt_arrivalCountSeq_iff hτ).mpr h1))
/-- Characterization of `arrivalCountSeq τ t = n + 1` as membership in $[\tau_n, \tau_{n+1})$. -/
theorem arrivalCountSeq_eq_succ_iff {τ : ℕ → ℝ≥0} (hτ : IsValidArrivalSeq τ) {n : ℕ} {t : ℝ≥0} :
    arrivalCountSeq τ t = n + 1 ↔ τ n ≤ t ∧ t < τ (n + 1) :=
  ⟨fun h ↦ ⟨(lt_arrivalCountSeq_iff hτ).mp (h ▸ lt_add_one n),
    (arrivalCountSeq_le_iff hτ).mp h.le⟩,
    fun ⟨h1, h2⟩ ↦ arrivalCountSeq_eq_succ_of_mem_Ico hτ h1 h2⟩
/-- At the $n$-th arrival epoch $\tau_n$ (`0`-indexed), the arrival count equals $n + 1$. -/
theorem arrivalCountSeq_at {τ : ℕ → ℝ≥0} (hτ : IsValidArrivalSeq τ) (n : ℕ) :
    arrivalCountSeq τ (τ n) = n + 1 :=
  arrivalCountSeq_eq_succ_of_mem_Ico hτ le_rfl (hτ.strictMono (lt_add_one n))
/-- Monotonicity of $t \mapsto \mathrm{arrivalCountSeq}(\tau, t)$ for valid $\tau$. -/
theorem monotone_arrivalCountSeq {τ : ℕ → ℝ≥0} (hτ : IsValidArrivalSeq τ) :
    Monotone (arrivalCountSeq τ) := fun _ t hst ↦
  (arrivalCountSeq_le_iff hτ).mpr (hst.trans_lt (lt_tau_arrivalCountSeq hτ t))

/-- Measurability of the valid slice `{τ | IsValidArrivalSeq τ ∧ arrivalCountSeq τ t = k}`. -/
theorem measurableSet_isValidArrivalSeq_and_arrivalCountSeq_eq (t : ℝ≥0) (k : ℕ) :
    MeasurableSet {τ : ℕ → ℝ≥0 | IsValidArrivalSeq τ ∧ arrivalCountSeq τ t = k} := by
  cases k with
  | zero =>
    rw [show {τ : ℕ → ℝ≥0 | IsValidArrivalSeq τ ∧ arrivalCountSeq τ t = 0} =
        {τ | IsValidArrivalSeq τ} ∩ {τ | t < τ 0} by
      ext τ; exact and_congr_right fun hτ ↦ arrivalCountSeq_eq_zero_iff hτ]
    exact measurableSet_isValidArrivalSeq.inter
      (measurableSet_lt measurable_const (measurable_pi_apply 0))
  | succ n =>
    rw [show {τ : ℕ → ℝ≥0 | IsValidArrivalSeq τ ∧ arrivalCountSeq τ t = n + 1} =
        {τ | IsValidArrivalSeq τ} ∩ ({τ | τ n ≤ t} ∩ {τ | t < τ (n + 1)}) by
      ext τ; exact and_congr_right fun hτ ↦ arrivalCountSeq_eq_succ_iff hτ]
    exact measurableSet_isValidArrivalSeq.inter
      ((measurableSet_le (measurable_pi_apply n) measurable_const).inter
        (measurableSet_lt measurable_const (measurable_pi_apply (n + 1))))

/-- Guarded arrival-count functional is Borel measurable for every $t \in \mathbb{R}_{\ge 0}$. -/
@[fun_prop] theorem measurable_arrivalCountSeq (t : ℝ≥0) :
    Measurable ({τ : ℕ → ℝ≥0 | IsValidArrivalSeq τ}.indicator fun τ ↦ arrivalCountSeq τ t) := by
  refine measurable_to_countable fun τ₀ ↦ ?_
  generalize ({τ : ℕ → ℝ≥0 | IsValidArrivalSeq τ}.indicator (fun τ ↦ arrivalCountSeq τ t) τ₀) = k
  cases k with
  | zero =>
    rw [show (({τ : ℕ → ℝ≥0 | IsValidArrivalSeq τ}.indicator fun τ ↦ arrivalCountSeq τ t) ⁻¹'
        {0}) = {τ | IsValidArrivalSeq τ}ᶜ ∪
          {τ | IsValidArrivalSeq τ ∧ arrivalCountSeq τ t = 0} by
      ext τ; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union,
        Set.mem_compl_iff, Set.mem_ofPred_eq]
      by_cases hτ : IsValidArrivalSeq τ
      · rw [Set.indicator_of_mem (Set.mem_ofPred.mpr hτ)]; tauto
      · rw [Set.indicator_of_notMem (show τ ∉ {τ | IsValidArrivalSeq τ} from hτ)]; tauto]
    exact measurableSet_isValidArrivalSeq.compl.union
      (measurableSet_isValidArrivalSeq_and_arrivalCountSeq_eq t 0)
  | succ n =>
    rw [show (({τ : ℕ → ℝ≥0 | IsValidArrivalSeq τ}.indicator fun τ ↦ arrivalCountSeq τ t) ⁻¹'
        {n + 1}) = {τ | IsValidArrivalSeq τ ∧ arrivalCountSeq τ t = n + 1} by
      ext τ; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq]
      by_cases hτ : IsValidArrivalSeq τ
      · rw [Set.indicator_of_mem (Set.mem_ofPred.mpr hτ)]; tauto
      · rw [Set.indicator_of_notMem (show τ ∉ {τ | IsValidArrivalSeq τ} from hτ)]
        exact ⟨fun h ↦ (Nat.succ_ne_zero n h.symm).elim, fun h ↦ (hτ h.1).elim⟩]
    exact measurableSet_isValidArrivalSeq_and_arrivalCountSeq_eq t (n + 1)

/-! ### Part 2: Netput and Skorokhod-Reflected Workload -/

/-- Unreflected netput trajectory $L^x_t = x + \sum_{n : \tau_n \le t} u_n - t$. -/
noncomputable def rawNetput (x : ℝ) (τ : ℕ → ℝ≥0) (u : ℕ → ℝ) (t : ℝ≥0) : ℝ :=
  x + (∑' n : ℕ, if τ n ≤ t then u n else 0) - (t : ℝ)
theorem rawNetput_def :
    rawNetput = fun (x : ℝ) (τ : ℕ → ℝ≥0) (u : ℕ → ℝ) (t : ℝ≥0) ↦
      x + (∑' n : ℕ, if τ n ≤ t then u n else 0) - (t : ℝ) := by rfl
theorem rawNetput_apply (x : ℝ) (τ : ℕ → ℝ≥0) (u : ℕ → ℝ) (t : ℝ≥0) :
    rawNetput x τ u t = x + (∑' n : ℕ, if τ n ≤ t then u n else 0) - (t : ℝ) := by rfl

/-- When all arrival epochs are strictly positive, the netput at $t = 0$ equals $x$. -/
theorem rawNetput_zero {τ : ℕ → ℝ≥0} (hτ0 : ∀ n, 0 < τ n) (x : ℝ) (u : ℕ → ℝ) :
    rawNetput x τ u 0 = x := by
  simp [rawNetput_apply, show ∀ n, ¬ τ n ≤ 0 from fun n ↦ not_le_of_gt (hτ0 n)]

/-- Finite-sum representation of `rawNetput` for a valid arrival sequence $\tau$. -/
theorem rawNetput_eq_sum_range {τ : ℕ → ℝ≥0} (hτ : IsValidArrivalSeq τ) (x : ℝ) (u : ℕ → ℝ)
    (t : ℝ≥0) :
    rawNetput x τ u t = x + (∑ n ∈ Finset.range (arrivalCountSeq τ t), u n) - (t : ℝ) := by
  rw [rawNetput_apply, tsum_eq_sum (s := Finset.range (arrivalCountSeq τ t)) fun n hn ↦ ?_]
  · congr 2; exact Finset.sum_congr rfl fun n hn ↦ by
      simp [(lt_arrivalCountSeq_iff hτ).mp (Finset.mem_range.mp hn)]
  · simp [show ¬ τ n ≤ t from fun hle ↦
      hn (Finset.mem_range.mpr ((lt_arrivalCountSeq_iff hτ).mpr hle))]

/-- Skorokhod-reflected workload $W^x_t = L^x_t - \inf_{0 \le s \le t} \min(L^x_s, 0)$. -/
noncomputable def rawWorkload (x : ℝ) (τ : ℕ → ℝ≥0) (u : ℕ → ℝ) (t : ℝ≥0) : ℝ :=
  rawNetput x τ u t - sInf ((fun s : ℝ≥0 ↦ min (rawNetput x τ u s) 0) '' Set.Icc 0 t)
theorem rawWorkload_def :
    rawWorkload = fun (x : ℝ) (τ : ℕ → ℝ≥0) (u : ℕ → ℝ) (t : ℝ≥0) ↦
      rawNetput x τ u t - sInf ((fun s : ℝ≥0 ↦ min (rawNetput x τ u s) 0) '' Set.Icc 0 t) := by
  rfl
theorem rawWorkload_apply (x : ℝ) (τ : ℕ → ℝ≥0) (u : ℕ → ℝ) (t : ℝ≥0) :
    rawWorkload x τ u t =
      rawNetput x τ u t - sInf ((fun s : ℝ≥0 ↦ min (rawNetput x τ u s) 0) '' Set.Icc 0 t) := by
  rfl
/-- For $x \ge 0$ and strictly positive arrival times, `rawWorkload x τ u 0 = x`. -/
theorem rawWorkload_zero {x : ℝ} (hx : 0 ≤ x) {τ : ℕ → ℝ≥0} (hτ0 : ∀ n, 0 < τ n) (u : ℕ → ℝ) :
    rawWorkload x τ u 0 = x := by simp [rawWorkload_apply, rawNetput_zero hτ0, min_eq_right hx]

private lemma bddBelow_image_min_rawNetput {x : ℝ} {τ : ℕ → ℝ≥0} (hτ : IsValidArrivalSeq τ)
    {u : ℕ → ℝ} (hu : ∀ n, 0 ≤ u n) {t : ℝ≥0} {S : Set ℝ≥0} (hS : S ⊆ Set.Iic t) :
    BddBelow ((fun s : ℝ≥0 ↦ min (rawNetput x τ u s) 0) '' S) := by
  refine ⟨min (x - (t : ℝ)) 0, fun _ ⟨s, hs, h⟩ ↦ h ▸ min_le_min_right 0 ?_⟩
  have hst : (s : ℝ) ≤ (t : ℝ) := NNReal.coe_le_coe.mpr (hS hs)
  have hsum : 0 ≤ ∑ n ∈ Finset.range (arrivalCountSeq τ s), u n :=
    Finset.sum_nonneg fun n _ ↦ hu n
  rw [rawNetput_eq_sum_range hτ]; linarith
private lemma min_zero_le_add_of_le {a b d : ℝ} (hab : a ≤ b + d) (hd : 0 ≤ d) :
    min a 0 ≤ min b 0 + d := by
  rcases le_total b 0 with hb | hb
  · rw [min_eq_left hb]; exact (min_le_left a 0).trans hab
  · rw [min_eq_right hb, zero_add]; exact (min_le_right a 0).trans hd

private lemma exists_mem_Ico_close {a b : ℝ≥0} (hab : a < b) {ε : ℝ} (hε : 0 < ε) :
    ∃ r ∈ Set.Ico a b, (b : ℝ) - (r : ℝ) ≤ ε := by
  have hba : 0 < b - a := tsub_pos_of_lt hab
  let δ : ℝ≥0 := min ((b - a) / 2) ⟨ε, hε.le⟩
  have hδ_pos : 0 < δ := lt_min (div_pos hba zero_lt_two) (NNReal.coe_pos.mp hε)
  have hδ_lt : δ < b - a := (min_le_left _ _).trans_lt (NNReal.coe_lt_coe.mp (by
    have : 0 < ((b - a : ℝ≥0) : ℝ) := NNReal.coe_pos.mpr hba
    push_cast; linarith))
  let r : ℝ≥0 := b - δ
  have hr_add : r + δ = b := tsub_add_cancel_of_le (hδ_lt.le.trans tsub_le_self)
  have har : a < r := by
    have hb_eq : a + (b - a) = b := add_tsub_cancel_of_le hab.le
    by_contra! hra
    have : r + δ < a + (b - a) := add_lt_add_of_le_of_lt hra hδ_lt
    rw [hr_add, hb_eq] at this; exact lt_irrefl b this
  have hrb : r < b := by rw [← hr_add]; exact lt_add_of_pos_right r hδ_pos
  have h1 : (b : ℝ) - (r : ℝ) = (δ : ℝ) := by
    have := congrArg NNReal.toReal hr_add; push_cast at this; linarith
  exact ⟨r, ⟨har.le, hrb⟩, h1.le.trans (NNReal.coe_le_coe.mpr (min_le_right _ _))⟩

private lemma sInf_min_rawNetput_Icc_eq_Ico {x : ℝ} {τ : ℕ → ℝ≥0} (hτ : IsValidArrivalSeq τ)
    {u : ℕ → ℝ} (hu : ∀ n, 0 ≤ u n) {t : ℝ≥0} (ht : 0 < t) :
    sInf ((fun s : ℝ≥0 ↦ min (rawNetput x τ u s) 0) '' Set.Icc 0 t) =
      sInf ((fun s : ℝ≥0 ↦ min (rawNetput x τ u s) 0) '' Set.Ico 0 t) := by
  let g : ℝ≥0 → ℝ := fun s ↦ min (rawNetput x τ u s) 0
  have hbdd_Icc : BddBelow (g '' Set.Icc 0 t) :=
    bddBelow_image_min_rawNetput hτ hu (S := Set.Icc 0 t) fun _ hs ↦ hs.2
  have hbdd_Ico : BddBelow (g '' Set.Ico 0 t) :=
    bddBelow_image_min_rawNetput hτ hu (S := Set.Ico 0 t) fun _ hs ↦ hs.2.le
  refine le_antisymm
    (csInf_le_csInf hbdd_Icc ⟨g 0, ⟨0, ⟨zero_le, ht⟩, rfl⟩⟩
      (Set.image_mono Set.Ico_subset_Icc_self))
    (le_csInf ⟨g 0, ⟨0, ⟨zero_le, zero_le⟩, rfl⟩⟩ ?_)
  rintro _ ⟨s, ⟨_, hst⟩, rfl⟩
  rcases lt_or_eq_of_le hst with hlt | rfl
  · exact csInf_le hbdd_Ico ⟨s, ⟨zero_le, hlt⟩, rfl⟩
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rcases exists_mem_Ico_close ht hε with ⟨r, hr, hdiff⟩
    have hsum_le : ∑ n ∈ Finset.range (arrivalCountSeq τ r), u n ≤
        ∑ n ∈ Finset.range (arrivalCountSeq τ s), u n :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (monotone_arrivalCountSeq hτ hr.2.le)) fun i _ _ ↦ hu i
    have hnet : rawNetput x τ u r ≤ rawNetput x τ u s + ((s : ℝ) - (r : ℝ)) := by
      rw [rawNetput_eq_sum_range hτ, rawNetput_eq_sum_range hτ]; linarith
    have hstep := min_zero_le_add_of_le hnet (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hr.2.le))
    have hle : sInf (g '' Set.Ico 0 s) ≤ min (rawNetput x τ u r) 0 :=
      csInf_le hbdd_Ico ⟨r, hr, rfl⟩
    change sInf (g '' Set.Ico 0 s) ≤ min (rawNetput x τ u s) 0 + ε; linarith

/-- For $t > 0$ and nonnegative service jumps $u_n \ge 0$, the closed-interval Skorokhod infimum
over $[0, t]$ coincides with the half-open infimum over $[0, t)$. -/
theorem rawWorkload_eq_sub_sInf_Ico {x : ℝ} (_hx : 0 ≤ x) {τ : ℕ → ℝ≥0} (hτ : IsValidArrivalSeq τ)
    {u : ℕ → ℝ} (hu : ∀ n, 0 ≤ u n) {t : ℝ≥0} (ht : 0 < t) :
    rawWorkload x τ u t =
      rawNetput x τ u t - sInf ((fun s : ℝ≥0 ↦ min (rawNetput x τ u s) 0) '' Set.Ico 0 t) := by
  rw [rawWorkload_apply, sInf_min_rawNetput_Icc_eq_Ico hτ hu ht]

/-! ### Part 3: Lindley Recursion and Càdlàg Regularity -/

/-- Pre-jump workload $W^x(\tau_n-)$ immediately before the $n$-th arrival epoch (`0`-indexed). -/
def preJumpWorkload (x : ℝ) (τ : ℕ → ℝ≥0) (u : ℕ → ℝ) : ℕ → ℝ
  | 0 => max (x - (τ 0 : ℝ)) 0
  | n + 1 => max (preJumpWorkload x τ u n + u n - ((τ (n + 1) : ℝ) - (τ n : ℝ))) 0
/-- Post-jump workload $W^x(\tau_n) = W^x(\tau_n-) + u_n$ at the $n$-th arrival epoch. -/
def postJumpWorkload (x : ℝ) (τ : ℕ → ℝ≥0) (u : ℕ → ℝ) (n : ℕ) : ℝ :=
  preJumpWorkload x τ u n + u n

@[simp, grind =] theorem preJumpWorkload_zero (x : ℝ) (τ : ℕ → ℝ≥0) (u : ℕ → ℝ) :
    preJumpWorkload x τ u 0 = max (x - (τ 0 : ℝ)) 0 := by rfl
@[simp, grind =] theorem preJumpWorkload_succ (x : ℝ) (τ : ℕ → ℝ≥0) (u : ℕ → ℝ) (n : ℕ) :
    preJumpWorkload x τ u (n + 1) =
      max (preJumpWorkload x τ u n + u n - ((τ (n + 1) : ℝ) - (τ n : ℝ))) 0 := by rfl
theorem postJumpWorkload_def :
    postJumpWorkload = fun (x : ℝ) (τ : ℕ → ℝ≥0) (u : ℕ → ℝ) (n : ℕ) ↦
      preJumpWorkload x τ u n + u n := by rfl
@[simp, grind =] theorem postJumpWorkload_apply (x : ℝ) (τ : ℕ → ℝ≥0) (u : ℕ → ℝ) (n : ℕ) :
    postJumpWorkload x τ u n = preJumpWorkload x τ u n + u n := by rfl
/-- Every pre-jump Lindley workload value is nonnegative. -/
@[simp] theorem preJumpWorkload_nonneg (x : ℝ) (τ : ℕ → ℝ≥0) (u : ℕ → ℝ) (n : ℕ) :
    0 ≤ preJumpWorkload x τ u n := by cases n <;> exact le_max_right _ 0
/-- Every post-jump Lindley workload value is nonnegative when $u_n \ge 0$. -/
theorem postJumpWorkload_nonneg (x : ℝ) (τ : ℕ → ℝ≥0) {u : ℕ → ℝ} {n : ℕ} (hun : 0 ≤ u n) :
    0 ≤ postJumpWorkload x τ u n := add_nonneg (preJumpWorkload_nonneg x τ u n) hun

/-- Joint Borel measurability of `preJumpWorkload` in $(\tau, u)$ for each arrival index $n$. -/
@[fun_prop] theorem measurable_preJumpWorkload (x : ℝ) (n : ℕ) :
    Measurable (fun p : (ℕ → ℝ≥0) × (ℕ → ℝ) ↦ preJumpWorkload x p.1 p.2 n) := by
  have hcoe : ∀ k : ℕ, Measurable (fun p : (ℕ → ℝ≥0) × (ℕ → ℝ) ↦ (p.1 k : ℝ)) := fun k ↦
    NNReal.continuous_coe.measurable.comp ((measurable_pi_apply k).comp measurable_fst)
  induction n with
  | zero => exact (measurable_const.sub (hcoe 0)).max measurable_const
  | succ n ih =>
    exact ((ih.add ((measurable_pi_apply n).comp measurable_snd)).sub
      ((hcoe (n + 1)).sub (hcoe n))).max measurable_const

/-- Joint Borel measurability of `postJumpWorkload` in $(\tau, u)$ for each arrival index $n$. -/
@[fun_prop] theorem measurable_postJumpWorkload (x : ℝ) (n : ℕ) :
    Measurable (fun p : (ℕ → ℝ≥0) × (ℕ → ℝ) ↦ postJumpWorkload x p.1 p.2 n) :=
  (measurable_preJumpWorkload x n).add ((measurable_pi_apply n).comp measurable_snd)

/-- Prefix congruence of `preJumpWorkload` on $\tau_0, \dots, \tau_n$ and $u_0, \dots, u_{n-1}$.
-/
theorem preJumpWorkload_congr (x : ℝ) {τ₁ τ₂ : ℕ → ℝ≥0} {u₁ u₂ : ℕ → ℝ} {n : ℕ}
    (hτ : ∀ k ≤ n, τ₁ k = τ₂ k) (hu : ∀ j < n, u₁ j = u₂ j) :
    preJumpWorkload x τ₁ u₁ n = preJumpWorkload x τ₂ u₂ n := by
  induction n with
  | zero => simp [hτ 0 le_rfl]
  | succ n ih =>
    simp only [preJumpWorkload_succ,
      ih (fun k hk ↦ hτ k (Nat.le_succ_of_le hk)) (fun j hj ↦ hu j (Nat.lt_succ_of_lt hj)),
      hu n (lt_add_one n), hτ (n + 1) le_rfl, hτ n (Nat.le_succ n)]

/-- Prefix congruence of `postJumpWorkload` in $\tau_0, \dots, \tau_n$ and $u_0, \dots, u_n$. -/
theorem postJumpWorkload_congr (x : ℝ) {τ₁ τ₂ : ℕ → ℝ≥0} {u₁ u₂ : ℕ → ℝ} {n : ℕ}
    (hτ : ∀ k ≤ n, τ₁ k = τ₂ k) (hu : ∀ j ≤ n, u₁ j = u₂ j) :
    postJumpWorkload x τ₁ u₁ n = postJumpWorkload x τ₂ u₂ n := by
  simp only [postJumpWorkload_apply,
    preJumpWorkload_congr x hτ fun j hj ↦ hu j hj.le, hu n le_rfl]

/-- Monotonicity of `preJumpWorkload` in the service-jump prefix $u_0, \dots, u_{n-1}$. -/
theorem preJumpWorkload_le_of_jump_le (x : ℝ) (τ : ℕ → ℝ≥0) {u₁ u₂ : ℕ → ℝ} {n : ℕ}
    (hu : ∀ j < n, u₁ j ≤ u₂ j) :
    preJumpWorkload x τ u₁ n ≤ preJumpWorkload x τ u₂ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [preJumpWorkload_succ]; refine max_le_max_right 0 ?_
    linarith [ih fun j hj ↦ hu j (Nat.lt_succ_of_lt hj), hu n (lt_add_one n)]

/-- Monotonicity of `postJumpWorkload` in the service-jump prefix $u_0, \dots, u_n$. -/
theorem postJumpWorkload_le_of_jump_le (x : ℝ) (τ : ℕ → ℝ≥0) {u₁ u₂ : ℕ → ℝ} {n : ℕ}
    (hu : ∀ j ≤ n, u₁ j ≤ u₂ j) :
    postJumpWorkload x τ u₁ n ≤ postJumpWorkload x τ u₂ n :=
  add_le_add (preJumpWorkload_le_of_jump_le x τ fun j hj ↦ hu j hj.le) (hu n le_rfl)

private lemma sub_min_zero_eq_max (z : ℝ) : z - min z 0 = max z 0 := by
  rcases le_total z 0 with hz | hz
  · rw [min_eq_left hz, max_eq_right hz, sub_self]
  · rw [min_eq_right hz, max_eq_left hz, sub_zero]

private lemma sInf_min_sub_Icc (C : ℝ) {a b : ℝ≥0} (hab : a ≤ b) :
    sInf ((fun s : ℝ≥0 ↦ min (C - (s : ℝ)) 0) '' Set.Icc a b) = min (C - (b : ℝ)) 0 := by
  have hbdd : BddBelow ((fun s : ℝ≥0 ↦ min (C - (s : ℝ)) 0) '' Set.Icc a b) :=
    ⟨min (C - (b : ℝ)) 0, fun _ ⟨s, hs, h⟩ ↦
      h ▸ min_le_min_right 0 (sub_le_sub_left (NNReal.coe_le_coe.mpr hs.2) C)⟩
  exact le_antisymm (csInf_le hbdd ⟨b, Set.right_mem_Icc.mpr hab, rfl⟩)
    (le_csInf ⟨min (C - (b : ℝ)) 0, ⟨b, Set.right_mem_Icc.mpr hab, rfl⟩⟩ fun _ ⟨s, hs, h⟩ ↦
      h ▸ min_le_min_right 0 (sub_le_sub_left (NNReal.coe_le_coe.mpr hs.2) C))

private lemma sInf_min_sub_Ico (C : ℝ) {a b : ℝ≥0} (hab : a < b) :
    sInf ((fun s : ℝ≥0 ↦ min (C - (s : ℝ)) 0) '' Set.Ico a b) = min (C - (b : ℝ)) 0 := by
  have hbdd : BddBelow ((fun s : ℝ≥0 ↦ min (C - (s : ℝ)) 0) '' Set.Ico a b) :=
    ⟨min (C - (b : ℝ)) 0, fun _ ⟨s, hs, h⟩ ↦
      h ▸ min_le_min_right 0 (sub_le_sub_left (NNReal.coe_le_coe.mpr hs.2.le) C)⟩
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    (le_csInf ⟨min (C - (a : ℝ)) 0, ⟨a, Set.left_mem_Ico.mpr hab, rfl⟩⟩ fun _ ⟨s, hs, h⟩ ↦
      h ▸ min_le_min_right 0 (sub_le_sub_left (NNReal.coe_le_coe.mpr hs.2.le) C))
  rcases exists_mem_Ico_close hab hε with ⟨r, hr, hdiff⟩
  have hle := csInf_le hbdd ⟨r, hr, rfl⟩
  have hnet : C - (r : ℝ) ≤ (C - (b : ℝ)) + ((b : ℝ) - (r : ℝ)) := by linarith
  linarith [min_zero_le_add_of_le hnet (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hr.2.le))]

/-- Prior to the first arrival $\tau_0$, the reflected workload equals $\max(x - t, 0)$. -/
theorem rawWorkload_of_lt_first {x : ℝ} (_hx : 0 ≤ x) {τ : ℕ → ℝ≥0} (hτ : IsValidArrivalSeq τ)
    {u : ℕ → ℝ} (_hu : ∀ n, 0 ≤ u n) {t : ℝ≥0} (ht : t < τ 0) :
    rawWorkload x τ u t = max (x - (t : ℝ)) 0 := by
  have h_img : ((fun s : ℝ≥0 ↦ min (rawNetput x τ u s) 0) '' Set.Icc 0 t) =
      ((fun s : ℝ≥0 ↦ min (x - (s : ℝ)) 0) '' Set.Icc 0 t) :=
    Set.image_congr fun s hs ↦ by
      rw [rawNetput_eq_sum_range hτ, arrivalCountSeq_eq_zero_of_lt hτ (hs.2.trans_lt ht),
        Finset.range_zero, Finset.sum_empty, add_zero]
  rw [rawWorkload_apply, h_img, sInf_min_sub_Icc x zero_le, rawNetput_eq_sum_range hτ,
    arrivalCountSeq_eq_zero_of_lt hτ ht, Finset.range_zero, Finset.sum_empty, add_zero,
    sub_min_zero_eq_max]

private lemma sInf_min_rawNetput_nonpos {x : ℝ} (hx : 0 ≤ x) {τ : ℕ → ℝ≥0}
    (hτ : IsValidArrivalSeq τ) {u : ℕ → ℝ} (hu : ∀ n, 0 ≤ u n) (t : ℝ≥0) :
    sInf ((fun s : ℝ≥0 ↦ min (rawNetput x τ u s) 0) '' Set.Icc 0 t) ≤ 0 := by
  have h0 : min (rawNetput x τ u 0) 0 = 0 := by rw [rawNetput_zero hτ.pos, min_eq_right hx]
  exact (csInf_le (bddBelow_image_min_rawNetput hτ hu (S := Set.Icc 0 t) fun _ hs ↦ hs.2)
    ⟨0, ⟨zero_le, zero_le⟩, rfl⟩).trans_eq h0

private lemma min_min_zero_of_nonpos {a b : ℝ} (ha : a ≤ 0) : min a (min b 0) = min a b := by
  rw [← min_assoc, min_eq_left ((min_le_left a b).trans ha)]

private lemma sInf_min_rawNetput_at_arrival {x : ℝ} (hx : 0 ≤ x) {τ : ℕ → ℝ≥0}
    (hτ : IsValidArrivalSeq τ) {u : ℕ → ℝ} (hu : ∀ n, 0 ≤ u n) (n : ℕ) :
    sInf ((fun s : ℝ≥0 ↦ min (rawNetput x τ u s) 0) '' Set.Icc 0 (τ n)) =
      (x + (∑ k ∈ Finset.range n, u k) - (τ n : ℝ)) - preJumpWorkload x τ u n := by
  let g : ℝ≥0 → ℝ := fun s ↦ min (rawNetput x τ u s) 0
  induction n with
  | zero =>
    rw [sInf_min_rawNetput_Icc_eq_Ico hτ hu (hτ.pos 0)]
    have h_img : g '' Set.Ico 0 (τ 0) =
        ((fun s : ℝ≥0 ↦ min (x - (s : ℝ)) 0) '' Set.Ico 0 (τ 0)) :=
      Set.image_congr fun s hs ↦ by
        simp only [g, rawNetput_eq_sum_range hτ, arrivalCountSeq_eq_zero_of_lt hτ hs.2,
          Finset.range_zero, Finset.sum_empty, add_zero]
    rw [h_img, sInf_min_sub_Ico x (hτ.pos 0), Finset.range_zero, Finset.sum_empty, add_zero,
      preJumpWorkload_zero]
    linarith [sub_min_zero_eq_max (x - (τ 0 : ℝ))]
  | succ n ih =>
    have hlt : τ n < τ (n + 1) := hτ.strictMono (lt_add_one n)
    rw [sInf_min_rawNetput_Icc_eq_Ico hτ hu (hτ.pos (n + 1))]
    have h_split : Set.Ico 0 (τ (n + 1)) = Set.Icc 0 (τ n) ∪ Set.Ico (τ n) (τ (n + 1)) := by
      ext s; simp only [Set.mem_Ico, Set.mem_union, Set.mem_Icc]
      exact ⟨fun hs ↦ (le_or_gt s (τ n)).imp (fun hle ↦ ⟨hs.1, hle⟩) fun hgt ↦ ⟨hgt.le, hs.2⟩,
        fun h ↦ h.elim (fun h1 ↦ ⟨h1.1, h1.2.trans_lt hlt⟩) fun h2 ↦ ⟨zero_le.trans h2.1, h2.2⟩⟩
    rw [h_split, Set.image_union, csInf_union
      (bddBelow_image_min_rawNetput hτ hu (S := Set.Icc 0 (τ n)) fun _ hs ↦ hs.2)
      ⟨g 0, ⟨0, ⟨zero_le, zero_le⟩, rfl⟩⟩
      (bddBelow_image_min_rawNetput hτ hu (S := Set.Ico (τ n) (τ (n + 1))) fun _ hs ↦ hs.2.le)
      ⟨g (τ n), ⟨τ n, ⟨le_rfl, hlt⟩, rfl⟩⟩]
    have h_img : g '' Set.Ico (τ n) (τ (n + 1)) =
        ((fun s : ℝ≥0 ↦ min ((x + ∑ k ∈ Finset.range (n + 1), u k) - (s : ℝ)) 0) ''
          Set.Ico (τ n) (τ (n + 1))) :=
      Set.image_congr fun s hs ↦ by
        simp only [g, rawNetput_eq_sum_range hτ, arrivalCountSeq_eq_succ_of_mem_Ico hτ hs.1 hs.2]
    change min (sInf (g '' Set.Icc 0 (τ n))) (sInf (g '' Set.Ico (τ n) (τ (n + 1)))) = _
    rw [h_img, sInf_min_sub_Ico _ hlt,
      min_min_zero_of_nonpos (sInf_min_rawNetput_nonpos hx hτ hu (τ n)), ih,
      Finset.sum_range_succ, preJumpWorkload_succ]
    set L_prev := x + (∑ k ∈ Finset.range n, u k) - (τ n : ℝ)
    set L_next := x + ((∑ k ∈ Finset.range n, u k) + u n) - (τ (n + 1) : ℝ)
    have hdiff : L_next - (L_prev - preJumpWorkload x τ u n) =
        preJumpWorkload x τ u n + u n - ((τ (n + 1) : ℝ) - (τ n : ℝ)) := by
      dsimp [L_prev, L_next]; ring
    rw [← hdiff]
    rcases le_total (L_prev - preJumpWorkload x τ u n) L_next with hle | hle
    · rw [min_eq_left hle, max_eq_left (sub_nonneg.mpr hle)]; ring
    · rw [min_eq_right hle, max_eq_right (sub_nonpos.mpr hle), sub_zero]

/-- On $[\tau_n, \tau_{n+1})$, the reflected workload decays linearly at unit rate from
`postJumpWorkload x τ u n` until absorbed at $0$. -/
theorem rawWorkload_of_mem_Ico {x : ℝ} (hx : 0 ≤ x) {τ : ℕ → ℝ≥0} (hτ : IsValidArrivalSeq τ)
    {u : ℕ → ℝ} (hu : ∀ n, 0 ≤ u n) {n : ℕ} {t : ℝ≥0} (h1 : τ n ≤ t) (h2 : t < τ (n + 1)) :
    rawWorkload x τ u t = max (postJumpWorkload x τ u n - ((t : ℝ) - (τ n : ℝ))) 0 := by
  let g : ℝ≥0 → ℝ := fun s ↦ min (rawNetput x τ u s) 0
  have h_sInf : sInf (g '' Set.Icc 0 t) =
      min (sInf (g '' Set.Icc 0 (τ n))) (sInf (g '' Set.Icc (τ n) t)) := by
    rw [← Set.Icc_union_Icc_eq_Icc (zero_le : 0 ≤ τ n) h1, Set.image_union]
    exact csInf_union (bddBelow_image_min_rawNetput hτ hu (S := Set.Icc 0 (τ n)) fun _ hs ↦ hs.2)
      ⟨g 0, ⟨0, ⟨zero_le, zero_le⟩, rfl⟩⟩
      (bddBelow_image_min_rawNetput hτ hu (S := Set.Icc (τ n) t) fun _ hs ↦ hs.2)
      ⟨g t, ⟨t, ⟨h1, le_rfl⟩, rfl⟩⟩
  have h_img : g '' Set.Icc (τ n) t =
      ((fun s : ℝ≥0 ↦ min ((x + ∑ k ∈ Finset.range (n + 1), u k) - (s : ℝ)) 0) ''
        Set.Icc (τ n) t) :=
    Set.image_congr fun s hs ↦ by
      simp only [g, rawNetput_eq_sum_range hτ,
        arrivalCountSeq_eq_succ_of_mem_Ico hτ hs.1 (hs.2.trans_lt h2)]
  have hnet_t : rawNetput x τ u t = (x + ∑ k ∈ Finset.range (n + 1), u k) - (t : ℝ) := by
    rw [rawNetput_eq_sum_range hτ, arrivalCountSeq_eq_succ_of_mem_Ico hτ h1 h2]
  rw [rawWorkload_apply, show ((fun s : ℝ≥0 ↦ min (rawNetput x τ u s) 0) '' Set.Icc 0 t) =
    g '' Set.Icc 0 t from rfl, h_sInf, h_img, sInf_min_sub_Icc _ h1, ← hnet_t,
    min_min_zero_of_nonpos (sInf_min_rawNetput_nonpos hx hτ hu (τ n)),
    sInf_min_rawNetput_at_arrival hx hτ hu n, hnet_t, Finset.sum_range_succ,
    postJumpWorkload_apply]
  set A := (x + (∑ k ∈ Finset.range n, u k) - (τ n : ℝ)) - preJumpWorkload x τ u n
  set B := (x + ((∑ k ∈ Finset.range n, u k) + u n)) - (t : ℝ)
  rw [← show B - A = preJumpWorkload x τ u n + u n - ((t : ℝ) - (τ n : ℝ)) by dsimp [A, B]; ring]
  rcases le_total A B with hle | hle
  · rw [min_eq_left hle, max_eq_left (sub_nonneg.mpr hle)]
  · rw [min_eq_right hle, max_eq_right (sub_nonpos.mpr hle), sub_self]

/-- At arrival $\tau_n$, the reflected workload equals `postJumpWorkload x τ u n`. -/
theorem rawWorkload_at_arrival {x : ℝ} (hx : 0 ≤ x) {τ : ℕ → ℝ≥0} (hτ : IsValidArrivalSeq τ)
    {u : ℕ → ℝ} (hu : ∀ n, 0 ≤ u n) (n : ℕ) :
    rawWorkload x τ u (τ n) = postJumpWorkload x τ u n := by
  rw [rawWorkload_of_mem_Ico hx hτ hu le_rfl (hτ.strictMono (lt_add_one n)), sub_self, sub_zero,
    max_eq_left (postJumpWorkload_nonneg x τ (hu n))]

/-- Nonnegativity of `rawWorkload` at every time $t \in \mathbb{R}_{\ge 0}$. -/
theorem rawWorkload_nonneg {x : ℝ} (hx : 0 ≤ x) {τ : ℕ → ℝ≥0} (hτ : IsValidArrivalSeq τ)
    {u : ℕ → ℝ} (hu : ∀ n, 0 ≤ u n) (t : ℝ≥0) : 0 ≤ rawWorkload x τ u t := by
  cases hk : arrivalCountSeq τ t with
  | zero =>
    rw [rawWorkload_of_lt_first hx hτ hu ((arrivalCountSeq_eq_zero_iff hτ).mp hk)]
    exact le_max_right _ 0
  | succ n =>
    rcases (arrivalCountSeq_eq_succ_iff hτ).mp hk with ⟨h1, h2⟩
    rw [rawWorkload_of_mem_Ico hx hτ hu h1 h2]; exact le_max_right _ 0

/-- Linear lower bound $x - t \le W^x_t$ for every valid trajectory with nonnegative jumps. -/
theorem rawWorkload_ge_sub {x : ℝ} (hx : 0 ≤ x) {τ : ℕ → ℝ≥0} (hτ : IsValidArrivalSeq τ)
    {u : ℕ → ℝ} (hu : ∀ n, 0 ≤ u n) (t : ℝ≥0) : x - (t : ℝ) ≤ rawWorkload x τ u t := by
  have hM := sInf_min_rawNetput_nonpos hx hτ hu t
  have hsum : 0 ≤ ∑ n ∈ Finset.range (arrivalCountSeq τ t), u n :=
    Finset.sum_nonneg fun n _ ↦ hu n
  rw [rawWorkload_apply, rawNetput_eq_sum_range hτ]; linarith

private lemma nhdsLT_zero_nnreal : (𝓝[<] (0 : ℝ≥0)) = ⊥ := by
  rw [show Set.Iio (0 : ℝ≥0) = ∅ by ext x; simp, nhdsWithin_empty]

private lemma continuous_max_sub_coe (C c : ℝ) :
    Continuous (fun s : ℝ≥0 ↦ max (C - ((s : ℝ) - c)) 0) :=
  (continuous_const.sub (NNReal.continuous_coe.sub continuous_const)).max continuous_const

private lemma tendsto_nhdsLT_rawWorkload_at_arrival {x : ℝ} (hx : 0 ≤ x) {τ : ℕ → ℝ≥0}
    (hτ : IsValidArrivalSeq τ) {u : ℕ → ℝ} (hu : ∀ n, 0 ≤ u n) (n : ℕ) :
    Tendsto (rawWorkload x τ u) (𝓝[<] (τ n)) (𝓝 (preJumpWorkload x τ u n)) := by
  cases n with
  | zero =>
    refine (((continuous_const.sub NNReal.continuous_coe).max
      continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : s < τ 0)
    exact (rawWorkload_of_lt_first hx hτ hu hs).symm
  | succ n =>
    have hlim : Tendsto
        (fun s : ℝ≥0 ↦ max (postJumpWorkload x τ u n - ((s : ℝ) - (τ n : ℝ))) 0)
        (𝓝[<] (τ (n + 1))) (𝓝 (preJumpWorkload x τ u (n + 1))) := by
      simpa [preJumpWorkload_succ, postJumpWorkload_apply] using
        (continuous_max_sub_coe _ _).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    refine hlim.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (hτ.strictMono (lt_add_one n))] with s hs
    exact (rawWorkload_of_mem_Ico hx hτ hu hs.1.le hs.2).symm

/-- For every $x \ge 0$, valid arrival sequence $\tau$, and nonnegative jump sequence $u$, the
reflected workload trajectory `rawWorkload x τ u` is càdlàg on $\mathbb{R}_{\ge 0}$. -/
theorem isCadlag_rawWorkload {x : ℝ} (hx : 0 ≤ x) {τ : ℕ → ℝ≥0} (hτ : IsValidArrivalSeq τ)
    {u : ℕ → ℝ} (hu : ∀ n, 0 ≤ u n) : IsCadlag (rawWorkload x τ u) where
  isRightContinuous t := by
    change Tendsto (rawWorkload x τ u) (𝓝[>] t) (𝓝 (rawWorkload x τ u t))
    cases hk : arrivalCountSeq τ t with
    | zero =>
      have ht : t < τ 0 := (arrivalCountSeq_eq_zero_iff hτ).mp hk
      rw [rawWorkload_of_lt_first hx hτ hu ht]
      refine (((continuous_const.sub NNReal.continuous_coe).max
        continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [Ioo_mem_nhdsGT ht] with s hs
      exact (rawWorkload_of_lt_first hx hτ hu hs.2).symm
    | succ n =>
      rcases (arrivalCountSeq_eq_succ_iff hτ).mp hk with ⟨h1, h2⟩
      rw [rawWorkload_of_mem_Ico hx hτ hu h1 h2]
      refine ((continuous_max_sub_coe _ _).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds).congr' ?_
      filter_upwards [Ioo_mem_nhdsGT h2] with s hs
      exact (rawWorkload_of_mem_Ico hx hτ hu (h1.trans hs.1.le) hs.2).symm
  tendsto_nhdsLT t := by
    rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with rfl | _
    · exact ⟨x, by rw [nhdsLT_zero_nnreal]; exact tendsto_bot⟩
    · cases hk : arrivalCountSeq τ t with
      | zero =>
        have ht : t < τ 0 := (arrivalCountSeq_eq_zero_iff hτ).mp hk
        refine ⟨max (x - (t : ℝ)) 0, (((continuous_const.sub NNReal.continuous_coe).max
          continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_⟩
        filter_upwards [self_mem_nhdsWithin] with s (hs : s < t)
        exact (rawWorkload_of_lt_first hx hτ hu (hs.trans ht)).symm
      | succ n =>
        rcases (arrivalCountSeq_eq_succ_iff hτ).mp hk with ⟨h1, h2⟩
        rcases eq_or_lt_of_le h1 with rfl | h1_lt
        · exact ⟨preJumpWorkload x τ u n, tendsto_nhdsLT_rawWorkload_at_arrival hx hτ hu n⟩
        · refine ⟨max (postJumpWorkload x τ u n - ((t : ℝ) - (τ n : ℝ))) 0,
            ((continuous_max_sub_coe _ _).continuousAt.tendsto.mono_left
              nhdsWithin_le_nhds).congr' ?_⟩
          filter_upwards [Ioo_mem_nhdsLT h1_lt] with s hs
          exact (rawWorkload_of_mem_Ico hx hτ hu hs.1.le (hs.2.trans h2)).symm

/-! ### Part 4: Non-Explosion Errata Counterexample -/

/-- Counterexample showing that $0 < \tau_0 < \tau_1 < \cdots$ without $\tau_n \to \infty$
fails to produce càdlàg workload paths: for $\tau_n = 1 - 2^{-(n+1)}$, $u_n = 1$, and $x = 1$,
`rawWorkload 1 τ u` is unbounded on $[0, 1)$ and therefore fails `IsCadlag`. -/
theorem exists_strictMono_pos_not_isCadlag_rawWorkload :
    ∃ (τ : ℕ → ℝ≥0) (u : ℕ → ℝ),
      (∀ n, 0 < τ n) ∧ StrictMono τ ∧ (∀ n, u n = 1) ∧ ¬ IsCadlag (rawWorkload 1 τ u) := by
  have hpow_le : ∀ n : ℕ, (1 / 2 : ℝ) ^ (n + 1) ≤ 1 / 2 := fun n ↦ by
    simpa only [pow_one] using
      pow_le_pow_of_le_one (by positivity : (0 : ℝ) ≤ 1 / 2) (by norm_num) (Nat.succ_pos n)
  let τ : ℕ → ℝ≥0 := fun n ↦ ⟨1 - (1 / 2 : ℝ) ^ (n + 1), by linarith [hpow_le n]⟩
  let u : ℕ → ℝ := fun _ ↦ 1
  have hτ_pos : ∀ n, 0 < τ n := fun n ↦
    NNReal.coe_pos.mp (by change 0 < 1 - _; linarith [hpow_le n])
  have hτ_mono : StrictMono τ := strictMono_nat_of_lt_succ fun n ↦ by
    rw [← NNReal.coe_lt_coe]; change 1 - (1 / 2 : ℝ) ^ (n + 1) < 1 - (1 / 2 : ℝ) ^ (n + 2)
    have hlt : (1 / 2 : ℝ) ^ (n + 2) < (1 / 2 : ℝ) ^ (n + 1) :=
      pow_lt_pow_right_of_lt_one₀ (by positivity) (by norm_num) (lt_add_one (n + 1))
    linarith
  have hτ_lt_one : ∀ n, τ n < 1 := fun n ↦ by
    rw [← NNReal.coe_lt_coe]; change 1 - (1 / 2 : ℝ) ^ (n + 1) < 1
    linarith [show (0 : ℝ) < (1 / 2 : ℝ) ^ (n + 1) by positivity]
  refine ⟨τ, u, hτ_pos, hτ_mono, fun _ ↦ rfl, fun hcad ↦ ?_⟩
  have hnet_nonneg : ∀ m : ℕ, ∀ s ∈ Set.Icc 0 (τ m), 0 ≤ rawNetput 1 τ u s := fun m s hs ↦ by
    have hsum : (∑' n : ℕ, if τ n ≤ s then u n else 0) =
        ∑ n ∈ Finset.range (m + 1), if τ n ≤ s then u n else 0 :=
      tsum_eq_sum fun n hn ↦ by
        have hm_lt : m < n := by
          by_contra! hle; exact hn (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
        simp [not_le_of_gt (hs.2.trans_lt (hτ_mono hm_lt))]
    have hsum_nn : 0 ≤ ∑ n ∈ Finset.range (m + 1), if τ n ≤ s then u n else 0 :=
      Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num [u]
    have hs_lt_one : (s : ℝ) < 1 := NNReal.coe_lt_coe.mpr (hs.2.trans_lt (hτ_lt_one m))
    rw [rawNetput_apply, hsum]; linarith
  have hw_ge : ∀ m : ℕ, (m : ℝ) + 1 ≤ rawWorkload 1 τ u (τ m) := fun m ↦ by
    have h_img : ((fun s : ℝ≥0 ↦ min (rawNetput 1 τ u s) 0) '' Set.Icc 0 (τ m)) = {0} := by
      ext y; simp only [Set.mem_image, Set.mem_singleton_iff]
      exact ⟨fun ⟨s, hs, hy⟩ ↦ hy ▸ min_eq_right (hnet_nonneg m s hs),
        fun hy ↦ ⟨0, ⟨zero_le, zero_le⟩,
          (min_eq_right (hnet_nonneg m 0 ⟨zero_le, zero_le⟩)).trans hy.symm⟩⟩
    have hsum : (∑' n : ℕ, if τ n ≤ τ m then u n else 0) = (m : ℝ) + 1 := by
      rw [tsum_eq_sum (s := Finset.range (m + 1)) fun n hn ↦ ?_]
      · have h_on : ∀ n ∈ Finset.range (m + 1), (if τ n ≤ τ m then u n else 0) = 1 :=
          fun n hn ↦ by simp [hτ_mono.monotone (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)), u]
        rw [Finset.sum_congr rfl h_on]; simp
      · have hm_lt : m < n := by
          by_contra! hle; exact hn (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
        simp [not_le_of_gt (hτ_mono hm_lt)]
    have hτ_le_one : (τ m : ℝ) ≤ 1 := NNReal.coe_le_coe.mpr (hτ_lt_one m).le
    rw [rawWorkload_apply, h_img, csInf_singleton, sub_zero, rawNetput_apply, hsum]; linarith
  rcases (isBounded_image_Iic_of_isCadlag hcad 1).bddAbove with ⟨C, hC⟩
  rcases exists_nat_gt C with ⟨m, hm⟩
  linarith [hw_ge m, hC ⟨τ m, (hτ_lt_one m).le, rfl⟩]

/-! ### Part 5: Bundled `SkorokhodSpace ℝ` Path, `truncateBefore`, and Joint `leftLim` -/

private lemma measurable_into_skorokhodSpace {α : Type*} [MeasurableSpace α]
    {F : α → SkorokhodSpace ℝ} (hF : ∀ t : ℝ≥0, Measurable (fun a ↦ F a t)) : Measurable F := by
  rw [measurable_iff_comap_le]
  change MeasurableSpace.comap F (inferInstance : MeasurableSpace (SkorokhodSpace ℝ)) ≤ _
  rw [SkorokhodSpace.instMeasurableSpace_eq_cylindricalMeasurableSpace,
    SkorokhodSpace.cylindricalMeasurableSpace_def, MeasurableSpace.comap_iSup]
  refine iSup_le fun t ↦ ?_
  rw [MeasurableSpace.comap_comp]; exact measurable_iff_comap_le.mp (hF t)

/-- Canonical càdlàg workload path in `SkorokhodSpace ℝ` equal to `rawWorkload x τ u` when
$x \ge 0$, $\tau$ is valid, and $u_n \ge 0$ for all $n$, and equal to `SkorokhodSpace.const x`
otherwise. -/
noncomputable def workloadPath (x : ℝ) (τ : ℕ → ℝ≥0) (u : ℕ → ℝ) : SkorokhodSpace ℝ := by
  classical
  exact if h : 0 ≤ x ∧ IsValidArrivalSeq τ ∧ ∀ n, 0 ≤ u n then
    ⟨rawWorkload x τ u, isCadlag_rawWorkload h.1 h.2.1 h.2.2⟩
  else SkorokhodSpace.const x

theorem workloadPath_of_valid {x : ℝ} (hx : 0 ≤ x) {τ : ℕ → ℝ≥0} (hτ : IsValidArrivalSeq τ)
    {u : ℕ → ℝ} (hu : ∀ n, 0 ≤ u n) :
    workloadPath x τ u = ⟨rawWorkload x τ u, isCadlag_rawWorkload hx hτ hu⟩ := by
  have hv : 0 ≤ x ∧ IsValidArrivalSeq τ ∧ ∀ n, 0 ≤ u n := ⟨hx, hτ, hu⟩
  unfold workloadPath; split_ifs; rfl
/-- Pointwise evaluation of `workloadPath` on valid inputs equals `rawWorkload`. -/
theorem workloadPath_apply_of_valid {x : ℝ} (hx : 0 ≤ x) {τ : ℕ → ℝ≥0}
    (hτ : IsValidArrivalSeq τ) {u : ℕ → ℝ} (hu : ∀ n, 0 ≤ u n) (t : ℝ≥0) :
    workloadPath x τ u t = rawWorkload x τ u t := by
  rw [workloadPath_of_valid hx hτ hu, SkorokhodSpace.coe_mk]
theorem workloadPath_of_not_valid {x : ℝ} {τ : ℕ → ℝ≥0} {u : ℕ → ℝ}
    (h : ¬ (0 ≤ x ∧ IsValidArrivalSeq τ ∧ ∀ n, 0 ≤ u n)) :
    workloadPath x τ u = SkorokhodSpace.const x := by
  unfold workloadPath; split_ifs; rfl

/-- For every $x \ge 0$, `workloadPath x τ u 0 = x`. -/
@[simp] theorem workloadPath_zero {x : ℝ} (hx : 0 ≤ x) (τ : ℕ → ℝ≥0) (u : ℕ → ℝ) :
    workloadPath x τ u 0 = x := by
  by_cases h : 0 ≤ x ∧ IsValidArrivalSeq τ ∧ ∀ n, 0 ≤ u n
  · rw [workloadPath_apply_of_valid h.1 h.2.1 h.2.2, rawWorkload_zero hx h.2.1.pos]
  · rw [workloadPath_of_not_valid h, SkorokhodSpace.const_apply]
/-- Initial condition `workloadPath x τ u 0 = x` on valid primitives. -/
theorem workloadPath_zero_of_valid {x : ℝ} (hx : 0 ≤ x) {τ : ℕ → ℝ≥0}
    (_hτ : IsValidArrivalSeq τ) {u : ℕ → ℝ} (_hu : ∀ n, 0 ≤ u n) :
    workloadPath x τ u 0 = x := workloadPath_zero hx τ u
/-- Nonnegativity of `workloadPath x τ u t` whenever $x \ge 0$. -/
theorem workloadPath_nonneg {x : ℝ} (hx : 0 ≤ x) (τ : ℕ → ℝ≥0) (u : ℕ → ℝ) (t : ℝ≥0) :
    0 ≤ workloadPath x τ u t := by
  by_cases h : 0 ≤ x ∧ IsValidArrivalSeq τ ∧ ∀ n, 0 ≤ u n
  · rw [workloadPath_apply_of_valid h.1 h.2.1 h.2.2]; exact rawWorkload_nonneg h.1 h.2.1 h.2.2 t
  · rw [workloadPath_of_not_valid h, SkorokhodSpace.const_apply]; exact hx

/-- Explicit formula for `workloadPath` prior to $\tau_0$ on valid inputs. -/
theorem workloadPath_of_lt_first {x : ℝ} (hx : 0 ≤ x) {τ : ℕ → ℝ≥0} (hτ : IsValidArrivalSeq τ)
    {u : ℕ → ℝ} (hu : ∀ n, 0 ≤ u n) {t : ℝ≥0} (ht : t < τ 0) :
    workloadPath x τ u t = max (x - (t : ℝ)) 0 := by
  rw [workloadPath_apply_of_valid hx hτ hu, rawWorkload_of_lt_first hx hτ hu ht]
/-- Explicit piecewise-linear formula for `workloadPath` on $[\tau_n, \tau_{n+1})$. -/
theorem workloadPath_of_mem_Ico {x : ℝ} (hx : 0 ≤ x) {τ : ℕ → ℝ≥0} (hτ : IsValidArrivalSeq τ)
    {u : ℕ → ℝ} (hu : ∀ n, 0 ≤ u n) {n : ℕ} {t : ℝ≥0} (h1 : τ n ≤ t) (h2 : t < τ (n + 1)) :
    workloadPath x τ u t = max (postJumpWorkload x τ u n - ((t : ℝ) - (τ n : ℝ))) 0 := by
  rw [workloadPath_apply_of_valid hx hτ hu, rawWorkload_of_mem_Ico hx hτ hu h1 h2]

/-- At arrival $\tau_n$, `(workloadPath x τ u).leftLim (τ n)` equals `preJumpWorkload x τ u n`. -/
theorem leftLim_workloadPath_at_arrival {x : ℝ} (hx : 0 ≤ x) {τ : ℕ → ℝ≥0}
    (hτ : IsValidArrivalSeq τ) {u : ℕ → ℝ} (hu : ∀ n, 0 ≤ u n) (n : ℕ) :
    (workloadPath x τ u).leftLim (τ n) = preJumpWorkload x τ u n := by
  refine (workloadPath x τ u).leftLim_eq_of_tendsto_nhdsLT (hτ.pos n) ?_
  rw [workloadPath_of_valid hx hτ hu]; exact tendsto_nhdsLT_rawWorkload_at_arrival hx hτ hu n
/-- At arrival $\tau_n$, `workloadPath x τ u (τ n)` equals `postJumpWorkload x τ u n`. -/
theorem workloadPath_at_arrival {x : ℝ} (hx : 0 ≤ x) {τ : ℕ → ℝ≥0} (hτ : IsValidArrivalSeq τ)
    {u : ℕ → ℝ} (hu : ∀ n, 0 ≤ u n) (n : ℕ) :
    workloadPath x τ u (τ n) = postJumpWorkload x τ u n := by
  rw [workloadPath_apply_of_valid hx hτ hu, rawWorkload_at_arrival hx hτ hu n]
/-- Jump size of `workloadPath` at arrival epoch $\tau_n$ equals $u_n$. -/
theorem workloadPath_jump_at_arrival {x : ℝ} (hx : 0 ≤ x) {τ : ℕ → ℝ≥0}
    (hτ : IsValidArrivalSeq τ) {u : ℕ → ℝ} (hu : ∀ n, 0 ≤ u n) (n : ℕ) :
    workloadPath x τ u (τ n) - (workloadPath x τ u).leftLim (τ n) = u n := by
  rw [workloadPath_at_arrival hx hτ hu n, leftLim_workloadPath_at_arrival hx hτ hu n,
    postJumpWorkload_apply, add_sub_cancel_left]

/-- Joint Borel measurability of $(\tau, u) \mapsto \mathrm{workloadPath}(x, \tau, u)$. -/
@[fun_prop] theorem measurable_workloadPath (x : ℝ) :
    Measurable (fun p : (ℕ → ℝ≥0) × (ℕ → ℝ) ↦ workloadPath x p.1 p.2) := by
  classical
  refine measurable_into_skorokhodSpace fun t ↦ ?_
  by_cases hx : 0 ≤ x
  · let V : Set ((ℕ → ℝ≥0) × (ℕ → ℝ)) := {p | IsValidArrivalSeq p.1 ∧ ∀ n, 0 ≤ p.2 n}
    have hV_meas : MeasurableSet V := by
      rw [show V = ({τ | IsValidArrivalSeq τ} ×ˢ Set.univ) ∩
        ⋂ n : ℕ, {p : (ℕ → ℝ≥0) × (ℕ → ℝ) | 0 ≤ p.2 n} by ext p; simp [V]]
      exact (measurableSet_isValidArrivalSeq.prod MeasurableSet.univ).inter
        (MeasurableSet.iInter fun n ↦
          measurableSet_le measurable_const ((measurable_pi_apply n).comp measurable_snd))
    let piece : ℕ → ((ℕ → ℝ≥0) × (ℕ → ℝ)) → ℝ
      | 0, _ => max (x - (t : ℝ)) 0
      | n + 1, p => max (postJumpWorkload x p.1 p.2 n - ((t : ℝ) - (p.1 n : ℝ))) 0
    have hpiece_meas : ∀ k : ℕ, Measurable (piece k) := fun k ↦ by
      cases k with
      | zero => exact measurable_const
      | succ n =>
        exact ((measurable_postJumpWorkload x n).sub (measurable_const.sub
          (NNReal.continuous_coe.measurable.comp
            ((measurable_pi_apply n).comp measurable_fst)))).max measurable_const
    let idx : (ℕ → ℝ≥0) × (ℕ → ℝ) → ℕ :=
      fun p ↦ {τ : ℕ → ℝ≥0 | IsValidArrivalSeq τ}.indicator (fun τ ↦ arrivalCountSeq τ t) p.1
    have hbranch_meas : Measurable (fun p ↦ piece (idx p) p) :=
      (measurable_from_prod_countable_right
        (f := fun q : ℕ × ((ℕ → ℝ≥0) × (ℕ → ℝ)) ↦ piece q.1 q.2) hpiece_meas).comp
        (((measurable_arrivalCountSeq t).comp measurable_fst).prodMk measurable_id)
    have heq : (fun p : (ℕ → ℝ≥0) × (ℕ → ℝ) ↦ workloadPath x p.1 p.2 t) =
        V.piecewise (fun p ↦ piece (idx p) p) (fun _ ↦ x) := by
      ext p; by_cases hp : p ∈ V
      · simp only [Set.piecewise, hp, ↓reduceIte]; rcases hp with ⟨hτ, hu⟩
        rw [show idx p = arrivalCountSeq p.1 t from Set.indicator_of_mem hτ _]
        cases hk : arrivalCountSeq p.1 t with
        | zero => exact workloadPath_of_lt_first hx hτ hu ((arrivalCountSeq_eq_zero_iff hτ).mp hk)
        | succ n =>
          rcases (arrivalCountSeq_eq_succ_iff hτ).mp hk with ⟨h1, h2⟩
          exact workloadPath_of_mem_Ico hx hτ hu h1 h2
      · simp only [Set.piecewise, hp, ↓reduceIte]
        rw [workloadPath_of_not_valid fun hv ↦ hp ⟨hv.2.1, hv.2.2⟩, SkorokhodSpace.const_apply]
    rw [heq]; exact Measurable.piecewise hV_meas hbranch_meas measurable_const
  · rw [show (fun p : (ℕ → ℝ≥0) × (ℕ → ℝ) ↦ workloadPath x p.1 p.2 t) = fun _ ↦ x by
      ext p; rw [workloadPath_of_not_valid fun hv ↦ hx hv.1, SkorokhodSpace.const_apply]]
    exact measurable_const

/-- Pointwise monotonicity of `workloadPath` in the jump sequence $u$ on `SkorokhodSpace ℝ`. -/
theorem workloadPath_le_of_jump_le {x : ℝ} (hx : 0 ≤ x) {τ : ℕ → ℝ≥0}
    (hτ : IsValidArrivalSeq τ) {u₁ u₂ : ℕ → ℝ} (hu₁ : ∀ n, 0 ≤ u₁ n)
    (hu₁₂ : ∀ n, u₁ n ≤ u₂ n) : workloadPath x τ u₁ ≤ workloadPath x τ u₂ := by
  have hu₂ : ∀ n, 0 ≤ u₂ n := fun n ↦ (hu₁ n).trans (hu₁₂ n)
  intro t; cases hk : arrivalCountSeq τ t with
  | zero =>
    have ht : t < τ 0 := (arrivalCountSeq_eq_zero_iff hτ).mp hk
    rw [workloadPath_of_lt_first hx hτ hu₁ ht, workloadPath_of_lt_first hx hτ hu₂ ht]
  | succ n =>
    rcases (arrivalCountSeq_eq_succ_iff hτ).mp hk with ⟨h1, h2⟩
    rw [workloadPath_of_mem_Ico hx hτ hu₁ h1 h2, workloadPath_of_mem_Ico hx hτ hu₂ h1 h2]
    exact max_le_max_right 0 (sub_le_sub_right
      (postJumpWorkload_le_of_jump_le x τ fun j _ ↦ hu₁₂ j) _)

/-- Strict-prefix truncation $t \mapsto \mathbf{1}_{t < T}\, w(t)$ preserves `IsCadlag`. -/
theorem isCadlag_truncateBefore (T : ℝ≥0) (w : SkorokhodSpace ℝ) :
    IsCadlag (fun t : ℝ≥0 ↦ if t < T then w t else 0) where
  isRightContinuous t := by
    change Tendsto (fun s : ℝ≥0 ↦ if s < T then w s else 0) (𝓝[>] t)
      (𝓝 (if t < T then w t else 0))
    by_cases ht : t < T
    · simp only [ht, ↓reduceIte]; refine (w.isRightContinuous t).tendsto.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT ht] with s hs; simp [hs.2]
    · simp only [ht, ↓reduceIte]; refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s (hs : t < s)
      simp [not_lt_of_ge ((not_lt.mp ht).trans hs.le)]
  tendsto_nhdsLT t := by
    rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with rfl | ht_pos
    · exact ⟨0, by rw [nhdsLT_zero_nnreal]; exact tendsto_bot⟩
    · rcases le_or_gt t T with htT | hTt
      · refine ⟨w.leftLim t, (w.tendsto_nhdsLT_leftLim ht_pos).congr' ?_⟩
        filter_upwards [self_mem_nhdsWithin] with s (hs : s < t); simp [hs.trans_le htT]
      · refine ⟨0, tendsto_const_nhds.congr' ?_⟩
        filter_upwards [Ioo_mem_nhdsLT hTt] with s hs; simp [not_lt_of_ge hs.1.le]

/-- Strict-prefix path truncation $t \mapsto \mathbf{1}_{t < T}\, w(t)$ in `SkorokhodSpace ℝ`. -/
noncomputable def truncateBefore (T : ℝ≥0) (w : SkorokhodSpace ℝ) : SkorokhodSpace ℝ :=
  ⟨fun t ↦ if t < T then w t else 0, isCadlag_truncateBefore T w⟩
theorem truncateBefore_def :
    truncateBefore = fun (T : ℝ≥0) (w : SkorokhodSpace ℝ) ↦
      ⟨fun t ↦ if t < T then w t else 0, isCadlag_truncateBefore T w⟩ := by rfl
@[simp, grind =] theorem truncateBefore_apply (T : ℝ≥0) (w : SkorokhodSpace ℝ) (t : ℝ≥0) :
    truncateBefore T w t = if t < T then w t else 0 := by rfl
theorem truncateBefore_apply_of_lt {T : ℝ≥0} (w : SkorokhodSpace ℝ) {t : ℝ≥0} (ht : t < T) :
    truncateBefore T w t = w t := by simp [ht]
theorem truncateBefore_apply_of_le {T : ℝ≥0} (w : SkorokhodSpace ℝ) {t : ℝ≥0} (ht : T ≤ t) :
    truncateBefore T w t = 0 := by simp [not_lt_of_ge ht]

/-- At any time $t < T$, `(truncateBefore T w).leftLim t = w.leftLim t`. -/
theorem leftLim_truncateBefore_of_lt {T : ℝ≥0} (w : SkorokhodSpace ℝ) {t : ℝ≥0} (ht : t < T) :
    (truncateBefore T w).leftLim t = w.leftLim t := by
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with rfl | ht_pos
  · rw [SkorokhodSpace.leftLim_zero, SkorokhodSpace.leftLim_zero, truncateBefore_apply_of_lt w ht]
  · refine (truncateBefore T w).leftLim_eq_of_tendsto_nhdsLT ht_pos
      ((w.tendsto_nhdsLT_leftLim ht_pos).congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with s (hs : s < t); simp [hs.trans ht]
/-- At any horizon $T > 0$, `(truncateBefore T w).leftLim T = w.leftLim T`. -/
theorem leftLim_truncateBefore_self {T : ℝ≥0} (hT : 0 < T) (w : SkorokhodSpace ℝ) :
    (truncateBefore T w).leftLim T = w.leftLim T := by
  refine (truncateBefore T w).leftLim_eq_of_tendsto_nhdsLT hT
    ((w.tendsto_nhdsLT_leftLim hT).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with s (hs : s < T); simp [hs]

/-- Joint Borel measurability of `(T, w) ↦ truncateBefore T w` on `ℝ≥0 × SkorokhodSpace ℝ`. -/
@[fun_prop] theorem measurable_uncurry_truncateBefore :
    Measurable (fun p : ℝ≥0 × SkorokhodSpace ℝ ↦ truncateBefore p.1 p.2) := by
  classical
  refine measurable_into_skorokhodSpace fun t ↦ ?_
  have hS : MeasurableSet {p : ℝ≥0 × SkorokhodSpace ℝ | t < p.1} :=
    measurableSet_lt measurable_const measurable_fst
  rw [show (fun p : ℝ≥0 × SkorokhodSpace ℝ ↦ truncateBefore p.1 p.2 t) =
      {p : ℝ≥0 × SkorokhodSpace ℝ | t < p.1}.piecewise (fun p ↦ p.2 t) (fun _ ↦ 0) by
    ext p; by_cases hp : t < p.1 <;> simp [hp]]
  exact Measurable.piecewise hS ((SkorokhodSpace.measurable_eval t).comp measurable_snd)
    measurable_const
/-- Borel measurability of `truncateBefore T` for fixed $T \in \mathbb{R}_{\ge 0}$. -/
@[fun_prop] theorem measurable_truncateBefore (T : ℝ≥0) : Measurable (truncateBefore T) :=
  measurable_uncurry_truncateBefore.comp (measurable_const.prodMk measurable_id)
/-- Pointwise monotonicity of `truncateBefore T` on `SkorokhodSpace ℝ`. -/
theorem monotone_truncateBefore (T : ℝ≥0) : Monotone (truncateBefore T) := by
  intro u v huv t; by_cases ht : t < T <;> simp [ht, huv t]

/-- For deterministic $T \in \mathbb{R}_{\ge 0}$, the $\sigma$-algebra generated by
$\omega \mapsto \mathrm{truncateBefore}(T, W(\omega))$ equals $\bigvee_{t < T} \sigma(W_t)$. -/
theorem comap_truncateBefore_const_eq_iSup_lt (T : ℝ≥0) {Ω : Type*} (W : Ω → SkorokhodSpace ℝ) :
    MeasurableSpace.comap (fun ω ↦ truncateBefore T (W ω)) inferInstance =
      ⨆ (t : {t : ℝ≥0 // t < T}), MeasurableSpace.comap (fun ω ↦ W ω t.1) inferInstance := by
  rw [SkorokhodSpace.instMeasurableSpace_eq_cylindricalMeasurableSpace,
    SkorokhodSpace.cylindricalMeasurableSpace_def, MeasurableSpace.comap_iSup]
  refine le_antisymm (iSup_le fun s ↦ ?_) (iSup_le fun t ↦ ?_)
  · rw [MeasurableSpace.comap_comp]
    by_cases hs : s < T
    · rw [show ((fun x : SkorokhodSpace ℝ ↦ x s) ∘ fun ω ↦ truncateBefore T (W ω)) =
        fun ω ↦ W ω s by ext ω; simp [hs]]
      exact le_iSup
        (fun r : {r : ℝ≥0 // r < T} ↦ MeasurableSpace.comap (fun ω ↦ W ω r.1) inferInstance)
        ⟨s, hs⟩
    · rw [show ((fun x : SkorokhodSpace ℝ ↦ x s) ∘ fun ω ↦ truncateBefore T (W ω)) =
        fun _ ↦ (0 : ℝ) by ext ω; simp [hs]]
      exact le_trans ((@measurable_const ℝ Ω inferInstance ⊥ 0).comap_le) bot_le
  · rw [show (fun ω ↦ W ω t.1) =
      ((fun x : SkorokhodSpace ℝ ↦ x t.1) ∘ fun ω ↦ truncateBefore T (W ω)) by ext ω; simp [t.2],
      ← MeasurableSpace.comap_comp]
    exact le_iSup (fun s : ℝ≥0 ↦ MeasurableSpace.comap (fun ω ↦ truncateBefore T (W ω))
      (MeasurableSpace.comap (fun x : SkorokhodSpace ℝ ↦ x s) inferInstance)) t.1

/-- Canonical valid-extension helper mapping a finite arrival prefix $\tau_0, \dots, \tau_n$ to an
infinite sequence by unit-spaced continuation after $\tau_n$. -/
def extendArrivalPrefix {n : ℕ} (τFin : Fin (n + 1) → ℝ≥0) : ℕ → ℝ≥0 :=
  fun k ↦ if hk : k < n + 1 then τFin ⟨k, hk⟩ else τFin (Fin.last n) + ((k - n : ℕ) : ℝ≥0)
/-- Canonical nonnegative-extension helper mapping a finite jump prefix $u_0, \dots, u_{n-1}$ to
an infinite nonnegative sequence padded by zeros from index $n$ onward. -/
def extendJumpPrefix {n : ℕ} (uFin : Fin n → ℝ) : ℕ → ℝ :=
  fun j ↦ if hj : j < n then max (uFin ⟨j, hj⟩) 0 else 0

private lemma measurable_extendArrivalPrefix (n : ℕ) :
    Measurable (extendArrivalPrefix (n := n)) := by
  refine measurable_pi_iff.mpr fun k ↦ ?_
  by_cases hk : k < n + 1
  · rw [show (fun f : Fin (n + 1) → ℝ≥0 ↦ extendArrivalPrefix f k) =
      fun f ↦ f (⟨k, hk⟩ : Fin (n + 1)) from funext fun _ ↦ by simp [extendArrivalPrefix, hk]]
    exact measurable_pi_apply (⟨k, hk⟩ : Fin (n + 1))
  · rw [show (fun f : Fin (n + 1) → ℝ≥0 ↦ extendArrivalPrefix f k) =
      fun f ↦ f (Fin.last n) + ((k - n : ℕ) : ℝ≥0) from
      funext fun _ ↦ by simp [extendArrivalPrefix, hk]]
    exact (measurable_pi_apply (Fin.last n)).add measurable_const
private lemma measurable_extendJumpPrefix (n : ℕ) :
    Measurable (extendJumpPrefix (n := n)) := by
  refine measurable_pi_iff.mpr fun j ↦ ?_
  by_cases hj : j < n
  · rw [show (fun f : Fin n → ℝ ↦ extendJumpPrefix f j) =
      fun f ↦ max (f (⟨j, hj⟩ : Fin n)) 0 from funext fun _ ↦ by simp [extendJumpPrefix, hj]]
    exact (measurable_pi_apply (⟨j, hj⟩ : Fin n)).max measurable_const
  · rw [show (fun f : Fin n → ℝ ↦ extendJumpPrefix f j) =
      fun _ : Fin n → ℝ ↦ (0 : ℝ) from funext fun _ ↦ by simp [extendJumpPrefix, hj]]
    exact measurable_const

private lemma isValidArrivalSeq_extendArrivalPrefix {τ : ℕ → ℝ≥0} (hτ : IsValidArrivalSeq τ)
    (n : ℕ) : IsValidArrivalSeq (extendArrivalPrefix (fun i : Fin (n + 1) ↦ τ i.1)) := by
  set τExt := extendArrivalPrefix (fun i : Fin (n + 1) ↦ τ i.1)
  have hle_eq : ∀ k ≤ n, τExt k = τ k := fun k hk ↦ by
    simp [τExt, extendArrivalPrefix, Nat.lt_succ_of_le hk]
  refine ⟨fun k ↦ ?_, strictMono_nat_of_lt_succ fun k ↦ ?_, tendsto_atTop_atTop.mpr fun b ↦ ?_⟩
  · by_cases hk : k < n + 1
    · simpa [τExt, extendArrivalPrefix, hk] using hτ.pos k
    · have hval : τExt k = τ n + ((k - n : ℕ) : ℝ≥0) := by simp [τExt, extendArrivalPrefix, hk]
      rw [hval]; exact lt_of_lt_of_le (hτ.pos n) le_self_add
  · by_cases hk : k < n
    · rw [hle_eq k hk.le, hle_eq (k + 1) (Nat.succ_le_of_lt hk)]
      exact hτ.strictMono (lt_add_one k)
    · rcases lt_or_eq_of_le (not_lt.mp hk) with hnk | hnk
      · have hnot1 : ¬ k < n + 1 := not_lt_of_ge (Nat.succ_le_of_lt hnk)
        have hnot2 : ¬ k + 1 < n + 1 := not_lt_of_ge (Nat.succ_le_of_lt (Nat.lt_succ_of_lt hnk))
        have hsub : ((k - n : ℕ) : ℝ≥0) < ((k + 1 - n : ℕ) : ℝ≥0) := by
          exact_mod_cast (by omega : k - n < k + 1 - n)
        simpa [τExt, extendArrivalPrefix, hnot1, hnot2] using add_lt_add_left hsub (τ n)
      · subst hnk; rw [hle_eq n le_rfl]; simp [τExt, extendArrivalPrefix]
  · rcases exists_nat_ge b with ⟨M, hM⟩
    refine ⟨n + M + 1, fun k hk ↦ ?_⟩
    have hnot : ¬ k < n + 1 := by omega
    have hge : (M : ℝ≥0) ≤ ((k - n : ℕ) : ℝ≥0) := by exact_mod_cast (by omega : M ≤ k - n)
    have hval : τExt k = τ n + ((k - n : ℕ) : ℝ≥0) := by simp [τExt, extendArrivalPrefix, hnot]
    rw [hval]; exact hM.trans (hge.trans le_add_self)

/-- Deterministic Borel-measurable reconstruction of `truncateBefore (τ n) (workloadPath x τ u)`
from the finite prefix $(\tau_0, \dots, \tau_n)$ and $(u_0, \dots, u_{n-1})$. -/
noncomputable def prefixTruncatedWorkload (x : ℝ) (n : ℕ)
    (p : (Fin (n + 1) → ℝ≥0) × (Fin n → ℝ)) : SkorokhodSpace ℝ :=
  truncateBefore (p.1 (Fin.last n))
    (workloadPath x (extendArrivalPrefix p.1) (extendJumpPrefix p.2))
theorem prefixTruncatedWorkload_def (x : ℝ) (n : ℕ) :
    prefixTruncatedWorkload x n = fun p ↦
      truncateBefore (p.1 (Fin.last n))
        (workloadPath x (extendArrivalPrefix p.1) (extendJumpPrefix p.2)) := by rfl
/-- Joint Borel measurability of `prefixTruncatedWorkload x n` on finite prefixes. -/
@[fun_prop] theorem measurable_prefixTruncatedWorkload (x : ℝ) (n : ℕ) :
    Measurable (prefixTruncatedWorkload x n) :=
  measurable_uncurry_truncateBefore.comp
    (((measurable_pi_apply (Fin.last n)).comp measurable_fst).prodMk
      ((measurable_workloadPath x).comp
        (((measurable_extendArrivalPrefix n).comp measurable_fst).prodMk
          ((measurable_extendJumpPrefix n).comp measurable_snd))))

/-- On valid primitives, `truncateBefore (τ n) (workloadPath x τ u)` equals
`prefixTruncatedWorkload x n` applied to $(\tau_0, \dots, \tau_n)$ and $(u_0, \dots, u_{n-1})$. -/
theorem truncateBefore_workloadPath_eq_prefixTruncatedWorkload {x : ℝ} (hx : 0 ≤ x)
    {τ : ℕ → ℝ≥0} (hτ : IsValidArrivalSeq τ) {u : ℕ → ℝ} (hu : ∀ k, 0 ≤ u k) (n : ℕ) :
    truncateBefore (τ n) (workloadPath x τ u) =
      prefixTruncatedWorkload x n (fun i : Fin (n + 1) ↦ τ i.1, fun j : Fin n ↦ u j.1) := by
  set τExt := extendArrivalPrefix (fun i : Fin (n + 1) ↦ τ i.1)
  set uExt := extendJumpPrefix (fun j : Fin n ↦ u j.1)
  have hτExt : IsValidArrivalSeq τExt := isValidArrivalSeq_extendArrivalPrefix hτ n
  have huExt : ∀ k, 0 ≤ uExt k := fun k ↦ by
    by_cases hk : k < n <;> simp [uExt, extendJumpPrefix, hk]
  have hτ_eq : ∀ k ≤ n, τ k = τExt k := fun k hk ↦ by
    simp [τExt, extendArrivalPrefix, Nat.lt_succ_of_le hk]
  have hu_eq : ∀ j < n, u j = uExt j := fun j hj ↦ by
    simp [uExt, extendJumpPrefix, hj, max_eq_left (hu j)]
  ext t
  change truncateBefore (τ n) (workloadPath x τ u) t =
    truncateBefore (τ n) (workloadPath x τExt uExt) t
  by_cases ht : t < τ n
  · simp only [truncateBefore_apply, ht, ↓reduceIte]
    cases hk : arrivalCountSeq τ t with
    | zero =>
      have ht0 : t < τ 0 := (arrivalCountSeq_eq_zero_iff hτ).mp hk
      rw [workloadPath_of_lt_first hx hτ hu ht0,
        workloadPath_of_lt_first hx hτExt huExt (hτ_eq 0 (Nat.zero_le n) ▸ ht0)]
    | succ m =>
      rcases (arrivalCountSeq_eq_succ_iff hτ).mp hk with ⟨h1, h2⟩
      have hmn : m < n := by
        by_contra! hnm; exact not_le_of_gt ht ((hτ.strictMono.monotone hnm).trans h1)
      rw [workloadPath_of_mem_Ico hx hτ hu h1 h2,
        workloadPath_of_mem_Ico hx hτExt huExt (hτ_eq m hmn.le ▸ h1)
          (hτ_eq (m + 1) (Nat.succ_le_of_lt hmn) ▸ h2),
        postJumpWorkload_congr x (fun k hk ↦ hτ_eq k (hk.trans hmn.le))
          (fun j hj ↦ hu_eq j (Nat.lt_of_le_of_lt hj hmn)), hτ_eq m hmn.le]
  · simp [ht]

/-- Congruence of `truncateBefore (τ n) (workloadPath x τ u)` under equality of the strict jump
prefix $u_0, \dots, u_{n-1}$. -/
theorem truncateBefore_workloadPath_congr {x : ℝ} (hx : 0 ≤ x) {τ : ℕ → ℝ≥0}
    (hτ : IsValidArrivalSeq τ) {u₁ u₂ : ℕ → ℝ} (hu₁ : ∀ k, 0 ≤ u₁ k) (hu₂ : ∀ k, 0 ≤ u₂ k)
    {n : ℕ} (hu : ∀ j < n, u₁ j = u₂ j) :
    truncateBefore (τ n) (workloadPath x τ u₁) = truncateBefore (τ n) (workloadPath x τ u₂) := by
  rw [truncateBefore_workloadPath_eq_prefixTruncatedWorkload hx hτ hu₁ n,
    truncateBefore_workloadPath_eq_prefixTruncatedWorkload hx hτ hu₂ n]
  exact congrArg (prefixTruncatedWorkload x n) (Prod.ext rfl (funext fun j ↦ hu j.1 j.2))

/-- Full prefix congruence of `truncateBefore (τ₁ n) (workloadPath x τ₁ u₁)` when both
$\tau_0, \dots, \tau_n$ and $u_0, \dots, u_{n-1}$ agree. -/
theorem truncateBefore_workloadPath_congr' {x : ℝ} (hx : 0 ≤ x) {τ₁ τ₂ : ℕ → ℝ≥0}
    (hτ₁ : IsValidArrivalSeq τ₁) (hτ₂ : IsValidArrivalSeq τ₂) {u₁ u₂ : ℕ → ℝ}
    (hu₁ : ∀ k, 0 ≤ u₁ k) (hu₂ : ∀ k, 0 ≤ u₂ k) {n : ℕ} (hτ : ∀ k ≤ n, τ₁ k = τ₂ k)
    (hu : ∀ j < n, u₁ j = u₂ j) :
    truncateBefore (τ₁ n) (workloadPath x τ₁ u₁) =
      truncateBefore (τ₂ n) (workloadPath x τ₂ u₂) := by
  rw [truncateBefore_workloadPath_eq_prefixTruncatedWorkload hx hτ₁ hu₁ n,
    truncateBefore_workloadPath_eq_prefixTruncatedWorkload hx hτ₂ hu₂ n]
  exact congrArg (prefixTruncatedWorkload x n)
    (Prod.ext (funext fun j ↦ hτ j.1 (Nat.lt_succ_iff.mp j.2)) (funext fun j ↦ hu j.1 j.2))

/-- Joint Borel measurability of `(t, w) ↦ w.leftLim t` on `ℝ≥0 × SkorokhodSpace ℝ`. -/
@[fun_prop] theorem measurable_uncurry_leftLim :
    Measurable (fun p : ℝ≥0 × SkorokhodSpace ℝ ↦ p.2.leftLim p.1) := by
  let approx : ℕ → ℝ≥0 × SkorokhodSpace ℝ → ℝ :=
    fun m p ↦ p.2 (p.1 * ((m : ℝ≥0) / ((m : ℝ≥0) + 1)))
  have happrox_meas : ∀ m : ℕ, Measurable (approx m) := fun m ↦
    SkorokhodSpace.measurable_uncurry_eval.comp
      ((measurable_fst.mul measurable_const).prodMk measurable_snd)
  refine measurable_of_tendsto_metrizable happrox_meas (tendsto_pi_nhds.mpr fun p ↦ ?_)
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ p.1) with h0 | hpos
  · simp [approx, h0.symm]
  · have hlt : ∀ m : ℕ, p.1 * ((m : ℝ≥0) / ((m : ℝ≥0) + 1)) < p.1 := fun m ↦ by
      have hdiv : (m : ℝ≥0) / ((m : ℝ≥0) + 1) < 1 :=
        (div_lt_one (by positivity : (0 : ℝ≥0) < (m : ℝ≥0) + 1)).mpr (lt_add_one _)
      simpa using mul_lt_mul_of_pos_left hdiv hpos
    have hratio : Tendsto (fun m : ℕ ↦ ((m : ℝ) / ((m : ℝ) + 1))) atTop (𝓝 1) := by
      rw [show (fun m : ℕ ↦ (m : ℝ) / ((m : ℝ) + 1)) = fun m : ℕ ↦ 1 - 1 / ((m : ℝ) + 1) by
        ext m; field_simp [show (m : ℝ) + 1 ≠ 0 by positivity]; ring]
      simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have htendsto : Tendsto (fun m : ℕ ↦ p.1 * ((m : ℝ≥0) / ((m : ℝ≥0) + 1)))
        atTop (𝓝[<] p.1) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
        (Filter.Eventually.of_forall hlt)
      rw [← NNReal.tendsto_coe]; simpa using tendsto_const_nhds.mul hratio
    exact (p.2.tendsto_nhdsLT_leftLim hpos).comp htendsto

/-- Every strict-prefix service jump $u_j$ ($j < n$) is recovered from
`w_trunc = truncateBefore (τ n) (workloadPath x τ u)` and $\tau_j$ as
`w_trunc (τ j) - w_trunc.leftLim (τ j)`. -/
theorem truncateBefore_workloadPath_jump_at_arrival {x : ℝ} (hx : 0 ≤ x) {τ : ℕ → ℝ≥0}
    (hτ : IsValidArrivalSeq τ) {u : ℕ → ℝ} (hu : ∀ k, 0 ≤ u k) {n j : ℕ} (hj : j < n) :
    truncateBefore (τ n) (workloadPath x τ u) (τ j) -
        (truncateBefore (τ n) (workloadPath x τ u)).leftLim (τ j) = u j := by
  have hlt : τ j < τ n := hτ.strictMono hj
  rw [truncateBefore_apply_of_lt _ hlt, leftLim_truncateBefore_of_lt _ hlt,
    workloadPath_jump_at_arrival hx hτ hu j]

/-- The pre-jump workload $W^x(\tau_n-)$ is recovered directly as the left limit of
`truncateBefore (τ n) (workloadPath x τ u)` at $\tau_n$. -/
theorem leftLim_truncateBefore_workloadPath_self {x : ℝ} (hx : 0 ≤ x) {τ : ℕ → ℝ≥0}
    (hτ : IsValidArrivalSeq τ) {u : ℕ → ℝ} (hu : ∀ k, 0 ≤ u k) (n : ℕ) :
    (truncateBefore (τ n) (workloadPath x τ u)).leftLim (τ n) = preJumpWorkload x τ u n := by
  rw [leftLim_truncateBefore_self (hτ.pos n), leftLim_workloadPath_at_arrival hx hτ hu n]

/-! ### Part 6: Zero-Hitting Time, Stopped Path, and Positive Occupation Time -/

/-- First hitting time $\tau_x(w) = \inf \{t \ge 0 : w(t) \le 0\} \in [0, \infty]$ of
$(-\infty, 0]$ by a càdlàg path $w \in D([0, \infty), \mathbb{R})$. -/
noncomputable def zeroHitTime (w : SkorokhodSpace ℝ) : ℝ≥0∞ :=
  ⨅ (t : ℝ≥0) (_ : w t ≤ 0), (t : ℝ≥0∞)
theorem zeroHitTime_def :
    zeroHitTime = fun w : SkorokhodSpace ℝ ↦ ⨅ (t : ℝ≥0) (_ : w t ≤ 0), (t : ℝ≥0∞) := by rfl
theorem zeroHitTime_apply (w : SkorokhodSpace ℝ) :
    zeroHitTime w = ⨅ (t : ℝ≥0) (_ : w t ≤ 0), (t : ℝ≥0∞) := by rfl

/-- Pointwise monotonicity of `zeroHitTime` on `SkorokhodSpace ℝ`. -/
theorem monotone_zeroHitTime : Monotone zeroHitTime :=
  fun _ _ hw ↦ iInf₂_mono' fun t ht ↦ ⟨t, (hw t).trans ht, le_rfl⟩
theorem zeroHitTime_le_of_nonpos {w : SkorokhodSpace ℝ} {t : ℝ≥0} (ht : w t ≤ 0) :
    zeroHitTime w ≤ (t : ℝ≥0∞) := by rw [zeroHitTime_apply]; exact iInf₂_le t ht

/-- For nonnegative $w \ge 0$, `zeroHitTime w` equals $\inf \{t \ge 0 : w(t) = 0\}$. -/
theorem zeroHitTime_eq_iInf_eq_zero {w : SkorokhodSpace ℝ} (hw : ∀ t, 0 ≤ w t) :
    zeroHitTime w = ⨅ (t : ℝ≥0) (_ : w t = 0), (t : ℝ≥0∞) := by
  rw [zeroHitTime_apply]
  exact iInf_congr fun t ↦ iInf_congr_Prop ⟨fun h ↦ le_antisymm h (hw t), fun h ↦ h.le⟩
    fun _ ↦ rfl

@[simp] theorem zeroHitTime_const (c : ℝ) :
    zeroHitTime (SkorokhodSpace.const c) = if c ≤ 0 then 0 else ⊤ := by
  split_ifs with hc
  · exact le_antisymm
      (by simpa using zeroHitTime_le_of_nonpos (w := SkorokhodSpace.const c) (t := 0) hc) zero_le
  · simp [zeroHitTime_apply, hc]

private lemma zeroHitTime_toNNReal_nonpos {w : SkorokhodSpace ℝ} (h : zeroHitTime w < ⊤) :
    w (zeroHitTime w).toNNReal ≤ 0 := by
  set T : ℝ≥0 := (zeroHitTime w).toNNReal
  have hT_coe : (T : ℝ≥0∞) = zeroHitTime w := ENNReal.coe_toNNReal h.ne
  have hex : ∀ m : ℕ, ∃ t : ℝ≥0, w t ≤ 0 ∧ T ≤ t ∧ t < T + 1 / ((m : ℝ≥0) + 1) := fun m ↦ by
    have hlt_top : zeroHitTime w < ((T + 1 / ((m : ℝ≥0) + 1) : ℝ≥0) : ℝ≥0∞) := by
      rw [← hT_coe, ENNReal.coe_lt_coe]; exact lt_add_of_pos_right T (by positivity)
    simp only [zeroHitTime_apply, iInf_lt_iff] at hlt_top
    rcases hlt_top with ⟨t, hwt, ht_lt⟩
    refine ⟨t, hwt, ?_, ENNReal.coe_lt_coe.mp ht_lt⟩
    rw [← ENNReal.coe_le_coe, hT_coe]; exact zeroHitTime_le_of_nonpos hwt
  choose seq hseq_le hT_seq hseq_ub using hex
  by_cases heq : ∃ m, seq m = T
  · rcases heq with ⟨m, hm⟩; exact hm ▸ hseq_le m
  · push Not at heq
    have hgt : ∀ m, T < seq m := fun m ↦ lt_of_le_of_ne (hT_seq m) (heq m).symm
    have htendsto : Tendsto seq atTop (𝓝[>] T) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
        (Filter.Eventually.of_forall hgt)
      rw [← NNReal.tendsto_coe]
      refine tendsto_iff_dist_tendsto_zero.mpr <|
        squeeze_zero (g := fun m : ℕ ↦ 1 / ((m : ℝ) + 1)) (fun _ ↦ dist_nonneg) (fun m ↦ ?_)
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      have hlo : (T : ℝ) ≤ (seq m : ℝ) := NNReal.coe_le_coe.mpr (hT_seq m)
      have hhi : (seq m : ℝ) ≤ (T : ℝ) + 1 / ((m : ℝ) + 1) := by exact_mod_cast (hseq_ub m).le
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hlo)]; linarith
    exact le_of_tendsto ((w.isRightContinuous T).tendsto.comp htendsto)
      (Filter.Eventually.of_forall hseq_le)

/-- Strictly before `zeroHitTime w`, any càdlàg path $w$ is strictly positive. -/
theorem pos_of_lt_zeroHitTime {w : SkorokhodSpace ℝ} {t : ℝ≥0} (ht : (t : ℝ≥0∞) < zeroHitTime w) :
    0 < w t := by by_contra! hle; exact not_le_of_gt ht (zeroHitTime_le_of_nonpos hle)

/-- `(t : ℝ≥0∞) < zeroHitTime w` iff $w(s) > 0$ for all $s \le t$. -/
theorem lt_zeroHitTime_iff_forall_pos {w : SkorokhodSpace ℝ} {t : ℝ≥0} :
    (t : ℝ≥0∞) < zeroHitTime w ↔ ∀ s ≤ t, 0 < w s := by
  refine ⟨fun ht s hst ↦ pos_of_lt_zeroHitTime ((ENNReal.coe_le_coe.mpr hst).trans_lt ht),
    fun hpos ↦ ?_⟩
  by_contra! hge
  have hfin : zeroHitTime w < ⊤ := lt_of_le_of_lt hge ENNReal.coe_lt_top
  have hle_t : (zeroHitTime w).toNNReal ≤ t := by
    rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hfin.ne]; exact hge
  exact not_lt_of_ge (zeroHitTime_toNNReal_nonpos hfin) (hpos _ hle_t)

/-- `(t : ℝ≥0∞) ≤ zeroHitTime w` iff $w(s) > 0$ for all $s < t$. -/
theorem le_zeroHitTime_iff_forall_lt_pos {w : SkorokhodSpace ℝ} {t : ℝ≥0} :
    (t : ℝ≥0∞) ≤ zeroHitTime w ↔ ∀ s < t, 0 < w s := by
  refine ⟨fun ht s hst ↦ pos_of_lt_zeroHitTime ((ENNReal.coe_lt_coe.mpr hst).trans_le ht),
    fun hpos ↦ le_iInf₂ fun s hs ↦ ?_⟩
  rw [ENNReal.coe_le_coe]; by_contra! hlt; exact not_lt_of_ge hs (hpos s hlt)

/-- Countable rational-grid hitting time $\inf \{q \in \mathbb{Q}_{\ge 0} : w(q) \le 0\}$. -/
noncomputable def rationalZeroHit (w : SkorokhodSpace ℝ) : ℝ≥0∞ :=
  ⨅ (q : {q : ℚ // 0 ≤ q}) (_ : w ⟨(q.1 : ℝ), by exact_mod_cast q.2⟩ ≤ 0),
    ENNReal.ofNNReal ⟨(q.1 : ℝ), by exact_mod_cast q.2⟩
theorem rationalZeroHit_def :
    rationalZeroHit = fun w : SkorokhodSpace ℝ ↦
      ⨅ (q : {q : ℚ // 0 ≤ q}) (_ : w ⟨(q.1 : ℝ), by exact_mod_cast q.2⟩ ≤ 0),
        ENNReal.ofNNReal ⟨(q.1 : ℝ), by exact_mod_cast q.2⟩ := by rfl
theorem rationalZeroHit_apply (w : SkorokhodSpace ℝ) :
    rationalZeroHit w =
      ⨅ (q : {q : ℚ // 0 ≤ q}) (_ : w ⟨(q.1 : ℝ), by exact_mod_cast q.2⟩ ≤ 0),
        ENNReal.ofNNReal ⟨(q.1 : ℝ), by exact_mod_cast q.2⟩ := by rfl

/-- `rationalZeroHit` is Borel measurable on `SkorokhodSpace ℝ`. -/
@[fun_prop] theorem measurable_rationalZeroHit : Measurable rationalZeroHit := by
  classical
  let tq : {q : ℚ // 0 ≤ q} → ℝ≥0 := fun q ↦ ⟨(q.1 : ℝ), by exact_mod_cast q.2⟩
  rw [show rationalZeroHit = fun w : SkorokhodSpace ℝ ↦
      ⨅ q : {q : ℚ // 0 ≤ q}, if w (tq q) ≤ 0 then ENNReal.ofNNReal (tq q) else ⊤ by
    ext w; rw [rationalZeroHit_apply]
    exact iInf_congr fun q ↦ by by_cases hq : w (tq q) ≤ 0 <;> simp [tq, hq]]
  refine Measurable.iInf fun q ↦ ?_
  have hS : MeasurableSet {w : SkorokhodSpace ℝ | w (tq q) ≤ 0} :=
    measurableSet_le (SkorokhodSpace.measurable_eval (tq q)) measurable_const
  rw [show (fun w : SkorokhodSpace ℝ ↦ if w (tq q) ≤ 0 then ENNReal.ofNNReal (tq q) else ⊤) =
      {w : SkorokhodSpace ℝ | w (tq q) ≤ 0}.piecewise
        (fun _ ↦ ENNReal.ofNNReal (tq q)) (fun _ ↦ ⊤) by
    ext w; by_cases hw : w (tq q) ≤ 0 <;> simp [hw]]
  exact Measurable.piecewise hS measurable_const measurable_const

/-- Pointwise monotonicity of `rationalZeroHit` on `SkorokhodSpace ℝ`. -/
theorem monotone_rationalZeroHit : Monotone rationalZeroHit :=
  fun _ _ hw ↦ iInf₂_mono' fun q hq ↦ ⟨q, (hw _).trans hq, le_rfl⟩

@[simp] theorem rationalZeroHit_const (c : ℝ) :
    rationalZeroHit (SkorokhodSpace.const c) = if c ≤ 0 then 0 else ⊤ := by
  split_ifs with hc
  · rw [← nonpos_iff_eq_zero, rationalZeroHit_apply]
    have h0 : SkorokhodSpace.const c ⟨((0 : ℚ) : ℝ), by norm_num⟩ ≤ 0 := hc
    refine (iInf₂_le
      (f := fun (q : {q : ℚ // 0 ≤ q})
        (_ : SkorokhodSpace.const c ⟨(q.1 : ℝ), by exact_mod_cast q.2⟩ ≤ 0) ↦
        ENNReal.ofNNReal ⟨(q.1 : ℝ), by exact_mod_cast q.2⟩) ⟨0, le_rfl⟩ h0).trans_eq ?_
    exact ENNReal.coe_eq_zero.mpr (Subtype.ext (by norm_num))
  · rw [rationalZeroHit_apply]
    exact iInf_eq_top.mpr fun q ↦ iInf_eq_top.mpr fun hq ↦ (hc hq).elim

/-- On every `workloadPath x τ u`, `rationalZeroHit` equals `zeroHitTime`. -/
theorem rationalZeroHit_workloadPath_eq (x : ℝ) (τ : ℕ → ℝ≥0) (u : ℕ → ℝ) :
    rationalZeroHit (workloadPath x τ u) = zeroHitTime (workloadPath x τ u) := by
  by_cases hv : 0 ≤ x ∧ IsValidArrivalSeq τ ∧ ∀ n, 0 ≤ u n
  · rcases hv with ⟨hx, hτ, hu⟩
    set w := workloadPath x τ u
    refine le_antisymm ?_ (by rw [rationalZeroHit_apply]; exact le_iInf₂ fun _ hq ↦
      zeroHitTime_le_of_nonpos hq)
    rw [zeroHitTime_apply]; refine le_iInf₂ fun s hs ↦ ?_
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    let T_next : ℝ≥0 := τ (arrivalCountSeq τ s)
    have hb : (s : ℝ) < min (T_next : ℝ) ((s : ℝ) + (ε : ℝ)) :=
      lt_min (NNReal.coe_lt_coe.mpr (lt_tau_arrivalCountSeq hτ s))
        (lt_add_of_pos_right (s : ℝ) (NNReal.coe_pos.mpr hε))
    rcases exists_rat_btwn hb with ⟨q, hsq, hqb⟩
    have hq_nn : 0 ≤ q := by exact_mod_cast (NNReal.coe_nonneg s).trans hsq.le
    let r : ℝ≥0 := ⟨(q : ℝ), by exact_mod_cast hq_nn⟩
    have hsr : s ≤ r := NNReal.coe_le_coe.mp hsq.le
    have hrT : r < T_next := NNReal.coe_lt_coe.mp (hqb.trans_le (min_le_left _ _))
    have hwr : w r ≤ 0 := by
      cases hk : arrivalCountSeq τ s with
      | zero =>
        have hr0 : r < τ 0 := by simpa [T_next, hk] using hrT
        refine (?_ : w r ≤ w s).trans hs
        rw [workloadPath_of_lt_first hx hτ hu hr0,
          workloadPath_of_lt_first hx hτ hu (hsr.trans_lt hr0)]
        exact max_le_max_right 0 (sub_le_sub_left (NNReal.coe_le_coe.mpr hsr) x)
      | succ n =>
        rcases (arrivalCountSeq_eq_succ_iff hτ).mp hk with ⟨h1, _⟩
        have hr_next : r < τ (n + 1) := by simpa [T_next, hk] using hrT
        refine (?_ : w r ≤ w s).trans hs
        rw [workloadPath_of_mem_Ico hx hτ hu (h1.trans hsr) hr_next,
          workloadPath_of_mem_Ico hx hτ hu h1 (hsr.trans_lt hr_next)]
        exact max_le_max_right 0 (by linarith [NNReal.coe_le_coe.mpr hsr])
    have hr_add : ENNReal.ofNNReal r ≤ (s : ℝ≥0∞) + (ε : ℝ≥0∞) := by
      rw [← ENNReal.coe_add, ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
      exact hqb.le.trans (min_le_right _ _)
    rw [rationalZeroHit_apply]
    exact (iInf₂_le
      (f := fun (q' : {q' : ℚ // 0 ≤ q'}) (_ : w ⟨(q'.1 : ℝ), by exact_mod_cast q'.2⟩ ≤ 0) ↦
        ENNReal.ofNNReal ⟨(q'.1 : ℝ), by exact_mod_cast q'.2⟩) ⟨q, hq_nn⟩ hwr).trans hr_add
  · rw [workloadPath_of_not_valid hv, rationalZeroHit_const, zeroHitTime_const]

/-- Joint Borel measurability of `(τ, u) ↦ zeroHitTime (workloadPath x τ u)`. -/
@[fun_prop] theorem measurable_zeroHitTime_workloadPath (x : ℝ) :
    Measurable (fun p : (ℕ → ℝ≥0) × (ℕ → ℝ) ↦ zeroHitTime (workloadPath x p.1 p.2)) := by
  rw [show (fun p : (ℕ → ℝ≥0) × (ℕ → ℝ) ↦ zeroHitTime (workloadPath x p.1 p.2)) =
    fun p ↦ rationalZeroHit (workloadPath x p.1 p.2) from
    funext fun p ↦ (rationalZeroHit_workloadPath_eq x p.1 p.2).symm]
  exact measurable_rationalZeroHit.comp (measurable_workloadPath x)

/-- Borel-measurable, pointwise-monotone zero-absorption map on `SkorokhodSpace ℝ` sending $w$ to
$t \mapsto \mathbf{1}_{t < \mathrm{rationalZeroHit}(w)} \max(w(t), 0)$. -/
noncomputable def stopAtZeroMap (w : SkorokhodSpace ℝ) : SkorokhodSpace ℝ :=
  let wPos : SkorokhodSpace ℝ := w.map (fun y : ℝ ↦ max y 0) (continuous_id.max continuous_const)
  if rationalZeroHit w = ⊤ then wPos else truncateBefore (rationalZeroHit w).toNNReal wPos
theorem stopAtZeroMap_def :
    stopAtZeroMap = fun w : SkorokhodSpace ℝ ↦
      let wPos : SkorokhodSpace ℝ :=
        w.map (fun y : ℝ ↦ max y 0) (continuous_id.max continuous_const)
      if rationalZeroHit w = ⊤ then wPos else
        truncateBefore (rationalZeroHit w).toNNReal wPos := by rfl

@[simp, grind =] theorem stopAtZeroMap_apply (w : SkorokhodSpace ℝ) (t : ℝ≥0) :
    stopAtZeroMap w t = if (t : ℝ≥0∞) < rationalZeroHit w then max (w t) 0 else 0 := by
  rw [stopAtZeroMap_def]; dsimp only
  split_ifs with htop hlt1 hlt2
  · rfl
  · exact (hlt1 (htop ▸ (ENNReal.coe_lt_top : (t : ℝ≥0∞) < ⊤))).elim
  · simp [show t < (rationalZeroHit w).toNNReal by
      rwa [← ENNReal.coe_lt_coe, ENNReal.coe_toNNReal htop]]
  · simp [show ¬ t < (rationalZeroHit w).toNNReal by
      rwa [← ENNReal.coe_lt_coe, ENNReal.coe_toNNReal htop]]

/-- `stopAtZeroMap` is Borel measurable on `SkorokhodSpace ℝ`. -/
@[fun_prop] theorem measurable_stopAtZeroMap : Measurable stopAtZeroMap := by
  classical
  refine measurable_into_skorokhodSpace fun t ↦ ?_
  have hS : MeasurableSet {w : SkorokhodSpace ℝ | (t : ℝ≥0∞) < rationalZeroHit w} :=
    measurableSet_lt measurable_const measurable_rationalZeroHit
  rw [show (fun w : SkorokhodSpace ℝ ↦ stopAtZeroMap w t) =
      {w : SkorokhodSpace ℝ | (t : ℝ≥0∞) < rationalZeroHit w}.piecewise
        (fun w ↦ max (w t) 0) (fun _ ↦ 0) by
    ext w; rw [stopAtZeroMap_apply]
    by_cases hw : (t : ℝ≥0∞) < rationalZeroHit w <;> simp [hw]]
  exact Measurable.piecewise hS ((SkorokhodSpace.measurable_eval t).max measurable_const)
    measurable_const

/-- Pointwise monotonicity of `stopAtZeroMap` on `SkorokhodSpace ℝ`. -/
theorem monotone_stopAtZeroMap : Monotone stopAtZeroMap := by
  intro w₁ w₂ hw t; rw [stopAtZeroMap_apply, stopAtZeroMap_apply]
  by_cases ht₁ : (t : ℝ≥0∞) < rationalZeroHit w₁
  · have ht₂ : (t : ℝ≥0∞) < rationalZeroHit w₂ := ht₁.trans_le (monotone_rationalZeroHit hw)
    simp only [ht₁, ht₂, ↓reduceIte]; exact max_le_max_right 0 (hw t)
  · simp only [ht₁, ↓reduceIte]; split_ifs
    · exact le_max_right _ 0
    · exact le_rfl

/-- Lower bound $x \le \tau_x$ for `workloadPath x τ u` ($x \ge 0$). -/
theorem zeroHitTime_workloadPath_ge {x : ℝ} (hx : 0 ≤ x) {τ : ℕ → ℝ≥0} {u : ℕ → ℝ} :
    ENNReal.ofNNReal ⟨x, hx⟩ ≤ zeroHitTime (workloadPath x τ u) := by
  let xnn : ℝ≥0 := ⟨x, hx⟩
  change (xnn : ℝ≥0∞) ≤ zeroHitTime (workloadPath x τ u)
  by_cases hv : 0 ≤ x ∧ IsValidArrivalSeq τ ∧ ∀ n, 0 ≤ u n
  · rw [zeroHitTime_apply]; refine le_iInf₂ fun t ht ↦ ?_
    rw [ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
    have hge : x - (t : ℝ) ≤ workloadPath x τ u t := by
      rw [workloadPath_apply_of_valid hv.1 hv.2.1 hv.2.2]
      exact rawWorkload_ge_sub hv.1 hv.2.1 hv.2.2 t
    change x ≤ (t : ℝ); linarith
  · rw [workloadPath_of_not_valid hv, zeroHitTime_const]
    rcases eq_or_lt_of_le hx with rfl | hx_pos
    · have hx0 : xnn = 0 := rfl; simp [hx0]
    · simp [not_le_of_gt hx_pos]

/-- Strict positivity of `zeroHitTime (workloadPath x τ u)` whenever $x > 0$. -/
theorem zeroHitTime_pos {x : ℝ} (hx : 0 < x) {τ : ℕ → ℝ≥0} {u : ℕ → ℝ} :
    0 < zeroHitTime (workloadPath x τ u) :=
  (ENNReal.coe_pos.mpr (NNReal.coe_pos.mp hx : (0 : ℝ≥0) < ⟨x, hx.le⟩)).trans_le
    (zeroHitTime_workloadPath_ge hx.le)

/-- When `zeroHitTime (workloadPath x τ u) < ⊤` ($x \ge 0$), `workloadPath x τ u` vanishes at
`(zeroHitTime (workloadPath x τ u)).toNNReal`. -/
theorem workloadPath_at_zeroHitTime {x : ℝ} (hx : 0 ≤ x) {τ : ℕ → ℝ≥0} {u : ℕ → ℝ}
    (h : zeroHitTime (workloadPath x τ u) < ⊤) :
    workloadPath x τ u (zeroHitTime (workloadPath x τ u)).toNNReal = 0 :=
  le_antisymm (zeroHitTime_toNNReal_nonpos h) (workloadPath_nonneg hx τ u _)

/-- Stopped workload formula $V^x_t = W^x_{t \wedge \tau_x}$ for $x \ge 0$. -/
theorem stopAtZeroMap_workloadPath_apply {x : ℝ} (hx : 0 ≤ x) {τ : ℕ → ℝ≥0} {u : ℕ → ℝ}
    (t : ℝ≥0) :
    stopAtZeroMap (workloadPath x τ u) t =
      if zeroHitTime (workloadPath x τ u) = ⊤ then workloadPath x τ u t
      else workloadPath x τ u (min t (zeroHitTime (workloadPath x τ u)).toNNReal) := by
  rw [stopAtZeroMap_apply, rationalZeroHit_workloadPath_eq,
    max_eq_left (workloadPath_nonneg hx τ u t)]
  by_cases htop : zeroHitTime (workloadPath x τ u) = ⊤
  · simp [htop]
  · have hfin : zeroHitTime (workloadPath x τ u) < ⊤ := lt_top_iff_ne_top.mpr htop
    simp only [htop, ↓reduceIte]
    by_cases ht : (t : ℝ≥0∞) < zeroHitTime (workloadPath x τ u)
    · have ht_nn : t < (zeroHitTime (workloadPath x τ u)).toNNReal := by
        rwa [← ENNReal.coe_lt_coe, ENNReal.coe_toNNReal htop]
      simp [ht, min_eq_left ht_nn.le]
    · have hge_nn : (zeroHitTime (workloadPath x τ u)).toNNReal ≤ t := by
        rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal htop]; exact not_lt.mp ht
      simp [ht, min_eq_right hge_nn, workloadPath_at_zeroHitTime hx hfin]

/-- For any arrival index $n$ with $\tau_n \le \tau_x$ along a valid workload path, the server has
experienced zero idle time on $[0, \tau_n)$, so `preJumpWorkload x τ u n` equals the unreflected
pre-jump netput $x + \sum_{k < n} u_k - \tau_n$. -/
theorem preJumpWorkload_eq_netput_of_le_zeroHitTime {x : ℝ} (hx : 0 ≤ x) {τ : ℕ → ℝ≥0}
    (hτ : IsValidArrivalSeq τ) {u : ℕ → ℝ} (hu : ∀ n, 0 ≤ u n) {n : ℕ}
    (h : (τ n : ℝ≥0∞) ≤ zeroHitTime (workloadPath x τ u)) :
    preJumpWorkload x τ u n = x + (∑ k ∈ Finset.range n, u k) - (τ n : ℝ) := by
  induction n with
  | zero =>
    rw [preJumpWorkload_zero, Finset.range_zero, Finset.sum_empty, add_zero, max_eq_left_iff]
    by_contra! hneg
    have hs_lt : (⟨x, hx⟩ : ℝ≥0) < τ 0 := NNReal.coe_lt_coe.mp (by change x < (τ 0 : ℝ); linarith)
    have hpos := le_zeroHitTime_iff_forall_lt_pos.mp h ⟨x, hx⟩ hs_lt
    rw [workloadPath_of_lt_first hx hτ hu hs_lt] at hpos
    change 0 < max (x - x) 0 at hpos; simp at hpos
  | succ n ih =>
    have hn_le : (τ n : ℝ≥0∞) ≤ zeroHitTime (workloadPath x τ u) :=
      (ENNReal.coe_le_coe.mpr (hτ.strictMono (lt_add_one n)).le).trans h
    rw [preJumpWorkload_succ, Finset.sum_range_succ]
    have hnonneg : 0 ≤ postJumpWorkload x τ u n - ((τ (n + 1) : ℝ) - (τ n : ℝ)) := by
      by_contra! hneg
      let s : ℝ≥0 := τ n + ⟨postJumpWorkload x τ u n, postJumpWorkload_nonneg x τ (hu n)⟩
      have hs_lt : s < τ (n + 1) := NNReal.coe_lt_coe.mp (by
        change (τ n : ℝ) + postJumpWorkload x τ u n < (τ (n + 1) : ℝ); linarith)
      have hpos := le_zeroHitTime_iff_forall_lt_pos.mp h s hs_lt
      rw [workloadPath_of_mem_Ico hx hτ hu le_self_add hs_lt] at hpos
      have hsub : (s : ℝ) - (τ n : ℝ) = postJumpWorkload x τ u n := by
        change ((τ n : ℝ) + postJumpWorkload x τ u n) - (τ n : ℝ) = _; ring
      rw [hsub, sub_self, max_self] at hpos; exact lt_irrefl 0 hpos
    rw [show preJumpWorkload x τ u n + u n - ((τ (n + 1) : ℝ) - (τ n : ℝ)) =
      postJumpWorkload x τ u n - ((τ (n + 1) : ℝ) - (τ n : ℝ)) from rfl, max_eq_left hnonneg,
      postJumpWorkload_apply, ih hn_le]
    ring

/-- For every `workloadPath x τ u`, the Lebesgue positive occupation time of the stopped path
`stopAtZeroMap (workloadPath x τ u)` equals `zeroHitTime (workloadPath x τ u)`. -/
@[simp] theorem posOccupationTime_stopAtZeroMap_workloadPath (x : ℝ) (τ : ℕ → ℝ≥0) (u : ℕ → ℝ) :
    SkorokhodSpace.posOccupationTime (stopAtZeroMap (workloadPath x τ u)) =
      zeroHitTime (workloadPath x τ u) := by
  have hset : {r : ℝ≥0 | 0 < stopAtZeroMap (workloadPath x τ u) r} =
      {r : ℝ≥0 | (r : ℝ≥0∞) < zeroHitTime (workloadPath x τ u)} := by
    ext r
    simp only [Set.mem_ofPred_eq, stopAtZeroMap_apply, rationalZeroHit_workloadPath_eq]
    split_ifs with hr
    · exact iff_of_true ((pos_of_lt_zeroHitTime hr).trans_le (le_max_left _ 0)) hr
    · simp [hr]
  have hmeas : MeasurableSet {r : ℝ≥0 | (r : ℝ≥0∞) < zeroHitTime (workloadPath x τ u)} :=
    measurableSet_lt measurable_coe_nnreal_ennreal measurable_const
  rw [SkorokhodSpace.posOccupationTime_def, hset, lintegral_indicator_one hmeas]
  induction zeroHitTime (workloadPath x τ u) using ENNReal.recTopCoe with
  | top =>
    rw [show {r : ℝ≥0 | (r : ℝ≥0∞) < ⊤} = {r : ℝ≥0 | (r : ℝ≥0∞) ≤ ⊤} by ext r; simp,
      TauCeti.nnvolume_setOf_coe_le]
  | coe t₀ =>
    rw [show {r : ℝ≥0 | (r : ℝ≥0∞) < (t₀ : ℝ≥0∞)} = Set.Ico 0 t₀ by ext r; simp,
      TauCeti.nnvolume_Ico, tsub_zero]

end Papers.arxiv_2607_29439
