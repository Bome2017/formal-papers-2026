module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanxi Zhang, Mingwu Yao, Qinghai Yang, Muyu
   Mei, "Network-Wide PAoI Guarantee in CF-mMIMO Networks with S&C Coexistence: A Unified
   Framework for Spatial Partitioning Toward xURLLC", arXiv:2604.06657 (v1),
   https://arxiv.org/abs/2604.06657. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Queueing.LindleyRecursion
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Order.Filter.Extr
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Basic
public import Mathlib.Topology.Defs.Filter

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.OrderClosed

/-!
# Stochastic Network Calculus Queueing, AoI, and PAoI/PAVP Bounds

Formalization of the problem statement (Sec. II-C, Eq. (2)), instantaneous/peak AoI, SNC
queueing framework, and MGF-based PAoI/PAVP bounds (Sec. III-A, App. A) from `arXiv:2604.06657v1`
under standard Lean axioms:

1. **Problem formulation & SNC/FCFS queues (Eq. (2), Def. 1, Lemma 1, Eqs. (4)–(5))**:
   `IsOptimalPartition`, `IsExactServer`, `fcfsServiceStart`, `fcfsDeparture`,
   `fcfs_isExactServer`, `fcfsServiceStart_sub_eq_lindleyWait`, `fcfsDeparture_lt_succ`,
   `fcfsDeparture_monotoneOn`.
2. **Instantaneous AoI & PAoI (Sec. III-A, Eqs. (3), (6))**: `instAoI`, `peakAoI`,
   `instAoI_eq_sub`, `instAoI_at_dep_succ`, `tendsto_instAoI_nhdsLT_eq_peakAoI`,
   `tendsto_instAoI_fcfsDeparture_nhdsLT`, `peakAoI_eq_add`, `peakAoI_eq_sup_add`,
   `peakAoI_fcfs_eq_sup`.
3. **PAoI & PAVP MGF bounds (Lemma 2, Eq. (7), Appendix A)**: `paoi_mgf_bound`,
   `pavp_mgf_upper_bound`, `pavp_mgf_upper_bound_at`.
-/

namespace Papers.arxiv_2604_06657

public section

open MeasureTheory ProbabilityTheory
open scoped Topology

/-! ### 1. Problem Formulation, Exact SNC Server, and FCFS Recursion -/

/-- Problem `P` (Sec. II-C, Eq. (2)): `β_star ∈ [0, 1]`
minimizes the statistical network-wide PAVP `P(β){Δ(β) > ζ}` over `β ∈ [0, 1]`. -/
def IsOptimalPartition {Ω : Type*} [MeasurableSpace Ω] (P : ℝ → Measure Ω)
    (Δ : ℝ → Ω → ℝ) (ζ β_star : ℝ) : Prop :=
  β_star ∈ Set.Icc (0 : ℝ) 1 ∧
    IsMinOn (fun β ↦ (P β).real {ω | ζ < Δ β ω}) (Set.Icc 0 1) β_star

/-- Definitional unfolding of `IsOptimalPartition`. -/
lemma isOptimalPartition_def {Ω : Type*} [MeasurableSpace Ω] (P : ℝ → Measure Ω)
    (Δ : ℝ → Ω → ℝ) (ζ β_star : ℝ) :
    IsOptimalPartition P Δ ζ β_star ↔
      β_star ∈ Set.Icc (0 : ℝ) 1 ∧
        IsMinOn (fun β ↦ (P β).real {ω | ζ < Δ β ω}) (Set.Icc 0 1) β_star := by rfl

/-- Simp characterization of `IsOptimalPartition`. -/
@[simp] theorem isOptimalPartition_iff {Ω : Type*} [MeasurableSpace Ω] (P : ℝ → Measure Ω)
    (Δ : ℝ → Ω → ℝ) (ζ β_star : ℝ) :
    IsOptimalPartition P Δ ζ β_star ↔
      β_star ∈ Set.Icc (0 : ℝ) 1 ∧
        IsMinOn (fun β ↦ (P β).real {ω | ζ < Δ β ω}) (Set.Icc 0 1) β_star := by rfl

/-- Definition 1: `TD n = max_{1 ≤ v ≤ n} (TA v + TS v n)` for every packet `n ≥ 1`. -/
def IsExactServer (TA TD : ℕ → ℝ) (TS : ℕ → ℕ → ℝ) : Prop :=
  ∀ (n : ℕ) (hn : 1 ≤ n),
    TD n = (Finset.Icc 1 n).sup' (Finset.nonempty_Icc.mpr hn) (fun v ↦ TA v + TS v n)

/-- Definitional unfolding of `IsExactServer`. -/
lemma isExactServer_def (TA TD : ℕ → ℝ) (TS : ℕ → ℕ → ℝ) : IsExactServer TA TD TS ↔
    ∀ (n : ℕ) (hn : 1 ≤ n),
      TD n = (Finset.Icc 1 n).sup' (Finset.nonempty_Icc.mpr hn) (fun v ↦ TA v + TS v n) := by rfl

/-- Simp characterization of `IsExactServer`. -/
@[simp] theorem isExactServer_iff (TA TD : ℕ → ℝ) (TS : ℕ → ℕ → ℝ) : IsExactServer TA TD TS ↔
    ∀ (n : ℕ) (hn : 1 ≤ n),
      TD n = (Finset.Icc 1 n).sup' (Finset.nonempty_Icc.mpr hn) (fun v ↦ TA v + TS v n) := by rfl

/-- Service start time `Z(n)`: `Z(1) = TA(1)`, `Z(n+1) = max (TA(n+1)) (Z(n) + TS(n))`. -/
noncomputable def fcfsServiceStart (TA TS : ℕ → ℝ) : ℕ → ℝ
  | 0 => TA 0
  | 1 => TA 1
  | n + 2 => max (TA (n + 2)) (fcfsServiceStart TA TS (n + 1) + TS (n + 1))

/-- Definitional case split for `fcfsServiceStart`. -/
lemma fcfsServiceStart_def (TA TS : ℕ → ℝ) (n : ℕ) : fcfsServiceStart TA TS n = match n with
    | 0 => TA 0 | 1 => TA 1
    | k + 2 => max (TA (k + 2)) (fcfsServiceStart TA TS (k + 1) + TS (k + 1)) := by
  cases n with | zero => rfl | succ k => cases k <;> rfl

/-- `fcfsServiceStart` at `0`. -/
@[simp] theorem fcfsServiceStart_zero (TA TS : ℕ → ℝ) : fcfsServiceStart TA TS 0 = TA 0 := by rfl
/-- `fcfsServiceStart` at `1`. -/
@[simp] theorem fcfsServiceStart_one (TA TS : ℕ → ℝ) : fcfsServiceStart TA TS 1 = TA 1 := by rfl
/-- Recursive step for `fcfsServiceStart` at `n + 2`. -/
@[simp] theorem fcfsServiceStart_succ_succ (TA TS : ℕ → ℝ) (n : ℕ) :
    fcfsServiceStart TA TS (n + 2) =
      max (TA (n + 2)) (fcfsServiceStart TA TS (n + 1) + TS (n + 1)) := by rfl

/-- Recursive step for `fcfsServiceStart` at `n + 1` whenever `1 ≤ n`. -/
theorem fcfsServiceStart_succ_of_pos (TA TS : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    fcfsServiceStart TA TS (n + 1) = max (TA (n + 1)) (fcfsServiceStart TA TS n + TS n) := by
  cases n with | zero => omega | succ k => rfl

/-- Departure time `TD(n)` for an FCFS queue: `TD(0) = 0` and `TD(n) = Z(n) + TS(n)`. -/
noncomputable def fcfsDeparture (TA TS : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => fcfsServiceStart TA TS (n + 1) + TS (n + 1)

/-- Definitional case split for `fcfsDeparture`. -/
lemma fcfsDeparture_def (TA TS : ℕ → ℝ) (n : ℕ) : fcfsDeparture TA TS n = match n with
    | 0 => 0 | k + 1 => fcfsServiceStart TA TS (k + 1) + TS (k + 1) := by cases n <;> rfl

/-- `fcfsDeparture` at `0`. -/
@[simp] theorem fcfsDeparture_zero (TA TS : ℕ → ℝ) : fcfsDeparture TA TS 0 = 0 := by rfl
/-- `fcfsDeparture` at `n + 1`. -/
@[simp] theorem fcfsDeparture_succ (TA TS : ℕ → ℝ) (n : ℕ) :
    fcfsDeparture TA TS (n + 1) = fcfsServiceStart TA TS (n + 1) + TS (n + 1) := by rfl

/-- `fcfsDeparture` at `n` whenever `1 ≤ n`. -/
theorem fcfsDeparture_of_pos (TA TS : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    fcfsDeparture TA TS n = fcfsServiceStart TA TS n + TS n := by
  cases n with | zero => omega | succ k => rfl

private lemma sup'_add_const {α : Type*} (s : Finset α) (hs : s.Nonempty) (f : α → ℝ) (c : ℝ) :
    s.sup' hs f + c = s.sup' hs (fun x ↦ f x + c) := by
  refine le_antisymm ?_ (Finset.sup'_le _ _ fun x hx ↦ add_le_add (Finset.le_sup' f hx) le_rfl)
  rw [← le_sub_iff_add_le, Finset.sup'_le_iff]
  exact fun x hx ↦ le_sub_iff_add_le.mpr (Finset.le_sup' (fun y ↦ f y + c) hx)

/-- Eq. (5): inductive service-start formula
`Z(n) = max_{1 ≤ v ≤ n} (TA(v) + ∑_{l=v}^{n-1} TS(l))` for `n ≥ 1`. -/
theorem fcfsServiceStart_eq_sup (TA TS : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    fcfsServiceStart TA TS n = (Finset.Icc 1 n).sup' (Finset.nonempty_Icc.mpr hn)
      (fun v ↦ TA v + ∑ l ∈ Finset.Ico v n, TS l) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  induction m with
  | zero => simp [Finset.Icc_self]
  | succ m ih =>
    have hm1 : 1 ≤ m + 1 := Nat.succ_pos m
    have hne1 : (Finset.Icc 1 (m + 1)).Nonempty := Finset.nonempty_Icc.mpr hm1
    let g := fun v ↦ TA v + ∑ l ∈ Finset.Ico v (m + 2), TS l
    have hsup : (Finset.Icc 1 (m + 1)).sup' hne1
          (fun v ↦ TA v + ∑ l ∈ Finset.Ico v (m + 1), TS l) + TS (m + 1) =
        (Finset.Icc 1 (m + 1)).sup' hne1 g := by
      rw [sup'_add_const _ hne1]
      exact Finset.sup'_congr hne1 rfl fun v hv ↦ by
        rw [add_assoc, ← Finset.sum_Ico_succ_top (Finset.mem_Icc.mp hv).2]
    rw [fcfsServiceStart_succ_succ, ih hm1, hsup]
    refine le_antisymm (max_le (by simpa [g] using Finset.le_sup' g (Finset.mem_Icc.mpr
        ⟨Nat.succ_pos (m + 1), le_rfl⟩)) (Finset.sup'_le _ _ fun v hv ↦ Finset.le_sup' g
        (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hv).1, (Finset.mem_Icc.mp hv).2.trans
          (Nat.le_add_right _ 1)⟩))) (Finset.sup'_le _ _ fun v hv ↦ ?_)
    rcases (Finset.mem_Icc.mp hv).2.eq_or_lt with htop | hlt
    · subst htop; simp [g]
    · exact (Finset.le_sup' g (Finset.mem_Icc.mpr
        ⟨(Finset.mem_Icc.mp hv).1, Nat.lt_succ_iff.mp hlt⟩)).trans (le_max_right _ _)

/-- Lemma 1 (departure formula, Eq. (4)):
`TD(n) = max_{1 ≤ v ≤ n} (TA(v) + ∑_{l=v}^n TS(l))` for `n ≥ 1`. -/
theorem fcfsDeparture_eq_sup (TA TS : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    fcfsDeparture TA TS n = (Finset.Icc 1 n).sup' (Finset.nonempty_Icc.mpr hn)
      (fun v ↦ TA v + ∑ l ∈ Finset.Icc v n, TS l) := by
  have hne : (Finset.Icc 1 n).Nonempty := Finset.nonempty_Icc.mpr hn
  rw [fcfsDeparture_of_pos TA TS hn, fcfsServiceStart_eq_sup TA TS hn, sup'_add_const _ hne]
  exact Finset.sup'_congr hne rfl fun v hv ↦ by
    rw [add_assoc, ← Finset.Ico_add_one_right_eq_Icc,
      Finset.sum_Ico_succ_top (Finset.mem_Icc.mp hv).2]

/-- Lemma 1: an FCFS queue with packet service times `TS` is an exact server. -/
theorem fcfs_isExactServer (TA TS : ℕ → ℝ) :
    IsExactServer TA (fcfsDeparture TA TS) (fun v n ↦ ∑ l ∈ Finset.Icc v n, TS l) :=
  fun _ hn ↦ fcfsDeparture_eq_sup TA TS hn

/-- Connection between FCFS waiting time `Z(n) - TA(n)` and `ProbabilityTheory.lindleyWait`. -/
theorem fcfsServiceStart_sub_eq_lindleyWait (TA TS : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    fcfsServiceStart TA TS n - TA n = ProbabilityTheory.lindleyWait 0 (fun k ↦ TS (k + 1))
      (fun k ↦ TA (k + 2) - TA (k + 1)) (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [fcfsServiceStart_succ_succ, lindleyWait_succ, ← ih (Nat.succ_pos m), ← max_sub_sub_right,
      sub_self]
    congr 1; ring

/-- Strict step increase of FCFS departure times when `1 ≤ n` and `0 < TS (n + 1)`. -/
theorem fcfsDeparture_lt_succ (TA TS : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) (hTS : 0 < TS (n + 1)) :
    fcfsDeparture TA TS n < fcfsDeparture TA TS (n + 1) := by
  rw [fcfsDeparture_of_pos TA TS hn, fcfsDeparture_succ, fcfsServiceStart_succ_of_pos TA TS hn]
  linarith [le_max_right (TA (n + 1)) (fcfsServiceStart TA TS n + TS n)]

/-- FCFS departure times are nondecreasing on `Set.Ici 1` whenever service times on `n ≥ 1`
are nonnegative. -/
theorem fcfsDeparture_monotoneOn (TA TS : ℕ → ℝ) (hTS : ∀ n, 1 ≤ n → 0 ≤ TS n) :
    MonotoneOn (fcfsDeparture TA TS) (Set.Ici 1) := by
  have hstep : ∀ n, 1 ≤ n → fcfsDeparture TA TS n ≤ fcfsDeparture TA TS (n + 1) := fun n hn ↦ by
    rw [fcfsDeparture_of_pos TA TS hn, fcfsDeparture_succ, fcfsServiceStart_succ_of_pos TA TS hn]
    linarith [le_max_right (TA (n + 1)) (fcfsServiceStart TA TS n + TS n),
      hTS (n + 1) (Nat.succ_pos n)]
  intro a ha b hb hab
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction k with
  | zero => simp
  | succ k ih =>
    have hak : 1 ≤ a + k := le_trans ha (Nat.le_add_right a k)
    exact (ih hak (Nat.le_add_right a k)).trans (hstep (a + k) hak)

/-! ### 2. Instantaneous AoI and Peak AoI (Sec. III-A, Eqs. (3) & (6)) -/

/-- Instantaneous Age of Information (AoI) at time `t` (Sec. III-A, `bare_jrnl.tex:801`):
`Δ(t) = t - sSup (TA '' {n | 1 ≤ n ∧ TD n < t})`. -/
noncomputable def instAoI (TA TD : ℕ → ℝ) (t : ℝ) : ℝ :=
  t - sSup (TA '' {n : ℕ | 1 ≤ n ∧ TD n < t})

/-- Definitional unfolding of `instAoI`. -/
lemma instAoI_def (TA TD : ℕ → ℝ) :
    instAoI TA TD = fun t ↦ t - sSup (TA '' {n : ℕ | 1 ≤ n ∧ TD n < t}) := by rfl

/-- Simp evaluation of `instAoI`. -/
@[simp] theorem instAoI_apply (TA TD : ℕ → ℝ) (t : ℝ) :
    instAoI TA TD t = t - sSup (TA '' {n : ℕ | 1 ≤ n ∧ TD n < t}) := by rfl

/-- Peak Age of Information (PAoI, Eq. (3)): `Δ(n) = TD(n + 1) - TA(n)`. -/
noncomputable def peakAoI (TA TD : ℕ → ℝ) (n : ℕ) : ℝ := TD (n + 1) - TA n
/-- Definitional unfolding of `peakAoI`. -/
lemma peakAoI_def (TA TD : ℕ → ℝ) (n : ℕ) : peakAoI TA TD n = TD (n + 1) - TA n := by rfl
/-- Simp evaluation of `peakAoI`. -/
@[simp] theorem peakAoI_apply (TA TD : ℕ → ℝ) (n : ℕ) :
    peakAoI TA TD n = TD (n + 1) - TA n := by rfl

/-- Between departures `TD n < t ≤ TD (n + 1)` (`1 ≤ n`), for monotone arrival and departure
times on `Set.Ici 1`, the instantaneous AoI satisfies `instAoI TA TD t = t - TA n`. -/
theorem instAoI_eq_sub {TA TD : ℕ → ℝ} {n : ℕ} {t : ℝ} (hn : 1 ≤ n)
    (hTA : MonotoneOn TA (Set.Ici 1)) (hTD : MonotoneOn TD (Set.Ici 1))
    (ht : t ∈ Set.Ioc (TD n) (TD (n + 1))) :
    instAoI TA TD t = t - TA n := by
  let S : Set ℕ := {m : ℕ | 1 ≤ m ∧ TD m < t}
  have hmem : TA n ∈ TA '' S := ⟨n, ⟨hn, ht.1⟩, rfl⟩
  have hupp : TA n ∈ upperBounds (TA '' S) := by
    rintro _ ⟨m, ⟨hm1, hmt⟩, rfl⟩
    have hmn : m ≤ n := by
      by_contra hlt
      have hle : n + 1 ≤ m := by omega
      have hTD_le := hTD (show 1 ≤ n + 1 by omega) hm1 hle
      linarith [ht.2]
    exact hTA hm1 hn hmn
  have hsup : sSup (TA '' S) = TA n :=
    le_antisymm (csSup_le ⟨TA n, hmem⟩ hupp) (le_csSup ⟨TA n, hupp⟩ hmem)
  rw [instAoI_apply]; exact congrArg (t - ·) hsup

/-- At `t = TD (n + 1)` with `TD n < TD (n + 1)`, instantaneous AoI equals `peakAoI TA TD n`. -/
theorem instAoI_at_dep_succ {TA TD : ℕ → ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hTA : MonotoneOn TA (Set.Ici 1)) (hTD : MonotoneOn TD (Set.Ici 1))
    (hlt : TD n < TD (n + 1)) :
    instAoI TA TD (TD (n + 1)) = peakAoI TA TD n := by
  rw [instAoI_eq_sub hn hTA hTD ⟨hlt, le_rfl⟩, peakAoI_apply]

/-- Left-limit characterization of PAoI (Sec. III-A): as `t → TD (n + 1)⁻`, `instAoI TA TD t`
converges to `peakAoI TA TD n`. -/
theorem tendsto_instAoI_nhdsLT_eq_peakAoI {TA TD : ℕ → ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hTA : MonotoneOn TA (Set.Ici 1)) (hTD : MonotoneOn TD (Set.Ici 1))
    (hlt : TD n < TD (n + 1)) :
    Filter.Tendsto (instAoI TA TD) (𝓝[<] (TD (n + 1))) (𝓝 (peakAoI TA TD n)) := by
  have hev : ∀ᶠ t in 𝓝[<] (TD (n + 1)), t - TA n = instAoI TA TD t := by
    filter_upwards [Ioc_mem_nhdsLT hlt] with t ht
    exact (instAoI_eq_sub hn hTA hTD ht).symm
  have htend : Filter.Tendsto (fun t : ℝ ↦ t - TA n) (𝓝[<] (TD (n + 1)))
      (𝓝 (peakAoI TA TD n)) := by
    rw [peakAoI_apply]
    exact (Filter.tendsto_id.sub tendsto_const_nhds).mono_left nhdsWithin_le_nhds
  exact htend.congr' hev

/-- Left-limit of instantaneous AoI at FCFS departure `fcfsDeparture TA TS (n + 1)` equals
`peakAoI TA (fcfsDeparture TA TS) n`. -/
theorem tendsto_instAoI_fcfsDeparture_nhdsLT (TA TS : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n)
    (hTA : MonotoneOn TA (Set.Ici 1)) (hTS : ∀ k, 1 ≤ k → 0 ≤ TS k)
    (hTS_succ : 0 < TS (n + 1)) :
    Filter.Tendsto (instAoI TA (fcfsDeparture TA TS))
      (𝓝[<] (fcfsDeparture TA TS (n + 1))) (𝓝 (peakAoI TA (fcfsDeparture TA TS) n)) :=
  tendsto_instAoI_nhdsLT_eq_peakAoI hn hTA (fcfsDeparture_monotoneOn TA TS hTS)
    (fcfsDeparture_lt_succ TA TS hn hTS_succ)

/-- Second line of Eq. (3): `Δ(n) = (TD(n + 1) - TA(n + 1)) + (TA(n + 1) - TA(n))`. -/
theorem peakAoI_eq_add (TA TD : ℕ → ℝ) (n : ℕ) :
    peakAoI TA TD n = (TD (n + 1) - TA (n + 1)) + (TA (n + 1) - TA n) := by
  rw [peakAoI_def]; ring

/-- Eq. (6): for any exact `TS` server,
`Δ(n) = max_{1 ≤ v ≤ n+1} (TS(v, n+1) - TA(v, n+1)) + TA(n, n+1)`. -/
theorem peakAoI_eq_sup_add {TA TD : ℕ → ℝ} {TS : ℕ → ℕ → ℝ}
    (hserv : IsExactServer TA TD TS) (n : ℕ) :
    peakAoI TA TD n = (Finset.Icc 1 (n + 1)).sup' (Finset.nonempty_Icc.mpr (Nat.succ_pos n))
      (fun v ↦ TS v (n + 1) - (TA (n + 1) - TA v)) + (TA (n + 1) - TA n) := by
  have hne : (Finset.Icc 1 (n + 1)).Nonempty := Finset.nonempty_Icc.mpr (Nat.succ_pos n)
  rw [peakAoI_eq_add, hserv (n + 1) (Nat.succ_pos n), sub_eq_add_neg, sup'_add_const _ hne]
  congr 1; exact Finset.sup'_congr hne rfl fun v _ ↦ by ring

/-- FCFS specialization of Eq. (6) via Lemma 1. -/
theorem peakAoI_fcfs_eq_sup (TA TS : ℕ → ℝ) (n : ℕ) :
    peakAoI TA (fcfsDeparture TA TS) n =
      (Finset.Icc 1 (n + 1)).sup' (Finset.nonempty_Icc.mpr (Nat.succ_pos n))
        (fun v ↦ (∑ l ∈ Finset.Icc v (n + 1), TS l) - (TA (n + 1) - TA v)) +
        (TA (n + 1) - TA n) := peakAoI_eq_sup_add (fcfs_isExactServer TA TS) n

/-! ### 3. MGF-Based PAoI & PAVP Upper Bound (Lemma 2, Eq. (7), Appendix A) -/

private lemma integrable_exp_neg_mul_of_nonneg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {θ : ℝ} (hθ : 0 < θ) (hX : Measurable X)
    (hnn : ∀ ω, 0 ≤ X ω) : Integrable (fun ω ↦ Real.exp (-θ * X ω)) P :=
  Integrable.of_bound ((measurable_const_mul (-θ)).comp hX).exp.aestronglyMeasurable 1
    (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hθ.le) (hnn ω)))

private lemma one_le_mgf_mul_mgf_neg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (θ : ℝ)
    (hpos : Integrable (fun ω ↦ Real.exp (θ * X ω)) P)
    (hneg : Integrable (fun ω ↦ Real.exp (-θ * X ω)) P) : 1 ≤ mgf X P θ * mgf X P (-θ) := by
  set F := mgf X P θ; set G := mgf X P (-θ); set a := Real.sqrt G; set b := Real.sqrt F
  have hF : 0 < F := mgf_pos hpos; have hG : 0 < G := mgf_pos hneg
  have h1 : Integrable (fun ω ↦ a ^ 2 * Real.exp (θ * X ω) - 2 * a * b) P :=
    (hpos.const_mul (a ^ 2)).sub (integrable_const (2 * a * b))
  have hnn : 0 ≤ ∫ ω, (a ^ 2 * Real.exp (θ * X ω) - 2 * a * b + b ^ 2 * Real.exp (-θ * X ω)) ∂P :=
    integral_nonneg fun ω ↦ by
      have e1 : Real.exp ((θ / 2) * X ω) ^ 2 = Real.exp (θ * X ω) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      have e2 : Real.exp (-(θ / 2) * X ω) ^ 2 = Real.exp (-θ * X ω) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      have e3 : Real.exp ((θ / 2) * X ω) * Real.exp (-(θ / 2) * X ω) = 1 := by
        rw [← Real.exp_add]; convert Real.exp_zero using 2; ring
      rw [show a ^ 2 * Real.exp (θ * X ω) - 2 * a * b + b ^ 2 * Real.exp (-θ * X ω) =
          (a * Real.exp ((θ / 2) * X ω) - b * Real.exp (-(θ / 2) * X ω)) ^ 2 by
        linear_combination a ^ 2 * e1.symm + b ^ 2 * e2.symm - 2 * a * b * e3.symm]
      exact sq_nonneg _
  rw [integral_add h1 (hneg.const_mul (b ^ 2)),
    integral_sub (hpos.const_mul (a ^ 2)) (integrable_const (2 * a * b)),
    integral_const_mul, integral_const, probReal_univ, one_smul, integral_const_mul] at hnn
  change 0 ≤ a ^ 2 * F - 2 * a * b + b ^ 2 * G at hnn
  rw [Real.sq_sqrt hG.le, Real.sq_sqrt hF.le, mul_assoc 2 a b,
    show a * b = Real.sqrt (F * G) by rw [← Real.sqrt_mul hG.le, mul_comm G F]] at hnn
  have hsq_le : F * G ≤ (F * G) ^ 2 :=
    (Real.sq_sqrt (mul_pos hF hG).le).symm.trans_le
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) (by linarith) 2)
  exact (mul_le_mul_iff_right₀ (mul_pos hF hG)).mp (by simpa [sq] using hsq_le)

private lemma sum_Ico_sub_eq (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ k ∈ Finset.Ico a b, (f (k + 1) - f k) = f b - f a := by
  induction b with
  | zero => obtain rfl := Nat.le_zero.mp hab; simp
  | succ b ih =>
    rcases hab.eq_or_lt with rfl | hlt
    · simp
    · rw [Finset.sum_Ico_succ_top (Nat.lt_succ_iff.mp hlt), ih (Nat.lt_succ_iff.mp hlt)]; ring

private lemma branch_term_eq {TA TS : ℕ → ℝ} {n v : ℕ} (hvn : v ≤ n + 1) :
    (∑ l ∈ Finset.Icc v (n + 1), TS l) - (TA (n + 1) - TA v) + (TA (n + 1) - TA n) =
      if v = n + 1 then TS (n + 1) + (TA (n + 1) - TA n)
      else (∑ l ∈ Finset.Icc v (n + 1), TS l) - ∑ k ∈ Finset.Ico v n, (TA (k + 1) - TA k) := by
  split_ifs with h
  · subst h; simp
  · rw [sum_Ico_sub_eq TA (Nat.lt_succ_iff.mp (lt_of_le_of_ne hvn h))]; ring

/-- Lemma 2 (MGF bound, Appendix A): under i.i.d. nonnegative inter-arrival times and service
times independent across the arrival and service streams, if `0 < θ` and
`mgf A₁ P (-θ) * mgf S₁ P θ < 1`, then `exp (θ * Δ(n))` is integrable and
`mgf (Δ(n)) P θ ≤ mgf A₁ P θ / ((mgf S₁ P θ)⁻¹ - mgf A₁ P (-θ))`. -/
theorem paoi_mgf_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {TA TS : ℕ → Ω → ℝ} {θ : ℝ} {n : ℕ} (hn : 1 ≤ n) (hθ : 0 < θ)
    (hA_meas : ∀ k, 1 ≤ k → Measurable (fun ω ↦ TA (k + 1) ω - TA k ω))
    (hS_meas : ∀ k, 1 ≤ k → Measurable (TS k))
    (hA_nonneg : ∀ k, 1 ≤ k → ∀ ω, 0 ≤ TA (k + 1) ω - TA k ω)
    (hindep : iIndepFun (Sum.elim (fun k : ℕ ↦ fun ω ↦ TA (k + 2) ω - TA (k + 1) ω)
      (fun k : ℕ ↦ TS (k + 1))) P)
    (hA_ident : ∀ k, 1 ≤ k → IdentDistrib (fun ω ↦ TA (k + 1) ω - TA k ω)
      (fun ω ↦ TA 2 ω - TA 1 ω) P P)
    (hS_ident : ∀ k, 1 ≤ k → IdentDistrib (TS k) (TS 1) P P)
    (hA_int : Integrable (fun ω ↦ Real.exp (θ * (TA 2 ω - TA 1 ω))) P)
    (hS_int : Integrable (fun ω ↦ Real.exp (θ * TS 1 ω)) P)
    (hstab : mgf (fun ω ↦ TA 2 ω - TA 1 ω) P (-θ) * mgf (TS 1) P θ < 1) :
    Integrable (fun ω ↦ Real.exp (θ *
      peakAoI (fun m ↦ TA m ω) (fcfsDeparture (fun m ↦ TA m ω) (fun m ↦ TS m ω)) n)) P ∧
    mgf (fun ω ↦
      peakAoI (fun m ↦ TA m ω) (fcfsDeparture (fun m ↦ TA m ω) (fun m ↦ TS m ω)) n) P θ ≤
      mgf (fun ω ↦ TA 2 ω - TA 1 ω) P θ /
        ((mgf (TS 1) P θ)⁻¹ - mgf (fun ω ↦ TA 2 ω - TA 1 ω) P (-θ)) := by
  classical
  let A : ℕ → Ω → ℝ := fun k ω ↦ TA (k + 1) ω - TA k ω
  let Δ : Ω → ℝ := fun ω ↦
    peakAoI (fun m ↦ TA m ω) (fcfsDeparture (fun m ↦ TA m ω) (fun m ↦ TS m ω)) n
  let Y : ℕ → Ω → ℝ := fun v ω ↦ if v = n + 1 then TS (n + 1) ω + A n ω
    else (∑ l ∈ Finset.Icc v (n + 1), TS l ω) - ∑ k ∈ Finset.Ico v n, A k ω
  let Uneg : ℕ ⊕ ℕ → Ω → ℝ := fun i ω ↦
    match i with | .inl k => -A (k + 1) ω | .inr k => TS (k + 1) ω
  have hUneg_indep : iIndepFun Uneg P :=
    (hindep.comp (Sum.elim (fun _ ↦ Neg.neg) (fun _ ↦ id)) fun i ↦ by
      cases i <;> [exact measurable_neg; exact measurable_id]).congr
      (fun i ↦ Filter.Eventually.of_forall fun ω ↦ by cases i <;> rfl)
  have hUneg_meas : ∀ i, Measurable (Uneg i) := fun i ↦ by
    cases i with
    | inl k => exact (hA_meas _ (Nat.succ_pos k)).neg
    | inr k => exact hS_meas _ (Nat.succ_pos k)
  have hA_int_neg : ∀ k, 1 ≤ k → Integrable (fun ω ↦ Real.exp (-θ * A k ω)) P := fun k hk ↦
    integrable_exp_neg_mul_of_nonneg hθ (hA_meas k hk) (hA_nonneg k hk)
  have hS_int_all : ∀ k, 1 ≤ k → Integrable (fun ω ↦ Real.exp (θ * TS k ω)) P := fun k hk ↦
    ((hS_ident k hk).comp (measurable_const_mul θ).exp).integrable_iff.mpr hS_int
  have hUneg_int : ∀ i, Integrable (fun ω ↦ Real.exp (θ * Uneg i ω)) P := fun i ↦ by
    cases i with
    | inl k => simpa [Uneg, neg_mul, mul_neg] using hA_int_neg (k + 1) (Nat.succ_pos k)
    | inr k => exact hS_int_all (k + 1) (Nat.succ_pos k)
  let M_A := mgf (A 1) P θ; let M_An := mgf (A 1) P (-θ); let M_S := mgf (TS 1) P θ
  have hMA_pos : 0 < M_A := mgf_pos hA_int
  have hMAn_pos : 0 < M_An := mgf_pos (hA_int_neg 1 le_rfl)
  have hMS_pos : 0 < M_S := mgf_pos hS_int
  have hCS : 1 ≤ M_A * M_An := one_le_mgf_mul_mgf_neg θ hA_int (hA_int_neg 1 le_rfl)
  have hne : (Finset.Icc 1 (n + 1)).Nonempty := Finset.nonempty_Icc.mpr (Nat.succ_pos n)
  have hΔ_eq : ∀ ω, Δ ω = (Finset.Icc 1 (n + 1)).sup' hne (fun v ↦ Y v ω) := fun ω ↦ by
    dsimp only [Δ]; rw [peakAoI_fcfs_eq_sup, sup'_add_const _ hne]
    exact Finset.sup'_congr hne rfl fun v hv ↦
      branch_term_eq (TA := fun m ↦ TA m ω) (TS := fun m ↦ TS m ω) (Finset.mem_Icc.mp hv).2
  have hΔ_meas : Measurable Δ := by
    rw [show Δ = (Finset.Icc 1 (n + 1)).sup' hne Y by ext ω; rw [hΔ_eq ω, Finset.sup'_apply]]
    exact Finset.measurable_sup' hne fun v hv ↦ by
      have hv1 : 1 ≤ v := (Finset.mem_Icc.mp hv).1
      by_cases hvn : v = n + 1
      · simp only [Y, hvn, ↓reduceIte]
        exact (hS_meas (n + 1) (Nat.succ_pos n)).add (hA_meas n hn)
      · simp only [Y, hvn, ↓reduceIte]
        exact (Finset.measurable_sum _ fun l hl ↦
            hS_meas l (hv1.trans (Finset.mem_Icc.mp hl).1)).sub
          (Finset.measurable_sum _ fun k hk ↦ hA_meas k (hv1.trans (Finset.mem_Ico.mp hk).1))
  have hY_int_mgf : ∀ v ∈ Finset.Icc 1 (n + 1), Integrable (fun ω ↦ Real.exp (θ * Y v ω)) P ∧
      mgf (Y v) P θ ≤ M_A * M_S * (M_S * M_An) ^ (n + 1 - v) := by
    intro v hv
    have hv1 : 1 ≤ v := (Finset.mem_Icc.mp hv).1
    have hvn : v ≤ n + 1 := (Finset.mem_Icc.mp hv).2
    by_cases hEq : v = n + 1
    · subst hEq
      have hind_pair : TS (n + 1) ⟂ᵢ[P] A n := by
        simpa only [Sum.elim_inr, Sum.elim_inl, show n - 1 + 2 = n + 1 by omega,
          show n - 1 + 1 = n by omega] using
          hindep.indepFun (i := Sum.inr n) (j := Sum.inl (n - 1)) Sum.inr_ne_inl
      have hA_int_n : Integrable (fun ω ↦ Real.exp (θ * A n ω)) P :=
        ((hA_ident n hn).comp (measurable_const_mul θ).exp).integrable_iff.mpr hA_int
      rw [show Y (n + 1) = TS (n + 1) + A n from by ext ω; simp [Y]]
      refine ⟨hind_pair.integrable_exp_mul_add (hS_int_all (n + 1) (Nat.succ_pos n)) hA_int_n, ?_⟩
      rw [hind_pair.mgf_add' (hS_meas (n + 1) (Nat.succ_pos n)).aestronglyMeasurable
          (hA_meas n hn).aestronglyMeasurable,
        mgf_congr_of_identDistrib _ _ (hS_ident (n + 1) (Nat.succ_pos n)) θ,
        mgf_congr_of_identDistrib _ _ (hA_ident n hn) θ]
      simp only [Nat.sub_self, pow_zero, mul_one]; exact le_of_eq (mul_comm M_S M_A)
    · have hvle : v ≤ n := Nat.lt_succ_iff.mp (lt_of_le_of_ne hvn hEq)
      let sL : Finset (ℕ ⊕ ℕ) := (Finset.Ico (v - 1) (n - 1)).map Function.Embedding.inl
      let sR : Finset (ℕ ⊕ ℕ) := (Finset.Ico (v - 1) (n + 1)).map Function.Embedding.inr
      have hdisj : Disjoint sL sR := Finset.disjoint_left.mpr fun _ hxL hxR ↦ by
        rcases Finset.mem_map.mp hxL with ⟨_, _, rfl⟩
        rcases Finset.mem_map.mp hxR with ⟨_, _, hc⟩; cases hc
      have hYv_sum : Y v = ∑ i ∈ sL ∪ sR, Uneg i := by
        ext ω
        simp only [Y, hEq, ↓reduceIte, Finset.sum_apply, Finset.sum_union hdisj, sL, sR,
          Finset.sum_map, Function.Embedding.inl_apply, Function.Embedding.inr_apply, Uneg]
        have hsumL : ∑ x ∈ Finset.Ico (v - 1) (n - 1), -A (x + 1) ω =
            -∑ k ∈ Finset.Ico v n, A k ω := by
          rw [Finset.sum_neg_distrib]; congr 1
          conv_rhs => rw [← Nat.sub_add_cancel hv1, ← Nat.sub_add_cancel hn]
          exact Finset.sum_Ico_add' (fun k ↦ A k ω) (v - 1) (n - 1) 1
        have hsumR : ∑ x ∈ Finset.Ico (v - 1) (n + 1), TS (x + 1) ω =
            ∑ l ∈ Finset.Icc v (n + 1), TS l ω := by
          rw [← Finset.Ico_add_one_right_eq_Icc]; conv_rhs => rw [← Nat.sub_add_cancel hv1]
          exact Finset.sum_Ico_add' (fun l ↦ TS l ω) (v - 1) (n + 1) 1
        rw [hsumL, hsumR]; ring
      rw [hYv_sum]
      refine ⟨hUneg_indep.integrable_exp_mul_sum hUneg_meas fun i _ ↦ hUneg_int i, ?_⟩
      rw [hUneg_indep.mgf_sum hUneg_meas, Finset.prod_union hdisj]
      have hprodL : ∏ i ∈ sL, mgf (Uneg i) P θ = M_An ^ (n - v) := by
        simp only [sL, Finset.prod_map, Function.Embedding.inl_apply, Uneg]
        rw [Finset.prod_congr rfl fun k _ ↦ show mgf (fun ω ↦ -A (k + 1) ω) P θ = M_An by
            change mgf (-(A (k + 1))) P θ = M_An
            rw [mgf_neg, mgf_congr_of_identDistrib _ _ (hA_ident (k + 1) (Nat.succ_pos k)) (-θ)],
          Finset.prod_const, Nat.card_Ico, show n - 1 - (v - 1) = n - v by omega]
      have hprodR : ∏ i ∈ sR, mgf (Uneg i) P θ = M_S ^ (n + 2 - v) := by
        simp only [sR, Finset.prod_map, Function.Embedding.inr_apply, Uneg]
        rw [Finset.prod_congr rfl fun k _ ↦
            mgf_congr_of_identDistrib _ _ (hS_ident (k + 1) (Nat.succ_pos k)) θ,
          Finset.prod_const, Nat.card_Ico, show n + 1 - (v - 1) = n + 2 - v by omega]
      rw [hprodL, hprodR, show M_A * M_S * (M_S * M_An) ^ (n + 1 - v) =
          (M_A * M_An) * (M_An ^ (n - v) * M_S ^ (n + 2 - v)) by
        rw [show n + 1 - v = (n - v) + 1 by omega, show n + 2 - v = (n - v + 1) + 1 by omega,
          mul_pow, pow_succ, pow_succ]; ring]
      exact le_mul_of_one_le_left
        (mul_nonneg (pow_nonneg hMAn_pos.le (n - v)) (pow_nonneg hMS_pos.le (n + 2 - v))) hCS
  have hpt_le : ∀ ω, Real.exp (θ * Δ ω) ≤ ∑ v ∈ Finset.Icc 1 (n + 1), Real.exp (θ * Y v ω) :=
    fun ω ↦ by
      rw [hΔ_eq ω]; obtain ⟨v, hv, hmax⟩ := Finset.exists_mem_eq_sup' hne (fun v ↦ Y v ω)
      rw [hmax]; exact Finset.single_le_sum (fun u _ ↦ (Real.exp_pos (θ * Y u ω)).le) hv
  have hint_sum : Integrable (fun ω ↦ ∑ v ∈ Finset.Icc 1 (n + 1), Real.exp (θ * Y v ω)) P :=
    integrable_finsetSum _ fun v hv ↦ (hY_int_mgf v hv).1
  have hint_Δ : Integrable (fun ω ↦ Real.exp (θ * Δ ω)) P := hint_sum.mono'
    ((measurable_const_mul θ).comp hΔ_meas).exp.aestronglyMeasurable
    (ae_of_all _ fun ω ↦ by rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact hpt_le ω)
  refine ⟨hint_Δ, ?_⟩
  have hmgf_le_sum : mgf Δ P θ ≤ ∑ v ∈ Finset.Icc 1 (n + 1), mgf (Y v) P θ := by
    change ∫ ω, Real.exp (θ * Δ ω) ∂P ≤ ∑ v ∈ Finset.Icc 1 (n + 1), ∫ ω, Real.exp (θ * Y v ω) ∂P
    rw [← integral_finsetSum _ fun v hv ↦ (hY_int_mgf v hv).1]
    exact integral_mono hint_Δ hint_sum hpt_le
  have hr_lt : M_S * M_An < 1 := by simpa [mul_comm] using hstab
  have hden_pos : 0 < 1 - M_S * M_An := sub_pos.mpr hr_lt
  have hsum_eq : ∑ v ∈ Finset.Icc 1 (n + 1), (M_S * M_An) ^ (n + 1 - v) =
      ∑ k ∈ Finset.range (n + 1), (M_S * M_An) ^ k :=
    Finset.sum_nbij' (fun v ↦ n + 1 - v) (fun k ↦ n + 1 - k)
      (fun v hv ↦ Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hv).1; omega))
      (fun k hk ↦ Finset.mem_Icc.mpr (by have := Finset.mem_range.mp hk; omega))
      (fun v hv ↦ by have := (Finset.mem_Icc.mp hv).2; omega)
      (fun k hk ↦ by have := Finset.mem_range.mp hk; omega) (fun _ _ ↦ rfl)
  have hsum_le : ∑ k ∈ Finset.range (n + 1), (M_S * M_An) ^ k ≤ (1 - M_S * M_An)⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hden_pos, geom_sum_mul_neg]
    exact sub_le_self 1 (pow_nonneg (mul_nonneg hMS_pos.le hMAn_pos.le) (n + 1))
  have hsum_geom : (∑ v ∈ Finset.Icc 1 (n + 1), M_A * M_S * (M_S * M_An) ^ (n + 1 - v)) ≤
      M_A / (M_S⁻¹ - M_An) := by
    rw [← Finset.mul_sum, hsum_eq]
    have hden2 : M_S⁻¹ - M_An ≠ 0 := fun h ↦ by
      have : M_S * M_An = 1 := by rw [← sub_eq_zero.mp h, mul_inv_cancel₀ hMS_pos.ne']
      linarith
    exact (mul_le_mul_of_nonneg_left hsum_le (mul_nonneg hMA_pos.le hMS_pos.le)).trans_eq (by
      rw [← div_eq_mul_inv]; field_simp [hMS_pos.ne', hden_pos.ne', hden2])
  exact hmgf_le_sum.trans ((Finset.sum_le_sum fun v hv ↦ (hY_int_mgf v hv).2).trans hsum_geom)

/-- Lemma 2 (Eq. (7), PAVP tail bound): for `1 ≤ n`, `0 < θ`, and any threshold `ζ : ℝ`,
`P {Δ(n) > ζ} ≤ exp (-θ * ζ) * mgf A₁ P θ / ((mgf S₁ P θ)⁻¹ - mgf A₁ P (-θ))`. -/
theorem pavp_mgf_upper_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {TA TS : ℕ → Ω → ℝ} {θ ζ : ℝ} {n : ℕ} (hn : 1 ≤ n) (hθ : 0 < θ)
    (hA_meas : ∀ k, 1 ≤ k → Measurable (fun ω ↦ TA (k + 1) ω - TA k ω))
    (hS_meas : ∀ k, 1 ≤ k → Measurable (TS k))
    (hA_nonneg : ∀ k, 1 ≤ k → ∀ ω, 0 ≤ TA (k + 1) ω - TA k ω)
    (hindep : iIndepFun (Sum.elim (fun k : ℕ ↦ fun ω ↦ TA (k + 2) ω - TA (k + 1) ω)
      (fun k : ℕ ↦ TS (k + 1))) P)
    (hA_ident : ∀ k, 1 ≤ k → IdentDistrib (fun ω ↦ TA (k + 1) ω - TA k ω)
      (fun ω ↦ TA 2 ω - TA 1 ω) P P)
    (hS_ident : ∀ k, 1 ≤ k → IdentDistrib (TS k) (TS 1) P P)
    (hA_int : Integrable (fun ω ↦ Real.exp (θ * (TA 2 ω - TA 1 ω))) P)
    (hS_int : Integrable (fun ω ↦ Real.exp (θ * TS 1 ω)) P)
    (hstab : mgf (fun ω ↦ TA 2 ω - TA 1 ω) P (-θ) * mgf (TS 1) P θ < 1) :
    P.real {ω | ζ <
      peakAoI (fun m ↦ TA m ω) (fcfsDeparture (fun m ↦ TA m ω) (fun m ↦ TS m ω)) n} ≤
      Real.exp (-θ * ζ) * mgf (fun ω ↦ TA 2 ω - TA 1 ω) P θ /
        ((mgf (TS 1) P θ)⁻¹ - mgf (fun ω ↦ TA 2 ω - TA 1 ω) P (-θ)) := by
  obtain ⟨hint_Δ, hmgf_Δ⟩ := paoi_mgf_bound hn hθ hA_meas hS_meas hA_nonneg hindep hA_ident
    hS_ident hA_int hS_int hstab
  calc P.real {ω | ζ <
      peakAoI (fun m ↦ TA m ω) (fcfsDeparture (fun m ↦ TA m ω) (fun m ↦ TS m ω)) n}
      ≤ P.real {ω | ζ ≤
        peakAoI (fun m ↦ TA m ω) (fcfsDeparture (fun m ↦ TA m ω) (fun m ↦ TS m ω)) n} :=
        measureReal_mono fun _ (h : ζ < _) ↦ h.le
    _ ≤ Real.exp (-θ * ζ) * mgf (fun ω ↦
        peakAoI (fun m ↦ TA m ω) (fcfsDeparture (fun m ↦ TA m ω) (fun m ↦ TS m ω)) n) P θ :=
        measure_ge_le_exp_mul_mgf ζ hθ.le hint_Δ
    _ ≤ Real.exp (-θ * ζ) * (mgf (fun ω ↦ TA 2 ω - TA 1 ω) P θ /
        ((mgf (TS 1) P θ)⁻¹ - mgf (fun ω ↦ TA 2 ω - TA 1 ω) P (-θ))) :=
        mul_le_mul_of_nonneg_left hmgf_Δ (Real.exp_pos _).le
    _ = _ := by rw [mul_div_assoc']

/-- Packet-`n`-indexed form of Lemma 2 matching the literal notation in Eq. (7) of the source. -/
theorem pavp_mgf_upper_bound_at {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {TA TS : ℕ → Ω → ℝ} {θ ζ : ℝ} {n : ℕ} (hn : 1 ≤ n) (hθ : 0 < θ)
    (hA_meas : ∀ k, 1 ≤ k → Measurable (fun ω ↦ TA (k + 1) ω - TA k ω))
    (hS_meas : ∀ k, 1 ≤ k → Measurable (TS k))
    (hA_nonneg : ∀ k, 1 ≤ k → ∀ ω, 0 ≤ TA (k + 1) ω - TA k ω)
    (hindep : iIndepFun (Sum.elim (fun k : ℕ ↦ fun ω ↦ TA (k + 2) ω - TA (k + 1) ω)
      (fun k : ℕ ↦ TS (k + 1))) P)
    (hA_ident : ∀ k, 1 ≤ k → IdentDistrib (fun ω ↦ TA (k + 1) ω - TA k ω)
      (fun ω ↦ TA 2 ω - TA 1 ω) P P)
    (hS_ident : ∀ k, 1 ≤ k → IdentDistrib (TS k) (TS 1) P P)
    (hA_int : Integrable (fun ω ↦ Real.exp (θ * (TA 2 ω - TA 1 ω))) P)
    (hS_int : Integrable (fun ω ↦ Real.exp (θ * TS 1 ω)) P)
    (hstab : mgf (fun ω ↦ TA (n + 1) ω - TA n ω) P (-θ) * mgf (TS n) P θ < 1) :
    P.real {ω | ζ <
      peakAoI (fun m ↦ TA m ω) (fcfsDeparture (fun m ↦ TA m ω) (fun m ↦ TS m ω)) n} ≤
      Real.exp (-θ * ζ) * mgf (fun ω ↦ TA (n + 1) ω - TA n ω) P θ /
        ((mgf (TS n) P θ)⁻¹ - mgf (fun ω ↦ TA (n + 1) ω - TA n ω) P (-θ)) := by
  rw [mgf_congr_of_identDistrib _ _ (hA_ident n hn) (-θ),
    mgf_congr_of_identDistrib _ _ (hS_ident n hn) θ] at hstab ⊢
  rw [mgf_congr_of_identDistrib _ _ (hA_ident n hn) θ]
  exact pavp_mgf_upper_bound hn hθ hA_meas hS_meas hA_nonneg hindep hA_ident hS_ident
    hA_int hS_int hstab

end

end Papers.arxiv_2604_06657
