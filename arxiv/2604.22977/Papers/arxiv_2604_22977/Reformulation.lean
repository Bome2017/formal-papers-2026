module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahdi Dolatkhah, Hossein Hashemi Doulabi,
   Walter Rei, Michel Gendreau, "A Reinforcement-learning-based Column Generation Algorithm for
   Integrated Operating Room Planning and Scheduling", arXiv:2604.22977 (v1),
   https://arxiv.org/abs/2604.22977. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_22977.Formulations
public import PaperLib.Combinatorics.SimpleGraph.IntervalGraph.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Order.Filter.Extr

import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Equivalence of MIORPS and PMIORPS via Interval Graph Coloring

Establishes full equivalence between the four-index MILP (`MIORPSSchedule`) and three-index
reduced MILP (`PMIORPSSchedule`) formulations of IORPS: the interval-graph backward lift via
Helly's property and interval-graph perfection, equivalence of feasibility, objective sets,
optimal values, and optimal solutions, duration-positivity sharpness, and a certified optimal
multi-room hospital witness.

## Main declarations

- `Papers.arxiv_2604_22977.scheduledOnDay`, `Papers.arxiv_2604_22977.startSlotOf`,
  `Papers.arxiv_2604_22977.dailyConflictGraph`,
  `Papers.arxiv_2604_22977.PMIORPSSchedule.toMIORPSSchedule`
- `Papers.arxiv_2604_22977.exists_miorps_iff_exists_pmiorps`,
  `Papers.arxiv_2604_22977.miorpsObjectiveSet_eq_pmiorpsObjectiveSet`,
  `Papers.arxiv_2604_22977.sInf_pmiorpsObjective_eq_sInf_miorpsObjective`,
  `Papers.arxiv_2604_22977.exists_isMinOn_pmiorps_iff_exists_isMinOn_miorps`
- `Papers.arxiv_2604_22977.exists_zero_duration_pmiorps_not_miorps`,
  `Papers.arxiv_2604_22977.twoRoomHospitalProblem`,
  `Papers.arxiv_2604_22977.twoRoomHospitalProblem_startSlots_eq`,
  `Papers.arxiv_2604_22977.exists_twoRoomHospitalProblem_overtime_schedule`,
  `Papers.arxiv_2604_22977.isMinOn_twoRoomPMIORPSWitness`,
  `Papers.arxiv_2604_22977.isMinOn_twoRoomMIORPSWitness`

## Source correspondence
- `main.tex` (`arXiv:2604.22977v1`): Section 5
  (`\label{Proposed_Model}`, Theorem `\ref{Tr_1}`).

## Formalization Notes
None.
-/
@[expose] public section
namespace Papers.arxiv_2604_22977
open Optimization (IsBinary)
open PaperLib.Combinatorics.IntervalGraph

section BackwardLift

variable {ι σ δ ρ : Type*} [DecidableEq ι] [LinearOrder δ]

/-- Set of surgeries scheduled on day `d` in a three-index schedule `s`. -/
noncomputable def scheduledOnDay {P : IORPSProblem ι σ δ ρ} (s : PMIORPSSchedule P) (d : δ) :
    Finset ι := @Finset.filter ι
  (fun i ↦ d ≤ P.dueDate i ∧ ∃ t ∈ P.startSlots i, s.x i d t = 1)
  (Classical.decPred _) P.allSurgeries

lemma scheduledOnDay_def {P : IORPSProblem ι σ δ ρ} (s : PMIORPSSchedule P) (d : δ) :
    scheduledOnDay s d = @Finset.filter ι (fun i ↦ d ≤ P.dueDate i ∧
      ∃ t ∈ P.startSlots i, s.x i d t = 1) (Classical.decPred _) P.allSurgeries := rfl

@[simp, grind =] lemma mem_scheduledOnDay {P : IORPSProblem ι σ δ ρ} {s : PMIORPSSchedule P}
    {d : δ} {i : ι} : i ∈ scheduledOnDay s d ↔
      i ∈ P.allSurgeries ∧ d ≤ P.dueDate i ∧ ∃ t ∈ P.startSlots i, s.x i d t = 1 := by
  classical simp [scheduledOnDay]

private lemma sum_startSlots_le_one {P : IORPSProblem ι σ δ ρ} (s : PMIORPSSchedule P) {i : ι}
    (hi : i ∈ P.allSurgeries) :
    (∑ d ∈ P.days with d ≤ P.dueDate i, ∑ t ∈ P.startSlots i, s.x i d t) ≤ 1 :=
  (P.mem_allSurgeries.mp hi).elim (fun h ↦ (s.feasible.toInt.mandatoryAssign i h).le)
    fun h ↦ by linarith [s.feasible.toInt.electiveAssign i h, (s.feasible.toInt.binZ i h).nonneg]

private lemma eq_of_sum_le_one_of_eq_one {α : Type*} (A : Finset α) {f : α → ℝ}
    (hnonneg : ∀ a ∈ A, 0 ≤ f a) (hle : ∑ a ∈ A, f a ≤ 1) {a₁ a₂ : α} (ha₁ : a₁ ∈ A)
    (ha₂ : a₂ ∈ A) (h1 : f a₁ = 1) (h2 : f a₂ = 1) : a₁ = a₂ := by
  classical
  by_contra hne
  have hsub : ({a₁, a₂} : Finset α) ⊆ A := fun a ha ↦
    (Finset.mem_insert.mp ha).elim (· ▸ ha₁) (fun h ↦ (Finset.mem_singleton.mp h) ▸ ha₂)
  have hsum : ∑ a ∈ ({a₁, a₂} : Finset α), f a = 2 := by rw [Finset.sum_pair hne, h1, h2]; norm_num
  linarith [Finset.sum_le_sum_of_subset_of_nonneg hsub fun a ha _ ↦ hnonneg a ha]

/-- Assigned start time slot of surgery `i` on day `d` in schedule `s`. -/
noncomputable def startSlotOf {P : IORPSProblem ι σ δ ρ} (s : PMIORPSSchedule P) (d : δ) (i : ι) :
    ℕ := @dite ℕ (∃ t ∈ P.startSlots i, s.x i d t = 1)
  (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ 0)

lemma startSlotOf_def {P : IORPSProblem ι σ δ ρ} (s : PMIORPSSchedule P) (d : δ) (i : ι) :
    startSlotOf s d i = @dite ℕ (∃ t ∈ P.startSlots i, s.x i d t = 1)
      (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ 0) := rfl

private lemma startSlotOf_spec {P : IORPSProblem ι σ δ ρ} {s : PMIORPSSchedule P} {d : δ} {i : ι}
    (hi : i ∈ scheduledOnDay s d) :
    startSlotOf s d i ∈ P.startSlots i ∧ s.x i d (startSlotOf s d i) = 1 := by
  obtain ⟨_, _, hex⟩ := mem_scheduledOnDay.mp hi; dsimp [startSlotOf]
  cases Classical.propDecidable (∃ t ∈ P.startSlots i, s.x i d t = 1) with
  | isTrue h => exact h.choose_spec
  | isFalse h => exact (h hex).elim

/-- The assigned start slot of a surgery scheduled on day `d` lies in `P.startSlots i`. -/
lemma startSlotOf_mem_startSlots {P : IORPSProblem ι σ δ ρ} {s : PMIORPSSchedule P} {d : δ} {i : ι}
    (hi : i ∈ scheduledOnDay s d) : startSlotOf s d i ∈ P.startSlots i := (startSlotOf_spec hi).1

/-- Indicator `s.x i d (startSlotOf s d i)` equals `1` for every surgery scheduled on day `d`. -/
lemma startSlotOf_eq_one {P : IORPSProblem ι σ δ ρ} {s : PMIORPSSchedule P} {d : δ} {i : ι}
    (hi : i ∈ scheduledOnDay s d) : s.x i d (startSlotOf s d i) = 1 := (startSlotOf_spec hi).2

/-- Every surgery scheduled on day `d` starts at a strictly positive 1-based time slot. -/
lemma startSlotOf_pos {P : IORPSProblem ι σ δ ρ} {s : PMIORPSSchedule P} {d : δ} {i : ι}
    (hi : i ∈ scheduledOnDay s d) : 0 < startSlotOf s d i := P.allSlots_pos _
  (P.startSlots_subset i (mem_scheduledOnDay.mp hi).1 (startSlotOf_mem_startSlots hi))

/-- Uniqueness of the start time slot for a scheduled surgery on day `d`. -/
theorem eq_startSlotOf {P : IORPSProblem ι σ δ ρ} {s : PMIORPSSchedule P} {d : δ} (hd : d ∈ P.days)
    {i : ι} (hi : i ∈ scheduledOnDay s d) {t : ℕ} (ht : t ∈ P.startSlots i)
    (hxt : s.x i d t = 1) : t = startSlotOf s d i := by
  obtain ⟨hi_all, hdd, _⟩ := mem_scheduledOnDay.mp hi
  exact eq_of_sum_le_one_of_eq_one (P.startSlots i)
    (fun t' ht' ↦ (s.feasible.toInt.binX i hi_all d hd hdd t' ht').nonneg)
    ((Finset.single_le_sum (fun d' hd' ↦ Finset.sum_nonneg fun t' ht' ↦
      (s.feasible.toInt.binX i hi_all d' (Finset.mem_filter.mp hd').1
        (Finset.mem_filter.mp hd').2 t' ht').nonneg)
      (Finset.mem_filter.mpr ⟨hd, hdd⟩)).trans (sum_startSlots_le_one s hi_all))
    ht (startSlotOf_mem_startSlots hi) hxt (startSlotOf_eq_one hi)

/-- Every surgery in `scheduledOnDay s d` has a unique feasible start slot with `s.x i d t = 1`. -/
theorem existsUnique_startSlot {P : IORPSProblem ι σ δ ρ} {s : PMIORPSSchedule P} {d : δ}
    (hd : d ∈ P.days) {i : ι} (hi : i ∈ scheduledOnDay s d) :
    ∃! t : ℕ, t ∈ P.startSlots i ∧ s.x i d t = 1 :=
  ⟨startSlotOf s d i, ⟨startSlotOf_mem_startSlots hi, startSlotOf_eq_one hi⟩,
    fun _ ⟨ht, hxt⟩ ↦ eq_startSlotOf hd hi ht hxt⟩

/-- If surgery `i` is not in `scheduledOnDay s d`, all start indicators `s.x i d t` vanish. -/
lemma x_eq_zero_of_notMem_scheduledOnDay {P : IORPSProblem ι σ δ ρ} {s : PMIORPSSchedule P} {d : δ}
    (hd : d ∈ P.days) {i : ι} (hi : i ∈ P.allSurgeries) (hdd : d ≤ P.dueDate i)
    (hnot : i ∉ scheduledOnDay s d) {t : ℕ} (ht : t ∈ P.startSlots i) : s.x i d t = 0 :=
  (s.feasible.toInt.binX i hi d hd hdd t ht).resolve_right
    fun h1 ↦ hnot (mem_scheduledOnDay.mpr ⟨hi, hdd, t, ht, h1⟩)

private lemma nat_le_sub_one_iff_cast_le {a b c : ℕ} (hc : 0 < c) :
    a ≤ b + c - 1 ↔ (a : ℝ) ≤ (b : ℝ) + (c : ℝ) - 1 := by
  rw [show ((a : ℝ) ≤ (b : ℝ) + (c : ℝ) - 1 ↔ (a : ℝ) + 1 ≤ (b : ℝ) + (c : ℝ)) from
    ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩,
    (by exact_mod_cast Iff.rfl : (a : ℝ) + 1 ≤ (b : ℝ) + (c : ℝ) ↔ a + 1 ≤ b + c)]; omega

/-- Daily interval conflict graph on surgeries scheduled on day `d`. -/
noncomputable def dailyConflictGraph {P : IORPSProblem ι σ δ ρ} (s : PMIORPSSchedule P) (d : δ) :
    SimpleGraph { i : ι // i ∈ scheduledOnDay s d } := closedIntervalGraph
  (fun i ↦ (startSlotOf s d i.1 : ℝ)) (fun i ↦ (startSlotOf s d i.1 + P.duration i.1 - 1 : ℝ))

lemma dailyConflictGraph_def {P : IORPSProblem ι σ δ ρ} (s : PMIORPSSchedule P) (d : δ) :
    dailyConflictGraph s d = closedIntervalGraph
      (fun i : { i : ι // i ∈ scheduledOnDay s d } ↦ (startSlotOf s d i.1 : ℝ))
      (fun i : { i : ι // i ∈ scheduledOnDay s d } ↦
        (startSlotOf s d i.1 + P.duration i.1 - 1 : ℝ)) := rfl

lemma isClosedIntervalRepr_dailyConflictGraph {P : IORPSProblem ι σ δ ρ} (s : PMIORPSSchedule P)
    (d : δ) : IsClosedIntervalRepr (dailyConflictGraph s d) (fun i ↦ (startSlotOf s d i.1 : ℝ))
      (fun i ↦ (startSlotOf s d i.1 + P.duration i.1 - 1 : ℝ)) :=
  isClosedIntervalRepr_closedIntervalGraph fun i ↦
    (nat_le_sub_one_iff_cast_le (P.duration_pos i.1 (mem_scheduledOnDay.mp i.2).1)).mp
      (Nat.le_sub_one_of_lt (Nat.add_lt_add_left
        (P.duration_pos i.1 (mem_scheduledOnDay.mp i.2).1) _))

/-- The daily surgery conflict graph `dailyConflictGraph s d` is an interval graph. -/
theorem isIntervalGraph_dailyConflictGraph {P : IORPSProblem ι σ δ ρ} (s : PMIORPSSchedule P)
    (d : δ) : IsIntervalGraph (dailyConflictGraph s d) :=
  (isClosedIntervalRepr_dailyConflictGraph s d).isIntervalGraph

/-- By Helly's theorem on `dailyConflictGraph s d` and daily OR capacity, every clique of
`dailyConflictGraph s d` has size at most `(s.y d).toNat`. -/
theorem card_le_of_isClique_dailyConflictGraph {P : IORPSProblem ι σ δ ρ} (s : PMIORPSSchedule P)
    {d : δ} (hd : d ∈ P.days) (C : Finset { i : ι // i ∈ scheduledOnDay s d })
    (hC : (dailyConflictGraph s d).IsClique (C : Set { i : ι // i ∈ scheduledOnDay s d })) :
    C.card ≤ (s.y d).toNat := by
  by_cases hne : C.Nonempty
  · obtain ⟨tau, htau⟩ := (isClosedIntervalRepr_dailyConflictGraph
      s d).isIntervalRepr.biInter_nonempty_of_isClique hne hC
    obtain ⟨v₀, hv₀C, hv₀max⟩ := C.exists_max_image (fun v ↦ startSlotOf s d v.1) hne
    have hsum_v : ∀ v ∈ C, (1 : ℝ) ≤ ∑ t' ∈ P.startSlots v.1 with
        IsActiveSlot (P.duration v.1) (startSlotOf s d v₀.1) t', s.x v.1 d t' := fun v hvC ↦ by
      have hv := mem_scheduledOnDay.mp v.2; rw [← startSlotOf_eq_one v.2]
      exact Finset.single_le_sum (fun t' ht' ↦ (s.feasible.toInt.binX v.1 hv.1 d hd hv.2.1 t'
        (Finset.mem_filter.mp ht').1).nonneg) (Finset.mem_filter.mpr
        ⟨startSlotOf_mem_startSlots v.2, (isActiveSlot_iff_mem_Icc (startSlotOf_pos v.2)
          (P.duration_pos v.1 hv.1)).mpr ⟨hv₀max v hvC, (nat_le_sub_one_iff_cast_le
            (P.duration_pos v.1 hv.1)).mpr ((Set.mem_iInter₂.mp htau v₀ hv₀C).1.trans
            (Set.mem_iInter₂.mp htau v hvC).2)⟩⟩)
    have hcard_le : (C.card : ℝ) ≤ ∑ i ∈ C.image Subtype.val, ∑ t' ∈ P.startSlots i with
        IsActiveSlot (P.duration i) (startSlotOf s d v₀.1) t', s.x i d t' := by
      rw [Finset.sum_image (fun a _ b _ hab ↦ Subtype.ext hab)]
      simpa using Finset.sum_le_sum hsum_v
    have h1 := hcard_le.trans ((Finset.sum_le_sum_of_subset_of_nonneg (fun i hi ↦ by
        rcases Finset.mem_image.mp hi with ⟨v, _, rfl⟩
        exact Finset.mem_filter.mpr
          ⟨(mem_scheduledOnDay.mp v.2).1, (mem_scheduledOnDay.mp v.2).2.1⟩)
      (fun i hi _ ↦ Finset.sum_nonneg fun t' ht' ↦ (s.feasible.toInt.binX i
        (Finset.mem_filter.mp hi).1 d hd (Finset.mem_filter.mp hi).2 t'
        (Finset.mem_filter.mp ht').1).nonneg)).trans (s.feasible.toInt.orCapacity d hd
      (startSlotOf s d v₀.1) (P.startSlots_subset v₀.1 (mem_scheduledOnDay.mp v₀.2).1
        (startSlotOf_mem_startSlots v₀.2))))
    exact Nat.cast_le.mp ((by exact_mod_cast (Int.toNat_of_nonneg
      (s.feasible.nonnegY d hd)).symm : (s.y d : ℝ) = ((s.y d).toNat : ℝ)) ▸ h1)
  · simp [Finset.not_nonempty_iff_eq_empty.mp hne]

lemma cliqueNum_dailyConflictGraph_le {P : IORPSProblem ι σ δ ρ} (s : PMIORPSSchedule P)
    {d : δ} (hd : d ∈ P.days) : (dailyConflictGraph s d).cliqueNum ≤ (s.y d).toNat := by
  obtain ⟨C, hC⟩ := (dailyConflictGraph s d).exists_isNClique_cliqueNum
  exact hC.card_eq ▸ card_le_of_isClique_dailyConflictGraph s hd C hC.isClique

/-- By interval-graph perfection, `dailyConflictGraph s d` admits a proper `(s.y d).toNat`-coloring
on every planning day `d ∈ P.days`. -/
theorem colorable_dailyConflictGraph {P : IORPSProblem ι σ δ ρ} (s : PMIORPSSchedule P)
    {d : δ} (hd : d ∈ P.days) : (dailyConflictGraph s d).Colorable (s.y d).toNat := by
  rw [← SimpleGraph.chromaticNumber_le_iff_colorable,
    (isIntervalGraph_dailyConflictGraph s d).chromaticNumber_eq_cliqueNum]
  exact Nat.cast_le.mpr (cliqueNum_dailyConflictGraph_le s hd)

/-- Chosen proper vertex coloring of `dailyConflictGraph s d` with `(s.y d).toNat` colors. -/
noncomputable def dailyRoomColoring {P : IORPSProblem ι σ δ ρ} (s : PMIORPSSchedule P) {d : δ}
    (hd : d ∈ P.days) : (dailyConflictGraph s d).Coloring (Fin (s.y d).toNat) :=
  (colorable_dailyConflictGraph s hd).some

/-- Embedding of `(s.y d).toNat` color classes into `K_d`. -/
noncomputable def dailyRoomEmbed {P : IORPSProblem ι σ δ ρ} (s : PMIORPSSchedule P) {d : δ}
    (hd : d ∈ P.days) : Fin (s.y d).toNat ↪ P.availRooms d :=
  (Fin.castLEEmb (Int.toNat_le.mpr (s.feasible.toInt.orMaxBound d hd))).trans
    (P.availRooms d).equivFin.symm.toEmbedding

/-- Operating room in `P.availRooms d` assigned to `i ∈ scheduledOnDay s d` via coloring. -/
noncomputable def assignedRoom {P : IORPSProblem ι σ δ ρ} (s : PMIORPSSchedule P) {d : δ}
    (hd : d ∈ P.days) {i : ι} (hi : i ∈ scheduledOnDay s d) : ρ :=
  (dailyRoomEmbed s hd (dailyRoomColoring s hd ⟨i, hi⟩)).1

private lemma assignedRoom_mem {P : IORPSProblem ι σ δ ρ} (s : PMIORPSSchedule P) {d : δ}
    (hd : d ∈ P.days) {i : ι} (hi : i ∈ scheduledOnDay s d) :
    assignedRoom s hd hi ∈ P.availRooms d :=
  (dailyRoomEmbed s hd (dailyRoomColoring s hd ⟨i, hi⟩)).2

private lemma assignedRoom_ne_of_active {P : IORPSProblem ι σ δ ρ} (s : PMIORPSSchedule P) {d : δ}
    (hd : d ∈ P.days) {i₁ i₂ : ι} (hi₁ : i₁ ∈ scheduledOnDay s d) (hi₂ : i₂ ∈ scheduledOnDay s d)
    (hne : i₁ ≠ i₂) (t : ℕ) (hact₁ : IsActiveSlot (P.duration i₁) t (startSlotOf s d i₁))
    (hact₂ : IsActiveSlot (P.duration i₂) t (startSlotOf s d i₂)) :
    assignedRoom s hd hi₁ ≠ assignedRoom s hd hi₂ := fun heq ↦ by
  obtain ⟨h1a, h1b⟩ := (isActiveSlot_iff_mem_Icc (startSlotOf_pos hi₁)
    (P.duration_pos i₁ (mem_scheduledOnDay.mp hi₁).1)).mp hact₁
  obtain ⟨h2a, h2b⟩ := (isActiveSlot_iff_mem_Icc (startSlotOf_pos hi₂)
    (P.duration_pos i₂ (mem_scheduledOnDay.mp hi₂).1)).mp hact₂
  exact (dailyRoomColoring s hd).valid (by
    rw [dailyConflictGraph_def, closedIntervalGraph_adj]
    exact ⟨fun hsub ↦ hne (congrArg Subtype.val hsub), (t : ℝ), ⟨Nat.cast_le.mpr h1a,
      (nat_le_sub_one_iff_cast_le (P.duration_pos i₁ (mem_scheduledOnDay.mp hi₁).1)).mp h1b⟩,
      ⟨Nat.cast_le.mpr h2a, (nat_le_sub_one_iff_cast_le
        (P.duration_pos i₂ (mem_scheduledOnDay.mp hi₂).1)).mp h2b⟩⟩)
    ((dailyRoomEmbed s hd).injective (Subtype.ext heq))

/-- Four-index start indicator `x_{idkt}` lifted from `s` via `assignedRoom`. -/
noncomputable def liftX {P : IORPSProblem ι σ δ ρ} (s : PMIORPSSchedule P) (i : ι) (d : δ)
    (k : ρ) (t : ℕ) : ℝ := @dite ℝ (d ∈ P.days ∧ i ∈ scheduledOnDay s d)
  (Classical.propDecidable _) (fun h ↦ @ite ℝ (k = assignedRoom s h.1 h.2)
    (Classical.propDecidable _) (s.x i d t) 0) (fun _ ↦ 0)

/-- Daily room-opening indicator `y_{dk}` lifted from `s` via `dailyRoomEmbed`. -/
noncomputable def liftY {P : IORPSProblem ι σ δ ρ} (s : PMIORPSSchedule P) (d : δ) (k : ρ) : ℝ :=
  @dite ℝ (d ∈ P.days) (Classical.propDecidable _) (fun hd ↦ @ite ℝ (k ∈ @Finset.image _ ρ
    (Classical.decEq _) (fun q : Fin (s.y d).toNat ↦ (dailyRoomEmbed s hd q).1) Finset.univ)
    (Classical.propDecidable _) 1 0) (fun _ ↦ 0)

private lemma sum_availRooms_liftX {P : IORPSProblem ι σ δ ρ} (s : PMIORPSSchedule P) {i : ι}
    (hi : i ∈ P.allSurgeries) {d : δ} (hd : d ∈ P.days) (hdd : d ≤ P.dueDate i) {t : ℕ}
    (ht : t ∈ P.startSlots i) : (∑ k ∈ P.availRooms d, liftX s i d k t) = s.x i d t := by
  classical
  dsimp [liftX]
  by_cases hsch : i ∈ scheduledOnDay s d
  · simp only [hd, hsch, and_self, ↓reduceDIte]
    rw [Finset.sum_ite_eq' (P.availRooms d) (assignedRoom s hd hsch)]
    simp [assignedRoom_mem s hd hsch]
  · simp only [hd, hsch, and_false, ↓reduceDIte, Finset.sum_const_zero]
    exact (x_eq_zero_of_notMem_scheduledOnDay hd hi hdd hsch ht).symm

private lemma liftX_roomCapacity {P : IORPSProblem ι σ δ ρ} (s : PMIORPSSchedule P) {d : δ}
    (hd : d ∈ P.days) (k : ρ) (t : ℕ) : (∑ i ∈ P.allSurgeries with d ≤ P.dueDate i,
      ∑ t' ∈ P.startSlots i with IsActiveSlot (P.duration i) t t', liftX s i d k t') ≤ 1 := by
  classical
  have huniq : ∀ i₁ ∈ P.allSurgeries.filter (fun i ↦ d ≤ P.dueDate i),
      ∀ t₁' ∈ (P.startSlots i₁).filter (IsActiveSlot (P.duration i₁) t),
      ∀ i₂ ∈ P.allSurgeries.filter (fun i ↦ d ≤ P.dueDate i),
      ∀ t₂' ∈ (P.startSlots i₂).filter (IsActiveSlot (P.duration i₂) t),
      liftX s i₁ d k t₁' ≠ 0 → liftX s i₂ d k t₂' ≠ 0 → i₁ = i₂ ∧ t₁' = t₂' := by
    intro i₁ hi₁ t₁' ht₁' i₂ hi₂ t₂' ht₂' hne₁ hne₂
    rw [Finset.mem_filter] at hi₁ ht₁' hi₂ ht₂'; dsimp [liftX] at hne₁ hne₂
    split_ifs at hne₁ with hsch₁ hk₁ <;> try exact (hne₁ rfl).elim
    split_ifs at hne₂ with hsch₂ hk₂ <;> try exact (hne₂ rfl).elim
    have ht₁ := eq_startSlotOf hd hsch₁.2 ht₁'.1
      ((s.feasible.toInt.binX i₁ hi₁.1 d hd hi₁.2 t₁' ht₁'.1).resolve_left hne₁)
    have ht₂ := eq_startSlotOf hd hsch₂.2 ht₂'.1
      ((s.feasible.toInt.binX i₂ hi₂.1 d hd hi₂.2 t₂' ht₂'.1).resolve_left hne₂)
    have hi_eq : i₁ = i₂ := by_contra fun hnei ↦ assignedRoom_ne_of_active s hd hsch₁.2 hsch₂.2
      hnei t (ht₁ ▸ ht₁'.2) (ht₂ ▸ ht₂'.2) (hk₁.symm.trans hk₂)
    subst hi_eq; exact ⟨rfl, ht₁.trans ht₂.symm⟩
  by_cases hex : ∃ i₀ ∈ P.allSurgeries.filter (fun i ↦ d ≤ P.dueDate i),
      ∃ t₀' ∈ (P.startSlots i₀).filter (IsActiveSlot (P.duration i₀) t), liftX s i₀ d k t₀' ≠ 0
  · obtain ⟨i₀, hi₀, t₀', ht₀', hne₀⟩ := hex
    rw [Finset.sum_eq_single i₀ (fun i hi hnei ↦ Finset.sum_eq_zero fun t' ht' ↦ by_contra
        fun hne ↦ hnei (huniq i hi t' ht' i₀ hi₀ t₀' ht₀' hne hne₀).1) (fun h ↦ (h hi₀).elim),
      Finset.sum_eq_single t₀' (fun t' ht' hnet ↦ by_contra fun hne ↦ hnet
        (huniq i₀ hi₀ t' ht' i₀ hi₀ t₀' ht₀' hne hne₀).2) (fun h ↦ (h ht₀').elim)]
    rw [Finset.mem_filter] at hi₀ ht₀'; dsimp [liftX]
    split_ifs <;> [exact (s.feasible.toInt.binX i₀ hi₀.1 d hd hi₀.2 t₀' ht₀'.1).le_one;
      exact zero_le_one; exact zero_le_one]
  · push Not at hex
    exact (Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun t' ht' ↦
      hex i hi t' ht').trans_le zero_le_one

/-- Constructive backward lift from a feasible `PMIORPSSchedule` to `MIORPSSchedule`. -/
noncomputable def PMIORPSSchedule.toMIORPSSchedule {P : IORPSProblem ι σ δ ρ}
    (s : PMIORPSSchedule P) : MIORPSSchedule P where
  x := liftX s
  y := liftY s
  z := s.z
  feasible := by
    classical
    refine ⟨?_, ?_, s.feasible.toInt.binZ, ?_, ?_, fun d hd k _ t _ ↦ liftX_roomCapacity s hd k t,
      ?_, ?_, ?_⟩
    · intro i hi d hd hdd k _ t ht; dsimp [liftX]
      split_ifs <;>
        [exact s.feasible.toInt.binX i hi d hd hdd t ht; exact Or.inl rfl; exact Or.inl rfl]
    · intro d hd k _; dsimp [liftY]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]
    · intro i hi
      exact (Finset.sum_congr rfl fun d hd' ↦ Finset.sum_comm.trans (Finset.sum_congr rfl fun _ ht ↦
        sum_availRooms_liftX s (P.mem_allSurgeries.mpr (.inl hi)) (Finset.mem_filter.mp hd').1
          (Finset.mem_filter.mp hd').2 ht)).trans (s.feasible.toInt.mandatoryAssign i hi)
    · intro i hi
      exact (congrArg (· + s.z i) (Finset.sum_congr rfl fun d hd' ↦ Finset.sum_comm.trans
        (Finset.sum_congr rfl fun _ ht ↦ sum_availRooms_liftX s (P.mem_allSurgeries.mpr (.inr hi))
          (Finset.mem_filter.mp hd').1 (Finset.mem_filter.mp hd').2 ht))).trans
        (s.feasible.toInt.electiveAssign i hi)
    · intro l hl d hd t ht
      exact (Finset.sum_congr rfl fun i hi' ↦ Finset.sum_comm.trans (Finset.sum_congr rfl
        fun t' ht' ↦ sum_availRooms_liftX s (P.surgeonSurgeries_subset l hl
          (Finset.mem_filter.mp hi').1) hd (Finset.mem_filter.mp hi').2
          (Finset.mem_filter.mp ht').1)).trans_le (s.feasible.toInt.surgeonNoOverlap l hl d hd t ht)
    · intro l hl d hd
      exact (Finset.sum_congr rfl fun i hi' ↦ Finset.sum_comm.trans (Finset.sum_congr rfl fun t ht ↦
        by rw [← Finset.mul_sum, sum_availRooms_liftX s (P.surgeonSurgeries_subset l hl
          (Finset.mem_filter.mp hi').1) hd (Finset.mem_filter.mp hi').2 ht])).trans_le
        (s.feasible.toInt.surgeonAvailBound l hl d hd)
    · intro i hi d hd hdd k _ t ht; dsimp [liftX, liftY]
      split_ifs with hsch hkr hmem <;> try norm_num
      · exact (s.feasible.toInt.binX i hi d hd hdd t ht).le_one
      · exact (hmem (Finset.mem_image.mpr
          ⟨dailyRoomColoring s hd ⟨i, hsch.2⟩, Finset.mem_univ _, hkr.symm⟩)).elim

/-- Summing lifted room-opening indicators `y_{dk}` over `k ∈ P.availRooms d` recovers `s.y d`. -/
lemma sum_availRooms_toMIORPSSchedule_y {P : IORPSProblem ι σ δ ρ} (s : PMIORPSSchedule P)
    {d : δ} (hd : d ∈ P.days) : (∑ k ∈ P.availRooms d, s.toMIORPSSchedule.y d k) = (s.y d : ℝ) := by
  classical
  let img : Finset ρ := @Finset.image _ ρ (Classical.decEq _)
    (fun q : Fin (s.y d).toNat ↦ (dailyRoomEmbed s hd q).1) Finset.univ
  have himg_sub : img ⊆ P.availRooms d := fun k hk ↦ by
    rcases Finset.mem_image.mp hk with ⟨q, _, rfl⟩; exact (dailyRoomEmbed s hd q).2
  have hrewrite : ∀ k ∈ P.availRooms d,
      s.toMIORPSSchedule.y d k = if k ∈ img then (1 : ℝ) else 0 := fun k _ ↦ by
    dsimp [PMIORPSSchedule.toMIORPSSchedule, liftY, img]; split_ifs <;> rfl
  rw [Finset.sum_congr rfl hrewrite, Finset.sum_boole, Finset.filter_mem_eq_inter,
    Finset.inter_eq_right.mpr himg_sub, Finset.card_image_of_injective _ (fun q₁ q₂ hq ↦
      (dailyRoomEmbed s hd).injective (Subtype.ext hq)), Finset.card_fin]
  exact_mod_cast Int.toNat_of_nonneg (s.feasible.nonnegY d hd)

/-- Summing lifted surgery start indicators `x_{idkt}` over `P.availRooms d` gives `s.x i d t`. -/
lemma sum_availRooms_toMIORPSSchedule_x {P : IORPSProblem ι σ δ ρ} (s : PMIORPSSchedule P) {i : ι}
    (hi : i ∈ P.allSurgeries) {d : δ} (hd : d ∈ P.days) (hdd : d ≤ P.dueDate i) {t : ℕ}
    (ht : t ∈ P.startSlots i) : (∑ k ∈ P.availRooms d, s.toMIORPSSchedule.x i d k t) = s.x i d t :=
  sum_availRooms_liftX s hi hd hdd ht

/-- The backward lift `PMIORPSSchedule.toMIORPSSchedule` preserves the exact objective value. -/
@[simp] theorem miorpsObjective_toMIORPSSchedule {P : IORPSProblem ι σ δ ρ}
    (s : PMIORPSSchedule P) : s.toMIORPSSchedule.objective = s.objective := by
  rw [MIORPSSchedule.objective_def, PMIORPSSchedule.objective_def,
    miorpsObjective_def, pmiorpsObjective_def]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun d hd ↦ ?_))
    (Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun d hd' ↦ ?_)
  · rw [← Finset.mul_sum, sum_availRooms_toMIORPSSchedule_y s hd]
  · rw [Finset.mem_filter] at hd'; exact Finset.sum_comm.trans (Finset.sum_congr rfl fun t ht ↦ by
      rw [← Finset.mul_sum, sum_availRooms_toMIORPSSchedule_x s hi hd'.1 hd'.2 ht])

end BackwardLift

section ReformulationEquivalence
variable {ι σ δ ρ : Type*} [DecidableEq ι] [LinearOrder δ]

/-- Existence of a feasible 4-index MIORPS schedule is equivalent to PMIORPS feasibility. -/
theorem exists_miorps_iff_exists_pmiorps (P : IORPSProblem ι σ δ ρ) :
    Nonempty (MIORPSSchedule P) ↔ Nonempty (PMIORPSSchedule P) :=
  ⟨fun ⟨s⟩ ↦ ⟨s.toPMIORPSSchedule⟩, fun ⟨s⟩ ↦ ⟨s.toMIORPSSchedule⟩⟩

/-- The set of achievable objective values of MIORPS coincides with that of PMIORPS. -/
theorem miorpsObjectiveSet_eq_pmiorpsObjectiveSet (P : IORPSProblem ι σ δ ρ) :
    { v : ℝ | ∃ s : MIORPSSchedule P, s.objective = v } =
      { v : ℝ | ∃ s : PMIORPSSchedule P, s.objective = v } := by
  ext v; exact ⟨fun ⟨s, hs⟩ ↦ ⟨s.toPMIORPSSchedule, by simp [hs]⟩,
    fun ⟨s, hs⟩ ↦ ⟨s.toMIORPSSchedule, by simp [hs]⟩⟩

/-- The infima of objective values over feasible PMIORPS and MIORPS schedules are equal. -/
theorem sInf_pmiorpsObjective_eq_sInf_miorpsObjective (P : IORPSProblem ι σ δ ρ) :
    sInf { v : ℝ | ∃ s : PMIORPSSchedule P, s.objective = v } =
      sInf { v : ℝ | ∃ s : MIORPSSchedule P, s.objective = v } := by
  rw [miorpsObjectiveSet_eq_pmiorpsObjectiveSet]

/-- Optimality correspondence from PMIORPS to MIORPS. -/
theorem isMinOn_pmiorps_iff_isMinOn_miorps {P : IORPSProblem ι σ δ ρ} (s : PMIORPSSchedule P) :
    IsMinOn PMIORPSSchedule.objective Set.univ s ↔
      IsMinOn MIORPSSchedule.objective Set.univ s.toMIORPSSchedule := by
  simp only [isMinOn_iff]; exact ⟨fun hs m hm ↦ (miorpsObjective_toMIORPSSchedule s).trans_le
    ((hs m.toPMIORPSSchedule hm).trans_eq (pmiorpsObjective_toPMIORPSSchedule m)),
    fun hm s' hs' ↦ (miorpsObjective_toMIORPSSchedule s).symm.trans_le
      ((hm s'.toMIORPSSchedule hs').trans_eq (miorpsObjective_toMIORPSSchedule s'))⟩

/-- Optimality correspondence from MIORPS to PMIORPS. -/
theorem isMinOn_miorps_iff_isMinOn_pmiorps {P : IORPSProblem ι σ δ ρ} (s : MIORPSSchedule P) :
    IsMinOn MIORPSSchedule.objective Set.univ s ↔
      IsMinOn PMIORPSSchedule.objective Set.univ s.toPMIORPSSchedule := by
  simp only [isMinOn_iff]; exact ⟨fun hm s' hs' ↦ (pmiorpsObjective_toPMIORPSSchedule s).trans_le
    ((hm s'.toMIORPSSchedule hs').trans_eq (miorpsObjective_toMIORPSSchedule s')),
    fun hs m hm ↦ (pmiorpsObjective_toPMIORPSSchedule s).symm.trans_le
      ((hs m.toPMIORPSSchedule hm).trans_eq (pmiorpsObjective_toPMIORPSSchedule m))⟩

/-- Equivalence of existence of optimal schedules in PMIORPS and MIORPS. -/
theorem exists_isMinOn_pmiorps_iff_exists_isMinOn_miorps (P : IORPSProblem ι σ δ ρ) :
    (∃ s : PMIORPSSchedule P, IsMinOn PMIORPSSchedule.objective Set.univ s) ↔
      (∃ s : MIORPSSchedule P, IsMinOn MIORPSSchedule.objective Set.univ s) :=
  ⟨fun ⟨s, hs⟩ ↦ ⟨s.toMIORPSSchedule, (isMinOn_pmiorps_iff_isMinOn_miorps s).mp hs⟩,
    fun ⟨s, hs⟩ ↦ ⟨s.toPMIORPSSchedule, (isMinOn_miorps_iff_isMinOn_pmiorps s).mp hs⟩⟩

/-- MIORPS feasibility parameterized by an explicit duration function `dur : ι → ℕ`. -/
def IsMIORPSFeasibleWithDuration (P : IORPSProblem ι σ δ ρ) (dur : ι → ℕ)
    (x : ι → δ → ρ → ℕ → ℝ) (y : δ → ρ → ℝ) (z : ι → ℝ) : Prop :=
  (∀ i ∈ P.allSurgeries, ∀ d ∈ P.days, d ≤ P.dueDate i → ∀ k ∈ P.availRooms d,
    ∀ t ∈ P.startSlots i, IsBinary (x i d k t)) ∧
  (∀ d ∈ P.days, ∀ k ∈ P.availRooms d, IsBinary (y d k)) ∧ (∀ i ∈ P.elective, IsBinary (z i)) ∧
  (∀ i ∈ P.mandatory, (∑ d ∈ P.days with d ≤ P.dueDate i, ∑ k ∈ P.availRooms d,
    ∑ t ∈ P.startSlots i, x i d k t) = 1) ∧ (∀ i ∈ P.elective, (∑ d ∈ P.days with
    d ≤ P.dueDate i, ∑ k ∈ P.availRooms d, ∑ t ∈ P.startSlots i, x i d k t) + z i = 1) ∧
  (∀ d ∈ P.days, ∀ k ∈ P.availRooms d, ∀ t ∈ P.allSlots, (∑ i ∈ P.allSurgeries with
    d ≤ P.dueDate i, ∑ t' ∈ P.startSlots i with IsActiveSlot (dur i) t t', x i d k t') ≤ 1) ∧
  (∀ l ∈ P.surgeons, ∀ d ∈ P.days, ∀ t ∈ P.allSlots, (∑ i ∈ P.surgeonSurgeries l with
    d ≤ P.dueDate i, ∑ k ∈ P.availRooms d, ∑ t' ∈ P.startSlots i with IsActiveSlot (dur i) t t',
    x i d k t') ≤ 1) ∧ (∀ l ∈ P.surgeons, ∀ d ∈ P.days, (∑ i ∈ P.surgeonSurgeries l with
    d ≤ P.dueDate i, ∑ k ∈ P.availRooms d, ∑ t ∈ P.startSlots i, (dur i : ℝ) * x i d k t) ≤
    (P.surgeonAvail l d : ℝ)) ∧ (∀ i ∈ P.allSurgeries, ∀ d ∈ P.days, d ≤ P.dueDate i →
      ∀ k ∈ P.availRooms d, ∀ t ∈ P.startSlots i, x i d k t ≤ y d k)

/-- PMIORPS feasibility parameterized by an explicit duration function `dur : ι → ℕ`. -/
def IsPMIORPSFeasibleWithDuration (P : IORPSProblem ι σ δ ρ) (dur : ι → ℕ)
    (x : ι → δ → ℕ → ℝ) (y : δ → ℤ) (z : ι → ℝ) : Prop :=
  (∀ i ∈ P.allSurgeries, ∀ d ∈ P.days, d ≤ P.dueDate i → ∀ t ∈ P.startSlots i,
    IsBinary (x i d t)) ∧ (∀ i ∈ P.elective, IsBinary (z i)) ∧
  (∀ i ∈ P.mandatory, (∑ d ∈ P.days with d ≤ P.dueDate i, ∑ t ∈ P.startSlots i, x i d t) = 1) ∧
  (∀ i ∈ P.elective, (∑ d ∈ P.days with d ≤ P.dueDate i,
    ∑ t ∈ P.startSlots i, x i d t) + z i = 1) ∧
  (∀ d ∈ P.days, ∀ t ∈ P.allSlots, (∑ i ∈ P.allSurgeries with d ≤ P.dueDate i,
    ∑ t' ∈ P.startSlots i with IsActiveSlot (dur i) t t', x i d t') ≤ (y d : ℝ)) ∧
  (∀ l ∈ P.surgeons, ∀ d ∈ P.days, ∀ t ∈ P.allSlots, (∑ i ∈ P.surgeonSurgeries l with
    d ≤ P.dueDate i, ∑ t' ∈ P.startSlots i with IsActiveSlot (dur i) t t', x i d t') ≤ 1) ∧
  (∀ l ∈ P.surgeons, ∀ d ∈ P.days, (∑ i ∈ P.surgeonSurgeries l with d ≤ P.dueDate i,
    ∑ t ∈ P.startSlots i, (dur i : ℝ) * x i d t) ≤ (P.surgeonAvail l d : ℝ)) ∧
  (∀ d ∈ P.days, y d ≤ ((P.availRooms d).card : ℤ)) ∧ (∀ d ∈ P.days, 0 ≤ y d)

private lemma not_isActiveSlot_zero (t t' : ℕ) : ¬ IsActiveSlot 0 t t' := by
  rw [isActiveSlot_def]; omega

private def unitWitnessProblem (roomsSet : Finset Unit) : IORPSProblem Unit Unit Unit Unit :=
  { mandatory := {()}, elective := ∅, disjoint_mandatory_elective := Finset.disjoint_empty_right _,
    surgeons := ∅, surgeonSurgeries := fun _ ↦ ∅, surgeonSurgeries_subset := by simp,
    days := {()}, rooms := roomsSet, availRooms := fun _ ↦ roomsSet, availRooms_subset := by simp,
    normalSlots := {1}, overtimeSlots := ∅, startSlots := fun _ ↦ {1},
    startSlots_subset := by simp, allSlots_pos := by simp, duration := fun _ ↦ 1,
    duration_pos := by simp, dueDate := fun _ ↦ (), surgeonAvail := fun _ _ ↦ 0,
    postponeCost := 0, orOpenCost := 1, overtimeRate := 0 }

@[simp] private lemma unitWitnessProblem_surgeryCost (roomsSet : Finset Unit) (i : Unit) (t : ℕ) :
    (unitWitnessProblem roomsSet).surgeryCost i t = 0 := by
  rw [IORPSProblem.surgeryCost_def]; simp [unitWitnessProblem]

private lemma zero_duration_pmiorps_feasible (roomsSet : Finset Unit) :
    IsPMIORPSFeasibleWithDuration (unitWitnessProblem roomsSet) (fun _ ↦ 0)
      (fun _ _ _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0) :=
  ⟨fun _ _ _ _ _ _ _ ↦ Or.inr rfl, by simp [unitWitnessProblem], fun i _ ↦ by
    cases i; simp [unitWitnessProblem], by simp [unitWitnessProblem], fun _ _ _ _ ↦ by
    simp [unitWitnessProblem, not_isActiveSlot_zero], by simp [unitWitnessProblem],
    by simp [unitWitnessProblem], fun _ _ ↦ by simp, fun _ _ ↦ le_rfl⟩

/-- Sharpness of strict duration positivity: when a mandatory surgery has duration `0`, PMIORPS
is feasible with `y_d = 0` even when `K_d = ∅`, whereas MIORPS is infeasible. -/
theorem exists_zero_duration_pmiorps_not_miorps :
    ∃ (P : IORPSProblem Unit Unit Unit Unit) (dur : Unit → ℕ) (x : Unit → Unit → ℕ → ℝ)
      (y : Unit → ℤ) (z : Unit → ℝ), dur () = 0 ∧ IsPMIORPSFeasibleWithDuration P dur x y z ∧
      ¬ ∃ (x' : Unit → Unit → Unit → ℕ → ℝ) (y' : Unit → Unit → ℝ) (z' : Unit → ℝ),
        IsMIORPSFeasibleWithDuration P dur x' y' z' := by
  refine ⟨unitWitnessProblem ∅, fun _ ↦ 0, fun _ _ _ ↦ 1, fun _ ↦ 0, fun _ ↦ 0, rfl,
    zero_duration_pmiorps_feasible ∅, fun ⟨x', y', z', h⟩ ↦ ?_⟩
  have hm := h.2.2.2.1 () (by simp [unitWitnessProblem]); simp [unitWitnessProblem] at hm

/-- When `K_d = {()}` with positive opening cost, a zero-duration mandatory surgery gives PMIORPS
`objective = 0` whereas every feasible MIORPS schedule has `objective = 1`. -/
theorem exists_zero_duration_pmiorps_objective_gap :
    ∃ (P : IORPSProblem Unit Unit Unit Unit) (dur : Unit → ℕ) (x : Unit → Unit → ℕ → ℝ)
      (y : Unit → ℤ) (z : Unit → ℝ), dur () = 0 ∧ IsPMIORPSFeasibleWithDuration P dur x y z ∧
      pmiorpsObjective P x y z = 0 ∧
      ∀ (x' : Unit → Unit → Unit → ℕ → ℝ) (y' : Unit → Unit → ℝ) (z' : Unit → ℝ),
        IsMIORPSFeasibleWithDuration P dur x' y' z' → miorpsObjective P x' y' z' = 1 := by
  refine ⟨unitWitnessProblem {()}, fun _ ↦ 0, fun _ _ _ ↦ 1, fun _ ↦ 0, fun _ ↦ 0, rfl,
    zero_duration_pmiorps_feasible {()}, ?_, fun x' y' z' h ↦ ?_⟩
  · rw [pmiorpsObjective_def, IORPSProblem.allSurgeries_def]
    simp only [unitWitnessProblem_surgeryCost, zero_mul, Finset.sum_const_zero, add_zero]
    simp [unitWitnessProblem]
  · have hm := h.2.2.2.1 () (by simp [unitWitnessProblem])
    simp only [unitWitnessProblem, le_refl, Finset.filter_true, Finset.sum_singleton] at hm
    have hopen := h.2.2.2.2.2.2.2.2 () (IORPSProblem.mem_allSurgeries.mpr
      (.inl (by simp [unitWitnessProblem]))) () (by simp [unitWitnessProblem]) le_rfl ()
      (by simp [unitWitnessProblem]) 1 (by simp [unitWitnessProblem])
    have hy1 : y' () () = 1 := (h.2.1 () (by simp [unitWitnessProblem]) ()
      (by simp [unitWitnessProblem])).resolve_left fun h0 ↦ by linarith
    rw [miorpsObjective_def, IORPSProblem.allSurgeries_def]
    simp only [unitWitnessProblem_surgeryCost, zero_mul, Finset.sum_const_zero, add_zero]
    simp [unitWitnessProblem, hy1]

end ReformulationEquivalence

section IntendedDomainWitness
/-- Concrete multi-room, multi-day, multi-surgeon hospital instance with mandatory `{0, 1}`,
elective `{2}`, surgeons `{0, 1}`, days `{0, 1}`, rooms `{0, 1}`, regular shift `{1, 2, 3, 4}`,
overtime slot `{5}`, durations `3`, and exact Table 1 start slots `{1, 2, 3}`. -/
def twoRoomHospitalProblem : IORPSProblem (Fin 3) (Fin 2) (Fin 2) (Fin 2) :=
  { mandatory := {0, 1}, elective := {2}, disjoint_mandatory_elective := by decide,
    surgeons := {0, 1}, surgeonSurgeries := fun l ↦ if l = 0 then {0, 2} else {1},
    surgeonSurgeries_subset := by decide, days := {0, 1}, rooms := {0, 1},
    availRooms := fun _ ↦ {0, 1}, availRooms_subset := by decide,
    normalSlots := {1, 2, 3, 4}, overtimeSlots := {5}, startSlots := fun _ ↦ {1, 2, 3},
    startSlots_subset := by decide, allSlots_pos := by decide, duration := fun _ ↦ 3,
    duration_pos := by decide, dueDate := fun i ↦ if i = 2 then 1 else 0,
    surgeonAvail := fun _ _ ↦ 3, postponeCost := 500, orOpenCost := 1000, overtimeRate := 100 }

/-- Every surgery in `twoRoomHospitalProblem` satisfies Table 1's exact feasible start-slot
identity `T_i = {t ∈ T : t + t_i - 1 ≤ |T|}`. -/
theorem twoRoomHospitalProblem_startSlots_eq (i : Fin 3) :
    twoRoomHospitalProblem.startSlots i = twoRoomHospitalProblem.allSlots.filter
      (fun t ↦ t + twoRoomHospitalProblem.duration i - 1 ≤
        twoRoomHospitalProblem.allSlots.card) :=
  (by decide : ∀ j : Fin 3, twoRoomHospitalProblem.startSlots j =
    twoRoomHospitalProblem.allSlots.filter
      (fun t ↦ t + twoRoomHospitalProblem.duration j - 1 ≤
        twoRoomHospitalProblem.allSlots.card)) i

private lemma twoRoomHospitalProblem_surgeryCost_vals (i : Fin 3) :
    twoRoomHospitalProblem.surgeryCost i 1 = 0 ∧ twoRoomHospitalProblem.surgeryCost i 2 = 100 ∧
      twoRoomHospitalProblem.surgeryCost i 3 = 200 := by
  have hd : twoRoomHospitalProblem.duration i = 3 := rfl
  have hn : twoRoomHospitalProblem.normalSlots.card = 4 := by decide
  have hr : twoRoomHospitalProblem.overtimeRate = 100 := rfl
  simp only [IORPSProblem.surgeryCost_def, hn, hd, hr, (by decide : overtimeUnits 4 3 1 = 0),
    (by decide : overtimeUnits 4 3 2 = 1), (by decide : overtimeUnits 4 3 3 = 2)]
  norm_num

private lemma twoRoom_active_slot_three (i : Fin 3) :
    (twoRoomHospitalProblem.startSlots i).filter
      (IsActiveSlot (twoRoomHospitalProblem.duration i) 3) = {1, 2, 3} :=
  (by decide : ∀ j : Fin 3, (twoRoomHospitalProblem.startSlots j).filter
    (IsActiveSlot (twoRoomHospitalProblem.duration j) 3) = {1, 2, 3}) i

/-- Family of feasible three-index schedules on `twoRoomHospitalProblem` scheduling mandatory
surgery `0` on day `0` at `t₀ ∈ {1, 2, 3}`, mandatory surgery `1` on day `0` at slot `1`, and
postponing elective surgery `2`. -/
def twoRoomDay0Schedule (t₀ : ℕ) (ht₀ : t₀ ∈ ({1, 2, 3} : Finset ℕ)) :
    PMIORPSSchedule twoRoomHospitalProblem where
  x i d t := if d = 0 ∧ ((i = 0 ∧ t = t₀) ∨ (i = 1 ∧ t = 1)) then 1 else 0
  y d := if d = 0 then 2 else 0
  z i := if i = 2 then 1 else 0
  feasible := by
    let P₀ := twoRoomHospitalProblem
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    have h20 : (2 : Fin 3) ≠ 0 := by decide
    have h21 : (2 : Fin 3) ≠ 1 := by decide
    have hsum_i : ∀ i : Fin 3, (∑ t ∈ ({1, 2, 3} : Finset ℕ),
        if (0 : Fin 2) = 0 ∧ ((i = 0 ∧ t = t₀) ∨ (i = 1 ∧ t = 1)) then (1 : ℝ) else 0) =
          if i = 0 ∨ i = 1 then 1 else 0 := fun i ↦ by
      rcases (by decide : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) i with rfl | rfl | rfl <;>
        simp [ht₀, h20, h21]
    have hact_le : ∀ (i : Fin 3) (t : ℕ),
        (∑ t' ∈ P₀.startSlots i with IsActiveSlot (P₀.duration i) t t',
          if (0 : Fin 2) = 0 ∧ ((i = 0 ∧ t' = t₀) ∨ (i = 1 ∧ t' = 1)) then (1 : ℝ) else 0) ≤
          if i = 0 ∨ i = 1 then 1 else 0 := fun i t ↦
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ ({1, 2, 3} : Finset ℕ))
        fun _ _ _ ↦ by split_ifs <;> norm_num).trans_eq (hsum_i i)
    refine ⟨⟨fun _ _ _ _ _ _ _ ↦ by split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl],
      fun _ _ ↦ by split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl], ?_, fun i hi ↦ by
        rw [Finset.mem_singleton.mp hi, (by decide : P₀.days.filter (· ≤ P₀.dueDate 2) = {0, 1}),
          Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1)]
        simp [twoRoomHospitalProblem, h20, h21, h10],
      ?_, ?_, ?_, fun d _ ↦ by
        change _ ≤ (({0, 1} : Finset (Fin 2)).card : ℤ)
        rw [(by decide : ({0, 1} : Finset (Fin 2)).card = 2)]; split_ifs <;> omega⟩,
      fun _ _ ↦ by split_ifs <;> omega⟩
    · intro i hi
      have hd0 : P₀.days.filter (· ≤ P₀.dueDate i) = {0} :=
        (Finset.mem_insert.mp hi).elim (· ▸ by decide) (Finset.mem_singleton.mp · ▸ by decide)
      rw [hd0, Finset.sum_singleton]; change (∑ t ∈ ({1, 2, 3} : Finset ℕ), _) = 1; rw [hsum_i i]
      rcases Finset.mem_insert.mp hi with rfl | hi1 <;>
        [norm_num; (rw [Finset.mem_singleton.mp hi1]; norm_num)]
    · intro d hd t _; rcases Finset.mem_insert.mp hd with rfl | hd1
      · rw [(by decide : P₀.allSurgeries.filter (0 ≤ P₀.dueDate ·) = {0, 1, 2}),
          Finset.sum_insert (by decide : (0 : Fin 3) ∉ ({1, 2} : Finset (Fin 3))),
          Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2)]
        exact (add_le_add (hact_le 0 t) (add_le_add (hact_le 1 t) (hact_le 2 t))).trans
          (by norm_num [h20, h21])
      · rw [Finset.mem_singleton.mp hd1]
        exact (Finset.sum_nonpos fun _ _ ↦ Finset.sum_nonpos fun _ _ ↦ by simp [h10]).trans
          (by norm_num [h10])
    · intro l hl d hd t _; rcases Finset.mem_insert.mp hd with rfl | hd1
      · rcases Finset.mem_insert.mp hl with rfl | hl1
        · rw [(by decide : (P₀.surgeonSurgeries 0).filter (0 ≤ P₀.dueDate ·) = {0, 2}),
            Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2)]
          exact (add_le_add (hact_le 0 t) (hact_le 2 t)).trans (by norm_num [h20, h21])
        · rw [Finset.mem_singleton.mp hl1,
            (by decide : (P₀.surgeonSurgeries 1).filter (0 ≤ P₀.dueDate ·) = {1}),
            Finset.sum_singleton]; simpa using hact_le 1 t
      · rw [Finset.mem_singleton.mp hd1]
        exact (Finset.sum_nonpos fun _ _ ↦ Finset.sum_nonpos fun _ _ ↦ by simp [h10]).trans
          zero_le_one
    · intro l hl d hd; rcases Finset.mem_insert.mp hd with rfl | hd1
      · rcases Finset.mem_insert.mp hl with rfl | hl1
        · rw [(by decide : (P₀.surgeonSurgeries 0).filter (0 ≤ P₀.dueDate ·) = {0, 2}),
            Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2)]
          change (∑ t ∈ ({1, 2, 3} : Finset ℕ), (3 : ℝ) * _) +
            (∑ t ∈ ({1, 2, 3} : Finset ℕ), (3 : ℝ) * _) ≤ 3
          rw [← Finset.mul_sum, ← Finset.mul_sum, hsum_i 0, hsum_i 2]; norm_num [h20, h21]
        · rw [Finset.mem_singleton.mp hl1,
            (by decide : (P₀.surgeonSurgeries 1).filter (0 ≤ P₀.dueDate ·) = {1}),
            Finset.sum_singleton]; change (∑ t ∈ ({1, 2, 3} : Finset ℕ), (3 : ℝ) * _) ≤ 3
          rw [← Finset.mul_sum, hsum_i 1]; norm_num
      · rw [Finset.mem_singleton.mp hd1]
        exact (Finset.sum_nonpos fun _ _ ↦ Finset.sum_nonpos fun _ _ ↦ by simp [h10]).trans
          (by norm_num)

/-- Optimal three-index schedule for `twoRoomHospitalProblem`, scheduling `0` and `1` on day `0`
at slot `1` (`y 0 = 2`, `y 1 = 0`) and postponing elective surgery `2` (`z 2 = 1`). -/
def twoRoomPMIORPSWitness : PMIORPSSchedule twoRoomHospitalProblem :=
  twoRoomDay0Schedule 1 (by decide)

/-- Explicit start-indicator formula for `twoRoomPMIORPSWitness`. -/
@[simp] lemma twoRoomPMIORPSWitness_x (i : Fin 3) (d : Fin 2) (t : ℕ) :
    twoRoomPMIORPSWitness.x i d t = if (i = 0 ∨ i = 1) ∧ d = 0 ∧ t = 1 then 1 else 0 := by
  dsimp [twoRoomPMIORPSWitness, twoRoomDay0Schedule]
  rcases (by decide : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) i with rfl | rfl | rfl <;>
    by_cases hd : d = 0 <;> by_cases ht : t = 1 <;> simp [hd, ht]

/-- Constructively lifted four-index schedule on `twoRoomHospitalProblem`. -/
noncomputable def twoRoomMIORPSWitness : MIORPSSchedule twoRoomHospitalProblem :=
  twoRoomPMIORPSWitness.toMIORPSSchedule

private lemma twoRoomDay0Schedule_parts (t₀ : ℕ) (ht₀ : t₀ ∈ ({1, 2, 3} : Finset ℕ)) :
    let P₀ := twoRoomHospitalProblem; let s := twoRoomDay0Schedule t₀ ht₀
    (∑ i ∈ P₀.elective, P₀.postponeCost * s.z i) = 500 ∧
      (∑ d ∈ P₀.days, P₀.orOpenCost * (s.y d : ℝ)) = 2000 ∧
      (∑ i ∈ P₀.allSurgeries, ∑ d ∈ P₀.days with d ≤ P₀.dueDate i,
        ∑ t ∈ P₀.startSlots i, P₀.surgeryCost i t * s.x i d t) = P₀.surgeryCost 0 t₀ := by
  let P₀ := twoRoomHospitalProblem; let s := twoRoomDay0Schedule t₀ ht₀
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  have hd10 : (1 : Fin 2) ≠ 0 := by decide
  refine ⟨by change (∑ i ∈ ({2} : Finset (Fin 3)), (500 : ℝ) * (if i = 2 then 1 else 0)) = 500
             rw [Finset.sum_singleton]; norm_num,
    by change (∑ d ∈ ({0, 1} : Finset (Fin 2)),
         (1000 : ℝ) * ((if d = 0 then (2 : ℤ) else 0 : ℤ) : ℝ)) = 2000
       rw [Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1)]; norm_num, ?_⟩
  rw [(by decide : P₀.allSurgeries = {0, 1, 2}),
    Finset.sum_insert (by decide : (0 : Fin 3) ∉ ({1, 2} : Finset (Fin 3))),
    Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2),
    (by decide : P₀.days.filter (· ≤ P₀.dueDate 0) = {0}),
    (by decide : P₀.days.filter (· ≤ P₀.dueDate 1) = {0}),
    (by decide : P₀.days.filter (· ≤ P₀.dueDate 2) = {0, 1}),
    Finset.sum_singleton, Finset.sum_singleton, Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1)]
  have hs0 : (∑ t ∈ P₀.startSlots 0, P₀.surgeryCost 0 t * s.x 0 0 t) = P₀.surgeryCost 0 t₀ := by
    change (∑ t ∈ ({1, 2, 3} : Finset ℕ), P₀.surgeryCost 0 t * s.x 0 0 t) = _
    rw [Finset.sum_eq_single t₀ (fun t _ hne ↦ by simp [s, twoRoomDay0Schedule, hne])
      (fun h ↦ (h ht₀).elim)]; simp [s, twoRoomDay0Schedule]
  have hs1 : (∑ t ∈ P₀.startSlots 1, P₀.surgeryCost 1 t * s.x 1 0 t) = 0 := by
    change (∑ t ∈ ({1, 2, 3} : Finset ℕ), P₀.surgeryCost 1 t * s.x 1 0 t) = 0
    rw [Finset.sum_eq_single 1 (fun t _ hne ↦ by simp [s, twoRoomDay0Schedule, h10, hne])
      (fun h ↦ (h (by decide)).elim), (twoRoomHospitalProblem_surgeryCost_vals 1).1, zero_mul]
  have hs20 : (∑ t ∈ P₀.startSlots 2, P₀.surgeryCost 2 t * s.x 2 0 t) = 0 :=
    Finset.sum_eq_zero fun t _ ↦ by simp [s, twoRoomDay0Schedule, h20, h21]
  have hs21 : (∑ t ∈ P₀.startSlots 2, P₀.surgeryCost 2 t * s.x 2 1 t) = 0 :=
    Finset.sum_eq_zero fun t _ ↦ by simp [s, twoRoomDay0Schedule, hd10]
  rw [hs0, hs1, hs20, hs21]; ring

/-- `twoRoomHospitalProblem` admits a feasible overtime-active schedule incurring positive surgery
overtime cost (`100 > 0`, total objective `2600`). -/
theorem exists_twoRoomHospitalProblem_overtime_schedule :
    ∃ s : PMIORPSSchedule twoRoomHospitalProblem,
      0 < (∑ i ∈ twoRoomHospitalProblem.allSurgeries,
        ∑ d ∈ twoRoomHospitalProblem.days with d ≤ twoRoomHospitalProblem.dueDate i,
          ∑ t ∈ twoRoomHospitalProblem.startSlots i,
            twoRoomHospitalProblem.surgeryCost i t * s.x i d t) ∧ s.objective = 2600 := by
  obtain ⟨hp, ho, hv⟩ := twoRoomDay0Schedule_parts 2 (by decide)
  refine ⟨twoRoomDay0Schedule 2 (by decide), ?_, ?_⟩
  · rw [hv, (twoRoomHospitalProblem_surgeryCost_vals 0).2.1]; norm_num
  · rw [PMIORPSSchedule.objective_def, pmiorpsObjective_def, hp, ho, hv,
      (twoRoomHospitalProblem_surgeryCost_vals 0).2.1]; norm_num

/-- The concrete witness `twoRoomPMIORPSWitness` attains objective value `2500`. -/
theorem twoRoomPMIORPSWitness_objective : twoRoomPMIORPSWitness.objective = 2500 := by
  obtain ⟨hp, ho, hv⟩ := twoRoomDay0Schedule_parts 1 (by decide)
  rw [twoRoomPMIORPSWitness, PMIORPSSchedule.objective_def, pmiorpsObjective_def, hp, ho, hv,
    (twoRoomHospitalProblem_surgeryCost_vals 0).1]; norm_num

/-- The lifted four-index witness `twoRoomMIORPSWitness` attains objective value `2500`. -/
theorem twoRoomMIORPSWitness_objective : twoRoomMIORPSWitness.objective = 2500 := by
  simp [twoRoomMIORPSWitness, twoRoomPMIORPSWitness_objective]

/-- Global optimality of `twoRoomPMIORPSWitness` over all feasible three-index schedules. -/
theorem isMinOn_twoRoomPMIORPSWitness :
    IsMinOn PMIORPSSchedule.objective Set.univ twoRoomPMIORPSWitness := by
  let P₀ := twoRoomHospitalProblem; rw [isMinOn_iff]; intro s _
  rw [twoRoomPMIORPSWitness_objective, PMIORPSSchedule.objective_def, pmiorpsObjective_def]
  let S : Fin 3 → Fin 2 → ℝ := fun i d ↦ ∑ t ∈ P₀.startSlots i, s.x i d t
  have hovt_nn : (0 : ℝ) ≤ ∑ i ∈ P₀.allSurgeries, ∑ d ∈ P₀.days with d ≤ P₀.dueDate i,
      ∑ t ∈ P₀.startSlots i, P₀.surgeryCost i t * s.x i d t :=
    Finset.sum_nonneg fun i hi ↦ Finset.sum_nonneg fun d hd ↦ Finset.sum_nonneg fun t ht ↦ by
      rw [IORPSProblem.surgeryCost_def]
      exact mul_nonneg (mul_nonneg (by change (0 : ℝ) ≤ 100; norm_num) (Nat.cast_nonneg _))
        (s.feasible.toInt.binX i hi d (Finset.mem_filter.mp hd).1
          (Finset.mem_filter.mp hd).2 t ht).nonneg
  have hpos_eq : (∑ i ∈ P₀.elective, P₀.postponeCost * s.z i) = 500 * s.z 2 := by
    change (∑ i ∈ ({2} : Finset (Fin 3)), (500 : ℝ) * s.z i) = _; rw [Finset.sum_singleton]
  have hor_eq : (∑ d ∈ P₀.days, P₀.orOpenCost * (s.y d : ℝ)) =
      1000 * (s.y 0 : ℝ) + 1000 * (s.y 1 : ℝ) := by
    change (∑ d ∈ ({0, 1} : Finset (Fin 2)), (1000 : ℝ) * (s.y d : ℝ)) = _
    rw [Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1)]
  have hx0 : S 0 0 = 1 := by
    simpa [(by decide : P₀.days.filter (· ≤ P₀.dueDate 0) = {0})] using
      s.feasible.toInt.mandatoryAssign 0 (by decide)
  have hx1 : S 1 0 = 1 := by
    simpa [(by decide : P₀.days.filter (· ≤ P₀.dueDate 1) = {0})] using
      s.feasible.toInt.mandatoryAssign 1 (by decide)
  have hsurg : S 0 0 + S 2 0 ≤ 1 := by
    have h := s.feasible.toInt.surgeonNoOverlap 0 (by decide) 0 (by decide) 3 (by decide)
    rwa [(by decide : (P₀.surgeonSurgeries 0).filter (0 ≤ P₀.dueDate ·) = {0, 2}),
      Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2), twoRoom_active_slot_three 0,
      twoRoom_active_slot_three 2] at h
  have helec : (S 2 0 + S 2 1) + s.z 2 = 1 := by
    have h := s.feasible.toInt.electiveAssign 2 (by decide)
    rwa [(by decide : P₀.days.filter (· ≤ P₀.dueDate 2) = {0, 1}),
      Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1)] at h
  have hcap0 : S 0 0 + (S 1 0 + S 2 0) ≤ (s.y 0 : ℝ) := by
    have h := s.feasible.toInt.orCapacity 0 (by decide) 3 (by decide)
    rwa [(by decide : P₀.allSurgeries.filter (0 ≤ P₀.dueDate ·) = {0, 1, 2}),
      Finset.sum_insert (by decide : (0 : Fin 3) ∉ ({1, 2} : Finset (Fin 3))),
      Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2), twoRoom_active_slot_three 0,
      twoRoom_active_slot_three 1, twoRoom_active_slot_three 2] at h
  have hcap1 : S 2 1 ≤ (s.y 1 : ℝ) := by
    have h := s.feasible.toInt.orCapacity 1 (by decide) 3 (by decide)
    rwa [(by decide : P₀.allSurgeries.filter (1 ≤ P₀.dueDate ·) = {2}),
      Finset.sum_singleton, twoRoom_active_slot_three 2] at h
  have hS20_nn : 0 ≤ S 2 0 := Finset.sum_nonneg fun t ht ↦
    (s.feasible.toInt.binX 2 (by decide) 0 (by decide) (by decide) t ht).nonneg
  have hS21_nn : 0 ≤ S 2 1 := Finset.sum_nonneg fun t ht ↦
    (s.feasible.toInt.binX 2 (by decide) 1 (by decide) (by decide) t ht).nonneg
  have hy1_nn : (0 : ℝ) ≤ (s.y 1 : ℝ) := Int.cast_nonneg (s.feasible.nonnegY 1 (by decide))
  linarith

/-- Global optimality of `twoRoomMIORPSWitness` over all feasible four-index schedules. -/
theorem isMinOn_twoRoomMIORPSWitness :
    IsMinOn MIORPSSchedule.objective Set.univ twoRoomMIORPSWitness :=
  (isMinOn_pmiorps_iff_isMinOn_miorps twoRoomPMIORPSWitness).mp isMinOn_twoRoomPMIORPSWitness

end IntendedDomainWitness

end Papers.arxiv_2604_22977
