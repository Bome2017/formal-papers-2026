module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moon Duchin, Kristopher Tapp, "An
   autocomplete model for elections", arXiv:2610.33035 (v1), https://arxiv.org/abs/2610.33035.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_33035.MaxEntropy
public import Papers.arxiv_2610_33035.SteadyState

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Extension.Linear
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# Iteration Dynamics Setup, Unachievable Distributions, and Acyclic Closure

This module formalizes the dynamical system setup `Φ_R = g ∘ f_R`, the 3-candidate unachievable
ballot distribution remark (`sec:iteration_dynamics`), and Remark `R:closure` on acyclic closure
properties from Section 8 (`sec:iteration`) and Appendix D (`sec:iteration-details`) of Duchin and
Tapp (`arXiv:2610.33035v1`). Orbit invariants, fixed-point and limit-point theorems
(`thm:iteration`, `P:invariants`, `prop:fixed`, `Ex:delay`, `prop:limits-acyclic`, `C:cyclicity`,
`prop:reject-limits`) are formalized in `IterationLimits`, and exact two-candidate limits
(`prop:twocand`) in `IterationTwoCand`.

## Main declarations

- `IsWalkRule`, `IsFixedDist`, `IsFixedMatrix`, `unachievableBallotDist`,
  `unachievable_ballotDist_example`: fixed-point predicates and the 3-candidate example of a
  positive-mention distribution outside the image of `f_R` (`sec:iteration_dynamics`).
- `distSuccessionMatrix_diag`, `iterateSuccession_diag`: zero-diagonal properties.
- `genBallotDist_eq_of_isAcyclic`, `isAcyclicMatrix_iff_isOrderedDist_gen`,
  `isOrderedDist_iff_isAcyclicMatrix_distSuccession`, `isAcyclicMatrix_iterateSuccession`,
  `isOrderedDist_gen_distSuccession`: closure and equivalence properties for acyclic matrices and
  ordered ballot distributions (Remark `R:closure`).

## Source correspondence

- Section 8 (`sec:iteration`, setup and definitions of `g`, `f_R`, `Φ_R`).
- Appendix D (`sec:iteration-details`, `sec:iteration_dynamics`): Remark on unachievable measures,
  Definition `def:fixed-twosided`, and Remark `R:closure`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_33035

open scoped ENNReal

section SetupAndUnachievable

/-- The four random-walk ballot reconstitution rules analyzed in the iteration dynamics:
`terminate`, `keepFirst`, `lerw`, and `sarw` (`sec:iteration_dynamics`, L985). -/
def IsWalkRule (R : GenerationRule) : Prop :=
  R = .terminate ∨ R = .keepFirst ∨ R = .lerw ∨ R = .sarw

@[simp]
lemma isWalkRule_iff (R : GenerationRule) :
    IsWalkRule R ↔ R = .terminate ∨ R = .keepFirst ∨ R = .lerw ∨ R = .sarw := by
  unfold IsWalkRule; rfl

lemma isWalkRule_ne_maxEntropy {R : GenerationRule} (hR : IsWalkRule R) :
    R ≠ .maxEntropy := by
  rcases hR with rfl | rfl | rfl | rfl <;> decide

variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C]

/-- A ballot distribution `ν` is fixed under iteration for rule `R` if `f_R(g(ν)) = ν`
(Definition `def:fixed-twosided`). -/
def IsFixedDist (R : GenerationRule) (ν : BallotDist C) : Prop :=
  genBallotDist R (distSuccessionMatrix ν) = ν

@[simp]
lemma isFixedDist_iff (R : GenerationRule) (ν : BallotDist C) :
    IsFixedDist R ν ↔ genBallotDist R (distSuccessionMatrix ν) = ν := by
  unfold IsFixedDist; rfl

/-- A transition matrix `M` is fixed under iteration for rule `R` if `Φ_R(M) = M`
(Definition `def:fixed-twosided`). -/
def IsFixedMatrix (R : GenerationRule) (M : Matrix (Option C) (Option C) ℝ) : Prop :=
  iterateSuccession R M = M

@[simp]
lemma isFixedMatrix_iff (R : GenerationRule) (M : Matrix (Option C) (Option C) ℝ) :
    IsFixedMatrix R M ↔ iterateSuccession R M = M := by
  unfold IsFixedMatrix; rfl

end SetupAndUnachievable

section UnachievableExample

private def b3_012 : NonemptyBallot (Fin 3) := ⟨[0, 1, 2], by decide, by decide⟩
private def b3_1 : NonemptyBallot (Fin 3) := ⟨[1], by decide, by decide⟩
private def b3_01 : NonemptyBallot (Fin 3) := ⟨[0, 1], by decide, by decide⟩

/-- The 3-candidate ballot distribution assigning probability `1/2` to `(0, 1, 2)` and `1/2` to
`(1)` (`sec:iteration_dynamics`, L987–989). -/
noncomputable def unachievableBallotDist : BallotDist (Fin 3) :=
  PMF.ofFintype (fun σ : NonemptyBallot (Fin 3) ↦
    if σ = b3_012 ∨ σ = b3_1 then (1 / 2 : ℝ≥0∞) else 0) (by
      have hne : b3_012 ≠ b3_1 := by decide
      have hsum : ∑ σ : NonemptyBallot (Fin 3),
          (if σ = b3_012 ∨ σ = b3_1 then (1 / 2 : ℝ≥0∞) else 0) =
          (1 / 2 : ℝ≥0∞) + (1 / 2 : ℝ≥0∞) := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ b3_012)]
        simp only [true_or, ↓reduceIte]
        congr 1
        rw [Finset.sum_eq_single b3_1]
        · simp
        · intro σ hmem hσ1
          have hσ0 : σ ≠ b3_012 := (Finset.mem_erase.mp hmem).1
          simp [hσ0, hσ1]
        · intro hmem
          exact absurd (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ b3_1⟩) hmem
      rw [hsum]
      exact ENNReal.add_halves 1)

private lemma unachievableBallotDist_toReal (σ : NonemptyBallot (Fin 3)) :
    (unachievableBallotDist σ).toReal = if σ = b3_012 ∨ σ = b3_1 then (1 / 2 : ℝ) else 0 := by
  unfold unachievableBallotDist
  rw [PMF.ofFintype_apply]
  split_ifs <;> norm_num

/-- `unachievableBallotDist` mentions every candidate in `Fin 3` with positive probability. -/
theorem unachievableBallotDist_hasPositiveMentions :
    HasPositiveMentions unachievableBallotDist := by
  rw [hasPositiveMentions_iff]
  intro i
  rw [distMentionFreq_def]
  have hterm : (if i ∈ b3_012.1 then (unachievableBallotDist b3_012).toReal else 0) = 1 / 2 := by
    have hi : i ∈ b3_012.1 := by fin_cases i <;> decide
    simp [hi, unachievableBallotDist_toReal]
  have hle : (1 / 2 : ℝ) ≤ ∑ σ : NonemptyBallot (Fin 3),
      if i ∈ σ.1 then (unachievableBallotDist σ).toReal else 0 := by
    rw [← hterm]
    exact Finset.single_le_sum
      (f := fun σ : NonemptyBallot (Fin 3) ↦
        if i ∈ σ.1 then (unachievableBallotDist σ).toReal else 0)
      (fun σ _ ↦ by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl])
      (Finset.mem_univ b3_012)
  linarith

private lemma rawWalkWeight_zero_of_step_zero {C : Type*} {M : Matrix (Option C) (Option C) ℝ}
    {w : RawWalk C} (t : Fin w.1) (hzero : M (some (w.2 t.castSucc)) (some (w.2 t.succ)) = 0) :
    rawWalkWeight M w = 0 := by
  rw [rawWalkWeight_def]
  have hprod : (∏ s : Fin w.1, M (some (w.2 s.castSucc)) (some (w.2 s.succ))) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ t) hzero
  simp [hprod]

private lemma mem_keepFirstAux_local {C : Type*} [DecidableEq C] (seen l : List C) (y : C) :
    y ∈ keepFirstAux seen l ↔ y ∈ l ∧ y ∉ seen := by
  induction l generalizing seen with
  | nil => simp
  | cons x xs ih =>
    simp only [keepFirstAux_cons]
    split_ifs with hx
    · rw [ih, List.mem_cons]
      exact ⟨fun ⟨hy, hn⟩ ↦ ⟨Or.inr hy, hn⟩,
        fun ⟨hxy, hn⟩ ↦ ⟨hxy.resolve_left (fun h ↦ hn (h ▸ hx)), hn⟩⟩
    · simp only [List.mem_cons, ih, not_or]
      constructor
      · rintro (rfl | ⟨hy, _, hn⟩)
        · exact ⟨Or.inl rfl, hx⟩
        · exact ⟨Or.inr hy, hn⟩
      · rintro ⟨rfl | hy, hn⟩
        · exact Or.inl rfl
        · by_cases hyx : y = x
          · exact Or.inl hyx
          · exact Or.inr ⟨hy, hyx, hn⟩

private lemma list_before_of_mem_keepFirstAux {C : Type*} [DecidableEq C]
    {a b : C} (hab : a ≠ b) (seen l : List C) (ha : a ∉ seen) (hb : b ∉ seen)
    (hbefore : ∃ l₁ l₂ l₃, l = l₁ ++ a :: l₂ ++ b :: l₃ ∧ b ∉ l₁) :
    ∃ m₁ m₂ m₃, keepFirstAux seen l = m₁ ++ a :: m₂ ++ b :: m₃ := by
  induction l generalizing seen with
  | nil =>
    rcases hbefore with ⟨l₁, _, _, h, _⟩
    cases l₁ <;> simp at h
  | cons x xs ih =>
    simp only [keepFirstAux_cons]
    rcases hbefore with ⟨l₁, l₂, l₃, h_eq, hbl₁⟩
    cases l₁ with
    | nil =>
      simp only [List.nil_append] at h_eq
      rcases List.cons.inj h_eq with ⟨rfl, rfl⟩
      simp only [ha, ↓reduceIte]
      have hb_mem : b ∈ keepFirstAux (x :: seen) (l₂ ++ b :: l₃) := by
        rw [mem_keepFirstAux_local]
        refine ⟨by simp, List.mem_cons.not.mpr (not_or.mpr ⟨hab.symm, hb⟩)⟩
      obtain ⟨m₂, m₃, hm⟩ := List.append_of_mem hb_mem
      refine ⟨[], m₂, m₃, ?_⟩
      simpa using congrArg (x :: ·) hm
    | cons y l₁' =>
      simp only [List.cons_append] at h_eq
      rcases List.cons.inj h_eq with ⟨rfl, hxs⟩
      have hxb : x ≠ b := fun h ↦ hbl₁ (h ▸ List.mem_cons_self ..)
      have hbl₁' : b ∉ l₁' := fun h ↦ hbl₁ (List.mem_cons_of_mem x h)
      split_ifs with hx
      · exact ih seen ha hb ⟨l₁', l₂, l₃, hxs, hbl₁'⟩
      · by_cases hax : a = x
        · subst hax
          have hb_mem : b ∈ keepFirstAux (a :: seen) xs := by
            rw [mem_keepFirstAux_local]
            refine ⟨by rw [hxs]; simp, List.mem_cons.not.mpr (not_or.mpr ⟨hab.symm, hb⟩)⟩
          obtain ⟨m₂, m₃, hm⟩ := List.append_of_mem hb_mem
          refine ⟨[], m₂, m₃, ?_⟩
          simpa using congrArg (a :: ·) hm
        · have ha' : a ∉ x :: seen := List.mem_cons.not.mpr (not_or.mpr ⟨hax, ha⟩)
          have hb' : b ∉ x :: seen := List.mem_cons.not.mpr (not_or.mpr ⟨hxb.symm, hb⟩)
          obtain ⟨m₁, m₂, m₃, hm⟩ := ih (x :: seen) ha' hb' ⟨l₁', l₂, l₃, hxs, hbl₁'⟩
          exact ⟨x :: m₁, m₂, m₃, by rw [hm]; rfl⟩

private lemma exists_step_of_list_adj {C : Type*} {w : RawWalk C} {u v : C}
    (hadj : ∃ l₁ l₂, w.toList = l₁ ++ u :: v :: l₂) :
    ∃ t : Fin w.1, w.2 t.castSucc = u ∧ w.2 t.succ = v := by
  rcases hadj with ⟨l₁, l₂, h_eq⟩
  have hlen := congrArg List.length h_eq
  simp only [RawWalk.length_toList, List.length_append, List.length_cons] at hlen
  refine ⟨⟨l₁.length, by omega⟩, ?_, ?_⟩
  · have hget := congrArg (fun l ↦ l[l₁.length]?) h_eq
    simp only [RawWalk.toList_def, List.getElem?_ofFn, show l₁.length < w.1 + 1 by omega,
      ↓reduceDIte, List.getElem?_append_right (le_refl _), Nat.sub_self,
      List.getElem?_cons_zero, Option.some.injEq] at hget
    exact hget
  · have hget := congrArg (fun l ↦ l[l₁.length + 1]?) h_eq
    have hle : l₁.length ≤ l₁.length + 1 := Nat.le_succ _
    simp only [RawWalk.toList_def, List.getElem?_ofFn, show l₁.length + 1 < w.1 + 1 by omega,
      ↓reduceDIte, List.getElem?_append_right hle, Nat.add_sub_cancel_left,
      List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hget
    exact hget

private lemma terminatePrefixAux_eq_cons_cons_imp {C : Type*} [DecidableEq C]
    (l : List C) {u v : C} {t : List C} (h : terminatePrefixAux [] l = u :: v :: t) :
    ∃ l₂, l = u :: v :: l₂ := by
  cases l with
  | nil => simp at h
  | cons a xs =>
    simp only [terminatePrefixAux_cons, List.not_mem_nil, ↓reduceIte, List.cons.injEq] at h
    rcases h with ⟨rfl, hxs⟩
    cases xs with
    | nil => simp at hxs
    | cons b ys =>
      simp only [terminatePrefixAux_cons, List.mem_singleton] at hxs
      by_cases hba : b = a
      · simp [hba] at hxs
      · simp only [hba, ↓reduceIte, List.cons.injEq] at hxs
        exact ⟨ys, by rw [hxs.1]⟩

private lemma exists_first_split {α : Type*} (l : List α) (x : α) (hx : x ∈ l) :
    ∃ l₁ l₂, l = l₁ ++ x :: l₂ ∧ x ∉ l₁ := by
  classical
  induction l with
  | nil => simp at hx
  | cons a t ih =>
    by_cases hxa : x = a
    · subst hxa
      exact ⟨[], t, rfl, by simp⟩
    · have hxt : x ∈ t := (List.mem_cons.mp hx).resolve_left hxa
      obtain ⟨l₁, l₂, ht, hnot⟩ := ih hxt
      refine ⟨a :: l₁, l₂, by simp [ht], ?_⟩
      simp [hxa, hnot]

private lemma exists_zero_one_step_of_keepFirst {w : RawWalk (Fin 3)}
    (hkf : keepFirstList w.toList = [0, 1, 2]) :
    ∃ t : Fin w.1, w.2 t.castSucc = 0 ∧ w.2 t.succ = 1 := by
  have h1_mem : (1 : Fin 3) ∈ w.toList := by
    rw [← mem_keepFirstList_iff, hkf]; decide
  have hhead : w.toList.head? = some 0 := by
    rw [← keepFirstList_head?, hkf]; rfl
  obtain ⟨l₁, l₂, hsplit, h1_not_l₁⟩ := exists_first_split w.toList 1 h1_mem
  have hl₁_ne : l₁ ≠ [] := by
    intro hemp
    rw [hemp, List.nil_append] at hsplit
    rw [hsplit] at hhead
    simp at hhead
  obtain ⟨p, u, hp⟩ := List.eq_nil_or_concat l₁ |>.resolve_left hl₁_ne
  rw [List.concat_eq_append] at hp
  have hu1 : u ≠ 1 := fun hu ↦ h1_not_l₁ (by simp [hp, hu])
  have hu2 : u ≠ 2 := by
    intro hu2
    subst hu2
    have h1_not_p : (1 : Fin 3) ∉ p := fun h ↦ h1_not_l₁ (by simp [hp, h])
    have hbefore : ∃ a b c, w.toList = a ++ (2 : Fin 3) :: b ++ (1 : Fin 3) :: c ∧
        (1 : Fin 3) ∉ a :=
      ⟨p, [], l₂, by simpa [hp, List.append_assoc] using hsplit, h1_not_p⟩
    obtain ⟨m₁, m₂, m₃, hm⟩ :=
      list_before_of_mem_keepFirstAux (by decide) [] w.toList (by simp) (by simp) hbefore
    rw [keepFirstList_def, hm] at hkf
    cases m₁ with
    | nil => simp at hkf
    | cons a m₁' =>
      cases m₁' with
      | nil => simp at hkf
      | cons b m₁'' =>
        cases m₁'' with
        | nil => simp at hkf
        | cons c m₁''' => simp at hkf
  have hu0 : u = 0 := by fin_cases u <;> simp_all
  subst hu0
  exact exists_step_of_list_adj ⟨p, l₂, by simpa [hp, List.append_assoc] using hsplit⟩

private lemma exists_rawWalk_pos_of_fiber_pos {C : Type*} [Fintype C] [DecidableEq C]
    {M : Matrix (Option C) (Option C) ℝ} (hstoch : ProbabilityTheory.IsStochasticMatrix M)
    (φ : RawWalk C → NonemptyBallot C) {σ : NonemptyBallot C}
    (hpos : 0 < ∑' w : RawWalk C, if φ w = σ then rawWalkWeight M w else 0) :
    ∃ w : RawWalk C, φ w = σ ∧ 0 < rawWalkWeight M w := by
  by_contra hall; push Not at hall
  have hz : ∀ w : RawWalk C, (if φ w = σ then rawWalkWeight M w else 0) = 0 := fun w ↦ by
    split_ifs with hw
    · exact le_antisymm (hall w hw) (rawWalkWeight_nonneg hstoch.1 w)
    · rfl
  simp_rw [hz, tsum_zero] at hpos; exact lt_irrefl 0 hpos

private lemma rawWalkWeight_fin_cons {C : Type*} {M : Matrix (Option C) (Option C) ℝ}
    (c : C) {k : ℕ} (f : Fin (k + 1) → C) :
    rawWalkWeight M ⟨k + 1, Fin.cons c f⟩ =
      M none (some c) * M (some c) (some (f 0)) *
        (∏ t : Fin k, M (some (f t.castSucc)) (some (f t.succ))) *
        M (some (f ⟨k, Nat.lt_succ_self k⟩)) none := by
  rw [rawWalkWeight_def, Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.castSucc_zero, Fin.succ_zero_eq_one, Fin.cons_one,
    Fin.castSucc_succ, Fin.cons_succ]
  rw [show (⟨k + 1, Nat.lt_succ_self (k + 1)⟩ : Fin (k + 2)) =
    (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)).succ from rfl, Fin.cons_succ]
  ring

private lemma rawWalkWeight_cons_pos {C : Type*} {M : Matrix (Option C) (Option C) ℝ}
    (hnn : ∀ x y, 0 ≤ M x y) {c : C} (hc : 0 < M none (some c))
    {w : RawWalk C} (hw : 0 < rawWalkWeight M w) (hcw : 0 < M (some c) (some (w.2 0))) :
    0 < rawWalkWeight M ⟨w.1 + 1, Fin.cons c w.2⟩ := by
  rw [rawWalkWeight_fin_cons]
  have htail : 0 < (∏ t : Fin w.1, M (some (w.2 t.castSucc)) (some (w.2 t.succ))) *
      M (some (w.2 ⟨w.1, Nat.lt_succ_self w.1⟩)) none := by
    by_contra! hle
    rw [rawWalkWeight_def, mul_assoc] at hw
    linarith [mul_nonpos_of_nonneg_of_nonpos (hnn none (some (w.2 0))) hle]
  simpa [mul_assoc] using mul_pos hc (mul_pos hcw htail)

private lemma rawWalkWeight_head_pos {C : Type*} {M : Matrix (Option C) (Option C) ℝ}
    (hnn : ∀ x y, 0 ≤ M x y) {w : RawWalk C} (hw : 0 < rawWalkWeight M w) :
    0 < M none (some (w.2 0)) := by
  by_contra! hle
  rw [rawWalkWeight_def, le_antisymm hle (hnn _ _), zero_mul, zero_mul] at hw
  exact lt_irrefl 0 hw

private lemma rawWalkWeight_last_pos {C : Type*} {M : Matrix (Option C) (Option C) ℝ}
    (hnn : ∀ x y, 0 ≤ M x y) {w : RawWalk C} (hw : 0 < rawWalkWeight M w) :
    0 < M (some (w.2 ⟨w.1, Nat.lt_succ_self w.1⟩)) none := by
  by_contra! hle
  rw [rawWalkWeight_def, le_antisymm hle (hnn _ _), mul_zero] at hw
  exact lt_irrefl 0 hw

private lemma keepFirstAux_seen_congr_pair_step {C : Type*} [DecidableEq C] {s₁ s₂ : List C}
    (hs : ∀ y, y ∈ s₁ ↔ y ∈ s₂) : ∀ l, keepFirstAux s₁ l = keepFirstAux s₂ l
  | [] => by simp
  | b :: t => by
    simp only [keepFirstAux_cons, hs b]
    split_ifs
    · exact keepFirstAux_seen_congr_pair_step hs t
    · exact congrArg (b :: ·) (keepFirstAux_seen_congr_pair_step (fun y ↦ by simp [hs y]) t)

private lemma keepFirstAux_cons_seen_of_not_mem {C : Type*} [DecidableEq C]
    {x : C} (seen : List C) : ∀ {l : List C}, x ∉ l →
      keepFirstAux (x :: seen) l = keepFirstAux seen l
  | [], _ => by simp
  | a :: t, hx => by
    have hxa : a ≠ x := fun h ↦ hx (h ▸ List.mem_cons_self ..)
    have hxt : x ∉ t := fun h ↦ hx (List.mem_cons_of_mem a h)
    simp only [keepFirstAux_cons, List.mem_cons, hxa, false_or]
    split_ifs with ha
    · exact keepFirstAux_cons_seen_of_not_mem seen hxt
    · rw [keepFirstAux_seen_congr_pair_step (s₂ := x :: a :: seen)
          (fun y ↦ by simp [or_left_comm]) t,
        keepFirstAux_cons_seen_of_not_mem (a :: seen) hxt]

private lemma walk_zero_eq_of_head? {C : Type*} {w : RawWalk C} {c : C}
    (h : w.toList.head? = some c) : w.2 0 = c := by
  rw [RawWalk.toList_def, List.head?_eq_getElem?, List.getElem?_ofFn] at h
  simpa using h

/-- **Unachievable ballot distributions** (`sec:iteration_dynamics`, L987–989):
`unachievableBallotDist` has positive mentions on `Fin 3`, yet for every random-walk generation
rule `R ∈ {.terminate, .keepFirst, .lerw, .sarw}` and every row-stochastic matrix `M` with
`M none none = 0`, `genBallotDist R M ≠ unachievableBallotDist`. -/
theorem unachievable_ballotDist_example (R : GenerationRule) (hR : IsWalkRule R)
    (M : Matrix (Option (Fin 3)) (Option (Fin 3)) ℝ)
    (hstoch : ProbabilityTheory.IsStochasticMatrix M) (hstar : M none none = 0) :
    genBallotDist R M ≠ unachievableBallotDist := by
  intro heq
  have h012_pos : 0 < (genBallotDist R M b3_012).toReal := by
    rw [heq, unachievableBallotDist_toReal]; simp
  have h1_pos : 0 < (genBallotDist R M b3_1).toReal := by
    rw [heq, unachievableBallotDist_toReal]; simp
  have h01_zero : (genBallotDist R M b3_01).toReal = 0 := by
    rw [heq, unachievableBallotDist_toReal]
    have hne1 : b3_01 ≠ b3_012 := by decide
    have hne2 : b3_01 ≠ b3_1 := by decide
    simp [hne1, hne2]
  rcases hR with rfl | rfl | rfl | rfl
  · have hprob := genBallotDist_terminate_toReal_of_zero hstoch.1 h01_zero
    rw [hprob, terminateBallotProb_def] at h012_pos h1_pos h01_zero
    obtain ⟨w₀, hw₀_eq, hw₀_pos⟩ := exists_rawWalk_pos_of_fiber_pos hstoch terminateWalk h012_pos
    have hpre₀ : terminatePrefixAux [] w₀.toList = [0, 1, 2] := by
      simpa [terminatePrefix_def, b3_012] using congrArg Subtype.val hw₀_eq
    obtain ⟨l₂, hl₂⟩ := terminatePrefixAux_eq_cons_cons_imp w₀.toList hpre₀
    obtain ⟨t, ht0, ht1⟩ := exists_step_of_list_adj ⟨[], l₂, hl₂⟩
    have hw₀_head : w₀.2 0 = 0 :=
      walk_zero_eq_of_head? (by have hh := congrArg List.head? hl₂; simpa using hh)
    have h0_pos : 0 < M none (some 0) := hw₀_head ▸ rawWalkWeight_head_pos hstoch.1 hw₀_pos
    have h01_pos : 0 < M (some 0) (some 1) := by
      by_contra! hle
      have h0 := rawWalkWeight_zero_of_step_zero (M := M) t
        (by rw [ht0, ht1, le_antisymm hle (hstoch.1 _ _)])
      linarith
    obtain ⟨w₁, hw₁_eq, hw₁_pos⟩ := exists_rawWalk_pos_of_fiber_pos hstoch terminateWalk h1_pos
    have hw₁_head : w₁.2 0 = 1 := by
      have hh : w₁.toList.head? = (terminateWalk w₁).1.head? := by
        simp [coe_terminateWalk, terminatePrefix_head?]
      rw [hw₁_eq] at hh
      exact walk_zero_eq_of_head? (by simpa [b3_1] using hh)
    let w₀₁ : RawWalk (Fin 3) := ⟨w₁.1 + 1, Fin.cons 0 w₁.2⟩
    have hw₀₁_pos : 0 < rawWalkWeight M w₀₁ :=
      rawWalkWeight_cons_pos hstoch.1 h0_pos hw₁_pos (hw₁_head ▸ h01_pos)
    have hw₀₁_eq : terminateWalk w₀₁ = b3_01 := by
      ext1
      have hpre₁ : terminatePrefixAux [] w₁.toList = [1] := by
        simpa [terminatePrefix_def, b3_1] using congrArg Subtype.val hw₁_eq
      obtain ⟨y, xs, hxs⟩ := List.exists_cons_of_ne_nil w₁.toList_ne_nil
      have hhead_xs : w₁.toList.head? = some 1 := by
        rw [RawWalk.toList_def, List.head?_eq_getElem?, List.getElem?_ofFn]; simp [hw₁_head]
      rw [hxs, List.head?_cons, Option.some.injEq] at hhead_xs
      subst hhead_xs
      rw [hxs, terminatePrefixAux_cons] at hpre₁
      simp only [List.not_mem_nil, ↓reduceIte, List.cons.injEq, true_and] at hpre₁
      have htail0 : terminatePrefixAux [1, 0] xs = [] := by
        cases xs with
        | nil => simp
        | cons y ys =>
          simp only [terminatePrefixAux_cons, List.mem_singleton] at hpre₁
          split_ifs at hpre₁ with hy1
          simp [hy1, terminatePrefixAux_cons]
      rw [coe_terminateWalk, terminatePrefix_def, show w₀₁.toList = 0 :: w₁.toList from by
        rw [RawWalk.toList_def, List.ofFn_succ, RawWalk.toList_def]; rfl, hxs,
        terminatePrefixAux_cons]
      simp [htail0, b3_01]
    have hle := rawWalkWeight_le_tsum_fiber hstoch terminateWalk w₀₁
    rw [hw₀₁_eq] at hle
    linarith
  · have hprob := genBallotDist_keepFirst_toReal_of_zero hstoch.1 h01_zero
    rw [hprob, keepFirstBallotProb_def] at h012_pos h1_pos h01_zero
    obtain ⟨w₀, hw₀_eq, hw₀_pos⟩ := exists_rawWalk_pos_of_fiber_pos hstoch keepFirstWalk h012_pos
    have hkf₀ : keepFirstList w₀.toList = [0, 1, 2] := by
      simpa [b3_012] using congrArg Subtype.val hw₀_eq
    obtain ⟨t, ht0, ht1⟩ := exists_zero_one_step_of_keepFirst hkf₀
    have hw₀_head : w₀.2 0 = 0 := by
      have hh : w₀.toList.head? = (keepFirstWalk w₀).1.head? := by
        simp [coe_keepFirstWalk, keepFirstList_head?]
      rw [hw₀_eq] at hh
      exact walk_zero_eq_of_head? (by simpa [b3_012] using hh)
    have h0_pos : 0 < M none (some 0) := hw₀_head ▸ rawWalkWeight_head_pos hstoch.1 hw₀_pos
    have h01_pos : 0 < M (some 0) (some 1) := by
      by_contra! hle
      have h0 := rawWalkWeight_zero_of_step_zero (M := M) t
        (by rw [ht0, ht1, le_antisymm hle (hstoch.1 _ _)])
      linarith
    obtain ⟨w₁, hw₁_eq, hw₁_pos⟩ := exists_rawWalk_pos_of_fiber_pos hstoch keepFirstWalk h1_pos
    have hw₁_head : w₁.2 0 = 1 := by
      have hh : w₁.toList.head? = (keepFirstWalk w₁).1.head? := by
        simp [coe_keepFirstWalk, keepFirstList_head?]
      rw [hw₁_eq] at hh
      exact walk_zero_eq_of_head? (by simpa [b3_1] using hh)
    let w₀₁ : RawWalk (Fin 3) := ⟨w₁.1 + 1, Fin.cons 0 w₁.2⟩
    have hw₀₁_pos : 0 < rawWalkWeight M w₀₁ :=
      rawWalkWeight_cons_pos hstoch.1 h0_pos hw₁_pos (hw₁_head ▸ h01_pos)
    have h0_not_w1 : (0 : Fin 3) ∉ w₁.toList := fun hm ↦ by
      have hmem := (mem_keepFirstList_iff w₁.toList 0).mpr hm
      rw [show keepFirstList w₁.toList = [1] from by
        simpa [b3_1] using congrArg Subtype.val hw₁_eq] at hmem
      simp at hmem
    have hw₀₁_eq : keepFirstWalk w₀₁ = b3_01 := by
      ext1
      rw [coe_keepFirstWalk, keepFirstList_def, show w₀₁.toList = 0 :: w₁.toList from by
        rw [RawWalk.toList_def, List.ofFn_succ, RawWalk.toList_def]; rfl,
        keepFirstAux_cons, ite_eq_right_iff.mpr (by simp),
        keepFirstAux_cons_seen_of_not_mem [] h0_not_w1]
      simpa [coe_keepFirstWalk, keepFirstList_def, b3_1, b3_01] using
        congrArg (0 :: ·) (congrArg Subtype.val hw₁_eq)
    have hle := rawWalkWeight_le_tsum_fiber hstoch keepFirstWalk w₀₁
    rw [hw₀₁_eq] at hle
    linarith
  · have hprob := genBallotDist_lerw_toReal_of_zero hstoch.1 h01_zero
    rw [hprob, lerwBallotProb_def] at h012_pos h1_pos h01_zero
    obtain ⟨w₀, hw₀_eq, hw₀_pos⟩ := exists_rawWalk_pos_of_fiber_pos hstoch lerwWalk h012_pos
    have hw₀_head : w₀.2 0 = 0 := by
      have hh : w₀.toList.head? = (lerwWalk w₀).1.head? := by
        simp [coe_lerwWalk, List.head?_loopErase]
      rw [hw₀_eq] at hh
      exact walk_zero_eq_of_head? (by simpa [b3_012] using hh)
    have h0_pos : 0 < M none (some 0) := hw₀_head ▸ rawWalkWeight_head_pos hstoch.1 hw₀_pos
    have hw₀_chain : w₀.toList.IsChain (fun a b ↦ 0 < M (some a) (some b)) := by
      rw [List.isChain_iff_getElem]; intro j hj
      have hj' : j < w₀.1 := by simpa [RawWalk.length_toList] using hj
      have h1 : w₀.toList[j]'(by omega) = w₀.2 ⟨j, by omega⟩ := by
        simp only [RawWalk.toList_def, List.getElem_ofFn]
      have h2 : w₀.toList[j + 1]'hj = w₀.2 ⟨j + 1, by omega⟩ := by
        simp only [RawWalk.toList_def, List.getElem_ofFn]
      rw [h1, h2]
      by_contra! hle
      have h0 := rawWalkWeight_zero_of_step_zero (M := M) ⟨j, hj'⟩
        (le_antisymm hle (hstoch.1 _ _))
      linarith
    have h01_pos : 0 < M (some 0) (some 1) := by
      have hce := List.isChain_loopErase hw₀_chain
      rw [show w₀.toList.loopErase = [0, 1, 2] from by
        simpa [b3_012] using congrArg Subtype.val hw₀_eq] at hce
      exact (List.isChain_cons_cons.mp hce).1
    obtain ⟨w₁, hw₁_eq, hw₁_pos⟩ := exists_rawWalk_pos_of_fiber_pos hstoch lerwWalk h1_pos
    have hw₁_last : w₁.2 ⟨w₁.1, Nat.lt_succ_self w₁.1⟩ = 1 := by
      have hg : w₁.toList.getLast? = some 1 := by
        rw [← List.getLast?_loopErase]
        simpa [b3_1] using congrArg (List.getLast? ∘ Subtype.val) hw₁_eq
      rw [RawWalk.toList_def, List.getLast?_eq_getElem?, List.getElem?_ofFn] at hg
      simpa using hg
    have h1_stop : 0 < M (some 1) none := hw₁_last ▸ rawWalkWeight_last_pos hstoch.1 hw₁_pos
    let w01 : RawWalk (Fin 3) := ⟨1, ![0, 1]⟩
    have hw01 : 0 < rawWalkWeight M w01 := by
      rw [rawWalkWeight_def, Fin.prod_univ_one]
      have h0 : w01.2 0 = 0 := rfl
      have hc : w01.2 (0 : Fin 1).castSucc = 0 := rfl
      have hs : w01.2 (0 : Fin 1).succ = 1 := rfl
      have hl : w01.2 ⟨w01.1, Nat.lt_succ_self w01.1⟩ = 1 := rfl
      rw [h0, hc, hs, hl]
      exact mul_pos (mul_pos h0_pos h01_pos) h1_stop
    have hle := rawWalkWeight_le_tsum_fiber hstoch lerwWalk w01
    have hw01_eq : lerwWalk w01 = b3_01 := by
      ext1
      have hl : w01.toList = ([0, 1] : List (Fin 3)) := by simp [RawWalk.toList_def, w01]
      rw [coe_lerwWalk, hl, List.Nodup.loopErase_eq (by decide)]; rfl
    rw [hw01_eq] at hle
    linarith
  · rw [genBallotDist_sarw_toReal hstoch hstar, sarwBallotProb_def] at h012_pos h1_pos h01_zero
    dsimp only [b3_012, b3_1, b3_01] at h012_pos h1_pos h01_zero
    have hrow0 := hstoch.2 none
    rw [Fintype.sum_option, hstar, zero_add] at hrow0
    have hm0 : sarwAvailMass M none ∅ = 1 := by simp [sarwAvailMass_def, hstar, hrow0]
    have h10 : (1 : Fin 3) ≠ 0 := by decide
    have h201 : (2 : Fin 3) ∉ ({1, 0} : Finset (Fin 3)) := by decide
    simp only [sarwAux_cons, sarwAux_nil, Finset.notMem_empty, ↓reduceIte,
      Finset.mem_singleton, hm0, div_one, insert_empty_eq, h10, h201]
      at h012_pos h1_pos h01_zero
    have h0_pos : 0 < M none (some 0) := by
      by_contra! hle
      rw [le_antisymm hle (hstoch.1 _ _), zero_mul] at h012_pos; exact lt_irrefl 0 h012_pos
    have h01_pos : 0 < M (some 0) (some 1) := by
      by_contra! hle
      rw [le_antisymm hle (hstoch.1 _ _), zero_div, zero_mul, mul_zero] at h012_pos
      exact lt_irrefl 0 h012_pos
    have h12_pos : 0 < M (some 1) (some 2) := by
      by_contra! hle
      rw [le_antisymm hle (hstoch.1 _ _), zero_div, zero_mul, mul_zero, mul_zero] at h012_pos
      exact lt_irrefl 0 h012_pos
    have hm1_1 : 0 < sarwAvailMass M (some 1) {1} := by
      rw [sarwAvailMass_def]
      have hle : M (some 1) (some 2) ≤ ∑ c ∈ Finset.univ \ {1}, M (some 1) (some c) :=
        Finset.single_le_sum (fun c _ ↦ hstoch.1 (some 1) (some c))
          (Finset.mem_sdiff.mpr ⟨Finset.mem_univ (2 : Fin 3), by decide⟩)
      linarith [hstoch.1 (some 1) none]
    have h1_stop : 0 < M (some 1) none := by
      by_contra! hle
      have h0 : M (some 1) none = 0 := le_antisymm hle (hstoch.1 _ _)
      rw [h0, zero_div, ite_eq_right_iff.mpr (fun h ↦ absurd h hm1_1.ne'), mul_zero] at h1_pos
      exact lt_irrefl 0 h1_pos
    have hm1 : 0 < sarwAvailMass M (some 0) {0} := by
      rw [sarwAvailMass_def]
      have hle : M (some 0) (some 1) ≤ ∑ c ∈ Finset.univ \ {0}, M (some 0) (some c) :=
        Finset.single_le_sum (fun c _ ↦ hstoch.1 (some 0) (some c))
          (Finset.mem_sdiff.mpr ⟨Finset.mem_univ (1 : Fin 3), by decide⟩)
      linarith [hstoch.1 (some 0) none]
    have hm2 : 0 < sarwAvailMass M (some 1) {1, 0} := by
      rw [sarwAvailMass_def]
      have hnn : 0 ≤ ∑ c ∈ Finset.univ \ {1, 0}, M (some 1) (some c) :=
        Finset.sum_nonneg fun c _ ↦ hstoch.1 (some 1) (some c)
      linarith
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hm2.ne')] at h01_zero
    have hpos_01 : 0 < M none (some 0) * ((M (some 0) (some 1) / sarwAvailMass M (some 0) {0}) *
        (M (some 1) none / sarwAvailMass M (some 1) {1, 0})) :=
      mul_pos h0_pos (mul_pos (div_pos h01_pos hm1) (div_pos h1_stop hm2))
    linarith

end UnachievableExample

section AcyclicClosure

variable {C : Type*}

/-- Every diagonal entry of `distSuccessionMatrix ν` is `0`. -/
lemma distSuccessionMatrix_diag [Fintype C] [DecidableEq C] (ν : BallotDist C) (x : Option C) :
    distSuccessionMatrix ν x x = 0 := by
  rw [distSuccessionMatrix_apply, distPairFreq_def]
  have hz : (∑ σ : NonemptyBallot C, if HasAdj σ x x then (ν σ).toReal else 0) = 0 :=
    Finset.sum_eq_zero fun σ _ ↦ by simp [not_hasAdj_self σ x]
  rw [hz, zero_div]

/-- Every diagonal entry of `iterateSuccession R M` is `0`. -/
lemma iterateSuccession_diag [Fintype C] [DecidableEq C] [Nonempty C]
    (R : GenerationRule) (M : Matrix (Option C) (Option C) ℝ) (x : Option C) :
    iterateSuccession R M x x = 0 := by
  rw [iterateSuccession_def]
  exact distSuccessionMatrix_diag _ x

private lemma hasCandidateCycle_of_walk_dup' {M : Matrix (Option C) (Option C) ℝ}
    {n : ℕ} (w : Fin (n + 1) → C)
    (hw : ∀ t : Fin n, 0 < M (some (w t.castSucc)) (some (w t.succ)))
    {a b : Fin (n + 1)} (hab : a < b) (hwab : w a = w b) :
    HasCandidateCycle M := by
  have hab_nat : a.1 < b.1 := hab
  let d : ℕ := b.1 - a.1 - 1
  have hd_eq : a.1 + (d + 1) = b.1 := by omega
  let γ : Fin (d + 1) → C := fun t ↦ w ⟨a.1 + t.1, by omega⟩
  rw [hasCandidateCycle_iff]
  refine ⟨w a, ?_⟩
  rw [hasCandidateCycleThrough_iff]
  refine ⟨d, γ, rfl, fun t ↦ hw ⟨a.1 + t.1, by omega⟩, ?_⟩
  have hsucc_eq : (⟨a.1 + d, by omega⟩ : Fin n).succ = b := by
    ext
    dsimp [Fin.succ]
    omega
  have hstep := hw ⟨a.1 + d, by omega⟩
  rw [hsucc_eq, ← hwab] at hstep
  exact hstep

/-- Under an acyclic nonnegative matrix `M`, any raw walk with positive weight is duplicate-free. -/
private lemma nodup_of_rawWalkWeight_pos_of_isAcyclic {M : Matrix (Option C) (Option C) ℝ}
    (hnn : ∀ x y, 0 ≤ M x y) (hacyc : IsAcyclicMatrix M) {w : RawWalk C}
    (hw : 0 < rawWalkWeight M w) : w.toList.Nodup := by
  rw [isAcyclicMatrix_iff] at hacyc
  rw [RawWalk.toList_def, List.nodup_ofFn]
  intro a b hab
  by_contra hne
  have hstep : ∀ t : Fin w.1, 0 < M (some (w.2 t.castSucc)) (some (w.2 t.succ)) := by
    intro t
    by_contra! hle
    have h0 : M (some (w.2 t.castSucc)) (some (w.2 t.succ)) = 0 := le_antisymm hle (hnn _ _)
    linarith [rawWalkWeight_zero_of_step_zero t h0]
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · exact hacyc (hasCandidateCycle_of_walk_dup' w.2 hstep hlt hab)
  · exact hne rfl
  · exact hacyc (hasCandidateCycle_of_walk_dup' w.2 hstep hgt hab.symm)

private def sarwTailWeight (M : Matrix (Option C) (Option C) ℝ) (x : Option C) : List C → ℝ
  | [] => M x none
  | y :: ys => M x (some y) * sarwTailWeight M (some y) ys

private lemma sarwTailWeight_ofFn (M : Matrix (Option C) (Option C) ℝ) :
    ∀ (x : Option C) (k : ℕ) (f : Fin (k + 1) → C),
      sarwTailWeight M x (List.ofFn f) =
        M x (some (f 0)) *
          (∏ t : Fin k, M (some (f t.castSucc)) (some (f t.succ))) *
          M (some (f ⟨k, Nat.lt_succ_self k⟩)) none
  | x, 0, f => by
    simp [sarwTailWeight]
  | x, k + 1, f => by
    rw [List.ofFn_succ, sarwTailWeight, sarwTailWeight_ofFn M (some (f 0)) k (fun i ↦ f i.succ),
      Fin.prod_univ_succ]
    have hlast : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)).succ =
        (⟨k + 1, Nat.lt_succ_self (k + 1)⟩ : Fin (k + 2)) :=
      Fin.ext (by simp)
    simp only [Fin.castSucc_succ, Fin.succ_zero_eq_one, Fin.castSucc_zero, hlast]
    ring

private lemma sarwTailWeight_eq_rawWalkWeight (M : Matrix (Option C) (Option C) ℝ)
    (σ : NonemptyBallot C) :
    sarwTailWeight M none σ.1 = rawWalkWeight M (rawWalkOfBallot σ) := by
  have h1 : (rawWalkOfBallot σ).toList = σ.1 := toList_rawWalkOfBallot σ
  rw [← h1, RawWalk.toList_def, sarwTailWeight_ofFn, rawWalkWeight_def]

private lemma transGen_of_hasCandidateCycle' {M : Matrix (Option C) (Option C) ℝ}
    {edge : C → C → Prop} (hedge : ∀ i j : C, edge i j ↔ 0 < M (some i) (some j))
    (hcyc : HasCandidateCycle M) :
    ∃ x : C, Relation.TransGen edge x x := by
  rw [hasCandidateCycle_iff] at hcyc
  obtain ⟨i, hcyci⟩ := hcyc
  rw [hasCandidateCycleThrough_iff] at hcyci
  obtain ⟨k, γ, _, hγstep, hγclose⟩ := hcyci
  have hreach : ∀ m (hm : m ≤ k),
      Relation.ReflTransGen edge (γ 0) (γ ⟨m, Nat.lt_succ_of_le hm⟩) := by
    intro m
    induction m with
    | zero => intro _; exact Relation.ReflTransGen.refl
    | succ m ih =>
      intro hm
      have hm' : m ≤ k := Nat.le_of_succ_le hm
      exact Relation.ReflTransGen.tail (ih hm') ((hedge _ _).mpr (hγstep ⟨m, hm⟩))
  exact ⟨γ 0, Relation.TransGen.tail' (hreach k le_rfl) ((hedge _ _).mpr hγclose)⟩

private lemma hasCandidateCycle_of_transGen_self' {M : Matrix (Option C) (Option C) ℝ}
    {edge : C → C → Prop} (hedge : ∀ i j : C, edge i j ↔ 0 < M (some i) (some j))
    {x : C} (hx : Relation.TransGen edge x x) :
    HasCandidateCycle M := by
  have hex : ∀ u v : C, Relation.TransGen edge u v →
      ∃ (k : ℕ) (γ : Fin (k + 1) → C),
        γ 0 = u ∧ γ ⟨k, Nat.lt_succ_self k⟩ = v ∧
        ∀ t : Fin k, 0 < M (some (γ t.castSucc)) (some (γ t.succ)) := by
    intro u v huv
    induction huv using Relation.TransGen.head_induction_on with
    | @single a ha =>
      refine ⟨1, ![a, v], rfl, rfl, fun t ↦ ?_⟩
      fin_cases t
      exact (hedge a v).mp ha
    | @head a b h_ab hbc ih =>
      obtain ⟨k, γ, hγ0, hγk, hγstep⟩ := ih
      refine ⟨k + 1, Fin.cons a γ, rfl, ?_, fun t ↦ ?_⟩
      · rw [show (⟨k + 1, Nat.lt_succ_self (k + 1)⟩ : Fin (k + 2)) =
          Fin.succ ⟨k, Nat.lt_succ_self k⟩ from rfl, Fin.cons_succ]
        exact hγk
      · refine Fin.cases ?_ ?_ t
        · simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.succ_zero_eq_one, Fin.cons_one]
          rw [hγ0]; exact (hedge a b).mp h_ab
        · intro s
          simp only [Fin.castSucc_succ, Fin.cons_succ]
          exact hγstep s
  cases hx with
  | single hx1 =>
    rw [hasCandidateCycle_iff]
    refine ⟨x, ?_⟩
    rw [hasCandidateCycleThrough_iff]
    exact ⟨0, fun _ ↦ x, rfl, fun t ↦ Fin.elim0 t, (hedge x x).mp hx1⟩
  | tail hxb hbx =>
    obtain ⟨k, γ, hγ0, hγk, hγstep⟩ := hex x _ hxb
    rw [hasCandidateCycle_iff]
    refine ⟨x, ?_⟩
    rw [hasCandidateCycleThrough_iff]
    refine ⟨k, γ, hγ0, hγstep, ?_⟩
    rw [hγ0, hγk]; exact (hedge _ x).mp hbx

private lemma sarwAux_eq_sarwTailWeight_of_isAcyclic [Fintype C] [DecidableEq C]
    {M : Matrix (Option C) (Option C) ℝ}
    (hstoch : ProbabilityTheory.IsStochasticMatrix M)
    (hacyc : IsAcyclicMatrix M) :
    ∀ (l : List C) (x : Option C) (V : Finset C),
      (x = none ∧ V = ∅ ∧ M none none = 0) ∨
        (∃ i ∈ V, x = some i ∧
          ∀ v ∈ V, Relation.ReflTransGen (fun a b ↦ 0 < M (some a) (some b)) v i) →
      (∀ c ∈ l, c ∉ V) → l.Nodup →
      sarwAux M x V l = sarwTailWeight M x l := by
  intro l
  induction l with
  | nil =>
    intro x V hstate _ _
    simp only [sarwAux_nil, sarwTailWeight]
    have hmass1 : sarwAvailMass M x V = 1 := by
      rcases hstate with ⟨rfl, rfl, hstar⟩ | ⟨i, hiV, rfl, hreach⟩
      · have hrow := hstoch.2 none
        rw [Fintype.sum_option, hstar, zero_add] at hrow
        simp [sarwAvailMass_def, hstar, hrow]
      · have hzeroV : ∀ v ∈ V, M (some i) (some v) = 0 := by
          intro v hv
          by_contra hne
          have hpos : 0 < M (some i) (some v) := lt_of_le_of_ne (hstoch.1 _ _) (Ne.symm hne)
          have htg : Relation.TransGen (fun a b ↦ 0 < M (some a) (some b)) i i :=
            Relation.TransGen.head' hpos (hreach v hv)
          exact (isAcyclicMatrix_iff M).mp hacyc
            (hasCandidateCycle_of_transGen_self' (fun _ _ ↦ Iff.rfl) htg)
        have hsum_eq : ∑ c ∈ Finset.univ \ V, M (some i) (some c) =
            ∑ c : C, M (some i) (some c) := by
          rw [← Finset.sum_sdiff (Finset.subset_univ V)]
          have hz : ∑ c ∈ V, M (some i) (some c) = 0 := Finset.sum_eq_zero hzeroV
          rw [hz, add_zero]
        have hrow := hstoch.2 (some i)
        rw [Fintype.sum_option] at hrow
        rw [sarwAvailMass_def, hsum_eq, hrow]
    simp [hmass1]
  | cons y ys ih =>
    intro x V hstate hdisj hnodup
    have hyV : y ∉ V := hdisj y (List.mem_cons_self ..)
    simp only [sarwAux_cons, hyV, ↓reduceIte, sarwTailWeight]
    have hmass1 : sarwAvailMass M x V = 1 := by
      rcases hstate with ⟨rfl, rfl, hstar⟩ | ⟨i, hiV, rfl, hreach⟩
      · have hrow := hstoch.2 none
        rw [Fintype.sum_option, hstar, zero_add] at hrow
        simp [sarwAvailMass_def, hstar, hrow]
      · have hzeroV : ∀ v ∈ V, M (some i) (some v) = 0 := by
          intro v hv
          by_contra hne
          have hpos : 0 < M (some i) (some v) := lt_of_le_of_ne (hstoch.1 _ _) (Ne.symm hne)
          have htg : Relation.TransGen (fun a b ↦ 0 < M (some a) (some b)) i i :=
            Relation.TransGen.head' hpos (hreach v hv)
          exact (isAcyclicMatrix_iff M).mp hacyc
            (hasCandidateCycle_of_transGen_self' (fun _ _ ↦ Iff.rfl) htg)
        have hsum_eq : ∑ c ∈ Finset.univ \ V, M (some i) (some c) =
            ∑ c : C, M (some i) (some c) := by
          rw [← Finset.sum_sdiff (Finset.subset_univ V)]
          have hz : ∑ c ∈ V, M (some i) (some c) = 0 := Finset.sum_eq_zero hzeroV
          rw [hz, add_zero]
        have hrow := hstoch.2 (some i)
        rw [Fintype.sum_option] at hrow
        rw [sarwAvailMass_def, hsum_eq, hrow]
    rw [hmass1, div_one]
    by_cases hxy0 : M x (some y) = 0
    · simp [hxy0]
    · have hxy_pos : 0 < M x (some y) := lt_of_le_of_ne (hstoch.1 _ _) (Ne.symm hxy0)
      congr 1
      refine ih (some y) (insert y V) (Or.inr ⟨y, Finset.mem_insert_self y V, rfl, ?_⟩) ?_
        (List.nodup_cons.mp hnodup).2
      · intro v hv
        rcases Finset.mem_insert.mp hv with rfl | hvV
        · exact Relation.ReflTransGen.refl
        · rcases hstate with ⟨_, rfl, _⟩ | ⟨i, _, rfl, hreach⟩
          · simp at hvV
          · exact Relation.ReflTransGen.tail (hreach v hvV) hxy_pos
      · intro c hc
        rw [Finset.mem_insert, not_or]
        exact ⟨fun hcy ↦ (List.nodup_cons.mp hnodup).1 (hcy ▸ hc),
          hdisj c (List.mem_cons_of_mem y hc)⟩

private lemma tsum_rawWalkWeight_eq_sum_ballots_of_isAcyclic [Fintype C]
    {M : Matrix (Option C) (Option C) ℝ}
    (g : RawWalk C → ℝ) (hg_zero : ∀ w : RawWalk C, ¬ w.toList.Nodup → g w = 0) :
    (∑' w : RawWalk C, g w * rawWalkWeight M w) =
      ∑ σ : NonemptyBallot C, g (rawWalkOfBallot σ) * rawWalkWeight M (rawWalkOfBallot σ) := by
  classical
  let B : Finset (RawWalk C) :=
    Finset.univ.image (fun σ : NonemptyBallot C ↦ rawWalkOfBallot σ)
  have houtside : ∀ w : RawWalk C, w ∉ B → g w * rawWalkWeight M w = 0 := by
    intro w hwB
    by_cases hnd : w.toList.Nodup
    · exfalso
      apply hwB
      rw [Finset.mem_image]
      refine ⟨⟨w.toList, hnd, w.toList_ne_nil⟩, Finset.mem_univ _, ?_⟩
      exact rawWalkOfBallot_toList_of_nodup w hnd
    · simp [hg_zero w hnd]
  rw [tsum_eq_sum houtside, Finset.sum_image]
  intro σ₁ _ σ₂ _ heq
  have h1 := congrArg RawWalk.toList heq
  simp only [toList_rawWalkOfBallot] at h1
  exact Subtype.ext h1

private noncomputable def openWalkWeight (M : Matrix (Option C) (Option C) ℝ) (k : ℕ)
    (f : Fin (k + 1) → C) : ℝ :=
  M none (some (f 0)) * (∏ t : Fin k, M (some (f t.castSucc)) (some (f t.succ)))

private lemma openWalkWeight_nonneg {M : Matrix (Option C) (Option C) ℝ}
    (hM : ∀ x y, 0 ≤ M x y) (k : ℕ) (f : Fin (k + 1) → C) : 0 ≤ openWalkWeight M k f :=
  mul_nonneg (hM _ _) (Finset.prod_nonneg fun _ _ ↦ hM _ _)

private lemma openWalkWeight_snoc (M : Matrix (Option C) (Option C) ℝ) (k : ℕ)
    (f : Fin (k + 1) → C) (c : C) :
    openWalkWeight M (k + 1) (Fin.snoc f c) =
      openWalkWeight M k f * M (some (f ⟨k, Nat.lt_succ_self k⟩)) (some c) := by
  unfold openWalkWeight
  have h0 : Fin.snoc (α := fun _ ↦ C) f c 0 = f 0 := by simp
  have hcs : ∀ i : Fin (k + 1), Fin.snoc (α := fun _ ↦ C) f c i.castSucc = f i :=
    fun i ↦ by simp
  have hlast : Fin.snoc (α := fun _ ↦ C) f c (Fin.last (k + 1)) = c := by simp
  rw [h0, Fin.prod_univ_castSucc, mul_assoc]
  congr 1
  have hprod : (∏ t : Fin k, M (some (Fin.snoc (α := fun _ ↦ C) f c t.castSucc.castSucc))
      (some (Fin.snoc (α := fun _ ↦ C) f c t.castSucc.succ))) =
      ∏ t : Fin k, M (some (f t.castSucc)) (some (f t.succ)) :=
    Finset.prod_congr rfl fun t _ ↦ by
      rw [hcs t.castSucc, show t.castSucc.succ = t.succ.castSucc from rfl, hcs t.succ]
  rw [hprod]
  congr 1
  rw [hcs (Fin.last k), show (Fin.last k).succ = Fin.last (k + 1) from rfl, hlast]; rfl

private lemma sum_openWalkWeight_zero [Fintype C] (M : Matrix (Option C) (Option C) ℝ) :
    (∑ f : Fin 1 → C, openWalkWeight M 0 f) = ∑ c : C, M none (some c) := by
  rw [← Equiv.sum_comp (Equiv.funUnique (Fin 1) C).symm (openWalkWeight M 0)]
  refine Finset.sum_congr rfl fun c _ ↦ by simp [openWalkWeight]

private lemma sum_openWalkWeight_succ_eq [Fintype C] (M : Matrix (Option C) (Option C) ℝ) (k : ℕ) :
    (∑ f : Fin (k + 2) → C, openWalkWeight M (k + 1) f) =
      ∑ f : Fin (k + 1) → C, openWalkWeight M k f *
        ∑ c : C, M (some (f ⟨k, Nat.lt_succ_self k⟩)) (some c) := by
  rw [← Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (k + 2) ↦ C)) (openWalkWeight M (k + 1)),
    Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  simpa [Fin.snocEquiv_apply] using openWalkWeight_snoc M k f c

private lemma sum_openWalkWeight_succ [Fintype C] {M : Matrix (Option C) (Option C) ℝ}
    (hstoch : ProbabilityTheory.IsStochasticMatrix M) (k : ℕ) :
    (∑ f : Fin (k + 2) → C, openWalkWeight M (k + 1) f) =
      (∑ f : Fin (k + 1) → C, openWalkWeight M k f) -
        ∑ f : Fin (k + 1) → C, rawWalkWeight M ⟨k, f⟩ := by
  rw [sum_openWalkWeight_succ_eq]
  have hinner : ∀ f : Fin (k + 1) → C,
      openWalkWeight M k f * (∑ c : C, M (some (f ⟨k, Nat.lt_succ_self k⟩)) (some c)) =
        openWalkWeight M k f - rawWalkWeight M ⟨k, f⟩ := fun f ↦ by
    have hrow := hstoch.2 (some (f ⟨k, Nat.lt_succ_self k⟩))
    rw [Fintype.sum_option] at hrow
    rw [show (∑ c : C, M (some (f ⟨k, Nat.lt_succ_self k⟩)) (some c)) =
        1 - M (some (f ⟨k, Nat.lt_succ_self k⟩)) none by linarith, mul_sub, mul_one]
    rw [rawWalkWeight_def, openWalkWeight]
  simp_rw [hinner, Finset.sum_sub_distrib]

/-- Under an acyclic row-stochastic matrix with `M none none = 0`, valid ballot walk weights sum
to `1`. -/
lemma sum_rawWalkWeight_ballots_eq_one_of_isAcyclic [Fintype C]
    {M : Matrix (Option C) (Option C) ℝ}
    (hstoch : ProbabilityTheory.IsStochasticMatrix M) (hstar : M none none = 0)
    (hacyc : IsAcyclicMatrix M) :
    ∑ σ : NonemptyBallot C, rawWalkWeight M (rawWalkOfBallot σ) = 1 := by
  classical
  have hlen_zero : ∀ k : ℕ, Fintype.card C ≤ k →
      (∑ f : Fin (k + 1) → C, rawWalkWeight M ⟨k, f⟩) = 0 := by
    intro k hk
    refine Finset.sum_eq_zero fun f _ ↦ ?_
    by_contra hne
    have hpos : 0 < rawWalkWeight M ⟨k, f⟩ := lt_of_le_of_ne (rawWalkWeight_nonneg hstoch.1 _)
      (Ne.symm hne)
    have hnd := nodup_of_rawWalkWeight_pos_of_isAcyclic hstoch.1 hacyc hpos
    rw [RawWalk.toList_def, List.nodup_ofFn] at hnd
    have hcard : Fintype.card C < Fintype.card (Fin (k + 1)) := by simp; omega
    obtain ⟨a, b, hab_ne, hab_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
    exact hab_ne (hnd hab_eq)
  have hsummable : Summable (rawWalkWeight M) := by
    refine (summable_sigma_of_nonneg (rawWalkWeight_nonneg hstoch.1)).mpr
      ⟨fun k ↦ (hasSum_fintype _).summable, ?_⟩
    simp only [tsum_fintype]
    refine summable_of_ne_finset_zero (s := Finset.range (Fintype.card C)) fun k hk ↦ ?_
    rw [Finset.mem_range, not_lt] at hk
    exact hlen_zero k hk
  have hsum1 : ∑' w : RawWalk C, rawWalkWeight M w = 1 := by
    let S : ℕ → ℝ := fun k ↦ ∑ f : Fin (k + 1) → C, openWalkWeight M k f
    let W : ℕ → ℝ := fun k ↦ ∑ f : Fin (k + 1) → C, rawWalkWeight M ⟨k, f⟩
    have hS0 : S 0 = 1 := by
      have hrow := hstoch.2 none; rw [Fintype.sum_option, hstar, zero_add] at hrow
      rw [show S 0 = ∑ c : C, M none (some c) from sum_openWalkWeight_zero M, hrow]
    have hpartial : ∀ N : ℕ, ∑ k ∈ Finset.range N, W k = 1 - S N := fun N ↦ by
      have hW_eq : ∀ k, W k = S k - S (k + 1) := fun k ↦ by
        linarith [sum_openWalkWeight_succ hstoch k]
      simp_rw [hW_eq]; rw [Finset.sum_range_sub' S N, hS0]
    have hS_card : S (Fintype.card C) = 0 := by
      refine Finset.sum_eq_zero fun f _ ↦ ?_
      by_contra hne
      have hpos : 0 < openWalkWeight M (Fintype.card C) f :=
        lt_of_le_of_ne (openWalkWeight_nonneg hstoch.1 _ _) (Ne.symm hne)
      have hstep : ∀ t : Fin (Fintype.card C),
          0 < M (some (f t.castSucc)) (some (f t.succ)) := by
        intro t
        by_contra! hle
        have h0 : M (some (f t.castSucc)) (some (f t.succ)) = 0 := le_antisymm hle (hstoch.1 _ _)
        unfold openWalkWeight at hpos
        have hprod : (∏ s : Fin (Fintype.card C), M (some (f s.castSucc)) (some (f s.succ))) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ t) h0
        simp [hprod] at hpos
      have hcard : Fintype.card C < Fintype.card (Fin (Fintype.card C + 1)) := by simp
      obtain ⟨a, b, hab_ne, hab_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
      rcases lt_trichotomy a b with hlt | rfl | hgt
      · exact (isAcyclicMatrix_iff M).mp hacyc (hasCandidateCycle_of_walk_dup' f hstep hlt hab_eq)
      · exact hab_ne rfl
      · exact (isAcyclicMatrix_iff M).mp hacyc
          (hasCandidateCycle_of_walk_dup' f hstep hgt hab_eq.symm)
    have hsum_range : ∑ k ∈ Finset.range (Fintype.card C), W k = 1 := by
      rw [hpartial, hS_card, sub_zero]
    rw [hsummable.tsum_sigma' (fun k ↦ (hasSum_fintype _).summable)]
    simp only [tsum_fintype]
    rw [tsum_eq_sum (s := Finset.range (Fintype.card C)) (fun k hk ↦ by
      rw [Finset.mem_range, not_lt] at hk; exact hlen_zero k hk)]
    exact hsum_range
  have heq := tsum_rawWalkWeight_eq_sum_ballots_of_isAcyclic (M := M)
    (fun w : RawWalk C ↦ if w.toList.Nodup then (1 : ℝ) else 0) (fun w hnd ↦ by simp [hnd])
  have htsum : (∑' w : RawWalk C,
      (if w.toList.Nodup then (1 : ℝ) else 0) * rawWalkWeight M w) = 1 := by
    calc
      (∑' w : RawWalk C, (if w.toList.Nodup then (1 : ℝ) else 0) * rawWalkWeight M w) =
          ∑' w : RawWalk C, rawWalkWeight M w := by
        refine tsum_congr fun w ↦ ?_
        by_cases hnd : w.toList.Nodup
        · simp [hnd]
        · have hw0 : rawWalkWeight M w = 0 := by
            by_contra hne
            have hpos : 0 < rawWalkWeight M w :=
              lt_of_le_of_ne (rawWalkWeight_nonneg hstoch.1 w) (Ne.symm hne)
            exact hnd (nodup_of_rawWalkWeight_pos_of_isAcyclic hstoch.1 hacyc hpos)
          simp [ite_eq_right_iff.mpr (fun h ↦ absurd h hnd), hw0]
      _ = 1 := hsum1
  have hsum_ballots : (∑ σ : NonemptyBallot C,
      (if (rawWalkOfBallot σ).toList.Nodup then (1 : ℝ) else 0) *
        rawWalkWeight M (rawWalkOfBallot σ)) =
      ∑ σ : NonemptyBallot C, rawWalkWeight M (rawWalkOfBallot σ) := by
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    have hnd : (rawWalkOfBallot σ).toList.Nodup := by
      rw [toList_rawWalkOfBallot]; exact σ.2.1
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hnd h), one_mul]
  linarith [heq, htsum, hsum_ballots]

/-- **Remark `R:closure` (1)** (`sec:iteration_dynamics`, L999): if `M` is acyclic and
row-stochastic with `M none none = 0`, then all four random-walk processing rules
`R ∈ {.terminate, .keepFirst, .lerw, .sarw}` yield the exact same ballot distribution, assigning
probability `rawWalkWeight M (rawWalkOfBallot σ)` to each ballot `σ`. -/
theorem genBallotDist_eq_of_isAcyclic [Fintype C] [DecidableEq C] [Nonempty C]
    {R : GenerationRule} (hR : IsWalkRule R)
    {M : Matrix (Option C) (Option C) ℝ}
    (hstoch : ProbabilityTheory.IsStochasticMatrix M)
    (hstar : M none none = 0) (hacyc : IsAcyclicMatrix M) (σ : NonemptyBallot C) :
    (genBallotDist R M σ).toReal = rawWalkWeight M (rawWalkOfBallot σ) := by
  have hfiber : ∀ φ : RawWalk C → NonemptyBallot C,
      (∀ τ : NonemptyBallot C, φ (rawWalkOfBallot τ) = τ) →
      ∀ τ : NonemptyBallot C,
      (∑' w : RawWalk C, if φ w = τ then rawWalkWeight M w else 0) =
        rawWalkWeight M (rawWalkOfBallot τ) := by
    intro φ hφ_ballot τ
    have hcongr : ∀ w : RawWalk C,
        (if φ w = τ then rawWalkWeight M w else 0) =
          (if φ w = τ ∧ w.toList.Nodup then 1 else 0) * rawWalkWeight M w := by
      intro w
      by_cases hnd : w.toList.Nodup
      · simp [hnd]
      · have hw0 : rawWalkWeight M w = 0 := by
          by_contra hne
          have hpos : 0 < rawWalkWeight M w :=
            lt_of_le_of_ne (rawWalkWeight_nonneg hstoch.1 w) (Ne.symm hne)
          exact hnd (nodup_of_rawWalkWeight_pos_of_isAcyclic hstoch.1 hacyc hpos)
        simp [hnd, hw0]
    simp_rw [hcongr]
    rw [tsum_rawWalkWeight_eq_sum_ballots_of_isAcyclic
      (fun w ↦ if φ w = τ ∧ w.toList.Nodup then 1 else 0) (fun w hnd ↦ by simp [hnd])]
    rw [Finset.sum_eq_single τ]
    · have hnd : (rawWalkOfBallot τ).toList.Nodup := by
        rw [toList_rawWalkOfBallot]; exact τ.2.1
      simp [hφ_ballot τ, τ.2.1]
    · intro ρ _ hρτ
      simp [hφ_ballot ρ, hρτ]
    · intro hmem
      exact absurd (Finset.mem_univ τ) hmem
  have hballot_sum : ∑ τ : NonemptyBallot C, rawWalkWeight M (rawWalkOfBallot τ) = 1 :=
    sum_rawWalkWeight_ballots_eq_one_of_isAcyclic hstoch hstar hacyc
  rcases hR with rfl | rfl | rfl | rfl
  · have hφ : ∀ τ : NonemptyBallot C, terminateWalk (rawWalkOfBallot τ) = τ := fun τ ↦ by
      ext1; simp [terminatePrefix_of_nodup τ.2.1]
    have hsum1 : ∑ τ : NonemptyBallot C, terminateBallotProb M τ = 1 := by
      simp_rw [terminateBallotProb_def, hfiber terminateWalk hφ]; exact hballot_sum
    rw [genBallotDist_terminate_toReal_of_sum_eq_one hstoch.1 hsum1, terminateBallotProb_def]
    exact hfiber terminateWalk hφ σ
  · have hφ : ∀ τ : NonemptyBallot C, keepFirstWalk (rawWalkOfBallot τ) = τ := fun τ ↦ by
      ext1; simp [keepFirstList_of_nodup τ.2.1]
    have hsum1 : ∑ τ : NonemptyBallot C, keepFirstBallotProb M τ = 1 := by
      simp_rw [keepFirstBallotProb_def, hfiber keepFirstWalk hφ]; exact hballot_sum
    rw [genBallotDist_keepFirst_toReal_of_sum_eq_one hstoch.1 hsum1, keepFirstBallotProb_def]
    exact hfiber keepFirstWalk hφ σ
  · have hφ : ∀ τ : NonemptyBallot C, lerwWalk (rawWalkOfBallot τ) = τ := fun τ ↦ by
      ext1; simp [List.Nodup.loopErase_eq τ.2.1]
    have hsum1 : ∑ τ : NonemptyBallot C, lerwBallotProb M τ = 1 := by
      simp_rw [lerwBallotProb_def, hfiber lerwWalk hφ]; exact hballot_sum
    rw [genBallotDist_lerw_toReal_of_sum_eq_one hstoch.1 hsum1, lerwBallotProb_def]
    exact hfiber lerwWalk hφ σ
  · rw [genBallotDist_sarw_toReal hstoch hstar, sarwBallotProb_def,
      sarwAux_eq_sarwTailWeight_of_isAcyclic hstoch hacyc σ.1 none ∅
        (Or.inl ⟨rfl, rfl, hstar⟩) (by simp) σ.2.1,
      sarwTailWeight_eq_rawWalkWeight]

private lemma adj_implies_rel_of_pairwise {α : Type*} {r : α → α → Prop}
    {l : List α} (hl : l.Pairwise r) {u v : α}
    (hadj : ∃ l₁ l₂, l = l₁ ++ u :: v :: l₂) : r u v := by
  rcases hadj with ⟨l₁, l₂, h_eq⟩
  rw [h_eq, List.pairwise_append] at hl
  exact (List.pairwise_cons.mp hl.2.1).1 v (List.mem_cons_self ..)

private lemma list_pairwise_of_isChain' {α : Type*} {r : α → α → Prop}
    (htrans : ∀ a b c : α, r a b → r b c → r a c) :
    ∀ {l : List α}, l.IsChain r → l.Pairwise r
  | [], _ => List.Pairwise.nil
  | [a], _ => List.pairwise_singleton r a
  | a :: b :: t, hc => by
    have hbc : (b :: t).IsChain r := (List.isChain_cons_cons.mp hc).2
    have hab : r a b := (List.isChain_cons_cons.mp hc).1
    have hpair : (b :: t).Pairwise r := list_pairwise_of_isChain' htrans hbc
    refine List.pairwise_cons.mpr ⟨fun z hz ↦ ?_, hpair⟩
    rcases List.mem_cons.mp hz with rfl | hzt
    · exact hab
    · exact htrans a b z hab ((List.pairwise_cons.mp hpair).1 z hzt)

private lemma list_isChain_imp' {α : Type*} {r s : α → α → Prop} (hrs : ∀ a b, r a b → s a b) :
    ∀ {l : List α}, l.IsChain r → l.IsChain s
  | [], _ => List.IsChain.nil
  | [a], _ => List.IsChain.singleton a
  | a :: b :: _, hc =>
    List.isChain_cons_cons.mpr ⟨hrs a b (List.isChain_cons_cons.mp hc).1,
      list_isChain_imp' hrs (List.isChain_cons_cons.mp hc).2⟩

private lemma list_pairwise_imp' {α : Type*} {r s : α → α → Prop} (hrs : ∀ a b, r a b → s a b) :
    ∀ {l : List α}, l.Pairwise r → l.Pairwise s
  | [], _ => List.Pairwise.nil
  | a :: t, hp => by
    have h1 := List.pairwise_cons.mp hp
    exact List.pairwise_cons.mpr ⟨fun z hz ↦ hrs a z (h1.1 z hz), list_pairwise_imp' hrs h1.2⟩

private lemma list_pairwise_and_pair' {α : Type*} {r s : α → α → Prop} {l : List α}
    (hr : l.Pairwise r) (hs : l.Pairwise s) : l.Pairwise (fun a b ↦ r a b ∧ s a b) := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a t ih =>
    have hr' := List.pairwise_cons.mp hr
    have hs' := List.pairwise_cons.mp hs
    exact List.pairwise_cons.mpr ⟨fun z hz ↦ ⟨hr'.1 z hz, hs'.1 z hz⟩, ih hr'.2 hs'.2⟩

private lemma transGen_comp_reflTransGen' {α : Type*} {r : α → α → Prop} {a b c : α}
    (hab : Relation.TransGen r a b) (hbc : Relation.ReflTransGen r b c) :
    Relation.TransGen r a c := by
  induction hbc with
  | refl => exact hab
  | tail _ hxy ih => exact Relation.TransGen.tail ih hxy

private lemma exists_strictTotalOrder_of_isAcyclic {M : Matrix (Option C) (Option C) ℝ}
    (hacyc : IsAcyclicMatrix M) :
    ∃ r : C → C → Prop, IsStrictTotalOrder C r ∧
      ∀ a b : C, 0 < M (some a) (some b) → r a b := by
  rw [isAcyclicMatrix_iff] at hacyc
  let edge : C → C → Prop := fun i j ↦ 0 < M (some i) (some j)
  let reach : C → C → Prop := Relation.ReflTransGen edge
  have hpo : IsPartialOrder C reach :=
    { refl := fun _ ↦ Relation.ReflTransGen.refl
      trans := fun _ _ _ h₁ h₂ ↦ Relation.ReflTransGen.trans h₁ h₂
      antisymm := fun a b hab hba ↦ by
        rcases Relation.ReflTransGen.cases_head hab with rfl | ⟨c, hac, hcb⟩
        · rfl
        · exfalso
          have htg_ab : Relation.TransGen edge a b := Relation.TransGen.head' hac hcb
          have htg_aa : Relation.TransGen edge a a := transGen_comp_reflTransGen' htg_ab hba
          exact hacyc (hasCandidateCycle_of_transGen_self' (fun _ _ ↦ Iff.rfl) htg_aa) }
  obtain ⟨s, hs_lin, hrs⟩ := @extend_partialOrder C reach hpo
  let r : C → C → Prop := fun a b ↦ a ≠ b ∧ s a b
  have hr_irrefl : Std.Irrefl r := ⟨fun a ha ↦ ha.1 rfl⟩
  have hr_trans : IsTrans C r :=
    ⟨fun a b c hab hbc ↦
      ⟨fun hac ↦ by
        subst hac
        exact hab.1 (hs_lin.antisymm a b hab.2 hbc.2),
       hs_lin.trans a b c hab.2 hbc.2⟩⟩
  have hr_trich : Std.Trichotomous r :=
    ⟨fun a b hnab hnba ↦ by
      by_contra hne
      rcases hs_lin.total a b with hsab | hsba
      · exact hnab ⟨hne, hsab⟩
      · exact hnba ⟨fun hba ↦ hne hba.symm, hsba⟩⟩
  have hr_sto : IsStrictTotalOrder C r :=
    { toTrichotomous := hr_trich
      toIsStrictOrder := { toIrrefl := hr_irrefl, toIsTrans := hr_trans } }
  refine ⟨r, hr_sto, fun a b hab ↦ ?_⟩
  have hne : a ≠ b := by
    rintro rfl
    exact hacyc (hasCandidateCycle_of_transGen_self' (fun _ _ ↦ Iff.rfl)
      (Relation.TransGen.single hab))
  exact ⟨hne, hrs a b (Relation.ReflTransGen.single hab)⟩

private lemma pairwise_of_rawWalkWeight_pos {M : Matrix (Option C) (Option C) ℝ}
    (hnn : ∀ x y, 0 ≤ M x y)
    {r : C → C → Prop} (hr_trans : IsTrans C r)
    (hedge : ∀ a b : C, 0 < M (some a) (some b) → r a b)
    {σ : NonemptyBallot C} (hw : 0 < rawWalkWeight M (rawWalkOfBallot σ)) :
    σ.1.Pairwise r := by
  have hchain : σ.1.IsChain (fun a b ↦ 0 < M (some a) (some b)) := by
    rw [List.isChain_iff_getElem]
    intro i hi
    have hlen : (rawWalkOfBallot σ).1 = σ.1.length - 1 := rawWalkOfBallot_fst σ
    have hi' : i < (rawWalkOfBallot σ).1 := by omega
    by_contra! hle
    have h0 : M (some ((rawWalkOfBallot σ).2 ⟨i, by omega⟩))
        (some ((rawWalkOfBallot σ).2 ⟨i + 1, by omega⟩)) = 0 := by
      have h1 : (rawWalkOfBallot σ).2 ⟨i, by omega⟩ = σ.1[i]'(by omega) := by
        simp [rawWalkOfBallot_snd]
      have h2 : (rawWalkOfBallot σ).2 ⟨i + 1, by omega⟩ = σ.1[i + 1]'hi := by
        simp [rawWalkOfBallot_snd]
      rw [h1, h2]
      exact le_antisymm hle (hnn _ _)
    have hw0 := rawWalkWeight_zero_of_step_zero (w := rawWalkOfBallot σ) ⟨i, hi'⟩ h0
    linarith
  exact list_pairwise_of_isChain' (fun a b c hab hbc ↦ hr_trans.trans a b c hab hbc)
    (list_isChain_imp' hedge hchain)

private lemma toReal_pos_of_pos {α : Type*} {ν : PMF α} {a : α} (ha : 0 < ν a) :
    0 < (ν a).toReal :=
  ENNReal.toReal_pos ha.ne' (PMF.apply_ne_top ν a)

private lemma pos_of_toReal_pos {α : Type*} {ν : PMF α} {a : α} (ha : 0 < (ν a).toReal) :
    0 < ν a := by
  by_contra! hle
  have h0 : ν a = 0 := le_antisymm hle bot_le
  simp [h0] at ha

/-- **Remark `R:closure` (2a)** (`sec:iteration_dynamics`, L1000): for any two-sided
row-stochastic zero-diagonal matrix `M` and `R ∈ {.terminate, .keepFirst, .lerw, .sarw}`,
`M` is acyclic if and only if `genBallotDist R M` is ordered. -/
theorem isAcyclicMatrix_iff_isOrderedDist_gen [Fintype C] [DecidableEq C] [Nonempty C]
    {R : GenerationRule} (hR : IsWalkRule R)
    {M : Matrix (Option C) (Option C) ℝ}
    (hstoch : ProbabilityTheory.IsStochasticMatrix M) (htwo : IsTwoSided M)
    (hdiag : ∀ x : Option C, M x x = 0) :
    IsAcyclicMatrix M ↔ IsOrderedDist (genBallotDist R M) := by
  have hstar : M none none = 0 := hdiag none
  constructor
  · intro hacyc
    obtain ⟨r, hr_sto, hedge⟩ := exists_strictTotalOrder_of_isAcyclic hacyc
    rw [isOrderedDist_iff]
    refine ⟨r, hr_sto, fun σ hσ ↦ ?_⟩
    have hpos : 0 < (genBallotDist R M σ).toReal := toReal_pos_of_pos hσ
    rw [genBallotDist_eq_of_isAcyclic hR hstoch hstar hacyc] at hpos
    exact pairwise_of_rawWalkWeight_pos hstoch.1 hr_sto.toIsTrans hedge hpos
  · intro hord
    rw [isOrderedDist_iff] at hord
    obtain ⟨r, hr_sto, hr_ballots⟩ := hord
    rw [isAcyclicMatrix_iff]
    intro hcyc
    obtain ⟨x, hx⟩ := transGen_of_hasCandidateCycle' (fun _ _ ↦ Iff.rfl) hcyc
    have hedge_le_r : ∀ a b : C, 0 < M (some a) (some b) → r a b := by
      intro a b hab
      have hne : a ≠ b := by
        rintro rfl
        linarith [hdiag (some a)]
      let σ : NonemptyBallot C :=
        ⟨[a, b], List.nodup_cons.mpr ⟨by simp [hne], List.nodup_singleton b⟩,
          List.cons_ne_nil a [b]⟩
      have htwo' := (isTwoSided_iff M).mp htwo
      have hw_eq : rawWalkWeight M (rawWalkOfBallot σ) =
          M none (some a) * M (some a) (some b) * M (some b) none := by
        rw [← sarwTailWeight_eq_rawWalkWeight]
        simp [σ, sarwTailWeight]
        ring
      have hw : 0 < rawWalkWeight M (rawWalkOfBallot σ) := by
        rw [hw_eq]
        exact mul_pos (mul_pos (htwo'.1 a) hab) (htwo'.2 b)
      have hle_fiber : ∀ φ : RawWalk C → NonemptyBallot C,
          φ (rawWalkOfBallot σ) = σ →
          rawWalkWeight M (rawWalkOfBallot σ) ≤
            ∑' w : RawWalk C, if φ w = σ then rawWalkWeight M w else 0 := by
        intro φ hφ
        have hsum := summable_rawWalkWeight_fiber hstoch htwo φ σ
        have hterm : (if φ (rawWalkOfBallot σ) = σ then
            rawWalkWeight M (rawWalkOfBallot σ) else 0) =
            rawWalkWeight M (rawWalkOfBallot σ) := ite_eq_left_iff.mpr (fun h ↦ absurd hφ h)
        rw [← hterm]
        exact hsum.le_tsum (rawWalkOfBallot σ) fun w _ ↦ by
          split_ifs <;> [exact rawWalkWeight_nonneg hstoch.1 w; exact le_rfl]
      have hpos_real : 0 < (genBallotDist R M σ).toReal := by
        rcases hR with rfl | rfl | rfl | rfl
        · rw [genBallotDist_terminate_toReal hstoch htwo hstar, terminateBallotProb_def]
          exact lt_of_lt_of_le hw (hle_fiber terminateWalk (by
            ext1; simp [terminatePrefix_of_nodup σ.2.1]))
        · rw [genBallotDist_keepFirst_toReal hstoch htwo hstar, keepFirstBallotProb_def]
          exact lt_of_lt_of_le hw (hle_fiber keepFirstWalk (by
            ext1; simp [keepFirstList_of_nodup σ.2.1]))
        · rw [genBallotDist_lerw_toReal hstoch htwo hstar, lerwBallotProb_def]
          exact lt_of_lt_of_le hw (hle_fiber lerwWalk (by
            ext1; simp [List.Nodup.loopErase_eq σ.2.1]))
        · rw [genBallotDist_sarw_toReal hstoch hstar, sarwBallotProb_def]
          dsimp only [σ]
          have hrow0 := hstoch.2 none
          rw [Fintype.sum_option, hstar, zero_add] at hrow0
          have hm0 : sarwAvailMass M none ∅ = 1 := by simp [sarwAvailMass_def, hstar, hrow0]
          have hm1 : 0 < sarwAvailMass M (some a) {a} := by
            rw [sarwAvailMass_def]
            have hnn : 0 ≤ ∑ c ∈ Finset.univ \ {a}, M (some a) (some c) :=
              Finset.sum_nonneg fun c _ ↦ hstoch.1 (some a) (some c)
            linarith [htwo'.2 a]
          have hm2 : 0 < sarwAvailMass M (some b) ({b} ∪ {a}) := by
            rw [sarwAvailMass_def]
            have hnn : 0 ≤ ∑ c ∈ Finset.univ \ ({b} ∪ {a}), M (some b) (some c) :=
              Finset.sum_nonneg fun c _ ↦ hstoch.1 (some b) (some c)
            linarith [htwo'.2 b]
          simp only [sarwAux_cons, sarwAux_nil, Finset.notMem_empty, ↓reduceIte,
            Finset.mem_singleton, hne.symm, hm0, div_one, insert_empty_eq, Finset.insert_eq,
            hm2.ne']
          exact mul_pos (htwo'.1 a) (mul_pos (div_pos hab hm1) (div_pos (htwo'.2 b) hm2))
      have hpair := hr_ballots σ (pos_of_toReal_pos hpos_real)
      exact (List.pairwise_cons.mp hpair).1 b (List.mem_cons_self ..)
    exact hr_sto.irrefl x (Relation.transGen_minimal hedge_le_r x x hx)

/-- **Remark `R:closure` (2b)** (`sec:iteration_dynamics`, L1000): for any ballot distribution `ν`
with positive mentions, `ν` is ordered if and only if `distSuccessionMatrix ν` is acyclic. -/
theorem isOrderedDist_iff_isAcyclicMatrix_distSuccession [Fintype C] [DecidableEq C]
    {ν : BallotDist C} (hment : HasPositiveMentions ν) :
    IsOrderedDist ν ↔ IsAcyclicMatrix (distSuccessionMatrix ν) := by
  have hment' := (hasPositiveMentions_iff ν).mp hment
  constructor
  · intro hord
    rw [isOrderedDist_iff] at hord
    obtain ⟨r, hr_sto, hr_ballots⟩ := hord
    rw [isAcyclicMatrix_iff]
    intro hcyc
    obtain ⟨x, hx⟩ := transGen_of_hasCandidateCycle' (fun _ _ ↦ Iff.rfl) hcyc
    have hedge_le_r : ∀ a b : C, 0 < distSuccessionMatrix ν (some a) (some b) → r a b := by
      intro a b hab
      rw [distSuccessionMatrix_apply, distExtMentionFreq_some] at hab
      have hpair_pos : 0 < distPairFreq ν (some a) (some b) := by
        by_contra! hle
        have h0 : distPairFreq ν (some a) (some b) = 0 :=
          le_antisymm hle (distPairFreq_nonneg ν _ _)
        simp [h0] at hab
      have hex : ∃ σ : NonemptyBallot C, HasAdj σ (some a) (some b) ∧ 0 < (ν σ).toReal := by
        by_contra hall
        push Not at hall
        have h0 : distPairFreq ν (some a) (some b) = 0 := by
          rw [distPairFreq_def]
          refine Finset.sum_eq_zero fun σ _ ↦ ?_
          split_ifs with hadj
          · exact le_antisymm (hall σ hadj) ENNReal.toReal_nonneg
          · rfl
        linarith
      obtain ⟨σ, hadj, hσ_real⟩ := hex
      have hex_adj := (hasAdj_some_some_iff σ a b).mp hadj
      exact adj_implies_rel_of_pairwise (hr_ballots σ (pos_of_toReal_pos hσ_real)) hex_adj
    exact hr_sto.irrefl x (Relation.transGen_minimal hedge_le_r x x hx)
  · intro hacyc
    obtain ⟨r, hr_sto, hedge⟩ := exists_strictTotalOrder_of_isAcyclic hacyc
    rw [isOrderedDist_iff]
    refine ⟨r, hr_sto, fun σ hσ ↦ ?_⟩
    have hσ_real : 0 < (ν σ).toReal := toReal_pos_of_pos hσ
    have hchain : σ.1.IsChain (fun a b ↦ 0 < distSuccessionMatrix ν (some a) (some b)) := by
      have haux : ∀ (l : List C) (p₁ : List C), σ.1 = p₁ ++ l →
          l.IsChain (fun a b ↦ 0 < distSuccessionMatrix ν (some a) (some b)) := by
        intro l
        induction l with
        | nil => intro _ _; exact List.IsChain.nil
        | cons u t ih =>
          intro p₁ h_eq
          cases t with
          | nil => exact List.IsChain.singleton u
          | cons v l₂ =>
            have ih' := ih (p₁ ++ [u]) (by simpa [List.append_assoc] using h_eq)
            refine List.IsChain.cons ih' fun w hw ↦ ?_
            have hvw : v = w := by simpa using hw
            subst hvw
            have hadj : HasAdj σ (some u) (some v) :=
              (hasAdj_some_some_iff σ u v).mpr ⟨p₁, l₂, h_eq⟩
            have hpair_pos : 0 < distPairFreq ν (some u) (some v) := by
              rw [distPairFreq_def]
              refine lt_of_lt_of_le hσ_real ?_
              have hterm : (if HasAdj σ (some u) (some v) then (ν σ).toReal else 0) =
                  (ν σ).toReal := by simp [hadj]
              rw [← hterm]
              exact Finset.single_le_sum
                (f := fun τ : NonemptyBallot C ↦
                  if HasAdj τ (some u) (some v) then (ν τ).toReal else 0)
                (fun τ _ ↦ by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl])
                (Finset.mem_univ σ)
            rw [distSuccessionMatrix_apply, distExtMentionFreq_some]
            exact div_pos hpair_pos (hment' u)
      exact haux σ.1 [] rfl
    exact list_pairwise_of_isChain' (fun a b c hab hbc ↦ hr_sto.toIsTrans.trans a b c hab hbc)
      (list_isChain_imp' hedge hchain)

/-- **Remark `R:closure` (3)** (`sec:iteration_dynamics`, L1001): if `M` is two-sided,
row-stochastic, zero-diagonal, and acyclic, then `iterateSuccession R M` is also acyclic. -/
theorem isAcyclicMatrix_iterateSuccession [Fintype C] [DecidableEq C] [Nonempty C]
    {R : GenerationRule} (hR : IsWalkRule R)
    {M : Matrix (Option C) (Option C) ℝ}
    (hstoch : ProbabilityTheory.IsStochasticMatrix M) (htwo : IsTwoSided M)
    (hdiag : ∀ x : Option C, M x x = 0) (hacyc : IsAcyclicMatrix M) :
    IsAcyclicMatrix (iterateSuccession R M) := by
  rw [iterateSuccession_def]
  have hord : IsOrderedDist (genBallotDist R M) :=
    (isAcyclicMatrix_iff_isOrderedDist_gen hR hstoch htwo hdiag).mp hacyc
  have hment : HasPositiveMentions (genBallotDist R M) :=
    hasPositiveMentions_genBallotDist (isWalkRule_ne_maxEntropy hR) hstoch htwo (hdiag none)
  exact (isOrderedDist_iff_isAcyclicMatrix_distSuccession hment).mp hord

/-- **Remark `R:closure` (4)** (`sec:iteration_dynamics`, L1002): if `ν` has positive mentions and
every ballot in the support of `ν` respects a strict total order `r`, then every ballot in the
support of `genBallotDist R (distSuccessionMatrix ν)` also respects `r`. -/
theorem isOrderedDist_gen_distSuccession [Fintype C] [DecidableEq C] [Nonempty C]
    {R : GenerationRule} (hR : IsWalkRule R)
    {ν : BallotDist C} (hment : HasPositiveMentions ν)
    {r : C → C → Prop} (hr : IsStrictTotalOrder C r)
    (hν_ord : ∀ σ : NonemptyBallot C, 0 < ν σ → σ.1.Pairwise r) :
    ∀ σ : NonemptyBallot C, 0 < genBallotDist R (distSuccessionMatrix ν) σ → σ.1.Pairwise r := by
  have hment' := (hasPositiveMentions_iff ν).mp hment
  have hstoch : ProbabilityTheory.IsStochasticMatrix (distSuccessionMatrix ν) :=
    isStochasticMatrix_distSuccessionMatrix hment
  have hacyc : IsAcyclicMatrix (distSuccessionMatrix ν) :=
    (isOrderedDist_iff_isAcyclicMatrix_distSuccession hment).mp
      ((isOrderedDist_iff ν).mpr ⟨r, hr, hν_ord⟩)
  have hedge : ∀ a b : C, 0 < distSuccessionMatrix ν (some a) (some b) → r a b := by
    intro a b hab
    rw [distSuccessionMatrix_apply, distExtMentionFreq_some] at hab
    have hpair_pos : 0 < distPairFreq ν (some a) (some b) := by
      by_contra! hle
      have h0 : distPairFreq ν (some a) (some b) = 0 :=
        le_antisymm hle (distPairFreq_nonneg ν _ _)
      simp [h0] at hab
    have hex : ∃ τ : NonemptyBallot C, HasAdj τ (some a) (some b) ∧ 0 < (ν τ).toReal := by
      by_contra hall
      push Not at hall
      have h0 : distPairFreq ν (some a) (some b) = 0 := by
        rw [distPairFreq_def]
        refine Finset.sum_eq_zero fun τ _ ↦ ?_
        split_ifs with hadj
        · exact le_antisymm (hall τ hadj) ENNReal.toReal_nonneg
        · rfl
      linarith
    obtain ⟨τ, hadj, hτ_real⟩ := hex
    exact adj_implies_rel_of_pairwise (hν_ord τ (pos_of_toReal_pos hτ_real))
      ((hasAdj_some_some_iff τ a b).mp hadj)
  intro σ hσ
  have hpos : 0 < (genBallotDist R (distSuccessionMatrix ν) σ).toReal := toReal_pos_of_pos hσ
  rw [genBallotDist_eq_of_isAcyclic hR hstoch (distSuccessionMatrix_diag ν none) hacyc] at hpos
  exact pairwise_of_rawWalkWeight_pos hstoch.1 hr.toIsTrans hedge hpos

end AcyclicClosure

end Papers.arxiv_2610_33035

end
