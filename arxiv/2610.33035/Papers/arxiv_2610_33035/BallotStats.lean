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

import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Ballot Length Statistics and First-Place Vote Preservation

This module formalizes Remark `rem:shrink` (Section 4.1), first-place vote preservation
(Section 4.2), and Proposition `P:ballot_shrinking` (Appendix B) of Duchin and Tapp
(`arXiv:2610.33035v1`). Appendix B Examples 1 and 2 are formalized in
`Papers.arxiv_2610_33035.BallotStatsExamples`.

## Main declarations

- `tsum_rawWalk_length_eq_avgBallotLength`: expected length of a raw walk under `successionMatrix P`
  equals `avgBallotLength P` (Remark `rem:shrink`).
- `iterateSuccession_none_some`, `iterateSuccession_maxEntropy_none_some`: preservation of
  first-place candidate frequencies under `terminate`, `keepFirst`, `lerw`, `sarw`, and `maxEntropy`
  (Section 4.2).
- `ballot_shrinking_of_not_isOrderedProfile`: strict decrease in expected ballot length for
  unordered profiles under `terminate`, `keepFirst`, and `lerw` (Proposition `P:ballot_shrinking`).

## Source correspondence

- Section 4.1 (`rem:shrink`), Section 4.2 (`sec:properties`, L419), and Appendix B
  (`sec:ballotstats`, Proposition `P:ballot_shrinking`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_33035

section WalkDecompositions

variable {C : Type*}

/-- Open walk transition product along `(k + 1)` candidates starting from `none` before stopping. -/
def openWalkWeight (M : Matrix (Option C) (Option C) ℝ) (k : ℕ)
    (f : Fin (k + 1) → C) : ℝ :=
  M none (some (f 0)) * (∏ t : Fin k, M (some (f t.castSucc)) (some (f t.succ)))

lemma openWalkWeight_def (M : Matrix (Option C) (Option C) ℝ) (k : ℕ)
    (f : Fin (k + 1) → C) :
    openWalkWeight M k f =
      M none (some (f 0)) * (∏ t : Fin k, M (some (f t.castSucc)) (some (f t.succ))) := by
  unfold openWalkWeight; rfl

/-- Open suffix transition product of `s` steps starting from candidate `c` without stopping. -/
def openSuffixWeight (M : Matrix (Option C) (Option C) ℝ) (s : ℕ) (c : C)
    (g : Fin s → C) : ℝ :=
  ∏ t : Fin s,
    M (some ((Fin.cons (α := fun _ ↦ C) c g) t.castSucc))
      (some ((Fin.cons (α := fun _ ↦ C) c g) t.succ))

lemma openSuffixWeight_def (M : Matrix (Option C) (Option C) ℝ) (s : ℕ) (c : C)
    (g : Fin s → C) :
    openSuffixWeight M s c g =
      ∏ t : Fin s,
        M (some ((Fin.cons (α := fun _ ↦ C) c g) t.castSucc))
          (some ((Fin.cons (α := fun _ ↦ C) c g) t.succ)) := by
  unfold openSuffixWeight; rfl

/-- Closed suffix transition product of `s` steps starting from candidate `c` and ending at
`none`. -/
def suffixWeight (M : Matrix (Option C) (Option C) ℝ) (s : ℕ) (c : C)
    (g : Fin s → C) : ℝ :=
  openSuffixWeight M s c g *
    M (some ((Fin.cons (α := fun _ ↦ C) c g) ⟨s, Nat.lt_succ_self s⟩)) none

lemma suffixWeight_def (M : Matrix (Option C) (Option C) ℝ) (s : ℕ) (c : C)
    (g : Fin s → C) :
    suffixWeight M s c g =
      openSuffixWeight M s c g *
        M (some ((Fin.cons (α := fun _ ↦ C) c g) ⟨s, Nat.lt_succ_self s⟩)) none := by
  unfold suffixWeight; rfl

lemma openWalkWeight_nonneg {M : Matrix (Option C) (Option C) ℝ}
    (hM : ∀ x y, 0 ≤ M x y) (k : ℕ) (f : Fin (k + 1) → C) : 0 ≤ openWalkWeight M k f :=
  mul_nonneg (hM _ _) (Finset.prod_nonneg fun _ _ ↦ hM _ _)

lemma openSuffixWeight_nonneg {M : Matrix (Option C) (Option C) ℝ}
    (hM : ∀ x y, 0 ≤ M x y) (s : ℕ) (c : C) (g : Fin s → C) :
    0 ≤ openSuffixWeight M s c g :=
  Finset.prod_nonneg fun _ _ ↦ hM _ _

lemma suffixWeight_nonneg {M : Matrix (Option C) (Option C) ℝ}
    (hM : ∀ x y, 0 ≤ M x y) (s : ℕ) (c : C) (g : Fin s → C) :
    0 ≤ suffixWeight M s c g :=
  mul_nonneg (openSuffixWeight_nonneg hM s c g) (hM _ _)

lemma openWalkWeight_snoc (M : Matrix (Option C) (Option C) ℝ) (k : ℕ)
    (f : Fin (k + 1) → C) (c : C) :
    openWalkWeight M (k + 1) (Fin.snoc f c) =
      openWalkWeight M k f * M (some (f ⟨k, Nat.lt_succ_self k⟩)) (some c) := by
  rw [openWalkWeight_def, openWalkWeight_def]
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

lemma openSuffixWeight_snoc (M : Matrix (Option C) (Option C) ℝ) (s : ℕ) (c : C)
    (g : Fin s → C) (d : C) :
    openSuffixWeight M (s + 1) c (Fin.snoc g d) =
      openSuffixWeight M s c g *
        M (some ((Fin.cons (α := fun _ ↦ C) c g) ⟨s, Nat.lt_succ_self s⟩)) (some d) := by
  rw [openSuffixWeight_def, openSuffixWeight_def]
  rw [Fin.prod_univ_castSucc]
  have hcs : ∀ i : Fin (s + 1),
      (Fin.cons (α := fun _ ↦ C) c (Fin.snoc (α := fun _ ↦ C) g d)) i.castSucc =
        (Fin.cons (α := fun _ ↦ C) c g) i := by
    intro i
    refine Fin.cases ?_ ?_ i
    · simp
    · intro j; simp
  have hlast : (Fin.cons (α := fun _ ↦ C) c (Fin.snoc (α := fun _ ↦ C) g d))
      (Fin.last (s + 1)) = d := by
    rw [show Fin.last (s + 1) = (Fin.last s).succ from rfl, Fin.cons_succ, Fin.snoc_last]
  congr 1
  · refine Finset.prod_congr rfl fun t _ ↦ ?_
    rw [hcs t.castSucc, show t.castSucc.succ = t.succ.castSucc from rfl, hcs t.succ]
  · rw [hcs (Fin.last s), show (Fin.last s).succ = Fin.last (s + 1) from rfl, hlast]; rfl

lemma rawWalkWeight_eq_open_mul_stop (M : Matrix (Option C) (Option C) ℝ) (k : ℕ)
    (f : Fin (k + 1) → C) :
    rawWalkWeight M ⟨k, f⟩ =
      openWalkWeight M k f * M (some (f ⟨k, Nat.lt_succ_self k⟩)) none := by
  rw [rawWalkWeight_def, openWalkWeight_def]

lemma rawWalkWeight_cons (M : Matrix (Option C) (Option C) ℝ) (k : ℕ) (c : C)
    (g : Fin k → C) :
    rawWalkWeight M ⟨k, Fin.cons c g⟩ = M none (some c) * suffixWeight M k c g := by
  rw [rawWalkWeight_def, suffixWeight_def, openSuffixWeight_def]
  simp only [Fin.cons_zero]
  ring

lemma openWalkWeight_append (M : Matrix (Option C) (Option C) ℝ) (r s : ℕ)
    (f : Fin (r + 1) → C) (g : Fin s → C) :
    openWalkWeight M (r + s)
        (fun i ↦ Fin.append f g (i.cast (Nat.add_right_comm r 1 s).symm)) =
      openWalkWeight M r f * openSuffixWeight M s (f ⟨r, Nat.lt_succ_self r⟩) g := by
  induction s with
  | zero =>
    have happ : (fun i : Fin (r + 0 + 1) ↦
        Fin.append f g (i.cast (Nat.add_right_comm r 1 0).symm)) = f := by
      ext i
      rw [show i.cast (Nat.add_right_comm r 1 0).symm = Fin.castAdd 0 i from Fin.ext rfl,
        Fin.append_left]
    have h0 : openSuffixWeight M 0 (f ⟨r, Nat.lt_succ_self r⟩) g = 1 := by
      simp [openSuffixWeight_def]
    rw [happ, h0, mul_one]; rfl
  | succ s ih =>
    let g' : Fin s → C := fun t ↦ g t.castSucc
    let d : C := g ⟨s, Nat.lt_succ_self s⟩
    have hg : g = Fin.snoc (α := fun _ ↦ C) g' d := (Fin.snoc_init_self g).symm
    have happ : (fun i : Fin (r + (s + 1) + 1) ↦
          Fin.append f (Fin.snoc (α := fun _ ↦ C) g' d)
            (i.cast (Nat.add_right_comm r 1 (s + 1)).symm)) =
        Fin.snoc (α := fun _ ↦ C)
          (fun j : Fin (r + s + 1) ↦
            Fin.append f g' (j.cast (Nat.add_right_comm r 1 s).symm)) d := by
      ext i
      refine Fin.lastCases ?_ ?_ i
      · rw [show (Fin.last (r + (s + 1)) : Fin (r + (s + 1) + 1)) = Fin.last (r + s + 1) from rfl,
          Fin.snoc_last (α := fun _ ↦ C) d _,
          show (Fin.last (r + s + 1) : Fin (r + (s + 1) + 1)).cast
              (Nat.add_right_comm r 1 (s + 1)).symm =
            Fin.natAdd (r + 1) (Fin.last s) from Fin.ext (by simp; omega),
          Fin.append_right, Fin.snoc_last (α := fun _ ↦ C) d g']
      · intro j
        rw [Fin.snoc_castSucc]
        by_cases hj : j.val < r + 1
        · let l : Fin (r + 1) := ⟨j.val, hj⟩
          rw [show j.castSucc.cast (Nat.add_right_comm r 1 (s + 1)).symm =
              Fin.castAdd (s + 1) l from Fin.ext rfl,
            show j.cast (Nat.add_right_comm r 1 s).symm = Fin.castAdd s l from Fin.ext rfl,
            Fin.append_left, Fin.append_left]
        · let m : Fin s := ⟨j.val - (r + 1), by have := j.isLt; omega⟩
          rw [show j.castSucc.cast (Nat.add_right_comm r 1 (s + 1)).symm =
              Fin.natAdd (r + 1) m.castSucc from Fin.ext (by simp [m]; omega),
            show j.cast (Nat.add_right_comm r 1 s).symm =
              Fin.natAdd (r + 1) m from Fin.ext (by simp [m]; omega),
            Fin.append_right, Fin.append_right, Fin.snoc_castSucc]
    have hlast_app :
        Fin.append f g'
            ((⟨r + s, Nat.lt_succ_self (r + s)⟩ : Fin (r + s + 1)).cast
              (Nat.add_right_comm r 1 s).symm) =
          (Fin.cons (α := fun _ ↦ C) (f ⟨r, Nat.lt_succ_self r⟩) g')
            ⟨s, Nat.lt_succ_self s⟩ := by
      cases s with
      | zero =>
        rw [show (⟨r + 0, Nat.lt_succ_self (r + 0)⟩ : Fin (r + 0 + 1)).cast
            (Nat.add_right_comm r 1 0).symm =
            Fin.castAdd 0 ⟨r, Nat.lt_succ_self r⟩ from Fin.ext rfl,
          Fin.append_left, show (⟨0, Nat.lt_succ_self 0⟩ : Fin 1) = 0 from rfl,
          Fin.cons_zero]
      | succ s' =>
        rw [show (⟨r + (s' + 1), Nat.lt_succ_self (r + (s' + 1))⟩ : Fin (r + (s' + 1) + 1)).cast
            (Nat.add_right_comm r 1 (s' + 1)).symm =
            Fin.natAdd (r + 1) ⟨s', Nat.lt_succ_self s'⟩ from Fin.ext (by simp; omega),
          Fin.append_right,
          show (⟨s' + 1, Nat.lt_succ_self (s' + 1)⟩ : Fin (s' + 1 + 1)) =
            (⟨s', Nat.lt_succ_self s'⟩ : Fin (s' + 1)).succ from rfl,
          Fin.cons_succ]
    rw [hg, happ]
    change openWalkWeight M (r + s + 1)
        (Fin.snoc (α := fun _ ↦ C)
          (fun j ↦ Fin.append f g' (j.cast (Nat.add_right_comm r 1 s).symm)) d) =
      openWalkWeight M r f * openSuffixWeight M (s + 1) (f ⟨r, Nat.lt_succ_self r⟩) (Fin.snoc g' d)
    rw [openWalkWeight_snoc, ih g', openSuffixWeight_snoc, mul_assoc, hlast_app]

lemma rawWalkWeight_split (M : Matrix (Option C) (Option C) ℝ) (r s : ℕ)
    (f : Fin (r + 1) → C) (g : Fin s → C) :
    rawWalkWeight M
        ⟨r + s, fun i ↦ Fin.append f g (i.cast (Nat.add_right_comm r 1 s).symm)⟩ =
      openWalkWeight M r f * suffixWeight M s (f ⟨r, Nat.lt_succ_self r⟩) g := by
  have hlast :
      Fin.append f g ((⟨r + s, Nat.lt_succ_self (r + s)⟩ : Fin (r + s + 1)).cast
          (Nat.add_right_comm r 1 s).symm) =
        (Fin.cons (α := fun _ ↦ C) (f ⟨r, Nat.lt_succ_self r⟩) g)
          ⟨s, Nat.lt_succ_self s⟩ := by
    cases s with
    | zero =>
      rw [show (⟨r + 0, Nat.lt_succ_self (r + 0)⟩ : Fin (r + 0 + 1)).cast
          (Nat.add_right_comm r 1 0).symm =
          Fin.castAdd 0 ⟨r, Nat.lt_succ_self r⟩ from Fin.ext rfl,
        Fin.append_left, show (⟨0, Nat.lt_succ_self 0⟩ : Fin 1) = 0 from rfl,
        Fin.cons_zero]
    | succ s' =>
      rw [show (⟨r + (s' + 1), Nat.lt_succ_self (r + (s' + 1))⟩ : Fin (r + (s' + 1) + 1)).cast
          (Nat.add_right_comm r 1 (s' + 1)).symm =
          Fin.natAdd (r + 1) ⟨s', Nat.lt_succ_self s'⟩ from Fin.ext (by simp; omega),
        Fin.append_right,
        show (⟨s' + 1, Nat.lt_succ_self (s' + 1)⟩ : Fin (s' + 1 + 1)) =
          (⟨s', Nat.lt_succ_self s'⟩ : Fin (s' + 1)).succ from rfl,
        Fin.cons_succ]
  rw [rawWalkWeight_eq_open_mul_stop, openWalkWeight_append, suffixWeight_def, ← mul_assoc, hlast]

lemma min_stopping_pos [Fintype C] [Nonempty C] {M : Matrix (Option C) (Option C) ℝ}
    (hstoch : ProbabilityTheory.IsStochasticMatrix M) (htwo : IsTwoSided M) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ i : C, ε ≤ M (some i) none := by
  obtain ⟨i₀⟩ := ‹Nonempty C›
  let ε := Finset.univ.inf' Finset.univ_nonempty (fun i : C ↦ M (some i) none)
  have hε : ∀ i : C, ε ≤ M (some i) none := fun i ↦ Finset.inf'_le _ (Finset.mem_univ i)
  have hrow := hstoch.2 (some i₀)
  rw [Fintype.sum_option] at hrow
  have hnn : 0 ≤ ∑ c : C, M (some i₀) (some c) := Finset.sum_nonneg fun _ _ ↦ hstoch.1 _ _
  exact ⟨ε,
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ ((isTwoSided_iff M).mp htwo).2 i,
    by linarith [hε i₀], hε⟩

lemma sum_openSuffixWeight_succ_eq [Fintype C] (M : Matrix (Option C) (Option C) ℝ)
    (s : ℕ) (c : C) :
    (∑ g : Fin (s + 1) → C, openSuffixWeight M (s + 1) c g) =
      ∑ g : Fin s → C, openSuffixWeight M s c g *
        ∑ d : C, M (some ((Fin.cons (α := fun _ ↦ C) c g) ⟨s, Nat.lt_succ_self s⟩)) (some d) := by
  rw [← Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (s + 1) ↦ C)) (openSuffixWeight M (s + 1) c),
    Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  simpa [Fin.snocEquiv_apply] using openSuffixWeight_snoc M s c g d

lemma sum_openSuffixWeight_succ [Fintype C] {M : Matrix (Option C) (Option C) ℝ}
    (hstoch : ProbabilityTheory.IsStochasticMatrix M) (s : ℕ) (c : C) :
    (∑ g : Fin (s + 1) → C, openSuffixWeight M (s + 1) c g) =
      (∑ g : Fin s → C, openSuffixWeight M s c g) -
        ∑ g : Fin s → C, suffixWeight M s c g := by
  rw [sum_openSuffixWeight_succ_eq]
  have hinner : ∀ g : Fin s → C,
      openSuffixWeight M s c g *
          (∑ d : C, M (some ((Fin.cons (α := fun _ ↦ C) c g) ⟨s, Nat.lt_succ_self s⟩)) (some d)) =
        openSuffixWeight M s c g - suffixWeight M s c g := fun g ↦ by
    have hrow := hstoch.2 (some ((Fin.cons (α := fun _ ↦ C) c g) ⟨s, Nat.lt_succ_self s⟩))
    rw [Fintype.sum_option] at hrow
    rw [show (∑ d : C,
          M (some ((Fin.cons (α := fun _ ↦ C) c g) ⟨s, Nat.lt_succ_self s⟩)) (some d)) =
        1 - M (some ((Fin.cons (α := fun _ ↦ C) c g) ⟨s, Nat.lt_succ_self s⟩)) none by linarith,
      mul_sub, mul_one, suffixWeight_def]
  simp_rw [hinner, Finset.sum_sub_distrib]

private lemma sum_openSuffixWeight_le [Fintype C] [Nonempty C] {M : Matrix (Option C) (Option C) ℝ}
    (hstoch : ProbabilityTheory.IsStochasticMatrix M) {ε : ℝ}
    (hε_le : ∀ i : C, ε ≤ M (some i) none) (s : ℕ) (c : C) :
    (∑ g : Fin s → C, openSuffixWeight M s c g) ≤ (1 - ε) ^ s := by
  have hε1 : ε ≤ 1 := by
    obtain ⟨i₀⟩ := ‹Nonempty C›
    have hrow := hstoch.2 (some i₀)
    rw [Fintype.sum_option] at hrow
    have hnn : 0 ≤ ∑ d : C, M (some i₀) (some d) := Finset.sum_nonneg fun _ _ ↦ hstoch.1 _ _
    linarith [hε_le i₀]
  induction s with
  | zero => simp [openSuffixWeight_def]
  | succ s ih =>
    rw [sum_openSuffixWeight_succ_eq]
    have hinner : ∀ g : Fin s → C,
        openSuffixWeight M s c g *
            (∑ d : C, M (some ((Fin.cons (α := fun _ ↦ C) c g) ⟨s, Nat.lt_succ_self s⟩))
              (some d)) ≤
          openSuffixWeight M s c g * (1 - ε) := fun g ↦ by
      refine mul_le_mul_of_nonneg_left ?_ (openSuffixWeight_nonneg hstoch.1 s c g)
      have hrow := hstoch.2 (some ((Fin.cons (α := fun _ ↦ C) c g) ⟨s, Nat.lt_succ_self s⟩))
      rw [Fintype.sum_option] at hrow
      linarith [hε_le ((Fin.cons (α := fun _ ↦ C) c g) ⟨s, Nat.lt_succ_self s⟩)]
    calc
      ∑ g : Fin s → C, openSuffixWeight M s c g * _ ≤
          ∑ g : Fin s → C, openSuffixWeight M s c g * (1 - ε) :=
        Finset.sum_le_sum fun g _ ↦ hinner g
      _ = (∑ g : Fin s → C, openSuffixWeight M s c g) * (1 - ε) := (Finset.sum_mul ..).symm
      _ ≤ (1 - ε) ^ s * (1 - ε) := mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hε1)
      _ = (1 - ε) ^ (s + 1) := (pow_succ ..).symm

/-- Closed suffix weights starting from candidate `c` sum to `1` whenever the open suffix weight
sum tends to `0`. -/
lemma tsum_sum_suffixWeight_eq_one_of_tendsto [Fintype C]
    {M : Matrix (Option C) (Option C) ℝ} (hstoch : ProbabilityTheory.IsStochasticMatrix M)
    {c : C}
    (htend : Filter.Tendsto (fun s : ℕ ↦ ∑ g : Fin s → C, openSuffixWeight M s c g)
      Filter.atTop (nhds 0)) :
    (∑' s : ℕ, ∑ g : Fin s → C, suffixWeight M s c g) = 1 := by
  let T : ℕ → ℝ := fun s ↦ ∑ g : Fin s → C, openSuffixWeight M s c g
  let U : ℕ → ℝ := fun s ↦ ∑ g : Fin s → C, suffixWeight M s c g
  have hT0 : T 0 = 1 := by simp [T, openSuffixWeight_def]
  have hpartial : ∀ N : ℕ, ∑ s ∈ Finset.range N, U s = 1 - T N := fun N ↦ by
    have hU_eq : ∀ s, U s = T s - T (s + 1) := fun s ↦ by
      linarith [sum_openSuffixWeight_succ hstoch s c]
    simp_rw [hU_eq]; rw [Finset.sum_range_sub' T N, hT0]
  have hU_hasSum : HasSum U 1 := by
    refine (hasSum_iff_tendsto_nat_of_nonneg
      (fun s ↦ Finset.sum_nonneg fun g _ ↦ suffixWeight_nonneg hstoch.1 s c g) 1).mpr ?_
    rw [show (fun n : ℕ ↦ ∑ s ∈ Finset.range n, U s) = fun n ↦ 1 - T n from funext hpartial]
    simpa [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub htend
  exact hU_hasSum.tsum_eq

lemma tsum_sum_suffixWeight_eq_one [Fintype C] [Nonempty C]
    {M : Matrix (Option C) (Option C) ℝ} (hstoch : ProbabilityTheory.IsStochasticMatrix M)
    (htwo : IsTwoSided M) (c : C) :
    (∑' s : ℕ, ∑ g : Fin s → C, suffixWeight M s c g) = 1 := by
  obtain ⟨ε, hε0, hε1, hε_le⟩ := min_stopping_pos hstoch htwo
  exact tsum_sum_suffixWeight_eq_one_of_tendsto hstoch
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hε1) (by linarith))
      (fun s ↦ Finset.sum_nonneg fun g _ ↦ openSuffixWeight_nonneg hstoch.1 s c g)
      (sum_openSuffixWeight_le hstoch hε_le · c))

lemma sum_openWalkWeight_succ_eq [Fintype C] (M : Matrix (Option C) (Option C) ℝ) (k : ℕ) :
    (∑ f : Fin (k + 2) → C, openWalkWeight M (k + 1) f) =
      ∑ f : Fin (k + 1) → C, openWalkWeight M k f *
        ∑ d : C, M (some (f ⟨k, Nat.lt_succ_self k⟩)) (some d) := by
  rw [← Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (k + 2) ↦ C))
    (openWalkWeight M (k + 1)), Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  simpa [Fin.snocEquiv_apply] using openWalkWeight_snoc M k f d

lemma sum_openWalkWeight_succ [Fintype C] {M : Matrix (Option C) (Option C) ℝ}
    (hstoch : ProbabilityTheory.IsStochasticMatrix M) (k : ℕ) :
    (∑ f : Fin (k + 2) → C, openWalkWeight M (k + 1) f) =
      (∑ f : Fin (k + 1) → C, openWalkWeight M k f) -
        ∑ f : Fin (k + 1) → C, rawWalkWeight M ⟨k, f⟩ := by
  rw [sum_openWalkWeight_succ_eq]
  have hinner : ∀ f : Fin (k + 1) → C,
      openWalkWeight M k f *
          (∑ d : C, M (some (f ⟨k, Nat.lt_succ_self k⟩)) (some d)) =
        openWalkWeight M k f - rawWalkWeight M ⟨k, f⟩ := fun f ↦ by
    have hrow := hstoch.2 (some (f ⟨k, Nat.lt_succ_self k⟩))
    rw [Fintype.sum_option] at hrow
    rw [show (∑ d : C, M (some (f ⟨k, Nat.lt_succ_self k⟩)) (some d)) =
        1 - M (some (f ⟨k, Nat.lt_succ_self k⟩)) none by linarith,
      mul_sub, mul_one, rawWalkWeight_eq_open_mul_stop]
  simp_rw [hinner, Finset.sum_sub_distrib]

private lemma sum_openWalkWeight_zero_eq_one [Fintype C]
    {M : Matrix (Option C) (Option C) ℝ} (hstoch : ProbabilityTheory.IsStochasticMatrix M)
    (hstar : M none none = 0) :
    (∑ f : Fin 1 → C, openWalkWeight M 0 f) = 1 := by
  rw [← Equiv.sum_comp (Equiv.funUnique (Fin 1) C).symm (openWalkWeight M 0)]
  have hsum : (∑ c : C, openWalkWeight M 0 ((Equiv.funUnique (Fin 1) C).symm c)) =
      ∑ c : C, M none (some c) := Finset.sum_congr rfl fun c _ ↦ by simp [openWalkWeight_def]
  have hrow := hstoch.2 none; rw [Fintype.sum_option, hstar, zero_add] at hrow
  exact hsum.trans hrow

private lemma partial_sum_rawWalkWeight [Fintype C]
    {M : Matrix (Option C) (Option C) ℝ} (hstoch : ProbabilityTheory.IsStochasticMatrix M)
    (hstar : M none none = 0) (N : ℕ) :
    (∑ k ∈ Finset.range N, ∑ f : Fin (k + 1) → C, rawWalkWeight M ⟨k, f⟩) =
      1 - ∑ f : Fin (N + 1) → C, openWalkWeight M N f := by
  let S : ℕ → ℝ := fun k ↦ ∑ f : Fin (k + 1) → C, openWalkWeight M k f
  have hW_eq : ∀ k, (∑ f : Fin (k + 1) → C, rawWalkWeight M ⟨k, f⟩) = S k - S (k + 1) :=
    fun k ↦ by linarith [sum_openWalkWeight_succ hstoch k]
  simp_rw [hW_eq]
  rw [Finset.sum_range_sub' S N, show S 0 = 1 from sum_openWalkWeight_zero_eq_one hstoch hstar]

/-- Under a row-stochastic matrix with `M none none = 0` and total raw-walk weight `1`, the open
walk mass after `k` steps tends to `0`. -/
lemma tendsto_sum_openWalkWeight_of_tsum_eq_one [Fintype C]
    {M : Matrix (Option C) (Option C) ℝ} (hstoch : ProbabilityTheory.IsStochasticMatrix M)
    (hstar : M none none = 0) (htot : ∑' w : RawWalk C, rawWalkWeight M w = 1) :
    Filter.Tendsto (fun k : ℕ ↦ ∑ f : Fin (k + 1) → C, openWalkWeight M k f)
      Filter.atTop (nhds 0) := by
  let S : ℕ → ℝ := fun k ↦ ∑ f : Fin (k + 1) → C, openWalkWeight M k f
  let W : ℕ → ℝ := fun k ↦ ∑ f : Fin (k + 1) → C, rawWalkWeight M ⟨k, f⟩
  have hsum_w := summable_rawWalkWeight_of_stochastic hstoch
  have htsum_W : ∑' k : ℕ, W k = 1 := by
    rw [← htot, hsum_w.tsum_sigma' (fun k ↦ (hasSum_fintype _).summable)]
    simp only [W, tsum_fintype]
  have hsum_W : Summable W := by
    by_contra hnot; rw [tsum_eq_zero_of_not_summable hnot] at htsum_W; norm_num at htsum_W
  have hW_hasSum : HasSum W 1 := by simpa [htsum_W] using hsum_W.hasSum
  have hlim : Filter.Tendsto (fun N : ℕ ↦ 1 - S N) Filter.atTop (nhds 1) := by
    rw [show (fun N : ℕ ↦ 1 - S N) = fun N ↦ ∑ k ∈ Finset.range N, W k from
      funext fun N ↦ (partial_sum_rawWalkWeight hstoch hstar N).symm]
    exact hW_hasSum.tendsto_sum_nat
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hlim

/-- Whenever `M none (some i) > 0` and total raw-walk weight equals `1`, the closed suffix weights
starting at `i` sum to `1`. -/
lemma tsum_sum_suffixWeight_eq_one_of_pos [Fintype C]
    {M : Matrix (Option C) (Option C) ℝ} (hstoch : ProbabilityTheory.IsStochasticMatrix M)
    (hstar : M none none = 0) (htot : ∑' w : RawWalk C, rawWalkWeight M w = 1)
    {i : C} (hi : 0 < M none (some i)) :
    (∑' s : ℕ, ∑ g : Fin s → C, suffixWeight M s i g) = 1 := by
  let S : ℕ → ℝ := fun s ↦ ∑ f : Fin (s + 1) → C, openWalkWeight M s f
  let T : ℕ → ℝ := fun s ↦ ∑ g : Fin s → C, openSuffixWeight M s i g
  have hle (s : ℕ) : T s ≤ S s / M none (some i) := by
    refine (le_div_iff₀' hi).mpr ?_
    have hS_split : S s = ∑ c : C, M none (some c) *
        ∑ g : Fin s → C, openSuffixWeight M s c g := by
      dsimp only [S]
      rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (s + 1) ↦ C)) (openWalkWeight M s),
        Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun g _ ↦ by simp [openWalkWeight_def, openSuffixWeight_def]
    rw [hS_split]
    exact Finset.single_le_sum
      (f := fun c : C ↦ M none (some c) * ∑ g : Fin s → C, openSuffixWeight M s c g)
      (fun c _ ↦ mul_nonneg (hstoch.1 _ _)
        (Finset.sum_nonneg fun _ _ ↦ openSuffixWeight_nonneg hstoch.1 s c _))
      (Finset.mem_univ i)
  have hT_tend : Filter.Tendsto T Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa [zero_div] using
        (tendsto_sum_openWalkWeight_of_tsum_eq_one hstoch hstar htot).div_const (M none (some i)))
      (fun s ↦ Finset.sum_nonneg fun g _ ↦ openSuffixWeight_nonneg hstoch.1 s i g) hle
  exact tsum_sum_suffixWeight_eq_one_of_tendsto hstoch hT_tend

end WalkDecompositions

section RemarkShrink

variable {C : Type*}

lemma successionMatrix_none_none [DecidableEq C] (P : Profile C) :
    successionMatrix P none none = 0 := by
  rw [successionMatrix_none, pairFreq_def, pairCount_def]
  have hfilt : P.filter (fun σ ↦ HasAdj σ none none) = 0 := by
    rw [Multiset.filter_eq_nil]
    intro σ _
    exact not_hasAdj_none_none σ
  simp [hfilt]

/-- Recursive open walk mass ending at candidate `c` after `k` candidate transitions. -/
private def openWalkEndWeight [Fintype C] (M : Matrix (Option C) (Option C) ℝ) : ℕ → C → ℝ
  | 0, c => M none (some c)
  | k + 1, d => ∑ c : C, openWalkEndWeight M k c * M (some c) (some d)

private lemma openWalkEndWeight_eq_sum [Fintype C] [DecidableEq C]
    (M : Matrix (Option C) (Option C) ℝ) (k : ℕ) (c : C) :
    openWalkEndWeight M k c =
      ∑ f : Fin (k + 1) → C, if f ⟨k, Nat.lt_succ_self k⟩ = c then openWalkWeight M k f else 0 := by
  induction k generalizing c with
  | zero =>
    rw [← Equiv.sum_comp (Equiv.funUnique (Fin 1) C).symm
      (fun f : Fin 1 → C ↦ if f ⟨0, Nat.lt_succ_self 0⟩ = c then openWalkWeight M 0 f else 0)]
    simp [openWalkEndWeight, openWalkWeight_def]
  | succ k ih =>
    rw [openWalkEndWeight]
    simp_rw [ih, Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    rw [← Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (k + 2) ↦ C))
      (fun f : Fin (k + 2) → C ↦
        if f ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ = c then openWalkWeight M (k + 1) f else 0),
      Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    have hsnoc : ∀ x : C,
        (Fin.snoc (α := fun _ ↦ C) f x) ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ = x := fun x ↦ by
      rw [show (⟨k + 1, Nat.lt_succ_self (k + 1)⟩ : Fin (k + 2)) = Fin.last (k + 1) from rfl,
        Fin.snoc_last]
    rw [Finset.sum_eq_single (f ⟨k, Nat.lt_succ_self k⟩)]
    · simp only [↓reduceIte]
      rw [Finset.sum_eq_single c]
      · simp only [Fin.snocEquiv_apply, hsnoc c, ↓reduceIte, openWalkWeight_snoc]
      · intro d _ hne
        simp only [Fin.snocEquiv_apply, hsnoc d, hne, ↓reduceIte]
      · intro hmem; exact absurd (Finset.mem_univ c) hmem
    · intro d _ hne; simp [Ne.symm hne]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem

private lemma sum_openWalkEndWeight_eq [Fintype C]
    (M : Matrix (Option C) (Option C) ℝ) (k : ℕ) :
    (∑ c : C, openWalkEndWeight M k c) = ∑ f : Fin (k + 1) → C, openWalkWeight M k f := by
  classical
  simp_rw [openWalkEndWeight_eq_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ ↦ by simp

private lemma openWalkEndWeight_eq_mul_pow [Fintype C] [DecidableEq C]
    (M : Matrix (Option C) (Option C) ℝ) (k : ℕ) (c : C) :
    openWalkEndWeight M k c =
      ∑ a : C, M none (some a) * (candidateSubmatrix M ^ k) a c := by
  induction k generalizing c with
  | zero =>
    simp [openWalkEndWeight, pow_zero, Matrix.one_apply]
  | succ k ih =>
    rw [openWalkEndWeight]
    simp_rw [ih, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [pow_succ, Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [candidateSubmatrix_apply]
    ring

private lemma steadyState_candidate_telescope [Fintype C] [DecidableEq C] {P : Profile C}
    (hP : P ≠ 0) (N : ℕ) (c : C) :
    steadyStateVec P (some c) =
      steadyStateVec P none *
          (∑ k ∈ Finset.range N, openWalkEndWeight (successionMatrix P) k c) +
        ∑ a : C, steadyStateVec P (some a) *
          (candidateSubmatrix (successionMatrix P) ^ N) a c := by
  let M := successionMatrix P
  let A := candidateSubmatrix M
  have hstat := steadyState_isStationary hP
  rw [ProbabilityTheory.isStationaryMeasure_iff] at hstat
  induction N generalizing c with
  | zero =>
    simp [pow_zero, Matrix.one_apply]
  | succ N ih =>
    rw [ih c, Finset.sum_range_succ, mul_add, add_assoc]
    congr 1
    have hsub : ∑ b : C, steadyStateVec P (some b) * (A ^ N) b c =
        steadyStateVec P none * openWalkEndWeight M N c +
          ∑ a : C, steadyStateVec P (some a) * (A ^ (N + 1)) a c := by
      have hrow : ∀ b : C, steadyStateVec P (some b) =
          steadyStateVec P none * M none (some b) +
            ∑ a : C, steadyStateVec P (some a) * A a b := fun b ↦ by
        have hsb := congrFun hstat (some b)
        simp only [M, A, Matrix.vecMul, dotProduct, Fintype.sum_option,
          candidateSubmatrix_apply] at hsb ⊢
        exact hsb.symm
      calc
        ∑ b : C, steadyStateVec P (some b) * (A ^ N) b c
          = ∑ b : C, (steadyStateVec P none * M none (some b) +
              ∑ a : C, steadyStateVec P (some a) * A a b) * (A ^ N) b c :=
            Finset.sum_congr rfl fun b _ ↦ by rw [hrow b]
        _ = steadyStateVec P none * (∑ b : C, M none (some b) * (A ^ N) b c) +
              ∑ a : C, steadyStateVec P (some a) * (∑ b : C, A a b * (A ^ N) b c) := by
            simp_rw [add_mul, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
            congr 1
            · refine Finset.sum_congr rfl fun b _ ↦ by ring
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
        _ = steadyStateVec P none * openWalkEndWeight M N c +
              ∑ a : C, steadyStateVec P (some a) * (A ^ (N + 1)) a c := by
            rw [← openWalkEndWeight_eq_mul_pow M N c]
            congr 1
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [← Matrix.mul_apply, ← pow_succ']
    exact hsub

private lemma candidateSubmatrix_pow_nonneg_of_stoch [Fintype C] [DecidableEq C]
    {M : Matrix (Option C) (Option C) ℝ} (hstoch : ProbabilityTheory.IsStochasticMatrix M)
    (k : ℕ) (a c : C) :
    0 ≤ (candidateSubmatrix M ^ k) a c :=
  Matrix.pow_apply_nonneg
    (fun i j ↦ by rw [candidateSubmatrix_apply]; exact hstoch.1 (some i) (some j)) k a c

private lemma candidateSubmatrix_pow_row_sum_le_one [Fintype C] [DecidableEq C]
    {M : Matrix (Option C) (Option C) ℝ} (hstoch : ProbabilityTheory.IsStochasticMatrix M)
    (k : ℕ) (a : C) :
    ∑ c : C, (candidateSubmatrix M ^ k) a c ≤ 1 := by
  induction k with
  | zero => simp [pow_zero, Matrix.one_apply]
  | succ k ih =>
    rw [pow_succ]
    simp only [Matrix.mul_apply]
    rw [Finset.sum_comm]
    calc
      ∑ b : C, ∑ c : C, (candidateSubmatrix M ^ k) a b * candidateSubmatrix M b c
        = ∑ b : C, (candidateSubmatrix M ^ k) a b * ∑ c : C, candidateSubmatrix M b c :=
          Finset.sum_congr rfl fun b _ ↦ (Finset.mul_sum ..).symm
      _ ≤ ∑ b : C, (candidateSubmatrix M ^ k) a b * 1 := by
          refine Finset.sum_le_sum fun b _ ↦ ?_
          refine mul_le_mul_of_nonneg_left ?_ (candidateSubmatrix_pow_nonneg_of_stoch hstoch k a b)
          have hrow := hstoch.2 (some b)
          rw [Fintype.sum_option] at hrow
          simp only [candidateSubmatrix_apply]
          linarith [hstoch.1 (some b) none]
      _ = ∑ b : C, (candidateSubmatrix M ^ k) a b := by simp
      _ ≤ 1 := ih

private lemma candidateSubmatrix_pow_row_sum_antitone [Fintype C] [DecidableEq C]
    {M : Matrix (Option C) (Option C) ℝ} (hstoch : ProbabilityTheory.IsStochasticMatrix M) :
    ∀ {k₁ k₂ : ℕ}, k₁ ≤ k₂ → ∀ a : C,
      ∑ c : C, (candidateSubmatrix M ^ k₂) a c ≤ ∑ c : C, (candidateSubmatrix M ^ k₁) a c := by
  have hstep : ∀ k : ℕ, ∀ a : C,
      ∑ c : C, (candidateSubmatrix M ^ (k + 1)) a c ≤ ∑ c : C, (candidateSubmatrix M ^ k) a c := by
    intro k a
    rw [pow_succ]
    simp only [Matrix.mul_apply]
    rw [Finset.sum_comm]
    calc
      ∑ b : C, ∑ c : C, (candidateSubmatrix M ^ k) a b * candidateSubmatrix M b c
        = ∑ b : C, (candidateSubmatrix M ^ k) a b * ∑ c : C, candidateSubmatrix M b c :=
          Finset.sum_congr rfl fun b _ ↦ (Finset.mul_sum ..).symm
      _ ≤ ∑ b : C, (candidateSubmatrix M ^ k) a b * 1 := by
          refine Finset.sum_le_sum fun b _ ↦ ?_
          refine mul_le_mul_of_nonneg_left ?_ (candidateSubmatrix_pow_nonneg_of_stoch hstoch k a b)
          have hrow := hstoch.2 (some b)
          rw [Fintype.sum_option] at hrow
          simp only [candidateSubmatrix_apply]
          linarith [hstoch.1 (some b) none]
      _ = ∑ b : C, (candidateSubmatrix M ^ k) a b := by simp
  intro k₁ k₂ hle a
  induction hle with
  | refl => exact le_rfl
  | @step m _ ih => exact (hstep m a).trans ih

private lemma successionMatrix_pos_of_adj [DecidableEq C] {P : Profile C}
    {σ : NonemptyBallot C} (hσ : σ ∈ P) {x y : Option C} (hadj : HasAdj σ x y) :
    0 < successionMatrix P x y := by
  have hP : P ≠ 0 := fun h0 ↦ Multiset.notMem_zero σ (h0 ▸ hσ)
  have hcard_pos : (0 : ℝ) < Multiset.card P := Nat.cast_pos.mpr (Multiset.card_pos.mpr hP)
  have hpair_pos : (0 : ℝ) < pairCount P x y :=
    Nat.cast_pos.mpr ((pairCount_pos_iff P x y).mpr ⟨σ, hσ, hadj⟩)
  cases x with
  | none =>
    rw [successionMatrix_none, pairFreq_def]
    exact div_pos hpair_pos hcard_pos
  | some i =>
    have hi : i ∈ σ.1 := by
      cases y with
      | none => exact List.mem_of_getLast? ((hasAdj_some_none_iff σ i).mp hadj)
      | some j =>
        obtain ⟨l₁, l₂, h_eq⟩ := (hasAdj_some_some_iff σ i j).mp hadj
        rw [h_eq]; simp
    have hm_pos : (0 : ℝ) < mentionCount P i := Nat.cast_pos.mpr (mentionCount_pos_of_mem hσ hi)
    rw [successionMatrix_some]
    exact div_pos hpair_pos hm_pos

private lemma exists_candidate_row_decay [Fintype C] [DecidableEq C] [Nonempty C]
    {P : Profile C} (hP : P ≠ 0) (hment : ∀ i : C, ∃ σ ∈ P, i ∈ σ.1) :
    ∃ (m : ℕ) (r : ℝ), 0 < m ∧ 0 ≤ r ∧ r < 1 ∧
      ∀ (q : ℕ) (a : C),
        ∑ c : C, (candidateSubmatrix (successionMatrix P) ^ (q * m)) a c ≤ r ^ q := by
  let M := successionMatrix P
  let A := candidateSubmatrix M
  have hstoch := isStochasticMatrix_successionMatrix hP hment
  have hsuffix : ∀ (l₂ l₁ : List C) (a : C) (σ : NonemptyBallot C),
      σ ∈ P → σ.1 = l₁ ++ a :: l₂ →
      ∃ p : ℝ, 0 < p ∧ ∑ c : C, (A ^ (l₂.length + 1)) a c ≤ 1 - p := by
    intro l₂
    induction l₂ with
    | nil =>
      intro l₁ a σ hσ h_eq
      have hlast : σ.1.getLast? = some a := by
        rw [h_eq, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil a [])]; simp
      have hp : 0 < M (some a) none :=
        successionMatrix_pos_of_adj hσ ((hasAdj_some_none_iff σ a).mpr hlast)
      refine ⟨M (some a) none, hp, ?_⟩
      have hrow := hstoch.2 (some a)
      rw [Fintype.sum_option] at hrow
      simp only [List.length_nil, Nat.zero_add, pow_one, A, candidateSubmatrix_apply]
      linarith
    | cons b l₂' ih =>
      intro l₁ a σ hσ h_eq
      have h_eq' : σ.1 = (l₁ ++ [a]) ++ b :: l₂' := by simpa [List.append_assoc] using h_eq
      obtain ⟨p', hp', hdec'⟩ := ih (l₁ ++ [a]) b σ hσ h_eq'
      have hq : 0 < A a b := by
        rw [show A a b = M (some a) (some b) from candidateSubmatrix_apply M a b]
        exact successionMatrix_pos_of_adj hσ ((hasAdj_some_some_iff σ a b).mpr ⟨l₁, l₂', h_eq⟩)
      refine ⟨A a b * p', mul_pos hq hp', ?_⟩
      rw [List.length_cons, show l₂'.length + 1 + 1 = 1 + (l₂'.length + 1) by omega, pow_add,
        pow_one]
      simp only [Matrix.mul_apply]
      rw [Finset.sum_comm]
      have hterm : ∀ u ∈ (Finset.univ : Finset C),
          A a u * (∑ c : C, (A ^ (l₂'.length + 1)) u c) ≤
            A a u - if u = b then A a b * p' else 0 := fun u _ ↦ by
        split_ifs with hub
        · subst hub
          calc
            A a u * ∑ c : C, (A ^ (l₂'.length + 1)) u c
              ≤ A a u * (1 - p') := mul_le_mul_of_nonneg_left hdec' hq.le
            _ = A a u - A a u * p' := by ring
        · have hle := mul_le_mul_of_nonneg_left
            (candidateSubmatrix_pow_row_sum_le_one hstoch (l₂'.length + 1) u)
            (hstoch.1 (some a) (some u))
          dsimp only [A, M]
          rw [candidateSubmatrix_apply]
          simpa using hle
      calc
        ∑ u : C, ∑ c : C, A a u * (A ^ (l₂'.length + 1)) u c
          = ∑ u : C, A a u * (∑ c : C, (A ^ (l₂'.length + 1)) u c) :=
            Finset.sum_congr rfl fun u _ ↦ (Finset.mul_sum ..).symm
        _ ≤ ∑ u : C, (A a u - if u = b then A a b * p' else 0) := Finset.sum_le_sum hterm
        _ = (∑ u : C, A a u) - A a b * p' := by simp [Finset.sum_sub_distrib]
        _ ≤ 1 - A a b * p' := by
            linarith [candidateSubmatrix_pow_row_sum_le_one hstoch 1 a,
              show (∑ u : C, (A ^ 1) a u) = ∑ u : C, A a u by simp]
  have hex_a : ∀ a : C, ∃ p : ℝ, 0 < p ∧ ∑ c : C, (A ^ Fintype.card C) a c ≤ 1 - p := by
    intro a
    obtain ⟨σ, hσ, ha⟩ := hment a
    obtain ⟨l₁, l₂, h_eq⟩ := List.append_of_mem ha
    obtain ⟨p, hp, hdec⟩ := hsuffix l₂ l₁ a σ hσ h_eq
    have hlen : l₂.length + 1 ≤ Fintype.card C := by
      have hnd : (a :: l₂).Nodup := by
        have hnd' := σ.2.1
        rw [h_eq, List.nodup_append] at hnd'
        exact hnd'.2.1
      simpa using hnd.length_le_card
    exact ⟨p, hp, (candidateSubmatrix_pow_row_sum_antitone hstoch hlen a).trans hdec⟩
  choose p hp_pos hp_le using hex_a
  let δ := Finset.univ.inf' Finset.univ_nonempty p
  have hδ_pos : 0 < δ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun a _ ↦ hp_pos a
  let r := max 0 (1 - δ)
  have hr0 : 0 ≤ r := le_max_left 0 (1 - δ)
  have hr1 : r < 1 := max_lt zero_lt_one (by linarith)
  refine ⟨Fintype.card C, r, Fintype.card_pos, hr0, hr1, fun q ↦ ?_⟩
  induction q with
  | zero =>
    intro a
    simpa [pow_zero] using candidateSubmatrix_pow_row_sum_le_one hstoch 0 a
  | succ q ih =>
    intro a
    rw [Nat.succ_mul, pow_add, pow_succ]
    simp only [Matrix.mul_apply]
    rw [Finset.sum_comm]
    calc
      ∑ b : C, ∑ c : C, (A ^ (q * Fintype.card C)) a b * (A ^ Fintype.card C) b c
        = ∑ b : C, (A ^ (q * Fintype.card C)) a b * ∑ c : C, (A ^ Fintype.card C) b c :=
          Finset.sum_congr rfl fun b _ ↦ (Finset.mul_sum ..).symm
      _ ≤ ∑ b : C, (A ^ (q * Fintype.card C)) a b * r := by
          refine Finset.sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_left ?_
            (candidateSubmatrix_pow_nonneg_of_stoch hstoch (q * Fintype.card C) a b)
          have hδb : δ ≤ p b := Finset.inf'_le p (Finset.mem_univ b)
          exact (hp_le b).trans ((by linarith : 1 - p b ≤ 1 - δ).trans (le_max_right 0 (1 - δ)))
      _ = (∑ b : C, (A ^ (q * Fintype.card C)) a b) * r := (Finset.sum_mul ..).symm
      _ ≤ r ^ q * r := mul_le_mul_of_nonneg_right (ih a) hr0

lemma summable_block_mul_pow {m : ℕ} (hm : 0 < m) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * r ^ (k / m) := by
  let g : ℕ → ℝ := fun k ↦ ((k + 1 : ℕ) : ℝ) * r ^ (k / m)
  let B : ℕ → ℝ := fun q ↦ ∑ j ∈ Finset.range m, g (q * m + j)
  have hB_le : ∀ q : ℕ, B q ≤ ((m * m : ℕ) : ℝ) * (((q + 1 : ℕ) : ℝ) * r ^ q) := fun q ↦ by
    calc
      B q ≤ ∑ _j ∈ Finset.range m, ((m : ℝ) * (((q + 1 : ℕ) : ℝ) * r ^ q)) := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hjm : j < m := Finset.mem_range.mp hj
            have hdiv : (q * m + j) / m = q := by
              rw [mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt hjm, add_zero]
            have hlen : q * m + j + 1 ≤ (q + 1) * m := by nlinarith
            have hlen' : ((q * m + j + 1 : ℕ) : ℝ) ≤ (m : ℝ) * ((q + 1 : ℕ) : ℝ) := by
              have hc : ((q * m + j + 1 : ℕ) : ℝ) ≤ (((q + 1) * m : ℕ) : ℝ) := by
                exact_mod_cast hlen
              simpa [Nat.cast_mul, mul_comm] using hc
            simp only [g, hdiv]
            simpa [mul_assoc] using mul_le_mul_of_nonneg_right hlen' (pow_nonneg hr0 q)
      _ = ((m * m : ℕ) : ℝ) * (((q + 1 : ℕ) : ℝ) * r ^ q) := by
            simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_mul]
            ring
  have hsum_q : Summable fun q : ℕ ↦ ((q + 1 : ℕ) : ℝ) * r ^ q := by
    have h1 := summable_pow_mul_geometric_of_norm_lt_one 1 (by rwa [Real.norm_of_nonneg hr0])
    have h0 := summable_geometric_of_lt_one hr0 hr1
    simpa [pow_one, add_mul, one_mul] using h1.add h0
  have hsum_B : Summable B :=
    Summable.of_nonneg_of_le
      (fun q ↦ Finset.sum_nonneg fun j _ ↦ by positivity)
      hB_le
      (hsum_q.mul_left ((m * m : ℕ) : ℝ))
  refine summable_of_sum_range_le (c := ∑' q : ℕ, B q) (fun k ↦ by positivity) fun N ↦ ?_
  have hsub : Finset.range N ⊆
      (Finset.range (N / m + 1)).biUnion (fun q ↦ (Finset.range m).image fun j ↦ q * m + j) := by
    intro k hk
    have hkN : k < N := Finset.mem_range.mp hk
    rw [Finset.mem_biUnion]
    refine ⟨k / m, Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hkN.le)), ?_⟩
    rw [Finset.mem_image]
    exact ⟨k % m, Finset.mem_range.mpr (Nat.mod_lt k hm),
      by rw [mul_comm]; exact Nat.div_add_mod k m⟩
  have hdisj : Set.PairwiseDisjoint (Finset.range (N / m + 1) : Set ℕ)
      (fun q ↦ (Finset.range m).image fun j ↦ q * m + j) := by
    intro q₁ _ q₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rcases Finset.mem_image.mp hx₁ with ⟨j₁, hj₁, rfl⟩
    rcases Finset.mem_image.mp hx₂ with ⟨j₂, hj₂, heq⟩
    have hjm₁ : j₁ < m := Finset.mem_range.mp hj₁
    have hjm₂ : j₂ < m := Finset.mem_range.mp hj₂
    have hdiv₁ : (q₁ * m + j₁) / m = q₁ := by
      rw [mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt hjm₁, add_zero]
    have hdiv₂ : (q₂ * m + j₂) / m = q₂ := by
      rw [mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt hjm₂, add_zero]
    exact hne (by rw [← hdiv₁, ← hdiv₂, heq])
  calc
    ∑ k ∈ Finset.range N, g k
      ≤ ∑ k ∈ (Finset.range (N / m + 1)).biUnion
          (fun q ↦ (Finset.range m).image fun j ↦ q * m + j), g k :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦ by positivity
    _ = ∑ q ∈ Finset.range (N / m + 1),
          ∑ k ∈ (Finset.range m).image (fun j ↦ q * m + j), g k :=
        Finset.sum_biUnion hdisj
    _ = ∑ q ∈ Finset.range (N / m + 1), B q := by
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [Finset.sum_image]
        intro j₁ _ j₂ _ heq
        exact Nat.add_left_cancel heq
    _ ≤ ∑' q : ℕ, B q :=
        hsum_B.sum_le_tsum (Finset.range (N / m + 1)) fun q _ ↦
          Finset.sum_nonneg fun j _ ↦ by positivity

private lemma sum_openWalkWeight_le_of_decay [Fintype C] [DecidableEq C] [Nonempty C]
    {P : Profile C} (hP : P ≠ 0) (hment : ∀ i : C, ∃ σ ∈ P, i ∈ σ.1) :
    ∃ (m : ℕ) (r : ℝ), 0 < m ∧ 0 ≤ r ∧ r < 1 ∧
      ∀ k : ℕ, (∑ f : Fin (k + 1) → C, openWalkWeight (successionMatrix P) k f) ≤ r ^ (k / m) := by
  let M := successionMatrix P
  let A := candidateSubmatrix M
  have hstoch := isStochasticMatrix_successionMatrix hP hment
  obtain ⟨m, r, hm, hr0, hr1, hdecay⟩ := exists_candidate_row_decay hP hment
  refine ⟨m, r, hm, hr0, hr1, fun k ↦ ?_⟩
  have hq_le : (k / m) * m ≤ k := Nat.div_mul_le_self k m
  calc
    ∑ f : Fin (k + 1) → C, openWalkWeight M k f
      = ∑ c : C, openWalkEndWeight M k c := (sum_openWalkEndWeight_eq M k).symm
    _ = ∑ c : C, ∑ a : C, M none (some a) * (A ^ k) a c :=
        Finset.sum_congr rfl fun c _ ↦ openWalkEndWeight_eq_mul_pow M k c
    _ = ∑ a : C, M none (some a) * ∑ c : C, (A ^ k) a c := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ ↦ (Finset.mul_sum ..).symm
    _ ≤ ∑ a : C, M none (some a) * r ^ (k / m) := by
        refine Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left ?_ (hstoch.1 none (some a))
        exact (candidateSubmatrix_pow_row_sum_antitone hstoch hq_le a).trans (hdecay (k / m) a)
    _ = (∑ a : C, M none (some a)) * r ^ (k / m) := (Finset.sum_mul ..).symm
    _ ≤ 1 * r ^ (k / m) := by
        refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hr0 _)
        have hrow := hstoch.2 none
        rw [Fintype.sum_option] at hrow
        linarith [hstoch.1 none none]
    _ = r ^ (k / m) := one_mul _

/-- Total raw-walk weight under `successionMatrix P` equals `1` whenever `P ≠ 0` mentions every
candidate (without requiring two-sidedness). -/
lemma tsum_rawWalkWeight_eq_one_of_profile [Finite C] [DecidableEq C] [Nonempty C]
    {P : Profile C} (hP : P ≠ 0) (hment : ∀ i : C, ∃ σ ∈ P, i ∈ σ.1) :
    (∑' w : RawWalk C, rawWalkWeight (successionMatrix P) w) = 1 := by
  let _ := Fintype.ofFinite C
  let M := successionMatrix P
  have hstoch := isStochasticMatrix_successionMatrix hP hment
  obtain ⟨m, r, hm, hr0, hr1, hS_le⟩ := sum_openWalkWeight_le_of_decay hP hment
  let S : ℕ → ℝ := fun k ↦ ∑ f : Fin (k + 1) → C, openWalkWeight M k f
  let W : ℕ → ℝ := fun k ↦ ∑ f : Fin (k + 1) → C, rawWalkWeight M ⟨k, f⟩
  have hS_sum : Summable S := Summable.of_nonneg_of_le
    (fun k ↦ Finset.sum_nonneg fun f _ ↦ openWalkWeight_nonneg hstoch.1 k f)
    (fun k ↦ (hS_le k).trans (le_mul_of_one_le_left (pow_nonneg hr0 _)
      (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k))))
    (summable_block_mul_pow hm hr0 hr1)
  have hW_hasSum : HasSum W 1 := by
    refine (hasSum_iff_tendsto_nat_of_nonneg
      (fun k ↦ Finset.sum_nonneg fun f _ ↦ rawWalkWeight_nonneg hstoch.1 _) 1).mpr ?_
    rw [show (fun N : ℕ ↦ ∑ k ∈ Finset.range N, W k) = fun N ↦ 1 - S N from
      funext (partial_sum_rawWalkWeight hstoch (successionMatrix_none_none P))]
    simpa [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hS_sum.tendsto_atTop_zero
  rw [(summable_rawWalkWeight_of_stochastic hstoch).tsum_sigma'
    (fun k ↦ (hasSum_fintype _).summable)]
  simp only [tsum_fintype]; exact hW_hasSum.tsum_eq

/-- **Remark `rem:shrink`** (Section 4.1, L405–407): for any nonempty profile `P` in which every
candidate is ranked at least once, the expected length of a raw ballot generated by
`successionMatrix P` equals `avgBallotLength P`. -/
theorem tsum_rawWalk_length_eq_avgBallotLength [Finite C] [DecidableEq C] [Nonempty C]
    {P : Profile C} (hP : P ≠ 0) (hment : ∀ i : C, ∃ σ ∈ P, i ∈ σ.1) :
    (∑' w : RawWalk C, ((w.1 + 1 : ℕ) : ℝ) * rawWalkWeight (successionMatrix P) w) =
      avgBallotLength P := by
  let _ := Fintype.ofFinite C
  let M := successionMatrix P; let A := candidateSubmatrix M
  have hstoch := isStochasticMatrix_successionMatrix hP hment
  obtain ⟨m, r, hm, hr0, hr1, hdecay⟩ := exists_candidate_row_decay hP hment
  obtain ⟨m', r', hm', hr0', hr1', hS_le⟩ := sum_openWalkWeight_le_of_decay hP hment
  let S : ℕ → ℝ := fun k ↦ ∑ f : Fin (k + 1) → C, openWalkWeight M k f
  let W : ℕ → ℝ := fun k ↦ ∑ f : Fin (k + 1) → C, rawWalkWeight M ⟨k, f⟩
  have hS_nonneg (k : ℕ) : 0 ≤ S k :=
    Finset.sum_nonneg fun f _ ↦ openWalkWeight_nonneg hstoch.1 k f
  have hW_nonneg (k : ℕ) : 0 ≤ W k :=
    Finset.sum_nonneg fun f _ ↦ rawWalkWeight_nonneg hstoch.1 ⟨k, f⟩
  have hsum_gb := summable_block_mul_pow hm' hr0' hr1'
  have hS_summable : Summable S := Summable.of_nonneg_of_le hS_nonneg (fun k ↦ (hS_le k).trans
    (le_mul_of_one_le_left (pow_nonneg hr0' _)
      (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k))))
    hsum_gb
  have hNS_tendsto : Filter.Tendsto (fun N : ℕ ↦ (N : ℝ) * S N) Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum_gb.tendsto_atTop_zero
      (fun N ↦ mul_nonneg (Nat.cast_nonneg N) (hS_nonneg N))
      (fun N ↦ mul_le_mul (by exact_mod_cast Nat.le_succ N) (hS_le N) (hS_nonneg N) (by positivity))
  have hpartial_W (N : ℕ) :
      (∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℝ) * W k) =
        (∑ k ∈ Finset.range N, S k) - (N : ℝ) * S N := by
    induction N with
    | zero => simp
    | succ N ih =>
      have hWN : W N = S N - S (N + 1) := by linarith [sum_openWalkWeight_succ hstoch N]
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, hWN, Nat.cast_succ]; ring
  have hW_len_summable : Summable fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * W k := by
    refine summable_of_sum_range_le (c := ∑' k : ℕ, S k)
      (fun k ↦ mul_nonneg (by positivity) (hW_nonneg k)) fun N ↦ ?_
    rw [hpartial_W N]
    linarith [hS_summable.sum_le_tsum (Finset.range N) fun k _ ↦ hS_nonneg k,
      mul_nonneg (Nat.cast_nonneg N) (hS_nonneg N)]
  have hW_tsum_eq_S : (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * W k) = ∑' k : ℕ, S k := by
    have hlim : Filter.Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℝ) * W k)
        Filter.atTop (nhds (∑' k : ℕ, S k)) := by
      rw [show (fun N : ℕ ↦ ∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℝ) * W k) =
        fun N : ℕ ↦ (∑ k ∈ Finset.range N, S k) - (N : ℝ) * S N from funext hpartial_W]
      simpa [sub_zero] using hS_summable.hasSum.tendsto_sum_nat.sub hNS_tendsto
    exact tendsto_nhds_unique hW_len_summable.hasSum.tendsto_sum_nat hlim
  have hS_tsum_eq_L : (∑' k : ℕ, S k) = avgBallotLength P := by
    have htel (q : ℕ) : (∑ c : C, steadyStateVec P (some c)) =
        steadyStateVec P none * (∑ k ∈ Finset.range (q * m), S k) +
          ∑ a : C, steadyStateVec P (some a) * ∑ c : C, (A ^ (q * m)) a c := by
      calc ∑ c : C, steadyStateVec P (some c)
          = ∑ c : C, (steadyStateVec P none *
              (∑ k ∈ Finset.range (q * m), openWalkEndWeight M (q * m - q * m + k) c) +
                ∑ a : C, steadyStateVec P (some a) * (A ^ (q * m)) a c) :=
              Finset.sum_congr rfl fun c _ ↦ by
                simpa using steadyState_candidate_telescope hP (q * m) c
        _ = steadyStateVec P none * (∑ k ∈ Finset.range (q * m), S k) +
              ∑ a : C, steadyStateVec P (some a) * ∑ c : C, (A ^ (q * m)) a c := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]; congr 1
            · congr 1; rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun k _ ↦ by simpa [S] using sum_openWalkEndWeight_eq M k
            · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun a _ ↦ (Finset.mul_sum ..).symm
    have htail_tendsto : Filter.Tendsto
        (fun q : ℕ ↦ ∑ a : C, steadyStateVec P (some a) * ∑ c : C, (A ^ (q * m)) a c)
        Filter.atTop (nhds 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1)
        (fun q ↦ Finset.sum_nonneg fun a _ ↦ mul_nonneg (steadyStateVec_nonneg P (some a))
          (Finset.sum_nonneg fun c _ ↦ candidateSubmatrix_pow_nonneg_of_stoch hstoch (q * m) a c))
        (fun q ↦ by
          have hsum1 := sum_steadyStateVec_eq_one hP; rw [Fintype.sum_option] at hsum1
          calc ∑ a : C, steadyStateVec P (some a) * ∑ c : C, (A ^ (q * m)) a c
              ≤ ∑ a : C, steadyStateVec P (some a) * r ^ q := Finset.sum_le_sum fun a _ ↦
                mul_le_mul_of_nonneg_left (hdecay q a) (steadyStateVec_nonneg P (some a))
            _ = (∑ a : C, steadyStateVec P (some a)) * r ^ q := (Finset.sum_mul ..).symm
            _ ≤ 1 * r ^ q := mul_le_mul_of_nonneg_right
                (by linarith [steadyStateVec_nonneg P none]) (pow_nonneg hr0 q)
            _ = r ^ q := one_mul _)
    have hsubseq : Filter.Tendsto (fun q : ℕ ↦ ∑ k ∈ Finset.range (q * m), S k)
        Filter.atTop (nhds (∑' k : ℕ, S k)) :=
      hS_summable.hasSum.tendsto_sum_nat.comp
        (Filter.tendsto_atTop_atTop_of_monotone (fun _ _ h ↦ Nat.mul_le_mul_right m h)
          fun b ↦ ⟨b, Nat.le_mul_of_pos_right b hm⟩)
    have hlim_c : steadyStateVec P none * (∑' k : ℕ, S k) =
        ∑ c : C, steadyStateVec P (some c) := by
      have h1 := (hsubseq.const_mul (steadyStateVec P none)).add htail_tendsto
      rw [show (fun q : ℕ ↦ steadyStateVec P none * (∑ k ∈ Finset.range (q * m), S k) +
          ∑ a : C, steadyStateVec P (some a) * ∑ c : C, (A ^ (q * m)) a c) =
        fun _ : ℕ ↦ ∑ c : C, steadyStateVec P (some c) from funext fun q ↦ (htel q).symm] at h1
      simpa using tendsto_nhds_unique h1 tendsto_const_nhds
    have hsum1 := sum_steadyStateVec_eq_one hP; rw [Fintype.sum_option] at hsum1
    have hpi_none_pos : 0 < steadyStateVec P none := by
      rw [steadyStateVec_none_eq]; refine one_div_pos.mpr ?_
      have hL_nn : 0 ≤ avgBallotLength P := by
        rw [avgBallotLength_def]
        exact div_nonneg (Multiset.sum_nonneg fun r hr ↦ by
          rcases Multiset.mem_map.mp hr with ⟨σ, _, rfl⟩; positivity) (Nat.cast_nonneg _)
      linarith
    have hS_eq : ∑' k : ℕ, S k = 1 / steadyStateVec P none - 1 := by
      have h2 : steadyStateVec P none * (∑' k : ℕ, S k) = 1 - steadyStateVec P none := by linarith
      field_simp [hpi_none_pos.ne']; linarith
    rw [hS_eq, ← avgBallotLength_eq_inv_steadyState_none P]
  have heq_k : (fun k : ℕ ↦ ∑' f : Fin (k + 1) → C, ((k + 1 : ℕ) : ℝ) * rawWalkWeight M ⟨k, f⟩) =
      fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * W k := funext fun k ↦ by rw [tsum_fintype, ← Finset.mul_sum]
  have hsigma : Summable fun w : RawWalk C ↦ ((w.1 + 1 : ℕ) : ℝ) * rawWalkWeight M w :=
    (summable_sigma_of_nonneg (fun w ↦
      mul_nonneg (by positivity) (rawWalkWeight_nonneg hstoch.1 w))).mpr
      ⟨fun k ↦ (hasSum_fintype _).summable, heq_k ▸ hW_len_summable⟩
  rw [hsigma.tsum_sigma' (fun k ↦ (hasSum_fintype _).summable), heq_k, hW_tsum_eq_S, hS_tsum_eq_L]

end RemarkShrink

section FirstPlacePreservation

variable {C : Type*}

private lemma summable_ite_rawWalkWeight [Fintype C] {M : Matrix (Option C) (Option C) ℝ}
    (hstoch : ProbabilityTheory.IsStochasticMatrix M) (Q : RawWalk C → Prop) [DecidablePred Q] :
    Summable fun w : RawWalk C ↦ if Q w then rawWalkWeight M w else 0 :=
  Summable.of_nonneg_of_le (fun w ↦ by split_ifs <;> [exact rawWalkWeight_nonneg hstoch.1 w; rfl])
    (fun w ↦ by split_ifs <;> [exact le_rfl; exact rawWalkWeight_nonneg hstoch.1 w])
    (summable_rawWalkWeight_of_stochastic hstoch)

private lemma tsum_rawWalk_head_eq [Fintype C] [DecidableEq C]
    {M : Matrix (Option C) (Option C) ℝ} (hstoch : ProbabilityTheory.IsStochasticMatrix M)
    (hstar : M none none = 0) (htot : ∑' w : RawWalk C, rawWalkWeight M w = 1)
    (φ : RawWalk C → NonemptyBallot C)
    (hhead : ∀ w : RawWalk C, (φ w).1.head? = some (w.2 0)) (i : C) :
    (∑ σ : NonemptyBallot C, if σ.1.head? = some i then
      (∑' w : RawWalk C, if φ w = σ then rawWalkWeight M w else 0) else 0) =
      M none (some i) := by
  have hterm : ∀ σ : NonemptyBallot C,
      (if σ.1.head? = some i then
        (∑' w : RawWalk C, if φ w = σ then rawWalkWeight M w else 0) else 0) =
      ∑' w : RawWalk C,
        if σ.1.head? = some i ∧ φ w = σ then rawWalkWeight M w else 0 := fun σ ↦ by
    by_cases hs : σ.1.head? = some i <;> simp [hs]
  simp_rw [hterm]
  rw [← Summable.tsum_finsetSum fun σ _ ↦ summable_ite_rawWalkWeight hstoch _]
  have hinner : ∀ w : RawWalk C,
      (∑ σ : NonemptyBallot C,
        if σ.1.head? = some i ∧ φ w = σ then rawWalkWeight M w else 0) =
      if w.2 0 = i then rawWalkWeight M w else 0 := fun w ↦ by
    rw [Finset.sum_eq_single (φ w)]
    · by_cases hw : w.2 0 = i <;> simp [hhead w, hw]
    · intro σ _ hne; simp [Ne.symm hne]
    · intro hmem; exact absurd (Finset.mem_univ (φ w)) hmem
  simp_rw [hinner]
  rw [(summable_ite_rawWalkWeight hstoch _).tsum_sigma' (fun k ↦ (hasSum_fintype _).summable)]
  have hk : ∀ k : ℕ,
      (∑' f : Fin (k + 1) → C, if f 0 = i then rawWalkWeight M ⟨k, f⟩ else 0) =
        M none (some i) * ∑ g : Fin k → C, suffixWeight M k i g := fun k ↦ by
    rw [tsum_fintype,
      ← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (k + 1) ↦ C))
        (fun f : Fin (k + 1) → C ↦ if f 0 = i then rawWalkWeight M ⟨k, f⟩ else 0),
      Fintype.sum_prod_type]
    rw [Finset.sum_eq_single i]
    · simp only [Fin.consEquiv_apply, Fin.cons_zero, ↓reduceIte, rawWalkWeight_cons,
        ← Finset.mul_sum]
    · intro c _ hc; simp [Fin.consEquiv_apply, hc]
    · intro hmem; exact absurd (Finset.mem_univ i) hmem
  simp_rw [hk]
  by_cases hi : M none (some i) = 0
  · simp [hi]
  · have hi_pos : 0 < M none (some i) := lt_of_le_of_ne (hstoch.1 none (some i)) (Ne.symm hi)
    have hsuff_one := tsum_sum_suffixWeight_eq_one_of_pos hstoch hstar htot hi_pos
    have hsuff_sum : Summable fun k : ℕ ↦ ∑ g : Fin k → C, suffixWeight M k i g := by
      by_contra hnot
      rw [tsum_eq_zero_of_not_summable hnot] at hsuff_one; norm_num at hsuff_one
    rw [hsuff_sum.tsum_mul_left, hsuff_one, mul_one]

/-- **First-place vote preservation** (Section 4.2, L419): under any of the four random-walk
reconstitution rules `terminate`, `keepFirst`, `lerw`, or `sarw`, the generated distribution
preserves first-place candidate frequencies `Φ_R(M)_{⋆ i} = m_{⋆ i}` whenever total raw-walk
weight equals `1` (in particular for any profile succession matrix). -/
theorem iterateSuccession_none_some [Fintype C] [DecidableEq C] [Nonempty C]
    {R : GenerationRule} (hR : R = .terminate ∨ R = .keepFirst ∨ R = .lerw ∨ R = .sarw)
    {M : Matrix (Option C) (Option C) ℝ} (hstoch : ProbabilityTheory.IsStochasticMatrix M)
    (hstar : M none none = 0) (htot : ∑' w : RawWalk C, rawWalkWeight M w = 1) (i : C) :
    iterateSuccession R M none (some i) = M none (some i) := by
  rw [iterateSuccession_def, distSuccessionMatrix_apply, distExtMentionFreq_none, div_one,
    distPairFreq_def]
  simp_rw [hasAdj_none_some_iff]
  rcases hR with rfl | rfl | rfl | rfl
  · simp_rw [genBallotDist_terminate_toReal_of_sum_eq_one hstoch.1
      (sum_terminateBallotProb_eq_one_of_tsum_eq_one hstoch htot), terminateBallotProb_def]
    exact tsum_rawWalk_head_eq hstoch hstar htot terminateWalk
      (fun w ↦ by simp [coe_terminateWalk, terminatePrefix_head?, RawWalk.toList_def]) i
  · simp_rw [genBallotDist_keepFirst_toReal_of_sum_eq_one hstoch.1
      (sum_keepFirstBallotProb_eq_one_of_tsum_eq_one hstoch htot), keepFirstBallotProb_def]
    exact tsum_rawWalk_head_eq hstoch hstar htot keepFirstWalk
      (fun w ↦ by simp [coe_keepFirstWalk, keepFirstList_head?, RawWalk.toList_def]) i
  · simp_rw [genBallotDist_lerw_toReal_of_sum_eq_one hstoch.1
      (sum_lerwBallotProb_eq_one_of_tsum_eq_one hstoch htot), lerwBallotProb_def]
    exact tsum_rawWalk_head_eq hstoch hstar htot lerwWalk
      (fun w ↦ by simp [coe_lerwWalk, List.head?_loopErase, RawWalk.toList_def]) i
  · simp_rw [genBallotDist_sarw_toReal hstoch hstar, sarwBallotProb_def]
    have hrow0 := hstoch.2 none
    rw [Fintype.sum_option, hstar, zero_add] at hrow0
    have hm0 : sarwAvailMass M none ∅ = 1 := by simp [sarwAvailMass_def, hstar, hrow0]
    let s := Finset.univ.filter (fun σ : NonemptyBallot C ↦ σ.1.head? = some i)
    let t := Finset.univ.filter (fun b : Ballot C ↦ ∀ c ∈ b.1, c ∉ ({i} : Finset C))
    rw [← Finset.sum_filter]
    have hbij : ∑ σ ∈ s, sarwAux M none ∅ σ.1 =
        ∑ b ∈ t, M none (some i) * sarwAux M (some i) {i} b.1 := by
      refine Finset.sum_bij (fun σ _ ↦ ⟨σ.1.tail, σ.2.1.tail⟩) ?_ ?_ ?_ ?_
      · intro σ hσ
        have hh : σ.1.head? = some i := (Finset.mem_filter.mp hσ).2
        obtain ⟨y, ys, hy_eq⟩ := List.exists_cons_of_ne_nil σ.2.2
        have hyi : y = i := by simpa [hy_eq] using hh
        subst hyi
        have hnd : (y :: ys).Nodup := hy_eq ▸ σ.2.1
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun c hc hci ↦ ?_⟩
        rw [Finset.mem_singleton] at hci; subst hci
        have hctail : c ∈ σ.1.tail := hc
        rw [hy_eq, List.tail_cons] at hctail
        exact (List.nodup_cons.mp hnd).1 hctail
      · intro σ₁ hσ₁ σ₂ hσ₂ heq
        have hh₁ : σ₁.1.head? = some i := (Finset.mem_filter.mp hσ₁).2
        have hh₂ : σ₂.1.head? = some i := (Finset.mem_filter.mp hσ₂).2
        obtain ⟨y₁, ys₁, hy₁⟩ := List.exists_cons_of_ne_nil σ₁.2.2
        obtain ⟨y₂, ys₂, hy₂⟩ := List.exists_cons_of_ne_nil σ₂.2.2
        have hyi₁ : y₁ = i := by simpa [hy₁] using hh₁
        have hyi₂ : y₂ = i := by simpa [hy₂] using hh₂
        have htail : ys₁ = ys₂ := by
          have := congrArg Subtype.val heq; simpa [hy₁, hy₂] using this
        exact Subtype.ext (by rw [hy₁, hy₂, hyi₁, hyi₂, htail])
      · intro b hb
        have hcond : ∀ c ∈ b.1, c ∉ ({i} : Finset C) := (Finset.mem_filter.mp hb).2
        have hnd : (i :: b.1).Nodup := List.nodup_cons.mpr
          ⟨fun hm ↦ hcond i hm (Finset.mem_singleton_self i), b.2⟩
        exact ⟨⟨i :: b.1, hnd, List.cons_ne_nil i b.1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
      · intro σ hσ
        have hh : σ.1.head? = some i := (Finset.mem_filter.mp hσ).2
        obtain ⟨y, ys, hy_eq⟩ := List.exists_cons_of_ne_nil σ.2.2
        have hyi : y = i := by simpa [hy_eq] using hh
        rw [hyi] at hy_eq
        change sarwAux M none ∅ σ.1 = M none (some i) * sarwAux M (some i) {i} σ.1.tail
        rw [hy_eq, List.tail_cons, sarwAux_cons]; simp [hm0]
    rw [hbij, ← Finset.mul_sum, Finset.sum_filter,
      sum_sarwAux_eq_one hstoch.1 (Finset.univ \ ({i} : Finset C)).card (some i) {i} rfl,
      mul_one]

/-- **First-place vote preservation for profiles** (Section 4.2, L419): for any nonempty profile `P`
in which every candidate is mentioned, `Φ_R(successionMatrix P)_{⋆ i} = successionMatrix P_{⋆ i}`
for `R ∈ {terminate, keepFirst, lerw, sarw}`. -/
theorem iterateSuccession_none_some_profile [Fintype C] [DecidableEq C] [Nonempty C]
    {R : GenerationRule} (hR : R = .terminate ∨ R = .keepFirst ∨ R = .lerw ∨ R = .sarw)
    {P : Profile C} (hP : P ≠ 0) (hment : ∀ j : C, ∃ σ ∈ P, j ∈ σ.1) (i : C) :
    iterateSuccession R (successionMatrix P) none (some i) = successionMatrix P none (some i) :=
  iterateSuccession_none_some hR (isStochasticMatrix_successionMatrix hP hment)
    (successionMatrix_none_none P) (tsum_rawWalkWeight_eq_one_of_profile hP hment) i

/-- **First-place vote preservation for `maxEntropy`** (Section 4.2, L419): whenever
`maxEntropyFeasible M` is nonempty, `Φ_maxEntropy(M)_{⋆ i} = m_{⋆ i}`. -/
theorem iterateSuccession_maxEntropy_none_some [Fintype C] [DecidableEq C] [Nonempty C]
    {M : Matrix (Option C) (Option C) ℝ} (hne : (maxEntropyFeasible M).Nonempty) (i : C) :
    iterateSuccession .maxEntropy M none (some i) = M none (some i) := by
  rw [iterateSuccession_maxEntropy hne]

end FirstPlacePreservation

section BallotShrinking

variable {C : Type*}

lemma terminatePrefixAux_length_le [DecidableEq C] (seen l : List C) :
    (terminatePrefixAux seen l).length ≤ l.length := by
  induction l generalizing seen with
  | nil => simp
  | cons x xs ih =>
    simp only [terminatePrefixAux_cons, List.length_cons]
    split_ifs
    · simp
    · exact Nat.succ_le_succ (ih (x :: seen))

private lemma terminatePrefixAux_length_lt [DecidableEq C] (seen l : List C)
    (h : ¬ l.Nodup ∨ ∃ x ∈ l, x ∈ seen) :
    (terminatePrefixAux seen l).length < l.length := by
  induction l generalizing seen with
  | nil => simp at h
  | cons x xs ih =>
    simp only [terminatePrefixAux_cons, List.length_cons]
    split_ifs with hx
    · simp
    · refine Nat.succ_lt_succ (ih (x :: seen) ?_)
      rcases h with hnd | ⟨y, hy_mem, hy_seen⟩
      · rw [List.nodup_cons, not_and_or] at hnd
        rcases hnd with hmem | hxs
        · exact Or.inr ⟨x, not_not.mp hmem, List.mem_cons_self ..⟩
        · exact Or.inl hxs
      · rcases List.mem_cons.mp hy_mem with rfl | hy'
        · exact absurd hy_seen hx
        · exact Or.inr ⟨y, hy', List.mem_cons_of_mem x hy_seen⟩

lemma keepFirstAux_length_le [DecidableEq C] (seen l : List C) :
    (keepFirstAux seen l).length ≤ l.length := by
  induction l generalizing seen with
  | nil => simp
  | cons x xs ih =>
    simp only [keepFirstAux_cons, List.length_cons]
    split_ifs
    · exact Nat.le_succ_of_le (ih seen)
    · exact Nat.succ_le_succ (ih (x :: seen))

private lemma toFinset_card_lt_of_not_nodup [DecidableEq C] {l : List C} (h : ¬ l.Nodup) :
    l.toFinset.card < l.length := by
  induction l with
  | nil => exact absurd List.nodup_nil h
  | cons x xs ih =>
    rw [List.nodup_cons, not_and_or] at h
    rw [List.toFinset_cons, List.length_cons]
    by_cases hx : x ∈ xs
    · rw [Finset.insert_eq_of_mem (List.mem_toFinset.mpr hx)]
      exact Nat.lt_succ_of_le xs.toFinset_card_le
    · have hxs : ¬ xs.Nodup := h.resolve_left (not_not.mpr hx)
      rw [Finset.card_insert_of_notMem (by simpa [List.mem_toFinset] using hx)]
      exact Nat.succ_lt_succ (ih hxs)

private lemma keepFirstList_length_lt_of_not_nodup [DecidableEq C] {l : List C}
    (h : ¬ l.Nodup) : (keepFirstList l).length < l.length := by
  have hle : (keepFirstList l).length ≤ l.length := by
    rw [keepFirstList_def]; exact keepFirstAux_length_le [] l
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hfin : (keepFirstList l).toFinset = l.toFinset := by
    ext x
    simp [mem_keepFirstList_iff]
  have hcard : l.toFinset.card = l.length := by
    rw [← hfin, List.toFinset_card_of_nodup (keepFirstList_nodup l), heq]
  exact (toFinset_card_lt_of_not_nodup h).ne hcard

private lemma length_loopErase_le [DecidableEq C] (l : List C) :
    l.loopErase.length ≤ l.length := by
  have hsub : l.loopErase.toFinset ⊆ l.toFinset := fun x hx ↦
    List.mem_toFinset.mpr (List.loopErase_subset l (List.mem_toFinset.mp hx))
  calc
    l.loopErase.length = l.loopErase.toFinset.card :=
      (List.toFinset_card_of_nodup (List.nodup_loopErase l)).symm
    _ ≤ l.toFinset.card := Finset.card_le_card hsub
    _ ≤ l.length := l.toFinset_card_le

private lemma length_loopErase_lt_of_not_nodup [DecidableEq C] {l : List C} (hl : ¬ l.Nodup) :
    l.loopErase.length < l.length := by
  have hsub : l.loopErase.toFinset ⊆ l.toFinset := fun x hx ↦
    List.mem_toFinset.mpr (List.loopErase_subset l (List.mem_toFinset.mp hx))
  calc
    l.loopErase.length = l.loopErase.toFinset.card :=
      (List.toFinset_card_of_nodup (List.nodup_loopErase l)).symm
    _ ≤ l.toFinset.card := Finset.card_le_card hsub
    _ < l.length := toFinset_card_lt_of_not_nodup hl

lemma distAvgLength_fiber_eq [Fintype C] [DecidableEq C]
    {M : Matrix (Option C) (Option C) ℝ} (hstoch : ProbabilityTheory.IsStochasticMatrix M)
    (φ : RawWalk C → NonemptyBallot C)
    (hlen_le : ∀ w : RawWalk C, (φ w).1.length ≤ w.1 + 1)
    (hsum_len : Summable fun w : RawWalk C ↦ ((w.1 + 1 : ℕ) : ℝ) * rawWalkWeight M w) :
    (∑ σ : NonemptyBallot C, (σ.1.length : ℝ) *
      (∑' w : RawWalk C, if φ w = σ then rawWalkWeight M w else 0)) =
      ∑' w : RawWalk C, ((φ w).1.length : ℝ) * rawWalkWeight M w := by
  have hterm : ∀ σ : NonemptyBallot C,
      (σ.1.length : ℝ) * (∑' w : RawWalk C, if φ w = σ then rawWalkWeight M w else 0) =
        ∑' w : RawWalk C, if φ w = σ then ((φ w).1.length : ℝ) * rawWalkWeight M w else 0 :=
    fun σ ↦ by
      rw [← (summable_rawWalkWeight_fiber_of_stochastic hstoch φ σ).tsum_mul_left]
      refine tsum_congr fun w ↦ ?_
      split_ifs with hw
      · rw [hw]
      · simp
  simp_rw [hterm]
  have hsum_σ : ∀ σ : NonemptyBallot C,
      Summable fun w : RawWalk C ↦
        if φ w = σ then ((φ w).1.length : ℝ) * rawWalkWeight M w else 0 := fun σ ↦
    Summable.of_nonneg_of_le
      (fun w ↦ by
        split_ifs
        · exact mul_nonneg (Nat.cast_nonneg _) (rawWalkWeight_nonneg hstoch.1 w)
        · exact le_rfl)
      (fun w ↦ by
        split_ifs
        · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hlen_le w)
            (rawWalkWeight_nonneg hstoch.1 w)
        · exact mul_nonneg (by positivity) (rawWalkWeight_nonneg hstoch.1 w))
      hsum_len
  rw [← Summable.tsum_finsetSum fun σ _ ↦ hsum_σ σ]
  refine tsum_congr fun w ↦ ?_
  rw [Finset.sum_eq_single (φ w)]
  · simp
  · intro σ _ hne; simp [Ne.symm hne]
  · intro hmem; exact absurd (Finset.mem_univ (φ w)) hmem

private lemma isChain_pos_of_mem_profile [DecidableEq C] {P : Profile C}
    {σ : NonemptyBallot C} (hσ : σ ∈ P) :
    σ.1.IsChain (fun a b ↦ 0 < successionMatrix P (some a) (some b)) := by
  rw [List.isChain_iff_getElem]
  intro j hj
  refine successionMatrix_pos_of_adj hσ
    ((hasAdj_some_some_iff σ (σ.1[j]'(by omega)) (σ.1[j + 1]'hj)).mpr
      ⟨σ.1.take j, σ.1.drop (j + 2), ?_⟩)
  calc
    σ.1 = σ.1.take j ++ σ.1.drop j := (List.take_append_drop j σ.1).symm
    _ = σ.1.take j ++ σ.1[j]'(by omega) :: σ.1.drop (j + 1) := by
        rw [List.drop_eq_getElem_cons (by omega)]
    _ = σ.1.take j ++ σ.1[j]'(by omega) :: σ.1[j + 1]'hj :: σ.1.drop (j + 2) := by
        rw [List.drop_eq_getElem_cons hj]

private lemma exists_repeated_pos_rawWalk_of_not_ordered [DecidableEq C]
    {P : Profile C} (hment : ∀ i : C, ∃ σ ∈ P, i ∈ σ.1) (hnot_ord : ¬ IsOrderedProfile P) :
    ∃ w : RawWalk C, 0 < rawWalkWeight (successionMatrix P) w ∧ ¬ w.toList.Nodup := by
  let M := successionMatrix P
  let R : C → C → Prop := fun a b ↦ 0 < M (some a) (some b)
  have hnot_acyc : ¬ IsAcyclicMatrix M := fun hacyc ↦
    hnot_ord ((isOrderedProfile_iff_isAcyclicMatrix P).mpr hacyc)
  rw [isAcyclicMatrix_iff, not_not, hasCandidateCycle_iff] at hnot_acyc
  obtain ⟨i, hcyci⟩ := hnot_acyc
  rw [hasCandidateCycleThrough_iff] at hcyci
  obtain ⟨k, γ, hγ0, hγstep, hγclose⟩ := hcyci
  obtain ⟨σ, hσ, hi_σ⟩ := hment i
  obtain ⟨l₁, l₂, h_eq⟩ := List.append_of_mem hi_σ
  let l : List C := l₁ ++ List.ofFn γ ++ i :: l₂
  have hl_ne : l ≠ [] := by simp [l]
  have hl_pos : 0 < l.length := List.length_pos_iff.mpr hl_ne
  have hnot_nd : ¬ l.Nodup := by
    intro hnd
    dsimp only [l] at hnd
    rw [List.nodup_append] at hnd
    have hi_cyc : i ∈ List.ofFn γ := List.mem_ofFn.mpr ⟨0, hγ0⟩
    exact hnd.2.2 i (List.mem_append_right l₁ hi_cyc) i (List.mem_cons_self ..) rfl
  let w : RawWalk C := ⟨l.length - 1, fun t ↦ l[t.1]'(by omega)⟩
  have hw_list : w.toList = l :=
    List.ext_getElem (by simp [w]; omega) fun _ _ _ ↦ by
      simp only [RawWalk.toList_def, List.getElem_ofFn]; rfl
  have hhead_eq : l.head? = σ.1.head? := by
    cases l₁ with
    | nil => simp [l, h_eq, hγ0]
    | cons a l₁' => simp [l, h_eq]
  have hlast_eq : l.getLast? = σ.1.getLast? := by
    dsimp only [l]
    rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil i l₂), h_eq,
      List.getLast?_append_of_ne_nil _ (List.cons_ne_nil i l₂)]
  have hσ_chain : σ.1.IsChain R := isChain_pos_of_mem_profile hσ
  have hl1i_chain : (l₁ ++ [i]).IsChain R := by
    have h := hσ_chain
    rw [h_eq, ← List.singleton_append, ← List.append_assoc] at h
    exact (List.isChain_append.mp h).1
  have hl1_chain : l₁.IsChain R := (List.isChain_append.mp hl1i_chain).1
  have hl1_last : ∀ x ∈ l₁.getLast?, R x i := fun x hx ↦
    (List.isChain_append.mp hl1i_chain).2.2 x hx i (by simp)
  have hil2_chain : (i :: l₂).IsChain R := (List.isChain_append.mp (h_eq ▸ hσ_chain)).2.1
  have hγ_chain : (List.ofFn γ).IsChain R := by
    rw [List.isChain_iff_getElem]
    intro j hj
    have hj' : j < k := by simpa using hj
    rw [List.getElem_ofFn, List.getElem_ofFn]
    exact hγstep ⟨j, hj'⟩
  have hl_chain : l.IsChain R := by
    refine List.isChain_append.mpr ⟨List.isChain_append.mpr ⟨hl1_chain, hγ_chain, ?_⟩,
      hil2_chain, ?_⟩
    · intro x hx y hy
      have hγ_head : (List.ofFn γ).head? = some i := by
        rw [List.head?_eq_getElem?, List.getElem?_ofFn]; simp [hγ0]
      rw [hγ_head, Option.mem_some_iff] at hy
      exact hy ▸ hl1_last x hx
    · intro x hx y hy
      have hγ_last : (List.ofFn γ).getLast? = some (γ ⟨k, Nat.lt_succ_self k⟩) := by
        rw [List.getLast?_eq_getElem?, List.getElem?_ofFn]; simp
      rw [List.getLast?_append_of_ne_nil _ (by simp), hγ_last, Option.mem_some_iff] at hx
      rw [List.head?_cons, Option.mem_some_iff] at hy
      rw [← hx, ← hy, ← hγ0]; exact hγclose
  have hw_pos : 0 < rawWalkWeight M w := by
    rw [rawWalkWeight_def]
    have h0_mem : some (w.2 0) = σ.1.head? := by
      have hh : w.toList.head? = some (w.2 0) := by
        rw [RawWalk.toList_def, List.head?_eq_getElem?, List.getElem?_ofFn]; simp
      exact hh.symm.trans (hw_list.symm ▸ hhead_eq)
    have hlast_mem : some (w.2 ⟨w.1, Nat.lt_succ_self w.1⟩) = σ.1.getLast? := by
      have hg : w.toList.getLast? = some (w.2 ⟨w.1, Nat.lt_succ_self w.1⟩) := by
        rw [RawWalk.toList_def, List.getLast?_eq_getElem?, List.getElem?_ofFn]; simp
      exact hg.symm.trans (hw_list.symm ▸ hlast_eq)
    have h0_pos : 0 < M none (some (w.2 0)) :=
      successionMatrix_pos_of_adj hσ ((hasAdj_none_some_iff σ (w.2 0)).mpr h0_mem.symm)
    have hlast_pos : 0 < M (some (w.2 ⟨w.1, Nat.lt_succ_self w.1⟩)) none :=
      successionMatrix_pos_of_adj hσ
        ((hasAdj_some_none_iff σ (w.2 ⟨w.1, Nat.lt_succ_self w.1⟩)).mpr hlast_mem.symm)
    have hmid_pos : 0 < ∏ t : Fin w.1, M (some (w.2 t.castSucc)) (some (w.2 t.succ)) :=
      Finset.prod_pos fun t _ ↦ by
        have hgt := (List.isChain_iff_getElem.mp hl_chain) t.1 (by dsimp [w] at *; omega)
        simpa [R, w] using hgt
    exact mul_pos (mul_pos h0_pos hmid_pos) hlast_pos
  exact ⟨w, hw_pos, hw_list.symm ▸ hnot_nd⟩

/-- **Proposition `P:ballot_shrinking`** (Appendix B, L829–834): if `P` is a nonempty profile in
which every candidate is mentioned and `P` is not ordered, then under `terminate`, `keepFirst`, or
`lerw`, the expected generated ballot length is strictly less than `avgBallotLength P`. -/
theorem ballot_shrinking_of_not_isOrderedProfile [Fintype C] [DecidableEq C] [Nonempty C]
    {R : GenerationRule} (hR : R = .terminate ∨ R = .keepFirst ∨ R = .lerw)
    {P : Profile C} (hP : P ≠ 0) (hment : ∀ i : C, ∃ σ ∈ P, i ∈ σ.1)
    (hnot_ord : ¬ IsOrderedProfile P) :
    distAvgLength (genBallotDist R (successionMatrix P)) < avgBallotLength P := by
  let M := successionMatrix P
  have hstoch := isStochasticMatrix_successionMatrix hP hment
  have htot := tsum_rawWalkWeight_eq_one_of_profile hP hment
  have hL_eq : (∑' w : RawWalk C, ((w.1 + 1 : ℕ) : ℝ) * rawWalkWeight M w) = avgBallotLength P :=
    tsum_rawWalk_length_eq_avgBallotLength hP hment
  have hsum_len : Summable fun w : RawWalk C ↦ ((w.1 + 1 : ℕ) : ℝ) * rawWalkWeight M w := by
    by_contra hnot
    rw [tsum_eq_zero_of_not_summable hnot] at hL_eq
    have hL_pos : 0 < avgBallotLength P := by
      obtain ⟨σ, hσ⟩ := Multiset.exists_mem_of_ne_zero hP
      have hcard_pos : (0 : ℝ) < Multiset.card P := Nat.cast_pos.mpr (Multiset.card_pos.mpr hP)
      obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem hσ
      have hsum_pos : 0 < (P.map (fun τ ↦ (τ.1.length : ℝ))).sum := by
        rw [ht, Multiset.map_cons, Multiset.sum_cons]
        have ht_nn : 0 ≤ (t.map (fun τ ↦ (τ.1.length : ℝ))).sum := Multiset.sum_nonneg fun x hx ↦
          by rcases Multiset.mem_map.mp hx with ⟨τ, _, rfl⟩; exact Nat.cast_nonneg _
        linarith [show (0 : ℝ) < σ.1.length from Nat.cast_pos.mpr (List.length_pos_iff.mpr σ.2.2)]
      rw [avgBallotLength_def]; exact div_pos hsum_pos hcard_pos
    linarith
  obtain ⟨w₀, hw₀_pos, hw₀_not_nd⟩ := exists_repeated_pos_rawWalk_of_not_ordered hment hnot_ord
  have hshrink_of_rule (φ : RawWalk C → NonemptyBallot C)
      (hprob : ∀ σ, (genBallotDist R M σ).toReal =
        ∑' w, if φ w = σ then rawWalkWeight M w else 0)
      (hle : ∀ w, (φ w).1.length ≤ w.1 + 1)
      (hlt : ∀ w, ¬ w.toList.Nodup → (φ w).1.length < w.1 + 1) :
      distAvgLength (genBallotDist R M) < avgBallotLength P := by
    rw [distAvgLength_def]; simp_rw [hprob]
    rw [distAvgLength_fiber_eq hstoch φ hle hsum_len, ← hL_eq]
    have hsum_φ : Summable fun w : RawWalk C ↦ ((φ w).1.length : ℝ) * rawWalkWeight M w :=
      Summable.of_nonneg_of_le (fun w ↦ mul_nonneg (Nat.cast_nonneg _)
          (rawWalkWeight_nonneg hstoch.1 w))
        (fun w ↦ mul_le_mul_of_nonneg_right (by exact_mod_cast hle w)
          (rawWalkWeight_nonneg hstoch.1 w)) hsum_len
    exact hsum_φ.tsum_lt_tsum
      (fun w ↦ mul_le_mul_of_nonneg_right (by exact_mod_cast hle w)
        (rawWalkWeight_nonneg hstoch.1 w))
      (mul_lt_mul_of_pos_right (by exact_mod_cast hlt w₀ hw₀_not_nd) hw₀_pos) hsum_len
  rcases hR with rfl | rfl | rfl
  · refine hshrink_of_rule terminateWalk
      (fun σ ↦ by
        rw [genBallotDist_terminate_toReal_of_sum_eq_one hstoch.1
          (sum_terminateBallotProb_eq_one_of_tsum_eq_one hstoch htot), terminateBallotProb_def])
      (fun w ↦ by simpa [coe_terminateWalk, terminatePrefix_def] using
        terminatePrefixAux_length_le [] w.toList)
      (fun w hw ↦ by simpa [coe_terminateWalk, terminatePrefix_def] using
        terminatePrefixAux_length_lt [] w.toList (Or.inl hw))
  · refine hshrink_of_rule keepFirstWalk
      (fun σ ↦ by
        rw [genBallotDist_keepFirst_toReal_of_sum_eq_one hstoch.1
          (sum_keepFirstBallotProb_eq_one_of_tsum_eq_one hstoch htot), keepFirstBallotProb_def])
      (fun w ↦ by simpa [coe_keepFirstWalk, keepFirstList_def] using
        keepFirstAux_length_le [] w.toList)
      (fun w hw ↦ by simpa [coe_keepFirstWalk] using keepFirstList_length_lt_of_not_nodup hw)
  · refine hshrink_of_rule lerwWalk
      (fun σ ↦ by
        rw [genBallotDist_lerw_toReal_of_sum_eq_one hstoch.1
          (sum_lerwBallotProb_eq_one_of_tsum_eq_one hstoch htot), lerwBallotProb_def])
      (fun w ↦ by simpa [coe_lerwWalk] using length_loopErase_le w.toList)
      (fun w hw ↦ by simpa [coe_lerwWalk] using length_loopErase_lt_of_not_nodup hw)

end BallotShrinking

end Papers.arxiv_2610_33035

end
