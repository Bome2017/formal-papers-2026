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

public import Papers.arxiv_2610_33035.BallotStats
public import Papers.arxiv_2610_33035.IterationDynamics
public import Papers.arxiv_2610_33035.ProfileMetrics

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Exact Iteration Limits for Two Candidates

This module formalizes the exact two-candidate solution of the autocomplete dynamical system under
`terminate` and `sarw`, together with the two-candidate comparison function `φ` and the general
pairwise comparison heuristic `φ_{ij}`, from Section 8 (`sec:iteration`) and Appendix D
(`app:twocands`) of Duchin and Tapp (`arXiv:2610.33035v1`).

## Main declarations

- `twoCandBallot0`, `twoCandBallot1`, `twoCandBallot01`, `twoCandBallot10`,
  `nonemptyBallot_fin2_cases`: the four nonempty ballots on `Fin 2`.
- `twoCandBallotDist`, `twoCandFreq`, `empiricalDist_eq_twoCandBallotDist`,
  `distSuccessionMatrix_twoCandBallotDist`,
  `isTwoSided_distSuccessionMatrix_twoCandBallotDist_iff`: two-candidate ballot distributions,
  empirical frequencies, explicit succession-matrix entries, and the two-sidedness
  characterization.
- `genBallotDist_terminate_eq_sarw_fin2`, `genBallotDist_twoCand`: coincidence of `terminate` and
  `sarw` for two candidates and the closed-form single-step iteration map.
- `twoCandPhi`, `pairComparisonHeuristic`, `twoCandPhi_zero_bullet`,
  `pairComparisonHeuristic_twoCand_eq_twoCandPhi`: the two-candidate comparison function `φ`, its
  bullet-free specialization `c^3 - d^3`, and its identification with `φ_{01}`.
- `two_candidate_exact_limit`, `two_candidate_exact_limit_profile`: exact convergence of the
  iterated ballot distributions and succession matrices to `(α - s, β, s, 0)` when `φ > 0`,
  `(α, β - t, 0, t)` when `φ < 0`, and `(α, β, 0, 0)` when `φ = 0` (Proposition `prop:twocand`).

## Source correspondence

- Section 8 (`sec:iteration`, `prop:twocand`, bullet-free formula, and pairwise heuristic `φ_{ij}`).
- Appendix D (`app:twocands`, Proof of Proposition `prop:twocand`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_33035

section TwoCandBasics

/-- Bullet ballot `(0)` (`A`) on `Fin 2`. -/
def twoCandBallot0 : NonemptyBallot (Fin 2) := ⟨[0], by decide, by decide⟩

/-- Bullet ballot `(1)` (`B`) on `Fin 2`. -/
def twoCandBallot1 : NonemptyBallot (Fin 2) := ⟨[1], by decide, by decide⟩

/-- Complete ballot `(0, 1)` (`A` above `B`) on `Fin 2`. -/
def twoCandBallot01 : NonemptyBallot (Fin 2) := ⟨[0, 1], by decide, by decide⟩

/-- Complete ballot `(1, 0)` (`B` above `A`) on `Fin 2`. -/
def twoCandBallot10 : NonemptyBallot (Fin 2) := ⟨[1, 0], by decide, by decide⟩

@[simp]
lemma twoCandBallot0_val : twoCandBallot0.1 = [0] := by unfold twoCandBallot0; rfl

@[simp]
lemma twoCandBallot1_val : twoCandBallot1.1 = [1] := by unfold twoCandBallot1; rfl

@[simp]
lemma twoCandBallot01_val : twoCandBallot01.1 = [0, 1] := by unfold twoCandBallot01; rfl

@[simp]
lemma twoCandBallot10_val : twoCandBallot10.1 = [1, 0] := by unfold twoCandBallot10; rfl

private lemma twoCandBallot0_eq_bullet : twoCandBallot0 = bulletBallot (0 : Fin 2) :=
  Subtype.ext (by simp)

private lemma twoCandBallot1_eq_bullet : twoCandBallot1 = bulletBallot (1 : Fin 2) :=
  Subtype.ext (by simp)

private lemma twoCandBallot0_ne_1 : twoCandBallot0 ≠ twoCandBallot1 := by
  intro h; exact absurd (congrArg Subtype.val h) (by simp)

private lemma twoCandBallot0_ne_01 : twoCandBallot0 ≠ twoCandBallot01 := by
  intro h; exact absurd (congrArg Subtype.val h) (by simp)

private lemma twoCandBallot0_ne_10 : twoCandBallot0 ≠ twoCandBallot10 := by
  intro h; exact absurd (congrArg Subtype.val h) (by simp)

private lemma twoCandBallot1_ne_01 : twoCandBallot1 ≠ twoCandBallot01 := by
  intro h; exact absurd (congrArg Subtype.val h) (by simp)

private lemma twoCandBallot1_ne_10 : twoCandBallot1 ≠ twoCandBallot10 := by
  intro h; exact absurd (congrArg Subtype.val h) (by simp)

private lemma twoCandBallot01_ne_10 : twoCandBallot01 ≠ twoCandBallot10 := by
  intro h; exact absurd (congrArg Subtype.val h) (by simp)

/-- Every nonempty ballot on `Fin 2` is one of `[0]`, `[1]`, `[0, 1]`, or `[1, 0]`. -/
lemma nonemptyBallot_fin2_cases (σ : NonemptyBallot (Fin 2)) :
    σ = twoCandBallot0 ∨ σ = twoCandBallot1 ∨ σ = twoCandBallot01 ∨ σ = twoCandBallot10 := by
  rcases σ with ⟨l, hnd, hne⟩
  cases l with
  | nil => exact absurd rfl hne
  | cons x xs =>
    cases xs with
    | nil =>
      fin_cases x
      · left; exact Subtype.ext (by simp)
      · right; left; exact Subtype.ext (by simp)
    | cons y ys =>
      cases ys with
      | nil =>
        have hxy : x ≠ y := fun h ↦ (List.nodup_cons.mp hnd).1 (by simp [h])
        fin_cases x <;> fin_cases y
        · exact absurd rfl hxy
        · right; right; left; exact Subtype.ext (by simp)
        · right; right; right; exact Subtype.ext (by simp)
        · exact absurd rfl hxy
      | cons z zs =>
        have hlen := hnd.length_le_card
        simp only [Fintype.card_fin, List.length_cons] at hlen
        omega

private lemma sum_nonemptyBallot_fin2 {M : Type*} [AddCommMonoid M]
    (f : NonemptyBallot (Fin 2) → M) :
    ∑ σ : NonemptyBallot (Fin 2), f σ =
      f twoCandBallot0 + f twoCandBallot1 + f twoCandBallot01 + f twoCandBallot10 := by
  have huniv : ({twoCandBallot0, twoCandBallot1, twoCandBallot01, twoCandBallot10} :
      Finset (NonemptyBallot (Fin 2))) = Finset.univ := by
    ext σ
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_univ, iff_true]
    exact nonemptyBallot_fin2_cases σ
  rw [← huniv,
    Finset.sum_insert (by simp [twoCandBallot0_ne_1, twoCandBallot0_ne_01, twoCandBallot0_ne_10]),
    Finset.sum_insert (by simp [twoCandBallot1_ne_01, twoCandBallot1_ne_10]),
    Finset.sum_insert (by simp [twoCandBallot01_ne_10]), Finset.sum_singleton]
  abel

/-- The two-candidate ballot distribution assigning probabilities `(a, b, c, d)` to the four
ballots `[0]`, `[1]`, `[0, 1]`, `[1, 0]`. -/
noncomputable def twoCandBallotDist (a b c d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (hsum : a + b + c + d = 1) : BallotDist (Fin 2) :=
  PMF.ofFintype (fun σ : NonemptyBallot (Fin 2) ↦
    if σ = twoCandBallot0 then ENNReal.ofReal a
    else if σ = twoCandBallot1 then ENNReal.ofReal b
    else if σ = twoCandBallot01 then ENNReal.ofReal c
    else ENNReal.ofReal d) (by
      rw [sum_nonemptyBallot_fin2]
      simp only [↓reduceIte, twoCandBallot0_ne_1.symm, twoCandBallot0_ne_01.symm,
        twoCandBallot1_ne_01.symm, twoCandBallot0_ne_10.symm, twoCandBallot1_ne_10.symm,
        twoCandBallot01_ne_10.symm]
      rw [← ENNReal.ofReal_add ha hb, ← ENNReal.ofReal_add (add_nonneg ha hb) hc,
        ← ENNReal.ofReal_add (add_nonneg (add_nonneg ha hb) hc) hd, hsum, ENNReal.ofReal_one])

lemma twoCandBallotDist_apply (a b c d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (hsum : a + b + c + d = 1) (σ : NonemptyBallot (Fin 2)) :
    twoCandBallotDist a b c d ha hb hc hd hsum σ =
      if σ = twoCandBallot0 then ENNReal.ofReal a
      else if σ = twoCandBallot1 then ENNReal.ofReal b
      else if σ = twoCandBallot01 then ENNReal.ofReal c
      else ENNReal.ofReal d := by
  unfold twoCandBallotDist; rw [PMF.ofFintype_apply]

lemma twoCandBallotDist_toReal (a b c d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (hsum : a + b + c + d = 1) (σ : NonemptyBallot (Fin 2)) :
    (twoCandBallotDist a b c d ha hb hc hd hsum σ).toReal =
      if σ = twoCandBallot0 then a
      else if σ = twoCandBallot1 then b
      else if σ = twoCandBallot01 then c
      else d := by
  rw [twoCandBallotDist_apply]
  split_ifs <;> simp [ha, hb, hc, hd]

@[simp]
lemma twoCandBallotDist_toReal_0 (a b c d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (hsum : a + b + c + d = 1) :
    (twoCandBallotDist a b c d ha hb hc hd hsum twoCandBallot0).toReal = a := by
  simp [twoCandBallotDist_toReal]

@[simp]
lemma twoCandBallotDist_toReal_1 (a b c d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (hsum : a + b + c + d = 1) :
    (twoCandBallotDist a b c d ha hb hc hd hsum twoCandBallot1).toReal = b := by
  simp [twoCandBallotDist_toReal, twoCandBallot0_ne_1.symm]

@[simp]
lemma twoCandBallotDist_toReal_01 (a b c d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (hsum : a + b + c + d = 1) :
    (twoCandBallotDist a b c d ha hb hc hd hsum twoCandBallot01).toReal = c := by
  simp [twoCandBallotDist_toReal, twoCandBallot0_ne_01.symm, twoCandBallot1_ne_01.symm]

@[simp]
lemma twoCandBallotDist_toReal_10 (a b c d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (hsum : a + b + c + d = 1) :
    (twoCandBallotDist a b c d ha hb hc hd hsum twoCandBallot10).toReal = d := by
  simp [twoCandBallotDist_toReal, twoCandBallot0_ne_10.symm, twoCandBallot1_ne_10.symm,
    twoCandBallot01_ne_10.symm]

/-- Extensionality for `BallotDist (Fin 2)` against `twoCandBallotDist`. -/
lemma twoCandBallotDist_ext {ν : BallotDist (Fin 2)} {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hsum : a + b + c + d = 1)
    (h0 : (ν twoCandBallot0).toReal = a) (h1 : (ν twoCandBallot1).toReal = b)
    (h01 : (ν twoCandBallot01).toReal = c) (h10 : (ν twoCandBallot10).toReal = d) :
    ν = twoCandBallotDist a b c d ha hb hc hd hsum := by
  refine PMF.ext fun σ ↦ (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ σ)
    (PMF.apply_ne_top _ σ)).mp ?_
  rcases nonemptyBallot_fin2_cases σ with rfl | rfl | rfl | rfl <;> simp [h0, h1, h01, h10]

lemma twoCandBallotDist_eq_of_eq {a b c d a' b' c' d' : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (hsum : a + b + c + d = 1)
    (ha' : 0 ≤ a') (hb' : 0 ≤ b') (hc' : 0 ≤ c') (hd' : 0 ≤ d') (hsum' : a' + b' + c' + d' = 1)
    (ea : a = a') (eb : b = b') (ec : c = c') (ed : d = d') :
    twoCandBallotDist a b c d ha hb hc hd hsum =
      twoCandBallotDist a' b' c' d' ha' hb' hc' hd' hsum' := by
  subst ea eb ec ed; rfl

/-- Empirical share of ballot `σ` in a two-candidate profile `P`. -/
noncomputable def twoCandFreq (P : Profile (Fin 2)) (σ : NonemptyBallot (Fin 2)) : ℝ :=
  (Multiset.count σ P : ℝ) / (Multiset.card P : ℝ)

lemma twoCandFreq_def (P : Profile (Fin 2)) (σ : NonemptyBallot (Fin 2)) :
    twoCandFreq P σ = (Multiset.count σ P : ℝ) / (Multiset.card P : ℝ) := by
  unfold twoCandFreq; rfl

lemma twoCandFreq_nonneg (P : Profile (Fin 2)) (σ : NonemptyBallot (Fin 2)) :
    0 ≤ twoCandFreq P σ := by
  rw [twoCandFreq_def]; positivity

lemma sum_twoCandFreq_eq_one {P : Profile (Fin 2)} (hP : P ≠ 0) :
    twoCandFreq P twoCandBallot0 + twoCandFreq P twoCandBallot1 +
      twoCandFreq P twoCandBallot01 + twoCandFreq P twoCandBallot10 = 1 := by
  have h1 := sum_pmf_toReal_eq_one (empiricalDist P hP)
  rw [sum_nonemptyBallot_fin2] at h1
  simpa only [empiricalDist_toReal, twoCandFreq_def] using h1

/-- The empirical distribution of a nonempty two-candidate profile `P` equals
`twoCandBallotDist` evaluated at its four ballot frequencies. -/
theorem empiricalDist_eq_twoCandBallotDist (P : Profile (Fin 2)) (hP : P ≠ 0) :
    empiricalDist P hP =
      twoCandBallotDist (twoCandFreq P twoCandBallot0) (twoCandFreq P twoCandBallot1)
        (twoCandFreq P twoCandBallot01) (twoCandFreq P twoCandBallot10)
        (twoCandFreq_nonneg P _) (twoCandFreq_nonneg P _)
        (twoCandFreq_nonneg P _) (twoCandFreq_nonneg P _) (sum_twoCandFreq_eq_one hP) := by
  refine twoCandBallotDist_ext _ _ _ _ _ ?_ ?_ ?_ ?_ <;>
    simp only [empiricalDist_toReal, twoCandFreq_def]

lemma twoCandFreq_0_add_01_eq (P : Profile (Fin 2)) (hP : P ≠ 0) :
    twoCandFreq P twoCandBallot0 + twoCandFreq P twoCandBallot01 =
      successionMatrix P none (some 0) := by
  rw [← distSuccessionMatrix_empiricalDist P hP, distSuccessionMatrix_apply,
    distExtMentionFreq_none, div_one, distPairFreq_def, sum_nonemptyBallot_fin2]
  have h0 : HasAdj twoCandBallot0 none (some 0) := (hasAdj_none_some_iff _ 0).mpr (by simp)
  have h1 : ¬ HasAdj twoCandBallot1 none (some 0) := (hasAdj_none_some_iff _ 0).not.mpr (by simp)
  have h01 : HasAdj twoCandBallot01 none (some 0) := (hasAdj_none_some_iff _ 0).mpr (by simp)
  have h10 : ¬ HasAdj twoCandBallot10 none (some 0) := (hasAdj_none_some_iff _ 0).not.mpr (by simp)
  simp [h0, h1, h01, h10, twoCandFreq_def]

lemma twoCandFreq_1_add_10_eq (P : Profile (Fin 2)) (hP : P ≠ 0) :
    twoCandFreq P twoCandBallot1 + twoCandFreq P twoCandBallot10 =
      successionMatrix P none (some 1) := by
  rw [← distSuccessionMatrix_empiricalDist P hP, distSuccessionMatrix_apply,
    distExtMentionFreq_none, div_one, distPairFreq_def, sum_nonemptyBallot_fin2]
  have h0 : ¬ HasAdj twoCandBallot0 none (some 1) := (hasAdj_none_some_iff _ 1).not.mpr (by simp)
  have h1 : HasAdj twoCandBallot1 none (some 1) := (hasAdj_none_some_iff _ 1).mpr (by simp)
  have h01 : ¬ HasAdj twoCandBallot01 none (some 1) := (hasAdj_none_some_iff _ 1).not.mpr (by simp)
  have h10 : HasAdj twoCandBallot10 none (some 1) := (hasAdj_none_some_iff _ 1).mpr (by simp)
  simp [h0, h1, h01, h10, twoCandFreq_def]

private lemma hasAdj_0_1_iff_fin2 (σ : NonemptyBallot (Fin 2)) :
    HasAdj σ (some 0) (some 1) ↔ σ = twoCandBallot01 := by
  constructor
  · intro h
    obtain ⟨l₁, l₂, h_eq⟩ := (hasAdj_some_some_iff σ 0 1).mp h
    rcases nonemptyBallot_fin2_cases σ with rfl | rfl | rfl | rfl
    · have hlen := congrArg List.length h_eq; simp at hlen; omega
    · have hlen := congrArg List.length h_eq; simp at hlen; omega
    · rfl
    · cases l₁ with
      | nil => simp at h_eq
      | cons _ _ => have hlen := congrArg List.length h_eq; simp at hlen; omega
  · rintro rfl
    exact (hasAdj_some_some_iff _ 0 1).mpr ⟨[], [], by simp⟩

private lemma hasAdj_1_0_iff_fin2 (σ : NonemptyBallot (Fin 2)) :
    HasAdj σ (some 1) (some 0) ↔ σ = twoCandBallot10 := by
  constructor
  · intro h
    obtain ⟨l₁, l₂, h_eq⟩ := (hasAdj_some_some_iff σ 1 0).mp h
    rcases nonemptyBallot_fin2_cases σ with rfl | rfl | rfl | rfl
    · have hlen := congrArg List.length h_eq; simp at hlen; omega
    · have hlen := congrArg List.length h_eq; simp at hlen; omega
    · cases l₁ with
      | nil => simp at h_eq
      | cons _ _ => have hlen := congrArg List.length h_eq; simp at hlen; omega
    · rfl
  · rintro rfl
    exact (hasAdj_some_some_iff _ 1 0).mpr ⟨[], [], by simp⟩

lemma distMentionFreq_twoCandBallotDist_0 (a b c d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hsum : a + b + c + d = 1) :
    distMentionFreq (twoCandBallotDist a b c d ha hb hc hd hsum) 0 = a + c + d := by
  rw [distMentionFreq_def, sum_nonemptyBallot_fin2]
  simp only [twoCandBallot0_val, twoCandBallot1_val, twoCandBallot01_val, twoCandBallot10_val,
    List.mem_cons, Fin.isValue, List.not_mem_nil, or_false, zero_ne_one, or_self, ↓reduceIte,
    or_true, twoCandBallotDist_toReal_0, twoCandBallotDist_toReal_01, twoCandBallotDist_toReal_10]
  ring

lemma distMentionFreq_twoCandBallotDist_1 (a b c d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hsum : a + b + c + d = 1) :
    distMentionFreq (twoCandBallotDist a b c d ha hb hc hd hsum) 1 = b + c + d := by
  rw [distMentionFreq_def, sum_nonemptyBallot_fin2]
  simp only [twoCandBallot0_val, twoCandBallot1_val, twoCandBallot01_val, twoCandBallot10_val,
    List.mem_cons, Fin.isValue, List.not_mem_nil, or_false, one_ne_zero, or_self, ↓reduceIte,
    or_true, twoCandBallotDist_toReal_1, twoCandBallotDist_toReal_01, twoCandBallotDist_toReal_10]
  ring

lemma distSuccessionMatrix_twoCandBallotDist (a b c d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hsum : a + b + c + d = 1) :
    distSuccessionMatrix (twoCandBallotDist a b c d ha hb hc hd hsum) none none = 0 ∧
    distSuccessionMatrix (twoCandBallotDist a b c d ha hb hc hd hsum) none (some 0) = a + c ∧
    distSuccessionMatrix (twoCandBallotDist a b c d ha hb hc hd hsum) none (some 1) = b + d ∧
    distSuccessionMatrix (twoCandBallotDist a b c d ha hb hc hd hsum) (some 0) none =
      (a + d) / (1 - b) ∧
    distSuccessionMatrix (twoCandBallotDist a b c d ha hb hc hd hsum) (some 0) (some 0) = 0 ∧
    distSuccessionMatrix (twoCandBallotDist a b c d ha hb hc hd hsum) (some 0) (some 1) =
      c / (1 - b) ∧
    distSuccessionMatrix (twoCandBallotDist a b c d ha hb hc hd hsum) (some 1) none =
      (b + c) / (1 - a) ∧
    distSuccessionMatrix (twoCandBallotDist a b c d ha hb hc hd hsum) (some 1) (some 0) =
      d / (1 - a) ∧
    distSuccessionMatrix (twoCandBallotDist a b c d ha hb hc hd hsum) (some 1) (some 1) = 0 := by
  have h1b : a + c + d = 1 - b := by linarith
  have h1a : b + c + d = 1 - a := by linarith
  have h00 : HasAdj twoCandBallot0 none (some 0) := (hasAdj_none_some_iff _ 0).mpr (by simp)
  have h01 : ¬ HasAdj twoCandBallot1 none (some 0) := (hasAdj_none_some_iff _ 0).not.mpr (by simp)
  have h001 : HasAdj twoCandBallot01 none (some 0) := (hasAdj_none_some_iff _ 0).mpr (by simp)
  have h010 : ¬ HasAdj twoCandBallot10 none (some 0) := (hasAdj_none_some_iff _ 0).not.mpr (by simp)
  have h10 : ¬ HasAdj twoCandBallot0 none (some 1) := (hasAdj_none_some_iff _ 1).not.mpr (by simp)
  have h11 : HasAdj twoCandBallot1 none (some 1) := (hasAdj_none_some_iff _ 1).mpr (by simp)
  have h101 : ¬ HasAdj twoCandBallot01 none (some 1) := (hasAdj_none_some_iff _ 1).not.mpr (by simp)
  have h110 : HasAdj twoCandBallot10 none (some 1) := (hasAdj_none_some_iff _ 1).mpr (by simp)
  have hl00 : HasAdj twoCandBallot0 (some 0) none := (hasAdj_some_none_iff _ 0).mpr (by simp)
  have hl01 : ¬ HasAdj twoCandBallot1 (some 0) none := (hasAdj_some_none_iff _ 0).not.mpr (by simp)
  have hl001 : ¬ HasAdj twoCandBallot01 (some 0) none :=
    (hasAdj_some_none_iff _ 0).not.mpr (by simp)
  have hl010 : HasAdj twoCandBallot10 (some 0) none := (hasAdj_some_none_iff _ 0).mpr (by simp)
  have hl10 : ¬ HasAdj twoCandBallot0 (some 1) none := (hasAdj_some_none_iff _ 1).not.mpr (by simp)
  have hl11 : HasAdj twoCandBallot1 (some 1) none := (hasAdj_some_none_iff _ 1).mpr (by simp)
  have hl101 : HasAdj twoCandBallot01 (some 1) none := (hasAdj_some_none_iff _ 1).mpr (by simp)
  have hl110 : ¬ HasAdj twoCandBallot10 (some 1) none :=
    (hasAdj_some_none_iff _ 1).not.mpr (by simp)
  refine ⟨distSuccessionMatrix_diag _ none, ?_, ?_, ?_, distSuccessionMatrix_diag _ (some 0),
    ?_, ?_, ?_, distSuccessionMatrix_diag _ (some 1)⟩
  · simp [distSuccessionMatrix_apply, distPairFreq_def, sum_nonemptyBallot_fin2,
      h00, h01, h001, h010]
  · simp [distSuccessionMatrix_apply, distPairFreq_def, sum_nonemptyBallot_fin2,
      h10, h11, h101, h110]
  · simp [distSuccessionMatrix_apply, distMentionFreq_twoCandBallotDist_0,
      distPairFreq_def, sum_nonemptyBallot_fin2, hl00, hl01, hl001, hl010, h1b]
  · simp [distSuccessionMatrix_apply, distMentionFreq_twoCandBallotDist_0,
      distPairFreq_def, hasAdj_0_1_iff_fin2, h1b]
  · simp [distSuccessionMatrix_apply, distMentionFreq_twoCandBallotDist_1,
      distPairFreq_def, sum_nonemptyBallot_fin2, hl10, hl11, hl101, hl110, h1a]
  · simp [distSuccessionMatrix_apply, distMentionFreq_twoCandBallotDist_1,
      distPairFreq_def, hasAdj_1_0_iff_fin2, h1a]

/-- A two-candidate ballot distribution has a two-sided succession matrix iff `a + c > 0`,
`b + d > 0`, `a + d > 0`, and `b + c > 0`. -/
theorem isTwoSided_distSuccessionMatrix_twoCandBallotDist_iff (a b c d : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (hsum : a + b + c + d = 1) :
    IsTwoSided (distSuccessionMatrix (twoCandBallotDist a b c d ha hb hc hd hsum)) ↔
      0 < a + c ∧ 0 < b + d ∧ 0 < a + d ∧ 0 < b + c := by
  have hm := distSuccessionMatrix_twoCandBallotDist a b c d ha hb hc hd hsum
  have h1b : 1 - b = a + c + d := by linarith
  have h1a : 1 - a = b + c + d := by linarith
  rw [isTwoSided_iff]
  constructor
  · rintro ⟨hnone, hsome⟩
    have h0 := hnone 0
    have h1 := hnone 1
    have hs0 := hsome 0
    have hs1 := hsome 1
    rw [hm.2.1] at h0
    rw [hm.2.2.1] at h1
    rw [hm.2.2.2.1, h1b] at hs0
    rw [hm.2.2.2.2.2.2.1, h1a] at hs1
    have had_pos : 0 < a + d := by
      by_contra! hle
      have hz : a + d = 0 := le_antisymm hle (add_nonneg ha hd)
      simp [hz] at hs0
    have hbc_pos : 0 < b + c := by
      by_contra! hle
      have hz : b + c = 0 := le_antisymm hle (add_nonneg hb hc)
      simp [hz] at hs1
    exact ⟨h0, h1, had_pos, hbc_pos⟩
  · rintro ⟨hac, hbd, had, hbc⟩
    have hden0 : 0 < 1 - b := by linarith
    have hden1 : 0 < 1 - a := by linarith
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i
      · exact hm.2.1 ▸ hac
      · exact hm.2.2.1 ▸ hbd
    · fin_cases i
      · change 0 < distSuccessionMatrix _ (some 0) none
        rw [hm.2.2.2.1]; exact div_pos had hden0
      · change 0 < distSuccessionMatrix _ (some 1) none
        rw [hm.2.2.2.2.2.2.1]; exact div_pos hbc hden1

/-- Any ballot distribution whose succession matrix is two-sided has positive mentions for every
candidate. -/
lemma hasPositiveMentions_of_isTwoSided_distSuccessionMatrix {C : Type*} [Fintype C]
    [DecidableEq C] {ν : BallotDist C} (htwo : IsTwoSided (distSuccessionMatrix ν)) :
    HasPositiveMentions ν := by
  rw [hasPositiveMentions_iff]
  intro i
  have hpos := ((isTwoSided_iff _).mp htwo).2 i
  rw [distSuccessionMatrix_apply, distExtMentionFreq_some] at hpos
  by_contra! hle
  have hnn : 0 ≤ distMentionFreq ν i := by
    rw [distMentionFreq_def]
    exact Finset.sum_nonneg fun σ _ ↦ by
      split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
  have hz : distMentionFreq ν i = 0 := le_antisymm hle hnn
  simp [hz] at hpos

end TwoCandBasics

section TwoCandCoincidence

private def pairBallot (u v : Fin 2) (huv : u ≠ v) : NonemptyBallot (Fin 2) :=
  ⟨[u, v], List.nodup_cons.mpr ⟨by simp [huv], List.nodup_singleton v⟩, List.cons_ne_nil u [v]⟩

@[simp]
private lemma pairBallot_val (u v : Fin 2) (huv : u ≠ v) : (pairBallot u v huv).1 = [u, v] := rfl

private lemma fin2_mem_two (u v : Fin 2) (huv : u ≠ v) (z : Fin 2) : z = u ∨ z = v := by
  fin_cases u <;> fin_cases v <;> fin_cases z <;> simp_all

private lemma rawWalkWeight_zero_of_step_zero' {C : Type*} {M : Matrix (Option C) (Option C) ℝ}
    {w : RawWalk C} (t : Fin w.1) (hzero : M (some (w.2 t.castSucc)) (some (w.2 t.succ)) = 0) :
    rawWalkWeight M w = 0 := by
  rw [rawWalkWeight_def]
  have hprod : (∏ s : Fin w.1, M (some (w.2 s.castSucc)) (some (w.2 s.succ))) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ t) hzero
  simp [hprod]

private lemma terminateBallotProb_fin2_bullet {M : Matrix (Option (Fin 2)) (Option (Fin 2)) ℝ}
    (hdiag : ∀ x : Option (Fin 2), M x x = 0) (u : Fin 2) :
    terminateBallotProb M (bulletBallot u) = M none (some u) * M (some u) none := by
  let w₀ : RawWalk (Fin 2) := ⟨0, fun _ ↦ u⟩
  have hw₀ : terminateWalk w₀ = bulletBallot u := Subtype.ext (by
    simp [w₀, coe_terminateWalk, terminatePrefix_def, RawWalk.toList_def])
  have hcongr : ∀ w : RawWalk (Fin 2),
      (if terminateWalk w = bulletBallot u then rawWalkWeight M w else 0) =
        if w = w₀ then M none (some u) * M (some u) none else 0 := by
    intro w
    by_cases hw : w = w₀
    · subst hw; simp [hw₀, rawWalkWeight_def, w₀]
    · simp only [hw, ↓reduceIte]
      split_ifs with ht
      · have hval : (terminateWalk w).1 = [u] := by simpa using congrArg Subtype.val ht
        rcases w with ⟨k, f⟩
        cases k with
        | zero =>
          exfalso; apply hw
          have hf0 : f 0 = u := by
            simpa [coe_terminateWalk, terminatePrefix_head?, RawWalk.toList_def] using
              congrArg List.head? hval
          refine Sigma.ext rfl (heq_of_eq (funext fun i ↦ ?_))
          fin_cases i; exact hf0
        | succ s =>
          have hf0 : f 0 = u := by
            simpa [coe_terminateWalk, terminatePrefix_head?, RawWalk.toList_def] using
              congrArg List.head? hval
          have hf1 : f 1 = u := by
            by_contra hne
            have hlist : RawWalk.toList ⟨s + 1, f⟩ =
                f 0 :: f 1 :: List.ofFn (fun i : Fin s ↦ f ⟨i.1 + 2, by omega⟩) := by
              rw [RawWalk.toList_def, List.ofFn_succ, List.ofFn_succ]; rfl
            simp only [coe_terminateWalk, hlist, terminatePrefix_def, terminatePrefixAux_cons,
              List.not_mem_nil, ↓reduceIte, List.mem_singleton, hf0, hne] at hval
            have hlen := congrArg List.length hval
            simp at hlen
          have hstep0 : M (some (f (0 : Fin (s + 1)).castSucc))
              (some (f (0 : Fin (s + 1)).succ)) = 0 := by
            rw [Fin.castSucc_zero, Fin.succ_zero_eq_one, hf0, hf1]
            exact hdiag (some u)
          exact rawWalkWeight_zero_of_step_zero' (0 : Fin (s + 1)) hstep0
      · rfl
  rw [terminateBallotProb_def]
  simp_rw [hcongr]
  exact tsum_ite_eq w₀ (fun _ ↦ M none (some u) * M (some u) none)

private lemma terminateWalk_fin2_pair_iff {u v : Fin 2} (huv : u ≠ v) (s : ℕ)
    (f : Fin (1 + s + 1) → Fin 2) :
    terminateWalk ⟨1 + s, f⟩ = pairBallot u v huv ↔ f 0 = u ∧ f 1 = v := by
  have hlist : RawWalk.toList ⟨1 + s, f⟩ =
      f 0 :: f 1 :: List.ofFn (fun i : Fin s ↦ f ⟨i.1 + 2, by omega⟩) := by
    rw [RawWalk.toList_def]
    refine List.ext_getElem (by simp; omega) fun n hn1 hn2 ↦ ?_
    rcases n with _ | _ | n <;> simp
  constructor
  · intro h
    have hval : (terminateWalk ⟨1 + s, f⟩).1 = [u, v] := by
      simpa [pairBallot_val] using congrArg Subtype.val h
    have hf0 : f 0 = u := by
      simpa [coe_terminateWalk, terminatePrefix_head?, RawWalk.toList_def] using
        congrArg List.head? hval
    have hne : f 1 ≠ f 0 := by
      intro heq
      simp only [coe_terminateWalk, hlist, terminatePrefix_def, terminatePrefixAux_cons,
        List.not_mem_nil, ↓reduceIte, List.mem_singleton, heq] at hval
      have hlen := congrArg List.length hval
      simp at hlen
    have hrest : terminatePrefixAux [f 1, f 0]
        (List.ofFn (fun i : Fin s ↦ f ⟨i.1 + 2, by omega⟩)) = [] := by
      cases hr : List.ofFn (fun i : Fin s ↦ f ⟨i.1 + 2, by omega⟩) with
      | nil => simp
      | cons z zs =>
        rw [terminatePrefixAux_cons]
        have hz : z ∈ ([f 1, f 0] : List (Fin 2)) := by
          rcases fin2_mem_two (f 0) (f 1) hne.symm z with rfl | rfl <;> simp
        simp [hz]
    simp only [coe_terminateWalk, hlist, terminatePrefix_def, terminatePrefixAux_cons,
      List.not_mem_nil, ↓reduceIte, List.mem_singleton, hne, hrest, List.cons.injEq,
      and_true] at hval
    exact ⟨hf0, hval.2⟩
  · rintro ⟨hf0, hf1⟩
    apply Subtype.ext
    have hrest : terminatePrefixAux [f 1, f 0]
        (List.ofFn (fun i : Fin s ↦ f ⟨i.1 + 2, by omega⟩)) = [] := by
      cases hr : List.ofFn (fun i : Fin s ↦ f ⟨i.1 + 2, by omega⟩) with
      | nil => simp
      | cons z zs =>
        rw [terminatePrefixAux_cons]
        have hz : z ∈ ([f 1, f 0] : List (Fin 2)) := by
          rcases fin2_mem_two u v huv z with rfl | rfl <;> simp [hf0, hf1]
        simp [hz]
    simp only [coe_terminateWalk, hlist, terminatePrefix_def, terminatePrefixAux_cons,
      List.not_mem_nil, ↓reduceIte, List.mem_singleton, hrest]
    simp [hf0, hf1, huv.symm]

private lemma summable_sum_suffixWeight {C : Type*} [Fintype C] [Nonempty C]
    {M : Matrix (Option C) (Option C) ℝ} (hstoch : ProbabilityTheory.IsStochasticMatrix M)
    (htwo : IsTwoSided M) (c : C) :
    Summable fun s : ℕ ↦ ∑ g : Fin s → C, suffixWeight M s c g := by
  by_contra hnot
  have h1 := tsum_sum_suffixWeight_eq_one hstoch htwo c
  rw [tsum_eq_zero_of_not_summable hnot] at h1
  norm_num at h1

private lemma terminateBallotProb_fin2_pair {M : Matrix (Option (Fin 2)) (Option (Fin 2)) ℝ}
    (hstoch : ProbabilityTheory.IsStochasticMatrix M) (htwo : IsTwoSided M)
    {u v : Fin 2} (huv : u ≠ v) :
    terminateBallotProb M (pairBallot u v huv) = M none (some u) * M (some u) (some v) := by
  let σ := pairBallot u v huv
  let F : ℕ → ℝ := fun k ↦
    ∑' f : Fin (k + 1) → Fin 2, if terminateWalk ⟨k, f⟩ = σ then rawWalkWeight M ⟨k, f⟩ else 0
  have hsum_w : Summable fun w : RawWalk (Fin 2) ↦
      if terminateWalk w = σ then rawWalkWeight M w else 0 :=
    summable_rawWalkWeight_fiber hstoch htwo terminateWalk σ
  have hsum_k : Summable F :=
    ((summable_sigma_of_nonneg (fun w ↦ by
      split_ifs <;> [exact rawWalkWeight_nonneg hstoch.1 w; exact le_rfl])).mp hsum_w).2
  have hF0 : F 0 = 0 := by
    rw [show F 0 = ∑ f : Fin 1 → Fin 2, _ from tsum_fintype _]
    refine Finset.sum_eq_zero fun f _ ↦ ?_
    have hne : terminateWalk ⟨0, f⟩ ≠ σ := by
      intro heq
      have hlen := congrArg (fun τ : NonemptyBallot (Fin 2) ↦ τ.1.length) heq
      have hle := terminatePrefixAux_length_le [] (RawWalk.toList ⟨0, f⟩)
      simp only [RawWalk.length_toList, zero_add] at hle
      simp only [σ, coe_terminateWalk, terminatePrefix_def, pairBallot_val, List.length_cons,
        List.length_nil] at hlen
      omega
    simp [hne]
  have hprob_eq : terminateBallotProb M σ = ∑' s : ℕ, F (1 + s) := by
    rw [terminateBallotProb_def, hsum_w.tsum_sigma' (fun _ ↦ (hasSum_fintype _).summable),
      hsum_k.tsum_eq_zero_add, hF0, zero_add]
    exact tsum_congr fun s ↦ congrArg F (Nat.add_comm s 1)
  have hFs : ∀ s : ℕ, F (1 + s) =
      (M none (some u) * M (some u) (some v)) * ∑ g : Fin s → Fin 2, suffixWeight M s v g := by
    intro s
    dsimp only [F, σ]
    rw [tsum_fintype]
    simp_rw [terminateWalk_fin2_pair_iff huv s]
    rw [← Finset.sum_filter, Finset.mul_sum]
    symm
    refine Finset.sum_bij (fun (g : Fin s → Fin 2) _ ↦
        fun i : Fin (1 + s + 1) ↦ Fin.append ![u, v] g (i.cast (Nat.add_right_comm 1 1 s).symm))
      ?_ ?_ ?_ ?_
    · intro g _
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · dsimp only
        rw [show (0 : Fin (1 + s + 1)).cast (Nat.add_right_comm 1 1 s).symm =
            Fin.castAdd s (0 : Fin (1 + 1)) from Fin.ext rfl, Fin.append_left]; rfl
      · dsimp only
        rw [show (1 : Fin (1 + s + 1)).cast (Nat.add_right_comm 1 1 s).symm =
            Fin.castAdd s (1 : Fin (1 + 1)) from
              Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : 1 < 1 + s + 1)]),
          Fin.append_left]; rfl
    · intro g₁ _ g₂ _ heq
      funext j
      have h1 := congrFun heq ⟨1 + 1 + j.1, by omega⟩
      have hj1 : (⟨1 + 1 + j.1, by omega⟩ : Fin (1 + s + 1)).cast
          (Nat.add_right_comm 1 1 s).symm = Fin.natAdd (1 + 1) j := Fin.ext rfl
      simpa only [hj1, Fin.append_right] using h1
    · intro f hf
      obtain ⟨_, hf0, hf1⟩ := Finset.mem_filter.mp hf
      refine ⟨fun j : Fin s ↦ f ⟨1 + 1 + j.1, by omega⟩, Finset.mem_univ _, funext fun i ↦ ?_⟩
      by_cases hi : i.1 < 2
      · rw [show i.cast (Nat.add_right_comm 1 1 s).symm = Fin.castAdd s ⟨i.1, hi⟩ from
            Fin.ext rfl, Fin.append_left]
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi0 | hi1
        · have hi_eq : i.1 = 0 := by omega
          have hidx : (⟨i.1, hi⟩ : Fin 2) = 0 := Fin.ext hi_eq
          have hi' : i = 0 := Fin.ext (by simp [hi_eq])
          rw [hidx, hi', hf0]; rfl
        · have hidx : (⟨i.1, hi⟩ : Fin 2) = 1 := Fin.ext hi1
          have hi' : i = 1 := Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : 1 < 1 + s + 1), hi1])
          rw [hidx, hi', hf1]; rfl
      · let j : Fin s := ⟨i.1 - 2, by have := i.isLt; omega⟩
        rw [show i.cast (Nat.add_right_comm 1 1 s).symm = Fin.natAdd (1 + 1) j from
            Fin.ext (by simp [j]; omega), Fin.append_right]
        exact congrArg f (Fin.ext (by simp [j]; omega))
    · intro g _
      rw [rawWalkWeight_split M 1 s ![u, v] g]
      have hopen : openWalkWeight M 1 ![u, v] = M none (some u) * M (some u) (some v) := by
        simp [openWalkWeight_def]
      have hlast : (![u, v] : Fin 2 → Fin 2) ⟨1, Nat.lt_succ_self 1⟩ = v := rfl
      rw [hopen, hlast]
  rw [hprob_eq]
  simp_rw [hFs]
  rw [(summable_sum_suffixWeight hstoch htwo v).tsum_mul_left,
    tsum_sum_suffixWeight_eq_one hstoch htwo v, mul_one]

private lemma sarwAvailMass_none_empty {C : Type*} [Fintype C] [DecidableEq C]
    {M : Matrix (Option C) (Option C) ℝ} (hstoch : ProbabilityTheory.IsStochasticMatrix M)
    (hstar : M none none = 0) :
    sarwAvailMass M none ∅ = 1 := by
  have hrow := hstoch.2 none
  rw [Fintype.sum_option, hstar, zero_add] at hrow
  simp [sarwAvailMass_def, hstar, hrow]

private lemma sarwAvailMass_fin2_singleton {M : Matrix (Option (Fin 2)) (Option (Fin 2)) ℝ}
    (hstoch : ProbabilityTheory.IsStochasticMatrix M) (hdiag : ∀ x : Option (Fin 2), M x x = 0)
    (u : Fin 2) :
    sarwAvailMass M (some u) {u} = 1 := by
  have hrow := hstoch.2 (some u)
  rw [Fintype.sum_option] at hrow
  have hsum_eq : ∑ c ∈ Finset.univ \ ({u} : Finset (Fin 2)), M (some u) (some c) =
      ∑ c : Fin 2, M (some u) (some c) := by
    rw [← Finset.sum_sdiff (Finset.subset_univ ({u} : Finset (Fin 2)))]
    simp [hdiag (some u)]
  rw [sarwAvailMass_def, hsum_eq, hrow]

private lemma sarwAvailMass_fin2_insert {M : Matrix (Option (Fin 2)) (Option (Fin 2)) ℝ}
    {u v : Fin 2} (huv : u ≠ v) :
    sarwAvailMass M (some v) (insert v {u}) = M (some v) none := by
  have hemp : Finset.univ \ insert v ({u} : Finset (Fin 2)) = ∅ := by
    ext z
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Finset.notMem_empty, iff_false, not_not]
    exact (fin2_mem_two u v huv z).symm
  simp [sarwAvailMass_def, hemp]

private lemma sarwBallotProb_fin2_bullet {M : Matrix (Option (Fin 2)) (Option (Fin 2)) ℝ}
    (hstoch : ProbabilityTheory.IsStochasticMatrix M) (hdiag : ∀ x : Option (Fin 2), M x x = 0)
    (u : Fin 2) :
    sarwBallotProb M (bulletBallot u) = M none (some u) * M (some u) none := by
  rw [sarwBallotProb_def, bulletBallot_val, sarwAux_cons, sarwAux_nil]
  simp [sarwAvailMass_none_empty hstoch (hdiag none), sarwAvailMass_fin2_singleton hstoch hdiag u]

private lemma sarwBallotProb_fin2_pair {M : Matrix (Option (Fin 2)) (Option (Fin 2)) ℝ}
    (hstoch : ProbabilityTheory.IsStochasticMatrix M) (htwo : IsTwoSided M)
    (hdiag : ∀ x : Option (Fin 2), M x x = 0) {u v : Fin 2} (huv : u ≠ v) :
    sarwBallotProb M (pairBallot u v huv) = M none (some u) * M (some u) (some v) := by
  rw [sarwBallotProb_def, pairBallot_val, sarwAux_cons, sarwAux_cons, sarwAux_nil]
  have hm0 := sarwAvailMass_none_empty hstoch (hdiag none)
  have hm1 := sarwAvailMass_fin2_singleton hstoch hdiag u
  have hm2 : sarwAvailMass M (some v) (insert v ({u} : Finset (Fin 2))) = M (some v) none :=
    sarwAvailMass_fin2_insert huv
  have hpos : M (some v) none ≠ 0 := (((isTwoSided_iff M).mp htwo).2 v).ne'
  simp [hm0, hm1, hm2, huv.symm, hpos]

/-- For two candidates, `terminate` and `sarw` induce the exact same ballot distribution on any
row-stochastic two-sided zero-diagonal matrix (`sec:iteration`, `app:twocands`). -/
theorem genBallotDist_terminate_eq_sarw_fin2 {M : Matrix (Option (Fin 2)) (Option (Fin 2)) ℝ}
    (hstoch : ProbabilityTheory.IsStochasticMatrix M) (htwo : IsTwoSided M)
    (hdiag : ∀ x : Option (Fin 2), M x x = 0) :
    genBallotDist .terminate M = genBallotDist .sarw M := by
  have hstar : M none none = 0 := hdiag none
  refine PMF.ext fun σ ↦ (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ σ)
    (PMF.apply_ne_top _ σ)).mp ?_
  rw [genBallotDist_terminate_toReal hstoch htwo hstar, genBallotDist_sarw_toReal hstoch hstar]
  rcases nonemptyBallot_fin2_cases σ with rfl | rfl | rfl | rfl
  · rw [twoCandBallot0_eq_bullet, terminateBallotProb_fin2_bullet hdiag 0,
      sarwBallotProb_fin2_bullet hstoch hdiag 0]
  · rw [twoCandBallot1_eq_bullet, terminateBallotProb_fin2_bullet hdiag 1,
      sarwBallotProb_fin2_bullet hstoch hdiag 1]
  · have h01 : twoCandBallot01 = pairBallot 0 1 (by decide) := Subtype.ext (by simp)
    rw [h01, terminateBallotProb_fin2_pair hstoch htwo (by decide),
      sarwBallotProb_fin2_pair hstoch htwo hdiag (by decide)]
  · have h10 : twoCandBallot10 = pairBallot 1 0 (by decide) := Subtype.ext (by simp)
    rw [h10, terminateBallotProb_fin2_pair hstoch htwo (by decide),
      sarwBallotProb_fin2_pair hstoch htwo hdiag (by decide)]

/-- Closed-form single-step update of `twoCandBallotDist a b c d` under `R = .terminate` or
`R = .sarw`: `(a, b, c, d) ↦ (α - c', β - d', c', d')` with `c' = α c / (α + d)` and
`d' = β d / (β + c)` (`app:twocands`). -/
theorem genBallotDist_twoCand {R : GenerationRule} (hR : R = .terminate ∨ R = .sarw)
    (a b c d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hsum : a + b + c + d = 1)
    (htwo : IsTwoSided (distSuccessionMatrix (twoCandBallotDist a b c d ha hb hc hd hsum))) :
    let α := a + c
    let β := b + d
    let c' := α * c / (α + d)
    let d' := β * d / (β + c)
    ∃ (ha' : 0 ≤ α - c') (hb' : 0 ≤ β - d') (hc' : 0 ≤ c') (hd' : 0 ≤ d')
      (hsum' : (α - c') + (β - d') + c' + d' = 1),
      genBallotDist R (distSuccessionMatrix (twoCandBallotDist a b c d ha hb hc hd hsum)) =
        twoCandBallotDist (α - c') (β - d') c' d' ha' hb' hc' hd' hsum' := by
  intro α β c' d'
  have htwo_iff := (isTwoSided_distSuccessionMatrix_twoCandBallotDist_iff a b c d
    ha hb hc hd hsum).mp htwo
  have hα : 0 < α := htwo_iff.1
  have hβ : 0 < β := htwo_iff.2.1
  have hden0 : 0 < α + d := by linarith
  have hden1 : 0 < β + c := by linarith
  have hc' : 0 ≤ c' := div_nonneg (mul_nonneg hα.le hc) hden0.le
  have hd' : 0 ≤ d' := div_nonneg (mul_nonneg hβ.le hd) hden1.le
  have ha' : 0 ≤ α - c' := by
    have hle : c' ≤ α := by
      dsimp only [c']; rw [div_le_iff₀ hden0]
      nlinarith [mul_le_mul_of_nonneg_left (show c ≤ α + d by linarith) hα.le]
    linarith
  have hb' : 0 ≤ β - d' := by
    have hle : d' ≤ β := by
      dsimp only [d']; rw [div_le_iff₀ hden1]
      nlinarith [mul_le_mul_of_nonneg_left (show d ≤ β + c by linarith) hβ.le]
    linarith
  have hsum' : (α - c') + (β - d') + c' + d' = 1 := by dsimp only [α, β]; linarith
  refine ⟨ha', hb', hc', hd', hsum', ?_⟩
  let ν := twoCandBallotDist a b c d ha hb hc hd hsum
  have hment : HasPositiveMentions ν := hasPositiveMentions_of_isTwoSided_distSuccessionMatrix htwo
  have hstoch : ProbabilityTheory.IsStochasticMatrix (distSuccessionMatrix ν) :=
    isStochasticMatrix_distSuccessionMatrix hment
  have hdiag : ∀ x : Option (Fin 2), distSuccessionMatrix ν x x = 0 := distSuccessionMatrix_diag ν
  have hsarw_eq : genBallotDist R (distSuccessionMatrix ν) =
      genBallotDist .sarw (distSuccessionMatrix ν) := by
    rcases hR with rfl | rfl
    · exact genBallotDist_terminate_eq_sarw_fin2 hstoch htwo hdiag
    · rfl
  rw [hsarw_eq]
  have hm := distSuccessionMatrix_twoCandBallotDist a b c d ha hb hc hd hsum
  have h1b : 1 - b = α + d := by dsimp only [α]; linarith
  have h1a : 1 - a = β + c := by dsimp only [β]; linarith
  refine twoCandBallotDist_ext ha' hb' hc' hd' hsum' ?_ ?_ ?_ ?_
  · rw [genBallotDist_sarw_toReal hstoch (hdiag none), twoCandBallot0_eq_bullet,
      sarwBallotProb_fin2_bullet hstoch hdiag 0]
    dsimp only [ν]; rw [hm.2.1, hm.2.2.2.1, h1b]
    change α * ((a + d) / (α + d)) = α - α * c / (α + d)
    rw [show a + d = α + d - c by dsimp only [α]; ring]
    field_simp [hden0.ne']
  · rw [genBallotDist_sarw_toReal hstoch (hdiag none), twoCandBallot1_eq_bullet,
      sarwBallotProb_fin2_bullet hstoch hdiag 1]
    dsimp only [ν]; rw [hm.2.2.1, hm.2.2.2.2.2.2.1, h1a]
    change β * ((b + c) / (β + c)) = β - β * d / (β + c)
    rw [show b + c = β + c - d by dsimp only [β]; ring]
    field_simp [hden1.ne']
  · have h01 : twoCandBallot01 = pairBallot 0 1 (by decide) := Subtype.ext (by simp)
    rw [genBallotDist_sarw_toReal hstoch (hdiag none), h01,
      sarwBallotProb_fin2_pair hstoch htwo hdiag (by decide)]
    dsimp only [ν]; rw [hm.2.1, hm.2.2.2.2.2.1, h1b]
    change α * (c / (α + d)) = α * c / (α + d); ring
  · have h10 : twoCandBallot10 = pairBallot 1 0 (by decide) := Subtype.ext (by simp)
    rw [genBallotDist_sarw_toReal hstoch (hdiag none), h10,
      sarwBallotProb_fin2_pair hstoch htwo hdiag (by decide)]
    dsimp only [ν]; rw [hm.2.2.1, hm.2.2.2.2.2.2.2.1, h1a]
    change β * (d / (β + c)) = β * d / (β + c); ring

end TwoCandCoincidence

section TwoCandComparison

/-- The two-candidate comparison function
`φ(a, b, c, d) = (a + c)^2 * (c / (1 - b)) - (b + d)^2 * (d / (1 - a))`
determining the exact limit direction (Section 8, Proposition `prop:twocand`). -/
noncomputable def twoCandPhi (a b c d : ℝ) : ℝ :=
  (a + c) ^ 2 * (c / (1 - b)) - (b + d) ^ 2 * (d / (1 - a))

lemma twoCandPhi_def (a b c d : ℝ) :
    twoCandPhi a b c d = (a + c) ^ 2 * (c / (1 - b)) - (b + d) ^ 2 * (d / (1 - a)) := by
  unfold twoCandPhi; rfl

/-- The pairwise comparison heuristic `φ_{ij} = M_{⋆i}^2 M_{ij} - M_{⋆j}^2 M_{ji}` generalizing
`twoCandPhi` to multi-candidate succession matrices (Section 8). -/
noncomputable def pairComparisonHeuristic {C : Type*} (M : Matrix (Option C) (Option C) ℝ)
    (i j : C) : ℝ :=
  M none (some i) ^ 2 * M (some i) (some j) - M none (some j) ^ 2 * M (some j) (some i)

lemma pairComparisonHeuristic_def {C : Type*} (M : Matrix (Option C) (Option C) ℝ) (i j : C) :
    pairComparisonHeuristic M i j =
      M none (some i) ^ 2 * M (some i) (some j) - M none (some j) ^ 2 * M (some j) (some i) := by
  unfold pairComparisonHeuristic; rfl

/-- When there are no bullet votes (`a = b = 0`), `twoCandPhi 0 0 c d` reduces to `c^3 - d^3`. -/
theorem twoCandPhi_zero_bullet (c d : ℝ) :
    twoCandPhi 0 0 c d = c ^ 3 - d ^ 3 := by
  rw [twoCandPhi_def]; ring

private lemma twoCandPhi_swap (a b c d : ℝ) :
    twoCandPhi b a d c = -twoCandPhi a b c d := by
  rw [twoCandPhi_def, twoCandPhi_def]; ring

/-- The pairwise comparison heuristic `pairComparisonHeuristic _ 0 1` on a two-candidate
succession matrix agrees identically with `twoCandPhi`. -/
theorem pairComparisonHeuristic_twoCand_eq_twoCandPhi (a b c d : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (hsum : a + b + c + d = 1) :
    pairComparisonHeuristic (distSuccessionMatrix (twoCandBallotDist a b c d ha hb hc hd hsum))
        0 1 =
      twoCandPhi a b c d := by
  have hm := distSuccessionMatrix_twoCandBallotDist a b c d ha hb hc hd hsum
  rw [pairComparisonHeuristic_def, twoCandPhi_def, hm.2.1, hm.2.2.1, hm.2.2.2.2.2.1,
    hm.2.2.2.2.2.2.2.1]

end TwoCandComparison

section TwoCandLimit

private noncomputable def twoCandStep (α β : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (α * p.1 / (α + p.2), β * p.2 / (β + p.1))

private lemma twoCandStep_swap (α β : ℝ) (p : ℝ × ℝ) :
    Prod.swap (twoCandStep α β p) = twoCandStep β α (Prod.swap p) := by
  simp [twoCandStep, Prod.swap]

private noncomputable def twoCandSeqC (α β c₀ d₀ : ℝ) (n : ℕ) : ℝ :=
  ((twoCandStep α β)^[n] (c₀, d₀)).1

private noncomputable def twoCandSeqD (α β c₀ d₀ : ℝ) (n : ℕ) : ℝ :=
  ((twoCandStep α β)^[n] (c₀, d₀)).2

private lemma twoCandSeqC_zero (α β c₀ d₀ : ℝ) : twoCandSeqC α β c₀ d₀ 0 = c₀ := rfl

private lemma twoCandSeqD_zero (α β c₀ d₀ : ℝ) : twoCandSeqD α β c₀ d₀ 0 = d₀ := rfl

private lemma twoCandSeqC_succ (α β c₀ d₀ : ℝ) (n : ℕ) :
    twoCandSeqC α β c₀ d₀ (n + 1) =
      α * twoCandSeqC α β c₀ d₀ n / (α + twoCandSeqD α β c₀ d₀ n) := by
  simp [twoCandSeqC, twoCandSeqD, Function.iterate_succ_apply', twoCandStep]

private lemma twoCandSeqD_succ (α β c₀ d₀ : ℝ) (n : ℕ) :
    twoCandSeqD α β c₀ d₀ (n + 1) =
      β * twoCandSeqD α β c₀ d₀ n / (β + twoCandSeqC α β c₀ d₀ n) := by
  simp [twoCandSeqC, twoCandSeqD, Function.iterate_succ_apply', twoCandStep]

private lemma twoCandSeq_swap (α β c₀ d₀ : ℝ) (n : ℕ) :
    twoCandSeqD α β c₀ d₀ n = twoCandSeqC β α d₀ c₀ n ∧
      twoCandSeqC α β c₀ d₀ n = twoCandSeqD β α d₀ c₀ n := by
  suffices h : Prod.swap ((twoCandStep α β)^[n] (c₀, d₀)) = (twoCandStep β α)^[n] (d₀, c₀) by
    exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', twoCandStep_swap, ih]

private lemma twoCandSeq_nonneg_le {α β c₀ d₀ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hc0 : 0 ≤ c₀) (hd0 : 0 ≤ d₀) (hcα : c₀ ≤ α) (hdβ : d₀ ≤ β) :
    ∀ n : ℕ, 0 ≤ twoCandSeqC α β c₀ d₀ n ∧ twoCandSeqC α β c₀ d₀ n ≤ α ∧
      0 ≤ twoCandSeqD α β c₀ d₀ n ∧ twoCandSeqD α β c₀ d₀ n ≤ β
  | 0 => ⟨hc0, hcα, hd0, hdβ⟩
  | n + 1 => by
    obtain ⟨hcn, _, hdn, _⟩ := twoCandSeq_nonneg_le hα hβ hc0 hd0 hcα hdβ n
    have hden0 : 0 < α + twoCandSeqD α β c₀ d₀ n := by linarith
    have hden1 : 0 < β + twoCandSeqC α β c₀ d₀ n := by linarith
    rw [twoCandSeqC_succ, twoCandSeqD_succ]
    refine ⟨div_nonneg (mul_nonneg hα.le hcn) hden0.le, ?_,
      div_nonneg (mul_nonneg hβ.le hdn) hden1.le, ?_⟩
    · rw [div_le_iff₀ hden0]; nlinarith
    · rw [div_le_iff₀ hden1]; nlinarith

private lemma twoCandSeqC_antitone {α β c₀ d₀ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hc0 : 0 ≤ c₀) (hd0 : 0 ≤ d₀) (hcα : c₀ ≤ α) (hdβ : d₀ ≤ β) :
    Antitone (twoCandSeqC α β c₀ d₀) := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  obtain ⟨hcn, _, hdn, _⟩ := twoCandSeq_nonneg_le hα hβ hc0 hd0 hcα hdβ n
  have hden0 : 0 < α + twoCandSeqD α β c₀ d₀ n := by linarith
  rw [twoCandSeqC_succ, div_le_iff₀ hden0]; nlinarith

private lemma twoCandSeqD_antitone {α β c₀ d₀ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hc0 : 0 ≤ c₀) (hd0 : 0 ≤ d₀) (hcα : c₀ ≤ α) (hdβ : d₀ ≤ β) :
    Antitone (twoCandSeqD α β c₀ d₀) := by
  have hanti := twoCandSeqC_antitone hβ hα hd0 hc0 hdβ hcα
  intro m n hmn
  rw [(twoCandSeq_swap α β c₀ d₀ m).1, (twoCandSeq_swap α β c₀ d₀ n).1]
  exact hanti hmn

private lemma twoCandSeq_psi_rec {α β c₀ d₀ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hc0 : 0 ≤ c₀) (hd0 : 0 ≤ d₀) (hcα : c₀ ≤ α) (hdβ : d₀ ≤ β) (n : ℕ) :
    let cn := twoCandSeqC α β c₀ d₀ n
    let dn := twoCandSeqD α β c₀ d₀ n
    let cn1 := twoCandSeqC α β c₀ d₀ (n + 1)
    let dn1 := twoCandSeqD α β c₀ d₀ (n + 1)
    let rn := cn * dn / ((α + dn) * (β + cn))
    α * cn1 - β * dn1 = (α * cn - β * dn) * (1 - rn) := by
  intro cn dn cn1 dn1 rn
  obtain ⟨hcn, _, hdn, _⟩ := twoCandSeq_nonneg_le hα hβ hc0 hd0 hcα hdβ n
  have hden0 : α + dn ≠ 0 := by linarith
  have hden1 : β + cn ≠ 0 := by linarith
  dsimp only [cn1, dn1, rn, cn, dn]
  rw [twoCandSeqC_succ, twoCandSeqD_succ]
  field_simp [hden0, hden1]; ring

private lemma exp_neg_two_mul_le_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp (-2 * x) ≤ 1 - x := by
  have h1x : 0 < 1 - x := by linarith
  have hdiv : x / (1 - x) ≤ 2 * x := by rw [div_le_iff₀ h1x]; nlinarith
  have hinv_le : (1 - x)⁻¹ ≤ Real.exp (2 * x) := by
    rw [show (1 - x)⁻¹ = x / (1 - x) + 1 by field_simp [h1x.ne']; ring]
    exact le_trans (by linarith) (Real.add_one_le_exp (2 * x))
  have hle := inv_anti₀ (inv_pos.mpr h1x) hinv_le
  rwa [inv_inv, ← Real.exp_neg, show -(2 * x) = -2 * x by ring] at hle

private lemma twoCandSeq_limit_base {α β c d : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hcα : c ≤ α) (hdβ : d ≤ β) :
    let cstar := ⨅ n : ℕ, twoCandSeqC α β c d n
    let dstar := ⨅ n : ℕ, twoCandSeqD α β c d n
    0 ≤ cstar ∧ cstar ≤ c ∧ 0 ≤ dstar ∧ cstar * dstar = 0 ∧
      Filter.Tendsto (twoCandSeqC α β c d) Filter.atTop (nhds cstar) ∧
      Filter.Tendsto (twoCandSeqD α β c d) Filter.atTop (nhds dstar) := by
  intro cstar dstar
  have hbounds := twoCandSeq_nonneg_le hα hβ hc hd hcα hdβ
  have hbddC : BddBelow (Set.range (twoCandSeqC α β c d)) :=
    ⟨0, Set.forall_mem_range.mpr fun n ↦ (hbounds n).1⟩
  have hbddD : BddBelow (Set.range (twoCandSeqD α β c d)) :=
    ⟨0, Set.forall_mem_range.mpr fun n ↦ (hbounds n).2.2.1⟩
  have hlimC := tendsto_atTop_ciInf (twoCandSeqC_antitone hα hβ hc hd hcα hdβ) hbddC
  have hlimD := tendsto_atTop_ciInf (twoCandSeqD_antitone hα hβ hc hd hcα hdβ) hbddD
  have hcstar_nn : 0 ≤ cstar := le_ciInf fun n ↦ (hbounds n).1
  have hdstar_nn : 0 ≤ dstar := le_ciInf fun n ↦ (hbounds n).2.2.1
  have hmul_zero : cstar * dstar = 0 := by
    have hlimC1 : Filter.Tendsto (fun n ↦ twoCandSeqC α β c d (n + 1)) Filter.atTop
        (nhds cstar) :=
      hlimC.comp (Filter.tendsto_add_atTop_nat 1)
    have hden_ne : α + dstar ≠ 0 := by linarith
    have hlim_rhs : Filter.Tendsto
        (fun n ↦ α * twoCandSeqC α β c d n / (α + twoCandSeqD α β c d n))
        Filter.atTop (nhds (α * cstar / (α + dstar))) :=
      (tendsto_const_nhds.mul hlimC).div (tendsto_const_nhds.add hlimD) hden_ne
    rw [show (fun n ↦ twoCandSeqC α β c d (n + 1)) =
      fun n ↦ α * twoCandSeqC α β c d n / (α + twoCandSeqD α β c d n) from
        funext fun n ↦ twoCandSeqC_succ α β c d n] at hlimC1
    have heq' : cstar * (α + dstar) = α * cstar :=
      (eq_div_iff hden_ne).mp (tendsto_nhds_unique hlimC1 hlim_rhs)
    linarith
  exact ⟨hcstar_nn, ciInf_le hbddC 0, hdstar_nn, hmul_zero, hlimC, hlimD⟩

private lemma twoCandSeq_limit_pos {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (hsum : a + b + c + d = 1) (hα : 0 < a + c) (hβ : 0 < b + d)
    (hφ : 0 < twoCandPhi a b c d) :
    let α := a + c
    let β := b + d
    let cstar := ⨅ n : ℕ, twoCandSeqC α β c d n
    0 < cstar ∧ cstar ≤ c ∧
      Filter.Tendsto (twoCandSeqC α β c d) Filter.atTop (nhds cstar) ∧
      Filter.Tendsto (twoCandSeqD α β c d) Filter.atTop (nhds 0) := by
  intro α β cstar
  have hcα : c ≤ α := by dsimp only [α]; linarith
  have hdβ : d ≤ β := by dsimp only [β]; linarith
  have hbounds := twoCandSeq_nonneg_le hα hβ hc hd hcα hdβ
  obtain ⟨hcstar_nn, hcstar_le, hdstar_nn, hmul_zero, hlimC, hlimD⟩ :=
    twoCandSeq_limit_base hα hβ hc hd hcα hdβ
  let dstar := ⨅ n : ℕ, twoCandSeqD α β c d n
  let ψ : ℕ → ℝ := fun n ↦ α * twoCandSeqC α β c d n - β * twoCandSeqD α β c d n
  let r : ℕ → ℝ := fun n ↦
    twoCandSeqC α β c d n * twoCandSeqD α β c d n /
      ((α + twoCandSeqD α β c d n) * (β + twoCandSeqC α β c d n))
  have h1b : 1 - b = α + d := by dsimp only [α]; linarith
  have h1a : 1 - a = β + c := by dsimp only [β]; linarith
  have hψ1 : ψ 1 = twoCandPhi a b c d := by
    dsimp only [ψ]
    rw [twoCandSeqC_succ, twoCandSeqD_succ, twoCandSeqC_zero, twoCandSeqD_zero,
      twoCandPhi_def, h1b, h1a]
    change α * (α * c / (α + d)) - β * (β * d / (β + c)) =
      α ^ 2 * (c / (α + d)) - β ^ 2 * (d / (β + c))
    ring
  have hr_bounds : ∀ n : ℕ, 0 ≤ r n ∧ 0 < 1 - r n := fun n ↦ by
    obtain ⟨hcn, _, hdn, _⟩ := hbounds n
    have hden0 : 0 < α + twoCandSeqD α β c d n := by linarith
    have hden1 : 0 < β + twoCandSeqC α β c d n := by linarith
    have hden_pos : 0 < (α + twoCandSeqD α β c d n) * (β + twoCandSeqC α β c d n) :=
      mul_pos hden0 hden1
    refine ⟨div_nonneg (mul_nonneg hcn hdn) hden_pos.le, ?_⟩
    have hnum_pos : 0 < (α + twoCandSeqD α β c d n) * (β + twoCandSeqC α β c d n) -
        twoCandSeqC α β c d n * twoCandSeqD α β c d n := by
      have hnum : (α + twoCandSeqD α β c d n) * (β + twoCandSeqC α β c d n) -
          twoCandSeqC α β c d n * twoCandSeqD α β c d n =
          α * β + α * twoCandSeqC α β c d n + β * twoCandSeqD α β c d n := by ring
      rw [hnum]; nlinarith
    dsimp only [r]; rw [sub_pos, div_lt_one hden_pos]; linarith
  have hψ_rec : ∀ n : ℕ, ψ (n + 1) = ψ n * (1 - r n) :=
    twoCandSeq_psi_rec hα hβ hc hd hcα hdβ
  have hψ0_pos : 0 < ψ 0 := by
    have h01 : ψ 1 = ψ 0 * (1 - r 0) := hψ_rec 0
    by_contra! hle
    have : ψ 0 * (1 - r 0) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle (hr_bounds 0).2.le
    linarith [hψ1 ▸ hφ]
  have hψ_pos : ∀ n : ℕ, 0 < ψ n := fun n ↦ by
    induction n with
    | zero => exact hψ0_pos
    | succ n ih => rw [hψ_rec]; exact mul_pos ih (hr_bounds n).2
  have hr_le : ∀ n : ℕ, r n ≤ (twoCandSeqC α β c d n - twoCandSeqC α β c d (n + 1)) / β := by
    intro n
    obtain ⟨hcn, _, hdn, _⟩ := hbounds n
    have hden0 : 0 < α + twoCandSeqD α β c d n := by linarith
    have hdiff : twoCandSeqC α β c d n - twoCandSeqC α β c d (n + 1) =
        twoCandSeqC α β c d n * twoCandSeqD α β c d n / (α + twoCandSeqD α β c d n) := by
      rw [twoCandSeqC_succ]; field_simp [hden0.ne']; ring
    rw [hdiff, div_div]
    exact div_le_div_of_nonneg_left (mul_nonneg hcn hdn) (mul_pos hden0 hβ)
      (mul_le_mul_of_nonneg_left (by linarith) hden0.le)
  have hr_sum_le : ∀ k m : ℕ, ∑ j ∈ Finset.range m, r (k + j) ≤ c / β := fun k m ↦ by
    have htele : ∑ j ∈ Finset.range m,
        (twoCandSeqC α β c d (k + j) - twoCandSeqC α β c d (k + (j + 1))) =
        twoCandSeqC α β c d k - twoCandSeqC α β c d (k + m) := by
      simpa only [add_zero] using
        Finset.sum_range_sub' (fun j ↦ twoCandSeqC α β c d (k + j)) m
    have hck : twoCandSeqC α β c d k ≤ c := by
      simpa only [twoCandSeqC_zero] using
        twoCandSeqC_antitone hα hβ hc hd hcα hdβ (Nat.zero_le k)
    have hkm : 0 ≤ twoCandSeqC α β c d (k + m) := (hbounds (k + m)).1
    refine le_trans (Finset.sum_le_sum fun j _ ↦ hr_le (k + j)) ?_
    rw [← Finset.sum_div]
    simp_rw [Nat.add_assoc]
    rw [htele]
    exact div_le_div_of_nonneg_right (by linarith) hβ.le
  have hr_tendsto : Filter.Tendsto r Filter.atTop (nhds 0) := by
    have hdiff_lim : Filter.Tendsto
        (fun n ↦ (twoCandSeqC α β c d n - twoCandSeqC α β c d (n + 1)) / β)
        Filter.atTop (nhds 0) := by
      rw [show (0 : ℝ) = (cstar - cstar) / β by simp]
      exact (hlimC.sub (hlimC.comp (Filter.tendsto_add_atTop_nat 1))).div_const β
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdiff_lim
      (fun n ↦ (hr_bounds n).1) hr_le
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hr_tendsto (1 / 2) (by norm_num)
  have hK_half : ∀ n : ℕ, K ≤ n → r n ≤ 1 / 2 := fun n hn ↦ by
    have hdist := hK n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hr_bounds n).1] at hdist
    exact hdist.le
  have hψ_lower : ∀ m : ℕ, Real.exp (-2 * c / β) * ψ K ≤ ψ (K + m) := fun m ↦ by
    have hexp_m : Real.exp (-2 * ∑ j ∈ Finset.range m, r (K + j)) * ψ K ≤ ψ (K + m) := by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [← add_assoc, hψ_rec (K + m), Finset.sum_range_succ, mul_add, Real.exp_add]
        have hrKm := exp_neg_two_mul_le_one_sub (hr_bounds (K + m)).1
          (hK_half (K + m) (by omega))
        rw [mul_right_comm]
        exact mul_le_mul ih hrKm (Real.exp_pos _).le (hψ_pos (K + m)).le
    have hsum_neg : -2 * c / β ≤ -2 * ∑ j ∈ Finset.range m, r (K + j) := by
      rw [show -2 * c / β = -2 * (c / β) by ring]
      linarith [hr_sum_le K m]
    exact le_trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hsum_neg) (hψ_pos K).le)
      hexp_m
  have hψ_lim : Filter.Tendsto (fun m ↦ ψ (K + m)) Filter.atTop (nhds (α * cstar - β * dstar)) :=
    ((tendsto_const_nhds.mul hlimC).sub (tendsto_const_nhds.mul hlimD)).comp (by
      simpa only [Nat.add_comm] using Filter.tendsto_add_atTop_nat K)
  have hdiff_pos : 0 < α * cstar - β * dstar :=
    lt_of_lt_of_le (mul_pos (Real.exp_pos _) (hψ_pos K))
      (ge_of_tendsto hψ_lim (Filter.Eventually.of_forall hψ_lower))
  have hdstar_zero : dstar = 0 := by
    by_contra hne
    have hd_pos : 0 < dstar := lt_of_le_of_ne hdstar_nn (Ne.symm hne)
    have hc_zero : cstar = 0 := (mul_eq_zero.mp hmul_zero).resolve_right hd_pos.ne'
    rw [hc_zero, mul_zero, zero_sub] at hdiff_pos
    linarith [mul_pos hβ hd_pos]
  change Filter.Tendsto (twoCandSeqD α β c d) Filter.atTop (nhds dstar) at hlimD
  rw [hdstar_zero] at hdiff_pos hlimD
  have hcstar_pos : 0 < cstar := by rw [mul_zero, sub_zero] at hdiff_pos; nlinarith
  exact ⟨hcstar_pos, hcstar_le, hlimC, hlimD⟩

private lemma twoCandSeq_limit_zero {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (hsum : a + b + c + d = 1) (hα : 0 < a + c) (hβ : 0 < b + d)
    (hφ : twoCandPhi a b c d = 0) :
    let α := a + c
    let β := b + d
    Filter.Tendsto (twoCandSeqC α β c d) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (twoCandSeqD α β c d) Filter.atTop (nhds 0) := by
  intro α β
  have hcα : c ≤ α := by dsimp only [α]; linarith
  have hdβ : d ≤ β := by dsimp only [β]; linarith
  obtain ⟨_, _, _, hmul_zero, hlimC, hlimD⟩ := twoCandSeq_limit_base hα hβ hc hd hcα hdβ
  let cstar := ⨅ n : ℕ, twoCandSeqC α β c d n
  let dstar := ⨅ n : ℕ, twoCandSeqD α β c d n
  let ψ : ℕ → ℝ := fun n ↦ α * twoCandSeqC α β c d n - β * twoCandSeqD α β c d n
  have h1b : 1 - b = α + d := by dsimp only [α]; linarith
  have h1a : 1 - a = β + c := by dsimp only [β]; linarith
  have hψ1 : ψ 1 = 0 := by
    dsimp only [ψ]
    rw [twoCandSeqC_succ, twoCandSeqD_succ, twoCandSeqC_zero, twoCandSeqD_zero]
    rw [twoCandPhi_def, h1b, h1a] at hφ
    have hφ' : α ^ 2 * (c / (α + d)) - β ^ 2 * (d / (β + c)) = 0 := hφ
    linear_combination hφ'
  have hψ_succ : ∀ n : ℕ, 1 ≤ n → ψ n = 0 := fun n hn ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    induction m with
    | zero => exact hψ1
    | succ m ih =>
      dsimp only [ψ]
      rw [show m + 1 + 1 = (m + 1) + 1 from rfl,
        twoCandSeq_psi_rec hα hβ hc hd hcα hdβ (m + 1)]
      have ihm : ψ (m + 1) = 0 := ih (by omega)
      dsimp only [ψ] at ihm
      rw [ihm, zero_mul]
  have hψ_lim : Filter.Tendsto (fun m ↦ ψ (m + 1)) Filter.atTop (nhds (α * cstar - β * dstar)) :=
    ((tendsto_const_nhds.mul hlimC).sub (tendsto_const_nhds.mul hlimD)).comp
      (Filter.tendsto_add_atTop_nat 1)
  have hψ_zero_lim : Filter.Tendsto (fun m ↦ ψ (m + 1)) Filter.atTop (nhds 0) := by
    rw [show (fun m : ℕ ↦ ψ (m + 1)) = fun _ ↦ 0 from funext fun m ↦ hψ_succ (m + 1) (by omega)]
    exact tendsto_const_nhds
  have hdiff_zero : α * cstar - β * dstar = 0 := tendsto_nhds_unique hψ_lim hψ_zero_lim
  have hcstar_zero : cstar = 0 := by
    have hsq : α * cstar ^ 2 = 0 := by
      calc α * cstar ^ 2 = (β * dstar) * cstar := by rw [← sub_eq_zero.mp hdiff_zero]; ring
        _ = β * (cstar * dstar) := by ring
        _ = 0 := by rw [hmul_zero, mul_zero]
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hsq).resolve_left hα.ne')
  have hdstar_zero : dstar = 0 := by
    rw [hcstar_zero, mul_zero, zero_sub, neg_eq_zero] at hdiff_zero
    exact (mul_eq_zero.mp hdiff_zero).resolve_left hβ.ne'
  change Filter.Tendsto (twoCandSeqC α β c d) Filter.atTop (nhds cstar) at hlimC
  change Filter.Tendsto (twoCandSeqD α β c d) Filter.atTop (nhds dstar) at hlimD
  rw [hcstar_zero] at hlimC
  rw [hdstar_zero] at hlimD
  exact ⟨hlimC, hlimD⟩

private lemma twoCand_iterate_state {R : GenerationRule} (hR : R = .terminate ∨ R = .sarw)
    {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hsum : a + b + c + d = 1)
    (htwo : IsTwoSided (distSuccessionMatrix (twoCandBallotDist a b c d ha hb hc hd hsum))) :
    let α := a + c
    let β := b + d
    let ν₀ := twoCandBallotDist a b c d ha hb hc hd hsum
    let F : BallotDist (Fin 2) → BallotDist (Fin 2) :=
      fun ν ↦ genBallotDist R (distSuccessionMatrix ν)
    ∀ n : ℕ,
      let cn := twoCandSeqC α β c d n
      let dn := twoCandSeqD α β c d n
      ∃ (han : 0 ≤ α - cn) (hbn : 0 ≤ β - dn) (hcn : 0 ≤ cn) (hdn : 0 ≤ dn)
        (hsumn : (α - cn) + (β - dn) + cn + dn = 1),
        F^[n] ν₀ = twoCandBallotDist (α - cn) (β - dn) cn dn han hbn hcn hdn hsumn ∧
        IsTwoSided (distSuccessionMatrix (F^[n] ν₀)) := by
  intro α β ν₀ F n
  have htwo_iff := (isTwoSided_distSuccessionMatrix_twoCandBallotDist_iff a b c d
    ha hb hc hd hsum).mp htwo
  have hα : 0 < α := htwo_iff.1
  have hβ : 0 < β := htwo_iff.2.1
  induction n with
  | zero =>
    have ha0 : 0 ≤ α - twoCandSeqC α β c d 0 := by rw [twoCandSeqC_zero]; dsimp only [α]; linarith
    have hb0 : 0 ≤ β - twoCandSeqD α β c d 0 := by rw [twoCandSeqD_zero]; dsimp only [β]; linarith
    have hsum0 : (α - twoCandSeqC α β c d 0) + (β - twoCandSeqD α β c d 0) +
        twoCandSeqC α β c d 0 + twoCandSeqD α β c d 0 = 1 := by
      rw [twoCandSeqC_zero, twoCandSeqD_zero]; dsimp only [α, β]; linarith
    exact ⟨ha0, hb0, hc, hd, hsum0, twoCandBallotDist_eq_of_eq ha hb hc hd hsum ha0 hb0 hc hd hsum0
      (by rw [twoCandSeqC_zero]; dsimp only [α]; ring)
      (by rw [twoCandSeqD_zero]; dsimp only [β]; ring) rfl rfl, htwo⟩
  | succ n ih =>
    obtain ⟨han, hbn, hcn, hdn, hsumn, hFn, htwon⟩ := ih
    let cn := twoCandSeqC α β c d n
    let dn := twoCandSeqD α β c d n
    let cn1 := twoCandSeqC α β c d (n + 1)
    let dn1 := twoCandSeqD α β c d (n + 1)
    rw [Function.iterate_succ_apply']
    have htwon' : IsTwoSided (distSuccessionMatrix
        (twoCandBallotDist (α - cn) (β - dn) cn dn han hbn hcn hdn hsumn)) := hFn ▸ htwon
    obtain ⟨ha', hb', hc', hd', hsum', hstep⟩ :=
      genBallotDist_twoCand hR (α - cn) (β - dn) cn dn han hbn hcn hdn hsumn htwon'
    have hαn : (α - cn) + cn = α := by ring
    have hβn : (β - dn) + dn = β := by ring
    have hc1 : ((α - cn) + cn) * cn / (((α - cn) + cn) + dn) = cn1 := by
      dsimp only [cn1, cn, dn]; rw [hαn, twoCandSeqC_succ]
    have hd1 : ((β - dn) + dn) * dn / (((β - dn) + dn) + cn) = dn1 := by
      dsimp only [dn1, cn, dn]; rw [hβn, twoCandSeqD_succ]
    have han1 : 0 ≤ α - cn1 := by linarith [ha', hαn, hc1]
    have hbn1 : 0 ≤ β - dn1 := by linarith [hb', hβn, hd1]
    have hcn1 : 0 ≤ cn1 := hc1 ▸ hc'
    have hdn1 : 0 ≤ dn1 := hd1 ▸ hd'
    have hsumn1 : (α - cn1) + (β - dn1) + cn1 + dn1 = 1 := by dsimp only [α, β]; linarith
    have hFn1 : F (F^[n] ν₀) =
        twoCandBallotDist (α - cn1) (β - dn1) cn1 dn1 han1 hbn1 hcn1 hdn1 hsumn1 := by
      dsimp only [F]; rw [hFn, hstep]
      exact twoCandBallotDist_eq_of_eq ha' hb' hc' hd' hsum' han1 hbn1 hcn1 hdn1 hsumn1
        (by rw [hc1, hαn]) (by rw [hd1, hβn]) hc1 hd1
    have htwon_iff := (isTwoSided_distSuccessionMatrix_twoCandBallotDist_iff _ _ _ _
      han hbn hcn hdn hsumn).mp htwon'
    have hden0 : 0 < α + dn := by linarith
    have hden1 : 0 < β + cn := by linarith
    have had1 : 0 < (α - cn1) + dn1 := by
      have hdiff : α - cn1 = α * ((α - cn) + dn) / (α + dn) := by
        dsimp only [cn1, cn, dn]; rw [twoCandSeqC_succ]; field_simp [hden0.ne']; ring
      have hpos : 0 < α - cn1 := hdiff ▸ div_pos (mul_pos hα htwon_iff.2.2.1) hden0
      linarith
    have hbc1 : 0 < (β - dn1) + cn1 := by
      have hdiff : β - dn1 = β * ((β - dn) + cn) / (β + cn) := by
        dsimp only [dn1, cn, dn]; rw [twoCandSeqD_succ]; field_simp [hden1.ne']; ring
      have hpos : 0 < β - dn1 := hdiff ▸ div_pos (mul_pos hβ htwon_iff.2.2.2) hden1
      linarith
    have htwo1 : IsTwoSided (distSuccessionMatrix (F (F^[n] ν₀))) := by
      rw [hFn1, isTwoSided_distSuccessionMatrix_twoCandBallotDist_iff]
      refine ⟨?_, ?_, had1, hbc1⟩ <;> linarith
    exact ⟨han1, hbn1, hcn1, hdn1, hsumn1, hFn1, htwo1⟩

private lemma iterateSuccession_eq_distSuccessionMatrix_iterate {C : Type*} [Fintype C]
    [DecidableEq C] [Nonempty C] (R : GenerationRule) (ν₀ : BallotDist C) (n : ℕ) :
    (iterateSuccession R)^[n] (distSuccessionMatrix ν₀) =
      distSuccessionMatrix ((fun ν ↦ genBallotDist R (distSuccessionMatrix ν))^[n] ν₀) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, iterateSuccession_def]

private noncomputable def twoCandMatrixEntry (α β c d : ℝ) :
    Option (Fin 2) → Option (Fin 2) → ℝ
  | none, none => 0
  | none, some 0 => α
  | none, some 1 => β
  | some 0, none => (α - c + d) / (α + d)
  | some 0, some 0 => 0
  | some 0, some 1 => c / (α + d)
  | some 1, none => (β - d + c) / (β + c)
  | some 1, some 0 => d / (β + c)
  | some 1, some 1 => 0

private lemma distSuccessionMatrix_twoCand_eq {α β c d : ℝ}
    (ha : 0 ≤ α - c) (hb : 0 ≤ β - d) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hsum : (α - c) + (β - d) + c + d = 1) (x y : Option (Fin 2)) :
    distSuccessionMatrix (twoCandBallotDist (α - c) (β - d) c d ha hb hc hd hsum) x y =
      twoCandMatrixEntry α β c d x y := by
  have hm := distSuccessionMatrix_twoCandBallotDist (α - c) (β - d) c d ha hb hc hd hsum
  have h1b : 1 - (β - d) = α + d := by linarith
  have h1a : 1 - (α - c) = β + c := by linarith
  rcases x with _ | i <;> rcases y with _ | j
  · exact hm.1
  · fin_cases j <;>
      [exact hm.2.1.trans (by simp [twoCandMatrixEntry]);
       exact hm.2.2.1.trans (by simp [twoCandMatrixEntry])]
  · fin_cases i <;>
      [exact hm.2.2.2.1.trans (by rw [h1b]; rfl);
       exact hm.2.2.2.2.2.2.1.trans (by rw [h1a]; rfl)]
  · fin_cases i <;> fin_cases j <;>
      [exact hm.2.2.2.2.1; exact hm.2.2.2.2.2.1.trans (by rw [h1b]; rfl);
       exact hm.2.2.2.2.2.2.2.1.trans (by rw [h1a]; rfl); exact hm.2.2.2.2.2.2.2.2]

private lemma twoCand_tendsto_of_seq_tendsto {R : GenerationRule} (hR : R = .terminate ∨ R = .sarw)
    {a b c d cstar dstar : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hsum : a + b + c + d = 1)
    (htwo : IsTwoSided (distSuccessionMatrix (twoCandBallotDist a b c d ha hb hc hd hsum)))
    (hcstar_nn : 0 ≤ cstar) (hdstar_nn : 0 ≤ dstar)
    (hαstar : 0 ≤ (a + c) - cstar) (hβstar : 0 ≤ (b + d) - dstar)
    (hsumstar : ((a + c) - cstar) + ((b + d) - dstar) + cstar + dstar = 1)
    (hlimC : Filter.Tendsto (twoCandSeqC (a + c) (b + d) c d) Filter.atTop (nhds cstar))
    (hlimD : Filter.Tendsto (twoCandSeqD (a + c) (b + d) c d) Filter.atTop (nhds dstar)) :
    let ν₀ := twoCandBallotDist a b c d ha hb hc hd hsum
    let ν_lim := twoCandBallotDist ((a + c) - cstar) ((b + d) - dstar)
      cstar dstar hαstar hβstar hcstar_nn hdstar_nn hsumstar
    let F : BallotDist (Fin 2) → BallotDist (Fin 2) :=
      fun ν ↦ genBallotDist R (distSuccessionMatrix ν)
    Filter.Tendsto (fun n σ ↦ ((F^[n] ν₀) σ).toReal) Filter.atTop
        (nhds fun σ ↦ (ν_lim σ).toReal) ∧
      Filter.Tendsto (fun n ↦ (iterateSuccession R)^[n] (distSuccessionMatrix ν₀)) Filter.atTop
        (nhds (distSuccessionMatrix ν_lim)) := by
  intro ν₀ ν_lim F
  let α := a + c
  let β := b + d
  have htwo_iff := (isTwoSided_distSuccessionMatrix_twoCandBallotDist_iff a b c d
    ha hb hc hd hsum).mp htwo
  have hα : 0 < α := htwo_iff.1
  have hβ : 0 < β := htwo_iff.2.1
  have hstate := twoCand_iterate_state hR ha hb hc hd hsum htwo
  have hc_fun : ∀ n, ((F^[n] ν₀) twoCandBallot0).toReal = α - twoCandSeqC α β c d n := fun n ↦ by
    obtain ⟨_, _, _, _, _, hFn, _⟩ := hstate n; rw [hFn, twoCandBallotDist_toReal_0]
  have hd_fun : ∀ n, ((F^[n] ν₀) twoCandBallot1).toReal = β - twoCandSeqD α β c d n := fun n ↦ by
    obtain ⟨_, _, _, _, _, hFn, _⟩ := hstate n; rw [hFn, twoCandBallotDist_toReal_1]
  have hc01_fun : ∀ n, ((F^[n] ν₀) twoCandBallot01).toReal = twoCandSeqC α β c d n := fun n ↦ by
    obtain ⟨_, _, _, _, _, hFn, _⟩ := hstate n; rw [hFn, twoCandBallotDist_toReal_01]
  have hd10_fun : ∀ n, ((F^[n] ν₀) twoCandBallot10).toReal = twoCandSeqD α β c d n := fun n ↦ by
    obtain ⟨_, _, _, _, _, hFn, _⟩ := hstate n; rw [hFn, twoCandBallotDist_toReal_10]
  refine ⟨tendsto_pi_nhds.mpr fun σ ↦ ?_,
    tendsto_pi_nhds.mpr fun x ↦ tendsto_pi_nhds.mpr fun y ↦ ?_⟩
  · dsimp only [ν_lim]
    rcases nonemptyBallot_fin2_cases σ with rfl | rfl | rfl | rfl
    · simpa only [hc_fun, twoCandBallotDist_toReal_0] using tendsto_const_nhds.sub hlimC
    · simpa only [hd_fun, twoCandBallotDist_toReal_1] using tendsto_const_nhds.sub hlimD
    · simpa only [hc01_fun, twoCandBallotDist_toReal_01] using hlimC
    · simpa only [hd10_fun, twoCandBallotDist_toReal_10] using hlimD
  · dsimp only [ν_lim]
    rw [distSuccessionMatrix_twoCand_eq hαstar hβstar hcstar_nn hdstar_nn hsumstar x y]
    have hmat_n (n : ℕ) : (iterateSuccession R)^[n] (distSuccessionMatrix ν₀) x y =
        twoCandMatrixEntry α β (twoCandSeqC α β c d n) (twoCandSeqD α β c d n) x y := by
      obtain ⟨han, hbn, hcn, hdn, hsumn, hFn, _⟩ := hstate n
      rw [iterateSuccession_eq_distSuccessionMatrix_iterate, hFn,
        distSuccessionMatrix_twoCand_eq han hbn hcn hdn hsumn x y]
    rw [show (fun n ↦ (iterateSuccession R)^[n] (distSuccessionMatrix ν₀) x y) = fun n ↦
        twoCandMatrixEntry α β (twoCandSeqC α β c d n) (twoCandSeqD α β c d n) x y from
        funext hmat_n]
    have hden0 : (a + c) + dstar ≠ 0 := by linarith
    have hden1 : (b + d) + cstar ≠ 0 := by linarith
    rcases x with _ | i <;> rcases y with _ | j
    · exact tendsto_const_nhds
    · fin_cases j <;> exact tendsto_const_nhds
    · fin_cases i
      · exact ((tendsto_const_nhds.sub hlimC).add hlimD).div
          (tendsto_const_nhds.add hlimD) hden0
      · exact ((tendsto_const_nhds.sub hlimD).add hlimC).div
          (tendsto_const_nhds.add hlimC) hden1
    · fin_cases i <;> fin_cases j
      · exact tendsto_const_nhds
      · exact hlimC.div (tendsto_const_nhds.add hlimD) hden0
      · exact hlimD.div (tendsto_const_nhds.add hlimC) hden1
      · exact tendsto_const_nhds

/-- **Proposition `prop:twocand`** (`sec:iteration`, `app:twocands`): for two candidates, iterating
`terminate` or `sarw` from any two-sided two-candidate distribution `(a, b, c, d)` preserves
first-place weights `(α, β) = (a + c, b + d)` and converges to `(α - s, β, s, 0)` when `φ > 0`,
`(α, β - t, 0, t)` when `φ < 0`, and `(α, β, 0, 0)` when `φ = 0`, for survival weights `0 < s ≤ c`
and `0 < t ≤ d`. -/
theorem two_candidate_exact_limit {R : GenerationRule} (hR : R = .terminate ∨ R = .sarw)
    (a b c d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hsum : a + b + c + d = 1)
    (htwo : IsTwoSided (distSuccessionMatrix (twoCandBallotDist a b c d ha hb hc hd hsum))) :
    let α := a + c
    let β := b + d
    let φ := twoCandPhi a b c d
    let ν₀ := twoCandBallotDist a b c d ha hb hc hd hsum
    let F : BallotDist (Fin 2) → BallotDist (Fin 2) :=
      fun ν ↦ genBallotDist R (distSuccessionMatrix ν)
    (0 < φ → ∃ (s : ℝ) (hs0 : 0 < s) (hsc : s ≤ c),
      let ν_lim := twoCandBallotDist (α - s) β s 0
        (by linarith) (by linarith) hs0.le le_rfl (by linarith)
      Filter.Tendsto (fun n σ ↦ ((F^[n] ν₀) σ).toReal) Filter.atTop
        (nhds fun σ ↦ (ν_lim σ).toReal) ∧
      Filter.Tendsto (fun n ↦ (iterateSuccession R)^[n] (distSuccessionMatrix ν₀)) Filter.atTop
        (nhds (distSuccessionMatrix ν_lim))) ∧
    (φ < 0 → ∃ (t : ℝ) (ht0 : 0 < t) (htd : t ≤ d),
      let ν_lim := twoCandBallotDist α (β - t) 0 t
        (by linarith) (by linarith) le_rfl ht0.le (by linarith)
      Filter.Tendsto (fun n σ ↦ ((F^[n] ν₀) σ).toReal) Filter.atTop
        (nhds fun σ ↦ (ν_lim σ).toReal) ∧
      Filter.Tendsto (fun n ↦ (iterateSuccession R)^[n] (distSuccessionMatrix ν₀)) Filter.atTop
        (nhds (distSuccessionMatrix ν_lim))) ∧
    (φ = 0 →
      let ν_lim := twoCandBallotDist α β 0 0
        (by linarith) (by linarith) le_rfl le_rfl (by linarith)
      Filter.Tendsto (fun n σ ↦ ((F^[n] ν₀) σ).toReal) Filter.atTop
        (nhds fun σ ↦ (ν_lim σ).toReal) ∧
      Filter.Tendsto (fun n ↦ (iterateSuccession R)^[n] (distSuccessionMatrix ν₀)) Filter.atTop
        (nhds (distSuccessionMatrix ν_lim))) := by
  intro α β φ ν₀ F
  have htwo_iff := (isTwoSided_distSuccessionMatrix_twoCandBallotDist_iff a b c d
    ha hb hc hd hsum).mp htwo
  have hα : 0 < α := htwo_iff.1
  have hβ : 0 < β := htwo_iff.2.1
  refine ⟨?_, ?_, ?_⟩
  · intro hφ
    let s := ⨅ n : ℕ, twoCandSeqC α β c d n
    obtain ⟨hs0, hsc, hlimC, hlimD⟩ := twoCandSeq_limit_pos ha hb hc hd hsum hα hβ hφ
    have hconv := twoCand_tendsto_of_seq_tendsto hR ha hb hc hd hsum htwo hs0.le le_rfl
      (by linarith) (by linarith) (by linarith) hlimC hlimD
    have hνeq : twoCandBallotDist (α - s) (β - 0) s 0 (by dsimp only [α]; linarith)
        (by dsimp only [β]; linarith) hs0.le le_rfl (by dsimp only [α, β]; linarith) =
        twoCandBallotDist (α - s) β s 0 (by linarith) (by linarith) hs0.le le_rfl
          (by linarith) :=
      twoCandBallotDist_eq_of_eq _ _ _ _ _ _ _ _ _ _ rfl (sub_zero β) rfl rfl
    refine ⟨s, hs0, hsc, ?_⟩
    dsimp only [α, β, ν₀, F] at hconv ⊢; rwa [← hνeq]
  · intro hφ
    have hφ_swap : 0 < twoCandPhi b a d c := by rw [twoCandPhi_swap]; linarith
    let t := ⨅ n : ℕ, twoCandSeqC β α d c n
    obtain ⟨ht0, htd, hlimC_swap, hlimD_swap⟩ :=
      twoCandSeq_limit_pos hb ha hd hc (by linarith) hβ hα hφ_swap
    have hlimD : Filter.Tendsto (twoCandSeqD α β c d) Filter.atTop (nhds t) :=
      hlimC_swap.congr fun n ↦ (twoCandSeq_swap α β c d n).1.symm
    have hlimC : Filter.Tendsto (twoCandSeqC α β c d) Filter.atTop (nhds 0) :=
      hlimD_swap.congr fun n ↦ (twoCandSeq_swap α β c d n).2.symm
    have hconv := twoCand_tendsto_of_seq_tendsto hR ha hb hc hd hsum htwo le_rfl ht0.le
      (by linarith) (by linarith) (by linarith) hlimC hlimD
    have hνeq : twoCandBallotDist (α - 0) (β - t) 0 t (by dsimp only [α]; linarith)
        (by dsimp only [β]; linarith) le_rfl ht0.le (by dsimp only [α, β]; linarith) =
        twoCandBallotDist α (β - t) 0 t (by linarith) (by linarith) le_rfl ht0.le
          (by linarith) :=
      twoCandBallotDist_eq_of_eq _ _ _ _ _ _ _ _ _ _ (sub_zero α) rfl rfl rfl
    refine ⟨t, ht0, htd, ?_⟩
    dsimp only [α, β, ν₀, F] at hconv ⊢; rwa [← hνeq]
  · intro hφ
    obtain ⟨hlimC, hlimD⟩ := twoCandSeq_limit_zero ha hb hc hd hsum hα hβ hφ
    have hconv := twoCand_tendsto_of_seq_tendsto hR ha hb hc hd hsum htwo le_rfl le_rfl
      (by linarith) (by linarith) (by linarith) hlimC hlimD
    have hνeq : twoCandBallotDist (α - 0) (β - 0) 0 0 (by dsimp only [α]; linarith)
        (by dsimp only [β]; linarith) le_rfl le_rfl (by dsimp only [α, β]; linarith) =
        twoCandBallotDist α β 0 0 (by linarith) (by linarith) le_rfl le_rfl (by linarith) :=
      twoCandBallotDist_eq_of_eq _ _ _ _ _ _ _ _ _ _ (sub_zero α) (sub_zero β) rfl rfl
    dsimp only [α, β, ν₀, F] at hconv ⊢; rwa [← hνeq]

/-- **Proposition `prop:twocand`** stated directly for an arbitrary nonempty two-candidate profile
`P` with two-sided succession matrix (`sec:iteration`, `app:twocands`). -/
theorem two_candidate_exact_limit_profile {R : GenerationRule} (hR : R = .terminate ∨ R = .sarw)
    (P : Profile (Fin 2)) (hP : P ≠ 0) (htwo : IsTwoSided (successionMatrix P)) :
    let a := twoCandFreq P twoCandBallot0
    let b := twoCandFreq P twoCandBallot1
    let c := twoCandFreq P twoCandBallot01
    let d := twoCandFreq P twoCandBallot10
    let α := a + c
    let β := b + d
    let φ := twoCandPhi a b c d
    let F : BallotDist (Fin 2) → BallotDist (Fin 2) :=
      fun ν ↦ genBallotDist R (distSuccessionMatrix ν)
    (0 < φ → ∃ (s : ℝ) (hs0 : 0 < s) (hsc : s ≤ c),
      let ν_lim := twoCandBallotDist (α - s) β s 0
        (by linarith [twoCandFreq_nonneg P twoCandBallot0])
        (add_nonneg (twoCandFreq_nonneg P twoCandBallot1)
          (twoCandFreq_nonneg P twoCandBallot10))
        hs0.le le_rfl (by linarith [sum_twoCandFreq_eq_one hP])
      Filter.Tendsto (fun n σ ↦ ((F^[n] (empiricalDist P hP)) σ).toReal) Filter.atTop
        (nhds fun σ ↦ (ν_lim σ).toReal) ∧
      Filter.Tendsto (fun n ↦ (iterateSuccession R)^[n] (successionMatrix P)) Filter.atTop
        (nhds (distSuccessionMatrix ν_lim))) ∧
    (φ < 0 → ∃ (t : ℝ) (ht0 : 0 < t) (htd : t ≤ d),
      let ν_lim := twoCandBallotDist α (β - t) 0 t
        (add_nonneg (twoCandFreq_nonneg P twoCandBallot0)
          (twoCandFreq_nonneg P twoCandBallot01))
        (by linarith [twoCandFreq_nonneg P twoCandBallot1])
        le_rfl ht0.le (by linarith [sum_twoCandFreq_eq_one hP])
      Filter.Tendsto (fun n σ ↦ ((F^[n] (empiricalDist P hP)) σ).toReal) Filter.atTop
        (nhds fun σ ↦ (ν_lim σ).toReal) ∧
      Filter.Tendsto (fun n ↦ (iterateSuccession R)^[n] (successionMatrix P)) Filter.atTop
        (nhds (distSuccessionMatrix ν_lim))) ∧
    (φ = 0 →
      let ν_lim := twoCandBallotDist α β 0 0
        (add_nonneg (twoCandFreq_nonneg P twoCandBallot0)
          (twoCandFreq_nonneg P twoCandBallot01))
        (add_nonneg (twoCandFreq_nonneg P twoCandBallot1)
          (twoCandFreq_nonneg P twoCandBallot10))
        le_rfl le_rfl (by linarith [sum_twoCandFreq_eq_one hP])
      Filter.Tendsto (fun n σ ↦ ((F^[n] (empiricalDist P hP)) σ).toReal) Filter.atTop
        (nhds fun σ ↦ (ν_lim σ).toReal) ∧
      Filter.Tendsto (fun n ↦ (iterateSuccession R)^[n] (successionMatrix P)) Filter.atTop
        (nhds (distSuccessionMatrix ν_lim))) := by
  have heq_dist := empiricalDist_eq_twoCandBallotDist P hP
  have htwo' : IsTwoSided (distSuccessionMatrix (twoCandBallotDist (twoCandFreq P twoCandBallot0)
      (twoCandFreq P twoCandBallot1) (twoCandFreq P twoCandBallot01)
      (twoCandFreq P twoCandBallot10) (twoCandFreq_nonneg P _) (twoCandFreq_nonneg P _)
      (twoCandFreq_nonneg P _) (twoCandFreq_nonneg P _) (sum_twoCandFreq_eq_one hP))) := by
    rwa [← heq_dist, distSuccessionMatrix_empiricalDist P hP]
  simpa only [← heq_dist, distSuccessionMatrix_empiricalDist P hP] using
    two_candidate_exact_limit hR (twoCandFreq P twoCandBallot0) (twoCandFreq P twoCandBallot1)
      (twoCandFreq P twoCandBallot01) (twoCandFreq P twoCandBallot10) (twoCandFreq_nonneg P _)
      (twoCandFreq_nonneg P _) (twoCandFreq_nonneg P _) (twoCandFreq_nonneg P _)
      (sum_twoCandFreq_eq_one hP) htwo'

end TwoCandLimit

end Papers.arxiv_2610_33035

end
