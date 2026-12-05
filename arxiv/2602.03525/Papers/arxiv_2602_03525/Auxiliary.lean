module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Limasset, "ZOR filters: fast and
   smaller than fuse filters", arXiv:2602.03525v1, https://arxiv.org/abs/2602.03525v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import CslibFrontier.DataStructure.ApproximateMembership.Spec
public import CslibFrontier.Probability.PMF.Event
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.FinEnum
public import Papers.arxiv_2602_03525.Peeling
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# ZOR Filters: Auxiliary Stage, Opportunistic Skip, Cascading, and False-Positive Analysis

Formalization of Sections 2.4, 2.6, and 2.7 of Antoine Limasset's *ZOR filters: fast and smaller
than fuse filters* (`arXiv:2602.03525v1`, `main.tex` lines 211–229, 266–305).

## Main definitions

- `opportunisticRemainder`: the subset `A' ⊆ A` of abandoned keys on which the main pure ZOR
  filter returns `false` (`main.tex:214, 269`).
- `zorQuery`: two-stage ZOR membership query `main || aux` (`main.tex:218–219`).
- `combinedFPR`: exact two-stage combined false-positive probability
  `1 - (1 - ε₁) * (1 - ε₂)` (`main.tex:222–225`).
- `cascadeQuery`, `CascadeCovers`: multi-stage cascaded ZOR query and stage-by-stage coverage
  predicate (`main.tex:275–279`).
- `auxRelativeOverhead`: relative auxiliary space overhead `α₁ * c * ((F + 8) / F)`
  (`main.tex:284, 294`).

## Main results

- `zorQuery_noFalseNegatives_of_aux_on_opportunistic`: storing only `A'` in an auxiliary filter
  with zero false negatives on `A'` eliminates all false negatives on `S` (`main.tex:214, 269`).
- `staticFilter_noFalseNegatives`: any static zero-false-negative filter satisfies
  `Cslib.DataStructure.ApproximateMembership.NoFalseNegatives` along transcripts whose active set
  stays inside `S`.
- `combinedFPR_eq`, `combinedFPR_le_add`, `add_sub_combinedFPR`: exact algebraic identity and
  union bound `ε_tot = ε₁ + ε₂ - ε₁ * ε₂ ≤ ε₁ + ε₂` (`main.tex:221–228`).
- `uniform_bitVec_match_prob_real`, `uniform_twoStage_fp_prob_real`: exact uniform-fingerprint
  probabilities `2^(-F)` (single-stage FPR and opportunistic-skip probability) and
  `1 - (1 - 2^(-F)) * (1 - 2^(-G))` (two-stage combined FPR) using
  `Cslib.Probability.PMF.uniformOfFintype` (`main.tex:222, 239–241, 270`).
- `cascadeQuery_noFalseNegatives`, `cascade_remainder_le_prod`, `cascade_fpr_le_sum`: zero false
  negatives, multiplicative remainder decay, and multi-stage FPR union bound for cascaded ZOR
  stages (`main.tex:275–281`).
- `auxRelativeOverhead_zorFuse_example`, `auxRelativeOverhead_zorZorFuse_example`: exact values
  for the representative Section 2.7 regimes (`main.tex:286–299`).
-/

public section

namespace Papers.arxiv_2602_03525

open Finset Cslib.Probability.PMF Cslib.DataStructure.ApproximateMembership
open scoped ENNReal

section TwoStageAndOpportunisticSkip

variable {K : Type*} {m F : ℕ}

/-- The opportunistic-skip remainder `A' = {x ∈ A | pureZOR returns false on x} ⊆ A`
(`main.tex:214, 269`). -/
def opportunisticRemainder (H : K → Finset (Fin m)) (f : K → BitVec F)
    (T : Fin m → BitVec F) (A : Finset K) : Finset K :=
  A.filter fun x ↦ !xorQuery H f T x

theorem mem_opportunisticRemainder_iff {H : K → Finset (Fin m)} {f : K → BitVec F}
    {T : Fin m → BitVec F} {A : Finset K} {x : K} :
    x ∈ opportunisticRemainder H f T A ↔ x ∈ A ∧ xorQuery H f T x = false := by
  simp [opportunisticRemainder]

theorem opportunisticRemainder_subset (H : K → Finset (Fin m)) (f : K → BitVec F)
    (T : Fin m → BitVec F) (A : Finset K) :
    opportunisticRemainder H f T A ⊆ A := by
  simp [opportunisticRemainder]

/-- Opportunistic skip never increases the number of keys stored in the auxiliary filter
(`main.tex:272`). -/
theorem card_opportunisticRemainder_le (H : K → Finset (Fin m)) (f : K → BitVec F)
    (T : Fin m → BitVec F) (A : Finset K) :
    (opportunisticRemainder H f T A).card ≤ A.card :=
  Finset.card_le_card (opportunisticRemainder_subset H f T A)

/-- Two-stage ZOR membership query (`main.tex:218–219`): consults the main pure ZOR filter first
and falls back to `auxQuery` if needed. -/
def zorQuery (H : K → Finset (Fin m)) (f : K → BitVec F)
    (T : Fin m → BitVec F) (auxQuery : K → Bool) (y : K) : Bool :=
  xorQuery H f T y || auxQuery y

theorem zorQuery_eq_true_iff {H : K → Finset (Fin m)} {f : K → BitVec F}
    {T : Fin m → BitVec F} {auxQuery : K → Bool} {y : K} :
    zorQuery H f T auxQuery y = true ↔ xorQuery H f T y = true ∨ auxQuery y = true := by
  simp [zorQuery]

/-- False-positive-only semantics of two-stage ZOR with opportunistic skip (`main.tex:214, 269`):
if the auxiliary filter has zero false negatives on `A'`, then the combined ZOR filter has zero
false negatives on the entire key set `S`. -/
theorem zorQuery_noFalseNegatives_of_aux_on_opportunistic [DecidableEq K]
    (H : K → Finset (Fin m)) (f : K → BitVec F)
    (pickCell : (R : Finset K) → (activeCells H R).Nonempty → Fin m)
    (hCell : ∀ R hne, pickCell R hne ∈ minDegCells H R)
    (pickKey : (R : Finset K) → (v : Fin m) → (incidentKeys H R v).Nonempty → K)
    (hKey : ∀ R v hne, pickKey R v hne ∈ incidentKeys H R v)
    (S : Finset K) (auxQuery : K → Bool)
    (hAux : ∀ x ∈ opportunisticRemainder H f
      (pureZORTable H f pickCell hCell pickKey S)
      (zorPeel H pickCell hCell pickKey S).2, auxQuery x = true)
    {x : K} (hx : x ∈ S) :
    zorQuery H f (pureZORTable H f pickCell hCell pickKey S) auxQuery x = true := by
  set T := pureZORTable H f pickCell hCell pickKey S
  set A := (zorPeel H pickCell hCell pickKey S).2
  rw [zorQuery_eq_true_iff]
  by_cases hA : x ∈ A
  · cases hmain : xorQuery H f T x
    · right
      exact hAux x (mem_opportunisticRemainder_iff.mpr ⟨hA, hmain⟩)
    · left
      rfl
  · left
    exact pureZOR_noFalseNegatives_on_kept H pickCell hCell pickKey hKey f S
      (Finset.mem_sdiff.mpr ⟨hx, hA⟩)

/-- Corollary without opportunistic skip: if `auxQuery` has zero false negatives on all of `A`,
then the two-stage ZOR filter has zero false negatives on all of `S` (`main.tex:213`). -/
theorem zorQuery_noFalseNegatives_of_aux_on_abandoned [DecidableEq K]
    (H : K → Finset (Fin m)) (f : K → BitVec F)
    (pickCell : (R : Finset K) → (activeCells H R).Nonempty → Fin m)
    (hCell : ∀ R hne, pickCell R hne ∈ minDegCells H R)
    (pickKey : (R : Finset K) → (v : Fin m) → (incidentKeys H R v).Nonempty → K)
    (hKey : ∀ R v hne, pickKey R v hne ∈ incidentKeys H R v)
    (S : Finset K) (auxQuery : K → Bool)
    (hAux : ∀ x ∈ (zorPeel H pickCell hCell pickKey S).2, auxQuery x = true)
    {x : K} (hx : x ∈ S) :
    zorQuery H f (pureZORTable H f pickCell hCell pickKey S) auxQuery x = true :=
  zorQuery_noFalseNegatives_of_aux_on_opportunistic H f pickCell hCell pickKey hKey S auxQuery
    (fun y hy ↦ hAux y (opportunisticRemainder_subset H f _ _ hy)) hx

/-- Bridge to `Cslib.DataStructure.ApproximateMembership.NoFalseNegatives`: any static filter
`q : Fin U → Bool` with zero false negatives on `S` satisfies `NoFalseNegatives ops tr` on every
transcript `tr` answering `.query u` via `q u` whenever the active set before `idx` lies in `S`. -/
theorem staticFilter_noFalseNegatives {U : ℕ} {S : Finset (Fin U)} {q : Fin U → Bool}
    (hq : ∀ u ∈ S, q u = true)
    {ops : List (Op U)} {tr : List (Label U)}
    (hSub : ∀ idx < ops.length, activeSetBefore ops idx ⊆ S)
    (hAns : ∀ idx < ops.length, ∀ u : Fin U,
      ops[idx]? = some (.query u) → tr[idx]? = some ⟨.query u, q u⟩) :
    NoFalseNegatives ops tr := by
  intro idx hidx u hop hu
  rw [hAns idx hidx u hop, hq u (hSub idx hidx hu)]

end TwoStageAndOpportunisticSkip

section FalsePositiveAnalysis

/-- Exact combined false-positive probability of two independent filter stages (`main.tex:222`). -/
def combinedFPR (ε₁ ε₂ : ℝ) : ℝ :=
  1 - (1 - ε₁) * (1 - ε₂)

theorem combinedFPR_eq (ε₁ ε₂ : ℝ) :
    combinedFPR ε₁ ε₂ = ε₁ + ε₂ - ε₁ * ε₂ := by
  unfold combinedFPR
  ring

/-- Union bound `ε_tot ≤ ε₁ + ε₂` (`main.tex:225`). -/
theorem combinedFPR_le_add {ε₁ ε₂ : ℝ} (h₁ : 0 ≤ ε₁) (h₂ : 0 ≤ ε₂) :
    combinedFPR ε₁ ε₂ ≤ ε₁ + ε₂ := by
  rw [combinedFPR_eq]
  have hmul : 0 ≤ ε₁ * ε₂ := mul_nonneg h₁ h₂
  linarith

/-- Exact slack between the union bound and `ε_tot` is `ε₁ * ε₂` (`main.tex:228`). -/
theorem add_sub_combinedFPR (ε₁ ε₂ : ℝ) :
    (ε₁ + ε₂) - combinedFPR ε₁ ε₂ = ε₁ * ε₂ := by
  rw [combinedFPR_eq]
  ring

private theorem fintype_card_bitVec (w : ℕ) : Fintype.card (BitVec w) = 2 ^ w := by
  have h := FinEnum.card_bitVec w
  rwa [← FinEnum.card_eq_fintypeCard]

/-- Uniform fingerprint match probability in `ℝ≥0∞`: for any fixed `c : BitVec F`, a uniform
`F`-bit fingerprint matches `c` with exact probability `(2 ^ F)⁻¹`
(`main.tex:239, 270`). -/
theorem uniform_bitVec_match_prob_ennreal (F : ℕ) (c : BitVec F) :
    (uniformOfFintype (BitVec F)).toOuterMeasure {v | c = v} = ((2 ^ F : ℕ) : ℝ≥0∞)⁻¹ := by
  have hset : ({v : BitVec F | c = v} : Set (BitVec F)) = {c} := by
    ext v
    simp [eq_comm]
  rw [hset, PMF.toOuterMeasure_apply_singleton, uniformOfFintype_apply, fintype_card_bitVec]

/-- Uniform fingerprint match probability in `ℝ`: equals `2 ^ (-F)` (`main.tex:239, 270`), giving
both the single-stage false-positive rate `ε₁ = 2^(-F)` and the opportunistic-skip probability
for an abandoned key. -/
theorem uniform_bitVec_match_prob_real (F : ℕ) (c : BitVec F) :
    ((uniformOfFintype (BitVec F)).toOuterMeasure {v | c = v}).toReal = (2 : ℝ) ^ (-(F : ℝ)) := by
  rw [uniform_bitVec_match_prob_ennreal, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    Nat.cast_pow, Nat.cast_ofNat, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]

/-- Exact two-stage combined false-positive probability under independent uniform `F`-bit and
`G`-bit fingerprints (`main.tex:222–225, 239–241`):
`P(c₁ = v₁ ∨ c₂ = v₂) = 1 - (1 - 2^(-F)) * (1 - 2^(-G))`. -/
theorem uniform_twoStage_fp_prob_real (F G : ℕ) (c₁ : BitVec F) (c₂ : BitVec G) :
    ((uniformOfFintype (BitVec F × BitVec G)).toOuterMeasure
      {p | c₁ = p.1 ∨ c₂ = p.2}).toReal =
      combinedFPR ((2 : ℝ) ^ (-(F : ℝ))) ((2 : ℝ) ^ (-(G : ℝ))) := by
  set E : Set (BitVec F × BitVec G) := {p | c₁ = p.1 ∨ c₂ = p.2}
  have hreal_add :
      ((uniformOfFintype (BitVec F × BitVec G)).toOuterMeasure E).toReal +
        ((uniformOfFintype (BitVec F × BitVec G)).toOuterMeasure Eᶜ).toReal = 1 :=
    toOuterMeasure_toReal_add_compl _ E
  have hcompl_eval :
      ((uniformOfFintype (BitVec F × BitVec G)).toOuterMeasure Eᶜ).toReal =
        (1 - (2 : ℝ) ^ (-(F : ℝ))) * (1 - (2 : ℝ) ^ (-(G : ℝ))) := by
    classical
    rw [toOuterMeasure_apply_toReal]
    have hp : ∀ p : BitVec F × BitVec G,
        ((uniformOfFintype (BitVec F × BitVec G)) p).toReal =
          (((2 ^ F * 2 ^ G : ℕ) : ℝ))⁻¹ := by
      intro p
      rw [uniformOfFintype_apply, Fintype.card_prod, fintype_card_bitVec, fintype_card_bitVec,
        ENNReal.toReal_inv, ENNReal.toReal_natCast]
    have hsum :
        (∑ a : BitVec F × BitVec G,
          if a ∈ Eᶜ then ((uniformOfFintype (BitVec F × BitVec G)) a).toReal else 0) =
        ((Finset.univ.filter (fun p : BitVec F × BitVec G ↦ p ∈ Eᶜ)).card : ℝ) *
          (((2 ^ F * 2 ^ G : ℕ) : ℝ))⁻¹ := by
      calc (∑ a : BitVec F × BitVec G,
              if a ∈ Eᶜ then ((uniformOfFintype (BitVec F × BitVec G)) a).toReal else 0)
          = ∑ a : BitVec F × BitVec G,
              if a ∈ Eᶜ then (((2 ^ F * 2 ^ G : ℕ) : ℝ))⁻¹ else 0 := by
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            split_ifs
            · exact hp a
            · rfl
        _ = ∑ _a ∈ Finset.univ.filter (fun p : BitVec F × BitVec G ↦ p ∈ Eᶜ),
              (((2 ^ F * 2 ^ G : ℕ) : ℝ))⁻¹ := by
            rw [← Finset.sum_filter]
        _ = ((Finset.univ.filter (fun p : BitVec F × BitVec G ↦ p ∈ Eᶜ)).card : ℝ) *
              (((2 ^ F * 2 ^ G : ℕ) : ℝ))⁻¹ := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hcongr :
        (∑ a : BitVec F × BitVec G,
          @ite ℝ (a ∈ Eᶜ) (Classical.propDecidable _)
            ((uniformOfFintype (BitVec F × BitVec G)) a).toReal 0) =
        (∑ a : BitVec F × BitVec G,
          if a ∈ Eᶜ then ((uniformOfFintype (BitVec F × BitVec G)) a).toReal else 0) :=
      Finset.sum_congr rfl fun a _ ↦ by by_cases ha : a ∈ Eᶜ <;> simp [ha]
    rw [hcongr, hsum]
    have hfilt :
        Finset.univ.filter (fun p : BitVec F × BitVec G ↦ p ∈ Eᶜ) =
          (Finset.univ.erase c₁) ×ˢ (Finset.univ.erase c₂) := by
      ext ⟨v₁, v₂⟩
      simp only [E, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_compl_iff,
        Set.mem_ofPred_eq, not_or, Finset.mem_product, Finset.mem_erase, and_true]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨Ne.symm h1, Ne.symm h2⟩, fun ⟨h1, h2⟩ ↦ ⟨Ne.symm h1, Ne.symm h2⟩⟩
    rw [hfilt, Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ c₁),
      Finset.card_erase_of_mem (Finset.mem_univ c₂), Finset.card_univ, Finset.card_univ,
      fintype_card_bitVec, fintype_card_bitVec]
    have h1F : 1 ≤ 2 ^ F := Nat.one_le_two_pow
    have h1G : 1 ≤ 2 ^ G := Nat.one_le_two_pow
    have h2F : (2 : ℝ) ^ F ≠ 0 := by positivity
    have h2G : (2 : ℝ) ^ G ≠ 0 := by positivity
    rw [Nat.cast_mul, Nat.cast_sub h1F, Nat.cast_sub h1G, Nat.cast_pow, Nat.cast_pow,
      Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one,
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_natCast, Real.rpow_natCast]
    field_simp
  unfold combinedFPR
  linarith

end FalsePositiveAnalysis

section CascadingStages

variable {K : Type*} [DecidableEq K]

/-- Multi-stage cascaded ZOR query (`main.tex:275–281`): returns `true` if any ZOR stage or the
final fallback filter accepts `y`. -/
def cascadeQuery (stages : List (K → Bool)) (finalAux : K → Bool) (y : K) : Bool :=
  stages.any (fun q ↦ q y) || finalAux y

/-- Stage-by-stage coverage condition for a multi-stage ZOR cascade (`main.tex:276`):
each stage `(q, Rnext)` accepts every key in `R \ Rnext`, and `finalAux` accepts the final
remainder. -/
def CascadeCovers (R : Finset K) : List ((K → Bool) × Finset K) → (K → Bool) → Prop
  | [], finalAux => ∀ x ∈ R, finalAux x = true
  | (q, Rnext) :: rest, finalAux =>
    (∀ x ∈ R \ Rnext, q x = true) ∧ CascadeCovers Rnext rest finalAux

theorem cascadeCovers_nil_iff {R : Finset K} {finalAux : K → Bool} :
    CascadeCovers R [] finalAux ↔ ∀ x ∈ R, finalAux x = true :=
  Iff.rfl

theorem cascadeCovers_cons_iff {R Rnext : Finset K} {q : K → Bool}
    {rest : List ((K → Bool) × Finset K)} {finalAux : K → Bool} :
    CascadeCovers R ((q, Rnext) :: rest) finalAux ↔
      (∀ x ∈ R \ Rnext, q x = true) ∧ CascadeCovers Rnext rest finalAux :=
  Iff.rfl

/-- Zero false negatives for a multi-stage cascade (`main.tex:276`): if `CascadeCovers R stages
finalAux` holds, then `cascadeQuery` returns `true` for every key `x ∈ R`. -/
theorem cascadeQuery_noFalseNegatives :
    ∀ (stages : List ((K → Bool) × Finset K)) (finalAux : K → Bool) (R : Finset K),
      CascadeCovers R stages finalAux →
      ∀ x ∈ R, cascadeQuery (stages.map Prod.fst) finalAux x = true
  | [], finalAux, _, h, x, hx => by
    simp only [cascadeQuery, List.map_nil, List.any_nil, Bool.false_or]
    exact h x hx
  | (q, Rnext) :: rest, finalAux, R, ⟨hstage, hrest⟩, x, hx => by
    simp only [cascadeQuery, List.map_cons, List.any_cons]
    by_cases hxNext : x ∈ Rnext
    · have hrec := cascadeQuery_noFalseNegatives rest finalAux Rnext hrest x hxNext
      simp only [cascadeQuery] at hrec
      cases q x
      · simpa using hrec
      · simp
    · rw [hstage x (Finset.mem_sdiff.mpr ⟨hx, hxNext⟩)]
      simp

/-- Multiplicative remainder decay across `k` cascaded stages (`main.tex:277–278`): if stage `i`
retains at most fraction `α_i ≥ 0` of its input keys, then after `k` stages at most
`(∏ i, α_i) * n` keys remain. -/
theorem cascade_remainder_le_prod {k : ℕ} (sizes : Fin (k + 1) → ℝ) (α : Fin k → ℝ)
    (hα : ∀ i, 0 ≤ α i)
    (hstep : ∀ i : Fin k, sizes i.succ ≤ α i * sizes i.castSucc) :
    sizes (Fin.last k) ≤ (∏ i : Fin k, α i) * sizes 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hprev := ih (fun i ↦ sizes i.castSucc) (fun i ↦ α i.castSucc)
      (fun i ↦ hα i.castSucc) (fun i ↦ hstep i.castSucc)
    have hlast := hstep (Fin.last k)
    have hprod : ∏ i : Fin (k + 1), α i = (∏ i : Fin k, α i.castSucc) * α (Fin.last k) :=
      Fin.prod_univ_castSucc α
    rw [hprod]
    calc sizes (Fin.last (k + 1))
        = sizes (Fin.last k).succ := by rfl
      _ ≤ α (Fin.last k) * sizes (Fin.last k).castSucc := hlast
      _ ≤ α (Fin.last k) * ((∏ i : Fin k, α i.castSucc) * sizes 0) :=
          mul_le_mul_of_nonneg_left hprev (hα (Fin.last k))
      _ = (∏ i : Fin k, α i.castSucc) * α (Fin.last k) * sizes 0 := by ring

/-- Exact two-stage remainder formula `α₁ * α₂ * n` (`main.tex:277`). -/
theorem cascade_two_stage_remainder_eq {n n₁ n₂ α₁ α₂ : ℝ}
    (h₁ : n₁ = α₁ * n) (h₂ : n₂ = α₂ * n₁) :
    n₂ = α₁ * α₂ * n := by
  rw [h₂, h₁]
  ring

private theorem list_prod_one_sub_le_one (εs : List ℝ) (hε : ∀ ε ∈ εs, 0 ≤ ε ∧ ε ≤ 1) :
    (εs.map fun ε ↦ 1 - ε).prod ≤ 1 := by
  induction εs with
  | nil => simp
  | cons y ys ih =>
    have hy0 : 0 ≤ y := (hε y List.mem_cons_self).1
    have hy1 : y ≤ 1 := (hε y List.mem_cons_self).2
    have hys : ∀ z ∈ ys, 0 ≤ z ∧ z ≤ 1 :=
      fun z hz ↦ hε z (List.mem_cons_of_mem y hz)
    have hys_nonneg : 0 ≤ (ys.map fun z ↦ 1 - z).prod :=
      List.prod_nonneg fun a ha ↦ by
        rcases List.mem_map.mp ha with ⟨z, hz, rfl⟩
        linarith [(hys z hz).2]
    have hys_le := ih hys
    simp only [List.map_cons, List.prod_cons]
    nlinarith

/-- Multi-stage combined false-positive union bound (`main.tex:275–281`): for independent stage
false-positive rates `ε_i ∈ [0, 1]`, `1 - ∏ (1 - ε_i) ≤ ∑ ε_i`. -/
theorem cascade_fpr_le_sum (εs : List ℝ) (hε : ∀ ε ∈ εs, 0 ≤ ε ∧ ε ≤ 1) :
    1 - (εs.map fun ε ↦ 1 - ε).prod ≤ εs.sum := by
  induction εs with
  | nil => simp
  | cons ε rest ih =>
    have hε0 : 0 ≤ ε := (hε ε List.mem_cons_self).1
    have hε1 : ε ≤ 1 := (hε ε List.mem_cons_self).2
    have hrest : ∀ x ∈ rest, 0 ≤ x ∧ x ≤ 1 :=
      fun x hx ↦ hε x (List.mem_cons_of_mem ε hx)
    have hih := ih hrest
    have hprod_le : (rest.map fun x ↦ 1 - x).prod ≤ 1 :=
      list_prod_one_sub_le_one rest hrest
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    nlinarith

/-- Relative auxiliary overhead formula `Δ = α₁ * c * ((F + 8) / F)` from Section 2.7
(`main.tex:284, 294`). -/
noncomputable def auxRelativeOverhead (α₁ c F : ℝ) : ℝ :=
  α₁ * c * ((F + 8) / F)

/-- Exact evaluation of `Δ_{ZOR+FUSE}` for `α₁ = 0.5%`, `c = 1.075`, `F = 16` (`main.tex:288`):
equals `0.0080625` (`≈ 0.81%`). -/
theorem auxRelativeOverhead_zorFuse_example :
    auxRelativeOverhead (5 / 1000) (1075 / 1000) 16 = 129 / 16000 := by
  unfold auxRelativeOverhead
  norm_num

/-- Exact evaluation of `Δ_{ZOR+ZOR+FUSE}` for `α₁ = 0.5%`, `c = 1.01`, `F = 16` (`main.tex:298`):
equals `0.007575` (`≈ 0.76%`). -/
theorem auxRelativeOverhead_zorZorFuse_example :
    auxRelativeOverhead (5 / 1000) (101 / 100) 16 = 303 / 40000 := by
  unfold auxRelativeOverhead
  norm_num

/-- Diminishing return of cascading auxiliary stages (`main.tex:300–304`): improving the auxiliary
overhead factor from `c₁` to `c₂` reduces total relative overhead by exactly
`α₁ * (c₁ - c₂) * ((F + 8) / F)`, scaled linearly by `α₁`. -/
theorem auxRelativeOverhead_sub (α₁ c₁ c₂ F : ℝ) :
    auxRelativeOverhead α₁ c₁ F - auxRelativeOverhead α₁ c₂ F =
      α₁ * (c₁ - c₂) * ((F + 8) / F) := by
  unfold auxRelativeOverhead
  ring

end CascadingStages

end Papers.arxiv_2602_03525
