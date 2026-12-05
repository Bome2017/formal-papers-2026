module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jordi Pérez-Guijarro, "Analysis of the
   sample complexity for PAC-learning functions defined over quantum states", arXiv:2607.07572,
   https://arxiv.org/abs/2607.07572. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.MachineLearning.PACLearning.Defs
public import Cslib.MachineLearning.PACLearning.VCDimension
public import CslibFrontier.Probability.Product
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic
import CslibFrontier.MachineLearning.PACLearning.EpsilonNet
import CslibFrontier.MachineLearning.PACLearning.VCUpperBound
import CslibFrontier.Probability.Chernoff
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Optimal Realizable Classical PAC Learning (Hanneke 2016) on Finite Domains

This module gives an unconditional proof under standard Lean axioms of Hanneke's optimal
realizable PAC learning upper bound `m = O((d + ln(1 / δ)) / ε)` on finite domains `Fin N`,
cited in Section 2 (`main.tex:101`) and used in Appendix E (`main.tex:977`) for Theorem 2
(`proposition_sufficient`).

## Main definitions

* `hannekeSubsamples`: Hanneke's recursive 3-branch subsampling ERM ensemble.
* `hannekeLearner`: the majority-vote deterministic learner on `Fin N` with `m` examples.

## Main results

* `hanneke_pac_upper_bound`: there exists a universal constant `C > 0` such that for any
  finite domain `Fin N`, any concept class `C_cls` with shattered sets of cardinality at most `d`,
  any `ε, δ ∈ (0, 1)`, and any `m ≥ C * (d + ln(1 / δ)) / ε`, `hannekeLearner` achieves error
  at most `ε` with probability at least `1 - δ` over `m` i.i.d. examples.
-/

public section

namespace Papers.arxiv_2607_07572

open Finset MeasureTheory Cslib.MachineLearning.PACLearning Cslib.Probability.PMF
open scoped ENNReal NNReal BigOperators

/-! ### Consistent ERM on lists and Hanneke's recursive ensemble -/

section HannekeDef

variable {N : ℕ}

/-- A deterministic consistent concept selector for a concept class `C` on `Fin N`: when the
list of labeled examples is realized by some `c ∈ C`, returns such a `c`. -/
noncomputable def listERM (C : ConceptClass (Fin N) Bool)
    (L : List (Fin N × Bool)) : Fin N → Bool := by
  classical
  exact if h : ∃ c ∈ C, ∀ p ∈ L, c p.1 = p.2 then h.choose else fun _ => false

theorem listERM_spec {C : ConceptClass (Fin N) Bool} {L : List (Fin N × Bool)}
    {cStar : Fin N → Bool} (hcStar : cStar ∈ C) (hL : ∀ p ∈ L, cStar p.1 = p.2) :
    listERM C L ∈ C ∧ ∀ p ∈ L, listERM C L p.1 = p.2 := by
  classical
  have hex : ∃ c ∈ C, ∀ p ∈ L, c p.1 = p.2 := ⟨cStar, hcStar, hL⟩
  unfold listERM
  rw [dite_eq_left hex]
  exact hex.choose_spec

/-- Hanneke's recursive subsampling ensemble: splits `S` into 4 blocks `(S₀, S₁, S₂, S₃)` and
recurses on `S₀` with the three pairwise unions `S₂ ++ S₃`, `S₁ ++ S₃`, `S₁ ++ S₂` appended to
the fixed set `T`. -/
noncomputable def hannekeSubsamples (C : ConceptClass (Fin N) Bool)
    (S T : List (Fin N × Bool)) : List (Fin N → Bool) :=
  if S.length < 4 then
    [listERM C (S ++ T)]
  else
    let q := S.length / 4
    let r := S.length - 3 * q
    let S₀ := S.take r
    let S₁ := (S.drop r).take q
    let S₂ := (S.drop (r + q)).take q
    let S₃ := S.drop (r + 2 * q)
    hannekeSubsamples C S₀ (S₂ ++ S₃ ++ T) ++
      hannekeSubsamples C S₀ (S₁ ++ S₃ ++ T) ++
      hannekeSubsamples C S₀ (S₁ ++ S₂ ++ T)
termination_by S.length
decreasing_by
  all_goals
    simp only [List.length_take]
    omega

theorem hannekeSubsamples_length_pos (C : ConceptClass (Fin N) Bool)
    (S T : List (Fin N × Bool)) : 0 < (hannekeSubsamples C S T).length := by
  induction hn : S.length using Nat.strong_induction_on generalizing S T with
  | ind n ih =>
    rw [hannekeSubsamples]
    split_ifs with hlt
    · simp
    · dsimp only
      have hlen : (S.take (S.length - 3 * (S.length / 4))).length < n := by
        rw [List.length_take]; omega
      have h1 := ih _ hlen (S.take (S.length - 3 * (S.length / 4)))
        ((S.drop (S.length - 3 * (S.length / 4) + S.length / 4)).take (S.length / 4) ++
          S.drop (S.length - 3 * (S.length / 4) + 2 * (S.length / 4)) ++ T) rfl
      simp only [List.length_append]
      omega

/-- The ensemble size depends only on `S.length`, not on `T` or the contents of `S`. -/
theorem hannekeSubsamples_length_eq (C : ConceptClass (Fin N) Bool)
    (S : List (Fin N × Bool)) (T₁ T₂ : List (Fin N × Bool)) :
    (hannekeSubsamples C S T₁).length = (hannekeSubsamples C S T₂).length := by
  induction hn : S.length using Nat.strong_induction_on generalizing S T₁ T₂ with
  | ind n ih =>
    rw [hannekeSubsamples, hannekeSubsamples]
    split_ifs with hlt
    · rfl
    · dsimp only
      have hlen : (S.take (S.length - 3 * (S.length / 4))).length < n := by
        rw [List.length_take]; omega
      simp only [List.length_append]
      congr 1
      · congr 1
        · exact ih _ hlen _ _ _ rfl
        · exact ih _ hlen _ _ _ rfl
      · exact ih _ hlen _ _ _ rfl

/-- Every hypothesis in `hannekeSubsamples C S T` belongs to `C` and is consistent with `T`
whenever `S ++ T` is realized by `cStar ∈ C`. -/
theorem hannekeSubsamples_mem_consistent (C : ConceptClass (Fin N) Bool)
    (S T : List (Fin N × Bool)) {cStar : Fin N → Bool} (hcStar : cStar ∈ C)
    (hS : ∀ p ∈ S, cStar p.1 = p.2) (hT : ∀ p ∈ T, cStar p.1 = p.2) :
    ∀ h ∈ hannekeSubsamples C S T, h ∈ C ∧ ∀ p ∈ T, h p.1 = p.2 := by
  induction hn : S.length using Nat.strong_induction_on generalizing S T with
  | ind n ih =>
    rw [hannekeSubsamples]
    split_ifs with hlt
    · intro h hh
      simp only [List.mem_singleton] at hh; subst hh
      have hspec := listERM_spec hcStar fun p hp =>
        (List.mem_append.mp hp).elim (hS p) (hT p)
      exact ⟨hspec.1, fun p hp => hspec.2 p (List.mem_append_right _ hp)⟩
    · dsimp only
      have hlen : (S.take (S.length - 3 * (S.length / 4))).length < n := by
        rw [List.length_take]; omega
      have hsub : ∀ p ∈ S.take (S.length - 3 * (S.length / 4)), cStar p.1 = p.2 :=
        fun p hp => hS p (List.mem_of_mem_take hp)
      have hsub1 : ∀ p ∈ (S.drop (S.length - 3 * (S.length / 4))).take (S.length / 4),
          cStar p.1 = p.2 := fun p hp => hS p (List.mem_of_mem_drop (List.mem_of_mem_take hp))
      have hsub2 : ∀ p ∈ (S.drop (S.length - 3 * (S.length / 4) + S.length / 4)).take
          (S.length / 4), cStar p.1 = p.2 :=
        fun p hp => hS p (List.mem_of_mem_drop (List.mem_of_mem_take hp))
      have hsub3 : ∀ p ∈ S.drop (S.length - 3 * (S.length / 4) + 2 * (S.length / 4)),
          cStar p.1 = p.2 := fun p hp => hS p (List.mem_of_mem_drop hp)
      have hcat : ∀ {A B : List (Fin N × Bool)},
          (∀ p ∈ A, cStar p.1 = p.2) → (∀ p ∈ B, cStar p.1 = p.2) →
          ∀ p ∈ A ++ B ++ T, cStar p.1 = p.2 := fun hA hB p hp =>
        (List.mem_append.mp hp).elim (fun hAB => (List.mem_append.mp hAB).elim (hA p) (hB p)) (hT p)
      intro h hh
      rcases List.mem_append.mp hh with hh12 | hh3
      · rcases List.mem_append.mp hh12 with hh1 | hh2
        · obtain ⟨hC, hc⟩ := ih _ hlen _ _ hsub (hcat hsub2 hsub3) rfl h hh1
          exact ⟨hC, fun p hp => hc p (List.mem_append_right _ hp)⟩
        · obtain ⟨hC, hc⟩ := ih _ hlen _ _ hsub (hcat hsub1 hsub3) rfl h hh2
          exact ⟨hC, fun p hp => hc p (List.mem_append_right _ hp)⟩
      · obtain ⟨hC, hc⟩ := ih _ hlen _ _ hsub (hcat hsub1 hsub2) rfl h hh3
        exact ⟨hC, fun p hp => hc p (List.mem_append_right _ hp)⟩

/-- Majority vote over a list of Boolean hypotheses. -/
def majorityVote (H : List (Fin N → Bool)) (x : Fin N) : Bool :=
  decide (H.length ≤ 2 * H.countP fun h => h x == true)

/-- Fraction of hypotheses in `H` that disagree with `cStar` at `x`. -/
noncomputable def errFrac (H : List (Fin N → Bool)) (cStar : Fin N → Bool) (x : Fin N) : ℝ :=
  (H.countP (fun h => h x != cStar x) : ℝ) / (H.length : ℝ)

theorem errFrac_nonneg (H : List (Fin N → Bool)) (cStar : Fin N → Bool) (x : Fin N) :
    0 ≤ errFrac H cStar x := by
  unfold errFrac; positivity

theorem errFrac_le_one (H : List (Fin N → Bool)) (cStar : Fin N → Bool) (x : Fin N) :
    errFrac H cStar x ≤ 1 := by
  unfold errFrac
  rcases Nat.eq_zero_or_pos H.length with h0 | hpos
  · simp [h0]
  · rw [div_le_one (Nat.cast_pos.mpr hpos)]
    exact_mod_cast List.countP_le_length

theorem half_le_errFrac_of_majorityVote_ne {H : List (Fin N → Bool)} (hH : 0 < H.length)
    (cStar : Fin N → Bool) (x : Fin N) (hne : majorityVote H x ≠ cStar x) :
    (1 / 2 : ℝ) ≤ errFrac H cStar x := by
  unfold errFrac
  rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) (Nat.cast_pos.mpr hH), one_mul]
  have hsum : H.countP (fun h => h x == true) + H.countP (fun h => h x == false) = H.length := by
    clear hH hne
    induction H with
    | nil => simp
    | cons a l ih =>
      simp only [List.countP_cons, List.length_cons]
      cases a x <;>
        simp only [show (false == true) = false from rfl, show (false == false) = true from rfl,
          show (true == true) = true from rfl, show (true == false) = false from rfl,
          Bool.false_eq_true, ite_true, ite_false] <;>
        omega
  cases hc : cStar x
  · have hm : majorityVote H x = true := by
      cases hm' : majorityVote H x <;> simp_all
    have hle : H.length ≤ 2 * H.countP (fun h => h x == true) := by
      simpa [majorityVote] using hm
    have hcnt : H.countP (fun h => h x != false) = H.countP (fun h => h x == true) :=
      congrArg (List.countP · H) (funext fun h => by cases h x <;> rfl)
    rw [hcnt]
    have hcast : (H.length : ℝ) ≤ 2 * (H.countP (fun h => h x == true) : ℝ) := by
      exact_mod_cast hle
    linarith
  · have hm : majorityVote H x = false := by
      cases hm' : majorityVote H x <;> simp_all
    have hlt : 2 * H.countP (fun h => h x == true) < H.length := by
      simpa [majorityVote] using hm
    have hcnt : H.countP (fun h => h x != true) = H.countP (fun h => h x == false) :=
      congrArg (List.countP · H) (funext fun h => by cases h x <;> rfl)
    rw [hcnt]
    have hle : H.length ≤ 2 * H.countP (fun h => h x == false) := by omega
    have hcast : (H.length : ℝ) ≤ 2 * (H.countP (fun h => h x == false) : ℝ) := by
      exact_mod_cast hle
    linarith

/-- Hanneke's deterministic majority-vote PAC learner on `Fin N` using `m` examples. -/
noncomputable def hannekeLearner (C : ConceptClass (Fin N) Bool) {m : ℕ}
    (S : LabeledSample (Fin N) Bool m) : Fin N → Bool :=
  majorityVote (hannekeSubsamples C (List.ofFn S) [])

end HannekeDef

/-! ### Key pointwise and probabilistic lemmas for Hanneke's induction -/

section HannekeAnalysis

private theorem pmf_toOuterMeasure_ne_top {α : Type*} (q : PMF α) (S : Set α) :
    q.toOuterMeasure S ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top
    ((q.toOuterMeasure.mono (Set.subset_univ S)).trans_eq (by
      change q.toOuterMeasure Set.univ = 1
      rw [PMF.toOuterMeasure_apply]; simp))

/-- Pointwise 3-way majority trick: for `a, b, c ∈ [0, 1]` with `a + b + c ≥ 3/2`,
`1/2 ≤ (b + c) · 1_{a ≥ 1/2} + (a + c) · 1_{b ≥ 1/2} + (a + b) · 1_{c ≥ 1/2}`. -/
private theorem half_le_three_way_indicator {a b c : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hsum : (3 / 2 : ℝ) ≤ a + b + c) :
    (1 / 2 : ℝ) ≤
      (if (1 / 2 : ℝ) ≤ a then b + c else 0) +
      (if (1 / 2 : ℝ) ≤ b then a + c else 0) +
      (if (1 / 2 : ℝ) ≤ c then a + b else 0) := by
  by_cases ha : (1 / 2 : ℝ) ≤ a
  · have h2 : 0 ≤ if (1 / 2 : ℝ) ≤ b then a + c else 0 := by split_ifs <;> linarith
    have h3 : 0 ≤ if (1 / 2 : ℝ) ≤ c then a + b else 0 := by split_ifs <;> linarith
    rw [ite_eq_left ha]; linarith
  · by_cases hb : (1 / 2 : ℝ) ≤ b
    · have h3 : 0 ≤ if (1 / 2 : ℝ) ≤ c then a + b else 0 := by split_ifs <;> linarith
      rw [ite_eq_right ha, ite_eq_left hb]; linarith
    · have hc : (1 / 2 : ℝ) ≤ c := by linarith
      rw [ite_eq_right ha, ite_eq_right hb, ite_eq_left hc]; linarith

/-- The `1/2`-error region of an ensemble `H` with respect to ground truth `cStar`. -/
private noncomputable def badRegion {N : ℕ} (H : List (Fin N → Bool))
    (cStar : Fin N → Bool) : Finset (Fin N) := by
  classical
  exact Finset.univ.filter fun x => (1 / 2 : ℝ) ≤ errFrac H cStar x

/-- Probability weight of a `Finset` under `p : PMF (Fin N)`. -/
private noncomputable def pmfWeight {N : ℕ} (p : PMF (Fin N)) (M : Finset (Fin N)) : ℝ :=
  ∑ x ∈ M, (p x).toReal

private theorem pmfWeight_nonneg {N : ℕ} (p : PMF (Fin N)) (M : Finset (Fin N)) :
    0 ≤ pmfWeight p M :=
  Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg

private theorem pmfWeight_le_one {N : ℕ} (p : PMF (Fin N)) (M : Finset (Fin N)) :
    pmfWeight p M ≤ 1 := by
  calc
    pmfWeight p M ≤ ∑ x : Fin N, (p x).toReal :=
      Finset.sum_le_univ_sum_of_nonneg fun _ => ENNReal.toReal_nonneg
    _ = 1 := Cslib.Probability.PMF.sum_toReal p

/-- Conditional `PMF` on `Fin N` given membership in a positive-weight subset `M`. -/
private noncomputable def condPMF {N : ℕ} (p : PMF (Fin N)) (M : Finset (Fin N))
    (hM : 0 < pmfWeight p M) : PMF (Fin N) :=
  PMF.ofFintype (fun x => if x ∈ M then ENNReal.ofReal ((p x).toReal / pmfWeight p M) else 0) <| by
    have hsum : ∑ x : Fin N,
        (if x ∈ M then ENNReal.ofReal ((p x).toReal / pmfWeight p M) else 0) =
        ∑ x ∈ M, ENNReal.ofReal ((p x).toReal / pmfWeight p M) := by
      rw [← Finset.sum_filter]; congr 1; ext x; simp
    rw [hsum, ← ENNReal.ofReal_sum_of_nonneg (fun x _ => div_nonneg ENNReal.toReal_nonneg hM.le),
      ← Finset.sum_div, show ∑ x ∈ M, (p x).toReal = pmfWeight p M from rfl,
      div_self hM.ne', ENNReal.ofReal_one]

private theorem condPMF_apply {N : ℕ} (p : PMF (Fin N)) (M : Finset (Fin N))
    (hM : 0 < pmfWeight p M) (x : Fin N) :
    (condPMF p M hM x).toReal = if x ∈ M then (p x).toReal / pmfWeight p M else 0 := by
  simp only [condPMF, PMF.ofFintype_apply]
  split_ifs
  · exact ENNReal.toReal_ofReal (div_nonneg ENNReal.toReal_nonneg hM.le)
  · simp

/-- Conditional `ε`-net failure bound on `M`: if `m` i.i.d. draws from `p` land in `M` with
expected count `m * p(M) ≥ 2 * vcSampleSize d α δ'`, then with probability at most
`exp(-m * p(M) / 8) + δ'`, there exists `h ∈ C` consistent with the `m` samples whose
conditional error on `M` exceeds `α`. -/
private theorem conditional_eps_net_bound {N d m : ℕ} {C : ConceptClass (Fin N) Bool}
    (hC : ∀ W : Finset (Fin N), SetShatters C ↑W → W.card ≤ d)
    (p : PMF (Fin N)) (cStar : Fin N → Bool) (M : Finset (Fin N))
    {α δ' : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hδ0 : 0 < δ') (hδ1 : δ' ≤ 1)
    (hM : 0 < pmfWeight p M)
    (hNmin : 2 * vcSampleSize d α δ' ≤ (m : ℝ) * pmfWeight p M) :
    let q := Cslib.Probability.PMF.pi (fun _ : Fin m => p)
    (q.toOuterMeasure {xs : Fin m → Fin N |
      ∃ h ∈ C, (∀ i : Fin m, h (xs i) = cStar (xs i)) ∧
        α * pmfWeight p M < ∑ x ∈ M, if h x ≠ cStar x then (p x).toReal else 0}).toReal ≤
      Real.exp (-((m : ℝ) * pmfWeight p M) / 8) + δ' := by
  classical
  intro q
  let Bad := {xs : Fin m → Fin N |
    ∃ h ∈ C, (∀ i : Fin m, h (xs i) = cStar (xs i)) ∧
      α * pmfWeight p M < ∑ x ∈ M, if h x ≠ cStar x then (p x).toReal else 0}
  let k0 : ℕ := ⌈vcSampleSize d α δ'⌉₊
  let Few := {xs : Fin m → Fin N |
    ((Finset.univ.filter fun i : Fin m => xs i ∈ M).card : ℝ) ≤ (m : ℝ) * pmfWeight p M / 2}
  let ManyBad := {xs : Fin m → Fin N |
    k0 ≤ (Finset.univ.filter fun i : Fin m => xs i ∈ M).card ∧ xs ∈ Bad}
  have hsub : Bad ⊆ Few ∪ ManyBad := by
    intro xs hxs
    by_cases hfew : ((Finset.univ.filter fun i : Fin m => xs i ∈ M).card : ℝ) ≤
        (m : ℝ) * pmfWeight p M / 2
    · exact Or.inl hfew
    · refine Or.inr ⟨?_, hxs⟩
      have hgt : (m : ℝ) * pmfWeight p M / 2 <
          ((Finset.univ.filter fun i : Fin m => xs i ∈ M).card : ℝ) := lt_of_not_ge hfew
      exact Nat.ceil_le.mpr (by linarith)
  have hunion : (q.toOuterMeasure Bad).toReal ≤
      (q.toOuterMeasure Few).toReal + (q.toOuterMeasure ManyBad).toReal := by
    have h1 := measure_mono (μ := q.toOuterMeasure) hsub
    have h2 := measure_union_le (μ := q.toOuterMeasure) Few ManyBad
    have hne1 : q.toOuterMeasure Few ≠ ⊤ := pmf_toOuterMeasure_ne_top q Few
    have hne2 : q.toOuterMeasure ManyBad ≠ ⊤ := pmf_toOuterMeasure_ne_top q ManyBad
    calc
      (q.toOuterMeasure Bad).toReal ≤
          (q.toOuterMeasure Few + q.toOuterMeasure ManyBad).toReal :=
        ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hne1, hne2⟩) (h1.trans h2)
      _ = (q.toOuterMeasure Few).toReal + (q.toOuterMeasure ManyBad).toReal :=
        ENNReal.toReal_add hne1 hne2
  -- Step 1: Bound `Few` by multiplicative Chernoff lower tail.
  have hFew : (q.toOuterMeasure Few).toReal ≤ Real.exp (-((m : ℝ) * pmfWeight p M) / 8) := by
    let score : Fin m → Fin N → ℝ := fun _ x => if x ∈ M then 1 else 0
    have hscore : ∀ i x, x ∈ p.support → score i x ∈ Set.Icc (0 : ℝ) 1 := fun _ x _ => by
      dsimp only [score]; split_ifs <;> constructor <;> norm_num
    have hmean : (m : ℝ) * pmfWeight p M ≤
        ∑ i : Fin m, ∑ x : Fin N, (p x).toReal * score i x := by
      have hinner : ∑ x : Fin N, (p x).toReal * (if x ∈ M then (1 : ℝ) else 0) =
          pmfWeight p M := by
        simp_rw [mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
        congr 1; ext x; simp
      simp only [score, hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact le_rfl
    have hch := Cslib.Probability.PMF.pi_sum_le_one_sub_mul (fun _ : Fin m => p) score hscore
      hmean (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have hFeq : Few = {xs : Fin m → Fin N |
        ∑ i : Fin m, score i (xs i) ≤ (1 - 1 / 2) * ((m : ℝ) * pmfWeight p M)} := by
      ext xs
      simp only [Few, score, Set.mem_ofPred_eq, Finset.card_filter, Nat.cast_sum,
        Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      constructor <;> intro h <;> linarith
    rw [hFeq]
    refine hch.trans (Real.exp_le_exp.mpr ?_)
    ring_nf; exact le_rfl
  -- Step 2: Condition `ManyBad` on the subset `I = {i | xs i ∈ M}` with `k0 ≤ I.card`.
  have hMany : (q.toOuterMeasure ManyBad).toReal ≤ δ' := by
    let pM := condPMF p M hM
    -- Express `(q.toOuterMeasure ManyBad).toReal` as a finite sum over `xs : Fin m → Fin N`.
    have hq_sum : ∀ S : Set (Fin m → Fin N),
        (q.toOuterMeasure S).toReal =
          ∑ xs : Fin m → Fin N, if xs ∈ S then ∏ i : Fin m, (p (xs i)).toReal else 0 := by
      intro S
      rw [PMF.toOuterMeasure_apply_fintype,
        ENNReal.toReal_sum (fun xs _ => by
          rw [Set.indicator_apply]; split_ifs
          · exact q.apply_ne_top xs
          · exact ENNReal.zero_ne_top)]
      refine Finset.sum_congr rfl fun xs _ => ?_
      rw [Set.indicator_apply]
      split_ifs
      · simp only [q, Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod]
      · simp
    rw [hq_sum ManyBad]
    -- Partition the sum by `I = {i | xs i ∈ M}`.
    have hpart : ∀ (f : (Fin m → Fin N) → ℝ),
        (∑ xs : Fin m → Fin N, if xs ∈ ManyBad then f xs else 0) =
        ∑ I : Finset (Fin m), ∑ xs : Fin m → Fin N,
          if (Finset.univ.filter fun i => xs i ∈ M) = I ∧ xs ∈ ManyBad then f xs else 0 := by
      intro f
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun xs _ => ?_
      symm
      rw [Finset.sum_eq_single (Finset.univ.filter fun i => xs i ∈ M)]
      · simp
      · intro I _ hne; simp [hne.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    refine le_trans (le_of_eq (by
      trans (∑ xs : Fin m → Fin N, if xs ∈ ManyBad then ∏ i : Fin m, (p (xs i)).toReal else 0)
      · exact Finset.sum_congr rfl fun xs _ => by split_ifs <;> rfl
      · exact hpart _)) ?_
    -- For each `I` with `k0 ≤ I.card`, bound the inner sum by `δ' * P({i | xs i ∈ M} = I)`.
    have hfiber : ∀ I : Finset (Fin m),
        (∑ xs : Fin m → Fin N,
          if (Finset.univ.filter fun i => xs i ∈ M) = I ∧ xs ∈ ManyBad
          then ∏ i : Fin m, (p (xs i)).toReal else 0) ≤
        δ' * ∑ xs : Fin m → Fin N,
          if (Finset.univ.filter fun i => xs i ∈ M) = I
          then ∏ i : Fin m, (p (xs i)).toReal else 0 := by
      intro I
      by_cases hI : k0 ≤ I.card
      · -- Define the restricted bad event on `Fin I.card → Fin N` under `pM`.
        let e : Fin I.card ≃ {i : Fin m // i ∈ I} :=
          (Fintype.equivFinOfCardEq (Fintype.card_coe I)).symm
        let BadI : Set (Fin I.card → Fin N) := {ys |
          ∃ h ∈ C, (∀ j : Fin I.card, h (ys j) = cStar (ys j)) ∧
            α < ∑ x : Fin N, if h x ≠ cStar x then (pM x).toReal else 0}
        -- Apply `Cslib.MachineLearning.PACLearning.measure_pi_not_isEpsNet_le_of_vcSampleSize_le`.
        let G : ConceptClass (Fin N) Bool :=
          (fun h : Fin N → Bool => fun x : Fin N => decide (h x ≠ cStar x)) '' C
        have hG_vc : ∀ W : Finset (Fin N), SetShatters G ↑W → W.card ≤ d := by
          intro W hW
          refine hC W fun T hT => ?_
          let T' : Set (Fin N) := {x ∈ (W : Set (Fin N)) | (x ∈ T) ↔ (cStar x = false)}
          obtain ⟨g, ⟨h, hh, rfl⟩, hgw⟩ := hW T' fun x hx => hx.1
          refine ⟨h, hh, Set.ext fun x => ?_⟩
          have hx := congrArg (x ∈ ·) hgw
          simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
            decide_eq_true_eq, T', Set.mem_ofPred_eq, eq_iff_iff] at hx ⊢
          by_cases hxW : x ∈ (W : Set (Fin N))
          · cases hc : cStar x <;> cases hhx : h x <;> simp_all
          · simp [hxW, show x ∉ T from fun hxt => hxW (hT hxt)]
        have hnet_meas := measure_pi_not_isEpsNet_le_of_vcSampleSize_le pM.toMeasure hG_vc
          hα0 hα1 hδ0 hδ1 (m := I.card) ((Nat.le_ceil _).trans (Nat.cast_le.mpr hI))
        have hBadI_sub : BadI ⊆ {ys : Fin I.card → Fin N | ¬ IsEpsNet pM.toMeasure G α ys} := by
          intro ys ⟨h, hhC, hcons, herr⟩ hnet
          have hmem : (fun x => decide (h x ≠ cStar x)) ∈ G := ⟨h, hhC, rfl⟩
          have hmeas_ge : ENNReal.ofReal α ≤ pM.toMeasure {x | decide (h x ≠ cStar x) = true} := by
            rw [PMF.toMeasure_apply_fintype]
            have hsum_eq : ∑ x : Fin N,
                {x | decide (h x ≠ cStar x) = true}.indicator (⇑pM) x =
                ENNReal.ofReal (∑ x : Fin N, if h x ≠ cStar x then (pM x).toReal else 0) := by
              rw [ENNReal.ofReal_sum_of_nonneg (fun x _ => by
                split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl])]
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [Set.indicator_apply]
              by_cases hne : h x ≠ cStar x
              · simp [hne, ENNReal.ofReal_toReal (pM.apply_ne_top x)]
              · simp [hne]
            rw [hsum_eq]; exact ENNReal.ofReal_le_ofReal herr.le
          obtain ⟨j, hj⟩ := hnet _ hmem hmeas_ge
          exact (decide_eq_true_eq.mp hj) (hcons j)
        have hBadI_prob : (∑ ys : Fin I.card → Fin N,
            if ys ∈ BadI then ∏ j : Fin I.card, (pM (ys j)).toReal else 0) ≤ δ' := by
          have hpi_eq : (Measure.pi fun _ : Fin I.card => pM.toMeasure) =
              (Cslib.Probability.PMF.pi fun _ : Fin I.card => pM).toMeasure := by
            ext s _
            rw [PMF.toMeasure_apply_fintype]
            have hmeas_pi : ∀ a : Fin I.card → Fin N,
                (Measure.pi fun _ : Fin I.card => pM.toMeasure) {a} =
                  (Cslib.Probability.PMF.pi fun _ : Fin I.card => pM) a := fun a => by
              rw [← Set.univ_pi_singleton, Measure.pi_pi, Cslib.Probability.PMF.pi_apply]
              refine Finset.prod_congr rfl fun j _ =>
                PMF.toMeasure_apply_singleton _ _ (MeasurableSet.of_discrete)
            have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin I.card → Fin N)))
                (fun a => if a ∈ s then ({a} : Set _) else ∅) := fun a _ b _ hab => by
              rw [Function.onFun]; split_ifs <;> simp [hab]
            have hu : s = ⋃ a ∈ (Finset.univ : Finset (Fin I.card → Fin N)),
                if a ∈ s then ({a} : Set _) else ∅ := by ext a; simp
            conv_lhs => rw [hu]
            rw [measure_biUnion_finset hdisj (fun _ _ => MeasurableSet.of_discrete)]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Set.indicator_apply]; split_ifs <;> simp [hmeas_pi]
          have hle1 : (Cslib.Probability.PMF.pi fun _ : Fin I.card => pM).toOuterMeasure BadI ≤
              ENNReal.ofReal δ' := by
            rw [← PMF.toMeasure_apply_eq_toOuterMeasure_apply _ MeasurableSet.of_discrete, ← hpi_eq]
            exact (measure_mono hBadI_sub).trans hnet_meas
          have hle2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle1
          rw [ENNReal.toReal_ofReal hδ0.le] at hle2
          have hsum_pm : ((Cslib.Probability.PMF.pi fun _ : Fin I.card => pM).toOuterMeasure
              BadI).toReal =
              ∑ ys : Fin I.card → Fin N,
                if ys ∈ BadI then ∏ j : Fin I.card, (pM (ys j)).toReal else 0 := by
            rw [PMF.toOuterMeasure_apply_fintype, ENNReal.toReal_sum (fun ys _ => by
              rw [Set.indicator_apply]; split_ifs
              · exact (Cslib.Probability.PMF.pi fun _ : Fin I.card => pM).apply_ne_top ys
              · exact ENNReal.zero_ne_top)]
            refine Finset.sum_congr rfl fun ys _ => ?_
            rw [Set.indicator_apply]; split_ifs
            · simp [Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod]
            · simp
          rwa [← hsum_pm]
        -- Split `Fin m → Fin N` into coordinates in `I` (indexed by `Fin I.card`) and `Iᶜ`.
        let splitEquiv : (Fin m → Fin N) ≃ (Fin I.card → Fin N) × ({i : Fin m // i ∉ I} → Fin N) :=
          { toFun := fun xs => (fun j => xs (e j).1, fun k => xs k.1)
            invFun := fun yz i => if hi : i ∈ I then yz.1 (e.symm ⟨i, hi⟩) else yz.2 ⟨i, hi⟩
            left_inv := fun xs => by funext i; dsimp only; split_ifs with hi <;> simp
            right_inv := fun ⟨y, z⟩ => by ext j <;> [simp [(e j).2]; simp [j.2]] }
        have hprod_split : ∀ xs : Fin m → Fin N,
            (∏ i : Fin m, (p (xs i)).toReal) =
              (∏ j : Fin I.card, (p (xs (e j).1)).toReal) *
                (∏ k : {i : Fin m // i ∉ I}, (p (xs k.1)).toReal) := by
          intro xs
          rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin m => i ∈ I)]
          congr 1
          · rw [Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.prod_coe_sort I]
            exact (e.prod_comp fun k => (p (xs k.1)).toReal).symm
          · have hfc : Finset.univ.filter (fun i : Fin m => i ∉ I) = Iᶜ := by ext i; simp
            rw [hfc, ← Finset.prod_coe_sort Iᶜ]
            exact Finset.prod_equiv (Equiv.subtypeEquivRight fun i => by simp) (by simp) (by simp)
        have hLHS_le : (∑ xs : Fin m → Fin N,
            if (Finset.univ.filter fun i => xs i ∈ M) = I ∧ xs ∈ ManyBad
            then ∏ i : Fin m, (p (xs i)).toReal else 0) ≤
            (pmfWeight p M ^ I.card *
              ∑ ys : Fin I.card → Fin N,
                if ys ∈ BadI then ∏ j : Fin I.card, (pM (ys j)).toReal else 0) *
            (∑ zs : {i : Fin m // i ∉ I} → Fin N,
              if ∀ k, zs k ∉ M then ∏ k, (p (zs k)).toReal else 0) := by
          rw [← splitEquiv.symm.sum_comp, Fintype.sum_prod_type]
          have hpull' : (pmfWeight p M ^ I.card *
              ∑ ys : Fin I.card → Fin N,
                if ys ∈ BadI then ∏ j : Fin I.card, (pM (ys j)).toReal else 0) *
              (∑ zs : {i : Fin m // i ∉ I} → Fin N,
                if ∀ k, zs k ∉ M then ∏ k, (p (zs k)).toReal else 0) =
              ∑ y : Fin I.card → Fin N, ∑ z : {i : Fin m // i ∉ I} → Fin N,
                if y ∈ BadI ∧ ∀ k, z k ∉ M then
                  pmfWeight p M ^ I.card * (∏ j : Fin I.card, (pM (y j)).toReal) *
                    (∏ k, (p (z k)).toReal) else 0 := by
            rw [Finset.mul_sum (s := Finset.univ) (a := pmfWeight p M ^ I.card), Finset.sum_mul]
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun z _ => ?_
            by_cases hy : y ∈ BadI <;> by_cases hz : ∀ k, z k ∉ M <;> simp [hy, hz, mul_assoc]
          rw [hpull']
          refine Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun z _ => ?_
          split_ifs with hcond hcond2
          · rcases hcond with ⟨hfilt, -, h, hhC, hcons, herr⟩
            have hyM : ∀ j : Fin I.card, y j ∈ M := fun j => by
              have hm : (e j).1 ∈ Finset.univ.filter fun i => splitEquiv.symm (y, z) i ∈ M := by
                rw [hfilt]; exact (e j).2
              simpa [splitEquiv, (e j).2] using (Finset.mem_filter.mp hm).2
            rw [hprod_split]
            have h1 : ∀ j : Fin I.card, (p (splitEquiv.symm (y, z) (e j).1)).toReal =
                pmfWeight p M * (pM (y j)).toReal := fun j => by
              simp only [splitEquiv, Equiv.coe_fn_symm_mk, dite_eq_left (e j).2,
                Subtype.coe_eta, Equiv.symm_apply_apply, pM, condPMF_apply, ite_eq_left (hyM j)]
              exact (mul_div_cancel₀ _ hM.ne').symm
            have h2 : ∀ k : {i : Fin m // i ∉ I},
                (p (splitEquiv.symm (y, z) k.1)).toReal = (p (z k)).toReal := fun k => by
              simp [splitEquiv, k.2]
            simp_rw [h1, h2, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
              Fintype.card_fin]
            exact le_rfl
          · exfalso
            rcases hcond with ⟨hfilt, -, h, hhC, hcons, herr⟩
            apply hcond2
            refine ⟨⟨h, hhC, fun j => by simpa [splitEquiv, (e j).2] using hcons (e j).1, ?_⟩,
              fun k hkM => ?_⟩
            · have hsum_pM : (∑ x : Fin N, if h x ≠ cStar x then (pM x).toReal else 0) =
                  (∑ x ∈ M, if h x ≠ cStar x then (p x).toReal else 0) / pmfWeight p M := by
                rw [Finset.sum_div]
                have hterm : ∀ x : Fin N,
                    (if h x ≠ cStar x then (pM x).toReal else 0) =
                      if x ∈ M then (if h x ≠ cStar x then (p x).toReal / pmfWeight p M else 0)
                      else 0 := fun x => by simp only [pM, condPMF_apply]; split_ifs <;> rfl
                rw [Finset.sum_congr rfl fun x _ => hterm x, ← Finset.sum_filter (p := (· ∈ M))]
                have hfiltM : Finset.univ.filter (· ∈ M) = M := by ext x; simp
                rw [hfiltM]
                refine Finset.sum_congr rfl fun x _ => by split_ifs <;> simp
              rw [hsum_pM, lt_div_iff₀ hM]; exact herr
            · have hm : k.1 ∈ Finset.univ.filter fun i => splitEquiv.symm (y, z) i ∈ M :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [splitEquiv, k.2] using hkM⟩
              rw [hfilt] at hm; exact k.2 hm
          · positivity
          · exact le_rfl
        have hRHS_eq : (∑ xs : Fin m → Fin N,
            if (Finset.univ.filter fun i => xs i ∈ M) = I
            then ∏ i : Fin m, (p (xs i)).toReal else 0) =
            pmfWeight p M ^ I.card *
              (∑ zs : {i : Fin m // i ∉ I} → Fin N,
                if ∀ k, zs k ∉ M then ∏ k, (p (zs k)).toReal else 0) := by
          rw [← splitEquiv.symm.sum_comp, Fintype.sum_prod_type]
          have hMpow : pmfWeight p M ^ I.card =
              ∑ y : Fin I.card → Fin N,
                if ∀ j, y j ∈ M then ∏ j : Fin I.card, (p (y j)).toReal else 0 := by
            have h1 := (Fintype.prod_sum (fun (_ : Fin I.card) (x : Fin N) =>
              if x ∈ M then (p x).toReal else 0)).symm
            have h2 : (∏ _ : Fin I.card, ∑ x : Fin N, if x ∈ M then (p x).toReal else 0) =
                pmfWeight p M ^ I.card := by
              have hinner : ∑ x : Fin N, (if x ∈ M then (p x).toReal else 0) = pmfWeight p M := by
                rw [← Finset.sum_filter]; congr 1; ext x; simp
              simp [hinner]
            rw [← h2, ← h1]
            refine Finset.sum_congr rfl fun y _ => ?_
            by_cases hall : ∀ j, y j ∈ M
            · rw [ite_eq_left hall]; exact Finset.prod_congr rfl fun j _ => ite_eq_left (hall j)
            · rw [ite_eq_right hall]; push Not at hall; obtain ⟨j₀, hj₀⟩ := hall
              exact Finset.prod_eq_zero (Finset.mem_univ j₀) (ite_eq_right hj₀)
          rw [hMpow, Finset.sum_mul]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun z _ => ?_
          have hiff : (Finset.univ.filter fun i => splitEquiv.symm (y, z) i ∈ M) = I ↔
              (∀ j, y j ∈ M) ∧ (∀ k, z k ∉ M) := by
            constructor
            · intro h
              refine ⟨fun j => ?_, fun k hk => ?_⟩
              · have hm := (Finset.mem_filter.mp ((Finset.ext_iff.mp h (e j).1).mpr (e j).2)).2
                simpa [splitEquiv, (e j).2] using hm
              · have hm : k.1 ∈ Finset.univ.filter fun i => splitEquiv.symm (y, z) i ∈ M :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [splitEquiv, k.2] using hk⟩
                rw [h] at hm; exact k.2 hm
            · rintro ⟨hy, hz⟩
              ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, splitEquiv,
                Equiv.coe_fn_symm_mk]
              by_cases hi : i ∈ I <;> simp [hi, hy, hz]
          by_cases hy : ∀ j, y j ∈ M <;> by_cases hz : ∀ k, z k ∉ M
          · rw [ite_eq_left (hiff.mpr ⟨hy, hz⟩), ite_eq_left hy, ite_eq_left hz, hprod_split]
            congr 1
            · exact Finset.prod_congr rfl fun j _ => by simp [splitEquiv, (e j).2]
            · exact Finset.prod_congr rfl fun k _ => by simp [splitEquiv, k.2]
          · rw [ite_eq_right (fun h => hz (hiff.mp h).2), ite_eq_right hz, mul_zero]
          · rw [ite_eq_right (fun h => hy (hiff.mp h).1), ite_eq_right hy, zero_mul]
          · rw [ite_eq_right (fun h => hy (hiff.mp h).1), ite_eq_right hy, zero_mul]
        rw [hRHS_eq]
        have hz_nn : 0 ≤ ∑ zs : {i : Fin m // i ∉ I} → Fin N,
            if ∀ k, zs k ∉ M then ∏ k, (p (zs k)).toReal else 0 :=
          Finset.sum_nonneg fun _ _ => by
            split_ifs <;> [exact Finset.prod_nonneg fun _ _ => ENNReal.toReal_nonneg; exact le_rfl]
        calc
          _ ≤ (pmfWeight p M ^ I.card *
                ∑ ys : Fin I.card → Fin N,
                  if ys ∈ BadI then ∏ j : Fin I.card, (pM (ys j)).toReal else 0) *
              (∑ zs : {i : Fin m // i ∉ I} → Fin N,
                if ∀ k, zs k ∉ M then ∏ k, (p (zs k)).toReal else 0) := hLHS_le
          _ ≤ (pmfWeight p M ^ I.card * δ') *
              (∑ zs : {i : Fin m // i ∉ I} → Fin N,
                if ∀ k, zs k ∉ M then ∏ k, (p (zs k)).toReal else 0) := by
            gcongr
          _ = δ' * (pmfWeight p M ^ I.card *
              ∑ zs : {i : Fin m // i ∉ I} → Fin N,
                if ∀ k, zs k ∉ M then ∏ k, (p (zs k)).toReal else 0) := by ring
      · have hzero : (∑ xs : Fin m → Fin N,
            if (Finset.univ.filter fun i => xs i ∈ M) = I ∧ xs ∈ ManyBad
            then ∏ i : Fin m, (p (xs i)).toReal else 0) = 0 := by
          refine Finset.sum_eq_zero fun xs _ => ?_
          have hnot : ¬ ((Finset.univ.filter fun i => xs i ∈ M) = I ∧ xs ∈ ManyBad) := by
            rintro ⟨rfl, hcard, -⟩; exact hI hcard
          exact ite_eq_right hnot
        rw [hzero]
        exact mul_nonneg hδ0.le (Finset.sum_nonneg fun _ _ => by
          split_ifs <;> [exact Finset.prod_nonneg fun _ _ => ENNReal.toReal_nonneg; exact le_rfl])
    have hsum_all := Finset.sum_le_sum fun I (_ : I ∈ Finset.univ) => hfiber I
    rw [← Finset.mul_sum] at hsum_all
    have htot : (∑ I : Finset (Fin m), ∑ xs : Fin m → Fin N,
        if (Finset.univ.filter fun i => xs i ∈ M) = I
        then ∏ i : Fin m, (p (xs i)).toReal else 0) = 1 := by
      rw [Finset.sum_comm]
      have h1 : ∀ xs : Fin m → Fin N,
          (∑ I : Finset (Fin m),
            if (Finset.univ.filter fun i => xs i ∈ M) = I
            then ∏ i : Fin m, (p (xs i)).toReal else 0) =
          ∏ i : Fin m, (p (xs i)).toReal := fun xs => by
        rw [Finset.sum_eq_single (Finset.univ.filter fun i => xs i ∈ M)]
        · simp
        · intro I _ hne; exact ite_eq_right hne.symm
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [h1]
      have h2 := (Fintype.prod_sum (fun (_ : Fin m) (x : Fin N) => (p x).toReal)).symm
      rw [h2]
      simp [Cslib.Probability.PMF.sum_toReal]
    rw [htot, mul_one] at hsum_all
    exact hsum_all
  linarith

/-- Universal constant `C₁ = 10^7` for the conditional `ε`-net threshold in Hanneke's proof. -/
private abbrev hannekeC1 : ℝ := 10000000

/-- Universal constant `C = 10^9` in Hanneke's optimal realizable PAC upper bound. -/
abbrev hannekeC : ℝ := 1000000000

theorem hannekeC_pos : 0 < hannekeC := by norm_num

theorem hannekeC_ge_four : (4 : ℝ) ≤ hannekeC := by norm_num

private theorem log_lt_nat_of_lt_pow {x : ℝ} {n : ℕ} (hx : 0 < x) (hpow : x < (2.7 : ℝ) ^ n) :
    Real.log x < (n : ℝ) := by
  have h2 : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  refine (Real.log_lt_iff_lt_exp hx).mpr (hpow.trans_le ?_)
  calc
    (2.7 : ℝ) ^ n ≤ (Real.exp 1) ^ n := pow_le_pow_left₀ (by norm_num) h2.le n
    _ = Real.exp (n : ℝ) := by rw [← Real.exp_nat_mul]; simp

private theorem log_48000_lt : Real.log 48000 < 11 :=
  log_lt_nat_of_lt_pow (by norm_num) (by norm_num : (48000 : ℝ) < (2.7 : ℝ) ^ 11)

private theorem log_36_lt : Real.log 36 < 4 :=
  log_lt_nat_of_lt_pow (by norm_num) (by norm_num : (36 : ℝ) < (2.7 : ℝ) ^ 4)

private theorem log_9_lt : Real.log 9 < 3 :=
  log_lt_nat_of_lt_pow (by norm_num) (by norm_num : (9 : ℝ) < (2.7 : ℝ) ^ 3)

private theorem sum_prod4_inner_bound {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [Fintype δ] {wα : α → ℝ} {wβ : β → ℝ} {wγ : γ → ℝ} {wδ : δ → ℝ}
    (hβ : ∀ b, 0 ≤ wβ b) (hγ : ∀ c, 0 ≤ wγ c) (hδ : ∀ d, 0 ≤ wδ d)
    (hsβ : ∑ b, wβ b = 1) (hsγ : ∑ c, wγ c = 1) (hsδ : ∑ d, wδ d = 1)
    (g : α → β → γ → δ → ℝ) {B : ℝ}
    (hg : ∀ b c d, ∑ a, g a b c d * wα a ≤ B) :
    ∑ a, ∑ b, ∑ c, ∑ d, g a b c d * (wα a * wβ b * wγ c * wδ d) ≤ B := by
  calc
    _ = ∑ b, ∑ c, ∑ d, (∑ a, g a b c d * wα a) * wβ b * wγ c * wδ d := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => ?_
      simp only [Finset.sum_mul]
      exact Finset.sum_congr rfl fun a _ => by ring
    _ ≤ ∑ b, ∑ c, ∑ d, B * wβ b * wγ c * wδ d :=
      Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun d _ =>
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hg b c d) (hβ b)) (hγ c)) (hδ d)
    _ = B := by
      simp_rw [← Finset.mul_sum, hsδ, mul_one, ← Finset.mul_sum, hsγ, mul_one,
        ← Finset.mul_sum, hsβ, mul_one]

/-- Inductive core of Hanneke (2016): for every fixed realizable list `T`, every `m ≥ 1`, and
every `δ ∈ (0, 1)`, the `1/2`-error region of `hannekeSubsamples C S T` has `p`-weight at most
`hannekeC * (d + ln(1 / δ)) / m` with probability at least `1 - δ` over `S ~ p^m`. -/
private theorem hanneke_inductive_bound {N d : ℕ} (hd : 1 ≤ d)
    {C : ConceptClass (Fin N) Bool}
    (hC : ∀ W : Finset (Fin N), SetShatters C ↑W → W.card ≤ d)
    (p : PMF (Fin N)) {cStar : Fin N → Bool} (hcStar : cStar ∈ C) :
    ∀ (m : ℕ) (_hm : 1 ≤ m) (T : List (Fin N × Bool)) (_hT : ∀ q ∈ T, cStar q.1 = q.2)
      (δ : ℝ) (_hδ0 : 0 < δ) (_hδ1 : δ < 1),
      ((Cslib.Probability.PMF.pi (fun _ : Fin m => p)).toOuterMeasure
        {xs : Fin m → Fin N |
          hannekeC * ((d : ℝ) + Real.log (1 / δ)) / (m : ℝ) <
            pmfWeight p (badRegion (hannekeSubsamples C
              (List.ofFn fun i : Fin m => (xs i, cStar (xs i))) T) cStar)}).toReal ≤ δ := by
  classical
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm T hT δ hδ0 hδ1
    have hlog_nn : 0 ≤ Real.log (1 / δ) := Real.log_nonneg (by rw [one_le_div hδ0]; exact hδ1.le)
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    -- Base case: `m < 20`, where the error bound exceeds `1`.
    by_cases hm20 : m < 20
    · have hgt1 : (1 : ℝ) ≤ hannekeC * ((d : ℝ) + Real.log (1 / δ)) / (m : ℝ) := by
        have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
        have hmle : (m : ℝ) ≤ 20 := by exact_mod_cast hm20.le
        rw [one_le_div hmpos]
        unfold hannekeC
        nlinarith
      have hemp : {xs : Fin m → Fin N |
          hannekeC * ((d : ℝ) + Real.log (1 / δ)) / (m : ℝ) <
            pmfWeight p (badRegion (hannekeSubsamples C
              (List.ofFn fun i : Fin m => (xs i, cStar (xs i))) T) cStar)} = ∅ := by
        ext xs
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
        exact (pmfWeight_le_one p _).trans hgt1
      rw [hemp, measure_empty, ENNReal.toReal_zero]
      exact hδ0.le
    -- Inductive step: `20 ≤ m`.
    have hm_ge : 20 ≤ m := not_lt.mp hm20
    set q : ℕ := m / 4
    set r : ℕ := m - 3 * q
    have hq_pos : 1 ≤ q := by omega
    have hr_pos : 1 ≤ r := by omega
    have hr_lt : r < m := by omega
    have h5q : (m : ℝ) ≤ 5 * (q : ℝ) := by
      have : m ≤ 5 * q := by omega
      exact_mod_cast this
    have h5r : (m : ℝ) ≤ 5 * (r : ℝ) := by
      have : m ≤ 5 * r := by omega
      exact_mod_cast this
    have hlen_eq : r + q + q + q = m := by omega
    -- Helper equations for evaluating `split4.symm` on each of the 4 index blocks.
    let split4Inv :
        (Fin r → Fin N) × (Fin q → Fin N) × (Fin q → Fin N) × (Fin q → Fin N) → Fin m → Fin N :=
      fun ⟨x0, x1, x2, x3⟩ i =>
        if h0 : i.1 < r then x0 ⟨i.1, h0⟩
        else if h1 : i.1 < r + q then x1 ⟨i.1 - r, by omega⟩
        else if h2 : i.1 < r + 2 * q then x2 ⟨i.1 - (r + q), by omega⟩
        else x3 ⟨i.1 - (r + 2 * q), by omega⟩
    have hsp0 : ∀ x0 x1 x2 x3 (i : Fin r) (hi : i.1 < m),
        split4Inv (x0, x1, x2, x3) ⟨i.1, hi⟩ = x0 i := fun _ _ _ _ i _ => by simp [split4Inv, i.2]
    have hsp1 : ∀ x0 x1 x2 x3 (i : Fin q) (hi : r + i.1 < m),
        split4Inv (x0, x1, x2, x3) ⟨r + i.1, hi⟩ = x1 i := fun _ _ _ _ i _ => by
      have h0 : ¬ r + i.1 < r := by omega
      have h1 : r + i.1 < r + q := by omega
      simp only [split4Inv, dite_eq_right h0, dite_eq_left h1]; congr 1; ext; dsimp; omega
    have hsp2 : ∀ x0 x1 x2 x3 (i : Fin q) (hi : r + q + i.1 < m),
        split4Inv (x0, x1, x2, x3) ⟨r + q + i.1, hi⟩ = x2 i := fun _ _ _ _ i _ => by
      have h0 : ¬ r + q + i.1 < r := by omega
      have h1 : ¬ r + q + i.1 < r + q := by omega
      have h2 : r + q + i.1 < r + 2 * q := by omega
      simp only [split4Inv, dite_eq_right h0, dite_eq_right h1, dite_eq_left h2]
      congr 1; ext; dsimp; omega
    have hsp3 : ∀ x0 x1 x2 x3 (i : Fin q) (hi : r + 2 * q + i.1 < m),
        split4Inv (x0, x1, x2, x3) ⟨r + 2 * q + i.1, hi⟩ = x3 i := fun _ _ _ _ i _ => by
      have h0 : ¬ r + 2 * q + i.1 < r := by omega
      have h1 : ¬ r + 2 * q + i.1 < r + q := by omega
      have h2 : ¬ r + 2 * q + i.1 < r + 2 * q := by omega
      simp only [split4Inv, dite_eq_right h0, dite_eq_right h1, dite_eq_right h2]
      congr 1; ext; dsimp; omega
    let split4 : (Fin m → Fin N) ≃
        (Fin r → Fin N) × (Fin q → Fin N) × (Fin q → Fin N) × (Fin q → Fin N) :=
      { toFun := fun xs =>
          (fun i => xs ⟨i.1, by omega⟩, fun i => xs ⟨r + i.1, by omega⟩,
           fun i => xs ⟨r + q + i.1, by omega⟩, fun i => xs ⟨r + 2 * q + i.1, by omega⟩)
        invFun := split4Inv
        left_inv := fun xs => by
          funext i
          by_cases h0 : i.1 < r
          · simp [split4Inv, h0]
          · by_cases h1 : i.1 < r + q
            · simp only [split4Inv, dite_eq_right h0, dite_eq_left h1]; congr 1; ext; dsimp; omega
            · by_cases h2 : i.1 < r + 2 * q
              · simp only [split4Inv, dite_eq_right h0, dite_eq_right h1, dite_eq_left h2]
                congr 1; ext; dsimp; omega
              · simp only [split4Inv, dite_eq_right h0, dite_eq_right h1, dite_eq_right h2]
                congr 1; ext; dsimp; omega
        right_inv := fun ⟨x0, x1, x2, x3⟩ =>
          Prod.ext (funext fun i => hsp0 x0 x1 x2 x3 i _)
            (Prod.ext (funext fun i => hsp1 x0 x1 x2 x3 i _)
              (Prod.ext (funext fun i => hsp2 x0 x1 x2 x3 i _)
                (funext fun i => hsp3 x0 x1 x2 x3 i _))) }
    let mkL : ∀ {k : ℕ}, (Fin k → Fin N) → List (Fin N × Bool) :=
      fun xs => List.ofFn fun i => (xs i, cStar (xs i))
    have hsplit_list : ∀ x0 x1 x2 x3,
        hannekeSubsamples C (mkL (split4.symm (x0, x1, x2, x3))) T =
          hannekeSubsamples C (mkL x0) (mkL x2 ++ mkL x3 ++ T) ++
          hannekeSubsamples C (mkL x0) (mkL x1 ++ mkL x3 ++ T) ++
          hannekeSubsamples C (mkL x0) (mkL x1 ++ mkL x2 ++ T) := by
      intro x0 x1 x2 x3
      set S := mkL (split4.symm (x0, x1, x2, x3))
      have hSlen : S.length = m := by simp [S, mkL]
      have hnot4 : ¬ S.length < 4 := by omega
      rw [hannekeSubsamples, ite_eq_right hnot4]; dsimp only
      have htake0 : S.take (S.length - 3 * (S.length / 4)) = mkL x0 := by
        apply List.ext_getElem
        · simp [S, mkL, hSlen, q, r]
        · intro i _ hi2
          have hi : i < r := by simpa [mkL] using hi2
          simpa [S, mkL, split4] using congrArg (fun a => (a, cStar a)) (hsp0 x0 x1 x2 x3 ⟨i, hi⟩ _)
      have htake1 : (S.drop (S.length - 3 * (S.length / 4))).take (S.length / 4) = mkL x1 := by
        apply List.ext_getElem
        · simp [S, mkL, hSlen, q, r]; omega
        · intro i _ hi2
          have hi : i < q := by simpa [mkL] using hi2
          simpa [S, mkL, hSlen, q, r, split4] using
            congrArg (fun a => (a, cStar a)) (hsp1 x0 x1 x2 x3 ⟨i, hi⟩ _)
      have htake2 : (S.drop (S.length - 3 * (S.length / 4) + S.length / 4)).take (S.length / 4) =
          mkL x2 := by
        apply List.ext_getElem
        · simp [S, mkL, hSlen, q, r]; omega
        · intro i _ hi2
          have hi : i < q := by simpa [mkL] using hi2
          simpa [S, mkL, hSlen, q, r, split4] using
            congrArg (fun a => (a, cStar a)) (hsp2 x0 x1 x2 x3 ⟨i, hi⟩ _)
      have hdrop3 : S.drop (S.length - 3 * (S.length / 4) + 2 * (S.length / 4)) = mkL x3 := by
        apply List.ext_getElem
        · simp [S, mkL, hSlen, q, r]; omega
        · intro i _ hi2
          have hi : i < q := by simpa [mkL] using hi2
          simpa [S, mkL, hSlen, q, r, split4] using
            congrArg (fun a => (a, cStar a)) (hsp3 x0 x1 x2 x3 ⟨i, hi⟩ _)
      rw [htake0, htake1, htake2, hdrop3]
    have hprod4 : ∀ x0 x1 x2 x3,
        (∏ i : Fin m, (p (split4.symm (x0, x1, x2, x3) i)).toReal) =
          (∏ i : Fin r, (p (x0 i)).toReal) * (∏ i : Fin q, (p (x1 i)).toReal) *
          (∏ i : Fin q, (p (x2 i)).toReal) * (∏ i : Fin q, (p (x3 i)).toReal) := by
      intro x0 x1 x2 x3
      let f : Fin m → ℝ := fun i => (p (split4.symm (x0, x1, x2, x3) i)).toReal
      have hsum_cast : ∀ a b c (h : a + b = c) (g : Fin c → ℝ),
          (∏ i : Fin c, g i) =
            (∏ i : Fin a, g ⟨i.1, by omega⟩) * (∏ i : Fin b, g ⟨a + i.1, by omega⟩) := by
        intro a b c hab g; subst hab; exact Fin.prod_univ_add g
      have h1 := hsum_cast (r + 2 * q) q m (by omega) f
      have h2 := hsum_cast (r + q) q (r + 2 * q) (by omega) (fun i => f ⟨i.1, by omega⟩)
      have h3 := hsum_cast r q (r + q) rfl (fun i => f ⟨i.1, by omega⟩)
      rw [h1, h2, h3]
      congr 1
      · congr 1
        · congr 1
          · exact Finset.prod_congr rfl fun i _ =>
              congrArg (fun a => (p a).toReal) (hsp0 x0 x1 x2 x3 i _)
          · exact Finset.prod_congr rfl fun i _ =>
              congrArg (fun a => (p a).toReal) (hsp1 x0 x1 x2 x3 i _)
        · exact Finset.prod_congr rfl fun i _ =>
            congrArg (fun a => (p a).toReal) (hsp2 x0 x1 x2 x3 i _)
      · exact Finset.prod_congr rfl fun i _ =>
          congrArg (fun a => (p a).toReal) (hsp3 x0 x1 x2 x3 i _)
    set δ' : ℝ := δ / 9
    have hδ'0 : 0 < δ' := by positivity
    have hδ'1 : δ' < 1 := by dsimp only [δ']; linarith
    -- Define the 3 branch ensembles and their `1/2`-error regions.
    let H1 := fun (x0 : Fin r → Fin N) (x2 x3 : Fin q → Fin N) =>
      hannekeSubsamples C (mkL x0) (mkL x2 ++ mkL x3 ++ T)
    let H2 := fun (x0 : Fin r → Fin N) (x1 x3 : Fin q → Fin N) =>
      hannekeSubsamples C (mkL x0) (mkL x1 ++ mkL x3 ++ T)
    let H3 := fun (x0 : Fin r → Fin N) (x1 x2 : Fin q → Fin N) =>
      hannekeSubsamples C (mkL x0) (mkL x1 ++ mkL x2 ++ T)
    let M1 := fun (x0 : Fin r → Fin N) (x2 x3 : Fin q → Fin N) => badRegion (H1 x0 x2 x3) cStar
    let M2 := fun (x0 : Fin r → Fin N) (x1 x3 : Fin q → Fin N) => badRegion (H2 x0 x1 x3) cStar
    let M3 := fun (x0 : Fin r → Fin N) (x1 x2 : Fin q → Fin N) => badRegion (H3 x0 x1 x2) cStar
    let B_ih : ℝ := hannekeC * ((d : ℝ) + Real.log (1 / δ')) / (r : ℝ)
    let B_thr : ℝ := hannekeC1 * ((d : ℝ) + Real.log (1 / δ)) / (m : ℝ)
    let B_goal : ℝ := hannekeC * ((d : ℝ) + Real.log (1 / δ)) / (m : ℝ)
    let α : ℝ := 1 / 1000
    -- Define the 6 bad events on `x = (x0, x1, x2, x3)`.
    let E1 := fun (x0 : Fin r → Fin N) (x2 x3 : Fin q → Fin N) => B_ih < pmfWeight p (M1 x0 x2 x3)
    let E2 := fun (x0 : Fin r → Fin N) (x1 x3 : Fin q → Fin N) => B_ih < pmfWeight p (M2 x0 x1 x3)
    let E3 := fun (x0 : Fin r → Fin N) (x1 x2 : Fin q → Fin N) => B_ih < pmfWeight p (M3 x0 x1 x2)
    let NetBad := fun (M : Finset (Fin N)) (xs : Fin q → Fin N) =>
      B_thr < pmfWeight p M ∧
        ∃ h ∈ C, (∀ i : Fin q, h (xs i) = cStar (xs i)) ∧
          α * pmfWeight p M < ∑ x ∈ M, if h x ≠ cStar x then (p x).toReal else 0
    -- Deterministic implication: outside all 6 bad events, `pmfWeight p (badRegion H c*) ≤ B_goal`.
    have hdet : ∀ x0 x1 x2 x3,
        ¬ E1 x0 x2 x3 → ¬ E2 x0 x1 x3 → ¬ E3 x0 x1 x2 →
        ¬ NetBad (M1 x0 x2 x3) x1 → ¬ NetBad (M2 x0 x1 x3) x2 → ¬ NetBad (M3 x0 x1 x2) x3 →
        pmfWeight p (badRegion (hannekeSubsamples C
          (mkL (split4.symm (x0, x1, x2, x3))) T) cStar) ≤ B_goal := by
      intro x0 x1 x2 x3 hE1 hE2 hE3 hN1 hN2 hN3
      rw [hsplit_list]
      have hlen12 : (H1 x0 x2 x3).length = (H2 x0 x1 x3).length :=
        hannekeSubsamples_length_eq C _ _ _
      have hlen13 : (H1 x0 x2 x3).length = (H3 x0 x1 x2).length :=
        hannekeSubsamples_length_eq C _ _ _
      have hlen_pos : (0 : ℝ) < ((H1 x0 x2 x3).length : ℝ) :=
        Nat.cast_pos.mpr (hannekeSubsamples_length_pos C _ _)
      -- Show `errFrac (H1 ++ H2 ++ H3) = (errFrac H1 + errFrac H2 + errFrac H3) / 3`.
      have herr_avg : ∀ x : Fin N,
          errFrac (H1 x0 x2 x3 ++ H2 x0 x1 x3 ++ H3 x0 x1 x2) cStar x =
            (errFrac (H1 x0 x2 x3) cStar x + errFrac (H2 x0 x1 x3) cStar x +
              errFrac (H3 x0 x1 x2) cStar x) / 3 := fun x => by
        unfold errFrac
        simp only [List.countP_append, List.length_append, ← hlen12, ← hlen13, Nat.cast_add]
        field_simp
        ring
      -- Bound `B_ih ≤ 20 * B_goal`.
      have hBih_le : B_ih ≤ 20 * B_goal := by
        have hlog9 : Real.log (1 / δ') = Real.log (1 / δ) + Real.log 9 := by
          rw [show 1 / δ' = (1 / δ) * 9 by simp [δ']; field_simp,
            Real.log_mul (by positivity) (by norm_num)]
        have hrpos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr_pos
        have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
        dsimp only [B_ih, B_goal]
        rw [hlog9, div_le_iff₀ hrpos]
        have h1 : (d : ℝ) + (Real.log (1 / δ) + Real.log 9) ≤
            4 * ((d : ℝ) + Real.log (1 / δ)) := by
          linarith [log_9_lt]
        have h2 : hannekeC * ((d : ℝ) + (Real.log (1 / δ) + Real.log 9)) ≤
            4 * hannekeC * ((d : ℝ) + Real.log (1 / δ)) := by
          have : 0 ≤ hannekeC := by unfold hannekeC; norm_num
          nlinarith
        have h3 : (m : ℝ) * (4 * hannekeC * ((d : ℝ) + Real.log (1 / δ))) ≤
            20 * hannekeC * ((d : ℝ) + Real.log (1 / δ)) * (r : ℝ) := by
          have : 0 ≤ hannekeC * ((d : ℝ) + Real.log (1 / δ)) := by unfold hannekeC; positivity
          nlinarith [h5r]
        have h4 : 20 * (hannekeC * ((d : ℝ) + Real.log (1 / δ)) / (m : ℝ)) * (r : ℝ) =
            (20 * hannekeC * ((d : ℝ) + Real.log (1 / δ)) * (r : ℝ)) / (m : ℝ) := by ring
        rw [h4, le_div_iff₀ hmpos]
        nlinarith
      -- Bound `∑_{x ∈ M} p(x) * errFrac H c* x` when every `h ∈ H` is consistent with `xs`.
      have hbranch_err : ∀ (M : Finset (Fin N)) (xs : Fin q → Fin N) (H : List (Fin N → Bool)),
          0 < H.length → pmfWeight p M ≤ B_ih → ¬ NetBad M xs →
          (∀ h ∈ H, h ∈ C ∧ ∀ i : Fin q, h (xs i) = cStar (xs i)) →
          ∑ x ∈ M, (p x).toReal * errFrac H cStar x ≤ (20 / 1000 : ℝ) * B_goal := by
        intro M xs H hHpos hMle hNet hHcons
        by_cases hMthr : B_thr < pmfWeight p M
        · -- Every `h ∈ H` has conditional error `≤ α * pmfWeight p M`.
          have hper : ∀ h ∈ H,
              ∑ x ∈ M, (if h x ≠ cStar x then (p x).toReal else 0) ≤ α * pmfWeight p M := by
            intro h hh
            by_contra hgt
            push Not at hgt
            exact hNet ⟨hMthr, h, (hHcons h hh).1, (hHcons h hh).2, hgt⟩
          -- Average over `h ∈ H`.
          have hswap : (H.length : ℝ) * ∑ x ∈ M, (p x).toReal * errFrac H cStar x =
              (H.map fun h => ∑ x ∈ M, if h x ≠ cStar x then (p x).toReal else 0).sum := by
            have hHposR : (0 : ℝ) < (H.length : ℝ) := Nat.cast_pos.mpr hHpos
            rw [Finset.mul_sum]
            have hterm : ∀ x ∈ M, (H.length : ℝ) * ((p x).toReal * errFrac H cStar x) =
                (H.map fun h => if h x ≠ cStar x then (p x).toReal else 0).sum := by
              intro x _
              unfold errFrac
              have hcancel : (H.length : ℝ) * ((p x).toReal *
                  ((H.countP fun h => h x != cStar x : ℝ) / (H.length : ℝ))) =
                  (p x).toReal * (H.countP fun h => h x != cStar x : ℝ) := by
                field_simp
              rw [hcancel]
              clear hcancel hper hHcons hHpos hHposR
              induction H with
              | nil => simp
              | cons a l ihl =>
                simp only [List.countP_cons, List.map_cons, List.sum_cons, Nat.cast_add]
                by_cases hne : a x ≠ cStar x
                · have hb : (a x != cStar x) = true := by simp [hne]
                  simp only [hb, ite_true, ite_eq_left hne, Nat.cast_one, mul_add, mul_one, ihl]
                  ring
                · have heq : a x = cStar x := not_ne_iff.mp hne
                  simp [heq, ihl]
            rw [Finset.sum_congr rfl hterm]
            clear hterm hper hHcons hHpos hHposR
            induction H with
            | nil => simp
            | cons a l ihl =>
              simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ihl]
          have hsum_le : (H.map fun h => ∑ x ∈ M, if h x ≠ cStar x then (p x).toReal else 0).sum ≤
              (H.length : ℝ) * (α * pmfWeight p M) := by
            clear hswap hHpos hHcons
            induction H with
            | nil => simp
            | cons a l ihl =>
              simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
              have ha := hper a (List.mem_cons_self ..)
              have hl := ihl (fun h hh => hper h (List.mem_cons_of_mem a hh))
              linarith
          have hHposR : (0 : ℝ) < (H.length : ℝ) := Nat.cast_pos.mpr hHpos
          have hdiv : ∑ x ∈ M, (p x).toReal * errFrac H cStar x ≤ α * pmfWeight p M := by
            rw [← mul_le_mul_iff_right₀ hHposR, hswap]
            exact hsum_le
          have hαnn : 0 ≤ α := by positivity
          calc
            ∑ x ∈ M, (p x).toReal * errFrac H cStar x ≤ α * pmfWeight p M := hdiv
            _ ≤ α * B_ih := mul_le_mul_of_nonneg_left hMle hαnn
            _ ≤ α * (20 * B_goal) := mul_le_mul_of_nonneg_left hBih_le hαnn
            _ = (20 / 1000 : ℝ) * B_goal := by ring
        · push Not at hMthr
          calc
            ∑ x ∈ M, (p x).toReal * errFrac H cStar x ≤ ∑ x ∈ M, (p x).toReal * 1 :=
              Finset.sum_le_sum fun x _ =>
                mul_le_mul_of_nonneg_left (errFrac_le_one H cStar x) ENNReal.toReal_nonneg
            _ = pmfWeight p M := by simp [pmfWeight]
            _ ≤ B_thr := hMthr
            _ = (10 / 1000 : ℝ) * B_goal := by
              dsimp only [B_thr, B_goal, hannekeC1, hannekeC]; ring
            _ ≤ (20 / 1000 : ℝ) * B_goal := by
              have hBnn : 0 ≤ B_goal := by dsimp only [B_goal, hannekeC]; positivity
              linarith
      -- Consistency of `H2, H3` with `x1`, `H1, H3` with `x2`, `H1, H2` with `x3`.
      have hmkL : ∀ {k : ℕ} (xs : Fin k → Fin N) (p0 : Fin N × Bool),
          p0 ∈ mkL xs → cStar p0.1 = p0.2 := by
        intro k xs p0 hp0
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp0
        rfl
      have hcons_H : ∀ (xa xb : Fin q → Fin N) (h : Fin N → Bool),
          h ∈ hannekeSubsamples C (mkL x0) (mkL xa ++ mkL xb ++ T) →
          h ∈ C ∧ (∀ i : Fin q, h (xa i) = cStar (xa i)) ∧
            (∀ i : Fin q, h (xb i) = cStar (xb i)) := by
        intro xa xb h hh
        have hT' : ∀ q0 ∈ mkL xa ++ mkL xb ++ T, cStar q0.1 = q0.2 := fun q0 hq0 => by
          rcases List.mem_append.mp hq0 with h12 | h3
          · rcases List.mem_append.mp h12 with h1 | h2
            · exact hmkL xa q0 h1
            · exact hmkL xb q0 h2
          · exact hT q0 h3
        obtain ⟨hC', hcons'⟩ := hannekeSubsamples_mem_consistent C _ _ hcStar (hmkL x0) hT' h hh
        refine ⟨hC', fun i => ?_, fun i => ?_⟩
        · exact hcons' (xa i, cStar (xa i))
            (List.mem_append_left _ (List.mem_append_left _ (List.mem_ofFn.mpr ⟨i, rfl⟩)))
        · exact hcons' (xb i, cStar (xb i))
            (List.mem_append_left _ (List.mem_append_right _ (List.mem_ofFn.mpr ⟨i, rfl⟩)))
      have hb12 := hbranch_err (M1 x0 x2 x3) x1 (H2 x0 x1 x3) (hannekeSubsamples_length_pos ..)
        (not_lt.mp hE1) hN1 (fun h hh => let ⟨hc, ha, _⟩ := hcons_H x1 x3 h hh; ⟨hc, ha⟩)
      have hb13 := hbranch_err (M1 x0 x2 x3) x1 (H3 x0 x1 x2) (hannekeSubsamples_length_pos ..)
        (not_lt.mp hE1) hN1 (fun h hh => let ⟨hc, ha, _⟩ := hcons_H x1 x2 h hh; ⟨hc, ha⟩)
      have hb21 := hbranch_err (M2 x0 x1 x3) x2 (H1 x0 x2 x3) (hannekeSubsamples_length_pos ..)
        (not_lt.mp hE2) hN2 (fun h hh => let ⟨hc, ha, _⟩ := hcons_H x2 x3 h hh; ⟨hc, ha⟩)
      have hb23 := hbranch_err (M2 x0 x1 x3) x2 (H3 x0 x1 x2) (hannekeSubsamples_length_pos ..)
        (not_lt.mp hE2) hN2 (fun h hh => let ⟨hc, _, hb⟩ := hcons_H x1 x2 h hh; ⟨hc, hb⟩)
      have hb31 := hbranch_err (M3 x0 x1 x2) x3 (H1 x0 x2 x3) (hannekeSubsamples_length_pos ..)
        (not_lt.mp hE3) hN3 (fun h hh => let ⟨hc, _, hb⟩ := hcons_H x2 x3 h hh; ⟨hc, hb⟩)
      have hb32 := hbranch_err (M3 x0 x1 x2) x3 (H2 x0 x1 x3) (hannekeSubsamples_length_pos ..)
        (not_lt.mp hE3) hN3 (fun h hh => let ⟨hc, _, hb⟩ := hcons_H x1 x3 h hh; ⟨hc, hb⟩)
      -- Combine using the 3-way pointwise inequality.
      have hhalf : (1 / 2 : ℝ) * pmfWeight p (badRegion (H1 x0 x2 x3 ++ H2 x0 x1 x3 ++
          H3 x0 x1 x2) cStar) ≤
          (∑ x ∈ M1 x0 x2 x3, (p x).toReal * errFrac (H2 x0 x1 x3) cStar x) +
          (∑ x ∈ M1 x0 x2 x3, (p x).toReal * errFrac (H3 x0 x1 x2) cStar x) +
          (∑ x ∈ M2 x0 x1 x3, (p x).toReal * errFrac (H1 x0 x2 x3) cStar x) +
          (∑ x ∈ M2 x0 x1 x3, (p x).toReal * errFrac (H3 x0 x1 x2) cStar x) +
          (∑ x ∈ M3 x0 x1 x2, (p x).toReal * errFrac (H1 x0 x2 x3) cStar x) +
          (∑ x ∈ M3 x0 x1 x2, (p x).toReal * errFrac (H2 x0 x1 x3) cStar x) := by
        have hrew : ∀ (M : Finset (Fin N)) (f : Fin N → ℝ),
            ∑ x ∈ M, (p x).toReal * f x =
              ∑ x : Fin N, (p x).toReal * (if x ∈ M then f x else 0) := fun M f => by
          simp_rw [mul_ite, mul_zero, ← Finset.sum_filter]
          congr 1; ext x; simp
        rw [pmfWeight, Finset.mul_sum,
          show ∑ x ∈ badRegion (H1 x0 x2 x3 ++ H2 x0 x1 x3 ++ H3 x0 x1 x2) cStar,
              (1 / 2 : ℝ) * (p x).toReal =
            ∑ x : Fin N, (p x).toReal *
              (if x ∈ badRegion (H1 x0 x2 x3 ++ H2 x0 x1 x3 ++ H3 x0 x1 x2) cStar
              then (1 / 2 : ℝ) else 0) by
            simp_rw [mul_ite, mul_zero, ← Finset.sum_filter, mul_comm (1 / 2 : ℝ)]
            congr 1; ext x; simp]
        rw [hrew (M1 x0 x2 x3), hrew (M1 x0 x2 x3), hrew (M2 x0 x1 x3), hrew (M2 x0 x1 x3),
          hrew (M3 x0 x1 x2), hrew (M3 x0 x1 x2)]
        simp only [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun x _ => ?_
        have hpx : 0 ≤ (p x).toReal := ENNReal.toReal_nonneg
        by_cases hx : x ∈ badRegion (H1 x0 x2 x3 ++ H2 x0 x1 x3 ++ H3 x0 x1 x2) cStar
        · rw [ite_eq_left hx]
          have hge : (1 / 2 : ℝ) ≤
              errFrac (H1 x0 x2 x3 ++ H2 x0 x1 x3 ++ H3 x0 x1 x2) cStar x :=
            (Finset.mem_filter.mp hx).2
          rw [herr_avg] at hge
          have h3w := half_le_three_way_indicator
            (errFrac_nonneg (H1 x0 x2 x3) cStar x) (errFrac_le_one _ _ _)
            (errFrac_nonneg (H2 x0 x1 x3) cStar x) (errFrac_le_one _ _ _)
            (errFrac_nonneg (H3 x0 x1 x2) cStar x) (errFrac_le_one _ _ _)
            (by linarith)
          have hmem1 : x ∈ M1 x0 x2 x3 ↔ (1 / 2 : ℝ) ≤ errFrac (H1 x0 x2 x3) cStar x := by
            simp [M1, badRegion]
          have hmem2 : x ∈ M2 x0 x1 x3 ↔ (1 / 2 : ℝ) ≤ errFrac (H2 x0 x1 x3) cStar x := by
            simp [M2, badRegion]
          have hmem3 : x ∈ M3 x0 x1 x2 ↔ (1 / 2 : ℝ) ≤ errFrac (H3 x0 x1 x2) cStar x := by
            simp [M3, badRegion]
          have hmul := mul_le_mul_of_nonneg_left h3w hpx
          simp only [hmem1, hmem2, hmem3]
          by_cases h1 : (1 / 2 : ℝ) ≤ errFrac (H1 x0 x2 x3) cStar x <;>
            by_cases h2 : (1 / 2 : ℝ) ≤ errFrac (H2 x0 x1 x3) cStar x <;>
            by_cases h3 : (1 / 2 : ℝ) ≤ errFrac (H3 x0 x1 x2) cStar x <;>
            simp only [h1, h2, h3, ite_true, ite_false] at hmul ⊢ <;> linarith
        · rw [ite_eq_right hx, mul_zero]
          have hnn : ∀ (M : Finset (Fin N)) (H : List (Fin N → Bool)),
              0 ≤ (p x).toReal * (if x ∈ M then errFrac H cStar x else 0) := fun M H => by
            split_ifs
            · exact mul_nonneg hpx (errFrac_nonneg H cStar x)
            · simp
          linarith [hnn (M1 x0 x2 x3) (H2 x0 x1 x3), hnn (M1 x0 x2 x3) (H3 x0 x1 x2),
            hnn (M2 x0 x1 x3) (H1 x0 x2 x3), hnn (M2 x0 x1 x3) (H3 x0 x1 x2),
            hnn (M3 x0 x1 x2) (H1 x0 x2 x3), hnn (M3 x0 x1 x2) (H2 x0 x1 x3)]
      have hBnn : 0 ≤ B_goal := by dsimp only [B_goal, hannekeC]; positivity
      linarith
    -- Now bound the total probability via finite union bound over the 6 bad events!
    have hprob_sum : ∀ {k : ℕ} (S : Set (Fin k → Fin N)),
        ((Cslib.Probability.PMF.pi (fun _ : Fin k => p)).toOuterMeasure S).toReal =
          ∑ xs : Fin k → Fin N, if xs ∈ S then ∏ i : Fin k, (p (xs i)).toReal else 0 := by
      intro k S
      rw [PMF.toOuterMeasure_apply_fintype,
        ENNReal.toReal_sum (fun xs _ => by
          rw [Set.indicator_apply]; split_ifs
          · exact (Cslib.Probability.PMF.pi fun _ : Fin k => p).apply_ne_top xs
          · exact ENNReal.zero_ne_top)]
      refine Finset.sum_congr rfl fun xs _ => ?_
      rw [Set.indicator_apply]
      split_ifs
      · simp [Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod]
      · simp
    rw [hprob_sum, ← split4.symm.sum_comp]
    simp_rw [Fintype.sum_prod_type]
    have hsum_one : ∀ k : ℕ, ∑ xs : Fin k → Fin N, ∏ i : Fin k, (p (xs i)).toReal = 1 := by
      intro k
      rw [(Fintype.prod_sum (fun (_ : Fin k) (x : Fin N) => (p x).toReal)).symm]
      simp [Cslib.Probability.PMF.sum_toReal]
    -- Pointwise union bound for each `(x0, x1, x2, x3)`.
    have hpt : ∀ x0 x1 x2 x3,
        (if B_goal < pmfWeight p (badRegion (hannekeSubsamples C
            (mkL (split4.symm (x0, x1, x2, x3))) T) cStar)
          then ∏ i : Fin m, (p (split4.symm (x0, x1, x2, x3) i)).toReal else 0) ≤
        ((if E1 x0 x2 x3 then (1 : ℝ) else 0) + (if E2 x0 x1 x3 then 1 else 0) +
         (if E3 x0 x1 x2 then 1 else 0) + (if NetBad (M1 x0 x2 x3) x1 then 1 else 0) +
         (if NetBad (M2 x0 x1 x3) x2 then 1 else 0) +
         (if NetBad (M3 x0 x1 x2) x3 then 1 else 0)) *
        ((∏ i : Fin r, (p (x0 i)).toReal) * (∏ i : Fin q, (p (x1 i)).toReal) *
         (∏ i : Fin q, (p (x2 i)).toReal) * (∏ i : Fin q, (p (x3 i)).toReal)) := by
      intro x0 x1 x2 x3
      rw [hprod4]
      set w := (∏ i : Fin r, (p (x0 i)).toReal) * (∏ i : Fin q, (p (x1 i)).toReal) *
        (∏ i : Fin q, (p (x2 i)).toReal) * (∏ i : Fin q, (p (x3 i)).toReal)
      have hw : 0 ≤ w := by
        dsimp only [w]
        exact mul_nonneg (mul_nonneg (mul_nonneg
          (Finset.prod_nonneg fun _ _ => ENNReal.toReal_nonneg)
          (Finset.prod_nonneg fun _ _ => ENNReal.toReal_nonneg))
          (Finset.prod_nonneg fun _ _ => ENNReal.toReal_nonneg))
          (Finset.prod_nonneg fun _ _ => ENNReal.toReal_nonneg)
      have hnn_ind : ∀ (P : Prop) [Decidable P], (0 : ℝ) ≤ if P then 1 else 0 := fun _ _ => by
        split_ifs <;> norm_num
      by_cases hbad : B_goal < pmfWeight p (badRegion (hannekeSubsamples C
          (mkL (split4.symm (x0, x1, x2, x3))) T) cStar)
      · rw [ite_eq_left hbad]
        have hnotall : E1 x0 x2 x3 ∨ E2 x0 x1 x3 ∨ E3 x0 x1 x2 ∨
            NetBad (M1 x0 x2 x3) x1 ∨ NetBad (M2 x0 x1 x3) x2 ∨ NetBad (M3 x0 x1 x2) x3 := by
          by_contra hall; push Not at hall
          rcases hall with ⟨h1, h2, h3, h4, h5, h6⟩
          exact not_le.mpr hbad (hdet x0 x1 x2 x3 h1 h2 h3 h4 h5 h6)
        have hge1 : (1 : ℝ) ≤ (if E1 x0 x2 x3 then (1 : ℝ) else 0) +
            (if E2 x0 x1 x3 then 1 else 0) + (if E3 x0 x1 x2 then 1 else 0) +
            (if NetBad (M1 x0 x2 x3) x1 then 1 else 0) +
            (if NetBad (M2 x0 x1 x3) x2 then 1 else 0) +
            (if NetBad (M3 x0 x1 x2) x3 then 1 else 0) := by
          have h1 := hnn_ind (E1 x0 x2 x3); have h2 := hnn_ind (E2 x0 x1 x3)
          have h3 := hnn_ind (E3 x0 x1 x2); have h4 := hnn_ind (NetBad (M1 x0 x2 x3) x1)
          have h5 := hnn_ind (NetBad (M2 x0 x1 x3) x2); have h6 := hnn_ind (NetBad (M3 x0 x1 x2) x3)
          rcases hnotall with h | h | h | h | h | h <;> rw [ite_eq_left h] <;>
            linarith only [h1, h2, h3, h4, h5, h6]
        exact le_mul_of_one_le_left hw hge1
      · rw [ite_eq_right hbad]
        exact mul_nonneg (by
          linarith only [hnn_ind (E1 x0 x2 x3), hnn_ind (E2 x0 x1 x3), hnn_ind (E3 x0 x1 x2),
            hnn_ind (NetBad (M1 x0 x2 x3) x1), hnn_ind (NetBad (M2 x0 x1 x3) x2),
            hnn_ind (NetBad (M3 x0 x1 x2) x3)]) hw
    -- Helper: IH bound for any fixed `(xa, xb)` gives `∑ x0, 1_{E} * w(x0) ≤ δ'`.
    have hIH_branch : ∀ (xa xb : Fin q → Fin N),
        ∑ x0 : Fin r → Fin N,
          (if B_ih < pmfWeight p (badRegion (hannekeSubsamples C (mkL x0)
              (mkL xa ++ mkL xb ++ T)) cStar) then (1 : ℝ) else 0) *
            (∏ i : Fin r, (p (x0 i)).toReal) ≤ δ' := by
      intro xa xb
      have hTab : ∀ p0 ∈ mkL xa ++ mkL xb ++ T, cStar p0.1 = p0.2 := fun p0 hp0 => by
        rcases List.mem_append.mp hp0 with h12 | h3
        · rcases List.mem_append.mp h12 with h1 | h2
          · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp h1; rfl
          · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp h2; rfl
        · exact hT p0 h3
      have hbound := ih r hr_lt hr_pos (mkL xa ++ mkL xb ++ T) hTab δ' hδ'0 hδ'1
      rw [hprob_sum] at hbound
      refine le_trans (le_of_eq ?_) hbound
      refine Finset.sum_congr rfl fun x0 _ => ?_
      change (if B_ih < pmfWeight p (badRegion (hannekeSubsamples C (mkL x0)
          (mkL xa ++ mkL xb ++ T)) cStar) then (1 : ℝ) else 0) * _ =
        if B_ih < pmfWeight p (badRegion (hannekeSubsamples C (mkL x0)
          (mkL xa ++ mkL xb ++ T)) cStar) then _ else 0
      split_ifs <;> simp
    -- Conditional `ε`-net bound for any fixed `M`: `∑ xs, 1_{NetBad M xs} * w(xs) ≤ 2 δ'`.
    have hNet_branch : ∀ (M : Finset (Fin N)),
        ∑ xs : Fin q → Fin N,
          (if NetBad M xs then (1 : ℝ) else 0) * (∏ i : Fin q, (p (xs i)).toReal) ≤ 2 * δ' := by
      intro M
      by_cases hM : B_thr < pmfWeight p M
      · have hBthr_pos : 0 < B_thr := by
          dsimp only [B_thr, hannekeC1]
          have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
          positivity
        have hMpos : 0 < pmfWeight p M := hBthr_pos.trans hM
        have hvc_le : vcSampleSize d α δ' ≤ 120000 * ((d : ℝ) + Real.log (1 / δ)) := by
          unfold vcSampleSize
          have h1 : (48 : ℝ) / α = 48000 := by norm_num [α]
          have h2 : (4 : ℝ) / δ' = 36 / δ := by dsimp only [δ']; field_simp; ring
          have h3 : Real.log (36 / δ) = Real.log 36 + Real.log (1 / δ) := by
            rw [show (36 : ℝ) / δ = 36 * (1 / δ) by ring,
              Real.log_mul (by norm_num) (by positivity)]
          rw [h1, h2, h3]
          have h4 : (8 : ℝ) / α = 8000 := by norm_num [α]
          rw [h4]
          nlinarith only [log_48000_lt, log_36_lt, hd1, hlog_nn]
        have hqM : 2000000 * ((d : ℝ) + Real.log (1 / δ)) ≤ (q : ℝ) * pmfWeight p M := by
          have h1 : (q : ℝ) * B_thr ≤ (q : ℝ) * pmfWeight p M :=
            mul_le_mul_of_nonneg_left hM.le (Nat.cast_nonneg q)
          have h2 : 2000000 * ((d : ℝ) + Real.log (1 / δ)) ≤ (q : ℝ) * B_thr := by
            dsimp only [B_thr, hannekeC1]
            have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
            rw [← mul_div_assoc, le_div_iff₀ hmpos]
            have hpos : 0 ≤ (d : ℝ) + Real.log (1 / δ) := by linarith only [hd1, hlog_nn]
            nlinarith only [h5q, hpos]
          exact h2.trans h1
        have hNmin : 2 * vcSampleSize d α δ' ≤ (q : ℝ) * pmfWeight p M := by
          linarith only [hvc_le, hqM, hd1, hlog_nn]
        have hcb := conditional_eps_net_bound hC p cStar M
          (by norm_num [α]) (by norm_num [α]) hδ'0 hδ'1.le hMpos hNmin
        dsimp only at hcb
        rw [hprob_sum] at hcb
        have hexp_le : Real.exp (-((q : ℝ) * pmfWeight p M) / 8) ≤ δ' := by
          have hlog : Real.log (1 / δ') ≤ (q : ℝ) * pmfWeight p M / 8 := by
            rw [show 1 / δ' = (1 / δ) * 9 by simp [δ']; field_simp,
              Real.log_mul (by positivity) (by norm_num)]
            linarith only [log_9_lt, hqM, hd1, hlog_nn]
          calc
            Real.exp (-((q : ℝ) * pmfWeight p M) / 8) ≤ Real.exp (-Real.log (1 / δ')) :=
              Real.exp_le_exp.mpr (by linarith only [hlog])
            _ = δ' := by
              rw [Real.exp_neg, Real.exp_log (by positivity), one_div, inv_inv]
        have hrew : (∑ xs : Fin q → Fin N,
            (if NetBad M xs then (1 : ℝ) else 0) * (∏ i : Fin q, (p (xs i)).toReal)) =
            ∑ xs : Fin q → Fin N,
              if xs ∈ {xs : Fin q → Fin N |
                ∃ h ∈ C, (∀ i : Fin q, h (xs i) = cStar (xs i)) ∧
                  α * pmfWeight p M < ∑ x ∈ M, if h x ≠ cStar x then (p x).toReal else 0}
              then ∏ i : Fin q, (p (xs i)).toReal else 0 := by
          refine Finset.sum_congr rfl fun xs _ => ?_
          have hiff : NetBad M xs ↔
              xs ∈ {xs : Fin q → Fin N |
                ∃ h ∈ C, (∀ i : Fin q, h (xs i) = cStar (xs i)) ∧
                  α * pmfWeight p M < ∑ x ∈ M, if h x ≠ cStar x then (p x).toReal else 0} := by
            simp only [NetBad, Set.mem_ofPred_eq, hM, true_and]
          by_cases hnb : NetBad M xs
          · rw [ite_eq_left hnb, ite_eq_left (hiff.mp hnb), one_mul]
          · rw [ite_eq_right hnb, ite_eq_right (fun h => hnb (hiff.mpr h)), zero_mul]
        have hcb_le : (∑ xs : Fin q → Fin N,
            if xs ∈ {xs : Fin q → Fin N |
              ∃ h ∈ C, (∀ i : Fin q, h (xs i) = cStar (xs i)) ∧
                α * pmfWeight p M < ∑ x ∈ M, if h x ≠ cStar x then (p x).toReal else 0}
            then ∏ i : Fin q, (p (xs i)).toReal else 0) ≤
            Real.exp (-((q : ℝ) * pmfWeight p M) / 8) + δ' := by
          refine le_trans (le_of_eq (Finset.sum_congr rfl fun xs _ => by congr 1)) hcb
        rw [hrew]
        linarith only [hcb_le, hexp_le]
      · have hzero : (∑ xs : Fin q → Fin N,
            (if NetBad M xs then (1 : ℝ) else 0) * (∏ i : Fin q, (p (xs i)).toReal)) = 0 := by
          refine Finset.sum_eq_zero fun xs _ => ?_
          have hn : ¬ NetBad M xs := fun h => hM h.1
          rw [ite_eq_right hn, zero_mul]
        rw [hzero]
        linarith only [hδ'0]
    refine (Finset.sum_le_sum fun x0 _ => Finset.sum_le_sum fun x1 _ =>
      Finset.sum_le_sum fun x2 _ => Finset.sum_le_sum fun x3 _ => hpt x0 x1 x2 x3).trans ?_
    simp only [add_mul, Finset.sum_add_distrib]
    let w : ∀ {k : ℕ}, (Fin k → Fin N) → ℝ := fun xs => ∏ i, (p (xs i)).toReal
    have hw_nn : ∀ {k : ℕ} (xs : Fin k → Fin N), 0 ≤ w xs := fun _ =>
      Finset.prod_nonneg fun _ _ => ENNReal.toReal_nonneg
    have hT1 : (∑ x0, ∑ x1, ∑ x2, ∑ x3,
        (if E1 x0 x2 x3 then (1 : ℝ) else 0) * (w x0 * w x1 * w x2 * w x3)) ≤ δ' :=
      sum_prod4_inner_bound hw_nn hw_nn hw_nn (hsum_one q) (hsum_one q) (hsum_one q)
        (fun x0 _ x2 x3 => if E1 x0 x2 x3 then (1 : ℝ) else 0) (fun _ x2 x3 => hIH_branch x2 x3)
    have hT2 : (∑ x0, ∑ x1, ∑ x2, ∑ x3,
        (if E2 x0 x1 x3 then (1 : ℝ) else 0) * (w x0 * w x1 * w x2 * w x3)) ≤ δ' :=
      sum_prod4_inner_bound hw_nn hw_nn hw_nn (hsum_one q) (hsum_one q) (hsum_one q)
        (fun x0 x1 _ x3 => if E2 x0 x1 x3 then (1 : ℝ) else 0) (fun x1 _ x3 => hIH_branch x1 x3)
    have hT3 : (∑ x0, ∑ x1, ∑ x2, ∑ x3,
        (if E3 x0 x1 x2 then (1 : ℝ) else 0) * (w x0 * w x1 * w x2 * w x3)) ≤ δ' :=
      sum_prod4_inner_bound hw_nn hw_nn hw_nn (hsum_one q) (hsum_one q) (hsum_one q)
        (fun x0 x1 x2 _ => if E3 x0 x1 x2 then (1 : ℝ) else 0) (fun x1 x2 _ => hIH_branch x1 x2)
    have hT4 : (∑ x0, ∑ x1, ∑ x2, ∑ x3,
        (if NetBad (M1 x0 x2 x3) x1 then (1 : ℝ) else 0) * (w x0 * w x1 * w x2 * w x3)) ≤
        2 * δ' := by
      rw [show (∑ x0, ∑ x1, ∑ x2, ∑ x3,
          (if NetBad (M1 x0 x2 x3) x1 then (1 : ℝ) else 0) * (w x0 * w x1 * w x2 * w x3)) =
          ∑ x1, ∑ x0, ∑ x2, ∑ x3,
            (if NetBad (M1 x0 x2 x3) x1 then (1 : ℝ) else 0) * (w x1 * w x0 * w x2 * w x3) by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring]
      exact sum_prod4_inner_bound hw_nn hw_nn hw_nn (hsum_one r) (hsum_one q) (hsum_one q)
        (fun x1 x0 x2 x3 => if NetBad (M1 x0 x2 x3) x1 then (1 : ℝ) else 0)
        (fun x0 x2 x3 => hNet_branch (M1 x0 x2 x3))
    have hT5 : (∑ x0, ∑ x1, ∑ x2, ∑ x3,
        (if NetBad (M2 x0 x1 x3) x2 then (1 : ℝ) else 0) * (w x0 * w x1 * w x2 * w x3)) ≤
        2 * δ' := by
      rw [show (∑ x0, ∑ x1, ∑ x2, ∑ x3,
          (if NetBad (M2 x0 x1 x3) x2 then (1 : ℝ) else 0) * (w x0 * w x1 * w x2 * w x3)) =
          ∑ x2, ∑ x0, ∑ x1, ∑ x3,
            (if NetBad (M2 x0 x1 x3) x2 then (1 : ℝ) else 0) * (w x2 * w x0 * w x1 * w x3) by
        trans ∑ x0, ∑ x2, ∑ x1, ∑ x3,
          (if NetBad (M2 x0 x1 x3) x2 then (1 : ℝ) else 0) * (w x0 * w x1 * w x2 * w x3)
        · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        · rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring]
      exact sum_prod4_inner_bound hw_nn hw_nn hw_nn (hsum_one r) (hsum_one q) (hsum_one q)
        (fun x2 x0 x1 x3 => if NetBad (M2 x0 x1 x3) x2 then (1 : ℝ) else 0)
        (fun x0 x1 x3 => hNet_branch (M2 x0 x1 x3))
    have hT6 : (∑ x0, ∑ x1, ∑ x2, ∑ x3,
        (if NetBad (M3 x0 x1 x2) x3 then (1 : ℝ) else 0) * (w x0 * w x1 * w x2 * w x3)) ≤
        2 * δ' := by
      rw [show (∑ x0, ∑ x1, ∑ x2, ∑ x3,
          (if NetBad (M3 x0 x1 x2) x3 then (1 : ℝ) else 0) * (w x0 * w x1 * w x2 * w x3)) =
          ∑ x3, ∑ x0, ∑ x1, ∑ x2,
            (if NetBad (M3 x0 x1 x2) x3 then (1 : ℝ) else 0) * (w x3 * w x0 * w x1 * w x2) by
        trans ∑ x0, ∑ x1, ∑ x3, ∑ x2,
          (if NetBad (M3 x0 x1 x2) x3 then (1 : ℝ) else 0) * (w x0 * w x1 * w x2 * w x3)
        · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        trans ∑ x0, ∑ x3, ∑ x1, ∑ x2,
          (if NetBad (M3 x0 x1 x2) x3 then (1 : ℝ) else 0) * (w x0 * w x1 * w x2 * w x3)
        · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        · rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring]
      exact sum_prod4_inner_bound hw_nn hw_nn hw_nn (hsum_one r) (hsum_one q) (hsum_one q)
        (fun x3 x0 x1 x2 => if NetBad (M3 x0 x1 x2) x3 then (1 : ℝ) else 0)
        (fun x0 x1 x2 => hNet_branch (M3 x0 x1 x2))
    have h9 : 9 * δ' = δ := by dsimp only [δ']; ring
    linarith only [hT1, hT2, hT3, hT4, hT5, hT6, h9]

/-- **Optimal realizable classical PAC upper bound (Hanneke 2016)** on finite domains `Fin N`:
for any concept class `C` with shattered sets of size at most `d`, any `ε, δ ∈ (0, 1)`, and
any `m ≥ 10^9 * (d + ln(1 / δ)) / ε`, `hannekeLearner C` outputs a hypothesis with error at
most `ε` with probability at least `1 - δ`. -/
theorem hanneke_pac_upper_bound {N d : ℕ} {C : ConceptClass (Fin N) Bool}
    (hC : ∀ W : Finset (Fin N), SetShatters C ↑W → W.card ≤ d)
    {ε δ : ℝ} (hε0 : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {m : ℕ} (hm : hannekeC * ((d : ℝ) + Real.log (1 / δ)) / ε ≤ (m : ℝ))
    (p : PMF (Fin N)) {cStar : Fin N → Bool} (hcStar : cStar ∈ C) :
    ((Cslib.Probability.PMF.pi (fun _ : Fin m => p)).toOuterMeasure
      {xs : Fin m → Fin N |
        ε < ∑ x : Fin N,
          if hannekeLearner C (fun i => (xs i, cStar (xs i))) x ≠ cStar x
          then (p x).toReal else 0}).toReal ≤ δ := by
  classical
  -- Handle `d = 0`: `C` has at most one concept, so every consistent learner has error `0`.
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have huniq : ∀ h ∈ C, h = cStar := by
      intro h hh
      funext x
      by_contra hne
      have hsh : SetShatters C ({x} : Set (Fin N)) := by
        intro T hT
        have hpick : ∀ b : Bool, ∃ f ∈ C, f x = b := by
          intro b
          by_cases hb : cStar x = b
          · exact ⟨cStar, hcStar, hb⟩
          · exact ⟨h, hh, by cases hc : cStar x <;> cases h' : h x <;> cases b <;> simp_all⟩
        obtain ⟨f, hfC, hfx⟩ := hpick (decide (x ∈ T))
        refine ⟨f, hfC, Set.ext fun y => ?_⟩
        by_cases hyx : y = x
        · subst hyx; simp [hfx]
        · simp [hyx, show y ∉ T from fun hyt => hyx (Set.mem_singleton_iff.mp (hT hyt))]
      have hcard := hC {x} (by simpa using hsh)
      simp at hcard
    have hemp : {xs : Fin m → Fin N |
        ε < ∑ x : Fin N, if hannekeLearner C (fun i => (xs i, cStar (xs i))) x ≠ cStar x
          then (p x).toReal else 0} = ∅ := by
      ext xs
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      have hzero : ∀ x : Fin N, hannekeLearner C (fun i => (xs i, cStar (xs i))) x = cStar x := by
        intro x; by_contra hne
        have hhalf := half_le_errFrac_of_majorityVote_ne
          (hannekeSubsamples_length_pos C (List.ofFn fun i : Fin m => (xs i, cStar (xs i))) [])
          cStar x hne
        have hcnt0 : (hannekeSubsamples C
            (List.ofFn fun i : Fin m => (xs i, cStar (xs i))) []).countP
            (fun h => h x != cStar x) = 0 := List.countP_eq_zero.mpr fun h hh => by
          have hmem := (hannekeSubsamples_mem_consistent C _ [] hcStar
            (fun p0 hp0 => by obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp0; rfl)
            (fun _ h => nomatch h) h hh).1
          rw [huniq h hmem]; simp
        unfold errFrac at hhalf; rw [hcnt0] at hhalf; simp at hhalf; linarith
      simp [hzero, hε0.le]
    rw [hemp, measure_empty, ENNReal.toReal_zero]; exact hδ0.le
  have hlog_nn : 0 ≤ Real.log (1 / δ) := Real.log_nonneg (by rw [one_le_div hδ0]; exact hδ1.le)
  have hm_pos : 1 ≤ m := by
    by_contra hm0; have hm' : m = 0 := by omega
    subst hm'; have hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
    have hgt : 0 < hannekeC * ((d : ℝ) + Real.log (1 / δ)) / ε := by unfold hannekeC; positivity
    rw [Nat.cast_zero] at hm; linarith
  have hbound := hanneke_inductive_bound hd hC p hcStar m hm_pos [] (fun _ h => nomatch h) δ hδ0 hδ1
  have hsub : {xs : Fin m → Fin N |
      ε < ∑ x : Fin N, if hannekeLearner C (fun i => (xs i, cStar (xs i))) x ≠ cStar x
        then (p x).toReal else 0} ⊆
      {xs : Fin m → Fin N | hannekeC * ((d : ℝ) + Real.log (1 / δ)) / (m : ℝ) <
        pmfWeight p (badRegion (hannekeSubsamples C
          (List.ofFn fun i : Fin m => (xs i, cStar (xs i))) []) cStar)} := by
    intro xs hxs; simp only [Set.mem_ofPred_eq] at hxs ⊢
    have hle_eps : hannekeC * ((d : ℝ) + Real.log (1 / δ)) / (m : ℝ) ≤ ε := by
      rw [div_le_iff₀ (Nat.cast_pos.mpr hm_pos)]; rw [div_le_iff₀ hε0] at hm; linarith
    have hle_reg : (∑ x : Fin N, if hannekeLearner C (fun i => (xs i, cStar (xs i))) x ≠ cStar x
        then (p x).toReal else 0) ≤ pmfWeight p (badRegion (hannekeSubsamples C
          (List.ofFn fun i : Fin m => (xs i, cStar (xs i))) []) cStar) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => ?_)
        (fun _ _ _ => ENNReal.toReal_nonneg)
      rw [Finset.mem_filter] at hx; rw [badRegion, Finset.mem_filter]
      exact ⟨Finset.mem_univ x, half_le_errFrac_of_majorityVote_ne
        (hannekeSubsamples_length_pos C _ []) cStar x hx.2⟩
    linarith
  exact (ENNReal.toReal_mono (pmf_toOuterMeasure_ne_top _ _) (measure_mono hsub)).trans hbound

end HannekeAnalysis

end Papers.arxiv_2607_07572
