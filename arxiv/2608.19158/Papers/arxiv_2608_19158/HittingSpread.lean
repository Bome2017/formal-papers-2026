module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guy Blanc, Jordan Docter, Carmen Strassle,
   Li-Yang Tan, "Quantum Speedups Require Structure or Depth", arXiv:2608.19158,
   https://arxiv.org/abs/2608.19158. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2608_19158.Talagrand

import CslibFrontier.Probability.PMF.Map
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# `(m, γ)`-Hit / Spread Distributions and Large-Distance-Implies-Hitting Concentration

This module formalizes `def:hit-spread`, `claim:dist-to-heavy-element`, `lem:dist-to-hit`,
`lem:dist-to-hit-overview`, `prop:exponential-sum`, and `prop:ind-sum` from `rsquared.tex` and
`technical-overview.tex` of `arXiv:2608.19158` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `IsHit`, `IsSpread`: `(m, γ)`-hit and `(m, γ)`-spread subset distributions (`def:hit-spread`).

## Main results

- `exists_heavy_element_of_dist`: greedy step bound (`claim:dist-to-heavy-element`).
- `dist_to_hit` & `dist_to_hit_min`: large distance implies hitting
  (`lem:dist-to-hit`, `lem:dist-to-hit-overview`).
- `quadratic_weighted_sum_ge` (`prop:exponential-sum`) and `one_sub_prod_one_sub_ge`
  (`prop:ind-sum`).
-/

public section

namespace Papers.arxiv_2608_19158

open scoped BigOperators
open Finset

/-! ### `(m, γ)`-Hit / Spread Distributions and `lem:dist-to-hit` (`rsquared.tex`) -/

/-- A subset distribution `D` over `[N]` is `(m, γ)`-hit (`def:hit-spread`, `rsquared.tex:68-75`)
if some set `T ⊆ [N]` of size at most `m` satisfies `Pr_{S ~ D}[S ∩ T ≠ ∅] ≥ γ`.
When `m ≤ N`, this is equivalent to requiring `#T = m` (proved in `isHit_iff_card_eq`). -/
def IsHit {N : ℕ} (D : PMF (Finset (Fin N))) (m : ℕ) (γ : ℝ) : Prop :=
  ∃ T : Finset (Fin N), T.card ≤ m ∧ γ ≤ hitProb D T

/-- A subset distribution `D` is `(m, γ)`-spread if it is not `(m, γ)`-hit. -/
def IsSpread {N : ℕ} (D : PMF (Finset (Fin N))) (m : ℕ) (γ : ℝ) : Prop :=
  ¬ IsHit D m γ

lemma isHit_iff {N : ℕ} {D : PMF (Finset (Fin N))} {m : ℕ} {γ : ℝ} :
    IsHit D m γ ↔ ∃ T : Finset (Fin N), T.card ≤ m ∧ γ ≤ hitProb D T := by rfl

lemma not_isHit_iff_isSpread {N : ℕ} {D : PMF (Finset (Fin N))} {m : ℕ} {γ : ℝ} :
    ¬ IsHit D m γ ↔ IsSpread D m γ := by rfl

lemma isSpread_iff {N : ℕ} {D : PMF (Finset (Fin N))} {m : ℕ} {γ : ℝ} :
    IsSpread D m γ ↔ ∀ T : Finset (Fin N), T.card ≤ m → hitProb D T < γ := by
  simp [IsSpread, IsHit]

lemma isHit_iff_card_eq {N : ℕ} {D : PMF (Finset (Fin N))} {m : ℕ} (hm : m ≤ N) {γ : ℝ} :
    IsHit D m γ ↔ ∃ T : Finset (Fin N), T.card = m ∧ γ ≤ hitProb D T := by
  constructor
  · rintro ⟨T, hTle, hTprob⟩
    obtain ⟨T', hsub, hcard⟩ :=
      Finset.exists_subset_card_eq (s := Finset.univ \ T) (n := m - T.card) (by
        rw [Finset.card_sdiff, Finset.inter_univ]
        simp only [Finset.card_univ, Fintype.card_fin]
        omega)
    have hdisj : Disjoint T T' := Finset.disjoint_of_subset_right hsub Finset.disjoint_sdiff
    refine ⟨T ∪ T', ?_, hTprob.trans (hitProb_mono D Finset.subset_union_left)⟩
    rw [Finset.card_union_of_disjoint hdisj, hcard]
    omega
  · rintro ⟨T, hT, hprob⟩
    exact ⟨T, hT.le, hprob⟩

lemma isSpread_mono_m {N : ℕ} {D : PMF (Finset (Fin N))} {m₁ m₂ : ℕ} {γ : ℝ}
    (hm : m₁ ≤ m₂) (h : IsSpread D m₂ γ) : IsSpread D m₁ γ :=
  isSpread_iff.mpr fun T hT ↦ isSpread_iff.mp h T (hT.trans hm)

/-- **Heavy element from distance** (`claim:dist-to-heavy-element`, `rsquared.tex:145-151`):
for any distribution `D` supported on subsets of `[N]` of size at most `t`, input `x`, and set `A`,
there exists `i ∈ [N]` with `t · d_Tal(x, A)^2 · Pr_{S ~ D}[i ∈ S] ≥ dist_D(x, A)^2`. -/
theorem exists_heavy_element_of_dist_mul {N : ℕ} (hN : 0 < N)
    (D : PMF (Finset (Fin N))) {t : ℝ}
    (hsupp : ∀ S ∈ D.support, (S.card : ℝ) ≤ t)
    (x : Fin N → Bool) (A : Finset (Fin N → Bool)) :
    ∃ i : Fin N, distDSet D x A ^ 2 ≤
      t * talagrandDist x A ^ 2 * marginalWeight D i := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  set w := marginalWeight D
  have hw0 : ∀ i, 0 ≤ w i := fun i ↦ marginalWeight_nonneg D i
  have hw1 : ∑ i, w i ≤ t := sum_marginalWeight_le hsupp
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin N)) w
    Finset.univ_nonempty
  refine ⟨i₀, ?_⟩
  have hl2 : ∑ i, (w i) ^ 2 ≤ w i₀ * t := by
    calc ∑ i, (w i) ^ 2
        ≤ ∑ i, w i₀ * w i := Finset.sum_le_sum fun i _ ↦ by
          nlinarith [hw0 i, hi₀ i (Finset.mem_univ i)]
      _ = w i₀ * ∑ i, w i := by rw [← Finset.mul_sum]
      _ ≤ w i₀ * t := mul_le_mul_of_nonneg_left hw1 (hw0 i₀)
  have hdist : distDSet D x A ≤ Real.sqrt (∑ i, (w i) ^ 2) * talagrandDist x A :=
    (distDSet_le_distWSet_marginal D x A).trans (distWSet_le_l2_mul_talagrandDist hw0 x A)
  have hdist0 : 0 ≤ distDSet D x A := distDSet_nonneg D x A
  calc distDSet D x A ^ 2
      ≤ (Real.sqrt (∑ i, (w i) ^ 2) * talagrandDist x A) ^ 2 := by
        nlinarith [Real.sqrt_nonneg (∑ i, (w i) ^ 2), talagrandDist_nonneg x A]
    _ = (∑ i, (w i) ^ 2) * talagrandDist x A ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)]
    _ ≤ (w i₀ * t) * talagrandDist x A ^ 2 :=
        mul_le_mul_of_nonneg_right hl2 (sq_nonneg _)
    _ = t * talagrandDist x A ^ 2 * w i₀ := by ring

/-- Division form of `claim:dist-to-heavy-element` (`rsquared.tex:145-151`). -/
theorem exists_heavy_element_of_dist {N : ℕ} (hN : 0 < N)
    (D : PMF (Finset (Fin N))) {t : ℝ} (ht : 0 < t)
    (hsupp : ∀ S ∈ D.support, (S.card : ℝ) ≤ t)
    (x : Fin N → Bool) (A : Finset (Fin N → Bool))
    (hd : 0 < talagrandDist x A) :
    ∃ i : Fin N, distDSet D x A ^ 2 / (t * talagrandDist x A ^ 2) ≤ marginalWeight D i := by
  obtain ⟨i, hi⟩ := exists_heavy_element_of_dist_mul hN D hsupp x A
  exact ⟨i, (div_le_iff₀ (by positivity)).mpr (by linarith)⟩

/-- Zero out a subset distribution whenever a draw intersects `T`. -/
private noncomputable def killOn {N : ℕ} (D : PMF (Finset (Fin N))) (T : Finset (Fin N)) :
    PMF (Finset (Fin N)) :=
  PMF.map (fun S ↦ if (S ∩ T).Nonempty then ∅ else S) D

private lemma killOn_support_card_le {N : ℕ} {D : PMF (Finset (Fin N))} {t : ℝ}
    (ht : 0 ≤ t) (hsupp : ∀ S ∈ D.support, (S.card : ℝ) ≤ t) (T : Finset (Fin N)) :
    ∀ S' ∈ (killOn D T).support, (S'.card : ℝ) ≤ t := by
  intro S' hS'
  rw [killOn, PMF.mem_support_map_iff] at hS'
  obtain ⟨S, hS, rfl⟩ := hS'
  split_ifs
  · simpa using ht
  · exact hsupp S hS

private lemma killOn_hitProb_eq {N : ℕ} (D : PMF (Finset (Fin N))) (T U : Finset (Fin N)) :
    hitProb (killOn D T) U =
      ∑ S : Finset (Fin N),
        if ¬ (S ∩ T).Nonempty ∧ (S ∩ U).Nonempty then (D S).toReal else 0 := by
  classical
  rw [hitProb_eq_sum]
  unfold killOn
  have hterm : ∀ S' : Finset (Fin N),
      (if (S' ∩ U).Nonempty then ((D.map fun S ↦ if (S ∩ T).Nonempty then ∅ else S) S').toReal
        else 0) =
      ∑ S : Finset (Fin N),
        if S' = (if (S ∩ T).Nonempty then ∅ else S) ∧ (S' ∩ U).Nonempty then
          (D S).toReal else 0 := by
    intro S'
    rw [Cslib.Probability.PMF.map_apply_toReal]
    split_ifs with hU
    · refine Finset.sum_congr rfl fun S _ ↦ ?_
      split_ifs <;> simp_all
    · simp [hU]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  by_cases hST : (S ∩ T).Nonempty
  · simp only [hST, ↓reduceIte, not_true_eq_false, false_and]
    refine Finset.sum_eq_zero fun S' _ ↦ ?_
    split_ifs with h
    · exact absurd h.2 (by rw [h.1]; simp)
    · rfl
  · simp only [hST, ↓reduceIte, not_false_eq_true, true_and]
    rw [Finset.sum_eq_single S]
    · simp
    · intro S' _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ S) h

private lemma hitProb_killOn_ge_sub {N : ℕ} (D : PMF (Finset (Fin N)))
    (T U : Finset (Fin N)) :
    hitProb D U - hitProb D T ≤ hitProb (killOn D T) U := by
  rw [killOn_hitProb_eq, hitProb_eq_sum, hitProb_eq_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun S _ ↦ ?_
  by_cases hT : (S ∩ T).Nonempty <;> by_cases hU : (S ∩ U).Nonempty <;>
    simp [hT, hU, ENNReal.toReal_nonneg]

private lemma distDSet_killOn_ge_sub {N : ℕ} (D : PMF (Finset (Fin N)))
    (T : Finset (Fin N)) (x : Fin N → Bool) {A : Finset (Fin N → Bool)} (hA : A.Nonempty) :
    distDSet D x A - hitProb D T ≤ distDSet (killOn D T) x A := by
  rw [distDSet_eq_inf' _ _ hA, distDSet_eq_inf' _ _ hA]
  refine Finset.le_inf' hA _ fun y hy ↦ ?_
  calc A.inf' hA (fun z ↦ distD D x z) - hitProb D T
      ≤ distD D x y - hitProb D T := sub_le_sub_right (Finset.inf'_le _ hy) _
    _ ≤ distD (killOn D T) x y := by
        rw [distD_eq_hitProb, distD_eq_hitProb]
        exact hitProb_killOn_ge_sub D T (hammingDiff x y)

private lemma hitProb_insert_eq {N : ℕ} (D : PMF (Finset (Fin N)))
    (T : Finset (Fin N)) (i : Fin N) :
    hitProb D (insert i T) = hitProb D T + marginalWeight (killOn D T) i := by
  rw [marginalWeight_eq_hitProb_singleton, killOn_hitProb_eq, hitProb_eq_sum, hitProb_eq_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have hmem : (S ∩ insert i T).Nonempty ↔ (S ∩ T).Nonempty ∨ i ∈ S := by
    constructor
    · rintro ⟨j, hj⟩
      rw [Finset.mem_inter, Finset.mem_insert] at hj
      rcases hj.2 with rfl | hjT
      · exact Or.inr hj.1
      · exact Or.inl ⟨j, Finset.mem_inter.mpr ⟨hj.1, hjT⟩⟩
    · rintro (⟨j, hj⟩ | hi)
      · rw [Finset.mem_inter] at hj
        exact ⟨j, Finset.mem_inter.mpr ⟨hj.1, Finset.mem_insert_of_mem hj.2⟩⟩
      · exact ⟨i, Finset.mem_inter.mpr ⟨hi, Finset.mem_insert_self i T⟩⟩
  have hsing : (S ∩ {i}).Nonempty ↔ i ∈ S := by simp [Finset.Nonempty]
  simp only [hmem, hsing]
  by_cases hT : (S ∩ T).Nonempty <;> by_cases hi : i ∈ S <;>
    simp [hT, hi]

/-- **Large distance implies hitting** (`lem:dist-to-hit`, `rsquared.tex:82-91`):
for any `A ⊆ {0, 1}^N`, distributions `D_x` supported on subsets of size at most `t`,
`m : ℕ`, and `0 < γ < τ`,
`Pr[A] · Pr[dist_{D_x}(x, A) ≥ τ ∧ D_x is (m, γ)-spread] ≤ exp(-(τ - γ)^2 m / (4 γ t))`. -/
theorem dist_to_hit {N : ℕ} (A : Finset (Fin N → Bool))
    (D : (Fin N → Bool) → PMF (Finset (Fin N)))
    {t : ℝ} (ht : 0 < t)
    (hsupp : ∀ x, ∀ S ∈ (D x).support, (S.card : ℝ) ≤ t)
    (m : ℕ) {γ τ : ℝ} (hγ : 0 < γ) (hγτ : γ < τ) :
    unifProb A * unifProbPred (fun x ↦ τ ≤ distDSet (D x) x A ∧ IsSpread (D x) m γ) ≤
      Real.exp (-((τ - γ) ^ 2 * (m : ℝ)) / (4 * γ * t)) := by
  by_cases hA : A.Nonempty
  · by_cases hN : N = 0
    · subst hN
      have hzero : unifProbPred (fun x : Fin 0 → Bool ↦
          τ ≤ distDSet (D x) x A ∧ IsSpread (D x) m γ) = 0 := by
        classical
        rw [unifProbPred_eq_unifProb]
        have hemp : (Finset.univ.filter fun x : Fin 0 → Bool ↦
            τ ≤ distDSet (D x) x A ∧ IsSpread (D x) m γ) = ∅ := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          intro ⟨hdist, _⟩
          obtain ⟨y, hy⟩ := hA
          have hxy : x = y := Subsingleton.elim x y
          have hd0 : distDSet (D x) x A ≤ 0 :=
            (distDSet_le_distD (D x) x hy).trans (by simp [hxy])
          linarith
        rw [hemp, unifProb_empty]
      rw [hzero, mul_zero]
      exact (Real.exp_pos _).le
    · have hNpos : 0 < N := Nat.pos_of_ne_zero hN
      set thresh := Real.sqrt (((τ - γ) ^ 2 * (m : ℝ)) / (γ * t))
      have hthresh0 : 0 ≤ thresh := Real.sqrt_nonneg _
      have hsub : unifProbPred (fun x ↦ τ ≤ distDSet (D x) x A ∧ IsSpread (D x) m γ) ≤
          unifProbPred (fun x ↦ thresh ≤ talagrandDist x A) := by
        refine unifProbPred_mono fun x ⟨hdist, hspread⟩ ↦ ?_
        by_contra hlt
        push Not at hlt
        have hgreedy : ∀ j ≤ m, ∃ T : Finset (Fin N), T.card ≤ j ∧
            (j : ℝ) * (τ - γ) ^ 2 ≤ t * talagrandDist x A ^ 2 * hitProb (D x) T := by
          intro j
          induction j with
          | zero =>
            intro _
            refine ⟨∅, le_rfl, ?_⟩
            simp
          | succ j ih =>
            intro hj
            obtain ⟨T, hTcard, hTbound⟩ := ih (Nat.le_of_succ_le hj)
            have hTlt : hitProb (D x) T < γ :=
              isSpread_iff.mp hspread T (hTcard.trans (Nat.le_of_succ_le hj))
            have hd_kill : τ - γ ≤ distDSet (killOn (D x) T) x A := by
              have h1 := distDSet_killOn_ge_sub (D x) T x hA
              linarith
            obtain ⟨i, hi⟩ := exists_heavy_element_of_dist_mul hNpos (killOn (D x) T)
              (killOn_support_card_le ht.le (hsupp x) T) x A
            have hsq : (τ - γ) ^ 2 ≤ distDSet (killOn (D x) T) x A ^ 2 := by
              nlinarith
            refine ⟨insert i T, (Finset.card_insert_le i T).trans (Nat.succ_le_succ hTcard), ?_⟩
            rw [hitProb_insert_eq, mul_add, Nat.cast_succ, add_mul, one_mul]
            linarith
        obtain ⟨T, hTcard, hTbound⟩ := hgreedy m le_rfl
        have hTlt : hitProb (D x) T < γ := isSpread_iff.mp hspread T hTcard
        have htal_sq : talagrandDist x A ^ 2 < ((τ - γ) ^ 2 * (m : ℝ)) / (γ * t) := by
          have h1 : talagrandDist x A ^ 2 < thresh ^ 2 := by
            nlinarith [talagrandDist_nonneg x A]
          rwa [Real.sq_sqrt (by positivity)] at h1
        have hmul : t * talagrandDist x A ^ 2 * hitProb (D x) T < (m : ℝ) * (τ - γ) ^ 2 := by
          have h1 : t * talagrandDist x A ^ 2 * hitProb (D x) T ≤
              t * talagrandDist x A ^ 2 * γ :=
            mul_le_mul_of_nonneg_left hTlt.le (by positivity)
          have h2 : t * talagrandDist x A ^ 2 * γ <
              t * (((τ - γ) ^ 2 * (m : ℝ)) / (γ * t)) * γ := by
            have hγt : 0 < t * γ := mul_pos ht hγ
            nlinarith
          have h3 : t * (((τ - γ) ^ 2 * (m : ℝ)) / (γ * t)) * γ = (m : ℝ) * (τ - γ) ^ 2 := by
            field_simp [hγ.ne', ht.ne']
          linarith
        linarith
      calc unifProb A * unifProbPred (fun x ↦ τ ≤ distDSet (D x) x A ∧ IsSpread (D x) m γ)
          ≤ unifProb A * unifProbPred (fun x ↦ thresh ≤ talagrandDist x A) :=
            mul_le_mul_of_nonneg_left hsub (unifProb_nonneg A)
        _ ≤ Real.exp (-(thresh ^ 2) / 4) :=
            talagrand_convex_distance_inequality A hthresh0
        _ = Real.exp (-((τ - γ) ^ 2 * (m : ℝ)) / (4 * γ * t)) := by
            congr 1
            rw [Real.sq_sqrt (by positivity)]
            ring
  · have hA0 : unifProb A = 0 := by
      rw [Finset.not_nonempty_iff_eq_empty.mp hA, unifProb_empty]
    rw [hA0, zero_mul]
    exact (Real.exp_pos _).le

/-- Overview min-form of `lem:dist-to-hit` (`lem:dist-to-hit-overview`,
`technical-overview.tex:201-207`). -/
theorem dist_to_hit_min {N : ℕ} (A : Finset (Fin N → Bool))
    (D : (Fin N → Bool) → PMF (Finset (Fin N)))
    {t : ℝ} (ht : 0 < t)
    (hsupp : ∀ x, ∀ S ∈ (D x).support, (S.card : ℝ) ≤ t)
    (m : ℕ) {γ τ : ℝ} (hγ : 0 < γ) (hγτ : γ < τ) :
    min (unifProb A) (unifProbPred fun x ↦ τ ≤ distDSet (D x) x A) ≤
      Real.exp (-((τ - γ) ^ 2 * (m : ℝ)) / (8 * γ * t)) +
        unifProbPred (fun x ↦ IsHit (D x) m γ) := by
  set pGood := unifProbPred fun x ↦ τ ≤ distDSet (D x) x A ∧ IsSpread (D x) m γ
  set pBad := unifProbPred fun x ↦ IsHit (D x) m γ
  have hpGood0 : 0 ≤ pGood := unifProbPred_nonneg _
  have hpBad0 : 0 ≤ pBad := unifProbPred_nonneg _
  have hcover : unifProbPred (fun x ↦ τ ≤ distDSet (D x) x A) ≤ pGood + pBad := by
    refine (unifProbPred_mono fun x hx ↦ ?_).trans (unifProbPred_or_le _ _)
    by_cases h : IsHit (D x) m γ
    · exact Or.inr h
    · exact Or.inl ⟨hx, h⟩
  have hprod := dist_to_hit A D ht hsupp m hγ hγτ
  have hmin : min (unifProb A) pGood ≤
      Real.exp (-((τ - γ) ^ 2 * (m : ℝ)) / (8 * γ * t)) := by
    have hsq : (min (unifProb A) pGood) ^ 2 ≤
        Real.exp (-((τ - γ) ^ 2 * (m : ℝ)) / (4 * γ * t)) := by
      calc (min (unifProb A) pGood) ^ 2
          = min (unifProb A) pGood * min (unifProb A) pGood := sq _
        _ ≤ unifProb A * pGood :=
            mul_le_mul (min_le_left _ _) (min_le_right _ _)
              (le_min (unifProb_nonneg A) hpGood0) (unifProb_nonneg A)
        _ ≤ Real.exp (-((τ - γ) ^ 2 * (m : ℝ)) / (4 * γ * t)) := hprod
    have hexp : (Real.exp (-((τ - γ) ^ 2 * (m : ℝ)) / (8 * γ * t))) ^ 2 =
        Real.exp (-((τ - γ) ^ 2 * (m : ℝ)) / (4 * γ * t)) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    nlinarith [Real.exp_pos (-((τ - γ) ^ 2 * (m : ℝ)) / (8 * γ * t)),
      le_min (unifProb_nonneg A) hpGood0]
  have hmin2 : min (unifProb A) (pGood + pBad) ≤ min (unifProb A) pGood + pBad := by
    rcases le_total (unifProb A) pGood with h | h
    · rw [min_eq_left h, min_eq_left (by linarith)]
      linarith
    · rw [min_eq_right h]
      exact min_le_right _ _
  have h1 : min (unifProb A) (unifProbPred fun x ↦ τ ≤ distDSet (D x) x A) ≤
      min (unifProb A) (pGood + pBad) := min_le_min_left _ hcover
  linarith

/-! ### Elementary Series & Independence Propositions (`prop:exponential-sum`, `prop:ind-sum`) -/

/-- **Quadratic Cauchy–Schwarz bound** (`prop:exponential-sum`, `rsquared.tex:325-331`):
for nonnegative `p : Fin r → ℝ`,
`∑_{j} (r - j)^2 · p_j ≥ (6 / π^2) · (∑_j √(p_j))^2`. -/
theorem quadratic_weighted_sum_ge {r : ℕ} (p : Fin r → ℝ) (hp : ∀ j, 0 ≤ p j) :
    (6 / Real.pi ^ 2) * (∑ j : Fin r, Real.sqrt (p j)) ^ 2 ≤
      ∑ j : Fin r, ((r - (j : ℕ) : ℝ) ^ 2) * p j := by
  have hzeta : ∑ j : Fin r, ((r - (j : ℕ) : ℝ) ^ 2)⁻¹ ≤ Real.pi ^ 2 / 6 := by
    have hsum_le : ∑ j : Fin r, ((r - (j : ℕ) : ℝ) ^ 2)⁻¹ ≤
        ∑ k ∈ Finset.range (r + 1), (1 / (k : ℝ) ^ 2) := by
      have hinj : Function.Injective (fun j : Fin r ↦ r - j.val) := fun j₁ j₂ h ↦ by
        ext
        have h1 := j₁.isLt
        have h2 := j₂.isLt
        dsimp only at h
        omega
      have hmap : ∑ j : Fin r, ((r - (j : ℕ) : ℝ) ^ 2)⁻¹ =
          ∑ k ∈ Finset.univ.image (fun j : Fin r ↦ r - j.val), (1 / (k : ℝ) ^ 2) := by
        rw [Finset.sum_image (fun a _ b _ hab ↦ hinj hab)]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Nat.cast_sub j.isLt.le, one_div]
      rw [hmap]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦ by positivity
      intro k hk
      rw [Finset.mem_image] at hk
      obtain ⟨j, _, rfl⟩ := hk
      rw [Finset.mem_range]; omega
    have htsum : ∑ k ∈ Finset.range (r + 1), (1 / (k : ℝ) ^ 2) ≤
        ∑' k : ℕ, (1 / (k : ℝ) ^ 2) :=
      hasSum_zeta_two.summable.sum_le_tsum (Finset.range (r + 1)) fun k _ ↦ by positivity
    rw [hasSum_zeta_two.tsum_eq] at htsum
    exact hsum_le.trans htsum
  have hcs : (∑ j : Fin r, Real.sqrt (p j)) ^ 2 ≤
      (∑ j : Fin r, ((r - (j : ℕ) : ℝ) ^ 2)⁻¹) *
        (∑ j : Fin r, ((r - (j : ℕ) : ℝ) ^ 2) * p j) := by
    have hrew : ∑ j : Fin r, Real.sqrt (p j) =
        ∑ j : Fin r, Real.sqrt (((r - (j : ℕ) : ℝ) ^ 2)⁻¹) *
          Real.sqrt (((r - (j : ℕ) : ℝ) ^ 2) * p j) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hpos : (0 : ℝ) < (r - (j : ℕ) : ℝ) := by
        have : ((j : ℕ) : ℝ) < (r : ℝ) := Nat.cast_lt.mpr j.isLt
        linarith
      rw [← Real.sqrt_mul (by positivity), inv_mul_cancel_left₀ (by positivity)]
    rw [hrew]
    calc (∑ j : Fin r, Real.sqrt (((r - (j : ℕ) : ℝ) ^ 2)⁻¹) *
            Real.sqrt (((r - (j : ℕ) : ℝ) ^ 2) * p j)) ^ 2
        ≤ (∑ j : Fin r, Real.sqrt (((r - (j : ℕ) : ℝ) ^ 2)⁻¹) ^ 2) *
            (∑ j : Fin r, Real.sqrt (((r - (j : ℕ) : ℝ) ^ 2) * p j) ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
      _ = (∑ j : Fin r, ((r - (j : ℕ) : ℝ) ^ 2)⁻¹) *
            (∑ j : Fin r, ((r - (j : ℕ) : ℝ) ^ 2) * p j) := by
          congr 1
          · refine Finset.sum_congr rfl fun j _ ↦ Real.sq_sqrt (by positivity)
          · refine Finset.sum_congr rfl fun j _ ↦ Real.sq_sqrt (mul_nonneg (sq_nonneg _) (hp j))
  have hpi : 0 < Real.pi ^ 2 := by positivity
  calc (6 / Real.pi ^ 2) * (∑ j : Fin r, Real.sqrt (p j)) ^ 2
      ≤ (6 / Real.pi ^ 2) * ((Real.pi ^ 2 / 6) *
          ∑ j : Fin r, ((r - (j : ℕ) : ℝ) ^ 2) * p j) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact hcs.trans (mul_le_mul_of_nonneg_right hzeta
          (Finset.sum_nonneg fun j _ ↦ mul_nonneg (sq_nonneg _) (hp j)))
    _ = ∑ j : Fin r, ((r - (j : ℕ) : ℝ) ^ 2) * p j := by field_simp [hpi.ne']

/-- **Independent union lower bound** (`prop:ind-sum`, `rsquared.tex:341-347`):
for any probabilities `p_i ∈ [0, 1]`,
`1 - ∏_i (1 - p_i) ≥ (1 - e^{-1}) · min(1, ∑_i p_i)`. -/
theorem one_sub_prod_one_sub_ge {ι : Type*} (s : Finset ι) (p : ι → ℝ)
    (hp0 : ∀ i ∈ s, 0 ≤ p i) (hp1 : ∀ i ∈ s, p i ≤ 1) :
    (1 - Real.exp (-1)) * min 1 (∑ i ∈ s, p i) ≤ 1 - ∏ i ∈ s, (1 - p i) := by
  have hprod : ∏ i ∈ s, (1 - p i) ≤ Real.exp (-(∑ i ∈ s, p i)) := by
    calc ∏ i ∈ s, (1 - p i)
        ≤ ∏ i ∈ s, Real.exp (-(p i)) := by
          refine Finset.prod_le_prod₀ (fun i hi ↦ by linarith [hp1 i hi]) (fun i _ ↦ ?_)
          simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-(p i))
      _ = Real.exp (∑ i ∈ s, -(p i)) := (Real.exp_sum s _).symm
      _ = Real.exp (-(∑ i ∈ s, p i)) := by rw [Finset.sum_neg_distrib]
  set P := ∑ i ∈ s, p i
  have hP0 : 0 ≤ P := Finset.sum_nonneg hp0
  have hconc : (1 - Real.exp (-1)) * min 1 P ≤ 1 - Real.exp (-P) := by
    by_cases hP : 1 ≤ P
    · rw [min_eq_left hP, mul_one]
      linarith [Real.exp_le_exp.mpr (show -P ≤ -1 by linarith)]
    · push Not at hP
      rw [min_eq_right hP.le]
      have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-1 : ℝ))
        (show 0 ≤ 1 - P by linarith) hP0 (by ring : (1 - P) + P = 1)
      simp only [smul_eq_mul, mul_zero, zero_add, mul_neg, mul_one, Real.exp_zero] at hconv
      linarith
  linarith

/-- Concrete numeric constant check `(1 - e^{-1}) · (6 / π^2) ≥ 1 / 3` (`rsquared.tex:363`). -/
lemma one_sub_exp_neg_one_mul_six_div_pi_sq_ge :
    (1 : ℝ) / 3 ≤ (1 - Real.exp (-1)) * (6 / Real.pi ^ 2) := by
  have he : (2.718 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have hpi0 : 0 < Real.pi := Real.pi_pos
  have hexp_neg : Real.exp (-1) < 1 / 2.718 := by
    rw [Real.exp_neg, one_div]
    exact inv_strictAnti₀ (by norm_num) he
  have h6 : 6 / (3.15 : ℝ) ^ 2 < 6 / Real.pi ^ 2 :=
    div_lt_div_of_pos_left (by norm_num) (by positivity) (by nlinarith)
  have h1 : (1 - 1 / (2.718 : ℝ)) * (6 / (3.15 : ℝ) ^ 2) <
      (1 - Real.exp (-1)) * (6 / Real.pi ^ 2) :=
    mul_lt_mul' (by linarith) h6 (by positivity) (by linarith)
  linarith [show (1 : ℝ) / 3 ≤ (1 - 1 / (2.718 : ℝ)) * (6 / (3.15 : ℝ) ^ 2) by norm_num]

end Papers.arxiv_2608_19158
