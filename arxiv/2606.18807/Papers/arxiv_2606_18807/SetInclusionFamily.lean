module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tatiana Belova, Yuriy Dementiev, Danil
   Sagunov, "Learning Augmented Exact Exponential Algorithms", arXiv:2606.18807,
   https://arxiv.org/abs/2606.18807. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_18807.AnalyticBounds
public import Papers.arxiv_2606_18807.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deterministic Set-Inclusion Families and Classical Monotone Local Search

This module constructs `(n, k, t)`-set-inclusion families and proves both **Lemma 3**
(`lemma:universal-family`, Theorem 3.3 of Fomin–Gaspers–Lokshtanov–Saurabh [MLS],
`main.tex:766-773`) and **Theorem 1** (classical Monotone Local Search [MLS], `main.tex:393-395`)
unconditionally under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2606_18807.greedySetInclusionFamily`: deterministic greedy `(n, k, t)`-set-
  inclusion family of cardinality at most `(C(n, t) / C(k, t)) * (n + 1)`.
* `Papers.arxiv_2606_18807.blockSetInclusionFamily` and
  `Papers.arxiv_2606_18807.blockSetInclusionFamilySteps`: block-decomposed deterministic
  `(n, k, t)`-set-inclusion family (block size `⌊√n⌋`) and its explicit construction step count.
* `Papers.arxiv_2606_18807.subexpSizeExp` and `Papers.arxiv_2606_18807.subexpTimeExp`:
  explicit `o(n)` exponent functions bounding the size and construction-time overhead of
  `blockSetInclusionFamily`.
* `Papers.arxiv_2606_18807.classicalMlsOptimalT` and
  `Papers.arxiv_2606_18807.classicalMlsSubset`:
  classical Monotone Local Search algorithm (deterministic via `blockSetInclusionFamily`, plus
  randomized sampling success-probability and runtime bounds).

## Main results

* `Papers.arxiv_2606_18807.greedySetInclusionFamily_spec`: exact covering and
  `(C(n, t) / C(k, t)) * (n + 1)` cardinality bound for the greedy family.
* `Papers.arxiv_2606_18807.blockSetInclusionFamily_spec`,
  `Papers.arxiv_2606_18807.subexpSizeExp_div_tendsto_zero`, and
  `Papers.arxiv_2606_18807.subexpTimeExp_div_tendsto_zero`: **Lemma 3**
  (`lemma:universal-family`, `main.tex:766-773`).
* `Papers.arxiv_2606_18807.classical_mls_randomized_theorem` and
  `Papers.arxiv_2606_18807.classicalMlsSubset_spec`: **Theorem 1** (`\citealt{MLS}`,
  `main.tex:393-395`), proving that a `c^k * poly(n)`-time $\Phi$-`Extension` solver yields a
  randomized `(2 - 1/c)^n * 2(n+1)^2 * poly(n)`-time algorithm with success probability
  `≥ 1 - e⁻¹`, as well as a deterministic `(2 - 1/c)^n * 2^{o(n)} * poly(n)`-time algorithm.
-/

public section

namespace Papers.arxiv_2606_18807

/-! ### 1. Binomial Quotient Identity -/

section BinomialIdentity

/-- Fundamental binomial identity `C(n, t) / C(k, t) = C(n, k) / C(n - t, k - t)` for
`t ≤ k ≤ n` (`main.tex:1102`). -/
theorem choose_div_choose_eq {n k t : ℕ} (htk : t ≤ k) (hkn : k ≤ n) :
    (n.choose t : ℝ) / (k.choose t : ℝ) =
      (n.choose k : ℝ) / ((n - t).choose (k - t) : ℝ) := by
  have hkt : (0 : ℝ) < (k.choose t : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos htk)
  have hnt : (0 : ℝ) < ((n - t).choose (k - t) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (Nat.sub_le_sub_right hkn t))
  rw [div_eq_div_iff hkt.ne' hnt.ne']
  have hnat : n.choose t * (n - t).choose (k - t) = n.choose k * k.choose t :=
    (Nat.choose_mul htk).symm
  exact_mod_cast hnat

end BinomialIdentity

/-! ### 2. Greedy Set-Inclusion Family -/

section GreedyFamily

private lemma powersetCard_univ_nonempty {n t : ℕ} (htn : t ≤ n) :
    ((Finset.univ : Finset (Fin n)).powersetCard t).Nonempty := by
  rw [← Finset.card_pos, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  exact Nat.choose_pos htn

/-- One greedy step: select a `t`-subset of `Fin n` maximizing the number of sets in `R`
containing it. -/
private noncomputable def greedyStep (n t : ℕ) (R : Finset (Finset (Fin n))) : Finset (Fin n) :=
  if h : t ≤ n then
    Classical.choose (Finset.exists_max_image ((Finset.univ : Finset (Fin n)).powersetCard t)
      (fun X ↦ (R.filter fun S ↦ X ⊆ S).card) (powersetCard_univ_nonempty h))
  else
    ∅

private lemma greedyStep_mem_and_max {n t : ℕ} (htn : t ≤ n) (R : Finset (Finset (Fin n))) :
    greedyStep n t R ∈ (Finset.univ : Finset (Fin n)).powersetCard t ∧
      ∀ X ∈ (Finset.univ : Finset (Fin n)).powersetCard t,
        (R.filter fun S ↦ X ⊆ S).card ≤ (R.filter fun S ↦ greedyStep n t R ⊆ S).card := by
  have hdef : greedyStep n t R =
      Classical.choose (Finset.exists_max_image ((Finset.univ : Finset (Fin n)).powersetCard t)
        (fun X ↦ (R.filter fun S ↦ X ⊆ S).card) (powersetCard_univ_nonempty htn)) := by
    unfold greedyStep
    simp only [htn, ↓reduceDIte]
  rw [hdef]
  exact Classical.choose_spec
    (Finset.exists_max_image ((Finset.univ : Finset (Fin n)).powersetCard t)
      (fun X ↦ (R.filter fun S ↦ X ⊆ S).card) (powersetCard_univ_nonempty htn))

/-- Double-counting guarantee: one greedy step shrinks the uncovered family `R` of `k`-subsets
by a factor at most `1 - C(k, t) / C(n, t)`. -/
private lemma greedyStep_shrink {n k t : ℕ} (htk : t ≤ k) (hkn : k ≤ n)
    {R : Finset (Finset (Fin n))} (hR : ∀ S ∈ R, S.card = k) :
    ((R.filter fun S ↦ ¬ greedyStep n t R ⊆ S).card : ℝ) ≤
      (1 - (k.choose t : ℝ) / (n.choose t : ℝ)) * (R.card : ℝ) := by
  have htn : t ≤ n := htk.trans hkn
  obtain ⟨_, hmax⟩ := greedyStep_mem_and_max htn R
  set U : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard t
  -- Double count `{(X, S) ∈ U × R | X ⊆ S}`.
  have hdouble :
      ∑ X ∈ U, (R.filter fun S ↦ X ⊆ S).card = R.card * k.choose t := by
    calc ∑ X ∈ U, (R.filter fun S ↦ X ⊆ S).card
        = ∑ X ∈ U, ∑ S ∈ R, if X ⊆ S then 1 else 0 := by
          refine Finset.sum_congr rfl fun X _ ↦ ?_
          rw [Finset.card_filter]
      _ = ∑ S ∈ R, ∑ X ∈ U, if X ⊆ S then 1 else 0 := Finset.sum_comm
      _ = ∑ S ∈ R, (S.powersetCard t).card := by
          refine Finset.sum_congr rfl fun S _ ↦ ?_
          rw [← Finset.card_filter]
          congr 1
          ext X
          simp only [U, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
          tauto
      _ = ∑ S ∈ R, k.choose t := by
          refine Finset.sum_congr rfl fun S hS ↦ ?_
          rw [Finset.card_powersetCard, hR S hS]
      _ = R.card * k.choose t := by
          rw [Finset.sum_const, smul_eq_mul]
  have hsum_le :
      ∑ X ∈ U, (R.filter fun S ↦ X ⊆ S).card ≤
        n.choose t * (R.filter fun S ↦ greedyStep n t R ⊆ S).card := by
    calc ∑ X ∈ U, (R.filter fun S ↦ X ⊆ S).card
        ≤ ∑ _X ∈ U, (R.filter fun S ↦ greedyStep n t R ⊆ S).card :=
          Finset.sum_le_sum fun X hX ↦ hmax X hX
      _ = U.card * (R.filter fun S ↦ greedyStep n t R ⊆ S).card := by
          rw [Finset.sum_const, smul_eq_mul]
      _ = n.choose t * (R.filter fun S ↦ greedyStep n t R ⊆ S).card := by
          simp [U, Finset.card_powersetCard, Fintype.card_fin]
  have hcov_nat : R.card * k.choose t ≤
      n.choose t * (R.filter fun S ↦ greedyStep n t R ⊆ S).card := by
    linarith
  have hch_nt : (0 : ℝ) < (n.choose t : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos htn)
  have hcov : ((k.choose t : ℝ) / (n.choose t : ℝ)) * (R.card : ℝ) ≤
      ((R.filter fun S ↦ greedyStep n t R ⊆ S).card : ℝ) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hch_nt]
    have hcast : (R.card : ℝ) * (k.choose t : ℝ) ≤
        (n.choose t : ℝ) * ((R.filter fun S ↦ greedyStep n t R ⊆ S).card : ℝ) := by
      exact_mod_cast hcov_nat
    linarith
  have hpart :
      ((R.filter fun S ↦ greedyStep n t R ⊆ S).card : ℝ) +
        ((R.filter fun S ↦ ¬ greedyStep n t R ⊆ S).card : ℝ) = (R.card : ℝ) := by
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := R)
      (p := fun S ↦ greedyStep n t R ⊆ S)
  linarith

/-- Recursive greedy cover taking at most `m` steps. -/
private noncomputable def greedyRec (n t : ℕ) :
    ℕ → Finset (Finset (Fin n)) → Finset (Finset (Fin n))
  | 0, _ => ∅
  | m + 1, R =>
    if R = ∅ then ∅
    else
      let X := greedyStep n t R
      insert X (greedyRec n t m (R.filter fun S ↦ ¬ X ⊆ S))

private lemma greedyRec_spec {n k t : ℕ} (htk : t ≤ k) (hkn : k ≤ n) (m : ℕ) :
    ∀ R : Finset (Finset (Fin n)), (∀ S ∈ R, S.card = k) →
      (∀ X ∈ greedyRec n t m R, X.card = t) ∧
      (greedyRec n t m R).card ≤ m ∧
      ((R.filter fun S ↦ ∀ X ∈ greedyRec n t m R, ¬ X ⊆ S).card : ℝ) ≤
        (1 - (k.choose t : ℝ) / (n.choose t : ℝ)) ^ m * (R.card : ℝ) := by
  induction m with
  | zero =>
    intro R _
    simp [greedyRec]
  | succ m ih =>
    intro R hR
    by_cases hRe : R = ∅
    · subst hRe
      simp [greedyRec]
    · have htn : t ≤ n := htk.trans hkn
      set X := greedyStep n t R
      set R' := R.filter fun S ↦ ¬ X ⊆ S
      have hR' : ∀ S ∈ R', S.card = k := fun S hS ↦ hR S (Finset.mem_filter.mp hS).1
      obtain ⟨hcard_ih, hlen_ih, hrem_ih⟩ := ih R' hR'
      have hXcard : X.card = t := (Finset.mem_powersetCard.mp (greedyStep_mem_and_max htn R).1).2
      have hrec_eq : greedyRec n t (m + 1) R = insert X (greedyRec n t m R') := by
        simp [greedyRec, hRe, X, R']
      rw [hrec_eq]
      refine ⟨?_, ?_, ?_⟩
      · intro Y hY
        rcases Finset.mem_insert.mp hY with rfl | hY'
        · exact hXcard
        · exact hcard_ih Y hY'
      · exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ hlen_ih)
      · have hfilt_eq :
            (R.filter fun S ↦ ∀ Y ∈ insert X (greedyRec n t m R'), ¬ Y ⊆ S) =
              R'.filter fun S ↦ ∀ Y ∈ greedyRec n t m R', ¬ Y ⊆ S := by
          ext S
          simp only [R', Finset.mem_filter, Finset.mem_insert, forall_eq_or_imp]
          tauto
        rw [hfilt_eq]
        have hshrink := greedyStep_shrink htk hkn hR
        have h1mp_nonneg : 0 ≤ 1 - (k.choose t : ℝ) / (n.choose t : ℝ) := by
          rw [sub_nonneg, div_le_one (Nat.cast_pos.mpr (Nat.choose_pos htn))]
          exact_mod_cast Nat.choose_le_choose t hkn
        calc ((R'.filter fun S ↦ ∀ Y ∈ greedyRec n t m R', ¬ Y ⊆ S).card : ℝ)
            ≤ (1 - (k.choose t : ℝ) / (n.choose t : ℝ)) ^ m * (R'.card : ℝ) := hrem_ih
          _ ≤ (1 - (k.choose t : ℝ) / (n.choose t : ℝ)) ^ m *
                ((1 - (k.choose t : ℝ) / (n.choose t : ℝ)) * (R.card : ℝ)) :=
              mul_le_mul_of_nonneg_left hshrink (pow_nonneg h1mp_nonneg m)
          _ = (1 - (k.choose t : ℝ) / (n.choose t : ℝ)) ^ (m + 1) * (R.card : ℝ) := by
              rw [pow_succ]
              ring

/-- Number of greedy iterations sufficient to cover all `k`-subsets of `Fin n`:
`⌊(C(n, t) / C(k, t)) * (n * ln 2)⌋ + 1`. -/
private noncomputable def greedyStepsBound (n k t : ℕ) : ℕ :=
  Nat.floor ((n.choose t : ℝ) / (k.choose t : ℝ) * ((n : ℝ) * Real.log 2)) + 1

/-- Deterministic greedy `(n, k, t)`-set-inclusion family. -/
noncomputable def greedySetInclusionFamily (n k t : ℕ) : Finset (Finset (Fin n)) :=
  greedyRec n t (greedyStepsBound n k t) ((Finset.univ : Finset (Fin n)).powersetCard k)

/-- **Greedy `(n, k, t)`-set-inclusion family theorem**: for `t ≤ k ≤ n`,
`greedySetInclusionFamily n k t` is an `(n, k, t)`-set-inclusion family of cardinality at most
`(C(n, t) / C(k, t)) * (n + 1)`. -/
theorem greedySetInclusionFamily_spec {n k t : ℕ} (htk : t ≤ k) (hkn : k ≤ n) :
    IsSetInclusionFamily n k t (greedySetInclusionFamily n k t) ∧
      ((greedySetInclusionFamily n k t).card : ℝ) ≤
        ((n.choose t : ℝ) / (k.choose t : ℝ)) * ((n : ℝ) + 1) := by
  have htn : t ≤ n := htk.trans hkn
  set M := greedyStepsBound n k t
  set R0 : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard k
  have hR0 : ∀ S ∈ R0, S.card = k := fun S hS ↦ (Finset.mem_powersetCard.mp hS).2
  obtain ⟨hcards, hlen, hrem⟩ := greedyRec_spec htk hkn M R0 hR0
  have hkt_pos : (0 : ℝ) < (k.choose t : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos htk)
  have hnt_pos : (0 : ℝ) < (n.choose t : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos htn)
  set p : ℝ := (k.choose t : ℝ) / (n.choose t : ℝ)
  have hp_pos : 0 < p := div_pos hkt_pos hnt_pos
  have hp_le1 : p ≤ 1 := by
    simp only [p]
    rw [div_le_one hnt_pos]
    exact_mod_cast Nat.choose_le_choose t hkn
  -- Show remaining uncovered set has cardinality `< 1`, hence `= 0`.
  have hM_gt : ((n.choose t : ℝ) / (k.choose t : ℝ)) * ((n : ℝ) * Real.log 2) < M := by
    simp only [M, greedyStepsBound]
    have := Nat.lt_floor_add_one ((n.choose t : ℝ) / (k.choose t : ℝ) * ((n : ℝ) * Real.log 2))
    exact_mod_cast this
  have hMp_gt : (n : ℝ) * Real.log 2 < (M : ℝ) * p := by
    have hmul := mul_lt_mul_of_pos_right hM_gt hp_pos
    have hsimp : ((n.choose t : ℝ) / (k.choose t : ℝ)) * ((n : ℝ) * Real.log 2) * p =
        (n : ℝ) * Real.log 2 := by
      simp only [p]
      field_simp [hkt_pos.ne', hnt_pos.ne']
    linarith
  have h1mp_le_exp : 1 - p ≤ Real.exp (-p) := by linarith [Real.add_one_le_exp (-p)]
  have hpow_le_exp : (1 - p) ^ M ≤ Real.exp (-((M : ℝ) * p)) := by
    calc (1 - p) ^ M
        ≤ (Real.exp (-p)) ^ M := pow_le_pow_left₀ (by linarith) h1mp_le_exp M
      _ = Real.exp ((M : ℝ) * (-p)) := (Real.exp_nat_mul (-p) M).symm
      _ = Real.exp (-((M : ℝ) * p)) := by ring_nf
  have hR0_le : (R0.card : ℝ) ≤ (2 : ℝ) ^ n := by
    have hcard : R0.card = n.choose k := by
      simp [R0, Finset.card_powersetCard, Fintype.card_fin]
    rw [hcard]
    have hsum := Nat.sum_range_choose n
    have hle : n.choose k ≤ 2 ^ n := by
      rw [← hsum]
      exact Finset.single_le_sum (f := fun j ↦ n.choose j) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hkn))
    exact_mod_cast hle
  have h2pow_eq : (2 : ℝ) ^ n = Real.exp ((n : ℝ) * Real.log 2) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
  have hrem_lt_one :
      ((R0.filter fun S ↦ ∀ X ∈ greedySetInclusionFamily n k t, ¬ X ⊆ S).card : ℝ) < 1 := by
    calc ((R0.filter fun S ↦ ∀ X ∈ greedySetInclusionFamily n k t, ¬ X ⊆ S).card : ℝ)
        ≤ (1 - p) ^ M * (R0.card : ℝ) := hrem
      _ ≤ Real.exp (-((M : ℝ) * p)) * (2 : ℝ) ^ n :=
          mul_le_mul hpow_le_exp hR0_le (Nat.cast_nonneg _) (Real.exp_pos _).le
      _ < Real.exp (-((n : ℝ) * Real.log 2)) * Real.exp ((n : ℝ) * Real.log 2) := by
          rw [h2pow_eq]
          exact mul_lt_mul_of_pos_right (Real.exp_lt_exp.mpr (by linarith)) (Real.exp_pos _)
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hrem_zero :
      (R0.filter fun S ↦ ∀ X ∈ greedySetInclusionFamily n k t, ¬ X ⊆ S).card = 0 := by
    have hnat : (R0.filter fun S ↦ ∀ X ∈ greedySetInclusionFamily n k t, ¬ X ⊆ S).card < 1 := by
      exact_mod_cast hrem_lt_one
    omega
  refine ⟨⟨hcards, ?_⟩, ?_⟩
  · intro T hT
    have hT_mem : T ∈ R0 := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ T, hT⟩
    by_contra hno
    push Not at hno
    have hmem_filt : T ∈ R0.filter fun S ↦ ∀ X ∈ greedySetInclusionFamily n k t, ¬ X ⊆ S :=
      Finset.mem_filter.mpr ⟨hT_mem, hno⟩
    have hpos : 0 < (R0.filter fun S ↦ ∀ X ∈ greedySetInclusionFamily n k t, ¬ X ⊆ S).card :=
      Finset.card_pos.mpr ⟨T, hmem_filt⟩
    omega
  · have hratio_ge1 : 1 ≤ (n.choose t : ℝ) / (k.choose t : ℝ) := by
      rw [one_le_div hkt_pos]
      exact_mod_cast Nat.choose_le_choose t hkn
    have hlog2_le1 : Real.log 2 ≤ 1 := by
      have := Real.log_two_lt_d9
      linarith
    have hM_le : (M : ℝ) ≤ ((n.choose t : ℝ) / (k.choose t : ℝ)) * ((n : ℝ) + 1) := by
      simp only [M, greedyStepsBound]
      push_cast
      have hfl : (Nat.floor ((n.choose t : ℝ) / (k.choose t : ℝ) * ((n : ℝ) * Real.log 2)) : ℝ) ≤
          (n.choose t : ℝ) / (k.choose t : ℝ) * ((n : ℝ) * Real.log 2) :=
        Nat.floor_le (by positivity)
      have hmul_n : (n : ℝ) * Real.log 2 ≤ (n : ℝ) := by
        nlinarith [Nat.cast_nonneg (α := ℝ) n]
      nlinarith
    exact (Nat.cast_le.mpr hlen).trans hM_le

end GreedyFamily

/-! ### 3. Block-Decomposed Deterministic Family (Lemma 3 / Theorem 3.3 of [MLS]) -/

section BlockFamily

/-- Multivariate Vandermonde identity on `Fin r`: for any `b : Fin r → ℕ` and `t : ℕ`,
`∑_{tv : ∀ i, tv i ≤ b i, ∑ tv = t} ∏ i, C(b i, tv i) = C(∑ i, b i, t)`. -/
private lemma sum_prod_choose_eq_choose_sum :
    ∀ {r : ℕ} (b : Fin r → ℕ) (t : ℕ),
      ∑ tv ∈ (Fintype.piFinset fun i : Fin r ↦ Finset.range (b i + 1)).filter
          (fun tv ↦ ∑ i, tv i = t),
        ∏ i : Fin r, (b i).choose (tv i) = (∑ i : Fin r, b i).choose t
  | 0, b, t => by
    simp only [Finset.univ_eq_empty, Finset.sum_empty, Finset.prod_empty]
    cases t with
    | zero =>
      simp
    | succ t =>
      simp
  | r + 1, b, t => by
    let b' : Fin r → ℕ := fun i ↦ b i.succ
    rw [Fin.sum_univ_succ, Nat.add_choose_eq]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun x y ↦ (b 0).choose x * (∑ i, b' i).choose y)]
    -- Partition the LHS by the value `x = tv 0 ∈ Finset.range (t + 1)`.
    let F : Finset (Fin (r + 1) → ℕ) :=
      (Fintype.piFinset fun i : Fin (r + 1) ↦ Finset.range (b i + 1)).filter
        (fun tv ↦ ∑ i, tv i = t)
    have hpart :
        ∑ tv ∈ F, ∏ i : Fin (r + 1), (b i).choose (tv i) =
          ∑ x ∈ Finset.range (t + 1),
            ∑ tv ∈ F.filter (fun tv ↦ tv 0 = x), ∏ i : Fin (r + 1), (b i).choose (tv i) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun tv : Fin (r + 1) → ℕ ↦ tv 0)]
      intro tv htv
      have hsum : ∑ i, tv i = t := (Finset.mem_filter.mp htv).2
      rw [Fin.sum_univ_succ] at hsum
      exact Finset.mem_range.mpr (by omega)
    rw [hpart]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hxt : x ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
    by_cases hxb : x ≤ b 0
    · let G : Finset (Fin r → ℕ) :=
        (Fintype.piFinset fun i : Fin r ↦ Finset.range (b' i + 1)).filter
          (fun tv' ↦ ∑ i, tv' i = t - x)
      have hbij :
          ∑ tv ∈ F.filter (fun tv ↦ tv 0 = x), ∏ i : Fin (r + 1), (b i).choose (tv i) =
            ∑ tv' ∈ G, (b 0).choose x * ∏ i : Fin r, (b' i).choose (tv' i) := by
        refine Finset.sum_nbij (fun tv i ↦ tv i.succ) ?_ ?_ ?_ ?_
        · intro tv htv
          rw [Finset.mem_filter] at htv
          rcases htv with ⟨htvF, htv0⟩
          rw [Finset.mem_filter] at htvF
          rcases htvF with ⟨htvPi, hsum⟩
          rw [Finset.mem_filter]
          refine ⟨Fintype.mem_piFinset.mpr fun i ↦ Fintype.mem_piFinset.mp htvPi i.succ, ?_⟩
          rw [Fin.sum_univ_succ, htv0] at hsum
          dsimp only
          omega
        · intro tv₁ h₁ tv₂ h₂ heq
          funext i
          refine Fin.cases ?_ (fun j ↦ congrFun heq j) i
          rw [(Finset.mem_filter.mp h₁).2, (Finset.mem_filter.mp h₂).2]
        · intro tv' htv'
          simp only [Finset.mem_coe, G, Finset.mem_filter] at htv'
          rcases htv' with ⟨htv'Pi, hsum'⟩
          refine ⟨Fin.cons x tv', ?_, ?_⟩
          · rw [Finset.mem_coe, Finset.mem_filter]
            refine ⟨Finset.mem_filter.mpr ⟨?_, ?_⟩, rfl⟩
            · refine Fintype.mem_piFinset.mpr fun i ↦ Fin.cases ?_ ?_ i
              · exact Finset.mem_range.mpr (Nat.lt_succ_of_le hxb)
              · intro j
                exact Fintype.mem_piFinset.mp htv'Pi j
            · rw [Fin.sum_univ_succ]
              simp only [Fin.cons_zero, Fin.cons_succ]
              omega
          · funext j
            simp
        · intro tv htv
          rw [Fin.prod_univ_succ, (Finset.mem_filter.mp htv).2]
      rw [hbij, ← Finset.mul_sum, sum_prod_choose_eq_choose_sum b' (t - x)]
    · have hch0 : (b 0).choose x = 0 := Nat.choose_eq_zero_of_lt (by omega)
      rw [hch0, zero_mul]
      refine Finset.sum_eq_zero fun tv htv ↦ ?_
      exfalso
      have htv0 : tv 0 = x := (Finset.mem_filter.mp htv).2
      have htvPi := (Finset.mem_filter.mp (Finset.mem_filter.mp htv).1).1
      have hmem0 := Fintype.mem_piFinset.mp htvPi 0
      rw [htv0, Finset.mem_range] at hmem0
      omega

/-- Product of binomial coefficients is at most the binomial coefficient of the sums:
`∏ i, C(b i, tv i) ≤ C(∑ i, b i, ∑ i, tv i)`. -/
private lemma prod_choose_le_choose_sum {r : ℕ} (b tv : Fin r → ℕ) :
    ∏ i : Fin r, (b i).choose (tv i) ≤ (∑ i : Fin r, b i).choose (∑ i : Fin r, tv i) := by
  by_cases hle : ∀ i, tv i ≤ b i
  · rw [← sum_prod_choose_eq_choose_sum b (∑ i, tv i)]
    refine Finset.single_le_sum (f := fun tv' : Fin r → ℕ ↦ ∏ i : Fin r, (b i).choose (tv' i))
      (fun _ _ ↦ Nat.zero_le _) ?_
    rw [Finset.mem_filter]
    exact ⟨Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (hle i)), rfl⟩
  · push Not at hle
    obtain ⟨i₀, hi₀⟩ := hle
    have hzero : ∏ i : Fin r, (b i).choose (tv i) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i₀) (Nat.choose_eq_zero_of_lt hi₀)
    rw [hzero]
    exact Nat.zero_le _

/-- Block size `B(n) = max 1 ⌊√n⌋` for the block-decomposed set-inclusion family. -/
def blockSize (n : ℕ) : ℕ := max 1 (Nat.sqrt n)

/-- Number of blocks `r(n) = ⌈n / B(n)⌉` for `n ≥ 1` (and `0` for `n = 0`). -/
def numBlocks (n : ℕ) : ℕ := (n + blockSize n - 1) / blockSize n

private lemma blockSize_pos (n : ℕ) : 0 < blockSize n :=
  lt_of_lt_of_le Nat.one_pos (le_max_left 1 _)

private lemma numBlocks_le_sqrt_add_two (n : ℕ) : numBlocks n ≤ Nat.sqrt n + 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [numBlocks, blockSize]
  · have hs : 1 ≤ Nat.sqrt n := Nat.sqrt_pos.mpr hn
    have hB : blockSize n = Nat.sqrt n := by
      simp [blockSize, hs]
    have hlt : n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := Nat.lt_succ_sqrt n
    have hnum : n + Nat.sqrt n - 1 < Nat.sqrt n * (Nat.sqrt n + 3) := by
      have h1 : (Nat.sqrt n + 1) * (Nat.sqrt n + 1) =
          Nat.sqrt n * Nat.sqrt n + 2 * Nat.sqrt n + 1 := by ring
      have h2 : Nat.sqrt n * (Nat.sqrt n + 3) = Nat.sqrt n * Nat.sqrt n + 3 * Nat.sqrt n := by ring
      omega
    rw [numBlocks, hB]
    have hdiv := Nat.div_lt_of_lt_mul hnum
    omega

/-- Block `i` of `Fin n`: elements `x` with `x.val / blockSize n = i.val`. -/
private def blockSet (n : ℕ) (i : Fin (numBlocks n)) : Finset (Fin n) :=
  Finset.univ.filter fun x : Fin n ↦ x.val / blockSize n = i.val

private lemma blockSet_disjoint (n : ℕ) :
    Pairwise fun i j : Fin (numBlocks n) ↦ Disjoint (blockSet n i) (blockSet n j) := by
  intro i j hij
  rw [Finset.disjoint_left]
  intro x hxi hxj
  simp only [blockSet, Finset.mem_filter, Finset.mem_univ, true_and] at hxi hxj
  exact hij (Fin.ext (hxi.symm.trans hxj))

private lemma blockSet_biUnion_eq_univ (n : ℕ) :
    Finset.univ.biUnion (blockSet n) = (Finset.univ : Finset (Fin n)) := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, blockSet, Finset.mem_filter, iff_true]
  have hB : 0 < blockSize n := blockSize_pos n
  have hlt : x.val / blockSize n < numBlocks n := by
    rw [numBlocks]
    have hx : x.val < n := x.isLt
    have h1 : x.val + 1 ≤ n := hx
    have h2 : x.val / blockSize n * blockSize n + blockSize n ≤ n + blockSize n - 1 := by
      have hdiv := Nat.div_mul_le_self x.val (blockSize n)
      omega
    have h3 : (x.val / blockSize n + 1) * blockSize n ≤ n + blockSize n - 1 := by linarith
    exact Nat.lt_of_succ_le ((Nat.le_div_iff_mul_le hB).mpr h3)
  exact ⟨⟨x.val / blockSize n, hlt⟩, rfl⟩

private lemma blockSet_card_le (n : ℕ) (i : Fin (numBlocks n)) :
    (blockSet n i).card ≤ blockSize n := by
  let f : Fin n → ℕ := fun x ↦ x.val % blockSize n
  have hinj : Set.InjOn f (blockSet n i) := by
    intro x hx y hy hxy
    simp only [Finset.mem_coe, blockSet, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    apply Fin.ext
    have hx_eq := (Nat.div_add_mod x.val (blockSize n)).symm
    have hy_eq := (Nat.div_add_mod y.val (blockSize n)).symm
    rw [hx] at hx_eq
    rw [hy] at hy_eq
    dsimp only [f] at hxy
    omega
  have himg : (blockSet n i).image f ⊆ Finset.range (blockSize n) := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨x, _, rfl⟩
    exact Finset.mem_range.mpr (Nat.mod_lt x.val (blockSize_pos n))
  calc (blockSet n i).card
      = ((blockSet n i).image f).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range (blockSize n)).card := Finset.card_le_card himg
    _ = blockSize n := Finset.card_range _

private lemma sum_blockSet_card (n : ℕ) :
    ∑ i : Fin (numBlocks n), (blockSet n i).card = n := by
  rw [← Finset.card_biUnion (fun i _ j _ hij ↦ blockSet_disjoint n hij),
    blockSet_biUnion_eq_univ, Finset.card_univ, Fintype.card_fin]

/-- Valid compositions `kv : Fin r → ℕ` bounded pointwise by `b` and summing to `k`. -/
private def validComps {r : ℕ} (b : Fin r → ℕ) (k : ℕ) : Finset (Fin r → ℕ) :=
  (Fintype.piFinset fun i : Fin r ↦ Finset.range (b i + 1)).filter fun kv ↦ ∑ i, kv i = k

private lemma card_validComps_le {r : ℕ} (b : Fin r → ℕ) {B : ℕ} (hb : ∀ i, b i ≤ B) (k : ℕ) :
    (validComps b k).card ≤ (B + 1) ^ r := by
  calc (validComps b k).card
      ≤ (Fintype.piFinset fun i : Fin r ↦ Finset.range (b i + 1)).card :=
        Finset.card_filter_le _ _
    _ = ∏ i : Fin r, (b i + 1) := by simp [Fintype.card_piFinset]
    _ ≤ ∏ _i : Fin r, (B + 1) := Finset.prod_le_prod fun i _ ↦ Nat.succ_le_succ (hb i)
    _ = (B + 1) ^ r := by simp

/-- Transport a family of subsets of `Fin (A.card)` onto subsets of `A : Finset (Fin n)`. -/
private noncomputable def transportFamily {n : ℕ} (A : Finset (Fin n))
    (S : Finset (Finset (Fin A.card))) : Finset (Finset (Fin n)) :=
  let e : Fin A.card ≃ A := (Fintype.equivFinOfCardEq (Fintype.card_coe A)).symm
  S.image fun X ↦ X.image fun j ↦ (e j).1

private lemma transportFamily_spec {n k t : ℕ} (A : Finset (Fin n))
    {S : Finset (Finset (Fin A.card))} (hS : IsSetInclusionFamily A.card k t S) :
    (∀ X ∈ transportFamily A S, X ⊆ A ∧ X.card = t) ∧
      (∀ T ⊆ A, T.card = k → ∃ X ∈ transportFamily A S, X ⊆ T) ∧
      (transportFamily A S).card ≤ S.card := by
  let e : Fin A.card ≃ A := (Fintype.equivFinOfCardEq (Fintype.card_coe A)).symm
  have hinj : Function.Injective (fun j : Fin A.card ↦ (e j).1) :=
    fun _ _ h ↦ e.injective (Subtype.ext h)
  refine ⟨?_, ?_, Finset.card_image_le⟩
  · intro X hX
    rcases Finset.mem_image.mp hX with ⟨X0, hX0, rfl⟩
    refine ⟨?_, ?_⟩
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
      exact (e j).2
    · rw [Finset.card_image_of_injective _ hinj]
      exact hS.card_eq X0 hX0
  · intro T hTA hTcard
    let T0 : Finset (Fin A.card) := Finset.univ.filter fun j ↦ (e j).1 ∈ T
    have hT0_img : T0.image (fun j ↦ (e j).1) = T := by
      ext x
      simp only [T0, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨j, hj, rfl⟩; exact hj
      · intro hx
        refine ⟨e.symm ⟨x, hTA hx⟩, ?_, ?_⟩ <;> simp [hx]
    have hT0_card : T0.card = k := by
      rw [← Finset.card_image_of_injective T0 hinj, hT0_img, hTcard]
    obtain ⟨X0, hX0_mem, hX0_sub⟩ := hS.exists_subset T0 hT0_card
    refine ⟨X0.image (fun j ↦ (e j).1), Finset.mem_image_of_mem _ hX0_mem, ?_⟩
    rw [← hT0_img]
    exact Finset.image_subset_image hX0_sub

/-- Optimal `t`-composition `tv*` maximizing `∏ i, C(kv i, tv i)` over `validComps kv t`. -/
private noncomputable def bestTComp {r : ℕ} (kv : Fin r → ℕ) (t : ℕ) : Fin r → ℕ :=
  if h : (validComps kv t).Nonempty then
    Classical.choose (Finset.exists_max_image (validComps kv t)
      (fun tv ↦ ∏ i : Fin r, (kv i).choose (tv i)) h)
  else
    fun _ ↦ 0

private lemma bestTComp_spec {r : ℕ} (kv : Fin r → ℕ) {B t : ℕ}
    (hkv : ∀ i, kv i ≤ B) (ht : t ≤ ∑ i, kv i) :
    bestTComp kv t ∈ validComps kv t ∧
      (((∑ i, kv i).choose t : ℝ) / ((B + 1 : ℝ) ^ r)) ≤
        (∏ i : Fin r, ((kv i).choose (bestTComp kv t i) : ℝ)) := by
  have hsum := sum_prod_choose_eq_choose_sum kv t
  have hpos : 0 < (∑ i, kv i).choose t := Nat.choose_pos ht
  have hne : (validComps kv t).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have : (∑ i, kv i).choose t = 0 := by rw [← hsum, validComps] at *; simp [hemp]
    omega
  have hdef : bestTComp kv t =
      Classical.choose (Finset.exists_max_image (validComps kv t)
        (fun tv ↦ ∏ i : Fin r, (kv i).choose (tv i)) hne) := by
    simp [bestTComp, hne]
  obtain ⟨hmem, hmax⟩ := Classical.choose_spec
    (Finset.exists_max_image (validComps kv t)
      (fun tv ↦ ∏ i : Fin r, (kv i).choose (tv i)) hne)
  rw [← hdef] at hmem hmax
  refine ⟨hmem, ?_⟩
  have hsum_le : (∑ i, kv i).choose t ≤
      (validComps kv t).card * ∏ i : Fin r, (kv i).choose (bestTComp kv t i) := by
    rw [← hsum]
    calc ∑ tv ∈ validComps kv t, ∏ i : Fin r, (kv i).choose (tv i)
        ≤ ∑ _tv ∈ validComps kv t, ∏ i : Fin r, (kv i).choose (bestTComp kv t i) :=
          Finset.sum_le_sum fun tv htv ↦ hmax tv htv
      _ = (validComps kv t).card * ∏ i : Fin r, (kv i).choose (bestTComp kv t i) := by
          rw [Finset.sum_const, smul_eq_mul]
  have hcard := card_validComps_le kv hkv t
  have hprod_le : (∑ i, kv i).choose t ≤
      (B + 1) ^ r * ∏ i : Fin r, (kv i).choose (bestTComp kv t i) :=
    hsum_le.trans (Nat.mul_le_mul_right _ hcard)
  rw [div_le_iff₀ (by positivity)]
  have hcast : ((∑ i, kv i).choose t : ℝ) ≤
      ((B + 1 : ℝ) ^ r) * (∏ i : Fin r, ((kv i).choose (bestTComp kv t i) : ℝ)) := by
    exact_mod_cast hprod_le
  linarith

/-- Per-composition block product family `S_kv`. -/
private noncomputable def compBlockFamily (n t : ℕ) (kv : Fin (numBlocks n) → ℕ) :
    Finset (Finset (Fin n)) :=
  let tv := bestTComp kv t
  (Fintype.piFinset fun i : Fin (numBlocks n) ↦
    transportFamily (blockSet n i)
      (greedySetInclusionFamily (blockSet n i).card (kv i) (tv i))).image
    (fun f ↦ Finset.univ.biUnion f)

/-- **Block-decomposed deterministic `(n, k, t)`-set-inclusion family**
(Lemma 3 / Theorem 3.3 of [MLS], `main.tex:766-773`). -/
noncomputable def blockSetInclusionFamily (n k t : ℕ) : Finset (Finset (Fin n)) :=
  (validComps (fun i : Fin (numBlocks n) ↦ (blockSet n i).card) k).biUnion
    (compBlockFamily n t)

/-- Explicit elementary step count for constructing `blockSetInclusionFamily n k t`:
enumerating `kv`, searching `tv*`, running greedy on each block of size `≤ blockSize n`, and
assembling the Cartesian-product unions. -/
noncomputable def blockSetInclusionFamilySteps (n k t : ℕ) : ℕ :=
  let B := blockSize n
  let r := numBlocks n
  (B + 1) ^ r * ((B + 1) ^ r + r * (B + 1) * 2 ^ (3 * B)) +
    (r + 1) * (blockSetInclusionFamily n k t).card

/-- Sublinear size exponent `f(n) = 3 * (⌊√n⌋ + 2) * log₂(max 1 ⌊√n⌋ + 1)` (`= o(n)`). -/
noncomputable def subexpSizeExp (n : ℕ) : ℝ :=
  3 * ((Nat.sqrt n : ℝ) + 2) * Real.logb 2 ((blockSize n : ℝ) + 1)

/-- Sublinear construction-time overhead exponent `g(n)` (`= o(n)`). -/
noncomputable def subexpTimeExp (n : ℕ) : ℝ :=
  2 * ((Nat.sqrt n : ℝ) + 2) * Real.logb 2 ((blockSize n : ℝ) + 1) +
    3 * (blockSize n : ℝ) + 2 * Real.logb 2 ((Nat.sqrt n : ℝ) + 3) + 3

private lemma rpow_two_subexpSizeExp_ge (n : ℕ) :
    (((blockSize n : ℝ) + 1) ^ (3 * numBlocks n)) ≤ (2 : ℝ) ^ subexpSizeExp n := by
  have hB1 : (1 : ℝ) < (blockSize n : ℝ) + 1 := by
    have : (1 : ℝ) ≤ blockSize n := by exact_mod_cast blockSize_pos n
    linarith
  have hlog_pos : 0 < Real.logb 2 ((blockSize n : ℝ) + 1) :=
    Real.logb_pos (by norm_num) hB1
  have hr_le : (numBlocks n : ℝ) ≤ (Nat.sqrt n : ℝ) + 2 := by
    exact_mod_cast numBlocks_le_sqrt_add_two n
  have heq : (((blockSize n : ℝ) + 1) ^ (3 * numBlocks n)) =
      (2 : ℝ) ^ ((3 * (numBlocks n : ℝ)) * Real.logb 2 ((blockSize n : ℝ) + 1)) := by
    calc (((blockSize n : ℝ) + 1) ^ (3 * numBlocks n))
        = ((2 : ℝ) ^ Real.logb 2 ((blockSize n : ℝ) + 1)) ^ (3 * numBlocks n) := by
          rw [Real.rpow_logb (by norm_num) (by norm_num) (by linarith)]
      _ = (2 : ℝ) ^ ((3 * (numBlocks n : ℝ)) * Real.logb 2 ((blockSize n : ℝ) + 1)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          congr 1
          push_cast
          ring
  rw [heq]
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  simp only [subexpSizeExp]
  nlinarith

/-- **Lemma 3** (`lemma:universal-family`, Theorem 3.3 in [MLS], `main.tex:766-773`):
For all `t ≤ k ≤ n`, `blockSetInclusionFamily n k t` is an `(n, k, t)`-set-inclusion family
with cardinality at most `(C(n, t) / C(k, t)) * 2 ^ (subexpSizeExp n)` and construction step
count at most `|S| * 2 ^ (subexpTimeExp n)`. -/
theorem blockSetInclusionFamily_spec {n k t : ℕ} (htk : t ≤ k) (hkn : k ≤ n) :
    IsSetInclusionFamily n k t (blockSetInclusionFamily n k t) ∧
      ((blockSetInclusionFamily n k t).card : ℝ) ≤
        ((n.choose t : ℝ) / (k.choose t : ℝ)) * (2 : ℝ) ^ subexpSizeExp n ∧
      (blockSetInclusionFamilySteps n k t : ℝ) ≤
        ((blockSetInclusionFamily n k t).card : ℝ) * (2 : ℝ) ^ subexpTimeExp n := by
  set B := blockSize n
  set r := numBlocks n
  let b : Fin r → ℕ := fun i ↦ (blockSet n i).card
  have hb_le : ∀ i, b i ≤ B := blockSet_card_le n
  have hb_sum : ∑ i : Fin r, b i = n := sum_blockSet_card n
  -- Part 1: Every member has cardinality `t`, and every `k`-subset is covered.
  have hisFam : IsSetInclusionFamily n k t (blockSetInclusionFamily n k t) := by
    refine ⟨?_, ?_⟩
    · intro X hX
      rcases Finset.mem_biUnion.mp hX with ⟨kv, hkv_mem, hX_comp⟩
      have hkv_le : ∀ i, kv i ≤ b i := fun i ↦
        Nat.lt_succ_iff.mp (Finset.mem_range.mp
          (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hkv_mem).1 i))
      have hkv_sum : ∑ i, kv i = k := (Finset.mem_filter.mp hkv_mem).2
      have htv_spec := bestTComp_spec kv (t := t) (fun i ↦ (hkv_le i).trans (hb_le i))
        (by rw [hkv_sum]; exact htk)
      have htv_le : ∀ i, bestTComp kv t i ≤ kv i := fun i ↦
        Nat.lt_succ_iff.mp (Finset.mem_range.mp
          (Fintype.mem_piFinset.mp (Finset.mem_filter.mp htv_spec.1).1 i))
      have htv_sum : ∑ i, bestTComp kv t i = t := (Finset.mem_filter.mp htv_spec.1).2
      rcases Finset.mem_image.mp hX_comp with ⟨f, hf_mem, rfl⟩
      have hf_sub : ∀ i : Fin r, f i ⊆ blockSet n i ∧ (f i).card = bestTComp kv t i := by
        intro i
        have hfi := Fintype.mem_piFinset.mp hf_mem i
        exact (transportFamily_spec (blockSet n i)
          (greedySetInclusionFamily_spec (htv_le i) (hkv_le i)).1).1 (f i) hfi
      have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin r)) : Set (Fin r)) f := by
        intro i _ j _ hij
        exact (blockSet_disjoint n hij).mono (hf_sub i).1 (hf_sub j).1
      rw [Finset.card_biUnion hdisj]
      calc ∑ i : Fin r, (f i).card = ∑ i : Fin r, bestTComp kv t i :=
            Finset.sum_congr rfl fun i _ ↦ (hf_sub i).2
        _ = t := htv_sum
    · intro T hT
      let kv : Fin r → ℕ := fun i ↦ (T ∩ blockSet n i).card
      have hkv_le : ∀ i, kv i ≤ b i := fun i ↦ Finset.card_le_card Finset.inter_subset_right
      have hkv_sum : ∑ i, kv i = k := by
        have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin r)) : Set (Fin r))
            (fun i ↦ T ∩ blockSet n i) :=
          fun i _ j _ hij ↦ (blockSet_disjoint n hij).mono Finset.inter_subset_right
            Finset.inter_subset_right
        rw [← Finset.card_biUnion hdisj, ← Finset.inter_biUnion, blockSet_biUnion_eq_univ,
          Finset.inter_univ, hT]
      have hkv_mem : kv ∈ validComps b k :=
        Finset.mem_filter.mpr
          ⟨Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (hkv_le i)),
            hkv_sum⟩
      have htv_spec := bestTComp_spec kv (t := t) (fun i ↦ (hkv_le i).trans (hb_le i))
        (by rw [hkv_sum]; exact htk)
      have htv_le : ∀ i, bestTComp kv t i ≤ kv i := fun i ↦
        Nat.lt_succ_iff.mp (Finset.mem_range.mp
          (Fintype.mem_piFinset.mp (Finset.mem_filter.mp htv_spec.1).1 i))
      have hexists_i : ∀ i : Fin r,
          ∃ X ∈ transportFamily (blockSet n i)
            (greedySetInclusionFamily (b i) (kv i) (bestTComp kv t i)),
            X ⊆ T ∩ blockSet n i := fun i ↦
        (transportFamily_spec (blockSet n i)
          (greedySetInclusionFamily_spec (htv_le i) (hkv_le i)).1).2.1
          (T ∩ blockSet n i) Finset.inter_subset_right rfl
      choose f hf_mem hf_sub using hexists_i
      refine ⟨Finset.univ.biUnion f, ?_, ?_⟩
      · refine Finset.mem_biUnion.mpr ⟨kv, hkv_mem, ?_⟩
        exact Finset.mem_image.mpr ⟨f, Fintype.mem_piFinset.mpr hf_mem, rfl⟩
      · refine Finset.biUnion_subset.mpr fun i _ ↦ (hf_sub i).trans Finset.inter_subset_left
  -- Part 2: Size bound `|S| ≤ (C(n, t) / C(k, t)) * 2 ^ (subexpSizeExp n)`.
  have hcard_le : ((blockSetInclusionFamily n k t).card : ℝ) ≤
      ((n.choose t : ℝ) / (k.choose t : ℝ)) * (2 : ℝ) ^ subexpSizeExp n := by
    have hcomp_card : ∀ kv ∈ validComps b k,
        ((compBlockFamily n t kv).card : ℝ) ≤
          ((n.choose t : ℝ) / (k.choose t : ℝ)) * ((B : ℝ) + 1) ^ (2 * r) := by
      intro kv hkv_mem
      have hkv_le : ∀ i, kv i ≤ b i := fun i ↦
        Nat.lt_succ_iff.mp (Finset.mem_range.mp
          (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hkv_mem).1 i))
      have hkv_sum : ∑ i, kv i = k := (Finset.mem_filter.mp hkv_mem).2
      have htv_spec := bestTComp_spec kv (t := t) (fun i ↦ (hkv_le i).trans (hb_le i))
        (by rw [hkv_sum]; exact htk)
      have htv_le : ∀ i, bestTComp kv t i ≤ kv i := fun i ↦
        Nat.lt_succ_iff.mp (Finset.mem_range.mp
          (Fintype.mem_piFinset.mp (Finset.mem_filter.mp htv_spec.1).1 i))
      have htv_sum : ∑ i, bestTComp kv t i = t := (Finset.mem_filter.mp htv_spec.1).2
      have hle_prod : ((compBlockFamily n t kv).card : ℝ) ≤
          ∏ i : Fin r,
            (((b i).choose (bestTComp kv t i) : ℝ) / ((kv i).choose (bestTComp kv t i) : ℝ)) *
              ((B : ℝ) + 1) := by
        have h1 : (compBlockFamily n t kv).card ≤
            ∏ i : Fin r, (greedySetInclusionFamily (b i) (kv i) (bestTComp kv t i)).card := by
          calc (compBlockFamily n t kv).card
              ≤ (Fintype.piFinset fun i : Fin r ↦
                  transportFamily (blockSet n i)
                    (greedySetInclusionFamily (b i) (kv i) (bestTComp kv t i))).card :=
                Finset.card_image_le
            _ = ∏ i : Fin r,
                  (transportFamily (blockSet n i)
                    (greedySetInclusionFamily (b i) (kv i) (bestTComp kv t i))).card := by
                simp [Fintype.card_piFinset]
            _ ≤ ∏ i : Fin r,
                  (greedySetInclusionFamily (b i) (kv i) (bestTComp kv t i)).card :=
                Finset.prod_le_prod fun i _ ↦
                  (transportFamily_spec (blockSet n i)
                    (greedySetInclusionFamily_spec (htv_le i) (hkv_le i)).1).2.2
        have h1r : ((compBlockFamily n t kv).card : ℝ) ≤
            ∏ i : Fin r,
              ((greedySetInclusionFamily (b i) (kv i) (bestTComp kv t i)).card : ℝ) := by
          exact_mod_cast h1
        refine h1r.trans (Finset.prod_le_prod₀ (fun i _ ↦ Nat.cast_nonneg _) fun i _ ↦ ?_)
        have hg := (greedySetInclusionFamily_spec (htv_le i) (hkv_le i)).2
        have hbi : (b i : ℝ) + 1 ≤ (B : ℝ) + 1 := by
          have : (b i : ℝ) ≤ B := by exact_mod_cast hb_le i
          linarith
        exact hg.trans (mul_le_mul_of_nonneg_left hbi (by positivity))
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        Finset.prod_div_distrib] at hle_prod
      have hnum_le : (∏ i : Fin r, ((b i).choose (bestTComp kv t i) : ℝ)) ≤ (n.choose t : ℝ) := by
        have hnat := prod_choose_le_choose_sum b (bestTComp kv t)
        rw [hb_sum, htv_sum] at hnat
        exact_mod_cast hnat
      have hden_ge : ((k.choose t : ℝ) / ((B : ℝ) + 1) ^ r) ≤
          ∏ i : Fin r, ((kv i).choose (bestTComp kv t i) : ℝ) := by
        simpa [hkv_sum] using htv_spec.2
      have hkt_pos : (0 : ℝ) < (k.choose t : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos htk)
      have hden_pos : 0 < (k.choose t : ℝ) / ((B : ℝ) + 1) ^ r := by positivity
      have hdiv_le :
          (∏ i : Fin r, ((b i).choose (bestTComp kv t i) : ℝ)) /
              (∏ i : Fin r, ((kv i).choose (bestTComp kv t i) : ℝ)) ≤
            (n.choose t : ℝ) / ((k.choose t : ℝ) / ((B : ℝ) + 1) ^ r) :=
        div_le_div₀ (Nat.cast_nonneg _) hnum_le hden_pos hden_ge
      calc ((compBlockFamily n t kv).card : ℝ)
          ≤ ((∏ i : Fin r, ((b i).choose (bestTComp kv t i) : ℝ)) /
              (∏ i : Fin r, ((kv i).choose (bestTComp kv t i) : ℝ))) * ((B : ℝ) + 1) ^ r :=
            hle_prod
        _ ≤ ((n.choose t : ℝ) / ((k.choose t : ℝ) / ((B : ℝ) + 1) ^ r)) * ((B : ℝ) + 1) ^ r :=
            mul_le_mul_of_nonneg_right hdiv_le (by positivity)
        _ = ((n.choose t : ℝ) / (k.choose t : ℝ)) * ((B : ℝ) + 1) ^ (2 * r) := by
            rw [two_mul, pow_add]
            field_simp [hkt_pos.ne']
    have hbiUnion_card : ((blockSetInclusionFamily n k t).card : ℝ) ≤
        ∑ kv ∈ validComps b k, ((compBlockFamily n t kv).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    have hvc_le : ((validComps b k).card : ℝ) ≤ ((B : ℝ) + 1) ^ r := by
      exact_mod_cast card_validComps_le b hb_le k
    calc ((blockSetInclusionFamily n k t).card : ℝ)
        ≤ ∑ kv ∈ validComps b k, ((compBlockFamily n t kv).card : ℝ) := hbiUnion_card
      _ ≤ ∑ _kv ∈ validComps b k,
            ((n.choose t : ℝ) / (k.choose t : ℝ)) * ((B : ℝ) + 1) ^ (2 * r) :=
          Finset.sum_le_sum hcomp_card
      _ = ((validComps b k).card : ℝ) *
            (((n.choose t : ℝ) / (k.choose t : ℝ)) * ((B : ℝ) + 1) ^ (2 * r)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((B : ℝ) + 1) ^ r *
            (((n.choose t : ℝ) / (k.choose t : ℝ)) * ((B : ℝ) + 1) ^ (2 * r)) :=
          mul_le_mul_of_nonneg_right hvc_le (by positivity)
      _ = ((n.choose t : ℝ) / (k.choose t : ℝ)) * ((B : ℝ) + 1) ^ (3 * r) := by
          have : 3 * r = r + 2 * r := by omega
          rw [this, pow_add]
          ring
      _ ≤ ((n.choose t : ℝ) / (k.choose t : ℝ)) * (2 : ℝ) ^ subexpSizeExp n :=
          mul_le_mul_of_nonneg_left (rpow_two_subexpSizeExp_ge n) (by positivity)
  -- Part 3: Step-count bound `steps ≤ |S| * 2 ^ (subexpTimeExp n)`.
  have hS_pos : 1 ≤ ((blockSetInclusionFamily n k t).card : ℝ) := by
    have hne_k : ((Finset.univ : Finset (Fin n)).powersetCard k).Nonempty := by
      rw [← Finset.card_pos, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      exact Nat.choose_pos hkn
    obtain ⟨T, hT⟩ := hne_k
    obtain ⟨X, hX, _⟩ := hisFam.exists_subset T (Finset.mem_powersetCard.mp hT).2
    exact_mod_cast Finset.card_pos.mpr ⟨X, hX⟩
  have hsteps_le : (blockSetInclusionFamilySteps n k t : ℝ) ≤
      ((blockSetInclusionFamily n k t).card : ℝ) * (2 : ℝ) ^ subexpTimeExp n := by
    have hB1 : (1 : ℝ) ≤ (B : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) B]
    have hB1_gt1 : (1 : ℝ) < (B : ℝ) + 1 := by
      have : (1 : ℝ) ≤ B := by exact_mod_cast blockSize_pos n
      linarith
    have hr_le : (r : ℝ) ≤ (Nat.sqrt n : ℝ) + 2 := by
      exact_mod_cast numBlocks_le_sqrt_add_two n
    have hB_le : (B : ℝ) + 1 ≤ (Nat.sqrt n : ℝ) + 3 := by
      have : B ≤ Nat.sqrt n + 1 := by simp [B, blockSize]
      have : (B : ℝ) ≤ (Nat.sqrt n : ℝ) + 1 := by exact_mod_cast this
      linarith
    have hr1_le : (r : ℝ) + 1 ≤ (Nat.sqrt n : ℝ) + 3 := by linarith
    have h2r : ((B : ℝ) + 1) ^ (2 * r) ≤
        (2 : ℝ) ^ (2 * ((Nat.sqrt n : ℝ) + 2) * Real.logb 2 ((B : ℝ) + 1)) := by
      have heq : ((B : ℝ) + 1) ^ (2 * r) =
          (2 : ℝ) ^ ((2 * (r : ℝ)) * Real.logb 2 ((B : ℝ) + 1)) := by
        calc ((B : ℝ) + 1) ^ (2 * r)
            = ((2 : ℝ) ^ Real.logb 2 ((B : ℝ) + 1)) ^ (2 * r) := by
              rw [Real.rpow_logb (by norm_num) (by norm_num) (by linarith)]
          _ = (2 : ℝ) ^ ((2 * (r : ℝ)) * Real.logb 2 ((B : ℝ) + 1)) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
              congr 1
              push_cast
              ring
      rw [heq]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have hlog : 0 < Real.logb 2 ((B : ℝ) + 1) := Real.logb_pos (by norm_num) hB1_gt1
      nlinarith
    have hpow2 : (2 : ℝ) ^ (3 * B) = (2 : ℝ) ^ (3 * (B : ℝ)) := by
      rw [← Real.rpow_natCast]
      push_cast
      rfl
    have hsq_le : ((Nat.sqrt n : ℝ) + 3) ^ 2 =
        (2 : ℝ) ^ (2 * Real.logb 2 ((Nat.sqrt n : ℝ) + 3)) := by
      rw [mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_logb (by norm_num) (by norm_num) (by positivity), Real.rpow_two]
    have hprod_le :
        ((B : ℝ) + 1) ^ (2 * r) * (2 : ℝ) ^ (3 * B) * ((Nat.sqrt n : ℝ) + 3) ^ 2 * 4 ≤
          (2 : ℝ) ^ subexpTimeExp n := by
      have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ (3 : ℝ) := by norm_num
      have hcomb :
          (2 : ℝ) ^ (2 * ((Nat.sqrt n : ℝ) + 2) * Real.logb 2 ((B : ℝ) + 1)) *
              (2 : ℝ) ^ (3 * (B : ℝ)) *
              (2 : ℝ) ^ (2 * Real.logb 2 ((Nat.sqrt n : ℝ) + 3)) *
              (2 : ℝ) ^ (3 : ℝ) =
            (2 : ℝ) ^ subexpTimeExp n := by
        simp only [subexpTimeExp]
        rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num),
          ← Real.rpow_add (by norm_num)]
      rw [← hcomb, hpow2, hsq_le]
      refine mul_le_mul ?_ h4 (by positivity) (by positivity)
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact mul_le_mul_of_nonneg_right h2r (by positivity)
    have hstep_cast : (blockSetInclusionFamilySteps n k t : ℝ) =
        ((B : ℝ) + 1) ^ r * (((B : ℝ) + 1) ^ r + (r : ℝ) * ((B : ℝ) + 1) * (2 : ℝ) ^ (3 * B)) +
          ((r : ℝ) + 1) * ((blockSetInclusionFamily n k t).card : ℝ) := by
      simp only [blockSetInclusionFamilySteps, B, r]
      push_cast
      ring
    rw [hstep_cast]
    have h1_le_2r : (1 : ℝ) ≤ ((B : ℝ) + 1) ^ r := one_le_pow₀ hB1
    have h1_le_2B : (1 : ℝ) ≤ (2 : ℝ) ^ (3 * B) := one_le_pow₀ (by norm_num)
    have h1_le_sq : (1 : ℝ) ≤ ((Nat.sqrt n : ℝ) + 3) ^ 2 := by nlinarith
    have hterm1 : ((B : ℝ) + 1) ^ r * ((B : ℝ) + 1) ^ r ≤
        ((B : ℝ) + 1) ^ (2 * r) * (2 : ℝ) ^ (3 * B) * ((Nat.sqrt n : ℝ) + 3) ^ 2 := by
      have heq : ((B : ℝ) + 1) ^ r * ((B : ℝ) + 1) ^ r = ((B : ℝ) + 1) ^ (2 * r) := by
        rw [two_mul, pow_add]
      rw [heq]
      have hprod1 : (1 : ℝ) ≤ (2 : ℝ) ^ (3 * B) * ((Nat.sqrt n : ℝ) + 3) ^ 2 := by nlinarith
      calc ((B : ℝ) + 1) ^ (2 * r)
          = ((B : ℝ) + 1) ^ (2 * r) * 1 := (mul_one _).symm
        _ ≤ ((B : ℝ) + 1) ^ (2 * r) * ((2 : ℝ) ^ (3 * B) * ((Nat.sqrt n : ℝ) + 3) ^ 2) :=
            mul_le_mul_of_nonneg_left hprod1 (by positivity)
        _ = _ := by ring
    have hterm2 : ((B : ℝ) + 1) ^ r * ((r : ℝ) * ((B : ℝ) + 1) * (2 : ℝ) ^ (3 * B)) ≤
        ((B : ℝ) + 1) ^ (2 * r) * (2 : ℝ) ^ (3 * B) * ((Nat.sqrt n : ℝ) + 3) ^ 2 := by
      have hrB : (r : ℝ) * ((B : ℝ) + 1) ≤ ((Nat.sqrt n : ℝ) + 3) ^ 2 := by
        have h1 : (r : ℝ) ≤ (Nat.sqrt n : ℝ) + 3 := by linarith
        nlinarith [Nat.cast_nonneg (α := ℝ) r]
      have hpow_le : ((B : ℝ) + 1) ^ r ≤ ((B : ℝ) + 1) ^ (2 * r) := by
        rw [two_mul, pow_add]
        exact le_mul_of_one_le_right (by positivity) h1_le_2r
      calc ((B : ℝ) + 1) ^ r * ((r : ℝ) * ((B : ℝ) + 1) * (2 : ℝ) ^ (3 * B))
          = ((B : ℝ) + 1) ^ r * (2 : ℝ) ^ (3 * B) * ((r : ℝ) * ((B : ℝ) + 1)) := by ring
        _ ≤ ((B : ℝ) + 1) ^ (2 * r) * (2 : ℝ) ^ (3 * B) * ((Nat.sqrt n : ℝ) + 3) ^ 2 := by
            refine mul_le_mul (mul_le_mul_of_nonneg_right hpow_le (by positivity)) hrB
              (by positivity) (by positivity)
    have hterm3 : ((r : ℝ) + 1) ≤
        ((B : ℝ) + 1) ^ (2 * r) * (2 : ℝ) ^ (3 * B) * ((Nat.sqrt n : ℝ) + 3) ^ 2 := by
      have h1 : (r : ℝ) + 1 ≤ ((Nat.sqrt n : ℝ) + 3) ^ 2 := by nlinarith
      have h2 : (1 : ℝ) ≤ ((B : ℝ) + 1) ^ (2 * r) * (2 : ℝ) ^ (3 * B) := by
        have : (1 : ℝ) ≤ ((B : ℝ) + 1) ^ (2 * r) := one_le_pow₀ hB1
        nlinarith
      calc (r : ℝ) + 1 ≤ ((Nat.sqrt n : ℝ) + 3) ^ 2 := h1
        _ = 1 * ((Nat.sqrt n : ℝ) + 3) ^ 2 := (one_mul _).symm
        _ ≤ (((B : ℝ) + 1) ^ (2 * r) * (2 : ℝ) ^ (3 * B)) * ((Nat.sqrt n : ℝ) + 3) ^ 2 :=
            mul_le_mul_of_nonneg_right h2 (by positivity)
    set M := ((B : ℝ) + 1) ^ (2 * r) * (2 : ℝ) ^ (3 * B) * ((Nat.sqrt n : ℝ) + 3) ^ 2
    have hM0 : 0 ≤ M := by positivity
    calc ((B : ℝ) + 1) ^ r * (((B : ℝ) + 1) ^ r + (r : ℝ) * ((B : ℝ) + 1) * (2 : ℝ) ^ (3 * B)) +
            ((r : ℝ) + 1) * ((blockSetInclusionFamily n k t).card : ℝ)
        = ((B : ℝ) + 1) ^ r * ((B : ℝ) + 1) ^ r +
            ((B : ℝ) + 1) ^ r * ((r : ℝ) * ((B : ℝ) + 1) * (2 : ℝ) ^ (3 * B)) +
            ((r : ℝ) + 1) * ((blockSetInclusionFamily n k t).card : ℝ) := by ring
      _ ≤ M + M + M * ((blockSetInclusionFamily n k t).card : ℝ) := by
          have h3 := mul_le_mul_of_nonneg_right hterm3
            (Nat.cast_nonneg (α := ℝ) (blockSetInclusionFamily n k t).card)
          linarith
      _ ≤ ((blockSetInclusionFamily n k t).card : ℝ) * (M * 4) := by nlinarith
      _ ≤ ((blockSetInclusionFamily n k t).card : ℝ) * (2 : ℝ) ^ subexpTimeExp n :=
          mul_le_mul_of_nonneg_left hprod_le (Nat.cast_nonneg _)
  exact ⟨hisFam, hcard_le, hsteps_le⟩

/-- Nonnegativity of `subexpSizeExp n`. -/
theorem subexpSizeExp_nonneg (n : ℕ) : 0 ≤ subexpSizeExp n := by
  simp only [subexpSizeExp]
  have hB1 : (1 : ℝ) ≤ (blockSize n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) (blockSize n)]
  have : 0 ≤ Real.logb 2 ((blockSize n : ℝ) + 1) := Real.logb_nonneg (by norm_num) hB1
  positivity

/-- Nonnegativity of `subexpTimeExp n`. -/
theorem subexpTimeExp_nonneg (n : ℕ) : 0 ≤ subexpTimeExp n := by
  simp only [subexpTimeExp]
  have hB1 : (1 : ℝ) ≤ (blockSize n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) (blockSize n)]
  have : 0 ≤ Real.logb 2 ((blockSize n : ℝ) + 1) := Real.logb_nonneg (by norm_num) hB1
  have : 0 ≤ Real.logb 2 ((Nat.sqrt n : ℝ) + 3) :=
    Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) (Nat.sqrt n)])
  positivity

/-- Monotonicity of `subexpSizeExp`. -/
theorem subexpSizeExp_mono {m n : ℕ} (hm : m ≤ n) : subexpSizeExp m ≤ subexpSizeExp n := by
  simp only [subexpSizeExp]
  have hsq : (Nat.sqrt m : ℝ) ≤ Nat.sqrt n := by exact_mod_cast Nat.sqrt_le_sqrt hm
  have hB : (blockSize m : ℝ) + 1 ≤ (blockSize n : ℝ) + 1 := by
    have : (blockSize m : ℝ) ≤ blockSize n := by
      exact_mod_cast max_le_max_left 1 (Nat.sqrt_le_sqrt hm)
    linarith
  have hlog_le : Real.logb 2 ((blockSize m : ℝ) + 1) ≤ Real.logb 2 ((blockSize n : ℝ) + 1) := by
    simp only [Real.logb]
    exact div_le_div_of_nonneg_right (Real.log_le_log (by positivity) hB)
      (Real.log_nonneg (by norm_num))
  have hB1 : (1 : ℝ) ≤ (blockSize m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) (blockSize m)]
  have hlog0 : 0 ≤ Real.logb 2 ((blockSize m : ℝ) + 1) :=
    Real.logb_nonneg (by norm_num) hB1
  exact mul_le_mul (by linarith) hlog_le hlog0 (by positivity)

/-- Monotonicity of `subexpTimeExp`. -/
theorem subexpTimeExp_mono {m n : ℕ} (hm : m ≤ n) : subexpTimeExp m ≤ subexpTimeExp n := by
  simp only [subexpTimeExp]
  have hsq : (Nat.sqrt m : ℝ) ≤ Nat.sqrt n := by exact_mod_cast Nat.sqrt_le_sqrt hm
  have hB : (blockSize m : ℝ) ≤ blockSize n := by
    exact_mod_cast max_le_max_left 1 (Nat.sqrt_le_sqrt hm)
  have hlog1 : Real.logb 2 ((blockSize m : ℝ) + 1) ≤ Real.logb 2 ((blockSize n : ℝ) + 1) := by
    simp only [Real.logb]
    exact div_le_div_of_nonneg_right (Real.log_le_log (by positivity) (by linarith))
      (Real.log_nonneg (by norm_num))
  have hlog2 : Real.logb 2 ((Nat.sqrt m : ℝ) + 3) ≤ Real.logb 2 ((Nat.sqrt n : ℝ) + 3) := by
    simp only [Real.logb]
    exact div_le_div_of_nonneg_right (Real.log_le_log (by positivity) (by linarith))
      (Real.log_nonneg (by norm_num))
  have hB1 : (1 : ℝ) ≤ (blockSize m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) (blockSize m)]
  have hlog1_0 : 0 ≤ Real.logb 2 ((blockSize m : ℝ) + 1) :=
    Real.logb_nonneg (by norm_num) hB1
  have hm1 : 2 * ((Nat.sqrt m : ℝ) + 2) * Real.logb 2 ((blockSize m : ℝ) + 1) ≤
      2 * ((Nat.sqrt n : ℝ) + 2) * Real.logb 2 ((blockSize n : ℝ) + 1) :=
    mul_le_mul (by linarith) hlog1 hlog1_0 (by positivity)
  linarith

/-- Deterministic `(U.card, k, t)`-set-inclusion family transported onto subsets of a given
ground subset `U : Finset (Fin n)`. -/
noncomputable def subsetInclusionFamilyOn {n : ℕ} (U : Finset (Fin n)) (k t : ℕ) :
    Finset (Finset (Fin n)) :=
  transportFamily U (blockSetInclusionFamily U.card k t)

/-- Specification of `subsetInclusionFamilyOn`: every member is a `t`-subset of `U`, every
`k`-subset of `U` contains a member, and the family size is at most
`(blockSetInclusionFamily U.card k t).card`. -/
theorem subsetInclusionFamilyOn_spec {n k t : ℕ} (U : Finset (Fin n))
    (htk : t ≤ k) (hkU : k ≤ U.card) :
    (∀ X ∈ subsetInclusionFamilyOn U k t, X ⊆ U ∧ X.card = t) ∧
      (∀ T ⊆ U, T.card = k → ∃ X ∈ subsetInclusionFamilyOn U k t, X ⊆ T) ∧
      (subsetInclusionFamilyOn U k t).card ≤ (blockSetInclusionFamily U.card k t).card :=
  transportFamily_spec U (blockSetInclusionFamily_spec htk hkU).1

/-- Elementary asymptotic bound: `log(x) / x^(1/4) → 0` and hence `subexpSizeExp n / n → 0`. -/
private lemma sqrt_mul_log_div_tendsto_zero :
    Filter.Tendsto (fun n : ℕ ↦ ((Nat.sqrt n : ℝ) + 2) * Real.log ((Nat.sqrt n : ℝ) + 3) / (n : ℝ))
      Filter.atTop (nhds 0) := by
  have hsq :
      Filter.Tendsto (fun n : ℕ ↦ (16 : ℝ) / ((n : ℝ) ^ (1 / 4 : ℝ))) Filter.atTop (nhds 0) := by
    have hrpow : Filter.Tendsto (fun x : ℝ ↦ x ^ (1 / 4 : ℝ)) Filter.atTop Filter.atTop :=
      tendsto_rpow_atTop (by norm_num)
    have hcomp : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ (1 / 4 : ℝ))) Filter.atTop Filter.atTop :=
      hrpow.comp tendsto_natCast_atTop_atTop
    exact tendsto_const_nhds.div_atTop hcomp
  refine squeeze_zero_norm' ?_ hsq
  filter_upwards [Filter.eventually_ge_atTop (16 : ℕ)] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hsn_le : (Nat.sqrt n : ℝ) ≤ Real.sqrt n := by
    rw [Real.le_sqrt (Nat.cast_nonneg _) hn_pos.le, sq]
    exact_mod_cast Nat.sqrt_le n
  have h4_le_sqrt : (4 : ℝ) ≤ Real.sqrt n := by
    rw [Real.le_sqrt (by norm_num) hn_pos.le]
    have : (16 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have h1 : (Nat.sqrt n : ℝ) + 2 ≤ 2 * Real.sqrt n := by linarith
  have h2 : (Nat.sqrt n : ℝ) + 3 ≤ 2 * Real.sqrt n := by linarith
  have hlog_le : ∀ u : ℝ, 0 < u → Real.log u ≤ 4 * u ^ (1 / 4 : ℝ) := by
    intro u hu
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu (1 / 4 : ℝ))
    rw [Real.log_rpow hu] at h1
    linarith
  have hlog_bound : Real.log ((Nat.sqrt n : ℝ) + 3) ≤ 4 * (n : ℝ) ^ (1 / 4 : ℝ) := by
    have hle1 : Real.log ((Nat.sqrt n : ℝ) + 3) ≤ Real.log n := by
      refine Real.log_le_log (by positivity) ?_
      have hsq1 : (4 : ℝ) * Real.sqrt n ≤ n := by
        nlinarith [Real.sq_sqrt hn_pos.le]
      linarith
    exact hle1.trans (hlog_le n hn_pos)
  have hlog_nonneg : 0 ≤ Real.log ((Nat.sqrt n : ℝ) + 3) :=
    Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (Nat.sqrt n)])
  rw [Real.norm_of_nonneg (by positivity)]
  rw [div_le_div_iff₀ hn_pos (Real.rpow_pos_of_pos hn_pos _)]
  have hrpow_mul : (Real.sqrt n) * (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) = (n : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
    norm_num
  have hmul : ((Nat.sqrt n : ℝ) + 2) * Real.log ((Nat.sqrt n : ℝ) + 3) ≤
      (2 * Real.sqrt n) * (4 * (n : ℝ) ^ (1 / 4 : ℝ)) :=
    mul_le_mul h1 hlog_bound (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (Nat.sqrt n)]))
      (by positivity)
  have h8 :
      (2 * Real.sqrt n) * (4 * (n : ℝ) ^ (1 / 4 : ℝ)) * (n : ℝ) ^ (1 / 4 : ℝ) = 8 * (n : ℝ) := by
    calc (2 * Real.sqrt n) * (4 * (n : ℝ) ^ (1 / 4 : ℝ)) * (n : ℝ) ^ (1 / 4 : ℝ)
        = 8 * (Real.sqrt n * (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ)) := by ring
      _ = 8 * (n : ℝ) := by rw [hrpow_mul]
  have hstep := mul_le_mul_of_nonneg_right hmul (Real.rpow_pos_of_pos hn_pos (1 / 4 : ℝ)).le
  linarith

/-- `subexpSizeExp n / n → 0` as `n → ∞` (`2^{o(n)}` size overhead in Lemma 3). -/
theorem subexpSizeExp_div_tendsto_zero :
    Filter.Tendsto (fun n : ℕ ↦ subexpSizeExp n / (n : ℝ)) Filter.atTop (nhds 0) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hupper : Filter.Tendsto
      (fun n : ℕ ↦ (3 / Real.log 2) *
        (((Nat.sqrt n : ℝ) + 2) * Real.log ((Nat.sqrt n : ℝ) + 3) / (n : ℝ)))
      Filter.atTop (nhds 0) := by
    simpa using sqrt_mul_log_div_tendsto_zero.const_mul (3 / Real.log 2)
  refine squeeze_zero_norm' ?_ hupper
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hB_le : (blockSize n : ℝ) + 1 ≤ (Nat.sqrt n : ℝ) + 3 := by
    have : blockSize n ≤ Nat.sqrt n + 1 := by simp [blockSize]
    have : (blockSize n : ℝ) ≤ (Nat.sqrt n : ℝ) + 1 := by exact_mod_cast this
    linarith
  have hnonneg : 0 ≤ subexpSizeExp n / (n : ℝ) :=
    div_nonneg (subexpSizeExp_nonneg n) hn_pos.le
  rw [Real.norm_of_nonneg hnonneg]
  simp only [subexpSizeExp, Real.logb]
  have hlog_le : Real.log ((blockSize n : ℝ) + 1) ≤ Real.log ((Nat.sqrt n : ℝ) + 3) :=
    Real.log_le_log (by positivity) hB_le
  have hrhs_eq : (3 / Real.log 2) *
      (((Nat.sqrt n : ℝ) + 2) * Real.log ((Nat.sqrt n : ℝ) + 3) / (n : ℝ)) =
      3 * ((Nat.sqrt n : ℝ) + 2) * (Real.log ((Nat.sqrt n : ℝ) + 3) / Real.log 2) / (n : ℝ) := by
    ring
  rw [hrhs_eq]
  gcongr

/-- `subexpTimeExp n / n → 0` as `n → ∞` (`2^{o(n)}` time overhead in Lemma 3). -/
theorem subexpTimeExp_div_tendsto_zero :
    Filter.Tendsto (fun n : ℕ ↦ subexpTimeExp n / (n : ℝ)) Filter.atTop (nhds 0) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hupper : Filter.Tendsto
      (fun n : ℕ ↦ (10 / Real.log 2) *
        (((Nat.sqrt n : ℝ) + 2) * Real.log ((Nat.sqrt n : ℝ) + 3) / (n : ℝ)))
      Filter.atTop (nhds 0) := by
    simpa using sqrt_mul_log_div_tendsto_zero.const_mul (10 / Real.log 2)
  refine squeeze_zero_norm' ?_ hupper
  filter_upwards [Filter.eventually_ge_atTop (4 : ℕ)] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hsn1 : (2 : ℝ) ≤ Nat.sqrt n := by
    have : 2 ≤ Nat.sqrt n := (Nat.le_sqrt).mpr (by omega)
    exact_mod_cast this
  have hB_eq : blockSize n = Nat.sqrt n := by
    have : 1 ≤ Nat.sqrt n := (Nat.le_sqrt).mpr (by omega)
    simp [blockSize, this]
  have hB_le : (blockSize n : ℝ) + 1 ≤ (Nat.sqrt n : ℝ) + 3 := by
    rw [hB_eq]; linarith
  have hlog_gt1 : (1 : ℝ) ≤ Real.log ((Nat.sqrt n : ℝ) + 3) := by
    have he : Real.exp 1 ≤ (Nat.sqrt n : ℝ) + 3 := by
      linarith [Real.exp_one_lt_d9]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log ((Nat.sqrt n : ℝ) + 3) := Real.log_le_log (Real.exp_pos 1) he
  have hnonneg : 0 ≤ subexpTimeExp n / (n : ℝ) :=
    div_nonneg (subexpTimeExp_nonneg n) hn_pos.le
  rw [Real.norm_of_nonneg hnonneg]
  simp only [subexpTimeExp, Real.logb]
  have hlog1 : Real.log ((blockSize n : ℝ) + 1) ≤ Real.log ((Nat.sqrt n : ℝ) + 3) :=
    Real.log_le_log (by positivity) hB_le
  have hlog2_lt1 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hnum :
      2 * ((Nat.sqrt n : ℝ) + 2) * (Real.log ((blockSize n : ℝ) + 1) / Real.log 2) +
        3 * (blockSize n : ℝ) +
        2 * (Real.log ((Nat.sqrt n : ℝ) + 3) / Real.log 2) + 3 ≤
      (10 / Real.log 2) * (((Nat.sqrt n : ℝ) + 2) * Real.log ((Nat.sqrt n : ℝ) + 3)) := by
    have hterm1 :
        2 * ((Nat.sqrt n : ℝ) + 2) * (Real.log ((blockSize n : ℝ) + 1) / Real.log 2) ≤
          (2 / Real.log 2) * (((Nat.sqrt n : ℝ) + 2) * Real.log ((Nat.sqrt n : ℝ) + 3)) := by
      have : 2 * ((Nat.sqrt n : ℝ) + 2) * (Real.log ((blockSize n : ℝ) + 1) / Real.log 2) =
          (2 / Real.log 2) * (((Nat.sqrt n : ℝ) + 2) * Real.log ((blockSize n : ℝ) + 1)) := by
        ring
      rw [this]
      gcongr
    have hterm2 : 3 * (blockSize n : ℝ) ≤
        (3 / Real.log 2) * (((Nat.sqrt n : ℝ) + 2) * Real.log ((Nat.sqrt n : ℝ) + 3)) := by
      rw [hB_eq]
      have h1 : (Nat.sqrt n : ℝ) ≤ ((Nat.sqrt n : ℝ) + 2) * Real.log ((Nat.sqrt n : ℝ) + 3) := by
        nlinarith
      have h2 : (3 : ℝ) ≤ 3 / Real.log 2 := (le_div_iff₀ hlog2).mpr (by linarith)
      have hpos : 0 ≤ ((Nat.sqrt n : ℝ) + 2) * Real.log ((Nat.sqrt n : ℝ) + 3) := by positivity
      calc 3 * (Nat.sqrt n : ℝ)
          ≤ 3 * (((Nat.sqrt n : ℝ) + 2) * Real.log ((Nat.sqrt n : ℝ) + 3)) := by linarith
        _ ≤ (3 / Real.log 2) * (((Nat.sqrt n : ℝ) + 2) * Real.log ((Nat.sqrt n : ℝ) + 3)) :=
            mul_le_mul_of_nonneg_right h2 hpos
    have hterm3 : 2 * (Real.log ((Nat.sqrt n : ℝ) + 3) / Real.log 2) ≤
        (2 / Real.log 2) * (((Nat.sqrt n : ℝ) + 2) * Real.log ((Nat.sqrt n : ℝ) + 3)) := by
      have : 2 * (Real.log ((Nat.sqrt n : ℝ) + 3) / Real.log 2) =
          (2 / Real.log 2) * (1 * Real.log ((Nat.sqrt n : ℝ) + 3)) := by ring
      rw [this]
      have h1 : (1 : ℝ) ≤ (Nat.sqrt n : ℝ) + 2 := by linarith
      gcongr
    have hterm4 : (3 : ℝ) ≤
        (3 / Real.log 2) * (((Nat.sqrt n : ℝ) + 2) * Real.log ((Nat.sqrt n : ℝ) + 3)) := by
      have h1 : (1 : ℝ) ≤ ((Nat.sqrt n : ℝ) + 2) * Real.log ((Nat.sqrt n : ℝ) + 3) := by nlinarith
      have h2 : (3 : ℝ) ≤ 3 / Real.log 2 := (le_div_iff₀ hlog2).mpr (by linarith)
      have hpos : 0 ≤ ((Nat.sqrt n : ℝ) + 2) * Real.log ((Nat.sqrt n : ℝ) + 3) := by positivity
      calc (3 : ℝ)
          ≤ 3 * (((Nat.sqrt n : ℝ) + 2) * Real.log ((Nat.sqrt n : ℝ) + 3)) := by linarith
        _ ≤ (3 / Real.log 2) * (((Nat.sqrt n : ℝ) + 2) * Real.log ((Nat.sqrt n : ℝ) + 3)) :=
            mul_le_mul_of_nonneg_right h2 hpos
    have hadd : (2 / Real.log 2) * (((Nat.sqrt n : ℝ) + 2) * Real.log ((Nat.sqrt n : ℝ) + 3)) +
        (3 / Real.log 2) * (((Nat.sqrt n : ℝ) + 2) * Real.log ((Nat.sqrt n : ℝ) + 3)) +
        (2 / Real.log 2) * (((Nat.sqrt n : ℝ) + 2) * Real.log ((Nat.sqrt n : ℝ) + 3)) +
        (3 / Real.log 2) * (((Nat.sqrt n : ℝ) + 2) * Real.log ((Nat.sqrt n : ℝ) + 3)) =
        (10 / Real.log 2) * (((Nat.sqrt n : ℝ) + 2) * Real.log ((Nat.sqrt n : ℝ) + 3)) := by ring
    linarith
  calc (2 * ((Nat.sqrt n : ℝ) + 2) * (Real.log ((blockSize n : ℝ) + 1) / Real.log 2) +
          3 * (blockSize n : ℝ) +
          2 * (Real.log ((Nat.sqrt n : ℝ) + 3) / Real.log 2) + 3) / (n : ℝ)
      ≤ ((10 / Real.log 2) * (((Nat.sqrt n : ℝ) + 2) * Real.log ((Nat.sqrt n : ℝ) + 3))) /
          (n : ℝ) := div_le_div_of_nonneg_right hnum hn_pos.le
    _ = (10 / Real.log 2) *
          (((Nat.sqrt n : ℝ) + 2) * Real.log ((Nat.sqrt n : ℝ) + 3) / (n : ℝ)) := by ring

end BlockFamily

/-! ### 4. Theorem 1: Classical Monotone Local Search (`\citealt{MLS}`, `main.tex:393-395`) -/

section ClassicalMLS

/-- Optimal partial-solution size `t ∈ {0, ..., k}` minimizing `(C(n, t) / C(k, t)) * c^(k - t)`
for classical Monotone Local Search. -/
noncomputable def classicalMlsOptimalT (n k : ℕ) (c : ℝ) : ℕ :=
  Classical.choose (Finset.exists_min_image (Finset.range (k + 1))
    (fun t ↦ ((n.choose t : ℝ) / (k.choose t : ℝ)) * c ^ (k - t))
    ⟨0, Finset.mem_range.mpr (Nat.succ_pos k)⟩)

/-- Upper bound on the classical MLS sample-times-extension cost for `classicalMlsOptimalT`:
`t* ≤ k` and `(C(n, t*) / C(k, t*)) * c^(k - t*) ≤ (n + 1) * (2 - 1/c)^n`. -/
theorem classicalMlsOptimalT_spec {n k : ℕ} (hkn : k ≤ n) {c : ℝ} (hc : 1 < c) :
    classicalMlsOptimalT n k c ≤ k ∧
      ((n.choose (classicalMlsOptimalT n k c) : ℝ) /
        (k.choose (classicalMlsOptimalT n k c) : ℝ)) *
        c ^ (k - classicalMlsOptimalT n k c) ≤
        ((n : ℝ) + 1) * (2 - 1 / c) ^ n := by
  have hspec := Classical.choose_spec (Finset.exists_min_image (Finset.range (k + 1))
    (fun t ↦ ((n.choose t : ℝ) / (k.choose t : ℝ)) * c ^ (k - t))
    ⟨0, Finset.mem_range.mpr (Nat.succ_pos k)⟩)
  change classicalMlsOptimalT n k c ∈ Finset.range (k + 1) ∧ _ at hspec
  refine ⟨Nat.lt_succ_iff.mp (Finset.mem_range.mp hspec.1), ?_⟩
  obtain ⟨t0, ht0_le, ht0_bd⟩ :=
    exists_modified_local_search_bound (c₁ := c) (c₂ := 1) le_rfl hc hkn
  have hmin := hspec.2 t0 (Finset.mem_range.mpr (Nat.lt_succ_of_le ht0_le))
  rw [choose_div_choose_eq ht0_le hkn] at hmin
  have hbd_eq : ((n.choose k : ℝ) / ((n - t0).choose (k - t0) : ℝ)) * c ^ (k - t0) =
      ((n.choose k : ℝ) * c ^ (k - t0)) / (((n - t0).choose (k - t0) : ℝ) * (1 : ℝ) ^ k) := by
    simp only [one_pow, mul_one]
    ring
  rw [hbd_eq] at hmin
  have hbase : (1 : ℝ) + 1 / 1 - 1 / c = 2 - 1 / c := by ring
  rw [hbase] at ht0_bd
  exact hmin.trans ht0_bd

/-- **Theorem 1 (Randomized Monotone Local Search)** (`\citealt{MLS}`, `main.tex:393-395`,
`758-761`):
Given a `c^k * polyCost`-time $\Phi$-`Extension` solver `B` (`c > 1`, `polyCost ≥ 0`), for each
`k ∈ {0, ..., n}`, sampling `R(k) = ⌈C(n, t*) / C(k, t*)⌉` independent uniform `t*`-subsets of
`Fin n` (with `t* = classicalMlsOptimalT n k c`) and invoking `B` on `(X, k - t*)`:
1. finds a feasible solution whenever a feasible `S*` of size `k` exists, with single-trial hit
   probability `p = C(k, t*) / C(n, t*)` and `R(k)`-trial failure probability `(1 - p) ^ R(k) ≤ e⁻¹`
   (success probability `≥ 1 - e⁻¹`); and
2. has total worst-case cost across all `k ∈ {0, ..., n}` bounded by
   `2 * (n + 1) ^ 2 * (2 - 1 / c) ^ n * polyCost`. -/
theorem classical_mls_randomized_theorem {n : ℕ} {Φ : SubsetProblem n} {c polyCost : ℝ}
    (hc : 1 < c) (hpoly : 0 ≤ polyCost) (B : ExtensionSolver Φ c polyCost) :
    (∀ S : Finset (Fin n), Φ.feasible S →
      let k := S.card
      let t := classicalMlsOptimalT n k c
      let p : ℝ := (k.choose t : ℝ) / (n.choose t : ℝ)
      let R : ℕ := Nat.ceil ((n.choose t : ℝ) / (k.choose t : ℝ))
      (∀ X ∈ (Finset.univ : Finset (Fin n)).powersetCard t, X ⊆ S →
        ∃ Y, B.run X (k - t) = some Y ∧ Φ.feasible (X ∪ Y)) ∧
      ((Finset.univ.powersetCard t).filter (fun X ↦ X ⊆ S)).card = k.choose t ∧
      (1 - p) ^ R ≤ Real.exp (-1)) ∧
    (∑ k ∈ Finset.range (n + 1),
      (Nat.ceil ((n.choose (classicalMlsOptimalT n k c) : ℝ) /
        (k.choose (classicalMlsOptimalT n k c) : ℝ)) : ℝ) *
        (c ^ (k - classicalMlsOptimalT n k c) * polyCost)) ≤
      2 * ((n : ℝ) + 1) ^ 2 * (2 - 1 / c) ^ n * polyCost := by
  refine ⟨?_, ?_⟩
  · intro S hS
    have hkn : S.card ≤ n := by
      simpa [Fintype.card_fin] using Finset.card_le_univ S
    obtain ⟨htk, _⟩ := classicalMlsOptimalT_spec hkn hc
    have htn : classicalMlsOptimalT n S.card c ≤ n := htk.trans hkn
    set k := S.card
    set t := classicalMlsOptimalT n k c
    set p : ℝ := (k.choose t : ℝ) / (n.choose t : ℝ)
    set R : ℕ := Nat.ceil ((n.choose t : ℝ) / (k.choose t : ℝ))
    refine ⟨?_, ?_, ?_⟩
    · intro X hX hXS
      have hXcard : X.card = t := (Finset.mem_powersetCard.mp hX).2
      exact B.succeeds_of_subset hS hXS (by omega)
    · have hfilt : (Finset.univ.powersetCard t).filter (fun X ↦ X ⊆ S) = S.powersetCard t := by
        ext X
        simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
        tauto
      rw [hfilt, Finset.card_powersetCard]
    · have hkt : (0 : ℝ) < (k.choose t : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos htk)
      have hnt : (0 : ℝ) < (n.choose t : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos htn)
      have hp_pos : 0 < p := div_pos hkt hnt
      have hp_le1 : p ≤ 1 := (div_le_one hnt).mpr (by exact_mod_cast Nat.choose_le_choose t hkn)
      have hR_ge : (n.choose t : ℝ) / (k.choose t : ℝ) ≤ R := Nat.le_ceil _
      have hRp : (1 : ℝ) ≤ (R : ℝ) * p := by
        have := mul_le_mul_of_nonneg_right hR_ge hp_pos.le
        have hsimp : ((n.choose t : ℝ) / (k.choose t : ℝ)) * p = 1 := by
          simp only [p]
          field_simp [hkt.ne', hnt.ne']
        linarith
      calc (1 - p) ^ R
          ≤ (Real.exp (-p)) ^ R :=
            pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-p)]) R
        _ = Real.exp (-((R : ℝ) * p)) := by rw [← Real.exp_nat_mul]; ring_nf
        _ ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
  · have hterm : ∀ k ∈ Finset.range (n + 1),
        (Nat.ceil ((n.choose (classicalMlsOptimalT n k c) : ℝ) /
          (k.choose (classicalMlsOptimalT n k c) : ℝ)) : ℝ) *
          (c ^ (k - classicalMlsOptimalT n k c) * polyCost) ≤
        2 * ((n : ℝ) + 1) * (2 - 1 / c) ^ n * polyCost := by
      intro k hk
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      obtain ⟨htk, hbd⟩ := classicalMlsOptimalT_spec hkn hc
      have hkt : (0 : ℝ) < (k.choose (classicalMlsOptimalT n k c) : ℝ) :=
        Nat.cast_pos.mpr (Nat.choose_pos htk)
      have hratio_ge1 : 1 ≤ (n.choose (classicalMlsOptimalT n k c) : ℝ) /
          (k.choose (classicalMlsOptimalT n k c) : ℝ) := by
        rw [one_le_div hkt]
        exact_mod_cast Nat.choose_le_choose _ hkn
      have hceil_le :
          (Nat.ceil ((n.choose (classicalMlsOptimalT n k c) : ℝ) /
            (k.choose (classicalMlsOptimalT n k c) : ℝ)) : ℝ) ≤
          2 * ((n.choose (classicalMlsOptimalT n k c) : ℝ) /
            (k.choose (classicalMlsOptimalT n k c) : ℝ)) := by
        have hlt := Nat.ceil_lt_add_one (by linarith : 0 ≤
          (n.choose (classicalMlsOptimalT n k c) : ℝ) /
            (k.choose (classicalMlsOptimalT n k c) : ℝ))
        linarith
      have hc_nonneg : 0 ≤ c ^ (k - classicalMlsOptimalT n k c) * polyCost := by
        have : 0 < c := by linarith
        positivity
      calc (Nat.ceil ((n.choose (classicalMlsOptimalT n k c) : ℝ) /
              (k.choose (classicalMlsOptimalT n k c) : ℝ)) : ℝ) *
              (c ^ (k - classicalMlsOptimalT n k c) * polyCost)
          ≤ (2 * ((n.choose (classicalMlsOptimalT n k c) : ℝ) /
              (k.choose (classicalMlsOptimalT n k c) : ℝ))) *
              (c ^ (k - classicalMlsOptimalT n k c) * polyCost) :=
            mul_le_mul_of_nonneg_right hceil_le hc_nonneg
        _ = 2 * (((n.choose (classicalMlsOptimalT n k c) : ℝ) /
              (k.choose (classicalMlsOptimalT n k c) : ℝ)) *
              c ^ (k - classicalMlsOptimalT n k c)) * polyCost := by ring
        _ ≤ 2 * (((n : ℝ) + 1) * (2 - 1 / c) ^ n) * polyCost := by
            refine mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hbd (by norm_num)) hpoly
        _ = 2 * ((n : ℝ) + 1) * (2 - 1 / c) ^ n * polyCost := by ring
    calc ∑ k ∈ Finset.range (n + 1), _
        ≤ ∑ _k ∈ Finset.range (n + 1), 2 * ((n : ℝ) + 1) * (2 - 1 / c) ^ n * polyCost :=
          Finset.sum_le_sum hterm
      _ = ((n : ℝ) + 1) * (2 * ((n : ℝ) + 1) * (2 - 1 / c) ^ n * polyCost) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          push_cast
          rfl
      _ = 2 * ((n : ℝ) + 1) ^ 2 * (2 - 1 / c) ^ n * polyCost := by ring

/-- Deterministic classical MLS algorithm using `blockSetInclusionFamily`: searches
`k ∈ {0, ..., n}` and checks every `X` in `blockSetInclusionFamily n k t*` for
`t* = classicalMlsOptimalT n k c`. -/
noncomputable def classicalMlsSubset {n : ℕ} {Φ : SubsetProblem n} {c polyCost : ℝ}
    (B : ExtensionSolver Φ c polyCost) : Option (Finset (Fin n)) :=
  (List.range (n + 1)).findSome? fun k ↦
    let t := classicalMlsOptimalT n k c
    (blockSetInclusionFamily n k t).toList.findSome? fun X ↦
      (B.run X (k - t)).map fun Y ↦ X ∪ Y

/-- Worst-case cost of deterministic classical MLS across `k ∈ {0, ..., n}` (including both
set-inclusion family construction steps and extension-solver calls). -/
noncomputable def classicalMlsSubsetCost {n : ℕ} {Φ : SubsetProblem n} {c polyCost : ℝ}
    (B : ExtensionSolver Φ c polyCost) : ℝ :=
  ∑ k ∈ Finset.range (n + 1),
    let t := classicalMlsOptimalT n k c
    ((blockSetInclusionFamilySteps n k t : ℝ) +
      ∑ X ∈ blockSetInclusionFamily n k t, B.cost X (k - t))

/-- **Deterministic Classical MLS theorem** (combining Theorem 1 and Lemma 3):
`classicalMlsSubset B` is sound and complete (finds a feasible solution iff one exists), with
worst-case cost at most
`(n + 1) ^ 2 * (2 - 1 / c) ^ n * 2 ^ (subexpSizeExp n) * (2 ^ (subexpTimeExp n) + polyCost)`. -/
theorem classicalMlsSubset_spec {n : ℕ} {Φ : SubsetProblem n} {c polyCost : ℝ}
    (hc : 1 < c) (hpoly : 0 ≤ polyCost) (B : ExtensionSolver Φ c polyCost) :
    (∀ S, classicalMlsSubset B = some S → Φ.feasible S) ∧
      ((∃ S, Φ.feasible S) → (classicalMlsSubset B).isSome) ∧
      classicalMlsSubsetCost B ≤
        ((n : ℝ) + 1) ^ 2 * (2 - 1 / c) ^ n * (2 : ℝ) ^ subexpSizeExp n *
          ((2 : ℝ) ^ subexpTimeExp n + polyCost) := by
  refine ⟨?_, ?_, ?_⟩
  · intro S hS
    simp only [classicalMlsSubset, List.findSome?_eq_some_iff] at hS
    rcases hS with ⟨_, k, _, _, hk_some, _⟩
    rcases hk_some with ⟨_, X, _, _, hX_some, _⟩
    simp only [Option.map_eq_some_iff] at hX_some
    rcases hX_some with ⟨Y, hY, rfl⟩
    exact (B.sound X _ Y hY).2.2
  · rintro ⟨S, hS⟩
    have hkn : S.card ≤ n := by simpa [Fintype.card_fin] using Finset.card_le_univ S
    obtain ⟨htk, _⟩ := classicalMlsOptimalT_spec hkn hc
    obtain ⟨hfam, _, _⟩ := blockSetInclusionFamily_spec htk hkn
    obtain ⟨X, hX_mem, hXS⟩ := hfam.exists_subset S rfl
    have hXcard : X.card = classicalMlsOptimalT n S.card c := hfam.card_eq X hX_mem
    obtain ⟨Y, hY, _⟩ := B.succeeds_of_subset (k := S.card - classicalMlsOptimalT n S.card c)
      hS hXS (by omega)
    have hinner :
        ((blockSetInclusionFamily n S.card (classicalMlsOptimalT n S.card c)).toList.findSome?
          fun X' ↦ (B.run X' (S.card - classicalMlsOptimalT n S.card c)).map
            (fun Y' ↦ X' ∪ Y')).isSome :=
      list_findSome?_isSome_of_mem (Finset.mem_toList.mpr hX_mem) (by simp [hY])
    exact list_findSome?_isSome_of_mem (List.mem_range.mpr (Nat.lt_succ_of_le hkn)) hinner
  · have hterm : ∀ k ∈ Finset.range (n + 1),
        ((blockSetInclusionFamilySteps n k (classicalMlsOptimalT n k c) : ℝ) +
          ∑ X ∈ blockSetInclusionFamily n k (classicalMlsOptimalT n k c),
            B.cost X (k - classicalMlsOptimalT n k c)) ≤
        ((n : ℝ) + 1) * (2 - 1 / c) ^ n * (2 : ℝ) ^ subexpSizeExp n *
          ((2 : ℝ) ^ subexpTimeExp n + polyCost) := by
      intro k hk
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      obtain ⟨htk, hbd⟩ := classicalMlsOptimalT_spec hkn hc
      obtain ⟨_, hcard, hsteps⟩ := blockSetInclusionFamily_spec htk hkn
      have hcost_sum :
          ∑ X ∈ blockSetInclusionFamily n k (classicalMlsOptimalT n k c),
            B.cost X (k - classicalMlsOptimalT n k c) ≤
          ((blockSetInclusionFamily n k (classicalMlsOptimalT n k c)).card : ℝ) *
            (c ^ (k - classicalMlsOptimalT n k c) * polyCost) := by
        calc ∑ X ∈ blockSetInclusionFamily n k (classicalMlsOptimalT n k c),
                B.cost X (k - classicalMlsOptimalT n k c)
            ≤ ∑ _X ∈ blockSetInclusionFamily n k (classicalMlsOptimalT n k c),
                c ^ (k - classicalMlsOptimalT n k c) * polyCost :=
              Finset.sum_le_sum fun X _ ↦ B.cost_le X _
          _ = ((blockSetInclusionFamily n k (classicalMlsOptimalT n k c)).card : ℝ) *
                (c ^ (k - classicalMlsOptimalT n k c) * polyCost) := by
              rw [Finset.sum_const, nsmul_eq_mul]
      have hc_ge1 : (1 : ℝ) ≤ c ^ (k - classicalMlsOptimalT n k c) := one_le_pow₀ hc.le
      calc (blockSetInclusionFamilySteps n k (classicalMlsOptimalT n k c) : ℝ) +
              ∑ X ∈ blockSetInclusionFamily n k (classicalMlsOptimalT n k c),
                B.cost X (k - classicalMlsOptimalT n k c)
          ≤ ((blockSetInclusionFamily n k (classicalMlsOptimalT n k c)).card : ℝ) *
              (2 : ℝ) ^ subexpTimeExp n +
            ((blockSetInclusionFamily n k (classicalMlsOptimalT n k c)).card : ℝ) *
              (c ^ (k - classicalMlsOptimalT n k c) * polyCost) := add_le_add hsteps hcost_sum
        _ ≤ ((blockSetInclusionFamily n k (classicalMlsOptimalT n k c)).card : ℝ) *
              (c ^ (k - classicalMlsOptimalT n k c) * ((2 : ℝ) ^ subexpTimeExp n + polyCost)) := by
            have h1 : (2 : ℝ) ^ subexpTimeExp n ≤
                c ^ (k - classicalMlsOptimalT n k c) * (2 : ℝ) ^ subexpTimeExp n :=
              le_mul_of_one_le_left (by positivity) hc_ge1
            have h2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg
              (α := ℝ) (blockSetInclusionFamily n k (classicalMlsOptimalT n k c)).card)
            linarith
        _ ≤ (((n.choose (classicalMlsOptimalT n k c) : ℝ) /
              (k.choose (classicalMlsOptimalT n k c) : ℝ)) * (2 : ℝ) ^ subexpSizeExp n) *
              (c ^ (k - classicalMlsOptimalT n k c) * ((2 : ℝ) ^ subexpTimeExp n + polyCost)) :=
            mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = (((n.choose (classicalMlsOptimalT n k c) : ℝ) /
              (k.choose (classicalMlsOptimalT n k c) : ℝ)) *
              c ^ (k - classicalMlsOptimalT n k c)) *
              ((2 : ℝ) ^ subexpSizeExp n * ((2 : ℝ) ^ subexpTimeExp n + polyCost)) := by ring
        _ ≤ (((n : ℝ) + 1) * (2 - 1 / c) ^ n) *
              ((2 : ℝ) ^ subexpSizeExp n * ((2 : ℝ) ^ subexpTimeExp n + polyCost)) :=
            mul_le_mul_of_nonneg_right hbd (by positivity)
        _ = ((n : ℝ) + 1) * (2 - 1 / c) ^ n * (2 : ℝ) ^ subexpSizeExp n *
              ((2 : ℝ) ^ subexpTimeExp n + polyCost) := by ring
    calc classicalMlsSubsetCost B
        ≤ ∑ _k ∈ Finset.range (n + 1),
            ((n : ℝ) + 1) * (2 - 1 / c) ^ n * (2 : ℝ) ^ subexpSizeExp n *
              ((2 : ℝ) ^ subexpTimeExp n + polyCost) := Finset.sum_le_sum hterm
      _ = ((n : ℝ) + 1) ^ 2 * (2 - 1 / c) ^ n * (2 : ℝ) ^ subexpSizeExp n *
            ((2 : ℝ) ^ subexpTimeExp n + polyCost) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          push_cast
          ring

end ClassicalMLS

end Papers.arxiv_2606_18807
