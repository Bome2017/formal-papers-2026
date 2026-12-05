module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shravan Mehra, Sagnik Mukhopadhyay, Vihan
   Shah, "Bipartite Matching with Few Rounds of Demand Queries", arXiv:2610.18777,
   https://arxiv.org/abs/2610.18777. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_18777.DeterministicUpper

import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deterministic Lower Bounds, Corollaries, and Demand-OR Threshold

Formalizes Sections 6.2–6.4 (`deterministic.tex`) of "Bipartite Matching with Few Rounds of
Demand Queries" (`arXiv:2610.18777`).

## Main results

- `partial_hitting_set` (`lem:partial-hitting-set`):
  existence of a small set hitting all but at most `n / (8 k)` members of a family of `θ`-sets.
- `deterministic_completions` (`lem:deterministic-completions`):
  adversary producing indistinguishable completions `G_small` and `G_large` with
  `μ(G_large) ≥ ⌊n / 2⌋` and small right-side vertex cover of `G_small`.
- `deterministic_tradeoff_infeasible`, `deterministic_tradeoff_upper`,
  `deterministic_tradeoff_lower`, `deterministic_tradeoff_fixed_k` (`thm:deterministic-tradeoff`).
- `deterministic_round_complexity_upper`, `deterministic_round_complexity_lower`
  (`cor:deterministic-round-complexity`).
- `deterministic_exponents_upper`, `deterministic_exponents_lower` (`cor:deterministic-exponents`).
- `deterministic_certificates_upper`, `deterministic_certificates_lower_fractional`,
  `deterministic_certificates_lower_vertexCover` (`cor:deterministic-certificates`).
- `deterministic_or_tradeoff_upper`, `deterministic_or_tradeoff_lower`,
  `deterministic_or_const_approx_query_upper`, `deterministic_or_const_approx_query_lower`
  (`thm:deterministic-or-tradeoff`).
- `deterministic_or_one_round_lower`, `deterministic_or_one_round_upper`
  (`thm:deterministic-or-one-round`).
-/

public section

namespace Papers.arxiv_2610_18777

open Cslib.Algorithms.Lean.MaxFlow

/-! ### Lemma `lem:partial-hitting-set` -/

private lemma choose_sub_le_one_sub_div_pow_mul_choose {n θ h : ℕ} (hn : 1 ≤ n) (hθ : θ ≤ n)
    (hh : h ≤ n) :
    ((n - θ).choose h : ℝ) ≤ (1 - (θ : ℝ) / n) ^ h * (n.choose h : ℝ) := by
  induction h with
  | zero => simp
  | succ h ih =>
    have hh' : h ≤ n := by omega
    have hprev := ih hh'
    have hrec1 : ((n - θ).choose (h + 1) : ℝ) * (h + 1 : ℝ) =
        ((n - θ).choose h : ℝ) * ((n - θ - h : ℕ) : ℝ) := by
      have hnat : (n - θ).choose (h + 1) * (h + 1) = (n - θ).choose h * (n - θ - h) :=
        Nat.choose_succ_right_eq (n - θ) h
      exact_mod_cast hnat
    have hrec2 : (n.choose (h + 1) : ℝ) * (h + 1 : ℝ) =
        (n.choose h : ℝ) * ((n - h : ℕ) : ℝ) := by
      have hnat : n.choose (h + 1) * (h + 1) = n.choose h * (n - h) :=
        Nat.choose_succ_right_eq n h
      exact_mod_cast hnat
    have hstep : ((n - θ - h : ℕ) : ℝ) ≤ (1 - (θ : ℝ) / n) * ((n - h : ℕ) : ℝ) := by
      by_cases hle : h + θ ≤ n
      · have hn0 : (0 : ℝ) < n := by positivity
        have h1 : ((n - θ - h : ℕ) : ℝ) = (n : ℝ) - θ - h := by
          have : θ + h ≤ n := by omega
          rw [Nat.cast_sub (by omega), Nat.cast_sub hθ]
        have h2 : ((n - h : ℕ) : ℝ) = (n : ℝ) - h := Nat.cast_sub hh'
        rw [h1, h2]
        have hdiff : (1 - (θ : ℝ) / n) * ((n : ℝ) - h) - ((n : ℝ) - θ - h) =
            (θ : ℝ) * h / n := by
          field_simp; ring
        have hnn : 0 ≤ (θ : ℝ) * h / n := by positivity
        linarith
      · have hzero : n - θ - h = 0 := by omega
        rw [hzero, Nat.cast_zero]
        have h1sub : 0 ≤ 1 - (θ : ℝ) / n := by
          have : (θ : ℝ) / n ≤ 1 :=
            (div_le_one (by positivity : (0 : ℝ) < n)).mpr (by exact_mod_cast hθ)
          linarith
        positivity
    have hh1pos : (0 : ℝ) < (h + 1 : ℝ) := by positivity
    have h1sub_nn : 0 ≤ 1 - (θ : ℝ) / n := by
      have : (θ : ℝ) / n ≤ 1 :=
        (div_le_one (by positivity : (0 : ℝ) < n)).mpr (by exact_mod_cast hθ)
      linarith
    have hmul : ((n - θ).choose (h + 1) : ℝ) * (h + 1 : ℝ) ≤
        ((1 - (θ : ℝ) / n) ^ (h + 1) * (n.choose (h + 1) : ℝ)) * (h + 1 : ℝ) := by
      calc
        ((n - θ).choose (h + 1) : ℝ) * (h + 1 : ℝ)
            = ((n - θ).choose h : ℝ) * ((n - θ - h : ℕ) : ℝ) := hrec1
        _ ≤ ((1 - (θ : ℝ) / n) ^ h * (n.choose h : ℝ)) *
              ((1 - (θ : ℝ) / n) * ((n - h : ℕ) : ℝ)) :=
            mul_le_mul hprev hstep (Nat.cast_nonneg _) (by positivity)
        _ = (1 - (θ : ℝ) / n) ^ (h + 1) * ((n.choose h : ℝ) * ((n - h : ℕ) : ℝ)) := by
            rw [pow_succ]; ring
        _ = (1 - (θ : ℝ) / n) ^ (h + 1) * ((n.choose (h + 1) : ℝ) * (h + 1 : ℝ)) := by
            rw [hrec2]
        _ = ((1 - (θ : ℝ) / n) ^ (h + 1) * (n.choose (h + 1) : ℝ)) * (h + 1 : ℝ) := by ring
    exact le_of_mul_le_mul_right hmul hh1pos

/-- **Lemma `lem:partial-hitting-set`** (`deterministic.tex:264`):
Let `S : Fin m → Finset (Fin n)` be an indexed family of `m ≤ q` subsets of `Fin n`, each of size
at least `θ ≥ 1`, and suppose `k q ≥ n`. Then there exists `T ⊆ Fin n` of size at most
`h = min n ⌈(n / θ) log(16 k q / n)⌉` that misses at most `n / (8 k)` members of `S`. -/
theorem partial_hitting_set {n k q m θ : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hkq : n ≤ k * q)
    (hmq : m ≤ q) (hθ : 1 ≤ θ) (S : Fin m → Finset (Fin n)) (hS : ∀ i, θ ≤ (S i).card) :
    let h := min n ⌈((n : ℝ) / θ) * Real.log (16 * (k : ℝ) * q / n)⌉₊
    ∃ T : Finset (Fin n), T.card ≤ h ∧
      ((Finset.univ.filter fun i : Fin m ↦ Disjoint T (S i)).card : ℝ) ≤ (n : ℝ) / (8 * k) := by
  have _ := hkq
  intro h
  by_cases hhn : h = n
  · refine ⟨Finset.univ, by simp [hhn], ?_⟩
    have hemp : (Finset.univ.filter fun i : Fin m ↦ Disjoint (Finset.univ : Finset (Fin n)) (S i)) =
        ∅ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro hdisj
      have hcard0 : (S i).card = 0 := by
        have hsub : S i ⊆ Finset.univ := Finset.subset_univ _
        have := Finset.disjoint_iff_inter_eq_empty.mp hdisj
        rw [Finset.univ_inter] at this
        simp [this]
      have := hS i
      omega
    rw [hemp, Finset.card_empty, Nat.cast_zero]
    positivity
  · have hlt : h < n := lt_of_le_of_ne (min_le_left _ _) hhn
    by_cases hm0 : m = 0
    · refine ⟨∅, by simp, ?_⟩
      have hemp : (Finset.univ.filter fun i : Fin m ↦ Disjoint (∅ : Finset (Fin n)) (S i)) = ∅ := by
        ext i; exact Fin.elim0 (hm0 ▸ i)
      rw [hemp, Finset.card_empty, Nat.cast_zero]
      positivity
    · have h0 : 0 < m := Nat.pos_of_ne_zero hm0
      have hθn : θ ≤ n :=
        (hS ⟨0, h0⟩).trans (by simpa using Finset.card_le_univ (S ⟨0, h0⟩))
      have hq1 : 1 ≤ q := lt_of_lt_of_le h0 hmq
      have hceil_eq : h = ⌈((n : ℝ) / θ) * Real.log (16 * (k : ℝ) * q / n)⌉₊ := by
        have hle_right : h ≤ ⌈((n : ℝ) / θ) * Real.log (16 * (k : ℝ) * q / n)⌉₊ := min_le_right _ _
        have : ¬ n ≤ ⌈((n : ℝ) / θ) * Real.log (16 * (k : ℝ) * q / n)⌉₊ := by
          intro hge
          have : h = n := min_eq_left hge
          exact hhn this
        exact min_eq_right (le_of_not_ge this)
      have hh_lb : ((n : ℝ) / θ) * Real.log (16 * (k : ℝ) * q / n) ≤ (h : ℝ) := by
        rw [hceil_eq]; exact Nat.le_ceil _
      set F : Finset (Finset (Fin n)) := Finset.powersetCard h (Finset.univ : Finset (Fin n))
      have hFcard : F.card = n.choose h := by
        simp [F]
      have hFpos : 0 < F.card := by
        rw [hFcard]
        exact Nat.choose_pos hlt.le
      have hFne : F.Nonempty := Finset.card_pos.mp hFpos
      -- Double count `∑ T ∈ F, #{i | Disjoint T (S i)}`.
      have hdouble : (∑ T ∈ F, (Finset.univ.filter fun i : Fin m ↦ Disjoint T (S i)).card) =
          ∑ i : Fin m, (F.filter fun T ↦ Disjoint T (S i)).card := by
        simp only [Finset.card_filter]
        rw [Finset.sum_comm]
      have hfiber : ∀ i : Fin m, (F.filter fun T ↦ Disjoint T (S i)).card ≤ (n - θ).choose h := by
        intro i
        have heq : (F.filter fun T ↦ Disjoint T (S i)) = Finset.powersetCard h (S i)ᶜ := by
          ext T
          simp only [F, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
            Finset.subset_compl_iff_disjoint_right, and_comm]
        rw [heq, Finset.card_powersetCard, Finset.card_compl, Fintype.card_fin]
        exact Nat.choose_le_choose h (Nat.sub_le_sub_left (hS i) n)
      have hchoose_ratio : ((n - θ).choose h : ℝ) ≤
          (n : ℝ) / (16 * (k : ℝ) * q) * (n.choose h : ℝ) := by
        have h1 := choose_sub_le_one_sub_div_pow_mul_choose hn hθn hlt.le
        have h2 : (1 - (θ : ℝ) / n) ^ h ≤ Real.exp (-((h : ℝ) * ((θ : ℝ) / n))) :=
          Real.one_sub_pow_le_exp
            ((div_le_one (by positivity : (0 : ℝ) < n)).mpr (by exact_mod_cast hθn)) le_rfl
        have h3 : Real.log (16 * (k : ℝ) * q / n) ≤ (h : ℝ) * ((θ : ℝ) / n) := by
          have hθpos : (0 : ℝ) < θ := by positivity
          have hnpos : (0 : ℝ) < n := by positivity
          have hmul := mul_le_mul_of_nonneg_right hh_lb (by positivity : (0 : ℝ) ≤ (θ : ℝ) / n)
          have hcancel : ((n : ℝ) / θ) * Real.log (16 * (k : ℝ) * q / n) * ((θ : ℝ) / n) =
              Real.log (16 * (k : ℝ) * q / n) := by
            field_simp
          linarith
        have h4 : Real.exp (-((h : ℝ) * ((θ : ℝ) / n))) ≤ (n : ℝ) / (16 * (k : ℝ) * q) := by
          have hargpos : 0 < 16 * (k : ℝ) * q / n := by positivity
          calc
            Real.exp (-((h : ℝ) * ((θ : ℝ) / n)))
                ≤ Real.exp (-Real.log (16 * (k : ℝ) * q / n)) := Real.exp_le_exp.mpr (by linarith)
            _ = (16 * (k : ℝ) * q / n)⁻¹ := by rw [Real.exp_neg, Real.exp_log hargpos]
            _ = (n : ℝ) / (16 * (k : ℝ) * q) := by field_simp
        exact h1.trans (mul_le_mul_of_nonneg_right (h2.trans h4) (Nat.cast_nonneg _))
      have hsum_bound :
          (∑ T ∈ F, ((Finset.univ.filter fun i : Fin m ↦ Disjoint T (S i)).card : ℝ)) ≤
            (F.card : ℝ) * ((n : ℝ) / (8 * k)) := by
        have h1 : (∑ T ∈ F, ((Finset.univ.filter fun i : Fin m ↦ Disjoint T (S i)).card : ℝ)) =
            ∑ i : Fin m, ((F.filter fun T ↦ Disjoint T (S i)).card : ℝ) := by
          exact_mod_cast hdouble
        rw [h1]
        calc
          ∑ i : Fin m, ((F.filter fun T ↦ Disjoint T (S i)).card : ℝ)
              ≤ ∑ _i : Fin m, ((n - θ).choose h : ℝ) :=
                Finset.sum_le_sum fun i _ ↦ by exact_mod_cast hfiber i
          _ = (m : ℝ) * ((n - θ).choose h : ℝ) := by simp
          _ ≤ (q : ℝ) * ((n : ℝ) / (16 * (k : ℝ) * q) * (n.choose h : ℝ)) :=
                mul_le_mul (by exact_mod_cast hmq) hchoose_ratio (Nat.cast_nonneg _) (by positivity)
          _ = (n.choose h : ℝ) * ((n : ℝ) / (16 * k)) := by
                have hq0 : (q : ℝ) ≠ 0 := by positivity
                field_simp
          _ ≤ (F.card : ℝ) * ((n : ℝ) / (8 * k)) := by
                rw [hFcard]
                refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
                have : (0 : ℝ) < k := by positivity
                have : (0 : ℝ) ≤ (n : ℝ) / k := by positivity
                linarith [show (n : ℝ) / (16 * k) = ((n : ℝ) / k) / 16 by ring,
                  show (n : ℝ) / (8 * k) = ((n : ℝ) / k) / 8 by ring]
      -- Pigeonhole: some `T ∈ F` attains at most the average `n / (8 k)`.
      have hex : ∃ T ∈ F,
          ((Finset.univ.filter fun i : Fin m ↦ Disjoint T (S i)).card : ℝ) ≤ (n : ℝ) / (8 * k) := by
        by_contra hall
        push Not at hall
        have hgt : (F.card : ℝ) * ((n : ℝ) / (8 * k)) <
            ∑ T ∈ F, ((Finset.univ.filter fun i : Fin m ↦ Disjoint T (S i)).card : ℝ) := by
          calc
            (F.card : ℝ) * ((n : ℝ) / (8 * k))
                = ∑ _T ∈ F, ((n : ℝ) / (8 * k)) := by simp
            _ < ∑ T ∈ F, ((Finset.univ.filter fun i : Fin m ↦ Disjoint T (S i)).card : ℝ) :=
                Finset.sum_lt_sum_of_nonempty hFne hall
        linarith
      obtain ⟨T, hTF, hTmiss⟩ := hex
      exact ⟨T, (Finset.mem_powersetCard.mp hTF).2.le, hTmiss⟩

/-! ### Lemma `lem:deterministic-completions` -/

section Adversary

/-- Partial graph state maintained by the deterministic adversary. -/
private structure AdvState (n : ℕ) where
  /-- Fixed/undecided status of each pair `(u, v) ∈ L × R`. -/
  entry : Fin n × Fin n → Option Bool
  /-- Currently active left vertices `A_r`. -/
  active : Finset (Fin n)
  /-- Accumulated right-side cover `T_{≤ r}`. -/
  coverT : Finset (Fin n)
  /-- Pairs fixed absent while answering queries to active vertices. -/
  qAbs : Finset (Fin n × Fin n)
  /-- Left vertices retired due to missed prefixes. -/
  missRet : Finset (Fin n)

/-- A graph `G` completes a partial assignment `entry` if it agrees on all fixed entries. -/
private def IsCompletion {n : ℕ} (entry : Fin n × Fin n → Option Bool)
    (G : BipartiteGraph n) : Prop :=
  ∀ e b, entry e = some b → G e = b

/-- Small completion: make all undecided pairs absent (`false`). -/
private def smallCompletion {n : ℕ} (entry : Fin n × Fin n → Option Bool) : BipartiteGraph n :=
  fun e ↦ (entry e).getD false

/-- Large completion: make all undecided pairs present (`true`). -/
private def largeCompletion {n : ℕ} (entry : Fin n × Fin n → Option Bool) : BipartiteGraph n :=
  fun e ↦ (entry e).getD true

private lemma isCompletion_smallCompletion {n : ℕ} (entry : Fin n × Fin n → Option Bool) :
    IsCompletion entry (smallCompletion entry) := by
  intro e b h
  simp [smallCompletion, h]

private lemma isCompletion_largeCompletion {n : ℕ} (entry : Fin n × Fin n → Option Bool) :
    IsCompletion entry (largeCompletion entry) := by
  intro e b h
  simp [largeCompletion, h]

/-- Partial-graph refinement (`entry₁ ⊑ entry₂`): no fixed pair is ever changed. -/
private def Refines {n : ℕ} (e₁ e₂ : Fin n × Fin n → Option Bool) : Prop :=
  ∀ p b, e₁ p = some b → e₂ p = some b

private lemma Refines.refl {n : ℕ} (e : Fin n × Fin n → Option Bool) : Refines e e :=
  fun _ _ h ↦ h

private lemma Refines.trans {n : ℕ} {e₁ e₂ e₃ : Fin n × Fin n → Option Bool}
    (h₁ : Refines e₁ e₂) (h₂ : Refines e₂ e₃) : Refines e₁ e₃ :=
  fun p b h ↦ h₂ p b (h₁ p b h)

private lemma Refines.isCompletion {n : ℕ} {e₁ e₂ : Fin n × Fin n → Option Bool}
    (hr : Refines e₁ e₂) {G : BipartiteGraph n} (hG : IsCompletion e₂ G) : IsCompletion e₁ G :=
  fun p b h ↦ hG p b (hr p b h)

/-- First `true` position in `qr.perm` for `entry`, if any. -/
private def firstPresentPos {n : ℕ} (entry : Fin n × Fin n → Option Bool) (qr : DemandQuery n) :
    Option (Fin n) :=
  let hits := Finset.univ.filter fun i : Fin n ↦ entry (qr.u, qr.perm i) = some true
  if h : hits.Nonempty then some (hits.min' h) else none

/-- Undecided positions before the first `true` position (or all undecided positions if none) in
`qr.perm`. -/
private def undecidedBeforePresent {n : ℕ} (entry : Fin n × Fin n → Option Bool)
    (qr : DemandQuery n) : List (Fin n) :=
  (List.finRange n).filter fun i ↦
    match firstPresentPos entry qr with
    | some p => decide (entry (qr.u, qr.perm i) = none ∧ i < p)
    | none => decide (entry (qr.u, qr.perm i) = none)

private lemma mem_undecidedBeforePresent {n : ℕ} {entry : Fin n × Fin n → Option Bool}
    {qr : DemandQuery n} {i : Fin n} :
    i ∈ undecidedBeforePresent entry qr ↔
      entry (qr.u, qr.perm i) = none ∧
        ∀ p, firstPresentPos entry qr = some p → i < p := by
  unfold undecidedBeforePresent
  rw [List.mem_filter]
  simp only [List.mem_finRange, true_and]
  cases hfp : firstPresentPos entry qr with
  | none => simp
  | some p => simp

/-- Prefix set of right endpoints of the first `θ` undecided entries before the first present
entry. -/
private def longPrefix {n : ℕ} (entry : Fin n × Fin n → Option Bool) (qr : DemandQuery n)
    (θ : ℕ) : Finset (Fin n) :=
  ((undecidedBeforePresent entry qr).take θ).map qr.perm |>.toFinset

private lemma card_longPrefix {n : ℕ} (entry : Fin n × Fin n → Option Bool) (qr : DemandQuery n)
    (θ : ℕ) (hlong : θ ≤ (undecidedBeforePresent entry qr).length) :
    (longPrefix entry qr θ).card = θ := by
  have hnd1 : (undecidedBeforePresent entry qr).Nodup := (List.nodup_finRange n).filter _
  have hnd2 : ((undecidedBeforePresent entry qr).take θ).Nodup := hnd1.take
  have hnd3 : (((undecidedBeforePresent entry qr).take θ).map qr.perm).Nodup :=
    hnd2.map qr.perm.injective
  rw [longPrefix, List.toFinset_card_of_nodup hnd3, List.length_map, List.length_take,
    Nat.min_eq_left hlong]

/-- Retire a set `U` of left vertices by fixing all their undecided incident pairs to `false`. -/
private def retireVertices {n : ℕ} (entry : Fin n × Fin n → Option Bool) (U : Finset (Fin n)) :
    Fin n × Fin n → Option Bool :=
  fun p ↦ if p.1 ∈ U ∧ entry p = none then some false else entry p

private lemma refines_retireVertices {n : ℕ} (entry : Fin n × Fin n → Option Bool)
    (U : Finset (Fin n)) : Refines entry (retireVertices entry U) := by
  intro p b h
  simp [retireVertices, h]

/-- Commit all undecided pairs from `A` into `T` as `true`. -/
private def commitPositive {n : ℕ} (entry : Fin n × Fin n → Option Bool)
    (A T : Finset (Fin n)) : Fin n × Fin n → Option Bool :=
  fun p ↦ if p.1 ∈ A ∧ p.2 ∈ T ∧ entry p = none then some true else entry p

private lemma refines_commitPositive {n : ℕ} (entry : Fin n × Fin n → Option Bool)
    (A T : Finset (Fin n)) : Refines entry (commitPositive entry A T) := by
  intro p b h
  simp [commitPositive, h]

/-- Answer a batch of queries against a partial graph after positive commitments have been made:
for each query `qr`, if `firstPresentPos entry qr = some p`, answer `some (qr.perm p)` and fix
all preceding undecided pairs absent (recording them in `qAbs` when `qr.u ∈ A`); otherwise answer
`none` and fix all remaining undecided pairs in row `qr.u` absent. -/
private def answerQueryOne {n : ℕ} (A : Finset (Fin n)) (qr : DemandQuery n)
    (st : (Fin n × Fin n → Option Bool) × Finset (Fin n × Fin n)) :
    ((Fin n × Fin n → Option Bool) × Finset (Fin n × Fin n)) × Option (Fin n) :=
  let entry := st.1
  let qAbs := st.2
  match firstPresentPos entry qr with
  | some p =>
      let newAbs : Finset (Fin n × Fin n) :=
        (Finset.univ.filter fun i : Fin n ↦ i < p ∧ entry (qr.u, qr.perm i) = none).image
          fun i ↦ (qr.u, qr.perm i)
      let entry' : Fin n × Fin n → Option Bool := fun e ↦
        if e ∈ newAbs then some false else entry e
      let qAbs' := if qr.u ∈ A then qAbs ∪ newAbs else qAbs
      ((entry', qAbs'), some (qr.perm p))
  | none =>
      let newAbs : Finset (Fin n × Fin n) :=
        (Finset.univ.filter fun i : Fin n ↦ entry (qr.u, qr.perm i) = none).image
          fun i ↦ (qr.u, qr.perm i)
      let entry' : Fin n × Fin n → Option Bool := fun e ↦
        if e ∈ newAbs then some false else entry e
      let qAbs' := if qr.u ∈ A then qAbs ∪ newAbs else qAbs
      ((entry', qAbs'), none)

private lemma answerQueryOne_spec {n : ℕ} (A : Finset (Fin n)) (qr : DemandQuery n)
    (entry : Fin n × Fin n → Option Bool) (qAbs : Finset (Fin n × Fin n))
    (hretired : ∀ u ∉ A, ∀ v, entry (u, v) ≠ none) :
    let res := answerQueryOne A qr (entry, qAbs)
    Refines entry res.1.1 ∧
      (∀ e, res.1.1 e = some true ↔ entry e = some true) ∧
      (∀ G, IsCompletion res.1.1 G → dem G qr = res.2) ∧
      (∀ e, entry e = none → res.1.1 e = some false → e ∈ res.1.2) ∧
      res.1.2.card ≤ qAbs.card + (undecidedBeforePresent entry qr).length := by
  dsimp only [answerQueryOne]
  cases hfp : firstPresentPos entry qr with
  | some p =>
    set newAbs : Finset (Fin n × Fin n) :=
      (Finset.univ.filter fun i : Fin n ↦ i < p ∧ entry (qr.u, qr.perm i) = none).image
        fun i ↦ (qr.u, qr.perm i)
    set entry' : Fin n × Fin n → Option Bool := fun e ↦
      if e ∈ newAbs then some false else entry e
    set qAbs' := if qr.u ∈ A then qAbs ∪ newAbs else qAbs
    have hnew_none : ∀ e ∈ newAbs, entry e = none := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨i, hi, rfl⟩
      exact (Finset.mem_filter.mp hi).2.2
    have hfp_true : entry (qr.u, qr.perm p) = some true := by
      unfold firstPresentPos at hfp
      dsimp only at hfp
      split_ifs at hfp with hne
      · simp only [Option.some.injEq] at hfp
        subst hfp
        have hmem := Finset.min'_mem _ hne
        exact (Finset.mem_filter.mp hmem).2
    have hfp_lt : ∀ i : Fin n, i < p → entry (qr.u, qr.perm i) ≠ some true := by
      intro i hip htr
      unfold firstPresentPos at hfp
      dsimp only at hfp
      split_ifs at hfp with hne
      · simp only [Option.some.injEq] at hfp
        have hle := Finset.min'_le
          (Finset.univ.filter fun j : Fin n ↦ entry (qr.u, qr.perm j) = some true) i
          (Finset.mem_filter.mpr ⟨Finset.mem_univ i, htr⟩)
        rw [hfp] at hle
        exact not_lt_of_ge hle hip
    have href : Refines entry entry' := by
      intro e b h
      have hnot : e ∉ newAbs := fun hm ↦ by
        rw [hnew_none e hm] at h; exact absurd h (by simp)
      simp [entry', hnot, h]
    have htrue_iff : ∀ e, entry' e = some true ↔ entry e = some true := by
      intro e
      by_cases he : e ∈ newAbs
      · simp [entry', he, hnew_none e he]
      · simp [entry', he]
    have hdem : ∀ G, IsCompletion entry' G → dem G qr = some (qr.perm p) := by
      intro G hG
      rw [dem_eq_some_iff]
      refine ⟨hG _ true (href _ true hfp_true), fun w hw ↦ ?_⟩
      rw [Equiv.symm_apply_apply] at hw
      set i := qr.perm.symm w
      have hw_eq : qr.perm i = w := Equiv.apply_symm_apply qr.perm w
      rw [← hw_eq]
      have hne_t : entry (qr.u, qr.perm i) ≠ some true := hfp_lt i hw
      cases he : entry (qr.u, qr.perm i) with
      | none =>
        have hmem : (qr.u, qr.perm i) ∈ newAbs :=
          Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hw, he⟩, rfl⟩
        exact hG _ false (by simp [entry', hmem])
      | some b =>
        cases b
        · exact hG _ false (href _ false he)
        · exact absurd he hne_t
    have hqabs_mem : ∀ e, entry e = none → entry' e = some false → e ∈ qAbs' := by
      intro e henone he'
      have hmem : e ∈ newAbs := by
        by_contra hnot
        simp [entry', hnot, henone] at he'
      have huA : qr.u ∈ A := by
        rcases Finset.mem_image.mp hmem with ⟨i, _, rfl⟩
        by_contra hnotA
        exact hretired qr.u hnotA (qr.perm i) henone
      simp only [qAbs', huA, ↓reduceIte]
      exact Finset.mem_union_right _ hmem
    have hcard : qAbs'.card ≤ qAbs.card + (undecidedBeforePresent entry qr).length := by
      dsimp only [qAbs']
      split_ifs
      · refine (Finset.card_union_le qAbs newAbs).trans (Nat.add_le_add_left ?_ _)
        have hnew_card : newAbs.card ≤
            (Finset.univ.filter fun i : Fin n ↦ i < p ∧ entry (qr.u, qr.perm i) = none).card :=
          Finset.card_image_le
        have hfilt_eq :
            (Finset.univ.filter fun i : Fin n ↦ i < p ∧ entry (qr.u, qr.perm i) = none) =
              (undecidedBeforePresent entry qr).toFinset := by
          ext i
          rw [Finset.mem_filter, List.mem_toFinset, mem_undecidedBeforePresent]
          simp [hfp, and_comm]
        rw [hfilt_eq] at hnew_card
        exact hnew_card.trans (List.toFinset_card_le _)
      · omega
    exact ⟨href, htrue_iff, hdem, hqabs_mem, hcard⟩
  | none =>
    set newAbs : Finset (Fin n × Fin n) :=
      (Finset.univ.filter fun i : Fin n ↦ entry (qr.u, qr.perm i) = none).image
        fun i ↦ (qr.u, qr.perm i)
    set entry' : Fin n × Fin n → Option Bool := fun e ↦
      if e ∈ newAbs then some false else entry e
    set qAbs' := if qr.u ∈ A then qAbs ∪ newAbs else qAbs
    have hnew_none : ∀ e ∈ newAbs, entry e = none := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨i, hi, rfl⟩
      exact (Finset.mem_filter.mp hi).2
    have hno_true : ∀ i : Fin n, entry (qr.u, qr.perm i) ≠ some true := by
      intro i htr
      unfold firstPresentPos at hfp
      dsimp only at hfp
      split_ifs at hfp with hne
      exact hne ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, htr⟩⟩
    have href : Refines entry entry' := by
      intro e b h
      have hnot : e ∉ newAbs := fun hm ↦ by
        rw [hnew_none e hm] at h; exact absurd h (by simp)
      simp [entry', hnot, h]
    have htrue_iff : ∀ e, entry' e = some true ↔ entry e = some true := by
      intro e
      by_cases he : e ∈ newAbs
      · simp [entry', he, hnew_none e he]
      · simp [entry', he]
    have hdem : ∀ G, IsCompletion entry' G → dem G qr = none := by
      intro G hG
      rw [dem_eq_none_iff]
      intro w
      set i := qr.perm.symm w
      have hw_eq : qr.perm i = w := Equiv.apply_symm_apply qr.perm w
      rw [← hw_eq]
      cases he : entry (qr.u, qr.perm i) with
      | none =>
        have hmem : (qr.u, qr.perm i) ∈ newAbs :=
          Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, he⟩, rfl⟩
        exact hG _ false (by simp [entry', hmem])
      | some b =>
        cases b
        · exact hG _ false (href _ false he)
        · exact absurd he (hno_true i)
    have hqabs_mem : ∀ e, entry e = none → entry' e = some false → e ∈ qAbs' := by
      intro e henone he'
      have hmem : e ∈ newAbs := by
        by_contra hnot
        simp [entry', hnot, henone] at he'
      have huA : qr.u ∈ A := by
        rcases Finset.mem_image.mp hmem with ⟨i, _, rfl⟩
        by_contra hnotA
        exact hretired qr.u hnotA (qr.perm i) henone
      simp only [qAbs', huA, ↓reduceIte]
      exact Finset.mem_union_right _ hmem
    have hcard : qAbs'.card ≤ qAbs.card + (undecidedBeforePresent entry qr).length := by
      dsimp only [qAbs']
      split_ifs
      · refine (Finset.card_union_le qAbs newAbs).trans (Nat.add_le_add_left ?_ _)
        have hnew_card : newAbs.card ≤
            (Finset.univ.filter fun i : Fin n ↦ entry (qr.u, qr.perm i) = none).card :=
          Finset.card_image_le
        have hfilt_eq :
            (Finset.univ.filter fun i : Fin n ↦ entry (qr.u, qr.perm i) = none) =
              (undecidedBeforePresent entry qr).toFinset := by
          ext i
          rw [Finset.mem_filter, List.mem_toFinset, mem_undecidedBeforePresent]
          simp [hfp]
        rw [hfilt_eq] at hnew_card
        exact hnew_card.trans (List.toFinset_card_le _)
      · omega
    exact ⟨href, htrue_iff, hdem, hqabs_mem, hcard⟩

/-- Answer a whole list of queries sequentially against the partial graph. -/
private def answerQueryList {n : ℕ} (A : Finset (Fin n)) :
    (qs : List (DemandQuery n)) → (Fin n × Fin n → Option Bool) × Finset (Fin n × Fin n) →
      ((Fin n × Fin n → Option Bool) × Finset (Fin n × Fin n)) × List (Option (Fin n))
  | [], st => (st, [])
  | qr :: rest, st =>
      let r1 := answerQueryOne A qr st
      let r2 := answerQueryList A rest r1.1
      (r2.1, r1.2 :: r2.2)

private lemma answerQueryList_length {n : ℕ} (A : Finset (Fin n)) :
    ∀ (qs : List (DemandQuery n)) (st : (Fin n × Fin n → Option Bool) × Finset (Fin n × Fin n)),
      (answerQueryList A qs st).2.length = qs.length
  | [], _ => rfl
  | qr :: rest, st => by
      simp only [answerQueryList, List.length_cons, answerQueryList_length A rest]

private lemma undecidedBeforePresent_mono {n : ℕ} {e₁ e₂ : Fin n × Fin n → Option Bool}
    (href : Refines e₁ e₂) (htrue : ∀ p, e₁ p = some true → e₂ p = some true)
    (qr : DemandQuery n) :
    (undecidedBeforePresent e₂ qr).length ≤ (undecidedBeforePresent e₁ qr).length := by
  have hnd₁ : (undecidedBeforePresent e₁ qr).Nodup := (List.nodup_finRange n).filter _
  have hnd₂ : (undecidedBeforePresent e₂ qr).Nodup := (List.nodup_finRange n).filter _
  rw [← List.toFinset_card_of_nodup hnd₁, ← List.toFinset_card_of_nodup hnd₂]
  refine Finset.card_le_card fun i hi ↦ ?_
  rw [List.mem_toFinset, mem_undecidedBeforePresent] at hi ⊢
  refine ⟨?_, ?_⟩
  · cases he₁ : e₁ (qr.u, qr.perm i) with
    | none => rfl
    | some b =>
      have := href _ b he₁
      rw [hi.1] at this
      exact absurd this (by simp)
  · intro p₁ hfp1
    have hp₁_true : e₁ (qr.u, qr.perm p₁) = some true := by
      unfold firstPresentPos at hfp1
      dsimp only at hfp1
      split_ifs at hfp1 with hne
      · simp only [Option.some.injEq] at hfp1
        subst hfp1
        exact (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
    have hp₁_true2 : e₂ (qr.u, qr.perm p₁) = some true := htrue _ hp₁_true
    cases hfp2 : firstPresentPos e₂ qr with
    | none =>
      unfold firstPresentPos at hfp2
      dsimp only at hfp2
      split_ifs at hfp2 with hne
      exact absurd ⟨p₁, Finset.mem_filter.mpr ⟨Finset.mem_univ p₁, hp₁_true2⟩⟩ hne
    | some p₂ =>
      have hp₂_le : p₂ ≤ p₁ := by
        unfold firstPresentPos at hfp2
        dsimp only at hfp2
        split_ifs at hfp2 with hne
        · simp only [Option.some.injEq] at hfp2
          rw [← hfp2]
          exact Finset.min'_le _ p₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ p₁, hp₁_true2⟩)
      exact lt_of_lt_of_le (hi.2 p₂ hfp2) hp₂_le

/-- If `qr.u ∈ A` and `longPrefix entry qr θ` meets `T`, then after `commitPositive entry A T`,
`undecidedBeforePresent` has length `< θ`. -/
private lemma undecided_lt_of_hit {n : ℕ} {entry : Fin n × Fin n → Option Bool}
    {A T : Finset (Fin n)} {qr : DemandQuery n} {θ : ℕ}
    (huA : qr.u ∈ A) (_hlong : θ ≤ (undecidedBeforePresent entry qr).length)
    (hhit : ¬ Disjoint T (longPrefix entry qr θ)) :
    (undecidedBeforePresent (commitPositive entry A T) qr).length < θ := by
  rw [Finset.not_disjoint_iff] at hhit
  rcases hhit with ⟨v, hvT, hvpref⟩
  rw [longPrefix, List.mem_toFinset, List.mem_map] at hvpref
  rcases hvpref with ⟨idx, hidx_take, hv_eq⟩
  obtain ⟨pos, hpos⟩ := List.mem_iff_get.mp hidx_take
  have hpos_lt : pos.1 < θ := lt_of_lt_of_le pos.isLt (by simp)
  have hidx_mem : idx ∈ undecidedBeforePresent entry qr := List.mem_of_mem_take hidx_take
  have hidx_spec := mem_undecidedBeforePresent.mp hidx_mem
  have hidx_none : entry (qr.u, qr.perm idx) = none := hidx_spec.1
  set entry' := commitPositive entry A T
  have hidx_true : entry' (qr.u, qr.perm idx) = some true := by
    rw [hv_eq] at hidx_none ⊢
    simp [entry', commitPositive, huA, hvT, hidx_none]
  -- Every element of `undecidedBeforePresent entry' qr` is strictly `< idx` AND belongs to
  -- `undecidedBeforePresent entry qr`, hence lies strictly before `pos` in the sorted list!
  have hfp' : ∃ p', firstPresentPos entry' qr = some p' ∧ p' ≤ idx := by
    unfold firstPresentPos
    have hne : (Finset.univ.filter fun i : Fin n ↦ entry' (qr.u, qr.perm i) = some true).Nonempty :=
      ⟨idx, Finset.mem_filter.mpr ⟨Finset.mem_univ idx, hidx_true⟩⟩
    dsimp only
    simp only [hne, ↓reduceDIte]
    exact ⟨_, rfl, Finset.min'_le _ idx (Finset.mem_filter.mpr ⟨Finset.mem_univ idx, hidx_true⟩)⟩
  rcases hfp' with ⟨p', hp'eq, hp'le⟩
  have hsub : (undecidedBeforePresent entry' qr).toFinset ⊆
      ((undecidedBeforePresent entry qr).take pos.1).toFinset := by
    intro i hi
    rw [List.mem_toFinset, mem_undecidedBeforePresent] at hi
    rw [List.mem_toFinset]
    have hi_lt_idx : i < idx := lt_of_lt_of_le (hi.2 p' hp'eq) hp'le
    have hi_none : entry (qr.u, qr.perm i) = none := by
      cases he : entry (qr.u, qr.perm i) with
      | none => rfl
      | some b =>
        have htr : entry' (qr.u, qr.perm i) = some b := refines_commitPositive entry A T _ b he
        rw [hi.1] at htr
        exact absurd htr (by simp)
    have hi_orig : i ∈ undecidedBeforePresent entry qr := by
      rw [mem_undecidedBeforePresent]
      exact ⟨hi_none, fun p₀ hp₀ ↦ lt_trans hi_lt_idx (hidx_spec.2 p₀ hp₀)⟩
    obtain ⟨j, hj⟩ := List.mem_iff_get.mp hi_orig
    simp only [List.get_eq_getElem] at hj
    have hsorted : (undecidedBeforePresent entry qr).Pairwise (· < ·) :=
      (List.pairwise_lt_finRange n).filter _
    have hpos_in_orig : (undecidedBeforePresent entry qr)[pos.1]'(by
        have := pos.isLt; simp only [List.length_take] at this; omega) = idx := by
      have := hpos
      simp only [List.get_eq_getElem, List.getElem_take] at this
      exact this
    have hjlt : j.1 < pos.1 := by
      by_contra hge
      push Not at hge
      rcases lt_or_eq_of_le hge with hgt | heq
      · have := List.pairwise_iff_getElem.mp hsorted pos.1 j.1 (by
          have := pos.isLt; simp only [List.length_take] at this; omega) j.isLt hgt
        rw [hpos_in_orig, hj] at this
        exact not_lt_of_gt hi_lt_idx this
      · have hjeq : (undecidedBeforePresent entry qr)[j.1] = idx := by
          simpa [heq] using hpos_in_orig
        rw [hj] at hjeq
        exact ne_of_lt hi_lt_idx hjeq
    rw [List.mem_iff_get]
    refine ⟨⟨j.1, by simp [List.length_take]; omega⟩, ?_⟩
    simpa [List.get_eq_getElem, List.getElem_take] using hj
  have hnd' : (undecidedBeforePresent entry' qr).Nodup := (List.nodup_finRange n).filter _
  calc
    (undecidedBeforePresent entry' qr).length
        = (undecidedBeforePresent entry' qr).toFinset.card :=
      (List.toFinset_card_of_nodup hnd').symm
    _ ≤ ((undecidedBeforePresent entry qr).take pos.1).toFinset.card := Finset.card_le_card hsub
    _ ≤ ((undecidedBeforePresent entry qr).take pos.1).length := List.toFinset_card_le _
    _ ≤ pos.1 := List.length_take_le _ _
    _ < θ := hpos_lt

/-- Greedy matching on a bipartite graph where at least `⌊n / 2⌋` left vertices each have
degree strictly greater than `n / 2` produces a matching of size at least `⌊n / 2⌋`. -/
private lemma exists_matching_of_high_deg {n : ℕ} (G : BipartiteGraph n)
    (A : Finset (Fin n)) (hA : n / 2 ≤ A.card)
    (hdeg : ∀ u ∈ A, n < 2 * leftDeg G u) :
    n / 2 ≤ maxMatchingSize G := by
  have hgen : ∀ (m : ℕ) (L : List (Fin n)), L.Nodup → L.length = m → m ≤ n / 2 →
      (∀ u ∈ L, n < 2 * leftDeg G u) →
      ∃ M : Finset (Fin n × Fin n), IsMatching G M ∧ M.card = m ∧ ∀ e ∈ M, e.1 ∈ L := by
    intro m
    induction m with
    | zero =>
      intro _ _ _ _ _
      exact ⟨∅, ⟨by simp, by simp, by simp⟩, by simp, by simp⟩
    | succ m ih =>
      intro L hnd hlen hle hdegL
      cases L with
      | nil => simp at hlen
      | cons u rest =>
        rw [List.nodup_cons] at hnd
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
        obtain ⟨M, hM, hMcard, hML⟩ := ih rest hnd.2 hlen (by omega)
          (fun w hw ↦ hdegL w (by simp [hw]))
        have hused : (M.image Prod.snd).card ≤ m := Finset.card_image_le.trans hMcard.le
        have hlt : (M.image Prod.snd).card < (leftNeighbors G u).card := by
          have hu := hdegL u (by simp)
          rw [leftDeg_eq_card] at hu
          omega
        obtain ⟨v, hvN, hvnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        have hGuv : G (u, v) = true := mem_leftNeighbors.mp hvN
        have hM_not_u : ∀ e ∈ M, e.1 ≠ u := fun e he heq ↦ hnd.1 (heq ▸ hML e he)
        have hM_not_v : ∀ e ∈ M, e.2 ≠ v := fun e he heq ↦
          hvnot (Finset.mem_image.mpr ⟨e, he, heq⟩)
        have hM' : IsMatching G (insert (u, v) M) := by
          refine ⟨?_, ?_, ?_⟩
          · intro e he
            rcases Finset.mem_insert.mp he with rfl | heM
            · exact hGuv
            · exact hM.1 e heM
          · intro a b₁ b₂ h₁ h₂
            rcases Finset.mem_insert.mp h₁ with h1 | h1 <;>
            rcases Finset.mem_insert.mp h₂ with h2 | h2
            · exact (Prod.mk.inj (h1.trans h2.symm)).2
            · exact absurd (Prod.mk.inj h1).1 (hM_not_u (a, b₂) h2)
            · exact absurd (Prod.mk.inj h2).1 (hM_not_u (a, b₁) h1)
            · exact hM.2.1 a b₁ b₂ h1 h2
          · intro a₁ a₂ b h₁ h₂
            rcases Finset.mem_insert.mp h₁ with h1 | h1 <;>
            rcases Finset.mem_insert.mp h₂ with h2 | h2
            · exact (Prod.mk.inj (h1.trans h2.symm)).1
            · exact absurd (Prod.mk.inj h1).2 (hM_not_v (a₂, b) h2)
            · exact absurd (Prod.mk.inj h2).2 (hM_not_v (a₁, b) h1)
            · exact hM.2.2 a₁ a₂ b h1 h2
        have huv_not : (u, v) ∉ M := fun h ↦ hM_not_u (u, v) h rfl
        refine ⟨insert (u, v) M, hM', by rw [Finset.card_insert_of_notMem huv_not, hMcard], ?_⟩
        intro e he
        rcases Finset.mem_insert.mp he with rfl | heM
        · simp
        · exact List.mem_cons_of_mem u (hML e heM)
  let L : List (Fin n) := A.toList.take (n / 2)
  have hLnd : L.Nodup := (Finset.nodup_toList A).take
  have hLlen : L.length = n / 2 := by
    rw [List.length_take, Finset.length_toList, Nat.min_eq_left hA]
  have hLdeg : ∀ u ∈ L, n < 2 * leftDeg G u := fun u hu ↦
    hdeg u (Finset.mem_toList.mp (List.mem_of_mem_take hu))
  obtain ⟨M, hM, hMcard, _⟩ := hgen (n / 2) L hLnd hLlen le_rfl hLdeg
  rw [← hMcard]
  exact card_le_maxMatchingSize_of_isMatching hM

private lemma answerQueryList_spec {n : ℕ} (A : Finset (Fin n)) (θ : ℕ)
    (qs : List (DemandQuery n)) (entry : Fin n × Fin n → Option Bool)
    (qAbs : Finset (Fin n × Fin n))
    (hretired : ∀ u ∉ A, ∀ v, entry (u, v) ≠ none)
    (hshort : ∀ qr ∈ qs, qr.u ∈ A → (undecidedBeforePresent entry qr).length ≤ θ) :
    let res := answerQueryList A qs (entry, qAbs)
    Refines entry res.1.1 ∧
      (∀ e, res.1.1 e = some true ↔ entry e = some true) ∧
      res.2.length = qs.length ∧
      (∀ G, IsCompletion res.1.1 G →
        ∀ i : Fin qs.length,
          dem G qs[i] = res.2[i.1]'(by rw [answerQueryList_length]; exact i.isLt)) ∧
      (∀ e, entry e = none → res.1.1 e = some false → e ∈ res.1.2) ∧
      res.1.2.card ≤ qAbs.card + qs.length * θ := by
  induction qs generalizing entry qAbs with
  | nil =>
    refine ⟨Refines.refl entry, fun _ ↦ Iff.rfl, rfl,
      fun _ _ i ↦ absurd i.isLt (by simp), ?_, by simp [answerQueryList]⟩
    intro e h1 h2; dsimp only [answerQueryList] at h2; rw [h1] at h2; exact absurd h2 (by simp)
  | cons qr rest ih =>
    dsimp only
    simp only [answerQueryList]
    have h1 := answerQueryOne_spec A qr entry qAbs hretired
    set st1 := (answerQueryOne A qr (entry, qAbs)).1
    set ans1 := (answerQueryOne A qr (entry, qAbs)).2
    have hret1 : ∀ u ∉ A, ∀ v, st1.1 (u, v) ≠ none := by
      intro u hu v hnone
      cases he : entry (u, v) with
      | none => exact hretired u hu v he
      | some b =>
        have := h1.1 (u, v) b he
        rw [hnone] at this; exact absurd this (by simp)
    have hshort1 : ∀ qr' ∈ rest, qr'.u ∈ A → (undecidedBeforePresent st1.1 qr').length ≤ θ := by
      intro qr' hqr' huA
      have hmono := undecidedBeforePresent_mono h1.1 (fun p hp ↦ (h1.2.1 p).mpr hp) qr'
      exact hmono.trans (hshort qr' (by simp [hqr']) huA)
    have h2 := ih st1.1 st1.2 hret1 hshort1
    set res2 := answerQueryList A rest st1
    refine ⟨h1.1.trans h2.1, fun e ↦ (h2.2.1 e).trans (h1.2.1 e), ?_, ?_, ?_, ?_⟩
    · simp only [List.length_cons, answerQueryList_length]
    · intro G hG i
      rcases i with ⟨idx, hidx⟩
      cases idx with
      | zero =>
        exact h1.2.2.1 G (h2.1.isCompletion hG)
      | succ j =>
        have hj : j < rest.length := by simp only [List.length_cons] at hidx; omega
        exact h2.2.2.2.1 G hG ⟨j, hj⟩
    · intro e henone hefalse
      cases hst1 : st1.1 e with
      | none => exact h2.2.2.2.2.1 e hst1 hefalse
      | some b =>
        cases b
        · have hm1 : e ∈ st1.2 := h1.2.2.2.1 e henone hst1
          -- Show `st1.2 ⊆ res2.1.2` via monotonicity of `qAbs` in `answerQueryList`.
          have hqabs_mono : ∀ (l : List (DemandQuery n))
              (s : (Fin n × Fin n → Option Bool) × Finset (Fin n × Fin n)),
              s.2 ⊆ (answerQueryList A l s).1.2 := by
            intro l
            induction l with
            | nil => intro s; exact Finset.Subset.rfl
            | cons a as ih' =>
              intro s
              have hstep : s.2 ⊆ (answerQueryOne A a s).1.2 := by
                dsimp only [answerQueryOne]
                cases firstPresentPos s.1 a <;> dsimp only <;>
                  split_ifs <;> [exact Finset.subset_union_left; exact Finset.Subset.rfl;
                    exact Finset.subset_union_left; exact Finset.Subset.rfl]
              exact hstep.trans (ih' _)
          exact hqabs_mono rest st1 hm1
        · have := h2.1 e true hst1
          rw [hefalse] at this; exact absurd this (by simp)
    · have h1card : st1.2.card ≤ qAbs.card + θ := by
        by_cases huA : qr.u ∈ A
        · exact h1.2.2.2.2.trans (Nat.add_le_add_left (hshort qr (by simp) huA) _)
        · have heq : st1.2 = qAbs := by
            dsimp only [st1, answerQueryOne]
            cases firstPresentPos entry qr <;> simp [huA]
          rw [heq]; omega
      have hlen_cons : (qr :: rest).length * θ = rest.length * θ + θ := by
        simp only [List.length_cons]; ring
      rw [hlen_cons]
      have h2card : res2.1.2.card ≤ st1.2.card + rest.length * θ := h2.2.2.2.2.2
      exact h2card.trans (by omega)

/-- **Lemma `lem:deterministic-completions`** (`deterministic.tex:292`):
Suppose `n ≥ 2`, `k ≥ 1`, `q ≥ 1`, `k q ≥ n`, and `θ = ⌊n² / (64 k q)⌋ ≥ 1`. For every
deterministic `k`-round algorithm using at most `q` demand queries per round, there exist two
bipartite graphs `G_small` and `G_large` on which the algorithm produces the same output, such
that `μ(G_large) ≥ ⌊n / 2⌋` and `G_small` admits a right-side vertex cover of size at most
`512 * (k² q / n) * Λ`. -/
theorem deterministic_completions {n k q : ℕ} {α : Type*} (hn : 2 ≤ n) (hk : 1 ≤ k)
    (hq : 1 ≤ q) (hkq : n ≤ k * q) (hθ : 1 ≤ n ^ 2 / (64 * k * q))
    (alg : DetDemandAlg n α k q) :
    ∃ G_small G_large : BipartiteGraph n,
      alg.eval G_small = alg.eval G_large ∧
      n / 2 ≤ maxMatchingSize G_large ∧
      ∃ T : Finset (Fin n), IsVertexCover G_small ⟨∅, T⟩ ∧
        (T.card : ℝ) ≤ 512 * ((k : ℝ) ^ 2 * q / n) * lambdaParam n k q := by
  set θ : ℕ := n ^ 2 / (64 * k * q)
  set h : ℕ := min n ⌈((n : ℝ) / θ) * Real.log (16 * (k : ℝ) * q / n)⌉₊
  have hn1 : 1 ≤ n := by omega
  -- Inductive adversary run over remaining rounds `rem` (`r` completed rounds, `r + rem = k`).
  have hrun : ∀ (rem r : ℕ) (hsum : r + rem = k) (sub : DetDemandAlg n α rem q)
      (st : AdvState n),
      (∀ e, st.entry e = some true → e.2 ∈ st.coverT) →
      st.coverT.card ≤ r * h →
      (∀ u ∈ st.active, 2 * (Finset.univ.filter fun v ↦ st.entry (u, v) = some false).card < n) →
      (∀ u ∈ st.active, ∀ v, st.entry (u, v) = some false → (u, v) ∈ st.qAbs) →
      (∀ u ∉ st.active, ∀ v, st.entry (u, v) ≠ none) →
      st.qAbs.card ≤ r * q * θ →
      (st.missRet.card : ℝ) ≤ (r : ℝ) * (n : ℝ) / (8 * k) →
      (∀ u ∉ st.active, u ∈ st.missRet ∨
        n ≤ 2 * (Finset.univ.filter fun v ↦ (u, v) ∈ st.qAbs).card) →
      ∃ (entry_fin : Fin n × Fin n → Option Bool) (active_fin cover_fin : Finset (Fin n))
        (qAbs_fin : Finset (Fin n × Fin n)) (miss_fin : Finset (Fin n)) (out : α),
        Refines st.entry entry_fin ∧
        (∀ G, IsCompletion entry_fin G → sub.eval G = out) ∧
        (∀ e, entry_fin e = some true → e.2 ∈ cover_fin) ∧
        cover_fin.card ≤ k * h ∧
        (∀ u ∈ active_fin,
          2 * (Finset.univ.filter fun v ↦ entry_fin (u, v) = some false).card < n) ∧
        qAbs_fin.card ≤ k * q * θ ∧
        (miss_fin.card : ℝ) ≤ (n : ℝ) / 8 ∧
        (∀ u ∉ active_fin, u ∈ miss_fin ∨
          n ≤ 2 * (Finset.univ.filter fun v ↦ (u, v) ∈ qAbs_fin).card) := by
    intro rem
    induction rem with
    | zero =>
      intro r hsum sub st hcov hTcard hact_deg hact_qabs hret_full hqabs hmiss hret_reason
      have hrk : r = k := by omega
      rw [hrk] at hTcard hqabs hmiss
      cases sub with
      | done out =>
        refine ⟨st.entry, st.active, st.coverT, st.qAbs, st.missRet, out, Refines.refl _,
          fun G _ ↦ DetDemandAlg.eval_done G out, hcov, hTcard, hact_deg, hqabs, ?_, hret_reason⟩
        have hk0 : (k : ℝ) ≠ 0 := by positivity
        have : (k : ℝ) * (n : ℝ) / (8 * k) = (n : ℝ) / 8 := by field_simp
        linarith
    | succ rem ih =>
      intro r hsum sub st hcov hTcard hact_deg hact_qabs hret_full hqabs hmiss hret_reason
      cases sub with
      | step queries hqlen next =>
        -- Identify long queries to currently active vertices.
        let longQs : List (DemandQuery n) :=
          queries.filter fun qr ↦
            qr.u ∈ st.active ∧ θ ≤ (undecidedBeforePresent st.entry qr).length
        have hlong_len : longQs.length ≤ q := (List.length_filter_le _ _).trans hqlen
        let fam : Fin longQs.length → Finset (Fin n) := fun i ↦
          longPrefix st.entry longQs[i] θ
        have hfam_card : ∀ i, θ ≤ (fam i).card := by
          intro i
          have hmem : longQs[i] ∈ longQs := List.getElem_mem i.isLt
          have hcond := (List.mem_filter.mp hmem).2
          simp only [decide_eq_true_eq] at hcond
          rw [card_longPrefix st.entry longQs[i] θ hcond.2]
        obtain ⟨Tr, hTr_card, hTr_miss⟩ :=
          partial_hitting_set hn1 hk hkq hlong_len hθ fam hfam_card
        -- Retire active vertices with a missed long query.
        let missedIdxs : Finset (Fin longQs.length) :=
          Finset.univ.filter fun i ↦ Disjoint Tr (fam i)
        let missedVerts : Finset (Fin n) :=
          missedIdxs.image fun i ↦ longQs[i].u
        have hmissed_card : (missedVerts.card : ℝ) ≤ (n : ℝ) / (8 * k) :=
          (Nat.cast_le.mpr Finset.card_image_le).trans hTr_miss
        let entry1 := retireVertices st.entry missedVerts
        let active1 := st.active \ missedVerts
        let miss1 := st.missRet ∪ missedVerts
        -- Commit positive pairs from `active1` into `Tr`.
        let entry2 := commitPositive entry1 active1 Tr
        let cover2 := st.coverT ∪ Tr
        have hret2 : ∀ u ∉ active1, ∀ v, entry2 (u, v) ≠ none := by
          intro u hu v
          simp only [entry2, commitPositive, hu, false_and, ↓reduceIte]
          by_cases hu_orig : u ∈ st.active
          · have hu_miss : u ∈ missedVerts := by
              by_contra hnot
              exact hu (Finset.mem_sdiff.mpr ⟨hu_orig, hnot⟩)
            simp only [entry1, retireVertices, hu_miss, true_and]
            cases st.entry (u, v) <;> simp
          · have hne := hret_full u hu_orig v
            simp only [entry1, retireVertices]
            split_ifs <;> [simp; exact hne]
        have hshort2 : ∀ qr ∈ queries, qr.u ∈ active1 →
            (undecidedBeforePresent entry2 qr).length ≤ θ := by
          intro qr hqr hu1
          have hu_orig : qr.u ∈ st.active := (Finset.mem_sdiff.mp hu1).1
          have hu_notmiss : qr.u ∉ missedVerts := (Finset.mem_sdiff.mp hu1).2
          by_cases hlong : θ ≤ (undecidedBeforePresent st.entry qr).length
          · have hmemL : qr ∈ longQs := List.mem_filter.mpr ⟨hqr, by simp [hu_orig, hlong]⟩
            obtain ⟨i, hi⟩ := List.mem_iff_get.mp hmemL
            simp only [List.get_eq_getElem] at hi
            have hnotdisj : ¬ Disjoint Tr (longPrefix st.entry qr θ) := by
              intro hdisj
              have hi_miss : i ∈ missedIdxs := by
                simp only [missedIdxs, Finset.mem_filter, Finset.mem_univ, true_and, fam,
                  Fin.getElem_fin, hi]
                exact hdisj
              have : qr.u ∈ missedVerts :=
                Finset.mem_image.mpr ⟨i, hi_miss, by simp only [Fin.getElem_fin, hi]⟩
              exact hu_notmiss this
            -- For `qr.u ∈ active1`, `entry1` agrees with `st.entry` on row `qr.u`.
            have hrow_eq : ∀ v, entry1 (qr.u, v) = st.entry (qr.u, v) := fun v ↦ by
              simp [entry1, retireVertices, hu_notmiss]
            have hfp_eq : firstPresentPos entry1 qr = firstPresentPos st.entry qr := by
              unfold firstPresentPos; simp [hrow_eq]
            have hund_eq :
                undecidedBeforePresent entry1 qr = undecidedBeforePresent st.entry qr := by
              unfold undecidedBeforePresent
              simp only [hfp_eq, hrow_eq]
            have hpref_eq : longPrefix entry1 qr θ = longPrefix st.entry qr θ := by
              unfold longPrefix; rw [hund_eq]
            have hlt := undecided_lt_of_hit (entry := entry1) (A := active1) (T := Tr)
              hu1 (hund_eq ▸ hlong) (hpref_eq ▸ hnotdisj)
            exact hlt.le
          · push Not at hlong
            have href12 : Refines st.entry entry2 :=
              (refines_retireVertices st.entry missedVerts).trans
                (refines_commitPositive entry1 active1 Tr)
            have hmono := undecidedBeforePresent_mono href12 (fun p hp ↦ href12 p true hp) qr
            exact hmono.trans hlong.le
        -- Answer all queries of the round.
        let ansRes := answerQueryList active1 queries (entry2, st.qAbs)
        have hans := answerQueryList_spec active1 θ queries entry2 st.qAbs hret2 hshort2
        set entry3 := ansRes.1.1
        set qAbs3 := ansRes.1.2
        set ansList := ansRes.2
        -- Retire still-active vertices with `2 * absent ≥ n`.
        let damaged : Finset (Fin n) :=
          active1.filter fun u ↦
            n ≤ 2 * (Finset.univ.filter fun v ↦ entry3 (u, v) = some false).card
        let entry4 := retireVertices entry3 damaged
        let active4 := active1 \ damaged
        let stNext : AdvState n := ⟨entry4, active4, cover2, qAbs3, miss1⟩
        have href_total : Refines st.entry entry4 :=
          ((refines_retireVertices st.entry missedVerts).trans
            (refines_commitPositive entry1 active1 Tr)).trans
            (hans.1.trans (refines_retireVertices entry3 damaged))
        have hcov4 : ∀ e, entry4 e = some true → e.2 ∈ cover2 := by
          intro e he
          have he3 : entry3 e = some true := by
            simp only [entry4, retireVertices] at he
            split_ifs at he
            · exact absurd he (by simp)
            · exact he
          have he2 : entry2 e = some true := (hans.2.1 e).mp he3
          simp only [entry2, commitPositive] at he2
          split_ifs at he2 with hcond
          · exact Finset.mem_union_right _ hcond.2.1
          · have he0 : st.entry e = some true := by
              simp only [entry1, retireVertices] at he2
              split_ifs at he2
              · exact absurd he2 (by simp)
              · exact he2
            exact Finset.mem_union_left _ (hcov e he0)
        have hTcard4 : cover2.card ≤ (r + 1) * h := by
          calc
            cover2.card ≤ st.coverT.card + Tr.card := Finset.card_union_le _ _
            _ ≤ r * h + h := add_le_add hTcard hTr_card
            _ = (r + 1) * h := by ring
        have hact_deg4 : ∀ u ∈ active4,
            2 * (Finset.univ.filter fun v ↦ entry4 (u, v) = some false).card < n := by
          intro u hu
          have hu1 : u ∈ active1 := (Finset.mem_sdiff.mp hu).1
          have hunotd : u ∉ damaged := (Finset.mem_sdiff.mp hu).2
          have hlt : 2 * (Finset.univ.filter fun v ↦ entry3 (u, v) = some false).card < n := by
            by_contra hge
            push Not at hge
            exact hunotd (Finset.mem_filter.mpr ⟨hu1, hge⟩)
          have heq : (Finset.univ.filter fun v ↦ entry4 (u, v) = some false) =
              (Finset.univ.filter fun v ↦ entry3 (u, v) = some false) := by
            ext v; simp [entry4, retireVertices, hunotd]
          rw [heq]; exact hlt
        have hact_qabs4 : ∀ u ∈ active4, ∀ v, entry4 (u, v) = some false → (u, v) ∈ qAbs3 := by
          intro u hu v hfalse
          have hu1 : u ∈ active1 := (Finset.mem_sdiff.mp hu).1
          have hunotd : u ∉ damaged := (Finset.mem_sdiff.mp hu).2
          have hu_orig : u ∈ st.active := (Finset.mem_sdiff.mp hu1).1
          have hunotm : u ∉ missedVerts := (Finset.mem_sdiff.mp hu1).2
          have hf3 : entry3 (u, v) = some false := by
            simpa [entry4, retireVertices, hunotd] using hfalse
          cases he2 : entry2 (u, v) with
          | none => exact hans.2.2.2.2.1 (u, v) he2 hf3
          | some b =>
            cases b
            · have hf0 : st.entry (u, v) = some false := by
                simp only [entry2, commitPositive] at he2
                split_ifs at he2
                · exact absurd he2 (by simp)
                · simpa [entry1, retireVertices, hunotm] using he2
              have hm0 : (u, v) ∈ st.qAbs := hact_qabs u hu_orig v hf0
              have hmono : ∀ (l : List (DemandQuery n))
                  (s : (Fin n × Fin n → Option Bool) × Finset (Fin n × Fin n)),
                  s.2 ⊆ (answerQueryList active1 l s).1.2 := by
                intro l
                induction l with
                | nil => intro s; exact Finset.Subset.rfl
                | cons a as ih' =>
                  intro s
                  have hstep : s.2 ⊆ (answerQueryOne active1 a s).1.2 := by
                    dsimp only [answerQueryOne]
                    cases firstPresentPos s.1 a <;> dsimp only <;>
                      split_ifs <;> [exact Finset.subset_union_left; exact Finset.Subset.rfl;
                        exact Finset.subset_union_left; exact Finset.Subset.rfl]
                  exact hstep.trans (ih' _)
              exact hmono queries (entry2, st.qAbs) hm0
            · have htr3 : entry3 (u, v) = some true := hans.1 (u, v) true he2
              rw [hf3] at htr3; exact absurd htr3 (by simp)
        have hret_full4 : ∀ u ∉ active4, ∀ v, entry4 (u, v) ≠ none := by
          intro u hu v
          by_cases hu1 : u ∈ active1
          · have hud : u ∈ damaged := by
              by_contra hnot; exact hu (Finset.mem_sdiff.mpr ⟨hu1, hnot⟩)
            simp only [entry4, retireVertices, hud, true_and]
            cases entry3 (u, v) <;> simp
          · have hne2 := hret2 u hu1 v
            cases he2 : entry2 (u, v) with
            | none => exact absurd he2 hne2
            | some b =>
              have he4 : entry4 (u, v) = some b :=
                (hans.1.trans (refines_retireVertices entry3 damaged)) (u, v) b he2
              rw [he4]; simp
        have hqabs4 : qAbs3.card ≤ (r + 1) * q * θ := by
          calc
            qAbs3.card ≤ st.qAbs.card + queries.length * θ := hans.2.2.2.2.2
            _ ≤ r * q * θ + q * θ := add_le_add hqabs (Nat.mul_le_mul_right θ hqlen)
            _ = (r + 1) * q * θ := by ring
        have hmiss4 : (miss1.card : ℝ) ≤ ((r + 1 : ℕ) : ℝ) * (n : ℝ) / (8 * k) := by
          have h1 : (miss1.card : ℝ) ≤ (st.missRet.card : ℝ) + (missedVerts.card : ℝ) := by
            exact_mod_cast Finset.card_union_le st.missRet missedVerts
          have hsplit : ((r + 1 : ℕ) : ℝ) * (n : ℝ) / (8 * k) =
              (r : ℝ) * (n : ℝ) / (8 * k) + (n : ℝ) / (8 * k) := by
            push_cast; ring
          linarith [hmiss, hmissed_card, hsplit]
        have hqabs_sub : st.qAbs ⊆ qAbs3 := by
          have hmono : ∀ (l : List (DemandQuery n))
              (s : (Fin n × Fin n → Option Bool) × Finset (Fin n × Fin n)),
              s.2 ⊆ (answerQueryList active1 l s).1.2 := by
            intro l
            induction l with
            | nil => intro s; exact Finset.Subset.rfl
            | cons a as ih' =>
              intro s
              have hstep : s.2 ⊆ (answerQueryOne active1 a s).1.2 := by
                dsimp only [answerQueryOne]
                cases firstPresentPos s.1 a <;> dsimp only <;>
                  split_ifs <;> [exact Finset.subset_union_left; exact Finset.Subset.rfl;
                    exact Finset.subset_union_left; exact Finset.Subset.rfl]
              exact hstep.trans (ih' _)
          exact hmono queries (entry2, st.qAbs)
        have hret_reason4 : ∀ u ∉ active4, u ∈ miss1 ∨
            n ≤ 2 * (Finset.univ.filter fun v ↦ (u, v) ∈ qAbs3).card := by
          intro u hu
          by_cases hu_orig : u ∈ st.active
          · by_cases hu_miss : u ∈ missedVerts
            · exact Or.inl (Finset.mem_union_right _ hu_miss)
            · have hu1 : u ∈ active1 := Finset.mem_sdiff.mpr ⟨hu_orig, hu_miss⟩
              have hud : u ∈ damaged := by
                by_contra hnot; exact hu (Finset.mem_sdiff.mpr ⟨hu1, hnot⟩)
              right
              have hcard_d := (Finset.mem_filter.mp hud).2
              have hsub : (Finset.univ.filter fun v ↦ entry3 (u, v) = some false) ⊆
                  (Finset.univ.filter fun v ↦ (u, v) ∈ qAbs3) := by
                intro v hv
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
                cases he2 : entry2 (u, v) with
                | none => exact hans.2.2.2.2.1 (u, v) he2 hv
                | some b =>
                  cases b
                  · have hf0 : st.entry (u, v) = some false := by
                      simp only [entry2, commitPositive] at he2
                      split_ifs at he2
                      · exact absurd he2 (by simp)
                      · simpa [entry1, retireVertices, hu_miss] using he2
                    exact hqabs_sub (hact_qabs u hu_orig v hf0)
                  · have htr3 : entry3 (u, v) = some true := hans.1 (u, v) true he2
                    rw [hv] at htr3; exact absurd htr3 (by simp)
              exact hcard_d.trans (Nat.mul_le_mul_left 2 (Finset.card_le_card hsub))
          · rcases hret_reason u hu_orig with hm | hq
            · exact Or.inl (Finset.mem_union_left _ hm)
            · right
              have hsub : (Finset.univ.filter fun v ↦ (u, v) ∈ st.qAbs) ⊆
                  (Finset.univ.filter fun v ↦ (u, v) ∈ qAbs3) := by
                intro v hv
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
                exact hqabs_sub hv
              exact hq.trans (Nat.mul_le_mul_left 2 (Finset.card_le_card hsub))
        let ansVec : Fin queries.length → Option (Fin n) := fun i ↦
          ansList[i.1]'(by rw [hans.2.2.1]; exact i.isLt)
        obtain ⟨entry_fin, active_fin, cover_fin, qAbs_fin, miss_fin, out,
            href_rem, heval_rem, hcov_fin, hT_fin, hact_fin, hqabs_fin, hmiss_fin, hreason_fin⟩ :=
          ih (r + 1) (by omega) (next ansVec) stNext hcov4 hTcard4 hact_deg4 hact_qabs4
            hret_full4 hqabs4 hmiss4 hret_reason4
        refine ⟨entry_fin, active_fin, cover_fin, qAbs_fin, miss_fin, out,
          href_total.trans href_rem, ?_, hcov_fin, hT_fin, hact_fin, hqabs_fin, hmiss_fin,
          hreason_fin⟩
        intro G hG
        simp only [DetDemandAlg.eval_step]
        have hcomp3 : IsCompletion entry3 G :=
          ((refines_retireVertices entry3 damaged).trans href_rem).isCompletion hG
        have hvec_eq : (fun i : Fin queries.length ↦ dem G queries[i]) = ansVec := by
          funext i
          exact hans.2.2.2.1 G hcomp3 i
        rw [hvec_eq]
        exact heval_rem G hG
  let initSt : AdvState n := ⟨fun _ ↦ none, Finset.univ, ∅, ∅, ∅⟩
  obtain ⟨entry_fin, active_fin, cover_fin, qAbs_fin, miss_fin, out,
      _, heval, hcov_fin, hT_fin, hact_fin, hqabs_fin, hmiss_fin, hreason_fin⟩ :=
    hrun k 0 (by omega) alg initSt (by simp [initSt]) (by simp [initSt])
      (by intro u _; simp [initSt]; omega) (by simp [initSt]) (by simp [initSt])
      (by simp [initSt]) (by simp [initSt]) (by simp [initSt])
  let G_small := smallCompletion entry_fin
  let G_large := largeCompletion entry_fin
  refine ⟨G_small, G_large, ?_, ?_, cover_fin, ?_, ?_⟩
  · rw [heval G_small (isCompletion_smallCompletion entry_fin),
      heval G_large (isCompletion_largeCompletion entry_fin)]
  · -- Lower bound `μ(G_large) ≥ ⌊n / 2⌋`.
    have hdeg_large : ∀ u ∈ active_fin, n < 2 * leftDeg G_large u := by
      intro u hu
      have habs := hact_fin u hu
      have hcomp : (Finset.univ.filter fun v : Fin n ↦ entry_fin (u, v) = some false).card +
          leftDeg G_large u = n := by
        rw [leftDeg_eq_card]
        have hdisj : Disjoint
            (Finset.univ.filter fun v : Fin n ↦ entry_fin (u, v) = some false)
            (leftNeighbors G_large u) := by
          rw [Finset.disjoint_left]
          intro v hv1 hv2
          rw [Finset.mem_filter] at hv1
          rw [mem_leftNeighbors] at hv2
          simp only [G_large, largeCompletion, hv1.2] at hv2
          exact absurd hv2 (by simp)
        have hunion :
            (Finset.univ.filter fun v : Fin n ↦ entry_fin (u, v) = some false) ∪
              leftNeighbors G_large u = Finset.univ := by
          ext v
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
            mem_leftNeighbors, G_large, largeCompletion]
          cases entry_fin (u, v) with
          | none => simp
          | some b => cases b <;> simp
        rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_fin]
      omega
    have hact_card : n / 2 ≤ active_fin.card := by
      let damRet : Finset (Fin n) :=
        Finset.univ.filter fun u ↦ n ≤ 2 * (Finset.univ.filter fun v ↦ (u, v) ∈ qAbs_fin).card
      have hdam_sum : damRet.card * n ≤ 2 * qAbs_fin.card := by
        calc
          damRet.card * n = ∑ _u ∈ damRet, n := by simp
          _ ≤ ∑ u ∈ damRet, 2 * (Finset.univ.filter fun v ↦ (u, v) ∈ qAbs_fin).card :=
              Finset.sum_le_sum fun u hu ↦ (Finset.mem_filter.mp hu).2
          _ = 2 * ∑ u ∈ damRet, (Finset.univ.filter fun v ↦ (u, v) ∈ qAbs_fin).card := by
              rw [Finset.mul_sum]
          _ ≤ 2 * ∑ u : Fin n, (Finset.univ.filter fun v ↦ (u, v) ∈ qAbs_fin).card := by
              exact Nat.mul_le_mul_left 2
                (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _)
          _ = 2 * qAbs_fin.card := by
              congr 1
              have hcard_eq : (∑ u : Fin n, (Finset.univ.filter fun v ↦ (u, v) ∈ qAbs_fin).card) =
                  (Finset.univ.filter fun p : Fin n × Fin n ↦ p ∈ qAbs_fin).card := by
                simp only [Finset.card_filter]
                exact (Fintype.sum_prod_type
                  (fun p : Fin n × Fin n ↦ if p ∈ qAbs_fin then 1 else 0)).symm
              rw [hcard_eq]
              simp
      have hqabs_n2 : 64 * qAbs_fin.card ≤ n ^ 2 := by
        have hθmul : 64 * k * q * θ ≤ n ^ 2 := by
          rw [mul_comm]; exact Nat.div_mul_le_self (n ^ 2) (64 * k * q)
        calc
          64 * qAbs_fin.card ≤ 64 * (k * q * θ) := Nat.mul_le_mul_left 64 hqabs_fin
          _ = 64 * k * q * θ := by ring
          _ ≤ n ^ 2 := hθmul
      have hdam_le : (damRet.card : ℝ) ≤ (n : ℝ) / 32 := by
        have h1 : 32 * damRet.card * n ≤ n * n := by
          calc
            32 * damRet.card * n = 32 * (damRet.card * n) := by ring
            _ ≤ 32 * (2 * qAbs_fin.card) := Nat.mul_le_mul_left 32 hdam_sum
            _ = 64 * qAbs_fin.card := by ring
            _ ≤ n ^ 2 := hqabs_n2
            _ = n * n := sq n
        have h2 : 32 * damRet.card ≤ n := Nat.le_of_mul_le_mul_right h1 hn1
        have h3 : (32 * damRet.card : ℝ) ≤ n := by exact_mod_cast h2
        linarith
      have hcompl : active_finᶜ ⊆ miss_fin ∪ damRet := by
        intro u hu
        have hunot : u ∉ active_fin := Finset.mem_compl.mp hu
        rcases hreason_fin u hunot with hm | hd
        · exact Finset.mem_union_left _ hm
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hd⟩)
      have hcompl_card : (active_finᶜ.card : ℝ) ≤ (n : ℝ) / 8 + (n : ℝ) / 32 := by
        have h1 : active_finᶜ.card ≤ miss_fin.card + damRet.card :=
          (Finset.card_le_card hcompl).trans (Finset.card_union_le _ _)
        have h2 : (active_finᶜ.card : ℝ) ≤ (miss_fin.card : ℝ) + (damRet.card : ℝ) := by
          exact_mod_cast h1
        linarith
      have hsum_act : (active_fin.card : ℝ) + (active_finᶜ.card : ℝ) = n := by
        have := Finset.card_add_card_compl active_fin
        rw [Fintype.card_fin] at this
        exact_mod_cast this
      have hact_real : (n : ℝ) / 2 ≤ (active_fin.card : ℝ) := by linarith
      have hdiv_le : ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) / 2 := by
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
        exact_mod_cast Nat.div_mul_le_self n 2
      exact_mod_cast hdiv_le.trans hact_real
    exact exists_matching_of_high_deg G_large active_fin hact_card hdeg_large
  · intro u v huv
    right
    simp only [G_small, smallCompletion] at huv
    cases he : entry_fin (u, v) with
    | none => simp [he] at huv
    | some b =>
      cases b
      · simp [he] at huv
      · exact hcov_fin (u, v) he
  · -- Size bound `|cover_fin| ≤ k * h ≤ 512 * (k² q / n) * Λ`.
    have hθ_lb : (n : ℝ) ^ 2 / (128 * (k : ℝ) * q) ≤ (θ : ℝ) := by
      have hlt : n ^ 2 < (θ + 1) * (64 * k * q) := by
        have hdm : 64 * k * q * θ + n ^ 2 % (64 * k * q) = n ^ 2 :=
          Nat.div_add_mod (n ^ 2) (64 * k * q)
        have hmod := Nat.mod_lt (n ^ 2) (by positivity : 0 < 64 * k * q)
        nlinarith
      have h2θ : θ + 1 ≤ 2 * θ := by omega
      have hle : n ^ 2 ≤ 2 * θ * (64 * k * q) := le_trans hlt.le (Nat.mul_le_mul_right _ h2θ)
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 128 * k * q)]
      have h' : ((n ^ 2 : ℕ) : ℝ) ≤ (2 * θ * (64 * k * q) : ℕ) := by exact_mod_cast hle
      push_cast at h'
      linarith
    have hn_div_θ : (n : ℝ) / θ ≤ 128 * (k : ℝ) * q / n := by
      have hpos : 0 < (n : ℝ) ^ 2 / (128 * (k : ℝ) * q) := by positivity
      calc
        (n : ℝ) / θ ≤ (n : ℝ) / ((n : ℝ) ^ 2 / (128 * (k : ℝ) * q)) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg n) hpos hθ_lb
        _ = 128 * (k : ℝ) * q / n := by
          have hn0 : (n : ℝ) ≠ 0 := by positivity
          have hk0 : (k : ℝ) ≠ 0 := by positivity
          have hq0 : (q : ℝ) ≠ 0 := by positivity
          field_simp
    have hlog_le : Real.log (16 * (k : ℝ) * q / n) ≤ 3 * lambdaParam n k q := by
      rw [lambdaParam_eq]
      set x : ℝ := (k : ℝ) * q / n
      have hx1 : 1 ≤ x := by
        rw [one_le_div (by positivity : (0 : ℝ) < n)]
        exact_mod_cast hkq
      have harg : 16 * (k : ℝ) * q / n = 16 * x := by ring
      have hpow : 16 * x ≤ (2 + x) ^ 3 := by
        have hdiff : (2 + x) ^ 3 - 16 * x = (x - 1) ^ 3 + 9 * (x - 1) ^ 2 + 11 * (x - 1) + 11 := by
          ring
        have hx1' : 0 ≤ x - 1 := sub_nonneg.mpr hx1
        have hnn : 0 ≤ (x - 1) ^ 3 + 9 * (x - 1) ^ 2 + 11 * (x - 1) + 11 := by positivity
        linarith
      have h1 : Real.log (16 * x) ≤ Real.log ((2 + x) ^ 3) :=
        Real.log_le_log (by positivity) hpow
      rw [Real.log_pow] at h1
      simpa [harg, x] using h1
    have hlam_ge : (1 : ℝ) ≤ 2 * lambdaParam n k q := by
      rw [lambdaParam_eq]
      have hx1 : (1 : ℝ) ≤ (k * q : ℝ) / n := by
        rw [one_le_div (by positivity : (0 : ℝ) < n)]
        exact_mod_cast hkq
      have h3 : (3 : ℝ) ≤ 2 + (k * q : ℝ) / n := by linarith
      have hexp : Real.exp (1 / 2) ≤ 3 := by
        have hsq : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
          rw [← Real.exp_nat_mul]; norm_num
        have he3 : Real.exp 1 < 3 := by
          have := Real.exp_one_lt_d9; linarith
        nlinarith [Real.exp_pos (1 / 2)]
      have hlog : (1 / 2 : ℝ) ≤ Real.log 3 := by
        rw [← Real.log_exp (1 / 2)]
        exact Real.log_le_log (Real.exp_pos _) hexp
      have hlog2 : Real.log 3 ≤ Real.log (2 + (k * q : ℝ) / n) :=
        Real.log_le_log (by norm_num) h3
      linarith
    have hh_le : (h : ℝ) ≤ 1 + ((n : ℝ) / θ) * Real.log (16 * (k : ℝ) * q / n) := by
      have h1_nat : h ≤ ⌈((n : ℝ) / θ) * Real.log (16 * (k : ℝ) * q / n)⌉₊ := min_le_right n _
      have h1 : (h : ℝ) ≤ (⌈((n : ℝ) / θ) * Real.log (16 * (k : ℝ) * q / n)⌉₊ : ℝ) := by
        exact_mod_cast h1_nat
      have hnn : 0 ≤ ((n : ℝ) / θ) * Real.log (16 * (k : ℝ) * q / n) := by
        have harg : (1 : ℝ) ≤ 16 * (k : ℝ) * q / n := by
          rw [one_le_div (by positivity : (0 : ℝ) < n)]
          have : (n : ℝ) ≤ (k : ℝ) * q := by exact_mod_cast hkq
          linarith
        exact mul_nonneg (by positivity) (Real.log_nonneg harg)
      have h2 := Nat.ceil_lt_add_one hnn
      linarith
    have hkq_div : (1 : ℝ) ≤ (k : ℝ) * q / n := by
      rw [one_le_div (by positivity : (0 : ℝ) < n)]
      exact_mod_cast hkq
    have hterm : ((n : ℝ) / θ) * Real.log (16 * (k : ℝ) * q / n) ≤
        384 * ((k : ℝ) * q / n) * lambdaParam n k q := by
      have hlog_nn : 0 ≤ Real.log (16 * (k : ℝ) * q / n) := by
        apply Real.log_nonneg
        rw [one_le_div (by positivity : (0 : ℝ) < n)]
        have : (n : ℝ) ≤ (k : ℝ) * q := by exact_mod_cast hkq
        linarith
      calc
        ((n : ℝ) / θ) * Real.log (16 * (k : ℝ) * q / n)
            ≤ (128 * (k : ℝ) * q / n) * (3 * lambdaParam n k q) :=
              mul_le_mul hn_div_θ hlog_le hlog_nn (by positivity)
        _ = 384 * ((k : ℝ) * q / n) * lambdaParam n k q := by ring
    have hh_bound : (h : ℝ) ≤ 512 * ((k : ℝ) * q / n) * lambdaParam n k q := by
      have h1le : (1 : ℝ) ≤ 2 * ((k : ℝ) * q / n) * lambdaParam n k q := by
        have hlp : 0 ≤ lambdaParam n k q := (lambdaParam_pos hn1).le
        nlinarith
      linarith
    calc
      (cover_fin.card : ℝ) ≤ (k : ℝ) * (h : ℝ) := by exact_mod_cast hT_fin
      _ ≤ (k : ℝ) * (512 * ((k : ℝ) * q / n) * lambdaParam n k q) :=
        mul_le_mul_of_nonneg_left hh_bound (Nat.cast_nonneg k)
      _ = 512 * ((k : ℝ) ^ 2 * q / n) * lambdaParam n k q := by ring

end Adversary


end Papers.arxiv_2610_18777
