module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kenny Chen, "A Quantum/Classical Example
   Oracle Separation for Making Things Up", arXiv:2608.11648, https://arxiv.org/abs/2608.11648.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_11648.ApproxSimon
public import Papers.arxiv_2608_11648.IdealWorldCoupling
public import Papers.arxiv_2608_11648.Preliminaries
public import Papers.arxiv_2608_11648.Pseudoperiod
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Pairing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Classical-Example Lower Bound and Quantum/Classical Separation (Theorem 4.2)

This module completes the formalization of Section 4.2 of `arXiv:2608.11648`, proving
**Theorem 4.2** (`thm:qsample_gennable_sample_not_learnable`, `main.tex:466-487`) unconditionally
under standard Lean axioms:

* **Classical-example PAC-GEN learners** (`GenTree`, `ClassicalOracleGenLearner`,
  `ofSampleOracle`, `PolyQueryClassicalGenLearner`): models arbitrary randomized or quantum
  learners interacting classically with `SAMPLE(D_f)` (or full adaptive classical query access to
  `f`, Footnote 6) and classical oracle `𝒲 = g`, outputting a `g`-only generator with no further
  access to `f`.
* **Quantitative TV lower bound** (`classical_sample_expected_tvDist_ge`,
  `classical_sample_exists_good_failure`): any `(q_s, q_g, q_gen)`-query learner incurs average
  TV distance at least `1 - (q_s + 1) / 2^n - (q_s + q_g + q_gen + 1).choose 2 / (2^n - 1)`,
  and conditioning on `g ∈ goodPASBase n` loses at most `2^(-2n)`.
* **Theorem 4.2** (`qsample_gennable_sample_not_learnable_single`,
  `qsample_gennable_sample_not_learnable`): both finite-`n` and single-fixed-oracle separations
  showing that `QSAMPLE` efficiently PAC-generates `𝒞_g` with `3 * (n + s)` quantum examples
  (TV distance `0`, certified polynomial-time `simonSolveBool`, `2`-query classical generator),
  while no polynomial-query learner with classical `SAMPLE` and `g`-oracle access can
  `(ε, δ)`-PAC-generate `𝒞_g` for any `ε < 1, δ < 1`.
-/

public section

namespace Papers.arxiv_2608_11648

open Finset Turing.MultiTapeTM
open Cslib Cslib.BitString Cslib.Probability
open scoped ENNReal

/-! ### Classical-Example PAC-GEN Learners -/

/-- A deterministic `g`-only generator tree: makes `0` queries to `f` (`main.tex:474`) and at most
`q_gen` classical oracle queries to `g`, outputting a candidate sample `(x*, y*)`. -/
structure GenTree (n q_gen : ℕ) where
  /-- The underlying dual-oracle query tree. -/
  tree : DualQueryTree n (BitString n × BitString n)
  /-- The generator makes no queries to `f`. -/
  fQueries_zero : tree.fQueries = 0
  /-- The generator makes at most `q_gen` queries to `g`. -/
  gQueries_le : tree.gQueries ≤ q_gen

/-- A randomized adaptive PAC-GEN learner with classical oracle access to `f` (at most `q_s`
queries, strictly stronger than `q_s` draws from `SAMPLE(D_f)`) and classical oracle access to `g`
(at most `q_g` queries during learning, and at most `q_gen` queries to `g` and `0` queries to `f`
per outputted sample of the generator). Any quantum algorithm with classical `SAMPLE(D_f)` and
classical `g`-oracle access reduces information-theoretically to this model with identical query
counts `(q_s, q_g, q_gen)` (`main.tex:476`). -/
structure ClassicalOracleGenLearner (n q_s q_g q_gen : ℕ) where
  /-- Finite randomness space of the learning phase (including `SAMPLE` inputs). -/
  CoinL : Type
  /-- Finiteness of the learner randomness space `CoinL`. -/
  [fintypeCoinL : Fintype CoinL]
  /-- Distribution over the learner's internal randomness. -/
  distL : PMF CoinL
  /-- Finite randomness space of the outputted generator. -/
  CoinG : Type
  /-- Finiteness of the generator randomness space `CoinG`. -/
  [fintypeCoinG : Fintype CoinG]
  /-- Independent fresh randomness distribution used by the generator. -/
  distG : PMF CoinG
  /-- For each learner coin `r`, a dual-oracle query tree returning a `g`-only generator mapping
  generator coins `c : CoinG` to a `GenTree n q_gen`. -/
  learnTree : CoinL → DualQueryTree n (CoinG → GenTree n q_gen)
  /-- The learning phase makes at most `q_s` queries to `f`. -/
  learn_fQueries_le : ∀ r, (learnTree r).fQueries ≤ q_s
  /-- The learning phase makes at most `q_g` queries to `g`. -/
  learn_gQueries_le : ∀ r, (learnTree r).gQueries ≤ q_g

attribute [local instance] ClassicalOracleGenLearner.fintypeCoinL
  ClassicalOracleGenLearner.fintypeCoinG

namespace ClassicalOracleGenLearner

/-- The distribution generated by the generator outputted on learner coin `r`. -/
noncomputable def evalGen {n q_s q_g q_gen : ℕ}
    (L : ClassicalOracleGenLearner n q_s q_g q_gen)
    (f g : BitString n → BitString n) (r : L.CoinL) : PMF (BitString n × BitString n) :=
  L.distG.map fun c ↦ (((L.learnTree r).eval f g) c).tree.eval f g

/-- Expected TV distance between the learner's outputted generator and `D_f`. -/
noncomputable def expectedTV {n q_s q_g q_gen : ℕ}
    (L : ClassicalOracleGenLearner n q_s q_g q_gen)
    (f g : BitString n → BitString n) : ℝ :=
  ∑ r : L.CoinL, (L.distL r).toReal * tvDistPMF (L.evalGen f g r) (inducedDist f)

/-- Probability that the learner outputs an `ε`-approximate generator for `D_f`. -/
noncomputable def pacGenSuccessProb {n q_s q_g q_gen : ℕ}
    (L : ClassicalOracleGenLearner n q_s q_g q_gen)
    (f g : BitString n → BitString n) (ε : ℝ) : ℝ :=
  (L.distL.toOuterMeasure {r | tvDistPMF (L.evalGen f g r) (inducedDist f) ≤ ε}).toReal

/-- `expectedTV` is nonnegative. -/
theorem expectedTV_nonneg {n q_s q_g q_gen : ℕ}
    (L : ClassicalOracleGenLearner n q_s q_g q_gen)
    (f g : BitString n → BitString n) :
    0 ≤ L.expectedTV f g :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (tvDistPMF_nonneg _ _)

/-- `expectedTV` is always at most `1`. -/
theorem expectedTV_le_one {n q_s q_g q_gen : ℕ}
    (L : ClassicalOracleGenLearner n q_s q_g q_gen)
    (f g : BitString n → BitString n) :
    L.expectedTV f g ≤ 1 := by
  calc L.expectedTV f g
      ≤ ∑ r : L.CoinL, (L.distL r).toReal * 1 :=
        Finset.sum_le_sum fun r _ ↦
          mul_le_mul_of_nonneg_left (tvDistPMF_le_one _ _) ENNReal.toReal_nonneg
    _ = 1 := by simp only [mul_one]; exact Cslib.Probability.PMF.sum_toReal _

/-- Markov bound linking PAC-GEN success probability to expected TV distance:
if `Pr[TV ≤ ε] ≥ 1 - δ` (with `ε ≤ 1`), then `expectedTV ≤ 1 - (1 - ε) * (1 - δ)`. -/
theorem expectedTV_le_of_pacGenSuccessProb {n q_s q_g q_gen : ℕ}
    (L : ClassicalOracleGenLearner n q_s q_g q_gen)
    (f g : BitString n → BitString n) {ε δ : ℝ} (hε : ε ≤ 1)
    (hsucc : 1 - δ ≤ L.pacGenSuccessProb f g ε) :
    L.expectedTV f g ≤ 1 - (1 - ε) * (1 - δ) := by
  classical
  set good : Finset L.CoinL :=
    univ.filter fun r ↦ tvDistPMF (L.evalGen f g r) (inducedDist f) ≤ ε
  have hgood_mass : (∑ r ∈ good, (L.distL r).toReal) = L.pacGenSuccessProb f g ε := by
    unfold pacGenSuccessProb
    rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal, Finset.sum_filter]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    by_cases hr : tvDistPMF (L.evalGen f g r) (inducedDist f) ≤ ε <;> simp [hr]
  have hsplit := (Finset.sum_filter_add_sum_filter_not (s := (univ : Finset L.CoinL))
    (fun r ↦ tvDistPMF (L.evalGen f g r) (inducedDist f) ≤ ε)
    (fun r ↦ (L.distL r).toReal * tvDistPMF (L.evalGen f g r) (inducedDist f))).symm
  have hmass_split := Finset.sum_filter_add_sum_filter_not (s := (univ : Finset L.CoinL))
    (fun r ↦ tvDistPMF (L.evalGen f g r) (inducedDist f) ≤ ε) (fun r ↦ (L.distL r).toReal)
  rw [Cslib.Probability.PMF.sum_toReal] at hmass_split
  have hpart1 :
      (∑ r ∈ good, (L.distL r).toReal * tvDistPMF (L.evalGen f g r) (inducedDist f)) ≤
        (∑ r ∈ good, (L.distL r).toReal) * ε := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun r hr ↦
      mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hr).2 ENNReal.toReal_nonneg
  have hpart2 :
      (∑ r ∈ univ.filter (fun r ↦ ¬tvDistPMF (L.evalGen f g r) (inducedDist f) ≤ ε),
          (L.distL r).toReal * tvDistPMF (L.evalGen f g r) (inducedDist f)) ≤
        ∑ r ∈ univ.filter (fun r ↦ ¬tvDistPMF (L.evalGen f g r) (inducedDist f) ≤ ε),
          (L.distL r).toReal :=
    Finset.sum_le_sum fun _ _ ↦
      mul_le_of_le_one_right ENNReal.toReal_nonneg (tvDistPMF_le_one _ _)
  have h1me : 0 ≤ 1 - ε := by linarith
  have hmul : (1 - ε) * (1 - δ) ≤ (1 - ε) * L.pacGenSuccessProb f g ε :=
    mul_le_mul_of_nonneg_left hsucc h1me
  unfold expectedTV
  rw [hsplit]
  change (∑ r ∈ good, _) + (∑ r ∈ univ.filter _, _) ≤ _
  have hrest : (∑ r ∈ univ.filter (fun r ↦ ¬tvDistPMF (L.evalGen f g r) (inducedDist f) ≤ ε),
      (L.distL r).toReal) = 1 - L.pacGenSuccessProb f g ε := by
    have : ∑ r ∈ good, (L.distL r).toReal = L.pacGenSuccessProb f g ε := hgood_mass
    linarith
  rw [hgood_mass] at hpart1
  nlinarith

/-- Embedding a non-adaptive `SAMPLE(D_f)` learner (which draws `q_s` independent random inputs
`x₁, ..., x_{q_s} ∼ U({0, 1}^n)`, receives `(x_i, f(x_i))`, makes `≤ q_g` queries to `g`, and
outputs a `q_gen`-query `g`-only generator) directly into `ClassicalOracleGenLearner`. -/
noncomputable def ofSampleOracle {n q_s q_g q_gen : ℕ}
    {Coin : Type} [Fintype Coin] (dist : PMF Coin)
    {CoinG : Type} [Fintype CoinG] (distG : PMF CoinG)
    (postLearn : Coin → List (BitString n × BitString n) →
      DualQueryTree n (CoinG → GenTree n q_gen))
    (hpost_f : ∀ c S, (postLearn c S).fQueries = 0)
    (hpost_g : ∀ c S, (postLearn c S).gQueries ≤ q_g) :
    ClassicalOracleGenLearner n q_s q_g q_gen where
  CoinL := (Fin q_s → BitString n) × Coin
  fintypeCoinL := inferInstance
  distL := (PMF.uniformOfFintype (Fin q_s → BitString n)).bind fun xs ↦ dist.map (xs, ·)
  CoinG := CoinG
  fintypeCoinG := inferInstance
  distG := distG
  learnTree := fun p ↦ (DualQueryTree.queryFList (List.ofFn p.1)).bind (postLearn p.2)
  learn_fQueries_le := fun p ↦ by
    have hb := DualQueryTree.fQueries_bind_le (DualQueryTree.queryFList (List.ofFn p.1))
      (postLearn p.2) (q := 0) (fun S ↦ le_of_eq (hpost_f p.2 S))
    have hq := DualQueryTree.fQueries_queryFList_le (List.ofFn p.1)
    simp only [List.length_ofFn, Nat.add_zero] at hb hq
    exact le_trans hb hq
  learn_gQueries_le := fun p ↦ by
    have hb := DualQueryTree.gQueries_bind_le (DualQueryTree.queryFList (List.ofFn p.1))
      (postLearn p.2) (q := q_g) (hpost_g p.2)
    rw [DualQueryTree.gQueries_queryFList, Nat.zero_add] at hb
    exact hb

end ClassicalOracleGenLearner

/-! ### Quantitative Classical-Example TV Lower Bound -/

/-- **Quantitative Classical-Example TV Lower Bound** (`main.tex:480-486`):
for any `n ≥ 1` and any adaptive `(q_s, q_g, q_gen)`-query `ClassicalOracleGenLearner` `L`,
averaging over uniformly random `g : {0, 1}^n → {0, 1}^n` and uniformly random nonzero `a`:
`𝔼_{g, a ≠ 0}[TV(D_G, D_{f_a})]` is at least
`1 - (q_s + 1) / 2^n - (q_s + q_g + q_gen + 1).choose 2 / (2^n - 1)`. -/
theorem classical_sample_expected_tvDist_ge {n q_s q_g q_gen : ℕ} (hn : 1 ≤ n)
    (L : ClassicalOracleGenLearner n q_s q_g q_gen) :
    1 - ((q_s : ℝ) + 1) / (2 : ℝ) ^ n -
      (((q_s + q_g + q_gen + 1).choose 2 : ℝ)) / ((2 : ℝ) ^ n - 1) ≤
    ((2 : ℝ) ^ n - 1)⁻¹ *
      ∑ a ∈ univ.erase (0 : BitString n),
        ∑ g : BitString n → BitString n,
          ((PMF.uniformOfFintype (BitString n → BitString n)) g).toReal *
            L.expectedTV (pasFun g a) g := by
  classical
  have h2n_gt1 : (1 : ℝ) < (2 : ℝ) ^ n := by
    have : 2 ≤ 2 ^ n := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hn
    have : (2 : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast this
    linarith
  have hden_pos : (0 : ℝ) < (2 : ℝ) ^ n - 1 := by linarith
  have herase_card : ((univ.erase (0 : BitString n)).card : ℝ) = (2 : ℝ) ^ n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Cslib.BitString.card,
      Nat.cast_sub Nat.one_le_two_pow]
    push_cast; rfl
  set μg := PMF.uniformOfFintype (BitString n → BitString n)
  -- For each learner coin `r`, lower-bound the average TV over `(a, g)`.
  have hper_r (r : L.CoinL) :
      1 - ((q_s : ℝ) + 1) / (2 : ℝ) ^ n -
        (((q_s + q_g + q_gen + 1).choose 2 : ℝ)) / ((2 : ℝ) ^ n - 1) ≤
      ((2 : ℝ) ^ n - 1)⁻¹ *
        ∑ a ∈ univ.erase (0 : BitString n),
          ∑ g : BitString n → BitString n,
            (μg g).toReal * tvDistPMF (L.evalGen (pasFun g a) g r) (inducedDist (pasFun g a)) := by
    let T (c : L.CoinG) : DualQueryTree n (BitString n × BitString n) :=
      (L.learnTree r).bind fun G ↦ (G c).tree
    have hT_eval (c : L.CoinG) (f g : BitString n → BitString n) :
        (T c).eval f g = (((L.learnTree r).eval f g) c).tree.eval f g :=
      DualQueryTree.eval_bind _ _ f g
    have hT_fVis (c : L.CoinG) (f g : BitString n → BitString n) :
        (T c).fVisited f g = (L.learnTree r).fVisited f g := by
      rw [DualQueryTree.fVisited_bind,
        DualQueryTree.fVisited_eq_empty_of_fQueries_zero
          ((((L.learnTree r).eval f g) c).fQueries_zero),
        Finset.union_empty]
    have hT_fQ (c : L.CoinG) : (T c).fQueries ≤ q_s := by
      have hb := DualQueryTree.fQueries_bind_le (L.learnTree r) (fun G ↦ (G c).tree)
        (q := 0) (fun G ↦ le_of_eq (G c).fQueries_zero)
      have hl := L.learn_fQueries_le r
      dsimp only [T]
      omega
    have hT_gQ (c : L.CoinG) : (T c).gQueries ≤ q_g + q_gen := by
      have hb := DualQueryTree.gQueries_bind_le (L.learnTree r) (fun G ↦ (G c).tree)
        (q := q_gen) (fun G ↦ (G c).gQueries_le)
      have hl := L.learn_gQueries_le r
      dsimp only [T]
      omega
    -- Pointwise Lemma 2.1 lower bound for fixed `(a, g)`.
    have hpt (a : BitString n) (g : BitString n → BitString n) :
        1 - (q_s : ℝ) / (2 : ℝ) ^ n -
          ∑ c : L.CoinG, (L.distG c).toReal *
            (if ((T c).eval (pasFun g a) g).1 ∉ (T c).fVisited (pasFun g a) g ∧
                ((T c).eval (pasFun g a) g).2 = pasFun g a ((T c).eval (pasFun g a) g).1
            then (1 : ℝ) else 0) ≤
          tvDistPMF (L.evalGen (pasFun g a) g r) (inducedDist (pasFun g a)) := by
      set K := (L.learnTree r).fVisited (pasFun g a) g
      have htv := tvDistPMF_inducedDist_ge_of_knownSet
        (L.evalGen (pasFun g a) g r) (pasFun g a) K
      have hK_le : (#K : ℝ) / (2 : ℝ) ^ n ≤ (q_s : ℝ) / (2 : ℝ) ^ n := by
        have hnat : #K ≤ q_s :=
          le_trans ((L.learnTree r).card_fVisited_le (pasFun g a) g) (L.learn_fQueries_le r)
        exact div_le_div_of_nonneg_right (by exact_mod_cast hnat) (by positivity)
      have hev :
          ((L.evalGen (pasFun g a) g r).toOuterMeasure
            {p | p.1 ∉ K ∧ p.2 = pasFun g a p.1}).toReal =
          ∑ c : L.CoinG, (L.distG c).toReal *
            (if ((T c).eval (pasFun g a) g).1 ∉ (T c).fVisited (pasFun g a) g ∧
                ((T c).eval (pasFun g a) g).2 = pasFun g a ((T c).eval (pasFun g a) g).1
            then (1 : ℝ) else 0) := by
        unfold ClassicalOracleGenLearner.evalGen
        rw [PMF.toOuterMeasure_map_apply, Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [hT_eval c, hT_fVis c]
        by_cases hc : ((((L.learnTree r).eval (pasFun g a) g) c).tree.eval (pasFun g a) g).1 ∉ K ∧
            ((((L.learnTree r).eval (pasFun g a) g) c).tree.eval (pasFun g a) g).2 =
              pasFun g a ((((L.learnTree r).eval (pasFun g a) g) c).tree.eval (pasFun g a) g).1
        · have hm : c ∈ (fun c ↦ (((L.learnTree r).eval (pasFun g a) g) c).tree.eval (pasFun g a) g)
              ⁻¹' {p | p.1 ∉ K ∧ p.2 = pasFun g a p.1} := hc
          rw [ite_eq_left hm, ite_eq_left hc, mul_one]
        · have hm : c ∉ (fun c ↦ (((L.learnTree r).eval (pasFun g a) g) c).tree.eval (pasFun g a) g)
              ⁻¹' {p | p.1 ∉ K ∧ p.2 = pasFun g a p.1} := hc
          rw [ite_eq_right hm, ite_eq_right hc, mul_zero]
      linarith
    -- Upper-bound the averaged fresh-guess expectation using `prob_freshGuess_avg_le`.
    have hguess_avg :
        ((2 : ℝ) ^ n - 1)⁻¹ *
          ∑ a ∈ univ.erase (0 : BitString n),
            ∑ g : BitString n → BitString n,
              (μg g).toReal *
                ∑ c : L.CoinG, (L.distG c).toReal *
                  (if ((T c).eval (pasFun g a) g).1 ∉ (T c).fVisited (pasFun g a) g ∧
                      ((T c).eval (pasFun g a) g).2 = pasFun g a ((T c).eval (pasFun g a) g).1
                  then (1 : ℝ) else 0) ≤
        ((2 : ℝ) ^ n)⁻¹ + ((q_s + q_g + q_gen + 1).choose 2 : ℝ) / ((2 : ℝ) ^ n - 1) := by
      have hswap :
          ((2 : ℝ) ^ n - 1)⁻¹ *
            ∑ a ∈ univ.erase (0 : BitString n),
              ∑ g : BitString n → BitString n,
                (μg g).toReal *
                  ∑ c : L.CoinG, (L.distG c).toReal *
                    (if ((T c).eval (pasFun g a) g).1 ∉ (T c).fVisited (pasFun g a) g ∧
                        ((T c).eval (pasFun g a) g).2 = pasFun g a ((T c).eval (pasFun g a) g).1
                    then (1 : ℝ) else 0) =
          ∑ c : L.CoinG, (L.distG c).toReal *
            (((2 : ℝ) ^ n - 1)⁻¹ *
              ∑ a ∈ univ.erase (0 : BitString n),
                (μg.toOuterMeasure
                  {g | ((T c).eval (pasFun g a) g).1 ∉ (T c).fVisited (pasFun g a) g ∧
                    ((T c).eval (pasFun g a) g).2 =
                      pasFun g a ((T c).eval (pasFun g a) g).1}).toReal) := by
        have hstep1 (a : BitString n) :
            (∑ g : BitString n → BitString n,
              (μg g).toReal *
                ∑ c : L.CoinG, (L.distG c).toReal *
                  (if ((T c).eval (pasFun g a) g).1 ∉ (T c).fVisited (pasFun g a) g ∧
                      ((T c).eval (pasFun g a) g).2 = pasFun g a ((T c).eval (pasFun g a) g).1
                  then (1 : ℝ) else 0)) =
            ∑ c : L.CoinG, (L.distG c).toReal *
              (μg.toOuterMeasure
                {g | ((T c).eval (pasFun g a) g).1 ∉ (T c).fVisited (pasFun g a) g ∧
                  ((T c).eval (pasFun g a) g).2 =
                    pasFun g a ((T c).eval (pasFun g a) g).1}).toReal := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal, Finset.mul_sum]
          refine Finset.sum_congr rfl fun g _ ↦ ?_
          by_cases hg : ((T c).eval (pasFun g a) g).1 ∉ (T c).fVisited (pasFun g a) g ∧
              ((T c).eval (pasFun g a) g).2 = pasFun g a ((T c).eval (pasFun g a) g).1
          · have hm : g ∈ ({g | ((T c).eval (pasFun g a) g).1 ∉ (T c).fVisited (pasFun g a) g ∧
                ((T c).eval (pasFun g a) g).2 = pasFun g a ((T c).eval (pasFun g a) g).1} :
                Set (BitString n → BitString n)) := hg
            rw [ite_eq_left hg, ite_eq_left hm]; ring
          · have hm : g ∉ ({g | ((T c).eval (pasFun g a) g).1 ∉ (T c).fVisited (pasFun g a) g ∧
                ((T c).eval (pasFun g a) g).2 = pasFun g a ((T c).eval (pasFun g a) g).1} :
                Set (BitString n → BitString n)) := hg
            rw [ite_eq_right hg, ite_eq_right hm]; ring
        simp_rw [hstep1]
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [← Finset.mul_sum]
        ring
      rw [hswap]
      have hterm (c : L.CoinG) :
          (L.distG c).toReal *
            (((2 : ℝ) ^ n - 1)⁻¹ *
              ∑ a ∈ univ.erase (0 : BitString n),
                (μg.toOuterMeasure
                  {g | ((T c).eval (pasFun g a) g).1 ∉ (T c).fVisited (pasFun g a) g ∧
                    ((T c).eval (pasFun g a) g).2 =
                      pasFun g a ((T c).eval (pasFun g a) g).1}).toReal) ≤
          (L.distG c).toReal *
            (((2 : ℝ) ^ n)⁻¹ + ((q_s + q_g + q_gen + 1).choose 2 : ℝ) / ((2 : ℝ) ^ n - 1)) := by
        refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        have hb := prob_freshGuess_avg_le hn (T c) (hT_fQ c) (hT_gQ c)
        simpa [add_assoc] using hb
      calc _ ≤ ∑ c : L.CoinG, (L.distG c).toReal *
            (((2 : ℝ) ^ n)⁻¹ + ((q_s + q_g + q_gen + 1).choose 2 : ℝ) / ((2 : ℝ) ^ n - 1)) :=
          Finset.sum_le_sum fun c _ ↦ hterm c
        _ = (∑ c : L.CoinG, (L.distG c).toReal) *
            (((2 : ℝ) ^ n)⁻¹ + ((q_s + q_g + q_gen + 1).choose 2 : ℝ) / ((2 : ℝ) ^ n - 1)) :=
          (Finset.sum_mul ..).symm
        _ = ((2 : ℝ) ^ n)⁻¹ + ((q_s + q_g + q_gen + 1).choose 2 : ℝ) / ((2 : ℝ) ^ n - 1) := by
          rw [Cslib.Probability.PMF.sum_toReal, one_mul]
    -- Combine `hpt` and `hguess_avg`.
    have havg_pt :
        1 - (q_s : ℝ) / (2 : ℝ) ^ n -
          ((2 : ℝ) ^ n - 1)⁻¹ *
            ∑ a ∈ univ.erase (0 : BitString n),
              ∑ g : BitString n → BitString n,
                (μg g).toReal *
                  ∑ c : L.CoinG, (L.distG c).toReal *
                    (if ((T c).eval (pasFun g a) g).1 ∉ (T c).fVisited (pasFun g a) g ∧
                        ((T c).eval (pasFun g a) g).2 = pasFun g a ((T c).eval (pasFun g a) g).1
                    then (1 : ℝ) else 0) ≤
        ((2 : ℝ) ^ n - 1)⁻¹ *
          ∑ a ∈ univ.erase (0 : BitString n),
            ∑ g : BitString n → BitString n,
              (μg g).toReal *
                tvDistPMF (L.evalGen (pasFun g a) g r) (inducedDist (pasFun g a)) := by
      have h1 :
          (∑ a ∈ univ.erase (0 : BitString n),
            ∑ g : BitString n → BitString n,
              (μg g).toReal * (1 - (q_s : ℝ) / (2 : ℝ) ^ n -
                ∑ c : L.CoinG, (L.distG c).toReal *
                  (if ((T c).eval (pasFun g a) g).1 ∉ (T c).fVisited (pasFun g a) g ∧
                      ((T c).eval (pasFun g a) g).2 = pasFun g a ((T c).eval (pasFun g a) g).1
                  then (1 : ℝ) else 0))) ≤
          ∑ a ∈ univ.erase (0 : BitString n),
            ∑ g : BitString n → BitString n,
              (μg g).toReal * tvDistPMF (L.evalGen (pasFun g a) g r) (inducedDist (pasFun g a)) :=
        Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun g _ ↦
          mul_le_mul_of_nonneg_left (hpt a g) ENNReal.toReal_nonneg
      have hmul := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hden_pos.le)
      have hsimp :
          ((2 : ℝ) ^ n - 1)⁻¹ *
            ∑ a ∈ univ.erase (0 : BitString n),
              ∑ g : BitString n → BitString n,
                (μg g).toReal * (1 - (q_s : ℝ) / (2 : ℝ) ^ n -
                  ∑ c : L.CoinG, (L.distG c).toReal *
                    (if ((T c).eval (pasFun g a) g).1 ∉ (T c).fVisited (pasFun g a) g ∧
                        ((T c).eval (pasFun g a) g).2 = pasFun g a ((T c).eval (pasFun g a) g).1
                    then (1 : ℝ) else 0)) =
          1 - (q_s : ℝ) / (2 : ℝ) ^ n -
            ((2 : ℝ) ^ n - 1)⁻¹ *
              ∑ a ∈ univ.erase (0 : BitString n),
                ∑ g : BitString n → BitString n,
                  (μg g).toReal *
                    ∑ c : L.CoinG, (L.distG c).toReal *
                      (if ((T c).eval (pasFun g a) g).1 ∉ (T c).fVisited (pasFun g a) g ∧
                          ((T c).eval (pasFun g a) g).2 = pasFun g a ((T c).eval (pasFun g a) g).1
                      then (1 : ℝ) else 0) := by
        have hinner_g (a : BitString n) :
            (∑ g : BitString n → BitString n,
              (μg g).toReal * (1 - (q_s : ℝ) / (2 : ℝ) ^ n -
                ∑ c : L.CoinG, (L.distG c).toReal *
                  (if ((T c).eval (pasFun g a) g).1 ∉ (T c).fVisited (pasFun g a) g ∧
                      ((T c).eval (pasFun g a) g).2 = pasFun g a ((T c).eval (pasFun g a) g).1
                  then (1 : ℝ) else 0))) =
            (1 - (q_s : ℝ) / (2 : ℝ) ^ n) -
              ∑ g : BitString n → BitString n,
                (μg g).toReal *
                  ∑ c : L.CoinG, (L.distG c).toReal *
                    (if ((T c).eval (pasFun g a) g).1 ∉ (T c).fVisited (pasFun g a) g ∧
                        ((T c).eval (pasFun g a) g).2 = pasFun g a ((T c).eval (pasFun g a) g).1
                    then (1 : ℝ) else 0) := by
          simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, ← Finset.sum_mul,
            Cslib.Probability.PMF.sum_toReal, one_mul]
        simp_rw [hinner_g, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, herase_card]
        rw [mul_sub, mul_sub, ← mul_assoc, inv_mul_cancel₀ hden_pos.ne', one_mul,
          ← mul_assoc, inv_mul_cancel₀ hden_pos.ne', one_mul]
      linarith
    have hfrac : ((q_s : ℝ) + 1) / (2 : ℝ) ^ n = (q_s : ℝ) / (2 : ℝ) ^ n + ((2 : ℝ) ^ n)⁻¹ := by
      rw [add_div, one_div]
    linarith
  -- Average `hper_r` over `r ∼ L.distL`.
  have hswap_r :
      ((2 : ℝ) ^ n - 1)⁻¹ *
        ∑ a ∈ univ.erase (0 : BitString n),
          ∑ g : BitString n → BitString n,
            (μg g).toReal * L.expectedTV (pasFun g a) g =
      ∑ r : L.CoinL, (L.distL r).toReal *
        (((2 : ℝ) ^ n - 1)⁻¹ *
          ∑ a ∈ univ.erase (0 : BitString n),
            ∑ g : BitString n → BitString n,
              (μg g).toReal *
                tvDistPMF (L.evalGen (pasFun g a) g r) (inducedDist (pasFun g a))) := by
    unfold ClassicalOracleGenLearner.expectedTV
    have hinner (a : BitString n) :
        (∑ g : BitString n → BitString n,
          (μg g).toReal * ∑ r : L.CoinL, (L.distL r).toReal *
            tvDistPMF (L.evalGen (pasFun g a) g r) (inducedDist (pasFun g a))) =
        ∑ r : L.CoinL, (L.distL r).toReal *
          ∑ g : BitString n → BitString n, (μg g).toReal *
            tvDistPMF (L.evalGen (pasFun g a) g r) (inducedDist (pasFun g a)) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun g _ ↦ by ring
    simp_rw [hinner]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← Finset.mul_sum]
    ring
  rw [hswap_r]
  calc 1 - ((q_s : ℝ) + 1) / (2 : ℝ) ^ n -
        (((q_s + q_g + q_gen + 1).choose 2 : ℝ)) / ((2 : ℝ) ^ n - 1)
      = (∑ r : L.CoinL, (L.distL r).toReal) *
          (1 - ((q_s : ℝ) + 1) / (2 : ℝ) ^ n -
            (((q_s + q_g + q_gen + 1).choose 2 : ℝ)) / ((2 : ℝ) ^ n - 1)) := by
        rw [Cslib.Probability.PMF.sum_toReal, one_mul]
    _ = ∑ r : L.CoinL, (L.distL r).toReal *
          (1 - ((q_s : ℝ) + 1) / (2 : ℝ) ^ n -
            (((q_s + q_g + q_gen + 1).choose 2 : ℝ)) / ((2 : ℝ) ^ n - 1)) := Finset.sum_mul ..
    _ ≤ _ := Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left (hper_r r) ENNReal.toReal_nonneg

/-- **Conditioning on `goodPASBase n`** (`main.tex:478`): for any `n ≥ 2` and any
`(q_s, q_g, q_gen)`-query `ClassicalOracleGenLearner` `L`, there exist a good base function
`g ∈ goodPASBase n` and a nonzero period `a ∈ {0, 1}^n \ {0}` on which `L` incurs expected TV
distance at least
`1 - (q_s + 1) / 2^n - (q_s + q_g + q_gen + 1).choose 2 / (2^n - 1) - 2^(-2 n)`. -/
theorem classical_sample_exists_good_failure {n q_s q_g q_gen : ℕ} (hn : 2 ≤ n)
    (L : ClassicalOracleGenLearner n q_s q_g q_gen) :
    ∃ (g : BitString n → BitString n) (a : BitString n),
      g ∈ goodPASBase n ∧ a ≠ 0 ∧
      1 - ((q_s : ℝ) + 1) / (2 : ℝ) ^ n -
        (((q_s + q_g + q_gen + 1).choose 2 : ℝ)) / ((2 : ℝ) ^ n - 1) -
        ((2 : ℝ) ^ (2 * n))⁻¹ ≤
        L.expectedTV (pasFun g a) g := by
  classical
  have hn1 : 1 ≤ n := by omega
  have h2n_gt1 : (1 : ℝ) < (2 : ℝ) ^ n := by
    have : 2 ≤ 2 ^ n := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hn1
    have : (2 : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast this
    linarith
  have hden_pos : (0 : ℝ) < (2 : ℝ) ^ n - 1 := by linarith
  have herase_card : ((univ.erase (0 : BitString n)).card : ℝ) = (2 : ℝ) ^ n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Cslib.BitString.card,
      Nat.cast_sub Nat.one_le_two_pow]
    push_cast; rfl
  have herase_ne : (univ.erase (0 : BitString n)).Nonempty := by
    have hpos : 0 < (univ.erase (0 : BitString n)).card := by
      have : (0 : ℝ) < ((univ.erase (0 : BitString n)).card : ℝ) := by linarith
      exact_mod_cast this
    exact Finset.card_pos.mp hpos
  set μg := PMF.uniformOfFintype (BitString n → BitString n)
  let E (g : BitString n → BitString n) : ℝ :=
    ((2 : ℝ) ^ n - 1)⁻¹ * ∑ a ∈ univ.erase (0 : BitString n), L.expectedTV (pasFun g a) g
  have hE_nonneg (g : BitString n → BitString n) : 0 ≤ E g :=
    mul_nonneg (inv_nonneg.mpr hden_pos.le)
      (Finset.sum_nonneg fun a _ ↦ L.expectedTV_nonneg (pasFun g a) g)
  have hE_le_one (g : BitString n → BitString n) : E g ≤ 1 := by
    calc E g ≤ ((2 : ℝ) ^ n - 1)⁻¹ * ∑ _a ∈ univ.erase (0 : BitString n), (1 : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ ↦ L.expectedTV_le_one _ _)
            (inv_nonneg.mpr hden_pos.le)
      _ = 1 := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one, herase_card, inv_mul_cancel₀ hden_pos.ne']
  set B : ℝ :=
    1 - ((q_s : ℝ) + 1) / (2 : ℝ) ^ n -
      (((q_s + q_g + q_gen + 1).choose 2 : ℝ)) / ((2 : ℝ) ^ n - 1)
  have havg : B ≤ ∑ g : BitString n → BitString n, (μg g).toReal * E g := by
    have h := classical_sample_expected_tvDist_ge hn1 L
    have hswap :
        ((2 : ℝ) ^ n - 1)⁻¹ *
          ∑ a ∈ univ.erase (0 : BitString n),
            ∑ g : BitString n → BitString n, (μg g).toReal * L.expectedTV (pasFun g a) g =
        ∑ g : BitString n → BitString n, (μg g).toReal * E g := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      dsimp only [E]
      rw [← Finset.mul_sum]
      ring
    linarith
  -- Find `g ∈ goodPASBase n` with `B - 2^(-2n) ≤ E g`.
  have hex_g : ∃ g : BitString n → BitString n,
      g ∈ goodPASBase n ∧ B - ((2 : ℝ) ^ (2 * n))⁻¹ ≤ E g := by
    by_cases hneg : B - ((2 : ℝ) ^ (2 * n))⁻¹ ≤ 0
    · obtain ⟨g, hg⟩ := exists_goodPASBase hn
      exact ⟨g, hg, le_trans hneg (hE_nonneg g)⟩
    · push Not at hneg
      by_contra hall
      push Not at hall
      set G : Finset (BitString n → BitString n) := univ.filter (· ∈ goodPASBase n)
      have hG_mass_ge : 1 - ((2 : ℝ) ^ (2 * n))⁻¹ ≤ ∑ g ∈ G, (μg g).toReal := by
        have h := prob_goodPASBase_ge hn
        rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal] at h
        have heq : (∑ g : BitString n → BitString n,
            if g ∈ goodPASBase n then (μg g).toReal else 0) = ∑ g ∈ G, (μg g).toReal := by
          rw [Finset.sum_filter]
        linarith
      have hG_mass_le : ∑ g ∈ G, (μg g).toReal ≤ 1 := by
        have hsplit := Finset.sum_filter_add_sum_filter_not
          (s := (univ : Finset (BitString n → BitString n))) (· ∈ goodPASBase n)
          (fun g ↦ (μg g).toReal)
        rw [Cslib.Probability.PMF.sum_toReal] at hsplit
        have hnn : 0 ≤ ∑ g ∈ univ.filter (· ∉ goodPASBase n), (μg g).toReal :=
          Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
        change ∑ g ∈ G, (μg g).toReal ≤ 1
        linarith
      have hnotG_mass :
          ∑ g ∈ univ.filter (· ∉ goodPASBase n), (μg g).toReal ≤ ((2 : ℝ) ^ (2 * n))⁻¹ := by
        have hsplit := Finset.sum_filter_add_sum_filter_not
          (s := (univ : Finset (BitString n → BitString n))) (· ∈ goodPASBase n)
          (fun g ↦ (μg g).toReal)
        rw [Cslib.Probability.PMF.sum_toReal] at hsplit
        change ∑ g ∈ univ.filter (· ∉ goodPASBase n), (μg g).toReal ≤ _
        linarith
      have hpartG :
          ∑ g ∈ G, (μg g).toReal * E g <
            (∑ g ∈ G, (μg g).toReal) * (B - ((2 : ℝ) ^ (2 * n))⁻¹) := by
        rw [Finset.sum_mul]
        obtain ⟨g₀, hg₀⟩ := exists_goodPASBase hn
        have hg₀G : g₀ ∈ G := Finset.mem_filter.mpr ⟨Finset.mem_univ g₀, hg₀⟩
        have hpos_μg : 0 < (μg g₀).toReal := by
          simp only [μg, PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
          positivity
        refine Finset.sum_lt_sum (fun g hg ↦ ?_) ⟨g₀, hg₀G, ?_⟩
        · exact mul_le_mul_of_nonneg_left (hall g (Finset.mem_filter.mp hg).2).le
            ENNReal.toReal_nonneg
        · exact mul_lt_mul_of_pos_left (hall g₀ hg₀) hpos_μg
      have hpartNotG :
          ∑ g ∈ univ.filter (· ∉ goodPASBase n), (μg g).toReal * E g ≤
            ((2 : ℝ) ^ (2 * n))⁻¹ := by
        calc _ ≤ ∑ g ∈ univ.filter (· ∉ goodPASBase n), (μg g).toReal * 1 :=
              Finset.sum_le_sum fun g _ ↦
                mul_le_mul_of_nonneg_left (hE_le_one g) ENNReal.toReal_nonneg
          _ = ∑ g ∈ univ.filter (· ∉ goodPASBase n), (μg g).toReal := by simp
          _ ≤ ((2 : ℝ) ^ (2 * n))⁻¹ := hnotG_mass
      have hsplit_E := Finset.sum_filter_add_sum_filter_not
        (s := (univ : Finset (BitString n → BitString n))) (· ∈ goodPASBase n)
        (fun g ↦ (μg g).toReal * E g)
      have hmul_le : (∑ g ∈ G, (μg g).toReal) * (B - ((2 : ℝ) ^ (2 * n))⁻¹) ≤
          B - ((2 : ℝ) ^ (2 * n))⁻¹ :=
        mul_le_of_le_one_left hneg.le hG_mass_le
      linarith
  obtain ⟨g, hg, hEg⟩ := hex_g
  -- Find `a ∈ univ.erase 0` with `E g ≤ L.expectedTV (pasFun g a) g`.
  have hex_a : ∃ a ∈ univ.erase (0 : BitString n), E g ≤ L.expectedTV (pasFun g a) g := by
    by_contra hall
    push Not at hall
    have hlt : ∑ a ∈ univ.erase (0 : BitString n), L.expectedTV (pasFun g a) g <
        ∑ _a ∈ univ.erase (0 : BitString n), E g :=
      Finset.sum_lt_sum_of_nonempty herase_ne hall
    rw [Finset.sum_const, nsmul_eq_mul, herase_card] at hlt
    have hEg_eq : ∑ a ∈ univ.erase (0 : BitString n), L.expectedTV (pasFun g a) g =
        ((2 : ℝ) ^ n - 1) * E g := by
      dsimp only [E]
      rw [← mul_assoc, mul_inv_cancel₀ hden_pos.ne', one_mul]
    linarith
  obtain ⟨a, ha_mem, ha_ge⟩ := hex_a
  exact ⟨g, a, hg, (Finset.mem_erase.mp ha_mem).1, le_trans hEg ha_ge⟩

/-! ### Polynomial-Query Classical Learners and Theorem 4.2 -/

/-- A family of classical-example PAC-GEN learners indexed by input length `n` whose total query
complexity `q_s(n) + q_g(n) + q_gen(n)` is polynomially bounded in `n`. -/
structure PolyQueryClassicalGenLearner where
  /-- Number of `f`-queries (or `SAMPLE(D_f)` draws) at security parameter `n`. -/
  q_s : ℕ → ℕ
  /-- Number of `g`-queries during learning at security parameter `n`. -/
  q_g : ℕ → ℕ
  /-- Number of `g`-queries per generator invocation at security parameter `n`. -/
  q_gen : ℕ → ℕ
  /-- The learner at each input length `n`. -/
  learner : ∀ n : ℕ, ClassicalOracleGenLearner n (q_s n) (q_g n) (q_gen n)
  /-- Polynomial upper bound on total queries. -/
  polyBound : ∃ C d : ℕ, ∀ n : ℕ, q_s n + q_g n + q_gen n ≤ C * (n + 1) ^ d

/-- The quantitative error term subtracted from `1` in `classical_sample_exists_good_failure`. -/
noncomputable def classicalErrorBound (L : PolyQueryClassicalGenLearner) (n : ℕ) : ℝ :=
  ((L.q_s n : ℝ) + 1) / (2 : ℝ) ^ n +
    (((L.q_s n + L.q_g n + L.q_gen n + 1).choose 2 : ℝ)) / ((2 : ℝ) ^ n - 1) +
    ((2 : ℝ) ^ (2 * n))⁻¹

/-- For any polynomial-query classical-example learner, `classicalErrorBound L n → 0` as
`n → ∞`. -/
theorem classicalErrorBound_tendsto_zero (L : PolyQueryClassicalGenLearner) :
    Filter.Tendsto (classicalErrorBound L) Filter.atTop (nhds 0) := by
  obtain ⟨C, d, hpoly⟩ := L.polyBound
  set M : ℝ := (C : ℝ) * (2 : ℝ) ^ d + 1
  have hM_pos : 0 < M := by positivity
  -- Upper-bound `classicalErrorBound L n` by `A * n^(2d) / 2^n + (4⁻¹)^n` for `n ≥ 1`.
  have hdom : Filter.Tendsto
      (fun n : ℕ ↦ (M + 2 * M ^ 2) * ((n : ℝ) ^ (2 * d) / (2 : ℝ) ^ n) + ((4 : ℝ)⁻¹) ^ n)
      Filter.atTop (nhds 0) := by
    have h1 :=
      (tendsto_pow_const_div_const_pow_of_one_lt (2 * d)
        (by norm_num : (1 : ℝ) < 2)).const_mul (M + 2 * M ^ 2)
    have h2 : Filter.Tendsto (fun n : ℕ ↦ ((4 : ℝ)⁻¹) ^ n) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa using h1.add h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    unfold classicalErrorBound
    have h2n : (1 : ℝ) < (2 : ℝ) ^ n := by
      have : 2 ≤ 2 ^ n := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hn
      have : (2 : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast this
      linarith
    have hden : (0 : ℝ) < (2 : ℝ) ^ n - 1 := by linarith
    positivity
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    unfold classicalErrorBound
    have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hnp1 : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by linarith
    have hq_le : ((L.q_s n + L.q_g n + L.q_gen n + 1 : ℕ) : ℝ) ≤ M * (n : ℝ) ^ d := by
      have h1 : ((L.q_s n + L.q_g n + L.q_gen n : ℕ) : ℝ) ≤ (C : ℝ) * ((n : ℝ) + 1) ^ d := by
        exact_mod_cast hpoly n
      have h2 : ((n : ℝ) + 1) ^ d ≤ (2 * (n : ℝ)) ^ d :=
        pow_le_pow_left₀ (by positivity) hnp1 d
      have h3 : (1 : ℝ) ≤ (n : ℝ) ^ d := one_le_pow₀ hnR
      push_cast at h1 ⊢
      rw [mul_pow] at h2
      dsimp only [M]
      nlinarith
    have hnd_le : (n : ℝ) ^ d ≤ (n : ℝ) ^ (2 * d) :=
      pow_le_pow_right₀ hnR (by omega)
    have hterm1 : ((L.q_s n : ℝ) + 1) / (2 : ℝ) ^ n ≤
        M * ((n : ℝ) ^ (2 * d) / (2 : ℝ) ^ n) := by
      have hqs : ((L.q_s n : ℝ) + 1) ≤ M * (n : ℝ) ^ (2 * d) := by
        have hle : ((L.q_s n : ℝ) + 1) ≤ ((L.q_s n + L.q_g n + L.q_gen n + 1 : ℕ) : ℝ) := by
          push_cast; linarith
        exact le_trans hle (le_trans hq_le (mul_le_mul_of_nonneg_left hnd_le hM_pos.le))
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right hqs (by positivity)
    have hterm2 : (((L.q_s n + L.q_g n + L.q_gen n + 1).choose 2 : ℝ)) / ((2 : ℝ) ^ n - 1) ≤
        2 * M ^ 2 * ((n : ℝ) ^ (2 * d) / (2 : ℝ) ^ n) := by
      have hch : (((L.q_s n + L.q_g n + L.q_gen n + 1).choose 2 : ℝ)) ≤
          (((L.q_s n + L.q_g n + L.q_gen n + 1 : ℕ) : ℝ)) ^ 2 := by
        exact_mod_cast Nat.choose_le_pow (L.q_s n + L.q_g n + L.q_gen n + 1) 2
      have hsq : (((L.q_s n + L.q_g n + L.q_gen n + 1 : ℕ) : ℝ)) ^ 2 ≤
          M ^ 2 * (n : ℝ) ^ (2 * d) := by
        calc _ ≤ (M * (n : ℝ) ^ d) ^ 2 := pow_le_pow_left₀ (by positivity) hq_le 2
          _ = M ^ 2 * (n : ℝ) ^ (2 * d) := by rw [mul_pow, ← pow_mul, mul_comm d 2]
      have h2n_ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ n := by
        have : 2 ≤ 2 ^ n := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hn
        exact_mod_cast this
      have hden_ge : (2 : ℝ) ^ n / 2 ≤ (2 : ℝ) ^ n - 1 := by linarith
      have hden_pos : (0 : ℝ) < (2 : ℝ) ^ n / 2 := by positivity
      calc (((L.q_s n + L.q_g n + L.q_gen n + 1).choose 2 : ℝ)) / ((2 : ℝ) ^ n - 1)
          ≤ (M ^ 2 * (n : ℝ) ^ (2 * d)) / ((2 : ℝ) ^ n - 1) :=
            div_le_div_of_nonneg_right (le_trans hch hsq) (by linarith)
        _ ≤ (M ^ 2 * (n : ℝ) ^ (2 * d)) / ((2 : ℝ) ^ n / 2) :=
            div_le_div_of_nonneg_left (by positivity) hden_pos hden_ge
        _ = 2 * M ^ 2 * ((n : ℝ) ^ (2 * d) / (2 : ℝ) ^ n) := by ring
    have hterm3 : ((2 : ℝ) ^ (2 * n))⁻¹ = ((4 : ℝ)⁻¹) ^ n := by
      rw [inv_pow, pow_mul]; norm_num
    rw [hterm3]
    linarith

/-- **Theorem 4.2 (Finite-`n` Single-Learner Separation)**: for any polynomial-query
classical-example learner `L` and any `ε < 1, δ < 1`, for all sufficiently large `n ≥ 10`,
there exists a good base function `g ∈ goodPASBase n` such that:
1. (`QSAMPLE` upper bound) `3 * (n + s)` quantum examples + certified polynomial-time
   `simonSolveBool` + `2`-query `pasGeneratorWord g` exactly PAC-generate every `D ∈ 𝒞_g`
   (TV distance `0 ≤ ε'`) with probability `≥ 1 - 2⁻ˢ`;
2. (`SAMPLE` lower bound) `L` fails to `(ε, δ)`-PAC-generate `𝒞_g` (there exists `a ≠ 0` with
   success probability `< 1 - δ`). -/
theorem qsample_gennable_sample_not_learnable_single (L : PolyQueryClassicalGenLearner)
    {ε δ : ℝ} (hε : ε < 1) (hδ : δ < 1) :
    ∃ N : ℕ, 10 ≤ N ∧ ∀ n ≥ N,
      ∃ g : BitString n → BitString n, g ∈ goodPASBase n ∧
        (∀ (s : ℕ) {ε' : ℝ}, 0 ≤ ε' → ∀ a : BitString n, a ≠ 0 →
          1 - (2⁻¹ : ℝ) ^ s ≤
            ((simonMultiSampleDist (pasFun g a) (3 * (n + s))).toOuterMeasure
              {zs | tvDistPMF (inducedDist (pasFun g a))
                (pasGeneratorWord g (simonSolveBool n
                  (List.ofFn fun i ↦ List.ofFn (zs i)))) ≤ ε'}).toReal) ∧
        (∃ a : BitString n, a ≠ 0 ∧
          (L.learner n).pacGenSuccessProb (pasFun g a) g ε < 1 - δ) := by
  have hmargin_pos : 0 < (1 - ε) * (1 - δ) := mul_pos (by linarith) (by linarith)
  have hev := (classicalErrorBound_tendsto_zero L).eventually (Iio_mem_nhds hmargin_pos)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev
  refine ⟨max N₀ 10, le_max_right _ _, fun n hn ↦ ?_⟩
  have hn10 : 10 ≤ n := le_trans (le_max_right _ _) hn
  have hn2 : 2 ≤ n := by omega
  obtain ⟨g, a, hg, ha, htv⟩ := classical_sample_exists_good_failure hn2 (L.learner n)
  refine ⟨g, hg, fun s _ hε' a' ha' ↦ qsample_pac_gen_upper_bound hn10 hg s hε' ha', a, ha, ?_⟩
  by_contra hge
  push Not at hge
  have hup := (L.learner n).expectedTV_le_of_pacGenSuccessProb (pasFun g a) g hε.le hge
  have herr : classicalErrorBound L n < (1 - ε) * (1 - δ) :=
    hN₀ n (le_trans (le_max_left _ _) hn)
  unfold classicalErrorBound at herr
  linarith

/-- **Theorem 4.2** (`thm:qsample_gennable_sample_not_learnable`, `main.tex:466-487`,
single fixed oracle separation against any countable family of polynomial-query learners):
for any countable family `ℱ : ℕ → PolyQueryClassicalGenLearner` (representing all uniform
quantum or classical algorithms with classical `SAMPLE` and classical `𝒲`-oracle access), there
exists a **single** oracle family `g : ∀ n, {0, 1}^n → {0, 1}^n` such that:
1. Every `g n` (`n ≥ 2`) satisfies the pseudoperiod concentration bound `g n ∈ goodPASBase n`;
2. **Efficient `QSAMPLE` PAC-GEN learnability**: `simonSolveBool` is certified polynomial-time
   (`ComputableInPolyTime`), and for every `n ≥ 10`, `s : ℕ`, `ε' ≥ 0`, and every nonzero period
   `a`, `3 * (n + s)` `QSAMPLE(D_{f_a})` copies yield an exact (`TV = 0 ≤ ε'`) `2`-query classical
   generator with failure probability at most `2⁻ˢ`;
3. **Impossibility with classical `SAMPLE`**: for every learner `ℱ k` in the family and every
   `ε < 1, δ < 1`, there exist infinitely many input lengths `n` and nonzero periods `a` on which
   `ℱ k` fails to `(ε, δ)`-PAC-generate `D_{f_a}` (in particular, `ℱ k` does not `(ε, δ)`-PAC-
   generate `𝒞_{g n}` for all `n`). -/
theorem qsample_gennable_sample_not_learnable (ℱ : ℕ → PolyQueryClassicalGenLearner) :
    ∃ g : ∀ n : ℕ, BitString n → BitString n,
      (∀ n : ℕ, 2 ≤ n → g n ∈ goodPASBase n) ∧
      (ComputableInPolyTime (fun p : ℕ × List (List Bool) ↦ simonSolveBool p.1 p.2)
          (encPair encUnary (encList encBits)) encBits ∧
        ∀ n : ℕ, 10 ≤ n → ∀ (s : ℕ) {ε' : ℝ}, 0 ≤ ε' → ∀ a : BitString n, a ≠ 0 →
          1 - (2⁻¹ : ℝ) ^ s ≤
            ((simonMultiSampleDist (pasFun (g n) a) (3 * (n + s))).toOuterMeasure
              {zs | tvDistPMF (inducedDist (pasFun (g n) a))
                (pasGeneratorWord (g n) (simonSolveBool n
                  (List.ofFn fun i ↦ List.ofFn (zs i)))) ≤ ε'}).toReal) ∧
      (∀ (k : ℕ) {ε δ : ℝ}, ε < 1 → δ < 1 →
        ∀ N : ℕ, ∃ n ≥ N, ∃ a : BitString n, a ≠ 0 ∧
          ((ℱ k).learner n).pacGenSuccessProb (pasFun (g n) a) (g n) ε < 1 - δ) := by
  classical
  -- At each `n ≥ 2`, choose `g n ∈ goodPASBase n` defeating learner `k = (Nat.unpair n).1`.
  have hchoice : ∀ n : ℕ, 2 ≤ n →
      ∃ (g : BitString n → BitString n) (a : BitString n),
        g ∈ goodPASBase n ∧ a ≠ 0 ∧
        1 - classicalErrorBound (ℱ (Nat.unpair n).1) n ≤
          ((ℱ (Nat.unpair n).1).learner n).expectedTV (pasFun g a) g := by
    intro n hn
    obtain ⟨g, a, hg, ha, htv⟩ :=
      classical_sample_exists_good_failure hn ((ℱ (Nat.unpair n).1).learner n)
    refine ⟨g, a, hg, ha, ?_⟩
    unfold classicalErrorBound
    linarith
  let gSeq : ∀ n : ℕ, BitString n → BitString n := fun n ↦
    if hn : 2 ≤ n then Classical.choose (hchoice n hn) else fun _ ↦ 0
  have hgSeq_good : ∀ n : ℕ, 2 ≤ n → gSeq n ∈ goodPASBase n := by
    intro n hn
    dsimp only [gSeq]
    rw [dite_eq_left hn]
    exact (Classical.choose_spec (hchoice n hn)).choose_spec.1
  refine ⟨gSeq, hgSeq_good,
    ⟨polyTime_simonSolveBool, fun n hn10 s _ hε' a ha ↦
      qsample_pac_gen_upper_bound hn10 (hgSeq_good n (by omega)) s hε' ha⟩,
    fun k ε δ hε hδ N ↦ ?_⟩
  have hmargin_pos : 0 < (1 - ε) * (1 - δ) := mul_pos (by linarith) (by linarith)
  have hev := (classicalErrorBound_tendsto_zero (ℱ k)).eventually (Iio_mem_nhds hmargin_pos)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev
  let m := max (max N N₀) 2
  let n := Nat.pair k m
  have hm_le_n : m ≤ n := Nat.right_le_pair k m
  have hn_geN : N ≤ n := le_trans (le_trans (le_max_left N N₀) (le_max_left _ 2)) hm_le_n
  have hn_geN₀ : N₀ ≤ n := le_trans (le_trans (le_max_right N N₀) (le_max_left _ 2)) hm_le_n
  have hn_ge2 : 2 ≤ n := le_trans (le_max_right _ 2) hm_le_n
  have hunpair : (Nat.unpair n).1 = k := by simp [n, Nat.unpair_pair]
  have hspec := Classical.choose_spec (hchoice n hn_ge2)
  obtain ⟨a, _, ha, htv⟩ := hspec
  have hg_eq : gSeq n = Classical.choose (hchoice n hn_ge2) := by
    dsimp only [gSeq]; rw [dite_eq_left hn_ge2]
  rw [← hg_eq] at htv
  rw [hunpair] at htv
  refine ⟨n, hn_geN, a, ha, ?_⟩
  by_contra hge
  push Not at hge
  have hup := ((ℱ k).learner n).expectedTV_le_of_pacGenSuccessProb (pasFun (gSeq n) a) (gSeq n)
    hε.le hge
  have herr := hN₀ n hn_geN₀
  linarith

/-! ### Non-Vacuity Witness -/

/-- Non-vacuity witness for Section 4.2: constructs a genuine `1`-sample
`ClassicalOracleGenLearner` (via `ofSampleOracle`), a genuine `PolyQueryClassicalGenLearner`
family, and a good base function `g ∈ goodPASBase 10` on which `QSAMPLE` succeeds with
`ε(f_a, a) ≤ 1 / 2` for every nonzero `a`. -/
theorem pas_separation_nonvacuous_witness :
    Nonempty (ClassicalOracleGenLearner 2 1 0 0) ∧
    Nonempty PolyQueryClassicalGenLearner ∧
    ∃ g : BitString 10 → BitString 10, g ∈ goodPASBase 10 ∧
      ∀ a : BitString 10, a ≠ 0 → pseudoperiodFactor (pasFun g a) a ≤ 1 / 2 := by
  let trivGen (n : ℕ) : GenTree n 0 :=
    ⟨.done (0, 0), DualQueryTree.fQueries_done _, le_of_eq (DualQueryTree.gQueries_done _)⟩
  let oneSampleLearner (n : ℕ) : ClassicalOracleGenLearner n 1 0 0 :=
    ClassicalOracleGenLearner.ofSampleOracle (PMF.pure ()) (PMF.pure ())
      (fun _ _ ↦ .done fun _ ↦ trivGen n) (fun _ _ ↦ DualQueryTree.fQueries_done _)
      (fun _ _ ↦ le_of_eq (DualQueryTree.gQueries_done _))
  let polyL : PolyQueryClassicalGenLearner :=
    { q_s := fun _ ↦ 1
      q_g := fun _ ↦ 0
      q_gen := fun _ ↦ 0
      learner := oneSampleLearner
      polyBound := ⟨1, 0, fun _ ↦ by simp⟩ }
  obtain ⟨g, hg⟩ := exists_goodPASBase (show 2 ≤ 10 by norm_num)
  exact ⟨⟨oneSampleLearner 2⟩, ⟨polyL⟩, g, hg,
    fun a ha ↦ pseudoperiodFactor_le_half_of_goodPASBase (le_rfl) hg ha⟩

end Papers.arxiv_2608_11648
