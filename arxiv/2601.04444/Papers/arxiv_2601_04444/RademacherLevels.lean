module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sabee Grewal, Meghal Gupta, William He,
   Aniruddha Sen, Mihir Singhal, "Nearly Time-Optimal Pure State Tomography with Pauli
   Measurements", arXiv:2601.04444, https://arxiv.org/abs/2601.04444. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.Product
public import Papers.arxiv_2601_04444.PauliStates
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Union
import Papers.arxiv_2601_04444.Concentration
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rademacher Norm Estimation: Level Classification and Single-Trial Analysis

Formalizes the first half of Section 5.1 of `arXiv:2601.04444`:
- `NonadaptiveRademacherScheme` and `rmsNorm`: general nonadaptive Rademacher query schemes on
  `v ∈ [-1, 1]^N`.
- The coupled level assignment `L(x)` (`levelL`), `Level-Check` (`levelCheck`), and exact
  distributional coupling (`prob_levelCheck_eq_levelProb`).
- Lemma `lem:level-concentration` (`level_concentration`), Lemma `lem:U-concentration`
  (`estVSquared_concentration`), Lemma `lem:truncation` (`truncation_agreement`), and the
  conditional expectation lemma (L1204, `expect_rHatTrial_approx`).
- Explicit counterexample `oneSided_truncation_can_be_negative` showing that lower clamping at `0`
  is required to make `r̂_{j,t} ≥ 0` in Lemma `lem:concentration-qhat_j`.
-/

public section

namespace Papers.arxiv_2601_04444

open Cslib.Probability.PMF
open scoped BigOperators ENNReal

/-- Root-mean-square norm `√(E_{k ← [N]}[v_k²])` of a vector `v : Fin N → ℝ`. -/
noncomputable def rmsNorm {N : ℕ} (v : Fin N → ℝ) : ℝ :=
  Real.sqrt ((1 / (N : ℝ)) * ∑ k : Fin N, v k ^ 2)

theorem rmsNorm_nonneg {N : ℕ} (v : Fin N → ℝ) : 0 ≤ rmsNorm v :=
  Real.sqrt_nonneg _

theorem rmsNorm_sq {N : ℕ} (v : Fin N → ℝ) :
    rmsNorm v ^ 2 = (1 / (N : ℝ)) * ∑ k : Fin N, v k ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- A general (possibly randomized) nonadaptive Rademacher query scheme on `N` coordinates making
`M` queries before observing any outcomes. -/
structure NonadaptiveRademacherScheme (N M : ℕ) where
  /-- Finite internal randomness space of the scheme. -/
  Seed : Type
  /-- Finiteness of the internal randomness space. -/
  [fintypeSeed : Fintype Seed]
  /-- Nonadaptive distribution over `(seed, query vector)` independent of the unknown vector `v`. -/
  queryDist : PMF (Seed × (Fin M → Fin N))
  /-- Classical post-processing map producing the real estimate `q̂`. -/
  estimate : Seed → (Fin M → Fin N) → (Fin M → Bool) → ℝ

instance instFintypeNonadaptiveRademacherSchemeSeed {N M : ℕ}
    (S : NonadaptiveRademacherScheme N M) : Fintype S.Seed :=
  S.fintypeSeed

/-- Joint distribution over `(seed, queries, outcomes)` when running a nonadaptive Rademacher
scheme on an unknown vector `v : Fin N → ℝ`. -/
@[expose] noncomputable def NonadaptiveRademacherScheme.outcomeDist {N M : ℕ}
    (S : NonadaptiveRademacherScheme N M) (v : Fin N → ℝ) :
    PMF ((S.Seed × (Fin M → Fin N)) × (Fin M → Bool)) :=
  S.queryDist.bind fun sq ↦
    (Cslib.Probability.PMF.pi (fun i : Fin M ↦ rademacherPMF (v (sq.2 i)))).map (sq, ·)

theorem NonadaptiveRademacherScheme.outcomeDist_eq_bind {N M : ℕ}
    (S : NonadaptiveRademacherScheme N M) (v : Fin N → ℝ) :
    S.outcomeDist v = S.queryDist.bind fun sq ↦
      (Cslib.Probability.PMF.pi (fun i : Fin M ↦ rademacherPMF (v (sq.2 i)))).map (sq, ·) := by
  rfl

/-- Failure probability `Pr[|q̂ - √(E_k[v_k²])| > α]` of a nonadaptive Rademacher scheme on `v`. -/
@[expose] noncomputable def NonadaptiveRademacherScheme.failureProb {N M : ℕ}
    (S : NonadaptiveRademacherScheme N M) (v : Fin N → ℝ) (α : ℝ) : ℝ :=
  ((S.outcomeDist v).toOuterMeasure
    {p | α < |S.estimate p.1.1 p.1.2 p.2 - rmsNorm v|}).toReal

theorem NonadaptiveRademacherScheme.failureProb_eq_toReal {N M : ℕ}
    (S : NonadaptiveRademacherScheme N M) (v : Fin N → ℝ) (α : ℝ) :
    S.failureProb v α = ((S.outcomeDist v).toOuterMeasure
      {p | α < |S.estimate p.1.1 p.1.2 p.2 - rmsNorm v|}).toReal := by
  rfl

/-- Specification that a nonadaptive Rademacher scheme approximates `√(E_k[v_k²])` within additive
error `α` with success probability at least `p_succ` for all `v ∈ [-1, 1]^N`. -/
@[expose] def NonadaptiveRademacherScheme.ApproximatesNorm {N M : ℕ}
    (S : NonadaptiveRademacherScheme N M) (α p_succ : ℝ) : Prop :=
  ∀ v : Fin N → ℝ, (∀ k : Fin N, v k ∈ Set.Icc (-1 : ℝ) 1) →
    S.failureProb v α ≤ 1 - p_succ

/-- Binary union bound on `PMF.toOuterMeasure` in `ℝ`. -/
theorem toOuterMeasure_union_toReal_le {α : Type*} (p : PMF α) (s t : Set α) :
    (p.toOuterMeasure (s ∪ t)).toReal ≤
      (p.toOuterMeasure s).toReal + (p.toOuterMeasure t).toReal := by
  have hbi := toOuterMeasure_toReal_biUnion_finset_le p (Finset.univ : Finset Bool)
    (fun b ↦ if b then t else s)
  have hunion : (⋃ b ∈ (Finset.univ : Finset Bool), if b then t else s) = s ∪ t := by
    ext x
    simp [or_comm]
  have hsum : ∑ b : Bool, (p.toOuterMeasure (if b then t else s)).toReal =
      (p.toOuterMeasure s).toReal + (p.toOuterMeasure t).toReal := by
    rw [Fintype.sum_bool]
    simp [add_comm]
  rw [hunion, hsum] at hbi
  exact hbi

section LevelProcess

/-- Empirical mean of `m` Rademacher outcomes `Bool` (`false ↦ +1`, `true ↦ -1`). -/
noncomputable def empMean {m : ℕ} (xs : Fin m → Bool) : ℝ :=
  (1 / (m : ℝ)) * ∑ i : Fin m, signReal (xs i)

theorem abs_empMean_le_one {m : ℕ} (hm : 1 ≤ m) (xs : Fin m → Bool) :
    |empMean xs| ≤ 1 := by
  unfold empMean
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  rw [abs_mul, abs_of_nonneg (by positivity)]
  calc (1 / (m : ℝ)) * |∑ i : Fin m, signReal (xs i)|
      ≤ (1 / (m : ℝ)) * ∑ i : Fin m, |signReal (xs i)| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ = (1 / (m : ℝ)) * (m : ℝ) := by simp [abs_signReal]
    _ = 1 := by field_simp [hm_pos.ne']

/-- Prefix empirical mean at level `b ≤ J` from a stream of `4^J * n₀` Rademacher outcomes. -/
noncomputable def prefixMean {J n₀ : ℕ} (b : ℕ) (hb : b ≤ J)
    (stream : Fin (4 ^ J * n₀) → Bool) : ℝ :=
  empMean (fun i : Fin (4 ^ b * n₀) ↦
    stream (Fin.castLE (Nat.mul_le_mul_right n₀ (Nat.pow_le_pow_right (by norm_num) hb)) i))

/-- First index `b ≤ K` satisfying a predicate `P`, or `K + 1` if none exists. -/
def firstTrue (P : ℕ → Bool) : ℕ → ℕ
  | 0 => if P 0 then 0 else 1
  | k + 1 =>
    let r := firstTrue P k
    if r ≤ k then r else if P (k + 1) then k + 1 else k + 2

private lemma firstTrue_le_succ (P : ℕ → Bool) (K : ℕ) : firstTrue P K ≤ K + 1 := by
  induction K with
  | zero => unfold firstTrue; split_ifs <;> omega
  | succ k ih => unfold firstTrue; dsimp only; split_ifs <;> omega

private lemma firstTrue_eq_succ_iff (P : ℕ → Bool) (K : ℕ) :
    firstTrue P K = K + 1 ↔ ∀ b ≤ K, P b = false := by
  induction K with
  | zero =>
    unfold firstTrue
    cases h : P 0 <;> simp [h]
  | succ k ih =>
    unfold firstTrue
    dsimp only
    by_cases hle : firstTrue P k ≤ k
    · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hle))]
      constructor
      · intro heq; omega
      · intro hall
        have hfk := ih.mpr (fun b hb ↦ hall b (by omega))
        omega
    · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hle h))]
      have hfk : firstTrue P k = k + 1 := by
        have := firstTrue_le_succ P k
        omega
      have hallk := ih.mp hfk
      cases hPk : P (k + 1) with
      | true =>
        simp only [↓reduceIte]
        constructor
        · intro heq; omega
        · intro hall
          have hf := hall (k + 1) le_rfl
          rw [hPk] at hf
          cases hf
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, true_iff]
        intro b hb
        by_cases hbk : b ≤ k
        · exact hallk b hbk
        · have : b = k + 1 := by omega
          subst this; exact hPk

private lemma firstTrue_eq_iff (P : ℕ → Bool) (K j : ℕ) (hj : j ≤ K) :
    firstTrue P K = j ↔ (P j = true ∧ ∀ b < j, P b = false) := by
  induction K generalizing j with
  | zero =>
    have hj0 : j = 0 := by omega
    subst hj0
    unfold firstTrue
    cases h : P 0 <;> simp
  | succ k ih =>
    unfold firstTrue
    dsimp only
    by_cases hle : firstTrue P k ≤ k
    · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hle))]
      by_cases hjk : j ≤ k
      · exact ih j hjk
      · have hj_eq : j = k + 1 := by omega
        subst hj_eq
        constructor
        · intro heq; omega
        · rintro ⟨_, hprev⟩
          have hspec := (ih (firstTrue P k) hle).mp rfl
          have hfalse := hprev (firstTrue P k) (by omega)
          rw [hspec.1] at hfalse
          cases hfalse
    · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hle h))]
      have hfk : firstTrue P k = k + 1 := by
        have := firstTrue_le_succ P k
        omega
      have hall_false : ∀ b ≤ k, P b = false := (firstTrue_eq_succ_iff P k).mp hfk
      by_cases hjk : j ≤ k
      · constructor
        · intro heq
          split_ifs at heq <;> omega
        · rintro ⟨htrue, _⟩
          have hf := hall_false j hjk
          rw [htrue] at hf
          cases hf
      · have hj_eq : j = k + 1 := by omega
        subst hj_eq
        cases hPk : P (k + 1) with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          constructor
          · intro heq; omega
          · rintro ⟨ht, _⟩; cases ht
        | true =>
          simp only [↓reduceIte, true_iff]
          exact ⟨trivial, fun b hb ↦ hall_false b (by omega)⟩

/-- Indicator predicate `|X̄_b| > 2^{-b}` at level `b ≤ J` for a Rademacher stream. -/
noncomputable def levelExceeds (J n₀ : ℕ) (stream : Fin (4 ^ J * n₀) → Bool) (b : ℕ) : Bool :=
  let _ := Classical.propDecidable
  if hb : b ≤ J then decide ((2 : ℝ)⁻¹ ^ b < |prefixMean b hb stream|) else false

/-- The infinite/coupled level assignment `L(x) ∈ {0, ..., J + 1}` defined in Section 5.1:
the smallest `b ≤ J` with `|X̄_b| > 2^{-b}`, or `J + 1` if no such `b` exists. -/
noncomputable def levelL (J n₀ : ℕ) (stream : Fin (4 ^ J * n₀) → Bool) : ℕ :=
  firstTrue (levelExceeds J n₀ stream) J

theorem levelL_le_succ (J n₀ : ℕ) (stream : Fin (4 ^ J * n₀) → Bool) :
    levelL J n₀ stream ≤ J + 1 :=
  firstTrue_le_succ _ J

/-- `levelCheck j stream` (Algorithm 4, `Level-Check`): runs the threshold test for
`b = 0, ..., j` on a stream of `4^j * n₀` samples and returns `true` iff `j` is the first
level where `|X̄_b| > 2^{-b}`. -/
noncomputable def levelCheck (j n₀ : ℕ) (stream : Fin (4 ^ j * n₀) → Bool) : Bool :=
  decide (levelL j n₀ stream = j)

/-- Exact pointwise coupling between `levelCheck j` on a prefix of length `4^j * n₀` and
`levelL J n₀ stream = j` on a full stream of length `4^J * n₀`. -/
theorem levelCheck_prefix_eq_true_iff {J j n₀ : ℕ} (hj : j ≤ J)
    (stream : Fin (4 ^ J * n₀) → Bool) :
    levelCheck j n₀
      (fun i : Fin (4 ^ j * n₀) ↦
        stream (Fin.castLE (Nat.mul_le_mul_right n₀ (Nat.pow_le_pow_right (by norm_num) hj)) i)) =
      true ↔ levelL J n₀ stream = j := by
  classical
  set pref : Fin (4 ^ j * n₀) → Bool := fun i ↦
    stream (Fin.castLE (Nat.mul_le_mul_right n₀ (Nat.pow_le_pow_right (by norm_num) hj)) i)
  have hagree : ∀ b ≤ j, levelExceeds j n₀ pref b = levelExceeds J n₀ stream b := by
    intro b hb
    unfold levelExceeds
    simp only [hb, hb.trans hj, ↓reduceDIte]
    rfl
  unfold levelCheck levelL
  rw [decide_eq_true_eq, firstTrue_eq_iff _ j j le_rfl, firstTrue_eq_iff _ J j hj]
  rw [hagree j le_rfl]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun b hb ↦ by rw [← hagree b hb.le]; exact h2 b hb⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun b hb ↦ by rw [hagree b hb.le]; exact h2 b hb⟩

/-- Probability `z_j(x) = Pr[L(x) = j]` over an i.i.d. stream of `4^J * n₀` Rademacher(`x`)
samples. -/
noncomputable def levelProb (J n₀ j : ℕ) (x : ℝ) : ℝ :=
  ((Cslib.Probability.PMF.pi (fun _ : Fin (4 ^ J * n₀) ↦ rademacherPMF x)).toOuterMeasure
    {stream | levelL J n₀ stream = j}).toReal

theorem levelProb_nonneg (J n₀ j : ℕ) (x : ℝ) : 0 ≤ levelProb J n₀ j x :=
  ENNReal.toReal_nonneg

theorem levelProb_le_one (J n₀ j : ℕ) (x : ℝ) : levelProb J n₀ j x ≤ 1 := by
  unfold levelProb
  exact ((ENNReal.toReal_le_toReal (toOuterMeasure_ne_top _ _) ENNReal.one_ne_top).mpr
    (toOuterMeasure_le_one _ _)).trans (by simp)

theorem sum_levelProb_eq_one (J n₀ : ℕ) (x : ℝ) :
    ∑ j ∈ Finset.range (J + 2), levelProb J n₀ j x = 1 := by
  set p := Cslib.Probability.PMF.pi (fun _ : Fin (4 ^ J * n₀) ↦ rademacherPMF x)
  have hdisj : (Finset.range (J + 2) : Set ℕ).PairwiseDisjoint
      (fun j ↦ {stream : Fin (4 ^ J * n₀) → Bool | levelL J n₀ stream = j}) := by
    intro a _ b _ hab
    rw [Function.onFun, Set.disjoint_left]
    intro s ha hb
    simp only [Set.mem_ofPred_eq] at ha hb
    exact hab (ha.symm.trans hb)
  have hunion :
      (⋃ j ∈ Finset.range (J + 2), {stream : Fin (4 ^ J * n₀) → Bool | levelL J n₀ stream = j}) =
        Set.univ := by
    ext s
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact ⟨levelL J n₀ s, Finset.mem_range.mpr (Nat.lt_succ_of_le (levelL_le_succ J n₀ s)), rfl⟩
  have hbi := toOuterMeasure_biUnion_finset p (Finset.range (J + 2)) hdisj
  rw [hunion] at hbi
  have huniv : p.toOuterMeasure Set.univ = 1 := by
    have h2 := toOuterMeasure_add_compl_ennreal p Set.univ
    simpa using h2
  rw [huniv] at hbi
  have h_re := congrArg ENNReal.toReal hbi.symm
  rw [ENNReal.toReal_sum (fun j _ ↦ toOuterMeasure_ne_top p _), ENNReal.toReal_one] at h_re
  exact h_re

/-- Marginal projection of an i.i.d. product `PMF` onto a prefix of length `k ≤ m`. -/
theorem pi_map_prefix {α : Type*} [Finite α] (q : PMF α) {k m : ℕ} (hkm : k ≤ m) :
    (Cslib.Probability.PMF.pi (fun _ : Fin m ↦ q)).map
      (fun (s : Fin m → α) (i : Fin k) ↦ s (Fin.castLE hkm i)) =
    Cslib.Probability.PMF.pi (fun _ : Fin k ↦ q) := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  ext y
  rw [PMF.map_apply, tsum_fintype, Cslib.Probability.PMF.pi_apply]
  let e : Fin m ≃ Fin k ⊕ Fin (m - k) :=
    (finCongr (Nat.add_sub_of_le hkm).symm).trans finSumFinEquiv.symm
  let equivFun : (Fin m → α) ≃ (Fin k → α) × (Fin (m - k) → α) :=
    (Equiv.arrowCongr e (Equiv.refl α)).trans (Equiv.sumArrowEquivProdArrow _ _ _)
  have h1 : ∀ s : Fin m → α, (equivFun s).1 = fun i : Fin k ↦ s (Fin.castLE hkm i) := by
    intro s
    ext i
    simp only [equivFun, e, Equiv.trans_apply, Equiv.sumArrowEquivProdArrow_apply_fst,
      Equiv.arrowCongr_apply]
    rfl
  refine (Fintype.sum_equiv equivFun _
    (fun p : (Fin k → α) × (Fin (m - k) → α) ↦
      if y = p.1 then (∏ i : Fin k, q (p.1 i)) * (∏ j : Fin (m - k), q (p.2 j)) else 0)
    (fun s ↦ ?_)).trans ?_
  · rw [h1 s]
    by_cases hy : y = fun i : Fin k ↦ s (Fin.castLE hkm i)
    · simp only [hy, ↓reduceIte, Cslib.Probability.PMF.pi_apply]
      have hprod := Fintype.prod_equiv e (fun i : Fin m ↦ q (s i))
        (fun u : Fin k ⊕ Fin (m - k) ↦ q (s (e.symm u))) (fun i ↦ by simp)
      rw [hprod, Fintype.prod_sum_type]
      rfl
    · simp [hy]
  · rw [Fintype.sum_prod_type]
    have h_inner : ∀ x : Fin k → α,
        ∑ z : Fin (m - k) → α,
          (if y = x then (∏ i : Fin k, q (x i)) * ∏ j : Fin (m - k), q (z j) else 0) =
        if y = x then ∏ i : Fin k, q (x i) else 0 := by
      intro x
      split_ifs with h
      · rw [← Finset.mul_sum]
        have hsum1 : ∑ z : Fin (m - k) → α, ∏ j : Fin (m - k), q (z j) = 1 := by
          have hpi := (Cslib.Probability.PMF.pi (fun _ : Fin (m - k) ↦ q)).tsum_coe
          rw [tsum_fintype] at hpi
          simpa [Cslib.Probability.PMF.pi_apply] using hpi
        rw [hsum1, mul_one]
      · simp
    simp_rw [h_inner]
    simp

/-- Exact distributional identity: `Pr[levelCheck j = true] = levelProb J n₀ j x`. -/
theorem prob_levelCheck_eq_levelProb {J j n₀ : ℕ} (hj : j ≤ J) (x : ℝ) :
    ((Cslib.Probability.PMF.pi (fun _ : Fin (4 ^ j * n₀) ↦ rademacherPMF x)).toOuterMeasure
      {s | levelCheck j n₀ s = true}).toReal = levelProb J n₀ j x := by
  have hkm : 4 ^ j * n₀ ≤ 4 ^ J * n₀ :=
    Nat.mul_le_mul_right n₀ (Nat.pow_le_pow_right (by norm_num) hj)
  unfold levelProb
  rw [← pi_map_prefix (rademacherPMF x) hkm, PMF.toOuterMeasure_map_apply]
  congr 1
  congr 1
  ext s
  simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  exact levelCheck_prefix_eq_true_iff hj s

/-- Concentration of a single prefix empirical mean via Lemma `lem:chernoff-11`. -/
theorem prefixMean_concentration {J n₀ b : ℕ} (hb : b ≤ J) (hn₀ : 1 ≤ n₀)
    {x ε : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) (hγ : 1 ≤ ε * Real.sqrt (4 ^ b * n₀ : ℕ)) :
    ((Cslib.Probability.PMF.pi (fun _ : Fin (4 ^ J * n₀) ↦ rademacherPMF x)).toOuterMeasure
      {s | ε < |prefixMean b hb s - x|}).toReal ≤
      2 * Real.exp (-((ε * Real.sqrt (4 ^ b * n₀ : ℕ)) ^ 2 / 8)) := by
  set m : ℕ := 4 ^ b * n₀
  have hm : 1 ≤ m := Nat.mul_le_mul (Nat.one_le_pow b 4 (by norm_num)) hn₀
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hkm : m ≤ 4 ^ J * n₀ := Nat.mul_le_mul_right n₀ (Nat.pow_le_pow_right (by norm_num) hb)
  have hmap :
      ((Cslib.Probability.PMF.pi (fun _ : Fin (4 ^ J * n₀) ↦ rademacherPMF x)).toOuterMeasure
        {s | ε < |prefixMean b hb s - x|}).toReal =
      ((Cslib.Probability.PMF.pi (fun _ : Fin m ↦ rademacherPMF x)).toOuterMeasure
        {y | ε < |empMean y - x|}).toReal := by
    rw [← pi_map_prefix (rademacherPMF x) hkm, PMF.toOuterMeasure_map_apply]
    rfl
  rw [hmap]
  have h_set_eq :
      {y : Fin m → Bool | ε < |empMean y - x|} =
      {y : Fin m → Bool | (ε * Real.sqrt m) * Real.sqrt m <
        |∑ i : Fin m, (signReal (y i) - ∑ a : Bool, (rademacherPMF x a).toReal * signReal a)|} := by
    ext y
    simp only [Set.mem_ofPred_eq, rademacherPMF_expect_signReal hx, empMean]
    have h1 : ∑ i : Fin m, (signReal (y i) - x) = (m : ℝ) * ((1 / (m : ℝ)) *
        ∑ i : Fin m, signReal (y i) - x) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      field_simp [hm_pos.ne']
    rw [h1, abs_mul, abs_of_pos hm_pos, mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg m),
      mul_comm ε (m : ℝ)]
    exact (mul_lt_mul_iff_right₀ hm_pos).symm
  rw [h_set_eq]
  exact pmf_pi_hoeffding_abs_sum_sub_mean_gt_le (fun _ : Fin m ↦ rademacherPMF x)
    (fun _ ↦ signReal) (fun _ a ↦ signReal_mem_Icc a) hγ

/-- Deterministic consequence of uniform empirical-mean concentration (Lemma
`lem:level-concentration`): if `|X̄_b - x| ≤ 0.1 * 2^{-b}` for all `b ≤ J`, then
- `L(x) = j ≤ J` implies `0.9 * 2^{-j} ≤ |x| ≤ 2.2 * 2^{-j}`;
- `L(x) = J + 1` implies `|x| ≤ 2.2 * 2^{-J}`. -/
theorem levelL_bounds_of_good {J n₀ : ℕ} {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1)
    {stream : Fin (4 ^ J * n₀) → Bool}
    (hgood : ∀ (b : ℕ) (hb : b ≤ J), |prefixMean b hb stream - x| ≤ (1 / 10 : ℝ) * (2 : ℝ)⁻¹ ^ b) :
    (∀ j ≤ J, levelL J n₀ stream = j →
      (9 / 10 : ℝ) * (2 : ℝ)⁻¹ ^ j ≤ |x| ∧ |x| ≤ (22 / 10 : ℝ) * (2 : ℝ)⁻¹ ^ j) ∧
    (levelL J n₀ stream = J + 1 → |x| ≤ (22 / 10 : ℝ) * (2 : ℝ)⁻¹ ^ J) := by
  classical
  have hex_true : ∀ (b : ℕ) (hb : b ≤ J),
      levelExceeds J n₀ stream b = true ↔ (2 : ℝ)⁻¹ ^ b < |prefixMean b hb stream| := by
    intro b hb
    unfold levelExceeds
    simp only [hb, ↓reduceDIte]
    exact decide_eq_true_iff
  have hex_false : ∀ (b : ℕ) (hb : b ≤ J),
      levelExceeds J n₀ stream b = false ↔ |prefixMean b hb stream| ≤ (2 : ℝ)⁻¹ ^ b := by
    intro b hb
    unfold levelExceeds
    simp only [hb, ↓reduceDIte]
    rw [decide_eq_false_iff_not, not_lt]
  constructor
  · intro j hj heq
    unfold levelL at heq
    rcases (firstTrue_eq_iff _ J j hj).mp heq with ⟨hj_t, hprev⟩
    have hj_gt : (2 : ℝ)⁻¹ ^ j < |prefixMean j hj stream| := (hex_true j hj).mp hj_t
    have hj_conc := hgood j hj
    have h_tri1 : |prefixMean j hj stream| - |x| ≤ |prefixMean j hj stream - x| :=
      abs_sub_abs_le_abs_sub _ _
    have h_lb : (9 / 10 : ℝ) * (2 : ℝ)⁻¹ ^ j ≤ |x| := by linarith
    have h_ub : |x| ≤ (22 / 10 : ℝ) * (2 : ℝ)⁻¹ ^ j := by
      cases j with
      | zero =>
        have habs : |x| ≤ 1 := abs_le.mpr hx
        norm_num
        linarith
      | succ k =>
        have hk_le : |prefixMean k (by omega) stream| ≤ (2 : ℝ)⁻¹ ^ k :=
          (hex_false k (by omega)).mp (hprev k (Nat.lt_succ_self k))
        have hk_conc := hgood k (by omega)
        have h_tri2 :
            |x| - |prefixMean k (by omega) stream| ≤ |prefixMean k (by omega) stream - x| := by
          rw [abs_sub_comm]
          exact abs_sub_abs_le_abs_sub _ _
        have hpow : (2 : ℝ)⁻¹ ^ k = 2 * (2 : ℝ)⁻¹ ^ (k + 1) := by
          rw [pow_succ]; ring
        linarith
    exact ⟨h_lb, h_ub⟩
  · intro heq
    unfold levelL at heq
    have hall := (firstTrue_eq_succ_iff _ J).mp heq
    have hJ_le : |prefixMean J le_rfl stream| ≤ (2 : ℝ)⁻¹ ^ J :=
      (hex_false J le_rfl).mp (hall J le_rfl)
    have hJ_conc := hgood J le_rfl
    have h_tri : |x| - |prefixMean J le_rfl stream| ≤ |prefixMean J le_rfl stream - x| := by
      rw [abs_sub_comm]
      exact abs_sub_abs_le_abs_sub _ _
    have hpow_nn : 0 ≤ (2 : ℝ)⁻¹ ^ J := by positivity
    linarith

/-- Algorithm 3/4 maximum level `J(α) = ⌊log₂(1 / α)⌋`. -/
noncomputable def radJ (α : ℝ) : ℕ := Nat.floor (Real.log (1 / α) / Real.log 2)

/-- Base sample count `n₀(α) = ⌈16000 * log(1 / α)⌉` (with `m₀ = 4 * n₀`). -/
noncomputable def radN0 (α : ℝ) : ℕ := Nat.ceil (16000 * Real.log (1 / α))

/-- Number of sampled indices `T_j(α) = ⌈1 / (α² * 4^j)⌉` at level `j`. -/
noncomputable def radT (α : ℝ) (j : ℕ) : ℕ := Nat.ceil (1 / (α ^ 2 * (4 : ℝ) ^ j))

/-- Lower bound `log(1 / α) ≥ 2` for `α ∈ (0, 1/16]`. -/
theorem log_inv_ge_two_of_le {α : ℝ} (hα0 : 0 < α) (hα16 : α ≤ 1 / 16) :
    2 ≤ Real.log (1 / α) := by
  have h16 : (16 : ℝ) ≤ 1 / α := (le_div_iff₀ hα0).mpr (by linarith)
  have hlog : Real.log 16 ≤ Real.log (1 / α) := Real.log_le_log (by norm_num) h16
  have hexp : Real.exp 2 ≤ 16 := by
    have h1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos 1]
  have h2le : (2 : ℝ) ≤ Real.log 16 := by
    rw [← Real.log_exp 2]
    exact Real.log_le_log (Real.exp_pos 2) hexp
  linarith

/-- Bounds on `radN0 α` for `α ∈ (0, 1/16]`. -/
theorem radN0_ge (α : ℝ) (hα0 : 0 < α) (hα16 : α ≤ 1 / 16) :
    16000 * Real.log (1 / α) ≤ (radN0 α : ℝ) ∧ 1 ≤ radN0 α := by
  have hlog := log_inv_ge_two_of_le hα0 hα16
  have h1 : 16000 * Real.log (1 / α) ≤ (radN0 α : ℝ) := Nat.le_ceil _
  have h2 : 1 ≤ radN0 α := by
    have : (1 : ℝ) ≤ (radN0 α : ℝ) := by linarith
    exact_mod_cast this
  exact ⟨h1, h2⟩

theorem radN0_lt_add_one {α : ℝ} (hα0 : 0 < α) (hα16 : α ≤ 1 / 16) :
    (radN0 α : ℝ) < 16000 * Real.log (1 / α) + 1 := by
  have hlog := log_inv_ge_two_of_le hα0 hα16
  unfold radN0
  exact Nat.ceil_lt_add_one (by positivity)

theorem radT_ge (α : ℝ) (j : ℕ) : 1 / (α ^ 2 * (4 : ℝ) ^ j) ≤ (radT α j : ℝ) := by
  unfold radT
  exact Nat.le_ceil _

theorem radT_lt_add_one {α : ℝ} (hα0 : 0 < α) (j : ℕ) :
    (radT α j : ℝ) < 1 / (α ^ 2 * (4 : ℝ) ^ j) + 1 := by
  unfold radT
  exact Nat.ceil_lt_add_one (by positivity)

/-- Bounds on `radJ α` for `α ∈ (0, 1/16]`. -/
theorem radJ_bounds {α : ℝ} (hα0 : 0 < α) (hα16 : α ≤ 1 / 16) :
    (2 : ℝ) ^ radJ α ≤ 1 / α ∧ 1 / α < (2 : ℝ) ^ (radJ α + 1) ∧
      ((radJ α + 1 : ℕ) : ℝ) ≤ 2 * Real.log (1 / α) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_ge := log_inv_ge_two_of_le hα0 hα16
  have hdiv_nn : 0 ≤ Real.log (1 / α) / Real.log 2 := by positivity
  have hfl_le : (radJ α : ℝ) ≤ Real.log (1 / α) / Real.log 2 := Nat.floor_le hdiv_nn
  have hfl_gt : Real.log (1 / α) / Real.log 2 < (radJ α : ℝ) + 1 := Nat.lt_floor_add_one _
  have h1 : (2 : ℝ) ^ radJ α ≤ 1 / α := by
    rw [← Real.exp_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ radJ α),
      ← Real.exp_log (by positivity : (0 : ℝ) < 1 / α)]
    apply Real.exp_le_exp.mpr
    rw [Real.log_pow]
    exact (le_div_iff₀ hlog2_pos).mp hfl_le
  have h2 : 1 / α < (2 : ℝ) ^ (radJ α + 1) := by
    rw [← Real.exp_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ (radJ α + 1)),
      ← Real.exp_log (by positivity : (0 : ℝ) < 1 / α)]
    apply Real.exp_lt_exp.mpr
    rw [Real.log_pow, Nat.cast_add, Nat.cast_one]
    exact (div_lt_iff₀ hlog2_pos).mp hfl_gt
  have h3 : ((radJ α + 1 : ℕ) : ℝ) ≤ 2 * Real.log (1 / α) := by
    have hlog2_ge : (2 / 3 : ℝ) ≤ Real.log 2 := by
      linarith [Real.log_two_gt_d9]
    have hdiv_le : Real.log (1 / α) / Real.log 2 ≤ (3 / 2 : ℝ) * Real.log (1 / α) := by
      rw [div_le_iff₀ hlog2_pos]
      nlinarith
    push_cast
    linarith
  exact ⟨h1, h2, h3⟩

/-- Lemma `lem:level-concentration` (Section 5.1 of `arXiv:2601.04444`):
For any fixed `x ∈ [-1, 1]` and `α ∈ (0, 1/16]`, with probability at least `1 - α²` over the
randomness defining `L(x)`, every level `b ≤ J` satisfies `|X̄_b - x| ≤ 0.1 * 2^{-b}`. -/
theorem level_concentration {α : ℝ} (hα0 : 0 < α) (hα16 : α ≤ 1 / 16)
    {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    ((Cslib.Probability.PMF.pi
        (fun _ : Fin (4 ^ radJ α * radN0 α) ↦ rademacherPMF x)).toOuterMeasure
      {s | ¬ (∀ (b : ℕ) (hb : b ≤ radJ α),
        |prefixMean b hb s - x| ≤ (1 / 10 : ℝ) * (2 : ℝ)⁻¹ ^ b)}).toReal ≤ α ^ 2 := by
  set J := radJ α
  set n₀ := radN0 α
  set p := Cslib.Probability.PMF.pi (fun _ : Fin (4 ^ J * n₀) ↦ rademacherPMF x)
  rcases radN0_ge α hα0 hα16 with ⟨hn0_ge, hn0_one⟩
  rcases radJ_bounds hα0 hα16 with ⟨_, _, hJ_ub⟩
  have hlog_ge := log_inv_ge_two_of_le hα0 hα16
  let badB : Fin (J + 1) → Set (Fin (4 ^ J * n₀) → Bool) := fun b ↦
    {s | (1 / 10 : ℝ) * (2 : ℝ)⁻¹ ^ (b : ℕ) <
      |prefixMean b (Nat.le_of_lt_succ b.2) s - x|}
  have h_sub :
      {s : Fin (4 ^ J * n₀) → Bool |
        ¬ (∀ (b : ℕ) (hb : b ≤ J), |prefixMean b hb s - x| ≤ (1 / 10 : ℝ) * (2 : ℝ)⁻¹ ^ b)} ⊆
      ⋃ b : Fin (J + 1), badB b := by
    intro s hs
    simp only [Set.mem_ofPred_eq, not_forall, not_le] at hs
    rcases hs with ⟨b, hb, hgt⟩
    simp only [Set.mem_iUnion, badB, Set.mem_ofPred_eq]
    exact ⟨⟨b, Nat.lt_succ_of_le hb⟩, hgt⟩
  have h_union :
      (p.toOuterMeasure {s | ¬ (∀ (b : ℕ) (hb : b ≤ J),
        |prefixMean b hb s - x| ≤ (1 / 10 : ℝ) * (2 : ℝ)⁻¹ ^ b)}).toReal ≤
      ∑ b : Fin (J + 1), (p.toOuterMeasure (badB b)).toReal := by
    have h1 := (ENNReal.toReal_le_toReal (toOuterMeasure_ne_top p _)
      (toOuterMeasure_ne_top p _)).mpr (p.toOuterMeasure.mono h_sub)
    have h2 := toOuterMeasure_toReal_biUnion_finset_le p (Finset.univ : Finset (Fin (J + 1))) badB
    have h_eq : (⋃ b ∈ (Finset.univ : Finset (Fin (J + 1))), badB b) =
      ⋃ b : Fin (J + 1), badB b := by simp
    rw [h_eq] at h2
    exact h1.trans h2
  have h_each : ∀ b : Fin (J + 1), (p.toOuterMeasure (badB b)).toReal ≤ 2 * α ^ 20 := by
    intro b
    have hsqrt_eq :
        (1 / 10 : ℝ) * (2 : ℝ)⁻¹ ^ (b : ℕ) * Real.sqrt (4 ^ (b : ℕ) * n₀ : ℕ) =
          (1 / 10 : ℝ) * Real.sqrt n₀ := by
      have h4 : ((4 ^ (b : ℕ) * n₀ : ℕ) : ℝ) = ((2 : ℝ) ^ (b : ℕ)) ^ 2 * (n₀ : ℝ) := by
        push_cast
        rw [← pow_mul, mul_comm (b : ℕ) 2, pow_mul]
        norm_num
      rw [h4, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
      have hinv : (2 : ℝ)⁻¹ ^ (b : ℕ) * (2 : ℝ) ^ (b : ℕ) = 1 := by
        rw [← mul_pow]; norm_num
      calc (1 / 10 : ℝ) * (2 : ℝ)⁻¹ ^ (b : ℕ) * ((2 : ℝ) ^ (b : ℕ) * Real.sqrt n₀)
          = (1 / 10 : ℝ) * ((2 : ℝ)⁻¹ ^ (b : ℕ) * (2 : ℝ) ^ (b : ℕ)) * Real.sqrt n₀ := by ring
        _ = (1 / 10 : ℝ) * Real.sqrt n₀ := by rw [hinv, mul_one]
    have hγ : 1 ≤ (1 / 10 : ℝ) * (2 : ℝ)⁻¹ ^ (b : ℕ) * Real.sqrt (4 ^ (b : ℕ) * n₀ : ℕ) := by
      rw [hsqrt_eq]
      have h100 : (100 : ℝ) ≤ (n₀ : ℝ) := by linarith
      have h10 : (10 : ℝ) ≤ Real.sqrt n₀ := by
        rw [show (10 : ℝ) = Real.sqrt 100 by
          rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt h100
      linarith
    have hconc := prefixMean_concentration (Nat.le_of_lt_succ b.2) hn0_one hx hγ
    refine hconc.trans ?_
    have hexp_le : Real.exp (-(((1 / 10 : ℝ) * (2 : ℝ)⁻¹ ^ (b : ℕ) *
        Real.sqrt (4 ^ (b : ℕ) * n₀ : ℕ)) ^ 2 / 8)) ≤ α ^ 20 := by
      rw [hsqrt_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n₀)]
      have h_pow : α ^ 20 = Real.exp (-(20 * Real.log (1 / α))) := by
        rw [← Real.exp_log (pow_pos hα0 20), Real.log_pow, one_div, Real.log_inv]
        congr 1; ring
      rw [h_pow]
      apply Real.exp_le_exp.mpr
      linarith
    linarith
  have hsum_le :
      (∑ b : Fin (J + 1), (p.toOuterMeasure (badB b)).toReal) ≤
      ((J + 1 : ℕ) : ℝ) * (2 * α ^ 20) := by
    calc ∑ b : Fin (J + 1), (p.toOuterMeasure (badB b)).toReal
        ≤ ∑ _b : Fin (J + 1), (2 * α ^ 20) := Finset.sum_le_sum (fun b _ ↦ h_each b)
      _ = ((J + 1 : ℕ) : ℝ) * (2 * α ^ 20) := by simp
  have hlog_le_inv : Real.log (1 / α) ≤ 1 / α := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 / α)
    linarith
  have hfinal : ((J + 1 : ℕ) : ℝ) * (2 * α ^ 20) ≤ α ^ 2 := by
    have h1 : ((J + 1 : ℕ) : ℝ) ≤ 2 / α := by
      have : 2 * Real.log (1 / α) ≤ 2 / α := by
        calc 2 * Real.log (1 / α) ≤ 2 * (1 / α) := by linarith
          _ = 2 / α := by ring
      exact hJ_ub.trans this
    have h2 : ((J + 1 : ℕ) : ℝ) * (2 * α ^ 20) ≤ (2 / α) * (2 * α ^ 20) :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    have h3 : (2 / α) * (2 * α ^ 20) = 4 * α ^ 17 * α ^ 2 := by
      field_simp [hα0.ne']
      ring
    have h4 : 4 * α ^ 17 ≤ 1 := by
      have ha1 : α ≤ 1 / 4 := by linarith
      have hp : α ^ 17 ≤ (1 / 4 : ℝ) ^ 17 := pow_le_pow_left₀ hα0.le ha1 17
      have hnum : 4 * (1 / 4 : ℝ) ^ 17 ≤ 1 := by norm_num
      linarith
    nlinarith [sq_nonneg α]
  exact (h_union.trans hsum_le).trans hfinal

/-- If `|x| > 2.2 * 2^{-J}`, then the overflow probability `z_{J+1}(x)` is at most `α²`. -/
theorem levelProb_top_le_of_gt {α : ℝ} (hα0 : 0 < α) (hα16 : α ≤ 1 / 16)
    {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1)
    (hbig : ¬ |x| ≤ (22 / 10 : ℝ) * (2 : ℝ)⁻¹ ^ radJ α) :
    levelProb (radJ α) (radN0 α) (radJ α + 1) x ≤ α ^ 2 := by
  set J := radJ α
  set n₀ := radN0 α
  have hsub :
      {s : Fin (4 ^ J * n₀) → Bool | levelL J n₀ s = J + 1} ⊆
      {s : Fin (4 ^ J * n₀) → Bool | ¬ (∀ (b : ℕ) (hb : b ≤ J),
        |prefixMean b hb s - x| ≤ (1 / 10 : ℝ) * (2 : ℝ)⁻¹ ^ b)} := by
    intro s hs hgood
    exact hbig ((levelL_bounds_of_good hx hgood).2 hs)
  unfold levelProb
  set p := Cslib.Probability.PMF.pi (fun _ : Fin (4 ^ J * n₀) ↦ rademacherPMF x)
  have hmono := (ENNReal.toReal_le_toReal (toOuterMeasure_ne_top p _)
    (toOuterMeasure_ne_top p _)).mpr (p.toOuterMeasure.mono hsub)
  exact hmono.trans (level_concentration hα0 hα16 hx)

end LevelProcess

section TrialEstimator

/-- A single trial outcome at level `j`: three independent blocks of `4^j * n₀` Rademacher
outcomes (`μ⁽¹⁾` block, `μ⁽²⁾` block, and `Level-Check` block). -/
abbrev TrialSample (j n₀ : ℕ) :=
  (Fin (4 ^ j * n₀) → Bool) × (Fin (4 ^ j * n₀) → Bool) × (Fin (4 ^ j * n₀) → Bool)

/-- Product `PMF` of a single trial at level `j` for a fixed coordinate mean `x ∈ [-1, 1]`. -/
noncomputable def trialPMF (j n₀ : ℕ) (x : ℝ) : PMF (TrialSample j n₀) :=
  let blk := Cslib.Probability.PMF.pi (fun _ : Fin (4 ^ j * n₀) ↦ rademacherPMF x)
  blk.bind fun b1 ↦ blk.bind fun b2 ↦ blk.map fun b3 ↦ (b1, b2, b3)

theorem trialPMF_apply (j n₀ : ℕ) (x : ℝ) (s : TrialSample j n₀) :
    let blk := Cslib.Probability.PMF.pi (fun _ : Fin (4 ^ j * n₀) ↦ rademacherPMF x)
    trialPMF j n₀ x s = blk s.1 * blk s.2.1 * blk s.2.2 := by
  classical
  rcases s with ⟨s1, s2, s3⟩
  unfold trialPMF
  dsimp only
  simp only [PMF.bind_apply, PMF.map_apply, tsum_fintype, Prod.mk.injEq]
  have h1 : ∀ b1 : Fin (4 ^ j * n₀) → Bool,
      (∑ b2 : Fin (4 ^ j * n₀) → Bool,
        Cslib.Probability.PMF.pi (fun _ : Fin (4 ^ j * n₀) ↦ rademacherPMF x) b2 *
          ∑ b3 : Fin (4 ^ j * n₀) → Bool,
            if s1 = b1 ∧ s2 = b2 ∧ s3 = b3 then
              Cslib.Probability.PMF.pi (fun _ : Fin (4 ^ j * n₀) ↦ rademacherPMF x) b3
            else 0) =
      if s1 = b1 then
        Cslib.Probability.PMF.pi (fun _ : Fin (4 ^ j * n₀) ↦ rademacherPMF x) s2 *
          Cslib.Probability.PMF.pi (fun _ : Fin (4 ^ j * n₀) ↦ rademacherPMF x) s3
      else 0 := by
    intro b1
    by_cases hb1 : s1 = b1
    · subst hb1
      simp only [true_and, ↓reduceIte]
      have h2 : ∀ b2 : Fin (4 ^ j * n₀) → Bool,
          (∑ b3 : Fin (4 ^ j * n₀) → Bool,
            if s2 = b2 ∧ s3 = b3 then
              Cslib.Probability.PMF.pi (fun _ : Fin (4 ^ j * n₀) ↦ rademacherPMF x) b3
            else 0) =
          if s2 = b2 then
            Cslib.Probability.PMF.pi (fun _ : Fin (4 ^ j * n₀) ↦ rademacherPMF x) s3
          else 0 := by
        intro b2
        by_cases hb2 : s2 = b2
        · subst hb2; simp
        · simp [hb2]
      simp_rw [h2]
      simp
    · simp [hb1]
  simp_rw [h1]
  simp [mul_assoc]

/-- `Est-v-Squared` (Algorithm 4): product `U_{j,t} = μ⁽¹⁾ * μ⁽²⁾` of two independent empirical
means of `4^j * n₀` samples. -/
noncomputable def estVSquared {j n₀ : ℕ} (s : TrialSample j n₀) : ℝ :=
  empMean s.1 * empMean s.2.1

/-- Two-sided clamped estimate `Ũ_{j,t} = max(0, min(U_{j,t}, 16 * 4^{-j}))`, repairing the
missing lower clamp at `0` in Algorithm 4 (L1099) so `0 ≤ r̂_{j,t} ≤ 16 * 4^{-j}` holds
unconditionally for Bernstein's inequality (L1249). -/
noncomputable def truncU (j : ℕ) (u : ℝ) : ℝ :=
  max 0 (min u (16 * (4 : ℝ)⁻¹ ^ j))

/-- One-sided upper truncation `min(U_{j,t}, 16 * 4^{-j})` as written literally in Algorithm 4
(L1099). -/
noncomputable def truncUOneSided (j : ℕ) (u : ℝ) : ℝ :=
  min u (16 * (4 : ℝ)⁻¹ ^ j)

/-- Counterexample showing that the literal one-sided truncation `min(U_{j,t}, 16 * 4^{-j})` in
Algorithm 4 (L1099) can make `r̂_{j,t} = Ũ_{j,t} * Z_{j,t}` strictly negative (violating
`0 ≤ r̂_{j,t}` in the proof of Lemma `lem:concentration-qhat_j`, L1249). -/
theorem oneSided_truncation_can_be_negative :
    ∃ (u : ℝ) (z : ℝ), z = 1 ∧ truncUOneSided 0 u * z < 0 := by
  refine ⟨-1, 1, rfl, ?_⟩
  unfold truncUOneSided
  norm_num

/-- Level-indicator contribution `r̂_{j,t} = Ũ_{j,t} * Z_{j,t}` for a single trial at level `j`. -/
noncomputable def rHatTrial (j n₀ : ℕ) (s : TrialSample j n₀) : ℝ :=
  if levelCheck j n₀ s.2.2 then truncU j (estVSquared s) else 0

theorem rHatTrial_mem_Icc (j n₀ : ℕ) (s : TrialSample j n₀) :
    rHatTrial j n₀ s ∈ Set.Icc (0 : ℝ) (16 * (4 : ℝ)⁻¹ ^ j) := by
  unfold rHatTrial truncU
  split_ifs
  · constructor
    · exact le_max_left _ _
    · exact max_le (by positivity) (min_le_right _ _)
  · exact ⟨le_rfl, by positivity⟩

theorem abs_estVSquared_le_one {j n₀ : ℕ} (hn₀ : 1 ≤ n₀) (s : TrialSample j n₀) :
    |estVSquared s| ≤ 1 := by
  have hm : 1 ≤ 4 ^ j * n₀ := Nat.mul_le_mul (Nat.one_le_pow j 4 (by norm_num)) hn₀
  unfold estVSquared
  rw [abs_mul]
  calc |empMean s.1| * |empMean s.2.1| ≤ 1 * 1 :=
        mul_le_mul (abs_empMean_le_one hm s.1) (abs_empMean_le_one hm s.2.1) (abs_nonneg _)
          zero_le_one
    _ = 1 := one_mul 1

theorem rHatTrial_le_one {j n₀ : ℕ} (hn₀ : 1 ≤ n₀) (s : TrialSample j n₀) :
    rHatTrial j n₀ s ≤ 1 := by
  unfold rHatTrial truncU
  split_ifs
  · refine max_le zero_le_one ((min_le_left _ _).trans ?_)
    exact (le_abs_self _).trans (abs_estVSquared_le_one hn₀ s)
  · exact zero_le_one

private lemma trialPMF_map_fst (j n₀ : ℕ) (x : ℝ) :
    (trialPMF j n₀ x).map Prod.fst =
      Cslib.Probability.PMF.pi (fun _ : Fin (4 ^ j * n₀) ↦ rademacherPMF x) := by
  unfold trialPMF
  simp [PMF.map, PMF.bind_bind, Function.comp_def, PMF.pure_bind, PMF.bind_const, PMF.bind_pure]

private lemma trialPMF_map_snd_fst (j n₀ : ℕ) (x : ℝ) :
    (trialPMF j n₀ x).map (fun s ↦ s.2.1) =
      Cslib.Probability.PMF.pi (fun _ : Fin (4 ^ j * n₀) ↦ rademacherPMF x) := by
  unfold trialPMF
  simp [PMF.map, PMF.bind_bind, Function.comp_def, PMF.pure_bind, PMF.bind_const, PMF.bind_pure]

private lemma trialPMF_map_snd_snd (j n₀ : ℕ) (x : ℝ) :
    (trialPMF j n₀ x).map (fun s ↦ s.2.2) =
      Cslib.Probability.PMF.pi (fun _ : Fin (4 ^ j * n₀) ↦ rademacherPMF x) := by
  unfold trialPMF
  simp [PMF.map, PMF.bind_bind, Function.comp_def, PMF.pure_bind, PMF.bind_const, PMF.bind_pure]

/-- Lemma `lem:U-concentration` (Section 5.1 of `arXiv:2601.04444`):
Conditioned on `k_{j,t}` with `x = v_{k_{j,t}} ∈ [-1, 1]`, for `α ∈ (0, 1/16]`,
`Pr[|μ⁽¹⁾ - x| > 0.05 * 2^{-j} ∨ |μ⁽²⁾ - x| > 0.05 * 2^{-j}] ≤ α²`. -/
theorem estVSquared_concentration {α : ℝ} (hα0 : 0 < α) (hα16 : α ≤ 1 / 16)
    (j : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    ((trialPMF j (radN0 α) x).toOuterMeasure
      {s | (1 / 20 : ℝ) * (2 : ℝ)⁻¹ ^ j < |empMean s.1 - x| ∨
           (1 / 20 : ℝ) * (2 : ℝ)⁻¹ ^ j < |empMean s.2.1 - x|}).toReal ≤ α ^ 2 := by
  set n₀ := radN0 α
  set m := 4 ^ j * n₀
  set blk := Cslib.Probability.PMF.pi (fun _ : Fin m ↦ rademacherPMF x)
  rcases radN0_ge α hα0 hα16 with ⟨hn0_ge, hn0_one⟩
  have hlog_ge := log_inv_ge_two_of_le hα0 hα16
  have hsingle :
      (blk.toOuterMeasure {y | (1 / 20 : ℝ) * (2 : ℝ)⁻¹ ^ j < |empMean y - x|}).toReal ≤
        2 * α ^ 5 := by
    have h_eq : (blk.toOuterMeasure {y | (1 / 20 : ℝ) * (2 : ℝ)⁻¹ ^ j < |empMean y - x|}).toReal =
        (blk.toOuterMeasure {y | (1 / 20 : ℝ) * (2 : ℝ)⁻¹ ^ j <
          |prefixMean j le_rfl y - x|}).toReal := rfl
    rw [h_eq]
    have hsqrt_eq :
        (1 / 20 : ℝ) * (2 : ℝ)⁻¹ ^ j * Real.sqrt (4 ^ j * n₀ : ℕ) =
          (1 / 20 : ℝ) * Real.sqrt n₀ := by
      have h4 : ((4 ^ j * n₀ : ℕ) : ℝ) = ((2 : ℝ) ^ j) ^ 2 * (n₀ : ℝ) := by
        push_cast
        rw [← pow_mul, mul_comm j 2, pow_mul]
        norm_num
      rw [h4, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
      have hinv : (2 : ℝ)⁻¹ ^ j * (2 : ℝ) ^ j = 1 := by rw [← mul_pow]; norm_num
      calc (1 / 20 : ℝ) * (2 : ℝ)⁻¹ ^ j * ((2 : ℝ) ^ j * Real.sqrt n₀)
          = (1 / 20 : ℝ) * ((2 : ℝ)⁻¹ ^ j * (2 : ℝ) ^ j) * Real.sqrt n₀ := by ring
        _ = (1 / 20 : ℝ) * Real.sqrt n₀ := by rw [hinv, mul_one]
    have hγ : 1 ≤ (1 / 20 : ℝ) * (2 : ℝ)⁻¹ ^ j * Real.sqrt (4 ^ j * n₀ : ℕ) := by
      rw [hsqrt_eq]
      have h400 : (400 : ℝ) ≤ (n₀ : ℝ) := by linarith
      have h20 : (20 : ℝ) ≤ Real.sqrt n₀ := by
        rw [show (20 : ℝ) = Real.sqrt 400 by
          rw [show (400 : ℝ) = 20 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt h400
      linarith
    refine (prefixMean_concentration (J := j) le_rfl hn0_one hx hγ).trans ?_
    have hexp_le : Real.exp (-(((1 / 20 : ℝ) * (2 : ℝ)⁻¹ ^ j *
        Real.sqrt (4 ^ j * n₀ : ℕ)) ^ 2 / 8)) ≤ α ^ 5 := by
      rw [hsqrt_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n₀)]
      have h_pow : α ^ 5 = Real.exp (-(5 * Real.log (1 / α))) := by
        rw [← Real.exp_log (pow_pos hα0 5), Real.log_pow, one_div, Real.log_inv]
        congr 1; ring
      rw [h_pow]
      apply Real.exp_le_exp.mpr
      linarith
    linarith
  have h_union := toOuterMeasure_union_toReal_le (trialPMF j n₀ x)
    {s | (1 / 20 : ℝ) * (2 : ℝ)⁻¹ ^ j < |empMean s.1 - x|}
    {s | (1 / 20 : ℝ) * (2 : ℝ)⁻¹ ^ j < |empMean s.2.1 - x|}
  have h1 :
      ((trialPMF j n₀ x).toOuterMeasure
        {s | (1 / 20 : ℝ) * (2 : ℝ)⁻¹ ^ j < |empMean s.1 - x|}).toReal =
      (blk.toOuterMeasure {y | (1 / 20 : ℝ) * (2 : ℝ)⁻¹ ^ j < |empMean y - x|}).toReal := by
    dsimp only [blk]
    rw [← trialPMF_map_fst j n₀ x, PMF.toOuterMeasure_map_apply]
    rfl
  have h2 :
      ((trialPMF j n₀ x).toOuterMeasure
        {s | (1 / 20 : ℝ) * (2 : ℝ)⁻¹ ^ j < |empMean s.2.1 - x|}).toReal =
      (blk.toOuterMeasure {y | (1 / 20 : ℝ) * (2 : ℝ)⁻¹ ^ j < |empMean y - x|}).toReal := by
    dsimp only [blk]
    rw [← trialPMF_map_snd_fst j n₀ x, PMF.toOuterMeasure_map_apply]
    rfl
  have hset_eq :
      {s : TrialSample j n₀ | (1 / 20 : ℝ) * (2 : ℝ)⁻¹ ^ j < |empMean s.1 - x| ∨
        (1 / 20 : ℝ) * (2 : ℝ)⁻¹ ^ j < |empMean s.2.1 - x|} =
      {s | (1 / 20 : ℝ) * (2 : ℝ)⁻¹ ^ j < |empMean s.1 - x|} ∪
      {s | (1 / 20 : ℝ) * (2 : ℝ)⁻¹ ^ j < |empMean s.2.1 - x|} := rfl
  rw [hset_eq]
  rw [h1, h2] at h_union
  have h4a : 4 * α ^ 5 ≤ α ^ 2 := by
    have h3 : 4 * α ^ 3 ≤ 1 := by
      have hp : α ^ 3 ≤ (1 / 16 : ℝ) ^ 3 := pow_le_pow_left₀ hα0.le hα16 3
      linarith [show 4 * (1 / 16 : ℝ) ^ 3 ≤ 1 by norm_num]
    nlinarith [sq_nonneg α]
  linarith

/-- Lemma `lem:truncation` (Section 5.1 of `arXiv:2601.04444`):
For `j ≤ J` and `x ∈ [-1, 1]`, with probability at least `1 - 2 * α²` under `trialPMF`, the
truncated and untruncated level contributions agree:
`rHatTrial j n₀ s = if levelCheck j n₀ s.2.2 then estVSquared s else 0`. -/
theorem truncation_agreement {α : ℝ} (hα0 : 0 < α) (hα16 : α ≤ 1 / 16)
    {j : ℕ} (hj : j ≤ radJ α) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    ((trialPMF j (radN0 α) x).toOuterMeasure
      {s | rHatTrial j (radN0 α) s ≠
        if levelCheck j (radN0 α) s.2.2 then estVSquared s else 0}).toReal ≤ 2 * α ^ 2 := by
  set J := radJ α
  set n₀ := radN0 α
  set blk := Cslib.Probability.PMF.pi (fun _ : Fin (4 ^ j * n₀) ↦ rademacherPMF x)
  set full := Cslib.Probability.PMF.pi (fun _ : Fin (4 ^ J * n₀) ↦ rademacherPMF x)
  have hbad_lvl :
      ((trialPMF j n₀ x).toOuterMeasure
        {s | ¬ (∀ (b : ℕ) (hb : b ≤ j),
          |prefixMean b hb s.2.2 - x| ≤ (1 / 10 : ℝ) * (2 : ℝ)⁻¹ ^ b)}).toReal ≤ α ^ 2 := by
    have h1 :
        ((trialPMF j n₀ x).toOuterMeasure
          {s | ¬ (∀ (b : ℕ) (hb : b ≤ j),
            |prefixMean b hb s.2.2 - x| ≤ (1 / 10 : ℝ) * (2 : ℝ)⁻¹ ^ b)}).toReal =
        (blk.toOuterMeasure {y | ¬ (∀ (b : ℕ) (hb : b ≤ j),
          |prefixMean b hb y - x| ≤ (1 / 10 : ℝ) * (2 : ℝ)⁻¹ ^ b)}).toReal := by
      dsimp only [blk]
      rw [← trialPMF_map_snd_snd j n₀ x, PMF.toOuterMeasure_map_apply]; rfl
    rw [h1]
    have hkm : 4 ^ j * n₀ ≤ 4 ^ J * n₀ :=
      Nat.mul_le_mul_right n₀ (Nat.pow_le_pow_right (by norm_num) hj)
    have hmap : blk = full.map (fun (s : Fin (4 ^ J * n₀) → Bool) (i : Fin (4 ^ j * n₀)) ↦
        s (Fin.castLE hkm i)) := (pi_map_prefix (rademacherPMF x) hkm).symm
    rw [hmap, PMF.toOuterMeasure_map_apply]
    have hsub :
        (fun (s : Fin (4 ^ J * n₀) → Bool) (i : Fin (4 ^ j * n₀)) ↦ s (Fin.castLE hkm i)) ⁻¹'
          {y | ¬ (∀ (b : ℕ) (hb : b ≤ j),
            |prefixMean b hb y - x| ≤ (1 / 10 : ℝ) * (2 : ℝ)⁻¹ ^ b)} ⊆
        {s | ¬ (∀ (b : ℕ) (hb : b ≤ J),
          |prefixMean b hb s - x| ≤ (1 / 10 : ℝ) * (2 : ℝ)⁻¹ ^ b)} := by
      intro s hs hall
      apply hs
      intro b hb
      exact hall b (hb.trans hj)
    have hmono := (ENNReal.toReal_le_toReal (toOuterMeasure_ne_top full _)
      (toOuterMeasure_ne_top full _)).mpr (full.toOuterMeasure.mono hsub)
    exact hmono.trans (level_concentration hα0 hα16 hx)
  have h_sub :
      {s : TrialSample j n₀ | rHatTrial j n₀ s ≠
        if levelCheck j n₀ s.2.2 then estVSquared s else 0} ⊆
      {s : TrialSample j n₀ | ¬ (∀ (b : ℕ) (hb : b ≤ j),
        |prefixMean b hb s.2.2 - x| ≤ (1 / 10 : ℝ) * (2 : ℝ)⁻¹ ^ b)} ∪
      {s : TrialSample j n₀ |
        (1 / 20 : ℝ) * (2 : ℝ)⁻¹ ^ j < |empMean s.1 - x| ∨
        (1 / 20 : ℝ) * (2 : ℝ)⁻¹ ^ j < |empMean s.2.1 - x|} := by
    intro s hs
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not, not_lt] at hnot
    rcases hnot with ⟨hlvl, hμ1, hμ2⟩
    simp only [Set.mem_ofPred_eq] at hs
    apply hs
    unfold rHatTrial
    by_cases hz : levelCheck j n₀ s.2.2 = true
    · simp only [hz, ↓reduceIte]
      have hL_eq : levelL j n₀ s.2.2 = j := by
        unfold levelCheck at hz
        simpa using hz
      have hbounds := (levelL_bounds_of_good hx hlvl).1 j le_rfl hL_eq
      set p2 : ℝ := (2 : ℝ)⁻¹ ^ j
      have hp2_nn : 0 ≤ p2 := by positivity
      have hp2_sq : p2 ^ 2 = (4 : ℝ)⁻¹ ^ j := by
        dsimp only [p2]
        rw [← pow_mul, mul_comm j 2, pow_mul]
        norm_num
      have hU_nonneg : 0 ≤ estVSquared s := by
        unfold estVSquared
        rcases le_or_gt 0 x with hx0 | hx0
        · rw [abs_of_nonneg hx0] at hbounds
          have h1 : (17 / 20 : ℝ) * p2 ≤ empMean s.1 := by linarith [(abs_le.mp hμ1).1]
          have h2 : (17 / 20 : ℝ) * p2 ≤ empMean s.2.1 := by linarith [(abs_le.mp hμ2).1]
          nlinarith
        · rw [abs_of_neg hx0] at hbounds
          have h1 : empMean s.1 ≤ -(17 / 20 : ℝ) * p2 := by linarith [(abs_le.mp hμ1).2]
          have h2 : empMean s.2.1 ≤ -(17 / 20 : ℝ) * p2 := by linarith [(abs_le.mp hμ2).2]
          nlinarith
      have hU_le : estVSquared s ≤ 16 * (4 : ℝ)⁻¹ ^ j := by
        unfold estVSquared
        have h1 : |empMean s.1| ≤ (9 / 4 : ℝ) * p2 := by
          have htri := abs_sub_abs_le_abs_sub (empMean s.1) x
          linarith [hbounds.2]
        have h2 : |empMean s.2.1| ≤ (9 / 4 : ℝ) * p2 := by
          have htri := abs_sub_abs_le_abs_sub (empMean s.2.1) x
          linarith [hbounds.2]
        calc empMean s.1 * empMean s.2.1
            ≤ |empMean s.1 * empMean s.2.1| := le_abs_self _
          _ = |empMean s.1| * |empMean s.2.1| := abs_mul _ _
          _ ≤ ((9 / 4 : ℝ) * p2) * ((9 / 4 : ℝ) * p2) :=
              mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
          _ = (81 / 16 : ℝ) * p2 ^ 2 := by ring
          _ ≤ 16 * p2 ^ 2 := by nlinarith [sq_nonneg p2]
          _ = 16 * (4 : ℝ)⁻¹ ^ j := by rw [hp2_sq]
      unfold truncU
      rw [min_eq_left hU_le, max_eq_right hU_nonneg]
    · simp [hz]
  have hmono := (ENNReal.toReal_le_toReal (toOuterMeasure_ne_top (trialPMF j n₀ x) _)
    (toOuterMeasure_ne_top (trialPMF j n₀ x) _)).mpr ((trialPMF j n₀ x).toOuterMeasure.mono h_sub)
  have hunion := toOuterMeasure_union_toReal_le (trialPMF j n₀ x)
    {s | ¬ (∀ (b : ℕ) (hb : b ≤ j),
      |prefixMean b hb s.2.2 - x| ≤ (1 / 10 : ℝ) * (2 : ℝ)⁻¹ ^ b)}
    {s | (1 / 20 : ℝ) * (2 : ℝ)⁻¹ ^ j < |empMean s.1 - x| ∨
         (1 / 20 : ℝ) * (2 : ℝ)⁻¹ ^ j < |empMean s.2.1 - x|}
  have hUconc := estVSquared_concentration hα0 hα16 j hx
  linarith [hmono.trans hunion]

/-- Unlabeled Lemma (L1204 in Section 5.1 of `arXiv:2601.04444`):
Conditioned on `k_{j,t}` with `x = v_{k_{j,t}} ∈ [-1, 1]`,
`|E[r̂_{j,t} | k_{j,t}] - x² * z_j(x)| ≤ 4 * α²`. -/
theorem expect_rHatTrial_approx {α : ℝ} (hα0 : 0 < α) (hα16 : α ≤ 1 / 16)
    {j : ℕ} (hj : j ≤ radJ α) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |(∑ s : TrialSample j (radN0 α),
        (trialPMF j (radN0 α) x s).toReal * rHatTrial j (radN0 α) s) -
      x ^ 2 * levelProb (radJ α) (radN0 α) j x| ≤ 4 * α ^ 2 := by
  classical
  set J := radJ α
  set n₀ := radN0 α
  rcases radN0_ge α hα0 hα16 with ⟨_, hn0_one⟩
  set m := 4 ^ j * n₀
  have hm_pos : (0 : ℝ) < (m : ℝ) := by
    have : 1 ≤ m := Nat.mul_le_mul (Nat.one_le_pow j 4 (by norm_num)) hn0_one
    exact_mod_cast (by omega : 0 < m)
  set blk := Cslib.Probability.PMF.pi (fun _ : Fin m ↦ rademacherPMF x)
  let raw : TrialSample j n₀ → ℝ := fun s ↦
    if levelCheck j n₀ s.2.2 then estVSquared s else 0
  have h_raw_expect :
      ∑ s : TrialSample j n₀, (trialPMF j n₀ x s).toReal * raw s =
        x ^ 2 * levelProb J n₀ j x := by
    have h_emp_expect : ∑ b : Fin m → Bool, (blk b).toReal * empMean b = x := by
      unfold empMean
      simp_rw [mul_left_comm _ (1 / (m : ℝ))]
      rw [← Finset.mul_sum]
      have hsum := Cslib.Probability.PMF.sum_pi_mul_sum
        (fun _ : Fin m ↦ rademacherPMF x) (fun _ ↦ signReal)
      rw [hsum]
      simp_rw [rademacherPMF_expect_signReal hx, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      field_simp [hm_pos.ne']
    have h_z_expect :
        ∑ b : Fin m → Bool, (blk b).toReal * (if levelCheck j n₀ b then (1 : ℝ) else 0) =
          levelProb J n₀ j x := by
      rw [← prob_levelCheck_eq_levelProb hj x,
        Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite]
      refine Finset.sum_congr rfl (fun b _ ↦ ?_)
      by_cases h : levelCheck j n₀ b = true
      · simp only [Set.mem_ofPred_eq, h, ↓reduceIte, mul_one]; rfl
      · simp only [Set.mem_ofPred_eq, h, Bool.false_eq_true, ↓reduceIte, mul_zero]
    have h_prod :
        ∑ s : TrialSample j n₀, (trialPMF j n₀ x s).toReal * raw s =
        (∑ b1 : Fin m → Bool, (blk b1).toReal * empMean b1) *
        (∑ b2 : Fin m → Bool, (blk b2).toReal * empMean b2) *
        (∑ b3 : Fin m → Bool, (blk b3).toReal * (if levelCheck j n₀ b3 then (1 : ℝ) else 0)) := by
      symm
      calc (∑ b1 : Fin m → Bool, (blk b1).toReal * empMean b1) *
            (∑ b2 : Fin m → Bool, (blk b2).toReal * empMean b2) *
            (∑ b3 : Fin m → Bool, (blk b3).toReal * (if levelCheck j n₀ b3 then (1 : ℝ) else 0))
          = ∑ b1 : Fin m → Bool, ((blk b1).toReal * empMean b1) *
              ((∑ b2 : Fin m → Bool, (blk b2).toReal * empMean b2) *
                (∑ b3 : Fin m → Bool, (blk b3).toReal *
                  (if levelCheck j n₀ b3 then (1 : ℝ) else 0))) := by
            rw [mul_assoc, Finset.sum_mul]
        _ = ∑ b1 : Fin m → Bool, ∑ b2 : Fin m → Bool, ((blk b1).toReal * empMean b1) *
              (((blk b2).toReal * empMean b2) *
                (∑ b3 : Fin m → Bool, (blk b3).toReal *
                  (if levelCheck j n₀ b3 then (1 : ℝ) else 0))) := by
            simp_rw [Finset.sum_mul, Finset.mul_sum]
        _ = ∑ b1 : Fin m → Bool, ∑ b2 : Fin m → Bool, ∑ b3 : Fin m → Bool,
              ((blk b1).toReal * empMean b1) *
                (((blk b2).toReal * empMean b2) *
                  ((blk b3).toReal * (if levelCheck j n₀ b3 then (1 : ℝ) else 0))) := by
            simp_rw [Finset.mul_sum]
        _ = ∑ s : TrialSample j n₀, (trialPMF j n₀ x s).toReal * raw s := by
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl (fun b1 _ ↦ ?_)
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl (fun b2 _ ↦ ?_)
            refine Finset.sum_congr rfl (fun b3 _ ↦ ?_)
            rw [trialPMF_apply, ENNReal.toReal_mul, ENNReal.toReal_mul]
            dsimp only [raw, estVSquared, blk]
            split_ifs <;> ring
    rw [h_prod, h_emp_expect, h_z_expect]
    ring
  rw [← h_raw_expect, ← Finset.sum_sub_distrib]
  calc |∑ s : TrialSample j n₀,
          ((trialPMF j n₀ x s).toReal * rHatTrial j n₀ s -
            (trialPMF j n₀ x s).toReal * raw s)|
      ≤ ∑ s : TrialSample j n₀,
          |(trialPMF j n₀ x s).toReal * (rHatTrial j n₀ s - raw s)| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
        refine Finset.sum_congr rfl (fun s _ ↦ by ring_nf)
    _ ≤ ∑ s : TrialSample j n₀,
          if rHatTrial j n₀ s ≠ raw s then (trialPMF j n₀ x s).toReal * 2 else 0 := by
        refine Finset.sum_le_sum (fun s _ ↦ ?_)
        rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
        by_cases heq : rHatTrial j n₀ s = raw s
        · simp [heq]
        · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h heq))]
          refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          have h1 : |rHatTrial j n₀ s| ≤ 1 := by
            rw [abs_of_nonneg (rHatTrial_mem_Icc j n₀ s).1]
            exact rHatTrial_le_one hn0_one s
          have h2 : |raw s| ≤ 1 := by
            dsimp only [raw]
            split_ifs
            · exact abs_estVSquared_le_one hn0_one s
            · norm_num
          calc |rHatTrial j n₀ s - raw s| ≤ |rHatTrial j n₀ s| + |raw s| := abs_sub _ _
            _ ≤ 1 + 1 := add_le_add h1 h2
            _ = 2 := by norm_num
    _ = 2 * ((trialPMF j n₀ x).toOuterMeasure {s | rHatTrial j n₀ s ≠ raw s}).toReal := by
        rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun s _ ↦ ?_)
        by_cases h : rHatTrial j n₀ s ≠ raw s <;> simp [h, mul_comm]
    _ ≤ 2 * (2 * α ^ 2) := mul_le_mul_of_nonneg_left (truncation_agreement hα0 hα16 hj hx)
        (by norm_num)
    _ = 4 * α ^ 2 := by ring

end TrialEstimator

end Papers.arxiv_2601_04444
