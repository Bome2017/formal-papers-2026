module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jack Fitzsimons, "Pure-DP Statistical Query
   Release at the Conjectured Square-Root Rate", arXiv:2607.20418,
   https://arxiv.org/abs/2607.20418. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.Renyi
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.InformationTheory.Hamming
public import Papers.arxiv_2607_20418.AnalyticTools
import CslibFrontier.Privacy.DifferentialPrivacy.Composition
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Expect
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Signed selection-only PMW transcript for `arXiv:2607.20418`

This module formalizes Section 3 (`sec:pmw`) of Jack Fitzsimons, *Pure-DP Statistical Query
Release at the Conjectured Square-Root Rate* (`arXiv:2607.20418`):

* Signed queries `SignedQuery Q = Q × Bool`, admissible antisymmetric targets `IsAdmissibleTarget`,
  dataset targets `datasetTarget`, and answer-space target distance `targetDist` (equations (3.1)
  and (3.2)).
* The `J`-round signed selection-only PMW transcript distribution `pmwTranscriptPMF` and decoded
  average synthetic answer `pmwAnswer` (equations (3.3)–(3.5)).
* Proposition 3.1 (`prop:transcript-renyi`): `pmw_transcript_renyiDiv_le`, real-order Rényi
  control `D_r(P_a ‖ P_b) ≤ 4 r κ d_*(a, b)²`.
* Proposition 3.2 (`prop:robust-utility`): `pmw_robust_utility_l2_le` and the reusable base
  bounds `pmw_center_l2_le` and `pmw_surrogate_expect_le` (equations (3.9), (3.12), (3.13)).
-/

open scoped BigOperators ENNReal

public section

namespace Papers.arxiv_2607_20418

section QueriesAndTargets

variable {D Q : Type*}

/-- Empirical query answers `F_q(x) = (1 / n) ∑_{i=1}^n q(x_i)` for a database `x : Fin n → D`. -/
@[expose] noncomputable def queryAnswers {n : ℕ} (q : Q → D → ℝ) (x : Fin n → D) (i : Q) : ℝ :=
  (∑ r : Fin n, q i (x r)) / n

/-- Each coordinate of `queryAnswers` lies in `[-1, 1]` when queries map into `[-1, 1]`. -/
theorem abs_queryAnswers_le_one {n : ℕ} (hn : 0 < n) {q : Q → D → ℝ}
    (hq : ∀ i d, q i d ∈ Set.Icc (-1 : ℝ) 1) (x : Fin n → D) (i : Q) :
    |queryAnswers q x i| ≤ 1 := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  rw [queryAnswers, abs_div, abs_of_pos hn_pos, div_le_one hn_pos]
  calc |∑ r : Fin n, q i (x r)|
      ≤ ∑ r : Fin n, |q i (x r)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _r : Fin n, (1 : ℝ) := Finset.sum_le_sum fun r _ ↦ abs_le.mpr (hq i (x r))
    _ = n := by simp

/-- The `ℓ_∞` norm on `Q → ℝ` equals `max_{i ∈ Q} |v i|` for finite nonempty `Q`. -/
theorem pi_norm_eq_sup'_abs [Fintype Q] [Nonempty Q] (v : Q → ℝ) :
    ‖v‖ = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |v i|) := by
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonneg]
    · intro i
      exact Real.norm_eq_abs (v i) ▸ Finset.le_sup' (fun j ↦ |v j|) (Finset.mem_univ i)
    · obtain ⟨i₀⟩ := ‹Nonempty Q›
      exact (abs_nonneg (v i₀)).trans (Finset.le_sup' (fun j ↦ |v j|) (Finset.mem_univ i₀))
  · refine Finset.sup'_le _ _ fun i _ ↦ ?_
    simpa only [Real.norm_eq_abs] using norm_le_pi_norm v i

/-- Signed query index `𝒮 = 𝒬 × {-1, +1}` encoded as `Q × Bool` (`true ↦ +1`, `false ↦ -1`). -/
abbrev SignedQuery (Q : Type*) := Q × Bool

/-- Real sign `±1` associated with a Boolean polarity. -/
@[expose] def signVal (b : Bool) : ℝ := if b then 1 else -1

@[simp] theorem signVal_true : signVal true = 1 := rfl

@[simp] theorem signVal_false : signVal false = -1 := rfl

@[simp] theorem signVal_not (b : Bool) : signVal (!b) = -signVal b := by
  cases b <;> simp

@[simp] theorem abs_signVal (b : Bool) : |signVal b| = 1 := by
  cases b <;> simp

@[simp] theorem sq_signVal (b : Bool) : signVal b ^ 2 = 1 := by
  cases b <;> simp

/-- Sign-flipping involution `-s = (q, -σ)` on `SignedQuery Q`. -/
def negSigned (s : SignedQuery Q) : SignedQuery Q := (s.1, !s.2)

@[simp] theorem negSigned_negSigned (s : SignedQuery Q) : negSigned (negSigned s) = s := by
  cases s with
  | mk q b => simp [negSigned]

/-- Evaluation of a signed query `s = (q, σ)` on a universe element `d`: `s(d) = σ q(d)`. -/
def evalSigned (q : Q → D → ℝ) (s : SignedQuery Q) (d : D) : ℝ :=
  signVal s.2 * q s.1 d

@[simp] theorem evalSigned_true (q : Q → D → ℝ) (i : Q) (d : D) :
    evalSigned q (i, true) d = q i d := by
  simp [evalSigned]

@[simp] theorem evalSigned_false (q : Q → D → ℝ) (i : Q) (d : D) :
    evalSigned q (i, false) d = -q i d := by
  simp [evalSigned]

@[simp] theorem evalSigned_negSigned (q : Q → D → ℝ) (s : SignedQuery Q) (d : D) :
    evalSigned q (negSigned s) d = -evalSigned q s d := by
  simp [evalSigned, negSigned]

/-- Signed queries map into `[-1, 1]` whenever ordinary queries do. -/
theorem evalSigned_mem_Icc {q : Q → D → ℝ} (hq : ∀ i d, q i d ∈ Set.Icc (-1 : ℝ) 1)
    (s : SignedQuery Q) (d : D) : evalSigned q s d ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [Set.mem_Icc, ← abs_le, evalSigned, abs_mul, abs_signVal, one_mul]
  exact abs_le.mpr (hq s.1 d)

/-- Expectation of a function `h : D → ℝ` under a real-valued distribution `μ : D → ℝ`. -/
@[expose] def distEval [Fintype D] (μ : D → ℝ) (h : D → ℝ) : ℝ :=
  ∑ d, μ d * h d

/-- Linearity of `distEval` under sign flip. -/
theorem distEval_negSigned [Fintype D] (q : Q → D → ℝ) (μ : D → ℝ) (s : SignedQuery Q) :
    distEval μ (evalSigned q (negSigned s)) = -distEval μ (evalSigned q s) := by
  simp [distEval, Finset.sum_neg_distrib]

/-- Positive coordinates of `evalSigned` under `distEval`. -/
theorem distEval_evalSigned_true [Fintype D] (q : Q → D → ℝ) (μ : D → ℝ) (i : Q) :
    distEval μ (evalSigned q (i, true)) = distEval μ (q i) := by
  simp [distEval]

/-- Negative coordinates of `evalSigned` under `distEval`. -/
theorem distEval_evalSigned_false [Fintype D] (q : Q → D → ℝ) (μ : D → ℝ) (i : Q) :
    distEval μ (evalSigned q (i, false)) = -distEval μ (q i) := by
  simp [distEval, Finset.sum_neg_distrib]

/-- An admissible target is an antisymmetric signed-answer vector `a_{-s} = -a_s`. -/
@[expose] def IsAdmissibleTarget (a : SignedQuery Q → ℝ) : Prop :=
  ∀ s, a (negSigned s) = -a s

/-- Target vector induced by a database `x : Fin n → D` (equation (3.1)). -/
@[expose] noncomputable def datasetTarget {n : ℕ} (q : Q → D → ℝ) (x : Fin n → D)
    (s : SignedQuery Q) : ℝ :=
  (∑ r : Fin n, evalSigned q s (x r)) / n

/-- Every dataset target is admissible. -/
theorem isAdmissibleTarget_datasetTarget {n : ℕ} (q : Q → D → ℝ) (x : Fin n → D) :
    IsAdmissibleTarget (datasetTarget q x) := by
  intro s
  simp [datasetTarget, Finset.sum_neg_distrib, neg_div]

/-- Positive coordinates of `datasetTarget` recover `queryAnswers`. -/
theorem datasetTarget_true {n : ℕ} (q : Q → D → ℝ) (x : Fin n → D) (i : Q) :
    datasetTarget q x (i, true) = queryAnswers q x i := by
  simp [datasetTarget, queryAnswers]

/-- Negative coordinates of `datasetTarget` recover `-queryAnswers`. -/
theorem datasetTarget_false {n : ℕ} (q : Q → D → ℝ) (x : Fin n → D) (i : Q) :
    datasetTarget q x (i, false) = -queryAnswers q x i := by
  simp [datasetTarget, queryAnswers, Finset.sum_neg_distrib, neg_div]

/-- Answer-space distance in Hamming units `d_*(a, b) = (n / 2) max_s |a_s - b_s|`
(equation (3.2)). -/
noncomputable def targetDist [Fintype Q] [Nonempty Q] (n : ℕ)
    (a b : SignedQuery Q → ℝ) : ℝ :=
  (n : ℝ) / 2 * Finset.univ.sup' Finset.univ_nonempty (fun s ↦ |a s - b s|)

/-- Nonnegativity of `targetDist`. -/
theorem targetDist_nonneg [Fintype Q] [Nonempty Q] (n : ℕ) (a b : SignedQuery Q → ℝ) :
    0 ≤ targetDist n a b := by
  obtain ⟨q₀⟩ := ‹Nonempty Q›
  have hsup : 0 ≤ Finset.univ.sup' Finset.univ_nonempty (fun s ↦ |a s - b s|) :=
    (abs_nonneg _).trans (Finset.le_sup' (fun s ↦ |a s - b s|) (Finset.mem_univ (q₀, true)))
  exact mul_nonneg (by positivity) hsup

/-- Symmetry of `targetDist`. -/
theorem targetDist_comm [Fintype Q] [Nonempty Q] (n : ℕ) (a b : SignedQuery Q → ℝ) :
    targetDist n a b = targetDist n b a := by
  simp only [targetDist, abs_sub_comm]

/-- Zero self-distance for `targetDist`. -/
@[simp] theorem targetDist_self [Fintype Q] [Nonempty Q] (n : ℕ) (a : SignedQuery Q → ℝ) :
    targetDist n a a = 0 := by
  simp [targetDist]

/-- Coordinatewise bound `|a_s - b_s| ≤ 2 d_*(a, b) / n`. -/
theorem abs_sub_le_two_mul_targetDist_div [Fintype Q] [Nonempty Q] {n : ℕ} (hn : 0 < n)
    (a b : SignedQuery Q → ℝ) (s : SignedQuery Q) :
    |a s - b s| ≤ 2 * targetDist n a b / n := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hle : |a s - b s| ≤ Finset.univ.sup' Finset.univ_nonempty (fun u ↦ |a u - b u|) :=
    Finset.le_sup' (fun u ↦ |a u - b u|) (Finset.mem_univ s)
  rw [targetDist]
  have hcancel : 2 * ((n : ℝ) / 2 * Finset.univ.sup' Finset.univ_nonempty
      (fun u ↦ |a u - b u|)) / n =
      Finset.univ.sup' Finset.univ_nonempty (fun u ↦ |a u - b u|) := by
    field_simp
  linarith

/-- Bounding `targetDist` from a uniform coordinatewise bound. -/
theorem targetDist_le_of_forall_abs_sub_le [Fintype Q] [Nonempty Q] {n : ℕ}
    {a b : SignedQuery Q → ℝ} {R : ℝ}
    (h : ∀ s, |a s - b s| ≤ 2 * R / n) (hn : 0 < n) :
    targetDist n a b ≤ R := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  rw [targetDist]
  have hsup : Finset.univ.sup' Finset.univ_nonempty (fun s ↦ |a s - b s|) ≤ 2 * R / n :=
    Finset.sup'_le _ _ fun s _ ↦ h s
  calc (n : ℝ) / 2 * Finset.univ.sup' Finset.univ_nonempty (fun s ↦ |a s - b s|)
      ≤ (n : ℝ) / 2 * (2 * R / n) := mul_le_mul_of_nonneg_left hsup (by positivity)
    _ = R := by field_simp

/-- Target distance between two databases is at most their Hamming distance:
`d_*(a(x), a(y)) ≤ d_H(x, y)`. -/
theorem targetDist_datasetTarget_le_hammingDist [DecidableEq D] [Fintype Q] [Nonempty Q]
    {n : ℕ} (hn : 0 < n) {q : Q → D → ℝ} (hq : ∀ i d, q i d ∈ Set.Icc (-1 : ℝ) 1)
    (x y : Fin n → D) :
    targetDist n (datasetTarget q x) (datasetTarget q y) ≤ hammingDist x y := by
  refine targetDist_le_of_forall_abs_sub_le (fun s ↦ ?_) hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  rw [datasetTarget, datasetTarget, ← sub_div, abs_div, abs_of_pos hn_pos,
    div_le_div_iff_of_pos_right hn_pos, ← Finset.sum_sub_distrib]
  have hpt : ∀ r : Fin n, |evalSigned q s (x r) - evalSigned q s (y r)| ≤
      if x r ≠ y r then (2 : ℝ) else 0 := by
    intro r
    by_cases hxy : x r = y r
    · simp [hxy]
    · simp only [hxy, ne_eq, not_false_eq_true, ↓reduceIte]
      have hx := evalSigned_mem_Icc hq s (x r)
      have hy := evalSigned_mem_Icc hq s (y r)
      rw [abs_le]
      constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
  calc |∑ r : Fin n, (evalSigned q s (x r) - evalSigned q s (y r))|
      ≤ ∑ r : Fin n, |evalSigned q s (x r) - evalSigned q s (y r)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ r : Fin n, (if x r ≠ y r then (2 : ℝ) else 0) :=
        Finset.sum_le_sum fun r _ ↦ hpt r
    _ = 2 * (hammingDist x y : ℝ) := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
          mul_comm]
        rfl

/-- Empirical distribution of a database `x : Fin n → D` on `D`. -/
noncomputable def empiricalDist {n : ℕ} (x : Fin n → D) (d : D) : ℝ := by
  classical
  exact ((Finset.univ.filter fun r : Fin n ↦ x r = d).card : ℝ) / n

/-- Nonnegativity of `empiricalDist`. -/
theorem empiricalDist_nonneg {n : ℕ} (x : Fin n → D) (d : D) :
    0 ≤ empiricalDist x d := by
  unfold empiricalDist
  positivity

/-- The empirical distribution sums to `1` for `n > 0`. -/
theorem sum_empiricalDist_eq_one [Fintype D] {n : ℕ} (hn : 0 < n) (x : Fin n → D) :
    ∑ d : D, empiricalDist x d = 1 := by
  classical
  have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [empiricalDist, ← Finset.sum_div]
  have hcard : (∑ d : D, ((Finset.univ.filter fun r : Fin n ↦ x r = d).card : ℝ)) = n := by
    rw [← Nat.cast_sum]
    norm_cast
    have hpart := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin n)))
      (t := (Finset.univ : Finset D)) (f := x) (fun _ _ ↦ Finset.mem_univ _)
    simpa [Finset.card_univ] using hpart.symm
  rw [hcard, div_self hn_ne]

/-- Expectation under `empiricalDist x` equals the sample average over `Fin n`. -/
theorem distEval_empiricalDist [Fintype D] {n : ℕ} (x : Fin n → D) (h : D → ℝ) :
    distEval (empiricalDist x) h = (∑ r : Fin n, h (x r)) / n := by
  classical
  simp only [distEval, empiricalDist, div_mul_eq_mul_div, ← Finset.sum_div]
  congr 1
  have hfib : ∑ r : Fin n, h (x r) =
      ∑ d : D, ∑ _r ∈ Finset.univ.filter (fun r : Fin n ↦ x r = d), h d := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := x) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun r hr ↦ ?_
    rw [(Finset.mem_filter.mp hr).2]
  rw [hfib]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [Finset.sum_const, nsmul_eq_mul]

/-- Signed query regret term: empirical expectation minus synthetic expectation equals target
discrepancy. -/
theorem sum_empiricalDist_sub_eq_datasetTarget_sub [Fintype D] {n : ℕ} (q : Q → D → ℝ)
    (x : Fin n → D) (μ : D → ℝ) (s : SignedQuery Q) :
    ∑ d : D, empiricalDist x d * evalSigned q s d - ∑ d : D, μ d * evalSigned q s d =
      datasetTarget q x s - distEval μ (evalSigned q s) := by
  have h := distEval_empiricalDist x (evalSigned q s)
  rw [distEval] at h
  rw [h, distEval, datasetTarget]

/-- Expectation of a signed query under `empiricalDist x` equals `datasetTarget q x`. -/
theorem distEval_empiricalDist_evalSigned [Fintype D] {n : ℕ} (q : Q → D → ℝ)
    (x : Fin n → D) (s : SignedQuery Q) :
    distEval (empiricalDist x) (evalSigned q s) = datasetTarget q x s := by
  rw [distEval_empiricalDist, datasetTarget]

/-- Expectation of a query under `empiricalDist x` equals `queryAnswers q x`. -/
theorem distEval_empiricalDist_query [Fintype D] {n : ℕ} (q : Q → D → ℝ)
    (x : Fin n → D) (i : Q) :
    distEval (empiricalDist x) (q i) = queryAnswers q x i := by
  rw [distEval_empiricalDist, queryAnswers]

end QueriesAndTargets

section PrefixHelpers

/-- Most-recent-first prefix list of the first `t` entries of `ω : Fin J → α`. -/
def prefixList {α : Type*} {J : ℕ} (ω : Fin J → α) : ∀ (t : ℕ), t ≤ J → List α
  | 0, _ => []
  | t + 1, ht => ω ⟨t, ht⟩ :: prefixList ω t (Nat.le_of_lt ht)

/-- Length of `prefixList ω t ht` is `t`. -/
@[simp] theorem length_prefixList {α : Type*} {J : ℕ} (ω : Fin J → α) (t : ℕ) (ht : t ≤ J) :
    (prefixList ω t ht).length = t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [prefixList, ih]

/-- Prefix list of `Fin.snoc ω₀ s` at `t ≤ k` agrees with that of `ω₀`. -/
theorem prefixList_snoc_of_le {α : Type*} {k : ℕ} (ω₀ : Fin k → α) (s : α) (t : ℕ) (ht : t ≤ k) :
    prefixList (Fin.snoc ω₀ s) t (Nat.le_succ_of_le ht) = prefixList ω₀ t ht := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [prefixList]
    have h1 : (Fin.snoc ω₀ s : Fin (k + 1) → α) ⟨t, Nat.lt_succ_of_lt ht⟩ = ω₀ ⟨t, ht⟩ := by
      simpa using Fin.snoc_castSucc (α := fun _ ↦ α) s ω₀ ⟨t, ht⟩
    rw [h1, ih (Nat.le_of_lt ht)]

/-- Full prefix list of `Fin.snoc ω₀ s` prepends `s`. -/
theorem prefixList_snoc_succ {α : Type*} {k : ℕ} (ω₀ : Fin k → α) (s : α) :
    prefixList (Fin.snoc ω₀ s) (k + 1) le_rfl = s :: prefixList ω₀ k le_rfl := by
  simp only [prefixList]
  congr 1
  · exact Fin.snoc_last (α := fun _ ↦ α) s ω₀
  · exact prefixList_snoc_of_le ω₀ s k le_rfl

/-- Convert a most-recent-first history list back to a transcript `Fin J → α`. -/
def listToFin {α : Type*} (s₀ : α) : ∀ (J : ℕ), List α → Fin J → α
  | 0, _ => Fin.elim0
  | k + 1, [] => Fin.snoc (listToFin s₀ k []) s₀
  | k + 1, s :: hist => Fin.snoc (listToFin s₀ k hist) s

/-- `prefixList` is a right inverse of `listToFin` on lists of exact length `J`. -/
theorem prefixList_listToFin {α : Type*} (s₀ : α) (J : ℕ) (hist : List α)
    (hlen : hist.length = J) :
    prefixList (listToFin s₀ J hist) J le_rfl = hist := by
  induction J generalizing hist with
  | zero =>
    cases hist with
    | nil => rfl
    | cons _ _ => simp at hlen
  | succ k ih =>
    cases hist with
    | nil => simp at hlen
    | cons s rest =>
      simp only [listToFin, prefixList_snoc_succ]
      congr 1
      exact ih rest (by simpa using hlen)

/-- `listToFin` is a left inverse of `prefixList`. -/
theorem listToFin_prefixList {α : Type*} (s₀ : α) {J : ℕ} (ω : Fin J → α) :
    listToFin s₀ J (prefixList ω J le_rfl) = ω := by
  induction J with
  | zero =>
    funext i
    exact Fin.elim0 i
  | succ k ih =>
    have hdecomp : ω = Fin.snoc (Fin.init ω) (ω (Fin.last k)) := (Fin.snoc_init_self ω).symm
    conv_lhs => rw [hdecomp]
    rw [prefixList_snoc_succ, listToFin, ih (Fin.init ω), ← hdecomp]

/-- Equivalence splitting `Fin (k + 1) → α` into `(Fin k → α) × α` via `Fin.snoc`. -/
def finSnocEquiv (α : Type*) (k : ℕ) : (Fin k → α) × α ≃ (Fin (k + 1) → α) where
  toFun p := Fin.snoc p.1 p.2
  invFun ω := (Fin.init ω, ω (Fin.last k))
  left_inv p := by simp [Fin.init_snoc, Fin.snoc_last]
  right_inv ω := Fin.snoc_init_self ω

/-- Evaluation of `finSnocEquiv` is `Fin.snoc`. -/
@[simp] theorem finSnocEquiv_apply (α : Type*) (k : ℕ) (p : (Fin k → α) × α) :
    finSnocEquiv α k p = Fin.snoc p.1 p.2 := by
  rfl

end PrefixHelpers

section PMWState

variable {D Q : Type*} [Fintype D] [Nonempty D]

/-- Recursive Hedge state from a most-recent-first history list of signed queries. -/
noncomputable def pmwStateOfList (q : Q → D → ℝ) (γ : ℝ) : List (SignedQuery Q) → D → ℝ
  | [] => fun _ ↦ 1 / Fintype.card D
  | s :: hist => hedgeUpdate γ (pmwStateOfList q γ hist) (evalSigned q s)

/-- Positivity of `pmwStateOfList`. -/
theorem pmwStateOfList_pos (q : Q → D → ℝ) (γ : ℝ) (hist : List (SignedQuery Q)) (d : D) :
    0 < pmwStateOfList q γ hist d := by
  induction hist generalizing d with
  | nil =>
    have hc : (0 : ℝ) < Fintype.card D := by exact_mod_cast Fintype.card_pos
    simp [pmwStateOfList, hc]
  | cons s hist ih =>
    rw [pmwStateOfList]
    exact hedgeUpdate_pos γ ih (evalSigned q s) d

/-- `pmwStateOfList` sums to `1`. -/
theorem sum_pmwStateOfList_eq_one (q : Q → D → ℝ) (γ : ℝ) (hist : List (SignedQuery Q)) :
    ∑ d : D, pmwStateOfList q γ hist d = 1 := by
  cases hist with
  | nil =>
    have hc : (Fintype.card D : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp [pmwStateOfList, hc]
  | cons s hist =>
    rw [pmwStateOfList]
    exact sum_hedgeUpdate_eq_one γ (pmwStateOfList_pos q γ hist) (evalSigned q s)

/-- Pre-update synthetic distribution `μ_t` at round `t : Fin J` of transcript `ω`. -/
noncomputable def pmwIterate (q : Q → D → ℝ) (γ : ℝ) {J : ℕ} (ω : Fin J → SignedQuery Q)
    (t : Fin J) : D → ℝ :=
  pmwStateOfList q γ (prefixList ω t.val t.isLt.le)

omit [Nonempty D] in
/-- Earlier iterates of `Fin.snoc ω₀ s` agree with iterates of `ω₀`. -/
theorem pmwIterate_snoc_castSucc (q : Q → D → ℝ) (γ : ℝ) {k : ℕ}
    (ω₀ : Fin k → SignedQuery Q) (s : SignedQuery Q) (t : Fin k) :
    pmwIterate q γ (Fin.snoc ω₀ s) t.castSucc = pmwIterate q γ ω₀ t := by
  simp only [pmwIterate, Fin.val_castSucc]
  rw [prefixList_snoc_of_le ω₀ s t.val t.isLt.le]

omit [Nonempty D] in
/-- The final iterate of `Fin.snoc ω₀ s` depends only on `ω₀`. -/
theorem pmwIterate_snoc_last (q : Q → D → ℝ) (γ : ℝ) {k : ℕ}
    (ω₀ : Fin k → SignedQuery Q) (s : SignedQuery Q) :
    pmwIterate q γ (Fin.snoc ω₀ s) (Fin.last k) =
      pmwStateOfList q γ (prefixList ω₀ k le_rfl) := by
  simp only [pmwIterate, Fin.val_last]
  rw [prefixList_snoc_of_le ω₀ s k le_rfl]

omit [Nonempty D] in
/-- Connection between `pmwStateOfList` along `prefixList` and `hedgeIterate`. -/
theorem pmwStateOfList_prefixList_eq_hedgeIterate (q : Q → D → ℝ) (γ : ℝ) {J : ℕ}
    (ω : Fin J → SignedQuery Q) (t : ℕ) (ht : t ≤ J) :
    pmwStateOfList q γ (prefixList ω t ht) =
      hedgeIterate γ (fun i ↦ if h : i < J then evalSigned q (ω ⟨i, h⟩) else 0) t := by
  induction t with
  | zero =>
    funext d
    simp [prefixList, pmwStateOfList, hedgeIterate_zero]
  | succ t ih =>
    funext d
    have htlt : t < J := ht
    simp only [prefixList, pmwStateOfList, hedgeIterate_succ]
    rw [ih (Nat.le_of_lt htlt), dite_eq_left htlt]

omit [Nonempty D] in
/-- Connection between `pmwIterate` and `hedgeIterate`. -/
theorem pmwIterate_eq_hedgeIterate (q : Q → D → ℝ) (γ : ℝ) {J : ℕ}
    (ω : Fin J → SignedQuery Q) (t : Fin J) :
    pmwIterate q γ ω t =
      hedgeIterate γ (fun i ↦ if h : i < J then evalSigned q (ω ⟨i, h⟩) else 0) t.val :=
  pmwStateOfList_prefixList_eq_hedgeIterate q γ ω t.val t.isLt.le

end PMWState

section PMWConstruction

variable {D Q : Type*} [Fintype D] [Fintype Q] [Nonempty Q]

/-- Single-round softmax selection probability (equation (3.4)). -/
noncomputable def pmwStepProb (q : Q → D → ℝ) (η : ℝ) (a : SignedQuery Q → ℝ)
    (μ : D → ℝ) (s : SignedQuery Q) : ℝ :=
  softmaxProb η (fun u ↦ a u - distEval μ (evalSigned q u)) s

/-- Single-round selection kernel as a `PMF`. -/
noncomputable def pmwStepPMF (q : Q → D → ℝ) (η : ℝ) (a : SignedQuery Q → ℝ)
    (μ : D → ℝ) : PMF (SignedQuery Q) :=
  softmaxPMF η (fun u ↦ a u - distEval μ (evalSigned q u))

/-- Positivity of `pmwStepProb`. -/
theorem pmwStepProb_pos (q : Q → D → ℝ) (η : ℝ) (a : SignedQuery Q → ℝ)
    (μ : D → ℝ) (s : SignedQuery Q) : 0 < pmwStepProb q η a μ s :=
  softmaxProb_pos _ _ _

/-- `pmwStepProb` sums to `1`. -/
theorem sum_pmwStepProb_eq_one (q : Q → D → ℝ) (η : ℝ) (a : SignedQuery Q → ℝ) (μ : D → ℝ) :
    ∑ s : SignedQuery Q, pmwStepProb q η a μ s = 1 :=
  sum_softmaxProb_eq_one _ _

/-- Negative log-likelihood difference for a single PMW step between targets `a` and `b`. -/
theorem neg_log_pmwStepProb_sub_eq (q : Q → D → ℝ) (η : ℝ) (a b : SignedQuery Q → ℝ)
    (μ : D → ℝ) (s : SignedQuery Q) :
    -Real.log (pmwStepProb q η a μ s) - (-Real.log (pmwStepProb q η b μ s)) =
      Real.log (∑ u : SignedQuery Q,
        pmwStepProb q η b μ u * Real.exp (η * (a u - b u))) - η * (a s - b s) := by
  have hshift : (fun u ↦ a u - distEval μ (evalSigned q u)) =
      (fun u ↦ (b u - distEval μ (evalSigned q u)) + (a u - b u)) := by
    funext u
    ring
  rw [pmwStepProb, pmwStepProb, hshift]
  exact neg_log_softmaxProb_sub_eq η (fun u ↦ b u - distEval μ (evalSigned q u))
    (fun u ↦ a u - b u) s

/-- Integer likelihood-ratio moment bound for a single PMW step when `a u - b u ∈ [-B, B]`. -/
theorem pmwStepProb_ratio_moment_le (q : Q → D → ℝ) (η : ℝ) (a b : SignedQuery Q → ℝ)
    (μ : D → ℝ) {B : ℝ} (hB : ∀ u, a u - b u ∈ Set.Icc (-B) B) (r : ℕ) :
    ∑ s : SignedQuery Q,
        pmwStepProb q η b μ s * (pmwStepProb q η a μ s / pmwStepProb q η b μ s) ^ r ≤
      Real.exp ((r : ℝ) ^ 2 * η ^ 2 * B ^ 2 / 2) := by
  have hshift : (fun u ↦ a u - distEval μ (evalSigned q u)) =
      (fun u ↦ (b u - distEval μ (evalSigned q u)) + (a u - b u)) := by
    funext u
    ring
  simp only [pmwStepProb]
  rw [hshift]
  exact softmaxProb_ratio_moment_le η (fun u ↦ b u - distEval μ (evalSigned q u))
    (fun u ↦ a u - b u) hB r

variable [Nonempty D]

/-- PMW transcript probability mass `p_a(ω)` over `Fin J → SignedQuery Q`. -/
noncomputable def pmwTranscriptMass (q : Q → D → ℝ) (γ η : ℝ) (a : SignedQuery Q → ℝ)
    {J : ℕ} (ω : Fin J → SignedQuery Q) : ℝ :=
  ∏ t : Fin J, pmwStepProb q η a (pmwIterate q γ ω t) (ω t)

omit [Nonempty D] in
/-- Positivity of `pmwTranscriptMass`. -/
theorem pmwTranscriptMass_pos (q : Q → D → ℝ) (γ η : ℝ) (a : SignedQuery Q → ℝ)
    {J : ℕ} (ω : Fin J → SignedQuery Q) : 0 < pmwTranscriptMass q γ η a ω :=
  Finset.prod_pos fun _ _ ↦ pmwStepProb_pos _ _ _ _ _

omit [Nonempty Q] [Nonempty D] in
/-- Base case `J = 0` of `pmwTranscriptMass`. -/
theorem pmwTranscriptMass_zero (q : Q → D → ℝ) (γ η : ℝ) (a : SignedQuery Q → ℝ)
    (ω : Fin 0 → SignedQuery Q) : pmwTranscriptMass q γ η a ω = 1 := by
  simp [pmwTranscriptMass]

omit [Nonempty Q] [Nonempty D] in
/-- Step factorization of `pmwTranscriptMass` under `Fin.snoc`. -/
theorem pmwTranscriptMass_snoc (q : Q → D → ℝ) (γ η : ℝ) (a : SignedQuery Q → ℝ)
    {k : ℕ} (ω₀ : Fin k → SignedQuery Q) (s : SignedQuery Q) :
    pmwTranscriptMass q γ η a (Fin.snoc ω₀ s) =
      pmwTranscriptMass q γ η a ω₀ *
        pmwStepProb q η a (pmwStateOfList q γ (prefixList ω₀ k le_rfl)) s := by
  rw [pmwTranscriptMass, Fin.prod_univ_castSucc]
  congr 1
  · rw [pmwTranscriptMass]
    refine Finset.prod_congr rfl fun t _ ↦ ?_
    simp only [pmwIterate, Fin.val_castSucc, Fin.snoc_castSucc]
    rw [prefixList_snoc_of_le ω₀ s t.val t.isLt.le]
  · simp only [pmwIterate, Fin.val_last, Fin.snoc_last]
    rw [prefixList_snoc_of_le ω₀ s k le_rfl]

omit [Nonempty D] in
/-- Total mass of `pmwTranscriptMass` is `1`. -/
theorem sum_pmwTranscriptMass_eq_one (q : Q → D → ℝ) (γ η : ℝ) (a : SignedQuery Q → ℝ) (J : ℕ) :
    ∑ ω : Fin J → SignedQuery Q, pmwTranscriptMass q γ η a ω = 1 := by
  induction J with
  | zero =>
    simp [pmwTranscriptMass_zero]
  | succ k ih =>
    rw [← Fintype.sum_equiv (finSnocEquiv (SignedQuery Q) k)
      (fun p ↦ pmwTranscriptMass q γ η a (Fin.snoc p.1 p.2))
      (fun ω ↦ pmwTranscriptMass q γ η a ω) (fun _ ↦ rfl)]
    rw [Fintype.sum_prod_type]
    simp_rw [pmwTranscriptMass_snoc, ← Finset.mul_sum, sum_pmwStepProb_eq_one, mul_one]
    exact ih

/-- The `J`-round PMW transcript law `P_a` as a `PMF`. -/
noncomputable def pmwTranscriptPMF (q : Q → D → ℝ) (γ η : ℝ) (a : SignedQuery Q → ℝ)
    (J : ℕ) : PMF (Fin J → SignedQuery Q) :=
  pmfOfReal (pmwTranscriptMass q γ η a) (fun ω ↦ (pmwTranscriptMass_pos q γ η a ω).le)
    (sum_pmwTranscriptMass_eq_one q γ η a J)

omit [Nonempty D] in
/-- Log-likelihood factorization `log p_a(ω) = ∑ t, log pmwStepProb(...)`. -/
theorem log_pmwTranscriptMass (q : Q → D → ℝ) (γ η : ℝ) (a : SignedQuery Q → ℝ)
    {J : ℕ} (ω : Fin J → SignedQuery Q) :
    Real.log (pmwTranscriptMass q γ η a ω) =
      ∑ t : Fin J, Real.log (pmwStepProb q η a (pmwIterate q γ ω t) (ω t)) := by
  rw [pmwTranscriptMass, Real.log_prod fun t _ ↦ (pmwStepProb_pos _ _ _ _ _).ne']

omit [Nonempty D] in
/-- Real-valued mass of `pmwTranscriptPMF`. -/
theorem pmwTranscriptPMF_apply_toReal (q : Q → D → ℝ) (γ η : ℝ) (a : SignedQuery Q → ℝ)
    {J : ℕ} (ω : Fin J → SignedQuery Q) :
    (pmwTranscriptPMF q γ η a J ω).toReal = pmwTranscriptMass q γ η a ω :=
  pmfOfReal_apply_toReal _ _ _ ω

omit [Nonempty D] in
/-- Expectation under `pmwTranscriptPMF` equals the weighted sum by `pmwTranscriptMass`. -/
theorem finiteExpect_pmwTranscriptPMF (q : Q → D → ℝ) (γ η : ℝ) (a : SignedQuery Q → ℝ)
    (J : ℕ) (G : (Fin J → SignedQuery Q) → ℝ) :
    finiteExpect (pmwTranscriptPMF q γ η a J) G =
      ∑ ω : Fin J → SignedQuery Q, pmwTranscriptMass q γ η a ω * G ω :=
  finiteExpect_pmfOfReal _ _ _ G

/-- Average pre-update synthetic distribution `μ̄(ω) = (1 / J) ∑_{t=0}^{J-1} μ_t` (equation (3.5)).
-/
noncomputable def pmwAvgDist (q : Q → D → ℝ) (γ : ℝ) {J : ℕ}
    (ω : Fin J → SignedQuery Q) (d : D) : ℝ :=
  (∑ t : Fin J, pmwIterate q γ ω t d) / J

/-- Decoded base answer `Ans(ω)_q = q(μ̄(ω))` (equation (3.5)). -/
noncomputable def pmwAnswer (q : Q → D → ℝ) (γ : ℝ) {J : ℕ}
    (ω : Fin J → SignedQuery Q) (i : Q) : ℝ :=
  distEval (pmwAvgDist q γ ω) (q i)

omit [Fintype Q] [Nonempty Q] [Nonempty D] in
/-- Linearity of `pmwAnswer`: `Ans(ω)_q = (1 / J) ∑_t q(μ_t)`. -/
theorem pmwAnswer_eq_avg (q : Q → D → ℝ) (γ : ℝ) {J : ℕ}
    (ω : Fin J → SignedQuery Q) (i : Q) :
    pmwAnswer q γ ω i = (∑ t : Fin J, distEval (pmwIterate q γ ω t) (q i)) / J := by
  simp only [pmwAnswer, distEval, pmwAvgDist, div_mul_eq_mul_div, ← Finset.sum_div,
    Finset.sum_mul]
  congr 1
  exact Finset.sum_comm

/-- Worst-coordinate decoding loss `ℓ_x(ω) = ‖Ans(ω) - F(x)‖_∞`. -/
@[expose] noncomputable def pmwError (q : Q → D → ℝ) (γ : ℝ) {n J : ℕ}
    (x : Fin n → D) (ω : Fin J → SignedQuery Q) : ℝ :=
  ‖pmwAnswer q γ ω - queryAnswers q x‖

omit [Nonempty Q] [Nonempty D] in
/-- Nonnegativity of `pmwError`. -/
theorem pmwError_nonneg (q : Q → D → ℝ) (γ : ℝ) {n J : ℕ}
    (x : Fin n → D) (ω : Fin J → SignedQuery Q) : 0 ≤ pmwError q γ x ω :=
  norm_nonneg _

/-- Quadratic privacy-loss scale `κ = 2 J η² / n²` (equation (3.6)). -/
@[expose] noncomputable def pmwKappa (J : ℕ) (η : ℝ) (n : ℕ) : ℝ :=
  2 * (J : ℝ) * η ^ 2 / (n : ℝ) ^ 2

/-- Zero rounds give `pmwKappa 0 η n = 0`. -/
theorem pmwKappa_zero (η : ℝ) (n : ℕ) : pmwKappa 0 η n = 0 := by
  simp [pmwKappa]

/-- One-round increment of `pmwKappa`. -/
theorem pmwKappa_succ (k : ℕ) (η : ℝ) (n : ℕ) :
    pmwKappa (k + 1) η n = pmwKappa k η n + 2 * η ^ 2 / (n : ℝ) ^ 2 := by
  rw [pmwKappa, pmwKappa]
  push_cast
  ring

/-- Positivity of `pmwKappa` for `J > 0`, `η > 0`, `n > 0`. -/
theorem pmwKappa_pos {J n : ℕ} (hJ : 0 < J) (hn : 0 < n) {η : ℝ} (hη : 0 < η) :
    0 < pmwKappa J η n := by
  have hJ' : (0 : ℝ) < J := by exact_mod_cast hJ
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [pmwKappa]
  positivity

/-- Monotonicity of `pmwKappa` in an upper bound on `J`. -/
theorem pmwKappa_le_of_rounds_le {J n : ℕ} {B η : ℝ} (hJ : (J : ℝ) ≤ B) :
    pmwKappa J η n ≤ 2 * B * η ^ 2 / (n : ℝ) ^ 2 := by
  rw [pmwKappa]
  gcongr

/-- Round-sum factorization `J * (2 η² R² / (m n²)) = pmwKappa J η n * R² / m`. -/
theorem mul_two_mul_sq_div_eq_pmwKappa (J n : ℕ) (η R m : ℝ) :
    (J : ℝ) * (2 * η ^ 2 * R ^ 2 / (m * (n : ℝ) ^ 2)) = pmwKappa J η n * R ^ 2 / m := by
  rw [pmwKappa]
  ring

/-- Common base PMW error bound `α_0 = log T / (γ J) + γ / 2 + 4 log(4k) / η`
(equation (3.12)). -/
@[expose] noncomputable def pmwAlpha0 (T k J : ℕ) (γ η : ℝ) : ℝ :=
  Real.log T / (γ * J) + γ / 2 + 4 * Real.log (4 * k) / η

/-- Upper-bound composition for the three additive terms of `pmwAlpha0`. -/
theorem pmwAlpha0_le_of_terms {T k J : ℕ} {γ η a b c : ℝ}
    (ha : Real.log T / (γ * J) ≤ a) (hb : γ / 2 ≤ b) (hc : 4 * Real.log (4 * k) / η ≤ c) :
    pmwAlpha0 T k J γ η ≤ a + b + c := by
  rw [pmwAlpha0]
  linarith

/-- Nonnegativity of `pmwAlpha0` when `T, k, J ≥ 1` and `γ, η > 0`. -/
theorem pmwAlpha0_nonneg {T k J : ℕ} (hT : 1 ≤ T) (hk : 1 ≤ k) {γ η : ℝ}
    (hγ : 0 < γ) (hη : 0 < η) : 0 ≤ pmwAlpha0 T k J γ η := by
  have hlogT : 0 ≤ Real.log T := Real.log_nonneg (by exact_mod_cast hT)
  have hlog4k : 0 ≤ Real.log (4 * k) := by
    refine Real.log_nonneg ?_
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  rw [pmwAlpha0]
  positivity

end PMWConstruction

section TranscriptRenyi

/-! ### Proposition 3.1 (`prop:transcript-renyi`): Transcript Rényi bound -/

variable {D Q : Type*} [Fintype D] [Nonempty D] [Fintype Q] [Nonempty Q]

omit [Nonempty D] in
/-- One-round likelihood-ratio bound between softmax steps at targets `a` and `b`. -/
private theorem pmwStepPMF_le_exp_mul (q : Q → D → ℝ) {η : ℝ} (hη : 0 ≤ η)
    (a b : SignedQuery Q → ℝ) (μ : D → ℝ) {Δ : ℝ}
    (hΔ : ∀ s, |a s - b s| ≤ Δ) (s : SignedQuery Q) :
    pmwStepPMF q η a μ s ≤ ENNReal.ofReal (Real.exp (2 * η * Δ)) * pmwStepPMF q η b μ s := by
  refine softmaxPMF_le_exp_mul hη (fun u ↦ ?_) s
  simpa only [sub_sub_sub_cancel_right] using hΔ u

omit [Nonempty D] in
/-- List-level adaptive composition of the PMW step kernel pushes forward to `pmwTranscriptPMF`. -/
private theorem adaptiveComposition_pmw_map_eq (q : Q → D → ℝ) (γ η : ℝ)
    (a : SignedQuery Q → ℝ) (s₀ : SignedQuery Q) (J : ℕ) :
    (Cslib.Privacy.adaptiveComposition
        (fun hist (_ : Unit) ↦ pmwStepPMF q η a (pmwStateOfList q γ hist)) J ()).map
        (listToFin s₀ J) =
      pmwTranscriptPMF q γ η a J := by
  classical
  ext ω
  rw [PMF.map_apply, pmwTranscriptPMF, pmfOfReal_apply]
  set Plist := Cslib.Privacy.adaptiveComposition
    (fun hist (_ : Unit) ↦ pmwStepPMF q η a (pmwStateOfList q γ hist)) J ()
  rw [tsum_eq_single (prefixList ω J le_rfl)]
  · rw [listToFin_prefixList, ite_eq_left rfl]
    change (Cslib.Privacy.adaptiveComposition
        (fun hist (_ : Unit) ↦ pmwStepPMF q η a (pmwStateOfList q γ hist)) J ()
        (prefixList ω J le_rfl)) = ENNReal.ofReal (pmwTranscriptMass q γ η a ω)
    induction J with
    | zero =>
      simp [Cslib.Privacy.adaptiveComposition_zero, prefixList, pmwTranscriptMass_zero]
    | succ k ih =>
      have hdecomp : ω = Fin.snoc (Fin.init ω) (ω (Fin.last k)) := (Fin.snoc_init_self ω).symm
      rw [hdecomp, prefixList_snoc_succ, pmwTranscriptMass_snoc,
        Cslib.Privacy.adaptiveComposition_succ, PMF.bind_apply]
      have houter : ∀ hist : List (SignedQuery Q), hist ≠ prefixList (Fin.init ω) k le_rfl →
          Cslib.Privacy.adaptiveComposition
              (fun h (_ : Unit) ↦ pmwStepPMF q η a (pmwStateOfList q γ h)) k () hist *
            ((pmwStepPMF q η a (pmwStateOfList q γ hist)).bind fun r ↦
              PMF.pure (r :: hist)) (ω (Fin.last k) :: prefixList (Fin.init ω) k le_rfl) = 0 := by
        intro hist hne
        have hinner : ((pmwStepPMF q η a (pmwStateOfList q γ hist)).bind fun r ↦
            PMF.pure (r :: hist)) (ω (Fin.last k) :: prefixList (Fin.init ω) k le_rfl) = 0 := by
          rw [PMF.bind_apply, tsum_eq_zero_iff]
          intro r
          have hcons : ω (Fin.last k) :: prefixList (Fin.init ω) k le_rfl ≠ r :: hist := by
            intro h
            exact hne (List.cons.inj h).2.symm
          simp [PMF.pure_apply, hcons]
        rw [hinner, mul_zero]
      rw [tsum_eq_single (prefixList (Fin.init ω) k le_rfl) houter, ih (Fin.init ω),
        PMF.bind_apply]
      have hinner_single : ∀ r : SignedQuery Q, r ≠ ω (Fin.last k) →
          pmwStepPMF q η a (pmwStateOfList q γ (prefixList (Fin.init ω) k le_rfl)) r *
            PMF.pure (r :: prefixList (Fin.init ω) k le_rfl)
              (ω (Fin.last k) :: prefixList (Fin.init ω) k le_rfl) = 0 := by
        intro r hr
        have hcons : ω (Fin.last k) :: prefixList (Fin.init ω) k le_rfl ≠
            r :: prefixList (Fin.init ω) k le_rfl := by
          intro h
          exact hr (List.cons.inj h).1.symm
        simp [PMF.pure_apply, hcons]
      rw [tsum_eq_single (ω (Fin.last k)) hinner_single, PMF.pure_apply_self, mul_one,
        pmwStepPMF, softmaxPMF_apply,
        ← ENNReal.ofReal_mul (pmwTranscriptMass_pos q γ η a (Fin.init ω)).le]
      rfl
  · intro hist hne
    split_ifs with heq
    · by_contra hpos
      have hmem : hist ∈ Plist.support := hpos
      have hlen : hist.length = J :=
        Cslib.Privacy.length_of_mem_support_adaptiveComposition _ J () hmem
      have hback : prefixList ω J le_rfl = hist := by
        rw [heq]
        exact prefixList_listToFin s₀ J hist hlen
      exact hne hback.symm
    · rfl

omit [Nonempty D] in
/-- **Proposition 3.1 (`prop:transcript-renyi`)**: for all targets `a, b` and every `r > 1`,
`D_r(P_a ‖ P_b) ≤ 4 r κ d_*(a, b)²`. -/
theorem pmw_transcript_renyiDiv_le {n J : ℕ} (hn : 0 < n)
    (q : Q → D → ℝ) (γ : ℝ) {η r : ℝ} (hη : 0 ≤ η) (hr : 1 < r)
    (a b : SignedQuery Q → ℝ) :
    Cslib.Probability.PMF.renyiDiv r (pmwTranscriptPMF q γ η a J) (pmwTranscriptPMF q γ η b J) ≤
      ENNReal.ofReal (4 * r * pmwKappa J η n * targetDist n a b ^ 2) := by
  obtain ⟨q₀⟩ := ‹Nonempty Q›
  let s₀ : SignedQuery Q := (q₀, true)
  rw [← adaptiveComposition_pmw_map_eq q γ η a s₀ J,
    ← adaptiveComposition_pmw_map_eq q γ η b s₀ J]
  set Δ : ℝ := 2 * targetDist n a b / n
  have hΔ_ab : ∀ s, |a s - b s| ≤ Δ := fun s ↦ abs_sub_le_two_mul_targetDist_div hn a b s
  have hΔ_ba : ∀ s, |b s - a s| ≤ Δ := fun s ↦ by
    rw [abs_sub_comm]
    exact hΔ_ab s
  refine (Cslib.Probability.PMF.renyiDiv_map_le hr _ _ _).trans ?_
  refine (bounded_lr_adaptiveComposition_renyiDiv_le
    (fun hist ↦ pmwStepPMF q η a (pmwStateOfList q γ hist))
    (fun hist ↦ pmwStepPMF q η b (pmwStateOfList q γ hist))
    J hr (a := 2 * η * Δ)
    (fun hist _ s ↦ pmwStepPMF_le_exp_mul q hη a b _ hΔ_ab s)
    (fun hist _ s ↦ pmwStepPMF_le_exp_mul q hη b a _ hΔ_ba s)).trans_eq ?_
  congr 1
  rw [pmwKappa]
  dsimp only [Δ]
  have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp
  ring

end TranscriptRenyi

section RobustUtility

/-! ### Proposition 3.2 (`prop:robust-utility`): Second-moment utility and robustness -/

variable {D Q : Type*} [Fintype D] [Nonempty D] [Fintype Q] [Nonempty Q]

omit [Nonempty D] in
/-- Tower-property expectation of a function of `(μ_t, ω_t)` at round `t : Fin J`. -/
theorem sum_pmwTranscriptMass_round (q : Q → D → ℝ) (γ η : ℝ) (a : SignedQuery Q → ℝ)
    {J : ℕ} (t : Fin J) (g : (D → ℝ) → SignedQuery Q → ℝ) :
    ∑ ω : Fin J → SignedQuery Q,
        pmwTranscriptMass q γ η a ω * g (pmwIterate q γ ω t) (ω t) =
      ∑ ω₀ : Fin t.val → SignedQuery Q, pmwTranscriptMass q γ η a ω₀ *
        ∑ s : SignedQuery Q,
          pmwStepProb q η a (pmwStateOfList q γ (prefixList ω₀ t.val le_rfl)) s *
            g (pmwStateOfList q γ (prefixList ω₀ t.val le_rfl)) s := by
  induction J with
  | zero => exact Fin.elim0 t
  | succ k ih =>
    rw [← Fintype.sum_equiv (finSnocEquiv (SignedQuery Q) k)
      (fun p ↦ pmwTranscriptMass q γ η a (finSnocEquiv (SignedQuery Q) k p) *
        g (pmwIterate q γ (finSnocEquiv (SignedQuery Q) k p) t)
          (finSnocEquiv (SignedQuery Q) k p t))
      (fun ω ↦ pmwTranscriptMass q γ η a ω * g (pmwIterate q γ ω t) (ω t)) (fun _ ↦ rfl)]
    rw [Fintype.sum_prod_type]
    refine Fin.lastCases ?_ ?_ t
    · refine Finset.sum_congr rfl fun ω₀ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      change pmwTranscriptMass q γ η a (Fin.snoc ω₀ s) *
          g (pmwIterate q γ (Fin.snoc ω₀ s) (Fin.last k))
            (Fin.snoc (α := fun _ ↦ SignedQuery Q) ω₀ s (Fin.last k)) = _
      simp only [pmwTranscriptMass_snoc, pmwIterate, Fin.val_last, Fin.snoc_last]
      rw [prefixList_snoc_of_le ω₀ s k le_rfl, mul_assoc]
    · intro t'
      have hbody : ∀ (ω₀ : Fin k → SignedQuery Q) (s : SignedQuery Q),
          pmwTranscriptMass q γ η a (finSnocEquiv (SignedQuery Q) k (ω₀, s)) *
              g (pmwIterate q γ (finSnocEquiv (SignedQuery Q) k (ω₀, s)) t'.castSucc)
                (finSnocEquiv (SignedQuery Q) k (ω₀, s) t'.castSucc) =
            (pmwTranscriptMass q γ η a ω₀ * g (pmwIterate q γ ω₀ t') (ω₀ t')) *
              pmwStepProb q η a (pmwStateOfList q γ (prefixList ω₀ k le_rfl)) s := by
        intro ω₀ s
        change pmwTranscriptMass q γ η a (Fin.snoc ω₀ s) *
            g (pmwIterate q γ (Fin.snoc ω₀ s) t'.castSucc)
              (Fin.snoc (α := fun _ ↦ SignedQuery Q) ω₀ s t'.castSucc) = _
        simp only [pmwTranscriptMass_snoc, pmwIterate, Fin.val_castSucc, Fin.snoc_castSucc]
        rw [prefixList_snoc_of_le ω₀ s t'.val t'.isLt.le]
        ring
      simp_rw [hbody, ← Finset.mul_sum, sum_pmwStepProb_eq_one, mul_one]
      exact ih t'

/-- Selection gap `G_t(ω) = max_s D_t(s) - D_t(ω_t)` at round `t` (equation (3.8)). -/
noncomputable def pmwRoundGap (q : Q → D → ℝ) (γ : ℝ) (a : SignedQuery Q → ℝ)
    {J : ℕ} (ω : Fin J → SignedQuery Q) (t : Fin J) : ℝ :=
  softmaxGap (fun u ↦ a u - distEval (pmwIterate q γ ω t) (evalSigned q u)) (ω t)

omit [Nonempty D] in
/-- Second moment of a single round's selection gap is at most `(4 log(4k) / η)²`. -/
theorem pmwRoundGap_sq_expect_le (q : Q → D → ℝ) (γ : ℝ) {η : ℝ} (hη : 0 < η)
    (a : SignedQuery Q → ℝ) {J : ℕ} (t : Fin J) :
    ∑ ω : Fin J → SignedQuery Q,
        pmwTranscriptMass q γ η a ω * pmwRoundGap q γ a ω t ^ 2 ≤
      (4 * Real.log (4 * Fintype.card Q) / η) ^ 2 := by
  have hcard : (2 * Fintype.card (SignedQuery Q) : ℝ) = 4 * Fintype.card Q := by
    simp [SignedQuery]
    ring
  have hQ1 : (1 : ℝ) ≤ Fintype.card Q := by exact_mod_cast Fintype.card_pos (α := Q)
  have hlog4k : 0 ≤ Real.log (4 * Fintype.card Q) := Real.log_nonneg (by linarith)
  have hround := sum_pmwTranscriptMass_round q γ η a t
    (fun μ s ↦ softmaxGap (fun u ↦ a u - distEval μ (evalSigned q u)) s ^ 2)
  change ∑ ω, pmwTranscriptMass q γ η a ω *
      softmaxGap (fun u ↦ a u - distEval (pmwIterate q γ ω t) (evalSigned q u)) (ω t) ^ 2 ≤ _
  rw [hround]
  have hinner : ∀ μ : D → ℝ,
      ∑ s : SignedQuery Q, pmwStepProb q η a μ s *
          softmaxGap (fun u ↦ a u - distEval μ (evalSigned q u)) s ^ 2 ≤
        (4 * Real.log (4 * Fintype.card Q) / η) ^ 2 := by
    intro μ
    have hl2 := softmax_gap_l2_le hη (fun u ↦ a u - distEval μ (evalSigned q u))
    rw [hcard, finiteL2Norm_le_iff _ _ (by positivity)] at hl2
    simpa only [pmwStepProb, softmaxPMF_apply_toReal] using hl2
  calc ∑ ω₀ : Fin t.val → SignedQuery Q, pmwTranscriptMass q γ η a ω₀ *
          ∑ s : SignedQuery Q,
            pmwStepProb q η a (pmwStateOfList q γ (prefixList ω₀ t.val le_rfl)) s *
              softmaxGap (fun u ↦ a u - distEval
                (pmwStateOfList q γ (prefixList ω₀ t.val le_rfl)) (evalSigned q u)) s ^ 2
      ≤ ∑ ω₀ : Fin t.val → SignedQuery Q, pmwTranscriptMass q γ η a ω₀ *
          (4 * Real.log (4 * Fintype.card Q) / η) ^ 2 :=
        Finset.sum_le_sum fun ω₀ _ ↦ mul_le_mul_of_nonneg_left
          (hinner _) (pmwTranscriptMass_pos q γ η a ω₀).le
    _ = (4 * Real.log (4 * Fintype.card Q) / η) ^ 2 := by
        rw [← Finset.sum_mul, sum_pmwTranscriptMass_eq_one, one_mul]

/-- Pointwise decoding-error bound in terms of Hedge regret and average selection gap
(equations (3.11) and proof of Proposition 3.2). -/
theorem pmwError_le_avg_gap {n J : ℕ} (hn : 0 < n) (hJ : 0 < J)
    {q : Q → D → ℝ} (hq : ∀ i d, q i d ∈ Set.Icc (-1 : ℝ) 1)
    {γ : ℝ} (hγ : 0 < γ) (x : Fin n → D) {a : SignedQuery Q → ℝ} (ha : IsAdmissibleTarget a)
    (ω : Fin J → SignedQuery Q) :
    pmwError q γ x ω ≤
      Real.log (Fintype.card D) / (γ * J) + γ / 2 +
        4 * targetDist n a (datasetTarget q x) / n +
        (∑ t : Fin J, pmwRoundGap q γ a ω t) / J := by
  have hJ_pos : (0 : ℝ) < J := by exact_mod_cast hJ
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  set Δ : ℝ := 2 * targetDist n a (datasetTarget q x) / n
  have hΔ : ∀ s, |a s - datasetTarget q x s| ≤ Δ := fun s ↦
    abs_sub_le_two_mul_targetDist_div hn a (datasetTarget q x) s
  let sSeq : ℕ → D → ℝ := fun t ↦ if h : t < J then evalSigned q (ω ⟨t, h⟩) else 0
  have hsSeq : ∀ t < J, ∀ d, sSeq t d ∈ Set.Icc (-1 : ℝ) 1 := by
    intro t ht d
    simp only [sSeq, ht, ↓reduceDIte]
    exact evalSigned_mem_Icc hq (ω ⟨t, ht⟩) d
  have hhedge := hedge_regret_le hγ J sSeq hsSeq (empiricalDist x)
    (empiricalDist_nonneg x) (sum_empiricalDist_eq_one hn x)
  have hhedge_fin : ∑ t : Fin J,
      (datasetTarget q x (ω t) - distEval (pmwIterate q γ ω t) (evalSigned q (ω t))) ≤
      Real.log (Fintype.card D) / γ + γ * J / 2 := by
    have heq : ∑ t ∈ Finset.range J,
        (∑ d, empiricalDist x d * sSeq t d - ∑ d, hedgeIterate γ sSeq t d * sSeq t d) =
        ∑ t : Fin J,
          (datasetTarget q x (ω t) - distEval (pmwIterate q γ ω t) (evalSigned q (ω t))) := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      have hst : sSeq t.val = evalSigned q (ω t) := by
        simp [sSeq, t.isLt]
      have hiter : hedgeIterate γ sSeq t.val = pmwIterate q γ ω t := by
        rw [pmwIterate, pmwStateOfList_prefixList_eq_hedgeIterate q γ ω t.val t.isLt.le]
      rw [hst, hiter]
      have hemp : ∑ d, empiricalDist x d * evalSigned q (ω t) d = datasetTarget q x (ω t) :=
        distEval_empiricalDist x (evalSigned q (ω t))
      rw [hemp]
      rfl
    linarith
  have havg_D : (∑ t : Fin J,
      (a (ω t) - distEval (pmwIterate q γ ω t) (evalSigned q (ω t)))) / J ≤
      Real.log (Fintype.card D) / (γ * J) + γ / 2 + Δ := by
    have hstep : ∑ t : Fin J, (a (ω t) - distEval (pmwIterate q γ ω t) (evalSigned q (ω t))) ≤
        ∑ t : Fin J,
          (datasetTarget q x (ω t) - distEval (pmwIterate q γ ω t) (evalSigned q (ω t)) + Δ) :=
      Finset.sum_le_sum fun t _ ↦ by linarith [(abs_le.mp (hΔ (ω t))).2]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hstep
    rw [div_le_iff₀ hJ_pos]
    have h1 : (Real.log (Fintype.card D) / (γ * J) + γ / 2 + Δ) * J =
        Real.log (Fintype.card D) / γ + γ * J / 2 + J * Δ := by
      field_simp
    linarith
  have havg_Dstar : (∑ t : Fin J,
      Finset.univ.sup' Finset.univ_nonempty
        (fun u ↦ a u - distEval (pmwIterate q γ ω t) (evalSigned q u))) / J ≤
      Real.log (Fintype.card D) / (γ * J) + γ / 2 + Δ +
        (∑ t : Fin J, pmwRoundGap q γ a ω t) / J := by
    have hsplit : ∑ t : Fin J,
        Finset.univ.sup' Finset.univ_nonempty
          (fun u ↦ a u - distEval (pmwIterate q γ ω t) (evalSigned q u)) =
        (∑ t : Fin J, (a (ω t) - distEval (pmwIterate q γ ω t) (evalSigned q (ω t)))) +
        ∑ t : Fin J, pmwRoundGap q γ a ω t := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      exact (add_softmaxGap
        (fun u ↦ a u - distEval (pmwIterate q γ ω t) (evalSigned q u)) (ω t)).symm
    rw [hsplit, add_div]
    linarith
  have hcoord : ∀ s : SignedQuery Q, a s - distEval (pmwAvgDist q γ ω) (evalSigned q s) ≤
      (∑ t : Fin J,
        Finset.univ.sup' Finset.univ_nonempty
          (fun u ↦ a u - distEval (pmwIterate q γ ω t) (evalSigned q u))) / J := by
    intro s
    have havg_eq : a s - distEval (pmwAvgDist q γ ω) (evalSigned q s) =
        (∑ t : Fin J, (a s - distEval (pmwIterate q γ ω t) (evalSigned q s))) / J := by
      have hlin : distEval (pmwAvgDist q γ ω) (evalSigned q s) =
          (∑ t : Fin J, distEval (pmwIterate q γ ω t) (evalSigned q s)) / J := by
        simp only [distEval, pmwAvgDist, div_mul_eq_mul_div, ← Finset.sum_div, Finset.sum_mul]
        congr 1
        exact Finset.sum_comm
      rw [hlin, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, sub_div, mul_div_cancel_left₀ _ hJ_pos.ne']
    rw [havg_eq]
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun t _ ↦ ?_) hJ_pos.le
    exact Finset.le_sup' (fun u ↦ a u - distEval (pmwIterate q γ ω t) (evalSigned q u))
      (Finset.mem_univ s)
  rw [pmwError, pi_norm_eq_sup'_abs]
  refine Finset.sup'_le _ _ fun i _ ↦ ?_
  change |pmwAnswer q γ ω i - queryAnswers q x i| ≤ _
  have hpos_i := hcoord (i, true)
  have hneg_i := hcoord (i, false)
  have hneg_eq : a (i, false) - distEval (pmwAvgDist q γ ω) (evalSigned q (i, false)) =
      -(a (i, true) - distEval (pmwAvgDist q γ ω) (evalSigned q (i, true))) := by
    have ha_i : a (i, false) = -a (i, true) := by
      simpa [negSigned] using ha (i, true)
    have hdist_i : distEval (pmwAvgDist q γ ω) (evalSigned q (i, false)) =
        -distEval (pmwAvgDist q γ ω) (evalSigned q (i, true)) := by
      simpa [negSigned] using distEval_negSigned q (pmwAvgDist q γ ω) (i, true)
    linarith
  have hans_eq : distEval (pmwAvgDist q γ ω) (evalSigned q (i, true)) = pmwAnswer q γ ω i := by
    simp [pmwAnswer, distEval]
  have habs_a : |pmwAnswer q γ ω i - a (i, true)| ≤
      (∑ t : Fin J,
        Finset.univ.sup' Finset.univ_nonempty
          (fun u ↦ a u - distEval (pmwIterate q γ ω t) (evalSigned q u))) / J := by
    rw [abs_le]
    constructor <;> linarith
  have htri : |pmwAnswer q γ ω i - queryAnswers q x i| ≤
      |pmwAnswer q γ ω i - a (i, true)| + |a (i, true) - datasetTarget q x (i, true)| := by
    rw [datasetTarget_true]
    exact abs_sub_le _ _ _
  have h2Δ : 2 * Δ = 4 * targetDist n a (datasetTarget q x) / n := by
    dsimp only [Δ]
    ring
  linarith [hΔ (i, true)]

/-- **Proposition 3.2 (`prop:robust-utility`)**: second-moment PMW decoding error under an
arbitrary admissible target `a` (equation (3.9)). -/
theorem pmw_robust_utility_l2_le {n J : ℕ} (hn : 0 < n) (hJ : 0 < J)
    {q : Q → D → ℝ} (hq : ∀ i d, q i d ∈ Set.Icc (-1 : ℝ) 1)
    {γ η : ℝ} (hγ : 0 < γ) (hη : 0 < η)
    (x : Fin n → D) {a : SignedQuery Q → ℝ} (ha : IsAdmissibleTarget a) :
    finiteL2Norm (pmwTranscriptPMF q γ η a J) (pmwError q γ x) ≤
      Real.log (Fintype.card D) / (γ * J) + γ / 2 +
        4 * Real.log (4 * Fintype.card Q) / η +
        4 * targetDist n a (datasetTarget q x) / n := by
  have hJ_pos : (0 : ℝ) < J := by exact_mod_cast hJ
  have hD1 : (1 : ℝ) ≤ Fintype.card D := by exact_mod_cast Fintype.card_pos (α := D)
  have hQ1 : (1 : ℝ) ≤ Fintype.card Q := by exact_mod_cast Fintype.card_pos (α := Q)
  set C : ℝ := Real.log (Fintype.card D) / (γ * J) + γ / 2 +
    4 * targetDist n a (datasetTarget q x) / n
  have hC_nn : 0 ≤ C := by
    have hlogD : 0 ≤ Real.log (Fintype.card D) := Real.log_nonneg hD1
    have hdist : 0 ≤ targetDist n a (datasetTarget q x) := targetDist_nonneg _ _ _
    positivity
  let G : (Fin J → SignedQuery Q) → ℝ := fun ω ↦ (∑ t : Fin J, pmwRoundGap q γ a ω t) / J
  have hG_nn : ∀ ω, 0 ≤ G ω := fun ω ↦
    div_nonneg (Finset.sum_nonneg fun t _ ↦ softmaxGap_nonneg _ _) hJ_pos.le
  have hG_l2 : finiteL2Norm (pmwTranscriptPMF q γ η a J) G ≤
      4 * Real.log (4 * Fintype.card Q) / η := by
    have hlog4k : 0 ≤ Real.log (4 * Fintype.card Q) := Real.log_nonneg (by linarith)
    rw [finiteL2Norm_le_iff _ _ (by positivity)]
    have : Nonempty (Fin J) := ⟨⟨0, hJ⟩⟩
    calc ∑ ω, (pmwTranscriptPMF q γ η a J ω).toReal * G ω ^ 2
        ≤ ∑ ω, (pmwTranscriptPMF q γ η a J ω).toReal *
            ((∑ t : Fin J, pmwRoundGap q γ a ω t ^ 2) / J) := by
          refine Finset.sum_le_sum fun ω _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          simpa only [G, Fintype.card_fin] using sq_avg_le_avg_sq (fun t : Fin J ↦
            pmwRoundGap q γ a ω t)
      _ = (∑ t : Fin J, ∑ ω, pmwTranscriptMass q γ η a ω * pmwRoundGap q γ a ω t ^ 2) / J := by
          simp_rw [pmwTranscriptPMF_apply_toReal, mul_div_assoc', ← Finset.sum_div,
            Finset.mul_sum]
          rw [Finset.sum_comm]
      _ ≤ (∑ _t : Fin J, (4 * Real.log (4 * Fintype.card Q) / η) ^ 2) / J :=
          div_le_div_of_nonneg_right
            (Finset.sum_le_sum fun t _ ↦ pmwRoundGap_sq_expect_le q γ hη a t) hJ_pos.le
      _ = (4 * Real.log (4 * Fintype.card Q) / η) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            mul_div_cancel_left₀ _ hJ_pos.ne']
  have hmono : finiteL2Norm (pmwTranscriptPMF q γ η a J) (pmwError q γ x) ≤
      finiteL2Norm (pmwTranscriptPMF q γ η a J) (fun ω ↦ C + G ω) :=
    finiteL2Norm_mono _ (pmwError_nonneg q γ x) (pmwError_le_avg_gap hn hJ hq hγ x ha)
  have hadd := finiteL2Norm_add_const_le (pmwTranscriptPMF q γ η a J) hC_nn hG_nn
  have hrearr : C + 4 * Real.log (4 * Fintype.card Q) / η =
      Real.log (Fintype.card D) / (γ * J) + γ / 2 +
        4 * Real.log (4 * Fintype.card Q) / η +
        4 * targetDist n a (datasetTarget q x) / n := by
    dsimp only [C]
    ring
  linarith

/-- Center `L_2` base utility bound `‖ℓ_x‖_{L_2(P_{a(x)})} ≤ α_0` (equation (3.13), left). -/
theorem pmw_center_l2_le {n J : ℕ} (hn : 0 < n) (hJ : 0 < J)
    {q : Q → D → ℝ} (hq : ∀ i d, q i d ∈ Set.Icc (-1 : ℝ) 1)
    {γ η : ℝ} (hγ : 0 < γ) (hη : 0 < η) (x : Fin n → D) :
    finiteL2Norm (pmwTranscriptPMF q γ η (datasetTarget q x) J) (pmwError q γ x) ≤
      pmwAlpha0 (Fintype.card D) (Fintype.card Q) J γ η := by
  have h := pmw_robust_utility_l2_le hn hJ hq hγ hη x (isAdmissibleTarget_datasetTarget q x)
  simpa only [pmwAlpha0, targetDist_self, mul_zero, zero_div, add_zero] using h

/-- Surrogate expected-error bound `𝔼_{P_a}[ℓ_x] ≤ α_0 + 4 d_*(a, a(x)) / n`
(equation (3.13), right). -/
theorem pmw_surrogate_expect_le {n J : ℕ} (hn : 0 < n) (hJ : 0 < J)
    {q : Q → D → ℝ} (hq : ∀ i d, q i d ∈ Set.Icc (-1 : ℝ) 1)
    {γ η : ℝ} (hγ : 0 < γ) (hη : 0 < η)
    (x : Fin n → D) {a : SignedQuery Q → ℝ} (ha : IsAdmissibleTarget a) :
    finiteExpect (pmwTranscriptPMF q γ η a J) (pmwError q γ x) ≤
      pmwAlpha0 (Fintype.card D) (Fintype.card Q) J γ η +
        4 * targetDist n a (datasetTarget q x) / n := by
  refine (finiteExpect_le_finiteL2Norm _ (pmwError_nonneg q γ x)).trans ?_
  simpa only [pmwAlpha0] using pmw_robust_utility_l2_le hn hJ hq hγ hη x ha

end RobustUtility

end Papers.arxiv_2607_20418

end
