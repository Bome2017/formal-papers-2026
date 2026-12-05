module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chinonso Onah, Kristel Michielsen,
   "Polynomial Time Quantum Approximation Schemes for Constrained Optimisation",
   arXiv:2608.01121 (v1), https://arxiv.org/abs/2608.01121v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_01121.Defs
public import Papers.arxiv_2608_01121.Repair
public import Papers.arxiv_2608_01121.SamplingAndNPHQ
public import PaperLib.Computability.Complexity.BPP
public import PaperLib.Computability.Complexity.KarpReduction.Basic
public import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Quantum--Classical Separation and Classical Structural Oracle Limits (`arXiv:2608.01121v1`)

This module formalizes the complexity-theoretic separation between the hybrid `CE--QAOA`/`NP-HQ`
pipeline and purely classical "sample + Hungarian" baselines, together with the impossibility
results for structural classical oracle models `(A)--(C)`:

1. **Success amplification into canonical `Computability.InBPP`**: computable tape slicing
   (`sliceBoolList`), bounded repetition amplification (`amplifiedTrialVerifier`), polynomial-time
   repetition counts (`polyTime_rep_count`), and one-sided inverse-polynomial amplification into
   `Computability.InBPP` (`bpp_amplify_one_sided_inverse_poly`).
2. **Classical "sample + Hungarian" baseline and quantum--classical gap**:
   `ClassicalTrialHitSpec`, reduction of promise-family search into `Computability.InBPP`
   (`promise_search_inBPP_of_classical_sampler`), collapse of `NP` into `BPP` under 3-SAT promise
   reductions (`npSubsetBPP_of_promise_reduction`), and the two-sided quantum--classical gap
   `thm_qc_gap` combining classical impossibility under `¬ Computability.NPSubsetBPP` with the
   low-noise `NP-HQ` hit and shot bounds from `SamplingAndNPHQ`.
3. **Structural classical oracle models `(A)--(C)`**: exact
   cardinalities for unconstrained bit-matrices (`UnconstrainedSampleMat`, `2 ^ (n * n)`),
   row-one-hot matrices (`RowOneHotSampleMat`, `n ^ n`), and permutation matrices (`PermSampleMat`,
   `n !`), uniform permutation failure against inverse-polynomial thresholds
   (`uniformPerm_fixedOpt_prob_eq_inv_factorial`, `uniformPerm_finset_prob_lt_inv_poly`), and the
   oracle-assisted impossibility theorem `thm_no_classical_sampler`.

## Main declarations

- `sliceBoolList`, `computableInPolyTime_sliceBoolList`, `amplifiedTrialVerifier`,
  `computableInPolyTime_amplifiedTrialVerifier`, `polyTime_rep_count`,
  `bpp_amplify_one_sided_inverse_poly`: one-sided inverse-polynomial amplification into
  `Computability.InBPP`.
- `ClassicalTrialHitSpec`, `ClassicalTrialHitSpec.of_hungarianRepair`,
  `promise_search_inBPP_of_classical_sampler`, `npSubsetBPP_of_promise_reduction`, `thm_qc_gap`:
  classical baseline specification and quantum--classical separation.
- `UnconstrainedSampleMat`, `card_unconstrainedSampleMat`, `RowOneHotSampleMat`,
  `rowOneHotEquiv`, `card_rowOneHotSampleMat`, `PermSampleMat`, `permSampleMatEquiv`,
  `card_permSampleMat`, `OracleModelKind`, `uniformPermDist`,
  `uniformPerm_fixedOpt_prob_eq_inv_factorial`, `OracleClassicalSamplerSpec`,
  `thm_no_classical_sampler`: structural oracle models `(A)--(C)` and impossibility theorem.

## Source correspondence

- `main.tex` (`arXiv:2608.01121v1`):
  - `\label{ssec:qc-separation}`, `\label{thm:qc-gap}`: Section 1 and Section 2.
  - `\label{ssec:classical-limits}`, `\label{thm:no-classical-sampler}`: Section 3.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_01121

open Computability ProbabilityTheory MeasureTheory Matrix

/-! ### Section 1: Success Amplification into Canonical `Computability.InBPP` -/

section Amplification

/-- Extract a length-`len` Boolean slice from `L` starting at `offset`, padded with `false`. -/
def sliceBoolList (L : List Bool) (offset len : ℕ) : List Bool :=
  (List.range len).map (fun i ↦ L.getD (offset + i) false)

/-- Definitional unfolding of `sliceBoolList`. -/
lemma sliceBoolList_def (L : List Bool) (offset len : ℕ) :
    sliceBoolList L offset len = (List.range len).map (fun i ↦ L.getD (offset + i) false) := by
  rfl

/-- Length of `sliceBoolList L offset len` is `len`. -/
@[simp]
lemma length_sliceBoolList (L : List Bool) (offset len : ℕ) :
    (sliceBoolList L offset len).length = len := by
  simp [sliceBoolList]

/-- Slicing `List.ofFn c` at an in-bounds window `[offset, offset + len)` yields the corresponding
`List.ofFn` restriction. -/
lemma sliceBoolList_ofFn {M offset len : ℕ} (h : offset + len ≤ M) (c : Fin M → Bool) :
    sliceBoolList (List.ofFn c) offset len =
      List.ofFn (fun i : Fin len ↦ c ⟨offset + i.1, by omega⟩) := by
  refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
  simp only [length_sliceBoolList] at hi
  have him : offset + i < M := by omega
  simp [sliceBoolList, List.getD_eq_getElem?_getD, him]

/-- Boolean list slicing `(L, offset, len) ↦ sliceBoolList L offset len` is computable in
polynomial time. -/
theorem computableInPolyTime_sliceBoolList :
    ComputableInPolyTime
      (encodeProdList (encodeProdList (id : List Bool → List Bool) unaryUnit) unaryUnit)
      (id : List Bool → List Bool)
      (fun p ↦ sliceBoolList p.1.1 p.1.2 p.2) := by
  let enc0 := encodeProdList (encodeProdList (id : List Bool → List Bool) unaryUnit) unaryUnit
  have hp1 : ComputableInPolyTime enc0 (encodeProdList (id : List Bool → List Bool) unaryUnit)
      (fun p : (List Bool × ℕ) × ℕ ↦ p.1) :=
    computableInPolyTime_fst _ unaryUnit
  have hL : ComputableInPolyTime enc0 (id : List Bool → List Bool)
      (fun p : (List Bool × ℕ) × ℕ ↦ p.1.1) :=
    hp1.comp (computableInPolyTime_fst (id : List Bool → List Bool) unaryUnit)
  have hoff : ComputableInPolyTime enc0 unaryUnit (fun p : (List Bool × ℕ) × ℕ ↦ p.1.2) :=
    hp1.comp (computableInPolyTime_snd (id : List Bool → List Bool) unaryUnit)
  have hbound : ComputableInPolyTime enc0 unaryUnit (fun p : (List Bool × ℕ) × ℕ ↦ p.2) :=
    computableInPolyTime_snd _ unaryUnit
  let enc1 := encodeProdList enc0 unaryUnit
  have hIdx : ComputableInPolyTime enc1 unaryUnit
      (fun q : ((List Bool × ℕ) × ℕ) × ℕ ↦ q.1.1.2 + q.2) :=
    (((computableInPolyTime_fst enc0 unaryUnit).comp hoff).prodMk
      (computableInPolyTime_snd enc0 unaryUnit)).comp computableInPolyTime_add_unary
  have hGet : ComputableInPolyTime enc1 encodeBool
      (fun q : ((List Bool × ℕ) × ℕ) × ℕ ↦ q.1.1.1.getD (q.1.1.2 + q.2) false) :=
    (((computableInPolyTime_fst enc0 unaryUnit).comp hL).prodMk hIdx).comp
      computableInPolyTime_list_getD
  exact (hbound.build_bool_list hGet).of_eq fun p ↦ rfl

/-- Amplified Boolean verifier executing `T p.1` independent slices of length `m p.1` from coin
tape `p.2` and accepting iff at least one slice causes `trial` to accept. -/
def amplifiedTrialVerifier {α : Type} (T m : α → ℕ) (trial : α × List Bool → Bool) :
    α × List Bool → Bool :=
  fun p ↦ (List.range (T p.1)).any (fun t ↦ trial (p.1, sliceBoolList p.2 (t * m p.1) (m p.1)))

/-- Definitional unfolding of `amplifiedTrialVerifier`. -/
lemma amplifiedTrialVerifier_def {α : Type} (T m : α → ℕ) (trial : α × List Bool → Bool) :
    amplifiedTrialVerifier T m trial =
      fun p ↦ (List.range (T p.1)).any
        (fun t ↦ trial (p.1, sliceBoolList p.2 (t * m p.1) (m p.1))) := by
  rfl

/-- Pointwise evaluation of `amplifiedTrialVerifier`. -/
@[simp]
lemma amplifiedTrialVerifier_apply {α : Type} (T m : α → ℕ) (trial : α × List Bool → Bool)
    (p : α × List Bool) :
    amplifiedTrialVerifier T m trial p =
      (List.range (T p.1)).any
        (fun t ↦ trial (p.1, sliceBoolList p.2 (t * m p.1) (m p.1))) := by
  rfl

/-- Acceptance equivalence for `amplifiedTrialVerifier`. -/
lemma amplifiedTrialVerifier_eq_true_iff {α : Type} {T m : α → ℕ}
    {trial : α × List Bool → Bool} {p : α × List Bool} :
    amplifiedTrialVerifier T m trial p = true ↔
      ∃ t < T p.1, trial (p.1, sliceBoolList p.2 (t * m p.1) (m p.1)) = true := by
  simp [amplifiedTrialVerifier, List.any_eq_true, List.mem_range]

/-- Explicit `decide` form of `amplifiedTrialVerifier`. -/
lemma amplifiedTrialVerifier_eq_decide {α : Type} (T m : α → ℕ)
    (trial : α × List Bool → Bool) (p : α × List Bool) :
    amplifiedTrialVerifier T m trial p =
      decide (∃ t < T p.1, trial (p.1, sliceBoolList p.2 (t * m p.1) (m p.1)) = true) := by
  by_cases h : amplifiedTrialVerifier T m trial p = true
  · have ht := amplifiedTrialVerifier_eq_true_iff.mp h
    rw [h, decide_eq_true ht]
  · have hf : amplifiedTrialVerifier T m trial p = false := Bool.eq_false_iff.mpr h
    have hnot : ¬ ∃ t < T p.1, trial (p.1, sliceBoolList p.2 (t * m p.1) (m p.1)) = true := by
      intro hex
      exact h (amplifiedTrialVerifier_eq_true_iff.mpr hex)
    rw [hf, decide_eq_false hnot]

/-- Polynomial-time computability of `amplifiedTrialVerifier`. -/
theorem computableInPolyTime_amplifiedTrialVerifier {α αΓ : Type} {ea : α → List αΓ}
    {T m : α → ℕ} {trial : α × List Bool → Bool}
    (hT : ComputableInPolyTime ea unaryUnit T)
    (hm : ComputableInPolyTime ea unaryUnit m)
    (htrial : ComputableInPolyTime (encodeProdList ea (id : List Bool → List Bool))
      encodeBool trial) :
    ComputableInPolyTime (encodeProdList ea (id : List Bool → List Bool)) encodeBool
      (amplifiedTrialVerifier T m trial) := by
  rcases computableInPolyTime_iff.mp hT with ⟨MT⟩
  let _ := MT.tm.Γk₀Fin
  let _ : Fintype αΓ := Fintype.ofEquiv _ MT.inputAlphabet
  let enc := encodeProdList ea (id : List Bool → List Bool)
  have hBound : ComputableInPolyTime enc unaryUnit (fun p : α × List Bool ↦ T p.1) :=
    (computableInPolyTime_fst ea (id : List Bool → List Bool)).comp hT
  let encStep := encodeProdList enc unaryUnit
  have hx : ComputableInPolyTime encStep ea (fun q : (α × List Bool) × ℕ ↦ q.1.1) :=
    (computableInPolyTime_fst enc unaryUnit).comp
      (computableInPolyTime_fst ea (id : List Bool → List Bool))
  have hL : ComputableInPolyTime encStep (id : List Bool → List Bool)
      (fun q : (α × List Bool) × ℕ ↦ q.1.2) :=
    (computableInPolyTime_fst enc unaryUnit).comp
      (computableInPolyTime_snd ea (id : List Bool → List Bool))
  have ht : ComputableInPolyTime encStep unaryUnit (fun q : (α × List Bool) × ℕ ↦ q.2) :=
    computableInPolyTime_snd enc unaryUnit
  have hmStep : ComputableInPolyTime encStep unaryUnit
      (fun q : (α × List Bool) × ℕ ↦ m q.1.1) :=
    hx.comp hm
  have hOff : ComputableInPolyTime encStep unaryUnit
      (fun q : (α × List Bool) × ℕ ↦ q.2 * m q.1.1) :=
    (ht.prodMk hmStep).comp computableInPolyTime_mul_unary
  have hSlice : ComputableInPolyTime encStep (id : List Bool → List Bool)
      (fun q : (α × List Bool) × ℕ ↦ sliceBoolList q.1.2 (q.2 * m q.1.1) (m q.1.1)) :=
    ((hL.prodMk hOff).prodMk hmStep).comp computableInPolyTime_sliceBoolList
  have hPred : ComputableInPolyTime encStep encodeBool
      (fun q : (α × List Bool) × ℕ ↦
        trial (q.1.1, sliceBoolList q.1.2 (q.2 * m q.1.1) (m q.1.1))) :=
    (hx.prodMk hSlice).comp htrial
  exact hBound.exists_lt hPred

/-- Polynomial-time computability of the repetition count `x ↦ C_rep * (n x + 1) ^ k` when `n`
is computable in unary polynomial time. -/
theorem polyTime_rep_count {α αΓ : Type} {ea : α → List αΓ} {n : α → ℕ}
    (hn : ComputableInPolyTime ea unaryUnit n) (C_rep k : ℕ) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ C_rep * (n x + 1) ^ k) := by
  rcases computableInPolyTime_iff.mp hn with ⟨Mn⟩
  let _ := Mn.tm.Γk₀Fin
  let _ : Fintype αΓ := Fintype.ofEquiv _ Mn.inputAlphabet
  have hpow : ∀ j : ℕ, ComputableInPolyTime ea unaryUnit (fun x ↦ (n x + 1) ^ j) := by
    intro j
    induction j with
    | zero =>
        simpa using computableInPolyTime_const ea unaryUnit 1
    | succ j ih =>
        have hsucc : ComputableInPolyTime ea unaryUnit (fun x ↦ n x + 1) :=
          hn.comp computableInPolyTime_succ_unary
        exact (ih.prodMk hsucc).comp computableInPolyTime_mul_unary
  exact ((computableInPolyTime_const ea unaryUnit C_rep).prodMk (hpow k)).comp
    computableInPolyTime_mul_unary

/-- Explicit polynomial-evaluation bound for `C_rep * (n x + 1) ^ k` given `n x ≤ p_size.eval
len`. -/
lemma rep_count_le_poly_eval {n len C_rep k : ℕ} {p_size : Polynomial ℕ}
    (hle : n ≤ p_size.eval len) :
    C_rep * (n + 1) ^ k ≤
      (Polynomial.C C_rep * (p_size + Polynomial.C 1) ^ k).eval len := by
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add]
  exact Nat.mul_le_mul_left C_rep (Nat.pow_le_pow_left (Nat.add_le_add_right hle 1) k)

private def splitPrefixEquiv {M K : ℕ} (hKM : K ≤ M) :
    (Fin M → Bool) ≃ (Fin K → Bool) × (Fin (M - K) → Bool) where
  toFun c := (fun k ↦ c ⟨k.1, lt_of_lt_of_le k.2 hKM⟩, fun j ↦ c ⟨K + j.1, by omega⟩)
  invFun pq k := if h : k.1 < K then pq.1 ⟨k.1, h⟩ else pq.2 ⟨k.1 - K, by omega⟩
  left_inv c := by
    ext k
    by_cases h : k.1 < K
    · simp [h]
    · simp only [h, ↓reduceDIte]
      congr 1
      exact Fin.ext (by dsimp only; omega)
  right_inv pq := by
    rcases pq with ⟨p, q⟩
    ext i
    · simp [i.2]
    · have hnot : ¬ (K + i.1 < K) := by omega
      simp only [hnot, ↓reduceDIte]
      congr 1
      exact Fin.ext (by dsimp only; omega)

private def blockBoolEquiv (T m : ℕ) : (Fin (T * m) → Bool) ≃ (Fin T → Fin m → Bool) where
  toFun b t i := b ⟨t.1 * m + i.1, by nlinarith [t.2, i.2]⟩
  invFun f k :=
    have hm : 0 < m := Nat.pos_of_ne_zero fun h0 ↦ by
      rw [h0, mul_zero] at k
      exact Fin.elim0 k
    f ⟨k.1 / m, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq k.2 (mul_comm T m))⟩
      ⟨k.1 % m, Nat.mod_lt _ hm⟩
  left_inv b := by
    ext k
    dsimp only
    congr 1
    exact Fin.ext (Nat.div_add_mod' k.1 m)
  right_inv f := by
    ext t i
    dsimp only
    have hm : 0 < m := lt_of_le_of_lt (Nat.zero_le _) i.2
    have hdiv : (t.1 * m + i.1) / m = t.1 := by
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt i.2,
        Nat.zero_add]
    have hmod : (t.1 * m + i.1) % m = i.1 := by
      rw [Nat.mul_comm t.1 m, Nat.mul_add_mod, Nat.mod_eq_of_lt i.2]
    exact congrArg₂ f (Fin.ext hdiv) (Fin.ext hmod)

private lemma real_exp_neg_two_le_one_fifth : Real.exp (-2 : ℝ) ≤ 1 / 5 := by
  have hsum := Real.sum_le_exp_of_nonneg (x := (2 : ℝ)) (by norm_num) 3
  have hval : (∑ i ∈ Finset.range 3, (2 : ℝ) ^ i / (Nat.factorial i : ℝ)) = 5 := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  rw [hval] at hsum
  rw [Real.exp_neg]
  exact inv_le_of_inv_le₀ (by norm_num) (by linarith)

/-- **One-sided inverse-polynomial amplification into `Computability.InBPP`:**
if a polynomial-time verifier `trial` accepts with zero false positives on `x ∉ L` and satisfies
`2 * 2^m ≤ T x * |acceptCoins(x)|` on `x ∈ L` for a polynomial-time repetition count `T`, then
repeating `trial` `T x` times on disjoint `m`-bit slices puts `L ∈ Computability.InBPP ea`. -/
theorem bpp_amplify_one_sided_inverse_poly {α αΓ : Type} {ea : α → List αΓ} {L : Set α}
    (T : α → ℕ) (r : Polynomial ℕ) (trial : α × List Bool → Bool)
    (hT : ComputableInPolyTime ea unaryUnit T)
    (htrial : ComputableInPolyTime (encodeProdList ea (id : List Bool → List Bool))
      encodeBool trial)
    (hsound : ∀ x, x ∉ L → ∀ c : Fin (r.eval (ea x).length) → Bool,
      trial (x, List.ofFn c) = false)
    (hcomp : ∀ x, x ∈ L →
      2 * ((2 ^ (r.eval (ea x).length) : ℕ) : ℝ) ≤
        (T x : ℝ) * ((acceptCoinFinset trial x (r.eval (ea x).length)).card : ℝ)) :
    InBPP ea L := by
  rcases computableInPolyTime_iff.mp hT with ⟨MT⟩
  let _ := MT.tm.Γk₀Fin
  let _ : Fintype αΓ := Fintype.ofEquiv _ MT.inputAlphabet
  obtain ⟨B_T, hB_T⟩ := hT.exists_output_length_poly
  have hT_le : ∀ x : α, T x ≤ B_T.eval (ea x).length := fun x ↦ by
    simpa [length_unaryUnit] using hB_T x
  let m : α → ℕ := fun x ↦ r.eval (ea x).length
  have hm_poly : ComputableInPolyTime ea unaryUnit m :=
    computableInPolyTime_evalPoly_unary ea r
  let V : α × List Bool → Bool := amplifiedTrialVerifier T m trial
  have hV_poly : ComputableInPolyTime (encodeProdList ea (id : List Bool → List Bool))
      encodeBool V :=
    computableInPolyTime_amplifiedTrialVerifier hT hm_poly htrial
  let R : Polynomial ℕ := B_T * r
  refine inBPP_iff.mpr ⟨R, V, hV_poly, fun x ↦ ?_⟩
  dsimp only
  set M := R.eval (ea x).length
  set mx := m x
  have hKM : T x * mx ≤ M := by
    dsimp only [M, R, mx, m]
    rw [Polynomial.eval_mul]
    exact Nat.mul_le_mul_right _ (hT_le x)
  refine ⟨fun hxL ↦ ?_, fun hxNotL ↦ ?_⟩
  · set a := (acceptCoinFinset trial x mx).card
    set N := 2 ^ mx
    have ha_le_N : a ≤ N := by
      calc a ≤ (Finset.univ : Finset (Fin mx → Bool)).card := Finset.card_filter_le _ _
        _ = 2 ^ mx := by simp [Fintype.card_bool]
    have hcomp_x := hcomp x hxL
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    have h2T : 2 ≤ T x := by
      have hmul : (2 * N : ℝ) ≤ (T x : ℝ) * (N : ℝ) := by
        calc (2 * N : ℝ) = 2 * ((2 ^ mx : ℕ) : ℝ) := by dsimp only [N]
          _ ≤ (T x : ℝ) * (a : ℝ) := hcomp_x
          _ ≤ (T x : ℝ) * (N : ℝ) :=
              mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ha_le_N) (Nat.cast_nonneg _)
      have h2_le : (2 : ℝ) ≤ (T x : ℝ) := by nlinarith
      exact_mod_cast h2_le
    have hT_pos : (0 : ℝ) < (T x : ℝ) := by
      have : (0 : ℕ) < T x := by omega
      exact Nat.cast_pos.mpr this
    let badCoins : Finset (Fin M → Bool) :=
      Finset.univ.filter (fun c : Fin M → Bool ↦ V (x, List.ofFn c) = false)
    let badSingle : Finset (Fin mx → Bool) :=
      Finset.univ.filter (fun b : Fin mx → Bool ↦ trial (x, List.ofFn b) = false)
    have hbadSingle_card : badSingle.card = N - a := by
      have hdisj : Disjoint (acceptCoinFinset trial x mx) badSingle := by
        rw [Finset.disjoint_left]
        intro b hb1 hb2
        rw [mem_acceptCoinFinset] at hb1
        rw [Finset.mem_filter] at hb2
        simp [hb1] at hb2
      have hunion : acceptCoinFinset trial x mx ∪ badSingle = Finset.univ := by
        ext b
        simp only [Finset.mem_union, mem_acceptCoinFinset, Finset.mem_filter,
          Finset.mem_univ, true_and, iff_true, badSingle]
        cases trial (x, List.ofFn b) <;> simp
      have hsum := Finset.card_union_of_disjoint hdisj
      rw [hunion, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] at hsum
      dsimp only [a, N]
      omega
    let totalEquiv :
        (Fin M → Bool) ≃ (Fin (T x) → Fin mx → Bool) × (Fin (M - T x * mx) → Bool) :=
      (splitPrefixEquiv hKM).trans (Equiv.prodCongr (blockBoolEquiv (T x) mx) (Equiv.refl _))
    have hslice_eq : ∀ (c : Fin M → Bool) (t : Fin (T x)),
        sliceBoolList (List.ofFn c) (t.1 * mx) mx =
          List.ofFn ((totalEquiv c).1 t) := fun c t ↦ by
      have hbd : t.1 * mx + mx ≤ M := by
        have ht1 : t.1 + 1 ≤ T x := t.2
        have htm : (t.1 + 1) * mx ≤ T x * mx := Nat.mul_le_mul_right mx ht1
        linarith [Nat.add_one_mul t.1 mx]
      rw [sliceBoolList_ofFn hbd c]
      congr 1
    have hbad_mem_iff : ∀ c : Fin M → Bool,
        c ∈ badCoins ↔ (∀ t : Fin (T x), (totalEquiv c).1 t ∈ badSingle) := fun c ↦ by
      simp only [badCoins, badSingle, Finset.mem_filter, Finset.mem_univ, true_and, V]
      constructor
      · intro hV t
        have hnot : ¬ ∃ s < T x,
            trial (x, sliceBoolList (List.ofFn c) (s * m x) (m x)) = true := by
          intro hex
          have ht := amplifiedTrialVerifier_eq_true_iff (T := T) (m := m)
            (trial := trial) (p := (x, List.ofFn c)).mpr hex
          rw [ht] at hV
          cases hV
        have hnt : ¬ trial (x, sliceBoolList (List.ofFn c) (t.1 * mx) mx) = true :=
          fun htr ↦ hnot ⟨t.1, t.2, htr⟩
        rw [hslice_eq c t] at hnt
        exact Bool.eq_false_iff.mpr hnt
      · intro hall
        by_contra hne
        have ht : amplifiedTrialVerifier T m trial (x, List.ofFn c) = true :=
          Bool.eq_true_of_not_eq_false hne
        rcases amplifiedTrialVerifier_eq_true_iff.mp ht with ⟨s, hs, htr⟩
        have hf := hall ⟨s, hs⟩
        rw [← hslice_eq c ⟨s, hs⟩] at hf
        exact Bool.noConfusion (hf.symm.trans htr)
    let badProd : Finset ((Fin (T x) → Fin mx → Bool) × (Fin (M - T x * mx) → Bool)) :=
      (Fintype.piFinset (fun _ : Fin (T x) ↦ badSingle)) ×ˢ Finset.univ
    have hbij : badCoins.card = badProd.card := by
      refine Finset.card_bij (fun c _ ↦ totalEquiv c) ?_ ?_ ?_
      · intro c hc
        rw [hbad_mem_iff] at hc
        exact Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr hc, Finset.mem_univ _⟩
      · intro c₁ _ c₂ _ heq
        exact totalEquiv.injective heq
      · intro pq hpq
        rcases Finset.mem_product.mp hpq with ⟨hp, _⟩
        refine ⟨totalEquiv.symm pq, ?_, totalEquiv.apply_symm_apply pq⟩
        rw [hbad_mem_iff, totalEquiv.apply_symm_apply]
        exact Fintype.mem_piFinset.mp hp
    have hbadCoins_card : badCoins.card = (N - a) ^ (T x) * 2 ^ (M - T x * mx) := by
      rw [hbij, Finset.card_product, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, hbadSingle_card, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_bool]
    have hpowM : 2 ^ M = N ^ (T x) * 2 ^ (M - T x * mx) := by
      dsimp only [N]
      rw [← pow_mul, mul_comm mx (T x), ← pow_add, Nat.add_sub_cancel' hKM]
    have hratio : ((badCoins.card : ℝ) / (2 : ℝ) ^ M) = (1 - (a : ℝ) / (N : ℝ)) ^ (T x) := by
      have h2pow_pos : (0 : ℝ) < (2 : ℝ) ^ (M - T x * mx) := by positivity
      have hNpow_pos : (0 : ℝ) < (N : ℝ) ^ (T x) := by positivity
      rw [hbadCoins_card]
      have hpowM_real : (2 : ℝ) ^ M = (N : ℝ) ^ (T x) * (2 : ℝ) ^ (M - T x * mx) := by
        exact_mod_cast hpowM
      rw [hpowM_real]
      push_cast [ha_le_N]
      rw [mul_div_mul_right _ _ h2pow_pos.ne', ← div_pow]
      congr 1
      field_simp [hN_pos.ne']
    have hbase_le : 1 - (a : ℝ) / (N : ℝ) ≤ 1 - 2 / (T x : ℝ) := by
      have hdiv_le : 2 / (T x : ℝ) ≤ (a : ℝ) / (N : ℝ) := by
        rw [div_le_div_iff₀ hT_pos hN_pos]
        simpa [N, mul_comm] using hcomp_x
      linarith
    have hbase_nn : 0 ≤ 1 - (a : ℝ) / (N : ℝ) := by
      have haN : (a : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hN_pos).mpr (Nat.cast_le.mpr ha_le_N)
      linarith
    have hprob_le : ((badCoins.card : ℝ) / (2 : ℝ) ^ M) ≤ (1 : ℝ) / 3 := by
      rw [hratio]
      have hpow1 : (1 - (a : ℝ) / (N : ℝ)) ^ (T x) ≤ (1 - 2 / (T x : ℝ)) ^ (T x) :=
        pow_le_pow_left₀ hbase_nn hbase_le (T x)
      have hpow2 : (1 - 2 / (T x : ℝ)) ^ (T x) ≤ (Real.exp (-2 / (T x : ℝ))) ^ (T x) := by
        have hexp1 : 1 - 2 / (T x : ℝ) ≤ Real.exp (-2 / (T x : ℝ)) := by
          simpa [neg_div] using Real.one_sub_le_exp_neg (2 / (T x : ℝ))
        have hnonneg : 0 ≤ 1 - 2 / (T x : ℝ) := by
          have h2T' : (2 : ℝ) ≤ (T x : ℝ) := by exact_mod_cast h2T
          have hdiv1 : 2 / (T x : ℝ) ≤ 1 := (div_le_one hT_pos).mpr h2T'
          linarith
        exact pow_le_pow_left₀ hnonneg hexp1 (T x)
      have hexp_eq : (Real.exp (-2 / (T x : ℝ))) ^ (T x) = Real.exp (-2 : ℝ) := by
        rw [← Real.exp_nat_mul]
        congr 1
        field_simp [hT_pos.ne']
      exact hpow1.trans (hpow2.trans (hexp_eq ▸ real_exp_neg_two_le_one_fifth.trans (by norm_num)))
    have hbad_bound : 3 * badCoins.card ≤ 2 ^ M := by
      have h2M_pos : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
      have hreal : (3 : ℝ) * (badCoins.card : ℝ) ≤ (2 : ℝ) ^ M := by
        have hmul := (div_le_iff₀ h2M_pos).mp hprob_le
        linarith
      exact_mod_cast hreal
    have hpart : (acceptCoinFinset V x M).card + badCoins.card = 2 ^ M := by
      have hdisj : Disjoint (acceptCoinFinset V x M) badCoins := by
        rw [Finset.disjoint_left]
        intro c hc1 hc2
        rw [mem_acceptCoinFinset] at hc1
        rw [Finset.mem_filter] at hc2
        simp [hc1] at hc2
      have hunion : acceptCoinFinset V x M ∪ badCoins = Finset.univ := by
        ext c
        simp only [Finset.mem_union, mem_acceptCoinFinset, Finset.mem_filter,
          Finset.mem_univ, true_and, iff_true, badCoins]
        cases V (x, List.ofFn c) <;> simp
      have hsum := Finset.card_union_of_disjoint hdisj
      rw [hunion, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] at hsum
      exact hsum.symm
    omega
  · have hemp : acceptCoinFinset V x M = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro c hc
      rw [mem_acceptCoinFinset] at hc
      rcases amplifiedTrialVerifier_eq_true_iff.mp hc with ⟨t, ht, htr⟩
      have hbd : t * mx + mx ≤ M := by
        have ht1 : t + 1 ≤ T x := ht
        have htm : (t + 1) * mx ≤ T x * mx := Nat.mul_le_mul_right mx ht1
        linarith [Nat.add_one_mul t mx]
      rw [sliceBoolList_ofFn hbd c] at htr
      have hf := hsound x hxNotL (fun i : Fin mx ↦ c ⟨t * mx + i.1, by omega⟩)
      exact Bool.noConfusion (hf.symm.trans htr)
    simp [hemp]

end Amplification

/-! ### Section 2: Classical "Sample + Hungarian" Baseline and `thm:qc-gap` -/

section QuantumClassicalGap

open scoped ComplexOrder

/-- Classical randomized polynomial-time "sample + Hungarian" trial verifier over a constrained
minimization family `F` with promise subset `K_prom` and threshold `threshold`: using `r.eval
(ea I).length` random bits, `trial` rejects every instance
`I ∈ K_prom` whose optimal cost exceeds `threshold I`, and accepts with probability
`Ω((F.size I + 1) ^ (-k))` whenever `I ∈ K_prom` satisfies `F.optCost I ≤ threshold I`. -/
structure ClassicalTrialHitSpec {ι αΓ : Type} [Finite αΓ]
    (F : ConstrainedMinFamily ι) (ea : ι → List αΓ)
    (threshold : ι → ℝ) (K_prom : Set ι) where
  /-- Coin-count polynomial `r` in input encoding length. -/
  r : Polynomial ℕ
  /-- Deterministic polynomial-time trial verifier checking a candidate sample. -/
  trial : ι × List Bool → Bool
  /-- Polynomial-time computability of `trial`. -/
  trial_polyTime :
    ComputableInPolyTime (encodeProdList ea (id : List Bool → List Bool)) encodeBool trial
  /-- Positive constant factor in the inverse-polynomial hit probability lower bound. -/
  c : ℝ
  /-- Positivity of `c`. -/
  c_pos : 0 < c
  /-- Polynomial exponent `k ≥ 0` in `(F.size I + 1) ^ (-k)`. -/
  k : ℕ
  /-- Zero false positives on instances in `K_prom` with `F.optCost I > threshold I`. -/
  sound_of_above_threshold :
    ∀ I ∈ K_prom, threshold I < F.optCost I →
      ∀ coins : Fin (r.eval (ea I).length) → Bool, trial (I, List.ofFn coins) = false
  /-- Inverse-polynomial optimal-hit mass on instances in `K_prom` with
  `F.optCost I ≤ threshold I`. -/
  hit_prob_ge :
    ∀ I ∈ K_prom, F.optCost I ≤ threshold I →
      c * ((F.size I : ℝ) + 1) ^ (-(k : ℝ)) ≤
        ((acceptCoinFinset trial I (r.eval (ea I).length)).card : ℝ) /
          (2 : ℝ) ^ (r.eval (ea I).length)

/-- Construct a `ClassicalTrialHitSpec` directly from a polynomial-time verifier that outputs
feasible Hungarian-repaired permutation candidates (`hungarianRepairPerm`) satisfying
`F.cost I cand ≤ threshold I` on acceptance. -/
def ClassicalTrialHitSpec.of_hungarianRepair {ι αΓ : Type} [Finite αΓ]
    (F : ConstrainedMinFamily ι) (ea : ι → List αΓ)
    (threshold : ι → ℝ) (K_prom : Set ι)
    (r : Polynomial ℕ)
    (rawSample : ∀ I, (Fin (r.eval (ea I).length) → Bool) →
      Matrix (Fin (F.size I)) (Fin (F.size I)) Bool)
    (candOfPerm : ∀ I, Equiv.Perm (Fin (F.size I)) → F.Cand I)
    (hcand_feas : ∀ I σ, candOfPerm I σ ∈ F.feasible I)
    (trial : ι × List Bool → Bool)
    (htrial : ComputableInPolyTime (encodeProdList ea (id : List Bool → List Bool))
      encodeBool trial)
    (hsound_repair : ∀ I ∈ K_prom, ∀ coins : Fin (r.eval (ea I).length) → Bool,
      trial (I, List.ofFn coins) = true →
      F.cost I (candOfPerm I (hungarianRepairPerm (rawSample I coins))) ≤ threshold I)
    (c : ℝ) (hc : 0 < c) (k : ℕ)
    (hhit : ∀ I ∈ K_prom, F.optCost I ≤ threshold I →
      c * ((F.size I : ℝ) + 1) ^ (-(k : ℝ)) ≤
        ((acceptCoinFinset trial I (r.eval (ea I).length)).card : ℝ) /
          (2 : ℝ) ^ (r.eval (ea I).length)) :
    ClassicalTrialHitSpec F ea threshold K_prom where
  r := r
  trial := trial
  trial_polyTime := htrial
  c := c
  c_pos := hc
  k := k
  sound_of_above_threshold I hK hgt coins := by
    by_contra hne
    have ht : trial (I, List.ofFn coins) = true := Bool.eq_true_of_not_eq_false hne
    have hle := hsound_repair I hK coins ht
    have hopt_le : F.optCost I ≤
        F.cost I (candOfPerm I (hungarianRepairPerm (rawSample I coins))) := by
      rw [ConstrainedMinFamily.optCost_def]
      exact Finset.inf'_le (F.cost I) (hcand_feas I _)
    linarith
  hit_prob_ge := hhit

/-- Non-vacuity witness: on a trivial unit-family with constant zero cost, `ClassicalTrialHitSpec`
is constructively inhabited via `hungarianRepair`. -/
theorem nonempty_classicalTrialHitSpec_unit :
    let F : ConstrainedMinFamily Unit :=
      { Cand := fun _ ↦ Equiv.Perm (Fin 1)
        fintypeCand := fun _ ↦ inferInstance
        feasible := fun _ ↦ Finset.univ
        feasible_nonempty := fun _ ↦ ⟨1, Finset.mem_univ _⟩
        cost := fun _ _ ↦ 0
        cost_nonneg := fun _ _ _ ↦ le_rfl
        size := fun _ ↦ 1 }
    Nonempty (ClassicalTrialHitSpec F (fun _ ↦ ([] : List Bool)) (fun _ ↦ 0) Set.univ) := by
  intro F
  refine ⟨ClassicalTrialHitSpec.of_hungarianRepair F (fun _ ↦ ([] : List Bool)) (fun _ ↦ 0)
    Set.univ 0 (fun _ _ ↦ permBoolMatrix 1) (fun _ σ ↦ σ) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ ↦ true) (computableInPolyTime_const _ encodeBool true)
    (fun _ _ _ _ ↦ le_rfl) 1 one_pos 0 ?_⟩
  intro I _ _
  rcases I with ⟨⟩
  have huniv : acceptCoinFinset (fun _ : Unit × List Bool ↦ true) () 0 = Finset.univ := by
    rw [acceptCoinFinset_def]
    simp only [Finset.filter_true]
  rw [Polynomial.eval_zero, huniv, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_bool]
  dsimp only [F]
  norm_num

/-- **Promise-search reduction into `Computability.InBPP`:**
if `S : ClassicalTrialHitSpec F ea threshold K_prom` witnesses a polynomial-time classical
`Ω(n^{-k})` optimal-hit sampler, `K_prom` is decidable in polynomial time, and `F.size` is
computable in unary polynomial time, then the promise decision language
`{I : ι | I ∈ K_prom ∧ F.optCost I ≤ threshold I}` belongs to `Computability.InBPP ea`. -/
theorem promise_search_inBPP_of_classical_sampler {ι αΓ : Type} [Finite αΓ]
    {F : ConstrainedMinFamily ι} {ea : ι → List αΓ}
    {threshold : ι → ℝ} {K_prom : Set ι}
    (S : ClassicalTrialHitSpec F ea threshold K_prom)
    (d_K : ι → Bool) (hd_K_poly : ComputableInPolyTime ea encodeBool d_K)
    (hd_K_spec : ∀ I, d_K I = true ↔ I ∈ K_prom)
    (hsize : ComputableInPolyTime ea unaryUnit F.size) :
    InBPP ea {I : ι | I ∈ K_prom ∧ F.optCost I ≤ threshold I} := by
  let trialGated : ι × List Bool → Bool := fun p ↦ d_K p.1 && S.trial p
  have htrialGated_poly :
      ComputableInPolyTime (encodeProdList ea (id : List Bool → List Bool)) encodeBool trialGated :=
    ((computableInPolyTime_fst ea (id : List Bool → List Bool)).comp hd_K_poly).and
      S.trial_polyTime
  let C_rep : ℕ := Nat.ceil (2 / S.c)
  let T : ι → ℕ := fun I ↦ C_rep * (F.size I + 1) ^ S.k
  have hT_poly : ComputableInPolyTime ea unaryUnit T := polyTime_rep_count hsize C_rep S.k
  refine bpp_amplify_one_sided_inverse_poly T S.r trialGated hT_poly htrialGated_poly ?_ ?_
  · intro I hnot c
    by_cases hK : I ∈ K_prom
    · have hgt : threshold I < F.optCost I := by
        by_contra hle
        exact hnot ⟨hK, not_lt.mp hle⟩
      have hf := S.sound_of_above_threshold I hK hgt c
      simp [trialGated, hf]
    · have hd_false : d_K I = false := Bool.eq_false_iff.mpr (mt (hd_K_spec I).mp hK)
      simp [trialGated, hd_false]
  · intro I ⟨hK, hopt⟩
    have hd_true : d_K I = true := (hd_K_spec I).mpr hK
    have haccept_eq :
        acceptCoinFinset trialGated I (S.r.eval (ea I).length) =
          acceptCoinFinset S.trial I (S.r.eval (ea I).length) := by
      ext c
      simp [trialGated, hd_true]
    rw [haccept_eq]
    set m := S.r.eval (ea I).length
    have hhit := S.hit_prob_ge I hK hopt
    have hbase_pos : (0 : ℝ) < (F.size I : ℝ) + 1 := by positivity
    have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have hceil : 2 / S.c ≤ (C_rep : ℝ) := Nat.le_ceil (2 / S.c)
    have hmul_T : 2 ≤ (T I : ℝ) * (S.c * ((F.size I : ℝ) + 1) ^ (-(S.k : ℝ))) := by
      have hpow_pos : (0 : ℝ) < ((F.size I : ℝ) + 1) ^ S.k := pow_pos hbase_pos S.k
      have hT_real : (T I : ℝ) = (C_rep : ℝ) * ((F.size I : ℝ) + 1) ^ S.k := by
        dsimp only [T]
        push_cast
        rfl
      have hneg : ((F.size I : ℝ) + 1) ^ (-(S.k : ℝ)) = (((F.size I : ℝ) + 1) ^ S.k)⁻¹ := by
        rw [Real.rpow_neg hbase_pos.le, Real.rpow_natCast]
      rw [hT_real, hneg]
      have hid : ((C_rep : ℝ) * ((F.size I : ℝ) + 1) ^ S.k) *
          (S.c * (((F.size I : ℝ) + 1) ^ S.k)⁻¹) = (C_rep : ℝ) * S.c := by
        field_simp [hpow_pos.ne']
      rw [hid]
      have h2_le : 2 ≤ (C_rep : ℝ) * S.c := (div_le_iff₀ S.c_pos).mp hceil
      exact h2_le
    have hdiv_mul :
        (T I : ℝ) * (S.c * ((F.size I : ℝ) + 1) ^ (-(S.k : ℝ))) ≤
          (T I : ℝ) * (((acceptCoinFinset S.trial I m).card : ℝ) / (2 : ℝ) ^ m) :=
      mul_le_mul_of_nonneg_left hhit (Nat.cast_nonneg _)
    have hle2 : 2 ≤ (T I : ℝ) * (((acceptCoinFinset S.trial I m).card : ℝ) / (2 : ℝ) ^ m) :=
      hmul_T.trans hdiv_mul
    have hle_prod : 2 * (2 : ℝ) ^ m ≤ (T I : ℝ) * ((acceptCoinFinset S.trial I m).card : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right hle2 h2m_pos.le
      have hsimp : (T I : ℝ) * (((acceptCoinFinset S.trial I m).card : ℝ) / (2 : ℝ) ^ m) *
          (2 : ℝ) ^ m = (T I : ℝ) * ((acceptCoinFinset S.trial I m).card : ℝ) := by
        field_simp [h2m_pos.ne']
      linarith
    simpa [m] using hle_prod

private lemma card_filter_prefix_ofFn {m M : ℕ} (hmM : m ≤ M) (P : List Bool → Bool) :
    (Finset.univ.filter (fun coins : Fin M → Bool ↦ P ((List.ofFn coins).take m) = true)).card =
      2 ^ (M - m) *
        (Finset.univ.filter (fun pre : Fin m → Bool ↦ P (List.ofFn pre) = true)).card := by
  have htake : ∀ coins : Fin M → Bool,
      (List.ofFn coins).take m = List.ofFn (splitPrefixEquiv hmM coins).1 := fun coins ↦ by
    refine List.ext_getElem (by simp [hmM]) fun i _ _ ↦ ?_
    simp [splitPrefixEquiv]
  let S := Finset.univ.filter (fun pre : Fin m → Bool ↦ P (List.ofFn pre) = true)
  let U : Finset (Fin (M - m) → Bool) := Finset.univ
  have hbij : (Finset.univ.filter
      (fun coins : Fin M → Bool ↦ P ((List.ofFn coins).take m) = true)).card = (S ×ˢ U).card := by
    refine Finset.card_bij (fun coins _ ↦ splitPrefixEquiv hmM coins) ?_ ?_ ?_
    · intro coins hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, htake] at hc
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩,
        Finset.mem_univ _⟩
    · intro c₁ _ c₂ _ heq
      exact (splitPrefixEquiv hmM).injective heq
    · intro pq hpq
      rcases Finset.mem_product.mp hpq with ⟨hp, _⟩
      refine ⟨(splitPrefixEquiv hmM).symm pq, ?_, (splitPrefixEquiv hmM).apply_symm_apply pq⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, htake,
        (splitPrefixEquiv hmM).apply_symm_apply]
      exact (Finset.mem_filter.mp hp).2
  rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_bool, mul_comm]

/-- **3-SAT promise reduction implies `Computability.NPSubsetBPP`:**
if `S : ClassicalTrialHitSpec F ea threshold K_prom` exists and `threeSATLanguage` admits a
polynomial-time promise reduction `f : ThreeSATInstance → ι` into `(K_prom, threshold)` whose
target sizes `F.size (f φ)` are bounded by a unary polynomial-time function `s φ`, then
`threeSATLanguage ∈ InBPP encodeThreeSAT` and hence `Computability.NPSubsetBPP` holds (without
needing `K_prom` itself to be decidable in polynomial time). -/
theorem npSubsetBPP_of_promise_reduction {ι αΓ : Type} [Finite αΓ]
    {F : ConstrainedMinFamily ι} {ea : ι → List αΓ}
    {threshold : ι → ℝ} {K_prom : Set ι}
    (S : ClassicalTrialHitSpec F ea threshold K_prom)
    (f : ThreeSATInstance → ι)
    (hf_poly : ComputableInPolyTime encodeThreeSAT ea f)
    (hf_mem : ∀ φ : ThreeSATInstance, f φ ∈ K_prom)
    (hf_iff : ∀ φ : ThreeSATInstance, φ ∈ threeSATLanguage ↔ F.optCost (f φ) ≤ threshold (f φ))
    (s : ThreeSATInstance → ℕ)
    (hs_poly : ComputableInPolyTime encodeThreeSAT unaryUnit s)
    (hs_le : ∀ φ : ThreeSATInstance, F.size (f φ) ≤ s φ) :
    NPSubsetBPP := by
  obtain ⟨Bf, hBf⟩ := hf_poly.exists_output_length_poly
  let r3 : Polynomial ℕ := S.r.comp Bf
  let enc3 := encodeProdList encodeThreeSAT (id : List Bool → List Bool)
  have hf1 : ComputableInPolyTime enc3 ea (fun p : ThreeSATInstance × List Bool ↦ f p.1) :=
    (computableInPolyTime_fst encodeThreeSAT (id : List Bool → List Bool)).comp hf_poly
  have hm3 : ComputableInPolyTime enc3 unaryUnit
      (fun p : ThreeSATInstance × List Bool ↦ S.r.eval (ea (f p.1)).length) :=
    hf1.comp (computableInPolyTime_evalPoly_unary ea S.r)
  have hcoins : ComputableInPolyTime enc3 (id : List Bool → List Bool)
      (fun p : ThreeSATInstance × List Bool ↦ p.2) :=
    computableInPolyTime_snd encodeThreeSAT (id : List Bool → List Bool)
  have htrunc : ComputableInPolyTime enc3 (id : List Bool → List Bool)
      (fun p : ThreeSATInstance × List Bool ↦ p.2.take (S.r.eval (ea (f p.1)).length)) :=
    (hcoins.prodMk hm3).comp computableInPolyTime_list_take
  let trial3 : ThreeSATInstance × List Bool → Bool :=
    fun p ↦ S.trial (f p.1, p.2.take (S.r.eval (ea (f p.1)).length))
  have htrial3_poly : ComputableInPolyTime enc3 encodeBool trial3 :=
    (hf1.prodMk htrunc).comp S.trial_polyTime
  let C_rep : ℕ := Nat.ceil (2 / S.c)
  let T3 : ThreeSATInstance → ℕ := fun φ ↦ C_rep * (s φ + 1) ^ S.k
  have hT3_poly : ComputableInPolyTime encodeThreeSAT unaryUnit T3 :=
    polyTime_rep_count hs_poly C_rep S.k
  have hInBPP3 : InBPP encodeThreeSAT threeSATLanguage := by
    refine bpp_amplify_one_sided_inverse_poly T3 r3 trial3 hT3_poly htrial3_poly ?_ ?_
    · intro φ hnot c
      have hgt : threshold (f φ) < F.optCost (f φ) :=
        not_le.mp ((mt (hf_iff φ).mpr) hnot)
      have hmM : S.r.eval (ea (f φ)).length ≤ r3.eval (encodeThreeSAT φ).length := by
        dsimp only [r3]
        rw [Polynomial.eval_comp]
        exact S.r.monotone_eval_nat (hBf φ)
      have htake : (List.ofFn c).take (S.r.eval (ea (f φ)).length) =
          List.ofFn (fun i : Fin (S.r.eval (ea (f φ)).length) ↦
            c ⟨i.1, lt_of_lt_of_le i.2 hmM⟩) := by
        refine List.ext_getElem (by simp [hmM]) fun i _ _ ↦ ?_
        simp
      dsimp only [trial3]
      rw [htake]
      exact S.sound_of_above_threshold (f φ) (hf_mem φ) hgt _
    · intro φ hmem
      have hopt : F.optCost (f φ) ≤ threshold (f φ) := (hf_iff φ).mp hmem
      set m := S.r.eval (ea (f φ)).length
      set M := r3.eval (encodeThreeSAT φ).length
      have hmM : m ≤ M := by
        dsimp only [m, M, r3]
        rw [Polynomial.eval_comp]
        exact S.r.monotone_eval_nat (hBf φ)
      have hcard : (acceptCoinFinset trial3 φ M).card =
          2 ^ (M - m) * (acceptCoinFinset S.trial (f φ) m).card := by
        rw [acceptCoinFinset_def, acceptCoinFinset_def]
        dsimp only [trial3]
        exact card_filter_prefix_ofFn hmM (fun w ↦ S.trial (f φ, w))
      have hpow : (2 : ℝ) ^ M = (2 : ℝ) ^ (M - m) * (2 : ℝ) ^ m := by
        rw [← pow_add, Nat.sub_add_cancel hmM]
      have h2Mm_pos : (0 : ℝ) < (2 : ℝ) ^ (M - m) := by positivity
      have hprob_eq :
          ((acceptCoinFinset trial3 φ M).card : ℝ) / (2 : ℝ) ^ M =
            ((acceptCoinFinset S.trial (f φ) m).card : ℝ) / (2 : ℝ) ^ m := by
        rw [hcard, hpow]
        push_cast
        rw [mul_div_mul_left _ _ h2Mm_pos.ne']
      have hhit := S.hit_prob_ge (f φ) (hf_mem φ) hopt
      have hF_pos : (0 : ℝ) < (F.size (f φ) : ℝ) + 1 := by positivity
      have hs_pos : (0 : ℝ) < (s φ : ℝ) + 1 := by positivity
      have hpow_le : ((F.size (f φ) : ℝ) + 1) ^ S.k ≤ ((s φ : ℝ) + 1) ^ S.k :=
        pow_le_pow_left₀ hF_pos.le (by exact_mod_cast Nat.add_le_add_right (hs_le φ) 1) S.k
      have hrpow_le :
          ((s φ : ℝ) + 1) ^ (-(S.k : ℝ)) ≤ ((F.size (f φ) : ℝ) + 1) ^ (-(S.k : ℝ)) := by
        rw [Real.rpow_neg hs_pos.le, Real.rpow_neg hF_pos.le, Real.rpow_natCast, Real.rpow_natCast]
        exact inv_anti₀ (pow_pos hF_pos S.k) hpow_le
      have hhit_s :
          S.c * ((s φ : ℝ) + 1) ^ (-(S.k : ℝ)) ≤
            ((acceptCoinFinset trial3 φ M).card : ℝ) / (2 : ℝ) ^ M := by
        rw [hprob_eq]
        exact (mul_le_mul_of_nonneg_left hrpow_le S.c_pos.le).trans hhit
      have h2M_pos : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
      have hceil : 2 / S.c ≤ (C_rep : ℝ) := Nat.le_ceil (2 / S.c)
      have hmul_T : 2 ≤ (T3 φ : ℝ) * (S.c * ((s φ : ℝ) + 1) ^ (-(S.k : ℝ))) := by
        have hspow_pos : (0 : ℝ) < ((s φ : ℝ) + 1) ^ S.k := pow_pos hs_pos S.k
        have hT_real : (T3 φ : ℝ) = (C_rep : ℝ) * ((s φ : ℝ) + 1) ^ S.k := by
          dsimp only [T3]
          push_cast
          rfl
        have hneg : ((s φ : ℝ) + 1) ^ (-(S.k : ℝ)) = (((s φ : ℝ) + 1) ^ S.k)⁻¹ := by
          rw [Real.rpow_neg hs_pos.le, Real.rpow_natCast]
        rw [hT_real, hneg]
        have hid : ((C_rep : ℝ) * ((s φ : ℝ) + 1) ^ S.k) *
            (S.c * (((s φ : ℝ) + 1) ^ S.k)⁻¹) = (C_rep : ℝ) * S.c := by
          field_simp [hspow_pos.ne']
        rw [hid]
        exact (div_le_iff₀ S.c_pos).mp hceil
      have hle2 : 2 ≤ (T3 φ : ℝ) * (((acceptCoinFinset trial3 φ M).card : ℝ) / (2 : ℝ) ^ M) :=
        hmul_T.trans (mul_le_mul_of_nonneg_left hhit_s (Nat.cast_nonneg _))
      have hle_prod : 2 * (2 : ℝ) ^ M ≤
          (T3 φ : ℝ) * ((acceptCoinFinset trial3 φ M).card : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_right hle2 h2M_pos.le
        have hsimp : (T3 φ : ℝ) * (((acceptCoinFinset trial3 φ M).card : ℝ) / (2 : ℝ) ^ M) *
            (2 : ℝ) ^ M = (T3 φ : ℝ) * ((acceptCoinFinset trial3 φ M).card : ℝ) := by
          field_simp [h2M_pos.ne']
        linarith
      simpa [M] using hle_prod
  exact @Iff.mpr NPSubsetBPP (InBPP encodeThreeSAT threeSATLanguage)
    npSubsetBPP_iff_threeSATLanguage_inBPP hInBPP3

/-- **Quantum--classical separation:**
1. *(Classical impossibility)* Assuming `¬ Computability.NPSubsetBPP`, no classical randomized
   polynomial-time "sample + Hungarian" strategy (`ClassicalTrialHitSpec`) can achieve
   inverse-polynomial optimal-hit mass uniformly over any promise family `K_prom` admitting a
   polynomial-time 3-SAT promise reduction (nor can `{I ∈ K_prom | F.optCost I ≤ threshold I}`
   lie in `InBPP ea` via a classical sampler).
2. *(Low-noise quantum `NP-HQ` advantage)* Under the low-noise `CE--QAOA` condition of
   `thm_noise_robust_cptp` with grid size `1 < G ≤ C_G * p * n`, the noisy computational-basis
   output distribution `P_eps` retains `Ω(n ^ (-(k_q + 1)))` optimal hit mass, and
   `S₀ = ⌈(G / c_q) * n ^ k_q * log(1 / δ)⌉₊ ≤ (C_G / c_q) * p * n ^ (k_q + 1) * log(1 / δ) + 1`
   shots achieve hit probability at least `1 - δ` (and `nphqPostProcess` returns an exact
   optimal feasible solution with probability at least `1 - δ`). -/
theorem thm_qc_gap
    (hNotCollapse : ¬ NPSubsetBPP)
    {ι αΓ : Type} [Finite αΓ] (F : ConstrainedMinFamily ι) (ea : ι → List αΓ)
    (threshold : ι → ℝ) (K_prom : Set ι)
    (f : ThreeSATInstance → ι) (hf_poly : ComputableInPolyTime encodeThreeSAT ea f)
    (hf_mem : ∀ φ : ThreeSATInstance, f φ ∈ K_prom)
    (hf_iff : ∀ φ : ThreeSATInstance, φ ∈ threeSATLanguage ↔ F.optCost (f φ) ≤ threshold (f φ))
    (s : ThreeSATInstance → ℕ) (hs_poly : ComputableInPolyTime encodeThreeSAT unaryUnit s)
    (hs_le : ∀ φ : ThreeSATInstance, F.size (f φ) ≤ s φ)
    {qDim : Type*} [Fintype qDim] [MeasurableSpace qDim] [MeasurableSingletonClass qDim]
    {G n p : ℕ} (hG : 1 < G) (hn : 0 < n) (hp_pos : 0 < p)
    (E U : Fin G → Module.End ℂ (Matrix qDim qDim ℂ))
    (hE : ∀ j, Matrix.IsCPTP (E j)) (hU : ∀ j, Matrix.IsCPTP (U j))
    {ρ₀ : Matrix qDim qDim ℂ} (hρ₀ : ρ₀.IsDensityMatrix) (optSet : Finset qDim)
    {c_q k_q C_G ε : ℝ} (hc_q : 0 < c_q) (hk_q : 0 ≤ k_q) (hC_G : 0 < C_G)
    (hG_bd : (G : ℝ) ≤ C_G * (p : ℝ) * (n : ℝ))
    (hbd : ∀ j, diamondNorm (E j - U j) ≤ ε)
    (hp0_lb : c_q * (n : ℝ) ^ (-k_q) ≤ ∑ x ∈ optSet, measProbDist (seqSuperop U ρ₀) x)
    (hε0 : 0 ≤ ε)
    (hε : ε ≤ (2 * (∑ x ∈ optSet, measProbDist (seqSuperop U ρ₀) x) / (G : ℝ)) *
      (1 - 1 / (G : ℝ))) :
    let P_eps : qDim → ℝ := measProbDist (seqSuperop E ρ₀)
    IsEmpty (ClassicalTrialHitSpec F ea threshold K_prom) ∧
    ∃ (hP_eps : IsProbDist P_eps),
      (c_q / (C_G * (p : ℝ))) * (n : ℝ) ^ (-(k_q + 1)) ≤ ∑ x ∈ optSet, P_eps x ∧
      ∀ {δ : ℝ}, 0 < δ → δ < 1 →
        let S₀ := Nat.ceil (((G : ℝ) / c_q) * (n : ℝ) ^ k_q * Real.log (1 / δ))
        (S₀ : ℝ) ≤ (C_G / c_q) * (p : ℝ) * (n : ℝ) ^ (k_q + 1) * Real.log (1 / δ) + 1 ∧
        1 - δ ≤ (Measure.pi fun _ : Fin S₀ ↦ hP_eps.toPMF.toMeasure).real
          {ω | ∃ s, ω s ∈ optSet} := by
  intro P_eps
  refine ⟨⟨fun S ↦ hNotCollapse
    (npSubsetBPP_of_promise_reduction S f hf_poly hf_mem hf_iff s hs_poly hs_le)⟩, ?_⟩
  rcases cptp_noisy_optimal_mass_ge G E U hE hU hbd hρ₀ optSet with ⟨hP₀, hP_eps, htv, _⟩
  have hGR : (1 : ℝ) < (G : ℝ) := by exact_mod_cast hG
  have hmain := thm_noise_robust hP₀ hP_eps optSet hn hc_q hk_q hp0_lb hGR hε0 hε htv
  refine ⟨hP_eps, ?_, ?_⟩
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hG_pos : (0 : ℝ) < (G : ℝ) := by linarith
    have hCGpn_pos : 0 < C_G * (p : ℝ) * (n : ℝ) := by positivity
    have hc_div : c_q / (C_G * (p : ℝ) * (n : ℝ)) ≤ c_q / (G : ℝ) :=
      div_le_div_of_nonneg_left hc_q.le hG_pos hG_bd
    have hmul := mul_le_mul_of_nonneg_right hc_div (Real.rpow_nonneg hn_pos.le (-k_q))
    have hpow_eq :
        (c_q / (C_G * (p : ℝ) * (n : ℝ))) * (n : ℝ) ^ (-k_q) =
          (c_q / (C_G * (p : ℝ))) * (n : ℝ) ^ (-(k_q + 1)) := by
      have hneg1 : (n : ℝ) ^ (-(k_q + 1)) = (n : ℝ) ^ (-k_q) * (n : ℝ)⁻¹ := by
        rw [show -(k_q + 1) = -k_q + -1 by ring, Real.rpow_add hn_pos, Real.rpow_neg_one]
      rw [hneg1]
      ring
    exact hpow_eq ▸ hmul.trans hmain.2.1
  · intro δ hδ0 hδ1 S₀
    exact ⟨hmain.2.2.2 hδ0 hδ1 hG_bd, hmain.2.2.1 hδ0 hδ1 le_rfl⟩

/-- Non-vacuity check for the low-noise quantum hypotheses of `thm_qc_gap` on `qDim = Fin 2`
with `G = 2`, `n = 1`, `p = 2`, `ε = 0`, and identity channels. -/
theorem nonvacuity_qc_gap_quantum :
    ∃ (E U : Fin 2 → Module.End ℂ (Matrix (Fin 2) (Fin 2) ℂ))
      (ρ₀ : Matrix (Fin 2) (Fin 2) ℂ) (optSet : Finset (Fin 2)),
      (∀ j, Matrix.IsCPTP (E j)) ∧ (∀ j, Matrix.IsCPTP (U j)) ∧
      ρ₀.IsDensityMatrix ∧
      (2 : ℝ) ≤ (2 : ℝ) * (2 : ℝ) * (1 : ℝ) ∧
      (∀ j, diamondNorm (E j - U j) ≤ 0) ∧
      (1 : ℝ) * (1 : ℝ) ^ (-(0 : ℝ)) ≤
        ∑ x ∈ optSet, measProbDist (seqSuperop U ρ₀) x ∧
      (0 : ℝ) ≤ (2 * (∑ x ∈ optSet, measProbDist (seqSuperop U ρ₀) x) / 2) * (1 - 1 / 2) := by
  let idCh : Module.End ℂ (Matrix (Fin 2) (Fin 2) ℂ) :=
    unitaryChannel (1 : Matrix (Fin 2) (Fin 2) ℂ)
  let ρ₀ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, 0]
  have hidU : (1 : Matrix (Fin 2) (Fin 2) ℂ) ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
    Submonoid.one_mem _
  have hidCPTP : Matrix.IsCPTP idCh :=
    isCPTP_unitaryChannel hidU
  have hρ₀ : ρ₀.IsDensityMatrix := by
    rw [Matrix.isDensityMatrix_iff]
    refine ⟨?_, ?_⟩
    · refine Matrix.PosSemidef.diagonal fun i ↦ ?_
      fin_cases i
      · exact zero_le_one
      · exact le_rfl
    · rw [Matrix.trace_diagonal]
      simp
  have hseq_id : seqSuperop (fun _ : Fin 2 ↦ idCh) ρ₀ = ρ₀ := by
    rw [seqSuperop_succ, LinearMap.comp_apply, seqSuperop_succ, LinearMap.comp_apply,
      seqSuperop_zero, LinearMap.id_apply]
    simp [idCh, unitaryChannel_apply]
  have hdn0 : diamondNorm (idCh - idCh) ≤ 0 := by
    rw [sub_self, diamondNorm_zero]
  refine ⟨fun _ ↦ idCh, fun _ ↦ idCh, ρ₀, {0}, fun _ ↦ hidCPTP, fun _ ↦ hidCPTP, hρ₀,
    by norm_num, fun _ ↦ hdn0, ?_, ?_⟩
  · rw [hseq_id, Finset.sum_singleton, measProbDist_apply]
    simp [ρ₀]
  · rw [hseq_id, Finset.sum_singleton, measProbDist_apply]
    have hdiag : (ρ₀ 0 0).re = 1 := by simp [ρ₀]
    rw [hdiag]
    norm_num

end QuantumClassicalGap

/-! ### Section 3: Classical Structural Oracle Models `(A)--(C)` -/

section StructuralOracleModels

/-- Oracle model `(A)`: arbitrary Boolean `n × n` matrices
`{0, 1}^{n × n}`. -/
abbrev UnconstrainedSampleMat (n : ℕ) : Type :=
  Matrix (Fin n) (Fin n) Bool

/-- Exact cardinality `|UnconstrainedSampleMat n| = 2 ^ (n * n)`. -/
theorem card_unconstrainedSampleMat (n : ℕ) :
    Fintype.card (UnconstrainedSampleMat n) = 2 ^ (n * n) := by
  dsimp only [UnconstrainedSampleMat]
  rw [← Fintype.card_congr (Matrix.of : (Fin n → Fin n → Bool) ≃ Matrix (Fin n) (Fin n) Bool)]
  simp [Fintype.card_bool, ← pow_mul]

/-- Oracle model `(B)`: row-one-hot Boolean `n × n` matrices
with exactly one `true` entry per row (`S_row`). -/
abbrev RowOneHotSampleMat (n : ℕ) : Type :=
  {Y : Matrix (Fin n) (Fin n) Bool //
    ∀ i : Fin n, (Finset.univ.filter fun j : Fin n ↦ Y i j = true).card = 1}

/-- Bijection `RowOneHotSampleMat n ≃ (Fin n → Fin n)` mapping each row-one-hot matrix to its
unique `true` column index in every row. -/
def rowOneHotEquiv (n : ℕ) : RowOneHotSampleMat n ≃ (Fin n → Fin n) where
  toFun Y i :=
    (Finset.univ.filter fun j : Fin n ↦ Y.1 i j = true).min'
      (Finset.card_pos.mp (by rw [Y.2 i]; exact Nat.one_pos))
  invFun x :=
    ⟨Matrix.of fun i j ↦ decide (x i = j), fun i ↦ by
      have hfilt : (Finset.univ.filter fun j : Fin n ↦
          (Matrix.of fun i' j' ↦ decide (x i' = j')) i j = true) = {x i} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Matrix.of_apply,
          decide_eq_true_eq, Finset.mem_singleton]
        exact eq_comm
      rw [hfilt, Finset.card_singleton]⟩
  left_inv Y := by
    ext i j
    dsimp only [Matrix.of_apply]
    let S : Finset (Fin n) := Finset.univ.filter fun j' : Fin n ↦ Y.1 i j' = true
    have hcard : S.card = 1 := Y.2 i
    have hne : S.Nonempty := Finset.card_pos.mp (by rw [hcard]; exact Nat.one_pos)
    have hmin_mem : S.min' hne ∈ S := Finset.min'_mem S hne
    change decide (S.min' hne = j) = Y.1 i j
    by_cases hY : Y.1 i j = true
    · have hj_mem : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hY⟩
      have heq : S.min' hne = j := Finset.card_le_one.mp hcard.le _ hmin_mem _ hj_mem
      rw [heq, hY, decide_eq_true rfl]
    · have hf : Y.1 i j = false := Bool.eq_false_iff.mpr hY
      have hj_not : j ∉ S := fun hmem ↦ hY (Finset.mem_filter.mp hmem).2
      have hne_idx : S.min' hne ≠ j := fun heq ↦ hj_not (heq ▸ hmin_mem)
      rw [hf, decide_eq_false hne_idx]
  right_inv x := by
    funext i
    dsimp only [Matrix.of_apply]
    let S : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ decide (x i = j) = true
    have hfilt : S = {x i} := by
      ext j
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
        Finset.mem_singleton]
      exact eq_comm
    have hcard : S.card = 1 := by rw [hfilt, Finset.card_singleton]
    have hne : S.Nonempty := Finset.card_pos.mp (by rw [hcard]; exact Nat.one_pos)
    have hmin_mem : S.min' hne ∈ S := Finset.min'_mem S hne
    rw [Finset.mem_filter] at hmin_mem
    exact (of_decide_eq_true hmin_mem.2).symm

/-- Exact cardinality `|RowOneHotSampleMat n| = n ^ n`. -/
theorem card_rowOneHotSampleMat (n : ℕ) :
    Fintype.card (RowOneHotSampleMat n) = n ^ n := by
  rw [Fintype.card_congr (rowOneHotEquiv n), Fintype.card_fun, Fintype.card_fin]

/-- Oracle model `(C)`: Boolean permutation matrices
`S_perm = Π_n`. -/
abbrev PermSampleMat (n : ℕ) : Type :=
  {Y : Matrix (Fin n) (Fin n) Bool // IsPermBoolMatrix Y}

/-- Constructive bijection `PermSampleMat n ≃ Equiv.Perm (Fin n)` via `hungarianRepairPerm` and
`permBoolMatrix`. -/
def permSampleMatEquiv (n : ℕ) : PermSampleMat n ≃ Equiv.Perm (Fin n) where
  toFun Y := hungarianRepairPerm Y.1
  invFun σ := ⟨permBoolMatrix σ, isPermBoolMatrix_iff.mpr ⟨σ, rfl⟩⟩
  left_inv Y := by
    rcases isPermBoolMatrix_iff.mp Y.2 with ⟨σ, hσ⟩
    ext i j
    dsimp only
    rw [hσ, hungarianRepairPerm_permBoolMatrix]
  right_inv σ := hungarianRepairPerm_permBoolMatrix σ

/-- Canonical `Fintype` instance on `PermSampleMat n`. -/
noncomputable instance instFintypePermSampleMat (n : ℕ) : Fintype (PermSampleMat n) :=
  Fintype.ofEquiv (Equiv.Perm (Fin n)) (permSampleMatEquiv n).symm

/-- Exact cardinality `|PermSampleMat n| = n !`. -/
theorem card_permSampleMat (n : ℕ) [Fintype (PermSampleMat n)] :
    Fintype.card (PermSampleMat n) = Nat.factorial n := by
  rw [Fintype.card_congr (permSampleMatEquiv n), Fintype.card_perm, Fintype.card_fin]

/-- Structural classical oracle hierarchy `(A)--(C)`. -/
inductive OracleModelKind : Type
  | unconstrained
  | rowOneHot
  | uniformPerm
  deriving DecidableEq

/-- Canonical `Fintype` instance on `OracleModelKind`. -/
instance instFintypeOracleModelKind : Fintype OracleModelKind :=
  ⟨⟨[OracleModelKind.unconstrained, OracleModelKind.rowOneHot, OracleModelKind.uniformPerm],
      by decide⟩,
    fun k ↦ by cases k <;> simp⟩

/-- Matrix sample space associated with `kind : OracleModelKind` at instance size `n`. -/
@[expose] def OracleModelKind.SampleMat (kind : OracleModelKind) (n : ℕ) : Type :=
  match kind with
  | .unconstrained => UnconstrainedSampleMat n
  | .rowOneHot => RowOneHotSampleMat n
  | .uniformPerm => PermSampleMat n

/-- Coercion from an oracle sample in `kind.SampleMat n` to an `n × n` Boolean matrix. -/
def OracleModelKind.toMatrix {kind : OracleModelKind} {n : ℕ} (Y : kind.SampleMat n) :
    Matrix (Fin n) (Fin n) Bool :=
  match kind with
  | .unconstrained => Y
  | .rowOneHot => Y.1
  | .uniformPerm => Y.1

/-- Canonical `Fintype` instance on `kind.SampleMat n`. -/
noncomputable instance instFintypeSampleMat (kind : OracleModelKind) (n : ℕ) :
    Fintype (kind.SampleMat n) :=
  match kind with
  | .unconstrained => inferInstanceAs (Fintype (UnconstrainedSampleMat n))
  | .rowOneHot => inferInstanceAs (Fintype (RowOneHotSampleMat n))
  | .uniformPerm => instFintypePermSampleMat n

/-- Cardinality of `kind.SampleMat n` across oracle models `(A)--(C)`. -/
theorem OracleModelKind.card_sampleMat (kind : OracleModelKind) (n : ℕ) :
    Fintype.card (kind.SampleMat n) =
      match kind with
      | .unconstrained => 2 ^ (n * n)
      | .rowOneHot => n ^ n
      | .uniformPerm => Nat.factorial n := by
  cases kind
  · exact card_unconstrainedSampleMat n
  · exact card_rowOneHotSampleMat n
  · exact card_permSampleMat n

/-- Uniform probability distribution on `PermSampleMat n` (oracle model `(C)`). -/
noncomputable def uniformPermDist (n : ℕ) : PermSampleMat n → ℝ :=
  fun _ ↦ (Nat.factorial n : ℝ)⁻¹

/-- Definitional unfolding of `uniformPermDist`. -/
lemma uniformPermDist_def (n : ℕ) :
    uniformPermDist n = fun _ : PermSampleMat n ↦ (Nat.factorial n : ℝ)⁻¹ := by
  rfl

/-- Pointwise evaluation of `uniformPermDist`. -/
@[simp]
lemma uniformPermDist_apply (n : ℕ) (Y : PermSampleMat n) :
    uniformPermDist n Y = (Nat.factorial n : ℝ)⁻¹ := by
  rfl

/-- `uniformPermDist n` is a valid probability distribution on `PermSampleMat n`. -/
theorem isProbDist_uniformPermDist (n : ℕ) : IsProbDist (uniformPermDist n) := by
  rw [isProbDist_iff]
  refine ⟨fun _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _), ?_⟩
  simp only [uniformPermDist_apply, Finset.sum_const, Finset.card_univ, card_permSampleMat,
    nsmul_eq_mul]
  have hfac_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := by
    exact_mod_cast Nat.factorial_pos n
  exact mul_inv_cancel₀ hfac_pos.ne'

/-- Under the uniform permutation oracle `(C)`, every fixed target permutation `σ` receives mass
`(n !)⁻¹` (and likewise after `hungarianRepair`, since repair fixes `Π_n`). -/
theorem uniformPerm_fixedOpt_prob_eq_inv_factorial (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    uniformPermDist n ((permSampleMatEquiv n).symm σ) = (Nat.factorial n : ℝ)⁻¹ ∧
      pushforwardDist (fun Y : PermSampleMat n ↦ hungarianRepair Y.1)
        (uniformPermDist n) (permBoolMatrix σ) = (Nat.factorial n : ℝ)⁻¹ := by
  refine ⟨rfl, ?_⟩
  classical
  rw [pushforwardDist_apply]
  have hfilt : (Finset.univ.filter fun Y : PermSampleMat n ↦
      hungarianRepair Y.1 = permBoolMatrix σ) = {(permSampleMatEquiv n).symm σ} := by
    ext Y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hrep
      rcases isPermBoolMatrix_iff.mp Y.2 with ⟨τ, hτ⟩
      rw [hτ, hungarianRepair_permBoolMatrix] at hrep
      have hτσ : τ = σ := permBoolMatrix_injective hrep
      apply Subtype.ext
      rw [hτ, hτσ]
      rfl
    · intro hY
      rw [hY]
      exact hungarianRepair_permBoolMatrix σ
  rw [hfilt, Finset.sum_singleton, uniformPermDist_apply]

/-- Under `uniformPermDist n`, any subset `S : Finset (PermSampleMat n)` of size `M` receives
probability `S.card / n !`. -/
theorem uniformPerm_finset_prob_eq (n : ℕ) (S : Finset (PermSampleMat n)) :
    ∑ Y ∈ S, uniformPermDist n Y = (S.card : ℝ) / (Nat.factorial n : ℝ) := by
  simp only [uniformPermDist_apply, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

private lemma pow_le_two_pow_mul_descFactorial :
    ∀ m n : ℕ, 2 * m ≤ n → n ^ m ≤ 2 ^ m * Nat.descFactorial n m
  | 0, _, _ => by simp
  | m + 1, n, hn => by
      have ih := pow_le_two_pow_mul_descFactorial m n (by omega)
      have h2m : n ≤ 2 * (n - m) := by omega
      rw [Nat.pow_succ, Nat.pow_succ, Nat.descFactorial_succ]
      calc n ^ m * n
          ≤ (2 ^ m * Nat.descFactorial n m) * (2 * (n - m)) := Nat.mul_le_mul ih h2m
        _ = 2 ^ m * 2 * ((n - m) * Nat.descFactorial n m) := by ring

/-- Super-polynomial decay of uniform permutation mass: for any fixed `M : ℕ`, `c > 0`, and
`k : ℕ`, any `M`-element subset of `PermSampleMat n` has uniform mass strictly below
`c * n ^ (-k)` for all sufficiently large `n`. -/
theorem uniformPerm_finset_prob_lt_inv_poly (M : ℕ) {c : ℝ} (hc : 0 < c) (k : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, (M : ℝ) / (Nat.factorial n : ℝ) < c * (n : ℝ) ^ (-(k : ℝ)) := by
  let m := k + 1
  let B := Nat.ceil ((M : ℝ) * (2 : ℝ) ^ m / c) + 1
  refine ⟨max (2 * m) B, fun n hn ↦ ?_⟩
  have h2m : 2 * m ≤ n := (le_max_left _ _).trans hn
  have hB : B ≤ n := (le_max_right _ _).trans hn
  have hdesc_le : Nat.descFactorial n m ≤ Nat.factorial n := by
    have hm_le : m ≤ n := by omega
    have hmul := Nat.factorial_mul_descFactorial hm_le
    have hpos : 0 < Nat.factorial (n - m) := Nat.factorial_pos _
    calc Nat.descFactorial n m
        ≤ Nat.factorial (n - m) * Nat.descFactorial n m := Nat.le_mul_of_pos_left _ hpos
      _ = Nat.factorial n := hmul
  have hpow_le : n ^ m ≤ 2 ^ m * Nat.factorial n :=
    (pow_le_two_pow_mul_descFactorial m n h2m).trans (Nat.mul_le_mul_left _ hdesc_le)
  have hpow_le_real : (n : ℝ) ^ m ≤ (2 : ℝ) ^ m * (Nat.factorial n : ℝ) := by
    exact_mod_cast hpow_le
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 0 < n := by omega
    exact Nat.cast_pos.mpr this
  have hfac_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hceil_lt : (M : ℝ) * (2 : ℝ) ^ m / c < (n : ℝ) := by
    have h1 : (M : ℝ) * (2 : ℝ) ^ m / c ≤ (Nat.ceil ((M : ℝ) * (2 : ℝ) ^ m / c) : ℝ) :=
      Nat.le_ceil _
    have h2 : ((Nat.ceil ((M : ℝ) * (2 : ℝ) ^ m / c) : ℝ) + 1) ≤ (n : ℝ) := by
      dsimp only [B] at hB
      exact_mod_cast hB
    linarith
  have hM_lt : (M : ℝ) * (2 : ℝ) ^ m < c * (n : ℝ) := by
    have hnc := (div_lt_iff₀ hc).mp hceil_lt
    linarith
  have hM_mul_fac : (M : ℝ) * (n : ℝ) ^ m < c * (n : ℝ) * (Nat.factorial n : ℝ) := by
    have h1 : (M : ℝ) * (n : ℝ) ^ m ≤ (M : ℝ) * ((2 : ℝ) ^ m * (Nat.factorial n : ℝ)) :=
      mul_le_mul_of_nonneg_left hpow_le_real (Nat.cast_nonneg M)
    have h2 : (M : ℝ) * (2 : ℝ) ^ m * (Nat.factorial n : ℝ) <
        c * (n : ℝ) * (Nat.factorial n : ℝ) :=
      mul_lt_mul_of_pos_right hM_lt hfac_pos
    linarith
  have hrpow_eq : (n : ℝ) ^ (-(k : ℝ)) = ((n : ℝ) ^ k)⁻¹ := by
    rw [Real.rpow_neg hn_pos.le, Real.rpow_natCast]
  rw [hrpow_eq]
  have hnk_pos : (0 : ℝ) < (n : ℝ) ^ k := pow_pos hn_pos k
  rw [div_lt_iff₀ hfac_pos]
  have hnm : (n : ℝ) ^ m = (n : ℝ) ^ k * (n : ℝ) := by
    dsimp only [m]
    rw [pow_succ]
  have hmul_lt : (M : ℝ) * (n : ℝ) * (n : ℝ) ^ k < c * (n : ℝ) * (Nat.factorial n : ℝ) := by
    calc (M : ℝ) * (n : ℝ) * (n : ℝ) ^ k
        = (M : ℝ) * (n : ℝ) ^ m := by rw [hnm]; ring
      _ < c * (n : ℝ) * (Nat.factorial n : ℝ) := hM_mul_fac
  have hdiv : (M : ℝ) * (n : ℝ) < c * (n : ℝ) * (Nat.factorial n : ℝ) / (n : ℝ) ^ k :=
    (lt_div_iff₀ hnk_pos).mpr hmul_lt
  have hMn : (M : ℝ) * (n : ℝ) < c * ((n : ℝ) ^ k)⁻¹ * (Nat.factorial n : ℝ) * (n : ℝ) := by
    have heq : c * ((n : ℝ) ^ k)⁻¹ * (Nat.factorial n : ℝ) * (n : ℝ) =
        c * (n : ℝ) * (Nat.factorial n : ℝ) / (n : ℝ) ^ k := by
      field_simp [hnk_pos.ne']
    linarith
  have hM_lt_rhs : (M : ℝ) < c * ((n : ℝ) ^ k)⁻¹ * (Nat.factorial n : ℝ) :=
    lt_of_mul_lt_mul_right hMn hn_pos.le
  linarith

/-- Oracle-augmented classical randomized polynomial-time sampler equipped with structural oracle
`kind : OracleModelKind` (`(A)`, `(B)`, or `(C)`) and Hungarian feasibility repair, achieving
`Ω((F.size I + 1) ^ (-(k + 1)))` optimal-hit probability. -/
structure OracleClassicalSamplerSpec {ι αΓ : Type} [Finite αΓ]
    (kind : OracleModelKind) (F : ConstrainedMinFamily ι) (ea : ι → List αΓ)
    (threshold : ι → ℝ) (K_prom : Set ι) (k : ℕ) where
  /-- Coin-count polynomial `r` in input encoding length. -/
  r : Polynomial ℕ
  /-- Oracle sample in `kind.SampleMat (F.size I)` produced from random coins. -/
  oracleSample : ∀ I, (Fin (r.eval (ea I).length) → Bool) → kind.SampleMat (F.size I)
  /-- Feasible candidate extracted from a repaired permutation. -/
  candOfPerm : ∀ I, Equiv.Perm (Fin (F.size I)) → F.Cand I
  /-- Feasibility invariant of `candOfPerm`. -/
  candOfPerm_feasible : ∀ I σ, candOfPerm I σ ∈ F.feasible I
  /-- Polynomial-time trial verifier checking the repaired sample cost against `threshold`. -/
  trial : ι × List Bool → Bool
  /-- Polynomial-time computability of `trial`. -/
  trial_polyTime :
    ComputableInPolyTime (encodeProdList ea (id : List Bool → List Bool)) encodeBool trial
  /-- Soundness of acceptance via `hungarianRepairPerm` on
  `kind.toMatrix (oracleSample I coins)`. -/
  trial_sound :
    ∀ I ∈ K_prom, ∀ coins : Fin (r.eval (ea I).length) → Bool,
      trial (I, List.ofFn coins) = true →
        F.cost I (candOfPerm I (hungarianRepairPerm (kind.toMatrix (oracleSample I coins)))) ≤
          threshold I
  /-- Positive constant factor in the inverse-polynomial hit probability lower bound. -/
  c : ℝ
  /-- Positivity of `c`. -/
  c_pos : 0 < c
  /-- `Ω(n ^ (-(k + 1)))` optimal-hit mass on optimal promise instances. -/
  hit_prob_ge :
    ∀ I ∈ K_prom, F.optCost I ≤ threshold I →
      c * ((F.size I : ℝ) + 1) ^ (-((k + 1 : ℕ) : ℝ)) ≤
        ((acceptCoinFinset trial I (r.eval (ea I).length)).card : ℝ) /
          (2 : ℝ) ^ (r.eval (ea I).length)

/-- Forgetful projection from an `OracleClassicalSamplerSpec` at exponent `k + 1` to
`ClassicalTrialHitSpec`. -/
def OracleClassicalSamplerSpec.toClassicalTrialHitSpec {ι αΓ : Type} [Finite αΓ]
    {kind : OracleModelKind} {F : ConstrainedMinFamily ι} {ea : ι → List αΓ}
    {threshold : ι → ℝ} {K_prom : Set ι} {k : ℕ}
    (S : OracleClassicalSamplerSpec kind F ea threshold K_prom k) :
    ClassicalTrialHitSpec F ea threshold K_prom :=
  ClassicalTrialHitSpec.of_hungarianRepair F ea threshold K_prom S.r
    (fun I coins ↦ kind.toMatrix (S.oracleSample I coins))
    S.candOfPerm S.candOfPerm_feasible S.trial S.trial_polyTime S.trial_sound S.c S.c_pos
    (k + 1) S.hit_prob_ge

/-- Non-vacuity witness: every oracle model `kind : OracleModelKind` admits an
`OracleClassicalSamplerSpec` on a polynomial-time unit-size family. -/
theorem nonempty_oracleClassicalSamplerSpec_unit (kind : OracleModelKind) :
    let F : ConstrainedMinFamily Unit :=
      { Cand := fun _ ↦ Equiv.Perm (Fin 1)
        fintypeCand := fun _ ↦ inferInstance
        feasible := fun _ ↦ Finset.univ
        feasible_nonempty := fun _ ↦ ⟨1, Finset.mem_univ _⟩
        cost := fun _ _ ↦ 0
        cost_nonneg := fun _ _ _ ↦ le_rfl
        size := fun _ ↦ 1 }
    Nonempty (OracleClassicalSamplerSpec kind F (fun _ ↦ ([] : List Bool))
      (fun _ ↦ 0) Set.univ 0) := by
  intro F
  let samp : kind.SampleMat 1 := match kind with
    | .unconstrained => permBoolMatrix 1
    | .rowOneHot => (rowOneHotEquiv 1).symm (fun _ ↦ 0)
    | .uniformPerm => (permSampleMatEquiv 1).symm 1
  refine ⟨{
    r := 0
    oracleSample := fun _ _ ↦ samp
    candOfPerm := fun _ σ ↦ σ
    candOfPerm_feasible := fun _ _ ↦ Finset.mem_univ _
    trial := fun _ ↦ true
    trial_polyTime := computableInPolyTime_const _ encodeBool true
    trial_sound := fun _ _ _ _ ↦ le_rfl
    c := 1
    c_pos := one_pos
    hit_prob_ge := fun I _ _ ↦ by
      rcases I with ⟨⟩
      have huniv : acceptCoinFinset (fun _ : Unit × List Bool ↦ true) () 0 = Finset.univ := by
        rw [acceptCoinFinset_def]
        simp only [Finset.filter_true]
      rw [Polynomial.eval_zero, huniv, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_bool]
      dsimp only [F]
      norm_num }⟩

/-- **No classical sampler with structural oracles `(A)--(C)`:** for any `kind :
OracleModelKind`, constant `k : ℕ`, and
promise family `(F, K_prom, threshold)` admitting a polynomial-time 3-SAT promise reduction
`(f, s)`:
1. Any `OracleClassicalSamplerSpec kind F ea threshold K_prom k` implies
   `Computability.NPSubsetBPP`.
2. Assuming `¬ Computability.NPSubsetBPP`, no such classical sampler exists for any oracle
   `(A)--(C)`.
3. Whenever `K_prom` is additionally polynomial-time decidable and `F.size` is unary
   polynomial-time computable, any such sampler places
   `{I : ι | I ∈ K_prom ∧ F.optCost I ≤ threshold I}` in `Computability.InBPP ea`. -/
theorem thm_no_classical_sampler
    (kind : OracleModelKind) (k : ℕ)
    {ι αΓ : Type} [Finite αΓ] (F : ConstrainedMinFamily ι) (ea : ι → List αΓ)
    (threshold : ι → ℝ) (K_prom : Set ι)
    (f : ThreeSATInstance → ι) (hf_poly : ComputableInPolyTime encodeThreeSAT ea f)
    (hf_mem : ∀ φ : ThreeSATInstance, f φ ∈ K_prom)
    (hf_iff : ∀ φ : ThreeSATInstance, φ ∈ threeSATLanguage ↔ F.optCost (f φ) ≤ threshold (f φ))
    (s : ThreeSATInstance → ℕ) (hs_poly : ComputableInPolyTime encodeThreeSAT unaryUnit s)
    (hs_le : ∀ φ : ThreeSATInstance, F.size (f φ) ≤ s φ) :
    (∀ _S : OracleClassicalSamplerSpec kind F ea threshold K_prom k, NPSubsetBPP) ∧
    (¬ NPSubsetBPP → IsEmpty (OracleClassicalSamplerSpec kind F ea threshold K_prom k)) ∧
    (∀ _S : OracleClassicalSamplerSpec kind F ea threshold K_prom k,
      (∃ d_K : ι → Bool, ComputableInPolyTime ea encodeBool d_K ∧ ∀ I, d_K I = true ↔ I ∈ K_prom) →
      ComputableInPolyTime ea unaryUnit F.size →
      InBPP ea {I : ι | I ∈ K_prom ∧ F.optCost I ≤ threshold I}) := by
  refine ⟨fun S ↦ npSubsetBPP_of_promise_reduction S.toClassicalTrialHitSpec
      f hf_poly hf_mem hf_iff s hs_poly hs_le,
    fun hNotCollapse ↦ ⟨fun S ↦ hNotCollapse (npSubsetBPP_of_promise_reduction
      S.toClassicalTrialHitSpec f hf_poly hf_mem hf_iff s hs_poly hs_le)⟩,
    fun S ⟨d_K, hd_K_poly, hd_K_spec⟩ hsize ↦
      promise_search_inBPP_of_classical_sampler S.toClassicalTrialHitSpec d_K hd_K_poly
        hd_K_spec hsize⟩

/-- Same-encoding `IsNPHard` variant of `thm_no_classical_sampler`: if `{I ∈ K_prom | F.optCost
I ≤ threshold I}` is
`IsNPHard ea` (with `K_prom` polytime decidable and `F.size` polytime computable), then any
`OracleClassicalSamplerSpec` puts every `L' ∈ InNP ea` into `InBPP ea`. -/
theorem thm_no_classical_sampler_of_isNPHard
    (kind : OracleModelKind) (k : ℕ)
    {ι αΓ : Type} [Finite αΓ] (F : ConstrainedMinFamily ι) (ea : ι → List αΓ)
    (threshold : ι → ℝ) (K_prom : Set ι)
    (hHard : IsNPHard ea {I : ι | I ∈ K_prom ∧ F.optCost I ≤ threshold I})
    (d_K : ι → Bool) (hd_K_poly : ComputableInPolyTime ea encodeBool d_K)
    (hd_K_spec : ∀ I, d_K I = true ↔ I ∈ K_prom)
    (hsize : ComputableInPolyTime ea unaryUnit F.size)
    (S : OracleClassicalSamplerSpec kind F ea threshold K_prom k) :
    ∀ L' : Set ι, InNP ea L' → InBPP ea L' :=
  fun _ hNP ↦ hHard.inBPP_of_inNP
    (promise_search_inBPP_of_classical_sampler S.toClassicalTrialHitSpec d_K hd_K_poly hd_K_spec
      hsize) hNP

end StructuralOracleModels

end Papers.arxiv_2608_01121
