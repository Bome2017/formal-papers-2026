module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Divesh Aggarwal, Rishav Gupta, Li Zeyong,
   "Hardness Amplification for (Sparse) LPN", arXiv:2605.10056,
   https://arxiv.org/abs/2605.10056. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_10056.SparseLPN

import CslibFrontier.Probability.PMF.Event
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.ZMod.Basic

/-!
# Approximate-to-Exact Sparse LPN Reduction

This module formalizes Section 5.2 (`new_reduction.tex:1-189`) of
"Hardness Amplification for (Sparse) LPN" (`arXiv:2605.10056`).

## Main definitions

* `Papers.arxiv_2605_10056.exactWeightRows`: set of row indices of exact Hamming weight `σ`.
* `Papers.arxiv_2605_10056.filterExactWeightRows`: the row-filtering reduction keeping the
  first `m` rows of exact Hamming weight `σ` (or returning `none` when fewer than `m` exist).
* `Papers.arxiv_2605_10056.approxToExactSolver`: 1-query solver wrapping an exact-sparse LPN
  solver via `filterExactWeightRows`, together with its explicit `Cslib.OracleComp` program
  `approxToExactProg`.

## Main results

* `Papers.arxiv_2605_10056.approxToExact_success_ge`, `approxToExact_statDist_le`: exact
  conditioning and statistical-distance bounds for the row-filtering reduction.
* `Papers.arxiv_2605_10056.bound_sparse_field`, `bound_sparse_binary`: Lemma `lem:bound_sparse_q`
  (`new_reduction.tex:58-161`) and its sharper $1 - 2^{-3t}$ form.
* `Papers.arxiv_2605_10056.approx_exact_q`, `approx_exact`: Theorem `thm: approx_exact_q` and
  Corollary `thm: approx_exact` (`new_reduction.tex:177-188`).
-/

public section

namespace Papers.arxiv_2605_10056

open Real Matrix Cslib Cslib.Probability Cslib.Probability.PMF
open scoped ENNReal NNReal BigOperators Cslib.Probability.PMF

/-! ### Row-Filtering Reduction and Explicit 1-Query `OracleComp` Program -/

/-- The finset of row indices `i : Fin M` where row `A i` has Hamming weight exactly `σ`. -/
def exactWeightRows {F : Type} [Zero F] [DecidableEq F] {M n : ℕ}
    (σ : ℕ) (A : Matrix (Fin M) (Fin n) F) : Finset (Fin M) :=
  Finset.univ.filter fun i : Fin M ↦ hammingNorm (A i) = σ

/-- Indicator-sum formula for `(exactWeightRows σ A).card`. -/
theorem card_exactWeightRows_eq_sum {F : Type} [Zero F] [DecidableEq F] {M n : ℕ}
    (σ : ℕ) (A : Matrix (Fin M) (Fin n) F) :
    ((exactWeightRows σ A).card : ℝ) =
      ∑ i : Fin M, if hammingNorm (A i) = σ then (1 : ℝ) else 0 := by
  simp [exactWeightRows]

/-- Order-preserving embedding selecting the first `m` indices of a finset `I ⊆ Fin M` of
cardinality at least `m`. -/
def firstIndices {M m : ℕ} (I : Finset (Fin M)) (hcard : m ≤ I.card) : Fin m ↪ Fin M where
  toFun j := I.orderEmbOfFin rfl ⟨j.1, lt_of_lt_of_le j.2 hcard⟩
  inj' _ _ h := Fin.ext (Fin.mk.inj ((I.orderEmbOfFin rfl).injective h))

/-- Every index selected by `firstIndices I hcard` lies in `I`. -/
theorem firstIndices_mem {M m : ℕ} (I : Finset (Fin M)) (hcard : m ≤ I.card) (j : Fin m) :
    firstIndices I hcard j ∈ I :=
  Finset.orderEmbOfFin_mem I rfl ⟨j.1, lt_of_lt_of_le j.2 hcard⟩

private lemma firstIndices_congr {M m : ℕ} {I J : Finset (Fin M)} (hIJ : I = J)
    (hI : m ≤ I.card) (hJ : m ≤ J.card) :
    firstIndices I hI = firstIndices J hJ := by
  subst hIJ; rfl

/-- The row-filtering reduction $\mathcal{R}(A, b)$ (`new_reduction.tex:13-40`): if `A` has at
least `m` rows of Hamming weight exactly `σ`, output the sub-instance consisting of the first `m`
such rows and matching entries of `b`; otherwise output `none` ($\perp$). -/
def filterExactWeightRows {F : Type} [Zero F] [DecidableEq F] {M n : ℕ}
    (m σ : ℕ) (A : Matrix (Fin M) (Fin n) F) (b : Fin M → F) :
    Option (Matrix (Fin m) (Fin n) F × (Fin m → F)) :=
  if h : m ≤ (exactWeightRows σ A).card then
    let emb := firstIndices (exactWeightRows σ A) h
    some (Matrix.of fun j c ↦ A (emb j) c, fun j ↦ b (emb j))
  else
    none

/-- Randomized solver for approximate-sparse LPN obtained by running `filterExactWeightRows` and
calling an exact-sparse LPN solver `alg` once (returning `0` on `none`). -/
noncomputable def approxToExactSolver {F : Type} [Zero F] [DecidableEq F] {M m n : ℕ}
    (σ : ℕ) (alg : (Matrix (Fin m) (Fin n) F × (Fin m → F)) → PMF (Fin n → F)) :
    (Matrix (Fin M) (Fin n) F × (Fin M → F)) → PMF (Fin n → F) :=
  fun x ↦
    match filterExactWeightRows m σ x.1 x.2 with
    | none => PMF.pure 0
    | some x' => alg x'

/-- Single-query oracle interface for an exact-sparse LPN solver. -/
inductive ExactSparseQuery (F : Type) (m n : ℕ) : Type
  /-- Query the exact-sparse LPN solver on `(A', b')`. -/
  | solver (x : Matrix (Fin m) (Fin n) F × (Fin m → F)) : ExactSparseQuery F m n

/-- Oracle specification for `ExactSparseQuery`. -/
abbrev exactSparseSpec (F : Type) (m n : ℕ) : OracleSpec (ExactSparseQuery F m n)
  | .solver _ => Fin n → F

/-- Explicit `Cslib.OracleComp` program implementing `approxToExactSolver`. -/
def approxToExactProg {F : Type} [Zero F] [DecidableEq F] {M n : ℕ}
    (m σ : ℕ) (x : Matrix (Fin M) (Fin n) F × (Fin M → F)) :
    OracleComp (exactSparseSpec F m n) (Fin n → F) :=
  match filterExactWeightRows m σ x.1 x.2 with
  | none => pure 0
  | some x' => OracleComp.query (spec := exactSparseSpec F m n) (.solver x')

/-- Query-cost model charging `1` per exact-sparse oracle query. -/
@[expose] def exactSparseQueryCost {F : Type} {m n : ℕ} : ExactSparseQuery F m n → ℕ
  | .solver _ => 1

/-- Interpretation handler answering `ExactSparseQuery` with `alg`. -/
noncomputable def exactSparseHandler {F : Type} {m n : ℕ}
    (alg : (Matrix (Fin m) (Fin n) F × (Fin m → F)) → PMF (Fin n → F)) :
    (q : ExactSparseQuery F m n) → PMF (exactSparseSpec F m n q)
  | .solver x' => alg x'

/-- `approxToExactProg` makes at most `1` query to the exact-sparse oracle. -/
theorem approxToExactProg_cost {F : Type} [Zero F] [DecidableEq F] {M n : ℕ}
    (m σ : ℕ) (x : Matrix (Fin M) (Fin n) F × (Fin M → F)) :
    OracleComp.IsCostBounded (exactSparseQueryCost (F := F) (m := m) (n := n))
      (approxToExactProg m σ x) 1 := by
  unfold approxToExactProg
  cases filterExactWeightRows m σ x.1 x.2 with
  | none =>
    exact OracleComp.IsCostBounded.pure (spec := exactSparseSpec F m n)
      (cost := exactSparseQueryCost) 0 1
  | some x' =>
    simpa [exactSparseQueryCost] using
      OracleComp.IsCostBounded.query (spec := exactSparseSpec F m n)
        (cost := exactSparseQueryCost) (ExactSparseQuery.solver x')

/-- Interpreting `approxToExactProg` under `exactSparseHandler alg` reproduces
`approxToExactSolver σ alg`. -/
theorem interpret_approxToExactProg {F : Type} [Zero F] [DecidableEq F] {M n : ℕ}
    (m σ : ℕ) (alg : (Matrix (Fin m) (Fin n) F × (Fin m → F)) → PMF (Fin n → F))
    (x : Matrix (Fin M) (Fin n) F × (Fin M → F)) :
    OracleComp.interpret (exactSparseHandler alg) (approxToExactProg m σ x) =
      approxToExactSolver σ alg x := by
  unfold approxToExactProg approxToExactSolver
  cases filterExactWeightRows m σ x.1 x.2 with
  | none => rfl
  | some x' =>
    rw [OracleComp.interpret_query]
    rfl

/-! ### Exact Conditioning and Statistical Distance of Row Filtering -/

private noncomputable def splitFunEquiv {M m : ℕ} (emb : Fin m ↪ Fin M) (α : Type*) :
    (Fin M → α) ≃ (Fin m → α) × ({i : Fin M // i ∉ Finset.univ.image emb} → α) where
  toFun f := (fun j ↦ f (emb j), fun i ↦ f i.1)
  invFun p i :=
    if h : ∃ j : Fin m, emb j = i then
      p.1 (Classical.choose h)
    else
      p.2 ⟨i, fun hm ↦ by
        rcases Finset.mem_image.mp hm with ⟨j, _, rfl⟩
        exact h ⟨j, rfl⟩⟩
  left_inv f := by
    funext i
    by_cases h : ∃ j : Fin m, emb j = i
    · simp only [h, ↓reduceDIte]
      rw [Classical.choose_spec h]
    · simp only [h, ↓reduceDIte]
  right_inv p := by
    ext j
    · have h : ∃ j' : Fin m, emb j' = emb j := ⟨j, rfl⟩
      simp only [h, ↓reduceDIte]
      exact congrArg p.1 (emb.injective (Classical.choose_spec h))
    · have h : ¬ ∃ j' : Fin m, emb j' = j.1 := by
        rintro ⟨j', hj'⟩
        exact j.2 (Finset.mem_image.mpr ⟨j', Finset.mem_univ _, hj'⟩)
      simp only [h, ↓reduceDIte]

private noncomputable def splitMatrixEquiv {M m : ℕ} (emb : Fin m ↪ Fin M) (F : Type) (n : ℕ) :
    Matrix (Fin M) (Fin n) F ≃
      Matrix (Fin m) (Fin n) F × ({i : Fin M // i ∉ Finset.univ.image emb} → Fin n → F) where
  toFun A := (Matrix.of fun j c ↦ A (emb j) c, fun i ↦ A i.1)
  invFun p := Matrix.of fun i c ↦
    if h : ∃ j : Fin m, emb j = i then
      p.1 (Classical.choose h) c
    else
      p.2 ⟨i, fun hm ↦ by
        rcases Finset.mem_image.mp hm with ⟨j, _, rfl⟩
        exact h ⟨j, rfl⟩⟩ c
  left_inv A := by
    ext i c
    simp only [Matrix.of_apply]
    by_cases h : ∃ j : Fin m, emb j = i
    · simp only [h, ↓reduceDIte]
      rw [Classical.choose_spec h]
    · simp only [h, ↓reduceDIte]
  right_inv p := by
    refine Prod.ext ?_ ?_
    · ext j c
      have h : ∃ j' : Fin m, emb j' = emb j := ⟨j, rfl⟩
      simp only [Matrix.of_apply, h, ↓reduceDIte]
      rw [emb.injective (Classical.choose_spec h)]
    · funext i c
      have h : ¬ ∃ j' : Fin m, emb j' = i.1 := by
        rintro ⟨j', hj'⟩
        exact i.2 (Finset.mem_image.mpr ⟨j', Finset.mem_univ _, hj'⟩)
      simp only [Matrix.of_apply, h, ↓reduceDIte]

private lemma prod_splitFun {M m : ℕ} {α β : Type*} [CommMonoid β]
    (emb : Fin m ↪ Fin M) (g : α → β) (f : Fin M → α) :
    (∏ i : Fin M, g (f i)) =
      (∏ j : Fin m, g (f (emb j))) *
        ∏ i : {i : Fin M // i ∉ Finset.univ.image emb}, g (f i.1) := by
  classical
  let S : Finset (Fin M) := Finset.univ.image emb
  rw [← Finset.prod_mul_prod_compl S (fun i ↦ g (f i))]
  congr 1
  · exact Finset.prod_image fun a _ b _ h ↦ emb.injective h
  · rw [← Finset.prod_coe_sort Sᶜ (fun i ↦ g (f i))]
    refine Fintype.prod_equiv
      { toFun := fun x ↦ ⟨x.1, Finset.mem_compl.mp x.2⟩
        invFun := fun x ↦ ⟨x.1, Finset.mem_compl.mpr x.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl } _ _ (fun _ ↦ rfl)

private lemma mulVec_restrict {F : Type} [CommRing F] {M m n : ℕ}
    (emb : Fin m ↪ Fin M) (A : Matrix (Fin M) (Fin n) F)
    (s : Fin n → F) (e : Fin M → F) :
    (fun j : Fin m ↦ (A *ᵥ s + e) (emb j)) =
      (Matrix.of fun j c ↦ A (emb j) c) *ᵥ s + fun j ↦ e (emb j) := by
  funext j
  simp [Matrix.mulVec, dotProduct]

private lemma exactWeightRows_eq_iff_split {F : Type} [Zero F] [DecidableEq F] {M m n : ℕ}
    {σ : ℕ} (I : Finset (Fin M)) (hI : m ≤ I.card) (A : Matrix (Fin M) (Fin n) F) :
    exactWeightRows σ A = I ↔
      (∀ j : Fin m, hammingNorm (A (firstIndices I hI j)) = σ) ∧
      (∀ i : {i : Fin M // i ∉ Finset.univ.image (firstIndices I hI)},
        hammingNorm (A i.1) = σ ↔ i.1 ∈ I) := by
  constructor
  · intro h
    refine ⟨fun j ↦ ?_, fun i ↦ ?_⟩
    · have hj : firstIndices I hI j ∈ exactWeightRows σ A := by
        rw [h]; exact firstIndices_mem I hI j
      exact (Finset.mem_filter.mp hj).2
    · have hmem : i.1 ∈ exactWeightRows σ A ↔ i.1 ∈ I := by rw [h]
      simpa [exactWeightRows] using hmem
  · rintro ⟨hin, hout⟩
    ext i
    simp only [exactWeightRows, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases him : i ∈ Finset.univ.image (firstIndices I hI)
    · rcases Finset.mem_image.mp him with ⟨j, _, rfl⟩
      exact ⟨fun _ ↦ firstIndices_mem I hI j, fun _ ↦ hin j⟩
    · exact hout ⟨i, him⟩

/-- Elementary bound: `q * σ ≤ (q - 1) * n` with `2 ≤ q` and `0 < n` implies `σ < n`. -/
theorem lt_of_card_mul_le {q n σ : ℕ} (hq : 2 ≤ q) (hn : 0 < n)
    (hσ : q * σ ≤ (q - 1) * n) : σ < n := by
  have h1 : (q - 1) * n < q * n := Nat.mul_lt_mul_of_pos_right (by omega) hn
  exact Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt hσ h1)

private lemma rowDist_eq_mul_exactWeight {F : Type} [Fintype F] [Zero F] [DecidableEq F]
    {n σ : ℕ} (hσ : σ ≤ n) (hq : 2 ≤ Fintype.card F)
    (rowDist : PMF (Fin n → F))
    (hunif : ∃ c : ℝ≥0∞, ∀ v : Fin n → F, hammingNorm v = σ → rowDist v = c) :
    let p_hit : ℝ≥0∞ := rowDist.toOuterMeasure {v | hammingNorm v = σ}
    ∀ v : Fin n → F, hammingNorm v = σ →
      rowDist v = p_hit * exactWeightRowDist F n σ hσ hq v := by
  classical
  rcases hunif with ⟨c, hc⟩
  intro p_hit v hv
  have hcard_pos : 0 < hammingSphereCard F n σ := by
    rw [← card_exactWeightFinset]
    exact (exactWeightFinset_nonempty hσ hq).card_pos
  have hcard_ne0 : (hammingSphereCard F n σ : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast hcard_pos.ne'
  have hcard_top : (hammingSphereCard F n σ : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hphit : p_hit = (hammingSphereCard F n σ : ℝ≥0∞) * c := by
    dsimp [p_hit]
    rw [PMF.toOuterMeasure_apply, tsum_fintype]
    calc (∑ w : Fin n → F, Set.indicator {v | hammingNorm v = σ} rowDist w)
        = ∑ w : Fin n → F, if w ∈ exactWeightFinset F n σ then rowDist w else 0 := by
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          by_cases hw : hammingNorm w = σ
          · simp [Set.indicator, hw, mem_exactWeightFinset]
          · simp [Set.indicator, hw, mem_exactWeightFinset]
      _ = ∑ w ∈ exactWeightFinset F n σ, rowDist w := by
          rw [Finset.sum_ite_mem, Finset.univ_inter]
      _ = ∑ _w ∈ exactWeightFinset F n σ, c :=
          Finset.sum_congr rfl fun w hw ↦ hc w (mem_exactWeightFinset.mp hw)
      _ = (hammingSphereCard F n σ : ℝ≥0∞) * c := by
          rw [Finset.sum_const, card_exactWeightFinset, nsmul_eq_mul]
  rw [exactWeightRowDist_apply hσ hq, ite_eq_left_iff.mpr (fun h ↦ absurd hv h), hphit,
    mul_comm (hammingSphereCard F n σ : ℝ≥0∞), mul_assoc,
    ENNReal.mul_inv_cancel hcard_ne0 hcard_top, mul_one, hc v hv]

private lemma filtered_event_mass {F : Type} [CommRing F] [Fintype F] [DecidableEq F]
    {M m n σ : ℕ} (hσ : σ ≤ n) (hq : 2 ≤ Fintype.card F)
    (rowDist : PMF (Fin n → F))
    (hunif : ∃ c : ℝ≥0∞, ∀ v : Fin n → F, hammingNorm v = σ → rowDist v = c)
    (I : Finset (Fin M)) (hI : m ≤ I.card) :
    let emb := firstIndices I hI
    let p_hit : ℝ≥0∞ := rowDist.toOuterMeasure {v | hammingNorm v = σ}
    let W_out : ℝ≥0∞ :=
      ∑ A_out : {i : Fin M // i ∉ Finset.univ.image emb} → Fin n → F,
        if ∀ i, hammingNorm (A_out i) = σ ↔ i.1 ∈ I then
          ∏ i, rowDist (A_out i)
        else 0
    (∀ A : Matrix (Fin M) (Fin n) F,
      (if exactWeightRows σ A = I then lpnMatrixPMF rowDist M A else 0) =
        p_hit ^ m *
          lpnMatrixPMF (exactWeightRowDist F n σ hσ hq) m (Matrix.of fun j c ↦ A (emb j) c) *
          (if ∀ i : {i : Fin M // i ∉ Finset.univ.image emb},
              hammingNorm (A i.1) = σ ↔ i.1 ∈ I then
            ∏ i : {i : Fin M // i ∉ Finset.univ.image emb}, rowDist (A i.1)
          else 0)) ∧
    (lpnMatrixPMF rowDist M).toOuterMeasure {A | exactWeightRows σ A = I} = p_hit ^ m * W_out := by
  classical
  intro emb p_hit W_out
  have hrow := rowDist_eq_mul_exactWeight hσ hq rowDist hunif
  have hpoint : ∀ A : Matrix (Fin M) (Fin n) F,
      (if exactWeightRows σ A = I then lpnMatrixPMF rowDist M A else 0) =
        p_hit ^ m *
          lpnMatrixPMF (exactWeightRowDist F n σ hσ hq) m (Matrix.of fun j c ↦ A (emb j) c) *
          (if ∀ i : {i : Fin M // i ∉ Finset.univ.image emb},
              hammingNorm (A i.1) = σ ↔ i.1 ∈ I then
            ∏ i : {i : Fin M // i ∉ Finset.univ.image emb}, rowDist (A i.1)
          else 0) := by
    intro A
    by_cases hA : exactWeightRows σ A = I
    · rcases (exactWeightRows_eq_iff_split I hI A).mp hA with ⟨hin, hout⟩
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hA h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hout h),
        lpnMatrixPMF_apply, prod_splitFun emb rowDist A]
      have hprod_in : (∏ j : Fin m, rowDist (A (emb j))) =
          p_hit ^ m *
            lpnMatrixPMF (exactWeightRowDist F n σ hσ hq) m (Matrix.of fun j c ↦ A (emb j) c) := by
        rw [lpnMatrixPMF_apply]
        calc (∏ j : Fin m, rowDist (A (emb j)))
            = ∏ j : Fin m, (p_hit * exactWeightRowDist F n σ hσ hq (A (emb j))) :=
              Finset.prod_congr rfl fun j _ ↦ hrow (A (emb j)) (hin j)
          _ = (∏ _j : Fin m, p_hit) * ∏ j : Fin m, exactWeightRowDist F n σ hσ hq (A (emb j)) :=
              Finset.prod_mul_distrib
          _ = p_hit ^ m *
                ∏ j : Fin m, exactWeightRowDist F n σ hσ hq
                  ((Matrix.of fun j c ↦ A (emb j) c) j) := by
              rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
              rfl
      rw [hprod_in]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hA)]
      by_cases hout : ∀ i : {i : Fin M // i ∉ Finset.univ.image emb},
          hammingNorm (A i.1) = σ ↔ i.1 ∈ I
      · have hnot_in : ¬ ∀ j : Fin m, hammingNorm (A (emb j)) = σ := fun hin ↦
          hA ((exactWeightRows_eq_iff_split I hI A).mpr ⟨hin, hout⟩)
        push Not at hnot_in
        rcases hnot_in with ⟨j₀, hj₀⟩
        have hzero : lpnMatrixPMF (exactWeightRowDist F n σ hσ hq) m
            (Matrix.of fun j c ↦ A (emb j) c) = 0 := by
          rw [lpnMatrixPMF_apply]
          refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
          change exactWeightRowDist F n σ hσ hq (A (emb j₀)) = 0
          rw [exactWeightRowDist_apply hσ hq, ite_eq_right_iff.mpr (fun h ↦ absurd h hj₀)]
        simp [hzero]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hout), mul_zero]
  refine ⟨hpoint, ?_⟩
  rw [PMF.toOuterMeasure_apply, tsum_fintype]
  have hsum_eq :
      (∑ A : Matrix (Fin M) (Fin n) F,
        Set.indicator {A | exactWeightRows σ A = I} (lpnMatrixPMF rowDist M) A) =
      ∑ A : Matrix (Fin M) (Fin n) F,
        if exactWeightRows σ A = I then lpnMatrixPMF rowDist M A else 0 := by
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    by_cases h : exactWeightRows σ A = I <;> simp [Set.indicator, h]
  rw [hsum_eq]
  simp_rw [hpoint]
  have heq := Fintype.sum_equiv (splitMatrixEquiv emb F n)
    (fun A : Matrix (Fin M) (Fin n) F ↦
      p_hit ^ m *
        lpnMatrixPMF (exactWeightRowDist F n σ hσ hq) m (Matrix.of fun j c ↦ A (emb j) c) *
        (if ∀ i : {i : Fin M // i ∉ Finset.univ.image emb},
            hammingNorm (A i.1) = σ ↔ i.1 ∈ I then
          ∏ i : {i : Fin M // i ∉ Finset.univ.image emb}, rowDist (A i.1)
        else 0))
    (fun p : Matrix (Fin m) (Fin n) F × ({i : Fin M // i ∉ Finset.univ.image emb} → Fin n → F) ↦
      p_hit ^ m * lpnMatrixPMF (exactWeightRowDist F n σ hσ hq) m p.1 *
        (if ∀ i, hammingNorm (p.2 i) = σ ↔ i.1 ∈ I then ∏ i, rowDist (p.2 i) else 0))
    (fun _ ↦ rfl)
  rw [heq, Fintype.sum_prod_type]
  have hsum_in : (∑ A_in : Matrix (Fin m) (Fin n) F,
      lpnMatrixPMF (exactWeightRowDist F n σ hσ hq) m A_in) = 1 := by
    simpa [tsum_fintype] using (lpnMatrixPMF (exactWeightRowDist F n σ hσ hq) m).tsum_coe
  calc ∑ A_in : Matrix (Fin m) (Fin n) F,
        ∑ A_out : {i : Fin M // i ∉ Finset.univ.image emb} → Fin n → F,
          p_hit ^ m * lpnMatrixPMF (exactWeightRowDist F n σ hσ hq) m A_in *
            (if ∀ i, hammingNorm (A_out i) = σ ↔ i.1 ∈ I then ∏ i, rowDist (A_out i) else 0)
      = ∑ A_in : Matrix (Fin m) (Fin n) F,
          (p_hit ^ m * lpnMatrixPMF (exactWeightRowDist F n σ hσ hq) m A_in) * W_out := by
        refine Finset.sum_congr rfl fun A_in _ ↦ ?_
        rw [← Finset.mul_sum]
    _ = (∑ A_in : Matrix (Fin m) (Fin n) F,
          p_hit ^ m * lpnMatrixPMF (exactWeightRowDist F n σ hσ hq) m A_in) * W_out := by
        rw [← Finset.sum_mul]
    _ = p_hit ^ m * (∑ A_in : Matrix (Fin m) (Fin n) F,
          lpnMatrixPMF (exactWeightRowDist F n σ hσ hq) m A_in) * W_out := by
        rw [← Finset.mul_sum]
    _ = p_hit ^ m * W_out := by rw [hsum_in, mul_one]

/-- Shared `E_I` factorization for expectations over filtered instances: for any weight function
`g : (Matrix (Fin m) (Fin n) F × (Fin m → F)) → (Fin n → F) → ℝ≥0∞` and any `rowDist` uniform on
`exactWeightFinset F n σ`, restricting `(A, s, e)` to `{A | m ≤ (exactWeightRows σ A).card}` gives
exact mass `p_good * E_{exact}[g (A', A' s + e') s]`. -/
private lemma filtered_expectation_eq {F : Type} [CommRing F] [Fintype F] [Nonempty F]
    [DecidableEq F] {M m n σ : ℕ} (hσ : σ ≤ n) (hq : 2 ≤ Fintype.card F)
    (rowDist : PMF (Fin n → F)) (errDist : PMF F)
    (hunif : ∃ c : ℝ≥0∞, ∀ v : Fin n → F, hammingNorm v = σ → rowDist v = c)
    (g : (Matrix (Fin m) (Fin n) F × (Fin m → F)) → (Fin n → F) → ℝ≥0∞) :
    (lpnMatrixPMF rowDist M).toOuterMeasure {A | m ≤ (exactWeightRows σ A).card} *
        (∑ A' : Matrix (Fin m) (Fin n) F,
          lpnMatrixPMF (exactWeightRowDist F n σ hσ hq) m A' *
            ∑ s : Fin n → F, PMF.uniformOfFintype (Fin n → F) s *
              ∑ e' : Fin m → F, PMF.iid errDist m e' * g (A', A' *ᵥ s + e') s) =
      ∑ A : Matrix (Fin M) (Fin n) F,
        (if m ≤ (exactWeightRows σ A).card then lpnMatrixPMF rowDist M A else 0) *
          ∑ s : Fin n → F, PMF.uniformOfFintype (Fin n → F) s *
            ∑ e : Fin M → F, PMF.iid errDist M e *
              match filterExactWeightRows m σ A (A *ᵥ s + e) with
              | none => 0
              | some x' => g x' s := by
  classical
  let goodSets : Finset (Finset (Fin M)) := Finset.univ.filter fun I ↦ m ≤ I.card
  have hprob_part :
      (lpnMatrixPMF rowDist M).toOuterMeasure {A | m ≤ (exactWeightRows σ A).card} =
        ∑ I ∈ goodSets, (lpnMatrixPMF rowDist M).toOuterMeasure {A | exactWeightRows σ A = I} := by
    simp_rw [PMF.toOuterMeasure_apply, tsum_fintype]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    by_cases hA : m ≤ (exactWeightRows σ A).card
    · have hmem : exactWeightRows σ A ∈ goodSets :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA⟩
      rw [Finset.sum_eq_single (exactWeightRows σ A)]
      · simp [Set.indicator, hA]
      · intro I _ hne; simp [Set.indicator, Ne.symm hne]
      · intro h; exact absurd hmem h
    · simp only [Set.indicator, Set.mem_ofPred_eq, hA, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun I hI ↦ ?_
      have hne : exactWeightRows σ A ≠ I := by
        intro heq; exact hA (heq ▸ (Finset.mem_filter.mp hI).2)
      simp [hne]
  have hterm_I : ∀ I ∈ goodSets,
      (lpnMatrixPMF rowDist M).toOuterMeasure {A | exactWeightRows σ A = I} *
          (∑ A' : Matrix (Fin m) (Fin n) F,
            lpnMatrixPMF (exactWeightRowDist F n σ hσ hq) m A' *
              ∑ s : Fin n → F, PMF.uniformOfFintype (Fin n → F) s *
                ∑ e' : Fin m → F, PMF.iid errDist m e' * g (A', A' *ᵥ s + e') s) =
        ∑ A : Matrix (Fin M) (Fin n) F,
          (if exactWeightRows σ A = I then lpnMatrixPMF rowDist M A else 0) *
            ∑ s : Fin n → F, PMF.uniformOfFintype (Fin n → F) s *
              ∑ e : Fin M → F, PMF.iid errDist M e *
                match filterExactWeightRows m σ A (A *ᵥ s + e) with
                | none => 0
                | some x' => g x' s := by
    intro I hI_mem
    have hI : m ≤ I.card := (Finset.mem_filter.mp hI_mem).2
    let emb := firstIndices I hI
    rcases filtered_event_mass hσ hq rowDist hunif I hI with ⟨hpoint, hmass⟩
    rw [hmass]
    have hinner : ∀ A : Matrix (Fin M) (Fin n) F,
        exactWeightRows σ A = I →
        (∑ s : Fin n → F, PMF.uniformOfFintype (Fin n → F) s *
          ∑ e : Fin M → F, PMF.iid errDist M e *
            match filterExactWeightRows m σ A (A *ᵥ s + e) with
            | none => 0
            | some x' => g x' s) =
        ∑ s : Fin n → F, PMF.uniformOfFintype (Fin n → F) s *
          ∑ e_in : Fin m → F, PMF.iid errDist m e_in *
            g (Matrix.of (fun j c ↦ A (emb j) c),
              (Matrix.of (fun j c ↦ A (emb j) c)) *ᵥ s + e_in) s := by
      intro A hA
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      congr 1
      have hcardA : m ≤ (exactWeightRows σ A).card := by rw [hA]; exact hI
      have hemb_eq : firstIndices (exactWeightRows σ A) hcardA = emb :=
        firstIndices_congr hA hcardA hI
      have hfilt : ∀ e : Fin M → F,
          (match filterExactWeightRows m σ A (A *ᵥ s + e) with
            | none => 0
            | some x' => g x' s) =
            g (Matrix.of (fun j c ↦ A (emb j) c),
              (Matrix.of (fun j c ↦ A (emb j) c)) *ᵥ s + fun j ↦ e (emb j)) s := by
        intro e
        simp only [filterExactWeightRows, hcardA, ↓reduceDIte, hemb_eq, mulVec_restrict]
      simp_rw [hfilt]
      have heq_e := Fintype.sum_equiv (splitFunEquiv emb F)
        (fun e : Fin M → F ↦ PMF.iid errDist M e *
          g (Matrix.of (fun j c ↦ A (emb j) c),
            (Matrix.of (fun j c ↦ A (emb j) c)) *ᵥ s + fun j ↦ e (emb j)) s)
        (fun p : (Fin m → F) × ({i : Fin M // i ∉ Finset.univ.image emb} → F) ↦
          (PMF.iid errDist m p.1 * ∏ i, errDist (p.2 i)) *
            g (Matrix.of (fun j c ↦ A (emb j) c),
              (Matrix.of (fun j c ↦ A (emb j) c)) *ᵥ s + p.1) s)
        (fun e ↦ by
          congr 1
          simp only [PMF.iid_apply, splitFunEquiv, Equiv.coe_fn_mk]
          exact prod_splitFun emb (fun x ↦ errDist x) e)
      rw [heq_e, Fintype.sum_prod_type]
      have hout_one :
          (∑ e_out : {i : Fin M // i ∉ Finset.univ.image emb} → F,
            ∏ i : {i : Fin M // i ∉ Finset.univ.image emb}, errDist (e_out i)) = 1 := by
        rw [← Fintype.prod_sum]
        refine Finset.prod_eq_one fun _ _ ↦ ?_
        simpa [tsum_fintype] using errDist.tsum_coe
      refine Finset.sum_congr rfl fun e_in _ ↦ ?_
      calc (∑ e_out : {i : Fin M // i ∉ Finset.univ.image emb} → F,
            (PMF.iid errDist m e_in * ∏ i, errDist (e_out i)) *
              g (Matrix.of (fun j c ↦ A (emb j) c),
                (Matrix.of (fun j c ↦ A (emb j) c)) *ᵥ s + e_in) s)
          = (PMF.iid errDist m e_in *
              g (Matrix.of (fun j c ↦ A (emb j) c),
                (Matrix.of (fun j c ↦ A (emb j) c)) *ᵥ s + e_in) s) *
              ∑ e_out : {i : Fin M // i ∉ Finset.univ.image emb} → F,
                ∏ i, errDist (e_out i) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun e_out _ ↦ ?_
            ring
        _ = PMF.iid errDist m e_in *
              g (Matrix.of (fun j c ↦ A (emb j) c),
                (Matrix.of (fun j c ↦ A (emb j) c)) *ᵥ s + e_in) s := by
            rw [hout_one, mul_one]
    have hreplace :
        (∑ A : Matrix (Fin M) (Fin n) F,
          (if exactWeightRows σ A = I then lpnMatrixPMF rowDist M A else 0) *
            ∑ s : Fin n → F, PMF.uniformOfFintype (Fin n → F) s *
              ∑ e : Fin M → F, PMF.iid errDist M e *
                match filterExactWeightRows m σ A (A *ᵥ s + e) with
                | none => 0
                | some x' => g x' s) =
        ∑ A : Matrix (Fin M) (Fin n) F,
          (if exactWeightRows σ A = I then lpnMatrixPMF rowDist M A else 0) *
            ∑ s : Fin n → F, PMF.uniformOfFintype (Fin n → F) s *
              ∑ e_in : Fin m → F, PMF.iid errDist m e_in *
                g (Matrix.of (fun j c ↦ A (emb j) c),
                  (Matrix.of (fun j c ↦ A (emb j) c)) *ᵥ s + e_in) s := by
      refine Finset.sum_congr rfl fun A _ ↦ ?_
      by_cases hA : exactWeightRows σ A = I
      · rw [hinner A hA]
      · simp [hA]
    rw [hreplace]
    simp_rw [hpoint]
    have heq_A := Fintype.sum_equiv (splitMatrixEquiv emb F n)
      (fun A : Matrix (Fin M) (Fin n) F ↦
        rowDist.toOuterMeasure {v | hammingNorm v = σ} ^ m *
          lpnMatrixPMF (exactWeightRowDist F n σ hσ hq) m (Matrix.of fun j c ↦ A (emb j) c) *
          (if ∀ i : {i : Fin M // i ∉ Finset.univ.image emb},
              hammingNorm (A i.1) = σ ↔ i.1 ∈ I then
            ∏ i : {i : Fin M // i ∉ Finset.univ.image emb}, rowDist (A i.1)
          else 0) *
          ∑ s : Fin n → F, PMF.uniformOfFintype (Fin n → F) s *
            ∑ e_in : Fin m → F, PMF.iid errDist m e_in *
              g (Matrix.of (fun j c ↦ A (emb j) c),
                (Matrix.of (fun j c ↦ A (emb j) c)) *ᵥ s + e_in) s)
      (fun p : Matrix (Fin m) (Fin n) F ×
          ({i : Fin M // i ∉ Finset.univ.image emb} → Fin n → F) ↦
        rowDist.toOuterMeasure {v | hammingNorm v = σ} ^ m *
          lpnMatrixPMF (exactWeightRowDist F n σ hσ hq) m p.1 *
          (if ∀ i, hammingNorm (p.2 i) = σ ↔ i.1 ∈ I then ∏ i, rowDist (p.2 i) else 0) *
          ∑ s : Fin n → F, PMF.uniformOfFintype (Fin n → F) s *
            ∑ e_in : Fin m → F, PMF.iid errDist m e_in *
              g (p.1, p.1 *ᵥ s + e_in) s)
      (fun _ ↦ rfl)
    rw [heq_A, Fintype.sum_prod_type]
    symm
    calc ∑ A_in : Matrix (Fin m) (Fin n) F,
          ∑ A_out : {i : Fin M // i ∉ Finset.univ.image emb} → Fin n → F,
            rowDist.toOuterMeasure {v | hammingNorm v = σ} ^ m *
              lpnMatrixPMF (exactWeightRowDist F n σ hσ hq) m A_in *
              (if ∀ i, hammingNorm (A_out i) = σ ↔ i.1 ∈ I then
                ∏ i, rowDist (A_out i) else 0) *
              ∑ s : Fin n → F, PMF.uniformOfFintype (Fin n → F) s *
                ∑ e_in : Fin m → F, PMF.iid errDist m e_in *
                  g (A_in, A_in *ᵥ s + e_in) s
        = ∑ A_in : Matrix (Fin m) (Fin n) F,
            (rowDist.toOuterMeasure {v | hammingNorm v = σ} ^ m *
              (∑ A_out : {i : Fin M // i ∉ Finset.univ.image emb} → Fin n → F,
                if ∀ i, hammingNorm (A_out i) = σ ↔ i.1 ∈ I then
                  ∏ i, rowDist (A_out i) else 0)) *
              (lpnMatrixPMF (exactWeightRowDist F n σ hσ hq) m A_in *
                ∑ s : Fin n → F, PMF.uniformOfFintype (Fin n → F) s *
                  ∑ e_in : Fin m → F, PMF.iid errDist m e_in *
                    g (A_in, A_in *ᵥ s + e_in) s) := by
          refine Finset.sum_congr rfl fun A_in _ ↦ ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun A_out _ ↦ ?_
          ring
      _ = (rowDist.toOuterMeasure {v | hammingNorm v = σ} ^ m *
            ∑ A_out : {i : Fin M // i ∉ Finset.univ.image emb} → Fin n → F,
              if ∀ i, hammingNorm (A_out i) = σ ↔ i.1 ∈ I then
                ∏ i, rowDist (A_out i) else 0) *
            ∑ A_in : Matrix (Fin m) (Fin n) F,
              lpnMatrixPMF (exactWeightRowDist F n σ hσ hq) m A_in *
                ∑ s : Fin n → F, PMF.uniformOfFintype (Fin n → F) s *
                  ∑ e_in : Fin m → F, PMF.iid errDist m e_in *
                    g (A_in, A_in *ᵥ s + e_in) s := by
          rw [← Finset.mul_sum]
  rw [hprob_part, Finset.sum_mul, Finset.sum_congr rfl hterm_I, Finset.sum_comm]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  rw [← Finset.sum_mul]
  congr 1
  by_cases hA : m ≤ (exactWeightRows σ A).card
  · have hmem : exactWeightRows σ A ∈ goodSets :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA⟩
    rw [Finset.sum_eq_single (exactWeightRows σ A)]
    · simp [hA]
    · intro I _ hne; simp [Ne.symm hne]
    · intro h; exact absurd hmem h
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hA)]
    refine Finset.sum_eq_zero fun I hI ↦ ?_
    have hne : exactWeightRows σ A ≠ I := by
      intro heq; exact hA (heq ▸ (Finset.mem_filter.mp hI).2)
    simp [hne]

/-- Exact conditioning lower bound for `approxToExactSolver` (`new_reduction.tex:41-55`):
for any row distribution `rowDist` that is uniform on `exactWeightFinset F n σ`, the success
probability of `approxToExactSolver σ alg` on `lpnProblem M n rowDist errDist` is at least
`(1 - β) * successProb (lpnProblem m n (exactWeightRowDist F n σ hσ hq) errDist) alg`,
where `1 - β = Pr[m ≤ (exactWeightRows σ A).card]`. -/
theorem approxToExact_success_ge {F : Type} [CommRing F] [Fintype F] [Nonempty F] [DecidableEq F]
    {M m n σ : ℕ} (hσ : σ ≤ n) (hq : 2 ≤ Fintype.card F)
    (rowDist : PMF (Fin n → F)) (errDist : PMF F)
    (hunif : ∃ c : ℝ≥0∞, ∀ v : Fin n → F, hammingNorm v = σ → rowDist v = c)
    (alg : (Matrix (Fin m) (Fin n) F × (Fin m → F)) → PMF (Fin n → F)) :
    ((lpnMatrixPMF rowDist M).toOuterMeasure {A | m ≤ (exactWeightRows σ A).card}).toReal *
        successProb (lpnProblem m n (exactWeightRowDist F n σ hσ hq) errDist) alg ≤
      successProb (lpnProblem M n rowDist errDist) (approxToExactSolver σ alg) := by
  classical
  have hexp_eq : ∀ {r : ℕ} (rD : PMF (Fin n → F))
      (a : (Matrix (Fin r) (Fin n) F × (Fin r → F)) → PMF (Fin n → F)),
      (lpnProblem r n rD errDist).experiment a true =
        ∑ A : Matrix (Fin r) (Fin n) F,
          lpnMatrixPMF rD r A *
            ∑ s : Fin n → F, PMF.uniformOfFintype (Fin n → F) s *
              ∑ e : Fin r → F, PMF.iid errDist r e * a (A, A *ᵥ s + e) s := by
    intro r rD a
    rw [DistributionalSearchProblem.experiment, PMF.bind_apply, tsum_fintype,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    rw [Fintype.sum_prod_type]
    symm
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    have hmap : ((a ((lpnProblem r n rD errDist).observe (A, s, e))).map
        (fun s' ↦ @decide ((lpnProblem r n rD errDist).accepts (A, s, e) s')
          (Classical.propDecidable _))) true = a (A, A *ᵥ s + e) s := by
      rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single s]
      · simp only [lpnProblem_observe, lpnProblem_accepts, decide_true, ↓reduceIte]
      · intro s' _ hs'; simp [lpnProblem_accepts, hs']
      · intro h; exact absurd (Finset.mem_univ _) h
    change lpnMatrixPMF rD r A *
        (PMF.uniformOfFintype (Fin n → F) s * (PMF.iid errDist r e * a (A, A *ᵥ s + e) s)) =
      lpnSampleDist r n rD errDist (A, s, e) *
        ((a ((lpnProblem r n rD errDist).observe (A, s, e))).map
          (fun s' ↦ @decide ((lpnProblem r n rD errDist).accepts (A, s, e) s')
            (Classical.propDecidable _))) true
    rw [hmap, lpnSampleDist_apply]
    ring
  have hgoal_enn :
      (lpnMatrixPMF rowDist M).toOuterMeasure {A | m ≤ (exactWeightRows σ A).card} *
          (lpnProblem m n (exactWeightRowDist F n σ hσ hq) errDist).experiment alg true ≤
        (lpnProblem M n rowDist errDist).experiment (approxToExactSolver σ alg) true := by
    rw [hexp_eq, hexp_eq,
      filtered_expectation_eq hσ hq rowDist errDist hunif (fun x' s ↦ alg x' s)]
    refine Finset.sum_le_sum fun A _ ↦ ?_
    by_cases hA : m ≤ (exactWeightRows σ A).card
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hA h)]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ ↦
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ ↦
          mul_le_mul_of_nonneg_left ?_ bot_le) bot_le) bot_le
      simp only [approxToExactSolver]
      cases filterExactWeightRows m σ A (A *ᵥ s + e) with
      | none => exact bot_le
      | some x' => exact le_rfl
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hA), zero_mul]
      exact bot_le
  have hne :
      (lpnProblem M n rowDist errDist).experiment (approxToExactSolver σ alg) true ≠ ⊤ :=
    PMF.apply_ne_top _ _
  have hto := ENNReal.toReal_mono hne hgoal_enn
  rw [ENNReal.toReal_mul] at hto
  exact hto

/-- Exact statistical-distance bound for `filterExactWeightRows` (`new_reduction.tex:3-9, 41-55`):
when `rowDist` is uniform on `exactWeightFinset F n σ`, the statistical distance between the
output distribution of `filterExactWeightRows m σ` on `lpnInputDist M n rowDist errDist` and
`(lpnInputDist m n (exactWeightRowDist F n σ hσ hq) errDist).map some` is at most the failure
probability `β = Pr[(exactWeightRows σ A).card < m]`. -/
theorem approxToExact_statDist_le {F : Type} [CommRing F] [Fintype F] [Nonempty F] [DecidableEq F]
    {M m n σ : ℕ} (hσ : σ ≤ n) (hq : 2 ≤ Fintype.card F)
    (rowDist : PMF (Fin n → F)) (errDist : PMF F)
    (hunif : ∃ c : ℝ≥0∞, ∀ v : Fin n → F, hammingNorm v = σ → rowDist v = c) :
    statDist
        ((lpnInputDist M n rowDist errDist).map fun x ↦ filterExactWeightRows m σ x.1 x.2)
        ((lpnInputDist m n (exactWeightRowDist F n σ hσ hq) errDist).map some) ≤
      ((lpnMatrixPMF rowDist M).toOuterMeasure {A | (exactWeightRows σ A).card < m}).toReal := by
  classical
  set μ_f := (lpnInputDist M n rowDist errDist).map fun x ↦ filterExactWeightRows m σ x.1 x.2
  set μ_e := lpnInputDist m n (exactWeightRowDist F n σ hσ hq) errDist
  set p_good := (lpnMatrixPMF rowDist M).toOuterMeasure {A | m ≤ (exactWeightRows σ A).card}
  set p_bad := (lpnMatrixPMF rowDist M).toOuterMeasure {A | (exactWeightRows σ A).card < m}
  have hsome : ∀ x' : Matrix (Fin m) (Fin n) F × (Fin m → F),
      μ_f (some x') = p_good * μ_e x' := by
    intro x'
    have hmf : μ_f (some x') =
        ∑ A : Matrix (Fin M) (Fin n) F,
          (if m ≤ (exactWeightRows σ A).card then lpnMatrixPMF rowDist M A else 0) *
            ∑ s : Fin n → F, PMF.uniformOfFintype (Fin n → F) s *
              ∑ e : Fin M → F, PMF.iid errDist M e *
                match filterExactWeightRows m σ A (A *ᵥ s + e) with
                | none => 0
                | some y => if x' = y then 1 else 0 := by
      dsimp only [μ_f]
      rw [lpnInputDist_eq, PMF.map_comp, PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun A _ ↦ ?_
      rw [Fintype.sum_prod_type]
      by_cases hA : m ≤ (exactWeightRows σ A).card
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hA h)]
        symm
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        rw [lpnSampleDist_apply]
        cases hfilt : filterExactWeightRows m σ A (A *ᵥ s + e) with
        | none => simp [hfilt]
        | some y =>
          by_cases hxy : x' = y <;> simp [hfilt, hxy, mul_assoc]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hA), zero_mul]
        refine Finset.sum_eq_zero fun s _ ↦ Finset.sum_eq_zero fun e _ ↦ ?_
        simp [filterExactWeightRows, hA]
    have hme : μ_e x' =
        ∑ A' : Matrix (Fin m) (Fin n) F,
          lpnMatrixPMF (exactWeightRowDist F n σ hσ hq) m A' *
            ∑ s : Fin n → F, PMF.uniformOfFintype (Fin n → F) s *
              ∑ e' : Fin m → F, PMF.iid errDist m e' *
                if x' = (A', A' *ᵥ s + e') then 1 else 0 := by
      dsimp only [μ_e]
      rw [lpnInputDist_eq, PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun A' _ ↦ ?_
      rw [Fintype.sum_prod_type]
      symm
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e' _ ↦ ?_
      rw [lpnSampleDist_apply]
      by_cases h : x' = (A', A' *ᵥ s + e') <;> simp [h, mul_assoc]
    rw [hmf, hme]
    exact (filtered_expectation_eq hσ hq rowDist errDist hunif
      (fun y _ ↦ if x' = y then 1 else 0)).symm
  have hcompl : p_good.toReal + p_bad.toReal = 1 := by
    have hset : {A : Matrix (Fin M) (Fin n) F | (exactWeightRows σ A).card < m} =
        {A : Matrix (Fin M) (Fin n) F | m ≤ (exactWeightRows σ A).card}ᶜ := by
      ext A; simp [not_le]
    dsimp only [p_good, p_bad]
    rw [hset]
    exact PMF.toOuterMeasure_toReal_add_compl _ _
  have hnone_e : (μ_e.map some) none = 0 := by
    rw [PMF.map_apply, tsum_fintype]
    exact Finset.sum_eq_zero fun x' _ ↦ by simp
  have hsome_e : ∀ x', (μ_e.map some) (some x') = μ_e x' := fun x' ↦ by
    rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single x']
    · simp
    · intro y _ hy; simp [hy.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hsum_e : (∑ x' : Matrix (Fin m) (Fin n) F × (Fin m → F), (μ_e x').toReal) = 1 := by
    rw [← ENNReal.toReal_sum (fun _ _ ↦ PMF.apply_ne_top _ _)]
    have h1 : (∑ x' : Matrix (Fin m) (Fin n) F × (Fin m → F), μ_e x') = 1 := by
      simpa [tsum_fintype] using μ_e.tsum_coe
    rw [h1, ENNReal.toReal_one]
  have hsum_f : (μ_f none).toReal +
      (∑ x' : Matrix (Fin m) (Fin n) F × (Fin m → F), (μ_f (some x')).toReal) = 1 := by
    have h1 : (∑ z : Option (Matrix (Fin m) (Fin n) F × (Fin m → F)), (μ_f z).toReal) = 1 := by
      rw [← ENNReal.toReal_sum (fun _ _ ↦ PMF.apply_ne_top _ _)]
      have ht : (∑ z : Option (Matrix (Fin m) (Fin n) F × (Fin m → F)), μ_f z) = 1 := by
        simpa [tsum_fintype] using μ_f.tsum_coe
      rw [ht, ENNReal.toReal_one]
    rwa [Fintype.sum_option] at h1
  have hnone_f : (μ_f none).toReal = p_bad.toReal := by
    have hsum_some :
        (∑ x' : Matrix (Fin m) (Fin n) F × (Fin m → F), (μ_f (some x')).toReal) =
          p_good.toReal := by
      calc (∑ x', (μ_f (some x')).toReal)
          = ∑ x', p_good.toReal * (μ_e x').toReal := by
            refine Finset.sum_congr rfl fun x' _ ↦ ?_
            rw [hsome x', ENNReal.toReal_mul]
        _ = p_good.toReal * ∑ x', (μ_e x').toReal := (Finset.mul_sum _ _ _).symm
        _ = p_good.toReal := by rw [hsum_e, mul_one]
    linarith
  rw [statDist_eq, Fintype.sum_option, hnone_f, hnone_e, ENNReal.toReal_zero, sub_zero,
    abs_of_nonneg ENNReal.toReal_nonneg]
  have hpg_le1 : p_good.toReal ≤ 1 := by linarith [ENNReal.toReal_nonneg (a := p_bad)]
  have hsum_diff :
      (∑ x' : Matrix (Fin m) (Fin n) F × (Fin m → F),
        |(μ_f (some x')).toReal - ((μ_e.map some) (some x')).toReal|) = p_bad.toReal := by
    calc ∑ x', |(μ_f (some x')).toReal - ((μ_e.map some) (some x')).toReal|
        = ∑ x', (1 - p_good.toReal) * (μ_e x').toReal := by
          refine Finset.sum_congr rfl fun x' _ ↦ ?_
          rw [hsome x', hsome_e x', ENNReal.toReal_mul]
          have hsub : p_good.toReal * (μ_e x').toReal - (μ_e x').toReal =
              -((1 - p_good.toReal) * (μ_e x').toReal) := by ring
          rw [hsub, abs_neg, abs_of_nonneg (mul_nonneg (by linarith) ENNReal.toReal_nonneg)]
      _ = (1 - p_good.toReal) * ∑ x', (μ_e x').toReal := (Finset.mul_sum _ _ _).symm
      _ = p_bad.toReal := by rw [hsum_e, mul_one]; linarith
  rw [hsum_diff]
  linarith

/-! ### Uniformity on Weight-`σ` Vectors and Exact-Weight Probability Formulas -/

/-- Every vector `v : Fin n → F` of Hamming weight `σ` has identical probability under
`approxSparseRowDistField F n σ`. -/
theorem approxSparseRowDistField_uniform_on_exactWeight {F : Type} [Fintype F] [Zero F]
    [DecidableEq F] {n σ : ℕ} (hq : 2 ≤ Fintype.card F) (hn : 0 < n)
    (hσ : Fintype.card F * σ ≤ (Fintype.card F - 1) * n) :
    ∀ v : Fin n → F, hammingNorm v = σ →
      approxSparseRowDistField F n σ hq hn hσ v =
        (ENNReal.ofReal ((σ : ℝ) / (((Fintype.card F : ℝ) - 1) * (n : ℝ)))) ^ σ *
          (ENNReal.ofReal (1 - (σ : ℝ) / (n : ℝ))) ^ (n - σ) := by
  intro v hv
  set q := Fintype.card F
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  have hq0 : (0 : ℝ) < q := by positivity
  have hsub : (0 : ℝ) < (q : ℝ) - 1 := sub_pos.mpr hq1
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hα_div : ((q : ℝ) * (σ : ℝ) / (((q : ℝ) - 1) * (n : ℝ))) / (q : ℝ) =
      (σ : ℝ) / (((q : ℝ) - 1) * (n : ℝ)) := by
    field_simp [hq0.ne', hsub.ne', hn0.ne']
  have hα_zero : 1 - (q : ℝ) * (σ : ℝ) / (((q : ℝ) - 1) * (n : ℝ)) +
      ((q : ℝ) * (σ : ℝ) / (((q : ℝ) - 1) * (n : ℝ))) / (q : ℝ) = 1 - (σ : ℝ) / (n : ℝ) := by
    field_simp [hq0.ne', hsub.ne', hn0.ne']
    ring
  rw [approxSparseRowDistField_apply]
  let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ v i ≠ 0
  have hScard : S.card = σ := hv
  have hScompl : Sᶜ.card = n - σ := by
    rw [Finset.card_compl, Fintype.card_fin, hScard]
  rw [← Finset.prod_mul_prod_compl S]
  congr 1
  · calc (∏ i ∈ S, bernoulliField F _ _ _ (v i))
        = ∏ _i ∈ S, ENNReal.ofReal ((σ : ℝ) / (((q : ℝ) - 1) * (n : ℝ))) := by
          refine Finset.prod_congr rfl fun i hi ↦ ?_
          have hne : v i ≠ 0 := (Finset.mem_filter.mp hi).2
          rw [bernoulliField_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hne), hα_div]
      _ = (ENNReal.ofReal ((σ : ℝ) / (((q : ℝ) - 1) * (n : ℝ)))) ^ σ := by
          rw [Finset.prod_const, hScard]
  · calc (∏ i ∈ Sᶜ, bernoulliField F _ _ _ (v i))
        = ∏ _i ∈ Sᶜ, ENNReal.ofReal (1 - (σ : ℝ) / (n : ℝ)) := by
          refine Finset.prod_congr rfl fun i hi ↦ ?_
          have h0 : v i = 0 := by
            have hnot : i ∉ S := Finset.mem_compl.mp hi
            simpa [S] using hnot
          rw [bernoulliField_apply, ite_eq_left_iff.mpr (fun h ↦ absurd h0 h), hα_zero]
      _ = (ENNReal.ofReal (1 - (σ : ℝ) / (n : ℝ))) ^ (n - σ) := by
          rw [Finset.prod_const, hScompl]

/-- Exact single-row weight-`σ` probability under `approxSparseRowDistField`
(`new_reduction.tex:93-97`). -/
theorem approxSparseRowDistField_prob_exactWeight {F : Type} [Fintype F] [Zero F] [DecidableEq F]
    {n σ : ℕ} (hq : 2 ≤ Fintype.card F) (hn : 0 < n)
    (hσ : Fintype.card F * σ ≤ (Fintype.card F - 1) * n) :
    ((approxSparseRowDistField F n σ hq hn hσ).toOuterMeasure {v | hammingNorm v = σ}).toReal =
      (n.choose σ : ℝ) * ((σ : ℝ) / (n : ℝ)) ^ σ * (1 - (σ : ℝ) / (n : ℝ)) ^ (n - σ) := by
  classical
  set q := Fintype.card F
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  have hsub : (0 : ℝ) < (q : ℝ) - 1 := sub_pos.mpr hq1
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hσn : σ ≤ n := (lt_of_card_mul_le hq hn hσ).le
  have hsub_nn : 0 ≤ 1 - (σ : ℝ) / (n : ℝ) := by
    rw [sub_nonneg, div_le_one hn0]
    exact_mod_cast hσn
  have hpoint := approxSparseRowDistField_uniform_on_exactWeight (F := F) hq hn hσ
  rw [PMF.toOuterMeasure_apply, tsum_fintype]
  have hsum_eq :
      (∑ v : Fin n → F,
        Set.indicator {v | hammingNorm v = σ} (approxSparseRowDistField F n σ hq hn hσ) v) =
      (hammingSphereCard F n σ : ℝ≥0∞) *
        ((ENNReal.ofReal ((σ : ℝ) / (((q : ℝ) - 1) * (n : ℝ)))) ^ σ *
          (ENNReal.ofReal (1 - (σ : ℝ) / (n : ℝ))) ^ (n - σ)) := by
    calc (∑ v : Fin n → F,
            Set.indicator {v | hammingNorm v = σ} (approxSparseRowDistField F n σ hq hn hσ) v)
        = ∑ v : Fin n → F, if v ∈ exactWeightFinset F n σ then
            approxSparseRowDistField F n σ hq hn hσ v else 0 := by
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          by_cases hv : hammingNorm v = σ
          · simp [Set.indicator, hv, mem_exactWeightFinset]
          · simp [Set.indicator, hv, mem_exactWeightFinset]
      _ = ∑ v ∈ exactWeightFinset F n σ, approxSparseRowDistField F n σ hq hn hσ v := by
          rw [Finset.sum_ite_mem, Finset.univ_inter]
      _ = ∑ _v ∈ exactWeightFinset F n σ,
            ((ENNReal.ofReal ((σ : ℝ) / (((q : ℝ) - 1) * (n : ℝ)))) ^ σ *
              (ENNReal.ofReal (1 - (σ : ℝ) / (n : ℝ))) ^ (n - σ)) :=
          Finset.sum_congr rfl fun v hv ↦ hpoint v (mem_exactWeightFinset.mp hv)
      _ = _ := by rw [Finset.sum_const, card_exactWeightFinset, nsmul_eq_mul]
  rw [hsum_eq, hammingSphereCard_eq, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal hsub_nn]
  have hcast_q : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hcard_r : ((n.choose σ * (q - 1) ^ σ : ℕ) : ℝ≥0∞).toReal =
      (n.choose σ : ℝ) * ((q : ℝ) - 1) ^ σ := by
    rw [ENNReal.toReal_natCast, Nat.cast_mul, Nat.cast_pow, hcast_q]
  rw [hcard_r]
  have hpow_cancel :
      ((q : ℝ) - 1) ^ σ * ((σ : ℝ) / (((q : ℝ) - 1) * (n : ℝ))) ^ σ = ((σ : ℝ) / (n : ℝ)) ^ σ := by
    rw [← mul_pow]
    congr 1
    field_simp [hsub.ne', hn0.ne']
  calc ((n.choose σ : ℝ) * ((q : ℝ) - 1) ^ σ) *
        (((σ : ℝ) / (((q : ℝ) - 1) * (n : ℝ))) ^ σ * (1 - (σ : ℝ) / (n : ℝ)) ^ (n - σ))
      = (n.choose σ : ℝ) * (((q : ℝ) - 1) ^ σ * ((σ : ℝ) / (((q : ℝ) - 1) * (n : ℝ))) ^ σ) *
          (1 - (σ : ℝ) / (n : ℝ)) ^ (n - σ) := by ring
    _ = (n.choose σ : ℝ) * ((σ : ℝ) / (n : ℝ)) ^ σ * (1 - (σ : ℝ) / (n : ℝ)) ^ (n - σ) := by
        rw [hpow_cancel]

/-- Every binary vector `v : Fin n → ZMod 2` of Hamming weight `σ` has identical probability
under `approxSparseRowDistBinary n σ`. -/
theorem approxSparseRowDistBinary_uniform_on_exactWeight {n σ : ℕ} (hn : 0 < n) (hσ : σ ≤ n) :
    ∀ v : Fin n → ZMod 2, hammingNorm v = σ →
      approxSparseRowDistBinary n σ hn hσ v =
        (ENNReal.ofReal ((σ : ℝ) / (n : ℝ))) ^ σ *
          (ENNReal.ofReal (1 - (σ : ℝ) / (n : ℝ))) ^ (n - σ) := by
  intro v hv
  rw [approxSparseRowDistBinary_apply]
  let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ v i ≠ 0
  have hScard : S.card = σ := hv
  have hScompl : Sᶜ.card = n - σ := by
    rw [Finset.card_compl, Fintype.card_fin, hScard]
  rw [← Finset.prod_mul_prod_compl S]
  congr 1
  · calc (∏ i ∈ S, bernoulliZMod2 _ _ _ (v i))
        = ∏ _i ∈ S, ENNReal.ofReal ((σ : ℝ) / (n : ℝ)) := by
          refine Finset.prod_congr rfl fun i hi ↦ ?_
          have hne : v i ≠ 0 := (Finset.mem_filter.mp hi).2
          have h1 : v i = 1 := by
            generalize hx : v i = x at hne ⊢
            fin_cases x
            · exact absurd rfl hne
            · rfl
          rw [h1, bernoulliZMod2_apply_one]
      _ = (ENNReal.ofReal ((σ : ℝ) / (n : ℝ))) ^ σ := by
          rw [Finset.prod_const, hScard]
  · calc (∏ i ∈ Sᶜ, bernoulliZMod2 _ _ _ (v i))
        = ∏ _i ∈ Sᶜ, ENNReal.ofReal (1 - (σ : ℝ) / (n : ℝ)) := by
          refine Finset.prod_congr rfl fun i hi ↦ ?_
          have h0 : v i = 0 := by
            have hnot : i ∉ S := Finset.mem_compl.mp hi
            simpa [S] using hnot
          rw [h0, bernoulliZMod2_apply_zero]
      _ = (ENNReal.ofReal (1 - (σ : ℝ) / (n : ℝ))) ^ (n - σ) := by
          rw [Finset.prod_const, hScompl]

/-- Exact single-row weight-`σ` probability under `approxSparseRowDistBinary`. -/
theorem approxSparseRowDistBinary_prob_exactWeight {n σ : ℕ} (hn : 0 < n) (hσ : σ ≤ n) :
    ((approxSparseRowDistBinary n σ hn hσ).toOuterMeasure {v | hammingNorm v = σ}).toReal =
      (n.choose σ : ℝ) * ((σ : ℝ) / (n : ℝ)) ^ σ * (1 - (σ : ℝ) / (n : ℝ)) ^ (n - σ) := by
  classical
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsub_nn : 0 ≤ 1 - (σ : ℝ) / (n : ℝ) := by
    rw [sub_nonneg, div_le_one hn0]
    exact_mod_cast hσ
  have hpoint := approxSparseRowDistBinary_uniform_on_exactWeight hn hσ
  rw [PMF.toOuterMeasure_apply, tsum_fintype]
  have hsum_eq :
      (∑ v : Fin n → ZMod 2,
        Set.indicator {v | hammingNorm v = σ} (approxSparseRowDistBinary n σ hn hσ) v) =
      (hammingSphereCard (ZMod 2) n σ : ℝ≥0∞) *
        ((ENNReal.ofReal ((σ : ℝ) / (n : ℝ))) ^ σ *
          (ENNReal.ofReal (1 - (σ : ℝ) / (n : ℝ))) ^ (n - σ)) := by
    calc (∑ v : Fin n → ZMod 2,
            Set.indicator {v | hammingNorm v = σ} (approxSparseRowDistBinary n σ hn hσ) v)
        = ∑ v : Fin n → ZMod 2, if v ∈ exactWeightFinset (ZMod 2) n σ then
            approxSparseRowDistBinary n σ hn hσ v else 0 := by
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          by_cases hv : hammingNorm v = σ
          · simp [Set.indicator, hv, mem_exactWeightFinset]
          · simp [Set.indicator, hv, mem_exactWeightFinset]
      _ = ∑ v ∈ exactWeightFinset (ZMod 2) n σ, approxSparseRowDistBinary n σ hn hσ v := by
          rw [Finset.sum_ite_mem, Finset.univ_inter]
      _ = ∑ _v ∈ exactWeightFinset (ZMod 2) n σ,
            ((ENNReal.ofReal ((σ : ℝ) / (n : ℝ))) ^ σ *
              (ENNReal.ofReal (1 - (σ : ℝ) / (n : ℝ))) ^ (n - σ)) :=
          Finset.sum_congr rfl fun v hv ↦ hpoint v (mem_exactWeightFinset.mp hv)
      _ = _ := by rw [Finset.sum_const, card_exactWeightFinset, nsmul_eq_mul]
  rw [hsum_eq, hammingSphereCard_eq, ZMod.card, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal hsub_nn]
  simp [mul_assoc]

/-! ### Lemma `lem:bound_sparse_q` (`new_reduction.tex:58-161`) -/

/-- Two-sided Stirling bounds on the binomial mode probability
$\binom{d}{\sigma} (\sigma/d)^\sigma (1 - \sigma/d)^{d-\sigma}$ for $1 \le \sigma < d$. -/
theorem binom_mode_bounds {d σ : ℕ} (hσ0 : 1 ≤ σ) (hσd : σ < d) :
    1 / Real.sqrt (8 * (σ : ℝ)) ≤
        (d.choose σ : ℝ) * ((σ : ℝ) / (d : ℝ)) ^ σ * (1 - (σ : ℝ) / (d : ℝ)) ^ (d - σ) ∧
      (d.choose σ : ℝ) * ((σ : ℝ) / (d : ℝ)) ^ σ * (1 - (σ : ℝ) / (d : ℝ)) ^ (d - σ) ≤
        1 / Real.sqrt (2 * Real.pi * (σ : ℝ) * (1 - (σ : ℝ) / (d : ℝ))) := by
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hσ_pos : (0 : ℝ) < σ := Nat.cast_pos.mpr (by omega)
  have hdσ_pos : (0 : ℝ) < ((d - σ : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1sub : 1 - (σ : ℝ) / (d : ℝ) = ((d - σ : ℕ) : ℝ) / (d : ℝ) := by
    rw [Nat.cast_sub hσd.le]
    field_simp [hd0.ne']
  have hcancel :
      ((d : ℝ) ^ d / ((σ : ℝ) ^ σ * ((d - σ : ℕ) : ℝ) ^ (d - σ))) *
        (((σ : ℝ) / (d : ℝ)) ^ σ * (1 - (σ : ℝ) / (d : ℝ)) ^ (d - σ)) = 1 := by
    rw [h1sub, div_pow, div_pow]
    have hpow_d : (d : ℝ) ^ σ * (d : ℝ) ^ (d - σ) = (d : ℝ) ^ d := by
      rw [← pow_add, Nat.add_sub_of_le hσd.le]
    have h1 : (σ : ℝ) ^ σ ≠ 0 := (pow_pos hσ_pos σ).ne'
    have h2 : ((d - σ : ℕ) : ℝ) ^ (d - σ) ≠ 0 := (pow_pos hdσ_pos (d - σ)).ne'
    have h3 : (d : ℝ) ^ σ ≠ 0 := (pow_pos hd0 σ).ne'
    have h4 : (d : ℝ) ^ (d - σ) ≠ 0 := (pow_pos hd0 (d - σ)).ne'
    field_simp [h1, h2, h3, h4]
    rw [hpow_d]
  have hprod_nn : 0 ≤ ((σ : ℝ) / (d : ℝ)) ^ σ * (1 - (σ : ℝ) / (d : ℝ)) ^ (d - σ) := by
    rw [h1sub]; positivity
  rcases stirling_binom_bounds hσ0 hσd with ⟨hlo, hhi⟩
  constructor
  · have h1 := mul_le_mul_of_nonneg_right hlo hprod_nn
    rw [mul_assoc, hcancel, mul_one] at h1
    have hsqrt_le : Real.sqrt (8 * (σ : ℝ) * (1 - (σ : ℝ) / (d : ℝ))) ≤
        Real.sqrt (8 * (σ : ℝ)) := by
      refine Real.sqrt_le_sqrt ?_
      have hle1 : 1 - (σ : ℝ) / (d : ℝ) ≤ 1 := by
        linarith [show (0 : ℝ) ≤ (σ : ℝ) / d by positivity]
      nlinarith
    have hsqrt_pos : 0 < Real.sqrt (8 * (σ : ℝ) * (1 - (σ : ℝ) / (d : ℝ))) := by
      rw [h1sub]; positivity
    have hinv : 1 / Real.sqrt (8 * (σ : ℝ)) ≤
        1 / Real.sqrt (8 * (σ : ℝ) * (1 - (σ : ℝ) / (d : ℝ))) :=
      one_div_le_one_div_of_le hsqrt_pos hsqrt_le
    linarith [mul_assoc (d.choose σ : ℝ) (((σ : ℝ) / (d : ℝ)) ^ σ)
      ((1 - (σ : ℝ) / (d : ℝ)) ^ (d - σ))]
  · have h2 := mul_le_mul_of_nonneg_right hhi hprod_nn
    rw [mul_assoc, hcancel, mul_one] at h2
    linarith [mul_assoc (d.choose σ : ℝ) (((σ : ℝ) / (d : ℝ)) ^ σ)
      ((1 - (σ : ℝ) / (d : ℝ)) ^ (d - σ))]

private lemma exactWeight_count_tail_le {F : Type} [Finite F] [Zero F] [DecidableEq F]
    {d σ m M : ℕ} (hσ0 : 0 < σ) (rowDist : PMF (Fin d → F))
    (hp : 1 / Real.sqrt (8 * (σ : ℝ)) ≤
      (rowDist.toOuterMeasure {v | hammingNorm v = σ}).toReal)
    (hM : 3 * Real.sqrt (σ : ℝ) * (m : ℝ) ≤ (M : ℝ))
    {t : ℝ} (ht0 : 0 ≤ t) (hm : 1200 * t ≤ (m : ℝ)) :
    ((lpnMatrixPMF rowDist M).toOuterMeasure {A | (exactWeightRows σ A).card < m}).toReal ≤
      Real.exp (-(3 * Real.log 2 * t)) := by
  classical
  have : Fintype F := Fintype.ofFinite F
  have hσ_pos : (0 : ℝ) < σ := Nat.cast_pos.mpr hσ0
  have hsqrt8_pos : 0 < Real.sqrt (8 * (σ : ℝ)) := by positivity
  have hsqrt2_pos : 0 < Real.sqrt 2 := by positivity
  have hsqrt8_eq : Real.sqrt (8 * (σ : ℝ)) = 2 * Real.sqrt 2 * Real.sqrt (σ : ℝ) := by
    have h8 : 8 * (σ : ℝ) = (2 ^ 2 * 2) * (σ : ℝ) := by ring
    rw [h8, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  set δ : ℝ := 1 - 2 * Real.sqrt 2 / 3
  have hsqrt2_lt : Real.sqrt 2 < 3 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hδ0 : 0 < δ := by dsimp [δ]; linarith
  set μ : ℝ := (M : ℝ) / Real.sqrt (8 * (σ : ℝ))
  have hm_le : (m : ℝ) ≤ (1 - δ) * μ := by
    have h1 : 1 - δ = 2 * Real.sqrt 2 / 3 := by dsimp [δ]; ring
    rw [h1]
    dsimp [μ]
    rw [hsqrt8_eq]
    have hsimp : (2 * Real.sqrt 2 / 3) * ((M : ℝ) / (2 * Real.sqrt 2 * Real.sqrt (σ : ℝ))) =
        (M : ℝ) / (3 * Real.sqrt (σ : ℝ)) := by
      field_simp [hsqrt2_pos.ne', (Real.sqrt_pos.mpr hσ_pos).ne']
    rw [hsimp, le_div_iff₀ (by positivity)]
    linarith
  let X : Fin M → (Fin d → F) → ℝ := fun _ a ↦ if hammingNorm a = σ then 1 else 0
  have hX : ∀ (i : Fin M) (a : Fin d → F), a ∈ rowDist.support → X i a ∈ Set.Icc 0 1 := by
    intro _ a _
    dsimp [X]
    split_ifs <;> norm_num
  have hEX_one :
      (∑ a : Fin d → F, (rowDist a).toReal * (if hammingNorm a = σ then (1 : ℝ) else 0)) =
      (rowDist.toOuterMeasure {v | hammingNorm v = σ}).toReal := by
    rw [PMF.toOuterMeasure_apply_toReal]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases ha : hammingNorm a = σ <;> simp [ha]
  have hμ : μ ≤ ∑ i : Fin M, ∑ a : Fin d → F, (rowDist a).toReal * X i a := by
    have hsum : (∑ i : Fin M, ∑ a : Fin d → F, (rowDist a).toReal * X i a) =
        (M : ℝ) * (rowDist.toOuterMeasure {v | hammingNorm v = σ}).toReal := by
      simp_rw [X, hEX_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hsum]
    dsimp [μ]
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg M)
  have hsub :
      {A : Matrix (Fin M) (Fin d) F | (exactWeightRows σ A).card < m} ⊆
        {A : Matrix (Fin M) (Fin d) F | ∑ i : Fin M, X i (A i) ≤ (1 - δ) * μ} := by
    intro A hA
    have hsum_card : (∑ i : Fin M, X i (A i)) = ((exactWeightRows σ A).card : ℝ) := by
      simp [X, exactWeightRows]
    change ∑ i : Fin M, X i (A i) ≤ (1 - δ) * μ
    rw [hsum_card]
    have hlt : ((exactWeightRows σ A).card : ℝ) < (m : ℝ) := by exact_mod_cast hA
    linarith
  have hpi_eq : lpnMatrixPMF rowDist M = Cslib.Probability.PMF.pi (fun _ : Fin M ↦ rowDist) := by
    ext A
    rw [lpnMatrixPMF_apply]
    change ∏ i : Fin M, rowDist (A i) =
      (Cslib.Probability.PMF.pi (fun _ : Fin M ↦ rowDist)) (fun i ↦ A i)
    rw [Cslib.Probability.PMF.pi_apply]
  have hchern := chernoff_lower (fun _ : Fin M ↦ rowDist) X hX hμ hδ0.le
  have htail :
      ((lpnMatrixPMF rowDist M).toOuterMeasure {A | (exactWeightRows σ A).card < m}).toReal ≤
        Real.exp (-(δ ^ 2 * μ / 2)) := by
    rw [hpi_eq]
    refine (ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _)
      (MeasureTheory.measure_mono hsub)).trans hchern
  have hexp_ge : 3 * Real.log 2 * t ≤ δ ^ 2 * μ / 2 := by
    have hμ_ge : 3 * (m : ℝ) / (2 * Real.sqrt 2) ≤ μ := by
      dsimp [μ]
      rw [hsqrt8_eq]
      have h1 : 3 * (m : ℝ) * Real.sqrt (σ : ℝ) ≤ (M : ℝ) := by linarith
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [Real.sqrt_pos.mpr hσ_pos]
    have hconst : 3 * Real.log 2 ≤ (δ ^ 2 * (3 * 1200 / (2 * Real.sqrt 2))) / 2 := by
      have hlog : 3 * Real.log 2 < 2.08 := by linarith [Real.log_two_lt_d9]
      have hsqrt2_sq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have h850 : (1202.08 : ℝ) < 850 * Real.sqrt 2 := by
        have hsq : (1202.08 : ℝ) ^ 2 < (850 * Real.sqrt 2) ^ 2 := by
          rw [mul_pow, hsqrt2_sq]; norm_num
        nlinarith [hsqrt2_pos]
      have hsimp : (δ ^ 2 * (3 * 1200 / (2 * Real.sqrt 2))) / 2 =
          850 * Real.sqrt 2 - 1200 := by
        dsimp [δ]
        field_simp [hsqrt2_pos.ne']
        nlinarith [hsqrt2_sq]
      rw [hsimp]
      linarith
    have hstep1 : (3 * 1200 / (2 * Real.sqrt 2)) * t ≤ 3 * (m : ℝ) / (2 * Real.sqrt 2) := by
      rw [show (3 * 1200 / (2 * Real.sqrt 2)) * t = 3 * (1200 * t) / (2 * Real.sqrt 2) by ring]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    calc 3 * Real.log 2 * t
        ≤ ((δ ^ 2 * (3 * 1200 / (2 * Real.sqrt 2))) / 2) * t :=
          mul_le_mul_of_nonneg_right hconst ht0
      _ = δ ^ 2 * ((3 * 1200 / (2 * Real.sqrt 2)) * t) / 2 := by ring
      _ ≤ δ ^ 2 * (3 * (m : ℝ) / (2 * Real.sqrt 2)) / 2 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hstep1 (sq_nonneg δ)) (by norm_num)
      _ ≤ δ ^ 2 * μ / 2 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hμ_ge (sq_nonneg δ)) (by norm_num)
  exact htail.trans (Real.exp_le_exp.mpr (neg_le_neg hexp_ge))

/-- Sharper parametric version of Lemma `lem:bound_sparse_q` (`new_reduction.tex:58-161`) for
general finite fields: for any `t : ℕ` with `1200 * t ≤ m`, the probability of having fewer than
`m` rows of weight `σ` among `M = ⌈3√σ · m⌉` rows of `approxSparseRowDistField F d σ` is at most
`2 ^ (-(3 * t))`. -/
theorem bound_sparse_field_strong {F : Type} [Fintype F] [Zero F] [DecidableEq F]
    {d σ m t : ℕ} (hq : 2 ≤ Fintype.card F) (hd : 0 < d) (hσ0 : 0 < σ)
    (hσ : Fintype.card F * σ ≤ (Fintype.card F - 1) * d) (hm : 1200 * t ≤ m) :
    let M : ℕ := ⌈3 * Real.sqrt (σ : ℝ) * (m : ℝ)⌉₊
    ((lpnMatrixPMF (approxSparseRowDistField F d σ hq hd hσ) M).toOuterMeasure
        {A | (exactWeightRows σ A).card < m}).toReal ≤
      ((2 : ℝ) ^ (3 * t))⁻¹ := by
  intro M
  have hσd : σ < d := lt_of_card_mul_le hq hd hσ
  have hp : 1 / Real.sqrt (8 * (σ : ℝ)) ≤
      ((approxSparseRowDistField F d σ hq hd hσ).toOuterMeasure
        {v | hammingNorm v = σ}).toReal := by
    rw [approxSparseRowDistField_prob_exactWeight hq hd hσ]
    exact (binom_mode_bounds hσ0 hσd).1
  have hM : 3 * Real.sqrt (σ : ℝ) * (m : ℝ) ≤ (M : ℝ) := Nat.le_ceil _
  have htail := exactWeight_count_tail_le hσ0 (approxSparseRowDistField F d σ hq hd hσ) hp hM
    (Nat.cast_nonneg t) (by exact_mod_cast hm)
  have hexp_eq : Real.exp (-(3 * Real.log 2 * (t : ℝ))) = ((2 : ℝ) ^ (3 * t))⁻¹ := by
    rw [Real.exp_neg]
    congr 1
    have hmul : 3 * Real.log 2 * (t : ℝ) = ((3 * t : ℕ) : ℝ) * Real.log 2 := by push_cast; ring
    rw [hmul, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  rwa [hexp_eq] at htail

/-- Lemma `lem:bound_sparse_q` (`new_reduction.tex:58-161`): for `q = |F| ≥ 2`, `1 ≤ σ`,
`q * σ ≤ (q - 1) * n`, `m ≥ 1200 * n`, and `M = ⌈3√σ · m⌉`, at least `m` of the `M` i.i.d.
rows from `approxSparseRowDistField F n σ` have Hamming weight exactly `σ` with probability at
least `1 - 2^(-n)`. -/
theorem bound_sparse_field {F : Type} [Fintype F] [Zero F] [DecidableEq F]
    {n σ m : ℕ} (hq : 2 ≤ Fintype.card F) (hn : 0 < n) (hσ0 : 0 < σ)
    (hσ : Fintype.card F * σ ≤ (Fintype.card F - 1) * n) (hm : 1200 * n ≤ m) :
    let M : ℕ := ⌈3 * Real.sqrt (σ : ℝ) * (m : ℝ)⌉₊
    1 - ((2 : ℝ) ^ n)⁻¹ ≤
      ((lpnMatrixPMF (approxSparseRowDistField F n σ hq hn hσ) M).toOuterMeasure
        {A | m ≤ (exactWeightRows σ A).card}).toReal := by
  intro M
  have hstrong := bound_sparse_field_strong (F := F) hq hn hσ0 hσ hm
  have hpow : ((2 : ℝ) ^ (3 * n))⁻¹ ≤ ((2 : ℝ) ^ n)⁻¹ := by
    refine inv_anti₀ (by positivity) ?_
    exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
  have hcompl :
      ((lpnMatrixPMF (approxSparseRowDistField F n σ hq hn hσ) M).toOuterMeasure
          {A | m ≤ (exactWeightRows σ A).card}).toReal +
        ((lpnMatrixPMF (approxSparseRowDistField F n σ hq hn hσ) M).toOuterMeasure
          {A | (exactWeightRows σ A).card < m}).toReal = 1 := by
    have hset : {A : Matrix (Fin M) (Fin n) F | (exactWeightRows σ A).card < m} =
        {A : Matrix (Fin M) (Fin n) F | m ≤ (exactWeightRows σ A).card}ᶜ := by
      ext A; simp [not_le]
    rw [hset]
    exact PMF.toOuterMeasure_toReal_add_compl _ _
  linarith

/-- Sharper parametric version of Lemma `lem:bound_sparse_q` for binary approximate-sparse rows
(`1 ≤ σ < d`, `1200 * t ≤ m`). -/
theorem bound_sparse_binary_strong {d σ m t : ℕ} (hσ0 : 0 < σ) (hσd : σ < d)
    (hm : 1200 * t ≤ m) :
    let M : ℕ := ⌈3 * Real.sqrt (σ : ℝ) * (m : ℝ)⌉₊
    ((lpnMatrixPMF (approxSparseRowDistBinary d σ (by omega) hσd.le) M).toOuterMeasure
        {A | (exactWeightRows σ A).card < m}).toReal ≤
      ((2 : ℝ) ^ (3 * t))⁻¹ := by
  intro M
  have hp : 1 / Real.sqrt (8 * (σ : ℝ)) ≤
      ((approxSparseRowDistBinary d σ (by omega) hσd.le).toOuterMeasure
        {v | hammingNorm v = σ}).toReal := by
    rw [approxSparseRowDistBinary_prob_exactWeight (by omega) hσd.le]
    exact (binom_mode_bounds hσ0 hσd).1
  have hM : 3 * Real.sqrt (σ : ℝ) * (m : ℝ) ≤ (M : ℝ) := Nat.le_ceil _
  have htail := exactWeight_count_tail_le hσ0 (approxSparseRowDistBinary d σ (by omega) hσd.le)
    hp hM (Nat.cast_nonneg t) (by exact_mod_cast hm)
  have hexp_eq : Real.exp (-(3 * Real.log 2 * (t : ℝ))) = ((2 : ℝ) ^ (3 * t))⁻¹ := by
    rw [Real.exp_neg]
    congr 1
    have hmul : 3 * Real.log 2 * (t : ℝ) = ((3 * t : ℕ) : ℝ) * Real.log 2 := by push_cast; ring
    rw [hmul, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  rwa [hexp_eq] at htail

/-- Binary counterpart of Lemma `lem:bound_sparse_q` (`new_reduction.tex:58-161, 184-188`). -/
theorem bound_sparse_binary {n σ m : ℕ} (hσ0 : 0 < σ) (hσn : σ < n) (hm : 1200 * n ≤ m) :
    let M : ℕ := ⌈3 * Real.sqrt (σ : ℝ) * (m : ℝ)⌉₊
    1 - ((2 : ℝ) ^ n)⁻¹ ≤
      ((lpnMatrixPMF (approxSparseRowDistBinary n σ (by omega) hσn.le) M).toOuterMeasure
        {A | m ≤ (exactWeightRows σ A).card}).toReal := by
  intro M
  have hstrong := bound_sparse_binary_strong hσ0 hσn hm
  have hpow : ((2 : ℝ) ^ (3 * n))⁻¹ ≤ ((2 : ℝ) ^ n)⁻¹ := by
    refine inv_anti₀ (by positivity) ?_
    exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
  have hcompl :
      ((lpnMatrixPMF (approxSparseRowDistBinary n σ (by omega) hσn.le) M).toOuterMeasure
          {A | m ≤ (exactWeightRows σ A).card}).toReal +
        ((lpnMatrixPMF (approxSparseRowDistBinary n σ (by omega) hσn.le) M).toOuterMeasure
          {A | (exactWeightRows σ A).card < m}).toReal = 1 := by
    have hset : {A : Matrix (Fin M) (Fin n) (ZMod 2) | (exactWeightRows σ A).card < m} =
        {A : Matrix (Fin M) (Fin n) (ZMod 2) | m ≤ (exactWeightRows σ A).card}ᶜ := by
      ext A; simp [not_le]
    rw [hset]
    exact PMF.toOuterMeasure_toReal_add_compl _ _
  linarith

/-! ### Theorem `thm: approx_exact_q` and Corollary `thm: approx_exact` -/

/-- Sharper parametric version of Theorem `thm: approx_exact_q` (`new_reduction.tex:177-180`):
for any `t : ℕ` with `1200 * t ≤ m` and `M = ⌈3√σ · m⌉`, a solver `alg` for
$\mathrm{LPN}_{q, \eta, d, m}^{= \sigma}$ succeeding with probability `ε` converts via the
1-query program `approxToExactProg` into a solver for
$\mathrm{LPN}_{q, \eta, d, M}^{\approx \sigma}$ succeeding with probability at least
`ε - 2 ^ (-(3 * t))`. -/
theorem approx_exact_q_strong {F : Type} [CommRing F] [Fintype F] [Nonempty F] [DecidableEq F]
    {d σ m t : ℕ} (hq : 2 ≤ Fintype.card F) (hd : 0 < d) (hσ0 : 0 < σ)
    (hσ : Fintype.card F * σ ≤ (Fintype.card F - 1) * d) (hm : 1200 * t ≤ m)
    {η ε : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1)
    (alg : (Matrix (Fin m) (Fin d) F × (Fin m → F)) → PMF (Fin d → F))
    (halg : ε ≤ successProb
      (lpnFieldExactSparse F m d σ η (lt_of_card_mul_le hq hd hσ).le hq h0 h1) alg) :
    let M : ℕ := ⌈3 * Real.sqrt (σ : ℝ) * (m : ℝ)⌉₊
    (∀ x : Matrix (Fin M) (Fin d) F × (Fin M → F),
        OracleComp.IsCostBounded (exactSparseQueryCost (F := F) (m := m) (n := d))
          (approxToExactProg m σ x) 1) ∧
    ε - ((2 : ℝ) ^ (3 * t))⁻¹ ≤
      successProb (lpnFieldApproxSparse F M d σ η hq hd hσ h0 h1)
        (approxToExactSolver σ alg) := by
  intro M
  refine ⟨fun x ↦ approxToExactProg_cost m σ x, ?_⟩
  have hσd : σ ≤ d := (lt_of_card_mul_le hq hd hσ).le
  have hunif : ∃ c : ℝ≥0∞, ∀ v : Fin d → F, hammingNorm v = σ →
      approxSparseRowDistField F d σ hq hd hσ v = c :=
    ⟨_, approxSparseRowDistField_uniform_on_exactWeight hq hd hσ⟩
  have hcond := approxToExact_success_ge (M := M) (m := m) hσd hq
    (approxSparseRowDistField F d σ hq hd hσ) (bernoulliField F η h0 h1) hunif alg
  have hbad := bound_sparse_field_strong (F := F) hq hd hσ0 hσ hm
  have hcompl :
      ((lpnMatrixPMF (approxSparseRowDistField F d σ hq hd hσ) M).toOuterMeasure
          {A | m ≤ (exactWeightRows σ A).card}).toReal +
        ((lpnMatrixPMF (approxSparseRowDistField F d σ hq hd hσ) M).toOuterMeasure
          {A | (exactWeightRows σ A).card < m}).toReal = 1 := by
    have hset : {A : Matrix (Fin M) (Fin d) F | (exactWeightRows σ A).card < m} =
        {A : Matrix (Fin M) (Fin d) F | m ≤ (exactWeightRows σ A).card}ᶜ := by
      ext A; simp [not_le]
    rw [hset]
    exact PMF.toOuterMeasure_toReal_add_compl _ _
  have hprob_nn : 0 ≤ successProb (lpnFieldExactSparse F m d σ η hσd hq h0 h1) alg :=
    ENNReal.toReal_nonneg
  have hprob_le1 : successProb (lpnFieldExactSparse F m d σ η hσd hq h0 h1) alg ≤ 1 :=
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one _ _)
  have hgood_nn : 0 ≤
      ((lpnMatrixPMF (approxSparseRowDistField F d σ hq hd hσ) M).toOuterMeasure
        {A | m ≤ (exactWeightRows σ A).card}).toReal := ENNReal.toReal_nonneg
  have hbad_nn : 0 ≤
      ((lpnMatrixPMF (approxSparseRowDistField F d σ hq hd hσ) M).toOuterMeasure
        {A | (exactWeightRows σ A).card < m}).toReal := ENNReal.toReal_nonneg
  have hbad' :
      ((lpnMatrixPMF (approxSparseRowDistField F d σ hq hd hσ) M).toOuterMeasure
        {A | (exactWeightRows σ A).card < m}).toReal ≤ ((2 : ℝ) ^ (3 * t))⁻¹ := hbad
  rw [successProb_lpnFieldExactSparse] at halg hprob_nn hprob_le1
  rw [successProb_lpnFieldApproxSparse]
  nlinarith

/-- Theorem `thm: approx_exact_q` (`new_reduction.tex:177-180`): for `M = ⌈3√σ · m⌉` and
`m ≥ 1200 * n`, any solver `alg` for $\mathrm{LPN}_{q, \eta, n, m}^{= \sigma}$ with success
probability at least `ε` gives a 1-query solver for
$\mathrm{LPN}_{q, \eta, n, M}^{\approx \sigma}$ with success probability at least `ε - 2^(-n)`. -/
theorem approx_exact_q {F : Type} [CommRing F] [Fintype F] [Nonempty F] [DecidableEq F]
    {n σ m : ℕ} (hq : 2 ≤ Fintype.card F) (hn : 0 < n) (hσ0 : 0 < σ)
    (hσ : Fintype.card F * σ ≤ (Fintype.card F - 1) * n) (hm : 1200 * n ≤ m)
    {η ε : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1)
    (alg : (Matrix (Fin m) (Fin n) F × (Fin m → F)) → PMF (Fin n → F))
    (halg : ε ≤ successProb
      (lpnFieldExactSparse F m n σ η (lt_of_card_mul_le hq hn hσ).le hq h0 h1) alg) :
    let M : ℕ := ⌈3 * Real.sqrt (σ : ℝ) * (m : ℝ)⌉₊
    (∀ x : Matrix (Fin M) (Fin n) F × (Fin M → F),
        OracleComp.IsCostBounded (exactSparseQueryCost (F := F) (m := m) (n := n))
          (approxToExactProg m σ x) 1) ∧
    ε - ((2 : ℝ) ^ n)⁻¹ ≤
      successProb (lpnFieldApproxSparse F M n σ η hq hn hσ h0 h1)
        (approxToExactSolver σ alg) := by
  have h := approx_exact_q_strong hq hn hσ0 hσ hm h0 h1 alg halg
  have hpow : ((2 : ℝ) ^ (3 * n))⁻¹ ≤ ((2 : ℝ) ^ n)⁻¹ := by
    refine inv_anti₀ (by positivity) ?_
    exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
  exact ⟨h.1, by linarith [h.2]⟩

/-- Sharper parametric binary approximate-to-exact reduction for any `t : ℕ` with `1200 * t ≤ m`
and `1 ≤ σ < d`. -/
theorem approx_exact_binary_strong {d σ m t : ℕ} (hσ0 : 0 < σ) (hσd : σ < d)
    (hm : 1200 * t ≤ m) {η ε : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1)
    (alg : (Matrix (Fin m) (Fin d) (ZMod 2) × (Fin m → ZMod 2)) → PMF (Fin d → ZMod 2))
    (halg : ε ≤ successProb (lpnBinaryExactSparse m d σ η hσd.le h0 h1) alg) :
    let M : ℕ := ⌈3 * Real.sqrt (σ : ℝ) * (m : ℝ)⌉₊
    (∀ x : Matrix (Fin M) (Fin d) (ZMod 2) × (Fin M → ZMod 2),
        OracleComp.IsCostBounded (exactSparseQueryCost (F := ZMod 2) (m := m) (n := d))
          (approxToExactProg m σ x) 1) ∧
    ε - ((2 : ℝ) ^ (3 * t))⁻¹ ≤
      successProb (lpnBinaryApproxSparse M d σ η (by omega) hσd.le h0 h1)
        (approxToExactSolver σ alg) := by
  intro M
  refine ⟨fun x ↦ approxToExactProg_cost m σ x, ?_⟩
  have hunif : ∃ c : ℝ≥0∞, ∀ v : Fin d → ZMod 2, hammingNorm v = σ →
      approxSparseRowDistBinary d σ (by omega) hσd.le v = c :=
    ⟨_, approxSparseRowDistBinary_uniform_on_exactWeight (by omega) hσd.le⟩
  have hcond := approxToExact_success_ge (M := M) (m := m) hσd.le (by decide)
    (approxSparseRowDistBinary d σ (by omega) hσd.le) (bernoulliZMod2 η h0 h1) hunif alg
  have hbad := bound_sparse_binary_strong hσ0 hσd hm
  have hcompl :
      ((lpnMatrixPMF (approxSparseRowDistBinary d σ (by omega) hσd.le) M).toOuterMeasure
          {A | m ≤ (exactWeightRows σ A).card}).toReal +
        ((lpnMatrixPMF (approxSparseRowDistBinary d σ (by omega) hσd.le) M).toOuterMeasure
          {A | (exactWeightRows σ A).card < m}).toReal = 1 := by
    have hset : {A : Matrix (Fin M) (Fin d) (ZMod 2) | (exactWeightRows σ A).card < m} =
        {A : Matrix (Fin M) (Fin d) (ZMod 2) | m ≤ (exactWeightRows σ A).card}ᶜ := by
      ext A; simp [not_le]
    rw [hset]
    exact PMF.toOuterMeasure_toReal_add_compl _ _
  have hprob_nn : 0 ≤ successProb (lpnBinaryExactSparse m d σ η hσd.le h0 h1) alg :=
    ENNReal.toReal_nonneg
  have hprob_le1 : successProb (lpnBinaryExactSparse m d σ η hσd.le h0 h1) alg ≤ 1 :=
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one _ _)
  have hgood_nn : 0 ≤
      ((lpnMatrixPMF (approxSparseRowDistBinary d σ (by omega) hσd.le) M).toOuterMeasure
        {A | m ≤ (exactWeightRows σ A).card}).toReal := ENNReal.toReal_nonneg
  have hbad_nn : 0 ≤
      ((lpnMatrixPMF (approxSparseRowDistBinary d σ (by omega) hσd.le) M).toOuterMeasure
        {A | (exactWeightRows σ A).card < m}).toReal := ENNReal.toReal_nonneg
  have hbad' :
      ((lpnMatrixPMF (approxSparseRowDistBinary d σ (by omega) hσd.le) M).toOuterMeasure
        {A | (exactWeightRows σ A).card < m}).toReal ≤ ((2 : ℝ) ^ (3 * t))⁻¹ := hbad
  rw [successProb_lpnBinaryExactSparse] at halg hprob_nn hprob_le1
  rw [successProb_lpnBinaryApproxSparse]
  nlinarith

/-- Corollary `thm: approx_exact` (`new_reduction.tex:185-188`): binary approximate-to-exact
reduction for `1 ≤ σ < n`, `m ≥ 1200 * n`, and `M = ⌈3√σ · m⌉`. -/
theorem approx_exact {n σ m : ℕ} (hσ0 : 0 < σ) (hσn : σ < n) (hm : 1200 * n ≤ m)
    {η ε : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1)
    (alg : (Matrix (Fin m) (Fin n) (ZMod 2) × (Fin m → ZMod 2)) → PMF (Fin n → ZMod 2))
    (halg : ε ≤ successProb (lpnBinaryExactSparse m n σ η hσn.le h0 h1) alg) :
    let M : ℕ := ⌈3 * Real.sqrt (σ : ℝ) * (m : ℝ)⌉₊
    (∀ x : Matrix (Fin M) (Fin n) (ZMod 2) × (Fin M → ZMod 2),
        OracleComp.IsCostBounded (exactSparseQueryCost (F := ZMod 2) (m := m) (n := n))
          (approxToExactProg m σ x) 1) ∧
    ε - ((2 : ℝ) ^ n)⁻¹ ≤
      successProb (lpnBinaryApproxSparse M n σ η (by omega) hσn.le h0 h1)
        (approxToExactSolver σ alg) := by
  have h := approx_exact_binary_strong hσ0 hσn hm h0 h1 alg halg
  have hpow : ((2 : ℝ) ^ (3 * n))⁻¹ ≤ ((2 : ℝ) ^ n)⁻¹ := by
    refine inv_anti₀ (by positivity) ?_
    exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
  exact ⟨h.1, by linarith [h.2]⟩

end Papers.arxiv_2605_10056
