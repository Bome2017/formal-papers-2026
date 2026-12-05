module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noam Benson-Tilsen, "Dynamic $(Δ+ 1)$
   Vertex Coloring", arXiv:2601.07566, https://arxiv.org/abs/2601.07566. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2601_07566/README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Papers.arxiv_2601_07566.Preliminaries
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.GeomSum

/-!
# Warmup: Approximately Optimal Dynamic Coloring (Barba et al., 2017)

This module formalizes Section 2 (`sec:warmup`) of Noam Benson-Tilsen,
*Dynamic $(\Delta + 1)$ Vertex Coloring* (`arXiv:2601.07566`), covering the bucket-capacity
geometric sum, high-point invariants, and both dynamic coloring algorithms $\mathcal{A}_1$
(one-level partition) and $\mathcal{A}_2$ (two-level partition) from Table 1 (`tab:performance`).

## Main definitions

- `Papers.arxiv_2601_07566.bucketCapacitySum`: the geometric sum
  $\sum_{i=1}^{d} N_R^{(i-1)/d}$.
- `Papers.arxiv_2601_07566.highPoint`: the bucket high-point $h_i = N_R^{i/d} - N_R^{(i-1)/d}$.
- `Papers.arxiv_2601_07566.OneLevelState`, `OneLevelInv`, `oneLevelInsert`,
  `oneLevelInsertList`: the one-level dynamic coloring algorithm $\mathcal{A}_1$.
- `Papers.arxiv_2601_07566.TwoLevelState`, `TwoLevelInv`, `twoLevelInsert`,
  `twoLevelInsertList`: the two-level dynamic coloring algorithm $\mathcal{A}_2$.

## Main results

- `Papers.arxiv_2601_07566.bucketCapacitySum_eq` and `bucketCapacitySum_isBigO`:
  exact geometric sum identity and $O(N_R^{1 - 1/d}) \subseteq O(N_R)$ bound (Section 2).
- `Papers.arxiv_2601_07566.sum_highPoint_eq` and `highPoint_zero_gt_one`:
  telescoping sum of high points and the capacity vs. high-point note (Section 2).
- `Papers.arxiv_2601_07566.oneLevelInsertList_correct`: $\mathcal{A}_1$ maintains a proper
  coloring with $d \cdot k$ colors and at most $d (b - 1) T$ recolorings over $T < b^d$ vertex
  insertions (Table 1, row $\mathcal{A}_1$).
- `Papers.arxiv_2601_07566.twoLevelInsertList_correct`: $\mathcal{A}_2$ maintains a proper
  coloring with $d (b - 1) k$ colors and at most $d \cdot T$ recolorings over $T < b^d$ vertex
  insertions (Table 1, row $\mathcal{A}_2$).
-/

public section

namespace Papers.arxiv_2601_07566

open SimpleGraph

section GeometricSum

/-- The geometric sum `∑_{i=0}^{d-1} N^{i/d}` of sub-bucket capacities
(`arXiv:2601.07566`, Section 2). -/
noncomputable def bucketCapacitySum (N : ℝ) (d : ℕ) : ℝ :=
  ∑ i ∈ Finset.range d, N ^ ((i : ℝ) / (d : ℝ))

/-- Exact closed form for `bucketCapacitySum`:
`∑_{i=1}^d N^{(i-1)/d} = (N - 1) / (N^{1/d} - 1)` for `N > 1` and `d > 0`
(`arXiv:2601.07566`, Section 2). -/
theorem bucketCapacitySum_eq {N : ℝ} {d : ℕ} (hN : 1 < N) (hd : 0 < d) :
    bucketCapacitySum N d = (N - 1) / (N ^ (1 / (d : ℝ)) - 1) := by
  have hN0 : 0 ≤ N := by linarith
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
  have hrew : ∀ i : ℕ, N ^ ((i : ℝ) / (d : ℝ)) = (N ^ (1 / (d : ℝ))) ^ i := by
    intro i
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN0]
    congr 1
    ring
  simp only [bucketCapacitySum, hrew]
  have hr_gt : 1 < N ^ (1 / (d : ℝ)) := Real.one_lt_rpow hN (by positivity)
  rw [geom_sum_eq hr_gt.ne']
  congr 1
  rw [← Real.rpow_natCast, ← Real.rpow_mul hN0, one_div_mul_cancel hd_ne, Real.rpow_one]

/-- Explicit upper bound `bucketCapacitySum N d ≤ d * N^{1 - 1/d}` for `1 ≤ N` and `d > 0`
(`arXiv:2601.07566`, Section 2). -/
theorem bucketCapacitySum_le {N : ℝ} {d : ℕ} (hN : 1 ≤ N) (hd : 0 < d) :
    bucketCapacitySum N d ≤ (d : ℝ) * N ^ (1 - 1 / (d : ℝ)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  calc
    bucketCapacitySum N d
        = ∑ i ∈ Finset.range d, N ^ ((i : ℝ) / (d : ℝ)) := rfl
    _ ≤ ∑ _i ∈ Finset.range d, N ^ (1 - 1 / (d : ℝ)) := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hi_lt : i < d := Finset.mem_range.mp hi
      have hi_le : (i : ℝ) ≤ (d : ℝ) - 1 := by
        have hnat : i + 1 ≤ d := hi_lt
        have hcast : (i : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast hnat
        linarith
      refine Real.rpow_le_rpow_of_exponent_le hN ?_
      rw [div_le_iff₀ hd_pos]
      have hmul : (1 - 1 / (d : ℝ)) * (d : ℝ) = (d : ℝ) - 1 := by
        field_simp
      linarith
    _ = (d : ℝ) * N ^ (1 - 1 / (d : ℝ)) := by
      simp [Finset.sum_const, nsmul_eq_mul]

/-- The upper bound `N^{1 - 1/d} ≤ N` for `1 ≤ N` and `d > 0`. -/
theorem rpow_one_sub_inv_le_self {N : ℝ} {d : ℕ} (hN : 1 ≤ N) (hd : 0 < d) :
    N ^ (1 - 1 / (d : ℝ)) ≤ N := by
  have h1 : 1 - 1 / (d : ℝ) ≤ 1 := by
    have : 0 ≤ 1 / (d : ℝ) := by positivity
    linarith
  calc
    N ^ (1 - 1 / (d : ℝ)) ≤ N ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN h1
    _ = N := Real.rpow_one N

/-- Asymptotic bound `bucketCapacitySum N d = O(N^{1 - 1/d})` as `N → ∞` for fixed `d > 0`
(`arXiv:2601.07566`, Section 2). -/
theorem bucketCapacitySum_isBigO {d : ℕ} (hd : 0 < d) :
    (fun N : ℝ ↦ bucketCapacitySum N d) =O[Filter.atTop]
      (fun N : ℝ ↦ N ^ (1 - 1 / (d : ℝ))) := by
  refine Asymptotics.IsBigO.of_bound (d : ℝ) ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with N hN
  have hsum_nonneg : 0 ≤ bucketCapacitySum N d :=
    Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (by linarith) _
  have hrhs_nonneg : 0 ≤ N ^ (1 - 1 / (d : ℝ)) := Real.rpow_nonneg (by linarith) _
  rw [Real.norm_of_nonneg hsum_nonneg, Real.norm_of_nonneg hrhs_nonneg]
  exact bucketCapacitySum_le hN hd

/-- Bucket high-point `h_{i+1} = N^{(i+1)/d} - N^{i/d}` (0-indexed `i < d`)
(`arXiv:2601.07566`, Section 2). -/
noncomputable def highPoint (N : ℝ) (d i : ℕ) : ℝ :=
  N ^ (((i + 1 : ℕ) : ℝ) / (d : ℝ)) - N ^ ((i : ℝ) / (d : ℝ))

/-- The high points telescope to `N - 1` for `d > 0`. -/
theorem sum_highPoint_eq {N : ℝ} {d : ℕ} (hd : 0 < d) :
    ∑ i ∈ Finset.range d, highPoint N d i = N - 1 := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have htel := Finset.sum_range_sub (fun i : ℕ ↦ N ^ ((i : ℝ) / (d : ℝ))) d
  simp only [highPoint]
  rw [htel]
  simp only [Nat.cast_zero, zero_div, Real.rpow_zero, div_self hd_ne, Real.rpow_one]

/-- Clarification of Section 2 (comparing `N^{(i-1)/d}` with `h_i = N^{i/d} - N^{(i-1)/d}`):
for `i = 0` (1-indexed `i = 1`) and `N > 2^d`, `h_1 = N^{1/d} - 1 > 1 = N^0`, confirming
that `N^{(i-1)/d}` is the sub-bucket capacity while `V_i` has capacity `N^{i/d}`. -/
theorem highPoint_zero_gt_one {N : ℝ} {d : ℕ} (hd : 0 < d) (hN : (2 : ℝ) ^ d < N) :
    1 < highPoint N d 0 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
  have h2 : 2 < N ^ (1 / (d : ℝ)) := by
    have hpow : ((2 : ℝ) ^ d) ^ (1 / (d : ℝ)) = 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        mul_one_div_cancel hd_ne, Real.rpow_one]
    rw [← hpow]
    exact Real.rpow_lt_rpow (by positivity) hN (by positivity)
  simp only [highPoint, zero_add, Nat.cast_one, Nat.cast_zero, zero_div, Real.rpow_zero]
  linarith

end GeometricSum

section BaseBArithmetic

private theorem sum_geom_pred (b m : ℕ) (hb : 1 ≤ b) :
    ∑ i ∈ Finset.range m, (b - 1) * b ^ i = b ^ m - 1 := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    have hpow : 1 ≤ b ^ k := Nat.one_le_pow k b hb
    have hmul : (b - 1) * b ^ k = b ^ (k + 1) - b ^ k := by
      rw [pow_succ', Nat.sub_mul, one_mul]
    rw [hmul]
    have hle : b ^ k ≤ b ^ (k + 1) := by
      rw [pow_succ']
      exact Nat.le_mul_of_pos_left _ hb
    omega

private theorem sum_fin_lt_geom_pred {d : ℕ} (b : ℕ) (hb : 1 ≤ b) (m : Fin d) :
    ∑ i ∈ Finset.univ.filter (· < m), (b - 1) * b ^ i.val = b ^ m.val - 1 := by
  have hbij :
      ∑ i ∈ Finset.univ.filter (· < m), (b - 1) * b ^ i.val =
      ∑ j ∈ Finset.range m.val, (b - 1) * b ^ j := by
    refine Finset.sum_bij (fun i _ ↦ i.val) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact Finset.mem_range.mpr hi
    · intro i₁ _ i₂ _ h
      exact Fin.ext h
    · intro j hj
      have hj_lt : j < m.val := Finset.mem_range.mp hj
      refine ⟨⟨j, lt_trans hj_lt m.isLt⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hj_lt
    · intro _ _
      rfl
  rw [hbij, sum_geom_pred b m.val hb]

private theorem sum_fin_all_geom_pred (d b : ℕ) (hb : 1 ≤ b) :
    ∑ i : Fin d, (b - 1) * b ^ i.val = b ^ d - 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ (b - 1) * b ^ j) d, sum_geom_pred b d hb]

end BaseBArithmetic

section AlgorithmA1

variable {V : Type*}

/-- State of the one-level dynamic vertex-coloring algorithm `A₁` with `d` buckets and `k`
colors per bucket, using `d * k` colors in total (`arXiv:2601.07566`, Section 2). -/
@[ext]
structure OneLevelState (V : Type*) (d k : ℕ) where
  /-- Vertices currently stored in each first-level bucket `V_i`. -/
  bucket : Fin d → Finset V
  /-- Current color `(bucketIndex, localColor)` of each vertex. -/
  color : V → Fin d × Fin k
  /-- Cumulative number of vertex recolorings performed. -/
  totalRecolorings : ℕ

/-- The set of all active vertices currently stored in `st`. -/
def OneLevelState.active [DecidableEq V] {d k : ℕ} (st : OneLevelState V d k) : Finset V :=
  Finset.univ.biUnion st.bucket

/-- Structural and coloring invariant of `A₁` with base `b`: pairwise disjoint buckets,
base-`b` digit sizes (respecting the high-point bound `(b - 1) * b^i`), bucket-local palettes,
and properness on active vertices (`arXiv:2601.07566`, Section 2). -/
structure OneLevelInv [DecidableEq V] {d k : ℕ} (G : SimpleGraph V) (b : ℕ)
    (st : OneLevelState V d k) : Prop where
  /-- Distinct buckets are disjoint. -/
  disjoint : ∀ i j : Fin d, i ≠ j → Disjoint (st.bucket i) (st.bucket j)
  /-- Each bucket `i` holds `c * b^i` vertices for some `c < b` (so `≤ (b - 1) * b^i`). -/
  digitSize : ∀ i : Fin d, ∃ c < b, (st.bucket i).card = c * b ^ i.val
  /-- Every vertex in bucket `i` receives a color from bucket `i`'s disjoint palette. -/
  palette : ∀ (i : Fin d) (v : V), v ∈ st.bucket i → (st.color v).1 = i
  /-- The current coloring is proper on the active subgraph. -/
  proper : ∀ u ∈ st.active, ∀ v ∈ st.active, G.Adj u v → st.color u ≠ st.color v

/-- Initial empty state of `A₁` (requires `0 < d` and `0 < k` for a default dummy color on
inactive vertices). -/
def oneLevelInit {d k : ℕ} (hd : 0 < d) (hk : 0 < k) : OneLevelState V d k where
  bucket := fun _ ↦ ∅
  color := fun _ ↦ (⟨0, hd⟩, ⟨0, hk⟩)
  totalRecolorings := 0

/-- The active set of `oneLevelInit` is empty. -/
@[simp]
theorem oneLevelInit_active [DecidableEq V] {d k : ℕ} (hd : 0 < d) (hk : 0 < k) :
    (oneLevelInit (V := V) hd hk).active = ∅ := by
  ext x
  simp [OneLevelState.active, oneLevelInit]

/-- `oneLevelInit` satisfies `OneLevelInv` whenever `0 < b`. -/
theorem oneLevelInit_inv [DecidableEq V] {d k : ℕ} (G : SimpleGraph V) {b : ℕ}
    (hb : 0 < b) (hd : 0 < d) (hk : 0 < k) :
    OneLevelInv G b (oneLevelInit hd hk) where
  disjoint _ _ _ := Finset.disjoint_empty_left _
  digitSize _ := ⟨0, hb, by simp [oneLevelInit]⟩
  palette _ _ hv := by simp [oneLevelInit] at hv
  proper _ hu := by simp [oneLevelInit_active] at hu

/-- Potential function `Φ₁(st) = (b - 1) * ∑_i (d - 1 - i) * |V_i|` for the amortized
recoloring analysis of `A₁`. -/
def oneLevelPotential {d k : ℕ} (b : ℕ) (st : OneLevelState V d k) : ℕ :=
  (b - 1) * ∑ i : Fin d, (d - 1 - i.val) * (st.bucket i).card

/-- The potential of `oneLevelInit` is `0`. -/
@[simp]
theorem oneLevelPotential_init {d k : ℕ} (b : ℕ) (hd : 0 < d) (hk : 0 < k) :
    oneLevelPotential (V := V) b (oneLevelInit hd hk) = 0 := by
  simp [oneLevelPotential, oneLevelInit]

/-- Active vertex cardinality equals the sum of bucket cardinalities under `OneLevelInv`. -/
theorem OneLevelInv.card_active [DecidableEq V] {d k : ℕ} {G : SimpleGraph V} {b : ℕ}
    {st : OneLevelState V d k} (hinv : OneLevelInv G b st) :
    st.active.card = ∑ i : Fin d, (st.bucket i).card := by
  refine Finset.card_biUnion fun i _ j _ hij ↦ hinv.disjoint i j hij

/-- Existence of a non-full landing level when `st.active.card + 1 < b ^ d`. -/
theorem OneLevelInv.exists_nonfull [DecidableEq V] {d k : ℕ} {G : SimpleGraph V} {b : ℕ}
    {st : OneLevelState V d k} (hb : 2 ≤ b) (hinv : OneLevelInv G b st)
    (hcap : st.active.card + 1 < b ^ d) :
    ∃ m : Fin d, (st.bucket m).card < (b - 1) * b ^ m.val := by
  by_contra hnone
  push Not at hnone
  have hsum : b ^ d - 1 ≤ st.active.card := by
    rw [hinv.card_active, ← sum_fin_all_geom_pred d b (by omega)]
    exact Finset.sum_le_sum fun i _ ↦ hnone i
  have hpow : 1 ≤ b ^ d := Nat.one_le_pow d b (by omega)
  omega

/-- Inserts vertex `v` into `A₁` using base `b` and a proper `k`-coloring `χ₀` of `G`
(`arXiv:2601.07566`, Section 2.1). When a non-full landing bucket exists (guaranteed for
`st.active.card + 1 < b ^ d`), all overflowing prefix buckets `i < m` cascade into bucket `m`
and bucket `m` is recolored using its local `k`-color palette. -/
noncomputable def oneLevelInsert [DecidableEq V] {d k : ℕ} {G : SimpleGraph V}
    (b : ℕ) (χ₀ : G.Coloring (Fin k)) (st : OneLevelState V d k) (v : V) :
    OneLevelState V d k := by
  classical
  let nonfull : Finset (Fin d) :=
    Finset.univ.filter fun i ↦ (st.bucket i).card < (b - 1) * b ^ i.val
  exact if hne : nonfull.Nonempty then
    let m : Fin d := nonfull.min' hne
    let lower : Finset V := (Finset.univ.filter (· < m)).biUnion st.bucket
    let merged : Finset V := insert v (lower ∪ st.bucket m)
    { bucket := fun i ↦ if i < m then ∅ else if i = m then merged else st.bucket i
      color := fun u ↦ if u ∈ merged then (m, χ₀ u) else st.color u
      totalRecolorings := st.totalRecolorings + merged.card }
  else
    { bucket := fun _ ↦ ∅
      color := st.color
      totalRecolorings := st.totalRecolorings + (st.active.card + 1) }

/-- Single-insertion correctness and amortized potential inequality for `A₁`:
inserting a fresh vertex `v ∉ st.active` while `st.active.card + 1 < b^d` preserves
`OneLevelInv`, inserts `v` into `active`, and satisfies
`recolorings + Φ₁(st') ≤ Φ₁(st) + d * (b - 1)` (`arXiv:2601.07566`, Section 2). -/
theorem oneLevelInsert_correct [DecidableEq V] {d k : ℕ} {G : SimpleGraph V}
    {b : ℕ} (hb : 2 ≤ b) (χ₀ : G.Coloring (Fin k)) {st : OneLevelState V d k}
    (hinv : OneLevelInv G b st) {v : V} (hv : v ∉ st.active)
    (hcap : st.active.card + 1 < b ^ d) :
    let st' := oneLevelInsert b χ₀ st v
    OneLevelInv G b st' ∧
    st'.active = insert v st.active ∧
    (st'.totalRecolorings - st.totalRecolorings) + oneLevelPotential b st' ≤
      oneLevelPotential b st + d * (b - 1) ∧
    st.totalRecolorings ≤ st'.totalRecolorings := by
  classical
  let nonfull : Finset (Fin d) :=
    Finset.univ.filter fun i ↦ (st.bucket i).card < (b - 1) * b ^ i.val
  have hne : nonfull.Nonempty := by
    obtain ⟨m₀, hm₀⟩ := hinv.exists_nonfull hb hcap
    exact ⟨m₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm₀⟩⟩
  let m : Fin d := nonfull.min' hne
  let lower : Finset V := (Finset.univ.filter (· < m)).biUnion st.bucket
  let merged : Finset V := insert v (lower ∪ st.bucket m)
  have hm_mem : m ∈ nonfull := Finset.min'_mem nonfull hne
  have hm_lt : (st.bucket m).card < (b - 1) * b ^ m.val := (Finset.mem_filter.mp hm_mem).2
  have hbelow : ∀ i : Fin d, i < m → (st.bucket i).card = (b - 1) * b ^ i.val := by
    intro i hi
    have hnot : i ∉ nonfull := fun him ↦ not_lt_of_ge (Finset.min'_le nonfull i him) hi
    have hge : (b - 1) * b ^ i.val ≤ (st.bucket i).card := by
      simp only [nonfull, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
      exact hnot
    obtain ⟨c, hc, hcard⟩ := hinv.digitSize i
    have hle : (st.bucket i).card ≤ (b - 1) * b ^ i.val := by
      rw [hcard]
      exact Nat.mul_le_mul_right _ (by omega)
    omega
  have hlower_disj_m : Disjoint lower (st.bucket m) := by
    rw [Finset.disjoint_left]
    intro x hx hxm
    obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.mp hx
    have him : i < m := (Finset.mem_filter.mp hi).2
    exact Finset.disjoint_left.mp (hinv.disjoint i m (ne_of_lt him)) hxi hxm
  have hv_not_lower : v ∉ lower := fun h ↦ by
    obtain ⟨i, _, hvi⟩ := Finset.mem_biUnion.mp h
    exact hv (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hvi⟩)
  have hv_not_m : v ∉ st.bucket m := fun h ↦
    hv (Finset.mem_biUnion.mpr ⟨m, Finset.mem_univ _, h⟩)
  have hlower_card : lower.card = b ^ m.val - 1 := by
    rw [Finset.card_biUnion fun i _ j _ hij ↦ hinv.disjoint i j hij]
    calc
      ∑ i ∈ Finset.univ.filter (· < m), (st.bucket i).card
          = ∑ i ∈ Finset.univ.filter (· < m), (b - 1) * b ^ i.val :=
        Finset.sum_congr rfl fun i hi ↦ hbelow i (Finset.mem_filter.mp hi).2
      _ = b ^ m.val - 1 := sum_fin_lt_geom_pred b (by omega) m
  have hmerged_card : merged.card = b ^ m.val + (st.bucket m).card := by
    have hv_not_union : v ∉ lower ∪ st.bucket m := by
      simp [Finset.mem_union, hv_not_lower, hv_not_m]
    rw [Finset.card_insert_of_notMem hv_not_union, Finset.card_union_of_disjoint hlower_disj_m,
      hlower_card]
    have hpow : 1 ≤ b ^ m.val := Nat.one_le_pow m.val b (by omega)
    omega
  have hst'_eq : oneLevelInsert b χ₀ st v =
      { bucket := fun i ↦ if i < m then ∅ else if i = m then merged else st.bucket i
        color := fun u ↦ if u ∈ merged then (m, χ₀ u) else st.color u
        totalRecolorings := st.totalRecolorings + merged.card } := by
    unfold oneLevelInsert
    simp only [nonfull, hne, ↓reduceDIte, m, lower, merged]
  rw [hst'_eq]
  dsimp only
  have hactive :
      (Finset.univ.biUnion fun i ↦ if i < m then ∅ else if i = m then merged else st.bucket i) =
      insert v st.active := by
    ext u
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_insert,
      OneLevelState.active]
    constructor
    · rintro ⟨i, hi⟩
      split_ifs at hi with hlt heq
      · simp at hi
      · rcases Finset.mem_insert.mp hi with rfl | hlu
        · exact Or.inl rfl
        · rcases Finset.mem_union.mp hlu with hl | hm'
          · obtain ⟨j, _, huj⟩ := Finset.mem_biUnion.mp hl
            exact Or.inr ⟨j, huj⟩
          · exact Or.inr ⟨m, hm'⟩
      · exact Or.inr ⟨i, hi⟩
    · rintro (rfl | ⟨i, hui⟩)
      · refine ⟨m, ?_⟩
        simp [merged]
      · by_cases hlt : i < m
        · refine ⟨m, ?_⟩
          simp only [lt_irrefl, ↓reduceIte, merged, Finset.mem_insert, Finset.mem_union]
          exact Or.inr (Or.inl (Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hlt⟩, hui⟩))
        · by_cases heq : i = m
          · subst heq
            refine ⟨m, ?_⟩
            simp [merged, hui]
          · refine ⟨i, ?_⟩
            simp [hlt, heq, hui]
  have hinv' : OneLevelInv G b
      { bucket := fun i ↦ if i < m then ∅ else if i = m then merged else st.bucket i
        color := fun u ↦ if u ∈ merged then (m, χ₀ u) else st.color u
        totalRecolorings := st.totalRecolorings + merged.card } := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i j hij
      dsimp only
      by_cases hi1 : i < m
      · simp [hi1]
      · by_cases hj1 : j < m
        · simp [hj1]
        · simp only [hi1, hj1, ↓reduceIte]
          by_cases hi2 : i = m <;> by_cases hj2 : j = m
          · exact absurd (hi2.trans hj2.symm) hij
          · subst hi2
            simp only [hj2, ↓reduceIte]
            rw [Finset.disjoint_left]
            intro x hxm hxj
            rcases Finset.mem_insert.mp hxm with rfl | hlu
            · exact hv (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hxj⟩)
            · rcases Finset.mem_union.mp hlu with hl | hm'
              · obtain ⟨r, hr, hxr⟩ := Finset.mem_biUnion.mp hl
                have hrm : r < m := (Finset.mem_filter.mp hr).2
                have hrj : r ≠ j := fun h ↦ hj1 (h ▸ hrm)
                exact Finset.disjoint_left.mp (hinv.disjoint r j hrj) hxr hxj
              · exact Finset.disjoint_left.mp (hinv.disjoint m j hij) hm' hxj
          · subst hj2
            simp only [hi2, ↓reduceIte]
            rw [Finset.disjoint_right]
            intro x hxm hxi
            rcases Finset.mem_insert.mp hxm with rfl | hlu
            · exact hv (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hxi⟩)
            · rcases Finset.mem_union.mp hlu with hl | hm'
              · obtain ⟨r, hr, hxr⟩ := Finset.mem_biUnion.mp hl
                have hrm : r < m := (Finset.mem_filter.mp hr).2
                have hri : r ≠ i := fun h ↦ hi1 (h ▸ hrm)
                exact Finset.disjoint_left.mp (hinv.disjoint r i hri) hxr hxi
              · exact Finset.disjoint_left.mp (hinv.disjoint m i hij.symm) hm' hxi
          · simp only [hi2, hj2, ↓reduceIte]
            exact hinv.disjoint i j hij
    · intro i
      dsimp only
      split_ifs with hlt heq
      · exact ⟨0, by omega, by simp⟩
      · subst heq
        obtain ⟨c, hc, hcard⟩ := hinv.digitSize m
        have hc_lt : c < b - 1 := by
          rw [hcard] at hm_lt
          by_contra hge
          have h1 : (b - 1) * b ^ m.val ≤ c * b ^ m.val :=
            Nat.mul_le_mul_right _ (by omega)
          omega
        refine ⟨c + 1, by omega, ?_⟩
        rw [hmerged_card, hcard]
        ring
      · exact hinv.digitSize i
    · intro i u hu
      dsimp only at hu ⊢
      split_ifs at hu with hlt heq
      · simp at hu
      · subst heq
        simp [hu]
      · have hu_not : u ∉ merged := by
          intro hum
          rcases Finset.mem_insert.mp hum with rfl | hlu
          · exact hv (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hu⟩)
          · rcases Finset.mem_union.mp hlu with hl | hm'
            · obtain ⟨r, hr, hur⟩ := Finset.mem_biUnion.mp hl
              have hrm : r < m := (Finset.mem_filter.mp hr).2
              have hri : r ≠ i := fun h ↦ hlt (h ▸ hrm)
              exact Finset.disjoint_left.mp (hinv.disjoint r i hri) hur hu
            · exact Finset.disjoint_left.mp (hinv.disjoint m i (Ne.symm heq)) hm' hu
        simp only [hu_not, ↓reduceIte]
        exact hinv.palette i u hu
    · intro u hu w hw hadj
      by_cases hum : u ∈ merged <;> by_cases hwm : w ∈ merged
      · simp only [hum, hwm, ↓reduceIte]
        intro heq
        exact χ₀.valid hadj (congrArg Prod.snd heq)
      · simp only [hum, hwm, ↓reduceIte]
        intro heq
        have hwa : w ∈ st.active := by
          have hw' : w ∈ insert v st.active := hactive ▸ hw
          rcases Finset.mem_insert.mp hw' with rfl | h
          · exact absurd (Finset.mem_insert_self w _) hwm
          · exact h
        obtain ⟨j, _, hwj⟩ := Finset.mem_biUnion.mp hwa
        have hjm : j ≠ m := by
          intro h
          subst h
          exact hwm (Finset.mem_insert_of_mem (Finset.mem_union_right _ hwj))
        have hpal := hinv.palette j w hwj
        exact hjm (hpal.symm.trans (congrArg Prod.fst heq).symm)
      · simp only [hum, hwm, ↓reduceIte]
        intro heq
        have hua : u ∈ st.active := by
          have hu' : u ∈ insert v st.active := hactive ▸ hu
          rcases Finset.mem_insert.mp hu' with rfl | h
          · exact absurd (Finset.mem_insert_self u _) hum
          · exact h
        obtain ⟨j, _, huj⟩ := Finset.mem_biUnion.mp hua
        have hjm : j ≠ m := by
          intro h
          subst h
          exact hum (Finset.mem_insert_of_mem (Finset.mem_union_right _ huj))
        have hpal := hinv.palette j u huj
        exact hjm (hpal.symm.trans (congrArg Prod.fst heq))
      · simp only [hum, hwm, ↓reduceIte]
        have hua : u ∈ st.active := by
          have hu' : u ∈ insert v st.active := hactive ▸ hu
          rcases Finset.mem_insert.mp hu' with rfl | h
          · exact absurd (Finset.mem_insert_self u _) hum
          · exact h
        have hwa : w ∈ st.active := by
          have hw' : w ∈ insert v st.active := hactive ▸ hw
          rcases Finset.mem_insert.mp hw' with rfl | h
          · exact absurd (Finset.mem_insert_self w _) hwm
          · exact h
        exact hinv.proper u hua w hwa hadj
  refine ⟨hinv', hactive, ?_, Nat.le_add_right _ _⟩
  rw [Nat.add_sub_cancel_left]
  -- Potential drop calculation: `merged.card + Φ₁(st') ≤ Φ₁(st) + d * (b - 1)`.
  let b' : Fin d → Finset V :=
    fun i ↦ if i < m then (∅ : Finset V) else if i = m then merged else st.bucket i
  have hsum_drop :
      (∑ i : Fin d, (d - 1 - i.val) * (b' i).card) + (b ^ m.val - 1) ≤
      (∑ i : Fin d, (d - 1 - i.val) * (st.bucket i).card) + (d - 1 - m.val) := by
    let S_lt := Finset.univ.filter (· < m)
    let S_gt := Finset.univ.filter (m < ·)
    have hsplit : ∀ f : Fin d → ℕ,
        ∑ i : Fin d, f i = (∑ i ∈ S_lt, f i) + f m + ∑ i ∈ S_gt, f i := by
      intro f
      have hunion : (Finset.univ : Finset (Fin d)) = S_lt ∪ insert m S_gt := by
        ext i
        simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and,
          Finset.mem_insert, S_lt, S_gt]
        rcases lt_trichotomy i m with h | h | h
        · exact ⟨fun _ ↦ Or.inl h, fun _ ↦ trivial⟩
        · exact ⟨fun _ ↦ Or.inr (Or.inl h), fun _ ↦ trivial⟩
        · exact ⟨fun _ ↦ Or.inr (Or.inr h), fun _ ↦ trivial⟩
      have hdisj1 : Disjoint S_lt (insert m S_gt) := by
        rw [Finset.disjoint_left]
        intro i hi h2
        have hlt : i < m := (Finset.mem_filter.mp hi).2
        rcases Finset.mem_insert.mp h2 with rfl | hgt
        · exact lt_irrefl _ hlt
        · exact lt_asymm hlt (Finset.mem_filter.mp hgt).2
      have hm_not : m ∉ S_gt := by
        simp [S_gt]
      rw [hunion, Finset.sum_union hdisj1, Finset.sum_insert hm_not]
      omega
    rw [hsplit, hsplit]
    have hlt_zero : ∑ i ∈ S_lt, (d - 1 - i.val) * (b' i).card = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have him : i < m := (Finset.mem_filter.mp hi).2
      simp [b', him]
    have hgt_eq :
        ∑ i ∈ S_gt, (d - 1 - i.val) * (b' i).card =
        ∑ i ∈ S_gt, (d - 1 - i.val) * (st.bucket i).card := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hmi : m < i := (Finset.mem_filter.mp hi).2
      simp [b', not_lt_of_gt hmi, ne_of_gt hmi]
    have hm_eq :
        (d - 1 - m.val) * (b' m).card =
        (d - 1 - m.val) * (b ^ m.val + (st.bucket m).card) := by
      simp [b', hmerged_card]
    rw [hlt_zero, zero_add, hgt_eq, hm_eq]
    have hlt_lb :
        (d - 1 - m.val + 1) * (b ^ m.val - 1) ≤
        ∑ i ∈ S_lt, (d - 1 - i.val) * (st.bucket i).card := by
      calc
        (d - 1 - m.val + 1) * (b ^ m.val - 1)
            = (d - 1 - m.val + 1) * ∑ i ∈ S_lt, (b - 1) * b ^ i.val := by
              rw [sum_fin_lt_geom_pred b (by omega) m]
        _ = ∑ i ∈ S_lt, (d - 1 - m.val + 1) * ((b - 1) * b ^ i.val) := by
              rw [Finset.mul_sum]
        _ ≤ ∑ i ∈ S_lt, (d - 1 - i.val) * (st.bucket i).card := by
              refine Finset.sum_le_sum fun i hi ↦ ?_
              have him : i < m := (Finset.mem_filter.mp hi).2
              rw [hbelow i him]
              refine Nat.mul_le_mul_right _ ?_
              have hmlt : m.val < d := m.isLt
              omega
    have hpow : 1 ≤ b ^ m.val := Nat.one_le_pow m.val b (by omega)
    have hmul_expand :
        (d - 1 - m.val) * (b ^ m.val + (st.bucket m).card) =
        (d - 1 - m.val) * (b ^ m.val - 1) + (d - 1 - m.val) +
          (d - 1 - m.val) * (st.bucket m).card := by
      have hsplit1 : b ^ m.val = (b ^ m.val - 1) + 1 := by omega
      conv_lhs => rw [hsplit1]
      ring
    have hmul_lb :
        (d - 1 - m.val) * (b ^ m.val - 1) + (b ^ m.val - 1) =
        (d - 1 - m.val + 1) * (b ^ m.val - 1) := by ring
    omega
  have hmerged_le : merged.card ≤ (b - 1) * b ^ m.val := by
    obtain ⟨c, hc, hcard⟩ := hinv.digitSize m
    have hc_lt : c < b - 1 := by
      rw [hcard] at hm_lt
      by_contra hge
      have h1 : (b - 1) * b ^ m.val ≤ c * b ^ m.val :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    rw [hmerged_card, hcard]
    have h1 : b ^ m.val + c * b ^ m.val = (c + 1) * b ^ m.val := by ring
    rw [h1]
    exact Nat.mul_le_mul_right _ (by omega)
  have hpot_mul := Nat.mul_le_mul_left (b - 1) hsum_drop
  simp only [oneLevelPotential]
  have hpow : 1 ≤ b ^ m.val := Nat.one_le_pow m.val b (by omega)
  have hmul1 : (b - 1) * (b ^ m.val - 1) + (b - 1) = (b - 1) * b ^ m.val := by
    have h1 : b ^ m.val = (b ^ m.val - 1) + 1 := by omega
    conv_rhs => rw [h1]
    ring
  have hdm : d - 1 - m.val + 1 ≤ d := by
    have hmlt : m.val < d := m.isLt
    omega
  have hdm_mul : (b - 1) * (d - 1 - m.val) + (b - 1) ≤ d * (b - 1) := by
    calc
      (b - 1) * (d - 1 - m.val) + (b - 1) = (b - 1) * (d - 1 - m.val + 1) := by ring
      _ ≤ (b - 1) * d := Nat.mul_le_mul_left _ hdm
      _ = d * (b - 1) := Nat.mul_comm _ _
  have hexp1 :
      (b - 1) * ((∑ i : Fin d, (d - 1 - i.val) * (b' i).card) + (b ^ m.val - 1)) =
      (b - 1) * (∑ i : Fin d, (d - 1 - i.val) * (b' i).card) +
        (b - 1) * (b ^ m.val - 1) := Nat.mul_add _ _ _
  have hexp2 :
      (b - 1) * ((∑ i : Fin d, (d - 1 - i.val) * (st.bucket i).card) + (d - 1 - m.val)) =
      (b - 1) * (∑ i : Fin d, (d - 1 - i.val) * (st.bucket i).card) +
        (b - 1) * (d - 1 - m.val) := Nat.mul_add _ _ _
  change merged.card + (b - 1) * (∑ i : Fin d, (d - 1 - i.val) * (b' i).card) ≤
    (b - 1) * (∑ i : Fin d, (d - 1 - i.val) * (st.bucket i).card) + d * (b - 1)
  omega

/-- Runs `A₁` over a list of vertex insertions starting from `oneLevelInit`. -/
noncomputable def oneLevelInsertList [DecidableEq V] {d k : ℕ} {G : SimpleGraph V}
    (b : ℕ) (hd : 0 < d) (hk : 0 < k) (χ₀ : G.Coloring (Fin k)) (vs : List V) :
    OneLevelState V d k :=
  vs.foldl (oneLevelInsert b χ₀) (oneLevelInit hd hk)

/-- Performance and approximation-tightness theorem for `A₁` (Table 1, row `A₁`,
`arXiv:2601.07566`, Section 2): over any sequence of `T < b^d` distinct vertex insertions
into a `k`-colorable graph, `A₁` maintains a proper coloring using `d * k` colors
(`O(d)`-approximation) and performs at most `d * (b - 1) * T` total recolorings
(`O(d * N^{1/d})` amortized per insertion). -/
theorem oneLevelInsertList_correct [DecidableEq V] {d k : ℕ} {G : SimpleGraph V}
    {b : ℕ} (hb : 2 ≤ b) (hd : 0 < d) (hk : 0 < k) (χ₀ : G.Coloring (Fin k))
    (vs : List V) (hnodup : vs.Nodup) (hlen : vs.length < b ^ d) :
    let st := oneLevelInsertList b hd hk χ₀ vs
    OneLevelInv G b st ∧
    st.active = vs.toFinset ∧
    st.totalRecolorings ≤ d * (b - 1) * vs.length := by
  suffices ∀ (xs : List V) (st₀ : OneLevelState V d k),
      OneLevelInv G b st₀ → xs.Nodup → (∀ x ∈ xs, x ∉ st₀.active) →
      st₀.active.card + xs.length < b ^ d →
      let st := xs.foldl (oneLevelInsert b χ₀) st₀
      OneLevelInv G b st ∧
      st.active = st₀.active ∪ xs.toFinset ∧
      st.totalRecolorings + oneLevelPotential b st ≤
        st₀.totalRecolorings + oneLevelPotential b st₀ + d * (b - 1) * xs.length by
    have h := this vs (oneLevelInit hd hk) (oneLevelInit_inv G (by omega) hd hk) hnodup
      (by simp) (by simpa using hlen)
    refine ⟨h.1, ?_, ?_⟩
    · simpa [oneLevelInsertList] using h.2.1
    · have hpot := h.2.2
      rw [oneLevelPotential_init] at hpot
      change (oneLevelInsertList b hd hk χ₀ vs).totalRecolorings +
          oneLevelPotential b (oneLevelInsertList b hd hk χ₀ vs) ≤
        0 + 0 + d * (b - 1) * vs.length at hpot
      omega
  intro xs
  induction xs with
  | nil =>
    intro st₀ hinv _ _ _
    exact ⟨hinv, by simp, by simp⟩
  | cons x tl ih =>
    intro st₀ hinv hnd hdisj hlen₀
    rw [List.nodup_cons] at hnd
    have hx_not : x ∉ st₀.active := hdisj x (by simp)
    have hcap1 : st₀.active.card + 1 < b ^ d := by
      simp only [List.length_cons] at hlen₀
      omega
    have hstep := oneLevelInsert_correct hb χ₀ hinv hx_not hcap1
    let st₁ := oneLevelInsert b χ₀ st₀ x
    have hdisj₁ : ∀ y ∈ tl, y ∉ st₁.active := by
      intro y hy
      rw [hstep.2.1, Finset.mem_insert, not_or]
      exact ⟨fun heq ↦ hnd.1 (heq ▸ hy), hdisj y (by simp [hy])⟩
    have hlen₁ : st₁.active.card + tl.length < b ^ d := by
      rw [hstep.2.1, Finset.card_insert_of_notMem hx_not]
      simp only [List.length_cons] at hlen₀
      omega
    have hrec := ih st₁ hstep.1 hnd.2 hdisj₁ hlen₁
    refine ⟨hrec.1, ?_, ?_⟩
    · rw [List.foldl_cons, hrec.2.1, hstep.2.1]
      ext u
      simp only [List.toFinset_cons, Finset.mem_union, Finset.mem_insert]
      tauto
    · simp only [List.foldl_cons, List.length_cons]
      have h1 : (st₁.totalRecolorings - st₀.totalRecolorings) + oneLevelPotential b st₁ ≤
          oneLevelPotential b st₀ + d * (b - 1) := hstep.2.2.1
      have h2 : st₀.totalRecolorings ≤ st₁.totalRecolorings := hstep.2.2.2
      have h3 := hrec.2.2
      have hmul : d * (b - 1) * (tl.length + 1) = d * (b - 1) + d * (b - 1) * tl.length := by
        ring
      change (tl.foldl (oneLevelInsert b χ₀) st₁).totalRecolorings +
          oneLevelPotential b (tl.foldl (oneLevelInsert b χ₀) st₁) ≤
        st₀.totalRecolorings + oneLevelPotential b st₀ + d * (b - 1) * (tl.length + 1)
      omega

end AlgorithmA1

section AlgorithmA2

variable {V : Type*}

/-- State of the two-level dynamic vertex-coloring algorithm `A₂` with `d` levels, `b - 1`
active sub-buckets per level (plus an implicit empty reset bucket), and `k` colors per
sub-bucket, using `d * (b - 1) * k` colors in total (`arXiv:2601.07566`, Section 2). -/
@[ext]
structure TwoLevelState (V : Type*) (d b k : ℕ) where
  /-- Number of occupied sub-buckets at each level `i` (at most `b - 1`). -/
  used : Fin d → ℕ
  /-- Sub-buckets `V_{i, j}` at level `i`, index `j < b - 1`. -/
  subbucket : Fin d → Fin (b - 1) → Finset V
  /-- Current color `((level, subbucket), localColor)` of each vertex. -/
  color : V → (Fin d × Fin (b - 1)) × Fin k
  /-- Cumulative number of vertex recolorings performed. -/
  totalRecolorings : ℕ

/-- All vertices currently stored at level `i` across its sub-buckets. -/
def TwoLevelState.levelVerts [DecidableEq V] {d b k : ℕ} (st : TwoLevelState V d b k)
    (i : Fin d) : Finset V :=
  Finset.univ.biUnion (st.subbucket i)

/-- All active vertices currently stored in `st`. -/
def TwoLevelState.active [DecidableEq V] {d b k : ℕ} (st : TwoLevelState V d b k) : Finset V :=
  Finset.univ.biUnion st.levelVerts

/-- Structural and coloring invariant of `A₂` (`arXiv:2601.07566`, Section 2):
left-packed occupied sub-buckets of size `b^i`, pairwise disjointness across all `(i, j)`,
sub-bucket-local color palettes, and properness on active vertices. -/
structure TwoLevelInv [DecidableEq V] {d b k : ℕ} (G : SimpleGraph V)
    (st : TwoLevelState V d b k) : Prop where
  /-- At most `b - 1` sub-buckets are occupied at each level. -/
  usedLe : ∀ i : Fin d, st.used i ≤ b - 1
  /-- Distinct `(level, subbucket)` slots are disjoint. -/
  disjoint : ∀ (i₁ i₂ : Fin d) (j₁ j₂ : Fin (b - 1)),
    (i₁, j₁) ≠ (i₂, j₂) → Disjoint (st.subbucket i₁ j₁) (st.subbucket i₂ j₂)
  /-- Occupied sub-buckets (`j < used i`) have exact cardinality `b ^ i`. -/
  occupiedCard : ∀ (i : Fin d) (j : Fin (b - 1)),
    j.val < st.used i → (st.subbucket i j).card = b ^ i.val
  /-- Unoccupied sub-buckets (`used i ≤ j`) are empty (left-packing). -/
  emptyAbove : ∀ (i : Fin d) (j : Fin (b - 1)),
    st.used i ≤ j.val → st.subbucket i j = ∅
  /-- Every vertex in `subbucket i j` receives a color in slot `(i, j)`'s palette. -/
  palette : ∀ (i : Fin d) (j : Fin (b - 1)) (v : V),
    v ∈ st.subbucket i j → (st.color v).1 = (i, j)
  /-- The current coloring is proper on the active subgraph. -/
  proper : ∀ u ∈ st.active, ∀ v ∈ st.active, G.Adj u v → st.color u ≠ st.color v

/-- Initial empty state of `A₂`. -/
def twoLevelInit {d b k : ℕ} (hd : 0 < d) (hb : 2 ≤ b) (hk : 0 < k) :
    TwoLevelState V d b k where
  used := fun _ ↦ 0
  subbucket := fun _ _ ↦ ∅
  color := fun _ ↦ ((⟨0, hd⟩, ⟨0, by omega⟩), ⟨0, hk⟩)
  totalRecolorings := 0

/-- The active set of `twoLevelInit` is empty. -/
@[simp]
theorem twoLevelInit_active [DecidableEq V] {d b k : ℕ} (hd : 0 < d) (hb : 2 ≤ b) (hk : 0 < k) :
    (twoLevelInit (V := V) hd hb hk).active = ∅ := by
  ext x
  simp [TwoLevelState.active, TwoLevelState.levelVerts, twoLevelInit]

/-- `twoLevelInit` satisfies `TwoLevelInv`. -/
theorem twoLevelInit_inv [DecidableEq V] {d b k : ℕ} (G : SimpleGraph V)
    (hd : 0 < d) (hb : 2 ≤ b) (hk : 0 < k) :
    TwoLevelInv G (twoLevelInit hd hb hk) where
  usedLe _ := Nat.zero_le _
  disjoint _ _ _ _ _ := Finset.disjoint_empty_left _
  occupiedCard _ _ hj := by simp [twoLevelInit] at hj
  emptyAbove _ _ _ := rfl
  palette _ _ _ hv := by simp [twoLevelInit] at hv
  proper _ hu := by simp [twoLevelInit_active] at hu

/-- Potential function `Φ₂(st) = ∑_i (d - 1 - i) * |levelVerts i|` for `A₂`. -/
def twoLevelPotential [DecidableEq V] {d b k : ℕ} (st : TwoLevelState V d b k) : ℕ :=
  ∑ i : Fin d, (d - 1 - i.val) * (st.levelVerts i).card

/-- The potential of `twoLevelInit` is `0`. -/
@[simp]
theorem twoLevelPotential_init [DecidableEq V] {d b k : ℕ}
    (hd : 0 < d) (hb : 2 ≤ b) (hk : 0 < k) :
    twoLevelPotential (V := V) (twoLevelInit hd hb hk) = 0 := by
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hemp : (twoLevelInit (V := V) hd hb hk).levelVerts i = ∅ := by
    ext x
    simp [TwoLevelState.levelVerts, twoLevelInit]
  simp [hemp]

/-- Distinct levels are disjoint under `TwoLevelInv`. -/
theorem TwoLevelInv.disjoint_levels [DecidableEq V] {d b k : ℕ} {G : SimpleGraph V}
    {st : TwoLevelState V d b k} (hinv : TwoLevelInv G st)
    {i₁ i₂ : Fin d} (hne : i₁ ≠ i₂) :
    Disjoint (st.levelVerts i₁) (st.levelVerts i₂) := by
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  obtain ⟨j₁, _, hxj1⟩ := Finset.mem_biUnion.mp hx1
  obtain ⟨j₂, _, hxj2⟩ := Finset.mem_biUnion.mp hx2
  exact Finset.disjoint_left.mp
    (hinv.disjoint i₁ i₂ j₁ j₂ (fun h ↦ hne (congrArg Prod.fst h))) hxj1 hxj2

/-- Under `TwoLevelInv`, level `i` holds exactly `st.used i * b^i` vertices. -/
theorem TwoLevelInv.card_levelVerts [DecidableEq V] {d b k : ℕ} {G : SimpleGraph V}
    {st : TwoLevelState V d b k} (hinv : TwoLevelInv G st) (i : Fin d) :
    (st.levelVerts i).card = st.used i * b ^ i.val := by
  rw [TwoLevelState.levelVerts,
    Finset.card_biUnion fun j₁ _ j₂ _ hne ↦
      hinv.disjoint i i j₁ j₂ (fun h ↦ hne (congrArg Prod.snd h))]
  have hsum :
      ∑ j : Fin (b - 1), (st.subbucket i j).card =
      ∑ j ∈ Finset.univ.filter (fun j : Fin (b - 1) ↦ j.val < st.used i), b ^ i.val := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun j : Fin (b - 1) ↦ j.val < st.used i)]
    have hzero :
        ∑ j ∈ Finset.univ.filter (fun j : Fin (b - 1) ↦ ¬ j.val < st.used i),
          (st.subbucket i j).card = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hge : st.used i ≤ j.val := not_lt.mp (Finset.mem_filter.mp hj).2
      rw [hinv.emptyAbove i j hge, Finset.card_empty]
    rw [hzero, add_zero]
    exact Finset.sum_congr rfl fun j hj ↦ hinv.occupiedCard i j (Finset.mem_filter.mp hj).2
  rw [hsum, Finset.sum_const, smul_eq_mul]
  congr 1
  have hcard :
      (Finset.univ.filter (fun j : Fin (b - 1) ↦ j.val < st.used i)).card = st.used i := by
    have hle := hinv.usedLe i
    have hbij :
        (Finset.univ.filter (fun j : Fin (b - 1) ↦ j.val < st.used i)).card =
        (Finset.range (st.used i)).card := by
      refine Finset.card_bij (fun j _ ↦ j.val) ?_ ?_ ?_
      · intro j hj
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
      · intro j₁ _ j₂ _ h
        exact Fin.ext h
      · intro r hr
        have hr_lt : r < st.used i := Finset.mem_range.mp hr
        refine ⟨⟨r, lt_of_lt_of_le hr_lt hle⟩, ?_, rfl⟩
        simp [hr_lt]
    rw [hbij, Finset.card_range]
  exact hcard

/-- Active vertex cardinality equals the sum of level cardinalities under `TwoLevelInv`. -/
theorem TwoLevelInv.card_active [DecidableEq V] {d b k : ℕ} {G : SimpleGraph V}
    {st : TwoLevelState V d b k} (hinv : TwoLevelInv G st) :
    st.active.card = ∑ i : Fin d, (st.levelVerts i).card :=
  Finset.card_biUnion fun _ _ _ _ hij ↦ hinv.disjoint_levels hij

/-- Existence of a level with an empty sub-bucket when `st.active.card + 1 < b ^ d`. -/
theorem TwoLevelInv.exists_nonfull [DecidableEq V] {d b k : ℕ} {G : SimpleGraph V}
    {st : TwoLevelState V d b k} (hb : 2 ≤ b) (hinv : TwoLevelInv G st)
    (hcap : st.active.card + 1 < b ^ d) :
    ∃ m : Fin d, st.used m < b - 1 := by
  by_contra hnone
  push Not at hnone
  have hsum : b ^ d - 1 ≤ st.active.card := by
    rw [hinv.card_active, ← sum_fin_all_geom_pred d b (by omega)]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [hinv.card_levelVerts i]
    exact Nat.mul_le_mul_right _ (hnone i)
  have hpow : 1 ≤ b ^ d := Nat.one_le_pow d b (by omega)
  omega

/-- Inserts vertex `v` into `A₂` using a proper `k`-coloring `χ₀` of `G`
(`arXiv:2601.07566`, Section 2.1). All overflowing prefix levels `i < m` are merged with `v`
into a batch of size `b^m`, placed into the first empty sub-bucket `(m, used m)`, and only
that batch is recolored. -/
noncomputable def twoLevelInsert [DecidableEq V] {d b k : ℕ} {G : SimpleGraph V}
    (χ₀ : G.Coloring (Fin k)) (st : TwoLevelState V d b k) (v : V) :
    TwoLevelState V d b k := by
  classical
  let nonfull : Finset (Fin d) := Finset.univ.filter fun i ↦ st.used i < b - 1
  exact if hne : nonfull.Nonempty then
    let m : Fin d := nonfull.min' hne
    have hm_lt : st.used m < b - 1 := (Finset.mem_filter.mp (Finset.min'_mem nonfull hne)).2
    let j₀ : Fin (b - 1) := ⟨st.used m, hm_lt⟩
    let lower : Finset V := (Finset.univ.filter (· < m)).biUnion st.levelVerts
    let batch : Finset V := insert v lower
    { used := fun i ↦ if i < m then 0 else if i = m then st.used m + 1 else st.used i
      subbucket := fun i j ↦
        if i < m then ∅
        else if i = m then (if j = j₀ then batch else st.subbucket m j)
        else st.subbucket i j
      color := fun u ↦ if u ∈ batch then ((m, j₀), χ₀ u) else st.color u
      totalRecolorings := st.totalRecolorings + batch.card }
  else
    { used := fun _ ↦ 0
      subbucket := fun _ _ ↦ ∅
      color := st.color
      totalRecolorings := st.totalRecolorings + (st.active.card + 1) }

/-- Single-insertion correctness and amortized potential inequality for `A₂`:
inserting a fresh vertex `v ∉ st.active` while `st.active.card + 1 < b^d` preserves
`TwoLevelInv`, inserts `v` into `active`, and satisfies
`recolorings + Φ₂(st') ≤ Φ₂(st) + d` (`arXiv:2601.07566`, Section 2). -/
theorem twoLevelInsert_correct [DecidableEq V] {d b k : ℕ} {G : SimpleGraph V}
    (hb : 2 ≤ b) (χ₀ : G.Coloring (Fin k)) {st : TwoLevelState V d b k}
    (hinv : TwoLevelInv G st) {v : V} (hv : v ∉ st.active)
    (hcap : st.active.card + 1 < b ^ d) :
    let st' := twoLevelInsert χ₀ st v
    TwoLevelInv G st' ∧
    st'.active = insert v st.active ∧
    (st'.totalRecolorings - st.totalRecolorings) + twoLevelPotential st' ≤
      twoLevelPotential st + d ∧
    st.totalRecolorings ≤ st'.totalRecolorings := by
  classical
  let nonfull : Finset (Fin d) := Finset.univ.filter fun i ↦ st.used i < b - 1
  have hne : nonfull.Nonempty := by
    obtain ⟨m₀, hm₀⟩ := hinv.exists_nonfull hb hcap
    exact ⟨m₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm₀⟩⟩
  let m : Fin d := nonfull.min' hne
  have hm_lt : st.used m < b - 1 := (Finset.mem_filter.mp (Finset.min'_mem nonfull hne)).2
  let j₀ : Fin (b - 1) := ⟨st.used m, hm_lt⟩
  let lower : Finset V := (Finset.univ.filter (· < m)).biUnion st.levelVerts
  let batch : Finset V := insert v lower
  have hbelow_used : ∀ i : Fin d, i < m → st.used i = b - 1 := by
    intro i hi
    have hnot : i ∉ nonfull := fun him ↦ not_lt_of_ge (Finset.min'_le nonfull i him) hi
    have hge : b - 1 ≤ st.used i := by
      simp only [nonfull, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
      exact hnot
    have hle := hinv.usedLe i
    omega
  have hbelow_card : ∀ i : Fin d, i < m → (st.levelVerts i).card = (b - 1) * b ^ i.val := by
    intro i hi
    rw [hinv.card_levelVerts i, hbelow_used i hi]
  have hv_not_lower : v ∉ lower := fun h ↦ by
    obtain ⟨i, _, hvi⟩ := Finset.mem_biUnion.mp h
    exact hv (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hvi⟩)
  have hlower_card : lower.card = b ^ m.val - 1 := by
    rw [Finset.card_biUnion fun i _ j _ hij ↦ hinv.disjoint_levels hij]
    calc
      ∑ i ∈ Finset.univ.filter (· < m), (st.levelVerts i).card
          = ∑ i ∈ Finset.univ.filter (· < m), (b - 1) * b ^ i.val :=
        Finset.sum_congr rfl fun i hi ↦ hbelow_card i (Finset.mem_filter.mp hi).2
      _ = b ^ m.val - 1 := sum_fin_lt_geom_pred b (by omega) m
  have hbatch_card : batch.card = b ^ m.val := by
    rw [Finset.card_insert_of_notMem hv_not_lower, hlower_card]
    have hpow : 1 ≤ b ^ m.val := Nat.one_le_pow m.val b (by omega)
    omega
  have hst'_eq : twoLevelInsert χ₀ st v =
      { used := fun i ↦ if i < m then 0 else if i = m then st.used m + 1 else st.used i
        subbucket := fun i j ↦
          if i < m then ∅
          else if i = m then (if j = j₀ then batch else st.subbucket m j)
          else st.subbucket i j
        color := fun u ↦ if u ∈ batch then ((m, j₀), χ₀ u) else st.color u
        totalRecolorings := st.totalRecolorings + batch.card } := by
    unfold twoLevelInsert
    simp only [nonfull, hne, ↓reduceDIte, m, j₀, lower, batch]
  let st' : TwoLevelState V d b k :=
    { used := fun i ↦ if i < m then 0 else if i = m then st.used m + 1 else st.used i
      subbucket := fun i j ↦
        if i < m then ∅
        else if i = m then (if j = j₀ then batch else st.subbucket m j)
        else st.subbucket i j
      color := fun u ↦ if u ∈ batch then ((m, j₀), χ₀ u) else st.color u
      totalRecolorings := st.totalRecolorings + batch.card }
  rw [hst'_eq]
  change TwoLevelInv G st' ∧ st'.active = insert v st.active ∧
    (st'.totalRecolorings - st.totalRecolorings) + twoLevelPotential st' ≤
      twoLevelPotential st + d ∧ st.totalRecolorings ≤ st'.totalRecolorings
  have hbatch_disj_ge : ∀ (i : Fin d) (j : Fin (b - 1)),
      ¬ i < m → Disjoint batch (st.subbucket i j) := by
    intro i j hi
    rw [Finset.disjoint_left]
    intro x hxb hxij
    rcases Finset.mem_insert.mp hxb with rfl | hxl
    · exact hv (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
        Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hxij⟩⟩)
    · obtain ⟨r, hr, hxr⟩ := Finset.mem_biUnion.mp hxl
      have hrm : r < m := (Finset.mem_filter.mp hr).2
      have hri : r ≠ i := fun h ↦ hi (h ▸ hrm)
      exact Finset.disjoint_left.mp (hinv.disjoint_levels hri) hxr
        (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hxij⟩)
  have hlevelVerts_st' : ∀ i : Fin d,
      st'.levelVerts i =
        if i < m then ∅ else if i = m then batch ∪ st.levelVerts m else st.levelVerts i := by
    intro i
    ext u
    by_cases hlt : i < m
    · simp [st', TwoLevelState.levelVerts, hlt]
    · by_cases heq : i = m
      · subst heq
        simp only [lt_irrefl, ↓reduceIte, Finset.mem_union, TwoLevelState.levelVerts,
          Finset.mem_biUnion, Finset.mem_univ, true_and, st']
        constructor
        · rintro ⟨j, hj⟩
          by_cases hjj : j = j₀
          · simp only [hjj, ↓reduceIte] at hj
            exact Or.inl hj
          · simp only [hjj, ↓reduceIte] at hj
            exact Or.inr ⟨j, hj⟩
        · rintro (hub | ⟨j, huj⟩)
          · exact ⟨j₀, by simp [hub]⟩
          · by_cases hjj : j = j₀
            · subst hjj
              have hemp := hinv.emptyAbove m j₀ (le_refl _)
              simp [hemp] at huj
            · exact ⟨j, by simp [hjj, huj]⟩
      · simp [st', TwoLevelState.levelVerts, hlt, heq]
  have hactive : st'.active = insert v st.active := by
    ext u
    simp only [TwoLevelState.active, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_insert, hlevelVerts_st']
    constructor
    · rintro ⟨i, hi⟩
      split_ifs at hi with hlt heq
      · simp at hi
      · rcases Finset.mem_union.mp hi with hub | hum
        · rcases Finset.mem_insert.mp hub with rfl | hul
          · exact Or.inl rfl
          · obtain ⟨r, _, hur⟩ := Finset.mem_biUnion.mp hul
            exact Or.inr ⟨r, hur⟩
        · exact Or.inr ⟨m, hum⟩
      · exact Or.inr ⟨i, hi⟩
    · rintro (rfl | ⟨i, hui⟩)
      · exact ⟨m, by simp [batch]⟩
      · by_cases hlt : i < m
        · refine ⟨m, ?_⟩
          simp only [lt_irrefl, ↓reduceIte, Finset.mem_union]
          exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
            ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, hui⟩))
        · by_cases heq : i = m
          · subst heq
            exact ⟨m, by simp [hui]⟩
          · exact ⟨i, by simp [hlt, heq, hui]⟩
  have hinv' : TwoLevelInv G st' := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      dsimp only [st']
      split_ifs with hlt heq
      · exact Nat.zero_le _
      · subst heq
        omega
      · exact hinv.usedLe i
    · intro i₁ i₂ j₁ j₂ hne'
      dsimp only [st']
      by_cases h1 : i₁ < m
      · simp [h1]
      · by_cases h2 : i₂ < m
        · simp [h2]
        · simp only [h1, h2, ↓reduceIte]
          by_cases e1 : i₁ = m <;> by_cases e2 : i₂ = m
          · subst e1; subst e2
            simp only [↓reduceIte]
            by_cases hj1 : j₁ = j₀ <;> by_cases hj2 : j₂ = j₀
            · exact absurd (by simp [hj1, hj2]) hne'
            · simp only [hj1, hj2, ↓reduceIte]
              exact hbatch_disj_ge m j₂ h1
            · simp only [hj1, hj2, ↓reduceIte]
              exact (hbatch_disj_ge m j₁ h1).symm
            · simp only [hj1, hj2, ↓reduceIte]
              exact hinv.disjoint m m j₁ j₂ hne'
          · subst e1
            simp only [e2, ↓reduceIte]
            by_cases hj1 : j₁ = j₀
            · simp only [hj1, ↓reduceIte]
              exact hbatch_disj_ge i₂ j₂ h2
            · simp only [hj1, ↓reduceIte]
              exact hinv.disjoint m i₂ j₁ j₂ hne'
          · subst e2
            simp only [e1, ↓reduceIte]
            by_cases hj2 : j₂ = j₀
            · simp only [hj2, ↓reduceIte]
              exact (hbatch_disj_ge i₁ j₁ h1).symm
            · simp only [hj2, ↓reduceIte]
              exact hinv.disjoint i₁ m j₁ j₂ hne'
          · simp only [e1, e2, ↓reduceIte]
            exact hinv.disjoint i₁ i₂ j₁ j₂ hne'
    · intro i j hj
      dsimp only [st'] at hj ⊢
      split_ifs at hj with hlt heq
      · omega
      · subst heq
        simp only [lt_irrefl, ↓reduceIte]
        by_cases hjj : j = j₀
        · simp only [hjj, ↓reduceIte]
          exact hbatch_card
        · simp only [hjj, ↓reduceIte]
          have hlt' : j.val < st.used m := by
            have hne_val : j.val ≠ st.used m := fun h ↦ hjj (Fin.ext h)
            omega
          exact hinv.occupiedCard m j hlt'
      · simp only [hlt, heq, ↓reduceIte]
        exact hinv.occupiedCard i j hj
    · intro i j hj
      dsimp only [st'] at hj ⊢
      split_ifs at hj with hlt heq
      · simp [hlt]
      · subst heq
        simp only [lt_irrefl, ↓reduceIte]
        have hjj : j ≠ j₀ := fun h ↦ by
          have : j.val = st.used m := congrArg Fin.val h
          omega
        simp only [hjj, ↓reduceIte]
        exact hinv.emptyAbove m j (by omega)
      · simp only [hlt, heq, ↓reduceIte]
        exact hinv.emptyAbove i j hj
    · intro i j u hu
      dsimp only [st'] at hu ⊢
      by_cases hlt : i < m
      · simp [hlt] at hu
      · by_cases heq : i = m
        · subst heq
          simp only [lt_irrefl, ↓reduceIte] at hu
          by_cases hjj : j = j₀
          · subst hjj
            simp only [↓reduceIte] at hu
            simp [hu]
          · simp only [hjj, ↓reduceIte] at hu
            have hu_not : u ∉ batch :=
              Finset.disjoint_right.mp (hbatch_disj_ge m j hlt) hu
            simp only [hu_not, ↓reduceIte]
            exact hinv.palette m j u hu
        · simp only [hlt, heq, ↓reduceIte] at hu
          have hu_not : u ∉ batch :=
            Finset.disjoint_right.mp (hbatch_disj_ge i j hlt) hu
          simp only [hu_not, ↓reduceIte]
          exact hinv.palette i j u hu
    · intro u hu w hw hadj
      dsimp only [st']
      by_cases hub : u ∈ batch <;> by_cases hwb : w ∈ batch
      · simp only [hub, hwb, ↓reduceIte]
        intro heq
        exact χ₀.valid hadj (congrArg Prod.snd heq)
      · simp only [hub, hwb, ↓reduceIte]
        intro heq
        have hwa : w ∈ st.active := by
          have hw' : w ∈ insert v st.active := hactive ▸ hw
          rcases Finset.mem_insert.mp hw' with rfl | h
          · exact absurd (Finset.mem_insert_self w _) hwb
          · exact h
        obtain ⟨i, _, hwi⟩ := Finset.mem_biUnion.mp hwa
        obtain ⟨j, _, hwij⟩ := Finset.mem_biUnion.mp hwi
        have hpal := hinv.palette i j w hwij
        have hij : (i, j) = (m, j₀) := hpal.symm.trans (congrArg Prod.fst heq).symm
        have hi : i = m := congrArg Prod.fst hij
        have hj : j = j₀ := congrArg Prod.snd hij
        subst hi; subst hj
        have hemp := hinv.emptyAbove m j₀ (le_refl _)
        simp [hemp] at hwij
      · simp only [hub, hwb, ↓reduceIte]
        intro heq
        have hua : u ∈ st.active := by
          have hu' : u ∈ insert v st.active := hactive ▸ hu
          rcases Finset.mem_insert.mp hu' with rfl | h
          · exact absurd (Finset.mem_insert_self u _) hub
          · exact h
        obtain ⟨i, _, hui⟩ := Finset.mem_biUnion.mp hua
        obtain ⟨j, _, huij⟩ := Finset.mem_biUnion.mp hui
        have hpal := hinv.palette i j u huij
        have hij : (i, j) = (m, j₀) := hpal.symm.trans (congrArg Prod.fst heq)
        have hi : i = m := congrArg Prod.fst hij
        have hj : j = j₀ := congrArg Prod.snd hij
        subst hi; subst hj
        have hemp := hinv.emptyAbove m j₀ (le_refl _)
        simp [hemp] at huij
      · simp only [hub, hwb, ↓reduceIte]
        have hua : u ∈ st.active := by
          have hu' : u ∈ insert v st.active := hactive ▸ hu
          rcases Finset.mem_insert.mp hu' with rfl | h
          · exact absurd (Finset.mem_insert_self u _) hub
          · exact h
        have hwa : w ∈ st.active := by
          have hw' : w ∈ insert v st.active := hactive ▸ hw
          rcases Finset.mem_insert.mp hw' with rfl | h
          · exact absurd (Finset.mem_insert_self w _) hwb
          · exact h
        exact hinv.proper u hua w hwa hadj
  refine ⟨hinv', hactive, ?_, Nat.le_add_right _ _⟩
  dsimp only [st']
  rw [Nat.add_sub_cancel_left]
  -- Potential drop calculation: `batch.card + Φ₂(st') ≤ Φ₂(st) + d`.
  have hm_card : (st'.levelVerts m).card = b ^ m.val + (st.levelVerts m).card := by
    rw [hinv'.card_levelVerts m, hinv.card_levelVerts m]
    dsimp only [st']
    simp only [lt_irrefl, ↓reduceIte]
    ring
  have hpot_drop :
      twoLevelPotential st' + (b ^ m.val - 1) ≤ twoLevelPotential st + (d - 1 - m.val) := by
    let S_lt := Finset.univ.filter (· < m)
    let S_gt := Finset.univ.filter (m < ·)
    have hsplit : ∀ f : Fin d → ℕ,
        ∑ i : Fin d, f i = (∑ i ∈ S_lt, f i) + f m + ∑ i ∈ S_gt, f i := by
      intro f
      have hunion : (Finset.univ : Finset (Fin d)) = S_lt ∪ insert m S_gt := by
        ext i
        simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and,
          Finset.mem_insert, S_lt, S_gt]
        rcases lt_trichotomy i m with h | h | h
        · exact ⟨fun _ ↦ Or.inl h, fun _ ↦ trivial⟩
        · exact ⟨fun _ ↦ Or.inr (Or.inl h), fun _ ↦ trivial⟩
        · exact ⟨fun _ ↦ Or.inr (Or.inr h), fun _ ↦ trivial⟩
      have hdisj1 : Disjoint S_lt (insert m S_gt) := by
        rw [Finset.disjoint_left]
        intro i hi h2
        have hlt : i < m := (Finset.mem_filter.mp hi).2
        rcases Finset.mem_insert.mp h2 with rfl | hgt
        · exact lt_irrefl _ hlt
        · exact lt_asymm hlt (Finset.mem_filter.mp hgt).2
      have hm_not : m ∉ S_gt := by simp [S_gt]
      rw [hunion, Finset.sum_union hdisj1, Finset.sum_insert hm_not]
      omega
    simp only [twoLevelPotential]
    rw [hsplit, hsplit]
    have hlt_zero : ∑ i ∈ S_lt, (d - 1 - i.val) * (st'.levelVerts i).card = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have him : i < m := (Finset.mem_filter.mp hi).2
      rw [hlevelVerts_st' i]
      simp [him]
    have hgt_eq :
        ∑ i ∈ S_gt, (d - 1 - i.val) * (st'.levelVerts i).card =
        ∑ i ∈ S_gt, (d - 1 - i.val) * (st.levelVerts i).card := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hmi : m < i := (Finset.mem_filter.mp hi).2
      rw [hlevelVerts_st' i]
      simp [not_lt_of_gt hmi, ne_of_gt hmi]
    rw [hlt_zero, zero_add, hgt_eq, hm_card]
    have hlt_lb :
        (d - 1 - m.val + 1) * (b ^ m.val - 1) ≤
        ∑ i ∈ S_lt, (d - 1 - i.val) * (st.levelVerts i).card := by
      calc
        (d - 1 - m.val + 1) * (b ^ m.val - 1)
            = (d - 1 - m.val + 1) * ∑ i ∈ S_lt, (b - 1) * b ^ i.val := by
              rw [sum_fin_lt_geom_pred b (by omega) m]
        _ = ∑ i ∈ S_lt, (d - 1 - m.val + 1) * ((b - 1) * b ^ i.val) := by
              rw [Finset.mul_sum]
        _ ≤ ∑ i ∈ S_lt, (d - 1 - i.val) * (st.levelVerts i).card := by
              refine Finset.sum_le_sum fun i hi ↦ ?_
              have him : i < m := (Finset.mem_filter.mp hi).2
              rw [hbelow_card i him]
              refine Nat.mul_le_mul_right _ ?_
              have hmlt : m.val < d := m.isLt
              omega
    have hpow : 1 ≤ b ^ m.val := Nat.one_le_pow m.val b (by omega)
    have hmul_expand :
        (d - 1 - m.val) * (b ^ m.val + (st.levelVerts m).card) =
        (d - 1 - m.val) * (b ^ m.val - 1) + (d - 1 - m.val) +
          (d - 1 - m.val) * (st.levelVerts m).card := by
      have hsplit1 : b ^ m.val = (b ^ m.val - 1) + 1 := by omega
      conv_lhs => rw [hsplit1]
      ring
    have hmul_lb :
        (d - 1 - m.val) * (b ^ m.val - 1) + (b ^ m.val - 1) =
        (d - 1 - m.val + 1) * (b ^ m.val - 1) := by ring
    omega
  have hpow : 1 ≤ b ^ m.val := Nat.one_le_pow m.val b (by omega)
  have hdm : d - 1 - m.val + 1 ≤ d := by
    have hmlt : m.val < d := m.isLt
    omega
  change batch.card + twoLevelPotential st' ≤ twoLevelPotential st + d
  rw [hbatch_card]
  omega

/-- Runs `A₂` over a list of vertex insertions starting from `twoLevelInit`. -/
noncomputable def twoLevelInsertList [DecidableEq V] {d b k : ℕ} {G : SimpleGraph V}
    (hd : 0 < d) (hb : 2 ≤ b) (hk : 0 < k) (χ₀ : G.Coloring (Fin k)) (vs : List V) :
    TwoLevelState V d b k :=
  vs.foldl (twoLevelInsert χ₀) (twoLevelInit hd hb hk)

/-- Performance and approximation-tightness theorem for `A₂` (Table 1, row `A₂`,
`arXiv:2601.07566`, Section 2): over any sequence of `T < b^d` distinct vertex insertions
into a `k`-colorable graph, `A₂` maintains a proper coloring using `d * (b - 1) * k` colors
(`O(d * N^{1/d})`-approximation) and performs at most `d * T` total recolorings
(`O(d)` amortized per insertion). -/
theorem twoLevelInsertList_correct [DecidableEq V] {d b k : ℕ} {G : SimpleGraph V}
    (hd : 0 < d) (hb : 2 ≤ b) (hk : 0 < k) (χ₀ : G.Coloring (Fin k))
    (vs : List V) (hnodup : vs.Nodup) (hlen : vs.length < b ^ d) :
    let st := twoLevelInsertList hd hb hk χ₀ vs
    TwoLevelInv G st ∧
    st.active = vs.toFinset ∧
    st.totalRecolorings ≤ d * vs.length := by
  suffices ∀ (xs : List V) (st₀ : TwoLevelState V d b k),
      TwoLevelInv G st₀ → xs.Nodup → (∀ x ∈ xs, x ∉ st₀.active) →
      st₀.active.card + xs.length < b ^ d →
      let st := xs.foldl (twoLevelInsert χ₀) st₀
      TwoLevelInv G st ∧
      st.active = st₀.active ∪ xs.toFinset ∧
      st.totalRecolorings + twoLevelPotential st ≤
        st₀.totalRecolorings + twoLevelPotential st₀ + d * xs.length by
    have h := this vs (twoLevelInit hd hb hk) (twoLevelInit_inv G hd hb hk) hnodup
      (by simp) (by simpa using hlen)
    refine ⟨h.1, ?_, ?_⟩
    · simpa [twoLevelInsertList] using h.2.1
    · have hpot := h.2.2
      rw [twoLevelPotential_init] at hpot
      change (twoLevelInsertList hd hb hk χ₀ vs).totalRecolorings +
          twoLevelPotential (twoLevelInsertList hd hb hk χ₀ vs) ≤
        0 + 0 + d * vs.length at hpot
      omega
  intro xs
  induction xs with
  | nil =>
    intro st₀ hinv _ _ _
    exact ⟨hinv, by simp, by simp⟩
  | cons x tl ih =>
    intro st₀ hinv hnd hdisj hlen₀
    rw [List.nodup_cons] at hnd
    have hx_not : x ∉ st₀.active := hdisj x (by simp)
    have hcap1 : st₀.active.card + 1 < b ^ d := by
      simp only [List.length_cons] at hlen₀
      omega
    have hstep := twoLevelInsert_correct hb χ₀ hinv hx_not hcap1
    let st₁ := twoLevelInsert χ₀ st₀ x
    have hdisj₁ : ∀ y ∈ tl, y ∉ st₁.active := by
      intro y hy
      rw [hstep.2.1, Finset.mem_insert, not_or]
      exact ⟨fun heq ↦ hnd.1 (heq ▸ hy), hdisj y (by simp [hy])⟩
    have hlen₁ : st₁.active.card + tl.length < b ^ d := by
      rw [hstep.2.1, Finset.card_insert_of_notMem hx_not]
      simp only [List.length_cons] at hlen₀
      omega
    have hrec := ih st₁ hstep.1 hnd.2 hdisj₁ hlen₁
    refine ⟨hrec.1, ?_, ?_⟩
    · rw [List.foldl_cons, hrec.2.1, hstep.2.1]
      ext u
      simp only [List.toFinset_cons, Finset.mem_union, Finset.mem_insert]
      tauto
    · simp only [List.foldl_cons, List.length_cons]
      have h1 : (st₁.totalRecolorings - st₀.totalRecolorings) + twoLevelPotential st₁ ≤
          twoLevelPotential st₀ + d := hstep.2.2.1
      have h2 : st₀.totalRecolorings ≤ st₁.totalRecolorings := hstep.2.2.2
      have h3 := hrec.2.2
      have hmul : d * (tl.length + 1) = d + d * tl.length := by ring
      change (tl.foldl (twoLevelInsert χ₀) st₁).totalRecolorings +
          twoLevelPotential (tl.foldl (twoLevelInsert χ₀) st₁) ≤
        st₀.totalRecolorings + twoLevelPotential st₀ + d * (tl.length + 1)
      omega

end AlgorithmA2

section Witness

/-- Concrete non-vacuity witness instantiating both `A₁` and `A₂` on the `5`-cycle `C₅`
with `k = 3`, `d = 2`, `b = 3` (`T = 5 < 3^2 = 9`), witnessing proper dynamic colorings and
the exact Table 1 recoloring bounds (`≤ 20` for `A₁`, `≤ 10` for `A₂`). -/
theorem witness_warmup_algorithms :
    let χ₀ : (SimpleGraph.cycleGraph 5).Coloring (Fin 3) :=
      SimpleGraph.cycleGraph.tricoloring 5
    let vs : List (Fin 5) := [0, 1, 2, 3, 4]
    let st₁ := oneLevelInsertList (d := 2) (k := 3) (G := SimpleGraph.cycleGraph 5) 3
      (by omega) (by omega) χ₀ vs
    let st₂ := twoLevelInsertList (d := 2) (b := 3) (k := 3) (G := SimpleGraph.cycleGraph 5)
      (by omega) (by omega) (by omega) χ₀ vs
    OneLevelInv (SimpleGraph.cycleGraph 5) 3 st₁ ∧
    st₁.totalRecolorings ≤ 20 ∧
    TwoLevelInv (SimpleGraph.cycleGraph 5) st₂ ∧
    st₂.totalRecolorings ≤ 10 := by
  have hnd : ([0, 1, 2, 3, 4] : List (Fin 5)).Nodup := by decide
  have h1 := oneLevelInsertList_correct (d := 2) (k := 3) (b := 3)
    (G := SimpleGraph.cycleGraph 5) (by omega) (by omega) (by omega)
    (SimpleGraph.cycleGraph.tricoloring 5) [0, 1, 2, 3, 4] hnd (by decide)
  have h2 := twoLevelInsertList_correct (d := 2) (b := 3) (k := 3)
    (G := SimpleGraph.cycleGraph 5) (by omega) (by omega) (by omega)
    (SimpleGraph.cycleGraph.tricoloring 5) [0, 1, 2, 3, 4] hnd (by decide)
  exact ⟨h1.1, h1.2.2, h2.1, h2.2.2⟩

end Witness

end Papers.arxiv_2601_07566

end
