/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xu Du, Boyu Han, Ivano Notarnicola, Karl H.
   Johansson, Apostolos I. Rikos, "Affine-coupled Distributed Optimization via Distributed
   Proximal Jacobian ADMM with Quantized Communication", arXiv:2604.14861 (v1),
   https://arxiv.org/abs/2604.14861. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Combinatorics.Digraph.ArrowWalk

/-!
# Asymmetric Mid-Rise Quantizer and DFQAC Quantized Consensus

This module formalizes the asymmetric mid-rise quantizer and the Distributed Finite-time
Quantized Average Consensus (DFQAC) protocol over strongly connected digraphs, together with
the invariant conservation laws, finite-time max/min consensus, and output error bounds.

## Main declarations

* `Papers.arxiv_2604_14861.asymmetricQuantizer`: componentwise asymmetric mid-rise quantizer
  `fun r ↦ ⌊v r / Δ⌋`.
* `Papers.arxiv_2604_14861.inNeighbors`, `Papers.arxiv_2604_14861.outNeighbors`,
  `Papers.arxiv_2604_14861.dfqacProb`: digraph in-neighborhoods, out-neighborhoods, and uniform
  DFQAC routing probabilities.
* `Papers.arxiv_2604_14861.DFQACState`, `Papers.arxiv_2604_14861.dfqacInit`,
  `Papers.arxiv_2604_14861.whileLoopSplit`: local node state, initialization, and exact integer
  piece-splitting loop.
* `Papers.arxiv_2604_14861.IsDFQACStep`, `Papers.arxiv_2604_14861.IsDFQACTerminated`,
  `Papers.arxiv_2604_14861.IsDFQACRun`: single-step transitions, termination predicate, and
  infinite execution traces.
* `Papers.arxiv_2604_14861.dfqacOutput`: quantized consensus output scaled by `Δ`.
* `Papers.arxiv_2604_14861.dfqac_output_error_bound`: consensus, quantized average decomposition
  with `L^∞` residual bound `Δ`, and Euclidean error bound `2 * √m * Δ` upon termination.

## Source correspondence

Formalizes `arXiv:2604.14861v1`:
* Section 2 (Eq. (1)): asymmetric mid-rise quantizer and digraph neighborhoods.
* Section 4.1 (Algorithm 2, Eqs. (12)–(13)): DFQAC initialization, `while`-loop
  integer splitting, max/min-consensus over `D` steps, and termination.
* Section 4.2 (Lemma 1, Eq. (14)): quantized average consensus error bound (repaired).
-/

@[expose] public section

open TauCeti

namespace Papers.arxiv_2604_14861

/-! ### Asymmetric mid-rise quantizer -/

/-- Componentwise asymmetric mid-rise quantizer `q^a_Δ(v)_r = ⌊v_r / Δ⌋`. -/
noncomputable def asymmetricQuantizer {m : ℕ} (Δ : ℝ)
    (v : EuclideanSpace ℝ (Fin m)) : Fin m → ℤ :=
  fun r ↦ ⌊v r / Δ⌋

theorem asymmetricQuantizer_def {m : ℕ} (Δ : ℝ) (v : EuclideanSpace ℝ (Fin m)) :
    asymmetricQuantizer Δ v = fun r ↦ ⌊v r / Δ⌋ :=
  rfl

@[simp, grind =]
theorem asymmetricQuantizer_apply {m : ℕ} (Δ : ℝ) (v : EuclideanSpace ℝ (Fin m))
    (r : Fin m) :
    asymmetricQuantizer Δ v r = ⌊v r / Δ⌋ :=
  rfl

/-- Quantized reconstruction is at most the original coordinate when `0 < Δ`. -/
theorem asymmetricQuantizer_mul_le {m : ℕ} {Δ : ℝ} (hΔ : 0 < Δ)
    (v : EuclideanSpace ℝ (Fin m)) (r : Fin m) :
    Δ * (asymmetricQuantizer Δ v r : ℝ) ≤ v r := by
  have h : (⌊v r / Δ⌋ : ℝ) ≤ v r / Δ := Int.floor_le (v r / Δ)
  calc
    Δ * (asymmetricQuantizer Δ v r : ℝ) = Δ * (⌊v r / Δ⌋ : ℝ) := rfl
    _ ≤ Δ * (v r / Δ) := mul_le_mul_of_nonneg_left h hΔ.le
    _ = v r := mul_div_cancel₀ (v r) hΔ.ne'

/-- The original coordinate is strictly below the quantized value plus `Δ` when `0 < Δ`. -/
theorem lt_asymmetricQuantizer_mul_add {m : ℕ} {Δ : ℝ} (hΔ : 0 < Δ)
    (v : EuclideanSpace ℝ (Fin m)) (r : Fin m) :
    v r < Δ * (asymmetricQuantizer Δ v r : ℝ) + Δ := by
  have h : v r / Δ < (⌊v r / Δ⌋ : ℝ) + 1 := Int.lt_floor_add_one (v r / Δ)
  calc
    v r = Δ * (v r / Δ) := (mul_div_cancel₀ (v r) hΔ.ne').symm
    _ < Δ * ((⌊v r / Δ⌋ : ℝ) + 1) := mul_lt_mul_of_pos_left h hΔ
    _ = Δ * (asymmetricQuantizer Δ v r : ℝ) + Δ := by
      simp only [asymmetricQuantizer_apply]
      ring

/-- Coordinatewise quantization error is bounded by `Δ` when `0 < Δ`. -/
theorem abs_asymmetricQuantizer_mul_sub_le {m : ℕ} {Δ : ℝ} (hΔ : 0 < Δ)
    (v : EuclideanSpace ℝ (Fin m)) (r : Fin m) :
    |Δ * (asymmetricQuantizer Δ v r : ℝ) - v r| ≤ Δ := by
  have h1 := asymmetricQuantizer_mul_le hΔ v r
  have h2 := lt_asymmetricQuantizer_mul_add hΔ v r
  rw [abs_le]
  constructor <;> linarith

private lemma norm_toLp_le_of_coord_abs_le {m : ℕ} {Δ : ℝ} (hΔ : 0 ≤ Δ)
    {w : EuclideanSpace ℝ (Fin m)} (hw : ∀ r, |w r| ≤ Δ) :
    ‖w‖ ≤ Real.sqrt m * Δ := by
  have hsq : ‖w‖ ^ 2 ≤ (Real.sqrt m * Δ) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc
      ∑ r : Fin m, ‖w r‖ ^ 2 ≤ ∑ _r : Fin m, Δ ^ 2 := by
        refine Finset.sum_le_sum fun r _ ↦ ?_
        rw [Real.norm_eq_abs, sq_abs]
        have hwr := abs_le.1 (hw r)
        exact sq_le_sq' (by linarith) hwr.2
      _ = (m : ℝ) * Δ ^ 2 := by simp
      _ = (Real.sqrt m * Δ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
  exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg m) hΔ)

/-- Euclidean quantization error is at most `√m * Δ` when `0 < Δ`. -/
theorem norm_asymmetricQuantizer_vec_sub_le {m : ℕ} {Δ : ℝ} (hΔ : 0 < Δ)
    (v : EuclideanSpace ℝ (Fin m)) :
    ‖WithLp.toLp 2 (fun r ↦ Δ * (asymmetricQuantizer Δ v r : ℝ)) - v‖ ≤
      Real.sqrt m * Δ :=
  norm_toLp_le_of_coord_abs_le hΔ.le fun r ↦ abs_asymmetricQuantizer_mul_sub_le hΔ v r

/-! ### Digraph neighborhoods and DFQAC probabilities -/

/-- The finite set of in-neighbors `j` of node `i` with a directed edge `G.Adj j i`. -/
noncomputable def inNeighbors {V : Type*} [Fintype V] (G : Digraph V) (i : V) : Finset V := by
  classical exact Finset.univ.filter (fun j ↦ G.Adj j i)

theorem inNeighbors_def {V : Type*} [Fintype V] (G : Digraph V) (i : V) :
    inNeighbors G i = by classical exact Finset.univ.filter (fun j ↦ G.Adj j i) :=
  rfl

@[simp, grind =]
theorem mem_inNeighbors {V : Type*} [Fintype V] {G : Digraph V} {i j : V} :
    j ∈ inNeighbors G i ↔ G.Adj j i := by
  classical simp [inNeighbors]

/-- The finite set of out-neighbors `l` of node `i` with a directed edge `G.Adj i l`. -/
noncomputable def outNeighbors {V : Type*} [Fintype V] (G : Digraph V) (i : V) :
    Finset V := by
  classical exact Finset.univ.filter (fun l ↦ G.Adj i l)

theorem outNeighbors_def {V : Type*} [Fintype V] (G : Digraph V) (i : V) :
    outNeighbors G i = by classical exact Finset.univ.filter (fun l ↦ G.Adj i l) :=
  rfl

@[simp, grind =]
theorem mem_outNeighbors {V : Type*} [Fintype V] {G : Digraph V} {i l : V} :
    l ∈ outNeighbors G i ↔ G.Adj i l := by
  classical simp [outNeighbors]

/-- Uniform routing probability assigned by node `i` to node `l` in DFQAC. -/
noncomputable def dfqacProb {V : Type*} [Fintype V] (G : Digraph V) (i l : V) : ℝ := by
  classical
  exact if l ∈ outNeighbors G i ∪ {i} then
    1 / ((outNeighbors G i ∪ {i}).card : ℝ) else 0

theorem dfqacProb_def {V : Type*} [Fintype V] (G : Digraph V) (i l : V) :
    dfqacProb G i l = by
      classical
      exact if l ∈ outNeighbors G i ∪ {i} then
        1 / ((outNeighbors G i ∪ {i}).card : ℝ) else 0 :=
  rfl

@[simp]
theorem dfqacProb_pos_iff {V : Type*} [Fintype V] {G : Digraph V} {i l : V} :
    0 < dfqacProb G i l ↔ G.Adj i l ∨ l = i := by
  classical
  simp only [dfqacProb]
  split_ifs with h
  · have hpos : 0 < ((outNeighbors G i ∪ {i}).card : ℝ) := by
      exact_mod_cast Finset.card_pos.2
        ⟨i, Finset.mem_union_right _ (Finset.mem_singleton_self i)⟩
    rw [Finset.mem_union, mem_outNeighbors, Finset.mem_singleton] at h
    simpa [hpos] using h
  · rw [Finset.mem_union, mem_outNeighbors, Finset.mem_singleton] at h
    simpa using h

/-! ### DFQAC state, piece-splitting loop, and execution semantics -/

/-- Local network state of the DFQAC protocol across all nodes `V` in dimension `m`. -/
@[ext]
structure DFQACState (V : Type*) (m : ℕ) where
  /-- Accumulated integer mass vector at each node. -/
  chi : V → Fin m → ℤ
  /-- Positive integer weight (number of pieces) at each node. -/
  xi : V → ℕ
  /-- Running upper estimate `M_i` at each node. -/
  maxEst : V → Fin m → ℤ
  /-- Running lower estimate `m_i` at each node. -/
  minEst : V → Fin m → ℤ
  /-- Elapsed discrete time step `t`. -/
  step : ℕ

/-- Initial DFQAC state from node inputs `phi` and quantization level `Δ`. -/
noncomputable def dfqacInit {V : Type*} {m : ℕ}
    (phi : V → EuclideanSpace ℝ (Fin m)) (Δ : ℝ) : DFQACState V m where
  chi := fun i r ↦ 2 * asymmetricQuantizer Δ (phi i) r
  xi := fun _ ↦ 2
  maxEst := fun i r ↦ asymmetricQuantizer Δ (phi i) r
  minEst := fun i r ↦ asymmetricQuantizer Δ (phi i) r
  step := 0

theorem dfqacInit_def {V : Type*} {m : ℕ} (phi : V → EuclideanSpace ℝ (Fin m)) (Δ : ℝ) :
    dfqacInit phi Δ = {
      chi := fun i r ↦ 2 * asymmetricQuantizer Δ (phi i) r
      xi := fun _ ↦ 2
      maxEst := fun i r ↦ asymmetricQuantizer Δ (phi i) r
      minEst := fun i r ↦ asymmetricQuantizer Δ (phi i) r
      step := 0 } :=
  rfl

@[simp]
theorem dfqacInit_chi {V : Type*} {m : ℕ} (phi : V → EuclideanSpace ℝ (Fin m)) (Δ : ℝ)
    (i : V) (r : Fin m) :
    (dfqacInit phi Δ).chi i r = 2 * asymmetricQuantizer Δ (phi i) r :=
  rfl

@[simp]
theorem dfqacInit_xi {V : Type*} {m : ℕ} (phi : V → EuclideanSpace ℝ (Fin m)) (Δ : ℝ)
    (i : V) :
    (dfqacInit phi Δ).xi i = 2 :=
  rfl

@[simp]
theorem dfqacInit_maxEst {V : Type*} {m : ℕ} (phi : V → EuclideanSpace ℝ (Fin m)) (Δ : ℝ)
    (i : V) (r : Fin m) :
    (dfqacInit phi Δ).maxEst i r = asymmetricQuantizer Δ (phi i) r :=
  rfl

@[simp]
theorem dfqacInit_minEst {V : Type*} {m : ℕ} (phi : V → EuclideanSpace ℝ (Fin m)) (Δ : ℝ)
    (i : V) (r : Fin m) :
    (dfqacInit phi Δ).minEst i r = asymmetricQuantizer Δ (phi i) r :=
  rfl

@[simp]
theorem dfqacInit_step {V : Type*} {m : ℕ} (phi : V → EuclideanSpace ℝ (Fin m)) (Δ : ℝ) :
    (dfqacInit phi Δ).step = 0 :=
  rfl

/-- Recursively splits `(χ, ξ)` into a retained vector and `ξ - 1` transmitted vectors by
repeatedly extracting `c r = ⌊(χ r : ℚ) / (ξ : ℚ)⌋`. -/
def whileLoopSplit {m : ℕ} (χ : Fin m → ℤ) : ℕ → (Fin m → ℤ) × List (Fin m → ℤ)
  | 0 => (χ, [])
  | 1 => (χ, [])
  | ξ + 2 =>
    let c : Fin m → ℤ := fun r ↦ ⌊(χ r : ℚ) / ((ξ + 2 : ℕ) : ℚ)⌋
    let rest := whileLoopSplit (fun r ↦ χ r - c r) (ξ + 1)
    (rest.1, c :: rest.2)

@[simp]
theorem whileLoopSplit_zero {m : ℕ} (χ : Fin m → ℤ) :
    whileLoopSplit χ 0 = (χ, []) := rfl

@[simp]
theorem whileLoopSplit_one {m : ℕ} (χ : Fin m → ℤ) :
    whileLoopSplit χ 1 = (χ, []) := rfl

theorem whileLoopSplit_succ_succ {m : ℕ} (χ : Fin m → ℤ) (ξ : ℕ) :
    whileLoopSplit χ (ξ + 2) =
      let c : Fin m → ℤ := fun r ↦ ⌊(χ r : ℚ) / ((ξ + 2 : ℕ) : ℚ)⌋
      let rest := whileLoopSplit (fun r ↦ χ r - c r) (ξ + 1)
      (rest.1, c :: rest.2) := rfl

theorem whileLoopSplit_two {m : ℕ} (χ : Fin m → ℤ) :
    whileLoopSplit χ 2 =
      (fun r ↦ χ r - ⌊(χ r : ℚ) / 2⌋, [fun r ↦ ⌊(χ r : ℚ) / 2⌋]) := by
  simp [whileLoopSplit_succ_succ]

/-- The number of transmitted pieces produced by `whileLoopSplit` is `ξ - 1`. -/
@[simp]
theorem whileLoopSplit_length {m : ℕ} (χ : Fin m → ℤ) (ξ : ℕ) :
    (whileLoopSplit χ ξ).2.length = ξ - 1 := by
  induction ξ generalizing χ with
  | zero => simp [whileLoopSplit]
  | succ n ih =>
    cases n with
    | zero => simp [whileLoopSplit]
    | succ k => simp [whileLoopSplit, ih]

/-- `whileLoopSplit` preserves the coordinatewise sum of retained and transmitted pieces. -/
theorem whileLoopSplit_sum {m : ℕ} (χ : Fin m → ℤ) (ξ : ℕ) (r : Fin m) :
    (whileLoopSplit χ ξ).1 r + ((whileLoopSplit χ ξ).2.map (fun v ↦ v r)).sum = χ r := by
  induction ξ generalizing χ with
  | zero => simp [whileLoopSplit]
  | succ n ih =>
    cases n with
    | zero => simp [whileLoopSplit]
    | succ k =>
      simp only [whileLoopSplit, List.map_cons, List.sum_cons]
      have h := ih (fun r ↦ χ r - ⌊(χ r : ℚ) / ((k + 2 : ℕ) : ℚ)⌋)
      linarith

private lemma floor_div_le_next {a : ℤ} {n : ℕ} :
    ⌊(a : ℚ) / ((n + 2 : ℕ) : ℚ)⌋ ≤
      ⌊((a - ⌊(a : ℚ) / ((n + 2 : ℕ) : ℚ)⌋ : ℤ) : ℚ) /
        ((n + 1 : ℕ) : ℚ)⌋ := by
  set ξ : ℚ := ((n + 2 : ℕ) : ℚ)
  set ξ' : ℚ := ((n + 1 : ℕ) : ℚ)
  set q : ℤ := ⌊(a : ℚ) / ξ⌋
  have hξ : (0 : ℚ) < ξ := by positivity
  have hξ' : (0 : ℚ) < ξ' := by positivity
  have hmul : (q : ℚ) * ξ ≤ (a : ℚ) := (le_div_iff₀ hξ).1 (Int.floor_le _)
  have hξeq : ξ = ξ' + 1 := by simp only [ξ, ξ']; push_cast; ring
  rw [hξeq, mul_add_one] at hmul
  refine Int.le_floor.2 ?_
  rw [le_div_iff₀ hξ']
  push_cast
  linarith

private lemma next_ceil_div_le {a : ℤ} {n : ℕ} :
    ⌈((a - ⌊(a : ℚ) / ((n + 2 : ℕ) : ℚ)⌋ : ℤ) : ℚ) / ((n + 1 : ℕ) : ℚ)⌉ ≤
      ⌈(a : ℚ) / ((n + 2 : ℕ) : ℚ)⌉ := by
  set ξ : ℚ := ((n + 2 : ℕ) : ℚ)
  set ξ' : ℚ := ((n + 1 : ℕ) : ℚ)
  set q : ℤ := ⌊(a : ℚ) / ξ⌋
  set u : ℤ := ⌈(a : ℚ) / ξ⌉
  have hξ : (0 : ℚ) < ξ := by positivity
  have hξ' : (0 : ℚ) < ξ' := by positivity
  have hlt : (a : ℚ) / ξ < (q : ℚ) + 1 := Int.lt_floor_add_one _
  have hu : (a : ℚ) / ξ ≤ (u : ℚ) := Int.le_ceil _
  have hξeq : ξ = ξ' + 1 := by simp only [ξ, ξ']; push_cast; ring
  refine Int.ceil_le.2 ?_
  rw [div_le_iff₀ hξ']
  push_cast
  by_cases hle : (a : ℚ) / ξ ≤ (q : ℚ)
  · have hqle : (a : ℚ) ≤ (q : ℚ) * ξ := (div_le_iff₀ hξ).1 hle
    rw [hξeq, mul_add_one] at hqle
    have hqu : (q : ℚ) ≤ (u : ℚ) := (Int.floor_le _).trans hu
    have hmul : (q : ℚ) * ξ' ≤ (u : ℚ) * ξ' := mul_le_mul_of_nonneg_right hqu hξ'.le
    linarith
  · have hqlt : (q : ℚ) < (a : ℚ) / ξ := lt_of_not_ge hle
    have hqu : q + 1 ≤ u := Int.lt_iff_add_one_le.1 (by exact_mod_cast hqlt.trans_le hu)
    have ha_lt_int : a < (q + 1) * ((n + 2 : ℕ) : ℤ) := by
      have h1 : (a : ℚ) < ((q + 1 : ℤ) : ℚ) * ξ := by
        push_cast; exact (div_lt_iff₀ hξ).1 hlt
      exact_mod_cast (by simpa [ξ] using h1 :
        (a : ℚ) < (((q + 1) * ((n + 2 : ℕ) : ℤ) : ℤ) : ℚ))
    have ha_le_int : a ≤ (q + 1) * ((n + 2 : ℕ) : ℤ) - 1 := by omega
    have ha_le : (a : ℚ) ≤ ((q : ℚ) + 1) * ξ - 1 := by
      simpa [ξ] using (show (a : ℚ) ≤ ((q + 1) * ((n + 2 : ℕ) : ℤ) - 1 : ℤ) by
        exact_mod_cast ha_le_int)
    rw [hξeq] at ha_le
    have hqu' : (q : ℚ) + 1 ≤ (u : ℚ) := by exact_mod_cast hqu
    have hmul : ((q : ℚ) + 1) * ξ' ≤ (u : ℚ) * ξ' := mul_le_mul_of_nonneg_right hqu' hξ'.le
    linarith

/-- Every retained and transmitted piece produced by `whileLoopSplit` lies between
`⌊(χ r : ℚ) / (ξ : ℚ)⌋` and `⌈(χ r : ℚ) / (ξ : ℚ)⌉` whenever `1 ≤ ξ`. -/
theorem whileLoopSplit_bounds {m : ℕ} {χ : Fin m → ℤ} {ξ : ℕ} (hξ : 1 ≤ ξ)
    (r : Fin m) :
    (⌊(χ r : ℚ) / (ξ : ℚ)⌋ ≤ (whileLoopSplit χ ξ).1 r ∧
      (whileLoopSplit χ ξ).1 r ≤ ⌈(χ r : ℚ) / (ξ : ℚ)⌉) ∧
    ∀ v ∈ (whileLoopSplit χ ξ).2,
      ⌊(χ r : ℚ) / (ξ : ℚ)⌋ ≤ v r ∧ v r ≤ ⌈(χ r : ℚ) / (ξ : ℚ)⌉ := by
  induction ξ generalizing χ with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      simp only [whileLoopSplit, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
      norm_num
    | succ k =>
      set c : Fin m → ℤ := fun s ↦ ⌊(χ s : ℚ) / ((k + 2 : ℕ) : ℚ)⌋
      set χ' : Fin m → ℤ := fun s ↦ χ s - c s
      obtain ⟨⟨hretL, hretR⟩, hlist⟩ := ih (Nat.succ_pos k) (χ := χ')
      have hlo : ⌊(χ r : ℚ) / ((k + 2 : ℕ) : ℚ)⌋ ≤
          ⌊(χ' r : ℚ) / ((k + 1 : ℕ) : ℚ)⌋ := floor_div_le_next
      have hhi : ⌈(χ' r : ℚ) / ((k + 1 : ℕ) : ℚ)⌉ ≤
          ⌈(χ r : ℚ) / ((k + 2 : ℕ) : ℚ)⌉ := next_ceil_div_le
      have hc : ⌊(χ r : ℚ) / ((k + 2 : ℕ) : ℚ)⌋ ≤ c r ∧
          c r ≤ ⌈(χ r : ℚ) / ((k + 2 : ℕ) : ℚ)⌉ := ⟨le_rfl, Int.floor_le_ceil _⟩
      simp only [whileLoopSplit]
      refine ⟨⟨hlo.trans hretL, hretR.trans hhi⟩, fun v hv ↦ ?_⟩
      rcases List.mem_cons.1 hv with rfl | hv'
      · exact hc
      · exact ⟨hlo.trans (hlist v hv').1, (hlist v hv').2.trans hhi⟩

/-- Valid single-step transition of the DFQAC protocol from `s` to `s'`. -/
def IsDFQACStep {V : Type*} [Fintype V] {m : ℕ} (G : Digraph V) (D : ℕ)
    (s s' : DFQACState V m) : Prop := by
  classical
  let t := s.step + 1
  let baseMax : V → Fin m → ℤ := fun i r ↦
    if t % D = 1 % D then ⌈(s.chi i r : ℚ) / (s.xi i : ℚ)⌉ else s.maxEst i r
  let baseMin : V → Fin m → ℤ := fun i r ↦
    if t % D = 1 % D then ⌊(s.chi i r : ℚ) / (s.xi i : ℚ)⌋ else s.minEst i r
  exact s'.step = t ∧
    (∀ i r, s'.maxEst i r = (inNeighbors G i ∪ {i}).sup'
      ⟨i, Finset.mem_union_right _ (Finset.mem_singleton_self i)⟩ (fun j ↦ baseMax j r)) ∧
    (∀ i r, s'.minEst i r = (inNeighbors G i ∪ {i}).inf'
      ⟨i, Finset.mem_union_right _ (Finset.mem_singleton_self i)⟩ (fun j ↦ baseMin j r)) ∧
    ∃ dest : (j : V) → Fin (s.xi j - 1) → V,
      (∀ j p, 0 < dfqacProb G j (dest j p)) ∧
      (∀ i r, s'.chi i r = (whileLoopSplit (s.chi i) (s.xi i)).1 r +
        ∑ j : V, ∑ p : Fin (s.xi j - 1),
          if dest j p = i then
            (whileLoopSplit (s.chi j) (s.xi j)).2.get
              ⟨p.1, by rw [whileLoopSplit_length]; exact p.2⟩ r
          else 0) ∧
      (∀ i, s'.xi i = 1 +
        ∑ j : V, ∑ p : Fin (s.xi j - 1), if dest j p = i then 1 else 0)

/-- Termination criterion for DFQAC: positive multiple of `D` steps and
`‖M_i - m_i‖_∞ ≤ 1`. -/
def IsDFQACTerminated {V : Type*} {m : ℕ} (D : ℕ) (s : DFQACState V m) : Prop :=
  0 < s.step ∧ s.step % D = 0 ∧ ∀ i r, s.maxEst i r - s.minEst i r ≤ 1

/-- Output estimate `Δ * m_i` at node `i` as a vector in `EuclideanSpace ℝ (Fin m)`. -/
def dfqacOutput {V : Type*} {m : ℕ} (Δ : ℝ) (s : DFQACState V m) (i : V) :
    EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun r ↦ Δ * (s.minEst i r : ℝ))

theorem dfqacOutput_def {V : Type*} {m : ℕ} (Δ : ℝ) (s : DFQACState V m) (i : V) :
    dfqacOutput Δ s i = WithLp.toLp 2 (fun r ↦ Δ * (s.minEst i r : ℝ)) :=
  rfl

@[simp, grind =]
theorem dfqacOutput_apply {V : Type*} {m : ℕ} (Δ : ℝ) (s : DFQACState V m) (i : V)
    (r : Fin m) :
    dfqacOutput Δ s i r = Δ * (s.minEst i r : ℝ) :=
  rfl

/-- An infinite valid execution trace of DFQAC starting from `dfqacInit phi Δ`. -/
def IsDFQACRun {V : Type*} [Fintype V] {m : ℕ} (G : Digraph V) (D : ℕ)
    (phi : V → EuclideanSpace ℝ (Fin m)) (Δ : ℝ) (tr : ℕ → DFQACState V m) : Prop :=
  tr 0 = dfqacInit phi Δ ∧ ∀ t, IsDFQACStep G D (tr t) (tr (t + 1))

/-! ### Step invariants and conservation laws -/

private lemma isDFQACStep_one_le_xi {V : Type*} [Fintype V] {m : ℕ} {G : Digraph V} {D : ℕ}
    {s s' : DFQACState V m} (h : IsDFQACStep G D s s') (i : V) : 1 ≤ s'.xi i := by
  classical
  rcases h.2.2.2 with ⟨_, _, _, hxi⟩
  rw [hxi i]
  exact Nat.le_add_right 1 _

private lemma isDFQACStep_sum_chi {V : Type*} [Fintype V] {m : ℕ} {G : Digraph V} {D : ℕ}
    {s s' : DFQACState V m} (h : IsDFQACStep G D s s') (r : Fin m) :
    ∑ i : V, s'.chi i r = ∑ i : V, s.chi i r := by
  classical
  rcases h.2.2.2 with ⟨dest, _, hchi, _⟩
  simp_rw [hchi, Finset.sum_add_distrib]
  have hswap :
      (∑ i : V, ∑ j : V, ∑ p : Fin (s.xi j - 1),
        if dest j p = i then
          (whileLoopSplit (s.chi j) (s.xi j)).2.get
            ⟨p.1, by rw [whileLoopSplit_length]; exact p.2⟩ r
        else 0) =
      ∑ j : V, ((whileLoopSplit (s.chi j) (s.xi j)).2.map (fun v ↦ v r)).sum := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm]
    have hsum_ite :
        (∑ p : Fin (s.xi j - 1), ∑ i : V,
          if dest j p = i then
            (whileLoopSplit (s.chi j) (s.xi j)).2.get
              ⟨p.1, by rw [whileLoopSplit_length]; exact p.2⟩ r
          else 0) =
        ∑ p : Fin (s.xi j - 1),
          (whileLoopSplit (s.chi j) (s.xi j)).2.get
            ⟨p.1, by rw [whileLoopSplit_length]; exact p.2⟩ r := by
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      simp
    rw [hsum_ite]
    let L := (whileLoopSplit (s.chi j) (s.xi j)).2
    have hlen : L.length = s.xi j - 1 := whileLoopSplit_length _ _
    calc
      ∑ p : Fin (s.xi j - 1), L.get ⟨p.1, by rw [hlen]; exact p.2⟩ r
          = ∑ p : Fin (L.map (fun v ↦ v r)).length, (L.map (fun v ↦ v r))[p.1] := by
            refine Finset.sum_equiv (finCongr (by simp [hlen])) (by simp) fun p _ ↦ ?_
            simp [L]
      _ = (L.map (fun v ↦ v r)).sum := Fin.sum_univ_getElem (L.map (fun v ↦ v r))
  rw [hswap, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ whileLoopSplit_sum _ _ _

private lemma isDFQACStep_sum_xi {V : Type*} [Fintype V] {m : ℕ} {G : Digraph V} {D : ℕ}
    {s s' : DFQACState V m} (h : IsDFQACStep G D s s') (hs : ∀ i, 1 ≤ s.xi i) :
    ∑ i : V, s'.xi i = ∑ i : V, s.xi i := by
  classical
  rcases h.2.2.2 with ⟨dest, _, _, hxi⟩
  simp_rw [hxi, Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  have hswap : (∑ j : V, ∑ i : V, ∑ p : Fin (s.xi j - 1),
      if dest j p = i then 1 else 0) = ∑ j : V, (s.xi j - 1) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm]
    simp
  rw [hswap, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi := hs i
  omega

/-- At every step `t` of a valid DFQAC run, `(tr t).step = t`. -/
theorem IsDFQACRun.step_eq {V : Type*} [Fintype V] {m : ℕ} {G : Digraph V} {D : ℕ}
    {phi : V → EuclideanSpace ℝ (Fin m)} {Δ : ℝ} {tr : ℕ → DFQACState V m}
    (hrun : IsDFQACRun G D phi Δ tr) (t : ℕ) :
    (tr t).step = t := by
  induction t with
  | zero => simp [hrun.1]
  | succ k ih => rw [(hrun.2 k).1, ih]

/-- At every step `t` of a valid DFQAC run, every node holds weight `1 ≤ (tr t).xi i`. -/
theorem IsDFQACRun.one_le_xi {V : Type*} [Fintype V] {m : ℕ} {G : Digraph V} {D : ℕ}
    {phi : V → EuclideanSpace ℝ (Fin m)} {Δ : ℝ} {tr : ℕ → DFQACState V m}
    (hrun : IsDFQACRun G D phi Δ tr) (t : ℕ) (i : V) :
    1 ≤ (tr t).xi i := by
  cases t with
  | zero => simp [hrun.1]
  | succ k => exact isDFQACStep_one_le_xi (hrun.2 k) i

/-- Conservation of quantized mass `∑ i, (tr t).chi i r` along a valid DFQAC run. -/
theorem IsDFQACRun.sum_chi_eq {V : Type*} [Fintype V] {m : ℕ} {G : Digraph V} {D : ℕ}
    {phi : V → EuclideanSpace ℝ (Fin m)} {Δ : ℝ} {tr : ℕ → DFQACState V m}
    (hrun : IsDFQACRun G D phi Δ tr) (t : ℕ) (r : Fin m) :
    ∑ i : V, (tr t).chi i r = ∑ i : V, 2 * asymmetricQuantizer Δ (phi i) r := by
  induction t with
  | zero => simp [hrun.1]
  | succ k ih => rw [isDFQACStep_sum_chi (hrun.2 k) r, ih]

/-- Conservation of total weight `∑ i, (tr t).xi i = 2 * |V|` along a valid DFQAC run. -/
theorem IsDFQACRun.sum_xi_eq {V : Type*} [Fintype V] {m : ℕ} {G : Digraph V} {D : ℕ}
    {phi : V → EuclideanSpace ℝ (Fin m)} {Δ : ℝ} {tr : ℕ → DFQACState V m}
    (hrun : IsDFQACRun G D phi Δ tr) (t : ℕ) :
    ∑ i : V, (tr t).xi i = 2 * Fintype.card V := by
  induction t with
  | zero => simp [hrun.1, mul_comm]
  | succ k ih => rw [isDFQACStep_sum_xi (hrun.2 k) (hrun.one_le_xi k), ih]

/-! ### Finite-time `D`-step max/min consensus -/

private lemma isDFQACStep_maxEst_ge_base {V : Type*} [Fintype V] {m : ℕ} {G : Digraph V}
    {D : ℕ} {s s' : DFQACState V m} (h : IsDFQACStep G D s s') {i j : V}
    (hij : G.Adj j i ∨ j = i) (r : Fin m) :
    (if (s.step + 1) % D = 1 % D then ⌈(s.chi j r : ℚ) / (s.xi j : ℚ)⌉
      else s.maxEst j r) ≤ s'.maxEst i r := by
  classical
  rw [h.2.1 i r]
  refine Finset.le_sup' (fun k ↦ if (s.step + 1) % D = 1 % D then
    ⌈(s.chi k r : ℚ) / (s.xi k : ℚ)⌉ else s.maxEst k r) ?_
  rcases hij with hadj | rfl
  · exact Finset.mem_union_left _ (mem_inNeighbors.2 hadj)
  · exact Finset.mem_union_right _ (Finset.mem_singleton_self _)

private lemma isDFQACStep_maxEst_le {V : Type*} [Fintype V] {m : ℕ} {G : Digraph V} {D : ℕ}
    {s s' : DFQACState V m} (h : IsDFQACStep G D s s') (i : V) (r : Fin m) {b : ℤ}
    (hb : ∀ j, G.Adj j i ∨ j = i → (if (s.step + 1) % D = 1 % D then
      ⌈(s.chi j r : ℚ) / (s.xi j : ℚ)⌉ else s.maxEst j r) ≤ b) :
    s'.maxEst i r ≤ b := by
  classical
  rw [h.2.1 i r]
  refine Finset.sup'_le _ _ fun j hj ↦ ?_
  rw [Finset.mem_union, mem_inNeighbors, Finset.mem_singleton] at hj
  exact hb j hj

private lemma isDFQACStep_minEst_le_base {V : Type*} [Fintype V] {m : ℕ} {G : Digraph V}
    {D : ℕ} {s s' : DFQACState V m} (h : IsDFQACStep G D s s') {i j : V}
    (hij : G.Adj j i ∨ j = i) (r : Fin m) :
    s'.minEst i r ≤
      (if (s.step + 1) % D = 1 % D then ⌊(s.chi j r : ℚ) / (s.xi j : ℚ)⌋
        else s.minEst j r) := by
  classical
  rw [h.2.2.1 i r]
  refine Finset.inf'_le (fun k ↦ if (s.step + 1) % D = 1 % D then
    ⌊(s.chi k r : ℚ) / (s.xi k : ℚ)⌋ else s.minEst k r) ?_
  rcases hij with hadj | rfl
  · exact Finset.mem_union_left _ (mem_inNeighbors.2 hadj)
  · exact Finset.mem_union_right _ (Finset.mem_singleton_self _)

private lemma isDFQACStep_le_minEst {V : Type*} [Fintype V] {m : ℕ} {G : Digraph V} {D : ℕ}
    {s s' : DFQACState V m} (h : IsDFQACStep G D s s') (i : V) (r : Fin m) {b : ℤ}
    (hb : ∀ j, G.Adj j i ∨ j = i → b ≤ (if (s.step + 1) % D = 1 % D then
      ⌊(s.chi j r : ℚ) / (s.xi j : ℚ)⌋ else s.minEst j r)) :
    b ≤ s'.minEst i r := by
  classical
  rw [h.2.2.1 i r]
  refine Finset.le_inf' _ _ fun j hj ↦ ?_
  rw [Finset.mem_union, mem_inNeighbors, Finset.mem_singleton] at hj
  exact hb j hj

private lemma mod_eq_one_mod_iff {D t₀ s : ℕ} (hD : 0 < D) (ht₀ : t₀ % D = 1 % D)
    (hs1 : 1 ≤ s) (hsD : s < D) : (t₀ + s) % D ≠ 1 % D := by
  intro heq
  have hmod : (t₀ + s) % D = (1 + s) % D := by rw [Nat.add_mod, ht₀, ← Nat.add_mod]
  rw [hmod] at heq
  have h2 : 1 % D = 1 := Nat.mod_eq_of_lt (by omega)
  rcases lt_or_eq_of_le (show 1 + s ≤ D by omega) with hlt | hlast
  · rw [Nat.mod_eq_of_lt hlt, h2] at heq; omega
  · rw [hlast, Nat.mod_self, h2] at heq; omega

private lemma t0_mod_one_of_dvd {D t : ℕ} (ht : 0 < t) (htmod : t % D = 0) :
    (t - D + 1) % D = 1 % D := by
  have hDt : D ≤ t := Nat.le_of_dvd ht (Nat.dvd_of_mod_eq_zero htmod)
  have hsub : (t - D) % D = 0 := by
    have : t = (t - D) + D := by omega
    rw [this, Nat.add_mod_right] at htmod
    exact htmod
  rw [Nat.add_mod, hsub, zero_add, Nat.mod_mod]

private lemma maxEst_mono_nonReset {V : Type*} [Fintype V] {m : ℕ} {G : Digraph V} {D : ℕ}
    {phi : V → EuclideanSpace ℝ (Fin m)} {Δ : ℝ} {tr : ℕ → DFQACState V m}
    (hrun : IsDFQACRun G D phi Δ tr) (hD : 0 < D) {t₀ : ℕ} (ht₀ : t₀ % D = 1 % D)
    {a b : ℕ} (hab : a ≤ b) (hb : b < D) (i : V) (r : Fin m) :
    (tr (t₀ + a)).maxEst i r ≤ (tr (t₀ + b)).maxEst i r := by
  induction b with
  | zero =>
    obtain rfl : a = 0 := by omega
    exact le_rfl
  | succ k ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · have hk := ih (Nat.lt_succ_iff.1 hlt) (Nat.lt_of_succ_lt hb)
      have hne := mod_eq_one_mod_iff hD ht₀ (Nat.succ_pos k) hb
      have hcur := isDFQACStep_maxEst_ge_base (hrun.2 (t₀ + k)) (i := i) (j := i)
        (Or.inr rfl) r
      rw [hrun.step_eq (t₀ + k), show t₀ + k + 1 = t₀ + (k + 1) from by omega,
        ite_eq_right hne] at hcur
      exact hk.trans hcur

private lemma minEst_mono_nonReset {V : Type*} [Fintype V] {m : ℕ} {G : Digraph V} {D : ℕ}
    {phi : V → EuclideanSpace ℝ (Fin m)} {Δ : ℝ} {tr : ℕ → DFQACState V m}
    (hrun : IsDFQACRun G D phi Δ tr) (hD : 0 < D) {t₀ : ℕ} (ht₀ : t₀ % D = 1 % D)
    {a b : ℕ} (hab : a ≤ b) (hb : b < D) (i : V) (r : Fin m) :
    (tr (t₀ + b)).minEst i r ≤ (tr (t₀ + a)).minEst i r := by
  induction b with
  | zero =>
    obtain rfl : a = 0 := by omega
    exact le_rfl
  | succ k ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · have hk := ih (Nat.lt_succ_iff.1 hlt) (Nat.lt_of_succ_lt hb)
      have hne := mod_eq_one_mod_iff hD ht₀ (Nat.succ_pos k) hb
      have hcur := isDFQACStep_minEst_le_base (hrun.2 (t₀ + k)) (i := i) (j := i)
        (Or.inr rfl) r
      rw [hrun.step_eq (t₀ + k), show t₀ + k + 1 = t₀ + (k + 1) from by omega,
        ite_eq_right hne] at hcur
      exact hcur.trans hk

private lemma maxEst_propagate_walk {V : Type*} [Fintype V] {m : ℕ} {G : Digraph V} {D : ℕ}
    {phi : V → EuclideanSpace ℝ (Fin m)} {Δ : ℝ} {tr : ℕ → DFQACState V m}
    (hrun : IsDFQACRun G D phi Δ tr) (hD : 0 < D) {t₀ : ℕ} (ht₀ : 1 ≤ t₀)
    (ht₀mod : t₀ % D = 1 % D) (r : Fin m) {u v : V} (w : ArrowWalk G.AdjHom u v)
    (hw : w.length ≤ D) :
    ⌈((tr (t₀ - 1)).chi u r : ℚ) / ((tr (t₀ - 1)).xi u : ℚ)⌉ ≤
      (tr (t₀ + (w.length - 1))).maxEst v r := by
  induction w with
  | nil =>
    have hcur := isDFQACStep_maxEst_ge_base (hrun.2 (t₀ - 1)) (i := u) (j := u) (Or.inr rfl) r
    rw [hrun.step_eq (t₀ - 1), show t₀ - 1 + 1 = t₀ from by omega,
      ite_eq_left ht₀mod] at hcur
    simpa using hcur
  | @cons y z p e ih =>
    let pw : ArrowWalk G.AdjHom u y := p
    have hplen : pw.length < D := by
      change pw.length + 1 ≤ D at hw
      omega
    have ih' := ih (Nat.le_of_lt hplen)
    have hlen : ArrowWalk.length (ArrowWalk.cons pw e) - 1 = pw.length := by
      change (pw.length + 1) - 1 = pw.length
      omega
    rcases Nat.eq_zero_or_pos pw.length with hp0 | hppos
    · have huy : u = y := @Quiver.Path.eq_of_length_zero V ⟨G.AdjHom⟩ _ _ pw hp0
      subst huy
      have hcur := isDFQACStep_maxEst_ge_base (hrun.2 (t₀ - 1)) (i := z) (j := u)
        (Or.inl e.down) r
      rw [hrun.step_eq (t₀ - 1), show t₀ - 1 + 1 = t₀ from by omega,
        ite_eq_left ht₀mod] at hcur
      change _ ≤ (tr (t₀ + (ArrowWalk.length (ArrowWalk.cons pw e) - 1))).maxEst z r
      rwa [hlen, hp0, Nat.add_zero]
    · have hne : (t₀ + (pw.length - 1) + 1) % D ≠ 1 % D := by
        rw [show t₀ + (pw.length - 1) + 1 = t₀ + pw.length from by omega]
        exact mod_eq_one_mod_iff hD ht₀mod hppos hplen
      have hcur := isDFQACStep_maxEst_ge_base (hrun.2 (t₀ + (pw.length - 1))) (i := z) (j := y)
        (Or.inl e.down) r
      rw [hrun.step_eq (t₀ + (pw.length - 1)), ite_eq_right hne] at hcur
      change _ ≤ (tr (t₀ + (ArrowWalk.length (ArrowWalk.cons pw e) - 1))).maxEst z r
      rw [hlen, show t₀ + pw.length = t₀ + (pw.length - 1) + 1 from by omega]
      change _ ≤ (tr (t₀ + (pw.length - 1))).maxEst y r at ih'
      exact ih'.trans hcur

private lemma minEst_propagate_walk {V : Type*} [Fintype V] {m : ℕ} {G : Digraph V} {D : ℕ}
    {phi : V → EuclideanSpace ℝ (Fin m)} {Δ : ℝ} {tr : ℕ → DFQACState V m}
    (hrun : IsDFQACRun G D phi Δ tr) (hD : 0 < D) {t₀ : ℕ} (ht₀ : 1 ≤ t₀)
    (ht₀mod : t₀ % D = 1 % D) (r : Fin m) {u v : V} (w : ArrowWalk G.AdjHom u v)
    (hw : w.length ≤ D) :
    (tr (t₀ + (w.length - 1))).minEst v r ≤
      ⌊((tr (t₀ - 1)).chi u r : ℚ) / ((tr (t₀ - 1)).xi u : ℚ)⌋ := by
  induction w with
  | nil =>
    have hcur := isDFQACStep_minEst_le_base (hrun.2 (t₀ - 1)) (i := u) (j := u) (Or.inr rfl) r
    rw [hrun.step_eq (t₀ - 1), show t₀ - 1 + 1 = t₀ from by omega,
      ite_eq_left ht₀mod] at hcur
    simpa using hcur
  | @cons y z p e ih =>
    let pw : ArrowWalk G.AdjHom u y := p
    have hplen : pw.length < D := by
      change pw.length + 1 ≤ D at hw
      omega
    have ih' := ih (Nat.le_of_lt hplen)
    have hlen : ArrowWalk.length (ArrowWalk.cons pw e) - 1 = pw.length := by
      change (pw.length + 1) - 1 = pw.length
      omega
    rcases Nat.eq_zero_or_pos pw.length with hp0 | hppos
    · have huy : u = y := @Quiver.Path.eq_of_length_zero V ⟨G.AdjHom⟩ _ _ pw hp0
      subst huy
      have hcur := isDFQACStep_minEst_le_base (hrun.2 (t₀ - 1)) (i := z) (j := u)
        (Or.inl e.down) r
      rw [hrun.step_eq (t₀ - 1), show t₀ - 1 + 1 = t₀ from by omega,
        ite_eq_left ht₀mod] at hcur
      change (tr (t₀ + (ArrowWalk.length (ArrowWalk.cons pw e) - 1))).minEst z r ≤ _
      rwa [hlen, hp0, Nat.add_zero]
    · have hne : (t₀ + (pw.length - 1) + 1) % D ≠ 1 % D := by
        rw [show t₀ + (pw.length - 1) + 1 = t₀ + pw.length from by omega]
        exact mod_eq_one_mod_iff hD ht₀mod hppos hplen
      have hcur := isDFQACStep_minEst_le_base (hrun.2 (t₀ + (pw.length - 1))) (i := z) (j := y)
        (Or.inl e.down) r
      rw [hrun.step_eq (t₀ + (pw.length - 1)), ite_eq_right hne] at hcur
      change (tr (t₀ + (ArrowWalk.length (ArrowWalk.cons pw e) - 1))).minEst z r ≤ _
      rw [hlen, show t₀ + pw.length = t₀ + (pw.length - 1) + 1 from by omega]
      change (tr (t₀ + (pw.length - 1))).minEst y r ≤ _ at ih'
      exact hcur.trans ih'

private lemma maxEst_le_univ_sup {V : Type*} [Fintype V] [Nonempty V] {m : ℕ} {G : Digraph V}
    {D : ℕ} {phi : V → EuclideanSpace ℝ (Fin m)} {Δ : ℝ} {tr : ℕ → DFQACState V m}
    (hrun : IsDFQACRun G D phi Δ tr) (hD : 0 < D) {t₀ : ℕ} (ht₀ : 1 ≤ t₀)
    (ht₀mod : t₀ % D = 1 % D) (r : Fin m) {s : ℕ} (hs : s < D) (i : V) :
    (tr (t₀ + s)).maxEst i r ≤ Finset.univ.sup' Finset.univ_nonempty
      (fun k ↦ ⌈((tr (t₀ - 1)).chi k r : ℚ) / ((tr (t₀ - 1)).xi k : ℚ)⌉) := by
  induction s generalizing i with
  | zero =>
    rw [Nat.add_zero, show t₀ = t₀ - 1 + 1 from by omega]
    refine isDFQACStep_maxEst_le (hrun.2 (t₀ - 1)) i r fun j _ ↦ ?_
    rw [hrun.step_eq (t₀ - 1), show t₀ - 1 + 1 = t₀ from by omega,
      ite_eq_left ht₀mod]
    exact Finset.le_sup'
      (fun k ↦ ⌈((tr (t₀ - 1)).chi k r : ℚ) / ((tr (t₀ - 1)).xi k : ℚ)⌉)
      (Finset.mem_univ j)
  | succ k ih =>
    have hne := mod_eq_one_mod_iff hD ht₀mod (Nat.succ_pos k) hs
    rw [show t₀ + (k + 1) = t₀ + k + 1 from by omega]
    refine isDFQACStep_maxEst_le (hrun.2 (t₀ + k)) i r fun j _ ↦ ?_
    rw [hrun.step_eq (t₀ + k), show t₀ + k + 1 = t₀ + (k + 1) from by omega,
      ite_eq_right hne]
    exact ih (Nat.lt_of_succ_lt hs) j

private lemma univ_inf_le_minEst {V : Type*} [Fintype V] [Nonempty V] {m : ℕ} {G : Digraph V}
    {D : ℕ} {phi : V → EuclideanSpace ℝ (Fin m)} {Δ : ℝ} {tr : ℕ → DFQACState V m}
    (hrun : IsDFQACRun G D phi Δ tr) (hD : 0 < D) {t₀ : ℕ} (ht₀ : 1 ≤ t₀)
    (ht₀mod : t₀ % D = 1 % D) (r : Fin m) {s : ℕ} (hs : s < D) (i : V) :
    Finset.univ.inf' Finset.univ_nonempty
      (fun k ↦ ⌊((tr (t₀ - 1)).chi k r : ℚ) / ((tr (t₀ - 1)).xi k : ℚ)⌋) ≤
      (tr (t₀ + s)).minEst i r := by
  induction s generalizing i with
  | zero =>
    rw [Nat.add_zero, show t₀ = t₀ - 1 + 1 from by omega]
    refine isDFQACStep_le_minEst (hrun.2 (t₀ - 1)) i r fun j _ ↦ ?_
    rw [hrun.step_eq (t₀ - 1), show t₀ - 1 + 1 = t₀ from by omega,
      ite_eq_left ht₀mod]
    exact Finset.inf'_le
      (fun k ↦ ⌊((tr (t₀ - 1)).chi k r : ℚ) / ((tr (t₀ - 1)).xi k : ℚ)⌋)
      (Finset.mem_univ j)
  | succ k ih =>
    have hne := mod_eq_one_mod_iff hD ht₀mod (Nat.succ_pos k) hs
    rw [show t₀ + (k + 1) = t₀ + k + 1 from by omega]
    refine isDFQACStep_le_minEst (hrun.2 (t₀ + k)) i r fun j _ ↦ ?_
    rw [hrun.step_eq (t₀ + k), show t₀ + k + 1 = t₀ + (k + 1) from by omega,
      ite_eq_right hne]
    exact ih (Nat.lt_of_succ_lt hs) j

private lemma maxEst_eq_univ_sup_of_dvd {V : Type*} [Fintype V] [Nonempty V] {m : ℕ}
    {G : Digraph V} {D : ℕ} {phi : V → EuclideanSpace ℝ (Fin m)} {Δ : ℝ}
    {tr : ℕ → DFQACState V m} (hrun : IsDFQACRun G D phi Δ tr) (hD : 0 < D)
    (hdiam : ∀ u v, ∃ w : ArrowWalk G.AdjHom u v, w.length ≤ D)
    {t : ℕ} (ht : 0 < t) (htmod : t % D = 0) (i : V) (r : Fin m) :
    (tr t).maxEst i r = Finset.univ.sup' Finset.univ_nonempty
      (fun k ↦ ⌈((tr (t - D)).chi k r : ℚ) / ((tr (t - D)).xi k : ℚ)⌉) := by
  have hDt : D ≤ t := Nat.le_of_dvd ht (Nat.dvd_of_mod_eq_zero htmod)
  set t₀ := t - D + 1
  have ht₀mod : t₀ % D = 1 % D := t0_mod_one_of_dvd ht htmod
  have hsub : t - D = t₀ - 1 := by omega
  have ht_eq : t = t₀ + (D - 1) := by omega
  rw [hsub]
  conv_lhs => rw [ht_eq]
  refine le_antisymm (maxEst_le_univ_sup hrun hD (by omega) ht₀mod r (by omega) i) ?_
  refine Finset.sup'_le _ _ fun u _ ↦ ?_
  obtain ⟨w, hw⟩ := hdiam u i
  exact (maxEst_propagate_walk hrun hD (by omega) ht₀mod r w hw).trans
    (maxEst_mono_nonReset hrun hD ht₀mod (by omega) (by omega) i r)

private lemma minEst_eq_univ_inf_of_dvd {V : Type*} [Fintype V] [Nonempty V] {m : ℕ}
    {G : Digraph V} {D : ℕ} {phi : V → EuclideanSpace ℝ (Fin m)} {Δ : ℝ}
    {tr : ℕ → DFQACState V m} (hrun : IsDFQACRun G D phi Δ tr) (hD : 0 < D)
    (hdiam : ∀ u v, ∃ w : ArrowWalk G.AdjHom u v, w.length ≤ D)
    {t : ℕ} (ht : 0 < t) (htmod : t % D = 0) (i : V) (r : Fin m) :
    (tr t).minEst i r = Finset.univ.inf' Finset.univ_nonempty
      (fun k ↦ ⌊((tr (t - D)).chi k r : ℚ) / ((tr (t - D)).xi k : ℚ)⌋) := by
  have hDt : D ≤ t := Nat.le_of_dvd ht (Nat.dvd_of_mod_eq_zero htmod)
  set t₀ := t - D + 1
  have ht₀mod : t₀ % D = 1 % D := t0_mod_one_of_dvd ht htmod
  have hsub : t - D = t₀ - 1 := by omega
  have ht_eq : t = t₀ + (D - 1) := by omega
  rw [hsub]
  conv_lhs => rw [ht_eq]
  refine le_antisymm ?_ (univ_inf_le_minEst hrun hD (by omega) ht₀mod r (by omega) i)
  refine Finset.le_inf' _ _ fun u _ ↦ ?_
  obtain ⟨w, hw⟩ := hdiam u i
  exact (minEst_mono_nonReset hrun hD ht₀mod (by omega) (by omega) i r).trans
    (minEst_propagate_walk hrun hD (by omega) ht₀mod r w hw)

/-- At every positive multiple `t` of `D`, all nodes agree on `maxEst` and `minEst`. -/
theorem IsDFQACRun.maxEst_eq_and_minEst_eq {V : Type*} [Fintype V] [Nonempty V] {m : ℕ}
    {G : Digraph V} {D : ℕ} {phi : V → EuclideanSpace ℝ (Fin m)} {Δ : ℝ}
    {tr : ℕ → DFQACState V m} (hrun : IsDFQACRun G D phi Δ tr) (hD : 0 < D)
    (hdiam : ∀ u v, ∃ w : ArrowWalk G.AdjHom u v, w.length ≤ D)
    {t : ℕ} (ht : 0 < t) (htmod : t % D = 0) (i j : V) (r : Fin m) :
    (tr t).maxEst i r = (tr t).maxEst j r ∧ (tr t).minEst i r = (tr t).minEst j r :=
  ⟨by rw [maxEst_eq_univ_sup_of_dvd hrun hD hdiam ht htmod i r,
      maxEst_eq_univ_sup_of_dvd hrun hD hdiam ht htmod j r],
   by rw [minEst_eq_univ_inf_of_dvd hrun hD hdiam ht htmod i r,
      minEst_eq_univ_inf_of_dvd hrun hD hdiam ht htmod j r]⟩

/-- At every positive multiple `t` of `D`, the average of the quantized inputs lies between
`(tr t).minEst i r` and `(tr t).maxEst i r`. -/
theorem IsDFQACRun.minEst_le_avg_le_maxEst {V : Type*} [Fintype V] [Nonempty V] {m : ℕ}
    {G : Digraph V} {D : ℕ} {phi : V → EuclideanSpace ℝ (Fin m)} {Δ : ℝ}
    {tr : ℕ → DFQACState V m} (hrun : IsDFQACRun G D phi Δ tr) (hD : 0 < D)
    (hdiam : ∀ u v, ∃ w : ArrowWalk G.AdjHom u v, w.length ≤ D)
    {t : ℕ} (ht : 0 < t) (htmod : t % D = 0) (i : V) (r : Fin m) :
    ((tr t).minEst i r : ℝ) ≤
        (∑ v : V, (asymmetricQuantizer Δ (phi v) r : ℝ)) / (Fintype.card V : ℝ) ∧
      (∑ v : V, (asymmetricQuantizer Δ (phi v) r : ℝ)) / (Fintype.card V : ℝ) ≤
        ((tr t).maxEst i r : ℝ) := by
  set t' := t - D
  have hsum_chi : ∑ v : V, ((tr t').chi v r : ℚ) =
      2 * ∑ v : V, (asymmetricQuantizer Δ (phi v) r : ℚ) := by
    have h := congrArg (Int.cast (R := ℚ)) (hrun.sum_chi_eq t' r)
    push_cast at h
    simpa [Finset.mul_sum] using h
  have hsum_xi : ∑ v : V, ((tr t').xi v : ℚ) = 2 * (Fintype.card V : ℚ) := by
    have h := congrArg (Nat.cast (R := ℚ)) (hrun.sum_xi_eq t')
    push_cast at h
    exact h
  have hcard : (0 : ℚ) < (Fintype.card V : ℚ) := by exact_mod_cast Fintype.card_pos
  have h2card : (0 : ℚ) < 2 * (Fintype.card V : ℚ) := by positivity
  have hmin_q : ((tr t).minEst i r : ℚ) ≤
      (∑ v : V, (asymmetricQuantizer Δ (phi v) r : ℚ)) / (Fintype.card V : ℚ) := by
    rw [minEst_eq_univ_inf_of_dvd hrun hD hdiam ht htmod i r]
    set mEst := Finset.univ.inf' Finset.univ_nonempty
      (fun k ↦ ⌊((tr t').chi k r : ℚ) / ((tr t').xi k : ℚ)⌋)
    have hsum_le : (mEst : ℚ) * (2 * (Fintype.card V : ℚ)) ≤
        2 * ∑ v : V, (asymmetricQuantizer Δ (phi v) r : ℚ) := by
      calc
        (mEst : ℚ) * (2 * (Fintype.card V : ℚ))
            = ∑ v : V, (mEst : ℚ) * ((tr t').xi v : ℚ) := by
              rw [← hsum_xi, Finset.mul_sum]
        _ ≤ ∑ v : V, ((tr t').chi v r : ℚ) := by
              refine Finset.sum_le_sum fun v _ ↦ ?_
              have hv : (0 : ℚ) < ((tr t').xi v : ℚ) := by
                exact_mod_cast hrun.one_le_xi t' v
              have hinf : mEst ≤ ⌊((tr t').chi v r : ℚ) / ((tr t').xi v : ℚ)⌋ :=
                Finset.inf'_le _ (Finset.mem_univ v)
              exact (le_div_iff₀ hv).1 ((show (mEst : ℚ) ≤
                (⌊((tr t').chi v r : ℚ) / ((tr t').xi v : ℚ)⌋ : ℚ) by
                exact_mod_cast hinf).trans (Int.floor_le _))
        _ = 2 * ∑ v : V, (asymmetricQuantizer Δ (phi v) r : ℚ) := hsum_chi
    have hdiv := (le_div_iff₀ h2card).2 hsum_le
    rwa [mul_div_mul_left _ _ (by norm_num)] at hdiv
  have hmax_q : (∑ v : V, (asymmetricQuantizer Δ (phi v) r : ℚ)) / (Fintype.card V : ℚ) ≤
      ((tr t).maxEst i r : ℚ) := by
    rw [maxEst_eq_univ_sup_of_dvd hrun hD hdiam ht htmod i r]
    set MEst := Finset.univ.sup' Finset.univ_nonempty
      (fun k ↦ ⌈((tr t').chi k r : ℚ) / ((tr t').xi k : ℚ)⌉)
    have hsum_le : 2 * ∑ v : V, (asymmetricQuantizer Δ (phi v) r : ℚ) ≤
        (MEst : ℚ) * (2 * (Fintype.card V : ℚ)) := by
      calc
        2 * ∑ v : V, (asymmetricQuantizer Δ (phi v) r : ℚ)
            = ∑ v : V, ((tr t').chi v r : ℚ) := hsum_chi.symm
        _ ≤ ∑ v : V, (MEst : ℚ) * ((tr t').xi v : ℚ) := by
              refine Finset.sum_le_sum fun v _ ↦ ?_
              have hv : (0 : ℚ) < ((tr t').xi v : ℚ) := by
                exact_mod_cast hrun.one_le_xi t' v
              have hsup : ⌈((tr t').chi v r : ℚ) / ((tr t').xi v : ℚ)⌉ ≤ MEst :=
                Finset.le_sup'
                  (fun k ↦ ⌈((tr t').chi k r : ℚ) / ((tr t').xi k : ℚ)⌉)
                  (Finset.mem_univ v)
              exact (div_le_iff₀ hv).1 ((Int.le_ceil _).trans (by exact_mod_cast hsup))
        _ = (MEst : ℚ) * (2 * (Fintype.card V : ℚ)) := by
              rw [← Finset.mul_sum, hsum_xi]
    have hdiv := (div_le_iff₀ h2card).2 hsum_le
    rwa [mul_div_mul_left _ _ (by norm_num)] at hdiv
  exact ⟨by exact_mod_cast hmin_q, by exact_mod_cast hmax_q⟩

/-! ### Repaired Lemma 1: DFQAC output consensus and error bound -/

/-- Upon termination of DFQAC over a strongly connected digraph with diameter bound `D`, all
nodes produce the same output, which equals the average of the quantized inputs up to an `L^∞`
error `Δ` and approximates the true average of `phi` within `2 * √m * Δ` in Euclidean norm. -/
theorem dfqac_output_error_bound {V : Type*} [Fintype V] [Nonempty V] {m D : ℕ}
    {G : Digraph V} {phi : V → EuclideanSpace ℝ (Fin m)} {Δ : ℝ}
    {tr : ℕ → DFQACState V m} {T : ℕ} (hD : 0 < D)
    (hdiam : ∀ u v, ∃ w : ArrowWalk G.AdjHom u v, w.length ≤ D) (hΔ : 0 < Δ)
    (hrun : IsDFQACRun G D phi Δ tr) (hterm : IsDFQACTerminated D (tr T)) :
    (∀ i j, dfqacOutput Δ (tr T) i = dfqacOutput Δ (tr T) j) ∧
      (∃ κ : V → EuclideanSpace ℝ (Fin m), (∀ i r, |κ i r| ≤ Δ) ∧
        ∀ i, dfqacOutput Δ (tr T) i =
          ((Fintype.card V : ℝ)⁻¹) •
            (∑ j : V, WithLp.toLp 2 (fun r ↦ Δ * (asymmetricQuantizer Δ (phi j) r : ℝ))) +
              κ i) ∧
      (∀ i, ‖dfqacOutput Δ (tr T) i - ((Fintype.card V : ℝ)⁻¹) • ∑ j : V, phi j‖ ≤
        2 * Real.sqrt m * Δ) := by
  have hTstep : 0 < T ∧ T % D = 0 := by
    rcases hterm with ⟨hpos, hmod, _⟩
    rw [hrun.step_eq T] at hpos hmod
    exact ⟨hpos, hmod⟩
  have hcons : ∀ i j, dfqacOutput Δ (tr T) i = dfqacOutput Δ (tr T) j := by
    intro i j
    ext r
    simp only [dfqacOutput_apply]
    rw [(hrun.maxEst_eq_and_minEst_eq hD hdiam hTstep.1 hTstep.2 i j r).2]
  let qVec : V → EuclideanSpace ℝ (Fin m) :=
    fun j ↦ WithLp.toLp 2 (fun r ↦ Δ * (asymmetricQuantizer Δ (phi j) r : ℝ))
  let qAvg : EuclideanSpace ℝ (Fin m) := ((Fintype.card V : ℝ)⁻¹) • ∑ j : V, qVec j
  let κ : V → EuclideanSpace ℝ (Fin m) := fun i ↦ dfqacOutput Δ (tr T) i - qAvg
  have hκ_bound : ∀ i r, |κ i r| ≤ Δ := by
    intro i r
    have hbounds := hrun.minEst_le_avg_le_maxEst hD hdiam hTstep.1 hTstep.2 i r
    have hgap : ((tr T).maxEst i r : ℝ) - ((tr T).minEst i r : ℝ) ≤ 1 := by
      exact_mod_cast hterm.2.2 i r
    have havg_coord : qAvg r =
        Δ * ((∑ j : V, (asymmetricQuantizer Δ (phi j) r : ℝ)) / (Fintype.card V : ℝ)) := by
      simp only [qAvg, qVec, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply]
      rw [← Finset.mul_sum, div_eq_inv_mul]
      ring
    have hκ_coord : κ i r = Δ * (((tr T).minEst i r : ℝ) -
        (∑ j : V, (asymmetricQuantizer Δ (phi j) r : ℝ)) / (Fintype.card V : ℝ)) := by
      simp only [κ, PiLp.sub_apply, dfqacOutput_apply, havg_coord]
      ring
    rw [hκ_coord, abs_mul, abs_of_pos hΔ]
    have habs : |((tr T).minEst i r : ℝ) -
        (∑ j : V, (asymmetricQuantizer Δ (phi j) r : ℝ)) / (Fintype.card V : ℝ)| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [hbounds.1, hbounds.2, hgap]
    simpa using mul_le_mul_of_nonneg_left habs hΔ.le
  have herr : ∀ i,
      ‖dfqacOutput Δ (tr T) i - ((Fintype.card V : ℝ)⁻¹) • ∑ j : V, phi j‖ ≤
        2 * Real.sqrt m * Δ := by
    intro i
    have hsplit : dfqacOutput Δ (tr T) i - ((Fintype.card V : ℝ)⁻¹) • ∑ j : V, phi j =
        κ i + ((Fintype.card V : ℝ)⁻¹) • ∑ j : V, (qVec j - phi j) := by
      simp only [κ, qAvg, Finset.sum_sub_distrib, smul_sub]
      abel
    rw [hsplit]
    have h1 : ‖κ i‖ ≤ Real.sqrt m * Δ := norm_toLp_le_of_coord_abs_le hΔ.le (hκ_bound i)
    have hcard_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
    have havg_err :
        ‖((Fintype.card V : ℝ)⁻¹) • ∑ j : V, (qVec j - phi j)‖ ≤
          Real.sqrt m * Δ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 hcard_pos.le)]
      calc
        (Fintype.card V : ℝ)⁻¹ * ‖∑ j : V, (qVec j - phi j)‖
            ≤ (Fintype.card V : ℝ)⁻¹ * ∑ j : V, ‖qVec j - phi j‖ :=
              mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.2 hcard_pos.le)
        _ ≤ (Fintype.card V : ℝ)⁻¹ * ∑ _j : V, (Real.sqrt m * Δ) :=
              mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum fun j _ ↦ norm_asymmetricQuantizer_vec_sub_le hΔ (phi j))
                (inv_nonneg.2 hcard_pos.le)
        _ = Real.sqrt m * Δ := by
              simp [← mul_assoc, hcard_pos.ne']
    linarith [norm_add_le (κ i) (((Fintype.card V : ℝ)⁻¹) • ∑ j : V, (qVec j - phi j))]
  exact ⟨hcons, ⟨κ, hκ_bound, fun i ↦ by simp [κ, qAvg, qVec]⟩, herr⟩

/-! ### Concrete non-vacuity witness -/

/-- Two-node input vector `(3, 1)` in dimension `1`. -/
noncomputable def twoNodePhi : Fin 2 → EuclideanSpace ℝ (Fin 1)
  | 0 => WithLp.toLp 2 (fun _ ↦ 3)
  | 1 => WithLp.toLp 2 (fun _ ↦ 1)

/-- Explicit DFQAC trace on the 2-node complete digraph with `D = 1` and `Δ = 1`. -/
noncomputable def twoNodeTrace : ℕ → DFQACState (Fin 2) 1
  | 0 => dfqacInit twoNodePhi 1
  | 1 =>
    { chi := fun _ _ ↦ 4
      xi := fun _ ↦ 2
      maxEst := fun _ _ ↦ 3
      minEst := fun _ _ ↦ 1
      step := 1 }
  | t + 2 =>
    { chi := fun _ _ ↦ 4
      xi := fun _ ↦ 2
      maxEst := fun _ _ ↦ 2
      minEst := fun _ _ ↦ 2
      step := t + 2 }

private lemma sum_fin_one_eq {α : Type*} [AddCommMonoid α] {n : ℕ} (hn : n = 1)
    (f : Fin n → α) : ∑ p : Fin n, f p = f ⟨0, by omega⟩ := by
  subst hn
  exact Fin.sum_univ_one f

/-- Concrete terminating DFQAC execution on the 2-node complete digraph with `D = 1`, `Δ = 1`,
and inputs `φ(0) = 3`, `φ(1) = 1`, reaching consensus output `2` at step `2`. -/
theorem dfqac_witness_fin2 :
    IsDFQACRun (⊤ : Digraph (Fin 2)) 1 twoNodePhi 1 twoNodeTrace ∧
      IsDFQACTerminated 1 (twoNodeTrace 2) ∧
      (∀ i, dfqacOutput 1 (twoNodeTrace 2) i = WithLp.toLp 2 (fun _ ↦ 2)) := by
  have hphi0 : ⌊(twoNodePhi 0).ofLp 0⌋ = 3 := by simp [twoNodePhi]
  have hphi1 : ⌊(twoNodePhi 1).ofLp 0⌋ = 1 := by simp [twoNodePhi]
  have hxi0 : ∀ j, (twoNodeTrace 0).xi j - 1 = 1 := fun _ ↦ rfl
  have hxiS : ∀ k j, (twoNodeTrace (k + 1)).xi j - 1 = 1 := fun k _ ↦ by cases k <;> rfl
  have hrun : IsDFQACRun (⊤ : Digraph (Fin 2)) 1 twoNodePhi 1 twoNodeTrace := by
    let _inst : DecidableEq (Fin 2) := fun a b ↦ Classical.propDecidable (a = b)
    refine ⟨rfl, fun t ↦ ?_⟩
    cases t with
    | zero =>
      refine ⟨rfl, ?_, ?_, ⟨fun j _ ↦ if j = 0 then 1 else 0, ?_, ?_, ?_⟩⟩
      · intro i r
        fin_cases i <;> fin_cases r
        · refine le_antisymm
            (le_trans (by norm_num [twoNodeTrace, hphi0]) (Finset.le_sup' (b := (0 : Fin 2)) _
              (Finset.mem_union_left _ (mem_inNeighbors.2 (Digraph.top_adj _ _)))))
            (Finset.sup'_le _ _ fun j _ ↦ by
              fin_cases j <;> norm_num [twoNodeTrace, hphi0, hphi1])
        · refine le_antisymm
            (le_trans (by norm_num [twoNodeTrace, hphi0]) (Finset.le_sup' (b := (0 : Fin 2)) _
              (Finset.mem_union_left _ (mem_inNeighbors.2 (Digraph.top_adj _ _)))))
            (Finset.sup'_le _ _ fun j _ ↦ by
              fin_cases j <;> norm_num [twoNodeTrace, hphi0, hphi1])
      · intro i r
        fin_cases i <;> fin_cases r
        · refine le_antisymm
            (Finset.le_inf' _ _ fun j _ ↦ by
              fin_cases j <;> norm_num [twoNodeTrace, hphi0, hphi1])
            (le_trans (Finset.inf'_le (b := (1 : Fin 2)) _
              (Finset.mem_union_left _ (mem_inNeighbors.2 (Digraph.top_adj _ _))))
              (by norm_num [twoNodeTrace, hphi1]))
        · refine le_antisymm
            (Finset.le_inf' _ _ fun j _ ↦ by
              fin_cases j <;> norm_num [twoNodeTrace, hphi0, hphi1])
            (le_trans (Finset.inf'_le (b := (1 : Fin 2)) _
              (Finset.mem_union_left _ (mem_inNeighbors.2 (Digraph.top_adj _ _))))
              (by norm_num [twoNodeTrace, hphi1]))
      · intro j p
        rw [dfqacProb_pos_iff]
        exact Or.inl (Digraph.top_adj _ _)
      · intro i r
        rw [Fin.sum_univ_two, sum_fin_one_eq (hxi0 0), sum_fin_one_eq (hxi0 1)]
        fin_cases i <;> fin_cases r <;>
          simp [twoNodeTrace, whileLoopSplit, hphi0, hphi1]; norm_num
      · intro i
        rw [Fin.sum_univ_two, sum_fin_one_eq (hxi0 0), sum_fin_one_eq (hxi0 1)]
        fin_cases i <;> simp [twoNodeTrace]
    | succ k =>
      refine ⟨by cases k <;> simp [twoNodeTrace], ?_, ?_, ⟨fun j _ ↦ j, ?_, ?_, ?_⟩⟩
      · intro i r
        refine le_antisymm
          (le_trans (by cases k <;> norm_num [twoNodeTrace]) (Finset.le_sup' (b := i) _
            (Finset.mem_union_right _ (Finset.mem_singleton_self i))))
          (Finset.sup'_le _ _ fun j _ ↦ by
            cases k <;> norm_num [twoNodeTrace])
      · intro i r
        refine le_antisymm
          (Finset.le_inf' _ _ fun j _ ↦ by
            cases k <;> norm_num [twoNodeTrace])
          (le_trans (Finset.inf'_le (b := i) _
            (Finset.mem_union_right _ (Finset.mem_singleton_self i)))
            (by cases k <;> norm_num [twoNodeTrace]))
      · intro j p
        rw [dfqacProb_pos_iff]
        exact Or.inr rfl
      · intro i r
        rw [Fin.sum_univ_two, sum_fin_one_eq (hxiS k 0), sum_fin_one_eq (hxiS k 1)]
        fin_cases i <;> fin_cases r <;> cases k <;>
          simp [twoNodeTrace, whileLoopSplit]
      · intro i
        rw [Fin.sum_univ_two, sum_fin_one_eq (hxiS k 0), sum_fin_one_eq (hxiS k 1)]
        fin_cases i <;> cases k <;> simp [twoNodeTrace]
  refine ⟨hrun, ⟨by simp [twoNodeTrace], by simp [twoNodeTrace],
    fun i r ↦ by simp [twoNodeTrace]⟩, fun i ↦ ?_⟩
  ext r
  simp [twoNodeTrace]

end Papers.arxiv_2604_14861

