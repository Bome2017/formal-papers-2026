module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Loris Arnold, "Uniform Kreiss boundedness
   does not imply strong Cesàro boundedness", arXiv:2609.29679v1,
   https://arxiv.org/abs/2609.29679v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Data.PNat.Basic
public import Papers.arxiv_2609_29679.KreissCesaroDefs
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.LinearAlgebra.Countable
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Lacunary Rationally Independent Angles and Hilbert Direct Sum Operators

This file formalizes two core ingredients in the counterexample construction of Loris Arnold,
*Uniform Kreiss boundedness does not imply strong Cesàro boundedness* (`arXiv:2609.29679`), proved
in Lean with standard Lean axioms:

* **Recursive choice of lacunary, rationally independent angles**: for every `q ∈ (0, 1)` and
  every dimension `d : ℕ`, there exists a strictly decreasing tuple `θ : Fin d → ℝ` in `(0, π / 4)`
  satisfying geometric lacunarity `θ_{j+1} ≤ q θ_j` together with `ℚ`-linear independence of
  `(1, θ_0 / (2π), …, θ_{d-1} / (2π))`. Because the `ℚ`-span of any finite set of real numbers is
  countable while every nonempty open real interval is uncountable, each coordinate can be chosen
  recursively in `(0, q θ_j)`.
* **Block-diagonal operators on `ℓ²`-Hilbert direct sums (`lp G 2`)**: for a family `G : ι → Type*`
  of complex normed or Hilbert spaces and a uniformly norm-bounded operator family
  `T : ∀ i, G i →L[ℂ] G i`, we construct the diagonal bounded linear operator `lpDiagCLM T hT` on
  `lp G 2`, prove separability of countable Hilbert direct sums (including the concrete block sum
  `lp (fun n : ℕ+ ↦ EuclideanSpace ℂ (Fin (2 * (n : ℕ)))) 2`), establish algebraic functoriality,
  exact operator norm bounds, isometric coordinate inclusions `lpSingleCLM`, mutual block
  orthogonality, and connect rotated and unimodular Cesàro means on `lp G 2` directly to their
  coordinate blocks.

## Main declarations

* `Papers.«arxiv-2609.29679».exists_lacunaryIndepAngles`: existence of `θ : Fin d → ℝ` in
  `(0, π / 4)` that is strictly decreasing, `q`-lacunary, and `ℚ`-linearly independent modulo `2π`.
* `Papers.«arxiv-2609.29679».lacunaryIndepAngles` and
  `Papers.«arxiv-2609.29679».lacunaryIndepAngles_spec`: named angle family and its joint
  specification for `0 < q < 1`, together with telescoping variation bounds on unit-circle phases.
* `Papers.«arxiv-2609.29679».separableSpace_lp_two`,
  `Papers.«arxiv-2609.29679».separableSpace_lp_euclideanEven`, and
  `Papers.«arxiv-2609.29679».nontrivial_lp_euclideanEven`: separability of countable `ℓ²` sums
  and separability/nontriviality of `lp (fun n : ℕ+ ↦ EuclideanSpace ℂ (Fin (2 * (n : ℕ)))) 2`.
* `Papers.«arxiv-2609.29679».lpDiagCLM`: block-diagonal continuous linear operator on `lp G 2` for
  a uniformly bounded family `T : ∀ i, G i →L[ℂ] G i`, with `norm_lpDiagCLM_le`,
  `norm_block_le_norm_lpDiagCLM`, and `norm_lpDiagCLM_eq_ciSup`.
* `Papers.«arxiv-2609.29679».lpSingleCLM` and
  `Papers.«arxiv-2609.29679».lpDiagCLM_comp_lpSingleCLM`: isometric coordinate inclusion
  `G i →L[ℂ] lp G 2` and its intertwining relation with `lpDiagCLM`.
* `Papers.«arxiv-2609.29679».rotatedCesaroMean_lpDiagCLM_apply`,
  `Papers.«arxiv-2609.29679».norm_rotatedCesaroMean_lpDiagCLM_le`,
  `Papers.«arxiv-2609.29679».isUniformlyKreissBounded_lpDiagCLM`, and
  `Papers.«arxiv-2609.29679».isUniformlyKreissBounded_lpDiagCLM_iff`: blockwise characterization of
  uniform Kreiss boundedness on `lp G 2`.
* `Papers.«arxiv-2609.29679».unimodularCesaroMean_lpDiagCLM_apply`,
  `Papers.«arxiv-2609.29679».norm_unimodularCesaroMean_block_le`,
  `Papers.«arxiv-2609.29679».isStronglyCesaroBounded_lpDiagCLM_iff`, and
  `Papers.«arxiv-2609.29679».not_isStronglyCesaroBounded_lpDiagCLM`: blockwise lower bounds and
  characterization of strong Cesàro boundedness on `lp G 2`.

## Source correspondence

* `\label{eq:theta-lacunarity}`, `\label{eq:rational-independence}`:
  `Papers.«arxiv-2609.29679».exists_lacunaryIndepAngles`,
  `Papers.«arxiv-2609.29679».lacunaryIndepAngles`,
  `Papers.«arxiv-2609.29679».lacunaryIndepAngles_spec`,
  `Papers.«arxiv-2609.29679».sum_norm_circleExp_lacunaryIndepAngles_sub_le`.
* Direct-sum operator construction `H := (⨁_{n ≥ 1} H_n)_{ℓ²}` and `T := ⨁_{n ≥ 1} T_n`, uniform
  Kreiss boundedness transfer, and block restriction `‖Ã_n‖ ≥ ‖A_n‖` in the proof of
  `\label{thm:main}`:
  `Papers.«arxiv-2609.29679».separableSpace_lp_euclideanEven`,
  `Papers.«arxiv-2609.29679».lpDiagCLM`,
  `Papers.«arxiv-2609.29679».lpSingleCLM`,
  `Papers.«arxiv-2609.29679».isUniformlyKreissBounded_lpDiagCLM`,
  `Papers.«arxiv-2609.29679».norm_unimodularCesaroMean_block_le`,
  `Papers.«arxiv-2609.29679».not_isStronglyCesaroBounded_lpDiagCLM`.
-/

public section

namespace Papers.arxiv_2609_29679

/-! ### Recursive choice of lacunary, rationally independent angles -/

/-- A tuple `f : Fin d → ℝ` satisfying `f (j + 1) < f j` at all adjacent indices is strictly
decreasing. -/
private lemma strictAnti_fin_of_succ_lt {d : ℕ} {f : Fin d → ℝ}
    (h : ∀ (j : ℕ) (hj : j + 1 < d), f ⟨j + 1, hj⟩ < f ⟨j, Nat.lt_of_succ_lt hj⟩) :
    StrictAnti f := by
  intro a b hab
  obtain ⟨k, hk⟩ : ∃ k : ℕ, b.1 = a.1 + (k + 1) :=
    ⟨b.1 - a.1 - 1, by omega⟩
  have hstep : ∀ (m : ℕ) (hm : a.1 + (m + 1) < d),
      f ⟨a.1 + (m + 1), hm⟩ < f a := by
    intro m
    induction m with
    | zero =>
      intro hm
      have ha : (⟨a.1, Nat.lt_of_succ_lt hm⟩ : Fin d) = a := Fin.ext rfl
      simpa [ha] using h a.1 hm
    | succ m ih =>
      intro hm
      have hm' : a.1 + (m + 1) < d := by omega
      have h1 : f ⟨a.1 + (m + 1) + 1, hm⟩ < f ⟨a.1 + (m + 1), hm'⟩ := h (a.1 + (m + 1)) hm
      exact h1.trans (ih hm')
  have hb : b = ⟨a.1 + (k + 1), hk ▸ b.2⟩ := Fin.ext hk
  rw [hb]
  exact hstep k (hk ▸ b.2)

/-- Every nonempty open interval `(0, U)` in `ℝ` contains a point outside the `ℚ`-span of any
finite family `w : Fin m → ℝ`. -/
private lemma exists_mem_Ioo_notMem_span_rat {m : ℕ} (w : Fin m → ℝ) {U : ℝ} (hU : 0 < U) :
    ∃ y : ℝ, (0 < y ∧ y < U) ∧ y ∉ Submodule.span ℚ (Set.range w) := by
  have hS_count : (Submodule.span ℚ (Set.range w) : Set ℝ).Countable :=
    Set.countable_coe_iff.mpr
      (inferInstanceAs (Countable (Submodule.span ℚ (Set.range w))))
  have hI_not_count : ¬ (Set.Ioo (0 : ℝ) U).Countable := by
    rw [Cardinal.Real.Ioo_countable_iff]
    linarith
  have hnot_sub : ¬ Set.Ioo (0 : ℝ) U ⊆ (Submodule.span ℚ (Set.range w) : Set ℝ) :=
    fun hsub ↦ hI_not_count (hS_count.mono hsub)
  obtain ⟨y, hyI, hyS⟩ := Set.not_subset.mp hnot_sub
  exact ⟨y, hyI, hyS⟩

/-- Compatibility between `Fin.cons` at `0` and `Fin.snoc` at the end when dividing by `2π`. -/
private lemma fin_cons_div_snoc_eq {d : ℕ} (θ : Fin d → ℝ) (θ_next : ℝ) :
    Fin.cons (1 : ℝ)
        (fun j : Fin (d + 1) ↦ Fin.snoc (α := fun _ ↦ ℝ) θ θ_next j / (2 * Real.pi)) =
      Fin.snoc (α := fun _ ↦ ℝ)
        (Fin.cons (1 : ℝ) (fun j : Fin d ↦ θ j / (2 * Real.pi)))
        (θ_next / (2 * Real.pi)) := by
  ext k
  refine Fin.cases ?_ (fun j ↦ ?_) k
  · have h0 : (0 : Fin (d + 1 + 1)) = (0 : Fin (d + 1)).castSucc := rfl
    rw [Fin.cons_zero, h0, Fin.snoc_castSucc, Fin.cons_zero]
  · rw [Fin.cons_succ]
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · have hlast : (Fin.last d).succ = Fin.last (d + 1) := rfl
      rw [Fin.snoc_last, hlast, Fin.snoc_last]
    · have hcast : (i.castSucc).succ = (i.succ).castSucc := rfl
      rw [Fin.snoc_castSucc, hcast, Fin.snoc_castSucc, Fin.cons_succ]

/-- Recursive extension step for lacunary, `ℚ`-linearly independent angles in `(0, π / 4)`. -/
private lemma exists_snoc_lacunaryIndepAngles {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {d : ℕ}
    {θ : Fin d → ℝ} (hpos : ∀ j : Fin d, 0 < θ j) (hlt : ∀ j : Fin d, θ j < Real.pi / 4)
    (hlac : ∀ (j : ℕ) (hj : j + 1 < d), θ ⟨j + 1, hj⟩ ≤ q * θ ⟨j, Nat.lt_of_succ_lt hj⟩)
    (hindep : LinearIndependent ℚ (Fin.cons (1 : ℝ) (fun j : Fin d ↦ θ j / (2 * Real.pi)))) :
    ∃ θ_next : ℝ,
      (∀ j : Fin (d + 1), 0 < Fin.snoc (α := fun _ ↦ ℝ) θ θ_next j) ∧
      StrictAnti (Fin.snoc (α := fun _ ↦ ℝ) θ θ_next) ∧
      (∀ j : Fin (d + 1), Fin.snoc (α := fun _ ↦ ℝ) θ θ_next j < Real.pi / 4) ∧
      (∀ (j : ℕ) (hj : j + 1 < d + 1),
        Fin.snoc (α := fun _ ↦ ℝ) θ θ_next ⟨j + 1, hj⟩ ≤
          q * Fin.snoc (α := fun _ ↦ ℝ) θ θ_next ⟨j, Nat.lt_of_succ_lt hj⟩) ∧
      LinearIndependent ℚ
        (Fin.cons (1 : ℝ) (fun j : Fin (d + 1) ↦
          Fin.snoc (α := fun _ ↦ ℝ) θ θ_next j / (2 * Real.pi))) := by
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have h2pi_ne : 2 * Real.pi ≠ 0 := h2pi_pos.ne'
  let U : ℝ := if hd : 0 < d then q * θ ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ else Real.pi / 4
  have hU_pos : 0 < U := by
    dsimp [U]
    split_ifs with hd
    · exact mul_pos hq0 (hpos ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩)
    · exact div_pos Real.pi_pos (by norm_num)
  have hU_le : U ≤ Real.pi / 4 := by
    dsimp [U]
    split_ifs with hd
    · let idx : Fin d := ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩
      have h1 : q * θ idx < 1 * θ idx := mul_lt_mul_of_pos_right hq1 (hpos idx)
      linarith [hlt idx]
    · exact le_rfl
  let w : Fin (d + 1) → ℝ := Fin.cons (1 : ℝ) (fun j : Fin d ↦ θ j / (2 * Real.pi))
  obtain ⟨y, ⟨hy0, hyU⟩, hy_span⟩ :=
    exists_mem_Ioo_notMem_span_rat w (div_pos hU_pos h2pi_pos)
  let θ_next : ℝ := 2 * Real.pi * y
  have hθ_next_pos : 0 < θ_next := mul_pos h2pi_pos hy0
  have hθ_next_lt_U : θ_next < U := by
    dsimp [θ_next]
    rwa [lt_div_iff₀' h2pi_pos] at hyU
  have hθ_next_div : θ_next / (2 * Real.pi) = y := mul_div_cancel_left₀ y h2pi_ne
  let θ' : Fin (d + 1) → ℝ := Fin.snoc (α := fun _ ↦ ℝ) θ θ_next
  have hpos' : ∀ j : Fin (d + 1), 0 < θ' j := by
    intro j
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · simpa [θ'] using hθ_next_pos
    · simpa [θ'] using hpos i
  have hlt' : ∀ j : Fin (d + 1), θ' j < Real.pi / 4 := by
    intro j
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · simpa [θ'] using hθ_next_lt_U.trans_le hU_le
    · simpa [θ'] using hlt i
  have hlac' : ∀ (j : ℕ) (hj : j + 1 < d + 1),
      θ' ⟨j + 1, hj⟩ ≤ q * θ' ⟨j, Nat.lt_of_succ_lt hj⟩ := by
    intro j hj
    change Fin.snoc (α := fun _ ↦ ℝ) θ θ_next ⟨j + 1, hj⟩ ≤
      q * Fin.snoc (α := fun _ ↦ ℝ) θ θ_next ⟨j, Nat.lt_of_succ_lt hj⟩
    by_cases hj1 : j + 1 < d
    · have hc1 : (⟨j + 1, hj⟩ : Fin (d + 1)) = (⟨j + 1, hj1⟩ : Fin d).castSucc := rfl
      have hc0 : (⟨j, Nat.lt_of_succ_lt hj⟩ : Fin (d + 1)) =
          (⟨j, Nat.lt_of_succ_lt hj1⟩ : Fin d).castSucc := rfl
      rw [hc1, hc0, Fin.snoc_castSucc, Fin.snoc_castSucc]
      exact hlac j hj1
    · have hjeq : j + 1 = d := by omega
      have hd : 0 < d := by omega
      have hsub : j = d - 1 := by omega
      have hc1 : (⟨j + 1, hj⟩ : Fin (d + 1)) = Fin.last d := Fin.ext hjeq
      have hc0 : (⟨j, Nat.lt_of_succ_lt hj⟩ : Fin (d + 1)) =
          (⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ : Fin d).castSucc := Fin.ext hsub
      rw [hc1, hc0, Fin.snoc_last, Fin.snoc_castSucc]
      have hU_eq : U = q * θ ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ := by
        dsimp [U]
        split_ifs
        rfl
      exact (hU_eq ▸ hθ_next_lt_U).le
  have hanti' : StrictAnti θ' := by
    refine strictAnti_fin_of_succ_lt fun j hj ↦ ?_
    have hle := hlac' j hj
    have hj_pos := hpos' ⟨j, Nat.lt_of_succ_lt hj⟩
    have hq_lt : q * θ' ⟨j, Nat.lt_of_succ_lt hj⟩ < 1 * θ' ⟨j, Nat.lt_of_succ_lt hj⟩ :=
      mul_lt_mul_of_pos_right hq1 hj_pos
    linarith
  have hindep' :
      LinearIndependent ℚ (Fin.cons (1 : ℝ) (fun j : Fin (d + 1) ↦ θ' j / (2 * Real.pi))) := by
    change LinearIndependent ℚ
      (Fin.cons (1 : ℝ)
        (fun j : Fin (d + 1) ↦ Fin.snoc (α := fun _ ↦ ℝ) θ θ_next j / (2 * Real.pi)))
    rw [fin_cons_div_snoc_eq, hθ_next_div]
    exact hindep.finSnoc hy_span
  exact ⟨θ_next, hpos', hanti', hlt', hlac', hindep'⟩

/-- **Existence of lacunary, rationally independent angles**: for any `q ∈ (0, 1)` and `d : ℕ`,
there exists a strictly decreasing family `θ : Fin d → ℝ` in `(0, π / 4)` satisfying
`θ (j + 1) ≤ q * θ j` and `ℚ`-linear independence of `(1, θ 0 / (2π), …, θ (d - 1) / (2π))`. -/
theorem exists_lacunaryIndepAngles {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (d : ℕ) :
    ∃ θ : Fin d → ℝ,
      (∀ j : Fin d, 0 < θ j) ∧
      StrictAnti θ ∧
      (∀ j : Fin d, θ j < Real.pi / 4) ∧
      (∀ (j : ℕ) (hj : j + 1 < d), θ ⟨j + 1, hj⟩ ≤ q * θ ⟨j, Nat.lt_of_succ_lt hj⟩) ∧
      LinearIndependent ℚ (Fin.cons (1 : ℝ) (fun j : Fin d ↦ θ j / (2 * Real.pi))) := by
  induction d with
  | zero =>
    refine ⟨Fin.elim0, fun j ↦ j.elim0, fun j ↦ j.elim0, fun j ↦ j.elim0,
      fun _ hj ↦ by omega, ?_⟩
    rw [linearIndependent_finCons]
    simp
  | succ d ih =>
    obtain ⟨θ, hpos, _, hlt, hlac, hindep⟩ := ih
    obtain ⟨θ_next, hpos', hanti', hlt', hlac', hindep'⟩ :=
      exists_snoc_lacunaryIndepAngles hq0 hq1 hpos hlt hlac hindep
    exact ⟨Fin.snoc (α := fun _ ↦ ℝ) θ θ_next, hpos', hanti', hlt', hlac', hindep'⟩

/-- Chosen family of `d` angles in `(0, π / 4)` satisfying `q`-lacunarity and `ℚ`-linear
independence modulo `2π` when `0 < q < 1` (and equal to `0` outside `(0, 1)`). -/
noncomputable def lacunaryIndepAngles (q : ℝ) (d : ℕ) : Fin d → ℝ :=
  if hq : 0 < q ∧ q < 1 then (exists_lacunaryIndepAngles hq.1 hq.2 d).choose else 0

theorem lacunaryIndepAngles_def (q : ℝ) (d : ℕ) :
    lacunaryIndepAngles q d =
      if hq : 0 < q ∧ q < 1 then (exists_lacunaryIndepAngles hq.1 hq.2 d).choose else 0 := by
  rfl

@[simp, grind =]
theorem lacunaryIndepAngles_of_not_mem_Ioo {q : ℝ} (hq : ¬ (0 < q ∧ q < 1)) (d : ℕ) :
    lacunaryIndepAngles q d = 0 := by
  rw [lacunaryIndepAngles_def]
  split_ifs
  rfl

/-- Joint specification of `lacunaryIndepAngles q d` for `0 < q < 1`: positivity, strict
monotonicity, upper bound `π / 4`, `q`-lacunarity, and `ℚ`-linear independence modulo `2π`. -/
theorem lacunaryIndepAngles_spec {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (d : ℕ) :
    (∀ j : Fin d, 0 < lacunaryIndepAngles q d j) ∧
      StrictAnti (lacunaryIndepAngles q d) ∧
      (∀ j : Fin d, lacunaryIndepAngles q d j < Real.pi / 4) ∧
      (∀ (j : ℕ) (hj : j + 1 < d),
        lacunaryIndepAngles q d ⟨j + 1, hj⟩ ≤
          q * lacunaryIndepAngles q d ⟨j, Nat.lt_of_succ_lt hj⟩) ∧
      LinearIndependent ℚ
        (Fin.cons (1 : ℝ) (fun j : Fin d ↦ lacunaryIndepAngles q d j / (2 * Real.pi))) := by
  have hq : 0 < q ∧ q < 1 := ⟨hq0, hq1⟩
  have heq : lacunaryIndepAngles q d = (exists_lacunaryIndepAngles hq.1 hq.2 d).choose := by
    rw [lacunaryIndepAngles_def]
    split_ifs
    rfl
  rw [heq]
  exact (exists_lacunaryIndepAngles hq.1 hq.2 d).choose_spec

/-- Every angle in `lacunaryIndepAngles q d` (for `0 < q < 1`) is strictly positive. -/
theorem lacunaryIndepAngles_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (d : ℕ) (j : Fin d) :
    0 < lacunaryIndepAngles q d j :=
  (lacunaryIndepAngles_spec hq0 hq1 d).1 j

/-- The tuple `lacunaryIndepAngles q d` (for `0 < q < 1`) is strictly decreasing. -/
theorem strictAnti_lacunaryIndepAngles {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (d : ℕ) :
    StrictAnti (lacunaryIndepAngles q d) :=
  (lacunaryIndepAngles_spec hq0 hq1 d).2.1

/-- The tuple `lacunaryIndepAngles q d` (for `0 < q < 1`) has pairwise distinct entries. -/
theorem lacunaryIndepAngles_injective {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (d : ℕ) :
    Function.Injective (lacunaryIndepAngles q d) :=
  (strictAnti_lacunaryIndepAngles hq0 hq1 d).injective

/-- Every angle in `lacunaryIndepAngles q d` (for `0 < q < 1`) is strictly bounded by `π / 4`. -/
theorem lacunaryIndepAngles_lt_pi_div_four {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (d : ℕ)
    (j : Fin d) : lacunaryIndepAngles q d j < Real.pi / 4 :=
  (lacunaryIndepAngles_spec hq0 hq1 d).2.2.1 j

/-- Adjacent entries of `lacunaryIndepAngles q d` (for `0 < q < 1`) satisfy geometric lacunarity
`θ (j + 1) ≤ q * θ j`. -/
theorem lacunaryIndepAngles_succ_le {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (d : ℕ)
    (j : ℕ) (hj : j + 1 < d) :
    lacunaryIndepAngles q d ⟨j + 1, hj⟩ ≤
      q * lacunaryIndepAngles q d ⟨j, Nat.lt_of_succ_lt hj⟩ :=
  (lacunaryIndepAngles_spec hq0 hq1 d).2.2.2.1 j hj

/-- For `0 < q < 1`, the family `(1, θ_0 / (2π), …, θ_{d-1} / (2π))` formed from
`lacunaryIndepAngles q d` is linearly independent over `ℚ`. -/
theorem linearIndependent_lacunaryIndepAngles {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (d : ℕ) :
    LinearIndependent ℚ
      (Fin.cons (1 : ℝ) (fun j : Fin d ↦ lacunaryIndepAngles q d j / (2 * Real.pi))) :=
  (lacunaryIndepAngles_spec hq0 hq1 d).2.2.2.2

/-- No entry of `lacunaryIndepAngles q d` (for `0 < q < 1`) is a rational multiple of `2π`. -/
theorem lacunaryIndepAngles_ne_rat_mul_two_pi {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (d : ℕ)
    (j : Fin d) (r : ℚ) :
    lacunaryIndepAngles q d j ≠ (r : ℝ) * (2 * Real.pi) := by
  intro heq
  have hindep := linearIndependent_lacunaryIndepAngles hq0 hq1 d
  have h2pi_ne : 2 * Real.pi ≠ 0 := (by positivity : 0 < 2 * Real.pi).ne'
  have hdiv : lacunaryIndepAngles q d j / (2 * Real.pi) = (r : ℝ) := by
    rw [heq, mul_div_cancel_right₀ _ h2pi_ne]
  let w : Fin (d + 1) → ℝ :=
    Fin.cons (1 : ℝ) (fun i : Fin d ↦ lacunaryIndepAngles q d i / (2 * Real.pi))
  have hrel : (-r) • w 0 + (1 : ℚ) • w j.succ = 0 := by
    simp [w, hdiv, Rat.smul_def]
  have hne : (0 : Fin (d + 1)) ≠ j.succ := (Fin.succ_ne_zero j).symm
  have h := linearIndependent_iff'.mp hindep ({0, j.succ} : Finset (Fin (d + 1)))
    (fun i ↦ if i = 0 then -r else 1)
  rw [Finset.sum_pair hne] at h
  simp only [↓reduceIte, hne.symm] at h
  have h1 := h hrel j.succ (by simp)
  simp [hne.symm] at h1

private lemma norm_circleExp_sub_le (s t : ℝ) :
    ‖(Circle.exp s : ℂ) - (Circle.exp t : ℂ)‖ ≤ |s - t| := by
  have harg : (t : ℂ) * Complex.I + Complex.I * ((s - t : ℝ) : ℂ) = (s : ℂ) * Complex.I := by
    rw [Complex.ofReal_sub]
    ring
  have hexp : Complex.exp ((s : ℂ) * Complex.I) - Complex.exp ((t : ℂ) * Complex.I) =
      Complex.exp ((t : ℂ) * Complex.I) *
        (Complex.exp (Complex.I * ((s - t : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add, harg]
  rw [Circle.coe_exp, Circle.coe_exp, hexp, norm_mul, ← Circle.coe_exp, Circle.norm_coe, one_mul]
  simpa only [Real.norm_eq_abs] using Real.norm_exp_I_mul_ofReal_sub_one_le (x := s - t)

/-- Telescoping total variation bound for unit-circle phases along `lacunaryIndepAngles q d`:
`∑_{j = 0}^{d - 2} ‖e^{i θ_j} - e^{i θ_{j+1}}‖ ≤ π / 4`. -/
theorem sum_norm_circleExp_lacunaryIndepAngles_sub_le {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (d : ℕ) :
    ∑ j : Fin (d - 1),
      ‖(Circle.exp (lacunaryIndepAngles q d ⟨j.1, by omega⟩) : ℂ) -
        (Circle.exp (lacunaryIndepAngles q d ⟨j.1 + 1, by omega⟩) : ℂ)‖ ≤
      Real.pi / 4 := by
  rcases d with _ | _ | m
  · simpa using (by positivity : (0 : ℝ) ≤ Real.pi / 4)
  · simpa using (by positivity : (0 : ℝ) ≤ Real.pi / 4)
  · let θ := lacunaryIndepAngles q (m + 2)
    have hanti := strictAnti_lacunaryIndepAngles hq0 hq1 (m + 2)
    have hpos := lacunaryIndepAngles_pos hq0 hq1 (m + 2)
    have hlt := lacunaryIndepAngles_lt_pi_div_four hq0 hq1 (m + 2)
    let g : ℕ → ℝ := fun k ↦ if hk : k < m + 2 then θ ⟨k, hk⟩ else 0
    have hle :
        ∑ j : Fin (m + 1),
            ‖(Circle.exp (θ ⟨j.1, by omega⟩) : ℂ) -
              (Circle.exp (θ ⟨j.1 + 1, by omega⟩) : ℂ)‖ ≤
          ∑ j : Fin (m + 1), (g j.1 - g (j.1 + 1)) := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hj0 : j.1 < m + 2 := by omega
      have hj1 : j.1 + 1 < m + 2 := by omega
      have hg0 : g j.1 = θ ⟨j.1, hj0⟩ := by dsimp [g]; split_ifs; rfl
      have hg1 : g (j.1 + 1) = θ ⟨j.1 + 1, hj1⟩ := by dsimp [g]; split_ifs; rfl
      have hgt : θ ⟨j.1 + 1, hj1⟩ < θ ⟨j.1, hj0⟩ :=
        hanti (show (⟨j.1, hj0⟩ : Fin (m + 2)) < ⟨j.1 + 1, hj1⟩ from Nat.lt_succ_self j.1)
      calc
        ‖(Circle.exp (θ ⟨j.1, hj0⟩) : ℂ) - (Circle.exp (θ ⟨j.1 + 1, hj1⟩) : ℂ)‖
            ≤ |θ ⟨j.1, hj0⟩ - θ ⟨j.1 + 1, hj1⟩| := norm_circleExp_sub_le _ _
        _ = θ ⟨j.1, hj0⟩ - θ ⟨j.1 + 1, hj1⟩ := abs_of_pos (sub_pos.mpr hgt)
        _ = g j.1 - g (j.1 + 1) := by rw [hg0, hg1]
    have htel : ∑ j : Fin (m + 1), (g j.1 - g (j.1 + 1)) =
        θ ⟨0, by omega⟩ - θ ⟨m + 1, by omega⟩ := by
      rw [Fin.sum_univ_eq_sum_range (fun k ↦ g k - g (k + 1)) (m + 1),
        Finset.sum_range_sub' g (m + 1)]
      have hm1_bound : m + 1 < m + 2 := by omega
      have h0 : g 0 = θ ⟨0, by omega⟩ := rfl
      have hm1 : g (m + 1) = θ ⟨m + 1, hm1_bound⟩ := by dsimp [g]; split_ifs; rfl
      rw [h0, hm1]
    have h0_lt : θ ⟨0, by omega⟩ < Real.pi / 4 := hlt ⟨0, by omega⟩
    have hm1_pos : 0 < θ ⟨m + 1, by omega⟩ := hpos ⟨m + 1, by omega⟩
    exact hle.trans (by linarith)

/-! ### Separability of `ℓ²`-Hilbert direct sums -/

/-- Countable `ℓ²`-direct sums of separable normed spaces are separable. -/
theorem separableSpace_lp_two {ι : Type*} {G : ι → Type*} [Countable ι]
    [∀ i, NormedAddCommGroup (G i)] [∀ i, TopologicalSpace.SeparableSpace (G i)] :
    TopologicalSpace.SeparableSpace (lp G 2) :=
  lp.separableSpace ENNReal.ofNat_ne_top

/-- Separability of the complex `ℓ²`-Hilbert direct sum
`lp (fun n : ℕ+ ↦ EuclideanSpace ℂ (Fin (2 * (n : ℕ)))) 2` of the finite-dimensional blocks
`ℂ^{2n}` used in the counterexample construction. -/
theorem separableSpace_lp_euclideanEven :
    TopologicalSpace.SeparableSpace
      (lp (fun n : ℕ+ ↦ EuclideanSpace ℂ (Fin (2 * (n : ℕ)))) 2) :=
  separableSpace_lp_two

/-- Nontriviality of the complex `ℓ²`-Hilbert direct sum
`lp (fun n : ℕ+ ↦ EuclideanSpace ℂ (Fin (2 * (n : ℕ)))) 2`. -/
theorem nontrivial_lp_euclideanEven :
    Nontrivial (lp (fun n : ℕ+ ↦ EuclideanSpace ℂ (Fin (2 * (n : ℕ)))) 2) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : EuclideanSpace ℂ (Fin (2 * ((1 : ℕ+) : ℕ))))
  refine ⟨0, lp.single 2 (1 : ℕ+) v, fun h ↦ hv ?_⟩
  have h1 := congrArg (fun f ↦ f (1 : ℕ+)) h.symm
  rwa [lp.single_apply_self, lp.coeFn_zero, Pi.zero_apply] at h1

/-! ### Block-diagonal operators and coordinate inclusions on `lp G 2` -/

section BlockDiagonal

variable {ι : Type*} {G : ι → Type*}
  [∀ i, NormedAddCommGroup (G i)] [∀ i, NormedSpace ℂ (G i)]

/-- Coordinatewise application of a uniformly norm-bounded family `T : ∀ i, G i →L[ℂ] G i` maps
`lp G 2` into `Memℓp · 2`. -/
theorem memℓp_two_of_exists_norm_le (T : ∀ i, G i →L[ℂ] G i)
    (hT : ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ‖T i‖ ≤ C) (f : lp G 2) :
    Memℓp (fun i ↦ T i (f i)) 2 := by
  obtain ⟨C, _, hTC⟩ := hT
  refine Memℓp.mono ((lp.memℓp f).norm.const_smul C) fun i ↦ ?_
  calc
    ‖T i (f i)‖ ≤ ‖T i‖ * ‖f i‖ := (T i).le_opNorm (f i)
    _ ≤ C * ‖f i‖ := mul_le_mul_of_nonneg_right (hTC i) (norm_nonneg (f i))

private lemma norm_mk_apply_le {T : ∀ i, G i →L[ℂ] G i} {C : ℝ} (hC0 : 0 ≤ C)
    (hTC : ∀ i, ‖T i‖ ≤ C) (hT : ∃ B : ℝ, 0 ≤ B ∧ ∀ i, ‖T i‖ ≤ B) (f : lp G 2) :
    ‖(⟨fun i ↦ T i (f i), memℓp_two_of_exists_norm_le T hT f⟩ : lp G 2)‖ ≤ C * ‖f‖ := by
  let g : lp G 2 := ⟨fun i ↦ T i (f i), memℓp_two_of_exists_norm_le T hT f⟩
  have hle : ‖g‖ ≤ ‖C • lp.toNorm f‖ := by
    refine lp.norm_mono (by norm_num) fun i ↦ ?_
    change ‖T i (f i)‖ ≤ ‖C * ‖f i‖‖
    rw [Real.norm_of_nonneg (mul_nonneg hC0 (norm_nonneg (f i)))]
    exact ((T i).le_opNorm (f i)).trans
      (mul_le_mul_of_nonneg_right (hTC i) (norm_nonneg (f i)))
  calc
    ‖g‖ ≤ ‖C • lp.toNorm f‖ := hle
    _ = ‖C‖ * ‖lp.toNorm f‖ := norm_smul C (lp.toNorm f)
    _ = C * ‖f‖ := by rw [Real.norm_of_nonneg hC0, lp.norm_toNorm]

/-- The block-diagonal bounded linear operator `f ↦ (i ↦ T i (f i))` on the `ℓ²`-direct sum
`lp G 2` induced by a uniformly bounded family `T : ∀ i, G i →L[ℂ] G i`. -/
noncomputable def lpDiagCLM (T : ∀ i, G i →L[ℂ] G i)
    (hT : ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ‖T i‖ ≤ C) : lp G 2 →L[ℂ] lp G 2 :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨fun i ↦ T i (f i), memℓp_two_of_exists_norm_le T hT f⟩
      map_add' := fun f g ↦ by ext i; exact (T i).map_add (f i) (g i)
      map_smul' := fun c f ↦ by ext i; exact (T i).map_smul c (f i) }
    hT.choose
    (fun f ↦ norm_mk_apply_le hT.choose_spec.1 hT.choose_spec.2 hT f)

theorem lpDiagCLM_def (T : ∀ i, G i →L[ℂ] G i)
    (hT : ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ‖T i‖ ≤ C) (f : lp G 2) :
    lpDiagCLM T hT f = ⟨fun i ↦ T i (f i), memℓp_two_of_exists_norm_le T hT f⟩ := by
  rfl

@[simp, grind =]
theorem lpDiagCLM_apply (T : ∀ i, G i →L[ℂ] G i)
    (hT : ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ‖T i‖ ≤ C) (f : lp G 2) (i : ι) :
    lpDiagCLM T hT f i = T i (f i) := by
  rfl

/-- `lpDiagCLM` depends only on the operator family `T`, not on the boundedness witness `hT`. -/
theorem lpDiagCLM_congr {T S : ∀ i, G i →L[ℂ] G i}
    (hT : ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ‖T i‖ ≤ C) (hS : ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ‖S i‖ ≤ C)
    (hTS : ∀ i, T i = S i) :
    lpDiagCLM T hT = lpDiagCLM S hS := by
  ext f i
  simp [hTS i]

/-- Pointwise vector-norm bound `‖lpDiagCLM T hT f‖ ≤ C * ‖f‖` under `∀ i, ‖T i‖ ≤ C` (`0 ≤ C`). -/
theorem norm_lpDiagCLM_apply_le (T : ∀ i, G i →L[ℂ] G i)
    (hT : ∃ B : ℝ, 0 ≤ B ∧ ∀ i, ‖T i‖ ≤ B) {C : ℝ} (hC0 : 0 ≤ C) (hTC : ∀ i, ‖T i‖ ≤ C)
    (f : lp G 2) :
    ‖lpDiagCLM T hT f‖ ≤ C * ‖f‖ :=
  norm_mk_apply_le hC0 hTC hT f

/-- Squared `ℓ²`-norm bound `∑' i, ‖T i (f i)‖ ^ 2 ≤ C ^ 2 * ∑' i, ‖f i‖ ^ 2` for a uniformly
bounded operator family on `lp G 2`. -/
theorem tsum_norm_sq_lpDiagCLM_le (T : ∀ i, G i →L[ℂ] G i)
    (hT : ∃ B : ℝ, 0 ≤ B ∧ ∀ i, ‖T i‖ ≤ B) {C : ℝ} (hC0 : 0 ≤ C) (hTC : ∀ i, ‖T i‖ ≤ C)
    (f : lp G 2) :
    ∑' i, ‖T i (f i)‖ ^ 2 ≤ C ^ 2 * ∑' i, ‖f i‖ ^ 2 := by
  have hp : 0 < (2 : ENNReal).toReal := by simp
  have h1 : ∑' i, ‖T i (f i)‖ ^ 2 = ‖lpDiagCLM T hT f‖ ^ 2 := by
    simpa [Real.rpow_two] using (lp.norm_rpow_eq_tsum hp (lpDiagCLM T hT f)).symm
  have h2 : ∑' i, ‖f i‖ ^ 2 = ‖f‖ ^ 2 := by
    simpa [Real.rpow_two] using (lp.norm_rpow_eq_tsum hp f).symm
  rw [h1, h2, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_lpDiagCLM_apply_le T hT hC0 hTC f) 2

/-- Upper bound `‖lpDiagCLM T hT‖ ≤ C` on the operator norm of a block-diagonal operator whenever
`0 ≤ C` and `∀ i, ‖T i‖ ≤ C`. -/
theorem norm_lpDiagCLM_le (T : ∀ i, G i →L[ℂ] G i)
    (hT : ∃ B : ℝ, 0 ≤ B ∧ ∀ i, ‖T i‖ ≤ B) {C : ℝ} (hC0 : 0 ≤ C) (hTC : ∀ i, ‖T i‖ ≤ C) :
    ‖lpDiagCLM T hT‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ hC0 (norm_lpDiagCLM_apply_le T hT hC0 hTC)

/-- Uniform boundedness of the pointwise sum of two uniformly bounded operator families. -/
theorem exists_norm_add_le {T S : ∀ i, G i →L[ℂ] G i}
    (hT : ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ‖T i‖ ≤ C) (hS : ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ‖S i‖ ≤ C) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ‖T i + S i‖ ≤ C := by
  obtain ⟨CT, hCT0, hCT⟩ := hT
  obtain ⟨CS, hCS0, hCS⟩ := hS
  exact ⟨CT + CS, add_nonneg hCT0 hCS0,
    fun i ↦ (norm_add_le _ _).trans (add_le_add (hCT i) (hCS i))⟩

/-- Uniform boundedness of a scalar multiple of a uniformly bounded operator family. -/
theorem exists_norm_smul_le (c : ℂ) {T : ∀ i, G i →L[ℂ] G i}
    (hT : ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ‖T i‖ ≤ C) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ‖c • T i‖ ≤ C := by
  obtain ⟨CT, hCT0, hCT⟩ := hT
  refine ⟨‖c‖ * CT, mul_nonneg (norm_nonneg c) hCT0, fun i ↦ ?_⟩
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (hCT i) (norm_nonneg c)

/-- Uniform boundedness of the coordinatewise composition of two uniformly bounded families. -/
theorem exists_norm_comp_le {T S : ∀ i, G i →L[ℂ] G i}
    (hT : ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ‖T i‖ ≤ C) (hS : ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ‖S i‖ ≤ C) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ‖(T i).comp (S i)‖ ≤ C := by
  obtain ⟨CT, hCT0, hCT⟩ := hT
  obtain ⟨CS, hCS0, hCS⟩ := hS
  refine ⟨CT * CS, mul_nonneg hCT0 hCS0, fun i ↦ ?_⟩
  exact ((T i).opNorm_comp_le (S i)).trans (mul_le_mul (hCT i) (hCS i) (norm_nonneg _) hCT0)

/-- Uniform boundedness of the `k`-th operator power of a uniformly bounded family. -/
theorem exists_norm_pow_le {T : ∀ i, G i →L[ℂ] G i}
    (hT : ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ‖T i‖ ≤ C) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ‖(T i) ^ k‖ ≤ C := by
  obtain ⟨C, hC0, hTC⟩ := hT
  induction k with
  | zero =>
    refine ⟨1, zero_le_one, fun i ↦ ?_⟩
    rw [pow_zero]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp
  | succ k ih =>
    obtain ⟨Ck, hCk0, hCk⟩ := ih
    refine ⟨Ck * C, mul_nonneg hCk0 hC0, fun i ↦ ?_⟩
    rw [pow_succ]
    exact (ContinuousLinearMap.opNorm_comp_le ((T i) ^ k) (T i)).trans
      (mul_le_mul (hCk i) (hTC i) (norm_nonneg _) hCk0)

/-- `lpDiagCLM` preserves zero operator families. -/
theorem lpDiagCLM_zero (h0 : ∃ C : ℝ, 0 ≤ C ∧ ∀ i : ι, ‖(0 : G i →L[ℂ] G i)‖ ≤ C) :
    lpDiagCLM (fun i ↦ (0 : G i →L[ℂ] G i)) h0 = 0 := by
  ext f i
  simp

/-- `lpDiagCLM` sends the family of identity operators to `1 : lp G 2 →L[ℂ] lp G 2`. -/
theorem lpDiagCLM_one (h1 : ∃ C : ℝ, 0 ≤ C ∧ ∀ i : ι, ‖(1 : G i →L[ℂ] G i)‖ ≤ C) :
    lpDiagCLM (fun i ↦ (1 : G i →L[ℂ] G i)) h1 = 1 := by
  ext f i
  simp

/-- `lpDiagCLM` preserves pointwise addition of uniformly bounded operator families. -/
theorem lpDiagCLM_add (T S : ∀ i, G i →L[ℂ] G i)
    (hT : ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ‖T i‖ ≤ C) (hS : ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ‖S i‖ ≤ C)
    (hTS : ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ‖T i + S i‖ ≤ C) :
    lpDiagCLM (fun i ↦ T i + S i) hTS = lpDiagCLM T hT + lpDiagCLM S hS := by
  ext f i
  simp

/-- `lpDiagCLM` preserves scalar multiplication of uniformly bounded operator families. -/
theorem lpDiagCLM_smul (c : ℂ) (T : ∀ i, G i →L[ℂ] G i)
    (hT : ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ‖T i‖ ≤ C) (hcT : ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ‖c • T i‖ ≤ C) :
    lpDiagCLM (fun i ↦ c • T i) hcT = c • lpDiagCLM T hT := by
  ext f i
  simp

/-- `lpDiagCLM` preserves operator composition of uniformly bounded families. -/
theorem lpDiagCLM_comp (T S : ∀ i, G i →L[ℂ] G i)
    (hT : ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ‖T i‖ ≤ C) (hS : ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ‖S i‖ ≤ C)
    (hTS : ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ‖(T i).comp (S i)‖ ≤ C) :
    lpDiagCLM (fun i ↦ (T i).comp (S i)) hTS = (lpDiagCLM T hT).comp (lpDiagCLM S hS) := by
  ext f i
  simp

/-- Coordinatewise action of powers `(lpDiagCLM T hT) ^ k`. -/
@[simp, grind =]
theorem lpDiagCLM_pow_apply (T : ∀ i, G i →L[ℂ] G i)
    (hT : ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ‖T i‖ ≤ C) (k : ℕ) (f : lp G 2) (i : ι) :
    (((lpDiagCLM T hT) ^ k) f) i = ((T i) ^ k) (f i) := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', pow_succ']
    change lpDiagCLM T hT (((lpDiagCLM T hT) ^ k) f) i = T i (((T i) ^ k) (f i))
    rw [lpDiagCLM_apply, ih]

/-- `lpDiagCLM` preserves `k`-th operator powers of uniformly bounded families. -/
theorem lpDiagCLM_pow (T : ∀ i, G i →L[ℂ] G i)
    (hT : ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ‖T i‖ ≤ C) (k : ℕ)
    (hTk : ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ‖(T i) ^ k‖ ≤ C) :
    lpDiagCLM (fun i ↦ (T i) ^ k) hTk = (lpDiagCLM T hT) ^ k := by
  ext f i
  simp

/-- The isometric coordinate inclusion `G i →L[ℂ] lp G 2` sending `x` to `lp.single 2 i x`. -/
noncomputable def lpSingleCLM [DecidableEq ι] (i : ι) : G i →L[ℂ] lp G 2 :=
  lp.singleContinuousLinearMap ℂ G 2 i

theorem lpSingleCLM_def [DecidableEq ι] (i : ι) :
    lpSingleCLM (G := G) i = lp.singleContinuousLinearMap ℂ G 2 i := by
  rfl

@[simp, grind =]
theorem lpSingleCLM_apply [DecidableEq ι] (i : ι) (x : G i) :
    lpSingleCLM i x = lp.single 2 i x := by
  rfl

/-- Evaluating `lpSingleCLM i x` at the coordinate `i` recovers `x`. -/
theorem lpSingleCLM_apply_self [DecidableEq ι] (i : ι) (x : G i) :
    lpSingleCLM i x i = x :=
  lp.single_apply_self 2 i x

/-- Evaluating `lpSingleCLM i x` at any coordinate `j ≠ i` yields `0`. -/
theorem lpSingleCLM_apply_of_ne [DecidableEq ι] {i j : ι} (x : G i) (h : j ≠ i) :
    lpSingleCLM i x j = 0 :=
  lp.single_apply_ne 2 i x h

/-- The coordinate inclusion `lpSingleCLM i` is an isometry. -/
theorem isometry_lpSingleCLM [DecidableEq ι] (i : ι) :
    Isometry (lpSingleCLM (G := G) i) :=
  lp.isometry_single i

/-- The coordinate inclusion `lpSingleCLM i` preserves vector norms: `‖lpSingleCLM i x‖ = ‖x‖`. -/
theorem norm_lpSingleCLM_apply [DecidableEq ι] (i : ι) (x : G i) :
    ‖lpSingleCLM i x‖ = ‖x‖ := by
  simp [lp.norm_single]

/-- The operator norm of `lpSingleCLM i` is at most `1`. -/
theorem norm_lpSingleCLM_le [DecidableEq ι] (i : ι) :
    ‖lpSingleCLM (G := G) i‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    rw [one_mul, norm_lpSingleCLM_apply]

@[simp, grind =]
theorem lpDiagCLM_single [DecidableEq ι] (T : ∀ i, G i →L[ℂ] G i)
    (hT : ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ‖T i‖ ≤ C) (i : ι) (x : G i) :
    lpDiagCLM T hT (lp.single 2 i x) = lp.single 2 i (T i x) := by
  ext j
  rw [lpDiagCLM_apply, lp.single_apply, lp.single_apply]
  rcases eq_or_ne j i with rfl | hne
  · simp
  · simp [Pi.single_eq_of_ne hne]

/-- Action of `lpDiagCLM T hT` on a coordinate vector `lpSingleCLM i x`. -/
theorem lpDiagCLM_apply_lpSingleCLM [DecidableEq ι] (T : ∀ i, G i →L[ℂ] G i)
    (hT : ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ‖T i‖ ≤ C) (i : ι) (x : G i) :
    lpDiagCLM T hT (lpSingleCLM i x) = lpSingleCLM i (T i x) := by
  simp

/-- **Intertwining relation**: `lpDiagCLM T hT` restricts to `T i` along `lpSingleCLM i`, i.e.,
`(lpDiagCLM T hT).comp (lpSingleCLM i) = (lpSingleCLM i).comp (T i)`. -/
theorem lpDiagCLM_comp_lpSingleCLM [DecidableEq ι] (T : ∀ i, G i →L[ℂ] G i)
    (hT : ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ‖T i‖ ≤ C) (i : ι) :
    (lpDiagCLM T hT).comp (lpSingleCLM i) = (lpSingleCLM i).comp (T i) :=
  ContinuousLinearMap.ext fun x ↦ lpDiagCLM_apply_lpSingleCLM T hT i x

/-- Helper: whenever `A : lp G 2 →L[ℂ] lp G 2` intertwines `B : G i →L[ℂ] G i` via `lpSingleCLM i`,
its operator norm dominates `‖B‖`. -/
private lemma norm_le_of_intertwine_lpSingleCLM [DecidableEq ι] {i : ι}
    {A : lp G 2 →L[ℂ] lp G 2} {B : G i →L[ℂ] G i}
    (hinter : A.comp (lpSingleCLM i) = (lpSingleCLM i).comp B) :
    ‖B‖ ≤ ‖A‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun x ↦ ?_
  have hx := DFunLike.congr_fun hinter x
  simp only [ContinuousLinearMap.comp_apply] at hx
  calc
    ‖B x‖ = ‖lpSingleCLM i (B x)‖ := (norm_lpSingleCLM_apply i (B x)).symm
    _ = ‖A (lpSingleCLM i x)‖ := by rw [← hx]
    _ ≤ ‖A‖ * ‖lpSingleCLM i x‖ := A.le_opNorm (lpSingleCLM i x)
    _ = ‖A‖ * ‖x‖ := by rw [norm_lpSingleCLM_apply]

/-- Every block `T i` has operator norm at most `‖lpDiagCLM T hT‖`. -/
theorem norm_block_le_norm_lpDiagCLM (T : ∀ i, G i →L[ℂ] G i)
    (hT : ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ‖T i‖ ≤ C) (i : ι) :
    ‖T i‖ ≤ ‖lpDiagCLM T hT‖ := by
  classical
  exact norm_le_of_intertwine_lpSingleCLM (lpDiagCLM_comp_lpSingleCLM T hT i)

/-- Exact operator norm formula for a block-diagonal operator on `lp G 2`:
`‖lpDiagCLM T hT‖ = ⨆ i, ‖T i‖`. -/
theorem norm_lpDiagCLM_eq_ciSup (T : ∀ i, G i →L[ℂ] G i)
    (hT : ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ‖T i‖ ≤ C) :
    ‖lpDiagCLM T hT‖ = ⨆ i, ‖T i‖ := by
  rcases isEmpty_or_nonempty ι with hEmpty | hNonempty
  · have hzero : lpDiagCLM T hT = 0 :=
      ContinuousLinearMap.ext fun f ↦ lp.eq_zero' (lpDiagCLM T hT f)
    rw [hzero, norm_zero, Real.iSup_of_isEmpty]
  · have ⟨i₀⟩ := hNonempty
    have ⟨C, _, hTC⟩ := hT
    have hbdd : BddAbove (Set.range fun i ↦ ‖T i‖) := by
      refine ⟨C, ?_⟩
      rintro _ ⟨i, rfl⟩
      exact hTC i
    have hsup_nonneg : 0 ≤ ⨆ i, ‖T i‖ :=
      (norm_nonneg (T i₀)).trans (le_ciSup hbdd i₀)
    refine le_antisymm ?_ ?_
    · exact norm_lpDiagCLM_le T hT hsup_nonneg fun i ↦ le_ciSup hbdd i
    · exact ciSup_le fun i ↦ norm_block_le_norm_lpDiagCLM T hT i

/-! ### Rotated and unimodular Cesàro means of block-diagonal operators -/

/-- Coordinatewise formula for rotated Cesàro means of `lpDiagCLM T hT`. -/
@[grind =]
theorem rotatedCesaroMean_lpDiagCLM_apply (T : ∀ i, G i →L[ℂ] G i)
    (hT : ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ‖T i‖ ≤ C) (m : ℕ) (ζ : Circle) (f : lp G 2) (i : ι) :
    rotatedCesaroMean (lpDiagCLM T hT) m ζ f i = rotatedCesaroMean (T i) m ζ (f i) := by
  have hζT := exists_norm_smul_le (ζ : ℂ) hT
  have hsmul : (ζ : ℂ) • lpDiagCLM T hT = lpDiagCLM (fun j ↦ (ζ : ℂ) • T j) hζT :=
    (lpDiagCLM_smul (ζ : ℂ) T hT hζT).symm
  rw [rotatedCesaroMean_apply, rotatedCesaroMean_apply, hsmul, lp.coeFn_smul, Pi.smul_apply,
    lp.coeFn_sum, Finset.sum_apply]
  congr 1
  exact Finset.sum_congr rfl fun k _ ↦ lpDiagCLM_pow_apply (fun j ↦ (ζ : ℂ) • T j) hζT k f i

/-- Uniform upper bound on `‖rotatedCesaroMean (lpDiagCLM T hT) m ζ‖` from a uniform upper bound
on the coordinate blocks `‖rotatedCesaroMean (T i) m ζ‖ ≤ M`. -/
theorem norm_rotatedCesaroMean_lpDiagCLM_le (T : ∀ i, G i →L[ℂ] G i)
    (hT : ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ‖T i‖ ≤ C) {m : ℕ} {ζ : Circle} {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ i : ι, ‖rotatedCesaroMean (T i) m ζ‖ ≤ M) :
    ‖rotatedCesaroMean (lpDiagCLM T hT) m ζ‖ ≤ M := by
  have hEq : rotatedCesaroMean (lpDiagCLM T hT) m ζ =
      lpDiagCLM (fun i ↦ rotatedCesaroMean (T i) m ζ) ⟨M, hM0, hM⟩ := by
    ext f i
    exact rotatedCesaroMean_lpDiagCLM_apply T hT m ζ f i
  rw [hEq]
  exact norm_lpDiagCLM_le _ ⟨M, hM0, hM⟩ hM0 hM

/-- Lower bound on `‖rotatedCesaroMean (lpDiagCLM T hT) m ζ‖` by each block
`‖rotatedCesaroMean (T i) m ζ‖`. -/
theorem norm_rotatedCesaroMean_block_le (T : ∀ i, G i →L[ℂ] G i)
    (hT : ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ‖T i‖ ≤ C) (i : ι) (m : ℕ) (ζ : Circle) :
    ‖rotatedCesaroMean (T i) m ζ‖ ≤ ‖rotatedCesaroMean (lpDiagCLM T hT) m ζ‖ := by
  classical
  exact norm_le_of_intertwine_lpSingleCLM
    (rotatedCesaroMean_comp_intertwine (lpDiagCLM_comp_lpSingleCLM T hT i) m ζ)

/-- **Uniform Kreiss boundedness of a direct-sum operator**: if the rotated Cesàro means
`rotatedCesaroMean (T i) m ζ` are uniformly bounded over `m ≥ 1`, `ζ : Circle`, and `i : ι`, then
`lpDiagCLM T hT` is uniformly Kreiss bounded. -/
theorem isUniformlyKreissBounded_lpDiagCLM (T : ∀ i, G i →L[ℂ] G i)
    (hT : ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ‖T i‖ ≤ C)
    (hM : ∃ M : ℝ, 0 ≤ M ∧ ∀ m : ℕ, 1 ≤ m → ∀ (ζ : Circle) (i : ι),
      ‖rotatedCesaroMean (T i) m ζ‖ ≤ M) :
    IsUniformlyKreissBounded (lpDiagCLM T hT) := by
  obtain ⟨M, hM0, hbound⟩ := hM
  refine isUniformlyKreissBounded_iff_exists_norm_rotatedCesaroMean_le.mpr
    ⟨M, hM0, fun m hm ζ ↦ ?_⟩
  exact norm_rotatedCesaroMean_lpDiagCLM_le T hT hM0 (hbound m hm ζ)

/-- Exact characterization of uniform Kreiss boundedness for `lpDiagCLM T hT` in terms of uniform
rotated Cesàro mean bounds across all blocks `i : ι`. -/
theorem isUniformlyKreissBounded_lpDiagCLM_iff (T : ∀ i, G i →L[ℂ] G i)
    (hT : ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ‖T i‖ ≤ C) :
    IsUniformlyKreissBounded (lpDiagCLM T hT) ↔
      ∃ M : ℝ, 0 ≤ M ∧ ∀ m : ℕ, 1 ≤ m → ∀ (ζ : Circle) (i : ι),
        ‖rotatedCesaroMean (T i) m ζ‖ ≤ M := by
  constructor
  · intro hUKB
    obtain ⟨M, hM0, hM⟩ :=
      isUniformlyKreissBounded_iff_exists_norm_rotatedCesaroMean_le.mp hUKB
    exact ⟨M, hM0, fun m hm ζ i ↦
      (norm_rotatedCesaroMean_block_le T hT i m ζ).trans (hM m hm ζ)⟩
  · exact isUniformlyKreissBounded_lpDiagCLM T hT

/-- Coordinatewise formula for unimodular Cesàro means of `lpDiagCLM T hT`. -/
@[grind =]
theorem unimodularCesaroMean_lpDiagCLM_apply (T : ∀ i, G i →L[ℂ] G i)
    (hT : ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ‖T i‖ ≤ C) (N : ℕ) (γ : Fin N → Circle) (f : lp G 2) (i : ι) :
    unimodularCesaroMean (lpDiagCLM T hT) N γ f i = unimodularCesaroMean (T i) N γ (f i) := by
  rw [unimodularCesaroMean_apply, unimodularCesaroMean_apply, lp.coeFn_smul, Pi.smul_apply,
    lp.coeFn_sum, Finset.sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [lp.coeFn_smul, Pi.smul_apply, lpDiagCLM_pow_apply]

/-- Uniform upper bound on `‖unimodularCesaroMean (lpDiagCLM T hT) N γ‖` from a uniform upper
bound on the coordinate blocks `‖unimodularCesaroMean (T i) N γ‖ ≤ M`. -/
theorem norm_unimodularCesaroMean_lpDiagCLM_le (T : ∀ i, G i →L[ℂ] G i)
    (hT : ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ‖T i‖ ≤ C) {N : ℕ} {γ : Fin N → Circle} {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ i : ι, ‖unimodularCesaroMean (T i) N γ‖ ≤ M) :
    ‖unimodularCesaroMean (lpDiagCLM T hT) N γ‖ ≤ M := by
  have hEq : unimodularCesaroMean (lpDiagCLM T hT) N γ =
      lpDiagCLM (fun i ↦ unimodularCesaroMean (T i) N γ) ⟨M, hM0, hM⟩ := by
    ext f i
    exact unimodularCesaroMean_lpDiagCLM_apply T hT N γ f i
  rw [hEq]
  exact norm_lpDiagCLM_le _ ⟨M, hM0, hM⟩ hM0 hM

/-- **Block restriction lower bound for unimodular Cesàro means**: for every block `i : ι`, length
`N : ℕ`, and unimodular weight tuple `γ : Fin N → Circle`,
`‖unimodularCesaroMean (T i) N γ‖ ≤ ‖unimodularCesaroMean (lpDiagCLM T hT) N γ‖`. -/
theorem norm_unimodularCesaroMean_block_le (T : ∀ i, G i →L[ℂ] G i)
    (hT : ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ‖T i‖ ≤ C) (i : ι) (N : ℕ) (γ : Fin N → Circle) :
    ‖unimodularCesaroMean (T i) N γ‖ ≤ ‖unimodularCesaroMean (lpDiagCLM T hT) N γ‖ := by
  classical
  exact norm_le_of_intertwine_lpSingleCLM
    (unimodularCesaroMean_comp_intertwine (lpDiagCLM_comp_lpSingleCLM T hT i) N γ)

/-- Exact characterization of strong Cesàro boundedness for `lpDiagCLM T hT` in terms of uniform
unimodular Cesàro mean bounds across all blocks `i : ι`. -/
theorem isStronglyCesaroBounded_lpDiagCLM_iff (T : ∀ i, G i →L[ℂ] G i)
    (hT : ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ‖T i‖ ≤ C) :
    IsStronglyCesaroBounded (lpDiagCLM T hT) ↔
      ∃ M : ℝ, 0 ≤ M ∧ ∀ N : ℕ, 1 ≤ N → ∀ (γ : Fin N → Circle) (i : ι),
        ‖unimodularCesaroMean (T i) N γ‖ ≤ M := by
  constructor
  · intro hSCB
    obtain ⟨M, hM0, hM⟩ :=
      isStronglyCesaroBounded_iff_exists_norm_unimodularCesaroMean_le.mp hSCB
    exact ⟨M, hM0, fun N hN γ i ↦
      (norm_unimodularCesaroMean_block_le T hT i N γ).trans (hM N hN γ)⟩
  · rintro ⟨M, hM0, hM⟩
    refine isStronglyCesaroBounded_iff_exists_norm_unimodularCesaroMean_le.mpr
      ⟨M, hM0, fun N hN γ ↦ ?_⟩
    exact norm_unimodularCesaroMean_lpDiagCLM_le T hT hM0 (hM N hN γ)

/-- **Blockwise failure criterion for strong Cesàro boundedness**: if unimodular Cesàro means of
individual blocks `T i` attain arbitrarily large norms as `i : ι`, `N ≥ 1`, and `γ : Fin N → Circle`
vary, then `lpDiagCLM T hT` is not strongly Cesàro bounded. -/
theorem not_isStronglyCesaroBounded_lpDiagCLM (T : ∀ i, G i →L[ℂ] G i)
    (hT : ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ‖T i‖ ≤ C)
    (hunb : ∀ M : ℝ, 0 ≤ M →
      ∃ (i : ι) (N : ℕ), 1 ≤ N ∧ ∃ γ : Fin N → Circle, M < ‖unimodularCesaroMean (T i) N γ‖) :
    ¬ IsStronglyCesaroBounded (lpDiagCLM T hT) := by
  refine not_isStronglyCesaroBounded_of_unbounded_unimodularCesaroMean fun M hM0 ↦ ?_
  obtain ⟨i, N, hN, γ, hlt⟩ := hunb M hM0
  exact ⟨N, hN, γ, hlt.trans_le (norm_unimodularCesaroMean_block_le T hT i N γ)⟩

/-- Benchmark: any direct sum of contractions (`∀ i, ‖T i‖ ≤ 1`) is strongly Cesàro bounded. -/
theorem isStronglyCesaroBounded_lpDiagCLM_of_norm_le_one (T : ∀ i, G i →L[ℂ] G i)
    (hT : ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ‖T i‖ ≤ C) (h1 : ∀ i, ‖T i‖ ≤ 1) :
    IsStronglyCesaroBounded (lpDiagCLM T hT) :=
  isStronglyCesaroBounded_of_norm_le_one (norm_lpDiagCLM_le T hT zero_le_one h1)

end BlockDiagonal

/-! ### Inner-product and orthogonality properties on Hilbert direct sums -/

section HilbertSum

variable {ι : Type*} {G : ι → Type*}
  [∀ i, NormedAddCommGroup (G i)] [∀ i, InnerProductSpace ℂ (G i)]

/-- Inner-product expansion for `lpDiagCLM T hT` on the Hilbert sum `lp G 2`. -/
theorem inner_lpDiagCLM_apply (T : ∀ i, G i →L[ℂ] G i)
    (hT : ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ‖T i‖ ≤ C) (f g : lp G 2) :
    inner ℂ (lpDiagCLM T hT f) g = ∑' i, inner ℂ (T i (f i)) (g i) := by
  rw [lp.inner_eq_tsum]
  rfl

/-- `lpSingleCLM i` preserves inner products on block `i`. -/
theorem inner_lpSingleCLM_self [DecidableEq ι] (i : ι) (x y : G i) :
    inner ℂ (lpSingleCLM i x) (lpSingleCLM i y) = inner ℂ x y := by
  rw [lpSingleCLM_apply, lpSingleCLM_apply, lp.inner_single_left, lp.single_apply_self]

/-- Distinct coordinate blocks `lpSingleCLM i (G i)` and `lpSingleCLM j (G j)` (`i ≠ j`) are
mutually orthogonal in `lp G 2`. -/
theorem inner_lpSingleCLM_of_ne [DecidableEq ι] {i j : ι} (hij : i ≠ j) (x : G i) (y : G j) :
    inner ℂ (lpSingleCLM i x) (lpSingleCLM j y) = 0 := by
  rw [lpSingleCLM_apply, lpSingleCLM_apply, lp.inner_single_left, lp.single_apply_ne 2 j y hij,
    inner_zero_right]

end HilbertSum

end Papers.arxiv_2609_29679
