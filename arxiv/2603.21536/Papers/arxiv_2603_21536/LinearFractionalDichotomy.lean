module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kazuki Okamura, "Singularity for
   graph-directed conjugate equations indexed by a two-vertex digraph", arXiv:2603.21536,
   https://arxiv.org/abs/2603.21536v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_21536.LinearFractional
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations

import PaperLib.NumberTheory.Equidistribution.NormalNumber
import Mathlib.Analysis.Calculus.TangentCone.Real

/-!
# Singularity and Smoothness Dichotomy in the Linear Fractional Case (Section 4)

This module proves Theorem `\label{thm:LF}` and Remark (i) of Section 4 of
Kazuki Okamura, *Singularity for graph-directed conjugate equations indexed by a two-vertex
digraph* (`arXiv:2603.21536v1`).

## Main declarations

* `lf_conjSol_isSingular`: Theorem `\label{thm:LF}` (i) — if
  $\Phi(A_{i,j}^\top; \alpha_i) \ne \alpha_j$ for some $i, j \in \{0, 1\}$, then both solutions
  $\varphi_0$ and $\varphi_1$ are singular on $[0, 1]$.
* `lf_conjSol_eq_rational`, `lf_conjSol_eq_rational_normalized`: Theorem `\label{thm:LF}` (ii) —
  if $\Phi(A_{i,j}^\top; \alpha_i) = \alpha_j$ for all $i, j \in \{0, 1\}$, then $\varphi_0$ and
  $\varphi_1$ have explicit rational closed forms `\eqref{eq:solution-ac}` and are smooth
  (`ContDiffOn ℝ ⊤`) on $[0, 1]$.
* `lf_conjSol_singleIndexed`: Remark (i) — specialization when $A_{0,0} = A_{1,0}$ and
  $A_{0,1} = A_{1,1}$, where $\varphi_0 = \varphi_1$ solves the single-indexed conjugate equation
  `\eqref{eq:ordinal-dR}`.

## Source correspondence

* `singu-gdR-arXiv-v1.tex`:
  * `\label{eq:rs-iteration}`, `\label{eq:rs-one}` —
    private matrix-product lemmas `wordMat_rs_append_singleton`, `wordMat_ratio_append_singleton`,
    `lfStepRatio_zero`, `lfStepRatio_one`
  * `\label{thm:LF}`, `\label{eq:solution-ac}` — `lf_conjSol_isSingular`,
    `lf_conjSol_eq_rational`, `lf_conjSol_eq_rational_normalized`
  * Remark (i) (line 498) — `lf_conjSol_singleIndexed`

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2603_21536

private lemma fin_two_cases (b : Fin 2) : b = 0 ∨ b = 1 := by
  omega

/-! ### Theorem `\label{thm:LF}` (i): Singularity via matrix products and Borel normal numbers -/

section TheoremLFSingular

private def wordMat (A : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) :
    Fin 2 → List (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ
  | _, [] => 1
  | i, j :: w => A i j * wordMat A j w

@[simp]
private lemma wordMat_nil (A : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) (i : Fin 2) :
    wordMat A i [] = 1 :=
  rfl

@[simp]
private lemma wordMat_cons (A : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin 2)
    (w : List (Fin 2)) :
    wordMat A i (j :: w) = A i j * wordMat A j w :=
  rfl

private lemma wordMat_append_singleton (A : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) (i : Fin 2)
    (w : List (Fin 2)) (k : Fin 2) :
    wordMat A i (w ++ [k]) = wordMat A i w * A (lastVertex i w) k := by
  induction w generalizing i with
  | nil => simp
  | cons j w ih => simp [ih, Matrix.mul_assoc]

private lemma wordMat_det_pos {A : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ}
    (hA : IsLFCompatibleSystem A) (i : Fin 2) (w : List (Fin 2)) :
    0 < (wordMat A i w).det := by
  induction w generalizing i with
  | nil => simp
  | cons j w ih =>
    rw [wordMat_cons, Matrix.det_mul]
    exact mul_pos (hA.1 i j).2.2.2.2.1 (ih j)

private lemma wordMat_props {A : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ}
    (hA : IsLFCompatibleSystem A) (i : Fin 2) (w : List (Fin 2)) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    0 < (wordMat A i w) 1 0 * x + (wordMat A i w) 1 1 ∧
      wordComp (lfTargetMap A) i w x = mobiusMap (wordMat A i w) x ∧
      mobiusMap (wordMat A i w) x ∈ Set.Icc (0 : ℝ) 1 := by
  induction w generalizing i x with
  | nil =>
    refine ⟨?_, ?_, ?_⟩
    · simp only [wordMat_nil, Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0),
        Matrix.one_apply_eq, zero_mul, zero_add]
      exact zero_lt_one
    · simp [mobiusMap_apply]
    · simpa [mobiusMap_apply] using hx
  | cons j w ih =>
    obtain ⟨hden_w, hcomp_w, hmem_w⟩ := ih j hx
    have hden_outer : 0 < (A i j) 1 0 * mobiusMap (wordMat A j w) x + (A i j) 1 1 :=
      (hA.1 i j).denom_pos_of_mem_Icc hmem_w
    have hden_prod : 0 < (wordMat A i (j :: w)) 1 0 * x + (wordMat A i (j :: w)) 1 1 := by
      have hid : (wordMat A i (j :: w)) 1 0 * x + (wordMat A i (j :: w)) 1 1 =
          ((A i j) 1 0 * mobiusMap (wordMat A j w) x + (A i j) 1 1) *
            ((wordMat A j w) 1 0 * x + (wordMat A j w) 1 1) := by
        simp only [wordMat_cons, mobiusMap_apply, Matrix.mul_apply, Fin.sum_univ_two]
        field_simp [hden_w.ne']
        ring
      rw [hid]
      exact mul_pos hden_outer hden_w
    have hcomp_cons : wordComp (lfTargetMap A) i (j :: w) x =
        mobiusMap (wordMat A i (j :: w)) x := by
      rw [wordComp_cons, lfTargetMap_apply, hcomp_w, wordMat_cons,
        mobiusMap_mul (A i j) (wordMat A j w) hden_w.ne' hden_prod.ne']
    have hmem_cons : mobiusMap (wordMat A i (j :: w)) x ∈ Set.Icc (0 : ℝ) 1 := by
      rw [← hcomp_cons, wordComp_cons, lfTargetMap_apply, hcomp_w]
      exact (hA.1 i j).mapsTo hmem_w
    exact ⟨hden_prod, hcomp_cons, hmem_cons⟩

private lemma wordMat_s_pos {A : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ}
    (hA : IsLFCompatibleSystem A) (i : Fin 2) (w : List (Fin 2)) :
    0 < (wordMat A i w) 1 1 := by
  have h0 := (wordMat_props hA i w ⟨le_rfl, zero_le_one⟩).1
  simpa using h0

private lemma wordMat_r_add_s_pos {A : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ}
    (hA : IsLFCompatibleSystem A) (i : Fin 2) (w : List (Fin 2)) :
    0 < (wordMat A i w) 1 0 + (wordMat A i w) 1 1 := by
  have h1 := (wordMat_props hA i w ⟨zero_le_one, le_rfl⟩).1
  simpa using h1

private lemma wordMat_ratio_gt_neg_one {A : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ}
    (hA : IsLFCompatibleSystem A) (i : Fin 2) (w : List (Fin 2)) :
    -1 < (wordMat A i w) 1 0 / (wordMat A i w) 1 1 := by
  have hs := wordMat_s_pos hA i w
  have hrs := wordMat_r_add_s_pos hA i w
  rw [lt_div_iff₀ hs]
  linarith

private lemma wordMat_rs_append_singleton (A : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ)
    (i : Fin 2) (w : List (Fin 2)) (k : Fin 2) :
    let M := wordMat A i w
    let M' := wordMat A i (w ++ [k])
    let B := A (lastVertex i w) k
    M' 1 1 = B 0 1 * M 1 0 + B 1 1 * M 1 1 ∧
      M' 1 0 + M' 1 1 = (B 0 0 + B 0 1) * M 1 0 + (B 1 0 + B 1 1) * M 1 1 := by
  dsimp only
  rw [wordMat_append_singleton]
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  constructor <;> ring

private lemma wordMat_ratio_append_singleton {A : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ}
    (hA : IsLFCompatibleSystem A) (i : Fin 2) (w : List (Fin 2)) (k : Fin 2) :
    (wordMat A i (w ++ [k])) 1 0 / (wordMat A i (w ++ [k])) 1 1 =
      mobiusMap (Matrix.transpose (A (lastVertex i w) k))
        ((wordMat A i w) 1 0 / (wordMat A i w) 1 1) := by
  set M := wordMat A i w
  set B := A (lastVertex i w) k
  have hs : 0 < M 1 1 := wordMat_s_pos hA i w
  have hs' : 0 < (wordMat A i (w ++ [k])) 1 1 := wordMat_s_pos hA i (w ++ [k])
  have hdenB : 0 < B 0 1 * (M 1 0 / M 1 1) + B 1 1 := by
    rcases fin_two_cases k with rfl | rfl
    · have hb0 : B 0 1 = 0 := (hA.2 (lastVertex i w)).1
      rw [hb0, zero_mul, zero_add]
      exact (hA.1 _ 0).d_pos
    · have hb1 : 0 < B 0 1 := hA.b1_pos _
      have hd1 : 0 < B 1 1 := (hA.1 _ 1).d_pos
      have hbd : B 0 1 < B 1 1 := (hA.1 _ 1).2.2.2.1
      have hgt := wordMat_ratio_gt_neg_one hA i w
      nlinarith
  have hM' : wordMat A i (w ++ [k]) = M * B := wordMat_append_singleton A i w k
  simp only [mobiusMap_apply, Matrix.transpose_apply]
  rw [hM']
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at hs' ⊢
  field_simp [hs.ne', hs'.ne', hdenB.ne']

private lemma wordMat_cylinderLength {A : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ}
    (hA : IsLFCompatibleSystem A) (i : Fin 2) (w : List (Fin 2)) :
    cylinderLength (lfTargetMap A) i w =
      (wordMat A i w).det /
        ((wordMat A i w) 1 1 * ((wordMat A i w) 1 0 + (wordMat A i w) 1 1)) := by
  rw [cylinderLength_apply, cylinderRight_apply, cylinderLeft_apply,
    (wordMat_props hA i w ⟨zero_le_one, le_rfl⟩).2.1,
    (wordMat_props hA i w ⟨le_rfl, zero_le_one⟩).2.1]
  have hs := wordMat_s_pos hA i w
  have hrs := wordMat_r_add_s_pos hA i w
  simp only [mobiusMap_apply, mul_one, mul_zero, zero_add, Matrix.det_fin_two]
  field_simp [hs.ne', hrs.ne']
  ring

private lemma dyadic_wordComp_eq {f : Fin 2 → Fin 2 → ℝ → ℝ}
    (hf0 : ∀ i : Fin 2, ∀ x : ℝ, f i 0 x = x / 2)
    (hf1 : ∀ i : Fin 2, ∀ x : ℝ, f i 1 x = (x + 1) / 2)
    (i : Fin 2) (w : List (Fin 2)) (x : ℝ) :
    wordComp f i w x = ((Real.radixVal w : ℝ) + x) / (2 : ℝ) ^ w.length := by
  induction w generalizing i x with
  | nil => simp
  | cons j w ih =>
    simp only [wordComp_cons, ih, Real.radixVal_cons, List.length_cons, pow_succ]
    have hpow : (2 : ℝ) ^ w.length ≠ 0 := by positivity
    rcases fin_two_cases j with rfl | rfl
    · rw [hf0]; simp; field_simp [hpow]
    · rw [hf1]; simp; field_simp [hpow]; ring

private lemma dyadic_cylinderLength {f : Fin 2 → Fin 2 → ℝ → ℝ}
    (hf0 : ∀ i : Fin 2, ∀ x : ℝ, f i 0 x = x / 2)
    (hf1 : ∀ i : Fin 2, ∀ x : ℝ, f i 1 x = (x + 1) / 2)
    (i : Fin 2) (w : List (Fin 2)) :
    cylinderLength f i w = ((2 : ℝ) ^ w.length)⁻¹ := by
  rw [cylinderLength_apply, cylinderRight_apply, cylinderLeft_apply,
    dyadic_wordComp_eq hf0 hf1, dyadic_wordComp_eq hf0 hf1]
  have hpow : (2 : ℝ) ^ w.length ≠ 0 := by positivity
  field_simp [hpow]
  ring

private lemma dyadic_coding_eq_digits {f : Fin 2 → Fin 2 → ℝ → ℝ}
    (hf0 : ∀ i : Fin 2, ∀ x : ℝ, f i 0 x = x / 2)
    (hf1 : ∀ i : Fin 2, ∀ x : ℝ, f i 1 x = (x + 1) / 2)
    (i : Fin 2) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hxNot : x ∉ endpointSet f i)
    {c : ℕ → Fin 2}
    (hc : ∀ n : ℕ, x ∈ cylinderInterval f i (List.ofFn fun k : Fin n ↦ c k)) :
    c = Real.digits x 2 := by
  have hxIco : x ∈ Set.Ico (0 : ℝ) 1 := Set.Ioo_subset_Ico_self hx
  ext n
  let w : List (Fin 2) := List.ofFn fun k : Fin (n + 1) ↦ c k
  have hmem := hc (n + 1)
  have hstr := strict_mem_cylinderInterval_of_not_mem_endpointSet i hxNot (by simp) hmem
  rw [cylinderLeft_apply, cylinderRight_apply, dyadic_wordComp_eq hf0 hf1,
    dyadic_wordComp_eq hf0 hf1, add_zero] at hstr
  have hdig := (Real.digits_mem_wordCylinder_iff_of_mem_Ico (m := 2) hxIco w).mpr
    ⟨by simpa [w] using hstr.1.le, by simpa [w] using hstr.2⟩
  have hget := PiNat.mem_wordCylinder_iff.mp hdig n (by simp [w])
  have hw_get : w[n]'(by simp [w]) = c n := List.getElem_ofFn (by simp)
  exact (congrArg Fin.val hw_get).symm.trans (congrArg Fin.val hget.symm)

private noncomputable def lfStepRatio (A : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ)
    (i j : Fin 2) (u : ℝ) : ℝ :=
  (A i j).det * (u + 1) /
    ((A i j 0 1 * u + A i j 1 1) * ((A i j 0 0 + A i j 0 1) * u + (A i j 1 0 + A i j 1 1)))

private lemma lfStepRatio_zero {A : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ}
    (hA : IsLFCompatibleSystem A) (i : Fin 2) {u : ℝ} (hu : -1 < u) :
    lfStepRatio A i 0 u = (u + 1) / (u + (A i 0 1 0 + A i 0 1 1) / A i 0 0 0) := by
  have ha0 : 0 < A i 0 0 0 := hA.a0_pos i
  have hd0 : 0 < A i 0 1 1 := (hA.1 i 0).d_pos
  have hcd0 : 0 < A i 0 1 0 + A i 0 1 1 := (hA.1 i 0).c_add_d_pos
  have hden2 : 0 < u + (A i 0 1 0 + A i 0 1 1) / A i 0 0 0 := by
    have h1 : 1 < (A i 0 1 0 + A i 0 1 1) / A i 0 0 0 :=
      (one_lt_div ha0).mpr (hA.a0_lt_c0_add_d0 i)
    linarith
  simp only [lfStepRatio, Matrix.det_fin_two, (hA.2 i).1, zero_mul, zero_add, sub_zero, add_zero]
  field_simp [ha0.ne', hd0.ne', hden2.ne']

private lemma lfStepRatio_one {A : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ}
    (hA : IsLFCompatibleSystem A) (i : Fin 2) {u : ℝ} (hu : -1 < u) :
    lfStepRatio A i 1 u =
      (A i 1 1 1 / A i 1 0 1 - 1) / (u + A i 1 1 1 / A i 1 0 1) := by
  have hb1 : 0 < A i 1 0 1 := hA.b1_pos i
  have hd1 : 0 < A i 1 1 1 := (hA.1 i 1).d_pos
  have hbd : A i 1 0 1 < A i 1 1 1 := (hA.1 i 1).2.2.2.1
  have hcd1 : 0 < A i 1 1 0 + A i 1 1 1 := (hA.1 i 1).c_add_d_pos
  have hsum : A i 1 0 0 + A i 1 0 1 = A i 1 1 0 + A i 1 1 1 := (hA.2 i).2.2
  have hu1 : u + 1 ≠ 0 := by linarith
  have hden1 : 0 < A i 1 0 1 * u + A i 1 1 1 := by nlinarith
  have hden2 : 0 < u + A i 1 1 1 / A i 1 0 1 := by
    have h1 : 1 < A i 1 1 1 / A i 1 0 1 := (one_lt_div hb1).mpr hbd
    linarith
  have hdet_eq : A i 1 0 0 * A i 1 1 1 - A i 1 0 1 * A i 1 1 0 =
      (A i 1 1 1 - A i 1 0 1) * (A i 1 1 0 + A i 1 1 1) := by
    have ha1 : A i 1 0 0 = A i 1 1 0 + A i 1 1 1 - A i 1 0 1 := by linarith
    rw [ha1]
    ring
  simp only [lfStepRatio, Matrix.det_fin_two, hsum, hdet_eq]
  field_simp [hb1.ne', hcd1.ne', hden1.ne', hden2.ne', hu1]

private lemma tendsto_sub_lfAlpha_of_tendsto_lfStepRatio
    {A : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ} (hA : IsLFCompatibleSystem A)
    {c : ℕ → Fin 2} {u : ℕ → ℝ} (hu : ∀ n : ℕ, -1 < u n)
    (ht : Tendsto (fun n : ℕ ↦ lfStepRatio A (c n) (c (n + 1)) (u n)) atTop (nhds (1 / 2)))
    (i : Fin 2) :
    Tendsto (fun n : ℕ ↦ if c n = i then u n - lfAlpha A i else 0) atTop (nhds 0) := by
  have hub_0 : ∃ B0 > 0, ∀ n : ℕ, c n = i → c (n + 1) = 0 → |u n - lfAlpha A i| ≤ B0 := by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ht (1 / 4) (by norm_num)
    let β : ℝ := (A i 0 1 0 + A i 0 1 1) / A i 0 0 0
    have hβ1 : 1 < β := (one_lt_div (hA.a0_pos i)).mpr (hA.a0_lt_c0_add_d0 i)
    let M0 : ℝ := (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩
      fun k ↦ |u k - lfAlpha A i|
    refine ⟨max (max M0 (3 * β + 2)) 1, by positivity, fun n hci hcj ↦ ?_⟩
    by_cases hn : n ≤ N
    · exact (Finset.le_sup' (fun k ↦ |u k - lfAlpha A i|)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))).trans
        ((le_max_left _ _).trans (le_max_left _ _))
    · have hgt : N < n := Nat.not_le.mp hn
      have hclose := hN n hgt.le
      rw [Real.dist_eq, hci, hcj, lfStepRatio_zero hA i (hu n), abs_lt] at hclose
      have hden : 0 < u n + β := by linarith [hu n]
      have hhi : (u n + 1) / (u n + β) < 3 / 4 := by linarith [hclose.2]
      have hmul : u n + 1 < (3 / 4 : ℝ) * (u n + β) := (div_lt_iff₀ hden).mp hhi
      have hub : u n ≤ 3 * β - 4 := by linarith
      have hlb : -1 ≤ u n := (hu n).le
      have habs : |u n - lfAlpha A i| ≤ 3 * β + 2 := by
        simp only [lfAlpha_def, β]
        rw [abs_le]
        constructor <;> linarith
      exact habs.trans ((le_max_right _ _).trans (le_max_left _ _))
  have hub_1 : ∃ B1 > 0, ∀ n : ℕ, c n = i → c (n + 1) = 1 → |u n - lfAlpha A i| ≤ B1 := by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ht (1 / 4) (by norm_num)
    let β : ℝ := A i 1 1 1 / A i 1 0 1
    have hβ1 : 1 < β := (one_lt_div (hA.b1_pos i)).mpr (hA.1 i 1).2.2.2.1
    let M1 : ℝ := (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩
      fun k ↦ |u k - lfAlpha A i|
    refine ⟨max (max M1 (4 * β - 4)) 1, by positivity, fun n hci hcj ↦ ?_⟩
    by_cases hn : n ≤ N
    · exact (Finset.le_sup' (fun k ↦ |u k - lfAlpha A i|)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))).trans
        ((le_max_left _ _).trans (le_max_left _ _))
    · have hgt : N < n := Nat.not_le.mp hn
      have hclose := hN n hgt.le
      rw [Real.dist_eq, hci, hcj, lfStepRatio_one hA i (hu n), abs_lt] at hclose
      have hden : 0 < u n + β := by linarith [hu n]
      have hlo : 1 / 4 < (β - 1) / (u n + β) := by linarith [hclose.1]
      have hmul : (1 / 4 : ℝ) * (u n + β) < β - 1 := (lt_div_iff₀ hden).mp hlo
      have hub : u n ≤ 3 * β - 4 := by linarith
      have hlb : -1 ≤ u n := (hu n).le
      have habs : |u n - lfAlpha A i| ≤ 4 * β - 4 := by
        rw [hA.lfAlpha_eq_div_sub_two i, abs_le]
        change -(4 * β - 4) ≤ u n - (β - 2) ∧ u n - (β - 2) ≤ 4 * β - 4
        constructor <;> linarith
      exact habs.trans ((le_max_right _ _).trans (le_max_left _ _))
  obtain ⟨B0, hB0_pos, hB0⟩ := hub_0
  obtain ⟨B1, hB1_pos, hB1⟩ := hub_1
  let B : ℝ := max B0 B1
  have hB_pos : 0 < B := lt_max_of_lt_left hB0_pos
  have hub_all : ∀ n : ℕ, c n = i → |u n - lfAlpha A i| ≤ B := by
    intro n hci
    rcases fin_two_cases (c (n + 1)) with hc1 | hc1
    · exact (hB0 n hci hc1).trans (le_max_left _ _)
    · exact (hB1 n hci hc1).trans (le_max_right _ _)
  let β0 : ℝ := (A i 0 1 0 + A i 0 1 1) / A i 0 0 0
  let β1 : ℝ := A i 1 1 1 / A i 1 0 1
  have hβ0_pos : 0 < β0 := div_pos (hA.1 i 0).c_add_d_pos (hA.a0_pos i)
  have hβ1_pos : 0 < β1 := div_pos (hA.1 i 1).d_pos (hA.b1_pos i)
  let cmin : ℝ := min (1 / (2 * (B + 2 * β0 + 2))) (1 / (2 * (B + 2 * β1 + 2)))
  have hcmin_pos : 0 < cmin := lt_min (by positivity) (by positivity)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ht (cmin * ε) (mul_pos hcmin_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero]
  split_ifs with hci
  · have ht_close := hN n hn
    rw [Real.dist_eq] at ht_close
    have hlow : cmin * |u n - lfAlpha A i| ≤ |lfStepRatio A (c n) (c (n + 1)) (u n) - 1 / 2| := by
      have hubn := hub_all n hci
      rw [hci]
      rcases fin_two_cases (c (n + 1)) with hc1 | hc1
      · rw [hc1, lfStepRatio_zero hA i (hu n)]
        have hβ01 : 1 < β0 := (one_lt_div (hA.a0_pos i)).mpr (hA.a0_lt_c0_add_d0 i)
        have hden : 0 < u n + β0 := by linarith [hu n]
        have hid : (u n + 1) / (u n + β0) - 1 / 2 = (u n - (β0 - 2)) / (2 * (u n + β0)) := by
          field_simp [hden.ne']
          ring
        rw [hid, abs_div, abs_of_pos (by positivity : 0 < 2 * (u n + β0))]
        simp only [lfAlpha_def, β0] at hubn ⊢
        have hle1 : 2 * (u n + β0) ≤ 2 * (B + 2 * β0 + 2) := by
          have habs := (abs_le.mp hubn).2
          linarith
        have hle2 : cmin ≤ 1 / (2 * (B + 2 * β0 + 2)) := min_le_left _ _
        calc
          cmin * |u n - (β0 - 2)| ≤ (1 / (2 * (B + 2 * β0 + 2))) * |u n - (β0 - 2)| :=
            mul_le_mul_of_nonneg_right hle2 (abs_nonneg _)
          _ = |u n - (β0 - 2)| / (2 * (B + 2 * β0 + 2)) := one_div_mul_eq_div _ _
          _ ≤ |u n - (β0 - 2)| / (2 * (u n + β0)) :=
            div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hle1
      · rw [hc1, lfStepRatio_one hA i (hu n)]
        have hβ11 : 1 < β1 := (one_lt_div (hA.b1_pos i)).mpr (hA.1 i 1).2.2.2.1
        have hden : 0 < u n + β1 := by linarith [hu n]
        have hid : (β1 - 1) / (u n + β1) - 1 / 2 = -(u n - (β1 - 2)) / (2 * (u n + β1)) := by
          field_simp [hden.ne']
          ring
        rw [hid, abs_div, abs_neg, abs_of_pos (by positivity : 0 < 2 * (u n + β1))]
        rw [hA.lfAlpha_eq_div_sub_two i] at hubn ⊢
        change |u n - (β1 - 2)| ≤ B at hubn
        have hle1 : 2 * (u n + β1) ≤ 2 * (B + 2 * β1 + 2) := by
          have habs := (abs_le.mp hubn).2
          linarith
        have hle2 : cmin ≤ 1 / (2 * (B + 2 * β1 + 2)) := min_le_right _ _
        calc
          cmin * |u n - (β1 - 2)| ≤ (1 / (2 * (B + 2 * β1 + 2))) * |u n - (β1 - 2)| :=
            mul_le_mul_of_nonneg_right hle2 (abs_nonneg _)
          _ = |u n - (β1 - 2)| / (2 * (B + 2 * β1 + 2)) := one_div_mul_eq_div _ _
          _ ≤ |u n - (β1 - 2)| / (2 * (u n + β1)) :=
            div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hle1
    exact lt_of_mul_lt_mul_left (hlow.trans_lt ht_close) hcmin_pos.le
  · simpa using hε

/-- **Theorem `\label{thm:LF}` (i)**: if $\Phi(A_{i,j}^\top; \alpha_i) \ne \alpha_j$ for some
$i, j \in \{0, 1\}$, then both solutions $\varphi_0$ and $\varphi_1$ of
`\eqref{eq:gd-dR-fe-def-alt}` for the dyadic source system `\eqref{eq:def-f-dyadic}` and linear
fractional target system $g_{i,j} = \Phi(A_{i,j}; \cdot)$ are singular on $[0, 1]$. -/
theorem lf_conjSol_isSingular
    {φ : ℝ → ℝ} {f : Fin 2 → Fin 2 → ℝ → ℝ}
    {A : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ}
    (hf : IsCompatibleSystem φ f) (hg : IsCompatibleSystem φ (lfTargetMap A))
    (hA : IsLFCompatibleSystem A)
    (hf0 : ∀ i : Fin 2, ∀ x : ℝ, f i 0 x = x / 2)
    (hf1 : ∀ i : Fin 2, ∀ x : ℝ, f i 1 x = (x + 1) / 2)
    (hne : ∃ i j : Fin 2, mobiusMap (Matrix.transpose (A i j)) (lfAlpha A i) ≠ lfAlpha A j)
    (v₀ : Fin 2) :
    IsSingularOnUnitInterval (conjSol φ f (lfTargetMap A) v₀) := by
  refine conjSol_isSingular_of_ae_ratio_absurd hf hg v₀ ?_
  have hae_norm : ∀ᵐ x ∂MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1),
      Real.IsNormalInBase 2 x :=
    Real.ae_restrict_Ioo_isNormalInBase (by decide)
  filter_upwards [hae_norm, ae_restrict_mem measurableSet_Ioo] with
    x hx_norm hxIoo hxNot d hd c hc hlim
  have hc_eq : c = Real.digits x 2 := dyadic_coding_eq_digits hf0 hf1 v₀ hxIoo hxNot hc
  have hdigits_norm : Real.IsNormalDigits c := by
    rw [hc_eq]
    exact hx_norm.isNormalDigits_digits (Set.Ioo_subset_Ico_self hxIoo)
  let w : ℕ → List (Fin 2) := fun n ↦ List.ofFn fun k : Fin n ↦ c k
  have hw_len : ∀ n : ℕ, (w n).length = n := fun n ↦ List.length_ofFn
  have hw_succ : ∀ n : ℕ, w (n + 1) = w n ++ [c n] := by
    suffices h : ∀ (n : ℕ) (d : ℕ → Fin 2),
        (List.ofFn fun k : Fin (n + 1) ↦ d k) = (List.ofFn fun k : Fin n ↦ d k) ++ [d n] from
      fun n ↦ h n c
    intro n
    induction n with
    | zero => intro d; simp
    | succ m ih =>
      intro d
      rw [List.ofFn_succ]
      simp only [Fin.val_zero, Fin.val_succ]
      rw [ih (fun k ↦ d (k + 1)), List.ofFn_succ]
      simp only [Fin.val_zero, Fin.val_succ]
      rfl
  let u : ℕ → ℝ := fun n ↦ (wordMat A v₀ (w (n + 1))) 1 0 / (wordMat A v₀ (w (n + 1))) 1 1
  have hu_gt : ∀ n : ℕ, -1 < u n := fun n ↦ wordMat_ratio_gt_neg_one hA v₀ (w (n + 1))
  have hlast : ∀ n : ℕ, lastVertex v₀ (w (n + 1)) = c n := fun n ↦ by
    rw [hw_succ n, lastVertex_append_singleton]
  have hu_step : ∀ n : ℕ,
      u (n + 1) = mobiusMap (Matrix.transpose (A (c n) (c (n + 1)))) (u n) := fun n ↦ by
    dsimp only [u]
    rw [hw_succ (n + 1), wordMat_ratio_append_singleton hA v₀ (w (n + 1)) (c (n + 1)), hlast n]
  let L : ℕ → ℝ := fun n ↦
    cylinderLength (lfTargetMap A) v₀ (w n) / cylinderLength f v₀ (w n)
  have hL_pos : ∀ n : ℕ, 0 < L n := fun n ↦
    div_pos (hg.cylinderLength_pos v₀ (w n)) (hf.cylinderLength_pos v₀ (w n))
  have hL_succ : ∀ n : ℕ, L (n + 2) / L (n + 1) = 2 * lfStepRatio A (c n) (c (n + 1)) (u n) := by
    intro n
    have hLg1 := wordMat_cylinderLength hA v₀ (w (n + 1))
    have hLg2 := wordMat_cylinderLength hA v₀ (w (n + 2))
    have hLf1 : cylinderLength f v₀ (w (n + 1)) = ((2 : ℝ) ^ (n + 1))⁻¹ := by
      simpa [hw_len] using dyadic_cylinderLength hf0 hf1 v₀ (w (n + 1))
    have hLf2 : cylinderLength f v₀ (w (n + 2)) = ((2 : ℝ) ^ (n + 2))⁻¹ := by
      simpa [hw_len] using dyadic_cylinderLength hf0 hf1 v₀ (w (n + 2))
    have hM2 : wordMat A v₀ (w (n + 2)) = wordMat A v₀ (w (n + 1)) * A (c n) (c (n + 1)) := by
      rw [hw_succ (n + 1), wordMat_append_singleton, hlast n]
    have hdet2 : (wordMat A v₀ (w (n + 2))).det =
        (wordMat A v₀ (w (n + 1))).det * (A (c n) (c (n + 1))).det := by
      rw [hM2, Matrix.det_mul]
    have hrs := wordMat_rs_append_singleton A v₀ (w (n + 1)) (c (n + 1))
    rw [← hw_succ (n + 1), hlast n] at hrs
    have hs2_eq : (wordMat A v₀ (w (n + 2))) 1 1 =
        A (c n) (c (n + 1)) 0 1 * (wordMat A v₀ (w (n + 1))) 1 0 +
          A (c n) (c (n + 1)) 1 1 * (wordMat A v₀ (w (n + 1))) 1 1 := hrs.1
    have hr2_eq : (wordMat A v₀ (w (n + 2))) 1 0 =
        A (c n) (c (n + 1)) 0 0 * (wordMat A v₀ (w (n + 1))) 1 0 +
          A (c n) (c (n + 1)) 1 0 * (wordMat A v₀ (w (n + 1))) 1 1 := by
      linarith [hrs.1, hrs.2]
    have hdetM : 0 < (wordMat A v₀ (w (n + 1))).det := wordMat_det_pos hA v₀ (w (n + 1))
    have hsM : 0 < (wordMat A v₀ (w (n + 1))) 1 1 := wordMat_s_pos hA v₀ (w (n + 1))
    have hrsM : 0 < (wordMat A v₀ (w (n + 1))) 1 0 + (wordMat A v₀ (w (n + 1))) 1 1 :=
      wordMat_r_add_s_pos hA v₀ (w (n + 1))
    have hs2 : 0 < (wordMat A v₀ (w (n + 2))) 1 1 := wordMat_s_pos hA v₀ (w (n + 2))
    have hrs2 : 0 < (wordMat A v₀ (w (n + 2))) 1 0 + (wordMat A v₀ (w (n + 2))) 1 1 :=
      wordMat_r_add_s_pos hA v₀ (w (n + 2))
    have hdenB1 : 0 < A (c n) (c (n + 1)) 0 1 * u n + A (c n) (c (n + 1)) 1 1 := by
      have hid : (wordMat A v₀ (w (n + 2))) 1 1 =
          (A (c n) (c (n + 1)) 0 1 * u n + A (c n) (c (n + 1)) 1 1) *
            (wordMat A v₀ (w (n + 1))) 1 1 := by
        dsimp only [u]; rw [hs2_eq]; field_simp [hsM.ne']
      exact pos_of_mul_pos_left (hid ▸ hs2) hsM.le
    have hdenB2 : 0 < (A (c n) (c (n + 1)) 0 0 + A (c n) (c (n + 1)) 0 1) * u n +
        (A (c n) (c (n + 1)) 1 0 + A (c n) (c (n + 1)) 1 1) := by
      have hid : (wordMat A v₀ (w (n + 2))) 1 0 + (wordMat A v₀ (w (n + 2))) 1 1 =
          ((A (c n) (c (n + 1)) 0 0 + A (c n) (c (n + 1)) 0 1) * u n +
            (A (c n) (c (n + 1)) 1 0 + A (c n) (c (n + 1)) 1 1)) *
            (wordMat A v₀ (w (n + 1))) 1 1 := by
        dsimp only [u]; rw [hrs.2]; field_simp [hsM.ne']
      exact pos_of_mul_pos_left (hid ▸ hrs2) hsM.le
    simp only [L, hLg1, hLg2, hLf1, hLf2, hdet2, hr2_eq, hs2_eq, lfStepRatio, u, pow_succ]
    field_simp [hdetM.ne', hsM.ne', hrsM.ne', hs2.ne', hrs2.ne', hdenB1.ne', hdenB2.ne']
    ring
  have hL_ratio : Tendsto (fun n : ℕ ↦ L (n + 2) / L (n + 1)) atTop (nhds 1) := by
    have hL1 : Tendsto (fun n : ℕ ↦ L (n + 1)) atTop (nhds d) :=
      (tendsto_add_atTop_iff_nat 1).mpr hlim
    have hL2 : Tendsto (fun n : ℕ ↦ L (n + 2)) atTop (nhds d) :=
      (tendsto_add_atTop_iff_nat 2).mpr hlim
    have hdiv : Tendsto (fun n : ℕ ↦ L (n + 2) / L (n + 1)) atTop (nhds (d / d)) :=
      hL2.div hL1 hd.ne'
    rwa [div_self hd.ne'] at hdiv
  have ht_lim : Tendsto (fun n : ℕ ↦ lfStepRatio A (c n) (c (n + 1)) (u n))
      atTop (nhds (1 / 2)) := by
    have hdiv2 : Tendsto (fun n : ℕ ↦ (L (n + 2) / L (n + 1)) / 2) atTop (nhds (1 / 2)) :=
      hL_ratio.div_const 2
    refine hdiv2.congr fun n ↦ ?_
    rw [hL_succ n]
    ring
  obtain ⟨i, j, hij⟩ := hne
  have hi_lim := tendsto_sub_lfAlpha_of_tendsto_lfStepRatio hA hu_gt ht_lim i
  have hj_lim := tendsto_sub_lfAlpha_of_tendsto_lfStepRatio hA hu_gt ht_lim j
  let Φij : ℝ → ℝ := mobiusMap (Matrix.transpose (A i j))
  have hΦ_cont : ContinuousAt Φij (lfAlpha A i) := by
    have hden_pos := hA.transpose_denom_pos i j
    simp only [Φij, mobiusMap_def]
    exact ((continuous_const.mul continuous_id).add continuous_const).continuousAt.div
      ((continuous_const.mul continuous_id).add continuous_const).continuousAt hden_pos.ne'
  have hΦ_eps : ∀ ε > 0, |Φij (lfAlpha A i) - lfAlpha A j| < ε := by
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hΦ_cont (ε / 2) (half_pos hε)
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hi_lim δ hδ_pos
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hj_lim (ε / 2) (half_pos hε)
    obtain ⟨k, hk_ge, hk_match⟩ := hdigits_norm.isUniversalDigits.frequently_word
      [i, j] (List.cons_ne_nil i [j]) (max N₁ N₂)
    have hck : c k = i := by
      simpa using hk_match ⟨0, by simp⟩
    have hck1 : c (k + 1) = j := by
      simpa using hk_match ⟨1, by simp⟩
    have h1 := hN₁ k ((le_max_left N₁ N₂).trans hk_ge)
    simp only [hck, ↓reduceIte, Real.dist_eq, sub_zero] at h1
    have h2 := hN₂ (k + 1) ((le_max_right N₁ N₂).trans (Nat.le_succ_of_le hk_ge))
    simp only [hck1, ↓reduceIte, Real.dist_eq, sub_zero] at h2
    have hΦ_uk : |Φij (u k) - Φij (lfAlpha A i)| < ε / 2 := by
      rw [← Real.dist_eq]
      exact hδ (by rwa [Real.dist_eq])
    have huk1_eq : u (k + 1) = Φij (u k) := by
      rw [hu_step k, hck, hck1]
    rw [huk1_eq] at h2
    have htri : |Φij (lfAlpha A i) - lfAlpha A j| ≤
        |Φij (u k) - Φij (lfAlpha A i)| + |Φij (u k) - lfAlpha A j| := by
      calc
        |Φij (lfAlpha A i) - lfAlpha A j|
          = |(Φij (u k) - lfAlpha A j) - (Φij (u k) - Φij (lfAlpha A i))| := by ring_nf
        _ ≤ |Φij (u k) - lfAlpha A j| + |Φij (u k) - Φij (lfAlpha A i)| := abs_sub _ _
        _ = |Φij (u k) - Φij (lfAlpha A i)| + |Φij (u k) - lfAlpha A j| := add_comm _ _
    linarith
  have heq_ij : Φij (lfAlpha A i) = lfAlpha A j := by
    by_contra hne_ij
    have hpos := abs_pos.mpr (sub_ne_zero.mpr hne_ij)
    linarith [hΦ_eps _ hpos]
  exact hij heq_ij

end TheoremLFSingular

/-! ### Theorem `\label{thm:LF}` (ii) and Remark (i): Rational closed forms and smoothness -/

section TheoremLFSmooth

private lemma lf_invariant_branches {A : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ}
    (hA : IsLFCompatibleSystem A)
    (heq : ∀ i j : Fin 2, mobiusMap (Matrix.transpose (A i j)) (lfAlpha A i) = lfAlpha A j) :
    let γ₀ := A 0 0 1 0 / A 0 0 0 0;
    let γ₁ := A 1 1 1 0 / A 1 1 0 1;
    -1 < γ₀ ∧ -1 < γ₁ ∧
      (∀ x : ℝ, lfTargetMap A 0 0 x = x / (γ₀ * x + 2)) ∧
      (∀ x : ℝ, lfTargetMap A 0 1 x =
        ((2 * γ₁ + 1) * x + 1) / ((2 * γ₁ - γ₀) * x + γ₀ + 2)) ∧
      (∀ x : ℝ, lfTargetMap A 1 0 x =
        ((γ₀ + 1) * x) / ((γ₀ * γ₁ + 2 * γ₀ - γ₁) * x + 2 * (γ₁ + 1))) ∧
      (∀ x : ℝ, lfTargetMap A 1 1 x =
        ((2 * γ₁ + 1) * x + 1) / (γ₁ * x + γ₁ + 2)) := by
  intro γ₀ γ₁
  have ha00 : 0 < A 0 0 0 0 := hA.a0_pos 0
  have ha10 : 0 < A 1 0 0 0 := hA.a0_pos 1
  have hb01 : 0 < A 0 1 0 1 := hA.b1_pos 0
  have hb11 : 0 < A 1 1 0 1 := hA.b1_pos 1
  have hd00 : 0 < A 0 0 1 1 := (hA.1 0 0).d_pos
  have hd10 : 0 < A 1 0 1 1 := (hA.1 1 0).d_pos
  have hd11 : 0 < A 1 1 1 1 := (hA.1 1 1).d_pos
  have hcd00 : 0 < A 0 0 1 0 + A 0 0 1 1 := (hA.1 0 0).c_add_d_pos
  have hcd11 : 0 < A 1 1 1 0 + A 1 1 1 1 := (hA.1 1 1).c_add_d_pos
  -- Step 1: Solve (0, 0)
  have h00_eq := heq 0 0
  simp only [mobiusMap_apply, Matrix.transpose_apply, (hA.2 0).1, zero_mul, zero_add] at h00_eq
  rw [div_eq_iff hd00.ne'] at h00_eq
  have hd00_2 : A 0 0 1 1 = 2 * A 0 0 0 0 := by
    simp only [lfAlpha_def] at h00_eq
    have hmul : A 0 0 0 0 * ((A 0 0 1 0 + A 0 0 1 1) - 2 * A 0 0 0 0) + A 0 0 0 0 * A 0 0 1 0 =
        ((A 0 0 1 0 + A 0 0 1 1) - 2 * A 0 0 0 0) * A 0 0 1 1 := by
      have h' := congrArg (· * A 0 0 0 0) h00_eq
      field_simp [ha00.ne'] at h'
      linarith
    have hfac : (A 0 0 1 0 + A 0 0 1 1 - A 0 0 0 0) * (A 0 0 1 1 - 2 * A 0 0 0 0) = 0 := by
      linarith
    have hne0 : A 0 0 1 0 + A 0 0 1 1 - A 0 0 0 0 ≠ 0 := by linarith [hA.a0_lt_c0_add_d0 0]
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact absurd h1 hne0
    · linarith
  have hα0_eq : lfAlpha A 0 = γ₀ := by
    simp only [lfAlpha_def, hd00_2, γ₀]
    field_simp [ha00.ne']
    ring
  have hγ0_gt : -1 < γ₀ := hα0_eq ▸ hA.lfAlpha_gt_neg_one 0
  have hγ0_add1 : 0 < γ₀ + 1 := by linarith
  have hγ0_add2 : 0 < γ₀ + 2 := by linarith
  -- Step 2: Solve (1, 1)
  have h11_eq := heq 1 1
  have hden11 := hA.transpose_denom_pos 1 1
  simp only [mobiusMap_apply, Matrix.transpose_apply] at h11_eq hden11
  rw [div_eq_iff hden11.ne'] at h11_eq
  have hd11_eq : A 1 1 1 1 = A 1 1 1 0 + 2 * A 1 1 0 1 := by
    rw [hA.lfAlpha_eq_div_sub_two 1] at h11_eq
    have ha11 : A 1 1 0 0 = A 1 1 1 0 + A 1 1 1 1 - A 1 1 0 1 := by linarith [(hA.2 1).2.2]
    rw [ha11] at h11_eq
    have hmul : ((A 1 1 1 0 + A 1 1 1 1 - A 1 1 0 1) * (A 1 1 1 1 - 2 * A 1 1 0 1) +
        A 1 1 0 1 * A 1 1 1 0) =
        (A 1 1 1 1 - 2 * A 1 1 0 1) * (A 1 1 1 1 - 2 * A 1 1 0 1 + A 1 1 1 1) := by
      have h' := congrArg (· * A 1 1 0 1) h11_eq
      field_simp [hb11.ne'] at h'
      linarith
    have hfac : (A 1 1 1 0 - A 1 1 1 1 + 2 * A 1 1 0 1) * (A 1 1 1 1 - A 1 1 0 1) = 0 := by
      linarith
    have hne1 : A 1 1 1 1 - A 1 1 0 1 ≠ 0 := by linarith [(hA.1 1 1).2.2.2.1]
    rcases mul_eq_zero.mp hfac with h1 | h2
    · linarith
    · exact absurd h2 hne1
  have ha11_eq : A 1 1 0 0 = 2 * A 1 1 1 0 + A 1 1 0 1 := by
    linarith [(hA.2 1).2.2, hd11_eq]
  have hα1_eq : lfAlpha A 1 = γ₁ := by
    rw [hA.lfAlpha_eq_div_sub_two 1, hd11_eq]
    dsimp only [γ₁]
    field_simp [hb11.ne']
    ring
  have hγ1_gt : -1 < γ₁ := hα1_eq ▸ hA.lfAlpha_gt_neg_one 1
  have hγ1_add1 : 0 < γ₁ + 1 := by linarith
  have hγ1_add2 : 0 < γ₁ + 2 := by linarith
  -- Step 3: Solve (0, 1)
  have hd01_eq : A 0 1 1 1 = (γ₀ + 2) * A 0 1 0 1 := by
    have hgl0 := (hA.2 0).2.1
    rw [hd00_2] at hgl0
    have hcd00_eq : A 0 0 1 0 + 2 * A 0 0 0 0 = (γ₀ + 2) * A 0 0 0 0 := by
      dsimp only [γ₀]; field_simp [ha00.ne']
    rw [hcd00_eq, div_eq_div_iff (by positivity) (hA.1 0 1).d_pos.ne'] at hgl0
    have hmul : A 0 0 0 0 * A 0 1 1 1 = A 0 0 0 0 * ((γ₀ + 2) * A 0 1 0 1) := by linarith
    exact mul_left_cancel₀ ha00.ne' hmul
  have h01_eq := heq 0 1
  have hden01 := hA.transpose_denom_pos 0 1
  simp only [mobiusMap_apply, Matrix.transpose_apply, hα0_eq, hα1_eq] at h01_eq hden01
  rw [div_eq_iff hden01.ne'] at h01_eq
  have hc01_eq : A 0 1 1 0 = (2 * γ₁ - γ₀) * A 0 1 0 1 := by
    have ha01 : A 0 1 0 0 = A 0 1 1 0 + A 0 1 1 1 - A 0 1 0 1 := by linarith [(hA.2 0).2.2]
    rw [ha01, hd01_eq] at h01_eq
    have hfac : (γ₀ + 1) * (A 0 1 1 0 - (2 * γ₁ - γ₀) * A 0 1 0 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h1 | h2
    · linarith
    · linarith
  have ha01_eq : A 0 1 0 0 = (2 * γ₁ + 1) * A 0 1 0 1 := by
    linarith [(hA.2 0).2.2, hd01_eq, hc01_eq]
  -- Step 4: Solve (1, 0)
  have hcd10_eq : A 1 0 1 0 + A 1 0 1 1 = (γ₁ + 2) * A 1 0 0 0 := by
    have hgl1 := (hA.2 1).2.1
    rw [hd11_eq] at hgl1
    have hd11_γ : A 1 1 1 0 + 2 * A 1 1 0 1 = (γ₁ + 2) * A 1 1 0 1 := by
      dsimp only [γ₁]; field_simp [hb11.ne']
    rw [hd11_γ, div_eq_div_iff (hA.1 1 0).c_add_d_pos.ne' (by positivity)] at hgl1
    have hmul : A 1 1 0 1 * (A 1 0 1 0 + A 1 0 1 1) =
        A 1 1 0 1 * ((γ₁ + 2) * A 1 0 0 0) := by linarith
    exact mul_left_cancel₀ hb11.ne' hmul
  have h10_eq := heq 1 0
  simp only [mobiusMap_apply, Matrix.transpose_apply, (hA.2 1).1, zero_mul, zero_add,
    hα0_eq, hα1_eq] at h10_eq
  rw [div_eq_iff hd10.ne'] at h10_eq
  have hd10_eq : A 1 0 1 1 = 2 * (γ₁ + 1) / (γ₀ + 1) * A 1 0 0 0 := by
    rw [div_mul_eq_mul_div, eq_div_iff hγ0_add1.ne']
    linarith
  have hc10_eq : A 1 0 1 0 = (γ₀ * γ₁ + 2 * γ₀ - γ₁) / (γ₀ + 1) * A 1 0 0 0 := by
    rw [div_mul_eq_mul_div, eq_div_iff hγ0_add1.ne']
    have hmul := congrArg (γ₀ * ·) hcd10_eq
    linarith
  refine ⟨hγ0_gt, hγ1_gt, ?_, ?_, ?_, ?_⟩
  · intro x
    simp only [lfTargetMap_apply, mobiusMap_apply, (hA.2 0).1, hd00_2, add_zero]
    by_cases hden : γ₀ * x + 2 = 0
    · have hdenA : A 0 0 1 0 * x + 2 * A 0 0 0 0 = 0 := by
        dsimp only [γ₀] at hden
        have hmul := congrArg (· * A 0 0 0 0) hden
        simp only [zero_mul] at hmul
        field_simp [ha00.ne'] at hmul
        linarith
      simp [hden, hdenA]
    · dsimp only [γ₀] at hden ⊢
      field_simp [ha00.ne', hden]
  · intro x
    simp only [lfTargetMap_apply, mobiusMap_apply, ha01_eq, hc01_eq, hd01_eq]
    by_cases hden : (2 * γ₁ - γ₀) * x + γ₀ + 2 = 0
    · have hdenA : (2 * γ₁ - γ₀) * A 0 1 0 1 * x + (γ₀ + 2) * A 0 1 0 1 = 0 := by
        calc
          (2 * γ₁ - γ₀) * A 0 1 0 1 * x + (γ₀ + 2) * A 0 1 0 1
            = ((2 * γ₁ - γ₀) * x + γ₀ + 2) * A 0 1 0 1 := by ring
          _ = 0 := by rw [hden, zero_mul]
      simp [hden, hdenA]
    · field_simp [hb01.ne', hden]
      ring
  · intro x
    simp only [lfTargetMap_apply, mobiusMap_apply, (hA.2 1).1, hc10_eq, hd10_eq, add_zero]
    by_cases hden : (γ₀ * γ₁ + 2 * γ₀ - γ₁) * x + 2 * (γ₁ + 1) = 0
    · have hdenA : (γ₀ * γ₁ + 2 * γ₀ - γ₁) / (γ₀ + 1) * A 1 0 0 0 * x +
          2 * (γ₁ + 1) / (γ₀ + 1) * A 1 0 0 0 = 0 := by
        calc
          (γ₀ * γ₁ + 2 * γ₀ - γ₁) / (γ₀ + 1) * A 1 0 0 0 * x +
              2 * (γ₁ + 1) / (γ₀ + 1) * A 1 0 0 0
            = ((γ₀ * γ₁ + 2 * γ₀ - γ₁) * x + 2 * (γ₁ + 1)) * (A 1 0 0 0 / (γ₀ + 1)) := by ring
          _ = 0 := by rw [hden, zero_mul]
      simp [hden, hdenA]
    · field_simp [ha10.ne', hγ0_add1.ne', hden]
  · intro x
    simp only [lfTargetMap_apply, mobiusMap_apply, ha11_eq, hd11_eq]
    by_cases hden : γ₁ * x + γ₁ + 2 = 0
    · have hdenA : A 1 1 1 0 * x + (A 1 1 1 0 + 2 * A 1 1 0 1) = 0 := by
        dsimp only [γ₁] at hden
        have hmul := congrArg (· * A 1 1 0 1) hden
        simp only [zero_mul] at hmul
        field_simp [hb11.ne'] at hmul
        linarith
      simp [hden, hdenA]
    · dsimp only [γ₁] at hden ⊢
      field_simp [hb11.ne', hden]
      congr 1
      ring

/-- **Theorem `\label{thm:LF}` (ii)** (scale-invariant form): if
$\Phi(A_{i,j}^\top; \alpha_i) = \alpha_j$ for every $i, j \in \{0, 1\}$, then setting
$\gamma_0 = c_{0,0}/a_{0,0}$ and $\gamma_1 = c_{1,1}/b_{1,1}$, the solutions on $[0, 1]$ are given
by `\eqref{eq:solution-ac}`:
$\varphi_0(x) = \frac{x}{-\gamma_0 x + 1 + \gamma_0}$ and
$\varphi_1(x) = \frac{x}{-\gamma_1 x + 1 + \gamma_1}$,
and both $\varphi_0$ and $\varphi_1$ are smooth (`ContDiffOn ℝ ⊤`) on $[0, 1]$. -/
theorem lf_conjSol_eq_rational
    {φ : ℝ → ℝ} {f : Fin 2 → Fin 2 → ℝ → ℝ}
    {A : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ}
    (hf : IsCompatibleSystem φ f) (hg : IsCompatibleSystem φ (lfTargetMap A))
    (hA : IsLFCompatibleSystem A)
    (hf0 : ∀ i : Fin 2, ∀ x : ℝ, f i 0 x = x / 2)
    (hf1 : ∀ i : Fin 2, ∀ x : ℝ, f i 1 x = (x + 1) / 2)
    (heq : ∀ i j : Fin 2, mobiusMap (Matrix.transpose (A i j)) (lfAlpha A i) = lfAlpha A j) :
    let γ₀ := A 0 0 1 0 / A 0 0 0 0;
    let γ₁ := A 1 1 1 0 / A 1 1 0 1;
    (∀ x ∈ Set.Icc (0 : ℝ) 1,
      conjSol φ f (lfTargetMap A) 0 x = x / (-γ₀ * x + 1 + γ₀)) ∧
    (∀ x ∈ Set.Icc (0 : ℝ) 1,
      conjSol φ f (lfTargetMap A) 1 x = x / (-γ₁ * x + 1 + γ₁)) ∧
    ContDiffOn ℝ ⊤ (conjSol φ f (lfTargetMap A) 0) (Set.Icc (0 : ℝ) 1) ∧
    ContDiffOn ℝ ⊤ (conjSol φ f (lfTargetMap A) 1) (Set.Icc (0 : ℝ) 1) := by
  intro γ₀ γ₁
  obtain ⟨hγ0_gt, hγ1_gt, hg00, hg01, hg10, hg11⟩ := lf_invariant_branches hA heq
  change -1 < γ₀ at hγ0_gt
  change -1 < γ₁ at hγ1_gt
  change ∀ x : ℝ, lfTargetMap A 0 0 x = x / (γ₀ * x + 2) at hg00
  change ∀ x : ℝ, lfTargetMap A 0 1 x =
    ((2 * γ₁ + 1) * x + 1) / ((2 * γ₁ - γ₀) * x + γ₀ + 2) at hg01
  change ∀ x : ℝ, lfTargetMap A 1 0 x =
    ((γ₀ + 1) * x) / ((γ₀ * γ₁ + 2 * γ₀ - γ₁) * x + 2 * (γ₁ + 1)) at hg10
  change ∀ x : ℝ, lfTargetMap A 1 1 x =
    ((2 * γ₁ + 1) * x + 1) / (γ₁ * x + γ₁ + 2) at hg11
  clear_value γ₀ γ₁
  let ψ : Fin 2 → ℝ → ℝ := fun i x ↦
    if i = 0 then x / (-γ₀ * x + 1 + γ₀) else x / (-γ₁ * x + 1 + γ₁)
  have hden0 : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < -γ₀ * x + 1 + γ₀ := fun x hx ↦ by
    have h1 : 0 < γ₀ + 1 := by linarith
    have hid : -γ₀ * x + 1 + γ₀ = (γ₀ + 1) * (1 - x) + x := by ring
    rw [hid]
    rcases eq_or_lt_of_le hx.1 with rfl | hxpos
    · linarith
    · exact add_pos_of_nonneg_of_pos (mul_nonneg h1.le (sub_nonneg.mpr hx.2)) hxpos
  have hden1 : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < -γ₁ * x + 1 + γ₁ := fun x hx ↦ by
    have h1 : 0 < γ₁ + 1 := by linarith
    have hid : -γ₁ * x + 1 + γ₁ = (γ₁ + 1) * (1 - x) + x := by ring
    rw [hid]
    rcases eq_or_lt_of_le hx.1 with rfl | hxpos
    · linarith
    · exact add_pos_of_nonneg_of_pos (mul_nonneg h1.le (sub_nonneg.mpr hx.2)) hxpos
  have hden0_cont : ContinuousOn (fun x : ℝ ↦ -γ₀ * x + 1 + γ₀) (Set.Icc 0 1) :=
    ((continuousOn_const.mul continuousOn_id).add continuousOn_const).add continuousOn_const
  have hden1_cont : ContinuousOn (fun x : ℝ ↦ -γ₁ * x + 1 + γ₁) (Set.Icc 0 1) :=
    ((continuousOn_const.mul continuousOn_id).add continuousOn_const).add continuousOn_const
  have hψ_cont : ∀ i : Fin 2, ContinuousOn (ψ i) (Set.Icc (0 : ℝ) 1) := by
    intro i; rcases fin_two_cases i with rfl | rfl
    · exact continuousOn_id.div hden0_cont fun x hx ↦ (hden0 x hx).ne'
    · exact continuousOn_id.div hden1_cont fun x hx ↦ (hden1 x hx).ne'
  have hψ_zero : ∀ i : Fin 2, ψ i 0 = 0 := fun i ↦ by
    rcases fin_two_cases i with rfl | rfl <;> simp [ψ]
  have hψ_one : ∀ i : Fin 2, ψ i 1 = 1 := by
    intro i; rcases fin_two_cases i with rfl | rfl
    · simp only [ψ, ↓reduceIte]; rw [show -γ₀ * 1 + 1 + γ₀ = 1 by ring, div_one]
    · simp only [ψ, one_ne_zero, ↓reduceIte]; rw [show -γ₁ * 1 + 1 + γ₁ = 1 by ring, div_one]
  have hψ_mem : ∀ (i : Fin 2), ∀ x ∈ Set.Icc (0 : ℝ) 1, ψ i x ∈ Set.Icc (0 : ℝ) 1 := by
    intro i x hx; rcases fin_two_cases i with rfl | rfl
    · simp only [ψ, ↓reduceIte]
      have hd := hden0 x hx
      have h1 : 0 < γ₀ + 1 := by linarith
      have hle : x ≤ -γ₀ * x + 1 + γ₀ := by
        have hdiff : -γ₀ * x + 1 + γ₀ - x = (γ₀ + 1) * (1 - x) := by ring
        have hnn : 0 ≤ (γ₀ + 1) * (1 - x) := mul_nonneg h1.le (sub_nonneg.mpr hx.2)
        linarith
      exact ⟨div_nonneg hx.1 hd.le, (div_le_one hd).mpr hle⟩
    · simp only [ψ, one_ne_zero, ↓reduceIte]
      have hd := hden1 x hx
      have h1 : 0 < γ₁ + 1 := by linarith
      have hle : x ≤ -γ₁ * x + 1 + γ₁ := by
        have hdiff : -γ₁ * x + 1 + γ₁ - x = (γ₁ + 1) * (1 - x) := by ring
        have hnn : 0 ≤ (γ₁ + 1) * (1 - x) := mul_nonneg h1.le (sub_nonneg.mpr hx.2)
        linarith
      exact ⟨div_nonneg hx.1 hd.le, (div_le_one hd).mpr hle⟩
  have hψ_fe : ∀ (i j : Fin 2), ∀ x ∈ Set.Icc (0 : ℝ) 1,
      lfTargetMap A i j (ψ j x) = ψ i (f i j x) := by
    intro i j x hx
    have hmem_j := hψ_mem j x hx
    have hden_f : ∀ k : Fin 2, (if k = 0 then -γ₀ else -γ₁) * f i j x + 1 +
        (if k = 0 then γ₀ else γ₁) ≠ 0 := by
      intro k; have hfx := hf.mapsTo i j hx
      rcases fin_two_cases k with rfl | rfl
      · simpa using (hden0 (f i j x) hfx).ne'
      · simpa using (hden1 (f i j x) hfx).ne'
    rcases fin_two_cases i with rfl | rfl <;> rcases fin_two_cases j with rfl | rfl
    · rw [hg00, hf0]
      have hd0 := (hden0 x hx).ne'
      have hdf : -γ₀ * (x / 2) + 1 + γ₀ ≠ 0 := by simpa [hf0] using hden_f 0
      have hden_lhs : γ₀ * ψ 0 x + 2 ≠ 0 := by
        have h1 : 0 < γ₀ + 1 := by linarith
        exact (show 0 < γ₀ * ψ 0 x + 2 by nlinarith [hmem_j.1, hmem_j.2]).ne'
      simp only [ψ, ↓reduceIte] at hden_lhs ⊢
      set D := -γ₀ * x + 1 + γ₀
      have hsub : γ₀ * (x / D) + 2 = (γ₀ * x + 2 * D) / D := by
        rw [mul_div_assoc', div_add' _ _ _ hd0]
      rw [hsub, div_div_div_cancel_right₀ hd0]
      have hden_l' : γ₀ * x + 2 * D ≠ 0 := by
        intro h0
        apply hden_lhs
        rw [hsub, h0, zero_div]
      rw [div_eq_div_iff hden_l' hdf]
      dsimp only [D]
      ring
    · rw [hg01, hf1]
      have hd1 := (hden1 x hx).ne'
      have hdf : -γ₀ * ((x + 1) / 2) + 1 + γ₀ ≠ 0 := by simpa [hf1] using hden_f 0
      have hden_lhs : (2 * γ₁ - γ₀) * ψ 1 x + γ₀ + 2 ≠ 0 := by
        have h1 : 0 < γ₁ + 1 := by linarith
        have h2 : 0 < γ₀ + 2 := by linarith
        have hid : (2 * γ₁ - γ₀) * ψ 1 x + γ₀ + 2 =
            2 * (γ₁ + 1) * ψ 1 x + (γ₀ + 2) * (1 - ψ 1 x) := by ring
        have hpos : 0 < (2 * γ₁ - γ₀) * ψ 1 x + γ₀ + 2 := by
          rw [hid]
          rcases eq_or_lt_of_le hmem_j.1 with h0 | hp
          · rw [← h0]; linarith
          · exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) hp)
              (mul_nonneg h2.le (sub_nonneg.mpr hmem_j.2))
        exact hpos.ne'
      simp only [ψ, one_ne_zero, ↓reduceIte] at hden_lhs ⊢
      set D := -γ₁ * x + 1 + γ₁
      have hnum : (2 * γ₁ + 1) * (x / D) + 1 = ((2 * γ₁ + 1) * x + D) / D := by
        rw [mul_div_assoc', div_add' _ _ _ hd1, one_mul]
      have hden : (2 * γ₁ - γ₀) * (x / D) + γ₀ + 2 =
          ((2 * γ₁ - γ₀) * x + (γ₀ + 2) * D) / D := by
        calc
          (2 * γ₁ - γ₀) * (x / D) + γ₀ + 2 = (2 * γ₁ - γ₀) * x / D + (γ₀ + 2) := by ring
          _ = ((2 * γ₁ - γ₀) * x + (γ₀ + 2) * D) / D := div_add' _ _ _ hd1
      rw [hnum, hden, div_div_div_cancel_right₀ hd1]
      have hden_l' : (2 * γ₁ - γ₀) * x + (γ₀ + 2) * D ≠ 0 := by
        intro h0
        apply hden_lhs
        rw [hden, h0, zero_div]
      rw [div_eq_div_iff hden_l' hdf]
      dsimp only [D]
      ring
    · rw [hg10, hf0]
      have hd0 := (hden0 x hx).ne'
      have hdf : -γ₁ * (x / 2) + 1 + γ₁ ≠ 0 := by simpa [hf0] using hden_f 1
      have hden_lhs : (γ₀ * γ₁ + 2 * γ₀ - γ₁) * ψ 0 x + 2 * (γ₁ + 1) ≠ 0 := by
        have h1 : 0 < γ₁ + 1 := by linarith
        have hprod : 0 < (γ₀ + 1) * (γ₁ + 2) := mul_pos (by linarith) (by linarith)
        have hid : (γ₀ * γ₁ + 2 * γ₀ - γ₁) * ψ 0 x + 2 * (γ₁ + 1) =
            (γ₀ + 1) * (γ₁ + 2) * ψ 0 x + 2 * (γ₁ + 1) * (1 - ψ 0 x) := by ring
        have hpos : 0 < (γ₀ * γ₁ + 2 * γ₀ - γ₁) * ψ 0 x + 2 * (γ₁ + 1) := by
          rw [hid]
          rcases eq_or_lt_of_le hmem_j.1 with h0 | hp
          · rw [← h0]; linarith
          · exact add_pos_of_pos_of_nonneg (mul_pos hprod hp)
              (mul_nonneg (by linarith) (sub_nonneg.mpr hmem_j.2))
        exact hpos.ne'
      simp only [ψ, one_ne_zero, ↓reduceIte] at hden_lhs ⊢
      set D := -γ₀ * x + 1 + γ₀
      have hnum : (γ₀ + 1) * (x / D) = ((γ₀ + 1) * x) / D := mul_div_assoc' _ _ _
      have hden : (γ₀ * γ₁ + 2 * γ₀ - γ₁) * (x / D) + 2 * (γ₁ + 1) =
          ((γ₀ * γ₁ + 2 * γ₀ - γ₁) * x + 2 * (γ₁ + 1) * D) / D := by
        rw [mul_div_assoc', div_add' _ _ _ hd0]
      rw [hnum, hden, div_div_div_cancel_right₀ hd0]
      have hden_l' : (γ₀ * γ₁ + 2 * γ₀ - γ₁) * x + 2 * (γ₁ + 1) * D ≠ 0 := by
        intro h0
        apply hden_lhs
        rw [hden, h0, zero_div]
      rw [div_eq_div_iff hden_l' hdf]
      dsimp only [D]
      ring
    · rw [hg11, hf1]
      have hd1 := (hden1 x hx).ne'
      have hdf : -γ₁ * ((x + 1) / 2) + 1 + γ₁ ≠ 0 := by simpa [hf1] using hden_f 1
      have hden_lhs : γ₁ * ψ 1 x + γ₁ + 2 ≠ 0 := by
        have h1 : 0 < γ₁ + 1 := by linarith
        exact (show 0 < γ₁ * ψ 1 x + γ₁ + 2 by nlinarith [hmem_j.1, hmem_j.2]).ne'
      simp only [ψ, one_ne_zero, ↓reduceIte] at hden_lhs ⊢
      set D := -γ₁ * x + 1 + γ₁
      have hnum : (2 * γ₁ + 1) * (x / D) + 1 = ((2 * γ₁ + 1) * x + D) / D := by
        rw [mul_div_assoc', div_add' _ _ _ hd1, one_mul]
      have hden : γ₁ * (x / D) + γ₁ + 2 = (γ₁ * x + (γ₁ + 2) * D) / D := by
        calc
          γ₁ * (x / D) + γ₁ + 2 = γ₁ * x / D + (γ₁ + 2) := by ring
          _ = (γ₁ * x + (γ₁ + 2) * D) / D := div_add' _ _ _ hd1
      rw [hnum, hden, div_div_div_cancel_right₀ hd1]
      have hden_l' : γ₁ * x + (γ₁ + 2) * D ≠ 0 := by
        intro h0
        apply hden_lhs
        rw [hden, h0, zero_div]
      rw [div_eq_div_iff hden_l' hdf]
      dsimp only [D]
      ring
  have hsol0 : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      conjSol φ f (lfTargetMap A) 0 x = x / (-γ₀ * x + 1 + γ₀) := fun x hx ↦
    (conjSol_unique hf hg ψ hψ_cont hψ_zero hψ_one hψ_fe 0 hx).symm
  have hsol1 : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      conjSol φ f (lfTargetMap A) 1 x = x / (-γ₁ * x + 1 + γ₁) := fun x hx ↦
    (conjSol_unique hf hg ψ hψ_cont hψ_zero hψ_one hψ_fe 1 hx).symm
  refine ⟨hsol0, hsol1,
    (contDiffOn_id.div (((contDiffOn_const.mul contDiffOn_id).add contDiffOn_const).add
      contDiffOn_const) fun x hx ↦ (hden0 x hx).ne').congr hsol0,
    (contDiffOn_id.div (((contDiffOn_const.mul contDiffOn_id).add contDiffOn_const).add
      contDiffOn_const) fun x hx ↦ (hden1 x hx).ne').congr hsol1⟩

/-- **Theorem `\label{thm:LF}` (ii)** (normalized form `\eqref{eq:solution-ac}`): under the
normalization $a_{0,0} = b_{1,1} = 1$,
$\varphi_0(x) = \frac{x}{-c_{0,0} x + 1 + c_{0,0}}$ and
$\varphi_1(x) = \frac{x}{-c_{1,1} x + 1 + c_{1,1}}$ on $[0, 1]$, and both are smooth
(`ContDiffOn ℝ ⊤`) on $[0, 1]$. -/
theorem lf_conjSol_eq_rational_normalized
    {φ : ℝ → ℝ} {f : Fin 2 → Fin 2 → ℝ → ℝ}
    {A : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ}
    (hf : IsCompatibleSystem φ f) (hg : IsCompatibleSystem φ (lfTargetMap A))
    (hA : IsLFCompatibleSystem A)
    (hf0 : ∀ i : Fin 2, ∀ x : ℝ, f i 0 x = x / 2)
    (hf1 : ∀ i : Fin 2, ∀ x : ℝ, f i 1 x = (x + 1) / 2)
    (heq : ∀ i j : Fin 2, mobiusMap (Matrix.transpose (A i j)) (lfAlpha A i) = lfAlpha A j)
    (ha00 : A 0 0 0 0 = 1) (hb11 : A 1 1 0 1 = 1) :
    (∀ x ∈ Set.Icc (0 : ℝ) 1,
      conjSol φ f (lfTargetMap A) 0 x = x / (-A 0 0 1 0 * x + 1 + A 0 0 1 0)) ∧
    (∀ x ∈ Set.Icc (0 : ℝ) 1,
      conjSol φ f (lfTargetMap A) 1 x = x / (-A 1 1 1 0 * x + 1 + A 1 1 1 0)) ∧
    ContDiffOn ℝ ⊤ (conjSol φ f (lfTargetMap A) 0) (Set.Icc (0 : ℝ) 1) ∧
    ContDiffOn ℝ ⊤ (conjSol φ f (lfTargetMap A) 1) (Set.Icc (0 : ℝ) 1) := by
  simpa [ha00, hb11] using lf_conjSol_eq_rational hf hg hA hf0 hf1 heq

/-- **Remark (i)** (`\label{sec:LF}`, line 498): when $A_{0,0} = A_{1,0}$ and $A_{0,1} = A_{1,1}$,
the two solution components coincide ($\varphi_0 = \varphi_1$) and satisfy the single-indexed
conjugate functional equation `\eqref{eq:ordinal-dR}` with dichotomy determined by whether
$\Phi(A_{0,j}^\top; \alpha_0) = \alpha_0$ for $j \in \{0, 1\}$. -/
theorem lf_conjSol_singleIndexed
    {φ : ℝ → ℝ} {f : Fin 2 → Fin 2 → ℝ → ℝ}
    {A : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ}
    (hf : IsCompatibleSystem φ f) (hg : IsCompatibleSystem φ (lfTargetMap A))
    (hA : IsLFCompatibleSystem A)
    (hf0 : ∀ i : Fin 2, ∀ x : ℝ, f i 0 x = x / 2)
    (hf1 : ∀ i : Fin 2, ∀ x : ℝ, f i 1 x = (x + 1) / 2)
    (hsingle0 : A 0 0 = A 1 0) (hsingle1 : A 0 1 = A 1 1) :
    conjSol φ f (lfTargetMap A) 0 = conjSol φ f (lfTargetMap A) 1 ∧
      ((∃ j : Fin 2, mobiusMap (Matrix.transpose (A 0 j)) (lfAlpha A 0) ≠ lfAlpha A 0) →
        IsSingularOnUnitInterval (conjSol φ f (lfTargetMap A) 0)) ∧
      ((∀ j : Fin 2, mobiusMap (Matrix.transpose (A 0 j)) (lfAlpha A 0) = lfAlpha A 0) →
        let γ₀ := A 0 0 1 0 / A 0 0 0 0
        (∀ x ∈ Set.Icc (0 : ℝ) 1,
          conjSol φ f (lfTargetMap A) 0 x = x / (-γ₀ * x + 1 + γ₀)) ∧
        ContDiffOn ℝ ⊤ (conjSol φ f (lfTargetMap A) 0) (Set.Icc (0 : ℝ) 1)) := by
  have hsingle_f : ∀ i j : Fin 2, f i j = f 0 j := fun i j ↦ by
    ext x; fin_cases i <;> fin_cases j <;> simp [hf0, hf1]
  have hmat_eq : ∀ i j : Fin 2, A i j = A 0 j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [hsingle0, hsingle1]
  have hsingle_g : ∀ i j : Fin 2, lfTargetMap A i j = lfTargetMap A 0 j := fun i j ↦ by
    ext x; simp only [lfTargetMap_apply, hmat_eq i j]
  have hα_eq : lfAlpha A 1 = lfAlpha A 0 := by simp [lfAlpha_def, hsingle0]
  refine ⟨(conjSol_eq_of_singleIndexed hf hg hsingle_f hsingle_g).1, ?_, ?_⟩
  · rintro ⟨j, hj⟩
    refine lf_conjSol_isSingular hf hg hA hf0 hf1 ⟨0, j, ?_⟩ 0
    rcases fin_two_cases j with rfl | rfl
    · exact hj
    · exact hα_eq ▸ hj
  · intro hall
    have hall2 : ∀ i j : Fin 2,
        mobiusMap (Matrix.transpose (A i j)) (lfAlpha A i) = lfAlpha A j := by
      intro i j
      rw [hmat_eq i j]
      rcases fin_two_cases i with rfl | rfl <;> rcases fin_two_cases j with rfl | rfl
      · exact hall 0
      · rw [hα_eq]; exact hall 1
      · rw [hα_eq]; exact hall 0
      · rw [hα_eq]; exact hall 1
    obtain ⟨h0, _, hs0, _⟩ := lf_conjSol_eq_rational hf hg hA hf0 hf1 hall2
    exact ⟨h0, hs0⟩

end TheoremLFSmooth

end Papers.arxiv_2603_21536
