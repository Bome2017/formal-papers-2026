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

public import Papers.arxiv_2603_21536.Singularity

/-!
# Affine Graph-Directed Conjugate Equations (Section 3)

This module formalizes Section 3 of Kazuki Okamura, *Singularity for
graph-directed conjugate equations indexed by a two-vertex digraph* (`arXiv:2603.21536v1`),
establishing that for two affine compatible systems on $[0, 1]$ with slopes $p_0, p_1 \in (0, 1)$
and $q_0, q_1 \in (0, 1)$, both components $\varphi_0$ and $\varphi_1$ of the canonical solution
are singular whenever $(p_0, p_1) \ne (q_0, q_1)$, whereas $\varphi_i(x) = x$ on $[0, 1]$ when
$(p_0, p_1) = (q_0, q_1)$.

## Main declarations

* `affineWeight`, `affineSystem`: affine branch weights $p_{i,0} = p_i$, $p_{i,1} = 1 - p_i$
  and transformations $f_{i,0}(x) = p_i x$, $f_{i,1}(x) = (1 - p_i) x + p_i$.
* `affineBranchRate`, `affineContractionRate`, `affineComparison`,
  `isCompatibleSystem_affineSystem`: linear Matkowski–Rus comparison function for affine systems.
* `stateSeq`, `wordWeight`, `cylinderLength_affineSystem`, `cylinderLength_affineSystem_div`:
  exact product formula for affine cylinder lengths and their ratios.
* `affineRatioSet`, `stepRatio_eventually_eq_one`, `eventuallyConstSeq`,
  `countable_eventuallyConstSeq`: finiteness of the step-ratio set $\mathscr{R}$ and countability
  of the eventually constant coding set $\mathcal{A}_0$.
* `affine_conjSol_eq_self`, `affine_conjSol_isSingular`, `affine_conjSol_eq_self_canonical`,
  `affine_conjSol_isSingular_canonical`: dichotomy between the identity solution and singularity
  for affine graph-directed conjugate equations.

## Source correspondence

* `singu-gdR-arXiv-v1.tex`:
  * `\label{thm:affine}` — `affine_conjSol_eq_self`, `affine_conjSol_isSingular`,
    `affine_conjSol_eq_self_canonical`, `affine_conjSol_isSingular_canonical`
  * `\label{eq:lim-ratio}` — `stepRatio_eventually_eq_one`

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2603_21536

private lemma fin_two_cases (b : Fin 2) : b = 0 ∨ b = 1 := by
  omega

/-! ### Affine branch weights, maps, and compatibility -/

section AffineDefinitions

/-- Affine branch slope $p_{i,0} = p_i$ and $p_{i,1} = 1 - p_i$ (`\label{sec:affine}`, line 256). -/
def affineWeight (p : Fin 2 → ℝ) (i j : Fin 2) : ℝ :=
  if j = 0 then p i else 1 - p i

/-- Unfolding identity for `affineWeight`. -/
theorem affineWeight_def (p : Fin 2 → ℝ) (i j : Fin 2) :
    affineWeight p i j = if j = 0 then p i else 1 - p i :=
  rfl

/-- Evaluation of `affineWeight` at `j = 0`. -/
@[simp]
theorem affineWeight_zero (p : Fin 2 → ℝ) (i : Fin 2) :
    affineWeight p i 0 = p i :=
  rfl

/-- Evaluation of `affineWeight` at `j = 1`. -/
@[simp]
theorem affineWeight_one (p : Fin 2 → ℝ) (i : Fin 2) :
    affineWeight p i 1 = 1 - p i :=
  rfl

/-- Each affine branch slope is strictly positive when $p_i \in (0, 1)$. -/
theorem affineWeight_pos {p : Fin 2 → ℝ} (hp : ∀ i : Fin 2, p i ∈ Set.Ioo (0 : ℝ) 1)
    (i j : Fin 2) : 0 < affineWeight p i j := by
  rcases fin_two_cases j with rfl | rfl
  · exact (hp i).1
  · exact sub_pos.mpr (hp i).2

/-- Each affine branch slope is strictly less than $1$ when $p_i \in (0, 1)$. -/
theorem affineWeight_lt_one {p : Fin 2 → ℝ} (hp : ∀ i : Fin 2, p i ∈ Set.Ioo (0 : ℝ) 1)
    (i j : Fin 2) : affineWeight p i j < 1 := by
  rcases fin_two_cases j with rfl | rfl
  · exact (hp i).2
  · simp only [affineWeight_one]
    linarith [(hp i).1]

/-- Affine transformation system $f_{i,0}(x) = p_i x$ and $f_{i,1}(x) = (1 - p_i) x + p_i$
(`\label{sec:affine}`, lines 243–245). -/
def affineSystem (p : Fin 2 → ℝ) (i j : Fin 2) (x : ℝ) : ℝ :=
  if j = 0 then p i * x else (1 - p i) * x + p i

/-- Unfolding identity for `affineSystem`. -/
theorem affineSystem_def (p : Fin 2 → ℝ) (i j : Fin 2) (x : ℝ) :
    affineSystem p i j x = if j = 0 then p i * x else (1 - p i) * x + p i :=
  rfl

/-- Evaluation of `affineSystem` on the left branch `j = 0`. -/
@[simp]
theorem affineSystem_zero (p : Fin 2 → ℝ) (i : Fin 2) (x : ℝ) :
    affineSystem p i 0 x = p i * x :=
  rfl

/-- Evaluation of `affineSystem` on the right branch `j = 1`. -/
@[simp]
theorem affineSystem_one (p : Fin 2 → ℝ) (i : Fin 2) (x : ℝ) :
    affineSystem p i 1 x = (1 - p i) * x + p i :=
  rfl

/-- Difference formula $f_{i,j}(y) - f_{i,j}(x) = p_{i,j} (y - x)$ for affine branches. -/
theorem affineSystem_sub (p : Fin 2 → ℝ) (i j : Fin 2) (x y : ℝ) :
    affineSystem p i j y - affineSystem p i j x = affineWeight p i j * (y - x) := by
  rcases fin_two_cases j with rfl | rfl
  · simp only [affineSystem_zero, affineWeight_zero]
    ring
  · simp only [affineSystem_one, affineWeight_one]
    ring

/-- Maximum branch slope $\max_{i,j} p_{i,j}$ of a single affine system. -/
def affineBranchRate (p : Fin 2 → ℝ) : ℝ :=
  max (max (p 0) (1 - p 0)) (max (p 1) (1 - p 1))

/-- Unfolding identity for `affineBranchRate`. -/
theorem affineBranchRate_def (p : Fin 2 → ℝ) :
    affineBranchRate p = max (max (p 0) (1 - p 0)) (max (p 1) (1 - p 1)) :=
  rfl

/-- Every branch slope $p_{i,j}$ is bounded above by `affineBranchRate p`. -/
theorem affineWeight_le_affineBranchRate (p : Fin 2 → ℝ) (i j : Fin 2) :
    affineWeight p i j ≤ affineBranchRate p := by
  rcases fin_two_cases i with rfl | rfl <;> rcases fin_two_cases j with rfl | rfl
  · exact (le_max_left _ _).trans (le_max_left _ _)
  · exact (le_max_right _ _).trans (le_max_left _ _)
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)

/-- `affineBranchRate p` is nonnegative when $p_i \in (0, 1)$. -/
theorem affineBranchRate_nonneg {p : Fin 2 → ℝ} (hp : ∀ i : Fin 2, p i ∈ Set.Ioo (0 : ℝ) 1) :
    0 ≤ affineBranchRate p :=
  (affineWeight_pos hp 0 0).le.trans (affineWeight_le_affineBranchRate p 0 0)

/-- `affineBranchRate p` is strictly less than $1$ when $p_i \in (0, 1)$. -/
theorem affineBranchRate_lt_one {p : Fin 2 → ℝ} (hp : ∀ i : Fin 2, p i ∈ Set.Ioo (0 : ℝ) 1) :
    affineBranchRate p < 1 := by
  rw [affineBranchRate_def, max_lt_iff, max_lt_iff, max_lt_iff]
  exact ⟨⟨(hp 0).2, by linarith [(hp 0).1]⟩, ⟨(hp 1).2, by linarith [(hp 1).1]⟩⟩

/-- Common contraction factor $\max_{i,j} \max(p_{i,j}, q_{i,j}) \in [0, 1)$ for two affine
systems. -/
def affineContractionRate (p q : Fin 2 → ℝ) : ℝ :=
  max (affineBranchRate p) (affineBranchRate q)

/-- Unfolding identity for `affineContractionRate`. -/
theorem affineContractionRate_def (p q : Fin 2 → ℝ) :
    affineContractionRate p q = max (affineBranchRate p) (affineBranchRate q) :=
  rfl

/-- `affineContractionRate p q` is nonnegative when $p_i, q_i \in (0, 1)$. -/
theorem affineContractionRate_nonneg {p q : Fin 2 → ℝ}
    (hp : ∀ i : Fin 2, p i ∈ Set.Ioo (0 : ℝ) 1) :
    0 ≤ affineContractionRate p q :=
  (affineBranchRate_nonneg hp).trans (le_max_left _ _)

/-- `affineContractionRate p q` is strictly less than $1$ when $p_i, q_i \in (0, 1)$. -/
theorem affineContractionRate_lt_one {p q : Fin 2 → ℝ}
    (hp : ∀ i : Fin 2, p i ∈ Set.Ioo (0 : ℝ) 1)
    (hq : ∀ i : Fin 2, q i ∈ Set.Ioo (0 : ℝ) 1) :
    affineContractionRate p q < 1 :=
  max_lt (affineBranchRate_lt_one hp) (affineBranchRate_lt_one hq)

/-- Canonical linear comparison function $t \mapsto c \, t$ with
$c = \mathrm{affineContractionRate}(p, q)$. -/
def affineComparison (p q : Fin 2 → ℝ) (t : ℝ) : ℝ :=
  affineContractionRate p q * t

/-- Unfolding identity for `affineComparison`. -/
theorem affineComparison_def (p q : Fin 2 → ℝ) :
    affineComparison p q = fun t : ℝ ↦ affineContractionRate p q * t :=
  rfl

/-- Evaluation formula for `affineComparison`. -/
@[simp]
theorem affineComparison_apply (p q : Fin 2 → ℝ) (t : ℝ) :
    affineComparison p q t = affineContractionRate p q * t :=
  rfl

/-- `affineComparison p q` is a Matkowski–Rus comparison function whenever $p_i, q_i \in (0, 1)$. -/
theorem isComparisonFunction_affineComparison {p q : Fin 2 → ℝ}
    (hp : ∀ i : Fin 2, p i ∈ Set.Ioo (0 : ℝ) 1)
    (hq : ∀ i : Fin 2, q i ∈ Set.Ioo (0 : ℝ) 1) :
    IsComparisonFunction (affineComparison p q) := by
  rw [affineComparison_def]
  exact isComparisonFunction_const_mul (affineContractionRate_nonneg hp)
    (affineContractionRate_lt_one hp hq)

/-- Any affine system with $p_i \in (0, 1)$ is a compatible system with respect to any linear
comparison function $t \mapsto c \, t$ whose rate $c \in [0, 1)$ dominates `affineBranchRate p`. -/
theorem isCompatibleSystem_affineSystem_of_le {p : Fin 2 → ℝ}
    (hp : ∀ i : Fin 2, p i ∈ Set.Ioo (0 : ℝ) 1) {c : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c < 1) (hrc : affineBranchRate p ≤ c) :
    IsCompatibleSystem (fun t : ℝ ↦ c * t) (affineSystem p) := by
  have hcomp : IsComparisonFunction (fun t : ℝ ↦ c * t) :=
    isComparisonFunction_const_mul hc0 hc1
  refine ⟨hcomp, ?_, ?_, ?_, ?_⟩
  · intro i j x hx
    have hw0 : 0 ≤ affineWeight p i j := (affineWeight_pos hp i j).le
    have h0 : affineSystem p i j 0 = if j = 0 then 0 else p i := by
      rcases fin_two_cases j with rfl | rfl <;> simp
    have h1 : affineSystem p i j 1 = if j = 0 then p i else 1 := by
      rcases fin_two_cases j with rfl | rfl <;> simp
    have hsub1 := affineSystem_sub p i j 0 x
    have hsub2 := affineSystem_sub p i j x 1
    refine ⟨?_, ?_⟩
    · have h0_nn : 0 ≤ affineSystem p i j 0 := by
        rw [h0]
        split_ifs
        · exact le_rfl
        · exact (hp i).1.le
      have hmul : 0 ≤ affineWeight p i j * (x - 0) := mul_nonneg hw0 (sub_nonneg.mpr hx.1)
      linarith
    · have h1_le : affineSystem p i j 1 ≤ 1 := by
        rw [h1]
        split_ifs
        · exact (hp i).2.le
        · exact le_rfl
      have hmul : 0 ≤ affineWeight p i j * (1 - x) := mul_nonneg hw0 (sub_nonneg.mpr hx.2)
      linarith
  · intro i j x _ y _ hxy
    have hw_pos : 0 < affineWeight p i j := affineWeight_pos hp i j
    have hsub := affineSystem_sub p i j x y
    have hmul : 0 < affineWeight p i j * (y - x) := mul_pos hw_pos (sub_pos.mpr hxy)
    linarith
  · intro i j
    refine ⟨hcomp, fun x _ y _ ↦ ?_⟩
    have hw0 : 0 ≤ affineWeight p i j := (affineWeight_pos hp i j).le
    have hw_le : affineWeight p i j ≤ c :=
      (affineWeight_le_affineBranchRate p i j).trans hrc
    have hdiff : affineSystem p i j x - affineSystem p i j y =
        affineWeight p i j * (x - y) := affineSystem_sub p i j y x
    rw [hdiff, abs_mul, abs_of_nonneg hw0]
    exact mul_le_mul_of_nonneg_right hw_le (abs_nonneg _)
  · intro i
    simp [(hp i).1, (hp i).2]

/-- Both `affineSystem p` and `affineSystem q` are compatible systems with the common linear
comparison function `affineComparison p q` whenever $p_i, q_i \in (0, 1)$. -/
theorem isCompatibleSystem_affineSystem {p q : Fin 2 → ℝ}
    (hp : ∀ i : Fin 2, p i ∈ Set.Ioo (0 : ℝ) 1)
    (hq : ∀ i : Fin 2, q i ∈ Set.Ioo (0 : ℝ) 1) :
    IsCompatibleSystem (affineComparison p q) (affineSystem p) ∧
      IsCompatibleSystem (affineComparison p q) (affineSystem q) := by
  rw [affineComparison_def]
  exact ⟨isCompatibleSystem_affineSystem_of_le hp (affineContractionRate_nonneg hp)
      (affineContractionRate_lt_one hp hq) (le_max_left _ _),
    isCompatibleSystem_affineSystem_of_le hq (affineContractionRate_nonneg hp)
      (affineContractionRate_lt_one hp hq) (le_max_right _ _)⟩

end AffineDefinitions

/-! ### Cylinder lengths and ratios for affine systems -/

section AffineCylinders

/-- Vertex visited after $n$ steps of an infinite coding `c : ℕ → Fin 2` starting at `i`:
$v_0 = i$ and $v_{n+1} = c_n$. -/
def stateSeq (i : Fin 2) (c : ℕ → Fin 2) : ℕ → Fin 2
  | 0 => i
  | n + 1 => c n

/-- Initial state `stateSeq i c 0` is `i`. -/
@[simp]
theorem stateSeq_zero (i : Fin 2) (c : ℕ → Fin 2) : stateSeq i c 0 = i :=
  rfl

/-- Subsequent state `stateSeq i c (n + 1)` is `c n`. -/
@[simp]
theorem stateSeq_succ (i : Fin 2) (c : ℕ → Fin 2) (n : ℕ) : stateSeq i c (n + 1) = c n :=
  rfl

/-- Product of affine branch weights $p_{i,i_1} p_{i_1,i_2} \cdots p_{i_{n-1},i_n}$ along a word
$w = [i_1, \dots, i_n]$ starting at vertex `i`. -/
def wordWeight (p : Fin 2 → ℝ) : Fin 2 → List (Fin 2) → ℝ
  | _, [] => 1
  | i, j :: w => affineWeight p i j * wordWeight p j w

/-- Empty word has weight `1`. -/
@[simp]
theorem wordWeight_nil (p : Fin 2 → ℝ) (i : Fin 2) : wordWeight p i [] = 1 :=
  rfl

/-- Cons step for `wordWeight`. -/
@[simp]
theorem wordWeight_cons (p : Fin 2 → ℝ) (i j : Fin 2) (w : List (Fin 2)) :
    wordWeight p i (j :: w) = affineWeight p i j * wordWeight p j w :=
  rfl

/-- Appending a single edge label `k` multiplies `wordWeight` by
`affineWeight p (lastVertex i w) k`. -/
theorem wordWeight_append_singleton (p : Fin 2 → ℝ) (i : Fin 2) (w : List (Fin 2)) (k : Fin 2) :
    wordWeight p i (w ++ [k]) = wordWeight p i w * affineWeight p (lastVertex i w) k := by
  induction w generalizing i with
  | nil => simp
  | cons j w ih =>
    simp only [List.cons_append, wordWeight_cons, lastVertex_cons, ih]
    ring

/-- Every word weight is strictly positive when $p_i \in (0, 1)$. -/
theorem wordWeight_pos {p : Fin 2 → ℝ} (hp : ∀ i : Fin 2, p i ∈ Set.Ioo (0 : ℝ) 1)
    (i : Fin 2) (w : List (Fin 2)) : 0 < wordWeight p i w := by
  induction w generalizing i with
  | nil => exact zero_lt_one
  | cons j w ih => exact mul_pos (affineWeight_pos hp i j) (ih j)

/-- Every length-$n$ word weight is bounded above by `(affineBranchRate p) ^ n`. -/
theorem wordWeight_le_pow {p : Fin 2 → ℝ} (hp : ∀ i : Fin 2, p i ∈ Set.Ioo (0 : ℝ) 1)
    (i : Fin 2) (w : List (Fin 2)) :
    wordWeight p i w ≤ affineBranchRate p ^ w.length := by
  induction w generalizing i with
  | nil => simp
  | cons j w ih =>
    simp only [wordWeight_cons, List.length_cons, pow_succ']
    exact mul_le_mul (affineWeight_le_affineBranchRate p i j) (ih j)
      (wordWeight_pos hp j w).le (affineBranchRate_nonneg hp)

private lemma list_ofFn_succ_append {α : Type*} (c : ℕ → α) (n : ℕ) :
    (List.ofFn fun k : Fin (n + 1) ↦ c k) = (List.ofFn fun k : Fin n ↦ c k) ++ [c n] := by
  refine List.ext_getElem (by simp) fun j hj1 hj2 ↦ ?_
  by_cases hjn : j < n
  · rw [List.getElem_ofFn, List.getElem_append_left (by simpa using hjn), List.getElem_ofFn]
  · have hjeq : j = n := by simp at hj1; omega
    subst hjeq
    rw [List.getElem_ofFn, List.getElem_append_right (by simp)]
    simp

private lemma lastVertex_ofFn (i : Fin 2) (c : ℕ → Fin 2) (n : ℕ) :
    lastVertex i (List.ofFn fun k : Fin n ↦ c k) = stateSeq i c n := by
  cases n with
  | zero => rfl
  | succ n => rw [list_ofFn_succ_append, lastVertex_append_singleton, stateSeq_succ]

/-- Step recurrence for `wordWeight` along prefixes of an infinite coding `c`:
$W_p(i; c_0, \dots, c_n) = W_p(i; c_0, \dots, c_{n-1}) \cdot p_{v_n, c_n}$. -/
theorem wordWeight_ofFn_succ (p : Fin 2 → ℝ) (i : Fin 2) (c : ℕ → Fin 2) (n : ℕ) :
    wordWeight p i (List.ofFn fun k : Fin (n + 1) ↦ c k) =
      wordWeight p i (List.ofFn fun k : Fin n ↦ c k) *
        affineWeight p (stateSeq i c n) (c n) := by
  rw [list_ofFn_succ_append, wordWeight_append_singleton, lastVertex_ofFn]

/-- Prefix word weights converge to $0$ as $n \to \infty$ when $p_i \in (0, 1)$
(`\label{sec:affine}`, line 294). -/
theorem tendsto_wordWeight_atTop_zero {p : Fin 2 → ℝ}
    (hp : ∀ i : Fin 2, p i ∈ Set.Ioo (0 : ℝ) 1) (i : Fin 2) (c : ℕ → Fin 2) :
    Tendsto (fun n : ℕ ↦ wordWeight p i (List.ofFn fun k : Fin n ↦ c k)) atTop (nhds 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_pow_atTop_nhds_zero_of_lt_one
      (affineBranchRate_nonneg hp) (affineBranchRate_lt_one hp))
    (fun n ↦ (wordWeight_pos hp i _).le) (fun n ↦ ?_)
  simpa using wordWeight_le_pow hp i (List.ofFn fun k : Fin n ↦ c k)

/-- Exact cylinder length formula $|I^f_i(w)| = p_{i,i_1} \cdots p_{i_{n-1},i_n}$ for an affine
system (`\label{sec:affine}`, lines 269 and 294). -/
theorem cylinderLength_affineSystem (p : Fin 2 → ℝ) (i : Fin 2) (w : List (Fin 2)) :
    cylinderLength (affineSystem p) i w = wordWeight p i w := by
  have hdiff : ∀ (u : List (Fin 2)) (v : Fin 2) (x y : ℝ),
      wordComp (affineSystem p) v u y - wordComp (affineSystem p) v u x =
        wordWeight p v u * (y - x) := by
    intro u
    induction u with
    | nil =>
      intro v x y
      simp
    | cons j u ih =>
      intro v x y
      simp only [wordComp_cons, wordWeight_cons]
      rw [affineSystem_sub, ih j x y]
      ring
  have h := hdiff w i 0 1
  simpa [cylinderLength_apply, cylinderRight_apply, cylinderLeft_apply] using h

/-- Exact ratio formula $|I^g_i(w)| / |I^f_i(w)| = W_q(i; w) / W_p(i; w)$ for two affine systems
(`\label{sec:affine}`, line 269). -/
theorem cylinderLength_affineSystem_div (p q : Fin 2 → ℝ) (i : Fin 2) (w : List (Fin 2)) :
    cylinderLength (affineSystem q) i w / cylinderLength (affineSystem p) i w =
      wordWeight q i w / wordWeight p i w := by
  rw [cylinderLength_affineSystem, cylinderLength_affineSystem]

end AffineCylinders

/-! ### Finite step-ratio set $\mathscr{R}$ and countable tail set $\mathcal{A}_0$ -/

section RatioAndTailSets

/-- Finite set $\mathscr{R} = \{q_0/p_0, (1 - q_0)/(1 - p_0), q_1/p_1, (1 - q_1)/(1 - p_1)\}$ of
possible one-step weight ratios (`\label{sec:affine}`, line 276). -/
def affineRatioSet (p q : Fin 2 → ℝ) : Set ℝ :=
  { r : ℝ | ∃ u v : Fin 2, r = affineWeight q u v / affineWeight p u v }

/-- Unfolding identity for `affineRatioSet`. -/
theorem affineRatioSet_def (p q : Fin 2 → ℝ) :
    affineRatioSet p q = { r : ℝ | ∃ u v : Fin 2, r = affineWeight q u v / affineWeight p u v } :=
  rfl

/-- Every one-step ratio $q_{u,v} / p_{u,v}$ lies in `affineRatioSet p q` (`\label{sec:affine}`,
line 278). -/
theorem mem_affineRatioSet (p q : Fin 2 → ℝ) (u v : Fin 2) :
    affineWeight q u v / affineWeight p u v ∈ affineRatioSet p q :=
  ⟨u, v, rfl⟩

/-- `affineRatioSet p q` is finite (having at most four elements). -/
theorem finite_affineRatioSet (p q : Fin 2 → ℝ) : (affineRatioSet p q).Finite := by
  have heq : affineRatioSet p q =
      Set.range (fun pair : Fin 2 × Fin 2 ↦
        affineWeight q pair.1 pair.2 / affineWeight p pair.1 pair.2) := by
    ext r
    simp [affineRatioSet_def, eq_comm]
  rw [heq]
  exact Set.finite_range _

/-- A one-step ratio $q_{u,v} / p_{u,v}$ equals $1$ if and only if $q_u = p_u$
(`\label{sec:affine}`, lines 281 and 290). -/
theorem affineRatio_eq_one_iff {p q : Fin 2 → ℝ}
    (hp : ∀ i : Fin 2, p i ∈ Set.Ioo (0 : ℝ) 1) (u v : Fin 2) :
    affineWeight q u v / affineWeight p u v = 1 ↔ q u = p u := by
  have hp_ne : affineWeight p u v ≠ 0 := (affineWeight_pos hp u v).ne'
  rw [div_eq_one_iff_eq hp_ne]
  rcases fin_two_cases v with rfl | rfl
  · simp
  · simp only [affineWeight_one]
    constructor <;> intro h <;> linarith

/-- If the cylinder length ratio $|I^g_i(c_0, \dots, c_{n-1})| / |I^f_i(c_0, \dots, c_{n-1})|$
converges to a positive limit $d > 0$, then the one-step ratio $q_{c_n, c_{n+1}} / p_{c_n, c_{n+1}}$
is eventually equal to $1$ (`\label{eq:lim-ratio}`, lines 272–290). -/
theorem stepRatio_eventually_eq_one {p q : Fin 2 → ℝ}
    (hp : ∀ i : Fin 2, p i ∈ Set.Ioo (0 : ℝ) 1)
    (hq : ∀ i : Fin 2, q i ∈ Set.Ioo (0 : ℝ) 1) (i : Fin 2) {d : ℝ} (hd : 0 < d)
    {c : ℕ → Fin 2}
    (htend : Tendsto (fun n : ℕ ↦
      cylinderLength (affineSystem q) i (List.ofFn fun k : Fin n ↦ c k) /
        cylinderLength (affineSystem p) i (List.ofFn fun k : Fin n ↦ c k)) atTop (nhds d)) :
    ∀ᶠ n : ℕ in atTop,
      affineWeight q (c n) (c (n + 1)) / affineWeight p (c n) (c (n + 1)) = 1 := by
  let R : ℕ → ℝ := fun n ↦
    wordWeight q i (List.ofFn fun k : Fin n ↦ c k) /
      wordWeight p i (List.ofFn fun k : Fin n ↦ c k)
  have hR_tend : Tendsto R atTop (nhds d) := by
    simpa only [R, cylinderLength_affineSystem_div] using htend
  have hR_pos : ∀ n : ℕ, 0 < R n := fun n ↦
    div_pos (wordWeight_pos hq i _) (wordWeight_pos hp i _)
  have hR_succ : ∀ n : ℕ, R (n + 1) = R n * (affineWeight q (stateSeq i c n) (c n) /
      affineWeight p (stateSeq i c n) (c n)) := by
    intro n
    simp only [R, wordWeight_ofFn_succ]
    ring
  have hstep_tend : Tendsto (fun n : ℕ ↦
      affineWeight q (stateSeq i c n) (c n) / affineWeight p (stateSeq i c n) (c n))
      atTop (nhds 1) := by
    have hdiv : Tendsto (fun n : ℕ ↦ R (n + 1) / R n) atTop (nhds (d / d)) :=
      ((tendsto_add_atTop_iff_nat 1).mpr hR_tend).div hR_tend hd.ne'
    rw [div_self hd.ne'] at hdiv
    refine hdiv.congr' ?_
    filter_upwards with n
    rw [hR_succ n, mul_div_cancel_left₀ _ (hR_pos n).ne']
  let S_bad : Set ℝ := (affineRatioSet p q) \ {1}
  have hS_fin : S_bad.Finite := (finite_affineRatioSet p q).sdiff
  by_cases hS_empty : S_bad.Nonempty
  · let δ : ℝ := Finset.inf' hS_fin.toFinset (hS_fin.toFinset_nonempty.mpr hS_empty)
      fun r ↦ |r - 1|
    have hδ_pos : 0 < δ := by
      dsimp only [δ]
      rw [Finset.lt_inf'_iff]
      intro r hr
      rw [Set.Finite.mem_toFinset] at hr
      exact abs_pos.mpr (sub_ne_zero.mpr hr.2)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hstep_tend δ hδ_pos
    rw [eventually_atTop]
    refine ⟨N, fun n hn ↦ ?_⟩
    have hdist := hN (n + 1) (Nat.le_succ_of_le hn)
    simp only [stateSeq_succ, Real.dist_eq] at hdist
    by_contra hne
    have hmem_bad : affineWeight q (c n) (c (n + 1)) / affineWeight p (c n) (c (n + 1)) ∈
        hS_fin.toFinset := by
      rw [Set.Finite.mem_toFinset]
      exact ⟨mem_affineRatioSet p q (c n) (c (n + 1)), hne⟩
    have hle_δ : δ ≤ |affineWeight q (c n) (c (n + 1)) / affineWeight p (c n) (c (n + 1)) - 1| :=
      Finset.inf'_le _ hmem_bad
    linarith
  · rw [Set.not_nonempty_iff_eq_empty] at hS_empty
    filter_upwards with n
    by_contra hne
    have hmem : affineWeight q (c n) (c (n + 1)) / affineWeight p (c n) (c (n + 1)) ∈ S_bad :=
      ⟨mem_affineRatioSet p q (c n) (c (n + 1)), hne⟩
    rw [hS_empty] at hmem
    exact hmem

/-- Set $\mathcal{A}_b$ of sequences in $\{0, 1\}^{\mathbb{N}}$ that are eventually equal to
$b \in \{0, 1\}$ (`\label{sec:affine}`, line 289). -/
def eventuallyConstSeq (b : Fin 2) : Set (ℕ → Fin 2) :=
  { c : ℕ → Fin 2 | ∃ N : ℕ, ∀ n ≥ N, c n = b }

/-- Unfolding identity for `eventuallyConstSeq`. -/
theorem eventuallyConstSeq_def (b : Fin 2) :
    eventuallyConstSeq b = { c : ℕ → Fin 2 | ∃ N : ℕ, ∀ n ≥ N, c n = b } :=
  rfl

/-- Membership characterization for `eventuallyConstSeq`. -/
@[simp]
theorem mem_eventuallyConstSeq_iff {b : Fin 2} {c : ℕ → Fin 2} :
    c ∈ eventuallyConstSeq b ↔ ∃ N : ℕ, ∀ n ≥ N, c n = b :=
  Iff.rfl

/-- The set $\mathcal{A}_b$ of eventually constant sequences is countable (`\label{sec:affine}`,
line 295). -/
theorem countable_eventuallyConstSeq (b : Fin 2) : (eventuallyConstSeq b).Countable := by
  have hsub : eventuallyConstSeq b ⊆
      ⋃ N : ℕ, Set.range (fun (prefixFn : Fin N → Fin 2) (n : ℕ) ↦
        if hn : n < N then prefixFn ⟨n, hn⟩ else b) := by
    rintro c ⟨N, hN⟩
    refine Set.mem_iUnion.mpr ⟨N, ⟨fun k ↦ c k, ?_⟩⟩
    ext n
    dsimp only
    split_ifs with hn
    · rfl
    · exact congrArg Fin.val (hN n (Nat.not_lt.mp hn)).symm
  exact (Set.countable_iUnion fun _ ↦ Set.countable_range _).mono hsub

/-- The union of nested cylinder intersections over all eventually constant codings
$\bigcup_{c \in \mathcal{A}_b} \bigcap_{n \ge 0} I^f_i(c_0, \dots, c_{n-1})$ has Lebesgue measure
zero (`\label{sec:affine}`, line 296). -/
theorem volume_iUnion_eventuallyConstSeq_eq_zero {p : Fin 2 → ℝ}
    (hp : ∀ i : Fin 2, p i ∈ Set.Ioo (0 : ℝ) 1) (i b : Fin 2) :
    MeasureTheory.volume
      (⋃ c ∈ eventuallyConstSeq b,
        ⋂ n : ℕ, cylinderInterval (affineSystem p) i (List.ofFn fun k : Fin n ↦ c k)) = 0 := by
  rw [MeasureTheory.measure_biUnion_null_iff (countable_eventuallyConstSeq b)]
  intro c _
  have hle : ∀ n : ℕ,
      MeasureTheory.volume
        (⋂ m : ℕ, cylinderInterval (affineSystem p) i (List.ofFn fun k : Fin m ↦ c k)) ≤
        ENNReal.ofReal (wordWeight p i (List.ofFn fun k : Fin n ↦ c k)) := by
    intro n
    have hsub :
        (⋂ m : ℕ, cylinderInterval (affineSystem p) i (List.ofFn fun k : Fin m ↦ c k)) ⊆
          cylinderInterval (affineSystem p) i (List.ofFn fun k : Fin n ↦ c k) :=
      Set.iInter_subset _ n
    refine (MeasureTheory.measure_mono hsub).trans ?_
    rw [cylinderInterval_eq_Icc, Real.volume_Icc, ← cylinderLength_apply,
      cylinderLength_affineSystem]
  have htend : Tendsto
      (fun n : ℕ ↦ ENNReal.ofReal (wordWeight p i (List.ofFn fun k : Fin n ↦ c k)))
      atTop (nhds 0) := by
    simpa only [ENNReal.ofReal_zero] using
      ENNReal.tendsto_ofReal (tendsto_wordWeight_atTop_zero hp i c)
  exact le_antisymm (ge_of_tendsto' htend hle) zero_le

end RatioAndTailSets

/-! ### Main dichotomy theorem -/

section AffineMainTheorem

/-- **Theorem 3.1 (ii)** (`\label{thm:affine}`, line 252): if $p_0 = q_0$ and $p_1 = q_1$, then
both solution components satisfy $\varphi_i(x) = x$ for every $x \in [0, 1]$ and $i \in \{0, 1\}$.
-/
theorem affine_conjSol_eq_self {φ : ℝ → ℝ} {p q : Fin 2 → ℝ}
    (hf : IsCompatibleSystem φ (affineSystem p))
    (hg : IsCompatibleSystem φ (affineSystem q))
    (hpq : p 0 = q 0 ∧ p 1 = q 1) (i : Fin 2) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    conjSol φ (affineSystem p) (affineSystem q) i x = x := by
  have hp_eq_q : p = q := by
    ext k
    rcases fin_two_cases k with rfl | rfl
    · exact hpq.1
    · exact hpq.2
  subst hp_eq_q
  symm
  exact conjSol_unique hf hg (fun _ y ↦ y) (fun _ ↦ continuousOn_id) (fun _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ _ _ _ ↦ rfl) i hx

/-- **Theorem 3.1 (i)** (`\label{thm:affine}`, line 250): if $p_0 \ne q_0$ or $p_1 \ne q_1$, then
both solution components $\varphi_0$ and $\varphi_1$ of `\eqref{eq:gd-dR-fe-def-alt}` for the
affine systems with slopes $p_0, p_1 \in (0, 1)$ and $q_0, q_1 \in (0, 1)$ are singular on
$[0, 1]$. -/
theorem affine_conjSol_isSingular {φ : ℝ → ℝ} {p q : Fin 2 → ℝ}
    (hp : ∀ i : Fin 2, p i ∈ Set.Ioo (0 : ℝ) 1)
    (hq : ∀ i : Fin 2, q i ∈ Set.Ioo (0 : ℝ) 1)
    (hf : IsCompatibleSystem φ (affineSystem p))
    (hg : IsCompatibleSystem φ (affineSystem q))
    (hpq : p 0 ≠ q 0 ∨ p 1 ≠ q 1) (i : Fin 2) :
    IsSingularOnUnitInterval (conjSol φ (affineSystem p) (affineSystem q) i) := by
  refine conjSol_isSingular_of_ae_ratio_absurd hf hg i ?_
  by_cases h0 : p 0 = q 0
  · have h1 : p 1 ≠ q 1 := hpq.resolve_left (not_not.mpr h0)
    have hnull := volume_iUnion_eventuallyConstSeq_eq_zero hp i 0
    have hae_not : ∀ᵐ x ∂MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1),
        x ∉ ⋃ c ∈ eventuallyConstSeq 0,
          ⋂ n : ℕ, cylinderInterval (affineSystem p) i (List.ofFn fun k : Fin n ↦ c k) := by
      refine MeasureTheory.ae_restrict_of_ae ?_
      rw [ae_iff]
      simpa only [not_not, Set.ofPred_mem_eq] using hnull
    filter_upwards [hae_not] with x hx_not _ d hd c hc htend
    have hev := stepRatio_eventually_eq_one hp hq i hd htend
    rw [eventually_atTop] at hev
    obtain ⟨N, hN⟩ := hev
    have hc_ev : c ∈ eventuallyConstSeq 0 := by
      refine ⟨N, fun n hn ↦ ?_⟩
      have heq_q : q (c n) = p (c n) :=
        (affineRatio_eq_one_iff hp (c n) (c (n + 1))).mp (hN n hn)
      rcases fin_two_cases (c n) with hcn | hcn
      · exact hcn
      · rw [hcn] at heq_q
        exact absurd heq_q.symm h1
    exact hx_not (Set.mem_biUnion hc_ev (Set.mem_iInter.mpr hc))
  · by_cases h1 : p 1 = q 1
    · have hnull := volume_iUnion_eventuallyConstSeq_eq_zero hp i 1
      have hae_not : ∀ᵐ x ∂MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1),
          x ∉ ⋃ c ∈ eventuallyConstSeq 1,
            ⋂ n : ℕ, cylinderInterval (affineSystem p) i (List.ofFn fun k : Fin n ↦ c k) := by
        refine MeasureTheory.ae_restrict_of_ae ?_
        rw [ae_iff]
        simpa only [not_not, Set.ofPred_mem_eq] using hnull
      filter_upwards [hae_not] with x hx_not _ d hd c hc htend
      have hev := stepRatio_eventually_eq_one hp hq i hd htend
      rw [eventually_atTop] at hev
      obtain ⟨N, hN⟩ := hev
      have hc_ev : c ∈ eventuallyConstSeq 1 := by
        refine ⟨N, fun n hn ↦ ?_⟩
        have heq_q : q (c n) = p (c n) :=
          (affineRatio_eq_one_iff hp (c n) (c (n + 1))).mp (hN n hn)
        rcases fin_two_cases (c n) with hcn | hcn
        · rw [hcn] at heq_q
          exact absurd heq_q.symm h0
        · exact hcn
      exact hx_not (Set.mem_biUnion hc_ev (Set.mem_iInter.mpr hc))
    · refine Filter.Eventually.of_forall fun x _ d hd c _ htend ↦ ?_
      have hev := stepRatio_eventually_eq_one hp hq i hd htend
      rw [eventually_atTop] at hev
      obtain ⟨N, hN⟩ := hev
      have heq_q : q (c N) = p (c N) :=
        (affineRatio_eq_one_iff hp (c N) (c (N + 1))).mp (hN N le_rfl)
      rcases fin_two_cases (c N) with hcN | hcN
      · rw [hcN] at heq_q
        exact h0 heq_q.symm
      · rw [hcN] at heq_q
        exact h1 heq_q.symm

/-- Canonical specialization of **Theorem 3.1 (ii)** (`\label{thm:affine}`, line 252) using
`affineComparison p q`. -/
theorem affine_conjSol_eq_self_canonical {p q : Fin 2 → ℝ}
    (hp : ∀ i : Fin 2, p i ∈ Set.Ioo (0 : ℝ) 1)
    (hq : ∀ i : Fin 2, q i ∈ Set.Ioo (0 : ℝ) 1)
    (hpq : p 0 = q 0 ∧ p 1 = q 1) (i : Fin 2) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    conjSol (affineComparison p q) (affineSystem p) (affineSystem q) i x = x :=
  affine_conjSol_eq_self (isCompatibleSystem_affineSystem hp hq).1
    (isCompatibleSystem_affineSystem hp hq).2 hpq i hx

/-- Canonical specialization of **Theorem 3.1 (i)** (`\label{thm:affine}`, line 250) using
`affineComparison p q`. -/
theorem affine_conjSol_isSingular_canonical {p q : Fin 2 → ℝ}
    (hp : ∀ i : Fin 2, p i ∈ Set.Ioo (0 : ℝ) 1)
    (hq : ∀ i : Fin 2, q i ∈ Set.Ioo (0 : ℝ) 1)
    (hpq : p 0 ≠ q 0 ∨ p 1 ≠ q 1) (i : Fin 2) :
    IsSingularOnUnitInterval
      (conjSol (affineComparison p q) (affineSystem p) (affineSystem q) i) :=
  affine_conjSol_isSingular hp hq (isCompatibleSystem_affineSystem hp hq).1
    (isCompatibleSystem_affineSystem hp hq).2 hpq i

end AffineMainTheorem

end Papers.arxiv_2603_21536
