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
public import PaperLib.NumberTheory.Equidistribution.NormalNumber

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Singularity Criterion in the Non-Linear Dyadic-Source Case (Section 5)

This module formalizes Section 5 of Kazuki Okamura, *Singularity for
graph-directed conjugate equations indexed by a two-vertex digraph* (`arXiv:2603.21536v1`),
establishing a sufficient condition for singularity of both solutions $(\varphi_0, \varphi_1)$
when the source maps $\{f_{i,j}\}_{i,j \in \{0,1\}}$ are the dyadic contractions
$f_{i,0}(x) = x / 2$, $f_{i,1}(x) = (x + 1) / 2$, $\{g_{i,j}\}_{i,j \in \{0,1\}}$ is an
arbitrary compatible system on $[0, 1]$, and
$\prod_{i,j \in \{0,1\}} \|g_{i,j}\|_{\mathrm{Lip}} < 1 / 16$.

## Main declarations

* `isComparisonFunction_max_const_mul`, `maxHalfComparison`,
  `isComparisonFunction_maxHalfComparison`: closure of Matkowski–Rus comparison functions under
  pointwise maximum with linear contractions $t \mapsto c t$ ($0 \le c < 1$).
* `dyadicSystem`, `isCompatibleSystem_dyadicSystem`, `wordComp_dyadicSystem`,
  `cylinderInterval_dyadicSystem`, `mem_cylinderInterval_dyadicSystem_digits`,
  `forall_mem_cylinderInterval_dyadicSystem_iff`: the dyadic source system `\eqref{eq:def-f-dyadic}`
  and equivalence between symbolic cylinder codings off $D^f_i$ and greedy binary digits
  `Real.digits x 2`.
* `unitLipschitzNorm`, `unitLipschitzNorm_le_one_of_isPhiContractionOn`,
  `abs_sub_le_unitLipschitzNorm_mul`, `IsCompatibleSystem.cylinderLength_le_prod_unitLipschitzNorm`:
  the Lipschitz seminorm $\|\cdot\|_{\mathrm{Lip}}$ on $[0, 1]$ and upper bound on cylinder lengths
  by products of Lipschitz norms.
* `conjSol_dyadic_isSingular_of_prod_unitLipschitzNorm_lt`, `nonlinear_solution_isSingular`:
  singularity of both solutions $\varphi_0$ and $\varphi_1$ whenever
  $\prod_{i,j \in \{0,1\}} \|g_{i,j}\|_{\mathrm{Lip}} < 1 / 16$.

## Source correspondence

* `singu-gdR-arXiv-v1.tex`:
  * `\label{eq:def-f-dyadic}` — `dyadicSystem`, `isCompatibleSystem_dyadicSystem`
  * `\label{eq:pattern-Borel-normal-lim}` — `wordCount_finTwo_eq_card_digits`
  * `\label{thm:nl}` — `conjSol_dyadic_isSingular_of_prod_unitLipschitzNorm_lt`,
    `nonlinear_solution_isSingular`

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped NNReal

namespace Papers.arxiv_2603_21536

private lemma fin_two_cases (b : Fin 2) : b = 0 ∨ b = 1 := by
  omega

/-! ### Joint comparison functions via pointwise maximum with linear contractions -/

section JointComparison

private lemma iterate_max_const_mul_le {φ : ℝ → ℝ} (hφ : IsComparisonFunction φ)
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    ∃ a b : ℕ, a + b = n ∧
      ((fun s ↦ max (φ s) (c * s))^[n]) t ≤ (φ^[a]) t ∧
      ((fun s ↦ max (φ s) (c * s))^[n]) t ≤ c ^ b * t := by
  let ψ : ℝ → ℝ := fun s ↦ max (φ s) (c * s)
  have hψ_nonneg : ∀ k : ℕ, 0 ≤ (ψ^[k]) t := by
    intro k
    induction k with
    | zero => exact ht
    | succ k ih =>
      simp only [Function.iterate_succ_apply']
      exact le_max_of_le_left (hφ.apply_nonneg ih)
  have hψ_le_self : ∀ k : ℕ, (ψ^[k + 1]) t ≤ (ψ^[k]) t := by
    intro k
    simp only [Function.iterate_succ_apply', ψ]
    exact max_le (hφ.apply_le_self (hψ_nonneg k))
      (mul_le_of_le_one_left (hψ_nonneg k) hc1.le)
  induction n with
  | zero => exact ⟨0, 0, rfl, le_rfl, by simp⟩
  | succ k ih =>
    obtain ⟨a, b, hab, hφ_bound, hc_bound⟩ := ih
    have hstep : (ψ^[k + 1]) t = φ ((ψ^[k]) t) ∨ (ψ^[k + 1]) t = c * (ψ^[k]) t := by
      simp only [Function.iterate_succ_apply', ψ]
      exact max_cases (φ ((ψ^[k]) t)) (c * (ψ^[k]) t) |>.imp (fun h ↦ h.1) (fun h ↦ h.1)
    rcases hstep with h1 | h2
    · refine ⟨a + 1, b, by omega, ?_, ?_⟩
      · rw [h1, Function.iterate_succ_apply']
        exact hφ.monotoneOn (hψ_nonneg k) (hφ.iterate_nonneg a ht) hφ_bound
      · exact (hψ_le_self k).trans hc_bound
    · refine ⟨a, b + 1, by omega, ?_, ?_⟩
      · exact (hψ_le_self k).trans hφ_bound
      · rw [h2, pow_succ', mul_assoc]
        exact mul_le_mul_of_nonneg_left hc_bound hc0

private lemma isComparisonFunction_iterate_antitone {φ : ℝ → ℝ} (hφ : IsComparisonFunction φ)
    {t : ℝ} (ht : 0 ≤ t) {m n : ℕ} (hmn : m ≤ n) :
    (φ^[n]) t ≤ (φ^[m]) t := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, Function.iterate_succ_apply']
    exact (hφ.apply_le_self (hφ.iterate_nonneg (m + k) ht)).trans (ih (by omega))

/-- If $\varphi$ is a Matkowski–Rus comparison function and $0 \le c < 1$, then
$t \mapsto \max(\varphi(t), c t)$ is again a Matkowski–Rus comparison function. -/
theorem isComparisonFunction_max_const_mul {φ : ℝ → ℝ} (hφ : IsComparisonFunction φ)
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) :
    IsComparisonFunction (fun t ↦ max (φ t) (c * t)) := by
  let ψ : ℝ → ℝ := fun t ↦ max (φ t) (c * t)
  refine ⟨fun t (ht : 0 ≤ t) ↦ le_max_of_le_left (hφ.apply_nonneg ht), ?_, fun t ht ↦ ?_⟩
  · intro x (hx : 0 ≤ x) y (hy : 0 ≤ y) hxy
    exact max_le_max (hφ.monotoneOn hx hy hxy) (mul_le_mul_of_nonneg_left hxy hc0)
  · have hbound : ∀ n : ℕ,
        (ψ^[n]) t ≤ max ((φ^[n / 2]) t) (c ^ (n / 2) * t) := by
      intro n
      obtain ⟨a, b, hab, ha, hb⟩ := iterate_max_const_mul_le hφ hc0 hc1 ht.le n
      by_cases hna : n / 2 ≤ a
      · exact ha.trans ((isComparisonFunction_iterate_antitone hφ ht.le hna).trans
          (le_max_left _ _))
      · have hnb : n / 2 ≤ b := by omega
        have hpow : c ^ b * t ≤ c ^ (n / 2) * t :=
          mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hc0 hc1.le hnb) ht.le
        exact hb.trans (hpow.trans (le_max_right _ _))
    have hnonneg : ∀ n : ℕ, 0 ≤ (ψ^[n]) t := by
      intro n
      induction n with
      | zero => exact ht.le
      | succ n ih =>
        simp only [Function.iterate_succ_apply', ψ]
        exact le_max_of_le_left (hφ.apply_nonneg ih)
    have hhalf : Tendsto (fun n : ℕ ↦ n / 2) atTop atTop :=
      tendsto_atTop_atTop.mpr fun B ↦ ⟨2 * B, fun n hn ↦ by omega⟩
    have hlim1 : Tendsto (fun n : ℕ ↦ (φ^[n / 2]) t) atTop (nhds 0) :=
      (hφ.tendsto_iterate_of_pos ht).comp hhalf
    have hlim2 : Tendsto (fun n : ℕ ↦ c ^ (n / 2) * t) atTop (nhds 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hc0 hc1).comp hhalf).mul_const t
    have hlim_max : Tendsto (fun n : ℕ ↦ max ((φ^[n / 2]) t) (c ^ (n / 2) * t)) atTop (nhds 0) := by
      simpa using hlim1.max hlim2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_max hnonneg hbound

/-- Joint comparison function $t \mapsto \max(\varphi(t), \frac{1}{2} t)$ domination-compatible
with both $\varphi$ and the dyadic contraction rate $1 / 2$. -/
noncomputable def maxHalfComparison (φ : ℝ → ℝ) (t : ℝ) : ℝ :=
  max (φ t) ((1 / 2 : ℝ) * t)

/-- Unfolding identity for `maxHalfComparison`. -/
theorem maxHalfComparison_def (φ : ℝ → ℝ) :
    maxHalfComparison φ = fun t : ℝ ↦ max (φ t) ((1 / 2 : ℝ) * t) :=
  rfl

/-- Evaluation formula for `maxHalfComparison`. -/
@[simp]
theorem maxHalfComparison_apply (φ : ℝ → ℝ) (t : ℝ) :
    maxHalfComparison φ t = max (φ t) ((1 / 2 : ℝ) * t) :=
  rfl

/-- If $\varphi$ is a comparison function, then `maxHalfComparison φ` is a comparison function. -/
theorem isComparisonFunction_maxHalfComparison {φ : ℝ → ℝ} (hφ : IsComparisonFunction φ) :
    IsComparisonFunction (maxHalfComparison φ) :=
  isComparisonFunction_max_const_mul hφ (by norm_num) (by norm_num)

end JointComparison

/-! ### Dyadic source system `\eqref{eq:def-f-dyadic}` and binary-digit codings -/

section DyadicSystem

/-- The dyadic source system `\eqref{eq:def-f-dyadic}` on $[0, 1]$:
$f_{i,0}(x) = x / 2$ and $f_{i,1}(x) = (x + 1) / 2$ for $i \in \{0, 1\}$. -/
noncomputable def dyadicSystem (_i j : Fin 2) (x : ℝ) : ℝ :=
  if j = 0 then x / 2 else (x + 1) / 2

/-- Unfolding identity for `dyadicSystem`. -/
theorem dyadicSystem_def :
    dyadicSystem = fun (_i j : Fin 2) (x : ℝ) ↦ if j = 0 then x / 2 else (x + 1) / 2 :=
  rfl

/-- Evaluation of `dyadicSystem i 0`. -/
@[simp]
theorem dyadicSystem_apply_zero (i : Fin 2) (x : ℝ) :
    dyadicSystem i 0 x = x / 2 :=
  rfl

/-- Evaluation of `dyadicSystem i 1`. -/
@[simp]
theorem dyadicSystem_apply_one (i : Fin 2) (x : ℝ) :
    dyadicSystem i 1 x = (x + 1) / 2 :=
  rfl

/-- Uniform affine evaluation formula $f_{i,j}(x) = (x + j) / 2$ for `dyadicSystem`. -/
theorem dyadicSystem_apply (i j : Fin 2) (x : ℝ) :
    dyadicSystem i j x = (x + ((j : ℕ) : ℝ)) / 2 := by
  rcases fin_two_cases j with rfl | rfl <;> simp

/-- `dyadicSystem` is a compatible system on $[0, 1]$ with comparison function $t \mapsto t / 2$. -/
theorem isCompatibleSystem_dyadicSystem :
    IsCompatibleSystem (fun t : ℝ ↦ (1 / 2 : ℝ) * t) dyadicSystem := by
  have hcomp : IsComparisonFunction (fun t : ℝ ↦ (1 / 2 : ℝ) * t) :=
    isComparisonFunction_const_mul (by norm_num) (by norm_num)
  refine ⟨hcomp, ?_, ?_, ?_, ?_⟩
  · intro i j x hx
    rcases fin_two_cases j with rfl | rfl <;>
      simp only [dyadicSystem_apply_zero, dyadicSystem_apply_one, Set.mem_Icc] at hx ⊢ <;>
      constructor <;> linarith [hx.1, hx.2]
  · intro i j x _ y _ hxy
    rcases fin_two_cases j with rfl | rfl <;>
      simp only [dyadicSystem_apply_zero, dyadicSystem_apply_one] <;>
      linarith
  · intro i j
    refine ⟨hcomp, fun x _ y _ ↦ ?_⟩
    rcases fin_two_cases j with rfl | rfl
    · simp only [dyadicSystem_apply_zero]
      have habs : |x / 2 - y / 2| = (1 / 2 : ℝ) * |x - y| := by
        rw [show x / 2 - y / 2 = (1 / 2 : ℝ) * (x - y) by ring, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      exact habs.le
    · simp only [dyadicSystem_apply_one]
      have habs : |(x + 1) / 2 - (y + 1) / 2| = (1 / 2 : ℝ) * |x - y| := by
        rw [show (x + 1) / 2 - (y + 1) / 2 = (1 / 2 : ℝ) * (x - y) by ring, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      exact habs.le
  · intro i
    simp [dyadicSystem_apply_zero, dyadicSystem_apply_one]
    norm_num

/-- `dyadicSystem` is a compatible system with comparison function `maxHalfComparison φ` whenever
$\varphi$ is a comparison function. -/
theorem isCompatibleSystem_dyadicSystem_maxHalfComparison {φ : ℝ → ℝ}
    (hφ : IsComparisonFunction φ) :
    IsCompatibleSystem (maxHalfComparison φ) dyadicSystem :=
  isCompatibleSystem_dyadicSystem.mono_comparison
    (isComparisonFunction_maxHalfComparison hφ) (fun _ _ ↦ le_max_right _ _)

/-- Iterated dyadic composition along word `w` evaluates to $(x + \mathrm{radixVal}(w)) / 2^{|w|}$.
-/
theorem wordComp_dyadicSystem (i : Fin 2) (w : List (Fin 2)) (x : ℝ) :
    wordComp dyadicSystem i w x = (x + (Real.radixVal w : ℝ)) / (2 : ℝ) ^ w.length := by
  induction w using List.reverseRecOn generalizing x with
  | nil => simp
  | append_singleton w b ih =>
    rw [wordComp_append_singleton, dyadicSystem_apply, ih, Real.radixVal_append_singleton,
      List.length_append, List.length_singleton, pow_succ]
    push_cast
    field_simp [show (2 : ℝ) ^ w.length ≠ 0 by positivity]
    ring

/-- Left endpoint of the dyadic cylinder interval $I^f_i(w)$ is $\mathrm{radixVal}(w) / 2^{|w|}$. -/
theorem cylinderLeft_dyadicSystem (i : Fin 2) (w : List (Fin 2)) :
    cylinderLeft dyadicSystem i w = (Real.radixVal w : ℝ) / (2 : ℝ) ^ w.length := by
  simp [cylinderLeft_apply, wordComp_dyadicSystem]

/-- Right endpoint of the dyadic cylinder interval $I^f_i(w)$ is
$(\mathrm{radixVal}(w) + 1) / 2^{|w|}$. -/
theorem cylinderRight_dyadicSystem (i : Fin 2) (w : List (Fin 2)) :
    cylinderRight dyadicSystem i w = ((Real.radixVal w : ℝ) + 1) / (2 : ℝ) ^ w.length := by
  rw [cylinderRight_apply, wordComp_dyadicSystem, add_comm (1 : ℝ)]

/-- Length of the dyadic cylinder interval $I^f_i(w)$ is $1 / 2^{|w|}$. -/
theorem cylinderLength_dyadicSystem (i : Fin 2) (w : List (Fin 2)) :
    cylinderLength dyadicSystem i w = 1 / (2 : ℝ) ^ w.length := by
  rw [cylinderLength_apply, cylinderRight_dyadicSystem, cylinderLeft_dyadicSystem]
  ring

/-- Explicit closed-interval formula for the dyadic cylinder interval $I^f_i(w)$. -/
theorem cylinderInterval_dyadicSystem (i : Fin 2) (w : List (Fin 2)) :
    cylinderInterval dyadicSystem i w =
      Set.Icc ((Real.radixVal w : ℝ) / (2 : ℝ) ^ w.length)
        (((Real.radixVal w : ℝ) + 1) / (2 : ℝ) ^ w.length) := by
  rw [cylinderInterval_eq_Icc, cylinderLeft_dyadicSystem, cylinderRight_dyadicSystem]

/-- Every $x \in [0, 1)$ lies in the dyadic cylinder interval indexed by its first $n$ greedy
binary digits `Real.digits x 2`. -/
theorem mem_cylinderInterval_dyadicSystem_digits (i : Fin 2) {x : ℝ}
    (hx : x ∈ Set.Ico (0 : ℝ) 1) (n : ℕ) :
    x ∈ cylinderInterval dyadicSystem i (List.ofFn fun k : Fin n ↦ Real.digits x 2 k) := by
  let w : List (Fin 2) := List.ofFn fun k : Fin n ↦ Real.digits x 2 k
  have hcyl : Real.digits x 2 ∈ PiNat.wordCylinder w := by
    rw [PiNat.mem_wordCylinder_iff]
    intro k hk
    simp [w]
  have hmem := (Real.digits_mem_wordCylinder_iff_of_mem_Ico hx w).mp hcyl
  rw [cylinderInterval_dyadicSystem]
  exact Set.Ico_subset_Icc_self hmem

/-- Off the dyadic endpoint set $D^f_i$, the unique symbolic coding of $x \in (0, 1)$ under
`dyadicSystem` is its greedy binary digit sequence `fun k ↦ Real.digits x 2 k`. -/
theorem forall_mem_cylinderInterval_dyadicSystem_iff (i : Fin 2) {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hx_ep : x ∉ endpointSet dyadicSystem i) (c : ℕ → Fin 2) :
    (∀ n : ℕ, x ∈ cylinderInterval dyadicSystem i (List.ofFn fun k : Fin n ↦ c k)) ↔
      c = fun k ↦ Real.digits x 2 k := by
  have hxIco : x ∈ Set.Ico (0 : ℝ) 1 := Set.Ioo_subset_Ico_self hx
  refine ⟨fun hc ↦ ?_, fun hceq n ↦ hceq ▸ mem_cylinderInterval_dyadicSystem_digits i hxIco n⟩
  exact isCompatibleSystem_dyadicSystem.unique_coding_of_not_mem_endpointSet i hx_ep hc
    (mem_cylinderInterval_dyadicSystem_digits i hxIco)

end DyadicSystem

/-! ### Lipschitz norm on `[0, 1]` and cylinder length product bound -/

section UnitLipschitzNorm

/-- Lipschitz seminorm $\|h\|_{\mathrm{Lip}} = \sup \{ |h(x) - h(y)| / |x - y| : x, y \in [0, 1],
x \ne y \}$ of a real function $h$ restricted to $[0, 1]$. -/
noncomputable def unitLipschitzNorm (h : ℝ → ℝ) : ℝ :=
  sSup { r : ℝ | ∃ x : ℝ, x ∈ Set.Icc (0 : ℝ) 1 ∧ ∃ y : ℝ, y ∈ Set.Icc (0 : ℝ) 1 ∧
    x ≠ y ∧ r = |h x - h y| / |x - y| }

/-- Unfolding identity for `unitLipschitzNorm`. -/
theorem unitLipschitzNorm_def (h : ℝ → ℝ) :
    unitLipschitzNorm h =
      sSup { r : ℝ | ∃ x : ℝ, x ∈ Set.Icc (0 : ℝ) 1 ∧ ∃ y : ℝ, y ∈ Set.Icc (0 : ℝ) 1 ∧
        x ≠ y ∧ r = |h x - h y| / |x - y| } :=
  rfl

/-- `unitLipschitzNorm h` is always nonnegative. -/
theorem unitLipschitzNorm_nonneg (h : ℝ → ℝ) : 0 ≤ unitLipschitzNorm h := by
  rw [unitLipschitzNorm_def]
  refine Real.sSup_nonneg ?_
  rintro r ⟨x, _, y, _, _, rfl⟩
  positivity

private lemma mem_upperBounds_unitLipschitzSet {h : ℝ → ℝ} {K : ℝ≥0}
    (hh : LipschitzOnWith K h (Set.Icc (0 : ℝ) 1)) :
    (K : ℝ) ∈ upperBounds { r : ℝ | ∃ x : ℝ, x ∈ Set.Icc (0 : ℝ) 1 ∧
      ∃ y : ℝ, y ∈ Set.Icc (0 : ℝ) 1 ∧ x ≠ y ∧ r = |h x - h y| / |x - y| } := by
  rintro r ⟨x, hx, y, hy, hxy, rfl⟩
  have hpos : 0 < |x - y| := abs_pos.mpr (sub_ne_zero.mpr hxy)
  rw [div_le_iff₀ hpos]
  have hdist := lipschitzOnWith_iff_dist_le_mul.mp hh x hx y hy
  simpa only [Real.dist_eq] using hdist

private lemma bddAbove_unitLipschitzSet {h : ℝ → ℝ} {K : ℝ≥0}
    (hh : LipschitzOnWith K h (Set.Icc (0 : ℝ) 1)) :
    BddAbove { r : ℝ | ∃ x : ℝ, x ∈ Set.Icc (0 : ℝ) 1 ∧ ∃ y : ℝ, y ∈ Set.Icc (0 : ℝ) 1 ∧
      x ≠ y ∧ r = |h x - h y| / |x - y| } :=
  ⟨(K : ℝ), mem_upperBounds_unitLipschitzSet hh⟩

/-- If $h$ is $K$-Lipschitz on $[0, 1]$, then $\|h\|_{\mathrm{Lip}} \le K$. -/
theorem unitLipschitzNorm_le_of_lipschitzOnWith {h : ℝ → ℝ} {K : ℝ≥0}
    (hh : LipschitzOnWith K h (Set.Icc (0 : ℝ) 1)) :
    unitLipschitzNorm h ≤ K := by
  rw [unitLipschitzNorm_def]
  refine csSup_le ?_ (mem_upperBounds_unitLipschitzSet hh)
  refine ⟨|h 0 - h 1| / |(0 : ℝ) - 1|, 0, Set.left_mem_Icc.mpr zero_le_one,
    1, Set.right_mem_Icc.mpr zero_le_one, zero_ne_one, rfl⟩

/-- Every $\phi$-contraction on $[0, 1]$ satisfies $\|h\|_{\mathrm{Lip}} \le 1$. -/
theorem unitLipschitzNorm_le_one_of_isPhiContractionOn {φ : ℝ → ℝ} {h : ℝ → ℝ}
    (hh : IsPhiContractionOn φ h) :
    unitLipschitzNorm h ≤ 1 := by
  simpa using unitLipschitzNorm_le_of_lipschitzOnWith hh.lipschitzOnWith_one

/-- For any Lipschitz function $h$ on $[0, 1]$ and $x, y \in [0, 1]$,
$|h(x) - h(y)| \le \|h\|_{\mathrm{Lip}} |x - y|$. -/
theorem abs_sub_le_unitLipschitzNorm_mul {h : ℝ → ℝ} {K : ℝ≥0}
    (hh : LipschitzOnWith K h (Set.Icc (0 : ℝ) 1)) {x y : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    |h x - h y| ≤ unitLipschitzNorm h * |x - y| := by
  rcases eq_or_ne x y with rfl | hxy
  · simp
  · have hpos : 0 < |x - y| := abs_pos.mpr (sub_ne_zero.mpr hxy)
    have hmem : |h x - h y| / |x - y| ∈
        { r : ℝ | ∃ u : ℝ, u ∈ Set.Icc (0 : ℝ) 1 ∧ ∃ v : ℝ, v ∈ Set.Icc (0 : ℝ) 1 ∧
          u ≠ v ∧ r = |h u - h v| / |u - v| } :=
      ⟨x, hx, y, hy, hxy, rfl⟩
    exact (div_le_iff₀ hpos).mp (le_csSup (bddAbove_unitLipschitzSet hh) hmem)

/-- Every $\phi$-contraction $h$ on $[0, 1]$ satisfies
$|h(x) - h(y)| \le \|h\|_{\mathrm{Lip}} |x - y|$ for $x, y \in [0, 1]$. -/
theorem IsPhiContractionOn.abs_sub_le_unitLipschitzNorm_mul {φ : ℝ → ℝ} {h : ℝ → ℝ}
    (hh : IsPhiContractionOn φ h) {x y : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    |h x - h y| ≤ unitLipschitzNorm h * |x - y| :=
  Papers.arxiv_2603_21536.abs_sub_le_unitLipschitzNorm_mul hh.lipschitzOnWith_one hx hy

/-- Each branch $g_{i,j}$ of a compatible system satisfies $\|g_{i,j}\|_{\mathrm{Lip}} \le 1$. -/
theorem IsCompatibleSystem.unitLipschitzNorm_le_one {φ : ℝ → ℝ}
    {g : Fin 2 → Fin 2 → ℝ → ℝ} (hg : IsCompatibleSystem φ g) (i j : Fin 2) :
    unitLipschitzNorm (g i j) ≤ 1 :=
  unitLipschitzNorm_le_one_of_isPhiContractionOn (hg.phiContractionOn i j)

private lemma list_ofFn_succ_cons {α : Type*} (c : ℕ → α) (M : ℕ) :
    (List.ofFn fun k : Fin (M + 1) ↦ c k) = c 0 :: List.ofFn fun k : Fin M ↦ c (k + 1) := by
  refine List.ext_getElem (by simp) fun j hj1 hj2 ↦ ?_
  cases j with
  | zero => simp
  | succ j => simp

private lemma IsCompatibleSystem.cylinderLength_cons_le {φ : ℝ → ℝ}
    {g : Fin 2 → Fin 2 → ℝ → ℝ} (hg : IsCompatibleSystem φ g)
    (i j : Fin 2) (w : List (Fin 2)) :
    cylinderLength g i (j :: w) ≤ unitLipschitzNorm (g i j) * cylinderLength g j w := by
  have hpos_cons := hg.cylinderLength_pos i (j :: w)
  have hpos_tail := hg.cylinderLength_pos j w
  have h0 : cylinderLeft g j w ∈ Set.Icc (0 : ℝ) 1 :=
    hg.wordComp_mapsTo j w ⟨le_rfl, zero_le_one⟩
  have h1 : cylinderRight g j w ∈ Set.Icc (0 : ℝ) 1 :=
    hg.wordComp_mapsTo j w ⟨zero_le_one, le_rfl⟩
  have habs_cons : |g i j (cylinderRight g j w) - g i j (cylinderLeft g j w)| =
      cylinderLength g i (j :: w) :=
    abs_of_pos hpos_cons
  have habs_tail : |cylinderRight g j w - cylinderLeft g j w| = cylinderLength g j w :=
    abs_of_pos hpos_tail
  have hbound := (hg.phiContractionOn i j).abs_sub_le_unitLipschitzNorm_mul h1 h0
  rwa [habs_cons, habs_tail] at hbound

private lemma prod_range_pair_eq_prod_pow (F : Fin 2 → Fin 2 → ℝ) (c : ℕ → Fin 2) (M : ℕ) :
    (∏ k ∈ Finset.range M, F (c k) (c (k + 1))) =
      ∏ a : Fin 2, ∏ b : Fin 2,
        (F a b) ^ ((Finset.range M).filter fun k ↦ c k = a ∧ c (k + 1) = b).card := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.prod_range_succ, ih]
    simp only [Fin.prod_univ_two, Finset.range_add_one, Finset.filter_insert]
    rcases fin_two_cases (c M) with hc0 | hc1 <;>
        rcases fin_two_cases (c (M + 1)) with hc'0 | hc'1
    · simp only [hc0, hc'0, true_and, ↓reduceIte, zero_ne_one, and_false, false_and]
      have hnot : M ∉ (Finset.range M).filter fun k ↦ c k = 0 ∧ c (k + 1) = 0 := by
        simp [Finset.mem_filter]
      rw [Finset.card_insert_of_notMem hnot, pow_succ]
      ring
    · simp only [hc0, hc'1, true_and, ↓reduceIte, zero_ne_one, one_ne_zero, and_false, false_and]
      have hnot : M ∉ (Finset.range M).filter fun k ↦ c k = 0 ∧ c (k + 1) = 1 := by
        simp [Finset.mem_filter]
      rw [Finset.card_insert_of_notMem hnot, pow_succ]
      ring
    · simp only [hc1, hc'0, true_and, ↓reduceIte, zero_ne_one, one_ne_zero, and_false, false_and]
      have hnot : M ∉ (Finset.range M).filter fun k ↦ c k = 1 ∧ c (k + 1) = 0 := by
        simp [Finset.mem_filter]
      rw [Finset.card_insert_of_notMem hnot, pow_succ]
      ring
    · simp only [hc1, hc'1, true_and, ↓reduceIte, one_ne_zero, and_false, false_and]
      have hnot : M ∉ (Finset.range M).filter fun k ↦ c k = 1 ∧ c (k + 1) = 1 := by
        simp [Finset.mem_filter]
      rw [Finset.card_insert_of_notMem hnot, pow_succ]
      ring

/-- Upper bound on cylinder lengths of a compatible system $g$ in terms of the Lipschitz norms
$\|g_{a,b}\|_{\mathrm{Lip}}$ and transition counts along $(c_0, \dots, c_M)$:
$|I^g_i(c_0, \dots, c_M)| \le \prod_{a,b \in \{0,1\}} \|g_{a,b}\|_{\mathrm{Lip}}^{N_{a,b}(M)}$. -/
theorem IsCompatibleSystem.cylinderLength_le_prod_unitLipschitzNorm
    {φ : ℝ → ℝ} {g : Fin 2 → Fin 2 → ℝ → ℝ} (hg : IsCompatibleSystem φ g)
    (i : Fin 2) (c : ℕ → Fin 2) (M : ℕ) :
    cylinderLength g i (List.ofFn fun k : Fin (M + 1) ↦ c k) ≤
      ∏ a : Fin 2, ∏ b : Fin 2,
        unitLipschitzNorm (g a b) ^
          ((Finset.range M).filter fun k ↦ c k = a ∧ c (k + 1) = b).card := by
  have htail : ∀ (m : ℕ) (d : ℕ → Fin 2),
      cylinderLength g (d 0) (List.ofFn fun k : Fin m ↦ d (k + 1)) ≤
        ∏ k ∈ Finset.range m, unitLipschitzNorm (g (d k) (d (k + 1))) := by
    intro m
    induction m with
    | zero =>
      intro d
      simp [cylinderLength_apply, cylinderLeft_apply, cylinderRight_apply]
    | succ m ih =>
      intro d
      rw [list_ofFn_succ_cons (fun k ↦ d (k + 1)) m, Finset.prod_range_succ']
      have hstep := hg.cylinderLength_cons_le (d 0) (d 1) (List.ofFn fun k : Fin m ↦ d (k + 2))
      have hrec := ih (fun k ↦ d (k + 1))
      have hlip_nn : 0 ≤ unitLipschitzNorm (g (d 0) (d 1)) := unitLipschitzNorm_nonneg _
      simpa only [Nat.zero_add, mul_comm] using
        hstep.trans (mul_le_mul_of_nonneg_left hrec hlip_nn)
  rw [list_ofFn_succ_cons c M,
    ← prod_range_pair_eq_prod_pow (fun a b ↦ unitLipschitzNorm (g a b)) c M]
  have hhead := hg.cylinderLength_cons_le i (c 0) (List.ofFn fun k : Fin M ↦ c (k + 1))
  have hhead_le : unitLipschitzNorm (g i (c 0)) *
      cylinderLength g (c 0) (List.ofFn fun k : Fin M ↦ c (k + 1)) ≤
      1 * cylinderLength g (c 0) (List.ofFn fun k : Fin M ↦ c (k + 1)) :=
    mul_le_mul_of_nonneg_right (hg.unitLipschitzNorm_le_one i (c 0))
      (hg.cylinderLength_pos _ _).le
  rw [one_mul] at hhead_le
  exact hhead.trans (hhead_le.trans (htail M c))

end UnitLipschitzNorm

/-! ### Non-linear singularity criterion -/

section NonlinearSingularity

private lemma wordCount_finTwo_eq_card_digits {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1)
    (a b : Fin 2) (M : ℕ) :
    Real.wordCount 2 x ![a, b] M =
      ((Finset.range M).filter
        fun k ↦ Real.digits x 2 k = a ∧ Real.digits x 2 (k + 1) = b).card := by
  rw [Real.wordCount_eq_card_digits, Int.fract_eq_self.mpr hx]
  refine congrArg Finset.card (Finset.filter_congr fun k _ ↦ ?_)
  rw [Fin.forall_fin_two]
  simp

private lemma exists_pos_shift_prod_lt_one_div_sixteen {L : Fin 2 → Fin 2 → ℝ}
    (hL_prod : (∏ a : Fin 2, ∏ b : Fin 2, L a b) < 1 / 16) :
    ∃ δ : ℝ, 0 < δ ∧
      (∏ a : Fin 2, ∏ b : Fin 2, (L a b + δ)) < 1 / 16 := by
  let P : ℝ → ℝ := fun δ ↦ (L 0 0 + δ) * (L 0 1 + δ) * (L 1 0 + δ) * (L 1 1 + δ)
  have hcont : ContinuousAt P 0 := by
    dsimp [P]
    fun_prop
  have hP0 : P 0 < 1 / 16 := by
    simpa [P, Fin.prod_univ_two, mul_assoc] using hL_prod
  obtain ⟨r, hr_pos, hr⟩ := Metric.continuousAt_iff.mp hcont ((1 / 16 - P 0) / 2) (by linarith)
  refine ⟨r / 2, half_pos hr_pos, ?_⟩
  have hdist : dist (r / 2) 0 < r := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hr_pos)]
    linarith
  have hbound := hr hdist
  rw [Real.dist_eq, abs_lt] at hbound
  have hP_eq : (∏ a : Fin 2, ∏ b : Fin 2, (L a b + r / 2)) = P (r / 2) := by
    simp [P, Fin.prod_univ_two, mul_assoc]
  rw [hP_eq]
  linarith

private lemma tendsto_two_pow_mul_prod_unitLipschitzNorm_zero
    {g : Fin 2 → Fin 2 → ℝ → ℝ}
    (hlip : (∏ a : Fin 2, ∏ b : Fin 2, unitLipschitzNorm (g a b)) < 1 / 16)
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hx_norm : Real.IsNormalInBase 2 x) :
    Tendsto (fun M : ℕ ↦
      (2 : ℝ) ^ (M + 1) *
        ∏ a : Fin 2, ∏ b : Fin 2,
          unitLipschitzNorm (g a b) ^
            ((Finset.range M).filter fun k ↦
              Real.digits x 2 k = a ∧ Real.digits x 2 (k + 1) = b).card)
      atTop (nhds 0) := by
  let L : Fin 2 → Fin 2 → ℝ := fun a b ↦ unitLipschitzNorm (g a b)
  obtain ⟨δ, hδ_pos, hδ_prod⟩ := exists_pos_shift_prod_lt_one_div_sixteen hlip
  let L' : Fin 2 → Fin 2 → ℝ := fun a b ↦ L a b + δ
  have hL'_pos : ∀ a b : Fin 2, 0 < L' a b := fun a b ↦
    add_pos_of_nonneg_of_pos (unitLipschitzNorm_nonneg _) hδ_pos
  have hL_le_L' : ∀ a b : Fin 2, L a b ≤ L' a b := fun a b ↦ le_add_of_nonneg_right hδ_pos.le
  let N_ab : Fin 2 → Fin 2 → ℕ → ℕ := fun a b M ↦
    ((Finset.range M).filter fun k ↦ Real.digits x 2 k = a ∧ Real.digits x 2 (k + 1) = b).card
  let A : ℕ → ℝ := fun M ↦
    (2 : ℝ) ^ (M + 1) * ∏ a : Fin 2, ∏ b : Fin 2, (L a b) ^ (N_ab a b M)
  let B : ℕ → ℝ := fun M ↦
    2 * Real.exp ((M : ℝ) *
      (Real.log 2 + ∑ a : Fin 2, ∑ b : Fin 2, ((N_ab a b M : ℝ) / (M : ℝ)) * Real.log (L' a b)))
  have hA_nonneg : ∀ M : ℕ, 0 ≤ A M := fun M ↦
    mul_nonneg (by positivity) (Finset.prod_nonneg fun a _ ↦ Finset.prod_nonneg fun b _ ↦
      pow_nonneg (unitLipschitzNorm_nonneg _) _)
  have hAB : ∀ᶠ M in atTop, A M ≤ B M := by
    filter_upwards [eventually_ge_atTop 1] with M hM
    have hM_ne : (M : ℝ) ≠ 0 := by positivity
    have hL_nn : ∀ a b : Fin 2, 0 ≤ L a b := fun a b ↦ unitLipschitzNorm_nonneg _
    have hL'_nn : ∀ a b : Fin 2, 0 ≤ L' a b := fun a b ↦ (hL'_pos a b).le
    have hpow_nn : ∀ a b : Fin 2, 0 ≤ (L a b) ^ (N_ab a b M) := fun a b ↦
      pow_nonneg (hL_nn a b) _
    have hpow'_nn : ∀ a b : Fin 2, 0 ≤ (L' a b) ^ (N_ab a b M) := fun a b ↦
      pow_nonneg (hL'_nn a b) _
    have hpow_le : ∀ a b : Fin 2, (L a b) ^ (N_ab a b M) ≤ (L' a b) ^ (N_ab a b M) := fun a b ↦
      pow_le_pow_left₀ (hL_nn a b) (hL_le_L' a b) _
    have hprod_le : (∏ a : Fin 2, ∏ b : Fin 2, (L a b) ^ (N_ab a b M)) ≤
        ∏ a : Fin 2, ∏ b : Fin 2, (L' a b) ^ (N_ab a b M) := by
      simp only [Fin.prod_univ_two]
      exact mul_le_mul
        (mul_le_mul (hpow_le 0 0) (hpow_le 0 1) (hpow_nn 0 1) (hpow'_nn 0 0))
        (mul_le_mul (hpow_le 1 0) (hpow_le 1 1) (hpow_nn 1 1) (hpow'_nn 1 0))
        (mul_nonneg (hpow_nn 1 0) (hpow_nn 1 1))
        (mul_nonneg (hpow'_nn 0 0) (hpow'_nn 0 1))
    have hexp_eq : B M = (2 : ℝ) ^ (M + 1) *
        ∏ a : Fin 2, ∏ b : Fin 2, (L' a b) ^ (N_ab a b M) := by
      have hterm : ∀ a b : Fin 2,
          (L' a b) ^ (N_ab a b M) =
            Real.exp ((M : ℝ) * (((N_ab a b M : ℝ) / (M : ℝ)) * Real.log (L' a b))) := by
        intro a b
        have hcancel : (M : ℝ) * (((N_ab a b M : ℝ) / (M : ℝ)) * Real.log (L' a b)) =
            (N_ab a b M : ℝ) * Real.log (L' a b) := by
          field_simp [hM_ne]
        rw [hcancel, ← Real.log_pow, Real.exp_log (pow_pos (hL'_pos a b) _)]
      have htwo : (2 : ℝ) ^ (M + 1) = 2 * Real.exp ((M : ℝ) * Real.log 2) := by
        rw [pow_succ', ← Real.log_pow, Real.exp_log (by positivity)]
      dsimp only [B]
      simp_rw [hterm, Fin.sum_univ_two, Fin.prod_univ_two, htwo]
      rw [mul_add, mul_add, mul_add, mul_add,
        Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add]
      ring
    rw [hexp_eq]
    exact mul_le_mul_of_nonneg_left hprod_le (by positivity)
  have hxIco : x ∈ Set.Ico (0 : ℝ) 1 := Set.Ioo_subset_Ico_self hx
  have hfreq : ∀ a b : Fin 2,
      Tendsto (fun M : ℕ ↦ (N_ab a b M : ℝ) / (M : ℝ)) atTop (nhds (1 / 4)) := by
    intro a b
    have hw := hx_norm.tendsto_wordCount_div (![a, b] : Fin 2 → Fin 2)
    have hcongr : (fun M : ℕ ↦ (Real.wordCount 2 x ![a, b] M : ℝ) / (M : ℝ)) =
        fun M : ℕ ↦ (N_ab a b M : ℝ) / (M : ℝ) := by
      ext M
      dsimp only [N_ab]
      rw [wordCount_finTwo_eq_card_digits hxIco a b M]
    rw [hcongr] at hw
    simpa [show (1 : ℝ) / (2 : ℝ) ^ 2 = 1 / 4 by norm_num] using hw
  let S : ℕ → ℝ := fun M ↦
    Real.log 2 + ∑ a : Fin 2, ∑ b : Fin 2, ((N_ab a b M : ℝ) / (M : ℝ)) * Real.log (L' a b)
  let S_lim : ℝ :=
    Real.log 2 + ∑ a : Fin 2, ∑ b : Fin 2, (1 / 4 : ℝ) * Real.log (L' a b)
  have hS_tend : Tendsto S atTop (nhds S_lim) := by
    dsimp only [S, S_lim]
    refine tendsto_const_nhds.add ?_
    simp only [Fin.sum_univ_two]
    exact (((hfreq 0 0).mul_const _).add ((hfreq 0 1).mul_const _)).add
      (((hfreq 1 0).mul_const _).add ((hfreq 1 1).mul_const _))
  have hSlim_neg : S_lim < 0 := by
    have h00 := hL'_pos 0 0
    have h01 := hL'_pos 0 1
    have h10 := hL'_pos 1 0
    have h11 := hL'_pos 1 1
    have hprod16_pos : 0 < 16 * (L' 0 0 * L' 0 1 * L' 1 0 * L' 1 1) := by positivity
    have hprod16_lt : 16 * (L' 0 0 * L' 0 1 * L' 1 0 * L' 1 1) < 1 := by
      have h4 : L' 0 0 * L' 0 1 * L' 1 0 * L' 1 1 < 1 / 16 := by
        simpa [Fin.prod_univ_two, mul_assoc] using hδ_prod
      linarith
    have hlog_neg : Real.log (16 * (L' 0 0 * L' 0 1 * L' 1 0 * L' 1 1)) < 0 :=
      Real.log_neg hprod16_pos hprod16_lt
    have hlog_expand :
        Real.log (16 * (L' 0 0 * L' 0 1 * L' 1 0 * L' 1 1)) =
          4 * Real.log 2 +
            (Real.log (L' 0 0) + Real.log (L' 0 1) + Real.log (L' 1 0) + Real.log (L' 1 1)) := by
      have h16 : (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
      rw [h16, Real.log_mul (by positivity) (by positivity), Real.log_pow,
        Real.log_mul (by positivity) h11.ne',
        Real.log_mul (by positivity) h10.ne',
        Real.log_mul h00.ne' h01.ne']
      push_cast
      ring
    have hSlim_eq : S_lim = (1 / 4 : ℝ) * Real.log (16 * (L' 0 0 * L' 0 1 * L' 1 0 * L' 1 1)) := by
      rw [hlog_expand]
      dsimp only [S_lim]
      simp only [Fin.sum_univ_two]
      ring
    rw [hSlim_eq]
    linarith
  have hS_ev : ∀ᶠ M in atTop, S M ≤ S_lim / 2 :=
    hS_tend.eventually (ge_mem_nhds (by linarith))
  have hB_le : ∀ᶠ M in atTop, B M ≤ 2 * Real.exp ((M : ℝ) * (S_lim / 2)) := by
    filter_upwards [hS_ev] with M hSM
    dsimp only [B]
    change 2 * Real.exp ((M : ℝ) * S M) ≤ 2 * Real.exp ((M : ℝ) * (S_lim / 2))
    gcongr
  have hC_tend : Tendsto (fun M : ℕ ↦ 2 * Real.exp ((M : ℝ) * (S_lim / 2))) atTop (nhds 0) := by
    have harg : Tendsto (fun M : ℕ ↦ (M : ℝ) * (S_lim / 2)) atTop atBot :=
      Tendsto.atTop_mul_const_of_neg (by linarith) tendsto_natCast_atTop_atTop
    simpa using (Real.tendsto_exp_atBot.comp harg).const_mul 2
  have hB_nonneg : ∀ M : ℕ, 0 ≤ B M := fun M ↦ by positivity
  have hB_tend : Tendsto B atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hC_tend
      (Eventually.of_forall hB_nonneg) hB_le
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hB_tend
    (Eventually.of_forall hA_nonneg) hAB

/-- **Main Theorem in the Non-Linear Dyadic-Source Case**:
if $\{f_{i,j}\}_{i,j \in \{0,1\}}$ is `dyadicSystem`, $\{g_{i,j}\}_{i,j \in \{0,1\}}$ is a
compatible system on $[0, 1]$, and $\prod_{i,j \in \{0,1\}} \|g_{i,j}\|_{\mathrm{Lip}} < 1 / 16$,
then the canonical solution component $\varphi_i$ is singular on $(0, 1)$ for each $i \in \{0, 1\}$.
-/
theorem conjSol_dyadic_isSingular_of_prod_unitLipschitzNorm_lt
    {φ : ℝ → ℝ} {g : Fin 2 → Fin 2 → ℝ → ℝ} (hg : IsCompatibleSystem φ g)
    (hlip : (∏ i : Fin 2, ∏ j : Fin 2, unitLipschitzNorm (g i j)) < 1 / 16)
    (i : Fin 2) :
    IsSingularOnUnitInterval (conjSol (maxHalfComparison φ) dyadicSystem g i) := by
  let φ' : ℝ → ℝ := maxHalfComparison φ
  have hf' : IsCompatibleSystem φ' dyadicSystem :=
    isCompatibleSystem_dyadicSystem_maxHalfComparison hg.isComparisonFunction
  have hg' : IsCompatibleSystem φ' g :=
    hg.mono_comparison (isComparisonFunction_maxHalfComparison hg.isComparisonFunction)
      (fun _ _ ↦ le_max_left _ _)
  refine conjSol_isSingular_of_ae_ratio_absurd hf' hg' i ?_
  filter_upwards [Real.ae_restrict_Ioo_isNormalInBase one_lt_two,
    ae_restrict_mem measurableSet_Ioo] with x hx_norm hxIoo hx_ep d hd c hc hlim
  have hc_eq : c = fun k ↦ Real.digits x 2 k :=
    (forall_mem_cylinderInterval_dyadicSystem_iff i hxIoo hx_ep c).mp hc
  subst hc_eq
  have hlim_zero :
      Tendsto (fun N : ℕ ↦
        cylinderLength g i (List.ofFn fun k : Fin N ↦ Real.digits x 2 k) /
          cylinderLength dyadicSystem i (List.ofFn fun k : Fin N ↦ Real.digits x 2 k))
        atTop (nhds 0) := by
    have hnonneg : ∀ N : ℕ, 0 ≤
        cylinderLength g i (List.ofFn fun k : Fin N ↦ Real.digits x 2 k) /
          cylinderLength dyadicSystem i (List.ofFn fun k : Fin N ↦ Real.digits x 2 k) := fun N ↦
      div_nonneg (hg.cylinderLength_pos i _).le
        (isCompatibleSystem_dyadicSystem.cylinderLength_pos i _).le
    have hupper : ∀ᶠ N in atTop,
        cylinderLength g i (List.ofFn fun k : Fin N ↦ Real.digits x 2 k) /
          cylinderLength dyadicSystem i (List.ofFn fun k : Fin N ↦ Real.digits x 2 k) ≤
        (2 : ℝ) ^ ((N - 1) + 1) *
          ∏ a : Fin 2, ∏ b : Fin 2,
            unitLipschitzNorm (g a b) ^
              ((Finset.range (N - 1)).filter fun k ↦
                Real.digits x 2 k = a ∧ Real.digits x 2 (k + 1) = b).card := by
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hN_eq : N = (N - 1) + 1 := (Nat.sub_add_cancel hN).symm
      rw [cylinderLength_dyadicSystem, List.length_ofFn, one_div, div_inv_eq_mul, mul_comm]
      have hbound :=
        hg.cylinderLength_le_prod_unitLipschitzNorm i (fun k ↦ Real.digits x 2 k) (N - 1)
      have hpow_eq : (2 : ℝ) ^ N = (2 : ℝ) ^ ((N - 1) + 1) := congrArg ((2 : ℝ) ^ ·) hN_eq
      rw [hpow_eq]
      exact mul_le_mul_of_nonneg_left (hN_eq ▸ hbound) (by positivity)
    have hshift_sub : Tendsto (fun N : ℕ ↦
        (2 : ℝ) ^ ((N - 1) + 1) *
          ∏ a : Fin 2, ∏ b : Fin 2,
            unitLipschitzNorm (g a b) ^
              ((Finset.range (N - 1)).filter fun k ↦
                Real.digits x 2 k = a ∧ Real.digits x 2 (k + 1) = b).card)
        atTop (nhds 0) := by
      rw [← tendsto_add_atTop_iff_nat 1]
      simpa using tendsto_two_pow_mul_prod_unitLipschitzNorm_zero hlip hxIoo hx_norm
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hshift_sub
      (Eventually.of_forall hnonneg) hupper
  exact hd.ne' (tendsto_nhds_unique hlim hlim_zero)

/-- **Singularity of Solutions in the Non-Linear Case**:
under `dyadicSystem` and a compatible system $\{g_{i,j}\}_{i,j \in \{0,1\}}$ with
$\prod_{i,j \in \{0,1\}} \|g_{i,j}\|_{\mathrm{Lip}} < 1 / 16$, both continuous boundary-normalized
solutions $\psi_0, \psi_1$ of `\eqref{eq:gd-dR-fe-def-alt}` are singular on $(0, 1)$. -/
theorem nonlinear_solution_isSingular
    {φ : ℝ → ℝ} {g : Fin 2 → Fin 2 → ℝ → ℝ} (hg : IsCompatibleSystem φ g)
    (hlip : (∏ i : Fin 2, ∏ j : Fin 2, unitLipschitzNorm (g i j)) < 1 / 16)
    {ψ : Fin 2 → ℝ → ℝ}
    (hcont : ∀ i : Fin 2, ContinuousOn (ψ i) (Set.Icc (0 : ℝ) 1))
    (h0 : ∀ i : Fin 2, ψ i 0 = 0) (h1 : ∀ i : Fin 2, ψ i 1 = 1)
    (heq : ∀ (i j : Fin 2), ∀ x ∈ Set.Icc (0 : ℝ) 1,
      g i j (ψ j x) = ψ i (dyadicSystem i j x)) :
    IsSingularOnUnitInterval (ψ 0) ∧ IsSingularOnUnitInterval (ψ 1) := by
  let φ' : ℝ → ℝ := maxHalfComparison φ
  have hf' : IsCompatibleSystem φ' dyadicSystem :=
    isCompatibleSystem_dyadicSystem_maxHalfComparison hg.isComparisonFunction
  have hg' : IsCompatibleSystem φ' g :=
    hg.mono_comparison (isComparisonFunction_maxHalfComparison hg.isComparisonFunction)
      (fun _ _ ↦ le_max_left _ _)
  have hsing : ∀ i : Fin 2, IsSingularOnUnitInterval (ψ i) := by
    intro i
    have hsol_sing := conjSol_dyadic_isSingular_of_prod_unitLipschitzNorm_lt hg hlip i
    rw [isSingularOnUnitInterval_iff] at hsol_sing ⊢
    filter_upwards [hsol_sing, ae_restrict_mem measurableSet_Ioo] with x hx_deriv hxIoo
    have hev : ψ i =ᶠ[𝓝 x] conjSol φ' dyadicSystem g i := by
      filter_upwards [Icc_mem_nhds hxIoo.1 hxIoo.2] with y hy
      exact conjSol_unique hf' hg' ψ hcont h0 h1 heq i hy
    exact hx_deriv.congr_of_eventuallyEq hev
  exact ⟨hsing 0, hsing 1⟩

end NonlinearSingularity

end Papers.arxiv_2603_21536
