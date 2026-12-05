module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dinghuai Wang, "On the Two-Weight Problem
   for One-Sided Maximal Operators in Higher Dimensions", arXiv:2609.08975,
   https://arxiv.org/abs/2609.08975. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2609_08975/README.md.
-/

public import PaperLib.Analysis.HarmonicAnalysis.OneSidedMaximal.Discrete
public import PaperLib.Analysis.HarmonicAnalysis.OneSidedMaximal.DiscreteNecessity
public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2609_08975.FiniteHardyOp

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Three-Dimensional Discrete Lattice Counterexample to $A_{p,\mathbb{Z}^3}^+$ Sufficiency

Formalization of the three-dimensional lattice one-sided maximal problem, the finite-block
embedding of the two-parameter Hardy operator $H_N$ into $M_{\mathbb{Z}^3}^+$, and the global
two-weight counterexample showing $A_{p,\mathbb{Z}^3}^+(w,v) < \infty$ fails to imply boundedness
$M_{\mathbb{Z}^3}^+ : \ell^p(v) \to \ell^{p,\infty}(w)$ for every $1 < p < \infty$.

## Main declarations

* **Finite lattice block**: `Papers.arxiv_2609_08975.latticeBlockOmega`,
  `Papers.arxiv_2609_08975.latticeBlockTau`, `Papers.arxiv_2609_08975.latticeBlockTauSupp`,
  `Papers.arxiv_2609_08975.latticeBlockDualV`, `Papers.arxiv_2609_08975.lemma_cube_slice`,
  `Papers.arxiv_2609_08975.latticeBlock_Ap_uniform`, `Papers.arxiv_2609_08975.latticeTestFun`,
  `Papers.arxiv_2609_08975.lemma_hardy_embedding`,
  `Papers.arxiv_2609_08975.exists_latticeBlock_bad_testFun`.
* **Infinite lattice counterexample**: `Papers.arxiv_2609_08975.latticeSeqN`,
  `Papers.arxiv_2609_08975.latticeShiftT`, `Papers.arxiv_2609_08975.latticeCenter`,
  `Papers.arxiv_2609_08975.latticeTransOmega`, `Papers.arxiv_2609_08975.latticeTransTau`,
  `Papers.arxiv_2609_08975.lattice_block_separation`,
  `Papers.arxiv_2609_08975.latticeGlobalW`, `Papers.arxiv_2609_08975.latticeGlobalSigma`,
  `Papers.arxiv_2609_08975.latticeGlobalV`,
  `Papers.arxiv_2609_08975.latticeGlobal_muckenhouptConst_lt_top`,
  `Papers.arxiv_2609_08975.latticeGlobal_weakOpNorm_eq_top`,
  `Papers.arxiv_2609_08975.theorem_lattice`.

## Source correspondence

Corresponds to Sections 2.1 and 2.3 of Dinghuai Wang, *On the Two-Weight Problem for One-Sided
Maximal Operators in Higher Dimensions* (`arXiv:2609.08975`,
`One-side-FF.tex`, lines 214–362 and 660–1008):

* : `Papers.arxiv_2609_08975.lemma_cube_slice`.
* Uniform block $A_{p,\mathbb{Z}^3}^+$ bound: `Papers.arxiv_2609_08975.latticeBlock_Ap_uniform`.
* : `Papers.arxiv_2609_08975.lemma_hardy_embedding`.
* `\eqref{eq:finite-lattice-bad}`: `Papers.arxiv_2609_08975.exists_latticeBlock_bad_testFun`.
*  and `\eqref{eq:block-separation}`:
  `Papers.arxiv_2609_08975.lattice_block_separation`.
*  and `\eqref{eq:lattice-weak}`:
  `Papers.arxiv_2609_08975.theorem_lattice`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2609_08975

private abbrev gridVec (i j : ℕ) (z : ℤ) : Fin 3 → ℤ := ![(i : ℤ), (j : ℤ), z]

private lemma gridVec_inj (z : ℤ) : Function.Injective (fun u : ℕ × ℕ ↦ gridVec u.1 u.2 z) :=
  fun _ _ h ↦ Prod.ext (Int.ofNat.inj (congrFun h 0)) (Int.ofNat.inj (congrFun h 1))

private lemma gridVec_eq_of_nonneg {x : Fin 3 → ℤ} (h0 : 0 ≤ x 0) (h1 : 0 ≤ x 1) :
    gridVec (x 0).toNat (x 1).toNat (x 2) = x := by
  ext k; fin_cases k <;> simp [h0, h1]

/-! ### 1. Finite Lattice Block Weights and Cube-Slice Estimates -/

section FiniteLatticeBlock

/-- Finite lattice block weight `ω_N(i, j, k) = μ_{ij} 1_{\{k = 0\}}` on `Fin 3 → ℤ`. -/
def latticeBlockOmega (N : ℕ) (x : Fin 3 → ℤ) : ℝ :=
  if 1 ≤ x 0 ∧ 1 ≤ x 1 ∧ x 2 = 0 then hardyMu N (x 0).toNat (x 1).toNat else 0

/-- Definitional unfolding of `latticeBlockOmega`. -/
theorem latticeBlockOmega_def (N : ℕ) (x : Fin 3 → ℤ) :
    latticeBlockOmega N x =
      if 1 ≤ x 0 ∧ 1 ≤ x 1 ∧ x 2 = 0 then hardyMu N (x 0).toNat (x 1).toNat else 0 := by rfl

/-- Nonnegativity of `latticeBlockOmega N x`. -/
theorem latticeBlockOmega_nonneg (N : ℕ) (x : Fin 3 → ℤ) : 0 ≤ latticeBlockOmega N x := by
  rw [latticeBlockOmega_def]; split_ifs; exacts [hardyMu_nonneg N _ _, le_rfl]

private lemma latticeBlockOmega_le_one (N : ℕ) (x : Fin 3 → ℤ) : latticeBlockOmega N x ≤ 1 := by
  rw [latticeBlockOmega_def]; split_ifs; exacts [hardyMu_le_one N _ _, by norm_num]

/-- Positivity characterization of `latticeBlockOmega N x`. -/
theorem latticeBlockOmega_pos_iff {N : ℕ} {x : Fin 3 → ℤ} :
    0 < latticeBlockOmega N x ↔ 1 ≤ x 0 ∧ x 0 ≤ (N : ℤ) ∧ 1 ≤ x 1 ∧ x 1 ≤ (N : ℤ) ∧
      x 0 + x 1 = (N : ℤ) + 1 ∧ x 2 = 0 := by
  rw [latticeBlockOmega_def]; split_ifs with h
  · rw [hardyMu_pos_iff]; omega
  · exact ⟨fun hlt ↦ absurd hlt (lt_irrefl 0), fun hx ↦ absurd ⟨hx.1, hx.2.2.1, hx.2.2.2.2.2⟩ h⟩

private lemma latticeBlockOmega_vec {N i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    latticeBlockOmega N (gridVec i j 0) = hardyMu N i j := by simp [latticeBlockOmega_def, hi, hj]

/-- Finite lattice block dual weight `τ_N(i, j, k) = (4N)^{3p'} ν_{ij} 1_{\{k = 4N\}}` on
`Fin 3 → ℤ`. -/
noncomputable def latticeBlockTau (p : ℝ) (N : ℕ) (x : Fin 3 → ℤ) : ℝ :=
  if 1 ≤ x 0 ∧ 1 ≤ x 1 ∧ x 2 = 4 * (N : ℤ) then
    (4 * N : ℝ) ^ (3 * hardyConj p) * hardyNu p N (x 0).toNat (x 1).toNat
  else 0

/-- Definitional unfolding of `latticeBlockTau`. -/
theorem latticeBlockTau_def (p : ℝ) (N : ℕ) (x : Fin 3 → ℤ) :
    latticeBlockTau p N x =
      if 1 ≤ x 0 ∧ 1 ≤ x 1 ∧ x 2 = 4 * (N : ℤ) then
        (4 * N : ℝ) ^ (3 * hardyConj p) * hardyNu p N (x 0).toNat (x 1).toNat
      else 0 := by rfl

/-- Nonnegativity of `latticeBlockTau p N x` for `1 < p`. -/
theorem latticeBlockTau_nonneg {p : ℝ} (hp : 1 < p) (N : ℕ) (x : Fin 3 → ℤ) :
    0 ≤ latticeBlockTau p N x := by
  rw [latticeBlockTau_def]; split_ifs
  exacts [mul_nonneg (Real.rpow_nonneg (by positivity) _) (hardyNu_nonneg hp N _ _), le_rfl]

/-- Positivity characterization of `latticeBlockTau p N x` for `1 < p`. -/
theorem latticeBlockTau_pos_iff {p : ℝ} (hp : 1 < p) {N : ℕ} {x : Fin 3 → ℤ} :
    0 < latticeBlockTau p N x ↔ 1 ≤ x 0 ∧ x 0 ≤ (N : ℤ) ∧ 1 ≤ x 1 ∧ x 1 ≤ (N : ℤ) ∧
      (N : ℤ) + 1 ≤ x 0 + x 1 ∧ x 2 = 4 * (N : ℤ) := by
  rw [latticeBlockTau_def]; split_ifs with h
  · refine ⟨fun hpos ↦ ?_, fun hx ↦ ?_⟩
    · have hnu := (hardyNu_pos_iff hp).1
        (pos_of_mul_pos_right hpos (Real.rpow_nonneg (by positivity) _)); omega
    · have : 1 ≤ N := by omega
      exact mul_pos (Real.rpow_pos_of_pos (by positivity) _) ((hardyNu_pos_iff hp).2 (by omega))
  · exact ⟨fun hlt ↦ absurd hlt (lt_irrefl 0), fun hx ↦ absurd ⟨hx.1, hx.2.2.1, hx.2.2.2.2.2⟩ h⟩

private lemma latticeBlockTau_vec {p : ℝ} {N i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    latticeBlockTau p N (gridVec i j (4 * (N : ℤ))) =
      (4 * N : ℝ) ^ (3 * hardyConj p) * hardyNu p N i j := by simp [latticeBlockTau_def, hi, hj]

/-- Finite support set `{(i, j, 4N) : (i, j) ∈ Λ_N, i + j ≥ N + 1}` of `latticeBlockTau`. -/
def latticeBlockTauSupp (N : ℕ) : Finset (Fin 3 → ℤ) :=
  ((hardyGrid N).filter fun u ↦ N + 1 ≤ u.1 + u.2).image
    fun u ↦ ![(u.1 : ℤ), (u.2 : ℤ), 4 * (N : ℤ)]

/-- Definitional unfolding of `latticeBlockTauSupp`. -/
theorem latticeBlockTauSupp_def (N : ℕ) :
    latticeBlockTauSupp N =
      ((hardyGrid N).filter fun u ↦ N + 1 ≤ u.1 + u.2).image
        fun u ↦ ![(u.1 : ℤ), (u.2 : ℤ), 4 * (N : ℤ)] := by rfl

/-- Membership characterization for `latticeBlockTauSupp N`. -/
theorem mem_latticeBlockTauSupp {N : ℕ} {x : Fin 3 → ℤ} :
    x ∈ latticeBlockTauSupp N ↔ 1 ≤ x 0 ∧ x 0 ≤ (N : ℤ) ∧ 1 ≤ x 1 ∧ x 1 ≤ (N : ℤ) ∧
      (N : ℤ) + 1 ≤ x 0 + x 1 ∧ x 2 = 4 * (N : ℤ) := by
  rw [latticeBlockTauSupp_def, Finset.mem_image]
  refine ⟨?_, fun hx ↦ ⟨((x 0).toNat, (x 1).toNat), ?_, ?_⟩⟩
  · rintro ⟨u, hu, rfl⟩; rw [Finset.mem_filter, mem_hardyGrid] at hu; simp; omega
  · rw [Finset.mem_filter, mem_hardyGrid]; omega
  · rw [← hx.2.2.2.2.2]; exact gridVec_eq_of_nonneg (by omega) (by omega)

private lemma mem_latticeBlockTauSupp_iff_pos {p : ℝ} (hp : 1 < p) {N : ℕ} {x : Fin 3 → ℤ} :
    x ∈ latticeBlockTauSupp N ↔ 0 < latticeBlockTau p N x :=
  mem_latticeBlockTauSupp.trans (latticeBlockTau_pos_iff hp).symm

/-- Dual block weight `τ_N^{1-p}` on `latticeBlockTauSupp N` (and `0` outside). -/
noncomputable def latticeBlockDualV (p : ℝ) (N : ℕ) (x : Fin 3 → ℤ) : ℝ :=
  if x ∈ latticeBlockTauSupp N then (latticeBlockTau p N x) ^ (1 - p) else 0

/-- Definitional unfolding of `latticeBlockDualV`. -/
theorem latticeBlockDualV_def (p : ℝ) (N : ℕ) (x : Fin 3 → ℤ) :
    latticeBlockDualV p N x =
      if x ∈ latticeBlockTauSupp N then (latticeBlockTau p N x) ^ (1 - p) else 0 := by rfl

private lemma latticeBlockDualV_eq_of_mem (p : ℝ) (N : ℕ) {x : Fin 3 → ℤ}
    (hx : x ∈ latticeBlockTauSupp N) :
    latticeBlockDualV p N x = (latticeBlockTau p N x) ^ (1 - p) := by
  simp [latticeBlockDualV_def, hx]

/-- Cube-slice geometry and exact `A_{a_1 a_2}` / `S_{a_1 a_2}` evaluations when both
`ω_N[Q^-] > 0` and `τ_N[Q^+] > 0`. -/
theorem lemma_cube_slice {p : ℝ} (hp : 1 < p) {N r : ℕ} (_hN : 1 ≤ N) (hr : 1 ≤ r)
    {a : Fin 3 → ℤ}
    (hω : 0 < ∑ x ∈ latticeCubeNeg a r, latticeBlockOmega N x)
    (hτ : 0 < ∑ y ∈ latticeCubePos a r, latticeBlockTau p N y) :
    4 * N ≤ 2 * (r - 1) ∧ N < r ∧
    1 ≤ a 0 ∧ a 0 ≤ (N : ℤ) ∧ 1 ≤ a 1 ∧ a 1 ≤ (N : ℤ) ∧
    ∑ x ∈ latticeCubeNeg a r, latticeBlockOmega N x = hardyA N (a 0).toNat (a 1).toNat ∧
    ∑ y ∈ latticeCubePos a r, latticeBlockTau p N y =
      (4 * N : ℝ) ^ (3 * hardyConj p) * hardyS p N (a 0).toNat (a 1).toNat := by
  obtain ⟨x₀, hx₀_mem, hx₀_pos⟩ : ∃ x ∈ latticeCubeNeg a r, 0 < latticeBlockOmega N x := by
    by_contra h; push Not at h
    linarith [Finset.sum_eq_zero fun x hx ↦ le_antisymm (h x hx) (latticeBlockOmega_nonneg N x)]
  obtain ⟨y₀, hy₀_mem, hy₀_pos⟩ : ∃ y ∈ latticeCubePos a r, 0 < latticeBlockTau p N y := by
    by_contra h; push Not at h
    linarith [Finset.sum_eq_zero fun y hy ↦ le_antisymm (h y hy) (latticeBlockTau_nonneg hp N y)]
  rw [mem_latticeCubeNeg] at hx₀_mem; rw [mem_latticeCubePos] at hy₀_mem
  rw [latticeBlockOmega_pos_iff] at hx₀_pos; rw [latticeBlockTau_pos_iff hp] at hy₀_pos
  have hx0 := hx₀_mem 0; have hx1 := hx₀_mem 1; have hx2 := hx₀_mem 2
  have hy0 := hy₀_mem 0; have hy1 := hy₀_mem 1; have hy2 := hy₀_mem 2
  have hsum_neg : ∑ x ∈ latticeCubeNeg a r, latticeBlockOmega N x =
      hardyA N (a 0).toNat (a 1).toNat := by
    let S := Finset.Icc 1 (a 0).toNat ×ˢ Finset.Icc 1 (a 1).toNat
    have hS_sub : S.image (fun u ↦ gridVec u.1 u.2 0) ⊆ latticeCubeNeg a r := by
      intro x hx; rcases Finset.mem_image.1 hx with ⟨u, hu, rfl⟩
      rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hu
      rw [mem_latticeCubeNeg]; intro k; fin_cases k <;> simp <;> omega
    have hS_zero : ∀ x ∈ latticeCubeNeg a r,
        x ∉ S.image (fun u ↦ gridVec u.1 u.2 0) → latticeBlockOmega N x = 0 := by
      intro x hx hxS; by_contra hne
      have hpos := latticeBlockOmega_pos_iff.1
        (lt_of_le_of_ne (latticeBlockOmega_nonneg N x) (Ne.symm hne))
      rw [mem_latticeCubeNeg] at hx; have hx0' := hx 0; have hx1' := hx 1
      apply hxS; refine Finset.mem_image.2 ⟨((x 0).toNat, (x 1).toNat), ?_, ?_⟩
      · rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]; omega
      · rw [← hpos.2.2.2.2.2]; exact gridVec_eq_of_nonneg (by omega) (by omega)
    rw [← Finset.sum_subset hS_sub hS_zero, Finset.sum_image (fun _ _ _ _ h ↦ gridVec_inj 0 h),
      Finset.sum_product, hardyA_def]
    refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hi hj; exact latticeBlockOmega_vec hi.1 hj.1
  have hsum_pos : ∑ y ∈ latticeCubePos a r, latticeBlockTau p N y =
      (4 * N : ℝ) ^ (3 * hardyConj p) * hardyS p N (a 0).toNat (a 1).toNat := by
    let T := Finset.Icc (a 0).toNat N ×ˢ Finset.Icc (a 1).toNat N
    have hT_sub : T.image (fun u ↦ gridVec u.1 u.2 (4 * (N : ℤ))) ⊆ latticeCubePos a r := by
      intro y hy; rcases Finset.mem_image.1 hy with ⟨u, hu, rfl⟩
      rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hu
      rw [mem_latticeCubePos]; intro k; fin_cases k <;> simp <;> omega
    have hT_zero : ∀ y ∈ latticeCubePos a r,
        y ∉ T.image (fun u ↦ gridVec u.1 u.2 (4 * (N : ℤ))) → latticeBlockTau p N y = 0 := by
      intro y hy hyT; by_contra hne
      have hpos := (latticeBlockTau_pos_iff hp).1
        (lt_of_le_of_ne (latticeBlockTau_nonneg hp N y) (Ne.symm hne))
      rw [mem_latticeCubePos] at hy; have hy0' := hy 0; have hy1' := hy 1
      apply hyT; refine Finset.mem_image.2 ⟨((y 0).toNat, (y 1).toNat), ?_, ?_⟩
      · rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]; omega
      · rw [← hpos.2.2.2.2.2]; exact gridVec_eq_of_nonneg (by omega) (by omega)
    rw [← Finset.sum_subset hT_sub hT_zero,
      Finset.sum_image (fun _ _ _ _ h ↦ gridVec_inj (4 * N) h),
      Finset.sum_product, hardyS_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hi hj; exact latticeBlockTau_vec (by omega) (by omega)
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, hsum_neg, hsum_pos⟩

/-- Uniform finite-block $A_{p,\mathbb{Z}^3}^+$ estimate:
`ω_N[Q^-] τ_N[Q^+]^{p - 1} ≤ 2^{3p} r^{3p}` uniformly in `N ≥ 1`, `r ≥ 1`, and `a ∈ ℤ^3`. -/
theorem latticeBlock_Ap_uniform {p : ℝ} (hp : 1 < p) {N r : ℕ} (hN : 1 ≤ N) (hr : 1 ≤ r)
    (a : Fin 3 → ℤ) :
    (∑ x ∈ latticeCubeNeg a r, latticeBlockOmega N x) *
      (∑ y ∈ latticeCubePos a r, latticeBlockTau p N y) ^ (p - 1) ≤
      2 ^ (3 * p) * (r : ℝ) ^ (3 * p) := by
  have hW_nn := Finset.sum_nonneg fun x (_ : x ∈ latticeCubeNeg a r) ↦ latticeBlockOmega_nonneg N x
  have hT_nn := Finset.sum_nonneg fun y (_ : y ∈ latticeCubePos a r) ↦ latticeBlockTau_nonneg hp N y
  by_cases hω : 0 < ∑ x ∈ latticeCubeNeg a r, latticeBlockOmega N x
  · by_cases hτ : 0 < ∑ y ∈ latticeCubePos a r, latticeBlockTau p N y
    · obtain ⟨h4N, _, _, _, _, _, hsum_neg, hsum_pos⟩ := lemma_cube_slice hp hN hr hω hτ
      have hij := (hardyA_pos_iff (by omega) (by omega)).1 (hsum_neg ▸ hω)
      have hS_nn : 0 ≤ hardyS p N (a 0).toNat (a 1).toNat := by
        rw [hardyS_def]; exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
          hardyNu_nonneg hp N _ _
      have hN_pos : (0 : ℝ) < 4 * (N : ℝ) := by positivity
      have hexp : 3 * hardyConj p * (p - 1) = 3 * p := by
        rw [hardyConj_def]; have hp1 : p - 1 ≠ 0 := (sub_pos.2 hp).ne'; field_simp
      rw [hsum_neg, hsum_pos, Real.mul_rpow (Real.rpow_nonneg hN_pos.le _) hS_nn, ← mul_assoc,
        mul_right_comm (hardyA N _ _),
        hardyA_mul_hardyS_rpow hp (by omega) (by omega) (by omega) (by omega) hij, one_mul,
        ← Real.rpow_mul hN_pos.le, hexp, ← Real.mul_rpow (by norm_num) (Nat.cast_nonneg r)]
      exact Real.rpow_le_rpow hN_pos.le
        (by exact_mod_cast (by omega : 4 * N ≤ 2 * r)) (by positivity)
    · rw [le_antisymm (not_lt.1 hτ) hT_nn, Real.zero_rpow (sub_pos.2 hp).ne', mul_zero]; positivity
  · rw [le_antisymm (not_lt.1 hω) hW_nn, zero_mul]; positivity

end FiniteLatticeBlock

/-! ### 2. Finite Hardy Embedding and Growth Lower Bound -/

section HardyEmbedding

private noncomputable abbrev blockOmegaMeas (N : ℕ) : Measure (Fin 3 → ℤ) :=
  Measure.count.withDensity (ENNReal.ofReal ∘ latticeBlockOmega N)

private noncomputable abbrev blockDualVMeas (p : ℝ) (N : ℕ) : Measure (Fin 3 → ℤ) :=
  Measure.count.withDensity (ENNReal.ofReal ∘ latticeBlockDualV p N)

/-- Embedded lattice test function `G_N(i, j, k) = (4N)^{3p'} g(i, j) ν_{ij} 1_{\{k = 4N\}}` on
`Fin 3 → ℤ`. -/
noncomputable def latticeTestFun (p : ℝ) (N : ℕ) (g : ℕ × ℕ → ℝ) (x : Fin 3 → ℤ) : ℝ :=
  if 1 ≤ x 0 ∧ 1 ≤ x 1 ∧ x 2 = 4 * (N : ℤ) then
    (4 * N : ℝ) ^ (3 * hardyConj p) * g ((x 0).toNat, (x 1).toNat) *
      hardyNu p N (x 0).toNat (x 1).toNat
  else 0

/-- Definitional unfolding of `latticeTestFun`. -/
theorem latticeTestFun_def (p : ℝ) (N : ℕ) (g : ℕ × ℕ → ℝ) (x : Fin 3 → ℤ) :
    latticeTestFun p N g x =
      if 1 ≤ x 0 ∧ 1 ≤ x 1 ∧ x 2 = 4 * (N : ℤ) then
        (4 * N : ℝ) ^ (3 * hardyConj p) * g ((x 0).toNat, (x 1).toNat) *
          hardyNu p N (x 0).toNat (x 1).toNat
      else 0 := by rfl

/-- Nonnegativity of `latticeTestFun p N g x` when `1 < p` and `g` is nonnegative on
`hardyGrid N`. -/
theorem latticeTestFun_nonneg {p : ℝ} (hp : 1 < p) {N : ℕ} {g : ℕ × ℕ → ℝ}
    (hg : ∀ u ∈ hardyGrid N, 0 ≤ g u) (x : Fin 3 → ℤ) : 0 ≤ latticeTestFun p N g x := by
  rw [latticeTestFun_def]; split_ifs
  · by_cases hu : ((x 0).toNat, (x 1).toNat) ∈ hardyGrid N
    · exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _) (hg _ hu))
        (hardyNu_nonneg hp N _ _)
    · rw [hardyNu_eq_zero_of_notMem p hu, mul_zero]
  · exact le_rfl

private lemma latticeTestFun_vec {p : ℝ} {N i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (g : ℕ × ℕ → ℝ) :
    latticeTestFun p N g (gridVec i j (4 * (N : ℤ))) =
      (4 * N : ℝ) ^ (3 * hardyConj p) * g (i, j) * hardyNu p N i j := by
  simp [latticeTestFun_def, hi, hj]

/-- The support of `latticeTestFun p N g` is contained in `latticeBlockTauSupp N` for `1 < p`. -/
theorem support_latticeTestFun_subset {p : ℝ} (hp : 1 < p) (N : ℕ) (g : ℕ × ℕ → ℝ) :
    Function.support (latticeTestFun p N g) ⊆ (latticeBlockTauSupp N : Set (Fin 3 → ℤ)) := by
  intro x hx; rw [Function.mem_support, latticeTestFun_def] at hx; split_ifs at hx with h
  · have hnu := (hardyNu_pos_iff hp).1
      (lt_of_le_of_ne (hardyNu_nonneg hp N _ _) fun h0 ↦ hx (by rw [← h0, mul_zero]))
    exact Finset.mem_coe.2 (mem_latticeBlockTauSupp.2 (by omega))
  · exact absurd rfl hx

private lemma hardy_embedding_maximal {p : ℝ} (hp : 1 < p) {N : ℕ} {g : ℕ × ℕ → ℝ}
    (hg : ∀ u ∈ hardyGrid N, 0 ≤ g u) {i j : ℕ} (hij : (i, j) ∈ hardyGrid N) :
    ENNReal.ofReal ((4 * N : ℝ) ^ (3 * hardyConj p) / (4 * N + 1 : ℝ) ^ 3 *
      hardyOp p N g i j) ≤
      discreteOneSidedMaximal 3 (latticeTestFun p N g) (![(i : ℤ), (j : ℤ), 0]) := by
  rw [mem_hardyGrid] at hij; let n : Fin 3 → ℤ := ![(i : ℤ), (j : ℤ), 0]
  let S := Finset.Icc i N ×ˢ Finset.Icc j N
  have hS_sub : S.image (fun u ↦ gridVec u.1 u.2 (4 * (N : ℤ))) ⊆
      latticeForwardBox n (4 * N + 1) := by
    intro x hx; rcases Finset.mem_image.1 hx with ⟨u, hu, rfl⟩
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hu
    rw [mem_latticeForwardBox]; intro k; fin_cases k <;> simp [n] <;> omega
  have hsum_le : ENNReal.ofReal ((4 * N : ℝ) ^ (3 * hardyConj p) * hardyOp p N g i j) ≤
      ∑ m ∈ latticeForwardBox n (4 * N + 1), ‖latticeTestFun p N g m‖ₑ := by
    calc ENNReal.ofReal ((4 * N : ℝ) ^ (3 * hardyConj p) * hardyOp p N g i j)
        = ENNReal.ofReal (∑ u ∈ S,
            (4 * N : ℝ) ^ (3 * hardyConj p) * g u * hardyNu p N u.1 u.2) := by
          congr 1; rw [Finset.sum_product, hardyOp_def, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by ring
      _ = ∑ u ∈ S, ENNReal.ofReal (latticeTestFun p N g (gridVec u.1 u.2 (4 * (N : ℤ)))) := by
          rw [ENNReal.ofReal_sum_of_nonneg]
          · refine Finset.sum_congr rfl fun u hu ↦ ?_
            rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hu
            rw [latticeTestFun_vec (by omega) (by omega) g]
          · intro u hu; rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hu
            exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _)
              (hg u (mem_hardyGrid.2 ⟨by omega, hu.1.2, by omega, hu.2.2⟩)))
              (hardyNu_nonneg hp N u.1 u.2)
      _ = ∑ m ∈ S.image (fun u ↦ gridVec u.1 u.2 (4 * (N : ℤ))),
            ‖latticeTestFun p N g m‖ₑ := by
          rw [Finset.sum_image (fun _ _ _ _ h ↦ gridVec_inj (4 * N) h)]
          exact Finset.sum_congr rfl fun u _ ↦
            (Real.eNorm_of_nonneg (latticeTestFun_nonneg hp hg _)).symm
      _ ≤ ∑ m ∈ latticeForwardBox n (4 * N + 1), ‖latticeTestFun p N g m‖ₑ :=
          Finset.sum_le_sum_of_subset hS_sub
  have hinv_eq : (((4 * N + 1 : ℕ) : ℝ≥0∞) ^ 3)⁻¹ =
      ENNReal.ofReal (((4 * N + 1 : ℝ) ^ 3)⁻¹) := by
    rw [show (4 * N + 1 : ℝ) = ((4 * N + 1 : ℕ) : ℝ) by push_cast; ring, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_inv_of_pos (by positivity)]
  have hHop_nn := mul_nonneg (Real.rpow_nonneg (by positivity) (3 * hardyConj p))
    (hardyOp_nonneg hp hg hij.1 hij.2.2.1)
  calc ENNReal.ofReal ((4 * N : ℝ) ^ (3 * hardyConj p) / (4 * N + 1 : ℝ) ^ 3 * hardyOp p N g i j)
      = (((4 * N + 1 : ℕ) : ℝ≥0∞) ^ 3)⁻¹ *
          ENNReal.ofReal ((4 * N : ℝ) ^ (3 * hardyConj p) * hardyOp p N g i j) := by
        rw [hinv_eq, ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
    _ ≤ (((4 * N + 1 : ℕ) : ℝ≥0∞) ^ 3)⁻¹ *
          ∑ m ∈ latticeForwardBox n (4 * N + 1), ‖latticeTestFun p N g m‖ₑ := by gcongr
    _ ≤ discreteOneSidedMaximal 3 (latticeTestFun p N g) n :=
        finsetAverage_le_discreteOneSidedMaximal (d := 3) (latticeTestFun p N g) n (by omega)

private lemma hardy_embedding_lp {p : ℝ} (hp : 1 < p) (N : ℕ) (g : ℕ × ℕ → ℝ) :
    ∑ x ∈ latticeBlockTauSupp N,
      |latticeTestFun p N g x| ^ p * (latticeBlockTau p N x) ^ (1 - p) =
      (4 * N : ℝ) ^ (3 * hardyConj p) * hardyLpNormNu p N g ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  rw [hardyLpNormNu_def, one_div, Real.rpow_inv_rpow (Finset.sum_nonneg fun u _ ↦
    mul_nonneg (Real.rpow_nonneg (abs_nonneg _) p) (hardyNu_nonneg hp N u.1 u.2)) hp0.ne']
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [latticeBlockTauSupp_def, hardyGrid_def]
  · let A := (4 * N : ℝ) ^ (3 * hardyConj p); have hA_pos : 0 < A := by dsimp [A]; positivity
    rw [latticeBlockTauSupp_def, Finset.sum_image (fun _ _ _ _ h ↦ gridVec_inj (4 * N) h),
      Finset.mul_sum, ← Finset.sum_filter_add_sum_filter_not (hardyGrid N)
        (fun u ↦ N + 1 ≤ u.1 + u.2)]
    have hzero : (∑ u ∈ (hardyGrid N).filter (fun u ↦ ¬ N + 1 ≤ u.1 + u.2),
        A * (|g u| ^ p * hardyNu p N u.1 u.2)) = 0 := Finset.sum_eq_zero fun u hu ↦ by
      rw [Finset.mem_filter] at hu; rw [hardyNu_eq_zero_of_add_le p (by omega), mul_zero, mul_zero]
    rw [hzero, add_zero]; refine Finset.sum_congr rfl fun u hu ↦ ?_
    rw [Finset.mem_filter, mem_hardyGrid] at hu
    have hnu_pos := hardyNu_pos hp hu.1.1 hu.1.2.1 hu.1.2.2.1 hu.1.2.2.2 hu.2
    rw [latticeTestFun_vec hu.1.1 hu.1.2.2.1 g, latticeBlockTau_vec hu.1.1 hu.1.2.2.1]
    change |A * g u * hardyNu p N u.1 u.2| ^ p * (A * hardyNu p N u.1 u.2) ^ (1 - p) =
      A * (|g u| ^ p * hardyNu p N u.1 u.2)
    rw [abs_mul, abs_mul, abs_of_pos hA_pos, abs_of_pos hnu_pos,
      Real.mul_rpow (mul_nonneg hA_pos.le (abs_nonneg _)) hnu_pos.le,
      Real.mul_rpow hA_pos.le (abs_nonneg _), Real.mul_rpow hA_pos.le hnu_pos.le]
    have hA_eq : A ^ p * A ^ (1 - p) = A := by rw [← Real.rpow_add hA_pos, add_sub_cancel,
      Real.rpow_one]
    have hnu_eq : hardyNu p N u.1 u.2 ^ p * hardyNu p N u.1 u.2 ^ (1 - p) =
        hardyNu p N u.1 u.2 := by rw [← Real.rpow_add hnu_pos, add_sub_cancel, Real.rpow_one]
    calc (A ^ p * |g u| ^ p * hardyNu p N u.1 u.2 ^ p) *
            (A ^ (1 - p) * hardyNu p N u.1 u.2 ^ (1 - p))
        = (A ^ p * A ^ (1 - p)) *
            (|g u| ^ p * (hardyNu p N u.1 u.2 ^ p * hardyNu p N u.1 u.2 ^ (1 - p))) := by ring
      _ = A * (|g u| ^ p * hardyNu p N u.1 u.2) := by rw [hA_eq, hnu_eq]

/-- Finite Hardy embedding: for `(i, j) ∈ Λ_N` and `g ≥ 0`,
`M_{\mathbb{Z}^3}^+ G_N(i, j, 0) ≥ (4N)^{3p'}/(4N + 1)^3 H_N g(i, j)` and
`∑_{τ_N > 0} |G_N|^p τ_N^{1-p} = (4N)^{3p'} ‖g‖_{ℓ^p(ν)}^p`. -/
theorem lemma_hardy_embedding {p : ℝ} (hp : 1 < p) {N : ℕ} {g : ℕ × ℕ → ℝ}
    (hg : ∀ u ∈ hardyGrid N, 0 ≤ g u) {i j : ℕ} (hij : (i, j) ∈ hardyGrid N) :
    ENNReal.ofReal ((4 * N : ℝ) ^ (3 * hardyConj p) / (4 * N + 1 : ℝ) ^ 3 *
      hardyOp p N g i j) ≤
      discreteOneSidedMaximal 3 (latticeTestFun p N g) (![(i : ℤ), (j : ℤ), 0]) ∧
    ∑ x ∈ latticeBlockTauSupp N,
      |latticeTestFun p N g x| ^ p * (latticeBlockTau p N x) ^ (1 - p) =
      (4 * N : ℝ) ^ (3 * hardyConj p) * hardyLpNormNu p N g ^ p :=
  ⟨hardy_embedding_maximal hp hg hij, hardy_embedding_lp hp N g⟩

private lemma eLpNorm_latticeTestFun_eq {p : ℝ} (hp : 1 < p) (N : ℕ) (g : ℕ × ℕ → ℝ) :
    eLpNorm (latticeTestFun p N g) (ENNReal.ofReal p) (blockDualVMeas p N) =
      ENNReal.ofReal ((4 * N : ℝ) ^ ((3 * hardyConj p) / p) * hardyLpNormNu p N g) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  rw [eLpNorm_count_withDensity_finset _ _ (latticeBlockTauSupp N)
    (fun x hx ↦ Function.notMem_support.1 fun hmem ↦ hx (support_latticeTestFun_subset hp N g hmem))
    (ENNReal.ofReal_pos.2 hp0).ne' ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp0.le]
  have hsum_eq : (∑ x ∈ latticeBlockTauSupp N,
      (ENNReal.ofReal ∘ latticeBlockDualV p N) x * ‖latticeTestFun p N g x‖ₑ ^ p) =
      ENNReal.ofReal ((4 * N : ℝ) ^ (3 * hardyConj p) * hardyLpNormNu p N g ^ p) := by
    rw [← hardy_embedding_lp hp N g, ENNReal.ofReal_sum_of_nonneg fun x _ ↦
      mul_nonneg (Real.rpow_nonneg (abs_nonneg _) p)
        (Real.rpow_nonneg (latticeBlockTau_nonneg hp N x) _)]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have h1 : ENNReal.ofReal (|latticeTestFun p N g x| ^ p) = ‖latticeTestFun p N g x‖ₑ ^ p := by
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le]
    have h2 : ENNReal.ofReal (latticeBlockTau p N x ^ (1 - p)) =
        (ENNReal.ofReal ∘ latticeBlockDualV p N) x := by
      rw [Function.comp_apply, latticeBlockDualV_eq_of_mem p N hx]
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg (abs_nonneg _) p), h1, h2, mul_comm]
  have hbase_nn : 0 ≤ (4 * N : ℝ) ^ (3 * hardyConj p) * hardyLpNormNu p N g ^ p :=
    mul_nonneg (Real.rpow_nonneg (by positivity) _)
      (Real.rpow_nonneg (hardyLpNormNu_nonneg hp N g) p)
  rw [hsum_eq, ENNReal.ofReal_rpow_of_nonneg (p := 1 / p) hbase_nn (one_div_pos.2 hp0).le,
    Real.mul_rpow (Real.rpow_nonneg (by positivity) _)
      (Real.rpow_nonneg (hardyLpNormNu_nonneg hp N g) p),
    ← Real.rpow_mul (by positivity), ← Real.rpow_mul (hardyLpNormNu_nonneg hp N g),
    mul_one_div_cancel hp0.ne', Real.rpow_one, mul_one_div]

private lemma hardyWeakNormMu_le_eLorentzNorm_latticeBlockOmega {p : ℝ} (hp : 1 < p)
    (N : ℕ) {g : ℕ × ℕ → ℝ} (hg : ∀ u ∈ hardyGrid N, 0 ≤ g u) :
    ENNReal.ofReal ((4 * N : ℝ) ^ (3 * hardyConj p) / (4 * N + 1 : ℝ) ^ 3) *
      hardyWeakNormMu p N (fun u ↦ hardyOp p N g u.1 u.2) ≤
      eLorentzNorm (discreteOneSidedMaximal 3 (latticeTestFun p N g)) (ENNReal.ofReal p) ∞
        (blockOmegaMeas N) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [Nat.cast_zero, mul_zero, Real.zero_rpow (mul_pos (by norm_num) (hardyConj_pos hp)).ne',
      zero_div, ENNReal.ofReal_zero, zero_mul]; exact zero_le
  · let α := (4 * N : ℝ) ^ (3 * hardyConj p) / (4 * N + 1 : ℝ) ^ 3
    have hα_pos : 0 < α := by dsimp [α]; positivity
    rw [hardyWeakNormMu_eq_iSup hp0, ENNReal.mul_iSup]
    refine iSup_le fun t ↦ ?_; rw [ENNReal.mul_iSup]; refine iSup_le fun (ht : 0 < t) ↦ ?_
    rw [eLorentzNorm_top_right_eq_iSup_meas_lt _ (ENNReal.ofReal_pos.2 hp0).ne'
      ENNReal.ofReal_ne_top, ENNReal.toReal_inv, ENNReal.toReal_ofReal hp0.le]
    let U := (hardyGrid N).filter fun u ↦ t < |hardyOp p N g u.1 u.2|
    have hU_sub : (U.image (fun u ↦ gridVec u.1 u.2 0) : Set (Fin 3 → ℤ)) ⊆
        {x | ENNReal.ofReal (α * t) <
          ‖discreteOneSidedMaximal 3 (latticeTestFun p N g) x‖ₑ} := by
      intro x hx; rw [Finset.mem_coe, Finset.mem_image] at hx
      rcases hx with ⟨u, hu, rfl⟩; rw [Finset.mem_filter, mem_hardyGrid] at hu
      rw [abs_of_nonneg (hardyOp_nonneg hp hg hu.1.1 hu.1.2.2.1)] at hu
      have hlt := (ENNReal.ofReal_lt_ofReal_iff (mul_pos hα_pos (ht.trans hu.2))).2
        (mul_lt_mul_of_pos_left hu.2 hα_pos)
      simpa only [Set.mem_ofPred_eq, eNorm_eq_self] using
        hlt.trans_le (hardy_embedding_maximal hp hg (mem_hardyGrid.2 hu.1))
    have hmeas_le : ENNReal.ofReal (∑ u ∈ U, hardyMu N u.1 u.2) ≤
        (blockOmegaMeas N) {x | ENNReal.ofReal (α * t) <
          ‖discreteOneSidedMaximal 3 (latticeTestFun p N g) x‖ₑ} := by
      have hsum_eq : ENNReal.ofReal (∑ u ∈ U, hardyMu N u.1 u.2) =
          ∑ x ∈ U.image (fun u ↦ gridVec u.1 u.2 0),
            (ENNReal.ofReal ∘ latticeBlockOmega N) x := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun u _ ↦ hardyMu_nonneg N u.1 u.2),
          Finset.sum_image (fun _ _ _ _ h ↦ gridVec_inj 0 h)]
        refine Finset.sum_congr rfl fun u hu ↦ ?_; rw [Finset.mem_filter, mem_hardyGrid] at hu
        rw [Function.comp_apply, latticeBlockOmega_vec hu.1.1 hu.1.2.2.1]
      rw [hsum_eq, ← count_withDensity_finset]; exact measure_mono hU_sub
    have hpow_le : ENNReal.ofReal ((∑ u ∈ U, hardyMu N u.1 u.2) ^ (1 / p)) ≤
        (blockOmegaMeas N) {x | ENNReal.ofReal (α * t) <
          ‖discreteOneSidedMaximal 3 (latticeTestFun p N g) x‖ₑ} ^ p⁻¹ := by
      rw [one_div, ← ENNReal.ofReal_rpow_of_nonneg
        (Finset.sum_nonneg fun (u : ℕ × ℕ) _ ↦ hardyMu_nonneg N u.1 u.2) (inv_nonneg.2 hp0.le)]
      exact ENNReal.rpow_le_rpow hmeas_le (inv_nonneg.2 hp0.le)
    have hmul_lhs :
        ENNReal.ofReal ((4 * N : ℝ) ^ (3 * hardyConj p) / (4 * N + 1 : ℝ) ^ 3) *
          ENNReal.ofReal (t * (∑ u ∈ U, hardyMu N u.1 u.2) ^ (1 / p)) =
        ENNReal.ofReal (α * t) * ENNReal.ofReal ((∑ u ∈ U, hardyMu N u.1 u.2) ^ (1 / p)) := by
      change ENNReal.ofReal α * ENNReal.ofReal (t * _) = _
      rw [← ENNReal.ofReal_mul hα_pos.le, ← mul_assoc,
        ENNReal.ofReal_mul (mul_nonneg hα_pos.le ht.le)]
    calc ENNReal.ofReal ((4 * N : ℝ) ^ (3 * hardyConj p) / (4 * N + 1 : ℝ) ^ 3) *
            ENNReal.ofReal (t * (∑ u ∈ U, hardyMu N u.1 u.2) ^ (1 / p))
        = ENNReal.ofReal (α * t) *
            ENNReal.ofReal ((∑ u ∈ U, hardyMu N u.1 u.2) ^ (1 / p)) := hmul_lhs
      _ ≤ ENNReal.ofReal (α * t) * (blockOmegaMeas N) {x | ENNReal.ofReal (α * t) <
            ‖discreteOneSidedMaximal 3 (latticeTestFun p N g) x‖ₑ} ^ p⁻¹ := by gcongr
      _ ≤ _ := le_iSup₂_of_le (α * t) (mul_pos hα_pos ht) le_rfl

/-- Unbounded growth on finite lattice blocks (`\eqref{eq:finite-lattice-bad}`): for `1 < p`, there
exists `c > 0` such that for all `N ≥ 8`, there is a nonnegative test function `G` supported on
`supp τ_N` with `0 < ‖G‖_{ℓ^p(τ_N^{1-p})} < ∞` and weak-type ratio at least
`c (log N)^{1/p'}`. -/
theorem exists_latticeBlock_bad_testFun {p : ℝ} (hp : 1 < p) :
    ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 8 ≤ N →
      ∃ G : (Fin 3 → ℤ) → ℝ,
        Function.support G ⊆ (latticeBlockTauSupp N : Set (Fin 3 → ℤ)) ∧ (∀ x, 0 ≤ G x) ∧
        0 < eLpNorm G (ENNReal.ofReal p)
          (Measure.count.withDensity (ENNReal.ofReal ∘ latticeBlockDualV p N)) ∧
        eLpNorm G (ENNReal.ofReal p)
          (Measure.count.withDensity (ENNReal.ofReal ∘ latticeBlockDualV p N)) < ∞ ∧
        ENNReal.ofReal (c * (Real.log N) ^ (1 / hardyConj p)) ≤
          eLorentzNorm (discreteOneSidedMaximal 3 G) (ENNReal.ofReal p) ∞
            (Measure.count.withDensity (ENNReal.ofReal ∘ latticeBlockOmega N)) /
          eLpNorm G (ENNReal.ofReal p)
            (Measure.count.withDensity (ENNReal.ofReal ∘ latticeBlockDualV p N)) := by
  obtain ⟨c₀, hc₀, hCN⟩ := hardyOpWeakNorm_lower_bound hp; have hp' := hardyConj_pos hp
  refine ⟨(1 / 16 : ℝ) * c₀, by positivity, fun N hN ↦ ?_⟩
  obtain ⟨g, _, hg_nn, hg_pos, _⟩ := exists_hardyOp_good_test_fun hp hN
  let G := latticeTestFun p N g
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (by omega)
  have hlog_pos : 0 < Real.log N := lt_of_lt_of_le zero_lt_one (one_le_log_of_eight_le hN)
  let E := (4 * N : ℝ) ^ ((3 * hardyConj p) / p) * hardyLpNormNu p N g
  have hE_pos : 0 < E := mul_pos (Real.rpow_pos_of_pos (by positivity) _) hg_pos
  have hLp_eq : eLpNorm G (ENNReal.ofReal p) (blockDualVMeas p N) = ENNReal.ofReal E :=
    eLpNorm_latticeTestFun_eq hp N g
  have hLp_pos : 0 < eLpNorm G (ENNReal.ofReal p) (blockDualVMeas p N) :=
    hLp_eq ▸ ENNReal.ofReal_pos.2 hE_pos
  have hLp_top : eLpNorm G (ENNReal.ofReal p) (blockDualVMeas p N) < ∞ :=
    hLp_eq ▸ ENNReal.ofReal_lt_top
  refine ⟨G, support_latticeTestFun_subset hp N g, fun x ↦ latticeTestFun_nonneg hp
    (fun u _ ↦ hg_nn u) x, hLp_pos, hLp_top, ?_⟩
  let α := (4 * N : ℝ) ^ (3 * hardyConj p) / (4 * N + 1 : ℝ) ^ 3
  have hα_pos : 0 < α := by dsimp [α]; positivity
  have hpow_split : (4 * N : ℝ) ^ (3 * hardyConj p) =
      (4 * N : ℝ) ^ ((3 * hardyConj p) / p) * (4 * N : ℝ) ^ 3 := by
    rw [← Real.rpow_natCast (4 * N : ℝ) 3, ← Real.rpow_add (by positivity)]; congr 1
    have hconj := one_div_add_one_div_hardyConj hp; have hp'ne : hardyConj p ≠ 0 := hp'.ne'
    have h3 : (3 * hardyConj p) / p + (3 : ℕ) = 3 * hardyConj p * (1 / p + 1 / hardyConj p) := by
      norm_num; field_simp
    rw [h3, hconj, mul_one]
  have hratio_ge : (1 / 8 : ℝ) ≤ (4 * N : ℝ) ^ 3 / (4 * N + 1 : ℝ) ^ 3 := by
    have hN' : (8 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hden : (0 : ℝ) < 4 * N + 1 := by positivity
    have hdiv : (1 / 2 : ℝ) ≤ (4 * N : ℝ) / (4 * N + 1 : ℝ) := by
      rw [div_le_div_iff₀ (by norm_num) hden]; linarith
    have hpow := pow_le_pow_left₀ (by norm_num) hdiv 3; rw [← div_pow]; norm_num at hpow; exact hpow
  have hα_ge : (1 / 8 : ℝ) * (4 * N : ℝ) ^ ((3 * hardyConj p) / p) ≤ α := by
    dsimp [α]; rw [hpow_split, mul_comm ((4 * N : ℝ) ^ ((3 * hardyConj p) / p)),
      mul_div_right_comm ((4 * N : ℝ) ^ 3)]; gcongr
  have hreal_le : ((1 / 16 : ℝ) * c₀ * (Real.log N) ^ (1 / hardyConj p)) * E ≤
      α * ((1 / 2 : ℝ) * hardyLpNormNu p N g * (c₀ * (Real.log N) ^ (1 / hardyConj p))) := by
    calc ((1 / 16 : ℝ) * c₀ * (Real.log N) ^ (1 / hardyConj p)) * E
        = ((1 / 8 : ℝ) * (4 * N : ℝ) ^ ((3 * hardyConj p) / p)) *
            ((1 / 2 : ℝ) * hardyLpNormNu p N g * (c₀ * (Real.log N) ^ (1 / hardyConj p))) := by
          dsimp [E]; ring
      _ ≤ α * ((1 / 2 : ℝ) * hardyLpNormNu p N g * (c₀ * (Real.log N) ^ (1 / hardyConj p))) := by
          gcongr
  have henn_le : ENNReal.ofReal ((1 / 16 : ℝ) * c₀ * (Real.log N) ^ (1 / hardyConj p)) *
      eLpNorm G (ENNReal.ofReal p) (blockDualVMeas p N) ≤
      eLorentzNorm (discreteOneSidedMaximal 3 G) (ENNReal.ofReal p) ∞ (blockOmegaMeas N) := by
    rw [hLp_eq, ← ENNReal.ofReal_mul (by positivity)]
    calc ENNReal.ofReal (((1 / 16 : ℝ) * c₀ * (Real.log N) ^ (1 / hardyConj p)) * E)
        ≤ ENNReal.ofReal (α * ((1 / 2 : ℝ) * hardyLpNormNu p N g *
            (c₀ * (Real.log N) ^ (1 / hardyConj p)))) := ENNReal.ofReal_le_ofReal hreal_le
      _ = ENNReal.ofReal α * (ENNReal.ofReal ((1 / 2 : ℝ) * hardyLpNormNu p N g) *
            ENNReal.ofReal (c₀ * (Real.log N) ^ (1 / hardyConj p))) := by
          rw [ENNReal.ofReal_mul hα_pos.le, ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal α * (ENNReal.ofReal ((1 / 2 : ℝ) * hardyLpNormNu p N g) *
            hardyOpWeakNorm p N) := by gcongr; exact (hCN N hN).1
      _ ≤ ENNReal.ofReal α * hardyWeakNormMu p N (fun u ↦ hardyOp p N g u.1 u.2) := by gcongr
      _ ≤ eLorentzNorm (discreteOneSidedMaximal 3 G) (ENNReal.ofReal p) ∞ (blockOmegaMeas N) :=
          hardyWeakNormMu_le_eLorentzNorm_latticeBlockOmega hp N (fun u _ ↦ hg_nn u)
  exact (ENNReal.le_div_iff_mul_le (Or.inl hLp_pos.ne') (Or.inl hLp_top.ne)).2 henn_le

end HardyEmbedding

/-! ### 3. Block Separation and Infinite Lattice Counterexample -/

section InfiniteLatticeCounterexample

/-- Block sizes `N_k = 2^{k + 3}` (`N_0 = 8`). -/
def latticeSeqN (k : ℕ) : ℕ := 2 ^ (k + 3)

/-- Definitional unfolding of `latticeSeqN`. -/
theorem latticeSeqN_def (k : ℕ) : latticeSeqN k = 2 ^ (k + 3) := by rfl

private lemma eight_le_latticeSeqN (k : ℕ) : 8 ≤ latticeSeqN k := by
  rw [latticeSeqN_def]
  exact (by norm_num : 8 = 2 ^ 3) ▸ Nat.pow_le_pow_right (by norm_num) (by omega)

private lemma latticeSeqN_mono {i j : ℕ} (hij : i ≤ j) : latticeSeqN i ≤ latticeSeqN j := by
  rw [latticeSeqN_def, latticeSeqN_def]; exact Nat.pow_le_pow_right (by norm_num) (by omega)

/-- Inductive translation offsets `T_0 = 0`, `T_{k + 1} = T_k + 10 N_{k + 1}`. -/
def latticeShiftT : ℕ → ℕ
  | 0 => 0
  | k + 1 => latticeShiftT k + 10 * latticeSeqN (k + 1)

/-- Base offset `latticeShiftT 0 = 0`. -/
@[simp] theorem latticeShiftT_zero : latticeShiftT 0 = 0 := by rfl

/-- Recursive step `latticeShiftT (k + 1) = latticeShiftT k + 10 * latticeSeqN (k + 1)`. -/
@[simp] theorem latticeShiftT_succ (k : ℕ) :
    latticeShiftT (k + 1) = latticeShiftT k + 10 * latticeSeqN (k + 1) := by rfl

private lemma latticeShiftT_mono {i j : ℕ} (hij : i ≤ j) : latticeShiftT i ≤ latticeShiftT j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact ih.trans (Nat.le_add_right _ _)

private lemma latticeShiftT_gap {i j : ℕ} (hij : i < j) :
    latticeShiftT i + 10 * latticeSeqN j ≤ latticeShiftT j := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  rw [latticeShiftT_succ]; exact Nat.add_le_add_right (latticeShiftT_mono (by omega)) _

private lemma le_latticeShiftT (k : ℕ) : k ≤ latticeShiftT k := by
  induction k with
  | zero => simp
  | succ k ih => rw [latticeShiftT_succ]; have := eight_le_latticeSeqN (k + 1); omega

/-- Block center `c_k = (T_k, -T_k, 0)` in `Fin 3 → ℤ`. -/
def latticeCenter (k : ℕ) : Fin 3 → ℤ := ![(latticeShiftT k : ℤ), -(latticeShiftT k : ℤ), 0]

/-- Definitional unfolding of `latticeCenter`. -/
theorem latticeCenter_def (k : ℕ) :
    latticeCenter k = ![(latticeShiftT k : ℤ), -(latticeShiftT k : ℤ), 0] := by rfl

/-- Translated lower block weight `ω_k(x) = ω_{N_k}(x - c_k)`. -/
def latticeTransOmega (k : ℕ) (x : Fin 3 → ℤ) : ℝ :=
  latticeBlockOmega (latticeSeqN k) (x - latticeCenter k)

/-- Definitional unfolding of `latticeTransOmega`. -/
theorem latticeTransOmega_def (k : ℕ) (x : Fin 3 → ℤ) :
    latticeTransOmega k x = latticeBlockOmega (latticeSeqN k) (x - latticeCenter k) := by rfl

private lemma latticeTransOmega_nonneg (k : ℕ) (x : Fin 3 → ℤ) : 0 ≤ latticeTransOmega k x :=
  latticeBlockOmega_nonneg _ _

private lemma latticeTransOmega_pos_iff {k : ℕ} {x : Fin 3 → ℤ} :
    0 < latticeTransOmega k x ↔
      (latticeShiftT k : ℤ) + 1 ≤ x 0 ∧ x 0 ≤ (latticeShiftT k : ℤ) + (latticeSeqN k : ℤ) ∧
      -(latticeShiftT k : ℤ) + 1 ≤ x 1 ∧ x 1 ≤ -(latticeShiftT k : ℤ) + (latticeSeqN k : ℤ) ∧
      x 0 + x 1 = (latticeSeqN k : ℤ) + 1 ∧ x 2 = 0 := by
  rw [latticeTransOmega_def, latticeBlockOmega_pos_iff]
  simp only [Pi.sub_apply, latticeCenter_def, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]; omega

/-- Translated upper block weight `τ_k(x) = τ_{N_k}(x - c_k)`. -/
noncomputable def latticeTransTau (p : ℝ) (k : ℕ) (x : Fin 3 → ℤ) : ℝ :=
  latticeBlockTau p (latticeSeqN k) (x - latticeCenter k)

/-- Definitional unfolding of `latticeTransTau`. -/
theorem latticeTransTau_def (p : ℝ) (k : ℕ) (x : Fin 3 → ℤ) :
    latticeTransTau p k x = latticeBlockTau p (latticeSeqN k) (x - latticeCenter k) := by rfl

private lemma latticeTransTau_nonneg {p : ℝ} (hp : 1 < p) (k : ℕ) (x : Fin 3 → ℤ) :
    0 ≤ latticeTransTau p k x := latticeBlockTau_nonneg hp _ _

private lemma latticeTransTau_pos_iff {p : ℝ} (hp : 1 < p) {k : ℕ} {x : Fin 3 → ℤ} :
    0 < latticeTransTau p k x ↔
      (latticeShiftT k : ℤ) + 1 ≤ x 0 ∧ x 0 ≤ (latticeShiftT k : ℤ) + (latticeSeqN k : ℤ) ∧
      -(latticeShiftT k : ℤ) + 1 ≤ x 1 ∧ x 1 ≤ -(latticeShiftT k : ℤ) + (latticeSeqN k : ℤ) ∧
      (latticeSeqN k : ℤ) + 1 ≤ x 0 + x 1 ∧ x 2 = 4 * (latticeSeqN k : ℤ) := by
  rw [latticeTransTau_def, latticeBlockTau_pos_iff hp]
  simp only [Pi.sub_apply, latticeCenter_def, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]; omega

private lemma latticeTransOmega_eq_zero_of_lt {k : ℕ} {x : Fin 3 → ℤ} (hk : (x 0).toNat < k) :
    latticeTransOmega k x = 0 := by
  by_contra hne; have hpos := latticeTransOmega_pos_iff.1
    (lt_of_le_of_ne (latticeTransOmega_nonneg k x) (Ne.symm hne))
  have := le_latticeShiftT k; omega

private lemma latticeTransTau_eq_zero_of_lt {p : ℝ} (hp : 1 < p) {k : ℕ} {x : Fin 3 → ℤ}
    (hk : (x 0).toNat < k) : latticeTransTau p k x = 0 := by
  by_contra hne; have hpos := (latticeTransTau_pos_iff hp).1
    (lt_of_le_of_ne (latticeTransTau_nonneg hp k x) (Ne.symm hne))
  have := le_latticeShiftT k; omega

/-- Block separation lemma (, `\eqref{eq:block-separation}`):
if `ω_i(x) > 0`, `τ_j(y) > 0`, and `x ⪯ y` coordinatewise, then `i = j`. -/
theorem lattice_block_separation {p : ℝ} (hp : 1 < p) {i j : ℕ} {x y : Fin 3 → ℤ}
    (hx : 0 < latticeTransOmega i x) (hy : 0 < latticeTransTau p j y)
    (hxy : ∀ r : Fin 3, x r ≤ y r) : i = j := by
  rw [latticeTransOmega_pos_iff] at hx; rw [latticeTransTau_pos_iff hp] at hy
  have h0 := hxy 0; have h1 := hxy 1
  rcases lt_trichotomy i j with hij | rfl | hij
  · have hgap := latticeShiftT_gap hij; have hNj := eight_le_latticeSeqN j
    have hNi := latticeSeqN_mono hij.le; omega
  · rfl
  · have hgap := latticeShiftT_gap hij; have hNi := eight_le_latticeSeqN i
    have hNj := latticeSeqN_mono hij.le; omega

/-- Global lower lattice weight `w = ∑_{k=0}^∞ ω_k` on `Fin 3 → ℤ`. -/
noncomputable def latticeGlobalW (x : Fin 3 → ℤ) : ℝ := ∑' k : ℕ, latticeTransOmega k x

/-- Definitional unfolding of `latticeGlobalW`. -/
theorem latticeGlobalW_def (x : Fin 3 → ℤ) :
    latticeGlobalW x = ∑' k : ℕ, latticeTransOmega k x := by rfl

private lemma latticeGlobalW_eq_sum (x : Fin 3 → ℤ) :
    latticeGlobalW x = ∑ k ∈ Finset.Iic (x 0).toNat, latticeTransOmega k x :=
  tsum_eq_sum fun k hk ↦ latticeTransOmega_eq_zero_of_lt (by simpa using hk)

/-- Nonnegativity of `latticeGlobalW x`. -/
theorem latticeGlobalW_nonneg (x : Fin 3 → ℤ) : 0 ≤ latticeGlobalW x := by
  rw [latticeGlobalW_eq_sum]; exact Finset.sum_nonneg fun k _ ↦ latticeTransOmega_nonneg k x

private lemma latticeTransOmega_le_latticeGlobalW (k : ℕ) (x : Fin 3 → ℤ) :
    latticeTransOmega k x ≤ latticeGlobalW x := by
  by_cases hk : k ≤ (x 0).toNat
  · rw [latticeGlobalW_eq_sum]
    exact Finset.single_le_sum (fun m _ ↦ latticeTransOmega_nonneg m x) (Finset.mem_Iic.2 hk)
  · rw [latticeTransOmega_eq_zero_of_lt (by omega)]; exact latticeGlobalW_nonneg x

/-- Upper bound `latticeGlobalW x ≤ 1`. -/
theorem latticeGlobalW_le_one (x : Fin 3 → ℤ) : latticeGlobalW x ≤ 1 := by
  by_cases hex : ∃ k : ℕ, 0 < latticeTransOmega k x
  · obtain ⟨k, hk⟩ := hex
    have huniq : ∀ m, m ≠ k → latticeTransOmega m x = 0 := fun m hm ↦ by
      by_contra hne; have hm_pos := latticeTransOmega_pos_iff.1
        (lt_of_le_of_ne (latticeTransOmega_nonneg m x) (Ne.symm hne))
      have hk_pos := latticeTransOmega_pos_iff.1 hk
      rcases lt_trichotomy m k with h | rfl | h
      · have hgap := latticeShiftT_gap h; have hN := latticeSeqN_mono h.le; omega
      · exact hm rfl
      · have hgap := latticeShiftT_gap h; have hN := latticeSeqN_mono h.le; omega
    rw [latticeGlobalW_def, tsum_eq_single k huniq]; exact latticeBlockOmega_le_one _ _
  · push Not at hex
    rw [latticeGlobalW_def, tsum_eq_sum (s := ∅) (fun k _ ↦ le_antisymm (hex k)
      (latticeTransOmega_nonneg k x)), Finset.sum_empty]; norm_num

/-- Global dual lattice weight `σ = 1 + ∑_{k=0}^∞ τ_k` on `Fin 3 → ℤ`. -/
noncomputable def latticeGlobalSigma (p : ℝ) (x : Fin 3 → ℤ) : ℝ :=
  1 + ∑' k : ℕ, latticeTransTau p k x

/-- Definitional unfolding of `latticeGlobalSigma`. -/
theorem latticeGlobalSigma_def (p : ℝ) (x : Fin 3 → ℤ) :
    latticeGlobalSigma p x = 1 + ∑' k : ℕ, latticeTransTau p k x := by rfl

private lemma latticeGlobalSigma_eq_sum {p : ℝ} (hp : 1 < p) (x : Fin 3 → ℤ) :
    latticeGlobalSigma p x = 1 + ∑ k ∈ Finset.Iic (x 0).toNat, latticeTransTau p k x := by
  rw [latticeGlobalSigma_def]; congr 1
  exact tsum_eq_sum fun k hk ↦ latticeTransTau_eq_zero_of_lt hp (by simpa using hk)

/-- Lower bound `1 ≤ latticeGlobalSigma p x` for `1 < p`. -/
theorem one_le_latticeGlobalSigma {p : ℝ} (hp : 1 < p) (x : Fin 3 → ℤ) :
    1 ≤ latticeGlobalSigma p x := by
  rw [latticeGlobalSigma_eq_sum hp]
  linarith [Finset.sum_nonneg (s := Finset.Iic (x 0).toNat) fun k _ ↦ latticeTransTau_nonneg hp k x]

private lemma latticeTransTau_le_latticeGlobalSigma {p : ℝ} (hp : 1 < p) (k : ℕ) (x : Fin 3 → ℤ) :
    latticeTransTau p k x ≤ latticeGlobalSigma p x := by
  by_cases hk : k ≤ (x 0).toNat
  · rw [latticeGlobalSigma_eq_sum hp]
    linarith [Finset.single_le_sum (fun m _ ↦ latticeTransTau_nonneg hp m x) (Finset.mem_Iic.2 hk)]
  · rw [latticeTransTau_eq_zero_of_lt hp (by omega)]; linarith [one_le_latticeGlobalSigma hp x]

/-- Global source lattice weight `v = σ^{1 - p}` on `Fin 3 → ℤ`. -/
noncomputable def latticeGlobalV (p : ℝ) (x : Fin 3 → ℤ) : ℝ :=
  (latticeGlobalSigma p x) ^ (1 - p)

/-- Definitional unfolding of `latticeGlobalV`. -/
theorem latticeGlobalV_def (p : ℝ) (x : Fin 3 → ℤ) :
    latticeGlobalV p x = (latticeGlobalSigma p x) ^ (1 - p) := by rfl

/-- Strict positivity `0 < latticeGlobalV p x` for `1 < p`. -/
theorem latticeGlobalV_pos {p : ℝ} (hp : 1 < p) (x : Fin 3 → ℤ) : 0 < latticeGlobalV p x := by
  rw [latticeGlobalV_def]
  exact Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one (one_le_latticeGlobalSigma hp x)) _

/-- Upper bound `latticeGlobalV p x ≤ 1` for `1 < p`. -/
theorem latticeGlobalV_le_one {p : ℝ} (hp : 1 < p) (x : Fin 3 → ℤ) : latticeGlobalV p x ≤ 1 := by
  rw [latticeGlobalV_def]
  exact (Real.rpow_le_rpow_of_nonpos zero_lt_one (one_le_latticeGlobalSigma hp x)
    (by linarith)).trans_eq (Real.one_rpow _)

private lemma sum_latticeTransOmega_eq {a : Fin 3 → ℤ} {r k : ℕ} :
    ∑ x ∈ latticeCubeNeg a r, latticeTransOmega k x =
      ∑ x ∈ latticeCubeNeg (a - latticeCenter k) r, latticeBlockOmega (latticeSeqN k) x :=
  Finset.sum_bij (fun x _ ↦ x - latticeCenter k)
    (fun x hx ↦ mem_latticeCubeNeg.2 fun j ↦ by
      have hj := mem_latticeCubeNeg.1 hx j; simp only [Pi.sub_apply] at hj ⊢; omega)
    (fun _ _ _ _ h ↦ sub_left_inj.1 h)
    (fun y hy ↦ ⟨y + latticeCenter k, mem_latticeCubeNeg.2 fun j ↦ by
      have hj := mem_latticeCubeNeg.1 hy j; simp only [Pi.sub_apply, Pi.add_apply] at hj ⊢; omega,
      by simp⟩) (fun _ _ ↦ rfl)

private lemma sum_latticeTransTau_eq {p : ℝ} {a : Fin 3 → ℤ} {r k : ℕ} :
    ∑ y ∈ latticeCubePos a r, latticeTransTau p k y =
      ∑ y ∈ latticeCubePos (a - latticeCenter k) r, latticeBlockTau p (latticeSeqN k) y :=
  Finset.sum_bij (fun y _ ↦ y - latticeCenter k)
    (fun y hy ↦ mem_latticeCubePos.2 fun j ↦ by
      have hj := mem_latticeCubePos.1 hy j; simp only [Pi.sub_apply] at hj ⊢; omega)
    (fun _ _ _ _ h ↦ sub_left_inj.1 h)
    (fun z hz ↦ ⟨z + latticeCenter k, mem_latticeCubePos.2 fun j ↦ by
      have hj := mem_latticeCubePos.1 hz j; simp only [Pi.sub_apply, Pi.add_apply] at hj ⊢; omega,
      by simp⟩) (fun _ _ ↦ rfl)

private lemma rpow_add_le_two_rpow_mul {a b q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hq : 0 ≤ q) :
    (a + b) ^ q ≤ 2 ^ q * (a ^ q + b ^ q) := by
  have hmax : a + b ≤ 2 * max a b := by linarith [le_max_left a b, le_max_right a b]
  have hpow : (max a b) ^ q ≤ a ^ q + b ^ q := by
    rcases le_total a b with hab | hab
    · rw [max_eq_right hab]; linarith [Real.rpow_nonneg ha q]
    · rw [max_eq_left hab]; linarith [Real.rpow_nonneg hb q]
  calc (a + b) ^ q ≤ (2 * max a b) ^ q := Real.rpow_le_rpow (add_nonneg ha hb) hmax hq
    _ = 2 ^ q * (max a b) ^ q := Real.mul_rpow (by norm_num) (le_max_iff.2 (Or.inl ha))
    _ ≤ 2 ^ q * (a ^ q + b ^ q) := by gcongr

private lemma latticeGlobal_real_Ap {p : ℝ} (hp : 1 < p) (a : Fin 3 → ℤ) {r : ℕ} (hr : 1 ≤ r) :
    (∑ x ∈ latticeCubeNeg a r, latticeGlobalW x) *
      (∑ y ∈ latticeCubePos a r, latticeGlobalSigma p y) ^ (p - 1) ≤
      (2 ^ p * 2 ^ (3 * p)) * (r : ℝ) ^ (3 * p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp; have hp1 : 0 < p - 1 := sub_pos.2 hp
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.2 (by omega)
  have hW_le : (∑ x ∈ latticeCubeNeg a r, latticeGlobalW x) ≤ (r : ℝ) ^ 3 :=
    (Finset.sum_le_sum fun x _ ↦ latticeGlobalW_le_one x).trans_eq (by
      rw [Finset.sum_const, card_latticeCubeNeg a hr, nsmul_eq_mul, mul_one, Nat.cast_pow])
  have hr3_pow : (r : ℝ) ^ 3 * ((r : ℝ) ^ 3) ^ (p - 1) = (r : ℝ) ^ (3 * p) := by
    rw [← Real.rpow_natCast (r : ℝ) 3, ← Real.rpow_mul hr_pos.le, ← Real.rpow_add hr_pos]
    congr 1; norm_num; ring
  have h1_K : (1 : ℝ) ≤ 2 ^ p * 2 ^ (3 * p) :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_rpow (by norm_num) hp0.le)
      (Real.one_le_rpow (by norm_num) (by positivity))
  by_cases hneg : ∃ i : ℕ, ∃ x ∈ latticeCubeNeg a r, 0 < latticeTransOmega i x
  · by_cases hpos : ∃ k : ℕ, ∃ y ∈ latticeCubePos a r, 0 < latticeTransTau p k y
    · obtain ⟨i₀, x₀, hx₀_mem, hx₀⟩ := hneg; obtain ⟨k₀, y₀, hy₀_mem, hy₀⟩ := hpos
      have hik := lattice_block_separation hp hx₀ hy₀ fun j ↦
        ((mem_latticeCubeNeg.1 hx₀_mem j).2.trans (mem_latticeCubePos.1 hy₀_mem j).1)
      subst hik
      have hW_eq : ∑ x ∈ latticeCubeNeg a r, latticeGlobalW x =
          ∑ x ∈ latticeCubeNeg a r, latticeTransOmega i₀ x :=
        Finset.sum_congr rfl fun x hx ↦ by
          rw [latticeGlobalW_def]; refine tsum_eq_single i₀ fun m hm ↦ ?_; by_contra hne
          exact hm (lattice_block_separation hp
            (lt_of_le_of_ne (latticeTransOmega_nonneg m x) (Ne.symm hne)) hy₀ fun j ↦
            ((mem_latticeCubeNeg.1 hx j).2.trans (mem_latticeCubePos.1 hy₀_mem j).1))
      have hS_eq : ∑ y ∈ latticeCubePos a r, latticeGlobalSigma p y =
          (r : ℝ) ^ 3 + ∑ y ∈ latticeCubePos a r, latticeTransTau p i₀ y := by
        have hsum : ∑ y ∈ latticeCubePos a r, latticeGlobalSigma p y =
            ∑ y ∈ latticeCubePos a r, (1 + latticeTransTau p i₀ y) :=
          Finset.sum_congr rfl fun y hy ↦ by
            rw [latticeGlobalSigma_def]; congr 1
            refine tsum_eq_single i₀ fun m hm ↦ ?_; by_contra hne
            exact hm (lattice_block_separation hp hx₀
              (lt_of_le_of_ne (latticeTransTau_nonneg hp m y) (Ne.symm hne)) fun j ↦
              ((mem_latticeCubeNeg.1 hx₀_mem j).2.trans (mem_latticeCubePos.1 hy j).1)).symm
        rw [hsum, Finset.sum_add_distrib, Finset.sum_const, card_latticeCubePos a hr,
          nsmul_eq_mul, mul_one, Nat.cast_pow]
      let Wb := ∑ x ∈ latticeCubeNeg a r, latticeTransOmega i₀ x
      let Tb := ∑ y ∈ latticeCubePos a r, latticeTransTau p i₀ y
      have hTb_nn : 0 ≤ Tb := Finset.sum_nonneg fun y _ ↦ latticeTransTau_nonneg hp i₀ y
      have hAp : Wb * Tb ^ (p - 1) ≤ 2 ^ (3 * p) * (r : ℝ) ^ (3 * p) := by
        dsimp [Wb, Tb]; rw [sum_latticeTransOmega_eq, sum_latticeTransTau_eq]
        exact latticeBlock_Ap_uniform hp (le_trans (by norm_num) (eight_le_latticeSeqN i₀)) hr _
      have hterm1 : Wb * ((r : ℝ) ^ 3) ^ (p - 1) ≤ 2 ^ (3 * p) * (r : ℝ) ^ (3 * p) := by
        calc Wb * ((r : ℝ) ^ 3) ^ (p - 1) ≤ (r : ℝ) ^ 3 * ((r : ℝ) ^ 3) ^ (p - 1) := by
              gcongr; dsimp [Wb]; rw [← hW_eq]; exact hW_le
          _ = 1 * (r : ℝ) ^ (3 * p) := by rw [hr3_pow, one_mul]
          _ ≤ 2 ^ (3 * p) * (r : ℝ) ^ (3 * p) := by
              gcongr; exact Real.one_le_rpow (by norm_num) (by positivity)
      have h2p : 2 * (2 : ℝ) ^ (p - 1) = (2 : ℝ) ^ p := by
        calc 2 * (2 : ℝ) ^ (p - 1) = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (p - 1) := by rw [Real.rpow_one]
          _ = (2 : ℝ) ^ (1 + (p - 1)) := (Real.rpow_add (by norm_num) _ _).symm
          _ = (2 : ℝ) ^ p := by ring_nf
      rw [hW_eq, hS_eq]
      calc Wb * ((r : ℝ) ^ 3 + Tb) ^ (p - 1)
          ≤ Wb * (2 ^ (p - 1) * (((r : ℝ) ^ 3) ^ (p - 1) + Tb ^ (p - 1))) := by
            gcongr
            · exact Finset.sum_nonneg fun x _ ↦ latticeTransOmega_nonneg i₀ x
            · exact rpow_add_le_two_rpow_mul (a := (r : ℝ) ^ 3) (by positivity) hTb_nn hp1.le
        _ = 2 ^ (p - 1) * (Wb * ((r : ℝ) ^ 3) ^ (p - 1) + Wb * Tb ^ (p - 1)) := by ring
        _ ≤ 2 ^ (p - 1) * (2 ^ (3 * p) * (r : ℝ) ^ (3 * p) + 2 ^ (3 * p) * (r : ℝ) ^ (3 * p)) := by
            gcongr
        _ = (2 * 2 ^ (p - 1)) * 2 ^ (3 * p) * (r : ℝ) ^ (3 * p) := by ring
        _ = (2 ^ p * 2 ^ (3 * p)) * (r : ℝ) ^ (3 * p) := by rw [h2p]
    · push Not at hpos
      have hS_eq : ∑ y ∈ latticeCubePos a r, latticeGlobalSigma p y = (r : ℝ) ^ 3 := by
        rw [Finset.sum_congr rfl fun y hy ↦ by
          rw [latticeGlobalSigma_def, tsum_eq_sum (s := ∅) (fun k _ ↦ le_antisymm (hpos k y hy)
            (latticeTransTau_nonneg hp k y)), Finset.sum_empty, add_zero],
          Finset.sum_const, card_latticeCubePos a hr, nsmul_eq_mul, mul_one, Nat.cast_pow]
      rw [hS_eq]
      calc (∑ x ∈ latticeCubeNeg a r, latticeGlobalW x) * ((r : ℝ) ^ 3) ^ (p - 1)
          ≤ (r : ℝ) ^ 3 * ((r : ℝ) ^ 3) ^ (p - 1) := by gcongr
        _ = 1 * (r : ℝ) ^ (3 * p) := by rw [hr3_pow, one_mul]
        _ ≤ (2 ^ p * 2 ^ (3 * p)) * (r : ℝ) ^ (3 * p) := by gcongr
  · push Not at hneg
    rw [Finset.sum_eq_zero fun x hx ↦ by
      rw [latticeGlobalW_def, tsum_eq_sum (s := ∅) (fun k _ ↦ le_antisymm (hneg k x hx)
        (latticeTransOmega_nonneg k x)), Finset.sum_empty], zero_mul]; positivity

/-- Finite two-weight discrete Muckenhoupt characteristic for the global lattice pair
`(latticeGlobalW, latticeGlobalV p)` when `1 < p`. -/
theorem latticeGlobal_muckenhouptConst_lt_top {p : ℝ} (hp : 1 < p) :
    discreteOneSidedMuckenhouptConst 3 p (ENNReal.ofReal ∘ latticeGlobalW)
      (ENNReal.ofReal ∘ latticeGlobalV p) < ∞ := by
  have hp1 : 0 < p - 1 := sub_pos.2 hp
  refine lt_of_le_of_lt ((discreteOneSidedMuckenhouptConst_le_iff 3 p _ _
    (ENNReal.ofReal (2 ^ p * 2 ^ (3 * p)))).2 ?_) ENNReal.ofReal_lt_top
  intro a r hr
  have hS_pos : 0 < ∑ n ∈ latticeCubePos a r, latticeGlobalSigma p n := by
    have ha : a ∈ latticeCubePos a r := mem_latticeCubePos.2 fun _ ↦ ⟨le_rfl, by omega⟩
    exact lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one (one_le_latticeGlobalSigma hp a))
      (Finset.single_le_sum (fun n _ ↦ (one_le_latticeGlobalSigma hp n).trans' zero_le_one) ha)
  have hW_enn : (∑ n ∈ latticeCubeNeg a r, (ENNReal.ofReal ∘ latticeGlobalW) n) =
      ENNReal.ofReal (∑ n ∈ latticeCubeNeg a r, latticeGlobalW n) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun n _ ↦ latticeGlobalW_nonneg n)]; rfl
  have hS_enn : (∑ n ∈ latticeCubePos a r,
      ((ENNReal.ofReal ∘ latticeGlobalV p) n) ^ (-(1 / (p - 1)))) =
      ENNReal.ofReal (∑ n ∈ latticeCubePos a r, latticeGlobalSigma p n) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun n _ ↦ (one_le_latticeGlobalSigma hp n).trans' zero_le_one]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hsig_pos := lt_of_lt_of_le zero_lt_one (one_le_latticeGlobalSigma hp n)
    have hexp_eq : (1 - p) * -(1 / (p - 1)) = 1 := by
      have hp1_ne : p - 1 ≠ 0 := hp1.ne'; field_simp; ring
    rw [Function.comp_apply, latticeGlobalV_def,
      ENNReal.ofReal_rpow_of_pos (x := latticeGlobalSigma p n ^ (1 - p))
        (p := -(1 / (p - 1))) (Real.rpow_pos_of_pos hsig_pos _),
      ← Real.rpow_mul hsig_pos.le, hexp_eq, Real.rpow_one]
  have hden_eq : (r : ℝ≥0∞) ^ (((3 : ℕ) : ℝ) * p) = ENNReal.ofReal ((r : ℝ) ^ (3 * p)) := by
    rw [← ENNReal.ofReal_natCast r,
      ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg r) (by positivity), Nat.cast_ofNat]
  rw [hW_enn, hS_enn, ENNReal.ofReal_rpow_of_pos (p := p - 1) hS_pos,
    ← ENNReal.ofReal_mul (Finset.sum_nonneg fun n _ ↦ latticeGlobalW_nonneg n), hden_eq]
  refine ENNReal.div_le_of_le_mul ?_; rw [← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (latticeGlobal_real_Ap hp a hr)

private lemma discreteOneSidedMaximal_translate (k : ℕ) (G : (Fin 3 → ℤ) → ℝ) (x : Fin 3 → ℤ) :
    discreteOneSidedMaximal 3 (fun y ↦ G (y - latticeCenter k)) x =
      discreteOneSidedMaximal 3 G (x - latticeCenter k) := by
  rw [discreteOneSidedMaximal_def, discreteOneSidedMaximal_def]
  refine iSup_congr fun s ↦ iSup_congr fun _ ↦ congrArg _ ?_
  refine Finset.sum_bij (fun m _ ↦ m - latticeCenter k)
    (fun m hm ↦ mem_latticeForwardBox.2 fun j ↦ by
      have hj := mem_latticeForwardBox.1 hm j; simp only [Pi.sub_apply] at hj ⊢; omega)
    (fun _ _ _ _ h ↦ sub_left_inj.1 h)
    (fun m hm ↦ ⟨m + latticeCenter k, mem_latticeForwardBox.2 fun j ↦ by
      have hj := mem_latticeForwardBox.1 hm j; simp only [Pi.sub_apply, Pi.add_apply] at hj ⊢
      omega, by simp⟩) (fun _ _ ↦ rfl)

private noncomputable abbrev globalWMeas : Measure (Fin 3 → ℤ) :=
  Measure.count.withDensity (ENNReal.ofReal ∘ latticeGlobalW)

private noncomputable abbrev globalVMeas (p : ℝ) : Measure (Fin 3 → ℤ) :=
  Measure.count.withDensity (ENNReal.ofReal ∘ latticeGlobalV p)

/-- Unboundedness of the weak-type `(p, p)` operator norm of `discreteOneSidedMaximal 3` for the
global lattice weights `(latticeGlobalW, latticeGlobalV p)` when `1 < p`. -/
theorem latticeGlobal_weakOpNorm_eq_top {p : ℝ} (hp : 1 < p) :
    discreteOneSidedMaximalWeakOpNorm 3 p (ENNReal.ofReal ∘ latticeGlobalW)
      (ENNReal.ofReal ∘ latticeGlobalV p) = ∞ := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp0).ne'
  have hqtop : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  have hp' : 0 < hardyConj p := hardyConj_pos hp
  obtain ⟨c, hc, hbad⟩ := exists_latticeBlock_bad_testFun hp
  rw [discreteOneSidedMaximalWeakOpNorm_eq_top_iff]
  intro C
  have hlog2_ge : (1 / 3 : ℝ) ≤ Real.log 2 := by
    have h8 := one_le_log_of_eight_le (by norm_num : 8 ≤ 8)
    rw [show ((8 : ℕ) : ℝ) = (2 : ℝ) ^ 3 by norm_num, Real.log_pow, Nat.cast_ofNat] at h8
    linarith
  let M := ((C : ℝ) + 1) / c; have hM_pos : 0 < M := by positivity
  obtain ⟨k, hk⟩ := exists_nat_gt (3 * M ^ hardyConj p)
  let N := latticeSeqN k; have hN8 : 8 ≤ N := eight_le_latticeSeqN k
  have hlog_ge : M ^ hardyConj p < Real.log N := by
    have hN_eq : (N : ℝ) = (2 : ℝ) ^ (k + 3) := by dsimp [N, latticeSeqN]; push_cast; rfl
    have hk3 : 3 * M ^ hardyConj p < ((k + 3 : ℕ) : ℝ) := by
      have : (k : ℝ) ≤ ((k + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : k ≤ k + 3)
      linarith
    rw [hN_eq, Real.log_pow]
    calc M ^ hardyConj p < ((k + 3 : ℕ) : ℝ) * (1 / 3 : ℝ) := by linarith
      _ ≤ ((k + 3 : ℕ) : ℝ) * Real.log 2 := by gcongr
  have hC_lt : (C : ℝ) < c * (Real.log N) ^ (1 / hardyConj p) := by
    have h1 : M < (Real.log N) ^ (1 / hardyConj p) := by
      have hpow := Real.rpow_lt_rpow (Real.rpow_nonneg hM_pos.le _) hlog_ge (one_div_pos.2 hp')
      rwa [← Real.rpow_mul hM_pos.le, mul_one_div_cancel hp'.ne', Real.rpow_one] at hpow
    calc (C : ℝ) < (C : ℝ) + 1 := by linarith
      _ = c * M := by dsimp [M]; field_simp
      _ < c * (Real.log N) ^ (1 / hardyConj p) := mul_lt_mul_of_pos_left h1 hc
  obtain ⟨G, hG_supp, _, hG_pos, hG_top, hG_ratio⟩ := hbad N hN8
  let Gk : (Fin 3 → ℤ) → ℝ := fun x ↦ G (x - latticeCenter k)
  let S := (latticeBlockTauSupp N).image (· + latticeCenter k)
  have hGk_supp : ∀ x ∉ S, Gk x = 0 := fun x hx ↦ by
    dsimp [Gk]; by_contra hne
    exact hx (Finset.mem_image.2 ⟨x - latticeCenter k,
      Finset.mem_coe.1 (hG_supp (Function.mem_support.2 hne)), by simp⟩)
  have hGk_le_G :
      eLpNorm Gk (ENNReal.ofReal p) (globalVMeas p) ≤
      eLpNorm G (ENNReal.ofReal p) (blockDualVMeas p N) := by
    rw [eLpNorm_count_withDensity_finset _ Gk S hGk_supp hq0 hqtop,
      eLpNorm_count_withDensity_finset _ G (latticeBlockTauSupp N)
        (fun y hy ↦ Function.notMem_support.1 fun hmem ↦ hy (hG_supp hmem)) hq0 hqtop,
      ENNReal.toReal_ofReal hp0.le]
    refine ENNReal.rpow_le_rpow ?_ (one_div_pos.2 hp0).le
    rw [Finset.sum_image (fun _ _ _ _ h ↦ add_right_cancel h)]
    refine Finset.sum_le_sum fun y hy ↦ ?_
    have htau_pos := (mem_latticeBlockTauSupp_iff_pos hp).1 hy
    have hv_le : (ENNReal.ofReal ∘ latticeGlobalV p) (y + latticeCenter k) ≤
        (ENNReal.ofReal ∘ latticeBlockDualV p N) y := by
      rw [Function.comp_apply, Function.comp_apply, latticeBlockDualV_eq_of_mem p N hy]
      refine ENNReal.ofReal_le_ofReal ?_
      have htau_k : latticeTransTau p k (y + latticeCenter k) = latticeBlockTau p N y := by
        rw [latticeTransTau_def, add_sub_cancel_right]
      rw [latticeGlobalV_def, ← htau_k]
      exact Real.rpow_le_rpow_of_nonpos (htau_k.symm ▸ htau_pos)
        (latticeTransTau_le_latticeGlobalSigma hp k _) (by linarith)
    have hnorm_eq : ‖Gk (y + latticeCenter k)‖ₑ ^ p = ‖G y‖ₑ ^ p := by simp [Gk]
    rw [hnorm_eq]; gcongr
  have hGk_top := hGk_le_G.trans_lt hG_top
  have hGk_pos : 0 < eLpNorm Gk (ENNReal.ofReal p) (globalVMeas p) := by
    obtain ⟨y₀, hy₀, hGy₀⟩ : ∃ y ∈ latticeBlockTauSupp N, G y ≠ 0 := by
      by_contra hnone; push Not at hnone
      have hzero : eLpNorm G (ENNReal.ofReal p) (blockDualVMeas p N) = 0 := by
        rw [eLpNorm_count_withDensity_finset _ G (latticeBlockTauSupp N)
          (fun y hy ↦ Function.notMem_support.1 fun hmem ↦ hy (hG_supp hmem)) hq0 hqtop,
          ENNReal.toReal_ofReal hp0.le]
        have : (∑ y ∈ latticeBlockTauSupp N,
            (ENNReal.ofReal ∘ latticeBlockDualV p N) y * ‖G y‖ₑ ^ p) = 0 :=
          Finset.sum_eq_zero fun y hy ↦ by simp [hnone y hy, hp0]
        rw [this, ENNReal.zero_rpow_of_pos (one_div_pos.2 hp0)]
      exact hG_pos.ne' hzero
    rw [eLpNorm_count_withDensity_finset _ Gk S hGk_supp hq0 hqtop, ENNReal.toReal_ofReal hp0.le]
    refine ENNReal.rpow_pos ?_ (ENNReal.sum_ne_top.2 fun x _ ↦
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.rpow_ne_top_of_nonneg hp0.le eNorm_ne_top))
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun x ↦
      (ENNReal.ofReal ∘ latticeGlobalV p) x * ‖Gk x‖ₑ ^ p) (fun _ _ ↦ zero_le)
        (Finset.mem_image.2 ⟨y₀, hy₀, rfl⟩))
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.2 (latticeGlobalV_pos hp _)).ne'
      (ENNReal.rpow_pos (by simpa [Gk] using hGy₀) eNorm_ne_top).ne'
  have hLor_le :
      eLorentzNorm (discreteOneSidedMaximal 3 G) (ENNReal.ofReal p) ∞ (blockOmegaMeas N) ≤
      eLorentzNorm (discreteOneSidedMaximal 3 Gk) (ENNReal.ofReal p) ∞ globalWMeas := by
    rw [eLorentzNorm_count_withDensity_eq _ _ hq0 hqtop,
      eLorentzNorm_count_withDensity_eq _ _ hq0 hqtop,
      ENNReal.toReal_inv, ENNReal.toReal_ofReal hp0.le]
    refine iSup₂_le fun t ht ↦ le_iSup₂_of_le t ht ?_
    let e := Equiv.addRight (latticeCenter k)
    have hpt : ∀ y : Fin 3 → ℤ,
        {y | ENNReal.ofReal t < ‖discreteOneSidedMaximal 3 G y‖ₑ}.indicator
          (ENNReal.ofReal ∘ latticeBlockOmega N) y ≤
        {x | ENNReal.ofReal t < ‖discreteOneSidedMaximal 3 Gk x‖ₑ}.indicator
          (ENNReal.ofReal ∘ latticeGlobalW) (e y) := by
      intro y
      have hmem : y ∈ {y | ENNReal.ofReal t < ‖discreteOneSidedMaximal 3 G y‖ₑ} ↔
          e y ∈ {x | ENNReal.ofReal t < ‖discreteOneSidedMaximal 3 Gk x‖ₑ} := by
        simp [e, Gk, discreteOneSidedMaximal_translate]
      by_cases hy : y ∈ {y | ENNReal.ofReal t < ‖discreteOneSidedMaximal 3 G y‖ₑ}
      · rw [Set.indicator_of_mem hy, Set.indicator_of_mem (hmem.1 hy), Function.comp_apply,
          Function.comp_apply]
        refine ENNReal.ofReal_le_ofReal ?_
        simpa [e, N, latticeTransOmega_def] using latticeTransOmega_le_latticeGlobalW k (e y)
      · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem (mt hmem.2 hy)]
    exact mul_le_mul_right
      (ENNReal.rpow_le_rpow ((tsum_le_tsum hpt).trans_eq (e.tsum_eq _)) (inv_nonneg.2 hp0.le)) _
  let R := c * (Real.log N) ^ (1 / hardyConj p)
  have hlog_pos : 0 < Real.log N := lt_of_lt_of_le zero_lt_one (one_le_log_of_eight_le hN8)
  have hR_pos : 0 < R := by dsimp [R]; positivity
  have hGk_val_pos : 0 < (eLpNorm Gk (ENNReal.ofReal p) (globalVMeas p)).toReal :=
    ENNReal.toReal_pos hGk_pos.ne' hGk_top.ne
  have hC_strict : (C : ℝ≥0∞) * eLpNorm Gk (ENNReal.ofReal p) (globalVMeas p) <
      ENNReal.ofReal R * eLpNorm Gk (ENNReal.ofReal p) (globalVMeas p) := by
    rw [← ENNReal.ofReal_toReal hGk_top.ne, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (NNReal.coe_nonneg C), ← ENNReal.ofReal_mul hR_pos.le,
      ENNReal.ofReal_lt_ofReal_iff (mul_pos hR_pos hGk_val_pos)]
    exact mul_lt_mul_of_pos_right hC_lt hGk_val_pos
  have hmul_G := (ENNReal.le_div_iff_mul_le (Or.inl hG_pos.ne') (Or.inl hG_top.ne)).1 hG_ratio
  refine ⟨Gk, memLp_iff.2 hGk_top, hGk_pos.ne', hC_strict.trans_le ?_⟩
  calc ENNReal.ofReal R * eLpNorm Gk (ENNReal.ofReal p) (globalVMeas p)
      ≤ ENNReal.ofReal R * eLpNorm G (ENNReal.ofReal p) (blockDualVMeas p N) := by gcongr
    _ ≤ eLorentzNorm (discreteOneSidedMaximal 3 G) (ENNReal.ofReal p) ∞ (blockOmegaMeas N) := hmul_G
    _ ≤ eLorentzNorm (discreteOneSidedMaximal 3 Gk) (ENNReal.ofReal p) ∞ globalWMeas := hLor_le

/-- Three-dimensional discrete lattice characterization and counterexample (,
`\eqref{eq:lattice-weak}`): for `1 < p`, every weak-type `(p, p)` bounded weight pair `(w, v)`
on `Fin 3 → ℤ` satisfies `[w, v]_{A_{p,\mathbb{Z}^3}^+} ≤ (2^3 C)^p < ∞`, whereas there exist
weights `w ≥ 0` and `v > 0` on `Fin 3 → ℤ` with `[w, v]_{A_{p,\mathbb{Z}^3}^+} < ∞` and
`‖M_{\mathbb{Z}^3}^+‖_{\ell^p(v) → \ell^{p,\infty}(w)} = ∞`. -/
theorem theorem_lattice {p : ℝ} (hp : 1 < p) :
    (∀ (w v : (Fin 3 → ℤ) → ℝ), (∀ n, 0 ≤ w n) → (∀ n, 0 < v n) →
      ∀ (C : ℝ≥0),
        discreteOneSidedMaximalWeakOpNorm 3 p (ENNReal.ofReal ∘ w) (ENNReal.ofReal ∘ v) ≤ C →
        discreteOneSidedMuckenhouptConst 3 p (ENNReal.ofReal ∘ w) (ENNReal.ofReal ∘ v) ≤
          (2 ^ 3 * C : ℝ≥0∞) ^ p ∧
        discreteOneSidedMuckenhouptConst 3 p (ENNReal.ofReal ∘ w) (ENNReal.ofReal ∘ v) < ∞) ∧
    (∃ w v : (Fin 3 → ℤ) → ℝ,
      (∀ n, 0 ≤ w n) ∧ (∀ n, 0 < v n) ∧
      discreteOneSidedMuckenhouptConst 3 p (ENNReal.ofReal ∘ w) (ENNReal.ofReal ∘ v) < ∞ ∧
      discreteOneSidedMaximalWeakOpNorm 3 p (ENNReal.ofReal ∘ w) (ENNReal.ofReal ∘ v) = ∞) := by
  refine ⟨fun w v _ hv C hC ↦ ?_, ?_⟩
  · have hv' : ∀ n, 0 < (ENNReal.ofReal ∘ v) n ∧ (ENNReal.ofReal ∘ v) n < ∞ := fun n ↦
      ⟨ENNReal.ofReal_pos.2 (hv n), ENNReal.ofReal_lt_top⟩
    exact ⟨discreteOneSidedMuckenhouptConst_le_of_weakOpNorm_le hp _ _ hv' hC,
      discreteOneSidedMuckenhouptConst_lt_top_of_weakOpNorm_le hp _ _ hv' hC⟩
  · exact ⟨latticeGlobalW, latticeGlobalV p, latticeGlobalW_nonneg, latticeGlobalV_pos hp,
      latticeGlobal_muckenhouptConst_lt_top hp, latticeGlobal_weakOpNorm_eq_top hp⟩

end InfiniteLatticeCounterexample

end Papers.arxiv_2609_08975
