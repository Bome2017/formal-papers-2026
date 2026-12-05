module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernhard Heim, Markus Neuhauser, with an
   appendix by Ken Ono, "Dominant Zeros of Nekrasov--Okounkov Polynomials", arXiv:2606.15394,
   https://arxiv.org/abs/2606.15394. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_15394.CombinatorialPositivity
public import Papers.arxiv_2606_15394.HessenbergDet
public import PaperLib.LinearAlgebra.Matrix.PerronFrobeniusLimit

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Order.MonotoneConvergence
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible

/-!
# Primitivity, Spectral Monotonicity, and Bounds for the Hessenberg Matrices

This module formalizes the Perron--Frobenius analysis of the Hessenberg matrices $M_n^h$
associated with generalized D'Arcais polynomials, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2606_15394.hessenbergM_nonneg`,
  `Papers.arxiv_2606_15394.hessenbergM_entry_pos_iff`: unconditional entrywise nonnegativity
  and exact support pattern of $M_n^h$ via Ken Ono's positivity theorem $c_m > 0$.
* `Papers.arxiv_2606_15394.perronFrobenius_primitive`,
  `Papers.arxiv_2606_15394.perronRoot_gt_of_le_mulVec_of_exists_lt`: the Perron--Frobenius
  theorem for primitive matrices and strict Perron--Frobenius comparison principle.
* `Papers.arxiv_2606_15394.hessenbergM_pow_entry_pos_iff`,
  `Papers.arxiv_2606_15394.hessenbergM_pow_pos`,
  `Papers.arxiv_2606_15394.hessenbergM_pow_sharp`,
  `Papers.arxiv_2606_15394.isPrimitive_hessenbergM`,
  `Papers.arxiv_2606_15394.hessenbergM_perronFrobenius`: sharp primitivity exponent $n - 2$
  and full Perron--Frobenius spectral characterization of $M_n^h$ for all $n \ge 2$.
* `Papers.arxiv_2606_15394.hessenbergBlockU`, `hessenbergBlockV`,
  `Papers.arxiv_2606_15394.spectralRadiusM_lt_succ`,
  `Papers.arxiv_2606_15394.spectralRadiusM_strictMono`: block decomposition of $M_{n+1}^h$ and
  strict monotonicity $0 < \rho_2^h < \rho_3^h < \cdots$.
* `Papers.arxiv_2606_15394.hasSum_coeffC_eleven_fiftieths`,
  `Papers.arxiv_2606_15394.spectralRadiusM_le_of_forall_le`,
  `Papers.arxiv_2606_15394.tendsto_spectralRadiusM_of_bddAbove`: convergence of
  $\sum_{m=0}^\infty c_m (11/50)^m = S(11/50)^{-1}$ and the uniform spectral bound
  $\lim_{n \to \infty} \rho_n^h \le 9.7225 \sup_{m \ge 1} h(m)$ for bounded weight sequences.

## Source correspondence

* Source: Bernhard Heim, Markus Neuhauser, with an appendix by Ken Ono,
  *Dominant Zeros of Nekrasov--Okounkov Polynomials*, `arXiv:2606.15394`
  (`HN_Frobenius_13062026.tex`, Theorem 2.3 `\label{th:Hessenberg}`, Theorem 2.4
  `\label{th:primitive}`, Theorem 2.5 `\label{th:Mono}`, Corollary 2.6, Section 5
  `\label{th:PF}` and `\label{comparison}`, Section 6 `\label{lem:primitive-Mnh}`,
  Section 8 `\label{a:mono}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_15394

open Polynomial Matrix Filter
open scoped ArithmeticFunction Topology

/-! ### Unconditional sign pattern of $M_n^h$ -/

/-- For any normalized positive sequence $h$, every entry of $M_n^h$ is nonnegative. -/
theorem hessenbergM_nonneg {h : ℕ → ℝ} (hh : IsNormalizedPosSeq h) (n : ℕ)
    (i j : Fin (n - 1)) : 0 ≤ hessenbergM h n i j := by
  exact hessenbergM_nonneg_of_coeffC_nonneg hh (fun m ↦ (coeffC_pos_of_ono m).le) n i j

/-- For any normalized positive sequence $h$, $(M_n^h)_{ij} > 0$ if and only if $j \le i + 1$
(in 0-based indexing). -/
theorem hessenbergM_entry_pos_iff {h : ℕ → ℝ} (hh : IsNormalizedPosSeq h) (n : ℕ)
    (i j : Fin (n - 1)) : 0 < hessenbergM h n i j ↔ j.1 ≤ i.1 + 1 := by
  exact hessenbergM_entry_pos_iff_of_coeffC_pos hh coeffC_pos_of_ono n i j

/-- For any normalized positive sequence $h$, $(M_n^h)_{ij} = 0$ if and only if $i + 1 < j$. -/
theorem hessenbergM_entry_eq_zero_iff {h : ℕ → ℝ} (hh : IsNormalizedPosSeq h) (n : ℕ)
    (i j : Fin (n - 1)) : hessenbergM h n i j = 0 ↔ i.1 + 1 < j.1 := by
  constructor
  · intro h0
    by_contra! hle
    exact h0.not_gt ((hessenbergM_entry_pos_iff hh n i j).mpr hle)
  · intro hlt
    exact hessenbergM_entry_eq_zero_of_gt h hlt

/-! ### Perron--Frobenius theory for primitive matrices and strict comparison -/

private lemma ofReal_eq_algebraMap (r : ℝ) : (r : ℂ) = algebraMap ℝ ℂ r := rfl

private lemma map_ofReal_eq_algebraMap {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    A.map Complex.ofReal = A.map (algebraMap ℝ ℂ) := rfl

/-- Every complex eigenvalue `β ≠ A.perronRoot` of a primitive real matrix `A` has modulus
strictly less than `A.perronRoot`. -/
theorem perronFrobenius_primitive_spectrum_lt {d : ℕ} [NeZero d] {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsPrimitive) {β : ℂ} (hβ : β ∈ spectrum ℂ (A.map Complex.ofReal))
    (hne : β ≠ (A.perronRoot : ℂ)) : ‖β‖ < A.perronRoot := by
  obtain ⟨r, _, rfl, v, _, hv, _, hAv, _, _⟩ :=
    hA.isIrreducible.exists_normalized_perron_eigenvectors
  exact hA.norm_lt_of_mem_spectrum hv hAv hβ hne

/-- Every complex root `β ≠ A.perronRoot` of the characteristic polynomial of a primitive real
matrix `A` has modulus strictly less than `A.perronRoot`. -/
theorem perronFrobenius_primitive_isRoot_charpoly_lt {d : ℕ} [NeZero d]
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsPrimitive) {β : ℂ}
    (hβ : (A.charpoly.map (algebraMap ℝ ℂ)).IsRoot β) (hne : β ≠ (A.perronRoot : ℂ)) :
    ‖β‖ < A.perronRoot := by
  have hspec : β ∈ spectrum ℂ (A.map Complex.ofReal) := by
    rw [map_ofReal_eq_algebraMap, Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_map]
    exact hβ
  exact perronFrobenius_primitive_spectrum_lt hA hspec hne

/-- A primitive real matrix admits uniquely determined strictly positive right and left Perron
eigenvectors `x` and `y` normalized by `∑ i, x i = 1` and `y ⬝ᵥ x = 1`. -/
theorem perronFrobenius_primitive_existsUnique_eigenvectors {d : ℕ} [NeZero d]
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsPrimitive) :
    ∃! p : (Fin d → ℝ) × (Fin d → ℝ),
      (∀ i, 0 < p.1 i) ∧ (∀ i, 0 < p.2 i) ∧
      (∑ i, p.1 i = 1) ∧ (p.2 ⬝ᵥ p.1 = 1) ∧
      A *ᵥ p.1 = A.perronRoot • p.1 ∧ p.2 ᵥ* A = A.perronRoot • p.2 := by
  obtain ⟨r, _, hr_eq, v, w, hv, hw, hAv, hAw, hwv⟩ :=
    hA.isIrreducible.exists_normalized_perron_eigenvectors
  let s : ℝ := ∑ i, v i
  have hs_pos : 0 < s := Finset.sum_pos (fun i _ ↦ hv i) Finset.univ_nonempty
  let x : Fin d → ℝ := s⁻¹ • v
  let y : Fin d → ℝ := s • w
  have hx_pos : ∀ i, 0 < x i := fun i ↦ mul_pos (inv_pos.mpr hs_pos) (hv i)
  have hy_pos : ∀ i, 0 < y i := fun i ↦ mul_pos hs_pos (hw i)
  have hx_sum : ∑ i, x i = 1 := by
    simp only [x, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    exact inv_mul_cancel₀ hs_pos.ne'
  have hyx : y ⬝ᵥ x = 1 := by
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, hwv, mul_one,
      mul_inv_cancel₀ hs_pos.ne']
  have hAx : A *ᵥ x = A.perronRoot • x := by
    rw [← hr_eq, mulVec_smul, hAv, smul_comm]
  have hyA : y ᵥ* A = A.perronRoot • y := by
    rw [← hr_eq, ← mulVec_transpose, mulVec_smul, hAw, smul_comm]
  refine ⟨(x, y), ⟨hx_pos, hy_pos, hx_sum, hyx, hAx, hyA⟩, ?_⟩
  rintro ⟨x', y'⟩ ⟨hx'_pos, hy'_pos, hx'_sum, hy'x', hAx', hy'A⟩
  dsimp only at hx'_pos hy'_pos hx'_sum hy'x' hAx' hy'A
  have hx'_ne : x' ≠ 0 := fun h ↦ (hx'_pos 0).ne' (congrFun h 0)
  have hy'_ne : y' ≠ 0 := fun h ↦ (hy'_pos 0).ne' (congrFun h 0)
  obtain ⟨c, _, hcx⟩ := hA.isIrreducible.exists_pos_eq_smul_of_mulVec_eq_smul
    hx_pos hAx (fun i ↦ (hx'_pos i).le) hx'_ne hAx'
  have hc_one : c = 1 := by
    have hsum := congrArg (Finset.univ.sum ·) hcx
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hx_sum, hx'_sum, mul_one] at hsum
    exact hsum.symm
  have hx_eq : x' = x := by rw [hcx, hc_one, one_smul]
  have hAty : Aᵀ *ᵥ y = A.perronRoot • y := by rwa [mulVec_transpose]
  have hAty' : Aᵀ *ᵥ y' = A.perronRoot • y' := by rwa [mulVec_transpose]
  obtain ⟨k, _, hky⟩ := hA.isIrreducible.transpose.exists_pos_eq_smul_of_mulVec_eq_smul
    hy_pos hAty (fun i ↦ (hy'_pos i).le) hy'_ne hAty'
  have hk_one : k = 1 := by
    have hdot := hy'x'
    rw [hky, hx_eq, smul_dotProduct, smul_eq_mul, hyx, mul_one] at hdot
    exact hdot
  have hy_eq : y' = y := by rw [hky, hk_one, one_smul]
  exact Prod.ext hx_eq hy_eq

/-- Perron--Frobenius theorem for primitive real matrices: positivity and algebraic simplicity of
the Perron root, strict dominance over all other complex eigenvalues, unique normalized positive
right and left Perron eigenvectors `x` and `y`, and convergence of `(ρ⁻¹ • A) ^ m` to `x yᵀ`. -/
theorem perronFrobenius_primitive {d : ℕ} [NeZero d] {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsPrimitive) :
    0 < A.perronRoot ∧
    A.charpoly.rootMultiplicity A.perronRoot = 1 ∧
    (A.charpoly.map (algebraMap ℝ ℂ)).rootMultiplicity (A.perronRoot : ℂ) = 1 ∧
    (∀ β : ℂ, β ∈ spectrum ℂ (A.map Complex.ofReal) →
      β ≠ (A.perronRoot : ℂ) → ‖β‖ < A.perronRoot) ∧
    (∀ β : ℂ, (A.charpoly.map (algebraMap ℝ ℂ)).IsRoot β →
      β ≠ (A.perronRoot : ℂ) → ‖β‖ < A.perronRoot) ∧
    ∃ p : (Fin d → ℝ) × (Fin d → ℝ),
      ((∀ i, 0 < p.1 i) ∧ (∀ i, 0 < p.2 i) ∧
        (∑ i, p.1 i = 1) ∧ (p.2 ⬝ᵥ p.1 = 1) ∧
        A *ᵥ p.1 = A.perronRoot • p.1 ∧ p.2 ᵥ* A = A.perronRoot • p.2) ∧
      (∀ q : (Fin d → ℝ) × (Fin d → ℝ),
        ((∀ i, 0 < q.1 i) ∧ (∀ i, 0 < q.2 i) ∧
          (∑ i, q.1 i = 1) ∧ (q.2 ⬝ᵥ q.1 = 1) ∧
          A *ᵥ q.1 = A.perronRoot • q.1 ∧ q.2 ᵥ* A = A.perronRoot • q.2) → q = p) ∧
      Tendsto (fun m : ℕ ↦ ((A.perronRoot)⁻¹ • A) ^ m) atTop
        (𝓝 (Matrix.vecMulVec p.1 p.2)) := by
  obtain ⟨r, hr_pos, hr_eq, v, _, hv, _, hAv, _, _⟩ :=
    hA.isIrreducible.exists_normalized_perron_eigenvectors
  have hρ_pos : 0 < A.perronRoot := hr_eq ▸ hr_pos
  have hmult : A.charpoly.rootMultiplicity A.perronRoot = 1 := by
    rw [← hr_eq]
    exact hA.isIrreducible.rootMultiplicity_charpoly_eq_one hv hAv
  have hmultC : (A.charpoly.map (algebraMap ℝ ℂ)).rootMultiplicity (A.perronRoot : ℂ) = 1 := by
    rw [ofReal_eq_algebraMap, ← Polynomial.eq_rootMultiplicity_map Complex.ofReal_injective]
    exact hmult
  obtain ⟨p, hp, hp_uniq⟩ := perronFrobenius_primitive_existsUnique_eigenvectors hA
  have hlim : Tendsto (fun m : ℕ ↦ ((A.perronRoot)⁻¹ • A) ^ m) atTop
      (𝓝 (Matrix.vecMulVec p.1 p.2)) := by
    refine hA.tendsto_pow_smul_vecMulVec hρ_pos hp.1 hp.2.2.2.2.1 ?_ hp.2.2.2.1
    rw [mulVec_transpose]
    exact hp.2.2.2.2.2
  exact ⟨hρ_pos, hmult, hmultC,
    fun β hβ hne ↦ perronFrobenius_primitive_spectrum_lt hA hβ hne,
    fun β hβ hne ↦ perronFrobenius_primitive_isRoot_charpoly_lt hA hβ hne,
    p, hp, hp_uniq, hlim⟩

/-- Strict Perron--Frobenius comparison principle: if `A` is primitive, `y` is entrywise positive,
and `β • y ≤ A *ᵥ y` with strict inequality in at least one component, then `β < A.perronRoot`. -/
theorem perronRoot_gt_of_le_mulVec_of_exists_lt {d : ℕ} [NeZero d]
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsPrimitive) {y : Fin d → ℝ}
    (hy : ∀ i, 0 < y i) {β : ℝ} (hle : ∀ i, β * y i ≤ (A *ᵥ y) i)
    (hlt : ∃ i, β * y i < (A *ᵥ y) i) : β < A.perronRoot := by
  obtain ⟨r, _, hr_eq, _, x, _, hx, _, hxA, _⟩ :=
    hA.isIrreducible.exists_normalized_perron_eigenvectors
  have hxy_pos : 0 < x ⬝ᵥ y :=
    Finset.sum_pos (fun i _ ↦ mul_pos (hx i) (hy i)) Finset.univ_nonempty
  obtain ⟨i₀, hi₀⟩ := hlt
  have hsum_lt : β * (x ⬝ᵥ y) < A.perronRoot * (x ⬝ᵥ y) := by
    calc
      β * (x ⬝ᵥ y) = ∑ i : Fin d, x i * (β * y i) := by
        simp only [dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ < ∑ i : Fin d, x i * (A *ᵥ y) i := Finset.sum_lt_sum
          (fun i _ ↦ mul_le_mul_of_nonneg_left (hle i) (hx i).le)
          ⟨i₀, Finset.mem_univ i₀, mul_lt_mul_of_pos_left hi₀ (hx i₀)⟩
      _ = x ⬝ᵥ (A *ᵥ y) := rfl
      _ = (x ᵥ* A) ⬝ᵥ y := dotProduct_mulVec x A y
      _ = (Aᵀ *ᵥ x) ⬝ᵥ y := by rw [← mulVec_transpose]
      _ = A.perronRoot * (x ⬝ᵥ y) := by
        rw [← hr_eq, hxA, smul_dotProduct, smul_eq_mul]
  exact lt_of_mul_lt_mul_right hsum_lt hxy_pos.le

/-! ### Primitivity of $M_n^h$ and its Perron--Frobenius spectrum -/

private lemma hessenbergM_pow_nonneg {h : ℕ → ℝ} (hh : IsNormalizedPosSeq h) (n ν : ℕ)
    (i j : Fin (n - 1)) : 0 ≤ (hessenbergM h n ^ ν) i j :=
  Matrix.pow_apply_nonneg (hessenbergM_nonneg hh n) ν i j

private lemma hessenbergM_pow_pattern {h : ℕ → ℝ} (hh : IsNormalizedPosSeq h) {n : ℕ}
    (hn : 2 ≤ n) : ∀ {ν : ℕ}, 1 ≤ ν → ∀ i j : Fin (n - 1),
      (j.1 ≤ i.1 + ν → 0 < (hessenbergM h n ^ ν) i j) ∧
      (i.1 + ν < j.1 → (hessenbergM h n ^ ν) i j = 0)
  | 0, hν, _, _ => absurd hν (by omega)
  | 1, _, i, j => by
    rw [pow_one]
    exact ⟨fun hle ↦ (hessenbergM_entry_pos_iff hh n i j).mpr hle,
      fun hlt ↦ hessenbergM_entry_eq_zero_of_gt h hlt⟩
  | ν + 2, _, i, j => by
    have ih := hessenbergM_pow_pattern hh hn (ν := ν + 1) (Nat.succ_pos ν)
    constructor
    · intro hle
      rw [pow_succ, Matrix.mul_apply]
      let l₀ : Fin (n - 1) := ⟨j.1 - 1, by omega⟩
      refine Finset.sum_pos' (fun l _ ↦ mul_nonneg
        (hessenbergM_pow_nonneg hh n (ν + 1) i l) (hessenbergM_nonneg hh n l j)) ?_
      refine ⟨l₀, Finset.mem_univ l₀, mul_pos ?_ ?_⟩
      · exact (ih i l₀).1 (by dsimp [l₀]; omega)
      · exact (hessenbergM_entry_pos_iff hh n l₀ j).mpr (by dsimp [l₀]; omega)
    · intro hlt
      rw [pow_succ, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      by_cases hil : i.1 + (ν + 1) < l.1
      · rw [(ih i l).2 hil, zero_mul]
      · rw [hessenbergM_entry_eq_zero_of_gt h (by omega), mul_zero]

/-- For $n \ge 2$ and $\nu \ge 1$, the $(i, j)$-entry of $(M_n^h)^\nu$ is zero whenever
$i + \nu < j$. -/
theorem hessenbergM_pow_entry_eq_zero_of_lt {h : ℕ → ℝ} (hh : IsNormalizedPosSeq h) {n : ℕ}
    (hn : 2 ≤ n) {ν : ℕ} (hν : 1 ≤ ν) {i j : Fin (n - 1)} (hij : i.1 + ν < j.1) :
    (hessenbergM h n ^ ν) i j = 0 :=
  (hessenbergM_pow_pattern hh hn hν i j).2 hij

/-- For $n \ge 2$ and $\nu \ge 1$, $((M_n^h)^\nu)_{ij} > 0$ if and only if $j \le i + \nu$
(in 0-based indexing). -/
theorem hessenbergM_pow_entry_pos_iff {h : ℕ → ℝ} (hh : IsNormalizedPosSeq h) {n : ℕ}
    (hn : 2 ≤ n) {ν : ℕ} (hν : 1 ≤ ν) (i j : Fin (n - 1)) :
    0 < (hessenbergM h n ^ ν) i j ↔ j.1 ≤ i.1 + ν := by
  constructor
  · intro hpos
    by_contra! hlt
    exact absurd (hessenbergM_pow_entry_eq_zero_of_lt hh hn hν hlt) hpos.ne'
  · intro hle
    exact (hessenbergM_pow_pattern hh hn hν i j).1 hle

/-- For $n = 2$, the $1 \times 1$ matrix $M_2^h$ already has strictly positive entries. -/
theorem hessenbergM_two_pos {h : ℕ → ℝ} (hh : IsNormalizedPosSeq h) (i j : Fin (2 - 1)) :
    0 < hessenbergM h 2 i j := by
  exact (hessenbergM_entry_pos_iff hh 2 i j).mpr (by omega)

/-- For $n \ge 3$, every entry of $(M_n^h)^{n - 2}$ is strictly positive. -/
theorem hessenbergM_pow_pos {h : ℕ → ℝ} (hh : IsNormalizedPosSeq h) {n : ℕ} (hn : 3 ≤ n)
    (i j : Fin (n - 1)) : 0 < (hessenbergM h n ^ (n - 2)) i j := by
  refine (hessenbergM_pow_entry_pos_iff hh (by omega) (by omega) i j).mpr ?_
  have hj := j.isLt
  omega

/-- Sharpness of the exponent $n - 2$: for $n \ge 3$ and $1 \le \nu < n - 2$, the top-right
entry $((M_n^h)^\nu)_{0, n-2}$ vanishes. -/
theorem hessenbergM_pow_sharp {h : ℕ → ℝ} (hh : IsNormalizedPosSeq h) {n : ℕ} (hn : 3 ≤ n)
    {ν : ℕ} (hν₁ : 1 ≤ ν) (hν₂ : ν < n - 2) :
    (hessenbergM h n ^ ν) ⟨0, by omega⟩ ⟨n - 2, by omega⟩ = 0 := by
  exact hessenbergM_pow_entry_eq_zero_of_lt hh (by omega) hν₁ (by dsimp; omega)

/-- For every normalized positive sequence $h$ and every $n \ge 2$, the matrix $M_n^h$ is
primitive. -/
theorem isPrimitive_hessenbergM {h : ℕ → ℝ} (hh : IsNormalizedPosSeq h) {n : ℕ} (hn : 2 ≤ n) :
    (hessenbergM h n).IsPrimitive := by
  refine ⟨hessenbergM_nonneg hh n, ?_⟩
  by_cases hn2 : n = 2
  · subst hn2
    exact ⟨1, one_pos, fun i j ↦ by simpa using hessenbergM_two_pos hh i j⟩
  · refine ⟨n - 2, by omega, fun i j ↦ hessenbergM_pow_pos hh (by omega) i j⟩

/-- For every normalized positive sequence $h$ and every $n \ge 2$, the spectral radius
$\rho_n^h = \rho(M_n^h)$ is strictly positive. -/
theorem spectralRadiusM_pos {h : ℕ → ℝ} (hh : IsNormalizedPosSeq h) {n : ℕ} (hn : 2 ≤ n) :
    0 < spectralRadiusM h n := by
  have : NeZero (n - 1) := ⟨by omega⟩
  rw [spectralRadiusM_def]
  exact (perronFrobenius_primitive (isPrimitive_hessenbergM hh hn)).1

/-- Full Perron--Frobenius theorem specialized to $M_n^h$ for $n \ge 2$. -/
theorem hessenbergM_perronFrobenius {h : ℕ → ℝ} (hh : IsNormalizedPosSeq h) {n : ℕ}
    (hn : 2 ≤ n) :
    (hessenbergM h n).IsPrimitive ∧
    0 < spectralRadiusM h n ∧
    (hessenbergM h n).charpoly.rootMultiplicity (spectralRadiusM h n) = 1 ∧
    ((hessenbergM h n).charpoly.map (algebraMap ℝ ℂ)).rootMultiplicity
      (spectralRadiusM h n : ℂ) = 1 ∧
    (∀ β : ℂ, β ∈ spectrum ℂ ((hessenbergM h n).map Complex.ofReal) →
      β ≠ (spectralRadiusM h n : ℂ) → ‖β‖ < spectralRadiusM h n) ∧
    (∀ β : ℂ, ((hessenbergM h n).charpoly.map (algebraMap ℝ ℂ)).IsRoot β →
      β ≠ (spectralRadiusM h n : ℂ) → ‖β‖ < spectralRadiusM h n) ∧
    ∃ p : (Fin (n - 1) → ℝ) × (Fin (n - 1) → ℝ),
      ((∀ i, 0 < p.1 i) ∧ (∀ i, 0 < p.2 i) ∧
        (∑ i, p.1 i = 1) ∧ (p.2 ⬝ᵥ p.1 = 1) ∧
        hessenbergM h n *ᵥ p.1 = spectralRadiusM h n • p.1 ∧
        p.2 ᵥ* hessenbergM h n = spectralRadiusM h n • p.2) ∧
      (∀ q : (Fin (n - 1) → ℝ) × (Fin (n - 1) → ℝ),
        ((∀ i, 0 < q.1 i) ∧ (∀ i, 0 < q.2 i) ∧
          (∑ i, q.1 i = 1) ∧ (q.2 ⬝ᵥ q.1 = 1) ∧
          hessenbergM h n *ᵥ q.1 = spectralRadiusM h n • q.1 ∧
          q.2 ᵥ* hessenbergM h n = spectralRadiusM h n • q.2) → q = p) ∧
      Tendsto (fun m : ℕ ↦ ((spectralRadiusM h n)⁻¹ • hessenbergM h n) ^ m) atTop
        (𝓝 (Matrix.vecMulVec p.1 p.2)) := by
  have : NeZero (n - 1) := ⟨by omega⟩
  have hprim := isPrimitive_hessenbergM hh hn
  simp only [spectralRadiusM_def]
  exact ⟨hprim, perronFrobenius_primitive hprim⟩

/-! ### Block decomposition and strict monotonicity of $\rho_n^h$ -/

/-- The right border column vector $u_n = h(n) e_{n-1} \in \mathbb{R}^{n-1}$ appearing in the
block decomposition of $M_{n+1}^h$. -/
def hessenbergBlockU (h : ℕ → ℝ) (n : ℕ) : Fin (n - 1) → ℝ :=
  fun i ↦ if i.1 + 1 = n - 1 then h n else 0

theorem hessenbergBlockU_def (h : ℕ → ℝ) (n : ℕ) :
    hessenbergBlockU h n = fun i : Fin (n - 1) ↦ if i.1 + 1 = n - 1 then h n else 0 := by
  rfl

@[simp]
theorem hessenbergBlockU_apply (h : ℕ → ℝ) (n : ℕ) (i : Fin (n - 1)) :
    hessenbergBlockU h n i = if i.1 + 1 = n - 1 then h n else 0 := by
  rfl

/-- The bottom border row vector $v_n^T = (c_n h(1), c_{n-1} h(2), \ldots, c_2 h(n-1))$
appearing in the block decomposition of $M_{n+1}^h$. -/
def hessenbergBlockV (h : ℕ → ℝ) (n : ℕ) : Fin (n - 1) → ℝ :=
  fun j ↦ (coeffC (n - j.1) : ℝ) * h (j.1 + 1)

theorem hessenbergBlockV_def (h : ℕ → ℝ) (n : ℕ) :
    hessenbergBlockV h n = fun j : Fin (n - 1) ↦ (coeffC (n - j.1) : ℝ) * h (j.1 + 1) := by
  rfl

@[simp]
theorem hessenbergBlockV_apply (h : ℕ → ℝ) (n : ℕ) (j : Fin (n - 1)) :
    hessenbergBlockV h n j = (coeffC (n - j.1) : ℝ) * h (j.1 + 1) := by
  rfl

theorem hessenbergM_succ_topLeft (h : ℕ → ℝ) {n : ℕ} (hn : 2 ≤ n) (i j : Fin (n - 1)) :
    hessenbergM h (n + 1) ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ = hessenbergM h n i j := by
  simp

theorem hessenbergM_succ_topRight (h : ℕ → ℝ) {n : ℕ} (hn : 2 ≤ n) (i : Fin (n - 1)) :
    hessenbergM h (n + 1) ⟨i.1, by omega⟩ ⟨n - 1, by omega⟩ = hessenbergBlockU h n i := by
  rw [hessenbergM_apply, hessenbergBlockU_apply]
  have hi := i.isLt
  by_cases hieq : i.1 + 1 = n - 1
  · have hle : n - 1 ≤ i.1 + 1 := by omega
    have hsub : i.1 + 1 - (n - 1) = 0 := by omega
    have hadd : n - 1 + 1 = n := by omega
    rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd hle hnot),
      ite_eq_left_iff.mpr (fun hnot ↦ absurd hieq hnot), hsub, hadd, coeffC_zero, Int.cast_one,
      one_mul]
  · have hnle : ¬ n - 1 ≤ i.1 + 1 := by omega
    simp [hieq, hnle]

theorem hessenbergM_succ_botLeft (h : ℕ → ℝ) {n : ℕ} (hn : 2 ≤ n) (j : Fin (n - 1)) :
    hessenbergM h (n + 1) ⟨n - 1, by omega⟩ ⟨j.1, by omega⟩ = hessenbergBlockV h n j := by
  rw [hessenbergM_apply, hessenbergBlockV_apply]
  have hj := j.isLt
  have hle : j.1 ≤ n - 1 + 1 := by omega
  have hsub : n - 1 + 1 - j.1 = n - j.1 := by omega
  rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd hle hnot), hsub]

theorem hessenbergM_succ_botRight (h : ℕ → ℝ) {n : ℕ} (hn : 2 ≤ n) :
    hessenbergM h (n + 1) ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩ = (coeffC 1 : ℝ) * h n := by
  rw [hessenbergM_apply]
  have hle : n - 1 ≤ n - 1 + 1 := by omega
  have hsub : n - 1 + 1 - (n - 1) = 1 := by omega
  have hadd : n - 1 + 1 = n := by omega
  rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd hle hnot), hsub, hadd]

theorem hessenbergBlockU_nonneg {h : ℕ → ℝ} (hh : IsNormalizedPosSeq h) (n : ℕ)
    (i : Fin (n - 1)) : 0 ≤ hessenbergBlockU h n i := by
  rw [hessenbergBlockU_apply]
  split_ifs with h1
  · exact hh.nonneg (by have := i.isLt; omega)
  · exact le_rfl

theorem hessenbergBlockU_ne_zero {h : ℕ → ℝ} (hh : IsNormalizedPosSeq h) {n : ℕ}
    (hn : 2 ≤ n) : hessenbergBlockU h n ≠ 0 := by
  intro h0
  let i₀ : Fin (n - 1) := ⟨n - 2, by omega⟩
  have hval := congrFun h0 i₀
  rw [hessenbergBlockU_apply, ite_eq_left_iff.mpr (by dsimp [i₀]; omega), Pi.zero_apply] at hval
  exact hh.ne_zero (by omega) hval

theorem hessenbergBlockV_pos {h : ℕ → ℝ} (hh : IsNormalizedPosSeq h) (n : ℕ)
    (j : Fin (n - 1)) : 0 < hessenbergBlockV h n j := by
  rw [hessenbergBlockV_apply]
  exact mul_pos (Int.cast_pos.mpr (coeffC_pos_of_ono _)) (hh.pos (Nat.le_add_left 1 j.1))

theorem hessenbergM_succ_botRight_pos {h : ℕ → ℝ} (hh : IsNormalizedPosSeq h) {n : ℕ}
    (hn : 2 ≤ n) : 0 < hessenbergM h (n + 1) ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩ := by
  rw [hessenbergM_succ_botRight h hn]
  exact mul_pos (Int.cast_pos.mpr (coeffC_pos_of_ono 1)) (hh.pos (by omega))

/-- For every normalized positive sequence $h$ and every $n \ge 2$, $\rho_n^h < \rho_{n+1}^h$. -/
theorem spectralRadiusM_lt_succ {h : ℕ → ℝ} (hh : IsNormalizedPosSeq h) {n : ℕ}
    (hn : 2 ≤ n) : spectralRadiusM h n < spectralRadiusM h (n + 1) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hpf := hessenbergM_perronFrobenius hh hn
  obtain ⟨p, hp, _, _⟩ := hpf.2.2.2.2.2.2
  let x : Fin (d + 1) → ℝ := p.1
  have hx_pos : ∀ i, 0 < x i := hp.1
  have hx_eig : hessenbergM h (d + 2) *ᵥ x = spectralRadiusM h (d + 2) • x := hp.2.2.2.2.1
  let vDotX : ℝ := ∑ j : Fin (d + 1), hessenbergBlockV h (d + 2) j * x j
  have hvDotX_pos : 0 < vDotX := Finset.sum_pos
    (fun j _ ↦ mul_pos (hessenbergBlockV_pos hh (d + 2) j) (hx_pos j)) Finset.univ_nonempty
  let ρ : ℝ := spectralRadiusM h (d + 2)
  let diag : ℝ := (coeffC 1 : ℝ) * h (d + 2)
  let ξ : ℝ := if ρ ≤ diag then 1 else vDotX / (2 * (ρ - diag))
  have hξ_pos : 0 < ξ := by
    dsimp [ξ]
    split_ifs with hle
    · exact one_pos
    · exact div_pos hvDotX_pos (mul_pos two_pos (sub_pos.mpr (lt_of_not_ge hle)))
  let y : Fin (d + 2) → ℝ := Fin.snoc x ξ
  have hy_pos : ∀ k : Fin (d + 2), 0 < y k := by
    refine Fin.lastCases ?_ (fun i ↦ ?_)
    · simpa [y] using hξ_pos
    · simpa [y] using hx_pos i
  have heq_mulVec : ∀ i : Fin (d + 1),
      (hessenbergM h (d + 3) *ᵥ y) i.castSucc =
        ρ * x i + hessenbergBlockU h (d + 2) i * ξ := by
    intro i
    change ∑ k : Fin (d + 2), hessenbergM h (d + 3) i.castSucc k * y k = _
    rw [Fin.sum_univ_castSucc]
    have hsum1 : ∑ j : Fin (d + 1),
        hessenbergM h (d + 3) i.castSucc j.castSucc * y j.castSucc =
        (hessenbergM h (d + 2) *ᵥ x) i := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hentry : hessenbergM h (d + 3) i.castSucc j.castSucc = hessenbergM h (d + 2) i j := by
        simp
      rw [hentry]
      dsimp only [y]
      rw [Fin.snoc_castSucc]
    have hlast : hessenbergM h (d + 3) i.castSucc (Fin.last (d + 1)) *
        y (Fin.last (d + 1)) = hessenbergBlockU h (d + 2) i * ξ := by
      have hentry : hessenbergM h (d + 3) i.castSucc (Fin.last (d + 1)) =
          hessenbergBlockU h (d + 2) i := by
        simpa using hessenbergM_succ_topRight h (by omega : 2 ≤ d + 2) i
      rw [hentry]
      dsimp only [y]
      rw [Fin.snoc_last]
    rw [hsum1, hlast, hx_eig, Pi.smul_apply, smul_eq_mul]
  have hbot : (hessenbergM h (d + 3) *ᵥ y) (Fin.last (d + 1)) = vDotX + diag * ξ := by
    change ∑ k : Fin (d + 2), hessenbergM h (d + 3) (Fin.last (d + 1)) k * y k = _
    rw [Fin.sum_univ_castSucc]
    have hsum1 : ∑ j : Fin (d + 1),
        hessenbergM h (d + 3) (Fin.last (d + 1)) j.castSucc * y j.castSucc = vDotX := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hentry : hessenbergM h (d + 3) (Fin.last (d + 1)) j.castSucc =
          hessenbergBlockV h (d + 2) j := by
        simpa using hessenbergM_succ_botLeft h (by omega : 2 ≤ d + 2) j
      rw [hentry]
      dsimp only [y]
      rw [Fin.snoc_castSucc]
    have hlast : hessenbergM h (d + 3) (Fin.last (d + 1)) (Fin.last (d + 1)) *
        y (Fin.last (d + 1)) = diag * ξ := by
      have hentry : hessenbergM h (d + 3) (Fin.last (d + 1)) (Fin.last (d + 1)) = diag := by
        simp [diag]
      rw [hentry]
      dsimp only [y]
      rw [Fin.snoc_last]
    rw [hsum1, hlast]
  have hle_all : ∀ k : Fin (d + 2), ρ * y k ≤ (hessenbergM h (d + 3) *ᵥ y) k := by
    refine Fin.lastCases ?_ (fun i ↦ ?_)
    · dsimp only [y]
      rw [Fin.snoc_last, hbot]
      dsimp [ξ]
      split_ifs with hle
      · have hmul : ρ * 1 ≤ diag * 1 := by nlinarith
        linarith
      · have hpos_diff : 0 < ρ - diag := sub_pos.mpr (lt_of_not_ge hle)
        have hmul : (ρ - diag) * (vDotX / (2 * (ρ - diag))) = vDotX / 2 := by
          field_simp
        linarith
    · dsimp only [y]
      rw [Fin.snoc_castSucc, heq_mulVec i]
      exact le_add_of_nonneg_right
        (mul_nonneg (hessenbergBlockU_nonneg hh (d + 2) i) hξ_pos.le)
  have hlt_last : ρ * y (Fin.last d).castSucc <
      (hessenbergM h (d + 3) *ᵥ y) (Fin.last d).castSucc := by
    dsimp only [y]
    rw [Fin.snoc_castSucc, heq_mulVec (Fin.last d), hessenbergBlockU_apply]
    have hlast_eq : (Fin.last d : Fin (d + 1)).1 + 1 = d + 2 - 1 := by simp
    simp only [hlast_eq, ↓reduceIte]
    linarith [mul_pos (hh.pos (by omega : 1 ≤ d + 2)) hξ_pos]
  have : NeZero (d + 3 - 1) := ⟨by omega⟩
  have hprim_succ : (hessenbergM h (d + 3)).IsPrimitive :=
    isPrimitive_hessenbergM hh (by omega)
  conv_rhs => rw [spectralRadiusM_def]
  exact perronRoot_gt_of_le_mulVec_of_exists_lt (A := hessenbergM h (d + 3))
    hprim_succ hy_pos hle_all ⟨(Fin.last d).castSucc, hlt_last⟩

/-- The sequence $k \mapsto \rho_{k + 2}^h$ is strictly increasing on $\mathbb{N}$. -/
theorem spectralRadiusM_strictMono {h : ℕ → ℝ} (hh : IsNormalizedPosSeq h) :
    StrictMono fun k : ℕ ↦ spectralRadiusM h (k + 2) := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  exact spectralRadiusM_lt_succ hh (by omega)

/-- Strict monotonicity of $\rho_n^h$ for all $2 \le m < n$. -/
theorem spectralRadiusM_lt_of_lt {h : ℕ → ℝ} (hh : IsNormalizedPosSeq h) {m n : ℕ}
    (hm : 2 ≤ m) (hmn : m < n) : spectralRadiusM h m < spectralRadiusM h n := by
  have hm_eq : m = (m - 2) + 2 := by omega
  have hn_eq : n = (n - 2) + 2 := by omega
  rw [hm_eq, hn_eq]
  exact spectralRadiusM_strictMono hh (by omega)

/-! ### Bounded weights and the upper bound $9.7225 \sup_{m \ge 1} h(m)$ -/

private lemma sigma_one_succ_le (m : ℕ) :
    ArithmeticFunction.sigma 1 (m + 1) ≤ (m + 1) * (m + 2) := by
  have hsq : ArithmeticFunction.sigma 1 (m + 1) ≤ (m + 1) ^ 2 :=
    ArithmeticFunction.sigma_le_pow_succ 1 (m + 1)
  nlinarith

private noncomputable def divisorAltTerm (t : ℝ) (m : ℕ) : ℝ :=
  (-1 : ℝ) ^ m * (ArithmeticFunction.sigma 1 (m + 1) : ℝ) * t ^ m

private noncomputable def onoPTerm (t : ℝ) (m : ℕ) : ℝ :=
  ((PowerSeries.coeff m onoPSeries : ℤ) : ℝ) * t ^ m

private noncomputable def onoQTerm (t : ℝ) (m : ℕ) : ℝ :=
  (onoQ m : ℝ) * t ^ m

private noncomputable def coeffCTerm (t : ℝ) (m : ℕ) : ℝ :=
  (coeffC m : ℝ) * t ^ m

private noncomputable def psiTail (K : ℕ) (t : ℝ) : ℝ :=
  (((K + 2 : ℝ) * (K + 1) * t ^ K - 2 * (K + 2 : ℝ) * K * t ^ (K + 1) +
      (K + 1 : ℝ) * K * t ^ (K + 2)) / (1 - t) ^ 3)

private lemma summable_quad_mul_pow {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) (K : ℕ) :
    Summable fun m : ℕ ↦ (((m + K + 1 : ℕ) : ℝ) * ((m + K + 2 : ℕ) : ℝ)) * t ^ (m + K) := by
  have hnorm : ‖t‖ < 1 := by
    rw [Real.norm_of_nonneg ht0]
    exact ht1
  have h0 : Summable fun m : ℕ ↦ t ^ m := (hasSum_geometric_of_lt_one ht0 ht1).summable
  have h1 : Summable fun m : ℕ ↦ (m : ℝ) * t ^ m := by
    simpa [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1 hnorm
  have h2 : Summable fun m : ℕ ↦ (m : ℝ) ^ 2 * t ^ m :=
    summable_pow_mul_geometric_of_norm_lt_one 2 hnorm
  have h2K : Summable fun m : ℕ ↦ ((m : ℝ) ^ 2 * t ^ m) * t ^ K := h2.mul_right (t ^ K)
  have h1K : Summable fun m : ℕ ↦ ((2 * (K : ℝ) + 3) * ((m : ℝ) * t ^ m)) * t ^ K :=
    (h1.mul_left (2 * (K : ℝ) + 3)).mul_right (t ^ K)
  have h0K : Summable fun m : ℕ ↦ ((((K : ℝ) + 1) * ((K : ℝ) + 2)) * t ^ m) * t ^ K :=
    (h0.mul_left (((K : ℝ) + 1) * ((K : ℝ) + 2))).mul_right (t ^ K)
  refine ((h2K.add h1K).add h0K).congr fun m ↦ ?_
  push_cast
  rw [pow_add]
  ring

private lemma summable_lin_mul_pow {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) (K : ℕ) :
    Summable fun m : ℕ ↦ ((m + K + 2 : ℕ) : ℝ) * t ^ (m + K + 1) := by
  have hnorm : ‖t‖ < 1 := by
    rw [Real.norm_of_nonneg ht0]
    exact ht1
  have h0 : Summable fun m : ℕ ↦ t ^ m := (hasSum_geometric_of_lt_one ht0 ht1).summable
  have h1 : Summable fun m : ℕ ↦ (m : ℝ) * t ^ m := by
    simpa [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1 hnorm
  have h1K : Summable fun m : ℕ ↦ ((m : ℝ) * t ^ m) * t ^ (K + 1) :=
    h1.mul_right (t ^ (K + 1))
  have h0K : Summable fun m : ℕ ↦ (((K : ℝ) + 2) * t ^ m) * t ^ (K + 1) :=
    (h0.mul_left ((K : ℝ) + 2)).mul_right (t ^ (K + 1))
  refine (h1K.add h0K).congr fun m ↦ ?_
  push_cast
  rw [add_assoc, pow_add]
  ring

private lemma tsum_quad_mul_pow {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) (K : ℕ) :
    ∑' m : ℕ, (((m + K + 1 : ℕ) : ℝ) * ((m + K + 2 : ℕ) : ℝ)) * t ^ (m + K) = psiTail K t := by
  let f2 : ℕ → ℝ := fun m ↦ (((m + K + 1 : ℕ) : ℝ) * ((m + K + 2 : ℕ) : ℝ)) * t ^ (m + K)
  let f1 : ℕ → ℝ := fun m ↦ ((m + K + 2 : ℕ) : ℝ) * t ^ (m + K + 1)
  let f0 : ℕ → ℝ := fun m ↦ t ^ (m + K + 2)
  have hs2 : Summable f2 := summable_quad_mul_pow ht0 ht1 K
  have hs1 : Summable f1 := summable_lin_mul_pow ht0 ht1 K
  have hs0 : Summable f0 := by
    have hg := (hasSum_geometric_of_lt_one ht0 ht1).summable.mul_right (t ^ (K + 2))
    refine hg.congr fun m ↦ ?_
    dsimp only [f0]
    rw [← pow_add, add_assoc]
  have hT0 : ∑' m : ℕ, f0 m = t ^ (K + 2) / (1 - t) := by
    have hg := (hasSum_geometric_of_lt_one ht0 ht1).tsum_eq
    have heq : ∑' m : ℕ, f0 m = (∑' m : ℕ, t ^ m) * t ^ (K + 2) := by
      rw [← (hasSum_geometric_of_lt_one ht0 ht1).summable.tsum_mul_right (t ^ (K + 2))]
      refine tsum_congr fun m ↦ ?_
      dsimp [f0]
      rw [add_assoc, pow_add]
    rw [heq, hg, div_eq_mul_inv, mul_comm]
  have hT1 : (1 - t) * ∑' m : ℕ, f1 m = (K + 2 : ℝ) * t ^ (K + 1) + ∑' m : ℕ, f0 m := by
    have hsplit := hs1.tsum_eq_zero_add
    have hmul : t * ∑' m : ℕ, f1 m = ∑' m : ℕ, t * f1 m := (hs1.tsum_mul_left t).symm
    have hsub : (1 - t) * ∑' m : ℕ, f1 m =
        f1 0 + ((∑' m : ℕ, f1 (m + 1)) - ∑' m : ℕ, t * f1 m) := by
      calc
        (1 - t) * ∑' m : ℕ, f1 m = ∑' m : ℕ, f1 m - t * ∑' m : ℕ, f1 m := by ring
        _ = ∑' m : ℕ, f1 m - ∑' m : ℕ, t * f1 m := by rw [hmul]
        _ = (f1 0 + ∑' m : ℕ, f1 (m + 1)) - ∑' m : ℕ, t * f1 m := by rw [hsplit]
        _ = f1 0 + ((∑' m : ℕ, f1 (m + 1)) - ∑' m : ℕ, t * f1 m) := by ring
    have hs1' : Summable (fun m ↦ f1 (m + 1)) := (summable_nat_add_iff 1).mpr hs1
    have hdiff : (∑' m : ℕ, f1 (m + 1)) - ∑' m : ℕ, t * f1 m = ∑' m : ℕ, f0 m := by
      rw [← hs1'.tsum_sub (hs1.mul_left t)]
      refine tsum_congr fun m ↦ ?_
      dsimp [f1, f0]
      have hpow : t ^ (m + 1 + K + 1) = t ^ (m + K + 2) := by congr 1; omega
      have hpow2 : t * (((m + K + 2 : ℕ) : ℝ) * t ^ (m + K + 1)) =
          ((m + K + 2 : ℕ) : ℝ) * t ^ (m + K + 2) := by
        rw [show m + K + 2 = (m + K + 1) + 1 by omega, pow_succ]
        ring
      rw [hpow, hpow2]
      push_cast
      ring
    rw [hsub, hdiff]
    dsimp [f1]
    simp
  have hT2 : (1 - t) * ∑' m : ℕ, f2 m =
      (K + 1 : ℝ) * (K + 2) * t ^ K + 2 * ∑' m : ℕ, f1 m := by
    have hsplit := hs2.tsum_eq_zero_add
    have hmul : t * ∑' m : ℕ, f2 m = ∑' m : ℕ, t * f2 m := (hs2.tsum_mul_left t).symm
    have hsub : (1 - t) * ∑' m : ℕ, f2 m =
        f2 0 + ((∑' m : ℕ, f2 (m + 1)) - ∑' m : ℕ, t * f2 m) := by
      calc
        (1 - t) * ∑' m : ℕ, f2 m = ∑' m : ℕ, f2 m - t * ∑' m : ℕ, f2 m := by ring
        _ = ∑' m : ℕ, f2 m - ∑' m : ℕ, t * f2 m := by rw [hmul]
        _ = (f2 0 + ∑' m : ℕ, f2 (m + 1)) - ∑' m : ℕ, t * f2 m := by rw [hsplit]
        _ = f2 0 + ((∑' m : ℕ, f2 (m + 1)) - ∑' m : ℕ, t * f2 m) := by ring
    have hs2' : Summable (fun m ↦ f2 (m + 1)) := (summable_nat_add_iff 1).mpr hs2
    have hdiff : (∑' m : ℕ, f2 (m + 1)) - ∑' m : ℕ, t * f2 m = 2 * ∑' m : ℕ, f1 m := by
      rw [← hs2'.tsum_sub (hs2.mul_left t), ← hs1.tsum_mul_left 2]
      refine tsum_congr fun m ↦ ?_
      dsimp [f2, f1]
      have hpow : t ^ (m + 1 + K) = t ^ (m + K + 1) := by congr 1; omega
      have hpow2 : t * ((((m + K + 1 : ℕ) : ℝ) * ((m + K + 2 : ℕ) : ℝ)) * t ^ (m + K)) =
          (((m + K + 1 : ℕ) : ℝ) * ((m + K + 2 : ℕ) : ℝ)) * t ^ (m + K + 1) := by
        rw [pow_succ]
        ring
      rw [hpow, hpow2]
      push_cast
      ring
    rw [hsub, hdiff]
    dsimp [f2]
    simp
  have h1t : 1 - t ≠ 0 := sub_ne_zero.mpr ht1.ne'
  dsimp [psiTail]
  have hfinal : (1 - t) ^ 3 * ∑' m : ℕ, f2 m =
      (K + 2 : ℝ) * (K + 1) * t ^ K - 2 * (K + 2 : ℝ) * K * t ^ (K + 1) +
        (K + 1 : ℝ) * K * t ^ (K + 2) := by
    calc
      (1 - t) ^ 3 * ∑' m : ℕ, f2 m
          = (1 - t) ^ 2 * ((1 - t) * ∑' m : ℕ, f2 m) := by ring
      _ = (1 - t) ^ 2 * ((K + 1 : ℝ) * (K + 2) * t ^ K + 2 * ∑' m : ℕ, f1 m) := by rw [hT2]
      _ = (1 - t) ^ 2 * ((K + 1 : ℝ) * (K + 2) * t ^ K) +
            2 * (1 - t) * ((1 - t) * ∑' m : ℕ, f1 m) := by ring
      _ = (1 - t) ^ 2 * ((K + 1 : ℝ) * (K + 2) * t ^ K) +
            2 * (1 - t) * ((K + 2 : ℝ) * t ^ (K + 1) + t ^ (K + 2) / (1 - t)) := by
          rw [hT1, hT0]
      _ = (K + 2 : ℝ) * (K + 1) * t ^ K - 2 * (K + 2 : ℝ) * K * t ^ (K + 1) +
            (K + 1 : ℝ) * K * t ^ (K + 2) := by
          field_simp
          ring
  exact eq_div_of_mul_eq (pow_ne_zero 3 h1t) (by rw [mul_comm]; exact hfinal)

private lemma summable_norm_divisorAltTerm {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    Summable fun m : ℕ ↦ ‖divisorAltTerm t m‖ := by
  have hdom : Summable fun m : ℕ ↦ (((m + 0 + 1 : ℕ) : ℝ) * ((m + 0 + 2 : ℕ) : ℝ)) * t ^ (m + 0) :=
    summable_quad_mul_pow ht0 ht1 0
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hdom
  rw [divisorAltTerm, Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
    one_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (pow_nonneg ht0 m)]
  have hle : (ArithmeticFunction.sigma 1 (m + 1) : ℝ) ≤
      ((m + 0 + 1 : ℕ) : ℝ) * ((m + 0 + 2 : ℕ) : ℝ) := by
    exact_mod_cast sigma_one_succ_le m
  simpa using mul_le_mul_of_nonneg_right hle (pow_nonneg ht0 m)

private lemma summable_divisorAltTerm {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    Summable (divisorAltTerm t) :=
  (summable_norm_divisorAltTerm ht0 ht1).of_norm

private lemma tsum_divisorAltTerm_ge_trunc_sub_psiTail {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1)
    (K : ℕ) :
    (∑ m ∈ Finset.range K, divisorAltTerm t m) - psiTail K t ≤ ∑' m : ℕ, divisorAltTerm t m := by
  have hs := summable_divisorAltTerm ht0 ht1
  have hsn := summable_norm_divisorAltTerm ht0 ht1
  have hsplit := hs.sum_add_tsum_nat_add K
  have htail_norm :
      ‖∑' m : ℕ, divisorAltTerm t (m + K)‖ ≤ psiTail K t := by
    calc
      ‖∑' m : ℕ, divisorAltTerm t (m + K)‖ ≤ ∑' m : ℕ, ‖divisorAltTerm t (m + K)‖ :=
        norm_tsum_le_tsum_norm ((summable_nat_add_iff K).mpr hsn)
      _ ≤ ∑' m : ℕ, (((m + K + 1 : ℕ) : ℝ) * ((m + K + 2 : ℕ) : ℝ)) * t ^ (m + K) := by
        refine ((summable_nat_add_iff K).mpr hsn).tsum_le_tsum (fun m ↦ ?_)
          (summable_quad_mul_pow ht0 ht1 K)
        rw [divisorAltTerm, Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_neg, abs_one,
          one_pow, one_mul, abs_of_nonneg (Nat.cast_nonneg _),
          abs_of_nonneg (pow_nonneg ht0 (m + K))]
        have hle : (ArithmeticFunction.sigma 1 (m + K + 1) : ℝ) ≤
            ((m + K + 1 : ℕ) : ℝ) * ((m + K + 2 : ℕ) : ℝ) := by
          exact_mod_cast sigma_one_succ_le (m + K)
        exact mul_le_mul_of_nonneg_right hle (pow_nonneg ht0 (m + K))
      _ = psiTail K t := tsum_quad_mul_pow ht0 ht1 K
  have hneg : -psiTail K t ≤ ∑' m : ℕ, divisorAltTerm t (m + K) := by
    have habs : |∑' m : ℕ, divisorAltTerm t (m + K)| ≤ psiTail K t := by
      simpa [Real.norm_eq_abs] using htail_norm
    exact (abs_le.mp habs).1
  linarith

private lemma divisorAlt_eleven_fiftieths_bounds :
    0 < (∑' m : ℕ, divisorAltTerm (11 / 50 : ℝ) m) ∧
      ((11 / 50 : ℝ) * ∑' m : ℕ, divisorAltTerm (11 / 50 : ℝ) m)⁻¹ < 97225 / 10000 := by
  have hs1 : ArithmeticFunction.sigma 1 1 = 1 := by decide
  have hs2 : ArithmeticFunction.sigma 1 2 = 3 := by decide
  have hs3 : ArithmeticFunction.sigma 1 3 = 4 := by decide
  have hs4 : ArithmeticFunction.sigma 1 4 = 7 := by decide
  have hs5 : ArithmeticFunction.sigma 1 5 = 6 := by decide
  have hs6 : ArithmeticFunction.sigma 1 6 = 12 := by decide
  have hs7 : ArithmeticFunction.sigma 1 7 = 8 := by decide
  have hs8 : ArithmeticFunction.sigma 1 8 = 15 := by decide
  have hs9 : ArithmeticFunction.sigma 1 9 = 13 := by decide
  have hs10 : ArithmeticFunction.sigma 1 10 = 18 := by decide
  have hs11 : ArithmeticFunction.sigma 1 11 = 12 := by decide
  have hs12 : ArithmeticFunction.sigma 1 12 = 28 := by decide
  have hs13 : ArithmeticFunction.sigma 1 13 = 14 := by decide
  have hs14 : ArithmeticFunction.sigma 1 14 = 24 := by decide
  have hs15 : ArithmeticFunction.sigma 1 15 = 24 := by decide
  have hge := tsum_divisorAltTerm_ge_trunc_sub_psiTail
    (t := (11 / 50 : ℝ)) (by norm_num) (by norm_num) 15
  have hnum_pos :
      0 < (∑ m ∈ Finset.range 15, divisorAltTerm (11 / 50 : ℝ) m) - psiTail 15 (11 / 50) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, divisorAltTerm, psiTail]
    norm_num [hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, hs12, hs13, hs14, hs15]
  have hnum_inv :
      ((11 / 50 : ℝ) *
        ((∑ m ∈ Finset.range 15, divisorAltTerm (11 / 50 : ℝ) m) -
          psiTail 15 (11 / 50)))⁻¹ < 97225 / 10000 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, divisorAltTerm, psiTail]
    norm_num [hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, hs12, hs13, hs14, hs15]
  have hS_pos : 0 < ∑' m : ℕ, divisorAltTerm (11 / 50 : ℝ) m := lt_of_lt_of_le hnum_pos hge
  refine ⟨hS_pos, lt_of_le_of_lt ?_ hnum_inv⟩
  gcongr

private lemma summable_norm_onoPTerm {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    Summable fun m : ℕ ↦ ‖onoPTerm t m‖ := by
  have hg := (hasSum_geometric_of_lt_one ht0 ht1).summable.mul_left (2 : ℝ)
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hg
  rw [onoPTerm, coeff_onoPSeries, Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg ht0 m)]
  split_ifs with hm
  · rw [Int.cast_one, abs_one, one_mul]
    nlinarith [pow_nonneg ht0 m]
  · rw [Int.cast_ofNat, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]

private lemma tsum_onoPTerm_pos {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    0 < ∑' m : ℕ, onoPTerm t m := by
  have hs : Summable (onoPTerm t) := (summable_norm_onoPTerm ht0 ht1).of_norm
  have h0 : 0 < onoPTerm t 0 := by
    rw [onoPTerm, coeff_onoPSeries]
    norm_num
  have hle : onoPTerm t 0 ≤ ∑' m : ℕ, onoPTerm t m := by
    refine hs.le_tsum 0 fun m _ ↦ ?_
    rw [onoPTerm]
    exact mul_nonneg (Int.cast_nonneg_iff.mpr (coeff_onoPSeries_pos m).le) (pow_nonneg ht0 m)
  exact lt_of_lt_of_le h0 hle

private lemma onoQTerm_nonneg {t : ℝ} (ht0 : 0 ≤ t) (m : ℕ) : 0 ≤ onoQTerm t m := by
  rw [onoQTerm]
  refine mul_nonneg (Int.cast_nonneg_iff.mpr ?_) (pow_nonneg ht0 m)
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · exact onoQ_nonneg hm

private lemma hasSum_onoQTerm {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    HasSum (onoQTerm t) (1 - (∑' m : ℕ, onoPTerm t m) * ∑' m : ℕ, divisorAltTerm t m) := by
  have hconv := hasSum_sum_range_mul_of_summable_norm
    (summable_norm_onoPTerm ht0 ht1) (summable_norm_divisorAltTerm ht0 ht1)
  have heq : (fun m : ℕ ↦ ∑ k ∈ Finset.range (m + 1),
      onoPTerm t k * divisorAltTerm t (m - k)) =
      fun m : ℕ ↦ (if m = 0 then (1 : ℝ) else 0) - onoQTerm t m := by
    funext m
    have hcoeff : ((PowerSeries.coeff m (onoPSeries * divisorAltSeriesZ) : ℤ) : ℝ) =
        (if m = 0 then (1 : ℝ) else 0) - (onoQ m : ℝ) := by
      have hq : onoQ m = PowerSeries.coeff m (1 - onoPSeries * divisorAltSeriesZ) := by
        rw [onoQ_apply, onoQSeries_def]
      rw [map_sub, PowerSeries.coeff_one] at hq
      have hqR : (onoQ m : ℝ) = (if m = 0 then (1 : ℝ) else 0) -
          ((PowerSeries.coeff m (onoPSeries * divisorAltSeriesZ) : ℤ) : ℝ) := by
        exact_mod_cast hq
      linarith
    have hsumZ : ∑ k ∈ Finset.range (m + 1), onoPTerm t k * divisorAltTerm t (m - k) =
        ((PowerSeries.coeff m (onoPSeries * divisorAltSeriesZ) : ℤ) : ℝ) * t ^ m := by
      rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        fun k l ↦ PowerSeries.coeff k onoPSeries * PowerSeries.coeff l divisorAltSeriesZ]
      push_cast
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [onoPTerm, divisorAltTerm, coeff_divisorAltSeriesZ]
      push_cast
      have hpow : t ^ k * t ^ (m - k) = t ^ m := by
        rw [← pow_add, Nat.add_sub_cancel' hkm]
      calc
        (((PowerSeries.coeff k onoPSeries : ℤ) : ℝ) * t ^ k) *
            ((-1 : ℝ) ^ (m - k) * (ArithmeticFunction.sigma 1 (m - k + 1) : ℝ) *
              t ^ (m - k)) =
            ((PowerSeries.coeff k onoPSeries : ℤ) : ℝ) *
              ((-1 : ℝ) ^ (m - k) * (ArithmeticFunction.sigma 1 (m - k + 1) : ℝ)) *
              (t ^ k * t ^ (m - k)) := by ring
        _ = ((PowerSeries.coeff k onoPSeries : ℤ) : ℝ) *
              ((-1 : ℝ) ^ (m - k) * (ArithmeticFunction.sigma 1 (m - k + 1) : ℝ)) *
              t ^ m := by rw [hpow]
    rw [hsumZ, hcoeff, sub_mul, onoQTerm]
    split_ifs with hm
    · subst hm; simp
    · simp
  rw [heq] at hconv
  have h1 : HasSum (fun m : ℕ ↦ if m = 0 then (1 : ℝ) else 0) 1 := by
    simpa [eq_comm] using hasSum_ite_eq (0 : ℕ) (1 : ℝ)
  simpa using h1.sub hconv

private noncomputable def onoQPowTerm (t : ℝ) (k m : ℕ) : ℝ :=
  ((PowerSeries.coeff m (onoQSeries ^ k) : ℤ) : ℝ) * t ^ m

private noncomputable def onoPQPowTerm (t : ℝ) (k m : ℕ) : ℝ :=
  ((PowerSeries.coeff m (onoPSeries * onoQSeries ^ k) : ℤ) : ℝ) * t ^ m

private lemma onoQPowTerm_nonneg {t : ℝ} (ht0 : 0 ≤ t) (k m : ℕ) : 0 ≤ onoQPowTerm t k m := by
  rw [onoQPowTerm]
  exact mul_nonneg (Int.cast_nonneg_iff.mpr (coeff_pow_onoQSeries_nonneg k m)) (pow_nonneg ht0 m)

private lemma onoPQPowTerm_nonneg {t : ℝ} (ht0 : 0 ≤ t) (k m : ℕ) :
    0 ≤ onoPQPowTerm t k m := by
  rw [onoPQPowTerm]
  refine mul_nonneg (Int.cast_nonneg_iff.mpr ?_) (pow_nonneg ht0 m)
  rw [PowerSeries.coeff_mul]
  exact Finset.sum_nonneg fun p _ ↦
    mul_nonneg (coeff_onoPSeries_pos p.1).le (coeff_pow_onoQSeries_nonneg k p.2)

private lemma hasSum_onoQPowTerm {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    ∀ k : ℕ, HasSum (onoQPowTerm t k) ((∑' m : ℕ, onoQTerm t m) ^ k) ∧
      Summable fun m : ℕ ↦ ‖onoQPowTerm t k m‖
  | 0 => by
    have h0 : onoQPowTerm t 0 = fun m ↦ if m = 0 then (1 : ℝ) else 0 := by
      funext m
      rw [onoQPowTerm, pow_zero, PowerSeries.coeff_one]
      split_ifs with hm
      · subst hm; simp
      · simp
    have hs : HasSum (onoQPowTerm t 0) 1 := by
      rw [h0]
      simpa [eq_comm] using hasSum_ite_eq (0 : ℕ) (1 : ℝ)
    have hsn : Summable fun m : ℕ ↦ ‖onoQPowTerm t 0 m‖ := hs.summable.norm
    simpa using ⟨hs, hsn⟩
  | k + 1 => by
    obtain ⟨ih_has, ih_norm⟩ := hasSum_onoQPowTerm ht0 ht1 k
    have hQ_has := hasSum_onoQTerm ht0 ht1
    have hQ_norm : Summable fun m : ℕ ↦ ‖onoQTerm t m‖ := by
      refine hQ_has.summable.congr fun m ↦ ?_
      rw [Real.norm_of_nonneg (onoQTerm_nonneg ht0 m)]
    have hconv := hasSum_sum_range_mul_of_summable_norm ih_norm hQ_norm
    have heq : (fun m : ℕ ↦ ∑ i ∈ Finset.range (m + 1),
        onoQPowTerm t k i * onoQTerm t (m - i)) = onoQPowTerm t (k + 1) := by
      funext m
      rw [onoQPowTerm, pow_succ, PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          fun i j ↦ PowerSeries.coeff i (onoQSeries ^ k) * PowerSeries.coeff j onoQSeries]
      push_cast
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [onoQPowTerm, onoQTerm, coeff_onoQSeries]
      have hpow : t ^ i * t ^ (m - i) = t ^ m := by
        rw [← pow_add, Nat.add_sub_cancel' him]
      calc
        (((PowerSeries.coeff i (onoQSeries ^ k) : ℤ) : ℝ) * t ^ i) *
            ((onoQ (m - i) : ℝ) * t ^ (m - i)) =
            ((PowerSeries.coeff i (onoQSeries ^ k) : ℤ) : ℝ) * (onoQ (m - i) : ℝ) *
              (t ^ i * t ^ (m - i)) := by ring
        _ = ((PowerSeries.coeff i (onoQSeries ^ k) : ℤ) : ℝ) *
              (onoQ (m - i) : ℝ) * t ^ m := by
            rw [hpow]
    rw [heq, ih_has.tsum_eq, ← pow_succ] at hconv
    have hnorm : Summable fun m : ℕ ↦ ‖onoQPowTerm t (k + 1) m‖ := by
      refine hconv.summable.congr fun m ↦ ?_
      rw [Real.norm_of_nonneg (onoQPowTerm_nonneg ht0 (k + 1) m)]
    exact ⟨hconv, hnorm⟩

private lemma hasSum_onoPQPowTerm {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) (k : ℕ) :
    HasSum (onoPQPowTerm t k) ((∑' m : ℕ, onoPTerm t m) * (∑' m : ℕ, onoQTerm t m) ^ k) := by
  have hP_norm := summable_norm_onoPTerm ht0 ht1
  obtain ⟨hQ_has, hQ_norm⟩ := hasSum_onoQPowTerm ht0 ht1 k
  have hconv := hasSum_sum_range_mul_of_summable_norm hP_norm hQ_norm
  have heq : (fun m : ℕ ↦ ∑ i ∈ Finset.range (m + 1),
      onoPTerm t i * onoQPowTerm t k (m - i)) = onoPQPowTerm t k := by
    funext m
    rw [onoPQPowTerm, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        fun i j ↦ PowerSeries.coeff i onoPSeries * PowerSeries.coeff j (onoQSeries ^ k)]
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [onoPTerm, onoQPowTerm]
    have hpow : t ^ i * t ^ (m - i) = t ^ m := by
      rw [← pow_add, Nat.add_sub_cancel' him]
    calc
      (((PowerSeries.coeff i onoPSeries : ℤ) : ℝ) * t ^ i) *
          (((PowerSeries.coeff (m - i) (onoQSeries ^ k) : ℤ) : ℝ) * t ^ (m - i)) =
          ((PowerSeries.coeff i onoPSeries : ℤ) : ℝ) *
            ((PowerSeries.coeff (m - i) (onoQSeries ^ k) : ℤ) : ℝ) *
            (t ^ i * t ^ (m - i)) := by ring
      _ = ((PowerSeries.coeff i onoPSeries : ℤ) : ℝ) *
            ((PowerSeries.coeff (m - i) (onoQSeries ^ k) : ℤ) : ℝ) * t ^ m := by rw [hpow]
  rw [heq, hQ_has.tsum_eq] at hconv
  exact hconv

/-- At $t = 11/50$, the generating series $\sum_{m=0}^\infty c_m (11/50)^m$ converges to
$S(11/50)^{-1}$. -/
theorem hasSum_coeffC_eleven_fiftieths :
    HasSum (fun m : ℕ ↦ (coeffC m : ℝ) * (11 / 50 : ℝ) ^ m)
      (∑' m : ℕ, (-1 : ℝ) ^ m * (ArithmeticFunction.sigma 1 (m + 1) : ℝ) *
        (11 / 50 : ℝ) ^ m)⁻¹ := by
  let t : ℝ := 11 / 50
  have ht0 : 0 ≤ t := by norm_num [t]
  have ht1 : t < 1 := by norm_num [t]
  have hS_pos : 0 < ∑' m : ℕ, divisorAltTerm t m := divisorAlt_eleven_fiftieths_bounds.1
  have hP_pos : 0 < ∑' m : ℕ, onoPTerm t m := tsum_onoPTerm_pos ht0 ht1
  have hQ_has := hasSum_onoQTerm ht0 ht1
  let Pval : ℝ := ∑' m : ℕ, onoPTerm t m
  let Sval : ℝ := ∑' m : ℕ, divisorAltTerm t m
  let Qval : ℝ := ∑' m : ℕ, onoQTerm t m
  have hQ_eq : Qval = 1 - Pval * Sval := hQ_has.tsum_eq
  have hQ_nonneg : 0 ≤ Qval := tsum_nonneg (onoQTerm_nonneg ht0)
  have hQ_lt_one : Qval < 1 := by
    rw [hQ_eq]
    nlinarith [mul_pos hP_pos hS_pos]
  have hPS_inv : Pval / (1 - Qval) = Sval⁻¹ := by
    have h1Q : 1 - Qval = Pval * Sval := by linarith
    rw [h1Q, div_mul_cancel_left₀ hP_pos.ne']
  have hpartial : ∀ N : ℕ, ∑ m ∈ Finset.range N, coeffCTerm t m ≤ Sval⁻¹ := by
    intro N
    calc
      ∑ m ∈ Finset.range N, coeffCTerm t m
          = ∑ m ∈ Finset.range N, ∑ k ∈ Finset.range (m + 1), onoPQPowTerm t k m := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [coeffCTerm, coeffC_eq_sum_pow_onoQSeries m]
        push_cast
        rw [Finset.sum_mul]
        simp only [onoPQPowTerm]
      _ ≤ ∑ m ∈ Finset.range N, ∑ k ∈ Finset.range N, onoPQPowTerm t k m := by
        refine Finset.sum_le_sum fun m hm ↦ ?_
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ ↦ onoPQPowTerm_nonneg ht0 k m)
        exact Finset.range_mono (Nat.succ_le_of_lt (Finset.mem_range.mp hm))
      _ = ∑ k ∈ Finset.range N, ∑ m ∈ Finset.range N, onoPQPowTerm t k m := Finset.sum_comm
      _ ≤ ∑ k ∈ Finset.range N, Pval * Qval ^ k := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        have hk := hasSum_onoPQPowTerm ht0 ht1 k
        simpa [hk.tsum_eq] using hk.summable.sum_le_tsum (Finset.range N)
          (fun m _ ↦ onoPQPowTerm_nonneg ht0 k m)
      _ = Pval * ∑ k ∈ Finset.range N, Qval ^ k := by rw [← Finset.mul_sum]
      _ ≤ Pval * (1 - Qval)⁻¹ := by
        refine mul_le_mul_of_nonneg_left ?_ hP_pos.le
        rw [geom_sum_eq hQ_lt_one.ne]
        have h1Q_pos : 0 < 1 - Qval := sub_pos.mpr hQ_lt_one
        have hnum : 1 - Qval ^ N ≤ 1 := by linarith [pow_nonneg hQ_nonneg N]
        have hdiv : (Qval ^ N - 1) / (Qval - 1) = (1 - Qval ^ N) / (1 - Qval) := by
          have hne1 : Qval - 1 ≠ 0 := sub_ne_zero.mpr hQ_lt_one.ne
          have hne2 : 1 - Qval ≠ 0 := h1Q_pos.ne'
          field_simp
          ring
        rw [hdiv, inv_eq_one_div]
        exact div_le_div_of_nonneg_right hnum h1Q_pos.le
      _ = Sval⁻¹ := by rw [← div_eq_mul_inv, hPS_inv]
  have hsC : Summable (coeffCTerm t) := by
    refine summable_of_sum_range_le (fun m ↦ ?_) hpartial
    rw [coeffCTerm]
    exact mul_nonneg (Int.cast_nonneg_iff.mpr (coeffC_pos_of_ono m).le) (pow_nonneg ht0 m)
  have hsC_norm : Summable fun m : ℕ ↦ ‖coeffCTerm t m‖ := by
    refine hsC.congr fun m ↦ ?_
    dsimp only [coeffCTerm]
    rw [Real.norm_of_nonneg (mul_nonneg (Int.cast_nonneg_iff.mpr (coeffC_pos_of_ono m).le)
      (pow_nonneg ht0 m))]
  have hprod := hasSum_sum_range_mul_of_summable_norm
    hsC_norm (summable_norm_divisorAltTerm ht0 ht1)
  have hprod_eq : (fun k : ℕ ↦ ∑ m ∈ Finset.range (k + 1),
      coeffCTerm t m * divisorAltTerm t (k - m)) =
      fun k : ℕ ↦ if k = 0 then (1 : ℝ) else 0 := by
    funext k
    rcases eq_or_ne k 0 with rfl | hk
    · have hsig1 : ArithmeticFunction.sigma 1 1 = 1 := by decide
      simp [coeffCTerm, divisorAltTerm, hsig1]
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk
      rw [ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hk)]
      have hcongr : ∑ m ∈ Finset.range (k + 1), coeffCTerm t m * divisorAltTerm t (k - m) =
          (((∑ m ∈ Finset.range (k + 1), (-1 : ℤ) ^ (k - m) *
            (ArithmeticFunction.sigma 1 (k - m + 1) : ℤ) * coeffC m : ℤ) : ℝ)) * t ^ k := by
        push_cast
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hmk : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        rw [coeffCTerm, divisorAltTerm]
        have hpow : t ^ m * t ^ (k - m) = t ^ k := by
          rw [← pow_add, Nat.add_sub_cancel' hmk]
        calc
          ((coeffC m : ℝ) * t ^ m) *
              ((-1 : ℝ) ^ (k - m) * (ArithmeticFunction.sigma 1 (k - m + 1) : ℝ) *
                t ^ (k - m)) =
              (-1 : ℝ) ^ (k - m) * (ArithmeticFunction.sigma 1 (k - m + 1) : ℝ) *
                (coeffC m : ℝ) * (t ^ m * t ^ (k - m)) := by ring
          _ = (-1 : ℝ) ^ (k - m) * (ArithmeticFunction.sigma 1 (k - m + 1) : ℝ) *
                (coeffC m : ℝ) * t ^ k := by rw [hpow]
      rw [hcongr, sum_sigma_alt_mul_coeffC hk1, Int.cast_zero, zero_mul]
  rw [hprod_eq] at hprod
  have hsum1 : HasSum (fun k : ℕ ↦ if k = 0 then (1 : ℝ) else 0) 1 := by
    simpa [eq_comm] using hasSum_ite_eq (0 : ℕ) (1 : ℝ)
  have hmul_one : (∑' m : ℕ, coeffCTerm t m) * Sval = 1 := by
    simpa [Sval] using hprod.unique hsum1
  have htsum_eq : ∑' m : ℕ, coeffCTerm t m = Sval⁻¹ :=
    eq_inv_of_mul_eq_one_left hmul_one
  change HasSum (coeffCTerm t) Sval⁻¹
  rw [← htsum_eq]
  exact hsC.hasSum

/-- If $h(m) \le C$ for all $m \ge 1$, then $\rho_n^h \le 9.7225\, C$ for every $n \ge 2$. -/
theorem spectralRadiusM_le_of_forall_le {h : ℕ → ℝ} (hh : IsNormalizedPosSeq h) {C : ℝ}
    (hC : ∀ m ≥ 1, h m ≤ C) {n : ℕ} (hn : 2 ≤ n) :
    spectralRadiusM h n ≤ (97225 / 10000 : ℝ) * C := by
  have : NeZero (n - 1) := ⟨by omega⟩
  have hC_pos : 0 < C := lt_of_lt_of_le (hh.pos le_rfl) (hC 1 le_rfl)
  let w : Fin (n - 1) → ℝ := fun j ↦ (50 / 11 : ℝ) ^ j.1
  have hw_pos : ∀ j : Fin (n - 1), 0 < w j := fun j ↦ pow_pos (by norm_num) j.1
  have hirr := (isPrimitive_hessenbergM hh hn).isIrreducible
  obtain ⟨r, _, hr_eq, _, x, _, hx, _, hxA, _⟩ := hirr.exists_normalized_perron_eigenvectors
  have hxA' : x ᵥ* hessenbergM h n = spectralRadiusM h n • x := by
    rw [spectralRadiusM_def, ← hr_eq, ← mulVec_transpose]
    exact hxA
  have hxw_pos : 0 < x ⬝ᵥ w :=
    Finset.sum_pos (fun j _ ↦ mul_pos (hx j) (hw_pos j)) Finset.univ_nonempty
  have hS_pos := divisorAlt_eleven_fiftieths_bounds.1
  have hS_bound := divisorAlt_eleven_fiftieths_bounds.2
  have hCsum := hasSum_coeffC_eleven_fiftieths
  let Sval : ℝ := ∑' m : ℕ, divisorAltTerm (11 / 50 : ℝ) m
  have htsum_eq : ∑' m : ℕ, (coeffC m : ℝ) * (11 / 50 : ℝ) ^ m = Sval⁻¹ := hCsum.tsum_eq
  have hrow_all : ∀ i : Fin (n - 1),
      (hessenbergM h n *ᵥ w) i ≤ (97225 / 10000 : ℝ) * C * w i := by
    intro i
    rw [← div_le_iff₀ (hw_pos i)]
    have hrow : (hessenbergM h n *ᵥ w) i / w i ≤
        C * (50 / 11 : ℝ) * ∑ m ∈ Finset.range (i.1 + 2),
          (coeffC m : ℝ) * (11 / 50 : ℝ) ^ m := by
      rw [Matrix.mulVec, dotProduct, Finset.sum_div]
      let S : Finset (Fin (n - 1)) := Finset.univ.filter fun j : Fin (n - 1) ↦ j.1 ≤ i.1 + 1
      have hsplit : ∑ j : Fin (n - 1), hessenbergM h n i j * w j / w i =
          ∑ j ∈ S, (coeffC (i.1 + 1 - j.1) : ℝ) * h (j.1 + 1) * (50 / 11 : ℝ) *
            (11 / 50 : ℝ) ^ (i.1 + 1 - j.1) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun j : Fin (n - 1) ↦ j.1 ≤ i.1 + 1)]
        have hzero : ∑ j ∈ Finset.univ.filter (fun j : Fin (n - 1) ↦ ¬ j.1 ≤ i.1 + 1),
            hessenbergM h n i j * w j / w i = 0 := by
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          have hgt : i.1 + 1 < j.1 := by
            have := (Finset.mem_filter.mp hj).2
            omega
          rw [hessenbergM_entry_eq_zero_of_gt h hgt, zero_mul, zero_div]
        rw [hzero, add_zero]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hji : j.1 ≤ i.1 + 1 := (Finset.mem_filter.mp hj).2
        rw [hessenbergM_apply, ite_eq_left_iff.mpr (fun hnot ↦ absurd hji hnot)]
        have hw_ratio : w j / w i = (50 / 11 : ℝ) * (11 / 50 : ℝ) ^ (i.1 + 1 - j.1) := by
          dsimp [w]
          have h50 : (50 / 11 : ℝ) * (11 / 50 : ℝ) = 1 := by norm_num
          have hi_eq : i.1 + 1 = j.1 + (i.1 + 1 - j.1) := by omega
          have hinv_i : (50 / 11 : ℝ) ^ i.1 * (11 / 50 : ℝ) ^ i.1 = 1 := by
            rw [← mul_pow, h50, one_pow]
          have hinv_j : (50 / 11 : ℝ) ^ j.1 * (11 / 50 : ℝ) ^ j.1 = 1 := by
            rw [← mul_pow, h50, one_pow]
          calc
            (50 / 11 : ℝ) ^ j.1 / (50 / 11 : ℝ) ^ i.1
                = (50 / 11 : ℝ) ^ j.1 * (11 / 50 : ℝ) ^ i.1 := by
              rw [div_eq_iff (pow_ne_zero _ (by norm_num)), mul_assoc,
                mul_comm ((11 / 50 : ℝ) ^ i.1), hinv_i, mul_one]
            _ = (50 / 11 : ℝ) * ((50 / 11 : ℝ) ^ j.1 * (11 / 50 : ℝ) ^ (i.1 + 1)) := by
              rw [pow_succ]; ring
            _ = (50 / 11 : ℝ) * ((50 / 11 : ℝ) ^ j.1 *
                  ((11 / 50 : ℝ) ^ j.1 * (11 / 50 : ℝ) ^ (i.1 + 1 - j.1))) := by
              conv_lhs => rw [hi_eq, pow_add]
            _ = (50 / 11 : ℝ) * (((50 / 11 : ℝ) ^ j.1 * (11 / 50 : ℝ) ^ j.1) *
                  (11 / 50 : ℝ) ^ (i.1 + 1 - j.1)) := by ring
            _ = (50 / 11 : ℝ) * (11 / 50 : ℝ) ^ (i.1 + 1 - j.1) := by rw [hinv_j, one_mul]
        calc
          (coeffC (i.1 + 1 - j.1) : ℝ) * h (j.1 + 1) * w j / w i =
              (coeffC (i.1 + 1 - j.1) : ℝ) * h (j.1 + 1) * (w j / w i) := by ring
          _ = (coeffC (i.1 + 1 - j.1) : ℝ) * h (j.1 + 1) * (50 / 11 : ℝ) *
                (11 / 50 : ℝ) ^ (i.1 + 1 - j.1) := by rw [hw_ratio]; ring
      rw [hsplit]
      have hbound_S : ∑ j ∈ S, (coeffC (i.1 + 1 - j.1) : ℝ) * h (j.1 + 1) * (50 / 11 : ℝ) *
          (11 / 50 : ℝ) ^ (i.1 + 1 - j.1) ≤
          C * (50 / 11 : ℝ) * ∑ j ∈ S, (coeffC (i.1 + 1 - j.1) : ℝ) * (11 / 50 : ℝ) ^
            (i.1 + 1 - j.1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hc_nn : 0 ≤ (coeffC (i.1 + 1 - j.1) : ℝ) :=
          Int.cast_nonneg_iff.mpr (coeffC_pos_of_ono _).le
        have hp_nn : 0 ≤ (11 / 50 : ℝ) ^ (i.1 + 1 - j.1) := pow_nonneg (by norm_num) _
        have hh_le : h (j.1 + 1) ≤ C := hC (j.1 + 1) (Nat.le_add_left 1 j.1)
        have hmul : (coeffC (i.1 + 1 - j.1) : ℝ) * h (j.1 + 1) * (50 / 11 : ℝ) *
            (11 / 50 : ℝ) ^ (i.1 + 1 - j.1) ≤
            (coeffC (i.1 + 1 - j.1) : ℝ) * C * (50 / 11 : ℝ) *
              (11 / 50 : ℝ) ^ (i.1 + 1 - j.1) := by
          gcongr
        linarith
      refine hbound_S.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hC_pos.le (by norm_num)))
      let g : Fin (n - 1) → ℕ := fun j ↦ i.1 + 1 - j.1
      let F : ℕ → ℝ := fun m ↦ (coeffC m : ℝ) * (11 / 50 : ℝ) ^ m
      have hF_nn : ∀ m, 0 ≤ F m := fun m ↦
        mul_nonneg (Int.cast_nonneg_iff.mpr (coeffC_pos_of_ono m).le) (pow_nonneg (by norm_num) m)
      have himg : ∑ j ∈ S, F (g j) = ∑ m ∈ S.image g, F m := by
        symm
        refine Finset.sum_image ?_
        intro a ha b hb hab
        have hai : a.1 ≤ i.1 + 1 := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
        have hbi : b.1 ≤ i.1 + 1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2
        ext
        dsimp [g] at hab
        omega
      have hsub_rng : S.image g ⊆ Finset.range (i.1 + 2) := by
        intro m hm
        rcases Finset.mem_image.mp hm with ⟨j, hj, rfl⟩
        have hji : j.1 ≤ i.1 + 1 := (Finset.mem_filter.mp hj).2
        rw [Finset.mem_range]
        dsimp [g]
        omega
      exact himg.trans_le (Finset.sum_le_sum_of_subset_of_nonneg hsub_rng fun m _ _ ↦ hF_nn m)
    have hsum_tsum : ∑ m ∈ Finset.range (i.1 + 2),
        (coeffC m : ℝ) * (11 / 50 : ℝ) ^ m ≤ Sval⁻¹ := by
      rw [← htsum_eq]
      refine hCsum.summable.sum_le_tsum (Finset.range (i.1 + 2)) fun m _ ↦ ?_
      exact mul_nonneg (Int.cast_nonneg_iff.mpr (coeffC_pos_of_ono m).le)
        (pow_nonneg (by norm_num) m)
    calc
      (hessenbergM h n *ᵥ w) i / w i
          ≤ C * (50 / 11 : ℝ) * ∑ m ∈ Finset.range (i.1 + 2),
              (coeffC m : ℝ) * (11 / 50 : ℝ) ^ m := hrow
      _ ≤ C * (50 / 11 : ℝ) * Sval⁻¹ := by
        exact mul_le_mul_of_nonneg_left hsum_tsum (mul_nonneg hC_pos.le (by norm_num))
      _ = ((11 / 50 : ℝ) * Sval)⁻¹ * C := by
        field_simp [hS_pos.ne']
      _ ≤ (97225 / 10000 : ℝ) * C := by
        exact mul_le_mul_of_nonneg_right hS_bound.le hC_pos.le
  have hdot_le : spectralRadiusM h n * (x ⬝ᵥ w) ≤ (97225 / 10000 : ℝ) * C * (x ⬝ᵥ w) := by
    calc
      spectralRadiusM h n * (x ⬝ᵥ w)
          = (x ᵥ* hessenbergM h n) ⬝ᵥ w := by rw [hxA', smul_dotProduct, smul_eq_mul]
      _ = x ⬝ᵥ (hessenbergM h n *ᵥ w) := (dotProduct_mulVec x (hessenbergM h n) w).symm
      _ ≤ ∑ i : Fin (n - 1), x i * ((97225 / 10000 : ℝ) * C * w i) :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hrow_all i) (hx i).le
      _ = (97225 / 10000 : ℝ) * C * (x ⬝ᵥ w) := by
          simp only [dotProduct, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
  exact le_of_mul_le_mul_right hdot_le hxw_pos

/-- If a normalized positive sequence $h$ is bounded above on $\{m \ge 1\}$, then the sequence
$(\rho_n^h)_{n \ge 2}$ converges to a finite limit $L \le 9.7225 \sup_{m \ge 1} h(m)$ (with
$0 < \rho_2^h < \rho_3^h < \cdots$ given by `spectralRadiusM_pos` and
`spectralRadiusM_strictMono`). -/
theorem tendsto_spectralRadiusM_of_bddAbove {h : ℕ → ℝ} (hh : IsNormalizedPosSeq h)
    (hbdd : BddAbove (Set.range fun m : ℕ ↦ h (m + 1))) :
    ∃ L : ℝ,
      Tendsto (fun n : ℕ ↦ spectralRadiusM h n) atTop (𝓝 L) ∧
      L ≤ (97225 / 10000 : ℝ) * (⨆ m : ℕ, h (m + 1)) := by
  let S : ℝ := ⨆ m : ℕ, h (m + 1)
  have hC : ∀ m ≥ 1, h m ≤ S := by
    intro m hm
    rw [show m = (m - 1) + 1 by omega]
    exact le_ciSup hbdd (m - 1)
  let f : ℕ → ℝ := fun k ↦ spectralRadiusM h (k + 2)
  have hf_mono : Monotone f := (spectralRadiusM_strictMono hh).monotone
  have hf_bdd : BddAbove (Set.range f) := by
    refine ⟨(97225 / 10000 : ℝ) * S, ?_⟩
    rintro y ⟨k, rfl⟩
    exact spectralRadiusM_le_of_forall_le hh hC (by omega : 2 ≤ k + 2)
  refine ⟨⨆ k : ℕ, f k, ?_, ?_⟩
  · exact (tendsto_add_atTop_iff_nat 2).mp (tendsto_atTop_ciSup hf_mono hf_bdd)
  · refine ciSup_le fun k ↦ ?_
    exact spectralRadiusM_le_of_forall_le hh hC (by omega : 2 ≤ k + 2)

end Papers.arxiv_2606_15394

end
