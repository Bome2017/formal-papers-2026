module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sofia de la Cerda, "A Characterization of
   the Cumulants as Continuous Moment-Based Statistics", arXiv:2606.29615,
   https://arxiv.org/abs/2606.29615. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Papers.arxiv_2606_29615.Linearization

import Mathlib.LinearAlgebra.LinearIndependent.Defs

/-!
# Section 6: Proof of the Main Characterization Theorem

This module formalizes Section 6 ("Proof of Theorem `\ref{main}`") and Theorem 1.1 of Sofia de
la Cerda's paper *A Characterization of the Cumulants as Continuous
Moment-Based Statistics* (`arXiv:2606.29615`) under standard Lean axioms:

1. **Triangular divisor-sum matrix and dual basis**: constructs the `n × n` matrix
   `cumulantLinearMatrix n` representing the stacking $(\overline{B}_1 \circ \varphi, \dots,
   \overline{B}_n \circ \varphi)$, proves lower triangularity, diagonal entries `(i + 1)!`,
   determinant `∏ i : Fin n, (i + 1)! > 0`, linear independence of `logBellCompPhiLinear n`, and
   unique expansion of every linear functional on `Fin n → ℝ` in the basis
   $(\overline{B}_\ell \circ \varphi)_{\ell \in [n]}$.
2. **Main characterization of cumulants (Theorem `\ref{main}`)**: proves that on any atomless
   standard Borel probability space `(Ω, P)`, every real statistic `F` on `L^n(P)` represented as
   `f(E[X], ..., E[X^n])` for a continuous `f : ℝ^n → ℝ` (or `ContinuousOn f (momentSet P n)`) and
   additive on independent `L^n(P)` sums is a unique linear combination of the cumulants
   `bellCumulant P 1, ..., bellCumulant P n`, equivalently `f` on `momentSet P n` is the same
   linear combination of logarithmic Bell polynomials. Both function-level (`MemLp X n P`) and
   Banach-space (`Lp ℝ n P`) formulations are proved.
3. **Intended-domain non-vacuity and sharpness witnesses**: verifies joint satisfiability and
   exact coefficient recovery on `(ℝ, gaussianReal 0 1)` at order `n = 3`, alongside sharpness of
   the additivity hypothesis via `Var[X]^2`.

## Main declarations

- `Papers.arxiv_2606_29615.cumulantLinearMatrix`, `mulVec_cumulantLinearMatrix`,
  `isLowerTriangular_cumulantLinearMatrix`, `cumulantLinearMatrix_diag`,
  `det_cumulantLinearMatrix`, `det_cumulantLinearMatrix_pos`, `isUnit_cumulantLinearMatrix`,
  `linearIndependent_logBellCompPhiLinear`,
  `existsUnique_linearCombination_logBellCompPhiLinear`, `span_logBellCompPhiLinear_eq_top`.
- `Papers.arxiv_2606_29615.eq_linearCombination_bellCumulant_iff_eqOn_momentSet`,
  `existsUnique_linearCombination_logarithmicBellPoly_of_hurwitzMul_additive`,
  `existsUnique_linearCombination_bellCumulant_of_continuousOn`,
  `exists_linearCombination_bellCumulant`, `existsUnique_linearCombination_bellCumulant`,
  `lpMomentTuple`, `lpBellCumulant`, `exists_linearCombination_lpBellCumulant`,
  `existsUnique_linearCombination_lpBellCumulant`.
- `Papers.arxiv_2606_29615.exists_main_theorem_witness`.

## Source correspondence

- `main.tex` (`arXiv:2606.29615`, Theorem 1.1 lines 109–111 and
  Section 6 lines 281–290).

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix NNReal Topology

namespace Papers.arxiv_2606_29615

section TriangularBasis

/-- The `n × n` matrix representing the linear stacking
$(\overline{B}_1 \circ \varphi, \dots, \overline{B}_n \circ \varphi)$ via `\eqref{cumulantlinear}`:
entry `(i, j)` equals `i! * (-1)^((i + 1) / (j + 1) + 1) * (j + 1)` when `(j + 1) ∣ (i + 1)` and
`0` otherwise. -/
def cumulantLinearMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if (j.1 + 1) ∣ (i.1 + 1) then
      (i.1.factorial : ℝ) * (-1 : ℝ) ^ ((i.1 + 1) / (j.1 + 1) + 1) * ((j.1 + 1 : ℕ) : ℝ)
    else 0

/-- Definitional unfolding of `cumulantLinearMatrix`. -/
theorem cumulantLinearMatrix_def (n : ℕ) :
    cumulantLinearMatrix n = Matrix.of fun i j : Fin n ↦
      if (j.1 + 1) ∣ (i.1 + 1) then
        (i.1.factorial : ℝ) * (-1 : ℝ) ^ ((i.1 + 1) / (j.1 + 1) + 1) * ((j.1 + 1 : ℕ) : ℝ)
      else 0 := by
  rfl

/-- Entrywise evaluation of `cumulantLinearMatrix`. -/
@[simp, grind =]
theorem cumulantLinearMatrix_apply (n : ℕ) (i j : Fin n) :
    cumulantLinearMatrix n i j =
      if (j.1 + 1) ∣ (i.1 + 1) then
        (i.1.factorial : ℝ) * (-1 : ℝ) ^ ((i.1 + 1) / (j.1 + 1) + 1) * ((j.1 + 1 : ℕ) : ℝ)
      else 0 := by
  rfl

/-- Matrix-vector evaluation of `cumulantLinearMatrix`: the `i`-th coordinate of
`cumulantLinearMatrix n *ᵥ x` equals `logBellCompPhiLinear n i x`. -/
theorem mulVec_cumulantLinearMatrix (n : ℕ) (x : Fin n → ℝ) (i : Fin n) :
    (cumulantLinearMatrix n *ᵥ x) i = logBellCompPhiLinear n i x := by
  have h1 : 1 ≤ i.1 + 1 := by omega
  have hi : i.1 + 1 ≤ n := i.isLt
  rw [logBellCompPhiLinear_apply, logarithmicBellPoly_extendSeq_phi h1 hi x,
    Nat.add_sub_cancel, Finset.mul_sum, Matrix.mulVec, dotProduct]
  simp only [cumulantLinearMatrix_apply]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n ↦ (j.1 + 1) ∣ (i.1 + 1))]
  have hzero :
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ ¬ (j.1 + 1) ∣ (i.1 + 1)),
        (if (j.1 + 1) ∣ (i.1 + 1) then
          (i.1.factorial : ℝ) * (-1 : ℝ) ^ ((i.1 + 1) / (j.1 + 1) + 1) * ((j.1 + 1 : ℕ) : ℝ)
        else 0) * x j = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hndvd : ¬ (j.1 + 1) ∣ (i.1 + 1) := (Finset.mem_filter.mp hj).2
    rw [ite_eq_right hndvd, zero_mul]
  rw [hzero, add_zero]
  refine Finset.sum_bij (fun j _ ↦ j.1 + 1) ?_ ?_ ?_ ?_
  · intro j hj
    exact Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hj).2, Nat.succ_ne_zero i.1⟩
  · intro j₁ _ j₂ _ heq
    exact Fin.ext (Nat.succ.inj heq)
  · intro d hd
    have hdvd : d ∣ i.1 + 1 := (Nat.mem_divisors.mp hd).1
    have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hdvd (Nat.succ_pos i.1)
    have hd_le : d ≤ n := (Nat.le_of_dvd (Nat.succ_pos i.1) hdvd).trans i.isLt
    refine ⟨⟨d - 1, by omega⟩, ?_, by dsimp; omega⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    dsimp only
    rwa [show d - 1 + 1 = d by omega]
  · intro j hj
    have hdvd : (j.1 + 1) ∣ (i.1 + 1) := (Finset.mem_filter.mp hj).2
    rw [ite_eq_left hdvd, extendSeq_apply]
    ring

/-- `cumulantLinearMatrix n` is lower triangular (`cumulantLinearMatrix n i j = 0` for `i < j`).
-/
theorem isLowerTriangular_cumulantLinearMatrix (n : ℕ) :
    (cumulantLinearMatrix n).IsLowerTriangular := by
  intro i j hij
  have hlt : i.1 < j.1 := Fin.lt_def.mp hij
  rw [cumulantLinearMatrix_apply,
    ite_eq_right (Nat.not_dvd_of_pos_of_lt (Nat.succ_pos i.1) (by omega))]

/-- Every diagonal entry of `cumulantLinearMatrix n` equals `(i + 1)!`. -/
theorem cumulantLinearMatrix_diag (n : ℕ) (i : Fin n) :
    cumulantLinearMatrix n i i = ((i.1 + 1).factorial : ℝ) := by
  rw [cumulantLinearMatrix_apply, ite_eq_left (dvd_refl _), Nat.div_self (Nat.succ_pos i.1)]
  have hpow : (-1 : ℝ) ^ (1 + 1) = 1 := by norm_num
  rw [hpow, mul_one, mul_comm, ← Nat.cast_mul, ← Nat.factorial_succ]

/-- Exact determinant of `cumulantLinearMatrix n`:
$\det(\mathrm{cumulantLinearMatrix}\,n) = \prod_{i=0}^{n-1} ((i + 1)!) > 0$. -/
theorem det_cumulantLinearMatrix (n : ℕ) :
    (cumulantLinearMatrix n).det = ∏ i : Fin n, ((i.1 + 1).factorial : ℝ) := by
  rw [Matrix.det_of_isLowerTriangular (cumulantLinearMatrix n)
    (isLowerTriangular_cumulantLinearMatrix n)]
  exact Finset.prod_congr rfl fun i _ ↦ cumulantLinearMatrix_diag n i

/-- Strict positivity of the determinant of `cumulantLinearMatrix n`. -/
theorem det_cumulantLinearMatrix_pos (n : ℕ) : 0 < (cumulantLinearMatrix n).det := by
  rw [det_cumulantLinearMatrix]
  exact Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos (i.1 + 1))

/-- `cumulantLinearMatrix n` is invertible over `ℝ`. -/
theorem isUnit_cumulantLinearMatrix (n : ℕ) : IsUnit (cumulantLinearMatrix n) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr (det_cumulantLinearMatrix_pos n).ne'.isUnit

private lemma dotProduct_cumulantLinearMatrix_mulVec (n : ℕ) (c x : Fin n → ℝ) :
    ∑ i : Fin n, c i * logBellCompPhiLinear n i x =
      ((cumulantLinearMatrix n)ᵀ *ᵥ c) ⬝ᵥ x := by
  have hlhs : ∑ i : Fin n, c i * logBellCompPhiLinear n i x =
      c ⬝ᵥ (cumulantLinearMatrix n *ᵥ x) := by
    simp only [dotProduct, mulVec_cumulantLinearMatrix]
  have hvec : c ᵥ* cumulantLinearMatrix n = (cumulantLinearMatrix n)ᵀ *ᵥ c := by
    ext j
    simp only [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [hlhs, Matrix.dotProduct_mulVec, hvec]

/-- **Linear independence of $(\overline{B}_\ell \circ \varphi)_{\ell \in [n]}$** (Section 6,
line 284). -/
theorem linearIndependent_logBellCompPhiLinear (n : ℕ) :
    LinearIndependent ℝ (logBellCompPhiLinear n) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hzero_vec : (cumulantLinearMatrix n)ᵀ *ᵥ c = 0 := by
    ext j
    have hj := LinearMap.congr_fun hc (Pi.single j 1)
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply] at hj
    rw [dotProduct_cumulantLinearMatrix_mulVec, dotProduct, Finset.sum_eq_single j] at hj
    · simpa using hj
    · intro k _ hkj
      rw [Pi.single_eq_of_ne hkj, mul_zero]
    · intro hnot
      exact absurd (Finset.mem_univ j) hnot
  have hdetT : IsUnit (cumulantLinearMatrix n)ᵀ.det := by
    rw [Matrix.det_transpose]
    exact (det_cumulantLinearMatrix_pos n).ne'.isUnit
  have hc0 : c = 0 := calc
    c = (1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ c := (Matrix.one_mulVec c).symm
    _ = ((cumulantLinearMatrix n)ᵀ⁻¹ * (cumulantLinearMatrix n)ᵀ) *ᵥ c := by
        rw [Matrix.nonsing_inv_mul _ hdetT]
    _ = (cumulantLinearMatrix n)ᵀ⁻¹ *ᵥ ((cumulantLinearMatrix n)ᵀ *ᵥ c) :=
        (Matrix.mulVec_mulVec _ _ _).symm
    _ = 0 := by rw [hzero_vec, Matrix.mulVec_zero]
  intro i
  simp [hc0]

/-- **Unique dual basis expansion** (Section 6, lines 284–285): every linear functional
`L : (Fin n → ℝ) →ₗ[ℝ] ℝ` is a unique linear combination of
`logBellCompPhiLinear n 0, ..., logBellCompPhiLinear n (n - 1)`. -/
theorem existsUnique_linearCombination_logBellCompPhiLinear (n : ℕ)
    (L : (Fin n → ℝ) →ₗ[ℝ] ℝ) :
    ∃! c : Fin n → ℝ, L = ∑ i : Fin n, c i • logBellCompPhiLinear n i := by
  let b : Fin n → ℝ := fun j ↦ L (Pi.single j 1)
  let c : Fin n → ℝ := (cumulantLinearMatrix n)ᵀ⁻¹ *ᵥ b
  have hdetT : IsUnit (cumulantLinearMatrix n)ᵀ.det := by
    rw [Matrix.det_transpose]
    exact (det_cumulantLinearMatrix_pos n).ne'.isUnit
  have hTc : (cumulantLinearMatrix n)ᵀ *ᵥ c = b := by
    dsimp only [c]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdetT, Matrix.one_mulVec]
  have hL_eq : L = ∑ i : Fin n, c i • logBellCompPhiLinear n i := by
    refine LinearMap.ext fun x ↦ ?_
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [dotProduct_cumulantLinearMatrix_mulVec, hTc]
    have hx : x = ∑ j : Fin n, x j • Pi.single j (1 : ℝ) := by
      ext k
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hx]
    rw [map_sum]
    simp only [map_smul, smul_eq_mul, dotProduct, b]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  refine ⟨c, hL_eq, fun c' hc' ↦ ?_⟩
  have hdiff : ∑ i : Fin n, (c' i - c i) • logBellCompPhiLinear n i = 0 := by
    simp_rw [sub_smul, Finset.sum_sub_distrib, ← hc', ← hL_eq, sub_self]
  ext i
  exact sub_eq_zero.mp
    (Fintype.linearIndependent_iff.mp (linearIndependent_logBellCompPhiLinear n) _ hdiff i)

/-- **Spanning of the dual space** (Section 6, line 284): the linear functionals
`logBellCompPhiLinear n i` span `(Fin n → ℝ) →ₗ[ℝ] ℝ`. -/
theorem span_logBellCompPhiLinear_eq_top (n : ℕ) :
    Submodule.span ℝ (Set.range (logBellCompPhiLinear n)) = ⊤ := by
  rw [eq_top_iff]
  intro L _
  obtain ⟨c, rfl, _⟩ := existsUnique_linearCombination_logBellCompPhiLinear n L
  exact Submodule.sum_mem _ fun i _ ↦
    Submodule.smul_mem _ (c i) (Submodule.subset_span ⟨i, rfl⟩)

end TriangularBasis

section MainCharacterization

/-- Equivalence of the two conclusions in Theorem `\ref{main}`: for `F` factoring through `f` via
`momentTuple P n`, `F` equals `∑ i, c i * bellCumulant P (i + 1)` on `L^n(P)` if and only if `f`
equals `∑ i, c i * logarithmicBellPoly (i + 1)` on `momentSet P n`. -/
theorem eq_linearCombination_bellCumulant_iff_eqOn_momentSet {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} {F : (Ω → ℝ) → ℝ} {f : (Fin n → ℝ) → ℝ}
    (hF : ∀ X : Ω → ℝ, MemLp X n P → F X = f (momentTuple P n X)) (c : Fin n → ℝ) :
    (∀ X : Ω → ℝ, MemLp X n P → F X = ∑ i : Fin n, c i * bellCumulant P (i.1 + 1) X) ↔
      (∀ u ∈ momentSet P n,
        f u = ∑ i : Fin n, c i * Combinatorics.logarithmicBellPoly (i.1 + 1) (extendSeq u)) := by
  constructor
  · intro hFX u hu
    obtain ⟨X, hX, rfl⟩ := mem_momentSet_iff.mp hu
    rw [← hF X hX, hFX X hX]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [bellCumulant_eq_logarithmicBellPoly_momentTuple P i.isLt X]
  · intro hfu X hX
    rw [hF X hX, hfu _ (mem_momentSet_momentTuple hX)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← bellCumulant_eq_logarithmicBellPoly_momentTuple P i.isLt X]

/-- Algebraic/topological characterization on `momentSet P n`: any function continuous on
`momentSet P n` and Hurwitz-additive on `momentSet P n` is a unique linear combination of
logarithmic Bell polynomials on `momentSet P n`. -/
theorem existsUnique_linearCombination_logarithmicBellPoly_of_hurwitzMul_additive
    {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] [NullSingletonClass P] {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf_cont : ContinuousOn f (momentSet P n))
    (hf_add : ∀ u ∈ momentSet P n, ∀ v ∈ momentSet P n, f (hurwitzMul u v) = f u + f v) :
    ∃! c : Fin n → ℝ, ∀ u ∈ momentSet P n,
      f u = ∑ i : Fin n, c i * Combinatorics.logarithmicBellPoly (i.1 + 1) (extendSeq u) := by
  obtain ⟨L, hL_on, hL_uniq⟩ :=
    existsUnique_linearMap_comp_phi_of_hurwitzMul_additive P hf_cont hf_add
  obtain ⟨c, hLc, hc_uniq⟩ := existsUnique_linearCombination_logBellCompPhiLinear n L
  refine ⟨c, ?_, ?_⟩
  · intro u hu
    have hx_mem : phiInv n u ∈ phi n ⁻¹' momentSet P n := by
      simp only [Set.mem_preimage, phi_phiInv]
      exact hu
    have hLu := hL_on (phiInv n u) hx_mem
    rw [phi_phiInv] at hLu
    rw [← hLu, hLc]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, logBellCompPhiLinear_apply,
      phi_phiInv]
  · intro c' hc'
    let L' : (Fin n → ℝ) →ₗ[ℝ] ℝ := ∑ i : Fin n, c' i • logBellCompPhiLinear n i
    have hL'_on : ∀ x ∈ phi n ⁻¹' momentSet P n, L' x = f (phi n x) := by
      intro x hx
      simp only [L', LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
        logBellCompPhiLinear_apply]
      exact (hc' (phi n x) hx).symm
    have hL'_eq : L' = L := hL_uniq L' hL'_on
    exact hc_uniq c' hL'_eq.symm

/-- Strengthened `ContinuousOn` and `∃!` form of Theorem `\ref{main}`: if `f` is continuous on
`momentSet P n` and `F(X) = f(E[X], ..., E[X^n])` is additive for independent `L^n(P)` random
variables on an atomless standard Borel probability space, then there exists a unique `c : Fin n →
ℝ` expressing `F` as `∑ i, c i * bellCumulant P (i + 1)` on `L^n(P)` (and `f` as `∑ i, c i *
logarithmicBellPoly (i + 1)` on `momentSet P n`). -/
theorem existsUnique_linearCombination_bellCumulant_of_continuousOn
    {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] [NullSingletonClass P] {n : ℕ}
    {F : (Ω → ℝ) → ℝ} {f : (Fin n → ℝ) → ℝ}
    (hf_cont : ContinuousOn f (momentSet P n))
    (hF : ∀ X : Ω → ℝ, MemLp X n P → F X = f (momentTuple P n X))
    (hF_add : ∀ X Y : Ω → ℝ, MemLp X n P → MemLp Y n P → IndepFun X Y P →
      F (X + Y) = F X + F Y) :
    ∃! c : Fin n → ℝ,
      (∀ X : Ω → ℝ, MemLp X n P → F X = ∑ i : Fin n, c i * bellCumulant P (i.1 + 1) X) ∧
      (∀ u ∈ momentSet P n,
        f u = ∑ i : Fin n, c i * Combinatorics.logarithmicBellPoly (i.1 + 1) (extendSeq u)) := by
  have hf_hurwitz : ∀ u ∈ momentSet P n, ∀ v ∈ momentSet P n, f (hurwitzMul u v) = f u + f v := by
    refine (indepFun_additive_iff_hurwitzMul_additive P n f).mp ?_
    intro X Y hX hY hXY
    rw [← hF (X + Y) (hX.add hY), ← hF X hX, ← hF Y hY]
    exact hF_add X Y hX hY hXY
  obtain ⟨c, hc, hc_uniq⟩ :=
    existsUnique_linearCombination_logarithmicBellPoly_of_hurwitzMul_additive P hf_cont hf_hurwitz
  refine ⟨c, ⟨(eq_linearCombination_bellCumulant_iff_eqOn_momentSet hF c).mpr hc, hc⟩, ?_⟩
  rintro c' ⟨_, hc'⟩
  exact hc_uniq c' hc'

/-- **Theorem 1.1 (`\label{main}`, Main Characterization of the Cumulants)**:
let `(Ω, P)` be an atomless standard Borel probability space, `f : (Fin n → ℝ) → ℝ` a continuous
function, and `F` a real statistic on `L^n(P)` satisfying `F(X) = f(E[X], ..., E[X^n])` for all
`X ∈ L^n(P)` and `F(X + Y) = F(X) + F(Y)` for all independent `X, Y ∈ L^n(P)`. Then `F` is a
linear combination of the cumulants `bellCumulant P 1, ..., bellCumulant P n`, and `f` on
`momentSet P n` is the same linear combination of logarithmic Bell polynomials. -/
theorem exists_linearCombination_bellCumulant
    {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] [NullSingletonClass P] {n : ℕ}
    {F : (Ω → ℝ) → ℝ} {f : (Fin n → ℝ) → ℝ}
    (hf_cont : Continuous f)
    (hF : ∀ X : Ω → ℝ, MemLp X n P → F X = f (momentTuple P n X))
    (hF_add : ∀ X Y : Ω → ℝ, MemLp X n P → MemLp Y n P → IndepFun X Y P →
      F (X + Y) = F X + F Y) :
    ∃ c : Fin n → ℝ,
      (∀ X : Ω → ℝ, MemLp X n P → F X = ∑ i : Fin n, c i * bellCumulant P (i.1 + 1) X) ∧
      (∀ u ∈ momentSet P n,
        f u = ∑ i : Fin n, c i * Combinatorics.logarithmicBellPoly (i.1 + 1) (extendSeq u)) :=
  (existsUnique_linearCombination_bellCumulant_of_continuousOn P hf_cont.continuousOn hF
    hF_add).exists

/-- Uniqueness refinement of `exists_linearCombination_bellCumulant` (`∃! c : Fin n → ℝ`). -/
theorem existsUnique_linearCombination_bellCumulant
    {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] [NullSingletonClass P] {n : ℕ}
    {F : (Ω → ℝ) → ℝ} {f : (Fin n → ℝ) → ℝ}
    (hf_cont : Continuous f)
    (hF : ∀ X : Ω → ℝ, MemLp X n P → F X = f (momentTuple P n X))
    (hF_add : ∀ X Y : Ω → ℝ, MemLp X n P → MemLp Y n P → IndepFun X Y P →
      F (X + Y) = F X + F Y) :
    ∃! c : Fin n → ℝ,
      (∀ X : Ω → ℝ, MemLp X n P → F X = ∑ i : Fin n, c i * bellCumulant P (i.1 + 1) X) ∧
      (∀ u ∈ momentSet P n,
        f u = ∑ i : Fin n, c i * Combinatorics.logarithmicBellPoly (i.1 + 1) (extendSeq u)) :=
  existsUnique_linearCombination_bellCumulant_of_continuousOn P hf_cont.continuousOn hF hF_add

/-- Truncated moment tuple on the Banach/metric space `Lp ℝ n P` of equivalence classes of
`L^n(P)` random variables. -/
noncomputable def lpMomentTuple {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (n : ℕ)
    (X : Lp ℝ n P) : Fin n → ℝ :=
  momentTuple P n X

/-- Definitional unfolding of `lpMomentTuple`. -/
theorem lpMomentTuple_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (n : ℕ)
    (X : Lp ℝ n P) :
    lpMomentTuple P n X = momentTuple P n X := by
  rfl

/-- `lpMomentTuple` on `hX.toLp X` agrees with `momentTuple P n X`. -/
@[simp]
theorem lpMomentTuple_toLp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
    {X : Ω → ℝ} (hX : MemLp X n P) :
    lpMomentTuple P n (hX.toLp X) = momentTuple P n X :=
  momentTuple_congr_ae (MemLp.coeFn_toLp hX) n

/-- The `k`-th moment-based cumulant on `Lp ℝ n P`. -/
noncomputable def lpBellCumulant {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (n k : ℕ)
    (X : Lp ℝ n P) : ℝ :=
  bellCumulant P k X

/-- Definitional unfolding of `lpBellCumulant`. -/
theorem lpBellCumulant_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (n k : ℕ)
    (X : Lp ℝ n P) :
    lpBellCumulant P n k X = bellCumulant P k X := by
  rfl

/-- `lpBellCumulant` on `hX.toLp X` agrees with `bellCumulant P k X`. -/
@[simp]
theorem lpBellCumulant_toLp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n k : ℕ}
    {X : Ω → ℝ} (hX : MemLp X n P) :
    lpBellCumulant P n k (hX.toLp X) = bellCumulant P k X :=
  bellCumulant_congr_ae (MemLp.coeFn_toLp hX) k

/-- **Theorem 1.1 (`\label{main}`, `Lp ℝ n P` formulation with uniqueness)**:
characterization of continuous moment-based additive functionals `F : Lp ℝ n P → ℝ`. -/
theorem existsUnique_linearCombination_lpBellCumulant
    {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] [NullSingletonClass P] {n : ℕ}
    {F : Lp ℝ n P → ℝ} {f : (Fin n → ℝ) → ℝ}
    (hf_cont : Continuous f)
    (hF : ∀ X : Lp ℝ n P, F X = f (lpMomentTuple P n X))
    (hF_add : ∀ X Y : Lp ℝ n P, IndepFun (X : Ω → ℝ) (Y : Ω → ℝ) P →
      F (X + Y) = F X + F Y) :
    ∃! c : Fin n → ℝ,
      (∀ X : Lp ℝ n P, F X = ∑ i : Fin n, c i * lpBellCumulant P n (i.1 + 1) X) ∧
      (∀ u ∈ momentSet P n,
        f u = ∑ i : Fin n, c i * Combinatorics.logarithmicBellPoly (i.1 + 1) (extendSeq u)) := by
  let F_fn : (Ω → ℝ) → ℝ := fun X ↦ f (momentTuple P n X)
  have hF_fn_add : ∀ X Y : Ω → ℝ, MemLp X n P → MemLp Y n P → IndepFun X Y P →
      F_fn (X + Y) = F_fn X + F_fn Y := by
    intro X Y hX hY hXY
    have hind_lp : IndepFun (hX.toLp X : Ω → ℝ) (hY.toLp Y : Ω → ℝ) P :=
      hXY.congr (MemLp.coeFn_toLp hX).symm (MemLp.coeFn_toLp hY).symm
    have hsum_ae : ((hX.toLp X + hY.toLp Y : Lp ℝ n P) : Ω → ℝ) =ᵐ[P] X + Y :=
      (Lp.coeFn_add (hX.toLp X) (hY.toLp Y)).trans
        ((MemLp.coeFn_toLp hX).add (MemLp.coeFn_toLp hY))
    have hsum_eq : F (hX.toLp X + hY.toLp Y) = F_fn (X + Y) := by
      rw [hF, lpMomentTuple_def, momentTuple_congr_ae hsum_ae n]
    have hX_eq : F (hX.toLp X) = F_fn X := by rw [hF, lpMomentTuple_toLp]
    have hY_eq : F (hY.toLp Y) = F_fn Y := by rw [hF, lpMomentTuple_toLp]
    rw [← hsum_eq, ← hX_eq, ← hY_eq]
    exact hF_add (hX.toLp X) (hY.toLp Y) hind_lp
  obtain ⟨c, ⟨hc_fn, hc_mom⟩, hc_uniq⟩ :=
    existsUnique_linearCombination_bellCumulant P hf_cont (fun _ _ ↦ rfl) hF_fn_add
  refine ⟨c, ⟨fun X ↦ ?_, hc_mom⟩, ?_⟩
  · rw [hF X, lpMomentTuple_def, hc_fn (X : Ω → ℝ) (Lp.memLp X)]
    rfl
  · rintro c' ⟨_, hc'_mom⟩
    exact hc_uniq c' ⟨(eq_linearCombination_bellCumulant_iff_eqOn_momentSet (fun _ _ ↦ rfl)
      c').mpr hc'_mom, hc'_mom⟩

/-- **Theorem 1.1 (`\label{main}`, `Lp ℝ n P` existence form)**: every continuous moment-based
additive statistic `F : Lp ℝ n P → ℝ` on an atomless standard Borel probability space is a linear
combination of cumulants of order at most `n`. -/
theorem exists_linearCombination_lpBellCumulant
    {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] [NullSingletonClass P] {n : ℕ}
    {F : Lp ℝ n P → ℝ} {f : (Fin n → ℝ) → ℝ}
    (hf_cont : Continuous f)
    (hF : ∀ X : Lp ℝ n P, F X = f (lpMomentTuple P n X))
    (hF_add : ∀ X Y : Lp ℝ n P, IndepFun (X : Ω → ℝ) (Y : Ω → ℝ) P →
      F (X + Y) = F X + F Y) :
    ∃ c : Fin n → ℝ,
      (∀ X : Lp ℝ n P, F X = ∑ i : Fin n, c i * lpBellCumulant P n (i.1 + 1) X) ∧
      (∀ u ∈ momentSet P n,
        f u = ∑ i : Fin n, c i * Combinatorics.logarithmicBellPoly (i.1 + 1) (extendSeq u)) :=
  (existsUnique_linearCombination_lpBellCumulant P hf_cont hF hF_add).exists

end MainCharacterization

section NonVacuityAndSharpness

/-- **Intended-domain non-vacuity and sharpness witness**:
1. On the standard Gaussian probability space `(ℝ, gaussianReal 0 1)` at order `n = 3`, all
   typeclass and explicit hypotheses of Theorem `\ref{main}` hold jointly for the cubic
   moment-based statistic `F(X) = 2 \kappa_1(X) - 5 \kappa_2(X) + 7 \kappa_3(X)`, and
   `existsUnique_linearCombination_bellCumulant` uniquely recovers the coefficient tuple
   `![2, -5, 7]`.
2. Sharpness of additivity: on `(ℝ, gaussianReal 0 1)` at order `n = 2`, the continuous
   moment-based statistic `F_{\mathrm{sq}}(X) = (E[X^2] - E[X]^2)^2` fails independent-sum
   additivity and is not equal to any linear combination of `\kappa_1` and `\kappa_2`. -/
theorem exists_main_theorem_witness :
    let P : Measure ℝ := gaussianReal 0 1
    let f : (Fin 3 → ℝ) → ℝ := fun u ↦
      2 * u 0 - 5 * (u 1 - u 0 ^ 2) + 7 * (u 2 - 3 * u 0 * u 1 + 2 * u 0 ^ 3)
    let F : (ℝ → ℝ) → ℝ := fun X ↦ f (momentTuple P 3 X)
    let fSq : (Fin 2 → ℝ) → ℝ := fun u ↦ (u 1 - u 0 ^ 2) ^ 2
    let FSq : (ℝ → ℝ) → ℝ := fun X ↦ fSq (momentTuple P 2 X)
    NullSingletonClass P ∧
      Continuous f ∧
      (∀ X Y : ℝ → ℝ, MemLp X 3 P → MemLp Y 3 P → IndepFun X Y P → F (X + Y) = F X + F Y) ∧
      (∃! c : Fin 3 → ℝ,
        (∀ X : ℝ → ℝ, MemLp X 3 P → F X = ∑ i : Fin 3, c i * bellCumulant P (i.1 + 1) X) ∧
        (∀ u ∈ momentSet P 3,
          f u = ∑ i : Fin 3, c i * Combinatorics.logarithmicBellPoly (i.1 + 1) (extendSeq u))) ∧
      (∀ c : Fin 3 → ℝ,
        (∀ X : ℝ → ℝ, MemLp X 3 P → F X = ∑ i : Fin 3, c i * bellCumulant P (i.1 + 1) X) →
          c = ![2, -5, 7]) ∧
      Continuous fSq ∧
      ¬ (∀ X Y : ℝ → ℝ, MemLp X 2 P → MemLp Y 2 P → IndepFun X Y P →
        FSq (X + Y) = FSq X + FSq Y) ∧
      ¬ (∃ c : Fin 2 → ℝ, ∀ X : ℝ → ℝ, MemLp X 2 P →
        FSq X = ∑ i : Fin 2, c i * bellCumulant P (i.1 + 1) X) := by
  dsimp only
  set P : Measure ℝ := gaussianReal 0 1
  have hno_atoms : NullSingletonClass P := nullSingletonClass_gaussianReal one_ne_zero
  let f : (Fin 3 → ℝ) → ℝ := fun u ↦
    2 * u 0 - 5 * (u 1 - u 0 ^ 2) + 7 * (u 2 - 3 * u 0 * u 1 + 2 * u 0 ^ 3)
  let F : (ℝ → ℝ) → ℝ := fun X ↦ f (momentTuple P 3 X)
  let fSq : (Fin 2 → ℝ) → ℝ := fun u ↦ (u 1 - u 0 ^ 2) ^ 2
  let FSq : (ℝ → ℝ) → ℝ := fun X ↦ fSq (momentTuple P 2 X)
  have hf_cont : Continuous f := by fun_prop
  have hF_cum : ∀ X : ℝ → ℝ, F X =
      ∑ i : Fin 3, (![2, -5, 7] : Fin 3 → ℝ) i * bellCumulant P (i.1 + 1) X := by
    intro X
    rw [Fin.sum_univ_three]
    simp only [F, f, momentTuple_apply, Fin.val_zero, Fin.val_one, Fin.val_two, zero_add,
      Nat.reduceAdd, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, bellCumulant_one, bellCumulant_two, bellCumulant_three]
    ring
  have hF_add : ∀ X Y : ℝ → ℝ, MemLp X 3 P → MemLp Y 3 P → IndepFun X Y P →
      F (X + Y) = F X + F Y := by
    intro X Y hX hY hXY
    rw [hF_cum (X + Y), hF_cum X, hF_cum Y, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [bellCumulant_add_of_indepFun hX hY hXY i.isLt, mul_add]
  have hexuniq := existsUnique_linearCombination_bellCumulant P hf_cont (fun _ _ ↦ rfl) hF_add
  have htarget_mom : ∀ u ∈ momentSet P 3,
      f u = ∑ i : Fin 3, (![2, -5, 7] : Fin 3 → ℝ) i *
        Combinatorics.logarithmicBellPoly (i.1 + 1) (extendSeq u) :=
    (eq_linearCombination_bellCumulant_iff_eqOn_momentSet (P := P) (n := 3) (F := F) (f := f)
      (fun _ _ ↦ rfl) ![2, -5, 7]).mp (fun X _ ↦ hF_cum X)
  have hc_recover : ∀ c : Fin 3 → ℝ,
      (∀ X : ℝ → ℝ, MemLp X 3 P → F X = ∑ i : Fin 3, c i * bellCumulant P (i.1 + 1) X) →
        c = ![2, -5, 7] := by
    intro c hc
    have hc_mom := (eq_linearCombination_bellCumulant_iff_eqOn_momentSet (P := P) (n := 3)
      (F := F) (f := f) (fun _ _ ↦ rfl) c).mp hc
    exact hexuniq.unique ⟨hc, hc_mom⟩ ⟨fun X _ ↦ hF_cum X, htarget_mom⟩
  have hfSq_cont : Continuous fSq := by fun_prop
  have hnot_add : ¬ (∀ X Y : ℝ → ℝ, MemLp X 2 P → MemLp Y 2 P → IndepFun X Y P →
      FSq (X + Y) = FSq X + FSq Y) := by
    intro hadd
    have hu1 : (![(0 : ℝ), 1] : Fin 2 → ℝ) ∈ momentSet P 2 := by
      rw [mem_momentSet_two_iff P]
      norm_num
    obtain ⟨X, Y, hX, hY, hXY, hXu, hYu⟩ :=
      exists_indepFun_memLp_of_mem_momentSet P hu1 hu1
    have hbad := hadd X Y hX hY hXY
    have he1 : extendSeq (![(0 : ℝ), 1] : Fin 2 → ℝ) 1 = 0 := by
      simpa using extendSeq_apply (![(0 : ℝ), 1] : Fin 2 → ℝ) 0
    have he2 : extendSeq (![(0 : ℝ), 1] : Fin 2 → ℝ) 2 = 1 := by
      simpa using extendSeq_apply (![(0 : ℝ), 1] : Fin 2 → ℝ) 1
    have hsum : momentTuple P 2 (X + Y) = ![(0 : ℝ), 2] := by
      rw [momentTuple_add_of_indepFun hX hY hXY, hXu, hYu]
      ext i
      fin_cases i
      · rw [hurwitzMul_apply]
        change Combinatorics.hurwitzProd _ _ 1 = 0
        rw [Combinatorics.hurwitzProd_succ, Finset.sum_range_succ, Finset.sum_range_one]
        norm_num [Nat.choose, he1]
      · rw [hurwitzMul_apply]
        change Combinatorics.hurwitzProd _ _ 2 = 2
        rw [Combinatorics.hurwitzProd_succ, Finset.sum_range_succ, Finset.sum_range_succ,
          Finset.sum_range_one]
        norm_num [Nat.choose, he1, he2]
    dsimp only [FSq, fSq] at hbad
    rw [hsum, hXu, hYu] at hbad
    norm_num at hbad
  have hnot_lin : ¬ (∃ c : Fin 2 → ℝ, ∀ X : ℝ → ℝ, MemLp X 2 P →
      FSq X = ∑ i : Fin 2, c i * bellCumulant P (i.1 + 1) X) := by
    rintro ⟨c, hc⟩
    apply hnot_add
    intro X Y hX hY hXY
    rw [hc (X + Y) (hX.add hY), hc X hX, hc Y hY, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [bellCumulant_add_of_indepFun hX hY hXY i.isLt, mul_add]
  exact ⟨hno_atoms, hf_cont, hF_add, hexuniq, hc_recover, hfSq_cont, hnot_add, hnot_lin⟩

end NonVacuityAndSharpness

end Papers.arxiv_2606_29615
