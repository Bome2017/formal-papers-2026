module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alvan Arulandu, "Resolving the Edge of a
   Quantum Pyramid", arXiv:2606.14698 (v1), https://arxiv.org/abs/2606.14698. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_14698.FlatMain
public import Papers.arxiv_2606_14698.ObtuseInfo
public import Papers.arxiv_2606_14698.PyramidDuality

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Gram SRM Identity, Flat Accessible Information (Corollary 8), and Table 1 Summary

Completes the formalization of `arXiv:2606.14698v1` (*Resolving the Edge of a Quantum Pyramid* by
Alvan Arulandu) under standard Lean axioms, establishing:

1. Gram-matrix formulation of the square-root measurement (SRM) identity
   $\ket{e_j} = \sum_{k=1}^m (G^{-1/2})_{kj} \ket{\psi_k}$ (`main.tex:151-155`).
2. **Corollary 8** (`main.tex:269-287`): optimal POVM (`flatPairDiffPOVM m` for $3 \le m \le 6$
   and SRM `obtusePOVM m 1` for $m \ge 7$) and exact accessible information `flatAccessibleInfo m`
   for all flat pyramids ($m \ge 2$), the $t^*_F(m) = \infty$ POVM and mutual-information limits,
   and strict suboptimality of SRM for $3 \le m \le 6$.
3. **Table 1 & Joint Non-Vacuity** (`main.tex:58-98`): unified five-regime summary and concrete
   non-vacuity witnesses on `EuclideanSpace ℂ (Fin m)`.

## Source correspondence

- `main.tex`: Table 1 (`lines 58-98`), Gram-matrix SRM identity
  (`lines 151-155`), and Corollary 8 (`lines 269-287`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_14698

open Filter Matrix Real Set
open scoped ComplexOrder InnerProductSpace Topology

/-! ### Part 1: Gram-Matrix SRM Identity -/

section GramMatrix

/-- Gram matrix $G_{ij} = \braket{\psi_i}{\psi_j}$ of the quantum pyramid (`main.tex:155`). -/
def pyramidGramMatrix (m : ℕ) (a b : ℝ) : Matrix (Fin m) (Fin m) ℂ :=
  fun i j ↦ ⟪pyramidStateAB m a b i, pyramidStateAB m a b j⟫_ℂ

/-- Unapplied definitional expansion of `pyramidGramMatrix`. -/
theorem pyramidGramMatrix_def (m : ℕ) (a b : ℝ) :
    pyramidGramMatrix m a b = fun i j ↦ ⟪pyramidStateAB m a b i, pyramidStateAB m a b j⟫_ℂ := by
  rfl

/-- Pointwise entry formula for `pyramidGramMatrix`. -/
@[simp] theorem pyramidGramMatrix_apply (m : ℕ) (a b : ℝ) (i j : Fin m) :
    pyramidGramMatrix m a b i j = ⟪pyramidStateAB m a b i, pyramidStateAB m a b j⟫_ℂ := by rfl

/-- Explicit diagonal and off-diagonal entry formula for `pyramidGramMatrix`. -/
theorem pyramidGramMatrix_apply_eq_ite {m : ℕ} (hm : 1 ≤ m) (a b : ℝ) (i j : Fin m) :
    pyramidGramMatrix m a b i j =
      if i = j then ((a ^ 2 + ((m : ℝ) - 1) * b ^ 2 : ℝ) : ℂ)
      else ((pyramidEdgeCosine m a b : ℝ) : ℂ) := by
  by_cases hij : i = j
  · subst hij
    rw [pyramidGramMatrix_apply, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), PiLp.inner_apply]
    have hsingle : ∀ k : Fin m,
        ⟪(pyramidStateAB m a b i).ofLp k, (pyramidStateAB m a b i).ofLp k⟫_ℂ =
          if k = i then ((a ^ 2 : ℝ) : ℂ) else ((b ^ 2 : ℝ) : ℂ) := fun k ↦ by
      rw [RCLike.inner_apply, pyramidStateAB_apply]
      by_cases hki : k = i
      · simp [hki, sq]
      · simp [hki, sq]
    simp_rw [hsingle]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
      Finset.sum_congr rfl fun k hk ↦
        ite_eq_right_iff.mpr (fun h ↦ absurd h (Finset.mem_erase.1 hk).1),
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin,
      nsmul_eq_mul, Nat.cast_sub hm, Nat.cast_one]
    push_cast; ring
  · rw [pyramidGramMatrix_apply, inner_pyramidStateAB_of_ne a b hij,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hij)]

/-- Spectral decomposition of the Gram matrix:
$G = (a - b)^2(I - \ketbra{e_0}) + (a + (m - 1)b)^2 \ketbra{e_0}$ (`main.tex:153-155`). -/
theorem pyramidGramMatrix_eq_spectral {m : ℕ} (hm : 1 ≤ m) (a b : ℝ) :
    pyramidGramMatrix m a b =
      ((a - b) ^ 2 : ℝ) • (1 - Matrix.ketBra (pyramidAxisVec m)) +
        ((a + ((m : ℝ) - 1) * b) ^ 2 : ℝ) • Matrix.ketBra (pyramidAxisVec m) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hm_ne : (m : ℂ) ≠ 0 := by exact_mod_cast hm0.ne'
  ext i j
  rw [pyramidGramMatrix_apply_eq_ite hm a b i j, Matrix.add_apply, Matrix.smul_apply,
    Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, ketBra_pyramidAxisVec_apply hm,
    Complex.real_smul, Complex.real_smul]
  by_cases hij : i = j
  · simp only [hij, ↓reduceIte]; push_cast; field_simp [hm_ne]; ring
  · simp only [hij, ↓reduceIte, pyramidEdgeCosine_eq]; push_cast; field_simp [hm_ne]; ring

/-- Gram-matrix square-root measurement (SRM) identity (`main.tex:153-155`): for $b < a$ and
$a + (m - 1)b > 0$, $G^{-1/2} G^{-1/2} G = I$ and
$\sum_{k=1}^m (G^{-1/2})_{kj} \ket{\psi_k} = \ket{e_j}$. -/
theorem srm_gram_formula_pyramid {m : ℕ} (hm : 1 ≤ m) {a b : ℝ} (hba : b < a)
    (hab0 : 0 < a + ((m : ℝ) - 1) * b) :
    let P₀ : Matrix (Fin m) (Fin m) ℂ := Matrix.ketBra (pyramidAxisVec m);
    let invSqrtG : Matrix (Fin m) (Fin m) ℂ :=
      (((a - b)⁻¹ : ℝ) : ℂ) • (1 - P₀) + (((a + ((m : ℝ) - 1) * b)⁻¹ : ℝ) : ℂ) • P₀;
    invSqrtG * invSqrtG * pyramidGramMatrix m a b = 1 ∧
      (invSqrtG =
        ((Real.sqrt m : ℂ)⁻¹ •
          (((Real.sqrt m / (a - b) : ℝ) : ℂ) • (1 - P₀) +
            ((Real.sqrt m / (a + ((m : ℝ) - 1) * b) : ℝ) : ℂ) • P₀))) ∧
      ∀ j : Fin m,
        (∑ k : Fin m, invSqrtG k j • pyramidStateAB m a b k) = stdBasisVec m j := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hsqrt_ne : (Real.sqrt m : ℝ) ≠ 0 := (Real.sqrt_pos.2 hm0).ne'
  have hsub_ne : a - b ≠ 0 := (sub_pos.2 hba).ne'
  have hsum_ne : a + ((m : ℝ) - 1) * b ≠ 0 := hab0.ne'
  set P₀ : Matrix (Fin m) (Fin m) ℂ := Matrix.ketBra (pyramidAxisVec m)
  set invSqrtAvg : Matrix (Fin m) (Fin m) ℂ :=
    ((Real.sqrt m / (a - b) : ℝ) : ℂ) • (1 - P₀) +
      ((Real.sqrt m / (a + ((m : ℝ) - 1) * b) : ℝ) : ℂ) • P₀
  set invSqrtG : Matrix (Fin m) (Fin m) ℂ :=
    (((a - b)⁻¹ : ℝ) : ℂ) • (1 - P₀) + (((a + ((m : ℝ) - 1) * b)⁻¹ : ℝ) : ℂ) • P₀
  have hscaled : invSqrtG = (Real.sqrt m : ℂ)⁻¹ • invSqrtAvg := by
    ext i j
    simp only [invSqrtG, invSqrtAvg, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    have h1 : (Real.sqrt m)⁻¹ * (Real.sqrt m / (a - b)) = (a - b)⁻¹ := by
      rw [div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ hsqrt_ne, one_mul]
    have h2 : (Real.sqrt m)⁻¹ * (Real.sqrt m / (a + ((m : ℝ) - 1) * b)) =
        (a + ((m : ℝ) - 1) * b)⁻¹ := by
      rw [div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ hsqrt_ne, one_mul]
    rw [mul_add, ← mul_assoc, ← mul_assoc, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
      ← Complex.ofReal_mul, h1, h2]
  have hsrm := srm_formula_pyramid hm hba hab0
  change invSqrtAvg * invSqrtAvg *
      Matrix.ensembleAvgState (pyramidPrior m) (pyramidEnsemble m a b) = 1 ∧
    ∀ j : Fin m,
      (Real.sqrt m : ℂ)⁻¹ • WithLp.toLp 2 (invSqrtAvg *ᵥ (pyramidStateAB m a b j).ofLp) =
        stdBasisVec m j at hsrm
  refine ⟨?_, hscaled, fun j ↦ ?_⟩
  · change invSqrtG * invSqrtG * pyramidGramMatrix m a b = 1
    have hG_eq : pyramidGramMatrix m a b =
        (m : ℂ) • Matrix.ensembleAvgState (pyramidPrior m) (pyramidEnsemble m a b) := by
      rw [pyramidGramMatrix_eq_spectral hm, ensembleAvgState_pyramidEnsemble hm a b]
      ext i k
      simp only [Matrix.smul_apply, Matrix.add_apply, Complex.real_smul, smul_eq_mul]
      have hm_ne : (m : ℂ) ≠ 0 := by exact_mod_cast hm0.ne'
      push_cast; field_simp [hm_ne]
    rw [hscaled, smul_mul_assoc, mul_smul_comm, smul_smul, hG_eq, mul_smul_comm, smul_mul_assoc,
      smul_smul, hsrm.1, smul_one_eq_diagonal]
    have hcoeff : (m : ℂ) * ((Real.sqrt m : ℂ)⁻¹ * (Real.sqrt m : ℂ)⁻¹) = 1 := by
      rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Complex.ofReal_natCast,
        ← Complex.ofReal_mul, ← sq, inv_pow, Real.sq_sqrt hm0.le, mul_inv_cancel₀ hm0.ne',
        Complex.ofReal_one]
    ext i k
    simp only [Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs <;> simp [hcoeff]
  · change (∑ k : Fin m, invSqrtG k j • pyramidStateAB m a b k) = stdBasisVec m j
    rw [← hsrm.2 j]
    ext i
    simp only [PiLp.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    let α : ℂ := (((a - b)⁻¹ : ℝ) : ℂ)
    let β : ℂ := (((a + ((m : ℝ) - 1) * b)⁻¹ : ℝ) : ℂ) * (((m : ℝ)⁻¹ : ℝ) : ℂ) -
      α * (((m : ℝ)⁻¹ : ℝ) : ℂ)
    let d : ℂ := ((a - b : ℝ) : ℂ)
    have hG_entry : ∀ r s : Fin m, invSqrtG r s = α * (if r = s then 1 else 0) + β := fun r s ↦ by
      simp only [invSqrtG, P₀, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
        Matrix.one_apply, ketBra_pyramidAxisVec_apply hm, smul_eq_mul]
      dsimp [α, β]; ring
    have hψ_entry : ∀ r s : Fin m,
        (pyramidStateAB m a b r).ofLp s = d * (if r = s then 1 else 0) + (b : ℂ) := fun r s ↦ by
      rw [pyramidStateAB_apply]
      by_cases hrs : r = s
      · subst hrs; simp [d]
      · simp [hrs, Ne.symm hrs, d]
    have hsum_eval : ∀ u v : Fin m,
        (∑ k : Fin m, (α * (if k = u then 1 else 0) + β) *
          (d * (if k = v then 1 else 0) + (b : ℂ))) =
        α * d * (if u = v then 1 else 0) + α * (b : ℂ) + β * d + (m : ℂ) * β * (b : ℂ) :=
      fun u v ↦ by
        have hterm : ∀ k : Fin m,
            (α * (if k = u then 1 else 0) + β) * (d * (if k = v then 1 else 0) + (b : ℂ)) =
            α * d * (if k = u then (if u = v then 1 else 0) else 0) +
              α * (b : ℂ) * (if k = u then 1 else 0) +
              β * d * (if k = v then 1 else 0) + β * (b : ℂ) := fun k ↦ by
          by_cases hku : k = u
          · subst hku
            by_cases hkv : k = v
            · subst hkv; simp; ring
            · simp [hkv]; ring
          · by_cases hkv : k = v
            · subst hkv; simp [hku]; ring
            · simp [hku, hkv]
        have hs1 : (∑ k : Fin m, α * d * (if k = u then (if u = v then 1 else 0) else 0)) =
            α * d * (if u = v then 1 else 0) := by
          rw [← Finset.mul_sum, Finset.sum_ite_eq']; simp
        have hs2 : (∑ k : Fin m, α * (b : ℂ) * (if k = u then 1 else 0)) = α * (b : ℂ) := by
          rw [← Finset.mul_sum, Finset.sum_ite_eq']; simp
        have hs3 : (∑ k : Fin m, β * d * (if k = v then 1 else 0)) = β * d := by
          rw [← Finset.mul_sum, Finset.sum_ite_eq']; simp
        have hs4 : (∑ _k : Fin m, β * (b : ℂ)) = (m : ℂ) * β * (b : ℂ) := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
        simp_rw [hterm, Finset.sum_add_distrib, hs1, hs2, hs3, hs4]
    have hlhs_eval : (∑ k : Fin m, (invSqrtG k j • pyramidStateAB m a b k).ofLp i) =
        α * d * (if j = i then 1 else 0) + α * (b : ℂ) + β * d + (m : ℂ) * β * (b : ℂ) := by
      have hcongr : (∑ k : Fin m, (invSqrtG k j • pyramidStateAB m a b k).ofLp i) =
          ∑ k : Fin m, (α * (if k = j then 1 else 0) + β) *
            (d * (if k = i then 1 else 0) + (b : ℂ)) :=
        Finset.sum_congr rfl fun k _ ↦ by
          rw [PiLp.smul_apply, smul_eq_mul, hG_entry k j, hψ_entry k i]
      rw [hcongr, hsum_eval j i]
    have hrhs_eval : (∑ k : Fin m, invSqrtG i k * (pyramidStateAB m a b j).ofLp k) =
        α * d * (if i = j then 1 else 0) + α * (b : ℂ) + β * d + (m : ℂ) * β * (b : ℂ) := by
      have hcongr : (∑ k : Fin m, invSqrtG i k * (pyramidStateAB m a b j).ofLp k) =
          ∑ k : Fin m, (α * (if k = i then 1 else 0) + β) *
            (d * (if k = j then 1 else 0) + (b : ℂ)) :=
        Finset.sum_congr rfl fun k _ ↦ by
          rw [hG_entry i k, hψ_entry j k]
          by_cases hik : k = i
          · subst hik
            by_cases hjk : k = j
            · subst hjk; simp
            · simp [hjk, Ne.symm hjk]
          · by_cases hjk : k = j
            · subst hjk; simp [hik, Ne.symm hik]
            · simp [hik, hjk, Ne.symm hik, Ne.symm hjk]
      rw [hcongr, hsum_eval i j]
    have heq_sums : (∑ k : Fin m, (invSqrtG k j • pyramidStateAB m a b k).ofLp i) =
        ∑ k : Fin m, invSqrtG i k * (pyramidStateAB m a b j).ofLp k := by
      rw [hlhs_eval, hrhs_eval]
      by_cases hij : i = j
      · subst hij; rfl
      · simp [hij, Ne.symm hij]
    rw [heq_sums, hscaled]
    simp only [Matrix.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]

end GramMatrix

/-! ### Part 2: Flat Pyramid Accessible Information (Corollary 8) -/

section FlatCorollary

/-- Exact accessible information (in bits) of a flat quantum pyramid (`main.tex:278-284`). -/
def flatAccessibleInfo (m : ℕ) : ℝ :=
  if m = 2 then 0
  else if m ≤ 6 then Real.logb 2 ((m : ℝ) / 2)
  else ((m : ℝ) - 2) / m * Real.logb 2 ((m : ℝ) - 1)

/-- Unapplied definitional expansion of `flatAccessibleInfo`. -/
theorem flatAccessibleInfo_def : flatAccessibleInfo = fun m : ℕ ↦
    if m = 2 then 0
    else if m ≤ 6 then Real.logb 2 ((m : ℝ) / 2)
    else ((m : ℝ) - 2) / m * Real.logb 2 ((m : ℝ) - 1) := by rfl

/-- Pointwise definitional expansion of `flatAccessibleInfo`. -/
theorem flatAccessibleInfo_eq (m : ℕ) : flatAccessibleInfo m =
    if m = 2 then 0
    else if m ≤ 6 then Real.logb 2 ((m : ℝ) / 2)
    else ((m : ℝ) - 2) / m * Real.logb 2 ((m : ℝ) - 1) := by rfl

/-- Flat pyramid accessible information vanishes at $m = 2$. -/
@[simp] theorem flatAccessibleInfo_two : flatAccessibleInfo 2 = 0 := by
  rw [flatAccessibleInfo_eq, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]

/-- Closed form for `flatAccessibleInfo m` when $3 \le m \le 6$. -/
theorem flatAccessibleInfo_of_le_six {m : ℕ} (hm3 : 3 ≤ m) (hm6 : m ≤ 6) :
    flatAccessibleInfo m = Real.logb 2 ((m : ℝ) / 2) := by
  rw [flatAccessibleInfo_eq, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
    ite_eq_left_iff.mpr (fun h ↦ absurd hm6 h)]

/-- Closed form for `flatAccessibleInfo m` when $m \ge 7$. -/
theorem flatAccessibleInfo_of_ge_seven {m : ℕ} (hm7 : 7 ≤ m) :
    flatAccessibleInfo m = ((m : ℝ) - 2) / m * Real.logb 2 ((m : ℝ) - 1) := by
  rw [flatAccessibleInfo_eq, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
    ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]

/-- Closed form for `srmInfo m (((m : ℝ) - 1) / m)` at the flat edge ($a^2 = (m - 1)/m$). -/
theorem srmInfo_flat {m : ℕ} (hm : 2 ≤ m) :
    srmInfo m (((m : ℝ) - 1) / m) = ((m : ℝ) - 2) / m * Real.logb 2 ((m : ℝ) - 1) := by
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have hq : qParam m (((m : ℝ) - 1) / m) = ((m : ℝ) * ((m : ℝ) - 1))⁻¹ := by
    rw [qParam_eq]; field_simp [hm0.ne', hm1.ne']; ring
  rw [srmInfo_eq, hq, Real.logb, Real.logb, Real.logb, Real.logb,
    Real.log_div hm1.ne' hm0.ne', Real.log_inv, Real.log_mul hm0.ne' hm1.ne']
  field_simp [hm0.ne', hm1.ne', hlog2]; ring

/-- Flat pyramid pure states lie in the hyperplane orthogonal to $\ket{e_0}$ (`main.tex:287`). -/
theorem flat_pyramid_axis_orthogonal {m : ℕ} {a b : ℝ} (hflat : IsFlatPyramid m a b) (j : Fin m) :
    ⟪pyramidAxisVec m, pyramidStateAB m a b j⟫_ℂ = 0 := by
  rw [isFlatPyramid_iff] at hflat
  obtain ⟨hm2, rfl, rfl⟩ := hflat
  have hm1_nat : 1 ≤ m := by omega
  have hm2' : (2 : ℝ) ≤ m := by exact_mod_cast hm2
  have hm0 : (0 : ℝ) < m := by linarith
  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  have hsum : Real.sqrt (((m : ℝ) - 1) / m) +
      ((m : ℝ) - 1) * (-(Real.sqrt ((m : ℝ) * ((m : ℝ) - 1)))⁻¹) = 0 := by
    rw [Real.sqrt_div hm1.le, Real.sqrt_mul hm0.le]
    field_simp [(Real.sqrt_pos.2 hm0).ne', (Real.sqrt_pos.2 hm1).ne']
    linarith [Real.sq_sqrt hm1.le]
  have hinner : ⟪pyramidStateAB m (Real.sqrt (((m : ℝ) - 1) / m))
      (-(Real.sqrt ((m : ℝ) * ((m : ℝ) - 1)))⁻¹) j, pyramidAxisVec m⟫_ℂ = 0 := by
    rw [PiLp.inner_apply]
    have hterm : ∀ i : Fin m,
        ⟪(pyramidStateAB m (Real.sqrt (((m : ℝ) - 1) / m))
          (-(Real.sqrt ((m : ℝ) * ((m : ℝ) - 1)))⁻¹) j).ofLp i,
          (pyramidAxisVec m).ofLp i⟫_ℂ =
        (((Real.sqrt m : ℝ)⁻¹ : ℝ) : ℂ) *
          if i = j then (Real.sqrt (((m : ℝ) - 1) / m) : ℂ)
          else ((-(Real.sqrt ((m : ℝ) * ((m : ℝ) - 1)))⁻¹ : ℝ) : ℂ) := fun i ↦ by
      simp only [pyramidStateAB_apply, pyramidAxisVec_apply, RCLike.inner_apply]
      split_ifs <;> simp [mul_comm]
    simp_rw [hterm, ← Finset.mul_sum]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
      Finset.sum_congr rfl fun i hi ↦
        ite_eq_right_iff.mpr (fun h ↦ absurd h (Finset.mem_erase.1 hi).1),
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin,
      nsmul_eq_mul, Nat.cast_sub hm1_nat, Nat.cast_one]
    have hcast : (((Real.sqrt m : ℝ)⁻¹ : ℝ) : ℂ) *
        ((Real.sqrt (((m : ℝ) - 1) / m) : ℂ) +
          (((m : ℂ) - 1) * ((-(Real.sqrt ((m : ℝ) * ((m : ℝ) - 1)))⁻¹ : ℝ) : ℂ))) =
        ((((Real.sqrt m : ℝ)⁻¹ * (Real.sqrt (((m : ℝ) - 1) / m) +
          ((m : ℝ) - 1) * (-(Real.sqrt ((m : ℝ) * ((m : ℝ) - 1)))⁻¹)) : ℝ)) : ℂ) := by
      push_cast; rfl
    rw [hcast, hsum, mul_zero, Complex.ofReal_zero]
  rw [← inner_conj_symm, hinner, map_zero]

/-- **Corollary 8** (`main.tex:269-287`): exact accessible information and optimal measurement for
every flat quantum pyramid ($m \ge 2$): $0$ at $m = 2$, `flatPairDiffPOVM m` attaining
$\log_2(m/2)$ for $3 \le m \le 6$ (the anti-trine at $m = 3$), and SRM `obtusePOVM m 1` attaining
$\frac{m-2}{m}\log_2(m-1)$ for $m \ge 7$. -/
theorem flat_pyramid_accessibleInfoLog2 {m : ℕ} {a b : ℝ} (hflat : IsFlatPyramid m a b) :
    Matrix.accessibleInfoLog2 (pyramidPrior m) (pyramidEnsemble m a b) = flatAccessibleInfo m ∧
      (3 ≤ m → m ≤ 6 →
        Matrix.IsFinitePOVM (flatPairDiffPOVM m) ∧
          Matrix.ensembleMutualInfoLog2 (pyramidPrior m) (pyramidEnsemble m a b)
            (flatPairDiffPOVM m) = flatAccessibleInfo m) ∧
      (7 ≤ m →
        Matrix.IsFinitePOVM (obtusePOVM m 1) ∧
          Matrix.ensembleMutualInfoLog2 (pyramidPrior m) (pyramidEnsemble m a b)
            (obtusePOVM m 1) = flatAccessibleInfo m) := by
  have hab := hflat.norm_sq_eq_one
  have hflat' := hflat
  rw [isFlatPyramid_iff] at hflat'
  obtain ⟨hm2, ha_eq, _⟩ := hflat'
  have hm1_nat : 1 ≤ m := by omega
  have hm2' : (2 : ℝ) ≤ m := by exact_mod_cast hm2
  have hm0 : (0 : ℝ) < m := by linarith
  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  have hap : a ^ 2 = ((m : ℝ) - 1) / m := by
    rw [ha_eq, Real.sq_sqrt (div_nonneg hm1.le hm0.le)]
  have hlt36 : 3 ≤ m → m ≤ 6 →
      Matrix.IsFinitePOVM (flatPairDiffPOVM m) ∧
        Matrix.ensembleMutualInfoLog2 (pyramidPrior m) (pyramidEnsemble m a b)
          (flatPairDiffPOVM m) = flatAccessibleInfo m := fun hm3 hm6 ↦
    ⟨isPOVM_flatPairDiffPOVM hm2,
      (ensembleMutualInfoLog2_flatPairDiffPOVM hflat).trans
        (flatAccessibleInfo_of_le_six hm3 hm6).symm⟩
  have hge7 : 7 ≤ m →
      Matrix.IsFinitePOVM (obtusePOVM m 1) ∧
        Matrix.ensembleMutualInfoLog2 (pyramidPrior m) (pyramidEnsemble m a b)
          (obtusePOVM m 1) = flatAccessibleInfo m := fun hm7 ↦
    ⟨isPOVM_obtusePOVM hm2 le_rfl,
      (ensembleMutualInfoLog2_obtusePOVM_one hm2 hab hap).trans
        ((srmInfo_flat hm2).trans (flatAccessibleInfo_of_ge_seven hm7).symm)⟩
  refine ⟨?_, hlt36, hge7⟩
  rcases eq_or_lt_of_le hm2 with rfl | hm3
  · rw [flatAccessibleInfo_two]; exact flat_two_accessibleInfoLog2 hflat
  · have hupper : Matrix.accessibleInfoLog2 (pyramidPrior m) (pyramidEnsemble m a b) ≤
        flatAccessibleInfo m := by
      have hbd := flat_pyramid_accessibleInfoLog2_le_of_entropy_ineq hflat (flatEntropyBound m)
        fun z hz hsum ↦ flat_entropy_ineq hm3 hz hsum
      rcases le_or_gt m 6 with hm6 | hm7
      · rw [flatEntropyBound_of_le_six hm6] at hbd
        rw [flatAccessibleInfo_of_le_six hm3 hm6, Real.logb, Real.log_div hm0.ne' two_ne_zero,
          show (Real.log m - Real.log 2) / Real.log 2 = Real.log m / Real.log 2 - 1 by
            field_simp [(Real.log_pos one_lt_two).ne']]
        rw [Real.logb] at hbd
        linarith
      · rw [flatEntropyBound_of_ge_seven hm7] at hbd
        rw [flatAccessibleInfo_of_ge_seven hm7]
        linarith
    rcases le_or_gt m 6 with hm6 | hm7
    · obtain ⟨hpovm, hatt⟩ := hlt36 hm3 hm6
      exact le_antisymm hupper
        (hatt ▸ Matrix.ensembleMutualInfoLog2_le_accessibleInfoLog2
          (isQuantumEnsemble_pyramidEnsemble hm1_nat hab) hpovm)
    · obtain ⟨hpovm, hatt⟩ := hge7 hm7
      exact le_antisymm hupper
        (hatt ▸ Matrix.ensembleMutualInfoLog2_le_accessibleInfoLog2
          (isQuantumEnsemble_pyramidEnsemble hm1_nat hab) hpovm)

private lemma tendsto_finset_sum_nhds {ι α β : Type*} [TopologicalSpace β] [AddCommMonoid β]
    [ContinuousAdd β] {s : Finset ι} {f : ι → α → β} {g : ι → β} {l : Filter α}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_matrix_iff {α m n : Type*} {l : Filter α}
    {f : α → Matrix m n ℂ} {g : Matrix m n ℂ} :
    Tendsto f l (𝓝 g) ↔ ∀ i j, Tendsto (fun t ↦ f t i j) l (𝓝 (g i j)) :=
  ⟨fun h i j ↦ tendsto_pi_nhds.1 (tendsto_pi_nhds.1 h i) j,
    fun h ↦ tendsto_pi_nhds.2 fun i ↦ tendsto_pi_nhds.2 (h i)⟩

/-- Limit $t \to \infty$ of the `Sum.inl k` effects of `obtusePOVM m t`: each converges to
$\frac{1}{m}\ketbra{e_0}$, so their sum converges to $\ketbra{e_0}$ (`main.tex:273, 287`). -/
theorem tendsto_obtusePOVM_inl {m : ℕ} (hm : 1 ≤ m) (k : Fin m) :
    Tendsto (fun t : ℝ ↦ obtusePOVM m t (Sum.inl k)) atTop
      (𝓝 (((m : ℝ)⁻¹ : ℝ) • Matrix.ketBra (pyramidAxisVec m))) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hsqrt_ne : (Real.sqrt m : ℝ) ≠ 0 := (Real.sqrt_pos.2 hm0).ne'
  have hm_ne : (m : ℝ) ≠ 0 := hm0.ne'
  rw [tendsto_matrix_iff]
  intro i j
  have hc : ∀ (x : Fin m),
      Tendsto (fun t : ℝ ↦ (t⁻¹ : ℝ) * (if x = k then (1 : ℝ) else 0) +
        (1 - t⁻¹) / (m : ℝ)) atTop (𝓝 ((m : ℝ)⁻¹)) := fun x ↦ by
    have h0 : Tendsto (fun t : ℝ ↦ (t⁻¹ : ℝ) * (if x = k then (1 : ℝ) else 0)) atTop (𝓝 0) := by
      simpa using tendsto_inv_atTop_zero.mul_const (if x = k then (1 : ℝ) else 0)
    have h1 : Tendsto (fun t : ℝ ↦ (1 - t⁻¹) / (m : ℝ)) atTop (𝓝 ((m : ℝ)⁻¹)) := by
      simpa [one_div] using
        ((tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_inv_atTop_zero).div_const (m : ℝ)
    simpa using h0.add h1
  have hprod : Tendsto (fun t : ℝ ↦
      (((t⁻¹ : ℝ) * (if i = k then (1 : ℝ) else 0) + (1 - t⁻¹) / (m : ℝ)) *
        ((t⁻¹ : ℝ) * (if j = k then (1 : ℝ) else 0) + (1 - t⁻¹) / (m : ℝ)) : ℝ))
      atTop (𝓝 ((m : ℝ)⁻¹ * (m : ℝ)⁻¹)) := (hc i).mul (hc j)
  have hC := (Complex.continuous_ofReal.tendsto _).comp hprod
  have hlim : (((m : ℝ)⁻¹ : ℝ) • Matrix.ketBra (pyramidAxisVec m)) i j =
      (((m : ℝ)⁻¹ * (m : ℝ)⁻¹ : ℝ) : ℂ) := by
    rw [Matrix.smul_apply, ketBra_pyramidAxisVec_apply hm, Complex.real_smul, ← Complex.ofReal_mul]
  rw [hlim]
  refine hC.congr' (eventually_atTop.2 ⟨1, fun t ht ↦ ?_⟩)
  have ht0 : t ≠ 0 := by linarith
  simp only [Function.comp_apply, obtusePOVM_inl, Matrix.smul_apply, Matrix.ketBra_apply,
    acutePOVMVec_some, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, stdBasisVec_apply,
    pyramidAxisVec_apply, RCLike.star_def, Complex.real_smul]
  have hid : ∀ x : Fin m,
      ((if x = k then (1 : ℂ) else 0) +
        (((t - 1) / Real.sqrt m : ℝ) : ℂ) * (((Real.sqrt m : ℝ)⁻¹ : ℝ) : ℂ)) =
        (((if x = k then (1 : ℝ) else 0) + (t - 1) / (m : ℝ) : ℝ) : ℂ) := fun x ↦ by
    have h1 : (((t - 1) / Real.sqrt m : ℝ) : ℂ) * (((Real.sqrt m : ℝ)⁻¹ : ℝ) : ℂ) =
        (((t - 1) / (m : ℝ) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul]
      exact congrArg Complex.ofReal (by
        field_simp [hsqrt_ne, hm_ne]; nlinarith [Real.mul_self_sqrt hm0.le])
    rw [h1]; split_ifs <;> simp
  rw [hid i, hid j, Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  exact congrArg Complex.ofReal (by field_simp [ht0, hm_ne])

/-- Limit $t \to \infty$ of the sum of `Sum.inl k` effects in `obtusePOVM m t` is $\ketbra{e_0}$
(`main.tex:287`). -/
theorem tendsto_sum_obtusePOVM_inl {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (fun t : ℝ ↦ ∑ k : Fin m, obtusePOVM m t (Sum.inl k)) atTop
      (𝓝 (Matrix.ketBra (pyramidAxisVec m))) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  rw [tendsto_matrix_iff]
  intro i j
  simp_rw [Matrix.sum_apply]
  have hsum := tendsto_finset_sum_nhds (s := (Finset.univ : Finset (Fin m))) fun k _ ↦
    tendsto_matrix_iff.1 (tendsto_obtusePOVM_inl hm k) i j
  have hlim : (∑ _ : Fin m, (((m : ℝ)⁻¹ : ℝ) • Matrix.ketBra (pyramidAxisVec m)) i j) =
      Matrix.ketBra (pyramidAxisVec m) i j := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Matrix.smul_apply,
      Complex.real_smul, ← mul_assoc, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
      mul_inv_cancel₀ hm0.ne', Complex.ofReal_one, one_mul]
  rw [hlim] at hsum
  exact hsum

/-- Limit $t \to \infty$ of the `Sum.inr p` pair-difference effects of `obtusePOVM m t`
equals `flatPairDiffPOVM m (Sum.inr p)` (`main.tex:287`). -/
theorem tendsto_obtusePOVM_inr (m : ℕ) (p : {ij : Fin m × Fin m // ij.1 < ij.2}) :
    Tendsto (fun t : ℝ ↦ obtusePOVM m t (Sum.inr p)) atTop
      (𝓝 (flatPairDiffPOVM m (Sum.inr p))) := by
  have hcoef : Tendsto (fun t : ℝ ↦ (2 / (m : ℝ)) * (1 - (t ^ 2)⁻¹)) atTop
      (𝓝 (2 / (m : ℝ))) := by
    have h0 : Tendsto (fun t : ℝ ↦ (t ^ 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0))
    simpa using (tendsto_const_nhds (x := 2 / (m : ℝ))).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).sub h0)
  simpa [obtusePOVM_inr, flatPairDiffPOVM_inr] using
    hcoef.smul (tendsto_const_nhds (x := Matrix.ketBra (pairDiffState m p)))

/-- Limit $t \to \infty$ of the mutual information of `obtusePOVM m t` on a flat pyramid equals
$\log_2(m/2)$ (`main.tex:273, 281`, explaining $t^*_F(m) = \infty$ for $3 \le m \le 6$). -/
theorem tendsto_ensembleMutualInfoLog2_flat_obtusePOVM {m : ℕ} {a b : ℝ}
    (hflat : IsFlatPyramid m a b) :
    Tendsto (fun t : ℝ ↦
        Matrix.ensembleMutualInfoLog2 (pyramidPrior m) (pyramidEnsemble m a b) (obtusePOVM m t))
      atTop (𝓝 (Real.logb 2 ((m : ℝ) / 2))) := by
  have hab := hflat.norm_sq_eq_one
  have hcos := hflat.edgeCosine_eq
  rw [isFlatPyramid_iff] at hflat
  have hm2 : 2 ≤ m := hflat.1
  have hm1_nat : 1 ≤ m := by omega
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1_nat
  have hm_sub : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm2
    linarith
  have hsum_zero : a + ((m : ℝ) - 1) * b = 0 := by
    have hid : 1 + ((m : ℝ) - 1) * pyramidEdgeCosine m a b = (a + ((m : ℝ) - 1) * b) ^ 2 := by
      rw [pyramidEdgeCosine_eq]; linear_combination -hab
    rw [hcos, mul_neg, mul_inv_cancel₀ hm_sub.ne', add_neg_cancel] at hid
    exact sq_eq_zero_iff.mp hid.symm
  have hdiff_sq : (a - b) ^ 2 / m = ((m : ℝ) - 1)⁻¹ := by
    have hid := pyramid_r01_sum_eq hm1_nat a b
    rw [hab, hsum_zero, zero_pow two_ne_zero, zero_div, zero_add] at hid
    exact eq_inv_of_mul_eq_one_right (by linarith)
  have ht2_inv : Tendsto (fun t : ℝ ↦ (t ^ 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0))
  let cDiag : ℝ := ((((m : ℝ) - 1) * (a - b)) / m) ^ 2
  let cOff : ℝ := (-(a - b) / m) ^ 2
  have hpD : Tendsto (fun t : ℝ ↦ (t ^ 2)⁻¹ * cDiag) atTop (𝓝 0) := by
    simpa using ht2_inv.mul_const cDiag
  have hpO : Tendsto (fun t : ℝ ↦ (t ^ 2)⁻¹ * cOff) atTop (𝓝 0) := by
    simpa using ht2_inv.mul_const cOff
  have hpTot : Tendsto (fun t : ℝ ↦ (t ^ 2)⁻¹ * cDiag + ((m : ℝ) - 1) * ((t ^ 2)⁻¹ * cOff))
      atTop (𝓝 0) := by
    simpa using hpD.add ((tendsto_const_nhds (x := (m : ℝ) - 1)).mul hpO)
  have hn_tot : Tendsto (fun t : ℝ ↦ Real.negMulLog
      ((t ^ 2)⁻¹ * cDiag + ((m : ℝ) - 1) * ((t ^ 2)⁻¹ * cOff))) atTop (𝓝 0) := by
    simpa [Function.comp_def, Real.negMulLog_zero] using
      (Real.continuous_negMulLog.tendsto 0).comp hpTot
  have hn_diag : Tendsto (fun t : ℝ ↦ Real.negMulLog ((t ^ 2)⁻¹ * cDiag)) atTop (𝓝 0) := by
    simpa [Function.comp_def, Real.negMulLog_zero] using
      (Real.continuous_negMulLog.tendsto 0).comp hpD
  have hn_off : Tendsto (fun t : ℝ ↦ Real.negMulLog ((t ^ 2)⁻¹ * cOff)) atTop (𝓝 0) := by
    simpa [Function.comp_def, Real.negMulLog_zero] using
      (Real.continuous_negMulLog.tendsto 0).comp hpO
  have hmid : Tendsto (fun t : ℝ ↦
      (Real.negMulLog ((t ^ 2)⁻¹ * cDiag + ((m : ℝ) - 1) * ((t ^ 2)⁻¹ * cOff)) -
        Real.negMulLog ((t ^ 2)⁻¹ * cDiag) -
        ((m : ℝ) - 1) * Real.negMulLog ((t ^ 2)⁻¹ * cOff)) / Real.log 2) atTop (𝓝 0) := by
    simpa using ((hn_tot.sub hn_diag).sub
      ((tendsto_const_nhds (x := (m : ℝ) - 1)).mul hn_off)).div_const (Real.log 2)
  have hlast : Tendsto (fun t : ℝ ↦ ((m : ℝ) - 1) * (1 - (t ^ 2)⁻¹) * ((m : ℝ) - 1)⁻¹)
      atTop (𝓝 1) := by
    have h1 : Tendsto (fun t : ℝ ↦ 1 - (t ^ 2)⁻¹) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub ht2_inv
    simpa [hm_sub.ne'] using
      ((tendsto_const_nhds (x := (m : ℝ) - 1)).mul h1).mul_const ((m : ℝ) - 1)⁻¹
  have hfull := ((tendsto_const_nhds (x := Real.logb 2 m)).add hmid).sub hlast
  have hlim_eq : Real.logb 2 m + 0 - 1 = Real.logb 2 ((m : ℝ) / 2) := by
    rw [add_zero, Real.logb, Real.logb, Real.log_div hm0.ne' two_ne_zero]
    field_simp [(Real.log_pos one_lt_two).ne']
  rw [hlim_eq] at hfull
  refine hfull.congr fun t ↦ ?_
  rw [ensembleMutualInfoLog2_obtusePOVM hm2 a b t, hsum_zero, mul_zero, add_zero, hdiff_sq]
  simp only [cDiag, cOff, add_zero]

/-- Strict suboptimality of the square-root measurement for $3 \le m \le 6$ flat pyramids
(`main.tex:281, 287`). -/
theorem srmInfo_lt_flatAccessibleInfo {m : ℕ} (hm3 : 3 ≤ m) (hm6 : m ≤ 6) :
    srmInfo m (((m : ℝ) - 1) / m) < flatAccessibleInfo m := by
  have hm3' : (3 : ℝ) ≤ m := by exact_mod_cast hm3
  have hm_sub : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [srmInfo_flat (by omega : 2 ≤ m), flatAccessibleInfo_of_le_six hm3 hm6, Real.logb, Real.logb,
    ← mul_div_assoc, div_lt_div_iff_of_pos_right hlog2, ← Real.log_rpow hm_sub]
  have hbound : ((m : ℝ) - 1) ^ (((m : ℝ) - 2) / m) < (m : ℝ) / 2 := by
    rcases (by omega : m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6) with rfl | rfl | rfl | rfl
    · have hp : ((2 : ℝ) ^ ((1 / 3 : ℝ))) ^ (3 : ℕ) < ((3 / 2 : ℝ)) ^ (3 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]; norm_num
      nlinarith [lt_of_pow_lt_pow_left₀ 3 (by norm_num) hp,
        show ((3 : ℕ) : ℝ) = 3 by norm_num]
    · norm_num
      rw [show (3 : ℝ) ^ (1 / 2 : ℝ) = Real.sqrt 3 by rw [Real.sqrt_eq_rpow]]
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]
    · have hp : ((4 : ℝ) ^ ((3 / 5 : ℝ))) ^ (5 : ℕ) < ((5 / 2 : ℝ)) ^ (5 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      rw [show ((5 : ℕ) : ℝ) = 5 by norm_num, show (5 : ℝ) - 1 = 4 by norm_num,
        show ((5 : ℝ) - 2) / 5 = 3 / 5 by norm_num]
      exact lt_of_pow_lt_pow_left₀ 5 (by norm_num) hp
    · have hp : ((5 : ℝ) ^ ((4 / 6 : ℝ))) ^ (3 : ℕ) < ((3 : ℝ)) ^ (3 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      rw [show ((6 : ℕ) : ℝ) = 6 by norm_num, show (6 : ℝ) - 1 = 5 by norm_num,
        show ((6 : ℝ) - 2) / 6 = 4 / 6 by norm_num, show (6 : ℝ) / 2 = 3 by norm_num]
      exact lt_of_pow_lt_pow_left₀ 3 (by norm_num) hp
  exact Real.log_lt_log (Real.rpow_pos_of_pos hm_sub _) hbound

end FlatCorollary

/-! ### Part 3: Table 1 Unified Summary and Joint Non-Vacuity Witnesses -/

section TableAndNonVacuity

/-- **Table 1 Summary** (`main.tex:58-98`): edge cosine $\xi = \braket{\psi_j}{\psi_k}$ ($j \ne k$)
and exact accessible information $A(\mathcal{E})$ (in bits) across all five quantum pyramid
regimes. -/
theorem table1_pyramid_summary :
    (∀ {m : ℕ} {a b : ℝ}, IsOrtPyramid m a b →
      pyramidEdgeCosine m a b = 1 ∧
        Matrix.accessibleInfoLog2 (pyramidPrior m) (pyramidEnsemble m a b) = 0) ∧
    (∀ {m : ℕ} {a b : ℝ}, IsOrthogonalPyramid m a b →
      pyramidEdgeCosine m a b = 0 ∧
        Matrix.accessibleInfoLog2 (pyramidPrior m) (pyramidEnsemble m a b) = Real.logb 2 m) ∧
    (∀ {m : ℕ} {p : ℝ}, 3 ≤ m → 1 / (m : ℝ) < p → p < 1 →
      let a := Real.sqrt p; let b := Real.sqrt (qParam m p);
      IsAcutePyramid m a b ∧ pyramidEdgeCosine m a b ∈ Ioo 0 1 ∧
        Matrix.accessibleInfoLog2 (pyramidPrior m) (pyramidEnsemble m a b) =
          acuteAccessibleInfo m p) ∧
    (∀ {m : ℕ} {p : ℝ}, 3 ≤ m → ((m : ℝ) - 1) / m < p → p < 1 →
      let a := Real.sqrt p; let b := -Real.sqrt (qParam m p);
      IsObtusePyramid m a b ∧ pyramidEdgeCosine m a b ∈ Ioo (-(((m : ℝ) - 1)⁻¹)) 0 ∧
        Matrix.accessibleInfoLog2 (pyramidPrior m) (pyramidEnsemble m a b) =
          obtuseAccessibleInfo m p) ∧
    (∀ {m : ℕ} {a b : ℝ}, IsFlatPyramid m a b →
      pyramidEdgeCosine m a b = -(((m : ℝ) - 1)⁻¹) ∧
        Matrix.accessibleInfoLog2 (pyramidPrior m) (pyramidEnsemble m a b) =
          flatAccessibleInfo m) := by
  refine ⟨fun h ↦ ⟨h.edgeCosine_eq, ort_pyramid_accessibleInfoLog2 h⟩,
    fun h ↦ ⟨h.edgeCosine_eq, orthogonal_pyramid_accessibleInfoLog2 h⟩,
    fun hm hp_lo hp_hi ↦ ?_,
    fun hm hpm hp1 ↦ ?_,
    fun h ↦ ⟨h.edgeCosine_eq, (flat_pyramid_accessibleInfoLog2 h).1⟩⟩
  · obtain ⟨hacute, _, _, hacc⟩ := acute_pyramid_accessibleInfoLog2 hm hp_lo hp_hi
    exact ⟨hacute, hacute.edgeCosine_mem_Ioo, hacc⟩
  · obtain ⟨hobt, _, _, hacc⟩ := obtuse_pyramid_accessibleInfoLog2 hm hpm hp1
    exact ⟨hobt, hobt.edgeCosine_mem_Ioo, hacc⟩

/-- Joint non-vacuity across every quantum pyramid regime (`ort`, `orthogonal`, strongly/weakly
`acute`, sub/above-threshold `obtuse` and $m = 7$ `obtuse`, plus `flat` at $m = 2, 3, 7$),
verifying that all regime hypotheses, POVM validity conditions, and strict threshold separations are
jointly satisfiable on genuine finite-dimensional Hilbert-space pyramids. -/
theorem joint_nonvacuity_witnesses :
    (IsOrtPyramid 3 (Real.sqrt 3)⁻¹ (Real.sqrt 3)⁻¹ ∧
      Matrix.accessibleInfoLog2 (pyramidPrior 3)
        (pyramidEnsemble 3 (Real.sqrt 3)⁻¹ (Real.sqrt 3)⁻¹) = 0) ∧
    (IsOrthogonalPyramid 3 1 0 ∧
      Matrix.accessibleInfoLog2 (pyramidPrior 3) (pyramidEnsemble 3 1 0) = Real.logb 2 3) ∧
    (IsAcutePyramid 3 (Real.sqrt (1 / 2)) (Real.sqrt (qParam 3 (1 / 2))) ∧
      acuteOptParam 3 (1 / 2) < 1 ∧
      Matrix.accessibleInfoLog2 (pyramidPrior 3)
        (pyramidEnsemble 3 (Real.sqrt (1 / 2)) (Real.sqrt (qParam 3 (1 / 2)))) =
        acuteAccessibleInfo 3 (1 / 2)) ∧
    (IsAcutePyramid 3 (Real.sqrt (3 / 4)) (Real.sqrt (qParam 3 (3 / 4))) ∧
      acuteOptParam 3 (3 / 4) = 1 ∧
      Matrix.accessibleInfoLog2 (pyramidPrior 3)
        (pyramidEnsemble 3 (Real.sqrt (3 / 4)) (Real.sqrt (qParam 3 (3 / 4)))) =
        srmInfo 3 (3 / 4)) ∧
    (IsObtusePyramid 3 (Real.sqrt (9 / 11)) (-Real.sqrt (qParam 3 (9 / 11))) ∧
      1 < obtuseOptParam 3 (9 / 11) ∧
      srmInfo 3 (9 / 11) < obtuseAccessibleInfo 3 (9 / 11) ∧
      Matrix.accessibleInfoLog2 (pyramidPrior 3)
        (pyramidEnsemble 3 (Real.sqrt (9 / 11)) (-Real.sqrt (qParam 3 (9 / 11)))) =
        obtuseAccessibleInfo 3 (9 / 11)) ∧
    (IsObtusePyramid 3 (Real.sqrt (9 / 10)) (-Real.sqrt (qParam 3 (9 / 10))) ∧
      obtuseOptParam 3 (9 / 10) = 1 ∧
      Matrix.accessibleInfoLog2 (pyramidPrior 3)
        (pyramidEnsemble 3 (Real.sqrt (9 / 10)) (-Real.sqrt (qParam 3 (9 / 10)))) =
        srmInfo 3 (9 / 10)) ∧
    (IsObtusePyramid 7 (Real.sqrt (7 / 8)) (-Real.sqrt (qParam 7 (7 / 8))) ∧
      obtuseOptParam 7 (7 / 8) = 1 ∧
      Matrix.accessibleInfoLog2 (pyramidPrior 7)
        (pyramidEnsemble 7 (Real.sqrt (7 / 8)) (-Real.sqrt (qParam 7 (7 / 8)))) =
        srmInfo 7 (7 / 8)) ∧
    (IsFlatPyramid 2 (Real.sqrt (1 / 2)) (-(Real.sqrt 2)⁻¹) ∧
      Matrix.accessibleInfoLog2 (pyramidPrior 2)
        (pyramidEnsemble 2 (Real.sqrt (1 / 2)) (-(Real.sqrt 2)⁻¹)) = 0) ∧
    (IsFlatPyramid 3 (Real.sqrt (2 / 3)) (-(Real.sqrt 6)⁻¹) ∧
      srmInfo 3 (2 / 3) < Real.logb 2 (3 / 2) ∧
      Matrix.accessibleInfoLog2 (pyramidPrior 3)
        (pyramidEnsemble 3 (Real.sqrt (2 / 3)) (-(Real.sqrt 6)⁻¹)) = Real.logb 2 (3 / 2)) ∧
    (IsFlatPyramid 7 (Real.sqrt (6 / 7)) (-(Real.sqrt 42)⁻¹) ∧
      Matrix.accessibleInfoLog2 (pyramidPrior 7)
        (pyramidEnsemble 7 (Real.sqrt (6 / 7)) (-(Real.sqrt 42)⁻¹)) =
        (5 / 7 : ℝ) * Real.logb 2 6) := by
  have hort : IsOrtPyramid 3 (Real.sqrt 3)⁻¹ (Real.sqrt 3)⁻¹ := by
    simp [isOrtPyramid_iff]
  have horth : IsOrthogonalPyramid 3 1 0 := by simp [isOrthogonalPyramid_iff]
  obtain ⟨hac1, _, _, hacc_ac1⟩ :=
    acute_pyramid_accessibleInfoLog2 (m := 3) le_rfl (p := 1 / 2) (by norm_num) (by norm_num)
  have htA1 : acuteOptParam 3 (1 / 2) < 1 := by
    rw [acuteOptParam_eq, ite_eq_right_iff.mpr (by norm_num), qParam_eq,
      show ((3 : ℕ) : ℝ) = 3 by norm_num,
      show (1 - (1 / 2 : ℝ)) / (3 - 1) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
      Real.sqrt_div (by norm_num), Real.sqrt_one, one_div]
    have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
    have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hlt : 1 < Real.sqrt 2 := by nlinarith [hs2, hs2_sq]
    have hinv : (Real.sqrt 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hlt
    rw [show 2 * (3 - 1) / (3 - 2) *
        (((Real.sqrt 2)⁻¹ - 1 / 2) / ((Real.sqrt 2)⁻¹ + (3 - 1) * (1 / 2))) =
        (4 * ((Real.sqrt 2)⁻¹ - 1 / 2)) / ((Real.sqrt 2)⁻¹ + 1) by ring,
      div_lt_one (by positivity)]
    linarith
  obtain ⟨hac2, _, _, hacc_ac2⟩ :=
    acute_pyramid_accessibleInfoLog2 (m := 3) le_rfl (p := 3 / 4) (by norm_num) (by norm_num)
  have htA2 : acuteOptParam 3 (3 / 4) = 1 := by
    rw [acuteOptParam_eq, ite_eq_left_iff.mpr (by norm_num)]
  have hacc_ac2' : Matrix.accessibleInfoLog2 (pyramidPrior 3)
      (pyramidEnsemble 3 (Real.sqrt (3 / 4)) (Real.sqrt (qParam 3 (3 / 4)))) =
      srmInfo 3 (3 / 4) := by
    rwa [acuteAccessibleInfo_eq, ite_eq_left_iff.mpr (by norm_num)] at hacc_ac2
  obtain ⟨_, _, hobt1, _, hlt_tO1, _, hsrm_obt1, hacc_obt1⟩ := lifted_trine_witness
  obtain ⟨_, _, _, hp_hi3, _, _, _⟩ := obtuseThresholdP_three_bounds
  have hp3_lt : obtuseThresholdP 3 < 9 / 10 := lt_trans hp_hi3 (by norm_num)
  obtain ⟨hobt2, _, _, hacc_obt2⟩ :=
    obtuse_pyramid_accessibleInfoLog2 (m := 3) le_rfl (p := 9 / 10) (by norm_num) (by norm_num)
  have hnot2 : ¬(3 ≤ 3 ∧ 3 ≤ 6 ∧ (((3 : ℕ) : ℝ) - 1) / (3 : ℕ) < 9 / 10 ∧
      (9 / 10 : ℝ) ≤ obtuseThresholdP 3) := fun h ↦ absurd h.2.2.2 (not_le.2 hp3_lt)
  have htO2 : obtuseOptParam 3 (9 / 10) = 1 := by
    rw [obtuseOptParam_eq, ite_eq_right_iff.mpr (fun h ↦ absurd h hnot2)]
  have hacc_obt2' : Matrix.accessibleInfoLog2 (pyramidPrior 3)
      (pyramidEnsemble 3 (Real.sqrt (9 / 10)) (-Real.sqrt (qParam 3 (9 / 10)))) =
      srmInfo 3 (9 / 10) := by
    rwa [obtuseAccessibleInfo_eq, ite_eq_right_iff.mpr (fun h ↦ absurd h hnot2)] at hacc_obt2
  obtain ⟨hobt3, _, _, hacc_obt3⟩ :=
    obtuse_pyramid_accessibleInfoLog2 (m := 7) (by omega) (p := 7 / 8) (by norm_num) (by norm_num)
  have hnot3 : ¬(3 ≤ 7 ∧ 7 ≤ 6 ∧ (((7 : ℕ) : ℝ) - 1) / (7 : ℕ) < 7 / 8 ∧
      (7 / 8 : ℝ) ≤ obtuseThresholdP 7) := by omega
  have htO3 : obtuseOptParam 7 (7 / 8) = 1 := by
    rw [obtuseOptParam_eq, ite_eq_right_iff.mpr (fun h ↦ absurd h hnot3)]
  have hacc_obt3' : Matrix.accessibleInfoLog2 (pyramidPrior 7)
      (pyramidEnsemble 7 (Real.sqrt (7 / 8)) (-Real.sqrt (qParam 7 (7 / 8)))) =
      srmInfo 7 (7 / 8) := by
    rwa [obtuseAccessibleInfo_eq, ite_eq_right_iff.mpr (fun h ↦ absurd h hnot3)] at hacc_obt3
  have hf2 : IsFlatPyramid 2 (Real.sqrt (1 / 2)) (-(Real.sqrt 2)⁻¹) := by
    rw [isFlatPyramid_iff]; norm_num
  have hf3 : IsFlatPyramid 3 (Real.sqrt (2 / 3)) (-(Real.sqrt 6)⁻¹) := by
    rw [isFlatPyramid_iff]; norm_num
  have hf7 : IsFlatPyramid 7 (Real.sqrt (6 / 7)) (-(Real.sqrt 42)⁻¹) := by
    rw [isFlatPyramid_iff]; norm_num
  have hsrm_f3 : srmInfo 3 (2 / 3) < Real.logb 2 (3 / 2) := by
    have h1 := srmInfo_lt_flatAccessibleInfo (m := 3) le_rfl (by omega)
    rw [flatAccessibleInfo_of_le_six (m := 3) le_rfl (by omega),
      show (((3 : ℕ) : ℝ) - 1) / (3 : ℕ) = 2 / 3 by norm_num,
      show ((3 : ℕ) : ℝ) / 2 = 3 / 2 by norm_num] at h1
    exact h1
  have hacc_f3 : Matrix.accessibleInfoLog2 (pyramidPrior 3)
      (pyramidEnsemble 3 (Real.sqrt (2 / 3)) (-(Real.sqrt 6)⁻¹)) = Real.logb 2 (3 / 2) := by
    have h1 := (flat_pyramid_accessibleInfoLog2 hf3).1
    rwa [flatAccessibleInfo_of_le_six (m := 3) le_rfl (by omega),
      show ((3 : ℕ) : ℝ) = 3 by norm_num] at h1
  have hacc_f7 : Matrix.accessibleInfoLog2 (pyramidPrior 7)
      (pyramidEnsemble 7 (Real.sqrt (6 / 7)) (-(Real.sqrt 42)⁻¹)) =
      (5 / 7 : ℝ) * Real.logb 2 6 := by
    have h1 := (flat_pyramid_accessibleInfoLog2 hf7).1
    rw [flatAccessibleInfo_of_ge_seven (m := 7) le_rfl,
      show (((7 : ℕ) : ℝ) - 2) / (7 : ℕ) = 5 / 7 by norm_num,
      show ((7 : ℕ) : ℝ) - 1 = 6 by norm_num] at h1
    exact h1
  exact ⟨⟨hort, ort_pyramid_accessibleInfoLog2 hort⟩,
    ⟨horth, orthogonal_pyramid_accessibleInfoLog2 horth⟩,
    ⟨hac1, htA1, hacc_ac1⟩, ⟨hac2, htA2, hacc_ac2'⟩,
    ⟨hobt1, hlt_tO1, hsrm_obt1, hacc_obt1⟩,
    ⟨hobt2, htO2, hacc_obt2'⟩, ⟨hobt3, htO3, hacc_obt3'⟩,
    ⟨hf2, flat_two_accessibleInfoLog2 hf2⟩,
    ⟨hf3, hsrm_f3, hacc_f3⟩,
    ⟨hf7, hacc_f7⟩⟩

end TableAndNonVacuity

end Papers.arxiv_2606_14698

end

end
