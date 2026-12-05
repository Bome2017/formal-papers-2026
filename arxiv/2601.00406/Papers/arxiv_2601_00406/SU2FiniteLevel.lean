module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simran Sain, Siddharth Dwivedi,
   "Large-party limit of topological entanglement entropy in Chern-Simons theory",
   arXiv:2601.00406 (v1), https://arxiv.org/abs/2601.00406, DOI:
   https://doi.org/10.1007/JHEP05(2026)295. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.CategoryTheory.ModularTensorExtension.AffineSl2Modularity
public import Papers.arxiv_2601_00406.GaussSumPositivity
public import Papers.arxiv_2601_00406.LargePartyLimit

import Mathlib.Analysis.Complex.Trigonometric

/-!
# Finite-Level $SU(2)_k$ Large-Party Entanglement Entropy (Section 2.2 & 2.2.1)

Formalization under standard Lean axioms of Section 2.2 and Section 2.2.1 of Sain and Dwivedi
(`arXiv:2601.00406v1`):

* Classification of Abelian anyons in `sl2ModularFusionRing k` (`0` and `Fin.last k`: `2`
  for `k ≥ 1`, `1` for `k = 0`).
* Eq. (2.20) modular $T$-matrix (`su2TEntry`), unitary $S$-matrix matching `sl2SMatrixKP`, and Eqs.
  (2.21)–(2.23) amplitudes `su2L0`, `su2Lk` and sector weights `su2M0`, `su2Mk`.
* Exact identification of `su2L0 ± su2Lk` with `oddResidueTrigSum` and `evenResidueTrigSum`,
  proving `0 < su2M0 k n + su2Mk k n` for every `k ≥ 1` and `n : ℕ`.
* **Result-3**: maximal entanglement ($\mathrm{EE}_{\mathrm{LP}} = \ln 2$) for odd $n$ ($k \ge 1$)
  and separability ($\mathrm{EE}_{\mathrm{LP}} = 0$) for even $n$ and odd $k$.
* Concrete boundary counterexample `su2_level_zero_counterexample` at $k = 0$, where only one
  Abelian sector exists and $\mathrm{EE}_{\mathrm{LP}} = 0 \ne \ln 2$ even for odd $n$.
-/

public section

noncomputable section

namespace Papers.arxiv_2601_00406

open CategoryTheory Complex Filter Matrix
open scoped BigOperators Real Topology

/-! ### 1. Abelian Anyons of $SU(2)_k$ -/

section SU2AbelianAnyons

private lemma sin_div_sin_gt_one_of_interior {K m : ℕ} (hm1 : 1 < m) (hmK : m < K - 1) :
    1 < Real.sin (Real.pi * (m : ℝ) / (K : ℝ)) / Real.sin (Real.pi / (K : ℝ)) := by
  have hK4 : 4 ≤ K := by omega
  have hKpos : (0 : ℝ) < K := by positivity
  have hθ0_pos : 0 < Real.pi / (K : ℝ) := div_pos Real.pi_pos hKpos
  have hsin0_pos : 0 < Real.sin (Real.pi / (K : ℝ)) := by
    refine Real.sin_pos_of_pos_of_lt_pi hθ0_pos ?_
    rw [div_lt_iff₀ hKpos]
    simpa using mul_lt_mul_of_pos_left (by exact_mod_cast (by omega : 1 < K) : (1 : ℝ) < K)
      Real.pi_pos
  refine (one_lt_div hsin0_pos).mpr ?_
  by_cases hhalf : 2 * m ≤ K
  · refine Real.sin_lt_sin_of_lt_of_le_pi_div_two ?_ ?_ ?_
    · exact le_trans (by linarith [Real.pi_pos]) hθ0_pos.le
    · rw [div_le_div_iff₀ hKpos two_pos]
      have hmK' : (2 : ℝ) * m ≤ K := by exact_mod_cast hhalf
      nlinarith [Real.pi_pos]
    · exact div_lt_div_of_pos_right
        (lt_mul_of_one_lt_right Real.pi_pos (by exact_mod_cast hm1)) hKpos
  · let m' : ℕ := K - m
    have hm'1 : 1 < m' := by omega
    have hm'half : 2 * m' ≤ K := by omega
    have hpi_sub : Real.sin (Real.pi * (m : ℝ) / (K : ℝ)) =
        Real.sin (Real.pi * (m' : ℝ) / (K : ℝ)) := by
      rw [← Real.sin_pi_sub]
      congr 1; simp only [m']; rw [Nat.cast_sub (by omega : m ≤ K)]
      field_simp [hKpos.ne']
    rw [hpi_sub]
    refine Real.sin_lt_sin_of_lt_of_le_pi_div_two ?_ ?_ ?_
    · exact le_trans (by linarith [Real.pi_pos]) hθ0_pos.le
    · rw [div_le_div_iff₀ hKpos two_pos]
      have hmK' : (2 : ℝ) * m' ≤ K := by exact_mod_cast hm'half
      nlinarith [Real.pi_pos]
    · exact div_lt_div_of_pos_right
        (lt_mul_of_one_lt_right Real.pi_pos (by exact_mod_cast hm'1)) hKpos

/-- Characterization of `Fin.last k` as the reflection of `0` in `sl2Alcove k`. -/
theorem zero_rev_eq_finLast (k : ℕ) : (0 : sl2Alcove k).rev = Fin.last k := by
  ext; simp [Fin.rev, Fin.last]

/-- The reflection of `Fin.last k` is `0` in `sl2Alcove k`. -/
theorem finLast_rev_eq_zero (k : ℕ) : (Fin.last k : sl2Alcove k).rev = 0 := by
  ext; simp [Fin.rev, Fin.last]

/-- An $SU(2)_k$ representation has quantum dimension $1$ iff it is $[0]$ or $[k]$. -/
theorem sl2QDim_eq_one_iff (k : ℕ) (j : sl2Alcove k) :
    sl2QDim k j = 1 ↔ j = 0 ∨ j = Fin.last k := by
  constructor
  · intro hq
    by_contra hnot
    rw [not_or] at hnot
    have hj0 : 0 < j.1 := Fin.pos_of_ne_zero hnot.1
    have hjk : j.1 < k := lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt)
      (fun h ↦ hnot.2 (Fin.ext (by simp [Fin.last, h])))
    have hgt := sin_div_sin_gt_one_of_interior (K := k + 2) (m := j.1 + 1) (by omega) (by omega)
    rw [← show ((k : ℝ) + 2) = ((k + 2 : ℕ) : ℝ) by push_cast; rfl,
      ← show ((j.1 : ℝ) + 1) = ((j.1 + 1 : ℕ) : ℝ) by push_cast; rfl,
      ← sl2QDim_eq_div_sin] at hgt
    linarith
  · rintro (rfl | rfl)
    · exact sl2QDim_zero k
    · rw [sl2QDim_def, ← zero_rev_eq_finLast, sl2SMatrix_symm, sl2SMatrix_reflect,
        Fin.val_zero, pow_zero, one_mul, sl2SMatrix_zero_left, sl2QDim_zero]

/-- Exact characterization of the Abelian anyons of $SU(2)_k$: $\{[0], [k]\}$. -/
theorem abelianAnyons_sl2 (k : ℕ) :
    abelianAnyons (sl2ModularFusionRing k) = {0, Fin.last k} := by
  ext j
  simp only [mem_abelianAnyons_iff, sl2ModularFusionRing_qdim, sl2QDim_eq_one_iff,
    Finset.mem_insert, Finset.mem_singleton]

/-- At any positive level $k \ge 1$, $SU(2)_k$ has exactly $2$ Abelian anyons. -/
theorem card_abelianAnyons_sl2 (k : ℕ) (hk : 1 ≤ k) :
    (abelianAnyons (sl2ModularFusionRing k)).card = 2 := by
  rw [abelianAnyons_sl2, Finset.card_pair]
  intro h; have hval := congrArg Fin.val h; simp [Fin.last] at hval; omega

/-- At level $k = 0$, $SU(2)_0$ has only $1$ Abelian anyon since $[0] = [k]$. -/
theorem abelianAnyons_sl2_zero :
    abelianAnyons (sl2ModularFusionRing 0) = {0} := by
  rw [abelianAnyons_sl2, show (Fin.last 0 : sl2Alcove 0) = 0 from rfl, Finset.pair_eq_singleton]

/-- At level $k = 0$, the cardinality of `abelianAnyons` is `1`. -/
theorem card_abelianAnyons_sl2_zero :
    (abelianAnyons (sl2ModularFusionRing 0)).card = 1 := by
  rw [abelianAnyons_sl2_zero, Finset.card_singleton]

end SU2AbelianAnyons

/-! ### 2. Modular Matrices, $L_0, L_k$, $M_0, M_k$, and Nonvanishing -/

section SU2Weights

/-- The unitary $S$-matrix of `sl2ModularFusionRing k` coincides with the real Kac-Peterson
$S$-matrix `sl2SMatrixKP k` (Eq. (2.20)). -/
theorem unitarySMatrix_sl2 (k : ℕ) (a b : sl2Alcove k) :
    unitarySMatrix (sl2ModularFusionRing k) a b = (sl2SMatrixKP k a b : ℂ) := by
  have hsum : (sl2ModularFusionRing k).globalDim = (sl2SMatrixKP k 0 0 ^ 2)⁻¹ := by
    rw [ModularFusionRing.globalDim_def]
    have heq : ∑ j : sl2Alcove k, (sl2ModularFusionRing k).qdim j ^ 2 =
        (∑ j : sl2Alcove k, sl2SMatrixKP k 0 j * sl2SMatrixKP k 0 j) *
          (sl2SMatrixKP k 0 0 ^ 2)⁻¹ := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [sl2ModularFusionRing_qdim, sl2QDim_def, sl2SMatrix_def]; ring
    rw [heq, sl2SMatrixKP_orthog k 0 0]; simp only [↓reduceIte, one_mul]
  have hsqrt : Real.sqrt (sl2ModularFusionRing k).globalDim = (sl2SMatrixKP k 0 0)⁻¹ := by
    rw [hsum, Real.sqrt_inv, Real.sqrt_sq (sl2SMatrixKP_zero_zero_pos k).le]
  rw [unitarySMatrix_apply, hsqrt, Complex.ofReal_inv, inv_inv,
    sl2ModularFusionRing_sMatrix, sl2SMatrix_def, Complex.ofReal_div]
  have hne : (sl2SMatrixKP k 0 0 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (sl2SMatrixKP_zero_zero_ne_zero k)
  exact mul_div_cancel₀ _ hne

/-- Eq. (2.20): the diagonal modular $\mathcal{T}$-matrix entry for $SU(2)_k$,
$\mathcal{T}_{aa} = \exp(i\pi a(a+2)/(2(k+2))) \exp(-i\pi k/(4(k+2)))$. -/
def su2TEntry (k : ℕ) (a : sl2Alcove k) : ℂ :=
  Complex.exp (-Complex.I * Real.pi * (k : ℂ) / (4 * ((k : ℂ) + 2))) * sl2Twist k a

/-- Definitional unfolding of `su2TEntry`. -/
theorem su2TEntry_def (k : ℕ) (a : sl2Alcove k) :
    su2TEntry k a =
      Complex.exp (-Complex.I * Real.pi * (k : ℂ) / (4 * ((k : ℂ) + 2))) * sl2Twist k a := by
  rfl

/-- Explicit exponential formula matching Eq. (2.20) literally. -/
theorem su2TEntry_eq_exp (k : ℕ) (a : sl2Alcove k) :
    su2TEntry k a =
      Complex.exp (Complex.I * Real.pi * (a.1 : ℂ) * ((a.1 : ℂ) + 2) / (2 * ((k : ℂ) + 2))) *
        Complex.exp (-Complex.I * Real.pi * (k : ℂ) / (4 * ((k : ℂ) + 2))) := by
  rw [su2TEntry_def, sl2Twist_def, mul_comm]; congr 2; ring

/-- Unitarity of `su2TEntry`: `‖su2TEntry k a‖ = 1`. -/
@[simp] theorem norm_su2TEntry (k : ℕ) (a : sl2Alcove k) : ‖su2TEntry k a‖ = 1 := by
  rw [su2TEntry_def, norm_mul, norm_sl2Twist, mul_one]
  rw [show -I * (Real.pi : ℂ) * (k : ℂ) / (4 * ((k : ℂ) + 2)) =
      (((-Real.pi * (k : ℝ) / (4 * ((k : ℝ) + 2)) : ℝ) : ℂ) * I) by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

/-- Simplification of `su2TEntry k a` in terms of `b = a + 1`:
`exp(-i π / 4) * exp(i π (a + 1)² / (2 (k + 2)))`. -/
theorem su2TEntry_eq_exp_sq (k : ℕ) (a : sl2Alcove k) :
    su2TEntry k a = Complex.exp (-Complex.I * Real.pi / 4) *
      Complex.exp (Complex.I * Real.pi * ((a.1 : ℂ) + 1) ^ 2 / (2 * ((k : ℂ) + 2))) := by
  rw [su2TEntry_eq_exp, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  have hk2 : ((k : ℂ) + 2) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < (k : ℝ) + 2).ne'
  field_simp [hk2]; ring

/-- Trivial-sector amplitude $L_0 = (\mathcal{S}^* \mathcal{T}^n \mathcal{S})_{00}$ (Eq. (2.21)). -/
def su2L0 (k n : ℕ) : ℂ :=
  torusLinkEntryAmplitude (sl2ModularFusionRing k) 1 (fun a ↦ su2TEntry k a ^ n) 0

/-- Definitional unfolding of `su2L0`. -/
theorem su2L0_def (k n : ℕ) :
    su2L0 k n =
      torusLinkEntryAmplitude (sl2ModularFusionRing k) 1 (fun a ↦ su2TEntry k a ^ n) 0 := by
  rfl

/-- Spin-$k/2$-sector amplitude $L_k = (\mathcal{S}^* \mathcal{T}^n \mathcal{S})_{k0}$
(Eq. (2.21)). -/
def su2Lk (k n : ℕ) : ℂ :=
  torusLinkEntryAmplitude (sl2ModularFusionRing k) 1 (fun a ↦ su2TEntry k a ^ n) (Fin.last k)

/-- Definitional unfolding of `su2Lk`. -/
theorem su2Lk_def (k n : ℕ) :
    su2Lk k n =
      torusLinkEntryAmplitude (sl2ModularFusionRing k) 1 (fun a ↦ su2TEntry k a ^ n)
        (Fin.last k) := by
  rfl

/-- Trivial-sector weight $M_0 = |L_0|^2$ (Eqs. (2.17), (2.21)). -/
def su2M0 (k n : ℕ) : ℝ :=
  sectorWeight (sl2ModularFusionRing k) 1 (fun a ↦ su2TEntry k a ^ n) 0

/-- Definitional unfolding of `su2M0`. -/
theorem su2M0_def (k n : ℕ) :
    su2M0 k n = sectorWeight (sl2ModularFusionRing k) 1 (fun a ↦ su2TEntry k a ^ n) 0 := by rfl

/-- Relation `su2M0 k n = ‖su2L0 k n‖ ^ 2`. -/
theorem su2M0_eq_norm_sq (k n : ℕ) : su2M0 k n = ‖su2L0 k n‖ ^ 2 := by
  rw [su2M0_def, su2L0_def, sectorWeight_apply]

/-- Spin-$k/2$-sector weight $M_k = |L_k|^2$ (Eqs. (2.17), (2.21)). -/
def su2Mk (k n : ℕ) : ℝ :=
  sectorWeight (sl2ModularFusionRing k) 1 (fun a ↦ su2TEntry k a ^ n) (Fin.last k)

/-- Definitional unfolding of `su2Mk`. -/
theorem su2Mk_def (k n : ℕ) :
    su2Mk k n =
      sectorWeight (sl2ModularFusionRing k) 1 (fun a ↦ su2TEntry k a ^ n) (Fin.last k) := by
  rfl

/-- Relation `su2Mk k n = ‖su2Lk k n‖ ^ 2`. -/
theorem su2Mk_eq_norm_sq (k n : ℕ) : su2Mk k n = ‖su2Lk k n‖ ^ 2 := by
  rw [su2Mk_def, su2Lk_def, sectorWeight_apply]

/-- Eq. (2.22): $L_0 = \sum_{a=0}^k \mathcal{S}_{0a}^2 \mathcal{T}_{aa}^n$. -/
theorem su2L0_eq_sum (k n : ℕ) :
    su2L0 k n = ∑ a : sl2Alcove k, (sl2SMatrixKP k 0 a : ℂ) ^ 2 * su2TEntry k a ^ n := by
  rw [su2L0_def, torusLinkEntryAmplitude_eq_sum]
  refine Finset.sum_congr rfl fun Q _ ↦ ?_
  rw [Fintype.sum_eq_single Q (fun R hR ↦ by simp [Matrix.one_apply_ne hR.symm])]
  simp only [Matrix.one_apply_eq, mul_one, sl2ModularFusionRing_unit, unitarySMatrix_sl2,
    Complex.star_def, Complex.conj_ofReal, sl2SMatrixKP_symm k 0 Q]
  ring

/-- Eq. (2.22): $L_k = \sum_{a=0}^k (-1)^a \mathcal{S}_{0a}^2 \mathcal{T}_{aa}^n$. -/
theorem su2Lk_eq_sum (k n : ℕ) :
    su2Lk k n =
      ∑ a : sl2Alcove k, (-1 : ℂ) ^ a.1 * (sl2SMatrixKP k 0 a : ℂ) ^ 2 * su2TEntry k a ^ n := by
  rw [su2Lk_def, torusLinkEntryAmplitude_eq_sum]
  refine Finset.sum_congr rfl fun Q _ ↦ ?_
  rw [Fintype.sum_eq_single Q (fun R hR ↦ by simp [Matrix.one_apply_ne hR.symm])]
  simp only [Matrix.one_apply_eq, mul_one, sl2ModularFusionRing_unit, unitarySMatrix_sl2,
    Complex.star_def, Complex.conj_ofReal, ← zero_rev_eq_finLast, sl2SMatrixKP_reflect]
  push_cast; ring

/-- Quadratic simplification `su2L0 k n` indexed by `b = a + 1 ∈ Ico 1 (k + 2)`. -/
theorem su2L0_eq_sum_Ico (k n : ℕ) :
    su2L0 k n = (2 * Complex.exp (-Complex.I * Real.pi * (n : ℂ) / 4) / ((k + 2 : ℕ) : ℂ)) *
      ∑ b ∈ Finset.Ico 1 (k + 2),
        ((Real.sin (Real.pi * (b : ℝ) / ((k + 2 : ℕ) : ℝ)) ^ 2 : ℝ) : ℂ) *
          Complex.exp (Complex.I * Real.pi * (n : ℂ) * (b : ℂ) ^ 2 /
            (2 * ((k + 2 : ℕ) : ℂ))) := by
  rw [su2L0_eq_sum, Finset.mul_sum]
  refine Finset.sum_bij (fun (a : sl2Alcove k) _ ↦ a.1 + 1)
    (fun a _ ↦ by have := a.isLt; rw [Finset.mem_Ico]; omega)
    (fun _ _ _ _ h ↦ Fin.ext (Nat.succ.inj h)) (fun b hb ↦ by
      rw [Finset.mem_Ico] at hb; exact ⟨⟨b - 1, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩)
    (fun a _ ↦ ?_)
  simp only [Nat.cast_add, Nat.cast_ofNat, sl2SMatrixKP_def, Fin.val_zero, Nat.cast_zero, zero_add,
    mul_one, su2TEntry_eq_exp_sq, mul_pow, ← Complex.exp_nat_mul]
  rw [Complex.ofReal_mul, mul_pow, ← Complex.ofReal_pow,
    Real.sq_sqrt (div_nonneg zero_le_two (by positivity)), Complex.ofReal_div]
  have he1 : Complex.exp ((n : ℂ) * (-I * (Real.pi : ℂ) / 4)) =
      Complex.exp (-I * (Real.pi : ℂ) * (n : ℂ) / 4) := by congr 1; ring
  have he2 : Complex.exp ((n : ℂ) * (I * (Real.pi : ℂ) * ((a.1 : ℂ) + 1) ^ 2 /
        (2 * ((k : ℂ) + 2)))) =
      Complex.exp (I * (Real.pi : ℂ) * (n : ℂ) * ((a.1 : ℂ) + 1) ^ 2 /
        (2 * ((k : ℂ) + 2))) := by congr 1; ring
  rw [he1, he2]; push_cast; ring

/-- Quadratic simplification `su2Lk k n` indexed by `b = a + 1 ∈ Ico 1 (k + 2)`. -/
theorem su2Lk_eq_sum_Ico (k n : ℕ) :
    su2Lk k n = -(2 * Complex.exp (-Complex.I * Real.pi * (n : ℂ) / 4) / ((k + 2 : ℕ) : ℂ)) *
      ∑ b ∈ Finset.Ico 1 (k + 2), (-1 : ℂ) ^ b *
        ((Real.sin (Real.pi * (b : ℝ) / ((k + 2 : ℕ) : ℝ)) ^ 2 : ℝ) : ℂ) *
          Complex.exp (Complex.I * Real.pi * (n : ℂ) * (b : ℂ) ^ 2 /
            (2 * ((k + 2 : ℕ) : ℂ))) := by
  rw [su2Lk_eq_sum, Finset.mul_sum]
  refine Finset.sum_bij (fun (a : sl2Alcove k) _ ↦ a.1 + 1)
    (fun a _ ↦ by have := a.isLt; rw [Finset.mem_Ico]; omega)
    (fun _ _ _ _ h ↦ Fin.ext (Nat.succ.inj h)) (fun b hb ↦ by
      rw [Finset.mem_Ico] at hb; exact ⟨⟨b - 1, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩)
    (fun a _ ↦ ?_)
  simp only [Nat.cast_add, Nat.cast_ofNat, sl2SMatrixKP_def, Fin.val_zero, Nat.cast_zero, zero_add,
    mul_one, su2TEntry_eq_exp_sq, mul_pow, ← Complex.exp_nat_mul]
  rw [Complex.ofReal_mul, mul_pow, ← Complex.ofReal_pow,
    Real.sq_sqrt (div_nonneg zero_le_two (by positivity)), Complex.ofReal_div]
  have he1 : Complex.exp ((n : ℂ) * (-I * (Real.pi : ℂ) / 4)) =
      Complex.exp (-I * (Real.pi : ℂ) * (n : ℂ) / 4) := by congr 1; ring
  have he2 : Complex.exp ((n : ℂ) * (I * (Real.pi : ℂ) * ((a.1 : ℂ) + 1) ^ 2 /
        (2 * ((k : ℂ) + 2)))) =
      Complex.exp (I * (Real.pi : ℂ) * (n : ℂ) * ((a.1 : ℂ) + 1) ^ 2 /
        (2 * ((k : ℂ) + 2))) := by congr 1; ring
  have hsign : -(-1 : ℂ) ^ (a.1 + 1) = (-1 : ℂ) ^ a.1 := by rw [pow_succ]; ring
  rw [he1, he2]; simp only [Nat.cast_one]; symm
  calc -(2 * Complex.exp (-I * (Real.pi : ℂ) * (n : ℂ) / 4) / ((k : ℂ) + 2)) *
        ((-1 : ℂ) ^ (a.1 + 1) *
          ((Real.sin (Real.pi * ((a.1 : ℝ) + 1) / ((k : ℝ) + 2)) ^ 2 : ℝ) : ℂ) *
          Complex.exp (I * (Real.pi : ℂ) * (n : ℂ) * ((a.1 : ℂ) + 1) ^ 2 /
            (2 * ((k : ℂ) + 2))))
      = (-(-1 : ℂ) ^ (a.1 + 1)) * (2 / ((k : ℂ) + 2) *
          ((Real.sin (Real.pi * ((a.1 : ℝ) + 1) / ((k : ℝ) + 2)) ^ 2 : ℝ) : ℂ) *
          (Complex.exp (-I * (Real.pi : ℂ) * (n : ℂ) / 4) *
            Complex.exp (I * (Real.pi : ℂ) * (n : ℂ) * ((a.1 : ℂ) + 1) ^ 2 /
              (2 * ((k : ℂ) + 2))))) := by ring
    _ = _ := by rw [hsign]; push_cast; ring

/-- Eq. (2.23), first equation: trigonometric formula for $L_0$ in terms of `a = 0..k`. -/
theorem su2L0_eq_sum_sinSq (k n : ℕ) :
    su2L0 k n =
      (2 * Complex.exp (-Complex.I * Real.pi * (n : ℂ) * (k : ℂ) / (4 * ((k : ℂ) + 2))) /
          ((k : ℂ) + 2)) *
        ∑ a : sl2Alcove k,
          ((Real.sin (Real.pi * ((a.1 : ℝ) + 1) / ((k : ℝ) + 2)) ^ 2 : ℝ) : ℂ) *
            Complex.exp (Complex.I * Real.pi * (n : ℂ) * (a.1 : ℂ) * ((a.1 : ℂ) + 2) /
              (2 * ((k : ℂ) + 2))) := by
  rw [su2L0_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [sl2SMatrixKP_def, Fin.val_zero, Nat.cast_zero, zero_add, mul_one, su2TEntry_eq_exp,
    mul_pow, ← Complex.exp_nat_mul]
  rw [Complex.ofReal_mul, mul_pow, ← Complex.ofReal_pow,
    Real.sq_sqrt (div_nonneg zero_le_two (by positivity)), Complex.ofReal_div]
  have he1 : Complex.exp ((n : ℂ) * (I * (Real.pi : ℂ) * (a.1 : ℂ) * ((a.1 : ℂ) + 2) /
        (2 * ((k : ℂ) + 2)))) =
      Complex.exp (I * (Real.pi : ℂ) * (n : ℂ) * (a.1 : ℂ) * ((a.1 : ℂ) + 2) /
        (2 * ((k : ℂ) + 2))) := by congr 1; ring
  have he2 : Complex.exp ((n : ℂ) * (-I * (Real.pi : ℂ) * (k : ℂ) / (4 * ((k : ℂ) + 2)))) =
      Complex.exp (-I * (Real.pi : ℂ) * (n : ℂ) * (k : ℂ) / (4 * ((k : ℂ) + 2))) := by
    congr 1; ring
  rw [he1, he2]; push_cast; ring

/-- Eq. (2.23), second equation: trigonometric formula for $L_k$ in terms of `a = 0..k`. -/
theorem su2Lk_eq_sum_sinSq (k n : ℕ) :
    su2Lk k n =
      (2 * Complex.exp (-Complex.I * Real.pi * (n : ℂ) * (k : ℂ) / (4 * ((k : ℂ) + 2))) /
          ((k : ℂ) + 2)) *
        ∑ a : sl2Alcove k,
          (-1 : ℂ) ^ a.1 *
            ((Real.sin (Real.pi * ((a.1 : ℝ) + 1) / ((k : ℝ) + 2)) ^ 2 : ℝ) : ℂ) *
            Complex.exp (Complex.I * Real.pi * (n : ℂ) * (a.1 : ℂ) * ((a.1 : ℂ) + 2) /
              (2 * ((k : ℂ) + 2))) := by
  rw [su2Lk_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [sl2SMatrixKP_def, Fin.val_zero, Nat.cast_zero, zero_add, mul_one, su2TEntry_eq_exp,
    mul_pow, ← Complex.exp_nat_mul]
  rw [Complex.ofReal_mul, mul_pow, ← Complex.ofReal_pow,
    Real.sq_sqrt (div_nonneg zero_le_two (by positivity)), Complex.ofReal_div]
  have he1 : Complex.exp ((n : ℂ) * (I * (Real.pi : ℂ) * (a.1 : ℂ) * ((a.1 : ℂ) + 2) /
        (2 * ((k : ℂ) + 2)))) =
      Complex.exp (I * (Real.pi : ℂ) * (n : ℂ) * (a.1 : ℂ) * ((a.1 : ℂ) + 2) /
        (2 * ((k : ℂ) + 2))) := by congr 1; ring
  have he2 : Complex.exp ((n : ℂ) * (-I * (Real.pi : ℂ) * (k : ℂ) / (4 * ((k : ℂ) + 2)))) =
      Complex.exp (-I * (Real.pi : ℂ) * (n : ℂ) * (k : ℂ) / (4 * ((k : ℂ) + 2))) := by
    congr 1; ring
  rw [he1, he2]; push_cast; ring

/-- For every level $k \ge 1$, the Abelian total weight equals `su2M0 k n + su2Mk k n`. -/
theorem abelianTotalWeight_sl2 (k n : ℕ) (hk : 1 ≤ k) :
    abelianTotalWeight (sl2ModularFusionRing k) 1 (fun a ↦ su2TEntry k a ^ n) =
      su2M0 k n + su2Mk k n := by
  rw [abelianTotalWeight_def, abelianAnyons_sl2, Finset.sum_pair]
  · rfl
  · intro h; have hval := congrArg Fin.val h; simp [Fin.last] at hval; omega

private noncomputable def bTerm (K n b : ℕ) : ℂ :=
  ((Real.sin (Real.pi * (b : ℝ) / (K : ℝ)) ^ 2 : ℝ) : ℂ) *
    Complex.exp (Complex.I * Real.pi * (n : ℂ) * (b : ℂ) ^ 2 / (2 * (K : ℂ)))

private lemma su2L0_eq_sum_bTerm (k n : ℕ) :
    su2L0 k n = (2 * Complex.exp (-Complex.I * Real.pi * (n : ℂ) / 4) / ((k + 2 : ℕ) : ℂ)) *
      ∑ b ∈ Finset.Ico 1 (k + 2), bTerm (k + 2) n b :=
  su2L0_eq_sum_Ico k n

private lemma su2Lk_eq_sum_bTerm (k n : ℕ) :
    su2Lk k n = -(2 * Complex.exp (-Complex.I * Real.pi * (n : ℂ) / 4) / ((k + 2 : ℕ) : ℂ)) *
      ∑ b ∈ Finset.Ico 1 (k + 2), (-1 : ℂ) ^ b * bTerm (k + 2) n b := by
  simpa only [bTerm, mul_assoc] using su2Lk_eq_sum_Ico k n

private lemma bTerm_zero (K n : ℕ) : bTerm K n 0 = 0 := by simp [bTerm]

private lemma bTerm_self {K : ℕ} (hK : 0 < K) (n : ℕ) : bTerm K n K = 0 := by
  simp only [bTerm]
  rw [mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr hK.ne'), Real.sin_pi, zero_pow two_ne_zero]
  simp

private lemma bTerm_two_mul_sub {K : ℕ} (hK : 0 < K) (n : ℕ) {b : ℕ} (hb : b ≤ 2 * K) :
    bTerm K n (2 * K - b) = bTerm K n b := by
  have hKR : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  have hKC : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  have hsin : Real.sin (Real.pi * ((2 * K - b : ℕ) : ℝ) / (K : ℝ)) ^ 2 =
      Real.sin (Real.pi * (b : ℝ) / (K : ℝ)) ^ 2 := by
    rw [Nat.cast_sub hb, Nat.cast_mul, Nat.cast_ofNat,
      show Real.pi * (2 * (K : ℝ) - (b : ℝ)) / (K : ℝ) =
        2 * Real.pi - Real.pi * (b : ℝ) / (K : ℝ) by field_simp [hKR],
      Real.sin_two_pi_sub, neg_sq]
  have hexp :
      Complex.exp (I * (Real.pi : ℂ) * (n : ℂ) * ((2 * K - b : ℕ) : ℂ) ^ 2 / (2 * (K : ℂ))) =
        Complex.exp (I * (Real.pi : ℂ) * (n : ℂ) * (b : ℂ) ^ 2 / (2 * (K : ℂ))) := by
    have hdiff : I * (Real.pi : ℂ) * (n : ℂ) * ((2 * K - b : ℕ) : ℂ) ^ 2 / (2 * (K : ℂ)) =
        I * (Real.pi : ℂ) * (n : ℂ) * (b : ℂ) ^ 2 / (2 * (K : ℂ)) +
          (((n * K : ℤ) - (n * b : ℤ) : ℤ) : ℂ) * (2 * Real.pi * I) := by
      rw [Nat.cast_sub hb]; push_cast; field_simp [hKC]; ring
    rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  simp only [bTerm, hsin, hexp]

private lemma evenResidueTrigSum_eq_twice_filter (K n : ℕ) (hK : 0 < K) :
    evenResidueTrigSum n K =
      2 * ∑ b ∈ (Finset.Ico 1 K).filter Even, bTerm K n b := by
  have hterm : evenResidueTrigSum n K = ∑ j ∈ Finset.range K, bTerm K n (2 * j) := by
    rw [evenResidueTrigSum_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [bTerm]
    have harg : 2 * (Real.pi : ℂ) * I * ((n : ℤ) : ℂ) * (j : ℂ) ^ 2 / (K : ℂ) =
        I * (Real.pi : ℂ) * (n : ℂ) * ((2 * j : ℕ) : ℂ) ^ 2 / (2 * (K : ℂ)) := by
      push_cast; ring
    have hsin : Real.sin (2 * Real.pi * (j : ℝ) / (K : ℝ)) =
        Real.sin (Real.pi * ((2 * j : ℕ) : ℝ) / (K : ℝ)) := by
      congr 1; push_cast; ring
    rw [harg, hsin, mul_comm]
  rw [hterm, ← Finset.sum_filter_add_sum_filter_not (Finset.range K) (fun j ↦ 2 * j < K)]
  have h1 : ∑ j ∈ (Finset.range K).filter (fun j ↦ 2 * j < K), bTerm K n (2 * j) =
      ∑ b ∈ (Finset.Ico 1 K).filter Even, bTerm K n b := by
    rw [← Finset.sum_filter_add_sum_filter_not
      ((Finset.range K).filter (fun j ↦ 2 * j < K)) (fun j ↦ j = 0)]
    have h0 : ∑ j ∈ ((Finset.range K).filter (fun j ↦ 2 * j < K)).filter (fun j ↦ j = 0),
        bTerm K n (2 * j) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [Finset.mem_filter] at hj; simp [hj.2, bTerm_zero]
    rw [h0, zero_add]
    refine Finset.sum_bij (fun j _ ↦ 2 * j) ?_ (fun _ _ _ _ h ↦ by omega) ?_ (fun _ _ ↦ rfl)
    · intro j hj; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at hj ⊢
      exact ⟨⟨by omega, hj.1.2⟩, ⟨j, by ring⟩⟩
    · intro b hb; simp only [Finset.mem_filter, Finset.mem_Ico] at hb
      rcases hb.2 with ⟨j, rfl⟩
      refine ⟨j, ?_, by ring⟩
      simp only [Finset.mem_filter, Finset.mem_range]; refine ⟨⟨by omega, by omega⟩, by omega⟩
  have h2 : ∑ j ∈ (Finset.range K).filter (fun j ↦ ¬ (2 * j < K)), bTerm K n (2 * j) =
      ∑ b ∈ (Finset.Ico 1 K).filter Even, bTerm K n b := by
    rw [← Finset.sum_filter_add_sum_filter_not
      ((Finset.range K).filter (fun j ↦ ¬ (2 * j < K))) (fun j ↦ 2 * j = K)]
    have hmid : ∑ j ∈ ((Finset.range K).filter (fun j ↦ ¬ (2 * j < K))).filter (fun j ↦ 2 * j = K),
        bTerm K n (2 * j) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [Finset.mem_filter] at hj; rw [hj.2, bTerm_self hK]
    rw [hmid, zero_add]
    refine Finset.sum_bij (fun j _ ↦ 2 * K - 2 * j) ?_ ?_ ?_ (fun j hj ↦ ?_)
    · intro j hj; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at hj ⊢
      exact ⟨⟨by omega, by omega⟩, ⟨K - j, by omega⟩⟩
    · intro a ha b hb hab; simp only [Finset.mem_filter, Finset.mem_range] at ha hb; omega
    · intro b hb; simp only [Finset.mem_filter, Finset.mem_Ico] at hb
      rcases hb.2 with ⟨j, rfl⟩
      refine ⟨K - j, ?_, by omega⟩
      simp only [Finset.mem_filter, Finset.mem_range]; refine ⟨⟨by omega, by omega⟩, by omega⟩
    · simp only [Finset.mem_filter, Finset.mem_range] at hj
      exact (bTerm_two_mul_sub hK n (by omega : 2 * j ≤ 2 * K)).symm
  rw [h1, h2, two_mul]

private lemma oddResidueTrigSum_eq_twice_filter (K n : ℕ) (hK : 0 < K) :
    oddResidueTrigSum n K =
      2 * ∑ b ∈ (Finset.Ico 1 K).filter Odd, bTerm K n b := by
  have hterm : oddResidueTrigSum n K = ∑ j ∈ Finset.range K, bTerm K n (2 * j + 1) := by
    rw [oddResidueTrigSum_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [bTerm]
    have harg : (Real.pi : ℂ) * I * ((n : ℤ) : ℂ) * (2 * (j : ℂ) + 1) ^ 2 / (2 * (K : ℂ)) =
        I * (Real.pi : ℂ) * (n : ℂ) * ((2 * j + 1 : ℕ) : ℂ) ^ 2 / (2 * (K : ℂ)) := by
      push_cast; ring
    have hsin : Real.sin (Real.pi * (2 * (j : ℝ) + 1) / (K : ℝ)) =
        Real.sin (Real.pi * ((2 * j + 1 : ℕ) : ℝ) / (K : ℝ)) := by
      congr 1; push_cast; ring
    rw [harg, hsin, mul_comm]
  rw [hterm, ← Finset.sum_filter_add_sum_filter_not (Finset.range K) (fun j ↦ 2 * j + 1 < K)]
  have h1 : ∑ j ∈ (Finset.range K).filter (fun j ↦ 2 * j + 1 < K), bTerm K n (2 * j + 1) =
      ∑ b ∈ (Finset.Ico 1 K).filter Odd, bTerm K n b := by
    refine Finset.sum_bij (fun j _ ↦ 2 * j + 1) ?_ (fun _ _ _ _ h ↦ by omega) ?_ (fun _ _ ↦ rfl)
    · intro j hj; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at hj ⊢
      exact ⟨⟨by omega, hj.2⟩, ⟨j, by ring⟩⟩
    · intro b hb; simp only [Finset.mem_filter, Finset.mem_Ico] at hb
      rcases hb.2 with ⟨j, rfl⟩
      refine ⟨j, ?_, by ring⟩
      simp only [Finset.mem_filter, Finset.mem_range]; omega
  have h2 : ∑ j ∈ (Finset.range K).filter (fun j ↦ ¬ (2 * j + 1 < K)), bTerm K n (2 * j + 1) =
      ∑ b ∈ (Finset.Ico 1 K).filter Odd, bTerm K n b := by
    rw [← Finset.sum_filter_add_sum_filter_not
      ((Finset.range K).filter (fun j ↦ ¬ (2 * j + 1 < K))) (fun j ↦ 2 * j + 1 = K)]
    have hmid : ∑ j ∈ ((Finset.range K).filter (fun j ↦ ¬ (2 * j + 1 < K))).filter
        (fun j ↦ 2 * j + 1 = K), bTerm K n (2 * j + 1) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [Finset.mem_filter] at hj; rw [hj.2, bTerm_self hK]
    rw [hmid, zero_add]
    refine Finset.sum_bij (fun j _ ↦ 2 * K - (2 * j + 1)) ?_ ?_ ?_ (fun j hj ↦ ?_)
    · intro j hj; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at hj ⊢
      exact ⟨⟨by omega, by omega⟩, ⟨K - j - 1, by omega⟩⟩
    · intro a ha b hb hab; simp only [Finset.mem_filter, Finset.mem_range] at ha hb; omega
    · intro b hb; simp only [Finset.mem_filter, Finset.mem_Ico] at hb
      rcases hb.2 with ⟨j, rfl⟩
      refine ⟨K - j - 1, ?_, by omega⟩
      simp only [Finset.mem_filter, Finset.mem_range]; omega
    · simp only [Finset.mem_filter, Finset.mem_range] at hj
      exact (bTerm_two_mul_sub hK n (by omega : 2 * j + 1 ≤ 2 * K)).symm
  rw [h1, h2, two_mul]

/-- Exact link between `su2L0 + su2Lk` and `oddResidueTrigSum`. -/
theorem su2L0_add_su2Lk_eq_oddResidueTrigSum (k n : ℕ) :
    su2L0 k n + su2Lk k n =
      (2 * Complex.exp (-Complex.I * Real.pi * (n : ℂ) / 4) / ((k + 2 : ℕ) : ℂ)) *
        oddResidueTrigSum n (k + 2) := by
  rw [su2L0_eq_sum_bTerm, su2Lk_eq_sum_bTerm,
    oddResidueTrigSum_eq_twice_filter (k + 2) n (by omega)]
  set c : ℂ := 2 * Complex.exp (-I * (Real.pi : ℂ) * (n : ℂ) / 4) / ((k + 2 : ℕ) : ℂ)
  rw [show c * ∑ b ∈ Finset.Ico 1 (k + 2), bTerm (k + 2) n b +
      -c * ∑ b ∈ Finset.Ico 1 (k + 2), (-1 : ℂ) ^ b * bTerm (k + 2) n b =
      c * ∑ b ∈ Finset.Ico 1 (k + 2), (1 - (-1 : ℂ) ^ b) * bTerm (k + 2) n b by
    rw [neg_mul, ← sub_eq_add_neg, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1; exact Finset.sum_congr rfl fun b _ ↦ by ring]
  congr 1
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Ico 1 (k + 2)) Odd]
  have hev : ∑ b ∈ (Finset.Ico 1 (k + 2)).filter (fun b ↦ ¬ Odd b),
      (1 - (-1 : ℂ) ^ b) * bTerm (k + 2) n b = 0 := by
    refine Finset.sum_eq_zero fun b hb ↦ ?_
    rw [Finset.mem_filter, Nat.not_odd_iff_even] at hb
    rw [hb.2.neg_one_pow, sub_self, zero_mul]
  have hodd : ∑ b ∈ (Finset.Ico 1 (k + 2)).filter Odd,
      (1 - (-1 : ℂ) ^ b) * bTerm (k + 2) n b =
      2 * ∑ b ∈ (Finset.Ico 1 (k + 2)).filter Odd, bTerm (k + 2) n b := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    rw [Finset.mem_filter] at hb; rw [hb.2.neg_one_pow]; ring
  rw [hev, add_zero, hodd]

/-- Exact link between `su2L0 - su2Lk` and `evenResidueTrigSum`. -/
theorem su2L0_sub_su2Lk_eq_evenResidueTrigSum (k n : ℕ) :
    su2L0 k n - su2Lk k n =
      (2 * Complex.exp (-Complex.I * Real.pi * (n : ℂ) / 4) / ((k + 2 : ℕ) : ℂ)) *
        evenResidueTrigSum n (k + 2) := by
  rw [su2L0_eq_sum_bTerm, su2Lk_eq_sum_bTerm,
    evenResidueTrigSum_eq_twice_filter (k + 2) n (by omega)]
  set c : ℂ := 2 * Complex.exp (-I * (Real.pi : ℂ) * (n : ℂ) / 4) / ((k + 2 : ℕ) : ℂ)
  rw [show c * ∑ b ∈ Finset.Ico 1 (k + 2), bTerm (k + 2) n b -
      -c * ∑ b ∈ Finset.Ico 1 (k + 2), (-1 : ℂ) ^ b * bTerm (k + 2) n b =
      c * ∑ b ∈ Finset.Ico 1 (k + 2), (1 + (-1 : ℂ) ^ b) * bTerm (k + 2) n b by
    rw [neg_mul, sub_neg_eq_add, ← mul_add, ← Finset.sum_add_distrib]
    congr 1; exact Finset.sum_congr rfl fun b _ ↦ by ring]
  congr 1
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Ico 1 (k + 2)) Even]
  have hodd : ∑ b ∈ (Finset.Ico 1 (k + 2)).filter (fun b ↦ ¬ Even b),
      (1 + (-1 : ℂ) ^ b) * bTerm (k + 2) n b = 0 := by
    refine Finset.sum_eq_zero fun b hb ↦ ?_
    rw [Finset.mem_filter, Nat.not_even_iff_odd] at hb
    rw [hb.2.neg_one_pow, add_neg_cancel, zero_mul]
  have hev : ∑ b ∈ (Finset.Ico 1 (k + 2)).filter Even,
      (1 + (-1 : ℂ) ^ b) * bTerm (k + 2) n b =
      2 * ∑ b ∈ (Finset.Ico 1 (k + 2)).filter Even, bTerm (k + 2) n b := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    rw [Finset.mem_filter] at hb; rw [hb.2.neg_one_pow]; ring
  rw [hodd, add_zero, hev]

/-- Parallelogram identity expressing `M_0 + M_k` in terms of the two quadratic Gauss sums. -/
theorem su2M0_add_su2Mk_eq (k n : ℕ) :
    su2M0 k n + su2Mk k n =
      (2 / (((k : ℝ) + 2) ^ 2)) *
        (‖evenResidueTrigSum n (k + 2)‖ ^ 2 + ‖oddResidueTrigSum n (k + 2)‖ ^ 2) := by
  have hpara : ‖su2L0 k n + su2Lk k n‖ ^ 2 + ‖su2L0 k n - su2Lk k n‖ ^ 2 =
      2 * (‖su2L0 k n‖ ^ 2 + ‖su2Lk k n‖ ^ 2) := by
    simpa only [sq] using parallelogram_law_with_norm ℝ (su2L0 k n) (su2Lk k n)
  have hcn : ‖2 * Complex.exp (-I * (Real.pi : ℂ) * (n : ℂ) / 4) / ((k + 2 : ℕ) : ℂ)‖ =
      2 / ((k : ℝ) + 2) := by
    rw [norm_div, norm_mul,
      show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.norm_of_nonneg (by norm_num),
      show -I * (Real.pi : ℂ) * (n : ℂ) / 4 =
        (((-Real.pi * (n : ℝ) / 4 : ℝ) : ℂ) * I) by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_natCast]
    push_cast; rfl
  rw [su2L0_add_su2Lk_eq_oddResidueTrigSum, su2L0_sub_su2Lk_eq_evenResidueTrigSum,
    norm_mul, norm_mul, hcn, mul_pow, mul_pow] at hpara
  rw [div_pow] at hpara
  have hne : ((k : ℝ) + 2) ^ 2 ≠ 0 := by positivity
  rw [su2M0_eq_norm_sq, su2Mk_eq_norm_sq]
  field_simp [hne] at hpara ⊢
  linarith

/-- Nonvanishing of `M_0 + M_k` for every positive level $k \ge 1$ and $n \in \mathbb{N}$. -/
theorem su2M0_add_su2Mk_pos (k n : ℕ) (hk : 1 ≤ k) : 0 < su2M0 k n + su2Mk k n := by
  rw [su2M0_add_su2Mk_eq]
  exact mul_pos (div_pos two_pos (sq_pos_of_pos (by positivity)))
    (evenResidueTrigSum_add_oddResidueTrigSum_pos (by omega : 3 ≤ k + 2) n)

/-- Positivity of `abelianTotalWeight` for `sl2ModularFusionRing k` at every $k \ge 1$. -/
theorem abelianTotalWeight_sl2_pos (k n : ℕ) (hk : 1 ≤ k) :
    0 < abelianTotalWeight (sl2ModularFusionRing k) 1 (fun a ↦ su2TEntry k a ^ n) := by
  rw [abelianTotalWeight_sl2 k n hk]; exact su2M0_add_su2Mk_pos k n hk

end SU2Weights

/-! ### 3. Result-3 and Level-Zero Counterexample -/

section Result3

private lemma bTerm_sub {K : ℕ} (hK : 0 < K) (n : ℕ) {b : ℕ} (hb : b ≤ K) :
    bTerm K n (K - b) =
      Complex.exp (Complex.I * Real.pi * (n : ℂ) * (K : ℂ) / 2) *
        (-1 : ℂ) ^ (n * b) * bTerm K n b := by
  have hKR : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  have hKC : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  have hsin : Real.sin (Real.pi * ((K - b : ℕ) : ℝ) / (K : ℝ)) ^ 2 =
      Real.sin (Real.pi * (b : ℝ) / (K : ℝ)) ^ 2 := by
    rw [Nat.cast_sub hb, show Real.pi * ((K : ℝ) - (b : ℝ)) / (K : ℝ) =
      Real.pi - Real.pi * (b : ℝ) / (K : ℝ) by field_simp [hKR], Real.sin_pi_sub]
  have hexp_split :
      I * (Real.pi : ℂ) * (n : ℂ) * ((K - b : ℕ) : ℂ) ^ 2 / (2 * (K : ℂ)) =
        I * (Real.pi : ℂ) * (n : ℂ) * (K : ℂ) / 2 +
          (-(n * b : ℕ) : ℂ) * (Real.pi * I) +
          I * (Real.pi : ℂ) * (n : ℂ) * (b : ℂ) ^ 2 / (2 * (K : ℂ)) := by
    rw [Nat.cast_sub hb]; push_cast; field_simp [hKC]; ring
  have hexp_neg_pi : Complex.exp ((-(n * b : ℕ) : ℂ) * (Real.pi * I)) = (-1 : ℂ) ^ (n * b) := by
    rw [show (-(n * b : ℕ) : ℂ) * (Real.pi * I) = (n * b : ℕ) * (-Real.pi * I) by ring,
      Complex.exp_nat_mul]
    congr 1
    rw [show -Real.pi * I = ((-Real.pi : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.cos_pi, Real.sin_neg,
      Real.sin_pi]
    simp
  simp only [bTerm, hsin, hexp_split, Complex.exp_add, hexp_neg_pi]
  ring

private lemma sum_Ico_sub (K : ℕ) (f : ℕ → ℂ) :
    ∑ b ∈ Finset.Ico 1 K, f (K - b) = ∑ b ∈ Finset.Ico 1 K, f b :=
  Finset.sum_bij (fun b _ ↦ K - b)
    (fun b hb ↦ by rw [Finset.mem_Ico] at hb ⊢; omega)
    (fun a ha b hb h ↦ by rw [Finset.mem_Ico] at ha hb; omega)
    (fun b hb ↦ by
      rw [Finset.mem_Ico] at hb
      exact ⟨K - b, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩)
    (fun _ _ ↦ rfl)

/-- For odd $n$ and every $k \in \mathbb{N}$, $M_0 = M_k$. -/
theorem su2M0_eq_su2Mk_of_odd (k : ℕ) {n : ℕ} (hn : Odd n) : su2M0 k n = su2Mk k n := by
  have hsum : ∑ b ∈ Finset.Ico 1 (k + 2), bTerm (k + 2) n b =
      Complex.exp (I * Real.pi * (n : ℂ) * ((k + 2 : ℕ) : ℂ) / 2) *
        ∑ b ∈ Finset.Ico 1 (k + 2), (-1 : ℂ) ^ b * bTerm (k + 2) n b := by
    rw [← sum_Ico_sub (k + 2) (fun b ↦ bTerm (k + 2) n b), Finset.mul_sum]
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    rw [Finset.mem_Ico] at hb
    rw [bTerm_sub (by omega : 0 < k + 2) n hb.2.le, pow_mul, hn.neg_one_pow, mul_assoc]
  have hL : su2L0 k n =
      (-Complex.exp (I * Real.pi * (n : ℂ) * ((k + 2 : ℕ) : ℂ) / 2)) * su2Lk k n := by
    rw [su2L0_eq_sum_bTerm, su2Lk_eq_sum_bTerm, hsum]; ring
  have hnorm : ‖-Complex.exp (I * Real.pi * (n : ℂ) * ((k + 2 : ℕ) : ℂ) / 2)‖ = 1 := by
    rw [norm_neg, show I * (Real.pi : ℂ) * (n : ℂ) * ((k + 2 : ℕ) : ℂ) / 2 =
        (((Real.pi * (n : ℝ) * ((k + 2 : ℕ) : ℝ) / 2 : ℝ) : ℂ) * I) by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  rw [su2M0_eq_norm_sq, su2Mk_eq_norm_sq, hL, norm_mul, hnorm, one_mul]

/-- For odd $n$ and $k \ge 1$, the Abelian sector weights satisfy $M_0 = M_k > 0$. -/
theorem su2M0_pos_of_odd (k : ℕ) (hk : 1 ≤ k) {n : ℕ} (hn : Odd n) : 0 < su2M0 k n := by
  have htot := su2M0_add_su2Mk_pos k n hk
  rw [← su2M0_eq_su2Mk_of_odd k hn] at htot
  linarith

/-- For odd $n$ and $k \ge 1$, the surviving eigenvalues are $\lambda_0 = \lambda_k = 1/2$. -/
theorem lpEigenvalue_su2_of_odd (k : ℕ) (hk : 1 ≤ k) {n : ℕ} (hn : Odd n) :
    lpEigenvalue (sl2ModularFusionRing k) 1 (fun a ↦ su2TEntry k a ^ n) 0 = 1 / 2 ∧
      lpEigenvalue (sl2ModularFusionRing k) 1 (fun a ↦ su2TEntry k a ^ n) (Fin.last k) = 1 / 2 := by
  have h0_mem : (0 : sl2Alcove k) ∈ abelianAnyons (sl2ModularFusionRing k) := by
    rw [abelianAnyons_sl2]; simp
  have hk_mem : (Fin.last k : sl2Alcove k) ∈ abelianAnyons (sl2ModularFusionRing k) := by
    rw [abelianAnyons_sl2]; simp
  have hm := su2M0_eq_su2Mk_of_odd k hn
  have hmpos := su2M0_pos_of_odd k hk hn
  rw [lpEigenvalue_of_mem_abelian _ _ _ h0_mem, lpEigenvalue_of_mem_abelian _ _ _ hk_mem,
    abelianTotalWeight_sl2 k n hk]
  change su2M0 k n / (su2M0 k n + su2Mk k n) = 1 / 2 ∧
    su2Mk k n / (su2M0 k n + su2Mk k n) = 1 / 2
  rw [← hm]
  constructor <;> · field_simp [hmpos.ne']; ring

/-- **Result-3 (First Bullet)**: for odd $n$ and $k \ge 1$, $\mathrm{EE}_{\mathrm{LP}} = \ln 2$. -/
theorem largePartyEntropy_su2_of_odd (k : ℕ) (hk : 1 ≤ k) {n : ℕ} (hn : Odd n) :
    largePartyEntropy (sl2ModularFusionRing k) 1 (fun a ↦ su2TEntry k a ^ n) = Real.log 2 := by
  rw [largePartyEntropy_eq_log_card_of_const_abelianWeight _ _ _
    (abelianTotalWeight_sl2_pos k n hk)]
  · rw [card_abelianAnyons_sl2 k hk]; norm_num
  · intro P hP Q hQ
    rw [abelianAnyons_sl2, Finset.mem_insert, Finset.mem_singleton] at hP hQ
    have hm := su2M0_eq_su2Mk_of_odd k hn
    rcases hP with rfl | rfl <;> rcases hQ with rfl | rfl
    · rfl
    · exact hm
    · exact hm.symm
    · rfl

/-- When $k$ is odd and $n \equiv 2 \pmod 4$, $M_0 = 0$. -/
theorem su2M0_eq_zero_of_mod_four_eq_two {k n : ℕ} (hk : Odd k) (hn : n % 4 = 2) :
    su2M0 k n = 0 := by
  have hKodd : Odd (k + 2) := by rcases hk with ⟨t, rfl⟩; exact ⟨t + 1, by ring⟩
  let m : ℕ := n / 2
  have hm_odd : Odd m := ⟨n / 4, by dsimp [m]; omega⟩
  have hn_eq : n = 2 * m := by dsimp [m]; omega
  have hexp : Complex.exp (I * Real.pi * (n : ℂ) * ((k + 2 : ℕ) : ℂ) / 2) = -1 := by
    rw [hn_eq, show I * (Real.pi : ℂ) * ((2 * m : ℕ) : ℂ) * ((k + 2 : ℕ) : ℂ) / 2 =
        ((m * (k + 2) : ℕ) : ℂ) * (Real.pi * I) by push_cast; ring,
      Complex.exp_nat_mul]
    have hpi : Complex.exp (Real.pi * I) = -1 := by
      rw [show (Real.pi : ℂ) * I = ((Real.pi : ℝ) : ℂ) * I from rfl, Complex.exp_mul_I,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi, Real.sin_pi]; simp
    rw [hpi, (hm_odd.mul hKodd).neg_one_pow]
  have hsum : ∑ b ∈ Finset.Ico 1 (k + 2), bTerm (k + 2) n b =
      -∑ b ∈ Finset.Ico 1 (k + 2), bTerm (k + 2) n b := by
    conv_lhs => rw [← sum_Ico_sub (k + 2) (fun b ↦ bTerm (k + 2) n b)]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    rw [Finset.mem_Ico] at hb
    rw [bTerm_sub (by omega : 0 < k + 2) n hb.2.le, hexp,
      show (-1 : ℂ) ^ (n * b) = 1 from by
        rw [hn_eq, mul_assoc, pow_mul]; norm_num,
      mul_one, neg_one_mul]
  have h0 : ∑ b ∈ Finset.Ico 1 (k + 2), bTerm (k + 2) n b = 0 :=
    mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0) (by linear_combination hsum)
  have hL0 : su2L0 k n = 0 := by rw [su2L0_eq_sum_bTerm, h0, mul_zero]
  rw [su2M0_eq_norm_sq, hL0, norm_zero, sq, mul_zero]

/-- When $k$ is odd and $4 \mid n$, $M_k = 0$. -/
theorem su2Mk_eq_zero_of_four_dvd {k n : ℕ} (hk : Odd k) (hn : 4 ∣ n) :
    su2Mk k n = 0 := by
  have hKodd : Odd (k + 2) := by rcases hk with ⟨t, rfl⟩; exact ⟨t + 1, by ring⟩
  rcases hn with ⟨q, rfl⟩
  have hexp : Complex.exp (I * Real.pi * ((4 * q : ℕ) : ℂ) * ((k + 2 : ℕ) : ℂ) / 2) = 1 := by
    rw [show I * (Real.pi : ℂ) * ((4 * q : ℕ) : ℂ) * ((k + 2 : ℕ) : ℂ) / 2 =
        ((q * (k + 2) : ℤ) : ℂ) * (2 * Real.pi * I) by push_cast; ring,
      Complex.exp_int_mul_two_pi_mul_I]
  have hpow_sub : ∀ {b : ℕ}, b ≤ k + 2 → (-1 : ℂ) ^ (k + 2 - b) = -(-1 : ℂ) ^ b := by
    intro b hb
    have hsum_pow : (-1 : ℂ) ^ (k + 2 - b) * (-1 : ℂ) ^ b = -1 := by
      rw [← pow_add, Nat.sub_add_cancel hb, hKodd.neg_one_pow]
    calc (-1 : ℂ) ^ (k + 2 - b) = ((-1 : ℂ) ^ (k + 2 - b) * (-1 : ℂ) ^ b) * (-1 : ℂ) ^ b := by
          rw [mul_assoc, ← pow_add, ← two_mul, pow_mul, show (-1 : ℂ) ^ 2 = 1 by norm_num,
            one_pow, mul_one]
      _ = -(-1 : ℂ) ^ b := by rw [hsum_pow]; ring
  have hsum : ∑ b ∈ Finset.Ico 1 (k + 2), (-1 : ℂ) ^ b * bTerm (k + 2) (4 * q) b =
      -∑ b ∈ Finset.Ico 1 (k + 2), (-1 : ℂ) ^ b * bTerm (k + 2) (4 * q) b := by
    conv_lhs => rw [← sum_Ico_sub (k + 2) (fun b ↦ (-1 : ℂ) ^ b * bTerm (k + 2) (4 * q) b)]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    rw [Finset.mem_Ico] at hb
    rw [hpow_sub hb.2.le, bTerm_sub (by omega : 0 < k + 2) (4 * q) hb.2.le, hexp, one_mul,
      show 4 * q * b = 2 * (2 * q * b) by ring, pow_mul, show (-1 : ℂ) ^ 2 = 1 by norm_num,
      one_pow, one_mul]
    ring
  have h0 : ∑ b ∈ Finset.Ico 1 (k + 2), (-1 : ℂ) ^ b * bTerm (k + 2) (4 * q) b = 0 :=
    mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0) (by linear_combination hsum)
  have hLk : su2Lk k (4 * q) = 0 := by rw [su2Lk_eq_sum_bTerm, h0, mul_zero]
  rw [su2Mk_eq_norm_sq, hLk, norm_zero, sq, mul_zero]

/-- For even $n$ and odd $k$, at least one of $M_0$ or $M_k$ vanishes identically. -/
theorem su2M0_eq_zero_or_su2Mk_eq_zero_of_even_of_odd {k n : ℕ} (hk : Odd k) (hn : Even n) :
    su2M0 k n = 0 ∨ su2Mk k n = 0 := by
  by_cases h4 : 4 ∣ n
  · exact Or.inr (su2Mk_eq_zero_of_four_dvd hk h4)
  · rcases hn with ⟨m, rfl⟩
    exact Or.inl (su2M0_eq_zero_of_mod_four_eq_two hk (by omega))

/-- **Result-3 (Second Bullet)**: for even $n$ and odd $k$, $\mathrm{EE}_{\mathrm{LP}} = 0$. -/
theorem largePartyEntropy_su2_of_even_of_odd {k n : ℕ} (hk : Odd k) (hn : Even n) :
    largePartyEntropy (sl2ModularFusionRing k) 1 (fun a ↦ su2TEntry k a ^ n) = 0 := by
  have hk1 : 1 ≤ k := by rcases hk with ⟨t, rfl⟩; omega
  have htot := su2M0_add_su2Mk_pos k n hk1
  have h0_mem : (0 : sl2Alcove k) ∈ abelianAnyons (sl2ModularFusionRing k) := by
    rw [abelianAnyons_sl2]; simp
  have hk_mem : (Fin.last k : sl2Alcove k) ∈ abelianAnyons (sl2ModularFusionRing k) := by
    rw [abelianAnyons_sl2]; simp
  have hne : (0 : sl2Alcove k) ≠ Fin.last k := fun h ↦ by
    have hval := congrArg Fin.val h; simp [Fin.last] at hval; omega
  rw [largePartyEntropy_eq_sum_abelian, abelianAnyons_sl2, Finset.sum_pair hne,
    lpEigenvalue_of_mem_abelian _ _ _ h0_mem, lpEigenvalue_of_mem_abelian _ _ _ hk_mem,
    abelianTotalWeight_sl2 k n hk1]
  change -(su2M0 k n / (su2M0 k n + su2Mk k n) * Real.log (su2M0 k n / (su2M0 k n + su2Mk k n)) +
    su2Mk k n / (su2M0 k n + su2Mk k n) * Real.log (su2Mk k n / (su2M0 k n + su2Mk k n))) = 0
  rcases su2M0_eq_zero_or_su2Mk_eq_zero_of_even_of_odd hk hn with hM0 | hMk
  · have hMk_pos : 0 < su2Mk k n := by linarith
    rw [hM0, zero_div, zero_mul, zero_add, zero_add, div_self hMk_pos.ne', Real.log_one,
      mul_zero, neg_zero]
  · have hM0_pos : 0 < su2M0 k n := by linarith
    rw [hMk, add_zero, div_self hM0_pos.ne', Real.log_one, mul_zero, zero_div, zero_mul,
      add_zero, neg_zero]

/-- **Result-3**: combined finite-level $SU(2)_k$ ($k \ge 1$) large-party theorem connecting the
reduced density matrix von Neumann entropy directly to $\ln 2$ (odd $n$) and $0$ (even $n$,
odd $k$). -/
theorem result3_su2_finiteLevel (k n : ℕ) (hk : 1 ≤ k) (Λ : (d : ℕ) → Finset (Fin d))
    (hΛ : ∀ d ≥ 2, (Λ d).Nonempty ∧ (Finset.univ \ Λ d).Nonempty) :
    (Odd n →
      Tendsto (fun d : ℕ ↦ if hd : 2 ≤ d then
          (reducedDensityMatrixE (sl2ModularFusionRing k) 1
            (fun a ↦ su2TEntry k a ^ n) d (by omega) (Λ d)).vonNeumannEntropy else 0)
        atTop (𝓝 (Real.log 2))) ∧
    (Even n → Odd k →
      Tendsto (fun d : ℕ ↦ if hd : 2 ≤ d then
          (reducedDensityMatrixE (sl2ModularFusionRing k) 1
            (fun a ↦ su2TEntry k a ^ n) d (by omega) (Λ d)).vonNeumannEntropy else 0)
        atTop (𝓝 0)) := by
  have hlim := tendsto_vonNeumannEntropy_reducedDensityMatrixE (sl2ModularFusionRing k) 1
    (fun a ↦ su2TEntry k a ^ n) (abelianTotalWeight_sl2_pos k n hk) Λ hΛ
  refine ⟨fun hodd ↦ ?_, fun heven hkodd ↦ ?_⟩
  · rwa [largePartyEntropy_su2_of_odd k hk hodd] at hlim
  · rwa [largePartyEntropy_su2_of_even_of_odd hkodd heven] at hlim

/-- **Boundary counterexample at level $k = 0$**: for $SU(2)_0$, $[0] = [k]$, so there is only
$1$ Abelian anyon (not $2$ as stated at `Arxiv.tex:74,207,223-227` and Figure 1), and
$\mathrm{EE}_{\mathrm{LP}} = 0 \ne \ln 2$ for every $n$ (including odd $n$). -/
theorem su2_level_zero_counterexample (n : ℕ) :
    (abelianAnyons (sl2ModularFusionRing 0)).card = 1 ∧
      su2M0 0 n = 1 ∧
      abelianTotalWeight (sl2ModularFusionRing 0) 1 (fun a ↦ su2TEntry 0 a ^ n) = 1 ∧
      lpEigenvalue (sl2ModularFusionRing 0) 1 (fun a ↦ su2TEntry 0 a ^ n) 0 = 1 ∧
      largePartyEntropy (sl2ModularFusionRing 0) 1 (fun a ↦ su2TEntry 0 a ^ n) = 0 ∧
      largePartyEntropy (sl2ModularFusionRing 0) 1 (fun a ↦ su2TEntry 0 a ^ n) ≠ Real.log 2 := by
  have hS00 : (sl2SMatrixKP 0 0 0 : ℂ) ^ 2 = 1 := by
    rw [sl2SMatrixKP_def]
    simp only [Nat.cast_zero, zero_add, div_self (by norm_num : (2 : ℝ) ≠ 0), Real.sqrt_one,
      Fin.val_zero, mul_one, Real.sin_pi_div_two]
    norm_num
  have hL0 : su2L0 0 n = su2TEntry 0 0 ^ n := by
    rw [su2L0_eq_sum, Fin.sum_univ_one, hS00, one_mul]
  have hM0 : su2M0 0 n = 1 := by
    rw [su2M0_eq_norm_sq, hL0, norm_pow, norm_su2TEntry, one_pow, one_pow]
  have htot : abelianTotalWeight (sl2ModularFusionRing 0) 1 (fun a ↦ su2TEntry 0 a ^ n) = 1 := by
    rw [abelianTotalWeight_def, abelianAnyons_sl2_zero, Finset.sum_singleton]
    exact hM0
  have hlp : lpEigenvalue (sl2ModularFusionRing 0) 1 (fun a ↦ su2TEntry 0 a ^ n) 0 = 1 := by
    rw [lpEigenvalue_of_mem_abelian _ _ _ (by rw [abelianAnyons_sl2_zero]; simp), htot, div_one]
    exact hM0
  have hent : largePartyEntropy (sl2ModularFusionRing 0) 1 (fun a ↦ su2TEntry 0 a ^ n) = 0 := by
    rw [largePartyEntropy_eq_sum_abelian, abelianAnyons_sl2_zero, Finset.sum_singleton, hlp,
      Real.log_one, mul_zero, neg_zero]
  refine ⟨card_abelianAnyons_sl2_zero, hM0, htot, hlp, hent, ?_⟩
  rw [hent]; exact ne_of_lt (Real.log_pos one_lt_two)

end Result3

end Papers.arxiv_2601_00406

end
