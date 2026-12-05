module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kunal Marwaha, "The QAOA on the ring of
   disagrees", arXiv:2606.29562, https://arxiv.org/abs/2606.29562. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_29562.Defs

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Jordan–Wigner Fermionic Operators on the Cycle Graph

This module implements the Jordan–Wigner transformation from Appendix A of Kunal Marwaha,
*"The QAOA on the ring of disagrees"* (`arXiv:2606.29562`, `main.tex` L766–803 & L869–870):

- String operators `negXProd S = ∏_{i ∈ S} (-X_i)` and global parity $P_X = \prod_{i} X_i$.
- Raising/lowering operators $S_j^\pm = \frac{1}{2}(Y_j \pm i Z_j)$ and Jordan–Wigner fermions
  $a_j = S_j^- \prod_{i < j} (-X_i)$ and $a_j^\dagger = S_j^+ \prod_{i < j} (-X_i)$.
- Verification of the canonical anticommutation relations (CARs):
  $\{a_u, a_v\} = 0$, $\{a_u^\dagger, a_v^\dagger\} = 0$, $\{a_u, a_v^\dagger\} = \delta_{uv} I$.
- Fermionic expressions for the mixer $H_M = \sum_i (2 a_i^\dagger a_i - I)$ and the Ising
  coupling $\tilde{H}_C = \sum_i Z_i Z_{i+1}$ on the $P_X = +1$ subspace (with anti-periodic sign
  for even $n = 2k$ and periodic sign for odd $n = 2k + 1$).
-/

public section

namespace Papers.arxiv_2606_29562

open Complex Finset Matrix
open scoped BigOperators ComplexConjugate InnerProductSpace

/-! ### 1. Commuting products of `-X_i` string operators -/

/-- Pairwise commutation of `-sitePauliX i` and `-sitePauliX j`. -/
theorem commute_neg_sitePauliX {n : ℕ} (i j : Fin n) :
    Commute (-sitePauliX i) (-sitePauliX j) := by
  by_cases h : i = j
  · rw [h]
  · rw [sitePauliX_eq, sitePauliX_eq]
    exact (commute_siteOp_of_ne h _ _).neg_left.neg_right

private lemma pairwise_commute_neg_sitePauliX {n : ℕ} (S : Finset (Fin n)) :
    (S : Set (Fin n)).Pairwise (Function.onFun Commute fun i : Fin n ↦ -sitePauliX i) :=
  fun i _ j _ _ ↦ commute_neg_sitePauliX i j

/-- The string operator $\prod_{i \in S} (-X_i)$ on an `n`-qubit system. -/
noncomputable def negXProd {n : ℕ} (S : Finset (Fin n)) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  S.noncommProd (fun i ↦ -sitePauliX i) (pairwise_commute_neg_sitePauliX S)

@[simp]
theorem negXProd_empty (n : ℕ) : negXProd (∅ : Finset (Fin n)) = 1 := by
  rw [negXProd]
  exact Finset.noncommProd_empty _ _

theorem negXProd_insert {n : ℕ} {i : Fin n} {S : Finset (Fin n)} (hi : i ∉ S) :
    negXProd (insert i S) = (-sitePauliX i) * negXProd S := by
  rw [negXProd, negXProd]
  exact Finset.noncommProd_insert_of_notMem S i _ _ hi

theorem commute_siteOp_negXProd {n : ℕ} {i : Fin n} {S : Finset (Fin n)} (hi : i ∉ S)
    (M : Matrix Bool Bool ℂ) :
    Commute (siteOp i M) (negXProd S) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [negXProd_empty]; exact Commute.one_right _
  | @insert j T hj ih =>
    have hij : i ≠ j := fun h ↦ hi (h ▸ Finset.mem_insert_self j T)
    have hiT : i ∉ T := fun h ↦ hi (Finset.mem_insert_of_mem h)
    rw [negXProd_insert hj]
    refine Commute.mul_right ?_ (ih hiT)
    rw [sitePauliX_eq]
    exact (commute_siteOp_of_ne hij M Cslib.Quantum.pauliX).neg_right

theorem commute_neg_sitePauliX_negXProd {n : ℕ} (i : Fin n) (S : Finset (Fin n)) :
    Commute (-sitePauliX i) (negXProd S) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [negXProd_empty]; exact Commute.one_right _
  | @insert j T hj ih =>
    rw [negXProd_insert hj]
    exact Commute.mul_right (commute_neg_sitePauliX i j) ih

theorem commute_negXProd {n : ℕ} (S T : Finset (Fin n)) :
    Commute (negXProd S) (negXProd T) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [negXProd_empty]; exact Commute.one_left _
  | @insert j U hj ih =>
    rw [negXProd_insert hj]
    exact Commute.mul_left (commute_neg_sitePauliX_negXProd j T) ih

theorem negXProd_isHermitian {n : ℕ} (S : Finset (Fin n)) :
    (negXProd S).IsHermitian := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [negXProd_empty]; exact Matrix.isHermitian_one
  | @insert j T hj ih =>
    rw [negXProd_insert hj, Matrix.IsHermitian, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_neg, (sitePauliX_isHermitian j).eq, ih.eq]
    exact (commute_neg_sitePauliX_negXProd j T).symm.eq

@[simp]
theorem negXProd_mul_self {n : ℕ} (S : Finset (Fin n)) :
    negXProd S * negXProd S = 1 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [negXProd_empty, Matrix.one_mul]
  | @insert j T hj ih =>
    rw [negXProd_insert hj]
    have hcomm := (commute_neg_sitePauliX_negXProd j T).eq
    calc
      (-sitePauliX j * negXProd T) * (-sitePauliX j * negXProd T)
        = (-sitePauliX j * -sitePauliX j) * (negXProd T * negXProd T) := by
          rw [Matrix.mul_assoc, ← Matrix.mul_assoc (negXProd T) (-sitePauliX j), ← hcomm,
            Matrix.mul_assoc, ← Matrix.mul_assoc]
      _ = 1 := by rw [neg_mul_neg, sitePauliX_mul_self, ih, Matrix.one_mul]

/-- If `M` anticommutes with `pauliX` and `i ∈ S`, then `siteOp i M` anticommutes with
`negXProd S`. -/
theorem anticommute_siteOp_negXProd {n : ℕ} {i : Fin n} {S : Finset (Fin n)} (hi : i ∈ S)
    {M : Matrix Bool Bool ℂ}
    (hM : M * Cslib.Quantum.pauliX = -(Cslib.Quantum.pauliX * M)) :
    siteOp i M * negXProd S = -(negXProd S * siteOp i M) := by
  have hS : S = insert i (S.erase i) := (Finset.insert_erase hi).symm
  have hni : i ∉ S.erase i := Finset.notMem_erase i S
  rw [hS, negXProd_insert hni]
  have hcommT := (commute_siteOp_negXProd hni M).eq
  have hanti : siteOp i M * (-sitePauliX i) = -((-sitePauliX i) * siteOp i M) := by
    rw [sitePauliX_eq, mul_neg, neg_mul, siteOp_mul_same, siteOp_mul_same, hM, siteOp_neg,
      neg_neg]
  calc
    siteOp i M * (-sitePauliX i * negXProd (S.erase i))
      = (siteOp i M * -sitePauliX i) * negXProd (S.erase i) := by rw [Matrix.mul_assoc]
    _ = -((-sitePauliX i * siteOp i M) * negXProd (S.erase i)) := by rw [hanti, neg_mul]
    _ = -(-sitePauliX i * (siteOp i M * negXProd (S.erase i))) := by rw [Matrix.mul_assoc]
    _ = -(-sitePauliX i * (negXProd (S.erase i) * siteOp i M)) := by rw [hcommT]
    _ = -((-sitePauliX i * negXProd (S.erase i)) * siteOp i M) := by rw [Matrix.mul_assoc]

/-- Action of `negXProd S` on `plusState n`: multiplies by `(-1) ^ S.card`. -/
theorem negXProd_plusState {n : ℕ} (S : Finset (Fin n)) :
    (negXProd S).toEuclideanLin (plusState n) = ((-1 : ℂ) ^ S.card) • plusState n := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [negXProd_empty, Finset.card_empty, pow_zero, one_smul, toEuclideanLin_one_apply]
  | @insert j T hj ih =>
    rw [negXProd_insert hj, Finset.card_insert_of_notMem hj, toEuclideanLin_mul_apply, ih,
      map_smul, map_neg, LinearMap.neg_apply, sitePauliX_plusState, smul_neg, ← neg_smul,
      pow_succ']
    congr 1; ring

/-- Action of the full string `negXProd Finset.univ` on `plusState n`. -/
theorem negXProd_univ_plusState (n : ℕ) :
    (negXProd (Finset.univ : Finset (Fin n))).toEuclideanLin (plusState n) =
      ((-1 : ℂ) ^ n) • plusState n := by
  simpa using negXProd_plusState (Finset.univ : Finset (Fin n))

/-- `negXProd Finset.univ` commutes with `mixerHamiltonian n`. -/
theorem commute_negXProd_univ_mixer (n : ℕ) :
    Commute (negXProd (Finset.univ : Finset (Fin n))) (mixerHamiltonian n) := by
  rw [mixerHamiltonian_eq]
  refine Commute.sum_right Finset.univ _ _ fun i _ ↦ ?_
  have h := (commute_neg_sitePauliX_negXProd i Finset.univ).symm
  simpa using h.neg_right

/-- `negXProd Finset.univ` commutes with `zzHamiltonian n`. -/
theorem commute_negXProd_univ_zz (n : ℕ) :
    Commute (negXProd (Finset.univ : Finset (Fin n))) (zzHamiltonian n) := by
  rw [zzHamiltonian_eq]
  refine Commute.sum_right Finset.univ _ _ fun i _ ↦ ?_
  have hanti : ∀ j : Fin n,
      sitePauliZ j * negXProd Finset.univ = -(negXProd Finset.univ * sitePauliZ j) := fun j ↦ by
    rw [sitePauliZ_eq]
    exact anticommute_siteOp_negXProd (Finset.mem_univ j) Cslib.Quantum.pauliZ_mul_pauliX
  rw [Commute, SemiconjBy]
  calc
    negXProd Finset.univ * (sitePauliZ i * sitePauliZ (cycleNext i))
      = (negXProd Finset.univ * sitePauliZ i) * sitePauliZ (cycleNext i) := by
          rw [Matrix.mul_assoc]
    _ = (-(sitePauliZ i * negXProd Finset.univ)) * sitePauliZ (cycleNext i) := by
          have h1 : negXProd Finset.univ * sitePauliZ i =
              -(sitePauliZ i * negXProd Finset.univ) := by
            have := congr_arg Neg.neg (hanti i); simpa using this.symm
          rw [h1]
    _ = -(sitePauliZ i * (negXProd Finset.univ * sitePauliZ (cycleNext i))) := by
          rw [neg_mul, Matrix.mul_assoc]
    _ = -(sitePauliZ i * -(sitePauliZ (cycleNext i) * negXProd Finset.univ)) := by
          have h2 : negXProd Finset.univ * sitePauliZ (cycleNext i) =
              -(sitePauliZ (cycleNext i) * negXProd Finset.univ) := by
            have := congr_arg Neg.neg (hanti (cycleNext i)); simpa using this.symm
          rw [h2]
    _ = sitePauliZ i * sitePauliZ (cycleNext i) * negXProd Finset.univ := by
          rw [mul_neg, neg_neg, Matrix.mul_assoc]

/-- `negXProd Finset.univ` commutes with `costHamiltonian n`. -/
theorem commute_negXProd_univ_cost (n : ℕ) :
    Commute (negXProd (Finset.univ : Finset (Fin n))) (costHamiltonian n) := by
  rw [costHamiltonian_eq_half_sub_zz]
  exact Commute.sub_right (Commute.smul_right (Commute.one_right _) _)
    (Commute.smul_right (commute_negXProd_univ_zz n) _)

/-! ### 2. Spin ladder operators $S_j^\pm$ and Jordan–Wigner fermions $a_j, a_j^\dagger$ -/

/-- Single-qubit lowering matrix $S^- = \frac{1}{2}(Y - i Z)$. -/
noncomputable def spinMinusMat : Matrix Bool Bool ℂ :=
  ((2 : ℂ)⁻¹) • (Cslib.Quantum.pauliY - Complex.I • Cslib.Quantum.pauliZ)

/-- Single-qubit raising matrix $S^+ = \frac{1}{2}(Y + i Z)$. -/
noncomputable def spinPlusMat : Matrix Bool Bool ℂ :=
  ((2 : ℂ)⁻¹) • (Cslib.Quantum.pauliY + Complex.I • Cslib.Quantum.pauliZ)

theorem spinMinusMat_conjTranspose : spinMinusMatᴴ = spinPlusMat := by
  rw [spinMinusMat, spinPlusMat, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_smul, Cslib.Quantum.pauliY_isHermitian.eq,
    Cslib.Quantum.pauliZ_isHermitian.eq]
  simp only [star_inv₀, Complex.star_def, map_ofNat, Complex.conj_I, neg_smul, sub_neg_eq_add]

theorem spinPlusMat_conjTranspose : spinPlusMatᴴ = spinMinusMat := by
  rw [← spinMinusMat_conjTranspose, Matrix.conjTranspose_conjTranspose]

theorem spinMinusMat_mul_self : spinMinusMat * spinMinusMat = 0 := by
  ext b c
  cases b <;> cases c <;>
    simp only [spinMinusMat, Matrix.mul_apply, Matrix.smul_apply, Matrix.sub_apply,
      Cslib.Quantum.pauliY_apply, Cslib.Quantum.pauliZ_apply, Matrix.zero_apply,
      Fintype.sum_bool, smul_eq_mul, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false] <;>
    ring

theorem spinPlusMat_mul_self : spinPlusMat * spinPlusMat = 0 := by
  have h := congr_arg Matrix.conjTranspose spinMinusMat_mul_self
  rw [Matrix.conjTranspose_mul, spinMinusMat_conjTranspose, Matrix.conjTranspose_zero] at h
  exact h

theorem spinMinusMat_mul_spinPlusMat :
    spinMinusMat * spinPlusMat = ((2 : ℂ)⁻¹) • (1 - Cslib.Quantum.pauliX) := by
  have hI : (Complex.I : ℂ) * Complex.I = -1 := Complex.I_mul_I
  ext b c
  cases b <;> cases c <;>
    simp only [spinMinusMat, spinPlusMat, Matrix.mul_apply, Matrix.smul_apply, Matrix.sub_apply,
      Matrix.add_apply, Matrix.one_apply, Cslib.Quantum.pauliX_apply, Cslib.Quantum.pauliY_apply,
      Cslib.Quantum.pauliZ_apply, Fintype.sum_bool, smul_eq_mul, Bool.not_false, Bool.not_true,
      ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false]
  · linear_combination -(1 / 2 : ℂ) * hI
  · linear_combination (1 / 2 : ℂ) * hI
  · linear_combination (1 / 2 : ℂ) * hI
  · linear_combination -(1 / 2 : ℂ) * hI

theorem spinPlusMat_mul_spinMinusMat :
    spinPlusMat * spinMinusMat = ((2 : ℂ)⁻¹) • (1 + Cslib.Quantum.pauliX) := by
  have hI : (Complex.I : ℂ) * Complex.I = -1 := Complex.I_mul_I
  ext b c
  cases b <;> cases c <;>
    simp only [spinMinusMat, spinPlusMat, Matrix.mul_apply, Matrix.smul_apply, Matrix.sub_apply,
      Matrix.add_apply, Matrix.one_apply, Cslib.Quantum.pauliX_apply, Cslib.Quantum.pauliY_apply,
      Cslib.Quantum.pauliZ_apply, Fintype.sum_bool, smul_eq_mul, Bool.not_false, Bool.not_true,
      ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false]
  · linear_combination -(1 / 2 : ℂ) * hI
  · linear_combination -(1 / 2 : ℂ) * hI
  · linear_combination -(1 / 2 : ℂ) * hI
  · linear_combination -(1 / 2 : ℂ) * hI

theorem spinMinusMat_mul_pauliX :
    spinMinusMat * Cslib.Quantum.pauliX = -(Cslib.Quantum.pauliX * spinMinusMat) := by
  rw [spinMinusMat, Matrix.smul_mul, Matrix.mul_smul, sub_mul, mul_sub, Matrix.smul_mul,
    Matrix.mul_smul]
  have hYX : Cslib.Quantum.pauliY * Cslib.Quantum.pauliX =
      -(Cslib.Quantum.pauliX * Cslib.Quantum.pauliY) := by
    rw [Cslib.Quantum.pauliX_mul_pauliY, neg_neg]
  rw [hYX, Cslib.Quantum.pauliZ_mul_pauliX]
  simp only [smul_neg, sub_neg_eq_add, smul_sub, neg_sub, smul_add]
  abel

theorem spinPlusMat_mul_pauliX :
    spinPlusMat * Cslib.Quantum.pauliX = -(Cslib.Quantum.pauliX * spinPlusMat) := by
  have h := congr_arg Matrix.conjTranspose spinMinusMat_mul_pauliX
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_neg, Matrix.conjTranspose_mul,
    spinMinusMat_conjTranspose, Cslib.Quantum.pauliX_isHermitian.eq] at h
  have h2 := congr_arg Neg.neg h
  simpa using h2.symm

theorem spinMinusMat_add_spinPlusMat :
    spinMinusMat + spinPlusMat = Cslib.Quantum.pauliY := by
  rw [spinMinusMat, spinPlusMat, ← smul_add]
  ext b c
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]
  ring

theorem spinMinusMat_sub_spinPlusMat :
    spinMinusMat - spinPlusMat = (-Complex.I) • Cslib.Quantum.pauliZ := by
  rw [spinMinusMat, spinPlusMat, ← smul_sub]
  ext b c
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]
  ring

/-- The Jordan–Wigner annihilation operator $a_u = S_u^- \prod_{j < u} (-X_j)$
(`main.tex` Appendix A, L769). -/
noncomputable def jwA {n : ℕ} (u : Fin n) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  siteOp u spinMinusMat * negXProd (Finset.Iio u)

/-- Unfolding formula for `jwA`. -/
theorem jwA_eq {n : ℕ} (u : Fin n) :
    jwA u = siteOp u spinMinusMat * negXProd (Finset.Iio u) := by
  rfl

/-- The Jordan–Wigner creation operator $a_u^\dagger = S_u^+ \prod_{j < u} (-X_j)$
(`main.tex` Appendix A, L770). -/
noncomputable def jwADag {n : ℕ} (u : Fin n) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  siteOp u spinPlusMat * negXProd (Finset.Iio u)

theorem jwA_conjTranspose {n : ℕ} (u : Fin n) : (jwA u)ᴴ = jwADag u := by
  rw [jwA, jwADag, Matrix.conjTranspose_mul, (negXProd_isHermitian _).eq,
    siteOp_conjTranspose, spinMinusMat_conjTranspose]
  exact (commute_siteOp_negXProd Finset.notMem_Iio_self spinPlusMat).symm.eq

theorem jwADag_conjTranspose {n : ℕ} (u : Fin n) : (jwADag u)ᴴ = jwA u := by
  rw [← jwA_conjTranspose, Matrix.conjTranspose_conjTranspose]

private lemma jw_anticomm_lt {n : ℕ} {u v : Fin n} (huv : u < v)
    (M N : Matrix Bool Bool ℂ)
    (hM : M * Cslib.Quantum.pauliX = -(Cslib.Quantum.pauliX * M)) :
    (siteOp u M * negXProd (Finset.Iio u)) * (siteOp v N * negXProd (Finset.Iio v)) +
      (siteOp v N * negXProd (Finset.Iio v)) * (siteOp u M * negXProd (Finset.Iio u)) = 0 := by
  have hu_mem : u ∈ Finset.Iio v := Finset.mem_Iio.mpr huv
  have hv_not : v ∉ Finset.Iio u := by
    rw [Finset.mem_Iio]; exact not_lt.mpr huv.le
  have h1 : (siteOp u M * negXProd (Finset.Iio u)) * (siteOp v N * negXProd (Finset.Iio v)) =
      (siteOp u M * siteOp v N) * (negXProd (Finset.Iio u) * negXProd (Finset.Iio v)) := by
    have hcomm := (commute_siteOp_negXProd hv_not N).symm.eq
    calc
      (siteOp u M * negXProd (Finset.Iio u)) * (siteOp v N * negXProd (Finset.Iio v))
        = siteOp u M * (negXProd (Finset.Iio u) * siteOp v N) * negXProd (Finset.Iio v) := by
          simp only [Matrix.mul_assoc]
      _ = siteOp u M * (siteOp v N * negXProd (Finset.Iio u)) * negXProd (Finset.Iio v) := by
          rw [hcomm]
      _ = (siteOp u M * siteOp v N) * (negXProd (Finset.Iio u) * negXProd (Finset.Iio v)) := by
          simp only [Matrix.mul_assoc]
  have h2 : (siteOp v N * negXProd (Finset.Iio v)) * (siteOp u M * negXProd (Finset.Iio u)) =
      -((siteOp u M * siteOp v N) * (negXProd (Finset.Iio u) * negXProd (Finset.Iio v))) := by
    have hanti := anticommute_siteOp_negXProd hu_mem hM
    have hanti' : negXProd (Finset.Iio v) * siteOp u M =
        -(siteOp u M * negXProd (Finset.Iio v)) := by
      have := congr_arg Neg.neg hanti; simpa using this.symm
    have hcommMN := (commute_siteOp_of_ne huv.ne M N).symm.eq
    have hcommS := (commute_negXProd (Finset.Iio v) (Finset.Iio u)).eq
    calc
      (siteOp v N * negXProd (Finset.Iio v)) * (siteOp u M * negXProd (Finset.Iio u))
        = siteOp v N * (negXProd (Finset.Iio v) * siteOp u M) * negXProd (Finset.Iio u) := by
          simp only [Matrix.mul_assoc]
      _ = -(siteOp v N * siteOp u M * (negXProd (Finset.Iio v) * negXProd (Finset.Iio u))) := by
          rw [hanti', mul_neg, neg_mul]; simp only [Matrix.mul_assoc]
      _ = -((siteOp u M * siteOp v N) * (negXProd (Finset.Iio u) * negXProd (Finset.Iio v))) := by
          rw [hcommMN, hcommS]
  rw [h1, h2, add_neg_cancel]

/-- CAR 1: $\{a_u, a_v\} = 0$ for all $u, v$ (`main.tex` L777, L784). -/
theorem jwA_anticomm {n : ℕ} (u v : Fin n) :
    jwA u * jwA v + jwA v * jwA u = 0 := by
  rcases lt_trichotomy u v with huv | rfl | hvu
  · exact jw_anticomm_lt huv spinMinusMat spinMinusMat spinMinusMat_mul_pauliX
  · have hsq : jwA u * jwA u = 0 := by
      rw [jwA]
      have hcomm := (commute_siteOp_negXProd (Finset.notMem_Iio_self (b := u)) spinMinusMat).symm.eq
      calc
        (siteOp u spinMinusMat * negXProd (Finset.Iio u)) *
            (siteOp u spinMinusMat * negXProd (Finset.Iio u))
          = (siteOp u spinMinusMat * siteOp u spinMinusMat) *
              (negXProd (Finset.Iio u) * negXProd (Finset.Iio u)) := by
            rw [Matrix.mul_assoc, ← Matrix.mul_assoc (negXProd _) (siteOp _ _), hcomm,
              Matrix.mul_assoc, ← Matrix.mul_assoc]
        _ = 0 := by
            rw [siteOp_mul_same, spinMinusMat_mul_self, negXProd_mul_self, Matrix.mul_one]
            ext y x; simp [siteOp_apply]
    rw [hsq, add_zero]
  · rw [add_comm]
    exact jw_anticomm_lt hvu spinMinusMat spinMinusMat spinMinusMat_mul_pauliX

/-- CAR 2: $\{a_u^\dagger, a_v^\dagger\} = 0$ for all $u, v$ (`main.tex` L777, L784). -/
theorem jwADag_anticomm {n : ℕ} (u v : Fin n) :
    jwADag u * jwADag v + jwADag v * jwADag u = 0 := by
  have h := congr_arg Matrix.conjTranspose (jwA_anticomm v u)
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    jwA_conjTranspose, jwA_conjTranspose, Matrix.conjTranspose_zero] at h
  exact h

/-- Product $a_u^\dagger a_u = \frac{1}{2}(I + X_u)$. -/
theorem jwADag_mul_jwA_self {n : ℕ} (u : Fin n) :
    jwADag u * jwA u = ((2 : ℂ)⁻¹) • (1 + sitePauliX u) := by
  rw [jwADag, jwA]
  have hcomm := (commute_siteOp_negXProd (Finset.notMem_Iio_self (b := u)) spinMinusMat).symm.eq
  calc
    (siteOp u spinPlusMat * negXProd (Finset.Iio u)) *
        (siteOp u spinMinusMat * negXProd (Finset.Iio u))
      = (siteOp u spinPlusMat * siteOp u spinMinusMat) *
          (negXProd (Finset.Iio u) * negXProd (Finset.Iio u)) := by
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc (negXProd _) (siteOp _ _), hcomm,
          Matrix.mul_assoc, ← Matrix.mul_assoc]
    _ = ((2 : ℂ)⁻¹) • (1 + sitePauliX u) := by
        rw [siteOp_mul_same, spinPlusMat_mul_spinMinusMat, negXProd_mul_self, Matrix.mul_one,
          siteOp_smul, siteOp_add, siteOp_one, sitePauliX_eq]

/-- Product $a_u a_u^\dagger = \frac{1}{2}(I - X_u)$ (`main.tex` L782). -/
theorem jwA_mul_jwADag_self {n : ℕ} (u : Fin n) :
    jwA u * jwADag u = ((2 : ℂ)⁻¹) • (1 - sitePauliX u) := by
  rw [jwA, jwADag]
  have hcomm := (commute_siteOp_negXProd (Finset.notMem_Iio_self (b := u)) spinPlusMat).symm.eq
  calc
    (siteOp u spinMinusMat * negXProd (Finset.Iio u)) *
        (siteOp u spinPlusMat * negXProd (Finset.Iio u))
      = (siteOp u spinMinusMat * siteOp u spinPlusMat) *
          (negXProd (Finset.Iio u) * negXProd (Finset.Iio u)) := by
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc (negXProd _) (siteOp _ _), hcomm,
          Matrix.mul_assoc, ← Matrix.mul_assoc]
    _ = ((2 : ℂ)⁻¹) • (1 - sitePauliX u) := by
        rw [siteOp_mul_same, spinMinusMat_mul_spinPlusMat, negXProd_mul_self, Matrix.mul_one,
          siteOp_smul, siteOp_sub, siteOp_one, sitePauliX_eq]

/-- CAR 3: $\{a_u, a_v^\dagger\} = \delta_{uv} I$ (`main.tex` L777, L784). -/
theorem jwA_jwADag_anticomm {n : ℕ} (u v : Fin n) :
    jwA u * jwADag v + jwADag v * jwA u = if u = v then 1 else 0 := by
  rcases lt_trichotomy u v with huv | rfl | hvu
  · rw [ite_eq_right_of_eq_false _ _ (eq_false huv.ne)]
    exact jw_anticomm_lt huv spinMinusMat spinPlusMat spinMinusMat_mul_pauliX
  · rw [ite_eq_left_of_eq_true _ _ (eq_true rfl), jwA_mul_jwADag_self, jwADag_mul_jwA_self]
    ext y x
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    ring
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hvu.ne'), add_comm]
    exact jw_anticomm_lt hvu spinPlusMat spinMinusMat spinPlusMat_mul_pauliX

/-- Number operator identity $2 a_u^\dagger a_u - I = X_u$ (`main.tex` L788). -/
theorem two_jwADag_mul_jwA_sub_one {n : ℕ} (u : Fin n) :
    (2 : ℂ) • (jwADag u * jwA u) - 1 = sitePauliX u := by
  rw [jwADag_mul_jwA_self, smul_smul]
  have h2 : (2 : ℂ) * (2 : ℂ)⁻¹ = 1 := by norm_num
  rw [h2, one_smul, add_sub_cancel_left]

/-- Fermionic mixer identity $H_M = \sum_u (2 a_u^\dagger a_u - I)$ (`main.tex` L788). -/
theorem mixerHamiltonian_eq_jw (n : ℕ) :
    mixerHamiltonian n = ∑ u : Fin n, ((2 : ℂ) • (jwADag u * jwA u) - 1) := by
  rw [mixerHamiltonian_eq]
  apply Finset.sum_congr rfl
  intro u _
  exact (two_jwADag_mul_jwA_sub_one u).symm

/-- All Jordan–Wigner fermion modes are occupied in `plusState n`:
$a_u^\dagger a_u \ket{+}^{\otimes n} = \ket{+}^{\otimes n}$. -/
theorem jwADag_mul_jwA_plusState {n : ℕ} (u : Fin n) :
    (jwADag u * jwA u).toEuclideanLin (plusState n) = plusState n := by
  rw [jwADag_mul_jwA_self, map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply,
    toEuclideanLin_one_apply, sitePauliX_plusState]
  rw [← two_smul ℂ (plusState n), smul_smul]
  have h2 : (2 : ℂ)⁻¹ * 2 = 1 := by norm_num
  rw [h2, one_smul]

/-! ### 3. Fermionic representation of $\tilde{H}_C = \sum_u Z_u Z_{u+1}$ (`main.tex` L790–802) -/

private lemma negXProd_Iio_mul_next {n : ℕ} (u : Fin n) (hu : u.val + 1 < n) :
    negXProd (Finset.Iio u) * negXProd (Finset.Iio (cycleNext u)) = -sitePauliX u := by
  have hIio : Finset.Iio (cycleNext u) = insert u (Finset.Iio u) := by
    ext j
    simp only [Finset.mem_Iio, Finset.mem_insert, Fin.lt_def, Fin.ext_iff, cycleNext_val,
      Nat.mod_eq_of_lt hu]
    omega
  rw [hIio, negXProd_insert Finset.notMem_Iio_self]
  have hcomm := (commute_neg_sitePauliX_negXProd u (Finset.Iio u)).symm.eq
  rw [← Matrix.mul_assoc, hcomm, Matrix.mul_assoc, negXProd_mul_self, Matrix.mul_one]

/-- Bulk hopping identity for $u < n - 1$ (`main.tex` L792):
$(a_u + a_u^\dagger)(a_{u+1} - a_{u+1}^\dagger) = Z_u Z_{u+1}$. -/
theorem jw_hop_of_lt {n : ℕ} (u : Fin n) (hu : u.val + 1 < n) :
    (jwA u + jwADag u) * (jwA (cycleNext u) - jwADag (cycleNext u)) =
      sitePauliZ u * sitePauliZ (cycleNext u) := by
  have h1 : jwA u + jwADag u = sitePauliY u * negXProd (Finset.Iio u) := by
    rw [jwA, jwADag, ← add_mul, ← siteOp_add, spinMinusMat_add_spinPlusMat, sitePauliY_eq]
  have h2 : jwA (cycleNext u) - jwADag (cycleNext u) =
      ((-Complex.I) • sitePauliZ (cycleNext u)) * negXProd (Finset.Iio (cycleNext u)) := by
    rw [jwA, jwADag, ← sub_mul, ← siteOp_sub, spinMinusMat_sub_spinPlusMat, siteOp_smul,
      sitePauliZ_eq]
  have hne : u ≠ cycleNext u := by
    intro h
    have hv := congr_arg Fin.val h
    rw [cycleNext_val, Nat.mod_eq_of_lt hu] at hv
    omega
  have hnotmem : cycleNext u ∉ Finset.Iio u := by
    rw [Finset.mem_Iio, Fin.lt_def, cycleNext_val, Nat.mod_eq_of_lt hu]
    omega
  have hcommZ : Commute (negXProd (Finset.Iio u)) (sitePauliZ (cycleNext u)) := by
    rw [sitePauliZ_eq]
    exact (commute_siteOp_negXProd hnotmem Cslib.Quantum.pauliZ).symm
  have hYX : sitePauliY u * (-sitePauliX u) = Complex.I • sitePauliZ u := by
    rw [mul_neg, sitePauliY_eq, sitePauliX_eq, siteOp_mul_same, pauliY_mul_pauliX_eq,
      siteOp_smul, neg_smul, neg_neg, sitePauliZ_eq]
  rw [h1, h2]
  calc
    (sitePauliY u * negXProd (Finset.Iio u)) *
        (((-Complex.I) • sitePauliZ (cycleNext u)) * negXProd (Finset.Iio (cycleNext u)))
      = (-Complex.I) • (sitePauliY u *
          ((negXProd (Finset.Iio u) * sitePauliZ (cycleNext u)) *
            negXProd (Finset.Iio (cycleNext u)))) := by
        simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    _ = (-Complex.I) • (sitePauliY u *
          (sitePauliZ (cycleNext u) *
            (negXProd (Finset.Iio u) * negXProd (Finset.Iio (cycleNext u))))) := by
        rw [hcommZ.eq, Matrix.mul_assoc]
    _ = (-Complex.I) • ((sitePauliY u * (-sitePauliX u)) * sitePauliZ (cycleNext u)) := by
        rw [negXProd_Iio_mul_next u hu]
        have hcommZX : Commute (sitePauliZ (cycleNext u)) (-sitePauliX u) := by
          rw [sitePauliZ_eq, sitePauliX_eq]
          exact (commute_siteOp_of_ne hne.symm _ _).neg_right
        rw [hcommZX.eq, Matrix.mul_assoc]
    _ = sitePauliZ u * sitePauliZ (cycleNext u) := by
        rw [hYX, Matrix.smul_mul, smul_smul]
        have hI : (-Complex.I : ℂ) * Complex.I = 1 := by
          rw [neg_mul, Complex.I_mul_I, neg_neg]
        rw [hI, one_smul]

/-- Boundary hopping identity for the wrap-around edge $u = n - 1 \to 0$ (`main.tex` L796):
$(a_{n-1} + a_{n-1}^\dagger)(a_0 - a_0^\dagger) = - Z_{n-1} Z_0 \prod_{i=0}^{n-1} (-X_i)$. -/
theorem jw_hop_last {n : ℕ} (hn : 2 ≤ n) (u : Fin n) (hu : u.val + 1 = n) :
    (jwA u + jwADag u) * (jwA (cycleNext u) - jwADag (cycleNext u)) =
      -(sitePauliZ u * sitePauliZ (cycleNext u) * negXProd (Finset.univ : Finset (Fin n))) := by
  have hnext0 : (cycleNext u).val = 0 := by
    rw [cycleNext_val, hu, Nat.mod_self]
  have hIio0 : Finset.Iio (cycleNext u) = ∅ := by
    ext j
    simp only [Finset.mem_Iio, Fin.lt_def, hnext0, Finset.notMem_empty, iff_false]
    omega
  have hmem0 : cycleNext u ∈ Finset.Iio u := by
    rw [Finset.mem_Iio, Fin.lt_def, hnext0]; omega
  have huniv : insert u (Finset.Iio u) = (Finset.univ : Finset (Fin n)) := by
    ext j
    simp only [Finset.mem_insert, Finset.mem_Iio, Finset.mem_univ, iff_true, Fin.lt_def,
      Fin.ext_iff]
    omega
  have h1 : jwA u + jwADag u = sitePauliY u * negXProd (Finset.Iio u) := by
    rw [jwA, jwADag, ← add_mul, ← siteOp_add, spinMinusMat_add_spinPlusMat, sitePauliY_eq]
  have h2 : jwA (cycleNext u) - jwADag (cycleNext u) = (-Complex.I) • sitePauliZ (cycleNext u) := by
    rw [jwA, jwADag, hIio0, negXProd_empty, Matrix.mul_one, Matrix.mul_one, ← siteOp_sub,
      spinMinusMat_sub_spinPlusMat, siteOp_smul, sitePauliZ_eq]
  have hanti0 : negXProd (Finset.Iio u) * sitePauliZ (cycleNext u) =
      -(sitePauliZ (cycleNext u) * negXProd (Finset.Iio u)) := by
    have h := anticommute_siteOp_negXProd hmem0 Cslib.Quantum.pauliZ_mul_pauliX
    rw [← sitePauliZ_eq] at h
    have hneg := congr_arg Neg.neg h
    simpa using hneg.symm
  have hne : u ≠ cycleNext u := by
    intro h; have hv := congr_arg Fin.val h; omega
  have hcommYZ : Commute (sitePauliY u) (sitePauliZ (cycleNext u)) := by
    rw [sitePauliY_eq, sitePauliZ_eq]
    exact commute_siteOp_of_ne hne _ _
  have hcommZX : Commute (sitePauliZ (cycleNext u)) (-sitePauliX u) := by
    rw [sitePauliZ_eq, sitePauliX_eq]
    exact (commute_siteOp_of_ne hne.symm _ _).neg_right
  have hYX : sitePauliY u * (-sitePauliX u) = Complex.I • sitePauliZ u := by
    rw [mul_neg, sitePauliY_eq, sitePauliX_eq, siteOp_mul_same, pauliY_mul_pauliX_eq,
      siteOp_smul, neg_smul, neg_neg, sitePauliZ_eq]
  have hnegX2 : (-sitePauliX u) * (-sitePauliX u) = 1 := by
    rw [neg_mul_neg, sitePauliX_mul_self]
  have hprod_univ : (-sitePauliX u) * negXProd (Finset.Iio u) = negXProd Finset.univ := by
    rw [← huniv, negXProd_insert Finset.notMem_Iio_self]
  rw [h1, h2]
  calc
    (sitePauliY u * negXProd (Finset.Iio u)) * ((-Complex.I) • sitePauliZ (cycleNext u))
      = (-Complex.I) • (sitePauliY u * (negXProd (Finset.Iio u) * sitePauliZ (cycleNext u))) := by
        simp only [Matrix.mul_smul, Matrix.mul_assoc]
    _ = -((-Complex.I) • ((sitePauliY u * sitePauliZ (cycleNext u)) *
          negXProd (Finset.Iio u))) := by
        rw [hanti0, mul_neg, smul_neg, Matrix.mul_assoc]
    _ = -((-Complex.I) • (sitePauliY u * ((-sitePauliX u) * (-sitePauliX u)) *
          sitePauliZ (cycleNext u) * negXProd (Finset.Iio u))) := by
        rw [hnegX2, Matrix.mul_one]
    _ = -((-Complex.I) • ((sitePauliY u * (-sitePauliX u)) *
          (sitePauliZ (cycleNext u) * ((-sitePauliX u) * negXProd (Finset.Iio u))))) := by
        simp only [Matrix.mul_assoc]
        congr 3
        rw [← Matrix.mul_assoc (-sitePauliX u) (sitePauliZ (cycleNext u)), hcommZX.symm.eq,
          Matrix.mul_assoc]
    _ = -(sitePauliZ u * sitePauliZ (cycleNext u) * negXProd Finset.univ) := by
        rw [hYX, hprod_univ]
        simp only [Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
        have hI : (-Complex.I : ℂ) * Complex.I = 1 := by
          rw [neg_mul, Complex.I_mul_I, neg_neg]
        rw [hI, one_smul]

/-- The anti-periodic fermionic Ising operator for even cycles $n = 2k$. -/
noncomputable def evenFermionZZ (k : ℕ) :
    Matrix (Fin (2 * k) → Bool) (Fin (2 * k) → Bool) ℂ :=
  ∑ u : Fin (2 * k),
    (if u.val + 1 < 2 * k then (1 : ℂ) else -1) •
      ((jwA u + jwADag u) * (jwA (cycleNext u) - jwADag (cycleNext u)))

/-- Unfolding formula for `evenFermionZZ`. -/
theorem evenFermionZZ_eq (k : ℕ) :
    evenFermionZZ k =
      ∑ u : Fin (2 * k),
        (if u.val + 1 < 2 * k then (1 : ℂ) else -1) •
          ((jwA u + jwADag u) * (jwA (cycleNext u) - jwADag (cycleNext u))) := by
  rfl

/-- The periodic fermionic Ising operator for odd cycles $n = 2k + 1$. -/
noncomputable def oddFermionZZ (k : ℕ) :
    Matrix (Fin (2 * k + 1) → Bool) (Fin (2 * k + 1) → Bool) ℂ :=
  ∑ u : Fin (2 * k + 1), (jwA u + jwADag u) * (jwA (cycleNext u) - jwADag (cycleNext u))

/-- Unfolding formula for `oddFermionZZ`. -/
theorem oddFermionZZ_eq (k : ℕ) :
    oddFermionZZ k =
      ∑ u : Fin (2 * k + 1), (jwA u + jwADag u) * (jwA (cycleNext u) - jwADag (cycleNext u)) := by
  rfl

/-- On the $P_X = +1$ subspace of $C_{2k}$ ($k \ge 1$), $\tilde{H}_C$ agrees with
`evenFermionZZ k` (`main.tex` L800, L815). -/
theorem zzHamiltonian_eq_evenFermionZZ_on_subspace {k : ℕ} (hk : 1 ≤ k)
    {ψ : Cslib.Quantum.Qubits (2 * k)}
    (hψ : (negXProd (Finset.univ : Finset (Fin (2 * k)))).toEuclideanLin ψ = ψ) :
    (zzHamiltonian (2 * k)).toEuclideanLin ψ = (evenFermionZZ k).toEuclideanLin ψ := by
  rw [zzHamiltonian_eq, evenFermionZZ, map_sum, map_sum, LinearMap.sum_apply, LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro u _
  by_cases hlt : u.val + 1 < 2 * k
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hlt), one_smul, jw_hop_of_lt u hlt]
  · have heq : u.val + 1 = 2 * k := by omega
    rw [ite_eq_right_of_eq_false _ _ (eq_false hlt), neg_smul, one_smul,
      jw_hop_last (by omega) u heq, neg_neg,
      toEuclideanLin_mul_apply (sitePauliZ u * sitePauliZ (cycleNext u)) (negXProd Finset.univ),
      hψ]

/-- On the $P_X = +1$ subspace of $C_{2k+1}$ ($k \ge 1$), where $\prod (-X_i) = -1$,
$\tilde{H}_C$ agrees with `oddFermionZZ k` (`main.tex` L870). -/
theorem zzHamiltonian_eq_oddFermionZZ_on_subspace {k : ℕ} (hk : 1 ≤ k)
    {ψ : Cslib.Quantum.Qubits (2 * k + 1)}
    (hψ : (negXProd (Finset.univ : Finset (Fin (2 * k + 1)))).toEuclideanLin ψ = -ψ) :
    (zzHamiltonian (2 * k + 1)).toEuclideanLin ψ = (oddFermionZZ k).toEuclideanLin ψ := by
  rw [zzHamiltonian_eq, oddFermionZZ, map_sum, map_sum, LinearMap.sum_apply, LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro u _
  by_cases hlt : u.val + 1 < 2 * k + 1
  · rw [jw_hop_of_lt u hlt]
  · have heq : u.val + 1 = 2 * k + 1 := by omega
    rw [jw_hop_last (by omega) u heq, map_neg, LinearMap.neg_apply,
      toEuclideanLin_mul_apply (sitePauliZ u * sitePauliZ (cycleNext u)) (negXProd Finset.univ),
      hψ, map_neg, neg_neg]

end Papers.arxiv_2606_29562
