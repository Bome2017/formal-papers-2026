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

public import Papers.arxiv_2606_14698.Defs
public import Papers.arxiv_2606_14698.AcuteEntropy

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Pyramid Duality, POVM Families, and Acute Accessible Information

Formalizes the quantum pyramid accessible-information results of `arXiv:2606.14698v1`
(*Resolving the Edge of a Quantum Pyramid* by Alvan Arulandu) under standard Lean axioms:

1. Table 1 degenerate regimes (`ort`, `orthogonal`, and degenerate $m = 2$ `flat` pyramids).
2. Spectral decomposition of the pyramid average state $\bar{\rho}$ and the square-root
   measurement (SRM) identity $\ket{e_j} = m^{-1/2} \bar{\rho}^{-1/2} \ket{\psi_j}$.
3. General pure-state Holevo--Utkin duality upper bounds for non-flat and flat quantum pyramids.
4. POVM validity and exact base-2 mutual information formulas for `acutePOVM`, `obtusePOVM`, and
   `flatPairDiffPOVM`.
5. Corollary 2: optimality of `acutePOVM m (acuteOptParam m p)` and exact
   formula `acuteAccessibleInfo m p` for all $m \ge 3$ and $p \in (1/m, 1)$.

## Source correspondence
- `main.tex`: lines 58--155, 187--210, 268--287.

## Formalization Notes
None.
-/

public section
noncomputable section

namespace Papers.arxiv_2606_14698

open Filter Matrix Real Set
open scoped ComplexOrder InnerProductSpace Topology

/-! ### Shared Algebraic & Inner-Product Helpers -/

private lemma sum_single_const {α : Type*} [AddCommMonoid α] [Module ℝ α] {m : ℕ}
    (hm : 1 ≤ m) (j : Fin m) (x y : α) (f : Fin m → α) (hj : f j = x)
    (hrest : ∀ i, i ≠ j → f i = y) :
    (∑ i : Fin m, f i) = x + ((m : ℝ) - 1) • y := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), hj,
    Finset.sum_congr rfl fun i hi ↦ hrest i (Finset.mem_erase.1 hi).1, Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
    Nat.cast_sub hm, Nat.cast_one]

private lemma sum_single_const_real {m : ℕ} (hm : 1 ≤ m) (j : Fin m) (x y : ℝ) (f : Fin m → ℝ)
    (hj : f j = x) (hrest : ∀ i, i ≠ j → f i = y) :
    (∑ i : Fin m, f i) = x + ((m : ℝ) - 1) * y := by
  simpa [smul_eq_mul] using sum_single_const hm j x y f hj hrest

private lemma sum_single_const_complex {m : ℕ} (hm : 1 ≤ m) (j : Fin m) (x y : ℂ)
    (f : Fin m → ℂ) (hj : f j = x) (hrest : ∀ i, i ≠ j → f i = y) :
    (∑ i : Fin m, f i) = x + ((m : ℂ) - 1) * y := by
  simpa [Complex.real_smul] using sum_single_const hm j x y f hj hrest

private lemma sum_two_const_complex {m : ℕ} {i k : Fin m} (hik : i ≠ k) (x y : ℂ)
    (f : Fin m → ℂ) (hi : f i = x) (hk : f k = x) (hrest : ∀ j, j ≠ i → j ≠ k → f j = y) :
    (∑ j : Fin m, f j) = 2 * x + ((m : ℂ) - 2) * y := by
  have hm2 : 2 ≤ m := by
    by_contra hlt
    exact hik ((Fin.subsingleton_iff_le_one.2 (by omega)).elim i k)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hik.symm, Finset.mem_univ k⟩), hi, hk,
    Finset.sum_congr rfl fun j hj ↦ hrest j (Finset.mem_erase.1 (Finset.mem_erase.1 hj).2).1
      (Finset.mem_erase.1 hj).1,
    Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hik.symm, Finset.mem_univ k⟩),
    Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin, nsmul_eq_mul]
  have hsub : ((m - 1 - 1 : ℕ) : ℂ) = (m : ℂ) - 2 := by
    rw [Nat.sub_sub, Nat.cast_sub hm2]; norm_num
  rw [hsub]; ring

private lemma sum_negMulLog_inv_card (m : ℕ) (hm : 1 ≤ m) :
    (∑ _ : Fin m, Real.negMulLog ((m : ℝ)⁻¹)) = Real.log m := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Real.negMulLog, Real.log_inv]
  field_simp [hm0.ne']

private lemma mul_negMulLog_inv_card {m : ℕ} (hm : 1 ≤ m) (x : ℝ) :
    (m : ℝ) * Real.negMulLog ((m : ℝ)⁻¹ * x) = x * Real.log m + Real.negMulLog x := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hm_neg : Real.negMulLog ((m : ℝ)⁻¹) = (m : ℝ)⁻¹ * Real.log m := by
    simp [Real.negMulLog, Real.log_inv]
  rw [Real.negMulLog_mul, hm_neg]; field_simp [hm0.ne']

private lemma bornProb_ketBra_smul_ketBra {m : ℕ} (c : ℝ) (ψ φ : EuclideanSpace ℂ (Fin m)) :
    Matrix.bornProb (Matrix.ketBra ψ) (c • Matrix.ketBra φ) = c * ‖⟪ψ, φ⟫_ℂ‖ ^ 2 := by
  rw [Matrix.bornProb_def, Matrix.mul_smul, Matrix.trace_smul, RCLike.re_to_complex,
    Complex.real_smul, Complex.re_ofReal_mul, ← RCLike.re_to_complex, ← Matrix.bornProb_def,
    Matrix.bornProb_ketBra_ketBra]

private lemma inner_pyramidStateAB_stdBasisVec {m : ℕ} (a b : ℝ) (j k : Fin m) :
    ⟪pyramidStateAB m a b j, stdBasisVec m k⟫_ℂ = if k = j then (a : ℂ) else (b : ℂ) := by
  rw [PiLp.inner_apply]
  have ht : ∀ i : Fin m, ⟪(pyramidStateAB m a b j).ofLp i, (stdBasisVec m k).ofLp i⟫_ℂ =
      if i = k then (if k = j then (a : ℂ) else (b : ℂ)) else 0 := fun i ↦ by
    rw [RCLike.inner_apply, pyramidStateAB_apply, stdBasisVec_apply]
    by_cases hik : i = k
    · subst hik; by_cases hkj : i = j <;> simp [hkj]
    · simp [hik]
  simp_rw [ht]; simp

private lemma inner_pyramidStateAB_pyramidAxisVec {m : ℕ} (hm : 1 ≤ m) (a b : ℝ) (j : Fin m) :
    ⟪pyramidStateAB m a b j, pyramidAxisVec m⟫_ℂ =
      (((a + ((m : ℝ) - 1) * b) / Real.sqrt m : ℝ) : ℂ) := by
  rw [PiLp.inner_apply]
  have hsum : (∑ i : Fin m, ⟪(pyramidStateAB m a b j).ofLp i, (pyramidAxisVec m).ofLp i⟫_ℂ) =
      (((Real.sqrt m)⁻¹ : ℝ) : ℂ) * ∑ i : Fin m, if i = j then (a : ℂ) else (b : ℂ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [pyramidStateAB_apply, pyramidAxisVec_apply, RCLike.inner_apply]
    split_ifs <;> simp [mul_comm]
  rw [hsum, sum_single_const_complex hm j (a : ℂ) (b : ℂ) _ (by simp) fun i hi ↦ by simp [hi]]
  push_cast; ring

/-! ### Part 1: Table 1 Degenerate Regimes -/

/-- For an `ort` pyramid ($a = b = m^{-1/2}$), every state equals `pyramidAxisVec m`, so the
accessible information vanishes (`main.tex:65-70`, `98`). -/
theorem ort_pyramid_accessibleInfoLog2 {m : ℕ} {a b : ℝ} (hort : IsOrtPyramid m a b) :
    Matrix.accessibleInfoLog2 (pyramidPrior m) (pyramidEnsemble m a b) = 0 := by
  rw [isOrtPyramid_iff] at hort
  obtain ⟨hm, rfl, rfl⟩ := hort
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hab : ((Real.sqrt m)⁻¹) ^ 2 + ((m : ℝ) - 1) * ((Real.sqrt m)⁻¹) ^ 2 = 1 := by
    rw [inv_pow, Real.sq_sqrt hm0.le]; field_simp [hm0.ne']; ring
  have hconst : ∀ j : Fin m,
      pyramidEnsemble m (Real.sqrt m)⁻¹ (Real.sqrt m)⁻¹ j =
        Matrix.ketBra (pyramidAxisVec m) := fun j ↦ by
    rw [pyramidEnsemble_apply]
    exact congrArg Matrix.ketBra (by ext i; simp [pyramidStateAB_apply, pyramidAxisVec_apply])
  exact Matrix.accessibleInfoLog2_const_eq_zero
    (isQuantumEnsemble_pyramidEnsemble hm hab) ⟨Matrix.ketBra (pyramidAxisVec m), hconst⟩

private lemma stdBasisVec_eq_basisFun (m : ℕ) (k : Fin m) :
    stdBasisVec m k = EuclideanSpace.basisFun (Fin m) ℂ k := by
  ext i
  rw [stdBasisVec_apply, EuclideanSpace.basisFun_apply, PiLp.single_apply, eq_comm]

/-- The computational-basis rank-one projectors `{|e_k⟩⟨e_k|}` form a POVM for every `m : ℕ`. -/
theorem isPOVM_stdBasisVec (m : ℕ) :
    Matrix.IsFinitePOVM (fun k : Fin m ↦ Matrix.ketBra (stdBasisVec m k)) := by
  have hfun : (fun k : Fin m ↦ Matrix.ketBra (stdBasisVec m k)) =
      fun k : Fin m ↦ Matrix.ketBra (EuclideanSpace.basisFun (Fin m) ℂ k) := by
    funext k; rw [stdBasisVec_eq_basisFun]
  rw [hfun]
  exact Matrix.isFinitePOVM_orthonormalBasis (EuclideanSpace.basisFun (Fin m) ℂ)

private lemma orthogonal_ensemble_eq_basisFun {m : ℕ} (hm : 1 ≤ m) :
    pyramidPrior m = (fun _ : Fin m ↦ (Fintype.card (Fin m) : ℝ)⁻¹) ∧
      pyramidEnsemble m 1 0 =
        (fun j : Fin m ↦ Matrix.ketBra (EuclideanSpace.basisFun (Fin m) ℂ j)) := by
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  refine ⟨by funext j; simp [pyramidPrior_apply], by
    funext j; rw [pyramidEnsemble_apply, ← stdBasisVec_eq_basisFun]
    exact congrArg Matrix.ketBra (by ext i; simp [pyramidStateAB_apply, stdBasisVec_apply])⟩

/-- The computational-basis POVM attains $\log_2 m$ bits of mutual information on an orthogonal
quantum pyramid (`main.tex:71-75`). -/
theorem ensembleMutualInfoLog2_orthogonal_stdBasisVec {m : ℕ} {a b : ℝ}
    (horth : IsOrthogonalPyramid m a b) :
    Matrix.ensembleMutualInfoLog2 (pyramidPrior m) (pyramidEnsemble m a b)
      (fun k ↦ Matrix.ketBra (stdBasisVec m k)) = Real.logb 2 m := by
  rw [isOrthogonalPyramid_iff] at horth
  obtain ⟨hm, rfl, rfl⟩ := horth
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  obtain ⟨hprior, hens_eq⟩ := orthogonal_ensemble_eq_basisFun hm
  have hpovm_eq : (fun k : Fin m ↦ Matrix.ketBra (stdBasisVec m k)) =
      fun k : Fin m ↦ Matrix.ketBra (EuclideanSpace.basisFun (Fin m) ℂ k) := by
    funext k; rw [stdBasisVec_eq_basisFun]
  rw [hprior, hens_eq, hpovm_eq]
  simpa using Matrix.ensembleMutualInfoLog2_orthonormalBasis (EuclideanSpace.basisFun (Fin m) ℂ)

/-- An orthogonal quantum pyramid ($a = 1, b = 0$) has accessible information $\log_2 m$ bits
(`main.tex:71-75`, `98`). -/
theorem orthogonal_pyramid_accessibleInfoLog2 {m : ℕ} {a b : ℝ}
    (horth : IsOrthogonalPyramid m a b) :
    Matrix.accessibleInfoLog2 (pyramidPrior m) (pyramidEnsemble m a b) = Real.logb 2 m := by
  rw [isOrthogonalPyramid_iff] at horth
  obtain ⟨hm, rfl, rfl⟩ := horth
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  obtain ⟨hprior, hens_eq⟩ := orthogonal_ensemble_eq_basisFun hm
  rw [hprior, hens_eq]
  simpa using Matrix.accessibleInfoLog2_orthonormalBasis (EuclideanSpace.basisFun (Fin m) ℂ)

/-- At $m = 2$, a flat pyramid has $\ket{\psi_1} = -\ket{\psi_0}$, so all ensemble density
matrices coincide and the accessible information is $0$ (`main.tex:280, 285`). -/
theorem flat_two_accessibleInfoLog2 {a b : ℝ} (hflat : IsFlatPyramid 2 a b) :
    Matrix.accessibleInfoLog2 (pyramidPrior 2) (pyramidEnsemble 2 a b) = 0 := by
  have hab := hflat.norm_sq_eq_one
  rw [isFlatPyramid_iff] at hflat
  obtain ⟨_, rfl, rfl⟩ := hflat
  let a₀ : ℝ := Real.sqrt (((2 : ℝ) - 1) / 2)
  let b₀ : ℝ := -(Real.sqrt ((2 : ℝ) * ((2 : ℝ) - 1)))⁻¹
  have hb₀ : b₀ = -a₀ := by
    dsimp [a₀, b₀]
    rw [show ((2 : ℝ) - 1) / 2 = 2⁻¹ by norm_num, show (2 : ℝ) * ((2 : ℝ) - 1) = 2 by norm_num,
      Real.sqrt_inv]
  have hstate1 : pyramidStateAB 2 a₀ b₀ 1 = (-1 : ℝ) • pyramidStateAB 2 a₀ b₀ 0 := by
    ext i; fin_cases i <;> simp [pyramidStateAB_apply, hb₀]
  have hconst : ∀ j : Fin 2,
      pyramidEnsemble 2 a₀ b₀ j = Matrix.ketBra (pyramidStateAB 2 a₀ b₀ 0) := fun j ↦ by
    rw [pyramidEnsemble_apply]
    fin_cases j
    · rfl
    · change Matrix.ketBra (pyramidStateAB 2 a₀ b₀ 1) = _
      rw [hstate1, Matrix.ketBra_smul_real]; norm_num
  exact Matrix.accessibleInfoLog2_const_eq_zero
    (isQuantumEnsemble_pyramidEnsemble (by omega) hab) ⟨_, hconst⟩

/-! ### Part 2: Average State Spectral Decomposition & Square-Root Measurement (SRM) -/

/-- Matrix entries of $\ketbra{e_0}$ equal $1/m$ for $1 \le m$. -/
theorem ketBra_pyramidAxisVec_apply {m : ℕ} (hm : 1 ≤ m) (i j : Fin m) :
    Matrix.ketBra (pyramidAxisVec m) i j = (((m : ℝ)⁻¹ : ℝ) : ℂ) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  rw [Matrix.ketBra_apply, pyramidAxisVec_apply, pyramidAxisVec_apply, RCLike.star_def,
    Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hm0.le]

private lemma ketBra_pyramidAxisVec_mul_ketBra_pyramidAxisVec {m : ℕ} (hm : 1 ≤ m) :
    Matrix.ketBra (pyramidAxisVec m) * Matrix.ketBra (pyramidAxisVec m) =
      Matrix.ketBra (pyramidAxisVec m) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  ext i j
  simp only [Matrix.mul_apply, ketBra_pyramidAxisVec_apply hm, Finset.sum_const,
    Finset.card_fin, nsmul_eq_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_mul]
  exact congrArg Complex.ofReal (by rw [← mul_assoc, mul_inv_cancel₀ hm0.ne', one_mul])

/-- Spectral decomposition of the average pyramid state:
$\bar{\rho} = \frac{(a-b)^2}{m}(I - \ketbra{e_0}) + \frac{(a+(m-1)b)^2}{m}\ketbra{e_0}$
(`main.tex:56, 151-155`). -/
theorem ensembleAvgState_pyramidEnsemble {m : ℕ} (hm : 1 ≤ m) (a b : ℝ) :
    Matrix.ensembleAvgState (pyramidPrior m) (pyramidEnsemble m a b) =
      ((a - b) ^ 2 / m : ℝ) • (1 - Matrix.ketBra (pyramidAxisVec m)) +
        ((a + ((m : ℝ) - 1) * b) ^ 2 / m : ℝ) • Matrix.ketBra (pyramidAxisVec m) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hm_ne : (m : ℂ) ≠ 0 := by exact_mod_cast hm0.ne'
  have hstar : ∀ (P : Prop) [Decidable P],
      star (if P then (a : ℂ) else (b : ℂ)) = if P then (a : ℂ) else (b : ℂ) := fun P _ ↦ by
    split_ifs <;> simp
  ext i k
  simp only [Matrix.ensembleAvgState_apply, pyramidPrior_apply, pyramidEnsemble_apply,
    Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply,
    ketBra_pyramidAxisVec_apply hm, Complex.real_smul, Matrix.ketBra_apply,
    pyramidStateAB_apply, hstar, ← Finset.mul_sum]
  by_cases hik : i = k
  · subst hik
    have hsum : (∑ j : Fin m, (if i = j then (a : ℂ) else (b : ℂ)) *
        (if i = j then (a : ℂ) else (b : ℂ))) =
        (a : ℂ) ^ 2 + ((m : ℂ) - 1) * (b : ℂ) ^ 2 :=
      sum_single_const_complex hm i ((a : ℂ) ^ 2) ((b : ℂ) ^ 2)
        (fun j ↦ (if i = j then (a : ℂ) else (b : ℂ)) * (if i = j then (a : ℂ) else (b : ℂ)))
        (by simp [sq]) (fun j hj ↦ by simp [hj.symm, sq])
    rw [hsum]; simp only [↓reduceIte]; push_cast
    field_simp [hm_ne]; ring
  · have hsum : (∑ j : Fin m, (if i = j then (a : ℂ) else (b : ℂ)) *
        (if k = j then (a : ℂ) else (b : ℂ))) =
        2 * (a : ℂ) * (b : ℂ) + ((m : ℂ) - 2) * (b : ℂ) ^ 2 := by
      have h := sum_two_const_complex hik ((a : ℂ) * (b : ℂ)) ((b : ℂ) ^ 2)
        (fun j ↦ (if i = j then (a : ℂ) else (b : ℂ)) * (if k = j then (a : ℂ) else (b : ℂ)))
        (by simp [Ne.symm hik]) (by simp [hik, mul_comm])
        fun j hji hjk ↦ by simp [hji.symm, hjk.symm, sq]
      rw [h]; ring
    rw [hsum]; simp only [hik, ↓reduceIte]; push_cast
    field_simp [hm_ne]; ring

private lemma proj_comb_mul {m : ℕ} (P₀ : Matrix (Fin m) (Fin m) ℂ) (hP₀ : P₀ * P₀ = P₀)
    (α₁ β₁ α₂ β₂ : ℂ) :
    (α₁ • (1 - P₀) + β₁ • P₀) * (α₂ • (1 - P₀) + β₂ • P₀) =
      (α₁ * α₂) • (1 - P₀) + (β₁ * β₂) • P₀ := by
  have h10 : (1 - P₀) * P₀ = 0 := by rw [sub_mul, one_mul, hP₀, sub_self]
  have h01 : P₀ * (1 - P₀) = 0 := by rw [mul_sub, mul_one, hP₀, sub_self]
  have h11 : (1 - P₀) * (1 - P₀) = 1 - P₀ := by
    rw [sub_mul, one_mul, mul_sub, mul_one, hP₀, sub_self, sub_zero]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, h11, h10, h01, hP₀,
    smul_zero, add_zero, zero_add, mul_comm α₁ α₂, mul_comm β₁ β₂]

/-- Square-root measurement (SRM) identities for nondegenerate pyramids (`main.tex:151-155`):
for $b < a$ and $a + (m - 1)b > 0$, $\bar{\rho}^{-1/2} \bar{\rho}^{-1/2} \bar{\rho} = I$ and
$m^{-1/2} \bar{\rho}^{-1/2} \ket{\psi_j} = \ket{e_j}$. -/
theorem srm_formula_pyramid {m : ℕ} (hm : 1 ≤ m) {a b : ℝ} (hba : b < a)
    (hab0 : 0 < a + ((m : ℝ) - 1) * b) :
    let invSqrtAvg : Matrix (Fin m) (Fin m) ℂ :=
      ((Real.sqrt m / (a - b) : ℝ) : ℂ) • (1 - Matrix.ketBra (pyramidAxisVec m)) +
        ((Real.sqrt m / (a + ((m : ℝ) - 1) * b) : ℝ) : ℂ) • Matrix.ketBra (pyramidAxisVec m);
    invSqrtAvg * invSqrtAvg *
        Matrix.ensembleAvgState (pyramidPrior m) (pyramidEnsemble m a b) = 1 ∧
      ∀ j : Fin m,
        (Real.sqrt m : ℂ)⁻¹ • WithLp.toLp 2 (invSqrtAvg *ᵥ (pyramidStateAB m a b j).ofLp) =
          stdBasisVec m j := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hsqrt_ne : (Real.sqrt m : ℝ) ≠ 0 := (Real.sqrt_pos.2 hm0).ne'
  have hsub_ne : (a - b : ℝ) ≠ 0 := (sub_pos.2 hba).ne'
  have hsum_ne : (a + ((m : ℝ) - 1) * b : ℝ) ≠ 0 := hab0.ne'
  set P₀ : Matrix (Fin m) (Fin m) ℂ := Matrix.ketBra (pyramidAxisVec m)
  have hP₀ : P₀ * P₀ = P₀ := ketBra_pyramidAxisVec_mul_ketBra_pyramidAxisVec hm
  set invSqrtAvg : Matrix (Fin m) (Fin m) ℂ :=
    ((Real.sqrt m / (a - b) : ℝ) : ℂ) • (1 - P₀) +
      ((Real.sqrt m / (a + ((m : ℝ) - 1) * b) : ℝ) : ℂ) • P₀
  refine ⟨?_, fun j ↦ ?_⟩
  · rw [ensembleAvgState_pyramidEnsemble hm a b]
    change invSqrtAvg * invSqrtAvg *
      (((a - b) ^ 2 / m : ℝ) • (1 - P₀) + ((a + ((m : ℝ) - 1) * b) ^ 2 / m : ℝ) • P₀) = 1
    have hsmul1 : ∀ (r : ℝ) (M : Matrix (Fin m) (Fin m) ℂ), r • M = (r : ℂ) • M := fun r M ↦ by
      ext i k; simp [RCLike.real_smul_eq_coe_mul]
    rw [hsmul1, hsmul1, proj_comb_mul P₀ hP₀, proj_comb_mul P₀ hP₀]
    have hc1 : (((Real.sqrt m / (a - b) : ℝ) : ℂ) * ((Real.sqrt m / (a - b) : ℝ) : ℂ)) *
        (((a - b) ^ 2 / m : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
      exact congrArg Complex.ofReal (by
        rw [← sq, div_pow, Real.sq_sqrt hm0.le]; field_simp [hm0.ne', hsub_ne])
    have hc2 : (((Real.sqrt m / (a + ((m : ℝ) - 1) * b) : ℝ) : ℂ) *
        ((Real.sqrt m / (a + ((m : ℝ) - 1) * b) : ℝ) : ℂ)) *
        (((a + ((m : ℝ) - 1) * b) ^ 2 / m : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
      exact congrArg Complex.ofReal (by
        rw [← sq, div_pow, Real.sq_sqrt hm0.le]; field_simp [hm0.ne', hsum_ne])
    rw [hc1, hc2, one_smul, one_smul, sub_add_cancel]
  · ext i
    simp only [PiLp.smul_apply, smul_eq_mul, stdBasisVec_apply]
    have hP₀ψ : (P₀ *ᵥ (pyramidStateAB m a b j).ofLp) i =
        (((a + ((m : ℝ) - 1) * b) / m : ℝ) : ℂ) := by
      simp only [Matrix.mulVec, dotProduct, P₀, ketBra_pyramidAxisVec_apply hm,
        pyramidStateAB_apply, ← Finset.mul_sum]
      rw [sum_single_const_complex hm j (a : ℂ) (b : ℂ) _ (by simp) fun k hk ↦ by simp [hk]]
      push_cast; ring
    have hmv : (invSqrtAvg *ᵥ (pyramidStateAB m a b j).ofLp) i =
        ((Real.sqrt m / (a - b) : ℝ) : ℂ) *
          ((pyramidStateAB m a b j).ofLp i - (P₀ *ᵥ (pyramidStateAB m a b j).ofLp) i) +
        ((Real.sqrt m / (a + ((m : ℝ) - 1) * b) : ℝ) : ℂ) *
          (P₀ *ᵥ (pyramidStateAB m a b j).ofLp) i := by
      simp [invSqrtAvg, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec]
    have hterm2 : (Real.sqrt m / (a + ((m : ℝ) - 1) * b)) *
        ((a + ((m : ℝ) - 1) * b) / m) = Real.sqrt m / m := by
      field_simp [hsum_ne]
    rw [hmv, hP₀ψ, pyramidStateAB_apply]
    by_cases hij : i = j
    · have hid : (Real.sqrt m)⁻¹ *
          ((Real.sqrt m / (a - b)) * (a - (a + ((m : ℝ) - 1) * b) / m) +
            (Real.sqrt m / (a + ((m : ℝ) - 1) * b)) * ((a + ((m : ℝ) - 1) * b) / m)) = 1 := by
        rw [hterm2]; field_simp [hsqrt_ne, hsub_ne, hm0.ne']; ring
      have hidC := congrArg Complex.ofReal hid
      push_cast at hidC; simpa [hij] using hidC
    · have hid : (Real.sqrt m)⁻¹ *
          ((Real.sqrt m / (a - b)) * (b - (a + ((m : ℝ) - 1) * b) / m) +
            (Real.sqrt m / (a + ((m : ℝ) - 1) * b)) * ((a + ((m : ℝ) - 1) * b) / m)) = 0 := by
        rw [hterm2]; field_simp [hsqrt_ne, hsub_ne, hm0.ne']; ring
      have hidC := congrArg Complex.ofReal hid
      push_cast at hidC; simpa [hij] using hidC

private lemma acuteSome_block_mutualInfo {m : ℕ} (hm : 1 ≤ m) (pDiag pOff : ℝ)
    (bp : Fin m → Fin m → ℝ) (hbp : ∀ j k, bp j k = if k = j then pDiag else pOff) :
    (∑ k : Fin m, Real.negMulLog (∑ j : Fin m, (m : ℝ)⁻¹ * bp j k)) -
      ∑ j : Fin m, ∑ k : Fin m, Real.negMulLog ((m : ℝ)⁻¹ * bp j k) =
      Real.negMulLog (pDiag + ((m : ℝ) - 1) * pOff) - Real.negMulLog pDiag -
        ((m : ℝ) - 1) * Real.negMulLog pOff := by
  have hmarg : ∀ k : Fin m, (∑ j : Fin m, (m : ℝ)⁻¹ * bp j k) =
      (m : ℝ)⁻¹ * (pDiag + ((m : ℝ) - 1) * pOff) := fun k ↦ by
    simp_rw [hbp, ← Finset.mul_sum]
    exact congrArg ((m : ℝ)⁻¹ * ·) (sum_single_const_real hm k pDiag pOff
      (fun j ↦ if k = j then pDiag else pOff) (by simp) fun j hj ↦ by simp [hj.symm])
  have hjoint : ∀ j : Fin m, (∑ k : Fin m, Real.negMulLog ((m : ℝ)⁻¹ * bp j k)) =
      Real.negMulLog ((m : ℝ)⁻¹ * pDiag) + ((m : ℝ) - 1) * Real.negMulLog ((m : ℝ)⁻¹ * pOff) :=
    fun j ↦ by
      simp_rw [hbp]
      exact sum_single_const_real hm j _ _
        (fun k ↦ Real.negMulLog ((m : ℝ)⁻¹ * if k = j then pDiag else pOff))
        (by simp) fun k hk ↦ by simp [hk]
  have h1 : (∑ k : Fin m, Real.negMulLog (∑ j : Fin m, (m : ℝ)⁻¹ * bp j k)) =
      (pDiag + ((m : ℝ) - 1) * pOff) * Real.log m +
        Real.negMulLog (pDiag + ((m : ℝ) - 1) * pOff) := by
    simp_rw [hmarg, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_negMulLog_inv_card hm]
  have h2 : (∑ j : Fin m, ∑ k : Fin m, Real.negMulLog ((m : ℝ)⁻¹ * bp j k)) =
      (pDiag + ((m : ℝ) - 1) * pOff) * Real.log m +
        Real.negMulLog pDiag + ((m : ℝ) - 1) * Real.negMulLog pOff := by
    simp_rw [hjoint, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_add,
      mul_negMulLog_inv_card hm]
    rw [show (m : ℝ) * (((m : ℝ) - 1) * Real.negMulLog ((m : ℝ)⁻¹ * pOff)) =
        ((m : ℝ) - 1) * ((m : ℝ) * Real.negMulLog ((m : ℝ)⁻¹ * pOff)) by ring,
      mul_negMulLog_inv_card hm pOff]
    ring
  rw [h1, h2]; ring

/-- Evaluating the computational-basis / SRM measurement `fun k ↦ ketBra (stdBasisVec m k)` on a
pyramid ensemble with $a^2 = p$ gives `srmInfo m p` (`main.tex:148`). -/
theorem srm_mutualInfoLog2 {m : ℕ} (hm : 2 ≤ m) {a b p : ℝ}
    (hab : a ^ 2 + ((m : ℝ) - 1) * b ^ 2 = 1) (hap : a ^ 2 = p) :
    Matrix.ensembleMutualInfoLog2 (pyramidPrior m) (pyramidEnsemble m a b)
      (fun k ↦ Matrix.ketBra (stdBasisVec m k)) = srmInfo m p := by
  have hm1 : 1 ≤ m := by omega
  have hm_sub_ne : (m : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hq : b ^ 2 = qParam m p := by
    rw [qParam_eq]; exact eq_div_of_mul_eq hm_sub_ne (by linarith)
  have hbp : ∀ j k : Fin m,
      Matrix.bornProb (pyramidEnsemble m a b j) (Matrix.ketBra (stdBasisVec m k)) =
        if k = j then p else qParam m p := fun j k ↦ by
    rw [pyramidEnsemble_apply, Matrix.bornProb_ketBra_ketBra, inner_pyramidStateAB_stdBasisVec]
    by_cases hkj : k = j
    · simp [hkj, Complex.norm_real, Real.norm_eq_abs, sq_abs, hap]
    · simp [hkj, Complex.norm_real, Real.norm_eq_abs, sq_abs, hq]
  have hblock := acuteSome_block_mutualInfo hm1 p (qParam m p)
    (fun j k ↦ Matrix.bornProb (pyramidEnsemble m a b j) (Matrix.ketBra (stdBasisVec m k))) hbp
  have hsum1 : p + ((m : ℝ) - 1) * qParam m p = 1 := by
    rw [qParam_eq, mul_div_cancel₀ _ hm_sub_ne, add_sub_cancel]
  rw [Matrix.ensembleMutualInfoLog2_def, Matrix.ensembleMutualInfo_def]
  simp_rw [pyramidPrior_apply, sum_negMulLog_inv_card m hm1]
  rw [add_sub_assoc, hblock, hsum1, Real.negMulLog_one, zero_sub, srmInfo_eq, Real.negMulLog,
    Real.negMulLog, Real.logb, Real.logb, Real.logb]
  field_simp [(Real.log_pos one_lt_two).ne']; ring

/-! ### Part 3: General Pure-State Pyramid Duality Upper Bounds -/

private lemma bornProb_avgState_ketBra {m : ℕ} (hm : 1 ≤ m) (a b : ℝ)
    (w : EuclideanSpace ℂ (Fin m)) :
    Matrix.bornProb (Matrix.ensembleAvgState (pyramidPrior m) (pyramidEnsemble m a b))
      (Matrix.ketBra w) =
      ((a - b) ^ 2 / m) * (‖w‖ ^ 2 - ‖⟪pyramidAxisVec m, w⟫_ℂ‖ ^ 2) +
        ((a + ((m : ℝ) - 1) * b) ^ 2 / m) * ‖⟪pyramidAxisVec m, w⟫_ℂ‖ ^ 2 := by
  have hre : ∀ (r : ℝ) (M : Matrix (Fin m) (Fin m) ℂ),
      Matrix.bornProb (r • M) (Matrix.ketBra w) = r * Matrix.bornProb M (Matrix.ketBra w) :=
    fun r M ↦ by
      rw [Matrix.bornProb_def, Matrix.smul_mul, Matrix.trace_smul, RCLike.re_to_complex,
        Complex.real_smul, Complex.re_ofReal_mul, ← RCLike.re_to_complex, ← Matrix.bornProb_def]
  have hone : Matrix.bornProb (1 : Matrix (Fin m) (Fin m) ℂ) (Matrix.ketBra w) = ‖w‖ ^ 2 := by
    rw [Matrix.bornProb_def, one_mul, Matrix.trace_ketBra, RCLike.ofReal_re]
  rw [ensembleAvgState_pyramidEnsemble hm a b, Matrix.bornProb_def, Matrix.add_mul,
    Matrix.trace_add, map_add, ← Matrix.bornProb_def, ← Matrix.bornProb_def, hre, hre,
    Matrix.bornProb_def, Matrix.sub_mul, Matrix.trace_sub, map_sub, ← Matrix.bornProb_def,
    ← Matrix.bornProb_def, hone, Matrix.bornProb_ketBra_ketBra]

private lemma sum_pyramidStateAB_eq {m : ℕ} (hm : 1 ≤ m) (a b : ℝ) :
    (∑ j : Fin m, pyramidStateAB m a b j) =
      (((a + ((m : ℝ) - 1) * b) * Real.sqrt m : ℝ) : ℂ) • pyramidAxisVec m := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  ext i
  simp only [PiLp.smul_apply, smul_eq_mul, pyramidAxisVec_apply]
  have hcoord : (∑ j : Fin m, pyramidStateAB m a b j).ofLp i =
      ∑ j : Fin m, if i = j then (a : ℂ) else (b : ℂ) := by
    rw [WithLp.ofLp_sum]; simp [pyramidStateAB_apply]
  rw [hcoord, sum_single_const_complex hm i (a : ℂ) (b : ℂ)
    (fun j ↦ if i = j then (a : ℂ) else (b : ℂ)) (by simp) fun j hj ↦ by simp [hj.symm]]
  have hsqrtC : (Real.sqrt m : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hm0).ne'
  push_cast; field_simp [hsqrtC]

private lemma duality_witness_data {m : ℕ} (hm : 1 ≤ m) (a b : ℝ)
    (w : EuclideanSpace ℂ (Fin m)) :
    let q : ℝ := Matrix.bornProb
      (Matrix.ensembleAvgState (pyramidPrior m) (pyramidEnsemble m a b)) (Matrix.ketBra w);
    0 < q →
      let z : EuclideanSpace ℂ (Fin m) :=
        (Real.sqrt ((m : ℝ) * q))⁻¹ •
          WithLp.toLp 2 (fun j : Fin m ↦ ⟪pyramidStateAB m a b j, w⟫_ℂ);
      ‖z‖ = 1 ∧
        q * complexCoordEntropyLog2 z =
          q * (∑ j : Fin m, Real.negMulLog (pyramidPrior m j *
            Matrix.bornProb (pyramidEnsemble m a b j) (Matrix.ketBra w) / q)) / Real.log 2 ∧
        q * ‖complexCoordSum z‖ ^ 2 =
          (a + ((m : ℝ) - 1) * b) ^ 2 * ‖⟪pyramidAxisVec m, w⟫_ℂ‖ ^ 2 := by
  intro q hq z
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hmq : 0 < (m : ℝ) * q := mul_pos hm0 hq
  have hsqrt_mq : 0 < Real.sqrt ((m : ℝ) * q) := Real.sqrt_pos.2 hmq
  let u : EuclideanSpace ℂ (Fin m) :=
    WithLp.toLp 2 (fun j : Fin m ↦ ⟪pyramidStateAB m a b j, w⟫_ℂ)
  have hq_eq : q = (m : ℝ)⁻¹ * ∑ j : Fin m, ‖⟪pyramidStateAB m a b j, w⟫_ℂ‖ ^ 2 := by
    dsimp [q]
    rw [Matrix.bornProb_ensembleAvgState]
    simp_rw [pyramidPrior_apply, pyramidEnsemble_apply, Matrix.bornProb_ketBra_ketBra]
    rw [← Finset.mul_sum]
  have hu_norm_sq : ‖u‖ ^ 2 = (m : ℝ) * q := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      hq_eq, ← mul_assoc, mul_inv_cancel₀ hm0.ne', one_mul]
  have hu_norm : ‖u‖ = Real.sqrt ((m : ℝ) * q) := by
    nlinarith [norm_nonneg u, Real.sq_sqrt hmq.le]
  have hz_norm : ‖z‖ = 1 := by
    change ‖(Real.sqrt ((m : ℝ) * q))⁻¹ • u‖ = 1
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hsqrt_mq.le), hu_norm,
      inv_mul_cancel₀ hsqrt_mq.ne']
  have hz_coord_sq : ∀ j : Fin m, ‖z.ofLp j‖ ^ 2 =
      pyramidPrior m j * Matrix.bornProb (pyramidEnsemble m a b j) (Matrix.ketBra w) / q :=
    fun j ↦ by
      have hz_j : z.ofLp j = (((Real.sqrt ((m : ℝ) * q))⁻¹ : ℝ) : ℂ) * u.ofLp j := rfl
      rw [hz_j, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg
        (inv_nonneg.2 hsqrt_mq.le), inv_pow, Real.sq_sqrt hmq.le,
        pyramidPrior_apply, pyramidEnsemble_apply, Matrix.bornProb_ketBra_ketBra]
      change ((m : ℝ) * q)⁻¹ * ‖⟪pyramidStateAB m a b j, w⟫_ℂ‖ ^ 2 = _
      rw [mul_inv, mul_comm (m : ℝ)⁻¹ q⁻¹, mul_assoc, div_eq_mul_inv]; ring
  have hz_ent : q * complexCoordEntropyLog2 z =
      q * (∑ j : Fin m, Real.negMulLog (pyramidPrior m j *
        Matrix.bornProb (pyramidEnsemble m a b j) (Matrix.ketBra w) / q)) / Real.log 2 := by
    rw [complexCoordEntropyLog2_eq]
    simp_rw [hz_coord_sq, Real.negMulLog, Real.logb, neg_mul, Finset.sum_neg_distrib,
      ← mul_div_assoc, ← Finset.sum_div]
    ring
  have hz_sum : q * ‖complexCoordSum z‖ ^ 2 =
      (a + ((m : ℝ) - 1) * b) ^ 2 * ‖⟪pyramidAxisVec m, w⟫_ℂ‖ ^ 2 := by
    have hsu : complexCoordSum u =
        (((a + ((m : ℝ) - 1) * b) * Real.sqrt m : ℝ) : ℂ) * ⟪pyramidAxisVec m, w⟫_ℂ := by
      rw [complexCoordSum_eq]
      change (∑ j : Fin m, ⟪pyramidStateAB m a b j, w⟫_ℂ) = _
      rw [← sum_inner, sum_pyramidStateAB_eq hm a b, inner_smul_left, Complex.conj_ofReal]
    have hsz : complexCoordSum z =
        (((Real.sqrt ((m : ℝ) * q))⁻¹ : ℝ) : ℂ) * complexCoordSum u := by
      rw [complexCoordSum_eq, complexCoordSum_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ rfl
    rw [hsz, hsu, norm_mul, norm_mul, mul_pow, mul_pow, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 hsqrt_mq.le), inv_pow,
      Real.sq_sqrt hmq.le, sq_abs, mul_pow, Real.sq_sqrt hm0.le]
    field_simp [hm0.ne', hq.ne']
  exact ⟨hz_norm, hz_ent, hz_sum⟩

private lemma pyramid_duality_core {m : ℕ} (hm : 1 ≤ m) {a b : ℝ}
    (hab : a ^ 2 + ((m : ℝ) - 1) * b ^ 2 = 1) (B : ℝ)
    (hstep : ∀ (n : ℕ) (w : Fin n → EuclideanSpace ℂ (Fin m)),
      (∑ l, Matrix.ketBra (w l) = 1) →
      let q : Fin n → ℝ := fun l ↦ Matrix.bornProb
        (Matrix.ensembleAvgState (pyramidPrior m) (pyramidEnsemble m a b)) (Matrix.ketBra (w l));
      B ≤ ∑ l : Fin n, if q l = 0 then 0 else q l * complexCoordEntropyLog2
        ((Real.sqrt ((m : ℝ) * q l))⁻¹ •
          WithLp.toLp 2 (fun j : Fin m ↦ ⟪pyramidStateAB m a b j, w l⟫_ℂ))) :
    Matrix.accessibleInfoLog2 (pyramidPrior m) (pyramidEnsemble m a b) ≤ Real.logb 2 m - B := by
  have hens := isQuantumEnsemble_pyramidEnsemble hm hab
  refine Matrix.accessibleInfoLog2_le_of_rankOne_bound hens fun n w hw ↦ ?_
  have hM : Matrix.IsFinitePOVM (fun l : Fin n ↦ Matrix.ketBra (w l)) :=
    Matrix.isFinitePOVM_iff.mpr ⟨fun l ↦ Matrix.posSemidef_ketBra (w l), hw⟩
  rw [Matrix.ensembleMutualInfoLog2_def, Matrix.ensembleMutualInfo_eq_prior_sub_cond_ite hens hM]
  simp_rw [pyramidPrior_apply, sum_negMulLog_inv_card m hm, sub_div, Finset.sum_div]
  rw [← Real.logb]
  let q : Fin n → ℝ := fun l ↦ Matrix.bornProb
    (Matrix.ensembleAvgState (pyramidPrior m) (pyramidEnsemble m a b)) (Matrix.ketBra (w l))
  have hq_eq : ∀ l : Fin n,
      (∑ i : Fin m, (m : ℝ)⁻¹ *
        Matrix.bornProb (pyramidEnsemble m a b i) (Matrix.ketBra (w l))) = q l := fun l ↦ by
    dsimp [q]; rw [Matrix.bornProb_ensembleAvgState]; simp_rw [pyramidPrior_apply]
  have hq_nonneg : ∀ l : Fin n, 0 ≤ q l := fun l ↦
    Matrix.bornProb_nonneg hens.isDensityMatrix_ensembleAvgState.posSemidef
      (Matrix.posSemidef_ketBra (w l))
  have hcond_eq : ∀ l : Fin n,
      (if q l = 0 then 0 else q l * ∑ j : Fin m, Real.negMulLog
        ((m : ℝ)⁻¹ * Matrix.bornProb (pyramidEnsemble m a b j) (Matrix.ketBra (w l)) / q l)) /
        Real.log 2 =
      if q l = 0 then 0 else q l * complexCoordEntropyLog2
        ((Real.sqrt ((m : ℝ) * q l))⁻¹ •
          WithLp.toLp 2 (fun j : Fin m ↦ ⟪pyramidStateAB m a b j, w l⟫_ℂ)) := fun l ↦ by
    by_cases hql : q l = 0
    · simp [hql]
    · have hql_pos : 0 < q l := lt_of_le_of_ne (hq_nonneg l) (Ne.symm hql)
      obtain ⟨_, hz_ent, _⟩ := duality_witness_data hm a b (w l) hql_pos
      simp_rw [pyramidPrior_apply] at hz_ent
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hql),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hql)]
      exact hz_ent.symm
  have hbound := hstep n w hw
  simp_rw [hq_eq, hcond_eq]
  linarith

/-- General affine-entropy duality upper bound for non-flat quantum pyramids
(`main.tex:125, 187`): any unit-sphere lower bound
$c_0 |S(z)|^2 - c_1 \le -\sum_j |z_j|^2 \log_2 |z_j|^2$ implies
$A(\mathcal{E}) \le \log_2 m - c_0 (a + (m - 1)b)^2 + c_1$. -/
theorem pyramid_accessibleInfoLog2_le_of_entropy_ineq {m : ℕ} (hm : 1 ≤ m) {a b : ℝ}
    (hab : a ^ 2 + ((m : ℝ) - 1) * b ^ 2 = 1) (hne : a ≠ b)
    (hsum : a + ((m : ℝ) - 1) * b ≠ 0) (c₀ c₁ : ℝ)
    (h_ent : ∀ z : EuclideanSpace ℂ (Fin m), ‖z‖ = 1 →
      c₀ * ‖complexCoordSum z‖ ^ 2 - c₁ ≤ complexCoordEntropyLog2 z) :
    Matrix.accessibleInfoLog2 (pyramidPrior m) (pyramidEnsemble m a b) ≤
      Real.logb 2 m - c₀ * (a + ((m : ℝ) - 1) * b) ^ 2 + c₁ := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hens := isQuantumEnsemble_pyramidEnsemble hm hab
  have he0_dens : (Matrix.ketBra (pyramidAxisVec m)).IsDensityMatrix :=
    Matrix.isDensityMatrix_ketBra (norm_pyramidAxisVec hm)
  have hcore := pyramid_duality_core hm hab (c₀ * (a + ((m : ℝ) - 1) * b) ^ 2 - c₁)
    fun n w hw ↦ by
      have hM : Matrix.IsFinitePOVM (fun l : Fin n ↦ Matrix.ketBra (w l)) :=
        Matrix.isFinitePOVM_iff.mpr ⟨fun l ↦ Matrix.posSemidef_ketBra (w l), hw⟩
      let q : Fin n → ℝ := fun l ↦ Matrix.bornProb
        (Matrix.ensembleAvgState (pyramidPrior m) (pyramidEnsemble m a b)) (Matrix.ketBra (w l))
      have hq_nonneg : ∀ l : Fin n, 0 ≤ q l := fun l ↦
        Matrix.bornProb_nonneg hens.isDensityMatrix_ensembleAvgState.posSemidef
          (Matrix.posSemidef_ketBra (w l))
      have hq_sum : ∑ l : Fin n, q l = 1 :=
        Matrix.sum_bornProb_eq_one hens.isDensityMatrix_ensembleAvgState hM
      have he0_sum : ∑ l : Fin n, ‖⟪pyramidAxisVec m, w l⟫_ℂ‖ ^ 2 = 1 := by
        simp_rw [← Matrix.bornProb_ketBra_ketBra]
        exact Matrix.sum_bornProb_eq_one he0_dens hM
      have hterm : ∀ l : Fin n,
          c₀ * (a + ((m : ℝ) - 1) * b) ^ 2 * ‖⟪pyramidAxisVec m, w l⟫_ℂ‖ ^ 2 - c₁ * q l ≤
            if q l = 0 then 0 else q l * complexCoordEntropyLog2
              ((Real.sqrt ((m : ℝ) * q l))⁻¹ •
                WithLp.toLp 2 (fun j : Fin m ↦ ⟪pyramidStateAB m a b j, w l⟫_ℂ)) := fun l ↦ by
        by_cases hql : q l = 0
        · have hql_exp := bornProb_avgState_ketBra hm a b (w l)
          change q l = _ at hql_exp
          rw [hql] at hql_exp
          have hc_sub : 0 < (a - b) ^ 2 / m := div_pos (sq_pos_of_ne_zero (sub_ne_zero.2 hne)) hm0
          have hc_sum : 0 < (a + ((m : ℝ) - 1) * b) ^ 2 / m :=
            div_pos (sq_pos_of_ne_zero hsum) hm0
          have hcs : ‖⟪pyramidAxisVec m, w l⟫_ℂ‖ ≤ ‖w l‖ := by
            simpa [norm_pyramidAxisVec hm] using norm_inner_le_norm (pyramidAxisVec m) (w l)
          have h1 : 0 ≤ ((a - b) ^ 2 / m) * (‖w l‖ ^ 2 - ‖⟪pyramidAxisVec m, w l⟫_ℂ‖ ^ 2) :=
            mul_nonneg hc_sub.le (sub_nonneg.2 (pow_le_pow_left₀ (norm_nonneg _) hcs 2))
          have h2 : 0 ≤ ((a + ((m : ℝ) - 1) * b) ^ 2 / m) * ‖⟪pyramidAxisVec m, w l⟫_ℂ‖ ^ 2 :=
            mul_nonneg hc_sum.le (sq_nonneg _)
          have he0_zero : ‖⟪pyramidAxisVec m, w l⟫_ℂ‖ ^ 2 = 0 :=
            (mul_eq_zero.1 (by linarith : ((a + ((m : ℝ) - 1) * b) ^ 2 / m) *
              ‖⟪pyramidAxisVec m, w l⟫_ℂ‖ ^ 2 = 0)).resolve_left hc_sum.ne'
          simp [hql, he0_zero]
        · have hql_pos : 0 < q l := lt_of_le_of_ne (hq_nonneg l) (Ne.symm hql)
          obtain ⟨hz_norm, _, hz_sum⟩ := duality_witness_data hm a b (w l) hql_pos
          have hineq := mul_le_mul_of_nonneg_left (h_ent _ hz_norm) hql_pos.le
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hql)]
          dsimp only [q] at hineq ⊢
          rw [mul_sub, mul_left_comm _ c₀, hz_sum] at hineq
          linarith
      have hsum_le := Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) ↦ hterm l
      simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum, he0_sum, hq_sum, mul_one] at hsum_le
      exact hsum_le
  linarith

/-- Flat-regime zero-sum entropy duality upper bound (`main.tex:210, 268`): any lower bound
$C \le -\sum_j |z_j|^2 \log_2 |z_j|^2$ on unit vectors with $\sum_j z_j = 0$ implies
$A(\mathcal{E}) \le \log_2 m - C$. -/
theorem flat_pyramid_accessibleInfoLog2_le_of_entropy_ineq {m : ℕ} {a b : ℝ}
    (hflat : IsFlatPyramid m a b) (C : ℝ)
    (h_ent : ∀ z : EuclideanSpace ℂ (Fin m), ‖z‖ = 1 → complexCoordSum z = 0 →
      C ≤ complexCoordEntropyLog2 z) :
    Matrix.accessibleInfoLog2 (pyramidPrior m) (pyramidEnsemble m a b) ≤ Real.logb 2 m - C := by
  have hab := hflat.norm_sq_eq_one
  have hflat_cos := hflat.edgeCosine_eq
  rw [isFlatPyramid_iff] at hflat
  have hm2 : 2 ≤ m := hflat.1
  have hm1 : 1 ≤ m := by omega
  have hsum_zero : a + ((m : ℝ) - 1) * b = 0 := by
    have hm1_ne : (m : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ m := by exact_mod_cast hm2
      linarith
    have hid : 1 + ((m : ℝ) - 1) * pyramidEdgeCosine m a b = (a + ((m : ℝ) - 1) * b) ^ 2 := by
      rw [pyramidEdgeCosine_eq]; linear_combination -hab
    rw [hflat_cos, mul_neg, mul_inv_cancel₀ hm1_ne, add_neg_cancel] at hid
    exact sq_eq_zero_iff.mp hid.symm
  have hens := isQuantumEnsemble_pyramidEnsemble hm1 hab
  refine pyramid_duality_core hm1 hab C fun n w hw ↦ ?_
  have hM : Matrix.IsFinitePOVM (fun l : Fin n ↦ Matrix.ketBra (w l)) :=
    Matrix.isFinitePOVM_iff.mpr ⟨fun l ↦ Matrix.posSemidef_ketBra (w l), hw⟩
  let q : Fin n → ℝ := fun l ↦ Matrix.bornProb
    (Matrix.ensembleAvgState (pyramidPrior m) (pyramidEnsemble m a b)) (Matrix.ketBra (w l))
  have hq_nonneg : ∀ l : Fin n, 0 ≤ q l := fun l ↦
    Matrix.bornProb_nonneg hens.isDensityMatrix_ensembleAvgState.posSemidef
      (Matrix.posSemidef_ketBra (w l))
  have hq_sum : ∑ l : Fin n, q l = 1 :=
    Matrix.sum_bornProb_eq_one hens.isDensityMatrix_ensembleAvgState hM
  have hterm : ∀ l : Fin n, C * q l ≤
      if q l = 0 then 0 else q l * complexCoordEntropyLog2
        ((Real.sqrt ((m : ℝ) * q l))⁻¹ •
          WithLp.toLp 2 (fun j : Fin m ↦ ⟪pyramidStateAB m a b j, w l⟫_ℂ)) := fun l ↦ by
    by_cases hql : q l = 0
    · simp [hql]
    · have hql_pos : 0 < q l := lt_of_le_of_ne (hq_nonneg l) (Ne.symm hql)
      obtain ⟨hz_norm, _, hz_sum⟩ := duality_witness_data hm1 a b (w l) hql_pos
      rw [hsum_zero, zero_pow two_ne_zero, zero_mul] at hz_sum
      have hcoord_sum_zero : complexCoordSum ((Real.sqrt ((m : ℝ) * q l))⁻¹ •
          WithLp.toLp 2 (fun j : Fin m ↦ ⟪pyramidStateAB m a b j, w l⟫_ℂ)) = 0 :=
        norm_eq_zero.1 (sq_eq_zero_iff.mp ((mul_eq_zero.1 hz_sum).resolve_left hql_pos.ne'))
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hql)]
      have hineq := mul_le_mul_of_nonneg_left (h_ent _ hz_norm hcoord_sum_zero) hql_pos.le
      linarith
  have hsum_le := Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) ↦ hterm l
  rwa [← Finset.mul_sum, hq_sum, mul_one] at hsum_le

/-! ### Part 4: POVM Validity & Mutual Information Evaluations -/

/-- Matrix sum identity for the `some k` block of `acutePOVM` and `obtusePOVM`:
$\sum_{k=1}^m \ketbra{\tilde{e}_k} = I + (t^2 - 1)\ketbra{e_0}$ (`main.tex:129-130`). -/
theorem sum_ketBra_acutePOVMVec_some {m : ℕ} (hm : 1 ≤ m) (t : ℝ) :
    ∑ k : Fin m, Matrix.ketBra (acutePOVMVec m t (some k)) =
      1 + (t ^ 2 - 1 : ℝ) • Matrix.ketBra (pyramidAxisVec m) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hm_ne : (m : ℂ) ≠ 0 := by exact_mod_cast hm0.ne'
  ext i j
  simp only [Matrix.sum_apply, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply,
    RCLike.real_smul_eq_coe_mul, ketBra_pyramidAxisVec_apply hm, Matrix.ketBra_apply,
    acutePOVMVec_some, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, stdBasisVec_apply,
    pyramidAxisVec_apply]
  have hs_real : (((t - 1) / Real.sqrt m : ℝ) : ℂ) * (((Real.sqrt m : ℝ)⁻¹ : ℝ) : ℂ) =
      (((t - 1) / m : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul]
    exact congrArg Complex.ofReal (by
      rw [div_eq_mul_inv, mul_assoc, ← mul_inv, Real.mul_self_sqrt hm0.le, ← div_eq_mul_inv])
  have hstar_ite : ∀ (P : Prop) [Decidable P],
      star (if P then (1 : ℂ) else 0) = if P then (1 : ℂ) else 0 := fun P _ ↦ by
    split_ifs <;> simp
  simp_rw [hs_real, star_add, hstar_ite, Complex.star_def, Complex.conj_ofReal]
  let s : ℂ := (((t - 1) / m : ℝ) : ℂ)
  have hterm : ∀ k : Fin m,
      ((if i = k then (1 : ℂ) else 0) + s) * ((if j = k then (1 : ℂ) else 0) + s) =
        (if k = i then (if i = j then 1 else 0) else 0) +
          s * (if k = i then 1 else 0) + s * (if k = j then 1 else 0) + s ^ 2 := fun k ↦ by
    by_cases hik : i = k <;> by_cases hjk : j = k
    · subst hik hjk; simp; ring
    · subst hik; simp [hjk, Ne.symm hjk]; ring
    · subst hjk; simp [hik, Ne.symm hik]; ring
    · simp [hik, hjk, Ne.symm hik, Ne.symm hjk]; ring
  rw [Finset.sum_congr rfl fun k _ ↦ hterm k]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  dsimp [s]; push_cast; field_simp [hm_ne]; ring

/-- `acutePOVM m t` is a valid POVM for all $1 \le m$ and $t \in [0, 1]$ (`main.tex:127-131`). -/
theorem isPOVM_acutePOVM {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : t ∈ Icc 0 1) :
    Matrix.IsFinitePOVM (acutePOVM m t) := by
  refine Matrix.isFinitePOVM_iff.mpr
    ⟨fun o ↦ by rw [acutePOVM_apply]; exact Matrix.posSemidef_ketBra _, ?_⟩
  rw [Fintype.sum_option]
  simp only [acutePOVM_apply, acutePOVMVec_none]
  have ht2 : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
  rw [Matrix.ketBra_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (sub_nonneg.2 ht2), sum_ketBra_acutePOVMVec_some hm t, ← add_assoc,
    add_comm ((1 - t ^ 2 : ℝ) • _), add_assoc, ← add_smul,
    show (1 - t ^ 2) + (t ^ 2 - 1) = 0 by ring, zero_smul, add_zero]

private lemma inner_pyramidStateAB_acutePOVMVec_some {m : ℕ} (hm : 1 ≤ m) (a b t : ℝ)
    (j k : Fin m) :
    ⟪pyramidStateAB m a b j, acutePOVMVec m t (some k)⟫_ℂ =
      (((if k = j then (((m : ℝ) - 1) * (a - b) + t * (a + ((m : ℝ) - 1) * b)) / m
        else (-(a - b) + t * (a + ((m : ℝ) - 1) * b)) / m : ℝ) : ℂ)) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hm_ne : (m : ℂ) ≠ 0 := by exact_mod_cast hm0.ne'
  rw [acutePOVMVec_some, inner_add_right, inner_smul_right,
    inner_pyramidStateAB_stdBasisVec, inner_pyramidStateAB_pyramidAxisVec hm]
  have h1 : (((t - 1) / Real.sqrt m : ℝ) : ℂ) *
      (((a + ((m : ℝ) - 1) * b) / Real.sqrt m : ℝ) : ℂ) =
      (((t - 1) * (a + ((m : ℝ) - 1) * b) / m : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul]
    exact congrArg Complex.ofReal (by rw [div_mul_div_comm, Real.mul_self_sqrt hm0.le])
  rw [h1]
  by_cases hkj : k = j <;> simp only [hkj, ↓reduceIte] <;> push_cast <;>
    field_simp [hm_ne] <;> ring

/-- Exact base-2 mutual information of `acutePOVM m t` on a normalized quantum pyramid
(`main.tex:127-149`). -/
theorem ensembleMutualInfoLog2_acutePOVM {m : ℕ} (hm : 1 ≤ m) {a b t : ℝ}
    (hab : a ^ 2 + ((m : ℝ) - 1) * b ^ 2 = 1) (ht : t ∈ Icc 0 1) :
    let pDiag := ((((m : ℝ) - 1) * (a - b) + t * (a + ((m : ℝ) - 1) * b)) / m) ^ 2;
    let pOff := ((-(a - b) + t * (a + ((m : ℝ) - 1) * b)) / m) ^ 2;
    Matrix.ensembleMutualInfoLog2 (pyramidPrior m) (pyramidEnsemble m a b) (acutePOVM m t) =
      ((m : ℝ) * Real.negMulLog ((pDiag + ((m : ℝ) - 1) * pOff) / m) -
        Real.negMulLog pDiag - ((m : ℝ) - 1) * Real.negMulLog pOff) / Real.log 2 := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  set s := a + ((m : ℝ) - 1) * b
  set pDiag := ((((m : ℝ) - 1) * (a - b) + t * s) / m) ^ 2
  set pOff := ((-(a - b) + t * s) / m) ^ 2
  set pNone := (1 - t ^ 2) * s ^ 2 / m
  have h1t2 : 0 ≤ 1 - t ^ 2 := sub_nonneg.2 (by nlinarith [ht.1, ht.2])
  have hbp_none : ∀ j : Fin m,
      Matrix.bornProb (pyramidEnsemble m a b j) (acutePOVM m t none) = pNone := fun j ↦ by
    rw [pyramidEnsemble_apply, acutePOVM_apply, acutePOVMVec_none, Matrix.bornProb_ketBra_ketBra,
      inner_smul_right, inner_pyramidStateAB_pyramidAxisVec hm, norm_mul, mul_pow,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
      Real.sq_sqrt h1t2, div_pow, Real.sq_sqrt hm0.le]
    dsimp [pNone, s]; ring
  have hbp_some : ∀ j k : Fin m,
      Matrix.bornProb (pyramidEnsemble m a b j) (acutePOVM m t (some k)) =
        if k = j then pDiag else pOff := fun j k ↦ by
    rw [pyramidEnsemble_apply, acutePOVM_apply, Matrix.bornProb_ketBra_ketBra,
      inner_pyramidStateAB_acutePOVMVec_some hm a b t j k, Complex.norm_real, Real.norm_eq_abs,
      sq_abs]
    split_ifs <;> rfl
  have htot : pDiag + ((m : ℝ) - 1) * pOff + pNone = 1 := by
    dsimp [pDiag, pOff, pNone, s]; field_simp [hm0.ne']; linear_combination (m : ℝ) ^ 2 * hab
  have hblock := acuteSome_block_mutualInfo hm pDiag pOff
    (fun j k ↦ Matrix.bornProb (pyramidEnsemble m a b j) (acutePOVM m t (some k))) hbp_some
  have hnone_diff : Real.negMulLog (∑ j : Fin m, (m : ℝ)⁻¹ * pNone) -
      ∑ j : Fin m, Real.negMulLog ((m : ℝ)⁻¹ * pNone) = -pNone * Real.log m := by
    simp_rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ hm0.ne', one_mul, mul_negMulLog_inv_card hm]
    ring
  rw [Matrix.ensembleMutualInfoLog2_def, Matrix.ensembleMutualInfo_def]
  simp_rw [Fintype.sum_option, pyramidPrior_apply, hbp_none, sum_negMulLog_inv_card m hm,
    Finset.sum_add_distrib]
  rw [add_sub_assoc (Real.log m), add_sub_add_comm, ← add_assoc, hnone_diff, hblock,
    show (pDiag + ((m : ℝ) - 1) * pOff) / m = (m : ℝ)⁻¹ * (pDiag + ((m : ℝ) - 1) * pOff) by ring,
    mul_negMulLog_inv_card hm, show Real.log m + -pNone * Real.log m =
      (1 - pNone) * Real.log m by ring, show 1 - pNone = pDiag + ((m : ℝ) - 1) * pOff by linarith]
  ring_nf

/-- At $t = 1$, `acutePOVM m 1` reduces to the SRM and achieves `srmInfo m p`
(`main.tex:135, 142`). -/
theorem ensembleMutualInfoLog2_acutePOVM_one {m : ℕ} (hm : 2 ≤ m) {a b p : ℝ}
    (hab : a ^ 2 + ((m : ℝ) - 1) * b ^ 2 = 1) (hap : a ^ 2 = p) :
    Matrix.ensembleMutualInfoLog2 (pyramidPrior m) (pyramidEnsemble m a b) (acutePOVM m 1) =
      srmInfo m p := by
  have hnone : acutePOVM m 1 none = 0 := by
    rw [acutePOVM_apply, acutePOVMVec_none]; simp [Matrix.ketBra_zero]
  have hsome : ∀ k : Fin m, acutePOVM m 1 (some k) = Matrix.ketBra (stdBasisVec m k) := fun k ↦ by
    rw [acutePOVM_apply, acutePOVMVec_some]; simp
  have hbp0 : ∀ j : Fin m, (pyramidEnsemble m a b j).bornProb 0 = 0 := fun j ↦ by
    rw [Matrix.bornProb_def]; simp
  rw [Matrix.ensembleMutualInfoLog2_def, Matrix.ensembleMutualInfo_def]
  simp only [Fintype.sum_option, hnone, hsome, hbp0, mul_zero,
    Finset.sum_const_zero, Real.negMulLog_zero, zero_add]
  rw [← Matrix.ensembleMutualInfo_def, ← Matrix.ensembleMutualInfoLog2_def]
  exact srm_mutualInfoLog2 hm hab hap

/-- Helper algebra: in the acute regime $1/m < p < 1$, `acuteOptParam m p ∈ [0, 1]`. -/
theorem acuteOptParam_mem_Icc {m : ℕ} (hm : 3 ≤ m) {p : ℝ}
    (hp_lo : 1 / (m : ℝ) < p) (hp_hi : p < 1) :
    acuteOptParam m p ∈ Icc 0 1 := by
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  have hm2 : (0 : ℝ) < (m : ℝ) - 2 := by linarith
  rw [acuteOptParam_eq]
  split_ifs with hge
  · exact ⟨zero_le_one, le_rfl⟩
  · have hlt : p < ((m : ℝ) - 1) / m := lt_of_not_ge hge
    have hp0 : 0 < p := (div_pos one_pos hm0).trans hp_lo
    have hq0 : 0 < qParam m p := by rw [qParam_eq]; exact div_pos (sub_pos.2 hp_hi) hm1
    have hqp : qParam m p < p := by
      rw [qParam_eq, div_lt_iff₀ hm1]
      have h1 : 1 < p * (m : ℝ) := (div_lt_iff₀ hm0).1 hp_lo
      linarith
    have hnum_pos : 0 < Real.sqrt p - Real.sqrt (qParam m p) :=
      sub_pos.2 (Real.sqrt_lt_sqrt hq0.le hqp)
    have hden_pos : 0 < Real.sqrt p + ((m : ℝ) - 1) * Real.sqrt (qParam m p) :=
      add_pos (Real.sqrt_pos.2 hp0) (mul_pos hm1 (Real.sqrt_pos.2 hq0))
    set t := (2 * ((m : ℝ) - 1) / ((m : ℝ) - 2)) *
        ((Real.sqrt p - Real.sqrt (qParam m p)) /
          (Real.sqrt p + ((m : ℝ) - 1) * Real.sqrt (qParam m p)))
    have h0 : 0 ≤ t := mul_nonneg (div_nonneg (mul_nonneg two_pos.le hm1.le) hm2.le)
      (div_nonneg hnum_pos.le hden_pos.le)
    have hp_le_q : Real.sqrt p ≤ ((m : ℝ) - 1) * Real.sqrt (qParam m p) := by
      have hsq : p ≤ ((m : ℝ) - 1) ^ 2 * qParam m p := by
        rw [qParam_eq, show ((m : ℝ) - 1) ^ 2 * ((1 - p) / ((m : ℝ) - 1)) =
          ((m : ℝ) - 1) * (1 - p) by field_simp [hm1.ne']]
        linarith [((lt_div_iff₀ hm0).1 hlt).le]
      nlinarith [Real.sqrt_nonneg p, Real.sqrt_nonneg (qParam m p),
        Real.sq_sqrt hp0.le, Real.sq_sqrt hq0.le]
    have h1 : t ≤ 1 := by
      dsimp [t]; rw [div_mul_div_comm, div_le_one (mul_pos hm2 hden_pos)]; nlinarith
    exact ⟨h0, h1⟩

/-- In the strongly acute regime $1/m < p \le (m-1)/m$, `acutePOVM m (acuteOptParam m p)` achieves
$\frac{m-1}{m-2} \log_2(m-1) (\sqrt{p} - \sqrt{q})^2$ (`main.tex:143`). -/
theorem ensembleMutualInfoLog2_acutePOVM_opt_of_le {m : ℕ} (hm : 3 ≤ m) {p : ℝ}
    (hp_lo : 1 / (m : ℝ) < p) (hp_hi : p ≤ ((m : ℝ) - 1) / m) :
    Matrix.ensembleMutualInfoLog2 (pyramidPrior m)
      (pyramidEnsemble m (Real.sqrt p) (Real.sqrt (qParam m p)))
      (acutePOVM m (acuteOptParam m p)) =
      ((m : ℝ) - 1) / ((m : ℝ) - 2) * Real.logb 2 ((m : ℝ) - 1) *
        (Real.sqrt p - Real.sqrt (qParam m p)) ^ 2 := by
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hm1_nat : 1 ≤ m := by omega
  have hm0 : (0 : ℝ) < m := by linarith
  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  have hm2 : (0 : ℝ) < (m : ℝ) - 2 := by linarith
  have hp_lt_one : p < 1 := hp_hi.trans_lt (by rw [div_lt_one hm0]; linarith)
  have hp0 : 0 < p := (div_pos one_pos hm0).trans hp_lo
  have hq0 : 0 < qParam m p := by rw [qParam_eq]; exact div_pos (sub_pos.2 hp_lt_one) hm1
  have hab : (Real.sqrt p) ^ 2 + ((m : ℝ) - 1) * (Real.sqrt (qParam m p)) ^ 2 = 1 := by
    rw [Real.sq_sqrt hp0.le, Real.sq_sqrt hq0.le, qParam_eq, mul_div_cancel₀ _ hm1.ne',
      add_sub_cancel]
  have ht_mem := acuteOptParam_mem_Icc hm hp_lo hp_lt_one
  set u := Real.sqrt p - Real.sqrt (qParam m p)
  set s := Real.sqrt p + ((m : ℝ) - 1) * Real.sqrt (qParam m p)
  have hs0 : 0 < s := add_pos (Real.sqrt_pos.2 hp0) (mul_pos hm1 (Real.sqrt_pos.2 hq0))
  have hts : acuteOptParam m p * s = (2 * ((m : ℝ) - 1) / ((m : ℝ) - 2)) * u := by
    rw [acuteOptParam_eq]
    split_ifs with hge
    · have heq : p = ((m : ℝ) - 1) / m := le_antisymm hp_hi hge
      have hq_eq : qParam m p = ((m : ℝ) * ((m : ℝ) - 1))⁻¹ := by
        rw [qParam_eq, heq]; field_simp [hm0.ne', hm1.ne']; ring
      have hsp_sq : (Real.sqrt p) ^ 2 = (((m : ℝ) - 1) * Real.sqrt (qParam m p)) ^ 2 := by
        rw [Real.sq_sqrt hp0.le, mul_pow, Real.sq_sqrt hq0.le, hq_eq, heq]
        field_simp [hm0.ne', hm1.ne']
      have hsp : Real.sqrt p = ((m : ℝ) - 1) * Real.sqrt (qParam m p) :=
        (sq_eq_sq₀ (Real.sqrt_nonneg _) (mul_nonneg hm1.le (Real.sqrt_nonneg _))).1 hsp_sq
      simp only [one_mul, s, u, hsp]; field_simp [hm2.ne']; ring
    · dsimp [s, u]; field_simp [hs0.ne']
  rw [ensembleMutualInfoLog2_acutePOVM hm1_nat hab ht_mem,
    show Real.sqrt p - Real.sqrt (qParam m p) = u from rfl,
    show Real.sqrt p + ((m : ℝ) - 1) * Real.sqrt (qParam m p) = s from rfl]
  have hpO : ((-u + acuteOptParam m p * s) / m) ^ 2 = u ^ 2 / ((m : ℝ) - 2) ^ 2 := by
    rw [show (-u + acuteOptParam m p * s) / m = u / ((m : ℝ) - 2) by
      rw [hts]; field_simp [hm0.ne', hm2.ne']; ring, div_pow]
  have hpD : ((((m : ℝ) - 1) * u + acuteOptParam m p * s) / m) ^ 2 =
      ((m : ℝ) - 1) ^ 2 * (u ^ 2 / ((m : ℝ) - 2) ^ 2) := by
    rw [show (((m : ℝ) - 1) * u + acuteOptParam m p * s) / m =
        (((m : ℝ) - 1) / ((m : ℝ) - 2)) * u by
      rw [hts]; field_simp [hm0.ne', hm2.ne']; ring, mul_pow, div_pow]; ring
  set pOff := u ^ 2 / ((m : ℝ) - 2) ^ 2
  rw [hpD, hpO, show (((m : ℝ) - 1) ^ 2 * pOff + ((m : ℝ) - 1) * pOff) / m =
      ((m : ℝ) - 1) * pOff by field_simp [hm0.ne']; ring,
    Real.negMulLog_mul ((m : ℝ) - 1) pOff, Real.negMulLog_mul (((m : ℝ) - 1) ^ 2) pOff,
    show Real.negMulLog (((m : ℝ) - 1) ^ 2) = 2 * ((m : ℝ) - 1) * Real.negMulLog ((m : ℝ) - 1) by
      simp only [Real.negMulLog, Real.log_pow]; push_cast; ring,
    show (m : ℝ) * (pOff * Real.negMulLog ((m : ℝ) - 1) + ((m : ℝ) - 1) * Real.negMulLog pOff) -
        (pOff * (2 * ((m : ℝ) - 1) * Real.negMulLog ((m : ℝ) - 1)) +
          ((m : ℝ) - 1) ^ 2 * Real.negMulLog pOff) -
        ((m : ℝ) - 1) * Real.negMulLog pOff =
      -((m : ℝ) - 2) * pOff * Real.negMulLog ((m : ℝ) - 1) by ring,
    Real.negMulLog, Real.logb]
  dsimp [pOff]; field_simp [hm2.ne', (Real.log_pos one_lt_two).ne']

private lemma sum_pairDiff_symm_eq {m : ℕ} (f : Fin m × Fin m → ℂ)
    (hsymm : ∀ i j, f (i, j) = f (j, i)) (hdiag : ∀ i, f (i, i) = 0) :
    2 * ∑ p : {ij : Fin m × Fin m // ij.1 < ij.2}, f p.1 =
      ∑ i : Fin m, ∑ j : Fin m, f (i, j) := by
  have hsub : (∑ p : {ij : Fin m × Fin m // ij.1 < ij.2}, f p.1) =
      ∑ ij ∈ Finset.univ.filter (fun ij : Fin m × Fin m ↦ ij.1 < ij.2), f ij :=
    Finset.sum_bij (fun p _ ↦ p.1)
      (fun p _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun ij hij ↦ ⟨⟨ij, (Finset.mem_filter.mp hij).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  have hgt : (∑ ij ∈ Finset.univ.filter (fun ij : Fin m × Fin m ↦ ij.2 < ij.1), f ij) =
      ∑ ij ∈ Finset.univ.filter (fun ij : Fin m × Fin m ↦ ij.1 < ij.2), f ij :=
    Finset.sum_bij (fun ij _ ↦ (ij.2, ij.1))
      (fun ij hij ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hij ⊢; exact hij)
      (fun _ _ _ _ h ↦ Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)
      (fun ij hij ↦ ⟨(ij.2, ij.1),
        by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hij ⊢; exact hij, rfl⟩)
      (fun ij _ ↦ hsymm ij.1 ij.2)
  have hpart : (∑ i : Fin m, ∑ j : Fin m, f (i, j)) =
      (∑ ij ∈ Finset.univ.filter (fun ij : Fin m × Fin m ↦ ij.1 < ij.2), f ij) +
        (∑ ij ∈ Finset.univ.filter (fun ij : Fin m × Fin m ↦ ij.2 < ij.1), f ij) := by
    rw [← Fintype.sum_prod_type', Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ⟨i, j⟩ _ ↦ ?_
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h, h.asymm]
    · simp [hdiag]
    · simp [h, h.asymm]
  rw [hsub, hpart, hgt, two_mul]

private lemma card_pairDiff_real (m : ℕ) :
    (Fintype.card {ij : Fin m × Fin m // ij.1 < ij.2} : ℝ) = (m : ℝ) * ((m : ℝ) - 1) / 2 := by
  have hc := congr_arg Complex.re (sum_pairDiff_symm_eq
    (fun ij : Fin m × Fin m ↦ if ij.1 = ij.2 then (0 : ℂ) else 1)
    (fun i j ↦ by simp [eq_comm]) (fun i ↦ by simp))
  have h1 : (∑ p : {ij : Fin m × Fin m // ij.1 < ij.2},
      if p.1.1 = p.1.2 then (0 : ℂ) else 1) =
      (Fintype.card {ij : Fin m × Fin m // ij.1 < ij.2} : ℂ) := by
    have ht : ∀ p : {ij : Fin m × Fin m // ij.1 < ij.2},
        (if p.1.1 = p.1.2 then (0 : ℂ) else 1) = 1 :=
      fun p ↦ ite_eq_right_iff.mpr fun h ↦ absurd h p.2.ne
    simp_rw [ht, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have hL : Complex.re (2 * ∑ p : {ij : Fin m × Fin m // ij.1 < ij.2},
      if p.1.1 = p.1.2 then (0 : ℂ) else 1) =
      2 * (Fintype.card {ij : Fin m × Fin m // ij.1 < ij.2} : ℝ) := by
    rw [h1]; norm_cast
  have hR : Complex.re (∑ i : Fin m, ∑ j : Fin m, if i = j then (0 : ℂ) else 1) =
      (m : ℝ) * ((m : ℝ) - 1) := by
    by_cases hm0 : m = 0
    · subst hm0; simp
    · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
      simp_rw [Complex.re_sum]
      have hi : ∀ i : Fin m, (∑ j : Fin m, Complex.re (if i = j then (0 : ℂ) else 1)) =
          (m : ℝ) - 1 := fun i ↦ by
        have h := sum_single_const_real hm1 i 0 1
          (fun j ↦ Complex.re (if i = j then (0 : ℂ) else 1))
          (by simp) (fun j hj ↦ by simp [hj.symm])
        linarith
      simp_rw [hi, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  rw [hL, hR] at hc; linarith

/-- Matrix sum identity for the pair-difference projectors:
$\sum_{1 \le i < j \le m} \ketbra{ij} = \frac{m}{2}(I - \ketbra{e_0})$ (`main.tex:191-193, 287`). -/
theorem sum_ketBra_pairDiffState {m : ℕ} (hm : 1 ≤ m) :
    ∑ p : {ij : Fin m × Fin m // ij.1 < ij.2}, Matrix.ketBra (pairDiffState m p) =
      ((m : ℝ) / 2) • (1 - Matrix.ketBra (pyramidAxisVec m)) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  ext a b
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply,
    RCLike.real_smul_eq_coe_mul, ketBra_pyramidAxisVec_apply hm, Matrix.ketBra_apply,
    pairDiffState_apply, star_mul, Complex.star_def, Complex.conj_ofReal]
  have hcoeff : (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) =
      (2⁻¹ : ℂ) := by
    rw [← Complex.ofReal_mul, ← sq, inv_pow, Real.sq_sqrt zero_le_two]; push_cast; rfl
  let g : Fin m × Fin m → ℂ := fun ij ↦
    ((if a = ij.1 then (1 : ℂ) else 0) - (if a = ij.2 then 1 else 0)) *
      ((if b = ij.1 then 1 else 0) - (if b = ij.2 then 1 else 0))
  have hrew : ∀ p : {ij : Fin m × Fin m // ij.1 < ij.2},
      (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) * ((if a = p.1.1 then 1 else 0) -
        (if a = p.1.2 then 1 else 0)) *
        ((starRingEnd ℂ) ((if b = p.1.1 then 1 else 0) - (if b = p.1.2 then 1 else 0)) *
          (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ)) =
        (2⁻¹ : ℂ) * g p.1 := fun p ↦ by
    dsimp [g]
    have hs : (starRingEnd ℂ) ((if b = p.1.1 then (1 : ℂ) else 0) -
        (if b = p.1.2 then 1 else 0)) =
        (if b = p.1.1 then 1 else 0) - (if b = p.1.2 then 1 else 0) := by split_ifs <;> simp
    rw [hs]
    linear_combination ((if a = p.1.1 then (1 : ℂ) else 0) - (if a = p.1.2 then 1 else 0)) *
      ((if b = p.1.1 then 1 else 0) - (if b = p.1.2 then 1 else 0)) * hcoeff
  rw [Finset.sum_congr rfl fun p _ ↦ hrew p, ← Finset.mul_sum]
  have hdouble := sum_pairDiff_symm_eq g (fun i j ↦ by dsimp [g]; ring) (fun i ↦ by dsimp [g]; ring)
  have hfull : (∑ i : Fin m, ∑ j : Fin m, g (i, j)) =
      2 * (m : ℂ) * (if a = b then 1 else 0) - 2 := by
    have hsplit : ∀ i j : Fin m, g (i, j) =
        (if a = i then (1 : ℂ) else 0) * (if b = i then 1 else 0) -
          (if a = i then 1 else 0) * (if b = j then 1 else 0) -
          (if a = j then 1 else 0) * (if b = i then 1 else 0) +
          (if a = j then 1 else 0) * (if b = j then 1 else 0) := fun i j ↦ by dsimp [g]; ring
    have hdelta : ∀ i : Fin m, (if a = i then (1 : ℂ) else 0) * (if b = i then 1 else 0) =
        if i = a then (if a = b then 1 else 0) else 0 := fun i ↦ by
      by_cases hia : a = i
      · subst hia; simp [eq_comm]
      · simp [hia, Ne.symm hia]
    have ht1 : (∑ i : Fin m, ∑ _ : Fin m,
        (if a = i then (1 : ℂ) else 0) * (if b = i then 1 else 0)) =
        (m : ℂ) * (if a = b then 1 else 0) := by
      simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← Finset.mul_sum, hdelta,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have ht2 : (∑ i : Fin m, ∑ j : Fin m,
        (if a = i then (1 : ℂ) else 0) * (if b = j then 1 else 0)) = 1 := by
      simp only [← Finset.mul_sum, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, mul_one]
    have ht3 : (∑ i : Fin m, ∑ j : Fin m,
        (if a = j then (1 : ℂ) else 0) * (if b = i then 1 else 0)) = 1 := by
      simp only [← Finset.sum_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, one_mul]
    have ht4 : (∑ _ : Fin m, ∑ j : Fin m,
        (if a = j then (1 : ℂ) else 0) * (if b = j then 1 else 0)) =
        (m : ℂ) * (if a = b then 1 else 0) := by
      simp only [hdelta, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_const,
        Finset.card_fin, nsmul_eq_mul]
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib, ht1, ht2, ht3, ht4]; ring
  rw [hfull] at hdouble
  have hm_ne : (m : ℂ) ≠ 0 := by exact_mod_cast hm0.ne'
  have hsum_g : (∑ p : {ij : Fin m × Fin m // ij.1 < ij.2}, g p.1) =
      (m : ℂ) * (if a = b then 1 else 0) - 1 := by linear_combination (2 : ℂ)⁻¹ * hdouble
  rw [hsum_g]; push_cast; field_simp [hm_ne]

/-- `obtusePOVM m t` is a valid POVM for all $m \ge 2$ and $t \ge 1$ (`main.tex:189-193`). -/
theorem isPOVM_obtusePOVM {m : ℕ} (hm : 2 ≤ m) {t : ℝ} (ht : 1 ≤ t) :
    Matrix.IsFinitePOVM (obtusePOVM m t) := by
  have hm1 : 1 ≤ m := by omega
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  have ht2_ge : 1 ≤ t ^ 2 := by nlinarith
  have hcoef1 : 0 ≤ (t ^ 2)⁻¹ := by positivity
  have hcoef2 : 0 ≤ (2 / (m : ℝ)) * (1 - (t ^ 2)⁻¹) :=
    mul_nonneg (by positivity) (sub_nonneg.2 (inv_le_one_of_one_le₀ ht2_ge))
  refine Matrix.isFinitePOVM_iff.mpr ⟨fun o ↦ ?_, ?_⟩
  · rcases o with k | p
    · rw [obtusePOVM_inl]; exact (Matrix.posSemidef_ketBra _).smul hcoef1
    · rw [obtusePOVM_inr]; exact (Matrix.posSemidef_ketBra _).smul hcoef2
  · rw [Fintype.sum_sum_type]
    simp only [obtusePOVM_inl, obtusePOVM_inr, ← Finset.smul_sum]
    rw [sum_ketBra_acutePOVMVec_some hm1 t, sum_ketBra_pairDiffState hm1, smul_add, smul_smul,
      smul_smul, smul_sub]
    have ht_ne : t ≠ 0 := by linarith
    have hc1 : (t ^ 2)⁻¹ * (t ^ 2 - 1) = 1 - (t ^ 2)⁻¹ := by field_simp [ht_ne]
    have hc2 : (2 / (m : ℝ)) * (1 - (t ^ 2)⁻¹) * ((m : ℝ) / 2) = 1 - (t ^ 2)⁻¹ := by
      field_simp [hm0.ne']
    rw [hc1, hc2]
    calc
      (t ^ 2)⁻¹ • (1 : Matrix (Fin m) (Fin m) ℂ) +
          (1 - (t ^ 2)⁻¹) • Matrix.ketBra (pyramidAxisVec m) +
          ((1 - (t ^ 2)⁻¹) • 1 - (1 - (t ^ 2)⁻¹) • Matrix.ketBra (pyramidAxisVec m)) =
          ((t ^ 2)⁻¹ + (1 - (t ^ 2)⁻¹)) • (1 : Matrix (Fin m) (Fin m) ℂ) +
            ((1 - (t ^ 2)⁻¹) - (1 - (t ^ 2)⁻¹)) • Matrix.ketBra (pyramidAxisVec m) := by module
      _ = 1 := by simp

private lemma pairDiff_bornProb_apply {m : ℕ} (a b c : ℝ) (j : Fin m)
    (p : {ij : Fin m × Fin m // ij.1 < ij.2}) :
    Matrix.bornProb (pyramidEnsemble m a b j) (c • Matrix.ketBra (pairDiffState m p)) =
      if j = p.1.1 ∨ j = p.1.2 then c * (a - b) ^ 2 / 2 else 0 := by
  have hin : ⟪pyramidStateAB m a b j, pairDiffState m p⟫_ℂ =
      (((if j = p.1.1 then (a - b) / Real.sqrt 2
        else if j = p.1.2 then -(a - b) / Real.sqrt 2 else 0 : ℝ) : ℂ)) := by
    rw [pairDiffState_def, inner_smul_right, inner_sub_right,
      inner_pyramidStateAB_stdBasisVec, inner_pyramidStateAB_stdBasisVec]
    have hne : p.1.1 ≠ p.1.2 := p.2.ne
    by_cases hj1 : j = p.1.1
    · subst hj1; simp only [↓reduceIte, hne.symm, inv_eq_one_div]; push_cast; ring
    · by_cases hj2 : j = p.1.2
      · subst hj2; simp only [↓reduceIte, hne, hne.symm, inv_eq_one_div]; push_cast; ring
      · simp [hj1, hj2, Ne.symm hj1, Ne.symm hj2]
  rw [pyramidEnsemble_apply, bornProb_ketBra_smul_ketBra, hin, Complex.norm_real, Real.norm_eq_abs,
    sq_abs]
  by_cases hj1 : j = p.1.1
  · simp [hj1, div_pow, Real.sq_sqrt zero_le_two]; ring
  · by_cases hj2 : j = p.1.2
    · simp [hj2, p.2.ne.symm, div_pow, Real.sq_sqrt zero_le_two]; ring
    · simp [hj1, hj2]

private lemma pairDiff_block_mutualInfo {m : ℕ} (hm : 1 ≤ m) (v : ℝ)
    (bp : Fin m → {ij : Fin m × Fin m // ij.1 < ij.2} → ℝ)
    (hbp : ∀ j p, bp j p = if j = p.1.1 ∨ j = p.1.2 then v else 0) :
    (∑ p : {ij : Fin m × Fin m // ij.1 < ij.2},
        Real.negMulLog (∑ j : Fin m, (m : ℝ)⁻¹ * bp j p)) -
      ∑ j : Fin m, ∑ p : {ij : Fin m × Fin m // ij.1 < ij.2},
        Real.negMulLog ((m : ℝ)⁻¹ * bp j p) =
      -((m : ℝ) - 1) * v * Real.log 2 := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hsum_two : ∀ p : {ij : Fin m × Fin m // ij.1 < ij.2}, ∀ (f : ℝ → ℝ), f 0 = 0 → ∀ x : ℝ,
      (∑ j : Fin m, f (if j = p.1.1 ∨ j = p.1.2 then x else 0)) = 2 * f x := fun p f hf0 x ↦ by
    have hne : p.1.1 ≠ p.1.2 := p.2.ne
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p.1.1),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hne.symm, Finset.mem_univ p.1.2⟩)]
    have hrest : ∑ j ∈ (Finset.univ.erase p.1.1).erase p.1.2,
        f (if j = p.1.1 ∨ j = p.1.2 then x else 0) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        have hj2 : j ≠ p.1.2 := (Finset.mem_erase.1 hj).1
        have hj1 : j ≠ p.1.1 := (Finset.mem_erase.1 (Finset.mem_erase.1 hj).2).1
        simp [hj1, hj2, hf0]
    rw [hrest, add_zero]; simp [two_mul]
  have hmarg : ∀ p : {ij : Fin m × Fin m // ij.1 < ij.2},
      (∑ j : Fin m, (m : ℝ)⁻¹ * bp j p) = 2 * (v / m) := fun p ↦ by
    simp_rw [hbp, ← Finset.mul_sum]
    rw [hsum_two p (fun x ↦ x) rfl v]; ring
  have hjoint : ∀ p : {ij : Fin m × Fin m // ij.1 < ij.2},
      (∑ j : Fin m, Real.negMulLog ((m : ℝ)⁻¹ * bp j p)) = 2 * Real.negMulLog (v / m) := fun p ↦ by
    have hite : ∀ j : Fin m, (m : ℝ)⁻¹ * bp j p =
        if j = p.1.1 ∨ j = p.1.2 then v / m else 0 := fun j ↦ by
      rw [hbp]; split_ifs <;> simp [div_eq_mul_inv, mul_comm]
    simp_rw [hite]
    exact hsum_two p Real.negMulLog Real.negMulLog_zero (v / m)
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  simp_rw [hmarg, hjoint, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_pairDiff_real m]
  have hpt : Real.negMulLog (2 * (v / m)) - 2 * Real.negMulLog (v / m) =
      -(2 * (v / m) * Real.log 2) := by
    rw [Real.negMulLog_mul 2 (v / m), Real.negMulLog]; ring
  rw [show (m : ℝ) * ((m : ℝ) - 1) / 2 * Real.negMulLog (2 * (v / m)) -
      (m : ℝ) * ((m : ℝ) - 1) / 2 * (2 * Real.negMulLog (v / m)) =
      ((m : ℝ) * ((m : ℝ) - 1) / 2) * (Real.negMulLog (2 * (v / m)) -
        2 * Real.negMulLog (v / m)) by ring, hpt]
  field_simp [hm0.ne']

/-- Explicit base-2 mutual information of `obtusePOVM m t` on a pyramid ensemble
(`main.tex:189-206`). -/
theorem ensembleMutualInfoLog2_obtusePOVM {m : ℕ} (hm : 2 ≤ m) (a b t : ℝ) :
    let pDiag := (t ^ 2)⁻¹ *
      ((((m : ℝ) - 1) * (a - b) + t * (a + ((m : ℝ) - 1) * b)) / m) ^ 2;
    let pOff := (t ^ 2)⁻¹ * ((-(a - b) + t * (a + ((m : ℝ) - 1) * b)) / m) ^ 2;
    Matrix.ensembleMutualInfoLog2 (pyramidPrior m) (pyramidEnsemble m a b) (obtusePOVM m t) =
      Real.logb 2 m +
        (Real.negMulLog (pDiag + ((m : ℝ) - 1) * pOff) - Real.negMulLog pDiag -
          ((m : ℝ) - 1) * Real.negMulLog pOff) / Real.log 2 -
        ((m : ℝ) - 1) * (1 - (t ^ 2)⁻¹) * ((a - b) ^ 2 / m) := by
  have hm1 : 1 ≤ m := by omega
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  set s := a + ((m : ℝ) - 1) * b
  set pDiag := (t ^ 2)⁻¹ * ((((m : ℝ) - 1) * (a - b) + t * s) / m) ^ 2
  set pOff := (t ^ 2)⁻¹ * ((-(a - b) + t * s) / m) ^ 2
  set cPair := (1 - (t ^ 2)⁻¹) * (a - b) ^ 2 / m
  have hbp_inl : ∀ j k : Fin m,
      Matrix.bornProb (pyramidEnsemble m a b j) (obtusePOVM m t (Sum.inl k)) =
        if k = j then pDiag else pOff := fun j k ↦ by
    rw [pyramidEnsemble_apply, obtusePOVM_inl, bornProb_ketBra_smul_ketBra,
      inner_pyramidStateAB_acutePOVMVec_some hm1 a b t j k, Complex.norm_real, Real.norm_eq_abs,
      sq_abs]
    split_ifs <;> rfl
  have hbp_inr : ∀ j : Fin m, ∀ p : {ij : Fin m × Fin m // ij.1 < ij.2},
      Matrix.bornProb (pyramidEnsemble m a b j) (obtusePOVM m t (Sum.inr p)) =
        if j = p.1.1 ∨ j = p.1.2 then cPair else 0 := fun j p ↦ by
    rw [obtusePOVM_inr, pairDiff_bornProb_apply]
    split_ifs <;> [dsimp [cPair]; rfl]; ring
  have h1 := acuteSome_block_mutualInfo hm1 pDiag pOff
    (fun j k ↦ Matrix.bornProb (pyramidEnsemble m a b j) (obtusePOVM m t (Sum.inl k))) hbp_inl
  have h2 := pairDiff_block_mutualInfo hm1 cPair
    (fun j p ↦ Matrix.bornProb (pyramidEnsemble m a b j) (obtusePOVM m t (Sum.inr p))) hbp_inr
  rw [Matrix.ensembleMutualInfoLog2_def, Matrix.ensembleMutualInfo_def]
  simp_rw [Fintype.sum_sum_type, pyramidPrior_apply, sum_negMulLog_inv_card m hm1,
    Finset.sum_add_distrib]
  rw [add_sub_assoc (Real.log m), add_sub_add_comm, ← add_assoc, h1, h2, Real.logb]
  dsimp [cPair]; field_simp [hlog2_pos.ne']; ring

/-- At $t = 1$, `obtusePOVM m 1` reduces to the SRM and achieves `srmInfo m p`
(`main.tex:198, 204`). -/
theorem ensembleMutualInfoLog2_obtusePOVM_one {m : ℕ} (hm : 2 ≤ m) {a b p : ℝ}
    (hab : a ^ 2 + ((m : ℝ) - 1) * b ^ 2 = 1) (hap : a ^ 2 = p) :
    Matrix.ensembleMutualInfoLog2 (pyramidPrior m) (pyramidEnsemble m a b) (obtusePOVM m 1) =
      srmInfo m p := by
  have hinl : ∀ k : Fin m, obtusePOVM m 1 (Sum.inl k) = Matrix.ketBra (stdBasisVec m k) :=
    fun k ↦ by rw [obtusePOVM_inl, acutePOVMVec_some]; simp
  have hinr : ∀ q : {ij : Fin m × Fin m // ij.1 < ij.2}, obtusePOVM m 1 (Sum.inr q) = 0 :=
    fun q ↦ by rw [obtusePOVM_inr]; simp
  have hbp0 : ∀ j : Fin m, (pyramidEnsemble m a b j).bornProb 0 = 0 := fun j ↦ by
    rw [Matrix.bornProb_def]; simp
  rw [Matrix.ensembleMutualInfoLog2_def, Matrix.ensembleMutualInfo_def]
  simp only [Fintype.sum_sum_type, hinl, hinr, hbp0, mul_zero,
    Finset.sum_const_zero, Real.negMulLog_zero, add_zero]
  rw [← Matrix.ensembleMutualInfo_def, ← Matrix.ensembleMutualInfoLog2_def]
  exact srm_mutualInfoLog2 hm hab hap

/-- `flatPairDiffPOVM m` is a valid POVM for all $m \ge 2$ (`main.tex:287`). -/
theorem isPOVM_flatPairDiffPOVM {m : ℕ} (hm : 2 ≤ m) :
    Matrix.IsFinitePOVM (flatPairDiffPOVM m) := by
  have hm1 : 1 ≤ m := by omega
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  refine Matrix.isFinitePOVM_iff.mpr ⟨fun o ↦ ?_, ?_⟩
  · rcases o with ⟨⟩ | p
    · rw [flatPairDiffPOVM_inl]; exact Matrix.posSemidef_ketBra _
    · rw [flatPairDiffPOVM_inr]; exact (Matrix.posSemidef_ketBra _).smul (by positivity)
  · rw [Fintype.sum_sum_type]
    simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton,
      flatPairDiffPOVM_inl, flatPairDiffPOVM_inr, ← Finset.smul_sum, sum_ketBra_pairDiffState hm1,
      smul_smul]
    rw [show (2 / (m : ℝ)) * ((m : ℝ) / 2) = 1 by field_simp [hm0.ne'], one_smul, add_sub_cancel]

/-- On a flat pyramid, `flatPairDiffPOVM m` attains $\log_2(m / 2)$ bits (`main.tex:281, 287`). -/
theorem ensembleMutualInfoLog2_flatPairDiffPOVM {m : ℕ} {a b : ℝ}
    (hflat : IsFlatPyramid m a b) :
    Matrix.ensembleMutualInfoLog2 (pyramidPrior m) (pyramidEnsemble m a b)
      (flatPairDiffPOVM m) = Real.logb 2 ((m : ℝ) / 2) := by
  have hab := hflat.norm_sq_eq_one
  have hflat_cos := hflat.edgeCosine_eq
  rw [isFlatPyramid_iff] at hflat
  have hm2 : 2 ≤ m := hflat.1
  have hm1 : 1 ≤ m := by omega
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  have hm_sub : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm2
    linarith
  have hsum_zero : a + ((m : ℝ) - 1) * b = 0 := by
    have hid : 1 + ((m : ℝ) - 1) * pyramidEdgeCosine m a b = (a + ((m : ℝ) - 1) * b) ^ 2 := by
      rw [pyramidEdgeCosine_eq]; linear_combination -hab
    rw [hflat_cos, mul_neg, mul_inv_cancel₀ hm_sub.ne', add_neg_cancel] at hid
    exact sq_eq_zero_iff.mp hid.symm
  have hdiff_sq : (a - b) ^ 2 / m = ((m : ℝ) - 1)⁻¹ := by
    have hid := pyramid_r01_sum_eq hm1 a b
    rw [hab, hsum_zero, zero_pow two_ne_zero, zero_div, zero_add] at hid
    exact eq_inv_of_mul_eq_one_right (by linarith)
  have hbp_inl : ∀ j : Fin m, ∀ u : Unit,
      Matrix.bornProb (pyramidEnsemble m a b j) (flatPairDiffPOVM m (Sum.inl u)) = 0 :=
    fun j u ↦ by
      rw [pyramidEnsemble_apply, flatPairDiffPOVM_inl, Matrix.bornProb_ketBra_ketBra,
        inner_pyramidStateAB_pyramidAxisVec hm1, hsum_zero, zero_div, Complex.ofReal_zero,
        norm_zero, zero_pow two_ne_zero]
  have hbp_inr : ∀ j : Fin m, ∀ p : {ij : Fin m × Fin m // ij.1 < ij.2},
      Matrix.bornProb (pyramidEnsemble m a b j) (flatPairDiffPOVM m (Sum.inr p)) =
        if j = p.1.1 ∨ j = p.1.2 then ((m : ℝ) - 1)⁻¹ else 0 := fun j p ↦ by
    rw [flatPairDiffPOVM_inr, pairDiff_bornProb_apply]
    split_ifs <;> [skip; rfl]
    rw [show (2 / (m : ℝ)) * (a - b) ^ 2 / 2 = (a - b) ^ 2 / m by ring, hdiff_sq]
  have h2 := pairDiff_block_mutualInfo hm1 ((m : ℝ) - 1)⁻¹
    (fun j p ↦ Matrix.bornProb (pyramidEnsemble m a b j) (flatPairDiffPOVM m (Sum.inr p))) hbp_inr
  rw [Matrix.ensembleMutualInfoLog2_def, Matrix.ensembleMutualInfo_def]
  simp_rw [Fintype.sum_sum_type, Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton,
    hbp_inl, mul_zero, Finset.sum_const_zero, Real.negMulLog_zero, zero_add,
    pyramidPrior_apply, sum_negMulLog_inv_card m hm1]
  rw [add_sub_assoc, h2, neg_mul, mul_inv_cancel₀ hm_sub.ne', neg_one_mul, ← sub_eq_add_neg,
    ← Real.log_div hm0.ne' two_ne_zero, Real.logb]

/-! ### Part 5: Corollary 2 — Acute Pyramid Optimal Measurement & Accessible Information -/

/-- Exact accessible information (in bits) of an acute quantum pyramid (`main.tex:141-145`). -/
def acuteAccessibleInfo (m : ℕ) (p : ℝ) : ℝ :=
  if ((m : ℝ) - 1) / m ≤ p then srmInfo m p
  else ((m : ℝ) - 1) / ((m : ℝ) - 2) * Real.logb 2 ((m : ℝ) - 1) *
    (Real.sqrt p - Real.sqrt (qParam m p)) ^ 2

theorem acuteAccessibleInfo_def : acuteAccessibleInfo = fun (m : ℕ) (p : ℝ) ↦
    if ((m : ℝ) - 1) / m ≤ p then srmInfo m p
    else ((m : ℝ) - 1) / ((m : ℝ) - 2) * Real.logb 2 ((m : ℝ) - 1) *
      (Real.sqrt p - Real.sqrt (qParam m p)) ^ 2 := by rfl

theorem acuteAccessibleInfo_eq (m : ℕ) (p : ℝ) : acuteAccessibleInfo m p =
    if ((m : ℝ) - 1) / m ≤ p then srmInfo m p
    else ((m : ℝ) - 1) / ((m : ℝ) - 2) * Real.logb 2 ((m : ℝ) - 1) *
      (Real.sqrt p - Real.sqrt (qParam m p)) ^ 2 := by rfl

private lemma duality_srm_simplify {m : ℕ} (hm : 3 ≤ m) {p : ℝ}
    (hpm : ((m : ℝ) - 1) / m ≤ p) (hp1 : p < 1) :
    Real.logb 2 m -
      acuteMu0 m p * (Real.sqrt p + ((m : ℝ) - 1) * Real.sqrt (qParam m p)) ^ 2 +
      acuteMu1 m p = srmInfo m p := by
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  have hp0 : 0 < p := lt_of_lt_of_le (div_pos hm1 hm0) hpm
  have hq0 : 0 < qParam m p := by rw [qParam_eq]; exact div_pos (sub_pos.2 hp1) hm1
  have hqp : qParam m p < p := by
    rw [qParam_eq, div_lt_iff₀ hm1]
    have : 1 < p * (m : ℝ) := by
      have := mul_le_mul_of_nonneg_left hpm hm0.le
      rw [mul_div_cancel₀ _ hm0.ne'] at this; linarith
    linarith
  have hspq_ne : Real.sqrt p - Real.sqrt (qParam m p) ≠ 0 :=
    (sub_pos.2 (Real.sqrt_lt_sqrt hq0.le hqp)).ne'
  have hs_ne : Real.sqrt p + ((m : ℝ) - 1) * Real.sqrt (qParam m p) ≠ 0 :=
    (add_pos (Real.sqrt_pos.2 hp0) (mul_pos hm1 (Real.sqrt_pos.2 hq0))).ne'
  have hzero : 1 - p - ((m : ℝ) - 1) * qParam m p = 0 := by
    rw [qParam_eq, mul_div_cancel₀ _ hm1.ne']; ring
  have hsqp : Real.sqrt p ^ 2 = p := Real.sq_sqrt hp0.le
  have hsqq : Real.sqrt (qParam m p) ^ 2 = qParam m p := Real.sq_sqrt hq0.le
  have hcp : -Real.sqrt p * Real.sqrt (qParam m p) *
      (Real.sqrt p + ((m : ℝ) - 1) * Real.sqrt (qParam m p)) + Real.sqrt p =
      p * (Real.sqrt p - Real.sqrt (qParam m p)) := by
    linear_combination Real.sqrt p * hzero - ((m : ℝ) - 1) * Real.sqrt p * hsqq -
      Real.sqrt (qParam m p) * hsqp
  have hcq : Real.sqrt p * Real.sqrt (qParam m p) *
      (Real.sqrt p + ((m : ℝ) - 1) * Real.sqrt (qParam m p)) - Real.sqrt (qParam m p) =
      ((m : ℝ) - 1) * qParam m p * (Real.sqrt p - Real.sqrt (qParam m p)) := by
    linear_combination Real.sqrt (qParam m p) * hsqp +
      ((m : ℝ) - 1) * Real.sqrt p * hsqq - Real.sqrt (qParam m p) * hzero
  rw [acuteMu0_eq, acuteMu1_eq, srmInfo_eq, Real.sqrt_mul hp0.le]
  have hmain : -((Real.sqrt p * Real.sqrt (qParam m p) *
      (Real.logb 2 p - Real.logb 2 (qParam m p)) /
      ((Real.sqrt p + ((m : ℝ) - 1) * Real.sqrt (qParam m p)) *
        (Real.sqrt p - Real.sqrt (qParam m p)))) *
      (Real.sqrt p + ((m : ℝ) - 1) * Real.sqrt (qParam m p)) ^ 2) +
      (Real.sqrt p * Real.logb 2 p - Real.sqrt (qParam m p) * Real.logb 2 (qParam m p)) /
        (Real.sqrt p - Real.sqrt (qParam m p)) =
      p * Real.logb 2 p + ((m : ℝ) - 1) * qParam m p * Real.logb 2 (qParam m p) := by
    field_simp [hspq_ne, hs_ne]
    linear_combination (Real.logb 2 p) * hcp + (Real.logb 2 (qParam m p)) * hcq
  linarith

private lemma acuteMu0_boundary {m : ℕ} (hm : 3 ≤ m) :
    acuteMu0 m (((m : ℝ) - 1) / m) = Real.logb 2 ((m : ℝ) - 1) / ((m : ℝ) - 2) := by
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  have hm2 : (0 : ℝ) < (m : ℝ) - 2 := by linarith
  set p := ((m : ℝ) - 1) / m
  have hp0 : 0 < p := div_pos hm1 hm0
  have hq_val : qParam m p = ((m : ℝ) * ((m : ℝ) - 1))⁻¹ := by
    rw [qParam_eq]; dsimp [p]; field_simp [hm0.ne', hm1.ne']; ring
  have hq0 : 0 < qParam m p := by rw [hq_val]; positivity
  have hsp : Real.sqrt p = ((m : ℝ) - 1) * Real.sqrt (qParam m p) := by
    have hsq : Real.sqrt p ^ 2 = (((m : ℝ) - 1) * Real.sqrt (qParam m p)) ^ 2 := by
      rw [Real.sq_sqrt hp0.le, mul_pow, Real.sq_sqrt hq0.le, hq_val]
      dsimp [p]; field_simp [hm0.ne', hm1.ne']
    exact (sq_eq_sq₀ (Real.sqrt_nonneg _) (mul_nonneg hm1.le (Real.sqrt_nonneg _))).1 hsq
  have hpq_div : p / qParam m p = ((m : ℝ) - 1) ^ 2 := by
    rw [hq_val]; dsimp [p]; field_simp [hm0.ne', hm1.ne']
  have hlog_diff : Real.logb 2 p - Real.logb 2 (qParam m p) =
      2 * Real.logb 2 ((m : ℝ) - 1) := by
    rw [Real.logb, Real.logb, ← sub_div, ← Real.log_div hp0.ne' hq0.ne', hpq_div, Real.log_pow]
    push_cast; rw [Real.logb]; ring
  have hsqq : Real.sqrt (qParam m p) ^ 2 = qParam m p := Real.sq_sqrt hq0.le
  rw [acuteMu0_eq, Real.sqrt_mul hp0.le, hsp, hlog_diff]
  have hnum : ((m : ℝ) - 1) * Real.sqrt (qParam m p) * Real.sqrt (qParam m p) *
      (2 * Real.logb 2 ((m : ℝ) - 1)) =
      2 * ((m : ℝ) - 1) * qParam m p * Real.logb 2 ((m : ℝ) - 1) := by
    rw [mul_assoc (((m : ℝ) - 1)) (Real.sqrt (qParam m p)), ← sq, hsqq]; ring
  have hden : (((m : ℝ) - 1) * Real.sqrt (qParam m p) +
        ((m : ℝ) - 1) * Real.sqrt (qParam m p)) *
      (((m : ℝ) - 1) * Real.sqrt (qParam m p) - Real.sqrt (qParam m p)) =
      2 * ((m : ℝ) - 1) * ((m : ℝ) - 2) * qParam m p := by
    linear_combination 2 * ((m : ℝ) - 1) * ((m : ℝ) - 2) * hsqq
  rw [hnum, hden]; field_simp [hm1.ne', hm2.ne', hq0.ne']

private lemma duality_strong_acute_simplify {m : ℕ} (hm : 3 ≤ m) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) :
    Real.logb 2 m -
      acuteMu0 m (((m : ℝ) - 1) / m) *
        (Real.sqrt p + ((m : ℝ) - 1) * Real.sqrt (qParam m p)) ^ 2 +
      acuteMu1 m (((m : ℝ) - 1) / m) =
      ((m : ℝ) - 1) / ((m : ℝ) - 2) * Real.logb 2 ((m : ℝ) - 1) *
        (Real.sqrt p - Real.sqrt (qParam m p)) ^ 2 := by
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  have hmu0 : acuteMu0 m (((m : ℝ) - 1) / m) = Real.logb 2 ((m : ℝ) - 1) / ((m : ℝ) - 2) :=
    acuteMu0_boundary hm
  have hbd := pyramidAxisVec_attains_acute_entropy_boundary hm
  have hent_axis : complexCoordEntropyLog2 (pyramidAxisVec m) = Real.logb 2 m := by
    rw [complexCoordEntropyLog2_eq]
    have hterm : ∀ j : Fin m,
        ‖(pyramidAxisVec m).ofLp j‖ ^ 2 * Real.logb 2 (‖(pyramidAxisVec m).ofLp j‖ ^ 2) =
          -((m : ℝ)⁻¹ * Real.logb 2 m) := fun j ↦ by
      rw [pyramidAxisVec_apply, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)), inv_pow, Real.sq_sqrt hm0.le,
        Real.logb, Real.log_inv, Real.logb]; ring
    simp_rw [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; field_simp [hm0.ne']
  have hsum_axis : ‖complexCoordSum (pyramidAxisVec m)‖ ^ 2 = (m : ℝ) := by
    rw [complexCoordSum_eq]
    simp_rw [pyramidAxisVec_apply, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    rw [show (m : ℂ) * (((Real.sqrt m : ℝ)⁻¹ : ℝ) : ℂ) =
        (((m : ℝ) * (Real.sqrt m)⁻¹ : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg hm0.le (inv_nonneg.2 (Real.sqrt_nonneg _))),
      mul_pow, inv_pow, Real.sq_sqrt hm0.le]
    field_simp [hm0.ne']
  rw [hent_axis, hsum_axis] at hbd
  have hmu1 : acuteMu1 m (((m : ℝ) - 1) / m) =
      acuteMu0 m (((m : ℝ) - 1) / m) * (m : ℝ) - Real.logb 2 m := by linarith
  have hq0 : 0 < qParam m p := by rw [qParam_eq]; exact div_pos (sub_pos.2 hp1) hm1
  have hzero : 1 - p - ((m : ℝ) - 1) * qParam m p = 0 := by
    rw [qParam_eq, mul_div_cancel₀ _ hm1.ne']; ring
  have hsqp : Real.sqrt p ^ 2 = p := Real.sq_sqrt hp0.le
  have hsqq : Real.sqrt (qParam m p) ^ 2 = qParam m p := Real.sq_sqrt hq0.le
  have hdiff_id : (m : ℝ) - (Real.sqrt p + ((m : ℝ) - 1) * Real.sqrt (qParam m p)) ^ 2 =
      ((m : ℝ) - 1) * (Real.sqrt p - Real.sqrt (qParam m p)) ^ 2 := by
    linear_combination (m : ℝ) * hzero - (m : ℝ) * hsqp - (m : ℝ) * ((m : ℝ) - 1) * hsqq
  rw [hmu1, hmu0]
  linear_combination (Real.logb 2 ((m : ℝ) - 1) / ((m : ℝ) - 2)) * hdiff_id

/-- Corollary 2 (`\label{eq:acute-M}`, `main.tex:126-150`): for every acute pyramid with
$m \ge 3$ and $p \in (1/m, 1)$, `acutePOVM m (acuteOptParam m p)` is a valid POVM attaining the
accessible information `acuteAccessibleInfo m p`. -/
theorem acute_pyramid_accessibleInfoLog2 {m : ℕ} (hm : 3 ≤ m) {p : ℝ}
    (hp_lo : 1 / (m : ℝ) < p) (hp_hi : p < 1) :
    let a := Real.sqrt p;
    let b := Real.sqrt (qParam m p);
    IsAcutePyramid m a b ∧
      Matrix.IsFinitePOVM (acutePOVM m (acuteOptParam m p)) ∧
      Matrix.ensembleMutualInfoLog2 (pyramidPrior m) (pyramidEnsemble m a b)
        (acutePOVM m (acuteOptParam m p)) = acuteAccessibleInfo m p ∧
      Matrix.accessibleInfoLog2 (pyramidPrior m) (pyramidEnsemble m a b) =
        acuteAccessibleInfo m p := by
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hm2 : 2 ≤ m := by omega
  have hm1_nat : 1 ≤ m := by omega
  have hm0 : (0 : ℝ) < m := by linarith
  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  have hp0 : 0 < p := (div_pos one_pos hm0).trans hp_lo
  have hq0 : 0 < qParam m p := by rw [qParam_eq]; exact div_pos (sub_pos.2 hp_hi) hm1
  set a := Real.sqrt p
  set b := Real.sqrt (qParam m p)
  have hab : a ^ 2 + ((m : ℝ) - 1) * b ^ 2 = 1 := by
    rw [sq, Real.mul_self_sqrt hp0.le, sq, Real.mul_self_sqrt hq0.le, qParam_eq,
      mul_div_cancel₀ _ hm1.ne', add_sub_cancel]
  have ha_gt : (Real.sqrt m)⁻¹ < a := by
    rw [← Real.sqrt_inv]; exact Real.sqrt_lt_sqrt (inv_nonneg.2 hm0.le) (by simpa using hp_lo)
  have ha_lt : a < 1 := by simpa using Real.sqrt_lt_sqrt hp0.le hp_hi
  have hb_pos : 0 < b := Real.sqrt_pos.2 hq0
  have hq_lt : qParam m p < 1 / (m : ℝ) := by
    rw [qParam_eq, div_lt_div_iff₀ hm1 hm0]; nlinarith [(div_lt_iff₀ hm0).1 hp_lo]
  have hb_lt : b < (Real.sqrt m)⁻¹ := by
    rw [← Real.sqrt_inv]; exact Real.sqrt_lt_sqrt hq0.le (by simpa only [one_div] using hq_lt)
  have hacute : IsAcutePyramid m a b :=
    isAcutePyramid_iff.mpr ⟨hm2, hab, ha_gt, ha_lt, hb_pos, hb_lt⟩
  have hpovm : Matrix.IsFinitePOVM (acutePOVM m (acuteOptParam m p)) :=
    isPOVM_acutePOVM hm1_nat (acuteOptParam_mem_Icc hm hp_lo hp_hi)
  have hatt : Matrix.ensembleMutualInfoLog2 (pyramidPrior m) (pyramidEnsemble m a b)
      (acutePOVM m (acuteOptParam m p)) = acuteAccessibleInfo m p := by
    rw [acuteAccessibleInfo_eq]
    split_ifs with hge
    · rw [acuteOptParam_eq, ite_eq_left_iff.mpr (fun h ↦ absurd hge h)]
      exact ensembleMutualInfoLog2_acutePOVM_one hm2 hab (Real.sq_sqrt hp0.le)
    · exact ensembleMutualInfoLog2_acutePOVM_opt_of_le hm hp_lo (le_of_not_ge hge)
  have hne : a ≠ b := (hb_lt.trans ha_gt).ne'
  have hsum_ne : a + ((m : ℝ) - 1) * b ≠ 0 := by nlinarith
  have hupper : Matrix.accessibleInfoLog2 (pyramidPrior m) (pyramidEnsemble m a b) ≤
      acuteAccessibleInfo m p := by
    rw [acuteAccessibleInfo_eq]
    split_ifs with hge
    · have hbd := pyramid_accessibleInfoLog2_le_of_entropy_ineq hm1_nat hab hne hsum_ne
        (acuteMu0 m p) (acuteMu1 m p) (acute_entropy_ineq_of_le hm hge hp_hi)
      rwa [duality_srm_simplify hm hge hp_hi] at hbd
    · have hpstar_lt : ((m : ℝ) - 1) / m < 1 := by rw [div_lt_one hm0]; linarith
      have hbd := pyramid_accessibleInfoLog2_le_of_entropy_ineq hm1_nat hab hne hsum_ne
        (acuteMu0 m (((m : ℝ) - 1) / m)) (acuteMu1 m (((m : ℝ) - 1) / m))
        (acute_entropy_ineq_of_le hm le_rfl hpstar_lt)
      rwa [duality_strong_acute_simplify hm hp0 hp_hi] at hbd
  have hacc : Matrix.accessibleInfoLog2 (pyramidPrior m) (pyramidEnsemble m a b) =
      acuteAccessibleInfo m p :=
    le_antisymm hupper
      (hatt ▸ Matrix.ensembleMutualInfoLog2_le_accessibleInfoLog2
        (isQuantumEnsemble_pyramidEnsemble hm1_nat hab) hpovm)
  exact ⟨hacute, hpovm, hatt, hacc⟩

end Papers.arxiv_2606_14698

end
end
