module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chaithanya Rayudu, Jun Takahashi, "Spectral
   gap of Lee-Yang Hamiltonians", arXiv:2607.10765 (v1), https://arxiv.org/abs/2607.10765v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_10765.Defs
public import Papers.arxiv_2607_10765.PauliAlgebra

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Lp.Matrix
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Normed.Algebra.Basic
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Hermiticity, Invertibility, Operator-Norm Bounds, and Trace Identities

This module establishes Hermiticity, unitarity/invertibility of Trotter factors, Lee-Yang operator
norm bounds (`‖H_{ij}‖ ≤ 3 w^z_{ij}`, `‖H‖ ≤ 3 W`, `‖H_h‖ ≤ Γ`, `‖[H_{ij}, Z_S]‖ ≤ 4 w^z_{ij}`,
`‖L^{± 1}‖ ≤ exp(3 |ε| W / 2)`), partition-function positivity, and exact/Trotterized moment
identities for `arXiv:2607.10765v1`.

## Main declarations

* `Papers.arxiv_2607_10765.isHermitian_bondHamiltonian`,
  `TwoQubitSystem.isHermitian_hamiltonian`, `isHermitian_fieldHamiltonian`,
  `isHermitian_fieldStepOp`, `isHermitian_trotterStep`: Hermiticity of Hamiltonians and steps.
* `Papers.arxiv_2607_10765.trotterHalfStep_mul_inv`, `trotterHalfStepInv_mul`,
  `isUnit_trotterHalfStep`: exact inverse of `L`.
* `Papers.arxiv_2607_10765.norm_bondTransverse_le`, `norm_bondHamiltonian_le`,
  `norm_comm_bondHamiltonian_siteZ_le`, `norm_comm_bondHamiltonian_pauliZProd_le`,
  `TwoQubitSystem.norm_hamiltonian_le`, `norm_fieldHamiltonian_le`,
  `norm_trotterHalfStep_le`, `norm_trotterHalfStepInv_le`, `norm_diagLayerOp_le`:
  operator-norm bounds under `IsLeeYang`.
* `Papers.arxiv_2607_10765.re_partitionFn_pos`, `partitionFn_ne_zero`,
  `exactMomentOne_eq_trace_pow`, `exactMomentTwo_eq_trace_pow`,
  `trotterCorr_eq_momentSub`, `exactCorr_eq_momentSub`: positivity and moment identities.

## Source correspondence

* `main.tex:76,95,440,511`: `norm_bondHamiltonian_le`, `norm_fieldHamiltonian_le`,
  `norm_comm_bondHamiltonian_pauliZProd_le`, `re_partitionFn_pos`.
* `eq:L_norm_bound`: `norm_trotterHalfStep_le`, `norm_trotterHalfStepInv_le`.
* `eq:correlator_moments`, `eq:exact_moment_form`: `trotterCorr_eq_momentSub`,
  `exactCorr_eq_momentSub`, `exactMomentOne_eq_trace_pow`, `exactMomentTwo_eq_trace_pow`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators ComplexOrder InnerProductSpace Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2607_10765

section HermiticityAndInverse

variable {n : ℕ}

private theorem toEuclideanLin_mul_op (A B : QubitMat n) :
    (A * B).toEuclideanLin = A.toEuclideanLin ∘ₗ B.toEuclideanLin :=
  Matrix.toLpLin_mul_same 2 A B

private theorem isHermitian_mul_commute {A B : QubitMat n} (hA : A.IsHermitian)
    (hB : B.IsHermitian) (hc : Commute A B) : (A * B).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, hA.eq, hB.eq, hc.eq]

private theorem isHermitian_real_smul {r : ℝ} {A : QubitMat n} (hA : A.IsHermitian) :
    ((r : ℂ) • A).IsHermitian := by
  simpa [Complex.real_smul] using hA.smul (IsSelfAdjoint.all r)

/-- Every `bondTransverse b` is Hermitian. -/
theorem isHermitian_bondTransverse (b : TwoQubitBond n) : (bondTransverse b).IsHermitian := by
  rw [bondTransverse_def]
  have h1 := isHermitian_real_smul (isHermitian_mul_commute (siteX_isHermitian b.site₁)
    (siteX_isHermitian b.site₂) (commute_siteX b.site₁ b.site₂)) (r := b.coupling.wx)
  have h2 := isHermitian_real_smul (isHermitian_mul_commute (siteY_isHermitian b.site₁)
    (siteY_isHermitian b.site₂) (commute_siteY b.site₁ b.site₂)) (r := b.coupling.wy)
  have h3 := isHermitian_real_smul (isHermitian_mul_commute (siteX_isHermitian b.site₁)
    (siteY_isHermitian b.site₂) (commute_siteX_siteY b.ne)) (r := b.coupling.wxy)
  have h4 := isHermitian_real_smul (isHermitian_mul_commute (siteY_isHermitian b.site₁)
    (siteX_isHermitian b.site₂) (commute_siteY_siteX b.ne)) (r := b.coupling.wyx)
  exact ((h1.add h2).add h3).add h4

private theorem bondHamiltonian_eq (b : TwoQubitBond n) :
    bondHamiltonian b = -(b.coupling.wz : ℂ) • (siteZ b.site₁ * siteZ b.site₂) +
      bondTransverse b := by
  rw [bondHamiltonian_def, bondTransverse_def]
  abel

/-- Every bond Hamiltonian $H_{ij}$ is Hermitian. -/
theorem isHermitian_bondHamiltonian (b : TwoQubitBond n) : (bondHamiltonian b).IsHermitian := by
  rw [bondHamiltonian_eq]
  have hz := isHermitian_real_smul (isHermitian_mul_commute (siteZ_isHermitian b.site₁)
    (siteZ_isHermitian b.site₂) (commute_siteZ b.site₁ b.site₂)) (r := -b.coupling.wz)
  simpa [Complex.ofReal_neg] using hz.add (isHermitian_bondTransverse b)

/-- The zero-field Hamiltonian `sys.hamiltonian` is Hermitian. -/
theorem TwoQubitSystem.isHermitian_hamiltonian (sys : TwoQubitSystem n) :
    sys.hamiltonian.IsHermitian := by
  rw [TwoQubitSystem.hamiltonian_def, Matrix.IsHermitian]
  induction sys.bonds with
  | nil => simp
  | cons b bs ih =>
    simp only [List.map_cons, List.sum_cons, Matrix.conjTranspose_add]
    rw [(isHermitian_bondHamiltonian b).eq, ih]

/-- `fieldHamiltonian sys h` is Hermitian. -/
theorem isHermitian_fieldHamiltonian (sys : TwoQubitSystem n) (h : ℝ) :
    (fieldHamiltonian sys h).IsHermitian := by
  rw [fieldHamiltonian_def, Matrix.IsHermitian, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    sys.isHermitian_hamiltonian.eq, (totalZ_isHermitian n).eq]

/-- `bondHalfStep b ε` is Hermitian. -/
theorem isHermitian_bondHalfStep (b : TwoQubitBond n) (ε : ℝ) :
    (bondHalfStep b ε).IsHermitian := by
  rw [bondHalfStep_def, Matrix.IsHermitian, ← Matrix.exp_conjTranspose,
    Matrix.conjTranspose_smul, Complex.star_def,
    show (-(ε / 2 : ℂ)) = ((-ε / 2 : ℝ) : ℂ) from by push_cast; ring,
    Complex.conj_ofReal, (isHermitian_bondHamiltonian b).eq]

private theorem bondHalfStep_mul_neg (b : TwoQubitBond n) (ε : ℝ) :
    bondHalfStep b ε * bondHalfStep b (-ε) = 1 := by
  rw [bondHalfStep_def, bondHalfStep_def,
    show (-((-ε : ℝ) / 2 : ℂ)) = (ε / 2 : ℂ) from by push_cast; ring, neg_smul]
  simp

private theorem bondHalfStep_neg_mul (b : TwoQubitBond n) (ε : ℝ) :
    bondHalfStep b (-ε) * bondHalfStep b ε = 1 := by
  rw [bondHalfStep_def, bondHalfStep_def,
    show (-((-ε : ℝ) / 2 : ℂ)) = (ε / 2 : ℂ) from by push_cast; ring, neg_smul]
  simp

/-- `L * L⁻¹ = 1`. -/
@[simp]
theorem trotterHalfStep_mul_inv (sys : TwoQubitSystem n) (ε : ℝ) :
    trotterHalfStep sys ε * trotterHalfStepInv sys ε = 1 := by
  rw [trotterHalfStep_def, trotterHalfStepInv_def]
  induction sys.bonds with
  | nil => simp
  | cons b bs ih =>
    simp only [List.map_cons, List.prod_cons, List.reverse_cons, List.map_append, List.prod_append,
      List.map_nil, List.prod_nil, mul_one, mul_assoc] at ih ⊢
    calc
      bondHalfStep b ε * ((bs.map fun b' ↦ bondHalfStep b' ε).prod *
          ((bs.reverse.map fun b' ↦ bondHalfStep b' (-ε)).prod * bondHalfStep b (-ε)))
          = bondHalfStep b ε * (((bs.map fun b' ↦ bondHalfStep b' ε).prod *
              (bs.reverse.map fun b' ↦ bondHalfStep b' (-ε)).prod) * bondHalfStep b (-ε)) := by
            simp only [mul_assoc]
      _ = bondHalfStep b ε * (1 * bondHalfStep b (-ε)) := by rw [ih]
      _ = 1 := by rw [one_mul, bondHalfStep_mul_neg]

/-- `L⁻¹ * L = 1`. -/
@[simp]
theorem trotterHalfStepInv_mul (sys : TwoQubitSystem n) (ε : ℝ) :
    trotterHalfStepInv sys ε * trotterHalfStep sys ε = 1 := by
  rw [trotterHalfStep_def, trotterHalfStepInv_def]
  induction sys.bonds with
  | nil => simp
  | cons b bs ih =>
    simp only [List.map_cons, List.prod_cons, List.reverse_cons, List.map_append, List.prod_append,
      List.map_nil, List.prod_nil, mul_one, mul_assoc] at ih ⊢
    calc
      (bs.reverse.map fun b' ↦ bondHalfStep b' (-ε)).prod *
          (bondHalfStep b (-ε) * (bondHalfStep b ε * (bs.map fun b' ↦ bondHalfStep b' ε).prod))
          = (bs.reverse.map fun b' ↦ bondHalfStep b' (-ε)).prod *
              ((bondHalfStep b (-ε) * bondHalfStep b ε) *
              (bs.map fun b' ↦ bondHalfStep b' ε).prod) := by
            simp only [mul_assoc]
      _ = (bs.reverse.map fun b' ↦ bondHalfStep b' (-ε)).prod *
              (bs.map fun b' ↦ bondHalfStep b' ε).prod := by
            rw [bondHalfStep_neg_mul, one_mul]
      _ = 1 := ih

/-- `L` is invertible (`IsUnit`). -/
theorem isUnit_trotterHalfStep (sys : TwoQubitSystem n) (ε : ℝ) :
    IsUnit (trotterHalfStep sys ε) :=
  ⟨⟨trotterHalfStep sys ε, trotterHalfStepInv sys ε,
    trotterHalfStep_mul_inv sys ε, trotterHalfStepInv_mul sys ε⟩, rfl⟩

/-- `(trotterHalfStep sys ε)⁻¹ = trotterHalfStepInv sys ε`. -/
theorem trotterHalfStep_inv_eq (sys : TwoQubitSystem n) (ε : ℝ) :
    (trotterHalfStep sys ε)⁻¹ = trotterHalfStepInv sys ε :=
  Matrix.inv_eq_right_inv (trotterHalfStep_mul_inv sys ε)

/-- `fieldStepOp` is Hermitian. -/
theorem isHermitian_fieldStepOp (n : ℕ) (ε h : ℝ) : (fieldStepOp n ε h).IsHermitian := by
  rw [fieldStepOp_def, Matrix.IsHermitian, ← Matrix.exp_conjTranspose,
    Matrix.conjTranspose_smul, Complex.star_def, ← Complex.ofReal_mul, Complex.conj_ofReal,
    (totalZ_isHermitian n).eq]

/-- `fieldStepOp` commutes with `pauliZProd S`. -/
theorem commute_fieldStepOp_pauliZProd (S : Finset (Fin n)) (ε h : ℝ) :
    Commute (fieldStepOp n ε h) (pauliZProd S) := by
  rw [fieldStepOp_def]
  exact ((commute_totalZ_pauliZProd S).smul_left _).exp_left

/-- `trotterStep` is Hermitian. -/
theorem isHermitian_trotterStep (sys : TwoQubitSystem n) (ε h : ℝ) :
    (trotterStep sys ε h).IsHermitian := by
  rw [trotterStep_def, Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, (isHermitian_fieldStepOp n ε h).eq, mul_assoc]

/-- Key factor identity `S_ε^(S) = Ztilde_S * S_ε` (`main.tex:573`). -/
theorem trotterInsertStep_eq_conjPauliZProd_mul_trotterStep (sys : TwoQubitSystem n)
    (S : Finset (Fin n)) (ε h : ℝ) :
    trotterInsertStep sys S ε h = conjPauliZProd sys S ε * trotterStep sys ε h := by
  rw [trotterInsertStep_def, conjPauliZProd_def, trotterStep_def]
  have hcomm : fieldStepOp n ε h * pauliZProd S = pauliZProd S * fieldStepOp n ε h :=
    (commute_fieldStepOp_pauliZProd S ε h).eq
  rw [hcomm]
  calc
    trotterHalfStep sys ε * (pauliZProd S * fieldStepOp n ε h) * (trotterHalfStep sys ε)ᴴ
        = trotterHalfStep sys ε * pauliZProd S *
            ((trotterHalfStepInv sys ε * trotterHalfStep sys ε) *
            fieldStepOp n ε h * (trotterHalfStep sys ε)ᴴ) := by
          rw [trotterHalfStepInv_mul, one_mul]; simp only [mul_assoc]
    _ = trotterHalfStep sys ε * pauliZProd S * trotterHalfStepInv sys ε *
            (trotterHalfStep sys ε * fieldStepOp n ε h * (trotterHalfStep sys ε)ᴴ) := by
          simp only [mul_assoc]

/-- Moment decomposition `f_{S,ε}(k) = G_{2,ε}(k) - G_{1,ε}^2` for `1 ≤ k ≤ M - 1`
(`eq:correlator_moments`). -/
theorem trotterCorr_eq_momentSub {sys : TwoQubitSystem n} {S : Finset (Fin n)} {ε h : ℝ}
    {M k : ℕ} (hk1 : 1 ≤ k) (hkM : k ≤ M - 1) :
    trotterCorr sys S ε h M k =
      trotterMomentTwo sys S ε h M k - (trotterMomentOne sys S ε h M) ^ 2 := by
  have hk_eq : (k - 1) + 1 = k := Nat.sub_add_cancel hk1
  have hMk1 : 1 ≤ M - k := by omega
  have hMk_eq : (M - k - 1) + 1 = M - k := Nat.sub_add_cancel hMk1
  have hM1 : 1 ≤ M := by omega
  have hM_eq : (M - 1) + 1 = M := Nat.sub_add_cancel hM1
  rw [trotterCorr_def, trotterMomentTwo_def, trotterMomentOne_def,
    trotterInsertStep_eq_conjPauliZProd_mul_trotterStep]
  have h1 : trotterStep sys ε h * trotterStep sys ε h ^ (k - 1) = trotterStep sys ε h ^ k := by
    rw [← pow_succ', hk_eq]
  have h2 : trotterStep sys ε h * trotterStep sys ε h ^ (M - k - 1) =
      trotterStep sys ε h ^ (M - k) := by
    rw [← pow_succ', hMk_eq]
  have h3 : trotterStep sys ε h * trotterStep sys ε h ^ (M - 1) = trotterStep sys ε h ^ M := by
    rw [← pow_succ', hM_eq]
  simp only [mul_assoc, h1, h2, h3]

/-- Exact correlator decomposes as `f_S(t) = G_2(t) - G_1^2` (`eq:correlator_moments`). -/
theorem exactCorr_eq_momentSub (sys : TwoQubitSystem n) (h β : ℝ) (S : Finset (Fin n))
    (t : ℝ) :
    exactCorr sys h β S t = exactMomentTwo sys h β S t - (exactMomentOne sys h β S) ^ 2 := by
  rw [exactCorr_def, exactMomentTwo_def, exactMomentOne_def]

end HermiticityAndInverse

section OperatorNormBounds

variable {n : ℕ}

/-- Operator norm bound `‖siteX i‖ ≤ 1`. -/
theorem norm_siteX_le (i : Fin n) : ‖siteX i‖ ≤ 1 :=
  (norm_siteX i).le

/-- Operator norm bound `‖siteY i‖ ≤ 1`. -/
theorem norm_siteY_le (i : Fin n) : ‖siteY i‖ ≤ 1 :=
  (norm_siteY i).le

/-- Operator norm bound `‖siteZ i‖ ≤ 1`. -/
theorem norm_siteZ_le (i : Fin n) : ‖siteZ i‖ ≤ 1 :=
  (norm_siteZ i).le

private lemma pauliBitFlip_prod_norm_eq_sq (c : TwoQubitCoupling)
    (hc : Papers.arxiv_2607_10765.IsLeeYang c) (s₁ s₂ : ℝ) (hs₁ : s₁ = 1 ∨ s₁ = -1)
    (hs₂ : s₂ = 1 ∨ s₂ = -1) :
    ‖((c.wx : ℂ) - (c.wy : ℂ) * (s₁ : ℂ) * (s₂ : ℂ) -
        Complex.I * ((c.wxy : ℂ) * (s₂ : ℂ) + (c.wyx : ℂ) * (s₁ : ℂ)))‖ ≤ 2 * c.wz := by
  set z : ℂ := ((c.wx - c.wy * s₁ * s₂ : ℝ) : ℂ) +
    ((-(c.wxy * s₂ + c.wyx * s₁) : ℝ) : ℂ) * Complex.I
  have hz_eq : ((c.wx : ℂ) - (c.wy : ℂ) * (s₁ : ℂ) * (s₂ : ℂ) -
      Complex.I * ((c.wxy : ℂ) * (s₂ : ℂ) + (c.wyx : ℂ) * (s₁ : ℂ))) = z := by
    simp only [z, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_add]
    ring
  rw [hz_eq]
  have hnorm_sq : ‖z‖ ^ 2 = (c.wx - c.wy * s₁ * s₂) ^ 2 + (c.wxy * s₂ + c.wyx * s₁) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [z]; ring
  have hrp : 0 ≤ Real.sqrt ((c.wx - c.wy) ^ 2 + (c.wxy + c.wyx) ^ 2) := Real.sqrt_nonneg _
  have hrm : 0 ≤ Real.sqrt ((c.wx + c.wy) ^ 2 + (c.wxy - c.wyx) ^ 2) := Real.sqrt_nonneg _
  have hLY : Real.sqrt ((c.wx - c.wy) ^ 2 + (c.wxy + c.wyx) ^ 2) +
      Real.sqrt ((c.wx + c.wy) ^ 2 + (c.wxy - c.wyx) ^ 2) ≤ 2 * c.wz := by
    linarith [(isLeeYang_iff c).mp hc]
  have hwz_nonneg : 0 ≤ c.wz := hc.wz_nonneg
  rw [← sq_le_sq₀ (norm_nonneg z) (by positivity), hnorm_sq]
  rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl
  · have hid : (c.wx - c.wy * 1 * 1) ^ 2 + (c.wxy * 1 + c.wyx * 1) ^ 2 =
        (c.wx - c.wy) ^ 2 + (c.wxy + c.wyx) ^ 2 := by ring
    rw [hid, ← Real.sq_sqrt (by positivity : 0 ≤ (c.wx - c.wy) ^ 2 + (c.wxy + c.wyx) ^ 2)]
    exact pow_le_pow_left₀ hrp (by linarith) 2
  · have hid : (c.wx - c.wy * 1 * (-1)) ^ 2 + (c.wxy * (-1) + c.wyx * 1) ^ 2 =
        (c.wx + c.wy) ^ 2 + (c.wxy - c.wyx) ^ 2 := by ring
    rw [hid, ← Real.sq_sqrt (by positivity : 0 ≤ (c.wx + c.wy) ^ 2 + (c.wxy - c.wyx) ^ 2)]
    exact pow_le_pow_left₀ hrm (by linarith) 2
  · have hid : (c.wx - c.wy * (-1) * 1) ^ 2 + (c.wxy * 1 + c.wyx * (-1)) ^ 2 =
        (c.wx + c.wy) ^ 2 + (c.wxy - c.wyx) ^ 2 := by ring
    rw [hid, ← Real.sq_sqrt (by positivity : 0 ≤ (c.wx + c.wy) ^ 2 + (c.wxy - c.wyx) ^ 2)]
    exact pow_le_pow_left₀ hrm (by linarith) 2
  · have hid : (c.wx - c.wy * (-1) * (-1)) ^ 2 + (c.wxy * (-1) + c.wyx * (-1)) ^ 2 =
        (c.wx - c.wy) ^ 2 + (c.wxy + c.wyx) ^ 2 := by ring
    rw [hid, ← Real.sq_sqrt (by positivity : 0 ≤ (c.wx - c.wy) ^ 2 + (c.wxy + c.wyx) ^ 2)]
    exact pow_le_pow_left₀ hrp (by linarith) 2

/-- Under the Lee-Yang condition, `‖bondTransverse b‖ ≤ 2 * b.coupling.wz`. -/
theorem norm_bondTransverse_le {b : TwoQubitBond n}
    (hb : Papers.arxiv_2607_10765.IsLeeYang b.coupling) :
    ‖bondTransverse b‖ ≤ 2 * b.coupling.wz := by
  have hwz : 0 ≤ 2 * b.coupling.wz := by linarith [hb.wz_nonneg]
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hwz fun ψ ↦ ?_
  let φ : QuantumInformation.QubitSpace n := (bondTransverse b).toEuclideanLin ψ
  have hcoord (x : Fin n → Bool) :
      φ.ofLp x = ((b.coupling.wx : ℂ) - (b.coupling.wy : ℂ) *
        (QuantumInformation.bitSpin (x b.site₁) : ℂ) *
        (QuantumInformation.bitSpin (x b.site₂) : ℂ) -
        Complex.I * ((b.coupling.wxy : ℂ) * (QuantumInformation.bitSpin (x b.site₂) : ℂ) +
        (b.coupling.wyx : ℂ) * (QuantumInformation.bitSpin (x b.site₁) : ℂ))) *
        ψ.ofLp (QuantumInformation.bitFlip b.site₂ (QuantumInformation.bitFlip b.site₁ x)) := by
    simp only [φ, bondTransverse_def, map_add, map_smul, toEuclideanLin_mul_op,
      LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply, toEuclideanLin_siteX,
      toEuclideanLin_siteY, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      QuantumInformation.pauliXOp_apply, QuantumInformation.pauliYOp_apply,
      QuantumInformation.bitFlip_ne _ b.ne.symm]
    ring_nf
    simp only [Complex.I_sq]
    ring
  have hsq : ‖φ‖ ^ 2 ≤ (2 * b.coupling.wz * ‖ψ‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq φ, mul_pow, EuclideanSpace.norm_sq_eq ψ]
    have hperm :
        (∑ x : Fin n → Bool,
          ‖ψ.ofLp (QuantumInformation.bitFlip b.site₂
            (QuantumInformation.bitFlip b.site₁ x))‖ ^ 2) =
        ∑ x : Fin n → Bool, ‖ψ.ofLp x‖ ^ 2 :=
      Fintype.sum_equiv
        ((QuantumInformation.bitFlipEquiv b.site₁).trans (QuantumInformation.bitFlipEquiv b.site₂))
        _ _ fun x ↦ by simp
    rw [← hperm, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    rw [hcoord x, norm_mul, mul_pow]
    have hs₁ : QuantumInformation.bitSpin (x b.site₁) = 1 ∨
        QuantumInformation.bitSpin (x b.site₁) = -1 := by
      cases x b.site₁ <;> simp
    have hs₂ : QuantumInformation.bitSpin (x b.site₂) = 1 ∨
        QuantumInformation.bitSpin (x b.site₂) = -1 := by
      cases x b.site₂ <;> simp
    have hc := pauliBitFlip_prod_norm_eq_sq b.coupling hb _ _ hs₁ hs₂
    have hsq_c := pow_le_pow_left₀ (norm_nonneg _) hc 2
    exact mul_le_mul_of_nonneg_right hsq_c (sq_nonneg _)
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hwz (norm_nonneg _))).mp hsq

/-- Under the Lee-Yang condition, `‖H_{ij}‖ ≤ 3 * w^z_{ij}` (`main.tex:76,440`). -/
theorem norm_bondHamiltonian_le {b : TwoQubitBond n}
    (hb : Papers.arxiv_2607_10765.IsLeeYang b.coupling) :
    ‖bondHamiltonian b‖ ≤ 3 * b.coupling.wz := by
  rw [bondHamiltonian_eq]
  calc
    ‖-(b.coupling.wz : ℂ) • (siteZ b.site₁ * siteZ b.site₂) + bondTransverse b‖
        ≤ ‖-(b.coupling.wz : ℂ) • (siteZ b.site₁ * siteZ b.site₂)‖ + ‖bondTransverse b‖ :=
          norm_add_le _ _
    _ ≤ ‖-(b.coupling.wz : ℂ)‖ * (‖siteZ b.site₁‖ * ‖siteZ b.site₂‖) + 2 * b.coupling.wz := by
          refine add_le_add ?_ (norm_bondTransverse_le hb)
          rw [norm_smul]
          exact mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _)
    _ = 3 * b.coupling.wz := by
          simp [Complex.norm_real, abs_of_nonneg hb.wz_nonneg]; ring

/-- Under the Lee-Yang condition, `‖[H_{ij}, Z_k]‖ ≤ 4 * w^z_{ij}` for any `k : Fin n`
(`main.tex:511`). -/
theorem norm_comm_bondHamiltonian_siteZ_le {b : TwoQubitBond n}
    (hb : Papers.arxiv_2607_10765.IsLeeYang b.coupling) (k : Fin n) :
    ‖bondHamiltonian b * siteZ k - siteZ k * bondHamiltonian b‖ ≤ 4 * b.coupling.wz := by
  have hcommZ : (-(b.coupling.wz : ℂ) • (siteZ b.site₁ * siteZ b.site₂)) * siteZ k -
      siteZ k * (-(b.coupling.wz : ℂ) • (siteZ b.site₁ * siteZ b.site₂)) = 0 := by
    have hc : Commute (-(b.coupling.wz : ℂ) • (siteZ b.site₁ * siteZ b.site₂)) (siteZ k) :=
      ((commute_siteZ b.site₁ k).mul_left (commute_siteZ b.site₂ k)).smul_left _
    exact sub_eq_zero.mpr hc.eq
  have hsub : bondHamiltonian b * siteZ k - siteZ k * bondHamiltonian b =
      bondTransverse b * siteZ k - siteZ k * bondTransverse b := by
    rw [bondHamiltonian_eq, add_mul, mul_add]
    calc
      (-(b.coupling.wz : ℂ) • (siteZ b.site₁ * siteZ b.site₂) * siteZ k +
            bondTransverse b * siteZ k) -
          (siteZ k * (-(b.coupling.wz : ℂ) • (siteZ b.site₁ * siteZ b.site₂)) +
            siteZ k * bondTransverse b)
          = ((-(b.coupling.wz : ℂ) • (siteZ b.site₁ * siteZ b.site₂)) * siteZ k -
              siteZ k * (-(b.coupling.wz : ℂ) • (siteZ b.site₁ * siteZ b.site₂))) +
            (bondTransverse b * siteZ k - siteZ k * bondTransverse b) := by abel
      _ = bondTransverse b * siteZ k - siteZ k * bondTransverse b := by rw [hcommZ, zero_add]
  rw [hsub]
  have h1 := norm_bondTransverse_le hb
  have h2 := norm_siteZ_le k
  calc
    ‖bondTransverse b * siteZ k - siteZ k * bondTransverse b‖
        ≤ ‖bondTransverse b * siteZ k‖ + ‖siteZ k * bondTransverse b‖ := norm_sub_le _ _
    _ ≤ ‖bondTransverse b‖ * ‖siteZ k‖ + ‖siteZ k‖ * ‖bondTransverse b‖ :=
          add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ ≤ (2 * b.coupling.wz) * 1 + 1 * (2 * b.coupling.wz) :=
          add_le_add
            (mul_le_mul h1 h2 (norm_nonneg _) (by linarith [hb.wz_nonneg]))
            (mul_le_mul h2 h1 (norm_nonneg _) zero_le_one)
    _ = 4 * b.coupling.wz := by ring

/-- Under the Lee-Yang condition, `‖[H_{ij}, Z_S]‖ ≤ 4 * w^z_{ij}` for every `S` (`main.tex:511`).
-/
theorem norm_comm_bondHamiltonian_pauliZProd_le {b : TwoQubitBond n}
    (hb : Papers.arxiv_2607_10765.IsLeeYang b.coupling) (S : Finset (Fin n)) :
    ‖bondHamiltonian b * pauliZProd S - pauliZProd S * bondHamiltonian b‖ ≤ 4 * b.coupling.wz := by
  by_cases hiff : b.site₁ ∈ S ↔ b.site₂ ∈ S
  · rw [bondHamiltonian_comm_pauliZProd_of_iff b S hiff, norm_zero]
    linarith [hb.wz_nonneg]
  · have hZ_comm : Commute (siteZ b.site₁ * siteZ b.site₂) (pauliZProd S) :=
      ((commute_pauliZProd_siteZ S b.site₁).symm).mul_left
        ((commute_pauliZProd_siteZ S b.site₂).symm)
    have hcommZ : (-(b.coupling.wz : ℂ) • (siteZ b.site₁ * siteZ b.site₂)) * pauliZProd S -
        pauliZProd S * (-(b.coupling.wz : ℂ) • (siteZ b.site₁ * siteZ b.site₂)) = 0 :=
      sub_eq_zero.mpr (hZ_comm.smul_left _).eq
    have hsub : bondHamiltonian b * pauliZProd S - pauliZProd S * bondHamiltonian b =
        bondTransverse b * pauliZProd S - pauliZProd S * bondTransverse b := by
      rw [bondHamiltonian_eq, add_mul, mul_add]
      calc
        (-(b.coupling.wz : ℂ) • (siteZ b.site₁ * siteZ b.site₂) * pauliZProd S +
              bondTransverse b * pauliZProd S) -
            (pauliZProd S * (-(b.coupling.wz : ℂ) • (siteZ b.site₁ * siteZ b.site₂)) +
              pauliZProd S * bondTransverse b)
            = ((-(b.coupling.wz : ℂ) • (siteZ b.site₁ * siteZ b.site₂)) * pauliZProd S -
                pauliZProd S * (-(b.coupling.wz : ℂ) • (siteZ b.site₁ * siteZ b.site₂))) +
              (bondTransverse b * pauliZProd S - pauliZProd S * bondTransverse b) := by abel
        _ = bondTransverse b * pauliZProd S - pauliZProd S * bondTransverse b := by
            rw [hcommZ, zero_add]
    rw [hsub]
    have h1 := norm_bondTransverse_le hb
    have h2 := norm_pauliZProd_le S
    calc
      ‖bondTransverse b * pauliZProd S - pauliZProd S * bondTransverse b‖
          ≤ ‖bondTransverse b * pauliZProd S‖ + ‖pauliZProd S * bondTransverse b‖ :=
            norm_sub_le _ _
      _ ≤ ‖bondTransverse b‖ * ‖pauliZProd S‖ + ‖pauliZProd S‖ * ‖bondTransverse b‖ :=
            add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ ≤ (2 * b.coupling.wz) * 1 + 1 * (2 * b.coupling.wz) :=
            add_le_add
              (mul_le_mul h1 h2 (norm_nonneg _) (by linarith [hb.wz_nonneg]))
              (mul_le_mul h2 h1 (norm_nonneg _) zero_le_one)
      _ = 4 * b.coupling.wz := by ring

/-- Norm bound `‖H‖ ≤ 3 W` for a Lee-Yang system. -/
theorem TwoQubitSystem.norm_hamiltonian_le {sys : TwoQubitSystem n} (hsys : sys.IsLeeYang) :
    ‖sys.hamiltonian‖ ≤ 3 * sys.bondWeight := by
  rw [TwoQubitSystem.hamiltonian_def, TwoQubitSystem.bondWeight_def]
  suffices h : ∀ bs : List (TwoQubitBond n),
      (∀ b ∈ bs, Papers.arxiv_2607_10765.IsLeeYang b.coupling) →
      ‖(bs.map bondHamiltonian).sum‖ ≤ 3 * (bs.map fun b ↦ b.coupling.wz).sum from
    h sys.bonds (sys.isLeeYang_iff.mp hsys)
  intro bs hbs
  induction bs with
  | nil => simp
  | cons b bs ih =>
    simp only [List.map_cons, List.sum_cons, mul_add]
    have hbs' : ∀ b' ∈ bs, Papers.arxiv_2607_10765.IsLeeYang b'.coupling :=
      fun b' hb' ↦ hbs b' (List.mem_cons_of_mem b hb')
    exact (norm_add_le _ _).trans
      (add_le_add (norm_bondHamiltonian_le (hbs b List.mem_cons_self)) (ih hbs'))

/-- Operator norm bound `‖H_h‖ ≤ 3 W + n h = Γ` (`main.tex:76`). -/
theorem norm_fieldHamiltonian_le {sys : TwoQubitSystem n} (hsys : sys.IsLeeYang)
    {h : ℝ} (hh : 0 ≤ h) :
    ‖fieldHamiltonian sys h‖ ≤ gammaBound sys h := by
  rw [fieldHamiltonian_def, gammaBound_def]
  calc
    ‖sys.hamiltonian - (h : ℂ) • totalZ n‖
        ≤ ‖sys.hamiltonian‖ + ‖(h : ℂ) • totalZ n‖ := norm_sub_le _ _
    _ ≤ 3 * sys.bondWeight + (n : ℝ) * h := by
          gcongr
          · exact sys.norm_hamiltonian_le hsys
          · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hh, mul_comm]
            exact mul_le_mul_of_nonneg_right (norm_totalZ_le n) hh

/-- Local bond Trotter norm bound `‖exp(-(ε/2) H_b)‖ ≤ exp((3/2) |ε| w^z_b)`. -/
theorem norm_bondHalfStep_le {b : TwoQubitBond n}
    (hb : Papers.arxiv_2607_10765.IsLeeYang b.coupling) (ε : ℝ) :
    ‖bondHalfStep b ε‖ ≤ Real.exp ((3 / 2 : ℝ) * |ε| * b.coupling.wz) := by
  let : NormedAlgebra ℚ (QubitMat n) := TauCeti.normedAlgebraRatOfReal
  rw [bondHalfStep_def]
  have h1 : ‖(1 : QubitMat n)‖ ≤ 1 := Matrix.l2_opNorm_one_le
  have hnorm : ‖-(ε / 2 : ℂ) • bondHamiltonian b‖ ≤ (3 / 2 : ℝ) * |ε| * b.coupling.wz := by
    rw [norm_smul, norm_neg, show (ε / 2 : ℂ) = ((ε / 2 : ℝ) : ℂ) from by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    calc
      |ε| / 2 * ‖bondHamiltonian b‖ ≤ |ε| / 2 * (3 * b.coupling.wz) := by
            gcongr; exact norm_bondHamiltonian_le hb
      _ = (3 / 2 : ℝ) * |ε| * b.coupling.wz := by ring
  exact (TauCeti.norm_exp_le_exp_norm h1 _).trans (Real.exp_le_exp.mpr hnorm)

/-- Norm bound `‖L‖ ≤ exp ((3 / 2) * |ε| * W)` (`eq:L_norm_bound`). -/
theorem norm_trotterHalfStep_le {sys : TwoQubitSystem n} (hsys : sys.IsLeeYang) (ε : ℝ) :
    ‖trotterHalfStep sys ε‖ ≤ Real.exp ((3 / 2 : ℝ) * |ε| * sys.bondWeight) := by
  rw [trotterHalfStep_def, TwoQubitSystem.bondWeight_def]
  suffices h : ∀ bs : List (TwoQubitBond n),
      (∀ b ∈ bs, Papers.arxiv_2607_10765.IsLeeYang b.coupling) →
      ‖(bs.map fun b ↦ bondHalfStep b ε).prod‖ ≤
        Real.exp ((3 / 2 : ℝ) * |ε| * (bs.map fun b ↦ b.coupling.wz).sum) from
    h sys.bonds (sys.isLeeYang_iff.mp hsys)
  intro bs hbs
  induction bs with
  | nil =>
    rw [List.map_nil, List.prod_nil, List.map_nil, List.sum_nil, mul_zero, Real.exp_zero]
    exact Matrix.l2_opNorm_one_le
  | cons b bs ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, mul_add, Real.exp_add]
    have hbs' : ∀ b' ∈ bs, Papers.arxiv_2607_10765.IsLeeYang b'.coupling :=
      fun b' hb' ↦ hbs b' (List.mem_cons_of_mem b hb')
    exact (norm_mul_le _ _).trans
      (mul_le_mul (norm_bondHalfStep_le (hbs b List.mem_cons_self) ε) (ih hbs')
        (norm_nonneg _) (Real.exp_pos _).le)

/-- Norm bound `‖L⁻¹‖ ≤ exp ((3 / 2) * |ε| * W)` (`eq:L_norm_bound`). -/
theorem norm_trotterHalfStepInv_le {sys : TwoQubitSystem n} (hsys : sys.IsLeeYang) (ε : ℝ) :
    ‖trotterHalfStepInv sys ε‖ ≤ Real.exp ((3 / 2 : ℝ) * |ε| * sys.bondWeight) := by
  rw [trotterHalfStepInv_def, TwoQubitSystem.bondWeight_def]
  suffices hrev : ∀ bs : List (TwoQubitBond n),
      (∀ b ∈ bs, Papers.arxiv_2607_10765.IsLeeYang b.coupling) →
      ‖(bs.reverse.map fun b ↦ bondHalfStep b (-ε)).prod‖ ≤
        Real.exp ((3 / 2 : ℝ) * |ε| * (bs.map fun b ↦ b.coupling.wz).sum) from
    hrev sys.bonds (sys.isLeeYang_iff.mp hsys)
  intro bs hbs
  induction bs with
  | nil =>
    rw [List.reverse_nil, List.map_nil, List.prod_nil, List.map_nil, List.sum_nil, mul_zero,
      Real.exp_zero]
    exact Matrix.l2_opNorm_one_le
  | cons b bs ih =>
    simp only [List.reverse_cons, List.map_append, List.prod_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, List.sum_cons, mul_add, Real.exp_add]
    have hbs' : ∀ b' ∈ bs, Papers.arxiv_2607_10765.IsLeeYang b'.coupling :=
      fun b' hb' ↦ hbs b' (List.mem_cons_of_mem b hb')
    have hb_norm := norm_bondHalfStep_le (hbs b List.mem_cons_self) (-ε)
    rw [abs_neg] at hb_norm
    exact (norm_mul_le _ _).trans
      (mul_le_mul (ih hbs') hb_norm (norm_nonneg _) (Real.exp_pos _).le) |>.trans_eq
        (mul_comm _ _)

/-- Norm bound `‖Lᴴ‖ ≤ exp ((3 / 2) * |ε| * W)`. -/
theorem norm_conjTranspose_trotterHalfStep_le {sys : TwoQubitSystem n} (hsys : sys.IsLeeYang)
    (ε : ℝ) :
    ‖(trotterHalfStep sys ε)ᴴ‖ ≤ Real.exp ((3 / 2 : ℝ) * |ε| * sys.bondWeight) := by
  rw [Matrix.l2_opNorm_conjTranspose]
  exact norm_trotterHalfStep_le hsys ε

/-- Operator norm bound `‖diagLayerOp y‖ ≤ 1` when `∀ i, ‖y i‖ ≤ 1`. -/
theorem norm_diagLayerOp_le {y : Fin n → ℂ} (hy : ∀ i, ‖y i‖ ≤ 1) :
    ‖diagLayerOp y‖ ≤ 1 := by
  rw [diagLayerOp_def, Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
  intro x
  rw [norm_prod]
  refine Finset.prod_le_one₀ (fun i _ ↦ norm_nonneg _) fun i _ ↦ ?_
  split_ifs
  · exact hy i
  · simp

end OperatorNormBounds

section PartitionAndMomentTraces

variable {n : ℕ}

/-- `exp(-(β : ℂ) • H_h)` is Hermitian. -/
theorem isHermitian_exp_neg_beta_fieldHamiltonian (sys : TwoQubitSystem n) (h β : ℝ) :
    (NormedSpace.exp (-(β : ℂ) • fieldHamiltonian sys h)).IsHermitian := by
  rw [Matrix.IsHermitian, ← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, star_neg,
    Complex.star_def, Complex.conj_ofReal, (isHermitian_fieldHamiltonian sys h).eq]

/-- `0 < (partitionFn sys h β).re` and `partitionFn sys h β ≠ 0` (`main.tex:95`). -/
theorem re_partitionFn_pos (sys : TwoQubitSystem n) (h β : ℝ) :
    0 < (partitionFn sys h β).re := by
  have hH : (-(β : ℂ) • fieldHamiltonian sys h).IsHermitian := by
    simpa [Complex.real_smul] using
      (isHermitian_fieldHamiltonian sys h).smul (IsSelfAdjoint.all (-β : ℝ))
  have hpos : (0 : ℂ) < (NormedSpace.exp (-(β : ℂ) • fieldHamiltonian sys h)).trace :=
    hH.trace_exp_pos
  rw [partitionFn_def]
  exact (RCLike.pos_iff.mp hpos).1

/-- `partitionFn sys h β ≠ 0`. -/
theorem partitionFn_ne_zero (sys : TwoQubitSystem n) (h β : ℝ) :
    partitionFn sys h β ≠ 0 :=
  fun hz ↦ (re_partitionFn_pos sys h β).ne' (by simp [hz])

/-- Exact form `exactTwoPoint sys h β A B t = Z⁻¹ * Tr[A e^{-t H_h} B e^{-(β-t) H_h}]`
(`main.tex:599`). -/
theorem exactTwoPoint_eq_inv_trace (sys : TwoQubitSystem n) (h β : ℝ) (A B : QubitMat n)
    (t : ℝ) :
    exactTwoPoint sys h β A B t =
      (partitionFn sys h β)⁻¹ *
        (A * NormedSpace.exp (-(t : ℂ) • fieldHamiltonian sys h) * B *
          NormedSpace.exp (-((β - t : ℝ) : ℂ) • fieldHamiltonian sys h)).trace := by
  let H := fieldHamiltonian sys h
  rw [exactTwoPoint_def, thermalState_def]
  have hexp_mul : NormedSpace.exp ((t : ℂ) • H) * NormedSpace.exp (-(β : ℂ) • H) =
      NormedSpace.exp (-((β - t : ℝ) : ℂ) • H) := by
    rw [← NormedSpace.exp_add_smul H (t : ℂ) (-(β : ℂ))]
    congr 2; push_cast; ring
  have hcyc :
      (NormedSpace.exp (-(β : ℂ) • H) * A * NormedSpace.exp (-(t : ℂ) • H) * B *
          NormedSpace.exp ((t : ℂ) • H)).trace =
        (A * NormedSpace.exp (-(t : ℂ) • H) * B *
          (NormedSpace.exp ((t : ℂ) • H) * NormedSpace.exp (-(β : ℂ) • H))).trace := by
    have hassoc :
        NormedSpace.exp (-(β : ℂ) • H) * A * NormedSpace.exp (-(t : ℂ) • H) * B *
            NormedSpace.exp ((t : ℂ) • H) =
          NormedSpace.exp (-(β : ℂ) • H) *
            (A * (NormedSpace.exp (-(t : ℂ) • H) * (B * NormedSpace.exp ((t : ℂ) • H)))) := by
      simp only [mul_assoc]
    rw [hassoc, Matrix.trace_mul_comm]
    simp only [mul_assoc]
  calc
    ((partitionFn sys h β)⁻¹ • NormedSpace.exp (-(β : ℂ) • H) * A *
        NormedSpace.exp (-(t : ℂ) • H) * B * NormedSpace.exp ((t : ℂ) • H)).trace
        = (partitionFn sys h β)⁻¹ *
            (NormedSpace.exp (-(β : ℂ) • H) * A * NormedSpace.exp (-(t : ℂ) • H) * B *
              NormedSpace.exp ((t : ℂ) • H)).trace := by
          simp only [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    _ = (partitionFn sys h β)⁻¹ *
            (A * NormedSpace.exp (-(t : ℂ) • H) * B *
              NormedSpace.exp (-((β - t : ℝ) : ℂ) • H)).trace := by
          rw [hcyc, hexp_mul]

/-- Layer-time form of exact moments with `T = exp(-ε H_h)` and `β = M ε`
(`eq:exact_moment_form`). -/
theorem exactMomentOne_eq_trace_pow (sys : TwoQubitSystem n) (h β : ℝ) (S : Finset (Fin n))
    {M : ℕ} (hM : M ≠ 0) :
    let ε := β / M
    let T := NormedSpace.exp (-(ε : ℂ) • fieldHamiltonian sys h)
    exactMomentOne sys h β S = (pauliZProd S * T ^ M).trace / (T ^ M).trace := by
  let : NormedAlgebra ℚ (QubitMat n) := TauCeti.normedAlgebraRatOfReal
  intro ε T
  have hM_pos : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM
  have hpow : T ^ M = NormedSpace.exp (-(β : ℂ) • fieldHamiltonian sys h) := by
    have hmul : (M : ℕ) • -(ε : ℂ) = -(β : ℂ) := by
      rw [nsmul_eq_mul]
      simp only [ε, Complex.ofReal_div, Complex.ofReal_natCast]
      field_simp [hM_pos]
    dsimp only [T]
    rw [← NormedSpace.exp_nsmul, ← smul_assoc, hmul]
  rw [exactMomentOne_def, exactExpectation_def, thermalState_def, partitionFn_def, hpow]
  simp only [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, div_eq_inv_mul]
  rw [Matrix.trace_mul_comm]

/-- Layer-time form of exact two-insertion moment `G_2(k ε)` (`eq:exact_moment_form`). -/
theorem exactMomentTwo_eq_trace_pow (sys : TwoQubitSystem n) (h β : ℝ) (S : Finset (Fin n))
    {M k : ℕ} (hM : M ≠ 0) (hkM : k ≤ M) :
    let ε := β / M
    let T := NormedSpace.exp (-(ε : ℂ) • fieldHamiltonian sys h)
    exactMomentTwo sys h β S (k * ε) =
      (pauliZProd S * T ^ k * pauliZProd S * T ^ (M - k)).trace / (T ^ M).trace := by
  let : NormedAlgebra ℚ (QubitMat n) := TauCeti.normedAlgebraRatOfReal
  intro ε T
  have hM_pos : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM
  have hpowM : T ^ M = NormedSpace.exp (-(β : ℂ) • fieldHamiltonian sys h) := by
    have hmul : (M : ℕ) • -(ε : ℂ) = -(β : ℂ) := by
      rw [nsmul_eq_mul]
      simp only [ε, Complex.ofReal_div, Complex.ofReal_natCast]
      field_simp [hM_pos]
    dsimp only [T]
    rw [← NormedSpace.exp_nsmul, ← smul_assoc, hmul]
  have hpow_k : T ^ k = NormedSpace.exp (-((k * ε : ℝ) : ℂ) • fieldHamiltonian sys h) := by
    dsimp only [T]
    rw [← NormedSpace.exp_nsmul, ← smul_assoc, nsmul_eq_mul]
    congr 2; push_cast; ring
  have hpow_Mk : T ^ (M - k) =
      NormedSpace.exp (-((β - k * ε : ℝ) : ℂ) • fieldHamiltonian sys h) := by
    have hsub : (M - k : ℕ) • -(ε : ℂ) = -((β - k * ε : ℝ) : ℂ) := by
      rw [nsmul_eq_mul]
      simp only [ε, Nat.cast_sub hkM, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div,
        Complex.ofReal_natCast]
      field_simp [hM_pos]
    dsimp only [T]
    rw [← NormedSpace.exp_nsmul, ← smul_assoc, hsub]
  rw [exactMomentTwo_def, exactTwoPoint_eq_inv_trace, ← hpow_k, ← hpow_Mk,
    partitionFn_def, ← hpowM, div_eq_inv_mul]

end PartitionAndMomentTraces

end Papers.arxiv_2607_10765
