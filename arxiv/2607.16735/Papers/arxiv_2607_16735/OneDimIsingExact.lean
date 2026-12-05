module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mathieu Gaudreault, "Approximate
   thermodynamics of the two-dimensional Ising model in an external magnetic field",
   arXiv:2607.16735 (v1), https://arxiv.org/abs/2607.16735v1, DOI:
   https://doi.org/10.1088/1751-8121/adcd32. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_16735.IdealParamagnet
public import Papers.arxiv_2607_16735.PauliAlgebra
public import PaperLib.Analysis.SpecialFunctions.HyperbolicCotangent

import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Exact 1D Ising Transfer Matrix, Quaternion Diagonalization, and Thermodynamics

Exact transfer-matrix representation of the periodic 1D Ising chain in field $H$, quaternion
rotation frame and Clifford factorization, eigenvalue spectrum and thermodynamic limit of
`isingFreeEnergyPerSpin`, and exact thermodynamic functions ($\beta F$, $\mathcal{M}$, $\chi$,
$U$, $C$) with partial derivatives (`arXiv:2607.16735v1`, `manuscript_v6.0.tex`, Supplementary
Material, `lines 726–818`).

## Main declarations

- **Transfer & trace**: `transfer1D`, `transfer1D_apply`, `transfer1D_isHermitian`,
  `isingPartition_chainCouplingMatrix_eq_trace_pow`.
- **Quaternion & Clifford**: `secVarphi1D`, `cosVarphi1D`, `sinVarphi1D`, `varphi1D`, `tanhOmega1D`,
  `cothOmega1D`, `omega1D`, `transfer1DPlus`, `transfer1DMinus`, `transfer1DPlus_eq_transfer1D`,
  `pauliBoolY_mul_transfer1DPlus_mul_pauliBoolY`, `transfer1D*_eq_exp_*`, `clifford1D_anticommute`.
- **Eigenvalues & thermodynamics**: `eigenvalueMax1D`, `eigenvalueMin1D`,
  `abs_eigenvalueMin1D_lt_eigenvalueMax1D`, `transfer1D_trace_pow`,
  `isingPartition_chainCouplingMatrix_eq_eigenvalues`, `eigenvalueMax1D_eq_omega1D`,
  `tendsto_isingFreeEnergyPerSpin_chain`, `betaFreeEnergy1DExact`, `freeEnergy1DExact`,
  `mag1DExact`, `susc1DExact`, `internalEnergy1DExact`, `specHeat1DExact`, `hasDerivAt_*`.

## Source correspondence

`manuscript_v6.0.tex` (`lines 726–818`): `\label{eq:1d_transfer2}`,
`\label{eq:1d_transfer7}`–`\label{eq:1d_transfer4}`,
`\label{eq:free_1d}`–`\label{eq:c_1d}`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_16735

open ProbabilityTheory QuantumInformation Matrix Filter Finset
open scoped Matrix Topology

/-! ### 1D transfer matrix and exact partition trace -/

section TransferMatrix1D

/-- Exact 1D transfer matrix $\mathcal{T} = \cosh(\beta H)e^{\beta J}\mathds{1} +
e^{-\beta J}X + \sinh(\beta H)e^{\beta J}Z$. -/
noncomputable def transfer1D (β J H : ℝ) : Matrix Bool Bool ℂ :=
  ((Real.cosh (β * H) * Real.exp (β * J) : ℝ) : ℂ) • pauliBoolI +
    ((Real.exp (-(β * J)) : ℝ) : ℂ) • pauliBoolX +
    ((Real.sinh (β * H) * Real.exp (β * J) : ℝ) : ℂ) • pauliBoolZ
theorem transfer1D_def (β J H : ℝ) : transfer1D β J H =
    ((Real.cosh (β * H) * Real.exp (β * J) : ℝ) : ℂ) • pauliBoolI +
      ((Real.exp (-(β * J)) : ℝ) : ℂ) • pauliBoolX +
      ((Real.sinh (β * H) * Real.exp (β * J) : ℝ) : ℂ) • pauliBoolZ := rfl
/-- Entry formula for `transfer1D` in the `bitSpin` basis (`false ↦ +1`, `true ↦ -1`). -/
theorem transfer1D_apply (β J H : ℝ) (a b : Bool) : transfer1D β J H a b =
    (Real.exp (β * (J * (bitSpin a * bitSpin b) + H / 2 * (bitSpin a + bitSpin b))) : ℂ) := by
  cases a <;> cases b <;> simp only [transfer1D_def, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, pauliBoolI_false_false, pauliBoolI_false_true, pauliBoolI_true_false,
    pauliBoolI_true_true, pauliBoolX_false_false, pauliBoolX_false_true, pauliBoolX_true_false,
    pauliBoolX_true_true, pauliBoolZ_false_false, pauliBoolZ_false_true, pauliBoolZ_true_false,
    pauliBoolZ_true_true, bitSpin_false, bitSpin_true]
  · rw [mul_zero, add_zero, mul_one, mul_one, ← Complex.ofReal_add, ← add_mul,
      Real.cosh_add_sinh, ← Real.exp_add]; congr 2; ring
  · simp
  · simp
  · rw [mul_zero, add_zero, mul_one, mul_neg_one, ← sub_eq_add_neg, ← Complex.ofReal_sub,
      ← sub_mul, Real.cosh_sub_sinh, ← Real.exp_add]; congr 2; ring
/-- Entry formula for `transfer1D` at negated Boolean indices in terms of `isingSpin`. -/
theorem transfer1D_apply_not (β J H : ℝ) (a b : Bool) : transfer1D β J H (!a) (!b) =
    (Real.exp (β * (J * (isingSpin a * isingSpin b) +
      H / 2 * (isingSpin a + isingSpin b))) : ℂ) := by
  rw [transfer1D_apply, show bitSpin (!a) = isingSpin a by cases a <;> rfl,
    show bitSpin (!b) = isingSpin b by cases b <;> rfl]
/-- Hermiticity of the 1D transfer matrix $\mathcal{T}$. -/
theorem transfer1D_isHermitian (β J H : ℝ) : (transfer1D β J H).IsHermitian := by
  rw [transfer1D_def, Matrix.IsHermitian]; simp only [Matrix.conjTranspose_add,
    Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, pauliBoolI_conjTranspose,
    pauliBoolX_conjTranspose, pauliBoolZ_conjTranspose]
private abbrev bCons {m : ℕ} (a : Bool) (σ : Fin m → Bool) := Fin.cons (α := fun _ ↦ Bool) a σ
private abbrev bSnoc {m : ℕ} (σ : Fin m → Bool) (b : Bool) := Fin.snoc (α := fun _ ↦ Bool) σ b
private lemma matrix_pow_succ_apply (A : Matrix Bool Bool ℂ) (m : ℕ) : ∀ a b : Bool,
    (A ^ (m + 1)) a b =
      ∑ σ : Fin m → Bool, ∏ i : Fin (m + 1), A (bCons a σ i) (bSnoc σ b i) := by
  induction m with
  | zero =>
    intro a b; rw [pow_one, Fintype.sum_unique, Fin.prod_univ_one]
    dsimp only [bCons, bSnoc]; rw [Fin.cons_zero, ← Fin.last_zero, Fin.snoc_last]
  | succ m ih =>
    intro a b; rw [pow_succ, Matrix.mul_apply]; simp_rw [ih a _, Finset.sum_mul]
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv (Fin.snocEquiv (fun _ : Fin (m + 1) ↦ Bool)) _ _ fun p ↦ ?_
    dsimp only [Fin.snocEquiv, Equiv.coe_fn_mk]; rw [Fin.prod_univ_castSucc (n := m + 1)]
    refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun i _ ↦ ?_) (by simp [bCons, bSnoc])
    dsimp only [bCons, bSnoc]; rw [Fin.snoc_castSucc]; congr 1
    exact i.cases rfl fun j ↦ by rw [Fin.cons_succ, show j.succ.castSucc = j.castSucc.succ
      from rfl, Fin.cons_succ, Fin.snoc_castSucc]
private lemma matrix_trace_pow_eq_sum_prod (A : Matrix Bool Bool ℂ) (n : ℕ) [NeZero n] :
    (A ^ n).trace = ∑ ω : Fin n → Bool, ∏ i : Fin n, A (ω i) (ω (cyclicSucc n i)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  rw [show (A ^ (m + 1)).trace = ∑ p : Bool × (Fin m → Bool),
      ∏ i : Fin (m + 1), A (bCons p.1 p.2 i) (bSnoc p.2 p.1 i) by
    simp [Matrix.trace, Fintype.sum_prod_type, matrix_pow_succ_apply]]
  refine Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (m + 1) ↦ Bool)) _ _ fun p ↦
    Finset.prod_congr rfl fun i _ ↦ ?_
  dsimp only [Fin.consEquiv, Equiv.coe_fn_mk, bCons, bSnoc]; congr 1
  exact i.lastCases (by rw [show cyclicSucc (m + 1) (Fin.last m) = 0 by ext; simp,
      Fin.snoc_last, Fin.cons_zero]) fun j ↦ by
    rw [show cyclicSucc (m + 1) j.castSucc = j.succ by ext; simp, Fin.snoc_castSucc,
      Fin.cons_succ]
/-- **Exact 1D partition trace identity**: `isingPartition` on `chainCouplingMatrix n J` equals
$\mathrm{Tr}(\mathcal{T}^n)$. -/
theorem isingPartition_chainCouplingMatrix_eq_trace_pow (β J H : ℝ) (n : ℕ) [NeZero n] :
    (isingPartition β (chainCouplingMatrix n J) (fun _ ↦ H) : ℂ) =
      (transfer1D β J H ^ n).trace := by
  rw [matrix_trace_pow_eq_sum_prod, isingPartition_chainCouplingMatrix, Complex.ofReal_sum]
  refine Fintype.sum_equiv ⟨fun ω i ↦ !(ω i), fun ω i ↦ !(ω i),
    fun _ ↦ funext fun _ ↦ Bool.not_not _, fun _ ↦ funext fun _ ↦ Bool.not_not _⟩ _ _ fun ω ↦ ?_
  simp only [Equiv.coe_fn_mk, transfer1D_apply_not]
  rw [← Complex.ofReal_prod, ← Real.exp_sum, ising1DEnergy_def]
  congr 2; simp_rw [mul_sub, ← mul_assoc, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

end TransferMatrix1D

/-! ### Quaternion rotation frame and Clifford representation -/

section QuaternionClifford1D

/-- Hyperbolic normalization $\sec\varphi = \sqrt{1 + \sinh^2(\beta H)e^{4\beta J}}$. -/
noncomputable def secVarphi1D (β J H : ℝ) : ℝ := √(1 + Real.sinh (β * H) ^ 2 * Real.exp (4 * β * J))
theorem secVarphi1D_def (β J H : ℝ) :
    secVarphi1D β J H = √(1 + Real.sinh (β * H) ^ 2 * Real.exp (4 * β * J)) := rfl
theorem secVarphi1D_pos (β J H : ℝ) : 0 < secVarphi1D β J H := Real.sqrt_pos.mpr (by positivity)
private lemma secVarphi1D_sq (β J H : ℝ) :
    secVarphi1D β J H ^ 2 = 1 + Real.sinh (β * H) ^ 2 * Real.exp (4 * β * J) :=
  Real.sq_sqrt (by positivity)
private lemma exp_four_eq_sq (β J : ℝ) : Real.exp (4 * β * J) = Real.exp (2 * β * J) ^ 2 := by
  rw [← Real.exp_nat_mul]; congr 1; ring
/-- Rotated frame cosine $\cos\varphi = (\sec\varphi)^{-1}$. -/
noncomputable def cosVarphi1D (β J H : ℝ) : ℝ := 1 / secVarphi1D β J H
theorem cosVarphi1D_def (β J H : ℝ) : cosVarphi1D β J H = 1 / secVarphi1D β J H := rfl
theorem cosVarphi1D_pos (β J H : ℝ) : 0 < cosVarphi1D β J H := one_div_pos.mpr (secVarphi1D_pos ..)
/-- Rotated frame sine $\sin\varphi = \sinh(\beta H)e^{2\beta J}/\sec\varphi$. -/
noncomputable def sinVarphi1D (β J H : ℝ) : ℝ :=
  Real.sinh (β * H) * Real.exp (2 * β * J) / secVarphi1D β J H
theorem sinVarphi1D_def (β J H : ℝ) :
    sinVarphi1D β J H = Real.sinh (β * H) * Real.exp (2 * β * J) / secVarphi1D β J H := rfl
/-- Rotation angle $\varphi(\beta, J, H) = \arctan(\sinh(\beta H)e^{2\beta J})$. -/
noncomputable def varphi1D (β J H : ℝ) : ℝ := Real.arctan (Real.sinh (β * H) * Real.exp (2 * β * J))
theorem varphi1D_def (β J H : ℝ) :
    varphi1D β J H = Real.arctan (Real.sinh (β * H) * Real.exp (2 * β * J)) := rfl
private lemma sinh_mul_exp_sq (β J H : ℝ) : (Real.sinh (β * H) * Real.exp (2 * β * J)) ^ 2 =
    Real.sinh (β * H) ^ 2 * Real.exp (4 * β * J) := by rw [mul_pow, exp_four_eq_sq]
/-- Cosine, sine, tangent of `varphi1D`, and $\cos^2\varphi + \sin^2\varphi = 1$. -/
theorem cos_varphi1D (β J H : ℝ) : Real.cos (varphi1D β J H) = cosVarphi1D β J H := by
  rw [varphi1D_def, Real.cos_arctan, sinh_mul_exp_sq, cosVarphi1D_def, secVarphi1D_def]
theorem sin_varphi1D (β J H : ℝ) : Real.sin (varphi1D β J H) = sinVarphi1D β J H := by
  rw [varphi1D_def, Real.sin_arctan, sinh_mul_exp_sq, sinVarphi1D_def, secVarphi1D_def]
theorem tan_varphi1D (β J H : ℝ) : Real.tan (varphi1D β J H) =
    Real.sinh (β * H) * Real.exp (2 * β * J) := by rw [varphi1D_def, Real.tan_arctan]
theorem cosVarphi1D_sq_add_sinVarphi1D_sq (β J H : ℝ) :
    cosVarphi1D β J H ^ 2 + sinVarphi1D β J H ^ 2 = 1 := by
  rw [cosVarphi1D_def, sinVarphi1D_def, div_pow, div_pow, ← add_div,
    div_eq_one_iff_eq (pow_ne_zero 2 (secVarphi1D_pos β J H).ne'), secVarphi1D_sq,
    sinh_mul_exp_sq, one_pow]
private lemma cosVarphi1D_sq_eq (β J H : ℝ) : cosVarphi1D β J H ^ 2 = 1 - sinVarphi1D β J H ^ 2 :=
  by linarith [cosVarphi1D_sq_add_sinVarphi1D_sq β J H]
/-- Hyperbolic tangent $\tanh\omega = \sec\varphi / (\cosh(\beta H)e^{2\beta J})$. -/
noncomputable def tanhOmega1D (β J H : ℝ) : ℝ :=
  secVarphi1D β J H / (Real.cosh (β * H) * Real.exp (2 * β * J))
theorem tanhOmega1D_def (β J H : ℝ) :
    tanhOmega1D β J H = secVarphi1D β J H / (Real.cosh (β * H) * Real.exp (2 * β * J)) := rfl
/-- Hyperbolic cotangent $\coth\omega = (\cosh(\beta H)e^{2\beta J}) / \sec\varphi$. -/
noncomputable def cothOmega1D (β J H : ℝ) : ℝ :=
  (Real.cosh (β * H) * Real.exp (2 * β * J)) / secVarphi1D β J H
theorem cothOmega1D_def (β J H : ℝ) :
    cothOmega1D β J H = (Real.cosh (β * H) * Real.exp (2 * β * J)) / secVarphi1D β J H := rfl
theorem cothOmega1D_pos (β J H : ℝ) : 0 < cothOmega1D β J H :=
  div_pos (mul_pos (Real.cosh_pos _) (Real.exp_pos _)) (secVarphi1D_pos β J H)
theorem tanhOmega1D_eq_inv_cothOmega1D (β J H : ℝ) :
    tanhOmega1D β J H = (cothOmega1D β J H)⁻¹ := by rw [tanhOmega1D_def, cothOmega1D_def, inv_div]
/-- Hyperbolic rotation angle $\omega(\beta, J, H) = \mathrm{artanh}(\tanh\omega)$. -/
noncomputable def omega1D (β J H : ℝ) : ℝ := Real.artanh (tanhOmega1D β J H)
theorem omega1D_def (β J H : ℝ) : omega1D β J H = Real.artanh (tanhOmega1D β J H) := rfl
/-- Strict unit-interval bound $0 < \tanh\omega < 1$ whenever $0 < \beta J$. -/
theorem tanhOmega1D_mem_Ioo {β J : ℝ} (hβJ : 0 < β * J) (H : ℝ) :
    0 < tanhOmega1D β J H ∧ tanhOmega1D β J H < 1 := by
  have hden : 0 < Real.cosh (β * H) * Real.exp (2 * β * J) := by positivity
  refine ⟨div_pos (secVarphi1D_pos β J H) hden, (div_lt_one hden).mpr <|
    (sq_lt_sq₀ (secVarphi1D_pos β J H).le hden.le).mp ?_⟩
  rw [secVarphi1D_sq, mul_pow, ← exp_four_eq_sq]
  nlinarith [Real.cosh_sq_sub_sinh_sq (β * H),
    Real.one_lt_exp_iff.mpr (show 0 < 4 * β * J by linarith)]
/-- Evaluation $\tanh\omega$ and $\coth\omega$ at `omega1D` for $0 < \beta J$. -/
theorem tanh_omega1D {β J : ℝ} (hβJ : 0 < β * J) (H : ℝ) :
    Real.tanh (omega1D β J H) = tanhOmega1D β J H :=
  have ⟨_, h1⟩ := tanhOmega1D_mem_Ioo hβJ H; Real.tanh_artanh ⟨by linarith, h1⟩
theorem coth_omega1D {β J : ℝ} (hβJ : 0 < β * J) (H : ℝ) :
    Real.coth (omega1D β J H) = cothOmega1D β J H := by
  rw [Real.coth_eq_inv_tanh, tanh_omega1D hβJ H, tanhOmega1D_eq_inv_cothOmega1D, inv_inv]
/-- Rotated branch $\mathcal{T}_+ = \cosh(\beta H)e^{\beta J}(\mathds{1}+\tanh\omega\,X')$. -/
noncomputable def transfer1DPlus (β J H : ℝ) : Matrix Bool Bool ℂ :=
  ((Real.cosh (β * H) * Real.exp (β * J) : ℝ) : ℂ) •
    (pauliBoolI + (tanhOmega1D β J H : ℂ) • pauliRotX (varphi1D β J H))
theorem transfer1DPlus_def (β J H : ℝ) : transfer1DPlus β J H =
    ((Real.cosh (β * H) * Real.exp (β * J) : ℝ) : ℂ) •
      (pauliBoolI + (tanhOmega1D β J H : ℂ) • pauliRotX (varphi1D β J H)) := rfl
/-- Conjugate branch $\mathcal{T}_- = \cosh(\beta H)e^{\beta J}(\mathds{1}-\tanh\omega\,X')$. -/
noncomputable def transfer1DMinus (β J H : ℝ) : Matrix Bool Bool ℂ :=
  ((Real.cosh (β * H) * Real.exp (β * J) : ℝ) : ℂ) •
    (pauliBoolI - (tanhOmega1D β J H : ℂ) • pauliRotX (varphi1D β J H))
theorem transfer1DMinus_def (β J H : ℝ) : transfer1DMinus β J H =
    ((Real.cosh (β * H) * Real.exp (β * J) : ℝ) : ℂ) •
      (pauliBoolI - (tanhOmega1D β J H : ℂ) • pauliRotX (varphi1D β J H)) := rfl
/-- Equivalence $\mathcal{T}_+ = \mathcal{T}$ for all real $\beta, J, H$. -/
theorem transfer1DPlus_eq_transfer1D (β J H : ℝ) : transfer1DPlus β J H = transfer1D β J H := by
  have hc := (Real.cosh_pos (β * H)).ne'; have he := (Real.exp_pos (2 * β * J)).ne'
  have hs := (secVarphi1D_pos β J H).ne'
  rw [transfer1DPlus_def, transfer1D_def, pauliRotX_def, cos_varphi1D, sin_varphi1D]
  simp only [smul_add, smul_smul, ← add_assoc, ← Complex.ofReal_mul]; congr 1
  · congr 1; congr 2; rw [tanhOmega1D_def, cosVarphi1D_def,
      show -(β * J) = β * J - 2 * β * J by ring, Real.exp_sub]; field_simp [hc, he, hs]
  · congr 2; rw [tanhOmega1D_def, sinVarphi1D_def]; field_simp [hc, he, hs]
/-- Conjugation by $Y$ exchanges $\mathcal{T}_+$ and $\mathcal{T}_-$. -/
theorem pauliBoolY_mul_transfer1DPlus_mul_pauliBoolY (β J H : ℝ) :
    pauliBoolY * transfer1DPlus β J H * pauliBoolY = transfer1DMinus β J H := by
  rw [transfer1DPlus_def, transfer1DMinus_def, mul_smul_comm, smul_mul_assoc, mul_add, add_mul,
    pauliBoolI_def, mul_one, pauliBoolY_mul_self, mul_smul_comm, smul_mul_assoc,
    pauliBoolY_mul_pauliRotX_mul_pauliBoolY, smul_neg, ← sub_eq_add_neg]
/-- Hyperbolic matrix exponential factorization of $\mathcal{T}$ for `0 < β * J`. -/
theorem transfer1D_eq_exp_pauliRotX {β J : ℝ} (hβJ : 0 < β * J) (H : ℝ) : transfer1D β J H =
    ((Real.cosh (β * H) * Real.exp (β * J) / Real.cosh (omega1D β J H) : ℝ) : ℂ) •
      NormedSpace.exp ((omega1D β J H : ℂ) • pauliRotX (varphi1D β J H)) := by
  rw [← transfer1DPlus_eq_transfer1D, transfer1DPlus_def,
    matrix_exp_smul_of_sq_eq_one (pauliRotX_mul_self _), ← Complex.ofReal_cosh,
    ← Complex.ofReal_sinh]; simp only [smul_add, smul_smul, pauliBoolI_def, ← tanh_omega1D hβJ H,
    Real.tanh_eq_sinh_div_cosh, ← Complex.ofReal_mul]
  congr 1 <;> congr 2 <;> field_simp [(Real.cosh_pos _).ne']
/-- Hyperbolic matrix exponential factorization of $\mathcal{T}_-$ for `0 < β * J`. -/
theorem transfer1DMinus_eq_exp_pauliRotX {β J : ℝ} (hβJ : 0 < β * J) (H : ℝ) :
    transfer1DMinus β J H =
      ((Real.cosh (β * H) * Real.exp (β * J) / Real.cosh (omega1D β J H) : ℝ) : ℂ) •
        NormedSpace.exp (-(omega1D β J H : ℂ) • pauliRotX (varphi1D β J H)) := by
  rw [transfer1DMinus_def, matrix_exp_smul_of_sq_eq_one (pauliRotX_mul_self _), Complex.cosh_neg,
    Complex.sinh_neg, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh, neg_smul, ← sub_eq_add_neg]
  simp only [smul_sub, smul_smul, pauliBoolI_def, ← tanh_omega1D hβJ H, Real.tanh_eq_sinh_div_cosh,
    ← Complex.ofReal_mul]; congr 1 <;> congr 2 <;> field_simp [(Real.cosh_pos _).ne']
/-- Clifford generator identity $-i Y Z' = X'$. -/
theorem neg_I_smul_pauliBoolY_mul_pauliRotZ (φ : ℝ) :
    -Complex.I • (pauliBoolY * pauliRotZ φ) = pauliRotX φ := by
  rw [pauliBoolY_mul_pauliRotZ, smul_smul]; norm_num
/-- Clifford anticommutation $\Gamma_p\Gamma_q + \Gamma_q\Gamma_p = 2\delta_{pq}\mathds{1}$ for
$\Gamma_1 = Z'$, $\Gamma_2 = Y$. -/
theorem clifford1D_anticommute (φ : ℝ) (p q : Fin 2) :
    let Γ : Fin 2 → Matrix Bool Bool ℂ := ![pauliRotZ φ, pauliBoolY]
    Γ p * Γ q + Γ q * Γ p = if p = q then (2 : ℂ) • 1 else 0 := by
  have hYZ : pauliBoolY * pauliRotZ φ + pauliRotZ φ * pauliBoolY = 0 := by rw [add_comm]; simp
  fin_cases p <;> fin_cases q <;> simp [hYZ, two_smul]
/-- Spin-representative Clifford factorizations of $\mathcal{T}$ and $\mathcal{T}_-$. -/
theorem transfer1D_eq_exp_clifford {β J : ℝ} (hβJ : 0 < β * J) (H : ℝ) : transfer1D β J H =
    ((Real.cosh (β * H) * Real.exp (β * J) / Real.cosh (omega1D β J H) : ℝ) : ℂ) •
      NormedSpace.exp ((-Complex.I * (omega1D β J H : ℂ)) •
        (pauliBoolY * pauliRotZ (varphi1D β J H))) := by
  rw [transfer1D_eq_exp_pauliRotX hβJ H, ← neg_I_smul_pauliBoolY_mul_pauliRotZ (varphi1D β J H),
    smul_smul]; congr 3; ring
theorem transfer1DMinus_eq_exp_clifford {β J : ℝ} (hβJ : 0 < β * J) (H : ℝ) :
    transfer1DMinus β J H =
      ((Real.cosh (β * H) * Real.exp (β * J) / Real.cosh (omega1D β J H) : ℝ) : ℂ) •
        NormedSpace.exp ((Complex.I * (omega1D β J H : ℂ)) •
          (pauliBoolY * pauliRotZ (varphi1D β J H))) := by
  rw [transfer1DMinus_eq_exp_pauliRotX hβJ H,
    ← neg_I_smul_pauliBoolY_mul_pauliRotZ (varphi1D β J H), smul_smul]; congr 3; ring

end QuaternionClifford1D

/-! ### Eigenvalues and thermodynamic limit -/

section Eigenvalues1D

/-- Largest eigenvalue $\lambda_{\max}$ of $\mathcal{T}$. -/
noncomputable def eigenvalueMax1D (β J H : ℝ) : ℝ := Real.exp (β * J) * Real.cosh (β * H) +
  √(Real.exp (2 * β * J) * Real.sinh (β * H) ^ 2 + Real.exp (-2 * β * J))
theorem eigenvalueMax1D_def (β J H : ℝ) : eigenvalueMax1D β J H =
    Real.exp (β * J) * Real.cosh (β * H) +
      √(Real.exp (2 * β * J) * Real.sinh (β * H) ^ 2 + Real.exp (-2 * β * J)) := rfl
/-- Smaller eigenvalue $\lambda_{\min}$ of $\mathcal{T}$. -/
noncomputable def eigenvalueMin1D (β J H : ℝ) : ℝ := Real.exp (β * J) * Real.cosh (β * H) -
  √(Real.exp (2 * β * J) * Real.sinh (β * H) ^ 2 + Real.exp (-2 * β * J))
theorem eigenvalueMin1D_def (β J H : ℝ) : eigenvalueMin1D β J H =
    Real.exp (β * J) * Real.cosh (β * H) -
      √(Real.exp (2 * β * J) * Real.sinh (β * H) ^ 2 + Real.exp (-2 * β * J)) := rfl
private lemma sqrt_disc_eq_exp_neg_mul_secVarphi1D (β J H : ℝ) :
    √(Real.exp (2 * β * J) * Real.sinh (β * H) ^ 2 + Real.exp (-2 * β * J)) =
      Real.exp (-(β * J)) * secVarphi1D β J H := by
  rw [secVarphi1D_def, ← Real.sqrt_sq (Real.exp_pos (-(β * J))).le, ← Real.sqrt_mul (sq_nonneg _),
    ← Real.exp_nat_mul, add_comm 1, mul_add, mul_one, ← mul_assoc,
    mul_right_comm _ (Real.sinh (β * H) ^ 2), ← Real.exp_add]
  congr 1; refine congrArg₂ (· + ·) (by congr 2; push_cast; ring) (by congr 1; push_cast; ring)
theorem eigenvalueMax1D_pos (β J H : ℝ) : 0 < eigenvalueMax1D β J H := by
  rw [eigenvalueMax1D_def, sqrt_disc_eq_exp_neg_mul_secVarphi1D]
  exact add_pos (by positivity) (mul_pos (Real.exp_pos _) (secVarphi1D_pos β J H))
/-- Strict spectral gap $|\lambda_{\min}| < \lambda_{\max}$. -/
theorem abs_eigenvalueMin1D_lt_eigenvalueMax1D (β J H : ℝ) :
    |eigenvalueMin1D β J H| < eigenvalueMax1D β J H := by
  have h1 : 0 < Real.exp (β * J) * Real.cosh (β * H) := by positivity
  have h2 := mul_pos (Real.exp_pos (-(β * J))) (secVarphi1D_pos β J H)
  rw [eigenvalueMax1D_def, eigenvalueMin1D_def, sqrt_disc_eq_exp_neg_mul_secVarphi1D]
  exact abs_lt.mpr ⟨by linarith, by linarith⟩
private lemma pow_lin_comb_involution (X : Matrix Bool Bool ℂ) (hXsq : X * X = 1) (a b : ℝ) :
    ∀ k : ℕ, ((((a + b) / 2 : ℝ) : ℂ) • (1 : Matrix Bool Bool ℂ) +
        (((a - b) / 2 : ℝ) : ℂ) • X) ^ k =
      ((((a ^ k + b ^ k) / 2 : ℝ) : ℂ) • 1 + (((a ^ k - b ^ k) / 2 : ℝ) : ℂ) • X)
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ, pow_lin_comb_involution X hXsq a b k, add_mul, mul_add, mul_add]
    simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hXsq, smul_smul]
    ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; push_cast; ring
/-- Exact trace formula $\mathrm{Tr}(\mathcal{T}^n) = \lambda_{\max}^n + \lambda_{\min}^n$. -/
theorem transfer1D_trace_pow (β J H : ℝ) (n : ℕ) : (transfer1D β J H ^ n).trace =
    ((eigenvalueMax1D β J H ^ n + eigenvalueMin1D β J H ^ n : ℝ) : ℂ) := by
  let X' := pauliRotX (varphi1D β J H)
  rw [show transfer1D β J H =
      (((eigenvalueMax1D β J H + eigenvalueMin1D β J H) / 2 : ℝ) : ℂ) • (1 : Matrix Bool Bool ℂ) +
        (((eigenvalueMax1D β J H - eigenvalueMin1D β J H) / 2 : ℝ) : ℂ) • X' by
      rw [← transfer1DPlus_eq_transfer1D, transfer1DPlus_def, pauliBoolI_def, smul_add, smul_smul,
        eigenvalueMax1D_def, eigenvalueMin1D_def, sqrt_disc_eq_exp_neg_mul_secVarphi1D]
      congr 1; · congr 1; norm_cast; ring
      · congr 1; norm_cast; rw [tanhOmega1D_def, show -(β * J) = β * J - 2 * β * J by ring,
          Real.exp_sub]; field_simp [(Real.cosh_pos _).ne', (Real.exp_pos _).ne']; ring,
    pow_lin_comb_involution X' (pauliRotX_mul_self _), Matrix.trace_add, Matrix.trace_smul,
    Matrix.trace_smul, Matrix.trace_one, Fintype.card_bool,
    show X'.trace = 0 by simp [X', pauliRotX_def]]
  simp only [smul_eq_mul, mul_zero, add_zero]; push_cast; ring
/-- Finite-chain partition function in terms of $\lambda_{\max}^n + \lambda_{\min}^n$. -/
theorem isingPartition_chainCouplingMatrix_eq_eigenvalues (β J H : ℝ) (n : ℕ) [NeZero n] :
    isingPartition β (chainCouplingMatrix n J) (fun _ ↦ H) =
      eigenvalueMax1D β J H ^ n + eigenvalueMin1D β J H ^ n := Complex.ofReal_inj.mp
  ((isingPartition_chainCouplingMatrix_eq_trace_pow β J H n).trans (transfer1D_trace_pow β J H n))
/-- Spin-representative eigenvalue $\lambda_{\max}$ in terms of $\omega$ for `0 < β * J`. -/
theorem eigenvalueMax1D_eq_omega1D {β J : ℝ} (hβJ : 0 < β * J) (H : ℝ) :
    eigenvalueMax1D β J H = Real.cosh (β * H) * Real.exp (β * J) / Real.cosh (omega1D β J H) *
      Real.exp (omega1D β J H) := by
  rw [← Real.cosh_add_sinh (omega1D β J H), div_mul_eq_mul_div, mul_div_assoc,
    show (Real.cosh (omega1D β J H) + Real.sinh (omega1D β J H)) / Real.cosh (omega1D β J H) =
      1 + Real.tanh (omega1D β J H) by
      rw [Real.tanh_eq_sinh_div_cosh]; field_simp [(Real.cosh_pos _).ne'],
    tanh_omega1D hβJ H, tanhOmega1D_def, eigenvalueMax1D_def, sqrt_disc_eq_exp_neg_mul_secVarphi1D,
    show -(β * J) = β * J - 2 * β * J by ring, Real.exp_sub]
  field_simp [(Real.cosh_pos _).ne', (Real.exp_pos _).ne']
/-- **1D Ising thermodynamic limit**: for `β ≠ 0`, `isingFreeEnergyPerSpin` converges to
$-(\ln\lambda_{\max}) / \beta$ as $n \to \infty$. -/
theorem tendsto_isingFreeEnergyPerSpin_chain {β : ℝ} (hβ : β ≠ 0) (J H : ℝ) : Tendsto
    (fun n : ℕ ↦ isingFreeEnergyPerSpin (Fin (n + 1)) β (chainCouplingMatrix (n + 1) J) H)
    atTop (𝓝 (-Real.log (eigenvalueMax1D β J H) / β)) := by
  let M := eigenvalueMax1D β J H; let m := eigenvalueMin1D β J H
  have hM := eigenvalueMax1D_pos β J H
  have hr : |m / M| < 1 := by
    rw [abs_div, abs_of_pos hM, div_lt_one hM]; exact abs_eigenvalueMin1D_lt_eigenvalueMax1D ..
  have h1 : Tendsto (fun n : ℕ ↦ Real.log (1 + (m / M) ^ (n + 1))) atTop (𝓝 0) := by
    simpa [Function.comp_def, Real.log_one] using (Real.continuousAt_log one_ne_zero).tendsto.comp
      (by simpa using ((tendsto_pow_atTop_nhds_zero_iff.mpr hr).comp
            (tendsto_add_atTop_nat 1)).const_add (1 : ℝ))
  have hdiv : Tendsto (fun n : ℕ ↦ Real.log (1 + (m / M) ^ (n + 1)) / (β * (n + 1 : ℝ)))
      atTop (𝓝 0) := by
    simpa [div_eq_mul_inv, mul_inv, mul_comm, mul_left_comm, mul_assoc] using
      (h1.div_atTop ((tendsto_natCast_atTop_atTop (R := ℝ)).comp
        (tendsto_add_atTop_nat 1))).mul_const β⁻¹
  rw [← sub_zero (-Real.log M / β)]
  refine ((tendsto_const_nhds (x := -Real.log M / β)).sub hdiv).congr fun n ↦ ?_
  have hpow := (pow_pos hM (n + 1)).ne'
  have hfac : 0 < 1 + (m / M) ^ (n + 1) := by
    linarith [(abs_lt.mp (abs_pow (m / M) (n + 1) ▸
      pow_lt_one₀ (abs_nonneg _) hr n.succ_ne_zero)).1]
  rw [isingFreeEnergyPerSpin_def, Fintype.card_fin, isingPressure_def,
    isingPartition_chainCouplingMatrix_eq_eigenvalues,
    ← show M ^ (n + 1) * (1 + (m / M) ^ (n + 1)) = M ^ (n + 1) + m ^ (n + 1) by
      rw [div_pow, mul_add, mul_one, mul_div_cancel₀ _ hpow],
    Real.log_mul hpow hfac.ne', Real.log_pow]
  push_cast; field_simp [hβ, show (n : ℝ) + 1 ≠ 0 by positivity]; ring

end Eigenvalues1D

/-! ### Exact 1D thermodynamic functions and derivatives -/

section ExactThermodynamics1D

/-- Exact dimensionless 1D free energy $\beta F = \beta J + \ln\cos\varphi - \ln(\coth\omega+1)$. -/
noncomputable def betaFreeEnergy1DExact (β J H : ℝ) : ℝ :=
  β * J + Real.log (cosVarphi1D β J H) - Real.log (cothOmega1D β J H + 1)
theorem betaFreeEnergy1DExact_def (β J H : ℝ) : betaFreeEnergy1DExact β J H =
    β * J + Real.log (cosVarphi1D β J H) - Real.log (cothOmega1D β J H + 1) := rfl
/-- Exact 1D Ising Helmholtz free energy per spin $F = (\beta F) / \beta$. -/
noncomputable def freeEnergy1DExact (β J H : ℝ) : ℝ := betaFreeEnergy1DExact β J H / β
theorem freeEnergy1DExact_def (β J H : ℝ) :
    freeEnergy1DExact β J H = betaFreeEnergy1DExact β J H / β := rfl
/-- Exact 1D Ising magnetization per spin $\mathcal{M} = \sin\varphi$. -/
noncomputable def mag1DExact (β J H : ℝ) : ℝ := sinVarphi1D β J H
theorem mag1DExact_def (β J H : ℝ) : mag1DExact β J H = sinVarphi1D β J H := rfl
/-- Exact 1D Ising susceptibility per spin $\chi = \beta \cos^2\varphi \coth\omega$. -/
noncomputable def susc1DExact (β J H : ℝ) : ℝ := β * cosVarphi1D β J H ^ 2 * cothOmega1D β J H
theorem susc1DExact_def (β J H : ℝ) :
    susc1DExact β J H = β * cosVarphi1D β J H ^ 2 * cothOmega1D β J H := rfl
/-- Exact 1D internal energy $U$. -/
noncomputable def internalEnergy1DExact (β J H : ℝ) : ℝ :=
  J * ((cosVarphi1D β J H ^ 2 - sinVarphi1D β J H ^ 2 - cothOmega1D β J H) /
    (1 + cothOmega1D β J H)) - H * mag1DExact β J H
theorem internalEnergy1DExact_def (β J H : ℝ) : internalEnergy1DExact β J H =
    J * ((cosVarphi1D β J H ^ 2 - sinVarphi1D β J H ^ 2 - cothOmega1D β J H) /
      (1 + cothOmega1D β J H)) - H * mag1DExact β J H := rfl
/-- Exact 1D Ising specific heat per spin $C(\beta, J, H)$. -/
noncomputable def specHeat1DExact (β J H : ℝ) : ℝ :=
  4 * β ^ 2 * cosVarphi1D β J H ^ 2 * cothOmega1D β J H *
    (J ^ 2 * (1 + sinVarphi1D β J H ^ 2 * (1 + 2 * tanhOmega1D β J H)) /
        (1 + cothOmega1D β J H) ^ 2 +
      J * H * sinVarphi1D β J H / cothOmega1D β J H + H ^ 2 / 4)
theorem specHeat1DExact_def (β J H : ℝ) : specHeat1DExact β J H =
    4 * β ^ 2 * cosVarphi1D β J H ^ 2 * cothOmega1D β J H *
      (J ^ 2 * (1 + sinVarphi1D β J H ^ 2 * (1 + 2 * tanhOmega1D β J H)) /
          (1 + cothOmega1D β J H) ^ 2 +
        J * H * sinVarphi1D β J H / cothOmega1D β J H + H ^ 2 / 4) := rfl
/-- Exact identity $\beta F = -\ln \lambda_{\max}$ valid for all real `β, J, H`. -/
theorem betaFreeEnergy1DExact_eq_neg_log_eigenvalueMax1D (β J H : ℝ) :
    betaFreeEnergy1DExact β J H = -Real.log (eigenvalueMax1D β J H) := by
  have hs := (secVarphi1D_pos β J H).ne'
  have hsum : 0 < Real.cosh (β * H) * Real.exp (2 * β * J) + secVarphi1D β J H :=
    add_pos (mul_pos (Real.cosh_pos _) (Real.exp_pos _)) (secVarphi1D_pos β J H)
  rw [betaFreeEnergy1DExact_def, cosVarphi1D_def, cothOmega1D_def, one_div, Real.log_inv,
    div_add_one hs, Real.log_div hsum.ne' hs, show eigenvalueMax1D β J H = Real.exp (-(β * J)) *
      (Real.cosh (β * H) * Real.exp (2 * β * J) + secVarphi1D β J H) by
      rw [eigenvalueMax1D_def, sqrt_disc_eq_exp_neg_mul_secVarphi1D, mul_add, ← mul_assoc,
        mul_right_comm (Real.exp (-(β * J))), ← Real.exp_add]; ring_nf,
    Real.log_mul (Real.exp_pos _).ne' hsum.ne', Real.log_exp]; ring
/-- Thermodynamic-limit free energy convergence to `freeEnergy1DExact` for $\beta \ne 0$. -/
theorem tendsto_isingFreeEnergyPerSpin_chain_eq_freeEnergy1DExact {β : ℝ} (hβ : β ≠ 0) (J H : ℝ) :
    Tendsto (fun n : ℕ ↦ isingFreeEnergyPerSpin (Fin (n + 1)) β (chainCouplingMatrix (n + 1) J) H)
      atTop (𝓝 (freeEnergy1DExact β J H)) := by
  simpa [freeEnergy1DExact_def, betaFreeEnergy1DExact_eq_neg_log_eigenvalueMax1D] using
    tendsto_isingFreeEnergyPerSpin_chain hβ J H
/-- Angle-form representation of `betaFreeEnergy1DExact` for `0 < β * J`. -/
theorem betaFreeEnergy1DExact_eq_omega1D {β J : ℝ} (hβJ : 0 < β * J) (H : ℝ) :
    betaFreeEnergy1DExact β J H = β * J + Real.log (Real.cos (varphi1D β J H)) -
      Real.log (Real.coth (omega1D β J H) + 1) := by
  rw [betaFreeEnergy1DExact_def, cos_varphi1D, coth_omega1D hβJ H]
/-- Angle-form representation of `susc1DExact` for `0 < β * J`. -/
theorem susc1DExact_eq_omega1D {β J : ℝ} (hβJ : 0 < β * J) (H : ℝ) :
    susc1DExact β J H = β * Real.cos (varphi1D β J H) ^ 2 * Real.coth (omega1D β J H) := by
  rw [susc1DExact_def, cos_varphi1D, coth_omega1D hβJ H]
/-- Angle-form representation of `internalEnergy1DExact` for `0 < β * J`. -/
theorem internalEnergy1DExact_eq_omega1D {β J : ℝ} (hβJ : 0 < β * J) (H : ℝ) :
    internalEnergy1DExact β J H = J * ((Real.cos (2 * varphi1D β J H) -
      Real.coth (omega1D β J H)) / (1 + Real.coth (omega1D β J H))) - H * mag1DExact β J H := by
  rw [internalEnergy1DExact_def, Real.cos_two_mul', cos_varphi1D, sin_varphi1D, coth_omega1D hβJ H]
/-- Angle-form representation of `specHeat1DExact` for `0 < β * J`. -/
theorem specHeat1DExact_eq_omega1D {β J : ℝ} (hβJ : 0 < β * J) (H : ℝ) : specHeat1DExact β J H =
    4 * β ^ 2 * Real.cos (varphi1D β J H) ^ 2 * Real.coth (omega1D β J H) *
      (J ^ 2 * (1 + Real.sin (varphi1D β J H) ^ 2 * (1 + 2 * Real.tanh (omega1D β J H))) /
          (1 + Real.coth (omega1D β J H)) ^ 2 +
        J * H * Real.sin (varphi1D β J H) / Real.coth (omega1D β J H) + H ^ 2 / 4) := by
  rw [specHeat1DExact_def, cos_varphi1D, sin_varphi1D, coth_omega1D hβJ H, tanh_omega1D hβJ H]
private lemma betaFreeEnergy1DExact_eq_log_secVarphi1D (β J H : ℝ) : betaFreeEnergy1DExact β J H =
    β * J - Real.log (secVarphi1D β J H) - Real.log (cothOmega1D β J H + 1) := by
  rw [betaFreeEnergy1DExact_def, cosVarphi1D_def, one_div, Real.log_inv]; ring
private lemma hasDerivAt_sq {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun t ↦ f t ^ 2) (2 * f x * f') x := (hf.pow 2).congr_deriv (by push_cast; ring)
private lemma hasDerivAt_exp_c_mul (c J b : ℝ) :
    HasDerivAt (fun t ↦ Real.exp (c * t * J)) (c * J * Real.exp (c * b * J)) b :=
  (((hasDerivAt_id' b).const_mul c).mul_const J).exp.congr_deriv (by ring)
private lemma sinh_mul_exp_eq (β J H : ℝ) :
    Real.sinh (β * H) * Real.exp (2 * β * J) = secVarphi1D β J H * sinVarphi1D β J H := by
  rw [sinVarphi1D_def, mul_div_cancel₀ _ (secVarphi1D_pos β J H).ne']
private lemma cosh_mul_exp_eq (β J H : ℝ) :
    Real.cosh (β * H) * Real.exp (2 * β * J) = secVarphi1D β J H * cothOmega1D β J H := by
  rw [cothOmega1D_def, mul_div_cancel₀ _ (secVarphi1D_pos β J H).ne']
private lemma hasDerivAt_secVarphi1D_field (β J H : ℝ) : HasDerivAt (fun h ↦ secVarphi1D β J h)
    (secVarphi1D β J H * (β * sinVarphi1D β J H * cothOmega1D β J H)) H := by
  have hs := (secVarphi1D_pos β J H).ne'; simp_rw [secVarphi1D_def]
  refine (HasDerivAt.sqrt (((hasDerivAt_sq ((hasDerivAt_id' H).const_mul β).sinh).mul_const
    (Real.exp (4 * β * J))).const_add 1) (by positivity)).congr_deriv ?_
  rw [← secVarphi1D_def, sinVarphi1D_def, cothOmega1D_def]; field_simp [hs]
  rw [show β * 4 * J = 4 * β * J by ring, exp_four_eq_sq]
private lemma hasDerivAt_cothOmega1D_field (β J H : ℝ) : HasDerivAt (fun h ↦ cothOmega1D β J h)
    (β * sinVarphi1D β J H * (1 - cothOmega1D β J H ^ 2)) H := by
  have hs := (secVarphi1D_pos β J H).ne'; simp_rw [cothOmega1D_def]
  refine (((((hasDerivAt_id' H).const_mul β).cosh.mul_const (Real.exp (2 * β * J))).div
    (hasDerivAt_secVarphi1D_field β J H) hs)).congr_deriv ?_
  rw [mul_one, mul_right_comm _ β, cosh_mul_exp_eq, sinh_mul_exp_eq]; field_simp [hs]
/-- Field derivative of dimensionless free energy $\partial_H(\beta F) = -\beta\mathcal{M}$. -/
theorem hasDerivAt_betaFreeEnergy1DExact_field (β J H : ℝ) :
    HasDerivAt (fun h ↦ betaFreeEnergy1DExact β J h) (-β * mag1DExact β J H) H := by
  have hs := (secVarphi1D_pos β J H).ne'
  have h1c : cothOmega1D β J H + 1 ≠ 0 := by linarith [cothOmega1D_pos β J H]
  simp_rw [betaFreeEnergy1DExact_eq_log_secVarphi1D]
  refine ((((hasDerivAt_secVarphi1D_field β J H).log hs).const_sub (β * J)).sub
    (((hasDerivAt_cothOmega1D_field β J H).add_const 1).log h1c)).congr_deriv ?_
  rw [mul_div_cancel_left₀ _ hs, mag1DExact_def]; field_simp [h1c]; ring
/-- Field derivative of exact free energy: $\partial_H F = -\mathcal{M}$ for $\beta \ne 0$. -/
theorem hasDerivAt_freeEnergy1DExact_field {β : ℝ} (hβ : β ≠ 0) (J H : ℝ) :
    HasDerivAt (fun h ↦ freeEnergy1DExact β J h) (-mag1DExact β J H) H :=
  ((hasDerivAt_betaFreeEnergy1DExact_field β J H).div_const β).congr_deriv (by field_simp [hβ])
/-- Field derivative of exact magnetization: $\partial_H \mathcal{M} = \chi$. -/
theorem hasDerivAt_mag1DExact_field (β J H : ℝ) :
    HasDerivAt (fun h ↦ mag1DExact β J h) (susc1DExact β J H) H := by
  have hs := (secVarphi1D_pos β J H).ne'; simp_rw [mag1DExact_def, sinVarphi1D_def]
  refine (((((hasDerivAt_id' H).const_mul β).sinh.mul_const (Real.exp (2 * β * J))).div
    (hasDerivAt_secVarphi1D_field β J H) hs)).congr_deriv ?_
  rw [mul_one, mul_right_comm _ β, cosh_mul_exp_eq, sinh_mul_exp_eq, susc1DExact_def]
  field_simp [hs]; rw [cosVarphi1D_sq_eq]
private lemma hasDerivAt_secVarphi1D_beta (β J H : ℝ) : HasDerivAt (fun b ↦ secVarphi1D b J H)
    (secVarphi1D β J H * (H * sinVarphi1D β J H * cothOmega1D β J H +
      2 * J * sinVarphi1D β J H ^ 2)) β := by
  have hs := (secVarphi1D_pos β J H).ne'; simp_rw [secVarphi1D_def]
  refine (HasDerivAt.sqrt (((hasDerivAt_sq ((hasDerivAt_id' β).mul_const H).sinh).fun_mul
    (hasDerivAt_exp_c_mul 4 J β)).const_add 1) (by positivity)).congr_deriv ?_
  rw [← secVarphi1D_def, sinVarphi1D_def, cothOmega1D_def]; field_simp [hs]
  rw [show β * 4 * J = 4 * β * J by ring, exp_four_eq_sq]; ring
private lemma hasDerivAt_sinVarphi1D_beta (β J H : ℝ) : HasDerivAt (fun b ↦ sinVarphi1D b J H)
    (cosVarphi1D β J H ^ 2 * (2 * J * sinVarphi1D β J H + H * cothOmega1D β J H)) β := by
  have hs := (secVarphi1D_pos β J H).ne'; simp_rw [sinVarphi1D_def]
  refine ((((hasDerivAt_id' β).mul_const H).sinh.fun_mul (hasDerivAt_exp_c_mul 2 J β)).div
    (hasDerivAt_secVarphi1D_beta β J H) hs).congr_deriv ?_
  rw [one_mul, mul_right_comm _ H, mul_left_comm _ (2 * J), cosh_mul_exp_eq, sinh_mul_exp_eq]
  field_simp [hs]; rw [cosVarphi1D_sq_eq]; ring
private lemma hasDerivAt_cothOmega1D_beta (β J H : ℝ) : HasDerivAt (fun b ↦ cothOmega1D b J H)
    (2 * J * cosVarphi1D β J H ^ 2 * cothOmega1D β J H +
      H * sinVarphi1D β J H * (1 - cothOmega1D β J H ^ 2)) β := by
  have hs := (secVarphi1D_pos β J H).ne'; simp_rw [cothOmega1D_def]
  refine ((((hasDerivAt_id' β).mul_const H).cosh.fun_mul (hasDerivAt_exp_c_mul 2 J β)).div
    (hasDerivAt_secVarphi1D_beta β J H) hs).congr_deriv ?_
  rw [one_mul, mul_right_comm _ H, mul_left_comm _ (2 * J), cosh_mul_exp_eq, sinh_mul_exp_eq]
  field_simp [hs]; rw [cosVarphi1D_sq_eq]; ring
/-- Inverse-temperature derivative of exact free energy: $\partial_\beta(\beta F) = U$. -/
theorem hasDerivAt_betaFreeEnergy1DExact_beta (β J H : ℝ) :
    HasDerivAt (fun b ↦ betaFreeEnergy1DExact b J H) (internalEnergy1DExact β J H) β := by
  have hs := (secVarphi1D_pos β J H).ne'
  have h1c : cothOmega1D β J H + 1 ≠ 0 := by linarith [cothOmega1D_pos β J H]
  simp_rw [betaFreeEnergy1DExact_eq_log_secVarphi1D]
  refine ((((hasDerivAt_id' β).mul_const J).sub ((hasDerivAt_secVarphi1D_beta β J H).log hs)).sub
    (((hasDerivAt_cothOmega1D_beta β J H).add_const 1).log h1c)).congr_deriv ?_
  rw [mul_div_cancel_left₀ _ hs, internalEnergy1DExact_def, mag1DExact_def,
    add_comm 1 (cothOmega1D β J H)]; field_simp [h1c]; rw [cosVarphi1D_sq_eq]; ring
/-- Inverse-temperature derivative of exact internal energy for $\beta \ne 0$:
$\partial_\beta U = -C(\beta, J, H) / \beta^2$. -/
theorem hasDerivAt_internalEnergy1DExact_beta {β : ℝ} (hβ : β ≠ 0) (J H : ℝ) :
    HasDerivAt (fun b ↦ internalEnergy1DExact b J H) (-specHeat1DExact β J H / β ^ 2) β := by
  have hcoth := (cothOmega1D_pos β J H).ne'
  have h1c : ∀ x, 1 + cothOmega1D x J H ≠ 0 := fun x ↦ by linarith [cothOmega1D_pos x J H]
  have hs := hasDerivAt_sinVarphi1D_beta β J H; have hk := hasDerivAt_cothOmega1D_beta β J H
  rw [show (fun b ↦ internalEnergy1DExact b J H) = fun b ↦ -J + 2 * J *
      ((1 - sinVarphi1D b J H ^ 2) / (1 + cothOmega1D b J H)) - H * sinVarphi1D b J H by
    funext b; rw [internalEnergy1DExact_def, mag1DExact_def, cosVarphi1D_sq_eq]
    field_simp [h1c b]; ring]
  refine ((((((hasDerivAt_sq hs).const_sub 1).div (hk.const_add 1) (h1c β)).const_mul
    (2 * J)).const_add (-J)).sub (hs.const_mul H)).congr_deriv ?_
  rw [specHeat1DExact_def, tanhOmega1D_eq_inv_cothOmega1D, cosVarphi1D_sq_eq]
  field_simp [hβ, h1c β, hcoth]; ring

end ExactThermodynamics1D

end Papers.arxiv_2607_16735
