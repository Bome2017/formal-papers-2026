module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Fring, Marta Reboiro, "Bounded
   Dyson maps and cavity-driven transitions in a time-dependent non-Hermitian spin-boson model",
   arXiv:2605.20019 (v2), https://arxiv.org/abs/2605.20019v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_20019.Defs
public import Papers.arxiv_2605_20019.SqueezeDilation
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # Time-Dependent Dyson Map, Dyson Equation, Metric, and Polar Decomposition
Formalizes Section 2 (`MovingBoundRev.tex` §2.1–2.2) under standard Lean axioms: Schütte–Da
Providência Hamiltonian `H(t)`, spin/boson scaling, boundedness criteria, time-dependent Dyson
equation, `IsHermCond`, physical metric and time-dependent quasi-Hermiticity, polar
decomposition `η_κ = U Ω`, and the parametric cavity drive term.
-/

public section
namespace Papers.arxiv_2605_20019
open MeasureTheory Module
open scoped InnerProductSpace SchwartzMap TensorProduct ENNReal Topology

/-! ## 1. Non-Hermitian Schütte–Da Providência Hamiltonian -/
section SchutteHamiltonian
variable {Hs : Type*} [NormedAddCommGroup Hs] [InnerProductSpace ℂ Hs]

/-- Non-Hermitian Schütte–Da Providência Hamiltonian `H(t)` on `SpinBosonSchwartz Hs`. -/
noncomputable def schutteHam (R : Su2SpinOp Hs) (ωf ωb α β : ℂ) :
    SpinBosonSchwartz Hs →ₗ[ℂ] SpinBosonSchwartz Hs :=
  ωf • sbOp R.s0 (.id ℂ _) + ωb • sbOp (.id ℂ Hs) bosonNumberSchwartz +
    α • sbOp R.sp bosonCreateOp + β • sbOp R.sm bosonAnnihilOp
theorem schutteHam_def (R : Su2SpinOp Hs) (ωf ωb α β : ℂ) : schutteHam R ωf ωb α β =
    ωf • sbOp R.s0 (.id ℂ _) + ωb • sbOp (.id ℂ Hs) bosonNumberSchwartz +
      α • sbOp R.sp bosonCreateOp + β • sbOp R.sm bosonAnnihilOp := by rfl
@[simp] theorem schutteHam_apply (R : Su2SpinOp Hs) (ωf ωb α β : ℂ)
    (x : SpinBosonSchwartz Hs) : schutteHam R ωf ωb α β x =
    ωf • sbOp R.s0 (.id ℂ _) x + ωb • sbOp (.id ℂ Hs) bosonNumberSchwartz x +
      α • sbOp R.sp bosonCreateOp x + β • sbOp R.sm bosonAnnihilOp x := by rfl
/-- Spin-$1/2$ specialization of the Schütte–Da Providência Hamiltonian. -/
noncomputable def schutteHamHalf (ωf ωb α β : ℂ) :
    SpinBosonSchwartz SpinHalf →ₗ[ℂ] SpinBosonSchwartz SpinHalf :=
  schutteHam spinHalfSu2 ωf ωb α β
theorem schutteHamHalf_def (ωf ωb α β : ℂ) :
    schutteHamHalf ωf ωb α β = schutteHam spinHalfSu2 ωf ωb α β := by rfl
@[simp] theorem schutteHamHalf_apply (ωf ωb α β : ℂ) (x : SpinBosonSchwartz SpinHalf) :
    schutteHamHalf ωf ωb α β x = schutteHam spinHalfSu2 ωf ωb α β x := by rfl
end SchutteHamiltonian

/-! ## 2. Spin Scaling `exp(δ S₀)` -/
section SpinScale
variable {Hs : Type*} [NormedAddCommGroup Hs] [InnerProductSpace ℂ Hs]

/-- Spin sector Dyson factor `exp(δ S₀)` on `Hs`. -/
noncomputable def spinScale (R : Su2SpinOp Hs) (δ : ℂ) : Hs →L[ℂ] Hs := NormedSpace.exp (δ • R.s0)
theorem spinScale_def (R : Su2SpinOp Hs) (δ : ℂ) :
    spinScale R δ = NormedSpace.exp (δ • R.s0) := by rfl
theorem spinScale_zero (R : Su2SpinOp Hs) : spinScale R 0 = 1 := by simp [spinScale_def]
@[simp] theorem spinScale_zero_apply (R : Su2SpinOp Hs) (x : Hs) : spinScale R 0 x = x := by
  rw [spinScale_zero, one_apply_eq_self]
section CompleteSpin
variable [CompleteSpace Hs]
theorem spinScale_add (R : Su2SpinOp Hs) (δ₁ δ₂ : ℂ) :
    spinScale R (δ₁ + δ₂) = spinScale R δ₁ ∘L spinScale R δ₂ := by
  let _ : NormedAlgebra ℚ (Hs →L[ℂ] Hs) := NormedAlgebra.restrictScalars ℚ ℂ _
  rw [spinScale_def, spinScale_def, spinScale_def, add_smul]
  exact NormedSpace.exp_add_of_commute (((Commute.refl R.s0).smul_left δ₁).smul_right δ₂)
@[simp] theorem spinScale_add_apply (R : Su2SpinOp Hs) (δ₁ δ₂ : ℂ) (x : Hs) :
    spinScale R (δ₁ + δ₂) x = spinScale R δ₁ (spinScale R δ₂ x) := by rw [spinScale_add]; rfl
theorem spinScale_comp_neg (R : Su2SpinOp Hs) (δ : ℂ) : spinScale R δ ∘L spinScale R (-δ) = 1 := by
  rw [← spinScale_add, add_neg_cancel, spinScale_zero]
private lemma spinScale_conj_of_comm (R : Su2SpinOp Hs) (X : Hs →L[ℂ] Hs) (c δ : ℂ)
    (hX : R.s0 ∘L X = X ∘L R.s0 + c • X) :
    spinScale R δ ∘L X ∘L spinScale R (-δ) = Complex.exp (c * δ) • X := by
  let _ : NormedAlgebra ℚ (Hs →L[ℂ] Hs) := NormedAlgebra.restrictScalars ℚ ℂ _
  have h1 : NormedSpace.exp ((c * δ) • (1 : Hs →L[ℂ] Hs)) = Complex.exp (c * δ) • 1 := by
    simpa [Algebra.algebraMap_eq_smul_one, Complex.exp_eq_exp_ℂ] using (NormedSpace.map_exp
      (algebraMap ℂ (Hs →L[ℂ] Hs)) (continuous_algebraMap ℂ _) (c * δ)).symm
  have hsemi : SemiconjBy X (δ • R.s0 + (c * δ) • 1) (δ • R.s0) := by
    change X * (δ • R.s0 + (c * δ) • 1) = (δ • R.s0) * X; rw [mul_add, mul_smul_comm,
      mul_smul_comm, mul_one, smul_mul_assoc, show R.s0 * X = X * R.s0 + c • X from hX,
      smul_add, smul_smul, mul_comm c δ]
  have hexp := (congrArg (· * spinScale R (-δ)) hsemi.exp_right).symm
  rwa [NormedSpace.exp_add_of_commute ((Commute.one_right _).smul_right _ |>.smul_left δ), h1,
    ← spinScale_def, mul_smul_comm, mul_one, mul_smul_comm, smul_mul_assoc, mul_assoc X,
    show spinScale R δ * spinScale R (-δ) = 1 from spinScale_comp_neg R δ, mul_one] at hexp
theorem spinScale_conj_s0 (R : Su2SpinOp Hs) (δ : ℂ) : spinScale R δ ∘L R.s0 ∘L spinScale R (-δ) =
    R.s0 := by simpa using spinScale_conj_of_comm R R.s0 0 δ (by simp)
theorem spinScale_conj_sp (R : Su2SpinOp Hs) (δ : ℂ) :
    spinScale R δ ∘L R.sp ∘L spinScale R (-δ) = Complex.exp δ • R.sp := by
  simpa using spinScale_conj_of_comm R R.sp 1 δ (by simpa using R.s0_comp_sp)
theorem spinScale_conj_sm (R : Su2SpinOp Hs) (δ : ℂ) :
    spinScale R δ ∘L R.sm ∘L spinScale R (-δ) = Complex.exp (-δ) • R.sm := by
  simpa using spinScale_conj_of_comm R R.sm (-1) δ
    (by simpa [sub_eq_add_neg] using R.s0_comp_sm)
theorem hasDerivAt_spinScale (R : Su2SpinOp Hs) {δ : ℝ → ℂ} {t : ℝ} {δ' : ℂ}
    (hδ : HasDerivAt δ δ' t) : HasDerivAt (fun s : ℝ ↦ spinScale R (δ s))
      (δ' • (spinScale R (δ t) ∘L R.s0)) t := by
  simpa [Function.comp_def, ContinuousLinearMap.smulRight_apply, spinScale_def,
    ContinuousLinearMap.mul_def] using
    ((hasDerivAt_exp_smul_const R.s0 (δ t)).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hδ
theorem hasDerivAt_spinScale_apply (R : Su2SpinOp Hs) {δ : ℝ → ℂ} {t : ℝ} {δ' : ℂ}
    (hδ : HasDerivAt δ δ' t) (x : Hs) :
    HasDerivAt (fun s : ℝ ↦ spinScale R (δ s) x) (δ' • R.s0 (spinScale R (δ t) x)) t := by
  rw [show R.s0 (spinScale R (δ t) x) = spinScale R (δ t) (R.s0 x) from
    DFunLike.congr_fun ((Commute.refl R.s0).smul_right (δ t)).exp_right.eq x]
  simpa [Function.comp_def] using ((ContinuousLinearMap.apply ℂ Hs x).restrictScalars
    ℝ).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_spinScale R hδ)
theorem spinScale_apply_of_eigen (R : Su2SpinOp Hs) {s : Hs} {μ : ℂ} (hs : R.s0 s = μ • s)
    (δ : ℂ) : spinScale R δ s = Complex.exp (δ * μ) • s := by
  let _ : NormedAlgebra ℚ (Hs →L[ℂ] Hs) := NormedAlgebra.restrictScalars ℚ ℂ _
  have hpow (n : ℕ) : ((δ • R.s0) ^ n) s = (δ * μ) ^ n • s := by
    induction n with | zero => simp | succ n ih =>
      rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, ih, smul_apply,
        map_smul, hs, smul_smul, smul_smul, pow_succ']; congr 1; ring
  rw [spinScale_def, congrFun Complex.exp_eq_exp_ℂ _, NormedSpace.exp_eq_tsum ℂ,
    NormedSpace.exp_eq_tsum ℂ]
  change ContinuousLinearMap.apply ℂ Hs s _ = (1 : ℂ →L[ℂ] ℂ).smulRight s _
  rw [← ((NormedSpace.expSeries_summable' (𝕂 := ℂ) (δ • R.s0)).hasSum.mapL
    (.apply ℂ Hs s)).tsum_eq, ← ((NormedSpace.expSeries_summable' (𝕂 := ℂ) (δ * μ)).hasSum.mapL
    ((1 : ℂ →L[ℂ] ℂ).smulRight s)).tsum_eq]; simp [hpow, smul_smul]
@[simp] theorem spinHalfScale_spinUp (δ : ℂ) :
    spinScale spinHalfSu2 δ spinUp = Complex.exp (δ / 2) • spinUp := by
  simpa [div_eq_mul_inv] using spinScale_apply_of_eigen spinHalfSu2 (μ := 2⁻¹) (by simp) δ
@[simp] theorem spinHalfScale_spinDown (δ : ℂ) :
    spinScale spinHalfSu2 δ spinDown = Complex.exp (-δ / 2) • spinDown := by
  simpa [div_eq_mul_inv, mul_neg, neg_div] using spinScale_apply_of_eigen spinHalfSu2
    (by simp : spinHalfSu2.s0 spinDown = -(2 : ℂ)⁻¹ • spinDown) δ
theorem spinScale_neg_comp (R : Su2SpinOp Hs) (δ : ℂ) : spinScale R (-δ) ∘L spinScale R δ = 1 := by
  rw [← spinScale_add, neg_add_cancel, spinScale_zero]
/-- Every finite `δ : ℂ` yields a bounded and boundedly invertible spin scaling `exp(δ S₀)`. -/
theorem spinScale_bounded_invertible (R : Su2SpinOp Hs) (δ : ℂ) : ∃ T Tinv : Hs →L[ℂ] Hs,
    T = spinScale R δ ∧ Tinv = spinScale R (-δ) ∧ T ∘L Tinv = 1 ∧ Tinv ∘L T = 1 :=
  ⟨spinScale R δ, spinScale R (-δ), rfl, rfl, spinScale_comp_neg R δ, spinScale_neg_comp R δ⟩
/-- Adjoint of spin scaling: `(exp(δ S₀))† = exp(δ* S₀)`. -/
theorem spinScale_adjoint (R : Su2SpinOp Hs) (δ : ℂ) :
    (spinScale R δ).adjoint = spinScale R (star δ) := by
  let _ : NormedAlgebra ℚ (Hs →L[ℂ] Hs) := NormedAlgebra.restrictScalars ℚ ℂ _
  have hadj_smul (c : ℂ) (A : Hs →L[ℂ] Hs) : (c • A).adjoint = star c • A.adjoint :=
    ContinuousLinearMap.adjoint.map_smulₛₗ c A
  have hadj_pow (n : ℕ) : ((δ • R.s0) ^ n).adjoint = (star δ • R.s0) ^ n := by
    induction n with | zero => exact ContinuousLinearMap.adjoint_id | succ n ih =>
      rw [pow_succ', pow_succ, ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
        ContinuousLinearMap.adjoint_comp, ih, hadj_smul, R.s0_adjoint]
  rw [spinScale_def, spinScale_def, NormedSpace.exp_eq_tsum ℂ]; dsimp only
  have hs := (NormedSpace.expSeries_summable' (𝕂 := ℂ) (δ • R.s0)).hasSum.map
    ContinuousLinearMap.adjoint.toAddMonoidHom ContinuousLinearMap.adjoint.continuous
  have heq : (fun n : ℕ ↦ ((n.factorial : ℂ)⁻¹ • (δ • R.s0) ^ n).adjoint) =
      fun n : ℕ ↦ (n.factorial : ℂ)⁻¹ • (star δ • R.s0) ^ n := by
    ext n; rw [hadj_smul, hadj_pow, star_inv₀, Complex.star_def, Complex.conj_natCast]
  simpa [Function.comp_def, heq] using hs.tsum_eq.symm
end CompleteSpin
end SpinScale

/-! ## 3. Bosonic Number Scaling `exp(γ N)` and Boundedness Characterization -/
section BosonExpNumber
/-- Unbounded diagonal operator `exp(γ N)` on `BosonSpace`. -/
noncomputable def bosonExpNumberOp (γ : ℂ) : BosonSpace →ₗ.[ℂ] BosonSpace :=
  (TauCeti.hermiteHilbertBasis ℂ).diagonalPMap fun n : ℕ ↦ Complex.exp (γ * n)
theorem bosonExpNumberOp_def (γ : ℂ) : bosonExpNumberOp γ =
    (TauCeti.hermiteHilbertBasis ℂ).diagonalPMap fun n : ℕ ↦ Complex.exp (γ * n) := by rfl
theorem hermiteFunctionLp_mem_bosonExpNumberOp_domain (γ : ℂ) (n : ℕ) :
    TauCeti.hermiteFunctionLp ℂ n ∈ (bosonExpNumberOp γ).domain := by
  rw [bosonExpNumberOp_def, ← congrFun (TauCeti.coe_hermiteHilbertBasis ℂ) n]
  exact (TauCeti.hermiteHilbertBasis ℂ).self_mem_diagonalPMap_domain _ n
@[simp] theorem bosonExpNumberOp_hermiteFunctionLp (γ : ℂ) (n : ℕ) : bosonExpNumberOp γ
    ⟨TauCeti.hermiteFunctionLp ℂ n, hermiteFunctionLp_mem_bosonExpNumberOp_domain γ n⟩ =
      Complex.exp (γ * n) • TauCeti.hermiteFunctionLp ℂ n := by
  have heq : TauCeti.hermiteHilbertBasis ℂ n = TauCeti.hermiteFunctionLp ℂ n :=
    congrFun (TauCeti.coe_hermiteHilbertBasis ℂ) n
  rw [show (⟨TauCeti.hermiteFunctionLp ℂ n, _⟩ : (bosonExpNumberOp γ).domain) =
    ⟨TauCeti.hermiteHilbertBasis ℂ n,
      (TauCeti.hermiteHilbertBasis ℂ).self_mem_diagonalPMap_domain _ n⟩ from Subtype.ext heq.symm]
  exact ((TauCeti.hermiteHilbertBasis ℂ).diagonalPMap_apply_self
    (fun k : ℕ ↦ Complex.exp (γ * k)) n).trans (by rw [heq])
private lemma lpDiag_mem_and_le {Λ : ℕ → ℂ} (hΛ : ∀ n, ‖Λ n‖ ≤ 1) (f : lp (fun _ : ℕ ↦ ℂ) 2) :
    ∃ hf : Memℓp (fun n : ℕ ↦ Λ n * f n) 2, ‖(⟨fun n ↦ Λ n * f n, hf⟩ : lp (fun _ : ℕ ↦ ℂ)
      2)‖ ≤ ‖f‖ := by
  have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have hf := by simpa [ENNReal.toReal_ofNat] using (memℓp_gen_iff hp).mp (lp.memℓp f)
  have hle n : ‖Λ n * f n‖ ^ 2 ≤ ‖f n‖ ^ 2 := by
    rw [norm_mul, mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith [hΛ n, norm_nonneg (Λ n)])
  have hg : Summable fun n ↦ ‖Λ n * f n‖ ^ 2 := .of_nonneg_of_le (fun _ ↦ by positivity) hle hf
  have hmem : Memℓp (fun n ↦ Λ n * f n) 2 := (memℓp_gen_iff hp).mpr (by simpa using hg)
  have h1 := lp.norm_rpow_eq_tsum hp (⟨_, hmem⟩ : lp (fun _ : ℕ ↦ ℂ) 2)
  have h2 := lp.norm_rpow_eq_tsum hp f; simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h1 h2
  exact ⟨hmem, le_of_sq_le_sq (by rw [h1, h2]; exact hg.tsum_le_tsum hle hf) (norm_nonneg f)⟩
private noncomputable def lpDiagCLM (Λ : ℕ → ℂ) (hΛ : ∀ n, ‖Λ n‖ ≤ 1) :
    lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 := LinearMap.mkContinuous
  { toFun := fun f ↦ ⟨fun n ↦ Λ n * f n, (lpDiag_mem_and_le hΛ f).1⟩
    map_add' := fun f g ↦ by ext n; change Λ n * (f n + g n) = Λ n * f n + Λ n * g n; ring
    map_smul' := fun c f ↦ by ext n; change Λ n * (c * f n) = c * (Λ n * f n); ring }
  1 (fun f ↦ by simpa using (lpDiag_mem_and_le hΛ f).2)
private lemma exp_re_mul_nat_norm_le {γ : ℂ} (hγ : γ.re ≤ 0) (n : ℕ) :
    ‖Complex.exp (γ * n)‖ ≤ 1 := by
  rw [Complex.norm_exp, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, mul_zero,
    sub_zero, Real.exp_le_one_iff]; exact mul_nonpos_of_nonpos_of_nonneg hγ (Nat.cast_nonneg n)
private noncomputable abbrev liCLM {E F : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℂ E] [SeminormedAddCommGroup F] [InnerProductSpace ℂ F]
    (U : E ≃ₗᵢ[ℂ] F) : E →L[ℂ] F := U.toContinuousLinearEquiv.toContinuousLinearMap
/-- Bounded bosonic number scaling `exp(γ N) : BosonSpace →L[ℂ] BosonSpace` for `Re(γ) ≤ 0`. -/
noncomputable def bosonExpNumberCLM (γ : ℂ) (hγ : γ.re ≤ 0) : BosonSpace →L[ℂ] BosonSpace :=
  liCLM (TauCeti.hermiteHilbertBasis ℂ).repr.symm ∘L lpDiagCLM (fun n : ℕ ↦
    Complex.exp (γ * n)) (exp_re_mul_nat_norm_le hγ) ∘L liCLM (TauCeti.hermiteHilbertBasis ℂ).repr
theorem repr_bosonExpNumberCLM_apply (γ : ℂ) (hγ : γ.re ≤ 0) (f : BosonSpace) (n : ℕ) :
    (TauCeti.hermiteHilbertBasis ℂ).repr (bosonExpNumberCLM γ hγ f) n =
      Complex.exp (γ * n) * (TauCeti.hermiteHilbertBasis ℂ).repr f n := by
  change (TauCeti.hermiteHilbertBasis ℂ).repr ((TauCeti.hermiteHilbertBasis ℂ).repr.symm _) n = _
  rw [LinearIsometryEquiv.apply_symm_apply]; rfl
@[simp] theorem inner_hermiteFunctionLp_bosonExpNumberCLM (γ : ℂ) (hγ : γ.re ≤ 0)
    (f : BosonSpace) (n : ℕ) : ⟪TauCeti.hermiteFunctionLp ℂ n, bosonExpNumberCLM γ hγ f⟫_ℂ =
      Complex.exp (γ * n) * ⟪TauCeti.hermiteFunctionLp ℂ n, f⟫_ℂ := by
  simpa only [TauCeti.hermiteHilbertBasis_repr_apply] using repr_bosonExpNumberCLM_apply γ hγ f n
@[simp] theorem bosonExpNumberCLM_hermiteFunctionLp (γ : ℂ) (hγ : γ.re ≤ 0) (n : ℕ) :
    bosonExpNumberCLM γ hγ (TauCeti.hermiteFunctionLp ℂ n) =
      Complex.exp (γ * n) • TauCeti.hermiteFunctionLp ℂ n := by
  apply (TauCeti.hermiteHilbertBasis ℂ).repr.injective; ext k
  rw [repr_bosonExpNumberCLM_apply, map_smul, TauCeti.hermiteHilbertBasis_repr_self]
  by_cases hk : k = n <;> simp [lp.single_apply, hk]
theorem norm_bosonExpNumberCLM_le (γ : ℂ) (hγ : γ.re ≤ 0) : ‖bosonExpNumberCLM γ hγ‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ by
    simpa [bosonExpNumberCLM, liCLM, LinearIsometryEquiv.norm_map] using
      (lpDiagCLM _ (exp_re_mul_nat_norm_le hγ)).le_of_opNorm_le
        (LinearMap.mkContinuous_norm_le _ zero_le_one _) ((TauCeti.hermiteHilbertBasis ℂ).repr f)
private lemma bosonExpNumberCLM_comp_cancel {γ₁ γ₂ : ℂ} (h1 : γ₁.re ≤ 0) (h2 : γ₂.re ≤ 0)
    (h12 : γ₁ + γ₂ = 0) (f : BosonSpace) :
    bosonExpNumberCLM γ₂ h2 (bosonExpNumberCLM γ₁ h1 f) = f := by
  apply (TauCeti.hermiteHilbertBasis ℂ).repr.injective; ext n
  rw [repr_bosonExpNumberCLM_apply, repr_bosonExpNumberCLM_apply, ← mul_assoc, ← Complex.exp_add,
    show γ₂ * n + γ₁ * n = (γ₁ + γ₂) * n by ring, h12, zero_mul, Complex.exp_zero, one_mul]
/-- Unitary bosonic number scaling `exp(γ N) : BosonSpace ≃ₗᵢ[ℂ] BosonSpace` for `Re(γ) = 0`. -/
noncomputable def bosonExpNumberUnitary (γ : ℂ) (hγ : γ.re = 0) :
    BosonSpace ≃ₗᵢ[ℂ] BosonSpace where
  toFun := bosonExpNumberCLM γ hγ.le
  invFun := bosonExpNumberCLM (-γ) (by simp [hγ])
  map_add' := map_add _
  map_smul' := map_smul _
  left_inv := bosonExpNumberCLM_comp_cancel hγ.le (by simp [hγ]) (add_neg_cancel γ)
  right_inv := bosonExpNumberCLM_comp_cancel (by simp [hγ]) hγ.le (neg_add_cancel γ)
  norm_map' f := le_antisymm
    (by simpa using ContinuousLinearMap.le_of_opNorm_le _ (norm_bosonExpNumberCLM_le _ _) f)
    (by
      have h := (bosonExpNumberCLM (-γ) (by simp [hγ])).le_of_opNorm_le (norm_bosonExpNumberCLM_le
        (-γ) (by simp [hγ])) (bosonExpNumberCLM γ hγ.le f)
      rwa [one_mul, bosonExpNumberCLM_comp_cancel hγ.le (by simp [hγ]) (add_neg_cancel γ)] at h)
@[simp] theorem bosonExpNumberUnitary_hermiteFunctionLp (γ : ℂ) (hγ : γ.re = 0) (n : ℕ) :
    bosonExpNumberUnitary γ hγ (TauCeti.hermiteFunctionLp ℂ n) =
      Complex.exp (γ * n) • TauCeti.hermiteFunctionLp ℂ n :=
  bosonExpNumberCLM_hermiteFunctionLp γ hγ.le n
theorem bosonExpNumberUnitary_symm (γ : ℂ) (hγ : γ.re = 0) : (bosonExpNumberUnitary γ hγ).symm =
    bosonExpNumberUnitary (-γ) (by simp [hγ]) := LinearIsometryEquiv.ext fun _ ↦ rfl
/-- `exp(γ N)` extends to `BosonSpace →L[ℂ] BosonSpace` iff `Re(γ) ≤ 0`. -/
theorem exists_clm_bosonExpNumber_iff (γ : ℂ) : (∃ T : BosonSpace →L[ℂ] BosonSpace, ∀ n : ℕ,
    T (TauCeti.hermiteFunctionLp ℂ n) = Complex.exp (γ * n) • TauCeti.hermiteFunctionLp ℂ n) ↔
    γ.re ≤ 0 := by
  refine ⟨fun ⟨T, hT⟩ ↦ by_contra fun hpos ↦ ?_,
    fun hγ ↦ ⟨bosonExpNumberCLM γ hγ, bosonExpNumberCLM_hermiteFunctionLp γ hγ⟩⟩
  obtain ⟨n, hn⟩ := (Filter.tendsto_atTop.mp (Real.tendsto_exp_atTop.comp
    (.const_mul_atTop (not_le.mp hpos) tendsto_natCast_atTop_atTop)) (‖T‖ + 1)).exists
  have h1 := T.le_opNorm (TauCeti.hermiteFunctionLp ℂ n); rw [hT n, norm_smul,
    TauCeti.norm_hermiteFunctionLp, mul_one, mul_one, Complex.norm_exp, Complex.mul_re,
    Complex.natCast_re, Complex.natCast_im, mul_zero, sub_zero] at h1
  exact absurd h1 (not_le.mpr (by dsimp at hn; linarith))
theorem exists_clm_bosonExpNumber_inv_iff (γ : ℂ) : (∃ Tinv : BosonSpace →L[ℂ] BosonSpace, ∀ n : ℕ,
    Tinv (TauCeti.hermiteFunctionLp ℂ n) = Complex.exp (-γ * n) • TauCeti.hermiteFunctionLp ℂ n)
    ↔ 0 ≤ γ.re := by simpa using exists_clm_bosonExpNumber_iff (-γ)
theorem exists_clm_bosonExpNumber_and_inv_iff (γ : ℂ) : ((∃ T : BosonSpace →L[ℂ] BosonSpace,
    ∀ n : ℕ, T (TauCeti.hermiteFunctionLp ℂ n) = Complex.exp (γ * n) • TauCeti.hermiteFunctionLp
      ℂ n) ∧ (∃ Tinv : BosonSpace →L[ℂ] BosonSpace, ∀ n : ℕ, Tinv (TauCeti.hermiteFunctionLp ℂ n)
      = Complex.exp (-γ * n) • TauCeti.hermiteFunctionLp ℂ n)) ↔ γ.re = 0 := by
  rw [exists_clm_bosonExpNumber_iff, exists_clm_bosonExpNumber_inv_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h1 h2, fun h ↦ ⟨h.le, h.ge⟩⟩
private lemma spinHalfBosonMap_dyson_cancel {δ₁ δ₂ : ℂ} (hδ : δ₁ + δ₂ = 0)
    {U₁ U₂ V₁ V₂ : BosonSpace ≃ₗᵢ[ℂ] BosonSpace} (hU : ∀ x, U₁ (U₂ x) = x)
    (hV : ∀ x, V₁ (V₂ x) = x) (φ : SpinHalfBoson) :
    spinHalfBosonMap (spinScale spinHalfSu2 δ₁) (liCLM U₁ ∘L liCLM V₁)
      (spinHalfBosonMap (spinScale spinHalfSu2 δ₂) (liCLM V₂ ∘L liCLM U₂) φ) = φ := by
  obtain ⟨u, rfl⟩ := spinHalfTensorEquiv.surjective φ
  induction u using TensorProduct.inductionOn with
  | tmul s ψ => simp [spinHalfBosonMap_tensor, ← spinScale_add_apply, hδ, liCLM, hV, hU]
  | add _ _ hx hy => simp only [map_add, hx, hy]
/-- Spin-$1/2$ Dyson map `η = S_κ e^{γ N} e^{δ S₀} : SpinHalfBoson ≃L[ℂ] SpinHalfBoson`. -/
noncomputable def dysonMapCLM (κ : ℝ) (γ δ : ℂ) (hγ : γ.re = 0) :
    SpinHalfBoson ≃L[ℂ] SpinHalfBoson :=
  let S := bosonSqueezeLp κ; let B := bosonExpNumberUnitary γ hγ
  { toFun := spinHalfBosonMap (spinScale spinHalfSu2 δ) (liCLM S ∘L liCLM B)
    invFun := spinHalfBosonMap (spinScale spinHalfSu2 (-δ)) (liCLM B.symm ∘L liCLM S.symm)
    map_add' := map_add _, map_smul' := map_smul _
    left_inv := spinHalfBosonMap_dyson_cancel (neg_add_cancel δ) B.symm_apply_apply
      S.symm_apply_apply
    right_inv := spinHalfBosonMap_dyson_cancel (add_neg_cancel δ) S.apply_symm_apply
      B.apply_symm_apply
    continuous_toFun := (spinHalfBosonMap _ _).continuous
    continuous_invFun := (spinHalfBosonMap _ _).continuous }
@[simp] theorem dysonMapCLM_tensor (κ : ℝ) (γ δ : ℂ) (hγ : γ.re = 0) (s : SpinHalf) (n : ℕ) :
    dysonMapCLM κ γ δ hγ (spinHalfTensorEquiv (s ⊗ₜ[ℂ] TauCeti.hermiteFunctionLp ℂ n)) =
      spinHalfTensorEquiv (spinScale spinHalfSu2 δ s ⊗ₜ[ℂ] (Complex.exp (γ * n) • bosonSqueezeLp
        κ (TauCeti.hermiteFunctionLp ℂ n))) := by simp [dysonMapCLM, liCLM]
@[simp] theorem dysonMapCLM_symm_tensor (κ : ℝ) (γ δ : ℂ) (hγ : γ.re = 0) (s : SpinHalf) (n : ℕ) :
    (dysonMapCLM κ γ δ hγ).symm (spinHalfTensorEquiv (s ⊗ₜ[ℂ] bosonSqueezeLp κ
      (TauCeti.hermiteFunctionLp ℂ n))) = spinHalfTensorEquiv (spinScale spinHalfSu2 (-δ) s
      ⊗ₜ[ℂ] (Complex.exp (-γ * n) • TauCeti.hermiteFunctionLp ℂ n)) := by
  change spinHalfBosonMap _ _ _ = _
  simp [spinHalfBosonMap_tensor, liCLM, bosonExpNumberUnitary_symm, bosonSqueezeLp_symm, neg_mul]
/-- Both `η` and `η⁻¹` are bounded on `SpinHalfBoson` iff `Re(γ) = 0`. -/
theorem exists_clm_dysonMap_and_inv_iff (κ : ℝ) (γ δ : ℂ) : ((∃ η : SpinHalfBoson →L[ℂ]
    SpinHalfBoson, ∀ (s : SpinHalf) (n : ℕ), η (spinHalfTensorEquiv (s ⊗ₜ[ℂ]
      TauCeti.hermiteFunctionLp ℂ n)) = spinHalfTensorEquiv (spinScale spinHalfSu2 δ s ⊗ₜ[ℂ]
        (Complex.exp (γ * n) • bosonSqueezeLp κ (TauCeti.hermiteFunctionLp ℂ n)))) ∧
    (∃ ηinv : SpinHalfBoson →L[ℂ] SpinHalfBoson, ∀ (s : SpinHalf) (n : ℕ), ηinv
      (spinHalfTensorEquiv (s ⊗ₜ[ℂ] bosonSqueezeLp κ (TauCeti.hermiteFunctionLp ℂ n))) =
      spinHalfTensorEquiv (spinScale spinHalfSu2 (-δ) s ⊗ₜ[ℂ] (Complex.exp (-γ * n) •
        TauCeti.hermiteFunctionLp ℂ n)))) ↔ γ.re = 0 := by
  refine ⟨fun ⟨⟨η, hη⟩, ⟨ηinv, hηinv⟩⟩ ↦ ?_, fun hγ ↦ ⟨⟨(dysonMapCLM κ γ δ
    hγ).toContinuousLinearMap, dysonMapCLM_tensor κ γ δ hγ⟩, ⟨(dysonMapCLM κ γ δ
    hγ).symm.toContinuousLinearMap, dysonMapCLM_symm_tensor κ γ δ hγ⟩⟩⟩
  rw [← exists_clm_bosonExpNumber_and_inv_iff γ]
  let P := PiLp.proj (𝕜 := ℂ) (2 : ℝ≥0∞) (fun _ : Fin 2 ↦ BosonSpace) 0
  let I := (spinHalfTensorEquiv.toContinuousLinearEquiv.toContinuousLinearMap).comp
    ((TensorProduct.mkL ℂ SpinHalf BosonSpace) spinUp)
  refine ⟨⟨Complex.exp (-δ / 2) • (liCLM (bosonSqueezeLp (-κ)) ∘L P ∘L η ∘L I), fun n ↦ ?_⟩,
    ⟨Complex.exp (δ / 2) • (P ∘L ηinv ∘L I ∘L liCLM (bosonSqueezeLp κ)), fun n ↦ ?_⟩⟩ <;>
    (simp only [liCLM, I, P, smul_apply, ContinuousLinearMap.comp_apply, TensorProduct.smul_tmul,
      ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      TensorProduct.mkL_apply_apply, hη spinUp n, hηinv spinUp n, spinHalfScale_spinUp,
      TensorProduct.tmul_smul, map_smul, PiLp.proj_apply, spinHalfTensorEquiv_apply_tmul,
      spinUp_apply, ↓reduceIte, one_smul, ← bosonSqueezeLp_symm, smul_smul,
      LinearIsometryEquiv.symm_apply_apply]; rw [← Complex.exp_add, ← Complex.exp_add]; congr 2;
      ring)
end BosonExpNumber

/-! ## 3b. Unitary Squeezing on `SpinHalfBoson` -/
section SpinHalfBosonSqueeze
/-- Unitary squeezing operator `S_κ` lifted coordinatewise to `SpinHalfBoson`. -/
noncomputable def spinHalfBosonSqueeze (κ : ℝ) : SpinHalfBoson ≃ₗᵢ[ℂ] SpinHalfBoson :=
  let L (c : ℝ) : SpinHalfBoson →ₗ[ℂ] SpinHalfBoson :=
    { toFun := fun φ ↦ WithLp.toLp 2 (fun i : Fin 2 ↦ bosonSqueezeLp c (φ i)),
      map_add' := fun _ _ ↦ PiLp.ext fun _ ↦ by simp,
      map_smul' := fun _ _ ↦ PiLp.ext fun _ ↦ by simp }
  (LinearEquiv.ofLinearMap (L κ) (L (-κ)) (LinearMap.ext fun _ ↦ PiLp.ext fun _ ↦ by simp [L])
    (LinearMap.ext fun _ ↦ PiLp.ext fun _ ↦ by simp [L])).isometryOfInner fun φ ψ ↦ by
      rw [PiLp.inner_apply, PiLp.inner_apply]
      exact Finset.sum_congr rfl fun i _ ↦ (bosonSqueezeLp κ).inner_map_map (φ i) (ψ i)
theorem spinHalfBosonSqueeze_def (κ : ℝ) (φ : SpinHalfBoson) :
    spinHalfBosonSqueeze κ φ = WithLp.toLp 2 (fun i : Fin 2 ↦ bosonSqueezeLp κ (φ i)) := by rfl
@[simp] theorem spinHalfBosonSqueeze_apply_coord (κ : ℝ) (φ : SpinHalfBoson) (i : Fin 2) :
    spinHalfBosonSqueeze κ φ i = bosonSqueezeLp κ (φ i) := by rfl
theorem spinHalfBosonSqueeze_zero : spinHalfBosonSqueeze 0 = .refl ℂ SpinHalfBoson :=
  LinearIsometryEquiv.ext fun _ ↦ PiLp.ext fun _ ↦ by simp
@[simp] theorem spinHalfBosonSqueeze_zero_apply (φ : SpinHalfBoson) :
    spinHalfBosonSqueeze 0 φ = φ := by rw [spinHalfBosonSqueeze_zero]; rfl
theorem spinHalfBosonSqueeze_add (κ₁ κ₂ : ℝ) :
    (spinHalfBosonSqueeze κ₁).trans (spinHalfBosonSqueeze κ₂) = spinHalfBosonSqueeze (κ₁ + κ₂) :=
  LinearIsometryEquiv.ext fun _ ↦ PiLp.ext fun _ ↦ by simp
@[simp] theorem spinHalfBosonSqueeze_add_apply (κ₁ κ₂ : ℝ) (φ : SpinHalfBoson) :
    spinHalfBosonSqueeze κ₂ (spinHalfBosonSqueeze κ₁ φ) = spinHalfBosonSqueeze (κ₁ + κ₂) φ := by
  rw [← LinearIsometryEquiv.trans_apply, spinHalfBosonSqueeze_add]
theorem spinHalfBosonSqueeze_symm (κ : ℝ) : (spinHalfBosonSqueeze κ).symm = spinHalfBosonSqueeze
    (-κ) := LinearIsometryEquiv.ext fun _ ↦ PiLp.ext fun _ ↦ rfl
@[simp] theorem spinHalfBosonSqueeze_tensor (κ : ℝ) (s : SpinHalf) (ψ : BosonSpace) :
    spinHalfBosonSqueeze κ (spinHalfTensorEquiv (s ⊗ₜ[ℂ] ψ)) =
      spinHalfTensorEquiv (s ⊗ₜ[ℂ] bosonSqueezeLp κ ψ) := PiLp.ext fun _ ↦ by simp [map_smul]
theorem spinHalfBosonSqueeze_toCLM (κ : ℝ) :
    (spinHalfBosonSqueeze κ).toContinuousLinearEquiv.toContinuousLinearMap =
      spinHalfBosonMap (.id ℂ SpinHalf)
        (bosonSqueezeLp κ).toContinuousLinearEquiv.toContinuousLinearMap :=
  ContinuousLinearMap.ext fun φ ↦ by
    obtain ⟨u, rfl⟩ := spinHalfTensorEquiv.surjective φ
    induction u using TensorProduct.inductionOn with
    | tmul s ψ => simp
    | add _ _ hx hy => simp [map_add, hx, hy]
theorem spinHalfBosonSqueeze_sbToSpinHalfBoson (κ : ℝ) (x : SpinBosonSchwartz SpinHalf) :
    spinHalfBosonSqueeze κ (sbToSpinHalfBoson x) = sbToSpinHalfBoson (sbOp (.id ℂ SpinHalf)
      (bosonSqueezeSchwartz κ).toContinuousLinearMap x) := by
  induction x using TensorProduct.inductionOn with
  | tmul s f => refine PiLp.ext fun i ↦ ?_; simp only [spinHalfBosonSqueeze_apply_coord,
      sbToSpinHalfBoson_tmul, sbOp_tmul, ContinuousLinearMap.id_apply,
      ContinuousLinearEquiv.coe_coe, bosonSqueezeSchwartz_toLp, map_smul]
  | add _ _ hx hy => simp only [map_add, hx, hy]
end SpinHalfBosonSqueeze

/-! ## 4. Time-Dependent Dyson Equation on the Algebraic Fock Core -/
section DysonEquation
private lemma toLp_smul (c : ℂ) (u : BosonSchwartz) : (c • u).toLp 2 volume =
    c • u.toLp 2 volume := (SchwartzMap.toLpCLM ℂ ℂ 2 volume).map_smul c u
private lemma toLp_add (u v : BosonSchwartz) : (u + v).toLp 2 volume =
    u.toLp 2 volume + v.toLp 2 volume := (SchwartzMap.toLpCLM ℂ ℂ 2 volume).map_add u v
private lemma toLp_sub (u v : BosonSchwartz) : (u - v).toLp 2 volume =
    u.toLp 2 volume - v.toLp 2 volume := (SchwartzMap.toLpCLM ℂ ℂ 2 volume).map_sub u v
private noncomputable def squeezeQuadOp (κ : ℝ) : BosonSchwartz →L[ℂ] BosonSchwartz :=
  (Real.cosh (2 * κ) : ℂ) • bosonNumberSchwartz - ((Real.sinh (2 * κ) / 2 : ℝ) : ℂ) •
    (bosonCreateOp.comp bosonCreateOp + bosonAnnihilOp.comp bosonAnnihilOp) +
    ((Real.sinh κ ^ 2 : ℝ) : ℂ) • .id ℂ _
private noncomputable def bogoCreateOp (κ : ℝ) : BosonSchwartz →L[ℂ] BosonSchwartz :=
  (Real.cosh κ : ℂ) • bosonCreateOp - (Real.sinh κ : ℂ) • bosonAnnihilOp
private noncomputable def bogoAnnihilOp (κ : ℝ) : BosonSchwartz →L[ℂ] BosonSchwartz :=
  (Real.cosh κ : ℂ) • bosonAnnihilOp - (Real.sinh κ : ℂ) • bosonCreateOp
private lemma squeeze_conj (κ : ℝ) {A B : BosonSchwartz →L[ℂ] BosonSchwartz}
    (h : (bosonSqueezeSchwartz κ).toContinuousLinearMap ∘L A ∘L
      (bosonSqueezeSchwartz (-κ)).toContinuousLinearMap = B) (f : BosonSchwartz) :
    (bosonSqueezeSchwartz κ).toContinuousLinearMap (A f) = B ((bosonSqueezeSchwartz κ) f) := by
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    bosonSqueezeSchwartz_add_apply, add_neg_cancel, bosonSqueezeSchwartz_zero_apply] using
    DFunLike.congr_fun h (bosonSqueezeSchwartz κ f)
/-- Submodule of `BosonSchwartz` spanned by `hermiteSchwartzComplex`. -/
noncomputable def fockSpanSubmodule : Submodule ℂ BosonSchwartz :=
  Submodule.span ℂ (Set.range hermiteSchwartzComplex)
theorem fockSpanSubmodule_def : fockSpanSubmodule =
    Submodule.span ℂ (Set.range hermiteSchwartzComplex) := by rfl
theorem hermiteSchwartzComplex_linearIndependent : LinearIndependent ℂ hermiteSchwartzComplex := by
  rw [linearIndependent_iff']; intro s c hc j hj
  have hLp := congrArg (SchwartzMap.toLpCLM ℂ ℂ 2 volume) hc
  simp only [map_sum, map_smul, map_zero, SchwartzMap.toLpCLM_apply,
    hermiteSchwartzComplex_toLp] at hLp
  simpa [inner_sum, inner_smul_right, TauCeti.inner_hermiteFunctionLp, hj] using
    congrArg (fun φ : BosonSpace ↦ ⟪TauCeti.hermiteFunctionLp ℂ j, φ⟫_ℂ) hLp
/-- Canonical basis of the algebraic Fock core `fockSpanSubmodule`. -/
noncomputable def fockBasis : Basis ℕ ℂ fockSpanSubmodule :=
  Basis.span hermiteSchwartzComplex_linearIndependent
@[simp] theorem fockBasis_apply (n : ℕ) : (fockBasis n : BosonSchwartz) =
    hermiteSchwartzComplex n := congrArg Subtype.val (Basis.span_apply _ n)
/-- Spin-up Fock basis state in `SpinHalf ⊗[ℂ] fockSpanSubmodule`. -/
noncomputable def ketUpFock (n : ℕ) : SpinHalf ⊗[ℂ] fockSpanSubmodule := spinUp ⊗ₜ[ℂ] fockBasis n
/-- Spin-down Fock basis state in `SpinHalf ⊗[ℂ] fockSpanSubmodule`. -/
noncomputable def ketDownFock (n : ℕ) : SpinHalf ⊗[ℂ] fockSpanSubmodule :=
  spinDown ⊗ₜ[ℂ] fockBasis n
private noncomputable def fockAnnihilOp : fockSpanSubmodule →ₗ[ℂ] fockSpanSubmodule :=
  fockBasis.constr ℂ fun n ↦ (Real.sqrt (n : ℝ) : ℂ) • fockBasis (n - 1)
private noncomputable def fockCreateOp : fockSpanSubmodule →ₗ[ℂ] fockSpanSubmodule :=
  fockBasis.constr ℂ fun n ↦ (Real.sqrt ((n : ℝ) + 1) : ℂ) • fockBasis (n + 1)
private noncomputable def fockNumberOp : fockSpanSubmodule →ₗ[ℂ] fockSpanSubmodule :=
  fockBasis.constr ℂ fun n ↦ (n : ℂ) • fockBasis n
/-- Algebraic bosonic scaling `exp(γ N)` on `fockSpanSubmodule`. -/
noncomputable def fockExpNumber (γ : ℂ) : fockSpanSubmodule →ₗ[ℂ] fockSpanSubmodule :=
  fockBasis.constr ℂ fun n ↦ Complex.exp (γ * n) • fockBasis n
@[simp] theorem fockExpNumber_basis (γ : ℂ) (n : ℕ) :
    fockExpNumber γ (fockBasis n) = Complex.exp (γ * n) • fockBasis n := by simp [fockExpNumber]
private lemma subtype_eq_of_basis (A : fockSpanSubmodule →ₗ[ℂ] fockSpanSubmodule)
    (B : BosonSchwartz →L[ℂ] BosonSchwartz) (h : ∀ n, (A (fockBasis n)).1 = B
      (hermiteSchwartzComplex n)) (v : fockSpanSubmodule) : (A v).1 = B v.1 :=
  LinearMap.congr_fun (fockBasis.ext (f₁ := fockSpanSubmodule.subtype.comp A)
    (f₂ := B.toLinearMap.comp fockSpanSubmodule.subtype) fun n ↦ by simpa using h n) v
private lemma fockAnnihilOp_coe (v : fockSpanSubmodule) : (fockAnnihilOp v).1 =
    bosonAnnihilOp v.1 := subtype_eq_of_basis _ _ (fun _ ↦ by simp [fockAnnihilOp]) v
private lemma fockCreateOp_coe (v : fockSpanSubmodule) : (fockCreateOp v).1 =
    bosonCreateOp v.1 := subtype_eq_of_basis _ _ (fun _ ↦ by simp [fockCreateOp]) v
private lemma fockNumberOp_coe (v : fockSpanSubmodule) : (fockNumberOp v).1 =
    bosonNumberSchwartz v.1 := subtype_eq_of_basis _ _ (fun _ ↦ by simp [fockNumberOp]) v
private lemma fockExpNumber_comm_basis (γ : ℂ) (A : fockSpanSubmodule →ₗ[ℂ] fockSpanSubmodule)
    (c : ℂ) (h : ∀ n, fockExpNumber γ (A (fockBasis n)) = c • A (fockExpNumber γ (fockBasis n)))
    (v : fockSpanSubmodule) : fockExpNumber γ (A v) = c • A (fockExpNumber γ v) :=
  LinearMap.congr_fun (fockBasis.ext (f₁ := (fockExpNumber γ).comp A)
    (f₂ := (c • A).comp (fockExpNumber γ)) fun n ↦ by simpa using h n) v

section FockCoreHam
variable {Hs : Type*} [NormedAddCommGroup Hs] [InnerProductSpace ℂ Hs]
/-- Canonical embedding `(Hs ⊗[ℂ] fockSpanSubmodule) →ₗ[ℂ] SpinBosonSchwartz Hs`. -/
noncomputable def fockEmbed : (Hs ⊗[ℂ] fockSpanSubmodule) →ₗ[ℂ] SpinBosonSchwartz Hs :=
  TensorProduct.map LinearMap.id fockSpanSubmodule.subtype
@[simp] theorem fockEmbed_tmul (s : Hs) (v : fockSpanSubmodule) :
    fockEmbed (s ⊗ₜ[ℂ] v) = s ⊗ₜ[ℂ] (v : BosonSchwartz) := by rfl
@[simp] theorem fockEmbed_ketUpFock (n : ℕ) : fockEmbed (ketUpFock n) = ketUpSchwartz n := by
  simp [ketUpFock, ketUpSchwartz_def]
@[simp] theorem fockEmbed_ketDownFock (n : ℕ) :
    fockEmbed (ketDownFock n) = ketDownSchwartz n := by simp [ketDownFock, ketDownSchwartz_def]
/-- Schütte–Da Providência Hamiltonian `H(t)` acting on `Hs ⊗[ℂ] fockSpanSubmodule`. -/
noncomputable def schutteHamFock (R : Su2SpinOp Hs) (ωf ωb α β : ℂ) :
    (Hs ⊗[ℂ] fockSpanSubmodule) →ₗ[ℂ] (Hs ⊗[ℂ] fockSpanSubmodule) :=
  ωf • TensorProduct.map R.s0.toLinearMap LinearMap.id + ωb • TensorProduct.map LinearMap.id
    fockNumberOp + α • TensorProduct.map R.sp.toLinearMap fockCreateOp +
    β • TensorProduct.map R.sm.toLinearMap fockAnnihilOp
@[simp] theorem fockEmbed_schutteHamFock (R : Su2SpinOp Hs) (ωf ωb α β : ℂ)
    (x : Hs ⊗[ℂ] fockSpanSubmodule) : fockEmbed (schutteHamFock R ωf ωb α β x) =
      schutteHam R ωf ωb α β (fockEmbed x) := by
  induction x using TensorProduct.inductionOn with
  | tmul _ _ => simp [schutteHamFock, fockAnnihilOp_coe, fockCreateOp_coe, fockNumberOp_coe]
  | add _ _ hx hy => simp [map_add, hx, hy]
/-- Basis vector `η_{κ,γ,δ}(s ⊗ |n⟩) = (e^{δ S₀} s) ⊗ (e^{γ n} S_κ ψ_n)`. -/
noncomputable def dysonFockBasisVec (R : Su2SpinOp Hs) (κ : ℝ) (γ δ : ℂ) (s : Hs) (n : ℕ) :
    SpinBosonSchwartz Hs :=
  spinScale R δ s ⊗ₜ[ℂ] (Complex.exp (γ * n) • bosonSqueezeSchwartz κ (hermiteSchwartzComplex n))
theorem dysonFockBasisVec_def (R : Su2SpinOp Hs) (κ : ℝ) (γ δ : ℂ) (s : Hs) (n : ℕ) :
    dysonFockBasisVec R κ γ δ s n = spinScale R δ s ⊗ₜ[ℂ] (Complex.exp (γ * n) •
      bosonSqueezeSchwartz κ (hermiteSchwartzComplex n)) := by rfl
/-- Dyson map `η_{κ,γ,δ}` acting on `Hs ⊗[ℂ] fockSpanSubmodule`. -/
noncomputable def dysonFockMap (R : Su2SpinOp Hs) (κ : ℝ) (γ δ : ℂ) :
    (Hs ⊗[ℂ] fockSpanSubmodule) →ₗ[ℂ] SpinBosonSchwartz Hs := (sbOp (spinScale R δ)
  (bosonSqueezeSchwartz κ).toContinuousLinearMap).comp (fockEmbed.comp (TensorProduct.map
    LinearMap.id (fockExpNumber γ)))
/-- Spin-$1/2$ specialization of `dysonFockMap`. -/
noncomputable def dysonFockOnHalf (κ : ℝ) (γ δ : ℂ) :
    (SpinHalf ⊗[ℂ] fockSpanSubmodule) →ₗ[ℂ] SpinBosonSchwartz SpinHalf :=
  dysonFockMap spinHalfSu2 κ γ δ
theorem dysonFockOnHalf_def (κ : ℝ) (γ δ : ℂ) :
    dysonFockOnHalf κ γ δ = dysonFockMap spinHalfSu2 κ γ δ := by rfl
@[simp] theorem dysonFockMap_tmul_fockBasis (R : Su2SpinOp Hs) (κ : ℝ) (γ δ : ℂ) (s : Hs)
    (n : ℕ) : dysonFockMap R κ γ δ (s ⊗ₜ[ℂ] fockBasis n) = dysonFockBasisVec R κ γ δ s n := by
  simp [dysonFockMap, dysonFockBasisVec]
theorem sbToSpinHalfBoson_dysonFockOnHalf (κ : ℝ) (γ δ : ℂ) (hγ : γ.re = 0)
    (x : SpinHalf ⊗[ℂ] fockSpanSubmodule) : sbToSpinHalfBoson (dysonFockOnHalf κ γ δ x) =
      dysonMapCLM κ γ δ hγ (sbToSpinHalfBoson (fockEmbed x)) := by
  induction x using TensorProduct.inductionOn with
  | add _ _ hx hy => simp [map_add, hx, hy]
  | tmul s v =>
    let M := TensorProduct.mk ℂ SpinHalf fockSpanSubmodule s
    exact LinearMap.congr_fun (fockBasis.ext (f₁ := (sbToSpinHalfBoson.comp
      (dysonFockOnHalf κ γ δ)).comp M) (f₂ := ((dysonMapCLM κ γ δ hγ).toContinuousLinearMap
      |>.toLinearMap.comp (sbToSpinHalfBoson.comp fockEmbed)).comp M) fun n ↦ by
      simp [M, dysonFockOnHalf_def, dysonFockBasisVec_def, sbToSpinHalfBoson_def]) v
/-- Transformed partner Hamiltonian `h(t)` from eq. `(hermh)`. -/
noncomputable def dysonPartnerHam (R : Su2SpinOp Hs) (ωf ωb α β : ℂ) (κ κ' : ℝ)
    (γ δ γ' δ' : ℂ) : SpinBosonSchwartz Hs →ₗ[ℂ] SpinBosonSchwartz Hs :=
  (ωf + Complex.I * δ') • sbOp R.s0 (.id ℂ BosonSchwartz) + (ωb + Complex.I * γ') •
    sbOp (.id ℂ Hs) (squeezeQuadOp κ) + (α * Complex.exp (γ + δ)) • sbOp R.sp (bogoCreateOp κ) +
    (β * Complex.exp (-(γ + δ))) • sbOp R.sm (bogoAnnihilOp κ) + (Complex.I * ((κ' / 2 : ℝ) : ℂ))
      • sbOp (.id ℂ Hs) (bosonCreateOp.comp bosonCreateOp - bosonAnnihilOp.comp bosonAnnihilOp)
theorem dysonPartnerHam_def (R : Su2SpinOp Hs) (ωf ωb α β : ℂ) (κ κ' : ℝ) (γ δ γ' δ' : ℂ) :
    dysonPartnerHam R ωf ωb α β κ κ' γ δ γ' δ' = (ωf + Complex.I * δ') • sbOp R.s0 (.id ℂ _) +
      (ωb + Complex.I * γ') • sbOp (.id ℂ Hs) ((Real.cosh (2 * κ) : ℂ) • bosonNumberSchwartz -
        ((Real.sinh (2 * κ) / 2 : ℝ) : ℂ) • (bosonCreateOp.comp bosonCreateOp +
          bosonAnnihilOp.comp bosonAnnihilOp) + ((Real.sinh κ ^ 2 : ℝ) : ℂ) • .id ℂ _) +
      (α * Complex.exp (γ + δ)) • sbOp R.sp ((Real.cosh κ : ℂ) • bosonCreateOp -
        (Real.sinh κ : ℂ) • bosonAnnihilOp) + (β * Complex.exp (-(γ + δ))) • sbOp R.sm
        ((Real.cosh κ : ℂ) • bosonAnnihilOp - (Real.sinh κ : ℂ) • bosonCreateOp) +
      (Complex.I * ((κ' / 2 : ℝ) : ℂ)) • sbOp (.id ℂ Hs)
        (bosonCreateOp.comp bosonCreateOp - bosonAnnihilOp.comp bosonAnnihilOp) := by rfl
/-- Explicit time-derivative image `η̇(t) x` in `SpinBosonSchwartz Hs`. -/
noncomputable def dysonFockDeriv (R : Su2SpinOp Hs) (κ κ' : ℝ) (γ δ γ' δ' : ℂ) :
    (Hs ⊗[ℂ] fockSpanSubmodule) →ₗ[ℂ] SpinBosonSchwartz Hs :=
  (δ' • sbOp R.s0 (.id ℂ BosonSchwartz) + γ' • sbOp (.id ℂ Hs) (squeezeQuadOp κ) +
      (κ' : ℂ) • sbOp (.id ℂ Hs) bosonSqueezeGen).comp (dysonFockMap R κ γ δ)

theorem dysonFockMap_conj_schutteHam [CompleteSpace Hs] (R : Su2SpinOp Hs) (ωf ωb α β : ℂ)
    (κ : ℝ) (γ δ : ℂ) (x : Hs ⊗[ℂ] fockSpanSubmodule) :
    dysonFockMap R κ γ δ (schutteHamFock R ωf ωb α β x) =
      dysonPartnerHam R ωf ωb α β κ 0 γ δ 0 0 (dysonFockMap R κ γ δ x) := by
  have hs {A B : Hs →L[ℂ] Hs} (h : spinScale R δ ∘L A ∘L spinScale R (-δ) = B) s : spinScale R δ
      (A s) = B (spinScale R δ s) := by
    simpa [← spinScale_add_apply] using DFunLike.congr_fun h (spinScale R δ s)
  have hgN := fockExpNumber_comm_basis γ fockNumberOp 1 fun _ ↦ by
    simp only [one_smul, fockNumberOp, Basis.constr_basis, map_smul, fockExpNumber_basis]
    rw [smul_comm]
  have hgC := fockExpNumber_comm_basis γ fockCreateOp (Complex.exp γ) fun _ ↦ by
    simp only [fockCreateOp, Basis.constr_basis, map_smul, fockExpNumber_basis, smul_smul,
      Nat.cast_add, Nat.cast_one, mul_add, mul_one, Complex.exp_add]
    congr 1; ring
  have hgA := fockExpNumber_comm_basis γ fockAnnihilOp (Complex.exp (-γ)) fun n ↦ by
    cases n with
    | zero => simp [fockAnnihilOp]
    | succ m =>
      simp only [fockAnnihilOp, Basis.constr_basis, fockExpNumber_basis, map_smul, Nat.cast_add,
        Nat.add_sub_cancel, smul_smul, Nat.cast_one]
      rw [mul_left_comm (Complex.exp (-γ)), ← mul_assoc, ← Complex.exp_add,
        show γ * ((m : ℂ) + 1) + -γ = γ * m by ring, mul_comm]
  induction x using TensorProduct.inductionOn with
  | add _ _ hx hy => simp [map_add, hx, hy]
  | tmul _ _ =>
    simp only [schutteHamFock, LinearMap.add_apply, LinearMap.smul_apply, TensorProduct.map_tmul,
      LinearMap.id_apply, ContinuousLinearMap.coe_coe, ContinuousLinearMap.id_apply, map_add,
      map_smul, dysonFockMap, LinearMap.comp_apply, fockEmbed_tmul, sbOp_tmul, fockNumberOp_coe,
      fockCreateOp_coe, fockAnnihilOp_coe, hgN, hgC, hgA, one_smul, hs (spinScale_conj_s0 R δ),
      hs (spinScale_conj_sp R δ), hs (spinScale_conj_sm R δ), ContinuousLinearEquiv.coe_coe,
      squeeze_conj κ (B := squeezeQuadOp κ) (bosonSqueezeSchwartz_conj_numberSchwartz κ),
      squeeze_conj κ (B := bogoCreateOp κ) (bosonSqueezeSchwartz_conj_createOp κ),
      squeeze_conj κ (B := bogoAnnihilOp κ) (bosonSqueezeSchwartz_conj_annihilOp κ), smul_apply,
      TensorProduct.smul_tmul, TensorProduct.tmul_smul, dysonPartnerHam, mul_zero, add_zero,
      Complex.ofReal_zero, zero_div, zero_smul, smul_smul]
    rw [← Complex.exp_add, ← Complex.exp_add, ← neg_add]
theorem dysonPartnerHam_dysonFockMap [CompleteSpace Hs] (R : Su2SpinOp Hs) (ωf ωb α β : ℂ)
    (κ κ' : ℝ) (γ δ γ' δ' : ℂ) (x : Hs ⊗[ℂ] fockSpanSubmodule) :
    dysonPartnerHam R ωf ωb α β κ κ' γ δ γ' δ' (dysonFockMap R κ γ δ x) = dysonFockMap R κ γ δ
      (schutteHamFock R ωf ωb α β x) + Complex.I • dysonFockDeriv R κ κ' γ δ γ' δ' x := by
  rw [dysonFockMap_conj_schutteHam]; simp only [dysonPartnerHam, dysonFockDeriv,
    LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply, bosonSqueezeGen_def,
    sbOp_smul_right, smul_add, smul_smul, mul_zero, add_zero, Complex.ofReal_zero, zero_div,
    zero_smul, show Complex.I * ((κ' : ℂ) * (1 / 2 : ℂ)) = Complex.I * ((κ' / 2 : ℝ) : ℂ) by
      push_cast; ring, add_smul]; abel
private lemma tendsto_slope_tmul_L2 {u : ℝ → Hs} {v : ℝ → BosonSpace} {u' : Hs} {v' : BosonSpace}
    {t : ℝ} (hu : HasDerivAt u u' t) (hv : HasDerivAt v v' t) : Filter.Tendsto (slope (fun s ↦
      u s ⊗ₜ[ℂ] v s) t) (𝓝[≠] t) (𝓝 (u' ⊗ₜ[ℂ] v t + u t ⊗ₜ[ℂ] v')) :=
  ((((TensorProduct.mkL ℂ Hs BosonSpace).continuous₂.tendsto (u', v t)).comp
    ((hasDerivAt_iff_tendsto_slope.mp hu).prodMk_nhds (hv.continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds))).add (((TensorProduct.mkL ℂ Hs BosonSpace).continuous₂.tendsto
    (u t, v')).comp ((tendsto_const_nhds (x := u t)).prodMk_nhds
      (hasDerivAt_iff_tendsto_slope.mp hv)))).congr'
    (Filter.eventually_of_mem self_mem_nhdsWithin fun s _ ↦ by
      simp [slope_def_module, ← IsScalarTower.algebraMap_smul ℂ (s - t)⁻¹,
        TensorProduct.smul_tmul, TensorProduct.tmul_smul, ← smul_add, TensorProduct.sub_tmul,
        TensorProduct.tmul_sub])
private lemma tendsto_slope_add_L2 {f g : ℝ → Hs ⊗[ℂ] BosonSpace} {f' g' : Hs ⊗[ℂ] BosonSpace}
    {t : ℝ} (hf : Filter.Tendsto (slope f t) (𝓝[≠] t) (𝓝 f'))
    (hg : Filter.Tendsto (slope g t) (𝓝[≠] t) (𝓝 g')) : Filter.Tendsto (slope (fun s ↦
      f s + g s) t) (𝓝[≠] t) (𝓝 (f' + g')) := (hf.add hg).congr'
  (Filter.eventually_of_mem self_mem_nhdsWithin fun s _ ↦ by
    simp only [slope_def_module, ← smul_add, sub_add_sub_comm])
private lemma tendsto_slope_dysonFockBasis [CompleteSpace Hs] (R : Su2SpinOp Hs) {κ : ℝ → ℝ}
    {γ δ : ℝ → ℂ} {t κ' : ℝ} {γ' δ' : ℂ} (hκ : HasDerivAt κ κ' t) (hγ : HasDerivAt γ γ' t)
    (hδ : HasDerivAt δ δ' t) (sp : Hs) (n : ℕ) : Filter.Tendsto (slope (fun s ↦
      sbToL2 (dysonFockMap R (κ s) (γ s) (δ s) (sp ⊗ₜ[ℂ] fockBasis n))) t) (𝓝[≠] t)
      (𝓝 (sbToL2 (dysonFockDeriv R (κ t) κ' (γ t) (δ t) γ' δ' (sp ⊗ₜ[ℂ] fockBasis n)))) := by
  have hSN' : (squeezeQuadOp (κ t) (bosonSqueezeSchwartz (κ t) (hermiteSchwartzComplex n))).toLp
      2 volume = (n : ℂ) • bosonSqueezeLp (κ t) ((hermiteSchwartzComplex n).toLp 2 volume) := by
    rw [← squeeze_conj (κ t) (B := squeezeQuadOp (κ t))
      (bosonSqueezeSchwartz_conj_numberSchwartz (κ t))]; simp [toLp_smul]
  refine ((tendsto_slope_tmul_L2 (hasDerivAt_spinScale_apply R hδ sp) (((hγ.mul_const
    (n : ℂ)).cexp).smul (hasDerivAt_bosonSqueezeLp hκ (hermiteSchwartzComplex n)))).congr'
    (Filter.eventually_of_mem self_mem_nhdsWithin fun s _ ↦ by
      simp [slope_def_module, dysonFockBasisVec_def])).mono_right (le_of_eq (congrArg 𝓝 ?_))
  simp only [Pi.smul_apply', dysonFockDeriv, LinearMap.comp_apply, dysonFockMap_tmul_fockBasis,
    dysonFockBasisVec_def, LinearMap.add_apply, LinearMap.smul_apply, sbOp_tmul, hSN',
    ContinuousLinearMap.id_apply, map_add, map_smul, sbToL2_tmul, bosonSqueezeSchwartz_toLp,
    TensorProduct.smul_tmul, TensorProduct.tmul_smul, TensorProduct.tmul_add, smul_add, smul_smul]
  rw [mul_comm (Complex.exp _) δ', mul_comm (Complex.exp _) (κ' : ℂ), mul_assoc]; abel
theorem tendsto_slope_sbToL2_dysonFockMap [CompleteSpace Hs] (R : Su2SpinOp Hs) {κ : ℝ → ℝ}
    {γ δ : ℝ → ℂ} {t κ' : ℝ} {γ' δ' : ℂ} (hκ : HasDerivAt κ κ' t) (hγ : HasDerivAt γ γ' t)
    (hδ : HasDerivAt δ δ' t) (x : Hs ⊗[ℂ] fockSpanSubmodule) : Filter.Tendsto (slope (fun s ↦
      sbToL2 (dysonFockMap R (κ s) (γ s) (δ s) x)) t) (𝓝[≠] t) (𝓝 (sbToL2 (dysonFockDeriv R
      (κ t) κ' (γ t) (δ t) γ' δ' x))) := by
  induction x using TensorProduct.inductionOn with
  | add _ _ hx hy => simpa only [map_add] using tendsto_slope_add_L2 hx hy
  | tmul sp v =>
    obtain ⟨c, rfl⟩ := fockBasis.repr.symm.surjective v; induction c using Finsupp.induction with
    | zero => simp [slope_fun_def]
    | single_add n a c _ _ ih => simpa only [fockBasis.repr_symm_apply,
        Finsupp.linearCombination_single, map_add, TensorProduct.tmul_add, TensorProduct.tmul_smul,
        map_smul] using tendsto_slope_add_L2 (((tendsto_slope_dysonFockBasis R hκ hγ hδ sp
        n).const_smul a).congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun s _ ↦ by
        simp only [slope_def_module]; rw [← smul_sub, smul_comm a (s - t)⁻¹])) ih
/-- **Time-dependent Dyson equation** on `Hs ⊗[ℂ] fockSpanSubmodule`. -/
theorem timeDepDysonEquation [CompleteSpace Hs] (R : Su2SpinOp Hs) (ωf ωb α β : ℂ) {κ : ℝ → ℝ}
    {γ δ : ℝ → ℂ} {t κ' : ℝ} {γ' δ' : ℂ} (hκ : HasDerivAt κ κ' t) (hγ : HasDerivAt γ γ' t)
    (hδ : HasDerivAt δ δ' t) (x : Hs ⊗[ℂ] fockSpanSubmodule) : ∃ deriv_η : Hs ⊗[ℂ] BosonSpace,
      Filter.Tendsto (slope (fun s ↦ sbToL2 (dysonFockMap R (κ s) (γ s) (δ s) x)) t) (𝓝[≠] t)
        (𝓝 deriv_η) ∧ sbToL2 (dysonFockMap R (κ t) (γ t) (δ t) (schutteHamFock R ωf ωb α β x)) +
        Complex.I • deriv_η = sbToL2 (dysonPartnerHam R ωf ωb α β (κ t) κ' (γ t) (δ t) γ' δ'
          (dysonFockMap R (κ t) (γ t) (δ t) x)) := ⟨_, tendsto_slope_sbToL2_dysonFockMap R hκ hγ hδ
  x, by rw [← map_smul, ← map_add, ← dysonPartnerHam_dysonFockMap]⟩
/-- **Time-dependent Dyson equation** on `SpinHalfBoson` for `SpinHalf ⊗[ℂ] fockSpanSubmodule`. -/
theorem timeDepDysonEquationHalf (ωf ωb α β : ℂ) {κ : ℝ → ℝ} {γ δ : ℝ → ℂ} {t κ' : ℝ}
    {γ' δ' : ℂ} (hκ : HasDerivAt κ κ' t) (hγ : HasDerivAt γ γ' t) (hδ : HasDerivAt δ δ' t)
    (x : SpinHalf ⊗[ℂ] fockSpanSubmodule) : ∃ deriv_η : SpinHalfBoson, HasDerivAt (fun s ↦
      sbToSpinHalfBoson (dysonFockOnHalf (κ s) (γ s) (δ s) x)) deriv_η t ∧ sbToSpinHalfBoson
        (dysonFockOnHalf (κ t) (γ t) (δ t) (schutteHamFock spinHalfSu2 ωf ωb α β x)) +
        Complex.I • deriv_η = sbToSpinHalfBoson (dysonPartnerHam spinHalfSu2 ωf ωb α β (κ t) κ'
          (γ t) (δ t) γ' δ' (dysonFockOnHalf (κ t) (γ t) (δ t) x)) := by
  refine ⟨sbToSpinHalfBoson (dysonFockDeriv spinHalfSu2 (κ t) κ' (γ t) (δ t) γ' δ' x), ?_, ?_⟩
  · rw [hasDerivAt_iff_tendsto_slope, sbToSpinHalfBoson_def, LinearMap.comp_apply]
    refine ((spinHalfTensorEquiv.continuous.tendsto _).comp (tendsto_slope_sbToL2_dysonFockMap
      spinHalfSu2 hκ hγ hδ x)).congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun s _ ↦ ?_)
    dsimp only [Function.comp_def, slope_def_module, dysonFockOnHalf]
    rw [← IsScalarTower.algebraMap_smul ℂ, map_smul, map_sub,
      IsScalarTower.algebraMap_smul ℂ]; rfl
  · rw [dysonFockOnHalf_def, ← map_smul, ← map_add, ← dysonPartnerHam_dysonFockMap]
theorem timeDepDysonEquation_ketUp (ωf ωb α β : ℂ) {κ : ℝ → ℝ} {γ δ : ℝ → ℂ} {t κ' : ℝ}
    {γ' δ' : ℂ} (hκ : HasDerivAt κ κ' t) (hγ : HasDerivAt γ γ' t) (hδ : HasDerivAt δ δ' t)
    (n : ℕ) : ∃ dη : SpinHalfBoson, HasDerivAt (fun s ↦ sbToSpinHalfBoson (dysonFockOnHalf (κ s)
      (γ s) (δ s) (ketUpFock n))) dη t ∧ sbToSpinHalfBoson (dysonFockOnHalf (κ t) (γ t) (δ t)
      (schutteHamFock spinHalfSu2 ωf ωb α β (ketUpFock n))) + Complex.I • dη = sbToSpinHalfBoson
      (dysonPartnerHam spinHalfSu2 ωf ωb α β (κ t) κ' (γ t) (δ t) γ' δ' (dysonFockOnHalf (κ t)
        (γ t) (δ t) (ketUpFock n))) := timeDepDysonEquationHalf ωf ωb α β hκ hγ hδ (ketUpFock n)
theorem timeDepDysonEquation_ketDown (ωf ωb α β : ℂ) {κ : ℝ → ℝ} {γ δ : ℝ → ℂ} {t κ' : ℝ}
    {γ' δ' : ℂ} (hκ : HasDerivAt κ κ' t) (hγ : HasDerivAt γ γ' t) (hδ : HasDerivAt δ δ' t)
    (n : ℕ) : ∃ dη : SpinHalfBoson, HasDerivAt (fun s ↦ sbToSpinHalfBoson (dysonFockOnHalf (κ s)
      (γ s) (δ s) (ketDownFock n))) dη t ∧ sbToSpinHalfBoson (dysonFockOnHalf (κ t) (γ t) (δ t)
      (schutteHamFock spinHalfSu2 ωf ωb α β (ketDownFock n))) + Complex.I • dη = sbToSpinHalfBoson
      (dysonPartnerHam spinHalfSu2 ωf ωb α β (κ t) κ' (γ t) (δ t) γ' δ' (dysonFockOnHalf (κ t)
        (γ t) (δ t) (ketDownFock n))) := timeDepDysonEquationHalf ωf ωb α β hκ hγ hδ (ketDownFock n)
end FockCoreHam
end DysonEquation

/-! ## 5. Hermiticity Conditions, Choices I & II, and Cavity Drive -/
section HermiticityAndChoices
/-- Hermiticity conditions `(hermcond)`: `ω_f + i δ̇, ω_b + i γ̇ ∈ ℝ`, `β = α^* e^{2 Re(γ+δ)}`. -/
def IsHermCond (ωf ωb α β : ℂ) (_κ : ℝ) (γ δ γ' δ' : ℂ) : Prop :=
  (ωf + Complex.I * δ').im = 0 ∧ (ωb + Complex.I * γ').im = 0 ∧
    β = star α * Complex.exp (2 * ((γ.re + δ.re : ℝ) : ℂ))
@[simp] theorem isHermCond_iff (ωf ωb α β : ℂ) (κ : ℝ) (γ δ γ' δ' : ℂ) :
    IsHermCond ωf ωb α β κ γ δ γ' δ' ↔ (ωf + Complex.I * δ').im = 0 ∧
      (ωb + Complex.I * γ').im = 0 ∧
      β = star α * Complex.exp (2 * ((γ.re + δ.re : ℝ) : ℂ)) := by rfl

section HermHam
variable {Hs : Type*} [NormedAddCommGroup Hs] [InnerProductSpace ℂ Hs]
/-- Canonical Hermitian partner Hamiltonian `h(t)` for real `(af, ab, κ, κ')` and `g : ℂ`. -/
noncomputable def dysonPartnerHermHam (R : Su2SpinOp Hs) (af ab κ κ' : ℝ) (g : ℂ) :
    SpinBosonSchwartz Hs →ₗ[ℂ] SpinBosonSchwartz Hs :=
  (af : ℂ) • sbOp R.s0 (.id ℂ BosonSchwartz) + (ab : ℂ) • sbOp (.id ℂ Hs) (squeezeQuadOp κ) +
    g • sbOp R.sp (bogoCreateOp κ) + (star g) • sbOp R.sm (bogoAnnihilOp κ) +
    (Complex.I * ((κ' / 2 : ℝ) : ℂ)) • sbOp (.id ℂ Hs)
      (bosonCreateOp.comp bosonCreateOp - bosonAnnihilOp.comp bosonAnnihilOp)
theorem dysonPartnerHermHam_def (R : Su2SpinOp Hs) (af ab κ κ' : ℝ) (g : ℂ) :
    dysonPartnerHermHam R af ab κ κ' g = (af : ℂ) • sbOp R.s0 (.id ℂ _) + (ab : ℂ) •
      sbOp (.id ℂ Hs) ((Real.cosh (2 * κ) : ℂ) • bosonNumberSchwartz - ((Real.sinh (2 * κ) / 2
        : ℝ) : ℂ) • (bosonCreateOp.comp bosonCreateOp + bosonAnnihilOp.comp bosonAnnihilOp) +
        ((Real.sinh κ ^ 2 : ℝ) : ℂ) • .id ℂ _) + g • sbOp R.sp ((Real.cosh κ : ℂ) •
        bosonCreateOp - (Real.sinh κ : ℂ) • bosonAnnihilOp) + (star g) • sbOp R.sm
        ((Real.cosh κ : ℂ) • bosonAnnihilOp - (Real.sinh κ : ℂ) • bosonCreateOp) +
      (Complex.I * ((κ' / 2 : ℝ) : ℂ)) • sbOp (.id ℂ Hs)
        (bosonCreateOp.comp bosonCreateOp - bosonAnnihilOp.comp bosonAnnihilOp) := by rfl
theorem dysonPartnerHam_eq_hermHam_of_hermCond (R : Su2SpinOp Hs) {ωf ωb α β : ℂ} {κ κ' : ℝ}
    {γ δ γ' δ' : ℂ} (h : IsHermCond ωf ωb α β κ γ δ γ' δ') :
    dysonPartnerHam R ωf ωb α β κ κ' γ δ γ' δ' = dysonPartnerHermHam R
      (ωf + Complex.I * δ').re (ωb + Complex.I * γ').re κ κ' (α * Complex.exp (γ + δ)) := by
  have of_im {z : ℂ} (hz : z.im = 0) : z = (z.re : ℂ) := Complex.ext rfl (by simp [hz])
  have h3 : β * Complex.exp (-(γ + δ)) = star (α * Complex.exp (γ + δ)) := by
    rw [h.2.2, star_mul', mul_comm (star α), mul_assoc, mul_left_comm (Complex.exp _),
      ← Complex.exp_add, Complex.star_def, ← Complex.exp_conj]; congr 2
    apply Complex.ext <;> simp <;> ring
  rw [dysonPartnerHam, of_im h.1, of_im h.2.1, h3]; rfl
theorem dysonPartnerHermHam_isSymmetric [CompleteSpace Hs] (R : Su2SpinOp Hs) (af ab κ κ' : ℝ)
    (g : ℂ) (x y : SpinBosonSchwartz Hs) : ⟪sbToL2 x, sbToL2 (dysonPartnerHermHam R af ab κ κ' g
      y)⟫_ℂ = ⟪sbToL2 (dysonPartnerHermHam R af ab κ κ' g x), sbToL2 y⟫_ℂ := by
  have hB a b : ⟪a.toLp 2 volume, (bogoAnnihilOp κ b).toLp 2 volume⟫_ℂ =
      ⟪(bogoCreateOp κ a).toLp 2 volume, b.toLp 2 volume⟫_ℂ := by
    simp only [bogoAnnihilOp, bogoCreateOp, sub_apply, smul_apply, toLp_sub, toLp_smul,
      inner_sub_right, inner_sub_left, inner_smul_right, inner_smul_left, Complex.conj_ofReal,
      inner_toLp_bosonAnnihilOp_eq_createOp, inner_toLp_bosonCreateOp_eq_annihilOp]
  have hQ a b : ⟪a.toLp 2 volume, (squeezeQuadOp κ b).toLp 2 volume⟫_ℂ =
      ⟪(squeezeQuadOp κ a).toLp 2 volume, b.toLp 2 volume⟫_ℂ := by
    simp only [squeezeQuadOp, add_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, toLp_add, toLp_sub, toLp_smul, inner_add_right,
      inner_add_left, inner_sub_right, inner_sub_left, inner_smul_right, inner_smul_left,
      Complex.conj_ofReal, inner_toLp_bosonNumberSchwartz,
      inner_toLp_bosonCreateOp_eq_annihilOp, inner_toLp_bosonAnnihilOp_eq_createOp]
    ring
  have h1 := inner_sbToL2_sbOp R.s0 (.id ℂ _) (.id ℂ _) (fun _ _ ↦ rfl) x y
  have h2 := inner_sbToL2_sbOp (.id ℂ Hs) (squeezeQuadOp κ) (squeezeQuadOp κ) hQ x y
  have h4 a b := inner_sbToL2_sbOp R.sm (bogoCreateOp κ) (bogoAnnihilOp κ) hB a b
  rw [R.s0_adjoint] at h1; rw [ContinuousLinearMap.adjoint_id] at h2; rw [R.sm_adjoint] at h4
  have h3 := congrArg (starRingEnd ℂ) (h4 y x).symm; simp only [inner_conj_symm] at h3
  have h5 := inner_sbToL2_sbOp (.id ℂ Hs) ((-1 : ℂ) • bosonSqueezeGen) bosonSqueezeGen
    (fun a b ↦ by
      simp only [smul_apply, toLp_smul, inner_smul_left, map_neg, map_one, neg_one_mul]
      exact inner_toLp_bosonSqueezeGen a b) x y
  rw [ContinuousLinearMap.adjoint_id, sbOp_smul_right, LinearMap.smul_apply, map_smul,
    inner_smul_left, map_neg, map_one, neg_one_mul] at h5
  have hgen : bosonCreateOp.comp bosonCreateOp - bosonAnnihilOp.comp bosonAnnihilOp =
      (2 : ℂ) • bosonSqueezeGen := by rw [bosonSqueezeGen_def, smul_smul]; norm_num
  simp only [dysonPartnerHermHam, hgen, sbOp_smul_right, LinearMap.add_apply,
    LinearMap.smul_apply, map_add, map_smul, inner_add_right, inner_add_left, inner_smul_right,
    inner_smul_left, h1, h2, h3, h4 x y, h5, map_mul, Complex.conj_I, Complex.conj_ofReal,
    map_ofNat, Complex.star_def, RingHomCompTriple.comp_apply, RingHom.id_apply]; ring
theorem dysonPartnerHam_isSymmetric_of_hermCond [CompleteSpace Hs] (R : Su2SpinOp Hs)
    {ωf ωb α β : ℂ} {κ κ' : ℝ} {γ δ γ' δ' : ℂ} (h : IsHermCond ωf ωb α β κ γ δ γ' δ')
    (x y : SpinBosonSchwartz Hs) : ⟪sbToL2 x, sbToL2 (dysonPartnerHam R ωf ωb α β κ κ' γ δ γ' δ'
      y)⟫_ℂ = ⟪sbToL2 (dysonPartnerHam R ωf ωb α β κ κ' γ δ γ' δ' x), sbToL2 y⟫_ℂ := by
  rw [dysonPartnerHam_eq_hermHam_of_hermCond R h]
  exact dysonPartnerHermHam_isSymmetric R _ _ κ κ' _ x y
end HermHam
theorem hermCond_choiceI (ωb κ δ δ' : ℝ) (α γ γ' : ℂ) (hγ : γ.re = 0) (hγ' : γ'.re = 0) :
    IsHermCond (-(Complex.I * (δ' : ℂ))) (ωb : ℂ) α
        (star α * Complex.exp (2 * (δ : ℂ))) κ γ (δ : ℂ) γ' (δ' : ℂ) ∧
      ∃ η : SpinHalfBoson ≃L[ℂ] SpinHalfBoson, (∀ s n, η (spinHalfTensorEquiv (s ⊗ₜ[ℂ]
        TauCeti.hermiteFunctionLp ℂ n)) = spinHalfTensorEquiv (spinScale spinHalfSu2 (δ : ℂ) s
          ⊗ₜ[ℂ] (Complex.exp (γ * n) • bosonSqueezeLp κ (TauCeti.hermiteFunctionLp ℂ n)))) ∧
        (∀ s n, η.symm (spinHalfTensorEquiv (s ⊗ₜ[ℂ] bosonSqueezeLp κ (TauCeti.hermiteFunctionLp
          ℂ n))) = spinHalfTensorEquiv (spinScale spinHalfSu2 (-(δ : ℂ)) s ⊗ₜ[ℂ]
            (Complex.exp (-γ * n) • TauCeti.hermiteFunctionLp ℂ n))) :=
  ⟨⟨by simp, by simp [hγ'], by simp [hγ]⟩, ⟨dysonMapCLM κ γ (δ : ℂ) hγ,
    dysonMapCLM_tensor κ γ (δ : ℂ) hγ, dysonMapCLM_symm_tensor κ γ (δ : ℂ) hγ⟩⟩
theorem hermCond_choiceII (ωf κ γ γ' : ℝ) (α δ δ' : ℂ) (hδ : δ.re = 0) (hδ' : δ'.re = 0) :
    IsHermCond (ωf : ℂ) (-(Complex.I * (γ' : ℂ))) α (star α * Complex.exp (2 * (γ : ℂ))) κ
      (γ : ℂ) δ (γ' : ℂ) δ' := ⟨by simp [hδ'], by simp, by simp [hδ]⟩
theorem choiceII_bounded_iff (κ γ : ℝ) (δ : ℂ) : ((∃ η : SpinHalfBoson →L[ℂ] SpinHalfBoson,
    ∀ (s : SpinHalf) (n : ℕ), η (spinHalfTensorEquiv (s ⊗ₜ[ℂ] TauCeti.hermiteFunctionLp ℂ n)) =
      spinHalfTensorEquiv (spinScale spinHalfSu2 δ s ⊗ₜ[ℂ] (Complex.exp ((γ : ℂ) * n) •
        bosonSqueezeLp κ (TauCeti.hermiteFunctionLp ℂ n)))) ∧ (∃ ηinv : SpinHalfBoson →L[ℂ]
    SpinHalfBoson, ∀ (s : SpinHalf) (n : ℕ), ηinv (spinHalfTensorEquiv (s ⊗ₜ[ℂ] bosonSqueezeLp κ
      (TauCeti.hermiteFunctionLp ℂ n))) = spinHalfTensorEquiv (spinScale spinHalfSu2 (-δ) s ⊗ₜ[ℂ]
        (Complex.exp (-(γ : ℂ) * n) • TauCeti.hermiteFunctionLp ℂ n)))) ↔ γ = 0 := by
  simpa using exists_clm_dysonMap_and_inv_iff κ (γ : ℂ) δ
theorem choiceI_nonunitary_nonhermitian_witness :
    let η := dysonMapCLM 1 0 1 rfl; let H := schutteHamHalf (-Complex.I) 1 1 (Complex.exp 2)
    IsHermCond (-Complex.I) 1 1 (Complex.exp 2) 1 0 1 0 1 ∧ ‖η (ketUp 0)‖ ≠ ‖ketUp 0‖ ∧
      ⟪sbToSpinHalfBoson (ketUpSchwartz 0), sbToSpinHalfBoson (H (ketUpSchwartz 0))⟫_ℂ ≠
        ⟪sbToSpinHalfBoson (H (ketUpSchwartz 0)), sbToSpinHalfBoson (ketUpSchwartz 0)⟫_ℂ := by
  refine ⟨⟨by simp, by simp, by simp⟩, ?_, ?_⟩
  · rw [← spinHalfTensorEquiv_spinUp_hermite 0, dysonMapCLM_tensor, spinHalfScale_spinUp]
    simp [norm_smul, Complex.norm_exp, Real.exp_eq_one_iff]
  · have hH : schutteHamHalf (-Complex.I) 1 1 (Complex.exp 2) (ketUpSchwartz 0) = (-Complex.I / 2)
        • ketUpSchwartz 0 := by
      simp [schutteHamHalf_apply, schutteHam_apply, ketUpSchwartz_def, TensorProduct.smul_tmul,
        smul_smul, div_eq_mul_inv]
    rw [hH, map_smul, inner_smul_right, inner_smul_left, sbToSpinHalfBoson_ketUpSchwartz,
      inner_ketUp_ketUp]; simp [Complex.ext_iff, Complex.div_re, Complex.div_im]; norm_num
/-- Parametric cavity drive term `i (χ/2) (b†² - b²)` on `BosonSchwartz`. -/
noncomputable def cavityDriveBoson (χ : ℝ) : BosonSchwartz →L[ℂ] BosonSchwartz :=
  (Complex.I * ((χ / 2 : ℝ) : ℂ)) •
    (bosonCreateOp.comp bosonCreateOp - bosonAnnihilOp.comp bosonAnnihilOp)
theorem cavityDriveBoson_def (χ : ℝ) : cavityDriveBoson χ = (Complex.I * ((χ / 2 : ℝ) : ℂ)) •
    (bosonCreateOp.comp bosonCreateOp - bosonAnnihilOp.comp bosonAnnihilOp) := by rfl
@[simp] theorem cavityDriveBoson_apply (χ : ℝ) (f : BosonSchwartz) : cavityDriveBoson χ f =
    (Complex.I * ((χ / 2 : ℝ) : ℂ)) • (bosonCreateOp (bosonCreateOp f) -
      bosonAnnihilOp (bosonAnnihilOp f)) := by rfl
theorem cavityDriveBoson_eq_anticommXP (χ : ℝ) : cavityDriveBoson χ = ((χ / 2 : ℝ) : ℂ) •
    (bosonPosOp.comp bosonMomOp + bosonMomOp.comp bosonPosOp) := by
  rw [cavityDriveBoson_def, mul_comm Complex.I, ← smul_smul, I_mul_createSq_sub_annihilSq]
end HermiticityAndChoices

/-! ## 6. Physical Metric and Time-Dependent Quasi-Hermiticity -/
section PhysicalMetric
private lemma spinHalfBoson_ext_tensor {A B : SpinHalfBoson →L[ℂ] SpinHalfBoson}
    (h : ∀ s ψ, A (spinHalfTensorEquiv (s ⊗ₜ[ℂ] ψ)) = B (spinHalfTensorEquiv (s ⊗ₜ[ℂ] ψ))) :
    A = B := ContinuousLinearMap.ext fun x ↦ by
  obtain ⟨u, rfl⟩ := spinHalfTensorEquiv.surjective x
  induction u using TensorProduct.inductionOn with
  | tmul s ψ => exact h s ψ | add _ _ hx hy => simp only [map_add] at hx hy ⊢; rw [hx, hy]
theorem spinHalfBosonMap_comp (A₁ A₂ : SpinHalf →L[ℂ] SpinHalf)
    (B₁ B₂ : BosonSpace →L[ℂ] BosonSpace) :
    spinHalfBosonMap A₁ B₁ ∘L spinHalfBosonMap A₂ B₂ = spinHalfBosonMap (A₁ ∘L A₂) (B₁ ∘L B₂) :=
  spinHalfBoson_ext_tensor fun _ _ ↦ by simp [spinHalfBosonMap_tensor]
theorem spinHalfBosonMap_id_id : spinHalfBosonMap (.id ℂ SpinHalf) (.id ℂ BosonSpace) = 1 :=
  spinHalfBoson_ext_tensor fun _ _ ↦ by simp [spinHalfBosonMap_tensor]
theorem sbToSpinHalfBoson_sbOp (A : SpinHalf →L[ℂ] SpinHalf) (B : BosonSchwartz →L[ℂ] BosonSchwartz)
    (BL : BosonSpace →L[ℂ] BosonSpace) (hB : ∀ f : BosonSchwartz, (B f).toLp 2 volume =
      BL (f.toLp 2 volume)) (x : SpinBosonSchwartz SpinHalf) :
    sbToSpinHalfBoson (sbOp A B x) = spinHalfBosonMap A BL (sbToSpinHalfBoson x) := by
  induction x using TensorProduct.inductionOn with
  | tmul s f => refine PiLp.ext fun _ ↦ ?_; simp [sbOp_tmul, sbToSpinHalfBoson_def, hB f]
  | add _ _ hx hy => simp only [map_add, hx, hy]
/-- Physical metric operator `ρ = η† η` on `SpinHalfBoson` for `Re(γ) = 0`. -/
noncomputable def dysonMetricCLM (κ : ℝ) (γ δ : ℂ) (hγ : γ.re = 0) :
    SpinHalfBoson →L[ℂ] SpinHalfBoson :=
  (dysonMapCLM κ γ δ hγ).toContinuousLinearMap.adjoint ∘L
    (dysonMapCLM κ γ δ hγ).toContinuousLinearMap
theorem dysonMetricCLM_def (κ : ℝ) (γ δ : ℂ) (hγ : γ.re = 0) : dysonMetricCLM κ γ δ hγ =
    (dysonMapCLM κ γ δ hγ).toContinuousLinearMap.adjoint ∘L
      (dysonMapCLM κ γ δ hγ).toContinuousLinearMap := by rfl
@[simp] theorem dysonMetricCLM_apply (κ : ℝ) (γ δ : ℂ) (hγ : γ.re = 0) (φ : SpinHalfBoson) :
    dysonMetricCLM κ γ δ hγ φ = (dysonMapCLM κ γ δ hγ).toContinuousLinearMap.adjoint
      ((dysonMapCLM κ γ δ hγ) φ) := by rfl
private lemma dysonMapCLM_toCLM (κ : ℝ) (γ δ : ℂ) (hγ : γ.re = 0) :
    (dysonMapCLM κ γ δ hγ).toContinuousLinearMap = spinHalfBosonMap (spinScale spinHalfSu2 δ)
      (liCLM (bosonSqueezeLp κ) ∘L liCLM (bosonExpNumberUnitary γ hγ)) := by rfl
theorem dysonMetricCLM_eq (κ : ℝ) (γ δ : ℂ) (hγ : γ.re = 0) : dysonMetricCLM κ γ δ hγ =
    spinHalfBosonMap (spinScale spinHalfSu2 (2 * (δ.re : ℂ))) (.id ℂ BosonSpace) := by
  rw [dysonMetricCLM_def, dysonMapCLM_toCLM, spinHalfBosonMap_adjoint, spinHalfBosonMap_comp,
    spinScale_adjoint, ← spinScale_add, add_comm (star δ), Complex.star_def, Complex.add_conj,
    ContinuousLinearMap.adjoint_comp, LinearIsometryEquiv.adjoint_eq_symm,
    LinearIsometryEquiv.adjoint_eq_symm, show (liCLM (bosonExpNumberUnitary γ hγ).symm ∘L
      liCLM (bosonSqueezeLp κ).symm) ∘L (liCLM (bosonSqueezeLp κ) ∘L
        liCLM (bosonExpNumberUnitary γ hγ)) = .id ℂ BosonSpace from
      ContinuousLinearMap.ext fun _ ↦ by simp [liCLM], Complex.ofReal_mul, Complex.ofReal_ofNat]
theorem dysonMetricCLM_inner_eq (κ : ℝ) (γ δ : ℂ) (hγ : γ.re = 0) (φ ψ : SpinHalfBoson) :
    ⟪dysonMapCLM κ γ δ hγ φ, dysonMapCLM κ γ δ hγ ψ⟫_ℂ = ⟪φ, dysonMetricCLM κ γ δ hγ ψ⟫_ℂ :=
  (ContinuousLinearMap.adjoint_inner_right _ φ ((dysonMapCLM κ γ δ hγ) ψ)).symm
theorem dysonMetricCLM_isSelfAdjoint (κ : ℝ) (γ δ : ℂ) (hγ : γ.re = 0) :
    IsSelfAdjoint (dysonMetricCLM κ γ δ hγ) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun φ ψ ↦ by
    change ⟪dysonMetricCLM κ γ δ hγ φ, ψ⟫_ℂ = ⟪φ, dysonMetricCLM κ γ δ hγ ψ⟫_ℂ
    rw [← dysonMetricCLM_inner_eq, dysonMetricCLM_apply, ContinuousLinearMap.adjoint_inner_left]
    rfl
theorem dysonMetricCLM_isPosDefMetric (κ : ℝ) (γ δ : ℂ) (hγ : γ.re = 0) {φ : SpinHalfBoson}
    (hφ : φ ≠ 0) : 0 < (⟪φ, dysonMetricCLM κ γ δ hγ φ⟫_ℂ).re := by
  rw [← dysonMetricCLM_inner_eq, inner_self_eq_norm_sq_to_K]
  have hnz : dysonMapCLM κ γ δ hγ φ ≠ 0 :=
    fun h0 ↦ hφ ((dysonMapCLM κ γ δ hγ).injective (by simpa using h0))
  norm_cast; exact sq_pos_of_pos (norm_pos_iff.mpr hnz)
theorem dysonMetricCLM_comp_inv (κ : ℝ) (γ δ : ℂ) (hγ : γ.re = 0) :
    ∃ ρinv : SpinHalfBoson →L[ℂ] SpinHalfBoson,
      ρinv = spinHalfBosonMap (spinScale spinHalfSu2 (-(2 * (δ.re : ℂ)))) (.id ℂ BosonSpace) ∧
        dysonMetricCLM κ γ δ hγ ∘L ρinv = 1 ∧ ρinv ∘L dysonMetricCLM κ γ δ hγ = 1 :=
  ⟨_, rfl,
    spinHalfBoson_ext_tensor fun _ _ ↦ by simp [dysonMetricCLM_eq, ← spinScale_add_apply],
    spinHalfBoson_ext_tensor fun _ _ ↦ by simp [dysonMetricCLM_eq, ← spinScale_add_apply]⟩

section QuasiHermiticity
variable {Hs : Type*} [NormedAddCommGroup Hs] [InnerProductSpace ℂ Hs]
/-- Formal adjoint `H†(t)` of the Schütte–Da Providência Hamiltonian on `SpinBosonSchwartz Hs`. -/
noncomputable def schutteHamAdjoint (R : Su2SpinOp Hs) (ωf ωb α β : ℂ) :
    SpinBosonSchwartz Hs →ₗ[ℂ] SpinBosonSchwartz Hs :=
  schutteHam R (star ωf) (star ωb) (star β) (star α)
theorem schutteHamAdjoint_def (R : Su2SpinOp Hs) (ωf ωb α β : ℂ) : schutteHamAdjoint R ωf ωb α β
    = schutteHam R (star ωf) (star ωb) (star β) (star α) := by rfl
@[simp] theorem schutteHamAdjoint_apply (R : Su2SpinOp Hs) (ωf ωb α β : ℂ)
    (x : SpinBosonSchwartz Hs) : schutteHamAdjoint R ωf ωb α β x = (star ωf) • sbOp R.s0 (.id ℂ _)
    x + (star ωb) • sbOp (.id ℂ Hs) bosonNumberSchwartz x + (star β) • sbOp R.sp bosonCreateOp x
    + (star α) • sbOp R.sm bosonAnnihilOp x := by rfl
theorem inner_sbToL2_schutteHam [CompleteSpace Hs] (R : Su2SpinOp Hs) (ωf ωb α β : ℂ)
    (x y : SpinBosonSchwartz Hs) : ⟪sbToL2 (schutteHam R ωf ωb α β x), sbToL2 y⟫_ℂ =
      ⟪sbToL2 x, sbToL2 (schutteHamAdjoint R ωf ωb α β y)⟫_ℂ := by
  have h1 := (inner_sbToL2_sbOp R.s0 (.id ℂ _) (.id ℂ _) (fun _ _ ↦ rfl) x y).symm
  have h2 := (inner_sbToL2_sbOp (.id ℂ Hs) _ _ inner_toLp_bosonNumberSchwartz x y).symm
  have h3 := (inner_sbToL2_sbOp R.sm _ _ inner_toLp_bosonAnnihilOp_eq_createOp x y).symm
  have h4 := (inner_sbToL2_sbOp R.sp _ _ inner_toLp_bosonCreateOp_eq_annihilOp x y).symm
  rw [R.s0_adjoint] at h1; rw [ContinuousLinearMap.adjoint_id] at h2
  rw [R.sm_adjoint] at h3; rw [R.sp_adjoint] at h4
  simp only [schutteHam, schutteHamAdjoint, LinearMap.add_apply, LinearMap.smul_apply, map_add,
    map_smul, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, h1, h2, h3, h4,
    Complex.star_def]; ring
/-- Metric operator `ρ(t) = exp(2 δ_R S₀) ⊗ I` on `SpinBosonSchwartz Hs`. -/
noncomputable def dysonMetricSchwartz (R : Su2SpinOp Hs) (δR : ℝ) :
    SpinBosonSchwartz Hs →ₗ[ℂ] SpinBosonSchwartz Hs :=
  sbOp (spinScale R (2 * (δR : ℂ))) (.id ℂ BosonSchwartz)
theorem dysonMetricSchwartz_def (R : Su2SpinOp Hs) (δR : ℝ) : dysonMetricSchwartz R δR =
    sbOp (spinScale R (2 * (δR : ℂ))) (.id ℂ BosonSchwartz) := by rfl
/-- Time derivative `ρ̇(t) = 2 δ_R' exp(2 δ_R S₀) S₀ ⊗ I` on `SpinBosonSchwartz Hs`. -/
noncomputable def dysonMetricDerivSchwartz (R : Su2SpinOp Hs) (δR δR' : ℝ) :
    SpinBosonSchwartz Hs →ₗ[ℂ] SpinBosonSchwartz Hs :=
  (2 * (δR' : ℂ)) • sbOp (spinScale R (2 * (δR : ℂ)) ∘L R.s0) (.id ℂ BosonSchwartz)
theorem dysonMetricDerivSchwartz_def (R : Su2SpinOp Hs) (δR δR' : ℝ) :
    dysonMetricDerivSchwartz R δR δR' =
      (2 * (δR' : ℂ)) • sbOp (spinScale R (2 * (δR : ℂ)) ∘L R.s0) (.id ℂ BosonSchwartz) := by rfl
/-- Time-dependent quasi-Hermiticity relation `H†(t) ρ(t) - ρ(t) H(t) = i ρ̇(t)` on
`SpinBosonSchwartz Hs`. -/
theorem schutteHamAdjoint_comp_dysonMetricSchwartz_sub [CompleteSpace Hs] (R : Su2SpinOp Hs)
    {ωf ωb α β : ℂ} {κ γI δR δI γI' δR' δI' : ℝ}
    (h : IsHermCond ωf ωb α β κ (Complex.I * (γI : ℂ)) ((δR : ℂ) + Complex.I * (δI : ℂ))
      (Complex.I * (γI' : ℂ)) ((δR' : ℂ) + Complex.I * (δI' : ℂ))) :
    (schutteHamAdjoint R ωf ωb α β).comp (dysonMetricSchwartz R δR) -
      (dysonMetricSchwartz R δR).comp (schutteHam R ωf ωb α β) =
        Complex.I • dysonMetricDerivSchwartz R δR δR' := by
  have h1' : ωf.im + δR' = 0 := by simpa using h.1
  have h2' : ωb.im = 0 := by simpa using h.2.1
  have h3 : β = star α * Complex.exp (2 * (δR : ℂ)) := by simpa [add_zero] using h.2.2
  have hωf' : star ωf = ωf + 2 * Complex.I * (δR' : ℂ) := by apply Complex.ext <;> simp; linarith
  have hωb : star ωb = ωb := by apply Complex.ext <;> simp; linarith
  have hsp s : spinScale R (2 * (δR : ℂ)) (R.sp s) =
      Complex.exp (2 * (δR : ℂ)) • R.sp (spinScale R (2 * (δR : ℂ)) s) := by
    simpa [← spinScale_add_apply] using
      DFunLike.congr_fun (spinScale_conj_sp R (2 * (δR : ℂ))) (spinScale R (2 * (δR : ℂ)) s)
  have hsm s : spinScale R (2 * (δR : ℂ)) (R.sm s) =
      Complex.exp (-(2 * (δR : ℂ))) • R.sm (spinScale R (2 * (δR : ℂ)) s) := by
    simpa [← spinScale_add_apply] using
      DFunLike.congr_fun (spinScale_conj_sm R (2 * (δR : ℂ))) (spinScale R (2 * (δR : ℂ)) s)
  have hs0 s : spinScale R (2 * (δR : ℂ)) (R.s0 s) = R.s0 (spinScale R (2 * (δR : ℂ)) s) := by
    simpa [← spinScale_add_apply] using
      DFunLike.congr_fun (spinScale_conj_s0 R (2 * (δR : ℂ))) (spinScale R (2 * (δR : ℂ)) s)
  have hstarβ : star β = α * Complex.exp (2 * (δR : ℂ)) := by
    rw [h3, star_mul', star_star, Complex.star_def, ← Complex.exp_conj]
    congr 2; apply Complex.ext <;> simp
  have hβe : β * Complex.exp (-(2 * (δR : ℂ))) = star α := by
    rw [h3, mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
  apply TensorProduct.ext'; intro s f
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, schutteHamAdjoint,
    schutteHam, dysonMetricSchwartz, dysonMetricDerivSchwartz, LinearMap.add_apply, sbOp_tmul,
    ContinuousLinearMap.id_apply, map_add, map_smul, ContinuousLinearMap.comp_apply, hωb, hs0,
    hsp, hsm, TensorProduct.smul_tmul, TensorProduct.tmul_smul, smul_smul, sub_eq_iff_eq_add]
  rw [hstarβ, hβe, hωf', add_smul, show 2 * Complex.I * (δR' : ℂ) =
    Complex.I * (2 * (δR' : ℂ)) by ring]; abel
end QuasiHermiticity

private noncomputable def spinHalfBosonSpinCLM :
    (SpinHalf →L[ℂ] SpinHalf) →L[ℂ] (SpinHalfBoson →L[ℂ] SpinHalfBoson) :=
  LinearMap.mkContinuous
    { toFun := fun A ↦ spinHalfBosonMap A (.id ℂ BosonSpace),
      map_add' := fun _ _ ↦ spinHalfBoson_ext_tensor fun _ _ ↦ by
        simp [spinHalfBosonMap_tensor, TensorProduct.add_tmul],
      map_smul' := fun _ _ ↦ spinHalfBoson_ext_tensor fun _ _ ↦ by
        simp [spinHalfBosonMap_tensor, TensorProduct.smul_tmul, map_smul] }
    4 fun A ↦ ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun φ ↦ by
      let T := spinHalfBosonMap A (.id ℂ BosonSpace) φ
      have hcoord (i : Fin 2) : T i = A spinUp i • φ 0 + A spinDown i • φ 1 := by
        have hφ : φ = spinHalfTensorEquiv (spinUp ⊗ₜ[ℂ] φ 0 + spinDown ⊗ₜ[ℂ] φ 1) := by
          apply spinHalfTensorEquiv.symm.injective; simp
        rw [show T = spinHalfBosonMap A (.id ℂ BosonSpace) φ from rfl, hφ, map_add, map_add,
          spinHalfBosonMap_tensor, spinHalfBosonMap_tensor, ContinuousLinearMap.id_apply,
          PiLp.add_apply]; simp
      have hpt (s : SpinHalf) (hs : ‖s‖ = 1) (j i : Fin 2) : ‖A s i • φ j‖ ≤ ‖A‖ * ‖φ‖ := by
        rw [norm_smul]; exact mul_le_mul ((PiLp.norm_apply_le (A s) i).trans (by
          simpa [hs] using A.le_opNorm s)) (PiLp.norm_apply_le φ j) (norm_nonneg _)
          (norm_nonneg _)
      have hterm (i : Fin 2) : ‖T i‖ ≤ 2 * ‖A‖ * ‖φ‖ := by
        rw [hcoord i]; exact (norm_add_le _ _).trans (by
          linarith [hpt spinUp norm_spinUp 0 i, hpt spinDown norm_spinDown 1 i])
      have hsq : ‖T‖ ^ 2 ≤ (4 * ‖A‖ * ‖φ‖) ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
        nlinarith [hterm 0, hterm 1, norm_nonneg (T 0), norm_nonneg (T 1), norm_nonneg A,
          norm_nonneg φ]
      exact le_of_sq_le_sq hsq (by positivity)
private noncomputable def clmToRealCLM :
    (SpinHalfBoson →L[ℂ] SpinHalfBoson) →L[ℝ] (SpinHalfBoson →L[ℝ] SpinHalfBoson) :=
  LinearMap.mkContinuous
    { toFun := fun T ↦ T.restrictScalars ℝ,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 fun T ↦ ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ by
      change ‖T x‖ ≤ 1 * ‖T‖ * ‖x‖; rw [one_mul]; exact T.le_opNorm x
theorem hasDerivAt_dysonMetricCLM {κ : ℝ → ℝ} {γ δ : ℝ → ℂ} {t δR' : ℝ}
    (hγ : ∀ s, (γ s).re = 0) (hδR : HasDerivAt (fun s ↦ (δ s).re) δR' t) :
    HasDerivAt (fun s ↦ dysonMetricCLM (κ s) (γ s) (δ s) (hγ s)) ((2 * (δR' : ℂ)) •
      spinHalfBosonMap (spinScale spinHalfSu2 (2 * ((δ t).re : ℂ)) ∘L spinHalfSu2.s0)
        (.id ℂ BosonSpace)) t := by
  rw [show (fun s ↦ dysonMetricCLM (κ s) (γ s) (δ s) (hγ s)) = fun s ↦ spinHalfBosonSpinCLM
    (spinScale spinHalfSu2 (2 * ((δ s).re : ℂ))) from funext fun s ↦ dysonMetricCLM_eq _ _ _ _]
  exact ((spinHalfBosonSpinCLM.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_spinScale spinHalfSu2
      ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hδR).const_mul 2))).congr_deriv
    (by change spinHalfBosonSpinCLM _ = _; rw [map_smul]; rfl)
/-- Conservation of the physical inner product `⟪φ(t), ρ(t) ψ(t)⟫_ℂ` (derivative vanishes). -/
theorem dysonMetricCLM_inner_deriv_eq_zero {ωf ωb α β : ℝ → ℂ} {κ : ℝ → ℝ}
    {γ δ γ' δ' : ℝ → ℂ} {t : ℝ} (hγ : ∀ s, (γ s).re = 0) (hγ' : (γ' t).re = 0)
    (hδR : HasDerivAt (fun s ↦ (δ s).re) (δ' t).re t)
    (hherm : IsHermCond (ωf t) (ωb t) (α t) (β t) (κ t) (γ t) (δ t) (γ' t) (δ' t))
    {φ ψ : ℝ → SpinBosonSchwartz SpinHalf}
    (hφ_diff : DifferentiableAt ℝ (fun s ↦ sbToSpinHalfBoson (φ s)) t)
    (hψ_diff : DifferentiableAt ℝ (fun s ↦ sbToSpinHalfBoson (ψ s)) t)
    (hφ_eq : Complex.I • deriv (fun s ↦ sbToSpinHalfBoson (φ s)) t =
      sbToSpinHalfBoson (schutteHamHalf (ωf t) (ωb t) (α t) (β t) (φ t)))
    (hψ_eq : Complex.I • deriv (fun s ↦ sbToSpinHalfBoson (ψ s)) t =
      sbToSpinHalfBoson (schutteHamHalf (ωf t) (ωb t) (α t) (β t) (ψ t))) :
    deriv (fun s ↦ ⟪sbToSpinHalfBoson (φ s),
      dysonMetricCLM (κ s) (γ s) (δ s) (hγ s) (sbToSpinHalfBoson (ψ s))⟫_ℂ) t = 0 := by
  let ρ : ℝ → SpinHalfBoson →L[ℂ] SpinHalfBoson := fun s ↦ dysonMetricCLM (κ s) (γ s) (δ s) (hγ s)
  let ρ' : SpinHalfBoson →L[ℂ] SpinHalfBoson := (2 * ((δ' t).re : ℂ)) • spinHalfBosonMap
    (spinScale spinHalfSu2 (2 * ((δ t).re : ℂ)) ∘L spinHalfSu2.s0) (.id ℂ BosonSpace)
  have hρψ : HasDerivAt (fun s ↦ ρ s (sbToSpinHalfBoson (ψ s))) (ρ' (sbToSpinHalfBoson (ψ t)) +
      ρ t (deriv (fun s ↦ sbToSpinHalfBoson (ψ s)) t)) t :=
    (clmToRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_dysonMetricCLM hγ hδR)).clm_apply
      hψ_diff.hasDerivAt
  have hmul : Complex.I * deriv (fun s ↦ ⟪sbToSpinHalfBoson (φ s),
      ρ s (sbToSpinHalfBoson (ψ s))⟫_ℂ) t = 0 := by
    rw [(hφ_diff.hasDerivAt.inner ℂ hρψ).deriv, inner_add_right, mul_add, mul_add]
    have h1 : Complex.I * ⟪sbToSpinHalfBoson (φ t), ρ' (sbToSpinHalfBoson (ψ t))⟫_ℂ =
        ⟪sbToSpinHalfBoson (φ t), sbToSpinHalfBoson (Complex.I • dysonMetricDerivSchwartz
          spinHalfSu2 (δ t).re (δ' t).re (ψ t))⟫_ℂ := by
      rw [← inner_smul_right, map_smul, dysonMetricDerivSchwartz_def, LinearMap.smul_apply,
        map_smul, sbToSpinHalfBoson_sbOp _ (.id ℂ BosonSchwartz) (.id ℂ BosonSpace) (fun _ ↦ rfl),
        smul_apply]
    have h2 : Complex.I * ⟪sbToSpinHalfBoson (φ t), ρ t (deriv (fun s ↦ sbToSpinHalfBoson (ψ s))
        t)⟫_ℂ = ⟪sbToSpinHalfBoson (φ t), sbToSpinHalfBoson ((dysonMetricSchwartz spinHalfSu2
          (δ t).re).comp (schutteHam spinHalfSu2 (ωf t) (ωb t) (α t) (β t)) (ψ t))⟫_ℂ := by
      rw [← inner_smul_right, ← map_smul, hψ_eq, LinearMap.comp_apply, dysonMetricSchwartz_def,
        sbToSpinHalfBoson_sbOp _ (.id ℂ BosonSchwartz) (.id ℂ BosonSpace) (fun _ ↦ rfl)]
      dsimp only [ρ]; rw [dysonMetricCLM_eq]; rfl
    have h3 : Complex.I * ⟪deriv (fun s ↦ sbToSpinHalfBoson (φ s)) t, ρ t (sbToSpinHalfBoson
        (ψ t))⟫_ℂ = -⟪sbToSpinHalfBoson (φ t), sbToSpinHalfBoson ((schutteHamAdjoint spinHalfSu2
          (ωf t) (ωb t) (α t) (β t)).comp (dysonMetricSchwartz spinHalfSu2 (δ t).re) (ψ t))⟫_ℂ := by
      have hc : ⟪Complex.I • deriv (fun s ↦ sbToSpinHalfBoson (φ s)) t, ρ t (sbToSpinHalfBoson
          (ψ t))⟫_ℂ = -Complex.I * ⟪deriv (fun s ↦ sbToSpinHalfBoson (φ s)) t,
          ρ t (sbToSpinHalfBoson (ψ t))⟫_ℂ := by rw [inner_smul_left, Complex.conj_I]
      rw [hφ_eq, schutteHamHalf_apply] at hc
      have hadj : ⟪sbToSpinHalfBoson (schutteHam spinHalfSu2 (ωf t) (ωb t) (α t) (β t) (φ t)),
            ρ t (sbToSpinHalfBoson (ψ t))⟫_ℂ = ⟪sbToSpinHalfBoson (φ t), sbToSpinHalfBoson
            ((schutteHamAdjoint spinHalfSu2 (ωf t) (ωb t) (α t) (β t)).comp
            (dysonMetricSchwartz spinHalfSu2 (δ t).re) (ψ t))⟫_ℂ := by
        dsimp only [ρ]; rw [LinearMap.comp_apply, dysonMetricCLM_eq, dysonMetricSchwartz_def,
          ← sbToSpinHalfBoson_sbOp _ (.id ℂ BosonSchwartz) (.id ℂ BosonSpace) (fun _ ↦ rfl),
          inner_sbToSpinHalfBoson, inner_sbToSpinHalfBoson, inner_sbToL2_schutteHam]
      rw [show (Complex.I : ℂ) = -(-Complex.I) from (neg_neg _).symm, neg_mul, ← hc, hadj]
    have hh_conv : IsHermCond (ωf t) (ωb t) (α t) (β t) (κ t) (Complex.I * ((γ t).im : ℂ))
        (((δ t).re : ℂ) + Complex.I * ((δ t).im : ℂ)) (Complex.I * ((γ' t).im : ℂ))
        (((δ' t).re : ℂ) + Complex.I * ((δ' t).im : ℂ)) := by
      convert hherm <;> simp [Complex.ext_iff, hγ t, hγ']
    have hqh := DFunLike.congr_fun
      (schutteHamAdjoint_comp_dysonMetricSchwartz_sub spinHalfSu2 hh_conv) (ψ t)
    simp only [LinearMap.sub_apply] at hqh
    have hsub : Complex.I • dysonMetricDerivSchwartz spinHalfSu2 (δ t).re (δ' t).re (ψ t) +
        ((dysonMetricSchwartz spinHalfSu2 (δ t).re).comp (schutteHam spinHalfSu2 (ωf t) (ωb t)
          (α t) (β t))) (ψ t) - ((schutteHamAdjoint spinHalfSu2 (ωf t) (ωb t) (α t) (β t)).comp
          (dysonMetricSchwartz spinHalfSu2 (δ t).re)) (ψ t) = 0 := by
      rw [← LinearMap.smul_apply, ← hqh]; abel
    rw [h1, h2, h3, ← inner_add_right, ← sub_eq_add_neg, ← inner_sub_right, ← map_add, ← map_sub,
      hsub, map_zero, inner_zero_right]
  exact (mul_eq_zero.mp hmul).resolve_left Complex.I_ne_zero
/-- Conservation of `⟪φ(t), ρ(t) ψ(t)⟫_ℂ` on an open connected interval. -/
theorem dysonMetricCLM_inner_const {ωf ωb α β : ℝ → ℂ} {κ : ℝ → ℝ} {γ δ γ' δ' : ℝ → ℂ}
    {I : Set ℝ} (hI : IsOpen I) (hIconn : IsPreconnected I) (hγ : ∀ s, (γ s).re = 0)
    (hγ' : ∀ t ∈ I, (γ' t).re = 0) (hδR : ∀ t ∈ I, HasDerivAt (fun s ↦ (δ s).re) (δ' t).re t)
    (hherm : ∀ t ∈ I, IsHermCond (ωf t) (ωb t) (α t) (β t) (κ t) (γ t) (δ t) (γ' t) (δ' t))
    {φ ψ : ℝ → SpinBosonSchwartz SpinHalf}
    (hφ_diff : DifferentiableOn ℝ (fun s ↦ sbToSpinHalfBoson (φ s)) I)
    (hψ_diff : DifferentiableOn ℝ (fun s ↦ sbToSpinHalfBoson (ψ s)) I)
    (hφ_eq : ∀ t ∈ I, Complex.I • deriv (fun s ↦ sbToSpinHalfBoson (φ s)) t =
      sbToSpinHalfBoson (schutteHamHalf (ωf t) (ωb t) (α t) (β t) (φ t)))
    (hψ_eq : ∀ t ∈ I, Complex.I • deriv (fun s ↦ sbToSpinHalfBoson (ψ s)) t =
      sbToSpinHalfBoson (schutteHamHalf (ωf t) (ωb t) (α t) (β t) (ψ t)))
    {t t₀ : ℝ} (ht : t ∈ I) (ht₀ : t₀ ∈ I) :
    ⟪sbToSpinHalfBoson (φ t),
        dysonMetricCLM (κ t) (γ t) (δ t) (hγ t) (sbToSpinHalfBoson (ψ t))⟫_ℂ =
      ⟪sbToSpinHalfBoson (φ t₀),
        dysonMetricCLM (κ t₀) (γ t₀) (δ t₀) (hγ t₀) (sbToSpinHalfBoson (ψ t₀))⟫_ℂ :=
  hI.is_const_of_deriv_eq_zero hIconn (fun s hs ↦ (((hφ_diff s hs).differentiableAt
    (hI.mem_nhds hs)).hasDerivAt.inner ℂ ((clmToRealCLM.hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_dysonMetricCLM (κ := κ) hγ (hδR s hs))).clm_apply
      ((hψ_diff s hs).differentiableAt (hI.mem_nhds hs)).hasDerivAt)).differentiableAt
    |>.differentiableWithinAt) (fun s hs ↦ dysonMetricCLM_inner_deriv_eq_zero hγ (hγ' s hs)
    (hδR s hs) (hherm s hs) ((hφ_diff s hs).differentiableAt (hI.mem_nhds hs))
    ((hψ_diff s hs).differentiableAt (hI.mem_nhds hs)) (hφ_eq s hs) (hψ_eq s hs)) ht ht₀
end PhysicalMetric

/-! ## 7. Polar Decomposition and Boundedness -/
section PolarDecomposition
/-- Unitary factor `U = S_κ e^{i γ_I N} e^{i δ_I S₀}` of the polar decomposition on
`SpinHalfBoson`. -/
noncomputable def dysonPolarUnitary (κ γI δI : ℝ) : SpinHalfBoson ≃ₗᵢ[ℂ] SpinHalfBoson :=
  (dysonMapCLM κ (Complex.I * (γI : ℂ)) (Complex.I * (δI : ℂ))
    (by simp)).toLinearEquiv.isometryOfInner fun x y ↦ by
    change ⟪dysonMapCLM κ (Complex.I * (γI : ℂ)) (Complex.I * (δI : ℂ)) (by simp) x,
      dysonMapCLM κ (Complex.I * (γI : ℂ)) (Complex.I * (δI : ℂ)) (by simp) y⟫_ℂ = ⟪x, y⟫_ℂ
    rw [dysonMetricCLM_inner_eq, dysonMetricCLM_eq, show spinScale spinHalfSu2
      (2 * ((Complex.I * (δI : ℂ)).re : ℂ)) = .id ℂ SpinHalf from by simp [spinScale_zero]; rfl,
      spinHalfBosonMap_id_id, one_apply_eq_self]
theorem dysonPolarUnitary_def (κ γI δI : ℝ) (x : SpinHalfBoson) : dysonPolarUnitary κ γI δI x =
    dysonMapCLM κ (Complex.I * (γI : ℂ)) (Complex.I * (δI : ℂ)) (by simp) x := by rfl
@[simp] theorem dysonPolarUnitary_tensor (κ γI δI : ℝ) (s : SpinHalf) (ψ : BosonSpace) :
    dysonPolarUnitary κ γI δI (spinHalfTensorEquiv (s ⊗ₜ[ℂ] ψ)) =
      spinHalfTensorEquiv (spinScale spinHalfSu2 (Complex.I * (δI : ℂ)) s ⊗ₜ[ℂ]
        bosonSqueezeLp κ (bosonExpNumberUnitary (Complex.I * (γI : ℂ)) (by simp) ψ)) := by
  change spinHalfBosonMap _ _ _ = _; simp [liCLM]
/-- Positive-definite polar factor `Ω = e^{δ_R S₀} ⊗ I` on `SpinHalfBoson` for `γ_R = 0`. -/
noncomputable def dysonPolarPositiveCLM (δR : ℝ) : SpinHalfBoson →L[ℂ] SpinHalfBoson :=
  spinHalfBosonMap (spinScale spinHalfSu2 (δR : ℂ)) (.id ℂ BosonSpace)
theorem dysonPolarPositiveCLM_def (δR : ℝ) : dysonPolarPositiveCLM δR =
    spinHalfBosonMap (spinScale spinHalfSu2 (δR : ℂ)) (.id ℂ BosonSpace) := by rfl
@[simp] theorem dysonPolarPositiveCLM_tensor (δR : ℝ) (s : SpinHalf) (ψ : BosonSpace) :
    dysonPolarPositiveCLM δR (spinHalfTensorEquiv (s ⊗ₜ[ℂ] ψ)) = spinHalfTensorEquiv
      (spinScale spinHalfSu2 (δR : ℂ) s ⊗ₜ[ℂ] ψ) := by simp [dysonPolarPositiveCLM_def]
/-- Bounded positive factor `Ω = e^{δ_R S₀} ⊗ e^{γ_R N}` on `SpinHalfBoson` for `γ_R ≤ 0`. -/
noncomputable def dysonPolarPositiveBounded (γR δR : ℝ) (hγ : γR ≤ 0) :
    SpinHalfBoson →L[ℂ] SpinHalfBoson := spinHalfBosonMap (spinScale spinHalfSu2 (δR : ℂ))
  (bosonExpNumberCLM (γR : ℂ) (by simpa using hγ))
theorem dysonPolarPositiveBounded_def (γR δR : ℝ) (hγ : γR ≤ 0) : dysonPolarPositiveBounded γR δR
    hγ = spinHalfBosonMap (spinScale spinHalfSu2 (δR : ℂ))
      (bosonExpNumberCLM (γR : ℂ) (by simpa using hγ)) := by rfl
theorem dysonPolarPositiveBounded_zero_left (δR : ℝ) :
    dysonPolarPositiveBounded 0 δR le_rfl = dysonPolarPositiveCLM δR :=
  spinHalfBoson_ext_tensor fun _ ψ ↦ by simp [dysonPolarPositiveBounded_def,
    dysonPolarPositiveCLM_def, show bosonExpNumberCLM (0 : ℂ) (by simp) ψ = ψ from
      (TauCeti.hermiteHilbertBasis ℂ).repr.injective (by ext n; simp)]
theorem dysonMapCLM_eq_polar (κ : ℝ) (γ δ : ℂ) (hγ : γ.re = 0) :
    (dysonMapCLM κ γ δ hγ).toContinuousLinearMap =
      (dysonPolarUnitary κ γ.im δ.im).toContinuousLinearEquiv.toContinuousLinearMap ∘L
        dysonPolarPositiveCLM δ.re :=
  spinHalfBoson_ext_tensor fun _ ψ ↦ by
    have hγeq : Complex.I * (γ.im : ℂ) = γ := by apply Complex.ext <;> simp [hγ]
    have hδeq : Complex.I * (δ.im : ℂ) + (δ.re : ℂ) = δ := by
      linear_combination Complex.re_add_im δ
    have hbu : bosonExpNumberUnitary (Complex.I * (γ.im : ℂ)) (by simp) ψ =
        bosonExpNumberUnitary γ hγ ψ := (TauCeti.hermiteHilbertBasis ℂ).repr.injective (by
      ext n
      change (TauCeti.hermiteHilbertBasis ℂ).repr (bosonExpNumberCLM (Complex.I * (γ.im : ℂ))
          (by simp) ψ) n = (TauCeti.hermiteHilbertBasis ℂ).repr (bosonExpNumberCLM γ hγ.le ψ) n
      simp [hγeq])
    simp [dysonMapCLM_toCLM, dysonPolarUnitary_tensor, dysonPolarPositiveCLM_tensor,
      ← spinScale_add_apply, hδeq, hbu, liCLM]
theorem dysonPolarPositiveCLM_isSelfAdjoint (δR : ℝ) :
    IsSelfAdjoint (dysonPolarPositiveCLM δR) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun x y ↦ by
    change ⟪dysonPolarPositiveCLM δR x, y⟫_ℂ = ⟪x, dysonPolarPositiveCLM δR y⟫_ℂ
    rw [← ContinuousLinearMap.adjoint_inner_right, dysonPolarPositiveCLM_def,
      spinHalfBosonMap_adjoint, spinScale_adjoint, ContinuousLinearMap.adjoint_id,
      Complex.star_def, Complex.conj_ofReal]
theorem dysonPolarPositiveCLM_isPosDefMetric (δR : ℝ) {x : SpinHalfBoson} (hx : x ≠ 0) :
    0 < (⟪x, dysonPolarPositiveCLM δR x⟫_ℂ).re := by
  let Ωh := dysonPolarPositiveCLM (δR / 2)
  have hsq : dysonPolarPositiveCLM δR = Ωh ∘L Ωh := by
    dsimp only [Ωh]; rw [dysonPolarPositiveCLM_def, dysonPolarPositiveCLM_def,
      spinHalfBosonMap_comp, ContinuousLinearMap.id_comp, ← spinScale_add]; congr 2; push_cast; ring
  have hsym : ⟪x, Ωh (Ωh x)⟫_ℂ = ⟪Ωh x, Ωh x⟫_ℂ :=
    ((ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
      (dysonPolarPositiveCLM_isSelfAdjoint (δR / 2))) x (Ωh x)).symm
  have hnz : Ωh x ≠ 0 := fun h0 ↦ hx <| by
    have hinv : spinHalfBosonMap (spinScale spinHalfSu2 (-((δR / 2 : ℝ) : ℂ))) (.id ℂ BosonSpace)
        (Ωh x) = x := by
      dsimp only [Ωh]; rw [← ContinuousLinearMap.comp_apply, dysonPolarPositiveCLM_def,
        spinHalfBosonMap_comp, ContinuousLinearMap.id_comp, spinScale_neg_comp]
      exact DFunLike.congr_fun spinHalfBosonMap_id_id x
    rwa [h0, map_zero, eq_comm] at hinv
  rw [hsq, ContinuousLinearMap.comp_apply, hsym, inner_self_eq_norm_sq_to_K]
  norm_cast; exact sq_pos_of_pos (norm_pos_iff.mpr hnz)
theorem dysonMetricCLM_eq_polar_sq (κ : ℝ) (γ δ : ℂ) (hγ : γ.re = 0) :
    dysonMetricCLM κ γ δ hγ = dysonPolarPositiveCLM δ.re ∘L dysonPolarPositiveCLM δ.re := by
  rw [dysonMetricCLM_eq, dysonPolarPositiveCLM_def, spinHalfBosonMap_comp,
    ContinuousLinearMap.id_comp, ← spinScale_add, two_mul]
theorem dysonFockMap_polar {Hs : Type*} [NormedAddCommGroup Hs] [InnerProductSpace ℂ Hs]
    [CompleteSpace Hs] (R : Su2SpinOp Hs) (κ : ℝ) (γ δ : ℂ) :
    dysonFockMap R κ γ δ = ((sbOp (spinScale R (Complex.I * (δ.im : ℂ)))
      (bosonSqueezeSchwartz κ).toContinuousLinearMap).comp (fockEmbed.comp (TensorProduct.map
        LinearMap.id (fockExpNumber (Complex.I * (γ.im : ℂ)))))).comp (TensorProduct.map
      (spinScale R (δ.re : ℂ)).toLinearMap (fockExpNumber (γ.re : ℂ))) := by
  apply TensorProduct.ext'; intro s v; let M := TensorProduct.mk ℂ Hs fockSpanSubmodule s
  refine LinearMap.congr_fun (fockBasis.ext (f₁ := (dysonFockMap R κ γ δ).comp M)
    (f₂ := (((sbOp (spinScale R (Complex.I * (δ.im : ℂ)))
      (bosonSqueezeSchwartz κ).toContinuousLinearMap).comp (fockEmbed.comp (TensorProduct.map
        LinearMap.id (fockExpNumber (Complex.I * (γ.im : ℂ)))))).comp (TensorProduct.map
      (spinScale R (δ.re : ℂ)).toLinearMap (fockExpNumber (γ.re : ℂ)))).comp M) fun n ↦ ?_) v
  simp only [M, LinearMap.comp_apply, TensorProduct.mk_apply, dysonFockMap_tmul_fockBasis,
    dysonFockBasisVec_def, TensorProduct.map_tmul, ContinuousLinearMap.coe_coe,
    fockExpNumber_basis, map_smul, fockEmbed_tmul, Submodule.coe_smul, fockBasis_apply,
    sbOp_tmul, LinearMap.id_apply, ← spinScale_add_apply,
    show Complex.I * (δ.im : ℂ) + (δ.re : ℂ) = δ by linear_combination Complex.re_add_im δ]
  rw [smul_smul, ← Complex.exp_add, show (γ.re : ℂ) * (n : ℂ) + Complex.I * (γ.im : ℂ) * (n : ℂ)
    = γ * (n : ℂ) by linear_combination (n : ℂ) * Complex.re_add_im γ]; rfl
theorem dysonFockMap_polar_eq_comp {Hs : Type*} [NormedAddCommGroup Hs]
    [InnerProductSpace ℂ Hs] [CompleteSpace Hs] (R : Su2SpinOp Hs) (κ : ℝ) (γ δ : ℂ) :
    dysonFockMap R κ γ δ = (dysonFockMap R κ (Complex.I * (γ.im : ℂ)) (Complex.I *
      (δ.im : ℂ))).comp (TensorProduct.map (spinScale R (δ.re : ℂ)).toLinearMap
        (fockExpNumber (γ.re : ℂ))) := dysonFockMap_polar R κ γ δ
end PolarDecomposition
end Papers.arxiv_2605_20019
