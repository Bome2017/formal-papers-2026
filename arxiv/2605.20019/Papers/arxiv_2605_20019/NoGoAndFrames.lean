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
public import Papers.arxiv_2605_20019.NonSqueezeSpectrum
public import Papers.arxiv_2605_20019.DysonMap
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Enlarged Dyson Map No-Go Proposition and Unitary Squeezing Frames

Formalizes Sections 3 and 4 of `MovingBoundRev.tex` under standard Lean axioms: the enlarged
number-squeeze-number Ansatz $\eta_{\mathrm{g}} = e^{\gamma N} S_\kappa e^{\tau N} e^{\delta S_0}$,
its metric $\rho_{\mathrm{g}}$, BCH conjugation and Hermiticity pair conditions, the no-go
proposition forcing $\gamma_{\mathrm{R}} = \tau_{\mathrm{R}} = 0$, the unitary squeezing frame
identity, propagator equivalence and uniqueness, the transported invariant $Q_\kappa(t)$, and
absence of final intersector transitions for closed squeezing-frame protocols.
-/

public section
namespace Papers.arxiv_2605_20019
open MeasureTheory Module
open scoped InnerProductSpace SchwartzMap TensorProduct ENNReal Topology

private lemma spinHalfBoson_ext_tensor {A B : SpinHalfBoson →L[ℂ] SpinHalfBoson}
    (h : ∀ s ψ, A (spinHalfTensorEquiv (s ⊗ₜ[ℂ] ψ)) = B (spinHalfTensorEquiv (s ⊗ₜ[ℂ] ψ))) :
    A = B := ContinuousLinearMap.ext fun x ↦ by
  obtain ⟨u, rfl⟩ := spinHalfTensorEquiv.surjective x
  induction u using TensorProduct.inductionOn with
  | tmul s ψ => exact h s ψ
  | add _ _ hx hy => simp only [map_add] at hx hy ⊢; rw [hx, hy]

private lemma hermiteSpan_dense :
    Dense (Submodule.span ℂ (Set.range (TauCeti.hermiteFunctionLp ℂ)) : Set BosonSpace) := by
  have hr : Set.range (TauCeti.hermiteHilbertBasis ℂ) = Set.range (TauCeti.hermiteFunctionLp ℂ) :=
    by ext x; simp [TauCeti.coe_hermiteHilbertBasis]
  have htop : (Submodule.span ℂ (Set.range (TauCeti.hermiteFunctionLp ℂ))).topologicalClosure =
      ⊤ := by rw [← hr]; exact (TauCeti.hermiteHilbertBasis ℂ).dense_span
  intro x; rw [← Submodule.topologicalClosure_coe, SetLike.mem_coe, htop]; trivial

/-! ## 1. Enlarged Dyson Ansatz, Transformed Interaction, and No-Go Proposition (§3) -/

section EnlargedDysonNoGo
section EnlargedOps
variable {Hs : Type*} [NormedAddCommGroup Hs] [InnerProductSpace ℂ Hs]

/-- Spin-up transformed interaction $\eta_{\mathrm{g}}(\alpha S_+ b^\dagger)\eta_{\mathrm{g}}^{-1}$.
-/
noncomputable def enlargedTransIntPlus (R : Su2SpinOp Hs) (α : ℂ) (κ : ℝ) (γ τ δ : ℂ) :
    SpinBosonSchwartz Hs →ₗ[ℂ] SpinBosonSchwartz Hs :=
  (α * Complex.exp (δ + τ + γ) * (Real.cosh κ : ℂ)) • sbOp R.sp bosonCreateOp -
    (α * Complex.exp (δ + τ - γ) * (Real.sinh κ : ℂ)) • sbOp R.sp bosonAnnihilOp
theorem enlargedTransIntPlus_def (R : Su2SpinOp Hs) (α : ℂ) (κ : ℝ) (γ τ δ : ℂ) :
    enlargedTransIntPlus R α κ γ τ δ =
      (α * Complex.exp (δ + τ + γ) * (Real.cosh κ : ℂ)) • sbOp R.sp bosonCreateOp -
        (α * Complex.exp (δ + τ - γ) * (Real.sinh κ : ℂ)) • sbOp R.sp bosonAnnihilOp := by rfl

/-- Spin-down transformed interaction $\eta_{\mathrm{g}}(\beta S_- b)\eta_{\mathrm{g}}^{-1}$. -/
noncomputable def enlargedTransIntMinus (R : Su2SpinOp Hs) (β : ℂ) (κ : ℝ) (γ τ δ : ℂ) :
    SpinBosonSchwartz Hs →ₗ[ℂ] SpinBosonSchwartz Hs :=
  (β * Complex.exp (-(δ + τ + γ)) * (Real.cosh κ : ℂ)) • sbOp R.sm bosonAnnihilOp -
    (β * Complex.exp (-(δ + τ - γ)) * (Real.sinh κ : ℂ)) • sbOp R.sm bosonCreateOp
theorem enlargedTransIntMinus_def (R : Su2SpinOp Hs) (β : ℂ) (κ : ℝ) (γ τ δ : ℂ) :
    enlargedTransIntMinus R β κ γ τ δ =
      (β * Complex.exp (-(δ + τ + γ)) * (Real.cosh κ : ℂ)) • sbOp R.sm bosonAnnihilOp -
        (β * Complex.exp (-(δ + τ - γ)) * (Real.sinh κ : ℂ)) • sbOp R.sm bosonCreateOp := by rfl

/-- Full transformed linear interaction under $\eta_{\mathrm{g}}$. -/
noncomputable def enlargedTransInt (R : Su2SpinOp Hs) (α β : ℂ) (κ : ℝ) (γ τ δ : ℂ) :
    SpinBosonSchwartz Hs →ₗ[ℂ] SpinBosonSchwartz Hs :=
  enlargedTransIntPlus R α κ γ τ δ + enlargedTransIntMinus R β κ γ τ δ
theorem enlargedTransInt_def (R : Su2SpinOp Hs) (α β : ℂ) (κ : ℝ) (γ τ δ : ℂ) :
    enlargedTransInt R α β κ γ τ δ =
      (α * Complex.exp (δ + τ + γ) * (Real.cosh κ : ℂ)) • sbOp R.sp bosonCreateOp -
        (α * Complex.exp (δ + τ - γ) * (Real.sinh κ : ℂ)) • sbOp R.sp bosonAnnihilOp +
        ((β * Complex.exp (-(δ + τ + γ)) * (Real.cosh κ : ℂ)) • sbOp R.sm bosonAnnihilOp -
          (β * Complex.exp (-(δ + τ - γ)) * (Real.sinh κ : ℂ)) • sbOp R.sm bosonCreateOp) := by
  rfl

private noncomputable def expQuadOp (κ : ℝ) (γ : ℂ) : BosonSchwartz →L[ℂ] BosonSchwartz :=
  (Real.cosh (2 * κ) : ℂ) • bosonNumberSchwartz - ((Real.sinh (2 * κ) / 2 : ℝ) : ℂ) •
    (Complex.exp (2 * γ) • bosonCreateOp.comp bosonCreateOp +
      Complex.exp (-2 * γ) • bosonAnnihilOp.comp bosonAnnihilOp) +
    ((Real.sinh κ ^ 2 : ℝ) : ℂ) • .id ℂ _

/-- Full transformed Hamiltonian $\eta_{\mathrm{g}} H \eta_{\mathrm{g}}^{-1} +
i\dot{\eta}_{\mathrm{g}}\eta_{\mathrm{g}}^{-1}$ for the enlarged Ansatz. -/
noncomputable def enlargedTransHam (R : Su2SpinOp Hs) (ωf ωb α β : ℂ) (κ κ' : ℝ)
    (γ τ δ γ' τ' δ' : ℂ) : SpinBosonSchwartz Hs →ₗ[ℂ] SpinBosonSchwartz Hs :=
  (ωf + Complex.I * δ') • sbOp R.s0 (.id ℂ BosonSchwartz) +
    (Complex.I * γ') • sbOp (.id ℂ Hs) bosonNumberSchwartz +
    (ωb + Complex.I * τ') • sbOp (.id ℂ Hs) (expQuadOp κ γ) +
    (Complex.I * ((κ' / 2 : ℝ) : ℂ)) • sbOp (.id ℂ Hs)
      (Complex.exp (2 * γ) • bosonCreateOp.comp bosonCreateOp -
        Complex.exp (-2 * γ) • bosonAnnihilOp.comp bosonAnnihilOp) +
    enlargedTransInt R α β κ γ τ δ
theorem enlargedTransHam_def (R : Su2SpinOp Hs) (ωf ωb α β : ℂ) (κ κ' : ℝ)
    (γ τ δ γ' τ' δ' : ℂ) : enlargedTransHam R ωf ωb α β κ κ' γ τ δ γ' τ' δ' =
      (ωf + Complex.I * δ') • sbOp R.s0 (.id ℂ BosonSchwartz) + (Complex.I * γ') •
        sbOp (.id ℂ Hs) bosonNumberSchwartz + (ωb + Complex.I * τ') • sbOp (.id ℂ Hs)
        ((Real.cosh (2 * κ) : ℂ) • bosonNumberSchwartz - ((Real.sinh (2 * κ) / 2 : ℝ) : ℂ) •
          (Complex.exp (2 * γ) • bosonCreateOp.comp bosonCreateOp + Complex.exp (-2 * γ) •
            bosonAnnihilOp.comp bosonAnnihilOp) + ((Real.sinh κ ^ 2 : ℝ) : ℂ) • .id ℂ _) +
        (Complex.I * ((κ' / 2 : ℝ) : ℂ)) • sbOp (.id ℂ Hs) (Complex.exp (2 * γ) •
          bosonCreateOp.comp bosonCreateOp - Complex.exp (-2 * γ) •
          bosonAnnihilOp.comp bosonAnnihilOp) + enlargedTransInt R α β κ γ τ δ := by rfl

theorem enlargedTransHam_kappa_zero (R : Su2SpinOp Hs) (ωf ωb α β : ℂ) (κ' : ℝ)
    (γ τ δ γ' τ' δ' : ℂ) : enlargedTransHam R ωf ωb α β 0 κ' γ τ δ γ' τ' δ' =
      (ωf + Complex.I * δ') • sbOp R.s0 (.id ℂ BosonSchwartz) + (ωb + Complex.I * (γ' + τ')) •
        sbOp (.id ℂ Hs) bosonNumberSchwartz + (Complex.I * ((κ' / 2 : ℝ) : ℂ)) • sbOp (.id ℂ Hs)
        (Complex.exp (2 * γ) • bosonCreateOp.comp bosonCreateOp - Complex.exp (-2 * γ) •
          bosonAnnihilOp.comp bosonAnnihilOp) + enlargedTransInt R α β 0 γ τ δ := by
  rw [enlargedTransHam_def]
  have h0 : (Real.cosh (2 * (0 : ℝ)) : ℂ) • bosonNumberSchwartz -
      ((Real.sinh (2 * (0 : ℝ)) / 2 : ℝ) : ℂ) • (Complex.exp (2 * γ) •
        bosonCreateOp.comp bosonCreateOp + Complex.exp (-2 * γ) •
        bosonAnnihilOp.comp bosonAnnihilOp) +
      ((Real.sinh (0 : ℝ) ^ 2 : ℝ) : ℂ) • .id ℂ BosonSchwartz = bosonNumberSchwartz := by simp
  rw [h0, add_assoc ((ωf + Complex.I * δ') • sbOp R.s0 (.id ℂ BosonSchwartz)), ← add_smul,
    show Complex.I * γ' + (ωb + Complex.I * τ') = ωb + Complex.I * (γ' + τ') by ring]

theorem enlargedTransHam_gamma_zero (R : Su2SpinOp Hs) (ωf ωb α β : ℂ) (κ κ' : ℝ)
    (τ δ τ' δ' : ℂ) : enlargedTransHam R ωf ωb α β κ κ' 0 τ δ 0 τ' δ' =
      dysonPartnerHam R ωf ωb α β κ κ' τ δ τ' δ' := by
  apply TensorProduct.ext'; intro s f
  simp only [enlargedTransHam_def, dysonPartnerHam_def, enlargedTransInt_def, LinearMap.add_apply,
    LinearMap.sub_apply, LinearMap.smul_apply, sbOp_tmul, sub_apply, add_apply, smul_apply,
    mul_zero, zero_smul, add_zero, sub_zero, Complex.exp_zero, one_smul, TensorProduct.tmul_sub,
    TensorProduct.tmul_smul, smul_sub, smul_smul]
  rw [show δ + τ = τ + δ from add_comm δ τ]; module
end EnlargedOps

section EnlargedConjugation
variable {Hs : Type*} [NormedAddCommGroup Hs] [InnerProductSpace ℂ Hs]

/-- Algebraic annihilation operator on `fockSpanSubmodule`. -/
noncomputable def fockCoreAnnihilOp : fockSpanSubmodule →ₗ[ℂ] fockSpanSubmodule :=
  fockBasis.constr ℂ fun n ↦ (Real.sqrt (n : ℝ) : ℂ) • fockBasis (n - 1)
/-- Algebraic creation operator on `fockSpanSubmodule`. -/
noncomputable def fockCoreCreateOp : fockSpanSubmodule →ₗ[ℂ] fockSpanSubmodule :=
  fockBasis.constr ℂ fun n ↦ (Real.sqrt ((n : ℝ) + 1) : ℂ) • fockBasis (n + 1)
private lemma fockSubtype_eq {A : fockSpanSubmodule →ₗ[ℂ] fockSpanSubmodule}
    {B : BosonSchwartz →L[ℂ] BosonSchwartz}
    (h : ∀ n, (A (fockBasis n)).1 = B (hermiteSchwartzComplex n)) (v : fockSpanSubmodule) :
    (A v).1 = B v.1 := LinearMap.congr_fun (fockBasis.ext (f₁ := fockSpanSubmodule.subtype.comp A)
  (f₂ := B.toLinearMap.comp fockSpanSubmodule.subtype) fun n ↦ by simpa using h n) v
theorem fockCoreAnnihilOp_coe (v : fockSpanSubmodule) :
    (fockCoreAnnihilOp v).1 = bosonAnnihilOp v.1 :=
  fockSubtype_eq (fun _ ↦ by simp [fockCoreAnnihilOp]) v
theorem fockCoreCreateOp_coe (v : fockSpanSubmodule) :
    (fockCoreCreateOp v).1 = bosonCreateOp v.1 :=
  fockSubtype_eq (fun _ ↦ by simp [fockCoreCreateOp]) v
private lemma fockExpNumber_comm_basis (γ : ℂ) (A : fockSpanSubmodule →ₗ[ℂ] fockSpanSubmodule)
    (c : ℂ) (h : ∀ n, fockExpNumber γ (A (fockBasis n)) = c • A (fockExpNumber γ (fockBasis n)))
    (v : fockSpanSubmodule) : fockExpNumber γ (A v) = c • A (fockExpNumber γ v) :=
  LinearMap.congr_fun (fockBasis.ext (f₁ := (fockExpNumber γ).comp A)
    (f₂ := (c • A).comp (fockExpNumber γ)) fun n ↦ by simpa using h n) v
private lemma fockExpNumber_fockCoreCreateOp (γ : ℂ) (v : fockSpanSubmodule) :
    fockExpNumber γ (fockCoreCreateOp v) =
      Complex.exp γ • fockCoreCreateOp (fockExpNumber γ v) :=
  fockExpNumber_comm_basis γ fockCoreCreateOp (Complex.exp γ) (fun n ↦ by
    simp only [fockCoreCreateOp, Basis.constr_basis, map_smul, fockExpNumber_basis, smul_smul,
      Nat.cast_add, Nat.cast_one, mul_add, mul_one, Complex.exp_add]; congr 1; ring) v
private lemma fockExpNumber_fockCoreAnnihilOp (γ : ℂ) (v : fockSpanSubmodule) :
    fockExpNumber γ (fockCoreAnnihilOp v) =
      Complex.exp (-γ) • fockCoreAnnihilOp (fockExpNumber γ v) :=
  fockExpNumber_comm_basis γ fockCoreAnnihilOp (Complex.exp (-γ)) (fun n ↦ by
    cases n with
    | zero => simp [fockCoreAnnihilOp]
    | succ m =>
      simp only [fockCoreAnnihilOp, Basis.constr_basis, fockExpNumber_basis, map_smul,
        Nat.cast_add, Nat.add_sub_cancel, smul_smul, Nat.cast_one]
      rw [mul_left_comm (Complex.exp (-γ)), ← mul_assoc, ← Complex.exp_add,
        show γ * ((m : ℂ) + 1) + -γ = γ * m by ring, mul_comm]) v

/-- Step 1: conjugating `α S_+ b† + β S_- b` by $S_\kappa e^{\tau N} e^{\delta S_0}$. -/
theorem dysonFockMap_conj_interaction [CompleteSpace Hs] (R : Su2SpinOp Hs) (α β : ℂ) (κ : ℝ)
    (τ δ : ℂ) (x : Hs ⊗[ℂ] fockSpanSubmodule) :
    dysonFockMap R κ τ δ (schutteHamFock R 0 0 α β x) = ((α * Complex.exp (δ + τ)) •
      sbOp R.sp ((Real.cosh κ : ℂ) • bosonCreateOp - (Real.sinh κ : ℂ) • bosonAnnihilOp) +
      (β * Complex.exp (-(δ + τ))) • sbOp R.sm ((Real.cosh κ : ℂ) • bosonAnnihilOp -
        (Real.sinh κ : ℂ) • bosonCreateOp)) (dysonFockMap R κ τ δ x) := by
  rw [dysonFockMap_conj_schutteHam R 0 0 α β κ τ δ x]; simp [dysonPartnerHam_def, add_comm τ δ]

/-- Step 2 (`eq:transplus`): conjugating the $S_+$ interaction by $e^{\gamma N}$. -/
theorem fockExpNumber_conj_transPlus (R : Su2SpinOp Hs) (α : ℂ) (κ : ℝ) (γ τ δ : ℂ)
    (x : Hs ⊗[ℂ] fockSpanSubmodule) :
    fockEmbed (TensorProduct.map LinearMap.id (fockExpNumber γ) (((α * Complex.exp (δ + τ)) •
      TensorProduct.map R.sp.toLinearMap ((Real.cosh κ : ℂ) • fockCoreCreateOp -
        (Real.sinh κ : ℂ) • fockCoreAnnihilOp)) x)) =
      enlargedTransIntPlus R α κ γ τ δ
        (fockEmbed (TensorProduct.map LinearMap.id (fockExpNumber γ) x)) := by
  induction x using TensorProduct.inductionOn with
  | add _ _ hx hy => simp only [map_add, hx, hy]
  | tmul s v =>
    simp only [LinearMap.smul_apply, LinearMap.sub_apply, TensorProduct.map_tmul,
      LinearMap.id_apply, ContinuousLinearMap.coe_coe, map_smul, map_sub,
      fockExpNumber_fockCoreCreateOp, fockExpNumber_fockCoreAnnihilOp, fockEmbed_tmul,
      fockCoreCreateOp_coe, fockCoreAnnihilOp_coe, enlargedTransIntPlus_def, sbOp_tmul,
      TensorProduct.tmul_sub, TensorProduct.tmul_smul, smul_sub, smul_smul]
    congr 2 <;> simp only [sub_eq_add_neg, Complex.exp_add] <;> ring

/-- Step 2 (`transminus`): conjugating the $S_-$ interaction by $e^{\gamma N}$. -/
theorem fockExpNumber_conj_transMinus (R : Su2SpinOp Hs) (β : ℂ) (κ : ℝ) (γ τ δ : ℂ)
    (x : Hs ⊗[ℂ] fockSpanSubmodule) :
    fockEmbed (TensorProduct.map LinearMap.id (fockExpNumber γ) (((β * Complex.exp (-(δ + τ))) •
      TensorProduct.map R.sm.toLinearMap ((Real.cosh κ : ℂ) • fockCoreAnnihilOp -
        (Real.sinh κ : ℂ) • fockCoreCreateOp)) x)) =
      enlargedTransIntMinus R β κ γ τ δ
        (fockEmbed (TensorProduct.map LinearMap.id (fockExpNumber γ) x)) := by
  induction x using TensorProduct.inductionOn with
  | add _ _ hx hy => simp only [map_add, hx, hy]
  | tmul s v =>
    simp only [LinearMap.smul_apply, LinearMap.sub_apply, TensorProduct.map_tmul,
      LinearMap.id_apply, ContinuousLinearMap.coe_coe, map_smul, map_sub,
      fockExpNumber_fockCoreCreateOp, fockExpNumber_fockCoreAnnihilOp, fockEmbed_tmul,
      fockCoreCreateOp_coe, fockCoreAnnihilOp_coe, enlargedTransIntMinus_def, sbOp_tmul,
      TensorProduct.tmul_sub, TensorProduct.tmul_smul, smul_sub, smul_smul]
    congr 2 <;> simp only [sub_eq_add_neg, neg_add, Complex.exp_add] <;> ring

/-- Combined Step 2: conjugating the full Bogoliubov interaction by $e^{\gamma N}$. -/
theorem fockExpNumber_conj_transInt (R : Su2SpinOp Hs) (α β : ℂ) (κ : ℝ) (γ τ δ : ℂ)
    (x : Hs ⊗[ℂ] fockSpanSubmodule) :
    fockEmbed (TensorProduct.map LinearMap.id (fockExpNumber γ)
      (((α * Complex.exp (δ + τ)) • TensorProduct.map R.sp.toLinearMap ((Real.cosh κ : ℂ) •
        fockCoreCreateOp - (Real.sinh κ : ℂ) • fockCoreAnnihilOp) +
        (β * Complex.exp (-(δ + τ))) • TensorProduct.map R.sm.toLinearMap ((Real.cosh κ : ℂ) •
          fockCoreAnnihilOp - (Real.sinh κ : ℂ) • fockCoreCreateOp)) x)) =
      enlargedTransInt R α β κ γ τ δ
        (fockEmbed (TensorProduct.map LinearMap.id (fockExpNumber γ) x)) := by
  simp only [LinearMap.add_apply, map_add, fockExpNumber_conj_transPlus,
    fockExpNumber_conj_transMinus]; rfl
end EnlargedConjugation

section EnlargedSymmetry
private lemma star_mul_exp_add_conj (a b : ℂ) :
    star a * Complex.exp (2 * ((b.re : ℝ) : ℂ)) = star (a * Complex.exp b) * Complex.exp b := by
  rw [star_mul', mul_comm (star a), mul_assoc, Complex.star_def, ← Complex.exp_conj,
    ← Complex.exp_add, mul_comm (Complex.exp _)]
  congr 2; rw [add_comm, Complex.add_conj]; push_cast; ring

private lemma star_eq_mul_exp_iff (a b z : ℂ) :
    b * Complex.exp (-z) = star (a * Complex.exp z) ↔
      b = star a * Complex.exp (2 * ((z.re : ℝ) : ℂ)) :=
  ⟨fun h ↦ by
    have h1 := congrArg (· * Complex.exp z) h
    rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one] at h1
    rwa [← star_mul_exp_add_conj] at h1,
   fun h ↦ by
    rw [h, star_mul_exp_add_conj, mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero,
      mul_one]⟩

private lemma paironetwo_of_offdiag (α β : ℂ) (κ : ℝ) (γ τ δ : ℂ) (hoff : ∀ m n : ℕ,
    ⟪sbToL2 (ketUpSchwartz m), sbToL2 (enlargedTransInt spinHalfSu2 α β κ γ τ δ
      (ketDownSchwartz n))⟫_ℂ = ⟪sbToL2 (enlargedTransInt spinHalfSu2 α β κ γ τ δ
      (ketUpSchwartz m)), sbToL2 (ketDownSchwartz n)⟫_ℂ) :
    β = star α * Complex.exp (2 * ((δ.re + τ.re + γ.re : ℝ) : ℂ)) ∧
      (κ ≠ 0 → β = star α * Complex.exp (2 * ((δ.re + τ.re - γ.re : ℝ) : ℂ))) := by
  have hkD (n : ℕ) : sbToSpinHalfBoson (enlargedTransInt spinHalfSu2 α β κ γ τ δ
      (ketDownSchwartz n)) = (α * Complex.exp (δ + τ + γ) * (Real.cosh κ : ℂ) *
        (Real.sqrt ((n : ℝ) + 1) : ℂ)) • ketUp (n + 1) - (α * Complex.exp (δ + τ - γ) *
        (Real.sinh κ : ℂ) * (Real.sqrt (n : ℝ) : ℂ)) • ketUp (n - 1) := by
    simp only [enlargedTransInt_def, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      ketDownSchwartz_def, sbOp_tmul, spinHalfSu2_sp, spinHalfSu2_sm, spinHalfSp_spinDown,
      spinHalfSm_spinDown, bosonCreateOp_hermiteSchwartzComplex,
      bosonAnnihilOp_hermiteSchwartzComplex, TensorProduct.zero_tmul, smul_zero, sub_self,
      add_zero, TensorProduct.tmul_smul, ← ketUpSchwartz_def, map_sub, map_smul,
      sbToSpinHalfBoson_ketUpSchwartz, smul_smul]
  have hkU (n : ℕ) : sbToSpinHalfBoson (enlargedTransInt spinHalfSu2 α β κ γ τ δ
      (ketUpSchwartz n)) = (β * Complex.exp (-(δ + τ + γ)) * (Real.cosh κ : ℂ) *
        (Real.sqrt (n : ℝ) : ℂ)) • ketDown (n - 1) - (β * Complex.exp (-(δ + τ - γ)) *
        (Real.sinh κ : ℂ) * (Real.sqrt ((n : ℝ) + 1) : ℂ)) • ketDown (n + 1) := by
    simp only [enlargedTransInt_def, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      ketUpSchwartz_def, sbOp_tmul, spinHalfSu2_sp, spinHalfSu2_sm, spinHalfSp_spinUp,
      spinHalfSm_spinUp, bosonCreateOp_hermiteSchwartzComplex,
      bosonAnnihilOp_hermiteSchwartzComplex, TensorProduct.zero_tmul, smul_zero, sub_self,
      zero_add, TensorProduct.tmul_smul, ← ketDownSchwartz_def, map_sub, map_smul,
      sbToSpinHalfBoson_ketDownSchwartz, smul_smul]
  have hp1 := hoff 1 0
  rw [← inner_sbToSpinHalfBoson, ← inner_sbToSpinHalfBoson, sbToSpinHalfBoson_ketUpSchwartz,
    sbToSpinHalfBoson_ketDownSchwartz, hkD, hkU] at hp1
  simp only [Nat.cast_zero, zero_add, Real.sqrt_one, Complex.ofReal_one, mul_one, Real.sqrt_zero,
    Complex.ofReal_zero, mul_zero, zero_smul, sub_zero, Nat.cast_one, Nat.sub_self,
    inner_smul_right, inner_sub_left, inner_smul_left, inner_ketUp_ketUp, inner_ketDown_ketDown,
    ↓reduceIte, show (1 + 1 : ℕ) ≠ 0 by omega, mul_zero] at hp1
  have hcosh : (Real.cosh κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.cosh_pos κ).ne'
  have h1 : β * Complex.exp (-(δ + τ + γ)) * (Real.cosh κ : ℂ) =
      star (α * Complex.exp (δ + τ + γ)) * (Real.cosh κ : ℂ) := by
    simpa only [star_mul', Complex.star_def, Complex.conj_ofReal, starRingEnd_self_apply] using
      (congrArg star hp1).symm
  have hp2 := hoff 0 1
  rw [← inner_sbToSpinHalfBoson, ← inner_sbToSpinHalfBoson, sbToSpinHalfBoson_ketUpSchwartz,
    sbToSpinHalfBoson_ketDownSchwartz, hkD, hkU] at hp2
  simp only [Nat.cast_one, Real.sqrt_one, Complex.ofReal_one, mul_one, Nat.sub_self, Nat.cast_zero,
    zero_add, Real.sqrt_zero, Complex.ofReal_zero, mul_zero, zero_smul, zero_sub, inner_sub_right,
    inner_smul_right, inner_neg_left, inner_smul_left, inner_ketUp_ketUp, inner_ketDown_ketDown,
    ↓reduceIte, show (0 : ℕ) ≠ 1 + 1 by omega, mul_zero] at hp2
  have h2 : β * Complex.exp (-(δ + τ - γ)) * (Real.sinh κ : ℂ) =
      star (α * Complex.exp (δ + τ - γ)) * (Real.sinh κ : ℂ) := by
    simpa only [star_mul', Complex.star_def, Complex.conj_ofReal, starRingEnd_self_apply] using
      (congrArg star (neg_inj.mp hp2)).symm
  refine ⟨by simpa [Complex.add_re] using
      (star_eq_mul_exp_iff α β (δ + τ + γ)).mp (mul_right_cancel₀ hcosh h1), fun hk ↦ ?_⟩
  have hsinh : (Real.sinh κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mt Real.sinh_eq_zero.mp hk)
  simpa [Complex.add_re, Complex.sub_re] using
    (star_eq_mul_exp_iff α β (δ + τ - γ)).mp (mul_right_cancel₀ hsinh h2)

private lemma paironetwo_gamma_re_eq_zero {α β : ℂ} {κ : ℝ} {γ τ δ : ℂ} (hα : α ≠ 0) (hκ : κ ≠ 0)
    (hp : β = star α * Complex.exp (2 * ((δ.re + τ.re + γ.re : ℝ) : ℂ)) ∧
      (κ ≠ 0 → β = star α * Complex.exp (2 * ((δ.re + τ.re - γ.re : ℝ) : ℂ)))) :
    γ.re = 0 ∧ β = star α * Complex.exp (2 * ((δ.re + τ.re : ℝ) : ℂ)) := by
  have heq : Complex.exp ((2 * (δ.re + τ.re + γ.re) : ℝ) : ℂ) =
      Complex.exp ((2 * (δ.re + τ.re - γ.re) : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_ofNat]
    exact mul_left_cancel₀ (star_ne_zero.mpr hα) (hp.1.symm.trans (hp.2 hκ))
  have hre : Real.exp (2 * (δ.re + τ.re + γ.re)) = Real.exp (2 * (δ.re + τ.re - γ.re)) := by
    simpa only [Complex.exp_ofReal_re] using congrArg Complex.re heq
  have hγ : γ.re = 0 := by linarith [Real.exp_injective hre]
  exact ⟨hγ, by simpa [hγ] using hp.1⟩

/-- Exact characterization `(\ref{paironetwo})` of Hermiticity of `enlargedTransInt`. -/
theorem enlargedTransInt_isSymmetric_iff (α β : ℂ) (κ : ℝ) (γ τ δ : ℂ) :
    (∀ x y : SpinBosonSchwartz SpinHalf,
        ⟪sbToL2 x, sbToL2 (enlargedTransInt spinHalfSu2 α β κ γ τ δ y)⟫_ℂ =
          ⟪sbToL2 (enlargedTransInt spinHalfSu2 α β κ γ τ δ x), sbToL2 y⟫_ℂ) ↔
      β = star α * Complex.exp (2 * ((δ.re + τ.re + γ.re : ℝ) : ℂ)) ∧
        (κ ≠ 0 → β = star α * Complex.exp (2 * ((δ.re + τ.re - γ.re : ℝ) : ℂ))) := by
  refine ⟨fun hsym ↦ paironetwo_of_offdiag α β κ γ τ δ fun m n ↦
      hsym (ketUpSchwartz m) (ketDownSchwartz n), ?_⟩
  rintro ⟨hb1, hb2⟩ x y
  have h1 : β * Complex.exp (-(δ + τ + γ)) * (Real.cosh κ : ℂ) =
      star (α * Complex.exp (δ + τ + γ) * (Real.cosh κ : ℂ)) := by
    rw [star_mul', Complex.star_def, Complex.conj_ofReal]; congr 1
    simpa [Complex.add_re] using (star_eq_mul_exp_iff α β (δ + τ + γ)).mpr hb1
  have h2 : β * Complex.exp (-(δ + τ - γ)) * (Real.sinh κ : ℂ) =
      star (α * Complex.exp (δ + τ - γ) * (Real.sinh κ : ℂ)) := by
    by_cases hk : κ = 0
    · simp [hk]
    · rw [star_mul', Complex.star_def, Complex.conj_ofReal]; congr 1
      simpa [Complex.add_re, Complex.sub_re] using
        (star_eq_mul_exp_iff α β (δ + τ - γ)).mpr (hb2 hk)
  have hsp1 := inner_sbToL2_sbOp spinHalfSu2.sp bosonAnnihilOp bosonCreateOp
    inner_toLp_bosonCreateOp_eq_annihilOp x y
  have hsp2 := inner_sbToL2_sbOp spinHalfSu2.sp bosonCreateOp bosonAnnihilOp
    inner_toLp_bosonAnnihilOp_eq_createOp x y
  have hsm1 := inner_sbToL2_sbOp spinHalfSu2.sm bosonCreateOp bosonAnnihilOp
    inner_toLp_bosonAnnihilOp_eq_createOp x y
  have hsm2 := inner_sbToL2_sbOp spinHalfSu2.sm bosonAnnihilOp bosonCreateOp
    inner_toLp_bosonCreateOp_eq_annihilOp x y
  rw [spinHalfSu2.sp_adjoint] at hsp1 hsp2; rw [spinHalfSu2.sm_adjoint] at hsm1 hsm2
  simp only [enlargedTransInt_def, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    map_add, map_sub, map_smul]
  simp_rw [inner_add_right, inner_sub_right, inner_smul_right, inner_add_left, inner_sub_left,
    inner_smul_left]
  rw [hsp1, hsp2, hsm1, hsm2, h1, h2]; simp only [Complex.star_def, starRingEnd_self_apply]; ring

theorem enlargedTransInt_gamma_re_eq_zero {α β : ℂ} {κ : ℝ} {γ τ δ : ℂ} (hα : α ≠ 0)
    (hκ : κ ≠ 0) (hsym : ∀ x y : SpinBosonSchwartz SpinHalf,
      ⟪sbToL2 x, sbToL2 (enlargedTransInt spinHalfSu2 α β κ γ τ δ y)⟫_ℂ =
        ⟪sbToL2 (enlargedTransInt spinHalfSu2 α β κ γ τ δ x), sbToL2 y⟫_ℂ) :
    γ.re = 0 ∧ β = star α * Complex.exp (2 * ((δ.re + τ.re : ℝ) : ℂ)) :=
  paironetwo_gamma_re_eq_zero hα hκ ((enlargedTransInt_isSymmetric_iff α β κ γ τ δ).mp hsym)

/-- Symmetry of the full `enlargedTransHam` implies `(\ref{paironetwo})`. -/
theorem enlargedTransHam_isSymmetric_paironetwo (ωf ωb α β : ℂ) (κ κ' : ℝ)
    (γ τ δ γ' τ' δ' : ℂ) (hsym : ∀ x y : SpinBosonSchwartz SpinHalf,
      ⟪sbToL2 x, sbToL2 (enlargedTransHam spinHalfSu2 ωf ωb α β κ κ' γ τ δ γ' τ' δ' y)⟫_ℂ =
        ⟪sbToL2 (enlargedTransHam spinHalfSu2 ωf ωb α β κ κ' γ τ δ γ' τ' δ' x), sbToL2 y⟫_ℂ) :
    β = star α * Complex.exp (2 * ((δ.re + τ.re + γ.re : ℝ) : ℂ)) ∧
      (κ ≠ 0 → β = star α * Complex.exp (2 * ((δ.re + τ.re - γ.re : ℝ) : ℂ))) := by
  refine paironetwo_of_offdiag α β κ γ τ δ fun m n ↦ ?_
  have hdiagB (B : BosonSchwartz →L[ℂ] BosonSchwartz) :
      ⟪sbToL2 (ketUpSchwartz m), sbToL2 (sbOp (.id ℂ SpinHalf) B (ketDownSchwartz n))⟫_ℂ = 0 ∧
      ⟪sbToL2 (sbOp (.id ℂ SpinHalf) B (ketUpSchwartz m)), sbToL2 (ketDownSchwartz n)⟫_ℂ = 0 := by
    simp [ketUpSchwartz_def, ketDownSchwartz_def, sbOp_tmul, TensorProduct.inner_tmul]
  have hdiagS0 :
      ⟪sbToL2 (ketUpSchwartz m), sbToL2 (sbOp spinHalfSu2.s0 (.id ℂ _) (ketDownSchwartz n))⟫_ℂ =
        0 ∧ ⟪sbToL2 (sbOp spinHalfSu2.s0 (.id ℂ _) (ketUpSchwartz m)),
          sbToL2 (ketDownSchwartz n)⟫_ℂ = 0 := by
    simp [ketUpSchwartz_def, ketDownSchwartz_def, sbOp_tmul, TensorProduct.inner_tmul,
      inner_smul_left]
  have hmn := hsym (ketUpSchwartz m) (ketDownSchwartz n)
  simp only [enlargedTransHam_def, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul]
    at hmn
  simp_rw [inner_add_right, inner_add_left, inner_smul_right, inner_smul_left] at hmn
  rw [hdiagS0.1, hdiagS0.2, (hdiagB _).1, (hdiagB _).2, (hdiagB _).1, (hdiagB _).2,
    (hdiagB _).1, (hdiagB _).2] at hmn
  simpa only [mul_zero, zero_add] using hmn

theorem enlargedTransHam_gamma_re_eq_zero {ωf ωb α β : ℂ} {κ κ' : ℝ} {γ τ δ γ' τ' δ' : ℂ}
    (hα : α ≠ 0) (hκ : κ ≠ 0) (hsym : ∀ x y : SpinBosonSchwartz SpinHalf,
      ⟪sbToL2 x, sbToL2 (enlargedTransHam spinHalfSu2 ωf ωb α β κ κ' γ τ δ γ' τ' δ' y)⟫_ℂ =
        ⟪sbToL2 (enlargedTransHam spinHalfSu2 ωf ωb α β κ κ' γ τ δ γ' τ' δ' x), sbToL2 y⟫_ℂ) :
    γ.re = 0 ∧ β = star α * Complex.exp (2 * ((δ.re + τ.re : ℝ) : ℂ)) :=
  paironetwo_gamma_re_eq_zero hα hκ
    (enlargedTransHam_isSymmetric_paironetwo ωf ωb α β κ κ' γ τ δ γ' τ' δ' hsym)
end EnlargedSymmetry

section EnlargedMetricAndNoGo
/-- Unitary bosonic factor $e^{\gamma N} S_\kappa e^{\tau N}$ when
$\gamma_{\mathrm{R}} = \tau_{\mathrm{R}} = 0$. -/
noncomputable def enlargedBosonUnitary (κ : ℝ) (γ τ : ℂ) (hγ : γ.re = 0) (hτ : τ.re = 0) :
    BosonSpace ≃ₗᵢ[ℂ] BosonSpace :=
  (bosonExpNumberUnitary τ hτ).trans ((bosonSqueezeLp κ).trans (bosonExpNumberUnitary γ hγ))
theorem enlargedBosonUnitary_apply (κ : ℝ) (γ τ : ℂ) (hγ : γ.re = 0) (hτ : τ.re = 0)
    (ψ : BosonSpace) : enlargedBosonUnitary κ γ τ hγ hτ ψ =
      bosonExpNumberUnitary γ hγ (bosonSqueezeLp κ (bosonExpNumberUnitary τ hτ ψ)) := by rfl

/-- Boundedly invertible enlarged Dyson map $\eta_{\mathrm{g}}$ when
$\gamma_{\mathrm{R}} = \tau_{\mathrm{R}} = 0$. -/
noncomputable def enlargedDysonMapCLM (κ : ℝ) (γ τ δ : ℂ) (hγ : γ.re = 0) (hτ : τ.re = 0) :
    SpinHalfBoson ≃L[ℂ] SpinHalfBoson :=
  let U := (enlargedBosonUnitary κ γ τ hγ hτ).toContinuousLinearEquiv.toContinuousLinearMap
  let Ui := (enlargedBosonUnitary κ γ τ hγ hτ).symm.toContinuousLinearEquiv.toContinuousLinearMap
  { toFun := spinHalfBosonMap (spinScale spinHalfSu2 δ) U
    invFun := spinHalfBosonMap (spinScale spinHalfSu2 (-δ)) Ui
    map_add' := map_add _, map_smul' := map_smul _
    left_inv := fun _ ↦ by
      rw [← ContinuousLinearMap.comp_apply, spinHalfBosonMap_comp, spinScale_neg_comp,
        show Ui ∘L U = .id ℂ BosonSpace from ContinuousLinearMap.ext fun _ ↦ by simp [U, Ui],
        show (1 : SpinHalf →L[ℂ] SpinHalf) = .id ℂ SpinHalf from rfl, spinHalfBosonMap_id_id,
        one_apply_eq_self]
    right_inv := fun _ ↦ by
      rw [← ContinuousLinearMap.comp_apply, spinHalfBosonMap_comp, spinScale_comp_neg,
        show U ∘L Ui = .id ℂ BosonSpace from ContinuousLinearMap.ext fun _ ↦ by simp [U, Ui],
        show (1 : SpinHalf →L[ℂ] SpinHalf) = .id ℂ SpinHalf from rfl, spinHalfBosonMap_id_id,
        one_apply_eq_self]
    continuous_toFun := (spinHalfBosonMap _ _).continuous
    continuous_invFun := (spinHalfBosonMap _ _).continuous }
theorem enlargedDysonMapCLM_toCLM (κ : ℝ) (γ τ δ : ℂ) (hγ : γ.re = 0) (hτ : τ.re = 0) :
    (enlargedDysonMapCLM κ γ τ δ hγ hτ).toContinuousLinearMap =
      spinHalfBosonMap (spinScale spinHalfSu2 δ)
        (enlargedBosonUnitary κ γ τ hγ hτ).toContinuousLinearEquiv.toContinuousLinearMap := by rfl

/-- Physical metric $\rho_{\mathrm{g}} = \eta_{\mathrm{g}}^\dagger \eta_{\mathrm{g}}$ when
$\gamma_{\mathrm{R}} = \tau_{\mathrm{R}} = 0$. -/
noncomputable def enlargedMetric (κ : ℝ) (γ τ δ : ℂ) (hγ : γ.re = 0) (hτ : τ.re = 0) :
    SpinHalfBoson →L[ℂ] SpinHalfBoson :=
  (enlargedDysonMapCLM κ γ τ δ hγ hτ).toContinuousLinearMap.adjoint ∘L
    (enlargedDysonMapCLM κ γ τ δ hγ hτ).toContinuousLinearMap
theorem enlargedMetric_def (κ : ℝ) (γ τ δ : ℂ) (hγ : γ.re = 0) (hτ : τ.re = 0) :
    enlargedMetric κ γ τ δ hγ hτ = (enlargedDysonMapCLM κ γ τ δ hγ hτ).toContinuousLinearMap.adjoint
      ∘L (enlargedDysonMapCLM κ γ τ δ hγ hτ).toContinuousLinearMap := by rfl
theorem enlargedMetric_eq (κ : ℝ) (γ τ δ : ℂ) (hγ : γ.re = 0) (hτ : τ.re = 0) :
    enlargedMetric κ γ τ δ hγ hτ =
      spinHalfBosonMap (spinScale spinHalfSu2 (2 * (δ.re : ℂ))) (.id ℂ BosonSpace) := by
  rw [enlargedMetric_def, enlargedDysonMapCLM_toCLM, spinHalfBosonMap_adjoint,
    spinHalfBosonMap_comp, spinScale_adjoint, ← spinScale_add, add_comm (star δ),
    Complex.star_def, Complex.add_conj, Complex.ofReal_mul, Complex.ofReal_ofNat,
    LinearIsometryEquiv.adjoint_eq_symm, show
      (enlargedBosonUnitary κ γ τ hγ hτ).symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
        (enlargedBosonUnitary κ γ τ hγ hτ).toContinuousLinearEquiv.toContinuousLinearMap =
      .id ℂ BosonSpace from ContinuousLinearMap.ext fun _ ↦ by simp]

/-- Bounded enlarged Dyson map $\eta_{\mathrm{g}}$ for
$\gamma_{\mathrm{R}}, \tau_{\mathrm{R}} \le 0$. -/
noncomputable def enlargedDysonMapBounded (κ : ℝ) (γ τ δ : ℂ) (hγ : γ.re ≤ 0) (hτ : τ.re ≤ 0) :
    SpinHalfBoson →L[ℂ] SpinHalfBoson := spinHalfBosonMap (spinScale spinHalfSu2 δ)
  (bosonExpNumberCLM γ hγ ∘L (bosonSqueezeLp κ).toContinuousLinearEquiv.toContinuousLinearMap ∘L
    bosonExpNumberCLM τ hτ)

private lemma bosonExpNumberCLM_adjoint (γ : ℂ) (hγ : γ.re ≤ 0) :
    (bosonExpNumberCLM γ hγ).adjoint = bosonExpNumberCLM (star γ) (by simpa using hγ) := by
  rw [eq_comm, ContinuousLinearMap.eq_adjoint_iff]; intro u v
  let b := TauCeti.hermiteHilbertBasis ℂ
  have hstar : (star γ).re ≤ 0 := by simpa using hγ
  have hterm (n : ℕ) : ⟪bosonExpNumberCLM (star γ) hstar u, b n⟫_ℂ * ⟪b n, v⟫_ℂ =
      ⟪u, b n⟫_ℂ * ⟪b n, bosonExpNumberCLM γ hγ v⟫_ℂ := by
    have hb : b n = TauCeti.hermiteFunctionLp ℂ n := congrFun (TauCeti.coe_hermiteHilbertBasis ℂ) n
    rw [hb, ← inner_conj_symm (bosonExpNumberCLM (star γ) hstar u) (TauCeti.hermiteFunctionLp ℂ n),
      inner_hermiteFunctionLp_bosonExpNumberCLM, inner_hermiteFunctionLp_bosonExpNumberCLM,
      map_mul, ← Complex.exp_conj, map_mul, Complex.conj_natCast, inner_conj_symm,
      ← Complex.star_def, star_star, mul_left_comm, mul_assoc]
  exact (b.hasSum_inner_mul_inner (bosonExpNumberCLM (star γ) hstar u) v).unique
    ((b.hasSum_inner_mul_inner u (bosonExpNumberCLM γ hγ v)).congr_fun fun n ↦ hterm n)

private lemma bosonExpNumberCLM_comp (γ₁ γ₂ : ℂ) (h₁ : γ₁.re ≤ 0) (h₂ : γ₂.re ≤ 0) :
    bosonExpNumberCLM γ₁ h₁ ∘L bosonExpNumberCLM γ₂ h₂ =
      bosonExpNumberCLM (γ₁ + γ₂) (by simpa using add_nonpos h₁ h₂) := by
  apply ContinuousLinearMap.ext; intro f; apply (TauCeti.hermiteHilbertBasis ℂ).repr.injective
  ext n; simp only [ContinuousLinearMap.comp_apply, repr_bosonExpNumberCLM_apply, ← mul_assoc,
    ← Complex.exp_add]; congr 2; ring

/-- Exact metric operator identity `(\ref{rhogen})`:
$\rho_{\mathrm{g}} = e^{\tau^* N} S_\kappa^\dagger e^{2\gamma_{\mathrm{R}} N} S_\kappa e^{\tau N}
e^{2\delta_{\mathrm{R}} S_0}$. -/
theorem enlargedMetric_rhogen (κ : ℝ) (γ τ δ : ℂ) (hγ : γ.re ≤ 0) (hτ : τ.re ≤ 0) :
    (enlargedDysonMapBounded κ γ τ δ hγ hτ).adjoint ∘L enlargedDysonMapBounded κ γ τ δ hγ hτ =
      spinHalfBosonMap (spinScale spinHalfSu2 (2 * (δ.re : ℂ)))
        (bosonExpNumberCLM (star τ) (by simpa using hτ) ∘L
          (bosonSqueezeLp κ).symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
          bosonExpNumberCLM (2 * (γ.re : ℂ)) (by
            simpa using mul_nonpos_of_nonneg_of_nonpos zero_le_two hγ) ∘L
          (bosonSqueezeLp κ).toContinuousLinearEquiv.toContinuousLinearMap ∘L
          bosonExpNumberCLM τ hτ) := by
  have hγsum : star γ + γ = 2 * (γ.re : ℂ) := by
    rw [Complex.star_def, add_comm, Complex.add_conj]; push_cast; ring
  have hδsum : star δ + δ = 2 * (δ.re : ℂ) := by
    rw [Complex.star_def, add_comm, Complex.add_conj]; push_cast; ring
  have hγconj := bosonExpNumberCLM_comp (star γ) γ (by simpa using hγ) hγ
  simp_rw [hγsum] at hγconj
  rw [enlargedDysonMapBounded, spinHalfBosonMap_adjoint, spinHalfBosonMap_comp,
    spinScale_adjoint, ← spinScale_add, hδsum, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_comp, bosonExpNumberCLM_adjoint τ hτ,
    bosonExpNumberCLM_adjoint γ hγ, LinearIsometryEquiv.adjoint_eq_symm]
  congr 1; simp only [ContinuousLinearMap.comp_assoc]; rw [← hγconj]
  simp only [ContinuousLinearMap.comp_assoc]

/-- When $\gamma_{\mathrm{R}} = 0$, $\kappa$ drops out of `(\ref{rhogen})`. -/
theorem enlargedMetric_rhogen_of_gamma_re_zero (κ : ℝ) (γ τ δ : ℂ) (hγ : γ.re = 0)
    (hτ : τ.re ≤ 0) : (enlargedDysonMapBounded κ γ τ δ hγ.le hτ).adjoint ∘L
      enlargedDysonMapBounded κ γ τ δ hγ.le hτ =
      spinHalfBosonMap (spinScale spinHalfSu2 (2 * (δ.re : ℂ)))
        (bosonExpNumberCLM (2 * (τ.re : ℂ)) (by
          simpa using mul_nonpos_of_nonneg_of_nonpos zero_le_two hτ)) := by
  rw [enlargedMetric_rhogen]
  have h2γ : (2 * (γ.re : ℂ)).re ≤ 0 := by
    simpa using mul_nonpos_of_nonneg_of_nonpos zero_le_two hγ.le
  have hzero : bosonExpNumberCLM (2 * (γ.re : ℂ)) h2γ = .id ℂ BosonSpace := by
    apply ContinuousLinearMap.ext; intro ψ; apply (TauCeti.hermiteHilbertBasis ℂ).repr.injective
    ext n; simp [hγ]
  have hS : (bosonSqueezeLp κ).symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
      (bosonSqueezeLp κ).toContinuousLinearEquiv.toContinuousLinearMap = .id ℂ BosonSpace :=
    ContinuousLinearMap.ext fun _ ↦ by simp
  have hτsum : star τ + τ = 2 * (τ.re : ℂ) := by
    rw [Complex.star_def, add_comm, Complex.add_conj]; push_cast; ring
  have hτc := bosonExpNumberCLM_comp (star τ) τ (by simpa using hτ) hτ
  simp_rw [hτsum] at hτc
  rw [hzero, ContinuousLinearMap.id_comp, ← ContinuousLinearMap.comp_assoc
    (bosonSqueezeLp κ).symm.toContinuousLinearEquiv.toContinuousLinearMap, hS,
    ContinuousLinearMap.id_comp, hτc]

private lemma inner_hermiteFunctionLp_bosonExpNumberUnitary (γ : ℂ) (hγ : γ.re = 0)
    (φ : BosonSpace) (m : ℕ) : ⟪TauCeti.hermiteFunctionLp ℂ m, bosonExpNumberUnitary γ hγ φ⟫_ℂ =
      Complex.exp (γ * m) * ⟪TauCeti.hermiteFunctionLp ℂ m, φ⟫_ℂ := by
  have h := (bosonExpNumberUnitary γ hγ).inner_map_map
    (bosonExpNumberUnitary (-γ) (by simp [hγ]) (TauCeti.hermiteFunctionLp ℂ m)) φ
  rw [← bosonExpNumberUnitary_symm γ hγ, LinearIsometryEquiv.apply_symm_apply,
    bosonExpNumberUnitary_symm, bosonExpNumberUnitary_hermiteFunctionLp, inner_smul_left,
    ← Complex.exp_conj, map_mul, map_neg, Complex.conj_natCast] at h
  rwa [show (starRingEnd ℂ) γ = -γ by apply Complex.ext <;> simp [hγ], neg_neg] at h

private lemma enlarged_apply_of_matrix (κ : ℝ) (γ τ δ : ℂ) (hγ : γ.re = 0)
    (ηg : SpinHalfBoson →L[ℂ] SpinHalfBoson) (hη : ∀ (s s' : SpinHalf) (m n : ℕ),
      ⟪spinHalfTensorEquiv (s' ⊗ₜ[ℂ] TauCeti.hermiteFunctionLp ℂ m),
          ηg (spinHalfTensorEquiv (s ⊗ₜ[ℂ] TauCeti.hermiteFunctionLp ℂ n))⟫_ℂ =
        ⟪s', spinScale spinHalfSu2 δ s⟫_ℂ * (Complex.exp (γ * m + τ * n) *
          ⟪TauCeti.hermiteFunctionLp ℂ m, bosonSqueezeLp κ (TauCeti.hermiteFunctionLp ℂ n)⟫_ℂ))
    (s : SpinHalf) (n : ℕ) : ηg (spinHalfTensorEquiv (s ⊗ₜ[ℂ] TauCeti.hermiteFunctionLp ℂ n)) =
      spinHalfTensorEquiv (spinScale spinHalfSu2 δ s ⊗ₜ[ℂ] (Complex.exp (τ * n) •
        bosonExpNumberUnitary γ hγ (bosonSqueezeLp κ (TauCeti.hermiteFunctionLp ℂ n)))) := by
  let rhs := spinHalfTensorEquiv (spinScale spinHalfSu2 δ s ⊗ₜ[ℂ] (Complex.exp (τ * n) •
    bosonExpNumberUnitary γ hγ (bosonSqueezeLp κ (TauCeti.hermiteFunctionLp ℂ n))))
  apply spinHalfBosonBasis.repr.injective; ext ⟨i, m⟩
  rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply]
  have hbasis (s' : SpinHalf) :
      ⟪spinHalfTensorEquiv (s' ⊗ₜ[ℂ] TauCeti.hermiteFunctionLp ℂ m), rhs⟫_ℂ =
        ⟪spinHalfTensorEquiv (s' ⊗ₜ[ℂ] TauCeti.hermiteFunctionLp ℂ m),
          ηg (spinHalfTensorEquiv (s ⊗ₜ[ℂ] TauCeti.hermiteFunctionLp ℂ n))⟫_ℂ := by
    rw [hη s s' m n, spinHalfTensorEquiv.inner_map_map, TensorProduct.inner_tmul, inner_smul_right,
      inner_hermiteFunctionLp_bosonExpNumberUnitary, Complex.exp_add]; ring
  rcases i with ⟨_ | _ | _, hi⟩ <;> [skip; skip; omega]
  · rw [show (⟨0, hi⟩ : Fin 2) = 0 from rfl, spinHalfBosonBasis_zero,
      ← spinHalfTensorEquiv_spinUp_hermite m, hbasis spinUp]
  · rw [show (⟨1, hi⟩ : Fin 2) = 1 from rfl, spinHalfBosonBasis_one,
      ← spinHalfTensorEquiv_spinDown_hermite m, hbasis spinDown]

/-- **No-Go Proposition (`MovingBoundRev.tex` §3, lines 360–370)**: for $\alpha \neq 0$ and
$\kappa \neq 0$, Hermiticity and bounded invertibility of $\eta_{\mathrm{g}}$ force
$\gamma_{\mathrm{R}} = \tau_{\mathrm{R}} = 0$, so the entire bosonic part is unitary and the
metric is independent of $\kappa$. -/
theorem nogo_enlarged_dysonMap {ωf ωb α β γ τ δ γ' τ' δ' : ℂ} {κ κ' : ℝ}
    (hα : α ≠ 0) (hκ : κ ≠ 0) (hherm : ∀ x y : SpinBosonSchwartz SpinHalf,
      ⟪sbToL2 x, sbToL2 (enlargedTransHam spinHalfSu2 ωf ωb α β κ κ' γ τ δ γ' τ' δ' y)⟫_ℂ =
        ⟪sbToL2 (enlargedTransHam spinHalfSu2 ωf ωb α β κ κ' γ τ δ γ' τ' δ' x), sbToL2 y⟫_ℂ)
    (hη : ∃ ηg ηgInv : SpinHalfBoson →L[ℂ] SpinHalfBoson, (∀ (s s' : SpinHalf) (m n : ℕ),
      ⟪spinHalfTensorEquiv (s' ⊗ₜ[ℂ] TauCeti.hermiteFunctionLp ℂ m),
          ηg (spinHalfTensorEquiv (s ⊗ₜ[ℂ] TauCeti.hermiteFunctionLp ℂ n))⟫_ℂ =
        ⟪s', spinScale spinHalfSu2 δ s⟫_ℂ * (Complex.exp (γ * m + τ * n) *
          ⟪TauCeti.hermiteFunctionLp ℂ m, bosonSqueezeLp κ (TauCeti.hermiteFunctionLp ℂ n)⟫_ℂ)) ∧
      ηgInv ∘L ηg = 1 ∧ ηg ∘L ηgInv = 1) :
    γ.re = 0 ∧ τ.re = 0 ∧ ∃ (hγ : γ.re = 0) (hτ : τ.re = 0),
      ∀ ηg ηgInv : SpinHalfBoson →L[ℂ] SpinHalfBoson, (∀ (s s' : SpinHalf) (m n : ℕ),
        ⟪spinHalfTensorEquiv (s' ⊗ₜ[ℂ] TauCeti.hermiteFunctionLp ℂ m),
            ηg (spinHalfTensorEquiv (s ⊗ₜ[ℂ] TauCeti.hermiteFunctionLp ℂ n))⟫_ℂ =
          ⟪s', spinScale spinHalfSu2 δ s⟫_ℂ * (Complex.exp (γ * m + τ * n) *
            ⟪TauCeti.hermiteFunctionLp ℂ m, bosonSqueezeLp κ (TauCeti.hermiteFunctionLp ℂ n)⟫_ℂ)) →
        ηgInv ∘L ηg = 1 → ηg ∘L ηgInv = 1 →
        ηg = (enlargedDysonMapCLM κ γ τ δ hγ hτ).toContinuousLinearMap ∧
          ηg.adjoint ∘L ηg =
            spinHalfBosonMap (spinScale spinHalfSu2 (2 * (δ.re : ℂ))) (.id ℂ BosonSpace) := by
  have hγ : γ.re = 0 := (enlargedTransHam_gamma_re_eq_zero hα hκ hherm).1
  obtain ⟨ηg, ηgInv, hmat, hinvL, _⟩ := hη
  let P := PiLp.proj (𝕜 := ℂ) (2 : ℝ≥0∞) (fun _ : Fin 2 ↦ BosonSpace) 0
  let I := (spinHalfTensorEquiv.toContinuousLinearEquiv.toContinuousLinearMap).comp
    ((TensorProduct.mkL ℂ SpinHalf BosonSpace) spinUp)
  let U : BosonSpace ≃ₗᵢ[ℂ] BosonSpace := (bosonSqueezeLp κ).trans (bosonExpNumberUnitary γ hγ)
  let T : BosonSpace →L[ℂ] BosonSpace := Complex.exp (-δ / 2) •
    (U.symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L P ∘L ηg ∘L I)
  let Tinv : BosonSpace →L[ℂ] BosonSpace := Complex.exp (δ / 2) •
    (P ∘L ηgInv ∘L I ∘L U.toContinuousLinearEquiv.toContinuousLinearMap)
  have hT (n : ℕ) : T (TauCeti.hermiteFunctionLp ℂ n) =
      Complex.exp (τ * n) • TauCeti.hermiteFunctionLp ℂ n := by
    have hv := enlarged_apply_of_matrix κ γ τ δ hγ ηg hmat spinUp n
    have hexp : Complex.exp (-δ / 2) * (Complex.exp (τ * n) * Complex.exp (δ / 2)) =
        Complex.exp (τ * n) := by
      rw [mul_left_comm, ← Complex.exp_add, show -δ / 2 + δ / 2 = 0 by ring, Complex.exp_zero,
        mul_one]
    simp only [T, I, P, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      TensorProduct.mkL_apply_apply, hv, spinHalfScale_spinUp, TensorProduct.smul_tmul,
      TensorProduct.tmul_smul, map_smul, PiLp.proj_apply, spinHalfTensorEquiv_apply_tmul,
      spinUp_apply, ↓reduceIte, one_smul, smul_smul]
    change _ • (U.symm (U (TauCeti.hermiteFunctionLp ℂ n))) = _
    rw [U.symm_apply_apply, hexp]
  have hTinv (n : ℕ) : Tinv (TauCeti.hermiteFunctionLp ℂ n) =
      Complex.exp (-τ * n) • TauCeti.hermiteFunctionLp ℂ n := by
    have hηv : ηg (spinHalfTensorEquiv (spinScale spinHalfSu2 (-δ) spinUp ⊗ₜ[ℂ]
        TauCeti.hermiteFunctionLp ℂ n)) = Complex.exp (τ * n) • spinHalfTensorEquiv
        (spinUp ⊗ₜ[ℂ] U (TauCeti.hermiteFunctionLp ℂ n)) := by
      rw [enlarged_apply_of_matrix κ γ τ δ hγ ηg hmat _ n, ← spinScale_add_apply, add_neg_cancel,
        spinScale_zero_apply, TensorProduct.tmul_smul, map_smul]; rfl
    have hinv_v := congrArg ηgInv hηv
    have hid : ηgInv (ηg (spinHalfTensorEquiv (spinScale spinHalfSu2 (-δ) spinUp ⊗ₜ[ℂ]
        TauCeti.hermiteFunctionLp ℂ n))) = spinHalfTensorEquiv
        (spinScale spinHalfSu2 (-δ) spinUp ⊗ₜ[ℂ] TauCeti.hermiteFunctionLp ℂ n) := by
      simpa [ContinuousLinearMap.comp_apply] using DFunLike.congr_fun hinvL _
    rw [hid, map_smul] at hinv_v
    have hηinv_v := congrArg (Complex.exp (-τ * n) • ·) hinv_v
    rw [smul_smul, ← Complex.exp_add, show -τ * n + τ * n = 0 by ring, Complex.exp_zero,
      one_smul] at hηinv_v
    have hexp2 : Complex.exp (δ / 2) * Complex.exp (-τ * n) * Complex.exp (-δ / 2) =
        Complex.exp (-τ * n) := by
      rw [mul_right_comm, ← Complex.exp_add, show δ / 2 + -δ / 2 = 0 by ring, Complex.exp_zero,
        one_mul]
    simp only [Tinv, I, P, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      TensorProduct.mkL_apply_apply]
    change Complex.exp (δ / 2) • P (ηgInv (spinHalfTensorEquiv (spinUp ⊗ₜ[ℂ]
      U (TauCeti.hermiteFunctionLp ℂ n)))) = _
    rw [← hηinv_v, map_smul, PiLp.proj_apply, spinHalfTensorEquiv_apply_tmul, spinHalfScale_spinUp,
      PiLp.smul_apply, spinUp_apply, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, smul_eq_mul,
      mul_one, smul_smul, smul_smul, hexp2]
  have hτ : τ.re = 0 := (exists_clm_bosonExpNumber_and_inv_iff τ).mp ⟨⟨T, hT⟩, ⟨Tinv, hTinv⟩⟩
  refine ⟨hγ, hτ, hγ, hτ, fun ηg' _ hmat' _ _ ↦ ?_⟩
  have hη_eq : ηg' = (enlargedDysonMapCLM κ γ τ δ hγ hτ).toContinuousLinearMap := by
    apply spinHalfBoson_ext_tensor; intro s ψ
    refine congrFun (Continuous.ext_on hermiteSpan_dense (ηg'.continuous.comp
        (spinHalfTensorEquiv.continuous.comp
          (TensorProduct.mkL ℂ SpinHalf BosonSpace s).continuous))
      ((enlargedDysonMapCLM κ γ τ δ hγ hτ).continuous.comp (spinHalfTensorEquiv.continuous.comp
        (TensorProduct.mkL ℂ SpinHalf BosonSpace s).continuous)) fun v hv ↦ ?_) ψ
    induction hv using Submodule.span_induction with
    | mem _ hy =>
      obtain ⟨n, rfl⟩ := hy
      simp only [Function.comp_apply, TensorProduct.mkL_apply_apply]
      rw [enlarged_apply_of_matrix κ γ τ δ hγ ηg' hmat' s n]
      change _ = (enlargedDysonMapCLM κ γ τ δ hγ hτ).toContinuousLinearMap
        (spinHalfTensorEquiv (s ⊗ₜ[ℂ] TauCeti.hermiteFunctionLp ℂ n))
      rw [enlargedDysonMapCLM_toCLM, spinHalfBosonMap_tensor]; simp [enlargedBosonUnitary_apply]
    | zero => simp
    | add _ _ _ _ ihu ihv =>
      simp only [Function.comp_apply, TensorProduct.mkL_apply_apply] at ihu ihv
      simp only [Function.comp_apply, TensorProduct.mkL_apply_apply, map_add, ihu, ihv]
    | smul _ _ _ ihu =>
      simp only [Function.comp_apply, TensorProduct.mkL_apply_apply] at ihu
      simp only [Function.comp_apply, TensorProduct.mkL_apply_apply, map_smul, ihu]
  exact ⟨hη_eq, by rw [hη_eq, ← enlargedMetric_def, enlargedMetric_eq]⟩

/-- Corollary of `nogo_enlarged_dysonMap` using only interaction symmetry `enlargedTransInt`. -/
theorem nogo_enlarged_dysonMap_of_transInt {α β γ τ δ : ℂ} {κ : ℝ} (hα : α ≠ 0) (hκ : κ ≠ 0)
    (hsym : ∀ x y : SpinBosonSchwartz SpinHalf,
      ⟪sbToL2 x, sbToL2 (enlargedTransInt spinHalfSu2 α β κ γ τ δ y)⟫_ℂ =
        ⟪sbToL2 (enlargedTransInt spinHalfSu2 α β κ γ τ δ x), sbToL2 y⟫_ℂ)
    (hη : ∃ ηg ηgInv : SpinHalfBoson →L[ℂ] SpinHalfBoson, (∀ (s s' : SpinHalf) (m n : ℕ),
      ⟪spinHalfTensorEquiv (s' ⊗ₜ[ℂ] TauCeti.hermiteFunctionLp ℂ m),
          ηg (spinHalfTensorEquiv (s ⊗ₜ[ℂ] TauCeti.hermiteFunctionLp ℂ n))⟫_ℂ =
        ⟪s', spinScale spinHalfSu2 δ s⟫_ℂ * (Complex.exp (γ * m + τ * n) *
          ⟪TauCeti.hermiteFunctionLp ℂ m, bosonSqueezeLp κ (TauCeti.hermiteFunctionLp ℂ n)⟫_ℂ)) ∧
      ηgInv ∘L ηg = 1 ∧ ηg ∘L ηgInv = 1) : γ.re = 0 ∧ τ.re = 0 := by
  have hham : ∀ x y : SpinBosonSchwartz SpinHalf,
      ⟪sbToL2 x, sbToL2 (enlargedTransHam spinHalfSu2 0 0 α β κ 0 γ τ δ 0 0 0 y)⟫_ℂ =
        ⟪sbToL2 (enlargedTransHam spinHalfSu2 0 0 α β κ 0 γ τ δ 0 0 0 x), sbToL2 y⟫_ℂ :=
    fun x y ↦ by simpa [enlargedTransHam_def] using hsym x y
  have hres := nogo_enlarged_dysonMap hα hκ hham hη; exact ⟨hres.1, hres.2.1⟩

/-- Explicit joint non-vacuity witness for `nogo_enlarged_dysonMap` at
$\kappa = 1, \alpha = 1, \gamma = i, \tau = -2i, \delta = 0.5, \beta = e^1$. -/
theorem nogo_enlarged_dysonMap_witness :
    let α : ℂ := 1; let β : ℂ := (Real.exp 1 : ℂ); let γ : ℂ := Complex.I
    let τ : ℂ := -(2 * Complex.I); let δ : ℂ := (0.5 : ℂ); let κ : ℝ := 1
    let ηg := (enlargedDysonMapCLM κ γ τ δ (by simp [γ]) (by simp [τ])).toContinuousLinearMap
    let ηgInv :=
      (enlargedDysonMapCLM κ γ τ δ (by simp [γ]) (by simp [τ])).symm.toContinuousLinearMap
    α ≠ 0 ∧ κ ≠ 0 ∧ (∀ x y : SpinBosonSchwartz SpinHalf,
      ⟪sbToL2 x, sbToL2 (enlargedTransInt spinHalfSu2 α β κ γ τ δ y)⟫_ℂ =
        ⟪sbToL2 (enlargedTransInt spinHalfSu2 α β κ γ τ δ x), sbToL2 y⟫_ℂ) ∧
      (∀ (s s' : SpinHalf) (m n : ℕ), ⟪spinHalfTensorEquiv (s' ⊗ₜ[ℂ] TauCeti.hermiteFunctionLp ℂ m),
          ηg (spinHalfTensorEquiv (s ⊗ₜ[ℂ] TauCeti.hermiteFunctionLp ℂ n))⟫_ℂ =
        ⟪s', spinScale spinHalfSu2 δ s⟫_ℂ * (Complex.exp (γ * m + τ * n) *
          ⟪TauCeti.hermiteFunctionLp ℂ m, bosonSqueezeLp κ (TauCeti.hermiteFunctionLp ℂ n)⟫_ℂ)) ∧
      ηgInv ∘L ηg = 1 ∧ ηg ∘L ηgInv = 1 ∧ ηg.adjoint ∘L ηg ≠ 1 := by
  intro α β γ τ δ κ ηg ηgInv
  have hsym : ∀ x y : SpinBosonSchwartz SpinHalf,
      ⟪sbToL2 x, sbToL2 (enlargedTransInt spinHalfSu2 α β κ γ τ δ y)⟫_ℂ =
        ⟪sbToL2 (enlargedTransInt spinHalfSu2 α β κ γ τ δ x), sbToL2 y⟫_ℂ := by
    rw [enlargedTransInt_isSymmetric_iff]
    refine ⟨?_, fun _ ↦ ?_⟩ <;> simp [α, β, γ, τ, δ, Complex.ofReal_exp] <;> norm_num
  have hmat : ∀ (s s' : SpinHalf) (m n : ℕ),
      ⟪spinHalfTensorEquiv (s' ⊗ₜ[ℂ] TauCeti.hermiteFunctionLp ℂ m),
          ηg (spinHalfTensorEquiv (s ⊗ₜ[ℂ] TauCeti.hermiteFunctionLp ℂ n))⟫_ℂ =
        ⟪s', spinScale spinHalfSu2 δ s⟫_ℂ * (Complex.exp (γ * m + τ * n) *
          ⟪TauCeti.hermiteFunctionLp ℂ m, bosonSqueezeLp κ (TauCeti.hermiteFunctionLp ℂ n)⟫_ℂ) := by
    intro s s' m n
    simp only [ηg, enlargedDysonMapCLM_toCLM, spinHalfBosonMap_tensor,
      ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      enlargedBosonUnitary_apply, bosonExpNumberUnitary_hermiteFunctionLp, map_smul,
      spinHalfTensorEquiv.inner_map_map, TensorProduct.inner_tmul, inner_smul_right,
      inner_hermiteFunctionLp_bosonExpNumberUnitary, Complex.exp_add]; ring
  have hLR : ηgInv ∘L ηg = 1 ∧ ηg ∘L ηgInv = 1 :=
    ⟨ContinuousLinearMap.ext fun _ ↦ by simp [ηg, ηgInv],
     ContinuousLinearMap.ext fun _ ↦ by simp [ηg, ηgInv]⟩
  have hmetric_ne : ηg.adjoint ∘L ηg ≠ 1 := by
    rw [← enlargedMetric_def, enlargedMetric_eq]; intro heq
    have hval := DFunLike.congr_fun heq (ketUp 0)
    rw [← spinHalfTensorEquiv_spinUp_hermite 0, spinHalfBosonMap_tensor,
      ContinuousLinearMap.id_apply, one_apply_eq_self, spinHalfScale_spinUp,
      TensorProduct.smul_tmul, TensorProduct.tmul_smul, map_smul] at hval
    have hnorm := congrArg norm hval
    rw [norm_smul, spinHalfTensorEquiv_spinUp_hermite, norm_ketUp, mul_one,
      show 2 * (δ.re : ℂ) / 2 = ((0.5 : ℝ) : ℂ) by simp [δ],
      Complex.norm_exp_ofReal] at hnorm
    exact absurd (Real.exp_injective (hnorm.trans Real.exp_zero.symm)) (by norm_num)
  exact ⟨one_ne_zero, one_ne_zero, hsym, hmat, hLR.1, hLR.2, hmetric_ne⟩

/-- Continuity extension of the no-go proposition (`MovingBoundRev.tex:374-376`): if $\gamma$ and
$\tau$ are continuous at $t$ and $\gamma_{\mathrm{R}}(s) = \tau_{\mathrm{R}}(s) = 0$ on a
punctured neighborhood of $t$, then $\gamma_{\mathrm{R}}(t) = \tau_{\mathrm{R}}(t) = 0$. -/
theorem nogo_enlarged_dysonMap_of_tendsto {γ τ : ℝ → ℂ} {t : ℝ}
    (hγ : ContinuousAt γ t) (hτ : ContinuousAt τ t)
    (h : ∀ᶠ s in 𝓝[≠] t, (γ s).re = 0 ∧ (τ s).re = 0) :
    (γ t).re = 0 ∧ (τ t).re = 0 := by
  have : Filter.NeBot (𝓝[≠] t) := NormedField.nhdsNE_neBot t
  exact ⟨tendsto_nhds_unique_of_eventuallyEq
      ((Complex.continuous_re.continuousAt.comp hγ).tendsto.mono_left nhdsWithin_le_nhds)
      tendsto_const_nhds (h.mono fun _ hs ↦ hs.1),
    tendsto_nhds_unique_of_eventuallyEq
      ((Complex.continuous_re.continuousAt.comp hτ).tendsto.mono_left nhdsWithin_le_nhds)
      tendsto_const_nhds (h.mono fun _ hs ↦ hs.2)⟩

/-- Punctured-neighborhood no-go corollary (`MovingBoundRev.tex:374-376`): if $\gamma, \tau$ are
continuous at $t$, $\alpha(s) \neq 0$ and $\kappa(s) \neq 0$ on a punctured neighborhood of $t$,
and Hermiticity and bounded invertibility hold on $\mathcal{N}_{\neq}(t)$, then
$\gamma_{\mathrm{R}}(t) = \tau_{\mathrm{R}}(t) = 0$. -/
theorem nogo_enlarged_dysonMap_of_eventually_ne
    {ωf ωb α β γ τ δ γ' τ' δ' : ℝ → ℂ} {κ κ' : ℝ → ℝ} {t : ℝ}
    (hne : ∀ᶠ s in 𝓝[≠] t, α s ≠ 0 ∧ κ s ≠ 0)
    (hγ : ContinuousAt γ t) (hτ : ContinuousAt τ t)
    (hherm : ∀ᶠ s in 𝓝[≠] t, ∀ x y : SpinBosonSchwartz SpinHalf,
      ⟪sbToL2 x, sbToL2 (enlargedTransHam spinHalfSu2 (ωf s) (ωb s) (α s) (β s)
        (κ s) (κ' s) (γ s) (τ s) (δ s) (γ' s) (τ' s) (δ' s) y)⟫_ℂ =
        ⟪sbToL2 (enlargedTransHam spinHalfSu2 (ωf s) (ωb s) (α s) (β s)
          (κ s) (κ' s) (γ s) (τ s) (δ s) (γ' s) (τ' s) (δ' s) x), sbToL2 y⟫_ℂ)
    (hη : ∀ᶠ s in 𝓝[≠] t, ∃ ηg ηgInv : SpinHalfBoson →L[ℂ] SpinHalfBoson,
      (∀ (s' s'' : SpinHalf) (m n : ℕ),
        ⟪spinHalfTensorEquiv (s'' ⊗ₜ[ℂ] TauCeti.hermiteFunctionLp ℂ m),
            ηg (spinHalfTensorEquiv (s' ⊗ₜ[ℂ] TauCeti.hermiteFunctionLp ℂ n))⟫_ℂ =
          ⟪s'', spinScale spinHalfSu2 (δ s) s'⟫_ℂ * (Complex.exp (γ s * m + τ s * n) *
            ⟪TauCeti.hermiteFunctionLp ℂ m,
              bosonSqueezeLp (κ s) (TauCeti.hermiteFunctionLp ℂ n)⟫_ℂ)) ∧
        ηgInv ∘L ηg = 1 ∧ ηg ∘L ηgInv = 1) :
    (γ t).re = 0 ∧ (τ t).re = 0 := by
  refine nogo_enlarged_dysonMap_of_tendsto hγ hτ ?_
  filter_upwards [hne, hherm, hη] with s ⟨hαs, hκs⟩ hhs hηs
  have hres := nogo_enlarged_dysonMap hαs hκs hhs hηs
  exact ⟨hres.1, hres.2.1⟩

/-- Isolated-zero no-go corollary (`MovingBoundRev.tex:374-376`): when $\alpha$ is continuous
at $t$ with $\alpha(t) \neq 0$ and $\kappa(s) \neq 0$ on a punctured neighborhood of $t$
(allowing $\kappa(t) = 0$), continuity of $\gamma, \tau$ at $t$ together with Hermiticity and
bounded invertibility on $\mathcal{N}_{\neq}(t)$ forces
$\gamma_{\mathrm{R}}(t) = \tau_{\mathrm{R}}(t) = 0$. -/
theorem nogo_enlarged_dysonMap_of_isolated_zero
    {ωf ωb α β γ τ δ γ' τ' δ' : ℝ → ℂ} {κ κ' : ℝ → ℝ} {t : ℝ}
    (hα_cont : ContinuousAt α t) (hα : α t ≠ 0) (hκ : ∀ᶠ s in 𝓝[≠] t, κ s ≠ 0)
    (hγ : ContinuousAt γ t) (hτ : ContinuousAt τ t)
    (hherm : ∀ᶠ s in 𝓝[≠] t, ∀ x y : SpinBosonSchwartz SpinHalf,
      ⟪sbToL2 x, sbToL2 (enlargedTransHam spinHalfSu2 (ωf s) (ωb s) (α s) (β s)
        (κ s) (κ' s) (γ s) (τ s) (δ s) (γ' s) (τ' s) (δ' s) y)⟫_ℂ =
        ⟪sbToL2 (enlargedTransHam spinHalfSu2 (ωf s) (ωb s) (α s) (β s)
          (κ s) (κ' s) (γ s) (τ s) (δ s) (γ' s) (τ' s) (δ' s) x), sbToL2 y⟫_ℂ)
    (hη : ∀ᶠ s in 𝓝[≠] t, ∃ ηg ηgInv : SpinHalfBoson →L[ℂ] SpinHalfBoson,
      (∀ (s' s'' : SpinHalf) (m n : ℕ),
        ⟪spinHalfTensorEquiv (s'' ⊗ₜ[ℂ] TauCeti.hermiteFunctionLp ℂ m),
            ηg (spinHalfTensorEquiv (s' ⊗ₜ[ℂ] TauCeti.hermiteFunctionLp ℂ n))⟫_ℂ =
          ⟪s'', spinScale spinHalfSu2 (δ s) s'⟫_ℂ * (Complex.exp (γ s * m + τ s * n) *
            ⟪TauCeti.hermiteFunctionLp ℂ m,
              bosonSqueezeLp (κ s) (TauCeti.hermiteFunctionLp ℂ n)⟫_ℂ)) ∧
        ηgInv ∘L ηg = 1 ∧ ηg ∘L ηgInv = 1) :
    (γ t).re = 0 ∧ (τ t).re = 0 :=
  nogo_enlarged_dysonMap_of_eventually_ne
    (((hα_cont.eventually_ne hα).filter_mono nhdsWithin_le_nhds).and hκ)
    hγ hτ hherm hη
end EnlargedMetricAndNoGo
end EnlargedDysonNoGo

/-! ## 2. Unitary Squeezing Frames and Transported Invariant (§4) -/

section SqueezingFrames
section FrameIdentity
variable {Hs : Type*} [NormedAddCommGroup Hs] [InnerProductSpace ℂ Hs]

/-- Exact frame identity `(\ref{frameidentity})` (`MovingBoundRev.tex:395`):
$h_\kappa(t) = S_\kappa(t) h_0(t) S_\kappa^{-1}(t) + i \dot{S}_\kappa(t) S_\kappa^{-1}(t)$. -/
theorem squeezedFrameHam_eq (R : Su2SpinOp Hs) (af ab κ κ' : ℝ) (g : ℂ) :
    dysonPartnerHermHam R af ab κ κ' g = (sbOp (.id ℂ Hs)
      (bosonSqueezeSchwartz κ).toContinuousLinearMap).comp ((nonSqueezeHam R af ab g).comp
        (sbOp (.id ℂ Hs) (bosonSqueezeSchwartz (-κ)).toContinuousLinearMap)) +
      Complex.I • ((κ' : ℂ) • sbOp (.id ℂ Hs) bosonSqueezeGen) := by
  have h1 : (sbOp (.id ℂ Hs) (bosonSqueezeSchwartz κ).toContinuousLinearMap).comp
      ((sbOp R.s0 (.id ℂ BosonSchwartz)).comp
        (sbOp (.id ℂ Hs) (bosonSqueezeSchwartz (-κ)).toContinuousLinearMap)) =
      sbOp R.s0 (.id ℂ BosonSchwartz) := by ext s f; simp [sbOp_tmul]
  have h2 : (sbOp (.id ℂ Hs) (bosonSqueezeSchwartz κ).toContinuousLinearMap).comp
      ((sbOp (.id ℂ Hs) bosonNumberSchwartz).comp
        (sbOp (.id ℂ Hs) (bosonSqueezeSchwartz (-κ)).toContinuousLinearMap)) =
      sbOp (.id ℂ Hs) ((Real.cosh (2 * κ) : ℂ) • bosonNumberSchwartz -
        ((Real.sinh (2 * κ) / 2 : ℝ) : ℂ) • (bosonCreateOp.comp bosonCreateOp +
          bosonAnnihilOp.comp bosonAnnihilOp) + ((Real.sinh κ ^ 2 : ℝ) : ℂ) • .id ℂ _) := by
    rw [← sbOp_comp, ← sbOp_comp, ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp,
      bosonSqueezeSchwartz_conj_numberSchwartz]
  have h3 : (sbOp (.id ℂ Hs) (bosonSqueezeSchwartz κ).toContinuousLinearMap).comp
      ((sbOp R.sp bosonCreateOp).comp (sbOp (.id ℂ Hs)
        (bosonSqueezeSchwartz (-κ)).toContinuousLinearMap)) =
      sbOp R.sp ((Real.cosh κ : ℂ) • bosonCreateOp - (Real.sinh κ : ℂ) • bosonAnnihilOp) := by
    rw [← sbOp_comp, ← sbOp_comp, ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp,
      bosonSqueezeSchwartz_conj_createOp]
  have h4 : (sbOp (.id ℂ Hs) (bosonSqueezeSchwartz κ).toContinuousLinearMap).comp
      ((sbOp R.sm bosonAnnihilOp).comp (sbOp (.id ℂ Hs)
        (bosonSqueezeSchwartz (-κ)).toContinuousLinearMap)) =
      sbOp R.sm ((Real.cosh κ : ℂ) • bosonAnnihilOp - (Real.sinh κ : ℂ) • bosonCreateOp) := by
    rw [← sbOp_comp, ← sbOp_comp, ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp,
      bosonSqueezeSchwartz_conj_annihilOp]
  have hgen : Complex.I • ((κ' : ℂ) • sbOp (.id ℂ Hs) bosonSqueezeGen) =
      (Complex.I * ((κ' / 2 : ℝ) : ℂ)) • sbOp (.id ℂ Hs)
        (bosonCreateOp.comp bosonCreateOp - bosonAnnihilOp.comp bosonAnnihilOp) := by
    rw [bosonSqueezeGen_def, sbOp_smul_right, smul_smul, smul_smul]; congr 1; push_cast; ring
  apply LinearMap.ext; intro x
  simp only [dysonPartnerHermHam_def, nonSqueezeHam_def, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, map_add, map_smul, hgen]
  have h1x := LinearMap.congr_fun h1 x; have h2x := LinearMap.congr_fun h2 x
  have h3x := LinearMap.congr_fun h3 x; have h4x := LinearMap.congr_fun h4 x
  simp only [LinearMap.comp_apply] at h1x h2x h3x h4x; rw [h1x, h2x, h3x, h4x]
end FrameIdentity

section PropagatorIdentity
/-- Strong $L^2$ derivative of $s \mapsto S_{\kappa(s)}\varphi$ at $t$ for fixed Schwartz
$\varphi$. -/
theorem hasDerivAt_spinHalfBosonSqueeze {κ : ℝ → ℝ} {t κ' : ℝ} (hκ : HasDerivAt κ κ' t)
    (φ : SpinBosonSchwartz SpinHalf) :
    HasDerivAt (fun s : ℝ ↦ spinHalfBosonSqueeze (κ s) (sbToSpinHalfBoson φ))
      ((κ' : ℂ) • sbToSpinHalfBoson (sbOp (.id ℂ SpinHalf) bosonSqueezeGen
        (sbOp (.id ℂ SpinHalf) (bosonSqueezeSchwartz (κ t)).toContinuousLinearMap φ))) t := by
  induction φ using TensorProduct.inductionOn with
  | add _ _ hx hy =>
    exact (hx.fun_add hy).congr_of_eventuallyEq (.of_forall fun _ ↦ by simp [map_add])
      |>.congr_deriv (by simp [map_add, smul_add])
  | tmul sp f =>
    let L : BosonSpace →L[ℂ] SpinHalfBoson :=
      (spinHalfTensorEquiv.toContinuousLinearEquiv.toContinuousLinearMap).comp
        ((TensorProduct.mkL ℂ SpinHalf BosonSpace) sp)
    rw [show (fun s : ℝ ↦ spinHalfBosonSqueeze (κ s) (sbToSpinHalfBoson (sp ⊗ₜ[ℂ] f))) =
        fun s : ℝ ↦ L (bosonSqueezeLp (κ s) (f.toLp 2 volume)) from
        funext fun s ↦ by simp [L, sbToSpinHalfBoson_def]]
    refine ((L.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_bosonSqueezeLp hκ f)).congr_deriv ?_
    rw [ContinuousLinearMap.coe_restrictScalars', map_smul, sbOp_tmul,
      ContinuousLinearMap.id_apply, ContinuousLinearEquiv.coe_coe, sbOp_tmul,
      ContinuousLinearMap.id_apply, sbToSpinHalfBoson_def, LinearMap.comp_apply, sbToL2_tmul]
    simp only [L, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, TensorProduct.mkL_apply_apply]; rfl

/-- Strong continuity of $\kappa \mapsto S_\kappa \psi$ for every $\psi \in \mathrm{BosonSpace}$. -/
theorem continuous_bosonSqueezeLp_apply (ψ : BosonSpace) :
    Continuous (fun κ : ℝ ↦ bosonSqueezeLp κ ψ) := by
  let S : Submodule ℂ BosonSpace := Submodule.span ℂ (Set.range (TauCeti.hermiteFunctionLp ℂ))
  have hS_cont : ∀ v ∈ S, Continuous (fun κ : ℝ ↦ bosonSqueezeLp κ v) := fun v hv ↦ by
    induction hv using Submodule.span_induction with
    | mem _ hy =>
      obtain ⟨n, rfl⟩ := hy; rw [← hermiteSchwartzComplex_toLp n]
      exact continuous_iff_continuousAt.mpr fun κ₀ ↦
        (hasDerivAt_bosonSqueezeLp (hasDerivAt_id κ₀) (hermiteSchwartzComplex n)).continuousAt
    | zero => simpa using continuous_const
    | add _ _ _ _ ihu ihv => simp_rw [map_add]; exact ihu.add ihv
    | smul c _ _ ihu =>
      simp_rw [map_smul]; exact (continuous_const : Continuous fun _ : ℝ ↦ c).smul ihu
  have hclos : ψ ∈ closure (S : Set BosonSpace) := hermiteSpan_dense ψ
  rw [Metric.continuous_iff]; intro κ₀ ε hε
  obtain ⟨v, hvS, hvdist⟩ := Metric.mem_closure_iff.mp hclos (ε / 3) (by positivity)
  obtain ⟨δ, hδ, hvcont⟩ := Metric.continuous_iff.mp (hS_cont v hvS) κ₀ (ε / 3) (by positivity)
  refine ⟨δ, hδ, fun κ hκ ↦ ?_⟩
  calc dist (bosonSqueezeLp κ ψ) (bosonSqueezeLp κ₀ ψ)
      ≤ dist (bosonSqueezeLp κ ψ) (bosonSqueezeLp κ v) +
          dist (bosonSqueezeLp κ v) (bosonSqueezeLp κ₀ v) +
          dist (bosonSqueezeLp κ₀ v) (bosonSqueezeLp κ₀ ψ) := dist_triangle4 _ _ _ _
    _ = dist ψ v + dist (bosonSqueezeLp κ v) (bosonSqueezeLp κ₀ v) + dist v ψ := by
          rw [(bosonSqueezeLp κ).dist_map, (bosonSqueezeLp κ₀).dist_map]
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith [hvdist, hvcont κ hκ, dist_comm ψ v]
    _ = ε := by ring

/-- Strong continuity of $\kappa \mapsto S_\kappa \varphi$ on `SpinHalfBoson`. -/
theorem continuous_spinHalfBosonSqueeze_apply (φ : SpinHalfBoson) :
    Continuous (fun κ : ℝ ↦ spinHalfBosonSqueeze κ φ) := by
  have hfun : (fun κ : ℝ ↦ spinHalfBosonSqueeze κ φ) =
      (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 2 ↦ BosonSpace)).symm ∘
        fun κ i ↦ bosonSqueezeLp κ (φ i) := funext fun κ ↦ by
    ext i; simp [spinHalfBosonSqueeze_apply_coord]
  rw [hfun]; exact (PiLp.continuousLinearEquiv 2 ℂ _).symm.continuous.comp
    (continuous_pi fun i ↦ continuous_bosonSqueezeLp_apply (φ i))

private lemma hasDerivAt_squeezed_comp {κ : ℝ → ℝ} {φ : ℝ → SpinHalfBoson} {t κ' : ℝ}
    {φ' : SpinHalfBoson} (hκ : HasDerivAt κ κ' t) (hφ : HasDerivAt φ φ' t)
    (x₀ : SpinBosonSchwartz SpinHalf) (hx₀ : φ t = sbToSpinHalfBoson x₀) :
    HasDerivAt (fun s : ℝ ↦ spinHalfBosonSqueeze (κ s) (φ s))
      (spinHalfBosonSqueeze (κ t) φ' + (κ' : ℂ) • sbToSpinHalfBoson (sbOp (.id ℂ SpinHalf)
        bosonSqueezeGen (sbOp (.id ℂ SpinHalf)
          (bosonSqueezeSchwartz (κ t)).toContinuousLinearMap x₀))) t := by
  rw [hasDerivAt_iff_tendsto_slope]
  have h1 : Filter.Tendsto (fun s : ℝ ↦ spinHalfBosonSqueeze (κ s) (slope φ t s)) (𝓝[≠] t)
      (𝓝 (spinHalfBosonSqueeze (κ t) φ')) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    have hs := Metric.tendsto_nhds.mp (hasDerivAt_iff_tendsto_slope.mp hφ) (ε / 2) (by positivity)
    have hc := Metric.tendsto_nhds.mp (((continuous_spinHalfBosonSqueeze_apply
      φ').continuousAt.comp hκ.continuousAt).tendsto.mono_left
        (nhdsWithin_le_nhds (s := ({t}ᶜ : Set ℝ)))) (ε / 2) (by positivity)
    filter_upwards [hs, hc] with s hs1 hs2
    calc dist (spinHalfBosonSqueeze (κ s) (slope φ t s)) (spinHalfBosonSqueeze (κ t) φ')
        ≤ dist (spinHalfBosonSqueeze (κ s) (slope φ t s)) (spinHalfBosonSqueeze (κ s) φ') +
            dist (spinHalfBosonSqueeze (κ s) φ') (spinHalfBosonSqueeze (κ t) φ') :=
          dist_triangle _ _ _
      _ = dist (slope φ t s) φ' +
            dist (spinHalfBosonSqueeze (κ s) φ') (spinHalfBosonSqueeze (κ t) φ') := by
          rw [(spinHalfBosonSqueeze (κ s)).dist_map]
      _ < ε / 2 + ε / 2 := add_lt_add hs1 hs2
      _ = ε := by ring
  refine (h1.add (hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_spinHalfBosonSqueeze hκ x₀))).congr'
    (Filter.eventually_of_mem self_mem_nhdsWithin fun s _ ↦ ?_)
  simp only [slope_def_module, ← IsScalarTower.algebraMap_smul ℂ (s - t)⁻¹, hx₀, map_sub,
    map_smul, ← smul_add]; abel_nf

/-- **Propagator Identity (`\ref{propagatoridentity}`, `MovingBoundRev.tex:400`)**:
if $\varphi$ solves $i\dot{\varphi} = h_0(t)\varphi$ at $t$, then
$\psi(s) = S_{\kappa(s)}\varphi(s)$ solves $i\dot{\psi} = h_\kappa(t)\psi$ at $t$. -/
theorem schrodinger_squeezedFrame_propagator (κ af ab : ℝ → ℝ) (g : ℝ → ℂ)
    (φ : ℝ → SpinHalfBoson) (t κ' : ℝ) (hκ : HasDerivAt κ κ' t)
    (x₀ : SpinBosonSchwartz SpinHalf) (hx₀ : φ t = sbToSpinHalfBoson x₀) (hφ : HasDerivAt φ
      (-Complex.I • sbToSpinHalfBoson (nonSqueezeHamHalf (af t) (ab t) (g t) x₀)) t) :
    HasDerivAt (fun s : ℝ ↦ spinHalfBosonSqueeze (κ s) (φ s)) (-Complex.I • sbToSpinHalfBoson
      (dysonPartnerHermHam spinHalfSu2 (af t) (ab t) (κ t) κ' (g t) (sbOp (.id ℂ SpinHalf)
        (bosonSqueezeSchwartz (κ t)).toContinuousLinearMap x₀))) t := by
  refine (hasDerivAt_squeezed_comp hκ hφ x₀ hx₀).congr_deriv ?_
  have hs := LinearMap.congr_fun (squeezedFrameHam_eq spinHalfSu2 (af t) (ab t) (κ t) κ' (g t))
    (sbOp (.id ℂ SpinHalf) (bosonSqueezeSchwartz (κ t)).toContinuousLinearMap x₀)
  have hss : (sbOp (.id ℂ SpinHalf) (bosonSqueezeSchwartz (-(κ t))).toContinuousLinearMap).comp
      (sbOp (.id ℂ SpinHalf) (bosonSqueezeSchwartz (κ t)).toContinuousLinearMap) =
        LinearMap.id := by
    ext s f; simp [sbOp_tmul]
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply] at hs
  rw [← LinearMap.comp_apply (f := sbOp (.id ℂ SpinHalf)
    (bosonSqueezeSchwartz (-(κ t))).toContinuousLinearMap), hss, LinearMap.id_apply] at hs
  rw [hs]; simp only [map_add, map_smul, smul_add, smul_smul, nonSqueezeHamHalf_def,
    spinHalfBosonSqueeze_sbToSpinHalfBoson, ← mul_assoc,
    show -Complex.I * Complex.I = (1 : ℂ) by rw [neg_mul, Complex.I_mul_I, neg_neg], one_mul]

private lemma hasDerivAt_norm_sq_state {δ : ℝ → SpinHalfBoson} {δ' : SpinHalfBoson} {t : ℝ}
    (hδ : HasDerivAt δ δ' t) : HasDerivAt (fun s ↦ ‖δ s‖ ^ 2) (2 * (⟪δ t, δ'⟫_ℂ).re) t := by
  have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hδ.inner ℂ hδ)
  refine hre.congr_of_eventuallyEq (.of_forall fun s ↦ by
    simp only [Function.comp_apply, Complex.reCLM_apply, inner_self_eq_norm_sq_to_K,
      Complex.coe_algebraMap, ← Complex.ofReal_pow, Complex.ofReal_re]) |>.congr_deriv ?_
  rw [Complex.reCLM_apply, Complex.add_re, ← inner_conj_symm (δ t) δ', Complex.conj_re]; ring

/-- Uniqueness of Schwartz-core solutions to the squeezed-frame Schrödinger equation on `[0, T]`. -/
theorem squeezedFrame_propagator_unique (κ κ' af ab : ℝ → ℝ) (g : ℝ → ℂ) {T : ℝ} (hT : 0 ≤ T)
    (ψ₁ ψ₂ : ℝ → SpinHalfBoson) (x₁ x₂ : ℝ → SpinBosonSchwartz SpinHalf)
    (hx₁ : ∀ t ∈ Set.Icc (0 : ℝ) T, ψ₁ t = sbToSpinHalfBoson (x₁ t))
    (hx₂ : ∀ t ∈ Set.Icc (0 : ℝ) T, ψ₂ t = sbToSpinHalfBoson (x₂ t))
    (hψ₁ : ∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivAt ψ₁ (-Complex.I • sbToSpinHalfBoson
      (dysonPartnerHermHam spinHalfSu2 (af t) (ab t) (κ t) (κ' t) (g t) (x₁ t))) t)
    (hψ₂ : ∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivAt ψ₂ (-Complex.I • sbToSpinHalfBoson
      (dysonPartnerHermHam spinHalfSu2 (af t) (ab t) (κ t) (κ' t) (g t) (x₂ t))) t)
    (hinit : ψ₁ 0 = ψ₂ 0) : ∀ t ∈ Set.Icc (0 : ℝ) T, ψ₁ t = ψ₂ t := by
  let d := fun s ↦ ψ₁ s - ψ₂ s
  have hderiv (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) T) : HasDerivAt (fun s ↦ ‖d s‖ ^ 2) 0 t := by
    have hd : HasDerivAt d (-Complex.I • sbToSpinHalfBoson
        (dysonPartnerHermHam spinHalfSu2 (af t) (ab t) (κ t) (κ' t) (g t) (x₁ t - x₂ t))) t := by
      convert (hψ₁ t ht).sub (hψ₂ t ht) using 1; simp only [map_sub, smul_sub]
    refine (hasDerivAt_norm_sq_state hd).congr_deriv ?_
    rw [show d t = sbToSpinHalfBoson (x₁ t - x₂ t) by simp [d, hx₁ t ht, hx₂ t ht, map_sub]]
    let u := x₁ t - x₂ t
    let z := ⟪sbToSpinHalfBoson u, sbToSpinHalfBoson
      (dysonPartnerHermHam spinHalfSu2 (af t) (ab t) (κ t) (κ' t) (g t) u)⟫_ℂ
    have hsym := (dysonPartnerHermHam_isSymmetric spinHalfSu2 (af t) (ab t) (κ t) (κ' t) (g t)
      u u).symm
    rw [← inner_sbToSpinHalfBoson, ← inner_sbToSpinHalfBoson] at hsym
    have hreal : z.im = 0 := by
      have him := congrArg Complex.im (by simpa [z, inner_conj_symm] using hsym : star z = z)
      simp only [Complex.star_def, Complex.conj_im] at him; linarith
    change 2 * (⟪sbToSpinHalfBoson u, -Complex.I • sbToSpinHalfBoson
      (dysonPartnerHermHam spinHalfSu2 (af t) (ab t) (κ t) (κ' t) (g t) u)⟫_ℂ).re = 0
    rw [inner_smul_right, Complex.mul_re]
    change 2 * ((-Complex.I).re * z.re - (-Complex.I).im * z.im) = 0; simp [hreal]
  intro t ht
  have hle := (Convex.norm_image_sub_le_of_norm_deriv_le (fun s hs ↦ (hderiv s hs).differentiableAt)
    (fun s hs ↦ by rw [(hderiv s hs).deriv, norm_zero]) (convex_Icc 0 T) (Set.left_mem_Icc.mpr hT)
    ht).trans_eq (zero_mul _)
  rw [norm_le_zero_iff, sub_eq_zero, show ‖d 0‖ ^ 2 = 0 by simp [d, hinit],
    sq_eq_zero_iff, norm_eq_zero] at hle
  exact sub_eq_zero.mp hle

/-- Propagator identity `(\ref{propagatoridentity})` on `[0, T]`. -/
theorem squeezedFrame_propagator_eq_squeeze (κ κ' af ab : ℝ → ℝ) (g : ℝ → ℂ) {T : ℝ} (hT : 0 ≤ T)
    (hκ : ∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivAt κ (κ' t) t) (φ ψ : ℝ → SpinHalfBoson)
    (x y : ℝ → SpinBosonSchwartz SpinHalf)
    (hx : ∀ t ∈ Set.Icc (0 : ℝ) T, φ t = sbToSpinHalfBoson (x t))
    (hy : ∀ t ∈ Set.Icc (0 : ℝ) T, ψ t = sbToSpinHalfBoson (y t))
    (hφ : ∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivAt φ
      (-Complex.I • sbToSpinHalfBoson (nonSqueezeHamHalf (af t) (ab t) (g t) (x t))) t)
    (hψ : ∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivAt ψ (-Complex.I • sbToSpinHalfBoson
      (dysonPartnerHermHam spinHalfSu2 (af t) (ab t) (κ t) (κ' t) (g t) (y t))) t)
    (hinit : ψ 0 = spinHalfBosonSqueeze (κ 0) (φ 0)) :
    ∀ t ∈ Set.Icc (0 : ℝ) T, ψ t = spinHalfBosonSqueeze (κ t) (φ t) :=
  squeezedFrame_propagator_unique κ κ' af ab g hT ψ (fun s ↦ spinHalfBosonSqueeze (κ s) (φ s)) y
    (fun s ↦ sbOp (.id ℂ SpinHalf) (bosonSqueezeSchwartz (κ s)).toContinuousLinearMap (x s))
    hy (fun t ht ↦ by rw [hx t ht, spinHalfBosonSqueeze_sbToSpinHalfBoson]) hψ
    (fun t ht ↦ schrodinger_squeezedFrame_propagator κ af ab g φ t (κ' t) (hκ t ht) (x t)
      (hx t ht) (hφ t ht)) hinit
end PropagatorIdentity

section TransportedInvariant
variable {Hs : Type*} [NormedAddCommGroup Hs] [InnerProductSpace ℂ Hs]

/-- Transported dynamical invariant $Q_\kappa = S_\kappa Q S_\kappa^{-1}$ (`\ref{Qkappa}`). -/
noncomputable def transportedCharge (R : Su2SpinOp Hs) (κ : ℝ) :
    SpinBosonSchwartz Hs →ₗ[ℂ] SpinBosonSchwartz Hs :=
  (sbOp (.id ℂ Hs) (bosonSqueezeSchwartz κ).toContinuousLinearMap).comp
    ((chargeOp R).comp (sbOp (.id ℂ Hs) (bosonSqueezeSchwartz (-κ)).toContinuousLinearMap))
theorem transportedCharge_def (R : Su2SpinOp Hs) (κ : ℝ) :
    transportedCharge R κ = (sbOp (.id ℂ Hs) (bosonSqueezeSchwartz κ).toContinuousLinearMap).comp
      ((chargeOp R).comp (sbOp (.id ℂ Hs) (bosonSqueezeSchwartz (-κ)).toContinuousLinearMap)) := by
  rfl
theorem transportedCharge_eq (R : Su2SpinOp Hs) (κ : ℝ) :
    transportedCharge R κ = sbOp (.id ℂ Hs) ((bosonSqueezeSchwartz κ).toContinuousLinearMap ∘L
      bosonNumberSchwartz ∘L (bosonSqueezeSchwartz (-κ)).toContinuousLinearMap) -
      sbOp R.s0 (.id ℂ BosonSchwartz) := by ext s f; simp [transportedCharge_def, chargeOp_def]
theorem transportedCharge_eq_quad (R : Su2SpinOp Hs) (κ : ℝ) :
    transportedCharge R κ = sbOp (.id ℂ Hs) ((Real.cosh (2 * κ) : ℂ) • bosonNumberSchwartz -
      ((Real.sinh (2 * κ) / 2 : ℝ) : ℂ) • (bosonCreateOp.comp bosonCreateOp +
        bosonAnnihilOp.comp bosonAnnihilOp) + ((Real.sinh κ ^ 2 : ℝ) : ℂ) • .id ℂ _) -
      sbOp R.s0 (.id ℂ BosonSchwartz) := by
  rw [transportedCharge_eq, bosonSqueezeSchwartz_conj_numberSchwartz]

/-- Time derivative $\partial_t Q_\kappa = \dot{\kappa}[K, Q_\kappa]$ on `SpinBosonSchwartz Hs`. -/
noncomputable def transportedChargeDeriv (R : Su2SpinOp Hs) (κ κ' : ℝ) :
    SpinBosonSchwartz Hs →ₗ[ℂ] SpinBosonSchwartz Hs :=
  (κ' : ℂ) • ((sbOp (.id ℂ Hs) bosonSqueezeGen).comp (transportedCharge R κ) -
    (transportedCharge R κ).comp (sbOp (.id ℂ Hs) bosonSqueezeGen))
theorem transportedChargeDeriv_def (R : Su2SpinOp Hs) (κ κ' : ℝ) :
    transportedChargeDeriv R κ κ' = (κ' : ℂ) • ((sbOp (.id ℂ Hs) bosonSqueezeGen).comp
      (transportedCharge R κ) - (transportedCharge R κ).comp (sbOp (.id ℂ Hs) bosonSqueezeGen)) :=
  by rfl

private lemma bosonSqueezeGen_comm_quad (κ : ℝ) :
    bosonSqueezeGen ∘L ((Real.cosh (2 * κ) : ℂ) • bosonNumberSchwartz -
        ((Real.sinh (2 * κ) / 2 : ℝ) : ℂ) • (bosonCreateOp.comp bosonCreateOp +
          bosonAnnihilOp.comp bosonAnnihilOp) + ((Real.sinh κ ^ 2 : ℝ) : ℂ) • .id ℂ _) -
      ((Real.cosh (2 * κ) : ℂ) • bosonNumberSchwartz - ((Real.sinh (2 * κ) / 2 : ℝ) : ℂ) •
        (bosonCreateOp.comp bosonCreateOp + bosonAnnihilOp.comp bosonAnnihilOp) +
        ((Real.sinh κ ^ 2 : ℝ) : ℂ) • .id ℂ _) ∘L bosonSqueezeGen =
      (2 * Real.sinh (2 * κ) : ℂ) • bosonNumberSchwartz - (Real.cosh (2 * κ) : ℂ) •
        (bosonCreateOp.comp bosonCreateOp + bosonAnnihilOp.comp bosonAnnihilOp) +
        (Real.sinh (2 * κ) : ℂ) • .id ℂ _ := by
  let C := bosonCreateOp.comp bosonCreateOp; let A := bosonAnnihilOp.comp bosonAnnihilOp
  have hNc := sub_eq_iff_eq_add'.mp bosonNumberSchwartz_comm_bosonCreateOp
  have hNa := (sub_eq_iff_eq_add'.mp bosonNumberSchwartz_comm_bosonAnnihilOp).trans
    (sub_eq_add_neg _ _).symm
  have hba := sub_eq_iff_eq_add'.mp bosonAnnihilOp_comm_bosonCreateOp
  have ha_c2 : bosonAnnihilOp ∘L C = C ∘L bosonAnnihilOp + (2 : ℂ) • bosonCreateOp := by
    change bosonAnnihilOp ∘L (bosonCreateOp ∘L bosonCreateOp) = _
    rw [← ContinuousLinearMap.comp_assoc, hba, ContinuousLinearMap.add_comp,
      ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_assoc, hba,
      ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_id, ContinuousLinearMap.comp_assoc]
    module
  have hCA : C ∘L A - A ∘L C = -((4 : ℂ) • bosonNumberSchwartz + (2 : ℂ) • .id ℂ _) := by
    have h1 : A ∘L C = bosonAnnihilOp ∘L (bosonAnnihilOp ∘L C) :=
      ContinuousLinearMap.comp_assoc _ _ _
    rw [h1, ha_c2, ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_smul,
      ← ContinuousLinearMap.comp_assoc bosonAnnihilOp C, ha_c2, ContinuousLinearMap.add_comp,
      ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_assoc C bosonAnnihilOp,
      show bosonAnnihilOp ∘L bosonAnnihilOp = A from rfl, hba, smul_add,
      ← bosonNumberSchwartz_def]
    module
  have hNC : bosonNumberSchwartz ∘L C - C ∘L bosonNumberSchwartz = (2 : ℂ) • C := by
    change bosonNumberSchwartz ∘L (bosonCreateOp ∘L bosonCreateOp) -
      (bosonCreateOp ∘L bosonCreateOp) ∘L bosonNumberSchwartz = _
    rw [← ContinuousLinearMap.comp_assoc, hNc, ContinuousLinearMap.add_comp,
      ContinuousLinearMap.comp_assoc, hNc, ContinuousLinearMap.comp_add]
    simp only [ContinuousLinearMap.comp_assoc]; module
  have hNA : bosonNumberSchwartz ∘L A - A ∘L bosonNumberSchwartz = (-2 : ℂ) • A := by
    change bosonNumberSchwartz ∘L (bosonAnnihilOp ∘L bosonAnnihilOp) -
      (bosonAnnihilOp ∘L bosonAnnihilOp) ∘L bosonNumberSchwartz = _
    rw [← ContinuousLinearMap.comp_assoc, hNa, ContinuousLinearMap.sub_comp,
      ContinuousLinearMap.comp_assoc, hNa, ContinuousLinearMap.comp_sub]
    simp only [ContinuousLinearMap.comp_assoc]; module
  have hKN : bosonSqueezeGen ∘L bosonNumberSchwartz - bosonNumberSchwartz ∘L bosonSqueezeGen =
      -(C + A) := by
    rw [bosonSqueezeGen_def]
    calc ((1 / 2 : ℂ) • (C - A)) ∘L bosonNumberSchwartz -
          bosonNumberSchwartz ∘L ((1 / 2 : ℂ) • (C - A))
        = (1 / 2 : ℂ) • ((C ∘L bosonNumberSchwartz - bosonNumberSchwartz ∘L C) -
            (A ∘L bosonNumberSchwartz - bosonNumberSchwartz ∘L A)) := by
          simp only [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul,
            ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]; module
      _ = (1 / 2 : ℂ) • (-((2 : ℂ) • C) - -((-2 : ℂ) • A)) := by
          rw [show C ∘L bosonNumberSchwartz - bosonNumberSchwartz ∘L C = -((2 : ℂ) • C) by
              rw [← hNC]; module,
            show A ∘L bosonNumberSchwartz - bosonNumberSchwartz ∘L A = -((-2 : ℂ) • A) by
              rw [← hNA]; module]
      _ = -(C + A) := by module
  have hKCA : bosonSqueezeGen ∘L (C + A) - (C + A) ∘L bosonSqueezeGen =
      -((4 : ℂ) • bosonNumberSchwartz + (2 : ℂ) • .id ℂ _) := by
    rw [bosonSqueezeGen_def]
    calc ((1 / 2 : ℂ) • (C - A)) ∘L (C + A) - (C + A) ∘L ((1 / 2 : ℂ) • (C - A))
        = C ∘L A - A ∘L C := by
          simp only [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul,
            ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add,
            ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]; module
      _ = _ := hCA
  have hre : (Real.cosh (2 * κ) : ℂ) • (bosonSqueezeGen ∘L bosonNumberSchwartz -
        bosonNumberSchwartz ∘L bosonSqueezeGen) - ((Real.sinh (2 * κ) / 2 : ℝ) : ℂ) •
        (bosonSqueezeGen ∘L (C + A) - (C + A) ∘L bosonSqueezeGen) =
      (2 * Real.sinh (2 * κ) : ℂ) • bosonNumberSchwartz - (Real.cosh (2 * κ) : ℂ) • (C + A) +
        (Real.sinh (2 * κ) : ℂ) • .id ℂ _ := by
    rw [hKN, hKCA, show ((Real.sinh (2 * κ) / 2 : ℝ) : ℂ) = (Real.sinh (2 * κ) : ℂ) / 2 by
      push_cast; rfl]
    simp only [smul_neg, sub_neg_eq_add, smul_add, smul_smul]
    rw [show (Real.sinh (2 * κ) : ℂ) / 2 * 4 = 2 * Real.sinh (2 * κ) by ring,
      show (Real.sinh (2 * κ) : ℂ) / 2 * 2 = Real.sinh (2 * κ) by ring]; module
  rw [← hre]
  simp only [ContinuousLinearMap.comp_add, ContinuousLinearMap.add_comp,
    ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_smul,
    ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp]
  module

/-- `transportedChargeDeriv` is the genuine $L^2$ slope limit $\partial_t Q_\kappa(t)$. -/
theorem tendsto_slope_sbToL2_transportedCharge (R : Su2SpinOp Hs) {κ : ℝ → ℝ} {t κ' : ℝ}
    (hκ : HasDerivAt κ κ' t) (x : SpinBosonSchwartz Hs) :
    Filter.Tendsto (slope (fun s : ℝ ↦ sbToL2 (transportedCharge R (κ s) x)) t) (𝓝[≠] t)
      (𝓝 (sbToL2 (transportedChargeDeriv R (κ t) κ' x))) := by
  have hsc : ∀ c : ℝ → ℝ, ∀ c' : ℝ, HasDerivAt c c' t → ∀ v : Hs ⊗[ℂ] BosonSpace,
      Filter.Tendsto (fun s ↦ (slope c t s : ℂ) • v) (𝓝[≠] t) (𝓝 ((c' : ℂ) • v)) := fun c c' hc v ↦
    ((Complex.ofRealCLM.continuous.tendsto c').comp (hasDerivAt_iff_tendsto_slope.mp hc)).smul
      tendsto_const_nhds
  have h1 : HasDerivAt (fun s ↦ Real.cosh (2 * κ s)) (2 * κ' * Real.sinh (2 * κ t)) t := by
    convert (Real.hasDerivAt_cosh (2 * κ t)).comp t (hκ.const_mul 2) using 1 <;> [skip; ring]
    ext s; simp [mul_comm]
  have h2 : HasDerivAt (fun s ↦ Real.sinh (2 * κ s) / 2) (κ' * Real.cosh (2 * κ t)) t := by
    convert ((Real.hasDerivAt_sinh (2 * κ t)).comp t (hκ.const_mul 2)).div_const 2 using 1 <;>
      [skip; ring]
    ext s; simp [mul_comm]
  have h3 : HasDerivAt (fun s ↦ Real.sinh (κ s) ^ 2) (κ' * Real.sinh (2 * κ t)) t := by
    refine (((Real.hasDerivAt_sinh (κ t)).comp t hκ).fun_pow 2).congr_deriv ?_
    dsimp only [Function.comp_apply]
    rw [Real.sinh_two_mul]; simp only [Nat.add_one_sub_one, pow_one]; ring
  have hsb_sub (A : Hs →L[ℂ] Hs) (B₁ B₂ : BosonSchwartz →L[ℂ] BosonSchwartz) :
      sbOp A (B₁ - B₂) = sbOp A B₁ - sbOp A B₂ := by ext s f; simp [TensorProduct.tmul_sub]
  let Nv := sbToL2 (sbOp (.id ℂ Hs) bosonNumberSchwartz x)
  let Qv := sbToL2 (sbOp (.id ℂ Hs)
    (bosonCreateOp.comp bosonCreateOp + bosonAnnihilOp.comp bosonAnnihilOp) x)
  let Iv := sbToL2 x
  have hlim : ((2 * κ' * Real.sinh (2 * κ t) : ℝ) : ℂ) • Nv -
      ((κ' * Real.cosh (2 * κ t) : ℝ) : ℂ) • Qv +
      ((κ' * Real.sinh (2 * κ t) : ℝ) : ℂ) • Iv =
      sbToL2 (transportedChargeDeriv R (κ t) κ' x) := by
    have hderiv_eq : transportedChargeDeriv R (κ t) κ' =
        (κ' : ℂ) • sbOp (.id ℂ Hs) ((2 * Real.sinh (2 * κ t) : ℂ) • bosonNumberSchwartz -
          (Real.cosh (2 * κ t) : ℂ) •
            (bosonCreateOp.comp bosonCreateOp + bosonAnnihilOp.comp bosonAnnihilOp) +
          (Real.sinh (2 * κ t) : ℂ) • .id ℂ _) := by
      apply TensorProduct.ext'; intro s f
      have hcomm := DFunLike.congr_fun (bosonSqueezeGen_comm_quad (κ t)) f
      simp only [sub_apply, ContinuousLinearMap.comp_apply] at hcomm
      simp only [transportedChargeDeriv_def, transportedCharge_eq_quad, LinearMap.smul_apply,
        LinearMap.sub_apply, LinearMap.comp_apply, sbOp_tmul, ContinuousLinearMap.id_apply,
        map_sub]
      rw [← hcomm, TensorProduct.tmul_sub]
      module
    rw [hderiv_eq]
    simp only [Nv, Qv, Iv, LinearMap.smul_apply, sbOp_add_right, hsb_sub, sbOp_smul_right,
      sbOp_id_id, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.id_apply, map_smul, map_add,
      map_sub]
    push_cast; module
  rw [← hlim]
  refine (((hsc _ _ h1 Nv).sub (hsc _ _ h2 Qv)).add (hsc _ _ h3 Iv)).congr'
    (Filter.eventually_of_mem self_mem_nhdsWithin fun s _ ↦ ?_)
  simp only [slope_def_module, Nv, Qv, Iv, transportedCharge_eq_quad, map_sub, map_add, map_smul,
    sbOp_add_right, hsb_sub, sbOp_smul_right, sbOp_id_id, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul]
  rw [← IsScalarTower.algebraMap_smul ℂ (s - t)⁻¹]
  simp only [Complex.coe_algebraMap, smul_sub, smul_add, smul_smul]
  push_cast; module

/-- **Transported Invariant Equation (`\ref{nvariant}`, `MovingBoundRev.tex:424`)**:
$\frac{\partial Q_\kappa}{\partial t} + i[h_\kappa(t), Q_\kappa(t)] = 0$. -/
theorem transportedCharge_dynamical_invariant (R : Su2SpinOp Hs) (af ab κ κ' : ℝ) (g : ℂ) :
    transportedChargeDeriv R κ κ' + Complex.I • ((dysonPartnerHermHam R af ab κ κ' g).comp
      (transportedCharge R κ) - (transportedCharge R κ).comp
        (dysonPartnerHermHam R af ab κ κ' g)) = 0 := by
  let Sκ := sbOp (.id ℂ Hs) (bosonSqueezeSchwartz κ).toContinuousLinearMap
  let Sκi := sbOp (.id ℂ Hs) (bosonSqueezeSchwartz (-κ)).toContinuousLinearMap
  let K := sbOp (.id ℂ Hs) bosonSqueezeGen
  have hSκiκ : Sκi.comp Sκ = LinearMap.id := by ext s f; simp [Sκ, Sκi, sbOp_tmul]
  have hcomm_h0_Q : (Sκ.comp ((nonSqueezeHam R af ab g).comp Sκi)).comp
        (Sκ.comp ((chargeOp R).comp Sκi)) - (Sκ.comp ((chargeOp R).comp Sκi)).comp
        (Sκ.comp ((nonSqueezeHam R af ab g).comp Sκi)) = 0 := by
    apply LinearMap.ext; intro x
    have hQ := LinearMap.congr_fun (chargeOp_comp_nonSqueezeHam R af ab g) (Sκi x)
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.zero_apply] at hQ ⊢
    rw [← LinearMap.comp_apply (f := Sκi) (g := Sκ), hSκiκ, LinearMap.id_apply,
      ← LinearMap.comp_apply (f := Sκi) (g := Sκ), hSκiκ, LinearMap.id_apply, ← hQ, sub_self]
  rw [transportedChargeDeriv_def, squeezedFrameHam_eq]
  change (κ' : ℂ) • (K.comp (transportedCharge R κ) - (transportedCharge R κ).comp K) +
    Complex.I • ((Sκ.comp ((nonSqueezeHam R af ab g).comp Sκi) +
        Complex.I • ((κ' : ℂ) • K)).comp (transportedCharge R κ) -
      (transportedCharge R κ).comp (Sκ.comp ((nonSqueezeHam R af ab g).comp Sκi) +
        Complex.I • ((κ' : ℂ) • K))) = 0
  have hQ_eq : transportedCharge R κ = Sκ.comp ((chargeOp R).comp Sκi) := rfl
  simp only [LinearMap.add_comp, LinearMap.comp_add, LinearMap.smul_comp, LinearMap.comp_smul]
  rw [show (Sκ.comp ((nonSqueezeHam R af ab g).comp Sκi)).comp (transportedCharge R κ) +
      Complex.I • (κ' : ℂ) • K.comp (transportedCharge R κ) -
      ((transportedCharge R κ).comp (Sκ.comp ((nonSqueezeHam R af ab g).comp Sκi)) +
        Complex.I • (κ' : ℂ) • (transportedCharge R κ).comp K) =
      ((Sκ.comp ((nonSqueezeHam R af ab g).comp Sκi)).comp (Sκ.comp ((chargeOp R).comp Sκi)) -
        (Sκ.comp ((chargeOp R).comp Sκi)).comp (Sκ.comp ((nonSqueezeHam R af ab g).comp Sκi))) +
        (Complex.I * (κ' : ℂ)) • (K.comp (transportedCharge R κ) -
          (transportedCharge R κ).comp K) by rw [← hQ_eq]; module,
    hcomm_h0_Q, zero_add, smul_smul, show Complex.I * (Complex.I * (κ' : ℂ)) = -(κ' : ℂ) by
      linear_combination (κ' : ℂ) * Complex.I_mul_I]; module
end TransportedInvariant

section ClosedProtocol
private lemma hasDerivAt_norm_sq_inner {ψ : ℝ → SpinHalfBoson} {ψ' : SpinHalfBoson} {t : ℝ}
    (x : SpinHalfBoson) (hψ : HasDerivAt ψ ψ' t) :
    HasDerivAt (fun s ↦ ‖⟪x, ψ s⟫_ℂ‖ ^ 2) (2 * (star ⟪x, ψ t⟫_ℂ * ⟪x, ψ'⟫_ℂ).re) t := by
  have hi : HasDerivAt (fun s ↦ ⟪x, ψ s⟫_ℂ) ⟪x, ψ'⟫_ℂ t := by
    simpa only [Function.comp_def, ContinuousLinearMap.coe_restrictScalars',
      InnerProductSpace.toDual_apply_apply] using (((InnerProductSpace.toDual ℂ SpinHalfBoson
        x).restrictScalars ℝ).hasFDerivAt (x := ψ t)).comp_hasDerivAt t hψ
  let hr := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hi
  let hj := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hi
  exact ((hr.fun_mul hr).fun_add (hj.fun_mul hj)).congr_of_eventuallyEq (.of_forall fun _ ↦ by
    simp [Complex.sq_norm, Complex.normSq_apply]) |>.congr_deriv (by
    simp only [Function.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply, Complex.mul_re,
      Complex.star_def, Complex.conj_re, Complex.conj_im]; ring)

/-- Invariance of the $m$-th excitation sector under the non-squeezed Hamiltonian $h_0(t)$:
if $\varphi(0)$ is orthogonal to $|\downarrow, m\rangle$ and $|\uparrow, m+1\rangle$, then
so is $\varphi(t)$ for all $t \in [0, T]$. -/
theorem nonSqueeze_sector_invariant (af ab : ℝ → ℝ) (g : ℝ → ℂ) {T : ℝ} (hT : 0 ≤ T)
    (φ : ℝ → SpinHalfBoson) (hφ : ∀ t ∈ Set.Icc (0 : ℝ) T, ∃ hdom : φ t ∈
      (nonSqueezeHamiltonianOp (af t) (ab t) (g t)).domain, HasDerivAt φ
        (-Complex.I • nonSqueezeHamiltonianOp (af t) (ab t) (g t) ⟨φ t, hdom⟩) t)
    (m : ℕ) (h0 : ⟪ketDown m, φ 0⟫_ℂ = 0 ∧ ⟪ketUp (m + 1), φ 0⟫_ℂ = 0) :
    ∀ t ∈ Set.Icc (0 : ℝ) T, ⟪ketDown m, φ t⟫_ℂ = 0 ∧ ⟪ketUp (m + 1), φ t⟫_ℂ = 0 := by
  let u s := ⟪ketDown m, φ s⟫_ℂ; let v s := ⟪ketUp (m + 1), φ s⟫_ℂ
  have hderiv (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) T) :
      HasDerivAt (fun s ↦ ‖u s‖ ^ 2 + ‖v s‖ ^ 2) 0 t := by
    obtain ⟨hdom, hder⟩ := hφ t ht; set c2 : ℂ := g t * (Real.sqrt ((m : ℝ) + 1) : ℂ)
    have hD' : ⟪ketDown m, nonSqueezeHamiltonianOp (af t) (ab t) (g t) ⟨φ t, hdom⟩⟫_ℂ =
        ((ab t * m - af t / 2 : ℝ) : ℂ) * u t + star c2 * v t := by
      rw [← (isSelfAdjoint_nonSqueezeHamiltonianOp _ _ _).isFormalAdjoint
        ⟨_, ketDown_mem_nonSqueezeHamiltonianOp_domain _ _ _ m⟩ ⟨_, hdom⟩,
        nonSqueezeHamiltonianOp_ketDown, nonSqueezeHamHalf_ketDownSchwartz]
      simp only [c2, u, v, map_add, map_sub, map_smul, map_mul, map_div₀, Complex.conj_ofReal,
        sbToSpinHalfBoson_ketDownSchwartz, sbToSpinHalfBoson_ketUpSchwartz, inner_add_left,
        inner_smul_left, Complex.conj_natCast, Complex.conj_ofNat, Complex.star_def]
      push_cast; ring
    have hU' : ⟪ketUp (m + 1), nonSqueezeHamiltonianOp (af t) (ab t) (g t) ⟨φ t, hdom⟩⟫_ℂ =
        c2 * u t + ((ab t * ((m : ℝ) + 1) + af t / 2 : ℝ) : ℂ) * v t := by
      rw [← (isSelfAdjoint_nonSqueezeHamiltonianOp _ _ _).isFormalAdjoint
        ⟨_, ketUp_mem_nonSqueezeHamiltonianOp_domain _ _ _ (m + 1)⟩ ⟨_, hdom⟩,
        nonSqueezeHamiltonianOp_ketUp, nonSqueezeHamHalf_ketUpSchwartz_succ]
      simp only [c2, u, v, map_add, map_smul, map_mul, map_div₀, map_one, Complex.conj_ofReal,
        sbToSpinHalfBoson_ketDownSchwartz, sbToSpinHalfBoson_ketUpSchwartz, inner_add_left,
        inner_smul_left, Complex.conj_natCast, Complex.conj_ofNat, Complex.star_def,
        starRingEnd_self_apply]
      push_cast; ring
    refine ((hasDerivAt_norm_sq_inner (ketDown m) hder).fun_add
      (hasDerivAt_norm_sq_inner (ketUp (m + 1)) hder)).congr_deriv ?_
    change 2 * (star (u t) * _).re + 2 * (star (v t) * _).re = 0
    simp [inner_smul_right, hD', hU', Complex.mul_re]; ring
  intro t ht
  have hle := (Convex.norm_image_sub_le_of_norm_deriv_le (fun s hs ↦ (hderiv s hs).differentiableAt)
    (fun s hs ↦ by rw [(hderiv s hs).deriv, norm_zero]) (convex_Icc 0 T) (Set.left_mem_Icc.mpr hT)
    ht).trans_eq (zero_mul _)
  rw [norm_le_zero_iff, sub_eq_zero] at hle
  simpa [u, v] using (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp
    (hle.trans (by simp [u, v, h0.1, h0.2]))

/-- **No-Transition Theorem for Closed Squeezing-Frame Protocols (`MovingBoundRev.tex:436-454`)**:
when $\kappa(0) = \kappa(T)$, a closed squeezing-frame protocol $\psi(t) = S_{\kappa(t)}\varphi(t)$
cannot induce transitions between distinct invariant sectors. -/
theorem closed_squeezing_protocol_no_transition (af ab κ : ℝ → ℝ) (g : ℝ → ℂ) {T : ℝ}
    (hT : 0 ≤ T) (hclosed : κ 0 = κ T) (φ : ℝ → SpinHalfBoson) (hφ : ∀ t ∈ Set.Icc (0 : ℝ) T,
      ∃ hdom : φ t ∈ (nonSqueezeHamiltonianOp (af t) (ab t) (g t)).domain, HasDerivAt φ
        (-Complex.I • nonSqueezeHamiltonianOp (af t) (ab t) (g t) ⟨φ t, hdom⟩) t)
    (n : ℕ) (h0 : ∀ m : ℕ, m ≠ n → ⟪ketDown m, φ 0⟫_ℂ = 0 ∧ ⟪ketUp (m + 1), φ 0⟫_ℂ = 0) :
    let ψ : ℝ → SpinHalfBoson := fun t ↦ spinHalfBosonSqueeze (κ t) (φ t)
    (∀ m : ℕ, m ≠ n → ⟪ketDown m, (spinHalfBosonSqueeze (κ 0)).symm (ψ T)⟫_ℂ = 0 ∧
      ⟪ketUp (m + 1), (spinHalfBosonSqueeze (κ 0)).symm (ψ T)⟫_ℂ = 0) ∧
    (∀ m : ℕ, m ≠ n → ∀ (τ : Bool) (afT abT : ℝ) (gT : ℂ),
      ⟪spinHalfBosonSqueeze (κ 0) (dressedKet m τ afT abT gT), ψ T⟫_ℂ = 0) ∧
    (κ 0 = 0 ∧ κ T = 0 →
      (∀ m : ℕ, m ≠ n → ⟪ketDown m, ψ T⟫_ℂ = 0 ∧ ⟪ketUp (m + 1), ψ T⟫_ℂ = 0) ∧
      (∀ m : ℕ, m ≠ n → ∀ (τ : Bool) (afT abT : ℝ) (gT : ℂ),
        ⟪dressedKet m τ afT abT gT, ψ T⟫_ℂ = 0)) := by
  intro ψ
  have hT_sec : ∀ m : ℕ, m ≠ n → ⟪ketDown m, φ T⟫_ℂ = 0 ∧ ⟪ketUp (m + 1), φ T⟫_ℂ = 0 :=
    fun m hm ↦ nonSqueeze_sector_invariant af ab g hT φ hφ m (h0 m hm) T (Set.right_mem_Icc.mpr hT)
  have hdressed (m : ℕ) (hm : m ≠ n) (τ : Bool) (afT abT : ℝ) (gT : ℂ) :
      ⟪dressedKet m τ afT abT gT, φ T⟫_ℂ = 0 := by
    obtain ⟨hD, hU⟩ := hT_sec m hm
    cases τ <;> simp [dressedKet_false, dressedKet_true, inner_add_left, inner_smul_left, hD, hU]
  refine ⟨fun m hm ↦ by simpa [ψ, hclosed] using hT_sec m hm, fun m hm τ afT abT gT ↦ ?_,
    fun ⟨hk0, _⟩ ↦ ?_⟩
  · rw [show ψ T = spinHalfBosonSqueeze (κ 0) (φ T) by simp [ψ, hclosed],
      (spinHalfBosonSqueeze (κ 0)).inner_map_map]; exact hdressed m hm τ afT abT gT
  · have hψT : ψ T = φ T := by simp [ψ, ← hclosed, hk0]
    exact ⟨fun m hm ↦ by rw [hψT]; exact hT_sec m hm,
      fun m hm τ afT abT gT ↦ by rw [hψT]; exact hdressed m hm τ afT abT gT⟩

/-- Explicit non-vacuity witness for `closed_squeezing_protocol_no_transition` with
$\kappa(t) = 0.15\sin^2(\pi t)$ on $[0, 1]$ and initial dressed eigenstate $|\psi_0^+\rangle$. -/
theorem closed_squeezing_protocol_no_transition_witness :
    let T : ℝ := 1; let κ : ℝ → ℝ := fun t ↦ 0.15 * Real.sin (Real.pi * t / T) ^ 2
    let κ' : ℝ → ℝ := fun t ↦ 0.3 * (Real.pi / T) * Real.sin (Real.pi * t / T) *
      Real.cos (Real.pi * t / T)
    let E := instEnergy 0 true 0 1 1
    let φ : ℝ → SpinHalfBoson := fun t ↦ Complex.exp (-Complex.I * ((E * t : ℝ) : ℂ)) •
      dressedKet 0 true 0 1 1
    let ψ : ℝ → SpinHalfBoson := fun t ↦ spinHalfBosonSqueeze (κ t) (φ t)
    κ 0 = 0 ∧ κ T = 0 ∧ κ (1 / 2) = 0.15 ∧
      (∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivAt ψ (-Complex.I • sbToSpinHalfBoson
        (dysonPartnerHermHam spinHalfSu2 0 1 (κ t) (κ' t) 1 (sbOp (.id ℂ SpinHalf)
          (bosonSqueezeSchwartz (κ t)).toContinuousLinearMap
          (Complex.exp (-Complex.I * ((E * t : ℝ) : ℂ)) • dressedKetSchwartz 0 true 0 1 1)))) t) ∧
      (∀ m : ℕ, m ≠ 0 → ⟪ketDown m, ψ T⟫_ℂ = 0 ∧ ⟪ketUp (m + 1), ψ T⟫_ℂ = 0) ∧
      (∀ m : ℕ, m ≠ 0 → ∀ (τ : Bool) (afT abT : ℝ) (gT : ℂ),
        ⟪dressedKet m τ afT abT gT, ψ T⟫_ℂ = 0) := by
  intro T κ κ' E φ ψ
  have hk0 : κ 0 = 0 := by simp [κ]
  have hkT : κ T = 0 := by simp [κ, T]
  have hk_mid : κ (1 / 2) = 0.15 := by
    simp only [κ, T]; rw [show Real.pi * (1 / 2 : ℝ) / 1 = Real.pi / 2 by ring, Real.sin_pi_div_two]
    norm_num
  have hκ_deriv (t : ℝ) : HasDerivAt κ (κ' t) t := by
    have hin : HasDerivAt (fun s : ℝ ↦ Real.pi * s / T) (Real.pi / T) t := by
      simpa using ((hasDerivAt_id t).const_mul Real.pi).div_const T
    refine ((((Real.hasDerivAt_sin (Real.pi * t / T)).comp t hin).fun_pow 2).const_mul
      (0.15 : ℝ)).congr_deriv ?_
    dsimp only [Function.comp_apply, κ']
    norm_num; ring
  have hbase : dressedKet 0 true 0 1 1 ∈ (nonSqueezeHamiltonianOp 0 1 1).domain := by
    rw [← dressedHilbertBasis_some 0 1 1 0 true]
    exact dressedHilbertBasis_mem_domain 0 1 1 (some (0, true))
  have heig_base := nonSqueezeHamiltonianOp_dressedHilbertBasis 0 1 1 (some (0, true))
  simp only [dressedHilbertBasis_some] at heig_base
  have hφ_schr : ∀ t ∈ Set.Icc (0 : ℝ) T, ∃ hdom : φ t ∈ (nonSqueezeHamiltonianOp 0 1 1).domain,
      HasDerivAt φ (-Complex.I • nonSqueezeHamiltonianOp 0 1 1 ⟨φ t, hdom⟩) t := by
    intro t _
    have hdom : φ t ∈ (nonSqueezeHamiltonianOp 0 1 1).domain :=
      (nonSqueezeHamiltonianOp 0 1 1).domain.smul_mem _ hbase
    refine ⟨hdom, ?_⟩
    have hsm := (nonSqueezeHamiltonianOp 0 1 1).map_smul
      (Complex.exp (-Complex.I * ((E * t : ℝ) : ℂ))) ⟨dressedKet 0 true 0 1 1, hbase⟩
    change nonSqueezeHamiltonianOp 0 1 1 ⟨φ t, hdom⟩ = _ at hsm
    rw [hsm, heig_base, smul_smul, smul_smul]
    have hd : HasDerivAt (fun s : ℝ ↦ Complex.exp (-Complex.I * ((E * s : ℝ) : ℂ)))
        ((-Complex.I * (E : ℂ)) * Complex.exp (-Complex.I * ((E * t : ℝ) : ℂ))) t := by
      have harg : HasDerivAt (fun s : ℝ ↦ -Complex.I * ((E * s : ℝ) : ℂ))
          (-Complex.I * (E : ℂ)) t := by
        simpa [mul_comm, Complex.ofReal_mul] using
          ((Complex.ofRealCLM.hasFDerivAt.hasDerivAt.const_mul (E : ℂ)).const_mul (-Complex.I))
      simpa [mul_comm] using harg.cexp
    exact (hd.smul_const (dressedKet 0 true 0 1 1)).congr_deriv (by congr 1; ring)
  have hψ_schr : ∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivAt ψ (-Complex.I • sbToSpinHalfBoson
      (dysonPartnerHermHam spinHalfSu2 0 1 (κ t) (κ' t) 1 (sbOp (.id ℂ SpinHalf)
        (bosonSqueezeSchwartz (κ t)).toContinuousLinearMap
        (Complex.exp (-Complex.I * ((E * t : ℝ) : ℂ)) • dressedKetSchwartz 0 true 0 1 1)))) t := by
    intro t ht; obtain ⟨hdom, hder⟩ := hφ_schr t ht
    let x₀ := Complex.exp (-Complex.I * ((E * t : ℝ) : ℂ)) • dressedKetSchwartz 0 true 0 1 1
    have hsm := (nonSqueezeHamiltonianOp 0 1 1).map_smul
      (Complex.exp (-Complex.I * ((E * t : ℝ) : ℂ))) ⟨dressedKet 0 true 0 1 1, hbase⟩
    change nonSqueezeHamiltonianOp 0 1 1 ⟨φ t, hdom⟩ = _ at hsm
    rw [hsm, heig_base, show Complex.exp (-Complex.I * ((E * t : ℝ) : ℂ)) • ((E : ℂ) •
      dressedKet 0 true 0 1 1) = sbToSpinHalfBoson (nonSqueezeHamHalf 0 1 1 x₀) by
      rw [show nonSqueezeHamHalf 0 1 1 x₀ = (Complex.exp (-Complex.I * ((E * t : ℝ) : ℂ)) *
        (E : ℂ)) • dressedKetSchwartz 0 true 0 1 1 by
        dsimp only [x₀]; rw [map_smul, nonSqueezeHamHalf_dressedKetSchwartz, smul_smul],
        map_smul, ← dressedKet_def, smul_smul]] at hder
    exact schrodinger_squeezedFrame_propagator κ (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 1) φ t (κ' t)
      (hκ_deriv t) x₀ (by simp [φ, x₀, ← dressedKet_def]) hder
  have hno := closed_squeezing_protocol_no_transition (fun _ ↦ 0) (fun _ ↦ 1) κ (fun _ ↦ 1)
    (by norm_num : (0 : ℝ) ≤ T) (by rw [hk0, hkT]) φ hφ_schr 0
    (fun m hm ↦ by simp [φ, dressedKet_true, inner_add_right, inner_smul_right, hm])
  exact ⟨hk0, hkT, hk_mid, hψ_schr, (hno.2.2 ⟨hk0, hkT⟩).1, (hno.2.2 ⟨hk0, hkT⟩).2⟩
end ClosedProtocol
end SqueezingFrames

end Papers.arxiv_2605_20019
