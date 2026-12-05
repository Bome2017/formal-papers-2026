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
public import Papers.arxiv_2605_20019.PerturbationTheory
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Constructions
public import PaperLib.RepresentationTheory.SU2.Sl2StarRep
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Basic

/-!
# Physical Energy Operator, Cavity Model (§5), Isospectrality, and Constant Squeezing

Formalizes the physical energy operator $\widetilde H(t) = \eta^{-1} h \eta = H + i \eta^{-1}
\dot\eta$, the parametrically driven quasi-Hermitian cavity model of `MovingBoundRev.tex` §5
(bounded spin Dyson map $\eta_0 = e^{\delta S_0}$, metric $\rho = e^{2\delta S_0}$, stability
criterion $A_b - |\chi| > 0$, $Q$-symmetry breaking, general spin-$j$ conserved parity $\Pi_j$,
cavity frequency/length relation, and $\widetilde H_{\mathrm{cav}}$), algebraic and
bounded-Hilbert-space isospectrality with absence of exceptional points, and the
constant-squeezing regime under standard Lean axioms. -/

public section

namespace Papers.arxiv_2605_20019

open MeasureTheory Module
open scoped InnerProductSpace SchwartzMap TensorProduct ENNReal Topology Matrix

/-! ## 1. Physical Energy Operator $\widetilde H(t) = H(t) + i \eta^{-1}(t) \dot\eta(t)$ -/

section PhysicalEnergy
variable {Hs : Type*} [NormedAddCommGroup Hs] [InnerProductSpace ℂ Hs]

private lemma sbOp_sub_right (A : Hs →L[ℂ] Hs) (B₁ B₂ : BosonSchwartz →L[ℂ] BosonSchwartz) :
    sbOp A (B₁ - B₂) = sbOp A B₁ - sbOp A B₂ := by ext s f; simp [TensorProduct.tmul_sub]

/-- Logarithmic time-derivative operator $\eta^{-1} \dot\eta$ on `SpinBosonSchwartz Hs`. -/
noncomputable def dysonInvDerivOp (R : Su2SpinOp Hs) (κ' : ℝ) (γ γ' δ' : ℂ) :
    SpinBosonSchwartz Hs →ₗ[ℂ] SpinBosonSchwartz Hs :=
  δ' • sbOp R.s0 (.id ℂ BosonSchwartz) + γ' • sbOp (.id ℂ Hs) bosonNumberSchwartz +
    ((κ' / 2 : ℝ) : ℂ) • sbOp (.id ℂ Hs) (Complex.exp (-2 * γ) • bosonCreateOp.comp
      bosonCreateOp - Complex.exp (2 * γ) • bosonAnnihilOp.comp bosonAnnihilOp)
theorem dysonInvDerivOp_def (R : Su2SpinOp Hs) (κ' : ℝ) (γ γ' δ' : ℂ) :
    dysonInvDerivOp R κ' γ γ' δ' = δ' • sbOp R.s0 (.id ℂ BosonSchwartz) + γ' • sbOp (.id ℂ Hs)
      bosonNumberSchwartz + ((κ' / 2 : ℝ) : ℂ) • sbOp (.id ℂ Hs) (Complex.exp (-2 * γ) •
        bosonCreateOp.comp bosonCreateOp - Complex.exp (2 * γ) •
          bosonAnnihilOp.comp bosonAnnihilOp) := by rfl
@[simp] theorem dysonInvDerivOp_apply (R : Su2SpinOp Hs) (κ' : ℝ) (γ γ' δ' : ℂ)
    (x : SpinBosonSchwartz Hs) : dysonInvDerivOp R κ' γ γ' δ' x = δ' • sbOp R.s0
      (.id ℂ BosonSchwartz) x + γ' • sbOp (.id ℂ Hs) bosonNumberSchwartz x +
        ((κ' / 2 : ℝ) : ℂ) • sbOp (.id ℂ Hs) (Complex.exp (-2 * γ) • bosonCreateOp.comp
          bosonCreateOp - Complex.exp (2 * γ) • bosonAnnihilOp.comp bosonAnnihilOp) x := by rfl

/-- Physical energy observable $\widetilde H(t) = H(t) + i \eta^{-1}(t) \dot\eta(t)$ on
`SpinBosonSchwartz Hs`. -/
noncomputable def physicalEnergyOp (R : Su2SpinOp Hs) (af ab α β : ℂ) (κ' : ℝ) (γ : ℂ) :
    SpinBosonSchwartz Hs →ₗ[ℂ] SpinBosonSchwartz Hs :=
  af • sbOp R.s0 (.id ℂ BosonSchwartz) + ab • sbOp (.id ℂ Hs) bosonNumberSchwartz +
    α • sbOp R.sp bosonCreateOp + β • sbOp R.sm bosonAnnihilOp +
    (Complex.I * ((κ' / 2 : ℝ) : ℂ)) • sbOp (.id ℂ Hs) (Complex.exp (-2 * γ) •
      bosonCreateOp.comp bosonCreateOp - Complex.exp (2 * γ) •
        bosonAnnihilOp.comp bosonAnnihilOp)
theorem physicalEnergyOp_def (R : Su2SpinOp Hs) (af ab α β : ℂ) (κ' : ℝ) (γ : ℂ) :
    physicalEnergyOp R af ab α β κ' γ = af • sbOp R.s0 (.id ℂ BosonSchwartz) + ab • sbOp
      (.id ℂ Hs) bosonNumberSchwartz + α • sbOp R.sp bosonCreateOp + β • sbOp R.sm
        bosonAnnihilOp + (Complex.I * ((κ' / 2 : ℝ) : ℂ)) • sbOp (.id ℂ Hs)
          (Complex.exp (-2 * γ) • bosonCreateOp.comp bosonCreateOp -
            Complex.exp (2 * γ) • bosonAnnihilOp.comp bosonAnnihilOp) := by rfl
@[simp] theorem physicalEnergyOp_apply (R : Su2SpinOp Hs) (af ab α β : ℂ) (κ' : ℝ) (γ : ℂ)
    (x : SpinBosonSchwartz Hs) : physicalEnergyOp R af ab α β κ' γ x = af • sbOp R.s0
      (.id ℂ BosonSchwartz) x + ab • sbOp (.id ℂ Hs) bosonNumberSchwartz x + α • sbOp R.sp
        bosonCreateOp x + β • sbOp R.sm bosonAnnihilOp x + (Complex.I * ((κ' / 2 : ℝ) : ℂ)) •
          sbOp (.id ℂ Hs) (Complex.exp (-2 * γ) • bosonCreateOp.comp bosonCreateOp -
            Complex.exp (2 * γ) • bosonAnnihilOp.comp bosonAnnihilOp) x := by rfl

/-- Decomposition $\widetilde H(t) = H(t) + i \eta^{-1}(t) \dot\eta(t)$ on
`SpinBosonSchwartz Hs`. -/
theorem physicalEnergyOp_eq_schutteHam_add_dysonInvDeriv (R : Su2SpinOp Hs) (ωf ωb α β : ℂ)
    (κ' : ℝ) (γ γ' δ' : ℂ) :
    physicalEnergyOp R (ωf + Complex.I * δ') (ωb + Complex.I * γ') α β κ' γ =
      schutteHam R ωf ωb α β + Complex.I • dysonInvDerivOp R κ' γ γ' δ' := by
  rw [physicalEnergyOp_def, schutteHam_def, dysonInvDerivOp_def]
  simp only [add_smul, smul_add, smul_smul]; abel

private noncomputable def fockAnnihil : fockSpanSubmodule →ₗ[ℂ] fockSpanSubmodule :=
  fockBasis.constr ℂ fun n ↦ (Real.sqrt (n : ℝ) : ℂ) • fockBasis (n - 1)
private noncomputable def fockCreate : fockSpanSubmodule →ₗ[ℂ] fockSpanSubmodule :=
  fockBasis.constr ℂ fun n ↦ (Real.sqrt ((n : ℝ) + 1) : ℂ) • fockBasis (n + 1)
private noncomputable def fockNumber : fockSpanSubmodule →ₗ[ℂ] fockSpanSubmodule :=
  fockBasis.constr ℂ fun n ↦ (n : ℂ) • fockBasis n
private lemma subtype_coe_of_basis (A : fockSpanSubmodule →ₗ[ℂ] fockSpanSubmodule)
    (B : BosonSchwartz →L[ℂ] BosonSchwartz)
    (h : ∀ n, (A (fockBasis n)).1 = B (hermiteSchwartzComplex n)) (v : fockSpanSubmodule) :
    (A v).1 = B v.1 := LinearMap.congr_fun (fockBasis.ext (f₁ := fockSpanSubmodule.subtype.comp A)
  (f₂ := B.toLinearMap.comp fockSpanSubmodule.subtype) fun n ↦ by simpa using h n) v
private lemma fockAnnihil_coe (v : fockSpanSubmodule) : (fockAnnihil v).1 = bosonAnnihilOp v.1 :=
  subtype_coe_of_basis _ _ (fun _ ↦ by simp [fockAnnihil]) v
private lemma fockCreate_coe (v : fockSpanSubmodule) : (fockCreate v).1 = bosonCreateOp v.1 :=
  subtype_coe_of_basis _ _ (fun _ ↦ by simp [fockCreate]) v
private lemma fockNumber_coe (v : fockSpanSubmodule) :
    (fockNumber v).1 = bosonNumberSchwartz v.1 :=
  subtype_coe_of_basis _ _ (fun _ ↦ by simp [fockNumber]) v

/-- Algebraic Fock-core counterpart of $\eta^{-1} \dot\eta$. -/
noncomputable def dysonInvDerivFock (R : Su2SpinOp Hs) (κ' : ℝ) (γ γ' δ' : ℂ) :
    (Hs ⊗[ℂ] fockSpanSubmodule) →ₗ[ℂ] (Hs ⊗[ℂ] fockSpanSubmodule) :=
  δ' • TensorProduct.map R.s0.toLinearMap LinearMap.id + γ' • TensorProduct.map LinearMap.id
    fockNumber + ((κ' / 2 : ℝ) : ℂ) • TensorProduct.map LinearMap.id (Complex.exp (-2 * γ) •
      fockCreate.comp fockCreate - Complex.exp (2 * γ) • fockAnnihil.comp fockAnnihil)
@[simp] theorem fockEmbed_dysonInvDerivFock (R : Su2SpinOp Hs) (κ' : ℝ) (γ γ' δ' : ℂ)
    (x : Hs ⊗[ℂ] fockSpanSubmodule) : fockEmbed (dysonInvDerivFock R κ' γ γ' δ' x) =
      dysonInvDerivOp R κ' γ γ' δ' (fockEmbed x) := by
  induction x using TensorProduct.inductionOn with
  | add _ _ hx hy => simp [map_add, hx, hy]
  | tmul _ _ =>
    simp only [dysonInvDerivFock, dysonInvDerivOp_apply, LinearMap.add_apply,
      LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.comp_apply, TensorProduct.map_tmul,
      LinearMap.id_apply, ContinuousLinearMap.coe_coe, map_add, map_smul, fockEmbed_tmul,
      sbOp_tmul, sbOp_sub_right, sbOp_smul_right, ContinuousLinearMap.id_apply, fockNumber_coe,
      fockCreate_coe, fockAnnihil_coe, Submodule.coe_sub, Submodule.coe_smul]
    simp [TensorProduct.tmul_sub, TensorProduct.tmul_smul, smul_sub]

/-- Algebraic Fock-core counterpart of the physical energy operator $\widetilde H(t)$. -/
noncomputable def physicalEnergyFock (R : Su2SpinOp Hs) (ωf ωb α β : ℂ) (κ' : ℝ) (γ γ' δ' : ℂ) :
    (Hs ⊗[ℂ] fockSpanSubmodule) →ₗ[ℂ] (Hs ⊗[ℂ] fockSpanSubmodule) :=
  schutteHamFock R ωf ωb α β + Complex.I • dysonInvDerivFock R κ' γ γ' δ'
theorem physicalEnergyFock_eq_schutte_add_invDeriv (R : Su2SpinOp Hs) (ωf ωb α β : ℂ)
    (κ' : ℝ) (γ γ' δ' : ℂ) : physicalEnergyFock R ωf ωb α β κ' γ γ' δ' =
      schutteHamFock R ωf ωb α β + Complex.I • dysonInvDerivFock R κ' γ γ' δ' := by rfl
@[simp] theorem physicalEnergyFock_apply (R : Su2SpinOp Hs) (ωf ωb α β : ℂ) (κ' : ℝ)
    (γ γ' δ' : ℂ) (x : Hs ⊗[ℂ] fockSpanSubmodule) :
    physicalEnergyFock R ωf ωb α β κ' γ γ' δ' x =
      schutteHamFock R ωf ωb α β x + Complex.I • dysonInvDerivFock R κ' γ γ' δ' x := by rfl
theorem fockEmbed_physicalEnergyFock (R : Su2SpinOp Hs) (ωf ωb α β : ℂ) (κ' : ℝ)
    (γ γ' δ' : ℂ) (x : Hs ⊗[ℂ] fockSpanSubmodule) :
    fockEmbed (physicalEnergyFock R ωf ωb α β κ' γ γ' δ' x) = physicalEnergyOp R
      (ωf + Complex.I * δ') (ωb + Complex.I * γ') α β κ' γ (fockEmbed x) := by
  rw [physicalEnergyFock_apply, map_add, map_smul, fockEmbed_schutteHamFock,
    fockEmbed_dysonInvDerivFock, physicalEnergyOp_eq_schutteHam_add_dysonInvDeriv]; rfl

private lemma dysonFockMap_eq_comp (R : Su2SpinOp Hs) (κ : ℝ) (γ δ : ℂ)
    (x : Hs ⊗[ℂ] fockSpanSubmodule) : dysonFockMap R κ γ δ x = sbOp (spinScale R δ)
      (bosonSqueezeSchwartz κ).toContinuousLinearMap (fockEmbed (TensorProduct.map LinearMap.id
        (fockExpNumber γ) x)) := by
  induction x using TensorProduct.inductionOn with
  | add _ _ hx hy => simp [map_add, hx, hy]
  | tmul s v =>
    let M := TensorProduct.mk ℂ Hs fockSpanSubmodule s
    exact LinearMap.congr_fun (fockBasis.ext (f₁ := (dysonFockMap R κ γ δ).comp M)
      (f₂ := ((sbOp (spinScale R δ) (bosonSqueezeSchwartz κ).toContinuousLinearMap).comp
        (fockEmbed.comp (TensorProduct.map LinearMap.id (fockExpNumber γ)))).comp M)
      fun n ↦ by simp [M, dysonFockBasisVec_def]) v
private lemma fockExpNumber_comm_basis (γ : ℂ) (A : fockSpanSubmodule →ₗ[ℂ] fockSpanSubmodule)
    (c : ℂ) (h : ∀ n, fockExpNumber γ (A (fockBasis n)) = c • A (fockExpNumber γ (fockBasis n)))
    (v : fockSpanSubmodule) : fockExpNumber γ (A v) = c • A (fockExpNumber γ v) :=
  LinearMap.congr_fun (fockBasis.ext (f₁ := (fockExpNumber γ).comp A)
    (f₂ := (c • A).comp (fockExpNumber γ)) fun n ↦ by simpa using h n) v
private lemma fockExpNumber_dysonInvDerivFock (R : Su2SpinOp Hs) (κ' : ℝ) (γ γ' δ' : ℂ)
    (x : Hs ⊗[ℂ] fockSpanSubmodule) :
    TensorProduct.map LinearMap.id (fockExpNumber γ) (dysonInvDerivFock R κ' γ γ' δ' x) =
      dysonInvDerivFock R κ' 0 γ' δ' (TensorProduct.map LinearMap.id (fockExpNumber γ) x) := by
  have hN := fockExpNumber_comm_basis γ fockNumber 1 fun _ ↦ by
    simp only [fockNumber, Basis.constr_basis, map_smul, fockExpNumber_basis, one_smul]
    rw [smul_comm]
  have hC2 := fockExpNumber_comm_basis γ (fockCreate.comp fockCreate) (Complex.exp (2 * γ))
    fun n ↦ by
      simp only [LinearMap.comp_apply, fockCreate, Basis.constr_basis, map_smul,
        fockExpNumber_basis, smul_smul, Nat.cast_add, Nat.cast_one]
      congr 1; rw [← mul_assoc, ← Complex.exp_add,
        show 2 * γ + γ * n = γ * (n + 1 + 1) by ring, mul_comm]
  have hA2 := fockExpNumber_comm_basis γ (fockAnnihil.comp fockAnnihil) (Complex.exp (-2 * γ))
    fun n ↦ by
      rcases n with _ | _ | m <;> first | (simp [fockAnnihil]; done) | (
        simp only [LinearMap.comp_apply, fockAnnihil, Basis.constr_basis, fockExpNumber_basis,
          map_smul, Nat.add_sub_cancel, smul_smul, Nat.cast_add]
        congr 1; rw [← mul_assoc, ← Complex.exp_add, mul_comm (Complex.exp _)]
        congr 2; push_cast; ring)
  induction x using TensorProduct.inductionOn with
  | add _ _ hx hy => simp [map_add, hx, hy]
  | tmul _ _ =>
    simp only [dysonInvDerivFock, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply,
      TensorProduct.map_tmul, LinearMap.id_apply, map_add, map_smul, map_sub, hN, hC2, hA2,
      one_smul, mul_zero, Complex.exp_zero, TensorProduct.tmul_sub, TensorProduct.tmul_smul,
      smul_smul]
    rw [← Complex.exp_add, ← Complex.exp_add, show -2 * γ + 2 * γ = 0 by ring,
      show 2 * γ + -2 * γ = 0 by ring, Complex.exp_zero, one_smul, one_smul]

section CompletePhysicalEnergy
variable [CompleteSpace Hs]

private lemma dysonFockDeriv_eq (R : Su2SpinOp Hs) (κ κ' : ℝ) (γ δ γ' δ' : ℂ)
    (x : Hs ⊗[ℂ] fockSpanSubmodule) : Complex.I • dysonFockDeriv R κ κ' γ δ γ' δ' x =
      dysonPartnerHam R 0 0 0 0 κ κ' γ δ γ' δ' (dysonFockMap R κ γ δ x) := by
  have h0 := dysonPartnerHam_dysonFockMap R 0 0 0 0 κ κ' γ δ γ' δ' x
  have hconj := dysonFockMap_conj_schutteHam R 0 0 0 0 κ γ δ x
  rw [show dysonPartnerHam R 0 0 0 0 κ 0 γ δ 0 0 = 0 by rw [dysonPartnerHam_def]; simp,
    LinearMap.zero_apply] at hconj; rw [hconj, zero_add] at h0; exact h0.symm
private lemma squeeze_conj_apply (κ : ℝ) {A B : BosonSchwartz →L[ℂ] BosonSchwartz}
    (h : (bosonSqueezeSchwartz κ).toContinuousLinearMap ∘L A ∘L
      (bosonSqueezeSchwartz (-κ)).toContinuousLinearMap = B) (f : BosonSchwartz) :
    bosonSqueezeSchwartz κ (A f) = B (bosonSqueezeSchwartz κ f) := by
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    bosonSqueezeSchwartz_add_apply, add_neg_cancel, bosonSqueezeSchwartz_zero_apply] using
    DFunLike.congr_fun h (bosonSqueezeSchwartz κ f)

/-- Intertwining identity $\eta (\eta^{-1} \dot\eta) x = \dot\eta x$ on the algebraic Fock
core. -/
theorem dysonFockMap_dysonInvDerivFock (R : Su2SpinOp Hs) (κ κ' : ℝ) (γ δ γ' δ' : ℂ)
    (x : Hs ⊗[ℂ] fockSpanSubmodule) : dysonFockMap R κ γ δ (dysonInvDerivFock R κ' γ γ' δ' x) =
      dysonFockDeriv R κ κ' γ δ γ' δ' x := by
  have hI : ∀ a b : SpinBosonSchwartz Hs, Complex.I • a = Complex.I • b → a = b := fun _ _ h ↦ by
    simpa [smul_smul] using congrArg ((-Complex.I) • ·) h
  apply hI; rw [dysonFockDeriv_eq, dysonFockMap_eq_comp, fockExpNumber_dysonInvDerivFock,
    fockEmbed_dysonInvDerivFock, dysonFockMap_eq_comp]
  set z := fockEmbed (TensorProduct.map LinearMap.id (fockExpNumber γ) x)
  have hs0 : ∀ s, spinScale R δ (R.s0 s) = R.s0 (spinScale R δ s) := fun s ↦ by
    simpa [← spinScale_add_apply] using
      DFunLike.congr_fun (spinScale_conj_s0 R δ) (spinScale R δ s)
  have hgen : (bosonSqueezeSchwartz κ).toContinuousLinearMap.comp
      (bosonCreateOp.comp bosonCreateOp - bosonAnnihilOp.comp bosonAnnihilOp) =
      (bosonCreateOp.comp bosonCreateOp - bosonAnnihilOp.comp bosonAnnihilOp).comp
        (bosonSqueezeSchwartz κ).toContinuousLinearMap := by
    rw [show bosonCreateOp.comp bosonCreateOp - bosonAnnihilOp.comp bosonAnnihilOp =
        (2 : ℂ) • bosonSqueezeGen by rw [bosonSqueezeGen_def, smul_smul]; norm_num,
      ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp, bosonSqueezeSchwartz_comp_gen]
  induction z using TensorProduct.inductionOn with
  | add _ _ hx hy => simp only [map_add, smul_add, hx, hy]
  | tmul _ f =>
    have hgenf : bosonSqueezeSchwartz κ ((bosonCreateOp.comp bosonCreateOp -
        bosonAnnihilOp.comp bosonAnnihilOp) f) = (bosonCreateOp.comp bosonCreateOp -
        bosonAnnihilOp.comp bosonAnnihilOp) (bosonSqueezeSchwartz κ f) := by
      simpa [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe] using
        DFunLike.congr_fun hgen f
    rw [dysonPartnerHam_def]
    simp only [dysonInvDerivOp_apply, LinearMap.add_apply, LinearMap.smul_apply, sbOp_tmul,
      ContinuousLinearMap.id_apply, ContinuousLinearEquiv.coe_coe, map_add, map_smul, mul_zero,
      Complex.exp_zero, one_smul, zero_add, zero_mul, zero_smul, add_zero, smul_add, smul_smul,
      hs0, squeeze_conj_apply κ (bosonSqueezeSchwartz_conj_numberSchwartz κ) f, hgenf]

/-- Intertwining identity $\eta \widetilde H x = h \eta x$ on the algebraic Fock core. -/
theorem dysonFockMap_physicalEnergyFock (R : Su2SpinOp Hs) (ωf ωb α β : ℂ) (κ κ' : ℝ)
    (γ δ γ' δ' : ℂ) (x : Hs ⊗[ℂ] fockSpanSubmodule) :
    dysonFockMap R κ γ δ (physicalEnergyFock R ωf ωb α β κ' γ γ' δ' x) =
      dysonPartnerHam R ωf ωb α β κ κ' γ δ γ' δ' (dysonFockMap R κ γ δ x) := by
  rw [physicalEnergyFock_eq_schutte_add_invDeriv, LinearMap.add_apply, LinearMap.smul_apply,
    map_add, map_smul, dysonFockMap_dysonInvDerivFock, ← dysonPartnerHam_dysonFockMap]

/-- Combining the time-dependent Dyson equation with `physicalEnergyFock`: the $L^2$
derivative `deriv_η` equals the $\eta$-image of `dysonInvDerivFock`, and
`η (physicalEnergyFock x) = h (η x)` holds in `L²`. -/
theorem timeDepEnergyRelation (R : Su2SpinOp Hs) (ωf ωb α β : ℂ) {κ : ℝ → ℝ}
    {γ δ : ℝ → ℂ} {t κ' : ℝ} {γ' δ' : ℂ} (hκ : HasDerivAt κ κ' t) (hγ : HasDerivAt γ γ' t)
    (hδ : HasDerivAt δ δ' t) (x : Hs ⊗[ℂ] fockSpanSubmodule) :
    Filter.Tendsto (slope (fun s ↦ sbToL2 (dysonFockMap R (κ s) (γ s) (δ s) x)) t) (𝓝[≠] t)
        (𝓝 (sbToL2 (dysonFockMap R (κ t) (γ t) (δ t) (dysonInvDerivFock R κ' (γ t) γ' δ' x)))) ∧
      sbToL2 (dysonFockMap R (κ t) (γ t) (δ t) (schutteHamFock R ωf ωb α β x)) + Complex.I •
        sbToL2 (dysonFockMap R (κ t) (γ t) (δ t) (dysonInvDerivFock R κ' (γ t) γ' δ' x)) =
        sbToL2 (dysonFockMap R (κ t) (γ t) (δ t)
          (physicalEnergyFock R ωf ωb α β κ' (γ t) γ' δ' x)) ∧
      sbToL2 (dysonFockMap R (κ t) (γ t) (δ t)
        (physicalEnergyFock R ωf ωb α β κ' (γ t) γ' δ' x)) = sbToL2 (dysonPartnerHam R ωf ωb α β
          (κ t) κ' (γ t) (δ t) γ' δ' (dysonFockMap R (κ t) (γ t) (δ t) x)) :=
  ⟨by rw [dysonFockMap_dysonInvDerivFock]; exact tendsto_slope_sbToL2_dysonFockMap R hκ hγ hδ x,
    by rw [← map_smul, ← map_add, ← map_smul, ← map_add]; rfl,
    by rw [dysonFockMap_physicalEnergyFock]⟩

end CompletePhysicalEnergy
end PhysicalEnergy

/-! ## 2. Parametrically Driven Quasi-Hermitian Cavity Model (§5) -/

section CavityModel
section CavityHamiltoniansAndMetric
variable {Hs : Type*} [NormedAddCommGroup Hs] [InnerProductSpace ℂ Hs]

/-- Non-Hermitian parametrically driven cavity Hamiltonian $H_{\mathrm{cav}}(t)$ (`eq:Hcav`). -/
noncomputable def cavityNonHermHam (R : Su2SpinOp Hs) (ωf ωb α β : ℂ) (χ : ℝ) :
    SpinBosonSchwartz Hs →ₗ[ℂ] SpinBosonSchwartz Hs :=
  schutteHam R ωf ωb α β + sbOp (.id ℂ Hs) (cavityDriveBoson χ)
theorem cavityNonHermHam_def (R : Su2SpinOp Hs) (ωf ωb α β : ℂ) (χ : ℝ) :
    cavityNonHermHam R ωf ωb α β χ =
      schutteHam R ωf ωb α β + sbOp (.id ℂ Hs) (cavityDriveBoson χ) := by rfl
@[simp] theorem cavityNonHermHam_apply (R : Su2SpinOp Hs) (ωf ωb α β : ℂ) (χ : ℝ)
    (x : SpinBosonSchwartz Hs) : cavityNonHermHam R ωf ωb α β χ x =
      schutteHam R ωf ωb α β x + sbOp (.id ℂ Hs) (cavityDriveBoson χ) x := by rfl
/-- Hermitian partner cavity Hamiltonian $h_{\mathrm{cav}}(t)$ (`eq:hcav`). -/
noncomputable def cavityHermHam (R : Su2SpinOp Hs) (af ab χ : ℝ) (g : ℂ) :
    SpinBosonSchwartz Hs →ₗ[ℂ] SpinBosonSchwartz Hs :=
  nonSqueezeHam R af ab g + sbOp (.id ℂ Hs) (cavityDriveBoson χ)
theorem cavityHermHam_def (R : Su2SpinOp Hs) (af ab χ : ℝ) (g : ℂ) : cavityHermHam R af ab χ g =
    nonSqueezeHam R af ab g + sbOp (.id ℂ Hs) (cavityDriveBoson χ) := by rfl
@[simp] theorem cavityHermHam_apply (R : Su2SpinOp Hs) (af ab χ : ℝ) (g : ℂ)
    (x : SpinBosonSchwartz Hs) : cavityHermHam R af ab χ g x =
      nonSqueezeHam R af ab g x + sbOp (.id ℂ Hs) (cavityDriveBoson χ) x := by rfl
/-- For spin-$1/2$, `cavityHermHam spinHalfSu2` agrees identically with `cavityHamHalf`. -/
theorem cavityHermHam_spinHalf (af ab χ : ℝ) (g : ℂ) :
    cavityHermHam spinHalfSu2 af ab χ g = cavityHamHalf af ab g χ := by
  rw [cavityHermHam_def, cavityHamHalf_def, nonSqueezeHamHalf_def, perturbationVchi_def,
    cavityDriveBoson_def]
/-- Formal symmetry of `cavityHermHam` under `sbToL2` for arbitrary `[CompleteSpace Hs]`. -/
theorem inner_sbToL2_cavityHermHam [CompleteSpace Hs] (R : Su2SpinOp Hs) (af ab χ : ℝ) (g : ℂ)
    (x y : SpinBosonSchwartz Hs) : ⟪sbToL2 x, sbToL2 (cavityHermHam R af ab χ g y)⟫_ℂ =
      ⟪sbToL2 (cavityHermHam R af ab χ g x), sbToL2 y⟫_ℂ := by
  have hdrv : ∀ f g' : BosonSchwartz, ⟪f.toLp 2 volume, (cavityDriveBoson χ g').toLp 2 volume⟫_ℂ =
      ⟪(cavityDriveBoson χ f).toLp 2 volume, g'.toLp 2 volume⟫_ℂ := fun f g' ↦ by
    have hc2 (u v : BosonSchwartz) : ⟪u.toLp 2 volume, (bosonCreateOp (bosonCreateOp v)).toLp 2
        volume⟫_ℂ = ⟪(bosonAnnihilOp (bosonAnnihilOp u)).toLp 2 volume, v.toLp 2 volume⟫_ℂ := by
      rw [inner_toLp_bosonCreateOp_eq_annihilOp, inner_toLp_bosonCreateOp_eq_annihilOp]
    have ha2 (u v : BosonSchwartz) : ⟪u.toLp 2 volume, (bosonAnnihilOp (bosonAnnihilOp v)).toLp 2
        volume⟫_ℂ = ⟪(bosonCreateOp (bosonCreateOp u)).toLp 2 volume, v.toLp 2 volume⟫_ℂ := by
      rw [inner_toLp_bosonAnnihilOp_eq_createOp, inner_toLp_bosonAnnihilOp_eq_createOp]
    have hsmul (c : ℂ) (u : BosonSchwartz) : (c • u).toLp 2 volume = c • u.toLp 2 volume := by
      rw [← SchwartzMap.toLpCLM_apply (𝕜 := ℂ) (f := c • u), map_smul, SchwartzMap.toLpCLM_apply]
    have hsub (u v : BosonSchwartz) : (u - v).toLp 2 volume =
      u.toLp 2 volume - v.toLp 2 volume := by
      rw [← SchwartzMap.toLpCLM_apply (𝕜 := ℂ) (f := u - v), map_sub,
        SchwartzMap.toLpCLM_apply, SchwartzMap.toLpCLM_apply]
    simp only [cavityDriveBoson_apply, hsmul, hsub, inner_smul_right, inner_smul_left,
      inner_sub_right, inner_sub_left, hc2, ha2, map_mul, Complex.conj_I, Complex.conj_ofReal]; ring
  have h2 := inner_sbToL2_sbOp (.id ℂ Hs) (cavityDriveBoson χ) (cavityDriveBoson χ) hdrv x y
  rw [ContinuousLinearMap.adjoint_id] at h2
  rw [cavityHermHam_apply, cavityHermHam_apply, map_add, map_add, inner_add_right, inner_add_left,
    inner_sbToL2_nonSqueezeHam, h2]
/-- Spin Dyson map $\eta_0 = e^{\delta S_0} \otimes I$ commutes with the bosonic cavity drive. -/
theorem cavityDyson_comm_drive (R : Su2SpinOp Hs) (δ χ : ℝ) :
    (sbOp (spinScale R (δ : ℂ)) (.id ℂ BosonSchwartz)).comp (sbOp (.id ℂ Hs) (cavityDriveBoson χ)) =
      (sbOp (.id ℂ Hs) (cavityDriveBoson χ)).comp (sbOp (spinScale R (δ : ℂ)) (.id ℂ BosonSchwartz))
        := by
  rw [← sbOp_comp, ← sbOp_comp, ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp,
    ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp]
/-- Algebraic Fock-core counterpart of $H_{\mathrm{cav}}(t)$ on `Hs ⊗[ℂ] fockSpanSubmodule`. -/
noncomputable def cavityNonHermHamFock (R : Su2SpinOp Hs) (ωf ωb α β : ℂ) (χ : ℝ) :
    (Hs ⊗[ℂ] fockSpanSubmodule) →ₗ[ℂ] (Hs ⊗[ℂ] fockSpanSubmodule) :=
  schutteHamFock R ωf ωb α β + Complex.I • dysonInvDerivFock R χ 0 0 0
theorem cavityNonHermHamFock_def (R : Su2SpinOp Hs) (ωf ωb α β : ℂ) (χ : ℝ) :
    cavityNonHermHamFock R ωf ωb α β χ =
      schutteHamFock R ωf ωb α β + Complex.I • dysonInvDerivFock R χ 0 0 0 := by rfl
@[simp] theorem fockEmbed_cavityNonHermHamFock (R : Su2SpinOp Hs) (ωf ωb α β : ℂ) (χ : ℝ)
    (x : Hs ⊗[ℂ] fockSpanSubmodule) : fockEmbed (cavityNonHermHamFock R ωf ωb α β χ x) =
      cavityNonHermHam R ωf ωb α β χ (fockEmbed x) := by
  have hdrv : Complex.I • dysonInvDerivOp R χ 0 0 0 = sbOp (.id ℂ Hs) (cavityDriveBoson χ) := by
    rw [dysonInvDerivOp_def, cavityDriveBoson_def, sbOp_smul_right]
    simp only [zero_smul, zero_add, mul_zero, Complex.exp_zero, one_smul, smul_smul]
  rw [cavityNonHermHamFock_def, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul,
    fockEmbed_schutteHamFock, fockEmbed_dysonInvDerivFock, ← LinearMap.smul_apply, hdrv,
    cavityNonHermHam_apply]
/-- Bounded positive spin Dyson map $\eta_0(t) = e^{\delta(t) S_0}$ on `SpinHalfBoson`. -/
noncomputable def cavityDysonMap (δ : ℝ) : SpinHalfBoson ≃L[ℂ] SpinHalfBoson :=
  dysonMapCLM 0 0 (δ : ℂ) rfl
theorem cavityDysonMap_def (δ : ℝ) : cavityDysonMap δ = dysonMapCLM 0 0 (δ : ℂ) rfl := by rfl
theorem cavityDysonMap_toCLM (δ : ℝ) : (cavityDysonMap δ).toContinuousLinearMap =
    spinHalfBosonMap (spinScale spinHalfSu2 (δ : ℂ)) (.id ℂ BosonSpace) := by
  refine spinHalfBosonBasis.ext_continuousLinearMap fun ⟨i, n⟩ ↦ ?_; fin_cases i <;> dsimp
  · rw [spinHalfBosonBasis_zero, ← spinHalfTensorEquiv_spinUp_hermite n, cavityDysonMap_def,
      dysonMapCLM_tensor, spinHalfBosonMap_tensor]
    simp only [ContinuousLinearMap.id_apply, zero_mul, Complex.exp_zero, one_smul,
      bosonSqueezeLp_zero_apply]
  · rw [spinHalfBosonBasis_one, ← spinHalfTensorEquiv_spinDown_hermite n, cavityDysonMap_def,
      dysonMapCLM_tensor, spinHalfBosonMap_tensor]
    simp only [ContinuousLinearMap.id_apply, zero_mul, Complex.exp_zero, one_smul,
      bosonSqueezeLp_zero_apply]
@[simp] theorem cavityDysonMap_tensor (δ : ℝ) (s : SpinHalf) (ψ : BosonSpace) :
    cavityDysonMap δ (spinHalfTensorEquiv (s ⊗ₜ[ℂ] ψ)) =
      spinHalfTensorEquiv (spinScale spinHalfSu2 (δ : ℂ) s ⊗ₜ[ℂ] ψ) := by
  simpa using DFunLike.congr_fun (cavityDysonMap_toCLM δ) (spinHalfTensorEquiv (s ⊗ₜ[ℂ] ψ))
theorem cavityDysonMap_symm (δ : ℝ) : (cavityDysonMap δ).symm = cavityDysonMap (-δ) := by
  refine ContinuousLinearEquiv.ext (funext fun x ↦ ?_)
  obtain ⟨u, rfl⟩ := spinHalfTensorEquiv.surjective x
  refine (cavityDysonMap δ).injective ?_; rw [ContinuousLinearEquiv.apply_symm_apply]
  induction u using TensorProduct.inductionOn with
  | tmul s ψ =>
    simp only [cavityDysonMap_tensor, Complex.ofReal_neg, ← spinScale_add_apply, add_neg_cancel,
      spinScale_zero_apply]
  | add _ _ hx hy => simp only [map_add, ← hx, ← hy]
/-- Bounded positive-definite physical metric $\rho(t) = e^{2\delta(t) S_0}$ on `SpinHalfBoson`. -/
noncomputable def cavityMetric (δ : ℝ) : SpinHalfBoson →L[ℂ] SpinHalfBoson :=
  dysonMetricCLM 0 0 (δ : ℂ) rfl
theorem cavityMetric_def (δ : ℝ) : cavityMetric δ = dysonMetricCLM 0 0 (δ : ℂ) rfl := by rfl
theorem cavityMetric_eq (δ : ℝ) : cavityMetric δ =
    spinHalfBosonMap (spinScale spinHalfSu2 (2 * (δ : ℂ))) (.id ℂ BosonSpace) := by
  simpa [cavityMetric_def] using dysonMetricCLM_eq 0 0 (δ : ℂ) rfl
theorem cavityMetric_isSelfAdjoint (δ : ℝ) : IsSelfAdjoint (cavityMetric δ) :=
  dysonMetricCLM_isSelfAdjoint 0 0 (δ : ℂ) rfl
theorem cavityMetric_isPosDef (δ : ℝ) {φ : SpinHalfBoson} (hφ : φ ≠ 0) :
    0 < (⟪φ, cavityMetric δ φ⟫_ℂ).re := dysonMetricCLM_isPosDefMetric 0 0 (δ : ℂ) rfl hφ
theorem cavityMetric_comp_inv (δ : ℝ) : ∃ ρinv : SpinHalfBoson →L[ℂ] SpinHalfBoson,
    ρinv = spinHalfBosonMap (spinScale spinHalfSu2 (-(2 * (δ : ℂ)))) (.id ℂ BosonSpace) ∧
      cavityMetric δ ∘L ρinv = 1 ∧ ρinv ∘L cavityMetric δ = 1 := by
  simpa [cavityMetric_def] using dysonMetricCLM_comp_inv 0 0 (δ : ℂ) rfl
/-- Positivity, self-adjointness, and bounded invertibility of `spinScale R (2 * δ)`. -/
theorem spinScale_two_mul_isPosDef [CompleteSpace Hs] (R : Su2SpinOp Hs) (δ : ℝ) :
    IsSelfAdjoint (spinScale R (2 * (δ : ℂ))) ∧
      (∀ s : Hs, s ≠ 0 → 0 < (⟪s, spinScale R (2 * (δ : ℂ)) s⟫_ℂ).re) ∧
      spinScale R (2 * (δ : ℂ)) ∘L spinScale R (-(2 * (δ : ℂ))) = 1 := by
  have hadj : (spinScale R (δ : ℂ)).adjoint = spinScale R (δ : ℂ) := by
    rw [spinScale_adjoint, Complex.star_def, Complex.conj_ofReal]
  refine ⟨by rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, spinScale_adjoint,
      Complex.star_def, map_mul, Complex.conj_ofReal, Complex.conj_ofNat], fun s hs ↦ ?_,
    spinScale_comp_neg R (2 * (δ : ℂ))⟩
  have hnz : spinScale R (δ : ℂ) s ≠ 0 := fun h0 ↦ hs <| by
    have hi := congrArg (spinScale R (-(δ : ℂ))) h0
    rwa [← spinScale_add_apply, neg_add_cancel, spinScale_zero_apply, map_zero] at hi
  rw [show spinScale R (2 * (δ : ℂ)) = spinScale R (δ : ℂ) ∘L spinScale R (δ : ℂ) by
      rw [← spinScale_add, two_mul], ContinuousLinearMap.comp_apply,
    ← ContinuousLinearMap.adjoint_inner_left, hadj, inner_self_eq_norm_sq_to_K]
  norm_cast; exact sq_pos_of_pos (norm_pos_iff.mpr hnz)

section CompleteCavityDyson
variable [CompleteSpace Hs]
/-- Conjugation of `cavityNonHermHam` by $\eta_0 = e^{\delta S_0}$ on `SpinBosonSchwartz Hs`,
yielding `cavityHermHam` under the parameter relations of `MovingBoundRev.tex:484-486`. -/
theorem cavityDyson_conj_nonHermHam (R : Su2SpinOp Hs) {ωf ωb α β g : ℂ} {af ab χ δ δ' : ℝ}
    (haf : ωf + Complex.I * (δ' : ℂ) = (af : ℂ)) (hab : ωb = (ab : ℂ))
    (hg : g = α * Complex.exp (δ : ℂ)) (hβ : β = star α * Complex.exp (2 * (δ : ℂ))) :
    let η0 := sbOp (spinScale R (δ : ℂ)) (.id ℂ BosonSchwartz)
    let η0Inv := sbOp (spinScale R (-(δ : ℂ))) (.id ℂ BosonSchwartz)
    η0.comp ((cavityNonHermHam R ωf ωb α β χ).comp η0Inv) +
        (Complex.I * (δ' : ℂ)) • sbOp R.s0 (.id ℂ BosonSchwartz) = cavityHermHam R af ab χ g := by
  intro η0 η0Inv
  have hc (A B : Hs →L[ℂ] Hs) (h : spinScale R (δ : ℂ) ∘L A ∘L spinScale R (-(δ : ℂ)) = B) (s) :
      spinScale R (δ : ℂ) (A (spinScale R (-(δ : ℂ)) s)) = B s := DFunLike.congr_fun h s
  have hβe : β * Complex.exp (-(δ : ℂ)) = star g := by
    rw [hβ, hg, star_mul', mul_assoc, ← Complex.exp_add, show 2 * (δ : ℂ) + -(δ : ℂ) = (δ : ℂ) by
      ring, Complex.star_def, ← Complex.exp_conj, Complex.conj_ofReal, mul_comm]
  apply TensorProduct.ext'; intro s f
  simp only [η0, η0Inv, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply,
    cavityNonHermHam_apply, schutteHam_apply, sbOp_tmul, ContinuousLinearMap.id_apply, map_add,
    map_smul, cavityHermHam_apply, nonSqueezeHam_tmul, smul_apply,
    hc _ _ (spinScale_conj_s0 R (δ : ℂ)) s, hc _ _ (spinScale_conj_sp R (δ : ℂ)) s,
    hc _ _ (spinScale_conj_sm R (δ : ℂ)) s, ← spinScale_add_apply, add_neg_cancel,
    spinScale_zero_apply, hab, ← TensorProduct.smul_tmul', smul_smul]
  rw [← hg, hβe, ← haf, add_smul]; abel
/-- Intertwining identity `η₀ H_cav x + i η̇₀ x = h_cav (η₀ x)` on `Hs ⊗[ℂ] fockSpanSubmodule`. -/
theorem dysonFockMap_cavityNonHermHam (R : Su2SpinOp Hs) {ωf ωb α β g : ℂ} {af ab χ δ δ' : ℝ}
    (haf : ωf + Complex.I * (δ' : ℂ) = (af : ℂ)) (hab : ωb = (ab : ℂ))
    (hg : g = α * Complex.exp (δ : ℂ)) (hβ : β = star α * Complex.exp (2 * (δ : ℂ)))
    (x : Hs ⊗[ℂ] fockSpanSubmodule) :
    dysonFockMap R 0 0 (δ : ℂ) (cavityNonHermHamFock R ωf ωb α β χ x) +
        Complex.I • dysonFockDeriv R 0 0 0 (δ : ℂ) 0 (δ' : ℂ) x =
      cavityHermHam R af ab χ g (dysonFockMap R 0 0 (δ : ℂ) x) := by
  have hdrv : Complex.I • dysonFockMap R 0 0 (δ : ℂ) (dysonInvDerivFock R χ 0 0 0 x) =
      sbOp (.id ℂ Hs) (cavityDriveBoson χ) (dysonFockMap R 0 0 (δ : ℂ) x) := by
    rw [dysonFockMap_dysonInvDerivFock, dysonFockDeriv_eq, dysonPartnerHam_def]
    simp only [mul_zero, zero_mul, add_zero, zero_add, zero_smul, cavityDriveBoson_def,
      sbOp_smul_right, LinearMap.smul_apply]
  have hcond : IsHermCond ωf ωb α β 0 0 (δ : ℂ) 0 (δ' : ℂ) :=
    (isHermCond_iff _ _ _ _ _ _ _ _ _).mpr ⟨by simp [haf], by simp [hab], by simpa using hβ⟩
  have hns : dysonPartnerHam R ωf ωb α β 0 0 0 (δ : ℂ) 0 (δ' : ℂ) = nonSqueezeHam R af ab g := by
    rw [dysonPartnerHam_eq_hermHam_of_hermCond R hcond, haf, hab,
      show (0 : ℂ) + (δ : ℂ) = (δ : ℂ) from zero_add _, ← hg,
      show (af : ℂ).re = af from Complex.ofReal_re af,
      show ((ab : ℂ) + Complex.I * 0).re = ab from by simp,
      dysonPartnerHermHam_def, nonSqueezeHam_def]
    simp only [mul_zero, Real.cosh_zero, Complex.ofReal_one, one_smul, Real.sinh_zero,
      Complex.ofReal_zero, zero_div, zero_smul, sub_zero, zero_pow two_ne_zero, add_zero]
  rw [cavityNonHermHamFock_def, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul,
    hdrv, add_comm _ (sbOp _ _ _), add_assoc, ← dysonPartnerHam_dysonFockMap, hns, add_comm,
    cavityHermHam_apply]
/-- Time-dependent Dyson equation for the cavity model (`MovingBoundRev.tex` §5.1). -/
theorem timeDepDyson_cavity (R : Su2SpinOp Hs) {ωf ωb α β g : ℂ} {af ab χ : ℝ}
    {δ : ℝ → ℝ} {t δ' : ℝ} (hδ : HasDerivAt δ δ' t)
    (haf : ωf + Complex.I * (δ' : ℂ) = (af : ℂ)) (hab : ωb = (ab : ℂ))
    (hg : g = α * Complex.exp (δ t : ℂ)) (hβ : β = star α * Complex.exp (2 * (δ t : ℂ)))
    (x : Hs ⊗[ℂ] fockSpanSubmodule) :
    ∃ deriv_η : Hs ⊗[ℂ] BosonSpace,
      Filter.Tendsto (slope (fun s ↦ sbToL2 (dysonFockMap R 0 0 (δ s : ℂ) x)) t)
        (𝓝[≠] t) (𝓝 deriv_η) ∧
      sbToL2 (dysonFockMap R 0 0 (δ t : ℂ) (cavityNonHermHamFock R ωf ωb α β χ x)) +
        Complex.I • deriv_η =
      sbToL2 (cavityHermHam R af ab χ g (dysonFockMap R 0 0 (δ t : ℂ) x)) :=
  ⟨sbToL2 (dysonFockDeriv R 0 0 0 (δ t : ℂ) 0 (δ' : ℂ) x),
    tendsto_slope_sbToL2_dysonFockMap R (hasDerivAt_const t (0 : ℝ))
      (hasDerivAt_const t (0 : ℂ)) (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hδ) x,
    by rw [← map_smul, ← map_add, dysonFockMap_cavityNonHermHam R haf hab hg hβ]⟩
end CompleteCavityDyson
end CavityHamiltoniansAndMetric

section CavityStability
/-- Quadratic bosonic part $h_b(t) = A_b N + i\frac{\chi}{2}(b^{\dagger 2} - b^2)$ on
`BosonSchwartz` (`MovingBoundRev.tex`, line 504). -/
noncomputable def cavityBosonQuadOp (ab χ : ℝ) : BosonSchwartz →L[ℂ] BosonSchwartz :=
  (ab : ℂ) • bosonNumberSchwartz + cavityDriveBoson χ
theorem cavityBosonQuadOp_def (ab χ : ℝ) :
    cavityBosonQuadOp ab χ = (ab : ℂ) • bosonNumberSchwartz + cavityDriveBoson χ := by rfl
@[simp] theorem cavityBosonQuadOp_apply (ab χ : ℝ) (f : BosonSchwartz) :
    cavityBosonQuadOp ab χ f = (ab : ℂ) • bosonNumberSchwartz f + cavityDriveBoson χ f := by rfl
/-- Canonical position-momentum expansion
$h_b = \frac{1}{2}[A_b x^2 + A_b p^2 + \chi \{x, p\}] - \frac{A_b}{2}$ on `BosonSchwartz`
(`MovingBoundRev.tex`, eq. `(509)`). -/
theorem cavityBosonQuadOp_eq_xp (ab χ : ℝ) : cavityBosonQuadOp ab χ =
    ((ab / 2 : ℝ) : ℂ) • (bosonPosOp.comp bosonPosOp + bosonMomOp.comp bosonMomOp) +
      ((χ / 2 : ℝ) : ℂ) • (bosonPosOp.comp bosonMomOp + bosonMomOp.comp bosonPosOp) -
      ((ab / 2 : ℝ) : ℂ) • .id ℂ BosonSchwartz := by
  have hnum : bosonNumberSchwartz =
      (1 / 2 : ℂ) • (bosonPosOp.comp bosonPosOp + bosonMomOp.comp bosonMomOp) -
        (1 / 2 : ℂ) • .id ℂ BosonSchwartz := by
    have hc : ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) ^ 2 = (1 / 2 : ℂ) := by
      rw [sq, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity),
        one_div]; norm_num
    ext f x
    have hcx := congrArg (fun u : BosonSchwartz ↦ u x) (congrArg (· f) bosonPosOp_comm_bosonMomOp)
    simp only [bosonNumberSchwartz_def, bosonCreateOp_eq_pos_mom, bosonAnnihilOp_eq_pos_mom,
      ContinuousLinearMap.comp_apply, smul_apply, add_apply, sub_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul, map_add, map_smul] at hcx ⊢
    ring_nf; rw [hc, Complex.I_sq, show bosonPosOp (bosonMomOp f) x =
      bosonMomOp (bosonPosOp f) x + Complex.I * f x by linear_combination hcx]
    ring_nf; rw [Complex.I_sq]; ring
  rw [cavityBosonQuadOp_def, hnum, cavityDriveBoson_eq_anticommXP]
  simp only [smul_sub, smul_smul, Complex.ofReal_div, Complex.ofReal_ofNat]
  rw [show (ab : ℂ) * (1 / 2 : ℂ) = (ab : ℂ) / 2 by ring]; abel
/-- Classical quadratic-form matrix $\begin{pmatrix} A_b & \chi \\ \chi & A_b \end{pmatrix}$ of
$A_b x^2 + A_b p^2 + \chi \{x, p\}$ (`MovingBoundRev.tex:511-513`). -/
def cavityQuadFormMatrix (ab χ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![ab, χ; χ, ab]
theorem cavityQuadFormMatrix_def (ab χ : ℝ) :
    cavityQuadFormMatrix ab χ = !![ab, χ; χ, ab] := by rfl
theorem cavityQuadFormMatrix_mulVec_one_one (ab χ : ℝ) :
    (cavityQuadFormMatrix ab χ) *ᵥ ![1, 1] = (ab + χ) • ![1, 1] := by
  ext i; fin_cases i <;> simp [cavityQuadFormMatrix_def, Matrix.mulVec, dotProduct, add_comm]
theorem cavityQuadFormMatrix_mulVec_one_neg_one (ab χ : ℝ) :
    (cavityQuadFormMatrix ab χ) *ᵥ ![1, -1] = (ab - χ) • ![1, -1] := by
  ext i; fin_cases i <;> simp [cavityQuadFormMatrix_def, Matrix.mulVec, dotProduct] <;> ring
/-- Positive definiteness of `cavityQuadFormMatrix ab χ` is equivalent to the stability condition
`A_b - |χ| > 0` (`|χ| < A_b`, `MovingBoundRev.tex`, eq. `(stabcond)`). -/
theorem cavityQuadFormMatrix_posDef_iff (ab χ : ℝ) :
    (∀ v : Fin 2 → ℝ, v ≠ 0 → 0 < dotProduct v ((cavityQuadFormMatrix ab χ) *ᵥ v)) ↔ |χ| < ab := by
  have hquad (v : Fin 2 → ℝ) : dotProduct v ((cavityQuadFormMatrix ab χ) *ᵥ v) =
      ((ab + χ) / 2) * (v 0 + v 1) ^ 2 + ((ab - χ) / 2) * (v 0 - v 1) ^ 2 := by
    simp [cavityQuadFormMatrix_def, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
  constructor
  · intro hpos
    have hp1 := hpos ![1, 1] (fun h ↦ by have := congrFun h 0; norm_num at this)
    have hp2 := hpos ![1, -1] (fun h ↦ by have := congrFun h 0; norm_num at this)
    rw [hquad] at hp1 hp2; norm_num at hp1 hp2; exact abs_lt.mpr ⟨by linarith, by linarith⟩
  · intro hlt v hv; obtain ⟨h1, h2⟩ := abs_lt.mp hlt; rw [hquad]
    rcases (show v 0 + v 1 ≠ 0 ∨ v 0 - v 1 ≠ 0 by
      by_contra hb; push Not at hb; exact hv (funext fun i ↦ by fin_cases i <;> simp <;> linarith))
      with hne | hne
    · linarith [mul_pos (by linarith : 0 < (ab + χ) / 2) (sq_pos_of_ne_zero hne),
        mul_nonneg (by linarith : 0 ≤ (ab - χ) / 2) (sq_nonneg (v 0 - v 1))]
    · linarith [mul_nonneg (by linarith : 0 ≤ (ab + χ) / 2) (sq_nonneg (v 0 + v 1)),
        mul_pos (by linarith : 0 < (ab - χ) / 2) (sq_pos_of_ne_zero hne)]
end CavityStability

section GeneralQAndParity
variable {Hs : Type*} [NormedAddCommGroup Hs] [InnerProductSpace ℂ Hs]

/-- General $Q$-symmetry breaking identity $[Q, h_{\mathrm{cav}}(t)] = i\chi(b^{\dagger 2} + b^2)$
on `SpinBosonSchwartz Hs` (`MovingBoundRev.tex`, eq. `(Qbreak)`). -/
theorem chargeOp_comm_cavityHermHam (R : Su2SpinOp Hs) (af ab χ : ℝ) (g : ℂ) :
    (chargeOp R).comp (cavityHermHam R af ab χ g) -
        (cavityHermHam R af ab χ g).comp (chargeOp R) =
      (Complex.I * (χ : ℂ)) • sbOp (.id ℂ Hs)
        (bosonCreateOp.comp bosonCreateOp + bosonAnnihilOp.comp bosonAnnihilOp) := by
  have hNc (u : BosonSchwartz) : bosonNumberSchwartz (bosonCreateOp u) =
      bosonCreateOp (bosonNumberSchwartz u) + bosonCreateOp u :=
    sub_eq_iff_eq_add'.mp (DFunLike.congr_fun bosonNumberSchwartz_comm_bosonCreateOp u)
  have hNa (u : BosonSchwartz) : bosonNumberSchwartz (bosonAnnihilOp u) =
      bosonAnnihilOp (bosonNumberSchwartz u) - bosonAnnihilOp u :=
    (sub_eq_iff_eq_add'.mp (DFunLike.congr_fun bosonNumberSchwartz_comm_bosonAnnihilOp u)).trans
      (sub_eq_add_neg _ _).symm
  rw [cavityHermHam_def, LinearMap.comp_add, LinearMap.add_comp,
    chargeOp_comp_nonSqueezeHam R af ab g, add_sub_add_left_eq_sub]
  apply TensorProduct.ext'; intro s f
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, chargeOp_tmul,
    sbOp_tmul, ContinuousLinearMap.id_apply, cavityDriveBoson_apply, add_apply,
    ContinuousLinearMap.comp_apply, map_smul, map_sub, hNc, hNa, map_add, TensorProduct.tmul_add,
    TensorProduct.tmul_sub, TensorProduct.tmul_smul, smul_add, smul_sub]
  rw [← show Complex.I * ((χ / 2 : ℝ) : ℂ) * 2 = Complex.I * (χ : ℂ) by push_cast; ring]; module

/-- Continuous $Q$-symmetry breaking for general `[Nontrivial Hs]`: when `χ ≠ 0`, `[Q, h_cav] ≠
0`. -/
theorem chargeOp_not_comm_cavityHermHam [Nontrivial Hs] (R : Su2SpinOp Hs) (af ab : ℝ) (g : ℂ)
    {χ : ℝ} (hχ : χ ≠ 0) : (chargeOp R).comp (cavityHermHam R af ab χ g) ≠
      (cavityHermHam R af ab χ g).comp (chargeOp R) := by
  obtain ⟨s, hs⟩ := exists_ne (0 : Hs); intro hcomm
  have hsub := DFunLike.congr_fun (chargeOp_comm_cavityHermHam R af ab χ g)
    (s ⊗ₜ[ℂ] hermiteSchwartzComplex 0)
  rw [hcomm, sub_self, LinearMap.zero_apply] at hsub
  simp only [LinearMap.smul_apply, sbOp_tmul, ContinuousLinearMap.id_apply, add_apply,
    ContinuousLinearMap.comp_apply, bosonCreateOp_hermiteSchwartzComplex, map_zero,
    bosonAnnihilOp_hermiteSchwartzComplex, Nat.cast_zero, zero_add, Real.sqrt_zero,
    Complex.ofReal_zero, zero_smul, add_zero, smul_smul, Real.sqrt_one, Complex.ofReal_one,
    one_smul, Nat.cast_one, TensorProduct.tmul_smul] at hsub
  let φ : (Hs ⊗[ℂ] BosonSpace) →ₗ[ℂ] ℂ := (LinearMap.mul' ℂ ℂ).comp (TensorProduct.map
    (innerSL ℂ s).toLinearMap (innerSL ℂ (TauCeti.hermiteFunctionLp ℂ 2)).toLinearMap)
  have hvec := congrArg (fun v ↦ φ (sbToL2 v)) hsub
  simp only [map_zero, map_smul, sbToL2_tmul, φ, LinearMap.comp_apply, TensorProduct.map_tmul,
    ContinuousLinearMap.coe_coe, innerSL_apply_apply, LinearMap.mul'_apply,
    hermiteSchwartzComplex_toLp, TauCeti.inner_hermiteFunctionLp, ↓reduceIte, mul_one] at hvec
  have hne : Complex.I * (χ : ℂ) * (Real.sqrt (1 + 1) : ℂ) * ⟪s, s⟫_ℂ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hχ))
      (Complex.ofReal_ne_zero.mpr (by positivity))) (inner_self_ne_zero.mpr hs)
  exact hne (by simpa [smul_eq_mul, mul_assoc] using hvec.symm)

/-- General spin-$j$ parity factor $\exp[i\pi(j - S_0)]$ (`j = twoS / 2`) on `Hs` (`parity`). -/
noncomputable def spinParityGen (twoS : ℕ) (R : Su2SpinOp Hs) : Hs →L[ℂ] Hs :=
  NormedSpace.exp ((Complex.I * (Real.pi : ℂ)) • (((twoS : ℂ) / 2) • 1 - R.s0))
theorem spinParityGen_def (twoS : ℕ) (R : Su2SpinOp Hs) : spinParityGen twoS R =
    NormedSpace.exp ((Complex.I * (Real.pi : ℂ)) • (((twoS : ℂ) / 2) • 1 - R.s0)) := by rfl
theorem spinParityGen_eq_smul_spinScale [CompleteSpace Hs] (twoS : ℕ) (R : Su2SpinOp Hs) :
    spinParityGen twoS R = Complex.exp (Complex.I * (Real.pi : ℂ) * ((twoS : ℂ) / 2)) •
      spinScale R (-Complex.I * (Real.pi : ℂ)) := by
  let _ : NormedAlgebra ℚ (Hs →L[ℂ] Hs) := NormedAlgebra.restrictScalars ℚ ℂ _
  have h1 : NormedSpace.exp ((Complex.I * (Real.pi : ℂ) * ((twoS : ℂ) / 2)) • (1 : Hs →L[ℂ] Hs)) =
      Complex.exp (Complex.I * (Real.pi : ℂ) * ((twoS : ℂ) / 2)) • (1 : Hs →L[ℂ] Hs) := by
    simpa [Algebra.algebraMap_eq_smul_one, Complex.exp_eq_exp_ℂ] using (NormedSpace.map_exp
      (algebraMap ℂ (Hs →L[ℂ] Hs)) (continuous_algebraMap ℂ _)
      (Complex.I * (Real.pi : ℂ) * ((twoS : ℂ) / 2))).symm
  have hsplit : (Complex.I * (Real.pi : ℂ)) • (((twoS : ℂ) / 2) • (1 : Hs →L[ℂ] Hs) - R.s0) =
      (Complex.I * (Real.pi : ℂ) * ((twoS : ℂ) / 2)) • (1 : Hs →L[ℂ] Hs) +
        (-Complex.I * (Real.pi : ℂ)) • R.s0 := by
    rw [smul_sub, smul_smul, sub_eq_add_neg, ← neg_smul]; congr 2; ring
  rw [spinParityGen_def, hsplit, NormedSpace.exp_add_of_commute
    (((Commute.one_left _).smul_left _).smul_right _), h1, ← spinScale_def, smul_mul_assoc, one_mul]
@[simp] theorem spinParityGen_adjoint [CompleteSpace Hs] (twoS : ℕ) (R : Su2SpinOp Hs) :
    (spinParityGen twoS R).adjoint = Complex.exp (-Complex.I * (Real.pi : ℂ) * ((twoS : ℂ) / 2)) •
      spinScale R (Complex.I * (Real.pi : ℂ)) := by
  rw [spinParityGen_eq_smul_spinScale, ContinuousLinearMap.adjoint.map_smulₛₗ, spinScale_adjoint,
    show starRingEnd ℂ (Complex.exp (Complex.I * (Real.pi : ℂ) * ((twoS : ℂ) / 2))) =
      Complex.exp (-Complex.I * (Real.pi : ℂ) * ((twoS : ℂ) / 2)) by
        rw [← Complex.exp_conj]; congr 1; simp [Complex.conj_ofReal, map_ofNat],
    show star (-Complex.I * (Real.pi : ℂ)) = Complex.I * (Real.pi : ℂ) by
      simp [Complex.conj_ofReal]]
/-- Unitarity of `spinParityGen`: `Π_s† Π_s = 1` and `Π_s Π_s† = 1`. -/
theorem spinParityGen_adjoint_comp [CompleteSpace Hs] (twoS : ℕ) (R : Su2SpinOp Hs) :
    (spinParityGen twoS R).adjoint ∘L spinParityGen twoS R = 1 := by
  rw [spinParityGen_adjoint, spinParityGen_eq_smul_spinScale, ContinuousLinearMap.comp_smul,
    ContinuousLinearMap.smul_comp, smul_smul, ← Complex.exp_add,
    show Complex.I * (Real.pi : ℂ) * ((twoS : ℂ) / 2) +
      -Complex.I * (Real.pi : ℂ) * ((twoS : ℂ) / 2) = 0 by ring, Complex.exp_zero, one_smul,
    show Complex.I * (Real.pi : ℂ) = -(-Complex.I * (Real.pi : ℂ)) by ring, spinScale_neg_comp]
private lemma spinParityGen_conj_helper [CompleteSpace Hs] (twoS : ℕ) (R : Su2SpinOp Hs)
    (X : Hs →L[ℂ] Hs) : spinParityGen twoS R ∘L X ∘L (spinParityGen twoS R).adjoint =
      spinScale R (-Complex.I * (Real.pi : ℂ)) ∘L X ∘L
        spinScale R (Complex.I * (Real.pi : ℂ)) := by
  rw [spinParityGen_adjoint, spinParityGen_eq_smul_spinScale, ContinuousLinearMap.comp_smul,
    ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, smul_smul, ← Complex.exp_add,
    show Complex.I * (Real.pi : ℂ) * ((twoS : ℂ) / 2) +
      -Complex.I * (Real.pi : ℂ) * ((twoS : ℂ) / 2) = 0 by ring, Complex.exp_zero, one_smul]
theorem spinParityGen_comp_adjoint [CompleteSpace Hs] (twoS : ℕ) (R : Su2SpinOp Hs) :
    spinParityGen twoS R ∘L (spinParityGen twoS R).adjoint = 1 := by
  have h := spinParityGen_conj_helper twoS R (.id ℂ Hs)
  rw [ContinuousLinearMap.id_comp, ContinuousLinearMap.id_comp,
    show Complex.I * (Real.pi : ℂ) = -(-Complex.I * (Real.pi : ℂ)) by ring,
    spinScale_comp_neg] at h
  exact h
theorem spinParityGen_conj_s0 [CompleteSpace Hs] (twoS : ℕ) (R : Su2SpinOp Hs) :
    spinParityGen twoS R ∘L R.s0 ∘L (spinParityGen twoS R).adjoint = R.s0 := by
  rw [spinParityGen_conj_helper,
    show Complex.I * (Real.pi : ℂ) = -(-Complex.I * (Real.pi : ℂ)) by ring, spinScale_conj_s0]
theorem spinParityGen_conj_sp [CompleteSpace Hs] (twoS : ℕ) (R : Su2SpinOp Hs) :
    spinParityGen twoS R ∘L R.sp ∘L (spinParityGen twoS R).adjoint = -R.sp := by
  rw [spinParityGen_conj_helper,
    show Complex.I * (Real.pi : ℂ) = -(-Complex.I * (Real.pi : ℂ)) by ring, spinScale_conj_sp,
    show (-Complex.I * (Real.pi : ℂ)) = -(Real.pi * Complex.I) by ring, Complex.exp_neg,
    Complex.exp_pi_mul_I, inv_neg, inv_one, neg_one_smul]
theorem spinParityGen_conj_sm [CompleteSpace Hs] (twoS : ℕ) (R : Su2SpinOp Hs) :
    spinParityGen twoS R ∘L R.sm ∘L (spinParityGen twoS R).adjoint = -R.sm := by
  rw [spinParityGen_conj_helper,
    show Complex.I * (Real.pi : ℂ) = -(-Complex.I * (Real.pi : ℂ)) by ring, spinScale_conj_sm,
    show -(-Complex.I * (Real.pi : ℂ)) = (Real.pi : ℂ) * Complex.I by ring,
    Complex.exp_pi_mul_I, neg_one_smul]

/-- Action of `spinParityGen` on an `R.s0`-eigenvector with eigenvalue `twoM / 2` and
`Even (twoS - twoM)`: `Π_s v = (-1)^((twoS - twoM)/2) v`, `Π_s² v = v`, and `Π_s† v = Π_s v`. -/
theorem spinParityGen_apply_of_eigen [CompleteSpace Hs] (twoS : ℕ) (R : Su2SpinOp Hs)
    {twoM : ℤ} {v : Hs} (hv : R.s0 v = ((twoM : ℂ) / 2) • v) (hpar : Even ((twoS : ℤ) - twoM)) :
    spinParityGen twoS R v = (-1 : ℂ) ^ (((twoS : ℤ) - twoM) / 2) • v ∧
      spinParityGen twoS R (spinParityGen twoS R v) = v ∧
      (spinParityGen twoS R).adjoint v = spinParityGen twoS R v := by
  rcases hpar with ⟨k, hk⟩; have hdiv : ((twoS : ℤ) - twoM) / 2 = k := by omega
  have hexp : Complex.I * (Real.pi : ℂ) * ((twoS : ℂ) / 2) +
      (-Complex.I * (Real.pi : ℂ)) * ((twoM : ℂ) / 2) = (k : ℂ) * ((Real.pi : ℂ) * Complex.I) := by
    have hk' : ((twoS : ℂ) - (twoM : ℂ)) = 2 * (k : ℂ) := by
      exact_mod_cast (by omega : ((twoS : ℤ) - twoM : ℤ) = 2 * k)
    linear_combination (Complex.I * (Real.pi : ℂ) / 2) * hk'
  have hact : spinParityGen twoS R v = (-1 : ℂ) ^ (((twoS : ℤ) - twoM) / 2) • v := by
    rw [spinParityGen_eq_smul_spinScale, smul_apply, spinScale_apply_of_eigen R hv, smul_smul,
      ← Complex.exp_add, hexp, Complex.exp_int_mul, Complex.exp_pi_mul_I, hdiv]
  have hsq : spinParityGen twoS R (spinParityGen twoS R v) = v := by
    rw [hact, map_smul, hact, smul_smul, ← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0),
      show (((twoS : ℤ) - twoM) / 2 + ((twoS : ℤ) - twoM) / 2 : ℤ) =
        2 * (((twoS : ℤ) - twoM) / 2) by ring, zpow_mul]; norm_num
  have hadj : (spinParityGen twoS R).adjoint v = spinParityGen twoS R v := by
    calc (spinParityGen twoS R).adjoint v
        = ((spinParityGen twoS R).adjoint ∘L spinParityGen twoS R) (spinParityGen twoS R v) := by
          change _ = (spinParityGen twoS R).adjoint (spinParityGen twoS R (spinParityGen twoS R v))
          rw [hsq]
      _ = spinParityGen twoS R v := by rw [spinParityGen_adjoint_comp]; rfl
  exact ⟨hact, hsq, hadj⟩
/-- Every `Su2SpinOp Hs` on a Hilbert space defines a `Sl2StarRep.IsSl2StarRep`. -/
theorem Su2SpinOp.isSl2StarRep [CompleteSpace Hs] (R : Su2SpinOp Hs) :
    Sl2StarRep.IsSl2StarRep R.s0.toLinearMap R.sp.toLinearMap R.sm.toLinearMap where
  sz_isSymmetric x y := (R.inner_s0_right x y).symm
  sp_adjoint_sm x y := (R.inner_sm_right x y).symm
  comm_sp_sm := LinearMap.ext fun v ↦ DFunLike.congr_fun R.comm_sp_sm v
  comm_sz_sp := LinearMap.ext fun v ↦ DFunLike.congr_fun R.comm_s0_sp v
  comm_sz_sm := LinearMap.ext fun v ↦ DFunLike.congr_fun R.comm_s0_sm v
/-- On any `(twoS, twoM)` sector with `Even (twoS - twoM)`, `spinParityGen` acts as
`(-1)^((twoS - twoM)/2)` and is a Hermitian involution. -/
theorem spinParityGen_apply_of_mem_sector [CompleteSpace Hs] (twoS : ℕ) (R : Su2SpinOp Hs)
    {twoM : ℤ} {v : Hs}
    (hv : v ∈ Sl2StarRep.sector R.s0.toLinearMap R.sp.toLinearMap R.sm.toLinearMap twoS twoM)
    (hpar : Even ((twoS : ℤ) - twoM)) :
    spinParityGen twoS R v = (-1 : ℂ) ^ (((twoS : ℤ) - twoM) / 2) • v ∧
      spinParityGen twoS R (spinParityGen twoS R v) = v ∧
      (spinParityGen twoS R).adjoint v = spinParityGen twoS R v :=
  spinParityGen_apply_of_eigen twoS R
    (by simpa [Sl2StarRep.szEigenvalue_def] using (Sl2StarRep.mem_sector_iff.mp hv).2) hpar
/-- Spin-$1/2$ specialization `spinParityGen 1 spinHalfSu2 = spinParityOp`. -/
theorem spinParityGen_one_spinHalf : spinParityGen 1 spinHalfSu2 = spinParityOp := by
  ext x i
  have hup := (spinParityGen_apply_of_eigen 1 spinHalfSu2 (twoM := 1) (v := spinUp)
    (by simp [spinHalfSu2_s0]) ⟨0, by omega⟩).1
  have hdown := (spinParityGen_apply_of_eigen 1 spinHalfSu2 (twoM := -1) (v := spinDown)
    (by simp [spinHalfSu2_s0, neg_div]) ⟨1, by omega⟩).1
  norm_num at hup hdown; rw [spinHalf_eq_add x]; simp [hup, hdown]

/-- General spin-$j$ conserved parity operator $\Pi_j = \exp[i\pi(Q + j)]$. -/
noncomputable def generalParityOp (twoS : ℕ) (R : Su2SpinOp Hs) :
    SpinBosonSchwartz Hs →ₗ[ℂ] SpinBosonSchwartz Hs :=
  sbOp (spinParityGen twoS R) bosonParitySchwartz.toContinuousLinearMap
theorem generalParityOp_def (twoS : ℕ) (R : Su2SpinOp Hs) :
    generalParityOp twoS R =
      sbOp (spinParityGen twoS R) bosonParitySchwartz.toContinuousLinearMap := by rfl
@[simp] theorem generalParityOp_tmul (twoS : ℕ) (R : Su2SpinOp Hs) (s : Hs)
    (f : BosonSchwartz) : generalParityOp twoS R (s ⊗ₜ[ℂ] f) =
      spinParityGen twoS R s ⊗ₜ[ℂ] bosonParitySchwartz f := by
  rw [generalParityOp_def, sbOp_tmul]; rfl
/-- Inverse / adjoint parity operator $\Pi_j^\dagger = \Pi_j^{-1}$ on `SpinBosonSchwartz Hs`. -/
noncomputable def generalParityOpInv [CompleteSpace Hs] (twoS : ℕ) (R : Su2SpinOp Hs) :
    SpinBosonSchwartz Hs →ₗ[ℂ] SpinBosonSchwartz Hs :=
  sbOp (spinParityGen twoS R).adjoint bosonParitySchwartz.toContinuousLinearMap
theorem generalParityOpInv_def [CompleteSpace Hs] (twoS : ℕ) (R : Su2SpinOp Hs) :
    generalParityOpInv twoS R =
      sbOp (spinParityGen twoS R).adjoint bosonParitySchwartz.toContinuousLinearMap := by rfl
@[simp] theorem generalParityOpInv_tmul [CompleteSpace Hs] (twoS : ℕ) (R : Su2SpinOp Hs) (s : Hs)
    (f : BosonSchwartz) : generalParityOpInv twoS R (s ⊗ₜ[ℂ] f) =
      (spinParityGen twoS R).adjoint s ⊗ₜ[ℂ] bosonParitySchwartz f := by
  rw [generalParityOpInv_def, sbOp_tmul]; rfl
theorem generalParityOp_comp_inv [CompleteSpace Hs] (twoS : ℕ) (R : Su2SpinOp Hs) :
    (generalParityOp twoS R).comp (generalParityOpInv twoS R) = LinearMap.id := by
  apply TensorProduct.ext'; intro s f
  have hs : (spinParityGen twoS R ∘L (spinParityGen twoS R).adjoint) s = s := by
    rw [spinParityGen_comp_adjoint]; rfl
  simp only [LinearMap.comp_apply, LinearMap.id_apply, generalParityOp_tmul,
    generalParityOpInv_tmul, bosonParitySchwartz_involutive]; exact congrArg (· ⊗ₜ[ℂ] f) hs
theorem generalParityOpInv_comp [CompleteSpace Hs] (twoS : ℕ) (R : Su2SpinOp Hs) :
    (generalParityOpInv twoS R).comp (generalParityOp twoS R) = LinearMap.id := by
  apply TensorProduct.ext'; intro s f
  have hs : ((spinParityGen twoS R).adjoint ∘L spinParityGen twoS R) s = s := by
    rw [spinParityGen_adjoint_comp]; rfl
  simp only [LinearMap.comp_apply, LinearMap.id_apply, generalParityOp_tmul,
    generalParityOpInv_tmul, bosonParitySchwartz_involutive]; exact congrArg (· ⊗ₜ[ℂ] f) hs

private lemma bosonParity_deriv_neg (f : BosonSchwartz) (x : ℝ) :
    deriv (bosonParitySchwartz f) (-x) = -deriv f x := by
  have hd : HasDerivAt (fun y : ℝ ↦ f (-y)) (-deriv f (-(-x))) (-x) := by
    simpa [Function.comp_def] using (f.hasDerivAt (-(-x))).scomp (-x) (hasDerivAt_id (-x)).neg
  rw [neg_neg] at hd
  rw [show ⇑(bosonParitySchwartz f) = fun y : ℝ ↦ f (-y) from funext (bosonParitySchwartz_apply f),
    hd.deriv]
private lemma bosonParity_conj_annihilOp : bosonParitySchwartz.toContinuousLinearMap ∘L
    bosonAnnihilOp ∘L bosonParitySchwartz.toContinuousLinearMap = -bosonAnnihilOp := by
  ext f x; simp [bosonParity_deriv_neg]; ring
private lemma bosonParity_conj_createOp : bosonParitySchwartz.toContinuousLinearMap ∘L
    bosonCreateOp ∘L bosonParitySchwartz.toContinuousLinearMap = -bosonCreateOp := by
  ext f x; simp [bosonParity_deriv_neg]; ring
private lemma bosonParity_conj_mul {A B : BosonSchwartz →L[ℂ] BosonSchwartz}
    (hA : bosonParitySchwartz.toContinuousLinearMap ∘L A ∘L
      bosonParitySchwartz.toContinuousLinearMap = -A)
    (hB : bosonParitySchwartz.toContinuousLinearMap ∘L B ∘L
      bosonParitySchwartz.toContinuousLinearMap = -B) :
    bosonParitySchwartz.toContinuousLinearMap ∘L (A ∘L B) ∘L
      bosonParitySchwartz.toContinuousLinearMap = A ∘L B := by
  refine ContinuousLinearMap.ext fun f ↦ ?_
  change bosonParitySchwartz (A (B (bosonParitySchwartz f))) = A (B f)
  have hBf : bosonParitySchwartz (B (bosonParitySchwartz f)) = -B f := DFunLike.congr_fun hB f
  have hAf : bosonParitySchwartz (A (bosonParitySchwartz (B f))) = -A (B f) :=
    DFunLike.congr_fun hA (B f)
  rw [← bosonParitySchwartz_involutive (B (bosonParitySchwartz f)), hBf, map_neg, map_neg, map_neg,
    hAf, neg_neg]
private lemma generalParityOp_conj_sbOp [CompleteSpace Hs] (twoS : ℕ) (R : Su2SpinOp Hs)
    (A A' : Hs →L[ℂ] Hs) (B B' : BosonSchwartz →L[ℂ] BosonSchwartz)
    (hA : spinParityGen twoS R ∘L A ∘L (spinParityGen twoS R).adjoint = A')
    (hB : bosonParitySchwartz.toContinuousLinearMap ∘L B ∘L
      bosonParitySchwartz.toContinuousLinearMap = B') :
    (generalParityOp twoS R).comp ((sbOp A B).comp (generalParityOpInv twoS R)) = sbOp A' B' := by
  rw [generalParityOp_def, generalParityOpInv_def, ← sbOp_comp, ← sbOp_comp, hA, hB]

/-- Conjugation laws $\Pi_j b \Pi_j^{-1} = -b$, $\Pi_j b^\dagger \Pi_j^{-1} = -b^\dagger$,
$\Pi_j S_\pm \Pi_j^{-1} = -S_\pm$, $\Pi_j S_0 \Pi_j^{-1} = S_0$, $\Pi_j N \Pi_j^{-1} = N$
(`MovingBoundRev.tex`, eqs. `(537)`–`(543)`). -/
theorem generalParityOp_conj_elementary [CompleteSpace Hs] (twoS : ℕ) (R : Su2SpinOp Hs) :
    (generalParityOp twoS R).comp ((sbOp (.id ℂ Hs) bosonAnnihilOp).comp
        (generalParityOpInv twoS R)) = -(sbOp (.id ℂ Hs) bosonAnnihilOp) ∧
      (generalParityOp twoS R).comp ((sbOp (.id ℂ Hs) bosonCreateOp).comp
        (generalParityOpInv twoS R)) = -(sbOp (.id ℂ Hs) bosonCreateOp) ∧
      (generalParityOp twoS R).comp ((sbOp R.sp (.id ℂ BosonSchwartz)).comp
        (generalParityOpInv twoS R)) = -(sbOp R.sp (.id ℂ BosonSchwartz)) ∧
      (generalParityOp twoS R).comp ((sbOp R.sm (.id ℂ BosonSchwartz)).comp
        (generalParityOpInv twoS R)) = -(sbOp R.sm (.id ℂ BosonSchwartz)) ∧
      (generalParityOp twoS R).comp ((sbOp R.s0 (.id ℂ BosonSchwartz)).comp
        (generalParityOpInv twoS R)) = sbOp R.s0 (.id ℂ BosonSchwartz) ∧
      (generalParityOp twoS R).comp ((sbOp (.id ℂ Hs) bosonNumberSchwartz).comp
        (generalParityOpInv twoS R)) = sbOp (.id ℂ Hs) bosonNumberSchwartz := by
  have hid : spinParityGen twoS R ∘L .id ℂ Hs ∘L (spinParityGen twoS R).adjoint = .id ℂ Hs := by
    rw [ContinuousLinearMap.id_comp, spinParityGen_comp_adjoint]; rfl
  have hbid : bosonParitySchwartz.toContinuousLinearMap ∘L .id ℂ BosonSchwartz ∘L
      bosonParitySchwartz.toContinuousLinearMap = .id ℂ BosonSchwartz := by ext f x; simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [generalParityOp_conj_sbOp twoS R _ (.id ℂ Hs) _ (-bosonAnnihilOp) hid
      bosonParity_conj_annihilOp]; ext s f; simp [TensorProduct.tmul_neg]
  · rw [generalParityOp_conj_sbOp twoS R _ (.id ℂ Hs) _ (-bosonCreateOp) hid
      bosonParity_conj_createOp]; ext s f; simp [TensorProduct.tmul_neg]
  · rw [generalParityOp_conj_sbOp twoS R _ (-R.sp) _ (.id ℂ BosonSchwartz)
      (spinParityGen_conj_sp twoS R) hbid]; ext s f; simp [TensorProduct.neg_tmul]
  · rw [generalParityOp_conj_sbOp twoS R _ (-R.sm) _ (.id ℂ BosonSchwartz)
      (spinParityGen_conj_sm twoS R) hbid]; ext s f; simp [TensorProduct.neg_tmul]
  · exact generalParityOp_conj_sbOp twoS R _ R.s0 _ (.id ℂ BosonSchwartz)
      (spinParityGen_conj_s0 twoS R) hbid
  · exact generalParityOp_conj_sbOp twoS R _ (.id ℂ Hs) _ bosonNumberSchwartz hid (by
      rw [bosonNumberSchwartz_def]
      exact bosonParity_conj_mul bosonParity_conj_createOp bosonParity_conj_annihilOp)

/-- General spin-$j$ parity conservation $[\Pi_j, h_{\mathrm{cav}}(t)] = 0$ on `SpinBosonSchwartz
Hs` for arbitrary `twoS : ℕ` and arbitrary `[CompleteSpace Hs]` (`MovingBoundRev.tex`, eq.
`(545)`). -/
theorem generalParityOp_comm_cavityHermHam [CompleteSpace Hs] (twoS : ℕ) (R : Su2SpinOp Hs)
    (af ab χ : ℝ) (g : ℂ) : (generalParityOp twoS R).comp (cavityHermHam R af ab χ g) =
      (cavityHermHam R af ab χ g).comp (generalParityOp twoS R) := by
  have hid : spinParityGen twoS R ∘L .id ℂ Hs ∘L (spinParityGen twoS R).adjoint = .id ℂ Hs := by
    rw [ContinuousLinearMap.id_comp, spinParityGen_comp_adjoint]; rfl
  have hsp : (generalParityOp twoS R).comp ((sbOp R.sp bosonCreateOp).comp
      (generalParityOpInv twoS R)) = sbOp R.sp bosonCreateOp := by
    rw [generalParityOp_conj_sbOp twoS R _ (-R.sp) _ (-bosonCreateOp)
      (spinParityGen_conj_sp twoS R) bosonParity_conj_createOp]
    ext s f; simp [TensorProduct.neg_tmul, TensorProduct.tmul_neg]
  have hsm : (generalParityOp twoS R).comp ((sbOp R.sm bosonAnnihilOp).comp
      (generalParityOpInv twoS R)) = sbOp R.sm bosonAnnihilOp := by
    rw [generalParityOp_conj_sbOp twoS R _ (-R.sm) _ (-bosonAnnihilOp)
      (spinParityGen_conj_sm twoS R) bosonParity_conj_annihilOp]
    ext s f; simp [TensorProduct.neg_tmul, TensorProduct.tmul_neg]
  have hdrv : (generalParityOp twoS R).comp ((sbOp (.id ℂ Hs) (cavityDriveBoson χ)).comp
      (generalParityOpInv twoS R)) = sbOp (.id ℂ Hs) (cavityDriveBoson χ) := by
    refine generalParityOp_conj_sbOp twoS R _ (.id ℂ Hs) _ (cavityDriveBoson χ) hid ?_
    rw [cavityDriveBoson_def, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul,
      ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub,
      bosonParity_conj_mul bosonParity_conj_createOp bosonParity_conj_createOp,
      bosonParity_conj_mul bosonParity_conj_annihilOp bosonParity_conj_annihilOp]
  have hel := generalParityOp_conj_elementary twoS R
  have hconj : (generalParityOp twoS R).comp ((cavityHermHam R af ab χ g).comp
      (generalParityOpInv twoS R)) = cavityHermHam R af ab χ g := by
    rw [cavityHermHam_def, nonSqueezeHam_def]
    simp only [LinearMap.add_comp, LinearMap.comp_add, LinearMap.smul_comp, LinearMap.comp_smul,
      hel.2.2.2.2.1, hel.2.2.2.2.2, hsp, hsm, hdrv]
  calc (generalParityOp twoS R).comp (cavityHermHam R af ab χ g)
      = ((generalParityOp twoS R).comp (cavityHermHam R af ab χ g)).comp LinearMap.id := by
          rw [LinearMap.comp_id]
    _ = ((generalParityOp twoS R).comp ((cavityHermHam R af ab χ g).comp
          (generalParityOpInv twoS R))).comp (generalParityOp twoS R) := by
          rw [← generalParityOpInv_comp twoS R]; rfl
    _ = (cavityHermHam R af ab χ g).comp (generalParityOp twoS R) := by rw [hconj]
/-- Spin-$1/2$ specialization `generalParityOp 1 spinHalfSu2 = parityOp`. -/
theorem generalParityOp_one_spinHalf : generalParityOp 1 spinHalfSu2 = parityOp := by
  rw [generalParityOp_def, spinParityGen_one_spinHalf, parityOp_def]
/-- Hermitian involution property of `spinParityGen` on the entire spin-$j$ Casimir sector
`Sl2StarRep.casimirSector ... twoS` (`MovingBoundRev.tex`, eq. `(533)`). -/
theorem spinParityGen_involution_of_mem_casimirSector [CompleteSpace Hs] [FiniteDimensional ℂ Hs]
    (twoS : ℕ) (R : Su2SpinOp Hs) {v : Hs}
    (hv : v ∈ Sl2StarRep.casimirSector R.s0.toLinearMap R.sp.toLinearMap R.sm.toLinearMap twoS) :
    spinParityGen twoS R (spinParityGen twoS R v) = v ∧
      (spinParityGen twoS R).adjoint v = spinParityGen twoS R v := by
  rw [(R.isSl2StarRep).casimirSector_eq_iSup_sector twoS] at hv
  refine Submodule.iSup_induction
    (fun k : Fin (twoS + 1) ↦ Sl2StarRep.sector R.s0.toLinearMap R.sp.toLinearMap R.sm.toLinearMap
      twoS (2 * (k : ℤ) - twoS))
    (motive := fun w ↦ spinParityGen twoS R (spinParityGen twoS R w) = w ∧
      (spinParityGen twoS R).adjoint w = spinParityGen twoS R w)
    hv (fun k w hw ↦ ?_) ⟨by simp only [map_zero], by simp only [map_zero]⟩ fun _ _ h₁ h₂ ↦
      ⟨by rw [map_add, map_add, h₁.1, h₂.1], by rw [map_add, map_add, h₁.2, h₂.2]⟩
  have hmem := spinParityGen_apply_of_mem_sector twoS R hw ⟨(twoS : ℤ) - k, by omega⟩
  exact ⟨hmem.2.1, hmem.2.2⟩
end GeneralQAndParity

section CavityInterpretationAndEnergy
variable {Hs : Type*} [NormedAddCommGroup Hs] [InnerProductSpace ℂ Hs]

/-- Cavity frequency-length derivative relation `ωc' / (2 * ωc t) = -(L' / (2 * L t))`
for `ωc s = c / L s` (`MovingBoundRev.tex`, eqs. `(chiomega)` and `(582)`). -/
theorem chi_eq_neg_L_deriv_div_two_L {ωc L : ℝ → ℝ} {c t ωc' L' : ℝ}
    (hω : ∀ s, ωc s = c / L s) (hc : c ≠ 0) (hLt : L t ≠ 0)
    (hL : HasDerivAt L L' t) (hωd : HasDerivAt ωc ωc' t) : ωc' / (2 * ωc t) =
      -(L' / (2 * L t)) := by
  have hquot : HasDerivAt ωc ((0 * L t - c * L') / L t ^ 2) t := by
    rw [show ωc = fun s ↦ c / L s from funext hω]; exact (hasDerivAt_const t c).div hL hLt
  rw [hωd.unique hquot, hω t]; field_simp [hc, hLt]; ring
/-- Physical energy observable $\widetilde H_{\mathrm{cav}}(t)$ on `SpinBosonSchwartz Hs`. -/
noncomputable def cavityEnergyOp (R : Su2SpinOp Hs) (af ab α β : ℂ) (χ : ℝ) :
    SpinBosonSchwartz Hs →ₗ[ℂ] SpinBosonSchwartz Hs :=
  physicalEnergyOp R af ab α β 0 0 + sbOp (.id ℂ Hs) (cavityDriveBoson χ)
theorem cavityEnergyOp_def (R : Su2SpinOp Hs) (af ab α β : ℂ) (χ : ℝ)
    : cavityEnergyOp R af ab α β χ =
    physicalEnergyOp R af ab α β 0 0 + sbOp (.id ℂ Hs) (cavityDriveBoson χ) := by rfl
@[simp] theorem cavityEnergyOp_apply (R : Su2SpinOp Hs) (af ab α β : ℂ) (χ : ℝ)
    (x : SpinBosonSchwartz Hs) : cavityEnergyOp R af ab α β χ x =
      physicalEnergyOp R af ab α β 0 0 x + sbOp (.id ℂ Hs) (cavityDriveBoson χ) x := by rfl
/-- Decomposition $\widetilde H_{\mathrm{cav}}(t) = H_{\mathrm{cav}}(t) +
i\eta_0^{-1}(t)\dot\eta_0(t)$ (`MovingBoundRev.tex`, eq. `(603)`). -/
theorem cavityEnergyOp_eq_nonHermHam_add_invDeriv (R : Su2SpinOp Hs) (ωf ωb α β : ℂ) (χ : ℝ)
    (δ' : ℂ) : cavityEnergyOp R (ωf + Complex.I * δ') ωb α β χ =
      cavityNonHermHam R ωf ωb α β χ + Complex.I • dysonInvDerivOp R 0 0 0 δ' := by
  have h0 : ωb = ωb + Complex.I * 0 := by ring
  rw [cavityEnergyOp_def, cavityNonHermHam_def]
  conv_lhs => rw [h0, physicalEnergyOp_eq_schutteHam_add_dysonInvDeriv]
  abel
/-- Algebraic Fock-core counterpart of $\widetilde H_{\mathrm{cav}}(t)$. -/
noncomputable def cavityEnergyFock (R : Su2SpinOp Hs) (ωf ωb α β : ℂ) (χ : ℝ) (δ' : ℂ) :
    (Hs ⊗[ℂ] fockSpanSubmodule) →ₗ[ℂ] (Hs ⊗[ℂ] fockSpanSubmodule) :=
  cavityNonHermHamFock R ωf ωb α β χ + Complex.I • dysonInvDerivFock R 0 0 0 δ'
theorem cavityEnergyFock_def (R : Su2SpinOp Hs) (ωf ωb α β : ℂ) (χ : ℝ) (δ' : ℂ) :
    cavityEnergyFock R ωf ωb α β χ δ' =
      cavityNonHermHamFock R ωf ωb α β χ + Complex.I • dysonInvDerivFock R 0 0 0 δ' := by rfl
@[simp] theorem fockEmbed_cavityEnergyFock (R : Su2SpinOp Hs) (ωf ωb α β : ℂ) (χ : ℝ) (δ' : ℂ)
    (x : Hs ⊗[ℂ] fockSpanSubmodule) : fockEmbed (cavityEnergyFock R ωf ωb α β χ δ' x) =
      cavityEnergyOp R (ωf + Complex.I * δ') ωb α β χ (fockEmbed x) := by
  rw [cavityEnergyFock_def, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul,
    fockEmbed_cavityNonHermHamFock, fockEmbed_dysonInvDerivFock,
    cavityEnergyOp_eq_nonHermHam_add_invDeriv]; rfl
/-- Intertwining identity $\eta_0 \widetilde H_{\mathrm{cav}} x = h_{\mathrm{cav}} (\eta_0 x)$
on `Hs ⊗[ℂ] fockSpanSubmodule` (`MovingBoundRev.tex`, eq. `(602)`). -/
theorem dysonFockMap_cavityEnergyOp [CompleteSpace Hs] (R : Su2SpinOp Hs) {ωf ωb α β g : ℂ}
    {af ab χ δ δ' : ℝ} (haf : ωf + Complex.I * (δ' : ℂ) = (af : ℂ)) (hab : ωb = (ab : ℂ))
    (hg : g = α * Complex.exp (δ : ℂ)) (hβ : β = star α * Complex.exp (2 * (δ : ℂ)))
    (x : Hs ⊗[ℂ] fockSpanSubmodule) :
    dysonFockMap R 0 0 (δ : ℂ) (cavityEnergyFock R ωf ωb α β χ (δ' : ℂ) x) =
      cavityHermHam R af ab χ g (dysonFockMap R 0 0 (δ : ℂ) x) := by
  rw [cavityEnergyFock_def, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul,
    dysonFockMap_dysonInvDerivFock, dysonFockMap_cavityNonHermHam R haf hab hg hβ]
/-- Intertwining identity $\eta_0 \widetilde H_{\mathrm{cav}} = h_{\mathrm{cav}} \eta_0$ on
`SpinBosonSchwartz Hs`. -/
theorem sbOp_spinScale_cavityEnergyOp [CompleteSpace Hs] (R : Su2SpinOp Hs) {α β g : ℂ}
    {af ab χ δ : ℝ} (hg : g = α * Complex.exp (δ : ℂ))
    (hβ : β = star α * Complex.exp (2 * (δ : ℂ))) (y : SpinBosonSchwartz Hs) :
    sbOp (spinScale R (δ : ℂ)) (.id ℂ BosonSchwartz)
        (cavityEnergyOp R (af : ℂ) (ab : ℂ) α β χ y) =
      cavityHermHam R af ab χ g (sbOp (spinScale R (δ : ℂ)) (.id ℂ BosonSchwartz) y) := by
  have hconj := DFunLike.congr_fun (cavityDyson_conj_nonHermHam R (ωf := (af : ℂ)) (ωb := (ab : ℂ))
    (af := af) (ab := ab) (χ := χ) (δ' := 0) (by simp) rfl hg hβ)
    (sbOp (spinScale R (δ : ℂ)) (.id ℂ BosonSchwartz) y)
  have hid : sbOp (spinScale R (-(δ : ℂ))) (.id ℂ BosonSchwartz)
      (sbOp (spinScale R (δ : ℂ)) (.id ℂ BosonSchwartz) y) = y := by
    rw [← LinearMap.comp_apply, ← sbOp_comp, spinScale_neg_comp, ContinuousLinearMap.id_comp,
      show (1 : Hs →L[ℂ] Hs) = .id ℂ Hs from rfl, sbOp_id_id, LinearMap.id_apply]
  have hce : cavityEnergyOp R (af : ℂ) (ab : ℂ) α β χ y =
      cavityNonHermHam R (af : ℂ) (ab : ℂ) α β χ y := by
    rw [← add_zero (af : ℂ), ← mul_zero Complex.I, cavityEnergyOp_eq_nonHermHam_add_invDeriv]
    simp [dysonInvDerivOp_def]
  simp only [LinearMap.comp_apply, Complex.ofReal_zero, mul_zero, zero_smul, add_zero, hid] at hconj
  rw [hce, hconj]
/-- Sum-of-squares positivity $\Omega_n^2 = (A_b + A_f)^2 + 4 |g|^2 (n + 1) > 0$ whenever
`A_b + A_f ≠ 0 ∨ g ≠ 0`, ruling out Jaynes–Cummings exceptional points (`MovingBoundRev.tex`,
lines 617–618). -/
theorem omegaGap_sq_sum_nonneg (n : ℕ) (af ab : ℝ) (g : ℂ) :
    0 ≤ (ab + af) ^ 2 ∧ 0 ≤ 4 * ‖g‖ ^ 2 * ((n : ℝ) + 1) ∧
      omegaGap n af ab g ^ 2 = (ab + af) ^ 2 + 4 * ‖g‖ ^ 2 * ((n : ℝ) + 1) ∧
      (ab + af ≠ 0 ∨ g ≠ 0 → 0 < omegaGap n af ab g ^ 2) :=
  ⟨sq_nonneg _, by positivity, omegaGap_sq n af ab g, fun h ↦
    sq_pos_of_ne_zero ((omegaGap_ne_zero_iff n af ab g).mpr h)⟩
end CavityInterpretationAndEnergy
end CavityModel

/-! ## 3. Isospectrality of $\widetilde H(t)$ and $h(t)$, and Reality of Eigenvalues -/

section Isospectrality
section AlgebraicIsospectrality
variable {Hs : Type*} [NormedAddCommGroup Hs] [InnerProductSpace ℂ Hs]

private lemma tmul_map_injective {A B : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup B]
    [Module ℂ B] (f : A →ₗ[ℂ] B) (hf : Function.Injective f)
    {g : (Hs ⊗[ℂ] A) →ₗ[ℂ] (Hs ⊗[ℂ] B)} (hg : ∀ s a, g (s ⊗ₜ[ℂ] a) = s ⊗ₜ[ℂ] f a) :
    Function.Injective g := by
  obtain ⟨q, hq⟩ := LinearMap.exists_leftInverse_of_injective f (LinearMap.ker_eq_bot.mpr hf)
  refine Function.HasLeftInverse.injective ⟨TensorProduct.map LinearMap.id q, fun x ↦ ?_⟩
  induction x using TensorProduct.inductionOn with
  | tmul s a => rw [hg, TensorProduct.map_tmul, LinearMap.id_apply, ← LinearMap.comp_apply, hq,
      LinearMap.id_apply]
  | add _ _ hx hy => simp [map_add, hx, hy]
/-- Injectivity of the Fock-core embedding `fockEmbed`. -/
theorem fockEmbed_injective : Function.Injective (fockEmbed (Hs := Hs)) :=
  tmul_map_injective fockSpanSubmodule.subtype Subtype.val_injective fun _ _ ↦ fockEmbed_tmul _ _
private lemma fockExpNumber_comp_neg (γ : ℂ) :
    (fockExpNumber (-γ)).comp (fockExpNumber γ) = LinearMap.id := by
  apply fockBasis.ext; intro n
  simp only [LinearMap.comp_apply, fockExpNumber_basis, map_smul, LinearMap.id_apply, smul_smul,
    ← Complex.exp_add, show γ * n + -γ * n = 0 by ring, Complex.exp_zero, one_smul]
/-- Injectivity of the Schwartz-space embedding `sbToL2`. -/
theorem sbToL2_injective : Function.Injective (sbToL2 (Hs := Hs)) := by
  refine tmul_map_injective (SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure ℝ)).toLinearMap
    (fun f g h ↦ ?_) fun _ _ ↦ sbToL2_tmul _ _
  have hae : (f : ℝ → ℂ) =ᵐ[volume] g :=
    (f.coeFn_toLp 2 volume).symm.trans ((Lp.ext_iff.mp h).trans (g.coeFn_toLp 2 volume))
  ext x; exact Measure.eqOn_open_of_ae_eq (by simpa [Measure.restrict_univ] using hae)
    isOpen_univ f.continuous.continuousOn g.continuous.continuousOn (Set.mem_univ x)

variable [CompleteSpace Hs]
/-- Injectivity of `dysonFockMap R κ γ δ` for all parameters `κ : ℝ`, `γ δ : ℂ`. -/
theorem dysonFockMap_injective (R : Su2SpinOp Hs) (κ : ℝ) (γ δ : ℂ) :
    Function.Injective (dysonFockMap R κ γ δ) := by
  intro x y hxy
  have hleft (z : Hs ⊗[ℂ] fockSpanSubmodule) :
      sbOp (spinScale R (-δ)) (bosonSqueezeSchwartz (-κ)).toContinuousLinearMap
        (dysonFockMap R κ γ δ z) =
          fockEmbed (TensorProduct.map LinearMap.id (fockExpNumber γ) z) := by
    rw [dysonFockMap_eq_comp, ← LinearMap.comp_apply, ← sbOp_comp, ← spinScale_add,
      neg_add_cancel, spinScale_zero, show (1 : Hs →L[ℂ] Hs) = .id ℂ Hs from rfl,
      show (bosonSqueezeSchwartz (-κ)).toContinuousLinearMap.comp
        (bosonSqueezeSchwartz κ).toContinuousLinearMap = .id ℂ BosonSchwartz by ext f t; simp,
      sbOp_id_id, LinearMap.id_apply]
  have h1 := fockEmbed_injective <| by
    simpa only [hleft] using congrArg
      (sbOp (spinScale R (-δ)) (bosonSqueezeSchwartz (-κ)).toContinuousLinearMap) hxy
  simpa only [← LinearMap.comp_apply, ← TensorProduct.map_comp, LinearMap.id_comp,
    fockExpNumber_comp_neg, TensorProduct.map_id, LinearMap.id_apply] using
    congrArg (TensorProduct.map (LinearMap.id : Hs →ₗ[ℂ] Hs) (fockExpNumber (-γ))) h1
theorem dysonFockMap_eq_zero_iff (R : Su2SpinOp Hs) (κ : ℝ) (γ δ : ℂ)
    (x : Hs ⊗[ℂ] fockSpanSubmodule) : dysonFockMap R κ γ δ x = 0 ↔ x = 0 :=
  ⟨fun h ↦ dysonFockMap_injective R κ γ δ (h.trans (map_zero _).symm), fun h ↦ h ▸ map_zero _⟩
/-- Algebraic isospectrality between `physicalEnergyFock` and `dysonPartnerHam`. -/
theorem physicalEnergyFock_eigen_iff_dysonPartnerHam (R : Su2SpinOp Hs) (ωf ωb α β : ℂ)
    (κ κ' : ℝ) (γ δ γ' δ' E : ℂ) (x : Hs ⊗[ℂ] fockSpanSubmodule) :
    physicalEnergyFock R ωf ωb α β κ' γ γ' δ' x = E • x ↔
      dysonPartnerHam R ωf ωb α β κ κ' γ δ γ' δ' (dysonFockMap R κ γ δ x) =
        E • dysonFockMap R κ γ δ x :=
  ⟨fun h ↦ by have h1 := congrArg (dysonFockMap R κ γ δ) h
              rwa [dysonFockMap_physicalEnergyFock, map_smul] at h1,
    fun h ↦ dysonFockMap_injective R κ γ δ (by rw [dysonFockMap_physicalEnergyFock, map_smul, h])⟩
end AlgebraicIsospectrality

/-- Injectivity of `sbToSpinHalfBoson`. -/
theorem sbToSpinHalfBoson_injective : Function.Injective sbToSpinHalfBoson := by
  rw [sbToSpinHalfBoson_def]; exact spinHalfTensorEquiv.injective.comp sbToL2_injective
/-- Reality of every instantaneous eigenvalue of `physicalEnergyFock` under `IsHermCond`. -/
theorem im_eigenvalue_physicalEnergyFock_eq_zero {ωf ωb α β : ℂ} {κ κ' : ℝ}
    {γ δ γ' δ' E : ℂ} (hcond : IsHermCond ωf ωb α β κ γ δ γ' δ')
    {x : SpinHalf ⊗[ℂ] fockSpanSubmodule} (hx : x ≠ 0)
    (heig : physicalEnergyFock spinHalfSu2 ωf ωb α β κ' γ γ' δ' x = E • x) : E.im = 0 := by
  set y := dysonFockMap spinHalfSu2 κ γ δ x
  have hnorm : ⟪sbToSpinHalfBoson y, sbToSpinHalfBoson y⟫_ℂ ≠ 0 := by
    rw [inner_self_ne_zero]; intro h0
    exact hx ((dysonFockMap_eq_zero_iff spinHalfSu2 κ γ δ x).mp
      (sbToSpinHalfBoson_injective (h0.trans (map_zero _).symm)))
  have hsym := dysonPartnerHam_isSymmetric_of_hermCond (κ' := κ') spinHalfSu2 hcond y y
  rw [(physicalEnergyFock_eigen_iff_dysonPartnerHam spinHalfSu2 _ _ _ _ κ κ' γ δ γ' δ' E x).mp
    heig, ← inner_sbToSpinHalfBoson, ← inner_sbToSpinHalfBoson, map_smul,
    inner_smul_right, inner_smul_left] at hsym
  exact Complex.conj_eq_iff_im.mp (mul_right_cancel₀ hnorm hsym.symm)

/-- Reality of every instantaneous eigenvalue of `cavityEnergyFock`. -/
theorem im_eigenvalue_cavityEnergyFock_eq_zero {ωf ωb α β g : ℂ} {af ab χ δ δ' : ℝ} {E : ℂ}
    (haf : ωf + Complex.I * (δ' : ℂ) = (af : ℂ)) (hab : ωb = (ab : ℂ))
    (hg : g = α * Complex.exp (δ : ℂ)) (hβ : β = star α * Complex.exp (2 * (δ : ℂ)))
    {x : SpinHalf ⊗[ℂ] fockSpanSubmodule} (hx : x ≠ 0)
    (heig : cavityEnergyFock spinHalfSu2 ωf ωb α β χ (δ' : ℂ) x = E • x) : E.im = 0 := by
  set y := dysonFockMap spinHalfSu2 0 0 (δ : ℂ) x
  have hnorm : ⟪sbToSpinHalfBoson y, sbToSpinHalfBoson y⟫_ℂ ≠ 0 := by
    rw [inner_self_ne_zero]; intro h0
    exact hx ((dysonFockMap_eq_zero_iff spinHalfSu2 0 0 (δ : ℂ) x).mp
      (sbToSpinHalfBoson_injective (h0.trans (map_zero _).symm)))
  have hcav : cavityHermHam spinHalfSu2 af ab χ g y = E • y := by
    rw [← dysonFockMap_cavityEnergyOp spinHalfSu2 haf hab hg hβ x, heig, map_smul]
  have hsym := inner_sbToL2_cavityHermHam spinHalfSu2 af ab χ g y y
  rw [hcav, ← inner_sbToSpinHalfBoson, ← inner_sbToSpinHalfBoson, map_smul,
    inner_smul_right, inner_smul_left] at hsym
  exact Complex.conj_eq_iff_im.mp (mul_right_cancel₀ hnorm hsym.symm)

/-- Absence of defective rank-2 Jordan chains (no exceptional points) for `cavityEnergyFock`. -/
theorem cavityEnergyFock_no_defective_jordan_chain {ωf ωb α β g : ℂ} {af ab χ δ δ' : ℝ}
    (haf : ωf + Complex.I * (δ' : ℂ) = (af : ℂ)) (hab : ωb = (ab : ℂ))
    (hg : g = α * Complex.exp (δ : ℂ)) (hβ : β = star α * Complex.exp (2 * (δ : ℂ)))
    (E : ℂ) {x y : SpinHalf ⊗[ℂ] fockSpanSubmodule}
    (hy_eq : y = cavityEnergyFock spinHalfSu2 ωf ωb α β χ (δ' : ℂ) x - E • x)
    (heig : cavityEnergyFock spinHalfSu2 ωf ωb α β χ (δ' : ℂ) y = E • y) : y = 0 := by
  by_cases him : E.im = 0
  · set u := dysonFockMap spinHalfSu2 0 0 (δ : ℂ) x
    set v := dysonFockMap spinHalfSu2 0 0 (δ : ℂ) y
    have hv_eq : v = cavityHermHam spinHalfSu2 af ab χ g u - E • u := by
      rw [← dysonFockMap_cavityEnergyOp spinHalfSu2 haf hab hg hβ x]
      simp only [v, u, hy_eq, map_sub, map_smul]
    have hcv : cavityHermHam spinHalfSu2 af ab χ g v = E • v := by
      rw [← dysonFockMap_cavityEnergyOp spinHalfSu2 haf hab hg hβ y, heig, map_smul]
    have hvv : ⟪sbToL2 v, sbToL2 v⟫_ℂ = 0 := by
      calc ⟪sbToL2 v, sbToL2 v⟫_ℂ
          = ⟪sbToL2 (cavityHermHam spinHalfSu2 af ab χ g u - E • u), sbToL2 v⟫_ℂ := by
            nth_rw 1 [hv_eq]
        _ = ⟪sbToL2 u, sbToL2 (cavityHermHam spinHalfSu2 af ab χ g v)⟫_ℂ -
              E * ⟪sbToL2 u, sbToL2 v⟫_ℂ := by
            rw [map_sub, map_smul, inner_sub_left, inner_smul_left,
              inner_sbToL2_cavityHermHam, Complex.conj_eq_iff_im.mpr him]
        _ = 0 := by rw [hcv, map_smul, inner_smul_right, sub_self]
    have hv0 : v = 0 := sbToL2_injective (by
      rw [map_zero, ← inner_self_eq_zero (𝕜 := ℂ)]; exact hvv)
    exact dysonFockMap_injective spinHalfSu2 0 0 (δ : ℂ) (hv0.trans (map_zero _).symm)
  · by_contra hy0
    exact him (im_eigenvalue_cavityEnergyFock_eq_zero haf hab hg hβ hy0 heig)

/-- Ordinary spectral degeneracy witness for `nonSqueezeHamHalf` with nonzero coupling `g = 1`. -/
theorem nonSqueeze_ordinary_degeneracy_witness :
    instEnergy 1 false 0 1 1 = vacEnergy 0 ∧ (1 : ℂ) ≠ 0 ∧
      nonSqueezeHamHalf 0 1 1 (ketUpSchwartz 0) = (vacEnergy 0 : ℂ) • ketUpSchwartz 0 ∧
      nonSqueezeHamHalf 0 1 1 (dressedKetSchwartz 1 false 0 1 1) =
        (instEnergy 1 false 0 1 1 : ℂ) • dressedKetSchwartz 1 false 0 1 1 ∧
      ⟪ketUp 0, dressedKet 1 false 0 1 1⟫_ℂ = 0 := by
  have hgap : omegaGap 1 0 1 1 = 3 := by
    rw [omegaGap_def]
    norm_num
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨?_, one_ne_zero, ?_, nonSqueezeHamHalf_dressedKetSchwartz 1 false 0 1 1, ?_⟩
  · rw [instEnergy_false, hgap, vacEnergy_apply]; norm_num
  · simp [nonSqueezeHamHalf_ketUpSchwartz_zero]
  · simp [dressedKet_false, inner_add_right, inner_smul_right]

section ClmConj
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Bounded similarity conjugation `T A T⁻¹` of an unbounded partial linear map `A` along a
continuous linear equivalence `T : E ≃L[ℂ] E`. -/
noncomputable def clmConjLinearPMap (T : E ≃L[ℂ] E) (A : E →ₗ.[ℂ] E) : E →ₗ.[ℂ] E where
  domain := A.domain.comap T.symm.toLinearMap
  toFun := T.toLinearMap.comp (A.toFun.comp ((T.symm.toLinearMap.comp
    (A.domain.comap T.symm.toLinearMap).subtype).codRestrict A.domain fun x ↦ x.property))
theorem clmConjLinearPMap_domain (T : E ≃L[ℂ] E) (A : E →ₗ.[ℂ] E) :
    (clmConjLinearPMap T A).domain = A.domain.map T.toLinearMap := by
  ext x; change T.symm x ∈ A.domain ↔ x ∈ A.domain.map T.toLinearMap
  exact ⟨fun h ↦ ⟨T.symm x, h, T.apply_symm_apply x⟩, fun ⟨_, hy, h⟩ ↦ by simpa [← h] using hy⟩
@[simp] theorem mem_clmConjLinearPMap_domain_iff (T : E ≃L[ℂ] E) (A : E →ₗ.[ℂ] E) (x : E) :
    x ∈ (clmConjLinearPMap T A).domain ↔ T.symm x ∈ A.domain := by rfl
theorem map_mem_clmConjLinearPMap_domain (T : E ≃L[ℂ] E) (A : E →ₗ.[ℂ] E) {y : E}
    (hy : y ∈ A.domain) : T y ∈ (clmConjLinearPMap T A).domain := by
  simpa [mem_clmConjLinearPMap_domain_iff] using hy
@[simp] theorem clmConjLinearPMap_apply (T : E ≃L[ℂ] E) (A : E →ₗ.[ℂ] E)
    (x : (clmConjLinearPMap T A).domain) : clmConjLinearPMap T A x =
      T (A ⟨T.symm (x : E), (mem_clmConjLinearPMap_domain_iff T A x).mp x.property⟩) := by rfl
theorem clmConjLinearPMap_apply_map (T : E ≃L[ℂ] E) (A : E →ₗ.[ℂ] E) (y : A.domain) :
    clmConjLinearPMap T A ⟨T (y : E), map_mem_clmConjLinearPMap_domain T A y.property⟩ =
      T (A y) := by
  rw [clmConjLinearPMap_apply]; exact congrArg (fun z ↦ T (A z))
    (Subtype.ext (T.symm_apply_apply _))
/-- Eigenvalue equivalence under bounded similarity conjugation `clmConjLinearPMap`. -/
theorem clmConjLinearPMap_eigen_iff (T : E ≃L[ℂ] E) (A : E →ₗ.[ℂ] E) (E₀ : ℂ) (y : A.domain) :
    A y = E₀ • (y : E) ↔
      clmConjLinearPMap T A ⟨T (y : E), map_mem_clmConjLinearPMap_domain T A y.property⟩ =
        E₀ • T (y : E) := by
  rw [clmConjLinearPMap_apply_map]
  exact ⟨fun h ↦ by rw [h, map_smul], fun h ↦ T.injective (by simpa only [map_smul] using h)⟩
private lemma isResolventAt_clmConj (T : E ≃L[ℂ] E) (A : E →ₗ.[ℂ] E) {z : ℂ} {R : E →L[ℂ] E}
    (hR : LinearPMap.IsResolventAt A z R) : LinearPMap.IsResolventAt (clmConjLinearPMap T A) z
      (T.toContinuousLinearMap ∘L R ∘L T.symm.toContinuousLinearMap) := by
  refine ⟨fun y ↦ by simpa using hR.mem_domain (T.symm y), fun y ↦ ?_, fun x ↦ ?_⟩
  · have harg : (⟨T.symm (T (R (T.symm y))), by simpa using hR.mem_domain (T.symm y)⟩ :
        A.domain) = ⟨R (T.symm y), hR.mem_domain _⟩ := Subtype.ext (T.symm_apply_apply _)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      clmConjLinearPMap_apply]
    rw [harg, ← map_smul, ← map_sub, hR.smul_sub_apply, T.apply_symm_apply]
  · simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      clmConjLinearPMap_apply]
    rw [map_sub, map_smul, T.symm_apply_apply, hR.apply_smul_sub ⟨T.symm (x : E),
      (mem_clmConjLinearPMap_domain_iff T A x).mp x.2⟩, T.apply_symm_apply]
private lemma clmConjLinearPMap_symm_self (T : E ≃L[ℂ] E) (A : E →ₗ.[ℂ] E) :
    clmConjLinearPMap T.symm (clmConjLinearPMap T A) = A :=
  LinearPMap.ext (by ext x; simp) fun x hx hx' ↦ by simp [clmConjLinearPMap_apply]
/-- Full resolvent-set invariance under bounded similarity conjugation. -/
theorem mem_resolventSet_clmConjLinearPMap_iff (T : E ≃L[ℂ] E) (A : E →ₗ.[ℂ] E) (z : ℂ) :
    z ∈ (clmConjLinearPMap T A).resolventSet ↔ z ∈ A.resolventSet := by
  rw [LinearPMap.mem_resolventSet_iff, LinearPMap.mem_resolventSet_iff]
  refine ⟨fun ⟨R, hR⟩ ↦ ?_, fun ⟨R, hR⟩ ↦ ⟨_, isResolventAt_clmConj T A hR⟩⟩
  have h := isResolventAt_clmConj T.symm (clmConjLinearPMap T A) hR
  rw [clmConjLinearPMap_symm_self] at h; exact ⟨_, h⟩
/-- Full spectrum invariance under bounded similarity conjugation. -/
theorem spectrum_clmConjLinearPMap (T : E ≃L[ℂ] E) (A : E →ₗ.[ℂ] E) :
    (clmConjLinearPMap T A).spectrum = A.spectrum := by
  ext z; simp only [LinearPMap.mem_spectrum_iff, mem_resolventSet_clmConjLinearPMap_iff]
/-- Absence of defective rank-2 Jordan chains (no exceptional points) for any bounded
similarity conjugate of a self-adjoint operator. -/
theorem clmConjLinearPMap_no_defective_jordan_chain [CompleteSpace E] {T : E ≃L[ℂ] E}
    {A : E →ₗ.[ℂ] E} (hA : IsSelfAdjoint A) (E₀ : ℂ) {x : E}
    (hx : x ∈ (clmConjLinearPMap T A).domain)
    {y : E} (hy_eq : y = clmConjLinearPMap T A ⟨x, hx⟩ - E₀ • x)
    (hy : y ∈ (clmConjLinearPMap T A).domain)
    (heig : clmConjLinearPMap T A ⟨y, hy⟩ = E₀ • y) : y = 0 := by
  set u := T.symm x; set v := T.symm y
  have hu : u ∈ A.domain := (mem_clmConjLinearPMap_domain_iff T A x).mp hx
  have hv : v ∈ A.domain := (mem_clmConjLinearPMap_domain_iff T A y).mp hy
  have hv_eq : v = A ⟨u, hu⟩ - E₀ • u := by
    simp only [v, hy_eq, clmConjLinearPMap_apply, map_sub, map_smul, T.symm_apply_apply]; rfl
  have hAv : A ⟨v, hv⟩ = E₀ • v := by simpa [clmConjLinearPMap_apply, v] using congrArg T.symm heig
  by_cases him : E₀.im = 0
  · have hvv : ⟪v, v⟫_ℂ = 0 := by
      calc ⟪v, v⟫_ℂ = ⟪A ⟨u, hu⟩ - E₀ • u, v⟫_ℂ := by nth_rw 1 [hv_eq]
        _ = ⟪u, A ⟨v, hv⟩⟫_ℂ - E₀ * ⟪u, v⟫_ℂ := by
          rw [inner_sub_left, inner_smul_left, hA.isFormalAdjoint ⟨u, hu⟩ ⟨v, hv⟩,
            Complex.conj_eq_iff_im.mpr him]
        _ = 0 := by rw [hAv, inner_smul_right, sub_self]
    exact T.symm.injective (by simpa [v] using inner_self_eq_zero.mp hvv)
  · exact T.symm.injective (by simpa [v] using hA.isFormalAdjoint.eq_zero_of_apply_eq_smul him hAv)
end ClmConj
end Isospectrality

/-! ## 4. Constant Squeezing Regime $\dot\kappa = 0$ -/

section ConstantSqueezing

/-- Exact conjugation reduction $S_\kappa^{-1} h(t) S_\kappa = h_0(t)$ on
`SpinBosonSchwartz Hs` when $\dot\kappa = 0$. -/
theorem bosonSqueeze_conj_dysonPartnerHermHam {Hs : Type*} [NormedAddCommGroup Hs]
    [InnerProductSpace ℂ Hs] (R : Su2SpinOp Hs) (af ab κ : ℝ) (g : ℂ) :
    let Sκ := sbOp (.id ℂ Hs) (bosonSqueezeSchwartz κ).toContinuousLinearMap
    let SκInv := sbOp (.id ℂ Hs) (bosonSqueezeSchwartz (-κ)).toContinuousLinearMap
    SκInv.comp ((dysonPartnerHermHam R af ab κ 0 g).comp Sκ) = nonSqueezeHam R af ab g := by
  intro Sκ SκInv
  have conj_sbOp (A : Hs →L[ℂ] Hs) (B : BosonSchwartz →L[ℂ] BosonSchwartz) :
      SκInv.comp ((sbOp A ((bosonSqueezeSchwartz κ).toContinuousLinearMap ∘L B ∘L
        (bosonSqueezeSchwartz (-κ)).toContinuousLinearMap)).comp Sκ) = sbOp A B := by
    apply TensorProduct.ext'; intro s f; simp [Sκ, SκInv]
  have hS0 : SκInv.comp ((sbOp R.s0 (.id ℂ BosonSchwartz)).comp Sκ) =
      sbOp R.s0 (.id ℂ BosonSchwartz) := by apply TensorProduct.ext'; intro s f; simp [Sκ, SκInv]
  rw [dysonPartnerHermHam_def, zero_div, Complex.ofReal_zero, mul_zero, zero_smul, add_zero,
    ← bosonSqueezeSchwartz_conj_numberSchwartz κ, ← bosonSqueezeSchwartz_conj_createOp κ,
    ← bosonSqueezeSchwartz_conj_annihilOp κ]
  simp only [LinearMap.add_comp, LinearMap.comp_add, LinearMap.smul_comp, LinearMap.comp_smul]
  rw [hS0, conj_sbOp, conj_sbOp, conj_sbOp, nonSqueezeHam_def]

/-- Self-adjoint unbounded constant-squeezing Hamiltonian $h(t)$ on `SpinHalfBoson`,
obtained by unitary squeezing conjugation of `nonSqueezeHamiltonianOp`. -/
noncomputable def constSqueezeHamiltonianOp (af ab κ : ℝ) (g : ℂ) :
    SpinHalfBoson →ₗ.[ℂ] SpinHalfBoson :=
  LinearPMap.unitaryConj (spinHalfBosonSqueeze κ) (nonSqueezeHamiltonianOp af ab g)
theorem constSqueezeHamiltonianOp_def (af ab κ : ℝ) (g : ℂ) :
    constSqueezeHamiltonianOp af ab κ g =
      LinearPMap.unitaryConj (spinHalfBosonSqueeze κ) (nonSqueezeHamiltonianOp af ab g) := by rfl
/-- Self-adjointness of `constSqueezeHamiltonianOp`. -/
theorem isSelfAdjoint_constSqueezeHamiltonianOp (af ab κ : ℝ) (g : ℂ) :
    IsSelfAdjoint (constSqueezeHamiltonianOp af ab κ g) :=
  LinearPMap.isSelfAdjoint_unitaryConj (isSelfAdjoint_nonSqueezeHamiltonianOp af ab g)
/-- Reality of the spectrum of `constSqueezeHamiltonianOp`. -/
theorem constSqueezeHamiltonianOp_spectrum_real (af ab κ : ℝ) (g : ℂ) :
    (constSqueezeHamiltonianOp af ab κ g).spectrum ⊆ {z : ℂ | z.im = 0} :=
  (isSelfAdjoint_constSqueezeHamiltonianOp af ab κ g).spectrum_subset_im_eq_zero
/-- Squeezed dressed eigenstates of `constSqueezeHamiltonianOp`. -/
noncomputable def constSqueezeBasisVec (af ab κ : ℝ) (g : ℂ) (k : Option (ℕ × Bool)) :
    SpinHalfBoson := spinHalfBosonSqueeze κ (dressedHilbertBasis af ab g k)
theorem constSqueezeBasisVec_def (af ab κ : ℝ) (g : ℂ) (k : Option (ℕ × Bool)) :
    constSqueezeBasisVec af ab κ g k =
      spinHalfBosonSqueeze κ (dressedHilbertBasis af ab g k) := by rfl
/-- Complete orthonormal Hilbert basis of squeezed dressed eigenstates on `SpinHalfBoson`. -/
noncomputable def constSqueezeHilbertBasis (af ab κ : ℝ) (g : ℂ) :
    HilbertBasis (Option (ℕ × Bool)) ℂ SpinHalfBoson :=
  HilbertBasis.mkOfOrthogonalEqBot
    ((dressedHilbertBasis af ab g).orthonormal.comp_linearIsometry
      (spinHalfBosonSqueeze κ).toLinearIsometry)
    (by
      rw [Submodule.eq_bot_iff]; intro φ hφ; rw [Submodule.mem_orthogonal] at hφ
      have h0 : (spinHalfBosonSqueeze κ).symm φ = 0 :=
        (dressedHilbertBasis af ab g).repr.injective <| by
          ext k; rw [HilbertBasis.repr_apply_apply, map_zero, lp.coeFn_zero, Pi.zero_apply]
          have h := hφ (spinHalfBosonSqueeze κ (dressedHilbertBasis af ab g k))
            (Submodule.subset_span ⟨k, rfl⟩)
          rwa [← (spinHalfBosonSqueeze κ).inner_map_map _ ((spinHalfBosonSqueeze κ).symm φ),
            LinearIsometryEquiv.apply_symm_apply]
      simpa using congrArg (spinHalfBosonSqueeze κ) h0)
@[simp] theorem constSqueezeHilbertBasis_apply (af ab κ : ℝ) (g : ℂ) (k : Option (ℕ × Bool)) :
    constSqueezeHilbertBasis af ab κ g k = constSqueezeBasisVec af ab κ g k :=
  congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot _ _) k
theorem constSqueezeBasisVec_mem_domain (af ab κ : ℝ) (g : ℂ) (k : Option (ℕ × Bool)) :
    constSqueezeBasisVec af ab κ g k ∈ (constSqueezeHamiltonianOp af ab κ g).domain :=
  LinearPMap.map_mem_unitaryConj_domain (spinHalfBosonSqueeze κ) (nonSqueezeHamiltonianOp af ab g)
    ⟨dressedHilbertBasis af ab g k, dressedHilbertBasis_mem_domain af ab g k⟩
/-- Exact eigenvalue equation of `constSqueezeHamiltonianOp` on `constSqueezeBasisVec`. -/
theorem constSqueezeHamiltonianOp_constSqueezeBasisVec (af ab κ : ℝ) (g : ℂ)
    (k : Option (ℕ × Bool)) :
    constSqueezeHamiltonianOp af ab κ g
        ⟨constSqueezeBasisVec af ab κ g k, constSqueezeBasisVec_mem_domain af ab κ g k⟩ =
      (match k with
        | none => (vacEnergy af : ℂ)
        | some (n, σ) => (instEnergy n σ af ab g : ℂ)) • constSqueezeBasisVec af ab κ g k := by
  have hd := LinearPMap.unitaryConj_apply_map (spinHalfBosonSqueeze κ)
    (nonSqueezeHamiltonianOp af ab g)
    ⟨dressedHilbertBasis af ab g k, dressedHilbertBasis_mem_domain af ab g k⟩
  rw [nonSqueezeHamiltonianOp_dressedHilbertBasis, map_smul] at hd; exact hd
/-- Domain membership of squeezed Fock states in `constSqueezeHamiltonianOp`. -/
theorem fockSpan_squeeze_mem_constSqueezeHamiltonianOp_domain (af ab κ : ℝ) (g : ℂ)
    {x : SpinBosonSchwartz SpinHalf}
    (hx : x ∈ Submodule.span ℂ (Set.range ketUpSchwartz ∪ Set.range ketDownSchwartz)) :
    sbToSpinHalfBoson (sbOp (.id ℂ SpinHalf) (bosonSqueezeSchwartz κ).toContinuousLinearMap x) ∈
      (constSqueezeHamiltonianOp af ab κ g).domain := by
  rw [← spinHalfBosonSqueeze_sbToSpinHalfBoson, constSqueezeHamiltonianOp_def]
  exact LinearPMap.map_mem_unitaryConj_domain _ _
    ⟨sbToSpinHalfBoson x, fockSpan_mem_nonSqueezeHamiltonianOp_domain af ab g hx⟩
/-- Agreement of `constSqueezeHamiltonianOp` with `dysonPartnerHermHam` on squeezed Fock
states. -/
theorem constSqueezeHamiltonianOp_agrees_schwartz (af ab κ : ℝ) (g : ℂ)
    {x : SpinBosonSchwartz SpinHalf}
    (hx : x ∈ Submodule.span ℂ (Set.range ketUpSchwartz ∪ Set.range ketDownSchwartz)) :
    let sx := sbOp (.id ℂ SpinHalf) (bosonSqueezeSchwartz κ).toContinuousLinearMap x
    constSqueezeHamiltonianOp af ab κ g ⟨sbToSpinHalfBoson sx,
        fockSpan_squeeze_mem_constSqueezeHamiltonianOp_domain af ab κ g hx⟩ =
      sbToSpinHalfBoson (dysonPartnerHermHam spinHalfSu2 af ab κ 0 g sx) := by
  intro sx; let Sκ := sbOp (.id ℂ SpinHalf) (bosonSqueezeSchwartz κ).toContinuousLinearMap
  have h1 : Sκ (nonSqueezeHam spinHalfSu2 af ab g x) =
      dysonPartnerHermHam spinHalfSu2 af ab κ 0 g sx := by
    have hc := congrArg Sκ
      (LinearMap.congr_fun (bosonSqueeze_conj_dysonPartnerHermHam spinHalfSu2 af ab κ g) x)
    have hS : Sκ.comp (sbOp (.id ℂ SpinHalf)
        (bosonSqueezeSchwartz (-κ)).toContinuousLinearMap) = LinearMap.id := by
      apply TensorProduct.ext'; intro s f; simp [Sκ]
    rw [LinearMap.comp_apply, LinearMap.comp_apply, ← LinearMap.comp_apply Sκ
      (sbOp (.id ℂ SpinHalf) (bosonSqueezeSchwartz (-κ)).toContinuousLinearMap), hS,
      LinearMap.id_apply] at hc; exact hc.symm
  have hx0 := fockSpan_mem_nonSqueezeHamiltonianOp_domain af ab g hx
  have hd : constSqueezeHamiltonianOp af ab κ g ⟨spinHalfBosonSqueeze κ (sbToSpinHalfBoson x),
      LinearPMap.map_mem_unitaryConj_domain (spinHalfBosonSqueeze κ)
        (nonSqueezeHamiltonianOp af ab g) ⟨sbToSpinHalfBoson x, hx0⟩⟩ =
      spinHalfBosonSqueeze κ (nonSqueezeHamiltonianOp af ab g ⟨sbToSpinHalfBoson x, hx0⟩) :=
    LinearPMap.unitaryConj_apply_map (spinHalfBosonSqueeze κ) (nonSqueezeHamiltonianOp af ab g)
      ⟨sbToSpinHalfBoson x, hx0⟩
  have hsub : (⟨sbToSpinHalfBoson sx,
        fockSpan_squeeze_mem_constSqueezeHamiltonianOp_domain af ab κ g hx⟩ :
      (constSqueezeHamiltonianOp af ab κ g).domain) =
      ⟨spinHalfBosonSqueeze κ (sbToSpinHalfBoson x), LinearPMap.map_mem_unitaryConj_domain
        (spinHalfBosonSqueeze κ) (nonSqueezeHamiltonianOp af ab g) ⟨sbToSpinHalfBoson x, hx0⟩⟩ :=
    Subtype.ext (spinHalfBosonSqueeze_sbToSpinHalfBoson κ x).symm
  rw [hsub, hd, nonSqueezeHamiltonianOp_agrees_schwartz af ab g hx,
    spinHalfBosonSqueeze_sbToSpinHalfBoson, nonSqueezeHamHalf_apply, h1]
/-- Absence of exceptional points and spectral reality for $\widetilde H(t) = \eta^{-1} h(t) \eta$
in the constant-squeezing regime (`γ.re = 0`). -/
theorem constSqueeze_dysonEnergy_no_exceptional_points (af ab κ : ℝ) (g : ℂ) {γ δ : ℂ}
    (hγ : γ.re = 0) :
    let Htilde := clmConjLinearPMap (dysonMapCLM κ γ δ hγ).symm
      (constSqueezeHamiltonianOp af ab κ g)
    (∀ z : ℂ, z.im ≠ 0 → z ∈ Htilde.resolventSet) ∧ Htilde.spectrum ⊆ {z : ℂ | z.im = 0} ∧
      (∀ (z : ℂ) (x : Htilde.domain), Htilde x = z • (x : SpinHalfBoson) →
        z.im ≠ 0 → (x : SpinHalfBoson) = 0) ∧
      (∀ (E : ℂ) {x : SpinHalfBoson} (hx : x ∈ Htilde.domain),
        let y := Htilde ⟨x, hx⟩ - E • x
        ∀ hy : y ∈ Htilde.domain, Htilde ⟨y, hy⟩ = E • y → y = 0) := by
  intro Htilde
  have hres : ∀ z : ℂ, z.im ≠ 0 → z ∈ Htilde.resolventSet := fun z hz ↦ by
    rw [mem_resolventSet_clmConjLinearPMap_iff]
    exact (isSelfAdjoint_constSqueezeHamiltonianOp af ab κ g).mem_resolventSet_of_im_ne_zero hz
  refine ⟨hres,
    by rw [spectrum_clmConjLinearPMap]; exact constSqueezeHamiltonianOp_spectrum_real af ab κ g,
    fun z x hx hzim ↦
      congrArg Subtype.val (LinearPMap.eq_zero_of_apply_eq_smul (hres z hzim) x hx),
    fun E x hx hy heig ↦ clmConjLinearPMap_no_defective_jordan_chain
      (isSelfAdjoint_constSqueezeHamiltonianOp af ab κ g) E hx rfl hy heig⟩

end ConstantSqueezing

end Papers.arxiv_2605_20019
