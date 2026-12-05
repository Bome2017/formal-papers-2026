module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akash Jain, "Quantum fluctuations in
   hydrodynamics and quantum long-time tails", arXiv:2601.22140 (v1),
   https://arxiv.org/abs/2601.22140, DOI: https://doi.org/10.21468/SciPostPhys.21.4.083.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2601_22140.Defs
public import Papers.arxiv_2601_22140.KMSOperators
public import Papers.arxiv_2601_22140.Operators

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars

/-!
# Classical Schwinger–Keldysh Effective Action and Discrete Symmetries

Section 2 of `arXiv:2601.22140v1`: `tab:CPT` signs & `parityKMSOp`, `ThermoModel` &
`clLagrangian` (`eq (551–560)`, `eq (608–618)`), $U(1)$ and diagonal shift invariances,
SK unitarity (`eq (425–430)`, `eq (562–566)`), classical KMS invariance (`eq (569–605)`),
classical EOM (`eq (435–443)`), and non-vacuity.

## Source correspondence

* `main.tex`: `\label{sec:SK-formalism-general}` (lines
  345–443), `\label{sec:KMS}` / `\label{tab:CPT}` (lines 448–470), `\label{sec:classical-action}`
  (lines 536–619).
-/

namespace Papers.arxiv_2601_22140

open Complex MeasureTheory
open scoped ContDiff

/-! ### Smooth scalar composition, real fields, and `ThermoModel` -/

public section

/-- Thermodynamic response functions `(p, n, σ)` (`main.tex:554–581`). -/
@[ext]
structure ThermoModel where
  /-- Thermodynamic pressure $p(\mu)$. -/
  p : ℂ → ℂ
  /-- Equilibrium charge density $n(\mu) = p'(\mu)$. -/
  n : ℂ → ℂ
  /-- Charge conductivity $\sigma(\mu)$. -/
  sigma : ℂ → ℂ
  /-- Smoothness of $p$. -/
  p_smooth : ContDiff ℝ ∞ p
  /-- Smoothness of $n$. -/
  n_smooth : ContDiff ℝ ∞ n
  /-- Smoothness of $\sigma$. -/
  sigma_smooth : ContDiff ℝ ∞ sigma
  /-- Thermodynamic identity $p'(\mu) = n(\mu)$. -/
  hasDerivAt_p : ∀ μ : ℂ, HasDerivAt p (n μ) μ
  /-- Real-valuedness of $p$, $n$, and $\sigma$ on $\mathbb{R}$. -/
  p_real : ∀ μ : ℝ, (p μ).im = 0
  n_real : ∀ μ : ℝ, (n μ).im = 0
  sigma_real : ∀ μ : ℝ, (sigma μ).im = 0

/-- Charge-conjugation sign `ε_C` (`+1` for `T, PT`, `-1` for `CT, CPT`) in `tab:CPT`. -/
@[expose] def chargeConjSign : DiscreteParity → ℤ | .T | .PT => 1 | .CT | .CPT => -1
/-- Time-reversal sign `ε_t = -1` for `t, ∂_t` across all entries in `tab:CPT`. -/
@[expose] def parityTimeSign (_p : DiscreteParity) : ℤ := -1
/-- Spatial parity sign `ε_x` (`+1` for `T, CT`, `-1` for `PT, CPT`). -/
@[expose] def paritySpaceSign (p : DiscreteParity) : ℤ := (paritySigns p).2.1
/-- Phase-field parity sign `ε_φ` (`-1` for `T, PT`, `+1` for `CT, CPT`). -/
@[expose] def parityPhiSign (p : DiscreteParity) : ℤ := (paritySigns p).2.2.1
/-- Chemical-potential and temporal current/gauge sign `ε_μ = ε_{J^t} = ε_{A_t} = ε_{B_t}`. -/
@[expose] def parityMuSign (p : DiscreteParity) : ℤ := (paritySigns p).2.2.2
/-- Spatial current and gauge-field sign `ε_{J^i} = ε_{A_i} = ε_{B_i} = ε_x ε_φ`. -/
@[expose] def paritySpatialCurrentSign (p : DiscreteParity) : ℤ :=
  paritySpaceSign p * parityPhiSign p

/-- Pointwise composition of a `SmoothField d` with a smooth scalar map `F : ℂ → ℂ`. -/
def SmoothField.compScalar {d : ℕ} (F : ℂ → ℂ) (hF : ContDiff ℝ ∞ F)
    (f : SmoothField d) : SmoothField d where
  toFun p := F (f p); contDiff := hF.comp f.contDiff
/-- Pointwise pressure field $p(f)$ on `SmoothField d`. -/
def ThermoModel.pField (tm : ThermoModel) {d : ℕ} (f : SmoothField d) : SmoothField d :=
  SmoothField.compScalar tm.p tm.p_smooth f
/-- Pointwise charge-density field $n(f)$ on `SmoothField d`. -/
def ThermoModel.nField (tm : ThermoModel) {d : ℕ} (f : SmoothField d) : SmoothField d :=
  SmoothField.compScalar tm.n tm.n_smooth f
/-- Pointwise conductivity field $\sigma(f)$ on `SmoothField d`. -/
def ThermoModel.sigmaField (tm : ThermoModel) {d : ℕ} (f : SmoothField d) : SmoothField d :=
  SmoothField.compScalar tm.sigma tm.sigma_smooth f
/-- Predicate asserting that a `SmoothField d` is real-valued everywhere on spacetime. -/
def IsRealField {d : ℕ} (f : SmoothField d) : Prop := ∀ x : Spacetime d, (f x).im = 0
/-- Predicate asserting that both `(r, a)` components of a pair are real-valued. -/
def IsRealRA {d : ℕ} (q : RAFieldPair (SmoothField d)) : Prop := IsRealField q.r ∧ IsRealField q.a
/-- Predicate asserting that all dynamical and background components of `SKFields d` are real. -/
def IsRealSK {d : ℕ} (s : SKFields d) : Prop :=
  IsRealRA s.phi ∧ IsRealRA s.gaugeT ∧ ∀ i : Fin d, IsRealRA (s.gaugeX i)
/-- Charge-conjugation parity condition for CT/CPT KMS invariance: odd `n` and even `σ`. -/
def IsCTInvariant (tm : ThermoModel) : Prop :=
  (∀ μ : ℂ, tm.n (-μ) = -tm.n μ) ∧ (∀ μ : ℂ, tm.sigma (-μ) = tm.sigma μ)

theorem SmoothField.compScalar_def {d : ℕ} (F : ℂ → ℂ) (hF : ContDiff ℝ ∞ F) (f : SmoothField d) :
    SmoothField.compScalar F hF f = ⟨fun p ↦ F (f p), hF.comp f.contDiff⟩ := by rfl
@[simp] theorem SmoothField.compScalar_apply {d : ℕ} (F : ℂ → ℂ) (hF : ContDiff ℝ ∞ F)
    (f : SmoothField d) (x : Spacetime d) : SmoothField.compScalar F hF f x = F (f x) := by rfl
theorem ThermoModel.pField_def (tm : ThermoModel) {d : ℕ} (f : SmoothField d) :
    tm.pField f = SmoothField.compScalar tm.p tm.p_smooth f := by rfl
theorem ThermoModel.nField_def (tm : ThermoModel) {d : ℕ} (f : SmoothField d) :
    tm.nField f = SmoothField.compScalar tm.n tm.n_smooth f := by rfl
theorem ThermoModel.sigmaField_def (tm : ThermoModel) {d : ℕ} (f : SmoothField d) :
    tm.sigmaField f = SmoothField.compScalar tm.sigma tm.sigma_smooth f := by rfl
@[simp] theorem ThermoModel.pField_apply (tm : ThermoModel) {d : ℕ} (f : SmoothField d)
    (x : Spacetime d) : tm.pField f x = tm.p (f x) := by rfl
@[simp] theorem ThermoModel.nField_apply (tm : ThermoModel) {d : ℕ} (f : SmoothField d)
    (x : Spacetime d) : tm.nField f x = tm.n (f x) := by rfl
@[simp] theorem ThermoModel.sigmaField_apply (tm : ThermoModel) {d : ℕ} (f : SmoothField d)
    (x : Spacetime d) : tm.sigmaField f x = tm.sigma (f x) := by rfl

theorem isRealField_zero {d : ℕ} : IsRealField (0 : SmoothField d) := fun _ ↦ rfl
theorem isRealField_add {d : ℕ} {f g : SmoothField d} (hf : IsRealField f)
    (hg : IsRealField g) : IsRealField (f + g) := fun x ↦ by simp [hf x, hg x]
theorem isRealField_compScalar {d : ℕ} {F : ℂ → ℂ} (hF : ContDiff ℝ ∞ F)
    (hF_real : ∀ μ : ℝ, (F μ).im = 0) {f : SmoothField d} (hf : IsRealField f) :
    IsRealField (SmoothField.compScalar F hF f) := fun x ↦ by
  rw [SmoothField.compScalar_apply, show f x = ((f x).re : ℂ) from Complex.ext rfl (hf x)]
  exact hF_real (f x).re
theorem isRealField_dvec {d : ℕ} (v : Spacetime d) {f : SmoothField d} (hf : IsRealField f) :
    IsRealField (dvec v f) := fun x ↦ by
  have hfd := (f.contDiff.differentiable (by simp)).differentiableAt.hasFDerivAt (x := x)
  have hfd0 : HasFDerivAt (Complex.imCLM ∘ (f : Spacetime d → ℂ))
      (0 : Spacetime d →L[ℝ] ℝ) x := by
    rw [show Complex.imCLM ∘ (f : Spacetime d → ℂ) = fun _ ↦ (0 : ℝ) from funext hf]
    exact hasFDerivAt_const (0 : ℝ) x
  simpa [dvec_apply] using congrArg (fun L : Spacetime d →L[ℝ] ℝ ↦ L v)
    ((Complex.imCLM.hasFDerivAt.comp x hfd).unique hfd0)
theorem isRealField_dt {d : ℕ} {f : SmoothField d} (hf : IsRealField f) :
    IsRealField (dt f) := isRealField_dvec (1, 0) hf
theorem isRealField_di {d : ℕ} (i : Fin d) {f : SmoothField d} (hf : IsRealField f) :
    IsRealField (di i f) := isRealField_dvec (0, EuclideanSpace.single i 1) hf
theorem isRealRA_fieldBt {d : ℕ} {s : SKFields d} (hs : IsRealSK s) : IsRealRA (fieldBt s) :=
  ⟨isRealField_add (isRealField_dt hs.1.1) hs.2.1.1,
    isRealField_add (isRealField_dt hs.1.2) hs.2.1.2⟩
theorem isRealRA_fieldBi {d : ℕ} {s : SKFields d} (hs : IsRealSK s) (i : Fin d) :
    IsRealRA (fieldBi s i) :=
  ⟨isRealField_add (isRealField_di i hs.1.1) (hs.2.2 i).1,
    isRealField_add (isRealField_di i hs.1.2) (hs.2.2 i).2⟩

theorem dvec_compScalar_of_hasDerivAt {d : ℕ} {F F' : ℂ → ℂ} (hF : ContDiff ℝ ∞ F)
    (hF' : ContDiff ℝ ∞ F') (hderiv : ∀ z : ℂ, HasDerivAt F (F' z) z)
    (v : Spacetime d) (f : SmoothField d) :
    dvec v (SmoothField.compScalar F hF f) = SmoothField.compScalar F' hF' f * dvec v f := by
  ext x
  have hfd_f := (f.contDiff.differentiable (by simp)).differentiableAt.hasFDerivAt (x := x)
  have hfd_F := (hasDerivAt_iff_hasFDerivAt.mp (hderiv (f x))).restrictScalars ℝ
  rw [SmoothField.toFun_eq_coe, SmoothField.toFun_eq_coe, dvec_apply, SmoothField.mul_apply,
    dvec_apply, SmoothField.compScalar_apply]
  change fderiv ℝ (F ∘ f) x v = F' (f x) * fderiv ℝ f x v
  rw [(hfd_F.comp x hfd_f).fderiv]; simp [smul_eq_mul, mul_comm]

theorem dt_pField (tm : ThermoModel) {d : ℕ} (f : SmoothField d) :
    dt (tm.pField f) = tm.nField f * dt f :=
  dvec_compScalar_of_hasDerivAt tm.p_smooth tm.n_smooth tm.hasDerivAt_p (1, 0) f

theorem timeReverseKMS_compScalar (d : ℕ) (s : ℝ) (hs : s ^ 2 = 1) (F : ℂ → ℂ)
    (hF : ContDiff ℝ ∞ F) (f : SmoothField d) :
    (timeReverseKMS d s hs).toFun (SmoothField.compScalar F hF f) =
      SmoothField.compScalar F hF ((timeReverseKMS d s hs).toFun f) := by
  ext x; simp [timeReverseKMS_apply]

/-! ### Discrete symmetries (`tab:CPT`) and `parityKMSOp` -/

theorem paritySigns_eq_tuple (p : DiscreteParity) :
    paritySigns p = (parityTimeSign p, paritySpaceSign p, parityPhiSign p, parityMuSign p) := by
  cases p <;> rfl
theorem parityMuSign_eq_time_mul_phi (p : DiscreteParity) :
    parityMuSign p = parityTimeSign p * parityPhiSign p := by cases p <;> rfl
theorem paritySpatialCurrentSign_eq_space_mul_phi (p : DiscreteParity) :
    paritySpatialCurrentSign p = paritySpaceSign p * parityPhiSign p := rfl
theorem parityMuSign_eq_chargeConjSign (p : DiscreteParity) :
    parityMuSign p = chargeConjSign p := by cases p <;> rfl
theorem parityPhiSign_eq_chargeConj_mul_time (p : DiscreteParity) :
    parityPhiSign p = chargeConjSign p * parityTimeSign p := by cases p <;> rfl
theorem paritySpatialCurrentSign_eq_chargeConj_mul_space_mul_time (p : DiscreteParity) :
    paritySpatialCurrentSign p = chargeConjSign p * paritySpaceSign p * parityTimeSign p := by
  cases p <;> rfl
theorem chargeConjSign_sq (p : DiscreteParity) : chargeConjSign p ^ 2 = 1 := by cases p <;> rfl
theorem paritySpaceSign_sq (p : DiscreteParity) : paritySpaceSign p ^ 2 = 1 := by cases p <;> rfl
theorem parityPhiSign_sq (p : DiscreteParity) : parityPhiSign p ^ 2 = 1 := by cases p <;> rfl
theorem paritySpatialCurrentSign_sq (p : DiscreteParity) :
    paritySpatialCurrentSign p ^ 2 = 1 := by cases p <;> rfl

/-- Concrete spacetime KMS operator `(t, x) ↦ (-t, ε_x x)` for a parity option `p`. -/
noncomputable def parityKMSOp (d : ℕ) (p : DiscreteParity) : KMSDiscreteOp d :=
  timeReverseKMS d (paritySpaceSign p : ℝ) (by exact_mod_cast paritySpaceSign_sq p)
theorem parityKMSOp_def (d : ℕ) (p : DiscreteParity) : parityKMSOp d p =
    timeReverseKMS d (paritySpaceSign p : ℝ) (by exact_mod_cast paritySpaceSign_sq p) := by rfl
@[simp] theorem parityKMSOp_apply (d : ℕ) (p : DiscreteParity) (f : SmoothField d)
    (x : Spacetime d) : (parityKMSOp d p).toFun f x = f (-x.1, (paritySpaceSign p : ℝ) • x.2) := by
  rw [parityKMSOp_def, timeReverseKMS_apply]
theorem parityKMSOp_compScalar (d : ℕ) (p : DiscreteParity) (F : ℂ → ℂ)
    (hF : ContDiff ℝ ∞ F) (f : SmoothField d) :
    (parityKMSOp d p).toFun (SmoothField.compScalar F hF f) =
      SmoothField.compScalar F hF ((parityKMSOp d p).toFun f) := by
  rw [parityKMSOp_def]; exact timeReverseKMS_compScalar d _ _ F hF f

theorem timeReverseKMS_di (d : ℕ) (s : ℝ) (hs : s ^ 2 = 1) (i : Fin d) (f : SmoothField d) :
    di i ((timeReverseKMS d s hs).toFun f) = (s : ℂ) • (timeReverseKMS d s hs).toFun (di i f) := by
  ext x
  let L : Spacetime d →L[ℝ] Spacetime d :=
    (-ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin d))).prod
      (s • ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin d)))
  have hdiff : DifferentiableAt ℝ (f : Spacetime d → ℂ) (L x) :=
    (f.contDiff.differentiable (by simp)).differentiableAt
  have hLi : L (0, EuclideanSpace.single i 1) =
      s • ((0, EuclideanSpace.single i 1) : Spacetime d) := by ext <;> simp [L]
  have hLf : ⇑((timeReverseKMS d s hs).toFun f) = (f : Spacetime d → ℂ) ∘ L := rfl
  rw [SmoothField.toFun_eq_coe, SmoothField.toFun_eq_coe, di_apply, hLf,
    fderiv_comp x hdiff L.differentiableAt, SmoothField.smul_apply, timeReverseKMS_apply, di_apply]
  simp only [ContinuousLinearMap.comp_apply, L.fderiv, hLi, map_smul, Complex.real_smul]; rfl

theorem parityKMSOp_di (d : ℕ) (p : DiscreteParity) (i : Fin d) (f : SmoothField d) :
    di i ((parityKMSOp d p).toFun f) =
      (paritySpaceSign p : ℂ) • (parityKMSOp d p).toFun (di i f) := by
  rw [parityKMSOp_def]; exact timeReverseKMS_di d _ _ i f

private lemma dt_kmsDiscreteOp {d : ℕ} (θ : KMSDiscreteOp d) (f : SmoothField d) :
    dt (θ.toFun f) = -θ.toFun (dt f) := by rw [θ.map_dt, neg_neg]

/-- Discrete `Θ` parity transformation on `SKFields d` from `tab:CPT`. -/
noncomputable def parityTransformSK {d : ℕ} (p : DiscreteParity) (s : SKFields d) :
    SKFields d where
  phi := ⟨(parityPhiSign p : ℂ) • (parityKMSOp d p).toFun s.phi.r,
          (parityPhiSign p : ℂ) • (parityKMSOp d p).toFun s.phi.a⟩
  gaugeT := ⟨(chargeConjSign p : ℂ) • (parityKMSOp d p).toFun s.gaugeT.r,
             (chargeConjSign p : ℂ) • (parityKMSOp d p).toFun s.gaugeT.a⟩
  gaugeX i := ⟨(paritySpatialCurrentSign p : ℂ) • (parityKMSOp d p).toFun (s.gaugeX i).r,
               (paritySpatialCurrentSign p : ℂ) • (parityKMSOp d p).toFun (s.gaugeX i).a⟩
theorem parityTransformSK_def {d : ℕ} (p : DiscreteParity) (s : SKFields d) :
    parityTransformSK p s =
      { phi := ⟨(parityPhiSign p : ℂ) • (parityKMSOp d p).toFun s.phi.r,
                (parityPhiSign p : ℂ) • (parityKMSOp d p).toFun s.phi.a⟩
        gaugeT := ⟨(chargeConjSign p : ℂ) • (parityKMSOp d p).toFun s.gaugeT.r,
                   (chargeConjSign p : ℂ) • (parityKMSOp d p).toFun s.gaugeT.a⟩
        gaugeX := fun i ↦
          ⟨(paritySpatialCurrentSign p : ℂ) • (parityKMSOp d p).toFun (s.gaugeX i).r,
           (paritySpatialCurrentSign p : ℂ) • (parityKMSOp d p).toFun (s.gaugeX i).a⟩ } := by rfl

theorem fieldBt_parityTransformSK {d : ℕ} (p : DiscreteParity) (s : SKFields d) :
    fieldBt (parityTransformSK p s) =
      ⟨(chargeConjSign p : ℂ) • (parityKMSOp d p).toFun (fieldBt s).r,
       (chargeConjSign p : ℂ) • (parityKMSOp d p).toFun (fieldBt s).a⟩ := by
  refine RAFieldPair.ext ?_ ?_ <;> cases p <;>
    simp [fieldBt_r, fieldBt_a, parityTransformSK_def, dt_kmsDiscreteOp, parityPhiSign,
      chargeConjSign, smul_add]
theorem fieldBi_parityTransformSK {d : ℕ} (p : DiscreteParity) (s : SKFields d) (i : Fin d) :
    fieldBi (parityTransformSK p s) i =
      ⟨(paritySpatialCurrentSign p : ℂ) • (parityKMSOp d p).toFun (fieldBi s i).r,
       (paritySpatialCurrentSign p : ℂ) • (parityKMSOp d p).toFun (fieldBi s i).a⟩ := by
  refine RAFieldPair.ext ?_ ?_ <;> cases p <;>
    simp [fieldBi_r, fieldBi_a, parityTransformSK_def, parityKMSOp_di, parityPhiSign,
      paritySpaceSign, paritySpatialCurrentSign, smul_add]
theorem parityTransformSK_involutive {d : ℕ} (p : DiscreteParity) (s : SKFields d) :
    parityTransformSK p (parityTransformSK p s) = s := by
  have h (c : ℤ) (hc : c ^ 2 = 1) (f : SmoothField d) :
      (c : ℂ) • (parityKMSOp d p).toFun ((c : ℂ) • (parityKMSOp d p).toFun f) = f := by
    simp [smul_smul, show (c : ℂ) * c = 1 by exact_mod_cast (by simpa [sq] using hc)]
  exact SKFields.ext (RAFieldPair.ext (h _ (parityPhiSign_sq p) _) (h _ (parityPhiSign_sq p) _))
    (RAFieldPair.ext (h _ (chargeConjSign_sq p) _) (h _ (chargeConjSign_sq p) _))
    (funext fun i ↦ RAFieldPair.ext (h _ (paritySpatialCurrentSign_sq p) _)
      (h _ (paritySpatialCurrentSign_sq p) _))

/-! ### Classical SK Lagrangian (`eq (551–560)` and `eq (608–618)`) -/

/-- Classical ($\hbar \to 0$) SK Lagrangian density on `SKFields d` (`eq (551–560)`). -/
noncomputable def clLagrangian {d : ℕ} (tm : ThermoModel) (β : ℂ) (s : SKFields d) :
    SmoothField d :=
  (fieldBt s).a * tm.nField (fieldBt s).r -
    ∑ i : Fin d, tm.sigmaField (fieldBt s).r * (fieldBi s i).a * dt (fieldBi s i).r +
    (Complex.I / β) • ∑ i : Fin d, tm.sigmaField (fieldBt s).r * (fieldBi s i).a ^ 2
theorem clLagrangian_def {d : ℕ} (tm : ThermoModel) (β : ℂ) (s : SKFields d) :
    clLagrangian tm β s = (fieldBt s).a * tm.nField (fieldBt s).r -
      ∑ i : Fin d, tm.sigmaField (fieldBt s).r * (fieldBi s i).a * dt (fieldBi s i).r +
      (Complex.I / β) • ∑ i : Fin d, tm.sigmaField (fieldBt s).r * (fieldBi s i).a ^ 2 := by rfl

private def evalAt {d : ℕ} (x : Spacetime d) : SmoothField d →ₐ[ℂ] ℂ where
  toFun f := f x; map_one' := rfl; map_mul' _ _ := rfl
  map_zero' := rfl; map_add' _ _ := rfl; commutes' _ := rfl
theorem clLagrangian_apply {d : ℕ} (tm : ThermoModel) (β : ℂ) (s : SKFields d) (x : Spacetime d) :
    clLagrangian tm β s x = (fieldBt s).a x * tm.n ((fieldBt s).r x) -
      ∑ i : Fin d, tm.sigma ((fieldBt s).r x) * (fieldBi s i).a x * dt (fieldBi s i).r x +
      (Complex.I / β) * ∑ i : Fin d, tm.sigma ((fieldBt s).r x) * (fieldBi s i).a x ^ 2 := by
  change evalAt x (clLagrangian tm β s) = _; rw [clLagrangian_def]
  simp only [map_add, map_sub, map_mul, map_smul, map_sum, map_pow, smul_eq_mul]; rfl

/-- Background-gauged $U(1)$ invariance of `clLagrangian`. -/
theorem clLagrangian_u1Transform {d : ℕ} (tm : ThermoModel) (β : ℂ)
    (lam : RAFieldPair (SmoothField d)) (s : SKFields d) :
    clLagrangian tm β (u1Transform lam s) = clLagrangian tm β s := by
  rw [clLagrangian_def, clLagrangian_def, fieldBt_u1Transform]; simp_rw [fieldBi_u1Transform]
theorem dt_fieldBi_diagShift_of_dt_eq_zero {d : ℕ} {lam : SmoothField d} (hlam : dt lam = 0)
    (s : SKFields d) (i : Fin d) :
    dt (fieldBi (diagShiftTransform lam s) i).r = dt (fieldBi s i).r := by
  rw [fieldBi_diagShift, map_add, dt_di, hlam, map_zero, add_zero]
/-- Diagonal time-independent shift invariance ($\partial_t \lambda = 0$) of `clLagrangian`. -/
theorem clLagrangian_diagShift_of_dt_eq_zero {d : ℕ} (tm : ThermoModel) (β : ℂ)
    {lam : SmoothField d} (hlam : dt lam = 0) (s : SKFields d) :
    clLagrangian tm β (diagShiftTransform lam s) = clLagrangian tm β s := by
  rw [clLagrangian_def, clLagrangian_def, fieldBt_diagShift_of_dt_eq_zero hlam]
  simp_rw [dt_fieldBi_diagShift_of_dt_eq_zero hlam,
    fun i ↦ show (fieldBi (diagShiftTransform lam s) i).a = (fieldBi s i).a by
      rw [fieldBi_diagShift]]
/-- Electric-field form of `clLagrangian` in $\mu = B_{rt}$ and $E_i$ (`eq (608–618)`). -/
theorem clLagrangian_eq_electricField {d : ℕ} (tm : ThermoModel) (β : ℂ) (s : SKFields d) :
    clLagrangian tm β s = (fieldBt s).a * tm.nField (fieldBt s).r -
      ∑ i : Fin d,
        tm.sigmaField (fieldBt s).r * (fieldBi s i).a * (di i (fieldBt s).r - electricField s i) +
      (Complex.I / β) • ∑ i : Fin d, tm.sigmaField (fieldBt s).r * (fieldBi s i).a ^ 2 := by
  rw [clLagrangian_def]; simp_rw [di_fieldBt_sub_electricField]

/-! ### Three SK unitarity constraints (`eq (425–430)` and `eq (562–566)`) -/

/-- Zero out all noise (`a`-type) components of `SKFields d`. -/
def zeroNoiseSK {d : ℕ} (s : SKFields d) : SKFields d where
  phi := ⟨s.phi.r, 0⟩; gaugeT := ⟨s.gaugeT.r, 0⟩; gaugeX i := ⟨(s.gaugeX i).r, 0⟩
/-- Negate all noise (`a`-type) components of `SKFields d`. -/
def negNoiseSK {d : ℕ} (s : SKFields d) : SKFields d where
  phi := ⟨s.phi.r, -s.phi.a⟩; gaugeT := ⟨s.gaugeT.r, -s.gaugeT.a⟩
  gaugeX i := ⟨(s.gaugeX i).r, -(s.gaugeX i).a⟩
theorem zeroNoiseSK_def {d : ℕ} (s : SKFields d) : zeroNoiseSK s =
    { phi := ⟨s.phi.r, 0⟩, gaugeT := ⟨s.gaugeT.r, 0⟩, gaugeX := fun i ↦ ⟨(s.gaugeX i).r, 0⟩ } := by
  rfl
theorem negNoiseSK_def {d : ℕ} (s : SKFields d) : negNoiseSK s =
    ⟨⟨s.phi.r, -s.phi.a⟩, ⟨s.gaugeT.r, -s.gaugeT.a⟩, fun i ↦ ⟨(s.gaugeX i).r, -(s.gaugeX i).a⟩⟩ :=
  by rfl
@[simp] theorem fieldBt_zeroNoiseSK {d : ℕ} (s : SKFields d) :
    fieldBt (zeroNoiseSK s) = ⟨(fieldBt s).r, 0⟩ := by
  refine RAFieldPair.ext ?_ ?_ <;> simp [fieldBt_r, fieldBt_a, zeroNoiseSK_def]
@[simp] theorem fieldBi_zeroNoiseSK {d : ℕ} (s : SKFields d) (i : Fin d) :
    fieldBi (zeroNoiseSK s) i = ⟨(fieldBi s i).r, 0⟩ := by
  refine RAFieldPair.ext ?_ ?_ <;> simp [fieldBi_r, fieldBi_a, zeroNoiseSK_def]
@[simp] theorem fieldBt_negNoiseSK {d : ℕ} (s : SKFields d) :
    fieldBt (negNoiseSK s) = ⟨(fieldBt s).r, -(fieldBt s).a⟩ := by
  refine RAFieldPair.ext (by simp [fieldBt_r, negNoiseSK_def]) ?_
  simp only [fieldBt_a, negNoiseSK_def, map_neg]; abel
@[simp] theorem fieldBi_negNoiseSK {d : ℕ} (s : SKFields d) (i : Fin d) :
    fieldBi (negNoiseSK s) i = ⟨(fieldBi s i).r, -(fieldBi s i).a⟩ := by
  refine RAFieldPair.ext (by simp [fieldBi_r, negNoiseSK_def]) ?_
  simp only [fieldBi_a, negNoiseSK_def, map_neg]; abel

/-- SK unitarity constraint 1 (`eq (425)`): vanishing at $B_a = 0$. -/
theorem clLagrangian_eq_zero_of_ba_zero {d : ℕ} (tm : ThermoModel) (β : ℂ) {s : SKFields d}
    (hbt : (fieldBt s).a = 0) (hbi : ∀ i : Fin d, (fieldBi s i).a = 0) :
    clLagrangian tm β s = 0 := by
  rw [clLagrangian_def, hbt, zero_mul, zero_sub]; simp_rw [hbi]; simp
/-- SK unitarity constraint 1 (`eq (425)`): vanishing at $\varphi_a = 0, A_a = 0$. -/
theorem clLagrangian_eq_zero_of_a_zero {d : ℕ} (tm : ThermoModel) (β : ℂ) {s : SKFields d}
    (hφa : s.phi.a = 0) (hAt : s.gaugeT.a = 0) (hAx : ∀ i : Fin d, (s.gaugeX i).a = 0) :
    clLagrangian tm β s = 0 :=
  clLagrangian_eq_zero_of_ba_zero tm β
    (by simp [fieldBt_a, hφa, hAt]) (fun i ↦ by simp [fieldBi_a, hφa, hAx i])
/-- SK unitarity constraint 1 (`eq (425)`): vanishing on `zeroNoiseSK s`. -/
theorem clLagrangian_zeroNoiseSK {d : ℕ} (tm : ThermoModel) (β : ℂ) (s : SKFields d) :
    clLagrangian tm β (zeroNoiseSK s) = 0 :=
  clLagrangian_eq_zero_of_ba_zero tm β (by simp) (fun _ ↦ by simp)

private lemma conj_eq_self {z : ℂ} (hz : z.im = 0) : starRingEnd ℂ z = z :=
  Complex.ext rfl (by simp [hz])
private lemma mul_im_zero {a b : ℂ} (ha : a.im = 0) (hb : b.im = 0) : (a * b).im = 0 := by
  simp [Complex.mul_im, ha, hb]
private lemma compScalar_im_zero {d : ℕ} {F : ℂ → ℂ} (hF : ContDiff ℝ ∞ F)
    (hFr : ∀ μ : ℝ, (F μ).im = 0) {f : SmoothField d} (hf : IsRealField f) (x : Spacetime d) :
    (F (f x)).im = 0 := by
  have h := isRealField_compScalar hF hFr hf x; rwa [SmoothField.compScalar_apply] at h

/-- SK unitarity constraint 2 (`eq (426–427)`): $S_{\mathrm{cl}}[B_r, -B_a] =
-S_{\mathrm{cl}}^*[B_r, B_a]$ on real fields and real nonzero $\beta$. -/
theorem clLagrangian_negNoiseSK {d : ℕ} (tm : ThermoModel) {β : ℂ} (hβ_im : β.im = 0)
    (hβ_re : β.re ≠ 0) {s : SKFields d} (hs : IsRealSK s) (x : Spacetime d) :
    clLagrangian tm β (negNoiseSK s) x = -star (clLagrangian tm β s x) := by
  have hBt := isRealRA_fieldBt hs; have hBi := isRealRA_fieldBi hs
  have hβ_ne : (β.re : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ_re
  have hIβ : -(starRingEnd ℂ (Complex.I / β)) = Complex.I / β := by
    rw [show β = (β.re : ℂ) from Complex.ext rfl hβ_im, map_div₀, Complex.conj_I,
      Complex.conj_ofReal]
    apply mul_right_cancel₀ hβ_ne
    rw [neg_mul, div_mul_cancel₀ _ hβ_ne, div_mul_cancel₀ _ hβ_ne, neg_neg]
  rw [clLagrangian_apply, clLagrangian_apply]
  simp only [fieldBt_negNoiseSK, fieldBi_negNoiseSK, SmoothField.neg_apply, neg_sq,
    Complex.star_def, map_add, map_sub, map_mul, map_pow, map_sum, mul_neg, neg_mul,
    conj_eq_self (compScalar_im_zero tm.n_smooth tm.n_real hBt.1 x),
    conj_eq_self (compScalar_im_zero tm.sigma_smooth tm.sigma_real hBt.1 x),
    conj_eq_self (hBt.2 x), fun i ↦ conj_eq_self ((hBi i).2 x),
    fun i ↦ conj_eq_self (isRealField_dt (hBi i).1 x),
    neg_add, neg_sub, ← neg_mul (starRingEnd ℂ (Complex.I / β)), hIβ]
  rw [Finset.sum_neg_distrib]; ring

/-- Exact formula for $\Im\,\mathcal{L}_{\mathrm{cl}}$ on real fields and real nonzero $\beta$. -/
theorem clLagrangian_im_of_isReal {d : ℕ} (tm : ThermoModel) {β : ℂ} (hβ_im : β.im = 0)
    (hβ_re : β.re ≠ 0) {s : SKFields d} (hs : IsRealSK s) (x : Spacetime d) :
    (clLagrangian tm β s x).im =
      (β.re)⁻¹ * ∑ i : Fin d, (tm.sigma ((fieldBt s).r x)).re * ((fieldBi s i).a x).re ^ 2 := by
  have hBt := isRealRA_fieldBt hs; have hBi := isRealRA_fieldBi hs
  have hcoe {z : ℂ} (hz : z.im = 0) : z = (z.re : ℂ) := Complex.ext rfl hz
  have hσ_im := compScalar_im_zero tm.sigma_smooth tm.sigma_real hBt.1 x
  have h1 : ((fieldBt s).a x * tm.n ((fieldBt s).r x)).im = 0 :=
    mul_im_zero (hBt.2 x) (compScalar_im_zero tm.n_smooth tm.n_real hBt.1 x)
  have h2 : (∑ i : Fin d,
      tm.sigma ((fieldBt s).r x) * (fieldBi s i).a x * dt (fieldBi s i).r x).im = 0 := by
    rw [Complex.im_sum]; exact Finset.sum_eq_zero fun i _ ↦
      mul_im_zero (mul_im_zero hσ_im ((hBi i).2 x)) (isRealField_dt (hBi i).1 x)
  have hS : ∑ i : Fin d, tm.sigma ((fieldBt s).r x) * (fieldBi s i).a x ^ 2 =
      ((∑ i : Fin d, (tm.sigma ((fieldBt s).r x)).re * ((fieldBi s i).a x).re ^ 2 : ℝ) : ℂ) := by
    push_cast; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hcoe hσ_im, hcoe ((hBi i).2 x)]; rfl
  have hβ_ne : (β.re : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ_re
  have hmul : Complex.I / (β.re : ℂ) *
      ((∑ i : Fin d, (tm.sigma ((fieldBt s).r x)).re * ((fieldBi s i).a x).re ^ 2 : ℝ) : ℂ) =
      (((β.re)⁻¹ *
        ∑ i : Fin d, (tm.sigma ((fieldBt s).r x)).re * ((fieldBi s i).a x).re ^ 2 : ℝ) : ℂ) *
        Complex.I := by
    apply mul_right_cancel₀ hβ_ne
    rw [Complex.ofReal_mul, Complex.ofReal_inv]
    calc (Complex.I / (β.re : ℂ) *
          ((∑ i : Fin d, (tm.sigma ((fieldBt s).r x)).re *
            ((fieldBi s i).a x).re ^ 2 : ℝ) : ℂ)) * (β.re : ℂ)
        = (Complex.I / (β.re : ℂ) * (β.re : ℂ)) *
            ((∑ i : Fin d, (tm.sigma ((fieldBt s).r x)).re *
              ((fieldBi s i).a x).re ^ 2 : ℝ) : ℂ) := by ring
      _ = Complex.I * ((∑ i : Fin d, (tm.sigma ((fieldBt s).r x)).re *
            ((fieldBi s i).a x).re ^ 2 : ℝ) : ℂ) := by rw [div_mul_cancel₀ _ hβ_ne]
      _ = ((β.re : ℂ)⁻¹ * (β.re : ℂ)) * Complex.I *
            ((∑ i : Fin d, (tm.sigma ((fieldBt s).r x)).re *
              ((fieldBi s i).a x).re ^ 2 : ℝ) : ℂ) := by rw [inv_mul_cancel₀ hβ_ne, one_mul]
      _ = (((β.re : ℂ)⁻¹ * ((∑ i : Fin d, (tm.sigma ((fieldBt s).r x)).re *
            ((fieldBi s i).a x).re ^ 2 : ℝ) : ℂ)) * Complex.I) * (β.re : ℂ) := by ring
  rw [clLagrangian_apply, Complex.add_im, Complex.sub_im, h1, h2, sub_zero, zero_add, hcoe hβ_im,
    hS, hmul]
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_one, mul_zero, add_zero]

/-- SK unitarity constraint 3 (`eq (428)`, `eq (564)`): $\Im\,\mathcal{L}_{\mathrm{cl}} \ge 0$
when $\beta > 0$ and $\sigma(\mu) \ge 0$ on real fields. -/
theorem clLagrangian_im_nonneg {d : ℕ} (tm : ThermoModel) {β : ℂ} (hβ_im : β.im = 0)
    (hβ_pos : 0 < β.re) {s : SKFields d} (hs : IsRealSK s) (x : Spacetime d)
    (hσ : 0 ≤ (tm.sigma ((fieldBt s).r x)).re) : 0 ≤ (clLagrangian tm β s x).im := by
  rw [clLagrangian_im_of_isReal tm hβ_im hβ_pos.ne' hs x]
  exact mul_nonneg (inv_nonneg.mpr hβ_pos.le)
    (Finset.sum_nonneg fun i _ ↦ mul_nonneg hσ (sq_nonneg _))

/-- Converse of SK unitarity constraint 3 (`eq (564)`):
non-negativity of $\Im\,\mathcal{L}_{\mathrm{cl}}$ forces $\sigma(\mu) \ge 0$. -/
theorem sigma_nonneg_of_clLagrangian_im_nonneg {d : ℕ} (i₀ : Fin d) (tm : ThermoModel)
    {β : ℂ} (hβ_im : β.im = 0) (hβ_pos : 0 < β.re)
    (him : ∀ s : SKFields d, IsRealSK s → ∀ x : Spacetime d, 0 ≤ (clLagrangian tm β s x).im)
    (μ : ℝ) : 0 ≤ (tm.sigma (μ : ℂ)).re := by
  let s : SKFields d :=
    { phi := ⟨0, 0⟩, gaugeT := ⟨⟨fun _ ↦ (μ : ℂ), contDiff_const⟩, 0⟩, gaugeX := fun _ ↦ ⟨0, 1⟩ }
  have hs : IsRealSK s := ⟨⟨isRealField_zero, isRealField_zero⟩,
    ⟨fun _ ↦ Complex.ofReal_im μ, isRealField_zero⟩, fun _ ↦ ⟨isRealField_zero, fun _ ↦ rfl⟩⟩
  have hval := him s hs 0
  have hbi0 (i : Fin d) : ((fieldBi s i).a 0).re = 1 := by simp [fieldBi_a, s]
  rw [clLagrangian_im_of_isReal tm hβ_im hβ_pos.ne' hs 0,
    show (fieldBt s).r 0 = (μ : ℂ) by simp [fieldBt_r, s]] at hval
  simp_rw [hbi0, one_pow, mul_one, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc]
    at hval
  exact (mul_nonneg_iff_right_nonneg_of_pos
    (mul_pos (inv_pos.mpr hβ_pos) (Nat.cast_pos.mpr i₀.pos))).mp hval

/-! ### Classical KMS invariance (`eq (569–605)`) -/

/-- Classical ($\hbar \to 0$) KMS transformation on a single $(r, a)$ pair with parity sign `ε`. -/
noncomputable def classicalKMSPair {d : ℕ} (θ : KMSDiscreteOp d) (ε β : ℂ)
    (q : RAFieldPair (SmoothField d)) : RAFieldPair (SmoothField d) where
  r := ε • θ.toFun q.r; a := ε • θ.toFun (q.a + (Complex.I * β) • dt q.r)
theorem classicalKMSPair_def {d : ℕ} (θ : KMSDiscreteOp d) (ε β : ℂ)
    (q : RAFieldPair (SmoothField d)) : classicalKMSPair θ ε β q =
      ⟨ε • θ.toFun q.r, ε • θ.toFun (q.a + (Complex.I * β) • dt q.r)⟩ := by rfl
@[simp] theorem classicalKMSPair_r {d : ℕ} (θ : KMSDiscreteOp d) (ε β : ℂ)
    (q : RAFieldPair (SmoothField d)) : (classicalKMSPair θ ε β q).r = ε • θ.toFun q.r := by rfl
@[simp] theorem classicalKMSPair_a {d : ℕ} (θ : KMSDiscreteOp d) (ε β : ℂ)
    (q : RAFieldPair (SmoothField d)) :
    (classicalKMSPair θ ε β q).a = ε • θ.toFun (q.a + (Complex.I * β) • dt q.r) := by rfl

theorem classicalKMSPair_one_eq_coeff_zero {d : ℕ} (θ : KMSDiscreteOp d) (β : ℂ)
    (q : RAFieldPair (SmoothField d)) : classicalKMSPair θ 1 β q =
      ⟨PowerSeries.coeff 0 (kmsFormalR θ β ⟨liftField q.r, liftField q.a⟩),
       PowerSeries.coeff 0 (kmsFormalA θ β ⟨liftField q.r, liftField q.a⟩)⟩ := by
  rw [classicalKMSPair_def, kmsFormalR_coeff_zero, kmsFormalA_coeff_zero, one_smul, one_smul]

theorem classicalKMSPair_involutive {d : ℕ} (θ : KMSDiscreteOp d) {ε : ℂ} (hε : ε ^ 2 = 1)
    (β : ℂ) (q : RAFieldPair (SmoothField d)) :
    classicalKMSPair θ ε β (classicalKMSPair θ ε β q) = q := by
  have hε2 : ε * ε = 1 := by linear_combination hε
  refine RAFieldPair.ext (by simp [smul_smul, hε2]) ?_
  simp only [classicalKMSPair_a, classicalKMSPair_r, dt_kmsDiscreteOp, KMSDiscreteOp.map_add,
    KMSDiscreteOp.map_neg, KMSDiscreteOp.map_smul, KMSDiscreteOp.involutive, map_smul, smul_add,
    smul_neg, smul_smul]
  rw [hε2, one_smul, ← mul_assoc, hε2, one_mul,
    show ε * (Complex.I * β * ε) = Complex.I * β by linear_combination (Complex.I * β) * hε2]
  abel

/-- Classical KMS transformation on `SKFields d` under discrete parity `p`. -/
noncomputable def classicalKMSSK {d : ℕ} (p : DiscreteParity) (β : ℂ) (s : SKFields d) :
    SKFields d where
  phi := classicalKMSPair (parityKMSOp d p) (parityPhiSign p : ℂ) β s.phi
  gaugeT := classicalKMSPair (parityKMSOp d p) (chargeConjSign p : ℂ) β s.gaugeT
  gaugeX i := classicalKMSPair (parityKMSOp d p) (paritySpatialCurrentSign p : ℂ) β (s.gaugeX i)
theorem classicalKMSSK_def {d : ℕ} (p : DiscreteParity) (β : ℂ) (s : SKFields d) :
    classicalKMSSK p β s =
      { phi := classicalKMSPair (parityKMSOp d p) (parityPhiSign p : ℂ) β s.phi
        gaugeT := classicalKMSPair (parityKMSOp d p) (chargeConjSign p : ℂ) β s.gaugeT
        gaugeX := fun i ↦
          classicalKMSPair (parityKMSOp d p) (paritySpatialCurrentSign p : ℂ) β (s.gaugeX i) } := by
  rfl

theorem classicalKMSSK_involutive {d : ℕ} (p : DiscreteParity) (β : ℂ) (s : SKFields d) :
    classicalKMSSK p β (classicalKMSSK p β s) = s :=
  SKFields.ext
    (classicalKMSPair_involutive _ (by exact_mod_cast parityPhiSign_sq p) β s.phi)
    (classicalKMSPair_involutive _ (by exact_mod_cast chargeConjSign_sq p) β s.gaugeT)
    (funext fun i ↦ classicalKMSPair_involutive _
      (by exact_mod_cast paritySpatialCurrentSign_sq p) β (s.gaugeX i))
theorem fieldBt_classicalKMSSK {d : ℕ} (p : DiscreteParity) (β : ℂ) (s : SKFields d) :
    fieldBt (classicalKMSSK p β s) =
      classicalKMSPair (parityKMSOp d p) (chargeConjSign p : ℂ) β (fieldBt s) := by
  refine RAFieldPair.ext ?_ ?_ <;> cases p <;>
    simp [fieldBt_r, fieldBt_a, classicalKMSSK_def, dt_kmsDiscreteOp, parityPhiSign,
      chargeConjSign, smul_add] <;> abel
theorem fieldBi_classicalKMSSK {d : ℕ} (p : DiscreteParity) (β : ℂ) (s : SKFields d) (i : Fin d) :
    fieldBi (classicalKMSSK p β s) i =
      classicalKMSPair (parityKMSOp d p) (paritySpatialCurrentSign p : ℂ) β (fieldBi s i) := by
  refine RAFieldPair.ext ?_ ?_ <;> cases p <;>
    simp [fieldBi_r, fieldBi_a, classicalKMSSK_def, parityKMSOp_di, dt_di, parityPhiSign,
      paritySpaceSign, paritySpatialCurrentSign, smul_add] <;> abel

/-- Classical KMS transformation of the thermodynamic density term (`eq (578)` exact). -/
theorem clDensityTerm_kms {d : ℕ} (tm : ThermoModel) (θ : KMSDiscreteOp d)
    (hθ : ∀ (F : ℂ → ℂ) (hF : ContDiff ℝ ∞ F) (f : SmoothField d),
      θ.toFun (SmoothField.compScalar F hF f) = SmoothField.compScalar F hF (θ.toFun f))
    {εC : ℂ} (hn_sym : ∀ z : ℂ, εC * tm.n (εC * z) = tm.n z)
    (β : ℂ) (Bt : RAFieldPair (SmoothField d)) :
    (classicalKMSPair θ εC β Bt).a * tm.nField (classicalKMSPair θ εC β Bt).r =
      θ.toFun (Bt.a * tm.nField Bt.r) - dt ((Complex.I * β) • θ.toFun (tm.pField Bt.r)) := by
  have hcomp_n : εC • tm.nField (εC • θ.toFun Bt.r) = θ.toFun (tm.nField Bt.r) := by
    rw [ThermoModel.nField_def, ThermoModel.nField_def, hθ tm.n tm.n_smooth Bt.r]
    ext x; simp [hn_sym (θ.toFun Bt.r x)]
  calc (classicalKMSPair θ εC β Bt).a * tm.nField (classicalKMSPair θ εC β Bt).r
      = θ.toFun (Bt.a + (Complex.I * β) • dt Bt.r) * (εC • tm.nField (εC • θ.toFun Bt.r)) := by
        rw [classicalKMSPair_a, classicalKMSPair_r, smul_mul_assoc, mul_smul_comm]
    _ = θ.toFun (Bt.a * tm.nField Bt.r) +
          (Complex.I * β) • θ.toFun (tm.nField Bt.r * dt Bt.r) := by
        rw [hcomp_n, ← θ.map_mul', add_mul, θ.map_add', smul_mul_assoc, θ.map_smul',
          mul_comm (dt Bt.r) (tm.nField Bt.r)]
    _ = _ := by rw [← dt_pField tm Bt.r, θ.map_dt', smul_neg, ← map_smul dt, sub_eq_add_neg]

private lemma θ_map_sum {d : ℕ} (θ : KMSDiscreteOp d) (g : Fin d → SmoothField d) :
    θ.toFun (∑ i, g i) = ∑ i, θ.toFun (g i) := map_sum θ.toAlgHom g Finset.univ

/-- Full conductivity sector under classical KMS (`eq (584–604)` exact). -/
theorem clCondTerm_kms {d : ℕ} (tm : ThermoModel) (θ : KMSDiscreteOp d)
    (hθ : ∀ (F : ℂ → ℂ) (hF : ContDiff ℝ ∞ F) (f : SmoothField d),
      θ.toFun (SmoothField.compScalar F hF f) = SmoothField.compScalar F hF (θ.toFun f))
    {εC εBi : ℂ} (hεBi : εBi ^ 2 = 1) (hσ_sym : ∀ z : ℂ, tm.sigma (εC * z) = tm.sigma z)
    {β : ℂ} (hβ : β ≠ 0) (Bt : RAFieldPair (SmoothField d))
    (Bi : Fin d → RAFieldPair (SmoothField d)) :
    -(∑ i : Fin d, tm.sigmaField (classicalKMSPair θ εC β Bt).r *
          (classicalKMSPair θ εBi β (Bi i)).a * dt (classicalKMSPair θ εBi β (Bi i)).r) +
        (Complex.I / β) • ∑ i : Fin d,
          tm.sigmaField (classicalKMSPair θ εC β Bt).r * (classicalKMSPair θ εBi β (Bi i)).a ^ 2 =
      θ.toFun (-(∑ i : Fin d, tm.sigmaField Bt.r * (Bi i).a * dt (Bi i).r) +
        (Complex.I / β) • ∑ i : Fin d, tm.sigmaField Bt.r * (Bi i).a ^ 2) := by
  have hσ_eq : tm.sigmaField (εC • θ.toFun Bt.r) = θ.toFun (tm.sigmaField Bt.r) := by
    rw [ThermoModel.sigmaField_def, ThermoModel.sigmaField_def, hθ tm.sigma tm.sigma_smooth Bt.r]
    ext x; simp [hσ_sym (θ.toFun Bt.r x)]
  have hI3 : (Complex.I : ℂ) ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
  have hterm (i : Fin d) :
      -(θ.toFun (tm.sigmaField Bt.r) * (εBi • θ.toFun ((Bi i).a + (Complex.I * β) • dt (Bi i).r))
          * -(εBi • θ.toFun (dt (Bi i).r))) +
        (Complex.I / β) • (θ.toFun (tm.sigmaField Bt.r) *
          (εBi • θ.toFun ((Bi i).a + (Complex.I * β) • dt (Bi i).r)) ^ 2) =
      θ.toFun (-(tm.sigmaField Bt.r * (Bi i).a * dt (Bi i).r) +
        (Complex.I / β) • (tm.sigmaField Bt.r * (Bi i).a ^ 2)) := by
    simp only [KMSDiscreteOp.map_add, KMSDiscreteOp.map_neg, KMSDiscreteOp.map_smul,
      θ.map_mul', sq]
    ext x
    simp only [SmoothField.toFun_eq_coe, SmoothField.add_apply, SmoothField.neg_apply,
      SmoothField.mul_apply, SmoothField.smul_apply]
    field_simp; ring_nf; simp only [hεBi, Complex.I_sq, hI3]; ring
  simp only [classicalKMSPair_r, classicalKMSPair_a, hσ_eq, map_smul, dt_kmsDiscreteOp, smul_neg]
  rw [← Finset.sum_neg_distrib, Finset.smul_sum, ← Finset.sum_add_distrib,
    Finset.sum_congr rfl fun i _ ↦ hterm i, ← θ_map_sum, Finset.sum_add_distrib,
    Finset.sum_neg_distrib, ← Finset.smul_sum, θ.map_add', θ.map_neg, θ.map_smul']

private lemma clLagrangian_kms_aux {d : ℕ} (tm : ThermoModel) (p : DiscreteParity) {β : ℂ}
    (hβ : β ≠ 0) (s : SKFields d)
    (hn : ∀ z : ℂ, (chargeConjSign p : ℂ) * tm.n ((chargeConjSign p : ℂ) * z) = tm.n z)
    (hσ : ∀ z : ℂ, tm.sigma ((chargeConjSign p : ℂ) * z) = tm.sigma z) :
    clLagrangian tm β (classicalKMSSK p β s) =
      (parityKMSOp d p).toFun (clLagrangian tm β s) -
        dt ((Complex.I * β) • (parityKMSOp d p).toFun (tm.pField (fieldBt s).r)) := by
  have hεBi : ((paritySpatialCurrentSign p : ℂ)) ^ 2 = 1 := by
    exact_mod_cast paritySpatialCurrentSign_sq p
  rw [clLagrangian_def, clLagrangian_def, fieldBt_classicalKMSSK]
  simp_rw [fieldBi_classicalKMSSK]
  rw [sub_eq_add_neg, add_assoc,
    clDensityTerm_kms tm (parityKMSOp d p) (parityKMSOp_compScalar d p) hn β (fieldBt s),
    clCondTerm_kms tm (parityKMSOp d p) (parityKMSOp_compScalar d p) hεBi hσ hβ (fieldBt s)
      (fieldBi s),
    sub_eq_add_neg, add_assoc, add_comm (-dt _), ← add_assoc, ← (parityKMSOp d p).map_add',
    ← add_assoc, ← sub_eq_add_neg, ← sub_eq_add_neg]

/-- Classical KMS invariance of `clLagrangian` under `T` and `PT` (`ε_C = 1`). -/
theorem clLagrangian_classicalKMSSK_of_T_or_PT {d : ℕ} (tm : ThermoModel)
    {p : DiscreteParity} (hp : p = .T ∨ p = .PT) {β : ℂ} (hβ : β ≠ 0) (s : SKFields d) :
    clLagrangian tm β (classicalKMSSK p β s) =
      (parityKMSOp d p).toFun (clLagrangian tm β s) -
        dt ((Complex.I * β) • (parityKMSOp d p).toFun (tm.pField (fieldBt s).r)) := by
  have hcc : (chargeConjSign p : ℂ) = 1 := by rcases hp with rfl | rfl <;> simp [chargeConjSign]
  exact clLagrangian_kms_aux tm p hβ s (fun z ↦ by simp [hcc]) (fun z ↦ by simp [hcc])

/-- Classical KMS invariance of `clLagrangian` under `CT` and `CPT` (`ε_C = -1`). -/
theorem clLagrangian_classicalKMSSK_of_isCTInvariant {d : ℕ} {tm : ThermoModel}
    (htm : IsCTInvariant tm) (p : DiscreteParity) {β : ℂ} (hβ : β ≠ 0) (s : SKFields d) :
    clLagrangian tm β (classicalKMSSK p β s) =
      (parityKMSOp d p).toFun (clLagrangian tm β s) -
        dt ((Complex.I * β) • (parityKMSOp d p).toFun (tm.pField (fieldBt s).r)) :=
  clLagrangian_kms_aux tm p hβ s
    (fun z ↦ by cases p <;> simp [chargeConjSign, htm.1 z])
    (fun z ↦ by cases p <;> simp [chargeConjSign, htm.2 z])

/-- Total-time-derivative boundary term vanishes under spacetime integration (`main.tex:581`). -/
theorem integral_kms_boundary_eq_zero {d : ℕ} (β : ℂ) (g : SchwartzMap (Spacetime d) ℂ) :
    ∫ x : Spacetime d, dt ((Complex.I * β) • SmoothField.ofSchwartz g) x = 0 := by
  rw [show (Complex.I * β) • SmoothField.ofSchwartz g =
    SmoothField.ofSchwartz ((Complex.I * β) • g) by ext x; simp]
  exact integral_dt_schwartz ((Complex.I * β) • g)

/-! ### Classical equations of motion (`eq (435–443)`) and equilibrium solution -/

/-- Classical charge density current $J^t = n(\mu)$ (`eq (442)`). -/
noncomputable def classicalJt (tm : ThermoModel) {d : ℕ} (s : SKFields d) : SmoothField d :=
  tm.nField (fieldBt s).r
/-- Classical spatial diffusive current $J^i = -\sigma(\mu)(\partial_i \mu - E_i)$ (`eq (442)`). -/
noncomputable def classicalJi (tm : ThermoModel) {d : ℕ} (s : SKFields d) (i : Fin d) :
    SmoothField d :=
  -(tm.sigmaField (fieldBt s).r * (di i (fieldBt s).r - electricField s i))
/-- Linear-in-noise part of the classical SK Lagrangian: $B_{at} J^t + B_{ai} J^i$. -/
noncomputable def clLagrangianLinear {d : ℕ} (tm : ThermoModel) (s : SKFields d) :
    SmoothField d :=
  (fieldBt s).a * classicalJt tm s + ∑ i : Fin d, (fieldBi s i).a * classicalJi tm s i
theorem classicalJt_def (tm : ThermoModel) {d : ℕ} (s : SKFields d) :
    classicalJt tm s = tm.nField (fieldBt s).r := by rfl
theorem classicalJi_def (tm : ThermoModel) {d : ℕ} (s : SKFields d) (i : Fin d) :
    classicalJi tm s i =
      -(tm.sigmaField (fieldBt s).r * (di i (fieldBt s).r - electricField s i)) := by rfl
theorem clLagrangianLinear_def {d : ℕ} (tm : ThermoModel) (s : SKFields d) :
    clLagrangianLinear tm s =
      (fieldBt s).a * classicalJt tm s + ∑ i : Fin d, (fieldBi s i).a * classicalJi tm s i := by
  rfl

theorem classicalJi_eq_neg_sigma_mul_dt {d : ℕ} (tm : ThermoModel) (s : SKFields d) (i : Fin d) :
    classicalJi tm s i = -(tm.sigmaField (fieldBt s).r * dt (fieldBi s i).r) := by
  rw [classicalJi_def, di_fieldBt_sub_electricField]

theorem clLagrangian_eq_linear_add_noiseSq {d : ℕ} (tm : ThermoModel) (β : ℂ) (s : SKFields d) :
    clLagrangian tm β s = clLagrangianLinear tm s +
      (Complex.I / β) • ∑ i : Fin d, tm.sigmaField (fieldBt s).r * (fieldBi s i).a ^ 2 := by
  rw [clLagrangian_def, clLagrangianLinear_def, classicalJt_def]
  simp_rw [classicalJi_eq_neg_sigma_mul_dt]
  rw [show ∑ i : Fin d, (fieldBi s i).a * -(tm.sigmaField (fieldBt s).r * dt (fieldBi s i).r) =
      -(∑ i : Fin d, tm.sigmaField (fieldBt s).r * (fieldBi s i).a * dt (fieldBi s i).r) from by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring,
    ← sub_eq_add_neg]

/-- Setting $A_{at} = 0, A_{ai} = 0$ isolates
$\partial_t\varphi_a J^t + \partial_i\varphi_a J^i$. -/
theorem clLagrangianLinear_eq_of_gaugeA_zero {d : ℕ} (tm : ThermoModel) {s : SKFields d}
    (hat : s.gaugeT.a = 0) (hai : ∀ i : Fin d, (s.gaugeX i).a = 0) :
    clLagrangianLinear tm s =
      dt s.phi.a * classicalJt tm s + ∑ i : Fin d, di i s.phi.a * classicalJi tm s i := by
  rw [clLagrangianLinear_def]
  simp_rw [show (fieldBt s).a = dt s.phi.a by simp [fieldBt_a, hat],
    fun i ↦ show (fieldBi s i).a = di i s.phi.a by simp [fieldBi_a, hai i]]

/-- EOM integration-by-parts identity (`eq (435–443)`). -/
theorem clLagrangian_eom_identity {d : ℕ} (tm : ThermoModel) (s : SKFields d) :
    dt s.phi.a * classicalJt tm s + ∑ i : Fin d, di i s.phi.a * classicalJi tm s i =
      dt (s.phi.a * classicalJt tm s) + ∑ i : Fin d, di i (s.phi.a * classicalJi tm s i) -
        s.phi.a * (dt (classicalJt tm s) + ∑ i : Fin d, di i (classicalJi tm s i)) := by
  have h1 := dt_mul s.phi.a (classicalJt tm s)
  have h2 : ∑ i : Fin d, di i (s.phi.a * classicalJi tm s i) =
      ∑ i : Fin d, di i s.phi.a * classicalJi tm s i +
        s.phi.a * ∑ i : Fin d, di i (classicalJi tm s i) := by
    simp_rw [di_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [h1, h2]; ring

/-- Equilibrium configuration $\varphi_r = \mu_0 t$, $\varphi_a = 0$, $A = 0$. -/
noncomputable def eqSKFields (d : ℕ) (μ₀ : ℂ) : SKFields d where
  phi := ⟨⟨fun p ↦ μ₀ * (p.1 : ℂ),
    contDiff_const.mul (Complex.ofRealCLM.comp
      (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin d)))).contDiff⟩, 0⟩
  gaugeT := ⟨0, 0⟩; gaugeX _ := ⟨0, 0⟩
theorem eqSKFields_def (d : ℕ) (μ₀ : ℂ) : eqSKFields d μ₀ =
    { phi := ⟨⟨fun p ↦ μ₀ * (p.1 : ℂ),
        contDiff_const.mul (Complex.ofRealCLM.comp
          (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin d)))).contDiff⟩, 0⟩
      gaugeT := ⟨0, 0⟩, gaugeX := fun _ ↦ ⟨0, 0⟩ } := by rfl

theorem fieldBt_eqSKFields_r (d : ℕ) (μ₀ : ℂ) :
    (fieldBt (eqSKFields d μ₀)).r = algebraMap ℂ (SmoothField d) μ₀ := by
  let L : Spacetime d →L[ℝ] ℂ :=
    μ₀ • Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin d)))
  ext x
  rw [SmoothField.toFun_eq_coe, SmoothField.toFun_eq_coe, fieldBt_r, SmoothField.add_apply,
    eqSKFields_def, dt_apply, SmoothField.coe_mk, SmoothField.zero_apply, add_zero,
    SmoothField.algebraMap_apply, show (fun p : Spacetime d ↦ μ₀ * (p.1 : ℂ)) = ⇑L by
      ext p; simp [L, smul_eq_mul],
    ContinuousLinearMap.fderiv]
  simp [L, smul_eq_mul]

theorem eqSKFields_conservation (tm : ThermoModel) (d : ℕ) (μ₀ : ℂ) :
    dt (classicalJt tm (eqSKFields d μ₀)) +
      ∑ i : Fin d, di i (classicalJi tm (eqSKFields d μ₀) i) = 0 := by
  have hjt : classicalJt tm (eqSKFields d μ₀) = algebraMap ℂ (SmoothField d) (tm.n μ₀) := by
    rw [classicalJt_def, fieldBt_eqSKFields_r]; ext x; simp
  have hji (i : Fin d) : classicalJi tm (eqSKFields d μ₀) i = 0 := by
    rw [classicalJi_def, fieldBt_eqSKFields_r, di_algebraMap, electricField_def]
    simp [eqSKFields_def]
  rw [hjt, dt_algebraMap, zero_add]
  exact Finset.sum_eq_zero fun i _ ↦ by rw [hji i, map_zero]

/-! ### Concrete free quadratic model and joint non-vacuity -/

/-- Free quadratic thermodynamic model $p(\mu) = \frac{\chi_0}{2}\mu^2$,
$n(\mu) = \chi_0 \mu$, $\sigma(\mu) = \sigma_0$ (`main.tex:629`). -/
noncomputable def freeThermoModel (χ₀ σ₀ : ℝ) : ThermoModel where
  p μ := ((χ₀ : ℂ) / 2) * μ ^ 2; n μ := (χ₀ : ℂ) * μ; sigma _ := (σ₀ : ℂ)
  p_smooth := contDiff_const.mul (contDiff_id.pow 2)
  n_smooth := contDiff_const.mul contDiff_id; sigma_smooth := contDiff_const
  hasDerivAt_p μ := ((hasDerivAt_pow 2 μ).const_mul ((χ₀ : ℂ) / 2)).congr_deriv (by ring)
  p_real μ := by rw [show ((χ₀ : ℂ) / 2) * (μ : ℂ) ^ 2 = (((χ₀ / 2) * μ ^ 2 : ℝ) : ℂ) by
    push_cast; ring, Complex.ofReal_im]
  n_real μ := by rw [show (χ₀ : ℂ) * (μ : ℂ) = ((χ₀ * μ : ℝ) : ℂ) by
    push_cast; ring, Complex.ofReal_im]
  sigma_real _ := Complex.ofReal_im σ₀

@[simp] theorem freeThermoModel_n (χ₀ σ₀ : ℝ) (μ : ℂ) :
    (freeThermoModel χ₀ σ₀).n μ = (χ₀ : ℂ) * μ := by rfl
@[simp] theorem freeThermoModel_sigma (χ₀ σ₀ : ℝ) (μ : ℂ) :
    (freeThermoModel χ₀ σ₀).sigma μ = (σ₀ : ℂ) := by rfl
theorem freeThermoModel_isCTInvariant (χ₀ σ₀ : ℝ) :
    IsCTInvariant (freeThermoModel χ₀ σ₀) := ⟨fun μ ↦ by simp, fun _ ↦ by simp⟩
theorem freeThermoModel_sigma_nonneg (χ₀ σ₀ : ℝ) (hσ : 0 ≤ σ₀) (μ : ℂ) :
    0 ≤ ((freeThermoModel χ₀ σ₀).sigma μ).re := by simp [hσ]

/-- Joint non-vacuity witness on `d = 3`, `χ₀ = 1`, `σ₀ = 1`, `β = 1`, satisfying all symmetries,
unitarity constraints, KMS invariances for all `DiscreteParity`, and conservation. -/
theorem freeThermoModel_nonvacuous :
    ∃ (tm : ThermoModel) (β : ℂ) (s : SKFields 3) (lam : SmoothField 3) (x₀ : Spacetime 3),
      0 < β.re ∧ β.im = 0 ∧ IsRealSK s ∧ IsCTInvariant tm ∧
        (∀ μ : ℝ, 0 ≤ (tm.sigma μ).re) ∧ 0 < (clLagrangian tm β s x₀).im ∧
        lam ≠ 0 ∧ dt lam = 0 ∧
        clLagrangian tm β (diagShiftTransform lam s) = clLagrangian tm β s ∧
        (∀ lamU : RAFieldPair (SmoothField 3),
          clLagrangian tm β (u1Transform lamU s) = clLagrangian tm β s) ∧
        clLagrangian tm β (zeroNoiseSK s) = 0 ∧
        (∀ x : Spacetime 3, clLagrangian tm β (negNoiseSK s) x = -star (clLagrangian tm β s x)) ∧
        (∀ p : DiscreteParity, clLagrangian tm β (classicalKMSSK p β s) =
          (parityKMSOp 3 p).toFun (clLagrangian tm β s) -
            dt ((Complex.I * β) • (parityKMSOp 3 p).toFun (tm.pField (fieldBt s).r))) ∧
        (classicalJt tm (eqSKFields 3 1) 0 ≠ 0 ∧
          dt (classicalJt tm (eqSKFields 3 1)) +
            ∑ i : Fin 3, di i (classicalJi tm (eqSKFields 3 1) i) = 0) := by
  let Lx : Spacetime 3 →L[ℝ] ℂ := Complex.ofRealCLM.comp
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).comp
      (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 3))))
  let x₀Coord : SmoothField 3 := ⟨Lx, Lx.contDiff⟩
  let tCoord : SmoothField 3 := (eqSKFields 3 1).phi.r
  let s : SKFields 3 := { phi := ⟨tCoord, 0⟩, gaugeT := ⟨0, 1⟩, gaugeX := fun _ ↦ ⟨tCoord, 1⟩ }
  let tm := freeThermoModel 1 1; let β : ℂ := 1; let x₀ : Spacetime 3 := 0
  have ht_real : IsRealField tCoord := fun x ↦ by simp [tCoord, eqSKFields_def, Complex.ofReal_im]
  have hs_real : IsRealSK s := ⟨⟨ht_real, isRealField_zero⟩,
    ⟨isRealField_zero, fun _ ↦ rfl⟩, fun _ ↦ ⟨ht_real, fun _ ↦ rfl⟩⟩
  have hdt_x₀ : dt x₀Coord = 0 := by
    ext x; rw [SmoothField.toFun_eq_coe, dt_apply]
    change fderiv ℝ Lx x (1, 0) = SmoothField.toFun 0 x; rw [Lx.fderiv]; simp [Lx]
  have hlam_ne : x₀Coord ≠ 0 := fun h ↦ by
    have h1 := congrArg (fun f : SmoothField 3 ↦ f (0, EuclideanSpace.single 0 1)) h
    change ((0, EuclideanSpace.single (0 : Fin 3) (1 : ℝ)).2 0 : ℂ) = 0 at h1; simp at h1
  have him_pos : 0 < (clLagrangian tm β s x₀).im := by
    have hbi (i : Fin 3) : ((fieldBi s i).a x₀).re = 1 := by simp [fieldBi_a, s]
    rw [clLagrangian_im_of_isReal tm (rfl : β.im = 0) one_ne_zero hs_real x₀]
    simp_rw [hbi]; simp [β, tm]
  have hjt0 : classicalJt tm (eqSKFields 3 1) 0 ≠ 0 := by
    rw [classicalJt_def, fieldBt_eqSKFields_r]; simp [tm]
  refine ⟨tm, β, s, x₀Coord, x₀, by norm_num, rfl, hs_real,
    freeThermoModel_isCTInvariant 1 1, fun μ ↦ freeThermoModel_sigma_nonneg 1 1 (by norm_num) μ,
    him_pos, hlam_ne, hdt_x₀, clLagrangian_diagShift_of_dt_eq_zero tm β hdt_x₀ s,
    fun lamU ↦ clLagrangian_u1Transform tm β lamU s, clLagrangian_zeroNoiseSK tm β s,
    fun x ↦ clLagrangian_negNoiseSK tm rfl one_ne_zero hs_real x,
    fun p ↦ clLagrangian_classicalKMSSK_of_isCTInvariant
      (freeThermoModel_isCTInvariant 1 1) p (by norm_num) s,
    hjt0, eqSKFields_conservation tm 3 1⟩

end

end Papers.arxiv_2601_22140
