module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pearson W. Miller, "Optimal control of
   symmetry-breaking dynamics near criticality", arXiv:2607.16188,
   https://arxiv.org/abs/2607.16188. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Papers.arxiv_2607_16188.Formulation

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Modal Amplitude Representation and Quasi-Static Stable-Mode Slaving

Formalization of Appendix A, Section 1.1 (`\subsection{Modal amplitude representation}`,
lines 31–90) of Pearson W. Miller, *"Optimal control of symmetry-breaking dynamics near
criticality"* (`arXiv:2607.16188`), under standard Lean axioms:

- Complex biorthogonal modal amplitudes `modalAmplitude`, modal control forcing
  `modalControlForcing`, and spectral state-perturbation reconstruction
  `spectral_reconstruction_modalAmplitude`.
- Scalar modal ODE `hasDerivAt_modalAmplitude`, Duhamel convolution representation
  `duhamel_modalAmplitude` (Eq. 38), critical-mode history accumulation
  `duhamel_modalAmplitude_critical` and slow-time rescaling
  `duhamel_modalAmplitude_critical_slowTime` (Eq. 84), and shifted convolution form
  `duhamel_modalAmplitude_shift` (Eq. 45).
- Exponential half-line cutoff estimate `exponential_cutoff_bound` (Eq. 53), improper exponential
  integrals `integral_Iic_zero_complex_exp` and `integral_Iic_zero_real_exp` together with the
  line-70 missing-minus-sign erratum (`appendixA_line70_erratum`,
  `appendixA_line70_erratum_witness`), and quantitative $O(\varepsilon^{1/2})$ Laplace
  localization `laplace_localization_of_lipschitz` and `stable_modalAmplitude_slaving` (Eq. 74).

## Main declarations

- `modalAmplitude`, `modalControlForcing`, `spectral_reconstruction_modalAmplitude`
- `hasDerivAt_modalAmplitude`, `duhamel_modalAmplitude`, `duhamel_modalAmplitude_critical`,
  `duhamel_modalAmplitude_critical_slowTime`, `duhamel_modalAmplitude_shift`
- `exponential_cutoff_bound`
- `integral_Iic_zero_complex_exp`, `integral_Iic_zero_real_exp`,
  `appendixA_line70_erratum`, `appendixA_line70_erratum_witness`
- `laplace_localization_of_lipschitz`, `stable_modalAmplitude_slaving`

## Source correspondence

- `appendix.tex` (lines 31–90): `\label{eq:amplitude_integral}` (`duhamel_modalAmplitude`),
  Eq. (45) (`duhamel_modalAmplitude_shift`), `\label{eq:amplitude_halfline}`
  (`exponential_cutoff_bound`), `\label{eq:amplitude_rescaled}`, `\label{eq:stable_slaving}`
  (`laplace_localization_of_lipschitz`, `stable_modalAmplitude_slaving`),
  `\label{eq:critical_amplitude}` (`duhamel_modalAmplitude_critical_slowTime`).

## Formalization notes

- `appendix.tex` (line 70) writes
  $\int_{-\infty}^0 e^{-\lambda_s \varepsilon^{-1/2} \sigma}\,d\sigma
  = \varepsilon^{1/2}/\lambda_s$,
  omitting a minus sign; for $\mathrm{Re}(\lambda_s) < 0$ and $\varepsilon > 0$ the integral
  evaluates to $-\varepsilon^{1/2}/\lambda_s$ (`integral_Iic_zero_complex_exp`,
  `appendixA_line70_erratum`), matching the minus sign restored in Eq. (74).
-/

public section

open Filter MeasureTheory Set Topology
open scoped ContDiff Interval Matrix RealInnerProductSpace

namespace Papers.arxiv_2607_16188

/-! ### 1. Modal Projections and Biorthogonal Reconstruction -/

section ModalAmplitude

variable {n m : ℕ}

/-- Scalar modal amplitude `ã_m(t) = w_m · c̃(t)` projecting a real state perturbation `c_tilde`
onto a complex left eigenvector `w_m`. -/
noncomputable def modalAmplitude (w_m : Fin n → ℂ)
    (c_tilde : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℂ :=
  w_m ⬝ᵥ fun i ↦ (c_tilde t i : ℂ)

lemma modalAmplitude_def (w_m : Fin n → ℂ)
    (c_tilde : ℝ → EuclideanSpace ℝ (Fin n)) :
    modalAmplitude w_m c_tilde = fun t ↦ w_m ⬝ᵥ fun i ↦ (c_tilde t i : ℂ) := by rfl

@[simp, grind =]
lemma modalAmplitude_apply (w_m : Fin n → ℂ)
    (c_tilde : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    modalAmplitude w_m c_tilde t = w_m ⬝ᵥ fun i ↦ (c_tilde t i : ℂ) := by rfl

/-- Modal control forcing `w_m^i r^i_α ũ^α(t)` along a complex left eigenvector `w_m`. -/
noncomputable def modalControlForcing
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n))
    (w_m : Fin n → ℂ) (u_tilde : ℝ → EuclideanSpace ℝ (Fin m)) (t : ℝ) : ℂ :=
  w_m ⬝ᵥ fun i ↦ (controlJacobianAtOrigin r (u_tilde t) i : ℂ)

lemma modalControlForcing_def
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n))
    (w_m : Fin n → ℂ) (u_tilde : ℝ → EuclideanSpace ℝ (Fin m)) :
    modalControlForcing r w_m u_tilde =
      fun t ↦ w_m ⬝ᵥ fun i ↦ (controlJacobianAtOrigin r (u_tilde t) i : ℂ) := by rfl

@[simp, grind =]
lemma modalControlForcing_apply
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n))
    (w_m : Fin n → ℂ) (u_tilde : ℝ → EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    modalControlForcing r w_m u_tilde t =
      w_m ⬝ᵥ fun i ↦ (controlJacobianAtOrigin r (u_tilde t) i : ℂ) := by rfl

/-- For a real left eigenvector `w_c`, `modalAmplitude` agrees with the complexified Euclidean
inner product `inner ℝ w_c (c_tilde t)`. -/
lemma modalAmplitude_ofReal (w_c : EuclideanSpace ℝ (Fin n))
    (c_tilde : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    modalAmplitude (fun i ↦ (w_c i : ℂ)) c_tilde t = (inner ℝ w_c (c_tilde t) : ℂ) := by
  simp only [modalAmplitude_apply, dotProduct, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    mul_comm, Complex.ofReal_sum, Complex.ofReal_mul]

/-- For a real left eigenvector `w_c`, `modalControlForcing` agrees with the complexified pairing
`inner ℝ w_c (controlJacobianAtOrigin r (u_tilde t))`. -/
lemma modalControlForcing_ofReal
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n))
    (w_c : EuclideanSpace ℝ (Fin n)) (u_tilde : ℝ → EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    modalControlForcing r (fun i ↦ (w_c i : ℂ)) u_tilde t =
      (inner ℝ w_c (controlJacobianAtOrigin r (u_tilde t)) : ℂ) := by
  simp only [modalControlForcing_apply, dotProduct, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial, mul_comm, Complex.ofReal_sum, Complex.ofReal_mul]

/-- Spectral reconstruction `∑ k, modalAmplitude (w k) c_tilde t • v k = c_tilde t` of a state
perturbation in any complex biorthogonal eigenbasis. -/
theorem spectral_reconstruction_modalAmplitude {A : Matrix (Fin n) (Fin n) ℝ}
    {lam : Fin n → ℂ} {v w : Fin n → Fin n → ℂ}
    (hbio : IsBiorthogonalEigenpairs A lam v w)
    (c_tilde : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    ∑ k : Fin n, modalAmplitude (w k) c_tilde t • v k = fun i ↦ (c_tilde t i : ℂ) :=
  (spectral_expansion_of_biorthogonal hbio.2.1 (fun i ↦ (c_tilde t i : ℂ))).1.symm

/-! ### 2. Duhamel Integral Representation, Critical Accumulation, and Time Shift -/

private lemma continuousOn_sum_univ {α : Type*} [AddCommMonoid α] [TopologicalSpace α]
    [ContinuousAdd α] {k : ℕ} {f : Fin k → ℝ → α} {S : Set ℝ}
    (hf : ∀ i, ContinuousOn (f i) S) : ContinuousOn (fun t ↦ ∑ i, f i t) S := by
  induction k with
  | zero => simp [continuousOn_const]
  | succ k ih =>
    simp_rw [Fin.sum_univ_succ]
    exact (hf 0).add (ih fun i ↦ hf i.succ)

private lemma continuousOn_modalAmplitude (w_m : Fin n → ℂ)
    {c_tilde : ℝ → EuclideanSpace ℝ (Fin n)} {S : Set ℝ} (hc : ContinuousOn c_tilde S) :
    ContinuousOn (modalAmplitude w_m c_tilde) S := by
  simp only [modalAmplitude_def, dotProduct]
  refine continuousOn_sum_univ fun i ↦ continuousOn_const.mul ?_
  exact Complex.continuous_ofReal.comp_continuousOn
    ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).comp_continuousOn hc)

private lemma continuousOn_modalControlForcing
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n))
    (w_m : Fin n → ℂ) {u_tilde : ℝ → EuclideanSpace ℝ (Fin m)} {S : Set ℝ}
    (hu : ContinuousOn u_tilde S) :
    ContinuousOn (modalControlForcing r w_m u_tilde) S := by
  simp only [modalControlForcing_def, dotProduct]
  refine continuousOn_sum_univ fun i ↦ continuousOn_const.mul ?_
  have hB : ContinuousOn (fun t ↦ controlJacobianAtOrigin r (u_tilde t)) S :=
    (controlJacobianAtOrigin r).continuous.comp_continuousOn hu
  exact Complex.continuous_ofReal.comp_continuousOn
    ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).comp_continuousOn hB)

private lemma hasDerivAt_cexp_const_mul (c : ℂ) (s : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Complex.exp (c * x)) (Complex.exp (c * s) * c) s := by
  have hx : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) (1 : ℂ) s :=
    (hasDerivAt_id s).ofReal_comp
  have hcx : HasDerivAt (fun x : ℝ ↦ c * (x : ℂ)) c s := by
    simpa only [mul_one] using hx.const_mul c
  exact hcx.cexp

/-- Scalar modal ODE `dã_k/dt = λ_k ã_k(t) + w_k · B₀ ũ(t)` obtained by projecting the
critical linearized state equation onto left eigenmode `w k`. -/
theorem hasDerivAt_modalAmplitude
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    {lam : Fin n → ℂ} {v w : Fin n → Fin n → ℂ}
    (hbio : IsBiorthogonalEigenpairs (jacobianAtOrigin r) lam v w)
    {c_tilde : ℝ → EuclideanSpace ℝ (Fin n)} {u_tilde : ℝ → EuclideanSpace ℝ (Fin m)} {t : ℝ}
    (hc_ode : HasDerivAt c_tilde
      (fderiv ℝ (fun x ↦ r x 0 0) 0 (c_tilde t) + controlJacobianAtOrigin r (u_tilde t)) t)
    (k : Fin n) :
    HasDerivAt (modalAmplitude (w k) c_tilde)
      (lam k * modalAmplitude (w k) c_tilde t + modalControlForcing r (w k) u_tilde t) t := by
  let c' := fderiv ℝ (fun x ↦ r x 0 0) 0 (c_tilde t) + controlJacobianAtOrigin r (u_tilde t)
  have hcoord : ∀ i : Fin n, HasDerivAt (fun s : ℝ ↦ (c_tilde s i : ℂ)) ((c' i : ℝ) : ℂ) t := by
    intro i
    let proj_i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj i
    have hreal : HasDerivAt (fun s ↦ c_tilde s i) (c' i) t :=
      (proj_i.hasFDerivAt.comp_hasDerivAt t hc_ode).congr_deriv rfl
    exact hreal.ofReal_comp
  have hsum : HasDerivAt (fun s : ℝ ↦ ∑ i : Fin n, w k i * (c_tilde s i : ℂ))
      (∑ i : Fin n, w k i * ((c' i : ℝ) : ℂ)) t :=
    HasDerivAt.fun_sum fun i _ ↦ (hcoord i).const_mul (w k i)
  refine (hsum.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
  · simp [modalAmplitude_apply, dotProduct]
  · have hA_real : WithLp.ofLp (fderiv ℝ (fun x ↦ r x 0 0) 0 (c_tilde t)) =
        jacobianAtOrigin r *ᵥ WithLp.ofLp (c_tilde t) :=
      (jacobianAt_mulVec r 0 0 0 (c_tilde t)).symm
    have hA_complex : (fun i : Fin n ↦ (fderiv ℝ (fun x ↦ r x 0 0) 0 (c_tilde t) i : ℂ)) =
        (jacobianAtOrigin r).map (algebraMap ℝ ℂ) *ᵥ (fun j ↦ (c_tilde t j : ℂ)) := by
      ext i
      have hi := congrFun hA_real i
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.coe_algebraMap] at hi ⊢
      change ((fderiv ℝ (fun x ↦ r x 0 0) 0 (c_tilde t) i : ℝ) : ℂ) = _
      rw [hi, Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun j _ ↦ Complex.ofReal_mul _ _
    have hsplit : (∑ i : Fin n, w k i * ((c' i : ℝ) : ℂ)) =
        (w k ⬝ᵥ fun i ↦ (fderiv ℝ (fun x ↦ r x 0 0) 0 (c_tilde t) i : ℂ)) +
          modalControlForcing r (w k) u_tilde t := by
      simp only [c', PiLp.add_apply, Complex.ofReal_add, mul_add, Finset.sum_add_distrib,
        dotProduct, modalControlForcing_apply]
    rw [hsplit, hA_complex, Matrix.dotProduct_mulVec, hbio.2.2.2 k, smul_dotProduct,
      smul_eq_mul, modalAmplitude_apply]

/-- **Duhamel modal amplitude formula (Eq. 38)**: for zero initial perturbation `c_tilde 0 = 0`,
each modal amplitude solves
`ã_k(t) = exp(λ_k t) * ∫ s in 0..t, exp(-λ_k s) * modalControlForcing r (w k) u_tilde s`. -/
theorem duhamel_modalAmplitude
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    {lam : Fin n → ℂ} {v w : Fin n → Fin n → ℂ}
    (hbio : IsBiorthogonalEigenpairs (jacobianAtOrigin r) lam v w)
    {T : ℝ} {c_tilde : ℝ → EuclideanSpace ℝ (Fin n)} {u_tilde : ℝ → EuclideanSpace ℝ (Fin m)}
    (hc0 : c_tilde 0 = 0) (hc_cont : ContinuousOn c_tilde (Icc 0 T))
    (hu_cont : ContinuousOn u_tilde (Icc 0 T))
    (hc_ode : ∀ t ∈ Ioo 0 T, HasDerivAt c_tilde
      (fderiv ℝ (fun x ↦ r x 0 0) 0 (c_tilde t) + controlJacobianAtOrigin r (u_tilde t)) t)
    (k : Fin n) {t : ℝ} (ht : t ∈ Icc 0 T) :
    modalAmplitude (w k) c_tilde t =
      Complex.exp (lam k * t) *
        ∫ s in (0 : ℝ)..t, Complex.exp (-lam k * s) * modalControlForcing r (w k) u_tilde s := by
  let g : ℝ → ℂ := fun s ↦ Complex.exp (-lam k * s) * modalAmplitude (w k) c_tilde s
  let f : ℝ → ℂ := fun s ↦ Complex.exp (-lam k * s) * modalControlForcing r (w k) u_tilde s
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hexp_cont : ContinuousOn (fun s : ℝ ↦ Complex.exp (-lam k * s)) (Icc 0 t) :=
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).continuousOn
  have hg_cont : ContinuousOn g (Icc 0 t) :=
    hexp_cont.mul ((continuousOn_modalAmplitude (w k) hc_cont).mono hsub)
  have hf_int : IntervalIntegrable f volume 0 t :=
    (hexp_cont.mul ((continuousOn_modalControlForcing r (w k) hu_cont).mono
      hsub)).intervalIntegrable_of_Icc ht.1
  have hg_deriv : ∀ s ∈ Ioo 0 t, HasDerivAt g (f s) s := fun s hs ↦ by
    have hsT : s ∈ Ioo 0 T := ⟨hs.1, hs.2.trans_le ht.2⟩
    have hd_exp := hasDerivAt_cexp_const_mul (-lam k) s
    have hd_mod := hasDerivAt_modalAmplitude hbio (hc_ode s hsT) k
    refine (hd_exp.mul hd_mod).congr_deriv ?_
    dsimp only [f]
    ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hg_cont hg_deriv hf_int
  have hg0 : g 0 = 0 := by simp [g, modalAmplitude_apply, hc0]
  rw [hg0, sub_zero] at hftc
  rw [hftc]
  dsimp only [g]
  rw [← mul_assoc, ← Complex.exp_add]
  have hcancel : lam k * (t : ℂ) + -lam k * (t : ℂ) = 0 := by ring
  rw [hcancel, Complex.exp_zero, one_mul]

/-- **Critical-mode Duhamel formula**: when `lam k = 0`, the exponential kernel is identically `1`
and the critical modal amplitude integrates the control forcing directly over `[0, t]`. -/
theorem duhamel_modalAmplitude_critical
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    {lam : Fin n → ℂ} {v w : Fin n → Fin n → ℂ}
    (hbio : IsBiorthogonalEigenpairs (jacobianAtOrigin r) lam v w)
    {T : ℝ} {c_tilde : ℝ → EuclideanSpace ℝ (Fin n)} {u_tilde : ℝ → EuclideanSpace ℝ (Fin m)}
    (hc0 : c_tilde 0 = 0) (hc_cont : ContinuousOn c_tilde (Icc 0 T))
    (hu_cont : ContinuousOn u_tilde (Icc 0 T))
    (hc_ode : ∀ t ∈ Ioo 0 T, HasDerivAt c_tilde
      (fderiv ℝ (fun x ↦ r x 0 0) 0 (c_tilde t) + controlJacobianAtOrigin r (u_tilde t)) t)
    {k : Fin n} (hlam : lam k = 0) {t : ℝ} (ht : t ∈ Icc 0 T) :
    modalAmplitude (w k) c_tilde t =
      ∫ s in (0 : ℝ)..t, modalControlForcing r (w k) u_tilde s := by
  rw [duhamel_modalAmplitude hbio hc0 hc_cont hu_cont hc_ode k ht, hlam]
  simp

/-- **Slow-time rescaling of the critical modal amplitude (Eq. 84)**: under `τ = √ε t` with
`u_tilde t = u_slow (√ε * t)`, the critical mode accumulates full slow-time history with prefactor
`ε^{-1/2}`, so its squared norm scales as `ε⁻¹`. -/
theorem duhamel_modalAmplitude_critical_slowTime
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    {lam : Fin n → ℂ} {v w : Fin n → Fin n → ℂ}
    (hbio : IsBiorthogonalEigenpairs (jacobianAtOrigin r) lam v w)
    {eps T_τ : ℝ} (heps : 0 < eps)
    {c_tilde : ℝ → EuclideanSpace ℝ (Fin n)} {u_slow : ℝ → EuclideanSpace ℝ (Fin m)}
    (hc0 : c_tilde 0 = 0) (hc_cont : ContinuousOn c_tilde (Icc 0 ((Real.sqrt eps)⁻¹ * T_τ)))
    (hu_slow : ContinuousOn u_slow (Icc 0 T_τ))
    (hc_ode : ∀ t ∈ Ioo 0 ((Real.sqrt eps)⁻¹ * T_τ), HasDerivAt c_tilde
      (fderiv ℝ (fun x ↦ r x 0 0) 0 (c_tilde t) +
        controlJacobianAtOrigin r (u_slow (Real.sqrt eps * t))) t)
    {k : Fin n} (hlam : lam k = 0) {τ : ℝ} (hτ : τ ∈ Icc 0 T_τ) :
    modalAmplitude (w k) c_tilde ((Real.sqrt eps)⁻¹ * τ) =
      ((Real.sqrt eps)⁻¹ : ℝ) • ∫ σ in (0 : ℝ)..τ, modalControlForcing r (w k) u_slow σ ∧
    ‖modalAmplitude (w k) c_tilde ((Real.sqrt eps)⁻¹ * τ)‖ ^ 2 =
      eps⁻¹ * ‖∫ σ in (0 : ℝ)..τ, modalControlForcing r (w k) u_slow σ‖ ^ 2 := by
  have hs_pos : 0 < Real.sqrt eps := Real.sqrt_pos.mpr heps
  have hs_ne : Real.sqrt eps ≠ 0 := hs_pos.ne'
  have ht_mem : (Real.sqrt eps)⁻¹ * τ ∈ Icc 0 ((Real.sqrt eps)⁻¹ * T_τ) :=
    ⟨mul_nonneg (inv_nonneg.mpr hs_pos.le) hτ.1,
      mul_le_mul_of_nonneg_left hτ.2 (inv_nonneg.mpr hs_pos.le)⟩
  have hu_cont : ContinuousOn (fun t ↦ u_slow (Real.sqrt eps * t))
      (Icc 0 ((Real.sqrt eps)⁻¹ * T_τ)) := by
    refine hu_slow.comp (continuousOn_const.mul continuousOn_id) fun t ht ↦ ?_
    refine ⟨mul_nonneg hs_pos.le ht.1, ?_⟩
    calc Real.sqrt eps * t ≤ Real.sqrt eps * ((Real.sqrt eps)⁻¹ * T_τ) :=
          mul_le_mul_of_nonneg_left ht.2 hs_pos.le
      _ = T_τ := mul_inv_cancel_left₀ hs_ne T_τ
  have hcrit := duhamel_modalAmplitude_critical hbio hc0 hc_cont hu_cont hc_ode hlam ht_mem
  have hchg : (∫ s in (0 : ℝ)..((Real.sqrt eps)⁻¹ * τ),
        modalControlForcing r (w k) (fun t ↦ u_slow (Real.sqrt eps * t)) s) =
      ((Real.sqrt eps)⁻¹ : ℝ) • ∫ σ in (0 : ℝ)..τ, modalControlForcing r (w k) u_slow σ := by
    have hcomp := intervalIntegral.integral_comp_mul_left
      (f := modalControlForcing r (w k) u_slow) hs_ne (a := (0 : ℝ))
      (b := (Real.sqrt eps)⁻¹ * τ)
    simpa only [mul_zero, mul_inv_cancel_left₀ hs_ne, modalControlForcing_apply] using hcomp
  rw [hchg] at hcrit
  refine ⟨hcrit, ?_⟩
  rw [hcrit, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le), mul_pow, inv_pow,
    Real.sq_sqrt heps.le]

/-- **Shifted Duhamel convolution formula (Eq. 45)**: substituting `σ = s - t` rewrites the modal
amplitude on `[0, T]` as an integral over `[-t, 0]`. -/
theorem duhamel_modalAmplitude_shift
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    {lam : Fin n → ℂ} {v w : Fin n → Fin n → ℂ}
    (hbio : IsBiorthogonalEigenpairs (jacobianAtOrigin r) lam v w)
    {T : ℝ} {c_tilde : ℝ → EuclideanSpace ℝ (Fin n)} {u_tilde : ℝ → EuclideanSpace ℝ (Fin m)}
    (hc0 : c_tilde 0 = 0) (hc_cont : ContinuousOn c_tilde (Icc 0 T))
    (hu_cont : ContinuousOn u_tilde (Icc 0 T))
    (hc_ode : ∀ t ∈ Ioo 0 T, HasDerivAt c_tilde
      (fderiv ℝ (fun x ↦ r x 0 0) 0 (c_tilde t) + controlJacobianAtOrigin r (u_tilde t)) t)
    (k : Fin n) {t : ℝ} (ht : t ∈ Icc 0 T) :
    modalAmplitude (w k) c_tilde t =
      ∫ σ in (-t)..(0 : ℝ),
        Complex.exp (-lam k * σ) *
          modalControlForcing r (w k) (fun τ ↦ u_tilde (t + τ)) σ := by
  rw [duhamel_modalAmplitude hbio hc0 hc_cont hu_cont hc_ode k ht,
    ← intervalIntegral.integral_const_mul]
  have hshift := intervalIntegral.integral_comp_add_right
    (fun s : ℝ ↦ Complex.exp (lam k * t) *
      (Complex.exp (-lam k * s) * modalControlForcing r (w k) u_tilde s)) t (a := -t) (b := 0)
  rw [neg_add_cancel, zero_add] at hshift
  rw [← hshift]
  refine intervalIntegral.integral_congr fun σ _ ↦ ?_
  have hexp : Complex.exp (lam k * (t : ℂ)) * Complex.exp (-lam k * ((σ + t : ℝ) : ℂ)) =
      Complex.exp (-lam k * (σ : ℂ)) := by
    rw [← Complex.exp_add, Complex.ofReal_add]
    congr 1; ring
  calc Complex.exp (lam k * (t : ℂ)) *
        (Complex.exp (-lam k * ((σ + t : ℝ) : ℂ)) *
          modalControlForcing r (w k) u_tilde (σ + t))
      = (Complex.exp (lam k * (t : ℂ)) * Complex.exp (-lam k * ((σ + t : ℝ) : ℂ))) *
          modalControlForcing r (w k) u_tilde (t + σ) := by rw [add_comm σ t, mul_assoc]
    _ = Complex.exp (-lam k * (σ : ℂ)) *
          modalControlForcing r (w k) (fun τ ↦ u_tilde (t + τ)) σ := by
          rw [hexp]; rfl

/-! ### 3. Exponential Cutoff Bound, Improper Integral Erratum, and Laplace Localization -/

private lemma norm_cexp_neg_mul_ofReal (z : ℂ) (σ : ℝ) :
    ‖Complex.exp (-z * σ)‖ = Real.exp (-z.re * σ) := by
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re]

/-- **Exponential half-line cutoff bound (Eq. 53)**: for `z.re < 0`, `0 ≤ t`, and measurable `g`
bounded by `M` on `(-∞, t]`, extending the lower limit from `-t` to `-∞` is integrable and incurs
an error at most `(M / -z.re) * exp(z.re * t)`. -/
theorem exponential_cutoff_bound {z : ℂ} (hz : z.re < 0) {t M : ℝ} (ht : 0 ≤ t)
    {g : ℝ → ℂ} (hg_meas : Measurable g) (hbound : ∀ s ≤ t, ‖g s‖ ≤ M) :
    IntegrableOn (fun σ : ℝ ↦ Complex.exp (-z * σ) * g (t + σ)) (Iic 0) ∧
      ‖(∫ σ : ℝ in Iic 0, Complex.exp (-z * σ) * g (t + σ)) -
          ∫ σ in (-t)..(0 : ℝ), Complex.exp (-z * σ) * g (t + σ)‖ ≤
        (M / -z.re) * Real.exp (z.re * t) := by
  have ha : 0 < -z.re := neg_pos.mpr hz
  have hM : 0 ≤ M := (norm_nonneg (g t)).trans (hbound t le_rfl)
  let h : ℝ → ℂ := fun σ ↦ Complex.exp (-z * σ) * g (t + σ)
  have hh_meas : Measurable h :=
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).measurable.mul
      (hg_meas.comp (measurable_const.add measurable_id))
  have hh_le : ∀ σ ≤ (0 : ℝ), ‖h σ‖ ≤ M * Real.exp (-z.re * σ) := fun σ hσ ↦ by
    dsimp only [h]
    rw [norm_mul, norm_cexp_neg_mul_ofReal, mul_comm]
    exact mul_le_mul_of_nonneg_right (hbound (t + σ) (by linarith)) (Real.exp_nonneg _)
  have hmaj_0 : IntegrableOn (fun σ : ℝ ↦ M * Real.exp (-z.re * σ)) (Iic 0) :=
    (integrableOn_exp_mul_Iic ha 0).const_mul M
  have hh_int : IntegrableOn h (Iic 0) := by
    refine hmaj_0.mono' hh_meas.aestronglyMeasurable ?_
    exact (ae_restrict_mem measurableSet_Iic).mono fun σ hσ ↦ hh_le σ hσ
  refine ⟨hh_int, ?_⟩
  have hunion : Iic (0 : ℝ) = Iic (-t) ∪ Ioc (-t) 0 := by
    ext σ; simp only [mem_Iic, mem_union, mem_Ioc]
    exact ⟨fun h0 ↦ le_or_gt σ (-t) |>.imp id fun hgt ↦ ⟨hgt, h0⟩,
      fun h ↦ h.elim (fun hle ↦ hle.trans (neg_nonpos.mpr ht)) And.right⟩
  have hdisj : Disjoint (Iic (-t)) (Ioc (-t) (0 : ℝ)) :=
    disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1 h2.1
  have hh_left : IntegrableOn h (Iic (-t)) :=
    hh_int.mono_set fun σ (hσ : σ ≤ -t) ↦ hσ.trans (neg_nonpos.mpr ht)
  have hh_right : IntegrableOn h (Ioc (-t) 0) :=
    hh_int.mono_set fun _ hσ ↦ hσ.2
  have hsplit_int : (∫ σ in Iic (0 : ℝ), h σ) - (∫ σ in (-t)..(0 : ℝ), h σ) =
      ∫ σ in Iic (-t), h σ := by
    rw [hunion, setIntegral_union hdisj measurableSet_Ioc hh_left hh_right,
      intervalIntegral.integral_of_le (neg_nonpos.mpr ht), add_sub_cancel_right]
  have hmaj_t : IntegrableOn (fun σ : ℝ ↦ M * Real.exp (-z.re * σ)) (Iic (-t)) :=
    (integrableOn_exp_mul_Iic ha (-t)).const_mul M
  rw [hsplit_int]
  calc ‖∫ σ in Iic (-t), h σ‖
      ≤ ∫ σ in Iic (-t), ‖h σ‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ σ in Iic (-t), M * Real.exp (-z.re * σ) :=
        setIntegral_mono_on hh_left.norm hmaj_t measurableSet_Iic fun σ hσ ↦
          hh_le σ (hσ.trans (neg_nonpos.mpr ht))
    _ = M * ∫ σ in Iic (-t), Real.exp (-z.re * σ) := integral_const_mul M _
    _ = M * (Real.exp (-z.re * (-t)) / -z.re) := by rw [integral_exp_mul_Iic ha (-t)]
    _ = (M / -z.re) * Real.exp (z.re * t) := by
        have hexp_arg : -z.re * -t = z.re * t := by ring
        rw [hexp_arg]; ring

/-- **Repaired improper complex exponential integral (correcting `appendix.tex` line 70)**:
for `z.re < 0` and `eps > 0`, `∫_{-∞}^0 exp(-z * ε^{-1/2} * σ) dσ = -√ε / z`. -/
theorem integral_Iic_zero_complex_exp {z : ℂ} (hz : z.re < 0) {eps : ℝ} (heps : 0 < eps) :
    ∫ σ : ℝ in Iic 0, Complex.exp (-z * (Real.sqrt eps)⁻¹ * σ) = -(Real.sqrt eps : ℂ) / z := by
  have hs_pos : 0 < Real.sqrt eps := Real.sqrt_pos.mpr heps
  have hs_ne : (Real.sqrt eps : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
  have hz_ne : z ≠ 0 := fun h0 ↦ by simp [h0] at hz
  let a : ℂ := -z * ((Real.sqrt eps)⁻¹ : ℝ)
  have ha_re : 0 < a.re := by
    simp only [a, Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.neg_im,
      Complex.ofReal_im, mul_zero, sub_zero]
    exact mul_pos (neg_pos.mpr hz) (inv_pos.mpr hs_pos)
  have hval := integral_exp_mul_complex_Iic ha_re 0
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero] at hval
  change (∫ σ : ℝ in Iic 0, Complex.exp (a * σ)) = -(Real.sqrt eps : ℂ) / z
  rw [hval]
  dsimp only [a]
  rw [Complex.ofReal_inv]
  field_simp [hs_ne, hz_ne]

/-- Real specialization of `integral_Iic_zero_complex_exp`: for `lam_s < 0` and `eps > 0`,
`∫_{-∞}^0 exp(-lam_s * ε^{-1/2} * σ) dσ = -√ε / lam_s > 0`. -/
theorem integral_Iic_zero_real_exp {lam_s eps : ℝ} (hlam : lam_s < 0) (heps : 0 < eps) :
    ∫ σ : ℝ in Iic 0, Real.exp (-lam_s * (Real.sqrt eps)⁻¹ * σ) = -Real.sqrt eps / lam_s := by
  have hs_pos : 0 < Real.sqrt eps := Real.sqrt_pos.mpr heps
  have ha : 0 < -lam_s * (Real.sqrt eps)⁻¹ :=
    mul_pos (neg_pos.mpr hlam) (inv_pos.mpr hs_pos)
  have hval := integral_exp_mul_Iic ha 0
  rw [mul_zero, Real.exp_zero] at hval
  rw [hval]
  field_simp [hs_pos.ne', hlam.ne]

/-- **Erratum (`appendix.tex` line 70)**: for every `z : ℂ` with `z.re < 0` and every `eps > 0`,
the improper integral `∫_{-∞}^0 exp(-z * ε^{-1/2} * σ) dσ` is strictly distinct from the formula
`√ε / z` printed on line 70 of `appendix.tex` (which omits the leading minus sign). -/
theorem appendixA_line70_erratum {z : ℂ} (hz : z.re < 0) {eps : ℝ} (heps : 0 < eps) :
    (∫ σ : ℝ in Iic 0, Complex.exp (-z * (Real.sqrt eps)⁻¹ * σ)) ≠ (Real.sqrt eps : ℂ) / z := by
  rw [integral_Iic_zero_complex_exp hz heps]
  intro heq
  have hz_ne : z ≠ 0 := fun h0 ↦ by simp [h0] at hz
  have hs_pos : 0 < Real.sqrt eps := Real.sqrt_pos.mpr heps
  have hmul : -(Real.sqrt eps : ℂ) = (Real.sqrt eps : ℂ) := by
    have h1 := congrArg (· * z) heq
    simpa only [div_mul_cancel₀ _ hz_ne] using h1
  have hre := congrArg Complex.re hmul
  simp only [Complex.neg_re, Complex.ofReal_re] at hre
  linarith

/-- Concrete real counterexample witness (`λ_s = -1`, `ε = 1`) for `appendix.tex` line 70: the
improper integral equals `1 > 0`, whereas the printed expression `√ε / λ_s` equals `-1 < 0`. -/
theorem appendixA_line70_erratum_witness :
    (∫ σ : ℝ in Iic 0, Real.exp (-(-1 : ℝ) * (Real.sqrt 1)⁻¹ * σ)) = 1 ∧
      (0 : ℝ) < 1 ∧
      Real.sqrt 1 / (-1 : ℝ) = -1 ∧
      (-1 : ℝ) < 0 ∧
      (∫ σ : ℝ in Iic 0, Real.exp (-(-1 : ℝ) * (Real.sqrt 1)⁻¹ * σ)) ≠
        Real.sqrt 1 / (-1 : ℝ) := by
  have hint := integral_Iic_zero_real_exp (lam_s := -1) (eps := 1) (by norm_num) (by norm_num)
  rw [Real.sqrt_one] at hint
  norm_num at hint ⊢
  rw [hint]
  norm_num

private lemma neg_mul_exp_le_two_div_mul_exp_half {a σ : ℝ} (ha : 0 < a) :
    (-σ) * Real.exp (a * σ) ≤ (2 / a) * Real.exp ((a / 2) * σ) := by
  have hexp_le : (a / 2) * (-σ) ≤ Real.exp (-(a / 2) * σ) := by
    have h1 := Real.add_one_le_exp (-(a / 2) * σ)
    linarith
  have hmul := mul_le_mul_of_nonneg_right hexp_le (by positivity : 0 ≤ (2 / a) * Real.exp (a * σ))
  have h_lhs : (a / 2) * (-σ) * ((2 / a) * Real.exp (a * σ)) = (-σ) * Real.exp (a * σ) := by
    field_simp [ha.ne']
  have h_rhs : Real.exp (-(a / 2) * σ) * ((2 / a) * Real.exp (a * σ)) =
      (2 / a) * Real.exp ((a / 2) * σ) := by
    rw [mul_comm _ ((2 / a) * _), mul_assoc, ← Real.exp_add]
    congr 2; ring
  rwa [h_lhs, h_rhs] at hmul

private lemma integrableOn_and_integral_neg_mul_exp_Iic {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun σ : ℝ ↦ (-σ) * Real.exp (a * σ)) (Iic 0) ∧
      ∫ σ : ℝ in Iic 0, (-σ) * Real.exp (a * σ) = 1 / a ^ 2 := by
  have hmaj : IntegrableOn (fun σ : ℝ ↦ (2 / a) * Real.exp ((a / 2) * σ)) (Iic 0) :=
    (integrableOn_exp_mul_Iic (half_pos ha) 0).const_mul (2 / a)
  have hf_meas : Measurable (fun σ : ℝ ↦ (-σ) * Real.exp (a * σ)) :=
    measurable_id.neg.mul (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id))
  have hf_int : IntegrableOn (fun σ : ℝ ↦ (-σ) * Real.exp (a * σ)) (Iic 0) := by
    refine hmaj.mono' hf_meas.aestronglyMeasurable ?_
    refine (ae_restrict_mem measurableSet_Iic).mono fun σ (hσ : σ ≤ 0) ↦ ?_
    rw [Real.norm_of_nonneg (mul_nonneg (neg_nonneg.mpr hσ) (Real.exp_nonneg _))]
    exact neg_mul_exp_le_two_div_mul_exp_half ha
  refine ⟨hf_int, ?_⟩
  let G : ℝ → ℝ := fun σ ↦ (-(σ / a) + 1 / a ^ 2) * Real.exp (a * σ)
  have hG_deriv : ∀ σ ∈ Iic (0 : ℝ), HasDerivAt G ((-σ) * Real.exp (a * σ)) σ := fun σ _ ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ -(x / a) + 1 / a ^ 2) (-(1 / a)) σ := by
      simpa using ((hasDerivAt_id σ).div_const a).neg.add_const (1 / a ^ 2)
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (a * x)) (Real.exp (a * σ) * a) σ := by
      simpa [mul_comm] using ((hasDerivAt_id σ).const_mul a).exp
    refine (h1.mul h2).congr_deriv ?_
    field_simp [ha.ne']; ring
  have hexp_bot : Tendsto (fun σ : ℝ ↦ Real.exp ((a / 2) * σ)) atBot (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atBot (half_pos ha) tendsto_id)
  have hexp_a_bot : Tendsto (fun σ : ℝ ↦ Real.exp (a * σ)) atBot (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atBot ha tendsto_id)
  have hterm1_bot : Tendsto (fun σ : ℝ ↦ ((-σ) * Real.exp (a * σ)) / a) atBot (𝓝 0) := by
    have hsqz : Tendsto (fun σ : ℝ ↦ (-σ) * Real.exp (a * σ)) atBot (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (by simpa only [mul_zero] using hexp_bot.const_mul (2 / a)) ?_ ?_
      · filter_upwards [eventually_le_atBot (0 : ℝ)] with σ hσ
        exact mul_nonneg (neg_nonneg.mpr hσ) (Real.exp_nonneg _)
      · filter_upwards [eventually_le_atBot (0 : ℝ)] with σ _
        exact neg_mul_exp_le_two_div_mul_exp_half ha
    simpa only [zero_div] using hsqz.div_const a
  have hG_bot : Tendsto G atBot (𝓝 0) := by
    have h2 : Tendsto (fun σ : ℝ ↦ (1 / a ^ 2) * Real.exp (a * σ)) atBot (𝓝 0) := by
      simpa only [mul_zero] using hexp_a_bot.const_mul (1 / a ^ 2)
    have hsum : Tendsto (fun σ : ℝ ↦ (-σ * Real.exp (a * σ)) / a +
        (1 / a ^ 2) * Real.exp (a * σ)) atBot (𝓝 0) := by
      simpa only [add_zero] using hterm1_bot.add h2
    refine hsum.congr fun σ ↦ ?_
    dsimp only [G]
    ring
  have hval := MeasureTheory.integral_Iic_of_hasDerivAt_of_tendsto' hG_deriv hf_int hG_bot
  rw [hval]
  dsimp only [G]
  simp

/-- **Quantitative Laplace localization (Eq. 74)**: for `z.re < 0`, `eps > 0`, and measurable `F`
satisfying `‖F (τ + σ) - F τ‖ ≤ K * |σ|` on `σ ≤ 0`, the rescaled half-line convolution integral
is integrable and approximates `-F τ / z` within `(K / z.re ^ 2) * √ε = O(ε^{1/2})`. -/
theorem laplace_localization_of_lipschitz {z : ℂ} (hz : z.re < 0) {eps : ℝ} (heps : 0 < eps)
    {F : ℝ → ℂ} (hF_meas : Measurable F) {τ K : ℝ}
    (hLip : ∀ σ ≤ 0, ‖F (τ + σ) - F τ‖ ≤ K * |σ|) :
    IntegrableOn (fun σ : ℝ ↦ Complex.exp (-z * (Real.sqrt eps)⁻¹ * σ) * F (τ + σ)) (Iic 0) ∧
      ‖((Real.sqrt eps)⁻¹ : ℝ) •
          (∫ σ : ℝ in Iic 0, Complex.exp (-z * (Real.sqrt eps)⁻¹ * σ) * F (τ + σ)) -
        (-F τ / z)‖ ≤ (K / z.re ^ 2) * Real.sqrt eps := by
  have hs_pos : 0 < Real.sqrt eps := Real.sqrt_pos.mpr heps
  have hs_ne : Real.sqrt eps ≠ 0 := hs_pos.ne'
  have hK_nn : 0 ≤ K := by
    have h1 := (norm_nonneg (F (τ + -1) - F τ)).trans (hLip (-1) (by norm_num))
    simpa using h1
  let a : ℝ := -z.re * (Real.sqrt eps)⁻¹
  have ha : 0 < a := mul_pos (neg_pos.mpr hz) (inv_pos.mpr hs_pos)
  obtain ⟨hmom_int, hmom_val⟩ := integrableOn_and_integral_neg_mul_exp_Iic ha
  let E : ℝ → ℂ := fun σ ↦ Complex.exp (-z * (Real.sqrt eps)⁻¹ * σ)
  have hE_norm : ∀ σ : ℝ, ‖E σ‖ = Real.exp (a * σ) := fun σ ↦ by
    simp only [E, a, Complex.norm_exp, Complex.mul_re, Complex.neg_re, Complex.ofReal_re,
      Complex.neg_im, Complex.ofReal_im, mul_zero, sub_zero]
  have hE_meas : Measurable E :=
    Complex.continuous_exp.measurable.comp
      (measurable_const.mul Complex.continuous_ofReal.measurable)
  have hdiff_int : IntegrableOn (fun σ : ℝ ↦ E σ * (F (τ + σ) - F τ)) (Iic 0) := by
    have hmaj : IntegrableOn (fun σ : ℝ ↦ K * ((-σ) * Real.exp (a * σ))) (Iic 0) :=
      hmom_int.const_mul K
    have hm : Measurable (fun σ : ℝ ↦ E σ * (F (τ + σ) - F τ)) :=
      hE_meas.mul ((hF_meas.comp (measurable_const.add measurable_id)).sub measurable_const)
    refine hmaj.mono' hm.aestronglyMeasurable ?_
    refine (ae_restrict_mem measurableSet_Iic).mono fun σ (hσ : σ ≤ 0) ↦ ?_
    rw [norm_mul, hE_norm]
    calc Real.exp (a * σ) * ‖F (τ + σ) - F τ‖
        ≤ Real.exp (a * σ) * (K * |σ|) :=
          mul_le_mul_of_nonneg_left (hLip σ hσ) (Real.exp_nonneg _)
      _ = K * ((-σ) * Real.exp (a * σ)) := by rw [abs_of_nonpos hσ]; ring
  have hconst_int : IntegrableOn (fun σ : ℝ ↦ E σ * F τ) (Iic 0) := by
    have hexpC : IntegrableOn E (Iic 0) := by
      let aC : ℂ := -z * ((Real.sqrt eps)⁻¹ : ℝ)
      have haC : 0 < aC.re := by
        simp only [aC, Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.neg_im,
          Complex.ofReal_im, mul_zero, sub_zero]
        exact ha
      exact integrableOn_exp_mul_complex_Iic haC 0
    exact hexpC.mul_const (F τ)
  have hF_int : IntegrableOn (fun σ : ℝ ↦ E σ * F (τ + σ)) (Iic 0) := by
    refine (hdiff_int.add hconst_int).congr_fun (fun σ _ ↦ ?_) measurableSet_Iic
    dsimp only [Pi.add_apply]
    ring
  refine ⟨hF_int, ?_⟩
  have hconst_val : ((Real.sqrt eps)⁻¹ : ℝ) • (∫ σ : ℝ in Iic 0, E σ * F τ) = -F τ / z := by
    rw [integral_mul_const]
    change ((Real.sqrt eps)⁻¹ : ℝ) •
      ((∫ σ : ℝ in Iic 0, Complex.exp (-z * (Real.sqrt eps)⁻¹ * σ)) * F τ) = -F τ / z
    rw [integral_Iic_zero_complex_exp hz heps, Complex.real_smul, Complex.ofReal_inv]
    have hsC_ne : (Real.sqrt eps : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_ne
    have hz_ne : z ≠ 0 := fun h0 ↦ by simp [h0] at hz
    field_simp [hsC_ne, hz_ne]
  have hsub_eq : ((Real.sqrt eps)⁻¹ : ℝ) • (∫ σ : ℝ in Iic 0, E σ * F (τ + σ)) - (-F τ / z) =
      ((Real.sqrt eps)⁻¹ : ℝ) • (∫ σ : ℝ in Iic 0, E σ * (F (τ + σ) - F τ)) := by
    rw [← hconst_val, ← smul_sub, ← integral_sub hF_int hconst_int]
    congr 2; ext σ; ring
  rw [hsub_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le)]
  have hint_le : ‖∫ σ : ℝ in Iic 0, E σ * (F (τ + σ) - F τ)‖ ≤ K * (1 / a ^ 2) := by
    calc ‖∫ σ : ℝ in Iic 0, E σ * (F (τ + σ) - F τ)‖
        ≤ ∫ σ : ℝ in Iic 0, ‖E σ * (F (τ + σ) - F τ)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ σ : ℝ in Iic 0, K * ((-σ) * Real.exp (a * σ)) := by
          refine setIntegral_mono_on hdiff_int.norm (hmom_int.const_mul K) measurableSet_Iic
            fun σ (hσ : σ ≤ 0) ↦ ?_
          rw [norm_mul, hE_norm]
          calc Real.exp (a * σ) * ‖F (τ + σ) - F τ‖
              ≤ Real.exp (a * σ) * (K * |σ|) :=
                mul_le_mul_of_nonneg_left (hLip σ hσ) (Real.exp_nonneg _)
            _ = K * ((-σ) * Real.exp (a * σ)) := by rw [abs_of_nonpos hσ]; ring
      _ = K * ∫ σ : ℝ in Iic 0, (-σ) * Real.exp (a * σ) := integral_const_mul K _
      _ = K * (1 / a ^ 2) := by rw [hmom_val]
  calc (Real.sqrt eps)⁻¹ * ‖∫ σ : ℝ in Iic 0, E σ * (F (τ + σ) - F τ)‖
      ≤ (Real.sqrt eps)⁻¹ * (K * (1 / a ^ 2)) :=
        mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hs_pos.le)
    _ = (K / z.re ^ 2) * Real.sqrt eps := by
        dsimp only [a]
        have hz_re_ne : z.re ≠ 0 := hz.ne
        field_simp [hs_ne, hz_re_ne]

private lemma continuous_sum_univ {α X : Type*} [AddCommMonoid α] [TopologicalSpace α]
    [ContinuousAdd α] [TopologicalSpace X] {k : ℕ} {f : Fin k → X → α}
    (hf : ∀ i, Continuous (f i)) : Continuous (fun x ↦ ∑ i, f i x) := by
  induction k with
  | zero => simp [continuous_const]
  | succ k ih =>
    simp_rw [Fin.sum_univ_succ]
    exact (hf 0).add (ih fun i ↦ hf i.succ)

/-- **Quasi-static stable-mode slaving (Eq. 74)**: specializing `laplace_localization_of_lipschitz`
to `F = modalControlForcing r (w s_idx) u_slow` shows the rescaled stable-mode half-line integral
equals `-(modalControlForcing r (w s_idx) u_slow τ / lam s_idx)` up to `O(ε^{1/2})`. -/
theorem stable_modalAmplitude_slaving
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    {lam : Fin n → ℂ} {w : Fin n → Fin n → ℂ} {s_idx : Fin n} (hs : (lam s_idx).re < 0)
    {eps : ℝ} (heps : 0 < eps) {u_slow : ℝ → EuclideanSpace ℝ (Fin m)}
    (hu_meas : Measurable u_slow) {τ K_u : ℝ}
    (hu_lip : ∀ σ ≤ 0, ‖u_slow (τ + σ) - u_slow τ‖ ≤ K_u * |σ|) :
    let F := modalControlForcing r (w s_idx) u_slow
    let K := ‖WithLp.toLp 2 (w s_idx)‖ * ‖controlJacobianAtOrigin r‖ * max K_u 0
    IntegrableOn (fun σ : ℝ ↦ Complex.exp (-lam s_idx * (Real.sqrt eps)⁻¹ * σ) * F (τ + σ))
        (Iic 0) ∧
      ‖((Real.sqrt eps)⁻¹ : ℝ) •
          (∫ σ : ℝ in Iic 0, Complex.exp (-lam s_idx * (Real.sqrt eps)⁻¹ * σ) * F (τ + σ)) -
        (-F τ / lam s_idx)‖ ≤ (K / (lam s_idx).re ^ 2) * Real.sqrt eps := by
  intro F K
  have hF_meas : Measurable F := by
    let g : EuclideanSpace ℝ (Fin m) → ℂ :=
      fun u ↦ ∑ i : Fin n, w s_idx i * ((controlJacobianAtOrigin r u i : ℝ) : ℂ)
    have hg_cont : Continuous g := by
      refine continuous_sum_univ fun i ↦ continuous_const.mul ?_
      exact Complex.continuous_ofReal.comp
        ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).comp
          (controlJacobianAtOrigin r).continuous)
    have hFg : F = g ∘ u_slow := by
      ext t
      simp [F, g, modalControlForcing_apply, dotProduct]
    rw [hFg]
    exact hg_cont.measurable.comp hu_meas
  have hF_lip : ∀ σ ≤ 0, ‖F (τ + σ) - F τ‖ ≤ K * |σ| := fun σ hσ ↦ by
    let Δ : EuclideanSpace ℝ (Fin n) :=
      controlJacobianAtOrigin r (u_slow (τ + σ) - u_slow τ)
    have hdiff : F (τ + σ) - F τ = w s_idx ⬝ᵥ fun i ↦ (Δ i : ℂ) := by
      simp only [F, modalControlForcing_apply, Δ, map_sub, PiLp.sub_apply, Complex.ofReal_sub,
        dotProduct, ← Finset.sum_sub_distrib, mul_sub]
    rw [hdiff]
    have hcs : ‖w s_idx ⬝ᵥ fun i ↦ (Δ i : ℂ)‖ ≤ ‖WithLp.toLp 2 (w s_idx)‖ * ‖Δ‖ := by
      have hin : w s_idx ⬝ᵥ (fun i ↦ (Δ i : ℂ)) =
          inner ℂ (WithLp.toLp 2 (star (w s_idx))) (WithLp.toLp 2 fun i ↦ (Δ i : ℂ)) := by
        simp [PiLp.inner_apply, dotProduct, mul_comm]
      have hnorm_star : ‖WithLp.toLp 2 (star (w s_idx))‖ = ‖WithLp.toLp 2 (w s_idx)‖ := by
        simp [EuclideanSpace.norm_eq]
      have hnorm_Δ : ‖WithLp.toLp 2 (fun i : Fin n ↦ (Δ i : ℂ))‖ = ‖Δ‖ := by
        simp [EuclideanSpace.norm_eq, Complex.norm_real]
      rw [hin, ← hnorm_star, ← hnorm_Δ]
      exact norm_inner_le_norm _ _
    have hΔ : ‖Δ‖ ≤ ‖controlJacobianAtOrigin r‖ * (max K_u 0 * |σ|) := by
      dsimp only [Δ]
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_left
          ((hu_lip σ hσ).trans (mul_le_mul_of_nonneg_right (le_max_left K_u 0) (abs_nonneg σ)))
          (norm_nonneg _))
    calc ‖w s_idx ⬝ᵥ fun i ↦ (Δ i : ℂ)‖
        ≤ ‖WithLp.toLp 2 (w s_idx)‖ * ‖Δ‖ := hcs
      _ ≤ ‖WithLp.toLp 2 (w s_idx)‖ * (‖controlJacobianAtOrigin r‖ * (max K_u 0 * |σ|)) :=
          mul_le_mul_of_nonneg_left hΔ (norm_nonneg _)
      _ = K * |σ| := by dsimp only [K]; ring
  exact laplace_localization_of_lipschitz hs heps hF_meas hF_lip

end ModalAmplitude

end Papers.arxiv_2607_16188
