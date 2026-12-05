module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Subhadip Rana, Sanku Paul, Mrinal Kanti
   Mandal, "An Ideal Random Number Generator Based on Quantum Fluctuations and Rotating Wheel
   for Secure Image Encryption", arXiv:2603.13472v1, https://arxiv.org/abs/2603.13472v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.AddCircle
public import Papers.arxiv_2603_13472.Defs
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantum Kicked Rotor Floquet Dynamics and Momentum Fluctuations

Formalization of the quantum kicked rotor model on the circle $x \in [-\pi, \pi]$
(§2, `eq_Ham` & `eq_ene`, `main.tex:51–77` of `arXiv:2603.13472`).

The state space is the canonical Hilbert space $L^2(\mathbb{R}/2\pi\mathbb{Z}, \mathbb{C})$ with
normalized Haar measure and orthonormal momentum eigenbasis `fourierBasis` indexed by
$p \in \mathbb{Z}$. The Floquet time-evolution operator $\hat{U} = e^{-i\hat{p}^2/2}
e^{-iK\cos\hat{x}}$ is constructed as a unitary `LinearIsometryEquiv` by composing
position-space multiplication by $e^{-iK\cos x}$ with diagonal momentum-space free-rotor
evolution $e^{-ip^2/2}$.

## Main definitions

- `Papers.arxiv_2603_13472.RotorSpace`: $L^2(\mathrm{AddCircle}(2\pi), \mathbb{C})$.
- `Papers.arxiv_2603_13472.kickOp`, `freeRotorOp`, `floquetOp`: unitary kick, free-rotor,
  and Floquet evolution operators on `RotorSpace` (§2, `main.tex:57`).
- `Papers.arxiv_2603_13472.initialState`, `evolvedState`: $|\psi(0)\rangle = |p=0\rangle$ and
  $|\psi(t)\rangle = \hat{U}^t |\psi(0)\rangle$ (§2, `main.tex:57`).
- `Papers.arxiv_2603_13472.HasFiniteEnergy`, `meanMomentum`, `secondMomentum`, `momentumEnergy`:
  momentum-space expectation values and energy $\langle E \rangle = \frac{1}{2}(\langle \hat{p}^2
  \rangle - \langle \hat{p} \rangle^2)$ (§2, `eq_ene`, `main.tex:59`).

## Main results

- `Papers.arxiv_2603_13472.norm_evolvedState`: unitarity preserves $\|\psi(t)\|_{L^2} = 1$.
- `Papers.arxiv_2603_13472.momentumCoeff_evolvedState_neg`: parity symmetry $c_{-n}(t) = c_n(t)$.
- `Papers.arxiv_2603_13472.meanMomentum_evolvedState`:
  $\langle \psi(t) | \hat{p} | \psi(t) \rangle = 0$.
- `Papers.arxiv_2603_13472.momentumEnergy_eq_half_variance` and `momentumEnergy_nonneg`:
  $\langle E \rangle = \frac{1}{2}\sum_n (n - \langle \hat{p} \rangle)^2 |c_n|^2 \ge 0$
  (`main.tex:62`).
- `Papers.arxiv_2603_13472.momentumEnergy_evolvedState_zero` and
  `momentumEnergy_evolvedState_one`: exact energies $\langle E(0) \rangle = 0$ and
  $\langle E(1) \rangle = K^2 / 4$, with concrete $K = 5$ evaluation $\langle E(1) \rangle = 25/4$
  and index $P(1) = 36$.
-/

public section

namespace Papers.arxiv_2603_13472

open MeasureTheory

noncomputable local instance instFactTwoPiPos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-- The Hilbert space $L^2(\mathbb{R}/2\pi\mathbb{Z}, \mathbb{C})$ of a quantum particle on a ring
$x \in [-\pi, \pi]$ (§2, `main.tex:52–57`). -/
noncomputable abbrev RotorSpace :=
  Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩)

/-- Momentum-space amplitude $c_n = \langle p = n \mid \psi \rangle$ given by the $n$-th Fourier
coefficient on $\mathrm{AddCircle}(2\pi)$. -/
noncomputable def momentumCoeff (ψ : RotorSpace) (n : ℤ) : ℂ :=
  @fourierCoeff (2 * Real.pi) ⟨Real.two_pi_pos⟩ ℂ _ _ ψ n

/-- Parseval identity for `RotorSpace`: $\sum_{n \in \mathbb{Z}} |c_n|^2 = \|\psi\|_{L^2}^2$. -/
theorem hasSum_sq_momentumCoeff (ψ : RotorSpace) :
    HasSum (fun n : ℤ ↦ ‖momentumCoeff ψ n‖ ^ 2) (‖ψ‖ ^ 2) := by
  have h1 := hasSum_sq_fourierCoeff (T := 2 * Real.pi) ψ
  have hnorm : ‖ψ‖ ^ 2 = ∫ t : AddCircle (2 * Real.pi), ‖ψ t‖ ^ 2 ∂AddCircle.haarAddCircle := by
    have hinner : inner ℂ ψ ψ = ∫ t : AddCircle (2 * Real.pi), inner ℂ (ψ t) (ψ t)
        ∂AddCircle.haarAddCircle := L2.inner_def ψ ψ
    have hre : ‖ψ‖ ^ 2 = RCLike.re (inner ℂ ψ ψ) := by
      rw [inner_self_eq_norm_sq_to_K]
      norm_cast
    rw [hre, hinner, ← integral_re (L2.integrable_inner ψ ψ)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    dsimp only
    rw [inner_self_eq_norm_sq_to_K]
    norm_cast
  rwa [← hnorm] at h1

/-- Summability of $|c_n|^2$ with sum $\|\psi\|^2$. -/
theorem tsum_sq_momentumCoeff (ψ : RotorSpace) :
    ∑' n : ℤ, ‖momentumCoeff ψ n‖ ^ 2 = ‖ψ‖ ^ 2 :=
  (hasSum_sq_momentumCoeff ψ).tsum_eq

private theorem kickPhaseRaw_periodic (K : ℝ) :
    Function.Periodic (fun x : ℝ ↦ Complex.exp (-Complex.I * (K : ℂ) * (Real.cos x : ℂ)))
      (2 * Real.pi) := by
  intro x
  simp [Real.cos_add_two_pi]

/-- Continuous kick phase $x \mapsto e^{-i K \cos x}$ on $\mathrm{AddCircle}(2\pi)$. -/
noncomputable def kickPhaseMap (K : ℝ) : C(AddCircle (2 * Real.pi), ℂ) where
  toFun := (kickPhaseRaw_periodic K).lift
  continuous_toFun := by
    rw [(QuotientAddGroup.isQuotientMap_mk _).continuous_iff]
    change Continuous (fun x : ℝ ↦ Complex.exp (-Complex.I * (K : ℂ) * (Real.cos x : ℂ)))
    fun_prop

/-- Evaluation of `kickPhaseMap` on a real angle. -/
theorem kickPhaseMap_coe (K x : ℝ) :
    kickPhaseMap K (x : AddCircle (2 * Real.pi)) =
      Complex.exp (-Complex.I * (K : ℂ) * (Real.cos x : ℂ)) :=
  (kickPhaseRaw_periodic K).lift_coe x

/-- Pointwise unit modulus of the kick phase: $\|e^{-i K \cos x}\| = 1$. -/
theorem norm_kickPhaseMap (K : ℝ) (z : AddCircle (2 * Real.pi)) :
    ‖kickPhaseMap K z‖ = 1 := by
  induction z using QuotientAddGroup.induction_on with
  | H x =>
    rw [kickPhaseMap_coe]
    have harg : -Complex.I * (K : ℂ) * (Real.cos x : ℂ) = (-(K * Real.cos x) : ℝ) * Complex.I := by
      push_cast
      ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]

/-- Evenness of the kick phase under $x \mapsto -x$. -/
theorem kickPhaseMap_neg (K : ℝ) (z : AddCircle (2 * Real.pi)) :
    kickPhaseMap K (-z) = kickPhaseMap K z := by
  induction z using QuotientAddGroup.induction_on with
  | H x =>
    change kickPhaseMap K ((-x : ℝ) : AddCircle (2 * Real.pi)) = _
    rw [kickPhaseMap_coe, kickPhaseMap_coe, Real.cos_neg]

/-- Product of opposite kick phases is identically $1$. -/
theorem kickPhaseMap_neg_mul (K : ℝ) (z : AddCircle (2 * Real.pi)) :
    kickPhaseMap (-K) z * kickPhaseMap K z = 1 := by
  induction z using QuotientAddGroup.induction_on with
  | H x =>
    rw [kickPhaseMap_coe, kickPhaseMap_coe, ← Complex.exp_add]
    have hzero :
        -Complex.I * ((-K : ℝ) : ℂ) * (Real.cos x : ℂ) +
          -Complex.I * (K : ℂ) * (Real.cos x : ℂ) = 0 := by
      push_cast
      ring
    rw [hzero, Complex.exp_zero]

private theorem memLp_kickMul (K : ℝ) (ψ : RotorSpace) :
    MemLp (fun z ↦ kickPhaseMap K z * ψ z) 2
      (@AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩) := by
  have hmeas : AEStronglyMeasurable (fun z ↦ kickPhaseMap K z * ψ z)
      (@AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩) :=
    (kickPhaseMap K).continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable ψ)
  have hae : ∀ᵐ z ∂(@AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩),
      ‖kickPhaseMap K z * ψ z‖ ≤ ‖ψ z‖ :=
    Filter.Eventually.of_forall fun z ↦ by rw [norm_mul, norm_kickPhaseMap, one_mul]
  exact (Lp.memLp ψ).mono hmeas hae

private noncomputable def kickMulLp (K : ℝ) (ψ : RotorSpace) : RotorSpace :=
  (memLp_kickMul K ψ).toLp (fun z ↦ kickPhaseMap K z * ψ z)

private theorem coeFn_kickMulLp (K : ℝ) (ψ : RotorSpace) :
    ⇑(kickMulLp K ψ) =ᵐ[AddCircle.haarAddCircle] fun z ↦ kickPhaseMap K z * ψ z :=
  MemLp.coeFn_toLp (memLp_kickMul K ψ)

/-- Unitary position-space kick operator $\hat{U}_K = e^{-i K \cos \hat{x}}$ on `RotorSpace`
(§2, `main.tex:57`). -/
noncomputable def kickOp (K : ℝ) : RotorSpace ≃ₗᵢ[ℂ] RotorSpace where
  toFun := kickMulLp K
  map_add' ψ₁ ψ₂ := by
    apply Lp.ext
    filter_upwards [coeFn_kickMulLp K (ψ₁ + ψ₂), coeFn_kickMulLp K ψ₁,
      coeFn_kickMulLp K ψ₂, Lp.coeFn_add ψ₁ ψ₂,
      Lp.coeFn_add (kickMulLp K ψ₁) (kickMulLp K ψ₂)] with z h12 h1 h2 ha hb
    rw [h12, hb, Pi.add_apply, h1, h2, ha, Pi.add_apply, mul_add]
  map_smul' c ψ := by
    apply Lp.ext
    filter_upwards [coeFn_kickMulLp K (c • ψ), coeFn_kickMulLp K ψ,
      Lp.coeFn_smul c ψ, Lp.coeFn_smul c (kickMulLp K ψ)] with z hcs h1 hsm1 hsm2
    simp only [RingHom.id_apply]
    rw [hcs, hsm2, Pi.smul_apply, h1, hsm1, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_left_comm]
  invFun := kickMulLp (-K)
  left_inv ψ := by
    apply Lp.ext
    filter_upwards [coeFn_kickMulLp (-K) (kickMulLp K ψ), coeFn_kickMulLp K ψ] with z h1 h2
    rw [h1, h2, ← mul_assoc, kickPhaseMap_neg_mul, one_mul]
  right_inv ψ := by
    apply Lp.ext
    filter_upwards [coeFn_kickMulLp K (kickMulLp (-K) ψ), coeFn_kickMulLp (-K) ψ] with z h1 h2
    rw [h1, h2, ← mul_assoc, mul_comm (kickPhaseMap K z), kickPhaseMap_neg_mul, one_mul]
  norm_map' ψ := by
    change ‖kickMulLp K ψ‖ = ‖ψ‖
    have hae : (fun z ↦ ‖(kickMulLp K ψ) z‖) =ᵐ[AddCircle.haarAddCircle] fun z ↦ ‖ψ z‖ := by
      filter_upwards [coeFn_kickMulLp K ψ] with z hz
      rw [hz, norm_mul, norm_kickPhaseMap, one_mul]
    rw [Lp.norm_def,
      eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) hae,
      ← Lp.norm_def]

/-- Momentum-space free-rotor phase $e^{-i n^2 / 2}$. -/
noncomputable def freeRotorPhase (n : ℤ) : ℂ :=
  Complex.exp (-Complex.I * ((n : ℂ) ^ 2 / 2))

/-- The free-rotor phase has unit modulus for every momentum eigenstate $n \in \mathbb{Z}$. -/
theorem norm_freeRotorPhase (n : ℤ) : ‖freeRotorPhase n‖ = 1 := by
  rw [freeRotorPhase]
  have harg : -Complex.I * ((n : ℂ) ^ 2 / 2) = (-((n : ℝ) ^ 2 / 2) : ℝ) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

/-- The free-rotor phase is even in momentum: $e^{-i(-n)^2/2} = e^{-i n^2/2}$. -/
theorem freeRotorPhase_neg (n : ℤ) : freeRotorPhase (-n) = freeRotorPhase n := by
  simp [freeRotorPhase]

private theorem memℓp_mul_phase {u : ℤ → ℂ} (hu : ∀ n, ‖u n‖ = 1) (c : lp (fun _ : ℤ ↦ ℂ) 2) :
    Memℓp (fun n ↦ u n * c n) 2 := by
  have h : Memℓp c 2 := c.property
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)] at h ⊢
  refine h.congr fun n ↦ ?_
  simp [hu n]

private noncomputable def diagUnitary (u : ℤ → ℂ) (hu : ∀ n, ‖u n‖ = 1) :
    lp (fun _ : ℤ ↦ ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 where
  toFun c := ⟨fun n ↦ u n * c n, memℓp_mul_phase hu c⟩
  map_add' c₁ c₂ := by ext n; simp [mul_add]; rfl
  map_smul' a c := by ext n; simp [mul_left_comm]
  invFun c := ⟨fun n ↦ (u n)⁻¹ * c n, memℓp_mul_phase (fun n ↦ by simp [hu n]) c⟩
  left_inv c := by
    ext n
    have hne : u n ≠ 0 := by intro h0; have := hu n; simp [h0] at this
    simp [← mul_assoc, inv_mul_cancel₀ hne]
  right_inv c := by
    ext n
    have hne : u n ≠ 0 := by intro h0; have := hu n; simp [h0] at this
    simp [← mul_assoc, mul_inv_cancel₀ hne]
  norm_map' c := by
    simp only [lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
    congr 1
    refine tsum_congr fun n ↦ ?_
    simp [hu n]

/-- Unitary free-rotor operator $\hat{U}_0 = e^{-i \hat{p}^2 / 2}$ on `RotorSpace`
(§2, `main.tex:57`). -/
noncomputable def freeRotorOp : RotorSpace ≃ₗᵢ[ℂ] RotorSpace :=
  let b := @fourierBasis (2 * Real.pi) ⟨Real.two_pi_pos⟩
  b.repr.trans ((diagUnitary freeRotorPhase norm_freeRotorPhase).trans b.repr.symm)

/-- Action of `freeRotorOp` on momentum-space Fourier coefficients. -/
theorem momentumCoeff_freeRotorOp (ψ : RotorSpace) (n : ℤ) :
    momentumCoeff (freeRotorOp ψ) n = freeRotorPhase n * momentumCoeff ψ n := by
  have hrepr : ∀ f : RotorSpace,
      (@fourierBasis (2 * Real.pi) ⟨Real.two_pi_pos⟩).repr f n = momentumCoeff f n :=
    fun f ↦ fourierBasis_repr (T := 2 * Real.pi) f n
  rw [← hrepr, freeRotorOp]
  simp only [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply]
  change freeRotorPhase n * ((@fourierBasis (2 * Real.pi) ⟨Real.two_pi_pos⟩).repr ψ n) = _
  rw [hrepr]

/-- Unitary Floquet one-kick time-evolution operator
$\hat{U} = e^{-i \hat{p}^2 / 2} e^{-i K \cos \hat{x}}$ (§2, `main.tex:57`). -/
noncomputable def floquetOp (K : ℝ) : RotorSpace ≃ₗᵢ[ℂ] RotorSpace :=
  (kickOp K).trans freeRotorOp

/-- Application of `floquetOp` equals `freeRotorOp (kickOp K ψ)`. -/
theorem floquetOp_apply (K : ℝ) (ψ : RotorSpace) :
    floquetOp K ψ = freeRotorOp (kickOp K ψ) := by rfl

/-- Initial zero-momentum state $|\psi(0)\rangle = |p = 0\rangle$ (§2, `main.tex:57`). -/
noncomputable def initialState : RotorSpace :=
  @fourierBasis (2 * Real.pi) ⟨Real.two_pi_pos⟩ 0

/-- Time-evolved quantum state $|\psi(t)\rangle = \hat{U}^t |\psi(0)\rangle$ at kick step
$t \in \mathbb{N}$ (§2, `main.tex:57`). -/
noncomputable def evolvedState (K : ℝ) (t : ℕ) : RotorSpace :=
  (floquetOp K)^[t] initialState

/-- At $t = 0$, the evolved state is `initialState`. -/
@[simp]
theorem evolvedState_zero (K : ℝ) : evolvedState K 0 = initialState := by rfl

/-- One-step recurrence $|\psi(t + 1)\rangle = \hat{U} |\psi(t)\rangle$. -/
theorem evolvedState_succ (K : ℝ) (t : ℕ) :
    evolvedState K (t + 1) = floquetOp K (evolvedState K t) :=
  Function.iterate_succ_apply' (floquetOp K) t initialState

/-- Momentum-space Fourier coefficients of `initialState`: $c_n(0) = \delta_{n,0}$. -/
theorem momentumCoeff_initialState (n : ℤ) :
    momentumCoeff initialState n = Pi.single (M := fun _ : ℤ ↦ ℂ) (0 : ℤ) (1 : ℂ) n := by
  change fourierCoeff (fourierBasis (T := 2 * Real.pi) 0) n = _
  rw [coe_fourierBasis, fourierCoeff_congr_ae (coeFn_fourierLp (T := 2 * Real.pi) 2 0),
    fourierCoeff_fourier]

/-- Norm of the initial zero-momentum state is $1$. -/
theorem norm_initialState : ‖initialState‖ = 1 :=
  (@fourierBasis (2 * Real.pi) ⟨Real.two_pi_pos⟩).orthonormal.1 0

/-- Unitarity of $\hat{U}$ preserves $\|\psi(t)\|_{L^2} = 1$ for all $t \in \mathbb{N}$. -/
theorem norm_evolvedState (K : ℝ) (t : ℕ) : ‖evolvedState K t‖ = 1 := by
  induction t with
  | zero => exact norm_initialState
  | succ t ih => rw [evolvedState_succ, (floquetOp K).norm_map, ih]

/-- Parity reflection operator $(P\psi)(x) = \psi(-x)$ on `RotorSpace`. -/
noncomputable def parityOp : RotorSpace ≃ₗᵢ[ℂ] RotorSpace where
  toFun ψ := Lp.compMeasurePreserving (fun x : AddCircle (2 * Real.pi) ↦ -x)
    (Measure.measurePreserving_neg AddCircle.haarAddCircle) ψ
  map_add' ψ₁ ψ₂ := map_add _ ψ₁ ψ₂
  map_smul' c ψ := by
    change (Lp.compMeasurePreservingₗ (𝕜 := ℂ) (fun x : AddCircle (2 * Real.pi) ↦ -x)
      (Measure.measurePreserving_neg AddCircle.haarAddCircle)) (c • ψ) = _
    exact map_smul _ c ψ
  invFun ψ := Lp.compMeasurePreserving (fun x : AddCircle (2 * Real.pi) ↦ -x)
    (Measure.measurePreserving_neg AddCircle.haarAddCircle) ψ
  left_inv ψ := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving
        (Lp.compMeasurePreserving (fun x : AddCircle (2 * Real.pi) ↦ -x)
          (Measure.measurePreserving_neg AddCircle.haarAddCircle) ψ)
        (Measure.measurePreserving_neg AddCircle.haarAddCircle),
      (Measure.measurePreserving_neg
        (AddCircle.haarAddCircle (T := 2 * Real.pi))).quasiMeasurePreserving.ae_eq_comp
        (Lp.coeFn_compMeasurePreserving ψ
          (Measure.measurePreserving_neg AddCircle.haarAddCircle))] with z h1 h2
    rw [h1]
    have h2' := h2
    simp only [Function.comp_apply, neg_neg] at h2'
    exact h2'
  right_inv ψ := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving
        (Lp.compMeasurePreserving (fun x : AddCircle (2 * Real.pi) ↦ -x)
          (Measure.measurePreserving_neg AddCircle.haarAddCircle) ψ)
        (Measure.measurePreserving_neg AddCircle.haarAddCircle),
      (Measure.measurePreserving_neg
        (AddCircle.haarAddCircle (T := 2 * Real.pi))).quasiMeasurePreserving.ae_eq_comp
        (Lp.coeFn_compMeasurePreserving ψ
          (Measure.measurePreserving_neg AddCircle.haarAddCircle))] with z h1 h2
    rw [h1]
    have h2' := h2
    simp only [Function.comp_apply, neg_neg] at h2'
    exact h2'
  norm_map' ψ :=
    (Lp.compMeasurePreservingₗᵢ (𝕜 := ℂ) (p := 2) (fun x : AddCircle (2 * Real.pi) ↦ -x)
      (Measure.measurePreserving_neg AddCircle.haarAddCircle)).norm_map ψ

/-- Parity reverses momentum-space Fourier indices: $c_n(P\psi) = c_{-n}(\psi)$. -/
theorem momentumCoeff_parityOp (ψ : RotorSpace) (n : ℤ) :
    momentumCoeff (parityOp ψ) n = momentumCoeff ψ (-n) := by
  have hneg := Measure.measurePreserving_neg (AddCircle.haarAddCircle (T := 2 * Real.pi))
  change fourierCoeff (Lp.compMeasurePreserving (fun x : AddCircle (2 * Real.pi) ↦ -x) hneg ψ) n =
    fourierCoeff ψ (-n)
  rw [fourierCoeff_congr_ae (Lp.coeFn_compMeasurePreserving ψ hneg)]
  simp only [fourierCoeff, Function.comp_apply]
  have hfn : (fun x : AddCircle (2 * Real.pi) ↦ fourier (-n) x • ψ (-x)) =
      (fun y : AddCircle (2 * Real.pi) ↦ fourier (- -n) y • ψ y) ∘ (fun x ↦ -x) := by
    funext x
    simp only [Function.comp_apply, neg_neg, fourier_apply, smul_eq_mul]
    congr 2
    congr 1
    simp [neg_smul, smul_neg]
  rw [hfn]
  exact hneg.integral_comp' (f := MeasurableEquiv.neg (AddCircle (2 * Real.pi)))
    (g := fun y : AddCircle (2 * Real.pi) ↦ fourier (- -n) y • ψ y)

/-- Parity commutes with the kick operator $\hat{U}_K = e^{-iK\cos\hat{x}}$ since
$\cos(-x) = \cos x$. -/
theorem parityOp_kickOp (K : ℝ) (ψ : RotorSpace) :
    parityOp (kickOp K ψ) = kickOp K (parityOp ψ) := by
  apply Lp.ext
  have hneg := Measure.measurePreserving_neg (AddCircle.haarAddCircle (T := 2 * Real.pi))
  filter_upwards [Lp.coeFn_compMeasurePreserving (kickOp K ψ) hneg,
    hneg.quasiMeasurePreserving.ae_eq_comp (coeFn_kickMulLp K ψ),
    coeFn_kickMulLp K (parityOp ψ),
    Lp.coeFn_compMeasurePreserving ψ hneg] with z h1 h2 h3 h4
  change (Lp.compMeasurePreserving (fun x : AddCircle (2 * Real.pi) ↦ -x) hneg (kickOp K ψ)) z =
    (kickMulLp K (parityOp ψ)) z
  rw [h1, h3]
  have h4' : (parityOp ψ) z = ψ (-z) := h4
  have h2' : (kickOp K ψ) (-z) = kickPhaseMap K (-z) * ψ (-z) := h2
  change (kickOp K ψ) (-z) = kickPhaseMap K z * (parityOp ψ) z
  rw [h2', h4', kickPhaseMap_neg]

/-- Parity commutes with the free-rotor operator $\hat{U}_0 = e^{-i\hat{p}^2/2}$ since
$(-n)^2 = n^2$. -/
theorem parityOp_freeRotorOp (ψ : RotorSpace) :
    parityOp (freeRotorOp ψ) = freeRotorOp (parityOp ψ) := by
  apply (@fourierBasis (2 * Real.pi) ⟨Real.two_pi_pos⟩).repr.injective
  ext n
  have hrepr : ∀ f : RotorSpace,
      (@fourierBasis (2 * Real.pi) ⟨Real.two_pi_pos⟩).repr f n = momentumCoeff f n :=
    fun f ↦ fourierBasis_repr (T := 2 * Real.pi) f n
  rw [hrepr, hrepr, momentumCoeff_parityOp, momentumCoeff_freeRotorOp,
    momentumCoeff_freeRotorOp, momentumCoeff_parityOp, freeRotorPhase_neg]

/-- Parity commutes with the full Floquet operator $\hat{U}$. -/
theorem parityOp_floquetOp (K : ℝ) (ψ : RotorSpace) :
    parityOp (floquetOp K ψ) = floquetOp K (parityOp ψ) := by
  rw [floquetOp_apply, floquetOp_apply, parityOp_freeRotorOp, parityOp_kickOp]

/-- The initial state $|p = 0\rangle$ is parity-even. -/
theorem parityOp_initialState : parityOp initialState = initialState := by
  apply (@fourierBasis (2 * Real.pi) ⟨Real.two_pi_pos⟩).repr.injective
  ext n
  have hrepr : ∀ f : RotorSpace,
      (@fourierBasis (2 * Real.pi) ⟨Real.two_pi_pos⟩).repr f n = momentumCoeff f n :=
    fun f ↦ fourierBasis_repr (T := 2 * Real.pi) f n
  rw [hrepr, hrepr, momentumCoeff_parityOp, momentumCoeff_initialState, momentumCoeff_initialState]
  simp [Pi.single_apply]

/-- Every time-evolved state $|\psi(t)\rangle = \hat{U}^t |p = 0\rangle$ is parity-even. -/
theorem parityOp_evolvedState (K : ℝ) (t : ℕ) :
    parityOp (evolvedState K t) = evolvedState K t := by
  induction t with
  | zero => exact parityOp_initialState
  | succ t ih => rw [evolvedState_succ, parityOp_floquetOp, ih]

/-- Parity symmetry of momentum-space amplitudes: $c_{-n}(t) = c_n(t)$ for all $t \in \mathbb{N}$
and $n \in \mathbb{Z}$. -/
theorem momentumCoeff_evolvedState_neg (K : ℝ) (t : ℕ) (n : ℤ) :
    momentumCoeff (evolvedState K t) (-n) = momentumCoeff (evolvedState K t) n := by
  rw [← momentumCoeff_parityOp, parityOp_evolvedState]

/-- Finite kinetic-energy (Sobolev $H^1$) domain predicate:
$\sum_{n \in \mathbb{Z}} n^2 |c_n|^2 < \infty$. -/
def HasFiniteEnergy (ψ : RotorSpace) : Prop :=
  Summable (fun n : ℤ ↦ (n : ℝ) ^ 2 * ‖momentumCoeff ψ n‖ ^ 2)

/-- Mean momentum $\langle \psi | \hat{p} | \psi \rangle = \sum_{n \in \mathbb{Z}} n |c_n|^2$. -/
noncomputable def meanMomentum (ψ : RotorSpace) : ℝ :=
  ∑' n : ℤ, (n : ℝ) * ‖momentumCoeff ψ n‖ ^ 2

/-- Second momentum moment $\langle \psi | \hat{p}^2 | \psi \rangle =
\sum_{n \in \mathbb{Z}} n^2 |c_n|^2$. -/
noncomputable def secondMomentum (ψ : RotorSpace) : ℝ :=
  ∑' n : ℤ, (n : ℝ) ^ 2 * ‖momentumCoeff ψ n‖ ^ 2

/-- Kicked-rotor energy / momentum-space fluctuation (§2, `eq_ene`, `main.tex:59`):
$\langle E \rangle = \frac{1}{2}(\langle \hat{p}^2 \rangle - \langle \hat{p} \rangle^2)$. -/
noncomputable def momentumEnergy (ψ : RotorSpace) : ℝ :=
  (secondMomentum ψ - (meanMomentum ψ) ^ 2) / 2

/-- Finite energy implies absolute summability of $n |c_n|^2$. -/
theorem summable_meanMomentum_of_hasFiniteEnergy {ψ : RotorSpace} (hE : HasFiniteEnergy ψ) :
    Summable (fun n : ℤ ↦ (n : ℝ) * ‖momentumCoeff ψ n‖ ^ 2) := by
  refine Summable.of_norm_bounded hE fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖momentumCoeff ψ n‖)]
  have hle : |(n : ℝ)| ≤ (n : ℝ) ^ 2 := by
    have hnat : (n.natAbs : ℝ) ≤ (n.natAbs : ℝ) ^ 2 := by
      rcases n.natAbs with _ | k
      · norm_num
      · have h1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
        nlinarith
    have habs : |(n : ℝ)| = (n.natAbs : ℝ) := by simp
    have hsq : (n : ℝ) ^ 2 = (n.natAbs : ℝ) ^ 2 := by
      rw [← sq_abs, habs]
    linarith
  exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)

/-- Parity-even finite-energy states have momentum series converging to $0$. -/
theorem hasSum_meanMomentum_zero_of_parity {ψ : RotorSpace} (hE : HasFiniteEnergy ψ)
    (heven : ∀ n : ℤ, momentumCoeff ψ (-n) = momentumCoeff ψ n) :
    HasSum (fun n : ℤ ↦ (n : ℝ) * ‖momentumCoeff ψ n‖ ^ 2) 0 := by
  have hsum := summable_meanMomentum_of_hasFiniteEnergy hE
  have hneg : ∑' n : ℤ, (n : ℝ) * ‖momentumCoeff ψ n‖ ^ 2 =
      -(∑' n : ℤ, (n : ℝ) * ‖momentumCoeff ψ n‖ ^ 2) := by
    calc ∑' n : ℤ, (n : ℝ) * ‖momentumCoeff ψ n‖ ^ 2
        = ∑' n : ℤ, ((-n : ℤ) : ℝ) * ‖momentumCoeff ψ (-n)‖ ^ 2 :=
            (Equiv.neg ℤ).tsum_eq (fun n : ℤ ↦ (n : ℝ) * ‖momentumCoeff ψ n‖ ^ 2) |>.symm
      _ = ∑' n : ℤ, -((n : ℝ) * ‖momentumCoeff ψ n‖ ^ 2) := by
            refine tsum_congr fun n ↦ ?_
            rw [heven n, Int.cast_neg, neg_mul]
      _ = -(∑' n : ℤ, (n : ℝ) * ‖momentumCoeff ψ n‖ ^ 2) := tsum_neg
  have h0 : ∑' n : ℤ, (n : ℝ) * ‖momentumCoeff ψ n‖ ^ 2 = 0 := by linarith
  simpa [h0] using hsum.hasSum

/-- Parity-even finite-energy states have zero mean momentum:
$\langle \psi | \hat{p} | \psi \rangle = 0$. -/
theorem meanMomentum_eq_zero_of_parity {ψ : RotorSpace} (hE : HasFiniteEnergy ψ)
    (heven : ∀ n : ℤ, momentumCoeff ψ (-n) = momentumCoeff ψ n) :
    meanMomentum ψ = 0 :=
  (hasSum_meanMomentum_zero_of_parity hE heven).tsum_eq

/-- Every finite-energy time-evolved state $|\psi(t)\rangle$ has zero mean momentum. -/
theorem meanMomentum_evolvedState (K : ℝ) (t : ℕ) (hE : HasFiniteEnergy (evolvedState K t)) :
    meanMomentum (evolvedState K t) = 0 :=
  meanMomentum_eq_zero_of_parity hE (momentumCoeff_evolvedState_neg K t)

/-- Eq. (`eq_ene`) equals half the momentum-space variance
$\frac{1}{2}\sum_{n \in \mathbb{Z}} (n - \langle \hat{p} \rangle)^2 |c_n|^2$ (`main.tex:62`). -/
theorem momentumEnergy_eq_half_variance {ψ : RotorSpace} (hnorm : ‖ψ‖ = 1)
    (hE : HasFiniteEnergy ψ) :
    momentumEnergy ψ =
      (∑' n : ℤ, ((n : ℝ) - meanMomentum ψ) ^ 2 * ‖momentumCoeff ψ n‖ ^ 2) / 2 := by
  set μ := meanMomentum ψ
  have hsum0 : Summable (fun n : ℤ ↦ ‖momentumCoeff ψ n‖ ^ 2) :=
    (hasSum_sq_momentumCoeff ψ).summable
  have htsum0 : ∑' n : ℤ, ‖momentumCoeff ψ n‖ ^ 2 = 1 := by
    rw [tsum_sq_momentumCoeff, hnorm, one_pow]
  have hsum1 : Summable (fun n : ℤ ↦ (n : ℝ) * ‖momentumCoeff ψ n‖ ^ 2) :=
    summable_meanMomentum_of_hasFiniteEnergy hE
  have hexp :
      (fun n : ℤ ↦ ((n : ℝ) - μ) ^ 2 * ‖momentumCoeff ψ n‖ ^ 2) =
        fun n : ℤ ↦ ((n : ℝ) ^ 2 * ‖momentumCoeff ψ n‖ ^ 2 -
          (2 * μ) * ((n : ℝ) * ‖momentumCoeff ψ n‖ ^ 2)) +
          μ ^ 2 * ‖momentumCoeff ψ n‖ ^ 2 := by
    funext n
    ring
  rw [hexp]
  have h12 : Summable (fun n : ℤ ↦ (n : ℝ) ^ 2 * ‖momentumCoeff ψ n‖ ^ 2 -
      (2 * μ) * ((n : ℝ) * ‖momentumCoeff ψ n‖ ^ 2)) :=
    hE.sub (hsum1.mul_left (2 * μ))
  rw [h12.tsum_add (hsum0.mul_left (μ ^ 2)), hE.tsum_sub (hsum1.mul_left (2 * μ)),
    tsum_mul_left, tsum_mul_left, htsum0]
  change (secondMomentum ψ - μ ^ 2) / 2 = (secondMomentum ψ - 2 * μ * μ + μ ^ 2 * 1) / 2
  ring

/-- Momentum-space energy / fluctuation is nonnegative for every normalized finite-energy state. -/
theorem momentumEnergy_nonneg {ψ : RotorSpace} (hnorm : ‖ψ‖ = 1) (hE : HasFiniteEnergy ψ) :
    0 ≤ momentumEnergy ψ := by
  rw [momentumEnergy_eq_half_variance hnorm hE]
  exact div_nonneg (tsum_nonneg fun n ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)) (by norm_num)

/-- For evolved states $|\psi(t)\rangle$,
$\langle E(t) \rangle = \frac{1}{2}\langle \hat{p}^2 \rangle$. -/
theorem momentumEnergy_evolvedState_eq (K : ℝ) (t : ℕ)
    (hE : HasFiniteEnergy (evolvedState K t)) :
    momentumEnergy (evolvedState K t) = secondMomentum (evolvedState K t) / 2 := by
  rw [momentumEnergy, meanMomentum_evolvedState K t hE]
  ring

/-- The initial state $|p = 0\rangle$ has finite energy. -/
theorem hasFiniteEnergy_evolvedState_zero (K : ℝ) : HasFiniteEnergy (evolvedState K 0) := by
  have hzero : (fun n : ℤ ↦ (n : ℝ) ^ 2 * ‖momentumCoeff (evolvedState K 0) n‖ ^ 2) =
      fun _ ↦ 0 := by
    funext n
    rw [evolvedState_zero, momentumCoeff_initialState]
    by_cases hn : n = 0 <;> simp [hn]
  rw [HasFiniteEnergy, hzero]
  exact summable_zero

/-- Exact initial energy $\langle E(0) \rangle = 0$. -/
theorem momentumEnergy_evolvedState_zero (K : ℝ) :
    momentumEnergy (evolvedState K 0) = 0 := by
  rw [momentumEnergy_evolvedState_eq K 0 (hasFiniteEnergy_evolvedState_zero K), secondMomentum]
  have hzero : (fun n : ℤ ↦ (n : ℝ) ^ 2 * ‖momentumCoeff (evolvedState K 0) n‖ ^ 2) =
      fun _ ↦ 0 := by
    funext n
    rw [evolvedState_zero, momentumCoeff_initialState]
    by_cases hn : n = 0 <;> simp [hn]
  rw [hzero, tsum_zero, zero_div]

private theorem norm_momentumCoeff_evolvedState_one (K : ℝ) (n : ℤ) :
    ‖momentumCoeff (evolvedState K 1) n‖ =
      ‖fourierCoeffOn (show -Real.pi < Real.pi by linarith [Real.pi_pos])
        (fun x : ℝ ↦ Complex.exp (-Complex.I * (K : ℂ) * (Real.cos x : ℂ))) n‖ := by
  rw [evolvedState_succ, evolvedState_zero, floquetOp_apply, momentumCoeff_freeRotorOp,
    norm_mul, norm_freeRotorPhase, one_mul]
  have hkick : momentumCoeff (kickOp K initialState) n =
      fourierCoeff (T := 2 * Real.pi) (kickPhaseMap K) n := by
    change fourierCoeff (kickMulLp K (fourierBasis (T := 2 * Real.pi) 0)) n = _
    refine congrFun (fourierCoeff_congr_ae ?_) n
    filter_upwards [coeFn_kickMulLp K (fourierBasis (T := 2 * Real.pi) 0),
      coeFn_fourierLp (T := 2 * Real.pi) 2 0] with z h1 h2
    rw [h1, coe_fourierBasis, h2, fourier_zero, mul_one]
  rw [hkick]
  have hlift : AddCircle.liftIoc (2 * Real.pi) (-Real.pi)
      (fun x : ℝ ↦ Complex.exp (-Complex.I * (K : ℂ) * (Real.cos x : ℂ))) =
      kickPhaseMap K := by
    funext z
    rw [AddCircle.liftIoc]
    simp only [Function.comp_apply, Set.domRestrict_apply]
    have hcoe := (kickPhaseMap_coe K
      (AddCircle.equivIoc (2 * Real.pi) (-Real.pi) z).val).symm
    rw [hcoe]
    have hmem : ((AddCircle.equivIoc (2 * Real.pi) (-Real.pi) z).val : AddCircle (2 * Real.pi)) =
        z := by
      simp
    rw [hmem]
  rw [← hlift, fourierCoeff_liftIoc_eq]
  have hcongr : ∀ {b₁ b₂ : ℝ} (h1 : -Real.pi < b₁) (h2 : -Real.pi < b₂), b₁ = b₂ →
      fourierCoeffOn h1 (fun x : ℝ ↦ Complex.exp (-Complex.I * (K : ℂ) * (Real.cos x : ℂ))) n =
      fourierCoeffOn h2 (fun x : ℝ ↦ Complex.exp (-Complex.I * (K : ℂ) * (Real.cos x : ℂ))) n := by
    rintro b _ h1 h2 rfl
    rfl
  rw [hcongr _ (show -Real.pi < Real.pi by linarith [Real.pi_pos]) (by ring)]

private theorem hasSum_sq_momentum_evolvedState_one (K : ℝ) :
    HasSum (fun n : ℤ ↦ (n : ℝ) ^ 2 * ‖momentumCoeff (evolvedState K 1) n‖ ^ 2) (K ^ 2 / 2) := by
  have hab : -Real.pi < Real.pi := by linarith [Real.pi_pos]
  let f : ℝ → ℂ := fun x ↦ Complex.exp (-Complex.I * (K : ℂ) * (Real.cos x : ℂ))
  let f' : ℝ → ℂ := fun x ↦ Complex.I * (K : ℂ) * (Real.sin x : ℂ) * f x
  have hderiv : ∀ x : ℝ, HasDerivAt f (f' x) x := by
    intro x
    have hcos : HasDerivAt (fun y : ℝ ↦ (Real.cos y : ℂ)) (-(Real.sin x : ℂ)) x := by
      simpa using (Real.hasDerivAt_cos x).ofReal_comp
    have hmul : HasDerivAt (fun y : ℝ ↦ -Complex.I * (K : ℂ) * (Real.cos y : ℂ))
        (-Complex.I * (K : ℂ) * -(Real.sin x : ℂ)) x :=
      hcos.const_mul (-Complex.I * (K : ℂ))
    have hexp := hmul.cexp
    convert hexp using 1
    simp only [f, f']
    ring
  have hf'_cont : Continuous f' := by
    change Continuous (fun x : ℝ ↦ Complex.I * (K : ℂ) * (Real.sin x : ℂ) *
      Complex.exp (-Complex.I * (K : ℂ) * (Real.cos x : ℂ)))
    fun_prop
  have hf'_int : IntervalIntegrable f' volume (-Real.pi) Real.pi :=
    hf'_cont.intervalIntegrable _ _
  have hterm : ∀ n : ℤ, (n : ℝ) ^ 2 * ‖momentumCoeff (evolvedState K 1) n‖ ^ 2 =
      ‖fourierCoeffOn hab f' n‖ ^ 2 := by
    intro n
    rw [norm_momentumCoeff_evolvedState_one]
    by_cases hn : n = 0
    · subst hn
      simp only [Int.cast_zero, zero_pow (by norm_num : 2 ≠ 0), zero_mul]
      have h0 : fourierCoeffOn hab f' 0 = 0 := by
        rw [fourierCoeffOn_eq_integral]
        simp only [neg_zero, fourier_zero, one_smul]
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hderiv x) hf'_int]
        have hfb : f Real.pi = f (-Real.pi) := by simp [f]
        simp [hfb]
      simp [h0]
    · have hibp := fourierCoeffOn_of_hasDerivAt hab hn (fun x _ ↦ hderiv x) hf'_int
      have hfb : f Real.pi - f (-Real.pi) = 0 := by simp [f]
      rw [hfb, mul_zero, zero_sub] at hibp
      have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hn_ne : (n : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hn
      have hI_ne : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
      have hsub : (Real.pi : ℂ) - ((-Real.pi : ℝ) : ℂ) = 2 * (Real.pi : ℂ) := by
        push_cast
        ring
      rw [hsub] at hibp
      have hsimp : fourierCoeffOn hab f n = (Complex.I * (n : ℂ))⁻¹ * fourierCoeffOn hab f' n := by
        rw [hibp]
        field_simp [hpi_ne, hn_ne, hI_ne]
      rw [hsimp, norm_mul, norm_inv, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast,
        mul_pow, inv_pow, ← mul_assoc]
      have hnr : (n : ℝ) ^ 2 ≠ 0 := by
        have : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
        positivity
      rw [sq_abs, mul_inv_cancel₀ hnr, one_mul]
  have hf'_bound : ∀ x : ℝ, ‖f' x‖ ≤ |K| := by
    intro x
    have harg : -Complex.I * (K : ℂ) * (Real.cos x : ℂ) =
        (-(K * Real.cos x) : ℝ) * Complex.I := by
      push_cast
      ring
    have hfn : ‖f x‖ = 1 := by
      change ‖Complex.exp (-Complex.I * (K : ℂ) * (Real.cos x : ℂ))‖ = 1
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    simp only [f', norm_mul, Complex.norm_I, one_mul, Complex.norm_real, hfn, mul_one,
      Real.norm_eq_abs]
    calc |K| * |Real.sin x| ≤ |K| * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_sin_le_one x) (abs_nonneg K)
      _ = |K| := mul_one _
  have hparseval := hasSum_sq_fourierCoeffOn hab
    (MemLp.of_bound hf'_cont.aestronglyMeasurable |K| (Filter.Eventually.of_forall hf'_bound))
  have hint : ((Real.pi - -Real.pi)⁻¹ • ∫ x in (-Real.pi)..Real.pi, ‖f' x‖ ^ 2) = K ^ 2 / 2 := by
    have hnormf' : ∀ x : ℝ, ‖f' x‖ ^ 2 = K ^ 2 * Real.sin x ^ 2 := by
      intro x
      have harg : -Complex.I * (K : ℂ) * (Real.cos x : ℂ) =
          (-(K * Real.cos x) : ℝ) * Complex.I := by
        push_cast
        ring
      have hfn : ‖f x‖ = 1 := by
        change ‖Complex.exp (-Complex.I * (K : ℂ) * (Real.cos x : ℂ))‖ = 1
        rw [harg, Complex.norm_exp_ofReal_mul_I]
      simp only [f', norm_mul, Complex.norm_I, one_mul, Complex.norm_real, hfn, mul_one,
        Real.norm_eq_abs, mul_pow, sq_abs]
    simp_rw [hnormf']
    rw [intervalIntegral.integral_const_mul, integral_sin_sq]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    simp only [Real.sin_neg, Real.sin_pi, neg_zero, zero_mul, sub_zero, smul_eq_mul]
    field_simp [hpi]
    ring
  rw [hint] at hparseval
  exact hparseval.congr_fun fun n ↦ hterm n

/-- The one-kick state $|\psi(1)\rangle = \hat{U} |p = 0\rangle$ has finite energy for every
$K \in \mathbb{R}$. -/
theorem hasFiniteEnergy_evolvedState_one (K : ℝ) : HasFiniteEnergy (evolvedState K 1) :=
  (hasSum_sq_momentum_evolvedState_one K).summable

/-- Exact one-kick energy of the quantum kicked rotor: $\langle E(1) \rangle = K^2 / 4$. -/
theorem momentumEnergy_evolvedState_one (K : ℝ) :
    momentumEnergy (evolvedState K 1) = K ^ 2 / 4 := by
  rw [momentumEnergy_evolvedState_eq K 1 (hasFiniteEnergy_evolvedState_one K), secondMomentum,
    (hasSum_sq_momentum_evolvedState_one K).tsum_eq]
  ring

/-- Concrete non-degenerate witness at the paper's parameter $K = 5$ (Fig. 1, `main.tex:66`):
$\langle E(1) \rangle = 25 / 4 = 6.25$ and quantized byte index $P(1) = 36$. -/
theorem momentumEnergy_evolvedState_one_five :
    momentumEnergy (evolvedState 5 1) = 25 / 4 ∧
      energyToByteIndex (momentumEnergy (evolvedState 5 1)) = ⟨36, by decide⟩ := by
  have he : momentumEnergy (evolvedState 5 1) = 25 / 4 := by
    rw [momentumEnergy_evolvedState_one]
    norm_num
  refine ⟨he, ?_⟩
  apply Fin.ext
  rw [he, energyToByteIndex_val_of_nonneg (by norm_num)]
  have hmul : (25 / 4 : ℝ) * 10000 = (62500 : ℕ) := by norm_num
  rw [hmul, Nat.floor_natCast]

end Papers.arxiv_2603_13472
