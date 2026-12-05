module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vitali Vougalter, "Solvability in the sense
   of sequences for certain non-Fredholm operators with a drift and Laplace and bi-Laplace
   operators", arXiv:2606.31922, https://arxiv.org/abs/2606.31922v1. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2606_31922/README.md.
-/

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Topology.ContinuousMap.Basic
public import Papers.arxiv_2606_31922.SymbolBounds
public import TauCeti.Analysis.Fourier.FourierCoeffOn
public import TauCeti.Analysis.Sobolev.Circle.Basic
public import TauCeti.Analysis.Sobolev.Circle.Derivative
public import TauCeti.Analysis.Sobolev.Circle.Lp
public import TauCeti.Analysis.Sobolev.Circle.OfContinuousMap

/-!
# Periodic Fourth-Order Drift-Diffusion Operator on $[0, 2\pi]$

This module formalizes the periodic boundary-value problem on $I = [0, 2\pi]$ for the fourth-order
non-selfadjoint operator $l_{a,b} = -d^2/dx^2 + d^4/dx^4 - b\,d/dx - a : H^4(I) \to L^2(I)$ with
$a \ge 0$ and $b \in \mathbb{R} \setminus \{0\}$, establishing unique solvability and convergence
of solutions in the sense of sequences on $H^4(I)$ ($a > 0$) and $H_0^4(I)$ ($a = 0$).

## Main declarations

- `Papers.arxiv_2606_31922.IsPeriodicOnI`, `Papers.arxiv_2606_31922.liftPeriodicI`: endpoint
  periodicity $f(0) = f(2\pi)$ on $C([0, 2\pi]; \mathbb{C})$ and lift to
  $C(\mathbb{R} / 2\pi\mathbb{Z}; \mathbb{C})$.
- `Papers.arxiv_2606_31922.periodicH4_boundary_conditions`,
  `Papers.arxiv_2606_31922.periodicH4PaperNorm`,
  `Papers.arxiv_2606_31922.periodicH4PaperNorm_equiv`,
  `Papers.arxiv_2606_31922.periodicH4ZeroMean`: classical $C^3$ boundary periodicity, paper
  $H^4(I)$ norm equivalence, and constrained zero-mean subspace $H_0^4(I)$.
- `Papers.arxiv_2606_31922.periodicOp`, `Papers.arxiv_2606_31922.periodic_exists_unique_of_pos`,
  `Papers.arxiv_2606_31922.periodic_exists_unique_zero_iff`,
  `Papers.arxiv_2606_31922.periodic_tendsto_of_pos`,
  `Papers.arxiv_2606_31922.periodic_tendsto_of_zero`: operator $l_{a,b}$, unique solvability, and
  solvability in the sense of sequences.

## Source correspondence

- Source paper: Vitali Vougalter, `arXiv:2606.31922v1` (`seqdrnbif.tex`).
- Setup, $L^1(I) \cap L^2(I)$ bounds, $l_{a,b}$, $H^4(I)$, and $H_0^4(I)$: `seqdrnbif.tex`,
  Section 1.
- Unique solvability and sequence convergence: `seqdrnbif.tex`, Theorems 1.3–1.4 and Section 3
  (`\label{unfn}`–`\label{umnfmn}`).

## Formalization Notes

None. Formalized under standard Lean axioms.
-/

public section
noncomputable section

namespace Papers.arxiv_2606_31922

open scoped ENNReal Topology
open Filter MeasureTheory Set

/-- Positivity of the period $T = 2\pi$ for the additive circle $\mathbb{R} / 2\pi\mathbb{Z}$. -/
scoped instance instFactTwoPiPos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-! ### Periodic continuous functions on $I = [0, 2\pi]$ -/

/-- Endpoint periodicity $f(0) = f(2\pi)$ for a continuous function on $I = [0, 2\pi]$. -/
def IsPeriodicOnI (f : C(Set.Icc (0 : ℝ) (2 * Real.pi), ℂ)) : Prop :=
  f ⟨0, le_rfl, Real.two_pi_pos.le⟩ = f ⟨2 * Real.pi, Real.two_pi_pos.le, le_rfl⟩

theorem isPeriodicOnI_def (f : C(Set.Icc (0 : ℝ) (2 * Real.pi), ℂ)) :
    IsPeriodicOnI f =
      (f ⟨0, le_rfl, Real.two_pi_pos.le⟩ = f ⟨2 * Real.pi, Real.two_pi_pos.le, le_rfl⟩) := by rfl

@[simp]
theorem isPeriodicOnI_iff (f : C(Set.Icc (0 : ℝ) (2 * Real.pi), ℂ)) :
    IsPeriodicOnI f ↔
      f ⟨0, le_rfl, Real.two_pi_pos.le⟩ = f ⟨2 * Real.pi, Real.two_pi_pos.le, le_rfl⟩ := by rfl

/-- Endpoint periodicity is preserved under subtraction of continuous functions on
$I = [0, 2\pi]$. -/
theorem IsPeriodicOnI.sub {f g : C(Set.Icc (0 : ℝ) (2 * Real.pi), ℂ)}
    (hf : IsPeriodicOnI f) (hg : IsPeriodicOnI g) : IsPeriodicOnI (f - g) := by
  rw [isPeriodicOnI_iff] at hf hg ⊢; simp [hf, hg]

/-- Preservation of endpoint periodicity $f(0) = f(2\pi)$ under uniform convergence in $C(I)$. -/
theorem isPeriodicOnI_of_tendsto {f : C(Set.Icc (0 : ℝ) (2 * Real.pi), ℂ)}
    {f_m : ℕ → C(Set.Icc (0 : ℝ) (2 * Real.pi), ℂ)}
    (hfm : ∀ m : ℕ, IsPeriodicOnI (f_m m)) (htend : Tendsto f_m atTop (𝓝 f)) :
    IsPeriodicOnI f := by
  let x₀ : Set.Icc (0 : ℝ) (2 * Real.pi) := ⟨0, le_rfl, Real.two_pi_pos.le⟩
  let x₁ : Set.Icc (0 : ℝ) (2 * Real.pi) := ⟨2 * Real.pi, Real.two_pi_pos.le, le_rfl⟩
  have hconst : Tendsto (fun _ : ℕ ↦ ‖f x₀ - f x₁‖) atTop (𝓝 0) := by
    refine squeeze_zero (g := fun m : ℕ ↦ 2 * ‖f_m m - f‖) (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) ?_
    · have hsplit : f x₀ - f x₁ = (f x₀ - f_m m x₀) + (f_m m x₁ - f x₁) := by rw [hfm m]; ring
      calc ‖f x₀ - f x₁‖ ≤ ‖f x₀ - f_m m x₀‖ + ‖f_m m x₁ - f x₁‖ := hsplit ▸ norm_add_le _ _
        _ = ‖(f_m m - f) x₀‖ + ‖(f_m m - f) x₁‖ := by
          rw [norm_sub_rev (f x₀), ContinuousMap.sub_apply, ContinuousMap.sub_apply]
        _ ≤ ‖f_m m - f‖ + ‖f_m m - f‖ :=
          add_le_add (ContinuousMap.norm_coe_le_norm _ _) (ContinuousMap.norm_coe_le_norm _ _)
        _ = 2 * ‖f_m m - f‖ := by ring
    · simpa using (tendsto_iff_norm_sub_tendsto_zero.mp htend).const_mul 2
  exact sub_eq_zero.mp (norm_eq_zero.mp (tendsto_const_nhds_iff.mp hconst))

/-- Canonical lift of $f \in C([0, 2\pi]; \mathbb{C})$ with $f(0) = f(2\pi)$ to
$C(\mathbb{R} / 2\pi\mathbb{Z}; \mathbb{C})$. -/
def liftPeriodicI (f : C(Set.Icc (0 : ℝ) (2 * Real.pi), ℂ))
    (hf : IsPeriodicOnI f) : C(AddCircle (2 * Real.pi), ℂ) :=
  ⟨AddCircle.liftIco (2 * Real.pi) 0
    (fun x : ℝ ↦ f (Set.projIcc 0 (2 * Real.pi) Real.two_pi_pos.le x)),
    AddCircle.liftIco_zero_continuous (by simpa [Set.projIcc_left, Set.projIcc_right] using hf)
      (f.continuous.comp continuous_projIcc).continuousOn⟩

theorem liftPeriodicI_def (f : C(Set.Icc (0 : ℝ) (2 * Real.pi), ℂ)) (hf : IsPeriodicOnI f) :
    (liftPeriodicI f hf : AddCircle (2 * Real.pi) → ℂ) = AddCircle.liftIco (2 * Real.pi) 0
      (fun x : ℝ ↦ f (Set.projIcc 0 (2 * Real.pi) Real.two_pi_pos.le x)) := by rfl

/-- On $[0, 2\pi]$, the lifted function agrees pointwise with $f$. -/
@[simp]
theorem liftPeriodicI_coe_apply (f : C(Set.Icc (0 : ℝ) (2 * Real.pi), ℂ))
    (hf : IsPeriodicOnI f) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) (2 * Real.pi)) :
    liftPeriodicI f hf (x : AddCircle (2 * Real.pi)) = f ⟨x, hx⟩ := by
  rcases lt_or_eq_of_le hx.2 with hlt | rfl
  · change AddCircle.liftIco (2 * Real.pi) 0
      (fun y : ℝ ↦ f (Set.projIcc 0 (2 * Real.pi) Real.two_pi_pos.le y)) x = f ⟨x, hx⟩
    rw [AddCircle.liftIco_zero_coe_apply ⟨hx.1, hlt⟩, Set.projIcc_of_mem Real.two_pi_pos.le hx]
  · rw [AddCircle.coe_period]
    change AddCircle.liftIco (2 * Real.pi) 0
      (fun y : ℝ ↦ f (Set.projIcc 0 (2 * Real.pi) Real.two_pi_pos.le y)) (0 : ℝ) = f ⟨_, hx⟩
    rw [AddCircle.liftIco_zero_coe_apply ⟨le_rfl, Real.two_pi_pos⟩, Set.projIcc_left]; exact hf

/-- Lifting periodic continuous functions on $[0, 2\pi]$ to $\mathbb{R} / 2\pi\mathbb{Z}$ preserves
subtraction. -/
theorem liftPeriodicI_sub {f g : C(Set.Icc (0 : ℝ) (2 * Real.pi), ℂ)}
    (hf : IsPeriodicOnI f) (hg : IsPeriodicOnI g) :
    liftPeriodicI (f - g) (hf.sub hg) = liftPeriodicI f hf - liftPeriodicI g hg := by
  ext z; obtain ⟨x, hx, rfl⟩ := AddCircle.eq_coe_Ico z
  simp [show x ∈ Set.Icc (0 : ℝ) (2 * Real.pi) from ⟨hx.1, hx.2.le⟩]

/-- The supremum norm of `liftPeriodicI f hf` equals $\|f\|_{C(I)}$. -/
@[simp]
theorem norm_liftPeriodicI (f : C(Set.Icc (0 : ℝ) (2 * Real.pi), ℂ)) (hf : IsPeriodicOnI f) :
    ‖liftPeriodicI f hf‖ = ‖f‖ := by
  apply le_antisymm
  · rw [ContinuousMap.norm_le _ (norm_nonneg f)]; intro z
    obtain ⟨x, hx, rfl⟩ := AddCircle.eq_coe_Ico z
    have hxIcc : x ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := ⟨hx.1, hx.2.le⟩
    exact liftPeriodicI_coe_apply f hf hxIcc ▸ ContinuousMap.norm_coe_le_norm f ⟨x, hxIcc⟩
  · rw [ContinuousMap.norm_le _ (norm_nonneg (liftPeriodicI f hf))]; rintro ⟨x, hx⟩
    exact liftPeriodicI_coe_apply f hf hx ▸
      ContinuousMap.norm_coe_le_norm (liftPeriodicI f hf) (x : AddCircle (2 * Real.pi))

/-- Uniform convergence $f_m \to f$ in $C(I)$ lifts to $C(\mathbb{R} / 2\pi\mathbb{Z})$. -/
theorem tendsto_liftPeriodicI {f : C(Set.Icc (0 : ℝ) (2 * Real.pi), ℂ)}
    {f_m : ℕ → C(Set.Icc (0 : ℝ) (2 * Real.pi), ℂ)}
    (hf : IsPeriodicOnI f) (hfm : ∀ m : ℕ, IsPeriodicOnI (f_m m))
    (htend : Tendsto f_m atTop (𝓝 f)) :
    Tendsto (fun m : ℕ ↦ liftPeriodicI (f_m m) (hfm m)) atTop (𝓝 (liftPeriodicI f hf)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero] at htend ⊢
  exact htend.congr fun m ↦ by rw [← liftPeriodicI_sub (hfm m) hf, norm_liftPeriodicI]

/-- $L^1(I)$ bound $\int_0^{2\pi} \|f(x)\|\,dx \le 2\pi \|f\|_{C(I)}$ for periodic $f \in C(I)$. -/
theorem intervalIntegral_norm_liftPeriodicI_le (f : C(Set.Icc (0 : ℝ) (2 * Real.pi), ℂ))
    (hf : IsPeriodicOnI f) :
    ∫ x in (0 : ℝ)..2 * Real.pi, ‖liftPeriodicI f hf x‖ ≤ 2 * Real.pi * ‖f‖ := by
  have hcont : Continuous fun x : ℝ ↦ ‖liftPeriodicI f hf x‖ := by fun_prop
  calc ∫ x in (0 : ℝ)..2 * Real.pi, ‖liftPeriodicI f hf x‖
      ≤ ∫ _ in (0 : ℝ)..2 * Real.pi, ‖f‖ :=
        intervalIntegral.integral_mono_on Real.two_pi_pos.le
          (hcont.intervalIntegrable 0 (2 * Real.pi)) intervalIntegrable_const fun x hx ↦
          liftPeriodicI_coe_apply f hf hx ▸ ContinuousMap.norm_coe_le_norm f ⟨x, hx⟩
    _ = 2 * Real.pi * ‖f‖ := by simp

/-- Lebesgue $L^2(I)$ bound $\sqrt{\int_0^{2\pi} \|f(x)\|^2\,dx} \le \sqrt{2\pi}\|f\|_{C(I)}$ for
periodic $f \in C(I)$. -/
theorem sqrt_intervalIntegral_norm_sq_liftPeriodicI_le (f : C(Set.Icc (0 : ℝ) (2 * Real.pi), ℂ))
    (hf : IsPeriodicOnI f) :
    Real.sqrt (∫ x in (0 : ℝ)..2 * Real.pi, ‖liftPeriodicI f hf x‖ ^ 2) ≤
      Real.sqrt (2 * Real.pi) * ‖f‖ := by
  have hcont : Continuous fun x : ℝ ↦ ‖liftPeriodicI f hf x‖ ^ 2 := by fun_prop
  have hsq : ∫ x in (0 : ℝ)..2 * Real.pi, ‖liftPeriodicI f hf x‖ ^ 2 ≤
      (2 * Real.pi) * ‖f‖ ^ 2 := by
    calc ∫ x in (0 : ℝ)..2 * Real.pi, ‖liftPeriodicI f hf x‖ ^ 2
        ≤ ∫ _ in (0 : ℝ)..2 * Real.pi, ‖f‖ ^ 2 :=
          intervalIntegral.integral_mono_on Real.two_pi_pos.le
            (hcont.intervalIntegrable 0 (2 * Real.pi)) intervalIntegrable_const fun x hx ↦
            pow_le_pow_left₀ (norm_nonneg _)
              (liftPeriodicI_coe_apply f hf hx ▸ ContinuousMap.norm_coe_le_norm f ⟨x, hx⟩) 2
      _ = (2 * Real.pi) * ‖f‖ ^ 2 := by simp
  calc Real.sqrt (∫ x in (0 : ℝ)..2 * Real.pi, ‖liftPeriodicI f hf x‖ ^ 2)
      ≤ Real.sqrt ((2 * Real.pi) * ‖f‖ ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (2 * Real.pi) * ‖f‖ := by
        rw [Real.sqrt_mul Real.two_pi_pos.le, Real.sqrt_sq (norm_nonneg f)]

/-- Normalized $L^2$ bound on $\mathbb{R} / 2\pi\mathbb{Z}$ for `liftPeriodicI f hf`. -/
theorem norm_toLp_liftPeriodicI_le (f : C(Set.Icc (0 : ℝ) (2 * Real.pi), ℂ))
    (hf : IsPeriodicOnI f) :
    ‖ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ (liftPeriodicI f hf)‖ ≤ ‖f‖ := by
  have hμ : measureUnivNNReal (AddCircle.haarAddCircle (T := 2 * Real.pi)) = 1 :=
    ENNReal.coe_eq_one.mp ((coe_measureUnivNNReal _).trans measure_univ)
  have hop : ‖(ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ :
      C(AddCircle (2 * Real.pi), ℂ) →L[ℂ]
        Lp ℂ 2 (AddCircle.haarAddCircle (T := 2 * Real.pi)))‖ ≤ 1 :=
    (ContinuousMap.toLp_norm_le (AddCircle.haarAddCircle (T := 2 * Real.pi))).trans (by simp [hμ])
  exact ((ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right hop (norm_nonneg _))).trans_eq
    (by rw [one_mul, norm_liftPeriodicI])

/-- Fourier coefficients of `liftPeriodicI f hf` match `fourierCoeffOn` on $(0, 2\pi]$. -/
theorem fourierCoeff_liftPeriodicI_eq_fourierCoeffOn
    (f : C(Set.Icc (0 : ℝ) (2 * Real.pi), ℂ)) (hf : IsPeriodicOnI f) (n : ℤ) :
    fourierCoeff (liftPeriodicI f hf) n =
      fourierCoeffOn Real.two_pi_pos (Function.extend Subtype.val f 0) n := by
  rw [fourierCoeff_eq_intervalIntegral _ n 0, fourierCoeffOn_eq_integral]
  simp only [zero_add, sub_zero]; congr 1
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  rw [Set.uIcc_of_le Real.two_pi_pos.le] at hx
  rw [smul_eq_mul, smul_eq_mul, fourier_coe_apply, fourier_coe_apply,
    liftPeriodicI_coe_apply f hf hx, Subtype.val_injective.extend_apply f 0 ⟨x, hx⟩]; simp

/-- Explicit interval-integral formula for the Fourier coefficients of `liftPeriodicI f hf`. -/
theorem fourierCoeff_liftPeriodicI_eq_intervalIntegral
    (f : C(Set.Icc (0 : ℝ) (2 * Real.pi), ℂ)) (hf : IsPeriodicOnI f) (n : ℤ) :
    fourierCoeff (liftPeriodicI f hf) n = (2 * Real.pi)⁻¹ • ∫ x in (0 : ℝ)..2 * Real.pi,
      Complex.exp (-Complex.I * (n : ℂ) * (x : ℂ)) * liftPeriodicI f hf x := by
  rw [fourierCoeff_eq_intervalIntegral _ n 0, zero_add, one_div]; congr 1
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  rw [smul_eq_mul, fourier_coe_apply]; congr 2
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by norm_cast; exact Real.two_pi_pos.ne'
  field_simp [hpi]; push_cast; ring

private theorem fourierCoeff_zero_eq_zero_iff_intervalIntegral_eq_zero
    (g : AddCircle (2 * Real.pi) → ℂ) :
    fourierCoeff g 0 = 0 ↔ ∫ x in (0 : ℝ)..2 * Real.pi, g x = 0 := by
  rw [fourierCoeff_eq_intervalIntegral g 0 0, zero_add, neg_zero]
  have h1 : (∫ x in (0 : ℝ)..2 * Real.pi, @fourier (2 * Real.pi) 0 x • g x) =
      ∫ x in (0 : ℝ)..2 * Real.pi, g x := intervalIntegral.integral_congr fun _ _ ↦ by simp
  rw [h1, Complex.real_smul]
  have hpi : ((1 / (2 * Real.pi) : ℝ) : ℂ) ≠ 0 := by
    norm_cast; exact one_div_ne_zero Real.two_pi_pos.ne'
  exact mul_eq_zero_iff_left hpi

/-! ### Periodic Sobolev space $H^4(I)$, boundary conditions, paper norm, and $H_0^4(I)$ -/

/-- First circle derivative $d/dx : H^4(I) \to H^3(I)$ on $\mathbb{R} / 2\pi\mathbb{Z}$. -/
def firstDerivCircle : TauCeti.CircleSobolev 4 ℂ →L[ℂ] TauCeti.CircleSobolev 3 ℂ :=
  TauCeti.CircleSobolev.derivative (2 * Real.pi) (by norm_num)

/-- Second circle derivative $d^2/dx^2 : H^4(I) \to H^2(I)$ on $\mathbb{R} / 2\pi\mathbb{Z}$. -/
def secondDerivCircle : TauCeti.CircleSobolev 4 ℂ →L[ℂ] TauCeti.CircleSobolev 2 ℂ :=
  (TauCeti.CircleSobolev.derivative (2 * Real.pi) (by norm_num)).comp firstDerivCircle

/-- Third circle derivative $d^3/dx^3 : H^4(I) \to H^1(I)$ on $\mathbb{R} / 2\pi\mathbb{Z}$. -/
def thirdDerivCircle : TauCeti.CircleSobolev 4 ℂ →L[ℂ] TauCeti.CircleSobolev 1 ℂ :=
  (TauCeti.CircleSobolev.derivative (2 * Real.pi) (by norm_num)).comp secondDerivCircle

/-- Fourth circle derivative $d^4/dx^4 : H^4(I) \to H^0(I)$ on $\mathbb{R} / 2\pi\mathbb{Z}$. -/
def fourthDerivCircle : TauCeti.CircleSobolev 4 ℂ →L[ℂ] TauCeti.CircleSobolev 0 ℂ :=
  (TauCeti.CircleSobolev.derivative (2 * Real.pi) (by norm_num)).comp thirdDerivCircle

private theorem two_pi_I_mul_div_two_pi (n : ℤ) :
    (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) / ((2 * Real.pi : ℝ) : ℂ)) =
      Complex.I * (n : ℂ) := by
  push_cast
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by norm_cast; exact Real.two_pi_pos.ne'
  exact (show 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) =
    (2 * (Real.pi : ℂ)) * (Complex.I * (n : ℂ)) by ring) ▸ mul_div_cancel_left₀ _ hpi

@[simp] theorem coeff_firstDerivCircle (u : TauCeti.CircleSobolev 4 ℂ) (n : ℤ) :
    (firstDerivCircle u).coeff n = (Complex.I * (n : ℂ)) * u.coeff n := by
  rw [firstDerivCircle, TauCeti.CircleSobolev.coeff_derivative, smul_eq_mul,
    two_pi_I_mul_div_two_pi]

@[simp] theorem coeff_secondDerivCircle (u : TauCeti.CircleSobolev 4 ℂ) (n : ℤ) :
    (secondDerivCircle u).coeff n = -((n : ℂ) ^ 2) * u.coeff n := by
  rw [secondDerivCircle, ContinuousLinearMap.coe_comp, Function.comp_apply,
    TauCeti.CircleSobolev.coeff_derivative, coeff_firstDerivCircle, smul_eq_mul,
    two_pi_I_mul_div_two_pi]
  exact (show (Complex.I * (n : ℂ)) * ((Complex.I * (n : ℂ)) * u.coeff n) =
    Complex.I ^ 2 * (n : ℂ) ^ 2 * u.coeff n by ring).trans (by rw [Complex.I_sq]; ring)

@[simp] theorem coeff_thirdDerivCircle (u : TauCeti.CircleSobolev 4 ℂ) (n : ℤ) :
    (thirdDerivCircle u).coeff n = -(Complex.I * (n : ℂ) ^ 3) * u.coeff n := by
  rw [thirdDerivCircle, ContinuousLinearMap.coe_comp, Function.comp_apply,
    TauCeti.CircleSobolev.coeff_derivative, coeff_secondDerivCircle, smul_eq_mul,
    two_pi_I_mul_div_two_pi]; ring

@[simp] theorem coeff_fourthDerivCircle (u : TauCeti.CircleSobolev 4 ℂ) (n : ℤ) :
    (fourthDerivCircle u).coeff n = ((n : ℂ) ^ 4) * u.coeff n := by
  rw [fourthDerivCircle, ContinuousLinearMap.coe_comp, Function.comp_apply,
    TauCeti.CircleSobolev.coeff_derivative, coeff_thirdDerivCircle, smul_eq_mul,
    two_pi_I_mul_div_two_pi]
  exact (show (Complex.I * (n : ℂ)) * (-(Complex.I * (n : ℂ) ^ 3) * u.coeff n) =
    -(Complex.I ^ 2) * (n : ℂ) ^ 4 * u.coeff n by ring).trans (by rw [Complex.I_sq]; ring)

/-- Every $u \in H^4(I)$ (`TauCeti.CircleSobolev 4 ℂ`) has a three-times classically differentiable
real-line representative $U(x)$ satisfying $U^{(k)}(0) = U^{(k)}(2\pi)$ for $k = 0, 1, 2, 3$ and a
square-integrable fourth weak derivative in $L^2(\mathbb{R} / 2\pi\mathbb{Z})$. -/
theorem periodicH4_boundary_conditions (u : TauCeti.CircleSobolev 4 ℂ) :
    let u₀ := TauCeti.CircleSobolev.toContinuousMap (2 * Real.pi) (by norm_num) u
    let u₁ := TauCeti.CircleSobolev.toContinuousMap (2 * Real.pi) (by norm_num) (firstDerivCircle u)
    let u₂ := TauCeti.CircleSobolev.toContinuousMap (2 * Real.pi) (by norm_num)
      (secondDerivCircle u)
    let u₃ := TauCeti.CircleSobolev.toContinuousMap (2 * Real.pi) (by norm_num) (thirdDerivCircle u)
    let U : ℝ → ℂ := fun x ↦ u₀ x
    (∀ x : ℝ, HasDerivAt U (u₁ x) x) ∧ (∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ u₁ y) (u₂ x) x) ∧
      (∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ u₂ y) (u₃ x) x) ∧ U 0 = U (2 * Real.pi) ∧
      deriv U 0 = deriv U (2 * Real.pi) ∧ deriv (deriv U) 0 = deriv (deriv U) (2 * Real.pi) ∧
      deriv (deriv (deriv U)) 0 = deriv (deriv (deriv U)) (2 * Real.pi) ∧
      ∃ u₄ : Lp ℂ 2 (AddCircle.haarAddCircle (T := 2 * Real.pi)),
        ∀ n : ℤ, fourierCoeff u₄ n = (Complex.I * (n : ℂ)) * fourierCoeff u₃ n ∧
          fourierCoeff u₄ n = ((n : ℂ) ^ 4) * fourierCoeff u₀ n := by
  intro u₀ u₁ u₂ u₃ U
  have hd0 : ∀ x : ℝ, HasDerivAt U (u₁ x) x :=
    TauCeti.CircleSobolev.hasDerivAt_toContinuousMap (2 * Real.pi) (by norm_num) (by norm_num) u
  have hd1 : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ u₁ y) (u₂ x) x :=
    TauCeti.CircleSobolev.hasDerivAt_toContinuousMap (2 * Real.pi) (by norm_num) (by norm_num)
      (firstDerivCircle u)
  have hd2 : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ u₂ y) (u₃ x) x :=
    TauCeti.CircleSobolev.hasDerivAt_toContinuousMap (2 * Real.pi) (by norm_num) (by norm_num)
      (secondDerivCircle u)
  have hderiv1 : deriv U = fun x : ℝ ↦ u₁ x := funext fun x ↦ (hd0 x).deriv
  have hderiv2 : deriv (deriv U) = fun x : ℝ ↦ u₂ x := hderiv1 ▸ funext fun x ↦ (hd1 x).deriv
  have hderiv3 : deriv (deriv (deriv U)) = fun x : ℝ ↦ u₃ x :=
    hderiv2 ▸ funext fun x ↦ (hd2 x).deriv
  have hper (g : C(AddCircle (2 * Real.pi), ℂ)) :
      g ((0 : ℝ) : AddCircle (2 * Real.pi)) = g ((2 * Real.pi : ℝ) : AddCircle (2 * Real.pi)) := by
    rw [AddCircle.coe_period, QuotientAddGroup.mk_zero]
  refine ⟨hd0, hd1, hd2, hper u₀, hderiv1 ▸ hper u₁, hderiv2 ▸ hper u₂, hderiv3 ▸ hper u₃,
    ⟨TauCeti.CircleSobolev.toLpₗᵢ (2 * Real.pi) (fourthDerivCircle u), fun n ↦ ?_⟩⟩
  rw [TauCeti.CircleSobolev.fourierCoeff_toLpₗᵢ, coeff_fourthDerivCircle,
    TauCeti.CircleSobolev.fourierCoeff_toContinuousMap, coeff_thirdDerivCircle,
    TauCeti.CircleSobolev.fourierCoeff_toContinuousMap]
  exact ⟨(show ((n : ℂ) ^ 4) * u.coeff n = -(Complex.I ^ 2) * (n : ℂ) ^ 4 * u.coeff n by
    rw [Complex.I_sq]; ring).trans (by ring), rfl⟩

/-- The paper's $H^4(I)$ norm $(\|u\|_{L^2(I)}^2 + \|u''''\|_{L^2(I)}^2)^{1/2}$ on $[0, 2\pi]$. -/
def periodicH4PaperNorm (u : TauCeti.CircleSobolev 4 ℂ) : ℝ :=
  Real.sqrt (2 * Real.pi * (‖TauCeti.CircleSobolev.inclusion (show (0 : ℝ) ≤ 4 by norm_num) u‖ ^ 2 +
    ‖fourthDerivCircle u‖ ^ 2))

theorem periodicH4PaperNorm_def (u : TauCeti.CircleSobolev 4 ℂ) :
    periodicH4PaperNorm u = Real.sqrt (2 * Real.pi *
      (‖TauCeti.CircleSobolev.inclusion (show (0 : ℝ) ≤ 4 by norm_num) u‖ ^ 2 +
        ‖fourthDerivCircle u‖ ^ 2)) := by rfl

private theorem abs_pow_four_sq (x : ℝ) : (|x| ^ 4) ^ 2 = x ^ 8 :=
  (show (|x| ^ 4) ^ 2 = (|x| ^ 2) ^ 4 by ring).trans (by rw [sq_abs]; ring)

private theorem one_add_abs_pow_eight_le (x : ℝ) : (1 + |x|) ^ 8 ≤ 128 * (1 + x ^ 8) := by
  have h2 : (1 + |x|) ^ 2 ≤ 2 * (1 + x ^ 2) := by nlinarith [sq_abs x, sq_nonneg (1 - |x|)]
  have h4 : (1 + |x|) ^ 4 ≤ 8 * (1 + x ^ 4) := by
    calc (1 + |x|) ^ 4 = ((1 + |x|) ^ 2) ^ 2 := by ring
      _ ≤ (2 * (1 + x ^ 2)) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
      _ ≤ 8 * (1 + x ^ 4) := by nlinarith [sq_nonneg (1 - x ^ 2)]
  calc (1 + |x|) ^ 8 = ((1 + |x|) ^ 4) ^ 2 := by ring
    _ ≤ (8 * (1 + x ^ 4)) ^ 2 := pow_le_pow_left₀ (by positivity) h4 2
    _ ≤ 128 * (1 + x ^ 8) := by nlinarith [sq_nonneg (1 - x ^ 4)]

private theorem one_add_pow_eight_le (x : ℝ) : 1 + x ^ 8 ≤ 2 * (1 + |x|) ^ 8 := by
  have h1 : 1 ≤ (1 + |x|) ^ 8 := one_le_pow₀ (by linarith [abs_nonneg x])
  have hx8 : x ^ 8 = |x| ^ 8 := (abs_pow_four_sq x).symm.trans (by ring)
  linarith [hx8 ▸ pow_le_pow_left₀ (abs_nonneg x) (by linarith : |x| ≤ 1 + |x|) 8]

/-- Equivalence of `periodicH4PaperNorm` with the canonical norm on `TauCeti.CircleSobolev 4 ℂ`. -/
theorem periodicH4PaperNorm_equiv :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ u : TauCeti.CircleSobolev 4 ℂ,
      c₁ * ‖u‖ ≤ periodicH4PaperNorm u ∧ periodicH4PaperNorm u ≤ c₂ * ‖u‖ := by
  refine ⟨Real.sqrt (2 * Real.pi / 128), Real.sqrt_pos.mpr (by positivity),
    Real.sqrt (4 * Real.pi), Real.sqrt_pos.mpr (by positivity), fun u ↦ ?_⟩
  let u₀ := TauCeti.CircleSobolev.inclusion (show (0 : ℝ) ≤ 4 by norm_num) u
  have hsum_u := TauCeti.CircleSobolev.hasSum_norm_sq u
  have hsum_04 := (TauCeti.CircleSobolev.hasSum_norm_sq u₀).add
    (TauCeti.CircleSobolev.hasSum_norm_sq (fourthDerivCircle u))
  have hterm (n : ℤ) : TauCeti.CircleSobolev.weight (2 * 0) n * ‖u₀.coeff n‖ ^ 2 +
      TauCeti.CircleSobolev.weight (2 * 0) n * ‖(fourthDerivCircle u).coeff n‖ ^ 2 =
      (1 + (n : ℝ) ^ 8) * ‖u.coeff n‖ ^ 2 := by
    dsimp only [u₀]
    simp only [mul_zero, TauCeti.CircleSobolev.weight_zero_left, one_mul,
      TauCeti.CircleSobolev.coeff_inclusion, coeff_fourthDerivCircle, norm_mul, norm_pow,
      Complex.norm_intCast, mul_pow, abs_pow_four_sq]; ring
  have hw8 (n : ℤ) : TauCeti.CircleSobolev.weight (2 * 4) n = (1 + |(n : ℝ)|) ^ 8 := by
    rw [TauCeti.CircleSobolev.weight_def, show (2 : ℝ) * 4 = (8 : ℕ) by norm_num, Real.rpow_natCast]
  have hlow_sq : ‖u‖ ^ 2 ≤ 128 * (‖u₀‖ ^ 2 + ‖fourthDerivCircle u‖ ^ 2) := by
    refine hasSum_le (fun n ↦ ?_) hsum_u (hsum_04.mul_left 128)
    rw [hw8, hterm]; nlinarith [one_add_abs_pow_eight_le n, sq_nonneg (‖u.coeff n‖)]
  have hhigh_sq : ‖u₀‖ ^ 2 + ‖fourthDerivCircle u‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 := by
    refine hasSum_le (fun n ↦ ?_) hsum_04 (hsum_u.mul_left 2)
    rw [hw8, hterm]; nlinarith [one_add_pow_eight_le n, sq_nonneg (‖u.coeff n‖)]
  constructor <;>
    · rw [← Real.sqrt_sq (norm_nonneg u), ← Real.sqrt_mul (by positivity), periodicH4PaperNorm_def]
      exact Real.sqrt_le_sqrt (by nlinarith [Real.two_pi_pos])

/-- Constrained zero-mean subspace $H_0^4(I) = \{u \in H^4(I) \mid (u, 1)_{L^2(I)} = 0\}$. -/
def periodicH4ZeroMean : Submodule ℂ (TauCeti.CircleSobolev 4 ℂ) where
  carrier := {u | u.coeff 0 = 0}
  add_mem' {u v} hu hv := by
    simp only [Set.mem_ofPred_eq, TauCeti.CircleSobolev.coeff_add, Pi.add_apply] at hu hv ⊢
    simp [hu, hv]
  zero_mem' := by simp
  smul_mem' c {u} hu := by
    simp only [Set.mem_ofPred_eq, TauCeti.CircleSobolev.coeff_smul, Pi.smul_apply] at hu ⊢
    simp [hu]

@[simp] theorem mem_periodicH4ZeroMean_iff (u : TauCeti.CircleSobolev 4 ℂ) :
    u ∈ periodicH4ZeroMean ↔ u.coeff 0 = 0 := by rfl

/-- The constrained subspace $H_0^4(I)$ is closed in $H^4(I)$, hence a Hilbert space. -/
theorem isClosed_periodicH4ZeroMean :
    IsClosed (periodicH4ZeroMean : Set (TauCeti.CircleSobolev 4 ℂ)) := by
  have heq : (periodicH4ZeroMean : Set (TauCeti.CircleSobolev 4 ℂ)) =
      (TauCeti.CircleSobolev.coeffCLM 0 : TauCeti.CircleSobolev 4 ℂ →L[ℂ] ℂ) ⁻¹' {0} := by
    ext u; simp
  exact heq ▸ isClosed_singleton.preimage (TauCeti.CircleSobolev.coeffCLM 0).continuous

/-- Membership in $H_0^4(I)$ is equivalent to $\int_0^{2\pi} u(x)\,dx = 0$. -/
theorem mem_periodicH4ZeroMean_iff_integral_eq_zero (u : TauCeti.CircleSobolev 4 ℂ) :
    u ∈ periodicH4ZeroMean ↔ ∫ x in (0 : ℝ)..2 * Real.pi,
      TauCeti.CircleSobolev.toContinuousMap (2 * Real.pi) (by norm_num) u x = 0 := by
  rw [mem_periodicH4ZeroMean_iff,
    ← TauCeti.CircleSobolev.fourierCoeff_toContinuousMap (2 * Real.pi) (by norm_num) u 0]
  exact fourierCoeff_zero_eq_zero_iff_intervalIntegral_eq_zero _

/-! ### Differential operator $l_{a,b} : H^4(I) \to L^2(I)$ -/

/-- Differential operator $-d^2/dx^2 + d^4/dx^4 - b\,d/dx - a$ from $H^4(I)$ to $H^0(I)$. -/
def periodicOpSobolev (a b : ℝ) : TauCeti.CircleSobolev 4 ℂ →L[ℂ] TauCeti.CircleSobolev 0 ℂ :=
  -(TauCeti.CircleSobolev.inclusion (show (0 : ℝ) ≤ 2 by norm_num)).comp secondDerivCircle +
    fourthDerivCircle - (b : ℂ) • (TauCeti.CircleSobolev.inclusion (show (0 : ℝ) ≤ 3 by
      norm_num)).comp firstDerivCircle -
    (a : ℂ) • TauCeti.CircleSobolev.inclusion (show (0 : ℝ) ≤ 4 by norm_num)

theorem periodicOpSobolev_apply (a b : ℝ) (u : TauCeti.CircleSobolev 4 ℂ) :
    periodicOpSobolev a b u =
      -TauCeti.CircleSobolev.inclusion (show (0 : ℝ) ≤ 2 by norm_num) (secondDerivCircle u) +
        fourthDerivCircle u - (b : ℂ) • TauCeti.CircleSobolev.inclusion
          (show (0 : ℝ) ≤ 3 by norm_num) (firstDerivCircle u) -
        (a : ℂ) • TauCeti.CircleSobolev.inclusion (show (0 : ℝ) ≤ 4 by norm_num) u := by rfl

/-- In the Fourier basis, `periodicOpSobolev a b` multiplies mode $n$ by $\lambda_{a,b}(n)$. -/
@[simp] theorem coeff_periodicOpSobolev (a b : ℝ) (u : TauCeti.CircleSobolev 4 ℂ) (n : ℤ) :
    (periodicOpSobolev a b u).coeff n = symbol a b (n : ℝ) * u.coeff n := by
  simp only [periodicOpSobolev_apply, TauCeti.CircleSobolev.coeff_sub,
    TauCeti.CircleSobolev.coeff_add, TauCeti.CircleSobolev.coeff_neg,
    TauCeti.CircleSobolev.coeff_smul, TauCeti.CircleSobolev.coeff_inclusion, Pi.sub_apply,
    Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, coeff_secondDerivCircle,
    coeff_fourthDerivCircle, coeff_firstDerivCircle, symbol_def]; push_cast; ring

/-- Operator $l_{a,b} = -d^2/dx^2 + d^4/dx^4 - b\,d/dx - a$ from $H^4(I)$ to
$L^2(\mathbb{R} / 2\pi\mathbb{Z})$. -/
def periodicOp (a b : ℝ) :
    TauCeti.CircleSobolev 4 ℂ →L[ℂ] Lp ℂ 2 (AddCircle.haarAddCircle (T := 2 * Real.pi)) :=
  (TauCeti.CircleSobolev.toLpₗᵢ (2 * Real.pi) : TauCeti.CircleSobolev 0 ℂ →L[ℂ]
    Lp ℂ 2 (AddCircle.haarAddCircle (T := 2 * Real.pi))).comp (periodicOpSobolev a b)

theorem periodicOp_def (a b : ℝ) (u : TauCeti.CircleSobolev 4 ℂ) :
    periodicOp a b u = TauCeti.CircleSobolev.toLpₗᵢ (2 * Real.pi) (periodicOpSobolev a b u) := by
  rfl

@[simp] theorem fourierCoeff_periodicOp (a b : ℝ) (u : TauCeti.CircleSobolev 4 ℂ) (n : ℤ) :
    fourierCoeff (periodicOp a b u) n = symbol a b (n : ℝ) * u.coeff n := by
  rw [periodicOp_def, TauCeti.CircleSobolev.fourierCoeff_toLpₗᵢ, coeff_periodicOpSobolev]

/-- Fourier-coefficient characterization of $l_{a,b} u = g$ in $L^2(I)$. -/
theorem periodicOp_eq_iff_fourierCoeff (a b : ℝ) (u : TauCeti.CircleSobolev 4 ℂ)
    (g : Lp ℂ 2 (AddCircle.haarAddCircle (T := 2 * Real.pi))) :
    periodicOp a b u = g ↔ ∀ n : ℤ, symbol a b (n : ℝ) * u.coeff n = fourierCoeff g n := by
  refine ⟨fun h n ↦ by rw [← h, fourierCoeff_periodicOp], fun h ↦ ?_⟩
  refine (TauCeti.CircleSobolev.toLpₗᵢ (2 * Real.pi)).symm.injective (TauCeti.CircleSobolev.ext
    (funext fun n ↦ ?_))
  rw [periodicOp_def, LinearIsometryEquiv.symm_apply_apply,
    TauCeti.CircleSobolev.coeff_toLpₗᵢ_symm, coeff_periodicOpSobolev, h]

/-! ### Elliptic regularity, injectivity, and a priori bounds on $H^4(I)$ -/

private theorem exists_circleSobolev_four_of_symbol_mul_memℓp (a b : ℝ) {c : ℤ → ℂ}
    (hc0 : Memℓp c 2) (hcsym : Memℓp (fun n : ℤ ↦ symbol a b (n : ℝ) * c n) 2) :
    ∃ u : TauCeti.CircleSobolev 4 ℂ, u.coeff = c := by
  rw [TauCeti.CircleSobolev.exists_coeff_eq_iff, TauCeti.CircleSobolev.memℓp_weight_smul_iff]
  have hc0_sum : Summable fun n : ℤ ↦ ‖c n‖ ^ 2 := by
    simpa [Real.rpow_two] using hc0.summable (by norm_num)
  have hsym0_mem : Memℓp (fun n : ℤ ↦ symbol 0 b (n : ℝ) * c n) 2 := by
    have heq : (fun n : ℤ ↦ symbol 0 b (n : ℝ) * c n) =
        (fun n : ℤ ↦ symbol a b (n : ℝ) * c n) + fun n : ℤ ↦ (a : ℂ) * c n := by
      ext n; simp only [Pi.add_apply, symbol_def]; push_cast; ring
    exact heq ▸ hcsym.add (hc0.const_smul (a : ℂ))
  have hsym0_sum : Summable fun n : ℤ ↦ ‖symbol 0 b (n : ℝ) * c n‖ ^ 2 := by
    simpa [Real.rpow_two] using hsym0_mem.summable (by norm_num)
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun n ↦ ?_)
    ((hc0_sum.add hsym0_sum).mul_left 128)
  have hw8 : (TauCeti.CircleSobolev.weight 4 n * ‖c n‖) ^ 2 = (1 + |(n : ℝ)|) ^ 8 * ‖c n‖ ^ 2 := by
    rw [mul_pow, ← Real.rpow_natCast _ 2, TauCeti.CircleSobolev.weight_def,
      ← Real.rpow_mul (by positivity), show (4 : ℝ) * (2 : ℕ) = (8 : ℕ) by norm_num,
      Real.rpow_natCast]
  have hn8 : (n : ℝ) ^ 8 ≤ ‖symbol 0 b (n : ℝ)‖ ^ 2 := by
    rw [Complex.sq_norm, normSq_symbol]; nlinarith [sq_nonneg ((n : ℝ) ^ 2), sq_nonneg (b * n)]
  rw [hw8, norm_mul, mul_pow]; nlinarith [one_add_abs_pow_eight_le n, sq_nonneg ‖c n‖]

/-- Periodic $L^2 \to H^4$ elliptic regularity: any $u_0 \in L^2(\mathbb{R} / 2\pi\mathbb{Z})$ whose
Fourier modes satisfy $\lambda_{a,b}(n) \widehat{u_0}(n) = \widehat{g}(n)$ for $g \in L^2$ lifts to
$u \in H^4(I)$ solving $l_{a,b} u = g$. -/
theorem exists_periodicH4_of_l2_fourierCoeff (a b : ℝ)
    {u₀ g : Lp ℂ 2 (AddCircle.haarAddCircle (T := 2 * Real.pi))}
    (hmode : ∀ n : ℤ, symbol a b (n : ℝ) * fourierCoeff u₀ n = fourierCoeff g n) :
    ∃ u : TauCeti.CircleSobolev 4 ℂ,
      TauCeti.CircleSobolev.toLpₗᵢ (2 * Real.pi)
        (TauCeti.CircleSobolev.inclusion (show (0 : ℝ) ≤ 4 by norm_num) u) = u₀ ∧
      periodicOp a b u = g := by
  let v₀ := (TauCeti.CircleSobolev.toLpₗᵢ (2 * Real.pi)).symm u₀
  let g₀ := (TauCeti.CircleSobolev.toLpₗᵢ (2 * Real.pi)).symm g
  have hv₀ (n : ℤ) : v₀.coeff n = fourierCoeff u₀ n :=
    TauCeti.CircleSobolev.coeff_toLpₗᵢ_symm (2 * Real.pi) u₀ n
  have hg₀ (n : ℤ) : g₀.coeff n = fourierCoeff g n :=
    TauCeti.CircleSobolev.coeff_toLpₗᵢ_symm (2 * Real.pi) g n
  have hc0 : Memℓp (fun n : ℤ ↦ fourierCoeff u₀ n) 2 := by
    have hmem := TauCeti.CircleSobolev.memℓp_of_forall_le (a := v₀) (t := 0)
      (c := fun n : ℤ ↦ fourierCoeff u₀ n) (C := 1) fun n ↦ by
        simp [TauCeti.CircleSobolev.weight_zero_left, hv₀]
    simpa using hmem
  have hcsym : Memℓp (fun n : ℤ ↦ symbol a b (n : ℝ) * fourierCoeff u₀ n) 2 := by
    have hmem := TauCeti.CircleSobolev.memℓp_of_forall_le (a := g₀) (t := 0)
      (c := fun n ↦ symbol a b (n : ℝ) * fourierCoeff u₀ n) (C := 1) fun n ↦ by
        simp [hmode n, hg₀]
    simpa using hmem
  obtain ⟨u, hu⟩ := exists_circleSobolev_four_of_symbol_mul_memℓp a b hc0 hcsym
  refine ⟨u, ?_, (periodicOp_eq_iff_fourierCoeff a b u g).mpr fun n ↦ hu ▸ hmode n⟩
  refine (TauCeti.CircleSobolev.toLpₗᵢ (2 * Real.pi)).symm.injective
    (TauCeti.CircleSobolev.ext (funext fun n ↦ ?_))
  rw [LinearIsometryEquiv.symm_apply_apply, TauCeti.CircleSobolev.coeff_inclusion,
    TauCeti.CircleSobolev.coeff_toLpₗᵢ_symm, hu]

private theorem exists_sol_of_coeff_bound (a b : ℝ)
    (g : Lp ℂ 2 (AddCircle.haarAddCircle (T := 2 * Real.pi))) {c : ℤ → ℂ} {K : ℝ}
    (hbound : ∀ n : ℤ, ‖c n‖ ≤ K * ‖fourierCoeff g n‖)
    (heq : ∀ n : ℤ, symbol a b (n : ℝ) * c n = fourierCoeff g n) :
    ∃ u : TauCeti.CircleSobolev 4 ℂ, u.coeff = c ∧ periodicOp a b u = g := by
  let g₀ := (TauCeti.CircleSobolev.toLpₗᵢ (2 * Real.pi)).symm g
  have hg₀ (n : ℤ) : g₀.coeff n = fourierCoeff g n :=
    TauCeti.CircleSobolev.coeff_toLpₗᵢ_symm (2 * Real.pi) g n
  have hc0 : Memℓp c 2 := by
    have hmem := TauCeti.CircleSobolev.memℓp_of_forall_le (a := g₀) (t := 0) (C := K) fun n ↦ by
      simpa [TauCeti.CircleSobolev.weight_zero_left, hg₀] using hbound n
    simpa using hmem
  have hcsym : Memℓp (fun n : ℤ ↦ symbol a b (n : ℝ) * c n) 2 := by
    have hmem := TauCeti.CircleSobolev.memℓp_of_forall_le (a := g₀) (t := 0)
      (c := fun n ↦ symbol a b (n : ℝ) * c n) (C := 1) fun n ↦ by simp [heq n, hg₀]
    simpa using hmem
  obtain ⟨u, hu⟩ := exists_circleSobolev_four_of_symbol_mul_memℓp a b hc0 hcsym
  exact ⟨u, hu, (periodicOp_eq_iff_fourierCoeff a b u g).mpr fun n ↦ hu ▸ heq n⟩

/-- Trivial kernel of $l_{a,b} : H^4(I) \to L^2(I)$ when $a > 0$ and $b \ne 0$. -/
theorem periodicOp_injective_of_pos {a b : ℝ} (ha : 0 < a) (hb : b ≠ 0) :
    Function.Injective (periodicOp a b) := by
  intro u₁ u₂ h; ext n
  have hn := (periodicOp_eq_iff_fourierCoeff a b u₁ (periodicOp a b u₂)).mp h n
  exact mul_left_cancel₀ (symbol_ne_zero hb (Or.inl ha)) (by rwa [fourierCoeff_periodicOp] at hn)

/-- Trivial kernel of $l_{0,b}$ restricted to $H_0^4(I)$ when $b \ne 0$. -/
theorem periodicOp_zero_injective_on_zeroMean {b : ℝ} (hb : b ≠ 0) :
    Function.Injective (fun u : periodicH4ZeroMean ↦ periodicOp 0 b u.1) := by
  intro u₁ u₂ h; ext n
  rcases eq_or_ne n 0 with rfl | hn
  · exact u₁.2.trans u₂.2.symm
  · have hfn := (periodicOp_eq_iff_fourierCoeff 0 b u₁.1 (periodicOp 0 b u₂.1)).mp h n
    exact mul_left_cancel₀ (symbol_ne_zero hb (Or.inr (Int.cast_ne_zero.mpr hn)))
      (by rwa [fourierCoeff_periodicOp] at hfn)

private theorem norm_fourthDerivCircle_le_periodicOp (a b : ℝ) (w : TauCeti.CircleSobolev 4 ℂ) :
    ‖fourthDerivCircle w‖ ≤ ‖periodicOp a b w‖ +
      |a| * ‖TauCeti.CircleSobolev.inclusion (show (0 : ℝ) ≤ 4 by norm_num) w‖ := by
  have h0 : ‖fourthDerivCircle w‖ ≤ ‖periodicOpSobolev 0 b w‖ := by
    refine (TauCeti.CircleSobolev.norm_le_of_forall_le (C := 1) fun n ↦ ?_).trans_eq (one_mul _)
    simp only [TauCeti.CircleSobolev.weight_zero_left, one_mul, coeff_fourthDerivCircle,
      coeff_periodicOpSobolev, norm_mul, norm_pow, Complex.norm_intCast]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have hsq : (|(n : ℝ)| ^ 4) ^ 2 ≤ ‖symbol 0 b (n : ℝ)‖ ^ 2 := by
      rw [Complex.sq_norm, normSq_symbol, abs_pow_four_sq]
      nlinarith [sq_nonneg ((n : ℝ) ^ 2), sq_nonneg (b * (n : ℝ))]
    nlinarith [norm_nonneg (symbol 0 b (n : ℝ)), pow_nonneg (abs_nonneg (n : ℝ)) 4]
  have hsplit : periodicOpSobolev 0 b w = periodicOpSobolev a b w +
      (a : ℂ) • TauCeti.CircleSobolev.inclusion (show (0 : ℝ) ≤ 4 by norm_num) w := by
    ext n
    simp only [TauCeti.CircleSobolev.coeff_add, TauCeti.CircleSobolev.coeff_smul,
      TauCeti.CircleSobolev.coeff_inclusion, coeff_periodicOpSobolev, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, symbol_def]; push_cast; ring
  exact (h0.trans (hsplit ▸ norm_add_le _ _)).trans_eq (by
    rw [periodicOp_def, LinearIsometryEquiv.norm_map, norm_smul, Complex.norm_real,
      Real.norm_eq_abs])

/-! ### Main existence, uniqueness, and sequence-convergence theorems -/

/-- For $a > 0$ and $b \ne 0$, $l_{a,b} u = f$ admits a unique solution $u \in H^4(I)$ for every
continuous $f$ on $I = [0, 2\pi]$ with $f(0) = f(2\pi)$. -/
theorem periodic_exists_unique_of_pos {a b : ℝ} (ha : 0 < a) (hb : b ≠ 0)
    (f : C(Set.Icc (0 : ℝ) (2 * Real.pi), ℂ)) (hf : IsPeriodicOnI f) :
    ∃! u : TauCeti.CircleSobolev 4 ℂ,
      periodicOp a b u = ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ (liftPeriodicI f hf) := by
  let g := ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ (liftPeriodicI f hf)
  obtain ⟨C, _, hC⟩ := norm_inv_symbol_le_of_pos ha hb
  obtain ⟨u, _, hu_sol⟩ := exists_sol_of_coeff_bound a b g
    (c := fun n ↦ (symbol a b (n : ℝ))⁻¹ * fourierCoeff g n) (K := C)
    (fun n ↦ by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hC n) (norm_nonneg _))
    (fun n ↦ mul_inv_cancel_left₀ (symbol_ne_zero hb (Or.inl ha)) _)
  exact ⟨u, hu_sol, fun v hv ↦ periodicOp_injective_of_pos ha hb (hv.trans hu_sol.symm)⟩

/-- When $a = 0$ and $b \ne 0$, $l_{0,b} u = f$ admits a unique solution $u \in H_0^4(I)$ if and
only if $\int_0^{2\pi} f(x)\,dx = 0$. -/
theorem periodic_exists_unique_zero_iff {b : ℝ} (hb : b ≠ 0)
    (f : C(Set.Icc (0 : ℝ) (2 * Real.pi), ℂ)) (hf : IsPeriodicOnI f) :
    (∃! u : periodicH4ZeroMean, periodicOp 0 b u.1 =
        ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ (liftPeriodicI f hf)) ↔
      ∫ x in (0 : ℝ)..2 * Real.pi, liftPeriodicI f hf x = 0 := by
  let g := ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ (liftPeriodicI f hf)
  refine ⟨?_, fun horth ↦ ?_⟩
  · rintro ⟨u, hu, -⟩
    rw [← fourierCoeff_zero_eq_zero_iff_intervalIntegral_eq_zero,
      ← fourierCoeff_toLp (liftPeriodicI f hf) 0, ← hu, fourierCoeff_periodicOp, Int.cast_zero,
      symbol_zero_freq, neg_zero, Complex.ofReal_zero, zero_mul]
  · have hf0 : fourierCoeff g 0 = 0 := (fourierCoeff_toLp (liftPeriodicI f hf) 0).trans
      ((fourierCoeff_zero_eq_zero_iff_intervalIntegral_eq_zero _).mpr horth)
    let c : ℤ → ℂ := fun n ↦ if n = 0 then 0 else (symbol 0 b (n : ℝ))⁻¹ * fourierCoeff g n
    obtain ⟨u, hu_c, hu_sol⟩ := exists_sol_of_coeff_bound 0 b g (c := c) (K := |b|⁻¹)
      (fun n ↦ by
        by_cases hn : n = 0
        · simp only [c, hn, ↓reduceIte, norm_zero]; positivity
        · simp only [c, hn, ↓reduceIte, norm_mul]
          exact mul_le_mul_of_nonneg_right
            (norm_inv_symbol_zero_le_of_one_le hb (by exact_mod_cast Int.one_le_abs hn))
            (norm_nonneg _))
      (fun n ↦ by
        by_cases hn : n = 0
        · subst hn; simp [c, hf0]
        · simp only [c, hn, ↓reduceIte]
          exact mul_inv_cancel_left₀ (symbol_ne_zero hb (Or.inr (Int.cast_ne_zero.mpr hn))) _)
    exact ⟨⟨u, by simp [hu_c, c]⟩, hu_sol, fun v hv ↦
      periodicOp_zero_injective_on_zeroMean hb (hv.trans hu_sol.symm)⟩

/-- When $a = 0$ and $b \ne 0$, existence of a solution $u \in H_0^4(I)$ (or even any
$u \in H^4(I)$) to $l_{0,b} u = f$ is equivalent to $\int_0^{2\pi} f(x)\,dx = 0$. -/
theorem periodic_exists_zero_iff {b : ℝ} (hb : b ≠ 0)
    (f : C(Set.Icc (0 : ℝ) (2 * Real.pi), ℂ)) (hf : IsPeriodicOnI f) :
    (∃ u : periodicH4ZeroMean, periodicOp 0 b u.1 =
        ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ (liftPeriodicI f hf)) ↔
      ∫ x in (0 : ℝ)..2 * Real.pi, liftPeriodicI f hf x = 0 := by
  refine ⟨fun ⟨u, hu⟩ ↦ ?_,
    fun horth ↦ ((periodic_exists_unique_zero_iff hb f hf).mpr horth).exists⟩
  exact (periodic_exists_unique_zero_iff hb f hf).mp
    ⟨u, hu, fun v hv ↦ periodicOp_zero_injective_on_zeroMean hb (hv.trans hu.symm)⟩

private theorem tendsto_circleSobolev_four_of_coeff_bound {a b K : ℝ}
    {w : ℕ → TauCeti.CircleSobolev 4 ℂ}
    (hbound : ∀ (m : ℕ) (n : ℤ), ‖(w m).coeff n‖ ≤ K * ‖symbol a b (n : ℝ) * (w m).coeff n‖)
    (hop : Tendsto (fun m : ℕ ↦ ‖periodicOp a b (w m)‖) atTop (𝓝 0)) :
    Tendsto w atTop (𝓝 0) ∧ Tendsto (fun m : ℕ ↦ periodicH4PaperNorm (w m)) atTop (𝓝 0) := by
  have hl2_bound (m : ℕ) :
      ‖TauCeti.CircleSobolev.inclusion (show (0 : ℝ) ≤ 4 by norm_num) (w m)‖ ≤
        K * ‖periodicOp a b (w m)‖ := by
    rw [periodicOp_def, LinearIsometryEquiv.norm_map]
    exact TauCeti.CircleSobolev.norm_le_of_forall_le fun n ↦ by
      simpa [TauCeti.CircleSobolev.weight_zero_left] using hbound m n
  have hl2 := squeeze_zero (fun _ ↦ norm_nonneg _) hl2_bound (by simpa using hop.const_mul K)
  have h4 := squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun m ↦ norm_fourthDerivCircle_le_periodicOp a b (w m))
    (by simpa using hop.add (hl2.const_mul |a|))
  have hp : Tendsto (fun m : ℕ ↦ periodicH4PaperNorm (w m)) atTop (𝓝 0) := by
    have hsq0 : Tendsto (fun m : ℕ ↦ 2 * Real.pi *
        (‖TauCeti.CircleSobolev.inclusion (show (0 : ℝ) ≤ 4 by norm_num) (w m)‖ ^ 2 +
          ‖fourthDerivCircle (w m)‖ ^ 2)) atTop (𝓝 0) := by
      simpa using ((hl2.pow 2).add (h4.pow 2)).const_mul (2 * Real.pi)
    simpa [periodicH4PaperNorm_def, Real.sqrt_zero, Function.comp_def] using
      (Real.continuous_sqrt.tendsto 0).comp hsq0
  obtain ⟨c₁, hc₁, _, _, hequiv⟩ := periodicH4PaperNorm_equiv
  have hw_norm := squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun m ↦ (le_div_iff₀' hc₁).mpr (hequiv (w m)).1) (by simpa using hp.div_const c₁)
  exact ⟨tendsto_zero_iff_norm_tendsto_zero.mpr hw_norm, hp⟩

/-- Solvability in the sense of sequences on $I = [0, 2\pi]$ for $a > 0$ and $b \ne 0$: when
periodic $f_m \in C(I)$ converge uniformly to $f \in C(I)$, $f$ is periodic and the unique
solutions $u_m, u \in H^4(I)$ satisfy $u_m \to u$ in $H^4(I)$. -/
theorem periodic_tendsto_of_pos {a b : ℝ} (ha : 0 < a) (hb : b ≠ 0)
    {f : C(Set.Icc (0 : ℝ) (2 * Real.pi), ℂ)}
    {f_m : ℕ → C(Set.Icc (0 : ℝ) (2 * Real.pi), ℂ)}
    (hfm_per : ∀ m : ℕ, IsPeriodicOnI (f_m m)) (hfm_tendsto : Tendsto f_m atTop (𝓝 f)) :
    ∃ (hf : IsPeriodicOnI f) (u : TauCeti.CircleSobolev 4 ℂ)
      (u_m : ℕ → TauCeti.CircleSobolev 4 ℂ),
      (periodicOp a b u = ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ (liftPeriodicI f hf) ∧
        ∀ v : TauCeti.CircleSobolev 4 ℂ,
          periodicOp a b v = ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ (liftPeriodicI f hf) →
            v = u) ∧
      (∀ m : ℕ, periodicOp a b (u_m m) =
          ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ (liftPeriodicI (f_m m) (hfm_per m)) ∧
        ∀ v : TauCeti.CircleSobolev 4 ℂ, periodicOp a b v =
          ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ (liftPeriodicI (f_m m) (hfm_per m)) →
            v = u_m m) ∧
      Tendsto u_m atTop (𝓝 u) ∧
      Tendsto (fun m : ℕ ↦ periodicH4PaperNorm (u_m m - u)) atTop (𝓝 0) := by
  have hf : IsPeriodicOnI f := isPeriodicOnI_of_tendsto hfm_per hfm_tendsto
  let u := (periodic_exists_unique_of_pos ha hb f hf).choose
  have hu_spec := (periodic_exists_unique_of_pos ha hb f hf).choose_spec
  let u_m : ℕ → TauCeti.CircleSobolev 4 ℂ :=
    fun m ↦ (periodic_exists_unique_of_pos ha hb (f_m m) (hfm_per m)).choose
  have hum_spec (m : ℕ) := (periodic_exists_unique_of_pos ha hb (f_m m) (hfm_per m)).choose_spec
  have hlp_tend := ((ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ).continuous.tendsto _).comp
    (tendsto_liftPeriodicI hf hfm_per hfm_tendsto)
  have hop_tend : Tendsto (fun m : ℕ ↦ ‖periodicOp a b (u_m m - u)‖) atTop (𝓝 0) :=
    (tendsto_iff_norm_sub_tendsto_zero.mp hlp_tend).congr fun m ↦ by
      rw [Function.comp_apply, ← (hum_spec m).1, ← hu_spec.1, ← map_sub]
  obtain ⟨C, _, hC⟩ := norm_inv_symbol_le_of_pos ha hb
  obtain ⟨hw_tend, hp_tend⟩ := tendsto_circleSobolev_four_of_coeff_bound (K := C)
    (fun m n ↦ by
      have hid : (u_m m - u).coeff n =
          (symbol a b (n : ℝ))⁻¹ * (symbol a b (n : ℝ) * (u_m m - u).coeff n) :=
        (inv_mul_cancel_left₀ (symbol_ne_zero hb (Or.inl ha)) _).symm
      exact ((congr_arg norm hid).trans (norm_mul _ _)).trans_le
        (mul_le_mul_of_nonneg_right (hC n) (norm_nonneg _))) hop_tend
  refine ⟨hf, u, u_m, hu_spec, hum_spec, ?_, hp_tend⟩
  rwa [tendsto_iff_norm_sub_tendsto_zero, ← tendsto_zero_iff_norm_tendsto_zero]

/-- Solvability in the sense of sequences on $I = [0, 2\pi]$ for $a = 0$ and $b \ne 0$: when
periodic $f_m \in C(I)$ with $\int_0^{2\pi} f_m(x)\,dx = 0$ converge uniformly to $f \in C(I)$,
$f$ is periodic with $\int_0^{2\pi} f(x)\,dx = 0$, and the unique solutions
$u_m, u \in H_0^4(I)$ satisfy $u_m \to u$ in $H_0^4(I)$. -/
theorem periodic_tendsto_of_zero {b : ℝ} (hb : b ≠ 0)
    {f : C(Set.Icc (0 : ℝ) (2 * Real.pi), ℂ)}
    {f_m : ℕ → C(Set.Icc (0 : ℝ) (2 * Real.pi), ℂ)}
    (hfm_per : ∀ m : ℕ, IsPeriodicOnI (f_m m)) (hfm_tendsto : Tendsto f_m atTop (𝓝 f))
    (horth_m : ∀ m : ℕ, ∫ x in (0 : ℝ)..2 * Real.pi, liftPeriodicI (f_m m) (hfm_per m) x = 0) :
    ∃ (hf : IsPeriodicOnI f) (u : periodicH4ZeroMean) (u_m : ℕ → periodicH4ZeroMean),
      (∫ x in (0 : ℝ)..2 * Real.pi, liftPeriodicI f hf x = 0) ∧
      (periodicOp 0 b u.1 = ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ (liftPeriodicI f hf) ∧
        ∀ v : periodicH4ZeroMean,
          periodicOp 0 b v.1 =
            ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ (liftPeriodicI f hf) → v = u) ∧
      (∀ m : ℕ, periodicOp 0 b (u_m m).1 =
          ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ (liftPeriodicI (f_m m) (hfm_per m)) ∧
        ∀ v : periodicH4ZeroMean, periodicOp 0 b v.1 =
          ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ (liftPeriodicI (f_m m) (hfm_per m)) →
            v = u_m m) ∧
      Tendsto u_m atTop (𝓝 u) ∧
      Tendsto (fun m : ℕ ↦ periodicH4PaperNorm ((u_m m).1 - u.1)) atTop (𝓝 0) := by
  have hf : IsPeriodicOnI f := isPeriodicOnI_of_tendsto hfm_per hfm_tendsto
  have horth_f : ∫ x in (0 : ℝ)..2 * Real.pi, liftPeriodicI f hf x = 0 := by
    have hconst : Tendsto
        (fun _ : ℕ ↦ ‖∫ x in (0 : ℝ)..2 * Real.pi, liftPeriodicI f hf x‖) atTop (𝓝 0) := by
      refine squeeze_zero (g := fun m : ℕ ↦ 2 * Real.pi * ‖f_m m - f‖)
        (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) ?_
      · have hc_fm : Continuous fun x : ℝ ↦ liftPeriodicI (f_m m) (hfm_per m) x := by fun_prop
        have hc_f : Continuous fun x : ℝ ↦ liftPeriodicI f hf x := by fun_prop
        have hsub_eq : (fun x : ℝ ↦ liftPeriodicI (f_m m - f) ((hfm_per m).sub hf) x) =
            fun x : ℝ ↦ liftPeriodicI (f_m m) (hfm_per m) x - liftPeriodicI f hf x := by
          ext x; rw [liftPeriodicI_sub, ContinuousMap.sub_apply]
        have hdiff_int : ∫ x in (0 : ℝ)..2 * Real.pi, liftPeriodicI f hf x =
            -∫ x in (0 : ℝ)..2 * Real.pi, liftPeriodicI (f_m m - f) ((hfm_per m).sub hf) x := by
          rw [hsub_eq, intervalIntegral.integral_sub (hc_fm.intervalIntegrable 0 (2 * Real.pi))
            (hc_f.intervalIntegrable 0 (2 * Real.pi)), horth_m m, zero_sub, neg_neg]
        exact (hdiff_int ▸ norm_neg _).trans_le
          ((intervalIntegral.norm_integral_le_integral_norm Real.two_pi_pos.le).trans
            (intervalIntegral_norm_liftPeriodicI_le (f_m m - f) ((hfm_per m).sub hf)))
      · simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hfm_tendsto).const_mul (2 * Real.pi)
    exact norm_eq_zero.mp (tendsto_const_nhds_iff.mp hconst)
  let u := ((periodic_exists_unique_zero_iff hb f hf).mpr horth_f).choose
  have hu_spec := ((periodic_exists_unique_zero_iff hb f hf).mpr horth_f).choose_spec
  let u_m : ℕ → periodicH4ZeroMean :=
    fun m ↦ ((periodic_exists_unique_zero_iff hb (f_m m) (hfm_per m)).mpr (horth_m m)).choose
  have hum_spec (m : ℕ) :=
    ((periodic_exists_unique_zero_iff hb (f_m m) (hfm_per m)).mpr (horth_m m)).choose_spec
  have hlp_tend := ((ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ).continuous.tendsto _).comp
    (tendsto_liftPeriodicI hf hfm_per hfm_tendsto)
  have hop_tend : Tendsto (fun m : ℕ ↦ ‖periodicOp 0 b ((u_m m).1 - u.1)‖) atTop (𝓝 0) :=
    (tendsto_iff_norm_sub_tendsto_zero.mp hlp_tend).congr fun m ↦ by
      rw [Function.comp_apply, ← (hum_spec m).1, ← hu_spec.1, ← map_sub]
  obtain ⟨hw_tend, hp_tend⟩ := tendsto_circleSobolev_four_of_coeff_bound (K := |b|⁻¹)
    (fun m n ↦ by
      rcases eq_or_ne n 0 with rfl | hn
      · have hm0 : (u_m m).1.coeff 0 = 0 := (u_m m).2
        have hu0 : u.1.coeff 0 = 0 := u.2
        rw [TauCeti.CircleSobolev.coeff_sub, Pi.sub_apply, hm0, hu0, sub_zero, mul_zero, norm_zero]
        positivity
      · have hid : ((u_m m).1 - u.1).coeff n =
            (symbol 0 b (n : ℝ))⁻¹ * (symbol 0 b (n : ℝ) * ((u_m m).1 - u.1).coeff n) :=
          (inv_mul_cancel_left₀ (symbol_ne_zero hb (Or.inr (Int.cast_ne_zero.mpr hn))) _).symm
        exact ((congr_arg norm hid).trans (norm_mul _ _)).trans_le (mul_le_mul_of_nonneg_right
          (norm_inv_symbol_zero_le_of_one_le hb (by exact_mod_cast Int.one_le_abs hn))
          (norm_nonneg _))) hop_tend
  have hsub_tend : Tendsto u_m atTop (𝓝 u) := by
    rw [tendsto_subtype_rng]
    rwa [tendsto_iff_norm_sub_tendsto_zero, ← tendsto_zero_iff_norm_tendsto_zero]
  exact ⟨hf, u, u_m, horth_f, hu_spec, hum_spec, hsub_tend, hp_tend⟩

end Papers.arxiv_2606_31922
