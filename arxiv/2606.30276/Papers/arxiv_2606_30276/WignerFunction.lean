module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elana F Todd-Miller, Eva-Maria Graefe,
   "Action on the Sphere: An Interfering Mean-Field Propagator for the Bose-Hubbard Dimer",
   arXiv:2606.30276 (v2), https://arxiv.org/abs/2606.30276v2, DOI:
   https://doi.org/10.1088/1751-8121/aea277. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.Orthogonality
public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.Wigner3j
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Papers.arxiv_2606_30276.JordanSchwinger

/-!
# Spin-$j$ Wigner Functions, Stratonovich-Weyl Kernel, and Irreducible Tensor Operators

Formalizes Appendix E (*Wigner Functions on the Sphere*,
`RESUMBIT.tex`, lines 805–846) of *Action on the Sphere: An Interfering Mean-Field Propagator
for the Bose-Hubbard Dimer* (`arXiv:2606.30276v2`):

* Physics-normalized spherical harmonics `physSphericalHarmonic l k θ φ` ($Y_0^0 = 1$) with
  colatitude $\theta \in [0, \pi]$ and azimuth $\phi \in [0, 2\pi]$, and their orthonormality
  with respect to the uniform spherical probability inner product `sphereProbInner`
  (`\label{eq:x8}`, lines 835–842).
* Spin-$j$ Clebsch-Gordan coefficients `clebschGordanSpin` ($j = N/2$) via Racah's closed sum,
  their exact identification with `SphericalHarmonic.wigner3j` for integer spin $N = 2j_0$, and
  irreducible tensor operators `irreducibleTensorOp` (`irreducibleTensorMat`, lines 829–833).
* The Stratonovich-Weyl kernel `stratonovichWeylKernel` (`\label{eq:7}`, lines 816–820) and
  $\mathrm{SU}(2)$ Wigner function `spinWignerFunction` (`\label{eq:6}`, lines 811–813), its trace
  characterization $W(\theta, \phi) = \mathrm{tr}(|\psi\rangle\langle\psi|\,\hat{w}(\theta,\phi))$,
  and exact spherical normalization integrals.

All results hold under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_30276

open scoped InnerProductSpace Matrix Real

/-! ### 1. Physics-Normalized Spherical Harmonics (`\label{eq:x8}`, `RESUMBIT.tex:835-842`) -/

/-- Physics-normalized spherical harmonic $Y_l^k(\theta, \phi) =
\sqrt{4\pi} \, Y_l^k(\phi, \theta)$ with colatitude $\theta \in [0, \pi]$, azimuth
$\phi \in [0, 2\pi]$, and $Y_0^0(\theta, \phi) = 1$. -/
def physSphericalHarmonic (l : ℕ) (k : ℤ) (θ φ : ℝ) : ℂ :=
  ((Real.sqrt (4 * π) : ℝ) : ℂ) * SphericalHarmonic.sphericalHarmonic l k φ θ

theorem physSphericalHarmonic_def (l : ℕ) (k : ℤ) (θ φ : ℝ) :
    physSphericalHarmonic l k θ φ =
      ((Real.sqrt (4 * π) : ℝ) : ℂ) * SphericalHarmonic.sphericalHarmonic l k φ θ := by
  unfold physSphericalHarmonic; rfl

@[simp] theorem physSphericalHarmonic_zero_zero (θ φ : ℝ) :
    physSphericalHarmonic 0 0 θ φ = 1 := by
  rw [physSphericalHarmonic_def, SphericalHarmonic.sphericalHarmonic_zero_right,
    Polynomial.legendre_zero, Polynomial.eval_one, mul_one]
  push_cast
  have hreal : Real.sqrt (4 * π) * Real.sqrt ((2 * (0 : ℝ) + 1) / (4 * π)) = 1 := by
    rw [← Real.sqrt_mul (by positivity)]
    have hpi : (4 * π : ℝ) ≠ 0 := by positivity
    have h1 : 4 * π * ((2 * (0 : ℝ) + 1) / (4 * π)) = 1 := by field_simp [hpi]; norm_num
    rw [h1, Real.sqrt_one]
  exact_mod_cast hreal

theorem physSphericalHarmonic_eq_zero_of_lt {l : ℕ} {k : ℤ} (hk : k < -(l : ℤ)) (θ φ : ℝ) :
    physSphericalHarmonic l k θ φ = 0 := by
  rw [physSphericalHarmonic_def, SphericalHarmonic.sphericalHarmonic_eq_zero_of_lt hk, mul_zero]

theorem physSphericalHarmonic_eq_zero_of_gt {l : ℕ} {k : ℤ} (hk : (l : ℤ) < k) (θ φ : ℝ) :
    physSphericalHarmonic l k θ φ = 0 := by
  rw [physSphericalHarmonic_def, SphericalHarmonic.sphericalHarmonic_eq_zero_of_gt hk, mul_zero]

private theorem physSphericalHarmonic_sep (l : ℕ) (k : ℤ) (θ φ : ℝ) :
    physSphericalHarmonic l k θ φ =
      physSphericalHarmonic l k θ 0 * Complex.exp (Complex.I * (k : ℂ) * (φ : ℂ)) := by
  rw [physSphericalHarmonic_def, physSphericalHarmonic_def,
    SphericalHarmonic.sphericalHarmonic_def, SphericalHarmonic.sphericalHarmonic_def]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
  ring

theorem continuous_physSphericalHarmonic_az (l : ℕ) (k : ℤ) (θ : ℝ) :
    Continuous (fun φ ↦ physSphericalHarmonic l k θ φ) := by
  have hfun : (fun φ : ℝ ↦ physSphericalHarmonic l k θ φ) =
      fun φ : ℝ ↦ physSphericalHarmonic l k θ 0 * Complex.exp (Complex.I * (k : ℂ) * (φ : ℂ)) :=
    funext (physSphericalHarmonic_sep l k θ)
  rw [hfun]
  exact continuous_const.mul (Complex.continuous_exp.comp
    (continuous_const.mul Complex.continuous_ofReal))

theorem continuous_physSphericalHarmonic_col (l : ℕ) (k : ℤ) (φ : ℝ) :
    Continuous (fun θ ↦ physSphericalHarmonic l k θ φ) := by
  have hfun : (fun θ : ℝ ↦ physSphericalHarmonic l k θ φ) =
      fun θ : ℝ ↦ ((Real.sqrt (4 * π) : ℝ) : ℂ) * SphericalHarmonic.sphericalHarmonic l k φ θ :=
    funext fun θ ↦ physSphericalHarmonic_def l k θ φ
  rw [hfun]
  exact continuous_const.mul (SphericalHarmonic.continuous_sphericalHarmonic_phi l k φ)

/-- Spherical $L^2$ inner product with respect to the uniform probability measure
$\mathrm{d}\zeta^0_{\theta, \phi} = (4\pi)^{-1} \sin\theta\,\mathrm{d}\theta\,\mathrm{d}\phi$.
-/
def sphereProbInner (f g : ℝ → ℝ → ℂ) : ℂ :=
  ((1 / (4 * π) : ℝ) : ℂ) *
    SphericalHarmonic.sphericalInner (fun φ θ ↦ f θ φ) (fun φ θ ↦ g θ φ)

theorem sphereProbInner_def (f g : ℝ → ℝ → ℂ) :
    sphereProbInner f g =
      ((1 / (4 * π) : ℝ) : ℂ) *
        ∫ θ in (0 : ℝ)..π,
          (∫ φ in (0 : ℝ)..(2 * π), f θ φ * star (g θ φ)) * (Real.sin θ : ℂ) := by
  unfold sphereProbInner
  rw [SphericalHarmonic.sphericalInner_def]

/-- Orthonormality of physics-normalized spherical harmonics with respect to the uniform spherical
probability measure (`RESUMBIT.tex`, Appendix E, lines 838–842). -/
theorem sphereProbInner_physSphericalHarmonic {l₁ l₂ : ℕ} {k₁ k₂ : ℤ}
    (hk₁ : |k₁| ≤ (l₁ : ℤ)) (hk₂ : |k₂| ≤ (l₂ : ℤ)) :
    sphereProbInner (physSphericalHarmonic l₁ k₁) (physSphericalHarmonic l₂ k₂) =
      if (l₁, k₁) = (l₂, k₂) then 1 else 0 := by
  rw [sphereProbInner_def]
  have hprod (θ φ : ℝ) :
      physSphericalHarmonic l₁ k₁ θ φ * star (physSphericalHarmonic l₂ k₂ θ φ) =
        ((4 * π : ℝ) : ℂ) *
          (SphericalHarmonic.sphericalHarmonic l₁ k₁ φ θ *
            star (SphericalHarmonic.sphericalHarmonic l₂ k₂ φ θ)) := by
    rw [physSphericalHarmonic_def, physSphericalHarmonic_def, star_mul, Complex.star_def,
      Complex.conj_ofReal]
    have hsq : ((Real.sqrt (4 * π) : ℝ) : ℂ) * ((Real.sqrt (4 * π) : ℝ) : ℂ) =
        ((4 * π : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
    calc ((Real.sqrt (4 * π) : ℝ) : ℂ) * SphericalHarmonic.sphericalHarmonic l₁ k₁ φ θ *
          (star (SphericalHarmonic.sphericalHarmonic l₂ k₂ φ θ) *
            ((Real.sqrt (4 * π) : ℝ) : ℂ))
        = (((Real.sqrt (4 * π) : ℝ) : ℂ) * ((Real.sqrt (4 * π) : ℝ) : ℂ)) *
            (SphericalHarmonic.sphericalHarmonic l₁ k₁ φ θ *
              star (SphericalHarmonic.sphericalHarmonic l₂ k₂ φ θ)) := by ring
      _ = ((4 * π : ℝ) : ℂ) *
            (SphericalHarmonic.sphericalHarmonic l₁ k₁ φ θ *
              star (SphericalHarmonic.sphericalHarmonic l₂ k₂ φ θ)) := by rw [hsq]
  simp_rw [hprod, intervalIntegral.integral_const_mul]
  have hpull (θ : ℝ) :
      ((4 * π : ℝ) : ℂ) *
          (∫ φ in (0 : ℝ)..(2 * π),
            SphericalHarmonic.sphericalHarmonic l₁ k₁ φ θ *
              star (SphericalHarmonic.sphericalHarmonic l₂ k₂ φ θ)) *
          (Real.sin θ : ℂ) =
        ((4 * π : ℝ) : ℂ) *
          ((∫ φ in (0 : ℝ)..(2 * π),
            SphericalHarmonic.sphericalHarmonic l₁ k₁ φ θ *
              star (SphericalHarmonic.sphericalHarmonic l₂ k₂ φ θ)) *
            (Real.sin θ : ℂ)) := by ring
  simp_rw [hpull, intervalIntegral.integral_const_mul]
  rw [← mul_assoc]
  have hcan : ((1 / (4 * π) : ℝ) : ℂ) * ((4 * π : ℝ) : ℂ) = 1 := by
    have hpi : (4 * π : ℝ) ≠ 0 := by positivity
    exact_mod_cast one_div_mul_cancel hpi
  rw [hcan, one_mul, ← SphericalHarmonic.sphericalInner_def,
    SphericalHarmonic.sphericalInner_sphericalHarmonic hk₁ hk₂]

/-! ### 2. Clebsch-Gordan Coefficients and Irreducible Tensor Operators (`RESUMBIT.tex:829-833`) -/

/-- Spin-$j$ Clebsch-Gordan coefficient $C_{j m l k}^{j m'}$ ($N = 2j$, $m = N/2 - n$,
$m' = N/2 - n'$) defined via Racah's closed sum, vanishing outside $l \le N$, $|k| \le l$, and
$n = n' + k$ (bridged to `SphericalHarmonic.wigner3j` for integer spins in
`clebschGordanSpin_even_eq_wigner3j`; upstream `PaperLib` half-integer SU(2) modules
`ClebschGordanCoeff` and `Hypergeometric.SU2ClebschGordan` fail to compile on `v4.36.0` `HEAD`). -/
def clebschGordanSpin (N l : ℕ) (k : ℤ) (n n' : Fin (N + 1)) : ℝ :=
  if l ≤ N ∧ |k| ≤ (l : ℤ) ∧ (n.val : ℤ) = (n'.val : ℤ) + k then
    let tMin : ℕ := (max 0 (max k ((n.val : ℤ) + (l : ℤ) - (N : ℤ)))).toNat
    let tMax : ℕ := min l (min n.val ((l : ℤ) + k).toNat)
    Real.sqrt ((((N + 1) * (N - l).factorial * l.factorial * l.factorial *
        (N - n.val).factorial * n.val.factorial * ((l : ℤ) + k).toNat.factorial *
        ((l : ℤ) - k).toNat.factorial * (N - n'.val).factorial * n'.val.factorial : ℕ) : ℝ) /
        ((N + l + 1).factorial : ℝ)) *
      ∑ t ∈ Finset.Icc tMin tMax,
        (-1 : ℝ) ^ t /
          ((t.factorial * ((N : ℤ) - (l : ℤ) - (n.val : ℤ) + (t : ℤ)).toNat.factorial *
            ((t : ℤ) - k).toNat.factorial * (l - t).factorial * (n.val - t).factorial *
            (((l : ℤ) + k).toNat - t).factorial : ℕ) : ℝ)
  else 0

theorem clebschGordanSpin_def (N l : ℕ) (k : ℤ) (n n' : Fin (N + 1)) :
    clebschGordanSpin N l k n n' =
      if l ≤ N ∧ |k| ≤ (l : ℤ) ∧ (n.val : ℤ) = (n'.val : ℤ) + k then
        let tMin : ℕ := (max 0 (max k ((n.val : ℤ) + (l : ℤ) - (N : ℤ)))).toNat
        let tMax : ℕ := min l (min n.val ((l : ℤ) + k).toNat)
        Real.sqrt ((((N + 1) * (N - l).factorial * l.factorial * l.factorial *
            (N - n.val).factorial * n.val.factorial * ((l : ℤ) + k).toNat.factorial *
            ((l : ℤ) - k).toNat.factorial * (N - n'.val).factorial * n'.val.factorial : ℕ) :
            ℝ) / ((N + l + 1).factorial : ℝ)) *
          ∑ t ∈ Finset.Icc tMin tMax,
            (-1 : ℝ) ^ t /
              ((t.factorial * ((N : ℤ) - (l : ℤ) - (n.val : ℤ) + (t : ℤ)).toNat.factorial *
                ((t : ℤ) - k).toNat.factorial * (l - t).factorial * (n.val - t).factorial *
                (((l : ℤ) + k).toNat - t).factorial : ℕ) : ℝ)
      else 0 := by
  unfold clebschGordanSpin; rfl

theorem clebschGordanSpin_eq_zero_of_not_cond {N l : ℕ} {k : ℤ} {n n' : Fin (N + 1)}
    (h : ¬(l ≤ N ∧ |k| ≤ (l : ℤ) ∧ (n.val : ℤ) = (n'.val : ℤ) + k)) :
    clebschGordanSpin N l k n n' = 0 := by
  rw [clebschGordanSpin_def, ite_eq_right_iff.mpr fun hc ↦ absurd hc h]

/-- For integer spin $j_0$ ($N = 2j_0$), `clebschGordanSpin (2 * j₀) l k n n'` agrees with the
standard Condon-Shortley phase-weighted Wigner $3j$ symbol. -/
theorem clebschGordanSpin_even_eq_wigner3j (j₀ l : ℕ) (k : ℤ) (n n' : Fin (2 * j₀ + 1)) :
    clebschGordanSpin (2 * j₀) l k n n' =
      (-1 : ℝ) ^ ((j₀ : ℤ) - (l : ℤ) + ((j₀ : ℤ) - (n'.val : ℤ))) *
        Real.sqrt (2 * (j₀ : ℝ) + 1) *
        SphericalHarmonic.wigner3j j₀ l j₀ ((j₀ : ℤ) - (n.val : ℤ)) k
          (-((j₀ : ℤ) - (n'.val : ℤ))) := by
  have hn : n.val ≤ 2 * j₀ := Nat.le_of_lt_succ n.isLt
  have hn' : n'.val ≤ 2 * j₀ := Nat.le_of_lt_succ n'.isLt
  have hm₁ : |(j₀ : ℤ) - (n.val : ℤ)| ≤ (j₀ : ℤ) := by rw [abs_le]; omega
  have hm₃ : |-((j₀ : ℤ) - (n'.val : ℤ))| ≤ (j₀ : ℤ) := by rw [abs_neg, abs_le]; omega
  have htri : SphericalHarmonic.IsTriangleTriple j₀ l j₀ ↔ l ≤ 2 * j₀ := by
    rw [SphericalHarmonic.isTriangleTriple_iff_le_add]; omega
  have hsum : (j₀ : ℤ) - (n.val : ℤ) + k + -((j₀ : ℤ) - (n'.val : ℤ)) = 0 ↔
      (n.val : ℤ) = (n'.val : ℤ) + k := by omega
  by_cases hcond : l ≤ 2 * j₀ ∧ |k| ≤ (l : ℤ) ∧ (n.val : ℤ) = (n'.val : ℤ) + k
  · have hsel : SphericalHarmonic.IsTriangleTriple j₀ l j₀ ∧
        |(j₀ : ℤ) - (n.val : ℤ)| ≤ (j₀ : ℤ) ∧ |k| ≤ (l : ℤ) ∧
        |-((j₀ : ℤ) - (n'.val : ℤ))| ≤ (j₀ : ℤ) ∧
        (j₀ : ℤ) - (n.val : ℤ) + k + -((j₀ : ℤ) - (n'.val : ℤ)) = 0 :=
      ⟨htri.mpr hcond.1, hm₁, hcond.2.1, hm₃, hsum.mpr hcond.2.2⟩
    rw [clebschGordanSpin_def, ite_eq_left_iff.mpr (fun h ↦ absurd hcond h),
      SphericalHarmonic.wigner3j_def, ite_eq_left_iff.mpr (fun h ↦ absurd hsel h)]
    dsimp only
    have htMin : (max (0 : ℤ) (max k ((n.val : ℤ) + (l : ℤ) - ((2 * j₀ : ℕ) : ℤ)))).toNat =
        (max (0 : ℤ) (max ((l : ℤ) - (j₀ : ℤ) - ((j₀ : ℤ) - (n.val : ℤ)))
          ((j₀ : ℤ) - (j₀ : ℤ) + k))).toNat := by
      congr 1; rw [max_comm k _]; push_cast; congr 1; omega
    have htMax : min l (min n.val ((l : ℤ) + k).toNat) =
        min (j₀ + l - j₀) (min ((j₀ : ℤ) - ((j₀ : ℤ) - (n.val : ℤ))).toNat
          ((l : ℤ) + k).toNat) := by
      congr 1; · omega
      · congr 1; omega
    have hsum_eq :
        ∑ t ∈ Finset.Icc
            (max (0 : ℤ) (max k ((n.val : ℤ) + (l : ℤ) - ((2 * j₀ : ℕ) : ℤ)))).toNat
            (min l (min n.val ((l : ℤ) + k).toNat)),
          (-1 : ℝ) ^ t /
            ((t.factorial *
              (((2 * j₀ : ℕ) : ℤ) - (l : ℤ) - (n.val : ℤ) + (t : ℤ)).toNat.factorial *
              ((t : ℤ) - k).toNat.factorial * (l - t).factorial * (n.val - t).factorial *
              (((l : ℤ) + k).toNat - t).factorial : ℕ) : ℝ) =
        ∑ t ∈ Finset.Icc
            (max (0 : ℤ) (max ((l : ℤ) - (j₀ : ℤ) - ((j₀ : ℤ) - (n.val : ℤ)))
              ((j₀ : ℤ) - (j₀ : ℤ) + k))).toNat
            (min (j₀ + l - j₀) (min ((j₀ : ℤ) - ((j₀ : ℤ) - (n.val : ℤ))).toNat
              ((l : ℤ) + k).toNat)),
          (-1 : ℝ) ^ t /
            ((t.factorial *
              ((j₀ : ℤ) - (l : ℤ) + ((j₀ : ℤ) - (n.val : ℤ)) + (t : ℤ)).toNat.factorial *
              ((j₀ : ℤ) - (j₀ : ℤ) - k + (t : ℤ)).toNat.factorial *
              (j₀ + l - j₀ - t).factorial *
              (((j₀ : ℤ) - ((j₀ : ℤ) - (n.val : ℤ))).toNat - t).factorial *
              (((l : ℤ) + k).toNat - t).factorial : ℕ) : ℝ) := by
      rw [htMin, htMax]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      have he1 : ((2 * j₀ : ℕ) : ℤ) - (l : ℤ) - (n.val : ℤ) + (t : ℤ) =
          (j₀ : ℤ) - (l : ℤ) + ((j₀ : ℤ) - (n.val : ℤ)) + (t : ℤ) := by push_cast; omega
      have he2 : (t : ℤ) - k = (j₀ : ℤ) - (j₀ : ℤ) - k + (t : ℤ) := by omega
      have he3 : l - t = j₀ + l - j₀ - t := by omega
      have he4 : n.val = ((j₀ : ℤ) - ((j₀ : ℤ) - (n.val : ℤ))).toNat := by omega
      rw [he1, he2, he3]
      nth_rw 2 [he4]
    have hsqrt :
        Real.sqrt ((((2 * j₀ + 1) * (2 * j₀ - l).factorial * l.factorial * l.factorial *
            (2 * j₀ - n.val).factorial * n.val.factorial * ((l : ℤ) + k).toNat.factorial *
            ((l : ℤ) - k).toNat.factorial * (2 * j₀ - n'.val).factorial *
            n'.val.factorial : ℕ) : ℝ) / ((2 * j₀ + l + 1).factorial : ℝ)) =
          Real.sqrt (2 * (j₀ : ℝ) + 1) *
            Real.sqrt ((((j₀ + l - j₀).factorial * (j₀ + j₀ - l).factorial *
              (l + j₀ - j₀).factorial *
              ((j₀ : ℤ) + ((j₀ : ℤ) - (n.val : ℤ))).toNat.factorial *
              ((j₀ : ℤ) - ((j₀ : ℤ) - (n.val : ℤ))).toNat.factorial *
              ((l : ℤ) + k).toNat.factorial * ((l : ℤ) - k).toNat.factorial *
              ((j₀ : ℤ) + -((j₀ : ℤ) - (n'.val : ℤ))).toNat.factorial *
              ((j₀ : ℤ) - -((j₀ : ℤ) - (n'.val : ℤ))).toNat.factorial : ℕ) : ℝ) /
              ((j₀ + l + j₀ + 1).factorial : ℝ)) := by
      rw [← Real.sqrt_mul (by positivity)]
      congr 1
      have hfacs :
          (2 * j₀ + 1) * (2 * j₀ - l).factorial * l.factorial * l.factorial *
            (2 * j₀ - n.val).factorial * n.val.factorial * ((l : ℤ) + k).toNat.factorial *
            ((l : ℤ) - k).toNat.factorial * (2 * j₀ - n'.val).factorial * n'.val.factorial =
          (2 * j₀ + 1) * ((j₀ + l - j₀).factorial * (j₀ + j₀ - l).factorial *
            (l + j₀ - j₀).factorial * ((j₀ : ℤ) + ((j₀ : ℤ) - (n.val : ℤ))).toNat.factorial *
            ((j₀ : ℤ) - ((j₀ : ℤ) - (n.val : ℤ))).toNat.factorial *
            ((l : ℤ) + k).toNat.factorial * ((l : ℤ) - k).toNat.factorial *
            ((j₀ : ℤ) + -((j₀ : ℤ) - (n'.val : ℤ))).toNat.factorial *
            ((j₀ : ℤ) - -((j₀ : ℤ) - (n'.val : ℤ))).toNat.factorial) := by
        rw [show j₀ + l - j₀ = l by omega, show j₀ + j₀ - l = 2 * j₀ - l by omega,
          show l + j₀ - j₀ = l by omega,
          show ((j₀ : ℤ) + ((j₀ : ℤ) - (n.val : ℤ))).toNat = 2 * j₀ - n.val by omega,
          show ((j₀ : ℤ) - ((j₀ : ℤ) - (n.val : ℤ))).toNat = n.val by omega,
          show ((j₀ : ℤ) + -((j₀ : ℤ) - (n'.val : ℤ))).toNat = n'.val by omega,
          show ((j₀ : ℤ) - -((j₀ : ℤ) - (n'.val : ℤ))).toNat = 2 * j₀ - n'.val by omega]
        ring
      rw [hfacs, show j₀ + l + j₀ + 1 = 2 * j₀ + l + 1 by omega]
      push_cast; ring
    have hphase :
        (-1 : ℝ) ^ ((j₀ : ℤ) - (l : ℤ) + ((j₀ : ℤ) - (n'.val : ℤ))) *
          (-1 : ℝ) ^ ((j₀ : ℤ) - (l : ℤ) - -((j₀ : ℤ) - (n'.val : ℤ))) = 1 := by
      rw [sub_neg_eq_add, ← zpow_add₀ (by norm_num),
        show ((j₀ : ℤ) - (l : ℤ) + ((j₀ : ℤ) - (n'.val : ℤ))) +
          ((j₀ : ℤ) - (l : ℤ) + ((j₀ : ℤ) - (n'.val : ℤ))) =
          2 * ((j₀ : ℤ) - (l : ℤ) + ((j₀ : ℤ) - (n'.val : ℤ))) by ring,
        zpow_mul]; norm_num
    rw [hsum_eq, hsqrt]
    set S : ℝ := _
    set R : ℝ := _
    calc Real.sqrt (2 * (j₀ : ℝ) + 1) * R * S
        = 1 * (Real.sqrt (2 * (j₀ : ℝ) + 1) * R * S) := by ring
      _ = ((-1 : ℝ) ^ ((j₀ : ℤ) - (l : ℤ) + ((j₀ : ℤ) - (n'.val : ℤ))) *
            (-1 : ℝ) ^ ((j₀ : ℤ) - (l : ℤ) - -((j₀ : ℤ) - (n'.val : ℤ)))) *
            (Real.sqrt (2 * (j₀ : ℝ) + 1) * R * S) := by rw [hphase]
      _ = _ := by ring
  · have hsel : ¬(SphericalHarmonic.IsTriangleTriple j₀ l j₀ ∧
        |(j₀ : ℤ) - (n.val : ℤ)| ≤ (j₀ : ℤ) ∧ |k| ≤ (l : ℤ) ∧
        |-((j₀ : ℤ) - (n'.val : ℤ))| ≤ (j₀ : ℤ) ∧
        (j₀ : ℤ) - (n.val : ℤ) + k + -((j₀ : ℤ) - (n'.val : ℤ)) = 0) := fun ⟨h1, _, h3, _, h5⟩ ↦
      hcond ⟨htri.mp h1, h3, hsum.mp h5⟩
    rw [clebschGordanSpin_eq_zero_of_not_cond hcond, SphericalHarmonic.wigner3j_def,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hsel), mul_zero]

@[simp] theorem clebschGordanSpin_zero_zero (N : ℕ) (n n' : Fin (N + 1)) :
    clebschGordanSpin N 0 0 n n' = if n = n' then 1 else 0 := by
  by_cases hnn : n = n'
  · subst hnn
    have hcond : 0 ≤ N ∧ |(0 : ℤ)| ≤ ((0 : ℕ) : ℤ) ∧ (n.val : ℤ) = (n.val : ℤ) + 0 := by
      simp
    rw [clebschGordanSpin_def, ite_eq_left_iff.mpr (fun h ↦ absurd hcond h)]
    simp only [↓reduceIte]
    have ht0 : (max (0 : ℤ) (max 0 ((n.val : ℤ) + ((0 : ℕ) : ℤ) - (N : ℤ)))).toNat = 0 := by
      omega
    have ht1 : min 0 (min n.val (((0 : ℕ) : ℤ) + 0).toNat) = 0 := by omega
    rw [ht0, ht1, Finset.Icc_self, Finset.sum_singleton]
    simp only [Nat.sub_zero, Nat.factorial_zero, mul_one, Nat.cast_zero, add_zero, sub_self,
      Int.toNat_zero, pow_zero, one_mul]
    have ht_eq : ((N : ℤ) - (0 : ℤ) - (n.val : ℤ)).toNat = N - n.val := by
      have := Nat.le_of_lt_succ n.isLt; omega
    rw [ht_eq]
    have hnum :
        (((N + 1) * N.factorial * (N - n.val).factorial * n.val.factorial *
            (N - n.val).factorial * n.val.factorial : ℕ) : ℝ) / ((N + 1).factorial : ℝ) =
          (((N - n.val).factorial * n.val.factorial : ℕ) : ℝ) ^ 2 := by
      rw [Nat.factorial_succ]
      have hpos : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hfac : (N.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      push_cast; field_simp [hpos, hfac]
    rw [hnum, Real.sqrt_sq (by positivity)]
    have hpos_d : ((((N - n.val).factorial * n.val.factorial : ℕ) : ℝ)) ≠ 0 := by positivity
    push_cast at hpos_d ⊢
    field_simp [hpos_d]
  · have hcond : ¬(0 ≤ N ∧ |(0 : ℤ)| ≤ ((0 : ℕ) : ℤ) ∧ (n.val : ℤ) = (n'.val : ℤ) + 0) :=
      fun h ↦ hnn (Fin.ext (by omega))
    simp [clebschGordanSpin_eq_zero_of_not_cond hcond, hnn]

/-- Matrix of the irreducible tensor operator $\hat{T}^j_{l, k}$ in the standard $\hat{J}_z$
basis `spinBasis N` (`RESUMBIT.tex`, Appendix E, lines 829–833). -/
def irreducibleTensorMat (N l : ℕ) (k : ℤ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  Matrix.of fun n' n ↦
    ((Real.sqrt ((2 * (l : ℝ) + 1) / ((N : ℝ) + 1)) * clebschGordanSpin N l k n n' : ℝ) : ℂ)

theorem irreducibleTensorMat_def (N l : ℕ) (k : ℤ) :
    irreducibleTensorMat N l k = Matrix.of fun n' n ↦
      ((Real.sqrt ((2 * (l : ℝ) + 1) / ((N : ℝ) + 1)) *
        clebschGordanSpin N l k n n' : ℝ) : ℂ) := by
  unfold irreducibleTensorMat; rfl

@[simp] theorem irreducibleTensorMat_apply (N l : ℕ) (k : ℤ) (n' n : Fin (N + 1)) :
    irreducibleTensorMat N l k n' n =
      ((Real.sqrt ((2 * (l : ℝ) + 1) / ((N : ℝ) + 1)) *
        clebschGordanSpin N l k n n' : ℝ) : ℂ) := by
  rw [irreducibleTensorMat_def]; rfl

theorem irreducibleTensorMat_diag_zero_of_ne_zero (N l : ℕ) {k : ℤ} (hk : k ≠ 0)
    (n : Fin (N + 1)) :
    irreducibleTensorMat N l k n n = 0 := by
  have hcond : ¬(l ≤ N ∧ |k| ≤ (l : ℤ) ∧ (n.val : ℤ) = (n.val : ℤ) + k) := fun h ↦ hk (by omega)
  simp [clebschGordanSpin_eq_zero_of_not_cond hcond]

theorem trace_irreducibleTensorMat_of_ne_zero (N l : ℕ) {k : ℤ} (hk : k ≠ 0) :
    (irreducibleTensorMat N l k).trace = 0 := by
  rw [Matrix.trace]
  exact Finset.sum_eq_zero fun n _ ↦ irreducibleTensorMat_diag_zero_of_ne_zero N l hk n

theorem trace_irreducibleTensorMat_zero_zero (N : ℕ) :
    (irreducibleTensorMat N 0 0).trace = ((Real.sqrt ((N : ℝ) + 1) : ℝ) : ℂ) := by
  rw [Matrix.trace]
  have hterm (n : Fin (N + 1)) :
      Matrix.diag (irreducibleTensorMat N 0 0) n =
        ((Real.sqrt (1 / ((N : ℝ) + 1)) : ℝ) : ℂ) := by
    simp [Matrix.diag]
  simp_rw [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hreal : ((N + 1 : ℕ) : ℝ) * Real.sqrt (1 / ((N : ℝ) + 1)) = Real.sqrt ((N : ℝ) + 1) := by
    rw [Nat.cast_add, Nat.cast_one, Real.sqrt_div zero_le_one, Real.sqrt_one, mul_one_div]
    rw [div_eq_iff (Real.sqrt_pos.mpr hpos).ne', Real.mul_self_sqrt hpos.le]
  exact_mod_cast hreal

/-- Irreducible tensor operator $\hat{T}^j_{l, k}$ on `SpinSpace N`
(`RESUMBIT.tex`, Appendix E, lines 829–833). -/
def irreducibleTensorOp (N l : ℕ) (k : ℤ) : SpinSpace N →L[ℂ] SpinSpace N :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) (irreducibleTensorMat N l k)

theorem irreducibleTensorOp_def (N l : ℕ) (k : ℤ) :
    irreducibleTensorOp N l k = Matrix.toEuclideanCLM (𝕜 := ℂ) (irreducibleTensorMat N l k) := by
  unfold irreducibleTensorOp; rfl

@[simp] theorem irreducibleTensorOp_apply (N l : ℕ) (k : ℤ) (v : SpinSpace N) :
    irreducibleTensorOp N l k v =
      Matrix.toEuclideanCLM (𝕜 := ℂ) (irreducibleTensorMat N l k) v := by
  rw [irreducibleTensorOp_def]

theorem irreducibleTensorOp_apply_matrix (N l : ℕ) (k : ℤ) (n n' : Fin (N + 1)) :
    ⟪spinBasis N n', irreducibleTensorOp N l k (spinBasis N n)⟫_ℂ =
      ((Real.sqrt ((2 * (l : ℝ) + 1) / ((N : ℝ) + 1)) *
        clebschGordanSpin N l k n n' : ℝ) : ℂ) := by
  rw [inner_spinBasis_left, irreducibleTensorOp_apply, spinBasis_apply,
    EuclideanSpace.basisFun_apply]
  change (Matrix.toEuclideanCLM (𝕜 := ℂ) (irreducibleTensorMat N l k)
    (WithLp.toLp 2 (Pi.single n 1))) n' = _
  rw [Matrix.toEuclideanCLM_toLp]
  simp [Matrix.mulVec_single]

theorem irreducibleTensorOp_zero_zero_eq_inv_sqrt (N : ℕ) :
    irreducibleTensorOp N 0 0 =
      (((Real.sqrt ((N : ℝ) + 1))⁻¹ : ℝ) : ℂ) • ContinuousLinearMap.id ℂ (SpinSpace N) := by
  rw [irreducibleTensorOp_def]
  have hmat : irreducibleTensorMat N 0 0 =
      (((Real.sqrt ((N : ℝ) + 1))⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) := by
    ext n' n
    rw [irreducibleTensorMat_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    simp only [Nat.cast_zero, mul_zero, zero_add, clebschGordanSpin_zero_zero]
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one, one_div]
    by_cases h : n' = n
    · subst h; simp
    · simp [h, Ne.symm h]
  rw [hmat, map_smul, map_one]
  rfl

@[simp] theorem irreducibleTensorOp_zero_zero (N : ℕ) :
    irreducibleTensorOp N 0 0 =
      ((((((N : ℝ) + 1) ^ (-1 / 2 : ℝ)) : ℝ) : ℂ) • ContinuousLinearMap.id ℂ (SpinSpace N)) := by
  rw [irreducibleTensorOp_zero_zero_eq_inv_sqrt]
  congr 2
  have hpos : (0 : ℝ) ≤ (N : ℝ) + 1 := by positivity
  rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hpos, Real.sqrt_eq_rpow]

theorem clebschGordanSpin_one_zero_diag {N : ℕ} (hN : 1 ≤ N) (n : Fin (N + 1)) :
    clebschGordanSpin N 1 0 n n =
      ((N : ℝ) - 2 * (n.val : ℝ)) / Real.sqrt ((N * (N + 2) : ℕ) : ℝ) := by
  have hcond : 1 ≤ N ∧ |(0 : ℤ)| ≤ ((1 : ℕ) : ℤ) ∧ (n.val : ℤ) = (n.val : ℤ) + 0 := by
    refine ⟨hN, by norm_num, by ring⟩
  rw [clebschGordanSpin_def, ite_eq_left_iff.mpr (fun h ↦ absurd hcond h)]
  dsimp only
  have hn : n.val ≤ N := Nat.le_of_lt_succ n.isLt
  have hN_eq : N = (N - 1) + 1 := by omega
  have hfacN : (N.factorial : ℝ) = (N : ℝ) * ((N - 1).factorial : ℝ) := by
    exact_mod_cast (show N.factorial = N * (N - 1).factorial by
      conv_lhs => rw [hN_eq, Nat.factorial_succ, ← hN_eq])
  have hfacN2 : ((N + 2).factorial : ℝ) =
      ((N + 2 : ℕ) : ℝ) * ((N + 1 : ℕ) : ℝ) * (N : ℝ) * ((N - 1).factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.factorial_succ]
    push_cast; rw [hfacN]; ring
  have hden_pos : (0 : ℝ) < ((N * (N + 2) : ℕ) : ℝ) := by positivity
  have hpref :
      Real.sqrt ((((N + 1) * (N - 1).factorial * (1 : ℕ).factorial * (1 : ℕ).factorial *
          (N - n.val).factorial * n.val.factorial * ((1 : ℕ) + (0 : ℤ)).toNat.factorial *
          ((1 : ℕ) - (0 : ℤ)).toNat.factorial * (N - n.val).factorial * n.val.factorial : ℕ) :
          ℝ) / ((N + 1 + 1).factorial : ℝ)) =
        (((N - n.val).factorial * n.val.factorial : ℕ) : ℝ) /
          Real.sqrt ((N * (N + 2) : ℕ) : ℝ) := by
    have hnum_eq :
        (((N + 1) * (N - 1).factorial * (1 : ℕ).factorial * (1 : ℕ).factorial *
            (N - n.val).factorial * n.val.factorial * ((1 : ℕ) + (0 : ℤ)).toNat.factorial *
            ((1 : ℕ) - (0 : ℤ)).toNat.factorial * (N - n.val).factorial * n.val.factorial : ℕ) :
            ℝ) / ((N + 1 + 1).factorial : ℝ) =
          ((((N - n.val).factorial * n.val.factorial : ℕ) : ℝ) ^ 2) /
            ((N * (N + 2) : ℕ) : ℝ) := by
      have hfac1 : ((N - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hN0 : (N : ℝ) ≠ 0 := by positivity
      have hN1 : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hN2 : ((N + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      rw [show N + 1 + 1 = N + 2 by omega, hfacN2]
      simp only [Nat.factorial_one, add_zero, sub_zero]
      push_cast; field_simp [hfac1, hN0, hN1, hN2]; ring
    rw [hnum_eq, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (by positivity)]
  rw [hpref]
  by_cases hn0 : n.val = 0
  · have ht0 : (max (0 : ℤ) (max 0 ((n.val : ℤ) + (1 : ℕ) - (N : ℤ)))).toNat = 0 := by omega
    have ht1 : min 1 (min n.val (((1 : ℕ) : ℤ) + 0).toNat) = 0 := by omega
    rw [ht0, ht1, Finset.Icc_self, Finset.sum_singleton]
    have hs_eq : ((N : ℤ) - (1 : ℕ) - (n.val : ℤ) + (0 : ℕ)).toNat = N - 1 := by omega
    rw [hs_eq]
    simp only [hn0, Nat.sub_zero, Nat.factorial_zero, Nat.cast_zero, sub_self, Int.toNat_zero,
      pow_zero, one_mul, mul_one, Nat.sub_self]
    rw [hfacN]
    have hfac1 : ((N - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hsq : Real.sqrt ((N * (N + 2) : ℕ) : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hden_pos).ne'
    push_cast; field_simp [hfac1, hsq]; ring
  · by_cases hnN : n.val = N
    · have ht0 : (max (0 : ℤ) (max 0 ((n.val : ℤ) + (1 : ℕ) - (N : ℤ)))).toNat = 1 := by omega
      have ht1 : min 1 (min n.val (((1 : ℕ) : ℤ) + 0).toNat) = 1 := by omega
      rw [ht0, ht1, Finset.Icc_self, Finset.sum_singleton]
      have hs1 : ((N : ℤ) - (1 : ℕ) - (n.val : ℤ) + (1 : ℕ)).toNat = 0 := by omega
      have hs2 : ((1 : ℕ) : ℤ) - 0 = 1 := by norm_num
      have hs3 : n.val - 1 = N - 1 := by omega
      have hs4 : ((1 : ℕ) : ℤ) + 0 = 1 := by norm_num
      rw [hs1, hs2, hs3, hs4]
      simp only [hnN, Nat.sub_self, Nat.factorial_zero, pow_one, Int.toNat_one, Nat.factorial_one,
        one_mul, mul_one]
      rw [hfacN]
      have hfac1 : ((N - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hsq : Real.sqrt ((N * (N + 2) : ℕ) : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hden_pos).ne'
      push_cast; field_simp [hfac1, hsq]; ring
    · have ht0 : (max (0 : ℤ) (max 0 ((n.val : ℤ) + (1 : ℕ) - (N : ℤ)))).toNat = 0 := by omega
      have ht1 : min 1 (min n.val (((1 : ℕ) : ℤ) + 0).toNat) = 1 := by omega
      rw [ht0, ht1, show Finset.Icc (0 : ℕ) 1 = {0, 1} by decide,
        Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)]
      have he0 : ((N : ℤ) - (1 : ℕ) - (n.val : ℤ) + (0 : ℕ)).toNat = N - 1 - n.val := by omega
      have he1 : ((N : ℤ) - (1 : ℕ) - (n.val : ℤ) + (1 : ℕ)).toNat = N - n.val := by omega
      have hsub1 : N - n.val = (N - 1 - n.val) + 1 := by omega
      have hsub2 : n.val = (n.val - 1) + 1 := by omega
      have hfac_a : ((N - n.val).factorial : ℝ) =
          ((N - n.val : ℕ) : ℝ) * ((N - 1 - n.val).factorial : ℝ) := by
        exact_mod_cast (show (N - n.val).factorial = (N - n.val) * (N - 1 - n.val).factorial by
          conv_lhs => rw [hsub1, Nat.factorial_succ, ← hsub1])
      have hfac_b : (n.val.factorial : ℝ) = (n.val : ℝ) * ((n.val - 1).factorial : ℝ) := by
        exact_mod_cast (show n.val.factorial = n.val * (n.val - 1).factorial by
          conv_lhs => rw [hsub2, Nat.factorial_succ, ← hsub2])
      rw [he0, he1]
      simp only [Nat.cast_zero, sub_self, Int.toNat_zero, Nat.factorial_zero, Nat.sub_zero,
        pow_zero, one_mul, mul_one, pow_one, Nat.sub_self, Nat.factorial_one,
        show ((1 : ℕ) : ℤ) - 0 = 1 by norm_num, Int.toNat_one,
        show ((1 : ℕ) : ℤ) + 0 = 1 by norm_num]
      have hfa : ((N - 1 - n.val).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hfb : ((n.val - 1).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hsq : Real.sqrt ((N * (N + 2) : ℕ) : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hden_pos).ne'
      have hNn : ((N - n.val : ℕ) : ℝ) = (N : ℝ) - (n.val : ℝ) := Nat.cast_sub hn
      have hNn_ne : (N : ℝ) - (n.val : ℝ) ≠ 0 := by
        have : (n.val : ℝ) < (N : ℝ) := by exact_mod_cast (show n.val < N by omega)
        linarith
      have hn_ne : (n.val : ℝ) ≠ 0 := by exact_mod_cast hn0
      push_cast
      rw [hfac_a, hfac_b, hNn]
      field_simp [hfa, hfb, hsq, hNn_ne, hn_ne]
      ring

theorem trace_irreducibleTensorMat_one_zero (N : ℕ) :
    (irreducibleTensorMat N 1 0).trace = 0 := by
  rw [Matrix.trace]
  by_cases hN : 1 ≤ N
  · have hsum : (∑ n : Fin (N + 1), ((N : ℝ) - 2 * (n.val : ℝ))) = 0 := by
      have hrev :
          (∑ n : Fin (N + 1), ((N : ℝ) - 2 * (n.val : ℝ))) =
            ∑ n : Fin (N + 1), ((N : ℝ) - 2 * ((Fin.rev n).val : ℝ)) :=
        (Equiv.sum_comp Fin.revPerm (fun n : Fin (N + 1) ↦ ((N : ℝ) - 2 * (n.val : ℝ)))).symm
      have hneg :
          (∑ n : Fin (N + 1), ((N : ℝ) - 2 * ((Fin.rev n).val : ℝ))) =
            ∑ n : Fin (N + 1), -((N : ℝ) - 2 * (n.val : ℝ)) := by
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        have hn : n.val ≤ N := Nat.le_of_lt_succ n.isLt
        rw [Fin.val_rev, show N + 1 - (n.val + 1) = N - n.val by omega, Nat.cast_sub hn]
        ring
      rw [hneg, Finset.sum_neg_distrib] at hrev
      linarith
    have hdiag :
        (∑ n : Fin (N + 1), Matrix.diag (irreducibleTensorMat N 1 0) n) =
          (((Real.sqrt ((2 * (1 : ℝ) + 1) / ((N : ℝ) + 1)) /
            Real.sqrt ((N * (N + 2) : ℕ) : ℝ) : ℝ) : ℂ)) *
            ((∑ n : Fin (N + 1), ((N : ℝ) - 2 * (n.val : ℝ)) : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      simp only [Matrix.diag, irreducibleTensorMat_apply, clebschGordanSpin_one_zero_diag hN,
        Nat.cast_one, ← Complex.ofReal_mul]
      congr 1
      ring
    rw [hdiag, hsum, Complex.ofReal_zero, mul_zero]
  · have hN0 : N = 0 := by omega
    subst hN0
    refine Finset.sum_eq_zero fun n _ ↦ ?_
    have hcond : ¬(1 ≤ 0 ∧ |(0 : ℤ)| ≤ ((1 : ℕ) : ℤ) ∧ (n.val : ℤ) = (n.val : ℤ) + 0) := by
      omega
    simp [Matrix.diag, clebschGordanSpin_eq_zero_of_not_cond hcond]

/-! ### 3. Stratonovich-Weyl Kernel and $\mathrm{SU}(2)$ Wigner Function (`RESUMBIT.tex:811-820`) -/

/-- Stratonovich-Weyl kernel $\hat{w}(\theta, \phi)$ on `SpinSpace N`
(`RESUMBIT.tex`, Appendix E, lines 816–820). -/
def stratonovichWeylKernel (N : ℕ) (θ φ : ℝ) : SpinSpace N →L[ℂ] SpinSpace N :=
  (((Real.sqrt ((N : ℝ) + 1))⁻¹ : ℝ) : ℂ) •
    ∑ l ∈ Finset.range (N + 1),
      ∑ k ∈ Finset.Icc (-(l : ℤ)) (l : ℤ),
        physSphericalHarmonic l k θ φ • irreducibleTensorOp N l k

theorem stratonovichWeylKernel_def (N : ℕ) (θ φ : ℝ) :
    stratonovichWeylKernel N θ φ =
      (((Real.sqrt ((N : ℝ) + 1))⁻¹ : ℝ) : ℂ) •
        ∑ l ∈ Finset.range (N + 1),
          ∑ k ∈ Finset.Icc (-(l : ℤ)) (l : ℤ),
            physSphericalHarmonic l k θ φ • irreducibleTensorOp N l k := by
  unfold stratonovichWeylKernel; rfl

/-- $\mathrm{SU}(2)$ Wigner function $W(\theta, \phi) = \langle \psi | \hat{w}(\theta, \phi) |
\psi \rangle$ for $|\psi\rangle \in \text{SpinSpace } N$ (`RESUMBIT.tex`, Appendix E, lines
811–813). -/
def spinWignerFunction (N : ℕ) (ψ : SpinSpace N) (θ φ : ℝ) : ℂ :=
  ⟪ψ, stratonovichWeylKernel N θ φ ψ⟫_ℂ

theorem spinWignerFunction_def (N : ℕ) (ψ : SpinSpace N) (θ φ : ℝ) :
    spinWignerFunction N ψ θ φ = ⟪ψ, stratonovichWeylKernel N θ φ ψ⟫_ℂ := by
  unfold spinWignerFunction; rfl

/-- Trace formulation $W(\theta, \phi) = \mathrm{tr}(|\psi\rangle\langle\psi|\,
\hat{w}(\theta, \phi))$ (`RESUMBIT.tex`, Appendix E, lines 811–813). -/
theorem spinWignerFunction_eq_trace (N : ℕ) (ψ : SpinSpace N) (θ φ : ℝ) :
    spinWignerFunction N ψ θ φ =
      LinearMap.trace ℂ (SpinSpace N)
        (InnerProductSpace.rankOne ℂ ψ ψ ∘L stratonovichWeylKernel N θ φ) := by
  rw [spinWignerFunction_def, InnerProductSpace.rankOne_comp, InnerProductSpace.trace_rankOne,
    ContinuousLinearMap.adjoint_inner_left]

theorem spinWignerFunction_smul (N : ℕ) (c : ℂ) (ψ : SpinSpace N) (θ φ : ℝ) :
    spinWignerFunction N (c • ψ) θ φ = ((‖c‖ ^ 2 : ℝ) : ℂ) * spinWignerFunction N ψ θ φ := by
  rw [spinWignerFunction_def, spinWignerFunction_def, map_smul, inner_smul_left, inner_smul_right,
    ← mul_assoc, Complex.conj_mul']
  congr 1; push_cast; rfl

@[simp] theorem stratonovichWeylKernel_zero (θ φ : ℝ) :
    stratonovichWeylKernel 0 θ φ = ContinuousLinearMap.id ℂ (SpinSpace 0) := by
  rw [stratonovichWeylKernel_def, Finset.range_one, Finset.sum_singleton]
  simp only [Nat.cast_zero, neg_zero, Finset.Icc_self, Finset.sum_singleton,
    physSphericalHarmonic_zero_zero, one_smul, irreducibleTensorOp_zero_zero_eq_inv_sqrt]
  norm_num

@[simp] theorem spinWignerFunction_zero (ψ : SpinSpace 0) (θ φ : ℝ) :
    spinWignerFunction 0 ψ θ φ = ((‖ψ‖ ^ 2 : ℝ) : ℂ) := by
  rw [spinWignerFunction_def, stratonovichWeylKernel_zero, ContinuousLinearMap.id_apply,
    inner_self_eq_norm_sq_to_K]
  push_cast; rfl

private theorem intervalIntegrable_finset_sum {ι E : Type*} [NormedAddCommGroup E]
    (s : Finset ι) {f : ι → ℝ → E} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    IntervalIntegrable (fun x ↦ ∑ i ∈ s, f i x) MeasureTheory.volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private theorem intervalIntegrable_physSphericalHarmonic_term_az (N l : ℕ) (k : ℤ) (θ : ℝ) :
    IntervalIntegrable (fun φ ↦ physSphericalHarmonic l k θ φ • irreducibleTensorOp N l k)
      MeasureTheory.volume 0 (2 * π) :=
  ((continuous_physSphericalHarmonic_az l k θ).smul continuous_const).intervalIntegrable 0 (2 * π)

private theorem intervalIntegrable_physSphericalHarmonic_sum_az (N l : ℕ) (θ : ℝ) :
    IntervalIntegrable
      (fun φ ↦ ∑ k ∈ Finset.Icc (-(l : ℤ)) (l : ℤ),
        physSphericalHarmonic l k θ φ • irreducibleTensorOp N l k)
      MeasureTheory.volume 0 (2 * π) :=
  intervalIntegrable_finset_sum _ fun k _ ↦
    intervalIntegrable_physSphericalHarmonic_term_az N l k θ

private theorem continuous_physSphericalHarmonic_inner_sin (l : ℕ) (k : ℤ) :
    Continuous (fun θ ↦ (∫ φ in (0 : ℝ)..(2 * π), physSphericalHarmonic l k θ φ) *
      (Real.sin θ : ℂ)) := by
  have hfun : (fun θ ↦ (∫ φ in (0 : ℝ)..(2 * π), physSphericalHarmonic l k θ φ) *
        (Real.sin θ : ℂ)) =
      fun θ ↦ physSphericalHarmonic l k θ 0 *
        (∫ φ in (0 : ℝ)..(2 * π), Complex.exp (Complex.I * (k : ℂ) * (φ : ℂ))) *
        (Real.sin θ : ℂ) := by
    ext θ
    congr 1
    rw [show (fun φ : ℝ ↦ physSphericalHarmonic l k θ φ) =
        fun φ : ℝ ↦ physSphericalHarmonic l k θ 0 * Complex.exp (Complex.I * (k : ℂ) * (φ : ℂ))
      from funext (physSphericalHarmonic_sep l k θ)]
    exact intervalIntegral.integral_const_mul _ _
  rw [hfun]
  exact ((continuous_physSphericalHarmonic_col l k 0).mul continuous_const).mul
    (Complex.continuous_ofReal.comp Real.continuous_sin)

private theorem intervalIntegrable_physSphericalHarmonic_inner_sin_term (N l : ℕ) (k : ℤ) :
    IntervalIntegrable
      (fun θ ↦ ((∫ φ in (0 : ℝ)..(2 * π), physSphericalHarmonic l k θ φ) * (Real.sin θ : ℂ)) •
        irreducibleTensorOp N l k)
      MeasureTheory.volume 0 π :=
  ((continuous_physSphericalHarmonic_inner_sin l k).smul continuous_const).intervalIntegrable 0 π

private theorem intervalIntegrable_physSphericalHarmonic_inner_sin_sum (N l : ℕ) :
    IntervalIntegrable
      (fun θ ↦ ∑ k ∈ Finset.Icc (-(l : ℤ)) (l : ℤ),
        ((∫ φ in (0 : ℝ)..(2 * π), physSphericalHarmonic l k θ φ) * (Real.sin θ : ℂ)) •
          irreducibleTensorOp N l k)
      MeasureTheory.volume 0 π :=
  intervalIntegrable_finset_sum _ fun k _ ↦
    intervalIntegrable_physSphericalHarmonic_inner_sin_term N l k

private theorem stratonovichWeylKernel_az_integral (N : ℕ) (θ : ℝ) :
    (Real.sin θ : ℂ) • ∫ φ in (0 : ℝ)..(2 * π), stratonovichWeylKernel N θ φ =
      (((Real.sqrt ((N : ℝ) + 1))⁻¹ : ℝ) : ℂ) •
        ∑ l ∈ Finset.range (N + 1), ∑ k ∈ Finset.Icc (-(l : ℤ)) (l : ℤ),
          ((∫ φ in (0 : ℝ)..(2 * π), physSphericalHarmonic l k θ φ) * (Real.sin θ : ℂ)) •
            irreducibleTensorOp N l k := by
  simp_rw [stratonovichWeylKernel_def]
  rw [intervalIntegral.integral_smul,
    intervalIntegral.integral_finsetSum fun l _ ↦
      intervalIntegrable_physSphericalHarmonic_sum_az N l θ]
  have hsum_l :
      ∑ l ∈ Finset.range (N + 1),
          ∫ φ in (0 : ℝ)..(2 * π),
            ∑ k ∈ Finset.Icc (-(l : ℤ)) (l : ℤ),
              physSphericalHarmonic l k θ φ • irreducibleTensorOp N l k =
        ∑ l ∈ Finset.range (N + 1),
          ∑ k ∈ Finset.Icc (-(l : ℤ)) (l : ℤ),
            (∫ φ in (0 : ℝ)..(2 * π), physSphericalHarmonic l k θ φ) •
              irreducibleTensorOp N l k := by
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [intervalIntegral.integral_finsetSum fun k _ ↦
      intervalIntegrable_physSphericalHarmonic_term_az N l k θ]
    exact Finset.sum_congr rfl fun k _ ↦ intervalIntegral.integral_smul_const _ _
  rw [hsum_l, smul_comm, Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_smul, mul_comm]

/-- Uniform spherical probability integral of the Stratonovich-Weyl kernel:
$\frac{1}{4\pi}\int_0^\pi \sin\theta \int_0^{2\pi} \hat{w}(\theta, \phi)\,\mathrm{d}\phi\,
\mathrm{d}\theta = \frac{1}{N+1}\hat{I}$. -/
theorem stratonovichWeylKernel_sphere_integral (N : ℕ) :
    ((1 / (4 * π) : ℝ) : ℂ) •
        ∫ θ in (0 : ℝ)..π,
          (Real.sin θ : ℂ) • ∫ φ in (0 : ℝ)..(2 * π), stratonovichWeylKernel N θ φ =
      (1 / ((N : ℂ) + 1)) • ContinuousLinearMap.id ℂ (SpinSpace N) := by
  simp_rw [stratonovichWeylKernel_az_integral]
  rw [intervalIntegral.integral_smul,
    intervalIntegral.integral_finsetSum fun l _ ↦
      intervalIntegrable_physSphericalHarmonic_inner_sin_sum N l]
  have houter :
      ∑ l ∈ Finset.range (N + 1),
          ∫ θ in (0 : ℝ)..π,
            ∑ k ∈ Finset.Icc (-(l : ℤ)) (l : ℤ),
              ((∫ φ in (0 : ℝ)..(2 * π), physSphericalHarmonic l k θ φ) * (Real.sin θ : ℂ)) •
                irreducibleTensorOp N l k =
        ∑ l ∈ Finset.range (N + 1),
          ∑ k ∈ Finset.Icc (-(l : ℤ)) (l : ℤ),
            (∫ θ in (0 : ℝ)..π,
              (∫ φ in (0 : ℝ)..(2 * π), physSphericalHarmonic l k θ φ) * (Real.sin θ : ℂ)) •
              irreducibleTensorOp N l k := by
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [intervalIntegral.integral_finsetSum fun k _ ↦
      intervalIntegrable_physSphericalHarmonic_inner_sin_term N l k]
    exact Finset.sum_congr rfl fun k _ ↦ intervalIntegral.integral_smul_const _ _
  rw [houter, smul_comm, Finset.smul_sum]
  have hcoeff (l : ℕ) (k : ℤ) (hk : k ∈ Finset.Icc (-(l : ℤ)) (l : ℤ)) :
      ((1 / (4 * π) : ℝ) : ℂ) •
          (∫ θ in (0 : ℝ)..π,
            (∫ φ in (0 : ℝ)..(2 * π), physSphericalHarmonic l k θ φ) * (Real.sin θ : ℂ)) •
            irreducibleTensorOp N l k =
        (if (l, k) = (0, 0) then (1 : ℂ) else 0) • irreducibleTensorOp N l k := by
    rw [smul_smul]
    congr 1
    have hkabs : |k| ≤ (l : ℤ) := abs_le.mpr (Finset.mem_Icc.mp hk)
    have hsp := sphereProbInner_physSphericalHarmonic hkabs (by simp : |(0 : ℤ)| ≤ ((0 : ℕ) : ℤ))
    rw [sphereProbInner_def] at hsp
    simp only [physSphericalHarmonic_zero_zero, star_one, mul_one] at hsp
    exact hsp
  have hsum_collapse :
      ∑ l ∈ Finset.range (N + 1),
          ((1 / (4 * π) : ℝ) : ℂ) •
            ∑ k ∈ Finset.Icc (-(l : ℤ)) (l : ℤ),
              (∫ θ in (0 : ℝ)..π,
                (∫ φ in (0 : ℝ)..(2 * π), physSphericalHarmonic l k θ φ) * (Real.sin θ : ℂ)) •
                irreducibleTensorOp N l k =
        irreducibleTensorOp N 0 0 := by
    have hstep :
        ∑ l ∈ Finset.range (N + 1),
            ((1 / (4 * π) : ℝ) : ℂ) •
              ∑ k ∈ Finset.Icc (-(l : ℤ)) (l : ℤ),
                (∫ θ in (0 : ℝ)..π,
                  (∫ φ in (0 : ℝ)..(2 * π), physSphericalHarmonic l k θ φ) * (Real.sin θ : ℂ)) •
                  irreducibleTensorOp N l k =
          ∑ l ∈ Finset.range (N + 1),
            ∑ k ∈ Finset.Icc (-(l : ℤ)) (l : ℤ),
              (if (l, k) = (0, 0) then (1 : ℂ) else 0) • irreducibleTensorOp N l k := by
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun k hk ↦ hcoeff l k hk
    rw [hstep, Finset.sum_eq_single 0]
    · simp
    · intro l _ hl0
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      simp [hl0]
    · intro h0; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ N)) h0
  rw [hsum_collapse, irreducibleTensorOp_zero_zero_eq_inv_sqrt, smul_smul]
  congr 1
  have hpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hreal : (Real.sqrt ((N : ℝ) + 1))⁻¹ * (Real.sqrt ((N : ℝ) + 1))⁻¹ = 1 / ((N : ℝ) + 1) := by
    rw [← mul_inv, Real.mul_self_sqrt hpos.le, one_div]
  have hc : ((1 / ((N : ℝ) + 1) : ℝ) : ℂ) = 1 / ((N : ℂ) + 1) := by push_cast; rfl
  rw [← hc]
  exact_mod_cast hreal

private theorem intervalIntegrable_stratonovichWeylKernel_az (N : ℕ) (θ : ℝ) :
    IntervalIntegrable (fun φ ↦ stratonovichWeylKernel N θ φ) MeasureTheory.volume 0 (2 * π) := by
  simp_rw [stratonovichWeylKernel_def]
  exact (intervalIntegrable_finset_sum _ fun l _ ↦
    intervalIntegrable_physSphericalHarmonic_sum_az N l θ).smul
    (((Real.sqrt ((N : ℝ) + 1))⁻¹ : ℝ) : ℂ)

private theorem intervalIntegrable_stratonovichWeylKernel_inner_sin (N : ℕ) :
    IntervalIntegrable
      (fun θ ↦ (Real.sin θ : ℂ) • ∫ φ in (0 : ℝ)..(2 * π), stratonovichWeylKernel N θ φ)
      MeasureTheory.volume 0 π := by
  simp_rw [stratonovichWeylKernel_az_integral]
  exact (intervalIntegrable_finset_sum _ fun l _ ↦
    intervalIntegrable_physSphericalHarmonic_inner_sin_sum N l).smul
    (((Real.sqrt ((N : ℝ) + 1))⁻¹ : ℝ) : ℂ)

/-- Uniform spherical probability integral of the Wigner function (`RESUMBIT.tex`, Appendix E,
lines 811–813):
$\frac{1}{4\pi}\int_0^\pi \int_0^{2\pi} W(\theta, \phi)\,\sin\theta\,\mathrm{d}\phi\,
\mathrm{d}\theta = \frac{\|\psi\|^2}{N+1}$. -/
theorem spinWignerFunction_sphere_integral (N : ℕ) (ψ : SpinSpace N) :
    ((1 / (4 * π) : ℝ) : ℂ) *
        ∫ θ in (0 : ℝ)..π,
          (∫ φ in (0 : ℝ)..(2 * π), spinWignerFunction N ψ θ φ) * (Real.sin θ : ℂ) =
      (1 / ((N : ℂ) + 1)) * ((‖ψ‖ ^ 2 : ℝ) : ℂ) := by
  let L : (SpinSpace N →L[ℂ] SpinSpace N) →L[ℂ] ℂ :=
    (innerSL ℂ ψ).comp (ContinuousLinearMap.apply ℂ (SpinSpace N) ψ)
  have hL (T : SpinSpace N →L[ℂ] SpinSpace N) : L T = ⟪ψ, T ψ⟫_ℂ := rfl
  have hcomm :
      ∫ θ in (0 : ℝ)..π,
          (∫ φ in (0 : ℝ)..(2 * π), spinWignerFunction N ψ θ φ) * (Real.sin θ : ℂ) =
        L (∫ θ in (0 : ℝ)..π,
          (Real.sin θ : ℂ) • ∫ φ in (0 : ℝ)..(2 * π), stratonovichWeylKernel N θ φ) := by
    rw [← L.intervalIntegral_comp_comm (intervalIntegrable_stratonovichWeylKernel_inner_sin N)]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [map_smul,
      ← L.intervalIntegral_comp_comm (intervalIntegrable_stratonovichWeylKernel_az N θ)]
    simp only [hL, spinWignerFunction_def, smul_eq_mul, mul_comm]
  rw [hcomm]
  have hker := congrArg L (stratonovichWeylKernel_sphere_integral N)
  rw [map_smul, map_smul, hL (ContinuousLinearMap.id ℂ (SpinSpace N)),
    ContinuousLinearMap.id_apply, inner_self_eq_norm_sq_to_K, smul_eq_mul, smul_eq_mul] at hker
  rw [hker]
  congr 1; push_cast; rfl

end Papers.arxiv_2606_30276

end
