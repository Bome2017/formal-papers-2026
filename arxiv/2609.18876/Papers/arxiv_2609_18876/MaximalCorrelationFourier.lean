module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alejandro Cohen, Rafael G. L. D'Oliveira, and Alex Sprintson, "Low-Rank Masking for Single-Server
Matrix Multiplication", arXiv:2609.18876 (v1), https://arxiv.org/abs/2609.18876v1. Original paper
copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2609_18876.MaximalCorrelationDefs

import Mathlib.NumberTheory.LegendreSymbol.Complex
import TauCeti.InformationTheory.Coding.CharacterSum

/-!
# Fourier Spectral Characterization of Maximal Correlation (`arxiv-2609.18876`)

This module formalizes the Fourier spectral characterization of maximal correlation for additive
masking of uniform finite-group/matrix inputs and the invariance of maximal correlation when
extending $(X, Y)$ to the complete server view $\mathcal{T} = (X, Y, X Y)$ (Section 2.5, proof of
Theorem 4 `\label{thm:rho}`) in Alejandro Cohen, Rafael G. L. D'Oliveira, and Alex Sprintson,
*"Low-Rank Masking for Single-Server Matrix Multiplication"* (`arXiv:2609.18876v1`,
`main.tex`).

## Main declarations

- `Papers.arxiv_2609_18876.maxCorr_singleUpload_eq_sup_norm`:
  for uniform $A \in F^{n \times n}$ and independent additive mask $R \sim p_R$,
  $\rho_{\mathrm{m}}(A; A + R) = \sup_{H \neq 0} \bigl\|\mathbb{E}_R[\chi_H(R)]\bigr\|$.
- `Papers.arxiv_2609_18876.maxCorr_pairFullView_eq_singleUpload`:
  for independent uniform inputs $(A, B)$ and independent masks $R, S \sim p_R$,
  $\rho_{\mathrm{m}}((A, B); (X, Y, X Y)) = \rho_{\mathrm{m}}(A; A + R)$.

## Source correspondence

All labels below refer to `main.tex` (`arXiv:2609.18876v1`):
- Section 2.5, `\label{thm:rho}` (lines 196–198, proof lines 250–257):
  `Papers.arxiv_2609_18876.maxCorr_singleUpload_eq_sup_norm`,
  `Papers.arxiv_2609_18876.maxCorr_pairFullView_eq_singleUpload`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2609_18876

@[expose] public section

open scoped BigOperators ENNReal Matrix

/-! ### Section 1: Finite Abelian Group Fourier Characterization -/

section GroupFourier

private noncomputable def generalSingleUploadPMF {G : Type*} [Add G]
    (pA pR : PMF G) : PMF (G × G) :=
  pA.bind fun a ↦ pR.map fun r ↦ (a, a + r)

private lemma generalSingleUploadPMF_apply {G : Type*} [AddCommGroup G]
    (pA pR : PMF G) (a x : G) :
    generalSingleUploadPMF pA pR (a, x) = pA a * pR (x - a) := by
  classical
  rw [generalSingleUploadPMF, PMF.bind_apply]
  have hinner : ∀ a', (pR.map fun r ↦ (a', a' + r)) (a, x) =
      if a' = a then pR (x - a) else 0 := fun a' ↦ by
    rw [PMF.map_apply]
    by_cases ha' : a' = a
    · subst ha'
      rw [ite_eq_left rfl, tsum_eq_single (x - a')]
      · simp
      · intro r hr
        have hne : (a', x) ≠ (a', a' + r) := fun h ↦
          hr (eq_sub_iff_add_eq'.mpr (Prod.mk.inj h).2.symm)
        simp [hne]
    · rw [ite_eq_right ha']
      refine (tsum_congr fun r ↦ ?_).trans tsum_zero
      have hne : (a, x) ≠ (a', a' + r) := fun h ↦ ha' (Prod.mk.inj h).1.symm
      simp [hne]
  simp_rw [hinner]
  rw [tsum_eq_single a]
  · simp
  · intro a' ha'
    simp [ha']

private lemma sum_toReal_generalSingleUpload {G : Type*} [AddCommGroup G] [Fintype G]
    (pR : PMF G) (u : G × G → ℝ) :
    ∑ ω : G × G, (generalSingleUploadPMF (PMF.uniformFintype G) pR ω).toReal * u ω =
      ∑ r : G, (pR r).toReal * ((Fintype.card G : ℝ)⁻¹ * ∑ a : G, u (a, a + r)) := by
  rw [Fintype.sum_prod_type]
  have hterm : ∀ a x : G,
      (generalSingleUploadPMF (PMF.uniformFintype G) pR (a, x)).toReal =
        (Fintype.card G : ℝ)⁻¹ * (pR (x - a)).toReal := fun a x ↦ by
    rw [generalSingleUploadPMF_apply, ENNReal.toReal_mul, PMF.uniformFintype_apply,
      ENNReal.toReal_inv, ENNReal.toReal_natCast]
  simp_rw [hterm]
  have hshift : ∀ a : G,
      (∑ x : G, ((Fintype.card G : ℝ)⁻¹ * (pR (x - a)).toReal) * u (a, x)) =
        ∑ r : G, (pR r).toReal * ((Fintype.card G : ℝ)⁻¹ * u (a, a + r)) := fun a ↦ by
    refine Fintype.sum_equiv (Equiv.subRight a) _ _ fun x ↦ ?_
    simp only [Equiv.subRight_apply, add_sub_cancel]
    ring
  simp_rw [hshift]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum]

private lemma sum_toReal_generalSingleUpload_fst {G : Type*} [AddCommGroup G] [Fintype G]
    (pR : PMF G) (f : G → ℝ) :
    ∑ ω : G × G, (generalSingleUploadPMF (PMF.uniformFintype G) pR ω).toReal * f ω.1 =
      (Fintype.card G : ℝ)⁻¹ * ∑ a : G, f a := by
  rw [sum_toReal_generalSingleUpload pR (fun ω ↦ f ω.1)]
  simp only [← Finset.sum_mul, sum_toReal_pmf, one_mul]

private lemma sum_toReal_generalSingleUpload_snd {G : Type*} [AddCommGroup G] [Fintype G]
    (pR : PMF G) (g : G → ℝ) :
    ∑ ω : G × G, (generalSingleUploadPMF (PMF.uniformFintype G) pR ω).toReal * g ω.2 =
      (Fintype.card G : ℝ)⁻¹ * ∑ a : G, g a := by
  rw [sum_toReal_generalSingleUpload pR (fun ω ↦ g ω.2)]
  have hshift : ∀ r : G, ∑ a : G, g (a + r) = ∑ a : G, g a := fun r ↦
    Fintype.sum_equiv (Equiv.addRight r) _ _ fun _ ↦ rfl
  simp_rw [hshift, ← Finset.sum_mul, sum_toReal_pmf, one_mul]

private lemma pair_zero_left {G F : Type*} [AddCommGroup G] [Field F] (pair : G → G → F)
    (haddL : ∀ x y z, pair (x + y) z = pair x z + pair y z) (z : G) :
    pair 0 z = 0 := by
  have h : pair (0 + 0) z = pair 0 z + pair 0 z := haddL 0 0 z
  rw [zero_add] at h
  exact left_eq_add.mp h

private lemma pair_zero_right {G F : Type*} [AddCommGroup G] [Field F] (pair : G → G → F)
    (haddR : ∀ x y z, pair x (y + z) = pair x y + pair x z) (x : G) :
    pair x 0 = 0 := by
  have h : pair x (0 + 0) = pair x 0 + pair x 0 := haddR x 0 0
  rw [zero_add] at h
  exact left_eq_add.mp h

private lemma pair_neg_left {G F : Type*} [AddCommGroup G] [Field F] (pair : G → G → F)
    (haddL : ∀ x y z, pair (x + y) z = pair x z + pair y z) (x z : G) :
    pair (-x) z = -pair x z := by
  apply eq_neg_of_add_eq_zero_left
  rw [← haddL, neg_add_cancel, pair_zero_left pair haddL]

private lemma pair_neg_right {G F : Type*} [AddCommGroup G] [Field F] (pair : G → G → F)
    (haddR : ∀ x y z, pair x (y + z) = pair x y + pair x z) (x z : G) :
    pair x (-z) = -pair x z := by
  apply eq_neg_of_add_eq_zero_left
  rw [← haddR, neg_add_cancel, pair_zero_right pair haddR]

private noncomputable def fourierCoeff {G F : Type*} [Fintype G] [Field F]
    (ψ : AddChar F ℂ) (pair : G → G → F) (f : G → ℝ) (h : G) : ℂ :=
  (Fintype.card G : ℂ)⁻¹ * ∑ m : G, (f m : ℂ) * star (ψ (pair h m))

private lemma sum_star_pair_mul {G F : Type*}
    [AddCommGroup G] [Fintype G] [DecidableEq G] [Field F] [Finite F]
    (ψ : AddChar F ℂ) (pair : G → G → F)
    (haddL : ∀ x y z, pair (x + y) z = pair x z + pair y z)
    (horth : ∀ h : G, ∑ m : G, ψ (pair h m) = if h = 0 then (Fintype.card G : ℂ) else 0)
    (h₁ h₂ : G) :
    ∑ m : G, star (ψ (pair h₁ m)) * ψ (pair h₂ m) =
      if h₁ = h₂ then (Fintype.card G : ℂ) else 0 := by
  have hterm : ∀ m : G, star (ψ (pair h₁ m)) * ψ (pair h₂ m) = ψ (pair (h₂ - h₁) m) := fun m ↦ by
    rw [Complex.star_def, ← AddChar.map_neg_eq_conj, ← pair_neg_left pair haddL,
      ← ψ.map_add_eq_mul, ← haddL, neg_add_eq_sub]
  simp_rw [hterm, horth (h₂ - h₁)]
  by_cases h : h₁ = h₂
  · subst h; simp
  · have hsub : h₂ - h₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
    simp [h, hsub]

private lemma fourier_inversion {G F : Type*}
    [AddCommGroup G] [Fintype G] [DecidableEq G] [Field F] [Finite F]
    (ψ : AddChar F ℂ) (pair : G → G → F)
    (haddL : ∀ x y z, pair (x + y) z = pair x z + pair y z)
    (hcomm : ∀ x y, pair x y = pair y x)
    (horth : ∀ h : G, ∑ m : G, ψ (pair h m) = if h = 0 then (Fintype.card G : ℂ) else 0)
    (f : G → ℝ) (m : G) :
    ∑ h : G, fourierCoeff ψ pair f h * ψ (pair h m) = (f m : ℂ) := by
  have hN : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  calc ∑ h : G, fourierCoeff ψ pair f h * ψ (pair h m)
      = (Fintype.card G : ℂ)⁻¹ *
          ∑ h : G, ∑ m' : G, (f m' : ℂ) * (star (ψ (pair m' h)) * ψ (pair m h)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun h _ ↦ ?_
          simp only [fourierCoeff, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun m' _ ↦ ?_
          rw [hcomm h m, hcomm h m']
          ring
    _ = (Fintype.card G : ℂ)⁻¹ *
          ∑ m' : G, (f m' : ℂ) * ∑ h : G, star (ψ (pair m' h)) * ψ (pair m h) := by
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m' _ ↦ ?_
          rw [← Finset.mul_sum]
    _ = (Fintype.card G : ℂ)⁻¹ * ((f m : ℂ) * (Fintype.card G : ℂ)) := by
          congr 1
          simp_rw [sum_star_pair_mul ψ pair haddL horth]
          simp
    _ = (f m : ℂ) := by
          rw [mul_comm (f m : ℂ), ← mul_assoc, inv_mul_cancel₀ hN, one_mul]

private lemma plancherel {G F : Type*}
    [AddCommGroup G] [Fintype G] [DecidableEq G] [Field F] [Finite F]
    (ψ : AddChar F ℂ) (pair : G → G → F)
    (haddL : ∀ x y z, pair (x + y) z = pair x z + pair y z)
    (hcomm : ∀ x y, pair x y = pair y x)
    (horth : ∀ h : G, ∑ m : G, ψ (pair h m) = if h = 0 then (Fintype.card G : ℂ) else 0)
    (f g : G → ℝ) :
    ((Fintype.card G : ℂ)⁻¹ * ∑ m : G, (f m : ℂ) * (g m : ℂ)) =
      ∑ h : G, star (fourierCoeff ψ pair f h) * fourierCoeff ψ pair g h := by
  calc ((Fintype.card G : ℂ)⁻¹ * ∑ m : G, (f m : ℂ) * (g m : ℂ))
      = (Fintype.card G : ℂ)⁻¹ *
          ∑ m : G, (f m : ℂ) * ∑ h : G, fourierCoeff ψ pair g h * ψ (pair h m) := by
          congr 1
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [fourier_inversion ψ pair haddL hcomm horth g m]
    _ = ∑ h : G, fourierCoeff ψ pair g h *
          ((Fintype.card G : ℂ)⁻¹ * ∑ m : G, (f m : ℂ) * ψ (pair h m)) := by
          rw [Finset.mul_sum]
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          congr 1; funext h
          congr 1; funext m
          ring
    _ = ∑ h : G, star (fourierCoeff ψ pair f h) * fourierCoeff ψ pair g h := by
          refine Finset.sum_congr rfl fun h _ ↦ ?_
          have hstar : star (fourierCoeff ψ pair f h) =
              (Fintype.card G : ℂ)⁻¹ * ∑ m : G, (f m : ℂ) * ψ (pair h m) := by
            simp only [fourierCoeff, star_mul, star_inv₀, Complex.star_def, Complex.conj_natCast,
              map_sum, map_mul, Complex.conj_ofReal, starRingEnd_self_apply]
            rw [mul_comm]
          rw [hstar, mul_comm]

private lemma fourierCoeff_zero {G F : Type*} [AddCommGroup G] [Fintype G] [Field F]
    (ψ : AddChar F ℂ) (pair : G → G → F)
    (haddL : ∀ x y z, pair (x + y) z = pair x z + pair y z) (f : G → ℝ) :
    fourierCoeff ψ pair f 0 = (((Fintype.card G : ℝ)⁻¹ * ∑ m : G, f m : ℝ) : ℂ) := by
  simp only [fourierCoeff, pair_zero_left pair haddL, ψ.map_zero_eq_one, star_one, mul_one]
  push_cast
  rfl

private lemma variance_generalSingleUpload_fst {G F : Type*}
    [AddCommGroup G] [Fintype G] [DecidableEq G] [Field F] [Finite F]
    (ψ : AddChar F ℂ) (pair : G → G → F)
    (haddL : ∀ x y z, pair (x + y) z = pair x z + pair y z)
    (hcomm : ∀ x y, pair x y = pair y x)
    (horth : ∀ h : G, ∑ m : G, ψ (pair h m) = if h = 0 then (Fintype.card G : ℂ) else 0)
    (pR : PMF G) (f : G → ℝ) :
    @ProbabilityTheory.variance (G × G) ⊤ (fun ω ↦ f ω.1)
        (@PMF.toMeasure (G × G) ⊤ (generalSingleUploadPMF (PMF.uniformFintype G) pR)) =
      ∑ h ∈ Finset.univ.filter (· ≠ 0), ‖fourierCoeff ψ pair f h‖ ^ 2 := by
  rw [variance_pmf_top]
  have h1 : (∑ ω : G × G, (generalSingleUploadPMF (PMF.uniformFintype G) pR ω).toReal *
      f ω.1 ^ 2) = (Fintype.card G : ℝ)⁻¹ * ∑ a : G, f a * f a := by
    simp_rw [sq]
    exact sum_toReal_generalSingleUpload_fst pR (fun a ↦ f a * f a)
  have h2 : (∑ ω : G × G, (generalSingleUploadPMF (PMF.uniformFintype G) pR ω).toReal *
      f ω.1) = (Fintype.card G : ℝ)⁻¹ * ∑ a : G, f a :=
    sum_toReal_generalSingleUpload_fst pR f
  rw [h1, h2]
  apply Complex.ofReal_inj.mp
  rw [Complex.ofReal_sub, Complex.ofReal_pow, ← fourierCoeff_zero ψ pair haddL f]
  have hpl : (((Fintype.card G : ℝ)⁻¹ * ∑ a : G, f a * f a : ℝ) : ℂ) =
      ∑ h : G, star (fourierCoeff ψ pair f h) * fourierCoeff ψ pair f h := by
    push_cast
    exact plancherel ψ pair haddL hcomm horth f f
  rw [hpl]
  have hterm : ∀ h : G, star (fourierCoeff ψ pair f h) * fourierCoeff ψ pair f h =
      (‖fourierCoeff ψ pair f h‖ ^ 2 : ℂ) := fun h ↦ by
    rw [Complex.star_def, Complex.conj_mul']
  simp_rw [hterm]
  have hzero : (fourierCoeff ψ pair f 0) ^ 2 = (‖fourierCoeff ψ pair f 0‖ ^ 2 : ℂ) := by
    have hsq : (((|((Fintype.card G : ℝ)⁻¹ * ∑ m : G, f m)| : ℝ) : ℂ)) ^ 2 =
        ((((Fintype.card G : ℝ)⁻¹ * ∑ m : G, f m) : ℝ) : ℂ) ^ 2 := by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, sq_abs]
    rw [fourierCoeff_zero ψ pair haddL f, Complex.norm_real, Real.norm_eq_abs, hsq]
  rw [hzero, ← Finset.add_sum_erase Finset.univ (fun h : G ↦ (‖fourierCoeff ψ pair f h‖ ^ 2 : ℂ))
    (Finset.mem_univ 0), add_sub_cancel_left]
  have herase : Finset.univ.erase (0 : G) = Finset.univ.filter (· ≠ 0) := by
    ext h
    simp
  rw [herase]
  push_cast
  rfl

private lemma variance_generalSingleUpload_snd {G F : Type*}
    [AddCommGroup G] [Fintype G] [DecidableEq G] [Field F] [Finite F]
    (ψ : AddChar F ℂ) (pair : G → G → F)
    (haddL : ∀ x y z, pair (x + y) z = pair x z + pair y z)
    (hcomm : ∀ x y, pair x y = pair y x)
    (horth : ∀ h : G, ∑ m : G, ψ (pair h m) = if h = 0 then (Fintype.card G : ℂ) else 0)
    (pR : PMF G) (g : G → ℝ) :
    @ProbabilityTheory.variance (G × G) ⊤ (fun ω ↦ g ω.2)
        (@PMF.toMeasure (G × G) ⊤ (generalSingleUploadPMF (PMF.uniformFintype G) pR)) =
      ∑ h ∈ Finset.univ.filter (· ≠ 0), ‖fourierCoeff ψ pair g h‖ ^ 2 := by
  rw [variance_pmf_top]
  have h1 : (∑ ω : G × G, (generalSingleUploadPMF (PMF.uniformFintype G) pR ω).toReal *
      g ω.2 ^ 2) = (Fintype.card G : ℝ)⁻¹ * ∑ a : G, g a * g a := by
    simp_rw [sq]
    exact sum_toReal_generalSingleUpload_snd pR (fun a ↦ g a * g a)
  have h2 : (∑ ω : G × G, (generalSingleUploadPMF (PMF.uniformFintype G) pR ω).toReal *
      g ω.2) = (Fintype.card G : ℝ)⁻¹ * ∑ a : G, g a :=
    sum_toReal_generalSingleUpload_snd pR g
  rw [h1, h2]
  apply Complex.ofReal_inj.mp
  rw [Complex.ofReal_sub, Complex.ofReal_pow, ← fourierCoeff_zero ψ pair haddL g]
  have hpl : (((Fintype.card G : ℝ)⁻¹ * ∑ a : G, g a * g a : ℝ) : ℂ) =
      ∑ h : G, star (fourierCoeff ψ pair g h) * fourierCoeff ψ pair g h := by
    push_cast
    exact plancherel ψ pair haddL hcomm horth g g
  rw [hpl]
  have hterm : ∀ h : G, star (fourierCoeff ψ pair g h) * fourierCoeff ψ pair g h =
      (‖fourierCoeff ψ pair g h‖ ^ 2 : ℂ) := fun h ↦ by
    rw [Complex.star_def, Complex.conj_mul']
  simp_rw [hterm]
  have hzero : (fourierCoeff ψ pair g 0) ^ 2 = (‖fourierCoeff ψ pair g 0‖ ^ 2 : ℂ) := by
    have hsq : (((|((Fintype.card G : ℝ)⁻¹ * ∑ m : G, g m)| : ℝ) : ℂ)) ^ 2 =
        ((((Fintype.card G : ℝ)⁻¹ * ∑ m : G, g m) : ℝ) : ℂ) ^ 2 := by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, sq_abs]
    rw [fourierCoeff_zero ψ pair haddL g, Complex.norm_real, Real.norm_eq_abs, hsq]
  rw [hzero, ← Finset.add_sum_erase Finset.univ (fun h : G ↦ (‖fourierCoeff ψ pair g h‖ ^ 2 : ℂ))
    (Finset.mem_univ 0), add_sub_cancel_left]
  have herase : Finset.univ.erase (0 : G) = Finset.univ.filter (· ≠ 0) := by
    ext h
    simp
  rw [herase]
  push_cast
  rfl

private lemma covariance_generalSingleUpload {G F : Type*}
    [AddCommGroup G] [Fintype G] [DecidableEq G] [Field F] [Finite F]
    (ψ : AddChar F ℂ) (pair : G → G → F)
    (haddL : ∀ x y z, pair (x + y) z = pair x z + pair y z)
    (haddR : ∀ x y z, pair x (y + z) = pair x y + pair x z)
    (hcomm : ∀ x y, pair x y = pair y x)
    (horth : ∀ h : G, ∑ m : G, ψ (pair h m) = if h = 0 then (Fintype.card G : ℂ) else 0)
    (pR : PMF G) (f g : G → ℝ) :
    (@ProbabilityTheory.covariance (G × G) ⊤ (fun ω ↦ f ω.1) (fun ω ↦ g ω.2)
        (@PMF.toMeasure (G × G) ⊤ (generalSingleUploadPMF (PMF.uniformFintype G) pR)) : ℂ) =
      ∑ h ∈ Finset.univ.filter (· ≠ 0),
        star (fourierCoeff ψ pair f h) * fourierCoeff ψ pair g h *
          ∑ r : G, (pR r).toReal • ψ (pair h r) := by
  rw [covariance_pmf_top, sum_toReal_generalSingleUpload pR (fun ω ↦ f ω.1 * g ω.2),
    sum_toReal_generalSingleUpload_fst pR f, sum_toReal_generalSingleUpload_snd pR g]
  rw [Complex.ofReal_sub, Complex.ofReal_mul, ← fourierCoeff_zero ψ pair haddL f,
    ← fourierCoeff_zero ψ pair haddL g]
  have hshift : ∀ r : G, ∀ h : G,
      fourierCoeff ψ pair (fun a ↦ g (a + r)) h = ψ (pair h r) * fourierCoeff ψ pair g h :=
    fun r h ↦ by
      simp only [fourierCoeff]
      have hsum : (∑ m : G, (g (m + r) : ℂ) * star (ψ (pair h m))) =
          ψ (pair h r) * ∑ m' : G, (g m' : ℂ) * star (ψ (pair h m')) := by
        rw [Finset.mul_sum]
        refine Fintype.sum_equiv (Equiv.addRight r) _ _ fun m ↦ ?_
        change (g (m + r) : ℂ) * (starRingEnd ℂ) (ψ (pair h m)) =
          ψ (pair h r) * ((g (m + r) : ℂ) * (starRingEnd ℂ) (ψ (pair h (m + r))))
        have hstar : (starRingEnd ℂ) (ψ (pair h m)) =
            ψ (pair h r) * (starRingEnd ℂ) (ψ (pair h (m + r))) := by
          have harg : (-m : G) = r + -(m + r) := by abel
          rw [← AddChar.map_neg_eq_conj, ← AddChar.map_neg_eq_conj,
            ← pair_neg_right pair haddR, ← pair_neg_right pair haddR, harg, haddR,
            ψ.map_add_eq_mul]
        rw [hstar]
        ring
      rw [hsum]
      ring
  have hfirst : (((∑ r : G, (pR r).toReal *
      ((Fintype.card G : ℝ)⁻¹ * ∑ a : G, f a * g (a + r))) : ℝ) : ℂ) =
      ∑ h : G, star (fourierCoeff ψ pair f h) * fourierCoeff ψ pair g h *
        ∑ r : G, (pR r).toReal • ψ (pair h r) := by
    push_cast
    have hterm : ∀ r : G, ((pR r).toReal : ℂ) *
        ((Fintype.card G : ℂ)⁻¹ * ∑ a : G, (f a : ℂ) * (g (a + r) : ℂ)) =
        ∑ h : G, star (fourierCoeff ψ pair f h) * fourierCoeff ψ pair g h *
          ((pR r).toReal • ψ (pair h r)) := fun r ↦ by
      rw [plancherel ψ pair haddL hcomm horth f (fun a ↦ g (a + r)), Finset.mul_sum]
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      rw [hshift r h, Complex.real_smul]
      ring
    simp_rw [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [← Finset.mul_sum]
  rw [hfirst]
  have hzero : star (fourierCoeff ψ pair f 0) * fourierCoeff ψ pair g 0 *
      (∑ r : G, (pR r).toReal • ψ (pair 0 r)) =
      fourierCoeff ψ pair f 0 * fourierCoeff ψ pair g 0 := by
    have hstar0 : star (fourierCoeff ψ pair f 0) = fourierCoeff ψ pair f 0 := by
      rw [fourierCoeff_zero ψ pair haddL f, Complex.star_def, Complex.conj_ofReal]
    have hsum1 : (∑ r : G, (pR r).toReal • ψ (pair 0 r)) = 1 := by
      simp only [pair_zero_left pair haddL, ψ.map_zero_eq_one, Complex.real_smul, mul_one]
      exact_mod_cast sum_toReal_pmf pR
    rw [hstar0, hsum1, mul_one]
  rw [← Finset.add_sum_erase Finset.univ
    (fun h : G ↦ star (fourierCoeff ψ pair f h) * fourierCoeff ψ pair g h *
      ∑ r : G, (pR r).toReal • ψ (pair h r))
    (Finset.mem_univ 0), hzero, add_sub_cancel_left]
  have herase : Finset.univ.erase (0 : G) = Finset.univ.filter (· ≠ 0) := by
    ext h
    simp
  rw [herase]

private lemma norm_sum_toReal_smul_psi_le_one {G F : Type*} [Fintype G] [Field F] [Finite F]
    (ψ : AddChar F ℂ) (pair : G → G → F) (pR : PMF G) (h : G) :
    ‖∑ r : G, (pR r).toReal • ψ (pair h r)‖ ≤ 1 := by
  calc ‖∑ r : G, (pR r).toReal • ψ (pair h r)‖
      ≤ ∑ r : G, ‖(pR r).toReal • ψ (pair h r)‖ := norm_sum_le _ _
    _ = ∑ r : G, (pR r).toReal := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Complex.real_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            AddChar.norm_apply, abs_of_nonneg ENNReal.toReal_nonneg, mul_one]
    _ = 1 := sum_toReal_pmf pR

private lemma maxCorr_generalSingleUpload_eq_sup_norm {G F : Type*}
    [AddCommGroup G] [Fintype G] [DecidableEq G] [Field F] [Finite F]
    (ψ : AddChar F ℂ) (pair : G → G → F)
    (haddL : ∀ x y z, pair (x + y) z = pair x z + pair y z)
    (haddR : ∀ x y z, pair x (y + z) = pair x y + pair x z)
    (hcomm : ∀ x y, pair x y = pair y x)
    (horth : ∀ h : G, ∑ m : G, ψ (pair h m) = if h = 0 then (Fintype.card G : ℂ) else 0)
    (pR : PMF G) :
    maxCorr (generalSingleUploadPMF (PMF.uniformFintype G) pR) =
      sSup {x : ℝ | ∃ h : G, h ≠ 0 ∧ x = ‖∑ r : G, (pR r).toReal • ψ (pair h r)‖} := by
  let μ := @PMF.toMeasure (G × G) ⊤ (generalSingleUploadPMF (PMF.uniformFintype G) pR)
  let charExp : G → ℂ := fun h ↦ ∑ r : G, (pR r).toReal • ψ (pair h r)
  let S : Set ℝ := {x : ℝ | ∃ h : G, h ≠ 0 ∧ x = ‖charExp h‖}
  have hSbdd : BddAbove S := by
    refine ⟨1, fun x hx ↦ ?_⟩
    rcases hx with ⟨h, _, rfl⟩
    exact norm_sum_toReal_smul_psi_le_one ψ pair pR h
  have hSnonneg : 0 ≤ sSup S := by
    refine Real.sSup_nonneg fun x hx ↦ ?_
    rcases hx with ⟨_, _, rfl⟩
    exact norm_nonneg _
  apply le_antisymm
  · rw [maxCorr_def]
    refine Real.sSup_le (fun r hr ↦ ?_) hSnonneg
    rcases hr with ⟨f, g, hVf, hVg, rfl⟩
    rw [ProbabilityTheory.pearsonCorr_def, abs_div,
      abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
    have hcov_le : |@ProbabilityTheory.covariance (G × G) ⊤ (fun ω ↦ f ω.1) (fun ω ↦ g ω.2) μ| ≤
        sSup S * (√(@ProbabilityTheory.variance (G × G) ⊤ (fun ω ↦ f ω.1) μ) *
          √(@ProbabilityTheory.variance (G × G) ⊤ (fun ω ↦ g ω.2) μ)) := by
      have hcov_eq := covariance_generalSingleUpload ψ pair haddL haddR hcomm horth pR f g
      have habs : |@ProbabilityTheory.covariance (G × G) ⊤ (fun ω ↦ f ω.1) (fun ω ↦ g ω.2) μ| =
          ‖∑ h ∈ Finset.univ.filter (· ≠ 0),
            star (fourierCoeff ψ pair f h) * fourierCoeff ψ pair g h * charExp h‖ := by
        rw [← hcov_eq, Complex.norm_real, Real.norm_eq_abs]
      rw [habs]
      have htri : ‖∑ h ∈ Finset.univ.filter (· ≠ 0),
          star (fourierCoeff ψ pair f h) * fourierCoeff ψ pair g h * charExp h‖ ≤
          sSup S * ∑ h ∈ Finset.univ.filter (· ≠ 0),
            ‖fourierCoeff ψ pair f h‖ * ‖fourierCoeff ψ pair g h‖ := by
        calc ‖∑ h ∈ Finset.univ.filter (· ≠ 0),
              star (fourierCoeff ψ pair f h) * fourierCoeff ψ pair g h * charExp h‖
            ≤ ∑ h ∈ Finset.univ.filter (· ≠ 0),
                ‖star (fourierCoeff ψ pair f h) * fourierCoeff ψ pair g h * charExp h‖ :=
              norm_sum_le _ _
          _ ≤ ∑ h ∈ Finset.univ.filter (· ≠ 0),
                sSup S * (‖fourierCoeff ψ pair f h‖ * ‖fourierCoeff ψ pair g h‖) := by
              refine Finset.sum_le_sum fun h hh ↦ ?_
              have hh0 : h ≠ 0 := (Finset.mem_filter.mp hh).2
              have hleS : ‖charExp h‖ ≤ sSup S := le_csSup hSbdd ⟨h, hh0, rfl⟩
              rw [norm_mul, norm_mul, norm_star]
              calc ‖fourierCoeff ψ pair f h‖ * ‖fourierCoeff ψ pair g h‖ * ‖charExp h‖
                  ≤ ‖fourierCoeff ψ pair f h‖ * ‖fourierCoeff ψ pair g h‖ * sSup S := by
                    exact mul_le_mul_of_nonneg_left hleS (by positivity)
                _ = sSup S * (‖fourierCoeff ψ pair f h‖ * ‖fourierCoeff ψ pair g h‖) := by ring
          _ = sSup S * ∑ h ∈ Finset.univ.filter (· ≠ 0),
                ‖fourierCoeff ψ pair f h‖ * ‖fourierCoeff ψ pair g h‖ := by
              rw [← Finset.mul_sum]
      refine htri.trans (mul_le_mul_of_nonneg_left ?_ hSnonneg)
      rw [variance_generalSingleUpload_fst ψ pair haddL hcomm horth pR f,
        variance_generalSingleUpload_snd ψ pair haddL hcomm horth pR g,
        ← Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      exact Real.le_sqrt_of_sq_le (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)
    have hden_pos : 0 < √(@ProbabilityTheory.variance (G × G) ⊤ (fun ω ↦ f ω.1) μ) *
        √(@ProbabilityTheory.variance (G × G) ⊤ (fun ω ↦ g ω.2) μ) :=
      mul_pos (Real.sqrt_pos.mpr hVf) (Real.sqrt_pos.mpr hVg)
    exact (div_le_iff₀ hden_pos).mpr hcov_le
  · refine Real.sSup_le (fun x hx ↦ ?_) (maxCorr_nonneg _)
    rcases hx with ⟨h, hh0, rfl⟩
    let ζ : ℂ := if charExp h = 0 then 1 else charExp h / (‖charExp h‖ : ℂ)
    have hζ_norm : ‖ζ‖ = 1 := by
      by_cases hc : charExp h = 0
      · simp [ζ, hc]
      · simp [ζ, hc]
    have hζ_mul : star ζ * charExp h = (‖charExp h‖ : ℂ) := by
      by_cases hc : charExp h = 0
      · simp [ζ, hc]
      · simp only [ζ, hc, ↓reduceIte, Complex.star_def, map_div₀, Complex.conj_ofReal]
        rw [div_mul_eq_mul_div, Complex.conj_mul']
        have hn : (‖charExp h‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hc)
        field_simp [hn]
    have hchar_neg : charExp (-h) = star (charExp h) := by
      simp only [charExp, map_sum, Complex.star_def]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Complex.real_smul, Complex.real_smul, map_mul, Complex.conj_ofReal,
        ← AddChar.map_neg_eq_conj, ← pair_neg_left pair haddL]
    let f : G → ℝ := fun m ↦ (ψ (pair h m)).re
    let g : G → ℝ := fun m ↦ (star ζ * ψ (pair h m)).re
    have hf_hat : ∀ k : G, fourierCoeff ψ pair f k =
        (1 / 2 : ℂ) * ((if k = h then 1 else 0) + (if k = -h then 1 else 0)) := fun k ↦ by
      have hf_eq : ∀ m : G, (f m : ℂ) = (ψ (pair h m) + ψ (pair (-h) m)) / 2 := fun m ↦ by
        simp only [f, Complex.re_eq_add_conj]
        rw [← AddChar.map_neg_eq_conj, ← pair_neg_left pair haddL]
      simp_rw [fourierCoeff, hf_eq]
      calc (Fintype.card G : ℂ)⁻¹ *
            ∑ m : G, ((ψ (pair h m) + ψ (pair (-h) m)) / 2) * star (ψ (pair k m))
          = (1 / 2 : ℂ) * ((Fintype.card G : ℂ)⁻¹ *
              ((∑ m : G, star (ψ (pair k m)) * ψ (pair h m)) +
                (∑ m : G, star (ψ (pair k m)) * ψ (pair (-h) m)))) := by
              rw [← Finset.sum_add_distrib]
              simp_rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun m _ ↦ ?_
              ring
        _ = (1 / 2 : ℂ) * ((if k = h then 1 else 0) + (if k = -h then 1 else 0)) := by
              rw [sum_star_pair_mul ψ pair haddL horth k h,
                sum_star_pair_mul ψ pair haddL horth k (-h)]
              have hN : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
              have ht1 : (Fintype.card G : ℂ)⁻¹ *
                  (if k = h then (Fintype.card G : ℂ) else 0) = if k = h then 1 else 0 := by
                by_cases hk : k = h
                · simp [hk, hN]
                · simp [hk]
              have ht2 : (Fintype.card G : ℂ)⁻¹ *
                  (if k = -h then (Fintype.card G : ℂ) else 0) = if k = -h then 1 else 0 := by
                by_cases hk : k = -h
                · simp [hk, hN]
                · simp [hk]
              rw [mul_add, ht1, ht2]
    have hg_hat : ∀ k : G, fourierCoeff ψ pair g k =
        (1 / 2 : ℂ) * (star ζ * (if k = h then 1 else 0) +
          ζ * (if k = -h then 1 else 0)) := fun k ↦ by
      have hg_eq : ∀ m : G, (g m : ℂ) =
          (star ζ * ψ (pair h m) + ζ * ψ (pair (-h) m)) / 2 := fun m ↦ by
        simp only [g, Complex.re_eq_add_conj, map_mul, Complex.star_def, starRingEnd_self_apply]
        rw [← AddChar.map_neg_eq_conj, ← pair_neg_left pair haddL]
      simp only [fourierCoeff, hg_eq]
      calc (Fintype.card G : ℂ)⁻¹ *
            ∑ m : G, ((star ζ * ψ (pair h m) + ζ * ψ (pair (-h) m)) / 2) *
              star (ψ (pair k m))
          = (1 / 2 : ℂ) * ((Fintype.card G : ℂ)⁻¹ *
              (star ζ * (∑ m : G, star (ψ (pair k m)) * ψ (pair h m)) +
                ζ * (∑ m : G, star (ψ (pair k m)) * ψ (pair (-h) m)))) := by
              simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun m _ ↦ ?_
              ring
        _ = (1 / 2 : ℂ) * (star ζ * (if k = h then 1 else 0) +
              ζ * (if k = -h then 1 else 0)) := by
              rw [sum_star_pair_mul ψ pair haddL horth k h,
                sum_star_pair_mul ψ pair haddL horth k (-h)]
              have hN : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
              have ht1 : (Fintype.card G : ℂ)⁻¹ *
                  (star ζ * if k = h then (Fintype.card G : ℂ) else 0) =
                  star ζ * if k = h then 1 else 0 := by
                by_cases hk : k = h
                · simp only [hk, ↓reduceIte, mul_one]
                  rw [← mul_assoc, mul_comm _ (star ζ), mul_assoc, inv_mul_cancel₀ hN, mul_one]
                · simp [hk]
              have ht2 : (Fintype.card G : ℂ)⁻¹ *
                  (ζ * if k = -h then (Fintype.card G : ℂ) else 0) =
                  ζ * if k = -h then 1 else 0 := by
                by_cases hk : k = -h
                · simp only [hk, ↓reduceIte, mul_one]
                  rw [← mul_assoc, mul_comm _ ζ, mul_assoc, inv_mul_cancel₀ hN, mul_one]
                · simp [hk]
              rw [mul_add, ht1, ht2]
    have hcorr_eq : |@ProbabilityTheory.pearsonCorr (G × G) ⊤ (fun ω ↦ f ω.1) (fun ω ↦ g ω.2) μ| =
        ‖charExp h‖ := by
      let Snz := Finset.univ.filter (· ≠ (0 : G))
      have hhSnz : h ∈ Snz := Finset.mem_filter.mpr ⟨Finset.mem_univ h, hh0⟩
      by_cases hneg : h = -h
      · have him_char : (charExp h).im = 0 := by
          rw [← Complex.conj_eq_iff_im, ← Complex.star_def, ← hchar_neg, ← hneg]
        have him_ζ : ζ.im = 0 := by
          by_cases hc : charExp h = 0
          · simp [ζ, hc]
          · simp [ζ, hc, Complex.div_ofReal_im, him_char]
        have hre_sq : ζ.re ^ 2 = 1 := by
          have h1 : ‖ζ‖ ^ 2 = 1 := by rw [hζ_norm, one_pow]
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, him_ζ, mul_zero, add_zero, ← sq]
            at h1
          exact h1
        have hstar_ζ : star ζ = (ζ.re : ℂ) := by
          apply Complex.ext <;> simp [him_ζ]
        have hVf1 : @ProbabilityTheory.variance (G × G) ⊤ (fun ω ↦ f ω.1) μ = 1 := by
          rw [variance_generalSingleUpload_fst ψ pair haddL hcomm horth pR f]
          rw [← Finset.add_sum_erase Snz _ hhSnz]
          have hrest : ∑ k ∈ Snz.erase h, ‖fourierCoeff ψ pair f k‖ ^ 2 = 0 := by
            refine Finset.sum_eq_zero fun k hk ↦ ?_
            have hkh : k ≠ h := (Finset.mem_erase.mp hk).1
            have hknh : k ≠ -h := by rwa [← hneg]
            simp [hf_hat k, hkh, hknh]
          rw [hrest, add_zero, hf_hat h, ← hneg]
          norm_num
        have hVg1 : @ProbabilityTheory.variance (G × G) ⊤ (fun ω ↦ g ω.2) μ = 1 := by
          rw [variance_generalSingleUpload_snd ψ pair haddL hcomm horth pR g]
          rw [← Finset.add_sum_erase Snz _ hhSnz]
          have hrest : ∑ k ∈ Snz.erase h, ‖fourierCoeff ψ pair g k‖ ^ 2 = 0 := by
            refine Finset.sum_eq_zero fun k hk ↦ ?_
            have hkh : k ≠ h := (Finset.mem_erase.mp hk).1
            have hknh : k ≠ -h := by rwa [← hneg]
            simp [hg_hat k, hkh, hknh]
          rw [hrest, add_zero, hg_hat h, ← hneg]
          simp only [↓reduceIte, mul_one]
          have hsum_ζ : (1 / 2 : ℂ) * (star ζ + ζ) = (ζ.re : ℂ) := by
            rw [Complex.re_eq_add_conj, Complex.star_def]
            ring
          rw [hsum_ζ, Complex.norm_real, Real.norm_eq_abs, sq_abs, hre_sq]
        have hcov1 : @ProbabilityTheory.covariance (G × G) ⊤ (fun ω ↦ f ω.1) (fun ω ↦ g ω.2) μ =
            ‖charExp h‖ := by
          apply Complex.ofReal_inj.mp
          rw [covariance_generalSingleUpload ψ pair haddL haddR hcomm horth pR f g]
          rw [← Finset.add_sum_erase Snz _ hhSnz]
          have hrest : ∑ k ∈ Snz.erase h,
              star (fourierCoeff ψ pair f k) * fourierCoeff ψ pair g k * charExp k = 0 := by
            refine Finset.sum_eq_zero fun k hk ↦ ?_
            have hkh : k ≠ h := (Finset.mem_erase.mp hk).1
            have hknh : k ≠ -h := by rwa [← hneg]
            simp [hf_hat k, hkh, hknh]
          rw [hrest, add_zero, hf_hat h, hg_hat h, ← hneg]
          simp only [↓reduceIte, mul_one]
          have hf1 : (1 / 2 : ℂ) * ((1 : ℂ) + 1) = 1 := by norm_num
          have hg1 : (1 / 2 : ℂ) * (star ζ + ζ) = star ζ := by
            have hζ_real : ζ = (ζ.re : ℂ) := by apply Complex.ext <;> simp [him_ζ]
            rw [hstar_ζ, hζ_real]
            simp only [Complex.ofReal_re]
            ring
          rw [hf1, hg1, star_one, one_mul, hζ_mul]
        rw [ProbabilityTheory.pearsonCorr_def, hcov1, hVf1, hVg1, Real.sqrt_one, mul_one, div_one,
          abs_of_nonneg (norm_nonneg _)]
      · have hnh0 : -h ≠ 0 := neg_ne_zero.mpr hh0
        have hnhSnz : -h ∈ Snz.erase h :=
          Finset.mem_erase.mpr ⟨Ne.symm hneg, Finset.mem_filter.mpr ⟨Finset.mem_univ (-h), hnh0⟩⟩
        have hVf2 : @ProbabilityTheory.variance (G × G) ⊤ (fun ω ↦ f ω.1) μ = 1 / 2 := by
          rw [variance_generalSingleUpload_fst ψ pair haddL hcomm horth pR f]
          rw [← Finset.add_sum_erase Snz _ hhSnz, ← Finset.add_sum_erase (Snz.erase h) _ hnhSnz]
          have hrest : ∑ k ∈ (Snz.erase h).erase (-h), ‖fourierCoeff ψ pair f k‖ ^ 2 = 0 := by
            refine Finset.sum_eq_zero fun k hk ↦ ?_
            have hknh : k ≠ -h := (Finset.mem_erase.mp hk).1
            have hkh : k ≠ h := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
            simp [hf_hat k, hkh, hknh]
          rw [hrest, add_zero, hf_hat h, hf_hat (-h), ite_eq_left rfl, ite_eq_right hneg,
            ite_eq_right (Ne.symm hneg), ite_eq_left rfl]
          norm_num
        have hVg2 : @ProbabilityTheory.variance (G × G) ⊤ (fun ω ↦ g ω.2) μ = 1 / 2 := by
          rw [variance_generalSingleUpload_snd ψ pair haddL hcomm horth pR g]
          rw [← Finset.add_sum_erase Snz _ hhSnz, ← Finset.add_sum_erase (Snz.erase h) _ hnhSnz]
          have hrest : ∑ k ∈ (Snz.erase h).erase (-h), ‖fourierCoeff ψ pair g k‖ ^ 2 = 0 := by
            refine Finset.sum_eq_zero fun k hk ↦ ?_
            have hknh : k ≠ -h := (Finset.mem_erase.mp hk).1
            have hkh : k ≠ h := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
            simp [hg_hat k, hkh, hknh]
          rw [hrest, add_zero, hg_hat h, hg_hat (-h), ite_eq_left rfl, ite_eq_right hneg,
            ite_eq_right (Ne.symm hneg), ite_eq_left rfl]
          simp only [mul_one, mul_zero, add_zero, zero_add, norm_mul, norm_star, hζ_norm]
          norm_num
        have hcov2 : @ProbabilityTheory.covariance (G × G) ⊤ (fun ω ↦ f ω.1) (fun ω ↦ g ω.2) μ =
            (1 / 2 : ℝ) * ‖charExp h‖ := by
          apply Complex.ofReal_inj.mp
          rw [covariance_generalSingleUpload ψ pair haddL haddR hcomm horth pR f g]
          rw [← Finset.add_sum_erase Snz _ hhSnz, ← Finset.add_sum_erase (Snz.erase h) _ hnhSnz]
          have hrest : ∑ k ∈ (Snz.erase h).erase (-h),
              star (fourierCoeff ψ pair f k) * fourierCoeff ψ pair g k * charExp k = 0 := by
            refine Finset.sum_eq_zero fun k hk ↦ ?_
            have hknh : k ≠ -h := (Finset.mem_erase.mp hk).1
            have hkh : k ≠ h := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
            simp [hf_hat k, hkh, hknh]
          rw [hrest, add_zero, hf_hat h, hg_hat h, hf_hat (-h), hg_hat (-h),
            ite_eq_left rfl, ite_eq_right hneg, ite_eq_right (Ne.symm hneg), ite_eq_left rfl]
          have hconj_mul : ζ * charExp (-h) = (‖charExp h‖ : ℂ) := by
            rw [hchar_neg, mul_comm]
            have h1 := congrArg star hζ_mul
            simpa [star_mul] using h1
          calc (star ((1 / 2 : ℂ) * (1 + 0)) * ((1 / 2 : ℂ) * (star ζ * 1 + ζ * 0)) * charExp h +
                star ((1 / 2 : ℂ) * (0 + 1)) * ((1 / 2 : ℂ) * (star ζ * 0 + ζ * 1)) *
                  charExp (-h))
              = (1 / 4 : ℂ) * (star ζ * charExp h + ζ * charExp (-h)) := by
                  have hhalf : star (1 / 2 : ℂ) = 1 / 2 := by simp
                  rw [add_zero, zero_add, mul_one, mul_one, mul_zero, mul_zero, add_zero,
                    zero_add, hhalf]
                  ring
            _ = (1 / 4 : ℂ) * ((‖charExp h‖ : ℂ) + (‖charExp h‖ : ℂ)) := by
                  rw [hζ_mul, hconj_mul]
            _ = (((1 / 2 : ℝ) * ‖charExp h‖ : ℝ) : ℂ) := by
                  push_cast
                  ring
        have hsqrt : √(1 / 2 : ℝ) * √(1 / 2 : ℝ) = 1 / 2 :=
          Real.mul_self_sqrt (by norm_num)
        rw [ProbabilityTheory.pearsonCorr_def, hcov2, hVf2, hVg2, hsqrt,
          mul_div_cancel_left₀ _ (by norm_num), abs_of_nonneg (norm_nonneg _)]
    rw [← hcorr_eq]
    exact abs_pearsonCorr_le_maxCorr (generalSingleUploadPMF (PMF.uniformFintype G) pR) f g

end GroupFourier

/-! ### Section 2: Matrix Spectral Formula and Full-View Invariance -/

section MatrixSpectral

private def matPair (n : ℕ) (F : Type*) [Field F] (H M : Matrix (Fin n) (Fin n) F) : F :=
  ∑ i, ∑ j, H i j * M i j

private lemma matPair_add_left {n : ℕ} {F : Type*} [Field F]
    (H₁ H₂ M : Matrix (Fin n) (Fin n) F) :
    matPair n F (H₁ + H₂) M = matPair n F H₁ M + matPair n F H₂ M := by
  simp only [matPair, Matrix.add_apply, add_mul, Finset.sum_add_distrib]

private lemma matPair_add_right {n : ℕ} {F : Type*} [Field F]
    (H M₁ M₂ : Matrix (Fin n) (Fin n) F) :
    matPair n F H (M₁ + M₂) = matPair n F H M₁ + matPair n F H M₂ := by
  simp only [matPair, Matrix.add_apply, mul_add, Finset.sum_add_distrib]

private lemma matPair_comm {n : ℕ} {F : Type*} [Field F]
    (H M : Matrix (Fin n) (Fin n) F) :
    matPair n F H M = matPair n F M H := by
  simp only [matPair, mul_comm]

private lemma sum_psi_matPair {n : ℕ} {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) (H : Matrix (Fin n) (Fin n) F) :
    ∑ M : Matrix (Fin n) (Fin n) F, ψ (matPair n F H M) =
      if H = 0 then (Fintype.card (Matrix (Fin n) (Fin n) F) : ℂ) else 0 := by
  have h := sum_matAddChar_eq_ite ψ hψ H
  have hcard : (Fintype.card (Matrix (Fin n) (Fin n) F) : ℂ) =
      (Fintype.card F : ℂ) ^ (n * n) := by
    have hc : Fintype.card (Matrix (Fin n) (Fin n) F) = Fintype.card F ^ (n * n) := by
      change Fintype.card (Fin n → Fin n → F) = _
      rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, ← pow_mul]
    rw [hc, Nat.cast_pow]
  change (∑ M : Matrix (Fin n) (Fin n) F, matAddChar ψ H M) = _
  rw [h]
  by_cases hH : H = 0
  · simp [hH, hcard]
  · simp [hH]

/-- **Fourier spectral characterization of single-upload maximal correlation**: for uniform input
$A \in F^{n \times n}$ and independent additive mask $R \sim p_R$,
$\rho_{\mathrm{m}}(A; A + R) = \sup_{H \neq 0} \bigl\|\mathbb{E}_R[\chi_H(R)]\bigr\|$. -/
theorem maxCorr_singleUpload_eq_sup_norm {n : ℕ} {F : Type*} [Field F] [Fintype F]
    (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) (pR : PMF (Matrix (Fin n) (Fin n) F)) :
    maxCorr (singleUploadJointPMF (PMF.uniformFintype (Matrix (Fin n) (Fin n) F)) pR) =
      sSup {r : ℝ | ∃ H : Matrix (Fin n) (Fin n) F, H ≠ 0 ∧
        r = ‖∑ M, (pR M).toReal • matAddChar ψ H M‖} := by
  classical
  have hgen : generalSingleUploadPMF (PMF.uniformFintype (Matrix (Fin n) (Fin n) F)) pR =
      singleUploadJointPMF (PMF.uniformFintype (Matrix (Fin n) (Fin n) F)) pR := rfl
  rw [← hgen]
  exact maxCorr_generalSingleUpload_eq_sup_norm ψ (matPair n F)
    matPair_add_left matPair_add_right matPair_comm (sum_psi_matPair ψ hψ) pR

private noncomputable def prodMaskPMF {α β : Type*} (p : PMF α) (q : PMF β) : PMF (α × β) :=
  p.bind fun a ↦ q.map fun b ↦ (a, b)

private lemma prodMaskPMF_apply {α β : Type*} (p : PMF α) (q : PMF β) (a : α) (b : β) :
    prodMaskPMF p q (a, b) = p a * q b := by
  classical
  rw [prodMaskPMF, PMF.bind_apply, tsum_eq_single a]
  · rw [PMF.map_apply (fun b' ↦ (a, b')), tsum_eq_single b]
    · simp
    · intro b' hb'
      have hne : (a, b) ≠ (a, b') := fun h ↦ hb' (Prod.mk.inj h).2.symm
      simp [hne]
  · intro a' ha'
    rw [PMF.map_apply (fun b' ↦ (a', b')), mul_eq_zero]
    right
    refine (tsum_congr fun b' ↦ ?_).trans tsum_zero
    have hne : (a, b) ≠ (a', b') := fun h ↦ ha' (Prod.mk.inj h).1.symm
    simp [hne]

private lemma pairUploadJointPMF_eq_generalSingleUpload {n : ℕ} {F : Type*} [Field F]
    (pAB : PMF (Matrix (Fin n) (Fin n) F × Matrix (Fin n) (Fin n) F))
    (pR pS : PMF (Matrix (Fin n) (Fin n) F)) :
    pairUploadJointPMF pAB pR pS = generalSingleUploadPMF pAB (prodMaskPMF pR pS) := by
  ext ⟨⟨a, b⟩, ⟨x, y⟩⟩
  rw [pairUploadJointPMF_apply, generalSingleUploadPMF_apply]
  change pAB (a, b) * pR (x - a) * pS (y - b) = pAB (a, b) * prodMaskPMF pR pS (x - a, y - b)
  rw [prodMaskPMF_apply, mul_assoc]

private lemma maxCorr_pairFullView_eq_pairUpload {n : ℕ} {F : Type*} [Field F] [Finite F]
    (pAB : PMF (Matrix (Fin n) (Fin n) F × Matrix (Fin n) (Fin n) F))
    (pR pS : PMF (Matrix (Fin n) (Fin n) F)) :
    maxCorr (pairFullViewPMF pAB pR pS) = maxCorr (pairUploadJointPMF pAB pR pS) := by
  let := Fintype.ofFinite F
  let M := Matrix (Fin n) (Fin n) F
  let φ : (M × M) × (M × M) → (M × M) × (M × M × M) :=
    fun q ↦ (q.1, (q.2.1, q.2.2, q.2.1 * q.2.2))
  have hmap : pairFullViewPMF pAB pR pS = (pairUploadJointPMF pAB pR pS).map φ :=
    pairFullViewPMF_def pAB pR pS
  have hint_congr : ∀ u : (M × M) × (M × M × M) → ℝ,
      ∑ z, (pairFullViewPMF pAB pR pS z).toReal * u z =
        ∑ q, (pairUploadJointPMF pAB pR pS q).toReal * u (φ q) := fun u ↦ by
    rw [hmap]
    exact sum_toReal_map_pmf (pairUploadJointPMF pAB pR pS) φ u
  have hstats : ∀ (f : M × M → ℝ) (g : M × M × M → ℝ),
      @ProbabilityTheory.variance ((M × M) × (M × M × M)) ⊤
          (fun ω ↦ f ω.1) (@PMF.toMeasure _ ⊤ (pairFullViewPMF pAB pR pS)) =
        @ProbabilityTheory.variance ((M × M) × (M × M)) ⊤
          (fun ω ↦ f ω.1) (@PMF.toMeasure _ ⊤ (pairUploadJointPMF pAB pR pS)) ∧
      @ProbabilityTheory.variance ((M × M) × (M × M × M)) ⊤
          (fun ω ↦ g ω.2) (@PMF.toMeasure _ ⊤ (pairFullViewPMF pAB pR pS)) =
        @ProbabilityTheory.variance ((M × M) × (M × M)) ⊤
          (fun ω ↦ g (ω.2.1, ω.2.2, ω.2.1 * ω.2.2))
          (@PMF.toMeasure _ ⊤ (pairUploadJointPMF pAB pR pS)) ∧
      @ProbabilityTheory.pearsonCorr ((M × M) × (M × M × M)) ⊤
          (fun ω ↦ f ω.1) (fun ω ↦ g ω.2) (@PMF.toMeasure _ ⊤ (pairFullViewPMF pAB pR pS)) =
        @ProbabilityTheory.pearsonCorr ((M × M) × (M × M)) ⊤
          (fun ω ↦ f ω.1) (fun ω ↦ g (ω.2.1, ω.2.2, ω.2.1 * ω.2.2))
          (@PMF.toMeasure _ ⊤ (pairUploadJointPMF pAB pR pS)) := fun f g ↦ by
    have hVf : @ProbabilityTheory.variance ((M × M) × (M × M × M)) ⊤
        (fun ω ↦ f ω.1) (@PMF.toMeasure _ ⊤ (pairFullViewPMF pAB pR pS)) =
        @ProbabilityTheory.variance ((M × M) × (M × M)) ⊤
          (fun ω ↦ f ω.1) (@PMF.toMeasure _ ⊤ (pairUploadJointPMF pAB pR pS)) := by
      rw [variance_pmf_top, variance_pmf_top, hint_congr (fun ω ↦ f ω.1 ^ 2),
        hint_congr (fun ω ↦ f ω.1)]
    have hVg : @ProbabilityTheory.variance ((M × M) × (M × M × M)) ⊤
        (fun ω ↦ g ω.2) (@PMF.toMeasure _ ⊤ (pairFullViewPMF pAB pR pS)) =
        @ProbabilityTheory.variance ((M × M) × (M × M)) ⊤
          (fun ω ↦ g (ω.2.1, ω.2.2, ω.2.1 * ω.2.2))
          (@PMF.toMeasure _ ⊤ (pairUploadJointPMF pAB pR pS)) := by
      rw [variance_pmf_top, variance_pmf_top, hint_congr (fun ω ↦ g ω.2 ^ 2),
        hint_congr (fun ω ↦ g ω.2)]
    have hcov : @ProbabilityTheory.covariance ((M × M) × (M × M × M)) ⊤
        (fun ω ↦ f ω.1) (fun ω ↦ g ω.2) (@PMF.toMeasure _ ⊤ (pairFullViewPMF pAB pR pS)) =
        @ProbabilityTheory.covariance ((M × M) × (M × M)) ⊤
          (fun ω ↦ f ω.1) (fun ω ↦ g (ω.2.1, ω.2.2, ω.2.1 * ω.2.2))
          (@PMF.toMeasure _ ⊤ (pairUploadJointPMF pAB pR pS)) := by
      rw [covariance_pmf_top, covariance_pmf_top, hint_congr (fun ω ↦ f ω.1 * g ω.2),
        hint_congr (fun ω ↦ f ω.1), hint_congr (fun ω ↦ g ω.2)]
    refine ⟨hVf, hVg, ?_⟩
    rw [ProbabilityTheory.pearsonCorr_def, ProbabilityTheory.pearsonCorr_def, hcov, hVf, hVg]
  apply le_antisymm
  · rw [maxCorr_def]
    refine Real.sSup_le (fun r hr ↦ ?_) (maxCorr_nonneg _)
    rcases hr with ⟨f, g, _, _, rfl⟩
    rw [(hstats f g).2.2]
    exact abs_pearsonCorr_le_maxCorr (pairUploadJointPMF pAB pR pS) f
      (fun xy ↦ g (xy.1, xy.2, xy.1 * xy.2))
  · rw [maxCorr_def]
    refine Real.sSup_le (fun r hr ↦ ?_) (maxCorr_nonneg _)
    rcases hr with ⟨f, g', _, _, rfl⟩
    let g : M × M × M → ℝ := fun xyz ↦ g' (xyz.1, xyz.2.1)
    have hcorr := (hstats f g).2.2
    change @ProbabilityTheory.pearsonCorr ((M × M) × (M × M × M)) ⊤
        (fun ω ↦ f ω.1) (fun ω ↦ g ω.2) (@PMF.toMeasure _ ⊤ (pairFullViewPMF pAB pR pS)) =
      @ProbabilityTheory.pearsonCorr ((M × M) × (M × M)) ⊤
        (fun ω ↦ f ω.1) (fun ω ↦ g' ω.2)
        (@PMF.toMeasure _ ⊤ (pairUploadJointPMF pAB pR pS)) at hcorr
    rw [← hcorr]
    exact abs_pearsonCorr_le_maxCorr (pairFullViewPMF pAB pR pS) f g

private def prodMatPair (n : ℕ) (F : Type*) [Field F]
    (H M : Matrix (Fin n) (Fin n) F × Matrix (Fin n) (Fin n) F) : F :=
  matPair n F H.1 M.1 + matPair n F H.2 M.2

private lemma prodMatPair_add_left {n : ℕ} {F : Type*} [Field F]
    (H₁ H₂ M : Matrix (Fin n) (Fin n) F × Matrix (Fin n) (Fin n) F) :
    prodMatPair n F (H₁ + H₂) M = prodMatPair n F H₁ M + prodMatPair n F H₂ M := by
  simp only [prodMatPair, Prod.fst_add, Prod.snd_add, matPair_add_left]
  ring

private lemma prodMatPair_add_right {n : ℕ} {F : Type*} [Field F]
    (H M₁ M₂ : Matrix (Fin n) (Fin n) F × Matrix (Fin n) (Fin n) F) :
    prodMatPair n F H (M₁ + M₂) = prodMatPair n F H M₁ + prodMatPair n F H M₂ := by
  simp only [prodMatPair, Prod.fst_add, Prod.snd_add, matPair_add_right]
  ring

private lemma prodMatPair_comm {n : ℕ} {F : Type*} [Field F]
    (H M : Matrix (Fin n) (Fin n) F × Matrix (Fin n) (Fin n) F) :
    prodMatPair n F H M = prodMatPair n F M H := by
  simp only [prodMatPair, matPair_comm]

private lemma sum_psi_prodMatPair {n : ℕ} {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (ψ : AddChar F ℂ) (hψ : ψ ≠ 1)
    (H : Matrix (Fin n) (Fin n) F × Matrix (Fin n) (Fin n) F) :
    ∑ M : Matrix (Fin n) (Fin n) F × Matrix (Fin n) (Fin n) F, ψ (prodMatPair n F H M) =
      if H = 0 then
        (Fintype.card (Matrix (Fin n) (Fin n) F × Matrix (Fin n) (Fin n) F) : ℂ)
      else 0 := by
  rw [Fintype.sum_prod_type]
  simp_rw [prodMatPair, ψ.map_add_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul,
    sum_psi_matPair ψ hψ]
  have h0 : H = 0 ↔ H.1 = 0 ∧ H.2 = 0 := Prod.ext_iff
  by_cases hH : H = 0
  · simp [hH, Fintype.card_prod]
  · have h12 : H.1 ≠ 0 ∨ H.2 ≠ 0 := not_and_or.mp (mt h0.mpr hH)
    rcases h12 with h1 | h2
    · simp [hH, h1]
    · simp [hH, h2]

/-- **Full-view invariance of maximal correlation (`\label{thm:rho}`, second claim)**: for
independent uniform inputs $(A, B)$ and independent masks $R, S \sim p_R$, observing the complete
server view $\mathcal{T} = (X, Y, X Y)$ yields the exact same maximal correlation as observing a
single masked upload $X = A + R$:
$\rho_{\mathrm{m}}((A, B); (X, Y, X Y)) = \rho_{\mathrm{m}}(A; A + R)$. -/
theorem maxCorr_pairFullView_eq_singleUpload {n : ℕ} {F : Type*} [Field F] [Fintype F]
    (pR : PMF (Matrix (Fin n) (Fin n) F)) :
    maxCorr (pairFullViewPMF
      (PMF.uniformFintype (Matrix (Fin n) (Fin n) F × Matrix (Fin n) (Fin n) F)) pR pR) =
    maxCorr (singleUploadJointPMF (PMF.uniformFintype (Matrix (Fin n) (Fin n) F)) pR) := by
  classical
  let ψ := AddChar.FiniteField.primitiveChar_to_Complex F
  have hψ_prim := AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive F
  have hψ : ψ ≠ 1 := by simpa using @hψ_prim 1 one_ne_zero
  rw [maxCorr_pairFullView_eq_pairUpload, pairUploadJointPMF_eq_generalSingleUpload,
    maxCorr_generalSingleUpload_eq_sup_norm ψ (prodMatPair n F)
      prodMatPair_add_left prodMatPair_add_right prodMatPair_comm (sum_psi_prodMatPair ψ hψ),
    maxCorr_singleUpload_eq_sup_norm ψ hψ pR]
  let charExp : Matrix (Fin n) (Fin n) F → ℂ :=
    fun H ↦ ∑ M, (pR M).toReal • matAddChar ψ H M
  have hprod_exp : ∀ H : Matrix (Fin n) (Fin n) F × Matrix (Fin n) (Fin n) F,
      (∑ M : Matrix (Fin n) (Fin n) F × Matrix (Fin n) (Fin n) F,
        (prodMaskPMF pR pR M).toReal • ψ (prodMatPair n F H M)) =
        charExp H.1 * charExp H.2 := fun H ↦ by
    rw [Fintype.sum_prod_type]
    have hterm : ∀ M₁ M₂ : Matrix (Fin n) (Fin n) F,
        (prodMaskPMF pR pR (M₁, M₂)).toReal • ψ (prodMatPair n F H (M₁, M₂)) =
          ((pR M₁).toReal • matAddChar ψ H.1 M₁) * ((pR M₂).toReal • matAddChar ψ H.2 M₂) :=
      fun M₁ M₂ ↦ by
        rw [prodMaskPMF_apply, ENNReal.toReal_mul, prodMatPair, ψ.map_add_eq_mul,
          Complex.real_smul, Complex.real_smul, Complex.real_smul]
        simp only [matAddChar_def, matPair]
        push_cast
        ring
    simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul]
    rfl
  have hle1 : ∀ H, ‖charExp H‖ ≤ 1 := fun H ↦
    norm_sum_toReal_smul_psi_le_one ψ (matPair n F) pR H
  have hS_nonneg : 0 ≤ sSup {r : ℝ | ∃ H : Matrix (Fin n) (Fin n) F, H ≠ 0 ∧
      r = ‖charExp H‖} := by
    refine Real.sSup_nonneg fun r hr ↦ ?_
    rcases hr with ⟨_, _, rfl⟩
    exact norm_nonneg _
  have hS_bdd : BddAbove {r : ℝ | ∃ H : Matrix (Fin n) (Fin n) F, H ≠ 0 ∧ r = ‖charExp H‖} :=
    ⟨1, fun r hr ↦ by rcases hr with ⟨H, _, rfl⟩; exact hle1 H⟩
  apply le_antisymm
  · refine Real.sSup_le (fun r hr ↦ ?_) hS_nonneg
    rcases hr with ⟨⟨H₁, H₂⟩, hne, rfl⟩
    rw [hprod_exp (H₁, H₂), norm_mul]
    have hne' : H₁ ≠ 0 ∨ H₂ ≠ 0 := by
      by_contra h
      push Not at h
      exact hne (Prod.ext h.1 h.2)
    rcases hne' with h1 | h2
    · calc ‖charExp H₁‖ * ‖charExp H₂‖
          ≤ ‖charExp H₁‖ * 1 := mul_le_mul_of_nonneg_left (hle1 H₂) (norm_nonneg _)
        _ = ‖charExp H₁‖ := mul_one _
        _ ≤ sSup {r : ℝ | ∃ H, H ≠ 0 ∧ r = ‖charExp H‖} := le_csSup hS_bdd ⟨H₁, h1, rfl⟩
    · calc ‖charExp H₁‖ * ‖charExp H₂‖
          ≤ 1 * ‖charExp H₂‖ := mul_le_mul_of_nonneg_right (hle1 H₁) (norm_nonneg _)
        _ = ‖charExp H₂‖ := one_mul _
        _ ≤ sSup {r : ℝ | ∃ H, H ≠ 0 ∧ r = ‖charExp H‖} := le_csSup hS_bdd ⟨H₂, h2, rfl⟩
  · refine Real.sSup_le (fun r hr ↦ ?_) (Real.sSup_nonneg fun r hr ↦ by
      rcases hr with ⟨_, _, rfl⟩; exact norm_nonneg _)
    rcases hr with ⟨H, hH, rfl⟩
    have h0 : charExp 0 = 1 := by
      simp only [charExp, matAddChar_zero_left, Complex.real_smul, mul_one]
      exact_mod_cast sum_toReal_pmf pR
    have hprod_bdd : BddAbove {r : ℝ | ∃ H : Matrix (Fin n) (Fin n) F × Matrix (Fin n) (Fin n) F,
        H ≠ 0 ∧ r = ‖∑ M, (prodMaskPMF pR pR M).toReal • ψ (prodMatPair n F H M)‖} :=
      ⟨1, fun r' hr' ↦ by
        rcases hr' with ⟨H', _, rfl⟩
        exact norm_sum_toReal_smul_psi_le_one ψ (prodMatPair n F) (prodMaskPMF pR pR) H'⟩
    have hmem : ‖charExp H‖ =
        ‖∑ M, (prodMaskPMF pR pR M).toReal • ψ (prodMatPair n F (H, 0) M)‖ := by
      rw [hprod_exp (H, 0), h0, mul_one]
    rw [hmem]
    exact le_csSup hprod_bdd ⟨(H, 0), fun h ↦ hH (Prod.mk.inj h).1, rfl⟩

end MatrixSpectral

end

end Papers.arxiv_2609_18876
