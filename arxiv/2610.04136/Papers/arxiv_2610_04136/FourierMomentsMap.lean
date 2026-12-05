module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pawel Nurowski, "Continuous Families of
   Central Configurations for Even-Power Homogeneous Potentials", arXiv:2610.04136 (v1),
   https://arxiv.org/abs/2610.04136v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_04136.CircleFourierMoments
public import Papers.arxiv_2610_04136.PlanarPolygons

import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Complex.Isometry

/-!
# Fourier Moment Map for Two Regular $(k+1)$-Gons and Circle Similarity Helpers

Formalization of the Fourier moment map setup in Section 5.1, its angular Fréchet derivative
formula, and auxiliary
unit-circle injectivity and similarity rigidity lemmas from `arXiv:2610.04136v1` (*Continuous
Families of Central Configurations for Even-Power Homogeneous Potentials* by Paweł Nurowski):

1. **Reference angles, equal-mass vector, and Fourier moment map**:
   `baseTwoNgonAngles`, `equalMassVec`, `fourierMomentMap`, `fourierMomentMap_eq_zero_iff`,
   `contDiff_fourierMomentMap`, `isCollisionFree_circleAngleConfig_baseTwoNgonAngles_iff`,
   `fourierMomentMap_equalMassVec_baseTwoNgonAngles`, and `fderiv_fourierMomentMap_snd_apply`.
2. **Unit-circle angle injectivity and similarity rigidity**:
   `exp_imag_injOn_Ioo` and `isWeightedSimilar_circle_imp_unit_or_conj`.

## Main declarations

* `Papers.arxiv_2610_04136.baseTwoNgonAngles`,
  `Papers.arxiv_2610_04136.equalMassVec`,
  `Papers.arxiv_2610_04136.totalMass_equalMassVec`,
  `Papers.arxiv_2610_04136.fourierMomentMap`,
  `Papers.arxiv_2610_04136.fourierMomentMap_eq_zero_iff`,
  `Papers.arxiv_2610_04136.contDiff_fourierMomentMap`,
  `Papers.arxiv_2610_04136.isCollisionFree_circleAngleConfig_baseTwoNgonAngles_iff`,
  `Papers.arxiv_2610_04136.fourierMomentMap_equalMassVec_baseTwoNgonAngles`,
  `Papers.arxiv_2610_04136.fderiv_fourierMomentMap_snd_apply`.
* `Papers.arxiv_2610_04136.exp_imag_injOn_Ioo`,
  `Papers.arxiv_2610_04136.isWeightedSimilar_circle_imp_unit_or_conj`.

## Source correspondence

* `even_power_central_configurations_v024.tex`:
  `\label{eq:mass-persistence-moment-map}`, `\label{lem:angular-jacobian-rank}`.

## References

* Paweł Nurowski, *Continuous Families of Central Configurations for Even-Power Homogeneous
  Potentials*, `arXiv:2610.04136v1` (2026), https://arxiv.org/abs/2610.04136v1, Section 5.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_04136

open Finset
open _root_.Dynamics
open Papers.arxiv_2610_04136.Dynamics Papers.arxiv_2610_04136.Quadrature

/-! ### 1. Reference angles, Fourier moment map, and Fréchet derivative -/

section FourierMomentMap

/-- Reference angular coordinates $\theta^0 \in \mathbb{R}^{2(k+1)}$ for the two-polygon
configuration $X_{\phi_0}^{(k)} = P_{k+1} \cup e^{i\phi_0} P_{k+1}$: $\theta_j^0 = 2\pi j / (k +
1)$ for $0 \le j < k + 1$ and
$\theta_{(k+1)+j}^0 = \phi_0 + 2\pi j / (k + 1)$ for $0 \le j < k + 1$. -/
@[expose] def baseTwoNgonAngles (k : ℕ) (φ₀ : ℝ) (i : Fin (2 * (k + 1))) : ℝ :=
  if i.1 < k + 1 then
    2 * Real.pi * (i.1 : ℝ) / ((k + 1 : ℕ) : ℝ)
  else
    φ₀ + 2 * Real.pi * ((i.1 - (k + 1) : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)

@[simp, grind =]
theorem baseTwoNgonAngles_apply_left (k : ℕ) (φ₀ : ℝ) (j : Fin (k + 1)) :
    baseTwoNgonAngles k φ₀ ⟨j.1, by omega⟩ = 2 * Real.pi * (j.1 : ℝ) / ((k + 1 : ℕ) : ℝ) := by
  have := j.2
  dsimp only [baseTwoNgonAngles]
  rw [ite_eq_left_iff.mpr (by omega)]

@[simp, grind =]
theorem baseTwoNgonAngles_apply_right (k : ℕ) (φ₀ : ℝ) (j : Fin (k + 1)) :
    baseTwoNgonAngles k φ₀ ⟨k + 1 + j.1, by omega⟩ =
      φ₀ + 2 * Real.pi * (j.1 : ℝ) / ((k + 1 : ℕ) : ℝ) := by
  dsimp only [baseTwoNgonAngles]
  rw [ite_eq_right_iff.mpr (by omega),
    show k + 1 + j.1 - (k + 1) = j.1 by omega]

/-- Equal-mass reference vector $(1, \dots, 1) \in \mathbb{R}^{2(k+1)}$. -/
@[expose] def equalMassVec (k : ℕ) : Fin (2 * (k + 1)) → ℝ := fun _ ↦ 1

@[grind =]
theorem equalMassVec_apply (k : ℕ) (i : Fin (2 * (k + 1))) : equalMassVec k i = 1 := rfl

/-- Total mass of the equal-mass reference vector `equalMassVec k`. -/
theorem totalMass_equalMassVec (k : ℕ) : totalMass (equalMassVec k) = (2 * (k + 1) : ℕ) := by
  simp [totalMass_def, equalMassVec]

/-- Real Fourier moment map $\mathcal{F}(m, \theta) = (\Re M_1, \Im M_1, \dots, \Re M_k, \Im M_k)$
on $\mathbb{R}^{2(k+1)} \times \mathbb{R}^{2(k+1)} \to (\mathbb{R} \times \mathbb{R})^k$, where
$M_\ell(m, \theta) = \sum_{j=0}^{2k+1} m_j e^{i\ell\theta_j}$. -/
@[expose] def fourierMomentMap (k : ℕ) (m : Fin (2 * (k + 1)) → ℝ)
    (θ : Fin (2 * (k + 1)) → ℝ) : Fin k → ℝ × ℝ :=
  fun l ↦
    (∑ j : Fin (2 * (k + 1)), m j * Real.cos (((l.1 + 1 : ℕ) : ℝ) * θ j),
     ∑ j : Fin (2 * (k + 1)), m j * Real.sin (((l.1 + 1 : ℕ) : ℝ) * θ j))

@[grind =]
theorem fourierMomentMap_apply (k : ℕ) (m : Fin (2 * (k + 1)) → ℝ) (θ : Fin (2 * (k + 1)) → ℝ)
    (l : Fin k) :
    fourierMomentMap k m θ l =
      (∑ j : Fin (2 * (k + 1)), m j * Real.cos (((l.1 + 1 : ℕ) : ℝ) * θ j),
       ∑ j : Fin (2 * (k + 1)), m j * Real.sin (((l.1 + 1 : ℕ) : ℝ) * θ j)) := rfl

/-- Vanishing of `fourierMomentMap k m θ` characterizes weighted spherical $k$-designs on $S^1$. -/
theorem fourierMomentMap_eq_zero_iff (k : ℕ) {m : Fin (2 * (k + 1)) → ℝ}
    (hM : 0 < totalMass m) (hm : ∀ j : Fin (2 * (k + 1)), 0 < m j)
    (θ : Fin (2 * (k + 1)) → ℝ) :
    fourierMomentMap k m θ = 0 ↔ IsWeightedSphericalDesign 1 k m (circleAngleConfig θ) := by
  rw [isWeightedSphericalDesign_circleAngleConfig_iff hM hm θ]
  have hre_pt (r : ℕ) (j : Fin (2 * (k + 1))) :
      ((m j : ℂ) * Complex.exp ((r : ℂ) * (θ j : ℂ) * Complex.I)).re =
        m j * Real.cos ((r : ℝ) * θ j) := by
    rw [show (r : ℂ) * (θ j : ℂ) * Complex.I = (((r : ℝ) * θ j : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  have him_pt (r : ℕ) (j : Fin (2 * (k + 1))) :
      ((m j : ℂ) * Complex.exp ((r : ℂ) * (θ j : ℂ) * Complex.I)).im =
        m j * Real.sin ((r : ℝ) * θ j) := by
    rw [show (r : ℂ) * (θ j : ℂ) * Complex.I = (((r : ℝ) * θ j : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
  constructor
  · intro h0 l hl
    rw [Finset.mem_Icc] at hl
    let lFin : Fin k := ⟨l - 1, by omega⟩
    have hl_eq : lFin.1 + 1 = l := by dsimp only [lFin]; omega
    have hpair := congrFun h0 lFin
    simp only [fourierMomentMap_apply, hl_eq, Pi.zero_apply, Prod.mk_eq_zero] at hpair
    apply Complex.ext
    · rw [Complex.re_sum, Complex.zero_re]
      simp_rw [hre_pt l]; exact hpair.1
    · rw [Complex.im_sum, Complex.zero_im]
      simp_rw [him_pt l]; exact hpair.2
  · intro hfour
    ext l
    · have h1 := congrArg Complex.re (hfour (l.1 + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
      rw [Complex.re_sum, Complex.zero_re] at h1
      simp_rw [hre_pt (l.1 + 1)] at h1
      exact h1
    · have h1 := congrArg Complex.im (hfour (l.1 + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
      rw [Complex.im_sum, Complex.zero_im] at h1
      simp_rw [him_pt (l.1 + 1)] at h1
      exact h1

/-- `fourierMomentMap k` is smooth (`ContDiff ℝ ⊤`) in `(m, θ)`. -/
@[fun_prop]
theorem contDiff_fourierMomentMap (k : ℕ) :
    ContDiff ℝ ⊤
      (fun p : (Fin (2 * (k + 1)) → ℝ) × (Fin (2 * (k + 1)) → ℝ) ↦
        fourierMomentMap k p.1 p.2) := by
  refine contDiff_pi.mpr fun l ↦ ContDiff.prodMk ?_ ?_
  · refine ContDiff.sum fun j _ ↦ ?_
    have hm : ContDiff ℝ ⊤ (fun p : (Fin (2 * (k + 1)) → ℝ) × (Fin (2 * (k + 1)) → ℝ) ↦ p.1 j) :=
      contDiff_pi.mp contDiff_fst j
    have hθ : ContDiff ℝ ⊤ (fun p : (Fin (2 * (k + 1)) → ℝ) × (Fin (2 * (k + 1)) → ℝ) ↦ p.2 j) :=
      contDiff_pi.mp contDiff_snd j
    fun_prop
  · refine ContDiff.sum fun j _ ↦ ?_
    have hm : ContDiff ℝ ⊤ (fun p : (Fin (2 * (k + 1)) → ℝ) × (Fin (2 * (k + 1)) → ℝ) ↦ p.1 j) :=
      contDiff_pi.mp contDiff_fst j
    have hθ : ContDiff ℝ ⊤ (fun p : (Fin (2 * (k + 1)) → ℝ) × (Fin (2 * (k + 1)) → ℝ) ↦ p.2 j) :=
      contDiff_pi.mp contDiff_snd j
    fun_prop

private lemma circleAngleConfig_baseTwoNgonAngles_eq_comp (k : ℕ) (φ₀ : ℝ) :
    circleAngleConfig (baseTwoNgonAngles k φ₀) =
      twoRegularPolygons k φ₀ ∘ (finCongr (by omega : 2 * (k + 1) = (k + 1) + (k + 1))) := by
  let eN : Fin (2 * (k + 1)) ≃ Fin ((k + 1) + (k + 1)) := finCongr (by omega)
  ext i
  by_cases hi : i.1 < k + 1
  · let j : Fin (k + 1) := ⟨i.1, hi⟩
    have heN : eN i = Fin.castAdd (k + 1) j := by ext; simp [eN, j]
    rw [Function.comp_apply, heN, show i = ⟨j.1, by omega⟩ from rfl, circleAngleConfig_apply,
      baseTwoNgonAngles_apply_left k φ₀ j, twoRegularPolygons_apply_left, regularPolygon_def]
    congr 1; push_cast; ring
  · let j : Fin (k + 1) := ⟨i.1 - (k + 1), by omega⟩
    have heN : eN i = Fin.natAdd (k + 1) j := by ext; simp [eN, j]; omega
    rw [Function.comp_apply, heN,
      show i = ⟨k + 1 + j.1, by omega⟩ from by ext; simp [j]; omega, circleAngleConfig_apply,
      baseTwoNgonAngles_apply_right k φ₀ j, twoRegularPolygons_apply_right, regularPolygon_def,
      ← Complex.exp_add]
    congr 1; push_cast; ring

/-- Collision-freeness of `circleAngleConfig (baseTwoNgonAngles k φ₀)`. -/
theorem isCollisionFree_circleAngleConfig_baseTwoNgonAngles_iff (k : ℕ) (φ₀ : ℝ) :
    IsCollisionFree (circleAngleConfig (baseTwoNgonAngles k φ₀)) ↔
      Complex.exp (((k + 1 : ℕ) : ℂ) * φ₀ * Complex.I) ≠ 1 := by
  let eN : Fin (2 * (k + 1)) ≃ Fin ((k + 1) + (k + 1)) := finCongr (by omega)
  rw [circleAngleConfig_baseTwoNgonAngles_eq_comp, ← isCollisionFree_twoRegularPolygons_iff k φ₀]
  constructor
  · intro hcol; rw [isCollisionFree_iff] at hcol ⊢
    exact fun a b hab heq ↦
      (@hcol (eN.symm a) (eN.symm b) (eN.symm.injective.ne hab) (by convert heq <;> simp [eN])).elim
  · intro hcol; rw [isCollisionFree_iff] at hcol ⊢
    exact fun a b hab heq ↦ (@hcol (eN a) (eN b) (eN.injective.ne hab) heq).elim

/-- At `(equalMassVec k, baseTwoNgonAngles k φ₀)`, `fourierMomentMap` vanishes. -/
theorem fourierMomentMap_equalMassVec_baseTwoNgonAngles (k : ℕ) (φ₀ : ℝ) :
    fourierMomentMap k (equalMassVec k) (baseTwoNgonAngles k φ₀) = 0 := by
  have hM : 0 < totalMass (equalMassVec k) := by rw [totalMass_equalMassVec]; positivity
  rw [fourierMomentMap_eq_zero_iff k hM (fun _ ↦ zero_lt_one), isWeightedSphericalDesign_iff]
  let eN : Fin (2 * (k + 1)) ≃ Fin ((k + 1) + (k + 1)) := finCongr (by omega)
  rcases isWeightedSphericalDesign_iff.mp (isWeightedSphericalDesign_twoRegularPolygons k φ₀) with
    ⟨hR, _, _, _, hquad0⟩
  refine ⟨hR, hM, fun _ ↦ zero_lt_one, norm_circleAngleConfig _, fun r L P hP ↦ ?_⟩
  rw [totalMass_equalMassVec, circleAngleConfig_baseTwoNgonAngles_eq_comp,
    show (((2 * (k + 1) : ℕ) : ℝ)) = totalMass (fun _ : Fin ((k + 1) + (k + 1)) ↦ (1 : ℝ)) by
      simp [totalMass_def]; ring]
  simp only [equalMassVec_apply, one_mul, Function.comp_apply]
  rw [Equiv.sum_comp eN (fun j ↦ MvPolynomial.eval (fun a ↦ L a (twoRegularPolygons k φ₀ j)) P)]
  simpa only [one_mul] using hquad0 r L P hP

/-- Explicit coordinate formula for the angular Fréchet derivative of `fourierMomentMap k m`. -/
theorem fderiv_fourierMomentMap_snd_apply (k : ℕ) (m θ w : Fin (2 * (k + 1)) → ℝ)
    (l : Fin k) :
    fderiv ℝ (fourierMomentMap k m) θ w l =
      (∑ j : Fin (2 * (k + 1)),
          m j * (-(((l.1 + 1 : ℕ) : ℝ)) * Real.sin (((l.1 + 1 : ℕ) : ℝ) * θ j) * w j),
       ∑ j : Fin (2 * (k + 1)),
          m j * ((((l.1 + 1 : ℕ) : ℝ)) * Real.cos (((l.1 + 1 : ℕ) : ℝ) * θ j) * w j)) := by
  let proj : Fin (2 * (k + 1)) → ((Fin (2 * (k + 1)) → ℝ) →L[ℝ] ℝ) :=
    fun j ↦ ContinuousLinearMap.proj (R := ℝ) j
  have hcos_j (l' : Fin k) (j : Fin (2 * (k + 1))) :
      HasFDerivAt (fun θ' : Fin (2 * (k + 1)) → ℝ ↦ m j * Real.cos (((l'.1 + 1 : ℕ) : ℝ) * θ' j))
        ((m j * (-(((l'.1 + 1 : ℕ) : ℝ)) * Real.sin (((l'.1 + 1 : ℕ) : ℝ) * θ j))) • proj j) θ := by
    let r' : ℝ := ((l'.1 + 1 : ℕ) : ℝ)
    refine (((Real.hasDerivAt_cos (r' * θ j)).comp_hasFDerivAt θ
      ((proj j).hasFDerivAt.const_mul r')).const_mul (m j)).congr_fderiv ?_
    rw [← mul_smul, ← mul_smul]; congr 1; simp only [r']; ring
  have hsin_j (l' : Fin k) (j : Fin (2 * (k + 1))) :
      HasFDerivAt (fun θ' : Fin (2 * (k + 1)) → ℝ ↦ m j * Real.sin (((l'.1 + 1 : ℕ) : ℝ) * θ' j))
        ((m j * ((((l'.1 + 1 : ℕ) : ℝ)) * Real.cos (((l'.1 + 1 : ℕ) : ℝ) * θ j))) • proj j) θ := by
    let r' : ℝ := ((l'.1 + 1 : ℕ) : ℝ)
    refine (((Real.hasDerivAt_sin (r' * θ j)).comp_hasFDerivAt θ
      ((proj j).hasFDerivAt.const_mul r')).const_mul (m j)).congr_fderiv ?_
    rw [← mul_smul, ← mul_smul]; congr 1; simp only [r']; ring
  have hpair (l' : Fin k) :
      HasFDerivAt (fun θ' : Fin (2 * (k + 1)) → ℝ ↦ fourierMomentMap k m θ' l')
        ((∑ j : Fin (2 * (k + 1)),
            (m j * (-(((l'.1 + 1 : ℕ) : ℝ)) *
              Real.sin (((l'.1 + 1 : ℕ) : ℝ) * θ j))) • proj j).prod
          (∑ j : Fin (2 * (k + 1)),
            (m j * ((((l'.1 + 1 : ℕ) : ℝ)) *
              Real.cos (((l'.1 + 1 : ℕ) : ℝ) * θ j))) • proj j)) θ := by
    convert (HasFDerivAt.sum fun j _ ↦ hcos_j l' j).prodMk (HasFDerivAt.sum fun j _ ↦ hsin_j l' j)
      using 1
    ext θ' <;> simp only [fourierMomentMap_apply, Finset.sum_apply]
  rw [(hasFDerivAt_pi.mpr hpair).fderiv]
  simp only [ContinuousLinearMap.pi_apply, ContinuousLinearMap.prod_apply, sum_apply, smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, proj, mul_assoc]

end FourierMomentMap

/-! ### 2. Unit-circle angle injectivity and similarity rigidity -/

section CircleSimilarityHelpers

/-- On any open interval of length at most $2\pi$, the map $t \mapsto e^{it}$ is injective. -/
theorem exp_imag_injOn_Ioo {φ₀ δ : ℝ} (hδ : δ ≤ Real.pi) :
    Set.InjOn (fun t : ℝ ↦ Complex.exp ((t : ℂ) * Complex.I))
      (Set.Ioo (φ₀ - δ) (φ₀ + δ)) := by
  intro t₁ ht₁ t₂ ht₂ heq
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp heq
  have h1 : (((t₁ - t₂ : ℝ) : ℂ)) * Complex.I = ((m : ℝ) * (2 * Real.pi) : ℝ) * Complex.I := by
    push_cast; linear_combination hm
  have h2 : t₁ - t₂ = (m : ℝ) * (2 * Real.pi) :=
    Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero h1)
  have hlt : |t₁ - t₂| < 2 * Real.pi :=
    abs_lt.mpr ⟨by linarith [ht₁.1, ht₂.2], by linarith [ht₁.2, ht₂.1]⟩
  have hm0 : m = 0 := by
    by_contra hm_ne
    have hm_abs : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm_ne
    have hge : 2 * Real.pi ≤ |(m : ℝ) * (2 * Real.pi)| := by
      rw [abs_mul, abs_of_pos Real.two_pi_pos]; nlinarith [Real.two_pi_pos]
    rw [← h2] at hge; linarith
  subst hm0; simp at h2; linarith

/-- Centered unit-circle configurations that are weighted-similar differ by a unit complex rotation
or conjugation-rotation together with a mass-preserving permutation. -/
theorem isWeightedSimilar_circle_imp_unit_or_conj {N : ℕ}
    {m : Fin N → ℝ} (hM : 0 < totalMass m)
    {z₁ z₂ : Fin N → ℂ} (hbar₁ : barycenter m z₁ = 0) (hbar₂ : barycenter m z₂ = 0)
    (hnorm₁ : ∀ i : Fin N, ‖z₁ i‖ = 1) (hnorm₂ : ∀ i : Fin N, ‖z₂ i‖ = 1)
    (h0 : Nonempty (Fin N)) :
    IsWeightedSimilar m z₁ z₂ →
      ∃ (u : Circle) (π : Equiv.Perm (Fin N)), (∀ i : Fin N, m (π i) = m i) ∧
        ((∀ i : Fin N, z₂ i = (u : ℂ) * z₁ (π i)) ∨
        (∀ i : Fin N, z₂ i = (u : ℂ) * star (z₁ (π i)))) := by
  intro hsim
  rcases isWeightedSimilar_iff.mp hsim with ⟨a, s, Q, π, hs, hm_perm, hq⟩
  obtain ⟨i₀⟩ := h0
  have ha : a = 0 := by
    have hbar_eq : barycenter m z₂ = a + s • Q (barycenter m z₁) := by
      rw [barycenter_def]
      have hsum :
          ∑ i : Fin N, m i • z₂ i = (totalMass m) • a + s • Q (∑ i : Fin N, m i • z₁ i) := by
        have hterm (i : Fin N) : m i • z₂ i = m i • a + s • Q (m i • z₁ (π i)) := by
          rw [hq i, smul_add, map_smul, smul_comm (m i) s]
        simp only [hterm, Finset.sum_add_distrib, ← Finset.sum_smul, ← map_sum, ← smul_sum,
          totalMass_def]
        congr 3
        calc ∑ i : Fin N, m i • z₁ (π i)
          _ = ∑ i : Fin N, m (π i) • z₁ (π i) :=
            Finset.sum_congr rfl fun i _ ↦ by rw [hm_perm i]
          _ = ∑ j : Fin N, m j • z₁ j := Equiv.sum_comp π (fun j ↦ m j • z₁ j)
      rw [hsum, smul_add, smul_smul, inv_mul_cancel₀ hM.ne', one_smul, smul_comm, ← map_smul,
        ← barycenter_def]
    rw [hbar₁, hbar₂, map_zero, smul_zero, add_zero] at hbar_eq; exact hbar_eq.symm
  have hs1 : s = 1 := by
    have hn := congrArg norm (hq i₀)
    rw [ha, zero_add, norm_smul, Real.norm_of_nonneg hs.le, Q.norm_map, hnorm₁ (π i₀),
      hnorm₂ i₀, mul_one] at hn
    exact hn.symm
  obtain ⟨u, hQ⟩ := linear_isometry_complex Q
  refine ⟨u, π, hm_perm, ?_⟩
  rcases hQ with rfl | rfl
  · exact Or.inl fun i ↦ by simpa [ha, hs1] using hq i
  · exact Or.inr fun i ↦ by simpa [ha, hs1] using hq i

end CircleSimilarityHelpers

end Papers.arxiv_2610_04136
