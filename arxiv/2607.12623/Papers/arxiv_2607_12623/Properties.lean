module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongqi Fan, Xiaofei Qi, Jinchuan Hou,
   "Algebraic Maximal Numerical Range and its preservers of Triple Products on $C^*$-Algebras",
   arXiv:2607.12623, https://arxiv.org/abs/2607.12623. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_12623.Basic

import PaperLib.Analysis.NormaloidOperator.Basic
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Further Properties of Algebraic Maximal Numerical Ranges

This module establishes the structural and analytic properties of the algebraic maximal numerical
range $V_0(a)$ in Section 2 (Propositions 2.2–2.7) of Fan, Qi, and Hou:

1. **Excising-net Hausdorff convergence (Proposition 2.2)**: for any pure state $f$ on a unital
   $C^*$-algebra $A$ and any excising net $(e_\alpha)$ of positive unit-norm elements with
   $f(e_\alpha) = 1$, $V_0(a e_\alpha) \to \{f(a)\}$ in the Hausdorff metric for all $a \in A$.
2. **Product separation (Proposition 2.3)**: if $V_0(a x) = V_0(b x)$ for all $x \in A$, then
   $a = b$.
3. **Extreme-value eigenvectors (Proposition 2.4)**: if $T \le r I$ in $\mathcal{B}(H)$ for
   $r \in \mathbb{R}$ with $\|x\| = 1$ and $\langle x, T x \rangle = r$, then $T x = r x$.
4. **Self-adjointness of involutions (Proposition 2.5)**: if $a \in A$ satisfies $a^2 = 1$ and
   $V_0(a) \ne \{0\}$, then $a = a^*$.
5. **Hyponormal and positive $V_0$ formulas (Proposition 2.6)**: for hyponormal $a \in A$
   ($a a^* \le a^* a$), $V_0(a) = \mathrm{co}(\sigma_n(a))$ where $\sigma_n(a) = \{\lambda \in
   \sigma(a) : |\lambda| = \|a\|\}$; in particular, $V_0(a) = \{\|a\|\}$ for $0 \le a$ when
   $A \ne \{0\}$.
6. **Sequential upper semicontinuity (Proposition 2.7)**: if $a_n \to a$ in norm, $\lambda_n \in
   V_0(a_n)$, and $\lambda_n \to \lambda$, then $\lambda \in V_0(a)$.

## Main declarations

* `CStarAlgebra.algMaxNumericalRange_tendsto_singleton_of_isExcisingNet`,
  `CStarAlgebra.exists_excising_net_tendsto_hausdorffDist_algMaxNumericalRange`: Hausdorff-metric
  convergence along pure-state excising nets.
* `CStarAlgebra.eq_of_algMaxNumericalRange_mul_eq`: uniqueness of elements determined by
  $V_0(a x)$.
* `ContinuousLinearMap.apply_eq_smul_of_le_smul_one_of_inner_eq`: Hilbert-space extreme
  eigenvector lemma.
* `CStarAlgebra.isSelfAdjoint_of_sq_eq_one_of_algMaxNumericalRange_ne_singleton_zero`: involutions
  with $V_0(a) \ne \{0\}$ are self-adjoint.
* `CStarAlgebra.IsHyponormal`, `CStarAlgebra.spectralNormSet`,
  `CStarAlgebra.IsHyponormal.algMaxNumericalRange_eq_convexHull_spectralNormSet`,
  `CStarAlgebra.algMaxNumericalRange_of_nonneg`: hyponormal maximal numerical range identity and
  positive specialization.
* `CStarAlgebra.mem_algMaxNumericalRange_of_tendsto`: sequential closedness of $V_0$ under joint
  norm-scalar limits.

## Source correspondence

Formalization of Section 2 (Propositions 2.2–2.7) of Yongqi Fan, Xiaofei Qi, and Jinchuan Hou,
*Algebraic Maximal Numerical Range and its preservers of Triple Products on $C^*$-Algebras*
(`arXiv:2607.12623`
`Algebraic_Maximal_Numerical_Range__and_preservers_on_Triple_Products_on_C_-Algebras.tex`,
arXiv:2607.12623):

* Proposition 2.2 (`\label{prop2.2}`, lines 196–519):
  `CStarAlgebra.algMaxNumericalRange_tendsto_singleton_of_isExcisingNet`,
  `CStarAlgebra.exists_excising_net_tendsto_hausdorffDist_algMaxNumericalRange`.
* Proposition 2.3 (`\label{prop2.3}`, lines 523–569):
  `CStarAlgebra.eq_of_algMaxNumericalRange_mul_eq`.
* Proposition 2.4 (`\label{prop2.4}`, lines 575–603):
  `ContinuousLinearMap.apply_eq_smul_of_le_smul_one_of_inner_eq`.
* Proposition 2.5 (`\label{prop2.5}`, lines 608–674):
  `CStarAlgebra.isSelfAdjoint_of_sq_eq_one_of_algMaxNumericalRange_ne_singleton_zero`.
* Proposition 2.6 (`\label{prop2.6}`, lines 676–702):
  `CStarAlgebra.IsHyponormal`, `CStarAlgebra.spectralNormSet`,
  `CStarAlgebra.IsHyponormal.algMaxNumericalRange_eq_convexHull_spectralNormSet`,
  `CStarAlgebra.algMaxNumericalRange_of_nonneg`.
* Proposition 2.7 (`\label{prop2.7}`, lines 704–782):
  `CStarAlgebra.mem_algMaxNumericalRange_of_tendsto`.
-/

@[expose] public section

open Filter Set Topology
open scoped ComplexOrder Pointwise InnerProductSpace CStarAlgebra ENNReal

namespace Papers.arxiv_2607_12623

/-! ### Proposition 2.2: Excising Nets and Hausdorff Convergence -/

namespace CStarAlgebra

open _root_.CStarAlgebra

section ExcisionHausdorff

private lemma one_sub_sq_le_one_sub_mul_self {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {e : A} (he0 : 0 ≤ e) (he1 : ‖e‖ ≤ 1) :
    (1 - e) * (1 - e) ≤ 1 - e * e := by
  have he_sa : IsSelfAdjoint e := he0.isSelfAdjoint
  have hspec : ∀ t ∈ spectrum ℝ e, 0 ≤ t ∧ t ≤ 1 := fun t ht ↦
    ⟨spectrum_nonneg_of_nonneg he0 ht,
      (abs_le.mp <| by
        simpa only [Real.norm_eq_abs] using
          (IsometricContinuousFunctionalCalculus.norm_spectrum_le e ht he_sa).trans he1).2⟩
  have h1e : 1 - e = cfc (fun t : ℝ ↦ 1 - t) e := by
    rw [cfc_sub (fun _ : ℝ ↦ (1 : ℝ)) (fun t : ℝ ↦ t) e continuous_const.continuousOn
      continuous_id.continuousOn, cfc_const (1 : ℝ) e, map_one, cfc_id' ℝ e he_sa]
  have h1e_sq : (1 - e) * (1 - e) = cfc (fun t : ℝ ↦ (1 - t) * (1 - t)) e := by
    rw [h1e]
    exact (cfc_mul (fun t : ℝ ↦ 1 - t) (fun t : ℝ ↦ 1 - t) e
      (continuous_const.sub continuous_id).continuousOn
      (continuous_const.sub continuous_id).continuousOn).symm
  have h1ee : 1 - e * e = cfc (fun t : ℝ ↦ 1 - t * t) e := by
    rw [cfc_sub (fun _ : ℝ ↦ (1 : ℝ)) (fun t : ℝ ↦ t * t) e continuous_const.continuousOn
      (continuous_id.mul continuous_id).continuousOn, cfc_const (1 : ℝ) e, map_one,
      cfc_mul (fun t : ℝ ↦ t) (fun t : ℝ ↦ t) e continuous_id.continuousOn
        continuous_id.continuousOn,
      cfc_id' ℝ e he_sa]
  rw [h1e_sq, h1ee, cfc_le_iff (fun t : ℝ ↦ (1 - t) * (1 - t)) (fun t : ℝ ↦ 1 - t * t) e
    ((continuous_const.sub continuous_id).mul (continuous_const.sub continuous_id)).continuousOn
    (continuous_const.sub (continuous_id.mul continuous_id)).continuousOn he_sa]
  intro t ht
  obtain ⟨ht0, ht1⟩ := hspec t ht
  nlinarith

private lemma nontrivial_of_mem_stateSpace {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {f : WeakDual ℂ A} (hf : f ∈ TauCeti.stateSpace A) : Nontrivial A :=
  ⟨⟨1, 0, fun h ↦ by
    have h1 : f 1 = 1 := TauCeti.map_one_of_mem_stateSpace hf
    have h0 : f 0 = 0 := map_zero (WeakDual.toStrongDual f)
    rw [h, h0] at h1
    exact zero_ne_one h1⟩⟩

private lemma algStateSpace_of_mem_stateSpace {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {f : WeakDual ℂ A} (hf : f ∈ TauCeti.stateSpace A) :
    f ∈ NormedSpace.algStateSpace ℂ A := by
  have _ : Nontrivial A := nontrivial_of_mem_stateSpace hf
  rwa [NormedSpace.algStateSpace_eq_cstarStateSpace A]

private lemma stateSpace_of_mem_algStateSpace {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {f : WeakDual ℂ A} (hf : f ∈ NormedSpace.algStateSpace ℂ A) :
    f ∈ TauCeti.stateSpace A := by
  have _ : Nontrivial A := ⟨⟨1, 0, fun h ↦ by
    have h1 : f 1 = 1 := (NormedSpace.mem_algStateSpace_iff.mp hf).2
    have h0 : f 0 = 0 := map_zero (WeakDual.toStrongDual f)
    rw [h, h0] at h1
    exact zero_ne_one h1⟩⟩
  rwa [← NormedSpace.algStateSpace_eq_cstarStateSpace A]

private lemma dist_le_excising_bound_of_mem_algMaxNumericalRange {A : Type*} [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] {f : WeakDual ℂ A} (hf : f ∈ TauCeti.stateSpace A)
    {e a : A} (he0 : 0 ≤ e) (he1 : ‖e‖ = 1) (hc_pos : 0 < (f (star a * a)).re)
    {z : ℂ} (hz : z ∈ algMaxNumericalRange (a * e)) :
    let c : ℝ := (f (star a * a)).re
    let η : ℝ := ‖e * (star a * a) * e - f (star a * a) • (e * e)‖
    let δ : ℝ := ‖e * a * e - f a • (e * e)‖
    dist z (f a) ≤ Real.sqrt (2 / c * η * ‖a‖ ^ 2) + δ + ‖f a‖ * (2 / c * η) := by
  intro c η δ
  have hf_star_mul : (0 : ℂ) ≤ f (star a * a) :=
    TauCeti.map_nonneg_of_mem_stateSpace hf (star_mul_self_nonneg a)
  have hc_eq : (c : ℂ) = f (star a * a) :=
    Complex.ext rfl (Complex.nonneg_iff.mp hf_star_mul).2
  have he_sa : star e = e := he0.isSelfAdjoint.star_eq
  have he_ee_norm : ‖e * e‖ = 1 := by
    calc ‖e * e‖ = ‖star e * e‖ := by rw [he_sa]
      _ = ‖e‖ * ‖e‖ := CStarRing.norm_star_mul_self
      _ = 1 := by rw [he1, mul_one]
  have hae_norm_sq : ‖a * e‖ ^ 2 = ‖e * (star a * a) * e‖ := by
    rw [sq, ← CStarRing.norm_star_mul_self, star_mul, he_sa]
    simp only [mul_assoc]
  have hae_norm_le : ‖a * e‖ ≤ ‖a‖ :=
    (norm_mul_le a e).trans_eq (by rw [he1, mul_one])
  obtain ⟨ρ, hρ, rfl⟩ := mem_algMaxNumericalRange_iff.mp hz
  have hρ_state : ρ ∈ TauCeti.stateSpace A := stateSpace_of_mem_algStateSpace hρ.1
  have hρ_max : ρ (e * (star a * a) * e) = ((‖a * e‖ ^ 2 : ℝ) : ℂ) := by
    have hval := hρ.2
    rw [star_mul, he_sa] at hval
    simpa only [mul_assoc] using hval
  have h_ee_nn : (0 : ℂ) ≤ ρ (e * e) :=
    TauCeti.map_nonneg_of_mem_stateSpace hρ_state (by simpa [he_sa] using star_mul_self_nonneg e)
  have h_ee_im : (ρ (e * e)).im = 0 := (Complex.nonneg_iff.mp h_ee_nn).2.symm
  have h_ee_re_le : (ρ (e * e)).re ≤ 1 :=
    (Complex.re_le_norm _).trans
      ((TauCeti.norm_apply_le_of_mem_stateSpace hρ_state _).trans_eq he_ee_norm)
  have h1_sub_ee : 0 ≤ 1 - (ρ (e * e)).re := sub_nonneg.mpr h_ee_re_le
  have hr_bound : |‖a * e‖ ^ 2 - c| ≤ η := by
    have hnorm_c : ‖f (star a * a) • (e * e)‖ = c := by
      rw [← hc_eq, Complex.coe_smul, norm_smul, Real.norm_of_nonneg hc_pos.le, he_ee_norm, mul_one]
    rw [hae_norm_sq, ← hnorm_c]
    exact abs_norm_sub_norm_le _ _
  have hρ_ee_err : c * (1 - (ρ (e * e)).re) ≤ 2 * η := by
    have hρ_ee_eq : ρ (e * e) = ((ρ (e * e)).re : ℂ) := Complex.ext rfl h_ee_im
    have hre_eq : ((c * (1 - (ρ (e * e)).re) : ℝ) : ℂ) =
        (c : ℂ) - f (star a * a) * ρ (e * e) := by
      conv_rhs => rw [← hc_eq, hρ_ee_eq]
      push_cast; ring
    have hdiff_eq : (c : ℂ) - f (star a * a) * ρ (e * e) =
        ((c : ℂ) - ((‖a * e‖ ^ 2 : ℝ) : ℂ)) +
          ρ (e * (star a * a) * e - f (star a * a) • (e * e)) := by
      have hmap : ρ (e * (star a * a) * e - f (star a * a) • (e * e)) =
          ((‖a * e‖ ^ 2 : ℝ) : ℂ) - f (star a * a) * ρ (e * e) := by
        rw [← WeakDual.toStrongDual_apply, map_sub, map_smul, WeakDual.toStrongDual_apply,
          WeakDual.toStrongDual_apply, hρ_max, smul_eq_mul]
      rw [hmap]; ring
    have hnorm1 : ‖(c : ℂ) - ((‖a * e‖ ^ 2 : ℝ) : ℂ)‖ ≤ η := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
      exact hr_bound
    have hnorm2 : ‖ρ (e * (star a * a) * e - f (star a * a) • (e * e))‖ ≤ η :=
      TauCeti.norm_apply_le_of_mem_stateSpace hρ_state _
    calc c * (1 - (ρ (e * e)).re)
        = ‖((c * (1 - (ρ (e * e)).re) : ℝ) : ℂ)‖ := by
          rw [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hc_pos.le h1_sub_ee)]
      _ = ‖((c : ℂ) - ((‖a * e‖ ^ 2 : ℝ) : ℂ)) +
            ρ (e * (star a * a) * e - f (star a * a) • (e * e))‖ := by
          rw [hre_eq, hdiff_eq]
      _ ≤ ‖(c : ℂ) - ((‖a * e‖ ^ 2 : ℝ) : ℂ)‖ +
            ‖ρ (e * (star a * a) * e - f (star a * a) • (e * e))‖ := norm_add_le _ _
      _ ≤ η + η := add_le_add hnorm1 hnorm2
      _ = 2 * η := (two_mul _).symm
  have h1_sub_ee_le : 1 - (ρ (e * e)).re ≤ 2 / c * η := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hc_pos, mul_comm _ c]
    exact hρ_ee_err
  have hnorm_ee_sub : ‖ρ (e * e) - 1‖ = 1 - (ρ (e * e)).re := by
    rw [show ρ (e * e) - 1 = (((ρ (e * e)).re - 1 : ℝ) : ℂ) from by
      apply Complex.ext <;> simp [h_ee_im]]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith), neg_sub]
  have hterm1 : ‖ρ ((1 - e) * (a * e))‖ ≤ Real.sqrt (2 / c * η * ‖a‖ ^ 2) := by
    let ωρ := TauCeti.stateToPositiveLinearMap ρ hρ_state
    have hcs := PositiveLinearMap.norm_map_star_mul_sq_le ωρ (1 - e) (a * e)
    have h1e_sa : star (1 - e) = 1 - e := by rw [star_sub, star_one, he_sa]
    have hle_alg : (1 - e) * (1 - e) ≤ 1 - e * e := one_sub_sq_le_one_sub_mul_self he0 he1.le
    have hle_ρ : (0 : ℂ) ≤ ωρ ((1 - e) * (1 - e)) ∧
        ωρ ((1 - e) * (1 - e)) ≤ ωρ (1 - e * e) :=
      ⟨ωρ.map_nonneg (by simpa [h1e_sa] using star_mul_self_nonneg (1 - e)),
        OrderHomClass.mono ωρ hle_alg⟩
    have h1ee_val : ωρ (1 - e * e) = ((1 - (ρ (e * e)).re : ℝ) : ℂ) := by
      change (WeakDual.toStrongDual ρ) (1 - e * e) = _
      rw [map_sub, WeakDual.toStrongDual_apply, WeakDual.toStrongDual_apply,
        TauCeti.map_one_of_mem_stateSpace hρ_state]
      apply Complex.ext <;> simp [h_ee_im]
    have hnorm_1e : ‖ωρ ((1 - e) * (1 - e))‖ ≤ 2 / c * η := by
      have him0 : (ωρ ((1 - e) * (1 - e))).im = 0 := (Complex.nonneg_iff.mp hle_ρ.1).2.symm
      have hre_nn : 0 ≤ (ωρ ((1 - e) * (1 - e))).re := (Complex.nonneg_iff.mp hle_ρ.1).1
      have hre_le : (ωρ ((1 - e) * (1 - e))).re ≤ 1 - (ρ (e * e)).re := by
        have := (Complex.nonneg_iff.mp (sub_nonneg.mpr hle_ρ.2)).1
        rw [Complex.sub_re, h1ee_val, Complex.ofReal_re] at this
        linarith
      have hω_eq : ωρ ((1 - e) * (1 - e)) = ((ωρ ((1 - e) * (1 - e))).re : ℂ) :=
        Complex.ext rfl him0
      calc ‖ωρ ((1 - e) * (1 - e))‖
          = ‖((ωρ ((1 - e) * (1 - e))).re : ℂ)‖ := congrArg norm hω_eq
        _ = (ωρ ((1 - e) * (1 - e))).re := by
            rw [Complex.norm_real, Real.norm_of_nonneg hre_nn]
        _ ≤ 1 - (ρ (e * e)).re := hre_le
        _ ≤ 2 / c * η := h1_sub_ee_le
    have hnorm_aa : ‖ωρ (star (a * e) * (a * e))‖ ≤ ‖a‖ ^ 2 := by
      change ‖ρ (star (a * e) * (a * e))‖ ≤ ‖a‖ ^ 2
      rw [hρ.2, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) hae_norm_le 2
    rw [h1e_sa] at hcs
    exact Real.le_sqrt_of_sq_le
      (hcs.trans (mul_le_mul hnorm_1e hnorm_aa (norm_nonneg _) (by positivity)))
  have hterm2 : ‖ρ (e * a * e) - f a‖ ≤ δ + ‖f a‖ * (2 / c * η) := by
    have hsplit : ρ (e * a * e) - f a =
        ρ (e * a * e - f a • (e * e)) + f a * (ρ (e * e) - 1) := by
      have hsub : ρ (e * a * e - f a • (e * e)) = ρ (e * a * e) - f a * ρ (e * e) := by
        rw [← WeakDual.toStrongDual_apply, map_sub, map_smul, WeakDual.toStrongDual_apply,
          WeakDual.toStrongDual_apply, smul_eq_mul]
      rw [hsub]; ring
    rw [hsplit]
    refine (norm_add_le _ _).trans (add_le_add
      (TauCeti.norm_apply_le_of_mem_stateSpace hρ_state _) ?_)
    rw [norm_mul, hnorm_ee_sub]
    exact mul_le_mul_of_nonneg_left h1_sub_ee_le (norm_nonneg _)
  have hdecomp : ρ (a * e) - f a = ρ ((1 - e) * (a * e)) + (ρ (e * a * e) - f a) := by
    have hlin : ρ (a * e) = ρ ((1 - e) * (a * e)) + ρ (e * a * e) := by
      simp only [← WeakDual.toStrongDual_apply, ← map_add]
      congr 1; noncomm_ring
    rw [hlin]; ring
  rw [Complex.dist_eq, hdecomp]
  exact (norm_add_le _ _).trans (by linarith [add_le_add hterm1 hterm2])

/-- Along any excising net `(e α)` for a state `f` of a unital $C^*$-algebra `A`, the algebraic
maximal numerical range $V_0(a e_\alpha)$ converges to $\{f(a)\}$ in the Hausdorff metric for every
$a \in A$. -/
theorem algMaxNumericalRange_tendsto_singleton_of_isExcisingNet {A : Type*} [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] {f : WeakDual ℂ A} (hf : f ∈ TauCeti.stateSpace A)
    {Λ : Type*} [Preorder Λ] {e : Λ → A} (he : IsExcisingNet f e) (a : A) :
    Tendsto (fun α : Λ ↦ Metric.hausdorffDist (algMaxNumericalRange (a * e α)) {f a})
      atTop (𝓝 0) := by
  have _ : Nontrivial A := nontrivial_of_mem_stateSpace hf
  have hf_star_mul : (0 : ℂ) ≤ f (star a * a) :=
    TauCeti.map_nonneg_of_mem_stateSpace hf (star_mul_self_nonneg a)
  have hf_im : (f (star a * a)).im = 0 := (Complex.nonneg_iff.mp hf_star_mul).2.symm
  have hf_re_nonneg : 0 ≤ (f (star a * a)).re := (Complex.nonneg_iff.mp hf_star_mul).1
  let c : ℝ := (f (star a * a)).re
  have hc_eq : (c : ℂ) = f (star a * a) := Complex.ext rfl hf_im.symm
  have hae_norm_sq : ∀ α : Λ, ‖a * e α‖ ^ 2 = ‖e α * (star a * a) * e α‖ := fun α ↦ by
    have hsa : star (e α) = e α := (he.1 α).1.isSelfAdjoint.star_eq
    rw [sq, ← CStarRing.norm_star_mul_self, star_mul, hsa]
    simp only [mul_assoc]
  rw [Metric.tendsto_nhds]
  intro ε hε
  rcases eq_or_lt_of_le hf_re_nonneg with hc0 | hc_pos
  · have hf_aa0 : f (star a * a) = 0 := by
      rw [← hc_eq, show c = 0 from hc0.symm, Complex.ofReal_zero]
    have hfa0 : f a = 0 := by
      let ω := TauCeti.stateToPositiveLinearMap f hf
      have hcs := PositiveLinearMap.norm_map_star_mul_sq_le ω 1 a
      have hf1 : ω (star 1 * 1) = 1 := by
        rw [star_one, one_mul]; exact TauCeti.map_one_of_mem_stateSpace hf
      have hcs' : ‖f a‖ ^ 2 ≤ ‖ω (star 1 * 1)‖ * ‖f (star a * a)‖ := by
        change ‖ω a‖ ^ 2 ≤ ‖ω (star 1 * 1)‖ * ‖ω (star a * a)‖
        simpa only [star_one, one_mul] using hcs
      rw [hf1, hf_aa0, norm_zero, mul_zero] at hcs'
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hcs' (sq_nonneg _)))
    have hη_lim : Tendsto (fun α : Λ ↦ ‖e α * (star a * a) * e α‖) atTop (𝓝 0) := by
      simpa [hf_aa0] using he.2 (star a * a)
    have hnorm_lim : Tendsto (fun α : Λ ↦ ‖a * e α‖) atTop (𝓝 0) := by
      have hsq : Tendsto (fun α : Λ ↦ ‖a * e α‖ ^ 2) atTop (𝓝 0) := by
        simpa only [hae_norm_sq] using hη_lim
      simpa only [Real.sqrt_zero, Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using
        (Real.continuous_sqrt.tendsto 0).comp hsq
    filter_upwards [Metric.tendsto_nhds.mp hnorm_lim ε hε] with α hα
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hα
    rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.hausdorffDist_nonneg]
    obtain ⟨w₀, hw₀⟩ := algMaxNumericalRange_nonempty (a * e α)
    refine (Metric.hausdorffDist_le_of_mem_dist (norm_nonneg (a * e α))
      (fun z hz ↦ ⟨f a, rfl, ?_⟩) (fun w hw ↦ ⟨w₀, hw₀, ?_⟩)).trans_lt hα
    · rw [Complex.dist_eq, hfa0, sub_zero]
      exact norm_le_norm_of_mem_algMaxNumericalRange hz
    · rw [Set.mem_singleton_iff.mp hw, Complex.dist_eq, hfa0, zero_sub, norm_neg]
      exact norm_le_norm_of_mem_algMaxNumericalRange hw₀
  · let η : Λ → ℝ := fun α ↦ ‖e α * (star a * a) * e α - f (star a * a) • (e α * e α)‖
    let δ : Λ → ℝ := fun α ↦ ‖e α * a * e α - f a • (e α * e α)‖
    let B : Λ → ℝ := fun α ↦
      Real.sqrt (2 / c * η α * ‖a‖ ^ 2) + δ α + ‖f a‖ * (2 / c * η α)
    have hη_lim : Tendsto η atTop (𝓝 0) := he.2 (star a * a)
    have hδ_lim : Tendsto δ atTop (𝓝 0) := he.2 a
    have hB_lim : Tendsto B atTop (𝓝 0) := by
      have h1_in : Tendsto (fun α ↦ 2 / c * η α * ‖a‖ ^ 2) atTop (𝓝 0) := by
        simpa using ((tendsto_const_nhds (x := 2 / c)).mul hη_lim).mul
          (tendsto_const_nhds (x := ‖a‖ ^ 2))
      have h1 : Tendsto (fun α ↦ Real.sqrt (2 / c * η α * ‖a‖ ^ 2)) atTop (𝓝 0) := by
        simpa only [Function.comp_def, Real.sqrt_zero] using
          (Real.continuous_sqrt.tendsto 0).comp h1_in
      have h2 : Tendsto (fun α ↦ ‖f a‖ * (2 / c * η α)) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := ‖f a‖)).mul
          ((tendsto_const_nhds (x := 2 / c)).mul hη_lim)
      simpa only [add_zero] using (h1.add hδ_lim).add h2
    filter_upwards [Metric.tendsto_nhds.mp hB_lim ε hε] with α hα
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hα
    have hB_nonneg : 0 ≤ B α := by positivity
    have hdiff_bound : ∀ z ∈ algMaxNumericalRange (a * e α), dist z (f a) ≤ B α := fun z hz ↦
      dist_le_excising_bound_of_mem_algMaxNumericalRange hf (he.1 α).1 (he.1 α).2 hc_pos hz
    rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.hausdorffDist_nonneg]
    obtain ⟨w₀, hw₀⟩ := algMaxNumericalRange_nonempty (a * e α)
    refine (Metric.hausdorffDist_le_of_mem_dist hB_nonneg (fun z hz ↦ ⟨f a, rfl, ?_⟩)
      (fun w hw ↦ ⟨w₀, hw₀, ?_⟩)).trans_lt hα
    · exact hdiff_bound z hz
    · rw [Set.mem_singleton_iff.mp hw, dist_comm]
      exact hdiff_bound w₀ hw₀

universe u

/-- Every pure state `f` of a unital $C^*$-algebra `A` admits a decreasing net `(e α)` of
positive unit-norm elements with `f (e α) = 1` that excises `f` and satisfies
$d_H(V_0(a e_\alpha), \{f(a)\}) \to 0$ for every $a \in A$. -/
theorem exists_excising_net_tendsto_hausdorffDist_algMaxNumericalRange {A : Type u} [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] {f : WeakDual ℂ A}
    (hf : f ∈ extremePoints ℝ (TauCeti.stateSpace A)) :
    ∃ (Λ : Type u) (_ : Preorder Λ) (_ : IsDirected Λ (· ≤ ·)) (_ : Nonempty Λ) (e : Λ → A),
      Antitone e ∧ (∀ α : Λ, f (e α) = 1) ∧ IsExcisingNet f e ∧
        ∀ a : A, Tendsto (fun α : Λ ↦ Metric.hausdorffDist (algMaxNumericalRange (a * e α)) {f a})
          atTop (𝓝 0) := by
  obtain ⟨Λ, hpre, hdir, hne, e, he_anti, hfe, he_exc⟩ := exists_excising_net_of_pureState hf
  exact ⟨Λ, hpre, hdir, hne, e, he_anti, hfe, he_exc, fun a ↦
    algMaxNumericalRange_tendsto_singleton_of_isExcisingNet hf.1 he_exc a⟩

end ExcisionHausdorff

/-! ### Proposition 2.3: Separation by Maximal Numerical Ranges of Products -/

section ProductSeparation

/-- If two elements `a, b` of a unital complex $C^*$-algebra `A` satisfy
$V_0(a x) = V_0(b x)$ for all $x \in A$, then `a = b`. -/
theorem eq_of_algMaxNumericalRange_mul_eq {A : Type*} [CStarAlgebra A] {a b : A}
    (h : ∀ x : A, algMaxNumericalRange (a * x) = algMaxNumericalRange (b * x)) : a = b := by
  rcases subsingleton_or_nontrivial A with hsub | hnt
  · exact Subsingleton.elim a b
  · let _ : PartialOrder A := CStarAlgebra.spectralOrder A
    let _ : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
    have h_pure : ∀ f ∈ extremePoints ℝ (TauCeti.stateSpace A), f (a - b) = 0 := by
      intro f hf
      obtain ⟨Λ, _, _, _, e, _, _, he_exc, hlim⟩ :=
        exists_excising_net_tendsto_hausdorffDist_algMaxNumericalRange hf
      have hlima := hlim a
      have hlimb := hlim b
      have heq_set : ∀ α : Λ, algMaxNumericalRange (a * e α) = algMaxNumericalRange (b * e α) :=
        fun α ↦ h (e α)
      have hdist_le : ∀ α : Λ, dist (f a) (f b) ≤
          Metric.hausdorffDist (algMaxNumericalRange (a * e α)) {f a} +
            Metric.hausdorffDist (algMaxNumericalRange (b * e α)) {f b} := fun α ↦ by
        have hne_a : (algMaxNumericalRange (a * e α)).Nonempty :=
          algMaxNumericalRange_nonempty (a * e α)
        have hbd_a : Bornology.IsBounded (algMaxNumericalRange (a * e α)) :=
          (isCompact_algMaxNumericalRange (a * e α)).isBounded
        have hfin : Metric.hausdorffEDist ({f a} : Set ℂ) (algMaxNumericalRange (a * e α)) ≠ ⊤ :=
          Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded (Set.singleton_nonempty _) hne_a
            Bornology.isBounded_singleton hbd_a
        have htri := Metric.hausdorffDist_triangle hfin (u := {f b})
        rw [Metric.hausdorffDist_singleton] at htri
        rw [Metric.hausdorffDist_comm (s := {f a})] at htri
        nth_rw 2 [heq_set α] at htri
        exact htri
      have hsum_lim : Tendsto (fun α : Λ ↦
          Metric.hausdorffDist (algMaxNumericalRange (a * e α)) {f a} +
            Metric.hausdorffDist (algMaxNumericalRange (b * e α)) {f b}) atTop (𝓝 0) := by
        simpa using hlima.add hlimb
      have hdist0 : dist (f a) (f b) ≤ 0 := ge_of_tendsto hsum_lim (Eventually.of_forall hdist_le)
      have hfab : f a = f b := dist_le_zero.mp hdist0
      change (WeakDual.toStrongDual f) (a - b) = 0
      rw [map_sub, WeakDual.toStrongDual_apply, WeakDual.toStrongDual_apply, hfab, sub_self]
    let d : A := a - b
    let x : A := (realPart d : A)
    let y : A := (imaginaryPart d : A)
    have hxy : d = x + Complex.I • y := (realPart_add_I_smul_imaginaryPart d).symm
    have hx_sa : IsSelfAdjoint x := (realPart d).2
    have hy_sa : IsSelfAdjoint y := (imaginaryPart d).2
    have hsum_pure : ∀ f ∈ extremePoints ℝ (TauCeti.stateSpace A),
        f x + Complex.I * f y = 0 := fun f hf ↦ by
      have hfd : f (x + Complex.I • y) = 0 := hxy ▸ h_pure f hf
      rw [← WeakDual.toStrongDual_apply, map_add, map_smul, WeakDual.toStrongDual_apply,
        WeakDual.toStrongDual_apply, smul_eq_mul] at hfd
      exact hfd
    have hx0 : ∀ f ∈ extremePoints ℝ (TauCeti.stateSpace A), f x = 0 := fun f hf ↦ by
      have hre_im : (f x).im = 0 :=
        TauCeti.isSelfAdjoint_iff_forall_extremePoints_im_eq_zero.mp hx_sa f hf
      have him_im : (f y).im = 0 :=
        TauCeti.isSelfAdjoint_iff_forall_extremePoints_im_eq_zero.mp hy_sa f hf
      have hre : (f x).re = 0 := by
        have := congrArg Complex.re (hsum_pure f hf)
        simpa [him_im] using this
      exact Complex.ext hre hre_im
    have hy0 : ∀ f ∈ extremePoints ℝ (TauCeti.stateSpace A), f y = 0 := fun f hf ↦ by
      have him_im : (f y).im = 0 :=
        TauCeti.isSelfAdjoint_iff_forall_extremePoints_im_eq_zero.mp hy_sa f hf
      have hre : (f y).re = 0 := by
        have hfx0 := hx0 f hf
        have := congrArg Complex.im (hsum_pure f hf)
        simpa [hfx0] using this
      exact Complex.ext hre him_im
    have : IsStarNormal x := hx_sa.isStarNormal
    have : IsStarNormal y := hy_sa.isStarNormal
    obtain ⟨fx, hfx, hnormx⟩ := TauCeti.exists_mem_extremePoints_stateSpace_norm_eq x
    obtain ⟨fy, hfy, hnormy⟩ := TauCeti.exists_mem_extremePoints_stateSpace_norm_eq y
    have hx_eq : x = 0 := norm_eq_zero.mp (by rw [← hnormx, hx0 fx hfx, norm_zero])
    have hy_eq : y = 0 := norm_eq_zero.mp (by rw [← hnormy, hy0 fy hfy, norm_zero])
    have hd0 : a - b = 0 := by change d = 0; rw [hxy, hx_eq, hy_eq, smul_zero, add_zero]
    exact sub_eq_zero.mp hd0

end ProductSeparation

end CStarAlgebra

/-! ### Proposition 2.4: Extreme Quadratic Values on Positive Operators -/

namespace ContinuousLinearMap

open _root_.ContinuousLinearMap

section ExtremeEigenvector

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- If $T \in \mathcal{B}(H)$ satisfies $T \le r I$ for some $r \in \mathbb{R}$, and $x \in H$
satisfies $\|x\| = 1$ and $\langle x, T x \rangle = r$, then $T x = r x$. -/
theorem apply_eq_smul_of_le_smul_one_of_inner_eq {T : H →L[ℂ] H} {r : ℝ}
    (hTr : T ≤ (r : ℂ) • (1 : H →L[ℂ] H)) {x : H} (hx : ‖x‖ = 1)
    (hinner : ⟪x, T x⟫_ℂ = (r : ℂ)) : T x = (r : ℂ) • x := by
  let P : H →L[ℂ] H := (r : ℂ) • (1 : H →L[ℂ] H) - T
  have hP0 : 0 ≤ P := sub_nonneg.mpr hTr
  let S : H →L[ℂ] H := CFC.sqrt P
  have hS_sq : S * S = P := CFC.sqrt_mul_sqrt_self P hP0
  have hS_sa : IsSelfAdjoint S := (CFC.sqrt_nonneg P).isSelfAdjoint
  have hPx_inner : ⟪x, P x⟫_ℂ = 0 := by
    rw [sub_apply, smul_apply, ContinuousLinearMap.one_def, id_apply, inner_sub_right,
      inner_smul_right, inner_self_eq_norm_sq_to_K, hx, RCLike.ofReal_one, one_pow, mul_one,
      hinner, sub_self]
  have hSx_norm : ‖S x‖ ^ 2 = 0 := by
    have hsq : ((‖S x‖ ^ 2 : ℝ) : ℂ) = 0 := by
      calc ((‖S x‖ ^ 2 : ℝ) : ℂ) = ⟪S x, S x⟫_ℂ := by
            rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
        _ = ⟪x, (S * S) x⟫_ℂ := by
            change ⟪S x, S x⟫_ℂ = ⟪x, S (S x)⟫_ℂ
            rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
              hS_sa.star_eq]
        _ = ⟪x, P x⟫_ℂ := by rw [hS_sq]
        _ = 0 := hPx_inner
    exact Complex.ofReal_eq_zero.mp hsq
  have hSx0 : S x = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hSx_norm)
  have hPx0 : P x = 0 := by
    calc P x = (S * S) x := by rw [hS_sq]
      _ = S (S x) := rfl
      _ = 0 := by rw [hSx0, map_zero]
  have hsub : (r : ℂ) • x - T x = 0 := by
    simpa [P, ContinuousLinearMap.one_def] using hPx0
  exact (sub_eq_zero.mp hsub).symm

end ExtremeEigenvector

end ContinuousLinearMap

/-! ### Proposition 2.5: Self-Adjointness of Involutions with Non-Zero Maximal Range -/

namespace CStarAlgebra

open _root_.CStarAlgebra

section InvolutionSelfAdjoint

/-- If an element `a` of a unital $C^*$-algebra `A` satisfies $a^2 = 1$ and $V_0(a) \ne \{0\}$,
then `a` is self-adjoint (`IsSelfAdjoint a`). -/
theorem isSelfAdjoint_of_sq_eq_one_of_algMaxNumericalRange_ne_singleton_zero {A : Type*}
    [CStarAlgebra A] {a : A} (ha2 : a ^ 2 = 1) (hV0 : algMaxNumericalRange a ≠ {0}) :
    IsSelfAdjoint a := by
  rcases subsingleton_or_nontrivial A with hsub | hnt
  · rw [Subsingleton.elim a 0]; exact IsSelfAdjoint.zero A
  · have haa : a * a = 1 := by simpa [sq] using ha2
    have hnorm_ge : 1 ≤ ‖a‖ := by
      have h1 : (1 : ℝ) ≤ ‖a‖ * ‖a‖ := by
        calc (1 : ℝ) = ‖(1 : A)‖ := norm_one.symm
          _ = ‖a * a‖ := by rw [haa]
          _ ≤ ‖a‖ * ‖a‖ := norm_mul_le a a
      nlinarith [norm_nonneg a]
    rcases eq_or_lt_of_le hnorm_ge with hnorm1 | hnorm_gt
    · have hnorm_eq : ‖a‖ = 1 := hnorm1.symm
      let h : A := star a * a
      let hinv : A := a * star a
      have hh_inv : h * hinv = 1 := by
        calc (star a * a) * (a * star a) = star a * (a * a) * star a := by simp only [mul_assoc]
          _ = star a * star a := by rw [haa, mul_one]
          _ = star (a * a) := (star_mul a a).symm
          _ = 1 := by rw [haa, star_one]
      have hinv_h : hinv * h = 1 := by
        calc (a * star a) * (star a * a) = a * (star a * star a) * a := by simp only [mul_assoc]
          _ = a * star (a * a) * a := by rw [← star_mul a a]
          _ = a * star (1 : A) * a := by rw [haa]
          _ = a * a := by rw [star_one, mul_one]
          _ = 1 := haa
      have hh_unit : IsUnit h := ⟨⟨h, hinv, hh_inv, hinv_h⟩, rfl⟩
      have hh_norm : ‖h‖ = 1 := by
        rw [show h = star a * a from rfl, CStarRing.norm_star_mul_self, hnorm_eq, mul_one]
      have hhinv_norm : ‖hinv‖ = 1 := by
        rw [show hinv = star (star a) * star a from by rw [star_star],
          CStarRing.norm_star_mul_self, norm_star, hnorm_eq, mul_one]
      let _ : PartialOrder A := CStarAlgebra.spectralOrder A
      have _ : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
      have hh_nonneg : 0 ≤ h := star_mul_self_nonneg a
      have hhinv_nonneg : 0 ≤ hinv := mul_star_self_nonneg a
      have hspec : spectrum ℝ h ⊆ {1} := by
        intro t ht
        have ht_nn : 0 ≤ t := spectrum_nonneg_of_nonneg hh_nonneg ht
        have ht_le : t ≤ 1 := by
          have h1 : |t| ≤ ‖h‖ := by
            simpa only [Real.norm_eq_abs] using
              IsometricContinuousFunctionalCalculus.norm_spectrum_le h ht hh_nonneg.isSelfAdjoint
          exact (abs_le.mp (h1.trans_eq hh_norm)).2
        have ht_ne : t ≠ 0 := fun ht0 ↦ by
          subst ht0
          exact spectrum.zero_notMem ℝ hh_unit ht
        have htinv_mem : t⁻¹ ∈ spectrum ℝ hinv := by
          rw [spectrum.mem_iff] at ht ⊢
          intro hunit
          apply ht
          have heq : algebraMap ℝ A t - h = -(t • ((algebraMap ℝ A t⁻¹ - hinv) * h)) := by
            rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, sub_mul,
              smul_mul_assoc, one_mul, hinv_h, smul_sub, smul_smul, mul_inv_cancel₀ ht_ne,
              one_smul, neg_sub]
          rw [heq]
          exact ((hunit.mul hh_unit).smul (Units.mk0 t ht_ne)).neg
        have htinv_le : t⁻¹ ≤ 1 := by
          have h1 : |t⁻¹| ≤ ‖hinv‖ := by
            simpa only [Real.norm_eq_abs] using
              IsometricContinuousFunctionalCalculus.norm_spectrum_le hinv htinv_mem
                hhinv_nonneg.isSelfAdjoint
          exact (abs_le.mp (h1.trans_eq hhinv_norm)).2
        have ht_pos : 0 < t := lt_of_le_of_ne ht_nn ht_ne.symm
        have ht_ge : 1 ≤ t := (inv_le_one₀ ht_pos).mp htinv_le
        exact Set.mem_singleton_iff.mpr (le_antisymm ht_le ht_ge)
      have hh_one : h = 1 := by
        simpa using CFC.eq_algebraMap_of_spectrum_subset_singleton h 1 hspec hh_nonneg.isSelfAdjoint
      change star a = a
      calc star a = (star a * a) * a := by rw [mul_assoc, haa, mul_one]
        _ = h * a := rfl
        _ = a := by rw [hh_one, one_mul]
    · exfalso
      apply hV0
      refine Set.eq_singleton_iff_nonempty_unique_mem.mpr ⟨algMaxNumericalRange_nonempty a, ?_⟩
      rintro z ⟨f, hf, rfl⟩
      let _ : PartialOrder A := CStarAlgebra.spectralOrder A
      have _ : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
      have hf_state : f ∈ TauCeti.stateSpace A := stateSpace_of_mem_algStateSpace hf.1
      let ω := TauCeti.stateToPositiveLinearMap f hf_state
      let π := ω.gnsStarAlgHom
      let e : ω.GNS := ω.gnsVector
      have hω1 : ω 1 = 1 := TauCeti.map_one_of_mem_stateSpace hf_state
      have he_norm : ‖e‖ = 1 := ω.norm_gnsVector hω1
      have _ : Nontrivial (ω.GNS →L[ℂ] ω.GNS) := ⟨⟨1, 0, fun h ↦ by
        have hv := DFunLike.congr_fun h e
        rw [ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply, zero_apply] at hv
        rw [hv, norm_zero] at he_norm
        exact zero_ne_one he_norm⟩⟩
      have hπaa_nn : 0 ≤ (π a).adjoint * π a := by
        rw [← ContinuousLinearMap.star_eq_adjoint, ← map_star, ← map_mul]
        exact map_nonneg π (star_mul_self_nonneg a)
      have hπaa_le : (π a).adjoint * π a ≤ ((‖a‖ ^ 2 : ℝ) : ℂ) • (1 : ω.GNS →L[ℂ] ω.GNS) := by
        have hnorm_le : ‖(π a).adjoint * π a‖ ≤ ‖a‖ ^ 2 := by
          rw [← ContinuousLinearMap.star_eq_adjoint, ← map_star, ← map_mul]
          calc ‖π (star a * a)‖ ≤ ‖star a * a‖ :=
                NonUnitalStarAlgHom.norm_apply_le π.toNonUnitalStarAlgHom _
            _ = ‖a‖ ^ 2 := by rw [CStarRing.norm_star_mul_self, sq]
        have h1 : (π a).adjoint * π a ≤ algebraMap ℝ (ω.GNS →L[ℂ] ω.GNS) ‖(π a).adjoint * π a‖ :=
          hπaa_nn.isSelfAdjoint.le_algebraMap_norm_self
        have h2 : algebraMap ℝ (ω.GNS →L[ℂ] ω.GNS) ‖(π a).adjoint * π a‖ ≤
            algebraMap ℝ (ω.GNS →L[ℂ] ω.GNS) (‖a‖ ^ 2) :=
          algebraMap_le_algebraMap.mpr hnorm_le
        have h12 := h1.trans h2
        rw [IsScalarTower.algebraMap_apply ℝ ℂ (ω.GNS →L[ℂ] ω.GNS),
          Algebra.algebraMap_eq_smul_one] at h12
        exact h12
      have hinner_eq : ⟪e, ((π a).adjoint * π a) e⟫_ℂ = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
        rw [← ContinuousLinearMap.star_eq_adjoint, ← map_star, ← map_mul]
        have hval : ⟪e, π (star a * a) e⟫_ℂ = ω (star a * a) := by
          change ⟪ω.gnsVector, ω.gnsStarAlgHom (star a * a) ω.gnsVector⟫_ℂ = ω (star a * a)
          have happly : ω.gnsStarAlgHom (star a * a) ω.gnsVector =
              (ω.toPreGNS (star a * a) : ω.GNS) := by
            simp [PositiveLinearMap.gnsStarAlgHom]
          rw [happly, ω.inner_gnsVector_coe (star a * a)]
        rw [hval]
        exact hf.2
      have heig := ContinuousLinearMap.apply_eq_smul_of_le_smul_one_of_inner_eq
        hπaa_le he_norm hinner_eq
      have hπa2 : π a (π a e) = e := by
        change (π a * π a) e = e
        rw [← map_mul, haa, map_one, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply]
      have hfa_eq : f a = ((‖a‖ ^ 2 : ℝ) : ℂ) * star (f a) := by
        have h1 : f a = ⟪e, π a e⟫_ℂ := by
          change ω a = ⟪ω.gnsVector, ω.gnsStarAlgHom a ω.gnsVector⟫_ℂ
          have happly : ω.gnsStarAlgHom a ω.gnsVector = (ω.toPreGNS a : ω.GNS) := by
            simp [PositiveLinearMap.gnsStarAlgHom]
          rw [happly, ω.inner_gnsVector_coe a]
        calc f a = ⟪e, π a e⟫_ℂ := h1
          _ = ⟪π a (π a e), π a e⟫_ℂ := by rw [hπa2]
          _ = ⟪π a e, ((π a).adjoint * π a) e⟫_ℂ :=
              (ContinuousLinearMap.adjoint_inner_right (π a) (π a e) (π a e)).symm
          _ = ⟪π a e, ((‖a‖ ^ 2 : ℝ) : ℂ) • e⟫_ℂ := by rw [heig]
          _ = ((‖a‖ ^ 2 : ℝ) : ℂ) * ⟪π a e, e⟫_ℂ := inner_smul_right _ _ _
          _ = ((‖a‖ ^ 2 : ℝ) : ℂ) * star ⟪e, π a e⟫_ℂ := by rw [← inner_conj_symm]; rfl
          _ = ((‖a‖ ^ 2 : ℝ) : ℂ) * star (f a) := by rw [← h1]
      have hnorm_eq : ‖f a‖ = ‖a‖ ^ 2 * ‖f a‖ := by
        calc ‖f a‖ = ‖((‖a‖ ^ 2 : ℝ) : ℂ) * star (f a)‖ := congrArg norm hfa_eq
          _ = ‖a‖ ^ 2 * ‖f a‖ := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), norm_star]
      have hsq_gt : 1 < ‖a‖ ^ 2 := one_lt_pow₀ hnorm_gt two_ne_zero
      have hfa_norm0 : ‖f a‖ = 0 := by nlinarith [hsq_gt, norm_nonneg (f a)]
      exact norm_eq_zero.mp hfa_norm0

end InvolutionSelfAdjoint

/-! ### Proposition 2.6: Maximal Numerical Range of Hyponormal and Positive Elements -/

section HyponormalAndPositive

/-- An element `a` of an ordered unital $C^*$-algebra `A` is *hyponormal* if $a a^* \le a^* a$. -/
def IsHyponormal {A : Type*} [CStarAlgebra A] [PartialOrder A] (a : A) : Prop :=
  a * star a ≤ star a * a

/-- Definitional unfolding of `CStarAlgebra.IsHyponormal`. -/
theorem isHyponormal_def {A : Type*} [CStarAlgebra A] [PartialOrder A] (a : A) :
    IsHyponormal a = (a * star a ≤ star a * a) := rfl

/-- Characterization of `CStarAlgebra.IsHyponormal`. -/
@[simp, grind =]
theorem isHyponormal_iff {A : Type*} [CStarAlgebra A] [PartialOrder A] {a : A} :
    IsHyponormal a ↔ a * star a ≤ star a * a := Iff.rfl

/-- Every normal element of a $C^*$-algebra is hyponormal. -/
theorem isHyponormal_of_isStarNormal {A : Type*} [CStarAlgebra A] [PartialOrder A]
    {a : A} [ha : IsStarNormal a] : IsHyponormal a :=
  le_of_eq ha.star_comm_self.eq.symm

/-- Every self-adjoint element of a $C^*$-algebra is hyponormal. -/
theorem isHyponormal_of_isSelfAdjoint {A : Type*} [CStarAlgebra A] [PartialOrder A]
    {a : A} (ha : IsSelfAdjoint a) : IsHyponormal a := by
  have := ha.isStarNormal
  exact isHyponormal_of_isStarNormal

/-- The norm-attaining subset of the spectrum $\sigma_n(a) = \{\lambda \in \sigma(a) :
\|\lambda\| = \|a\|\}$. -/
def spectralNormSet {A : Type*} [CStarAlgebra A] (a : A) : Set ℂ :=
  {z ∈ spectrum ℂ a | ‖z‖ = ‖a‖}

/-- Definitional unfolding of `CStarAlgebra.spectralNormSet`. -/
theorem spectralNormSet_def {A : Type*} [CStarAlgebra A] (a : A) :
    spectralNormSet a = {z ∈ spectrum ℂ a | ‖z‖ = ‖a‖} := rfl

/-- Membership characterization for `CStarAlgebra.spectralNormSet`. -/
@[simp, grind =]
theorem mem_spectralNormSet_iff {A : Type*} [CStarAlgebra A] {a : A} {z : ℂ} :
    z ∈ spectralNormSet a ↔ z ∈ spectrum ℂ a ∧ ‖z‖ = ‖a‖ := Iff.rfl

private lemma IsHyponormal.add_smul_one {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {a : A} (ha : IsHyponormal a) (c : ℂ) :
    IsHyponormal (a + c • (1 : A)) := by
  rw [isHyponormal_iff] at ha ⊢
  have hdiff : star (a + c • (1 : A)) * (a + c • (1 : A)) -
      (a + c • (1 : A)) * star (a + c • (1 : A)) = star a * a - a * star a := by
    rw [star_add, star_smul, star_one]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul, one_mul,
      mul_one, mul_comm (star c) c]
    abel
  rw [← sub_nonneg, hdiff, sub_nonneg]
  exact ha

private lemma IsHyponormal.smul {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {a : A} (ha : IsHyponormal a) (c : ℂ) : IsHyponormal (c • a) := by
  rw [isHyponormal_iff] at ha ⊢
  have heq : (c • a) * star (c • a) = (‖c‖ ^ 2 : ℝ) • (a * star a) := by
    rw [star_smul, smul_mul_assoc, mul_smul_comm, smul_smul, ← Complex.coe_smul,
      RCLike.star_def, Complex.mul_conj', Complex.ofReal_pow]
  have heq2 : star (c • a) * (c • a) = (‖c‖ ^ 2 : ℝ) • (star a * a) := by
    rw [star_smul, smul_mul_assoc, mul_smul_comm, smul_smul, ← Complex.coe_smul,
      RCLike.star_def, Complex.conj_mul', Complex.ofReal_pow]
  rw [heq, heq2]
  exact smul_le_smul_of_nonneg_left ha (sq_nonneg ‖c‖)

private lemma isClosed_spectralNormSet {A : Type*} [CStarAlgebra A] (a : A) :
    IsClosed (spectralNormSet a) :=
  (spectrum.isClosed a).inter (isClosed_eq continuous_norm continuous_const)

private lemma isCompact_spectralNormSet {A : Type*} [CStarAlgebra A] (a : A) :
    IsCompact (spectralNormSet a) :=
  (spectrum.isCompact a).of_isClosed_subset (isClosed_spectralNormSet a) fun _ h ↦ h.1

private lemma eq_of_clusterPt_eval_prop {A : Type*} [CStarAlgebra A] {φ : ℕ → WeakDual ℂ A}
    {f : WeakDual ℂ A} (hf : ClusterPt f (Filter.map φ Filter.atTop))
    {a : A} {c : ℂ} (htend : Tendsto (fun n ↦ φ n a) atTop (𝓝 c)) : f a = c := by
  have hcl : ClusterPt (f a) (Filter.map (fun n ↦ φ n a) atTop) :=
    hf.map (WeakDual.eval_continuous a).continuousAt tendsto_map
  have hle : 𝓝 (f a) ⊓ Filter.map (fun n ↦ φ n a) atTop ≤ 𝓝 (f a) ⊓ 𝓝 c :=
    inf_le_inf_left _ htend
  have hne : (𝓝 (f a) ⊓ 𝓝 c).NeBot := hcl.neBot.mono hle
  exact eq_of_nhds_neBot hne

private lemma exists_approx_eigenvector_of_one_mem_spectrum_norm_eq_one {A : Type*} [CStarAlgebra A]
    {b : A} (hb_norm : ‖b‖ = 1) (hb_spec1 : (1 : ℂ) ∈ spectrum ℂ b) (n : ℕ) :
    ∃ x : A, ‖x‖ = 1 ∧ ‖(b - 1) * x‖ ≤ 2 / ((n : ℝ) + 1) := by
  have _ : Nontrivial A :=
    ⟨⟨b, 0, fun hb0 ↦ by rw [hb0, norm_zero] at hb_norm; exact zero_ne_one hb_norm⟩⟩
  let t : ℝ := 1 / ((n : ℝ) + 1)
  have ht_pos : 0 < t := by positivity
  let μ : ℂ := 1 + (t : ℂ)
  have hμ_norm : 1 < ‖μ‖ := by
    rw [show μ = (((1 + t : ℝ) : ℂ)) from by push_cast; rfl, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    linarith
  have hμ_not : μ ∉ spectrum ℂ b := fun hmem ↦
    hμ_norm.not_ge ((spectrum.norm_le_norm_of_mem hmem).trans_eq hb_norm)
  rw [spectrum.mem_iff, not_not] at hμ_not
  obtain ⟨u, hu⟩ := hμ_not
  let c : A := ↑(u⁻¹)
  have hcu : (algebraMap ℂ A μ - b) * c = 1 := by rw [← hu]; simp [c]
  have hc_ge : 1 / t ≤ ‖c‖ := by
    by_contra hlt
    push Not at hlt
    have htc_lt : ‖(t : ℂ) • c‖ < 1 := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
      exact (lt_div_iff₀' ht_pos).mp (by simpa [one_div] using hlt)
    have hunit1 : IsUnit (1 - (t : ℂ) • c) := isUnit_one_sub_of_norm_lt_one htc_lt
    have heq : (algebraMap ℂ A μ - b) * (1 - (t : ℂ) • c) = algebraMap ℂ A 1 - b := by
      calc (algebraMap ℂ A μ - b) * (1 - (t : ℂ) • c)
          = (algebraMap ℂ A μ - b) - (t : ℂ) • ((algebraMap ℂ A μ - b) * c) := by
            rw [mul_sub, mul_one, mul_smul_comm]
        _ = (algebraMap ℂ A μ - b) - (t : ℂ) • (1 : A) := by rw [hcu]
        _ = algebraMap ℂ A 1 - b := by
            dsimp only [μ]
            rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, add_smul, one_smul]
            abel
    have hunit : IsUnit (algebraMap ℂ A 1 - b) := by
      rw [← heq]
      refine IsUnit.mul ?_ hunit1
      rw [← hu]
      exact u.isUnit
    exact hb_spec1 hunit
  have hc_pos : 0 < ‖c‖ := (by positivity : 0 < 1 / t).trans_le hc_ge
  let x : A := ((‖c‖⁻¹ : ℝ) : ℂ) • c
  have hx_norm : ‖x‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hc_pos.le),
      inv_mul_cancel₀ hc_pos.ne']
  have hbx : (b - 1) * x = ((t : ℂ) • x) - ((‖c‖⁻¹ : ℝ) : ℂ) • (1 : A) := by
    have h1 : (b - algebraMap ℂ A μ) * c = -1 := by
      calc (b - algebraMap ℂ A μ) * c = -((algebraMap ℂ A μ - b) * c) := by noncomm_ring
        _ = -1 := by rw [hcu]
    have hsub : b - (1 : A) = (b - algebraMap ℂ A μ) + (t : ℂ) • (1 : A) := by
      dsimp only [μ]
      rw [Algebra.algebraMap_eq_smul_one, add_smul, one_smul]
      abel
    calc (b - 1) * x
        = ((b - algebraMap ℂ A μ) + (t : ℂ) • (1 : A)) * (((‖c‖⁻¹ : ℝ) : ℂ) • c) := by rw [hsub]
      _ = ((‖c‖⁻¹ : ℝ) : ℂ) • ((b - algebraMap ℂ A μ) * c) +
            (t : ℂ) • (((‖c‖⁻¹ : ℝ) : ℂ) • c) := by
          rw [add_mul, mul_smul_comm, smul_mul_assoc, one_mul]
      _ = ((t : ℂ) • x) - ((‖c‖⁻¹ : ℝ) : ℂ) • (1 : A) := by
          rw [h1, smul_neg]
          change -(((‖c‖⁻¹ : ℝ) : ℂ) • (1 : A)) + (t : ℂ) • x = _
          abel
  have hbx_norm : ‖(b - 1) * x‖ ≤ 2 / ((n : ℝ) + 1) := by
    rw [hbx]
    have hn1 : ‖(t : ℂ) • x‖ = t := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le, hx_norm, mul_one]
    have hn2 : ‖((‖c‖⁻¹ : ℝ) : ℂ) • (1 : A)‖ ≤ t := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hc_pos.le),
        norm_one, mul_one]
      exact inv_le_of_inv_le₀ ht_pos (by simpa [one_div] using hc_ge)
    calc ‖(t : ℂ) • x - ((‖c‖⁻¹ : ℝ) : ℂ) • (1 : A)‖
        ≤ ‖(t : ℂ) • x‖ + ‖((‖c‖⁻¹ : ℝ) : ℂ) • (1 : A)‖ := norm_sub_le _ _
      _ ≤ t + t := add_le_add hn1.le hn2
      _ = 2 / ((n : ℝ) + 1) := by simp [t]; ring
  exact ⟨x, hx_norm, hbx_norm⟩

/-- For every element `a` of a unital $C^*$-algebra `A`, $\sigma_n(a) \subseteq V_0(a)$. -/
theorem spectralNormSet_subset_algMaxNumericalRange {A : Type*} [CStarAlgebra A] (a : A) :
    spectralNormSet a ⊆ algMaxNumericalRange a := by
  intro lam hlam
  have _ : Nontrivial A := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    simpa [spectrum.of_subsingleton] using hlam.1
  let _ : PartialOrder A := CStarAlgebra.spectralOrder A
  have _ : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  rcases eq_or_ne a 0 with rfl | ha0
  · obtain ⟨f, hf⟩ := TauCeti.stateSpace_nonempty (A := A)
    have hlam0 : lam = 0 := norm_eq_zero.mp (hlam.2.trans norm_zero)
    subst hlam0
    refine mem_algMaxNumericalRange_iff.mpr ⟨f, ⟨algStateSpace_of_mem_stateSpace hf, ?_⟩,
      map_zero (WeakDual.toStrongDual f)⟩
    simp
  · have ha_norm_ne : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr ha0
    have hlam_ne : lam ≠ 0 := norm_ne_zero_iff.mp (by rw [hlam.2]; exact ha_norm_ne)
    let b : A := lam⁻¹ • a
    have hb_norm : ‖b‖ = 1 := by
      rw [norm_smul, norm_inv, hlam.2, inv_mul_cancel₀ ha_norm_ne]
    have hb_spec1 : (1 : ℂ) ∈ spectrum ℂ b := by
      have hlam1 := hlam.1
      rw [spectrum.mem_iff] at hlam1 ⊢
      intro hu
      apply hlam1
      have heq : algebraMap ℂ A lam - a = lam • (algebraMap ℂ A 1 - b) := by
        simp [b, Algebra.algebraMap_eq_smul_one, smul_sub, smul_smul, hlam_ne]
      rw [heq]
      exact hu.smul (Units.mk0 lam hlam_ne)
    have hseq : ∀ n : ℕ, ∃ x : A, ‖x‖ = 1 ∧ ‖(b - 1) * x‖ ≤ 2 / ((n : ℝ) + 1) :=
      exists_approx_eigenvector_of_one_mem_spectrum_norm_eq_one hb_norm hb_spec1
    choose x hx_norm hbx_norm using hseq
    have hg_ex : ∀ n : ℕ, ∃ g ∈ extremePoints ℝ (TauCeti.stateSpace A),
        g (star (x n) * x n) = ((‖x n‖ ^ 2 : ℝ) : ℂ) := fun n ↦ by
      simpa [Complex.ofReal_pow] using
        TauCeti.exists_mem_extremePoints_stateSpace_star_mul_self (x n)
    choose g hg_pure hg_val using hg_ex
    let φ : ℕ → WeakDual ℂ A := fun n ↦ StrongDual.toWeakDual
      { toFun := fun y ↦ g n (star (x n) * y * x n)
        map_add' := fun y z ↦ by
          change (WeakDual.toStrongDual (g n)) _ = _
          rw [mul_add, add_mul, map_add]
          rfl
        map_smul' := fun c y ↦ by
          change (WeakDual.toStrongDual (g n)) _ = _
          rw [mul_smul_comm, smul_mul_assoc, map_smul]
          rfl
        cont := by
          have hc1 : Continuous fun y : A ↦ star (x n) * y * x n :=
            (continuous_const.mul continuous_id).mul continuous_const
          exact (WeakDual.toStrongDual (g n)).continuous.comp hc1 }
    have hφ_state : ∀ n : ℕ, φ n ∈ TauCeti.stateSpace A := fun n ↦ by
      rw [TauCeti.mem_stateSpace_iff_map_one]
      refine ⟨fun y hy ↦ ?_, ?_⟩
      · obtain ⟨z, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hy
        have heq : star (x n) * (star z * z) * x n = star (z * x n) * (z * x n) := by
          rw [star_mul]; simp only [mul_assoc]
        change 0 ≤ g n (star (x n) * (star z * z) * x n)
        rw [heq]
        exact TauCeti.map_nonneg_of_mem_stateSpace (hg_pure n).1 (star_mul_self_nonneg _)
      · change g n (star (x n) * 1 * x n) = 1
        rw [mul_one, hg_val n, hx_norm n, one_pow, Complex.ofReal_one]
    have hle : Filter.map φ atTop ≤ 𝓟 (TauCeti.stateSpace A) :=
      Filter.le_principal_iff.mpr (Filter.mem_map.mpr (Eventually.of_forall hφ_state))
    obtain ⟨f, hf_state, hf_cl⟩ := TauCeti.isCompact_stateSpace.exists_clusterPt hle
    have hfb_tend : Tendsto (fun n ↦ φ n b) atTop (𝓝 1) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt (half_pos hε)
      refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
      have hn_lt : 2 / ((n : ℝ) + 1) < ε := by
        have h1 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)
        calc 2 / ((n : ℝ) + 1) = 2 * (1 / ((n : ℝ) + 1)) := by ring
          _ ≤ 2 * (1 / ((N : ℝ) + 1)) := by linarith
          _ < 2 * (ε / 2) := by linarith
          _ = ε := by ring
      have hsub1 : φ n b - 1 = g n (star (x n) * ((b - 1) * x n)) := by
        have h1 : φ n 1 = 1 := TauCeti.map_one_of_mem_stateSpace (hφ_state n)
        rw [← h1]
        change g n (star (x n) * b * x n) - g n (star (x n) * 1 * x n) = _
        rw [← WeakDual.toStrongDual_apply (g n), ← WeakDual.toStrongDual_apply (g n),
          ← map_sub, WeakDual.toStrongDual_apply]
        congr 1; noncomm_ring
      rw [Complex.dist_eq, hsub1]
      calc ‖g n (star (x n) * ((b - 1) * x n))‖
          ≤ ‖star (x n) * ((b - 1) * x n)‖ :=
            TauCeti.norm_apply_le_of_mem_stateSpace (hg_pure n).1 _
        _ ≤ ‖star (x n)‖ * ‖(b - 1) * x n‖ := norm_mul_le _ _
        _ = 1 * ‖(b - 1) * x n‖ := by rw [norm_star, hx_norm n]
        _ ≤ 2 / ((n : ℝ) + 1) := by rw [one_mul]; exact hbx_norm n
        _ < ε := hn_lt
    have hfb : f b = 1 := eq_of_clusterPt_eval_prop hf_cl hfb_tend
    have hfbb_nn : (0 : ℂ) ≤ f (star b * b) :=
      TauCeti.map_nonneg_of_mem_stateSpace hf_state (star_mul_self_nonneg b)
    have hfbb_im : (f (star b * b)).im = 0 := (Complex.nonneg_iff.mp hfbb_nn).2.symm
    have hfbb_le : (f (star b * b)).re ≤ 1 := by
      have h1 : ‖f (star b * b)‖ ≤ 1 := by
        simpa [CStarRing.norm_star_mul_self, hb_norm] using
          TauCeti.norm_apply_le_of_mem_stateSpace hf_state (star b * b)
      exact (Complex.re_le_norm _).trans h1
    have hfbb_ge : 1 ≤ (f (star b * b)).re := by
      let ω := TauCeti.stateToPositiveLinearMap f hf_state
      have hcs := PositiveLinearMap.norm_map_star_mul_sq_le ω 1 b
      have hf1 : ω (star 1 * 1) = 1 := by
        rw [star_one, one_mul]
        exact TauCeti.map_one_of_mem_stateSpace hf_state
      have hcs' : ‖f b‖ ^ 2 ≤ ‖ω (star 1 * 1)‖ * ‖f (star b * b)‖ := by
        change ‖ω b‖ ^ 2 ≤ ‖ω (star 1 * 1)‖ * ‖ω (star b * b)‖
        simpa only [star_one, one_mul] using hcs
      rw [hfb, norm_one, one_pow, hf1, norm_one, one_mul] at hcs'
      have hre_nn : 0 ≤ (f (star b * b)).re := (Complex.nonneg_iff.mp hfbb_nn).1
      rw [show f (star b * b) = ((f (star b * b)).re : ℂ) from Complex.ext rfl hfbb_im,
        Complex.norm_real, Real.norm_of_nonneg hre_nn] at hcs'
      exact hcs'
    have hfbb_eq : f (star b * b) = 1 :=
      Complex.ext (le_antisymm hfbb_le hfbb_ge) hfbb_im
    have hba : lam • b = a := by simp [b, smul_smul, mul_inv_cancel₀ hlam_ne]
    have hfa_eq : f a = lam := by
      calc f a = f (lam • b) := by rw [hba]
        _ = lam * f b := by
            rw [← WeakDual.toStrongDual_apply, map_smul, WeakDual.toStrongDual_apply, smul_eq_mul]
        _ = lam := by rw [hfb, mul_one]
    have hfaa_eq : f (star a * a) = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
      conv_lhs => rw [← hba]
      rw [star_smul, smul_mul_assoc, mul_smul_comm, smul_smul, ← WeakDual.toStrongDual_apply,
        map_smul, WeakDual.toStrongDual_apply, hfbb_eq, smul_eq_mul, mul_one,
        RCLike.star_def, Complex.conj_mul', Complex.ofReal_pow, hlam.2]
    exact mem_algMaxNumericalRange_iff.mpr
      ⟨f, ⟨algStateSpace_of_mem_stateSpace hf_state, hfaa_eq⟩, hfa_eq⟩

private lemma spectrum_hom_subset {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    (π : A →⋆ₐ[ℂ] B) (a : A) : spectrum ℂ (π a) ⊆ spectrum ℂ a := by
  intro μ hμ
  rw [spectrum.mem_iff] at hμ ⊢
  intro hu
  apply hμ
  have hmap : algebraMap ℂ B μ - π a = π (algebraMap ℂ A μ - a) := by
    rw [map_sub, AlgHomClass.commutes]
  rw [hmap]
  exact hu.map π

private lemma isHyponormal_map_starAlgHom {A H : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) {a : A} (ha : IsHyponormal a) : (π a).IsHyponormal := by
  rw [ContinuousLinearMap.isHyponormal_iff_norm_adjoint_le]
  intro x
  have hdiff : star a * a - a * star a ≥ 0 := sub_nonneg.mpr ha
  obtain ⟨z, hz⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hdiff
  have heq : (π a).adjoint * π a - π a * (π a).adjoint = (π z).adjoint * π z := by
    rw [← ContinuousLinearMap.star_eq_adjoint, ← map_star, ← map_mul, ← map_mul, ← map_sub, hz,
      map_mul, map_star, ContinuousLinearMap.star_eq_adjoint]
  have hinner : ⟪x, ((π a).adjoint * π a - π a * (π a).adjoint) x⟫_ℂ =
      ⟪π a x, π a x⟫_ℂ - ⟪(π a).adjoint x, (π a).adjoint x⟫_ℂ := by
    rw [sub_apply, inner_sub_right]
    congr 1
    · change ⟪x, (π a).adjoint (π a x)⟫_ℂ = _
      exact ContinuousLinearMap.adjoint_inner_right (π a) x (π a x)
    · change ⟪x, (π a) ((π a).adjoint x)⟫_ℂ = _
      rw [← ContinuousLinearMap.adjoint_inner_right ((π a).adjoint) x ((π a).adjoint x),
        ContinuousLinearMap.adjoint_adjoint]
  have hz_inner : ⟪x, ((π z).adjoint * π z) x⟫_ℂ = ⟪π z x, π z x⟫_ℂ := by
    change ⟪x, (π z).adjoint (π z x)⟫_ℂ = _
    exact ContinuousLinearMap.adjoint_inner_right (π z) x (π z x)
  have hnn : 0 ≤ (⟪π a x, π a x⟫_ℂ - ⟪(π a).adjoint x, (π a).adjoint x⟫_ℂ).re := by
    rw [← hinner, heq, hz_inner]
    change 0 ≤ RCLike.re ⟪π z x, π z x⟫_ℂ
    rw [inner_self_eq_norm_sq]
    exact sq_nonneg _
  rw [Complex.sub_re] at hnn
  have h1 : (⟪π a x, π a x⟫_ℂ).re = ‖π a x‖ ^ 2 := by
    change RCLike.re ⟪π a x, π a x⟫_ℂ = _; exact inner_self_eq_norm_sq _
  have h2 : (⟪(π a).adjoint x, (π a).adjoint x⟫_ℂ).re = ‖(π a).adjoint x‖ ^ 2 := by
    change RCLike.re ⟪(π a).adjoint x, (π a).adjoint x⟫_ℂ = _; exact inner_self_eq_norm_sq _
  rw [h1, h2, sub_nonneg] at hnn
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hnn

private lemma IsHyponormal.normaloid_bounds {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {a : A} (ha : IsHyponormal a) :
    (∀ k : ℕ, 1 ≤ k → ‖a ^ k‖ = ‖a‖ ^ k) ∧ (spectralRadius ℂ a).toReal = ‖a‖ := by
  let π := unitalGelfandNaimarkRep A
  have hπ_hyp : (π a).IsHyponormal := isHyponormal_map_starAlgHom π ha
  have hπ_norm : (π a).IsNormaloid :=
    (hπ_hyp.isParanormal.isKParanormal le_rfl).isNormaloid
  have hpow : ∀ k : ℕ, 1 ≤ k → ‖a ^ k‖ = ‖a‖ ^ k := fun k hk ↦ by
    rw [← norm_unitalGelfandNaimarkRep A (a ^ k), map_pow, hπ_norm k hk,
      norm_unitalGelfandNaimarkRep A a]
  have hle_norm : (spectralRadius ℂ a).toReal ≤ ‖a‖ := by
    calc (spectralRadius ℂ a).toReal ≤ ((‖a‖₊ : ℝ≥0∞)).toReal :=
          ENNReal.toReal_mono ENNReal.coe_ne_top (spectralRadius_le_nnNorm a)
      _ = ‖a‖ := by simp
  refine ⟨hpow, le_antisymm hle_norm ?_⟩
  have h1 : ‖a‖ = (spectralRadius ℂ (π a)).toReal := by
    rw [← norm_unitalGelfandNaimarkRep A a,
      ← (ContinuousLinearMap.isNormaloid_iff_spectralRadius_toReal_eq_norm (π a)).mp hπ_norm]
  rw [h1]
  have hle_sr : spectralRadius ℂ (π a) ≤ spectralRadius ℂ a := by
    rw [spectralRadius_eq_of_unital, spectralRadius_eq_of_unital]
    exact iSup₂_le fun μ hμ ↦ le_iSup₂ (f := fun z _ ↦ (‖z‖₊ : ℝ≥0∞)) μ
      (spectrum_hom_subset π a hμ)
  have hne_top : spectralRadius ℂ a ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.coe_ne_top (spectralRadius_le_nnNorm a)
  exact ENNReal.toReal_mono hne_top hle_sr

private lemma spectralNormSet_nonempty_of_isHyponormal {A : Type*} [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] [Nontrivial A] {a : A} (ha : IsHyponormal a) :
    (spectralNormSet a).Nonempty := by
  obtain ⟨μ, hμ_spec, hμ_nn⟩ := spectrum.exists_nnNorm_eq_spectralRadius a
  refine ⟨μ, hμ_spec, ?_⟩
  have htoReal : ‖μ‖ = (spectralRadius ℂ a).toReal := by
    rw [← coe_nnNorm, ← hμ_nn, ENNReal.coe_toReal]
  exact htoReal.trans ha.normaloid_bounds.2

private lemma IsHyponormal.re_le_of_spectralNormSet_re_lt {A : Type*} [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] [Nontrivial A] {a' : A} (ha'_hyp : IsHyponormal a')
    (ha'_norm : ‖a'‖ = 1) {c' : ℝ} (hc'_lt_one : c' < 1)
    (hspec_lt : ∀ w ∈ spectralNormSet a', w.re < c')
    {z₀' : ℂ} (hz₀' : z₀' ∈ algMaxNumericalRange a') :
    z₀'.re ≤ c' := by
  let S : Set ℂ := {w ∈ spectrum ℂ a' | c' ≤ w.re}
  have hS_closed : IsClosed S :=
    (spectrum.isClosed a').inter (isClosed_le continuous_const Complex.continuous_re)
  have hS_cpt : IsCompact S :=
    (spectrum.isCompact a').of_isClosed_subset hS_closed fun _ h ↦ h.1
  have hρ_ex : ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ w ∈ S, ‖w‖ ≤ ρ := by
    rcases S.eq_empty_or_nonempty with hemp | hne
    · exact ⟨0, le_rfl, zero_lt_one, fun w hw ↦ by simp [hemp] at hw⟩
    · obtain ⟨w_max, hw_mem, hw_max⟩ :=
        hS_cpt.exists_isMaxOn hne continuous_norm.continuousOn
      have hle1 : ‖w_max‖ ≤ 1 :=
        (spectrum.norm_le_norm_of_mem hw_mem.1).trans_eq ha'_norm
      have hne1 : ‖w_max‖ ≠ 1 := fun h1 ↦ by
        have hmem_sn : w_max ∈ spectralNormSet a' := ⟨hw_mem.1, h1.trans ha'_norm.symm⟩
        linarith [hspec_lt w_max hmem_sn, hw_mem.2]
      exact ⟨‖w_max‖, norm_nonneg _, lt_of_le_of_ne hle1 hne1, fun w hw ↦ hw_max hw⟩
  obtain ⟨ρ, hρ0, hρ1, hρ_bound⟩ := hρ_ex
  let t : ℝ := (1 - ρ ^ 2) / (2 * (1 - c'))
  have ht_pos : 0 < t := div_pos (by nlinarith) (by linarith)
  have hspec_shift : ∀ w ∈ spectrum ℂ a', ‖w + (t : ℂ)‖ ^ 2 ≤ 1 + 2 * t * c' + t ^ 2 := by
    intro w hw
    have hnorm_sq : ‖w + (t : ℂ)‖ ^ 2 = ‖w‖ ^ 2 + 2 * t * w.re + t ^ 2 := by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im, add_zero]
      ring
    rw [hnorm_sq]
    have hw_le1 : ‖w‖ ≤ 1 := (spectrum.norm_le_norm_of_mem hw).trans_eq ha'_norm
    rcases le_or_gt c' w.re with hge | hlt
    · have hw_le_ρ : ‖w‖ ≤ ρ := hρ_bound w ⟨hw, hge⟩
      have hwe_le1 : w.re ≤ 1 := (Complex.re_le_norm w).trans hw_le1
      have h1 : ‖w‖ ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hw_le_ρ 2
      have h2 : 2 * t * w.re ≤ 2 * t := by nlinarith
      have h3 : ρ ^ 2 + 2 * t = 1 + 2 * t * c' := by
        dsimp only [t]
        have hc1_ne : 1 - c' ≠ 0 := by linarith
        field_simp [hc1_ne]; ring
      linarith
    · have h1 : ‖w‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg w]
      have h2 : 2 * t * w.re ≤ 2 * t * c' := by nlinarith
      linarith
  let M : ℝ := 1 + 2 * t * c' + t ^ 2
  have hM_nn : 0 ≤ M := by
    obtain ⟨w, hw⟩ := spectrum.nonempty a'
    exact (sq_nonneg ‖w + (t : ℂ)‖).trans (hspec_shift w hw)
  have hsr_le : (spectralRadius ℂ (a' + (t : ℂ) • (1 : A))).toReal ≤ Real.sqrt M := by
    have hne_top : spectralRadius ℂ (a' + (t : ℂ) • (1 : A)) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.coe_ne_top (spectralRadius_le_nnNorm _)
    rw [← ENNReal.ofReal_le_ofReal_iff (Real.sqrt_nonneg M), ENNReal.ofReal_toReal hne_top,
      spectralRadius_eq_of_unital]
    refine iSup₂_le fun ν hν ↦ ?_
    have hν_sub : ν - (t : ℂ) ∈ spectrum ℂ a' := by
      rw [spectrum.mem_iff] at hν ⊢
      have heq : algebraMap ℂ A (ν - (t : ℂ)) - a' =
          algebraMap ℂ A ν - (a' + (t : ℂ) • (1 : A)) := by
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, sub_smul]; abel
      rwa [heq]
    have hnorm_ν : ‖ν‖ ≤ Real.sqrt M := by
      simpa using Real.le_sqrt_of_sq_le (hspec_shift (ν - (t : ℂ)) hν_sub)
    simpa [← ENNReal.ofReal_coe_nnreal] using ENNReal.ofReal_le_ofReal hnorm_ν
  have hat_norm_sq : ‖a' + (t : ℂ) • (1 : A)‖ ^ 2 ≤ M := by
    rw [(ha'_hyp.add_smul_one t).normaloid_bounds.2.symm]
    exact (pow_le_pow_left₀ ENNReal.toReal_nonneg hsr_le 2).trans_eq (Real.sq_sqrt hM_nn)
  obtain ⟨f, hf, hfz₀'⟩ := mem_algMaxNumericalRange_iff.mp hz₀'
  have hf_state : f ∈ TauCeti.stateSpace A := stateSpace_of_mem_algStateSpace hf.1
  have hval_le : (f (star (a' + (t : ℂ) • (1 : A)) * (a' + (t : ℂ) • (1 : A)))).re ≤ M := by
    have hnorm : ‖f (star (a' + (t : ℂ) • (1 : A)) * (a' + (t : ℂ) • (1 : A)))‖ ≤
        ‖a' + (t : ℂ) • (1 : A)‖ ^ 2 := by
      calc ‖f (star (a' + (t : ℂ) • (1 : A)) * (a' + (t : ℂ) • (1 : A)))‖
          ≤ ‖star (a' + (t : ℂ) • (1 : A)) * (a' + (t : ℂ) • (1 : A))‖ :=
            TauCeti.norm_apply_le_of_mem_stateSpace hf_state _
        _ = ‖a' + (t : ℂ) • (1 : A)‖ ^ 2 := by rw [CStarRing.norm_star_mul_self, sq]
    exact ((Complex.re_le_norm _).trans hnorm).trans hat_norm_sq
  have hval_eq : (f (star (a' + (t : ℂ) • (1 : A)) * (a' + (t : ℂ) • (1 : A)))).re =
      1 + 2 * t * z₀'.re + t ^ 2 := by
    have hstar : f (star a') = star (f a') := by
      obtain ⟨ω, -, rfl⟩ := TauCeti.mem_stateSpace_iff_exists_positiveLinearMap.mp hf_state
      exact map_star ω a'
    have hexp : star (a' + (t : ℂ) • (1 : A)) * (a' + (t : ℂ) • (1 : A)) =
        star a' * a' + (t : ℂ) • (star a' + a') + ((t ^ 2 : ℝ) : ℂ) • (1 : A) := by
      simp only [star_add, star_smul, star_one, Complex.star_def, Complex.conj_ofReal,
        add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_smul,
        smul_add, ← sq, Complex.ofReal_pow]
      abel
    have hf1 : f 1 = 1 := TauCeti.map_one_of_mem_stateSpace hf_state
    have hfaa : f (star a' * a') = 1 := by rw [hf.2, ha'_norm, one_pow, Complex.ofReal_one]
    have hlin : f (star a' * a' + (t : ℂ) • (star a' + a') + ((t ^ 2 : ℝ) : ℂ) • (1 : A)) =
        f (star a' * a') + (t : ℂ) * (f (star a') + f a') + ((t ^ 2 : ℝ) : ℂ) * f 1 := by
      simp only [← WeakDual.toStrongDual_apply, map_add, map_smul, smul_eq_mul]
    rw [hexp, hlin, hfaa, hstar, hfz₀', hf1]
    simp only [mul_one, Complex.add_re, Complex.one_re, Complex.ofReal_re,
      Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.star_def,
      Complex.conj_re]
    ring
  rw [hval_eq] at hval_le
  dsimp only [M] at hval_le
  nlinarith

/-- **Benabdi's formula**: for any hyponormal element `a` ($a a^* \le a^* a$) of a unital
$C^*$-algebra `A`,
$$V_0(a) = \mathrm{co}\bigl(\sigma_n(a)\bigr),$$
where $\sigma_n(a) = \{\lambda \in \sigma(a) : \|\lambda\| = \|a\|\}$. -/
theorem IsHyponormal.algMaxNumericalRange_eq_convexHull_spectralNormSet {A : Type*} [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] {a : A} (ha : IsHyponormal a) :
    algMaxNumericalRange a = convexHull ℝ (spectralNormSet a) := by
  refine subset_antisymm ?_
    ((convex_algMaxNumericalRange a).convexHull_subset_iff.mpr
      (spectralNormSet_subset_algMaxNumericalRange a))
  rcases subsingleton_or_nontrivial A with hsub | hnt
  · rintro z ⟨f, hf, _⟩
    have h1 : f 1 = 1 := (NormedSpace.mem_algStateSpace_iff.mp hf.1).2
    have h0 : f 0 = 0 := map_zero (WeakDual.toStrongDual f)
    rw [Subsingleton.elim (1 : A) 0, h0] at h1
    exact False.elim (zero_ne_one h1)
  · rcases eq_or_ne a 0 with rfl | ha0
    · intro z hz
      have hz0 : z = 0 := by
        obtain ⟨f, _, rfl⟩ := mem_algMaxNumericalRange_iff.mp hz
        exact map_zero (WeakDual.toStrongDual f)
      subst hz0
      refine subset_convexHull ℝ (spectralNormSet (0 : A)) ?_
      exact ⟨spectrum.mem_iff.mpr (by simp), by simp⟩
    · have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha0
      let K : Set ℂ := convexHull ℝ (spectralNormSet a)
      have hK_cpt : IsCompact K := IsCompact.convexHull (isCompact_spectralNormSet a)
      have hK_closed : IsClosed K := hK_cpt.isClosed
      have hK_conv : Convex ℝ K := convex_convexHull ℝ (spectralNormSet a)
      have hK_ne : K.Nonempty := (spectralNormSet_nonempty_of_isHyponormal ha).convexHull
      intro z₀ hz₀
      by_contra hz₀_not
      obtain ⟨l, c, hlc, hcz₀⟩ :=
        geometric_hahn_banach_closed_point hK_conv hK_closed hz₀_not
      let α : ℂ := (l 1 : ℂ) - Complex.I * (l Complex.I : ℂ)
      have hl_eq (w : ℂ) : l w = (α * w).re := by
        have hw : w = w.re • (1 : ℂ) + w.im • Complex.I := by apply Complex.ext <;> simp
        conv_lhs => rw [hw, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        simp [α, Complex.mul_re]; ring
      have hα_ne : α ≠ 0 := by
        intro hα0
        obtain ⟨w₀, hw₀⟩ := hK_ne
        have h1 := hlc w₀ hw₀
        rw [hl_eq w₀, hα0, zero_mul, Complex.zero_re] at h1
        rw [hl_eq z₀, hα0, zero_mul, Complex.zero_re] at hcz₀
        linarith
      have hα_pos : 0 < ‖α‖ := norm_pos_iff.mpr hα_ne
      let ζ : ℂ := α / ((‖α‖ * ‖a‖ : ℝ) : ℂ)
      have hζ_norm : ‖ζ‖ = ‖a‖⁻¹ := by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity),
          div_mul_eq_div_div, div_self hα_pos.ne', one_div]
      have hζ_ne : ζ ≠ 0 := norm_ne_zero_iff.mp (by rw [hζ_norm]; exact inv_ne_zero ha_pos.ne')
      let a' : A := ζ • a
      have ha'_hyp : IsHyponormal a' := ha.smul ζ
      have ha'_norm : ‖a'‖ = 1 := by rw [norm_smul, hζ_norm, inv_mul_cancel₀ ha_pos.ne']
      let z₀' : ℂ := ζ * z₀
      have hz₀' : z₀' ∈ algMaxNumericalRange a' := by
        rw [algMaxNumericalRange_smul]
        exact Set.mem_smul_set.mpr ⟨z₀, hz₀, rfl⟩
      let c' : ℝ := c / (‖α‖ * ‖a‖)
      have hc'_lt_z₀ : c' < z₀'.re := by
        have hz_re : z₀'.re = l z₀ / (‖α‖ * ‖a‖) := by
          rw [hl_eq z₀]
          change (α / ((‖α‖ * ‖a‖ : ℝ) : ℂ) * z₀).re = _
          rw [div_mul_eq_mul_div, Complex.div_ofReal_re]
        rw [hz_re]
        exact div_lt_div_of_pos_right hcz₀ (mul_pos hα_pos ha_pos)
      have hspec_lt : ∀ w ∈ spectralNormSet a', w.re < c' := by
        intro w hw
        have hwa : ζ⁻¹ * w ∈ spectralNormSet a := by
          refine ⟨?_, ?_⟩
          · have hw1 := hw.1
            rw [spectrum.mem_iff] at hw1 ⊢
            intro hu
            apply hw1
            have heq : algebraMap ℂ A w - a' = ζ • (algebraMap ℂ A (ζ⁻¹ * w) - a) := by
              rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_sub,
                smul_smul, ← mul_assoc, mul_inv_cancel₀ hζ_ne, one_mul]
            rw [heq]
            exact hu.smul (Units.mk0 ζ hζ_ne)
          · rw [norm_mul, norm_inv, hζ_norm, inv_inv, hw.2, ha'_norm, mul_one]
        have hw_re : w.re = l (ζ⁻¹ * w) / (‖α‖ * ‖a‖) := by
          rw [hl_eq (ζ⁻¹ * w)]
          have heq : α * (ζ⁻¹ * w) = ((‖α‖ * ‖a‖ : ℝ) : ℂ) * w := by
            dsimp only [ζ]; field_simp [hα_ne, ha_pos.ne']
          rw [heq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
            mul_comm (‖α‖ * ‖a‖) w.re, mul_div_cancel_right₀ _ (mul_pos hα_pos ha_pos).ne']
        rw [hw_re]
        exact div_lt_div_of_pos_right (hlc _ (subset_convexHull ℝ (spectralNormSet a) hwa))
          (mul_pos hα_pos ha_pos)
      have hc'_lt_one : c' < 1 := by
        have hz_le : z₀'.re ≤ 1 :=
          (Complex.re_le_norm z₀').trans
            ((norm_le_norm_of_mem_algMaxNumericalRange hz₀').trans_eq ha'_norm)
        linarith
      linarith [ha'_hyp.re_le_of_spectralNormSet_re_lt ha'_norm hc'_lt_one hspec_lt hz₀']

/-- For any positive element $0 \le a$ of a nontrivial unital $C^*$-algebra `A`,
$V_0(a) = \{\|a\|\}$. -/
theorem algMaxNumericalRange_of_nonneg {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [Nontrivial A] {a : A} (ha : 0 ≤ a) :
    algMaxNumericalRange a = {(‖a‖ : ℂ)} := by
  have ha_hyp : IsHyponormal a := isHyponormal_of_isSelfAdjoint ha.isSelfAdjoint
  rw [ha_hyp.algMaxNumericalRange_eq_convexHull_spectralNormSet]
  have hspec : spectralNormSet a = {(‖a‖ : ℂ)} := by
    ext z
    simp only [mem_spectralNormSet_iff, Set.mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨hz_spec, hz_norm⟩
      have hre : z = z.re := ha.isSelfAdjoint.mem_spectrum_eq_re hz_spec
      have hz_real : z.re ∈ spectrum ℝ a := by
        rw [← spectrum.algebraMap_mem_iff ℂ (a := a)]
        simpa [← hre] using hz_spec
      have hz_nn : 0 ≤ z.re := spectrum_nonneg_of_nonneg ha hz_real
      rw [hre, Complex.norm_real, Real.norm_of_nonneg hz_nn] at hz_norm
      rw [hre, hz_norm]
    · rintro rfl
      refine ⟨?_, ?_⟩
      · exact spectrum.algebraMap_mem ℂ (CStarAlgebra.norm_mem_spectrum_of_nonneg a ha)
      · rw [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg a)]
  rw [hspec, convexHull_singleton]

end HyponormalAndPositive

/-! ### Proposition 2.7: Sequential Upper Semicontinuity of Maximal Numerical Range -/

section UpperSemicontinuity

/-- If $a_n \to a$ in norm in a unital $C^*$-algebra `A` and $\lambda_n \in V_0(a_n)$ satisfies
$\lambda_n \to \lambda$, then $\lambda \in V_0(a)$. -/
theorem mem_algMaxNumericalRange_of_tendsto {A : Type*} [CStarAlgebra A] {a : ℕ → A} {x : A}
    (ha : Tendsto a atTop (𝓝 x)) {lam : ℕ → ℂ} {μ : ℂ}
    (hmem : ∀ n : ℕ, lam n ∈ algMaxNumericalRange (a n)) (hlam : Tendsto lam atTop (𝓝 μ)) :
    μ ∈ algMaxNumericalRange x := by
  have hf_ex : ∀ n : ℕ, ∃ f ∈ NormedSpace.algStateSpace ℂ A,
      f (a n) = lam n ∧ f (star (a n) * a n) = ((‖a n‖ ^ 2 : ℝ) : ℂ) := fun n ↦ by
    obtain ⟨f, hf, hfa⟩ := mem_algMaxNumericalRange_iff.mp (hmem n)
    exact ⟨f, hf.1, hfa, hf.2⟩
  choose f hf_state hfa hf_max using hf_ex
  have hle : Filter.map f atTop ≤ 𝓟 (NormedSpace.algStateSpace ℂ A) :=
    Filter.le_principal_iff.mpr (Filter.mem_map.mpr (Eventually.of_forall hf_state))
  obtain ⟨φ, hφ_state, hφ_cl⟩ := NormedSpace.isCompact_algStateSpace.exists_clusterPt hle
  have h_eval_a : φ x = μ := by
    rw [← sub_eq_zero]
    refine norm_le_zero_iff.mp (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    rw [zero_add]
    have hev_a : ∀ᶠ n in atTop, ‖a n - x‖ < ε / 3 := by
      simpa [dist_eq_norm] using Metric.tendsto_nhds.mp ha (ε / 3) (by positivity)
    have hev_lam : ∀ᶠ n in atTop, ‖lam n - μ‖ < ε / 3 := by
      simpa [Complex.dist_eq] using Metric.tendsto_nhds.mp hlam (ε / 3) (by positivity)
    have hfreq_φ : ∃ᶠ n in atTop, ‖f n x - φ x‖ < ε / 3 := by
      rw [Filter.frequently_atTop]
      intro N
      have hnb : (𝓝 (φ x) ⊓ Filter.map (fun n ↦ f n x) atTop).NeBot :=
        (hφ_cl.map (WeakDual.eval_continuous x).continuousAt tendsto_map).neBot
      have hmem_inf : Metric.ball (φ x) (ε / 3) ∩ (fun n ↦ f n x) '' Set.Ici N ∈
          𝓝 (φ x) ⊓ Filter.map (fun n ↦ f n x) atTop :=
        Filter.inter_mem_inf (Metric.ball_mem_nhds _ (by positivity))
          (Filter.image_mem_map (Filter.Ici_mem_atTop N))
      obtain ⟨z, hz1, n, hn_mem, hfn⟩ := hnb.nonempty_of_mem hmem_inf
      exact ⟨n, hn_mem, by simpa [Complex.dist_eq, hfn] using hz1⟩
    obtain ⟨n, hn_φ, hn_a, hn_lam⟩ := (hfreq_φ.and_eventually (hev_a.and hev_lam)).exists
    have h1 : ‖φ x - f n x‖ < ε / 3 := by rwa [norm_sub_rev]
    have h2 : ‖f n x - f n (a n)‖ ≤ ‖x - a n‖ := by
      have hsub : f n x - f n (a n) = f n (x - a n) := by
        rw [← WeakDual.toStrongDual_apply, ← WeakDual.toStrongDual_apply, ← map_sub,
          WeakDual.toStrongDual_apply]
      rw [hsub]
      exact NormedSpace.norm_apply_le_of_mem_algStateSpace (hf_state n) (x - a n)
    have h2' : ‖f n x - f n (a n)‖ < ε / 3 := h2.trans_lt (by rwa [norm_sub_rev])
    have h3 : ‖f n (a n) - μ‖ < ε / 3 := by rwa [hfa n]
    have hlt : ‖φ x - μ‖ < ε := by
      calc ‖φ x - μ‖ = ‖(φ x - f n x) + (f n x - f n (a n)) + (f n (a n) - μ)‖ := by
            congr 1; ring
        _ ≤ ‖φ x - f n x‖ + ‖f n x - f n (a n)‖ + ‖f n (a n) - μ‖ := norm_add₃_le
        _ < ε / 3 + ε / 3 + ε / 3 := add_lt_add (add_lt_add h1 h2') h3
        _ = ε := by ring
    exact hlt.le
  have h_eval_max : φ (star x * x) = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
    rw [← sub_eq_zero]
    refine norm_le_zero_iff.mp (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    rw [zero_add]
    have ha_star_mul : Tendsto (fun n ↦ star (a n) * a n) atTop (𝓝 (star x * x)) :=
      (continuous_star.tendsto x |>.comp ha).mul ha
    have ha_norm_sq : Tendsto (fun n ↦ ((‖a n‖ ^ 2 : ℝ) : ℂ)) atTop (𝓝 ((‖x‖ ^ 2 : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.tendsto _).comp ((continuous_norm.tendsto x |>.comp ha).pow 2)
    have hev_aa : ∀ᶠ n in atTop, ‖star (a n) * a n - star x * x‖ < ε / 3 := by
      simpa [dist_eq_norm] using Metric.tendsto_nhds.mp ha_star_mul (ε / 3) (by positivity)
    have hev_sq : ∀ᶠ n in atTop, ‖((‖a n‖ ^ 2 : ℝ) : ℂ) - ((‖x‖ ^ 2 : ℝ) : ℂ)‖ < ε / 3 := by
      simpa [Complex.dist_eq] using Metric.tendsto_nhds.mp ha_norm_sq (ε / 3) (by positivity)
    have hfreq_φ : ∃ᶠ n in atTop, ‖f n (star x * x) - φ (star x * x)‖ < ε / 3 := by
      rw [Filter.frequently_atTop]
      intro N
      have hnb : (𝓝 (φ (star x * x)) ⊓ Filter.map (fun n ↦ f n (star x * x)) atTop).NeBot :=
        (hφ_cl.map (WeakDual.eval_continuous (star x * x)).continuousAt tendsto_map).neBot
      have hmem_inf : Metric.ball (φ (star x * x)) (ε / 3) ∩
          (fun n ↦ f n (star x * x)) '' Set.Ici N ∈
          𝓝 (φ (star x * x)) ⊓ Filter.map (fun n ↦ f n (star x * x)) atTop :=
        Filter.inter_mem_inf (Metric.ball_mem_nhds _ (by positivity))
          (Filter.image_mem_map (Filter.Ici_mem_atTop N))
      obtain ⟨z, hz1, n, hn_mem, hfn⟩ := hnb.nonempty_of_mem hmem_inf
      exact ⟨n, hn_mem, by simpa [Complex.dist_eq, hfn] using hz1⟩
    obtain ⟨n, hn_φ, hn_aa, hn_sq⟩ := (hfreq_φ.and_eventually (hev_aa.and hev_sq)).exists
    have h1 : ‖φ (star x * x) - f n (star x * x)‖ < ε / 3 := by rwa [norm_sub_rev]
    have h2 : ‖f n (star x * x) - f n (star (a n) * a n)‖ ≤
        ‖star x * x - star (a n) * a n‖ := by
      have hsub : f n (star x * x) - f n (star (a n) * a n) =
          f n (star x * x - star (a n) * a n) := by
        rw [← WeakDual.toStrongDual_apply, ← WeakDual.toStrongDual_apply, ← map_sub,
          WeakDual.toStrongDual_apply]
      rw [hsub]
      exact NormedSpace.norm_apply_le_of_mem_algStateSpace (hf_state n) _
    have h2' : ‖f n (star x * x) - f n (star (a n) * a n)‖ < ε / 3 :=
      h2.trans_lt (by rwa [norm_sub_rev])
    have h3 : ‖f n (star (a n) * a n) - ((‖x‖ ^ 2 : ℝ) : ℂ)‖ < ε / 3 := by rwa [hf_max n]
    have hlt : ‖φ (star x * x) - ((‖x‖ ^ 2 : ℝ) : ℂ)‖ < ε := by
      calc ‖φ (star x * x) - ((‖x‖ ^ 2 : ℝ) : ℂ)‖
          = ‖(φ (star x * x) - f n (star x * x)) +
              (f n (star x * x) - f n (star (a n) * a n)) +
              (f n (star (a n) * a n) - ((‖x‖ ^ 2 : ℝ) : ℂ))‖ := by
            congr 1; ring
        _ ≤ ‖φ (star x * x) - f n (star x * x)‖ +
              ‖f n (star x * x) - f n (star (a n) * a n)‖ +
              ‖f n (star (a n) * a n) - ((‖x‖ ^ 2 : ℝ) : ℂ)‖ := norm_add₃_le
        _ < ε / 3 + ε / 3 + ε / 3 := add_lt_add (add_lt_add h1 h2') h3
        _ = ε := by ring
    exact hlt.le
  exact mem_algMaxNumericalRange_iff.mpr ⟨φ, ⟨hφ_state, h_eval_max⟩, h_eval_a⟩

end UpperSemicontinuity

end CStarAlgebra

end Papers.arxiv_2607_12623
