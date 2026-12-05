module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omar A. Abuloha, Marwan Aloqeili, Ahmad Y.
   Al-Dweik, F. M. Mahomed, "Linearization Problem for Third-Order ODEs with Four- and
   Five-Dimensional Lie Symmetry Algebras under Contact Transformations", arXiv:2605.06704 (v1),
   https://arxiv.org/abs/2605.06704v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2605_06704.ContactConstruction

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import TauCeti.Analysis.ODE.Frobenius
import TauCeti.Analysis.ODE.InitialCondition

/-!
# Local Integration Tools on Jet Space for Contact Linearization

This module provides the local calculus and differential-equation integration results on open
balls in `Jet2` (`ℝ⁴`) used to establish the sufficiency directions of Theorem 3.1 and
Theorem 3.2 in Abuloha, Aloqeili, Al-Dweik, and Mahomed (`arXiv:2605.06704v1`):

1. **Poincaré lemma and scalar Pfaffians (`poincareIntegral`, `exists_potential_of_closed_ball`,
   `exists_pos_scalar_pfaffian_of_closed_ball`)**: smooth potentials for curl-free 1-forms and
   positive integrating factors `a₁ = exp ∘ poincareIntegral` for linear scalar systems
   `∂_{z_k} a₁ = C_k a₁` on `Metric.ball z₀ r`.
2. **Factorization along `q`-independent and scalar-submersion maps
   (`factor_through_projJet1_of_partialQ_zero`, `exists_factor_through_submersion_ball`)**:
   smooth factorization through `projJet1 : Jet2 → Jet1` when `∂_q g = 0` and through a scalar
   submersion `φ̃ : Jet2 → ℝ` (`K = κ ∘ φ̃`) when `dK` vanishes on `ker dφ̃`.
3. **Local Frobenius integration (`exists_smooth_pfaffian_vec_ball`)**: local smooth solutions on
   an open ball in `Jet2` to involutive systems `∂_{z_j} Y(z) = Φ_j(z, Y(z))` via
   `TauCeti.exists_eventually_hasFDerivAt_of_isFrobeniusIntegrableAt`.
4. **Riccati auxiliary system (`exists_pos_riccati_primitive`)**: local smooth solutions
   `2 H₁'(t) + H₁(t)^2 = κ(t)`, `b₁'(t) = H₁(t) b₁(t)`, `b₁(t) > 0`, `φ₁'(t) = 1 / b₁(t)` via
   the second-order linear ODE `4 y''(t) = κ(t) y(t)` (`ODE.contDiff_globalSolution`) and the
   1D inverse function theorem (`ContDiffAt.toOpenPartialHomeomorph`).

## Main declarations

- `Papers.arxiv_2605_06704.poincareIntegral`
- `Papers.arxiv_2605_06704.exists_potential_of_closed_ball`
- `Papers.arxiv_2605_06704.exists_pos_scalar_pfaffian_of_closed_ball`
- `Papers.arxiv_2605_06704.factor_through_projJet1_of_partialQ_zero`
- `Papers.arxiv_2605_06704.exists_factor_through_submersion_ball`
- `Papers.arxiv_2605_06704.exists_smooth_pfaffian_vec_ball`
- `Papers.arxiv_2605_06704.exists_pos_riccati_primitive`

## Source correspondence

- `arXiv:2605.06704`
  (`Equivalence_Linearizable_third-order_ODEs_Four_and_Five-dimensional_contact__V14.tex`):
  Section 2.1, Section 3 (`Theorem 3.1`, `Theorem 3.2`), Section 4 (`Proposition 4.1`,
  `Proposition 4.2`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2605_06704

open Filter Matrix Set Topology
open scoped ContDiff Interval NNReal Topology

/-! ### 1. Poincaré lemma and positive scalar Pfaffians on open balls -/

private theorem continuousOn_sum_univ {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [AddCommMonoid β] [ContinuousAdd β] {s : Set α} {n : ℕ} {f : Fin n → α → β}
    (hf : ∀ k, ContinuousOn (f k) s) :
    ContinuousOn (fun a ↦ ∑ k : Fin n, f k a) s := by
  induction n with
  | zero => simp [continuousOn_const]
  | succ n ih =>
    simp only [Fin.sum_univ_succ]
    exact (hf 0).add (ih fun k ↦ hf k.succ)

/-- Radial Poincaré line integral
`F(z) = ∫ t in 0..1, ∑ i : Fin 4, C i (z₀ + t • (z - z₀)) * (z i - z₀ i)` on `Jet2`. -/
def poincareIntegral (z₀ : Jet2) (C : Fin 4 → Jet2 → ℝ) (z : Jet2) : ℝ :=
  ∫ t in (0 : ℝ)..1, ∑ i : Fin 4, C i (z₀ + t • (z - z₀)) * (z i - z₀ i)

private theorem radial_mem_ball {z₀ z : Jet2} {r t : ℝ}
    (hz : z ∈ Metric.ball z₀ r) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    z₀ + t • (z - z₀) ∈ Metric.ball z₀ r := by
  rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0]
  have hz' : ‖z - z₀‖ < r := by simpa [dist_eq_norm] using Metric.mem_ball.mp hz
  calc t * ‖z - z₀‖ ≤ 1 * ‖z - z₀‖ := mul_le_mul_of_nonneg_right ht1 (norm_nonneg _)
    _ = ‖z - z₀‖ := one_mul _
    _ < r := hz'

private theorem jet2Partial_eq_fderiv_basis {i : Fin 4} {g : Jet2 → ℝ} {z : Jet2}
    (hg : DifferentiableAt ℝ g z) :
    jet2Partial i g z = fderiv ℝ g z (Pi.single i 1) := by
  have hline : (fun t : ℝ ↦ g (jet2Line z i t)) =
      g ∘ (fun t : ℝ ↦ z + t • Pi.single i (1 : ℝ)) := by
    funext t; congr 1; ext j
    by_cases hji : j = i
    · subst hji; simp [Pi.single_eq_same]
    · simp [hji, Pi.single_eq_of_ne]
  have hd1 : HasDerivAt (fun t : ℝ ↦ z + t • Pi.single i (1 : ℝ)) (Pi.single i (1 : ℝ)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single i (1 : ℝ))).const_add z
  have hgz : HasFDerivAt g (fderiv ℝ g z) (z + (0 : ℝ) • Pi.single i (1 : ℝ)) := by
    simpa using hg.hasFDerivAt
  rw [jet2Partial_eq_deriv, hline, (hgz.comp_hasDerivAt 0 hd1).deriv]

private theorem contDiffOn_poincareIntegral {z₀ : Jet2} {r : ℝ} {C : Fin 4 → Jet2 → ℝ}
    (hC : ∀ i : Fin 4, ContDiffOn ℝ ∞ (C i) (Metric.ball z₀ r)) :
    ContDiffOn ℝ ∞ (poincareIntegral z₀ C) (Metric.ball z₀ r) := by
  let G : Jet2 → ℝ → ℝ :=
    fun z t ↦ ∑ i : Fin 4, C i (z₀ + t • (z - z₀)) * (z i - z₀ i)
  have hG : ContDiffOn ℝ (⊤ : ℕ∞) G.uncurry (Metric.ball z₀ r ×ˢ [[(0 : ℝ), 1]]) := by
    refine ContDiffOn.sum fun i _ ↦ ?_
    have hray : ContDiff ℝ (⊤ : ℕ∞) (fun p : Jet2 × ℝ ↦ z₀ + p.2 • (p.1 - z₀)) :=
      contDiff_const.add (contDiff_snd.smul (contDiff_fst.sub contDiff_const))
    have hCi : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : Jet2 × ℝ ↦ C i (z₀ + p.2 • (p.1 - z₀)))
        (Metric.ball z₀ r ×ˢ [[(0 : ℝ), 1]]) :=
      (hC i).comp (hray.contDiffOn : ContDiffOn ℝ (⊤ : ℕ∞) _ _) fun p hp ↦ by
        rcases hp with ⟨hz, ht⟩
        rw [Set.uIcc_of_le zero_le_one] at ht
        exact radial_mem_ball hz ht.1 ht.2
    have hcoord : ContDiff ℝ (⊤ : ℕ∞) (fun p : Jet2 × ℝ ↦ p.1 i - z₀ i) :=
      ((contDiff_pi.mp contDiff_id i).comp contDiff_fst).sub contDiff_const
    exact hCi.mul (hcoord.contDiffOn : ContDiffOn ℝ (⊤ : ℕ∞) _ _)
  exact ContDiffOn.parametric_intervalIntegral Metric.isOpen_ball (n := (⊤ : ℕ∞)) hG

private theorem poincareIntegral_self (z₀ : Jet2) (C : Fin 4 → Jet2 → ℝ) :
    poincareIntegral z₀ C z₀ = 0 := by
  simp [poincareIntegral]

/-- **Poincaré lemma on open balls in `Jet2`**: if `C : Fin 4 → Jet2 → ℝ` is smooth on
`Metric.ball z₀ r` and satisfies `∂_{z_j} C_i = ∂_{z_i} C_j`, then `poincareIntegral z₀ C` is
smooth on `Metric.ball z₀ r`, vanishes at `z₀`, and has partial derivatives `C_k`. -/
theorem exists_potential_of_closed_ball {z₀ : Jet2} {r : ℝ} {C : Fin 4 → Jet2 → ℝ}
    (hC : ∀ i : Fin 4, ContDiffOn ℝ ∞ (C i) (Metric.ball z₀ r))
    (hclosed : ∀ z ∈ Metric.ball z₀ r, ∀ i j : Fin 4,
      jet2Partial j (C i) z = jet2Partial i (C j) z) :
    ContDiffOn ℝ ∞ (poincareIntegral z₀ C) (Metric.ball z₀ r) ∧
    poincareIntegral z₀ C z₀ = 0 ∧
    ∀ z ∈ Metric.ball z₀ r, ∀ k : Fin 4, jet2Partial k (poincareIntegral z₀ C) z = C k z := by
  have hsm := contDiffOn_poincareIntegral hC
  refine ⟨hsm, poincareIntegral_self z₀ C, fun z hz k ↦ ?_⟩
  have hdz : DifferentiableAt ℝ (poincareIntegral z₀ C) z :=
    (hsm.contDiffAt (Metric.isOpen_ball.mem_nhds hz)).differentiableAt (by decide)
  rw [jet2Partial_eq_fderiv_basis hdz]
  let G : Jet2 → ℝ → ℝ :=
    fun y t ↦ ∑ i : Fin 4, C i (z₀ + t • (y - z₀)) * (y i - z₀ i)
  have hG : ContDiffOn ℝ 1 G.uncurry (Metric.ball z₀ r ×ˢ [[(0 : ℝ), 1]]) := by
    refine ContDiffOn.sum fun i _ ↦ ?_
    have hray : ContDiff ℝ 1 (fun p : Jet2 × ℝ ↦ z₀ + p.2 • (p.1 - z₀)) :=
      contDiff_const.add (contDiff_snd.smul (contDiff_fst.sub contDiff_const))
    have hCi : ContDiffOn ℝ 1 (fun p : Jet2 × ℝ ↦ C i (z₀ + p.2 • (p.1 - z₀)))
        (Metric.ball z₀ r ×ˢ [[(0 : ℝ), 1]]) :=
      ((hC i).of_le (by decide)).comp hray.contDiffOn fun p hp ↦ by
        rcases hp with ⟨hy, ht⟩
        rw [Set.uIcc_of_le zero_le_one] at ht
        exact radial_mem_ball hy ht.1 ht.2
    have hcoord : ContDiff ℝ 1 (fun p : Jet2 × ℝ ↦ p.1 i - z₀ i) :=
      ((contDiff_pi.mp contDiff_id i).comp contDiff_fst).sub contDiff_const
    exact hCi.mul hcoord.contDiffOn
  have hfd := intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := MeasureTheory.volume)
    (Metric.isOpen_ball.mem_nhds hz) hG
  let φ : ℝ → ℝ := fun t ↦ t * C k (z₀ + t • (z - z₀))
  have hfd_G : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      fderiv ℝ (fun y ↦ G y t) z (Pi.single k 1) =
        ∑ i : Fin 4,
          (t * jet2Partial k (C i) (z₀ + t • (z - z₀)) * (z i - z₀ i) +
            C i (z₀ + t • (z - z₀)) * (if i = k then (1 : ℝ) else 0)) := by
    intro t ht
    have hzt : z₀ + t • (z - z₀) ∈ Metric.ball z₀ r := radial_mem_ball hz ht.1 ht.2
    have hcdC : ∀ i : Fin 4, DifferentiableAt ℝ (C i) (z₀ + t • (z - z₀)) :=
      fun i ↦ ((hC i).contDiffAt (Metric.isOpen_ball.mem_nhds hzt)).differentiableAt (by decide)
    have hterm : ∀ i : Fin 4,
        HasFDerivAt (fun y : Jet2 ↦ C i (z₀ + t • (y - z₀)) * (y i - z₀ i))
          ((z i - z₀ i) • (fderiv ℝ (C i) (z₀ + t • (z - z₀)) ∘L
            (t • ContinuousLinearMap.id ℝ Jet2)) +
            C i (z₀ + t • (z - z₀)) •
              (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) i)) z := by
      intro i
      have h1 : HasFDerivAt (fun y : Jet2 ↦ z₀ + t • (y - z₀))
          (t • ContinuousLinearMap.id ℝ Jet2) z := by
        simpa using ((hasFDerivAt_id (𝕜 := ℝ) (E := Jet2) z).sub_const z₀).const_smul t
          |>.const_add z₀
      have h2 := (hcdC i).hasFDerivAt.comp z h1
      have h3 : HasFDerivAt (fun y : Jet2 ↦ y i - z₀ i)
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) i) z :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) i).hasFDerivAt.sub_const _
      refine (h2.mul h3).congr_fderiv ?_
      simp [add_comm]
    have hsum := HasFDerivAt.sum fun i (_ : i ∈ Finset.univ) ↦ hterm i
    have hG_eq : (fun y ↦ G y t) =
        ∑ i : Fin 4, fun y ↦ C i (z₀ + t • (y - z₀)) * (y i - z₀ i) := by
      funext y; simp [G]
    rw [hG_eq, hsum.fderiv, sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [add_apply, ContinuousLinearMap.coe_comp, FunLike.coe_smul,
      ContinuousLinearMap.id_apply, Function.comp_apply, Pi.smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, Pi.single_apply, eq_comm]
    rw [map_smul, smul_eq_mul, ← jet2Partial_eq_fderiv_basis (hcdC i)]
    ring
  have hcont : ContinuousOn (fun t : ℝ ↦ fderiv ℝ (fun y ↦ G y t) z (Pi.single k 1))
      (Set.Icc 0 1) := by
    refine ContinuousOn.congr ?_ (fun t ht ↦ hfd_G t ht)
    refine continuousOn_sum_univ fun i ↦ ?_
    have hray_c : ContinuousOn (fun t : ℝ ↦ z₀ + t • (z - z₀)) (Set.Icc 0 1) :=
      (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
    have hpart_c : ContinuousOn (fun w ↦ jet2Partial k (C i) w) (Metric.ball z₀ r) := by
      intro w hw
      have hCi_succ : ContDiffOn ℝ ((⊤ : ℕ∞) + 1) (C i) (Metric.ball z₀ r) := hC i
      have hfd_c : ContinuousOn (fderiv ℝ (C i)) (Metric.ball z₀ r) :=
        fun w' hw' ↦
          ((hCi_succ.contDiffAt (Metric.isOpen_ball.mem_nhds hw')).fderiv_right_succ.continuousAt
            ).continuousWithinAt
      have heq : Set.EqOn (jet2Partial k (C i))
          (fun w' ↦ fderiv ℝ (C i) w' (Pi.single k 1)) (Metric.ball z₀ r) :=
        fun w' hw' ↦ jet2Partial_eq_fderiv_basis
          (((hC i).contDiffAt (Metric.isOpen_ball.mem_nhds hw')).differentiableAt (by decide))
      exact (((ContinuousLinearMap.apply ℝ ℝ (Pi.single k (1 : ℝ))).continuous.comp_continuousOn
        hfd_c).congr heq).continuousWithinAt hw
    have hCi_c : ContinuousOn (fun t : ℝ ↦ C i (z₀ + t • (z - z₀))) (Set.Icc 0 1) :=
      (hC i).continuousOn.comp hray_c fun t ht ↦ radial_mem_ball hz ht.1 ht.2
    exact (((continuousOn_id.mul (hpart_c.comp hray_c
      fun t ht ↦ radial_mem_ball hz ht.1 ht.2)).mul continuousOn_const).add
      (hCi_c.mul continuousOn_const))
  have hint_int : IntervalIntegrable (fun t : ℝ ↦ fderiv ℝ (fun y ↦ G y t) z (Pi.single k 1))
      MeasureTheory.volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]
    exact hcont.integrableOn_Icc
  have hfeq : fderiv ℝ (poincareIntegral z₀ C) z (Pi.single k 1) =
      ∫ t in (0 : ℝ)..1, fderiv ℝ (fun y ↦ G y t) z (Pi.single k 1) := by
    change fderiv ℝ (fun y ↦ ∫ t in (0 : ℝ)..1, G y t) z (Pi.single k 1) = _
    let L_int : ℝ → (Jet2 →L[ℝ] ℝ) := fun t ↦
      ∑ i : Fin 4,
        ((z i - z₀ i) • (fderiv ℝ (C i) (z₀ + t • (z - z₀)) ∘L
          (t • ContinuousLinearMap.id ℝ Jet2)) +
          C i (z₀ + t • (z - z₀)) •
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) i))
    have hL_cont : ContinuousOn L_int (Set.Icc 0 1) := by
      refine continuousOn_sum_univ fun i ↦ ?_
      have hray_c : ContinuousOn (fun t : ℝ ↦ z₀ + t • (z - z₀)) (Set.Icc 0 1) :=
        (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
      have hCi_succ : ContDiffOn ℝ ((⊤ : ℕ∞) + 1) (C i) (Metric.ball z₀ r) := hC i
      have hfd_c : ContinuousOn (fderiv ℝ (C i)) (Metric.ball z₀ r) :=
        fun w' hw' ↦
          ((hCi_succ.contDiffAt (Metric.isOpen_ball.mem_nhds hw')).fderiv_right_succ.continuousAt
            ).continuousWithinAt
      have hCi_c : ContinuousOn (fun t : ℝ ↦ C i (z₀ + t • (z - z₀))) (Set.Icc 0 1) :=
        (hC i).continuousOn.comp hray_c fun t ht ↦ radial_mem_ball hz ht.1 ht.2
      have hcomp_c : ContinuousOn
          (fun t : ℝ ↦ fderiv ℝ (C i) (z₀ + t • (z - z₀)) ∘L
            (t • ContinuousLinearMap.id ℝ Jet2)) (Set.Icc 0 1) :=
        (ContinuousLinearMap.compL ℝ Jet2 Jet2 ℝ).isBoundedBilinearMap.continuous.comp_continuousOn
          ((hfd_c.comp hray_c fun t ht ↦ radial_mem_ball hz ht.1 ht.2).prodMk
            (continuous_id.smul continuous_const).continuousOn)
      exact ((continuousOn_const (c := z i - z₀ i)).smul hcomp_c).add
        (hCi_c.smul (continuousOn_const (c :=
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) i)))
    have hL_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1, fderiv ℝ (fun y ↦ G y t) z = L_int t := by
      intro t ht
      have hzt : z₀ + t • (z - z₀) ∈ Metric.ball z₀ r := radial_mem_ball hz ht.1 ht.2
      have hcdC : ∀ i : Fin 4, DifferentiableAt ℝ (C i) (z₀ + t • (z - z₀)) :=
        fun i ↦ ((hC i).contDiffAt (Metric.isOpen_ball.mem_nhds hzt)).differentiableAt (by decide)
      have hterm : ∀ i : Fin 4,
          HasFDerivAt (fun y : Jet2 ↦ C i (z₀ + t • (y - z₀)) * (y i - z₀ i))
            ((z i - z₀ i) • (fderiv ℝ (C i) (z₀ + t • (z - z₀)) ∘L
              (t • ContinuousLinearMap.id ℝ Jet2)) +
              C i (z₀ + t • (z - z₀)) •
                (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) i)) z := by
        intro i
        have h1 : HasFDerivAt (fun y : Jet2 ↦ z₀ + t • (y - z₀))
            (t • ContinuousLinearMap.id ℝ Jet2) z := by
          refine (((hasFDerivAt_id z).sub_const z₀).const_smul t |>.const_add z₀).congr_fderiv ?_
          ext v
          simp
        have h2 := (hcdC i).hasFDerivAt.comp z h1
        have h3 : HasFDerivAt (fun y : Jet2 ↦ y i - z₀ i)
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) i) z :=
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) i).hasFDerivAt.sub_const _
        refine (h2.mul h3).congr_fderiv ?_
        simp [add_comm]
      have hsum := HasFDerivAt.sum fun i (_ : i ∈ Finset.univ) ↦ hterm i
      have hG_eq : (fun y ↦ G y t) =
          ∑ i : Fin 4, fun y ↦ C i (z₀ + t • (y - z₀)) * (y i - z₀ i) := by
        funext y; simp [G]
      rw [hG_eq, hsum.fderiv]
    have hint_L : MeasureTheory.Integrable L_int
        (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
      hL_cont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have hcongr_int : ∫ t in Set.Ioc (0 : ℝ) 1, fderiv ℝ (fun y ↦ G y t) z =
        ∫ t in Set.Ioc (0 : ℝ) 1, L_int t :=
      MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun t ht ↦
        hL_eq t (Set.Ioc_subset_Icc_self ht)
    rw [hfd.fderiv, intervalIntegral.integral_of_le zero_le_one, hcongr_int,
      ContinuousLinearMap.integral_apply hint_L, ← intervalIntegral.integral_of_le zero_le_one]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at ht
    rw [hL_eq t ht]
  rw [hfeq]
  have hderiv_φ : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt φ (fderiv ℝ (fun y ↦ G y t) z (Pi.single k 1)) t := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    have hzt : z₀ + t • (z - z₀) ∈ Metric.ball z₀ r := radial_mem_ball hz ht.1 ht.2
    have hcdC : ∀ i : Fin 4, DifferentiableAt ℝ (C i) (z₀ + t • (z - z₀)) :=
      fun i ↦ ((hC i).contDiffAt (Metric.isOpen_ball.mem_nhds hzt)).differentiableAt (by decide)
    have hline_t : HasDerivAt (fun s : ℝ ↦ z₀ + s • (z - z₀)) (z - z₀) t := by
      simpa using ((hasDerivAt_id t).smul_const (z - z₀)).const_add z₀
    have hCk_t : HasDerivAt (fun s : ℝ ↦ C k (z₀ + s • (z - z₀)))
        (fderiv ℝ (C k) (z₀ + t • (z - z₀)) (z - z₀)) t :=
      (hcdC k).hasFDerivAt.comp_hasDerivAt t hline_t
    have hφ_t : HasDerivAt φ
        (1 * C k (z₀ + t • (z - z₀)) + t * fderiv ℝ (C k) (z₀ + t • (z - z₀)) (z - z₀)) t :=
      (hasDerivAt_id t).mul hCk_t
    have hfd_Ck : fderiv ℝ (C k) (z₀ + t • (z - z₀)) (z - z₀) =
        ∑ i : Fin 4, (z i - z₀ i) * jet2Partial i (C k) (z₀ + t • (z - z₀)) := by
      have hv : z - z₀ = ∑ i : Fin 4, (z i - z₀ i) • Pi.single i (1 : ℝ) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      calc fderiv ℝ (C k) (z₀ + t • (z - z₀)) (z - z₀)
          = fderiv ℝ (C k) (z₀ + t • (z - z₀))
              (∑ i : Fin 4, (z i - z₀ i) • Pi.single i (1 : ℝ)) := by rw [hv]
        _ = ∑ i : Fin 4, (z i - z₀ i) * jet2Partial i (C k) (z₀ + t • (z - z₀)) := by
            rw [map_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [map_smul, smul_eq_mul, jet2Partial_eq_fderiv_basis (hcdC k)]
    refine hφ_t.congr_deriv ?_
    rw [hfd_G t ht, hfd_Ck, Finset.sum_add_distrib]
    simp only [mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq' Finset.univ k (fun i ↦ C i (z₀ + t • (z - z₀)))]
    simp only [Finset.mem_univ, ↓reduceIte, one_mul, Finset.mul_sum]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hclosed (z₀ + t • (z - z₀)) hzt i k]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_φ hint_int]
  simp [φ]

/-- **Positive scalar Pfaffian integration**: if `C : Fin 4 → Jet2 → ℝ` is smooth and curl-free
on `Metric.ball z₀ r`, then `a₁ := Real.exp ∘ poincareIntegral z₀ C` is smooth, strictly positive,
and satisfies `∂_{z_k} a₁ = C_k a₁` on `Metric.ball z₀ r`. -/
theorem exists_pos_scalar_pfaffian_of_closed_ball {z₀ : Jet2} {r : ℝ} {C : Fin 4 → Jet2 → ℝ}
    (hC : ∀ i : Fin 4, ContDiffOn ℝ ∞ (C i) (Metric.ball z₀ r))
    (hclosed : ∀ z ∈ Metric.ball z₀ r, ∀ i j : Fin 4,
      jet2Partial j (C i) z = jet2Partial i (C j) z) :
    ∃ a₁ : Jet2 → ℝ,
      ContDiffOn ℝ ∞ a₁ (Metric.ball z₀ r) ∧
      (∀ z ∈ Metric.ball z₀ r, 0 < a₁ z) ∧
      ∀ z ∈ Metric.ball z₀ r, ∀ k : Fin 4, jet2Partial k a₁ z = C k z * a₁ z := by
  obtain ⟨hpot_sm, _, hpot_part⟩ := exists_potential_of_closed_ball hC hclosed
  refine ⟨Real.exp ∘ poincareIntegral z₀ C,
    Real.contDiff_exp.contDiffOn.comp hpot_sm (Set.mapsTo_univ _ _),
    fun z _ ↦ Real.exp_pos _, fun z hz k ↦ ?_⟩
  rw [jet2Partial_eq_deriv]
  have hline : HasDerivAt (fun t : ℝ ↦ poincareIntegral z₀ C (jet2Line z k t))
      (jet2Partial k (poincareIntegral z₀ C) z) 0 := by
    have hpot_d : DifferentiableAt ℝ (poincareIntegral z₀ C) (jet2Line z k 0) := by
      rw [jet2Line_zero]
      exact (hpot_sm.contDiffAt (Metric.isOpen_ball.mem_nhds hz)).differentiableAt (by decide)
    have hln : HasDerivAt (jet2Line z k) (Pi.single k (1 : ℝ)) 0 := by
      have heq : jet2Line z k = fun t : ℝ ↦ z + t • Pi.single k (1 : ℝ) := by
        ext t j
        by_cases hji : j = k
        · subst hji; simp [jet2Line_apply_self]
        · simp [hji]
      rw [heq]
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single k (1 : ℝ))).const_add z
    have hcomp := hpot_d.hasFDerivAt.comp_hasDerivAt 0 hln
    rw [jet2Line_zero, ← jet2Partial_eq_fderiv_basis
      ((hpot_sm.contDiffAt (Metric.isOpen_ball.mem_nhds hz)).differentiableAt (by decide))] at hcomp
    exact hcomp
  have hexp := (Real.hasDerivAt_exp (poincareIntegral z₀ C (jet2Line z k 0))).comp 0 hline
  rw [jet2Line_zero, hpot_part z hz k] at hexp
  simpa [Function.comp_def, mul_comm] using hexp.deriv

/-! ### 2. Factorization along `q`-independent and scalar-submersion maps -/

/-- **Factorization through `projJet1` when `partialQ = 0`**: if `g : Jet2 → ℝ` is smooth on
`Metric.ball z₀ r` (`0 < r`) and satisfies `partialQ g z = 0` everywhere on `Metric.ball z₀ r`,
then `g` factors as `g z = g₀ (projJet1 z)` on `Metric.ball z₀ (r / 2)` for a smooth function
`g₀ : Jet1 → ℝ` defined on an open neighborhood `U₁` of `projJet1 '' Metric.ball z₀ (r / 2)`. -/
theorem factor_through_projJet1_of_partialQ_zero {z₀ : Jet2} {r : ℝ} (hr : 0 < r)
    {g : Jet2 → ℝ} (hg : ContDiffOn ℝ ∞ g (Metric.ball z₀ r))
    (hq : ∀ z ∈ Metric.ball z₀ r, partialQ g z = 0) :
    ∃ (U₁ : Set Jet1) (g₀ : Jet1 → ℝ),
      IsOpen U₁ ∧
      ContDiffOn ℝ ∞ g₀ U₁ ∧
      (∀ z ∈ Metric.ball z₀ (r / 2), projJet1 z ∈ U₁) ∧
      (∀ z ∈ Metric.ball z₀ (r / 2), g z = g₀ (projJet1 z)) := by
  let lift : Jet1 → Jet2 := fun w ↦ mkJet2 (w 0) (w 1) (w 2) (z₀ 3)
  let U₁ : Set Jet1 := lift ⁻¹' Metric.ball z₀ r
  let g₀ : Jet1 → ℝ := g ∘ lift
  have hlift_cd : ContDiff ℝ ∞ lift :=
    contDiff_pi.mpr fun i ↦ by
      fin_cases i
      · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0).contDiff
      · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1).contDiff
      · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2).contDiff
      · exact contDiff_const
  have hU₁ : IsOpen U₁ := Metric.isOpen_ball.preimage hlift_cd.continuous
  have hg₀ : ContDiffOn ℝ ∞ g₀ U₁ := hg.comp hlift_cd.contDiffOn (fun _ hw ↦ hw)
  have hproj_mem : ∀ z ∈ Metric.ball z₀ (r / 2), projJet1 z ∈ U₁ := by
    intro z hz
    rw [Metric.mem_ball, dist_pi_lt_iff (half_pos hr)] at hz
    change lift (projJet1 z) ∈ Metric.ball z₀ r
    rw [Metric.mem_ball, dist_pi_lt_iff hr]
    intro i
    fin_cases i
    · exact (hz 0).trans (half_lt_self hr)
    · exact (hz 1).trans (half_lt_self hr)
    · exact (hz 2).trans (half_lt_self hr)
    · change dist (z₀ 3) (z₀ 3) < r
      rw [dist_self]
      exact hr
  refine ⟨U₁, g₀, hU₁, hg₀, hproj_mem, fun z hz ↦ ?_⟩
  let z' : Jet2 := lift (projJet1 z)
  have hz_ball : z ∈ Metric.ball z₀ r := Metric.ball_subset_ball (half_le_self hr.le) hz
  have hz'_ball : z' ∈ Metric.ball z₀ r := hproj_mem z hz
  have hconv : Convex ℝ (Metric.ball z₀ r) := convex_ball z₀ r
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, z' + t • (z - z') ∈ Metric.ball z₀ r := by
    intro t ht
    have heq : z' + t • (z - z') = (1 - t) • z' + t • z := by
      ext i; simp; ring
    rw [heq]
    exact hconv hz'_ball hz_ball (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have hdiff_z : z - z' = (z 3 - z₀ 3) • Pi.single (3 : Fin 4) 1 := by
    ext i
    fin_cases i <;>
      simp [z', lift, projJet1_def, mkJet1_def, mkJet2_def, xCoord_def, uCoord_def, pCoord_def]
  let γ : ℝ → ℝ := fun t ↦ g (z' + t • (z - z'))
  have hγ_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt γ 0 t := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    have hmt := hseg t ht
    have hgd := (hg.contDiffAt (Metric.isOpen_ball.mem_nhds hmt)).differentiableAt (by decide)
    have hl : HasDerivAt (fun s : ℝ ↦ z' + s • (z - z')) (z - z') t := by
      simpa using ((hasDerivAt_id t).smul_const (z - z')).const_add z'
    have hc := hgd.hasFDerivAt.comp_hasDerivAt t hl
    refine hc.congr_deriv ?_
    have hd_arg : (fderiv ℝ g (z' + t • (z - z'))) (z - z') =
        (z 3 - z₀ 3) * jet2Partial 3 g (z' + t • (z - z')) := by
      calc (fderiv ℝ g (z' + t • (z - z'))) (z - z')
          = (fderiv ℝ g (z' + t • (z - z'))) ((z 3 - z₀ 3) • Pi.single (3 : Fin 4) 1) := by
              rw [hdiff_z]
        _ = (z 3 - z₀ 3) * jet2Partial 3 g (z' + t • (z - z')) := by
              rw [map_smul, smul_eq_mul, ← jet2Partial_eq_fderiv_basis hgd]
    rw [hd_arg, ← partialQ_def, hq _ hmt, mul_zero]
  have heq01 := intervalIntegral.integral_eq_sub_of_hasDerivAt hγ_deriv intervalIntegrable_const
  rw [intervalIntegral.integral_zero] at heq01
  have hγ01 : γ 1 = γ 0 := sub_eq_zero.mp heq01.symm
  simpa [γ, g₀, z'] using hγ01

private def coordSwapLinEquiv (j₀ : Fin 4) (c : Fin 4 → ℝ) (hc : c j₀ ≠ 0) : Jet2 ≃L[ℝ] Jet2 :=
  let fwd : Jet2 →ₗ[ℝ] Jet2 :=
    { toFun := fun v ↦ Function.update v j₀ (∑ i : Fin 4, v i * c i)
      map_add' := fun u v ↦ by
        ext k; by_cases hk : k = j₀
        · subst hk; simp [add_mul, Finset.sum_add_distrib]
        · simp [hk]
      map_smul' := fun r v ↦ by
        ext k; by_cases hk : k = j₀
        · subst hk; simp [mul_assoc, Finset.mul_sum]
        · simp [hk] }
  let inv : Jet2 →ₗ[ℝ] Jet2 :=
    { toFun := fun w ↦ Function.update w j₀
        ((w j₀ - ∑ i ∈ Finset.univ.erase j₀, w i * c i) / c j₀)
      map_add' := fun u w ↦ by
        ext k; by_cases hk : k = j₀
        · subst hk; simp only [Function.update_self, Pi.add_apply, add_mul, Finset.sum_add_distrib]
          ring
        · simp [hk]
      map_smul' := fun r w ↦ by
        ext k; by_cases hk : k = j₀
        · subst hk
          simp only [Function.update_self, Pi.smul_apply, smul_eq_mul, mul_assoc,
            ← Finset.mul_sum, RingHom.id_apply]
          ring
        · simp [hk] }
  LinearEquiv.toContinuousLinearEquiv
    { toLinearMap := fwd
      invFun := inv
      left_inv := fun v ↦ by
        ext k; by_cases hk : k = j₀
        · subst hk
          have hsum : ∑ i : Fin 4, v i * c i =
              v k * c k + ∑ i ∈ Finset.univ.erase k, v i * c i := by
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
          have herase :
              ∑ i ∈ Finset.univ.erase k,
                Function.update v k (∑ j : Fin 4, v j * c j) i * c i =
              ∑ i ∈ Finset.univ.erase k, v i * c i := by
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
          simp only [fwd, inv, LinearMap.coe_mk, AddHom.coe_mk, Function.update_self]
          rw [herase, hsum]
          field_simp
          ring
        · simp [fwd, inv, hk]
      right_inv := fun w ↦ by
        ext k; by_cases hk : k = j₀
        · subst hk
          have hsum : ∑ i : Fin 4,
              Function.update w k ((w k - ∑ j ∈ Finset.univ.erase k, w j * c j) / c k) i * c i =
              ((w k - ∑ j ∈ Finset.univ.erase k, w j * c j) / c k) * c k +
                ∑ i ∈ Finset.univ.erase k, w i * c i := by
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k), Function.update_self]
            congr 1
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
          simp only [fwd, inv, LinearMap.coe_mk, AddHom.coe_mk, Function.update_self, hsum]
          field_simp; ring
        · simp [fwd, inv, hk] }

private theorem coordSwapLinEquiv_apply_self (j₀ : Fin 4) (c : Fin 4 → ℝ) (hc : c j₀ ≠ 0)
    (v : Jet2) : coordSwapLinEquiv j₀ c hc v j₀ = ∑ i : Fin 4, v i * c i := by
  simp [coordSwapLinEquiv]

private theorem coordSwapLinEquiv_apply_ne (j₀ : Fin 4) (c : Fin 4 → ℝ) (hc : c j₀ ≠ 0)
    {k : Fin 4} (hk : k ≠ j₀) (v : Jet2) : coordSwapLinEquiv j₀ c hc v k = v k := by
  simp [coordSwapLinEquiv, hk]

/-- **Factorization through a smooth scalar submersion on an open ball**: if
`phiTilde, g : Jet2 → ℝ` are smooth on `Metric.ball z₀ r` (`0 < r`), `fderiv ℝ phiTilde z₀ ≠ 0`,
and `fderiv ℝ g z` vanishes on `ker (fderiv ℝ phiTilde z)` for all `z ∈ Metric.ball z₀ r`, then
there exist `r' > 0` (`r' ≤ r`), an open neighborhood `I` of `phiTilde z₀`, and a smooth `κ : ℝ → ℝ`
on `I` such that `phiTilde z ∈ I` and `g z = κ (phiTilde z)` for all `z ∈ Metric.ball z₀ r'`. -/
theorem exists_factor_through_submersion_ball {z₀ : Jet2} {r : ℝ} (hr : 0 < r)
    {phiTilde g : Jet2 → ℝ}
    (hphiTilde : ContDiffOn ℝ ∞ phiTilde (Metric.ball z₀ r))
    (hg : ContDiffOn ℝ ∞ g (Metric.ball z₀ r))
    (hsubm : fderiv ℝ phiTilde z₀ ≠ 0)
    (hker : ∀ z ∈ Metric.ball z₀ r, ∀ v : Jet2,
      fderiv ℝ phiTilde z v = 0 → fderiv ℝ g z v = 0) :
    ∃ (r' : ℝ) (I : Set ℝ) (κ : ℝ → ℝ),
      0 < r' ∧ r' ≤ r ∧ IsOpen I ∧ phiTilde z₀ ∈ I ∧ ContDiffOn ℝ ∞ κ I ∧
      ∀ z ∈ Metric.ball z₀ r', phiTilde z ∈ I ∧ g z = κ (phiTilde z) := by
  have hj₀ : ∃ j₀ : Fin 4, jet2Partial j₀ phiTilde z₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hsubm
    ext v
    have hv : v = ∑ k : Fin 4, v k • Pi.single k (1 : ℝ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    have hφd := (hphiTilde.contDiffAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))).differentiableAt (by decide)
    rw [hv, map_sum, zero_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [map_smul, smul_eq_mul, ← jet2Partial_eq_fderiv_basis hφd, hall k, mul_zero]
  obtain ⟨j₀, hj₀ne⟩ := hj₀
  let Ψ : Jet2 → Jet2 := fun z ↦ Function.update z j₀ (phiTilde z)
  have hΨ_cd : ContDiffOn ℝ ∞ Ψ (Metric.ball z₀ r) := by
    rw [contDiffOn_pi]
    intro k
    by_cases hk : k = j₀
    · subst hk; simpa [Ψ] using hphiTilde
    · have heq : (fun z : Jet2 ↦ Ψ z k) = fun z ↦ z k := by funext z; simp [Ψ, hk]
      rw [heq]; exact (contDiff_pi.mp contDiff_id k).contDiffOn
  let c : Fin 4 → ℝ := fun i ↦ jet2Partial i phiTilde z₀
  let eL : Jet2 ≃L[ℝ] Jet2 := coordSwapLinEquiv j₀ c hj₀ne
  have hΨ_fderiv : HasFDerivAt Ψ (eL : Jet2 →L[ℝ] Jet2) z₀ := by
    have hφd := (hphiTilde.contDiffAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))).differentiableAt (by decide)
    have heL_pi : (eL : Jet2 →L[ℝ] Jet2) =
        ContinuousLinearMap.pi fun k : Fin 4 ↦
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) k).comp
            (eL : Jet2 →L[ℝ] Jet2) :=
      ContinuousLinearMap.ext fun _ ↦ rfl
    rw [heL_pi, hasFDerivAt_pi]
    intro k
    by_cases hk : k = j₀
    · subst hk
      have hΨk : (fun z : Jet2 ↦ Ψ z k) = phiTilde := by
        funext z; simp [Ψ]
      rw [hΨk]
      refine hφd.hasFDerivAt.congr_fderiv ?_
      ext v
      have hv : v = ∑ i : Fin 4, v i • Pi.single i (1 : ℝ) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hv]
      rw [map_sum]
      rw [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.proj_apply,
        ContinuousLinearEquiv.coe_coe]
      rw [coordSwapLinEquiv_apply_self]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hpi : fderiv ℝ phiTilde z₀ (Pi.single i (1 : ℝ)) = jet2Partial i phiTilde z₀ :=
        (jet2Partial_eq_fderiv_basis (i := i) hφd).symm
      rw [map_smul, smul_eq_mul, hpi]
    · have heq : (fun z : Jet2 ↦ Ψ z k) = fun z ↦ z k := by funext z; simp [Ψ, hk]
      rw [heq]
      refine (ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin 4 ↦ ℝ) k).hasFDerivAt.congr_fderiv ?_
      ext v
      rw [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.proj_apply,
        ContinuousLinearEquiv.coe_coe]
      change _ = eL v k
      rw [coordSwapLinEquiv_apply_ne _ _ _ hk]
  have hΨ_at : ContDiffAt ℝ ∞ Ψ z₀ :=
    hΨ_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))
  let Φh := hΨ_at.toOpenPartialHomeomorph Ψ hΨ_fderiv (by decide)
  have hz₀_src : z₀ ∈ Φh.source := hΨ_at.mem_toOpenPartialHomeomorph_source hΨ_fderiv (by decide)
  have hw₀_tgt : Ψ z₀ ∈ Φh.target :=
    hΨ_at.image_mem_toOpenPartialHomeomorph_target hΨ_fderiv (by decide)
  have hj₀_cont : ContinuousAt (fun z : Jet2 ↦ jet2Partial j₀ phiTilde z) z₀ := by
    have hphi_succ : ContDiffOn ℝ ((⊤ : ℕ∞) + 1) phiTilde (Metric.ball z₀ r) := hphiTilde
    have hfd_c : ContinuousAt (fderiv ℝ phiTilde) z₀ :=
      (hphi_succ.contDiffAt
        (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))).fderiv_right_succ.continuousAt
    let ev0 : (Jet2 →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (Pi.single j₀ (1 : ℝ))
    have hev : (fun z : Jet2 ↦ jet2Partial j₀ phiTilde z) =ᶠ[𝓝 z₀]
        (fun z : Jet2 ↦ ev0 (fderiv ℝ phiTilde z)) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr)] with z hz
      exact jet2Partial_eq_fderiv_basis
        ((hphiTilde.contDiffAt (Metric.isOpen_ball.mem_nhds hz)).differentiableAt (by decide))
    exact (ev0.continuous.continuousAt.comp hfd_c).congr_of_eventuallyEq hev
  have hj₀_ne_ev : ∀ᶠ z in 𝓝 z₀, jet2Partial j₀ phiTilde z ≠ 0 :=
    hj₀_cont.eventually_ne hj₀ne
  obtain ⟨U_ne, hU_ne_sub, hU_ne_open, hz₀_Une⟩ := mem_nhds_iff.mp hj₀_ne_ev
  let W_good := Φh.target ∩ Φh.symm ⁻¹' (Metric.ball z₀ r ∩ U_ne)
  have hW_good_open : IsOpen W_good :=
    Φh.continuousOn_symm.isOpen_inter_preimage Φh.open_target
      (Metric.isOpen_ball.inter hU_ne_open)
  have hw₀_Wgood : Ψ z₀ ∈ W_good := by
    refine ⟨hw₀_tgt, ?_⟩
    change Φh.symm (Φh z₀) ∈ Metric.ball z₀ r ∩ U_ne
    rw [Φh.left_inv hz₀_src]
    exact ⟨Metric.mem_ball_self hr, hz₀_Une⟩
  have hsym_Wgood : ContDiffOn ℝ ∞ Φh.symm W_good := by
    intro w hw
    have hw_tgt : w ∈ Φh.target := hw.1
    have hzw_ball : Φh.symm w ∈ Metric.ball z₀ r := hw.2.1
    have hzw_ne : jet2Partial j₀ phiTilde (Φh.symm w) ≠ 0 := hU_ne_sub hw.2.2
    let eLw : Jet2 ≃L[ℝ] Jet2 :=
      coordSwapLinEquiv j₀ (fun i ↦ jet2Partial i phiTilde (Φh.symm w)) hzw_ne
    have hΨw_fderiv : HasFDerivAt Ψ (eLw : Jet2 →L[ℝ] Jet2) (Φh.symm w) := by
      have hφdw := (hphiTilde.contDiffAt (Metric.isOpen_ball.mem_nhds hzw_ball)).differentiableAt
        (by decide)
      have heLw_pi : (eLw : Jet2 →L[ℝ] Jet2) =
          ContinuousLinearMap.pi fun k : Fin 4 ↦
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) k).comp
              (eLw : Jet2 →L[ℝ] Jet2) :=
        ContinuousLinearMap.ext fun _ ↦ rfl
      rw [heLw_pi, hasFDerivAt_pi]
      intro k
      by_cases hk : k = j₀
      · subst hk
        have hΨk : (fun z : Jet2 ↦ Ψ z k) = phiTilde := by funext z; simp [Ψ]
        rw [hΨk]
        refine hφdw.hasFDerivAt.congr_fderiv ?_
        ext v
        have hv : v = ∑ i : Fin 4, v i • Pi.single i (1 : ℝ) := by
          ext j; simp [Finset.sum_apply, Pi.single_apply]
        conv_lhs => rw [hv]
        rw [map_sum]
        rw [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.proj_apply,
          ContinuousLinearEquiv.coe_coe]
        rw [coordSwapLinEquiv_apply_self]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hpi : fderiv ℝ phiTilde (Φh.symm w) (Pi.single i (1 : ℝ)) =
            jet2Partial i phiTilde (Φh.symm w) :=
          (jet2Partial_eq_fderiv_basis (i := i) hφdw).symm
        rw [map_smul, smul_eq_mul, hpi]
      · have heq : (fun z : Jet2 ↦ Ψ z k) = fun z ↦ z k := by funext z; simp [Ψ, hk]
        rw [heq]
        refine (ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : Fin 4 ↦ ℝ) k).hasFDerivAt.congr_fderiv ?_
        ext v
        rw [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.proj_apply,
          ContinuousLinearEquiv.coe_coe]
        change _ = eLw v k
        rw [coordSwapLinEquiv_apply_ne _ _ _ hk]
    have hsym_w_cd : ContDiffAt ℝ ∞ Φh.symm w :=
      Φh.contDiffAt_symm hw_tgt hΨw_fderiv
        (hΨ_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hzw_ball))
    exact hsym_w_cd.contDiffWithinAt
  obtain ⟨δ, hδ_pos, hball_W⟩ := Metric.isOpen_iff.mp hW_good_open (Ψ z₀) hw₀_Wgood
  let lineI : ℝ → Jet2 := fun s ↦ Function.update (Ψ z₀) j₀ s
  have hlineI_cd : ContDiff ℝ ∞ lineI :=
    contDiff_pi.mpr fun k ↦ by
      by_cases hk : k = j₀
      · subst hk
        have hid : ContDiff ℝ ∞ (fun s : ℝ ↦ s) := contDiff_id
        simpa [lineI] using hid
      · have heq : (fun s : ℝ ↦ lineI s k) = fun _ ↦ Ψ z₀ k := by funext s; simp [lineI, hk]
        rw [heq]; exact contDiff_const
  let I : Set ℝ := lineI ⁻¹' Metric.ball (Ψ z₀) δ
  have hI_open : IsOpen I := Metric.isOpen_ball.preimage hlineI_cd.continuous
  have hφz₀_I : phiTilde z₀ ∈ I := by
    change lineI (phiTilde z₀) ∈ Metric.ball (Ψ z₀) δ
    have heq : lineI (phiTilde z₀) = Ψ z₀ := by
      ext k; by_cases hk : k = j₀ <;> simp [lineI, Ψ, hk]
    rw [heq]; exact Metric.mem_ball_self hδ_pos
  let κ : ℝ → ℝ := fun s ↦ g (Φh.symm (lineI s))
  have hκ_cd : ContDiffOn ℝ ∞ κ I := by
    have hsym_W : ContDiffOn ℝ ∞ Φh.symm (Metric.ball (Ψ z₀) δ) :=
      hsym_Wgood.mono hball_W
    exact hg.comp (hsym_W.comp hlineI_cd.contDiffOn (fun _ hs ↦ hs))
      (fun s hs ↦ (hball_W hs).2.1)
  let V_dom := (Metric.ball z₀ r ∩ Φh.source) ∩ (Ψ ⁻¹' Metric.ball (Ψ z₀) δ)
  have hV_open' : IsOpen V_dom := by
    have h1 : IsOpen (Metric.ball z₀ r ∩ Φh.source) := Metric.isOpen_ball.inter Φh.open_source
    have h2 : IsOpen (Metric.ball z₀ r ∩ Ψ ⁻¹' Metric.ball (Ψ z₀) δ) :=
      hΨ_cd.continuousOn.isOpen_inter_preimage Metric.isOpen_ball Metric.isOpen_ball
    have heqV : V_dom =
        (Metric.ball z₀ r ∩ Φh.source) ∩ (Metric.ball z₀ r ∩ Ψ ⁻¹' Metric.ball (Ψ z₀) δ) := by
      ext z; simp [V_dom]; tauto
    rw [heqV]; exact h1.inter h2
  have hz₀_V : z₀ ∈ V_dom :=
    ⟨⟨Metric.mem_ball_self hr, hz₀_src⟩, Metric.mem_ball_self hδ_pos⟩
  obtain ⟨r', hr'_pos, hr'_sub⟩ := Metric.isOpen_iff.mp hV_open' z₀ hz₀_V
  refine ⟨min r' r, I, κ, lt_min hr'_pos hr, min_le_right _ _, hI_open, hφz₀_I, hκ_cd,
    fun z hz ↦ ?_⟩
  have hzV := hr'_sub (Metric.ball_subset_ball (min_le_left _ _) hz)
  have hΨz_ball : Ψ z ∈ Metric.ball (Ψ z₀) δ := hzV.2
  have hφz_I : phiTilde z ∈ I := by
    change lineI (phiTilde z) ∈ Metric.ball (Ψ z₀) δ
    rw [Metric.mem_ball, dist_pi_lt_iff hδ_pos] at hΨz_ball ⊢
    intro k
    by_cases hk : k = j₀
    · subst hk; simpa [lineI, Ψ] using hΨz_ball k
    · have hl : lineI (phiTilde z) k = Ψ z₀ k := by simp [lineI, hk]
      rw [hl, dist_self]; exact hδ_pos
  refine ⟨hφz_I, ?_⟩
  let h : Jet2 → ℝ := fun w ↦ g (Φh.symm w)
  have hsym_W : ContDiffOn ℝ ∞ Φh.symm (Metric.ball (Ψ z₀) δ) :=
    hsym_Wgood.mono hball_W
  have hh_cd : ContDiffOn ℝ ∞ h (Metric.ball (Ψ z₀) δ) :=
    hg.comp hsym_W (fun w hw ↦ (hball_W hw).2.1)
  have hh_part : ∀ w ∈ Metric.ball (Ψ z₀) δ, ∀ i : Fin 4, i ≠ j₀ → jet2Partial i h w = 0 := by
    intro w hw i hij
    have hw_tgt : w ∈ Φh.target := (hball_W hw).1
    have hsym_w : Φh.symm w ∈ Metric.ball z₀ r := (hball_W hw).2.1
    have hsym_d : DifferentiableAt ℝ Φh.symm w :=
      (hsym_W.contDiffAt (Metric.isOpen_ball.mem_nhds hw)).differentiableAt (by decide)
    have hgd : DifferentiableAt ℝ g (Φh.symm w) :=
      (hg.contDiffAt (Metric.isOpen_ball.mem_nhds hsym_w)).differentiableAt (by decide)
    have hΨd : DifferentiableAt ℝ Ψ (Φh.symm w) :=
      (hΨ_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hsym_w)).differentiableAt (by decide)
    have hid_ev : (fun y : Jet2 ↦ Ψ (Φh.symm y)) =ᶠ[𝓝 w] id := by
      filter_upwards [Φh.open_target.mem_nhds hw_tgt] with y hy
      exact Φh.right_inv hy
    have hfd_id : fderiv ℝ (Ψ ∘ Φh.symm) w = ContinuousLinearMap.id ℝ Jet2 :=
      (hasFDerivAt_id w).congr_of_eventuallyEq hid_ev |>.fderiv
    have hchain := fderiv_comp w hΨd hsym_d
    rw [hfd_id] at hchain
    have hproj_j₀ : (fderiv ℝ Ψ (Φh.symm w) (fderiv ℝ Φh.symm w (Pi.single i 1))) j₀ =
        fderiv ℝ phiTilde (Φh.symm w) (fderiv ℝ Φh.symm w (Pi.single i 1)) := by
      have hΨ_pi := fderiv_pi (φ := fun k (z : Jet2) ↦ Ψ z k) (fun k : Fin 4 ↦
        (((contDiffOn_pi.mp hΨ_cd k).contDiffAt
          (Metric.isOpen_ball.mem_nhds hsym_w)).differentiableAt (by decide)))
      rw [hΨ_pi, ContinuousLinearMap.pi_apply]
      have hΨj₀ : (fun x : Jet2 ↦ Ψ x j₀) = phiTilde := by
        funext x; simp [Ψ]
      rw [hΨj₀]
    have hker_arg : fderiv ℝ phiTilde (Φh.symm w) (fderiv ℝ Φh.symm w (Pi.single i 1)) = 0 := by
      rw [← hproj_j₀]
      have hcomp_app := DFunLike.congr_fun hchain (Pi.single i 1)
      rw [ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply] at hcomp_app
      rw [← hcomp_app, Pi.single_eq_of_ne hij.symm]
    rw [jet2Partial_eq_fderiv_basis
      ((hh_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hw)).differentiableAt (by decide))]
    change fderiv ℝ (g ∘ Φh.symm) w (Pi.single i 1) = 0
    rw [fderiv_comp w hgd hsym_d, ContinuousLinearMap.comp_apply]
    exact hker (Φh.symm w) hsym_w _ hker_arg
  have hconst_seg : ∀ (w₁ w₂ : Jet2) (i : Fin 4), i ≠ j₀ →
      w₁ ∈ Metric.ball (Ψ z₀) δ → w₂ ∈ Metric.ball (Ψ z₀) δ →
      (∀ k : Fin 4, k ≠ i → w₂ k = w₁ k) → h w₂ = h w₁ := by
    intro w₁ w₂ i hij hw₁ hw₂ hsame
    have hconv := convex_ball (Ψ z₀) δ
    have hdiff_w : w₂ - w₁ = (w₂ i - w₁ i) • Pi.single i 1 := by
      ext k; by_cases hki : k = i
      · subst hki; simp
      · simp [hki, hsame k hki]
    let γ : ℝ → ℝ := fun t ↦ h (w₁ + t • (w₂ - w₁))
    have hγ : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt γ 0 t := by
      intro t ht
      rw [Set.uIcc_of_le zero_le_one] at ht
      have hwt : w₁ + t • (w₂ - w₁) ∈ Metric.ball (Ψ z₀) δ := by
        have heq : w₁ + t • (w₂ - w₁) = (1 - t) • w₁ + t • w₂ := by ext k; simp; ring
        rw [heq]; exact hconv hw₁ hw₂ (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
      have hhd := (hh_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hwt)).differentiableAt (by decide)
      have hl : HasDerivAt (fun s : ℝ ↦ w₁ + s • (w₂ - w₁)) (w₂ - w₁) t := by
        simpa using ((hasDerivAt_id t).smul_const (w₂ - w₁)).const_add w₁
      refine (hhd.hasFDerivAt.comp_hasDerivAt t hl).congr_deriv ?_
      have h0 : (fderiv ℝ h (w₁ + t • (w₂ - w₁))) (Pi.single i 1) = 0 := by
        rw [← jet2Partial_eq_fderiv_basis hhd, hh_part _ hwt i hij]
      rw [show (fderiv ℝ h (w₁ + t • (w₂ - w₁))) (w₂ - w₁) =
        (fderiv ℝ h (w₁ + t • (w₂ - w₁))) ((w₂ i - w₁ i) • Pi.single i 1) by rw [hdiff_w],
        map_smul, smul_eq_mul, h0, mul_zero]
    have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt hγ intervalIntegrable_const
    rw [intervalIntegral.integral_zero] at heq
    simpa [γ] using (sub_eq_zero.mp heq.symm)
  let p₀ := lineI (phiTilde z)
  let p₁ := Function.update p₀ 0 (if (0 : Fin 4) = j₀ then p₀ 0 else Ψ z 0)
  let p₂ := Function.update p₁ 1 (if (1 : Fin 4) = j₀ then p₁ 1 else Ψ z 1)
  let p₃ := Function.update p₂ 2 (if (2 : Fin 4) = j₀ then p₂ 2 else Ψ z 2)
  let p₄ := Function.update p₃ 3 (if (3 : Fin 4) = j₀ then p₃ 3 else Ψ z 3)
  have hp_ball : ∀ (q : Jet2), (∀ k : Fin 4, q k = p₀ k ∨ q k = Ψ z k) →
      q ∈ Metric.ball (Ψ z₀) δ := by
    intro q hq
    have hp₀_ball : p₀ ∈ Metric.ball (Ψ z₀) δ := hφz_I
    rw [Metric.mem_ball, dist_pi_lt_iff hδ_pos] at hp₀_ball hΨz_ball ⊢
    intro k
    rcases hq k with h1 | h2
    · rw [h1]; exact hp₀_ball k
    · rw [h2]; exact hΨz_ball k
  have hupd_mem : ∀ (q : Jet2) (i : Fin 4) (val : ℝ),
      (∀ k : Fin 4, q k = p₀ k ∨ q k = Ψ z k) →
      (val = p₀ i ∨ val = Ψ z i) →
      ∀ k : Fin 4, Function.update q i val k = p₀ k ∨ Function.update q i val k = Ψ z k := by
    intro q i val hq hval k
    by_cases hki : k = i
    · subst hki; simpa using hval
    · simpa [hki] using hq k
  have hp₀_mem : ∀ k : Fin 4, p₀ k = p₀ k ∨ p₀ k = Ψ z k := fun _ ↦ Or.inl rfl
  have hp₁_mem : ∀ k : Fin 4, p₁ k = p₀ k ∨ p₁ k = Ψ z k :=
    hupd_mem p₀ 0 _ hp₀_mem (by split_ifs <;> simp)
  have hp₂_mem : ∀ k : Fin 4, p₂ k = p₀ k ∨ p₂ k = Ψ z k :=
    hupd_mem p₁ 1 _ hp₁_mem (by
      by_cases h : (1 : Fin 4) = j₀
      · rw [ite_eq_left_iff.mpr fun hn ↦ absurd h hn]; exact hp₁_mem 1
      · rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp h]; exact Or.inr rfl)
  have hp₃_mem : ∀ k : Fin 4, p₃ k = p₀ k ∨ p₃ k = Ψ z k :=
    hupd_mem p₂ 2 _ hp₂_mem (by
      by_cases h : (2 : Fin 4) = j₀
      · rw [ite_eq_left_iff.mpr fun hn ↦ absurd h hn]; exact hp₂_mem 2
      · rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp h]; exact Or.inr rfl)
  have hp₄_mem : ∀ k : Fin 4, p₄ k = p₀ k ∨ p₄ k = Ψ z k :=
    hupd_mem p₃ 3 _ hp₃_mem (by
      by_cases h : (3 : Fin 4) = j₀
      · rw [ite_eq_left_iff.mpr fun hn ↦ absurd h hn]; exact hp₃_mem 3
      · rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp h]; exact Or.inr rfl)
  have hp₀ : p₀ ∈ Metric.ball (Ψ z₀) δ := hφz_I
  have hp₁ : p₁ ∈ Metric.ball (Ψ z₀) δ := hp_ball p₁ hp₁_mem
  have hp₂ : p₂ ∈ Metric.ball (Ψ z₀) δ := hp_ball p₂ hp₂_mem
  have hp₃ : p₃ ∈ Metric.ball (Ψ z₀) δ := hp_ball p₃ hp₃_mem
  have hp₄ : p₄ ∈ Metric.ball (Ψ z₀) δ := hp_ball p₄ hp₄_mem
  have hstep0 : h p₁ = h p₀ := by
    by_cases hj : (0 : Fin 4) = j₀
    · have : p₁ = p₀ := by ext k; by_cases hk : k = 0 <;> simp [p₁, hk, hj]
      rw [this]
    · exact hconst_seg p₀ p₁ 0 hj hp₀ hp₁ fun k hk ↦ by simp [p₁, hk]
  have hstep1 : h p₂ = h p₁ := by
    by_cases hj : (1 : Fin 4) = j₀
    · have : p₂ = p₁ := by ext k; by_cases hk : k = 1 <;> simp [p₂, hk, hj]
      rw [this]
    · exact hconst_seg p₁ p₂ 1 hj hp₁ hp₂ fun k hk ↦ by simp [p₂, hk]
  have hstep2 : h p₃ = h p₂ := by
    by_cases hj : (2 : Fin 4) = j₀
    · have : p₃ = p₂ := by ext k; by_cases hk : k = 2 <;> simp [p₃, hk, hj]
      rw [this]
    · exact hconst_seg p₂ p₃ 2 hj hp₂ hp₃ fun k hk ↦ by simp [p₃, hk]
  have hstep3 : h p₄ = h p₃ := by
    by_cases hj : (3 : Fin 4) = j₀
    · have : p₄ = p₃ := by ext k; by_cases hk : k = 3 <;> simp [p₄, hk, hj]
      rw [this]
    · exact hconst_seg p₃ p₄ 3 hj hp₃ hp₄ fun k hk ↦ by simp [p₄, hk]
  have hp₄_eq : p₄ = Ψ z := by
    ext k
    fin_cases k <;> fin_cases j₀ <;> simp [p₄, p₃, p₂, p₁, p₀, lineI, Ψ]
  have hleft_z : Φh.symm (Ψ z) = z := by
    change Φh.symm (Φh z) = z
    exact Φh.left_inv hzV.1.2
  calc g z = g (Φh.symm (Ψ z)) := by rw [hleft_z]
    _ = h (Ψ z) := rfl
    _ = h p₄ := by rw [hp₄_eq]
    _ = h p₀ := by rw [hstep3, hstep2, hstep1, hstep0]
    _ = κ (phiTilde z) := rfl

/-! ### 3. Local Frobenius integration on open balls in `Jet2` -/

/-- **General local Frobenius theorem on open balls in `Jet2`**: if
`Φ : Fin 4 → Jet2 → (Fin d → ℝ) → (Fin d → ℝ)` is smooth on `Metric.ball z₀ r ×ˢ Set.univ`
(`0 < r`) and satisfies the Frobenius involutivity condition
`∂_{z_j} Φ_k(z, y) + D_y Φ_k(z, y)(Φ_j(z, y)) = ∂_{z_k} Φ_j(z, y) + D_y Φ_j(z, y)(Φ_k(z, y))`,
then for any `Y₀ : Fin d → ℝ` there exist `r' > 0` (`r' ≤ r`) and a smooth
`Y : Jet2 → Fin d → ℝ` on `Metric.ball z₀ r'` with `Y z₀ = Y₀` and
`∂_{z_j} Y(z) = Φ_j(z, Y(z))`. -/
theorem exists_smooth_pfaffian_vec_ball {d : ℕ} {z₀ : Jet2} {r : ℝ} (hr : 0 < r)
    {Φ : Fin 4 → Jet2 → (Fin d → ℝ) → (Fin d → ℝ)}
    (hΦ : ∀ k : Fin 4, ContDiffOn ℝ ∞
      (fun p : Jet2 × (Fin d → ℝ) ↦ Φ k p.1 p.2) (Metric.ball z₀ r ×ˢ Set.univ))
    (hcurv : ∀ z ∈ Metric.ball z₀ r, ∀ y : Fin d → ℝ, ∀ j k : Fin 4,
      (fun a : Fin d ↦ jet2Partial j (fun w ↦ Φ k w y a) z) +
        fderiv ℝ (fun u ↦ Φ k z u) y (Φ j z y) =
      (fun a : Fin d ↦ jet2Partial k (fun w ↦ Φ j w y a) z) +
        fderiv ℝ (fun u ↦ Φ j z u) y (Φ k z y))
    (Y₀ : Fin d → ℝ) :
    ∃ r' : ℝ, 0 < r' ∧ r' ≤ r ∧ ∃ Y : Jet2 → Fin d → ℝ,
      ContDiffOn ℝ ∞ Y (Metric.ball z₀ r') ∧
      Y z₀ = Y₀ ∧
      ∀ z ∈ Metric.ball z₀ r', ∀ j : Fin 4,
        (fun a : Fin d ↦ jet2Partial j (fun w ↦ Y w a) z) = Φ j z (Y z) := by
  let F_op : Jet2 × (Fin d → ℝ) → Jet2 →L[ℝ] (Fin d → ℝ) := fun p ↦
    ∑ k : Fin 4, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) k).smulRight
      (Φ k p.1 p.2)
  have hF_op : ContDiffOn ℝ ((⊤ : ℕ∞) + 1) F_op (Metric.ball z₀ r ×ˢ Set.univ) := by
    refine ContDiffOn.sum fun k _ ↦ ?_
    exact (ContinuousLinearMap.smulRightL ℝ Jet2 (Fin d → ℝ)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) k)).contDiff.comp_contDiffOn
      (hΦ k)
  have hint : ∀ᶠ p in 𝓝 (z₀, Y₀), TauCeti.IsFrobeniusIntegrableAt F_op p := by
    filter_upwards [(Metric.isOpen_ball.prod isOpen_univ).mem_nhds
      ⟨Metric.mem_ball_self hr, Set.mem_univ Y₀⟩] with p hp
    rw [TauCeti.isFrobeniusIntegrableAt_iff]
    intro v w
    have hΦ_d : ∀ k : Fin 4, DifferentiableAt ℝ (fun q : Jet2 × (Fin d → ℝ) ↦ Φ k q.1 q.2) p :=
      fun k ↦ ((hΦ k).contDiffAt
        ((Metric.isOpen_ball.prod isOpen_univ).mem_nhds hp)).differentiableAt (by decide)
    have hΦ1_d : ∀ k : Fin 4, DifferentiableAt ℝ (fun z : Jet2 ↦ Φ k z p.2) p.1 := by
      intro k
      have h1 : HasFDerivAt (fun z : Jet2 ↦ (z, p.2))
          (ContinuousLinearMap.inl ℝ Jet2 (Fin d → ℝ)) p.1 :=
        (hasFDerivAt_id p.1).prodMk (hasFDerivAt_const p.2 p.1)
      exact ((hΦ_d k).hasFDerivAt.comp p.1 h1).differentiableAt
    have hΦ2_d : ∀ k : Fin 4, DifferentiableAt ℝ (fun y : Fin d → ℝ ↦ Φ k p.1 y) p.2 := by
      intro k
      have h2 : HasFDerivAt (fun y : Fin d → ℝ ↦ (p.1, y))
          (ContinuousLinearMap.inr ℝ Jet2 (Fin d → ℝ)) p.2 :=
        (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)
      exact ((hΦ_d k).hasFDerivAt.comp p.2 h2).differentiableAt
    have hfd_F : ∀ (u : Jet2) (dy : Fin d → ℝ),
        fderiv ℝ F_op p (u, dy) =
          ∑ k : Fin 4, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) k).smulRight
            (fderiv ℝ (fun z ↦ Φ k z p.2) p.1 u + fderiv ℝ (fun y ↦ Φ k p.1 y) p.2 dy) := by
      intro u dy
      let L : Fin 4 → (Fin d → ℝ) →L[ℝ] (Jet2 →L[ℝ] (Fin d → ℝ)) := fun k ↦
        ContinuousLinearMap.smulRightL ℝ Jet2 (Fin d → ℝ)
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) k)
      have hsum : HasFDerivAt (fun q : Jet2 × (Fin d → ℝ) ↦ ∑ k : Fin 4, L k (Φ k q.1 q.2))
          (∑ k : Fin 4, (L k).comp (fderiv ℝ (fun q : Jet2 × (Fin d → ℝ) ↦ Φ k q.1 q.2) p)) p :=
        HasFDerivAt.fun_sum fun k _ ↦ (L k).hasFDerivAt.comp p (hΦ_d k).hasFDerivAt
      have hF_eq : F_op = fun q : Jet2 × (Fin d → ℝ) ↦ ∑ k : Fin 4, L k (Φ k q.1 q.2) := rfl
      rw [hF_eq, hsum.fderiv, sum_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [ContinuousLinearMap.comp_apply]
      have h1 : HasFDerivAt (fun z : Jet2 ↦ (z, p.2))
          (ContinuousLinearMap.inl ℝ Jet2 (Fin d → ℝ)) p.1 :=
        (hasFDerivAt_id p.1).prodMk (hasFDerivAt_const p.2 p.1)
      have h2 : HasFDerivAt (fun y : Fin d → ℝ ↦ (p.1, y))
          (ContinuousLinearMap.inr ℝ Jet2 (Fin d → ℝ)) p.2 :=
        (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)
      have hcd_prod := (hΦ_d k).hasFDerivAt
      have hcomp1 : HasFDerivAt
          ((fun q : Jet2 × (Fin d → ℝ) ↦ Φ k q.1 q.2) ∘ fun z : Jet2 ↦ (z, p.2))
          ((fderiv ℝ (fun q : Jet2 × (Fin d → ℝ) ↦ Φ k q.1 q.2) p).comp
            (ContinuousLinearMap.inl ℝ Jet2 (Fin d → ℝ))) p.1 :=
        hcd_prod.comp p.1 h1
      have hcomp2 : HasFDerivAt
          ((fun q : Jet2 × (Fin d → ℝ) ↦ Φ k q.1 q.2) ∘ fun y : Fin d → ℝ ↦ (p.1, y))
          ((fderiv ℝ (fun q : Jet2 × (Fin d → ℝ) ↦ Φ k q.1 q.2) p).comp
            (ContinuousLinearMap.inr ℝ Jet2 (Fin d → ℝ))) p.2 :=
        hcd_prod.comp p.2 h2
      have h1' : fderiv ℝ (fun z : Jet2 ↦ Φ k z p.2) p.1 =
          (fderiv ℝ (fun q : Jet2 × (Fin d → ℝ) ↦ Φ k q.1 q.2) p).comp
            (ContinuousLinearMap.inl ℝ Jet2 (Fin d → ℝ)) :=
        hcomp1.fderiv
      have h2' : fderiv ℝ (fun y : Fin d → ℝ ↦ Φ k p.1 y) p.2 =
          (fderiv ℝ (fun q : Jet2 × (Fin d → ℝ) ↦ Φ k q.1 q.2) p).comp
            (ContinuousLinearMap.inr ℝ Jet2 (Fin d → ℝ)) :=
        hcomp2.fderiv
      have heq1 : fderiv ℝ (fun z ↦ Φ k z p.2) p.1 u =
          fderiv ℝ (fun q : Jet2 × (Fin d → ℝ) ↦ Φ k q.1 q.2) p (u, 0) := by
        rw [h1', ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply]
      have heq2 : fderiv ℝ (fun y ↦ Φ k p.1 y) p.2 dy =
          fderiv ℝ (fun q : Jet2 × (Fin d → ℝ) ↦ Φ k q.1 q.2) p (0, dy) := by
        rw [h2', ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
      rw [heq1, heq2, ← map_add, Prod.mk_add_mk, add_zero, zero_add]
      rfl
    have heval : ∀ u1 u2 : Jet2,
        fderiv ℝ F_op p (u1, F_op p u1) u2 =
          ∑ k : Fin 4, u2 k •
            (fderiv ℝ (fun z ↦ Φ k z p.2) p.1 u1 +
              ∑ j : Fin 4, u1 j • fderiv ℝ (fun y ↦ Φ k p.1 y) p.2 (Φ j p.1 p.2)) := by
      intro u1 u2
      rw [hfd_F u1 (F_op p u1), sum_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hFp : F_op p u1 = ∑ j : Fin 4, u1 j • Φ j p.1 p.2 := by
        simp [F_op, sum_apply]
      simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply, hFp,
        map_sum, map_smul]
    rw [heval v w, heval w v]
    have hv_sum : ∀ k : Fin 4,
        fderiv ℝ (fun z ↦ Φ k z p.2) p.1 v =
          ∑ j : Fin 4, v j • (fun a : Fin d ↦ jet2Partial j (fun z ↦ Φ k z p.2 a) p.1) := by
      intro k
      have hv : v = ∑ j : Fin 4, v j • Pi.single j (1 : ℝ) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hv]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul]
      congr 1
      ext a
      have hka : DifferentiableAt ℝ (fun z : Jet2 ↦ Φ k z p.2 a) p.1 :=
        (differentiableAt_pi.mp (hΦ1_d k)) a
      rw [fderiv_pi (differentiableAt_pi.mp (hΦ1_d k)), ContinuousLinearMap.pi_apply,
        ← jet2Partial_eq_fderiv_basis hka]
    have hw_sum : ∀ j : Fin 4,
        fderiv ℝ (fun z ↦ Φ j z p.2) p.1 w =
          ∑ k : Fin 4, w k • (fun a : Fin d ↦ jet2Partial k (fun z ↦ Φ j z p.2 a) p.1) := by
      intro j
      have hw : w = ∑ k : Fin 4, w k • Pi.single k (1 : ℝ) := by
        ext k; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hw]
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_smul]
      congr 1
      ext a
      have hja : DifferentiableAt ℝ (fun z : Jet2 ↦ Φ j z p.2 a) p.1 :=
        (differentiableAt_pi.mp (hΦ1_d j)) a
      rw [fderiv_pi (differentiableAt_pi.mp (hΦ1_d j)), ContinuousLinearMap.pi_apply,
        ← jet2Partial_eq_fderiv_basis hja]
    simp only [hv_sum, hw_sum, smul_add, Finset.smul_sum, smul_smul]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hadd1 : (∑ x : Fin 4, ∑ y : Fin 4, (w x * v y) •
          fun a : Fin d ↦ jet2Partial y (fun z ↦ Φ x z p.2 a) p.1) +
        (∑ x : Fin 4, ∑ y : Fin 4, (w x * v y) •
          fderiv ℝ (fun y_1 ↦ Φ x p.1 y_1) p.2 (Φ y p.1 p.2)) =
        ∑ x : Fin 4, ∑ y : Fin 4, (w x * v y) •
          ((fun a : Fin d ↦ jet2Partial y (fun z ↦ Φ x z p.2 a) p.1) +
            fderiv ℝ (fun y_1 ↦ Φ x p.1 y_1) p.2 (Φ y p.1 p.2)) := by
      simp [Finset.sum_add_distrib, smul_add]
    have hadd2 : (∑ y : Fin 4, ∑ x : Fin 4, (v y * w x) •
          fun a : Fin d ↦ jet2Partial x (fun z ↦ Φ y z p.2 a) p.1) +
        (∑ y : Fin 4, ∑ x : Fin 4, (v y * w x) •
          fderiv ℝ (fun y_1 ↦ Φ y p.1 y_1) p.2 (Φ x p.1 p.2)) =
        ∑ x : Fin 4, ∑ y : Fin 4, (w x * v y) •
          ((fun a : Fin d ↦ jet2Partial x (fun z ↦ Φ y z p.2 a) p.1) +
            fderiv ℝ (fun y_1 ↦ Φ y p.1 y_1) p.2 (Φ x p.1 p.2)) := by
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
        (f := fun y x ↦ (v y * w x) • fun a : Fin d ↦ jet2Partial x (fun z ↦ Φ y z p.2 a) p.1)]
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
        (f := fun y x ↦ (v y * w x) • fderiv ℝ (fun y_1 ↦ Φ y p.1 y_1) p.2 (Φ x p.1 p.2))]
      simp [Finset.sum_add_distrib, smul_add, mul_comm]
    rw [hadd1, hadd2]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hcurv p.1 hp.1 p.2 j k]
  obtain ⟨Y, hY0, _, hY_sol⟩ :=
    TauCeti.exists_eventually_hasFDerivAt_of_isFrobeniusIntegrableAt (n := (⊤ : ℕ∞)) hF_op
      ((Metric.isOpen_ball.prod isOpen_univ).mem_nhds ⟨Metric.mem_ball_self hr, Set.mem_univ Y₀⟩)
      hint
  obtain ⟨V2, hV2_sub, hV2_open, hz₀_V2⟩ := mem_nhds_iff.mp hY_sol
  have hW_open : IsOpen (Metric.ball z₀ r ∩ V2) := Metric.isOpen_ball.inter hV2_open
  have hY_nat : ∀ k : ℕ, ContDiffOn ℝ k Y (Metric.ball z₀ r ∩ V2) := by
    intro k
    induction k with
    | zero =>
      rw [Nat.cast_zero, contDiffOn_zero]
      exact fun z hz ↦ (hV2_sub hz.2).continuousAt.continuousWithinAt
    | succ k ih =>
      rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_fderiv_of_isOpen hW_open]
      refine ⟨fun z hz ↦ (hV2_sub hz.2).differentiableAt.differentiableWithinAt,
        fun hω ↦ absurd hω (WithTop.natCast_ne_top k), ?_⟩
      have hfd_eq : Set.EqOn (fderiv ℝ Y) (fun z ↦ F_op (z, Y z)) (Metric.ball z₀ r ∩ V2) :=
        fun z hz ↦ (hV2_sub hz.2).fderiv
      exact ((hF_op.of_le (by exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤))).comp
        (contDiffOn_id.prodMk ih) (fun z hz ↦ ⟨hz.1, Set.mem_univ _⟩)).congr hfd_eq
  have hY_on : ContDiffOn ℝ ∞ Y (Metric.ball z₀ r ∩ V2) := contDiffOn_infty.mpr hY_nat
  obtain ⟨r', hr'_pos, hr'_sub⟩ := Metric.isOpen_iff.mp hW_open z₀
    ⟨Metric.mem_ball_self hr, hz₀_V2⟩
  refine ⟨min r' r, lt_min hr'_pos hr, min_le_right _ _, Y,
    hY_on.mono (fun _ hz ↦ hr'_sub (Metric.ball_subset_ball (min_le_left _ _) hz)),
    hY0, fun z hz j ↦ ?_⟩
  have hfd_z : HasFDerivAt Y (F_op (z, Y z)) z :=
    (hV2_sub (hr'_sub (Metric.ball_subset_ball (min_le_left _ _) hz)).2)
  ext a
  have hza : DifferentiableAt ℝ (fun w : Jet2 ↦ Y w a) z :=
    (differentiableAt_pi.mp hfd_z.differentiableAt) a
  have hY_pi : fderiv ℝ Y z = ContinuousLinearMap.pi fun b : Fin d ↦
      fderiv ℝ (fun w : Jet2 ↦ Y w b) z :=
    fderiv_pi (fun b ↦ (differentiableAt_pi.mp hfd_z.differentiableAt) b)
  rw [jet2Partial_eq_fderiv_basis hza,
    ← ContinuousLinearMap.pi_apply (fun b : Fin d ↦ fderiv ℝ (fun w : Jet2 ↦ Y w b) z),
    ← hY_pi, hfd_z.fderiv]
  have h1 : F_op (z, Y z) (Pi.single j (1 : ℝ)) =
      ∑ c : Fin 4, if c = j then Φ c z (Y z) else 0 := by
    simp [F_op, sum_apply, Pi.single_apply]
  have h2 : (∑ c : Fin 4, if c = j then Φ c z (Y z) else 0) a =
      ∑ c : Fin 4, if c = j then Φ c z (Y z) a else 0 := by
    rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    by_cases hcj : c = j
    · simp [hcj]
    · simp [hcj]
  rw [h1, h2]
  simp

/-! ### 4. Riccati auxiliary system `2 H₁' + H₁² = κ(t)` via linear second-order ODE -/

/-- **Local Riccati primitive for Theorem 3.2**: given `κ : ℝ → ℝ` smooth on an open neighborhood
`I` of `t₀`, there exist an open interval `Metric.ball t₀ ε ⊆ I` (`0 < ε`), an open interval
`J` around `t₀`, and smooth functions `H₁, b₁, φ₁, abar : ℝ → ℝ` such that on `Metric.ball t₀ ε`:
- `2 * deriv H₁ t + H₁ t ^ 2 = κ t`,
- `deriv b₁ t = H₁ t * b₁ t` and `0 < b₁ t`,
- `deriv φ₁ t = 1 / b₁ t` and `φ₁ t ∈ J`,
- `b₁ t = abar (φ₁ t)` and `H₁ t = deriv abar (φ₁ t) / abar (φ₁ t) ^ 2`. -/
theorem exists_pos_riccati_primitive {I : Set ℝ} (hI : IsOpen I) {t₀ : ℝ} (ht₀ : t₀ ∈ I)
    {κ : ℝ → ℝ} (hκ : ContDiffOn ℝ ∞ κ I) :
    ∃ (ε : ℝ) (J : Set ℝ) (H₁ b₁ φ₁ abar : ℝ → ℝ),
      0 < ε ∧ Metric.ball t₀ ε ⊆ I ∧ IsOpen J ∧
      ContDiffOn ℝ ∞ H₁ (Metric.ball t₀ ε) ∧
      ContDiffOn ℝ ∞ b₁ (Metric.ball t₀ ε) ∧
      ContDiffOn ℝ ∞ φ₁ (Metric.ball t₀ ε) ∧
      ContDiffOn ℝ ∞ abar J ∧
      (∀ t ∈ Metric.ball t₀ ε,
        φ₁ t ∈ J ∧
        0 < b₁ t ∧
        b₁ t = abar (φ₁ t) ∧
        H₁ t = deriv abar (φ₁ t) / abar (φ₁ t) ^ 2 ∧
        2 * deriv H₁ t + H₁ t ^ 2 = κ t ∧
        deriv b₁ t = H₁ t * b₁ t ∧
        deriv φ₁ t = 1 / b₁ t) := by
  obtain ⟨δ₀, hδ₀_pos, hδ₀_sub⟩ := Metric.isOpen_iff.mp hI t₀ ht₀
  let E := ℝ × (ℝ × ℝ)
  let c₀ : E := (t₀, (1, 0))
  let rOut : ℝ := min (δ₀ / 2) 1
  have hrOut_pos : 0 < rOut := lt_min (half_pos hδ₀_pos) zero_lt_one
  let bump : ContDiffBump c₀ :=
    { rIn := rOut / 2
      rOut := rOut
      rIn_pos := half_pos hrOut_pos
      rIn_lt_rOut := half_lt_self hrOut_pos }
  have hball_I : ∀ q ∈ Metric.closedBall c₀ bump.rOut, q.1 ∈ I := by
    intro q hq
    rw [Metric.mem_closedBall, dist_eq_norm] at hq
    have hq1 : |q.1 - t₀| ≤ rOut := by
      have h : |(q - c₀).1| ≤ rOut := by
        simpa [Real.norm_eq_abs] using (norm_fst_le (q - c₀)).trans hq
      rwa [Prod.fst_sub] at h
    refine hδ₀_sub ?_
    rw [Metric.mem_ball, Real.dist_eq]
    calc |q.1 - t₀| ≤ rOut := hq1
      _ ≤ δ₀ / 2 := min_le_left _ _
      _ < δ₀ := half_lt_self hδ₀_pos
  let rawV : E → E := fun q ↦ (1, (q.2.2, (1 / 4) * κ q.1 * q.2.1))
  let v : E → E := fun q ↦ bump q • rawV q
  have hv_smooth : ContDiff ℝ (⊤ : ℕ∞) v := by
    rw [contDiff_iff_contDiffAt]
    intro q
    by_cases hq : q ∈ Metric.closedBall c₀ bump.rOut
    · have hκq : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : E ↦ κ p.1) q :=
        ((hκ.contDiffAt (hI.mem_nhds (hball_I q hq))) : ContDiffAt ℝ (⊤ : ℕ∞) κ q.1).comp q
          contDiffAt_fst
      have hraw : ContDiffAt ℝ (⊤ : ℕ∞) rawV q :=
        contDiffAt_const.prodMk
          (contDiffAt_snd.snd.prodMk ((contDiffAt_const.mul hκq).mul contDiffAt_snd.fst))
      exact bump.contDiff.contDiffAt.smul hraw
    · have hev : v =ᶠ[𝓝 q] (fun _ : E ↦ (0 : E)) := by
        filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hq] with p hp
        have hnot : ¬ p ∈ Metric.closedBall c₀ bump.rOut := hp
        rw [Metric.mem_closedBall, not_le] at hnot
        have h0 : bump p = 0 := bump.zero_of_le_dist hnot.le
        simp [v, h0]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hv_lip : ∃ K : ℝ≥0, LipschitzWith K v :=
    (hv_smooth.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ ∞)).lipschitzWith_of_hasCompactSupport
      (bump.hasCompactSupport.smul_right) one_ne_zero
  obtain ⟨K, hv⟩ := hv_lip
  have hv_smooth' : ContDiff ℝ ((⊤ : ℕ∞) + 1) v := hv_smooth
  have hflow_cd : ContDiff ℝ ((⊤ : ℕ∞) + 1) (fun p : E × ℝ ↦ ODE.globalSolution v hv p.1 p.2) :=
    ODE.contDiff_globalSolution v hv hv_smooth'
  let γ : ℝ → E := fun t ↦ ODE.globalSolution v hv c₀ (t - t₀)
  have hγ_cd : ContDiff ℝ ∞ γ :=
    (hflow_cd : ContDiff ℝ ∞ _).comp (contDiff_const.prodMk (contDiff_id.sub contDiff_const))
  let y : ℝ → ℝ := fun t ↦ (γ t).2.1
  let yp : ℝ → ℝ := fun t ↦ (γ t).2.2
  have hy_cd : ContDiff ℝ ∞ y := contDiff_snd.fst.comp hγ_cd
  have hyp_cd : ContDiff ℝ ∞ yp := contDiff_snd.snd.comp hγ_cd
  have hy0 : y t₀ = 1 := by simp [y, γ, c₀]
  have hγ_in_rIn : ∀ᶠ t in 𝓝 t₀, γ t ∈ Metric.ball c₀ bump.rIn := by
    refine hγ_cd.continuous.continuousAt.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds ?_)
    have h0 : γ t₀ = c₀ := by simp [γ]
    rw [h0]; exact Metric.mem_ball_self bump.rIn_pos
  have hy_pos_ev : ∀ᶠ t in 𝓝 t₀, 0 < y t :=
    hy_cd.continuous.continuousAt.eventually (Ioi_mem_nhds (by rw [hy0]; exact zero_lt_one))
  have hgood_nhds : ∀ᶠ t in 𝓝 t₀,
      γ t ∈ Metric.ball c₀ bump.rIn ∧ 0 < y t ∧ t ∈ I :=
    hγ_in_rIn.and (hy_pos_ev.and (hI.mem_nhds ht₀))
  obtain ⟨ε₁, hε₁_pos, hε₁_sub⟩ := Metric.eventually_nhds_iff_ball.mp hgood_nhds
  have hγ_deriv : ∀ t ∈ Metric.ball t₀ ε₁,
      HasDerivAt γ (1, (yp t, (1 / 4) * κ (γ t).1 * y t)) t := by
    intro t ht
    have hsol : HasDerivAt (fun s : ℝ ↦ ODE.globalSolution v hv c₀ s)
        (v (ODE.globalSolution v hv c₀ (t - t₀))) (t - t₀) :=
      ODE.hasDerivAt_globalSolution v hv c₀ (t - t₀)
    have hd_sub : HasDerivAt (fun s : ℝ ↦ s - t₀) 1 t := by
      simpa using (hasDerivAt_id t).sub_const t₀
    have hcomp : HasDerivAt γ (v (γ t)) t := by
      have hc := hsol.scomp t hd_sub
      rw [one_smul] at hc
      exact hc
    have hbump1 : bump (γ t) = 1 :=
      bump.one_of_mem_closedBall (Metric.ball_subset_closedBall (hε₁_sub t ht).1)
    have hv_eq : v (γ t) = rawV (γ t) := by simp [v, hbump1]
    rwa [hv_eq] at hcomp
  have ht_coord : ∀ t ∈ Metric.ball t₀ ε₁, (γ t).1 = t := by
    intro t ht
    have hseg_deriv : ∀ s ∈ Set.uIcc t₀ t, HasDerivAt (fun r : ℝ ↦ (γ r).1) 1 s := by
      intro s hs
      have hs_ball : s ∈ Metric.ball t₀ ε₁ := by
        rw [Metric.mem_ball, Real.dist_eq] at ht ⊢
        rw [abs_lt] at ht ⊢
        rcases Set.mem_uIcc.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith
      exact (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt s
        (hγ_deriv s hs_ball)
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hseg_deriv intervalIntegrable_const
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at hint
    have h0 : (γ t₀).1 = t₀ := by simp [γ, c₀]
    linarith
  have hy_deriv : ∀ t ∈ Metric.ball t₀ ε₁,
      HasDerivAt y (yp t) t ∧ HasDerivAt yp ((1 / 4) * κ t * y t) t := by
    intro t ht
    have h23 := (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t
      (hγ_deriv t ht)
    refine ⟨?_, ?_⟩
    · exact (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h23
    · have h2 := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h23
      rwa [ht_coord t ht] at h2
  let H₁ : ℝ → ℝ := fun t ↦ 2 * yp t / y t
  let b₁ : ℝ → ℝ := fun t ↦ y t ^ 2
  let φ₁ : ℝ → ℝ := fun t ↦ t₀ + ∫ s in t₀..t, 1 / b₁ s
  have hH₁_cd : ContDiffOn ℝ ∞ H₁ (Metric.ball t₀ ε₁) :=
    (contDiff_const.mul hyp_cd).contDiffOn.div hy_cd.contDiffOn
      fun t ht ↦ (hε₁_sub t ht).2.1.ne'
  have hb₁_cd : ContDiffOn ℝ ∞ b₁ (Metric.ball t₀ ε₁) :=
    (hy_cd.pow 2).contDiffOn
  have hinv_b₁_cd : ContDiffOn ℝ ∞ (fun s : ℝ ↦ 1 / b₁ s) (Metric.ball t₀ ε₁) :=
    contDiffOn_const.div hb₁_cd fun t ht ↦ pow_ne_zero 2 (hε₁_sub t ht).2.1.ne'
  have hφ₁_hasDeriv : ∀ t ∈ Metric.ball t₀ ε₁, HasDerivAt φ₁ (1 / b₁ t) t := by
    intro t ht
    have hcont_ball : ContinuousOn (fun s : ℝ ↦ 1 / b₁ s) (Metric.ball t₀ ε₁) :=
      hinv_b₁_cd.continuousOn
    have huIcc_sub : Set.uIcc t₀ t ⊆ Metric.ball t₀ ε₁ := by
      intro s hs
      rw [Metric.mem_ball, Real.dist_eq] at ht ⊢
      rw [abs_lt] at ht ⊢
      rcases Set.mem_uIcc.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith
    have hint_int : IntervalIntegrable (fun s : ℝ ↦ 1 / b₁ s) MeasureTheory.volume t₀ t :=
      (hcont_ball.mono huIcc_sub).intervalIntegrable
    have hcont_t : ContinuousAt (fun s : ℝ ↦ 1 / b₁ s) t :=
      hcont_ball.continuousAt (Metric.isOpen_ball.mem_nhds ht)
    have hmeas : StronglyMeasurableAtFilter (fun s : ℝ ↦ 1 / b₁ s) (𝓝 t) MeasureTheory.volume :=
      hcont_ball.stronglyMeasurableAtFilter Metric.isOpen_ball t ht
    have hint_hd := intervalIntegral.integral_hasDerivAt_right hint_int hmeas hcont_t
    simpa [φ₁] using hint_hd.const_add t₀
  have hφ₁_cd : ContDiffOn ℝ ∞ φ₁ (Metric.ball t₀ ε₁) := by
    rw [contDiffOn_infty_iff_deriv_of_isOpen Metric.isOpen_ball]
    refine ⟨fun t ht ↦ (hφ₁_hasDeriv t ht).differentiableAt.differentiableWithinAt, ?_⟩
    exact hinv_b₁_cd.congr fun t ht ↦ (hφ₁_hasDeriv t ht).deriv
  have hφ₁_at : ContDiffAt ℝ ∞ φ₁ t₀ :=
    hφ₁_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε₁_pos))
  have hb₁_t₀ : 1 / b₁ t₀ ≠ 0 :=
    one_div_ne_zero (pow_ne_zero 2 (hε₁_sub t₀ (Metric.mem_ball_self hε₁_pos)).2.1.ne')
  let e₁ : ℝ ≃L[ℝ] ℝ :=
    ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (1 / b₁ t₀) hb₁_t₀)
  have hφ₁_fderiv : HasFDerivAt φ₁ (e₁ : ℝ →L[ℝ] ℝ) t₀ := by
    refine (hφ₁_hasDeriv t₀ (Metric.mem_ball_self hε₁_pos)).hasFDerivAt.congr_fderiv ?_
    refine ContinuousLinearMap.ext fun _ ↦ ?_
    simp [e₁, smul_eq_mul]
  let Φ₁ := hφ₁_at.toOpenPartialHomeomorph φ₁ hφ₁_fderiv (by decide)
  have ht₀_src : t₀ ∈ Φ₁.source := hφ₁_at.mem_toOpenPartialHomeomorph_source hφ₁_fderiv (by decide)
  have ht₀_tgt : φ₁ t₀ ∈ Φ₁.target :=
    hφ₁_at.image_mem_toOpenPartialHomeomorph_target hφ₁_fderiv (by decide)
  let J : Set ℝ := Φ₁.target ∩ Φ₁.symm ⁻¹' Metric.ball t₀ ε₁
  have hJ_open : IsOpen J :=
    Φ₁.continuousOn_symm.isOpen_inter_preimage Φ₁.open_target Metric.isOpen_ball
  have ht₀_J : φ₁ t₀ ∈ J := by
    refine ⟨ht₀_tgt, ?_⟩
    change Φ₁.symm (Φ₁ t₀) ∈ Metric.ball t₀ ε₁
    rw [Φ₁.left_inv ht₀_src]
    exact Metric.mem_ball_self hε₁_pos
  have hinv₁_on : ContDiffOn ℝ ∞ Φ₁.symm J := by
    intro s hs
    have hs_tgt : s ∈ Φ₁.target := hs.1
    have hts_ball : Φ₁.symm s ∈ Metric.ball t₀ ε₁ := hs.2
    have hts_ne : 1 / b₁ (Φ₁.symm s) ≠ 0 :=
      one_div_ne_zero (pow_ne_zero 2 (hε₁_sub (Φ₁.symm s) hts_ball).2.1.ne')
    let e₁s : ℝ ≃L[ℝ] ℝ :=
      ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (1 / b₁ (Φ₁.symm s)) hts_ne)
    have hφ₁s_fderiv : HasFDerivAt φ₁ (e₁s : ℝ →L[ℝ] ℝ) (Φ₁.symm s) := by
      refine (hφ₁_hasDeriv (Φ₁.symm s) hts_ball).hasFDerivAt.congr_fderiv ?_
      refine ContinuousLinearMap.ext fun _ ↦ ?_
      simp [e₁s, smul_eq_mul]
    have hinv_s_cd : ContDiffAt ℝ ∞ Φ₁.symm s :=
      Φ₁.contDiffAt_symm hs_tgt hφ₁s_fderiv
        (hφ₁_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hts_ball))
    exact hinv_s_cd.contDiffWithinAt
  let abar : ℝ → ℝ := fun s ↦ b₁ (Φ₁.symm s)
  have habar_cd : ContDiffOn ℝ ∞ abar J :=
    hb₁_cd.comp hinv₁_on (fun _ hs ↦ hs.2)
  have hV_open : IsOpen ((Metric.ball t₀ ε₁ ∩ Φ₁.source) ∩ (φ₁ ⁻¹' J)) := by
    have h1 : IsOpen (Metric.ball t₀ ε₁ ∩ Φ₁.source) := Metric.isOpen_ball.inter Φ₁.open_source
    have h2 : IsOpen (Metric.ball t₀ ε₁ ∩ φ₁ ⁻¹' J) :=
      hφ₁_cd.continuousOn.isOpen_inter_preimage Metric.isOpen_ball hJ_open
    have heq : (Metric.ball t₀ ε₁ ∩ Φ₁.source) ∩ (φ₁ ⁻¹' J) =
        (Metric.ball t₀ ε₁ ∩ Φ₁.source) ∩ (Metric.ball t₀ ε₁ ∩ φ₁ ⁻¹' J) := by
      ext t; simp; tauto
    rw [heq]; exact h1.inter h2
  obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.isOpen_iff.mp hV_open t₀
    ⟨⟨Metric.mem_ball_self hε₁_pos, ht₀_src⟩, ht₀_J⟩
  have hε_sub_I : Metric.ball t₀ (min ε ε₁) ⊆ I :=
    fun t ht ↦ (hε₁_sub t (Metric.ball_subset_ball (min_le_right _ _) ht)).2.2
  refine ⟨min ε ε₁, J, H₁, b₁, φ₁, abar, lt_min hε_pos hε₁_pos, hε_sub_I, hJ_open,
    hH₁_cd.mono (Metric.ball_subset_ball (min_le_right _ _)),
    hb₁_cd.mono (Metric.ball_subset_ball (min_le_right _ _)),
    hφ₁_cd.mono (Metric.ball_subset_ball (min_le_right _ _)),
    habar_cd, fun t ht ↦ ?_⟩
  have htε : t ∈ Metric.ball t₀ ε := Metric.ball_subset_ball (min_le_left _ _) ht
  have ht₁ : t ∈ Metric.ball t₀ ε₁ := Metric.ball_subset_ball (min_le_right _ _) ht
  have hy_pos : 0 < y t := (hε₁_sub t ht₁).2.1
  have hy_ne : y t ≠ 0 := hy_pos.ne'
  have hb₁_pos : 0 < b₁ t := pow_pos hy_pos 2
  have hb₁_ne : b₁ t ≠ 0 := hb₁_pos.ne'
  obtain ⟨hdy, hdyp⟩ := hy_deriv t ht₁
  have hdH₁ : HasDerivAt H₁
      ((2 * ((1 / 4) * κ t * y t) * y t - (2 * yp t) * yp t) / y t ^ 2) t :=
    (hdyp.const_mul 2).fun_div hdy hy_ne
  have hdb₁ : HasDerivAt b₁ (2 * y t * yp t) t := by
    simpa [mul_comm] using hdy.fun_pow 2
  have hdφ₁ : deriv φ₁ t = 1 / b₁ t := (hφ₁_hasDeriv t ht₁).deriv
  have hφ_J : φ₁ t ∈ J := (hε_sub htε).2
  have hleft_t : Φ₁.symm (φ₁ t) = t := by
    change Φ₁.symm (Φ₁ t) = t
    exact Φ₁.left_inv (hε_sub htε).1.2
  have habar_eq : b₁ t = abar (φ₁ t) := by
    change b₁ t = b₁ (Φ₁.symm (φ₁ t)); rw [hleft_t]
  have habar_diff : DifferentiableAt ℝ abar (φ₁ t) :=
    (habar_cd.contDiffAt (hJ_open.mem_nhds hφ_J)).differentiableAt (by decide)
  have hcomp_ev : abar ∘ φ₁ =ᶠ[𝓝 t] b₁ := by
    filter_upwards [Φ₁.open_source.mem_nhds (hε_sub htε).1.2] with s hs
    change b₁ (Φ₁.symm (Φ₁ s)) = b₁ s
    rw [Φ₁.left_inv hs]
  have hchain_b : deriv abar (φ₁ t) * (1 / b₁ t) = deriv b₁ t := by
    have hc := (habar_diff.hasDerivAt.comp t (hφ₁_hasDeriv t ht₁)).deriv
    rw [← hcomp_ev.deriv_eq, hc]
  refine ⟨hφ_J, hb₁_pos, habar_eq, ?_, ?_, ?_, hdφ₁⟩
  · rw [hdb₁.deriv] at hchain_b
    have hder_a : deriv abar (φ₁ t) = 2 * y t * yp t * b₁ t := by
      have := congrArg (fun x ↦ x * b₁ t) hchain_b
      rw [mul_assoc, one_div_mul_cancel hb₁_ne, mul_one] at this
      exact this
    rw [← habar_eq, hder_a]
    change 2 * yp t / y t = 2 * y t * yp t * y t ^ 2 / (y t ^ 2) ^ 2
    field_simp
  · rw [hdH₁.deriv]
    change 2 * ((2 * (1 / 4 * κ t * y t) * y t - 2 * yp t * yp t) / y t ^ 2) +
      (2 * yp t / y t) ^ 2 = κ t
    field_simp
    ring
  · rw [hdb₁.deriv]
    dsimp only [H₁, b₁]
    field_simp

end Papers.arxiv_2605_06704
