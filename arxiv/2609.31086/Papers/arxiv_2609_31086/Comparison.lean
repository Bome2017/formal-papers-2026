module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Veronica Centorrino, Rawan Hoteit, Efe C.
   Balta, John Lygeros, "SPPID: Saddle-Point PID for Constrained Optimization", arXiv:2609.31086
   (v1), https://arxiv.org/abs/2609.31086. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_31086.LinearExponential

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Basic.Real.Basic

/-!
# Single-Metric Counterexample and Comparison with Aug-PDGD (§3.3–3.4)

Single-metric counterexamples for Theorem 3.3, Section 3.4
(Lemma 3.2, comparing Aug-PDGD and SPPID on a nonconvex quadratic program), and a
concrete `n = 3, p = 1, m = 2` non-vacuity witness for `lin_exp_eq_ineq`, proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Single-metric counterexample (Theorem 3.3)**:
  `exists_lin_exp_eq_ineq_no_single_metric_counterexample`.
- **Nonconvex comparison lemma (§3.4, Lemma 3.2)**: `compQP_f`, `compQP_A`,
  `compQP_g`, `compQP_nonconvex`, `compQP_unique_kkt`, `comparison_aug_pdgd_unstable`,
  `comparison_sppid_locally_exp_stable`, `lem_comparison`.
- **Joint intended-domain witness**: `lin_exp_eq_ineq_witness_fin3`.

## Source correspondence

- `sections/eq_ineq_constraints.tex`, Theorem 3.3 (lines 289–359):
  `exists_lin_exp_eq_ineq_no_single_metric_counterexample`.
- `sections/eq_ineq_constraints.tex`, §3.4, Lemma 3.2 (lines 364–393): `compQP_f`, `compQP_A`,
  `compQP_g`, `comparison_aug_pdgd_unstable`, `comparison_sppid_locally_exp_stable`,
  `lem_comparison`.

## Formalization Notes

- `sections/eq_ineq_constraints.tex`, Theorem 3.3 (lines 289–359): on
  `f(x) = (1/2)(exp(x₀²) - 1) + (1/2) x₁²`, `h(x) = x₀`, `g(x) = x₁ - 1`, all standing
  hypotheses plus `C²`-regularity, strict complementarity, LICQ, and SOSC hold at `z⋆ = 0`, yet
  no single constant `P ≻ 0` is both globally weakly contracting and locally strongly contracting
  around `z⋆`, and zero-prefactor decay in `P_glob` fails at `z₀ = (0, Δν, 0)` with `Δν ≠ 0`.
-/

public section

namespace Papers.arxiv_2609_31086

open Filter Matrix Metric Set Topology
open scoped ContDiff MatrixOrder NNReal RealInnerProductSpace

noncomputable section

private lemma fin2_eq (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> [exact Or.inl rfl; exact Or.inr rfl]

/-! ### 1. Single-Metric Counterexample: No Single Constant Metric Works Globally and Locally -/

section SingleMetricCounterexample

private lemma convexOn_half_exp_sq_sub_one :
    ConvexOn ℝ Set.univ (fun s : ℝ ↦ (1 / 2 : ℝ) * (Real.exp (s ^ 2) - 1)) := by
  let ψ : ℝ → ℝ := fun s ↦ s * Real.exp (s ^ 2)
  have hψ_der : ∀ s : ℝ, HasDerivAt ψ ((1 + 2 * s ^ 2) * Real.exp (s ^ 2)) s := fun s ↦ by
    have hs2 : HasDerivAt (fun r : ℝ ↦ Real.exp (r ^ 2)) ((2 * s) * Real.exp (s ^ 2)) s := by
      simpa only [mul_comm (Real.exp (s ^ 2))] using ((hasDerivAt_pow 2 s).congr_deriv (by
        simp)).exp
    exact ((hasDerivAt_id s).mul hs2).congr_deriv (by simp only [id_eq]; ring)
  have hψ_mono : Monotone ψ := monotone_of_deriv_nonneg
    (fun s ↦ (hψ_der s).differentiableAt)
    (fun s ↦ by rw [(hψ_der s).deriv]; positivity)
  have hφ_der : ∀ s : ℝ,
      HasDerivAt (fun r : ℝ ↦ (1 / 2 : ℝ) * (Real.exp (r ^ 2) - 1)) (ψ s) s := fun s ↦ by
    have hs2 : HasDerivAt (fun r : ℝ ↦ Real.exp (r ^ 2) - 1) ((2 * s) * Real.exp (s ^ 2)) s := by
      simpa only [mul_comm (Real.exp (s ^ 2))] using
        (((hasDerivAt_pow 2 s).congr_deriv (by simp)).exp).sub_const 1
    exact (hs2.const_mul (1 / 2 : ℝ)).congr_deriv (by dsimp only [ψ]; ring)
  exact Monotone.convexOn_univ_of_deriv (fun s ↦ (hφ_der s).differentiableAt)
    (fun a b hab ↦ by rw [(hφ_der a).deriv, (hφ_der b).deriv]; exact hψ_mono hab)

private lemma hasGradientAt_err2F (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin 2) ↦
        (1 / 2 : ℝ) * (Real.exp (y 0 ^ 2) - 1) + (1 / 2 : ℝ) * y 1 ^ 2)
      (WithLp.toLp 2 ![x 0 * Real.exp (x 0 ^ 2), x 1]) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let p₀ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let p₁ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  have h0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦
      (1 / 2 : ℝ) * (Real.exp (y 0 ^ 2) - 1))
      ((x 0 * Real.exp (x 0 ^ 2)) • p₀) x := by
    have hs : HasDerivAt (fun r : ℝ ↦ (1 / 2 : ℝ) * (Real.exp (r ^ 2) - 1))
        (x 0 * Real.exp (x 0 ^ 2)) (x 0) := by
      have hex : HasDerivAt (fun r : ℝ ↦ Real.exp (r ^ 2) - 1)
          ((2 * x 0) * Real.exp (x 0 ^ 2)) (x 0) := by
        simpa only [mul_comm (Real.exp (x 0 ^ 2))] using
          (((hasDerivAt_pow 2 (x 0)).congr_deriv (by simp)).exp).sub_const 1
      exact (hex.const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
    refine (hs.comp_hasFDerivAt x (p₀.hasFDerivAt (x := x))).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ ?_)
    simp [p₀]
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * y 1 ^ 2)
      (x 1 • p₁) x :=
    (((p₁.hasFDerivAt (x := x)).pow 2).const_mul (1 / 2 : ℝ)).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by simp [p₁]; ring)
  exact (h0.add h1).congr_fderiv (ContinuousLinearMap.ext fun v ↦ by
    simp only [add_apply, smul_apply, p₀, p₁, PiLp.proj_apply, smul_eq_mul,
      InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring)

private lemma hasGradientAt_err2G0 (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1 - 1) (WithLp.toLp 2 ![0, 1]) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  exact ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (x := x).sub_const 1).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ by
      change v 1 = ⟪WithLp.toLp 2 ![0, 1], v⟫
      simp [PiLp.inner_apply, Fin.sum_univ_two])

/-- **Single-metric counterexample (Theorem 3.3)**:
on `f(x) = (1/2)(exp(x₀²) - 1) + (1/2) x₁²`, `h(x) = x₀`, `g(x) = x₁ - 1`, `Assumption1`, `C²`,
strict complementarity, LICQ, and SOSC all hold at `z⋆ = 0`. Yet for any gains
`kPeq, kIeq, kPin, kIin > 0` and `kDeq ≥ 0`:
1. No single constant `P ≻ 0` is both globally weakly contracting and locally strongly contracting
   on a ball around `z⋆`.
2. Zero-prefactor exponential decay in `P_glob` fails at `z₀ = (0, Δν, 0)` with `Δν ≠ 0`. -/
theorem exists_lin_exp_eq_ineq_no_single_metric_counterexample :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦
      (1 / 2 : ℝ) * (Real.exp (x 0 ^ 2) - 1) + (1 / 2 : ℝ) * x 1 ^ 2
    let A : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 0]]
    let b : EuclideanSpace ℝ (Fin 1) := 0
    let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) :=
      fun x ↦ WithLp.toLp 2 ![x 1 - 1]
    let zStar : SPPIDState 2 1 1 := 0
    let e := sppidStateFinEquiv 2 1 1
    let idxE := equivSPPIDIdx 2 1 1
    Assumption1 f g A b ∧ ContDiff ℝ 2 f ∧ ContDiff ℝ 2 g ∧
      IsKKT f (affineEqMap A b) g 0 0 0 ∧
      HasStrictComplementarity g 0 0 ∧
      HasLICQ (affineEqMap A b) g 0 ∧
      HasSOSC f (affineEqMap A b) g 0 0 0 ∧
      ∀ {kPeq kIeq kDeq kPin kIin : ℝ},
        0 < kPeq → 0 < kIeq → 0 ≤ kDeq → 0 < kPin → 0 < kIin →
        let F := sppidField f (affineEqMap A b) g kPeq kIeq kDeq kPin kIin
        let PGlob := sppidGlobalMetricMatrix (m := 1) A kDeq kIeq kPin kIin
        (¬ ∃ (P : Matrix (Fin 2 ⊕ (Fin 1 ⊕ Fin 1)) (Fin 2 ⊕ (Fin 1 ⊕ Fin 1)) ℝ) (c r₀ : ℝ),
            P.PosDef ∧ 0 < c ∧ 0 < r₀ ∧
            (∀ z₁ z₂, ⟪z₁ - z₂, P.toEuclideanLin (F z₁ - F z₂)⟫ ≤ 0) ∧
            IsStronglyInfContractingOn (P.reindex idxE idxE) c (Metric.ball (e zStar) r₀)
              (fun _ w ↦ e (F (e.symm w)))) ∧
        (∀ {Δν : ℝ}, Δν ≠ 0 →
          let z₀ : SPPIDState 2 1 1 := sppidPack 0 (WithLp.toLp 2 ![Δν]) 0
          ⟪z₀ - zStar, PGlob.toEuclideanLin (F z₀ - F zStar)⟫ = 0 ∧
          ∀ {z : ℝ → SPPIDState 2 1 1} {c : ℝ}, 0 < c → z 0 = z₀ →
            (∀ t ≥ 0, HasDerivWithinAt z (F (z t)) (Set.Ici 0) t) →
            ¬ ∀ t ≥ 0, PGlob.weightedNorm (z t - zStar) ≤
              Real.exp (-c * t) * PGlob.weightedNorm (z 0 - zStar)) := by
  intro f A b g zStar e idxE
  let p₀ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let p₁ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  have hf_conv : ConvexOn ℝ Set.univ f := by
    have h1 : ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin 2) ↦
        (1 / 2 : ℝ) * (Real.exp (p₀ x ^ 2) - 1)) :=
      convexOn_half_exp_sq_sub_one.comp_linearMap p₀.toLinearMap
    have h2 : ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * p₁ x ^ 2) :=
      (((Even.convexOn_pow (by decide : Even 2)).smul
        (by norm_num : (0 : ℝ) ≤ 1 / 2)).comp_linearMap p₁.toLinearMap)
    exact h1.add h2
  have hf_cd : ContDiff ℝ 2 f :=
    (contDiff_const.mul (((p₀.contDiff.pow 2).exp).sub contDiff_const)).add
      (contDiff_const.mul (p₁.contDiff.pow 2))
  have hg_cd : ContDiff ℝ 2 g := by
    rw [show g = fun x ↦ (x 1 - 1) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) from
      funext fun x ↦ by ext j; fin_cases j; simp [g, EuclideanSpace.single]]
    exact (p₁.contDiff.sub contDiff_const).smul contDiff_const
  have hg_conv : ∀ j, ConvexOn ℝ Set.univ (fun x ↦ g x j) := fun j ↦ by
    fin_cases j
    change ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin 2) ↦ p₁ x + (-1 : ℝ))
    exact (p₁.toLinearMap.convexOn convex_univ).add_const _
  have hass : Assumption1 f g A b := assumption1_iff.mpr
    ⟨hf_conv, hf_cd.of_le (by norm_num), hg_conv, hg_cd.of_le (by norm_num),
      0, by simp [b], fun j ↦ by fin_cases j; norm_num [g]⟩
  have hgrad_f : ∀ x, gradient f x = WithLp.toLp 2 ![x 0 * Real.exp (x 0 ^ 2), x 1] :=
    fun x ↦ (hasGradientAt_err2F x).gradient
  have hgrad_g0 : ∀ x, gradient (fun y ↦ g y 0) x = WithLp.toLp 2 ![0, 1] :=
    fun x ↦ (hasGradientAt_err2G0 x).gradient
  have hkkt : IsKKT f (affineEqMap A b) g 0 0 0 := by
    rw [isKKT_iff]
    refine ⟨?_, by simp [b], fun j ↦ by fin_cases j; norm_num [g],
      fun j ↦ by simp, fun j ↦ by simp⟩
    ext i; fin_cases i <;> simp [hgrad_f]
  have hsc : HasStrictComplementarity g 0 0 := fun j hj ↦ by
    fin_cases j; rw [mem_activeSet_iff] at hj; norm_num [g] at hj
  have hlicq : HasLICQ (affineEqMap A b) g 0 := by
    rw [hasLICQ_iff_forall_sum_eq_zero]; intro lam mu hsupp hsum
    have hact : (0 : Fin 1) ∉ activeSet g 0 := by rw [mem_activeSet_iff]; norm_num [g]
    have hmu : mu = 0 := funext fun j ↦ by fin_cases j; exact hsupp 0 hact
    have hgh : gradient (fun y ↦ affineEqMap A b y 0) 0 = WithLp.toLp 2 ![1, 0] := by
      ext i; rw [← jacobianMatrix_apply, jacobianMatrix_affineEqMap]; fin_cases i <;> rfl
    rw [hmu, Fin.sum_univ_one, Fin.sum_univ_one, Pi.zero_apply, zero_smul, add_zero, hgh] at hsum
    have hlam0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hsum
    simp only [PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, mul_one,
      PiLp.zero_apply] at hlam0
    exact ⟨funext fun i ↦ by fin_cases i; exact hlam0, hmu⟩
  have hH_f : Optimization.hessianMatrix f 0 = 1 := by
    have hf_fd : HasFDerivAt (gradient f)
        (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin.toContinuousLinearMap 0 := by
      have hg_eq : gradient f = fun x : EuclideanSpace ℝ (Fin 2) ↦
          (x 0 * Real.exp (x 0 ^ 2)) • EuclideanSpace.single (0 : Fin 2) 1 +
          x 1 • EuclideanSpace.single (1 : Fin 2) 1 := by
        ext x i; rw [hgrad_f]; fin_cases i <;> simp [EuclideanSpace.single]
      rw [hg_eq]
      have hd0 : HasDerivAt (fun s : ℝ ↦ s * Real.exp (s ^ 2)) 1 0 := by
        have h1 : HasDerivAt (fun s : ℝ ↦ Real.exp (s ^ 2)) 0 0 := by
          simpa using ((hasDerivAt_pow 2 (0 : ℝ)).congr_deriv (by simp)).exp
        exact ((hasDerivAt_id (0 : ℝ)).fun_mul h1).congr_deriv (by simp)
      have hfd0 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦
          (x 0 * Real.exp (x 0 ^ 2)) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
          (p₀.smulRight (EuclideanSpace.single (0 : Fin 2) 1)) 0 :=
        ((hd0.comp_hasFDerivAt 0 (p₀.hasFDerivAt (x := 0))).congr_fderiv
          (by ext v; simp [p₀])).smul_const _
      have hfd1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦
          x 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
          (p₁.smulRight (EuclideanSpace.single (1 : Fin 2) 1)) 0 :=
        (p₁.hasFDerivAt (x := 0)).smul_const _
      refine (hfd0.add hfd1).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
      ext i; fin_cases i <;>
        simp [p₀, p₁, Matrix.toEuclideanLin, Matrix.toLpLin_one, EuclideanSpace.single]
    refine Matrix.toEuclideanLin.injective (LinearMap.ext fun v ↦ ?_)
    rw [hessianMatrix_toEuclideanLin_apply (hf_cd.contDiffAt.of_le le_rfl) v, hf_fd.fderiv]; rfl
  have hsosc : HasSOSC f (affineEqMap A b) g 0 0 0 := by
    rw [hasSOSC_iff]; intro d _ hd_ne
    rw [lagrangianHessian_def, Finset.sum_eq_zero (fun i _ ↦ by simp),
      Finset.sum_eq_zero (fun j _ ↦ by simp), add_zero, add_zero, hH_f]
    simpa [Matrix.toEuclideanLin, Matrix.toLpLin_one, real_inner_self_eq_norm_sq] using
      sq_pos_of_pos (norm_pos_iff.mpr hd_ne)
  refine ⟨hass, hf_cd, hg_cd, hkkt, hsc, hlicq, hsosc,
    fun {kPeq kIeq kDeq kPin kIin} hkPeq hkIeq hkDeq hkPin hkIin ↦ ?_⟩
  intro F PGlob
  have hm₀_pos : 0 < 1 + kDeq := by linarith
  have hMinv : (1 + kDeq • (Aᵀ * A))⁻¹ = Matrix.diagonal ![(1 + kDeq)⁻¹, 1] := by
    refine Matrix.inv_eq_left_inv ?_
    rw [show 1 + kDeq • (Aᵀ * A) = Matrix.diagonal ![1 + kDeq, 1] from by
      ext i j; rcases fin2_eq i with rfl | rfl <;> rcases fin2_eq j with rfl | rfl <;>
        norm_num [A, Matrix.mul_apply],
      Matrix.diagonal_mul_diagonal]
    ext i j; rcases fin2_eq i with rfl | rfl <;> rcases fin2_eq j with rfl | rfl <;>
      simp only [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne, Matrix.one_apply_eq,
        Matrix.one_apply_ne, ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true,
        Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, inv_mul_cancel₀ hm₀_pos.ne']
  have hdiag : ∀ u₀ u₁ : ℝ,
      (Matrix.diagonal ![(1 + kDeq)⁻¹, 1]).toEuclideanLin (WithLp.toLp 2 ![u₀, u₁]) =
        WithLp.toLp 2 ![(1 + kDeq)⁻¹ * u₀, u₁] := fun u₀ u₁ ↦ by
    ext i; rcases fin2_eq i with rfl | rfl <;>
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
  have hF_eval : ∀ (x₀ x₁ ν₀ ξ₀ : ℝ),
      let r := if ξ₀ + kPin * (x₁ - 1) ≤ 0 then 0 else ξ₀ + kPin * (x₁ - 1)
      F (sppidPack (WithLp.toLp 2 ![x₀, x₁]) (WithLp.toLp 2 ![ν₀]) (WithLp.toLp 2 ![ξ₀])) =
        sppidPack
          (WithLp.toLp 2 ![-(1 + kDeq)⁻¹ * (x₀ * Real.exp (x₀ ^ 2) + ν₀ + kPeq * x₀), -(x₁ + r)])
          (WithLp.toLp 2 ![kIeq * x₀])
          (WithLp.toLp 2 ![kIin * (r - ξ₀)]) := fun x₀ x₁ ν₀ ξ₀ ↦ by
    intro r
    have hrel : reluVec (WithLp.toLp 2 ![ξ₀] + kPin • g (WithLp.toLp 2 ![x₀, x₁])) =
        WithLp.toLp 2 ![r] := by
      ext j; fin_cases j
      simp only [reluVec_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, g,
        Matrix.cons_val_fin_one, r]
      split_ifs with hle
      · exact max_eq_right hle
      · exact max_eq_left (not_le.mp hle).le
    have hAx : A.toEuclideanLin (WithLp.toLp 2 ![x₀, x₁]) = WithLp.toLp 2 ![x₀] := by
      ext i; fin_cases i
      simp [A, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    have hATw : ∀ w : ℝ, Aᵀ.toEuclideanLin (WithLp.toLp 2 ![w]) = WithLp.toLp 2 ![w, 0] :=
      fun w ↦ by
        ext i; rcases fin2_eq i with rfl | rfl <;>
          simp [A, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    have hv : gradient f (WithLp.toLp 2 ![x₀, x₁]) +
          Aᵀ.toEuclideanLin
            (WithLp.toLp 2 ![ν₀] + kPeq • affineEqMap A b (WithLp.toLp 2 ![x₀, x₁])) +
          (jacobianMatrix g (WithLp.toLp 2 ![x₀, x₁]))ᵀ.toEuclideanLin (WithLp.toLp 2 ![r]) =
        WithLp.toLp 2 ![x₀ * Real.exp (x₀ ^ 2) + ν₀ + kPeq * x₀, x₁ + r] := by
      have harg : WithLp.toLp 2 ![ν₀] + kPeq • affineEqMap A b (WithLp.toLp 2 ![x₀, x₁]) =
          WithLp.toLp 2 ![ν₀ + kPeq * x₀] := by
        ext i; fin_cases i; simp [affineEqMap_apply, b, hAx]
      rw [harg, hATw]
      ext i
      rw [PiLp.add_apply, PiLp.add_apply, hgrad_f, jacobianMatrix_transpose_toEuclideanLin_eq_sum,
        Fin.sum_univ_one, hgrad_g0]
      rcases fin2_eq i with rfl | rfl <;> simp; ring
    rw [show F = sppidField f (affineEqMap A b) g kPeq kIeq kDeq kPin kIin from rfl,
      sppidField_sppidPack, sppidPrimalField_def, sppidEqDualField_def, antiWindupIneqField_def,
      sppidMetricMatrix_affineEqMap, jacobianMatrix_affineEqMap, hMinv, hrel, hv, hdiag]
    congr 1
    · ext i
      rcases (by fin_cases i <;> [exact Or.inl rfl; exact Or.inr rfl] : i = 0 ∨ i = 1) with
        rfl | rfl <;>
        simp only [PiLp.neg_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    · ext i; fin_cases i; simp [affineEqMap_apply, b, hAx]
    · ext j; fin_cases j; simp
  refine ⟨?_, fun {Δν} hΔν ↦ ?_⟩
  · rintro ⟨P, c, r₀, hP, hc, hr₀, hweak, hcontr⟩
    let e₀ : SPPIDState 2 1 1 := sppidPack (WithLp.toLp 2 ![1, 0]) 0 0
    let eν : SPPIDState 2 1 1 := sppidPack 0 (WithLp.toLp 2 ![1]) 0
    have he₀_norm : ‖e₀‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow,
        show e₀ = sppidPack (WithLp.toLp 2 ![1, 0]) 0 0 from rfl, norm_sq_sppidPack]
      simp only [norm_zero, zero_pow two_ne_zero, add_zero]
      rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]
    have heν_norm : ‖eν‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow,
        show eν = sppidPack (0 : EuclideanSpace ℝ (Fin 2)) (WithLp.toLp 2 ![1]) 0 from rfl,
        norm_sq_sppidPack]
      simp only [norm_zero, zero_pow two_ne_zero, zero_add, add_zero]
      rw [EuclideanSpace.norm_sq_eq]; simp
    have heν_ne : eν ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at heν_norm; norm_num at heν_norm
    let p₀₀ := ⟪e₀, P.toEuclideanLin e₀⟫
    let p₀₁ := ⟪e₀, P.toEuclideanLin eν⟫
    let p₁₁ := ⟪eν, P.toEuclideanLin eν⟫
    have hp₀₀_pos : 0 < p₀₀ := by
      have he₀_ne : e₀ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at he₀_norm; norm_num at he₀_norm
      have hwn := (Matrix.weightedNorm_eq_zero_iff_of_posDef hP).not.mpr he₀_ne
      dsimp only [p₀₀]
      rw [← Matrix.weightedNorm_sq_of_posSemidef hP.posSemidef]
      exact sq_pos_of_pos (lt_of_le_of_ne (Matrix.weightedNorm_nonneg P e₀) (Ne.symm hwn))
    have hp₁₁_pos : 0 < p₁₁ := by
      have hwn := (Matrix.weightedNorm_eq_zero_iff_of_posDef hP).not.mpr heν_ne
      dsimp only [p₁₁]
      rw [← Matrix.weightedNorm_sq_of_posSemidef hP.posSemidef]
      exact sq_pos_of_pos (lt_of_le_of_ne (Matrix.weightedNorm_nonneg P eν) (Ne.symm hwn))
    have hp₀₁_pos : 0 < p₀₁ := by
      let tEps := min (r₀ / 2) (kPin / 2)
      have htEps_pos : 0 < tEps := lt_min (half_pos hr₀) (half_pos hkPin)
      let zEps := tEps • eν
      have hzEps_eq : zEps = sppidPack (WithLp.toLp 2 ![0, 0]) (WithLp.toLp 2 ![tEps])
          (WithLp.toLp 2 ![0]) := by
        ext (i | (i | j))
        · fin_cases i <;> simp [zEps, eν]
        · fin_cases i; simp [zEps, eν]
        · fin_cases j; simp [zEps, eν]
      have hzEps_ball : e zEps ∈ Metric.ball (e zStar) r₀ := by
        dsimp only [zStar]
        rw [Metric.mem_ball, dist_eq_norm, ← map_sub, e.norm_map, sub_zero]
        simp only [zEps, norm_smul, Real.norm_of_nonneg htEps_pos.le, heν_norm, mul_one]
        exact (min_le_left _ _).trans_lt (half_lt_self hr₀)
      have hin := inner_sub_le_of_logNorm_ball (hcontr.1) c (hcontr.2.2.2.2.1 0 le_rfl)
        (hcontr.2.2.2.2.2 0 le_rfl) (Metric.mem_ball_self hr₀) hzEps_ball
      have hFz0 : F zStar = 0 := (sppidPack_eq_zero_iff_isKKT f (affineEqMap A b) g
        hkIeq hkDeq hkPin hkIin 0 0 0).mpr hkkt
      have hFeps : F zEps = -(tEps * (1 + kDeq)⁻¹) • e₀ := by
        have hle0 : (0 : ℝ) + kPin * (0 - 1) ≤ 0 := by linarith
        rw [hzEps_eq, hF_eval 0 0 tEps 0]
        dsimp only; rw [ite_eq_left hle0]
        simp only [zero_mul, mul_zero, zero_add, add_zero]
        ext (i | (i | j))
        · fin_cases i <;> simp [e₀]; ring
        · fin_cases i; simp [e₀]
        · fin_cases j; simp [e₀]
      have hP_cong : ∀ z₁ z₂ : SPPIDState 2 1 1,
          ⟪e z₁, (P.reindex idxE idxE).toEuclideanLin (e z₂)⟫ = ⟪z₁, P.toEuclideanLin z₂⟫ :=
        fun z₁ z₂ ↦ by
          have hre : (P.reindex idxE idxE).toEuclideanLin (e z₂) = e (P.toEuclideanLin z₂) := by
            ext k; simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
              dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply, sppidStateFinEquiv_apply, e]
            exact Equiv.sum_comp idxE.symm fun j ↦ P (idxE.symm k) j * z₂ j
          rw [hre, e.inner_map_map]
      have hin' : ⟪zEps - zStar, P.toEuclideanLin (F zEps - F zStar)⟫ ≤
          -c * P.weightedNorm (zEps - zStar) ^ 2 := by
        dsimp only at hin
        rwa [e.symm_apply_apply, e.symm_apply_apply, ← map_sub, ← map_sub, hP_cong,
          Matrix.weightedNorm_sq_of_posSemidef hcontr.1.posSemidef, hP_cong,
          ← Matrix.weightedNorm_sq_of_posSemidef hP.posSemidef] at hin
      dsimp only [zStar] at hin'
      rw [sub_zero, hFz0, sub_zero, hFeps] at hin'
      simp only [zEps, map_smul, inner_smul_left, inner_smul_right, conj_trivial,
        Matrix.weightedNorm_sq_of_posSemidef hP.posSemidef] at hin'
      have hp₀₁_eq : ⟪eν, P.toEuclideanLin e₀⟫ = p₀₁ := by
        rw [Matrix.inner_toEuclideanLin_comm hP.isHermitian, real_inner_comm]
      rw [hp₀₁_eq, show ⟪eν, P.toEuclideanLin eν⟫ = p₁₁ from rfl] at hin'
      have hneg_pos : 0 < c * (tEps * (tEps * p₁₁)) := by positivity
      have hmul_pos : 0 < tEps * (tEps * (1 + kDeq)⁻¹ * p₀₁) := by linarith
      have hinner_pos : 0 < tEps * (1 + kDeq)⁻¹ * p₀₁ := pos_of_mul_pos_right hmul_pos htEps_pos.le
      exact pos_of_mul_pos_right hinner_pos (mul_nonneg htEps_pos.le (inv_nonneg.mpr hm₀_pos.le))
    let s := -(p₀₀ + 1) / p₀₁
    let C₀ := s / (1 + kDeq) + kIeq * (p₀₁ + s * p₁₁)
    let x₀ := (1 + kDeq) * |C₀| + 1
    let b₀ := (1 + 2 * x₀ ^ 2) * Real.exp (x₀ ^ 2)
    have hx₀_ge1 : 1 ≤ x₀ := by dsimp only [x₀]; linarith [mul_nonneg hm₀_pos.le (abs_nonneg C₀)]
    let w₀ : SPPIDState 2 1 1 := sppidPack (WithLp.toLp 2 ![x₀, 0]) 0 0
    let v : SPPIDState 2 1 1 := e₀ + s • eν
    let u : SPPIDState 2 1 1 := -((b₀ + kPeq + s) / (1 + kDeq)) • e₀ + kIeq • eν
    have hF_line : ∀ t : ℝ, F (w₀ + t • v) =
        -((1 + kDeq)⁻¹ * ((x₀ + t) * Real.exp ((x₀ + t) ^ 2) + (t * s + kPeq * (x₀ + t)))) •
          e₀ + (kIeq * (x₀ + t)) • eν := fun t ↦ by
      have hw_eq : w₀ + t • v = sppidPack (WithLp.toLp 2 ![x₀ + t, 0]) (WithLp.toLp 2 ![t * s])
          (WithLp.toLp 2 ![0]) := by
        ext (i | (i | j))
        · fin_cases i <;> simp [w₀, v, e₀, eν]
        · fin_cases i; simp [w₀, v, e₀, eν]
        · fin_cases j; simp [w₀, v, e₀, eν]
      rw [hw_eq, hF_eval (x₀ + t) 0 (t * s) 0]
      have hle0 : 0 + kPin * (0 - 1) ≤ 0 := by linarith
      dsimp only; rw [ite_eq_left hle0]
      simp only [zero_add, neg_zero, sub_self, mul_zero]
      ext (i | (i | j))
      · rcases (by fin_cases i <;> [exact Or.inl rfl; exact Or.inr rfl] : i = 0 ∨ i = 1) with
          rfl | rfl
        · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, sppidPack_def, Sum.elim_inl,
            Matrix.cons_val_zero, PiLp.zero_apply, e₀, eν]
          ring
        · simp [e₀, eν]
      · fin_cases i; simp [e₀, eν]
      · fin_cases j; simp [e₀, eν]
    have hF_der : HasDerivAt (fun t : ℝ ↦ F (w₀ + t • v)) u 0 := by
      have hx_der : HasDerivAt (fun t : ℝ ↦ (x₀ + t) * Real.exp ((x₀ + t) ^ 2)) b₀ 0 := by
        have hlin : HasDerivAt (fun t : ℝ ↦ x₀ + t) 1 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).const_add x₀
        have hex : HasDerivAt (fun t : ℝ ↦ Real.exp ((x₀ + t) ^ 2))
            ((2 * x₀) * Real.exp (x₀ ^ 2)) 0 := by
          have hsq : HasDerivAt (fun t : ℝ ↦ (x₀ + t) ^ 2) (2 * x₀) 0 :=
            ((hasDerivAt_pow 2 (x₀ + 0)).comp 0 hlin).congr_deriv (by simp)
          simpa only [add_zero, mul_comm (Real.exp (x₀ ^ 2))] using hsq.exp
        exact (hlin.mul hex).congr_deriv (by dsimp only [b₀]; simp; ring)
      have hlin2 : HasDerivAt (fun t : ℝ ↦ t * s + kPeq * (x₀ + t)) (s + kPeq) 0 :=
        HasDerivAt.add (by simpa using (hasDerivAt_id (0 : ℝ)).mul_const s)
          (by simpa using ((hasDerivAt_id (0 : ℝ)).const_add x₀).const_mul kPeq)
      have hcoef1 : HasDerivAt (fun t : ℝ ↦ -((1 + kDeq)⁻¹ *
          ((x₀ + t) * Real.exp ((x₀ + t) ^ 2) + (t * s + kPeq * (x₀ + t)))))
          (-((b₀ + kPeq + s) / (1 + kDeq))) 0 :=
        ((hx_der.add hlin2).const_mul (1 + kDeq)⁻¹).neg.congr_deriv (by ring)
      have hcoef2 : HasDerivAt (fun t : ℝ ↦ kIeq * (x₀ + t)) kIeq 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_add x₀).const_mul kIeq
      rw [show (fun t : ℝ ↦ F (w₀ + t • v)) = fun t ↦
          (-((1 + kDeq)⁻¹ * ((x₀ + t) * Real.exp ((x₀ + t) ^ 2) + (t * s + kPeq * (x₀ + t))))) •
            e₀ + (kIeq * (x₀ + t)) • eν from funext hF_line]
      exact (hcoef1.smul_const e₀).add (hcoef2.smul_const eν)
    have hP_slope : ∀ t : ℝ, 0 < t →
        ⟪v, P.toEuclideanLin (t⁻¹ • (F (w₀ + t • v) - F w₀))⟫ ≤ 0 := fun t ht ↦ by
      have hw := hweak (w₀ + t • v) w₀
      rw [add_sub_cancel_left, inner_smul_left] at hw
      rw [map_smul, inner_smul_right]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ht.le)
        (nonpos_of_mul_nonpos_right hw ht)
    have hlim : Tendsto (fun t : ℝ ↦ ⟪v, P.toEuclideanLin (t⁻¹ • (F (w₀ + t • v) - F w₀))⟫)
        (𝓝[>] 0) (𝓝 ⟪v, P.toEuclideanLin u⟫) := by
      have hsl := (hasDerivAt_iff_tendsto_slope_zero.mp hF_der).mono_left
        (nhdsWithin_mono 0 (fun _ ht ↦ ne_of_gt (Set.mem_Ioi.mp ht)))
      have hc : Continuous fun q : SPPIDState 2 1 1 ↦ ⟪v, P.toEuclideanLin q⟫ :=
        continuous_const.inner (Matrix.toEuclideanCLM (𝕜 := ℝ) P).continuous
      exact (hc.continuousAt.tendsto.comp hsl).congr
        (fun t ↦ by simp only [Function.comp_def, zero_add, zero_smul, add_zero])
    have hle0 : ⟪v, P.toEuclideanLin u⟫ ≤ 0 :=
      le_of_tendsto hlim (eventually_nhdsWithin_of_forall fun t ht ↦ hP_slope t ht)
    have hv_e0 : ⟪v, P.toEuclideanLin e₀⟫ = -1 := by
      dsimp only [v]
      rw [inner_add_left, real_inner_smul_left,
        show ⟪eν, P.toEuclideanLin e₀⟫ = p₀₁ by
          rw [Matrix.inner_toEuclideanLin_comm hP.isHermitian, real_inner_comm]]
      change p₀₀ + s * p₀₁ = -1
      dsimp only [s]; field_simp [hp₀₁_pos.ne']; ring
    have hv_eν : ⟪v, P.toEuclideanLin eν⟫ = p₀₁ + s * p₁₁ := by
      dsimp only [v]; rw [inner_add_left, real_inner_smul_left]
    have hvu : ⟪v, P.toEuclideanLin u⟫ = (b₀ + kPeq) / (1 + kDeq) + C₀ := by
      dsimp only [u, C₀]
      rw [map_add, map_smul, map_smul, inner_add_right, inner_smul_right, inner_smul_right,
        hv_e0, hv_eν]
      ring
    have hb₀_gt : (1 + kDeq) * |C₀| < b₀ := by
      have hexp : 1 ≤ Real.exp (x₀ ^ 2) := Real.one_le_exp (sq_nonneg x₀)
      have hx2 : x₀ ≤ x₀ ^ 2 := by nlinarith
      have hb_ge : 1 + 2 * x₀ ^ 2 ≤ b₀ := by
        dsimp only [b₀]; nlinarith [show 0 < 1 + 2 * x₀ ^ 2 by positivity]
      dsimp only [x₀] at hb_ge ⊢; nlinarith [abs_nonneg C₀]
    have hvu_pos : 0 < (b₀ + kPeq) / (1 + kDeq) + C₀ := by
      have h1 : |C₀| < (b₀ + kPeq) / (1 + kDeq) := (lt_div_iff₀ hm₀_pos).mpr (by linarith)
      linarith [neg_abs_le C₀]
    linarith
  · intro z₀
    have hFz0 : F zStar = 0 := (sppidPack_eq_zero_iff_isKKT f (affineEqMap A b) g
      hkIeq hkDeq hkPin hkIin 0 0 0).mpr hkkt
    have hFz₀ : F z₀ = sppidPack (WithLp.toLp 2 ![-(1 + kDeq)⁻¹ * Δν, 0]) 0 0 := by
      have hz₀_eq : z₀ = sppidPack (WithLp.toLp 2 ![0, 0]) (WithLp.toLp 2 ![Δν])
          (WithLp.toLp 2 ![0]) := by
        ext (i | (i | j)) <;> [fin_cases i; fin_cases i; fin_cases j] <;> rfl
      rw [hz₀_eq, hF_eval 0 0 Δν 0]
      have hle0 : (0 : ℝ) + kPin * (0 - 1) ≤ 0 := by linarith
      dsimp only; rw [ite_eq_left hle0]
      simp only [zero_mul, mul_zero, zero_add, add_zero]
      ext (i | (i | j)) <;> [fin_cases i; fin_cases i; fin_cases j] <;> simp
    have hinner0 : ⟪z₀ - zStar, PGlob.toEuclideanLin (F z₀ - F zStar)⟫ = 0 := by
      dsimp only [zStar]
      rw [sub_zero, hFz0, hFz₀, sub_zero, sppidGlobalMetricMatrix_toEuclideanLin_sppidPack,
        inner_sppidPack]
      simp
    refine ⟨hinner0, fun {z c} hc hz0_eq hzd hle ↦ ?_⟩
    have hPG := sppidGlobalMetricMatrix_posDef (m := 1) A hkDeq hkIeq hkPin hkIin
    let PG_clm := Matrix.toEuclideanCLM (𝕜 := ℝ) PGlob
    let V : ℝ → ℝ := fun t ↦ PGlob.weightedNorm (z t - zStar) ^ 2
    let W : ℝ → ℝ := fun t ↦ Real.exp (-2 * c * t) * V 0
    have hV_eq : V = fun t ↦ ⟪z t - zStar, PG_clm (z t - zStar)⟫ := funext fun t ↦ by
      dsimp only [V, PG_clm]; rw [Matrix.weightedNorm_sq_of_posSemidef hPG.posSemidef,
        Matrix.toEuclideanCLM_apply]
    have hV_der0 : HasDerivWithinAt V 0 (Set.Ici 0) 0 := by
      rw [hV_eq]
      have hd := (hzd 0 le_rfl).sub_const zStar
      refine (hd.inner ℝ (PG_clm.hasFDerivAt.comp_hasDerivWithinAt 0 hd)).congr_deriv ?_
      simp only [Function.comp_def, PG_clm, Matrix.toEuclideanCLM_apply, hz0_eq]
      dsimp only [zStar] at hinner0 ⊢
      have h1 : ⟪z₀ - 0, PGlob.toEuclideanLin (F z₀)⟫ = 0 := by
        rw [show F z₀ = F z₀ - F 0 by rw [hFz0, sub_zero]]; exact hinner0
      have h2 : ⟪F z₀, PGlob.toEuclideanLin (z₀ - 0)⟫ = 0 := by
        rw [real_inner_comm, ← Matrix.inner_toEuclideanLin_comm hPG.isHermitian]; exact h1
      rw [h1, h2, add_zero]
    have hW_der0 : HasDerivWithinAt W (-2 * c * V 0) (Set.Ici 0) 0 := by
      have hex : HasDerivAt (fun t : ℝ ↦ Real.exp (-2 * c * t) * V 0) (-2 * c * V 0) 0 := by
        simpa using (((hasDerivAt_id (0 : ℝ)).const_mul (-2 * c)).exp.mul_const (V 0)).congr_deriv
          (by simp)
      exact hex.hasDerivWithinAt
    have hVW : ∀ t ≥ 0, V t ≤ W t := fun t ht ↦ by
      have hsq := pow_le_pow_left₀ (Matrix.weightedNorm_nonneg PGlob _) (hle t ht) 2
      rw [mul_pow, ← Real.exp_nat_mul] at hsq
      simpa only [V, W, Nat.cast_ofNat, mul_comm (2 : ℝ), mul_assoc, neg_mul, mul_neg, hz0_eq]
        using hsq
    have hslope : ∀ t > 0, (V t - V 0) / t ≤ (W t - W 0) / t := fun t ht ↦ by
      have hW0 : W 0 = V 0 := by simp [W]
      have hnum : V t - V 0 ≤ W t - W 0 := by linarith [hVW t ht.le, hW0]
      exact div_le_div_of_nonneg_right hnum ht.le
    have htV : Tendsto (fun t : ℝ ↦ t⁻¹ * (V t - V 0)) (𝓝[>] 0) (𝓝 0) := by
      have hsl := (hasDerivWithinAt_iff_tendsto_slope.mp hV_der0).mono_left
        (nhdsWithin_mono 0 (fun t ht ↦ ⟨(Set.mem_Ioi.mp ht).le, ne_of_gt ht⟩))
      exact hsl.congr fun t ↦ by simp only [slope_def_field, sub_zero, div_eq_inv_mul]
    have htW : Tendsto (fun t : ℝ ↦ t⁻¹ * (W t - W 0)) (𝓝[>] 0) (𝓝 (-2 * c * V 0)) := by
      have hsl := (hasDerivWithinAt_iff_tendsto_slope.mp hW_der0).mono_left
        (nhdsWithin_mono 0 (fun t ht ↦ ⟨(Set.mem_Ioi.mp ht).le, ne_of_gt ht⟩))
      exact hsl.congr fun t ↦ by simp only [slope_def_field, sub_zero, div_eq_inv_mul]
    have hle_der : (0 : ℝ) ≤ -2 * c * V 0 :=
      le_of_tendsto_of_tendsto htV htW (eventually_nhdsWithin_of_forall fun t ht ↦ by
        simpa only [div_eq_inv_mul] using hslope t ht)
    have hz₀_ne : z 0 - zStar ≠ 0 := fun h0 ↦ by
      have h1 := congrArg (fun q : SPPIDState 2 1 1 ↦ q (Sum.inr (Sum.inl 0))) h0
      simp [hz0_eq, z₀, show zStar = 0 from rfl, hΔν] at h1
    have hV0_pos : 0 < V 0 := sq_pos_of_pos (lt_of_le_of_ne (Matrix.weightedNorm_nonneg PGlob _)
      (Ne.symm ((Matrix.weightedNorm_eq_zero_iff_of_posDef hPG).not.mpr hz₀_ne)))
    nlinarith

end SingleMetricCounterexample

/-! ### 2. Relation to Primal–Dual Gradient Dynamics (§3.4, Lemma 3.2) -/

section AugPDGDvsSPPID

/-- Nonconvex quadratic objective `f(x) = (w₁ / 2) x₀² + (w₂ / 2) x₁²` (§3.4). -/
def compQP_f (w₁ w₂ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (w₁ / 2) * x 0 ^ 2 + (w₂ / 2) * x 1 ^ 2

/-- Equality constraint matrix `A = [[0, a]]` (§3.4). -/
def compQP_A (a : ℝ) : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![0, a]]

/-- Inequality constraint map `g(x) = [x₀ - d]` (§3.4). -/
def compQP_g (d : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 ![x 0 - d]

theorem compQP_f_def (w₁ w₂ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    compQP_f w₁ w₂ x = (w₁ / 2) * x 0 ^ 2 + (w₂ / 2) * x 1 ^ 2 := by rfl

theorem compQP_A_def (a : ℝ) : compQP_A a = Matrix.of ![![0, a]] := by rfl

theorem compQP_g_def (d : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    compQP_g d x = WithLp.toLp 2 ![x 0 - d] := by rfl

private lemma hasGradientAt_compQP_f (w₁ w₂ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (compQP_f w₁ w₂) (WithLp.toLp 2 ![w₁ * x 0, w₂ * x 1]) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let p₀ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let p₁ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  exact ((((p₀.hasFDerivAt (x := x)).pow 2).const_mul (w₁ / 2)).add
    (((p₁.hasFDerivAt (x := x)).pow 2).const_mul (w₂ / 2))).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ by
      simp only [add_apply, smul_apply, p₀, p₁, PiLp.proj_apply, smul_eq_mul,
        InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
        Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring)

private lemma hasGradientAt_compQP_g0 (d : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (fun y ↦ compQP_g d y 0) (WithLp.toLp 2 ![1, 0]) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := x).sub_const d).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ by
      change v 0 = ⟪WithLp.toLp 2 ![1, 0], v⟫
      simp [PiLp.inner_apply, Fin.sum_univ_two])

/-- When `w₂ < 0`, `compQP_f w₁ w₂` is genuinely nonconvex on `ℝ²`. -/
theorem compQP_nonconvex (w₁ : ℝ) {w₂ : ℝ} (hw₂ : w₂ < 0) :
    ¬ ConvexOn ℝ Set.univ (compQP_f w₁ w₂) := by
  intro hconv
  let x₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let x₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, -1]
  have hineq := hconv.2 (mem_univ x₁) (mem_univ x₂) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hmid : (1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂ = 0 := by
    ext i; fin_cases i <;> simp [x₁, x₂]
  rw [hmid] at hineq
  simp only [compQP_f_def, x₁, x₂, PiLp.zero_apply, smul_eq_mul] at hineq
  norm_num at hineq
  linarith

/-- Unique KKT equilibrium `z⋆ = 0` of the comparison NLP (`eq_ineq_constraints.tex:381`). -/
theorem compQP_unique_kkt {w₁ : ℝ} (hw₁ : 0 < w₁) (w₂ : ℝ) {a d : ℝ} (ha : a ≠ 0) (hd : 0 < d) :
    ∀ z : SPPIDState 2 1 1,
      z ∈ kktStateSet (compQP_f w₁ w₂) (affineEqMap (compQP_A a) 0) (compQP_g d) ↔ z = 0 := by
  intro z
  refine ⟨fun hz ↦ ?_, fun h0 ↦ ?_⟩
  · rw [mem_kktStateSet_iff, isKKT_iff] at hz
    obtain ⟨hstat, heq0, hineq, hxi_nn, hcomp⟩ := hz
    have hx1 : sppidPrimal z 1 = 0 := by
      have h0 := congrArg (fun q : EuclideanSpace ℝ (Fin 1) ↦ q 0) heq0
      simp only [affineEqMap_apply, compQP_A_def, sub_zero, Matrix.toEuclideanLin,
        Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_mul, zero_add,
        PiLp.zero_apply] at h0
      exact (mul_eq_zero.mp h0).resolve_left ha
    have hgrad_f := (hasGradientAt_compQP_f w₁ w₂ (sppidPrimal z)).gradient
    have hgrad_g := (hasGradientAt_compQP_g0 d (sppidPrimal z)).gradient
    have hc0 := congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) hstat
    have hc1 := congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1) hstat
    rw [PiLp.add_apply, PiLp.add_apply, jacobianMatrix_affineEqMap, hgrad_f,
      jacobianMatrix_transpose_toEuclideanLin_eq_sum, Fin.sum_univ_one, hgrad_g] at hc0 hc1
    simp only [compQP_A_def, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply, Matrix.of_apply, Fin.sum_univ_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, PiLp.smul_apply, smul_eq_mul,
      PiLp.zero_apply, zero_mul, add_zero, mul_one] at hc0 hc1
    have hgx0 : sppidPrimal z 0 - d ≤ 0 := hineq 0
    have hxi0_nn : 0 ≤ sppidXi z 0 := hxi_nn 0
    have hcp0 : sppidXi z 0 * (sppidPrimal z 0 - d) = 0 := hcomp 0
    have hxi0 : sppidXi z 0 = 0 := by
      by_contra hne
      have hlt : 0 < sppidXi z 0 := lt_of_le_of_ne hxi0_nn (Ne.symm hne)
      have hx0 : sppidPrimal z 0 = d := sub_eq_zero.mp ((mul_eq_zero.mp hcp0).resolve_left hlt.ne')
      nlinarith
    have hx0 : sppidPrimal z 0 = 0 := by
      rw [hxi0, add_zero] at hc0
      exact (mul_eq_zero.mp hc0).resolve_left hw₁.ne'
    have hnu0 : sppidNu z 0 = 0 := by
      rw [hx1, mul_zero, zero_add, mul_zero, add_zero] at hc1
      exact (mul_eq_zero.mp hc1).resolve_left ha
    ext (i | (i | j)) <;> [fin_cases i; fin_cases i; fin_cases j];
      exacts [hx0, hx1, hnu0, hxi0]
  · subst h0
    rw [mem_kktStateSet_iff, isKKT_iff, sppidPrimal.map_zero, sppidNu.map_zero, sppidXi.map_zero,
      jacobianMatrix_affineEqMap, (hasGradientAt_compQP_f w₁ w₂ 0).gradient]
    refine ⟨?_, ?_, fun j ↦ by fin_cases j; simp [compQP_g_def]; linarith,
      fun j ↦ by simp, fun j ↦ by simp⟩
    · ext i; fin_cases i <;> simp [compQP_A_def]
    · ext i; fin_cases i; simp [compQP_A_def]

private lemma compQP_sppid_eval {w₁ w₂ a d kPeq kIeq kDeq kPin kIin : ℝ}
    (hkDeq : 0 ≤ kDeq) (x₀ x₁ ν₀ ξ₀ : ℝ) :
    let F := sppidField (compQP_f w₁ w₂) (affineEqMap (compQP_A a) 0) (compQP_g d)
      kPeq kIeq kDeq kPin kIin
    let r := if ξ₀ + kPin * (x₀ - d) ≤ 0 then 0 else ξ₀ + kPin * (x₀ - d)
    let γ := (1 + kDeq * a ^ 2)⁻¹
    F (sppidPack (WithLp.toLp 2 ![x₀, x₁]) (WithLp.toLp 2 ![ν₀]) (WithLp.toLp 2 ![ξ₀])) =
      sppidPack
        (WithLp.toLp 2 ![-(w₁ * x₀ + r), -γ * ((w₂ + kPeq * a ^ 2) * x₁ + a * ν₀)])
        (WithLp.toLp 2 ![kIeq * a * x₁])
        (WithLp.toLp 2 ![kIin * (r - ξ₀)]) := by
  intro F r γ
  have hgam_pos : 0 < 1 + kDeq * a ^ 2 := by positivity
  have hMinv : (1 + kDeq • ((compQP_A a)ᵀ * compQP_A a))⁻¹ = Matrix.diagonal ![1, γ] := by
    refine Matrix.inv_eq_left_inv ?_
    rw [show 1 + kDeq • ((compQP_A a)ᵀ * compQP_A a) =
        Matrix.diagonal ![1, 1 + kDeq * a ^ 2] from by
      ext i j; rcases fin2_eq i with rfl | rfl <;> rcases fin2_eq j with rfl | rfl <;>
        norm_num [compQP_A_def, Matrix.mul_apply, sq],
      Matrix.diagonal_mul_diagonal]
    ext i j; rcases fin2_eq i with rfl | rfl <;> rcases fin2_eq j with rfl | rfl <;>
      simp only [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne, Matrix.one_apply_eq,
        Matrix.one_apply_ne, ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true,
        Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, γ, inv_mul_cancel₀ hgam_pos.ne']
  have hdiag : ∀ u₀ u₁ : ℝ,
      (Matrix.diagonal ![1, γ]).toEuclideanLin (WithLp.toLp 2 ![u₀, u₁]) =
        WithLp.toLp 2 ![u₀, γ * u₁] := fun u₀ u₁ ↦ by
    ext i; rcases fin2_eq i with rfl | rfl <;>
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
  have hrel : reluVec (WithLp.toLp 2 ![ξ₀] + kPin • compQP_g d (WithLp.toLp 2 ![x₀, x₁])) =
      WithLp.toLp 2 ![r] := by
    ext j; fin_cases j
    simp only [reluVec_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, compQP_g_def,
      Matrix.cons_val_fin_one, r]
    split_ifs with hle
    · exact max_eq_right hle
    · exact max_eq_left (not_le.mp hle).le
  have hgrad_g0 : gradient (fun y ↦ compQP_g d y 0) (WithLp.toLp 2 ![x₀, x₁]) =
      WithLp.toLp 2 ![1, 0] := (hasGradientAt_compQP_g0 d _).gradient
  have hAx : (compQP_A a).toEuclideanLin (WithLp.toLp 2 ![x₀, x₁]) =
      WithLp.toLp 2 ![a * x₁] := by
    ext i; fin_cases i
    simp [compQP_A_def, Matrix.toEuclideanLin, Matrix.toLpLin_apply]; ring
  have hATw : ∀ w : ℝ, (compQP_A a)ᵀ.toEuclideanLin (WithLp.toLp 2 ![w]) =
      WithLp.toLp 2 ![0, a * w] := fun w ↦ by
    ext i; rcases fin2_eq i with rfl | rfl <;>
      simp [compQP_A_def, Matrix.toEuclideanLin, Matrix.toLpLin_apply, mul_comm]
  have hv : gradient (compQP_f w₁ w₂) (WithLp.toLp 2 ![x₀, x₁]) +
        (compQP_A a)ᵀ.toEuclideanLin
          (WithLp.toLp 2 ![ν₀] + kPeq • affineEqMap (compQP_A a) 0 (WithLp.toLp 2 ![x₀, x₁])) +
        (jacobianMatrix (compQP_g d) (WithLp.toLp 2 ![x₀, x₁]))ᵀ.toEuclideanLin
          (WithLp.toLp 2 ![r]) =
      WithLp.toLp 2 ![w₁ * x₀ + r, (w₂ + kPeq * a ^ 2) * x₁ + a * ν₀] := by
    have harg : WithLp.toLp 2 ![ν₀] + kPeq • affineEqMap (compQP_A a) 0 (WithLp.toLp 2 ![x₀, x₁]) =
        WithLp.toLp 2 ![ν₀ + kPeq * (a * x₁)] := by
      ext i; fin_cases i; simp [affineEqMap_apply, hAx]
    rw [harg, hATw]
    ext i
    rw [PiLp.add_apply, PiLp.add_apply, (hasGradientAt_compQP_f w₁ w₂ _).gradient,
      jacobianMatrix_transpose_toEuclideanLin_eq_sum, Fin.sum_univ_one, hgrad_g0]
    rcases fin2_eq i with rfl | rfl <;> simp; ring
  rw [show F = sppidField (compQP_f w₁ w₂) (affineEqMap (compQP_A a) 0) (compQP_g d)
      kPeq kIeq kDeq kPin kIin from rfl,
    sppidField_sppidPack, sppidPrimalField_def, sppidEqDualField_def, antiWindupIneqField_def,
    sppidMetricMatrix_affineEqMap, jacobianMatrix_affineEqMap, hMinv, hrel, hv, hdiag]
  congr 1
  · ext i; rcases fin2_eq i with rfl | rfl <;>
      simp only [PiLp.neg_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  · ext i; fin_cases i; simp [affineEqMap_apply, hAx]; ring
  · ext j; fin_cases j; simp

/-- **Instability of Aug-PDGD on the comparison problem (Lemma 3.2)**:
for every parameter choice (`kPeq = kDeq = 0`, arbitrary `0 < kIeq, kPin, kIin`) and every `δ > 0`,
there is an explicit Aug-PDGD trajectory starting within `δ` of `z⋆ = 0` with `‖z(t)‖ → ∞`. -/
theorem comparison_aug_pdgd_unstable (w₁ : ℝ) {w₂ a d kIeq kPin kIin : ℝ}
    (hw₂ : w₂ < 0) (ha : a ≠ 0) (hd : 0 < d) (hkIeq : 0 < kIeq) (hkPin : 0 < kPin) :
    let F := sppidField (compQP_f w₁ w₂) (affineEqMap (compQP_A a) 0) (compQP_g d)
      0 kIeq 0 kPin kIin
    ∀ δ > 0, ∃ z : ℝ → SPPIDState 2 1 1,
      ‖z 0‖ < δ ∧ (∀ t ≥ 0, HasDerivWithinAt z (F (z t)) (Set.Ici 0) t) ∧
        Tendsto (fun t ↦ ‖z t‖) atTop atTop := by
  intro F δ hδ
  let u := -w₂
  let q := kIeq * a ^ 2
  have hu_pos : 0 < u := neg_pos.mpr hw₂
  have hq_pos : 0 < q := mul_pos hkIeq (sq_pos_of_ne_zero ha)
  by_cases hdisc : 4 * q ≤ u ^ 2
  · let r := (u + Real.sqrt (u ^ 2 - 4 * q)) / 2
    have hr_pos : 0 < r := by
      dsimp only [r]; linarith [Real.sqrt_nonneg (u ^ 2 - 4 * q)]
    have hr_sq : r ^ 2 - u * r + q = 0 := by
      dsimp only [r]
      have hsq : Real.sqrt (u ^ 2 - 4 * q) ^ 2 = u ^ 2 - 4 * q :=
        Real.sq_sqrt (sub_nonneg.mpr hdisc)
      nlinarith
    let C := Real.sqrt (1 + (kIeq * a / r) ^ 2)
    have hC_pos : 0 < C := Real.sqrt_pos.mpr (by positivity)
    let ε := δ / (2 * C)
    have hε_pos : 0 < ε := by positivity
    let z : ℝ → SPPIDState 2 1 1 := fun t ↦ sppidPack
      (WithLp.toLp 2 ![0, ε * Real.exp (r * t)])
      (WithLp.toLp 2 ![ε * (kIeq * a / r) * Real.exp (r * t)]) 0
    have hz0 : ‖z 0‖ < δ := by
      have hnorm : ‖z 0‖ = ε * C := by
        refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
        rw [show z 0 = sppidPack (WithLp.toLp 2 ![0, ε])
            (WithLp.toLp 2 ![ε * (kIeq * a / r)]) 0 by simp [z],
          norm_sq_sppidPack, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, norm_zero,
          zero_pow (by norm_num : 2 ≠ 0), add_zero, mul_pow,
          Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + (kIeq * a / r) ^ 2)]
        rw [Fin.sum_univ_two, Fin.sum_univ_one]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, norm_zero,
          zero_pow (by norm_num : 2 ≠ 0), zero_add, Real.norm_eq_abs, sq_abs]; ring
      rw [hnorm]; dsimp only [ε]
      rw [show δ / (2 * C) * C = δ / 2 by field_simp [hC_pos.ne']]; exact half_lt_self hδ
    have hz_der : ∀ t ≥ 0, HasDerivWithinAt z (F (z t)) (Set.Ici 0) t := fun t _ ↦ by
      have hx_der : HasDerivAt (fun s : ℝ ↦ ε * Real.exp (r * s))
          (r * (ε * Real.exp (r * t))) t :=
        (((hasDerivAt_id t).const_mul r).exp.const_mul ε).congr_deriv (by simp only [id_eq]; ring)
      have hν_der : HasDerivAt (fun s : ℝ ↦ ε * (kIeq * a / r) * Real.exp (r * s))
          (kIeq * a * (ε * Real.exp (r * t))) t :=
        ((((hasDerivAt_id t).const_mul r).exp).const_mul (ε * (kIeq * a / r))).congr_deriv
          (by simp only [id_eq]; field_simp [hr_pos.ne'])
      let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
      let f₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
      have hz_eq : z = fun s ↦ sppidPack ((ε * Real.exp (r * s)) • e₁)
          ((ε * (kIeq * a / r) * Real.exp (r * s)) • f₀) 0 := by
        ext s (i | (i | j)) <;> [fin_cases i; fin_cases i; fin_cases j] <;> simp [z, e₁, f₀]
      have hFz : F (z t) = sppidPack ((r * (ε * Real.exp (r * t))) • e₁)
          ((kIeq * a * (ε * Real.exp (r * t))) • f₀) 0 := by
        have hzt : z t = sppidPack (WithLp.toLp 2 ![0, ε * Real.exp (r * t)])
            (WithLp.toLp 2 ![ε * (kIeq * a / r) * Real.exp (r * t)]) (WithLp.toLp 2 ![0]) := by
          ext (i | (i | j)) <;> [fin_cases i; fin_cases i; fin_cases j] <;> rfl
        dsimp only [F]
        rw [hzt, compQP_sppid_eval le_rfl]
        have hd_le : 0 + kPin * (0 - d) ≤ 0 := by nlinarith
        dsimp only; rw [ite_eq_left hd_le]
        simp only [mul_zero, add_zero, zero_mul]
        ext (i | (i | j)) <;> [fin_cases i; fin_cases i; fin_cases j] <;> simp [e₁, f₀]
        dsimp only [u, q] at hr_sq; field_simp [hr_pos.ne']; nlinarith [hr_sq]
      rw [hFz, hz_eq]
      exact (hasDerivWithinAt_sppidPack_iff.mpr
        ⟨(hx_der.smul_const e₁).hasDerivWithinAt, (hν_der.smul_const f₀).hasDerivWithinAt,
          hasDerivWithinAt_const t _ 0⟩)
    have hz_tend : Tendsto (fun t ↦ ‖z t‖) atTop atTop := by
      have hge : ∀ t : ℝ, ε * Real.exp (r * t) ≤ ‖z t‖ := fun t ↦ by
        simpa [z, Real.norm_of_nonneg (mul_nonneg hε_pos.le (Real.exp_pos _).le)] using
          PiLp.norm_apply_le (z t) (Sum.inl 1)
      exact tendsto_atTop_mono hge ((Real.tendsto_exp_atTop.comp
        (tendsto_id.const_mul_atTop hr_pos)).const_mul_atTop hε_pos)
    exact ⟨z, hz0, hz_der, hz_tend⟩
  · push Not at hdisc
    let α := u / 2
    let freq := Real.sqrt (4 * q - u ^ 2) / 2
    have hα_pos : 0 < α := half_pos hu_pos
    have hfreq_pos : 0 < freq := half_pos (Real.sqrt_pos.mpr (sub_pos.mpr hdisc))
    have hαfreq_sq : α ^ 2 + freq ^ 2 = q := by
      dsimp only [α, freq]
      rw [div_pow, div_pow, Real.sq_sqrt (sub_pos.mpr hdisc).le]; ring
    let K := Real.sqrt (1 + (α / a) ^ 2)
    have hK_pos : 0 < K := Real.sqrt_pos.mpr (by positivity)
    let ε := δ / (2 * K)
    have hε_pos : 0 < ε := by positivity
    let x₁ : ℝ → ℝ := fun t ↦ ε * Real.exp (α * t) * Real.cos (freq * t)
    let ν₀ : ℝ → ℝ := fun t ↦
      (ε / a) * Real.exp (α * t) * (α * Real.cos (freq * t) + freq * Real.sin (freq * t))
    let z : ℝ → SPPIDState 2 1 1 := fun t ↦
      sppidPack (WithLp.toLp 2 ![0, x₁ t]) (WithLp.toLp 2 ![ν₀ t]) 0
    have hz0 : ‖z 0‖ < δ := by
      have hnorm : ‖z 0‖ = ε * K := by
        refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
        have hx0 : x₁ 0 = ε := by simp [x₁]
        have hν0 : ν₀ 0 = ε * (α / a) := by simp [ν₀]; ring
        rw [show z 0 = sppidPack (WithLp.toLp 2 ![0, x₁ 0]) (WithLp.toLp 2 ![ν₀ 0]) 0 by rfl,
          hx0, hν0, norm_sq_sppidPack, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
          norm_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero, mul_pow,
          Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + (α / a) ^ 2)]
        rw [Fin.sum_univ_two, Fin.sum_univ_one]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, norm_zero,
          zero_pow (by norm_num : 2 ≠ 0), zero_add, Real.norm_eq_abs, sq_abs]; ring
      rw [hnorm]; dsimp only [ε]
      rw [show δ / (2 * K) * K = δ / 2 by field_simp [hK_pos.ne']]; exact half_lt_self hδ
    have hz_der : ∀ t ≥ 0, HasDerivWithinAt z (F (z t)) (Set.Ici 0) t := fun t _ ↦ by
      have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (α * s)) (α * Real.exp (α * t)) t :=
        (((hasDerivAt_id t).const_mul α).exp).congr_deriv (by simp only [id_eq]; ring)
      have hcos : HasDerivAt (fun s : ℝ ↦ Real.cos (freq * s))
          (-freq * Real.sin (freq * t)) t :=
        (((hasDerivAt_id t).const_mul freq).cos).congr_deriv (by simp only [id_eq]; ring)
      have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin (freq * s))
          (freq * Real.cos (freq * t)) t :=
        (((hasDerivAt_id t).const_mul freq).sin).congr_deriv (by simp only [id_eq]; ring)
      have hx₁_der : HasDerivAt x₁
          (ε * Real.exp (α * t) * (α * Real.cos (freq * t) - freq * Real.sin (freq * t))) t := by
        exact ((hexp.const_mul ε).mul hcos).congr_deriv (by ring)
      have hν₀_der : HasDerivAt ν₀ (kIeq * a * x₁ t) t := by
        have hcomb := (hcos.const_mul α).add (hsin.const_mul freq)
        refine (((hexp.const_mul (ε / a)).mul hcomb).congr_deriv ?_)
        simp only [Pi.add_apply]
        have hlin : (ε / a) * Real.exp (α * t) *
            (α * (α * Real.cos (freq * t) + freq * Real.sin (freq * t)) +
              (α * (-freq * Real.sin (freq * t)) + freq * (freq * Real.cos (freq * t)))) =
            (ε / a) * Real.exp (α * t) * ((α ^ 2 + freq ^ 2) * Real.cos (freq * t)) := by ring
        have hrew : (ε / a) * (α * Real.exp (α * t)) *
              (α * Real.cos (freq * t) + freq * Real.sin (freq * t)) +
            (ε / a) * Real.exp (α * t) *
              (α * (-freq * Real.sin (freq * t)) + freq * (freq * Real.cos (freq * t))) =
            (ε / a) * Real.exp (α * t) *
              (α * (α * Real.cos (freq * t) + freq * Real.sin (freq * t)) +
                (α * (-freq * Real.sin (freq * t)) + freq * (freq * Real.cos (freq * t)))) := by
          ring
        rw [hrew, hlin, hαfreq_sq]; dsimp only [q, x₁]; field_simp [ha]
      let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
      let f₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
      have hz_eq : z = fun s ↦ sppidPack ((x₁ s) • e₁) ((ν₀ s) • f₀) 0 := by
        ext s (i | (i | j)) <;> [fin_cases i; fin_cases i; fin_cases j] <;> simp [z, e₁, f₀]
      have hFz : F (z t) = sppidPack
          ((ε * Real.exp (α * t) * (α * Real.cos (freq * t) - freq * Real.sin (freq * t))) • e₁)
          ((kIeq * a * x₁ t) • f₀) 0 := by
        have hzt : z t = sppidPack (WithLp.toLp 2 ![0, x₁ t]) (WithLp.toLp 2 ![ν₀ t])
            (WithLp.toLp 2 ![0]) := by
          ext (i | (i | j)) <;> [fin_cases i; fin_cases i; fin_cases j] <;> rfl
        dsimp only [F]
        rw [hzt, compQP_sppid_eval le_rfl]
        have hd_le : 0 + kPin * (0 - d) ≤ 0 := by nlinarith
        dsimp only; rw [ite_eq_left hd_le]
        simp only [mul_zero, add_zero, zero_mul]
        ext (i | (i | j)) <;> [fin_cases i; fin_cases i; fin_cases j] <;> simp [e₁, f₀]
        dsimp only [x₁, ν₀, α, u]; field_simp [ha]; ring
      rw [hFz, hz_eq]
      exact (hasDerivWithinAt_sppidPack_iff.mpr
        ⟨(hx₁_der.smul_const e₁).hasDerivWithinAt, (hν₀_der.smul_const f₀).hasDerivWithinAt,
          hasDerivWithinAt_const t _ 0⟩)
    have hz_tend : Tendsto (fun t ↦ ‖z t‖) atTop atTop := by
      let M := 2 * (a ^ 2 + (α ^ 2 + freq ^ 2))
      have hM_pos : 0 < M := by positivity
      have hlow : ∀ t : ℝ, (ε * freq / Real.sqrt M) * Real.exp (α * t) ≤ ‖z t‖ := fun t ↦ by
        have htrig : (a * ν₀ t - α * x₁ t) ^ 2 + (freq * x₁ t) ^ 2 =
            (ε * freq * Real.exp (α * t)) ^ 2 := by
          have ha_eq : a * ν₀ t - α * x₁ t =
              ε * Real.exp (α * t) * (freq * Real.sin (freq * t)) := by
            dsimp only [ν₀, x₁]; field_simp [ha]; ring
          rw [ha_eq, show freq * x₁ t = ε * Real.exp (α * t) * (freq * Real.cos (freq * t)) by
            dsimp only [x₁]; ring]
          calc (ε * Real.exp (α * t) * (freq * Real.sin (freq * t))) ^ 2 +
                (ε * Real.exp (α * t) * (freq * Real.cos (freq * t))) ^ 2
              = (ε * freq * Real.exp (α * t)) ^ 2 *
                  (Real.sin (freq * t) ^ 2 + Real.cos (freq * t) ^ 2) := by ring
            _ = (ε * freq * Real.exp (α * t)) ^ 2 := by
                rw [Real.sin_sq_add_cos_sq, mul_one]
        have hup : (a * ν₀ t - α * x₁ t) ^ 2 + (freq * x₁ t) ^ 2 ≤ M * ‖z t‖ ^ 2 := by
          have hzn : x₁ t ^ 2 + ν₀ t ^ 2 ≤ ‖z t‖ ^ 2 := by
            rw [show z t = sppidPack (WithLp.toLp 2 ![0, x₁ t]) (WithLp.toLp 2 ![ν₀ t]) 0 by rfl,
              norm_sq_sppidPack, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, norm_zero,
              zero_pow (by norm_num : 2 ≠ 0), add_zero]
            simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
          have hcs : (a * ν₀ t - α * x₁ t) ^ 2 ≤ 2 * (a ^ 2 * ν₀ t ^ 2 + α ^ 2 * x₁ t ^ 2) := by
            nlinarith [sq_nonneg (a * ν₀ t + α * x₁ t)]
          dsimp only [M]
          nlinarith [sq_nonneg a, sq_nonneg α, sq_nonneg freq, sq_nonneg (x₁ t), sq_nonneg (ν₀ t)]
        have hsq : ((ε * freq / Real.sqrt M) * Real.exp (α * t)) ^ 2 ≤ ‖z t‖ ^ 2 := by
          rw [mul_pow, div_pow, Real.sq_sqrt hM_pos.le, div_mul_eq_mul_div, div_le_iff₀ hM_pos]
          nlinarith [htrig, show (ε * freq * Real.exp (α * t)) ^ 2 =
            (ε * freq) ^ 2 * Real.exp (α * t) ^ 2 by ring]
        exact (abs_le_of_sq_le_sq' hsq (norm_nonneg _)).2
      exact tendsto_atTop_mono hlow ((Real.tendsto_exp_atTop.comp
        (tendsto_id.const_mul_atTop hα_pos)).const_mul_atTop (by positivity))
    exact ⟨z, hz0, hz_der, hz_tend⟩

private noncomputable def compSPPIDIdxEquiv :
    Fin 2 ⊕ (Fin 1 ⊕ Fin 1) ≃ (Fin 1 ⊕ Fin 1) ⊕ (Fin 1 ⊕ Fin 1) where
  toFun idx := match idx with
    | Sum.inl 0 => Sum.inr (Sum.inl 0)
    | Sum.inl 1 => Sum.inl (Sum.inl 0)
    | Sum.inr (Sum.inl 0) => Sum.inl (Sum.inr 0)
    | Sum.inr (Sum.inr 0) => Sum.inr (Sum.inr 0)
  invFun idx := match idx with
    | Sum.inl (Sum.inl 0) => Sum.inl 1
    | Sum.inl (Sum.inr 0) => Sum.inr (Sum.inl 0)
    | Sum.inr (Sum.inl 0) => Sum.inl 0
    | Sum.inr (Sum.inr 0) => Sum.inr (Sum.inr 0)
  left_inv := by rintro (i | (i | j)) <;> [fin_cases i; fin_cases i; fin_cases j] <;> rfl
  right_inv := by
    rintro ((i | i) | (j | j)) <;> [fin_cases i; fin_cases i; fin_cases j; fin_cases j] <;> rfl

/-- **Local exponential stability of SPPID on the comparison problem (Lemma 3.2)**:
for any `kPeq > |w₂| / a²` and `kIeq, kPin, kIin > 0`, `kDeq ≥ 0`, SPPID is locally strongly
contracting around `z⋆ = 0`, and `z⋆ = 0` is locally exponentially stable. -/
theorem comparison_sppid_locally_exp_stable {w₁ w₂ a d kPeq kIeq kDeq kPin kIin : ℝ}
    (hw₁ : 0 < w₁) (hw₂ : w₂ < 0) (ha : a ≠ 0) (hd : 0 < d) (hkPeq : |w₂| / a ^ 2 < kPeq)
    (hkIeq : 0 < kIeq) (hkDeq : 0 ≤ kDeq) (hkPin : 0 < kPin) (hkIin : 0 < kIin) :
    let F := sppidField (compQP_f w₁ w₂) (affineEqMap (compQP_A a) 0) (compQP_g d)
      kPeq kIeq kDeq kPin kIin
    let e := sppidStateFinEquiv 2 1 1
    let idxE := equivSPPIDIdx 2 1 1
    ∃ (P : Matrix (Fin 2 ⊕ (Fin 1 ⊕ Fin 1)) (Fin 2 ⊕ (Fin 1 ⊕ Fin 1)) ℝ) (c r₀ δ : ℝ),
      P.PosDef ∧ 0 < c ∧ 0 < r₀ ∧ 0 < δ ∧
      IsStronglyInfContractingOn (P.reindex idxE idxE) c (Metric.ball 0 r₀)
        (fun _ w ↦ e (F (e.symm w))) ∧
      (∀ ε > 0, ∃ δ₁ > 0, ∀ z : ℝ → SPPIDState 2 1 1,
        (∀ t ≥ 0, HasDerivWithinAt z (F (z t)) (Set.Ici 0) t) →
        ‖z 0‖ < δ₁ → ∀ t ≥ 0, ‖z t‖ < ε) ∧
      ∀ z : ℝ → SPPIDState 2 1 1,
        (∀ t ≥ 0, HasDerivWithinAt z (F (z t)) (Set.Ici 0) t) →
        ‖z 0‖ < δ → ∀ t ≥ 0,
          z t ∈ Metric.ball 0 r₀ ∧
          P.weightedNorm (z t) ≤ Real.exp (-c * t) * P.weightedNorm (z 0) ∧
          Tendsto z atTop (𝓝 0) := by
  intro F e idxE
  let m₁ := 1 + kDeq * a ^ 2
  let b₁ := w₂ + kPeq * a ^ 2
  let a₁ := a ^ 2
  have hm₁_pos : 0 < m₁ := by dsimp [m₁]; positivity
  have hb₁_pos : 0 < b₁ := by
    dsimp [b₁]
    have hkPeq' : (-w₂) / a ^ 2 < kPeq := by rwa [← abs_of_neg hw₂]
    have h := (div_lt_iff₀ (sq_pos_of_ne_zero ha)).mp hkPeq'
    linarith
  have ha₁_pos : 0 < a₁ := sq_pos_of_ne_zero ha
  let M₁ : Matrix (Fin 1) (Fin 1) ℝ := m₁ • (1 : Matrix (Fin 1) (Fin 1) ℝ)
  let B₁ : Matrix (Fin 1) (Fin 1) ℝ := b₁ • (1 : Matrix (Fin 1) (Fin 1) ℝ)
  let C₁ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![a]]
  let Θ₁ : Matrix (Fin 1) (Fin 1) ℝ := kIeq • (1 : Matrix (Fin 1) (Fin 1) ℝ)
  have hCCt : C₁ * C₁ᵀ = a₁ • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j; fin_cases i; fin_cases j; simp [C₁, a₁, Matrix.mul_apply, sq]
  let α := saddleAlpha m₁ b₁ b₁ a₁ kIeq
  have hα_pos : 0 < α := saddleAlpha_pos hm₁_pos hb₁_pos hb₁_pos ha₁_pos hkIeq
  let c₁ := saddleCeq m₁ a₁ kIeq α
  have hc₁_pos : 0 < c₁ := saddleCeq_pos hm₁_pos ha₁_pos hkIeq hα_pos
  let P₁ := saddleMetricP M₁ C₁ Θ₁ α
  have hP₁_pd : P₁.PosDef := saddleMetricP_posDef hm₁_pos hb₁_pos hb₁_pos ha₁_pos hkIeq hkIeq
    le_rfl le_rfl le_rfl (le_of_eq hCCt) le_rfl le_rfl
  have hS₁_lmi := saddle_lmi hm₁_pos hm₁_pos hb₁_pos hb₁_pos ha₁_pos ha₁_pos hkIeq hkIeq
    (Matrix.isSymm_one.smul m₁) (Matrix.isSymm_one.smul b₁) (Matrix.isSymm_one.smul kIeq)
    le_rfl le_rfl le_rfl le_rfl (le_of_eq hCCt.symm) (le_of_eq hCCt) le_rfl le_rfl
  let c := min c₁ (min w₁ kIin)
  have hc_pos : 0 < c := lt_min hc₁_pos (lt_min hw₁ hkIin)
  let S₂ : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
    Matrix.fromBlocks (-w₁ • 1) 0 0 (-kIin • 1)
  let S₁ := saddleMatrix M₁ B₁ C₁ Θ₁
  let SBlock := Matrix.fromBlocks S₁ 0 0 S₂
  let PBlock : Matrix ((Fin 1 ⊕ Fin 1) ⊕ (Fin 1 ⊕ Fin 1))
      ((Fin 1 ⊕ Fin 1) ⊕ (Fin 1 ⊕ Fin 1)) ℝ := Matrix.fromBlocks P₁ 0 0 1
  have hPBlock_pd : PBlock.PosDef := posDef_fromBlocks_diag hP₁_pd Matrix.PosDef.one
  have hSBlock_lmi : SBlockᵀ * PBlock + PBlock * SBlock ≤ (2 * (-c)) • PBlock := by
    have h1 : S₁ᵀ * P₁ + P₁ * S₁ ≤ (2 * (-c)) • P₁ := hS₁_lmi.trans <| by
      rw [Matrix.le_iff,
        show (2 * (-c)) • P₁ - (-(2 * c₁)) • P₁ = (2 * (c₁ - c)) • P₁ from by
          ext i j; simp; ring]
      exact hP₁_pd.posSemidef.smul (by linarith [min_le_left c₁ (min w₁ kIin)])
    have h2 : S₂ᵀ * 1 + 1 * S₂ ≤ (2 * (-c)) • (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) := by
      rw [Matrix.le_iff]
      have hdiff : (2 * (-c)) • (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) -
          (S₂ᵀ * 1 + 1 * S₂) =
          Matrix.fromBlocks ((2 * (w₁ - c)) • 1) 0 0 ((2 * (kIin - c)) • 1) := by
        ext row col
        rcases row with i | j <;> rcases col with k | l <;>
          [fin_cases i; fin_cases i; fin_cases j; fin_cases j] <;>
          [fin_cases k; fin_cases l; fin_cases k; fin_cases l] <;>
          simp [S₂] <;> ring
      rw [hdiff]
      exact posSemidef_fromBlocks_diag
        (Matrix.PosSemidef.one.smul
          (by linarith [(min_le_right c₁ (min w₁ kIin)).trans (min_le_left w₁ kIin)]))
        (Matrix.PosSemidef.one.smul
          (by linarith [(min_le_right c₁ (min w₁ kIin)).trans (min_le_right w₁ kIin)]))
    exact lmi_fromBlocks_diag h1 h2
  let idxC := compSPPIDIdxEquiv
  let P : Matrix (Fin 2 ⊕ (Fin 1 ⊕ Fin 1)) (Fin 2 ⊕ (Fin 1 ⊕ Fin 1)) ℝ :=
    PBlock.reindex idxC.symm idxC.symm
  let S : Matrix (Fin 2 ⊕ (Fin 1 ⊕ Fin 1)) (Fin 2 ⊕ (Fin 1 ⊕ Fin 1)) ℝ :=
    SBlock.reindex idxC.symm idxC.symm
  have hP_pd : P.PosDef := hPBlock_pd.submatrix idxC.injective
  have hS_lmi : Sᵀ * P + P * S ≤ (2 * (-c)) • P := lmi_reindex hSBlock_lmi idxC
  let P' := P.reindex idxE idxE
  let S' := S.reindex idxE idxE
  have hP' : P'.PosDef := hP_pd.submatrix idxE.symm.injective
  have hS'_lmi : S'ᵀ * P' + P' * S' ≤ (2 * (-c)) • P' := by
    simpa only [Equiv.symm_symm] using lmi_reindex hS_lmi idxE.symm
  have hlog_S' : weightedLogNorm P' S' ≤ -c := (weightedLogNorm_le_iff_lmi hP' S' (-c)).mpr hS'_lmi
  let r₀ := (kPin * d) / (kPin + 1)
  have hr₀_pos : 0 < r₀ := by positivity
  let F' : EuclideanSpace ℝ (Fin (2 + (1 + 1))) → EuclideanSpace ℝ (Fin (2 + (1 + 1))) :=
    fun w ↦ e (F (e.symm w))
  have hM₁inv : M₁⁻¹ = m₁⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    refine Matrix.inv_eq_left_inv ?_
    ext i j; fin_cases i; fin_cases j; simp [M₁, hm₁_pos.ne']
  have hF_lin : ∀ z ∈ Metric.ball (0 : SPPIDState 2 1 1) r₀, F z = S.toEuclideanLin z :=
    fun z hz ↦ by
      have hn : ‖z‖ < r₀ := by simpa [Metric.mem_ball, dist_eq_norm] using hz
      have hx0_bd : |sppidPrimal z 0| < r₀ :=
        (PiLp.norm_apply_le z (Sum.inl 0)).trans_lt hn
      have hξ0_bd : |sppidXi z 0| < r₀ :=
        (PiLp.norm_apply_le z (Sum.inr (Sum.inr 0))).trans_lt hn
      have hy_lt : sppidXi z 0 + kPin * (sppidPrimal z 0 - d) < 0 := by
        have h1 : sppidXi z 0 < r₀ := (abs_lt.mp hξ0_bd).2
        have h2 : sppidPrimal z 0 < r₀ := (abs_lt.mp hx0_bd).2
        have hsum : r₀ + kPin * (r₀ - d) = 0 := by
          dsimp only [r₀]; field_simp [(by positivity : (0 : ℝ) < kPin + 1).ne']; ring
        nlinarith [hkPin]
      have hz_eq : z = sppidPack (WithLp.toLp 2 ![sppidPrimal z 0, sppidPrimal z 1])
          (WithLp.toLp 2 ![sppidNu z 0]) (WithLp.toLp 2 ![sppidXi z 0]) := by
        ext (i | (i | j)) <;> [fin_cases i; fin_cases i; fin_cases j] <;> rfl
      dsimp only [F]
      rw [hz_eq, compQP_sppid_eval hkDeq, ite_eq_left hy_lt.le, add_zero, zero_sub]
      ext q
      simp only [S, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm]
      rw [← Equiv.sum_comp idxC.symm]
      rcases q with i | (i | j) <;> [fin_cases i; fin_cases i; fin_cases j]
      · simp [SBlock, S₂, idxC, compSPPIDIdxEquiv, Fintype.sum_sum_type,
          Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
          Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂]
      · simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, sppidPrimal_apply,
          sppidNu_apply, neg_mul, sppidXi_apply, mul_neg, Fin.mk_one, sppidPack_apply_inl,
          cons_val_one, cons_val_fin_one, saddleMatrix_def, hM₁inv, Algebra.mul_smul_comm,
          mul_one, Algebra.smul_mul_assoc, one_mul, compSPPIDIdxEquiv, Equiv.coe_fn_mk,
          Equiv.symm_mk, Fintype.sum_sum_type, Finset.univ_unique, Fin.default_eq_zero,
          Finset.sum_singleton, fromBlocks_apply₁₁, Matrix.neg_apply, Matrix.smul_apply,
          one_apply_eq, smul_eq_mul, fromBlocks_apply₁₂, transpose_apply, of_apply, cons_val',
          sppidPack_apply_inr_inl, Matrix.zero_apply, cons_val_zero, zero_mul,
          sppidPack_apply_inr_inr, add_zero, SBlock, S₁, m₁, B₁, b₁, C₁, idxC]
        rw [inv_eq_one_div]; ring
      · simp [SBlock, S₁, saddleMatrix_def, Θ₁, C₁, idxC, compSPPIDIdxEquiv,
          Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
          Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂]
      · simp [SBlock, S₂, idxC, compSPPIDIdxEquiv, Fintype.sum_sum_type,
          Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂]
  have hF'_lin : ∀ w ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (2 + (1 + 1)))) r₀,
      F' w = S'.toEuclideanLin w := fun w hw ↦ by
    have hzm : e.symm w ∈ Metric.ball (0 : SPPIDState 2 1 1) r₀ := by
      simpa only [Metric.mem_ball, dist_eq_norm, sub_zero, e.symm.norm_map] using hw
    rw [show F' w = e (F (e.symm w)) from rfl, hF_lin (e.symm w) hzm]
    ext k; simp only [S', Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Matrix.reindex_apply, Matrix.submatrix_apply, sppidStateFinEquiv_apply, e]
    refine (Equiv.sum_comp idxE.symm fun j ↦ S (idxE.symm k) j * (e.symm w) j).symm.trans ?_
    simp only [e, idxE, sppidStateFinEquiv_symm_apply, Equiv.apply_symm_apply]
  have hF'_cd : ContDiffOn ℝ 1 F' (Metric.ball 0 r₀) :=
    S'.toEuclideanLin.toContinuousLinearMap.contDiff.contDiffOn.congr fun w hw ↦ hF'_lin w hw
  have hF'_jac : ∀ w ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (2 + (1 + 1)))) r₀,
      jacobianMatrix F' w = S' := fun w hw ↦ by
    have hfd : HasFDerivAt F' S'.toEuclideanLin.toContinuousLinearMap w :=
      S'.toEuclideanLin.toContinuousLinearMap.hasFDerivAt.congr_of_eventuallyEq
        (Eventually.mono (Metric.isOpen_ball.mem_nhds hw) fun u hu ↦ hF'_lin u hu)
    refine Matrix.toEuclideanLin.injective (LinearMap.ext fun v ↦ ?_)
    rw [jacobianMatrix_toEuclideanLin_apply hfd.differentiableAt, hfd.fderiv]; rfl
  have hcontr : IsStronglyInfContractingOn P' c (Metric.ball 0 r₀) (fun _ ↦ F') := by
    rw [isStronglyInfContractingOn_iff]
    exact ⟨hP', hc_pos, Metric.isOpen_ball, convex_ball 0 r₀, fun _ _ ↦ hF'_cd,
      fun _ _ w hw ↦ by rw [hF'_jac w hw]; exact hlog_S'⟩
  obtain ⟨hmP, hMP, _, _⟩ := posDef_eigenvalue_loewner_bounds hP'
  let δ := Real.sqrt (hP'.isHermitian.minEigenvalue / hP'.isHermitian.maxEigenvalue) * (r₀ / 2)
  have hδ_pos : 0 < δ := mul_pos (Real.sqrt_pos.mpr (div_pos hmP hMP)) (half_pos hr₀_pos)
  have hF0 : F 0 = 0 := by
    have h1 := hF_lin 0 (Metric.mem_ball_self hr₀_pos); rwa [map_zero] at h1
  have hF'0 : F' 0 = 0 := by simp [F', hF0]
  have hwn_eq : ∀ z₁ : SPPIDState 2 1 1, P'.weightedNorm (e z₁) = P.weightedNorm z₁ := fun z₁ ↦ by
    refine (sq_eq_sq₀ (Matrix.weightedNorm_nonneg _ _) (Matrix.weightedNorm_nonneg _ _)).mp ?_
    rw [Matrix.weightedNorm_sq_of_posSemidef hP'.posSemidef,
      Matrix.weightedNorm_sq_of_posSemidef hP_pd.posSemidef]
    have hre : P'.toEuclideanLin (e z₁) = e (P.toEuclideanLin z₁) := by
      ext k; simp only [P', Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Matrix.reindex_apply, Matrix.submatrix_apply, sppidStateFinEquiv_apply, e]
      exact Equiv.sum_comp idxE.symm fun j ↦ P (idxE.symm k) j * z₁ j
    rw [hre, e.inner_map_map]
  have hrad_decay : ∀ {r1 : ℝ}, 0 < r1 → r1 ≤ r₀ →
      let δr := Real.sqrt (hP'.isHermitian.minEigenvalue / hP'.isHermitian.maxEigenvalue) * (r1 / 2)
      0 < δr ∧ ∀ z : ℝ → SPPIDState 2 1 1,
        (∀ t ≥ 0, HasDerivWithinAt z (F (z t)) (Set.Ici 0) t) → ‖z 0‖ < δr →
        ∀ t ≥ 0, z t ∈ Metric.ball 0 r1 ∧
          P.weightedNorm (z t) ≤ Real.exp (-c * t) * P.weightedNorm (z 0) :=
    fun {r1} hr1 hr1_le ↦ by
      let δr := Real.sqrt (hP'.isHermitian.minEigenvalue / hP'.isHermitian.maxEigenvalue) * (r1 / 2)
      refine ⟨mul_pos (Real.sqrt_pos.mpr (div_pos hmP hMP)) (half_pos hr1), fun z hz hz0 ↦ ?_⟩
      let w : ℝ → EuclideanSpace ℝ (Fin (2 + (1 + 1))) := fun t ↦ e (z t)
      have hw_der : ∀ t ≥ 0, HasDerivWithinAt w (F' (w t)) (Set.Ici 0) t := fun t ht ↦
        (e.hasFDerivAt.comp_hasDerivWithinAt t (hz t ht)).congr_deriv (by simp [F', F, w])
      let R_rad := Real.sqrt hP'.isHermitian.minEigenvalue * (r1 / 2)
      have hw0_sq : Matrix.weightedNorm P' (w 0) ^ 2 < R_rad ^ 2 := by
        have hn0 : ‖w 0‖ < δr := by simpa only [w, e.norm_map] using hz0
        have hhi : Matrix.weightedNorm P' (w 0) ^ 2 ≤
            hP'.isHermitian.maxEigenvalue * ‖w 0‖ ^ 2 := by
          rw [Matrix.weightedNorm_sq_of_posSemidef hP'.posSemidef]
          simpa only [RCLike.re_to_real] using
            hP'.isHermitian.re_inner_le_maxEigenvalue_mul_norm_sq _
        refine hhi.trans_lt ((mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hn0 (norm_nonneg _)
          (by norm_num)) hMP).trans_eq ?_)
        dsimp only [δr, R_rad]; rw [mul_pow, mul_pow,
          Real.sq_sqrt (div_nonneg hmP.le hMP.le), Real.sq_sqrt hmP.le]; field_simp [hMP.ne']
      let φ : ℝ → ℝ := fun s ↦ Matrix.weightedNorm P' (w s) ^ 2
      have hφ_cont : ContinuousOn φ (Set.Ici 0) := by
        rw [show φ = fun s ↦ ⟪w s, (Matrix.toEuclideanCLM (𝕜 := ℝ) P') (w s)⟫ from
          funext fun s ↦ by dsimp [φ]; rw [Matrix.weightedNorm_sq_of_posSemidef hP'.posSemidef,
            Matrix.toEuclideanCLM_apply]]
        exact fun s hs ↦ (Continuous.inner continuous_id (Matrix.toEuclideanCLM (𝕜 := ℝ)
          P').continuous).continuousAt.comp_continuousWithinAt (hw_der s hs).continuousWithinAt
      have hball_of_φ : ∀ s, φ s ≤ R_rad ^ 2 → w s ∈ Metric.ball 0 r1 := fun s hle ↦ by
        have hlo : hP'.isHermitian.minEigenvalue * ‖w s‖ ^ 2 ≤ φ s := by
          dsimp only [φ]; rw [Matrix.weightedNorm_sq_of_posSemidef hP'.posSemidef]
          simpa only [RCLike.re_to_real] using
            hP'.isHermitian.minEigenvalue_mul_norm_sq_le_re_inner _
        have hn : ‖w s‖ ≤ r1 / 2 := (sq_le_sq₀ (norm_nonneg _) (half_pos hr1).le).mp
          (le_of_mul_le_mul_left (hlo.trans (hle.trans_eq (by dsimp only [R_rad]; rw [mul_pow,
            Real.sq_sqrt hmP.le]))) hmP)
        rw [Metric.mem_ball, dist_eq_norm, sub_zero]; linarith
      have hw_in_ball1 : ∀ t ≥ 0, w t ∈ Metric.ball 0 r1 := fun t ht ↦ hball_of_φ t
        ((ODE.antitoneOn_of_hasDerivWithinAt_nonpos_below_barrier hφ_cont (fun s hs ↦ by
          have hd := hasDerivWithinAt_weightedNorm_sq hP'.posSemidef
            ((hw_der s hs).mono (Set.Ici_subset_Ici.mpr hs))
          exact hd) hw0_sq fun s _ hle ↦ by
          have hball_r0 : w s ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (2 + (1 + 1)))) r₀ :=
            Metric.ball_subset_ball hr1_le (hball_of_φ s hle)
          have hin := inner_sub_le_of_logNorm_ball hP' c hF'_cd (fun x hx ↦ by
            rw [hF'_jac x hx]; exact hlog_S') (Metric.mem_ball_self hr₀_pos) hball_r0
          rw [sub_zero, hF'0, sub_zero] at hin
          linarith [mul_nonneg hc_pos.le (sq_nonneg (Matrix.weightedNorm P' (w s)))]).1 t ht).le
      have hw_in_ball0 : ∀ t ≥ 0, w t ∈ Metric.ball 0 r₀ := fun t ht ↦
        Metric.ball_subset_ball hr1_le (hw_in_ball1 t ht)
      have hexp := weightedNorm_sub_le_exp_of_contracting hcontr hw_in_ball0
        (fun _ _ ↦ Metric.mem_ball_self hr₀_pos) hw_der (fun s _ ↦ by
          rw [hF'0]; exact hasDerivWithinAt_const s _ _)
      intro t ht
      have hbt : z t ∈ Metric.ball 0 r1 := by
        simpa only [Metric.mem_ball, dist_eq_norm, sub_zero, w, e.norm_map] using hw_in_ball1 t ht
      have hexp' := hexp t ht
      simpa only [sub_zero, w, hwn_eq] using And.intro hbt hexp'
  refine ⟨P, c, r₀, δ, hP_pd, hc_pos, hr₀_pos, hδ_pos, hcontr, fun ε hε ↦ ?_,
    fun z hz hz0 t ht ↦ ?_⟩
  · obtain ⟨hδ1, hbd1⟩ := hrad_decay (lt_min hε hr₀_pos) (min_le_right ε r₀)
    refine ⟨_, hδ1, fun z hz hz0 t ht ↦ ?_⟩
    have hm := (hbd1 z hz hz0 t ht).1
    rw [Metric.mem_ball, dist_eq_norm, sub_zero] at hm
    exact hm.trans_le (min_le_left ε r₀)
  · obtain ⟨_, hbd0⟩ := hrad_decay hr₀_pos le_rfl
    have h1 := hbd0 z hz hz0 t ht
    refine ⟨h1.1, h1.2, ?_⟩
    have hnorm_le : ∀ s ≥ 0, ‖z s‖ ≤
        (Real.sqrt hP'.isHermitian.minEigenvalue)⁻¹ * P.weightedNorm (z 0) *
          Real.exp (-c * s) := fun s hs ↦ by
      have hlo : Real.sqrt hP'.isHermitian.minEigenvalue * ‖z s‖ ≤ P.weightedNorm (z s) := by
        have hsq : (Real.sqrt hP'.isHermitian.minEigenvalue * ‖z s‖) ^ 2 ≤
            P.weightedNorm (z s) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hmP.le, ← hwn_eq (z s),
            Matrix.weightedNorm_sq_of_posSemidef hP'.posSemidef]
          simpa only [RCLike.re_to_real, e.norm_map] using
            hP'.isHermitian.minEigenvalue_mul_norm_sq_le_re_inner (e (z s))
        exact (abs_le_of_sq_le_sq' hsq (Matrix.weightedNorm_nonneg P (z s))).2
      have hex := (hbd0 z hz hz0 s hs).2
      exact ((le_inv_mul_iff₀ (Real.sqrt_pos.mpr hmP)).mpr hlo).trans
        ((mul_le_mul_of_nonneg_left hex
          (inv_nonneg.mpr (Real.sqrt_nonneg hP'.isHermitian.minEigenvalue))).trans_eq (by ring))
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (eventually_ge_atTop (0 : ℝ) |>.mono fun s hs ↦ hnorm_le s hs) ?_)
    have hexp0 : Tendsto (fun s : ℝ ↦ Real.exp (-c * s)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hc_pos))
    simpa only [mul_zero] using
      hexp0.const_mul ((Real.sqrt hP'.isHermitian.minEigenvalue)⁻¹ * P.weightedNorm (z 0))

/-- **Comparison Lemma (Lemma 3.2)**:
there exists a nonconvex quadratic program whose unique KKT point `z⋆ = 0` is unstable
(diverging from arbitrarily small neighborhoods) for every Aug-PDGD parameter choice, while SPPID
with `kPeq > (-w₂) / a²` is locally exponentially stable. -/
theorem lem_comparison :
    ∃ (n p m : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
      (A : Matrix (Fin p) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin p))
      (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
      (zStar : SPPIDState n p m),
      ¬ ConvexOn ℝ Set.univ f ∧
      (∀ z, z ∈ kktStateSet f (affineEqMap A b) g ↔ z = zStar) ∧
      (∀ {kIeq kPin kIin : ℝ}, 0 < kIeq → 0 < kPin → 0 < kIin → ∀ δ > 0,
        ∃ z : ℝ → SPPIDState n p m, ‖z 0 - zStar‖ < δ ∧
          (∀ t ≥ 0, HasDerivWithinAt z
            (sppidField f (affineEqMap A b) g 0 kIeq 0 kPin kIin (z t)) (Set.Ici 0) t) ∧
          Tendsto (fun t ↦ ‖z t‖) atTop atTop) ∧
      ∃ kPeq₀ : ℝ, 0 ≤ kPeq₀ ∧ ∀ {kPeq kIeq kDeq kPin kIin : ℝ},
        kPeq₀ < kPeq → 0 < kIeq → 0 ≤ kDeq → 0 < kPin → 0 < kIin →
        ∃ (P : Matrix (Fin n ⊕ (Fin p ⊕ Fin m)) (Fin n ⊕ (Fin p ⊕ Fin m)) ℝ) (c r₀ δ : ℝ),
          P.PosDef ∧ 0 < c ∧ 0 < r₀ ∧ 0 < δ ∧
          (∀ z : ℝ → SPPIDState n p m,
            (∀ t ≥ 0, HasDerivWithinAt z
              (sppidField f (affineEqMap A b) g kPeq kIeq kDeq kPin kIin (z t)) (Set.Ici 0) t) →
            ‖z 0 - zStar‖ < δ → ∀ t ≥ 0,
              z t ∈ Metric.ball zStar r₀ ∧
              P.weightedNorm (z t - zStar) ≤ Real.exp (-c * t) * P.weightedNorm (z 0 - zStar) ∧
              Tendsto z atTop (𝓝 zStar)) := by
  refine ⟨2, 1, 1, compQP_f 1 (-1), compQP_A 1, 0, compQP_g 1, 0,
    compQP_nonconvex 1 (by norm_num), compQP_unique_kkt one_pos (-1) one_ne_zero one_pos,
    fun {kIeq kPin kIin} hkIeq hkPin _ δ hδ ↦ by
      simpa using comparison_aug_pdgd_unstable 1 (by norm_num) one_ne_zero one_pos hkIeq hkPin δ hδ,
    1, zero_le_one, fun {kPeq kIeq kDeq kPin kIin} hkPeq hkIeq hkDeq hkPin hkIin ↦ ?_⟩
  obtain ⟨P, c, r₀, δ, hP, hc, hr₀, hδ, _, _, hstab⟩ :=
    comparison_sppid_locally_exp_stable (w₁ := 1) (w₂ := -1) (a := 1) (d := 1) one_pos
      (by norm_num) one_ne_zero one_pos (by simpa using hkPeq) hkIeq hkDeq hkPin hkIin
  exact ⟨P, c, r₀, δ, hP, hc, hr₀, hδ, fun z hz hz0 t ht ↦ by
    obtain ⟨hb, hex, hlim⟩ := hstab z hz (by simpa using hz0) t ht
    exact ⟨by simpa using hb, by simpa using hex, hlim⟩⟩

end AugPDGDvsSPPID

/-! ### 3. Concrete Joint Witness for `lin_exp_eq_ineq` (`n = 3, p = 1, m = 2`) -/

section ConcreteWitness

private lemma hasGradientAt_witnessFin3 (x : EuclideanSpace ℝ (Fin 3)) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin 3) ↦
        (1 / 2 : ℝ) * ((y 0 - 1) ^ 2 + y 1 ^ 2 + y 2 ^ 2))
      (WithLp.toLp 2 ![x 0 - 1, x 1, x 2]) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let p₀ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)
  let p₁ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)
  let p₂ := EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)
  exact (((((p₀.hasFDerivAt (x := x).sub_const 1).pow 2).add
    ((p₁.hasFDerivAt (x := x)).pow 2)).add
    ((p₂.hasFDerivAt (x := x)).pow 2)).const_mul (1 / 2 : ℝ)).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ by
      simp [p₀, p₁, p₂, PiLp.inner_apply, Fin.sum_univ_three]; ring)

/-- **Joint non-vacuity witness (`n = 3, p = 1, m = 2`)** satisfying all hypotheses of
`lin_exp_eq_ineq`, with 1 equality constraint `x₀ + x₁ = 2`, 1 active inequality `x₀ - 1 ≤ 0`,
1 inactive inequality `x₂ - 2 ≤ 0`, nontrivial 1D `criticalCone`, and non-diagonal Riemannian
metric `M 0 1 ≠ 0` at `kDeq = 1`. -/
theorem lin_exp_eq_ineq_witness_fin3 :
    let f : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦
      (1 / 2 : ℝ) * ((x 0 - 1) ^ 2 + x 1 ^ 2 + x 2 ^ 2)
    let A : Matrix (Fin 1) (Fin 3) ℝ := Matrix.of ![![1, 1, 0]]
    let b : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![2]
    let g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ WithLp.toLp 2 ![x 0 - 1, x 2 - 2]
    let xStar : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 1, 0]
    let νStar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![-1]
    let ξStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let e₂ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 1]
    let e := sppidStateFinEquiv 3 1 2
    let idxE := equivSPPIDIdx 3 1 2
    Assumption1 f g A b ∧ ContDiffAt ℝ 2 f xStar ∧
      (∀ j, ContDiffAt ℝ 2 (fun y ↦ g y j) xStar) ∧
      IsKKT f (affineEqMap A b) g xStar νStar ξStar ∧
      HasStrictComplementarity g xStar ξStar ∧
      HasLICQ (affineEqMap A b) g xStar ∧
      HasSOSC f (affineEqMap A b) g xStar νStar ξStar ∧
      (0 : Fin 2) ∈ activeSet g xStar ∧ (1 : Fin 2) ∉ activeSet g xStar ∧
      e₂ ∈ criticalCone (affineEqMap A b) g xStar ξStar ∧ e₂ ≠ 0 ∧
      sppidMetricMatrix (affineEqMap A b) 1 xStar 0 1 ≠ 0 ∧
      ∃ (PLoc : Matrix (Fin 3 ⊕ (Fin 1 ⊕ Fin 2)) (Fin 3 ⊕ (Fin 1 ⊕ Fin 2)) ℝ) (c r₀ δ : ℝ),
        PLoc.PosDef ∧ 0 < c ∧ 0 < r₀ ∧ 0 < δ ∧
        IsStronglyInfContractingOn (PLoc.reindex idxE idxE) (c / 2)
          (Metric.ball (e (sppidPack xStar νStar ξStar)) r₀)
          (fun _ w ↦ e (sppidField f (affineEqMap A b) g 1 1 1 1 1 (e.symm w))) := by
  intro f A b g xStar νStar ξStar e₂ e idxE
  let p₀ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)
  let p₁ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)
  let p₂ := EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)
  have hf_sc : IsStronglyConvex 1 f := by
    rw [isStronglyConvex_iff_convex_sub]; refine ⟨one_pos, ?_⟩
    rw [show (fun x : EuclideanSpace ℝ (Fin 3) ↦ f x - 1 / 2 * ‖x‖ ^ 2) =
        fun x ↦ -x 0 + 1 / 2 by
      funext x; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp [f, Real.norm_eq_abs, sq_abs]; ring]
    rw [show (fun x : EuclideanSpace ℝ (Fin 3) ↦ -x 0 + 1 / 2) =
        fun x ↦ ((-1 : ℝ) • p₀.toLinearMap) x + 1 / 2 from funext fun x ↦ by simp [p₀]]
    exact (((-1 : ℝ) • p₀.toLinearMap).convexOn convex_univ).add_const (1 / 2 : ℝ)
  have hf_cd : ContDiff ℝ 2 f :=
    contDiff_const.mul ((((p₀.contDiff.sub contDiff_const).pow 2).add
      (p₁.contDiff.pow 2)).add (p₂.contDiff.pow 2))
  have hg_cd : ContDiff ℝ 2 g := by
    rw [show g = fun x ↦ (x 0 - 1) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        (x 2 - 2) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) from funext fun x ↦ by
      ext j; fin_cases j <;> simp [g, EuclideanSpace.single]]
    exact ((p₀.contDiff.sub contDiff_const).smul contDiff_const).add
      ((p₂.contDiff.sub contDiff_const).smul contDiff_const)
  have hg_conv : ∀ j, ConvexOn ℝ Set.univ (fun x ↦ g x j) := fun j ↦ by
    fin_cases j
    · change ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin 3) ↦ p₀ x + (-1 : ℝ))
      exact (p₀.toLinearMap.convexOn convex_univ).add_const _
    · change ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin 3) ↦ p₂ x + (-2 : ℝ))
      exact (p₂.toLinearMap.convexOn convex_univ).add_const _
  have hass : Assumption1 f g A b := assumption1_iff.mpr
    ⟨hf_sc.convexOn, hf_cd.of_le (by norm_num), hg_conv, hg_cd.of_le (by norm_num),
      WithLp.toLp 2 ![0, 2, 0],
      by ext i; fin_cases i; simp [A, b, Matrix.toEuclideanLin, Matrix.toLpLin_apply],
      fun j ↦ by fin_cases j <;> norm_num [g]⟩
  have hgrad_f := fun x ↦ (hasGradientAt_witnessFin3 x).gradient
  have hgrad_g0 : ∀ x, gradient (fun y ↦ g y 0) x = WithLp.toLp 2 ![1, 0, 0] := fun x ↦
    (hasGradientAt_iff_hasFDerivAt.mpr
      ((p₀.hasFDerivAt (x := x).sub_const 1).congr_fderiv (ContinuousLinearMap.ext fun v ↦ by
        change v 0 = ⟪WithLp.toLp 2 ![1, 0, 0], v⟫
        simp [PiLp.inner_apply, Fin.sum_univ_three]))).gradient
  have hgrad_g1 : ∀ x, gradient (fun y ↦ g y 1) x = WithLp.toLp 2 ![0, 0, 1] := fun x ↦
    (hasGradientAt_iff_hasFDerivAt.mpr
      ((p₂.hasFDerivAt (x := x).sub_const 2).congr_fderiv (ContinuousLinearMap.ext fun v ↦ by
        change v 2 = ⟪WithLp.toLp 2 ![0, 0, 1], v⟫
        simp [PiLp.inner_apply, Fin.sum_univ_three]))).gradient
  have hkkt : IsKKT f (affineEqMap A b) g xStar νStar ξStar := by
    rw [isKKT_iff, jacobianMatrix_affineEqMap]
    refine ⟨?_, by ext i; fin_cases i; simp [A, b, xStar, Matrix.toEuclideanLin,
        Matrix.toLpLin_apply]; norm_num,
      fun j ↦ by fin_cases j <;> norm_num [g, xStar],
      fun j ↦ by fin_cases j <;> norm_num [ξStar],
      fun j ↦ by fin_cases j <;> norm_num [g, xStar, ξStar]⟩
    ext i
    rw [PiLp.add_apply, PiLp.add_apply, hgrad_f, jacobianMatrix_transpose_toEuclideanLin_eq_sum,
      Fin.sum_univ_two, hgrad_g0, hgrad_g1]
    fin_cases i <;>
      simp [A, xStar, νStar, ξStar, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  have hact0 : (0 : Fin 2) ∈ activeSet g xStar := by rw [mem_activeSet_iff]; norm_num [g, xStar]
  have hnact1 : (1 : Fin 2) ∉ activeSet g xStar := by rw [mem_activeSet_iff]; norm_num [g, xStar]
  have hsc : HasStrictComplementarity g xStar ξStar := fun j hj ↦ by
    fin_cases j
    · norm_num [ξStar]
    · exact False.elim (hnact1 hj)
  have hlicq : HasLICQ (affineEqMap A b) g xStar := by
    rw [hasLICQ_iff_forall_sum_eq_zero]; intro lam mu hsupp hsum
    have hmu1 : mu 1 = 0 := hsupp 1 hnact1
    have hgh : gradient (fun y ↦ affineEqMap A b y 0) xStar = WithLp.toLp 2 ![1, 1, 0] := by
      ext i; rw [← jacobianMatrix_apply, jacobianMatrix_affineEqMap]; fin_cases i <;> rfl
    rw [Fin.sum_univ_one, Fin.sum_univ_two, hgh, hgrad_g0, hgrad_g1, hmu1, zero_smul,
      add_zero] at hsum
    have hc0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hsum
    have hc1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hsum
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_one, mul_zero, add_zero, PiLp.zero_apply] at hc0 hc1
    have hlam0 : lam 0 = 0 := hc1
    have hmu0 : mu 0 = 0 := by linarith
    exact ⟨funext fun i ↦ by fin_cases i; exact hlam0,
      funext fun j ↦ by fin_cases j <;> assumption⟩
  have hH_f : Optimization.hessianMatrix f xStar = 1 := by
    have hfd : HasFDerivAt (gradient f)
        (1 : Matrix (Fin 3) (Fin 3) ℝ).toEuclideanLin.toContinuousLinearMap xStar := by
      have hg_eq : gradient f = fun x : EuclideanSpace ℝ (Fin 3) ↦
          (x 0 - 1) • EuclideanSpace.single (0 : Fin 3) 1 +
          x 1 • EuclideanSpace.single (1 : Fin 3) 1 +
          x 2 • EuclideanSpace.single (2 : Fin 3) 1 := by
        ext x i; rw [hgrad_f]; fin_cases i <;> simp [EuclideanSpace.single]
      rw [hg_eq]
      exact ((((p₀.hasFDerivAt (x := xStar).sub_const 1).smul_const _).add
        ((p₁.hasFDerivAt (x := xStar)).smul_const _)).add
        ((p₂.hasFDerivAt (x := xStar)).smul_const _)).congr_fderiv
        (ContinuousLinearMap.ext fun v ↦ by
          ext i; fin_cases i <;>
            simp [p₀, p₁, p₂, Matrix.toEuclideanLin, Matrix.toLpLin_one, EuclideanSpace.single])
    refine Matrix.toEuclideanLin.injective (LinearMap.ext fun v ↦ ?_)
    rw [hessianMatrix_toEuclideanLin_apply (hf_cd.contDiffAt.of_le le_rfl) v, hfd.fderiv]; rfl
  have hH_g0 : Optimization.hessianMatrix (fun y ↦ g y 0) xStar = 0 := by
    have hfd : HasFDerivAt (gradient fun y ↦ g y 0)
        (0 : Matrix (Fin 3) (Fin 3) ℝ).toEuclideanLin.toContinuousLinearMap xStar := by
      rw [show (gradient fun y ↦ g y 0) = fun _ ↦ WithLp.toLp 2 ![1, 0, 0] from funext hgrad_g0]
      simpa using hasFDerivAt_const (WithLp.toLp 2 ![1, 0, 0]) xStar
    have hg0_cd : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin 3) ↦ g y 0) xStar :=
      (p₀.contDiff.sub contDiff_const).contDiffAt
    refine Matrix.toEuclideanLin.injective (LinearMap.ext fun v ↦ ?_)
    rw [hessianMatrix_toEuclideanLin_apply hg0_cd v, hfd.fderiv]; rfl
  have hH_g1 : Optimization.hessianMatrix (fun y ↦ g y 1) xStar = 0 := by
    have hfd : HasFDerivAt (gradient fun y ↦ g y 1)
        (0 : Matrix (Fin 3) (Fin 3) ℝ).toEuclideanLin.toContinuousLinearMap xStar := by
      rw [show (gradient fun y ↦ g y 1) = fun _ ↦ WithLp.toLp 2 ![0, 0, 1] from funext hgrad_g1]
      simpa using hasFDerivAt_const (WithLp.toLp 2 ![0, 0, 1]) xStar
    have hg1_cd : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin 3) ↦ g y 1) xStar :=
      (p₂.contDiff.sub contDiff_const).contDiffAt
    refine Matrix.toEuclideanLin.injective (LinearMap.ext fun v ↦ ?_)
    rw [hessianMatrix_toEuclideanLin_apply hg1_cd v, hfd.fderiv]; rfl
  have hsosc : HasSOSC f (affineEqMap A b) g xStar νStar ξStar := by
    have hh0 : Optimization.hessianMatrix (fun y ↦ affineEqMap A b y 0) xStar = 0 := by
      have hgh : gradient (fun y ↦ affineEqMap A b y 0) = fun _ ↦ WithLp.toLp 2 ![1, 1, 0] := by
        ext y i
        rw [← jacobianMatrix_apply (φ := affineEqMap A b), jacobianMatrix_affineEqMap]
        fin_cases i <;> rfl
      have hfd : HasFDerivAt (gradient fun y ↦ affineEqMap A b y 0)
          (0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) xStar := by
        rw [hgh]; exact hasFDerivAt_const _ xStar
      have hcd0 : ContDiffAt ℝ 2 (fun y ↦ affineEqMap A b y 0) xStar :=
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.contDiffAt.comp xStar
          (contDiff_affineEqMap A b).contDiffAt
      refine Matrix.toEuclideanLin.injective (LinearMap.ext fun v ↦ ?_)
      rw [hessianMatrix_toEuclideanLin_apply hcd0 v, hfd.fderiv]; simp
    rw [hasSOSC_iff]; intro d _ hd_ne
    rw [lagrangianHessian_def, Fin.sum_univ_one, hh0, Fin.sum_univ_two]
    simp only [hH_g0, hH_g1, smul_zero, add_zero, hH_f]
    simpa [Matrix.toEuclideanLin, Matrix.toLpLin_one, real_inner_self_eq_norm_sq] using
      sq_pos_of_pos (norm_pos_iff.mpr hd_ne)
  have he2_cone : e₂ ∈ criticalCone (affineEqMap A b) g xStar ξStar := by
    rw [mem_criticalCone_iff]; refine ⟨fun j hj h0 ↦ ?_, fun j hj _ ↦ ?_, ?_⟩
    · fin_cases j <;> [norm_num [ξStar] at h0; exact False.elim (hnact1 hj)]
    · fin_cases j
      · change ⟪gradient (fun y ↦ g y 0) xStar, e₂⟫ = 0
        rw [hgrad_g0]; simp [e₂, PiLp.inner_apply, Fin.sum_univ_three]
      · exact False.elim (hnact1 hj)
    · rw [jacobianMatrix_affineEqMap]; ext i; fin_cases i
      simp [A, e₂, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  have he2_ne : e₂ ≠ 0 := fun h0 ↦ by
    have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) h0; norm_num [e₂] at hc
  have hM01 : sppidMetricMatrix (affineEqMap A b) 1 xStar 0 1 ≠ 0 := by
    rw [sppidMetricMatrix_affineEqMap]; simp [A, Matrix.mul_apply]
  have hg2 : ∀ j, ContDiffAt ℝ 2 (fun y ↦ g y j) xStar := fun j ↦
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffAt.comp xStar hg_cd.contDiffAt
  obtain ⟨_, _, _, PLoc, c, r₀, δ, hPLoc, hc, hr₀, hδ, hcontr, _⟩ :=
    lin_exp_eq_ineq hass hf_cd.contDiffAt hg2 hkkt hsc hlicq hsosc
      one_pos one_pos zero_le_one one_pos one_pos
  exact ⟨hass, hf_cd.contDiffAt, hg2, hkkt, hsc, hlicq, hsosc, hact0, hnact1, he2_cone, he2_ne,
    hM01, PLoc, c, r₀, δ, hPLoc, hc, hr₀, hδ, hcontr⟩

end ConcreteWitness

end

end Papers.arxiv_2609_31086
