module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jack J. Mayo, "Minimax-Optimal Small-Loss
   Bounds for Online Linear Optimisation on $\ell_p$ Balls", arXiv:2610.36097 (v1),
   https://arxiv.org/abs/2610.36097. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2610_36097.RadialRegulariser
public import Papers.arxiv_2610_36097.SupportCurvature

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Quadratic Regulariser Bounds, Hessian Curvature Reduction, and Uniform Stability

Formalization of `isBoundedRegulariser_regF2`, `lem:quad-reduction`, `lem:dual-convexity`,
and the uniform `(2, tildeKappa p)` stability bound of `arXiv:2610.36097v1`
(`olo_paper_quadratic_proof.tex`), under standard Lean axioms only.
-/

public section

noncomputable section

open Filter Finset Matrix Set Topology
open scoped BigOperators ENNReal NNReal InnerProductSpace Gradient

namespace Papers.arxiv_2610_36097

/-! ### 1. Bounded Regulariser Properties of `regF2` and Potential Equivalence -/

section BoundedF2

private lemma isGammaZero_regF1_sub {d : ℕ} {p : ℝ} (hp : 1 ≤ p) :
    VariationalAnalysis.IsGammaZero (regF1 (d := d) p) :=
  isGammaZero_regF1 hp

/-- For `1 ≤ p`, `regF2 p` belongs to `Γ₀`. -/
theorem isGammaZero_regF2 {d : ℕ} {p : ℝ} (hp : 1 ≤ p) :
    VariationalAnalysis.IsGammaZero (regF2 (d := d) p) := by
  rw [show regF2 (d := d) p = VariationalAnalysis.quadAugment (regF1 p) 1 from
    funext fun x ↦ regF2_apply p x]
  exact VariationalAnalysis.isGammaZero_quadAugment (isGammaZero_regF1_sub hp) zero_le_one

/-- Scaled regulariser identity `(β : EReal) * regF2 p x = regBQ p β β x` for `0 < β`. -/
theorem smul_regF2_eq_regBQ {d : ℕ} (p : ℝ) {β : ℝ} (hβ : 0 < β)
    (x : EuclideanSpace ℝ (Fin d)) :
    (β : EReal) * regF2 p x = regBQ p β β x := by
  rw [regF2_apply, regBQ_apply, VariationalAnalysis.quadAugment_apply,
    VariationalAnalysis.quadAugment_apply]
  by_cases htop : regF1 p x = ⊤
  · rw [htop, EReal.top_add_coe, EReal.coe_mul_top_of_pos hβ, EReal.top_add_coe]
  · have hnn : (0 : EReal) ≤ regF1 p x := by
      rw [regF1_apply]; split_ifs
      · exact EReal.coe_nonneg.2 (radialProfile_nonneg (primalNorm_nonneg p x))
      · exact le_top
    have hbot : regF1 p x ≠ ⊥ := ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero hnn)
    rw [← EReal.coe_toReal htop hbot]
    simp only [← EReal.coe_add, ← EReal.coe_mul, EReal.coe_eq_coe_iff]
    ring

/-- Function-level equivalence `potential (regF2 p) β = potBQ p β β` for `0 < β`. -/
theorem potential_regF2 {d : ℕ} (p : ℝ) {β : ℝ} (hβ : 0 < β) :
    potential (d := d) (regF2 p) β = potBQ p β β := by
  ext y
  rw [potential_apply, potBQ_apply]
  congr 2
  exact funext fun x ↦ smul_regF2_eq_regBQ p hβ x

/-- Part of `lem:quad-reduction`: for `2 ≤ p`, `regF2 p` is a bounded regulariser on `lpBall d p`
with cap `capF2 d p = 1 + d ^ (1 - 2 / p) / 2`. -/
theorem isBoundedRegulariser_regF2 {d : ℕ} {p : ℝ} (hp : 2 ≤ p) :
    IsBoundedRegulariser (lpBall d p) (capF2 d p) (regF2 p) := by
  have hp1 : 1 < p := by linarith
  have hp0 : 0 < p := zero_lt_one.trans hp1
  rw [isBoundedRegulariser_def]
  refine ⟨fun x ↦ ?_, isGammaZero_regF2 hp1.le, fun x ↦ ?_, ?_, fun x hx ↦ ?_, fun β hβ ↦ ?_⟩
  · rw [regF2_apply, VariationalAnalysis.quadAugment_apply]
    refine add_nonneg ?_ (EReal.coe_nonneg.2 (by positivity))
    rw [regF1_apply]; split_ifs
    · exact EReal.coe_nonneg.2 (radialProfile_nonneg (primalNorm_nonneg p x))
    · exact le_top
  · rw [regF2_apply, VariationalAnalysis.quadAugment_ne_top_iff, regF1_apply, mem_lpBall_iff]
    split_ifs with h <;> simp [h]
  · simp [regF2_apply, VariationalAnalysis.quadAugment_apply, regF1_apply, primalNorm_zero hp0.ne']
  · have hxn := mem_lpBall_iff.1 hx
    have hx2 : ‖x‖ ^ 2 ≤ (d : ℝ) ^ (1 - 2 / p) := by
      have hn := (norm_le_dim_mul_primalNorm hp x).trans
        (mul_le_of_le_one_right (by positivity) hxn)
      calc ‖x‖ ^ 2 ≤ ((d : ℝ) ^ (1 / 2 - 1 / p)) ^ 2 := pow_le_pow_left₀ (norm_nonneg x) hn 2
        _ = (d : ℝ) ^ (1 - 2 / p) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg d)]; ring_nf
    rw [regF2_apply, VariationalAnalysis.quadAugment_apply, regF1_apply, capF2_apply]
    simp only [hxn, ↓reduceIte, ← EReal.coe_add, EReal.coe_le_coe_iff]
    nlinarith [radialProfile_le_one (primalNorm_nonneg p x)]
  · rw [potential_regF2 p hβ]
    exact differentiable_potBQ hp1 hβ hβ.le

end BoundedF2

/-! ### 2. Primal Gradient, Hessian of `F_2`, and Positive Definiteness -/

section PrimalHessian

/-- Gradient `∇‖x‖_p` for the primal `ℓ_p` norm on `EuclideanSpace ℝ (Fin d)`. -/
def primalNormGrad {d : ℕ} (p : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (Convex.lpVecNormGrad p x.ofLp)

/-- Pointwise unfolding of `primalNormGrad`. -/
theorem primalNormGrad_apply {d : ℕ} (p : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    primalNormGrad p x = WithLp.toLp 2 (Convex.lpVecNormGrad p x.ofLp) := by rfl

/-- At `x = 0`, `primalNormGrad p 0 = 0`. -/
@[simp] theorem primalNormGrad_zero {d : ℕ} (p : ℝ) :
    primalNormGrad (d := d) p 0 = 0 := by
  ext i; simp [primalNormGrad_apply, Convex.lpVecNormGrad_zero]

/-- Fréchet derivative of `primalNorm p` away from `0` for `1 < p`. -/
theorem hasFDerivAt_primalNorm {d : ℕ} {p : ℝ} (hp : 1 < p)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    HasFDerivAt (primalNorm p) (innerSL ℝ (primalNormGrad p x)) x := by
  have hof : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ z.ofLp)
      ((WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toLinearMap.toContinuousLinearMap) x :=
    (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toLinearMap.toContinuousLinearMap.hasFDerivAt
  have h := (Convex.hasFDerivAt_lpVecNorm hp (v := x.ofLp)
    (fun h0 ↦ hx (WithLp.ofLp_injective 2 h0))).comp x hof
  rw [primalNorm_def]
  refine h.congr_fderiv ?_
  ext w
  simp [PiLp.inner_apply, primalNormGrad_apply, mul_comm]

/-- Gradient `HasGradientAt (primalNorm p) (primalNormGrad p x) x` for `x ≠ 0` and `1 < p`. -/
theorem hasGradientAt_primalNorm {d : ℕ} {p : ℝ} (hp : 1 < p)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    HasGradientAt (primalNorm p) (primalNormGrad p x) x :=
  hasGradientAt_iff_hasFDerivAt.2 (hasFDerivAt_primalNorm hp hx)

/-- Dual support value `supportFun p (primalNormGrad p x) = 1` for `x ≠ 0` and `1 < p`. -/
theorem supportFun_primalNormGrad_eq_one {d : ℕ} {p : ℝ} (hp : 1 < p)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    supportFun p (primalNormGrad p x) = 1 := by
  rw [supportFun_apply, primalNormGrad_apply, WithLp.ofLp_toLp]
  exact Convex.lpVecNorm_lpVecNormGrad_eq_one (dualExp_holderConjugate hp)
    (fun h0 ↦ hx (WithLp.ofLp_injective 2 h0))

/-- Euler identity `⟪primalNormGrad p x, x⟫ = primalNorm p x` for `0 < p`. -/
theorem inner_primalNormGrad_self {d : ℕ} {p : ℝ} (hp : 0 < p)
    (x : EuclideanSpace ℝ (Fin d)) :
    ⟪primalNormGrad p x, x⟫_ℝ = primalNorm p x := by
  simp only [primalNormGrad_apply, primalNorm_apply, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial]
  simpa only [mul_comm] using Convex.inner_lpVecNormGrad_self hp x.ofLp

/-- Explicit gradient `∇F_2(x) = -log(1 - ‖x‖_p) ∇‖x‖_p + x` on `interior (lpBall d p)`. -/
def gradF2 {d : ℕ} (p : ℝ) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (-Real.log (1 - primalNorm p x)) • primalNormGrad p x + x

/-- Pointwise unfolding of `gradF2`. -/
theorem gradF2_apply {d : ℕ} (p : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    gradF2 p x = (-Real.log (1 - primalNorm p x)) • primalNormGrad p x + x := by rfl

/-- At `x = 0`, `gradF2 p 0 = 0`. -/
@[simp] theorem gradF2_zero {d : ℕ} (p : ℝ) : gradF2 (d := d) p 0 = 0 := by
  simp [gradF2_apply]

/-- Normalized curvature diagonal `Π_i(x) = |x_i / ‖x‖_p| ^ (p - 2)`. -/
def hessianDiagPi {d : ℕ} (p : ℝ) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) : ℝ :=
  |x.ofLp i / primalNorm p x| ^ (p - 2)

/-- Pointwise unfolding of `hessianDiagPi`. -/
theorem hessianDiagPi_apply {d : ℕ} (p : ℝ) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    hessianDiagPi p x i = |x.ofLp i / primalNorm p x| ^ (p - 2) := by rfl

/-- Boundary logarithmic weight `b(x) = (p - 1) * log(1 / (1 - ‖x‖_p)) / ‖x‖_p`. -/
def hessianWeightB {d : ℕ} (p : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (p - 1) * Real.log (1 / (1 - primalNorm p x)) / primalNorm p x

/-- Pointwise unfolding of `hessianWeightB`. -/
theorem hessianWeightB_apply {d : ℕ} (p : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    hessianWeightB p x = (p - 1) * Real.log (1 / (1 - primalNorm p x)) / primalNorm p x := by rfl

/-- Diagonal majorant matrix `J̄(x) = I + b(x) diag(Π(x))`. -/
def quadBarJ {d : ℕ} (p : ℝ) (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  1 + hessianWeightB p x • Matrix.diagonal (hessianDiagPi p x)

/-- Unfolding of `quadBarJ`. -/
theorem quadBarJ_def {d : ℕ} (p : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    quadBarJ p x = 1 + hessianWeightB p x • Matrix.diagonal (hessianDiagPi p x) := by rfl

/-- Exact Hessian `J(x) = ∇²F_2(x) = J̄(x) + ((1 - ‖x‖_p)⁻¹ - b(x)) v vᵀ`. -/
def quadHessianF2 {d : ℕ} (p : ℝ) (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  quadBarJ p x +
    ((1 - primalNorm p x)⁻¹ - hessianWeightB p x) •
      Matrix.vecMulVec (primalNormGrad p x).ofLp (primalNormGrad p x).ofLp

/-- Unfolding of `quadHessianF2`. -/
theorem quadHessianF2_def {d : ℕ} (p : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    quadHessianF2 p x =
      quadBarJ p x +
        ((1 - primalNorm p x)⁻¹ - hessianWeightB p x) •
          Matrix.vecMulVec (primalNormGrad p x).ofLp (primalNormGrad p x).ofLp := by rfl

/-- Continuous linear map version of `quadHessianF2 p x` on `EuclideanSpace ℝ (Fin d)`. -/
def quadHessianCLM {d : ℕ} (p : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w ↦ WithLp.toLp 2 (quadHessianF2 p x *ᵥ w.ofLp)
      map_add' := fun u w ↦ by ext i; simp [Matrix.mulVec_add]
      map_smul' := fun c w ↦ by ext i; simp [Matrix.mulVec_smul] }

/-- Pointwise evaluation of `quadHessianCLM`. -/
@[simp] theorem quadHessianCLM_apply {d : ℕ} (p : ℝ)
    (x w : EuclideanSpace ℝ (Fin d)) :
    quadHessianCLM p x w = WithLp.toLp 2 (quadHessianF2 p x *ᵥ w.ofLp) := by rfl

private lemma mulVec_vecMulVec_eq {d : ℕ} (u w : Fin d → ℝ) (i : Fin d) :
    (Matrix.vecMulVec u u *ᵥ w) i = u i * (u ⬝ᵥ w) := by
  simp [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Finset.mul_sum, mul_assoc]

private lemma primalNorm_pos_and_eta_pos {d : ℕ} {p : ℝ} (hp : 0 < p)
    {x : EuclideanSpace ℝ (Fin d)} (hx0 : x ≠ 0) (hx : x ∈ interior (lpBall d p)) :
    0 < primalNorm p x ∧ primalNorm p x < 1 ∧ 0 < 1 - primalNorm p x := by
  have hρ_pos : 0 < primalNorm p x := by
    rw [primalNorm_apply]
    exact (Convex.lpVecNorm_pos_iff hp x.ofLp).2 fun h ↦ hx0 (WithLp.ofLp_injective 2 h)
  have hρ_lt1 : primalNorm p x < 1 := (mem_interior_lpBall_iff hp).1 hx
  exact ⟨hρ_pos, hρ_lt1, sub_pos.2 hρ_lt1⟩

/-- Nonnegativity of `hessianWeightB p x` for `1 ≤ p`, `x ≠ 0`, `x ∈ interior (lpBall d p)`. -/
theorem hessianWeightB_nonneg {d : ℕ} {p : ℝ} (hp : 1 ≤ p)
    {x : EuclideanSpace ℝ (Fin d)} (hx0 : x ≠ 0) (hx : x ∈ interior (lpBall d p)) :
    0 ≤ hessianWeightB p x := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  obtain ⟨hρ_pos, _, hη_pos⟩ := primalNorm_pos_and_eta_pos hp0 hx0 hx
  have hη_le1 : 1 ≤ 1 / (1 - primalNorm p x) := (one_le_div hη_pos).2 (by linarith)
  rw [hessianWeightB]
  exact div_nonneg (mul_nonneg (sub_nonneg.2 hp) (Real.log_nonneg hη_le1)) hρ_pos.le

/-- Symmetry of `quadHessianF2 p x`. -/
theorem quadHessianF2_isSymm {d : ℕ} (p : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    (quadHessianF2 p x).IsSymm := by
  rw [quadHessianF2, quadBarJ]
  have h1 : (1 : Matrix (Fin d) (Fin d) ℝ).IsSymm := Matrix.isSymm_one
  have h2 : (hessianWeightB p x • Matrix.diagonal (hessianDiagPi p x)).IsSymm :=
    (Matrix.isSymm_diagonal _).smul _
  have h3 : (((1 - primalNorm p x)⁻¹ - hessianWeightB p x) •
      Matrix.vecMulVec (primalNormGrad p x).ofLp (primalNormGrad p x).ofLp).IsSymm := by
    refine Matrix.IsSymm.smul ?_ _
    ext i j; simp [Matrix.vecMulVec_apply, mul_comm]
  exact (h1.add h2).add h3

/-- Rank-one decomposition and coercivity: `‖ζ‖^2 ≤ ζ ⬝ᵥ (J *ᵥ ζ)` and
`η⁻¹ * (v ⬝ᵥ ζ)^2 ≤ ζ ⬝ᵥ (J *ᵥ ζ)` for `2 ≤ p`, `x ≠ 0`, `x ∈ interior (lpBall d p)`. -/
theorem quadHessianF2_quadForm_ge {d : ℕ} {p : ℝ} (hp : 2 ≤ p)
    {x : EuclideanSpace ℝ (Fin d)} (hx0 : x ≠ 0) (hx : x ∈ interior (lpBall d p))
    (ζ : EuclideanSpace ℝ (Fin d)) :
    ‖ζ‖ ^ 2 + hessianWeightB p x * 0 +
      (1 - primalNorm p x)⁻¹ * ((primalNormGrad p x).ofLp ⬝ᵥ ζ.ofLp) ^ 2 ≤
      ζ.ofLp ⬝ᵥ (quadHessianF2 p x *ᵥ ζ.ofLp) ∧
      ‖ζ‖ ^ 2 ≤ ζ.ofLp ⬝ᵥ (quadHessianF2 p x *ᵥ ζ.ofLp) := by
  have hp0 : 0 < p := by linarith
  obtain ⟨hρ_pos, _, hη_pos⟩ := primalNorm_pos_and_eta_pos hp0 hx0 hx
  have hb_nn : 0 ≤ hessianWeightB p x := hessianWeightB_nonneg (by linarith) hx0 hx
  have hPi_psd : ((primalNormGrad p x).ofLp ⬝ᵥ ζ.ofLp) ^ 2 ≤
      ∑ i : Fin d, hessianDiagPi p x i * ζ.ofLp i ^ 2 := by
    let a : Fin d → ℝ := fun i ↦ |x.ofLp i / primalNorm p x| ^ (p / 2)
    let b : Fin d → ℝ := fun i ↦ |x.ofLp i / primalNorm p x| ^ ((p - 2) / 2) * |ζ.ofLp i|
    have hab : ∀ i : Fin d, |(primalNormGrad p x).ofLp i * ζ.ofLp i| = a i * b i := fun i ↦ by
      rw [primalNormGrad_apply, WithLp.ofLp_toLp, Convex.lpVecNormGrad_apply,
        Convex.lpPowerDeriv_eq_sign_mul, ← primalNorm_apply, abs_mul, abs_div,
        abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
        abs_of_pos (Real.rpow_pos_of_pos hρ_pos _)]
      rcases eq_or_ne (x.ofLp i) 0 with hi0 | hinz
      · simp [hi0, a, b, show p - 1 ≠ 0 by linarith, show p / 2 ≠ 0 by linarith]
      · have hpi : 0 < |x.ofLp i / primalNorm p x| := abs_pos.2 (div_ne_zero hinz hρ_pos.ne')
        have hr1 : |Real.sign (x.ofLp i)| = 1 := by
          rcases lt_or_gt_of_ne hinz with h | h <;> simp [Real.sign_of_neg, Real.sign_of_pos, h]
        rw [hr1, one_mul]
        calc |x.ofLp i| ^ (p - 1) / primalNorm p x ^ (p - 1) * |ζ.ofLp i|
            = |x.ofLp i / primalNorm p x| ^ (p - 1) * |ζ.ofLp i| := by
              rw [abs_div, abs_of_pos hρ_pos, Real.div_rpow (abs_nonneg _) hρ_pos.le]
          _ = a i * b i := by
              dsimp only [a, b]; rw [← mul_assoc, ← Real.rpow_add hpi]; congr 2; ring
    have ha_sq : ∑ i : Fin d, a i ^ 2 = 1 := by
      have ht : ∀ i : Fin d, a i ^ 2 = |x.ofLp i| ^ p / primalNorm p x ^ p := fun i ↦ by
        dsimp only [a]
        rw [← Real.rpow_natCast _ 2, Nat.cast_ofNat, ← Real.rpow_mul (abs_nonneg _),
          div_mul_cancel₀ _ two_ne_zero, abs_div, abs_of_pos hρ_pos,
          Real.div_rpow (abs_nonneg _) hρ_pos.le]
      simp_rw [ht, ← Finset.sum_div]
      rw [← Convex.lpVecNorm_rpow hp0.ne' x.ofLp, ← primalNorm_apply,
        div_self (Real.rpow_pos_of_pos hρ_pos p).ne']
    have hb_sq : ∑ i : Fin d, b i ^ 2 = ∑ i : Fin d, hessianDiagPi p x i * ζ.ofLp i ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [b, hessianDiagPi]
      rw [mul_pow, ← Real.rpow_natCast _ 2, Nat.cast_ofNat,
        ← Real.rpow_mul (abs_nonneg _), div_mul_cancel₀ _ two_ne_zero, sq_abs]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d)) a b
    rw [ha_sq, hb_sq, one_mul] at hcs
    have h1 : |((primalNormGrad p x).ofLp ⬝ᵥ ζ.ofLp)| ≤ ∑ i : Fin d, a i * b i :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ (hab i).le)
    calc ((primalNormGrad p x).ofLp ⬝ᵥ ζ.ofLp) ^ 2
        = |((primalNormGrad p x).ofLp ⬝ᵥ ζ.ofLp)| ^ 2 := (sq_abs _).symm
      _ ≤ (∑ i : Fin d, a i * b i) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ ≤ ∑ i : Fin d, hessianDiagPi p x i * ζ.ofLp i ^ 2 := hcs
  have hnorm_sq : ‖ζ‖ ^ 2 = ζ.ofLp ⬝ᵥ ζ.ofLp := by
    rw [EuclideanSpace.real_norm_sq_eq]; simp [dotProduct, sq]
  have hquad_eq : ζ.ofLp ⬝ᵥ (quadHessianF2 p x *ᵥ ζ.ofLp) =
      ‖ζ‖ ^ 2 + hessianWeightB p x *
        (∑ i : Fin d, hessianDiagPi p x i * ζ.ofLp i ^ 2 -
          ((primalNormGrad p x).ofLp ⬝ᵥ ζ.ofLp) ^ 2) +
        (1 - primalNorm p x)⁻¹ * ((primalNormGrad p x).ofLp ⬝ᵥ ζ.ofLp) ^ 2 := by
    rw [quadHessianF2, quadBarJ, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.one_mulVec,
      Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_add,
      dotProduct_smul, dotProduct_smul, hnorm_sq]
    have hd1 : ζ.ofLp ⬝ᵥ (Matrix.diagonal (hessianDiagPi p x) *ᵥ ζ.ofLp) =
        ∑ i : Fin d, hessianDiagPi p x i * ζ.ofLp i ^ 2 := by
      simp only [dotProduct, Matrix.mulVec_diagonal]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    have hd2 : ζ.ofLp ⬝ᵥ (Matrix.vecMulVec (primalNormGrad p x).ofLp
        (primalNormGrad p x).ofLp *ᵥ ζ.ofLp) = ((primalNormGrad p x).ofLp ⬝ᵥ ζ.ofLp) ^ 2 := by
      calc ζ.ofLp ⬝ᵥ (Matrix.vecMulVec (primalNormGrad p x).ofLp
              (primalNormGrad p x).ofLp *ᵥ ζ.ofLp)
          = ∑ i : Fin d, (ζ.ofLp i * (primalNormGrad p x).ofLp i) *
              ((primalNormGrad p x).ofLp ⬝ᵥ ζ.ofLp) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [mulVec_vecMulVec_eq]; ring
        _ = (∑ i : Fin d, (primalNormGrad p x).ofLp i * ζ.ofLp i) *
              ((primalNormGrad p x).ofLp ⬝ᵥ ζ.ofLp) := by
            rw [← Finset.sum_mul]; congr 1; refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
        _ = ((primalNormGrad p x).ofLp ⬝ᵥ ζ.ofLp) ^ 2 := by rw [dotProduct, sq]
    rw [hd1, hd2]; simp only [smul_eq_mul]; ring
  have hdiff : 0 ≤ ∑ i : Fin d, hessianDiagPi p x i * ζ.ofLp i ^ 2 -
      ((primalNormGrad p x).ofLp ⬝ᵥ ζ.ofLp) ^ 2 := sub_nonneg.2 hPi_psd
  have hmain : ‖ζ‖ ^ 2 + hessianWeightB p x * 0 +
      (1 - primalNorm p x)⁻¹ * ((primalNormGrad p x).ofLp ⬝ᵥ ζ.ofLp) ^ 2 ≤
      ζ.ofLp ⬝ᵥ (quadHessianF2 p x *ᵥ ζ.ofLp) := by
    rw [hquad_eq]; gcongr
  refine ⟨hmain, le_trans ?_ hmain⟩
  nlinarith [sq_nonneg ((primalNormGrad p x).ofLp ⬝ᵥ ζ.ofLp), inv_nonneg.2 hη_pos.le]

/-- `quadHessianF2 p x` is positive definite (`Matrix.PosDef`) for `2 ≤ p`, `x ≠ 0`,
`x ∈ interior (lpBall d p)`. -/
theorem quadHessianF2_posDef {d : ℕ} {p : ℝ} (hp : 2 ≤ p)
    {x : EuclideanSpace ℝ (Fin d)} (hx0 : x ≠ 0) (hx : x ∈ interior (lpBall d p)) :
    (quadHessianF2 p x).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun z hz ↦ ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (quadHessianF2_isSymm p x).eq
  · have hq := (quadHessianF2_quadForm_ge hp hx0 hx (WithLp.toLp 2 z)).2
    have hzp : (0 : ℝ) < ‖WithLp.toLp 2 z‖ ^ 2 := by
      refine sq_pos_of_pos (norm_pos_iff.2 fun h ↦ hz ?_)
      exact congrArg WithLp.ofLp h
    exact lt_of_lt_of_le hzp (by simpa using hq)

/-- Right-inverse property `J(x) *ᵥ (J(x)⁻¹ *ᵥ w) = w`. -/
theorem quadHessianF2_mul_inv_mulVec {d : ℕ} {p : ℝ} (hp : 2 ≤ p)
    {x : EuclideanSpace ℝ (Fin d)} (hx0 : x ≠ 0) (hx : x ∈ interior (lpBall d p))
    (w : Fin d → ℝ) :
    quadHessianF2 p x *ᵥ ((quadHessianF2 p x)⁻¹ *ᵥ w) = w := by
  have hunit : IsUnit (quadHessianF2 p x).det :=
    isUnit_iff_ne_zero.2 (quadHessianF2_posDef hp hx0 hx).det_pos.ne'
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]

/-- Left-inverse property `J(x)⁻¹ *ᵥ (J(x) *ᵥ w) = w`. -/
theorem quadHessianF2_inv_mul_mulVec {d : ℕ} {p : ℝ} (hp : 2 ≤ p)
    {x : EuclideanSpace ℝ (Fin d)} (hx0 : x ≠ 0) (hx : x ∈ interior (lpBall d p))
    (w : Fin d → ℝ) :
    (quadHessianF2 p x)⁻¹ *ᵥ (quadHessianF2 p x *ᵥ w) = w := by
  have hunit : IsUnit (quadHessianF2 p x).det :=
    isUnit_iff_ne_zero.2 (quadHessianF2_posDef hp hx0 hx).det_pos.ne'
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec]

/-- Symmetry of `(quadHessianF2 p x)⁻¹`. -/
theorem quadHessianF2_inv_isSymm {d : ℕ} {p : ℝ} (hp : 2 ≤ p)
    {x : EuclideanSpace ℝ (Fin d)} (hx0 : x ≠ 0) (hx : x ∈ interior (lpBall d p)) :
    ((quadHessianF2 p x)⁻¹).IsSymm :=
  (quadHessianF2_posDef hp hx0 hx).inv.isHermitian.eq

/-- Spectral and normal bounds on `J⁻¹`: `0 ≤ ζ ⬝ᵥ (J⁻¹ *ᵥ ζ) ≤ ‖ζ‖^2` and
`v ⬝ᵥ (J⁻¹ *ᵥ v) ≤ η`. -/
theorem quadHessianF2_inv_bounds {d : ℕ} {p : ℝ} (hp : 2 ≤ p)
    {x : EuclideanSpace ℝ (Fin d)} (hx0 : x ≠ 0) (hx : x ∈ interior (lpBall d p))
    (ζ : EuclideanSpace ℝ (Fin d)) :
    0 ≤ ζ.ofLp ⬝ᵥ ((quadHessianF2 p x)⁻¹ *ᵥ ζ.ofLp) ∧
      ζ.ofLp ⬝ᵥ ((quadHessianF2 p x)⁻¹ *ᵥ ζ.ofLp) ≤ ‖ζ‖ ^ 2 ∧
      (primalNormGrad p x).ofLp ⬝ᵥ ((quadHessianF2 p x)⁻¹ *ᵥ (primalNormGrad p x).ofLp) ≤
        1 - primalNorm p x := by
  have hp0 : 0 < p := by linarith
  have hη_pos : 0 < 1 - primalNorm p x :=
    sub_pos.2 ((mem_interior_lpBall_iff hp0).1 hx)
  set ξ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 ((quadHessianF2 p x)⁻¹ *ᵥ ζ.ofLp)
  have hJξ : quadHessianF2 p x *ᵥ ξ.ofLp = ζ.ofLp :=
    quadHessianF2_mul_inv_mulVec hp hx0 hx ζ.ofLp
  have hdot_eq : ζ.ofLp ⬝ᵥ ((quadHessianF2 p x)⁻¹ *ᵥ ζ.ofLp) =
      ξ.ofLp ⬝ᵥ (quadHessianF2 p x *ᵥ ξ.ofLp) := by
    rw [hJξ, show ξ.ofLp = (quadHessianF2 p x)⁻¹ *ᵥ ζ.ofLp from rfl, dotProduct_comm]
  have hq := (quadHessianF2_quadForm_ge hp hx0 hx ξ).2
  have hξ_norm : ‖ξ‖ ^ 2 ≤ ζ.ofLp ⬝ᵥ ((quadHessianF2 p x)⁻¹ *ᵥ ζ.ofLp) := hdot_eq ▸ hq
  have hnn : 0 ≤ ζ.ofLp ⬝ᵥ ((quadHessianF2 p x)⁻¹ *ᵥ ζ.ofLp) := le_trans (sq_nonneg _) hξ_norm
  have hcs : ζ.ofLp ⬝ᵥ ((quadHessianF2 p x)⁻¹ *ᵥ ζ.ofLp) ≤ ‖ζ‖ * ‖ξ‖ := by
    have h1 : ⟪ζ, ξ⟫_ℝ = ζ.ofLp ⬝ᵥ ((quadHessianF2 p x)⁻¹ *ᵥ ζ.ofLp) := by
      simp [PiLp.inner_apply, dotProduct, mul_comm, ξ]
    rw [← h1]
    exact (le_abs_self _).trans (abs_real_inner_le_norm ζ ξ)
  have hnorm_le : ‖ξ‖ ≤ ‖ζ‖ := by nlinarith [norm_nonneg ξ, norm_nonneg ζ]
  have hle_sq : ζ.ofLp ⬝ᵥ ((quadHessianF2 p x)⁻¹ *ᵥ ζ.ofLp) ≤ ‖ζ‖ ^ 2 := by
    nlinarith [norm_nonneg ξ, norm_nonneg ζ]
  set ξv : EuclideanSpace ℝ (Fin d) :=
    WithLp.toLp 2 ((quadHessianF2 p x)⁻¹ *ᵥ (primalNormGrad p x).ofLp)
  have hJξv : quadHessianF2 p x *ᵥ ξv.ofLp = (primalNormGrad p x).ofLp :=
    quadHessianF2_mul_inv_mulVec hp hx0 hx (primalNormGrad p x).ofLp
  have hqv := (quadHessianF2_quadForm_ge hp hx0 hx ξv).1
  rw [mul_zero, add_zero, hJξv] at hqv
  have hdotv : (primalNormGrad p x).ofLp ⬝ᵥ ξv.ofLp = ξv.ofLp ⬝ᵥ (primalNormGrad p x).ofLp :=
    dotProduct_comm _ _
  have hv_le : (primalNormGrad p x).ofLp ⬝ᵥ ((quadHessianF2 p x)⁻¹ *ᵥ (primalNormGrad p x).ofLp) ≤
      1 - primalNorm p x := by
    set s := (primalNormGrad p x).ofLp ⬝ᵥ ξv.ofLp
    have hs1 : (1 - primalNorm p x)⁻¹ * s ^ 2 ≤ s := by
      have : (1 - primalNorm p x)⁻¹ * s ^ 2 ≤ ‖ξv‖ ^ 2 + (1 - primalNorm p x)⁻¹ * s ^ 2 :=
        le_add_of_nonneg_left (sq_nonneg _)
      exact this.trans (hqv.trans_eq hdotv.symm)
    have hs_nn : 0 ≤ s := le_trans (mul_nonneg (inv_nonneg.2 hη_pos.le) (sq_nonneg s)) hs1
    rcases eq_or_lt_of_le hs_nn with hs0 | hs_pos
    · rw [← hs0]; exact hη_pos.le
    · have hmul := mul_le_mul_of_nonneg_right hs1 hη_pos.le
      rw [mul_assoc, mul_comm s (1 - primalNorm p x)] at hmul
      nlinarith [mul_inv_cancel₀ hη_pos.ne']
  exact ⟨hnn, hle_sq, hv_le⟩

end PrimalHessian

/-! ### 3. Fréchet Differentiability of `gradF2` and Curvature Reduction (`lem:quad-reduction`) -/

section QuadReduction

private lemma hasDerivAt_lpPowerDeriv_ge_two {p : ℝ} (hp : 2 ≤ p) (t : ℝ) :
    HasDerivAt (Convex.lpPowerDeriv p) ((p - 1) * |t| ^ (p - 2)) t := by
  rcases eq_or_lt_of_le hp with rfl | hp2
  · have hfun : Convex.lpPowerDeriv 2 = id := funext fun s ↦ by
      rw [Convex.lpPowerDeriv_apply]
      split_ifs with h1 <;> simp [h1, show (2 : ℝ) - 1 = 1 by norm_num]
    rw [hfun]
    exact (hasDerivAt_id t).congr_deriv (by norm_num)
  · rcases lt_trichotomy t 0 with hlt | rfl | hgt
    · have hev : Convex.lpPowerDeriv p =ᶠ[𝓝 t] fun s ↦ -((-s) ^ (p - 1)) := by
        filter_upwards [Iio_mem_nhds hlt] with s hs; exact Convex.lpPowerDeriv_of_neg hs
      have hneg := (((hasDerivAt_id t).neg).rpow_const (p := p - 1)
        (Or.inl (neg_pos.2 hlt).ne')).neg
      rw [abs_of_neg hlt]
      refine (hneg.congr_deriv ?_).congr_of_eventuallyEq hev
      simp only [Pi.neg_apply, id_eq]; rw [show p - 1 - 1 = p - 2 by ring]; ring
    · rw [abs_zero, Real.zero_rpow (sub_pos.2 hp2).ne', mul_zero, hasDerivAt_iff_tendsto]
      have hp2_pos : 0 < p - 2 := sub_pos.2 hp2
      have htend : Tendsto (fun s : ℝ ↦ |s| ^ (p - 2)) (𝓝 0) (𝓝 0) := by
        simpa [hp2_pos.ne'] using
          ((continuous_abs.continuousAt (x := (0 : ℝ))).rpow_const (Or.inr hp2_pos.le)).tendsto
      rw [Metric.tendsto_nhds] at htend ⊢
      intro ε hε
      filter_upwards [htend ε hε] with s hs
      by_cases hs0 : s = 0
      · subst hs0; simpa using hε
      · have hdist : ‖Convex.lpPowerDeriv p s - Convex.lpPowerDeriv p 0 - (s - 0) • (0 : ℝ)‖ ≤
            |s| ^ (p - 2) * ‖s - 0‖ := by
          rw [Convex.lpPowerDeriv_zero, sub_zero, smul_zero, sub_zero, Real.norm_eq_abs,
            Real.norm_eq_abs, Convex.lpPowerDeriv_eq_sign_mul, abs_mul,
            abs_of_nonneg (Real.rpow_nonneg (abs_nonneg s) _)]
          have hsign : |Real.sign s| = 1 := by
            rcases lt_or_gt_of_ne hs0 with h | h <;> simp [Real.sign_of_neg, Real.sign_of_pos, h]
          rw [hsign, one_mul]
          exact le_of_eq (calc |s| ^ (p - 1) = |s| ^ (p - 2 + 1) := by congr 1; ring
            _ = |s| ^ (p - 2) * |s| ^ (1 : ℝ) := Real.rpow_add (abs_pos.2 hs0) (p - 2) 1
            _ = |s| ^ (p - 2) * |s| := by rw [Real.rpow_one]
            _ = |s| ^ (p - 2) * |s - 0| := by rw [sub_zero])
        have hs' : |s| ^ (p - 2) < ε := by
          rwa [Real.dist_eq, sub_zero, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg s) _)] at hs
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity),
          inv_mul_lt_iff₀ (norm_pos_iff.2 (sub_ne_zero.2 hs0))]
        calc ‖Convex.lpPowerDeriv p s - Convex.lpPowerDeriv p 0 - (s - 0) • (0 : ℝ)‖
            ≤ |s| ^ (p - 2) * ‖s - 0‖ := hdist
          _ < ε * ‖s - 0‖ := mul_lt_mul_of_pos_right hs' (norm_pos_iff.2 (sub_ne_zero.2 hs0))
          _ = ‖s - 0‖ * ε := mul_comm _ _
    · have hev : Convex.lpPowerDeriv p =ᶠ[𝓝 t] fun s ↦ s ^ (p - 1) := by
        filter_upwards [Ioi_mem_nhds hgt] with s hs; exact Convex.lpPowerDeriv_of_pos hs
      have hpos := (hasDerivAt_id t).rpow_const (p := p - 1) (Or.inl hgt.ne')
      rw [abs_of_pos hgt]
      exact (hpos.congr_deriv (by rw [id_eq, one_mul, show p - 1 - 1 = p - 2 by ring])
        ).congr_of_eventuallyEq hev

private def coordCLM {d : ℕ} (i : Fin d) : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i).comp
    ((WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toLinearMap.toContinuousLinearMap)

private def toLpCLM (d : ℕ) : (Fin d → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toLinearMap.toContinuousLinearMap

@[simp] private lemma coordCLM_apply {d : ℕ} (i : Fin d) (w : EuclideanSpace ℝ (Fin d)) :
    coordCLM i w = w.ofLp i := rfl

@[simp] private lemma toLpCLM_apply (d : ℕ) (w : Fin d → ℝ) :
    toLpCLM d w = WithLp.toLp 2 w := rfl

/-- Fréchet derivative of `gradF2 p` on `{x ≠ 0 | primalNorm p x < 1}` for `2 ≤ p`. -/
theorem hasFDerivAt_gradF2 {d : ℕ} {p : ℝ} (hp : 2 ≤ p)
    {x : EuclideanSpace ℝ (Fin d)} (hx0 : x ≠ 0) (hx : x ∈ interior (lpBall d p)) :
    HasFDerivAt (gradF2 p) (quadHessianCLM p x) x := by
  have hp1 : 1 < p := by linarith
  have hp0 : 0 < p := zero_lt_one.trans hp1
  obtain ⟨hρ_pos, _, hη_pos⟩ := primalNorm_pos_and_eta_pos hp0 hx0 hx
  have hlog : HasFDerivAt (fun z ↦ -Real.log (1 - primalNorm p z))
      ((1 - primalNorm p x)⁻¹ • innerSL ℝ (primalNormGrad p x)) x := by
    have hd_log : HasDerivAt (fun t : ℝ ↦ -Real.log (1 - t)) (1 - primalNorm p x)⁻¹
        (primalNorm p x) := by
      have hd1 := ((hasDerivAt_id (primalNorm p x)).const_sub 1).log hη_pos.ne'
      exact hd1.neg.congr_deriv (by simp; ring)
    exact hd_log.comp_hasFDerivAt x (hasFDerivAt_primalNorm hp1 hx0)
  have hcoord : ∀ i : Fin d,
      HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ Convex.lpPowerDeriv p (z.ofLp i))
        (((p - 1) * |x.ofLp i| ^ (p - 2)) • coordCLM i) x := fun i ↦
    (hasDerivAt_lpPowerDeriv_ge_two hp (x.ofLp i)).comp_hasFDerivAt x (coordCLM i).hasFDerivAt
  have hpow : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ primalNorm p z ^ (-(p - 1)))
      ((-(p - 1) * primalNorm p x ^ (-(p - 1) - 1)) • innerSL ℝ (primalNormGrad p x)) x :=
    (((hasDerivAt_id (primalNorm p x)).rpow_const (p := -(p - 1))
      (Or.inl hρ_pos.ne')).comp_hasFDerivAt x (hasFDerivAt_primalNorm hp1 hx0)).congr_fderiv
      (by ext w; simp)
  have hv_pi := hasFDerivAt_pi.2 fun i ↦ (hcoord i).mul hpow
  have hv_comp : HasFDerivAt (primalNormGrad p)
      ((toLpCLM d).comp (ContinuousLinearMap.pi fun i ↦
        Convex.lpPowerDeriv p (x.ofLp i) •
            ((-(p - 1) * primalNorm p x ^ (-(p - 1) - 1)) •
              innerSL ℝ (primalNormGrad p x)) +
          (primalNorm p x ^ (-(p - 1))) • (((p - 1) * |x.ofLp i| ^ (p - 2)) • coordCLM i))) x := by
    have hev : (fun z ↦ toLpCLM d (fun i ↦
        Convex.lpPowerDeriv p (z.ofLp i) * primalNorm p z ^ (-(p - 1)))) =ᶠ[𝓝 x]
        primalNormGrad p := by
      filter_upwards [isOpen_ne.mem_nhds hx0] with z _
      ext i
      simp only [toLpCLM_apply, primalNormGrad_apply, WithLp.ofLp_toLp,
        Convex.lpVecNormGrad_apply, ← primalNorm_apply, div_eq_mul_inv,
        ← Real.rpow_neg (primalNorm_nonneg p z)]
    exact ((toLpCLM d).hasFDerivAt.comp x hv_pi).congr_of_eventuallyEq hev.symm
  have hfull := (hlog.smul hv_comp).add (hasFDerivAt_id x)
  have hfun : ((fun z : EuclideanSpace ℝ (Fin d) ↦ -Real.log (1 - primalNorm p z)) •
      primalNormGrad p + id) = gradF2 (d := d) p := by
    ext z i
    simp [gradF2_apply]
  rw [hfun] at hfull
  refine hfull.congr_fderiv ?_
  ext w i
  have hlog_eq : -Real.log (1 - primalNorm p x) = Real.log (1 / (1 - primalNorm p x)) := by
    rw [one_div, Real.log_inv]
  have hr1 : |x.ofLp i / primalNorm p x| ^ (p - 2) =
      |x.ofLp i| ^ (p - 2) * primalNorm p x ^ (-(p - 2)) := by
    rw [abs_div, abs_of_pos hρ_pos, Real.div_rpow (abs_nonneg _) hρ_pos.le, div_eq_mul_inv,
      Real.rpow_neg hρ_pos.le]
  have hr2 : (primalNorm p x)⁻¹ * primalNorm p x ^ (-(p - 2)) =
      primalNorm p x ^ (-(p - 1)) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hρ_pos]; congr 1; ring
  have hr3 : primalNorm p x ^ (-(p - 1) - 1) =
      (primalNorm p x)⁻¹ * primalNorm p x ^ (-(p - 1)) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hρ_pos]; congr 1; ring
  have hvi : (primalNormGrad p x).ofLp i =
      Convex.lpPowerDeriv p (x.ofLp i) * primalNorm p x ^ (-(p - 1)) := by
    rw [primalNormGrad_apply, WithLp.ofLp_toLp, Convex.lpVecNormGrad_apply, ← primalNorm_apply,
      div_eq_mul_inv, ← Real.rpow_neg (primalNorm_nonneg p x)]
  have hinner : (primalNormGrad p x).ofLp ⬝ᵥ w.ofLp = ⟪primalNormGrad p x, w⟫_ℝ := by
    simp [PiLp.inner_apply, dotProduct, mul_comm]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, toLpCLM_apply,
    ContinuousLinearMap.pi_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    coordCLM_apply, ContinuousLinearMap.id_apply, WithLp.ofLp_add, WithLp.ofLp_smul,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, quadHessianCLM_apply, WithLp.ofLp_toLp,
    quadHessianF2, quadBarJ, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    Matrix.mulVec_diagonal, mulVec_vecMulVec_eq, hessianDiagPi, hessianWeightB]
  rw [hlog_eq, hr1, hr3, hinner, hvi, ← hr2]
  field_simp [hρ_pos.ne']
  ring

/-- Dual action-to-gradient identity: if `x = gradient (potential (regF2 p) β) y` with `β > 0`
and `2 ≤ p`, then `β • gradF2 p x = y` and `x = 0 ↔ y = 0`. -/
theorem gradF2_eq_of_gradient_potential_regF2 {d : ℕ} {p : ℝ} (hp : 2 ≤ p)
    {β : ℝ} (hβ : 0 < β) (y : EuclideanSpace ℝ (Fin d)) :
    let x := gradient (potential (regF2 p) β) y
    x ∈ interior (lpBall d p) ∧ β • gradF2 p x = y ∧ (x = 0 ↔ y = 0) := by
  have hp1 : 1 < p := by linarith
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hr := one_lt_dualExp_le_two hp
  intro x
  have hx_eq : x = gradient (potBQ p β β) y := by dsimp [x]; rw [potential_regF2 p hβ]
  have heff := potBQ_effective_dual_point hp1 hβ hβ.le y
  dsimp only at heff
  rw [← hx_eq] at heff
  obtain ⟨hact, hmem, _⟩ := heff
  refine ⟨hmem, ?_, ?_⟩
  · by_cases hw : y - β • x = 0
    · rw [hw, radialAction_apply, supportFun_zero hp1, neg_zero, zero_div, Real.exp_zero,
        sub_self, zero_smul] at hact
      rw [hact, gradF2_zero, smul_zero]
      rw [hact, smul_zero, sub_zero] at hw
      exact hw.symm
    · have hS_pos : 0 < supportFun p (y - β • x) := (supportFun_pos_iff hp1 _).2 hw
      set S := supportFun p (y - β • x)
      set α := 1 - Real.exp (-S / β)
      have hα_pos : 0 < α :=
        sub_pos.2 (Real.exp_lt_one_iff.2 (div_neg_of_neg_of_pos (neg_neg_of_pos hS_pos) hβ))
      have hα_lt1 : α < 1 := sub_lt_self 1 (Real.exp_pos _)
      have hx_ne : x ≠ 0 := by
        rw [hact, radialAction_apply]
        intro h0
        have hfn := congrArg (primalNorm p) h0
        rw [primalNorm_smul hp0, abs_of_pos hα_pos, primalNorm_ftlSelect_eq_one hp1 hw,
          mul_one, primalNorm_zero hp0.ne'] at hfn
        exact hα_pos.ne' hfn
      have hρ_eq : primalNorm p x = α := by
        rw [hact, radialAction_apply, primalNorm_smul hp0, abs_of_pos hα_pos,
          primalNorm_ftlSelect_eq_one hp1 hw, mul_one]
      have hv_eq : primalNormGrad p x = S⁻¹ • (y - β • x) := by
        have hv1 : primalNormGrad p x = primalNormGrad p (ftlSelect p (y - β • x)) := by
          ext i
          nth_rw 1 [hact]
          rw [radialAction_apply, primalNormGrad_apply, primalNormGrad_apply,
            WithLp.ofLp_toLp, WithLp.ofLp_toLp]
          simp only [Convex.lpVecNormGrad_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
          rw [Convex.lpVecNorm_smul hp0, abs_of_pos hα_pos,
            show Convex.lpVecNorm p (ftlSelect p (y - β • x)).ofLp = 1 from by
              rw [← primalNorm_apply]; exact primalNorm_ftlSelect_eq_one hp1 hw,
            mul_one, Real.one_rpow, div_one, Convex.lpPowerDeriv_eq_sign_mul,
            Convex.lpPowerDeriv_eq_sign_mul]
          have hsign : Real.sign (α * (ftlSelect p (y - β • x)).ofLp i) =
              Real.sign ((ftlSelect p (y - β • x)).ofLp i) := by
            rcases lt_trichotomy ((ftlSelect p (y - β • x)).ofLp i) 0 with h | h | h
            · simp [Real.sign_of_neg h, Real.sign_of_neg (mul_neg_of_pos_of_neg hα_pos h)]
            · simp [h]
            · simp [Real.sign_of_pos h, Real.sign_of_pos (mul_pos hα_pos h)]
          rw [hsign, abs_mul, abs_of_pos hα_pos, Real.mul_rpow hα_pos.le (abs_nonneg _)]
          field_simp [(Real.rpow_pos_of_pos hα_pos _).ne']
        rw [hv1]
        ext i
        have hfl_n : Convex.lpVecNorm p (ftlSelect p (y - β • x)).ofLp = 1 := by
          rw [← primalNorm_apply]; exact primalNorm_ftlSelect_eq_one hp1 hw
        rw [primalNormGrad_apply, WithLp.ofLp_toLp, Convex.lpVecNormGrad_apply, hfl_n,
          Real.one_rpow, div_one, Convex.lpPowerDeriv_eq_sign_mul, ftlSelect_apply,
          WithLp.ofLp_toLp, Convex.lpVecNormGrad_apply, ← supportFun_apply,
          Convex.lpPowerDeriv_eq_sign_mul]
        set z := y - β • x
        have hsign : Real.sign (Real.sign (z.ofLp i) * |z.ofLp i| ^ (dualExp p - 1) /
            supportFun p z ^ (dualExp p - 1)) = Real.sign (z.ofLp i) := by
          have hden : 0 < supportFun p z ^ (dualExp p - 1) := Real.rpow_pos_of_pos hS_pos _
          rcases lt_trichotomy (z.ofLp i) 0 with h | h | h
          · have hnum : Real.sign (z.ofLp i) * |z.ofLp i| ^ (dualExp p - 1) < 0 := by
              rw [Real.sign_of_neg h, neg_one_mul]
              exact neg_neg_of_pos (Real.rpow_pos_of_pos (abs_pos.2 h.ne) _)
            rw [Real.sign_of_neg (div_neg_of_neg_of_pos hnum hden), Real.sign_of_neg h]
          · simp [h]
          · have hnum : 0 < Real.sign (z.ofLp i) * |z.ofLp i| ^ (dualExp p - 1) := by
              rw [Real.sign_of_pos h, one_mul]
              exact Real.rpow_pos_of_pos (abs_pos.2 h.ne') _
            rw [Real.sign_of_pos (div_pos hnum hden), Real.sign_of_pos h]
        have hexp_mul : (dualExp p - 1) * (p - 1) = 1 := by
          rw [dualExp_apply]; field_simp [show p - 1 ≠ 0 by linarith]; ring
        have habs_val : |Real.sign (z.ofLp i) * |z.ofLp i| ^ (dualExp p - 1) /
            supportFun p z ^ (dualExp p - 1)| ^ (p - 1) = |z.ofLp i| / supportFun p z := by
          rcases eq_or_ne (z.ofLp i) 0 with hi0 | hinz
          · simp [hi0, show p - 1 ≠ 0 by linarith, show dualExp p - 1 ≠ 0 by linarith [hr.1]]
          · have hsr : |Real.sign (z.ofLp i)| = 1 := by
              rcases lt_or_gt_of_ne hinz with h | h <;> simp [Real.sign_of_neg, Real.sign_of_pos, h]
            rw [abs_div, abs_mul, hsr, one_mul,
              abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
              abs_of_pos (Real.rpow_pos_of_pos hS_pos _),
              Real.div_rpow (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg hS_pos.le _),
              ← Real.rpow_mul (abs_nonneg _), ← Real.rpow_mul hS_pos.le, hexp_mul,
              Real.rpow_one, Real.rpow_one]
        rw [hsign, habs_val]
        simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
        dsimp [S, z]
        rcases lt_trichotomy (y.ofLp i - β * x.ofLp i) 0 with h | h | h
        · rw [Real.sign_of_neg h, abs_of_neg h]; field_simp [hS_pos.ne']
        · rw [h, Real.sign_zero, abs_zero]; ring
        · rw [Real.sign_of_pos h, abs_of_pos h]; field_simp [hS_pos.ne']
      have hlog_eq : -Real.log (1 - primalNorm p x) = S / β := by
        rw [hρ_eq, show 1 - α = Real.exp (-S / β) by dsimp [α]; ring, Real.log_exp]
        ring
      rw [gradF2_apply, hlog_eq, hv_eq, smul_add, smul_smul, smul_smul]
      have hcoeff : β * (S / β) * S⁻¹ = 1 := by field_simp [hβ.ne', hS_pos.ne']
      rw [hcoeff, one_smul]
      abel
  · constructor
    · intro hx0
      nth_rw 1 [hx0] at hact
      by_cases hw : y - β • x = 0
      · rw [hx0, smul_zero, sub_zero] at hw; exact hw
      · rw [radialAction_apply] at hact
        have hS_pos : 0 < supportFun p (y - β • x) := (supportFun_pos_iff hp1 _).2 hw
        have hα_pos : 0 < 1 - Real.exp (-supportFun p (y - β • x) / β) :=
          sub_pos.2 (Real.exp_lt_one_iff.2 (div_neg_of_neg_of_pos (neg_neg_of_pos hS_pos) hβ))
        have hfn := congrArg (primalNorm p) hact
        rw [primalNorm_zero hp0.ne', primalNorm_smul hp0, abs_of_pos hα_pos,
          primalNorm_ftlSelect_eq_one hp1 hw, mul_one] at hfn
        exact False.elim (hα_pos.ne' hfn.symm)
    · intro hy0
      subst hy0
      rw [hx_eq, gradient_potBQ_zero hp1 hβ hβ.le]

/-- Global `β⁻¹`-Lipschitz gradient of `potential (regF2 p) β` for `1 ≤ p` and `0 < β`. -/
theorem lipschitzGrad_potential_regF2 {d : ℕ} {p : ℝ} (hp : 1 ≤ p) {β : ℝ} (hβ : 0 < β)
    (y y' : EuclideanSpace ℝ (Fin d)) :
    ‖gradient (potential (regF2 p) β) y' - gradient (potential (regF2 p) β) y‖ ≤
      β⁻¹ * ‖y' - y‖ := by
  have hF1_nn : ∀ z : EuclideanSpace ℝ (Fin d), (0 : EReal) ≤ regF1 p z := fun z ↦ by
    rw [regF1_apply]; split_ifs
    · exact EReal.coe_nonneg.2 (radialProfile_nonneg (primalNorm_nonneg p z))
    · exact le_top
  have hF1_gam : VariationalAnalysis.IsGammaZero (fun z : EuclideanSpace ℝ (Fin d) ↦
      (β : EReal) * regF1 p z) := by
    obtain ⟨hprop, hconv, hlsc⟩ := isGammaZero_regF1 (d := d) hp
    obtain ⟨hbot, x₀, htop⟩ := TauCeti.isProper_iff.1 hprop
    have hle_iff : ∀ (z : EuclideanSpace ℝ (Fin d)) (t : ℝ),
        (β : EReal) * regF1 p z ≤ (t : EReal) ↔ regF1 p z ≤ ((t / β : ℝ) : EReal) := by
      intro z t; constructor
      · intro hle
        have hz_top : regF1 p z ≠ ⊤ := fun e ↦ by
          rw [e, EReal.coe_mul_top_of_pos hβ] at hle; exact (EReal.coe_lt_top t).not_ge hle
        rw [← EReal.coe_toReal hz_top (ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero (hF1_nn z)))]
          at hle ⊢
        rw [← EReal.coe_mul, EReal.coe_le_coe_iff] at hle
        rw [EReal.coe_le_coe_iff]; exact (le_div_iff₀' hβ).2 hle
      · intro hle
        have hz_top : regF1 p z ≠ ⊤ := fun e ↦ by
          rw [e] at hle; exact (EReal.coe_lt_top _).not_ge hle
        rw [← EReal.coe_toReal hz_top (ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero (hF1_nn z)))]
          at hle ⊢
        rw [EReal.coe_le_coe_iff] at hle
        rw [← EReal.coe_mul, EReal.coe_le_coe_iff]; exact (le_div_iff₀' hβ).1 hle
    refine ⟨TauCeti.isProper_iff.2 ⟨fun z ↦ ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero
        (mul_nonneg (EReal.coe_nonneg.2 hβ.le) (hF1_nn z))), x₀, ?_⟩, ?_, ?_⟩
    · rw [← EReal.coe_toReal htop (hbot x₀), ← EReal.coe_mul]; exact EReal.coe_ne_top _
    · rintro ⟨x₁, t₁⟩ hx₁ ⟨x₂, t₂⟩ hx₂ a b ha hb hab
      simp only [Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
        smul_eq_mul] at hx₁ hx₂ ⊢
      rw [hle_iff] at hx₁ hx₂ ⊢
      have hm := hconv (show (x₁, t₁ / β) ∈ _ from hx₁) (show (x₂, t₂ / β) ∈ _ from hx₂)
        ha hb hab
      simp only [Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
        smul_eq_mul] at hm
      exact hm.trans_eq (by congr 1; ring)
    · rw [lowerSemicontinuous_iff_isClosed_preimage]; intro r; cases r with
      | bot =>
        convert isClosed_empty; ext z; simp only [Set.mem_preimage, Set.mem_Iic,
          Set.mem_empty_iff_false, iff_false, not_le]
        exact lt_of_lt_of_le EReal.bot_lt_zero (mul_nonneg (EReal.coe_nonneg.2 hβ.le) (hF1_nn z))
      | top => convert isClosed_univ; ext z; simp
      | coe t =>
        convert (lowerSemicontinuous_iff_isClosed_preimage.1 hlsc) ((t / β : ℝ) : EReal) using 1
        ext z; exact hle_iff z t
  have hsm := VariationalAnalysis.hasLipschitzGrad_fenchelConjugate_quadAugment hF1_gam hβ
  have hpot_eq : (fun z : EuclideanSpace ℝ (Fin d) ↦ (TauCeti.fenchelConjugate (innerₗ _)
      (VariationalAnalysis.quadAugment (fun w ↦ (β : EReal) * regF1 p w) β) z).toReal) =
      potential (regF2 p) β := by
    ext z; rw [potential_regF2 p hβ, potBQ_apply]
    congr 2; exact funext fun w ↦ (regBQ_apply _ _ _ _).symm
  rw [hpot_eq] at hsm
  exact hsm.2.2 y' y

/-- HasFDerivAt for `gradient (potential (regF2 p) β)` away from `y = 0`:
`β D(∇Φ_β)(y) = (J(∇Φ_β(y)))⁻¹`. -/
theorem hasFDerivAt_gradient_potential_regF2 {d : ℕ} {p : ℝ} (hp : 2 ≤ p)
    {β : ℝ} (hβ : 0 < β) {y : EuclideanSpace ℝ (Fin d)} (hy : y ≠ 0) :
    let x := gradient (potential (regF2 p) β) y
    ∃ Jinv : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d),
      (∀ w, Jinv w = WithLp.toLp 2 ((quadHessianF2 p x)⁻¹ *ᵥ w.ofLp)) ∧
        HasFDerivAt (gradient (potential (regF2 p) β)) (β⁻¹ • Jinv) y := by
  have hp1 : 1 < p := by linarith
  obtain ⟨hx_mem, hx_eq, hx0_iff⟩ := gradF2_eq_of_gradient_potential_regF2 hp hβ y
  set g := gradient (potential (regF2 p) β)
  set x := g y
  have hx0 : x ≠ 0 := fun h ↦ hy (hx0_iff.1 h)
  let Jinv : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun w ↦ WithLp.toLp 2 ((quadHessianF2 p x)⁻¹ *ᵥ w.ofLp)
        map_add' := fun u w ↦ by ext i; simp [Matrix.mulVec_add]
        map_smul' := fun c w ↦ by ext i; simp [Matrix.mulVec_smul] }
  refine ⟨Jinv, fun _ ↦ rfl, ?_⟩
  have hLip : ∀ y' : EuclideanSpace ℝ (Fin d), ‖g y' - g y‖ ≤ β⁻¹ * ‖y' - y‖ := fun y' ↦
    lipschitzGrad_potential_regF2 hp1.le hβ y y'
  have hG_deriv : HasFDerivAt (fun z ↦ β • gradF2 p z) (β • quadHessianCLM p x) x :=
    (hasFDerivAt_gradF2 hp hx0 hx_mem).const_smul β
  have hG_inv : ∀ y', β • gradF2 p (g y') = y' := fun y' ↦
    (gradF2_eq_of_gradient_potential_regF2 hp hβ y').2.1
  have hJinv_comp : ∀ w, Jinv (quadHessianCLM p x w) = w := fun w ↦ by
    ext i
    simpa [Jinv, quadHessianCLM_apply] using
      congrArg (fun u : Fin d → ℝ ↦ u i) (quadHessianF2_inv_mul_mulVec hp hx0 hx_mem w.ofLp)
  rw [hasFDerivAt_iff_tendsto, Metric.tendsto_nhds]
  intro ε hε
  set C := ‖β⁻¹ • Jinv‖ + 1
  have hC_pos : 0 < C := by positivity
  set δ := ε * β / C
  have hδ_pos : 0 < δ := by positivity
  have hG_tend := Metric.tendsto_nhds.1 (hasFDerivAt_iff_tendsto.1 hG_deriv) δ hδ_pos
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.1 hG_tend
  filter_upwards [Metric.ball_mem_nhds y (mul_pos hβ hr_pos)] with y' hy'
  have hy'_dist : ‖y' - y‖ < β * r := by simpa [Metric.mem_ball, dist_eq_norm] using hy'
  by_cases hy_eq : y' = y
  · subst hy_eq; simpa using hε
  · have hy'_pos : 0 < ‖y' - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hy_eq)
    have hgy_in : g y' ∈ Metric.ball x r := by
      rw [Metric.mem_ball, dist_eq_norm]
      calc ‖g y' - x‖ ≤ β⁻¹ * ‖y' - y‖ := hLip y'
        _ < β⁻¹ * (β * r) := mul_lt_mul_of_pos_left hy'_dist (inv_pos.2 hβ)
        _ = r := by field_simp [hβ.ne']
    have hG_est : ‖(β • gradF2 p (g y')) - (β • gradF2 p x) -
        (β • quadHessianCLM p x) (g y' - x)‖ ≤ δ * ‖g y' - x‖ := by
      have h1 := hr_sub hgy_in
      rw [Set.mem_ofPred_eq, Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
      by_cases hgx : g y' - x = 0
      · have hgx' : g y' = x := sub_eq_zero.1 hgx
        simp [hgx']
      · have hpos_gx : 0 < ‖g y' - x‖ := norm_pos_iff.2 hgx
        calc ‖(β • gradF2 p (g y')) - (β • gradF2 p x) - (β • quadHessianCLM p x) (g y' - x)‖
            = ‖(β • gradF2 p (g y')) - (β • gradF2 p x) -
                (β • quadHessianCLM p x) (g y' - x)‖ * ‖g y' - x‖⁻¹ * ‖g y' - x‖ := by
              rw [inv_mul_cancel_right₀ hpos_gx.ne']
          _ = ‖g y' - x‖⁻¹ * ‖(β • gradF2 p (g y')) - (β • gradF2 p x) -
                (β • quadHessianCLM p x) (g y' - x)‖ * ‖g y' - x‖ := by ring
          _ ≤ δ * ‖g y' - x‖ := mul_le_mul_of_nonneg_right h1.le hpos_gx.le
    have h_id : g y' - x - (β⁻¹ • Jinv) (y' - y) =
        -(β⁻¹ • Jinv) ((β • gradF2 p (g y')) - (β • gradF2 p x) -
          (β • quadHessianCLM p x) (g y' - x)) := by
      have hy_diff : y' - y = (β • gradF2 p (g y')) - (β • gradF2 p x) := by
        rw [hG_inv y', hx_eq]
      have hlin : (β⁻¹ • Jinv) ((β • quadHessianCLM p x) (g y' - x)) = g y' - x := by
        rw [smul_apply, smul_apply, map_smul, smul_smul, inv_mul_cancel₀ hβ.ne', one_smul,
          hJinv_comp]
      calc g y' - x - (β⁻¹ • Jinv) (y' - y)
          = (β⁻¹ • Jinv) ((β • quadHessianCLM p x) (g y' - x)) -
              (β⁻¹ • Jinv) ((β • gradF2 p (g y')) - (β • gradF2 p x)) := by
            rw [hlin, hy_diff]
        _ = -(β⁻¹ • Jinv) ((β • gradF2 p (g y')) - (β • gradF2 p x) -
              (β • quadHessianCLM p x) (g y' - x)) := by
            rw [map_sub (β⁻¹ • Jinv) ((β • gradF2 p (g y')) - (β • gradF2 p x)), neg_sub]
    have hbd : ‖g y' - x - (β⁻¹ • Jinv) (y' - y)‖ ≤ (ε * ‖y' - y‖) * (‖β⁻¹ • Jinv‖ / C) := by
      rw [h_id, norm_neg]
      calc ‖(β⁻¹ • Jinv) ((β • gradF2 p (g y')) - (β • gradF2 p x) -
              (β • quadHessianCLM p x) (g y' - x))‖
          ≤ ‖β⁻¹ • Jinv‖ * ‖(β • gradF2 p (g y')) - (β • gradF2 p x) -
              (β • quadHessianCLM p x) (g y' - x)‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ ‖β⁻¹ • Jinv‖ * (δ * ‖g y' - x‖) :=
            mul_le_mul_of_nonneg_left hG_est (norm_nonneg _)
        _ ≤ ‖β⁻¹ • Jinv‖ * (δ * (β⁻¹ * ‖y' - y‖)) := by
            gcongr; exact hLip y'
        _ = (ε * ‖y' - y‖) * (‖β⁻¹ • Jinv‖ / C) := by
            dsimp [δ]; field_simp [hβ.ne', hC_pos.ne']
    have hlt_one : ‖β⁻¹ • Jinv‖ / C < 1 := (div_lt_one hC_pos).2 (lt_add_one _)
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (mul_nonneg (inv_nonneg.2 hy'_pos.le) (norm_nonneg _)),
      inv_mul_lt_iff₀ hy'_pos]
    calc ‖g y' - x - (β⁻¹ • Jinv) (y' - y)‖ ≤ (ε * ‖y' - y‖) * (‖β⁻¹ • Jinv‖ / C) := hbd
      _ < (ε * ‖y' - y‖) * 1 :=
          mul_lt_mul_of_pos_left hlt_one (mul_pos hε hy'_pos)
      _ = ‖y' - y‖ * ε := by ring

/-- Lemma `lem:quad-reduction` (reduction step): if `κ > 0` and the curvature ratio
`wᵀ J(x)⁻¹ w ≤ 2 κ (η + ρ ω)` for every nonzero `x ∈ interior (lpBall d p)` and `w` with
`supportFun p w = 1`, then `regF2 p` is `(2, κ)`-shifted-loss stable. -/
theorem quad_reduction {d : ℕ} {p : ℝ} (hp : 2 ≤ p) {κ : ℝ} (hκ : 0 < κ)
    (hcurv : ∀ {x w : EuclideanSpace ℝ (Fin d)}, x ≠ 0 → x ∈ interior (lpBall d p) →
      supportFun p w = 1 →
      w.ofLp ⬝ᵥ ((quadHessianF2 p x)⁻¹ *ᵥ w.ofLp) ≤
        2 * κ * ((1 - primalNorm p x) + primalNorm p x *
          (1 - ⟪(primalNorm p x)⁻¹ • x, w⟫_ℝ))) :
    IsShiftedLossStable (d := d) p 2 κ (regF2 p) := by
  have hp1 : 1 < p := by linarith
  rw [isShiftedLossStable_def]
  intro β hβ y θ
  simp only [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
  set s := supportFun p θ
  have hs_nn : 0 ≤ s := supportFun_nonneg p θ
  rcases eq_or_lt_of_le hs_nn with hs0 | hs_pos
  · have hθ0 : θ = 0 := (supportFun_eq_zero_iff hp1 θ).1 hs0.symm
    subst hθ0
    simp [bregmanDiv_apply, shiftedLoss_apply, supportFun_zero hp1]
  · set Φ := potential (d := d) (regF2 p) β
    set g := gradient Φ
    let q : ℝ → ℝ := fun t ↦ Φ (y - t • θ)
    let q' : ℝ → ℝ := fun t ↦ -⟪g (y - t • θ), θ⟫_ℝ
    let z : ℝ → ℝ := fun t ↦ s - q' t
    have hθ_ne : θ ≠ 0 := (supportFun_pos_iff hp1 θ).1 hs_pos
    have hΦ_diff : Differentiable ℝ Φ := by
      rw [show Φ = potBQ p β β from potential_regF2 p hβ]
      exact differentiable_potBQ hp1 hβ hβ.le
    have hq_deriv : ∀ t : ℝ, HasDerivAt q (q' t) t := fun t ↦ by
      have hdiff : HasFDerivAt Φ
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (g (y - t • θ)))
          (y - t • θ) :=
        hasGradientAt_iff_hasFDerivAt.1 (hΦ_diff (y - t • θ)).hasGradientAt
      have hline : HasDerivAt (fun τ : ℝ ↦ y - τ • θ) (-θ) t := by
        rw [hasDerivAt_iff_tendsto]
        have hzero : (fun τ : ℝ ↦ ‖τ - t‖⁻¹ * ‖(y - τ • θ) - (y - t • θ) - (τ - t) • (-θ)‖) =
            fun _ ↦ 0 := by
          ext τ
          rw [show (y - τ • θ) - (y - t • θ) - (τ - t) • (-θ) = 0 by module, norm_zero, mul_zero]
        rw [hzero]; exact tendsto_const_nhds
      have hcomp := hdiff.comp_hasDerivAt t hline
      refine hcomp.congr_deriv ?_
      rw [map_neg, InnerProductSpace.toDual_apply_apply]
    have hΦ_conv : ConvexOn ℝ Set.univ Φ := by
      rw [show Φ = potBQ p β β from potential_regF2 p hβ]
      exact convexOn_potBQ hp1 hβ hβ.le
    have hq'_mono : Monotone q' := fun a b hab ↦ by
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact le_rfl
      · have hq_conv : ConvexOn ℝ Set.univ q := by
          refine ⟨convex_univ, fun t₁ _ t₂ _ c₁ c₂ hc₁ hc₂ hc12 ↦ ?_⟩
          have hlin : y - (c₁ * t₁ + c₂ * t₂) • θ =
              c₁ • (y - t₁ • θ) + c₂ • (y - t₂ • θ) := by
            calc y - (c₁ * t₁ + c₂ * t₂) • θ
                = (c₁ + c₂) • y - (c₁ * t₁ + c₂ * t₂) • θ := by rw [hc12, one_smul]
              _ = c₁ • (y - t₁ • θ) + c₂ • (y - t₂ • θ) := by module
          simp only [q, smul_eq_mul, hlin]
          exact hΦ_conv.2 (Set.mem_univ _) (Set.mem_univ _) hc₁ hc₂ hc12
        have hba : 0 < b - a := sub_pos.2 hlt
        have hsec : ∀ {u v : ℝ}, q' u * (v - u) ≤ q v - q u := fun {u v} ↦ by
          by_cases huv : u = v
          · subst huv; simp
          · let f : ℝ → ℝ := fun τ ↦ q (u + τ * (v - u))
            have hf_d : HasDerivAt f (q' u * (v - u)) 0 := by
              have harg : HasDerivAt (fun τ : ℝ ↦ u + τ * (v - u)) (v - u) 0 := by
                simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v - u)).const_add u
              have hq_u : HasDerivAt q (q' u) (u + 0 * (v - u)) := by
                simpa [zero_mul, add_zero] using hq_deriv u
              exact hq_u.comp 0 harg
            have htend_seq : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (𝓝[≠] 0) :=
              tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
                (by simpa [Function.comp_def, Nat.cast_add] using
                  tendsto_inv_atTop_nhds_zero_nat.comp (Filter.tendsto_add_atTop_nat 2))
                (Eventually.of_forall fun n ↦ inv_ne_zero (by positivity))
            have hlim := (hasDerivAt_iff_tendsto_slope.1 hf_d).comp htend_seq
            have hbd : ∀ n : ℕ, slope f 0 ((n : ℝ) + 2)⁻¹ ≤ q v - q u := fun n ↦ by
              set t : ℝ := ((n : ℝ) + 2)⁻¹
              have ht0 : 0 < t := by dsimp [t]; positivity
              have ht1 : t < 1 := by
                dsimp [t]; rw [inv_lt_one_iff₀]; right; linarith
              have hcv := hq_conv.2 (Set.mem_univ u) (Set.mem_univ v)
                (sub_nonneg.2 ht1.le) ht0.le (sub_add_cancel 1 t)
              have harg_eq : (1 - t) • u + t • v = u + t * (v - u) := by
                simp only [smul_eq_mul]; ring
              rw [harg_eq] at hcv
              dsimp [f]
              rw [slope_def_field, sub_zero, zero_mul, add_zero, div_le_iff₀ ht0]
              simp only [smul_eq_mul] at hcv
              linarith
            exact le_of_tendsto hlim (Eventually.of_forall hbd)
        have h1 : q' a * (b - a) ≤ q b - q a := hsec
        have h2 : q' b * (a - b) ≤ q a - q b := hsec
        have h3 : (q' a - q' b) * (b - a) ≤ 0 := by linarith
        nlinarith
    have hz_anti : Antitone z := fun a b hab ↦ sub_le_sub_left (hq'_mono hab) s
    have hz_eq0 : z 0 = shiftedLoss p (g y) θ := by
      dsimp [z, q', s]; rw [zero_smul, sub_zero, shiftedLoss_apply]; ring
    have hz0_nn : 0 ≤ z 0 := by
      rw [hz_eq0]
      exact shiftedLoss_nonneg hp1 (boundedRegulariser_lpBall_spec hp1
        (isBoundedRegulariser_regF2 hp) hβ y).1 θ
    let H : ℝ → ℝ := fun t ↦ q t + (1 - t) * q' t + κ * (s / β) * z 0 * (1 - t) ^ 2
    have hq'_cont : Continuous q' := by
      rw [continuous_iff_continuousAt]
      intro t
      rw [Metric.continuousAt_iff]
      intro ε hε
      have hθn : 0 < ‖θ‖ := norm_pos_iff.2 hθ_ne
      refine ⟨ε * β / (‖θ‖ ^ 2 + 1), by positivity, fun t' ht' ↦ ?_⟩
      rw [Real.dist_eq] at ht' ⊢
      have hdiff_q' : |q' t' - q' t| ≤ β⁻¹ * ‖θ‖ ^ 2 * |t' - t| := by
        calc |q' t' - q' t| = |-(⟪g (y - t' • θ) - g (y - t • θ), θ⟫_ℝ)| := by
              dsimp [q']; rw [inner_sub_left]; ring_nf
          _ = |⟪g (y - t' • θ) - g (y - t • θ), θ⟫_ℝ| := abs_neg _
          _ ≤ ‖g (y - t' • θ) - g (y - t • θ)‖ * ‖θ‖ := abs_real_inner_le_norm _ _
          _ ≤ (β⁻¹ * ‖(y - t' • θ) - (y - t • θ)‖) * ‖θ‖ := by
              gcongr; exact lipschitzGrad_potential_regF2 hp1.le hβ _ _
          _ = β⁻¹ * ‖θ‖ ^ 2 * |t' - t| := by
              rw [show (y - t' • θ) - (y - t • θ) = (t - t') • θ by module, norm_smul,
                Real.norm_eq_abs, abs_sub_comm]; ring
      calc |q' t' - q' t| ≤ β⁻¹ * ‖θ‖ ^ 2 * |t' - t| := hdiff_q'
        _ < β⁻¹ * ‖θ‖ ^ 2 * (ε * β / (‖θ‖ ^ 2 + 1)) := by gcongr
        _ = ε * (‖θ‖ ^ 2 / (‖θ‖ ^ 2 + 1)) := by field_simp [hβ.ne']
        _ ≤ ε * 1 := mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).2 (by linarith)) hε.le
        _ = ε := mul_one _
    have hH_cont : Continuous H :=
      (continuous_iff_continuousAt.2 fun t ↦ (hq_deriv t).continuousAt).add
        ((continuous_const.sub continuous_id).mul hq'_cont) |>.add
        (((continuous_const.sub continuous_id).pow 2).const_mul _)
    have hH_deriv_nonpos : ∀ t ∈ Set.Icc (0 : ℝ) 1, y - t • θ ≠ 0 →
        ∃ dH : ℝ, HasDerivAt H dH t ∧ dH ≤ 0 := fun t ht hy_t ↦ by
      obtain ⟨Jinv, hJinv_eq, hg_deriv⟩ := hasFDerivAt_gradient_potential_regF2 hp hβ hy_t
      have hline : HasDerivAt (fun τ : ℝ ↦ y - τ • θ) (-θ) t := by
        rw [hasDerivAt_iff_tendsto]
        have hzero : (fun τ : ℝ ↦ ‖τ - t‖⁻¹ * ‖(y - τ • θ) - (y - t • θ) - (τ - t) • (-θ)‖) =
            fun _ ↦ 0 := by
          ext τ
          rw [show (y - τ • θ) - (y - t • θ) - (τ - t) • (-θ) = 0 by module, norm_zero, mul_zero]
        rw [hzero]; exact tendsto_const_nhds
      have hq'_d : HasDerivAt q' (-(⟪(β⁻¹ • Jinv) (-θ), θ⟫_ℝ)) t := by
        have hc := ((innerSL ℝ θ).hasFDerivAt.comp_hasDerivAt t
          (hg_deriv.comp_hasDerivAt t hline)).neg
        have hfun : (-(innerSL ℝ θ : EuclideanSpace ℝ (Fin d) → ℝ) ∘
            gradient (potential (regF2 p) β) ∘ fun τ ↦ y - τ • θ) = q' := by
          ext τ; simp [q', g, Φ, Function.comp_def]
        rw [hfun] at hc
        exact hc.congr_deriv (by simp [real_inner_comm])
      set x_t := g (y - t • θ)
      have hx_mem : x_t ∈ interior (lpBall d p) :=
        (gradF2_eq_of_gradient_potential_regF2 hp hβ (y - t • θ)).1
      have hx0 : x_t ≠ 0 :=
        fun h0 ↦ hy_t ((gradF2_eq_of_gradient_potential_regF2 hp hβ (y - t • θ)).2.2.1 h0)
      set w : EuclideanSpace ℝ (Fin d) := (-s⁻¹) • θ
      have hw_norm : supportFun p w = 1 := by
        rw [supportFun_smul hp1, abs_neg, abs_of_pos (inv_pos.2 hs_pos), inv_mul_cancel₀ hs_pos.ne']
      have hc := hcurv hx0 hx_mem hw_norm
      have hquad_eq : ⟪(β⁻¹ • Jinv) (-θ), θ⟫_ℝ =
          -(β⁻¹ * s ^ 2 * (w.ofLp ⬝ᵥ ((quadHessianF2 p x_t)⁻¹ *ᵥ w.ofLp))) := by
        have hθw : θ = (-s) • w := by simp [w, smul_smul, hs_pos.ne']
        rw [smul_apply, inner_smul_left, RCLike.conj_to_real, hJinv_eq, PiLp.inner_apply]
        have hmul : ∀ i : Fin d, (((quadHessianF2 p x_t)⁻¹ *ᵥ (-θ).ofLp) i) =
            s * (((quadHessianF2 p x_t)⁻¹ *ᵥ w.ofLp) i) := fun i ↦ by
          have hneg : (-θ).ofLp = s • w.ofLp := by
            ext j; simp [hθw, Pi.smul_apply, smul_eq_mul]
          rw [hneg, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
        calc β⁻¹ * ∑ i : Fin d, ⟪((quadHessianF2 p x_t)⁻¹ *ᵥ (-θ).ofLp) i, θ.ofLp i⟫_ℝ
            = ∑ i : Fin d,
                β⁻¹ * ((s * (((quadHessianF2 p x_t)⁻¹ *ᵥ w.ofLp) i)) * (-s * w.ofLp i)) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [RCLike.inner_apply, conj_trivial, hmul i, hθw]
              simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
              ring
          _ = -(β⁻¹ * s ^ 2 * (w.ofLp ⬝ᵥ ((quadHessianF2 p x_t)⁻¹ *ᵥ w.ofLp))) := by
              rw [dotProduct, Finset.mul_sum, ← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun i _ ↦ by ring
      set q'' := β⁻¹ * s ^ 2 * (w.ofLp ⬝ᵥ ((quadHessianF2 p x_t)⁻¹ *ᵥ w.ofLp))
      have hq'_d' : HasDerivAt q' q'' t := by
        rw [hquad_eq, neg_neg] at hq'_d; exact hq'_d
      have hlin_eq : (1 - primalNorm p x_t) +
          primalNorm p x_t * (1 - ⟪(primalNorm p x_t)⁻¹ • x_t, w⟫_ℝ) = s⁻¹ * z t := by
        have hρ_pos : 0 < primalNorm p x_t := by
          rw [primalNorm_apply]
          exact (Convex.lpVecNorm_pos_iff (by linarith) x_t.ofLp).2 fun h ↦
            hx0 (WithLp.ofLp_injective 2 h)
        calc (1 - primalNorm p x_t) + primalNorm p x_t * (1 - ⟪(primalNorm p x_t)⁻¹ • x_t, w⟫_ℝ)
            = 1 - ⟪x_t, w⟫_ℝ := by
              rw [inner_smul_left, RCLike.conj_to_real]; field_simp [hρ_pos.ne']; ring
          _ = 1 - (-s⁻¹) * ⟪x_t, θ⟫_ℝ := by simp [w, inner_smul_right]
          _ = s⁻¹ * (s + ⟪x_t, θ⟫_ℝ) := by field_simp [hs_pos.ne']; ring
          _ = s⁻¹ * z t := by dsimp [z, q', x_t]; ring
      have hq''_le : q'' ≤ 2 * κ * (s / β) * z 0 := by
        calc q'' = β⁻¹ * s ^ 2 * (w.ofLp ⬝ᵥ ((quadHessianF2 p x_t)⁻¹ *ᵥ w.ofLp)) := rfl
          _ ≤ β⁻¹ * s ^ 2 * (2 * κ * (s⁻¹ * z t)) := by
              rw [hlin_eq] at hc; exact mul_le_mul_of_nonneg_left hc (by positivity)
          _ = 2 * κ * (s / β) * z t := by field_simp [hs_pos.ne', hβ.ne']
          _ ≤ 2 * κ * (s / β) * z 0 :=
              mul_le_mul_of_nonneg_left (hz_anti ht.1) (by positivity)
      have h1mt : HasDerivAt (fun τ : ℝ ↦ 1 - τ) (-1) t := by
        rw [show (fun τ : ℝ ↦ 1 - τ) = (fun τ ↦ 1 + -τ) from funext fun _ ↦ sub_eq_add_neg _ _]
        exact (hasDerivAt_id t).neg.const_add 1
      have hd1 : HasDerivAt (fun τ : ℝ ↦ (1 - τ) * q' τ) (-q' t + (1 - t) * q'' ) t :=
        (h1mt.mul hq'_d').congr_deriv (by ring)
      have hd2 : HasDerivAt (fun τ : ℝ ↦ κ * (s / β) * z 0 * (1 - τ) ^ 2)
          (-(2 * κ * (s / β) * z 0 * (1 - t))) t :=
        ((h1mt.pow 2).const_mul (κ * (s / β) * z 0)).congr_deriv (by ring)
      have hdH : HasDerivAt H ((1 - t) * (q'' - 2 * κ * (s / β) * z 0)) t :=
        ((hq_deriv t).add hd1 |>.add hd2).congr_deriv (by ring)
      exact ⟨_, hdH, mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 ht.2) (sub_nonpos.2 hq''_le)⟩
    have hH_anti_seg : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 →
        (∀ t ∈ Set.Ioo a b, y - t • θ ≠ 0) → H b ≤ H a := by
      intro a b ha hab hb hno
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact le_rfl
      · have hant : AntitoneOn H (Set.Icc a b) := by
          refine antitoneOn_of_deriv_nonpos (convex_Icc a b)
            hH_cont.continuousOn (fun t ht ↦ ?_) fun t ht ↦ ?_
          · rw [interior_Icc] at ht
            obtain ⟨dH, hdH, _⟩ := hH_deriv_nonpos t ⟨ha.trans ht.1.le, ht.2.le.trans hb⟩
              (hno t ht)
            exact hdH.differentiableAt.differentiableWithinAt
          · rw [interior_Icc] at ht
            obtain ⟨dH, hdH, hdle⟩ := hH_deriv_nonpos t ⟨ha.trans ht.1.le, ht.2.le.trans hb⟩
              (hno t ht)
            rw [hdH.deriv]
            exact hdle
        exact hant (left_mem_Icc.2 hab) (right_mem_Icc.2 hab) hab
    have hH_le : H 1 ≤ H 0 := by
      by_cases hex : ∃ t₀ ∈ Set.Ioo (0 : ℝ) 1, y - t₀ • θ = 0
      · obtain ⟨t₀, ht₀, hy₀⟩ := hex
        have hno1 : ∀ t ∈ Set.Ioo (0 : ℝ) t₀, y - t • θ ≠ 0 := fun t ht h ↦ by
          have : (t₀ - t) • θ = 0 := by
            calc (t₀ - t) • θ = (y - t • θ) - (y - t₀ • θ) := by module
              _ = 0 := by rw [h, hy₀, sub_self]
          exact ht.2.ne ((sub_eq_zero.1 ((smul_eq_zero.1 this).resolve_right hθ_ne)).symm)
        have hno2 : ∀ t ∈ Set.Ioo t₀ (1 : ℝ), y - t • θ ≠ 0 := fun t ht h ↦ by
          have : (t - t₀) • θ = 0 := by
            calc (t - t₀) • θ = (y - t₀ • θ) - (y - t • θ) := by module
              _ = 0 := by rw [hy₀, h, sub_self]
          exact ht.1.ne ((sub_eq_zero.1 ((smul_eq_zero.1 this).resolve_right hθ_ne)).symm)
        exact (hH_anti_seg t₀ 1 ht₀.1.le ht₀.2.le le_rfl hno2).trans
          (hH_anti_seg 0 t₀ le_rfl ht₀.1.le ht₀.2.le hno1)
      · push Not at hex
        exact hH_anti_seg 0 1 le_rfl zero_le_one le_rfl hex
    have hH1 : H 1 = Φ (y - θ) := by simp [H, q]
    have hH0 : H 0 = Φ y - ⟪g y, θ⟫_ℝ + κ * (s / β) * shiftedLoss p (g y) θ := by
      simp [H, q, q', sub_eq_add_neg, hz_eq0]
    have hdiv : bregmanDiv Φ (y - θ) y = Φ (y - θ) - Φ y + ⟪g y, θ⟫_ℝ := by
      rw [bregmanDiv_apply, show y - θ - y = -θ by abel, inner_neg_right]; ring
    rw [show Φ = potential (regF2 p) β from rfl] at hdiv
    rw [show g = gradient (potential (regF2 p) β) from rfl] at hH0 hdiv
    linarith

end QuadReduction

/-! ### 4. Dual Norm Strong Convexity (`lem:dual-convexity`) & Uniform Constant `tildeKappa p` -/

section DualConvexityAndTildeKappa

/-- Lemma `lem:dual-convexity` (quadratic part): for `2 ≤ p` and `r = dualExp p`,
`((r - 1) / 2) * h(v' - v)^2 ≤ D_G(v', v)` where `G(v) = h(v)^2 / 2`. -/
theorem dual_halfNormSq_bregman_ge {d : ℕ} {p : ℝ} (hp : 2 ≤ p)
    (v v' : EuclideanSpace ℝ (Fin d)) :
    ((dualExp p - 1) / 2) * supportFun p (v' - v) ^ 2 ≤
      Convex.lpHalfNormSq (dualExp p) v'.ofLp - Convex.lpHalfNormSq (dualExp p) v.ofLp -
        ∑ i : Fin d, Convex.lpHalfNormSqGrad (dualExp p) v.ofLp i * (v'.ofLp i - v.ofLp i) := by
  obtain ⟨hr1, hr2⟩ := one_lt_dualExp_le_two hp
  simpa only [supportFun_apply, WithLp.ofLp_sub] using
    Convex.lpHalfNormSq_bregman_ge hr1 hr2 v.ofLp v'.ofLp

/-- Lemma `lem:dual-convexity` (unit sphere form `eq:dual-convexity`): for `2 ≤ p` and
`h(v) = h(v') = 1`, `‖v' - v‖_2^2 ≤ h(v' - v)^2 ≤ 2 * (p - 1) * supportBregman p v' v`. -/
theorem dual_sphere_bregman_ge {d : ℕ} {p : ℝ} (hp : 2 ≤ p)
    {v v' : EuclideanSpace ℝ (Fin d)} (hv : supportFun p v = 1) (hv' : supportFun p v' = 1) :
    ‖v' - v‖ ^ 2 ≤ supportFun p (v' - v) ^ 2 ∧
      supportFun p (v' - v) ^ 2 ≤ 2 * (p - 1) * supportBregman p v' v := by
  have hp1 : 1 < p := by linarith
  obtain ⟨hr1, _⟩ := one_lt_dualExp_le_two hp
  have h1 : ‖v' - v‖ ^ 2 ≤ supportFun p (v' - v) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_le_supportFun hp (v' - v)) 2
  have hbg := dual_halfNormSq_bregman_ge hp v v'
  have hG1 : Convex.lpHalfNormSq (dualExp p) v'.ofLp = 1 / 2 := by
    rw [Convex.lpHalfNormSq_apply, ← supportFun_apply, hv', one_pow]
  have hG0 : Convex.lpHalfNormSq (dualExp p) v.ofLp = 1 / 2 := by
    rw [Convex.lpHalfNormSq_apply, ← supportFun_apply, hv, one_pow]
  have hgrad : ∑ i : Fin d, Convex.lpHalfNormSqGrad (dualExp p) v.ofLp i * (v'.ofLp i - v.ofLp i) =
      ⟪ftlSelect p v, v' - v⟫_ℝ := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [RCLike.inner_apply, conj_trivial, PiLp.sub_apply, Convex.lpHalfNormSqGrad_apply,
      ← supportFun_apply, hv, one_mul, ftlSelect_apply, WithLp.ofLp_toLp, mul_comm]
  have hv_in : ⟪ftlSelect p v, v⟫_ℝ = 1 := by
    rw [← hv, supportFun_apply, ftlSelect_apply, PiLp.inner_apply]
    have hsum := Convex.inner_lpVecNormGrad_self (dualExp_holderConjugate hp1).symm.pos v.ofLp
    simpa only [RCLike.inner_apply, conj_trivial, WithLp.ofLp_toLp, mul_comm] using hsum
  have hsb : supportBregman p v' v = 1 - ⟪ftlSelect p v, v'⟫_ℝ := by
    rw [supportBregman_apply, hv']
  rw [hG1, hG0, hgrad, inner_sub_right, hv_in] at hbg
  have hbg' : ((dualExp p - 1) / 2) * supportFun p (v' - v) ^ 2 ≤ supportBregman p v' v := by
    linarith
  have hrp : 2 / (dualExp p - 1) = 2 * (p - 1) := by
    rw [dualExp_apply]; field_simp [show p - 1 ≠ 0 by linarith]; ring
  have hmul : supportFun p (v' - v) ^ 2 ≤ (2 / (dualExp p - 1)) * supportBregman p v' v := by
    have hrpos : 0 < (dualExp p - 1) / 2 := div_pos (sub_pos.2 hr1) zero_lt_two
    calc supportFun p (v' - v) ^ 2
        = ((dualExp p - 1) / 2)⁻¹ * (((dualExp p - 1) / 2) * supportFun p (v' - v) ^ 2) := by
          field_simp [hrpos.ne']
      _ ≤ ((dualExp p - 1) / 2)⁻¹ * supportBregman p v' v := by gcongr
      _ = (2 / (dualExp p - 1)) * supportBregman p v' v := by field_simp
  rw [hrp] at hmul
  exact ⟨h1, hmul⟩

/-- Reverse duality `ftlSelect p (primalNormGrad p x) = (primalNorm p x)⁻¹ • x` for `x ≠ 0`,
`1 < p`. -/
theorem ftlSelect_primalNormGrad {d : ℕ} {p : ℝ} (hp : 1 < p)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    ftlSelect p (primalNormGrad p x) = (primalNorm p x)⁻¹ • x := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hρ_pos : 0 < primalNorm p x := by
    rw [primalNorm_apply]
    exact (Convex.lpVecNorm_pos_iff hp0 x.ofLp).2 fun h ↦ hx (WithLp.ofLp_injective 2 h)
  have hv_n : supportFun p (primalNormGrad p x) = 1 := supportFun_primalNormGrad_eq_one hp hx
  have hr := dualExp_holderConjugate hp
  ext i
  rw [ftlSelect_apply, WithLp.ofLp_toLp, Convex.lpVecNormGrad_apply, ← supportFun_apply, hv_n,
    Real.one_rpow, div_one, primalNormGrad_apply, WithLp.ofLp_toLp, Convex.lpVecNormGrad_apply,
    ← primalNorm_apply, Convex.lpPowerDeriv_eq_sign_mul, Convex.lpPowerDeriv_eq_sign_mul,
    WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  rcases lt_trichotomy (x.ofLp i) 0 with hi | hi0 | hi
  · have hvneg : Real.sign (x.ofLp i) * |x.ofLp i| ^ (p - 1) / primalNorm p x ^ (p - 1) < 0 := by
      rw [Real.sign_of_neg hi, neg_one_mul, neg_div]
      exact neg_neg_of_pos (div_pos (Real.rpow_pos_of_pos (abs_pos.2 hi.ne) _)
        (Real.rpow_pos_of_pos hρ_pos _))
    rw [Real.sign_of_neg hvneg, Real.sign_of_neg hi, abs_div, abs_mul, abs_neg, abs_one,
      one_mul, abs_of_pos (Real.rpow_pos_of_pos (abs_pos.2 hi.ne) _),
      abs_of_pos (Real.rpow_pos_of_pos hρ_pos _),
      Real.div_rpow (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg hρ_pos.le _),
      ← Real.rpow_mul (abs_nonneg _), ← Real.rpow_mul hρ_pos.le,
      show (p - 1) * (dualExp p - 1) = 1 by
        rw [dualExp_apply]; field_simp [show p - 1 ≠ 0 by linarith]; ring,
      Real.rpow_one, Real.rpow_one, abs_of_neg hi]
    ring
  · simp [hi0, show p - 1 ≠ 0 by linarith, show dualExp p - 1 ≠ 0 by linarith [hr.symm.lt]]
  · have hvpos : 0 < Real.sign (x.ofLp i) * |x.ofLp i| ^ (p - 1) / primalNorm p x ^ (p - 1) := by
      rw [Real.sign_of_pos hi, one_mul]
      exact div_pos (Real.rpow_pos_of_pos (abs_pos.2 hi.ne') _) (Real.rpow_pos_of_pos hρ_pos _)
    rw [Real.sign_of_pos hvpos, Real.sign_of_pos hi, abs_div, abs_mul, abs_one, one_mul,
      one_mul, abs_of_pos (Real.rpow_pos_of_pos (abs_pos.2 hi.ne') _),
      abs_of_pos (Real.rpow_pos_of_pos hρ_pos _),
      Real.div_rpow (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg hρ_pos.le _),
      ← Real.rpow_mul (abs_nonneg _), ← Real.rpow_mul hρ_pos.le,
      show (p - 1) * (dualExp p - 1) = 1 by
        rw [dualExp_apply]; field_simp [show p - 1 ≠ 0 by linarith]; ring,
      Real.rpow_one, Real.rpow_one, abs_of_pos hi]
    ring

/-- Properties of `tildeKappa p`: `1 ≤ tildeKappa p < p` (`2 ≤ p`) and
`min η⁻¹ (1 + 2(p - 1) / ρ) ≤ 2 * tildeKappa p` for `ρ ∈ (0, 1)`, `η = 1 - ρ`. -/
theorem tildeKappa_bounds {p : ℝ} (hp : 2 ≤ p) :
    1 ≤ tildeKappa p ∧ tildeKappa p < p ∧
      ∀ {ρ : ℝ}, 0 < ρ → ρ < 1 → min (1 - ρ)⁻¹ (1 + 2 * (p - 1) / ρ) ≤ 2 * tildeKappa p := by
  have hp_pos : 0 < p := by linarith
  have hsq_pos : 0 < p ^ 2 - 1 := by nlinarith
  have hsqrt_lt : Real.sqrt (p ^ 2 - 1) < p := by
    rw [Real.sqrt_lt' hp_pos]; linarith
  have hsqrt_ge : 1 < Real.sqrt (p ^ 2 - 1) := by
    rw [Real.lt_sqrt (zero_le_one)]; nlinarith
  refine ⟨by rw [tildeKappa_apply]; linarith, by rw [tildeKappa_apply]; linarith, ?_⟩
  intro ρ hρ0 hρ1
  set r0 := 1 - p + Real.sqrt (p ^ 2 - 1)
  have hquad : (2 * tildeKappa p) * (1 - r0) = 1 ∧ (2 * tildeKappa p) * r0 = 2 * (p - 1) + r0 := by
    have hmul1 : (p + Real.sqrt (p ^ 2 - 1)) * (p - Real.sqrt (p ^ 2 - 1)) = 1 := by
      rw [← sq_sub_sq, Real.sq_sqrt hsq_pos.le]; ring
    rw [tildeKappa_apply]
    constructor <;> [linarith; linarith]
  have h2tk : 2 * tildeKappa p = p + Real.sqrt (p ^ 2 - 1) := by rw [tildeKappa_apply]; ring
  have h1mr0 : 0 < 1 - r0 := by dsimp [r0]; linarith
  have hr0_pos : 0 < r0 := by
    dsimp [r0]
    have : p - 1 < Real.sqrt (p ^ 2 - 1) := by
      rw [Real.lt_sqrt (by linarith)]; nlinarith
    linarith
  rcases le_or_gt r0 ρ with hle | hgt
  · refine min_le_of_right_le ?_
    calc 1 + 2 * (p - 1) / ρ ≤ 1 + 2 * (p - 1) / r0 := by
          gcongr; linarith
      _ = 2 * tildeKappa p := by
          field_simp [hr0_pos.ne']; linarith [hquad.2]
  · refine min_le_of_left_le ?_
    have hη_pos : 0 < 1 - ρ := sub_pos.2 hρ1
    calc (1 - ρ)⁻¹ ≤ (1 - r0)⁻¹ := inv_anti₀ h1mr0 (by linarith)
      _ = 2 * tildeKappa p := by field_simp [h1mr0.ne']; linarith [hquad.1]

/-- Interior uniform curvature bound: for `2 ≤ p`, nonzero `x ∈ interior (lpBall d p)`,
and `supportFun p w = 1`, `wᵀ J(x)⁻¹ w ≤ 2 * tildeKappa p * (η + ρ * ω)`. -/
theorem quadHessianF2_inv_uniform_le {d : ℕ} {p : ℝ} (hp : 2 ≤ p)
    {x w : EuclideanSpace ℝ (Fin d)} (hx0 : x ≠ 0) (hx : x ∈ interior (lpBall d p))
    (hw : supportFun p w = 1) :
    w.ofLp ⬝ᵥ ((quadHessianF2 p x)⁻¹ *ᵥ w.ofLp) ≤
      2 * tildeKappa p * ((1 - primalNorm p x) +
        primalNorm p x * (1 - ⟪(primalNorm p x)⁻¹ • x, w⟫_ℝ)) := by
  have hp1 : 1 < p := by linarith
  have hp0 : 0 < p := zero_lt_one.trans hp1
  set ρ := primalNorm p x
  set η := 1 - ρ
  set u := ρ⁻¹ • x
  set v := primalNormGrad p x
  set ω := 1 - ⟪u, w⟫_ℝ
  have hρ_pos : 0 < ρ := by
    dsimp [ρ]; rw [primalNorm_apply]
    exact (Convex.lpVecNorm_pos_iff hp0 x.ofLp).2 fun h ↦ hx0 (WithLp.ofLp_injective 2 h)
  have hρ_lt1 : ρ < 1 := (mem_interior_lpBall_iff hp0).1 hx
  have hη_pos : 0 < η := sub_pos.2 hρ_lt1
  have hv1 : supportFun p v = 1 := supportFun_primalNormGrad_eq_one hp1 hx0
  have hfu : ftlSelect p v = u := ftlSelect_primalNormGrad hp1 hx0
  have hω_eq : supportBregman p w v = ω := by
    rw [supportBregman_apply, hw, hfu]
  have hω_nn : 0 ≤ ω := by rw [← hω_eq]; exact supportBregman_nonneg hp1 w v
  have hdiff_sq : ‖w - v‖ ^ 2 ≤ 2 * (p - 1) * ω := by
    rw [← hω_eq]
    exact (dual_sphere_bregman_ge hp hv1 hw).1.trans (dual_sphere_bregman_ge hp hv1 hw).2
  have hJ_wv := (quadHessianF2_inv_bounds hp hx0 hx (w - v))
  have hJ_v := (quadHessianF2_inv_bounds hp hx0 hx v)
  have hJ_w := (quadHessianF2_inv_bounds hp hx0 hx w)
  have htri : Real.sqrt (w.ofLp ⬝ᵥ ((quadHessianF2 p x)⁻¹ *ᵥ w.ofLp)) ≤
      Real.sqrt (2 * (p - 1) * ω) + Real.sqrt η := by
    have hpd := quadHessianF2_posDef hp hx0 hx
    have hsym := quadHessianF2_inv_isSymm hp hx0 hx
    set M := (quadHessianF2 p x)⁻¹
    have hcs : ((w - v).ofLp ⬝ᵥ (M *ᵥ v.ofLp)) ^ 2 ≤
        ((w - v).ofLp ⬝ᵥ (M *ᵥ (w - v).ofLp)) * (v.ofLp ⬝ᵥ (M *ᵥ v.ofLp)) := by
      have hmin : ∀ t : ℝ, 0 ≤ (w - v).ofLp ⬝ᵥ (M *ᵥ (w - v).ofLp) +
          2 * t * ((w - v).ofLp ⬝ᵥ (M *ᵥ v.ofLp)) + t ^ 2 * (v.ofLp ⬝ᵥ (M *ᵥ v.ofLp)) := by
        intro t
        have hnn := (quadHessianF2_inv_bounds hp hx0 hx ((w - v) + t • v)).1
        have hsym_eq : v.ofLp ⬝ᵥ (M *ᵥ (w - v).ofLp) = (w - v).ofLp ⬝ᵥ (M *ᵥ v.ofLp) := by
          rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsym.eq]
        have hexp : ((w - v) + t • v).ofLp ⬝ᵥ (M *ᵥ ((w - v) + t • v).ofLp) =
            (w - v).ofLp ⬝ᵥ (M *ᵥ (w - v).ofLp) + 2 * t * ((w - v).ofLp ⬝ᵥ (M *ᵥ v.ofLp)) +
              t ^ 2 * (v.ofLp ⬝ᵥ (M *ᵥ v.ofLp)) := by
          simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Matrix.mulVec_add, Matrix.mulVec_smul,
            dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul]
          rw [hsym_eq]; ring
        linarith
      by_cases hA : v.ofLp ⬝ᵥ (M *ᵥ v.ofLp) = 0
      · have hB0 : (w - v).ofLp ⬝ᵥ (M *ᵥ v.ofLp) = 0 := by
          by_contra hB
          set A := (w - v).ofLp ⬝ᵥ (M *ᵥ (w - v).ofLp)
          set B := (w - v).ofLp ⬝ᵥ (M *ᵥ v.ofLp)
          set t := -(A + 1) / (2 * B)
          have hmt := hmin t
          rw [hA, mul_zero, add_zero] at hmt
          have halg : 2 * t * B = -(A + 1) := by dsimp [t]; field_simp [hB]
          linarith
        rw [hA, hB0]; simp
      · have hA_pos : 0 < v.ofLp ⬝ᵥ (M *ᵥ v.ofLp) := lt_of_le_of_ne hJ_v.1 (Ne.symm hA)
        have hval := hmin (-((w - v).ofLp ⬝ᵥ (M *ᵥ v.ofLp)) / (v.ofLp ⬝ᵥ (M *ᵥ v.ofLp)))
        have hmul := mul_le_mul_of_nonneg_right hval hA_pos.le
        have halg : (((w - v).ofLp ⬝ᵥ (M *ᵥ (w - v).ofLp)) +
            2 * (-((w - v).ofLp ⬝ᵥ (M *ᵥ v.ofLp)) / (v.ofLp ⬝ᵥ (M *ᵥ v.ofLp))) *
              ((w - v).ofLp ⬝ᵥ (M *ᵥ v.ofLp)) +
            (-((w - v).ofLp ⬝ᵥ (M *ᵥ v.ofLp)) / (v.ofLp ⬝ᵥ (M *ᵥ v.ofLp))) ^ 2 *
              (v.ofLp ⬝ᵥ (M *ᵥ v.ofLp))) * (v.ofLp ⬝ᵥ (M *ᵥ v.ofLp)) =
            ((w - v).ofLp ⬝ᵥ (M *ᵥ (w - v).ofLp)) * (v.ofLp ⬝ᵥ (M *ᵥ v.ofLp)) -
              ((w - v).ofLp ⬝ᵥ (M *ᵥ v.ofLp)) ^ 2 := by
          field_simp [hA_pos.ne']; ring
        linarith
    have hsplit : w.ofLp ⬝ᵥ (M *ᵥ w.ofLp) =
        (w - v).ofLp ⬝ᵥ (M *ᵥ (w - v).ofLp) + 2 * ((w - v).ofLp ⬝ᵥ (M *ᵥ v.ofLp)) +
          v.ofLp ⬝ᵥ (M *ᵥ v.ofLp) := by
      have hsym_eq : v.ofLp ⬝ᵥ (M *ᵥ (w - v).ofLp) = (w - v).ofLp ⬝ᵥ (M *ᵥ v.ofLp) := by
        rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsym.eq]
      have hw_eq : w.ofLp = (w - v).ofLp + v.ofLp := by ext i; simp
      rw [hw_eq, Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct]
      linarith
    have hrt_le : w.ofLp ⬝ᵥ (M *ᵥ w.ofLp) ≤
        (Real.sqrt ((w - v).ofLp ⬝ᵥ (M *ᵥ (w - v).ofLp)) +
          Real.sqrt (v.ofLp ⬝ᵥ (M *ᵥ v.ofLp))) ^ 2 := by
      have hcs_rt : (w - v).ofLp ⬝ᵥ (M *ᵥ v.ofLp) ≤
          Real.sqrt ((w - v).ofLp ⬝ᵥ (M *ᵥ (w - v).ofLp)) *
            Real.sqrt (v.ofLp ⬝ᵥ (M *ᵥ v.ofLp)) :=
        (le_abs_self _).trans (by
          rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul hJ_wv.1]
          exact Real.sqrt_le_sqrt hcs)
      rw [add_sq, Real.sq_sqrt hJ_wv.1, Real.sq_sqrt hJ_v.1]
      linarith
    calc Real.sqrt (w.ofLp ⬝ᵥ (M *ᵥ w.ofLp))
        ≤ Real.sqrt ((w - v).ofLp ⬝ᵥ (M *ᵥ (w - v).ofLp)) +
            Real.sqrt (v.ofLp ⬝ᵥ (M *ᵥ v.ofLp)) :=
          (Real.sqrt_le_sqrt hrt_le).trans_eq (Real.sqrt_sq (by positivity))
      _ ≤ Real.sqrt (‖w - v‖ ^ 2) + Real.sqrt η := by
          gcongr <;> [exact hJ_wv.2.1; exact hJ_v.2.2]
      _ ≤ Real.sqrt (2 * (p - 1) * ω) + Real.sqrt η := by gcongr
  have h1_bd : w.ofLp ⬝ᵥ ((quadHessianF2 p x)⁻¹ *ᵥ w.ofLp) ≤
      (1 + 2 * (p - 1) / ρ) * (η + ρ * ω) := by
    have hsq1 : w.ofLp ⬝ᵥ ((quadHessianF2 p x)⁻¹ *ᵥ w.ofLp) ≤
        (Real.sqrt (2 * (p - 1) * ω) + Real.sqrt η) ^ 2 := by
      calc w.ofLp ⬝ᵥ ((quadHessianF2 p x)⁻¹ *ᵥ w.ofLp)
          = Real.sqrt (w.ofLp ⬝ᵥ ((quadHessianF2 p x)⁻¹ *ᵥ w.ofLp)) ^ 2 :=
            (Real.sq_sqrt hJ_w.1).symm
        _ ≤ (Real.sqrt (2 * (p - 1) * ω) + Real.sqrt η) ^ 2 :=
            pow_le_pow_left₀ (Real.sqrt_nonneg _) htri 2
    have hcs_alg : (Real.sqrt (2 * (p - 1) * ω) + Real.sqrt η) ^ 2 ≤
        (1 + 2 * (p - 1) / ρ) * (η + ρ * ω) := by
      have hdiff : (1 + 2 * (p - 1) / ρ) * (η + ρ * ω) -
          (Real.sqrt (2 * (p - 1) * ω) + Real.sqrt η) ^ 2 =
          (Real.sqrt ((2 * (p - 1) / ρ) * η) - Real.sqrt (ρ * ω)) ^ 2 := by
        have h2l : 2 * Real.sqrt (2 * (p - 1) * ω) * Real.sqrt η =
            2 * Real.sqrt (2 * (p - 1) * ω * η) := by
          rw [mul_assoc, (Real.sqrt_mul (by positivity) η).symm]
        have h2r : 2 * Real.sqrt ((2 * (p - 1) / ρ) * η) * Real.sqrt (ρ * ω) =
            2 * Real.sqrt (2 * (p - 1) * ω * η) := by
          rw [mul_assoc, ← Real.sqrt_mul (by positivity)]
          congr 2; field_simp [hρ_pos.ne']
        rw [add_sq, sub_sq, Real.sq_sqrt (by positivity), Real.sq_sqrt hη_pos.le,
          Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), h2l, h2r]
        have hr1 : (1 + 2 * (p - 1) / ρ) * (η + ρ * ω) =
            η + 2 * (p - 1) * ω + (2 * (p - 1) / ρ) * η + ρ * ω := by
          field_simp [hρ_pos.ne']; ring
        linarith
      linarith [sq_nonneg (Real.sqrt ((2 * (p - 1) / ρ) * η) - Real.sqrt (ρ * ω))]
    exact hsq1.trans hcs_alg
  have h2_bd : w.ofLp ⬝ᵥ ((quadHessianF2 p x)⁻¹ *ᵥ w.ofLp) ≤ 1 := by
    calc w.ofLp ⬝ᵥ ((quadHessianF2 p x)⁻¹ *ᵥ w.ofLp) ≤ ‖w‖ ^ 2 := hJ_w.2.1
      _ ≤ supportFun p w ^ 2 := pow_le_pow_left₀ (norm_nonneg w) (norm_le_supportFun hp w) 2
      _ = 1 := by rw [hw, one_pow]
  have hη_plus_nn : 0 ≤ η + ρ * ω := by positivity
  have h_left : w.ofLp ⬝ᵥ ((quadHessianF2 p x)⁻¹ *ᵥ w.ofLp) ≤ η⁻¹ * (η + ρ * ω) := by
    have : (1 : ℝ) ≤ η⁻¹ * (η + ρ * ω) := by
      rw [inv_mul_eq_div, one_le_div hη_pos]
      linarith [mul_nonneg hρ_pos.le hω_nn]
    calc w.ofLp ⬝ᵥ ((quadHessianF2 p x)⁻¹ *ᵥ w.ofLp) ≤ 1 := h2_bd
      _ ≤ η⁻¹ * (η + ρ * ω) := this
      _ = η⁻¹ * (η + ρ * ω) := rfl
  have h_min : min η⁻¹ (1 + 2 * (p - 1) / ρ) * (η + ρ * ω) =
      min (η⁻¹ * (η + ρ * ω)) ((1 + 2 * (p - 1) / ρ) * (η + ρ * ω)) :=
    min_mul_of_nonneg _ _ hη_plus_nn
  have h_le_min : w.ofLp ⬝ᵥ ((quadHessianF2 p x)⁻¹ *ᵥ w.ofLp) ≤
      min η⁻¹ (1 + 2 * (p - 1) / ρ) * (η + ρ * ω) := by
    rw [h_min]; exact le_min h_left h1_bd
  exact h_le_min.trans (mul_le_mul_of_nonneg_right
    ((tildeKappa_bounds hp).2.2 hρ_pos hρ_lt1) hη_plus_nn)

/-- Uniform interior quadratic stability: `regF2 p` is `(2, tildeKappa p)`-shifted-loss stable
for `2 ≤ p`. -/
theorem isShiftedLossStable_regF2_tilde {d : ℕ} {p : ℝ} (hp : 2 ≤ p) :
    IsShiftedLossStable (d := d) p 2 (tildeKappa p) (regF2 p) :=
  quad_reduction hp (by linarith [(tildeKappa_bounds hp).1])
    (fun hx0 hx hw ↦ quadHessianF2_inv_uniform_le hp hx0 hx hw)

end DualConvexityAndTildeKappa

end Papers.arxiv_2610_36097

