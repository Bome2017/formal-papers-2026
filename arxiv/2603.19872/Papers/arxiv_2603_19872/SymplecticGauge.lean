module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Serge Tabachnikov, "On continuous 2-frieze
   patterns", arXiv:2603.19872, https://arxiv.org/abs/2603.19872. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_19872.Defs
public import Papers.arxiv_2603_19872.SymplecticCore
public import Papers.arxiv_2603_19872.ProjectiveCurves
public import Papers.arxiv_2603_19872.ClosedFriezeCorrespondence

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Flag Normalization, Unimodular Tangent Vectors, and $\mathfrak{sl}_3$ Gauge Slice

Formalizes the first two parts of Section 5 (`\label{sect:symp}`, lines 696–721 and 831–843) of
Serge Tabachnikov's *On continuous 2-frieze patterns* (`arXiv:2603.19872`): basepoint flag
normalization at $x = 0$, positivity of the disconjugate solution basis $(y_1, W)$ along $y = 0$,
the unimodular tangent space of closed unimodular lifts, smooth 1-parameter curve realizations, and
the unique $\mathfrak{sl}_3(\mathbb{R})$ gauge-slice decomposition. All results are proved
unconditionally under standard Lean axioms.

## Main declarations

* Coordinate and matrix calculus: `deriv_coord`, `deriv_deriv_coord`, `contDiff_mulVec_const3`,
  `deriv_mulVec_const3`, `iterate_deriv_sl3_smul_any`, `periodic_deriv3`, `contDiff_det3_any`.
* Flag normalization & positive basis: `IsFlagNormalizedLift3`, `flagMatrix3`, `frameMatrix3`,
  `flagNormMatrix`, `flagNormSL3`, `existsUnique_sl3_flagNormalized`,
  `dualLift3_zero_of_isFlagNormalizedLift3`, `tilingFromCurves_slice_zero_eq_y1`,
  `tilingFromCurves_dual_slice_zero_eq_planarWronskian`, `y1_pos_of_isConvex_isFlagNormalized`,
  `planarWronskian_pos_of_isConvex_isFlagNormalized`,
  `exists_positive_ode_basis_of_isConvexUnimodularLift3`.
* Unimodular tangent space & gauge slice: `IsUnimodularTangentVec`, `IsGaugeFixedTangentVec`,
  `isUnimodularTangentVec_of_smooth_family`, `exists_smooth_unimodular_deformation`,
  `gaugeFixMatrix`, `gaugeFixTangentVec`, `existsUnique_sl3_gaugeFix`.

## Source correspondence

* Section 5 (`\label{sect:symp}`, lines 701–721 and 831–843 of `Draft5.tex`).
-/

public section

noncomputable section

open Filter Matrix Set
open scoped ContDiff Matrix MatrixGroups Topology

namespace Papers.arxiv_2603_19872

/-- Coordinatewise derivative identity `(deriv u x) i = deriv (fun z ↦ u z i) x` for smooth
`u : ℝ → Fin 3 → ℝ`. -/
theorem deriv_coord {u : ℝ → Fin 3 → ℝ} (hu : ContDiff ℝ ∞ u) (i : Fin 3) (x : ℝ) :
    deriv u x i = deriv (fun z ↦ u z i) x :=
  congrFun (deriv_pi fun j ↦ ((contDiff_pi.mp hu) j).differentiable (by simp) x) i

/-- Coordinatewise second derivative identity for smooth `u : ℝ → Fin 3 → ℝ`. -/
theorem deriv_deriv_coord {u : ℝ → Fin 3 → ℝ} (hu : ContDiff ℝ ∞ u) (i : Fin 3) (x : ℝ) :
    deriv (deriv u) x i = deriv (deriv fun z ↦ u z i) x := by
  rw [deriv_coord (by simpa using hu.iterate_deriv 1) i x]; congr 1; exact funext (deriv_coord hu i)

/-- Constant matrix multiplication preserves $C^\infty$ smoothness on `ℝ → Fin 3 → ℝ`. -/
theorem contDiff_mulVec_const3 (A : Matrix (Fin 3) (Fin 3) ℝ) {v : ℝ → Fin 3 → ℝ}
    (hv : ContDiff ℝ ∞ v) : ContDiff ℝ ∞ (fun t ↦ A *ᵥ v t) :=
  contDiff_pi.mpr fun i ↦ by
    simpa [mulVec, dotProduct] using ContDiff.sum fun j _ ↦
      contDiff_const.mul ((contDiff_pi.mp hv) j)

/-- Derivative commutes with constant $3 \times 3$ matrix multiplication. -/
theorem deriv_mulVec_const3 (A : Matrix (Fin 3) (Fin 3) ℝ) {v : ℝ → Fin 3 → ℝ} {x : ℝ}
    (hv : DifferentiableAt ℝ v x) : deriv (fun t ↦ A *ᵥ v t) x = A *ᵥ deriv v x :=
  (hasDerivAt_pi.mpr fun i ↦ by
    simpa [mulVec, dotProduct] using HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦
      ((hasDerivAt_pi.mp hv.hasDerivAt) j).const_mul (A i j)).deriv

private lemma iterate_deriv_mulVec_isUnit {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : IsUnit A.det)
    (v : ℝ → Fin 3 → ℝ) (k : ℕ) (x : ℝ) : deriv^[k] (fun t ↦ A *ᵥ v t) x = A *ᵥ deriv^[k] v x := by
  have hd : ∀ (w : ℝ → Fin 3 → ℝ) (z : ℝ), deriv (fun t ↦ A *ᵥ w t) z = A *ᵥ deriv w z := by
    intro w z; by_cases hw : DifferentiableAt ℝ w z
    · exact deriv_mulVec_const3 A hw
    · have hAw : ¬ DifferentiableAt ℝ (fun t ↦ A *ᵥ w t) z := fun h ↦ hw <| by
        have hi : DifferentiableAt ℝ (fun t ↦ A⁻¹ *ᵥ (A *ᵥ w t)) z :=
          differentiableAt_pi.mpr fun i ↦ by
            simpa [mulVec, dotProduct] using DifferentiableAt.fun_sum fun j _ ↦
              ((differentiableAt_pi.mp h) j).const_mul (A⁻¹ i j)
        simpa [mulVec_mulVec, Matrix.nonsing_inv_mul A hA, one_mulVec] using hi
      rw [deriv_zero_of_not_differentiableAt hAw, deriv_zero_of_not_differentiableAt hw,
        mulVec_zero]
  induction k generalizing x with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', funext ih, Function.iterate_succ_apply', hd]

/-- Iterated derivatives commute with the action of `g : SL(3, ℝ)`. -/
theorem iterate_deriv_sl3_smul_any (g : SL(3, ℝ)) (v : ℝ → Fin 3 → ℝ) (k : ℕ) (x : ℝ) :
    deriv^[k] (fun t ↦ g • v t) x = g • deriv^[k] v x := by
  have hg : IsUnit (g : Matrix (Fin 3) (Fin 3) ℝ).det := by simp
  simpa [Matrix.SpecialLinearGroup.smul_def, Matrix.smul_eq_mulVec] using
    iterate_deriv_mulVec_isUnit hg v k x

/-- Derivative of a $T$-periodic curve in $\mathbb{R}^3$ is $T$-periodic. -/
theorem periodic_deriv3 {T : ℝ} {u : ℝ → Fin 3 → ℝ} (hu : Function.Periodic u T) :
    Function.Periodic (deriv u) T := fun x ↦ by
  rw [← deriv_comp_add_const u T x]; exact congrArg (fun f ↦ deriv f x) (funext hu)

/-- `det3` of three smooth maps on a normed space is smooth. -/
theorem contDiff_det3_any {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b c : E → Fin 3 → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (hc : ContDiff ℝ ∞ c) :
    ContDiff ℝ ∞ (fun x ↦ det3 (a x) (b x) (c x)) := by
  rw [show (fun x ↦ det3 (a x) (b x) (c x)) = fun x ↦ a x ⬝ᵥ (b x ⨯₃ c x) from
    funext fun x ↦ det3_eq_dot_cross _ _ _]
  have hb' := contDiff_pi.mp hb; have hc' := contDiff_pi.mp hc
  have hbc : ContDiff ℝ ∞ (fun x ↦ b x ⨯₃ c x) := contDiff_pi.mpr fun
    | 0 => by simpa [cross_apply] using ((hb' 1).mul (hc' 2)).sub ((hb' 2).mul (hc' 1))
    | 1 => by simpa [cross_apply] using ((hb' 2).mul (hc' 0)).sub ((hb' 0).mul (hc' 2))
    | 2 => by simpa [cross_apply] using ((hb' 0).mul (hc' 1)).sub ((hb' 1).mul (hc' 0))
  exact ContDiff.sum fun i _ ↦ ((contDiff_pi.mp ha) i).mul ((contDiff_pi.mp hbc) i)

/-- Basepoint flag normalization at $x = 0$: $\Gamma(0) = (0,0,1), \Gamma'(0) = (0,-1,0),
\Gamma''(0) = (1,0,0)$. -/
def IsFlagNormalizedLift3 (Γ : ℝ → Fin 3 → ℝ) : Prop :=
  Γ 0 = ![0, 0, 1] ∧ deriv Γ 0 = ![0, -1, 0] ∧ deriv (deriv Γ) 0 = ![1, 0, 0]
/-- Unfolding equivalence for `IsFlagNormalizedLift3`. -/
@[simp, grind =] theorem isFlagNormalizedLift3_iff (Γ : ℝ → Fin 3 → ℝ) :
    IsFlagNormalizedLift3 Γ ↔
      Γ 0 = ![0, 0, 1] ∧ deriv Γ 0 = ![0, -1, 0] ∧ deriv (deriv Γ) 0 = ![1, 0, 0] := Iff.rfl
/-- Basepoint value $\Gamma(0) = (0, 0, 1)$ of a flag-normalized lift. -/
theorem IsFlagNormalizedLift3.eval_zero {Γ : ℝ → Fin 3 → ℝ} (h : IsFlagNormalizedLift3 Γ) :
    Γ 0 = ![0, 0, 1] := h.1
/-- First derivative at $0$ of a flag-normalized lift: $\Gamma'(0) = (0, -1, 0)$. -/
theorem IsFlagNormalizedLift3.deriv_zero {Γ : ℝ → Fin 3 → ℝ} (h : IsFlagNormalizedLift3 Γ) :
    deriv Γ 0 = ![0, -1, 0] := h.2.1
/-- Second derivative at $0$ of a flag-normalized lift: $\Gamma''(0) = (1, 0, 0)$. -/
theorem IsFlagNormalizedLift3.deriv_deriv_zero {Γ : ℝ → Fin 3 → ℝ} (h : IsFlagNormalizedLift3 Γ) :
    deriv (deriv Γ) 0 = ![1, 0, 0] := h.2.2

/-- Unimodular involutive flag matrix $E_0$. -/
def flagMatrix3 : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![0, 0, 1], ![0, -1, 0], ![1, 0, 0]]
/-- Definitional unfolding of `flagMatrix3`. -/
theorem flagMatrix3_def : flagMatrix3 = Matrix.of ![![0, 0, 1], ![0, -1, 0], ![1, 0, 0]] := by rfl
/-- `flagMatrix3` has determinant `1`. -/
theorem flagMatrix3_det : flagMatrix3.det = 1 := by simp [flagMatrix3, Matrix.det_fin_three]
/-- `flagMatrix3` is an involution: $E_0^2 = I_3$. -/
theorem flagMatrix3_mul_self : flagMatrix3 * flagMatrix3 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [flagMatrix3, Matrix.mul_apply, Fin.sum_univ_three]
/-- Inverse of `flagMatrix3`: $E_0^{-1} = E_0$. -/
theorem flagMatrix3_inv : flagMatrix3⁻¹ = flagMatrix3 :=
  Matrix.inv_eq_right_inv flagMatrix3_mul_self

/-- Column-frame Wronskian matrix $(\Gamma(x) \mid \Gamma'(x) \mid \Gamma''(x))$ at $x$. -/
def frameMatrix3 (Γ : ℝ → Fin 3 → ℝ) (x : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ deriv^[j.1] Γ x i
/-- Definitional unfolding of `frameMatrix3`. -/
theorem frameMatrix3_def (Γ : ℝ → Fin 3 → ℝ) (x : ℝ) :
    frameMatrix3 Γ x = Matrix.of fun i j ↦ deriv^[j.1] Γ x i := by rfl
/-- Entry evaluation of `frameMatrix3`. -/
@[simp, grind =] theorem frameMatrix3_apply (Γ : ℝ → Fin 3 → ℝ) (x : ℝ) (i j : Fin 3) :
    frameMatrix3 Γ x i j = deriv^[j.1] Γ x i := by rfl
/-- Determinant of `frameMatrix3` equals `det3 (Γ x) (deriv Γ x) (deriv (deriv Γ) x)`. -/
theorem frameMatrix3_det (Γ : ℝ → Fin 3 → ℝ) (x : ℝ) :
    (frameMatrix3 Γ x).det = det3 (Γ x) (deriv Γ x) (deriv (deriv Γ) x) := by
  rw [← Matrix.det_transpose, det3_def]; congr 1; ext j i; fin_cases j <;> simp [frameMatrix3]

/-- Invertibility of `frameMatrix3 Γ 0` for any unimodular lift $\Gamma$. -/
theorem frameMatrix3_det_unit {Γ : ℝ → Fin 3 → ℝ} (hΓ : IsUnimodularLift3 Γ) :
    IsUnit (frameMatrix3 Γ 0).det := by
  rw [frameMatrix3_det, hΓ.det3_eq_one 0]; exact isUnit_one

/-- Left multiplication of `Γ` by an invertible matrix `A` multiplies `frameMatrix3` on the left. -/
theorem frameMatrix3_mulVec_left {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : IsUnit A.det)
    (Γ : ℝ → Fin 3 → ℝ) (x : ℝ) : frameMatrix3 (fun t ↦ A *ᵥ Γ t) x = A * frameMatrix3 Γ x := by
  ext i j; rw [frameMatrix3_apply, iterate_deriv_mulVec_isUnit hA Γ j.1 x, Matrix.mul_apply]; rfl

private lemma frameMatrix3_mulVec_const {A : Matrix (Fin 3) (Fin 3) ℝ} {Γ : ℝ → Fin 3 → ℝ}
    (hΓ : ContDiff ℝ ∞ Γ) (x : ℝ) : frameMatrix3 (fun t ↦ A *ᵥ Γ t) x = A * frameMatrix3 Γ x := by
  have h1 : ∀ k t, deriv^[k] (fun z ↦ A *ᵥ Γ z) t = A *ᵥ deriv^[k] Γ t := fun k ↦ by
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro t; rw [Function.iterate_succ_apply', funext ih, Function.iterate_succ_apply']
      exact deriv_mulVec_const3 A ((hΓ.iterate_deriv k).differentiable (by simp) t)
  ext i j; rw [frameMatrix3_apply, h1 j.1 x, Matrix.mul_apply]; rfl

/-- `IsFlagNormalizedLift3 Γ` holds if and only if `frameMatrix3 Γ 0 = flagMatrix3`. -/
theorem isFlagNormalizedLift3_iff_frameMatrix3_zero (Γ : ℝ → Fin 3 → ℝ) :
    IsFlagNormalizedLift3 Γ ↔ frameMatrix3 Γ 0 = flagMatrix3 := by
  refine ⟨fun ⟨h0, h1, h2⟩ ↦ by ext i j; fin_cases j <;> fin_cases i <;>
      simp [frameMatrix3, flagMatrix3, h0, h1, h2], fun hm ↦ ⟨?_, ?_, ?_⟩⟩ <;> ext i
  · have h := congrFun (congrFun hm i) 0; fin_cases i <;> simpa [frameMatrix3, flagMatrix3] using h
  · have h := congrFun (congrFun hm i) 1; fin_cases i <;> simpa [frameMatrix3, flagMatrix3] using h
  · have h := congrFun (congrFun hm i) 2; fin_cases i <;> simpa [frameMatrix3, flagMatrix3] using h

/-- Matrix $g_0 = E_0 (\mathrm{frameMatrix3}\,\Gamma\,0)^{-1}$ normalizing $\Gamma$ at $0$. -/
def flagNormMatrix (Γ : ℝ → Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  flagMatrix3 * (frameMatrix3 Γ 0)⁻¹
/-- Definitional unfolding of `flagNormMatrix`. -/
theorem flagNormMatrix_def (Γ : ℝ → Fin 3 → ℝ) :
    flagNormMatrix Γ = flagMatrix3 * (frameMatrix3 Γ 0)⁻¹ := by rfl

/-- When $\Gamma$ is already flag-normalized, `flagNormMatrix Γ = 1`. -/
theorem flagNormMatrix_of_isFlagNormalized {Γ : ℝ → Fin 3 → ℝ} (hflag : IsFlagNormalizedLift3 Γ) :
    flagNormMatrix Γ = 1 := by
  rw [flagNormMatrix_def, (isFlagNormalizedLift3_iff_frameMatrix3_zero Γ).mp hflag, flagMatrix3_inv,
    flagMatrix3_mul_self]

/-- For a unimodular lift $\Gamma$, `flagNormMatrix Γ` has determinant `1`. -/
theorem flagNormMatrix_det_eq_one {Γ : ℝ → Fin 3 → ℝ} (hΓ : IsUnimodularLift3 Γ) :
    (flagNormMatrix Γ).det = 1 := by
  rw [flagNormMatrix_def, Matrix.det_mul, flagMatrix3_det, Matrix.det_nonsing_inv, frameMatrix3_det,
    hΓ.det3_eq_one 0, Ring.inverse_one, mul_one]

/-- Canonical element $g_0 \in \mathrm{SL}_3(\mathbb{R})$ normalizing $\Gamma$ at $x = 0$. -/
def flagNormSL3 {Γ : ℝ → Fin 3 → ℝ} (hΓ : IsUnimodularLift3 Γ) : SL(3, ℝ) :=
  ⟨flagNormMatrix Γ, flagNormMatrix_det_eq_one hΓ⟩
/-- Underlying $3 \times 3$ matrix of `flagNormSL3`. -/
@[simp] theorem coe_flagNormSL3 {Γ : ℝ → Fin 3 → ℝ} (hΓ : IsUnimodularLift3 Γ) :
    ((flagNormSL3 hΓ : SL(3, ℝ)) : Matrix (Fin 3) (Fin 3) ℝ) = flagNormMatrix Γ := by rfl

/-- `flagNormSL3 hΓ` normalizes $\Gamma$ to a flag-normalized lift. -/
theorem isFlagNormalizedLift3_flagNormSL3 {Γ : ℝ → Fin 3 → ℝ} (hΓ : IsUnimodularLift3 Γ) :
    IsFlagNormalizedLift3 (fun x ↦ flagNormSL3 hΓ • Γ x) := by
  rw [isFlagNormalizedLift3_iff_frameMatrix3_zero]
  have hg : IsUnit (flagNormMatrix Γ).det := by rw [flagNormMatrix_det_eq_one hΓ]; exact isUnit_one
  have heq : (fun x ↦ flagNormSL3 hΓ • Γ x) = fun x ↦ flagNormMatrix Γ *ᵥ Γ x :=
    funext fun x ↦ by rw [Matrix.SpecialLinearGroup.smul_def, Matrix.smul_eq_mulVec]; rfl
  rw [heq, frameMatrix3_mulVec_left hg Γ 0, flagNormMatrix_def, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ (frameMatrix3_det_unit hΓ), Matrix.mul_one]

/-- Unique $g \in \mathrm{SL}_3(\mathbb{R})$ transforming unimodular $\Gamma$ to flag-normalized. -/
theorem existsUnique_sl3_flagNormalized {Γ : ℝ → Fin 3 → ℝ} (hΓ : IsUnimodularLift3 Γ) :
    ∃! g : SL(3, ℝ), IsFlagNormalizedLift3 (fun x ↦ g • Γ x) := by
  have hU := frameMatrix3_det_unit hΓ
  refine ⟨flagNormSL3 hΓ, isFlagNormalizedLift3_flagNormSL3 hΓ, fun g hg ↦ ?_⟩
  dsimp only at hg
  rw [isFlagNormalizedLift3_iff_frameMatrix3_zero] at hg
  have hg' : (g : Matrix (Fin 3) (Fin 3) ℝ) * frameMatrix3 Γ 0 = flagMatrix3 := by
    simpa [Matrix.SpecialLinearGroup.smul_def, Matrix.smul_eq_mulVec,
      frameMatrix3_mulVec_left (by simp : IsUnit (g : Matrix (Fin 3) (Fin 3) ℝ).det) Γ 0] using hg
  exact Matrix.SpecialLinearGroup.coeMonoidHom_injective <| by
    change (g : Matrix (Fin 3) (Fin 3) ℝ) = flagNormMatrix Γ
    rw [← Matrix.mul_one (g : Matrix (Fin 3) (Fin 3) ℝ), ← Matrix.mul_nonsing_inv _ hU,
      ← Matrix.mul_assoc, hg', flagNormMatrix_def]

/-- Under flag normalization at $x = 0$, the dual lift satisfies $\Gamma^*(0) = (1, 0, 0)$. -/
theorem dualLift3_zero_of_isFlagNormalizedLift3 {Γ : ℝ → Fin 3 → ℝ}
    (hflag : IsFlagNormalizedLift3 Γ) : dualLift3 Γ 0 = ![1, 0, 0] := by
  rw [dualLift3_def, hflag.1, hflag.2.1]; ext i; fin_cases i <;> simp [cross_apply]

/-- Under flag normalization, $F(x, 0) = y_1(x) = \Gamma_0(x)$ (`Draft5.tex`, line 837). -/
theorem tilingFromCurves_slice_zero_eq_y1 {Γ : ℝ → Fin 3 → ℝ}
    (hflag : IsFlagNormalizedLift3 Γ) (x : ℝ) :
    tilingFromCurves Γ (dualLift3 Γ) (x, 0) = Γ x 0 := by
  rw [tilingFromCurves_apply, dualLift3_zero_of_isFlagNormalizedLift3 hflag]
  simp [dotProduct, Fin.sum_univ_three]

/-- Under flag normalization of smooth $\Gamma$, $G(x, 0) = W(x)$ (`Draft5.tex`, lines 837–841). -/
theorem tilingFromCurves_dual_slice_zero_eq_planarWronskian {Γ : ℝ → Fin 3 → ℝ}
    (hΓ : ContDiff ℝ ∞ Γ) (hflag : IsFlagNormalizedLift3 Γ) (x : ℝ) :
    tilingFromCurves (dualLift3 Γ) Γ (x, 0) =
      planarWronskian (fun z ↦ Γ z 0) (fun z ↦ Γ z 1) x := by
  rw [tilingFromCurves_apply, dualLift3_def, hflag.1, planarWronskian_apply,
    ← deriv_coord hΓ 0 x, ← deriv_coord hΓ 1 x]
  simp [dotProduct, Fin.sum_univ_three, cross_apply]; ring

/-- Spatial $x$-derivative along $y = 0$: $F_x(x, 0) = y_1'(x)$ (`Draft5.tex`, line 842). -/
theorem partialX_tilingFromCurves_slice_zero_eq_deriv_y1 {Γ : ℝ → Fin 3 → ℝ}
    (hflag : IsFlagNormalizedLift3 Γ) (x : ℝ) :
    partialX (tilingFromCurves Γ (dualLift3 Γ)) (x, 0) = deriv (fun z ↦ Γ z 0) x := by
  rw [partialX_def]; congr 1; exact funext (tilingFromCurves_slice_zero_eq_y1 hflag)

/-- Spatial $x$-derivative along $y = 0$: $G_x(x, 0) = W'(x)$ (`Draft5.tex`, line 842). -/
theorem partialX_tilingFromCurves_dual_slice_zero_eq_deriv_planarWronskian {Γ : ℝ → Fin 3 → ℝ}
    (hΓ : ContDiff ℝ ∞ Γ) (hflag : IsFlagNormalizedLift3 Γ) (x : ℝ) :
    partialX (tilingFromCurves (dualLift3 Γ) Γ) (x, 0) =
      deriv (planarWronskian (fun z ↦ Γ z 0) (fun z ↦ Γ z 1)) x := by
  rw [partialX_def]; congr 1
  exact funext (tilingFromCurves_dual_slice_zero_eq_planarWronskian hΓ hflag)

/-- For any convex unimodular lift $\Gamma$ of period $T$, $F(x, 0) > 0$ on $(0, T)$. -/
theorem tilingFromCurves_slice_zero_pos {T : ℝ} {Γ : ℝ → Fin 3 → ℝ}
    (hconv : IsConvexUnimodularLift3 T Γ) {x : ℝ} (hx0 : 0 < x) (hxT : x < T) :
    0 < tilingFromCurves Γ (dualLift3 Γ) (x, 0) := by
  obtain ⟨-, hposF, -⟩ := (isPositiveClosedContinuousTwoFrieze_iff _ _ _).mp
    ((isPositiveClosedContinuousTwoFrieze_tilingFromCurves_iff
      hconv.isClosedUnimodularLift3).mpr hconv)
  have hp := hposF x T hxT (by linarith)
  rw [tilingFromCurves_apply] at hp ⊢; dsimp only at hp ⊢
  rwa [← zero_add T, hconv.isClosedUnimodularLift3.dualLift3.periodic 0] at hp

/-- For any convex unimodular lift $\Gamma$ of period $T$, $G(x, 0) > 0$ on $(0, T)$. -/
theorem tilingFromCurves_dual_slice_zero_pos {T : ℝ} {Γ : ℝ → Fin 3 → ℝ}
    (hconv : IsConvexUnimodularLift3 T Γ) {x : ℝ} (hx0 : 0 < x) (hxT : x < T) :
    0 < tilingFromCurves (dualLift3 Γ) Γ (x, 0) := by
  obtain ⟨-, hposF, -⟩ := (isPositiveClosedContinuousTwoFrieze_iff _ _ _).mp
    ((isPositiveClosedContinuousTwoFrieze_tilingFromCurves_iff
      hconv.isClosedUnimodularLift3).mpr hconv)
  have hp := hposF 0 x hx0 (by linarith)
  rw [tilingFromCurves_apply] at hp ⊢; dsimp only at hp ⊢; rwa [dotProduct_comm] at hp

/-- Under convexity and flag normalization, $y_1(x) = \Gamma_0(x) > 0$ on $(0, T)$. -/
theorem y1_pos_of_isConvex_isFlagNormalized {T : ℝ} {Γ : ℝ → Fin 3 → ℝ}
    (hconv : IsConvexUnimodularLift3 T Γ) (hflag : IsFlagNormalizedLift3 Γ)
    {x : ℝ} (hx0 : 0 < x) (hxT : x < T) : 0 < Γ x 0 :=
  tilingFromCurves_slice_zero_eq_y1 hflag x ▸ tilingFromCurves_slice_zero_pos hconv hx0 hxT

/-- Under convexity and flag normalization, $W(x) > 0$ on $(0, T)$ (`Draft5.tex`, lines 702–708). -/
theorem planarWronskian_pos_of_isConvex_isFlagNormalized {T : ℝ} {Γ : ℝ → Fin 3 → ℝ}
    (hconv : IsConvexUnimodularLift3 T Γ) (hflag : IsFlagNormalizedLift3 Γ)
    {x : ℝ} (hx0 : 0 < x) (hxT : x < T) :
    0 < planarWronskian (fun z ↦ Γ z 0) (fun z ↦ Γ z 1) x :=
  tilingFromCurves_dual_slice_zero_eq_planarWronskian
    hconv.isClosedUnimodularLift3.contDiff hflag x ▸
    tilingFromCurves_dual_slice_zero_pos hconv hx0 hxT

/-- Basepoint 2-jets of $y_1$ and $W$ at $x = 0$ for a smooth flag-normalized lift. -/
theorem y1_wronskian_basepoint_jet_of_isFlagNormalized {Γ : ℝ → Fin 3 → ℝ}
    (hΓ : ContDiff ℝ ∞ Γ) (hflag : IsFlagNormalizedLift3 Γ) :
    let y₁ := fun z ↦ Γ z 0; let y₂ := fun z ↦ Γ z 1
    (y₁ 0 = 0 ∧ deriv y₁ 0 = 0 ∧ deriv (deriv y₁) 0 = 1) ∧
      (planarWronskian y₁ y₂ 0 = 0 ∧ deriv (planarWronskian y₁ y₂) 0 = 0 ∧
        deriv (deriv (planarWronskian y₁ y₂)) 0 = 1) := by
  intro y₁ y₂
  have hy₁0 : y₁ 0 = 0 := by simp [y₁, hflag.1]
  have hdy₁0 : deriv y₁ 0 = 0 := by rw [← deriv_coord hΓ 0 0]; simp [hflag.2.1]
  have hddy₁0 : deriv (deriv y₁) 0 = 1 := by rw [← deriv_deriv_coord hΓ 0 0]; simp [hflag.2.2]
  exact ⟨⟨hy₁0, hdy₁0, hddy₁0⟩, planarWronskian_basepoint_jet ((contDiff_pi.mp hΓ) 0)
    ((contDiff_pi.mp hΓ) 1) hy₁0 hdy₁0 hddy₁0 (by simp [y₂, hflag.1])
    (by rw [← deriv_coord hΓ 1 0]; simp [hflag.2.1])⟩

/-- Flag-normalized disconjugate solution basis of $L(y) = 0$ with $y_1 > 0, W > 0$ on $(0, T)$. -/
theorem exists_positive_ode_basis_of_isConvexUnimodularLift3 {T : ℝ} {Γ : ℝ → Fin 3 → ℝ}
    (hconv : IsConvexUnimodularLift3 T Γ) :
    ∃ g : SL(3, ℝ), let Γ₀ := fun x ↦ g • Γ x
      IsConvexUnimodularLift3 T Γ₀ ∧ IsFlagNormalizedLift3 Γ₀ ∧
        (∀ (i : Fin 3) (x : ℝ), deriv (deriv (deriv fun z ↦ Γ₀ z i)) x +
          odeCoeffQ3 Γ x * deriv (fun z ↦ Γ₀ z i) x + odeCoeffR3 Γ x * Γ₀ x i = 0) ∧
        (∀ x, 0 < x → x < T →
          0 < Γ₀ x 0 ∧ 0 < planarWronskian (fun z ↦ Γ₀ z 0) (fun z ↦ Γ₀ z 1) x) := by
  have hΓu := hconv.isClosedUnimodularLift3.isUnimodularLift3
  let g := flagNormSL3 hΓu
  have hconv₀ := hconv.sl3_smul g; have hflag₀ := isFlagNormalizedLift3_flagNormSL3 hΓu
  have hΓ₀ := hconv₀.isClosedUnimodularLift3.isUnimodularLift3
  refine ⟨g, hconv₀, hflag₀, fun i x ↦ ?_, fun x hx0 hxT ↦
    ⟨y1_pos_of_isConvex_isFlagNormalized hconv₀ hflag₀ hx0 hxT,
     planarWronskian_pos_of_isConvex_isFlagNormalized hconv₀ hflag₀ hx0 hxT⟩⟩
  have h3 : deriv (deriv (deriv fun z ↦ (g • Γ z) i)) x =
      deriv (deriv (deriv fun z ↦ g • Γ z)) x i := by
    rw [show deriv (deriv fun z ↦ (g • Γ z) i) = fun z ↦ deriv (deriv fun w ↦ g • Γ w) z i from
      funext fun z ↦ (deriv_deriv_coord hΓ₀.contDiff i z).symm]
    exact (deriv_coord (by simpa using hΓ₀.contDiff.iterate_deriv 2) i x).symm
  rw [h3, ← deriv_coord hΓ₀.contDiff i x, ← odeCoeffQ3_sl3_smul g hΓu.contDiff x,
    ← odeCoeffR3_sl3_smul g hΓu.contDiff x]
  simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using congrFun (hΓ₀.ode_eq_zero x) i

/-! ### 2. Unimodular Tangent Space, $\mathfrak{sl}_3(\mathbb{R})$ Gauge & Realization -/

/-- Infinitesimal trace identity for `det3` under action of a $3 \times 3$ matrix `X`. -/
theorem det3_mulVec_add (X : Matrix (Fin 3) (Fin 3) ℝ) (a b c : Fin 3 → ℝ) :
    det3 (X *ᵥ a) b c + det3 a (X *ᵥ b) c + det3 a b (X *ᵥ c) = X.trace * det3 a b c := by
  have hexp : ∀ u v w : Fin 3 → ℝ, det3 u v w = u 0 * (v 1 * w 2 - v 2 * w 1) +
      u 1 * (v 2 * w 0 - v 0 * w 2) + u 2 * (v 0 * w 1 - v 1 * w 0) := fun u v w ↦ by
    rw [det3_eq_dot_cross, dotProduct, Fin.sum_univ_three, cross_apply]
    simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  simp only [hexp, Matrix.trace, Matrix.diag, mulVec, dotProduct, Fin.sum_univ_three]; ring

/-- Unimodular tangent vector $u : \mathbb{R} \to \mathbb{R}^3$ to closed unimodular lifts at
$\Gamma$. -/
def IsUnimodularTangentVec (T : ℝ) (Γ u : ℝ → Fin 3 → ℝ) : Prop :=
  ContDiff ℝ ∞ u ∧ Function.Periodic u T ∧ ∀ x : ℝ,
    det3 (u x) (deriv Γ x) (deriv (deriv Γ) x) + det3 (Γ x) (deriv u x) (deriv (deriv Γ) x) +
      det3 (Γ x) (deriv Γ x) (deriv (deriv u) x) = 0
/-- Unfolding equivalence for `IsUnimodularTangentVec`. -/
@[simp, grind =] theorem isUnimodularTangentVec_iff (T : ℝ) (Γ u : ℝ → Fin 3 → ℝ) :
    IsUnimodularTangentVec T Γ u ↔ ContDiff ℝ ∞ u ∧ Function.Periodic u T ∧ ∀ x : ℝ,
      det3 (u x) (deriv Γ x) (deriv (deriv Γ) x) + det3 (Γ x) (deriv u x) (deriv (deriv Γ) x) +
        det3 (Γ x) (deriv Γ x) (deriv (deriv u) x) = 0 := Iff.rfl
/-- Smoothness of a unimodular tangent vector. -/
theorem IsUnimodularTangentVec.contDiff {T : ℝ} {Γ u : ℝ → Fin 3 → ℝ}
    (hu : IsUnimodularTangentVec T Γ u) : ContDiff ℝ ∞ u := hu.1
/-- $T$-periodicity of a unimodular tangent vector. -/
theorem IsUnimodularTangentVec.periodic {T : ℝ} {Γ u : ℝ → Fin 3 → ℝ}
    (hu : IsUnimodularTangentVec T Γ u) : Function.Periodic u T := hu.2.1
/-- Pointwise linearized unimodularity identity of `IsUnimodularTangentVec`. -/
theorem IsUnimodularTangentVec.linearized_det3 {T : ℝ} {Γ u : ℝ → Fin 3 → ℝ}
    (hu : IsUnimodularTangentVec T Γ u) (x : ℝ) :
    det3 (u x) (deriv Γ x) (deriv (deriv Γ) x) + det3 (Γ x) (deriv u x) (deriv (deriv Γ) x) +
      det3 (Γ x) (deriv Γ x) (deriv (deriv u) x) = 0 := hu.2.2 x

/-- The zero vector field is a unimodular tangent vector. -/
theorem isUnimodularTangentVec_zero (T : ℝ) (Γ : ℝ → Fin 3 → ℝ) : IsUnimodularTangentVec T Γ 0 := by
  refine ⟨contDiff_const, fun _ ↦ rfl, fun x ↦ ?_⟩
  have hd0 : deriv (0 : ℝ → Fin 3 → ℝ) = 0 := funext fun _ ↦ deriv_const _ 0
  rw [hd0, Pi.zero_apply, det3_eq_dot_cross, det3_eq_dot_cross, det3_eq_dot_cross]; simp

/-- Addition of unimodular tangent vectors. -/
theorem IsUnimodularTangentVec.add {T : ℝ} {Γ u v : ℝ → Fin 3 → ℝ}
    (hu : IsUnimodularTangentVec T Γ u) (hv : IsUnimodularTangentVec T Γ v) :
    IsUnimodularTangentVec T Γ (u + v) := by
  have hd1 : deriv (u + v) = deriv u + deriv v := funext fun x ↦
    deriv_add (hu.contDiff.differentiable (by simp) x) (hv.contDiff.differentiable (by simp) x)
  have hd2 : deriv (deriv u + deriv v) = deriv (deriv u) + deriv (deriv v) := funext fun x ↦
    deriv_add ((hu.contDiff.iterate_deriv 1).differentiable (by simp) x)
      ((hv.contDiff.iterate_deriv 1).differentiable (by simp) x)
  refine ⟨hu.contDiff.add hv.contDiff, fun x ↦ by simp [hu.periodic x, hv.periodic x], fun x ↦ ?_⟩
  rw [hd1, hd2]; simp only [Pi.add_apply, det3_add_left, det3_add_mid, det3_add_right]
  linear_combination hu.linearized_det3 x + hv.linearized_det3 x

/-- Scalar multiplication of a unimodular tangent vector. -/
theorem IsUnimodularTangentVec.smul {T : ℝ} {Γ u : ℝ → Fin 3 → ℝ} (c : ℝ)
    (hu : IsUnimodularTangentVec T Γ u) : IsUnimodularTangentVec T Γ (c • u) := by
  have hd1 : deriv (c • u) = c • deriv u :=
    funext fun x ↦ deriv_const_smul c (hu.contDiff.differentiable (by simp) x)
  have hd2 : deriv (c • deriv u) = c • deriv (deriv u) :=
    funext fun x ↦ deriv_const_smul c ((hu.contDiff.iterate_deriv 1).differentiable (by simp) x)
  refine ⟨contDiff_const.smul hu.contDiff, fun x ↦ by simp [hu.periodic x], fun x ↦ ?_⟩
  rw [hd1, hd2]; simp only [Pi.smul_apply, det3_smul_left, det3_smul_mid, det3_smul_right]
  linear_combination c * hu.linearized_det3 x

/-- Subtraction of unimodular tangent vectors. -/
theorem IsUnimodularTangentVec.sub {T : ℝ} {Γ u v : ℝ → Fin 3 → ℝ}
    (hu : IsUnimodularTangentVec T Γ u) (hv : IsUnimodularTangentVec T Γ v) :
    IsUnimodularTangentVec T Γ (u - v) := by
  rw [sub_eq_add_neg, show -v = (-1 : ℝ) • v by simp]; exact hu.add (hv.smul (-1))

/-- $\mathrm{SL}_3(\mathbb{R})$ equivariance of `IsUnimodularTangentVec`. -/
theorem IsUnimodularTangentVec.sl3_smul (g : SL(3, ℝ)) {T : ℝ} {Γ u : ℝ → Fin 3 → ℝ}
    (hu : IsUnimodularTangentVec T Γ u) :
    IsUnimodularTangentVec T (fun x ↦ g • Γ x) (fun x ↦ g • u x) := by
  have hu_sm : ContDiff ℝ ∞ (fun x ↦ g • u x) := by
    rw [show (fun x ↦ g • u x) = fun x ↦ (g : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ u x from
      funext fun x ↦ by rw [Matrix.SpecialLinearGroup.smul_def, Matrix.smul_eq_mulVec]]
    exact contDiff_mulVec_const3 _ hu.contDiff
  refine ⟨hu_sm, fun x ↦ by dsimp only; rw [hu.periodic x], fun x ↦ ?_⟩
  have hΓ1 := iterate_deriv_sl3_smul_any g Γ 1 x; have hΓ2 := iterate_deriv_sl3_smul_any g Γ 2 x
  have hu1 := iterate_deriv_sl3_smul_any g u 1 x; have hu2 := iterate_deriv_sl3_smul_any g u 2 x
  simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq] at hΓ1 hΓ2 hu1 hu2
  rw [hΓ1, hΓ2, hu1, hu2, det3_sl3_smul, det3_sl3_smul, det3_sl3_smul]; exact hu.linearized_det3 x

/-- Basepoint gauge-fixing condition $u(0) = u'(0) = u''(0) = 0$ (`Draft5.tex`, line 710). -/
def IsGaugeFixedTangentVec (u : ℝ → Fin 3 → ℝ) : Prop :=
  u 0 = 0 ∧ deriv u 0 = 0 ∧ deriv (deriv u) 0 = 0
/-- Unfolding equivalence for `IsGaugeFixedTangentVec`. -/
@[simp, grind =] theorem isGaugeFixedTangentVec_iff (u : ℝ → Fin 3 → ℝ) :
    IsGaugeFixedTangentVec u ↔ u 0 = 0 ∧ deriv u 0 = 0 ∧ deriv (deriv u) 0 = 0 := Iff.rfl
/-- Basepoint value $u(0) = 0$ of a gauge-fixed tangent vector. -/
theorem IsGaugeFixedTangentVec.eval_zero {u : ℝ → Fin 3 → ℝ} (h : IsGaugeFixedTangentVec u) :
    u 0 = 0 := h.1
/-- First derivative at $0$ of a gauge-fixed tangent vector: $u'(0) = 0$. -/
theorem IsGaugeFixedTangentVec.deriv_zero {u : ℝ → Fin 3 → ℝ} (h : IsGaugeFixedTangentVec u) :
    deriv u 0 = 0 := h.2.1
/-- Second derivative at $0$ of a gauge-fixed tangent vector: $u''(0) = 0$. -/
theorem IsGaugeFixedTangentVec.deriv_deriv_zero {u : ℝ → Fin 3 → ℝ}
    (h : IsGaugeFixedTangentVec u) : deriv (deriv u) 0 = 0 := h.2.2

private lemma smooth_uncurry_deriv_x {f : ℝ → ℝ → ℝ} (hf : ContDiff ℝ ∞ (Function.uncurry f)) :
    ContDiff ℝ ∞ (Function.uncurry fun s x ↦ deriv (f s) x) := by
  have heq : (Function.uncurry fun s x ↦ deriv (f s) x) =
      fun p ↦ fderiv ℝ (Function.uncurry f) p (0, 1) := by
    ext ⟨s, x⟩
    exact (((hf.differentiable (by simp)).differentiableAt.hasFDerivAt).comp_hasDerivAt x
      ((hasDerivAt_const x s).prodMk (hasDerivAt_id x))).deriv
  rw [heq]
  exact (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff.comp
    (contDiff_infty_iff_fderiv.mp hf).2

private lemma deriv_s_deriv_x {f : ℝ → ℝ → ℝ} (hf : ContDiff ℝ ∞ (Function.uncurry f)) (s₀ x : ℝ) :
    deriv (fun s ↦ deriv (f s) x) s₀ = deriv (fun z ↦ deriv (fun s ↦ f s z) s₀) x := by
  let F : ℝ × ℝ → ℝ := Function.uncurry f
  have hDF : DifferentiableAt ℝ (fderiv ℝ F) (s₀, x) :=
    (((contDiff_infty_iff_fderiv.mp hf).2).differentiable (by simp)).differentiableAt
  let ev01 : (ℝ × ℝ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (0, 1)
  let ev10 : (ℝ × ℝ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (1, 0)
  rw [show (fun s ↦ deriv (f s) x) = fun s ↦ ev01 (fderiv ℝ F (s, x)) from funext fun s ↦
      (((hf.differentiable (by simp)).differentiableAt.hasFDerivAt).comp_hasDerivAt x
        ((hasDerivAt_const x s).prodMk (hasDerivAt_id x))).deriv,
    show (fun z ↦ deriv (fun s ↦ f s z) s₀) = fun z ↦ ev10 (fderiv ℝ F (s₀, z)) from
      funext fun z ↦ (((hf.differentiable (by simp)).differentiableAt.hasFDerivAt).comp_hasDerivAt
        s₀ ((hasDerivAt_id s₀).prodMk (hasDerivAt_const s₀ z))).deriv]
  have hlhs : HasDerivAt (fun s ↦ ev01 (fderiv ℝ F (s, x)))
      (ev01 (fderiv ℝ (fderiv ℝ F) (s₀, x) (1, 0))) s₀ := by
    simpa [Function.comp_def, id_eq] using ev01.hasFDerivAt.comp_hasDerivAt s₀
      (hDF.hasFDerivAt.comp_hasDerivAt s₀ ((hasDerivAt_id' s₀).prodMk (hasDerivAt_const s₀ x)))
  have hrhs : HasDerivAt (fun z ↦ ev10 (fderiv ℝ F (s₀, z)))
      (ev10 (fderiv ℝ (fderiv ℝ F) (s₀, x) (0, 1))) x := by
    simpa [Function.comp_def, id_eq] using ev10.hasFDerivAt.comp_hasDerivAt x
      (hDF.hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_const x s₀).prodMk (hasDerivAt_id' x)))
  rw [hlhs.deriv, hrhs.deriv]; exact hf.contDiffAt.isSymmSndFDerivAt (by simp) (1, 0) (0, 1)

/-- Product rule for the derivative of `t ↦ det3 (u t) (v t) (w t)`. -/
theorem hasDerivAt_det3_vec {u v w : ℝ → Fin 3 → ℝ} {u' v' w' : Fin 3 → ℝ} {s : ℝ}
    (hu : HasDerivAt u u' s) (hv : HasDerivAt v v' s) (hw : HasDerivAt w w' s) :
    HasDerivAt (fun t ↦ det3 (u t) (v t) (w t))
      (det3 u' (v s) (w s) + det3 (u s) v' (w s) + det3 (u s) (v s) w') s := by
  have hui := hasDerivAt_pi.mp hu; have hvi := hasDerivAt_pi.mp hv; have hwi := hasDerivAt_pi.mp hw
  have hcross : HasDerivAt (fun t ↦ v t ⨯₃ w t) (v' ⨯₃ w s + v s ⨯₃ w') s :=
    hasDerivAt_pi.mpr fun
    | 0 => (((hvi 1).fun_mul (hwi 2)).fun_sub ((hvi 2).fun_mul (hwi 1))).congr_deriv
      (by simp [cross_apply]; ring)
    | 1 => (((hvi 2).fun_mul (hwi 0)).fun_sub ((hvi 0).fun_mul (hwi 2))).congr_deriv
      (by simp [cross_apply]; ring)
    | 2 => (((hvi 0).fun_mul (hwi 1)).fun_sub ((hvi 1).fun_mul (hwi 0))).congr_deriv
      (by simp [cross_apply]; ring)
  have hdot : HasDerivAt (fun t ↦ u t ⬝ᵥ (v t ⨯₃ w t))
      (u' ⬝ᵥ (v s ⨯₃ w s) + u s ⬝ᵥ (v' ⨯₃ w s + v s ⨯₃ w')) s := by
    simpa [dotProduct, Finset.sum_add_distrib] using HasDerivAt.fun_sum
      fun i (_ : i ∈ Finset.univ) ↦ (hui i).fun_mul ((hasDerivAt_pi.mp hcross) i)
  rw [show (fun t ↦ det3 (u t) (v t) (w t)) = fun t ↦ u t ⬝ᵥ (v t ⨯₃ w t) from
    funext fun t ↦ det3_eq_dot_cross _ _ _]
  convert hdot using 1; simp only [det3_eq_dot_cross, dotProduct_add]; ring

/-- Jet differentiation of a smooth 1-parameter curve family $\gamma_s(x)$ at $s = 0$. -/
theorem family_jet_hasDerivAt {γ_fam : ℝ → ℝ → Fin 3 → ℝ}
    (hγ : ContDiff ℝ ∞ (Function.uncurry γ_fam)) :
    let u : ℝ → Fin 3 → ℝ := fun x ↦ deriv (fun s ↦ γ_fam s x) 0
    ContDiff ℝ ∞ u ∧ (∀ x, HasDerivAt (fun s ↦ γ_fam s x) (u x) 0) ∧
      (∀ x, HasDerivAt (fun s ↦ deriv (γ_fam s) x) (deriv u x) 0) ∧
      (∀ x, HasDerivAt (fun s ↦ deriv (deriv (γ_fam s)) x) (deriv (deriv u) x) 0) := by
  intro u
  have hγi : ∀ i : Fin 3, ContDiff ℝ ∞ (Function.uncurry fun s x ↦ γ_fam s x i) :=
    contDiff_pi.mp hγ
  have hγs : ∀ s, ContDiff ℝ ∞ (γ_fam s) := fun s ↦ hγ.comp (contDiff_const.prodMk contDiff_id)
  have hu_c : ∀ x i, u x i = deriv (fun s ↦ γ_fam s x i) 0 := fun x i ↦ congrFun (deriv_pi
    fun j ↦ (((hγi j).comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) 0)) i
  have hu_sm : ContDiff ℝ ∞ u := contDiff_pi.mpr fun i ↦ by
    let F : ℝ × ℝ → ℝ := Function.uncurry fun s x ↦ γ_fam s x i
    rw [show (fun x ↦ u x i) = fun x ↦ fderiv ℝ F (0, x) (1, 0) from funext fun x ↦ by
      rw [hu_c x i]
      exact (((hγi i).differentiable (by simp)).differentiableAt.hasFDerivAt.comp_hasDerivAt 0
        ((hasDerivAt_id 0).prodMk (hasDerivAt_const 0 x))).deriv]
    exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff.comp
      ((contDiff_infty_iff_fderiv.mp (hγi i)).2.comp (contDiff_const.prodMk contDiff_id))
  refine ⟨hu_sm, fun x ↦ hasDerivAt_pi.mpr fun i ↦ ?_, fun x ↦ hasDerivAt_pi.mpr fun i ↦ ?_,
    fun x ↦ hasDerivAt_pi.mpr fun i ↦ ?_⟩
  · rw [hu_c x i]
    exact (((hγi i).comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) 0).hasDerivAt
  · have hc := deriv_s_deriv_x (hγi i) 0 x
    rw [show (fun z ↦ deriv (fun s ↦ γ_fam s z i) 0) = fun z ↦ u z i from
      funext fun z ↦ (hu_c z i).symm] at hc
    rw [funext fun s ↦ deriv_coord (hγs s) i x, deriv_coord hu_sm i x, ← hc]
    exact (((smooth_uncurry_deriv_x (hγi i)).comp
      (contDiff_id.prodMk contDiff_const)).differentiable (by simp) 0).hasDerivAt
  · have hdi := smooth_uncurry_deriv_x (hγi i)
    have hc1 : (fun z ↦ deriv (fun s ↦ deriv (fun w ↦ γ_fam s w i) z) 0) =
        deriv (fun z ↦ u z i) := funext fun z ↦ by
      rw [deriv_s_deriv_x (hγi i) 0 z]; congr 1; exact funext fun w ↦ (hu_c w i).symm
    have hc2 := deriv_s_deriv_x hdi 0 x; rw [hc1] at hc2
    rw [funext fun s ↦ deriv_deriv_coord (hγs s) i x, deriv_deriv_coord hu_sm i x, ← hc2]
    exact (((smooth_uncurry_deriv_x hdi).comp
      (contDiff_id.prodMk contDiff_const)).differentiable (by simp) 0).hasDerivAt

/-- Every smooth family of closed unimodular lifts with $\gamma_0 = \Gamma$ induces a unimodular
tangent vector. -/
theorem isUnimodularTangentVec_of_smooth_family {T : ℝ} {Γ : ℝ → Fin 3 → ℝ}
    {γ_fam : ℝ → ℝ → Fin 3 → ℝ} (hγ : ContDiff ℝ ∞ (Function.uncurry γ_fam))
    (h0 : γ_fam 0 = Γ) (hunim : ∀ s : ℝ, IsClosedUnimodularLift3 T (γ_fam s)) :
    IsUnimodularTangentVec T Γ (fun x ↦ deriv (fun s ↦ γ_fam s x) 0) := by
  obtain ⟨hu_sm, hd0, hd1, hd2⟩ := family_jet_hasDerivAt hγ
  refine ⟨hu_sm, fun x ↦ by
    dsimp only; congr 1; exact funext fun s ↦ (hunim s).periodic x, fun x ↦ ?_⟩
  have hdet := hasDerivAt_det3_vec (hd0 x) (hd1 x) (hd2 x)
  rw [show (fun t ↦ det3 (γ_fam t x) (deriv (γ_fam t) x) (deriv (deriv (γ_fam t)) x)) =
    fun _ ↦ (1 : ℝ) from funext fun t ↦ (hunim t).det3_eq_one x] at hdet
  have hzero := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).unique hdet; rw [h0] at hzero; exact hzero.symm

/-- Every unimodular tangent vector $u$ along a closed unimodular lift $\Gamma$ is realized as
$\left.\frac{d}{ds}\right|_{s=0} \gamma_s$ for a smooth family of closed unimodular lifts. -/
theorem exists_smooth_unimodular_deformation {T : ℝ} {Γ u : ℝ → Fin 3 → ℝ}
    (hΓ : IsClosedUnimodularLift3 T Γ) (hu : IsUnimodularTangentVec T Γ u) :
    ∃ γ_fam : ℝ → ℝ → Fin 3 → ℝ, ContDiff ℝ ∞ (Function.uncurry γ_fam) ∧ γ_fam 0 = Γ ∧
      (∀ s : ℝ, IsClosedUnimodularLift3 T (γ_fam s)) ∧
      ∀ x : ℝ, deriv (fun s ↦ γ_fam s x) 0 = u x := by
  let c₂ : ℝ → ℝ := fun x ↦ det3 (Γ x) (deriv u x) (deriv (deriv u) x) +
    det3 (u x) (deriv Γ x) (deriv (deriv u) x) + det3 (u x) (deriv u x) (deriv (deriv Γ) x)
  let c₃ : ℝ → ℝ := fun x ↦ det3 (u x) (deriv u x) (deriv (deriv u) x)
  have hc₂_sm : ContDiff ℝ ∞ c₂ :=
    ((contDiff_det3_any hΓ.contDiff (hu.contDiff.iterate_deriv 1)
        (hu.contDiff.iterate_deriv 2)).add
      (contDiff_det3_any hu.contDiff (hΓ.contDiff.iterate_deriv 1)
        (hu.contDiff.iterate_deriv 2))).add
      (contDiff_det3_any hu.contDiff (hu.contDiff.iterate_deriv 1) (hΓ.contDiff.iterate_deriv 2))
  have hc₃_sm : ContDiff ℝ ∞ c₃ :=
    contDiff_det3_any hu.contDiff (hu.contDiff.iterate_deriv 1) (hu.contDiff.iterate_deriv 2)
  have hc₂_per : Function.Periodic c₂ T := fun x ↦ by
    dsimp [c₂]; rw [hΓ.periodic x, (periodic_deriv3 hΓ.periodic) x,
      (periodic_deriv3 (periodic_deriv3 hΓ.periodic)) x, hu.periodic x,
      (periodic_deriv3 hu.periodic) x, (periodic_deriv3 (periodic_deriv3 hu.periodic)) x]
  have hc₃_per : Function.Periodic c₃ T := fun x ↦ by
    dsimp [c₃]; rw [hu.periodic x, (periodic_deriv3 hu.periodic) x,
      (periodic_deriv3 (periodic_deriv3 hu.periodic)) x]
  let R : ℝ → ℝ := fun x ↦ |c₂ x| + |c₃ x|
  have hR_per : Function.Periodic R T := fun x ↦ by dsimp [R]; rw [hc₂_per x, hc₃_per x]
  obtain ⟨x_max, -, hx_max⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, hΓ.period_pos.le⟩
    (hc₂_sm.continuous.abs.add hc₃_sm.continuous.abs).continuousOn
  let M : ℝ := R x_max
  have hR_le : ∀ x : ℝ, R x ≤ M := fun x ↦ by
    let k : ℤ := ⌊x / T⌋; let r : ℝ := x - k * T
    have hr0 : 0 ≤ r := by
      have hm := mul_le_mul_of_nonneg_right (Int.floor_le (x / T)) hΓ.period_pos.le
      rw [div_mul_cancel₀ _ hΓ.period_pos.ne'] at hm; dsimp [r, k]; linarith
    have hrT : r ≤ T := by
      have hm := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (x / T)) hΓ.period_pos
      rw [div_mul_cancel₀ _ hΓ.period_pos.ne', add_one_mul] at hm; dsimp [r, k]; linarith
    rw [show R x = R r by dsimp [r]; rw [hR_per.sub_int_mul_eq k]]; exact hx_max ⟨hr0, hrT⟩
  let δ : ℝ := min (1 / 2) (1 / (4 * (M + 1)))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by
    have : 0 ≤ M := add_nonneg (abs_nonneg _) (abs_nonneg _); positivity)
  let ψ : ℝ → ℝ := fun s ↦ s / (1 + (s / δ) ^ 2)
  have hψ_den : ∀ s : ℝ, 0 < 1 + (s / δ) ^ 2 := fun s ↦ by positivity
  have hψ_sm : ContDiff ℝ ∞ ψ := contDiff_id.div (contDiff_const.add ((contDiff_id.div
    contDiff_const (fun _ ↦ hδ_pos.ne')).pow 2)) fun s ↦ (hψ_den s).ne'
  have hψ0 : ψ 0 = 0 := by simp [ψ]
  have hdψ0 : HasDerivAt ψ 1 0 := by
    have hden : HasDerivAt (fun s : ℝ ↦ 1 + (s / δ) ^ 2) 0 0 := by
      convert (hasDerivAt_const (0 : ℝ) 1).add (((hasDerivAt_id' (0 : ℝ)).div_const δ).pow 2)
        using 1; simp
    convert (hasDerivAt_id' (0 : ℝ)).fun_div hden (by norm_num) using 1; norm_num
  have hψ_le : ∀ s : ℝ, |ψ s| ≤ δ := fun s ↦ by
    have hsq : 2 * |s / δ| ≤ 1 + (s / δ) ^ 2 := by
      nlinarith [sq_nonneg (|s / δ| - 1), sq_abs (s / δ)]
    have hq : |s / δ| / (1 + (s / δ) ^ 2) ≤ 1 :=
      (div_le_one (hψ_den s)).mpr (by linarith [abs_nonneg (s / δ)])
    rw [show ψ s = δ * ((s / δ) / (1 + (s / δ) ^ 2)) by dsimp [ψ]; field_simp [hδ_pos.ne'],
      abs_mul, abs_of_pos hδ_pos, abs_div, abs_of_pos (hψ_den s)]
    exact mul_le_of_le_one_right hδ_pos.le hq
  let σ : ℝ → ℝ → Fin 3 → ℝ := fun s x ↦ Γ x + ψ s • u x
  have hσ_det : ∀ s x : ℝ, det3 (σ s x) (deriv (σ s) x) (deriv (deriv (σ s)) x) =
      1 + ψ s ^ 2 * c₂ x + ψ s ^ 3 * c₃ x := fun s x ↦ by
    have hd1 : deriv (σ s) = fun z ↦ deriv Γ z + ψ s • deriv u z := funext fun z ↦
      ((hΓ.contDiff.differentiable (by simp) z).hasDerivAt.add
        ((hu.contDiff.differentiable (by simp) z).hasDerivAt.const_smul (ψ s))).deriv
    have hd2 : deriv (deriv (σ s)) x = deriv (deriv Γ) x + ψ s • deriv (deriv u) x := by
      rw [hd1]; exact (((hΓ.contDiff.iterate_deriv 1).differentiable (by simp) x).hasDerivAt.add
        (((hu.contDiff.iterate_deriv 1).differentiable (by simp)
          x).hasDerivAt.const_smul (ψ s))).deriv
    rw [hd2, congrFun hd1 x]; dsimp only [σ, c₂, c₃]
    simp only [det3_add_left, det3_add_mid, det3_add_right, det3_smul_left, det3_smul_mid,
      det3_smul_right]; linear_combination hΓ.det3_eq_one x + ψ s * hu.linearized_det3 x
  have hΔ_pos : ∀ s x : ℝ, 0 < 1 + ψ s ^ 2 * c₂ x + ψ s ^ 3 * c₃ x := fun s x ↦ by
    have hδ1 : δ ≤ 1 / 2 := min_le_left _ _; have hδM : δ ≤ 1 / (4 * (M + 1)) := min_le_right _ _
    have hp2 : |ψ s| ^ 2 ≤ δ := by
      rw [sq]; exact (mul_le_mul (hψ_le s) ((hψ_le s).trans hδ1)
        (abs_nonneg _) hδ_pos.le).trans (by linarith)
    have hp3 : |ψ s| ^ 3 ≤ δ := by
      rw [pow_succ]; exact (mul_le_mul hp2 ((hψ_le s).trans hδ1)
        (abs_nonneg _) hδ_pos.le).trans (by linarith)
    have hbnd : |ψ s ^ 2 * c₂ x + ψ s ^ 3 * c₃ x| ≤ δ * R x := (abs_add_le _ _).trans (by
      rw [abs_mul, abs_mul, abs_pow, abs_pow]; dsimp [R]; rw [mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right hp2 (abs_nonneg _))
        (mul_le_mul_of_nonneg_right hp3 (abs_nonneg _)))
    have hδR : δ * R x ≤ 1 / 4 := (mul_le_mul hδM (hR_le x)
      (add_nonneg (abs_nonneg _) (abs_nonneg _)) (by positivity)).trans (by
      have hM0 : 0 ≤ M := add_nonneg (abs_nonneg _) (abs_nonneg _)
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]; linarith)
    linarith [(abs_le.mp (hbnd.trans hδR)).1]
  let γ_fam : ℝ → ℝ → Fin 3 → ℝ := fun s ↦ unimodularNormalize3 (σ s)
  have hφ_eq : ∀ s x : ℝ,
      Real.signedCbrt (det3 (σ s x) (deriv (σ s) x) (deriv (deriv (σ s)) x))⁻¹ =
        ((1 + ψ s ^ 2 * c₂ x + ψ s ^ 3 * c₃ x)⁻¹) ^ ((1 : ℝ) / 3) := fun s x ↦ by
    rw [hσ_det s x]; exact Real.signedCbrt_of_nonneg (inv_nonneg.mpr (hΔ_pos s x).le)
  refine ⟨γ_fam, ?_, ?_, ?_, ?_⟩
  · let Δ2 : ℝ × ℝ → ℝ := fun p ↦ 1 + ψ p.1 ^ 2 * c₂ p.2 + ψ p.1 ^ 3 * c₃ p.2
    have hΔ2_sm : ContDiff ℝ ∞ Δ2 :=
      (contDiff_const.add (((hψ_sm.comp contDiff_fst).pow 2).mul (hc₂_sm.comp contDiff_snd))).add
        (((hψ_sm.comp contDiff_fst).pow 3).mul (hc₃_sm.comp contDiff_snd))
    have hφ2_sm : ContDiff ℝ ∞ (fun p ↦ (Δ2 p)⁻¹ ^ ((1 : ℝ) / 3)) :=
      (hΔ2_sm.inv fun q ↦ (hΔ_pos q.1 q.2).ne').rpow_const_of_ne
        fun q ↦ inv_ne_zero (hΔ_pos q.1 q.2).ne'
    refine contDiff_pi.mpr fun i ↦ ?_
    rw [show (fun p : ℝ × ℝ ↦ Function.uncurry γ_fam p i) =
        fun p ↦ (Δ2 p)⁻¹ ^ ((1 : ℝ) / 3) * (Γ p.2 i + ψ p.1 * u p.2 i) from
      funext fun ⟨s, x⟩ ↦ by dsimp [γ_fam, σ, Δ2]; rw [unimodularNormalize3_apply, hφ_eq s x]; rfl]
    exact hφ2_sm.mul ((((contDiff_pi.mp hΓ.contDiff) i).comp contDiff_snd).add
      ((hψ_sm.comp contDiff_fst).mul (((contDiff_pi.mp hu.contDiff) i).comp contDiff_snd)))
  · funext x i; dsimp [γ_fam, σ]; rw [unimodularNormalize3_apply, hφ_eq 0 x, hψ0]
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]; norm_num
  · intro s
    have hσ_loc : IsLocallyConvexLift3 (σ s) := (isLocallyConvexLift3_iff _).mpr
      ⟨by change ContDiff ℝ ∞ (Γ + ψ s • u)
          exact hΓ.contDiff.add (contDiff_const.smul hu.contDiff),
       fun x ↦ by rw [hσ_det s x]; exact (hΔ_pos s x).ne'⟩
    refine (isClosedUnimodularLift3_iff _ _).mpr
      ⟨hΓ.period_pos, isUnimodularLift3_unimodularNormalize3 hσ_loc, fun x ↦ ?_⟩
    dsimp [γ_fam]; rw [unimodularNormalize3_apply, unimodularNormalize3_apply, hφ_eq s (x + T),
      hφ_eq s x, hc₂_per x, hc₃_per x]; dsimp [σ]; rw [hΓ.periodic x, hu.periodic x]
  · intro x
    let d : ℝ → ℝ := fun s ↦ (1 + ψ s ^ 2 * c₂ x + ψ s ^ 3 * c₃ x)⁻¹
    let φx : ℝ → ℝ := fun s ↦ d s ^ ((1 : ℝ) / 3)
    have hd_0 : HasDerivAt (fun s ↦ 1 + ψ s ^ 2 * c₂ x + ψ s ^ 3 * c₃ x) 0 0 := by
      convert ((hasDerivAt_const (0 : ℝ) 1).add ((hdψ0.pow 2).mul_const (c₂ x))).add
        ((hdψ0.pow 3).mul_const (c₃ x)) using 1; rw [hψ0]; ring
    have hdφx_0 : HasDerivAt φx 0 0 := by
      have hdd_0 : HasDerivAt d 0 0 := by
        convert hd_0.inv (by rw [hψ0]; norm_num :
          1 + ψ 0 ^ 2 * c₂ x + ψ 0 ^ 3 * c₃ x ≠ 0) using 1; simp
      convert hdd_0.rpow_const (p := (1 : ℝ) / 3) (Or.inl (by dsimp [d]; rw [hψ0]; norm_num))
        using 1; ring
    have hφx0 : φx 0 = 1 := by dsimp [φx, d]; rw [hψ0]; norm_num
    refine (hasDerivAt_pi.mpr fun i ↦ ?_).deriv
    rw [show (fun s ↦ γ_fam s x i) = fun s ↦ φx s * (Γ x i + ψ s * u x i) from funext fun s ↦ by
      dsimp [γ_fam, σ, φx, d]; rw [unimodularNormalize3_apply, hφ_eq s x]; rfl]
    convert hdφx_0.fun_mul ((hasDerivAt_const (0 : ℝ) (Γ x i)).add (hdψ0.mul_const (u x i)))
      using 1; simp [hφx0]

/-- Infinitesimal $\mathfrak{sl}_3(\mathbb{R})$ field $x \mapsto X \Gamma(x)$ ($\mathrm{tr}(X)=0$)
is a unimodular tangent vector. -/
theorem isUnimodularTangentVec_sl3Lie {T : ℝ} {Γ : ℝ → Fin 3 → ℝ}
    (hΓ : ContDiff ℝ ∞ Γ) (hpΓ : Function.Periodic Γ T) {X : Matrix (Fin 3) (Fin 3) ℝ}
    (hX : X.trace = 0) : IsUnimodularTangentVec T Γ (fun x ↦ X *ᵥ Γ x) := by
  refine ⟨contDiff_mulVec_const3 X hΓ, fun x ↦ by dsimp only; rw [hpΓ x], fun x ↦ ?_⟩
  have hd1 : deriv (fun t ↦ X *ᵥ Γ t) = fun t ↦ X *ᵥ deriv Γ t :=
    funext fun t ↦ deriv_mulVec_const3 X (hΓ.differentiable (by simp) t)
  have hd2 : deriv (deriv (fun t ↦ X *ᵥ Γ t)) x = X *ᵥ deriv (deriv Γ) x := by
    rw [hd1]; exact deriv_mulVec_const3 X ((hΓ.iterate_deriv 1).differentiable (by simp) x)
  rw [congrFun hd1 x, hd2, det3_mulVec_add, hX, zero_mul]

/-- Matrix $X = (\mathrm{frameMatrix3}\,u\,0)(\mathrm{frameMatrix3}\,\Gamma\,0)^{-1}$. -/
def gaugeFixMatrix (Γ u : ℝ → Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  frameMatrix3 u 0 * (frameMatrix3 Γ 0)⁻¹
/-- Definitional unfolding of `gaugeFixMatrix`. -/
theorem gaugeFixMatrix_def (Γ u : ℝ → Fin 3 → ℝ) :
    gaugeFixMatrix Γ u = frameMatrix3 u 0 * (frameMatrix3 Γ 0)⁻¹ := by rfl

/-- Gauge-fixed representative $u_0(x) = u(x) - (\mathrm{gaugeFixMatrix}\,\Gamma\,u)\Gamma(x)$. -/
def gaugeFixTangentVec (Γ u : ℝ → Fin 3 → ℝ) (x : ℝ) : Fin 3 → ℝ :=
  u x - gaugeFixMatrix Γ u *ᵥ Γ x
/-- Definitional unfolding of `gaugeFixTangentVec`. -/
theorem gaugeFixTangentVec_def (Γ u : ℝ → Fin 3 → ℝ) (x : ℝ) :
    gaugeFixTangentVec Γ u x = u x - gaugeFixMatrix Γ u *ᵥ Γ x := by rfl
/-- Evaluation of `gaugeFixTangentVec`. -/
@[simp, grind =] theorem gaugeFixTangentVec_apply (Γ u : ℝ → Fin 3 → ℝ) (x : ℝ) :
    gaugeFixTangentVec Γ u x = u x - gaugeFixMatrix Γ u *ᵥ Γ x := by rfl

private lemma frameMatrix3_add_sub {u v : ℝ → Fin 3 → ℝ} (hu : ContDiff ℝ ∞ u)
    (hv : ContDiff ℝ ∞ v) (x : ℝ) :
    frameMatrix3 (u + v) x = frameMatrix3 u x + frameMatrix3 v x ∧
      frameMatrix3 (u - v) x = frameMatrix3 u x - frameMatrix3 v x := by
  have ha1 : deriv (u + v) = deriv u + deriv v :=
    funext fun z ↦ deriv_add (hu.differentiable (by simp) z) (hv.differentiable (by simp) z)
  have ha2 : deriv (deriv u + deriv v) x = deriv (deriv u) x + deriv (deriv v) x :=
    deriv_add ((hu.iterate_deriv 1).differentiable (by simp) x)
      ((hv.iterate_deriv 1).differentiable (by simp) x)
  have hs1 : deriv (u - v) = deriv u - deriv v :=
    funext fun z ↦ deriv_sub (hu.differentiable (by simp) z) (hv.differentiable (by simp) z)
  have hs2 : deriv (deriv u - deriv v) x = deriv (deriv u) x - deriv (deriv v) x :=
    deriv_sub ((hu.iterate_deriv 1).differentiable (by simp) x)
      ((hv.iterate_deriv 1).differentiable (by simp) x)
  exact ⟨by ext i j; fin_cases j <;> simp [frameMatrix3, ha1, ha2],
    by ext i j; fin_cases j <;> simp [frameMatrix3, hs1, hs2]⟩

private lemma gaugeFixMatrix_mul_frameMatrix3 {Γ : ℝ → Fin 3 → ℝ} (hΓ : IsUnimodularLift3 Γ)
    (u : ℝ → Fin 3 → ℝ) : gaugeFixMatrix Γ u * frameMatrix3 Γ 0 = frameMatrix3 u 0 := by
  have hU : IsUnit (frameMatrix3 Γ 0).det := frameMatrix3_det_unit hΓ
  rw [gaugeFixMatrix_def, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hU, Matrix.mul_one]

/-- For unimodular $\Gamma$ and unimodular tangent vector $u$, `gaugeFixMatrix Γ u` is traceless. -/
theorem gaugeFixMatrix_trace_eq_zero {T : ℝ} {Γ u : ℝ → Fin 3 → ℝ}
    (hΓ : IsUnimodularLift3 Γ) (hu : IsUnimodularTangentVec T Γ u) :
    (gaugeFixMatrix Γ u).trace = 0 := by
  have hmat := gaugeFixMatrix_mul_frameMatrix3 hΓ u
  have hcol : ∀ j : Fin 3, gaugeFixMatrix Γ u *ᵥ deriv^[j.1] Γ 0 = deriv^[j.1] u 0 := fun j ↦ by
    ext i; exact congrFun (congrFun hmat i) j
  have htr := det3_mulVec_add (gaugeFixMatrix Γ u) (Γ 0) (deriv Γ 0) (deriv (deriv Γ) 0)
  rw [show gaugeFixMatrix Γ u *ᵥ Γ 0 = u 0 by simpa using hcol 0,
    show gaugeFixMatrix Γ u *ᵥ deriv Γ 0 = deriv u 0 by simpa using hcol 1,
    show gaugeFixMatrix Γ u *ᵥ deriv (deriv Γ) 0 = deriv (deriv u) 0 by simpa using hcol 2,
    hu.linearized_det3 0, hΓ.det3_eq_one 0, mul_one] at htr
  exact htr.symm

private lemma isGaugeFixedTangentVec_iff_frameMatrix3_zero (u : ℝ → Fin 3 → ℝ) :
    IsGaugeFixedTangentVec u ↔ frameMatrix3 u 0 = 0 := by
  refine ⟨fun ⟨h0, h1, h2⟩ ↦ by ext i j; fin_cases j <;> simp [frameMatrix3, h0, h1, h2],
    fun h ↦ ⟨?_, ?_, ?_⟩⟩ <;> ext i
  · exact congrFun (congrFun h i) 0
  · exact congrFun (congrFun h i) 1
  · exact congrFun (congrFun h i) 2

/-- `gaugeFixTangentVec Γ u` is gauge-fixed at $0$ when $\Gamma$ is unimodular and $u$ smooth. -/
theorem isGaugeFixedTangentVec_gaugeFixTangentVec {Γ u : ℝ → Fin 3 → ℝ}
    (hΓ : IsUnimodularLift3 Γ) (hu : ContDiff ℝ ∞ u) :
    IsGaugeFixedTangentVec (gaugeFixTangentVec Γ u) := by
  rw [isGaugeFixedTangentVec_iff_frameMatrix3_zero]
  change frameMatrix3 (u - fun x ↦ gaugeFixMatrix Γ u *ᵥ Γ x) 0 = 0
  rw [(frameMatrix3_add_sub hu (contDiff_mulVec_const3 _ hΓ.contDiff) 0).2,
    frameMatrix3_mulVec_const hΓ.contDiff 0, gaugeFixMatrix_mul_frameMatrix3 hΓ u, sub_self]

/-- `gaugeFixTangentVec Γ u` remains a unimodular tangent vector along $\Gamma$. -/
theorem isUnimodularTangentVec_gaugeFixTangentVec {T : ℝ} {Γ u : ℝ → Fin 3 → ℝ}
    (hΓ : IsClosedUnimodularLift3 T Γ) (hu : IsUnimodularTangentVec T Γ u) :
    IsUnimodularTangentVec T Γ (gaugeFixTangentVec Γ u) :=
  hu.sub (isUnimodularTangentVec_sl3Lie hΓ.contDiff hΓ.periodic
    (gaugeFixMatrix_trace_eq_zero hΓ.isUnimodularLift3 hu))

/-- If $u$ is already gauge-fixed at $0$, then `gaugeFixTangentVec Γ u = u`. -/
theorem gaugeFixTangentVec_eq_self_of_isGaugeFixed {Γ u : ℝ → Fin 3 → ℝ}
    (huf : IsGaugeFixedTangentVec u) : gaugeFixTangentVec Γ u = u := by
  funext x; rw [gaugeFixTangentVec_apply, gaugeFixMatrix_def,
    (isGaugeFixedTangentVec_iff_frameMatrix3_zero u).mp huf, zero_mul, zero_mulVec, sub_zero]

/-- Adding $x \mapsto X \Gamma(x)$ leaves `gaugeFixTangentVec Γ u` unchanged. -/
theorem gaugeFixTangentVec_add_mulVec {Γ u : ℝ → Fin 3 → ℝ}
    (hΓ : IsUnimodularLift3 Γ) (hu : ContDiff ℝ ∞ u) (X : Matrix (Fin 3) (Fin 3) ℝ) :
    gaugeFixTangentVec Γ (fun x ↦ u x + X *ᵥ Γ x) = gaugeFixTangentVec Γ u := by
  have hU : IsUnit (frameMatrix3 Γ 0).det := frameMatrix3_det_unit hΓ
  have hmat : gaugeFixMatrix Γ (u + fun x ↦ X *ᵥ Γ x) = gaugeFixMatrix Γ u + X := by
    rw [gaugeFixMatrix_def, (frameMatrix3_add_sub hu (contDiff_mulVec_const3 X hΓ.contDiff) 0).1,
      frameMatrix3_mulVec_const hΓ.contDiff 0, Matrix.add_mul, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hU, Matrix.mul_one, ← gaugeFixMatrix_def]
  funext x; change gaugeFixTangentVec Γ (u + fun z ↦ X *ᵥ Γ z) x = _
  rw [gaugeFixTangentVec_apply, hmat, add_mulVec, Pi.add_apply, gaugeFixTangentVec_apply]; abel

/-- Unique $\mathfrak{sl}_3(\mathbb{R})$ gauge-slice decomposition at $x = 0$. -/
theorem existsUnique_sl3_gaugeFix {T : ℝ} {Γ u : ℝ → Fin 3 → ℝ}
    (hΓ : IsClosedUnimodularLift3 T Γ) (hu : IsUnimodularTangentVec T Γ u) :
    ∃! X : Matrix (Fin 3) (Fin 3) ℝ, X.trace = 0 ∧
      IsUnimodularTangentVec T Γ (fun x ↦ u x - X *ᵥ Γ x) ∧
      IsGaugeFixedTangentVec (fun x ↦ u x - X *ᵥ Γ x) := by
  have hU : IsUnit (frameMatrix3 Γ 0).det := frameMatrix3_det_unit hΓ.isUnimodularLift3
  refine ⟨gaugeFixMatrix Γ u, ⟨gaugeFixMatrix_trace_eq_zero hΓ.isUnimodularLift3 hu,
    isUnimodularTangentVec_gaugeFixTangentVec hΓ hu,
    isGaugeFixedTangentVec_gaugeFixTangentVec hΓ.isUnimodularLift3 hu.contDiff⟩, ?_⟩
  rintro X ⟨-, -, hgf⟩
  have hf : frameMatrix3 (u - fun x ↦ X *ᵥ Γ x) 0 = 0 :=
    (isGaugeFixedTangentVec_iff_frameMatrix3_zero _).mp hgf
  rw [(frameMatrix3_add_sub hu.contDiff (contDiff_mulVec_const3 X hΓ.contDiff) 0).2,
    frameMatrix3_mulVec_const hΓ.contDiff 0, sub_eq_zero] at hf
  calc X = X * (frameMatrix3 Γ 0 * (frameMatrix3 Γ 0)⁻¹) := by
        rw [Matrix.mul_nonsing_inv _ hU, Matrix.mul_one]
    _ = gaugeFixMatrix Γ u := by rw [← Matrix.mul_assoc, ← hf, gaugeFixMatrix_def]

end Papers.arxiv_2603_19872
