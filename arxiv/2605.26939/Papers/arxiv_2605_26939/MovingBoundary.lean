module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Colin Rogers, Adriana C. Briozzo, "Hybrid
   Ermakov-Ray-Reid/Painlevé II Symmetry Reduction: Application to a Class of Moving Boundary
   Problems", arXiv:2605.26939, https://arxiv.org/abs/2605.26939. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_26939.SymmetryReductionODE

/-!
# Moving Boundary Problems of Stefan Type via Ermakov--Ray--Reid / Painlevé II Reduction

This module formalizes under standard Lean axioms the class of moving boundary problems of
Stefan type for the extended two-component coupled modified Korteweg--de Vries (mKdV) system on
the spacetime slab bounded by `x = Σ₁(t) = γ₁ * (t + a)^(1/3)` and
`x = Σ₂(t) = γ₂ * (t + a)^(1/3)` (`γ₁ < γ₂`, `t > 0`), together with the symmetry-reduction
derivations identifying the boundary exponents `i = j = l = -1` and boundary parameters
`L_m = P_m = γ₁ * Φ(γ₁)` and `M_m = R_m = γ₂ * Ψ(γ₂)` from the homogeneous hybrid
Ermakov--Ray--Reid / Painlevé II system.

## Main declarations

* `Papers.arxiv_2605_26939.movingBoundaryCurve`,
  `Papers.arxiv_2605_26939.movingBoundaryRegion`: moving boundary trajectories
  `Σ(t) = γ * (t + a)^(1/3)` and the open moving spacetime interior slab `{(t, x) | 0 < t ∧
  0 < t + a ∧ Σ₁(t) < x ∧ x < Σ₂(t)}`.
* `Papers.arxiv_2605_26939.movingBoundaryFirstFlux`,
  `Papers.arxiv_2605_26939.movingBoundarySecondFlux`,
  `Papers.arxiv_2605_26939.reducedBoundaryFirstFlux`,
  `Papers.arxiv_2605_26939.reducedBoundarySecondFlux`: Stefan-type boundary flux operators and
  their similarity-reduced counterparts.
* `Papers.arxiv_2605_26939.SatisfiesMovingBoundaryProblem`: full classical moving boundary
  problem predicate combining the coupled mKdV system (`μ = -2`) on the interior slab with the
  four boundary conditions on `x = Σ₁(t)` and `x = Σ₂(t)` for `t > 0`.
* `Papers.arxiv_2605_26939.constraint_I_of_errPainleve`,
  `Papers.arxiv_2605_26939.constraint_II_of_errPainleve`,
  `Papers.arxiv_2605_26939.constraint_III_eq_Lm`,
  `Papers.arxiv_2605_26939.constraint_IV_eq_Mm`: boundary exponent identification and parameter
  matching under the similarity ansatz.
* `Papers.arxiv_2605_26939.satisfiesMovingBoundaryProblem_matched_iff`,
  `Papers.arxiv_2605_26939.satisfiesMovingBoundaryProblem_of_isERRPainleveIISolutionOn`,
  `Papers.arxiv_2605_26939.satisfiesMovingBoundaryProblem_similarityAnsatz_iff`: bidirectional
  characterizations and constructive reduction from the homogeneous hybrid Ermakov--Ray--Reid /
  Painlevé II system to the moving boundary problem, plus an explicit non-vacuous benchmark
  witness `Papers.arxiv_2605_26939.exists_satisfiesMovingBoundaryProblem`.

## Source correspondence

`Roger_Briozzo_2026.tex` (Section 3, lines 160--238):
* Moving boundary curves and interior region (line 163): `movingBoundaryCurve`,
  `movingBoundaryRegion`, `isOpen_movingBoundaryRegion`,
  `movingBoundaryRegion_subset_similarityDomain`.
* Boundary conditions `\eqref{3.1}`--`\eqref{3.4}` (lines 167--181): `movingBoundaryFirstFlux`,
  `movingBoundarySecondFlux`, `SatisfiesMovingBoundaryProblem`.
* Derivation I `\eqref{3.5}`--`\eqref{3.8}` (lines 184--206): `reducedBoundaryFirstFlux`,
  `reducedBoundaryFirstFlux_eq_mul_boundary_vel`, `constraint_I_exponent_of_pos`,
  `constraint_I_flux_iff`, `constraint_I_param_iff`, `constraint_I_of_errPainleve`.
* Derivation II `\eqref{3.9}` (lines 208--218): `reducedBoundarySecondFlux`,
  `reducedBoundarySecondFlux_eq_mul_boundary_vel`, `constraint_II_exponent_of_pos`,
  `constraint_II_flux_iff`, `constraint_II_param_iff`, `constraint_II_of_errPainleve`.
* Derivation III `\eqref{3.10}` (lines 220--228): `constraint_III_exponent_of_pos`,
  `constraint_III_param_iff`, `constraint_III_eq_Lm`.
* Derivation IV `\eqref{3.11}` (lines 229--238): `constraint_IV_exponent_of_pos`,
  `constraint_IV_param_iff`, `constraint_IV_eq_Mm`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Real Set
open scoped Topology ContDiff

namespace Papers.arxiv_2605_26939

/-! ### Moving boundary curves and open moving spacetime slab -/

/-- Moving boundary trajectory `Σ(t) = γ * (t + a)^(1/3)` parametrized by similarity location
`γ` and time shift `a`. -/
def movingBoundaryCurve (γ a t : ℝ) : ℝ :=
  γ * (t + a) ^ (1 / 3 : ℝ)

/-- Explicit function-level formula for `movingBoundaryCurve`. -/
theorem movingBoundaryCurve_def (γ a : ℝ) :
    movingBoundaryCurve γ a = fun t ↦ γ * (t + a) ^ (1 / 3 : ℝ) :=
  rfl

/-- Pointwise evaluation of `movingBoundaryCurve`. -/
@[simp, grind =]
theorem movingBoundaryCurve_apply (γ a t : ℝ) :
    movingBoundaryCurve γ a t = γ * (t + a) ^ (1 / 3 : ℝ) :=
  rfl

/-- Evaluating the similarity coordinate `ξ = x / (t + a)^(1/3)` along
`x = movingBoundaryCurve γ a t` recovers the constant similarity coordinate `γ` whenever
`0 < t + a`. -/
theorem similarityVar_movingBoundaryCurve {γ a t : ℝ} (ht : 0 < t + a) :
    similarityVar a (1 / 3 : ℝ) t (movingBoundaryCurve γ a t) = γ := by
  rw [similarityVar_apply, movingBoundaryCurve_apply]
  exact mul_div_cancel_right₀ γ (rpow_pos_of_pos ht (1 / 3 : ℝ)).ne'

/-- Exact derivative `HasDerivAt` of `movingBoundaryCurve γ a` at `t` when `0 < t + a`. -/
theorem hasDerivAt_movingBoundaryCurve {γ a t : ℝ} (ht : 0 < t + a) :
    HasDerivAt (movingBoundaryCurve γ a) ((1 / 3 : ℝ) * γ * (t + a) ^ (-2 / 3 : ℝ)) t := by
  have hshift : HasDerivAt (fun s : ℝ ↦ s + a) 1 t := (hasDerivAt_id t).add_const a
  have hrpow : HasDerivAt (fun s : ℝ ↦ (s + a) ^ (1 / 3 : ℝ))
      (1 * (1 / 3 : ℝ) * (t + a) ^ ((1 / 3 : ℝ) - 1)) t :=
    hshift.rpow_const (Or.inl ht.ne')
  have hmul : HasDerivAt (fun s : ℝ ↦ γ * (s + a) ^ (1 / 3 : ℝ))
      (γ * (1 * (1 / 3 : ℝ) * (t + a) ^ ((1 / 3 : ℝ) - 1))) t :=
    hrpow.const_mul γ
  change HasDerivAt (movingBoundaryCurve γ a)
    ((1 / 3 : ℝ) * γ * (t + a) ^ (-2 / 3 : ℝ)) t
  refine hmul.congr_deriv ?_
  have hexp : (1 / 3 : ℝ) - 1 = -2 / 3 := by norm_num
  rw [hexp]
  ring

/-- Differentiability of `movingBoundaryCurve γ a` at `t` when `0 < t + a`. -/
theorem differentiableAt_movingBoundaryCurve {γ a t : ℝ} (ht : 0 < t + a) :
    DifferentiableAt ℝ (movingBoundaryCurve γ a) t :=
  (hasDerivAt_movingBoundaryCurve ht).differentiableAt

/-- Explicit formula for `deriv (movingBoundaryCurve γ a) t` when `0 < t + a`. -/
theorem deriv_movingBoundaryCurve {γ a t : ℝ} (ht : 0 < t + a) :
    deriv (movingBoundaryCurve γ a) t = (1 / 3 : ℝ) * γ * (t + a) ^ (-2 / 3 : ℝ) :=
  (hasDerivAt_movingBoundaryCurve ht).deriv

/-- Strict ordering `γ₁ < γ₂` implies `movingBoundaryCurve γ₁ a t < movingBoundaryCurve γ₂ a t`
whenever `0 < t + a`. -/
theorem movingBoundaryCurve_strictMono {γ₁ γ₂ a t : ℝ} (hγ : γ₁ < γ₂) (ht : 0 < t + a) :
    movingBoundaryCurve γ₁ a t < movingBoundaryCurve γ₂ a t :=
  mul_lt_mul_of_pos_right hγ (rpow_pos_of_pos ht (1 / 3 : ℝ))

/-- Positivity of `movingBoundaryCurve γ a t` when `0 < γ` and `0 < t + a`. -/
theorem movingBoundaryCurve_pos_of_pos {γ a t : ℝ} (hγ : 0 < γ) (ht : 0 < t + a) :
    0 < movingBoundaryCurve γ a t :=
  mul_pos hγ (rpow_pos_of_pos ht (1 / 3 : ℝ))

/-- Nonvanishing of `movingBoundaryCurve γ a t` when `γ ≠ 0` and `0 < t + a`. -/
theorem movingBoundaryCurve_ne_zero {γ a t : ℝ} (hγ : γ ≠ 0) (ht : 0 < t + a) :
    movingBoundaryCurve γ a t ≠ 0 :=
  mul_ne_zero hγ (rpow_pos_of_pos ht (1 / 3 : ℝ)).ne'

/-- Factorization `(x * y)^z = x^z * y^z` valid for any `x : ℝ` when `0 < y`. -/
private theorem rpow_mul_pos {x y z : ℝ} (hy : 0 < y) : (x * y) ^ z = x ^ z * y ^ z := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hxy : x * y < 0 := mul_neg_of_neg_of_pos hx hy
    rw [rpow_def_of_neg hxy, rpow_def_of_neg hx, rpow_def_of_pos hy,
      log_mul hx.ne hy.ne', add_mul, exp_add]
    ring
  · by_cases hz : z = 0 <;> simp [hz]
  · exact mul_rpow hx.le hy.le

/-- Identity `x^(z + 1) = x^z * x` valid for any `x ≠ 0` (positive or negative). -/
private theorem rpow_add_one_of_ne_zero {x z : ℝ} (hx : x ≠ 0) : x ^ (z + 1) = x ^ z * x := by
  rcases lt_trichotomy x 0 with hneg | rfl | hpos
  · have hexp : Real.exp (Real.log x) = -x := by
      rw [← log_neg_eq_log, exp_log (neg_pos.mpr hneg)]
    have hcos : Real.cos ((z + 1) * Real.pi) = -Real.cos (z * Real.pi) := by
      rw [add_mul, one_mul, Real.cos_add_pi]
    rw [rpow_def_of_neg hneg, rpow_def_of_neg hneg, mul_add_one, exp_add, hexp, hcos]
    ring
  · exact (hx rfl).elim
  · exact rpow_add_one hpos.ne' z

/-- Real power expansion `(movingBoundaryCurve γ a t)^i = γ^i * (t + a)^(i / 3)` whenever
`0 < t + a`. -/
theorem movingBoundaryCurve_rpow {γ a t i : ℝ} (ht : 0 < t + a) :
    (movingBoundaryCurve γ a t) ^ i = γ ^ i * (t + a) ^ (i / 3 : ℝ) := by
  rw [movingBoundaryCurve_apply, rpow_mul_pos (rpow_pos_of_pos ht (1 / 3 : ℝ)), ← rpow_mul ht.le]
  congr 2
  ring

/-- Product expansion `(movingBoundaryCurve γ a t)^i * deriv (movingBoundaryCurve γ a) t =
(1 / 3) * γ^(i + 1) * (t + a)^((i - 2) / 3)` whenever `γ ≠ 0` and `0 < t + a`. -/
theorem movingBoundaryCurve_rpow_mul_deriv {γ a t i : ℝ} (hγ : γ ≠ 0) (ht : 0 < t + a) :
    (movingBoundaryCurve γ a t) ^ i * deriv (movingBoundaryCurve γ a) t =
      (1 / 3 : ℝ) * γ ^ (i + 1) * (t + a) ^ ((i - 2) / 3 : ℝ) := by
  rw [movingBoundaryCurve_rpow ht, deriv_movingBoundaryCurve ht]
  have hpow : (t + a) ^ (i / 3 : ℝ) * (t + a) ^ (-2 / 3 : ℝ) = (t + a) ^ ((i - 2) / 3 : ℝ) := by
    rw [← rpow_add ht]
    congr 1
    ring
  calc
    γ ^ i * (t + a) ^ (i / 3 : ℝ) * ((1 / 3 : ℝ) * γ * (t + a) ^ (-2 / 3 : ℝ)) =
        (1 / 3 : ℝ) * (γ ^ i * γ) * ((t + a) ^ (i / 3 : ℝ) * (t + a) ^ (-2 / 3 : ℝ)) := by ring
    _ = (1 / 3 : ℝ) * γ ^ (i + 1) * (t + a) ^ ((i - 2) / 3 : ℝ) := by
      rw [← rpow_add_one_of_ne_zero hγ, hpow]

/-- Reciprocal identity `(movingBoundaryCurve γ a t)^(-1) * deriv (movingBoundaryCurve γ a) t =
(1 / 3) * (t + a)^(-1)` valid for every `γ ≠ 0` and `0 < t + a`. -/
theorem movingBoundaryCurve_inv_mul_deriv {γ a t : ℝ} (hγ : γ ≠ 0) (ht : 0 < t + a) :
    (movingBoundaryCurve γ a t) ^ (-1 : ℝ) * deriv (movingBoundaryCurve γ a) t =
      (1 / 3 : ℝ) * (t + a) ^ (-1 : ℝ) := by
  rw [movingBoundaryCurve_rpow_mul_deriv hγ ht]
  have hexp1 : (-1 : ℝ) + 1 = 0 := by norm_num
  have hexp2 : ((-1 : ℝ) - 2) / 3 = -1 := by norm_num
  rw [hexp1, hexp2, rpow_zero, mul_one]

/-- Open moving spacetime slab between the two moving boundaries `x = Σ₁(t)` and `x = Σ₂(t)` for
`t > 0` and `0 < t + a`. -/
def movingBoundaryRegion (a γ₁ γ₂ : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.1 + a ∧
    movingBoundaryCurve γ₁ a p.1 < p.2 ∧ p.2 < movingBoundaryCurve γ₂ a p.1}

/-- Explicit set-builder formula for `movingBoundaryRegion`. -/
theorem movingBoundaryRegion_def (a γ₁ γ₂ : ℝ) :
    movingBoundaryRegion a γ₁ γ₂ =
      {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.1 + a ∧
        movingBoundaryCurve γ₁ a p.1 < p.2 ∧ p.2 < movingBoundaryCurve γ₂ a p.1} :=
  rfl

/-- Membership characterization for `movingBoundaryRegion`. -/
@[simp, grind =]
theorem mem_movingBoundaryRegion_iff (a γ₁ γ₂ : ℝ) (p : ℝ × ℝ) :
    p ∈ movingBoundaryRegion a γ₁ γ₂ ↔
      0 < p.1 ∧ 0 < p.1 + a ∧
        movingBoundaryCurve γ₁ a p.1 < p.2 ∧ p.2 < movingBoundaryCurve γ₂ a p.1 :=
  Iff.rfl

/-- Characterization of `movingBoundaryRegion a γ₁ γ₂` in terms of the similarity variable `ξ`:
`(t, x)` lies in the moving slab if and only if `0 < t`, `0 < t + a`, and `ξ ∈ (γ₁, γ₂)`. -/
theorem mem_movingBoundaryRegion_iff_similarityVar (a γ₁ γ₂ t x : ℝ) :
    (t, x) ∈ movingBoundaryRegion a γ₁ γ₂ ↔
      0 < t ∧ 0 < t + a ∧ similarityVar a (1 / 3 : ℝ) t x ∈ Ioo γ₁ γ₂ := by
  rw [mem_movingBoundaryRegion_iff, mem_Ioo]
  constructor
  · rintro ⟨ht0, hta, h1, h2⟩
    have hpos : 0 < (t + a) ^ (1 / 3 : ℝ) := rpow_pos_of_pos hta (1 / 3 : ℝ)
    rw [movingBoundaryCurve_apply] at h1 h2
    exact ⟨ht0, hta, (lt_div_iff₀ hpos).mpr h1, (div_lt_iff₀ hpos).mpr h2⟩
  · rintro ⟨ht0, hta, h1, h2⟩
    have hpos : 0 < (t + a) ^ (1 / 3 : ℝ) := rpow_pos_of_pos hta (1 / 3 : ℝ)
    rw [similarityVar_apply] at h1 h2
    exact ⟨ht0, hta, (lt_div_iff₀ hpos).mp h1, (div_lt_iff₀ hpos).mp h2⟩

/-- Equality between `movingBoundaryRegion a γ₁ γ₂` and the intersection of `{p | 0 < p.1}` with
the open similarity cone `similarityDomain a (1 / 3) (Ioo γ₁ γ₂)`. -/
theorem movingBoundaryRegion_eq_inter_similarityDomain (a γ₁ γ₂ : ℝ) :
    movingBoundaryRegion a γ₁ γ₂ =
      {p : ℝ × ℝ | 0 < p.1} ∩ similarityDomain a (1 / 3 : ℝ) (Ioo γ₁ γ₂) := by
  ext ⟨t, x⟩
  rw [mem_movingBoundaryRegion_iff_similarityVar, mem_inter_iff, mem_ofPred_eq,
    mem_similarityDomain_iff]
  tauto

/-- `movingBoundaryRegion a γ₁ γ₂` is an open subset of `ℝ × ℝ`. -/
theorem isOpen_movingBoundaryRegion (a γ₁ γ₂ : ℝ) :
    IsOpen (movingBoundaryRegion a γ₁ γ₂) := by
  rw [movingBoundaryRegion_eq_inter_similarityDomain]
  exact (isOpen_lt continuous_const continuous_fst).inter (isOpen_similarityDomain isOpen_Ioo)

/-- Whenever `(γ₁, γ₂) ⊆ U`, the moving boundary slab `movingBoundaryRegion a γ₁ γ₂` is contained
in the similarity cone `similarityDomain a (1 / 3) U`. -/
theorem movingBoundaryRegion_subset_similarityDomain {a γ₁ γ₂ : ℝ} {U : Set ℝ}
    (hU : Ioo γ₁ γ₂ ⊆ U) :
    movingBoundaryRegion a γ₁ γ₂ ⊆ similarityDomain a (1 / 3 : ℝ) U := by
  rw [movingBoundaryRegion_eq_inter_similarityDomain]
  exact inter_subset_right.trans (similarityDomain_mono hU)

/-! ### Stefan-type boundary flux operators and moving boundary problem -/

/-- First Stefan-type spatial boundary flux operator
`u_{xx} + α ((u^2 + v^2) u) + λ (t + a)^(-2) (S(v / u) / (u^2 v))`. -/
def movingBoundaryFirstFlux (α lam a : ℝ) (S : ℝ → ℝ) (u v : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  iteratedDeriv 2 (u t) x + α * (((u t x) ^ 2 + (v t x) ^ 2) * u t x) +
    lam * (t + a) ^ (-2 : ℝ) * coupledFluxFirst S (u t) (v t) x

/-- Explicit formula for `movingBoundaryFirstFlux`. -/
theorem movingBoundaryFirstFlux_def (α lam a : ℝ) (S : ℝ → ℝ) (u v : ℝ → ℝ → ℝ) (t x : ℝ) :
    movingBoundaryFirstFlux α lam a S u v t x =
      iteratedDeriv 2 (u t) x + α * (((u t x) ^ 2 + (v t x) ^ 2) * u t x) +
        lam * (t + a) ^ (-2 : ℝ) * coupledFluxFirst S (u t) (v t) x :=
  rfl

/-- Pointwise evaluation of `movingBoundaryFirstFlux`. -/
@[simp, grind =]
theorem movingBoundaryFirstFlux_apply (α lam a : ℝ) (S : ℝ → ℝ) (u v : ℝ → ℝ → ℝ) (t x : ℝ) :
    movingBoundaryFirstFlux α lam a S u v t x =
      iteratedDeriv 2 (u t) x + α * (((u t x) ^ 2 + (v t x) ^ 2) * u t x) +
        lam * (t + a) ^ (-2 : ℝ) * coupledFluxFirst S (u t) (v t) x :=
  rfl

/-- Second Stefan-type spatial boundary flux operator
`v_{xx} + α ((u^2 + v^2) v) + λ (t + a)^(-2) (T(u / v) / (v^2 u))`. -/
def movingBoundarySecondFlux (α lam a : ℝ) (T : ℝ → ℝ) (u v : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  iteratedDeriv 2 (v t) x + α * (((u t x) ^ 2 + (v t x) ^ 2) * v t x) +
    lam * (t + a) ^ (-2 : ℝ) * coupledFluxSecond T (u t) (v t) x

/-- Explicit formula for `movingBoundarySecondFlux`. -/
theorem movingBoundarySecondFlux_def (α lam a : ℝ) (T : ℝ → ℝ) (u v : ℝ → ℝ → ℝ) (t x : ℝ) :
    movingBoundarySecondFlux α lam a T u v t x =
      iteratedDeriv 2 (v t) x + α * (((u t x) ^ 2 + (v t x) ^ 2) * v t x) +
        lam * (t + a) ^ (-2 : ℝ) * coupledFluxSecond T (u t) (v t) x :=
  rfl

/-- Pointwise evaluation of `movingBoundarySecondFlux`. -/
@[simp, grind =]
theorem movingBoundarySecondFlux_apply (α lam a : ℝ) (T : ℝ → ℝ) (u v : ℝ → ℝ → ℝ) (t x : ℝ) :
    movingBoundarySecondFlux α lam a T u v t x =
      iteratedDeriv 2 (v t) x + α * (((u t x) ^ 2 + (v t x) ^ 2) * v t x) +
        lam * (t + a) ^ (-2 : ℝ) * coupledFluxSecond T (u t) (v t) x :=
  rfl

/-- Swap symmetry between `movingBoundarySecondFlux` and `movingBoundaryFirstFlux`. -/
theorem movingBoundarySecondFlux_eq_first_swap (α lam a : ℝ) (T : ℝ → ℝ) (u v : ℝ → ℝ → ℝ)
    (t x : ℝ) :
    movingBoundarySecondFlux α lam a T u v t x =
      movingBoundaryFirstFlux α lam a T v u t x := by
  simp only [movingBoundarySecondFlux_apply, movingBoundaryFirstFlux_apply,
    coupledFluxSecond_eq_coupledFluxFirst_swap]
  ring

/-- Similarity-reduced first boundary flux operator
`Φ''(ξ) + α (Φ(ξ)^2 + Ψ(ξ)^2) Φ(ξ) + λ S(Ψ(ξ) / Φ(ξ)) / (Φ(ξ)^2 Ψ(ξ))`. -/
def reducedBoundaryFirstFlux (α lam : ℝ) (S : ℝ → ℝ) (Φ Ψ : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  iteratedDeriv 2 Φ ξ + α * ((Φ ξ) ^ 2 + (Ψ ξ) ^ 2) * Φ ξ + lam * coupledFluxFirst S Φ Ψ ξ

/-- Explicit formula for `reducedBoundaryFirstFlux`. -/
theorem reducedBoundaryFirstFlux_def (α lam : ℝ) (S : ℝ → ℝ) (Φ Ψ : ℝ → ℝ) :
    reducedBoundaryFirstFlux α lam S Φ Ψ = fun ξ ↦
      iteratedDeriv 2 Φ ξ + α * ((Φ ξ) ^ 2 + (Ψ ξ) ^ 2) * Φ ξ + lam * coupledFluxFirst S Φ Ψ ξ :=
  rfl

/-- Pointwise evaluation of `reducedBoundaryFirstFlux`. -/
@[simp, grind =]
theorem reducedBoundaryFirstFlux_apply (α lam : ℝ) (S : ℝ → ℝ) (Φ Ψ : ℝ → ℝ) (ξ : ℝ) :
    reducedBoundaryFirstFlux α lam S Φ Ψ ξ =
      iteratedDeriv 2 Φ ξ + α * ((Φ ξ) ^ 2 + (Ψ ξ) ^ 2) * Φ ξ + lam * coupledFluxFirst S Φ Ψ ξ :=
  rfl

/-- Similarity-reduced second boundary flux operator
`Ψ''(ξ) + α (Φ(ξ)^2 + Ψ(ξ)^2) Ψ(ξ) + λ T(Φ(ξ) / Ψ(ξ)) / (Ψ(ξ)^2 Φ(ξ))`. -/
def reducedBoundarySecondFlux (α lam : ℝ) (T : ℝ → ℝ) (Φ Ψ : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  iteratedDeriv 2 Ψ ξ + α * ((Φ ξ) ^ 2 + (Ψ ξ) ^ 2) * Ψ ξ + lam * coupledFluxSecond T Φ Ψ ξ

/-- Explicit formula for `reducedBoundarySecondFlux`. -/
theorem reducedBoundarySecondFlux_def (α lam : ℝ) (T : ℝ → ℝ) (Φ Ψ : ℝ → ℝ) :
    reducedBoundarySecondFlux α lam T Φ Ψ = fun ξ ↦
      iteratedDeriv 2 Ψ ξ + α * ((Φ ξ) ^ 2 + (Ψ ξ) ^ 2) * Ψ ξ + lam * coupledFluxSecond T Φ Ψ ξ :=
  rfl

/-- Pointwise evaluation of `reducedBoundarySecondFlux`. -/
@[simp, grind =]
theorem reducedBoundarySecondFlux_apply (α lam : ℝ) (T : ℝ → ℝ) (Φ Ψ : ℝ → ℝ) (ξ : ℝ) :
    reducedBoundarySecondFlux α lam T Φ Ψ ξ =
      iteratedDeriv 2 Ψ ξ + α * ((Φ ξ) ^ 2 + (Ψ ξ) ^ 2) * Ψ ξ + lam * coupledFluxSecond T Φ Ψ ξ :=
  rfl

/-- Swap symmetry between `reducedBoundarySecondFlux` and `reducedBoundaryFirstFlux`. -/
theorem reducedBoundarySecondFlux_eq_first_swap (α lam : ℝ) (T : ℝ → ℝ) (Φ Ψ : ℝ → ℝ) (ξ : ℝ) :
    reducedBoundarySecondFlux α lam T Φ Ψ ξ = reducedBoundaryFirstFlux α lam T Ψ Φ ξ := by
  simp only [reducedBoundarySecondFlux_apply, reducedBoundaryFirstFlux_apply,
    coupledFluxSecond_eq_coupledFluxFirst_swap]
  ring

/-- Bridge between the first hybrid Ermakov--Ray--Reid / Painlevé II residual and
`reducedBoundaryFirstFlux`. -/
theorem errPainleveFirstLHS_eq_reducedBoundaryFirstFlux (α lam : ℝ) (S : ℝ → ℝ)
    (Φ Ψ : ℝ → ℝ) (ξ : ℝ) :
    errPainleveFirstLHS α lam S Φ Ψ ξ =
      reducedBoundaryFirstFlux α lam S Φ Ψ ξ - (1 / 3 : ℝ) * ξ * Φ ξ := by
  simp only [errPainleveFirstLHS_apply, reducedBoundaryFirstFlux_apply]
  ring

/-- Bridge between the second hybrid Ermakov--Ray--Reid / Painlevé II residual and
`reducedBoundarySecondFlux`. -/
theorem errPainleveSecondLHS_eq_reducedBoundarySecondFlux (α lam : ℝ) (T : ℝ → ℝ)
    (Φ Ψ : ℝ → ℝ) (ξ : ℝ) :
    errPainleveSecondLHS α lam T Φ Ψ ξ =
      reducedBoundarySecondFlux α lam T Φ Ψ ξ - (1 / 3 : ℝ) * ξ * Ψ ξ := by
  simp only [errPainleveSecondLHS_apply, reducedBoundarySecondFlux_apply]
  ring

/-- Complete moving boundary problem predicate for `(u, v)` on the spacetime slab between
`x = Σ₁(t) = γ₁ (t + a)^(1/3)` and `x = Σ₂(t) = γ₂ (t + a)^(1/3)` (`t > 0`), combining the
extended coupled mKdV system (`μ = -2`) in the interior with the four Stefan-type boundary
conditions and boundary `C^2` / nonvanishing regularity along `Σ₁` and `Σ₂`. -/
def SatisfiesMovingBoundaryProblem (α lam a γ₁ γ₂ i j l Lm Mm Pm Rm : ℝ)
    (S T : ℝ → ℝ) (u v : ℝ → ℝ → ℝ) : Prop :=
  γ₁ < γ₂ ∧
    (∀ t > 0, 0 < t + a) ∧
    IsCoupledMKdVSolutionOn α lam a (-2 : ℝ) S T u v (movingBoundaryRegion a γ₁ γ₂) ∧
    (∀ t > 0, u t (movingBoundaryCurve γ₁ a t) ≠ 0 ∧ v t (movingBoundaryCurve γ₁ a t) ≠ 0 ∧
      ContDiffAt ℝ 2 (u t) (movingBoundaryCurve γ₁ a t)) ∧
    (∀ t > 0, u t (movingBoundaryCurve γ₂ a t) ≠ 0 ∧ v t (movingBoundaryCurve γ₂ a t) ≠ 0 ∧
      ContDiffAt ℝ 2 (v t) (movingBoundaryCurve γ₂ a t)) ∧
    (∀ t > 0, movingBoundaryFirstFlux α lam a S u v t (movingBoundaryCurve γ₁ a t) =
      Lm * (movingBoundaryCurve γ₁ a t) ^ i * deriv (movingBoundaryCurve γ₁ a) t) ∧
    (∀ t > 0, movingBoundarySecondFlux α lam a T u v t (movingBoundaryCurve γ₂ a t) =
      Mm * (movingBoundaryCurve γ₂ a t) ^ i * deriv (movingBoundaryCurve γ₂ a) t) ∧
    (∀ t > 0, u t (movingBoundaryCurve γ₁ a t) = Pm * (movingBoundaryCurve γ₁ a t) ^ j) ∧
    (∀ t > 0, v t (movingBoundaryCurve γ₂ a t) = Rm * (movingBoundaryCurve γ₂ a t) ^ l)

/-- Explicit formula for `SatisfiesMovingBoundaryProblem`. -/
theorem satisfiesMovingBoundaryProblem_def (α lam a γ₁ γ₂ i j l Lm Mm Pm Rm : ℝ)
    (S T : ℝ → ℝ) (u v : ℝ → ℝ → ℝ) :
    SatisfiesMovingBoundaryProblem α lam a γ₁ γ₂ i j l Lm Mm Pm Rm S T u v =
      (γ₁ < γ₂ ∧
        (∀ t > 0, 0 < t + a) ∧
        IsCoupledMKdVSolutionOn α lam a (-2 : ℝ) S T u v (movingBoundaryRegion a γ₁ γ₂) ∧
        (∀ t > 0, u t (movingBoundaryCurve γ₁ a t) ≠ 0 ∧
          v t (movingBoundaryCurve γ₁ a t) ≠ 0 ∧
          ContDiffAt ℝ 2 (u t) (movingBoundaryCurve γ₁ a t)) ∧
        (∀ t > 0, u t (movingBoundaryCurve γ₂ a t) ≠ 0 ∧
          v t (movingBoundaryCurve γ₂ a t) ≠ 0 ∧
          ContDiffAt ℝ 2 (v t) (movingBoundaryCurve γ₂ a t)) ∧
        (∀ t > 0, movingBoundaryFirstFlux α lam a S u v t (movingBoundaryCurve γ₁ a t) =
          Lm * (movingBoundaryCurve γ₁ a t) ^ i * deriv (movingBoundaryCurve γ₁ a) t) ∧
        (∀ t > 0, movingBoundarySecondFlux α lam a T u v t (movingBoundaryCurve γ₂ a t) =
          Mm * (movingBoundaryCurve γ₂ a t) ^ i * deriv (movingBoundaryCurve γ₂ a) t) ∧
        (∀ t > 0, u t (movingBoundaryCurve γ₁ a t) = Pm * (movingBoundaryCurve γ₁ a t) ^ j) ∧
        (∀ t > 0, v t (movingBoundaryCurve γ₂ a t) = Rm * (movingBoundaryCurve γ₂ a t) ^ l)) :=
  rfl

/-- Equivalence characterization of `SatisfiesMovingBoundaryProblem`. -/
@[simp, grind =]
theorem satisfiesMovingBoundaryProblem_iff (α lam a γ₁ γ₂ i j l Lm Mm Pm Rm : ℝ)
    (S T : ℝ → ℝ) (u v : ℝ → ℝ → ℝ) :
    SatisfiesMovingBoundaryProblem α lam a γ₁ γ₂ i j l Lm Mm Pm Rm S T u v ↔
      γ₁ < γ₂ ∧
        (∀ t > 0, 0 < t + a) ∧
        IsCoupledMKdVSolutionOn α lam a (-2 : ℝ) S T u v (movingBoundaryRegion a γ₁ γ₂) ∧
        (∀ t > 0, u t (movingBoundaryCurve γ₁ a t) ≠ 0 ∧
          v t (movingBoundaryCurve γ₁ a t) ≠ 0 ∧
          ContDiffAt ℝ 2 (u t) (movingBoundaryCurve γ₁ a t)) ∧
        (∀ t > 0, u t (movingBoundaryCurve γ₂ a t) ≠ 0 ∧
          v t (movingBoundaryCurve γ₂ a t) ≠ 0 ∧
          ContDiffAt ℝ 2 (v t) (movingBoundaryCurve γ₂ a t)) ∧
        (∀ t > 0, movingBoundaryFirstFlux α lam a S u v t (movingBoundaryCurve γ₁ a t) =
          Lm * (movingBoundaryCurve γ₁ a t) ^ i * deriv (movingBoundaryCurve γ₁ a) t) ∧
        (∀ t > 0, movingBoundarySecondFlux α lam a T u v t (movingBoundaryCurve γ₂ a t) =
          Mm * (movingBoundaryCurve γ₂ a t) ^ i * deriv (movingBoundaryCurve γ₂ a) t) ∧
        (∀ t > 0, u t (movingBoundaryCurve γ₁ a t) = Pm * (movingBoundaryCurve γ₁ a t) ^ j) ∧
        (∀ t > 0, v t (movingBoundaryCurve γ₂ a t) = Rm * (movingBoundaryCurve γ₂ a t) ^ l) :=
  Iff.rfl

/-- Ordering `γ₁ < γ₂` from `SatisfiesMovingBoundaryProblem`. -/
theorem SatisfiesMovingBoundaryProblem.boundary_lt
    {α lam a γ₁ γ₂ i j l Lm Mm Pm Rm : ℝ} {S T : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}
    (h : SatisfiesMovingBoundaryProblem α lam a γ₁ γ₂ i j l Lm Mm Pm Rm S T u v) :
    γ₁ < γ₂ :=
  h.1

/-- Time-shift positivity `0 < t + a` for `t > 0` from `SatisfiesMovingBoundaryProblem`. -/
theorem SatisfiesMovingBoundaryProblem.time_shift_pos
    {α lam a γ₁ γ₂ i j l Lm Mm Pm Rm : ℝ} {S T : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}
    (h : SatisfiesMovingBoundaryProblem α lam a γ₁ γ₂ i j l Lm Mm Pm Rm S T u v)
    {t : ℝ} (ht : 0 < t) : 0 < t + a :=
  h.2.1 t ht

/-- Interior coupled mKdV solution property on `movingBoundaryRegion a γ₁ γ₂`. -/
theorem SatisfiesMovingBoundaryProblem.isCoupledMKdVSolutionOn
    {α lam a γ₁ γ₂ i j l Lm Mm Pm Rm : ℝ} {S T : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}
    (h : SatisfiesMovingBoundaryProblem α lam a γ₁ γ₂ i j l Lm Mm Pm Rm S T u v) :
    IsCoupledMKdVSolutionOn α lam a (-2 : ℝ) S T u v (movingBoundaryRegion a γ₁ γ₂) :=
  h.2.2.1

/-- Regularity and nonvanishing along the first moving boundary `x = Σ₁(t)` for `t > 0`. -/
theorem SatisfiesMovingBoundaryProblem.first_boundary_regularity
    {α lam a γ₁ γ₂ i j l Lm Mm Pm Rm : ℝ} {S T : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}
    (h : SatisfiesMovingBoundaryProblem α lam a γ₁ γ₂ i j l Lm Mm Pm Rm S T u v)
    {t : ℝ} (ht : 0 < t) :
    u t (movingBoundaryCurve γ₁ a t) ≠ 0 ∧ v t (movingBoundaryCurve γ₁ a t) ≠ 0 ∧
      ContDiffAt ℝ 2 (u t) (movingBoundaryCurve γ₁ a t) :=
  h.2.2.2.1 t ht

/-- Regularity and nonvanishing along the second moving boundary `x = Σ₂(t)` for `t > 0`. -/
theorem SatisfiesMovingBoundaryProblem.second_boundary_regularity
    {α lam a γ₁ γ₂ i j l Lm Mm Pm Rm : ℝ} {S T : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}
    (h : SatisfiesMovingBoundaryProblem α lam a γ₁ γ₂ i j l Lm Mm Pm Rm S T u v)
    {t : ℝ} (ht : 0 < t) :
    u t (movingBoundaryCurve γ₂ a t) ≠ 0 ∧ v t (movingBoundaryCurve γ₂ a t) ≠ 0 ∧
      ContDiffAt ℝ 2 (v t) (movingBoundaryCurve γ₂ a t) :=
  h.2.2.2.2.1 t ht

/-- First Stefan flux boundary condition along `x = Σ₁(t)` for `t > 0`. -/
theorem SatisfiesMovingBoundaryProblem.first_flux_eq
    {α lam a γ₁ γ₂ i j l Lm Mm Pm Rm : ℝ} {S T : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}
    (h : SatisfiesMovingBoundaryProblem α lam a γ₁ γ₂ i j l Lm Mm Pm Rm S T u v)
    {t : ℝ} (ht : 0 < t) :
    movingBoundaryFirstFlux α lam a S u v t (movingBoundaryCurve γ₁ a t) =
      Lm * (movingBoundaryCurve γ₁ a t) ^ i * deriv (movingBoundaryCurve γ₁ a) t :=
  h.2.2.2.2.2.1 t ht

/-- Second Stefan flux boundary condition along `x = Σ₂(t)` for `t > 0`. -/
theorem SatisfiesMovingBoundaryProblem.second_flux_eq
    {α lam a γ₁ γ₂ i j l Lm Mm Pm Rm : ℝ} {S T : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}
    (h : SatisfiesMovingBoundaryProblem α lam a γ₁ γ₂ i j l Lm Mm Pm Rm S T u v)
    {t : ℝ} (ht : 0 < t) :
    movingBoundarySecondFlux α lam a T u v t (movingBoundaryCurve γ₂ a t) =
      Mm * (movingBoundaryCurve γ₂ a t) ^ i * deriv (movingBoundaryCurve γ₂ a) t :=
  h.2.2.2.2.2.2.1 t ht

/-- First Dirichlet-type boundary condition along `x = Σ₁(t)` for `t > 0`. -/
theorem SatisfiesMovingBoundaryProblem.first_value_eq
    {α lam a γ₁ γ₂ i j l Lm Mm Pm Rm : ℝ} {S T : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}
    (h : SatisfiesMovingBoundaryProblem α lam a γ₁ γ₂ i j l Lm Mm Pm Rm S T u v)
    {t : ℝ} (ht : 0 < t) :
    u t (movingBoundaryCurve γ₁ a t) = Pm * (movingBoundaryCurve γ₁ a t) ^ j :=
  h.2.2.2.2.2.2.2.1 t ht

/-- Second Dirichlet-type boundary condition along `x = Σ₂(t)` for `t > 0`. -/
theorem SatisfiesMovingBoundaryProblem.second_value_eq
    {α lam a γ₁ γ₂ i j l Lm Mm Pm Rm : ℝ} {S T : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}
    (h : SatisfiesMovingBoundaryProblem α lam a γ₁ γ₂ i j l Lm Mm Pm Rm S T u v)
    {t : ℝ} (ht : 0 < t) :
    v t (movingBoundaryCurve γ₂ a t) = Rm * (movingBoundaryCurve γ₂ a t) ^ l :=
  h.2.2.2.2.2.2.2.2 t ht

/-! ### Scaling insertion and boundary derivations I, II, III, IV -/

/-- Exact scaling of `movingBoundaryFirstFlux` under the matched similarity ansatz
`(m, n) = (-1 / 3, 1 / 3)`: every term pulls out `(t + a)^(-1)`, leaving
`reducedBoundaryFirstFlux` evaluated at `ξ = similarityVar a (1 / 3) t x`. -/
theorem movingBoundaryFirstFlux_matched_similarityAnsatz {α lam a : ℝ} {S : ℝ → ℝ}
    {Φ Ψ : ℝ → ℝ} {t x : ℝ} (ht : 0 < t + a)
    (hΦ : ContDiffAt ℝ 2 Φ (similarityVar a (1 / 3 : ℝ) t x)) :
    movingBoundaryFirstFlux α lam a S
        (similarityAnsatz a (-1 / 3 : ℝ) (1 / 3 : ℝ) Φ)
        (similarityAnsatz a (-1 / 3 : ℝ) (1 / 3 : ℝ) Ψ) t x =
      (t + a) ^ (-1 : ℝ) *
        reducedBoundaryFirstFlux α lam S Φ Ψ (similarityVar a (1 / 3 : ℝ) t x) := by
  have h2 := iteratedDeriv_two_similarityAnsatz_space (m := (-1 / 3 : ℝ)) (n := (1 / 3 : ℝ)) ht hΦ
  have hexp2 : (-1 / 3 : ℝ) - 2 * (1 / 3 : ℝ) = -1 := by norm_num
  rw [hexp2] at h2
  have hflux := coupledFluxFirst_similarityAnsatz (a := a) (m := (-1 / 3 : ℝ)) (n := (1 / 3 : ℝ))
    S Φ Ψ (x := x) ht
  have hexpf : (-3 : ℝ) * (-1 / 3 : ℝ) = 1 := by norm_num
  rw [hexpf] at hflux
  have hpow3 : ((t + a) ^ (-1 / 3 : ℝ)) ^ 3 = (t + a) ^ (-1 : ℝ) := by
    rw [← rpow_natCast ((t + a) ^ (-1 / 3 : ℝ)) 3, ← rpow_mul ht.le]
    congr 1
    norm_num
  have hpowl : (t + a) ^ (-2 : ℝ) * (t + a) ^ (1 : ℝ) = (t + a) ^ (-1 : ℝ) := by
    rw [← rpow_add ht]
    congr 1
    norm_num
  rw [movingBoundaryFirstFlux_apply, h2, hflux, reducedBoundaryFirstFlux_apply]
  simp only [similarityAnsatz_apply]
  set r := (t + a) ^ (-1 / 3 : ℝ)
  set A := Φ (similarityVar a (1 / 3 : ℝ) t x)
  set B := Ψ (similarityVar a (1 / 3 : ℝ) t x)
  calc
    (t + a) ^ (-1 : ℝ) * iteratedDeriv 2 Φ (similarityVar a (1 / 3 : ℝ) t x) +
        α * (((r * A) ^ 2 + (r * B) ^ 2) * (r * A)) +
        lam * (t + a) ^ (-2 : ℝ) * ((t + a) ^ (1 : ℝ) * coupledFluxFirst S Φ Ψ
          (similarityVar a (1 / 3 : ℝ) t x)) =
      (t + a) ^ (-1 : ℝ) * iteratedDeriv 2 Φ (similarityVar a (1 / 3 : ℝ) t x) +
        α * (r ^ 3 * ((A ^ 2 + B ^ 2) * A)) +
        lam * ((t + a) ^ (-2 : ℝ) * (t + a) ^ (1 : ℝ)) *
          coupledFluxFirst S Φ Ψ (similarityVar a (1 / 3 : ℝ) t x) := by ring
    _ = (t + a) ^ (-1 : ℝ) *
        (iteratedDeriv 2 Φ (similarityVar a (1 / 3 : ℝ) t x) +
          α * (A ^ 2 + B ^ 2) * A +
          lam * coupledFluxFirst S Φ Ψ (similarityVar a (1 / 3 : ℝ) t x)) := by
      rw [hpow3, hpowl]
      ring

/-- Exact scaling of `movingBoundarySecondFlux` under the matched similarity ansatz
`(m, n) = (-1 / 3, 1 / 3)`. -/
theorem movingBoundarySecondFlux_matched_similarityAnsatz {α lam a : ℝ} {T : ℝ → ℝ}
    {Φ Ψ : ℝ → ℝ} {t x : ℝ} (ht : 0 < t + a)
    (hΨ : ContDiffAt ℝ 2 Ψ (similarityVar a (1 / 3 : ℝ) t x)) :
    movingBoundarySecondFlux α lam a T
        (similarityAnsatz a (-1 / 3 : ℝ) (1 / 3 : ℝ) Φ)
        (similarityAnsatz a (-1 / 3 : ℝ) (1 / 3 : ℝ) Ψ) t x =
      (t + a) ^ (-1 : ℝ) *
        reducedBoundarySecondFlux α lam T Φ Ψ (similarityVar a (1 / 3 : ℝ) t x) := by
  rw [movingBoundarySecondFlux_eq_first_swap,
    movingBoundaryFirstFlux_matched_similarityAnsatz ht hΨ,
    reducedBoundarySecondFlux_eq_first_swap]

/-- Specialization of `movingBoundaryFirstFlux_matched_similarityAnsatz` along `x = Σ₁(t)`. -/
theorem movingBoundaryFirstFlux_at_curve_similarityAnsatz {α lam a γ₁ : ℝ} {S : ℝ → ℝ}
    {Φ Ψ : ℝ → ℝ} {t : ℝ} (ht : 0 < t + a) (hΦ : ContDiffAt ℝ 2 Φ γ₁) :
    movingBoundaryFirstFlux α lam a S
        (similarityAnsatz a (-1 / 3 : ℝ) (1 / 3 : ℝ) Φ)
        (similarityAnsatz a (-1 / 3 : ℝ) (1 / 3 : ℝ) Ψ) t (movingBoundaryCurve γ₁ a t) =
      (t + a) ^ (-1 : ℝ) * reducedBoundaryFirstFlux α lam S Φ Ψ γ₁ := by
  have hxi : similarityVar a (1 / 3 : ℝ) t (movingBoundaryCurve γ₁ a t) = γ₁ :=
    similarityVar_movingBoundaryCurve ht
  rw [movingBoundaryFirstFlux_matched_similarityAnsatz ht (by rwa [hxi]), hxi]

/-- Specialization of `movingBoundarySecondFlux_matched_similarityAnsatz` along `x = Σ₂(t)`. -/
theorem movingBoundarySecondFlux_at_curve_similarityAnsatz {α lam a γ₂ : ℝ} {T : ℝ → ℝ}
    {Φ Ψ : ℝ → ℝ} {t : ℝ} (ht : 0 < t + a) (hΨ : ContDiffAt ℝ 2 Ψ γ₂) :
    movingBoundarySecondFlux α lam a T
        (similarityAnsatz a (-1 / 3 : ℝ) (1 / 3 : ℝ) Φ)
        (similarityAnsatz a (-1 / 3 : ℝ) (1 / 3 : ℝ) Ψ) t (movingBoundaryCurve γ₂ a t) =
      (t + a) ^ (-1 : ℝ) * reducedBoundarySecondFlux α lam T Φ Ψ γ₂ := by
  have hxi : similarityVar a (1 / 3 : ℝ) t (movingBoundaryCurve γ₂ a t) = γ₂ :=
    similarityVar_movingBoundaryCurve ht
  rw [movingBoundarySecondFlux_matched_similarityAnsatz ht (by rwa [hxi]), hxi]

/-- Bidirectional rewriting of the first Stefan boundary condition under the similarity ansatz via
multiplying by `(t + a)^(2 n - m)` at `(m, n) = (-1 / 3, 1 / 3)`. -/
theorem movingBoundaryFirstFlux_similarityAnsatz_eq_iff_reduced {α lam a γ₁ i Lm : ℝ}
    {S : ℝ → ℝ} {Φ Ψ : ℝ → ℝ} {t : ℝ} (ht : 0 < t + a) (hΦ : ContDiffAt ℝ 2 Φ γ₁) :
    movingBoundaryFirstFlux α lam a S
          (similarityAnsatz a (-1 / 3 : ℝ) (1 / 3 : ℝ) Φ)
          (similarityAnsatz a (-1 / 3 : ℝ) (1 / 3 : ℝ) Ψ) t (movingBoundaryCurve γ₁ a t) =
        Lm * (movingBoundaryCurve γ₁ a t) ^ i * deriv (movingBoundaryCurve γ₁ a) t ↔
      reducedBoundaryFirstFlux α lam S Φ Ψ γ₁ =
        (t + a) ^ (2 * (1 / 3 : ℝ) - (-1 / 3 : ℝ)) * Lm * (movingBoundaryCurve γ₁ a t) ^ i *
          deriv (movingBoundaryCurve γ₁ a) t := by
  rw [movingBoundaryFirstFlux_at_curve_similarityAnsatz ht hΦ]
  have hexp : (2 * (1 / 3 : ℝ) - (-1 / 3 : ℝ)) = 1 := by norm_num
  have hinv : (t + a) ^ (1 : ℝ) * (t + a) ^ (-1 : ℝ) = 1 := by
    rw [← rpow_add ht]
    norm_num
  have hrhs : (t + a) ^ (1 : ℝ) *
      (Lm * (movingBoundaryCurve γ₁ a t) ^ i * deriv (movingBoundaryCurve γ₁ a) t) =
      (t + a) ^ (2 * (1 / 3 : ℝ) - (-1 / 3 : ℝ)) * Lm * (movingBoundaryCurve γ₁ a t) ^ i *
        deriv (movingBoundaryCurve γ₁ a) t := by
    rw [hexp]
    ring
  rw [← hrhs]
  constructor
  · intro h
    have hm := congrArg ((t + a) ^ (1 : ℝ) * ·) h
    rwa [← mul_assoc, hinv, one_mul] at hm
  · intro h
    have hm := congrArg ((t + a) ^ (-1 : ℝ) * ·) h
    rwa [← mul_assoc, mul_comm ((t + a) ^ (-1 : ℝ)) ((t + a) ^ (1 : ℝ)), hinv, one_mul] at hm

/-- Forward insertion of the matched similarity ansatz into the first Stefan boundary flux yields
`reducedBoundaryFirstFlux` equal to `(t + a)^(2 n - m) * Lm * Σ₁^i * Σ₁'`. -/
theorem reducedBoundaryFirstFlux_eq_mul_boundary_vel {α lam a γ₁ i Lm : ℝ} {S : ℝ → ℝ}
    {Φ Ψ : ℝ → ℝ} {t : ℝ} (ht : 0 < t + a) (hΦ : ContDiffAt ℝ 2 Φ γ₁)
    (hbc : movingBoundaryFirstFlux α lam a S
      (similarityAnsatz a (-1 / 3 : ℝ) (1 / 3 : ℝ) Φ)
      (similarityAnsatz a (-1 / 3 : ℝ) (1 / 3 : ℝ) Ψ) t (movingBoundaryCurve γ₁ a t) =
      Lm * (movingBoundaryCurve γ₁ a t) ^ i * deriv (movingBoundaryCurve γ₁ a) t) :
    reducedBoundaryFirstFlux α lam S Φ Ψ γ₁ =
      (t + a) ^ (2 * (1 / 3 : ℝ) - (-1 / 3 : ℝ)) * Lm * (movingBoundaryCurve γ₁ a t) ^ i *
        deriv (movingBoundaryCurve γ₁ a) t :=
  (movingBoundaryFirstFlux_similarityAnsatz_eq_iff_reduced ht hΦ).mp hbc

/-- Bidirectional rewriting of the second Stefan boundary condition under the similarity ansatz via
multiplying by `(t + a)^(2 n - m)` at `(m, n) = (-1 / 3, 1 / 3)`. -/
theorem movingBoundarySecondFlux_similarityAnsatz_eq_iff_reduced {α lam a γ₂ i Mm : ℝ}
    {T : ℝ → ℝ} {Φ Ψ : ℝ → ℝ} {t : ℝ} (ht : 0 < t + a) (hΨ : ContDiffAt ℝ 2 Ψ γ₂) :
    movingBoundarySecondFlux α lam a T
          (similarityAnsatz a (-1 / 3 : ℝ) (1 / 3 : ℝ) Φ)
          (similarityAnsatz a (-1 / 3 : ℝ) (1 / 3 : ℝ) Ψ) t (movingBoundaryCurve γ₂ a t) =
        Mm * (movingBoundaryCurve γ₂ a t) ^ i * deriv (movingBoundaryCurve γ₂ a) t ↔
      reducedBoundarySecondFlux α lam T Φ Ψ γ₂ =
        (t + a) ^ (2 * (1 / 3 : ℝ) - (-1 / 3 : ℝ)) * Mm * (movingBoundaryCurve γ₂ a t) ^ i *
          deriv (movingBoundaryCurve γ₂ a) t := by
  rw [movingBoundarySecondFlux_eq_first_swap, reducedBoundarySecondFlux_eq_first_swap]
  exact movingBoundaryFirstFlux_similarityAnsatz_eq_iff_reduced ht hΨ

/-- Forward insertion of the matched similarity ansatz into the second Stefan boundary flux yields
`reducedBoundarySecondFlux` equal to `(t + a)^(2 n - m) * Mm * Σ₂^i * Σ₂'`. -/
theorem reducedBoundarySecondFlux_eq_mul_boundary_vel {α lam a γ₂ i Mm : ℝ} {T : ℝ → ℝ}
    {Φ Ψ : ℝ → ℝ} {t : ℝ} (ht : 0 < t + a) (hΨ : ContDiffAt ℝ 2 Ψ γ₂)
    (hbc : movingBoundarySecondFlux α lam a T
      (similarityAnsatz a (-1 / 3 : ℝ) (1 / 3 : ℝ) Φ)
      (similarityAnsatz a (-1 / 3 : ℝ) (1 / 3 : ℝ) Ψ) t (movingBoundaryCurve γ₂ a t) =
      Mm * (movingBoundaryCurve γ₂ a t) ^ i * deriv (movingBoundaryCurve γ₂ a) t) :
    reducedBoundarySecondFlux α lam T Φ Ψ γ₂ =
      (t + a) ^ (2 * (1 / 3 : ℝ) - (-1 / 3 : ℝ)) * Mm * (movingBoundaryCurve γ₂ a t) ^ i *
        deriv (movingBoundaryCurve γ₂ a) t :=
  (movingBoundarySecondFlux_similarityAnsatz_eq_iff_reduced ht hΨ).mp hbc

/-- Helper lemma: if a nonzero scalar multiple `K * (t + a)^p` is identically equal to a constant
`C` for all `t > 0`, then `p = 0` and `C = K`. -/
private theorem eq_zero_and_const_of_rpow_eq_const {a C K p : ℝ} (ha : ∀ t > 0, 0 < t + a)
    (hK : K ≠ 0) (hconst : ∀ t > 0, C = K * (t + a) ^ p) : p = 0 ∧ C = K := by
  have hev : (fun t : ℝ ↦ (t + a) ^ p) =ᶠ[𝓝 (1 : ℝ)] fun _ ↦ C / K := by
    filter_upwards [isOpen_Ioi.mem_nhds (one_pos)] with t ht
    rw [hconst t ht, mul_div_cancel_left₀ _ hK]
  have h1 : 0 < (1 : ℝ) + a := ha 1 one_pos
  have hshift : HasDerivAt (fun s : ℝ ↦ s + a) 1 1 := (hasDerivAt_id 1).add_const a
  have hrpow : HasDerivAt (fun s : ℝ ↦ (s + a) ^ p) (1 * p * (1 + a) ^ (p - 1)) 1 :=
    hshift.rpow_const (Or.inl h1.ne')
  have hderiv : deriv (fun s : ℝ ↦ (s + a) ^ p) 1 = 0 := by
    rw [hev.deriv_eq, deriv_const]
  rw [hrpow.deriv, one_mul, mul_eq_zero] at hderiv
  have hp : p = 0 := hderiv.resolve_right (rpow_pos_of_pos h1 (p - 1)).ne'
  refine ⟨hp, ?_⟩
  have h1c := hconst 1 one_pos
  rw [hp, rpow_zero, mul_one] at h1c
  exact h1c

/-- Helper lemma variant deducing `K ≠ 0` automatically from `C ≠ 0`. -/
private theorem eq_zero_and_const_of_const_ne_zero {a C K p : ℝ} (ha : ∀ t > 0, 0 < t + a)
    (hC : C ≠ 0) (hconst : ∀ t > 0, C = K * (t + a) ^ p) : p = 0 ∧ C = K := by
  have hK : K ≠ 0 := by
    intro h0
    have h1 := hconst 1 one_pos
    rw [h0, zero_mul] at h1
    exact hC h1
  exact eq_zero_and_const_of_rpow_eq_const ha hK hconst

/-- Helper rewriting the scaled RHS `(t + a)^1 * Lm * Σ^i * Σ'` into a single power of `t + a`. -/
private theorem scaled_boundary_vel_eq {γ a t i Lm : ℝ} (hγ : γ ≠ 0) (ht : 0 < t + a) :
    (t + a) ^ (2 * (1 / 3 : ℝ) - (-1 / 3 : ℝ)) * Lm * (movingBoundaryCurve γ a t) ^ i *
        deriv (movingBoundaryCurve γ a) t =
      ((1 / 3 : ℝ) * Lm * γ ^ (i + 1)) * (t + a) ^ ((i + 1) / 3 : ℝ) := by
  rw [mul_assoc _ ((movingBoundaryCurve γ a t) ^ i), movingBoundaryCurve_rpow_mul_deriv hγ ht]
  have hexp : (2 * (1 / 3 : ℝ) - (-1 / 3 : ℝ)) = 1 := by norm_num
  have hpow : (t + a) ^ (1 : ℝ) * (t + a) ^ ((i - 2) / 3 : ℝ) =
      (t + a) ^ ((i + 1) / 3 : ℝ) := by
    rw [← rpow_add ht]
    congr 1
    ring
  rw [hexp]
  calc
    (t + a) ^ (1 : ℝ) * Lm * ((1 / 3 : ℝ) * γ ^ (i + 1) * (t + a) ^ ((i - 2) / 3 : ℝ)) =
        ((1 / 3 : ℝ) * Lm * γ ^ (i + 1)) *
          ((t + a) ^ (1 : ℝ) * (t + a) ^ ((i - 2) / 3 : ℝ)) := by ring
    _ = ((1 / 3 : ℝ) * Lm * γ ^ (i + 1)) * (t + a) ^ ((i + 1) / 3 : ℝ) := by rw [hpow]

/-- Constraint I (positive boundary parameter): when `0 < γ₁` and `Lm ≠ 0`, time-independence of
the first reduced boundary flux identity forces `i = -1` and
`reducedBoundaryFirstFlux α lam S Φ Ψ γ₁ = (1 / 3) * Lm`. -/
theorem constraint_I_exponent_of_pos {α lam a γ₁ i Lm : ℝ} {S : ℝ → ℝ} {Φ Ψ : ℝ → ℝ}
    (hγ : 0 < γ₁) (hLm : Lm ≠ 0) (ha : ∀ t > 0, 0 < t + a)
    (hconst : ∀ t > 0, reducedBoundaryFirstFlux α lam S Φ Ψ γ₁ =
      (t + a) ^ (2 * (1 / 3 : ℝ) - (-1 / 3 : ℝ)) * Lm * (movingBoundaryCurve γ₁ a t) ^ i *
        deriv (movingBoundaryCurve γ₁ a) t) :
    i = -1 ∧ reducedBoundaryFirstFlux α lam S Φ Ψ γ₁ = (1 / 3 : ℝ) * Lm := by
  have hK : (1 / 3 : ℝ) * Lm * γ₁ ^ (i + 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) hLm) (rpow_pos_of_pos hγ (i + 1)).ne'
  have hconst' : ∀ t > 0, reducedBoundaryFirstFlux α lam S Φ Ψ γ₁ =
      ((1 / 3 : ℝ) * Lm * γ₁ ^ (i + 1)) * (t + a) ^ ((i + 1) / 3 : ℝ) := by
    intro t ht
    rw [hconst t ht, scaled_boundary_vel_eq hγ.ne' (ha t ht)]
  obtain ⟨hp, hval⟩ := eq_zero_and_const_of_rpow_eq_const ha hK hconst'
  have hi : i = -1 := by linarith
  subst hi
  have hexp0 : (-1 : ℝ) + 1 = 0 := by norm_num
  rw [hexp0, rpow_zero, mul_one] at hval
  exact ⟨rfl, hval⟩

/-- Constraint I (nonvanishing flux, arbitrary nonzero `γ₁`): whenever `γ₁ ≠ 0` and
`reducedBoundaryFirstFlux α lam S Φ Ψ γ₁ ≠ 0`, time-independence forces `i = -1` and
`reducedBoundaryFirstFlux α lam S Φ Ψ γ₁ = (1 / 3) * Lm`. -/
theorem constraint_I_exponent_of_flux_ne_zero {α lam a γ₁ i Lm : ℝ} {S : ℝ → ℝ}
    {Φ Ψ : ℝ → ℝ} (hγ : γ₁ ≠ 0) (hflux : reducedBoundaryFirstFlux α lam S Φ Ψ γ₁ ≠ 0)
    (ha : ∀ t > 0, 0 < t + a)
    (hconst : ∀ t > 0, reducedBoundaryFirstFlux α lam S Φ Ψ γ₁ =
      (t + a) ^ (2 * (1 / 3 : ℝ) - (-1 / 3 : ℝ)) * Lm * (movingBoundaryCurve γ₁ a t) ^ i *
        deriv (movingBoundaryCurve γ₁ a) t) :
    i = -1 ∧ reducedBoundaryFirstFlux α lam S Φ Ψ γ₁ = (1 / 3 : ℝ) * Lm := by
  have hconst' : ∀ t > 0, reducedBoundaryFirstFlux α lam S Φ Ψ γ₁ =
      ((1 / 3 : ℝ) * Lm * γ₁ ^ (i + 1)) * (t + a) ^ ((i + 1) / 3 : ℝ) := by
    intro t ht
    rw [hconst t ht, scaled_boundary_vel_eq hγ (ha t ht)]
  obtain ⟨hp, hval⟩ := eq_zero_and_const_of_const_ne_zero ha hflux hconst'
  have hi : i = -1 := by linarith
  subst hi
  have hexp0 : (-1 : ℝ) + 1 = 0 := by norm_num
  rw [hexp0, rpow_zero, mul_one] at hval
  exact ⟨rfl, hval⟩

/-- Constraint I equivalence at `i = -1` for any `γ₁ ≠ 0`: the first Stefan flux boundary
condition for the matched similarity ansatz holds for all `t > 0` if and only if
`reducedBoundaryFirstFlux α lam S Φ Ψ γ₁ = (1 / 3) * Lm`. -/
theorem constraint_I_flux_iff {α lam a γ₁ Lm : ℝ} {S : ℝ → ℝ} {Φ Ψ : ℝ → ℝ}
    (hγ : γ₁ ≠ 0) (ha : ∀ t > 0, 0 < t + a) (hΦ : ContDiffAt ℝ 2 Φ γ₁) :
    (∀ t > 0, movingBoundaryFirstFlux α lam a S
        (similarityAnsatz a (-1 / 3 : ℝ) (1 / 3 : ℝ) Φ)
        (similarityAnsatz a (-1 / 3 : ℝ) (1 / 3 : ℝ) Ψ) t (movingBoundaryCurve γ₁ a t) =
      Lm * (movingBoundaryCurve γ₁ a t) ^ (-1 : ℝ) * deriv (movingBoundaryCurve γ₁ a) t) ↔
      reducedBoundaryFirstFlux α lam S Φ Ψ γ₁ = (1 / 3 : ℝ) * Lm := by
  constructor
  · intro h
    have h1 := h 1 one_pos
    have ht1 : 0 < (1 : ℝ) + a := ha 1 one_pos
    rw [movingBoundaryFirstFlux_at_curve_similarityAnsatz ht1 hΦ, mul_assoc,
      movingBoundaryCurve_inv_mul_deriv hγ ht1] at h1
    have hpos : (1 + a) ^ (-1 : ℝ) ≠ 0 := (rpow_pos_of_pos ht1 (-1 : ℝ)).ne'
    have h1' : (1 + a) ^ (-1 : ℝ) * reducedBoundaryFirstFlux α lam S Φ Ψ γ₁ =
        (1 + a) ^ (-1 : ℝ) * ((1 / 3 : ℝ) * Lm) := by
      rw [h1]
      ring
    exact mul_left_cancel₀ hpos h1'
  · intro h t ht
    have hta := ha t ht
    rw [movingBoundaryFirstFlux_at_curve_similarityAnsatz hta hΦ, mul_assoc,
      movingBoundaryCurve_inv_mul_deriv hγ hta, h]
    ring

/-- Constraint I parameter identification: under the homogeneous first Ermakov--Ray--Reid /
Painlevé II equation at `ξ = γ₁`, `reducedBoundaryFirstFlux α lam S Φ Ψ γ₁ = (1 / 3) * Lm` is
equivalent to `Lm = γ₁ * Φ γ₁`. -/
theorem constraint_I_param_iff {α lam γ₁ Lm : ℝ} {S : ℝ → ℝ} {Φ Ψ : ℝ → ℝ}
    (hode : errPainleveFirstLHS α lam S Φ Ψ γ₁ = 0) :
    reducedBoundaryFirstFlux α lam S Φ Ψ γ₁ = (1 / 3 : ℝ) * Lm ↔ Lm = γ₁ * Φ γ₁ := by
  rw [errPainleveFirstLHS_eq_reducedBoundaryFirstFlux, sub_eq_zero] at hode
  rw [hode]
  constructor
  · intro h; linarith
  · intro h; linarith

/-- Complete Constraint I characterization under the homogeneous first Ermakov--Ray--Reid /
Painlevé II equation at `γ₁ ≠ 0` with `Φ γ₁ ≠ 0`: the first Stefan flux boundary condition holds
for all `t > 0` if and only if `i = -1` and `Lm = γ₁ * Φ γ₁`. -/
theorem constraint_I_of_errPainleve {α lam a γ₁ i Lm : ℝ} {S : ℝ → ℝ} {Φ Ψ : ℝ → ℝ}
    (hγ : γ₁ ≠ 0) (ha : ∀ t > 0, 0 < t + a) (hΦ : ContDiffAt ℝ 2 Φ γ₁)
    (hΦ_ne : Φ γ₁ ≠ 0) (hode : errPainleveFirstLHS α lam S Φ Ψ γ₁ = 0) :
    (∀ t > 0, movingBoundaryFirstFlux α lam a S
        (similarityAnsatz a (-1 / 3 : ℝ) (1 / 3 : ℝ) Φ)
        (similarityAnsatz a (-1 / 3 : ℝ) (1 / 3 : ℝ) Ψ) t (movingBoundaryCurve γ₁ a t) =
      Lm * (movingBoundaryCurve γ₁ a t) ^ i * deriv (movingBoundaryCurve γ₁ a) t) ↔
      i = -1 ∧ Lm = γ₁ * Φ γ₁ := by
  constructor
  · intro h
    have hconst : ∀ t > 0, reducedBoundaryFirstFlux α lam S Φ Ψ γ₁ =
        (t + a) ^ (2 * (1 / 3 : ℝ) - (-1 / 3 : ℝ)) * Lm * (movingBoundaryCurve γ₁ a t) ^ i *
          deriv (movingBoundaryCurve γ₁ a) t := fun t ht ↦
      reducedBoundaryFirstFlux_eq_mul_boundary_vel (ha t ht) hΦ (h t ht)
    have hred_eq : reducedBoundaryFirstFlux α lam S Φ Ψ γ₁ = (1 / 3 : ℝ) * (γ₁ * Φ γ₁) := by
      have h' := hode
      rw [errPainleveFirstLHS_eq_reducedBoundaryFirstFlux, sub_eq_zero] at h'
      linarith
    have hflux_ne : reducedBoundaryFirstFlux α lam S Φ Ψ γ₁ ≠ 0 := by
      rw [hred_eq]
      exact mul_ne_zero (by norm_num) (mul_ne_zero hγ hΦ_ne)
    obtain ⟨hi, hlm⟩ := constraint_I_exponent_of_flux_ne_zero hγ hflux_ne ha hconst
    exact ⟨hi, (constraint_I_param_iff hode).mp hlm⟩
  · rintro ⟨rfl, hlm⟩
    exact (constraint_I_flux_iff hγ ha hΦ).mpr ((constraint_I_param_iff hode).mpr hlm)

/-- Constraint II (positive boundary parameter): when `0 < γ₂` and `Mm ≠ 0`, time-independence of
the second reduced boundary flux identity forces `i = -1` and
`reducedBoundarySecondFlux α lam T Φ Ψ γ₂ = (1 / 3) * Mm`. -/
theorem constraint_II_exponent_of_pos {α lam a γ₂ i Mm : ℝ} {T : ℝ → ℝ} {Φ Ψ : ℝ → ℝ}
    (hγ : 0 < γ₂) (hMm : Mm ≠ 0) (ha : ∀ t > 0, 0 < t + a)
    (hconst : ∀ t > 0, reducedBoundarySecondFlux α lam T Φ Ψ γ₂ =
      (t + a) ^ (2 * (1 / 3 : ℝ) - (-1 / 3 : ℝ)) * Mm * (movingBoundaryCurve γ₂ a t) ^ i *
        deriv (movingBoundaryCurve γ₂ a) t) :
    i = -1 ∧ reducedBoundarySecondFlux α lam T Φ Ψ γ₂ = (1 / 3 : ℝ) * Mm := by
  simp only [reducedBoundarySecondFlux_eq_first_swap] at hconst ⊢
  exact constraint_I_exponent_of_pos hγ hMm ha hconst

/-- Constraint II (nonvanishing flux, arbitrary nonzero `γ₂`): whenever `γ₂ ≠ 0` and
`reducedBoundarySecondFlux α lam T Φ Ψ γ₂ ≠ 0`, time-independence forces `i = -1` and
`reducedBoundarySecondFlux α lam T Φ Ψ γ₂ = (1 / 3) * Mm`. -/
theorem constraint_II_exponent_of_flux_ne_zero {α lam a γ₂ i Mm : ℝ} {T : ℝ → ℝ}
    {Φ Ψ : ℝ → ℝ} (hγ : γ₂ ≠ 0) (hflux : reducedBoundarySecondFlux α lam T Φ Ψ γ₂ ≠ 0)
    (ha : ∀ t > 0, 0 < t + a)
    (hconst : ∀ t > 0, reducedBoundarySecondFlux α lam T Φ Ψ γ₂ =
      (t + a) ^ (2 * (1 / 3 : ℝ) - (-1 / 3 : ℝ)) * Mm * (movingBoundaryCurve γ₂ a t) ^ i *
        deriv (movingBoundaryCurve γ₂ a) t) :
    i = -1 ∧ reducedBoundarySecondFlux α lam T Φ Ψ γ₂ = (1 / 3 : ℝ) * Mm := by
  simp only [reducedBoundarySecondFlux_eq_first_swap] at hflux hconst ⊢
  exact constraint_I_exponent_of_flux_ne_zero hγ hflux ha hconst

/-- Constraint II equivalence at `i = -1` for any `γ₂ ≠ 0`: the second Stefan flux boundary
condition for the matched similarity ansatz holds for all `t > 0` if and only if
`reducedBoundarySecondFlux α lam T Φ Ψ γ₂ = (1 / 3) * Mm`. -/
theorem constraint_II_flux_iff {α lam a γ₂ Mm : ℝ} {T : ℝ → ℝ} {Φ Ψ : ℝ → ℝ}
    (hγ : γ₂ ≠ 0) (ha : ∀ t > 0, 0 < t + a) (hΨ : ContDiffAt ℝ 2 Ψ γ₂) :
    (∀ t > 0, movingBoundarySecondFlux α lam a T
        (similarityAnsatz a (-1 / 3 : ℝ) (1 / 3 : ℝ) Φ)
        (similarityAnsatz a (-1 / 3 : ℝ) (1 / 3 : ℝ) Ψ) t (movingBoundaryCurve γ₂ a t) =
      Mm * (movingBoundaryCurve γ₂ a t) ^ (-1 : ℝ) * deriv (movingBoundaryCurve γ₂ a) t) ↔
      reducedBoundarySecondFlux α lam T Φ Ψ γ₂ = (1 / 3 : ℝ) * Mm := by
  simp only [movingBoundarySecondFlux_eq_first_swap, reducedBoundarySecondFlux_eq_first_swap]
  exact constraint_I_flux_iff hγ ha hΨ

/-- Constraint II parameter identification: under the homogeneous second Ermakov--Ray--Reid /
Painlevé II equation at `ξ = γ₂`, `reducedBoundarySecondFlux α lam T Φ Ψ γ₂ = (1 / 3) * Mm` is
equivalent to `Mm = γ₂ * Ψ γ₂`. -/
theorem constraint_II_param_iff {α lam γ₂ Mm : ℝ} {T : ℝ → ℝ} {Φ Ψ : ℝ → ℝ}
    (hode : errPainleveSecondLHS α lam T Φ Ψ γ₂ = 0) :
    reducedBoundarySecondFlux α lam T Φ Ψ γ₂ = (1 / 3 : ℝ) * Mm ↔ Mm = γ₂ * Ψ γ₂ := by
  rw [errPainleveSecondLHS_eq_first_swap] at hode
  rw [reducedBoundarySecondFlux_eq_first_swap]
  exact constraint_I_param_iff hode

/-- Complete Constraint II characterization under the homogeneous second Ermakov--Ray--Reid /
Painlevé II equation at `γ₂ ≠ 0` with `Ψ γ₂ ≠ 0`: the second Stefan flux boundary condition holds
for all `t > 0` if and only if `i = -1` and `Mm = γ₂ * Ψ γ₂`. -/
theorem constraint_II_of_errPainleve {α lam a γ₂ i Mm : ℝ} {T : ℝ → ℝ} {Φ Ψ : ℝ → ℝ}
    (hγ : γ₂ ≠ 0) (ha : ∀ t > 0, 0 < t + a) (hΨ : ContDiffAt ℝ 2 Ψ γ₂)
    (hΨ_ne : Ψ γ₂ ≠ 0) (hode : errPainleveSecondLHS α lam T Φ Ψ γ₂ = 0) :
    (∀ t > 0, movingBoundarySecondFlux α lam a T
        (similarityAnsatz a (-1 / 3 : ℝ) (1 / 3 : ℝ) Φ)
        (similarityAnsatz a (-1 / 3 : ℝ) (1 / 3 : ℝ) Ψ) t (movingBoundaryCurve γ₂ a t) =
      Mm * (movingBoundaryCurve γ₂ a t) ^ i * deriv (movingBoundaryCurve γ₂ a) t) ↔
      i = -1 ∧ Mm = γ₂ * Ψ γ₂ := by
  simp only [movingBoundarySecondFlux_eq_first_swap]
  rw [errPainleveSecondLHS_eq_first_swap] at hode
  exact constraint_I_of_errPainleve hγ ha hΨ hΨ_ne hode

/-- Helper scaling for the Dirichlet boundary condition under the similarity ansatz. -/
private theorem dirichlet_ansatz_eq_iff {a γ j Pm : ℝ} {Φ : ℝ → ℝ} {t : ℝ} (ht : 0 < t + a) :
    similarityAnsatz a (-1 / 3 : ℝ) (1 / 3 : ℝ) Φ t (movingBoundaryCurve γ a t) =
        Pm * (movingBoundaryCurve γ a t) ^ j ↔
      Φ γ = (Pm * γ ^ j) * (t + a) ^ ((j + 1) / 3 : ℝ) := by
  rw [similarityAnsatz_apply, similarityVar_movingBoundaryCurve ht, movingBoundaryCurve_rpow ht]
  have hinv : (t + a) ^ (1 / 3 : ℝ) * (t + a) ^ (-1 / 3 : ℝ) = 1 := by
    rw [← rpow_add ht]
    norm_num
  have hpow : (t + a) ^ (1 / 3 : ℝ) * (t + a) ^ (j / 3 : ℝ) =
      (t + a) ^ ((j + 1) / 3 : ℝ) := by
    rw [← rpow_add ht]
    congr 1
    ring
  constructor
  · intro h
    have hm := congrArg ((t + a) ^ (1 / 3 : ℝ) * ·) h
    calc
      Φ γ = ((t + a) ^ (1 / 3 : ℝ) * (t + a) ^ (-1 / 3 : ℝ)) * Φ γ := by rw [hinv, one_mul]
      _ = (t + a) ^ (1 / 3 : ℝ) * ((t + a) ^ (-1 / 3 : ℝ) * Φ γ) := by ring
      _ = (t + a) ^ (1 / 3 : ℝ) * (Pm * (γ ^ j * (t + a) ^ (j / 3 : ℝ))) := hm
      _ = (Pm * γ ^ j) * ((t + a) ^ (1 / 3 : ℝ) * (t + a) ^ (j / 3 : ℝ)) := by ring
      _ = (Pm * γ ^ j) * (t + a) ^ ((j + 1) / 3 : ℝ) := by rw [hpow]
  · intro h
    have hm := congrArg ((t + a) ^ (-1 / 3 : ℝ) * ·) h
    calc
      (t + a) ^ (-1 / 3 : ℝ) * Φ γ =
          (t + a) ^ (-1 / 3 : ℝ) * ((Pm * γ ^ j) * (t + a) ^ ((j + 1) / 3 : ℝ)) := hm
      _ = Pm * (γ ^ j * ((t + a) ^ (-1 / 3 : ℝ) * (t + a) ^ ((j + 1) / 3 : ℝ))) := by ring
      _ = Pm * (γ ^ j * (t + a) ^ (j / 3 : ℝ)) := by
        congr 2
        rw [← rpow_add ht]
        congr 1
        ring

/-- Constraint III (positive boundary parameter): when `0 < γ₁` and `Pm ≠ 0`, the Dirichlet
boundary condition on `x = Σ₁(t)` under the similarity ansatz forces `j = -1` and
`Pm = γ₁ * Φ γ₁`. -/
theorem constraint_III_exponent_of_pos {a γ₁ j Pm : ℝ} {Φ : ℝ → ℝ}
    (hγ : 0 < γ₁) (hPm : Pm ≠ 0) (ha : ∀ t > 0, 0 < t + a)
    (hbc : ∀ t > 0, similarityAnsatz a (-1 / 3 : ℝ) (1 / 3 : ℝ) Φ t (movingBoundaryCurve γ₁ a t) =
      Pm * (movingBoundaryCurve γ₁ a t) ^ j) :
    j = -1 ∧ Pm = γ₁ * Φ γ₁ := by
  have hconst : ∀ t > 0, Φ γ₁ = (Pm * γ₁ ^ j) * (t + a) ^ ((j + 1) / 3 : ℝ) := fun t ht ↦
    (dirichlet_ansatz_eq_iff (ha t ht)).mp (hbc t ht)
  have hK : Pm * γ₁ ^ j ≠ 0 := mul_ne_zero hPm (rpow_pos_of_pos hγ j).ne'
  obtain ⟨hp, hval⟩ := eq_zero_and_const_of_rpow_eq_const ha hK hconst
  have hj : j = -1 := by linarith
  subst hj
  rw [rpow_neg_one] at hval
  refine ⟨rfl, ?_⟩
  calc
    Pm = γ₁ * (Pm * γ₁⁻¹) := by field_simp [hγ.ne']
    _ = γ₁ * Φ γ₁ := by rw [← hval]

/-- Constraint III (nonvanishing profile, arbitrary nonzero `γ₁`): whenever `γ₁ ≠ 0` and
`Φ γ₁ ≠ 0`, the Dirichlet boundary condition on `x = Σ₁(t)` under the similarity ansatz forces
`j = -1` and `Pm = γ₁ * Φ γ₁`. -/
theorem constraint_III_exponent_of_ne_zero {a γ₁ j Pm : ℝ} {Φ : ℝ → ℝ}
    (hγ : γ₁ ≠ 0) (hΦ_ne : Φ γ₁ ≠ 0) (ha : ∀ t > 0, 0 < t + a)
    (hbc : ∀ t > 0, similarityAnsatz a (-1 / 3 : ℝ) (1 / 3 : ℝ) Φ t (movingBoundaryCurve γ₁ a t) =
      Pm * (movingBoundaryCurve γ₁ a t) ^ j) :
    j = -1 ∧ Pm = γ₁ * Φ γ₁ := by
  have hconst : ∀ t > 0, Φ γ₁ = (Pm * γ₁ ^ j) * (t + a) ^ ((j + 1) / 3 : ℝ) := fun t ht ↦
    (dirichlet_ansatz_eq_iff (ha t ht)).mp (hbc t ht)
  obtain ⟨hp, hval⟩ := eq_zero_and_const_of_const_ne_zero ha hΦ_ne hconst
  have hj : j = -1 := by linarith
  subst hj
  rw [rpow_neg_one] at hval
  refine ⟨rfl, ?_⟩
  calc
    Pm = γ₁ * (Pm * γ₁⁻¹) := by field_simp [hγ]
    _ = γ₁ * Φ γ₁ := by rw [← hval]

/-- Constraint III equivalence at `j = -1` for any `γ₁ ≠ 0`: the Dirichlet boundary condition on
`x = Σ₁(t)` under the similarity ansatz holds for all `t > 0` if and only if
`Pm = γ₁ * Φ γ₁`. -/
theorem constraint_III_param_iff {a γ₁ Pm : ℝ} {Φ : ℝ → ℝ}
    (hγ : γ₁ ≠ 0) (ha : ∀ t > 0, 0 < t + a) :
    (∀ t > 0, similarityAnsatz a (-1 / 3 : ℝ) (1 / 3 : ℝ) Φ t (movingBoundaryCurve γ₁ a t) =
      Pm * (movingBoundaryCurve γ₁ a t) ^ (-1 : ℝ)) ↔ Pm = γ₁ * Φ γ₁ := by
  constructor
  · intro h
    have h1 := (dirichlet_ansatz_eq_iff (ha 1 one_pos)).mp (h 1 one_pos)
    have hexp : ((-1 : ℝ) + 1) / 3 = 0 := by norm_num
    rw [hexp, rpow_zero, mul_one, rpow_neg_one] at h1
    calc
      Pm = γ₁ * (Pm * γ₁⁻¹) := by field_simp [hγ]
      _ = γ₁ * Φ γ₁ := by rw [← h1]
  · intro hpm t ht
    refine (dirichlet_ansatz_eq_iff (ha t ht)).mpr ?_
    have hexp : ((-1 : ℝ) + 1) / 3 = 0 := by norm_num
    rw [hexp, rpow_zero, mul_one, rpow_neg_one, hpm]
    field_simp [hγ]

/-- Constraint III parameter matching combining the Dirichlet and Stefan conditions on `x = Σ₁(t)`:
`Pm = γ₁ * Φ γ₁` and `Lm = Pm`. -/
theorem constraint_III_eq_Lm {α lam a γ₁ j Lm Pm : ℝ} {S : ℝ → ℝ} {Φ Ψ : ℝ → ℝ}
    (hγ : γ₁ ≠ 0) (ha : ∀ t > 0, 0 < t + a) (hΦ : ContDiffAt ℝ 2 Φ γ₁)
    (hΦ_ne : Φ γ₁ ≠ 0) (hode : errPainleveFirstLHS α lam S Φ Ψ γ₁ = 0)
    (hflux : ∀ t > 0, movingBoundaryFirstFlux α lam a S
        (similarityAnsatz a (-1 / 3 : ℝ) (1 / 3 : ℝ) Φ)
        (similarityAnsatz a (-1 / 3 : ℝ) (1 / 3 : ℝ) Ψ) t (movingBoundaryCurve γ₁ a t) =
      Lm * (movingBoundaryCurve γ₁ a t) ^ (-1 : ℝ) * deriv (movingBoundaryCurve γ₁ a) t)
    (hval : ∀ t > 0, similarityAnsatz a (-1 / 3 : ℝ) (1 / 3 : ℝ) Φ t
        (movingBoundaryCurve γ₁ a t) =
      Pm * (movingBoundaryCurve γ₁ a t) ^ j) :
    j = -1 ∧ Pm = γ₁ * Φ γ₁ ∧ Lm = Pm := by
  obtain ⟨_, hlm⟩ := (constraint_I_of_errPainleve hγ ha hΦ hΦ_ne hode).mp hflux
  obtain ⟨hj, hpm⟩ := constraint_III_exponent_of_ne_zero hγ hΦ_ne ha hval
  exact ⟨hj, hpm, hlm.trans hpm.symm⟩

/-- Constraint IV (positive boundary parameter): when `0 < γ₂` and `Rm ≠ 0`, the Dirichlet
boundary condition on `x = Σ₂(t)` under the similarity ansatz forces `l = -1` and
`Rm = γ₂ * Ψ γ₂`. -/
theorem constraint_IV_exponent_of_pos {a γ₂ l Rm : ℝ} {Ψ : ℝ → ℝ}
    (hγ : 0 < γ₂) (hRm : Rm ≠ 0) (ha : ∀ t > 0, 0 < t + a)
    (hbc : ∀ t > 0, similarityAnsatz a (-1 / 3 : ℝ) (1 / 3 : ℝ) Ψ t (movingBoundaryCurve γ₂ a t) =
      Rm * (movingBoundaryCurve γ₂ a t) ^ l) :
    l = -1 ∧ Rm = γ₂ * Ψ γ₂ :=
  constraint_III_exponent_of_pos hγ hRm ha hbc

/-- Constraint IV (nonvanishing profile, arbitrary nonzero `γ₂`): whenever `γ₂ ≠ 0` and
`Ψ γ₂ ≠ 0`, the Dirichlet boundary condition on `x = Σ₂(t)` under the similarity ansatz forces
`l = -1` and `Rm = γ₂ * Ψ γ₂`. -/
theorem constraint_IV_exponent_of_ne_zero {a γ₂ l Rm : ℝ} {Ψ : ℝ → ℝ}
    (hγ : γ₂ ≠ 0) (hΨ_ne : Ψ γ₂ ≠ 0) (ha : ∀ t > 0, 0 < t + a)
    (hbc : ∀ t > 0, similarityAnsatz a (-1 / 3 : ℝ) (1 / 3 : ℝ) Ψ t (movingBoundaryCurve γ₂ a t) =
      Rm * (movingBoundaryCurve γ₂ a t) ^ l) :
    l = -1 ∧ Rm = γ₂ * Ψ γ₂ :=
  constraint_III_exponent_of_ne_zero hγ hΨ_ne ha hbc

/-- Constraint IV equivalence at `l = -1` for any `γ₂ ≠ 0`: the Dirichlet boundary condition on
`x = Σ₂(t)` under the similarity ansatz holds for all `t > 0` if and only if
`Rm = γ₂ * Ψ γ₂`. -/
theorem constraint_IV_param_iff {a γ₂ Rm : ℝ} {Ψ : ℝ → ℝ}
    (hγ : γ₂ ≠ 0) (ha : ∀ t > 0, 0 < t + a) :
    (∀ t > 0, similarityAnsatz a (-1 / 3 : ℝ) (1 / 3 : ℝ) Ψ t (movingBoundaryCurve γ₂ a t) =
      Rm * (movingBoundaryCurve γ₂ a t) ^ (-1 : ℝ)) ↔ Rm = γ₂ * Ψ γ₂ :=
  constraint_III_param_iff hγ ha

/-- Constraint IV parameter matching combining the Dirichlet and Stefan conditions on `x = Σ₂(t)`:
`Rm = γ₂ * Ψ γ₂` and `Mm = Rm`. -/
theorem constraint_IV_eq_Mm {α lam a γ₂ l Mm Rm : ℝ} {T : ℝ → ℝ} {Φ Ψ : ℝ → ℝ}
    (hγ : γ₂ ≠ 0) (ha : ∀ t > 0, 0 < t + a) (hΨ : ContDiffAt ℝ 2 Ψ γ₂)
    (hΨ_ne : Ψ γ₂ ≠ 0) (hode : errPainleveSecondLHS α lam T Φ Ψ γ₂ = 0)
    (hflux : ∀ t > 0, movingBoundarySecondFlux α lam a T
        (similarityAnsatz a (-1 / 3 : ℝ) (1 / 3 : ℝ) Φ)
        (similarityAnsatz a (-1 / 3 : ℝ) (1 / 3 : ℝ) Ψ) t (movingBoundaryCurve γ₂ a t) =
      Mm * (movingBoundaryCurve γ₂ a t) ^ (-1 : ℝ) * deriv (movingBoundaryCurve γ₂ a) t)
    (hval : ∀ t > 0, similarityAnsatz a (-1 / 3 : ℝ) (1 / 3 : ℝ) Ψ t
        (movingBoundaryCurve γ₂ a t) =
      Rm * (movingBoundaryCurve γ₂ a t) ^ l) :
    l = -1 ∧ Rm = γ₂ * Ψ γ₂ ∧ Mm = Rm := by
  obtain ⟨_, hmm⟩ := (constraint_II_of_errPainleve hγ ha hΨ hΨ_ne hode).mp hflux
  obtain ⟨hl, hrm⟩ := constraint_IV_exponent_of_ne_zero hγ hΨ_ne ha hval
  exact ⟨hl, hrm, hmm.trans hrm.symm⟩

/-! ### Master moving boundary reduction theorems -/

/-- Auxiliary lemma deriving interior PDE and boundary regularity on `movingBoundaryRegion` from a
homogeneous hybrid Ermakov--Ray--Reid / Painlevé II solution on an open neighborhood `U` of
`[γ₁, γ₂]`. -/
private theorem movingBoundary_interior_and_reg_of_isERRPainleveIISolutionOn
    {α lam a γ₁ γ₂ : ℝ} {S T : ℝ → ℝ} {Φ Ψ : ℝ → ℝ} {U : Set ℝ}
    (hU : Icc γ₁ γ₂ ⊆ U) (hγ : γ₁ < γ₂)
    (hΦ3 : ContDiffOn ℝ 3 Φ U) (hΨ3 : ContDiffOn ℝ 3 Ψ U)
    (hST : ∀ ξ ∈ U, DifferentiableAt ℝ S (Ψ ξ / Φ ξ) ∧ DifferentiableAt ℝ T (Φ ξ / Ψ ξ))
    (hsol : IsERRPainleveIISolutionOn α lam 0 0 S T Φ Ψ U) :
    IsCoupledMKdVSolutionOn α lam a (-2 : ℝ) S T
        (similarityAnsatz a (-1 / 3 : ℝ) (1 / 3 : ℝ) Φ)
        (similarityAnsatz a (-1 / 3 : ℝ) (1 / 3 : ℝ) Ψ) (movingBoundaryRegion a γ₁ γ₂) ∧
      (∀ t : ℝ, 0 < t + a →
        similarityAnsatz a (-1 / 3 : ℝ) (1 / 3 : ℝ) Φ t (movingBoundaryCurve γ₁ a t) ≠ 0 ∧
        similarityAnsatz a (-1 / 3 : ℝ) (1 / 3 : ℝ) Ψ t (movingBoundaryCurve γ₁ a t) ≠ 0 ∧
        ContDiffAt ℝ 2 (similarityAnsatz a (-1 / 3 : ℝ) (1 / 3 : ℝ) Φ t)
          (movingBoundaryCurve γ₁ a t)) ∧
      (∀ t : ℝ, 0 < t + a →
        similarityAnsatz a (-1 / 3 : ℝ) (1 / 3 : ℝ) Φ t (movingBoundaryCurve γ₂ a t) ≠ 0 ∧
        similarityAnsatz a (-1 / 3 : ℝ) (1 / 3 : ℝ) Ψ t (movingBoundaryCurve γ₂ a t) ≠ 0 ∧
        ContDiffAt ℝ 2 (similarityAnsatz a (-1 / 3 : ℝ) (1 / 3 : ℝ) Ψ t)
          (movingBoundaryCurve γ₂ a t)) := by
  have hpde : IsCoupledMKdVSolutionOn α lam a (-2 : ℝ) S T
      (similarityAnsatz a (-1 / 3 : ℝ) (1 / 3 : ℝ) Φ)
      (similarityAnsatz a (-1 / 3 : ℝ) (1 / 3 : ℝ) Ψ) (movingBoundaryRegion a γ₁ γ₂) :=
    (hsol.isCoupledMKdVSolutionOn hΦ3 hΨ3 hST).mono
      (movingBoundaryRegion_subset_similarityDomain (Ioo_subset_Icc_self.trans hU))
      (isOpen_movingBoundaryRegion a γ₁ γ₂)
  have hγ₁U : γ₁ ∈ U := hU ⟨le_rfl, hγ.le⟩
  have hγ₂U : γ₂ ∈ U := hU ⟨hγ.le, le_rfl⟩
  have hΦγ₁ : ContDiffAt ℝ 2 Φ γ₁ := hsol.contDiffOn_first.contDiffAt (hsol.isOpen.mem_nhds hγ₁U)
  have hΨγ₂ : ContDiffAt ℝ 2 Ψ γ₂ := hsol.contDiffOn_second.contDiffAt (hsol.isOpen.mem_nhds hγ₂U)
  refine ⟨hpde, ?_, ?_⟩
  · intro t ht
    have hxi : similarityVar a (1 / 3 : ℝ) t (movingBoundaryCurve γ₁ a t) = γ₁ :=
      similarityVar_movingBoundaryCurve ht
    refine ⟨?_, ?_, ?_⟩
    · exact (similarityAnsatz_ne_zero_iff ht).mpr (by rw [hxi]; exact hsol.first_ne_zero hγ₁U)
    · exact (similarityAnsatz_ne_zero_iff ht).mpr (by rw [hxi]; exact hsol.second_ne_zero hγ₁U)
    · exact similarityAnsatz_space_contDiffAt (by rwa [hxi])
  · intro t ht
    have hxi : similarityVar a (1 / 3 : ℝ) t (movingBoundaryCurve γ₂ a t) = γ₂ :=
      similarityVar_movingBoundaryCurve ht
    refine ⟨?_, ?_, ?_⟩
    · exact (similarityAnsatz_ne_zero_iff ht).mpr (by rw [hxi]; exact hsol.first_ne_zero hγ₂U)
    · exact (similarityAnsatz_ne_zero_iff ht).mpr (by rw [hxi]; exact hsol.second_ne_zero hγ₂U)
    · exact similarityAnsatz_space_contDiffAt (by rwa [hxi])

/-- Full bidirectional characterization of the moving boundary problem at fixed matched exponents
`i = j = l = -1` for any similarity solution arising from a homogeneous hybrid Ermakov--Ray--Reid /
Painlevé II solution `(Φ, Ψ)` on an open neighborhood `U ⊇ [γ₁, γ₂]` with `γ₁ < γ₂` and
`γ₁ ≠ 0`, `γ₂ ≠ 0`. -/
theorem satisfiesMovingBoundaryProblem_matched_iff {α lam a γ₁ γ₂ Lm Mm Pm Rm : ℝ}
    {S T : ℝ → ℝ} {Φ Ψ : ℝ → ℝ} {U : Set ℝ}
    (hU : Icc γ₁ γ₂ ⊆ U) (hγ : γ₁ < γ₂) (hγ₁ : γ₁ ≠ 0) (hγ₂ : γ₂ ≠ 0)
    (ha : ∀ t > 0, 0 < t + a)
    (hΦ3 : ContDiffOn ℝ 3 Φ U) (hΨ3 : ContDiffOn ℝ 3 Ψ U)
    (hST : ∀ ξ ∈ U, DifferentiableAt ℝ S (Ψ ξ / Φ ξ) ∧ DifferentiableAt ℝ T (Φ ξ / Ψ ξ))
    (hsol : IsERRPainleveIISolutionOn α lam 0 0 S T Φ Ψ U) :
    SatisfiesMovingBoundaryProblem α lam a γ₁ γ₂ (-1) (-1) (-1) Lm Mm Pm Rm S T
        (similarityAnsatz a (-1 / 3 : ℝ) (1 / 3 : ℝ) Φ)
        (similarityAnsatz a (-1 / 3 : ℝ) (1 / 3 : ℝ) Ψ) ↔
      Lm = γ₁ * Φ γ₁ ∧ Mm = γ₂ * Ψ γ₂ ∧ Pm = γ₁ * Φ γ₁ ∧ Rm = γ₂ * Ψ γ₂ := by
  have hγ₁U : γ₁ ∈ U := hU ⟨le_rfl, hγ.le⟩
  have hγ₂U : γ₂ ∈ U := hU ⟨hγ.le, le_rfl⟩
  have hΦγ₁ : ContDiffAt ℝ 2 Φ γ₁ := hsol.contDiffOn_first.contDiffAt (hsol.isOpen.mem_nhds hγ₁U)
  have hΨγ₂ : ContDiffAt ℝ 2 Ψ γ₂ := hsol.contDiffOn_second.contDiffAt (hsol.isOpen.mem_nhds hγ₂U)
  have hflux1_iff := constraint_I_of_errPainleve (α := α) (lam := lam) (a := a)
    (i := (-1 : ℝ)) (Lm := Lm) hγ₁ ha hΦγ₁ (hsol.first_ne_zero hγ₁U) (hsol.first_eq hγ₁U)
  have hflux2_iff := constraint_II_of_errPainleve (α := α) (lam := lam) (a := a)
    (i := (-1 : ℝ)) (Mm := Mm) hγ₂ ha hΨγ₂ (hsol.second_ne_zero hγ₂U) (hsol.second_eq hγ₂U)
  have hval1_iff := constraint_III_param_iff (a := a) (Pm := Pm) (Φ := Φ) hγ₁ ha
  have hval2_iff := constraint_IV_param_iff (a := a) (Rm := Rm) (Ψ := Ψ) hγ₂ ha
  constructor
  · intro hmb
    exact ⟨(hflux1_iff.mp (fun t ht ↦ hmb.first_flux_eq ht)).2,
      (hflux2_iff.mp (fun t ht ↦ hmb.second_flux_eq ht)).2,
      hval1_iff.mp (fun t ht ↦ hmb.first_value_eq ht),
      hval2_iff.mp (fun t ht ↦ hmb.second_value_eq ht)⟩
  · rintro ⟨hlm, hmm, hpm, hrm⟩
    obtain ⟨hpde, hreg1, hreg2⟩ :=
      movingBoundary_interior_and_reg_of_isERRPainleveIISolutionOn hU hγ hΦ3 hΨ3 hST hsol
    refine ⟨hγ, ha, hpde, fun t ht ↦ hreg1 t (ha t ht), fun t ht ↦ hreg2 t (ha t ht),
      ?_, ?_, ?_, ?_⟩
    · exact hflux1_iff.mpr ⟨rfl, hlm⟩
    · exact hflux2_iff.mpr ⟨rfl, hmm⟩
    · exact hval1_iff.mpr hpm
    · exact hval2_iff.mpr hrm

/-- Constructive synthesis: any smooth nonvanishing solution `(Φ, Ψ)` of the homogeneous hybrid
Ermakov--Ray--Reid / Painlevé II system on an open neighborhood `U ⊇ [γ₁, γ₂]` (`γ₁ < γ₂`,
`γ₁ ≠ 0`, `γ₂ ≠ 0`) generates via the similarity ansatz an exact classical solution of the moving
boundary problem with exponents `i = j = l = -1`, `L_m = P_m = γ₁ Φ(γ₁)`, and
`M_m = R_m = γ₂ Ψ(γ₂)`. -/
theorem satisfiesMovingBoundaryProblem_of_isERRPainleveIISolutionOn
    {α lam a γ₁ γ₂ : ℝ} {S T : ℝ → ℝ} {Φ Ψ : ℝ → ℝ} {U : Set ℝ}
    (hU : Icc γ₁ γ₂ ⊆ U) (hγ : γ₁ < γ₂) (hγ₁ : γ₁ ≠ 0) (hγ₂ : γ₂ ≠ 0)
    (ha : ∀ t > 0, 0 < t + a)
    (hΦ3 : ContDiffOn ℝ 3 Φ U) (hΨ3 : ContDiffOn ℝ 3 Ψ U)
    (hST : ∀ ξ ∈ U, DifferentiableAt ℝ S (Ψ ξ / Φ ξ) ∧ DifferentiableAt ℝ T (Φ ξ / Ψ ξ))
    (hsol : IsERRPainleveIISolutionOn α lam 0 0 S T Φ Ψ U) :
    SatisfiesMovingBoundaryProblem α lam a γ₁ γ₂ (-1) (-1) (-1)
        (γ₁ * Φ γ₁) (γ₂ * Ψ γ₂) (γ₁ * Φ γ₁) (γ₂ * Ψ γ₂) S T
        (similarityAnsatz a (-1 / 3 : ℝ) (1 / 3 : ℝ) Φ)
        (similarityAnsatz a (-1 / 3 : ℝ) (1 / 3 : ℝ) Ψ) :=
  (satisfiesMovingBoundaryProblem_matched_iff hU hγ hγ₁ hγ₂ ha hΦ3 hΨ3 hST hsol).mpr
    ⟨rfl, rfl, rfl, rfl⟩

/-- Complete bidirectional exponent-and-parameter characterization of the moving boundary problem
under the similarity ansatz: for arbitrary real exponents `(i, j, l)` and boundary parameters
`(Lm, Mm, Pm, Rm)`, the similarity ansatz built from a homogeneous hybrid Ermakov--Ray--Reid /
Painlevé II solution `(Φ, Ψ)` on `U ⊇ [γ₁, γ₂]` (`γ₁ < γ₂`, `γ₁ ≠ 0`, `γ₂ ≠ 0`) solves the moving
boundary problem if and only if `i = -1`, `j = -1`, `l = -1`, `Lm = Pm = γ₁ Φ(γ₁)`, and
`Mm = Rm = γ₂ Ψ(γ₂)`. -/
theorem satisfiesMovingBoundaryProblem_similarityAnsatz_iff
    {α lam a γ₁ γ₂ i j l Lm Mm Pm Rm : ℝ} {S T : ℝ → ℝ} {Φ Ψ : ℝ → ℝ} {U : Set ℝ}
    (hU : Icc γ₁ γ₂ ⊆ U) (hγ : γ₁ < γ₂) (hγ₁ : γ₁ ≠ 0) (hγ₂ : γ₂ ≠ 0)
    (ha : ∀ t > 0, 0 < t + a)
    (hΦ3 : ContDiffOn ℝ 3 Φ U) (hΨ3 : ContDiffOn ℝ 3 Ψ U)
    (hST : ∀ ξ ∈ U, DifferentiableAt ℝ S (Ψ ξ / Φ ξ) ∧ DifferentiableAt ℝ T (Φ ξ / Ψ ξ))
    (hsol : IsERRPainleveIISolutionOn α lam 0 0 S T Φ Ψ U) :
    SatisfiesMovingBoundaryProblem α lam a γ₁ γ₂ i j l Lm Mm Pm Rm S T
        (similarityAnsatz a (-1 / 3 : ℝ) (1 / 3 : ℝ) Φ)
        (similarityAnsatz a (-1 / 3 : ℝ) (1 / 3 : ℝ) Ψ) ↔
      i = -1 ∧ j = -1 ∧ l = -1 ∧
        Lm = γ₁ * Φ γ₁ ∧ Mm = γ₂ * Ψ γ₂ ∧ Pm = γ₁ * Φ γ₁ ∧ Rm = γ₂ * Ψ γ₂ := by
  have hγ₁U : γ₁ ∈ U := hU ⟨le_rfl, hγ.le⟩
  have hγ₂U : γ₂ ∈ U := hU ⟨hγ.le, le_rfl⟩
  have hΦγ₁ : ContDiffAt ℝ 2 Φ γ₁ := hsol.contDiffOn_first.contDiffAt (hsol.isOpen.mem_nhds hγ₁U)
  have hΨγ₂ : ContDiffAt ℝ 2 Ψ γ₂ := hsol.contDiffOn_second.contDiffAt (hsol.isOpen.mem_nhds hγ₂U)
  constructor
  · intro hmb
    obtain ⟨hi, hlm⟩ := (constraint_I_of_errPainleve hγ₁ ha hΦγ₁ (hsol.first_ne_zero hγ₁U)
      (hsol.first_eq hγ₁U)).mp (fun t ht ↦ hmb.first_flux_eq ht)
    obtain ⟨_, hmm⟩ := (constraint_II_of_errPainleve hγ₂ ha hΨγ₂ (hsol.second_ne_zero hγ₂U)
      (hsol.second_eq hγ₂U)).mp (fun t ht ↦ hmb.second_flux_eq ht)
    obtain ⟨hj, hpm⟩ := constraint_III_exponent_of_ne_zero hγ₁ (hsol.first_ne_zero hγ₁U) ha
      (fun t ht ↦ hmb.first_value_eq ht)
    obtain ⟨hl, hrm⟩ := constraint_IV_exponent_of_ne_zero hγ₂ (hsol.second_ne_zero hγ₂U) ha
      (fun t ht ↦ hmb.second_value_eq ht)
    exact ⟨hi, hj, hl, hlm, hmm, hpm, hrm⟩
  · rintro ⟨rfl, rfl, rfl, hlm, hmm, hpm, hrm⟩
    exact (satisfiesMovingBoundaryProblem_matched_iff hU hγ hγ₁ hγ₂ ha hΦ3 hΨ3 hST hsol).mpr
      ⟨hlm, hmm, hpm, hrm⟩

/-- Non-vacuous benchmark witness: for every `a ≥ 0`, there exist smooth couplings `S, T` and
similarity profiles `Φ(ξ) = ξ^2`, `Ψ(ξ) = ξ^3` solving the moving boundary problem on
`Σ₁(t) = (t + a)^(1/3)`, `Σ₂(t) = 2 (t + a)^(1/3)` with `α = 1`, `λ = 1`, `i = j = l = -1`,
`L_m = P_m = 1`, and `M_m = R_m = 16`. -/
theorem exists_satisfiesMovingBoundaryProblem {a : ℝ} (ha : 0 ≤ a) :
    ∃ (S T : ℝ → ℝ) (u v : ℝ → ℝ → ℝ),
      SatisfiesMovingBoundaryProblem 1 1 a 1 2 (-1) (-1) (-1) 1 16 1 16 S T u v := by
  let Φ : ℝ → ℝ := fun ξ ↦ ξ ^ 2
  let Ψ : ℝ → ℝ := fun ξ ↦ ξ ^ 3
  let S : ℝ → ℝ := fun w ↦ -(w ^ 7 * (2 - (1 / 3 : ℝ) * w ^ 3 + w ^ 6 + w ^ 8))
  let T : ℝ → ℝ := fun z ↦ -(z⁻¹ ^ 8 * (6 * z⁻¹ - (1 / 3 : ℝ) * z⁻¹ ^ 4 + z⁻¹ ^ 7 + z⁻¹ ^ 9))
  have hΦ_smooth : ContDiff ℝ 3 Φ := by fun_prop
  have hΨ_smooth : ContDiff ℝ 3 Ψ := by fun_prop
  have hS_smooth : ContDiff ℝ 3 S := by fun_prop
  have hne : ∀ ξ ∈ Ioi (0 : ℝ), Φ ξ ≠ 0 ∧ Ψ ξ ≠ 0 := fun ξ hξ ↦
    ⟨pow_ne_zero 2 hξ.ne', pow_ne_zero 3 hξ.ne'⟩
  have hiterΦ2 : ∀ ξ : ℝ, iteratedDeriv 2 Φ ξ = 2 := fun ξ ↦ by
    change iteratedDeriv 2 (fun ζ : ℝ ↦ ζ ^ 2) ξ = 2
    rw [iteratedDeriv_pow]
    norm_num
  have hiterΨ2 : ∀ ξ : ℝ, iteratedDeriv 2 Ψ ξ = 6 * ξ := fun ξ ↦ by
    change iteratedDeriv 2 (fun ζ : ℝ ↦ ζ ^ 3) ξ = 6 * ξ
    rw [iteratedDeriv_pow]
    norm_num
  have hsol : IsERRPainleveIISolutionOn 1 1 0 0 S T Φ Ψ (Ioi 0) := by
    refine ⟨isOpen_Ioi, hΦ_smooth.contDiffOn.of_le (by norm_num),
      hΨ_smooth.contDiffOn.of_le (by norm_num), hne, fun ξ hξ ↦ ?_⟩
    have hξ0 : ξ ≠ 0 := hξ.ne'
    have hratio1 : Ψ ξ / Φ ξ = ξ := by dsimp [Φ, Ψ]; field_simp [hξ0]
    have hratio2 : Φ ξ / Ψ ξ = ξ⁻¹ := by dsimp [Φ, Ψ]; field_simp [hξ0]
    constructor
    · simp only [errPainleveFirstLHS_apply, coupledFluxFirst_apply, hiterΦ2, hratio1]
      dsimp [Φ, Ψ, S]; field_simp [hξ0]; ring
    · simp only [errPainleveSecondLHS_apply, coupledFluxSecond_apply, hiterΨ2, hratio2]
      dsimp [Φ, Ψ, T]; rw [inv_inv]; field_simp [hξ0]; ring
  have hST : ∀ ξ ∈ Ioi (0 : ℝ),
      DifferentiableAt ℝ S (Ψ ξ / Φ ξ) ∧ DifferentiableAt ℝ T (Φ ξ / Ψ ξ) := by
    intro ξ hξ
    have hratio_ne : Φ ξ / Ψ ξ ≠ 0 := div_ne_zero (hne ξ hξ).1 (hne ξ hξ).2
    refine ⟨(hS_smooth.differentiable (by simp)) _, ?_⟩
    change DifferentiableAt ℝ
      (fun z : ℝ ↦ -(z⁻¹ ^ 8 * (6 * z⁻¹ - (1 / 3 : ℝ) * z⁻¹ ^ 4 + z⁻¹ ^ 7 + z⁻¹ ^ 9)))
      (Φ ξ / Ψ ξ)
    have hinv : DifferentiableAt ℝ Inv.inv (Φ ξ / Ψ ξ) := differentiableAt_inv hratio_ne
    fun_prop (disch := exact hratio_ne)
  have hU : Icc (1 : ℝ) 2 ⊆ Ioi (0 : ℝ) := fun ξ hξ ↦ lt_of_lt_of_le one_pos hξ.1
  have hta : ∀ t > (0 : ℝ), 0 < t + a := fun t ht ↦ by linarith
  have hmb := satisfiesMovingBoundaryProblem_of_isERRPainleveIISolutionOn
    (α := 1) (lam := 1) (a := a) (γ₁ := 1) (γ₂ := 2)
    hU (by norm_num) one_ne_zero (by norm_num) hta
    hΦ_smooth.contDiffOn hΨ_smooth.contDiffOn hST hsol
  have hv1 : (1 : ℝ) * Φ 1 = 1 := by dsimp [Φ]; norm_num
  have hv2 : (2 : ℝ) * Ψ 2 = 16 := by dsimp [Ψ]; norm_num
  rw [hv1, hv2] at hmb
  exact ⟨S, T, _, _, hmb⟩

end Papers.arxiv_2605_26939
