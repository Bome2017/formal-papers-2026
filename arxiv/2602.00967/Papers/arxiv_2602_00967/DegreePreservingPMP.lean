module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Philipp J. di Dio, "Linear Operators T : R[x_1,...,x_n] -> R[x_1,...,x_n] and K-Positivity
Preserver: A Short Review", arXiv:2602.00967 (v1), https://arxiv.org/abs/2602.00967. Original
paper copyright (c) 2026 Philipp J. di Dio, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2602_00967.ExponentialGenerators
public import Papers.arxiv_2602_00967.PositivityPreservers

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Positive Maximum Principle and Frozen-Point Reduction for Degree-Preserving Generators

This module establishes the positive maximum principle characterization and the frozen-point
constant-coefficient reduction underlying the non-constant-coefficient generator characterization
in Section 6 of Philipp J. di Dio, *"Linear Operators $T : \mathbb{R}[x_1,\dots,x_n] \to
\mathbb{R}[x_1,\dots,x_n]$ and $K$-Positivity Preserver: A Short Review"* (`arXiv:2602.00967v1`),
proved over `EuclideanSpace ℝ (Fin n)` and `MvPolynomial (Fin n) ℝ` under standard Lean axioms:

1. **Polynomial Positive Maximum Principle (`IsPolyPositiveMaxPrinciple`)**:
   $(A g)(y) \ge 0$ whenever $g \in \mathrm{Pos}(\mathbb{R}^n)$ satisfies $g(y) = 0$, its
   invariance under shifting $A$ by any real multiple of the identity, and necessity for all
   exponential generators $A \in \mathfrak{g}$ generating $\mathbb{R}^n$-positivity-preserving
   semigroups $(e^{tA})_{t \ge 0}$.
2. **Zero-order constant stripping for degree-preserving operators**:
   if $A$ preserves `MvPolynomial.restrictTotalDegree (Fin n) ℝ d` for every $d \in \mathbb{N}$,
   then $A(1)$ and `canonicalCoeff A 0` equal the constant polynomial $C([x^0](A 1))$, and
   $e^{tA} = e^{t c} e^{t(A - c \mathbf{1})}$ for every $c, t \in \mathbb{R}$.
3. **Coercive resolvent sufficiency and PMP equivalence**:
   via coercive polynomial barriers $(1 + \lVert x \rVert_2^2)^M$, finite-dimensional degree-stage
   resolvents, and the LF-space resolvent limit, a degree-preserving operator $A$ generates an
   $\mathbb{R}^n$-positivity-preserving semigroup $(e^{tA})_{t \ge 0}$ if and only if $A$
   satisfies `IsPolyPositiveMaxPrinciple`.
4. **Frozen constant-coefficient reduction**:
   for $A = \sum_\alpha q_\alpha \partial^\alpha$ with $\deg q_\alpha \le \lvert\alpha\rvert$,
   $(e^{tA})_{t \ge 0}$ is $\mathbb{R}^n$-positivity preserving if and only if for every freeze
   point $y \in \mathbb{R}^n$ the zero-stripped constant-coefficient operator
   $A_y^\circ = \sum_{\alpha \neq 0} q_\alpha(y)\, \partial^\alpha$ generates an
   $\mathbb{R}^n$-positivity-preserving semigroup.

## Main declarations

All declarations live in `namespace Papers.arxiv_2602_00967`:

* `IsPolyPositiveMaxPrinciple`, `isPolyPositiveMaxPrinciple_iff`,
  `isPolyPositiveMaxPrinciple_sub_smul_one_iff`,
  `isPolyPositiveMaxPrinciple_of_forall_isPositivityPreserver_polyExpSemigroup`.
* `eq_C_apply_one_of_mapsTo_restrictTotalDegree`,
  `canonicalCoeff_zero_eq_C_of_mapsTo_restrictTotalDegree`,
  `exists_eq_C_canonicalCoeff_zero_of_mapsTo_restrictTotalDegree`,
  `polyExpSemigroup_eq_exp_smul_sub_smul_one`,
  `polyExpSemigroup_eq_exp_smul_sub_const`.
* `continuous_eval_mvPolynomialLF`, `evalLFCLM`,
  `forall_isPositivityPreserver_polyExpSemigroup_iff_isPolyPositiveMaxPrinciple`.
* `euclidTranslatePoly`, `multiPDeriv_euclidTranslatePoly`, `frozenZeroStripDiffOp`,
  `isPolyPositiveMaxPrinciple_diffSeriesOp_iff_forall_frozenZeroStripDiffOp`,
  `forall_isPositivityPreserver_polyExpSemigroup_iff_forall_frozen`,
  `forall_isPositivityPreserver_polyExpSemigroup_div_multiFactorial_iff_forall_frozen`.

## Source correspondence

Anchored to `2026-01-13-DDG-ConfProc.tex` (`arXiv:2602.00967v1`),
Section 6 (, lines 802–836, ).
-/

public section

noncomputable section

namespace Papers.arxiv_2602_00967

open Filter MvPolynomial Set Topology
open scoped BigOperators

/-! ### Finite-Dimensional Normed Coordinate Bridge for Invariant Subspaces -/

section FiniteInvariantBridge

private lemma stage_val_add {n d : ℕ} (s₁ s₂ : MvPolynomialLF.Stage n ℝ d) :
    (s₁ + s₂).val.1 = s₁.val.1 + s₂.val.1 := by
  have h := map_add (MvPolynomialLF.Stage.equivRestrictTotalDegree n ℝ d) s₁ s₂
  simp only [MvPolynomialLF.Stage.equivRestrictTotalDegree_apply] at h
  exact congrArg Subtype.val h

private lemma stage_val_sub {n d : ℕ} (s₁ s₂ : MvPolynomialLF.Stage n ℝ d) :
    (s₁ - s₂).val.1 = s₁.val.1 - s₂.val.1 := by
  have h := map_sub (MvPolynomialLF.Stage.equivRestrictTotalDegree n ℝ d) s₁ s₂
  simp only [MvPolynomialLF.Stage.equivRestrictTotalDegree_apply] at h
  exact congrArg Subtype.val h

private lemma stage_val_smul {n d : ℕ} (c : ℝ) (s : MvPolynomialLF.Stage n ℝ d) :
    (c • s).val.1 = c • s.val.1 := by
  have h := map_smul (MvPolynomialLF.Stage.equivRestrictTotalDegree n ℝ d) c s
  simp only [MvPolynomialLF.Stage.equivRestrictTotalDegree_apply] at h
  exact congrArg Subtype.val h

private lemma stage_equiv_symm_val {n d : ℕ}
    (v : MvPolynomial.restrictTotalDegree (Fin n) ℝ d) :
    ((MvPolynomialLF.Stage.equivRestrictTotalDegree n ℝ d).symm v).val = v := by
  rw [← MvPolynomialLF.Stage.equivRestrictTotalDegree_apply, LinearEquiv.apply_symm_apply]

private def finBasisEndAlgEquiv {n : ℕ} (V : Submodule ℝ (MvPolynomial (Fin n) ℝ))
    [Module.Finite ℝ V] :
    Module.End ℝ V ≃ₐ[ℝ]
      ((Fin (Module.finrank ℝ V) → ℝ) →L[ℝ] (Fin (Module.finrank ℝ V) → ℝ)) where
  toFun T := LinearMap.toContinuousLinearMap
    ((Module.finBasis ℝ V).equivFun.toLinearMap.comp
      (T.comp (Module.finBasis ℝ V).equivFun.symm.toLinearMap))
  invFun S := (Module.finBasis ℝ V).equivFun.symm.toLinearMap.comp
    (S.toLinearMap.comp (Module.finBasis ℝ V).equivFun.toLinearMap)
  left_inv T := LinearMap.ext fun v ↦ by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.coe_toContinuousLinearMap',
      LinearEquiv.symm_apply_apply, ContinuousLinearMap.coe_coe]
  right_inv S := ContinuousLinearMap.ext fun w ↦ by
    simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply, ContinuousLinearMap.coe_coe]
  map_mul' T₁ T₂ := ContinuousLinearMap.ext fun w ↦ by
    simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply, LinearEquiv.coe_coe,
      mul_apply_eq_comp, LinearEquiv.symm_apply_apply]
  map_add' T₁ T₂ := ContinuousLinearMap.ext fun w ↦ by
    simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearMap.add_apply, add_apply, map_add]
  commutes' r := ContinuousLinearMap.ext fun w ↦ by
    simp only [Algebra.algebraMap_eq_smul_one, LinearMap.coe_toContinuousLinearMap',
      LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.smul_apply, Module.End.one_eq_id,
      LinearMap.id_apply, smul_apply, one_apply_eq_self, map_smul, LinearEquiv.apply_symm_apply]

private lemma restrict_pow_val {n : ℕ} (A : Module.End ℝ (MvPolynomial (Fin n) ℝ))
    {V : Submodule ℝ (MvPolynomial (Fin n) ℝ)} (hAV : ∀ p ∈ V, A p ∈ V) (v : V) :
    ∀ k : ℕ, (((A.restrict hAV) ^ k) v : MvPolynomial (Fin n) ℝ) = (A ^ k) v.1
  | 0 => rfl
  | k + 1 => by
      rw [pow_succ', pow_succ']
      change A (((A.restrict hAV ^ k) v : V).1) = A ((A ^ k) v.1)
      rw [restrict_pow_val A hAV v k]

private lemma polyExp_eq_finBasis_exp {n : ℕ}
    (A : Module.End ℝ (MvPolynomial (Fin n) ℝ)) (hA : A ∈ polyExpGenSet n)
    (V : Submodule ℝ (MvPolynomial (Fin n) ℝ)) [Module.Finite ℝ V]
    (hAV : ∀ p ∈ V, A p ∈ V) (v : V) :
    polyExp A hA v.1 =
      (((Module.finBasis ℝ V).equivFun.symm
        (NormedSpace.exp (finBasisEndAlgEquiv V (A.restrict hAV))
          ((Module.finBasis ℝ V).equivFun v)) : V) : MvPolynomial (Fin n) ℝ) := by
  obtain ⟨D, hVD⟩ := exists_totalDegree_le_of_module_finite V
  have hV_le : V ≤ MvPolynomial.restrictTotalDegree (Fin n) ℝ D := fun q hq ↦
    (MvPolynomial.mem_restrictTotalDegree (Fin n) D q).mpr (hVD q hq)
  let toStage : (Fin (Module.finrank ℝ V) → ℝ) →L[ℝ] MvPolynomialLF.Stage n ℝ D :=
    LinearMap.toContinuousLinearMap
      ((MvPolynomialLF.Stage.equivRestrictTotalDegree n ℝ D).symm.toLinearMap.comp
        ((Submodule.inclusion hV_le).comp (Module.finBasis ℝ V).equivFun.symm.toLinearMap))
  let inclV : (Fin (Module.finrank ℝ V) → ℝ) →L[ℝ] MvPolynomialLF n ℝ :=
    (MvPolynomialLF.stageInclCLM n ℝ D).comp toStage
  have hinclV_apply : ∀ w : Fin (Module.finrank ℝ V) → ℝ,
      inclV w = MvPolynomialLF.ofMvPolynomial ((Module.finBasis ℝ V).equivFun.symm w).1 := by
    intro w
    change MvPolynomialLF.stageInclCLM n ℝ D (toStage w) = _
    rw [MvPolynomialLF.stageInclCLM_apply]
    have hval : (toStage w).val =
        Submodule.inclusion hV_le ((Module.finBasis ℝ V).equivFun.symm w) :=
      stage_equiv_symm_val _
    exact congrArg (fun u : MvPolynomial.restrictTotalDegree (Fin n) ℝ D ↦
      MvPolynomialLF.ofMvPolynomial u.1) hval
  let B := finBasisEndAlgEquiv V (A.restrict hAV)
  let wv := (Module.finBasis ℝ V).equivFun v
  let evalW : ((Fin (Module.finrank ℝ V) → ℝ) →L[ℝ] (Fin (Module.finrank ℝ V) → ℝ)) →L[ℝ]
      MvPolynomialLF n ℝ :=
    inclV.comp (ContinuousLinearMap.apply ℝ (Fin (Module.finrank ℝ V) → ℝ) wv)
  have hB_sum := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) B).map evalW evalW.continuous
  have hterm : (evalW ∘ fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹) • B ^ k) =
      fun k : ℕ ↦ MvPolynomialLF.ofMvPolynomial (((1 / (k.factorial : ℝ)) • (A ^ k) v.1)) := by
    funext k
    simp only [Function.comp_apply, evalW, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply, map_smul, hinclV_apply]
    have hBk : (Module.finBasis ℝ V).equivFun.symm ((B ^ k) wv) = ((A.restrict hAV) ^ k) v := by
      have h1 : B ^ k = finBasisEndAlgEquiv V ((A.restrict hAV) ^ k) := (map_pow _ _ _).symm
      rw [h1]
      simp only [finBasisEndAlgEquiv, AlgEquiv.coe_mk, Equiv.coe_fn_mk,
        LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply, LinearEquiv.coe_coe, wv,
        LinearEquiv.symm_apply_apply]
    rw [hBk, ← MvPolynomialLF.ofMvPolynomial_smul, one_div, restrict_pow_val]
  rw [hterm] at hB_sum
  have heq := (hasSum_polyExp A hA v.1).unique hB_sum
  simpa only [evalW, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    hinclV_apply, MvPolynomialLF.ofMvPolynomial_inj] using heq

end FiniteInvariantBridge

/-! ### Polynomial Positive Maximum Principle and Necessity -/

section PositiveMaxPrinciple

private lemma eval_smul_real {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) (c : ℝ)
    (p : MvPolynomial (Fin n) ℝ) :
    MvPolynomial.eval y (c • p) = c * MvPolynomial.eval y p := by
  rw [← MvPolynomial.C_mul', map_mul, MvPolynomial.eval_C]

/-- A linear operator $A : \mathbb{R}[x_1,\dots,x_n] \to \mathbb{R}[x_1,\dots,x_n]$ satisfies the
polynomial positive maximum principle if for every $y \in \mathbb{R}^n$ and every globally
nonnegative polynomial $g \in \mathrm{Pos}(\mathbb{R}^n)$ with $g(y) = 0$, one has
$(A g)(y) \ge 0$. -/
def IsPolyPositiveMaxPrinciple {n : ℕ}
    (A : Module.End ℝ (MvPolynomial (Fin n) ℝ)) : Prop :=
  ∀ (y : EuclideanSpace ℝ (Fin n)) (g : MvPolynomial (Fin n) ℝ),
    g ∈ euclidPosCone Set.univ → MvPolynomial.eval y g = 0 → 0 ≤ MvPolynomial.eval y (A g)

/-- Definitional expansion of `IsPolyPositiveMaxPrinciple`. -/
theorem isPolyPositiveMaxPrinciple_def {n : ℕ}
    (A : Module.End ℝ (MvPolynomial (Fin n) ℝ)) :
    IsPolyPositiveMaxPrinciple A =
      ∀ (y : EuclideanSpace ℝ (Fin n)) (g : MvPolynomial (Fin n) ℝ),
        g ∈ euclidPosCone Set.univ → MvPolynomial.eval y g = 0 →
          0 ≤ MvPolynomial.eval y (A g) := by rfl

@[simp, grind =]
theorem isPolyPositiveMaxPrinciple_iff {n : ℕ}
    {A : Module.End ℝ (MvPolynomial (Fin n) ℝ)} :
    IsPolyPositiveMaxPrinciple A ↔
      ∀ (y : EuclideanSpace ℝ (Fin n)) (g : MvPolynomial (Fin n) ℝ),
        g ∈ euclidPosCone Set.univ → MvPolynomial.eval y g = 0 →
          0 ≤ MvPolynomial.eval y (A g) := Iff.rfl

/-- `IsPolyPositiveMaxPrinciple` is preserved under nonnegative real scalar multiplication. -/
theorem IsPolyPositiveMaxPrinciple.smul {n : ℕ} {c : ℝ} (hc : 0 ≤ c)
    {A : Module.End ℝ (MvPolynomial (Fin n) ℝ)} (hA : IsPolyPositiveMaxPrinciple A) :
    IsPolyPositiveMaxPrinciple (c • A) := fun y g hg hyg ↦ by
  rw [LinearMap.smul_apply, eval_smul_real]
  exact mul_nonneg hc (hA y g hg hyg)

/-- Shifting an operator by any scalar multiple of the identity leaves
`IsPolyPositiveMaxPrinciple` unchanged, since $(c \mathbf{1} g)(y) = c\, g(y) = 0$ whenever
$g(y) = 0$. -/
theorem isPolyPositiveMaxPrinciple_sub_smul_one_iff {n : ℕ}
    (A : Module.End ℝ (MvPolynomial (Fin n) ℝ)) (c : ℝ) :
    IsPolyPositiveMaxPrinciple (A - c • 1) ↔ IsPolyPositiveMaxPrinciple A := by
  simp only [isPolyPositiveMaxPrinciple_iff]
  refine ⟨fun h y g hg hyg ↦ ?_, fun h y g hg hyg ↦ ?_⟩
  · have hsub := h y g hg hyg
    rwa [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_eq_id, LinearMap.id_apply,
      map_sub, eval_smul_real, hyg, mul_zero, sub_zero] at hsub
  · rw [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_eq_id, LinearMap.id_apply,
      map_sub, eval_smul_real, hyg, mul_zero, sub_zero]
    exact h y g hg hyg

private lemma norm_pow_clm_le' {W : Type*} [SeminormedAddCommGroup W] [NormedSpace ℝ W]
    (x : W →L[ℝ] W) : ∀ m : ℕ, ‖x ^ m‖ ≤ ‖x‖ ^ m
  | 0 => by
      rw [pow_zero, pow_zero, ContinuousLinearMap.one_def]
      exact ContinuousLinearMap.norm_id_le
  | m + 1 => by
      rw [pow_succ, pow_succ]
      exact (norm_mul_le (x ^ m) x).trans (mul_le_mul_of_nonneg_right (norm_pow_clm_le' x m)
        (norm_nonneg x))

private lemma norm_exp_sub_one_add_clm_le' {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W] {x : W →L[ℝ] W} (hx : ‖x‖ ≤ 1 / 2) :
    ‖NormedSpace.exp x - (1 + x)‖ ≤ 2 * ‖x‖ ^ 2 := by
  have htail := (hasSum_nat_add_iff' 2).mpr (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) x)
  have hinit : ∑ m ∈ Finset.range 2, ((m.factorial : ℝ)⁻¹) • x ^ m = 1 + x := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]; simp
  rw [hinit] at htail
  have hgeom : HasSum (fun j : ℕ ↦ ‖x‖ ^ 2 * ‖x‖ ^ j) (‖x‖ ^ 2 * (1 - ‖x‖)⁻¹) :=
    (hasSum_geometric_of_lt_one (norm_nonneg x) (by linarith)).mul_left (‖x‖ ^ 2)
  have hterm : ∀ j : ℕ, ‖(((j + 2).factorial : ℝ)⁻¹) • x ^ (j + 2)‖ ≤ ‖x‖ ^ 2 * ‖x‖ ^ j := by
    intro j
    have hfac1 : (1 : ℝ) ≤ ((j + 2).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (j + 2)
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
    calc (((j + 2).factorial : ℝ)⁻¹) * ‖x ^ (j + 2)‖
      _ ≤ 1 * ‖x‖ ^ (j + 2) := mul_le_mul (inv_le_one_of_one_le₀ hfac1)
          (norm_pow_clm_le' x (j + 2)) (norm_nonneg _) zero_le_one
      _ = ‖x‖ ^ 2 * ‖x‖ ^ j := by ring
  have hsumm_norm : Summable fun j : ℕ ↦ ‖(((j + 2).factorial : ℝ)⁻¹) • x ^ (j + 2)‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm hgeom.summable
  rw [← htail.tsum_eq]
  calc ‖∑' j : ℕ, (((j + 2).factorial : ℝ)⁻¹) • x ^ (j + 2)‖
    _ ≤ ∑' j : ℕ, ‖(((j + 2).factorial : ℝ)⁻¹) • x ^ (j + 2)‖ := norm_tsum_le_tsum_norm hsumm_norm
    _ ≤ ∑' j : ℕ, ‖x‖ ^ 2 * ‖x‖ ^ j := hsumm_norm.tsum_le_tsum hterm hgeom.summable
    _ = ‖x‖ ^ 2 * (1 - ‖x‖)⁻¹ := hgeom.tsum_eq
    _ ≤ ‖x‖ ^ 2 * 2 := mul_le_mul_of_nonneg_left
        ((inv_le_comm₀ (by linarith) (by norm_num)).mpr (by linarith)) (sq_nonneg _)
    _ = 2 * ‖x‖ ^ 2 := mul_comm _ _

/-- **Necessity of the Positive Maximum Principle**: if $A \in \mathfrak{g}$ generates an
$\mathbb{R}^n$-positivity-preserving semigroup $(e^{tA})_{t \ge 0}$, then $A$ satisfies
`IsPolyPositiveMaxPrinciple`. -/
theorem isPolyPositiveMaxPrinciple_of_forall_isPositivityPreserver_polyExpSemigroup {n : ℕ}
    {A : Module.End ℝ (MvPolynomial (Fin n) ℝ)} (hA : A ∈ polyExpGenSet n)
    (hpos : ∀ t : ℝ, 0 ≤ t → IsPositivityPreserver (polyExpSemigroup A hA t)) :
    IsPolyPositiveMaxPrinciple A := by
  intro y g hg hyg
  obtain ⟨V, hfin, hAV, hgV⟩ := exists_finite_invariant_submodule_mem A hA g
  have := hfin
  let eV := (Module.finBasis ℝ V).equivFun
  let B := finBasisEndAlgEquiv V (A.restrict hAV)
  let wg : Fin (Module.finrank ℝ V) → ℝ := eV ⟨g, hgV⟩
  let Ly : (Fin (Module.finrank ℝ V) → ℝ) →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun w := MvPolynomial.eval y (eV.symm w).1
        map_add' u v := by
          rw [map_add, Submodule.coe_add, map_add]
        map_smul' r u := by
          rw [RingHom.id_apply, map_smul, Submodule.coe_smul_of_tower, eval_smul_real,
            smul_eq_mul] }
  have hLy_apply : ∀ w : Fin (Module.finrank ℝ V) → ℝ,
      Ly w = MvPolynomial.eval y (eV.symm w).1 := fun _ ↦ rfl
  have hLy_wg : Ly wg = 0 := by
    rw [hLy_apply, LinearEquiv.symm_apply_apply]
    exact hyg
  have hLy_Bwg : Ly (B wg) = MvPolynomial.eval y (A g) := by
    rw [hLy_apply]
    have hBwg : eV.symm (B wg) = (A.restrict hAV) ⟨g, hgV⟩ := by
      simp [B, finBasisEndAlgEquiv, wg, eV]
    rw [hBwg]
    rfl
  have hbound : ∀ t : ℝ, 0 < t → t ≤ 1 / (2 * (‖B‖ + 1)) →
      -MvPolynomial.eval y (A g) ≤ t * (2 * ‖Ly‖ * ‖B‖ ^ 2 * ‖wg‖) := by
    intro t ht_pos ht_le
    have hinv_t : ∀ q ∈ V, (t • A) q ∈ V := fun q hq ↦ V.smul_mem t (hAV q hq)
    have hrestr_t : finBasisEndAlgEquiv V ((t • A).restrict hinv_t) = t • B := by
      have h1 : (t • A).restrict hinv_t = t • A.restrict hAV := by ext v; rfl
      rw [h1, map_smul]
    have hexp_nonneg : 0 ≤ Ly (NormedSpace.exp (t • B) wg) := by
      have hmem := (hpos t ht_pos.le).apply_mem hg
      have heq : polyExpSemigroup A hA t g = (eV.symm (NormedSpace.exp (t • B) wg)).1 := by
        rw [polyExpSemigroup_def, polyExp_eq_finBasis_exp (t • A) _ V hinv_t ⟨g, hgV⟩, hrestr_t]
      have hy_mem := mem_euclidPosCone_iff.mp hmem y (mem_univ y)
      rwa [heq, ← hLy_apply] at hy_mem
    let Rt := NormedSpace.exp (t • B) - (1 + t • B)
    have hdecomp : Ly (NormedSpace.exp (t • B) wg) =
        t * MvPolynomial.eval y (A g) + Ly (Rt wg) := by
      have hw : NormedSpace.exp (t • B) wg = wg + t • B wg + Rt wg := by
        simp only [Rt, sub_apply, add_apply, one_apply_eq_self, smul_apply]
        abel
      rw [hw, map_add, map_add, map_smul, hLy_wg, zero_add, hLy_Bwg, smul_eq_mul]
    have htB_half : ‖t • B‖ ≤ 1 / 2 := by
      rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
      have hB1 : 0 < 2 * (‖B‖ + 1) := by positivity
      calc t * ‖B‖ ≤ (1 / (2 * (‖B‖ + 1))) * ‖B‖ :=
          mul_le_mul_of_nonneg_right ht_le (norm_nonneg B)
        _ ≤ 1 / 2 := by
          rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ hB1 (by norm_num)]
          linarith [norm_nonneg B]
    have hRt_norm : ‖Rt‖ ≤ 2 * t ^ 2 * ‖B‖ ^ 2 := by
      calc ‖Rt‖ ≤ 2 * ‖t • B‖ ^ 2 := norm_exp_sub_one_add_clm_le' htB_half
        _ = 2 * t ^ 2 * ‖B‖ ^ 2 := by
          rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
          ring
    have hLy_Rt : Ly (Rt wg) ≤ ‖Ly‖ * (2 * t ^ 2 * ‖B‖ ^ 2) * ‖wg‖ := by
      calc Ly (Rt wg) ≤ ‖Ly (Rt wg)‖ := le_abs_self _
        _ ≤ ‖Ly‖ * ‖Rt wg‖ := Ly.le_opNorm (Rt wg)
        _ ≤ ‖Ly‖ * (‖Rt‖ * ‖wg‖) :=
          mul_le_mul_of_nonneg_left (Rt.le_opNorm wg) (norm_nonneg Ly)
        _ ≤ ‖Ly‖ * ((2 * t ^ 2 * ‖B‖ ^ 2) * ‖wg‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hRt_norm (norm_nonneg wg)) (norm_nonneg Ly)
        _ = ‖Ly‖ * (2 * t ^ 2 * ‖B‖ ^ 2) * ‖wg‖ := by ring
    have hineq : -(t * MvPolynomial.eval y (A g)) ≤
        t * (t * (2 * ‖Ly‖ * ‖B‖ ^ 2 * ‖wg‖)) := by
      have h1 : -(t * MvPolynomial.eval y (A g)) ≤ Ly (Rt wg) := by
        linarith [hexp_nonneg, hdecomp]
      calc -(t * MvPolynomial.eval y (A g)) ≤ Ly (Rt wg) := h1
        _ ≤ ‖Ly‖ * (2 * t ^ 2 * ‖B‖ ^ 2) * ‖wg‖ := hLy_Rt
        _ = t * (t * (2 * ‖Ly‖ * ‖B‖ ^ 2 * ‖wg‖)) := by ring
    have hineq' : t * (-MvPolynomial.eval y (A g)) ≤
        t * (t * (2 * ‖Ly‖ * ‖B‖ ^ 2 * ‖wg‖)) := by linarith
    exact le_of_mul_le_mul_left hineq' ht_pos
  by_contra! hneg
  let δ : ℝ := -MvPolynomial.eval y (A g)
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let K : ℝ := 2 * ‖Ly‖ * ‖B‖ ^ 2 * ‖wg‖ + 1
  have hK : 0 < K := by positivity
  let t₀ : ℝ := min (1 / (2 * (‖B‖ + 1))) (δ / (2 * K))
  have ht₀_pos : 0 < t₀ := lt_min (by positivity) (div_pos hδ (by positivity))
  have ht₀_le1 : t₀ ≤ 1 / (2 * (‖B‖ + 1)) := min_le_left _ _
  have ht₀_le2 : t₀ ≤ δ / (2 * K) := min_le_right _ _
  have h1 := hbound t₀ ht₀_pos ht₀_le1
  have h2 : t₀ * (2 * ‖Ly‖ * ‖B‖ ^ 2 * ‖wg‖) ≤ δ / 2 := by
    calc t₀ * (2 * ‖Ly‖ * ‖B‖ ^ 2 * ‖wg‖)
      _ ≤ t₀ * K := mul_le_mul_of_nonneg_left (by dsimp [K]; linarith) ht₀_pos.le
      _ ≤ (δ / (2 * K)) * K := mul_le_mul_of_nonneg_right ht₀_le2 hK.le
      _ = δ / 2 := by field_simp [hK.ne']
  linarith

end PositiveMaxPrinciple

/-! ### Zero-Order Constant Stripping for Degree-Preserving Operators -/

section ZeroOrderStripping

private lemma moduleFinite_restrictTotalDegree (n d : ℕ) :
    Module.Finite ℝ (MvPolynomial.restrictTotalDegree (Fin n) ℝ d) :=
  Module.Finite.equiv (MvPolynomialLF.Stage.equivRestrictTotalDegree n ℝ d)

/-- If $A$ preserves `MvPolynomial.restrictTotalDegree (Fin n) ℝ d` for all $d \in \mathbb{N}$,
then $A(1)$ has total degree $0$ and equals `MvPolynomial.C ((A 1).coeff 0)`. -/
theorem eq_C_apply_one_of_mapsTo_restrictTotalDegree {n : ℕ}
    {A : Module.End ℝ (MvPolynomial (Fin n) ℝ)}
    (hdeg : ∀ d : ℕ, ∀ p ∈ MvPolynomial.restrictTotalDegree (Fin n) ℝ d,
      A p ∈ MvPolynomial.restrictTotalDegree (Fin n) ℝ d) :
    A 1 = MvPolynomial.C ((A 1).coeff 0) := by
  have h1 : (1 : MvPolynomial (Fin n) ℝ) ∈ MvPolynomial.restrictTotalDegree (Fin n) ℝ 0 := by
    rw [MvPolynomial.mem_restrictTotalDegree, MvPolynomial.totalDegree_one]
  have hA1 : (A 1).totalDegree ≤ 0 :=
    (MvPolynomial.mem_restrictTotalDegree (Fin n) 0 (A 1)).mp (hdeg 0 1 h1)
  exact MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hA1)

/-- For any linear operator $A$, its $0$-th canonical differential coefficient
`canonicalCoeff A 0` is $A(1)$. -/
@[simp, grind =]
theorem canonicalCoeff_zero_eq_apply_one {n : ℕ}
    (A : MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ) :
    canonicalCoeff A 0 = A 1 := by
  have hIic : Finset.Iic (0 : Fin n →₀ ℕ) = {0} := by
    ext β; simp
  rw [canonicalCoeff_def, hIic, Finset.sum_singleton]
  simp [MvPolynomial.monomial_zero']

/-- If $A$ preserves `MvPolynomial.restrictTotalDegree (Fin n) ℝ d` for all $d \in \mathbb{N}$,
then `canonicalCoeff A 0 = MvPolynomial.C ((A 1).coeff 0)`. -/
theorem canonicalCoeff_zero_eq_C_of_mapsTo_restrictTotalDegree {n : ℕ}
    {A : Module.End ℝ (MvPolynomial (Fin n) ℝ)}
    (hdeg : ∀ d : ℕ, ∀ p ∈ MvPolynomial.restrictTotalDegree (Fin n) ℝ d,
      A p ∈ MvPolynomial.restrictTotalDegree (Fin n) ℝ d) :
    canonicalCoeff A 0 = MvPolynomial.C ((A 1).coeff 0) :=
  (canonicalCoeff_zero_eq_apply_one A).trans (eq_C_apply_one_of_mapsTo_restrictTotalDegree hdeg)

/-- Existential form: for any degree-preserving operator $A$, its $0$-th canonical coefficient is
a constant polynomial. -/
theorem exists_eq_C_canonicalCoeff_zero_of_mapsTo_restrictTotalDegree {n : ℕ}
    {A : Module.End ℝ (MvPolynomial (Fin n) ℝ)}
    (hdeg : ∀ d : ℕ, ∀ p ∈ MvPolynomial.restrictTotalDegree (Fin n) ℝ d,
      A p ∈ MvPolynomial.restrictTotalDegree (Fin n) ℝ d) :
    ∃ c₀ : ℝ, canonicalCoeff A 0 = MvPolynomial.C c₀ :=
  ⟨(A 1).coeff 0, canonicalCoeff_zero_eq_C_of_mapsTo_restrictTotalDegree hdeg⟩

/-- Subtracting any scalar multiple of the identity from a degree-preserving operator preserves
the degree-preservation property. -/
theorem mapsTo_restrictTotalDegree_sub_smul_one {n : ℕ}
    {A : Module.End ℝ (MvPolynomial (Fin n) ℝ)}
    (hdeg : ∀ d : ℕ, ∀ p ∈ MvPolynomial.restrictTotalDegree (Fin n) ℝ d,
      A p ∈ MvPolynomial.restrictTotalDegree (Fin n) ℝ d) (c : ℝ) :
    ∀ d : ℕ, ∀ p ∈ MvPolynomial.restrictTotalDegree (Fin n) ℝ d,
      (A - c • 1) p ∈ MvPolynomial.restrictTotalDegree (Fin n) ℝ d :=
  fun d p hp ↦ (MvPolynomial.restrictTotalDegree (Fin n) ℝ d).sub_mem (hdeg d p hp)
    ((MvPolynomial.restrictTotalDegree (Fin n) ℝ d).smul_mem c hp)

private lemma normedExp_smul_one_clm {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W] (s : ℝ) :
    NormedSpace.exp (s • (1 : W →L[ℝ] W)) = Real.exp s • (1 : W →L[ℝ] W) := by
  let φ : ℝ →L[ℝ] (W →L[ℝ] W) := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (1 : W →L[ℝ] W)
  have hreal : HasSum (fun m : ℕ ↦ ((m.factorial : ℝ)⁻¹) • s ^ m) (Real.exp s) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) s
  have hmap := hreal.map φ φ.continuous
  have hφ_apply : ∀ r : ℝ, φ r = r • (1 : W →L[ℝ] W) := fun r ↦ by
    simp [φ, ContinuousLinearMap.one_def]
  rw [hφ_apply] at hmap
  have hterm : (φ ∘ fun m : ℕ ↦ ((m.factorial : ℝ)⁻¹) • s ^ m) =
      fun m : ℕ ↦ ((m.factorial : ℝ)⁻¹) • (s • (1 : W →L[ℝ] W)) ^ m := by
    funext m
    simp only [Function.comp_apply, hφ_apply, smul_eq_mul, smul_pow, one_pow, smul_smul]
  rw [hterm] at hmap
  exact (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (s • (1 : W →L[ℝ] W))).unique hmap

/-- Scalar-shift exponential factorization for degree-preserving operators:
$e^{tA} = e^{tc} e^{t(A - c \mathbf{1})}$ for all $c, t \in \mathbb{R}$. -/
theorem polyExpSemigroup_eq_exp_smul_sub_smul_one {n : ℕ}
    {A : Module.End ℝ (MvPolynomial (Fin n) ℝ)}
    (hdeg : ∀ d : ℕ, ∀ p ∈ MvPolynomial.restrictTotalDegree (Fin n) ℝ d,
      A p ∈ MvPolynomial.restrictTotalDegree (Fin n) ℝ d) (c t : ℝ) :
    polyExpSemigroup A (mem_polyExpGenSet_of_mapsTo_restrictTotalDegree hdeg) t =
      Real.exp (t * c) •
        polyExpSemigroup (A - c • 1)
          (mem_polyExpGenSet_of_mapsTo_restrictTotalDegree
            (mapsTo_restrictTotalDegree_sub_smul_one hdeg c)) t := by
  refine LinearMap.ext fun p ↦ ?_
  let D : ℕ := p.totalDegree
  let V : Submodule ℝ (MvPolynomial (Fin n) ℝ) := MvPolynomial.restrictTotalDegree (Fin n) ℝ D
  have hVfin : Module.Finite ℝ V := moduleFinite_restrictTotalDegree n D
  have hpV : p ∈ V := (MvPolynomial.mem_restrictTotalDegree (Fin n) D p).mpr le_rfl
  let A₀ : Module.End ℝ (MvPolynomial (Fin n) ℝ) := A - c • 1
  have hdeg₀ := mapsTo_restrictTotalDegree_sub_smul_one hdeg c
  have htA_V : ∀ q ∈ V, (t • A) q ∈ V := fun q hq ↦ V.smul_mem t (hdeg D q hq)
  have htA₀_V : ∀ q ∈ V, (t • A₀) q ∈ V := fun q hq ↦ V.smul_mem t (hdeg₀ D q hq)
  let B₀ := finBasisEndAlgEquiv V (A₀.restrict (hdeg₀ D))
  have hrestr_decomp : (t • A).restrict htA_V =
      t • A₀.restrict (hdeg₀ D) + (t * c) • (1 : Module.End ℝ V) := by
    refine LinearMap.ext fun v ↦ Subtype.ext ?_
    change (t • A) v.1 = t • (A - c • 1) v.1 + (t * c) • v.1
    simp only [LinearMap.smul_apply, LinearMap.sub_apply, Module.End.one_eq_id,
      LinearMap.id_apply, smul_sub, smul_smul, sub_add_cancel]
  have hB_decomp : finBasisEndAlgEquiv V ((t • A).restrict htA_V) =
      t • B₀ + (t * c) • 1 := by
    rw [hrestr_decomp, map_add, map_smul, map_smul, map_one]
  have hB₀_smul : finBasisEndAlgEquiv V ((t • A₀).restrict htA₀_V) = t • B₀ := by
    have h1 : (t • A₀).restrict htA₀_V = t • A₀.restrict (hdeg₀ D) :=
      LinearMap.ext fun _ ↦ rfl
    rw [h1, map_smul]
  have hcomm : Commute (t • B₀) ((t * c) • 1) :=
    Commute.smul_right (Commute.one_right (t • B₀)) (t * c)
  have hexp_add : NormedSpace.exp (t • B₀ + (t * c) • 1) =
      Real.exp (t * c) • NormedSpace.exp (t • B₀) := by
    have h1 : NormedSpace.exp (t • B₀ + (t * c) • 1) =
        NormedSpace.exp (t • B₀) * NormedSpace.exp ((t * c) • 1) := by
      refine NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ) hcomm ?_ ?_ <;>
        simp [NormedSpace.expSeries_radius_eq_top (𝕂 := ℝ)]
    rw [h1, normedExp_smul_one_clm, mul_smul_comm, mul_one]
  rw [LinearMap.smul_apply, polyExpSemigroup_def, polyExpSemigroup_def,
    polyExp_eq_finBasis_exp (t • A) _ V htA_V ⟨p, hpV⟩,
    polyExp_eq_finBasis_exp (t • A₀) _ V htA₀_V ⟨p, hpV⟩,
    hB_decomp, hB₀_smul, hexp_add, smul_apply, map_smul, Submodule.coe_smul_of_tower]

/-- Zero-order constant stripping factorization $e^{tA} = e^{t c_0} e^{t(A - c_0 \mathbf{1})}$
with $c_0 = [x^0](A 1)$. -/
theorem polyExpSemigroup_eq_exp_smul_sub_const {n : ℕ}
    {A : Module.End ℝ (MvPolynomial (Fin n) ℝ)}
    (hdeg : ∀ d : ℕ, ∀ p ∈ MvPolynomial.restrictTotalDegree (Fin n) ℝ d,
      A p ∈ MvPolynomial.restrictTotalDegree (Fin n) ℝ d) (t : ℝ) :
    polyExpSemigroup A (mem_polyExpGenSet_of_mapsTo_restrictTotalDegree hdeg) t =
      Real.exp (t * (A 1).coeff 0) •
        polyExpSemigroup (A - (A 1).coeff 0 • 1)
          (mem_polyExpGenSet_of_mapsTo_restrictTotalDegree
            (mapsTo_restrictTotalDegree_sub_smul_one hdeg ((A 1).coeff 0))) t :=
  polyExpSemigroup_eq_exp_smul_sub_smul_one hdeg ((A 1).coeff 0) t

/-- Positivity preservation of $e^{tA}$ is invariant under subtracting any real multiple of the
identity from a degree-preserving generator $A$. -/
theorem isPositivityPreserver_polyExpSemigroup_sub_smul_one_iff {n : ℕ}
    {A : Module.End ℝ (MvPolynomial (Fin n) ℝ)}
    (hdeg : ∀ d : ℕ, ∀ p ∈ MvPolynomial.restrictTotalDegree (Fin n) ℝ d,
      A p ∈ MvPolynomial.restrictTotalDegree (Fin n) ℝ d) (c t : ℝ) :
    IsPositivityPreserver
        (polyExpSemigroup (A - c • 1)
          (mem_polyExpGenSet_of_mapsTo_restrictTotalDegree
            (mapsTo_restrictTotalDegree_sub_smul_one hdeg c)) t) ↔
      IsPositivityPreserver
        (polyExpSemigroup A (mem_polyExpGenSet_of_mapsTo_restrictTotalDegree hdeg) t) := by
  have hfac := polyExpSemigroup_eq_exp_smul_sub_smul_one hdeg c t
  refine ⟨fun h₀ ↦ ?_, fun h ↦ ?_⟩
  · rw [hfac]
    exact h₀.smul (Real.exp_nonneg _)
  · have hinv : polyExpSemigroup (A - c • 1)
        (mem_polyExpGenSet_of_mapsTo_restrictTotalDegree
          (mapsTo_restrictTotalDegree_sub_smul_one hdeg c)) t =
        Real.exp (-(t * c)) •
          polyExpSemigroup A (mem_polyExpGenSet_of_mapsTo_restrictTotalDegree hdeg) t := by
      rw [hfac, smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]
    rw [hinv]
    exact h.smul (Real.exp_nonneg _)

end ZeroOrderStripping

/-! ### LF-Space Evaluation Continuity and Coercive Resolvent Sufficiency -/

section CoerciveResolventAndPMP

/-- Pointwise evaluation at $x \in \mathrm{EuclideanSpace}\;\mathbb{R}\;(\mathrm{Fin}\;n)$ as a
continuous linear functional on `MvPolynomialLF n ℝ`. -/
def evalLFCLM {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : MvPolynomialLF n ℝ →L[ℝ] ℝ := by
  let g : MvPolynomialLF n ℝ →ₗ[ℝ] ℝ :=
    { toFun p := MvPolynomial.eval x p.toMvPolynomial
      map_add' p q := by rw [MvPolynomialLF.toMvPolynomial_add, map_add]
      map_smul' r p := by
        rw [RingHom.id_apply, MvPolynomialLF.toMvPolynomial_smul, eval_smul_real, smul_eq_mul] }
  refine ⟨g, (MvPolynomialLF.continuous_linearMap_iff g).mpr fun d ↦ ?_⟩
  change Continuous (g.comp (MvPolynomialLF.stageInclLinearMap n ℝ d))
  exact LinearMap.continuous_of_finiteDimensional _

@[simp, grind =]
theorem evalLFCLM_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (p : MvPolynomialLF n ℝ) :
    evalLFCLM x p = MvPolynomial.eval x p.toMvPolynomial := by rfl

/-- Pointwise evaluation `p ↦ MvPolynomial.eval x p.toMvPolynomial` is continuous on the LF-space
`MvPolynomialLF n ℝ`. -/
theorem continuous_eval_mvPolynomialLF {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    Continuous (fun p : MvPolynomialLF n ℝ ↦ MvPolynomial.eval x p.toMvPolynomial) :=
  (evalLFCLM x).continuous

private lemma coord_sq_le_norm_sq {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (x i) ^ 2 ≤ ‖x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  calc (x i) ^ 2 = ‖x i‖ ^ 2 := by rw [Real.norm_eq_abs, sq_abs]
    _ ≤ ∑ j : Fin n, ‖x j‖ ^ 2 :=
      Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖x j‖) (Finset.mem_univ i)

private lemma exists_single_le_of_sum_pos {n : ℕ} {α : Fin n →₀ ℕ}
    (hpos : 0 < (α.sum fun _ k ↦ k)) :
    ∃ i : Fin n, Finsupp.single i 1 ≤ α := by
  have hne : α ≠ 0 := by
    intro h0
    subst h0
    simp at hpos
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hne
  have hi_ne : α i ≠ 0 := Finsupp.mem_support_iff.mp hi
  exact ⟨i, Finsupp.single_le_iff.mpr (Nat.pos_iff_ne_zero.mpr hi_ne)⟩

private lemma monomial_split_single {n : ℕ} {α : Fin n →₀ ℕ} {i : Fin n}
    (hle : Finsupp.single i 1 ≤ α) :
    MvPolynomial.monomial α (1 : ℝ) =
      MvPolynomial.monomial (α - Finsupp.single i 1) 1 * MvPolynomial.X i ∧
      ((α - Finsupp.single i 1).sum fun _ k ↦ k) + 1 = (α.sum fun _ k ↦ k) := by
  have hadd : α - Finsupp.single i 1 + Finsupp.single i 1 = α := tsub_add_cancel_of_le hle
  refine ⟨?_, ?_⟩
  · rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one, hadd]
  · calc ((α - Finsupp.single i 1).sum fun _ k ↦ k) + 1
      _ = ((α - Finsupp.single i 1).sum fun _ k ↦ k) +
          ((Finsupp.single i 1).sum fun _ k ↦ k) := by rw [Finsupp.sum_single_index rfl]
      _ = ((α - Finsupp.single i 1 + Finsupp.single i 1).sum fun _ k ↦ k) :=
          (Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)).symm
      _ = (α.sum fun _ k ↦ k) := by rw [hadd]

private lemma abs_eval_monomial_le_one_add_norm_sq_pow {n : ℕ} :
    ∀ (M : ℕ) {α : Fin n →₀ ℕ}, (α.sum fun _ k ↦ k) ≤ 2 * M →
      ∀ x : EuclideanSpace ℝ (Fin n),
        |MvPolynomial.eval x (MvPolynomial.monomial α 1)| ≤ (1 + ‖x‖ ^ 2) ^ M
  | 0, α, hα, x => by
      have hα0 : α = 0 := by
        ext i
        by_contra hne
        have hmem : i ∈ α.support := Finsupp.mem_support_iff.mpr hne
        have hle : α i ≤ 0 :=
          (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hmem).trans hα
        exact hne (Nat.eq_zero_of_le_zero hle)
      subst hα0
      simp [MvPolynomial.monomial_zero']
  | M + 1, α, hα, x => by
      have hone_le : (1 : ℝ) ≤ 1 + ‖x‖ ^ 2 := by linarith [sq_nonneg ‖x‖]
      by_cases hle : (α.sum fun _ k ↦ k) ≤ 2 * M
      · exact (abs_eval_monomial_le_one_add_norm_sq_pow M hle x).trans
          (pow_le_pow_right₀ hone_le (Nat.le_succ M))
      · push Not at hle
        have hpos : 0 < (α.sum fun _ k ↦ k) := by omega
        obtain ⟨i, hi⟩ := exists_single_le_of_sum_pos hpos
        obtain ⟨hmon1, hdeg1⟩ := monomial_split_single hi
        by_cases hle1 : ((α - Finsupp.single i 1).sum fun _ k ↦ k) ≤ 2 * M
        · have hxi : |x i| ≤ 1 + ‖x‖ ^ 2 := by
            have hsq := coord_sq_le_norm_sq x i
            nlinarith [sq_nonneg (1 - |x i|), sq_abs (x i)]
          rw [hmon1, map_mul, MvPolynomial.eval_X, abs_mul, pow_succ]
          exact mul_le_mul (abs_eval_monomial_le_one_add_norm_sq_pow M hle1 x) hxi
            (abs_nonneg _) (by positivity)
        · push Not at hle1
          have hpos1 : 0 < ((α - Finsupp.single i 1).sum fun _ k ↦ k) := by omega
          obtain ⟨j, hj⟩ := exists_single_le_of_sum_pos hpos1
          obtain ⟨hmon2, hdeg2⟩ := monomial_split_single hj
          have hβ : ((α - Finsupp.single i 1 - Finsupp.single j 1).sum fun _ k ↦ k) ≤ 2 * M := by
            omega
          have hxij : |x j| * |x i| ≤ 1 + ‖x‖ ^ 2 := by
            have hsqi := coord_sq_le_norm_sq x i
            have hsqj := coord_sq_le_norm_sq x j
            nlinarith [sq_nonneg (|x j| - |x i|), sq_abs (x j), sq_abs (x i)]
          rw [hmon1, hmon2, mul_assoc, map_mul, map_mul, MvPolynomial.eval_X,
            MvPolynomial.eval_X, abs_mul, abs_mul, pow_succ]
          exact mul_le_mul (abs_eval_monomial_le_one_add_norm_sq_pow M hβ x) hxij
            (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by positivity)

private lemma abs_eval_stage_le {n M : ℕ} (s : MvPolynomialLF.Stage n ℝ (2 * M))
    (x : EuclideanSpace ℝ (Fin n)) :
    |MvPolynomial.eval x s.val.1| ≤
      ((multiIndexIic n (2 * M)).card : ℝ) * ‖s‖ * (1 + ‖x‖ ^ 2) ^ M := by
  have hsub := MvPolynomialLF.support_subset_multiIndexIic_of_mem_restrictTotalDegree s.val.2
  have hsum : s.val.1 = ∑ α ∈ multiIndexIic n (2 * M),
      MvPolynomial.monomial α (s.val.1.coeff α) := by
    conv_lhs => rw [s.val.1.as_sum]
    exact Finset.sum_subset hsub fun α _ hα ↦ by
      rw [MvPolynomial.notMem_support_iff.mp hα, MvPolynomial.monomial_zero]
  have heval : MvPolynomial.eval x s.val.1 =
      ∑ α ∈ multiIndexIic n (2 * M),
        s.val.1.coeff α * MvPolynomial.eval x (MvPolynomial.monomial α 1) := by
    conv_lhs => rw [hsum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    have hmon : MvPolynomial.monomial α (s.val.1.coeff α) =
        s.val.1.coeff α • MvPolynomial.monomial α (1 : ℝ) := by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [hmon, eval_smul_real]
  rw [heval]
  calc |∑ α ∈ multiIndexIic n (2 * M),
        s.val.1.coeff α * MvPolynomial.eval x (MvPolynomial.monomial α 1)|
    _ ≤ ∑ α ∈ multiIndexIic n (2 * M),
        |s.val.1.coeff α * MvPolynomial.eval x (MvPolynomial.monomial α 1)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _α ∈ multiIndexIic n (2 * M), ‖s‖ * (1 + ‖x‖ ^ 2) ^ M := by
      refine Finset.sum_le_sum fun α hα ↦ ?_
      rw [abs_mul]
      have hcoeff : |s.val.1.coeff α| ≤ ‖s‖ := by
        rw [← Real.norm_eq_abs,
          ← MvPolynomialLF.Stage.coeffEquiv_apply s ⟨α, hα⟩,
          MvPolynomialLF.Stage.norm_eq_norm_coeffEquiv]
        exact norm_le_pi_norm (MvPolynomialLF.Stage.coeffEquiv n ℝ (2 * M) s) ⟨α, hα⟩
      have hmon_le := abs_eval_monomial_le_one_add_norm_sq_pow M (mem_multiIndexIic_iff.mp hα) x
      exact mul_le_mul hcoeff hmon_le (abs_nonneg _) (norm_nonneg s)
    _ = ((multiIndexIic n (2 * M)).card : ℝ) * ‖s‖ * (1 + ‖x‖ ^ 2) ^ M := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]

private def barrierPoly (n M : ℕ) : MvPolynomial (Fin n) ℝ :=
  (1 + ∑ i : Fin n, MvPolynomial.X i ^ 2) ^ M

private lemma eval_barrierPoly {n M : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    MvPolynomial.eval x (barrierPoly n M) = (1 + ‖x‖ ^ 2) ^ M := by
  simp only [barrierPoly, map_pow, map_add, map_one, map_sum, MvPolynomial.eval_X,
    EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]

private lemma totalDegree_barrierPoly_le (n M : ℕ) :
    (barrierPoly n M).totalDegree ≤ 2 * M := by
  have hquad : (1 + ∑ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) ℝ) ^ 2).totalDegree ≤
      2 := by
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · rw [MvPolynomial.totalDegree_one]; omega
    · refine MvPolynomial.totalDegree_finsetSum_le fun i _ ↦ ?_
      exact (MvPolynomial.totalDegree_pow (MvPolynomial.X i) 2).trans_eq
        (by rw [MvPolynomial.totalDegree_X])
  calc (barrierPoly n M).totalDegree
    _ ≤ M * (1 + ∑ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) ℝ) ^ 2).totalDegree :=
      MvPolynomial.totalDegree_pow _ M
    _ ≤ M * 2 := Nat.mul_le_mul_left M hquad
    _ = 2 * M := mul_comm M 2

private def stageDegreeEndAlgEquiv {n : ℕ} (d : ℕ) :
    Module.End ℝ (MvPolynomial.restrictTotalDegree (Fin n) ℝ d) ≃ₐ[ℝ]
      (MvPolynomialLF.Stage n ℝ d →L[ℝ] MvPolynomialLF.Stage n ℝ d) where
  toFun T := LinearMap.toContinuousLinearMap
    ((MvPolynomialLF.Stage.equivRestrictTotalDegree n ℝ d).symm.toLinearMap.comp
      (T.comp (MvPolynomialLF.Stage.equivRestrictTotalDegree n ℝ d).toLinearMap))
  invFun S := (MvPolynomialLF.Stage.equivRestrictTotalDegree n ℝ d).toLinearMap.comp
    (S.toLinearMap.comp (MvPolynomialLF.Stage.equivRestrictTotalDegree n ℝ d).symm.toLinearMap)
  left_inv T := LinearMap.ext fun v ↦ by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.coe_toContinuousLinearMap',
      LinearEquiv.apply_symm_apply, ContinuousLinearMap.coe_coe]
  right_inv S := ContinuousLinearMap.ext fun s ↦ by
    simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply, ContinuousLinearMap.coe_coe]
  map_mul' T₁ T₂ := ContinuousLinearMap.ext fun s ↦ by
    simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply, LinearEquiv.coe_coe,
      mul_apply_eq_comp, LinearEquiv.apply_symm_apply]
  map_add' T₁ T₂ := ContinuousLinearMap.ext fun s ↦ by
    simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearMap.add_apply, add_apply, map_add]
  commutes' r := ContinuousLinearMap.ext fun s ↦ by
    simp only [Algebra.algebraMap_eq_smul_one, LinearMap.coe_toContinuousLinearMap',
      LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.smul_apply, Module.End.one_eq_id,
      LinearMap.id_apply, smul_apply, one_apply_eq_self, map_smul, LinearEquiv.symm_apply_apply]

private lemma stageDegreeEndAlgEquiv_apply_val {n d : ℕ}
    (T : Module.End ℝ (MvPolynomial.restrictTotalDegree (Fin n) ℝ d))
    (s : MvPolynomialLF.Stage n ℝ d) :
    (stageDegreeEndAlgEquiv d T s).val = T s.val := by
  change ((MvPolynomialLF.Stage.equivRestrictTotalDegree n ℝ d).symm
    (T (MvPolynomialLF.Stage.equivRestrictTotalDegree n ℝ d s))).val = T s.val
  rw [MvPolynomialLF.Stage.equivRestrictTotalDegree_apply]
  exact stage_equiv_symm_val (T s.val)

private lemma resolvent_mem_euclidPosCone_of_small_step {n : ℕ}
    {A₀ : Module.End ℝ (MvPolynomial (Fin n) ℝ)}
    (hdeg₀ : ∀ d : ℕ, ∀ p ∈ MvPolynomial.restrictTotalDegree (Fin n) ℝ d,
      A₀ p ∈ MvPolynomial.restrictTotalDegree (Fin n) ℝ d)
    (hA₀_one : A₀ 1 = 0) (hpmp₀ : IsPolyPositiveMaxPrinciple A₀) (m : ℕ) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ →
      IsUnit (1 - τ • A₀.restrict (hdeg₀ (2 * m))) ∧
      ∀ v : MvPolynomial.restrictTotalDegree (Fin n) ℝ (2 * m),
        v.1 ∈ euclidPosCone Set.univ →
          ((Ring.inverse (1 - τ • A₀.restrict (hdeg₀ (2 * m))) v :
            MvPolynomial.restrictTotalDegree (Fin n) ℝ (2 * m)) : MvPolynomial (Fin n) ℝ) ∈
            euclidPosCone Set.univ := by
  let M : ℕ := m + 1
  let Bm := stageDegreeEndAlgEquiv (2 * m) (A₀.restrict (hdeg₀ (2 * m)))
  let BM := stageDegreeEndAlgEquiv (2 * M) (A₀.restrict (hdeg₀ (2 * M)))
  have hbar_mem : barrierPoly n M ∈ MvPolynomial.restrictTotalDegree (Fin n) ℝ (2 * M) :=
    (MvPolynomial.mem_restrictTotalDegree (Fin n) (2 * M) _).mpr (totalDegree_barrierPoly_le n M)
  let wbar : MvPolynomialLF.Stage n ℝ (2 * M) :=
    (MvPolynomialLF.Stage.equivRestrictTotalDegree n ℝ (2 * M)).symm ⟨barrierPoly n M, hbar_mem⟩
  have hwbar_val : wbar.val.1 = barrierPoly n M :=
    congrArg Subtype.val (stage_equiv_symm_val ⟨barrierPoly n M, hbar_mem⟩)
  let CM : ℝ := ((multiIndexIic n (2 * M)).card : ℝ)
  let Cm : ℝ := ((multiIndexIic n (2 * m)).card : ℝ)
  have hCM_nonneg : 0 ≤ CM := Nat.cast_nonneg _
  have hBm_nonneg : 0 ≤ ‖Bm‖ := norm_nonneg Bm
  have hBM_nonneg : 0 ≤ ‖BM‖ := norm_nonneg BM
  have hBMw_nonneg : 0 ≤ ‖BM wbar‖ := norm_nonneg (BM wbar)
  have hCM_BMw_nonneg : 0 ≤ CM * ‖BM wbar‖ := mul_nonneg hCM_nonneg hBMw_nonneg
  let denom : ℝ := 2 * ‖Bm‖ + 2 * ‖BM‖ + 4 * (CM * ‖BM wbar‖) + 1
  have hdenom_pos : 0 < denom := by
    change 0 < 2 * ‖Bm‖ + 2 * ‖BM‖ + 4 * (CM * ‖BM wbar‖) + 1
    linarith
  let τ₀ : ℝ := 1 / denom
  refine ⟨τ₀, div_pos one_pos hdenom_pos, fun τ hτ_pos hτ_le ↦ ?_⟩
  have hτ_denom : τ * denom ≤ 1 := (le_div_iff₀ hdenom_pos).mp hτ_le
  have hτBm_half : ‖τ • Bm‖ ≤ 1 / 2 := by
    rw [norm_smul, Real.norm_of_nonneg hτ_pos.le]
    have hle : 2 * ‖Bm‖ ≤ denom := by
      change 2 * ‖Bm‖ ≤ 2 * ‖Bm‖ + 2 * ‖BM‖ + 4 * (CM * ‖BM wbar‖) + 1
      linarith
    have hmul := mul_le_mul_of_nonneg_left hle hτ_pos.le
    linarith
  have hτBM_half : ‖τ • BM‖ ≤ 1 / 2 := by
    rw [norm_smul, Real.norm_of_nonneg hτ_pos.le]
    have hle : 2 * ‖BM‖ ≤ denom := by
      change 2 * ‖BM‖ ≤ 2 * ‖Bm‖ + 2 * ‖BM‖ + 4 * (CM * ‖BM wbar‖) + 1
      linarith
    have hmul := mul_le_mul_of_nonneg_left hle hτ_pos.le
    linarith
  let um : (MvPolynomialLF.Stage n ℝ (2 * m) →L[ℝ] MvPolynomialLF.Stage n ℝ (2 * m))ˣ :=
    Units.oneSub (τ • Bm) (lt_of_le_of_lt hτBm_half (by norm_num))
  let uM : (MvPolynomialLF.Stage n ℝ (2 * M) →L[ℝ] MvPolynomialLF.Stage n ℝ (2 * M))ˣ :=
    Units.oneSub (τ • BM) (lt_of_le_of_lt hτBM_half (by norm_num))
  let Um : MvPolynomialLF.Stage n ℝ (2 * m) →L[ℝ] MvPolynomialLF.Stage n ℝ (2 * m) := ↑(um⁻¹)
  let UM : MvPolynomialLF.Stage n ℝ (2 * M) →L[ℝ] MvPolynomialLF.Stage n ℝ (2 * M) := ↑(uM⁻¹)
  let Φm := stageDegreeEndAlgEquiv (n := n) (2 * m)
  have hΦm_sub : Φm (1 - τ • A₀.restrict (hdeg₀ (2 * m))) = (um : _ →L[ℝ] _) := by
    change Φm (1 - τ • A₀.restrict (hdeg₀ (2 * m))) = 1 - τ • Bm
    rw [map_sub, map_one, map_smul]
  let uVm := Units.map Φm.symm.toRingHom.toMonoidHom um
  have huVm_coe : (uVm : Module.End ℝ _) = 1 - τ • A₀.restrict (hdeg₀ (2 * m)) := by
    change Φm.symm (um : _ →L[ℝ] _) = _
    rw [← hΦm_sub, AlgEquiv.symm_apply_apply]
  refine ⟨⟨uVm, huVm_coe⟩, fun v hv_pos ↦ ?_⟩
  let wv : MvPolynomialLF.Stage n ℝ (2 * m) :=
    (MvPolynomialLF.Stage.equivRestrictTotalDegree n ℝ (2 * m)).symm v
  have hwv_val : wv.val.1 = v.1 := congrArg Subtype.val (stage_equiv_symm_val v)
  have hinv_apply :
      ((Ring.inverse (1 - τ • A₀.restrict (hdeg₀ (2 * m))) v : _) : MvPolynomial (Fin n) ℝ) =
        (Um wv).val.1 := by
    rw [← huVm_coe, Ring.inverse_unit]
    change (MvPolynomialLF.Stage.equivRestrictTotalDegree n ℝ (2 * m) (Um wv)).1 = (Um wv).val.1
    rw [MvPolynomialLF.Stage.equivRestrictTotalDegree_apply]
  rw [hinv_apply]
  -- Bound `‖UM‖ ≤ 2`
  have hUM_mul : UM * (1 - τ • BM) = 1 := Units.inv_mul uM
  have hUM_one_add : UM = 1 + UM * (τ • BM) := by
    have hsub : UM - UM * (τ • BM) = 1 := by simpa [mul_sub, mul_one] using hUM_mul
    calc UM = UM - UM * (τ • BM) + UM * (τ • BM) := (sub_add_cancel _ _).symm
      _ = 1 + UM * (τ • BM) := by rw [hsub]
  have hUM_two : ‖UM‖ ≤ 2 := by
    have h1_le : ‖(1 : MvPolynomialLF.Stage n ℝ (2 * M) →L[ℝ]
        MvPolynomialLF.Stage n ℝ (2 * M))‖ ≤ 1 := by
      rw [ContinuousLinearMap.one_def]; exact ContinuousLinearMap.norm_id_le
    have hstep : ‖UM‖ ≤ 1 + ‖UM‖ * ‖τ • BM‖ := by
      calc ‖UM‖ = ‖1 + UM * (τ • BM)‖ := by rw [← hUM_one_add]
        _ ≤ ‖(1 : MvPolynomialLF.Stage n ℝ (2 * M) →L[ℝ] _)‖ +
            ‖UM * (τ • BM)‖ := norm_add_le _ _
        _ ≤ 1 + ‖UM‖ * ‖τ • BM‖ := add_le_add h1_le (norm_mul_le _ _)
    have hhalf : ‖UM‖ * ‖τ • BM‖ ≤ ‖UM‖ * (1 / 2) :=
      mul_le_mul_of_nonneg_left hτBM_half (norm_nonneg UM)
    linarith
  let qp : MvPolynomial (Fin n) ℝ := (Um wv).val.1
  let qbar : MvPolynomial (Fin n) ℝ := (UM wbar).val.1
  -- Resolvent identities `qp - τ • A₀ qp = v.1` and `qbar - τ • A₀ qbar = barrierPoly n M`
  have hqp_eq : qp - τ • A₀ qp = v.1 := by
    have hum_mul : (1 - τ • Bm) * Um = 1 := Units.mul_inv um
    have hm_stage : Um wv - τ • Bm (Um wv) = wv := by
      simpa only [mul_apply_eq_comp, Function.comp_apply, sub_apply, one_apply_eq_self,
        smul_apply] using DFunLike.congr_fun hum_mul wv
    have hval := congrArg (fun s : MvPolynomialLF.Stage n ℝ (2 * m) ↦ s.val.1) hm_stage
    rw [stage_val_sub, stage_val_smul, hwv_val] at hval
    have hBm_val : (Bm (Um wv)).val.1 = A₀ qp := by
      rw [stageDegreeEndAlgEquiv_apply_val]; rfl
    rwa [hBm_val] at hval
  have hqbar_eq : qbar - τ • A₀ qbar = barrierPoly n M := by
    have huM_mul : (1 - τ • BM) * UM = 1 := Units.mul_inv uM
    have hM_stage : UM wbar - τ • BM (UM wbar) = wbar := by
      simpa only [mul_apply_eq_comp, Function.comp_apply, sub_apply, one_apply_eq_self,
        smul_apply] using DFunLike.congr_fun huM_mul wbar
    have hval := congrArg (fun s : MvPolynomialLF.Stage n ℝ (2 * M) ↦ s.val.1) hM_stage
    rw [stage_val_sub, stage_val_smul, hwbar_val] at hval
    have hBM_val : (BM (UM wbar)).val.1 = A₀ qbar := by
      rw [stageDegreeEndAlgEquiv_apply_val]; rfl
    rwa [hBM_val] at hval
  -- Lower bound `eval x qbar ≥ (1 / 2) * (1 + ‖x‖ ^ 2) ^ M`
  have hqbar_lower : ∀ x : EuclideanSpace ℝ (Fin n),
      (1 / 2 : ℝ) * (1 + ‖x‖ ^ 2) ^ M ≤ MvPolynomial.eval x qbar := by
    intro x
    have hwbar_decomp : UM wbar = wbar + τ • UM (BM wbar) := by
      have h := DFunLike.congr_fun hUM_one_add wbar
      simpa [add_apply, ContinuousLinearMap.one_def, map_smul] using h
    have hpoly_decomp : qbar = barrierPoly n M + τ • (UM (BM wbar)).val.1 := by
      have hval := congrArg (fun s : MvPolynomialLF.Stage n ℝ (2 * M) ↦ s.val.1) hwbar_decomp
      rwa [stage_val_add, stage_val_smul, hwbar_val] at hval
    have hrem_abs : |τ * MvPolynomial.eval x (UM (BM wbar)).val.1| ≤
        (1 / 2 : ℝ) * (1 + ‖x‖ ^ 2) ^ M := by
      rw [abs_mul, abs_of_pos hτ_pos]
      have hst := abs_eval_stage_le (UM (BM wbar)) x
      have hnorm_rem : ‖UM (BM wbar)‖ ≤ 2 * ‖BM wbar‖ :=
        (UM.le_opNorm (BM wbar)).trans (mul_le_mul_of_nonneg_right hUM_two hBMw_nonneg)
      have hτ_coeff : τ * (CM * (2 * ‖BM wbar‖)) ≤ 1 / 2 := by
        have hle : 4 * (CM * ‖BM wbar‖) ≤ denom := by
          change 4 * (CM * ‖BM wbar‖) ≤ 2 * ‖Bm‖ + 2 * ‖BM‖ + 4 * (CM * ‖BM wbar‖) + 1
          linarith
        have hmul := mul_le_mul_of_nonneg_left hle hτ_pos.le
        have heq : τ * (4 * (CM * ‖BM wbar‖)) = 2 * (τ * (CM * (2 * ‖BM wbar‖))) := by ring
        linarith
      calc τ * |MvPolynomial.eval x (UM (BM wbar)).val.1|
        _ ≤ τ * (CM * ‖UM (BM wbar)‖ * (1 + ‖x‖ ^ 2) ^ M) :=
          mul_le_mul_of_nonneg_left hst hτ_pos.le
        _ ≤ τ * (CM * (2 * ‖BM wbar‖) * (1 + ‖x‖ ^ 2) ^ M) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hnorm_rem hCM_nonneg) (by positivity))
            hτ_pos.le
        _ = (τ * (CM * (2 * ‖BM wbar‖))) * (1 + ‖x‖ ^ 2) ^ M := by ring
        _ ≤ (1 / 2 : ℝ) * (1 + ‖x‖ ^ 2) ^ M :=
          mul_le_mul_of_nonneg_right hτ_coeff (by positivity)
    have heval_qbar : MvPolynomial.eval x qbar =
        (1 + ‖x‖ ^ 2) ^ M + τ * MvPolynomial.eval x (UM (BM wbar)).val.1 := by
      rw [hpoly_decomp, map_add, eval_barrierPoly, eval_smul_real]
    linarith [neg_abs_le (τ * MvPolynomial.eval x (UM (BM wbar)).val.1)]
  -- Upper bound `|eval x qp| ≤ Kp * (1 + ‖x‖ ^ 2) ^ m`
  let Kp : ℝ := Cm * ‖Um wv‖
  have hKp_nonneg : 0 ≤ Kp := mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)
  have hqp_abs : ∀ x : EuclideanSpace ℝ (Fin n),
      |MvPolynomial.eval x qp| ≤ Kp * (1 + ‖x‖ ^ 2) ^ m := fun x ↦ abs_eval_stage_le (Um wv) x
  have hA₀_C : ∀ r : ℝ, A₀ (MvPolynomial.C r) = 0 := fun r ↦ by
    have hCr : MvPolynomial.C r = r • (1 : MvPolynomial (Fin n) ℝ) := by
      rw [← MvPolynomial.C_mul', mul_one]
    rw [hCr, map_smul, hA₀_one, smul_zero]
  rw [mem_euclidPosCone_iff]
  intro x _
  have hpert : ∀ ε : ℝ, 0 < ε → 0 ≤ MvPolynomial.eval x qp + ε * MvPolynomial.eval x qbar := by
    intro ε hε
    let qε : MvPolynomial (Fin n) ℝ := qp + ε • qbar
    have hqε_eval_eq : ∀ y : EuclideanSpace ℝ (Fin n),
        MvPolynomial.eval y qε = MvPolynomial.eval y qp + ε * MvPolynomial.eval y qbar :=
      fun y ↦ by dsimp only [qε]; rw [map_add, eval_smul_real]
    let R : ℝ := max 1 ((2 / ε) * (|MvPolynomial.eval 0 qε| + Kp + 1))
    have hR1 : 1 ≤ R := le_max_left _ _
    have hR_bound : (2 / ε) * (|MvPolynomial.eval 0 qε| + Kp + 1) ≤ R := le_max_right _ _
    have h0_mem : (0 : EuclideanSpace ℝ (Fin n)) ∈ Metric.closedBall 0 R :=
      Metric.mem_closedBall_self (by linarith)
    obtain ⟨z₀, _, hz₀_min⟩ :=
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R).exists_isMinOn ⟨0, h0_mem⟩
        (continuous_eval_euclideanSpace qε).continuousOn
    have hz₀_le_0 : MvPolynomial.eval z₀ qε ≤ MvPolynomial.eval 0 qε := hz₀_min h0_mem
    have hz₀_global : ∀ z : EuclideanSpace ℝ (Fin n),
        MvPolynomial.eval z₀ qε ≤ MvPolynomial.eval z qε := by
      intro z
      by_cases hz : z ∈ Metric.closedBall 0 R
      · exact hz₀_min hz
      · have hnorm_gt : R < ‖z‖ := by
          rw [Metric.mem_closedBall, dist_zero_right] at hz
          linarith
        have hz1 : 1 ≤ ‖z‖ := hR1.trans hnorm_gt.le
        have hz_le_sq : ‖z‖ ≤ ‖z‖ ^ 2 := by
          calc ‖z‖ = ‖z‖ * 1 := (mul_one _).symm
            _ ≤ ‖z‖ * ‖z‖ := mul_le_mul_of_nonneg_left hz1 (norm_nonneg z)
            _ = ‖z‖ ^ 2 := (sq ‖z‖).symm
        have hnorm_sq : R < 1 + ‖z‖ ^ 2 := by linarith
        have hεR : |MvPolynomial.eval 0 qε| + Kp + 1 ≤ (ε / 2) * (1 + ‖z‖ ^ 2) := by
          have hmul : (ε / 2) * ((2 / ε) * (|MvPolynomial.eval 0 qε| + Kp + 1)) ≤
              (ε / 2) * R := mul_le_mul_of_nonneg_left hR_bound (by positivity)
          have hcancel : (ε / 2) * ((2 / ε) * (|MvPolynomial.eval 0 qε| + Kp + 1)) =
              |MvPolynomial.eval 0 qε| + Kp + 1 := by field_simp [hε.ne']
          have hlt : (ε / 2) * R < (ε / 2) * (1 + ‖z‖ ^ 2) :=
            mul_lt_mul_of_pos_left hnorm_sq (by positivity)
          linarith
        have hpow_ge_one : (1 : ℝ) ≤ (1 + ‖z‖ ^ 2) ^ m :=
          one_le_pow₀ (by linarith [sq_nonneg ‖z‖])
        have hqp_z := neg_abs_le (MvPolynomial.eval z qp)
        have hqp_z' := hqp_abs z
        have hqbar_z := hqbar_lower z
        have hqε_eval := hqε_eval_eq z
        have hfactor : (1 + ‖z‖ ^ 2) ^ m * ((ε / 2) * (1 + ‖z‖ ^ 2) - Kp) ≤
            MvPolynomial.eval z qp + ε * MvPolynomial.eval z qbar := by
          have hM_pow : (1 + ‖z‖ ^ 2) ^ M = (1 + ‖z‖ ^ 2) ^ m * (1 + ‖z‖ ^ 2) :=
            pow_succ (1 + ‖z‖ ^ 2) m
          have h1 : -(Kp * (1 + ‖z‖ ^ 2) ^ m) ≤ MvPolynomial.eval z qp := by linarith
          have h2 : ε * ((1 / 2 : ℝ) * (1 + ‖z‖ ^ 2) ^ M) ≤ ε * MvPolynomial.eval z qbar :=
            mul_le_mul_of_nonneg_left hqbar_z hε.le
          have h2' : (1 + ‖z‖ ^ 2) ^ m * ((ε / 2) * (1 + ‖z‖ ^ 2)) =
              ε * ((1 / 2 : ℝ) * (1 + ‖z‖ ^ 2) ^ M) := by rw [hM_pow]; ring
          have hsub_eq : (1 + ‖z‖ ^ 2) ^ m * ((ε / 2) * (1 + ‖z‖ ^ 2) - Kp) =
              -(Kp * (1 + ‖z‖ ^ 2) ^ m) +
                (1 + ‖z‖ ^ 2) ^ m * ((ε / 2) * (1 + ‖z‖ ^ 2)) := by ring
          linarith
        have hpos_gap : |MvPolynomial.eval 0 qε| + 1 ≤ (ε / 2) * (1 + ‖z‖ ^ 2) - Kp := by
          linarith
        have hprod : |MvPolynomial.eval 0 qε| + 1 ≤
            (1 + ‖z‖ ^ 2) ^ m * ((ε / 2) * (1 + ‖z‖ ^ 2) - Kp) := by
          calc |MvPolynomial.eval 0 qε| + 1
            _ = 1 * (|MvPolynomial.eval 0 qε| + 1) := (one_mul _).symm
            _ ≤ (1 + ‖z‖ ^ 2) ^ m * ((ε / 2) * (1 + ‖z‖ ^ 2) - Kp) :=
              mul_le_mul hpow_ge_one hpos_gap (by positivity) (by positivity)
        have hcoercive : MvPolynomial.eval 0 qε ≤ MvPolynomial.eval z qε := by
          linarith [le_abs_self (MvPolynomial.eval 0 qε), hqε_eval]
        exact hz₀_le_0.trans hcoercive
    let gε : MvPolynomial (Fin n) ℝ := qε - MvPolynomial.C (MvPolynomial.eval z₀ qε)
    have hgε_pos : gε ∈ euclidPosCone Set.univ := by
      rw [mem_euclidPosCone_iff]
      intro z _
      simp only [gε, map_sub, MvPolynomial.eval_C]
      linarith [hz₀_global z]
    have hgε_zero : MvPolynomial.eval z₀ gε = 0 := by simp [gε]
    have hA₀_z₀ : 0 ≤ MvPolynomial.eval z₀ (A₀ qε) := by
      have h := hpmp₀ z₀ gε hgε_pos hgε_zero
      rwa [show A₀ gε = A₀ qε by rw [map_sub, hA₀_C, sub_zero]] at h
    have hqε_res : qε - τ • A₀ qε = v.1 + ε • barrierPoly n M := by
      calc qε - τ • A₀ qε
        _ = (qp - τ • A₀ qp) + ε • (qbar - τ • A₀ qbar) := by
          simp only [qε, map_add, map_smul, sub_eq_add_neg, smul_add, smul_neg, smul_comm τ ε]
          abel
        _ = v.1 + ε • barrierPoly n M := by rw [hqp_eq, hqbar_eq]
    have hz₀_val : 0 ≤ MvPolynomial.eval z₀ qε := by
      have heval_lhs : MvPolynomial.eval z₀ (qε - τ • A₀ qε) =
          MvPolynomial.eval z₀ qε - τ * MvPolynomial.eval z₀ (A₀ qε) := by
        rw [map_sub, eval_smul_real]
      have heval_rhs : MvPolynomial.eval z₀ (v.1 + ε • barrierPoly n M) =
          MvPolynomial.eval z₀ v.1 + ε * (1 + ‖z₀‖ ^ 2) ^ M := by
        rw [map_add, eval_smul_real, eval_barrierPoly]
      have heval_res : MvPolynomial.eval z₀ qε - τ * MvPolynomial.eval z₀ (A₀ qε) =
          MvPolynomial.eval z₀ v.1 + ε * (1 + ‖z₀‖ ^ 2) ^ M := by
        rw [← heval_lhs, hqε_res, heval_rhs]
      have hv_z₀ : 0 ≤ MvPolynomial.eval z₀ v.1 :=
        mem_euclidPosCone_iff.mp hv_pos z₀ (mem_univ z₀)
      have hbar_z₀ : 0 ≤ ε * (1 + ‖z₀‖ ^ 2) ^ M := by positivity
      have hτA₀ : 0 ≤ τ * MvPolynomial.eval z₀ (A₀ qε) := mul_nonneg hτ_pos.le hA₀_z₀
      linarith
    have hx_ge := hz₀_global x
    rw [hqε_eval_eq x] at hx_ge
    linarith
  by_contra! hneg
  let δ : ℝ := -MvPolynomial.eval x qp
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let ε₀ : ℝ := δ / (2 * (|MvPolynomial.eval x qbar| + 1))
  have hε₀_pos : 0 < ε₀ := div_pos hδ (by positivity)
  have h1 := hpert ε₀ hε₀_pos
  have h2 : ε₀ * MvPolynomial.eval x qbar ≤ δ / 2 := by
    have hden : 0 < |MvPolynomial.eval x qbar| + 1 := by positivity
    calc ε₀ * MvPolynomial.eval x qbar
      _ ≤ ε₀ * (|MvPolynomial.eval x qbar| + 1) :=
        mul_le_mul_of_nonneg_left
          (by linarith [le_abs_self (MvPolynomial.eval x qbar)]) hε₀_pos.le
      _ = δ / 2 := by dsimp [ε₀]; field_simp [hden.ne']
  linarith

private lemma isPositivityPreserver_polyExp_of_mapsTo_and_apply_one_eq_zero {n : ℕ}
    {A₁ : Module.End ℝ (MvPolynomial (Fin n) ℝ)}
    (hdeg₁ : ∀ d : ℕ, ∀ p ∈ MvPolynomial.restrictTotalDegree (Fin n) ℝ d,
      A₁ p ∈ MvPolynomial.restrictTotalDegree (Fin n) ℝ d)
    (hA₁_one : A₁ 1 = 0) (hpmp₁ : IsPolyPositiveMaxPrinciple A₁) :
    IsPositivityPreserver
      (polyExp A₁ (mem_polyExpGenSet_of_mapsTo_restrictTotalDegree hdeg₁)) := by
  rw [isPositivityPreserver_iff]
  intro p hp
  let m : ℕ := p.totalDegree
  let Vm := MvPolynomial.restrictTotalDegree (Fin n) ℝ (2 * m)
  have hVm_fin : Module.Finite ℝ Vm := moduleFinite_restrictTotalDegree n (2 * m)
  have hp_Vm : p ∈ Vm :=
    (MvPolynomial.mem_restrictTotalDegree (Fin n) (2 * m) p).mpr (by dsimp [m]; omega)
  let hA₁ := mem_polyExpGenSet_of_mapsTo_restrictTotalDegree hdeg₁
  obtain ⟨τ₀, hτ₀_pos, hstep⟩ :=
    resolvent_mem_euclidPosCone_of_small_step hdeg₁ hA₁_one hpmp₁ m
  obtain ⟨⟨K₀, hK₀, _⟩, htend⟩ :=
    exists_isUnit_and_tendsto_resolvent_on_invariant_submodule A₁ hA₁ Vm (hdeg₁ (2 * m))
  let K₁ : ℕ := max K₀ (Nat.ceil (1 / τ₀) + 1)
  have hpow_pos : ∀ k ≥ K₁, ∀ j : ℕ,
      ((((Ring.inverse (1 - (k : ℝ)⁻¹ • A₁.restrict (hdeg₁ (2 * m)))) ^ j) ⟨p, hp_Vm⟩ : Vm) :
        MvPolynomial (Fin n) ℝ) ∈ euclidPosCone Set.univ := by
    intro k hk j
    have hk_pos : (0 : ℝ) < k := by
      have hk1 : 1 ≤ k := hK₀.trans ((le_max_left _ _).trans hk)
      exact Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hk1)
    have hk_inv_le : (k : ℝ)⁻¹ ≤ τ₀ := by
      have hk_ceil : Nat.ceil (1 / τ₀) ≤ k :=
        (Nat.le_succ _).trans ((le_max_right _ _).trans hk)
      have h1 : 1 / τ₀ ≤ (k : ℝ) := (Nat.le_ceil (1 / τ₀)).trans (Nat.cast_le.mpr hk_ceil)
      rw [inv_eq_one_div, div_le_iff₀ hk_pos, mul_comm]
      exact (div_le_iff₀ hτ₀_pos).mp h1
    induction j with
    | zero => simpa using hp
    | succ j ih =>
      rw [pow_succ']
      exact (hstep (k : ℝ)⁻¹ (inv_pos.mpr hk_pos) hk_inv_le).2 _ ih
  rw [mem_euclidPosCone_iff]
  intro x _
  have heval_tend := ((continuous_eval_mvPolynomialLF x).tendsto
    (MvPolynomialLF.ofMvPolynomial (polyExp A₁ hA₁ p))).comp (htend ⟨p, hp_Vm⟩)
  rw [MvPolynomialLF.toMvPolynomial_ofMvPolynomial] at heval_tend
  refine ge_of_tendsto heval_tend ?_
  filter_upwards [Filter.eventually_ge_atTop K₁] with k hk
  simp only [Function.comp_apply, MvPolynomialLF.toMvPolynomial_ofMvPolynomial]
  exact mem_euclidPosCone_iff.mp (hpow_pos k hk k) x (mem_univ x)

/-- **Positive Maximum Principle Equivalence for Degree-Preserving Generators**:
if $A : \mathbb{R}[x_1,\dots,x_n] \to \mathbb{R}[x_1,\dots,x_n]$ preserves
`MvPolynomial.restrictTotalDegree (Fin n) ℝ d` for every $d \in \mathbb{N}$, then $e^{tA}$ is an
$\mathbb{R}^n$-positivity preserver for all $t \ge 0$ if and only if $A$ satisfies
`IsPolyPositiveMaxPrinciple`. -/
theorem forall_isPositivityPreserver_polyExpSemigroup_iff_isPolyPositiveMaxPrinciple {n : ℕ}
    {A : Module.End ℝ (MvPolynomial (Fin n) ℝ)}
    (hdeg : ∀ d : ℕ, ∀ p ∈ MvPolynomial.restrictTotalDegree (Fin n) ℝ d,
      A p ∈ MvPolynomial.restrictTotalDegree (Fin n) ℝ d) :
    (∀ t : ℝ, 0 ≤ t → IsPositivityPreserver
        (polyExpSemigroup A (mem_polyExpGenSet_of_mapsTo_restrictTotalDegree hdeg) t)) ↔
      IsPolyPositiveMaxPrinciple A := by
  refine ⟨isPolyPositiveMaxPrinciple_of_forall_isPositivityPreserver_polyExpSemigroup
    (mem_polyExpGenSet_of_mapsTo_restrictTotalDegree hdeg), fun hpmp t ht ↦ ?_⟩
  let c₀ : ℝ := (A 1).coeff 0
  let A₀ : Module.End ℝ (MvPolynomial (Fin n) ℝ) := A - c₀ • 1
  have hdeg₀ := mapsTo_restrictTotalDegree_sub_smul_one hdeg c₀
  have hA₀_one : A₀ 1 = 0 := by
    change A 1 - c₀ • (1 : MvPolynomial (Fin n) ℝ) = 0
    rw [eq_C_apply_one_of_mapsTo_restrictTotalDegree hdeg, ← MvPolynomial.C_mul', mul_one,
      sub_self]
  have hpmp₀ : IsPolyPositiveMaxPrinciple A₀ :=
    (isPolyPositiveMaxPrinciple_sub_smul_one_iff A c₀).mpr hpmp
  rw [← isPositivityPreserver_polyExpSemigroup_sub_smul_one_iff hdeg c₀ t, polyExpSemigroup_def]
  have hdeg_t : ∀ d : ℕ, ∀ p ∈ MvPolynomial.restrictTotalDegree (Fin n) ℝ d,
      (t • A₀) p ∈ MvPolynomial.restrictTotalDegree (Fin n) ℝ d :=
    fun d p hp ↦ (MvPolynomial.restrictTotalDegree (Fin n) ℝ d).smul_mem t (hdeg₀ d p hp)
  have htA₀_one : (t • A₀) 1 = 0 := by rw [LinearMap.smul_apply, hA₀_one, smul_zero]
  exact isPositivityPreserver_polyExp_of_mapsTo_and_apply_one_eq_zero hdeg_t htA₀_one
    (hpmp₀.smul ht)

end CoerciveResolventAndPMP

/-! ### Euclidean Polynomial Translation and Frozen Constant-Coefficient Reduction -/

section FrozenReduction

/-- Euclidean coordinate translation automorphism $f(x) \mapsto f(x + v)$ on
`MvPolynomial (Fin n) ℝ`. -/
def euclidTranslatePoly {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    MvPolynomial (Fin n) ℝ →ₐ[ℝ] MvPolynomial (Fin n) ℝ :=
  MvPolynomial.aeval fun i : Fin n ↦ MvPolynomial.X i + MvPolynomial.C (v i)

/-- Definitional expansion of `euclidTranslatePoly`. -/
theorem euclidTranslatePoly_def {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    euclidTranslatePoly v =
      MvPolynomial.aeval (fun i : Fin n ↦ MvPolynomial.X i + MvPolynomial.C (v i)) := by rfl

private lemma eval_euclidTranslatePoly_pi {n : ℕ} (z : Fin n → ℝ)
    (v : EuclideanSpace ℝ (Fin n)) (f : MvPolynomial (Fin n) ℝ) :
    MvPolynomial.eval z (euclidTranslatePoly v f) =
      MvPolynomial.eval (fun i ↦ z i + v i) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [euclidTranslatePoly_def]
  | add p q hp hq =>
      rw [map_add, map_add, map_add]
      exact congrArg₂ (· + ·) hp hq
  | mul_X p i hp =>
      rw [map_mul, euclidTranslatePoly_def, MvPolynomial.aeval_X, map_mul, map_add,
        MvPolynomial.eval_X, MvPolynomial.eval_C, map_mul, MvPolynomial.eval_X]
      exact congrArg (· * (z i + v i)) hp

/-- Evaluating `euclidTranslatePoly v f` at $z \in \mathbb{R}^n$ equals evaluating $f$ at
$z + v$. -/
@[simp, grind =]
theorem eval_euclidTranslatePoly {n : ℕ} (z v : EuclideanSpace ℝ (Fin n))
    (f : MvPolynomial (Fin n) ℝ) :
    MvPolynomial.eval z (euclidTranslatePoly v f) = MvPolynomial.eval (z + v) f :=
  eval_euclidTranslatePoly_pi z v f

private lemma pderiv_euclidTranslatePoly {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) (j : Fin n)
    (f : MvPolynomial (Fin n) ℝ) :
    MvPolynomial.pderiv j (euclidTranslatePoly v f) =
      euclidTranslatePoly v (MvPolynomial.pderiv j f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [euclidTranslatePoly_def]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
      have hX_apply : euclidTranslatePoly v (MvPolynomial.X i) =
          MvPolynomial.X i + MvPolynomial.C (v i) := by
        simp [euclidTranslatePoly_def]
      have hXi : MvPolynomial.pderiv j (euclidTranslatePoly v (MvPolynomial.X i)) =
          euclidTranslatePoly v (MvPolynomial.pderiv j (MvPolynomial.X i)) := by
        rw [hX_apply, map_add, MvPolynomial.pderiv_C, add_zero]
        by_cases hij : i = j
        · subst hij; simp
        · rw [MvPolynomial.pderiv_X_of_ne hij, map_zero]
      rw [map_mul, Derivation.leibniz, Derivation.leibniz]
      simp only [smul_eq_mul, map_add, map_mul, hp, hXi]

/-- Multi-index partial differentiation commutes with Euclidean translation:
$\partial^\alpha(f(\cdot + v)) = (\partial^\alpha f)(\cdot + v)$. -/
theorem multiPDeriv_euclidTranslatePoly {n : ℕ} (v : EuclideanSpace ℝ (Fin n))
    (α : Fin n →₀ ℕ) (f : MvPolynomial (Fin n) ℝ) :
    MvPolynomial.multiPDeriv α (euclidTranslatePoly v f) =
      euclidTranslatePoly v (MvPolynomial.multiPDeriv α f) := by
  have hsingle : ∀ (j : Fin n) (k : ℕ) (g : MvPolynomial (Fin n) ℝ),
      MvPolynomial.multiPDeriv (Finsupp.single j k) (euclidTranslatePoly v g) =
        euclidTranslatePoly v (MvPolynomial.multiPDeriv (Finsupp.single j k) g) := by
    intro j k
    induction k with
    | zero => intro g; simp
    | succ k ih =>
      intro g
      have hsplit : Finsupp.single j (k + 1) = Finsupp.single j 1 + Finsupp.single j k := by
        rw [← Finsupp.single_add, add_comm]
      rw [hsplit, MvPolynomial.multiPDeriv_add, MvPolynomial.multiPDeriv_add,
        MvPolynomial.multiPDeriv_single_one, MvPolynomial.multiPDeriv_single_one, ih]
      exact pderiv_euclidTranslatePoly v j _
  induction α using Finsupp.induction with
  | zero => simp
  | single_add j k β _ _ ih =>
    rw [MvPolynomial.multiPDeriv_add, MvPolynomial.multiPDeriv_add, ih, hsingle]

/-- Every constant-coefficient differential series operator $\sum_\alpha c_\alpha \partial^\alpha$
commutes with Euclidean translation `euclidTranslatePoly v`. -/
theorem diffSeriesOp_C_euclidTranslatePoly {n : ℕ} (c : (Fin n →₀ ℕ) → ℝ)
    (v : EuclideanSpace ℝ (Fin n)) (f : MvPolynomial (Fin n) ℝ) :
    diffSeriesOp (fun α ↦ MvPolynomial.C (c α)) (euclidTranslatePoly v f) =
      euclidTranslatePoly v (diffSeriesOp (fun α ↦ MvPolynomial.C (c α)) f) := by
  let S : Finset (Fin n →₀ ℕ) :=
    (f.support ∪ (euclidTranslatePoly v f).support).biUnion Finset.Iic
  have hfS : f.support.biUnion Finset.Iic ⊆ S :=
    Finset.biUnion_subset_biUnion_of_subset_left _ Finset.subset_union_left
  have hvfS : (euclidTranslatePoly v f).support.biUnion Finset.Iic ⊆ S :=
    Finset.biUnion_subset_biUnion_of_subset_left _ Finset.subset_union_right
  rw [diffSeriesOp_apply_of_subset _ hvfS, diffSeriesOp_apply_of_subset _ hfS, map_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [map_mul, multiPDeriv_euclidTranslatePoly]
  have hC : euclidTranslatePoly v (MvPolynomial.C (c α)) = MvPolynomial.C (c α) := by
    simp [euclidTranslatePoly_def]
  rw [hC]

/-- The zero-stripped frozen constant-coefficient differential operator
$A_y^\circ = \sum_{\alpha \neq 0} q_\alpha(y)\, \partial^\alpha$ at a freeze point
$y \in \mathbb{R}^n$. -/
def frozenZeroStripDiffOp {n : ℕ} (q : (Fin n →₀ ℕ) → MvPolynomial (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    Module.End ℝ (MvPolynomial (Fin n) ℝ) :=
  diffSeriesOp fun α ↦ if α = 0 then 0 else MvPolynomial.C (MvPolynomial.eval y (q α))

/-- Definitional expansion of `frozenZeroStripDiffOp`. -/
theorem frozenZeroStripDiffOp_def {n : ℕ} (q : (Fin n →₀ ℕ) → MvPolynomial (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    frozenZeroStripDiffOp q y =
      diffSeriesOp (fun α ↦
        if α = 0 then 0 else MvPolynomial.C (MvPolynomial.eval y (q α))) := by rfl

/-- `frozenZeroStripDiffOp q y` equals `diffSeriesOp` with constant polynomial coefficients
`C (if α = 0 then 0 else eval y (q α))`. -/
theorem frozenZeroStripDiffOp_eq_diffSeriesOp_C {n : ℕ}
    (q : (Fin n →₀ ℕ) → MvPolynomial (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    frozenZeroStripDiffOp q y =
      diffSeriesOp (fun α ↦
        MvPolynomial.C (if α = 0 then 0 else MvPolynomial.eval y (q α))) := by
  rw [frozenZeroStripDiffOp_def]
  congr 1
  ext α
  split_ifs <;> simp

/-- `frozenZeroStripDiffOp q y` equals `frozenDiffOp q y - q_0(y) • 1`. -/
theorem frozenZeroStripDiffOp_eq_sub_smul_one {n : ℕ}
    (q : (Fin n →₀ ℕ) → MvPolynomial (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    frozenZeroStripDiffOp q y = frozenDiffOp q y - MvPolynomial.eval y (q 0) • 1 := by
  have hone : (1 : Module.End ℝ (MvPolynomial (Fin n) ℝ)) =
      diffSeriesOp (Pi.single 0 1) := diffSeriesOp_single_zero_one.symm
  rw [frozenZeroStripDiffOp_def, frozenDiffOp_def, hone, ← diffSeriesOp_smul, ← diffSeriesOp_sub]
  congr 1
  ext α
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.single_apply]
  split_ifs with hα
  · subst hα
    rw [← MvPolynomial.C_mul', mul_one, sub_self]
  · rw [smul_zero, sub_zero]

/-- `frozenDiffOp q y` preserves every degree filtration stage
`MvPolynomial.restrictTotalDegree (Fin n) ℝ d`. -/
theorem mapsTo_restrictTotalDegree_frozenDiffOp {n : ℕ}
    (q : (Fin n →₀ ℕ) → MvPolynomial (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    ∀ d : ℕ, ∀ p ∈ MvPolynomial.restrictTotalDegree (Fin n) ℝ d,
      frozenDiffOp q y p ∈ MvPolynomial.restrictTotalDegree (Fin n) ℝ d := by
  rw [frozenDiffOp_def]
  exact mapsTo_restrictTotalDegree_diffSeriesOp_C fun α ↦ MvPolynomial.eval y (q α)

/-- `frozenDiffOp q y` belongs to `polyExpGenSet n`. -/
theorem frozenDiffOp_mem_polyExpGenSet {n : ℕ}
    (q : (Fin n →₀ ℕ) → MvPolynomial (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    frozenDiffOp q y ∈ polyExpGenSet n :=
  mem_polyExpGenSet_of_mapsTo_restrictTotalDegree (mapsTo_restrictTotalDegree_frozenDiffOp q y)

/-- `frozenZeroStripDiffOp q y` preserves every degree filtration stage
`MvPolynomial.restrictTotalDegree (Fin n) ℝ d`. -/
theorem mapsTo_restrictTotalDegree_frozenZeroStripDiffOp {n : ℕ}
    (q : (Fin n →₀ ℕ) → MvPolynomial (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    ∀ d : ℕ, ∀ p ∈ MvPolynomial.restrictTotalDegree (Fin n) ℝ d,
      frozenZeroStripDiffOp q y p ∈ MvPolynomial.restrictTotalDegree (Fin n) ℝ d := by
  rw [frozenZeroStripDiffOp_eq_diffSeriesOp_C]
  exact mapsTo_restrictTotalDegree_diffSeriesOp_C _

/-- `frozenZeroStripDiffOp q y` belongs to `polyExpGenSet n`. -/
theorem frozenZeroStripDiffOp_mem_polyExpGenSet {n : ℕ}
    (q : (Fin n →₀ ℕ) → MvPolynomial (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    frozenZeroStripDiffOp q y ∈ polyExpGenSet n :=
  mem_polyExpGenSet_of_mapsTo_restrictTotalDegree
    (mapsTo_restrictTotalDegree_frozenZeroStripDiffOp q y)

/-- At any point $y$ where $g(y) = 0$, evaluating `frozenZeroStripDiffOp q y g` at $y$ agrees with
evaluating `diffSeriesOp q g` at $y$. -/
theorem eval_frozenZeroStripDiffOp_self_of_eval_eq_zero {n : ℕ}
    (q : (Fin n →₀ ℕ) → MvPolynomial (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin n))
    {g : MvPolynomial (Fin n) ℝ} (hyg : MvPolynomial.eval y g = 0) :
    MvPolynomial.eval y (frozenZeroStripDiffOp q y g) =
      MvPolynomial.eval y (diffSeriesOp q g) := by
  rw [frozenZeroStripDiffOp_eq_sub_smul_one, LinearMap.sub_apply, LinearMap.smul_apply,
    Module.End.one_eq_id, LinearMap.id_apply, map_sub, eval_smul_real, hyg, mul_zero, sub_zero,
    eval_frozenDiffOp_self]

/-- **Pointwise Freezing Characterization of the Positive Maximum Principle**:
`diffSeriesOp q` satisfies `IsPolyPositiveMaxPrinciple` if and only if for every freeze point
$y \in \mathbb{R}^n$, the constant-coefficient operator `frozenZeroStripDiffOp q y` satisfies
`IsPolyPositiveMaxPrinciple`. -/
theorem isPolyPositiveMaxPrinciple_diffSeriesOp_iff_forall_frozenZeroStripDiffOp {n : ℕ}
    (q : (Fin n →₀ ℕ) → MvPolynomial (Fin n) ℝ) :
    IsPolyPositiveMaxPrinciple (diffSeriesOp q) ↔
      ∀ y : EuclideanSpace ℝ (Fin n), IsPolyPositiveMaxPrinciple (frozenZeroStripDiffOp q y) := by
  refine ⟨fun hpmp y z h hh hzh ↦ ?_, fun hfrozen y g hg hyg ↦ ?_⟩
  · let g : MvPolynomial (Fin n) ℝ := euclidTranslatePoly (z - y) h
    have hg_pos : g ∈ euclidPosCone Set.univ := by
      rw [mem_euclidPosCone_iff]
      intro x _
      rw [eval_euclidTranslatePoly]
      exact mem_euclidPosCone_iff.mp hh (x + (z - y)) (mem_univ _)
    have hyg : MvPolynomial.eval y g = 0 := by
      rw [eval_euclidTranslatePoly, add_sub_cancel]
      exact hzh
    have hcomm : frozenZeroStripDiffOp q y g =
        euclidTranslatePoly (z - y) (frozenZeroStripDiffOp q y h) := by
      rw [frozenZeroStripDiffOp_eq_diffSeriesOp_C]
      exact diffSeriesOp_C_euclidTranslatePoly _ (z - y) h
    have hval := hpmp y g hg_pos hyg
    rw [← eval_frozenZeroStripDiffOp_self_of_eval_eq_zero q y hyg, hcomm,
      eval_euclidTranslatePoly, add_sub_cancel] at hval
    exact hval
  · rw [← eval_frozenZeroStripDiffOp_self_of_eval_eq_zero q y hyg]
    exact hfrozen y y g hg hyg

/-- **Frozen Constant-Coefficient Reduction for Degree-Preserving Semigroup Generators**:
for any family $q : (\mathrm{Fin}\;n \to_0 \mathbb{N}) \to \mathbb{R}[x_1,\dots,x_n]$ with
$\deg q_\alpha \le \lvert\alpha\rvert$ for all $\alpha$,
$e^{t (\sum_\alpha q_\alpha \partial^\alpha)}$ is an $\mathbb{R}^n$-positivity preserver for all
$t \ge 0$ if and only if for every $y \in \mathbb{R}^n$, $e^{t A_y^\circ}$ is an
$\mathbb{R}^n$-positivity preserver for all $t \ge 0$, where
$A_y^\circ = \mathrm{frozenZeroStripDiffOp}\;q\;y$. -/
theorem forall_isPositivityPreserver_polyExpSemigroup_iff_forall_frozen {n : ℕ}
    {q : (Fin n →₀ ℕ) → MvPolynomial (Fin n) ℝ}
    (hq : ∀ α : Fin n →₀ ℕ, (q α).totalDegree ≤ (α.sum fun _ k ↦ k)) :
    (∀ t : ℝ, 0 ≤ t → IsPositivityPreserver
        (polyExpSemigroup (diffSeriesOp q)
          (mem_polyExpGenSet_of_mapsTo_restrictTotalDegree
            ((mapsTo_restrictTotalDegree_diffSeriesOp_iff q).mpr hq)) t)) ↔
      ∀ y : EuclideanSpace ℝ (Fin n), ∀ t : ℝ, 0 ≤ t →
        IsPositivityPreserver
          (polyExpSemigroup (frozenZeroStripDiffOp q y)
            (frozenZeroStripDiffOp_mem_polyExpGenSet q y) t) := by
  rw [forall_isPositivityPreserver_polyExpSemigroup_iff_isPolyPositiveMaxPrinciple
      ((mapsTo_restrictTotalDegree_diffSeriesOp_iff q).mpr hq),
    isPolyPositiveMaxPrinciple_diffSeriesOp_iff_forall_frozenZeroStripDiffOp]
  exact forall_congr' fun y ↦
    (forall_isPositivityPreserver_polyExpSemigroup_iff_isPolyPositiveMaxPrinciple
      (mapsTo_restrictTotalDegree_frozenZeroStripDiffOp q y)).symm

/-- Unstripped frozen-operator variant: for degree-preserving $A = \sum_\alpha q_\alpha
\partial^\alpha$, positivity preservation of $(e^{tA})_{t \ge 0}$ is also equivalent to positivity
preservation of $(e^{t T_y})_{t \ge 0}$ for every $y \in \mathbb{R}^n$, where
$T_y = \mathrm{frozenDiffOp}\;q\;y$. -/
theorem forall_isPositivityPreserver_polyExpSemigroup_iff_forall_frozenDiffOp {n : ℕ}
    {q : (Fin n →₀ ℕ) → MvPolynomial (Fin n) ℝ}
    (hq : ∀ α : Fin n →₀ ℕ, (q α).totalDegree ≤ (α.sum fun _ k ↦ k)) :
    (∀ t : ℝ, 0 ≤ t → IsPositivityPreserver
        (polyExpSemigroup (diffSeriesOp q)
          (mem_polyExpGenSet_of_mapsTo_restrictTotalDegree
            ((mapsTo_restrictTotalDegree_diffSeriesOp_iff q).mpr hq)) t)) ↔
      ∀ y : EuclideanSpace ℝ (Fin n), ∀ t : ℝ, 0 ≤ t →
        IsPositivityPreserver
          (polyExpSemigroup (frozenDiffOp q y) (frozenDiffOp_mem_polyExpGenSet q y) t) := by
  rw [forall_isPositivityPreserver_polyExpSemigroup_iff_forall_frozen hq]
  refine forall_congr' fun y ↦ forall_congr' fun t ↦ imp_congr_right fun _ ↦ ?_
  have heq : frozenZeroStripDiffOp q y = frozenDiffOp q y - MvPolynomial.eval y (q 0) • 1 :=
    frozenZeroStripDiffOp_eq_sub_smul_one q y
  have hiff := isPositivityPreserver_polyExpSemigroup_sub_smul_one_iff
    (mapsTo_restrictTotalDegree_frozenDiffOp q y) (MvPolynomial.eval y (q 0)) t
  have hlhs : polyExpSemigroup (frozenZeroStripDiffOp q y)
      (frozenZeroStripDiffOp_mem_polyExpGenSet q y) t =
      polyExpSemigroup (frozenDiffOp q y - MvPolynomial.eval y (q 0) • 1)
        (mem_polyExpGenSet_of_mapsTo_restrictTotalDegree
          (mapsTo_restrictTotalDegree_sub_smul_one
            (mapsTo_restrictTotalDegree_frozenDiffOp q y) (MvPolynomial.eval y (q 0)))) t := by
    congr 1
  rw [hlhs]
  exact hiff

/-- Factorial-normalized frozen reduction directly matching
$A = \sum_{\alpha \in \mathbb{N}_0^n} \frac{a_\alpha}{\alpha!} \partial^\alpha$ with
$a_\alpha \in \mathbb{R}[x_1,\dots,x_n]_{\le \lvert\alpha\rvert}$: $(e^{tA})_{t \ge 0}$ is
$\mathbb{R}^n$-positivity preserving if and only if for every $y \in \mathbb{R}^n$ the frozen
zero-stripped constant-coefficient operator
$\sum_{\alpha \neq 0} \frac{a_\alpha(y)}{\alpha!} \partial^\alpha$ generates an
$\mathbb{R}^n$-positivity-preserving semigroup. -/
theorem forall_isPositivityPreserver_polyExpSemigroup_div_multiFactorial_iff_forall_frozen {n : ℕ}
    {a : (Fin n →₀ ℕ) → MvPolynomial (Fin n) ℝ}
    (ha : ∀ α : Fin n →₀ ℕ, (a α).totalDegree ≤ (α.sum fun _ k ↦ k)) :
    (∀ t : ℝ, 0 ≤ t → IsPositivityPreserver
        (polyExpSemigroup
          (diffSeriesOp fun α ↦ ((MvPolynomial.multiFactorial α : ℝ)⁻¹) • a α)
          (mem_polyExpGenSet_of_mapsTo_restrictTotalDegree
            ((mapsTo_restrictTotalDegree_diffSeriesOp_iff _).mpr fun α ↦
              (MvPolynomial.totalDegree_smul_le _ _).trans (ha α))) t)) ↔
      ∀ y : EuclideanSpace ℝ (Fin n), ∀ t : ℝ, 0 ≤ t →
        IsPositivityPreserver
          (polyExpSemigroup
            (frozenZeroStripDiffOp
              (fun α ↦ ((MvPolynomial.multiFactorial α : ℝ)⁻¹) • a α) y)
            (frozenZeroStripDiffOp_mem_polyExpGenSet _ y) t) :=
  forall_isPositivityPreserver_polyExpSemigroup_iff_forall_frozen fun α ↦
    (MvPolynomial.totalDegree_smul_le _ _).trans (ha α)

/-- Sharpness witness: for $n \ge 1$, the negative second-derivative operator $-\partial_0^2$
violates `IsPolyPositiveMaxPrinciple` (witnessed on $x_0^2 \in \mathrm{Pos}(\mathbb{R}^n)$ at $0$)
and therefore does not generate an $\mathbb{R}^n$-positivity-preserving semigroup. -/
theorem not_isPolyPositiveMaxPrinciple_neg_pderiv_sq {n : ℕ} (hn : 0 < n) :
    ¬ IsPolyPositiveMaxPrinciple
      (-diffSeriesOp (Pi.single (Finsupp.single ⟨0, hn⟩ 2) (1 : MvPolynomial (Fin n) ℝ))) := by
  intro hpmp
  let i₀ : Fin n := ⟨0, hn⟩
  let g : MvPolynomial (Fin n) ℝ := MvPolynomial.X i₀ ^ 2
  have hg_pos : g ∈ euclidPosCone Set.univ := by
    rw [mem_euclidPosCone_iff]
    intro x _
    simp only [g, map_pow, MvPolynomial.eval_X]
    exact sq_nonneg (x i₀)
  have hg_zero : MvPolynomial.eval (0 : EuclideanSpace ℝ (Fin n)) g = 0 := by simp [g]
  have hval := hpmp 0 g hg_pos hg_zero
  have hderiv : MvPolynomial.multiPDeriv (Finsupp.single i₀ 2) g = 2 := by
    have hg_mon : g = MvPolynomial.monomial (Finsupp.single i₀ 2) (1 : ℝ) := by
      simp [g, MvPolynomial.X, MvPolynomial.monomial_pow, Finsupp.smul_single]
    rw [hg_mon, multiPDeriv_monomial_eq_multiChoose, tsub_self, Finsupp.multiChoose_self,
      one_mul, multiFactorial_single, Nat.factorial_two, Nat.cast_ofNat, mul_one,
      MvPolynomial.monomial_zero']
    exact map_ofNat MvPolynomial.C 2
  rw [LinearMap.neg_apply, diffSeriesOp_single_apply, one_mul, hderiv, map_neg,
    map_ofNat] at hval
  linarith

end FrozenReduction

end Papers.arxiv_2602_00967
