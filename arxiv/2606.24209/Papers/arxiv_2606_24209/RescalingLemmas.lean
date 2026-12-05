module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pratiksha, "On normality and
   $\varphi$-normality of holomorphic functions in several complex variables",
   arXiv:2606.24209v1, https://arxiv.org/abs/2606.24209. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Topology.Connected.LocallyPathConnected
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
public import PaperLib.Analysis.SeveralComplexVariables.SphericalDerivative
public import PaperLib.Analysis.SeveralComplexVariables.Zalcman

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import PaperLib.Analysis.SeveralComplexVariables.HurwitzZeroFree
import PaperLib.Analysis.SeveralComplexVariables.Marty
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.UniformLimit

/-!
# Smoothly Increasing Weights, $\varphi$-Normality, and Rescaling Lemmas

This module formalizes Section 1.2 (smoothly increasing functions and $\varphi$-normality) and
the first three preliminary lemmas of Section 2 (rescaling characterization of $\varphi$-normality,
multivariate Zalcman--Pang lemma, and multivariate Hurwitz theorem plus holomorphic roots on
simply connected domains) of Pratiksha, *"On normality and $\varphi$-normality of holomorphic
functions in several complex variables"*, `arXiv:2606.24209v1`, under standard Lean axioms.

## Main declarations

* `sphericalDeriv_eq_sSup_sqrt_re_leviForm`, `sphericalDeriv_eq_sSup_sphere`: Levi-form and
  unit-sphere supremum formulas for the spherical derivative of a function on a complex normed
  space.
* `IsSmoothlyIncreasingLiteral`, `IsSmoothlyIncreasing`, `IsPhiNormal`: smoothly increasing weight
  functions on `[0, 1)` and $\varphi$-normal holomorphic functions on the unit ball of `ℂⁿ`.
* `IsSmoothlyIncreasing.pos_lower_bound`, `IsSmoothlyIncreasingLiteral.eventually_mem_ball`,
  `IsSmoothlyIncreasingLiteral.tendsto_ratio_along`: positivity, rescaled ball containment, and
  ratio convergence along convergent sequences.
* `IsNormalFamilySetOn`, `isNormalFamilySetOn_def`, `isNormalFamilySetOn_iff`,
  `isNormalFamilySetOn_range_iff`, `isNormalFamilyOn_iff_shift`, `phiNormal_iff_rescaled_normal`:
  set-family normality and characterization of $\varphi$-normality via affine rescalings.
* `hurwitz_domain`, `hurwitz_eventually_exists_eq_domain`,
  `exists_differentiableOn_pow_eq_of_isSimplyConnected`: multivariate Hurwitz dichotomy, value
  approximation, and holomorphic `m`-th roots on simply connected domains.
* `zalcman_pang_ball`: multivariate Zalcman--Pang rescaling lemma on the unit ball for any
  exponent `p ∈ (-1, 1)`.

## Source correspondence

In `Pratiksha_paper_1.tex` (`arXiv:2606.24209v1`):
* Equation `(1.5)`: `sphericalDeriv_eq_sSup_sqrt_re_leviForm`.
* Equation `(spherical2)`: `sphericalDeriv_eq_sSup_sphere`.
* Definition 1.2: `IsSmoothlyIncreasingLiteral`, `IsSmoothlyIncreasing`,
  `IsPhiNormal`.
* Lemma 2.1: `phiNormal_iff_rescaled_normal`.
* Lemma 2.2: `zalcman_pang_ball`.
* Lemma 2.3: `hurwitz_domain`, `hurwitz_eventually_exists_eq_domain`.

## Formalization notes

* Definition 1.2 states the smoothly increasing condition without explicitly
  including monotonicity (`MonotoneOn φ (Set.Ico 0 1)`), which is needed in Lemma 2.1 and
  Theorems 1.3 and 1.4. `IsSmoothlyIncreasing` supplies this monotonicity
  hypothesis; see `counterexample_unmonotone_phi_normal` in `PhiNormality.lean` and
  `README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2606_24209

open Filter Metric Set
open scoped Topology

/-! ### 1. Smoothly Increasing Functions and $\varphi$-Normality -/

section SmoothlyIncreasing

/-- Levi-form representation of the spherical derivative (Equation `(1.5)`): for any holomorphic
function `f` on an open set `U` in a finite-dimensional complex normed space `E` and `z ∈ U`,
`Complex.sphericalDeriv f z` equals the supremum over unit vectors `v` of the square root of the
real part of the Levi form of `log (1 + ‖f‖²)` at `z`. -/
theorem sphericalDeriv_eq_sSup_sqrt_re_leviForm {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] {U : Set E} {f : E → ℂ} {z : E}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) (hz : z ∈ U) :
    Complex.sphericalDeriv f z =
      sSup ((fun v ↦ Real.sqrt
        (TauCeti.leviForm (fun w ↦ Real.log (1 + ‖f w‖ ^ 2)) z v v).re) ''
          Metric.sphere (0 : E) 1) :=
  (Complex.sSup_sqrt_re_leviForm_log_one_add_norm_sq_of_differentiableOn hU hf hz).symm

/-- Unit-sphere supremum representation of the spherical derivative (Equation `(spherical2)`):
for any `f : E → ℂ` and `z : E`, `Complex.sphericalDeriv f z` equals the supremum over unit
vectors `ω` (`‖ω‖ = 1`) of `‖fderiv ℂ f z ω‖ / (1 + ‖f z‖ ^ 2)`. -/
theorem sphericalDeriv_eq_sSup_sphere {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : E → ℂ) (z : E) :
    Complex.sphericalDeriv f z =
      sSup ((fun ω : E ↦ ‖fderiv ℂ f z ω‖ / (1 + ‖f z‖ ^ 2)) '' Metric.sphere (0 : E) 1) := by
  rw [Complex.sphericalDeriv_def]
  let c : ℝ := 1 + ‖f z‖ ^ 2
  have hc : 0 < c := by positivity
  let S : Set ℝ := (fun ω : E ↦ ‖fderiv ℂ f z ω‖) '' Metric.sphere (0 : E) 1
  have hT : (fun ω : E ↦ ‖fderiv ℂ f z ω‖ / c) '' Metric.sphere (0 : E) 1 =
      (fun t : ℝ ↦ t / c) '' S := by
    rw [Set.image_image]
  have hsSup_S : sSup S = ‖fderiv ℂ f z‖ :=
    ContinuousLinearMap.sSup_sphere_eq_norm (fderiv ℂ f z)
  rw [show 1 + ‖f z‖ ^ 2 = c from rfl, hT, ← hsSup_S]
  rcases S.eq_empty_or_nonempty with hS | hS
  · simp [hS]
  · have hbdd : BddAbove S := by
      refine ⟨‖fderiv ℂ f z‖, ?_⟩
      rintro _ ⟨ω, hω, rfl⟩
      have hω1 : ‖ω‖ = 1 := mem_sphere_zero_iff_norm.mp hω
      simpa [hω1] using (fderiv ℂ f z).le_opNorm ω
    have hbdd_div : BddAbove ((fun t : ℝ ↦ t / c) '' S) := by
      refine ⟨‖fderiv ℂ f z‖ / c, ?_⟩
      rintro _ ⟨t, ht, rfl⟩
      exact div_le_div_of_nonneg_right (hsSup_S ▸ le_csSup hbdd ht) hc.le
    refine le_antisymm ?_ ?_
    · rw [div_le_iff₀ hc]
      refine csSup_le hS fun t ht ↦ ?_
      rw [← div_le_iff₀ hc]
      exact le_csSup hbdd_div (mem_image_of_mem _ ht)
    · refine csSup_le (hS.image _) ?_
      rintro _ ⟨t, ht, rfl⟩
      exact div_le_div_of_nonneg_right (le_csSup hbdd ht) hc.le

/-- Literal definition of a **smoothly increasing function** `φ : ℝ → ℝ` in dimension `n`:
`φ` is strictly positive on `[0, 1)`, satisfies `φ r * (1 - r) → ∞` as `r → 1⁻`, and satisfies
uniform ratio convergence `φ ‖a t + (φ ‖a t‖)⁻¹ • w‖ / φ ‖a t‖ → 1` on compact sets `K ⊆ ℂⁿ`
for every sequence `a t ∈ ball 0 1` with `‖a t‖ → 1`. -/
@[expose] def IsSmoothlyIncreasingLiteral {n : ℕ} (φ : ℝ → ℝ) : Prop :=
  (∀ r ∈ Set.Ico (0 : ℝ) 1, 0 < φ r) ∧
    Tendsto (fun r ↦ φ r * (1 - r)) (𝓝[<] 1) atTop ∧
    ∀ (a : ℕ → EuclideanSpace ℂ (Fin n)),
      (∀ t, a t ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1) →
      Tendsto (fun t ↦ ‖a t‖) atTop (𝓝 1) →
      ∀ K : Set (EuclideanSpace ℂ (Fin n)), IsCompact K →
        TendstoUniformlyOn
          (fun t (w : EuclideanSpace ℂ (Fin n)) ↦
            φ ‖a t + (1 / (φ ‖a t‖ : ℂ)) • w‖ / φ ‖a t‖)
          (fun _ ↦ 1) atTop K

theorem isSmoothlyIncreasingLiteral_def {n : ℕ} (φ : ℝ → ℝ) :
    IsSmoothlyIncreasingLiteral (n := n) φ =
      ((∀ r ∈ Set.Ico (0 : ℝ) 1, 0 < φ r) ∧
        Tendsto (fun r ↦ φ r * (1 - r)) (𝓝[<] 1) atTop ∧
        ∀ (a : ℕ → EuclideanSpace ℂ (Fin n)),
          (∀ t, a t ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1) →
          Tendsto (fun t ↦ ‖a t‖) atTop (𝓝 1) →
          ∀ K : Set (EuclideanSpace ℂ (Fin n)), IsCompact K →
            TendstoUniformlyOn
              (fun t (w : EuclideanSpace ℂ (Fin n)) ↦
                φ ‖a t + (1 / (φ ‖a t‖ : ℂ)) • w‖ / φ ‖a t‖)
              (fun _ ↦ 1) atTop K) :=
  rfl

@[simp, grind =]
theorem isSmoothlyIncreasingLiteral_iff {n : ℕ} (φ : ℝ → ℝ) :
    IsSmoothlyIncreasingLiteral (n := n) φ ↔
      (∀ r ∈ Set.Ico (0 : ℝ) 1, 0 < φ r) ∧
        Tendsto (fun r ↦ φ r * (1 - r)) (𝓝[<] 1) atTop ∧
        ∀ (a : ℕ → EuclideanSpace ℂ (Fin n)),
          (∀ t, a t ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1) →
          Tendsto (fun t ↦ ‖a t‖) atTop (𝓝 1) →
          ∀ K : Set (EuclideanSpace ℂ (Fin n)), IsCompact K →
            TendstoUniformlyOn
              (fun t (w : EuclideanSpace ℂ (Fin n)) ↦
                φ ‖a t + (1 / (φ ‖a t‖ : ℂ)) • w‖ / φ ‖a t‖)
              (fun _ ↦ 1) atTop K :=
  Iff.rfl

/-- A **smoothly increasing function** `φ : ℝ → ℝ` on `[0, 1)`: the literal rescaling-weight
condition together with monotonicity on `[0, 1)`. -/
@[expose] def IsSmoothlyIncreasing {n : ℕ} (φ : ℝ → ℝ) : Prop :=
  IsSmoothlyIncreasingLiteral (n := n) φ ∧ MonotoneOn φ (Set.Ico (0 : ℝ) 1)

theorem isSmoothlyIncreasing_def {n : ℕ} (φ : ℝ → ℝ) :
    IsSmoothlyIncreasing (n := n) φ =
      (IsSmoothlyIncreasingLiteral (n := n) φ ∧ MonotoneOn φ (Set.Ico (0 : ℝ) 1)) :=
  rfl

@[simp, grind =]
theorem isSmoothlyIncreasing_iff {n : ℕ} (φ : ℝ → ℝ) :
    IsSmoothlyIncreasing (n := n) φ ↔
      IsSmoothlyIncreasingLiteral (n := n) φ ∧ MonotoneOn φ (Set.Ico (0 : ℝ) 1) :=
  Iff.rfl

/-- A function `f : EuclideanSpace ℂ (Fin n) → ℂ` is **$\varphi$-normal** on the unit ball if
it is holomorphic on `Metric.ball 0 1` and `Complex.sphericalDeriv f w / φ ‖w‖` is bounded above on
`Metric.ball 0 1`. -/
@[expose] def IsPhiNormal {n : ℕ} (φ : ℝ → ℝ) (f : EuclideanSpace ℂ (Fin n) → ℂ) : Prop :=
  DifferentiableOn ℂ f (Metric.ball 0 1) ∧
    ∃ M : ℝ, ∀ w ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1,
      Complex.sphericalDeriv f w / φ ‖w‖ ≤ M

theorem isPhiNormal_def {n : ℕ} (φ : ℝ → ℝ) (f : EuclideanSpace ℂ (Fin n) → ℂ) :
    IsPhiNormal φ f =
      (DifferentiableOn ℂ f (Metric.ball 0 1) ∧
        ∃ M : ℝ, ∀ w ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1,
          Complex.sphericalDeriv f w / φ ‖w‖ ≤ M) :=
  rfl

@[simp, grind =]
theorem isPhiNormal_iff {n : ℕ} (φ : ℝ → ℝ) (f : EuclideanSpace ℂ (Fin n) → ℂ) :
    IsPhiNormal φ f ↔
      DifferentiableOn ℂ f (Metric.ball 0 1) ∧
        ∃ M : ℝ, ∀ w ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1,
          Complex.sphericalDeriv f w / φ ‖w‖ ≤ M :=
  Iff.rfl

/-- A smoothly increasing function is strictly positive at `0` and bounded below by `φ 0` on
`[0, 1)`. -/
theorem IsSmoothlyIncreasing.pos_lower_bound {n : ℕ} {φ : ℝ → ℝ}
    (hφ : IsSmoothlyIncreasing (n := n) φ) :
    0 < φ 0 ∧ ∀ r ∈ Set.Ico (0 : ℝ) 1, φ 0 ≤ φ r :=
  ⟨hφ.1.1 0 (left_mem_Ico.mpr zero_lt_one),
    fun _ hr ↦ hφ.2 (left_mem_Ico.mpr zero_lt_one) hr hr.1⟩

/-- For a smoothly increasing weight `φ` and `a t ∈ ball 0 1` with `‖a t‖ → 1`, the rescaled ball
`a t + (φ ‖a t‖)⁻¹ • ball 0 R` is eventually contained in `ball 0 1`. -/
theorem IsSmoothlyIncreasingLiteral.eventually_mem_ball {n : ℕ} {φ : ℝ → ℝ}
    (hφ : IsSmoothlyIncreasingLiteral (n := n) φ)
    {a : ℕ → EuclideanSpace ℂ (Fin n)} (ha : ∀ t, a t ∈ Metric.ball 0 1)
    (ha_lim : Tendsto (fun t ↦ ‖a t‖) atTop (𝓝 1)) (R : ℝ) :
    ∀ᶠ t in atTop, ∀ w ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) R,
      a t + (1 / (φ ‖a t‖ : ℂ)) • w ∈ Metric.ball 0 1 := by
  have hlt : Tendsto (fun t ↦ ‖a t‖) atTop (𝓝[<] 1) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ha_lim
      (Eventually.of_forall fun t ↦ mem_ball_zero_iff.mp (ha t))
  filter_upwards [(hφ.2.1.comp hlt).eventually (eventually_ge_atTop R)] with t ht w hw
  change R ≤ φ ‖a t‖ * (1 - ‖a t‖) at ht
  have hφ_pos : 0 < φ ‖a t‖ := hφ.1 ‖a t‖ ⟨norm_nonneg _, mem_ball_zero_iff.mp (ha t)⟩
  have hwR : ‖w‖ < R := mem_ball_zero_iff.mp hw
  have hsmul : ‖(1 / (φ ‖a t‖ : ℂ)) • w‖ < 1 - ‖a t‖ := by
    rw [norm_smul, one_div, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hφ_pos, inv_mul_eq_div, div_lt_iff₀ hφ_pos]
    linarith
  exact mem_ball_zero_iff.mpr ((norm_add_le _ _).trans_lt (by linarith))

/-- Along any convergent sequence `w t → w₀`, the rescaling weight ratio
`φ ‖a t + (φ ‖a t‖)⁻¹ • w t‖ / φ ‖a t‖` tends to `1`. -/
theorem IsSmoothlyIncreasingLiteral.tendsto_ratio_along {n : ℕ} {φ : ℝ → ℝ}
    (hφ : IsSmoothlyIncreasingLiteral (n := n) φ)
    {a : ℕ → EuclideanSpace ℂ (Fin n)} (ha : ∀ t, a t ∈ Metric.ball 0 1)
    (ha_lim : Tendsto (fun t ↦ ‖a t‖) atTop (𝓝 1))
    {w : ℕ → EuclideanSpace ℂ (Fin n)} {w₀ : EuclideanSpace ℂ (Fin n)}
    (hw : Tendsto w atTop (𝓝 w₀)) :
    Tendsto (fun t ↦ φ ‖a t + (1 / (φ ‖a t‖ : ℂ)) • w t‖ / φ ‖a t‖) atTop (𝓝 1) := by
  have hunif := Metric.tendstoUniformlyOn_iff.mp
    (hφ.2.2 a ha ha_lim (Metric.closedBall w₀ 1) (isCompact_closedBall w₀ 1))
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  filter_upwards [hunif ε hε, hw.eventually (closedBall_mem_nhds w₀ zero_lt_one)] with t ht hwt
  simpa [dist_comm] using ht (w t) hwt

end SmoothlyIncreasing

/-! ### 2. Rescaling Characterization of $\varphi$-Normality (Lemma 2.1) -/

section Lemma2_1

/-- Set-family formulation of normality: a collection `ℱ : Set (E → ℂ)` of functions is a
**normal family on `U`** if every sequence `F : ℕ → E → ℂ` taking values in `ℱ` satisfies
`Complex.IsNormalFamilyOn F U`. -/
@[expose] def IsNormalFamilySetOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (ℱ : Set (E → ℂ)) (U : Set E) : Prop :=
  ∀ F : ℕ → E → ℂ, (∀ t, F t ∈ ℱ) → Complex.IsNormalFamilyOn F U

theorem isNormalFamilySetOn_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (ℱ : Set (E → ℂ)) (U : Set E) :
    IsNormalFamilySetOn ℱ U =
      (∀ F : ℕ → E → ℂ, (∀ t, F t ∈ ℱ) → Complex.IsNormalFamilyOn F U) :=
  rfl

@[simp, grind =]
theorem isNormalFamilySetOn_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (ℱ : Set (E → ℂ)) (U : Set E) :
    IsNormalFamilySetOn ℱ U ↔
      ∀ F : ℕ → E → ℂ, (∀ t, F t ∈ ℱ) → Complex.IsNormalFamilyOn F U :=
  Iff.rfl

/-- For a sequence `F : ℕ → E → ℂ` of holomorphic functions on `U`, the range `Set.range F`
is a normal family on `U` (in the set-family sense) if and only if `F` is a normal family on
`U`. -/
theorem isNormalFamilySetOn_range_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : ℕ → E → ℂ} {U : Set E} (hF : ∀ t, DifferentiableOn ℂ (F t) U) :
    IsNormalFamilySetOn (Set.range F) U ↔ Complex.IsNormalFamilyOn F U := by
  constructor
  · intro hset
    exact hset F Set.mem_range_self
  · intro hnorm G hG ψ hψ
    choose idx hidx using hG
    let s : ℕ → ℕ := fun t ↦ idx (ψ t)
    by_cases hinf : ∃ k₀ : ℕ, ∀ N : ℕ, ∃ t ≥ N, s t = k₀
    · obtain ⟨k₀, hk₀⟩ := hinf
      let φ : ℕ → ℕ := Nat.rec (hk₀ 0).choose fun _ prev ↦ (hk₀ (prev + 1)).choose
      have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun m ↦
        Nat.lt_of_succ_le (hk₀ (φ m + 1)).choose_spec.1
      have hφ_eq : ∀ m, s (φ m) = k₀ := fun m ↦ by
        cases m with
        | zero => exact (hk₀ 0).choose_spec.2
        | succ m => exact (hk₀ (φ m + 1)).choose_spec.2
      have hG_eq : ∀ m, G (ψ (φ m)) = F k₀ := fun m ↦ by
        dsimp [s] at hφ_eq
        rw [← hidx (ψ (φ m)), hφ_eq m]
      refine ⟨φ, hφ_mono, Or.inl ⟨F k₀, hF k₀, fun _ hs _ _ ↦
        ⟨U, self_mem_nhdsWithin, Eventually.of_forall fun m _ _ ↦ ?_⟩⟩⟩
      simpa only [hG_eq m] using refl_mem_uniformity hs
    · push Not at hinf
      have hstep : ∀ N B : ℕ, ∃ t ≥ N, B < s t := fun N B ↦ by
        let T := max N ((Finset.range (B + 1)).sup fun k ↦ (hinf k).choose)
        refine ⟨T, le_max_left _ _, ?_⟩
        by_contra hle; push Not at hle
        have hmem : s T ∈ Finset.range (B + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hle)
        have hge : (hinf (s T)).choose ≤ T :=
          (Finset.le_sup (f := fun k ↦ (hinf k).choose) hmem).trans (le_max_right _ _)
        exact (hinf (s T)).choose_spec T hge rfl
      let φ₀ : ℕ → ℕ := Nat.rec 0 fun _ prev ↦ (hstep (prev + 1) (s prev)).choose
      have hφ₀_mono : StrictMono φ₀ := strictMono_nat_of_lt_succ fun m ↦
        Nat.lt_of_succ_le (hstep (φ₀ m + 1) (s (φ₀ m))).choose_spec.1
      have hsφ₀_mono : StrictMono (s ∘ φ₀) := strictMono_nat_of_lt_succ fun m ↦
        (hstep (φ₀ m + 1) (s (φ₀ m))).choose_spec.2
      obtain ⟨φ₁, hφ₁_mono, hcase⟩ := hnorm (s ∘ φ₀) hsφ₀_mono
      have hG_eq : ∀ k, G (ψ ((φ₀ ∘ φ₁) k)) = F ((s ∘ φ₀) (φ₁ k)) := fun k ↦ by
        dsimp [s, Function.comp]
        rw [hidx (ψ (φ₀ (φ₁ k)))]
      refine ⟨φ₀ ∘ φ₁, hφ₀_mono.comp hφ₁_mono, ?_⟩
      simp_rw [hG_eq]
      exact hcase

/-- `Complex.IsNormalFamilyOn` is invariant under shifting the sequence index by `T₀ : ℕ`. -/
theorem isNormalFamilyOn_iff_shift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (F : ℕ → E → ℂ) (U : Set E) (T₀ : ℕ) :
    Complex.IsNormalFamilyOn F U ↔ Complex.IsNormalFamilyOn (fun t ↦ F (t + T₀)) U := by
  refine ⟨fun hF ↦ hF.comp_strictMono fun _ _ hab ↦ Nat.add_lt_add_right hab T₀, ?_⟩
  intro hshift ψ hψ
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (hψ.tendsto_atTop.eventually (eventually_ge_atTop T₀))
  let ψ' : ℕ → ℕ := fun k ↦ ψ (k + K₀) - T₀
  have hψ'_eq : ∀ k, ψ' k + T₀ = ψ (k + K₀) :=
    fun k ↦ Nat.sub_add_cancel (hK₀ (k + K₀) (Nat.le_add_left K₀ k))
  have hψ' : StrictMono ψ' := fun a b hab ↦
    Nat.lt_of_add_lt_add_right
      (by rw [hψ'_eq, hψ'_eq]; exact hψ (Nat.add_lt_add_right hab K₀))
  obtain ⟨φ, hφ, hcase⟩ := hshift ψ' hψ'
  refine ⟨fun k ↦ φ k + K₀, fun _ _ hab ↦ Nat.add_lt_add_right (hφ hab) K₀, ?_⟩
  simpa [hψ'_eq] using hcase

private lemma rescaled_differentiableOn {n : ℕ} {φ : ℝ → ℝ} {f : EuclideanSpace ℂ (Fin n) → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) {a : ℕ → EuclideanSpace ℂ (Fin n)} {T₀ : ℕ}
    (hT₀ : ∀ t ≥ T₀, ∀ w ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1,
      a t + (1 / (φ ‖a t‖ : ℂ)) • w ∈ Metric.ball 0 1) (t : ℕ) :
    DifferentiableOn ℂ (fun w ↦ f (a (t + T₀) + (1 / (φ ‖a (t + T₀)‖ : ℂ)) • w))
      (Metric.ball 0 1) := fun w hw ↦ by
  have hz := hT₀ (t + T₀) (Nat.le_add_left T₀ t) w hw
  have hfat : DifferentiableAt ℂ f _ := (hf _ hz).differentiableAt (isOpen_ball.mem_nhds hz)
  have haff : DifferentiableAt ℂ (fun u : EuclideanSpace ℂ (Fin n) ↦
      a (t + T₀) + (1 / (φ ‖a (t + T₀)‖ : ℂ)) • u) w :=
    (differentiableAt_id.const_smul (1 / (φ ‖a (t + T₀)‖ : ℂ))).const_add _
  exact (hfat.comp w haff).differentiableWithinAt

/-- Rescaling characterization of `φ`-normality: a holomorphic function `f` on `ball 0 1 ⊆ ℂⁿ` is
`φ`-normal for a smoothly increasing weight `φ` if and only if for every `a : ℕ → ball 0 1` with
`‖a t‖ → 1`, the rescaled sequence `w ↦ f (a t + (φ ‖a t‖)⁻¹ • w)` is normal on `ball 0 1`. -/
theorem phiNormal_iff_rescaled_normal {n : ℕ} {φ : ℝ → ℝ}
    (hφ : IsSmoothlyIncreasing (n := n) φ) {f : EuclideanSpace ℂ (Fin n) → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) :
    IsPhiNormal φ f ↔
      ∀ a : ℕ → EuclideanSpace ℂ (Fin n),
        (∀ t, a t ∈ Metric.ball 0 1) → Tendsto (fun t ↦ ‖a t‖) atTop (𝓝 1) →
        Complex.IsNormalFamilyOn (fun t w ↦ f (a t + (1 / (φ ‖a t‖ : ℂ)) • w))
          (Metric.ball 0 1) := by
  constructor
  · rintro ⟨_, M, hM⟩ a ha ha_lim
    obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (hφ.1.eventually_mem_ball ha ha_lim 1)
    rw [isNormalFamilyOn_iff_shift _ _ T₀]
    have hdiff := fun t ↦ rescaled_differentiableOn hf hT₀ t
    refine Complex.isNormalFamilyOn_of_bounded_sphericalDeriv isOpen_ball
      (convex_ball 0 1).isPreconnected hdiff fun K hKU hK ↦ ?_
    rcases K.eq_empty_or_nonempty with rfl | _
    · exact ⟨0, fun _ _ hx ↦ hx.elim⟩
    obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp
      (Metric.tendstoUniformlyOn_iff.mp (hφ.1.2.2 a ha ha_lim K hK) 1 one_pos)
    have hbound : ∀ t : ℕ, ∃ B : ℝ, ∀ w ∈ K,
        Complex.sphericalDeriv
          (fun u ↦ f (a (t + T₀) + (1 / (φ ‖a (t + T₀)‖ : ℂ)) • u)) w ≤ B := by
      intro t
      obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn
        ((Complex.continuousOn_sphericalDeriv isOpen_ball (hdiff t)).mono hKU)
      exact ⟨B, fun w hw ↦ (le_abs_self _).trans (hB w hw)⟩
    choose B hB using hbound
    refine ⟨max (max M 0 * 2) (∑ t ∈ Finset.range T₁, max (B t) 0), fun t w hw ↦ ?_⟩
    by_cases ht : t + T₀ < T₁
    · refine (hB t w hw).trans (((le_max_left (B t) 0).trans ?_).trans (le_max_right _ _))
      exact Finset.single_le_sum (f := fun s ↦ max (B s) 0) (fun _ _ ↦ le_max_right _ _)
        (Finset.mem_range.mpr (lt_of_le_of_lt (Nat.le_add_right t T₀) ht))
    · have hz := hT₀ (t + T₀) (Nat.le_add_left T₀ t) w (hKU hw)
      have hfat : DifferentiableAt ℂ f _ := (hf _ hz).differentiableAt (isOpen_ball.mem_nhds hz)
      have hφa : 0 < φ ‖a (t + T₀)‖ :=
        hφ.1.1 _ ⟨norm_nonneg _, mem_ball_zero_iff.mp (ha _)⟩
      have hφz : 0 < φ ‖a (t + T₀) + (1 / (φ ‖a (t + T₀)‖ : ℂ)) • w‖ :=
        hφ.1.1 _ ⟨norm_nonneg _, mem_ball_zero_iff.mp hz⟩
      have hnc : ‖(1 / (φ ‖a (t + T₀)‖ : ℂ))‖ = 1 / φ ‖a (t + T₀)‖ := by
        rw [one_div, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hφa, one_div]
      have hsph := Complex.sphericalDeriv_comp_affine (1 / (φ ‖a (t + T₀)‖ : ℂ)) hfat
      rw [hnc] at hsph
      have hdist : dist (1 : ℝ)
          (φ ‖a (t + T₀) + (1 / (φ ‖a (t + T₀)‖ : ℂ)) • w‖ / φ ‖a (t + T₀)‖) < 1 :=
        hT₁ (t + T₀) (Nat.le_of_not_lt ht) w hw
      have hrat : φ ‖a (t + T₀) + (1 / (φ ‖a (t + T₀)‖ : ℂ)) • w‖ / φ ‖a (t + T₀)‖ ≤ 2 := by
        rw [Real.dist_eq, abs_lt] at hdist; linarith
      let z := a (t + T₀) + (1 / (φ ‖a (t + T₀)‖ : ℂ)) • w
      have hφz' : 0 < φ ‖z‖ := hφz
      have h1 : Complex.sphericalDeriv f z / φ ‖z‖ ≤ max M 0 :=
        (hM z hz).trans (le_max_left M 0)
      have heq : (1 / φ ‖a (t + T₀)‖) * Complex.sphericalDeriv f z =
          (Complex.sphericalDeriv f z / φ ‖z‖) * (φ ‖z‖ / φ ‖a (t + T₀)‖) := by
        field_simp [hφa.ne', hφz'.ne']
      rw [hsph]
      change (1 / φ ‖a (t + T₀)‖) * Complex.sphericalDeriv f z ≤ max (max M 0 * 2) _
      rw [heq]
      exact (mul_le_mul h1 hrat (div_nonneg hφz.le hφa.le) (le_max_right M 0)).trans
        (le_max_left _ _)
  · intro hnorm
    refine ⟨hf, ?_⟩
    by_contra hnot
    push Not at hnot
    choose a ha ha_gt using fun t : ℕ ↦ hnot ((t : ℝ) + 1)
    have ha_lim : Tendsto (fun t ↦ ‖a t‖) atTop (𝓝 1) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      by_cases hε1 : 1 < ε
      · refine ⟨0, fun t _ ↦ ?_⟩
        rw [Real.dist_eq, abs_lt]
        have hlt : ‖a t‖ < 1 := mem_ball_zero_iff.mp (ha t)
        constructor <;> linarith [norm_nonneg (a t)]
      · push Not at hε1
        let r : ℝ := 1 - ε / 2
        have hcb : Metric.closedBall (0 : EuclideanSpace ℂ (Fin n)) r ⊆ Metric.ball 0 1 :=
          closedBall_subset_ball (by dsimp [r]; linarith)
        obtain ⟨C, hC⟩ :=
          (isCompact_closedBall (0 : EuclideanSpace ℂ (Fin n)) r).exists_bound_of_continuousOn
            ((Complex.continuousOn_sphericalDeriv isOpen_ball hf).mono hcb)
        obtain ⟨hφ0, hφ_lb⟩ := hφ.pos_lower_bound
        obtain ⟨N, hN⟩ := exists_nat_gt (max C 0 / φ 0)
        refine ⟨N, fun t ht ↦ ?_⟩
        have hnot_cb : ¬ a t ∈ Metric.closedBall (0 : EuclideanSpace ℂ (Fin n)) r := fun hmem ↦ by
          have h1 : Complex.sphericalDeriv f (a t) ≤ max C 0 :=
            ((le_abs_self _).trans (hC (a t) hmem)).trans (le_max_left C 0)
          have h2 : φ 0 ≤ φ ‖a t‖ :=
            hφ_lb ‖a t‖ ⟨norm_nonneg _, mem_ball_zero_iff.mp (ha t)⟩
          have h3 : Complex.sphericalDeriv f (a t) / φ ‖a t‖ ≤ max C 0 / φ 0 :=
            div_le_div₀ (le_max_right C 0) h1 hφ0 h2
          have hNt : (N : ℝ) ≤ t := Nat.cast_le.mpr ht
          linarith [ha_gt t]
        rw [mem_closedBall_zero_iff, not_le] at hnot_cb
        dsimp [r] at hnot_cb
        have hlt : ‖a t‖ < 1 := mem_ball_zero_iff.mp (ha t)
        rw [Real.dist_eq, abs_lt]; constructor <;> linarith
    obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (hφ.1.eventually_mem_ball ha ha_lim 1)
    have hshift := (isNormalFamilyOn_iff_shift _ _ T₀).mp (hnorm a ha ha_lim)
    obtain ⟨B, hB⟩ := Complex.bounded_sphericalDeriv_of_isNormalFamilyOn isOpen_ball
      (fun t ↦ rescaled_differentiableOn hf hT₀ t) hshift {(0 : EuclideanSpace ℂ (Fin n))}
      (singleton_subset_iff.mpr (mem_ball_self zero_lt_one)) isCompact_singleton
    obtain ⟨t, ht⟩ := exists_nat_gt B
    have hz : a (t + T₀) ∈ Metric.ball 0 1 := ha (t + T₀)
    have hfat : DifferentiableAt ℂ f (a (t + T₀) + (1 / (φ ‖a (t + T₀)‖ : ℂ)) • 0) := by
      simpa using (hf _ hz).differentiableAt (isOpen_ball.mem_nhds hz)
    have hφa : 0 < φ ‖a (t + T₀)‖ := hφ.1.1 _ ⟨norm_nonneg _, mem_ball_zero_iff.mp hz⟩
    have hsph := Complex.sphericalDeriv_comp_affine (1 / (φ ‖a (t + T₀)‖ : ℂ)) hfat
    have hnc : ‖(1 / (φ ‖a (t + T₀)‖ : ℂ))‖ = 1 / φ ‖a (t + T₀)‖ := by
      rw [one_div, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hφa, one_div]
    simp only [smul_zero, add_zero, hnc, one_div_mul_eq_div] at hsph
    have hle := hB t 0 (mem_singleton 0)
    change Complex.sphericalDeriv
        (fun w ↦ f (a (t + T₀) + (1 / (φ ‖a (t + T₀)‖ : ℂ)) • w)) 0 ≤ B at hle
    rw [hsph] at hle
    have hcast : (t : ℝ) ≤ ((t + T₀ : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right t T₀
    linarith [ha_gt (t + T₀)]

end Lemma2_1

/-! ### 3. Multivariate Hurwitz Theorem and Holomorphic Roots (Lemma 2.3) -/

section HurwitzAndRoots

/-- Multivariate Hurwitz dichotomy: a locally uniform limit of nonvanishing holomorphic functions
on an open preconnected subset `U` of a complex normed space is either everywhere nonvanishing or
identically zero on `U`. -/
theorem hurwitz_domain {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U : Set E} (hU : IsOpen U) (hconn : IsPreconnected U)
    {F : ℕ → E → ℂ} {f : E → ℂ} (hF : ∀ t, DifferentiableOn ℂ (F t) U)
    (hconv : TendstoLocallyUniformlyOn F f atTop U)
    (hnz : ∀ t, ∀ z ∈ U, F t z ≠ 0) :
    (∀ z ∈ U, f z ≠ 0) ∨ (∀ z ∈ U, f z = 0) :=
  Complex.hurwitz_forall_ne_or_forall_eq_zero hU hconn (Eventually.of_forall hF) hconv
    (Eventually.of_forall hnz).frequently

/-- Multivariate Hurwitz value approximation on an open preconnected domain: if `F t` are
holomorphic on `U` and converge locally uniformly to `f`, `f` is not constantly `v` on `U`, and
`f z₀ = v`, then for every `ε > 0`, eventually `F t` takes the value `v` in `U ∩ ball z₀ ε`. -/
theorem hurwitz_eventually_exists_eq_domain {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U : Set E} (hU : IsOpen U) (hconn : IsPreconnected U)
    {F : ℕ → E → ℂ} {f : E → ℂ} (hF : ∀ t, DifferentiableOn ℂ (F t) U)
    (hconv : TendstoLocallyUniformlyOn F f atTop U)
    {v : ℂ} {z₀ : E} (hz₀ : z₀ ∈ U) (hfz₀ : f z₀ = v) (hnc : ¬ ∀ z ∈ U, f z = v)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in atTop, ∃ z ∈ U ∩ Metric.ball z₀ ε, F t z = v :=
  Complex.hurwitz_eventually_exists_eq hU hconn (Eventually.of_forall hF) hconv hz₀ hfz₀ hnc hε

/-- Every zero-free holomorphic function `g : E → ℂ` on a simply connected open subset `U` of a
locally path-connected complex normed space admits a holomorphic `m`-th root (`m ≠ 0`) on `U`. -/
theorem exists_differentiableOn_pow_eq_of_isSimplyConnected
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [LocallyPathConnectedSpace E]
    {U : Set E} (hUc : IsSimplyConnected U) (hUo : IsOpen U) {g : E → ℂ}
    (hg : DifferentiableOn ℂ g U) (hU₀ : ∀ z ∈ U, g z ≠ 0) {m : ℕ} (hm : m ≠ 0) :
    ∃ f : E → ℂ, DifferentiableOn ℂ f U ∧ ∀ z ∈ U, f z ^ m = g z := by
  have h0 : (0 : ℂ) ∉ g '' U := by rintro ⟨z, hz, hgz⟩; exact hU₀ z hz hgz
  obtain ⟨L, hLc, hLeq⟩ := Complex.exists_continuousOn_eqOn_exp_comp hUc hUo hg.continuousOn h0
  have hLd : DifferentiableOn ℂ L U := fun z₀ hz₀ ↦ by
    have hstrip : ∀ᶠ z in 𝓝 z₀, |(L z - L z₀).im| < Real.pi :=
      ((continuous_abs.comp Complex.continuous_im).continuousAt.comp
        ((hLc.continuousAt (hUo.mem_nhds hz₀)).sub continuousAt_const))
        (Iio_mem_nhds (by simp [Real.pi_pos]))
    have hev : L =ᶠ[𝓝 z₀] fun z ↦ L z₀ + Complex.log (g z / Complex.exp (L z₀)) := by
      filter_upwards [hstrip, hUo.mem_nhds hz₀] with z hz hzU
      have hgz : g z = Complex.exp (L z) := (hLeq hzU).symm
      rw [hgz, ← Complex.exp_sub,
        Complex.log_exp (by linarith [(abs_lt.mp hz).1]) (abs_lt.mp hz).2.le]
      ring
    have hslit : g z₀ / Complex.exp (L z₀) ∈ Complex.slitPlane := by
      rw [← hLeq hz₀, Function.comp_apply, div_self (Complex.exp_ne_zero _)]
      exact Complex.one_mem_slitPlane
    have hbr := (differentiableAt_const (L z₀)).add
      ((((hg z₀ hz₀).differentiableAt (hUo.mem_nhds hz₀)).mul_const
        (Complex.exp (L z₀))⁻¹).clog hslit)
    exact (hbr.congr_of_eventuallyEq hev).differentiableWithinAt
  refine ⟨fun z ↦ Complex.exp (L z / (m : ℂ)), fun z hz ↦
    Complex.differentiableAt_exp.comp_differentiableWithinAt z
      ((hLd z hz).mul_const ((m : ℂ)⁻¹)), fun z hz ↦ ?_⟩
  rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hm)]
  exact hLeq hz

end HurwitzAndRoots

/-! ### 4. Pang Scaling Function and Rescaling Helpers -/

section PangScaleAndHelpers

/-- The auxiliary monotone function `G ↦ G^(1 - p) + B^2 * G^(1 + p)` used in the Pang
rescaling construction for `-1 < p < 1`. -/
@[expose] noncomputable def pangFun (p B G : ℝ) : ℝ :=
  G ^ (1 - p) + B ^ 2 * G ^ (1 + p)

/-- Definitional formula for `pangFun`. -/
theorem pangFun_def (p B G : ℝ) : pangFun p B G = G ^ (1 - p) + B ^ 2 * G ^ (1 + p) :=
  rfl

/-- For `-1 < p < 1`, `pangFun p B` is strictly increasing on `[0, ∞)`. -/
theorem pangFun_strictMono {p : ℝ} (hp₁ : -1 < p) (hp₂ : p < 1) (B : ℝ) :
    StrictMonoOn (pangFun p B) (Set.Ici 0) := fun _ hx _ _ hxy ↦
  add_lt_add_of_lt_of_le (Real.rpow_lt_rpow hx hxy (by linarith))
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx hxy.le (by linarith)) (sq_nonneg B))

/-- Joint continuity of `(B, G) ↦ pangFun p B G` for `-1 < p < 1`. -/
theorem continuous_pangFun (p : ℝ) (hp₁ : -1 < p) (hp₂ : p < 1) :
    Continuous (fun q : ℝ × ℝ ↦ pangFun p q.1 q.2) :=
  (continuous_snd.rpow_const fun _ ↦ Or.inr (by linarith)).add
    ((continuous_fst.pow 2).mul (continuous_snd.rpow_const fun _ ↦ Or.inr (by linarith)))

private lemma exists_pangScale {p : ℝ} (hp₁ : -1 < p) (hp₂ : p < 1) (A B : ℝ) :
    ∃ G : ℝ, 0 ≤ G ∧ pangFun p B G = max A 0 := by
  have hcont : ContinuousOn (pangFun p B) (Set.Ici 0) :=
    ((continuous_pangFun p hp₁ hp₂).comp
      (Continuous.prodMk continuous_const continuous_id)).continuousOn
  have hzero : pangFun p B 0 = 0 := by
    simp [pangFun, Real.zero_rpow (by linarith : 1 - p ≠ 0),
      Real.zero_rpow (by linarith : 1 + p ≠ 0)]
  have htend : Tendsto (pangFun p B) atTop atTop :=
    tendsto_atTop_mono' atTop ((eventually_ge_atTop (0 : ℝ)).mono fun G hG ↦
      le_add_of_nonneg_right (mul_nonneg (sq_nonneg B) (Real.rpow_nonneg hG _)))
      (tendsto_rpow_atTop (by linarith : 0 < 1 - p))
  obtain ⟨M, hM0, hM⟩ :=
    ((eventually_ge_atTop (0 : ℝ)).and (htend.eventually (eventually_ge_atTop (max A 0)))).exists
  have hmem : max A 0 ∈ Set.Icc (pangFun p B 0) (pangFun p B M) := by
    rw [hzero]; exact ⟨le_max_right A 0, hM⟩
  obtain ⟨G, hG, hGeq⟩ := intermediate_value_Icc hM0 (hcont.mono Icc_subset_Ici_self) hmem
  exact ⟨G, hG.1, hGeq⟩

/-- The unique nonnegative root `G = pangScale hp₁ hp₂ A B` of
`G^(1 - p) + B^2 * G^(1 + p) = max A 0`. -/
noncomputable def pangScale {p : ℝ} (hp₁ : -1 < p) (hp₂ : p < 1) (A B : ℝ) : ℝ :=
  (exists_pangScale hp₁ hp₂ A B).choose

/-- `pangScale` is always nonnegative. -/
theorem pangScale_nonneg {p : ℝ} (hp₁ : -1 < p) (hp₂ : p < 1) (A B : ℝ) :
    0 ≤ pangScale hp₁ hp₂ A B :=
  (exists_pangScale hp₁ hp₂ A B).choose_spec.1

private lemma pangScale_eq_max_val {p : ℝ} (hp₁ : -1 < p) (hp₂ : p < 1) (A B : ℝ) :
    pangFun p B (pangScale hp₁ hp₂ A B) = max A 0 :=
  (exists_pangScale hp₁ hp₂ A B).choose_spec.2

/-- For `A ≥ 0`, `pangFun p B (pangScale hp₁ hp₂ A B) = A`. -/
theorem pangScale_eq {p : ℝ} (hp₁ : -1 < p) (hp₂ : p < 1) {A : ℝ} (hA : 0 ≤ A) (B : ℝ) :
    pangFun p B (pangScale hp₁ hp₂ A B) = A :=
  (pangScale_eq_max_val hp₁ hp₂ A B).trans (max_eq_left hA)

/-- Characterization of `pangScale hp₁ hp₂ A B ≤ G` via `pangFun`. -/
theorem pangScale_le_iff {p : ℝ} (hp₁ : -1 < p) (hp₂ : p < 1) {A : ℝ} (hA : 0 ≤ A)
    {B G : ℝ} (hG : 0 ≤ G) : pangScale hp₁ hp₂ A B ≤ G ↔ A ≤ pangFun p B G := by
  conv_rhs => rw [← pangScale_eq hp₁ hp₂ hA B]
  exact ((pangFun_strictMono hp₁ hp₂ B).le_iff_le (pangScale_nonneg hp₁ hp₂ A B) hG).symm

/-- Characterization of `G ≤ pangScale hp₁ hp₂ A B` via `pangFun`. -/
theorem le_pangScale_iff {p : ℝ} (hp₁ : -1 < p) (hp₂ : p < 1) {A : ℝ} (hA : 0 ≤ A)
    {B G : ℝ} (hG : 0 ≤ G) : G ≤ pangScale hp₁ hp₂ A B ↔ pangFun p B G ≤ A := by
  conv_rhs => rw [← pangScale_eq hp₁ hp₂ hA B]
  exact ((pangFun_strictMono hp₁ hp₂ B).le_iff_le hG (pangScale_nonneg hp₁ hp₂ A B)).symm

/-- For `A ≥ 0`, `pangScale hp₁ hp₂ A B > 0` iff `A > 0`. -/
theorem pangScale_pos_iff {p : ℝ} (hp₁ : -1 < p) (hp₂ : p < 1) {A : ℝ} (hA : 0 ≤ A)
    (B : ℝ) : 0 < pangScale hp₁ hp₂ A B ↔ 0 < A := by
  rw [lt_iff_not_ge, pangScale_le_iff hp₁ hp₂ hA le_rfl]
  have h0 : pangFun p B 0 = 0 := by
    simp [pangFun, Real.zero_rpow (by linarith : 1 - p ≠ 0),
      Real.zero_rpow (by linarith : 1 + p ≠ 0)]
  rw [h0, ← lt_iff_not_ge]

private lemma pangScale_eq_max {p : ℝ} (hp₁ : -1 < p) (hp₂ : p < 1) (A B : ℝ) :
    pangScale hp₁ hp₂ A B = pangScale hp₁ hp₂ (max A 0) B := by
  have h1 := pangScale_eq_max_val hp₁ hp₂ A B
  have h2 := pangScale_eq hp₁ hp₂ (le_max_right A 0) B
  exact (pangFun_strictMono hp₁ hp₂ B).injOn (pangScale_nonneg hp₁ hp₂ A B)
    (pangScale_nonneg hp₁ hp₂ (max A 0) B) (h1.trans h2.symm)

/-- Joint continuity of `(A, B) ↦ pangScale hp₁ hp₂ A B` for `-1 < p < 1`. -/
theorem continuous_pangScale {p : ℝ} (hp₁ : -1 < p) (hp₂ : p < 1) :
    Continuous (fun q : ℝ × ℝ ↦ pangScale hp₁ hp₂ q.1 q.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨A₀, B₀⟩
  rw [Metric.continuousAt_iff]
  intro ε hε
  let G₀ := pangScale hp₁ hp₂ A₀ B₀
  have hG₀ : 0 ≤ G₀ := pangScale_nonneg hp₁ hp₂ A₀ B₀
  have hG₀_eq : pangFun p B₀ G₀ = max A₀ 0 := pangScale_eq_max_val hp₁ hp₂ A₀ B₀
  have hmax_cont : ContinuousAt (fun q : ℝ × ℝ ↦ max q.1 0) (A₀, B₀) :=
    (continuous_fst.max continuous_const).continuousAt
  have hup_lt : 0 < pangFun p B₀ (G₀ + ε / 2) - max A₀ 0 := by
    have hlt := pangFun_strictMono hp₁ hp₂ B₀ (Set.mem_Ici.mpr hG₀)
      (Set.mem_Ici.mpr (show (0 : ℝ) ≤ G₀ + ε / 2 by linarith))
      (show G₀ < G₀ + ε / 2 by linarith)
    rw [hG₀_eq] at hlt
    linarith
  have hup_cont :
      ContinuousAt (fun q : ℝ × ℝ ↦ pangFun p q.2 (G₀ + ε / 2) - max q.1 0) (A₀, B₀) :=
    ((continuous_pangFun p hp₁ hp₂).comp
      (continuous_snd.prodMk continuous_const)).continuousAt.sub hmax_cont
  have hup_ev := hup_cont.eventually (lt_mem_nhds hup_lt)
  have hlo_ev : ∀ᶠ q in 𝓝 (A₀, B₀), G₀ - ε < pangScale hp₁ hp₂ q.1 q.2 := by
    by_cases hG₀_pos : G₀ = 0
    · exact Eventually.of_forall fun q ↦ by linarith [pangScale_nonneg hp₁ hp₂ q.1 q.2]
    · have hG₀p : 0 < G₀ := lt_of_le_of_ne hG₀ (Ne.symm hG₀_pos)
      let G₁ := max 0 (G₀ - ε / 2)
      have hG₁_nn : 0 ≤ G₁ := le_max_left _ _
      have hlo_lt : 0 < max A₀ 0 - pangFun p B₀ G₁ := by
        have hlt := pangFun_strictMono hp₁ hp₂ B₀ (Set.mem_Ici.mpr hG₁_nn)
          (Set.mem_Ici.mpr hG₀) (max_lt hG₀p (by linarith))
        rw [hG₀_eq] at hlt
        linarith
      have hlo_cont :
          ContinuousAt (fun q : ℝ × ℝ ↦ max q.1 0 - pangFun p q.2 G₁) (A₀, B₀) :=
        hmax_cont.sub ((continuous_pangFun p hp₁ hp₂).comp
          (continuous_snd.prodMk continuous_const)).continuousAt
      filter_upwards [hlo_cont.eventually (lt_mem_nhds hlo_lt)] with q hq
      have hle_max : pangFun p q.2 G₁ < max q.1 0 := by linarith
      have hlt_sc : G₁ < pangScale hp₁ hp₂ q.1 q.2 := by
        rw [pangScale_eq_max, lt_iff_not_ge, pangScale_le_iff hp₁ hp₂ (le_max_right _ _) hG₁_nn]
        linarith
      exact lt_of_le_of_lt (le_trans (by linarith) (le_max_right 0 (G₀ - ε / 2))) hlt_sc
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (hup_ev.and hlo_ev)
  refine ⟨δ, hδ, fun {q} hq ↦ ?_⟩
  obtain ⟨hq_up, hq_lo⟩ := hball hq
  have hsc_lt : pangScale hp₁ hp₂ q.1 q.2 ≤ G₀ + ε / 2 := by
    rw [pangScale_eq_max, pangScale_le_iff hp₁ hp₂ (le_max_right _ _) (by linarith)]
    linarith
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- Lower bound `(A / (1 + B^2))^(1/2) ≤ pangScale hp₁ hp₂ A B` whenever `A / (1 + B^2) ≥ 1`. -/
theorem pangScale_ge_sqrt_div {p : ℝ} (hp₁ : -1 < p) (hp₂ : p < 1) {A B : ℝ}
    (hA : 0 ≤ A) (hge : 1 ≤ A / (1 + B ^ 2)) :
    (A / (1 + B ^ 2)) ^ (1 / 2 : ℝ) ≤ pangScale hp₁ hp₂ A B := by
  let G := (A / (1 + B ^ 2)) ^ (1 / 2 : ℝ)
  have hG1 : 1 ≤ G := Real.one_le_rpow hge (by norm_num)
  have hG2 : G ^ (2 : ℝ) = A / (1 + B ^ 2) := by
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (by norm_num), Real.rpow_one]
  rw [le_pangScale_iff hp₁ hp₂ hA (by positivity)]
  calc
    pangFun p B G = G ^ (1 - p) + B ^ 2 * G ^ (1 + p) := rfl
    _ ≤ G ^ (2 : ℝ) + B ^ 2 * G ^ (2 : ℝ) := add_le_add
      (Real.rpow_le_rpow_of_exponent_le hG1 (by linarith))
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hG1 (by linarith))
        (sq_nonneg B))
    _ = (1 + B ^ 2) * (A / (1 + B ^ 2)) := by rw [hG2]; ring
    _ = A := mul_div_cancel₀ A (by positivity)

/-- Algebraic identity expressing the Pang-rescaled spherical derivative via `pangFun`. -/
theorem pangScale_sphericalDeriv_eq {p ρ A B : ℝ} (hρ : 0 < ρ) :
    ρ ^ (1 - p) * A / (1 + (ρ ^ (-p) * B) ^ 2) = A / pangFun p B ρ⁻¹ := by
  have h1 : ρ ^ (1 - p) = ρ / ρ ^ p := (Real.rpow_sub hρ 1 p).trans (by rw [Real.rpow_one])
  have h2 : ρ ^ (-p) = (ρ ^ p)⁻¹ := Real.rpow_neg hρ.le p
  have h3 : ρ⁻¹ ^ (1 - p) = (ρ ^ p) / ρ := by
    rw [Real.inv_rpow hρ.le, Real.rpow_sub hρ 1 p, Real.rpow_one, inv_div]
  have h4 : ρ⁻¹ ^ (1 + p) = (ρ * ρ ^ p)⁻¹ := by
    rw [Real.inv_rpow hρ.le, Real.rpow_add hρ 1 p, Real.rpow_one]
  have hρp : ρ ^ p ≠ 0 := (Real.rpow_pos_of_pos hρ p).ne'
  rw [pangFun, h1, h2, h3, h4]
  field_simp [hρ.ne', hρp]

/-- Uniform spherical-derivative bound from `pangScale hp₁ hp₂ A B ≤ c * G`. -/
theorem pangScale_sphericalDeriv_le {p : ℝ} (hp₁ : -1 < p) (hp₂ : p < 1) (A B c G : ℝ)
    (hA : 0 ≤ A) (hc : 0 ≤ c) (hG : 0 < G) (hle : pangScale hp₁ hp₂ A B ≤ c * G) :
    A / pangFun p B G ≤ max (c ^ (1 - p)) (c ^ (1 + p)) := by
  have hA_le : A ≤ pangFun p B (c * G) :=
    (pangScale_le_iff hp₁ hp₂ hA (mul_nonneg hc hG.le)).mp hle
  have h1 : (c * G) ^ (1 - p) = c ^ (1 - p) * G ^ (1 - p) := Real.mul_rpow hc hG.le
  have h2 : (c * G) ^ (1 + p) = c ^ (1 + p) * G ^ (1 + p) := Real.mul_rpow hc hG.le
  have hden : 0 < pangFun p B G :=
    add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos hG _)
      (mul_nonneg (sq_nonneg B) (Real.rpow_nonneg hG.le _))
  rw [div_le_iff₀ hden]
  calc
    A ≤ c ^ (1 - p) * G ^ (1 - p) + B ^ 2 * (c ^ (1 + p) * G ^ (1 + p)) := by
      simpa [pangFun, h1, h2] using hA_le
    _ ≤ max (c ^ (1 - p)) (c ^ (1 + p)) * G ^ (1 - p) +
        B ^ 2 * (max (c ^ (1 - p)) (c ^ (1 + p)) * G ^ (1 + p)) := by
      gcongr; exacts [le_max_left _ _, le_max_right _ _]
    _ = max (c ^ (1 - p)) (c ^ (1 + p)) * pangFun p B G := by rw [pangFun]; ring

/-- A sequence of holomorphic functions on `ball 0 1` whose spherical derivative at `0` equals `1`
cannot diverge uniformly to `∞` on compact subsets of `E`. -/
theorem not_diverge_univ_of_sphericalDeriv_origin_one {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [ProperSpace E] {G : ℕ → E → ℂ}
    (hG_diff : ∀ᶠ k in atTop, DifferentiableOn ℂ (G k) (Metric.ball (0 : E) 1))
    (hG_sph0 : ∀ k, Complex.sphericalDeriv (G k) 0 = 1)
    (hdiv : ∀ M : ℝ, ∀ K : Set E, IsCompact K → ∀ᶠ k in atTop, ∀ z ∈ K, M ≤ ‖G k z‖) :
    False := by
  obtain ⟨k, hGk, hk4⟩ :=
    (hG_diff.and (hdiv 4 (Metric.closedBall 0 1) (isCompact_closedBall 0 1))).exists
  have hnz : ∀ y ∈ Metric.ball (0 : E) 1, G k y ≠ 0 := fun y hy hz ↦ by
    have h4 := hk4 y (ball_subset_closedBall hy); rw [hz, norm_zero] at h4; linarith
  have hcauchy : ‖fderiv ℂ (fun y ↦ (G k y)⁻¹) 0‖ ≤ 2 * ((4 : ℝ)⁻¹) / 1 :=
    TauCeti.norm_fderiv_le_of_forall_mem_ball_norm_le
      (fun y hy ↦ (hGk y hy).inv (hnz y hy)) one_pos fun y hy ↦ by
        rw [norm_inv]; exact inv_anti₀ (by norm_num) (hk4 y (ball_subset_closedBall hy))
  have h0 : (0 : E) ∈ Metric.ball (0 : E) 1 := mem_ball_self one_pos
  have hG0 := (hGk 0 h0).differentiableAt (isOpen_ball.mem_nhds h0)
  have hinv : HasFDerivAt (fun y ↦ (G k y)⁻¹)
      ((ContinuousLinearMap.toSpanSingleton ℂ (-(G k 0 ^ 2)⁻¹)).comp (fderiv ℂ (G k) 0)) 0 :=
    (hasFDerivAt_inv (hnz 0 h0)).comp 0 hG0.hasFDerivAt
  have hclm : (ContinuousLinearMap.toSpanSingleton ℂ (-(G k 0 ^ 2)⁻¹)).comp
      (fderiv ℂ (G k) 0) = (-(G k 0 ^ 2)⁻¹) • fderiv ℂ (G k) 0 := by
    ext v; simp [smul_eq_mul, mul_comm]
  have hnorm_inv : ‖fderiv ℂ (fun y ↦ (G k y)⁻¹) 0‖ =
      (1 + ‖G k 0‖⁻¹ ^ 2) * Complex.sphericalDeriv (G k) 0 := by
    rw [hinv.fderiv, hclm, norm_smul, norm_neg, norm_inv, norm_pow, Complex.sphericalDeriv_def]
    have hpos : 0 < ‖G k 0‖ := norm_pos_iff.mpr (hnz 0 h0)
    have hden : 1 + ‖G k 0‖ ^ 2 ≠ 0 := by positivity
    field_simp [hpos.ne', hden]; ring
  rw [hG_sph0 k, mul_one] at hnorm_inv
  linarith [sq_nonneg ‖G k 0‖⁻¹]

/-- Uniformly bounded holomorphic functions on `ball 0 R` have uniformly bounded spherical
derivatives on every compact subset of `ball 0 R`. -/
theorem sphericalDeriv_bounded_of_norm_bounded {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {F : ℕ → E → ℂ} {R M : ℝ}
    (hF : ∀ t, DifferentiableOn ℂ (F t) (Metric.ball 0 R))
    (hbd : ∀ t, ∀ z ∈ Metric.ball (0 : E) R, ‖F t z‖ ≤ M) :
    ∀ K ⊆ Metric.ball (0 : E) R, IsCompact K →
      ∃ B : ℝ, ∀ t, ∀ z ∈ K, Complex.sphericalDeriv (F t) z ≤ B := by
  intro K hKU hK
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨0, fun _ _ hx ↦ hx.elim⟩
  obtain ⟨z₀, hz₀, hmax⟩ := hK.exists_isMaxOn hKne continuous_norm.continuousOn
  have hd : 0 < R - ‖z₀‖ := sub_pos.mpr (mem_ball_zero_iff.mp (hKU hz₀))
  refine ⟨2 * max M 0 / (R - ‖z₀‖), fun t z hz ↦ ?_⟩
  have hsub : Metric.ball z (R - ‖z₀‖) ⊆ Metric.ball (0 : E) R := fun w hw ↦ by
    rw [mem_ball, dist_eq_norm] at hw; rw [mem_ball_zero_iff]
    calc ‖w‖ = ‖(w - z) + z‖ := by congr 1; abel
      _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
      _ < (R - ‖z₀‖) + ‖z₀‖ := add_lt_add_of_lt_of_le hw (hmax hz)
      _ = R := by ring
  have hcauchy := TauCeti.norm_fderiv_le_of_forall_mem_ball_norm_le ((hF t).mono hsub) hd
    fun w hw ↦ (hbd t w (hsub hw)).trans (le_max_left M 0)
  rw [Complex.sphericalDeriv_def]
  exact (div_le_self (norm_nonneg _) (by linarith [sq_nonneg ‖F t z‖])).trans hcauchy

/-- Every real sequence that is not bounded above admits a strictly increasing subsequence
satisfying `m + 1 ≤ g (ψ m)` for all `m`. -/
theorem exists_strictMono_of_unbounded {g : ℕ → ℝ} (hunb : ¬ ∃ C : ℝ, ∀ t, g t ≤ C) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ m : ℕ, (m : ℝ) + 1 ≤ g (ψ m) := by
  have hstep : ∀ N : ℕ, ∀ C : ℝ, ∃ t ≥ N, C ≤ g t := fun N C ↦ by
    by_contra hnone; push Not at hnone; apply hunb
    refine ⟨max C (∑ t ∈ Finset.range N, max (g t) 0), fun t ↦ ?_⟩
    by_cases ht : t < N
    · exact ((le_max_left _ _).trans (Finset.single_le_sum (f := fun s ↦ max (g s) 0)
        (fun _ _ ↦ le_max_right _ _) (Finset.mem_range.mpr ht))).trans (le_max_right _ _)
    · exact (hnone t (Nat.le_of_not_lt ht)).le.trans (le_max_left _ _)
  let build : ℕ → ℕ :=
    Nat.rec (hstep 0 1).choose fun m prev ↦ (hstep (prev + 1) (m + 2)).choose
  have hspec : ∀ m : ℕ, (m : ℝ) + 1 ≤ g (build m) := fun m ↦ by
    induction m with
    | zero => simpa [build] using (hstep 0 1).choose_spec.2
    | succ m _ =>
      simpa [build, Nat.cast_add, add_assoc, one_add_one_eq_two] using
        (hstep (build m + 1) (m + 2)).choose_spec.2
  exact ⟨build, strictMono_nat_of_lt_succ fun m ↦
    Nat.lt_of_succ_le (hstep (build m + 1) (m + 2)).choose_spec.1, hspec⟩

/-- Elementary upper bound `Real.exp x ≤ 1 + 2 * x` on `[0, 1/2]`. -/
theorem exp_le_one_add_two_mul {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1 / 2) :
    Real.exp x ≤ 1 + 2 * x := by
  have h1 : 0 < 1 - x := by linarith
  have hexp : Real.exp x ≤ (1 - x)⁻¹ := by
    rw [← inv_inv (Real.exp x), ← Real.exp_neg]
    exact inv_anti₀ h1 (by linarith [Real.add_one_le_exp (-x)])
  exact hexp.trans ((inv_le_iff_one_le_mul₀ h1).mpr (by nlinarith))

private lemma tendstoLocallyUniformlyOn_shift_univ {E : Type*} [NormedAddCommGroup E]
    [ProperSpace E] {h_seq : ℕ → E → ℂ} {h : E → ℂ} {u : ℕ → E}
    (hconv : TendstoLocallyUniformlyOn h_seq h atTop Set.univ)
    (hcont : Continuous h) (hu : Tendsto u atTop (𝓝 0)) :
    TendstoLocallyUniformlyOn (fun m w ↦ h_seq m (w + u m)) h atTop Set.univ := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ] at hconv ⊢
  intro K _ hK
  rcases K.eq_empty_or_nonempty with rfl | _
  · simp [TendstoUniformlyOn]
  obtain ⟨M, hM⟩ := hK.isBounded.subset_closedBall (0 : E)
  let K' : Set E := Metric.closedBall 0 (max M 0 + 1)
  have hK' : IsCompact K' := isCompact_closedBall 0 (max M 0 + 1)
  have hunif := Metric.tendstoUniformlyOn_iff.mp (hconv K' (subset_univ _) hK')
  have huc := hK'.uniformContinuousOn_of_continuous hcont.continuousOn
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 2) (half_pos hε)
  have hu_lt : ∀ᶠ m in atTop, ‖u m‖ < min δ 1 :=
    (by simpa using hu.norm : Tendsto (fun m ↦ ‖u m‖) atTop (𝓝 0)).eventually
      (gt_mem_nhds (lt_min hδ zero_lt_one))
  filter_upwards [hunif (ε / 2) (half_pos hε), hu_lt] with m hm hum w hw
  have hwM : ‖w‖ ≤ M := mem_closedBall_zero_iff.mp (hM hw)
  have hwK' : w ∈ K' := mem_closedBall_zero_iff.mpr (by linarith [le_max_left M 0])
  have hwuK' : w + u m ∈ K' := mem_closedBall_zero_iff.mpr <|
    (norm_add_le w (u m)).trans (by linarith [le_max_left M 0, hum.le, min_le_right δ 1])
  have hd1 : dist (h w) (h (w + u m)) < ε / 2 := by
    rw [dist_comm]
    refine hδ_uc (w + u m) hwuK' w hwK' ?_
    simpa [dist_eq_norm, add_sub_cancel_left] using hum.trans_le (min_le_left δ 1)
  exact (dist_triangle (h w) (h (w + u m)) (h_seq m (w + u m))).trans_lt
    (by linarith [hm (w + u m) hwuK'])

end PangScaleAndHelpers

/-! ### 5. Multivariate Zalcman--Pang Lemma (Lemma 2.2) -/

section Lemma2_2

/-- Multivariate Zalcman--Pang rescaling lemma on the unit ball: if
`F : ℕ → EuclideanSpace ℂ (Fin n) → ℂ` is a non-normal family of holomorphic functions on
`ball 0 1`, then for every `-1 < p < 1` there exist `0 < r < 1`, a subsequence `ψ`, centers
`z m` with `0 < ‖z m‖ < r`, scales `ρ m > 0` with `ρ m → 0`, and a non-constant entire
function `h` such that `F (ψ m) (z m + ρ m • w) / ρ m ^ p → h w` locally uniformly on `ℂⁿ`. -/
theorem zalcman_pang_ball {n : ℕ} {p : ℝ} (hp₁ : -1 < p) (hp₂ : p < 1)
    {F : ℕ → EuclideanSpace ℂ (Fin n) → ℂ}
    (hF : ∀ t, DifferentiableOn ℂ (F t) (Metric.ball 0 1))
    (hnot : ¬ Complex.IsNormalFamilyOn F (Metric.ball 0 1)) :
    ∃ (r : ℝ) (ψ : ℕ → ℕ) (z : ℕ → EuclideanSpace ℂ (Fin n)) (ρ : ℕ → ℝ)
        (h : EuclideanSpace ℂ (Fin n) → ℂ),
      (0 < r ∧ r < 1) ∧ StrictMono ψ ∧ (∀ m, 0 < ‖z m‖ ∧ ‖z m‖ < r) ∧
        (∀ m, 0 < ρ m) ∧ Tendsto ρ atTop (𝓝 0) ∧ Differentiable ℂ h ∧
        ¬ (∃ c : ℂ, ∀ w, h w = c) ∧
        TendstoLocallyUniformlyOn
          (fun m w ↦ F (ψ m) (z m + (ρ m : ℂ) • w) / ((ρ m : ℂ) ^ (p : ℂ)))
          h atTop Set.univ := by
  have hn : 0 < n := by
    by_contra hn0; push Not at hn0
    have hn_eq : n = 0 := Nat.eq_zero_of_le_zero hn0
    subst hn_eq; apply hnot
    refine Complex.isNormalFamilyOn_of_bounded_sphericalDeriv isOpen_ball
      (convex_ball 0 1).isPreconnected hF fun K _ _ ↦ ⟨0, fun t z _ ↦ ?_⟩
    have hzero : fderiv ℂ (F t) z = 0 := by ext v; simp [Subsingleton.elim v 0]
    simp [Complex.sphericalDeriv_def, hzero]
  have hunb_sph : ¬ ∀ K ⊆ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1, IsCompact K →
      ∃ M : ℝ, ∀ t, ∀ z ∈ K, Complex.sphericalDeriv (F t) z ≤ M := fun hbd ↦
    hnot (Complex.isNormalFamilyOn_of_bounded_sphericalDeriv isOpen_ball
      (convex_ball 0 1).isPreconnected hF hbd)
  push Not at hunb_sph
  obtain ⟨K, hKU, hK, hunb_K⟩ := hunb_sph
  have hKne : K.Nonempty := by
    by_contra hE; rw [not_nonempty_iff_eq_empty] at hE
    obtain ⟨_, _, hw, _⟩ := hunb_K 0; exact (hE ▸ hw).elim
  obtain ⟨w₀, hw₀K, hw₀_max⟩ := hK.exists_isMaxOn hKne continuous_norm.continuousOn
  let r₀ : ℝ := max ‖w₀‖ (1 / 2)
  have hr₀_pos : 0 < r₀ := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hr₀_lt : r₀ < 1 := max_lt (mem_ball_zero_iff.mp (hKU hw₀K)) (by norm_num)
  let R : ℝ := (r₀ + 1) / 2
  have hR_gt : r₀ < R := by dsimp [R]; linarith
  have hR_lt : R < 1 := by dsimp [R]; linarith
  have hR_pos : 0 < R := hr₀_pos.trans hR_gt
  let r : ℝ := (R + 1) / 2
  have hr_gt : R < r := by dsimp [r]; linarith
  have hr_lt : r < 1 := by dsimp [r]; linarith
  have hr_pos : 0 < r := hR_pos.trans hr_gt
  have hR_cb : Metric.closedBall (0 : EuclideanSpace ℂ (Fin n)) R ⊆ Metric.ball 0 1 :=
    closedBall_subset_ball hR_lt
  let Φ : ℕ → EuclideanSpace ℂ (Fin n) → ℝ :=
    fun t z ↦ (R - ‖z‖) * pangScale hp₁ hp₂ ‖fderiv ℂ (F t) z‖ ‖F t z‖
  have hΦ_cont : ∀ t, ContinuousOn (Φ t) (Metric.closedBall 0 R) := fun t ↦ by
    have hfd_cont : ContinuousOn (fderiv ℂ (F t)) (Metric.ball 0 1) :=
      ((hF t).contDiffOn_of_finiteDimensional (n := 2) isOpen_ball).continuousOn_fderiv_of_isOpen
        isOpen_ball (by norm_num)
    exact (continuousOn_const.sub continuous_norm.continuousOn).mul
      ((continuous_pangScale hp₁ hp₂).comp_continuousOn
        ((hfd_cont.mono hR_cb).norm.prodMk ((hF t).continuousOn.mono hR_cb).norm))
  choose z_max hz_max_cb hz_max using fun t ↦
    (isCompact_closedBall 0 R).exists_isMaxOn ⟨0, mem_closedBall_self hR_pos.le⟩ (hΦ_cont t)
  have hunb_M : ¬ ∃ C : ℝ, ∀ t, Φ t (z_max t) ≤ C := by
    rintro ⟨C, hC⟩
    let C₁ : ℝ := max (C / (R - r₀)) 1
    obtain ⟨t, w, hw, hgt⟩ := hunb_K (C₁ ^ 2)
    have hw_r₀ : ‖w‖ ≤ r₀ := (hw₀_max hw).trans (le_max_left _ _)
    have hΦ_le :=
      (hz_max t (mem_closedBall_zero_iff.mpr (hw_r₀.trans hR_gt.le))).trans (hC t)
    have hsc_le : pangScale hp₁ hp₂ ‖fderiv ℂ (F t) w‖ ‖F t w‖ ≤ C₁ := by
      have h1 : (R - r₀) * pangScale hp₁ hp₂ ‖fderiv ℂ (F t) w‖ ‖F t w‖ ≤ C :=
        le_trans (mul_le_mul_of_nonneg_right (by linarith) (pangScale_nonneg _ _ _ _)) hΦ_le
      exact ((le_div_iff₀' (sub_pos.mpr hR_gt)).mpr h1).trans (le_max_left _ _)
    by_cases h1 : 1 ≤ Complex.sphericalDeriv (F t) w
    · have hge := pangScale_ge_sqrt_div hp₁ hp₂ (norm_nonneg _)
        (by simpa [Complex.sphericalDeriv_def] using h1)
      rw [← Complex.sphericalDeriv_def] at hge
      have hsq : (Complex.sphericalDeriv (F t) w ^ (1 / 2 : ℝ)) ^ 2 ≤ C₁ ^ 2 := by
        have hnn : 0 ≤ Complex.sphericalDeriv (F t) w ^ (1 / 2 : ℝ) := by positivity
        nlinarith [hge.trans hsc_le]
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (Complex.sphericalDeriv_nonneg _ _),
        show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, Real.rpow_one] at hsq
      linarith
    · have hC1 : 1 ≤ C₁ := le_max_right _ _; nlinarith
  obtain ⟨ψ₀, hψ₀, hM_ge⟩ := exists_strictMono_of_unbounded hunb_M
  let z_star : ℕ → EuclideanSpace ℂ (Fin n) := fun m ↦ z_max (ψ₀ m)
  let G_star : ℕ → ℝ :=
    fun m ↦ pangScale hp₁ hp₂ ‖fderiv ℂ (F (ψ₀ m)) (z_star m)‖ ‖F (ψ₀ m) (z_star m)‖
  let R_s : ℕ → ℝ := fun m ↦ Φ (ψ₀ m) (z_star m)
  have hR_s_pos : ∀ m, 0 < R_s m := fun m ↦ by linarith [hM_ge m]
  have hz_star_lt : ∀ m, ‖z_star m‖ < R := fun m ↦
    lt_of_le_of_ne (mem_closedBall_zero_iff.mp (hz_max_cb (ψ₀ m))) fun heq ↦ by
      have h0 : R_s m = 0 := by simp [R_s, Φ, heq]
      linarith [hR_s_pos m]
  have hG_star_pos : ∀ m, 0 < G_star m := fun m ↦ by
    by_contra hle; push Not at hle
    linarith [hR_s_pos m, mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hz_star_lt m).le) hle]
  let ρ₀ : ℕ → ℝ := fun m ↦ (G_star m)⁻¹
  have hρ₀_pos : ∀ m, 0 < ρ₀ m := fun m ↦ inv_pos.mpr (hG_star_pos m)
  have hR_s_eq : ∀ m, R - ‖z_star m‖ = ρ₀ m * R_s m := fun m ↦ by
    have hRs : R_s m = (R - ‖z_star m‖) * G_star m := rfl
    rw [hRs]; dsimp [ρ₀]; field_simp [(hG_star_pos m).ne']
  have hR_s_atTop : Tendsto R_s atTop atTop :=
    tendsto_atTop_mono hM_ge (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hρ₀_lim : Tendsto ρ₀ atTop (𝓝 0) := by
    refine tendsto_inv_atTop_zero.comp (tendsto_atTop_mono (fun m ↦ ?_)
      (hR_s_atTop.atTop_div_const hR_pos))
    have hle_R : R_s m ≤ R * G_star m :=
      mul_le_mul_of_nonneg_right (sub_le_self R (norm_nonneg _)) (hG_star_pos m).le
    exact (div_le_iff₀ hR_pos).mpr (by linarith)
  let h_raw : ℕ → EuclideanSpace ℂ (Fin n) → ℂ :=
    fun m w ↦ F (ψ₀ m) (z_star m + (ρ₀ m : ℂ) • w) / ((ρ₀ m : ℂ) ^ (p : ℂ))
  have h_raw_maps : ∀ M > 0, ∀ᶠ m in atTop,
      ∀ w ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) M,
        z_star m + (ρ₀ m : ℂ) • w ∈ Metric.ball 0 R := by
    intro M hM
    filter_upwards [hR_s_atTop.eventually (eventually_ge_atTop (2 * M))] with m hm w hw
    have hnr : ‖(ρ₀ m : ℂ)‖ = ρ₀ m := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hρ₀_pos m)]
    have hlt : ρ₀ m * ‖w‖ < ρ₀ m * M :=
      mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hw) (hρ₀_pos m)
    have hprod : ρ₀ m * M ≤ ρ₀ m * R_s m :=
      mul_le_mul_of_nonneg_left (by linarith) (hρ₀_pos m).le
    rw [mem_ball_zero_iff]
    calc ‖z_star m + (ρ₀ m : ℂ) • w‖ ≤ ‖z_star m‖ + ρ₀ m * ‖w‖ :=
          (norm_add_le _ _).trans_eq (by rw [norm_smul, hnr])
      _ < R := by linarith [hR_s_eq m]
  have h_raw_diff : ∀ M > 0, ∀ᶠ m in atTop,
      DifferentiableOn ℂ (h_raw m) (Metric.ball (0 : EuclideanSpace ℂ (Fin n)) M) := fun M hM ↦ by
    filter_upwards [h_raw_maps M hM] with m hm w hw
    have hwR := ball_subset_closedBall (hm w hw)
    have hfat := (hF (ψ₀ m) _ (hR_cb hwR)).differentiableAt (isOpen_ball.mem_nhds (hR_cb hwR))
    have haff : DifferentiableAt ℂ
        (fun u : EuclideanSpace ℂ (Fin n) ↦ z_star m + (ρ₀ m : ℂ) • u) w :=
      (differentiableAt_id.const_smul (ρ₀ m : ℂ)).const_add (z_star m)
    have hcomp : DifferentiableAt ℂ
        (fun u : EuclideanSpace ℂ (Fin n) ↦ F (ψ₀ m) (z_star m + (ρ₀ m : ℂ) • u)) w :=
      hfat.comp w haff
    have hmul : DifferentiableAt ℂ (h_raw m) w := by
      simpa only [h_raw, div_eq_mul_inv] using hcomp.mul_const (((ρ₀ m : ℂ) ^ (p : ℂ))⁻¹)
    exact hmul.differentiableWithinAt
  have h_raw_sph : ∀ {m : ℕ} {w : EuclideanSpace ℂ (Fin n)},
      z_star m + (ρ₀ m : ℂ) • w ∈ Metric.ball 0 R → Complex.sphericalDeriv (h_raw m) w =
        ‖fderiv ℂ (F (ψ₀ m)) (z_star m + (ρ₀ m : ℂ) • w)‖ /
          pangFun p ‖F (ψ₀ m) (z_star m + (ρ₀ m : ℂ) • w)‖ (G_star m) := fun {m w} hw ↦ by
    let y := z_star m + (ρ₀ m : ℂ) • w
    have hfat := (hF (ψ₀ m) y (hR_cb (ball_subset_closedBall hw))).differentiableAt
      (isOpen_ball.mem_nhds (hR_cb (ball_subset_closedBall hw)))
    have haff : HasFDerivAt (fun u : EuclideanSpace ℂ (Fin n) ↦ z_star m + (ρ₀ m : ℂ) • u)
        ((ρ₀ m : ℂ) • ContinuousLinearMap.id ℂ _) w :=
      ((hasFDerivAt_id w).const_smul (ρ₀ m : ℂ)).const_add (z_star m)
    have hcomp : HasFDerivAt (h_raw m)
        ((((ρ₀ m : ℂ) ^ (p : ℂ))⁻¹ * (ρ₀ m : ℂ)) • fderiv ℂ (F (ψ₀ m)) y) w := by
      have hmul : HasFDerivAt
          (fun u : EuclideanSpace ℂ (Fin n) ↦
            ((ρ₀ m : ℂ) ^ (p : ℂ))⁻¹ * F (ψ₀ m) (z_star m + (ρ₀ m : ℂ) • u))
          (((ρ₀ m : ℂ) ^ (p : ℂ))⁻¹ •
            ((fderiv ℂ (F (ψ₀ m)) y).comp
              ((ρ₀ m : ℂ) • ContinuousLinearMap.id ℂ _))) w :=
        ((hfat.hasFDerivAt.comp w haff).const_smul (((ρ₀ m : ℂ) ^ (p : ℂ))⁻¹) : _)
      convert hmul using 1
      · funext u; simp [h_raw, div_eq_inv_mul]
      · ext v; simp [mul_assoc]
    have hfac : ‖((ρ₀ m : ℂ) ^ (p : ℂ))⁻¹ * (ρ₀ m : ℂ)‖ = ρ₀ m ^ (1 - p) := by
      rw [norm_mul, norm_inv, Complex.norm_cpow_eq_rpow_re_of_pos (hρ₀_pos m), Complex.ofReal_re,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hρ₀_pos m),
        Real.rpow_sub (hρ₀_pos m) 1 p, Real.rpow_one, inv_mul_eq_div]
    have hval : ‖h_raw m w‖ = ρ₀ m ^ (-p) * ‖F (ψ₀ m) y‖ := by
      change ‖F (ψ₀ m) y / ((ρ₀ m : ℂ) ^ (p : ℂ))‖ = _
      rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos (hρ₀_pos m), Complex.ofReal_re,
        div_eq_mul_inv, ← Real.rpow_neg (hρ₀_pos m).le p, mul_comm]
    rw [Complex.sphericalDeriv_def, hcomp.fderiv, norm_smul, hfac, hval]
    have heq := pangScale_sphericalDeriv_eq (p := p) (A := ‖fderiv ℂ (F (ψ₀ m)) y‖)
      (B := ‖F (ψ₀ m) y‖) (hρ₀_pos m)
    have hinv : (ρ₀ m)⁻¹ = G_star m := inv_inv (G_star m)
    rw [hinv] at heq
    exact heq
  have h_raw_sph0 : ∀ m, Complex.sphericalDeriv (h_raw m) 0 = 1 := fun m ↦ by
    rw [h_raw_sph (by simpa [mem_ball_zero_iff] using hz_star_lt m)]
    simp only [smul_zero, add_zero]
    dsimp only [G_star]
    rw [pangScale_eq hp₁ hp₂ (norm_nonneg _) _]
    exact div_self ((pangScale_pos_iff hp₁ hp₂ (norm_nonneg _) _).mp (hG_star_pos m)).ne'
  have h_raw_ball : ∀ M > 0, ∃ B : ℝ, ∀ᶠ m in atTop,
      DifferentiableOn ℂ (h_raw m) (Metric.ball (0 : EuclideanSpace ℂ (Fin n)) M) ∧
        ∀ w ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) M,
          Complex.sphericalDeriv (h_raw m) w ≤ B := by
    intro M hM
    refine ⟨max ((2 : ℝ) ^ (1 - p)) ((2 : ℝ) ^ (1 + p)), ?_⟩
    filter_upwards [h_raw_diff M hM, h_raw_maps M hM,
      hR_s_atTop.eventually (eventually_ge_atTop (2 * M))] with m hm_diff hm_map hm_R
    refine ⟨hm_diff, fun w hw ↦ ?_⟩
    have hwR := hm_map w hw
    rw [h_raw_sph hwR]
    let y := z_star m + (ρ₀ m : ℂ) • w
    have hnr : ‖(ρ₀ m : ℂ)‖ = ρ₀ m := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hρ₀_pos m)]
    have hdist_sub : ρ₀ m * (R_s m - ‖w‖) ≤ R - ‖y‖ := by
      have htri : ‖y‖ ≤ ‖z_star m‖ + ρ₀ m * ‖w‖ :=
        (norm_add_le _ _).trans_eq (by rw [norm_smul, hnr])
      linarith [hR_s_eq m]
    have hRm_pos : 0 < R_s m - ‖w‖ :=
      sub_pos.mpr (lt_of_lt_of_le (mem_ball_zero_iff.mp hw) (by linarith))
    have hsc_le : pangScale hp₁ hp₂ ‖fderiv ℂ (F (ψ₀ m)) y‖ ‖F (ψ₀ m) y‖ ≤ 2 * G_star m := by
      have h1 : ρ₀ m * (R_s m - ‖w‖) *
            pangScale hp₁ hp₂ ‖fderiv ℂ (F (ψ₀ m)) y‖ ‖F (ψ₀ m) y‖ ≤
          ρ₀ m * R_s m * G_star m := by
        calc _ ≤ (R - ‖y‖) * pangScale hp₁ hp₂ ‖fderiv ℂ (F (ψ₀ m)) y‖ ‖F (ψ₀ m) y‖ :=
              mul_le_mul_of_nonneg_right hdist_sub (pangScale_nonneg _ _ _ _)
          _ ≤ R_s m := hz_max (ψ₀ m) (ball_subset_closedBall hwR)
          _ = ρ₀ m * R_s m * G_star m := by
              rw [show R_s m = (R - ‖z_star m‖) * G_star m from rfl, ← hR_s_eq m]
      have h2 : (R_s m - ‖w‖) * pangScale hp₁ hp₂ ‖fderiv ℂ (F (ψ₀ m)) y‖ ‖F (ψ₀ m) y‖ ≤
          R_s m * G_star m := by nlinarith [hρ₀_pos m]
      have h3 : R_s m * G_star m ≤ 2 * (R_s m - ‖w‖) * G_star m :=
        mul_le_mul_of_nonneg_right (by linarith [mem_ball_zero_iff.mp hw]) (hG_star_pos m).le
      nlinarith
    exact pangScale_sphericalDeriv_le hp₁ hp₂ ‖fderiv ℂ (F (ψ₀ m)) y‖ ‖F (ψ₀ m) y‖ 2 (G_star m)
      (norm_nonneg _) (by norm_num) (hG_star_pos m) hsc_le
  obtain ⟨τ, hτ, hmarty⟩ := Complex.exists_subseq_marty_entire_of_eventually h_raw_ball
  rcases hmarty with ⟨h, hh_diff, hconv⟩ | hdiv
  · have hh_sph0 : Complex.sphericalDeriv h 0 = 1 := tendsto_nhds_unique
      (Complex.tendsto_sphericalDeriv_of_tendstoLocallyUniformlyOn isOpen_ball
        (hτ.tendsto_atTop.eventually (h_raw_diff 1 one_pos)) (hconv.mono (subset_univ _))
        (mem_ball_self one_pos)) (tendsto_const_nhds.congr fun k ↦ (h_raw_sph0 (τ k)).symm)
    have hh_nc : ¬ (∃ c : ℂ, ∀ w, h w = c) := by
      rintro ⟨c, hc⟩
      have h0 : Complex.sphericalDeriv h 0 = 0 :=
        (Complex.sphericalDeriv_eq_zero_iff h 0).mpr (by rw [funext hc]; simp)
      linarith
    obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp
      ((hρ₀_lim.comp hτ.tendsto_atTop).eventually (gt_mem_nhds (Real.sqrt_pos.mpr hr_pos)))
    let e₀ : EuclideanSpace ℂ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
    have he₀ : ‖e₀‖ = 1 := by simp [e₀]
    let ψ : ℕ → ℕ := fun m ↦ ψ₀ (τ (m + K₀))
    let ρ : ℕ → ℝ := fun m ↦ ρ₀ (τ (m + K₀))
    let z_pre : ℕ → EuclideanSpace ℂ (Fin n) := fun m ↦ z_star (τ (m + K₀))
    let z : ℕ → EuclideanSpace ℂ (Fin n) :=
      fun m ↦ if z_pre m = 0 then ((ρ m ^ 2 : ℝ) : ℂ) • e₀ else z_pre m
    let u : ℕ → EuclideanSpace ℂ (Fin n) :=
      fun m ↦ if z_pre m = 0 then (ρ m : ℂ) • e₀ else 0
    have hconv_shift : TendstoLocallyUniformlyOn (fun m ↦ h_raw (τ (m + K₀))) h atTop Set.univ :=
      fun s hs x hx ↦
        let ⟨t, ht, H⟩ := hconv s hs x hx
        ⟨t, ht, (tendsto_add_atTop_nat K₀).eventually H⟩
    have hu_lim : Tendsto u atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
        (hρ₀_lim.comp (hτ.tendsto_atTop.comp (tendsto_add_atTop_nat K₀)))
      by_cases hz0 : z_pre m = 0
      · simp [u, hz0, norm_smul, he₀, abs_of_pos (hρ₀_pos _), ρ]
      · simp [u, hz0, (hρ₀_pos _).le, ρ]
    refine ⟨r, ψ, z, ρ, h, ⟨hr_gt.trans' hR_pos, hr_lt⟩,
      fun _ _ hab ↦ hψ₀ (hτ (Nat.add_lt_add_right hab K₀)), fun m ↦ ?_, fun m ↦ hρ₀_pos _,
      hρ₀_lim.comp (hτ.tendsto_atTop.comp (tendsto_add_atTop_nat K₀)), hh_diff, hh_nc, ?_⟩
    · by_cases hz0 : z_pre m = 0
      · have hk : ρ m < Real.sqrt r := hK₀ (m + K₀) (Nat.le_add_left K₀ m)
        have hsq : ρ m ^ 2 < r := by
          have : 0 ≤ ρ m := (hρ₀_pos _).le
          nlinarith [Real.sq_sqrt hr_pos.le, Real.sqrt_nonneg r]
        have hnz : ‖z m‖ = ρ m ^ 2 := by simp [z, hz0, norm_smul, he₀]
        rw [hnz]; exact ⟨sq_pos_of_pos (hρ₀_pos _), hsq⟩
      · simp only [z, hz0, ↓reduceIte]
        exact ⟨norm_pos_iff.mpr hz0, (hz_star_lt _).trans hr_gt⟩
    · refine (tendstoLocallyUniformlyOn_shift_univ hconv_shift hh_diff.continuous hu_lim).congr
        fun m w _ ↦ ?_
      dsimp only [h_raw]
      by_cases hz0 : z_pre m = 0
      · have hz_star0 : z_star (τ (m + K₀)) = 0 := hz0
        simp only [z, u, hz0, ↓reduceIte, ψ, ρ]
        rw [hz_star0, zero_add, smul_add, smul_smul, ← pow_two, Complex.ofReal_pow]
        congr 2; exact add_comm _ _
      · simp only [z, u, hz0, ↓reduceIte, add_zero, z_pre, ψ, ρ]
  · exact (not_diverge_univ_of_sphericalDeriv_origin_one
      (hτ.tendsto_atTop.eventually (h_raw_diff 1 one_pos)) (fun k ↦ h_raw_sph0 (τ k)) hdiv).elim

end Lemma2_2

end Papers.arxiv_2606_24209
