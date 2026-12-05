module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emil Graf, Ioannis G. Kevrekidis, Alex
   Townsend, "Blow-up Parameter Landscapes for Polynomial Dynamical Systems", arXiv:2607.14269
   (v1), https://arxiv.org/abs/2607.14269. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_14269.Basic
public import Papers.arxiv_2607_14269.TmaxCriterion

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Worked Examples `ex:deg` and `ex:pos` (Degree and Positive Discriminants)

This module formalizes Examples `ex:deg` and `ex:pos` from Supplementary Material Section
`sec:discbound` of Graf, Kevrekidis, and Townsend, *Blow-up Parameter Landscapes for Polynomial
Dynamical Systems* (`arXiv:2607.14269v1`).

## Main declarations

* **Example `ex:deg`** (`exDegField`, `polyFieldDeg_exDegField_zero`,
  `polyFieldDeg_exDegField_ne_zero`, `degDiscriminant_exDegField`,
  `not_systemHasBlowup_exDegField_zero`, `systemHasBlowup_exDegField`,
  `systemHasPositiveOrthantBlowup_exDegField`,
  `not_systemHasPositiveOrthantBlowup_exDegField`): univariate quadratic system `ẋ = λ x² - x`
  with `X_D = {0}`, degree drop to `1` and no blow-up at `λ = 0`, finite-time blow-up for all
  `λ ≠ 0`, and positive-orthant blow-up iff `λ > 0`.
* **Example `ex:pos`** (`exPosField`, `polyFieldDeg_exPosField`, `homogTerm_exPosField`,
  `infTangentialField_exPosField`, `infTangentialField_exPosField_axes`,
  `posDiscriminant_exPosField`): planar quadratic system `ẋ₁ = x₁² - λ x₂²`,
  `ẋ₂ = x₂² - (1 + λ) x₁²` with explicit quartic formula for `g̃`, boundary values `g̃(0, ±1)` and
  `g̃(±1, 0)`, and exact positive discriminant locus `X_P = {0, -1}`.

## Source correspondence

* `BlowupLandscapesarxiv.tex`: Supplementary Material Section `sec:discbound`, Example `ex:deg`
  (`774–778`) and Example `ex:pos` (`791–835`).
-/

public section

open Filter Function Metric Set
open scoped RealInnerProductSpace Topology

namespace Papers.arxiv_2607_14269

section Helpers

private noncomputable def coordCLM {d : ℕ} (k : Fin d) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) k).comp
    (EuclideanSpace.equiv (Fin d) ℝ).toContinuousLinearMap

private lemma coordCLM_apply {d : ℕ} (k : Fin d) (z : EuclideanSpace ℝ (Fin d)) :
    coordCLM k z = z k := rfl

private lemma norm_eq_one_fin2_iff (z : EuclideanSpace ℝ (Fin 2)) :
    ‖z‖ = 1 ↔ z 0 ^ 2 + z 1 ^ 2 = 1 := by
  constructor
  · intro hz
    have h := congr_arg (· ^ 2) hz
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)] at h
    simpa [Fin.sum_univ_two] using h
  · intro hsq
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [hsq]

private lemma isHomogeneous_X_pow {d : ℕ} (i : Fin d) (k : ℕ) :
    (MvPolynomial.X i ^ k : MvPolynomial (Fin d) ℝ).IsHomogeneous k := by
  simpa using (MvPolynomial.isHomogeneous_X ℝ i).pow k

private lemma isHomogeneous_C_mul_X_pow {d : ℕ} (c : ℝ) (i : Fin d) (k : ℕ) :
    (MvPolynomial.C c * MvPolynomial.X i ^ k : MvPolynomial (Fin d) ℝ).IsHomogeneous k := by
  simpa using (MvPolynomial.isHomogeneous_C (Fin d) c).mul (isHomogeneous_X_pow i k)

end Helpers

/-! ### Example `ex:deg`: Univariate Degree-Drop System (`X_D = {0}`) -/

section ExDeg

/-- Parameterized univariate system `ẋ = λ x² - x` (`ex:deg`). -/
noncomputable def exDegField : ParamPolyField 1 1 :=
  ![MvPolynomial.X (Sum.inr 0) * MvPolynomial.X (Sum.inl 0) ^ 2 - MvPolynomial.X (Sum.inl 0)]

theorem exDegField_def :
    exDegField =
      ![MvPolynomial.X (Sum.inr 0) * MvPolynomial.X (Sum.inl 0) ^ 2 -
        MvPolynomial.X (Sum.inl 0)] := (rfl)

private lemma specializeParam_exDegField_zero (lam : ℝ) :
    specializeParam exDegField ![lam] 0 =
      MvPolynomial.C lam * MvPolynomial.X 0 ^ 2 - MvPolynomial.X 0 := by
  rw [specializeParam_apply, exDegField_def]
  simp [MvPolynomial.eval₂_sub]

private lemma finset_univ_fin_one : (Finset.univ : Finset (Fin 1)) = {0} := by
  ext i; simp [Fin.eq_zero i]

/-- At `λ = 0`, `exDegField` drops to degree `1` (`ẋ = -x`). -/
theorem polyFieldDeg_exDegField_zero :
    polyFieldDeg (specializeParam exDegField ![0]) = 1 := by
  rw [polyFieldDeg_def, finset_univ_fin_one, Finset.sup_singleton, specializeParam_exDegField_zero]
  simp [MvPolynomial.totalDegree_X]

/-- For every `λ ∈ ℝ`, `deg_x(exDegField) ≤ 2` and `f₂(x) = λ x²`. -/
theorem polyFieldDeg_exDegField_le (lam : ℝ) :
    polyFieldDeg (specializeParam exDegField ![lam]) ≤ 2 := by
  rw [polyFieldDeg_def, finset_univ_fin_one, Finset.sup_singleton, specializeParam_exDegField_zero,
    sub_eq_add_neg]
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
  · exact (MvPolynomial.totalDegree_mul _ _).trans (by
      rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X_pow, zero_add])
  · rw [MvPolynomial.totalDegree_neg, MvPolynomial.totalDegree_X]
    norm_num

theorem homogTerm_exDegField (lam : ℝ) :
    homogTerm (specializeParam exDegField ![lam]) 2 =
      ![MvPolynomial.C lam * MvPolynomial.X 0 ^ 2] := by
  ext1 i
  rw [homogTerm_apply]
  fin_cases i
  dsimp only
  change (MvPolynomial.homogeneousComponent 2) (specializeParam exDegField ![lam] (0 : Fin 1)) =
      ![MvPolynomial.C lam * MvPolynomial.X 0 ^ 2] (0 : Fin 1)
  rw [specializeParam_exDegField_zero, Matrix.cons_val_zero, map_sub,
    MvPolynomial.homogeneousComponent_eq_self (isHomogeneous_C_mul_X_pow lam 0 2),
    MvPolynomial.homogeneousComponent_eq_zero 2 (MvPolynomial.X (R := ℝ) 0) (by
      rw [MvPolynomial.totalDegree_X]; norm_num),
    sub_zero]

/-- For `λ ≠ 0`, `exDegField` has state degree `2`. -/
theorem polyFieldDeg_exDegField_ne_zero {lam : ℝ} (hlam : lam ≠ 0) :
    polyFieldDeg (specializeParam exDegField ![lam]) = 2 := by
  have hhom : homogTerm (specializeParam exDegField ![lam]) 2 ≠ 0 := by
    intro h0
    have hev := congr_arg (MvPolynomial.eval ![1]) (congr_fun h0 0)
    rw [homogTerm_exDegField] at hev
    have hev' : lam = 0 := by simpa using hev
    exact hlam hev'
  by_contra hne
  have hlt : polyFieldDeg (specializeParam exDegField ![lam]) < 2 :=
    lt_of_le_of_ne (polyFieldDeg_exDegField_le lam) hne
  exact hhom (homogTerm_eq_zero_of_lt le_rfl hlt)

/-- The degree discriminant locus of `exDegField` (for degree `n = 2`) is `X_D = {0}`
(`BlowupLandscapesarxiv.tex:778`). -/
theorem degDiscriminant_exDegField :
    degDiscriminant exDegField 2 = {lam | lam 0 = 0} := by
  ext lam
  rw [mem_degDiscriminant_iff, Set.mem_ofPred_eq]
  have hlam : lam = ![lam 0] := by ext i; fin_cases i; rfl
  constructor
  · intro hz
    rw [hlam] at hz
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) (hz (WithLp.toLp 2 ![1]))
    rw [evalPolyField_apply, homogTerm_exDegField] at h0
    simpa using h0
  · intro h0 z
    rw [hlam]
    ext i; fin_cases i
    rw [evalPolyField_apply, homogTerm_exDegField]
    simp [h0]

/-- At `λ = 0`, `exDegField` reduces to `ẋ = -x` and admits no finite-time blow-up
(`BlowupLandscapesarxiv.tex:777`). -/
theorem not_systemHasBlowup_exDegField_zero :
    ¬ SystemHasBlowup (specializeParam exDegField ![0]) :=
  no_blowup_of_polyFieldDeg_eq_one polyFieldDeg_exDegField_zero

/-- For every `λ ≠ 0`, `exDegField` blows up in finite time along
`x(t) = (λ (1 - e^t / 2))⁻¹` on `[0, log 2)` (`BlowupLandscapesarxiv.tex:774-778`). -/
theorem systemHasBlowup_exDegField {lam : ℝ} (hlam : lam ≠ 0) :
    SystemHasBlowup (specializeParam exDegField ![lam]) := by
  rw [systemHasBlowup_iff]
  let x : ℝ → EuclideanSpace ℝ (Fin 1) :=
    fun t ↦ (lam * (1 - Real.exp t / 2))⁻¹ • WithLp.toLp 2 ![1]
  have hx0 : x 0 = WithLp.toLp 2 ![2 / lam] := by
    ext i; fin_cases i; simp [x]; ring
  have hunit : ‖(WithLp.toLp 2 ![(1 : ℝ)] : EuclideanSpace ℝ (Fin 1))‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]; simp
  refine ⟨WithLp.toLp 2 ![2 / lam], ?_⟩
  rw [← hx0]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine hasFiniteTimeBlowup_of_Ico (a := 0) (b := Real.log 2) hlog2 (x := x) ?_ ?_
  · rw [isSolutionOn_iff]
    intro t ht
    have hexp_lt : Real.exp t < 2 := by
      simpa only [Real.exp_log (by norm_num : (0 : ℝ) < 2)] using Real.exp_lt_exp.mpr ht.2
    have hden : 1 - Real.exp t / 2 ≠ 0 := by linarith
    have hne : lam * (1 - Real.exp t / 2) ≠ 0 := mul_ne_zero hlam hden
    have hlin : HasDerivAt (fun s : ℝ ↦ lam * (1 - Real.exp s / 2))
        (-lam * (Real.exp t / 2)) t := by
      have hsub := (hasDerivAt_const t (1 : ℝ)).sub ((Real.hasDerivAt_exp t).div_const 2)
      refine (hsub.const_mul lam).congr_deriv ?_
      ring
    have hder : HasDerivAt (fun s : ℝ ↦ (lam * (1 - Real.exp s / 2))⁻¹)
        (lam * (lam * (1 - Real.exp t / 2))⁻¹ ^ 2 - (lam * (1 - Real.exp t / 2))⁻¹) t := by
      refine hlin.inv hne |>.congr_deriv ?_
      field_simp [hlam, hden]
      ring
    have hvec : HasDerivAt x
        ((lam * (lam * (1 - Real.exp t / 2))⁻¹ ^ 2 - (lam * (1 - Real.exp t / 2))⁻¹) •
          WithLp.toLp 2 ![1]) t :=
      hder.smul_const _
    have hval : evalPolyField (specializeParam exDegField ![lam]) (x t) =
        (lam * (lam * (1 - Real.exp t / 2))⁻¹ ^ 2 - (lam * (1 - Real.exp t / 2))⁻¹) •
          WithLp.toLp 2 ![1] := by
      ext i; fin_cases i
      simp [x, evalPolyField_apply, specializeParam_exDegField_zero]
    rw [hval]
    exact hvec.hasDerivWithinAt
  · have hsub : Tendsto (fun t : ℝ ↦ 1 - Real.exp t / 2) (𝓝[<] (Real.log 2)) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hexp : Tendsto Real.exp (𝓝[<] (Real.log 2)) (𝓝 2) := by
          simpa only [Real.exp_log (by norm_num : (0 : ℝ) < 2)] using
            (Real.continuous_exp.tendsto (Real.log 2)).mono_left nhdsWithin_le_nhds
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hexp.div_const 2)
      · filter_upwards [self_mem_nhdsWithin] with t (ht : t < Real.log 2)
        have hlt : Real.exp t < 2 := by
          simpa only [Real.exp_log (by norm_num : (0 : ℝ) < 2)] using Real.exp_lt_exp.mpr ht
        exact sub_pos.mpr (by linarith)
    have hinv : Tendsto (fun t : ℝ ↦ |lam|⁻¹ * (1 - Real.exp t / 2)⁻¹)
        (𝓝[<] (Real.log 2)) atTop :=
      (tendsto_inv_nhdsGT_zero.comp hsub).const_mul_atTop (inv_pos.mpr (abs_pos.mpr hlam))
    refine hinv.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : t < Real.log 2)
    have hlt : Real.exp t < 2 := by
      simpa only [Real.exp_log (by norm_num : (0 : ℝ) < 2)] using Real.exp_lt_exp.mpr ht
    have hden_pos : 0 < 1 - Real.exp t / 2 := by linarith
    dsimp only [x]
    rw [norm_smul, Real.norm_eq_abs, hunit, mul_one, abs_inv, abs_mul,
      abs_of_pos hden_pos, mul_inv]

/-- For `λ > 0`, `exDegField` admits positive-orthant finite-time blow-up. -/
theorem systemHasPositiveOrthantBlowup_exDegField {lam : ℝ} (hlam : 0 < lam) :
    SystemHasPositiveOrthantBlowup (specializeParam exDegField ![lam]) := by
  rw [systemHasPositiveOrthantBlowup_iff]
  refine ⟨WithLp.toLp 2 ![2 / lam], ?_⟩
  rw [hasPositiveOrthantBlowup_iff]
  have hx0_pos : WithLp.toLp 2 ![2 / lam] ∈ PositiveOrthant 1 := by
    rw [mem_positiveOrthant_iff]
    intro i; fin_cases i; simp [div_pos two_pos hlam]
  let x : ℝ → EuclideanSpace ℝ (Fin 1) :=
    fun t ↦ (lam * (1 - Real.exp t / 2))⁻¹ • WithLp.toLp 2 ![1]
  have hunit : ‖(WithLp.toLp 2 ![(1 : ℝ)] : EuclideanSpace ℝ (Fin 1))‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]; simp
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨hx0_pos, Real.log 2, hlog2, x, ?_, ?_, ?_, ?_⟩
  · ext i; fin_cases i; simp [x]; ring
  · rw [isSolutionOn_iff]
    intro t ht
    have hexp_lt : Real.exp t < 2 := by
      simpa only [Real.exp_log (by norm_num : (0 : ℝ) < 2)] using Real.exp_lt_exp.mpr ht.2
    have hden : 0 < 1 - Real.exp t / 2 := by linarith
    have hne : lam * (1 - Real.exp t / 2) ≠ 0 := (mul_pos hlam hden).ne'
    have hlin : HasDerivAt (fun s : ℝ ↦ lam * (1 - Real.exp s / 2))
        (-lam * (Real.exp t / 2)) t := by
      have hsub := (hasDerivAt_const t (1 : ℝ)).sub ((Real.hasDerivAt_exp t).div_const 2)
      refine (hsub.const_mul lam).congr_deriv ?_
      ring
    have hder : HasDerivAt (fun s : ℝ ↦ (lam * (1 - Real.exp s / 2))⁻¹)
        (lam * (lam * (1 - Real.exp t / 2))⁻¹ ^ 2 - (lam * (1 - Real.exp t / 2))⁻¹) t := by
      refine hlin.inv hne |>.congr_deriv ?_
      field_simp [hlam.ne', hden.ne']
      ring
    have hvec : HasDerivAt x
        ((lam * (lam * (1 - Real.exp t / 2))⁻¹ ^ 2 - (lam * (1 - Real.exp t / 2))⁻¹) •
          WithLp.toLp 2 ![1]) t :=
      hder.smul_const _
    have hval : evalPolyField (specializeParam exDegField ![lam]) (x t) =
        (lam * (lam * (1 - Real.exp t / 2))⁻¹ ^ 2 - (lam * (1 - Real.exp t / 2))⁻¹) •
          WithLp.toLp 2 ![1] := by
      ext i; fin_cases i
      simp [x, evalPolyField_apply, specializeParam_exDegField_zero]
    rw [hval]
    exact hvec.hasDerivWithinAt
  · intro t ht
    rw [mem_positiveOrthant_iff]
    intro i
    fin_cases i
    have hexp_lt : Real.exp t < 2 := by
      simpa only [Real.exp_log (by norm_num : (0 : ℝ) < 2)] using Real.exp_lt_exp.mpr ht.2
    simp [x, hlam, show 0 < 1 - Real.exp t / 2 by linarith]
  · have hsub : Tendsto (fun t : ℝ ↦ lam * (1 - Real.exp t / 2)) (𝓝[<] (Real.log 2)) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hexp : Tendsto Real.exp (𝓝[<] (Real.log 2)) (𝓝 2) := by
          simpa only [Real.exp_log (by norm_num : (0 : ℝ) < 2)] using
            (Real.continuous_exp.tendsto (Real.log 2)).mono_left nhdsWithin_le_nhds
        simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub (hexp.div_const 2)).const_mul lam
      · filter_upwards [self_mem_nhdsWithin] with t (ht : t < Real.log 2)
        have hlt : Real.exp t < 2 := by
          simpa only [Real.exp_log (by norm_num : (0 : ℝ) < 2)] using Real.exp_lt_exp.mpr ht
        exact mul_pos hlam (by linarith)
    have hinv : Tendsto (fun t : ℝ ↦ (lam * (1 - Real.exp t / 2))⁻¹)
        (𝓝[<] (Real.log 2)) atTop :=
      tendsto_inv_nhdsGT_zero.comp hsub
    refine hinv.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : t < Real.log 2)
    have hlt : Real.exp t < 2 := by
      simpa only [Real.exp_log (by norm_num : (0 : ℝ) < 2)] using Real.exp_lt_exp.mpr ht
    have hpos : 0 < (lam * (1 - Real.exp t / 2))⁻¹ := inv_pos.mpr (mul_pos hlam (by linarith))
    dsimp only [x]
    rw [norm_smul, Real.norm_of_nonneg hpos.le, hunit, mul_one]

/-- For `λ ≤ 0`, `exDegField` has no positive-orthant finite-time blow-up. -/
theorem not_systemHasPositiveOrthantBlowup_exDegField {lam : ℝ} (hlam : lam ≤ 0) :
    ¬ SystemHasPositiveOrthantBlowup (specializeParam exDegField ![lam]) := by
  rw [systemHasPositiveOrthantBlowup_iff]
  rintro ⟨x₀, hx⟩
  rw [hasPositiveOrthantBlowup_iff] at hx
  rcases hx with ⟨_, tStar, htStar, x, _, hsol, hpos, hblow⟩
  let φ : ℝ → ℝ := fun t ↦ (x t) 0
  have hsol_φ : ∀ t ∈ Ico 0 tStar,
      HasDerivWithinAt φ (lam * φ t ^ 2 - φ t) (Ico 0 tStar) t := by
    intro t ht
    have hproj := (coordCLM (0 : Fin 1)).hasFDerivAt.comp_hasDerivWithinAt t
      (((isSolutionOn_iff _ _ _).mp hsol) t ht)
    have hval : (evalPolyField (specializeParam exDegField ![lam]) (x t)) 0 =
        lam * φ t ^ 2 - φ t := by
      simp [φ, evalPolyField_apply, specializeParam_exDegField_zero]
    exact hproj.congr_deriv (by rw [coordCLM_apply, hval])
  have hle_init : ∀ t ∈ Ico 0 tStar, φ t ≤ φ 0 := by
    intro t ht
    have hsub : Icc 0 t ⊆ Ico 0 tStar := fun s hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩
    have hcont : ContinuousOn φ (Icc 0 t) := fun s hs ↦
      ((hsol_φ s (hsub hs)).mono hsub).continuousWithinAt
    have hanti : AntitoneOn φ (Icc 0 t) := by
      apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t) hcont
      · intro s hs
        have hsIoo : s ∈ Ioo 0 t := by simpa only [interior_Icc, Set.mem_Ioo] using hs
        exact (hsol_φ s (hsub (Ioo_subset_Icc_self hsIoo))).mono
          (by simpa only [interior_Icc] using Ioo_subset_Icc_self.trans hsub)
      · intro s hs
        have hsIoo : s ∈ Ioo 0 t := by simpa only [interior_Icc, Set.mem_Ioo] using hs
        have hs_mem : s ∈ Ico 0 tStar := hsub (Ioo_subset_Icc_self hsIoo)
        have hpt : 0 < φ s := (mem_positiveOrthant_iff.mp (hpos s hs_mem)) 0
        have hmul : lam * φ s ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hlam (sq_nonneg _)
        linarith
    exact hanti (left_mem_Icc.mpr ht.1) (right_mem_Icc.mpr ht.1) ht.1
  have hbdd : ∀ t ∈ Ico 0 tStar, ‖x t‖ ≤ φ 0 := by
    intro t ht
    have hpt : 0 < φ t := (mem_positiveOrthant_iff.mp (hpos t ht)) 0
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
    have hnorm : √(φ t ^ 2) = φ t := Real.sqrt_sq hpt.le
    simpa [φ, hnorm] using hle_init t ht
  have hbig := hblow.eventually (eventually_ge_atTop (φ 0 + 1))
  obtain ⟨t, htIoo, htbig⟩ := (Filter.Eventually.and (Ioo_mem_nhdsLT htStar) hbig).exists
  have hle := hbdd t ⟨htIoo.1.le, htIoo.2⟩
  linarith

end ExDeg

/-! ### Example `ex:pos`: Planar Quadratic System with Positive Discriminant `X_P = {0, -1}` -/

section ExPos

/-- Parameterized planar quadratic system `ẋ₁ = x₁² - λ x₂²`, `ẋ₂ = x₂² - (1 + λ) x₁²`
(`ex:pos`, `BlowupLandscapesarxiv.tex:794-795`). -/
noncomputable def exPosField : ParamPolyField 2 1 :=
  ![MvPolynomial.X (Sum.inl 0) ^ 2 - MvPolynomial.X (Sum.inr 0) * MvPolynomial.X (Sum.inl 1) ^ 2,
    MvPolynomial.X (Sum.inl 1) ^ 2 -
      (1 + MvPolynomial.X (Sum.inr 0)) * MvPolynomial.X (Sum.inl 0) ^ 2]

theorem exPosField_def :
    exPosField =
      ![MvPolynomial.X (Sum.inl 0) ^ 2 -
          MvPolynomial.X (Sum.inr 0) * MvPolynomial.X (Sum.inl 1) ^ 2,
        MvPolynomial.X (Sum.inl 1) ^ 2 -
          (1 + MvPolynomial.X (Sum.inr 0)) * MvPolynomial.X (Sum.inl 0) ^ 2] := (rfl)

private lemma specializeParam_exPosField_zero (lam : ℝ) :
    specializeParam exPosField ![lam] 0 =
      MvPolynomial.X 0 ^ 2 - MvPolynomial.C lam * MvPolynomial.X 1 ^ 2 := by
  rw [specializeParam_apply, exPosField_def]; simp [MvPolynomial.eval₂_sub]

private lemma specializeParam_exPosField_one (lam : ℝ) :
    specializeParam exPosField ![lam] 1 =
      MvPolynomial.X 1 ^ 2 - MvPolynomial.C (1 + lam) * MvPolynomial.X 0 ^ 2 := by
  rw [specializeParam_apply, exPosField_def]; simp [MvPolynomial.eval₂_sub, add_comm]

/-- The state degree of `exPosField` is `2` for every parameter `λ ∈ ℝ`. -/
theorem polyFieldDeg_exPosField (lam : ℝ) :
    polyFieldDeg (specializeParam exPosField ![lam]) = 2 := by
  have hd0 : (specializeParam exPosField ![lam] 0).totalDegree ≤ 2 := by
    rw [specializeParam_exPosField_zero, sub_eq_add_neg]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · rw [MvPolynomial.totalDegree_X_pow]
    · rw [MvPolynomial.totalDegree_neg]
      exact (MvPolynomial.totalDegree_mul _ _).trans (by
        rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X_pow, zero_add])
  have hd1 : (specializeParam exPosField ![lam] 1).totalDegree ≤ 2 := by
    rw [specializeParam_exPosField_one, sub_eq_add_neg]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · rw [MvPolynomial.totalDegree_X_pow]
    · rw [MvPolynomial.totalDegree_neg]
      exact (MvPolynomial.totalDegree_mul _ _).trans (by
        rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X_pow, zero_add])
  have hd0_eq : (specializeParam exPosField ![lam] 0).totalDegree = 2 := by
    have hhom : (specializeParam exPosField ![lam] 0).IsHomogeneous 2 := by
      rw [specializeParam_exPosField_zero]
      exact (isHomogeneous_X_pow 0 2).sub (isHomogeneous_C_mul_X_pow lam 1 2)
    refine hhom.totalDegree ?_
    intro h0
    have hev := congr_arg (MvPolynomial.eval ![1, 0]) h0
    rw [specializeParam_exPosField_zero] at hev
    simp at hev
  rw [polyFieldDeg_def]
  refine le_antisymm (Finset.sup_le fun i _ ↦ by fin_cases i <;> [exact hd0; exact hd1]) ?_
  calc
    2 = (specializeParam exPosField ![lam] 0).totalDegree := hd0_eq.symm
    _ ≤ Finset.univ.sup fun i ↦ (specializeParam exPosField ![lam] i).totalDegree :=
        Finset.le_sup (f := fun i ↦ (specializeParam exPosField ![lam] i).totalDegree)
          (Finset.mem_univ (0 : Fin 2))

/-- `exPosField` is homogeneous of degree `2`, so `f₂ = f`. -/
theorem homogTerm_exPosField (lam : ℝ) :
    homogTerm (specializeParam exPosField ![lam]) 2 = specializeParam exPosField ![lam] := by
  ext1 i
  rw [homogTerm_apply]
  fin_cases i <;> dsimp only
  · change (MvPolynomial.homogeneousComponent 2) (specializeParam exPosField ![lam] (0 : Fin 2)) =
        specializeParam exPosField ![lam] (0 : Fin 2)
    rw [specializeParam_exPosField_zero]
    exact MvPolynomial.homogeneousComponent_eq_self
      ((isHomogeneous_X_pow 0 2).sub (isHomogeneous_C_mul_X_pow lam 1 2))
  · change (MvPolynomial.homogeneousComponent 2) (specializeParam exPosField ![lam] (1 : Fin 2)) =
        specializeParam exPosField ![lam] (1 : Fin 2)
    rw [specializeParam_exPosField_one]
    exact MvPolynomial.homogeneousComponent_eq_self
      ((isHomogeneous_X_pow 1 2).sub (isHomogeneous_C_mul_X_pow (1 + lam) 0 2))

private lemma eval_homogTerm_exPosField (lam : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    evalPolyField (homogTerm (specializeParam exPosField ![lam]) 2) z =
      WithLp.toLp 2 ![z 0 ^ 2 - lam * z 1 ^ 2, z 1 ^ 2 - (1 + lam) * z 0 ^ 2] := by
  rw [homogTerm_exPosField]
  ext i
  fin_cases i
  · simp [evalPolyField_apply, specializeParam_exPosField_zero]
  · simp [evalPolyField_apply, specializeParam_exPosField_one]

/-- Exact quartic formula for `g̃(z, λ)` on `exPosField` (`BlowupLandscapesarxiv.tex:815-826`). -/
theorem infTangentialField_exPosField (lam : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    infTangentialField (specializeParam exPosField ![lam]) 2 z =
      WithLp.toLp 2
        ![z 0 ^ 2 - lam * z 1 ^ 2 - z 0 ^ 4 + lam * z 0 ^ 2 * z 1 ^ 2 - z 0 * z 1 ^ 3 +
            (1 + lam) * z 0 ^ 3 * z 1,
          z 1 ^ 2 - (1 + lam) * z 0 ^ 2 - z 0 ^ 3 * z 1 + lam * z 0 * z 1 ^ 3 - z 1 ^ 4 +
            (1 + lam) * z 0 ^ 2 * z 1 ^ 2] := by
  rw [infTangentialField_apply, eval_homogTerm_exPosField, ODE.sphereProject_apply]
  have hinner :
      ⟪z, WithLp.toLp 2 ![z 0 ^ 2 - lam * z 1 ^ 2, z 1 ^ 2 - (1 + lam) * z 0 ^ 2]⟫ =
        z 0 ^ 3 - lam * z 0 * z 1 ^ 2 + z 1 ^ 3 - (1 + lam) * z 0 ^ 2 * z 1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  rw [hinner]
  ext i
  fin_cases i <;> simp <;> ring

/-- Values of `g̃` at the four coordinate-axis points on `S¹`
(`BlowupLandscapesarxiv.tex:829-832`). -/
theorem infTangentialField_exPosField_axes (lam : ℝ) :
    infTangentialField (specializeParam exPosField ![lam]) 2 (WithLp.toLp 2 ![0, 1]) =
        WithLp.toLp 2 ![-lam, 0] ∧
      infTangentialField (specializeParam exPosField ![lam]) 2 (WithLp.toLp 2 ![0, -1]) =
        WithLp.toLp 2 ![-lam, 0] ∧
      infTangentialField (specializeParam exPosField ![lam]) 2 (WithLp.toLp 2 ![1, 0]) =
        WithLp.toLp 2 ![0, -(lam + 1)] ∧
      infTangentialField (specializeParam exPosField ![lam]) 2 (WithLp.toLp 2 ![-1, 0]) =
        WithLp.toLp 2 ![0, -(lam + 1)] := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · rw [infTangentialField_exPosField]
    ext i; fin_cases i <;> simp <;> ring

/-- The positive discriminant locus of `exPosField` is `X_P = {0, -1}`
(`BlowupLandscapesarxiv.tex:834`). -/
theorem posDiscriminant_exPosField :
    posDiscriminant exPosField 2 = {lam | lam 0 = 0 ∨ lam 0 = -1} := by
  ext lam
  rw [mem_posDiscriminant_iff, Set.mem_ofPred_eq]
  have hlam : lam = ![lam 0] := by ext i; fin_cases i; rfl
  constructor
  · rintro ⟨z, hz, i, hzi⟩
    rw [hlam] at hz
    have hz' := (isEquilibriumAtInf_iff _ _ _).mp hz
    have hsq : z 0 ^ 2 + z 1 ^ 2 = 1 := (norm_eq_one_fin2_iff z).mp hz'.1
    fin_cases i <;> dsimp only at hzi
    · change z (0 : Fin 2) = 0 at hzi
      have hz1 : z 1 = 1 ∨ z 1 = -1 := sq_eq_one_iff.mp (by nlinarith [hzi, hsq])
      have heq : z = WithLp.toLp 2 ![0, 1] ∨ z = WithLp.toLp 2 ![0, -1] := by
        rcases hz1 with h1 | h1
        · left; ext j; fin_cases j <;> simp [hzi, h1]
        · right; ext j; fin_cases j <;> simp [hzi, h1]
      rcases heq with rfl | rfl
      · have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0)
          ((infTangentialField_exPosField_axes (lam 0)).1.symm.trans hz'.2)
        have h0' : -lam 0 = 0 := by simpa using h0
        exact Or.inl (by linarith)
      · have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0)
          ((infTangentialField_exPosField_axes (lam 0)).2.1.symm.trans hz'.2)
        have h0' : -lam 0 = 0 := by simpa using h0
        exact Or.inl (by linarith)
    · change z (1 : Fin 2) = 0 at hzi
      have hz0 : z 0 = 1 ∨ z 0 = -1 := sq_eq_one_iff.mp (by nlinarith [hzi, hsq])
      have heq : z = WithLp.toLp 2 ![1, 0] ∨ z = WithLp.toLp 2 ![-1, 0] := by
        rcases hz0 with h0 | h0
        · left; ext j; fin_cases j <;> simp [hzi, h0]
        · right; ext j; fin_cases j <;> simp [hzi, h0]
      rcases heq with rfl | rfl
      · have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1)
          ((infTangentialField_exPosField_axes (lam 0)).2.2.1.symm.trans hz'.2)
        have h1' : -(lam 0 + 1) = 0 := by simpa using h1
        exact Or.inr (by linarith)
      · have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1)
          ((infTangentialField_exPosField_axes (lam 0)).2.2.2.symm.trans hz'.2)
        have h1' : -(lam 0 + 1) = 0 := by simpa using h1
        exact Or.inr (by linarith)
  · rintro (h0 | hneg1)
    · refine ⟨WithLp.toLp 2 ![0, 1], (isEquilibriumAtInf_iff _ _ _).mpr ⟨?_, ?_⟩, 0, rfl⟩
      · rw [norm_eq_one_fin2_iff]; norm_num
      · rw [hlam, (infTangentialField_exPosField_axes (lam 0)).1, h0]
        ext i; fin_cases i <;> simp
    · refine ⟨WithLp.toLp 2 ![1, 0], (isEquilibriumAtInf_iff _ _ _).mpr ⟨?_, ?_⟩, 1, rfl⟩
      · rw [norm_eq_one_fin2_iff]; norm_num
      · rw [hlam, (infTangentialField_exPosField_axes (lam 0)).2.2.1, hneg1]
        ext i; fin_cases i <;> simp

end ExPos

end Papers.arxiv_2607_14269
