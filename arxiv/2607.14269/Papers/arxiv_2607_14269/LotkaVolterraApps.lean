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
public import Papers.arxiv_2607_14269.BlowupExistence
public import Papers.arxiv_2607_14269.PlanarNoBlowup
public import Papers.arxiv_2607_14269.TmaxCriterion

import PaperLib.Analysis.ODE.CompactExit
import Mathlib.Algebra.MvPolynomial.CommRing
import Papers.arxiv_2607_14269.BlowupDirection
import Papers.arxiv_2607_14269.PlanarFrame
import TauCeti.Analysis.ODE.ScalarComparison

/-!
# Generalized Lotka–Volterra and Generic Quadratic Applications

Section 4.1 (`fig:kolmogorov`) and Section 4.2 (`fig:2dquad2`, `fig:gen3d`) of Graf, Kevrekidis,
and Townsend, *Blow-up Parameter Landscapes for Polynomial Dynamical Systems*
(`arXiv:2607.14269v1`).

## Source correspondence
* `BlowupLandscapesarxiv.tex`: `fig:2dquad2` (`143–173`), `subsec:lv` & `fig:kolmogorov`
  (`296–350`), and `subsec:gen` & `fig:gen3d` (`353–400`).
-/

public section
open Filter Function Metric Set
open scoped RealInnerProductSpace Topology
namespace Papers.arxiv_2607_14269
open MvPolynomial (C X)

section Helpers
private noncomputable def coordCLM {d : ℕ} (k : Fin d) : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) k).comp
    (EuclideanSpace.equiv (Fin d) ℝ).toContinuousLinearMap
private lemma sol_coord_cont {d} {f : PolyField d} {x : ℝ → EuclideanSpace ℝ (Fin d)} {s}
    (h : IsSolutionOn f x s) (i) : ContinuousOn (fun t ↦ x t i) s := fun t ht ↦
  (coordCLM i).continuous.continuousWithinAt.comp
    ((isSolutionOn_iff _ _ _).mp h t ht).continuousWithinAt (mapsTo_univ _ _)
private lemma sol_coord_hasDerivAt {d} {f : PolyField d} {x : ℝ → EuclideanSpace ℝ (Fin d)} {T t}
    (h : IsSolutionOn f x (Ico 0 T)) (ht : t ∈ Ioo 0 T) (i) : HasDerivAt (fun s ↦ x s i)
    (evalPolyField f (x t) i) t := (coordCLM i).hasFDerivAt.comp_hasDerivAt t
  (((isSolutionOn_iff _ _ _).mp h t ⟨ht.1.le, ht.2⟩).hasDerivAt (Ico_mem_nhds ht.1 ht.2))
private lemma norm_eq_one_fin2_iff (z : EuclideanSpace ℝ (Fin 2)) : ‖z‖ = 1 ↔ z 0 ^ 2 + z 1 ^ 2 = 1
  := by rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, norm_sq_fin2]
private lemma norm_eq_one_fin3_iff (z : EuclideanSpace ℝ (Fin 3)) :
    ‖z‖ = 1 ↔ z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.norm_eq, Real.sq_sqrt
    (by positivity), Fin.sum_univ_three]; simp [Real.norm_eq_abs, sq_abs, add_assoc]
private lemma norm_diag3 : ‖(WithLp.toLp 2 ![1 / √3, 1 / √3, 1 / √3] : EuclideanSpace ℝ (Fin 3))‖
    = 1 := by rw [norm_eq_one_fin3_iff]; simp [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
private lemma false_of_blowup_coord_bd {d} {x : ℝ → EuclideanSpace ℝ (Fin d)} {tStar B : ℝ}
    (ht : 0 < tStar) (ho : ∀ t ∈ Ico 0 tStar, x t ∈ PositiveOrthant d) (hb : Tendsto
    (fun t ↦ ‖x t‖) (𝓝[<] tStar) atTop) (hbd : ∀ t ∈ Ico 0 tStar, (∑ i, x t i) ≤ B) : False := by
  obtain ⟨t, h1, h2⟩ := ((tendsto_atTop.mp hb (B + 1)).and (Ioo_mem_nhdsLT ht)).exists
  have hp i := (mem_positiveOrthant_iff.mp (ho t ⟨h2.1.le, h2.2⟩) i).le
  have hnorm : ‖x t‖ ≤ ∑ i, x t i := EuclideanSpace.norm_eq (x t) ▸ Real.sqrt_le_iff.mpr
    ⟨Finset.sum_nonneg fun i _ ↦ hp i, (Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
      fun i _ ↦ hp i).trans_eq' (by simp [Real.norm_eq_abs, sq_abs])⟩
  linarith [hbd t ⟨h2.1.le, h2.2⟩, h1, hnorm]
private lemma no_blowup_unpack {d} {f : PolyField d} (h : ∀ {tStar : ℝ} {x}, 0 < tStar →
    IsSolutionOn f x (Ico 0 tStar) → (∀ t ∈ Ico 0 tStar, x t ∈ PositiveOrthant d) → Tendsto
    (fun t ↦ ‖x t‖) (𝓝[<] tStar) atTop → False) : ¬ SystemHasPositiveOrthantBlowup f := by
  rintro hb; obtain ⟨_, hx₀⟩ := (systemHasPositiveOrthantBlowup_iff _).mp hb
  obtain ⟨_, _, hT, _, _, hs, ho, hb'⟩ := (hasPositiveOrthantBlowup_iff _ _).mp hx₀
  exact h hT hs ho hb'
private lemma eq_rad_of_homog_smul {d n} {f : PolyField d} {z : EuclideanSpace ℝ (Fin d)} {c}
    (hz : ‖z‖ = 1) (hf : evalPolyField (homogTerm f n) z = c • z) : IsEquilibriumAtInf f n z ∧
    radialEigenvalue f n z = -c := ⟨(isEquilibriumAtInf_iff _ _ _).mpr ⟨hz, by
  simp [infTangentialField_apply, hf, ODE.sphereProject_apply, inner_smul_right, hz]⟩, by
  simp [radialEigenvalue_apply, hf, inner_smul_right, hz]⟩
private lemma isHomogeneous_C_mul_X_mul_X {d} (c : ℝ) (i j : Fin d) : (C c * (X i * X j) :
    MvPolynomial (Fin d) ℝ).IsHomogeneous 2 := (MvPolynomial.isHomogeneous_C _ c).mul
  ((MvPolynomial.isHomogeneous_X ℝ i).mul (MvPolynomial.isHomogeneous_X ℝ j))
private lemma polyFieldDeg_le_of_isHomogeneous {d n} {f : PolyField d}
    (hf : ∀ i, (f i).IsHomogeneous n) : polyFieldDeg f ≤ n := polyFieldDeg_def f ▸ Finset.sup_le
  fun i _ ↦ dite (f i = 0) (fun h0 ↦ by simp [h0]) fun h0 ↦ ((hf i).totalDegree h0).le
private lemma homogTerm_eq_self_of_isHomogeneous {d n} {f : PolyField d}
    (hf : ∀ i, (f i).IsHomogeneous n) : homogTerm f n = f :=
  funext fun i ↦ (homogTerm_apply f n i).trans (MvPolynomial.homogeneousComponent_eq_self (hf i))
private lemma bounded_of_deriv_le_mul_on_Ico {tStar} (htStar : 0 < tStar) {φ φ' : ℝ → ℝ}
    (hcont : ContinuousOn φ (Ico 0 tStar)) (hnn : ∀ t ∈ Ico 0 tStar, 0 ≤ φ t) {K} (hK : 0 ≤ K)
    (hderiv : ∀ t ∈ Ioo 0 tStar, HasDerivAt φ (φ' t) t ∧ φ' t ≤ K * φ t) : ∀ t ∈ Ico 0 tStar,
    φ t ≤ φ 0 * Real.exp (K * tStar) := fun t ht ↦ (eq_or_lt_of_le ht.1).elim (fun h ↦ h ▸
  (mul_one _).symm.trans_le (mul_le_mul_of_nonneg_left (Real.one_le_exp (mul_nonneg hK
    htStar.le)) (hnn 0 ⟨le_rfl, htStar⟩))) fun htp ↦ (TauCeti.le_mul_exp_integral_of_deriv_le_mul
    htp.le (hcont.mono fun _ hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩) continuousOn_const
    intervalIntegrable_const (fun s hs ↦ (hderiv s ⟨hs.1, hs.2.trans ht.2⟩).1) fun s hs ↦
    (hderiv s ⟨hs.1, hs.2.trans ht.2⟩).2).trans (by
      simpa [smul_eq_mul] using mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        ((mul_le_mul_of_nonneg_right ht.2.le hK).trans_eq (mul_comm _ _)))
        (hnn 0 ⟨le_rfl, htStar⟩))
private lemma blowup_cone3 {d} {f : PolyField d} {invSet : Set (EuclideanSpace ℝ (Fin d))} {x₀}
    (hx₀ : x₀ ∈ PositiveOrthant d) (hinv : ∀ T > 0, ∀ x, IsSolutionOn f x (Ico 0 T) → x 0 = x₀ →
    ∀ t ∈ Ico 0 T, x t ∈ invSet) (c : Fin 3 → ℝ) (w : Fin 3 → Fin d → ℝ) (h0 : ∀ i, 0 < c i +
    ∑ j, w i j * x₀ j) (hexit : ∀ u ∈ invSet, (∀ i, 0 ≤ c i + ∑ j, w i j * u j) → ∀ i, c i + ∑ j,
    w i j * u j = 0 → 0 < ∑ j, w i j * evalPolyField f u j) (hco : ∀ u ∈ invSet, (∀ i, 0 < c i +
    ∑ j, w i j * u j) → u ∈ PositiveOrthant d) (k : Fin d) {rc : ℝ} (hrc : 0 < rc) (hric : ∀ u ∈
    invSet, (∀ i, 0 < c i + ∑ j, w i j * u j) → rc * u k ^ 2 ≤ evalPolyField f u k) :
    SystemHasPositiveOrthantBlowup f := by
  let v (i : Fin 3) (u : EuclideanSpace ℝ (Fin d)) := c i + ∑ j, w i j * u j
  have hcone T (hT : 0 < T) x (hsol : IsSolutionOn f x (Ico 0 T)) (hx0 : x 0 = x₀) t
      (ht : t ∈ Ico 0 T) i : 0 < v i (x t) := by
    by_contra hnot; push Not at hnot
    let S := ⋃ j : Fin 3, Icc 0 t ∩ (fun s ↦ v j (x s)) ⁻¹' Iic 0; let t₀ := sInf S
    have hIcc : Icc 0 t ⊆ Ico 0 T := fun _ hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩
    have hc j : ContinuousOn (fun s ↦ v j (x s)) (Ico 0 T) := continuousOn_const.add
      (continuousOn_finsetSum _ fun m _ ↦ continuousOn_const.mul (sol_coord_cont hsol m))
    have hSb : BddBelow S := ⟨0, fun _ hs ↦ (mem_iUnion.mp hs).elim fun _ h ↦ h.1.1⟩
    obtain ⟨i₀, ht₀, hi₀⟩ := mem_iUnion.mp ((isClosed_iUnion_of_finite fun j ↦ ((hc j).mono
      hIcc).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic).csInf_mem ⟨t, mem_iUnion.mpr
      ⟨i, ⟨ht.1, le_rfl⟩, hnot⟩⟩ hSb)
    have ht₀p : 0 < t₀ := lt_of_le_of_ne ht₀.1 fun h ↦ by
      have hle : v i₀ (x t₀) ≤ 0 := hi₀
      rw [← h, hx0] at hle
      exact not_lt.mpr hle (h0 i₀)
    have hsp s (hs : s ∈ Ico 0 t₀) j : 0 < v j (x s) := lt_of_not_ge fun hle ↦ absurd (csInf_le hSb
      (mem_iUnion.mpr ⟨j, ⟨hs.1, hs.2.le.trans ht₀.2⟩, hle⟩)) (not_le.mpr hs.2)
    have hnn j : 0 ≤ v j (x t₀) := ge_of_tendsto ((((hc j).mono hIcc) _ ht₀).tendsto.mono_left <|
      nhdsWithin_le_iff.mpr <| mem_of_superset (Ioo_mem_nhdsLT ht₀p) fun _ hs ↦ ⟨hs.1.le,
      hs.2.le.trans ht₀.2⟩) (eventually_of_mem (Ioo_mem_nhdsLT ht₀p) fun s hs ↦
      (hsp s ⟨hs.1.le, hs.2⟩ j).le)
    have hφ0 : v i₀ (x t₀) = 0 := le_antisymm hi₀ (hnn i₀)
    exact absurd (hexit (x t₀) (hinv T hT x hsol hx0 _ ⟨ht₀p.le, ht₀.2.trans_lt ht.2⟩) hnn i₀
      hφ0) (not_lt.mpr <| le_of_tendsto ((hasDerivAt_iff_tendsto_slope.mp (((hasDerivAt_const t₀
      (c i₀)).fun_add (HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ (sol_coord_hasDerivAt hsol
      ⟨ht₀p, ht₀.2.trans_lt ht.2⟩ j).const_mul (w i₀ j))).congr_deriv (zero_add _))).mono_left <|
      nhdsWithin_mono _ fun _ ↦ ne_of_lt) (eventually_of_mem (Ioo_mem_nhdsLT ht₀p) fun s hs ↦ by
      rw [slope_def_field, show c i₀ + ∑ j, w i₀ j * x t₀ j = 0 from hφ0, sub_zero]
      exact div_nonpos_of_nonneg_of_nonpos (hsp s ⟨hs.1.le, hs.2⟩ i₀).le (sub_neg.mpr hs.2).le))
  rcases ODE.exists_globalForwardODESol_or_compact_exit isOpen_univ (fun _ hx ↦
    (contDiff_evalPolyField f (k := 1)).locallyLipschitz.locallyLipschitzOn hx) (mem_univ x₀) with
    ⟨x, hxg, _⟩ | ⟨tStar, htStar, x, _, hxi, _, hex⟩
  · have hsg U : IsSolutionOn f x (Ico 0 U) :=
      (isSolutionOn_iff _ _ _).mpr fun _ hs ↦ (hxg.hasDerivWithinAt hs.1).mono Ico_subset_Ici_self
    have hgt t (ht : 0 ≤ t) := And.intro (hinv _ (by linarith) x (hsg (t + 1)) hxg.apply_zero t
      ⟨ht, lt_add_one t⟩) (hcone _ (by linarith) x (hsg (t +
        1)) hxg.apply_zero t ⟨ht, lt_add_one t⟩)
    have hy0 := hxg.apply_zero.symm ▸ mem_positiveOrthant_iff.mp hx₀ k
    let T := (rc * x 0 k)⁻¹ + 1; have hT := add_pos (inv_pos.mpr (mul_pos hrc hy0)) one_pos
    have hpos t (ht : 0 ≤ t) := mem_positiveOrthant_iff.mp (hco _ (hgt t ht).1 (hgt t ht).2) k
    have hwd t (ht : t ∈ Ioo 0 T) := ((sol_coord_hasDerivAt (hsg (T + 1)) ⟨ht.1, ht.2.trans
      (lt_add_one T)⟩ k).inv (hpos t ht.1.le).ne').fun_add (((hasDerivAt_id t).const_mul
      rc).congr_deriv (mul_one rc))
    have hle := antitoneOn_of_deriv_nonpos (f := fun t ↦ (x t k)⁻¹ + rc * t) (convex_Icc 0 T)
      ((((sol_coord_cont (hsg (T + 1)) k).mono (Icc_subset_Ico_right (lt_add_one T))).inv₀ fun t
        ht ↦ (hpos t ht.1).ne').add (continuousOn_const.mul continuousOn_id)) (fun t ht ↦ by
        rw [interior_Icc] at ht
        exact (hwd t ht).differentiableAt.differentiableWithinAt) (fun t ht ↦ by
        rw [interior_Icc] at ht
        rw [show deriv (fun t ↦ (x t k)⁻¹ + rc * t) t = -evalPolyField f (x t) k / x t k ^ 2 + rc
          from (hwd t ht).deriv, neg_div, add_comm, ← sub_eq_add_neg, sub_nonpos]
        exact (le_div_iff₀ (sq_pos_of_pos (hpos t ht.1.le))).mpr (hric _ (hgt t ht.1.le).1
          (hgt t ht.1.le).2)) (left_mem_Icc.mpr hT.le) (right_mem_Icc.mpr hT.le) hT.le
    linarith [inv_pos.mpr (hpos T hT.le), show rc * T = (x 0 k)⁻¹ + rc from by
      dsimp [T]; field_simp [hrc.ne', hy0.ne']]
  · let hs := (isSolutionOn_iff f x (Ico 0 tStar)).mpr fun _ ↦ hxi.hasDerivWithinAt
    exact (systemHasPositiveOrthantBlowup_iff f).mpr ⟨x₀, (hasPositiveOrthantBlowup_iff f x₀).mpr
      ⟨hx₀, tStar, htStar, x, hxi.apply_zero, hs, fun t ht ↦ hco _ (hinv tStar htStar x hs
      hxi.apply_zero t ht) (hcone tStar htStar x hs hxi.apply_zero t ht),
      ODE.tendsto_norm_atTop_of_compact_exit fun K hK ↦ hex K hK (subset_univ K)⟩⟩
end Helpers

/-! ### 1. Generalized Lotka–Volterra Framework (`subsec:lv`) -/
section GLVFramework
/-- Generalized Lotka–Volterra vector field `ẋ_i = x_i (r_i + ∑_j A_{ij} x_j)` on `ℝ^d`. -/
noncomputable def glvField {d : ℕ} (r : Fin d → ℝ) (A : Matrix (Fin d) (Fin d) ℝ) : PolyField d :=
  fun i ↦ X i * (C (r i) + ∑ j : Fin d, C (A i j) * X j)
theorem glvField_def {d : ℕ} (r : Fin d → ℝ) (A : Matrix (Fin d) (Fin d) ℝ) : glvField r A =
    fun i ↦ X i * (C (r i) + ∑ j : Fin d, C (A i j) * X j) := (rfl)
theorem glvField_apply {d : ℕ} (r : Fin d → ℝ) (A : Matrix (Fin d) (Fin d) ℝ) (i : Fin d) :
    glvField r A i = X i * (C (r i) + ∑ j : Fin d, C (A i j) * X j) := (rfl)
theorem evalPolyField_glvField_apply {d : ℕ} (r : Fin d → ℝ) (A : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) : evalPolyField (glvField r A) x i = x i * (r i +
    ∑ j : Fin d, A i j * x j) := by simp [evalPolyField_apply, glvField_apply]
/-- Rescaled generalized Lotka–Volterra field `ẋ_i = r_i x_i (1 - ∑_j A_{ij} x_j)` on `ℝ^d`. -/
noncomputable def glvScaledField {d : ℕ} (r : Fin d → ℝ) (A : Matrix (Fin d) (Fin d) ℝ) :
    PolyField d := fun i ↦ C (r i) * X i * (1 - ∑ j : Fin d, C (A i j) * X j)
theorem glvScaledField_def {d : ℕ} (r : Fin d → ℝ) (A : Matrix (Fin d) (Fin d) ℝ) : glvScaledField
    r A = fun i ↦ C (r i) * X i * (1 - ∑ j : Fin d, C (A i j) * X j) := (rfl)
theorem glvScaledField_eq_glvField {d : ℕ} (r : Fin d → ℝ) (A : Matrix (Fin d) (Fin d) ℝ) :
    glvScaledField r A = glvField r (Matrix.of fun i j ↦ -(r i * A i j)) := by
  ext1 i; rw [glvScaledField_def, glvField_def]; simp only [mul_one, mul_add, Finset.mul_sum,
    sub_eq_add_neg, ← Finset.sum_neg_distrib, Matrix.of_apply, map_neg, map_mul]
  exact congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun _ _ ↦ by ring)
theorem evalPolyField_glvScaledField_apply {d : ℕ} (r : Fin d → ℝ) (A : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) : evalPolyField (glvScaledField r A) x i = r i * x i
    * (1 - ∑ j : Fin d, A i j * x j) := by simp [evalPolyField_apply, glvScaledField_def]
/-- Every generalized Lotka–Volterra vector field has degree at most `2`. -/
theorem polyFieldDeg_glvField_le {d : ℕ} (r : Fin d → ℝ) (A : Matrix (Fin d) (Fin d) ℝ) :
    polyFieldDeg (glvField r A) ≤ 2 := polyFieldDeg_def _ ▸ Finset.sup_le fun i _ ↦
  (MvPolynomial.totalDegree_mul _ _).trans <| Nat.add_le_add (MvPolynomial.totalDegree_X i).le
    ((MvPolynomial.totalDegree_add _ _).trans <| max_le ((MvPolynomial.totalDegree_C _).le.trans
      zero_le_one) (MvPolynomial.totalDegree_finsetSum_le fun _ _ ↦ (MvPolynomial.totalDegree_mul
        _ _).trans (by rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X, zero_add])))
theorem polyFieldDeg_glvScaledField_le {d : ℕ} (r : Fin d → ℝ) (A : Matrix (Fin d) (Fin d) ℝ) :
    polyFieldDeg (glvScaledField r A) ≤ 2 :=
  (glvScaledField_eq_glvField r A).symm ▸ polyFieldDeg_glvField_le _ _
/-- The degree-`2` homogeneous part of `glvField r A` is independent of `r`. -/
theorem homogTerm_glvField_two {d : ℕ} (r : Fin d → ℝ) (A : Matrix (Fin d) (Fin d) ℝ) :
    homogTerm (glvField r A) 2 = glvField 0 A := by
  ext1 i; rw [homogTerm_apply, glvField_apply, glvField_apply, mul_add, map_add, Finset.mul_sum,
    map_sum, MvPolynomial.homogeneousComponent_eq_zero 2 (X i * C (r i)) ((
    MvPolynomial.totalDegree_mul _ _).trans_lt (by simp)), zero_add, Finset.sum_congr rfl fun j _ ↦
    (show X i * (C (A i j) * X j) = C (A i j) * (X i * X j) by ring) ▸
    MvPolynomial.homogeneousComponent_eq_self (isHomogeneous_C_mul_X_mul_X (A i j) i j),
    ← Finset.mul_sum]; simp
theorem homogTerm_glvScaledField_two {d : ℕ} (r : Fin d → ℝ) (A : Matrix (Fin d) (Fin d) ℝ) :
    homogTerm (glvScaledField r A) 2 = glvField 0 (Matrix.of fun i j ↦ -(r i * A i j)) :=
  (glvScaledField_eq_glvField r A).symm ▸ homogTerm_glvField_two _ _
theorem infTangentialField_glvField_two {d : ℕ} (r : Fin d → ℝ) (A : Matrix (Fin d) (Fin d) ℝ) :
    infTangentialField (glvField r A) 2 = infTangentialField (glvField 0 A) 2 := by
  ext z i; simp [infTangentialField_apply, homogTerm_glvField_two]
theorem radialEigenvalue_glvField_two {d : ℕ} (r : Fin d → ℝ) (A : Matrix (Fin d) (Fin d) ℝ) :
    radialEigenvalue (glvField r A) 2 = radialEigenvalue (glvField 0 A) 2 := by
  ext z; simp [radialEigenvalue_apply, homogTerm_glvField_two]
theorem isEquilibriumAtInf_glvField_two_iff {d : ℕ} (r : Fin d → ℝ)
    (A : Matrix (Fin d) (Fin d) ℝ) (z : EuclideanSpace ℝ (Fin d)) : IsEquilibriumAtInf
    (glvField r A) 2 z ↔ IsEquilibriumAtInf (glvField 0 A) 2 z := by
  simp [isEquilibriumAtInf_iff, infTangentialField_glvField_two]
theorem isHyperbolicAtInf_glvField_two_iff {d : ℕ} (r : Fin d → ℝ)
    (A : Matrix (Fin d) (Fin d) ℝ) (z : EuclideanSpace ℝ (Fin d)) : IsHyperbolicAtInf
    (glvField r A) 2 z ↔ IsHyperbolicAtInf (glvField 0 A) 2 z := by
  simp [isHyperbolicAtInf_iff, isEquilibriumAtInf_glvField_two_iff, infTangentialField_glvField_two]
/-- Parameter families sharing the same degree-`n` homogeneous part share all five discriminants. -/
theorem discriminants_eq_of_homogTerm_eq {d m n : ℕ} {F₁ F₂ : ParamPolyField d m}
    (h : ∀ lam, homogTerm (specializeParam F₁ lam) n = homogTerm (specializeParam F₂ lam) n) :
    algDiscriminant F₁ n = algDiscriminant F₂ n ∧ radDiscriminant F₁ n = radDiscriminant F₂ n ∧
      stabDiscriminant F₁ n = stabDiscriminant F₂ n ∧ degDiscriminant F₁ n = degDiscriminant F₂ n
      ∧ posDiscriminant F₁ n = posDiscriminant F₂ n := by
  have hi l : infTangentialField (specializeParam F₁ l) n = infTangentialField (specializeParam F₂
    l) n := (by ext z i; simp [infTangentialField_apply, h l])
  have hr l : radialEigenvalue (specializeParam F₁ l) n = radialEigenvalue (specializeParam F₂ l)
    n := (by ext z; simp [radialEigenvalue_apply, h l])
  simp only [Set.ext_iff, mem_algDiscriminant_iff, mem_radDiscriminant_iff,
    mem_stabDiscriminant_iff, mem_degDiscriminant_iff, mem_posDiscriminant_iff,
    isEquilibriumAtInf_iff, hi, hr, h, iff_self, implies_true, and_self]
/-- **Positive-orthant invariance of gLV flows**. -/
theorem positiveOrthant_invariant_of_glvField {d : ℕ} {r : Fin d → ℝ} {A : Matrix (Fin d) (Fin d) ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin d)} {T : ℝ} (hsol : IsSolutionOn (glvField r A) x (Ico 0 T))
    (hx₀ : x 0 ∈ PositiveOrthant d) : ∀ t ∈ Ico 0 T, x t ∈ PositiveOrthant d := fun t ht ↦
  (eq_or_lt_of_le ht.1).elim (fun h ↦ h ▸ hx₀) fun htp ↦ mem_positiveOrthant_iff.mpr fun i ↦ by
    have hxj j := (sol_coord_cont hsol j).mono fun _ (hs : _ ∈ Icc 0 t) ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩
    have hq : ContinuousOn (fun s ↦ -(r i + ∑ j : Fin d, A i j * x s j)) (Icc 0 t) :=
      (continuousOn_const.add (continuousOn_finsetSum Finset.univ fun j _ ↦
        continuousOn_const.mul (hxj j))).neg
    exact lt_of_lt_of_le (mul_pos (mem_positiveOrthant_iff.mp hx₀ i) (Real.exp_pos _))
      (TauCeti.mul_exp_neg_integral_le_of_deriv_add_mul_nonneg htp.le (hxj i)
      (hq.mono Ioo_subset_Icc_self) (hq.intervalIntegrable_of_Icc htp.le) (fun s hs ↦
      (sol_coord_hasDerivAt hsol ⟨hs.1, hs.2.trans ht.2⟩ i).congr_deriv
      (evalPolyField_glvField_apply r A (x s) i)) fun _ _ ↦ le_of_eq (by dsimp; ring))
theorem positiveOrthant_invariant_of_glvScaledField {d : ℕ} {r : Fin d → ℝ} {A : Matrix (Fin d)
    (Fin d) ℝ} {x : ℝ → EuclideanSpace ℝ (Fin d)} {T : ℝ} (hsol : IsSolutionOn (glvScaledField r
    A) x (Ico 0 T)) (hx₀ : x 0 ∈ PositiveOrthant d) : ∀ t ∈ Ico 0 T, x t ∈ PositiveOrthant d :=
  positiveOrthant_invariant_of_glvField (glvScaledField_eq_glvField r A ▸ hsol) hx₀
end GLVFramework

/-! ### 2. Six `fig:kolmogorov` Generalized Lotka–Volterra Models (`lines 317–344`) -/
section KolmogorovModels
/-! #### (a) Cyclic Three-Species Competition (`mayLeonardField`) -/
/-- **May–Leonard cyclic competition** (`fig:kolmogorov` (a)). -/
noncomputable def mayLeonardField : ParamPolyField 3 2 := fun i ↦ X (Sum.inl i) *
  (1 - X (Sum.inl i) - X (Sum.inr 0) * X (Sum.inl (i + 1)) - X (Sum.inr 1) * X (Sum.inl (i - 1)))
@[simp] theorem specializeParam_mayLeonardField (a b : ℝ) : specializeParam mayLeonardField
    ![a, b] = glvField (fun _ ↦ 1) (Matrix.of fun i j : Fin 3 ↦ if j = i then -1 else
    if j = i + 1 then -a else -b) := by
  ext1 i; rw [specializeParam_apply, mayLeonardField, glvField_apply]; have h2 : (-1 : Fin 3) = 2
    := rfl; fin_cases i <;> [simp [Fin.sum_univ_three, h2]; simp [Fin.sum_univ_three];
    simp [Fin.sum_univ_three]] <;> ring
theorem polyFieldDeg_mayLeonardField_le (a b : ℝ) : polyFieldDeg (specializeParam mayLeonardField
    ![a, b]) ≤ 2 := (specializeParam_mayLeonardField a b).symm ▸ polyFieldDeg_glvField_le _ _
theorem homogTerm_mayLeonardField_two (a b : ℝ) : homogTerm (specializeParam mayLeonardField
    ![a, b]) 2 = glvField 0 (Matrix.of fun i j : Fin 3 ↦ if j = i then -1 else if j = i + 1 then
    -a else -b) := by rw [specializeParam_mayLeonardField, homogTerm_glvField_two]
/-- Diagonal equilibrium `(1/√3, 1/√3, 1/√3)` in `(0, ∞)^3` with `μ_⊥ = (1 + a + b) / √3`. -/
theorem isEquilibriumAtInf_mayLeonardField_diag (a b : ℝ) :
    let z : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1 / √3, 1 / √3, 1 / √3]
    z ∈ PositiveOrthant 3 ∧ IsEquilibriumAtInf (specializeParam mayLeonardField ![a, b]) 2 z ∧
      radialEigenvalue (specializeParam mayLeonardField ![a, b]) 2 z = (1 + a + b) / √3 := by
  intro z; obtain ⟨he, hr⟩ := eq_rad_of_homog_smul (f := specializeParam mayLeonardField ![a, b])
    (n := 2) (z := z) (c := -(1 + a + b) / √3) norm_diag3 (by
      rw [homogTerm_mayLeonardField_two]
      ext i; dsimp [z]; simp only [evalPolyField_glvField_apply, Pi.zero_apply, zero_add]
      fin_cases i <;> simp [Fin.sum_univ_three] <;> ring)
  exact ⟨mem_positiveOrthant_iff.mpr fun i ↦ by fin_cases i <;> dsimp [z] <;> positivity,
    he, hr.trans (by ring)⟩
/-- Coordinate unit vectors are equilibria at infinity of `mayLeonardField` with `μ_⊥ = 1`. -/
theorem isEquilibriumAtInf_mayLeonardField_axes (a b : ℝ) (k : Fin 3) :
    let e : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single k 1
    IsEquilibriumAtInf (specializeParam mayLeonardField ![a, b]) 2 e ∧
      radialEigenvalue (specializeParam mayLeonardField ![a, b]) 2 e = 1 := by
  intro e; simpa only [neg_neg] using eq_rad_of_homog_smul (f := specializeParam mayLeonardField
    ![a, b]) (n := 2) (z := e) (c := (-1 : ℝ)) (by simp [e]) (by
      rw [homogTerm_mayLeonardField_two]
      ext i; simp only [evalPolyField_glvField_apply, Pi.zero_apply, zero_add, PiLp.smul_apply,
        smul_eq_mul]; fin_cases k <;> fin_cases i <;> simp [e, PiLp.single_apply])
/-- Positive-orthant blow-up for `mayLeonardField` whenever `a + b < -1`. -/
theorem systemHasPositiveOrthantBlowup_mayLeonardField {a b : ℝ} (hab : a + b < -1) :
    SystemHasPositiveOrthantBlowup (specializeParam mayLeonardField ![a, b]) := by
  let c := -(1 + a + b); let ones : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 1, 1]
  let u t := (c * (2 * Real.exp (-t) - 1))⁻¹; let x t := u t • ones
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc : 0 < c := neg_pos.mpr (by linarith); have hi1 (j : Fin 3) : ones j = 1 := by
    fin_cases j <;> rfl
  have hu t (ht : t ∈ Ico 0 (Real.log 2)) : 0 < u t := inv_pos.mpr <| mul_pos hc <| by
    rw [Real.exp_neg, ← div_eq_mul_inv, sub_pos, lt_div_iff₀ (Real.exp_pos t)]
    linarith [Real.exp_log two_pos ▸ Real.exp_lt_exp.mpr ht.2]
  have hx t (ht : t ∈ Ico 0 (Real.log 2)) : x t ∈ PositiveOrthant 3 :=
    mem_positiveOrthant_iff.mpr fun i ↦ by simp [x, hi1 i, hu t ht]
  refine (systemHasPositiveOrthantBlowup_iff _).mpr ⟨x 0, (hasPositiveOrthantBlowup_iff _ _).mpr
    ⟨hx 0 ⟨le_rfl, hlog2⟩, Real.log 2, hlog2, x, rfl, (isSolutionOn_iff _ _ _).mpr fun t ht ↦ ?_,
    hx, ?_⟩⟩
  · have hne := (inv_pos.mp (hu t ht)).ne'
    have hdu : HasDerivAt u (2 * c * Real.exp (-t) * u t ^ 2) t :=
      (((((hasDerivAt_neg t).exp.const_mul 2).sub_const 1).const_mul c).inv hne).congr_deriv
        (by dsimp [u]; field_simp [hne])
    have hode : 2 * c * Real.exp (-t) * u t ^ 2 = u t * (1 + c * u t) := by
      dsimp [u]; field_simp [hne, right_ne_zero_of_mul hne]; ring
    exact (hdu.smul_const ones).hasDerivWithinAt.congr_deriv (by
      rw [specializeParam_mayLeonardField]; ext i
      simp only [evalPolyField_glvField_apply, PiLp.smul_apply, smul_eq_mul, hode]
      dsimp [c]; fin_cases i <;> simp [x, hi1, Fin.sum_univ_three, -mul_eq_mul_left_iff] <;> ring)
  · have hlim : Tendsto (fun t ↦ c * (2 * Real.exp (-t) - 1)) (𝓝[<] (Real.log 2)) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨by simpa [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
        using (((((Real.continuous_exp.comp continuous_neg).tendsto (Real.log 2)).mono_left
          nhdsWithin_le_nhds).const_mul 2).sub_const 1).const_mul c,
        eventually_of_mem (Ioo_mem_nhdsLT hlog2) fun t ht ↦ inv_pos.mp (hu t ⟨ht.1.le, ht.2⟩)⟩
    have ho : ‖ones‖ = √3 := (by rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]; norm_num [ones])
    exact (Filter.Tendsto.const_mul_atTop (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3))
      (tendsto_inv_nhdsGT_zero.comp hlim)).congr' (eventually_of_mem (Ioo_mem_nhdsLT hlog2) fun t
      ht ↦ by
        dsimp [x]
        rw [norm_smul, Real.norm_of_nonneg (hu t ⟨ht.1.le, ht.2⟩).le, ho, mul_comm])

/-! #### (b)–(c) Planar gLV Models (`tumorHostField`, `venturelliField`) -/
private lemma eval_glv2 (r : Fin 2 → ℝ) (a b : ℝ) (w : EuclideanSpace ℝ (Fin 2)) :
    evalPolyField (glvField r (Matrix.of ![![-1, a], ![b, -1]])) w 0 = w 0 * (r 0 - w 0 + a * w 1) ∧
    evalPolyField (glvField r (Matrix.of ![![-1, a], ![b, -1]])) w 1 = w 1 * (r 1 + b * w 0 - w 1)
  := by constructor <;> (rw [evalPolyField_glvField_apply]; congr 1; simp [Fin.sum_univ_two]; ring)
private lemma isEquilibriumAtInf_glv2_nonneg_iff (r : Fin 2 → ℝ) (a b : ℝ) (hne : ¬ (a = -1 ∧
    b = -1)) {z} (hnn : ∀ i, 0 ≤ z i) : IsEquilibriumAtInf (glvField r (Matrix.of ![![-1, a],
    ![b, -1]])) 2 z ↔ z = WithLp.toLp 2 ![1, 0] ∨ z = WithLp.toLp 2 ![0, 1] ∨ (0 < 1 + a ∧ 0 < 1
    + b ∧ z = WithLp.toLp 2 ![(1 + a) / √((1 + a) ^ 2 + (1 + b) ^ 2), (1 + b) / √((1 + a) ^ 2 +
    (1 + b) ^ 2)]) ∨ (1 + a < 0 ∧ 1 + b < 0 ∧ z = WithLp.toLp 2 ![-(1 + a) / √((1 + a) ^ 2 +
    (1 + b) ^ 2), -(1 + b) / √((1 + a) ^ 2 + (1 + b) ^ 2)]) := by
  let M := Matrix.of ![![-1, a], ![b, -1]]; let D := √((1 + a) ^ 2 + (1 + b) ^ 2)
  let p s : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![s * (1 + a) / D, s * (1 + b) / D]
  have hgt w (hw : ‖w‖ = 1) : infTangentialField (glvField r M) 2 w = 0 ↔
      w 0 * w 1 * ((1 + b) * w 0 - (1 + a) * w 1) = 0 := by
    have hrot : ⟪rot90 w, infTangentialField (glvField r M) 2 w⟫ =
        w 0 * w 1 * ((1 + b) * w 0 - (1 + a) * w 1) := by
      rw [infTangentialField_apply, homogTerm_glvField_two, ODE.sphereProject_apply,
        inner_sub_right, inner_smul_right, inner_rot90_self, mul_zero, sub_zero, inner_fin2,
        rot90_zero, rot90_one, (eval_glv2 0 a b w).1, (eval_glv2 0 a b w).2]; simp; ring
    have hd := fin2_eq_inner_smul_add hw (infTangentialField (glvField r M) 2 w)
    rw [infTangentialField_apply, ODE.inner_sphereProject_self hw _, zero_smul, zero_add,
      ← infTangentialField_apply] at hd
    exact ⟨fun h0 ↦ by rw [← hrot, h0, inner_zero_right], fun h0 ↦ by rw [hd, hrot, h0, zero_smul]⟩
  refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
  · obtain ⟨hw1, hg0⟩ := (isEquilibriumAtInf_iff _ _ _).mp hz
    have hsq := (norm_eq_one_fin2_iff z).mp hw1; have hpr := (hgt z hw1).mp hg0
    by_cases hz0 : z 0 = 0
    · simp [hz0] at hsq; right; left; ext i
      fin_cases i <;> simp [hz0, hsq.resolve_right (by linarith [hnn 1])]
    by_cases hz1 : z 1 = 0
    · simp [hz1] at hsq; left; ext i
      fin_cases i <;> simp [hsq.resolve_right (by linarith [hnn 0]), hz1]
    have hlin := sub_eq_zero.mp ((mul_eq_zero.mp hpr).resolve_left (mul_ne_zero hz0 hz1))
    have ha_ne : 1 + a ≠ 0 := fun ha0 ↦ hne ⟨by linarith, by
      rw [ha0, zero_mul] at hlin; linarith [(mul_eq_zero.mp hlin).resolve_right hz0]⟩
    have hDp : 0 < D := Real.sqrt_pos.mpr (by positivity)
    have hDz : (D * z 0) ^ 2 = (1 + a) ^ 2 ∧ (D * z 1) ^ 2 = (1 + b) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      exact ⟨by linear_combination (1 + a) ^ 2 * hsq + ((1 + b) * z 0 + (1 + a) * z 1) * hlin,
        by linear_combination (1 + b) ^ 2 * hsq - ((1 + b) * z 0 + (1 + a) * z 1) * hlin⟩
    have mk {s} (hsa : 0 ≤ s * (1 + a)) (hsb : 0 ≤ s * (1 + b)) (hs2 : s ^ 2 = 1) : z = p s := by
      ext i; fin_cases i <;> dsimp [p] <;> rw [eq_div_iff hDp.ne', mul_comm (z _)]
      · exact (sq_eq_sq₀ (mul_nonneg hDp.le (hnn 0)) hsa).mp <| by
          rw [mul_pow s, hs2, one_mul]; exact hDz.1
      · exact (sq_eq_sq₀ (mul_nonneg hDp.le (hnn 1)) hsb).mp <| by
          rw [mul_pow s, hs2, one_mul]; exact hDz.2
    have hz0p := lt_of_le_of_ne (hnn 0) (Ne.symm hz0)
    have hz1p := lt_of_le_of_ne (hnn 1) (Ne.symm hz1)
    rcases lt_or_gt_of_ne ha_ne with ha_neg | ha_pos
    · have hb_neg : 1 + b < 0 := not_le.mp fun hb0 ↦ not_le_of_gt
        (mul_neg_of_neg_of_pos ha_neg hz1p) (hlin ▸ mul_nonneg hb0 hz0p.le)
      exact Or.inr <| Or.inr <| Or.inr ⟨ha_neg, hb_neg, by
        simpa [p, D] using mk (s := -1) (by linarith) (by linarith) (by norm_num)⟩
    · have hb_pos : 0 < 1 + b := not_le.mp fun hb0 ↦ not_le_of_gt (mul_pos ha_pos hz1p)
        (hlin ▸ mul_nonpos_of_nonpos_of_nonneg hb0 hz0p.le)
      exact Or.inr <| Or.inr <| Or.inl ⟨ha_pos, hb_pos, by
        simpa [p, D] using mk (s := 1) (by linarith) (by linarith) (one_pow 2)⟩
  · have hunit s (hs : s ^ 2 = 1) : IsEquilibriumAtInf (glvField r M) 2 (p s) := by
      have h0 : (1 + a) ^ 2 + (1 + b) ^ 2 ≠ 0 := fun h ↦
        let ⟨h1, h2⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp h
        hne ⟨by linarith [sq_eq_zero_iff.mp h1], by linarith [sq_eq_zero_iff.mp h2]⟩
      have h1 : ‖p s‖ = 1 := by
        rw [norm_eq_one_fin2_iff]; dsimp [p]; rw [div_pow, div_pow, ← add_div,
          Real.sq_sqrt (by positivity), div_eq_one_iff_eq h0]
        linear_combination ((1 + a) ^ 2 + (1 + b) ^ 2) * hs
      exact (isEquilibriumAtInf_iff _ _ _).mpr
        ⟨h1, (hgt _ h1).mpr (by dsimp [p]; simp only [div_eq_mul_inv]; ring)⟩
    rcases hz with rfl | rfl | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
    · exact (isEquilibriumAtInf_iff _ _ _).mpr ⟨by rw [norm_eq_one_fin2_iff]; norm_num,
        (hgt _ (by rw [norm_eq_one_fin2_iff]; norm_num)).mpr (by norm_num)⟩
    · exact (isEquilibriumAtInf_iff _ _ _).mpr ⟨by rw [norm_eq_one_fin2_iff]; norm_num,
        (hgt _ (by rw [norm_eq_one_fin2_iff]; norm_num)).mpr (by norm_num)⟩
    · simpa [p, D] using hunit 1 (one_pow 2)
    · simpa [p, D] using hunit (-1) (by norm_num)
private lemma glv2_blowup_of_pos (r : Fin 2 → ℝ) {a b} (ha : 0 < a) (hb : 0 < b) (hab : 1 < a * b) :
    SystemHasPositiveOrthantBlowup (glvField r (Matrix.of ![![-1, a], ![b, -1]])) := by
  let kStar := (1 + b) / (1 + a); let k₁ := (a⁻¹ + kStar) / 2; let k₂ := (kStar + b) / 2
  have ha1 : 0 < 1 + a := add_pos one_pos ha
  have ⟨hk₁_a, hk₁_b, hk₁_lt⟩ : 0 < a * k₁ - 1 ∧ 0 < 1 + b - (1 + a) * k₁ ∧ k₁ < kStar := by
    dsimp [k₁, kStar]; field_simp [ha.ne', ha1.ne']; refine ⟨?_, ?_, ?_⟩ <;> linarith
  have ⟨hk₂_b, hk₂_gt⟩ : 0 < (1 + a) * k₂ - (1 + b) ∧ kStar < k₂ := by
    dsimp [k₂, kStar]; field_simp [ha1.ne']; exact ⟨by linarith, by linarith⟩
  have hk₁p : 0 < k₁ := by positivity
  have hk₂p : 0 < k₂ := by positivity
  let ε := min (a * k₁ - 1) (min (1 + b - (1 + a) * k₁) ((1 + a) * k₂ - (1 + b)))
  have hε : 0 < ε := lt_min hk₁_a (lt_min hk₁_b hk₂_b); have hε1 : ε ≤ _ := min_le_left _ _
  have hε2 : ε ≤ _ := (min_le_right _ _).trans (min_le_left _ _)
  have hε3 : ε ≤ _ := (min_le_right _ _).trans (min_le_right _ _)
  let M := 2 * (|r 0| + |r 1| + 1) / ε; have hM : 0 < M := div_pos (by positivity) hε
  have hεM : ε * M = 2 * (|r 0| + |r 1| + 1) := (by dsimp [M]; field_simp [hε.ne'])
  have h0b := abs_le.mp (show |r 0| ≤ ε * M / 2 - 1 by linarith [abs_nonneg (r 1), hεM])
  have h1b := abs_le.mp (show |r 1| ≤ ε * M / 2 - 1 by linarith [abs_nonneg (r 0), hεM])
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2 * M, kStar * (2 * M)]
  have hx₀ : x₀ ∈ PositiveOrthant 2 :=
    mem_positiveOrthant_iff.mpr fun i ↦ by fin_cases i <;> dsimp [x₀, kStar] <;> positivity
  refine blowup_cone3 hx₀ (fun T _ x hsol hx0 ↦ positiveOrthant_invariant_of_glvField hsol
    (hx0 ▸ hx₀)) ![-M, 0, 0] ![![1, 0], ![-k₁, 1], ![k₂, -1]] (fun i ↦ by
      fin_cases i <;> simp [Fin.sum_univ_two, x₀] <;> linarith [mul_lt_mul_of_pos_right hk₁_lt
        (mul_pos two_pos hM), mul_lt_mul_of_pos_right hk₂_gt (mul_pos two_pos hM)])
    (fun u hu hn i ↦ by
      have hup := mem_positiveOrthant_iff.mp hu; obtain ⟨he0, he1⟩ := eval_glv2 r a b u
      have hn0 : M ≤ u 0 := (by simpa [Fin.sum_univ_two] using hn 0)
      have hn1 : k₁ * u 0 ≤ u 1 := (by simpa [Fin.sum_univ_two] using hn 1)
      fin_cases i <;> intro hi <;> rw [Fin.sum_univ_two]
      · have hi' : -M + u 0 = 0 := (by simpa [Fin.sum_univ_two] using hi)
        change 0 < 1 * _ + 0 * _; rw [he0]; rw [show u 0 = M by linarith] at hn1 ⊢
        rw [one_mul, zero_mul, add_zero]
        refine mul_pos (by linarith [hup 0]) ?_; linarith [h0b.1, mul_pos hε hM,
          mul_le_mul_of_nonneg_left hn1 ha.le, mul_le_mul_of_nonneg_right hε1 hM.le,
          show a * (k₁ * M) - M = (a * k₁ - 1) * M by ring]
      · have hi' : -(k₁ * u 0) + u 1 = 0 := (by simpa [Fin.sum_univ_two] using hi)
        change 0 < (-k₁) * _ + 1 * _; rw [he0, he1, show u 1 = k₁ * u 0 by linarith]
        exact lt_of_lt_of_eq (mul_pos (mul_pos hk₁p (hup 0)) (by
          linarith [h0b.2, h1b.1, mul_le_mul_of_nonneg_right hε2 (hup 0).le,
            mul_le_mul_of_nonneg_left hn0 hε.le] :
          0 < (1 + b - (1 + a) * k₁) * u 0 + (r 1 - r 0))) (by ring)
      · have hi' : k₂ * u 0 + -u 1 = 0 := (by simpa [Fin.sum_univ_two] using hi)
        change 0 < k₂ * _ + (-1) * _; rw [he0, he1, show u 1 = k₂ * u 0 by linarith]
        exact lt_of_lt_of_eq (mul_pos (mul_pos hk₂p (hup 0)) (by
          linarith [h0b.1, h1b.2, mul_le_mul_of_nonneg_right hε3 (hup 0).le,
            mul_le_mul_of_nonneg_left hn0 hε.le] :
          0 < ((1 + a) * k₂ - (1 + b)) * u 0 + (r 0 - r 1))) (by ring))
    (fun u hu _ ↦ hu) 0 (div_pos hk₁_a two_pos) fun u hu hc ↦ by
      have hc0 : M < u 0 := (by simpa [Fin.sum_univ_two] using hc 0)
      have hc1 : k₁ * u 0 < u 1 := (by simpa [Fin.sum_univ_two] using hc 1)
      have hu0 := (mem_positiveOrthant_iff.mp hu 0).le; rw [(eval_glv2 r a b u).1]
      exact (mul_le_mul_of_nonneg_left (show (a * k₁ - 1) / 2 * u 0 ≤ r 0 - u 0 + a * u 1 by
        linarith [h0b.1, mul_le_mul_of_nonneg_left hc1.le ha.le,
          mul_le_mul_of_nonneg_right (by linarith [hε1] : ε / 2 ≤ (a * k₁ - 1) / 2) hu0,
          mul_le_mul_of_nonneg_left hc0.le (half_pos hε).le,
          show a * (k₁ * u 0) - u 0 = 2 * ((a * k₁ - 1) / 2 * u 0) by ring,
          show ε / 2 * M = ε * M / 2 by ring]) hu0).trans_eq' (by ring)
private lemma glv2_coord_bd {r : Fin 2 → ℝ} {A : Matrix (Fin 2) (Fin 2) ℝ} {x : ℝ →
    EuclideanSpace ℝ (Fin 2)} {tStar} (htStar : 0 < tStar) (hsol : IsSolutionOn (glvField r A) x
    (Ico 0 tStar)) (hx_orth : ∀ t ∈ Ico 0 tStar, x t ∈ PositiveOrthant 2) (i j : Fin 2)
    (hij : i ≠ j) (hdiag : A i i ≤ 0) {B} (hbound : ∀ t ∈ Ico 0 tStar, A i j * x t j ≤ B) :
    ∃ M ≥ 0, ∀ t ∈ Ico 0 tStar, x t i ≤ M := by
  refine ⟨x 0 i * Real.exp (max (r i + B) 0 * tStar), mul_nonneg (mem_positiveOrthant_iff.mp
    (hx_orth 0 ⟨le_rfl, htStar⟩) i).le (Real.exp_pos _).le, bounded_of_deriv_le_mul_on_Ico htStar
    (sol_coord_cont hsol i) (fun t ht ↦ (mem_positiveOrthant_iff.mp (hx_orth t ht) i).le)
    (le_max_right _ _) fun t ht ↦ ⟨sol_coord_hasDerivAt hsol ht i, ?_⟩⟩
  have hxi := (mem_positiveOrthant_iff.mp (hx_orth t ⟨ht.1.le, ht.2⟩) i).le
  rw [evalPolyField_glvField_apply, mul_comm (x t i), show ∑ k : Fin 2, A i k * x t k =
    A i i * x t i + A i j * x t j by
      fin_cases i <;> fin_cases j
      all_goals first | exact absurd rfl hij | simp [Fin.sum_univ_two, add_comm]]
  refine mul_le_mul_of_nonneg_right ?_ hxi
  linarith [mul_nonpos_of_nonpos_of_nonneg hdiag hxi, hbound t ⟨ht.1.le, ht.2⟩,
    le_max_left (r i + B) 0]
private lemma glv2_no_blowup_of_not (r : Fin 2 → ℝ) {a b : ℝ} (hnot : ¬ (0 < a ∧ 0 < b ∧ 1 < a * b))
    : ¬ SystemHasPositiveOrthantBlowup (glvField r (Matrix.of ![![-1, a], ![b, -1]])) :=
  no_blowup_unpack fun {tStar x} htStar hsol hx_orth hblow ↦ by
    have hnn t (ht : t ∈ Ico 0 tStar) := mem_positiveOrthant_iff.mp (hx_orth t ht)
    have hfin M₀ M₁ (h0 : ∀ t ∈ Ico 0 tStar, x t 0 ≤ M₀) (h1 : ∀ t ∈ Ico 0 tStar, x t 1 ≤ M₁) :=
      false_of_blowup_coord_bd htStar hx_orth hblow (B := M₀ + M₁) fun t ht ↦
        (Fin.sum_univ_two (fun i ↦ x t i)).symm ▸ add_le_add (h0 t ht) (h1 t ht)
    have hnonpos {i j : Fin 2} (hij : i ≠ j)
        (hle : (Matrix.of ![![-1, a], ![b, -1]]) i j ≤ 0) : False := by
      obtain ⟨Mᵢ, _, hi⟩ := glv2_coord_bd htStar hsol hx_orth i j hij (by fin_cases i <;> norm_num)
        fun t ht ↦ mul_nonpos_of_nonpos_of_nonneg hle (hnn t ht j).le
      obtain ⟨Mⱼ, _, hj⟩ := glv2_coord_bd htStar hsol hx_orth j i hij.symm
        (by fin_cases j <;> norm_num) (B := |Matrix.of ![![-1, a], ![b, -1]] j i| * Mᵢ) fun t ht ↦
        (mul_le_mul_of_nonneg_right (le_abs_self _) (hnn t ht i).le).trans
          (mul_le_mul_of_nonneg_left (hi t ht) (abs_nonneg _))
      fin_cases i <;> fin_cases j
      all_goals first | contradiction | exact hfin _ _ hi hj | exact hfin _ _ hj hi
    by_cases ha : a ≤ 0; · exact hnonpos (i := 0) (j := 1) (by decide) ha
    by_cases hb : b ≤ 0; · exact hnonpos (i := 1) (j := 0) (by decide) hb
    have ha_pos := lt_of_not_ge ha; have hb_pos := lt_of_not_ge hb
    have hab : a * b ≤ 1 := not_lt.mp fun h ↦ hnot ⟨ha_pos, hb_pos, h⟩
    let φ t := b * x t 0 + a * x t 1; let K := max |r 0| |r 1|
    have hbd := bounded_of_deriv_le_mul_on_Ico htStar (φ := φ) (((sol_coord_cont hsol 0).const_mul
      b).add ((sol_coord_cont hsol 1).const_mul a)) (fun t ht ↦ add_nonneg (mul_nonneg hb_pos.le
      (hnn t ht 0).le) (mul_nonneg ha_pos.le (hnn t ht 1).le)) (le_max_of_le_left (abs_nonneg
      (r 0))) (K := K) fun t ht ↦ ⟨((sol_coord_hasDerivAt hsol ht 0).const_mul b).add
      ((sol_coord_hasDerivAt hsol ht 1).const_mul a), by
        have h := hnn t ⟨ht.1.le, ht.2⟩; obtain ⟨he0, he1⟩ := eval_glv2 r a b (x t)
        rw [he0, he1]; dsimp [φ]
        rw [show b * (x t 0 * (r 0 - x t 0 + a * x t 1)) + a * (x t 1 * (r 1 + b * x t 0 - x t 1))
          = r 0 * (b * x t 0) + r 1 * (a * x t 1) - b * (x t 0 - a * x t 1) ^ 2 -
          a * (1 - a * b) * x t 1 ^ 2 by ring,
          show K * (b * x t 0 + a * x t 1) = K * (b * x t 0) + K * (a * x t 1) by ring]
        exact ((sub_le_self _ (mul_nonneg (mul_nonneg ha_pos.le (sub_nonneg.mpr hab)) (sq_nonneg
          _))).trans (sub_le_self _ (mul_nonneg hb_pos.le (sq_nonneg _)))).trans (add_le_add
          (mul_le_mul_of_nonneg_right ((le_abs_self (r 0)).trans (le_max_left _ _)) (mul_nonneg
            hb_pos.le (h 0).le)) (mul_le_mul_of_nonneg_right ((le_abs_self (r 1)).trans
            (le_max_right _ _)) (mul_nonneg ha_pos.le (h 1).le)))⟩
    exact false_of_blowup_coord_bd htStar hx_orth hblow (B := (φ 0 * Real.exp (K * tStar)) / min a
      b) fun t ht ↦ (le_div_iff₀' (lt_min ha_pos hb_pos)).mpr (by
        have h := hnn t ht; rw [Fin.sum_univ_two]; dsimp [φ]
        exact ((mul_add (min a b) (x t 0) (x t 1)).le.trans (add_le_add
          (mul_le_mul_of_nonneg_right (min_le_right a b) (h 0).le)
          (mul_le_mul_of_nonneg_right (min_le_left a b) (h 1).le))).trans (hbd t ht))
private lemma systemHasPositiveOrthantBlowup_glv2_iff (r : Fin 2 → ℝ) (a b : ℝ) :
    SystemHasPositiveOrthantBlowup (glvField r (Matrix.of ![![-1, a], ![b, -1]])) ↔ 0 < a ∧
      0 < b ∧ 1 < a * b := ⟨fun h ↦ by by_contra hnot; exact glv2_no_blowup_of_not r hnot h,
  fun ⟨ha, hb, hab⟩ ↦ glv2_blowup_of_pos r ha hb hab⟩

/-- **Tumor–host competitive gLV model** (`fig:kolmogorov` (b)). -/
noncomputable def tumorHostField (d_param : ℝ) : ParamPolyField 2 2 :=
  ![X (Sum.inl 0) * (1 - X (Sum.inl 0) - X (Sum.inr 0) * X (Sum.inl 1)),
    X (Sum.inl 1) * (C d_param - X (Sum.inl 1) - X (Sum.inr 1) * X (Sum.inl 0))]
@[simp] theorem specializeParam_tumorHostField (d_param e f : ℝ) : specializeParam (tumorHostField
    d_param) ![e, f] = glvField ![1, d_param] (Matrix.of ![![-1, -e], ![-f, -1]]) := by
  ext1 i; fin_cases i <;> simp [specializeParam_apply, tumorHostField, glvField_apply,
    Fin.sum_univ_two] <;> ring
theorem polyFieldDeg_tumorHostField_le (d_param e f : ℝ) : polyFieldDeg (specializeParam
    (tumorHostField d_param) ![e, f]) ≤ 2 :=
  (specializeParam_tumorHostField d_param e f).symm ▸ polyFieldDeg_glvField_le _ _
theorem homogTerm_tumorHostField_two (d_param e f : ℝ) : homogTerm (specializeParam (tumorHostField
    d_param) ![e, f]) 2 = glvField 0 (Matrix.of ![![-1, -e], ![-f, -1]]) := by
  rw [specializeParam_tumorHostField, homogTerm_glvField_two]
/-- Classification of equilibria at infinity in `[0, ∞)^2` for `tumorHostField`. -/
theorem isEquilibriumAtInf_tumorHostField_nonneg_iff (d_param e f : ℝ) (hne : ¬ (e = 1 ∧ f = 1))
    {z : EuclideanSpace ℝ (Fin 2)} (hnn : ∀ i, 0 ≤ z i) : IsEquilibriumAtInf (specializeParam
    (tumorHostField d_param) ![e, f]) 2 z ↔ z = WithLp.toLp 2 ![1, 0] ∨ z = WithLp.toLp 2 ![0, 1]
    ∨ (0 < 1 - e ∧ 0 < 1 - f ∧ z = WithLp.toLp 2 ![(1 - e) / √((1 - e) ^ 2 + (1 - f) ^ 2),
      (1 - f) / √((1 - e) ^ 2 + (1 - f) ^ 2)]) ∨ (1 - e < 0 ∧ 1 - f < 0 ∧ z = WithLp.toLp 2
      ![-(1 - e) / √((1 - e) ^ 2 + (1 - f) ^ 2), -(1 - f) / √((1 - e) ^ 2 + (1 - f) ^ 2)]) := by
  rw [specializeParam_tumorHostField]; simpa [sub_eq_add_neg] using
    isEquilibriumAtInf_glv2_nonneg_iff ![1, d_param] (-e) (-f)
      (fun ⟨h1, h2⟩ ↦ hne ⟨by linarith, by linarith⟩) hnn
/-- Exact positive-orthant blow-up threshold `e < 0 ∧ f < 0 ∧ 1 < e * f` for `tumorHostField`. -/
theorem systemHasPositiveOrthantBlowup_tumorHostField_iff (d_param e f : ℝ) :
    SystemHasPositiveOrthantBlowup (specializeParam (tumorHostField d_param) ![e, f]) ↔ e < 0 ∧
      f < 0 ∧ 1 < e * f := by
  rw [specializeParam_tumorHostField, systemHasPositiveOrthantBlowup_glv2_iff]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨by linarith, by linarith, by linarith⟩

/-- **Venturelli pairwise microbial gLV model** (`fig:kolmogorov` (c)). -/
noncomputable def venturelliField (μ₁ μ₂ : ℝ) : ParamPolyField 2 2 :=
  ![X (Sum.inl 0) * (C μ₁ - X (Sum.inl 0) + X (Sum.inr 0) * X (Sum.inl 1)),
    X (Sum.inl 1) * (C μ₂ + X (Sum.inr 1) * X (Sum.inl 0) - X (Sum.inl 1))]
@[simp] theorem specializeParam_venturelliField (μ₁ μ₂ p q : ℝ) : specializeParam (venturelliField
    μ₁ μ₂) ![p, q] = glvField ![μ₁, μ₂] (Matrix.of ![![-1, p], ![q, -1]]) := by
  ext1 i; fin_cases i <;> simp [specializeParam_apply, venturelliField, glvField_apply,
    Fin.sum_univ_two] <;> ring
theorem polyFieldDeg_venturelliField_le (μ₁ μ₂ p q : ℝ) : polyFieldDeg (specializeParam
    (venturelliField μ₁ μ₂) ![p, q]) ≤ 2 :=
  (specializeParam_venturelliField μ₁ μ₂ p q).symm ▸ polyFieldDeg_glvField_le _ _
theorem homogTerm_venturelliField_two (μ₁ μ₂ p q : ℝ) : homogTerm (specializeParam (venturelliField
    μ₁ μ₂) ![p, q]) 2 = glvField 0 (Matrix.of ![![-1, p], ![q, -1]]) := by
  rw [specializeParam_venturelliField, homogTerm_glvField_two]
/-- Exact positive-orthant blow-up threshold `0 < p ∧ 0 < q ∧ 1 < p * q` for `venturelliField`. -/
theorem systemHasPositiveOrthantBlowup_venturelliField_iff (μ₁ μ₂ p q : ℝ) :
    SystemHasPositiveOrthantBlowup (specializeParam (venturelliField μ₁ μ₂) ![p, q]) ↔
      0 < p ∧ 0 < q ∧ 1 < p * q :=
  specializeParam_venturelliField μ₁ μ₂ p q ▸ systemHasPositiveOrthantBlowup_glv2_iff ![μ₁, μ₂] p q

/-! #### (d) Three-Species Food Chain (`foodChainField`) -/
/-- **Three-species food chain** (`fig:kolmogorov` (d)). -/
noncomputable def foodChainField (r₁ r₂ r₃ : ℝ) : ParamPolyField 3 2 :=
  ![X (Sum.inl 0) * (C r₁ - X (Sum.inl 0) - X (Sum.inr 0) * X (Sum.inl 1)), X (Sum.inl 1) *
    (-C r₂ + X (Sum.inr 0) * X (Sum.inl 0) - X (Sum.inl 1) - X (Sum.inr 1) * X (Sum.inl 2)),
    X (Sum.inl 2) * (-C r₃ + X (Sum.inr 1) * X (Sum.inl 1) - X (Sum.inl 2))]
@[simp] theorem specializeParam_foodChainField (r₁ r₂ r₃ p q : ℝ) : specializeParam (foodChainField
    r₁ r₂ r₃) ![p, q] = glvField ![r₁, -r₂, -r₃] (Matrix.of ![![-1, -p, 0], ![p, -1, -q], ![0, q,
    -1]]) := by ext1 i; fin_cases i <;> simp [specializeParam_apply, foodChainField, glvField_apply,
  Fin.sum_univ_three] <;> ring
theorem polyFieldDeg_foodChainField_le (r₁ r₂ r₃ p q : ℝ) : polyFieldDeg (specializeParam
    (foodChainField r₁ r₂ r₃) ![p, q]) ≤ 2 :=
  (specializeParam_foodChainField r₁ r₂ r₃ p q).symm ▸ polyFieldDeg_glvField_le _ _
theorem homogTerm_foodChainField_two (r₁ r₂ r₃ p q : ℝ) : homogTerm (specializeParam (foodChainField
    r₁ r₂ r₃) ![p, q]) 2 = glvField 0 (Matrix.of ![![-1, -p, 0], ![p, -1, -q], ![0, q, -1]]) := by
  rw [specializeParam_foodChainField, homogTerm_glvField_two]
/-- For all `(p, q)`, `foodChainField` has no positive-orthant finite-time blow-up. -/
theorem not_systemHasPositiveOrthantBlowup_foodChainField (r₁ r₂ r₃ p q : ℝ) :
    ¬ SystemHasPositiveOrthantBlowup (specializeParam (foodChainField r₁ r₂ r₃) ![p, q]) :=
  no_blowup_unpack fun {tStar x} htStar hsol hx_orth hblow ↦ by
    rw [specializeParam_foodChainField] at hsol
    let φ t := x t 0 + x t 1 + x t 2; let K := max |r₁| (max |-r₂| |-r₃|)
    have hbd := bounded_of_deriv_le_mul_on_Ico htStar (φ := φ) (((sol_coord_cont hsol 0).add
      (sol_coord_cont hsol 1)).add (sol_coord_cont hsol 2)) (fun t ht ↦ by
        have h := mem_positiveOrthant_iff.mp (hx_orth t ht)
        exact add_nonneg (add_nonneg (h 0).le (h 1).le) (h 2).le)
      (le_max_of_le_left (abs_nonneg _)) (K := K) fun t ht ↦ ⟨((sol_coord_hasDerivAt hsol ht 0).add
        (sol_coord_hasDerivAt hsol ht 1)).add (sol_coord_hasDerivAt hsol ht 2), by
        have h := mem_positiveOrthant_iff.mp (hx_orth t ⟨ht.1.le, ht.2⟩)
        rw [show evalPolyField _ (x t) 0 + evalPolyField _ (x t) 1 + evalPolyField _ (x t) 2 =
          r₁ * x t 0 + (-r₂) * x t 1 + (-r₃) * x t 2 - (x t 0 ^ 2 + x t 1 ^ 2 + x t 2 ^ 2) by
          simp only [evalPolyField_glvField_apply, Fin.sum_univ_three]; simp; ring]
        dsimp [φ]; linarith [mul_le_mul_of_nonneg_right ((le_abs_self _).trans (le_max_left _ _) :
          r₁ ≤ K) (h 0).le, mul_le_mul_of_nonneg_right ((le_abs_self _).trans
          (le_max_of_le_right (le_max_left _ _)) : -r₂ ≤ K) (h 1).le, mul_le_mul_of_nonneg_right
          ((le_abs_self _).trans (le_max_of_le_right (le_max_right _ _)) : -r₃ ≤ K) (h 2).le,
          sq_nonneg (x t 0), sq_nonneg (x t 1), sq_nonneg (x t 2)]⟩
    exact false_of_blowup_coord_bd htStar hx_orth hblow (B := φ 0 * Real.exp (K * tStar)) fun t ht
      ↦ (Fin.sum_univ_three (fun i ↦ x t i)).symm ▸ hbd t ht

/-! #### (e) Stein Gut-Microbiota Subsystem (`steinField`) -/
/-- **Stein gut-microbiota 3-species gLV model** (`fig:kolmogorov` (e)) with `λ = (p, q)`. -/
noncomputable def steinField (μ₁ μ₂ μ₃ : ℝ) : ParamPolyField 3 2 := ![X (Sum.inl 0) * (C μ₁ -
    C (19 / 100) * X (Sum.inl 0) - C (33 / 100) * X (Sum.inl 1) + C (11 / 100) * X (Sum.inl 2)),
  X (Sum.inl 1) * (C μ₂ + C (22 / 100) * X (Sum.inl 0) - C (71 / 100) * X (Sum.inl 1) +
    C (16 / 100) * X (Sum.inl 2)), X (Sum.inl 2) * (C μ₃ + X (Sum.inr 0) * X (Sum.inl 0) +
    X (Sum.inr 1) * X (Sum.inl 1) - C (6 / 100) * X (Sum.inl 2))]
@[simp] theorem specializeParam_steinField (μ₁ μ₂ μ₃ p q : ℝ) : specializeParam (steinField μ₁ μ₂
    μ₃) ![p, q] = glvField ![μ₁, μ₂, μ₃] (Matrix.of ![![-19 / 100, -33 / 100, 11 / 100], ![22 / 100,
    -71 / 100, 16 / 100], ![p, q, -6 / 100]]) := by ext1 i; fin_cases i <;> simp
  [specializeParam_apply, steinField, glvField_apply, Fin.sum_univ_three, neg_div, map_neg] <;> ring
theorem homogTerm_steinField_two (μ₁ μ₂ μ₃ p q : ℝ) : homogTerm (specializeParam (steinField μ₁ μ₂
    μ₃) ![p, q]) 2 = glvField 0 (Matrix.of ![![-19 / 100, -33 / 100, 11 / 100], ![22 / 100,
    -71 / 100, 16 / 100], ![p, q, -6 / 100]]) := by
  rw [specializeParam_steinField, homogTerm_glvField_two]
private lemma eval_steinField (μ₁ μ₂ μ₃ p q) (x) : evalPolyField (specializeParam (steinField μ₁ μ₂
    μ₃) ![p, q]) x 0 = x 0 * (μ₁ - 19 / 100 * x 0 - 33 / 100 * x 1 + 11 / 100 * x 2) ∧ evalPolyField
    (specializeParam (steinField μ₁ μ₂ μ₃) ![p, q]) x 1 = x 1 * (μ₂ + 22 / 100 * x 0 - 71 / 100 *
    x 1 + 16 / 100 * x 2) ∧ evalPolyField (specializeParam (steinField μ₁ μ₂ μ₃) ![p, q]) x 2 = x 2
    * (μ₃ + p * x 0 + q * x 1 - 6 / 100 * x 2) := by rw [specializeParam_steinField]; refine ⟨?_,
  ?_, ?_⟩ <;> (rw [evalPolyField_glvField_apply]; congr 1; simp [Fin.sum_univ_three]; ring)
/-- `steinField` has exact degree `2` for all parameters `(p, q)`. -/
theorem polyFieldDeg_steinField_eq_two (μ₁ μ₂ μ₃ p q : ℝ) :
    polyFieldDeg (specializeParam (steinField μ₁ μ₂ μ₃) ![p, q]) = 2 := by
  refine le_antisymm (specializeParam_steinField μ₁ μ₂ μ₃ p q ▸ polyFieldDeg_glvField_le _ _) ?_
  by_contra hlt; have hval := congr_arg (fun g ↦ evalPolyField g (EuclideanSpace.single 0 1) 0)
    (homogTerm_eq_zero_of_lt le_rfl (not_le.mp hlt)); rw [homogTerm_steinField_two,
    evalPolyField_glvField_apply, evalPolyField_zero] at hval; simp [PiLp.single_apply] at hval
/-- Coordinate unit vectors are equilibria at infinity of `steinField` with positive `μ_⊥`. -/
theorem isEquilibriumAtInf_steinField_axes (μ₁ μ₂ μ₃ p q : ℝ) (k : Fin 3) :
    let e : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single k 1
    IsEquilibriumAtInf (specializeParam (steinField μ₁ μ₂ μ₃) ![p, q]) 2 e ∧
      radialEigenvalue (specializeParam (steinField μ₁ μ₂ μ₃) ![p, q]) 2 e =
        ![19 / 100, 71 / 100, 6 / 100] k := by
  intro e; simpa only [neg_neg] using eq_rad_of_homog_smul (f := specializeParam (steinField μ₁ μ₂
    μ₃) ![p, q]) (n := 2) (z := e) (c := -(![19 / 100, 71 / 100, 6 / 100] k : ℝ)) (by simp [e])
    (by rw [homogTerm_steinField_two]; ext i; simp only [evalPolyField_glvField_apply,
      Pi.zero_apply, zero_add, PiLp.smul_apply, smul_eq_mul]; fin_cases k <;> fin_cases i <;>
      simp [e, PiLp.single_apply] <;> norm_num)
/-- Positive-orthant blow-up witness for `steinField` at `(p, q) = (2, 2)`. -/
theorem systemHasPositiveOrthantBlowup_steinField_two_two (μ₁ μ₂ μ₃ : ℝ) :
    SystemHasPositiveOrthantBlowup (specializeParam (steinField μ₁ μ₂ μ₃) ![2, 2]) := by
  let M : ℝ := 10 * (|μ₁| + |μ₂| + |μ₃| + 1); have hM : 0 < M := by positivity
  have h1 := abs_le.mp (by dsimp [M]; linarith [abs_nonneg μ₂, abs_nonneg μ₃] : |μ₁| ≤ M / 10 - 1)
  have h2 := abs_le.mp (by dsimp [M]; linarith [abs_nonneg μ₁, abs_nonneg μ₃] : |μ₂| ≤ M / 10 - 1)
  have h3 := abs_le.mp (by dsimp [M]; linarith [abs_nonneg μ₁, abs_nonneg μ₂] : |μ₃| ≤ M / 10 - 1)
  let x₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![M, 2 * M, 25 * M]
  have hx₀ : x₀ ∈ PositiveOrthant 3 :=
    mem_positiveOrthant_iff.mpr fun i ↦ by fin_cases i <;> dsimp [x₀] <;> positivity
  refine blowup_cone3 (f := specializeParam (steinField μ₁ μ₂ μ₃) ![2, 2]) hx₀ (fun T _ x hsol
    hx0 ↦ positiveOrthant_invariant_of_glvField (specializeParam_steinField μ₁ μ₂ μ₃ 2 2 ▸ hsol)
    (hx0 ▸ hx₀)) ![0, 0, -M] ![![-1, 1, 0], ![0, -10, 1], ![0, 1, 0]] (fun i ↦ by
      fin_cases i <;> simp [Fin.sum_univ_three, x₀] <;> linarith) (fun u hu hn i ↦ by
      have hup := mem_positiveOrthant_iff.mp hu
      obtain ⟨he0, he1, he2⟩ := eval_steinField μ₁ μ₂ μ₃ 2 2 u
      have hn1 : 10 * u 1 ≤ u 2 := (by simpa [Fin.sum_univ_three] using hn 1)
      have hn2 : M ≤ u 1 := (by simpa [Fin.sum_univ_three] using hn 2)
      fin_cases i <;> intro hi <;> rw [Fin.sum_univ_three]
      · have hi' : -u 0 + u 1 = 0 := (by simpa [Fin.sum_univ_three] using hi)
        change 0 < (-1) * _ + 1 * _ + 0 * _; rw [he0, he1, show u 0 = u 1 by linarith]
        exact lt_of_lt_of_eq (mul_pos (hup 1) (by
          linarith [h1.2, h2.1] : 0 < μ₂ - μ₁ + 3 / 100 * u 1 + 5 / 100 * u 2)) (by ring)
      · have hi' : -(10 * u 1) + u 2 = 0 := (by simpa [Fin.sum_univ_three] using hi)
        change 0 < 0 * _ + (-10) * _ + 1 * _; rw [he1, he2, show u 2 = 10 * u 1 by linarith]
        exact lt_of_lt_of_eq (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 10) (hup 1)) (by
          linarith [hup 0, h2.2, h3.1] : 0 < μ₃ - μ₂ + 178 / 100 * u 0 + 51 / 100 * u 1)) (by ring)
      · have hi' : -M + u 1 = 0 := (by simpa [Fin.sum_univ_three] using hi)
        change 0 < 0 * _ + 1 * _ + 0 * _; rw [he1, show u 1 = M by linarith]
        simp only [zero_mul, zero_add, one_mul, add_zero]
        exact mul_pos hM (by linarith [hup 0, h2.1]))
    (fun u hu _ ↦ hu) 1 (half_pos one_pos) fun u hu hc ↦ by
      have hup := mem_positiveOrthant_iff.mp hu
      have hc1 : 10 * u 1 < u 2 := (by simpa [Fin.sum_univ_three] using hc 1)
      have hc2 : M < u 1 := (by simpa [Fin.sum_univ_three] using hc 2)
      rw [(eval_steinField μ₁ μ₂ μ₃ 2 2 u).2.1]; exact (mul_le_mul_of_nonneg_left (by
        linarith [hup 0, h2.1] : 1 / 2 * u 1 ≤ μ₂ + 22 / 100 * u 0 - 71 / 100 * u 1 + 16 / 100 *
        u 2) (hup 1).le).trans_eq' (by ring)

/-! #### (f) Four-Dimensional Vano Chaos gLV Model (`vanoField`) -/
/-- **Four-dimensional Vano gLV model** (`fig:kolmogorov` (f)). -/
noncomputable def vanoField (r : Fin 4 → ℝ) (A₀ : Matrix (Fin 4) (Fin 4) ℝ) : ParamPolyField 4 2 :=
  fun i ↦ C (r i) * X (Sum.inl i) * (1 - ∑ j : Fin 4, (if i = 0 ∧ j = 1 then X (Sum.inr 0)
    else if i = 1 ∧ j = 0 then X (Sum.inr 1) else C (A₀ i j)) * X (Sum.inl j))
@[simp] theorem specializeParam_vanoField (r : Fin 4 → ℝ) (A₀ : Matrix (Fin 4) (Fin 4) ℝ)
    (p q : ℝ) : specializeParam (vanoField r A₀) ![p, q] = glvScaledField r (Matrix.of fun i j :
    Fin 4 ↦ if i = 0 ∧ j = 1 then p else if i = 1 ∧ j = 0 then q else A₀ i j) := by
  ext1 i; rw [specializeParam_apply, vanoField, glvScaledField_def]; simp only [
    MvPolynomial.eval₂_mul, MvPolynomial.eval₂_sub, MvPolynomial.eval₂_one, MvPolynomial.eval₂_sum,
    MvPolynomial.eval₂_C, MvPolynomial.eval₂_X, Sum.elim_inl]; congr 2; refine Finset.sum_congr rfl
    fun j _ ↦ ?_; by_cases h01 : i = 0 ∧ j = 1 <;> by_cases h10 : i = 1 ∧ j = 0 <;> simp [h01, h10]
theorem polyFieldDeg_vanoField_le (r : Fin 4 → ℝ) (A₀ : Matrix (Fin 4) (Fin 4) ℝ) (p q : ℝ) :
    polyFieldDeg (specializeParam (vanoField r A₀) ![p, q]) ≤ 2 :=
  (specializeParam_vanoField r A₀ p q).symm ▸ polyFieldDeg_glvScaledField_le _ _
theorem homogTerm_vanoField_two (r : Fin 4 → ℝ) (A₀ : Matrix (Fin 4) (Fin 4) ℝ) (p q : ℝ) :
    homogTerm (specializeParam (vanoField r A₀) ![p, q]) 2 = glvField 0 (Matrix.of fun i j ↦
      -(r i * if i = 0 ∧ j = 1 then p else if i = 1 ∧ j = 0 then q else A₀ i j)) := by
  rw [specializeParam_vanoField, homogTerm_glvScaledField_two]; simp only [Matrix.of_apply]
theorem positiveOrthant_invariant_of_vanoField (r : Fin 4 → ℝ) (A₀ : Matrix (Fin 4) (Fin 4) ℝ)
    (p q : ℝ) {x : ℝ → EuclideanSpace ℝ (Fin 4)} {T : ℝ} (hsol : IsSolutionOn (specializeParam
    (vanoField r A₀) ![p, q]) x (Ico 0 T)) (hx₀ : x 0 ∈ PositiveOrthant 4) : ∀ t ∈ Ico 0 T,
    x t ∈ PositiveOrthant 4 :=
  positiveOrthant_invariant_of_glvScaledField (specializeParam_vanoField r A₀ p q ▸ hsol) hx₀
/-- Positive-orthant blow-up witness for `vanoField` when `p < 0`, `q < 0`, `1 < p * q`. -/
theorem systemHasPositiveOrthantBlowup_vanoField_witness {p q : ℝ} (hp : p < 0) (hq : q < 0)
    (hpq : 1 < p * q) : SystemHasPositiveOrthantBlowup (specializeParam (vanoField (fun _ ↦ 1)
    (1 : Matrix (Fin 4) (Fin 4) ℝ)) ![p, q]) := by
  obtain ⟨_, hy₀⟩ := (systemHasPositiveOrthantBlowup_iff _).mp
    ((systemHasPositiveOrthantBlowup_glv2_iff ![1, 1] (-p) (-q)).mpr
      ⟨by linarith, by linarith, by linarith⟩)
  obtain ⟨_, tStar, htStar, y, _, hsol, hy_orth, hblow⟩ := (hasPositiveOrthantBlowup_iff _ _).mp
    hy₀; let e (k : Fin 4) : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single k 1
  have he k j : e k j = if j = k then 1 else 0 := (by fin_cases k <;> fin_cases j <;> simp [e])
  let x t := y t 0 • e 0 + y t 1 • e 1 + (e 2 + e 3)
  have hx t (i : Fin 4) : x t i = if i = 0 then y t 0 else if i = 1 then y t 1 else 1 := by
    fin_cases i <;> simp [x, he]
  have hx_pos t (ht : t ∈ Ico 0 tStar) : x t ∈ PositiveOrthant 4 := mem_positiveOrthant_iff.mpr
    fun i ↦ by
      have h := mem_positiveOrthant_iff.mp (hy_orth t ht); rw [hx]; fin_cases i <;> simp [h 0, h 1]
  refine (systemHasPositiveOrthantBlowup_iff _).mpr ⟨x 0, (hasPositiveOrthantBlowup_iff _ _).mpr
    ⟨hx_pos 0 ⟨le_rfl, htStar⟩, tStar, htStar, x, rfl, (isSolutionOn_iff _ _ _).mpr fun t ht ↦
    let dh k := (coordCLM k).hasFDerivAt.comp_hasDerivWithinAt t ((isSolutionOn_iff _ _ _).mp hsol
      t ht); (((dh 0).smul_const (e 0)).add ((dh 1).smul_const (e 1)) |>.add_const (e 2 +
      e 3)).congr_deriv ?_, hx_pos, ?_⟩⟩
  · rw [specializeParam_vanoField]; ext i; rw [evalPolyField_glvScaledField_apply]
    obtain ⟨he0, he1⟩ := eval_glv2 ![1, 1] (-p) (-q) (y t)
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [show coordCLM 0 _ = y t 0 * (1 - y t 0 - p * y t 1) from
        he0.trans (by simp only [Matrix.cons_val_zero]; ring),
      show coordCLM 1 _ = y t 1 * (1 - q * y t 0 - y t 1) from
        he1.trans (by simp only [Matrix.cons_val_one, Matrix.cons_val_zero]; ring), hx]
    fin_cases i <;> simp [Fin.sum_univ_four, hx, he, Matrix.one_apply, -mul_eq_mul_left_iff] <;>
      ring
  · exact tendsto_atTop.mpr fun B ↦ (tendsto_atTop.mp hblow B).mono fun t ht ↦ ht.trans
      (EuclideanSpace.norm_eq (y t) ▸ EuclideanSpace.norm_eq (x t) ▸ Real.sqrt_le_sqrt (by
        simp [Fin.sum_univ_two, Fin.sum_univ_four, hx]; linarith))
end KolmogorovModels

/-! ### 3. Generic Homogeneous Quadratic Vector Fields (`fig:2dquad2`, `fig:gen3d`) -/
section GenericQuadratics
private noncomputable def linQuad {d n : ℕ} (p : Fin n → Fin d × Fin d) (c : Fin d → Fin n →
    ℝ × ℝ) : ParamPolyField d 2 := fun k ↦ ∑ j : Fin n, (C (c k j).1 * X (Sum.inr 0) +
  C (c k j).2 * X (Sum.inr 1)) * (X (Sum.inl (p j).1) * X (Sum.inl (p j).2))
private lemma eval_linQuad {d n} (p : Fin n → Fin d × Fin d) (c) (lam) (x) (k) :
    evalPolyField (specializeParam (linQuad p c) lam) x k = ∑ j : Fin n,
      ((c k j).1 * lam 0 + (c k j).2 * lam 1) * (x (p j).1 * x (p j).2) := by
  simp [linQuad, evalPolyField_apply, eval_specializeParam]
private lemma isHomogeneous_linQuad {d n} (p : Fin n → Fin d × Fin d) (c) (lam) (k) :
    (specializeParam (linQuad p c) lam k).IsHomogeneous 2 := by
  rw [specializeParam_apply, linQuad]; simp only [MvPolynomial.eval₂_sum, MvPolynomial.eval₂_mul,
    MvPolynomial.eval₂_add, MvPolynomial.eval₂_C, MvPolynomial.eval₂_X, Sum.elim_inl, Sum.elim_inr]
  exact MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ ↦ by
    simpa only [← MvPolynomial.C_mul, ← MvPolynomial.C_add] using isHomogeneous_C_mul_X_mul_X _ _ _
private def quad2Pairs : Fin 3 → Fin 2 × Fin 2 := ![(0, 0), (0, 1), (1, 1)]
private def quad3Pairs : Fin 6 → Fin 3 × Fin 3 := ![(0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (2, 2)]
/-- Generic planar quadratic (`fig:2dquad2` (a)). -/
noncomputable def genQuad2DA : ParamPolyField 2 2 := linQuad quad2Pairs ![
  ![(-1/12, -5/12), (-1/3, 0), (7/12, 1/2)], ![(1/2, 2/3), (0, -1/3), (-1, 11/12)]]
/-- Generic planar quadratic (`fig:2dquad2` (b)). -/
noncomputable def genQuad2DB : ParamPolyField 2 2 := linQuad quad2Pairs ![
  ![(-1/4, 2/3), (-5/12, 1/3), (1/12, 1/12)], ![(1/3, 0), (3/4, -1), (-5/6, -7/12)]]
/-- Generic planar quadratic (`fig:2dquad2` (c)). -/
noncomputable def genQuad2DC : ParamPolyField 2 2 := linQuad quad2Pairs ![
  ![(1/2, -2/3), (0, 0), (0, 0)], ![(11/12, -1/12), (5/12, -1/4), (-1/3, 1/6)]]
/-- Generic planar quadratic (`fig:2dquad2` (d)). -/
noncomputable def genQuad2DD : ParamPolyField 2 2 := linQuad quad2Pairs ![
  ![(1/4, -7/12), (7/12, 1/3), (-7/12, 0)], ![(0, -1/6), (-1, 5/12), (-7/12, -2/3)]]
theorem polyFieldDeg_genQuad2D_le (lam : Fin 2 → ℝ) : polyFieldDeg (specializeParam genQuad2DA
    lam) ≤ 2 ∧ polyFieldDeg (specializeParam genQuad2DB lam) ≤ 2 ∧ polyFieldDeg (specializeParam
    genQuad2DC lam) ≤ 2 ∧ polyFieldDeg (specializeParam genQuad2DD lam) ≤ 2 :=
  ⟨polyFieldDeg_le_of_isHomogeneous (isHomogeneous_linQuad _ _ _),
    polyFieldDeg_le_of_isHomogeneous (isHomogeneous_linQuad _ _ _),
    polyFieldDeg_le_of_isHomogeneous (isHomogeneous_linQuad _ _ _),
    polyFieldDeg_le_of_isHomogeneous (isHomogeneous_linQuad _ _ _)⟩
theorem homogTerm_genQuad2D_two (lam : Fin 2 → ℝ) : homogTerm (specializeParam genQuad2DA lam) 2 =
    specializeParam genQuad2DA lam ∧ homogTerm (specializeParam genQuad2DB lam) 2 = specializeParam
    genQuad2DB lam ∧ homogTerm (specializeParam genQuad2DC lam) 2 = specializeParam genQuad2DC lam ∧
    homogTerm (specializeParam genQuad2DD lam) 2 = specializeParam genQuad2DD lam :=
  ⟨homogTerm_eq_self_of_isHomogeneous (isHomogeneous_linQuad _ _ _),
    homogTerm_eq_self_of_isHomogeneous (isHomogeneous_linQuad _ _ _),
    homogTerm_eq_self_of_isHomogeneous (isHomogeneous_linQuad _ _ _),
    homogTerm_eq_self_of_isHomogeneous (isHomogeneous_linQuad _ _ _)⟩
/-- Generic 3D quadratic (`fig:gen3d` (a)). -/
noncomputable def genQuad3DA : ParamPolyField 3 2 := linQuad quad3Pairs
  ![![(0,0), (0,0), (0,-1), (1,0), (0,0), (0,0)], ![(0,0), (0,-1), (-1,1), (1,0), (0,0), (0,0)],
    ![(1,1), (0,0), (-1,0), (0,0), (0,0), (-1,0)]]
/-- Generic 3D quadratic (`fig:gen3d` (b)). -/
noncomputable def genQuad3DB : ParamPolyField 3 2 := linQuad quad3Pairs ![![(-11/12,0), (-7/12,0),
  (0,0), (0,-11/12), (0,1/2), (0,0)], ![(0,7/12), (0,-5/12), (0,0), (-1/2,0), (0,0), (1/3,0)],
  ![(-1/2,-3/4), (11/12,11/12), (0,0), (-3/4,0), (0,0), (5/6,5/12)]]
/-- Generic 3D quadratic (`fig:gen3d` (c)). -/
noncomputable def genQuad3DC : ParamPolyField 3 2 := linQuad quad3Pairs ![![(1/4,3/4),(7/12,0),
  (0,-1/4),(-1/6,-2/3),(1/3,-3/4),(5/6,-1/6)],![(1/4,1/4),(-7/12,-11/12),(-1/12,1/6),(7/12,-1/6),
  (-5/12,1/6),(0,-5/6)],![(-1/3,-7/12),(1/12,1/2),(-1/4,7/12),(-7/12,-3/4),(0,-1/3),(1/3,-5/6)]]
/-- Generic 3D quadratic (`fig:gen3d` (d)). -/
noncomputable def genQuad3DD : ParamPolyField 3 2 := linQuad quad3Pairs
  ![![(-1/4, -5/12), (7/12, 0), (-1/6, -11/12), (1/6, 1/4), (-1/6, 1/3), (-11/12, -1/2)],
    ![(1/2, -1/4), (-1/2, -1/2), (-1/12, 7/12), (1/6, 11/12), (0, 3/4), (-2/3, 11/12)],
    ![(1/3, 1), (1/3, -1/6), (1/2, 0), (11/12, 11/12), (-5/6, 5/6), (3/4, 5/6)]]
theorem polyFieldDeg_genQuad3D_le (lam : Fin 2 → ℝ) : polyFieldDeg (specializeParam genQuad3DA
    lam) ≤ 2 ∧ polyFieldDeg (specializeParam genQuad3DB lam) ≤ 2 ∧ polyFieldDeg (specializeParam
    genQuad3DC lam) ≤ 2 ∧ polyFieldDeg (specializeParam genQuad3DD lam) ≤ 2 :=
  ⟨polyFieldDeg_le_of_isHomogeneous (isHomogeneous_linQuad _ _ _),
    polyFieldDeg_le_of_isHomogeneous (isHomogeneous_linQuad _ _ _),
    polyFieldDeg_le_of_isHomogeneous (isHomogeneous_linQuad _ _ _),
    polyFieldDeg_le_of_isHomogeneous (isHomogeneous_linQuad _ _ _)⟩
theorem homogTerm_genQuad3D_two (lam : Fin 2 → ℝ) : homogTerm (specializeParam genQuad3DA lam) 2 =
    specializeParam genQuad3DA lam ∧ homogTerm (specializeParam genQuad3DB lam) 2 = specializeParam
    genQuad3DB lam ∧ homogTerm (specializeParam genQuad3DC lam) 2 = specializeParam genQuad3DC lam ∧
    homogTerm (specializeParam genQuad3DD lam) 2 = specializeParam genQuad3DD lam :=
  ⟨homogTerm_eq_self_of_isHomogeneous (isHomogeneous_linQuad _ _ _),
    homogTerm_eq_self_of_isHomogeneous (isHomogeneous_linQuad _ _ _),
    homogTerm_eq_self_of_isHomogeneous (isHomogeneous_linQuad _ _ _),
    homogTerm_eq_self_of_isHomogeneous (isHomogeneous_linQuad _ _ _)⟩
private lemma eval_genQuad2DC (lam) (x) : evalPolyField (specializeParam genQuad2DC lam) x 0 =
    (1 / 2 * lam 0 - 2 / 3 * lam 1) * x 0 ^ 2 ∧ evalPolyField (specializeParam genQuad2DC lam) x 1
    = (11 / 12 * lam 0 - 1 / 12 * lam 1) * x 0 ^ 2 + (5 / 12 * lam 0 - 1 / 4 * lam 1) * (x 0 *
    x 1) + (-1 / 3 * lam 0 + 1 / 6 * lam 1) * x 1 ^ 2 := by
  rw [genQuad2DC, eval_linQuad, eval_linQuad]
  constructor <;> ((conv_lhs => simp [quad2Pairs, Fin.sum_univ_three]); ring)
/-- Equilibrium at `(0, 1)`, radial eigenvalue, and discriminants of `genQuad2DC`. -/
theorem genQuad2DC_discriminants (lam₁ lam₂ : ℝ) :
    let e : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    IsEquilibriumAtInf (specializeParam genQuad2DC ![lam₁, lam₂]) 2 e ∧
      radialEigenvalue (specializeParam genQuad2DC ![lam₁, lam₂]) 2 e = 1 / 3 * lam₁ - 1 / 6 * lam₂
      ∧ ![lam₁, lam₂] ∈ posDiscriminant genQuad2DC 2 ∧ ![1, 2] ∈ radDiscriminant genQuad2DC 2 ∧
      degDiscriminant genQuad2DC 2 = {![0, 0]} := by
  intro e; have he a b : IsEquilibriumAtInf (specializeParam genQuad2DC ![a, b]) 2 e ∧
      radialEigenvalue (specializeParam genQuad2DC ![a, b]) 2 e = 1 / 3 * a - 1 / 6 * b :=
    let ⟨q1, q2⟩ := eq_rad_of_homog_smul (f := specializeParam genQuad2DC ![a, b]) (n := 2)
      (z := e) (c := -1 / 3 * a + 1 / 6 * b) (by rw [norm_eq_one_fin2_iff]; norm_num [e]) (by
        rw [(homogTerm_genQuad2D_two ![a, b]).2.2.1]; ext i
        fin_cases i <;> [exact (eval_genQuad2DC _ _).1.trans (by simp [e]);
          exact (eval_genQuad2DC _ _).2.trans (by simp [e])])
    ⟨q1, by rw [q2]; ring⟩
  refine ⟨(he _ _).1, (he _ _).2, mem_posDiscriminant_iff.mpr ⟨e, (he _ _).1, 0, rfl⟩,
    mem_radDiscriminant_iff.mpr ⟨e, (he 1 2).1, by rw [(he 1 2).2]; norm_num⟩, ?_⟩; ext lam
  simp only [mem_degDiscriminant_iff, Set.mem_singleton_iff]; refine ⟨fun h0 ↦ ?_, fun h z ↦ by
    rw [h, (homogTerm_genQuad2D_two ![0, 0]).2.2.1]; ext i
    fin_cases i <;> [exact (eval_genQuad2DC _ z).1.trans (by simp);
      exact (eval_genQuad2DC _ z).2.trans (by simp)]⟩
  have h0' := (homogTerm_genQuad2D_two lam).2.2.1 ▸ h0
  have h10 := (eval_genQuad2DC _ _).1.symm.trans (congr_arg (· 0) (h0' (WithLp.toLp 2 ![1, 0])))
  have h01 := (eval_genQuad2DC _ _).2.symm.trans (congr_arg (· 1) (h0' (WithLp.toLp 2 ![0, 1])))
  simp at h10 h01; ext i; fin_cases i <;> simp <;> linarith
/-- Positive-orthant blow-up witness for `genQuad2DC` at `(2, 0)`. -/
theorem systemHasPositiveOrthantBlowup_genQuad2DC_two_zero :
    SystemHasPositiveOrthantBlowup (specializeParam genQuad2DC ![2, 0]) :=
  blowup_cone3 (f := specializeParam genQuad2DC ![2, 0]) (invSet := univ) (x₀ := WithLp.toLp 2
    ![1, 1]) (mem_positiveOrthant_iff.mpr fun i ↦ by fin_cases i <;> norm_num)
    (fun _ _ _ _ _ _ _ ↦ trivial) ![-1 / 2, 0, 0] ![![1, 0], ![0, 1], ![0, 1]] (fun i ↦ by
      fin_cases i <;> simp; norm_num) (fun u _ hn i ↦ by
      obtain ⟨he0, he1⟩ := eval_genQuad2DC ![2, 0] u
      have hn0 : 0 ≤ -1 / 2 + u 0 := (by simpa [Fin.sum_univ_two] using hn 0)
      fin_cases i <;> intro hi <;> rw [Fin.sum_univ_two]
      · have hi' : -1 / 2 + u 0 = 0 := (by simpa [Fin.sum_univ_two] using hi)
        change 0 < 1 * _ + 0 * _; rw [he0, show u 0 = 1 / 2 by linarith]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
      all_goals
        change 0 < 0 * _ + 1 * _
        rw [he1, show u 1 = 0 by simpa [Fin.sum_univ_two] using hi, zero_mul, zero_add, one_mul]
        exact lt_of_lt_of_eq (mul_pos (by norm_num : (0 : ℝ) < 11 / 6)
          (sq_pos_of_pos (by linarith : 0 < u 0))) (by
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring))
    (fun u _ hc ↦ mem_positiveOrthant_iff.mpr fun i ↦ by
      have h0 : 0 < -1 / 2 + u 0 := (by simpa [Fin.sum_univ_two] using hc 0)
      have h1 : 0 < u 1 := (by simpa [Fin.sum_univ_two] using hc 1)
      fin_cases i <;> dsimp <;> linarith) 0 one_pos fun u _ _ ↦ by
      rw [(eval_genQuad2DC _ _).1]; simp
/-- Absence of positive-orthant blow-up for `genQuad2DC` at `(2, 3)`. -/
theorem not_systemHasPositiveOrthantBlowup_genQuad2DC_two_three :
    ¬ SystemHasPositiveOrthantBlowup (specializeParam genQuad2DC ![2, 3]) :=
  no_blowup_unpack fun {tStar x} htStar hsol hx_orth hblow ↦ by
    have hnn t (ht : t ∈ Ico 0 tStar) := mem_positiveOrthant_iff.mp (hx_orth t ht)
    have hx0_le : ∀ t ∈ Ico 0 tStar, x t 0 ≤ x 0 0 := by
      simpa using bounded_of_deriv_le_mul_on_Ico htStar (sol_coord_cont hsol 0)
        (fun t ht ↦ (hnn t ht 0).le) le_rfl fun t ht ↦ ⟨sol_coord_hasDerivAt hsol ht 0, by
          rw [(eval_genQuad2DC _ _).1, zero_mul]
          exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _)⟩
    have hx00 := (hnn 0 ⟨le_rfl, htStar⟩ 0).le; let φ t := x t 1 + 1; let K := 2 * x 0 0 ^ 2 + x 0 0
    have hy_bd := bounded_of_deriv_le_mul_on_Ico htStar (φ := φ) ((sol_coord_cont hsol 1).add
      continuousOn_const) (fun t ht ↦ by dsimp [φ]; linarith [hnn t ht 1]) (K := K) (by
      dsimp [K]; positivity [hx00]) fun t ht ↦ ⟨(sol_coord_hasDerivAt hsol ht 1).add_const 1, by
        have h := hnn t ⟨ht.1.le, ht.2⟩; have hle := hx0_le t ⟨ht.1.le, ht.2⟩
        have hy1 : 0 ≤ x t 1 + 1 := (by linarith [(h 1).le])
        rw [(eval_genQuad2DC _ _).2, show K * φ t = 2 * (x 0 0 ^ 2 * (x t 1 + 1)) +
          x 0 0 * (x t 1 + 1) by dsimp [K, φ]; ring]
        norm_num; linarith [sq_nonneg (x t 1), mul_nonneg (sq_nonneg (x 0 0)) hy1,
          mul_nonneg hx00 hy1, ((sq_le_sq₀ (h 0).le hx00).mpr hle).trans (le_mul_of_one_le_right
            (sq_nonneg _) (by linarith [(h 1).le] : 1 ≤ x t 1 + 1)),
          mul_le_mul hle (by linarith) (h 1).le hx00]⟩
    exact false_of_blowup_coord_bd htStar hx_orth hblow (B := x 0 0 + φ 0 * Real.exp (K * tStar))
      fun t ht ↦ (Fin.sum_univ_two (x t ·)).symm ▸ add_le_add (hx0_le t ht) (by
        have := hy_bd t ht; dsimp [φ] at this; linarith)
private lemma eval_genQuad3DA (lam) (x) : evalPolyField (specializeParam genQuad3DA lam) x 0 =
    -lam 1 * (x 0 * x 2) + lam 0 * x 1 ^ 2 ∧ evalPolyField (specializeParam genQuad3DA lam) x 1 =
    -lam 1 * (x 0 * x 1) + (-lam 0 + lam 1) * (x 0 * x 2) + lam 0 * x 1 ^ 2 ∧ evalPolyField
    (specializeParam genQuad3DA lam) x 2 = (lam 0 + lam 1) * x 0 ^ 2 - lam 0 * (x 0 * x 2) - lam 0
    * x 2 ^ 2 := by
  rw [genQuad3DA, eval_linQuad, eval_linQuad, eval_linQuad]
  refine ⟨?_, ?_, ?_⟩ <;> ((conv_lhs => simp [quad3Pairs, Fin.sum_univ_six]); ring)
/-- Equilibrium at `(0, 0, 1)`, its radial eigenvalue `λ₁`, and `(1, 1) ∈ X_R` for `genQuad3DA`. -/
theorem genQuad3DA_equilibria_and_radDiscriminant (lam₁ lam₂ : ℝ) :
    let ez : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 1]
    IsEquilibriumAtInf (specializeParam genQuad3DA ![lam₁, lam₂]) 2 ez ∧
      radialEigenvalue (specializeParam genQuad3DA ![lam₁, lam₂]) 2 ez = lam₁ ∧
      ![1, 1] ∈ radDiscriminant genQuad3DA 2 := by
  intro ez; obtain ⟨e0, e1, e2⟩ := eval_genQuad3DA ![lam₁, lam₂] ez
  obtain ⟨h1, h2⟩ := eq_rad_of_homog_smul (f := specializeParam genQuad3DA ![lam₁, lam₂]) (n := 2)
    (z := ez) (c := -lam₁) (by rw [norm_eq_one_fin3_iff]; norm_num [ez]) (by
      rw [(homogTerm_genQuad3D_two _).1]; ext i
      fin_cases i <;> [exact e0.trans (by simp [ez]); exact e1.trans (by simp [ez]);
        exact e2.trans (by simp [ez])])
  let d : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1 / √3, 1 / √3, 1 / √3]
  obtain ⟨d0, d1, d2⟩ := eval_genQuad3DA ![1, 1] d; obtain ⟨hd1, hd2⟩ := eq_rad_of_homog_smul
    (f := specializeParam genQuad3DA ![1, 1]) (n := 2) (z := d) (c := 0) norm_diag3 (by
      rw [(homogTerm_genQuad3D_two _).1]; ext i; fin_cases i <;> [exact d0.trans (by
        dsimp [d]; ring); exact d1.trans (by dsimp [d]; ring); exact d2.trans (by dsimp [d]; ring)])
  exact ⟨h1, by rw [h2, neg_neg], mem_radDiscriminant_iff.mpr ⟨d, hd1, by simp [hd2]⟩⟩
/-- Positive-orthant blow-up witness for `genQuad3DA` at `(-1, -1)`. -/
theorem systemHasPositiveOrthantBlowup_genQuad3DA_neg_one_neg_one :
    SystemHasPositiveOrthantBlowup (specializeParam genQuad3DA ![-1, -1]) :=
  blowup_cone3 (f := specializeParam genQuad3DA ![-1, -1]) (invSet := univ) (x₀ := WithLp.toLp 2
    ![3, 1, 7]) (mem_positiveOrthant_iff.mpr fun i ↦ by fin_cases i <;> norm_num)
    (fun _ _ _ _ _ _ _ ↦ trivial) ![-1 / 2, 0, 0] ![![0, 1, 0], ![1, -2, 0], ![-2, 0, 1]]
    (fun i ↦ by fin_cases i <;> simp [Fin.sum_univ_three] <;> norm_num) (fun u _ hn i ↦ by
      obtain ⟨he0, he1, he2⟩ := eval_genQuad3DA ![-1, -1] u
      have hn0 : 0 ≤ -1 / 2 + u 1 := (by simpa [Fin.sum_univ_three] using hn 0)
      have hn1 : 2 * u 1 ≤ u 0 := (by simpa [Fin.sum_univ_three] using hn 1)
      have hn2 : 2 * u 0 ≤ u 2 := (by simpa [Fin.sum_univ_three] using hn 2)
      fin_cases i <;> intro hi <;> rw [Fin.sum_univ_three]
      · have hi' : -1 / 2 + u 1 = 0 := (by simpa [Fin.sum_univ_three] using hi)
        change 0 < 0 * _ + 1 * _ + 0 * _; rw [he1, show u 1 = 1 / 2 by linarith]
        exact lt_of_lt_of_eq (by linarith : 0 < 1 / 2 * u 0 - 1 / 4) (by
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring)
      · have hi' : u 0 + -(2 * u 1) = 0 := (by simpa [Fin.sum_univ_three] using hi)
        change 0 < 1 * _ + (-2) * _ + 0 * _; rw [he0, he1, show u 0 = 2 * u 1 by linarith]
        exact lt_of_lt_of_eq (mul_pos (by linarith : 0 < u 1) (by linarith : 0 < 2 * u 2 - 3 * u 1))
          (by simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring)
      · have hi' : -(2 * u 0) + u 2 = 0 := (by simpa [Fin.sum_univ_three] using hi)
        change 0 < (-2) * _ + 0 * _ + 1 * _; rw [he0, he2, show u 2 = 2 * u 0 by linarith]
        exact lt_of_lt_of_eq (mul_pos two_pos (sq_pos_of_pos (by linarith : 0 < u 1))) (by
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring))
    (fun u _ hc ↦ mem_positiveOrthant_iff.mpr fun i ↦ by
      have h0 : 0 < -1 / 2 + u 1 := (by simpa [Fin.sum_univ_three] using hc 0)
      have h1 : 2 * u 1 < u 0 := (by simpa [Fin.sum_univ_three] using hc 1)
      have h2 : 2 * u 0 < u 2 := (by simpa [Fin.sum_univ_three] using hc 2)
      fin_cases i <;> dsimp <;> linarith) 1 one_pos fun u _ hc ↦ by
    have hc0 : 0 < -1 / 2 + u 1 := (by simpa [Fin.sum_univ_three] using hc 0)
    have hc1 : 2 * u 1 < u 0 := (by simpa [Fin.sum_univ_three] using hc 1)
    have he1 := (eval_genQuad3DA ![-1, -1] u).2.1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, neg_neg, one_mul, add_neg_cancel,
      zero_mul, add_zero] at he1; rw [he1]
    linarith [mul_le_mul_of_nonneg_right hc1.le (by linarith : 0 ≤ u 1),
      show 2 * u 1 * u 1 = 2 * u 1 ^ 2 by ring]
private lemma eq_ez_of_genQuad3DA_two_one_nonneg {z}
    (hz : IsEquilibriumAtInf (specializeParam genQuad3DA ![2, 1]) 2 z) (hnn : ∀ i, 0 ≤ z i) :
    z = WithLp.toLp 2 ![0, 0, 1] := by
  let f := specializeParam genQuad3DA ![2, 1]; have hz' := (isEquilibriumAtInf_iff _ _ _).mp hz
  have hnorm := (norm_eq_one_fin3_iff z).mp hz'.1; let c := ⟪z, evalPolyField f z⟫
  have heq : evalPolyField f z = c • z := by
    have h0 := hz'.2; rwa [infTangentialField_apply, ODE.sphereProject_apply,
      (homogTerm_genQuad3D_two ![2, 1]).1, sub_eq_zero] at h0
  obtain ⟨he0, he1, he2⟩ := eval_genQuad3DA ![2, 1] z
  have hc i : evalPolyField f z i = c * z i := (congr_arg (· i) heq).trans (by
    simp [PiLp.smul_apply])
  have hc0 := he0.symm.trans (hc 0); have hc1 := he1.symm.trans (hc 1)
  have hc2 := he2.symm.trans (hc 2); norm_num at hc0 hc1 hc2
  have hz01 : z 0 = 0 ∧ z 1 = 0 := by
    by_cases hx0 : z 0 = 0; · rw [hx0] at hc0; exact ⟨hx0, sq_eq_zero_iff.mp (by linarith)⟩
    have hx0p := lt_of_le_of_ne (hnn 0) (Ne.symm hx0); by_cases hy0 : z 1 = 0
    · rw [hy0] at hc1; rw [(mul_eq_zero.mp (by linarith : z 0 * z 2 = 0)).resolve_left hx0] at hc2
      exact absurd (by linarith : 3 * z 0 ^ 2 = 0) (by positivity)
    exfalso; have hy0p := lt_of_le_of_ne (hnn 1) (Ne.symm hy0)
    have hdiff : z 0 * z 1 = c * (z 0 - z 1) := (by linarith)
    rcases lt_trichotomy (z 0) (z 1) with hlt | heq01 | hgt
    · have hcn : c < 0 := not_le.mp fun h ↦ not_le_of_gt (mul_pos hx0p hy0p)
        (hdiff ▸ mul_nonpos_of_nonneg_of_nonpos h (by linarith))
      have hz2p : 0 < z 2 := lt_of_le_of_ne (hnn 2) fun h ↦
        ne_of_gt (by positivity : 0 < 3 * z 0 ^ 2) (by linarith [h ▸ hc2])
      have h2 : 2 * z 0 < z 2 := lt_of_mul_lt_mul_left (show z 0 * (2 * z 0) < z 0 * z 2 by
        linarith [sq_lt_sq' (by linarith) hlt, mul_neg_of_neg_of_pos hcn hx0p, hc0,
          show z 0 * (2 * z 0) = 2 * z 0 ^ 2 by ring]) hx0p.le
      have hltc : -z 2 < c := lt_of_mul_lt_mul_left (show z 0 * (-z 2) < z 0 * c by
        linarith [sq_pos_of_pos hy0p, hc0, show z 0 * (-z 2) = -(z 0 * z 2) by ring]) hx0p.le
      linarith [sq_lt_sq' (by linarith) h2, show (2 * z 0) ^ 2 = 4 * z 0 ^ 2 by ring,
        sq_nonneg (z 0), mul_pos hx0p hz2p, mul_lt_mul_of_pos_right hltc hz2p, hc2,
        show (-z 2) * z 2 = -z 2 ^ 2 by ring]
    · rw [heq01, sub_self, mul_zero] at hdiff; exact ne_of_gt (mul_pos hy0p hy0p) hdiff
    · linarith [mul_nonneg (mul_nonneg hx0p.le (by linarith : 0 ≤ z 0 - z 1)) (hnn 2),
        mul_neg_of_neg_of_pos (neg_lt_zero.mpr hy0p) (by positivity : 0 < (z 0 - z 1) ^ 2 +
        z 1 ^ 2), (by linear_combination -(z 0 - z 1) * hc0 + z 0 * hdiff : z 0 * (z 0 - z 1) *
        z 2 = -z 1 * ((z 0 - z 1) ^ 2 + z 1 ^ 2))]
  rw [hz01.1, hz01.2] at hnorm; norm_num at hnorm
  have hz2 := hnorm.resolve_right (by linarith [hnn 2]); ext i; fin_cases i <;> simp [hz01, hz2]
/-- At `(2, 1)`, `genQuad3DA` has unique nonnegative equilibrium `(0, 0, 1)` with `μ_⊥ = 2 > 0`,
so it admits no directional positive-orthant finite-time blow-up (`d = 3`, line 367). -/
theorem genQuad3DA_two_one_no_directional_positiveOrthant_blowup : (∀ z : EuclideanSpace ℝ (Fin 3),
    IsEquilibriumAtInf (specializeParam genQuad3DA ![2, 1]) 2 z → (∀ i, 0 ≤ z i) →
    z = WithLp.toLp 2 ![0, 0, 1]) ∧ ¬ ∃ (_x₀ : EuclideanSpace ℝ (Fin 3)) (tStar : ℝ) (x : ℝ →
    EuclideanSpace ℝ (Fin 3)) (zStar : EuclideanSpace ℝ (Fin 3)), 0 < tStar ∧ IsSolutionOn
    (specializeParam genQuad3DA ![2, 1]) x (Ico 0 tStar) ∧ (∀ t ∈ Ico 0 tStar, x t ∈ PositiveOrthant
    3) ∧ Tendsto (fun t ↦ ‖x t‖) (𝓝[<] tStar) atTop ∧ Tendsto (fun t ↦ ‖x t‖⁻¹ • x t) (𝓝[<]
    tStar) (𝓝 zStar) := by
  refine ⟨fun z hz hnn ↦ eq_ez_of_genQuad3DA_two_one_nonneg hz hnn, ?_⟩
  rintro ⟨_x₀, tStar, x, zStar, htStar, hsol, hx_orth, hblow, hdir⟩
  let f := specializeParam genQuad3DA ![2, 1]
  have hzv := eq_ez_of_genQuad3DA_two_one_nonneg (isEquilibriumAtInf_of_directional_blowup
    (polyFieldDeg_genQuad3D_le ![2, 1]).1 htStar hsol hblow hdir) fun i ↦ ge_of_tendsto
    ((coordCLM i).continuous.continuousAt.tendsto.comp hdir) (by
      filter_upwards [(tendsto_atTop.mp hblow 1).and (Ioo_mem_nhdsLT htStar)] with t ht
      change 0 ≤ (‖x t‖⁻¹ • x t) i; rw [PiLp.smul_apply, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.mpr (zero_le_one.trans ht.1))
        (mem_positiveOrthant_iff.mp (hx_orth t ⟨ht.2.1.le, ht.2.2⟩) i).le)
  let G : EuclideanSpace ℝ (Fin 3) → ℝ := fun u ↦ ⟪u, evalPolyField f u⟫
  have hG : Tendsto (fun t ↦ G (‖x t‖⁻¹ • x t)) (𝓝[<] tStar) (𝓝 (-2)) := (by
    obtain ⟨e0, e1, e2⟩ := eval_genQuad3DA ![2, 1] zStar; simp only [G, PiLp.inner_apply,
      Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]; rw [e0, e1, e2, hzv]; norm_num :
    G zStar = -2) ▸ ((continuous_inner.comp (continuous_id.prodMk (contDiff_evalPolyField f
    (k := 1)).continuous)).tendsto zStar).comp hdir
  obtain ⟨u₀, hu₀, hIco⟩ := mem_nhdsLT_iff_exists_Ico_subset.mp ((hG.eventually (gt_mem_nhds
    (by norm_num : (-2 : ℝ) < -1))).and (tendsto_atTop.mp hblow 2))
  let t₁ := max 0 u₀; have ht₁ : t₁ < tStar := max_lt htStar hu₀
  have hanti : ∀ t ∈ Ico t₁ tStar, ‖x t‖ ^ 2 ≤ ‖x t₁‖ ^ 2 := fun t ht ↦
    (eq_or_lt_of_le ht.1).elim (fun h ↦ h ▸ le_rfl) fun hgt ↦ by
    have hIcc : Icc t₁ t ⊆ Ico 0 tStar := fun s h ↦ ⟨(le_max_left 0 _).trans h.1, h.2.trans_lt ht.2⟩
    have hds s (h : s ∈ Ioo t₁ t) : HasDerivAt (fun r ↦ ‖x r‖ ^ 2) (2 * ⟪x s,
        evalPolyField f (x s)⟫) s := ((hasStrictFDerivAt_norm_sq (x s)).hasFDerivAt.comp_hasDerivAt
      s (((isSolutionOn_iff _ _ _).mp hsol s (hIcc ⟨h.1.le, h.2.le⟩)).hasDerivAt (Ico_mem_nhds
      ((le_max_left 0 _).trans_lt h.1) (h.2.trans ht.2)))).congr_deriv (by
        simp [f, two_smul, two_mul])
    refine antitoneOn_of_deriv_nonpos (convex_Icc t₁ t) (fun s h ↦ (((isSolutionOn_iff _ _ _).mp
      hsol s (hIcc h)).mono hIcc).continuousWithinAt.norm.pow 2) (fun s h ↦ by
        rw [interior_Icc] at h
        exact (hds s h).differentiableAt.differentiableWithinAt) (fun s h ↦ by
        have hs : s ∈ Ioo t₁ t := by rwa [interior_Icc] at h
        have hmem := hIco ⟨(le_max_right 0 u₀).trans hs.1.le, hs.2.trans ht.2⟩
        have hhom := evalPolyField_homogTerm_smul f 2 ‖x s‖ (‖x s‖⁻¹ • x s)
        rw [(homogTerm_genQuad3D_two ![2, 1]).1, smul_inv_smul₀ (by linarith [hmem.2])] at hhom
        rw [show deriv ((fun r ↦ ‖x r‖) ^ 2) s = 2 * ⟪x s, evalPolyField f (x s)⟫ from
          (hds s hs).deriv, hhom, inner_smul_right, show ⟪x s, evalPolyField f (‖x s‖⁻¹ • x s)⟫ =
          ‖x s‖ * G (‖x s‖⁻¹ • x s) by dsimp [G]; rw [inner_smul_left, RCLike.conj_to_real,
            ← mul_assoc, mul_inv_cancel₀ (by linarith [hmem.2]), one_mul]]
        exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (mul_nonpos_of_nonneg_of_nonpos
          (sq_nonneg _) (mul_nonpos_of_nonneg_of_nonpos (norm_nonneg _)
          (hmem.1.le.trans (by norm_num))))) (left_mem_Icc.mpr hgt.le) (right_mem_Icc.mpr hgt.le)
      hgt.le
  obtain ⟨t, _, hico⟩ := ((tendsto_atTop.mp hblow (‖x t₁‖ + 1)).and (Ico_mem_nhdsLT ht₁)).exists
  linarith [(sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hanti t hico)]
end GenericQuadratics

end Papers.arxiv_2607_14269
